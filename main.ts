// pump-paper-bot-6h-1208
//
// A small deterministic paper bot for the pumpfun-replay/v2 harness.
// Design: a "rider" buys 0.05 SOL into a young coin that has drifted up
// from its creation price and exits at +80% / -13% (or on a time stop),
// while a cheap 0.01 SOL "probe" fires roughly every 15 minutes into a
// fresh coin so the 20-coin round-trip guardrail is met with small,
// bounded losses. Total exposure stays tiny next to the 10 SOL capital.
//
// Two rules the whole bot is built around:
//  - SELL ONLY ON FILL RECEIPT. A round trip is counted, and a position
//    is forgotten, only when the sell fill arrives. A rejected or failed
//    sell is retried on the next batch, never double-sent (a pendingSell
//    set blocks duplicates while a sell is in flight).
//  - NO CLOCK, NO RANDOMNESS. Every decision is a function of the slot
//    number and the messages the harness has sent, so two runs produce
//    byte-identical action logs.
//
// Honest expectation: on 1-minute bars the round-trip cost of a trade is
// ~10-11 bps plus a fixed 105,000-lamport tx fee, so most coins lose
// money after fees. The rider only bets on coins that already moved;
// the probe only buys the guardrail as cheaply as possible.

import { runBot, LAMPORTS_PER_SOL } from "./vendor/makefun-bot.ts";
import type { Batch, BotState, Fill, OrderInput } from "./vendor/makefun-bot.ts";

const SOL = LAMPORTS_PER_SOL;

// ---- sizing (lamports) -------------------------------------------------
const RIDER_SIZE = (SOL * 5n) / 100n; // 0.05 SOL per rider entry
const RIDER_MIN_SIZE = (SOL * 2n) / 100n; // smallest rider worth the fixed tx fee
const PROBE_SIZE = SOL / 100n; // 0.01 SOL per probe entry

// ---- exits, as price ratios over the fill-implied entry price ----------
const DEN = 100n;
const RIDER_TAKE_NUM = 180n; // rider take-profit: +80% (winners must pay for the losers)
const RIDER_STOP_NUM = 87n; // rider stop-loss: -13%
const PROBE_TAKE_NUM = 108n; // probe take-profit: +8%
const PROBE_STOP_NUM = 92n; // probe stop-loss: -8%
const ENTRY_RISE_NUM = 108n; // rider entry: +8% over the creation price

// ---- timing, in slots (a slot is the harness clock; never wall time) ---
const RIDER_MIN_TRADES = 5;
const RIDER_SCAN_EVERY_SLOTS = 25; // throttle candidate scans
const RIDER_ENTRY_EVERY_SLOTS = 450; // at most one rider entry per ~3 min: limit churn
const PROBE_EVERY_SLOTS = 2250; // ~15 minutes between probes
const PROBE_MAX_AGE_SLOTS = 450; // probe time stop: ~3 minutes
const RIDER_MAX_AGE_SLOTS = 4500; // rider time stop: ~30 minutes
const CANDIDATE_MAX_AGE_SLOTS = 9000; // prune stale candidates (~1 hour)

// ---- slippage tolerance (bps) ------------------------------------------
const BUY_SLIPPAGE_BPS = 800;
const SELL_SLIPPAGE_BPS = 1000;

const MAX_ORDERS_PER_BATCH = 8;

interface CoinBirth {
  vq: bigint; // virtual quote reserves at creation
  vt: bigint; // virtual token reserves at creation
  slot: number;
}

interface OpenRide {
  kind: "rider" | "probe";
  entryQuote: bigint; // lamports spent on the fill, fees included
  entryTokens: bigint; // tokens received on the fill
  buySlot: number; // slot the buy was decided on
}

interface PendingBuy {
  kind: "rider" | "probe";
  mint: string;
}

/** Current price >= entry price * num / DEN ? (exact bigint comparison) */
function priceAtLeast(
  curVq: bigint,
  curVt: bigint,
  entryQuote: bigint,
  entryTokens: bigint,
  num: bigint,
): boolean {
  // curVq / curVt >= (entryQuote / entryTokens) * num / DEN
  return curVq * entryTokens * DEN >= entryQuote * curVt * num;
}

/** Current price <= entry price * num / DEN ? (exact bigint comparison) */
function priceAtMost(
  curVq: bigint,
  curVt: bigint,
  entryQuote: bigint,
  entryTokens: bigint,
  num: bigint,
): boolean {
  return curVq * entryTokens * DEN <= entryQuote * curVt * num;
}

class RiderProbeBot {
  private births = new Map<string, CoinBirth>();
  private rides = new Map<string, OpenRide>();
  private pendingBuys = new Map<string, PendingBuy>();
  private pendingSells = new Set<string>();
  private trips = new Set<string>();
  private lastProbeSlot = -PROBE_EVERY_SLOTS;
  private lastRiderScanSlot = -RIDER_SCAN_EVERY_SLOTS;
  private lastRiderBuySlot = -RIDER_ENTRY_EVERY_SLOTS;
  private orderCounter = 0;

  private nextClientId(prefix: string): string {
    this.orderCounter += 1;
    return `${prefix}${this.orderCounter}`;
  }

  onBatch(state: BotState, batch: Batch): OrderInput[] {
    this.noteCreates(batch);
    this.noteFills(batch);
    this.syncWithAccount(state);

    const orders: OrderInput[] = [];
    this.decideSells(state, batch, orders);
    if (orders.length < MAX_ORDERS_PER_BATCH) {
      this.decideRiderBuys(state, batch, orders);
    }
    if (orders.length < MAX_ORDERS_PER_BATCH) {
      this.decideProbeBuy(state, batch, orders);
    }
    return orders;
  }

  /** Remember every new curve's creation price, from its CreateEvent. */
  private noteCreates(batch: Batch): void {
    for (const event of batch.events) {
      if (event.event !== "CreateEvent") continue;
      if (this.births.has(event.mint)) continue;
      this.births.set(event.mint, {
        vq: BigInt(event.virtual_quote_reserves),
        vt: BigInt(event.virtual_token_reserves),
        slot: event.slot,
      });
    }
  }

  /**
   * Fold the batch's fills in. This is the ONLY place a trip is counted
   * or a ride forgotten: a fill receipt, never the send.
   */
  private noteFills(batch: Batch): void {
    for (const fill of batch.fills) {
      if (fill.client_id.startsWith("_")) {
        // A harness close (complete / flatten / writeoff): the position
        // is gone, so the ride ends here and the trip counts if the buy
        // was big enough to qualify.
        const ride = this.rides.get(fill.mint);
        if (ride !== undefined) {
          if (ride.entryQuote >= PROBE_SIZE) this.trips.add(fill.mint);
          this.rides.delete(fill.mint);
        }
        this.pendingSells.delete(fill.mint);
        continue;
      }
      if (fill.side === "buy") {
        const pending = this.pendingBuys.get(fill.client_id);
        if (pending === undefined) continue;
        this.pendingBuys.delete(fill.client_id);
        if (fill.status !== "filled") continue; // rejected/failed: nothing held
        this.rides.set(fill.mint, {
          kind: pending.kind,
          entryQuote: BigInt(fill.quote_lamports),
          entryTokens: BigInt(fill.token_amount),
          buySlot: fill.decided_slot,
        });
        continue;
      }
      // A sell fill for one of our orders.
      this.pendingSells.delete(fill.mint);
      if (fill.status !== "filled") continue; // rejected/failed: retry next batch
      const ride = this.rides.get(fill.mint);
      if (ride !== undefined) {
        if (ride.entryQuote >= PROBE_SIZE) this.trips.add(fill.mint);
        this.rides.delete(fill.mint);
      }
    }
  }

  /**
   * Belt and braces: if the account no longer holds a coin we track and
   * no sell is in flight for it, the ride is over (e.g. the harness
   * closed it without a fill we recognised).
   */
  private syncWithAccount(state: BotState): void {
    for (const mint of [...this.rides.keys()]) {
      if (state.positions.has(mint)) continue;
      if (this.pendingSells.has(mint)) continue;
      const ride = this.rides.get(mint);
      if (ride !== undefined && ride.entryQuote >= PROBE_SIZE) this.trips.add(mint);
      this.rides.delete(mint);
    }
  }

  /** TP / SL / time-stop exits for every open ride. */
  private decideSells(state: BotState, batch: Batch, orders: OrderInput[]): void {
    for (const [mint, ride] of this.rides) {
      if (orders.length >= MAX_ORDERS_PER_BATCH) break;
      if (this.pendingSells.has(mint)) continue;
      const holding = state.positions.get(mint);
      if (holding === undefined || holding.token_amount <= 0n) continue;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (curve.virtual_token_reserves <= 0n) continue;

      const age = batch.slot - ride.buySlot;
      let exit = false;
      if (ride.kind === "rider") {
        if (priceAtLeast(curve.virtual_quote_reserves, curve.virtual_token_reserves, ride.entryQuote, ride.entryTokens, RIDER_TAKE_NUM)) exit = true;
        else if (priceAtMost(curve.virtual_quote_reserves, curve.virtual_token_reserves, ride.entryQuote, ride.entryTokens, RIDER_STOP_NUM)) exit = true;
        else if (age >= RIDER_MAX_AGE_SLOTS) exit = true;
      } else {
        if (priceAtLeast(curve.virtual_quote_reserves, curve.virtual_token_reserves, ride.entryQuote, ride.entryTokens, PROBE_TAKE_NUM)) exit = true;
        else if (priceAtMost(curve.virtual_quote_reserves, curve.virtual_token_reserves, ride.entryQuote, ride.entryTokens, PROBE_STOP_NUM)) exit = true;
        else if (age >= PROBE_MAX_AGE_SLOTS) exit = true;
      }
      if (!exit) continue;

      const clientId = this.nextClientId("s");
      orders.push({
        side: "sell",
        client_id: clientId,
        mint,
        token_amount: holding.token_amount,
        max_slippage_bps: SELL_SLIPPAGE_BPS,
      });
      this.pendingSells.add(mint);
    }
  }

  /** Rider entries: young coins that already drifted up from creation. */
  private decideRiderBuys(state: BotState, batch: Batch, orders: OrderInput[]): void {
    if (batch.slot - this.lastRiderScanSlot < RIDER_SCAN_EVERY_SLOTS) return;
    this.lastRiderScanSlot = batch.slot;
    // One rider entry per interval at most: new coins arrive constantly,
    // and buying every one of them churns the capital away in fees and
    // stop-losses. Pacing entries is what protects the 10 SOL.
    if (batch.slot - this.lastRiderBuySlot < RIDER_ENTRY_EVERY_SLOTS) return;
    const maxPositions = state.hello.caps.max_open_positions;
    const txFee = state.txFeeLamports();

    // Prune candidates that never qualified and are now stale, so the
    // scan stays cheap over a long window.
    for (const [mint, birth] of [...this.births.entries()]) {
      if (batch.slot - birth.slot > CANDIDATE_MAX_AGE_SLOTS && !this.rides.has(mint)) {
        this.births.delete(mint);
      }
    }

    for (const [mint, birth] of this.births) {
      if (orders.length >= MAX_ORDERS_PER_BATCH) break;
      if (state.committedPositionCount() >= maxPositions) break;
      if (this.rides.has(mint) || this.trips.has(mint)) continue;
      if (this.pendingSells.has(mint)) continue;
      if ([...this.pendingBuys.values()].some((p) => p.mint === mint)) continue;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (curve.trades < RIDER_MIN_TRADES) continue;
      if (curve.virtual_token_reserves <= 0n || birth.vt <= 0n) continue;
      // Price must have risen at least 4% over the creation price.
      if (!priceAtLeast(curve.virtual_quote_reserves, curve.virtual_token_reserves, birth.vq, birth.vt, ENTRY_RISE_NUM)) continue;
      // The 1%-of-real-reserve cap decides the size; skip dust.
      const cap = state.maxBuyLamports(mint);
      const size = cap < RIDER_SIZE ? cap : RIDER_SIZE;
      if (size < RIDER_MIN_SIZE) continue;
      if (state.freeCashLamports() < size + txFee) continue;

      const clientId = this.nextClientId("b");
      orders.push({
        side: "buy",
        client_id: clientId,
        mint,
        quote_lamports: size,
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      });
      this.pendingBuys.set(clientId, { kind: "rider", mint });
      this.lastRiderBuySlot = batch.slot;
    }
  }

  /** One cheap probe per interval, into a fresh coin, for the guardrail. */
  private decideProbeBuy(state: BotState, batch: Batch, orders: OrderInput[]): void {
    if (batch.slot - this.lastProbeSlot < PROBE_EVERY_SLOTS) return;
    const maxPositions = state.hello.caps.max_open_positions;
    if (state.committedPositionCount() >= maxPositions) return;
    if (state.freeCashLamports() < PROBE_SIZE + state.txFeeLamports()) return;

    for (const [mint, birth] of this.births) {
      if (orders.length >= MAX_ORDERS_PER_BATCH) break;
      if (this.rides.has(mint) || this.trips.has(mint)) continue;
      if (this.pendingSells.has(mint)) continue;
      if ([...this.pendingBuys.values()].some((p) => p.mint === mint)) continue;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (curve.trades < 1) continue;
      if (state.maxBuyLamports(mint) < PROBE_SIZE) continue;

      const clientId = this.nextClientId("b");
      orders.push({
        side: "buy",
        client_id: clientId,
        mint,
        quote_lamports: PROBE_SIZE,
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      });
      this.pendingBuys.set(clientId, { kind: "probe", mint });
      this.lastProbeSlot = batch.slot;
      return;
    }
  }
}

const bot = new RiderProbeBot();

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    return bot.onBatch(state, batch);
  },
});
