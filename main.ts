/* Whale-follow bank-and-stop bot for the pump.fun 6h paper sprint.
 *
 * Why this shape: round-trip curve fees are ~2.5%, so churn and dip-buying
 * bleed. In the dev window, the one trigger family with a positive mean
 * after fees was following a large buy (>= 1 SOL) into a coin that already
 * holds real SOL, with broad buy-dominated flow around it and a price that
 * has not already gone vertical -- and letting winners run (wide take
 * profit / trailing stop) instead of scalping +7%.
 *
 * Hard rules (ledger): at most 20 filled round-trip trades in total
 * (a rejected/failed buy never traded, so it may be replaced; attempts are
 * also capped), bank ~+2% of the 10 SOL stake (+0.2 SOL realized) and then
 * stop taking risk -- any remaining guardrail coins are done at minimum
 * ticket size only. A drawdown brake cuts ticket size after -0.3 SOL
 * realized. No martingale, no averaging down, one buy per coin ever.
 * The competition guardrail needs a >= 0.01 SOL round trip on >= 20 coins,
 * so late in the window the trigger relaxes in steps to make sure the 20
 * coins happen, at shrinking ticket sizes.
 *
 * Deterministic: decisions only from the stdin batch stream (no clock, no
 * randomness, no network, no environment).
 */
import { createInterface } from 'node:readline';

/* ---------------- tunables ---------------- */
const MAX_TRADES = 20; // filled round trips, hard cap
const MAX_ATTEMPTS = 24; // buys sent, incl. replacements for failed fills
const TICKET_SOL = 0.2;
const MIN_TICKET_SOL = 0.02; // guardrail round trip floor is 0.01 SOL
const BANK_SOL = 0.2; // ~+2% on 10 SOL
const BRAKE_SOL = -0.3; // realized loss that cuts tickets to minimum
const TAKE_PROFIT = 1.35; // spot vs fee-inclusive entry cost
const STOP_LOSS = 0.94;
const TRAIL_ARM = 1.1;
const TRAIL_GIVEBACK = 0.92;
const TIME_STOP_SEC = 2700; // exit if not meaningfully green by then
const HARD_TIME_STOP_SEC = 5400;
const DEAD_FLOW_SEC = 900;
const ENTRY_COOLDOWN_SEC = 480; // pace entries, do not spend all 20 at once
const WHALE_SOL = 1.0;
const BUY_SLIPPAGE_BPS = 300;
const SELL_SLIPPAGE_BPS = 1500;

/* ---------------- types ---------------- */
interface Curve {
  price: number;
  realSol: number;
  complete: boolean;
  firstSeen: number;
  lastTrade: number;
  trades: number;
  lastWhaleTs: number;
  lastWhaleSol: number;
  hist: { t: number; p: number }[];
  flow: { t: number; sol: number; buy: boolean; user: string }[];
}
type Order =
  | { side: 'buy'; client_id: string; mint: string; quote_lamports: string; max_slippage_bps: number }
  | { side: 'sell'; client_id: string; mint: string; token_amount: string; max_slippage_bps: number };

/* ---------------- state ---------------- */
const curves = new Map<string, Curve>();
const held = new Map<string, { entryTs: number; peakRatio: number }>();
const attempted = new Set<string>();
const boughtBig = new Set<string>(); // filled buy >= 0.01 SOL
const roundTripped = new Set<string>();
const pending = new Map<string, { side: string; mint: string }>();
let positions = new Map<string, { tokens: bigint; cost: bigint }>();
let cashLamports = 10_000_000_000n;
let startCash = 10_000_000_000n;
let maxOpen = 5;
let maxOrders = 16;
let orderCapBps = 100;
let txFeeLamports = 105_000n;
let buysSent = 0;
let filledBuys = 0;
let realizedSol = 0; // filled sells minus the cost of what was sold, approx
let costByMint = new Map<string, number>();
let orderSeq = 0;
let startTs = 0;
let nowTs = 0;
let lastEntryTs = -1_000_000;

function curveFor(mint: string, t: number): Curve {
  let c = curves.get(mint);
  if (!c) {
    c = {
      price: 0, realSol: 0, complete: false, firstSeen: t, lastTrade: 0,
      trades: 0, lastWhaleTs: -1_000_000, lastWhaleSol: 0, hist: [], flow: [],
    };
    curves.set(mint, c);
  }
  return c;
}

function priceAgo(c: Curve, t: number): number {
  let best = 0;
  for (const h of c.hist) {
    if (h.t > t) break;
    best = h.p;
  }
  return best;
}

function prune(c: Curve): void {
  while (c.hist.length > 2 && c.hist[0].t < nowTs - 900) c.hist.shift();
  while (c.flow.length > 0 && c.flow[0].t < nowTs - 240) c.flow.shift();
}

/* Score a whale-follow candidate; -1 fails. relax: 0 strict, 1 late, 2 quota. */
function entryScore(c: Curve, relax: number): number {
  if (c.complete || c.price <= 0) return -1;
  const minReal = relax === 2 ? 2.0 : relax === 1 ? 3.5 : 5.0;
  if (c.realSol < minReal || c.realSol > 82) return -1;
  if (nowTs - c.firstSeen < 60) return -1;
  if (nowTs - c.lastTrade > 60) return -1;
  const whaleNeed = relax === 2 ? 0 : relax === 1 ? 0.5 : WHALE_SOL;
  if (whaleNeed > 0 && (nowTs - c.lastWhaleTs > 150 || c.lastWhaleSol < whaleNeed)) return -1;

  let buyVol = 0;
  let sellVol = 0;
  const buyers = new Set<string>();
  for (const f of c.flow) {
    if (f.t < nowTs - 180) continue;
    if (f.buy) { buyVol += f.sol; buyers.add(f.user); } else sellVol += f.sol;
  }
  const minBuyers = relax === 2 ? 2 : 4;
  const minRatio = relax === 2 ? 0.7 : 1.2;
  if (buyers.size < minBuyers) return -1;
  if (buyVol < (relax === 2 ? 0.2 : 1.0)) return -1;
  if (buyVol < minRatio * Math.max(sellVol, 0.05)) return -1;

  const p5m = priceAgo(c, nowTs - 300);
  if (p5m > 0) {
    const up5m = c.price / p5m - 1;
    if (up5m > 0.3) return -1; // already vertical: chasing, not following
    if (up5m < -0.15) return -1; // whale or not, it is still dumping
  }
  return Math.min(c.lastWhaleSol, 4) + Math.min(buyVol / Math.max(sellVol, 0.05), 5) * 0.3
    + Math.min(buyers.size, 12) * 0.05 + Math.min(c.realSol, 50) * 0.004;
}

function decide(batchMints: Set<string>): Order[] {
  const orders: Order[] = [];
  const pendingSell = new Set<string>();
  const pendingBuy = new Set<string>();
  for (const p of pending.values()) (p.side === 'sell' ? pendingSell : pendingBuy).add(p.mint);

  /* exits first */
  for (const [mint, pos] of positions) {
    if (pendingSell.has(mint)) continue;
    const c = curves.get(mint);
    if (!c || c.complete || c.price <= 0 || pos.tokens === 0n) continue;
    const info = held.get(mint) ?? { entryTs: nowTs, peakRatio: 1 };
    held.set(mint, info);
    const entryPrice = Number(pos.cost) / Number(pos.tokens);
    const ratio = entryPrice > 0 ? c.price / entryPrice : 1;
    if (ratio > info.peakRatio) info.peakRatio = ratio;
    const heldSec = nowTs - info.entryTs;
    const exit =
      ratio >= TAKE_PROFIT ||
      ratio <= STOP_LOSS ||
      (info.peakRatio >= TRAIL_ARM && ratio <= info.peakRatio * TRAIL_GIVEBACK) ||
      (heldSec >= TIME_STOP_SEC && ratio < 1.03) ||
      heldSec >= HARD_TIME_STOP_SEC ||
      (heldSec >= DEAD_FLOW_SEC && nowTs - c.lastTrade >= DEAD_FLOW_SEC);
    if (exit && orders.length < maxOrders) {
      const id = `s${++orderSeq}`;
      orders.push({ side: 'sell', client_id: id, mint, token_amount: pos.tokens.toString(), max_slippage_bps: SELL_SLIPPAGE_BPS });
      pending.set(id, { side: 'sell', mint });
      pendingSell.add(mint);
    }
  }

  /* entries: hard caps first */
  const committed = new Set<string>([...positions.keys(), ...pendingBuy]);
  let slots = maxOpen - committed.size;
  const tradesLeft = MAX_TRADES - filledBuys - pendingBuy.size;
  if (slots <= 0 || tradesLeft <= 0 || buysSent >= MAX_ATTEMPTS) return orders;

  const elapsed = startTs > 0 ? nowTs - startTs : 0;
  const distinct = new Set<string>([...roundTripped, ...boughtBig]).size;
  const banked = realizedSol >= BANK_SOL;
  if (banked && distinct >= MAX_TRADES) return orders; // banked + guardrail met: flat
  if (!banked && nowTs - lastEntryTs < ENTRY_COOLDOWN_SEC && elapsed < 4.5 * 3600) return orders;

  let relax = 0;
  if (distinct < MAX_TRADES && elapsed > 5 * 3600) relax = 2;
  else if (distinct < MAX_TRADES && elapsed > 3.5 * 3600) relax = 1;
  if (banked) relax = Math.max(relax, 1); // only cheap guardrail coins after banking

  const scored: { mint: string; score: number; c: Curve }[] = [];
  for (const mint of batchMints) {
    if (attempted.has(mint) || positions.has(mint)) continue;
    const c = curves.get(mint);
    if (!c) continue;
    prune(c);
    const score = entryScore(c, relax);
    if (score >= 0) scored.push({ mint, score, c });
  }
  scored.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));

  let freeCash = cashLamports;
  for (const p of pending.values()) freeCash -= txFeeLamports;
  /* Front-load risk on the first quality trades; the tail of the 20 is
   * mostly guardrail completion, so it trades smaller. Stress copies of
   * the dev window lose on the full-size tail, not on the head. */
  const want = banked || realizedSol <= BRAKE_SOL ? MIN_TICKET_SOL
    : relax === 2 ? 0.03 : relax === 1 ? 0.08
    : filledBuys < 8 ? TICKET_SOL : 0.05;
  for (const { mint, c } of scored) {
    if (slots <= 0 || orders.length >= maxOrders) break;
    if (filledBuys + pendingBuy.size >= MAX_TRADES || buysSent >= MAX_ATTEMPTS) break;
    const capSol = (c.realSol * orderCapBps) / 10_000;
    const sizeSol = Math.min(want, capSol * 0.92);
    if (sizeSol < MIN_TICKET_SOL) continue;
    const lamports = BigInt(Math.floor(sizeSol * 1e9));
    if (freeCash < lamports + txFeeLamports) break;
    const id = `b${++orderSeq}`;
    orders.push({ side: 'buy', client_id: id, mint, quote_lamports: lamports.toString(), max_slippage_bps: BUY_SLIPPAGE_BPS });
    pending.set(id, { side: 'buy', mint });
    pendingBuy.add(mint);
    attempted.add(mint);
    held.set(mint, { entryTs: nowTs, peakRatio: 1 });
    freeCash -= lamports + txFeeLamports;
    slots--;
    buysSent++;
    lastEntryTs = nowTs;
    /* one new entry per batch at most: pacing is part of the edge -- except
     * in the late quota phase, where finishing the 20-coin guardrail before
     * the window ends matters more than pacing. */
    if (relax < 2) break;
  }
  return orders;
}

/* ---------------- protocol loop ---------------- */
const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  if (!line.trim()) continue;
  const msg = JSON.parse(line);
  if (msg.type === 'hello') {
    cashLamports = BigInt(msg.capital.lamports);
    startCash = cashLamports;
    maxOpen = msg.caps.max_open_positions;
    maxOrders = msg.caps.max_orders_per_batch;
    orderCapBps = msg.caps.max_order_bps_of_real_reserve;
    txFeeLamports = BigInt(msg.fees.base_fee_lamports) + BigInt(msg.fees.priority_fee_lamports);
    continue;
  }
  if (msg.type === 'done') break;
  if (msg.type !== 'batch') continue;

  for (const f of msg.fills ?? []) {
    const p = pending.get(f.client_id);
    pending.delete(f.client_id);
    if (f.status === 'filled' && f.side === 'buy') {
      filledBuys++;
      costByMint.set(f.mint, Number(f.quote_lamports) / 1e9);
      if (BigInt(f.quote_lamports) >= 10_000_000n) boughtBig.add(f.mint);
    }
    if (f.status === 'filled' && f.side === 'sell') {
      if (boughtBig.has(f.mint)) roundTripped.add(f.mint);
      const cost = costByMint.get(f.mint);
      if (cost !== undefined) {
        realizedSol += Number(f.quote_lamports) / 1e9 - cost;
        costByMint.delete(f.mint);
      }
    }
    if (f.status !== 'filled' && p?.side === 'buy') {
      attempted.delete(f.mint); // never traded: may be replaced within attempt cap
      held.delete(f.mint);
    }
  }

  cashLamports = BigInt(msg.account.cash_lamports);
  positions = new Map();
  for (const p of msg.account.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens > 0n) positions.set(p.mint, { tokens, cost: BigInt(p.cost_lamports) });
  }

  for (const m of msg.marks ?? []) {
    const c = curveFor(m.mint, nowTs);
    const vt = Number(m.virtual_token_reserves);
    const vq = Number(m.virtual_quote_reserves);
    if (vt > 0) c.price = vq / vt;
    c.realSol = Number(m.real_quote_reserves) / 1e9;
  }

  const batchMints = new Set<string>();
  for (const e of msg.events ?? []) {
    const t = Number(e.timestamp ?? 0);
    if (t > 0) {
      if (startTs === 0) startTs = t;
      if (t > nowTs) nowTs = t;
    }
    const c = curveFor(e.mint, t || nowTs);
    if (e.event === 'CreateEvent') {
      const vt = Number(e.virtual_token_reserves);
      const vq = Number(e.virtual_quote_reserves);
      if (vt > 0) c.price = vq / vt;
      c.firstSeen = t || nowTs;
    } else if (e.event === 'TradeEvent') {
      const vt = Number(e.virtual_token_reserves);
      const vq = Number(e.virtual_quote_reserves);
      if (vt > 0) c.price = vq / vt;
      c.realSol = Number(e.real_quote_reserves) / 1e9;
      c.trades++;
      c.lastTrade = t;
      const sol = Number(e.quote_amount) / 1e9;
      if (e.is_buy && sol >= WHALE_SOL) { c.lastWhaleTs = t; c.lastWhaleSol = sol; }
      if (!attempted.has(e.mint)) {
        c.flow.push({ t, sol, buy: Boolean(e.is_buy), user: String(e.user) });
        if (c.flow.length > 600) c.flow.splice(0, c.flow.length - 600);
        const last = c.hist[c.hist.length - 1];
        if (!last || t - last.t >= 10) c.hist.push({ t, p: c.price });
        else last.p = c.price;
      }
      batchMints.add(e.mint);
    } else if (e.event === 'CompleteEvent') {
      c.complete = true;
    }
  }

  const orders = decide(batchMints);
  process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
}
