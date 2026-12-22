// Two campuses share one day of work. All sums are exact: whole quarters of a MWh for load and cold, and
// BigInt fractions for energy. Ported from studies/campus-dispatch and optifab/dispatch.py.

// ------------------------------------------------------------- exact fractions
const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
/** An exact fraction. `Q(1, 3)`, `Q('29/28')`, `Q(7)`. */
export class Fraction {
  constructor(n, d = 1n) {
    if (d === 0n) throw new RangeError('division by zero');
    const g = (d < 0n ? -1n : 1n) * (gcd(n, d) || 1n); this.n = n / g; this.d = d / g;
  }
  add(o) { o = Q(o); return new Fraction(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o) { o = Q(o); return new Fraction(this.n * o.d - o.n * this.d, this.d * o.d); }
  mul(o) { o = Q(o); return new Fraction(this.n * o.n, this.d * o.d); }
  div(o) { o = Q(o); return new Fraction(this.n * o.d, this.d * o.n); }
  cmp(o) { const k = this.sub(o).n; return k > 0n ? 1 : k < 0n ? -1 : 0; }
  get value() { return Number(this.n) / Number(this.d); }
  toString() { return this.d === 1n ? String(this.n) : `${this.n}/${this.d}`; }
}
export function Q(a, b) {
  if (a instanceof Fraction) return b === undefined ? a : a.div(b);
  if (typeof a === 'string') { const [n, d = '1'] = a.split('/'); return new Fraction(BigInt(n), BigInt(d)); }
  return new Fraction(BigInt(a), BigInt(b ?? 1));
}

// -------------------------------------------------------------------- the day
export const PER_MWH = 4; // loads are counted in quarters of a MWh
const quarters = (s) => { const q = Q(s).mul(PER_MWH); if (q.d !== 1n) throw new RangeError(`${s} is not a whole number of quarter MWh`); return Number(q.n); };
/** Read the day from the certificate. `extra` adds MWh of demand to one hour: { 14: 1 }. */
export function readDay(day, extra = {}) {
  return {
    demand: day.demand_MWh.map((d, t) => quarters(d) + (extra[t] ?? 0) * PER_MWH),
    sites: day.sites.map((s) => ({ low: quarters(s.operating_floor_MW), high: quarters(s.nameplate_MW), free: quarters(s.cooling_net_of_fixed_heat_MW), budget: quarters(s.store_MWh_th), slope: Q(s.slope) })),
  };
}
/** The recorded best plan: quarters of a MWh at the cool site, hour by hour. */
export const recordedPlan = (day) => day.sites[0].allocation_MWh.map(quarters);
export const evenPlan = (p) => p.demand.map((d) => d / 2);
/** Fill the cheaper site first and send only what is left to the other. */
export const coolFirstPlan = (p) => p.demand.map((d) => Math.min(p.sites[0].high, d - p.sites[1].low));

/**
 * Check a plan. `cool` is the load at site 0 and the rest goes to site 1.
 * Returns the cold left after every hour, the first hour each store runs dry, the hours below the lowest
 * load, the hours above the ceiling, and the exact energy.
 */
export function evaluate(p, cool, unserved = {}) {
  const load = [cool, cool.map((x, t) => p.demand[t] - (unserved[t] ?? 0) - x)];
  const left = [], dry = [null, null], low = [[], []], high = [[], []], draw = [0, 0];
  let cost = Q(0);
  p.sites.forEach((s, i) => {
    left[i] = load[i].map((x, t) => {
      if (x < s.low) low[i].push(t);
      if (x > s.high) high[i].push(t);
      draw[i] += Math.max(0, x - s.free);
      if (draw[i] > s.budget && dry[i] === null) dry[i] = t;
      return s.budget - draw[i];
    });
    cost = cost.add(s.slope.mul(load[i].reduce((a, b) => a + b, 0)));
  });
  const ok = dry.every((d) => d === null) && low.every((l) => !l.length) && high.every((l) => !l.length);
  return { ok, load, left, draw, dry, low, high, cost: cost.div(PER_MWH) };
}

/**
 * The cheapest plan, by trying every split of every hour in quarter MWh and keeping the cheapest way to reach
 * each pair of store levels. Whole quarters are enough: with whole-number limits the best plan is whole too.
 * `sign` -1 finds the dearest plan that fits instead. Returns null when no plan fits.
 */
export function solve(p, sign = 1) {
  const [a, b] = p.sites, scale = a.slope.d * b.slope.d;
  const ca = sign * Number(a.slope.mul(new Fraction(scale)).n), cb = sign * Number(b.slope.mul(new Fraction(scale)).n);
  const W = b.budget + 1, N = (a.budget + 1) * W, back = [];
  let best = new Float64Array(N).fill(Infinity); best[0] = 0;
  for (const d of p.demand) {
    const next = new Float64Array(N).fill(Infinity), from = new Int32Array(N), pick = new Int32Array(N);
    for (let x = Math.max(a.low, d - b.high); x <= Math.min(a.high, d - b.low); x++) {
      const da = Math.max(0, x - a.free), db = Math.max(0, d - x - b.free), c = ca * x + cb * (d - x);
      for (let i = 0; i + da <= a.budget; i++) for (let j = 0; j + db <= b.budget; j++) {
        const s = i * W + j, e = (i + da) * W + j + db;
        if (best[s] + c < next[e]) { next[e] = best[s] + c; from[e] = s; pick[e] = x; }
      }
    }
    best = next; back.push([from, pick]);
  }
  let s = 0; for (let i = 1; i < N; i++) if (best[i] < best[s]) s = i;
  if (best[s] === Infinity) return null;
  const cool = []; for (let t = back.length - 1; t >= 0; t--) { cool[t] = back[t][1][s]; s = back[t][0][s]; }
  return { cool, cost: evaluate(p, cool).cost };
}

/**
 * The set of hours that is hardest to serve. For any set S a site can give at most the smaller of its ceilings
 * over S, and its steady cooling over S plus its whole store. Returns the worst S and by how much it falls short
 * (negative or zero: the day fits).
 */
export function tightestHours(p) {
  let worst = { short: -Infinity };
  const spare = p.sites.map((s) => s.budget - p.demand.length * Math.max(0, s.low - s.free));
  for (let k = 0; k < 2 ** p.sites.length; k++) {
    const byStore = p.sites.map((_, i) => (k >> i) & 1), each = p.sites.reduce((n, s, i) => n + (byStore[i] ? Math.min(s.high, Math.max(s.low, s.free)) : s.high), 0);
    const hours = p.demand.flatMap((d, t) => (d > each ? [t] : [])), fixed = spare.reduce((n, s, i) => n + (byStore[i] ? s : 0), 0);
    const want = hours.reduce((n, t) => n + p.demand[t], 0), limit = each * hours.length + fixed;
    if (hours.length && want - limit > worst.short) worst = { hours, limit, want, short: want - limit };
  }
  return worst;
}
/** The most that a given set of hours can take, in quarters of a MWh. */
export function mostIn(p, hours) {
  return p.sites.reduce((n, s) => n + Math.min(s.high * hours.length, s.free * hours.length + s.budget), 0);
}

/**
 * The energy that no plan can beat, from a price for each hour and a toll for each store.
 * When it equals the energy of a plan that fits, that plan is proved best.
 */
export function lowerBound(p, prices, tolls) {
  let sum = Q(0);
  p.demand.forEach((d, t) => { sum = sum.add(Q(prices[t]).mul(d)); });
  p.sites.forEach((s, i) => {
    const toll = Q(tolls[i]), knee = Math.min(s.high, Math.max(s.low, s.free)); sum = sum.sub(toll.mul(s.budget));
    p.demand.forEach((_, t) => {
      const c = [s.low, knee, s.high].map((z) => s.slope.sub(prices[t]).mul(z).add(toll.mul(Math.max(0, z - s.free))));
      sum = sum.add(c.reduce((m, x) => (x.cmp(m) < 0 ? x : m)));
    });
  });
  return sum.div(PER_MWH);
}

/** The invented law for electricity per unit of IT work at a site whose sinks sit at T °C: 1 + (T - 18) / (28 × 12). */
export const slope = (T) => Q(1).add(Q(T - 18, 28 * 12));
/** Lowest load in MW at which a site makes enough heat to run its own chiller, or null if it never does. */
export function lowestLoad(T, { fixed, capture = 0.85, cop = 0.62 }) {
  const c = (cop * (58 - T) * 12) / ((T - 18) * 28), gain = capture * (1 + c) - 1;
  return gain > 0 ? fixed / gain : null;
}
