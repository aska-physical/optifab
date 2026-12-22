// The exact gate, the plant model and the step over designs, ported line by line from formal/tests/oracle.py.
// Integers only. The model multiplies watts by parts per million twice over, which reaches 10^25, far past
// what an ordinary JavaScript number holds exactly, so every product here, and every number a decision turns on,
// is a BigInt. Margins and scores are handed back as ordinary numbers, for showing.

export const GENES = ['pcm_kwh', 'capture_ppm', 'wall_u_mw', 'floor_kw', 'shed_ppm'];
export const TOP = 10_000_000; // what a margin reads when its capacity is not positive, or its ratio is above ten
export const MOVING = ['sorption_drive_heat', 'load_floor', 'outage_ride_through'];

const B = BigInt, M = 1_000_000n;
const floorDiv = (a, b) => { const q = a / b; return a % b !== 0n && (a < 0n) !== (b < 0n) ? q - 1n : q; };
const ceilDiv = (a, b) => floorDiv(a + b - 1n, b);
/** A design as named genes, from the five numbers a ledger entry holds. */
export const genome = (a) => Object.fromEntries(GENES.map((k, i) => [k, a[i]]));
export const list = (g) => GENES.map((k) => g[k]);

// ------------------------------------------------------------------------- the gate
const sq = (x) => x * x, least = (a) => a.reduce((m, x) => (x < m ? x : m));
export const distSq = (base, cand) => base.reduce((s, b, i) => s + sq(B(cand[i]) - B(b)), 0n);
/** The room left to the nearest limit. Takes ordinary numbers or BigInts, not a mix. */
export const headroom = (limit, base) => (base.length ? least(base.map((b) => limit - b)) : 0);

/** Returns [verdict, remaining budget]. A refused step spends nothing. */
export function gate(base, cand, radius, budget, cost) {
  if (cost <= 0) return ['cost', budget];
  if (budget < cost) return ['budget', budget];
  if (base.length !== cand.length || !base.length) return ['shape', budget];
  if (radius < 0) return ['radius', budget];
  if (sq(B(radius)) < distSq(base, cand)) return ['distance', budget];
  return ['ok', budget - cost];
}
export const posDistSq = (base, cand) => base.reduce((s, b, i) => s + (cand[i] > b ? sq(B(cand[i]) - B(b)) : 0n), 0n);
/** The second gate: only moves towards a limit count, and a plant past a limit may be repaired. */
export function gateAsymmetric(limit, base, cand, budget, cost) {
  if (cost <= 0) return ['cost', budget];
  if (budget < cost) return ['budget', budget];
  if (base.length !== cand.length || !base.length) return ['shape', budget];
  const r = headroom(limit, base);
  if (r < 0) return r < headroom(limit, cand) && cand.every((c, i) => c <= Math.max(base[i], limit)) ? ['okRecovery', budget - cost] : ['noImprovement', budget];
  return sq(B(r)) < posDistSq(base, cand) ? ['distance', budget] : ['ok', budget - cost];
}

// ------------------------------------------------------------------ the plant model
const FULL = B(TOP);
const ppm = (num, den) => { if (den <= 0n) return FULL; const v = ceilDiv(M * num, den); return v > FULL ? FULL : v; };
/** Heat that is there whatever the servers do: walls, roof and overheads. In microwatts. */
export const qFix = (p, g) => (B(p.ua_roof_mw_k) + B(g.wall_u_mw) * B(p.wall_area_m2)) * B(p.dt_mk) + B(p.other_w) * M;
const driveNum = (p, g) => ((M - B(g.capture_ppm)) * (B(p.p_it_w) * M) + M * qFix(p, g)) * M;
const driveDen = (p, g) => B(p.cop_ppm) * B(g.capture_ppm) * (B(p.p_it_w) * M);
const coolGain = (p, g) => (M + B(p.cop_ppm)) * B(g.capture_ppm) - M * M;
const outageNum = (p, sc, g) => (B(p.p_it_w) * (M - B(g.shed_ppm)) + qFix(p, g)) * B(sc.outage_min);
const outageDen = (g) => 60_000_000_000n * B(g.pcm_kwh);

function movingExact(p, sc, g) {
  const gain = coolGain(p, g);
  const floor = gain <= 0n || g.floor_kw <= 0 ? FULL : ppm(qFix(p, g) * 1000n, gain * B(g.floor_kw));
  return [ppm(driveNum(p, g), driveDen(p, g)), floor, ppm(outageNum(p, sc, g), outageDen(g))];
}
const marginsExact = (p, sc, g) => [...p.fixed.map(B), ...movingExact(p, sc, g)];
/** The three margins that move with the genes, in parts per million of the limit. */
export const movingMargins = (p, sc, g) => movingExact(p, sc, g).map(Number);
/** All fourteen: the eleven certified constants, then the three that move. */
export const margins = (p, sc, g) => marginsExact(p, sc, g).map(Number);

const utility = (p, x) => x * B(p.loop_cop_milli) + (x - B(p.passive_w) * M) * 1000n + (B(p.aux_w) + B(p.other_w)) * M * B(p.loop_cop_milli);
function objectiveExact(p, sc, g) {
  const full = B(p.p_it_w) * M, low = B(sc.low_demand_fraction_ppm) * B(p.p_it_w), fl = B(g.floor_kw) * 1_000_000_000n;
  const itLow = low > fl ? low : fl, shed = B(g.shed_ppm) * B(p.p_it_w);
  const tFull = B(sc.hours_per_year - sc.low_demand_hours) * 60n, tLow = B(sc.low_demand_hours) * 60n, tOut = B(sc.outage_min) * B(sc.outages_per_year);
  const useful = full * tFull + low * tLow - shed * tOut;
  const used = utility(p, full) * tFull + utility(p, itLow) * tLow - (utility(p, full) - utility(p, full - shed)) * tOut;
  return used <= 0n ? 0n : floorDiv(M * useful * B(p.loop_cop_milli), used);
}
/** Useful computing energy over electricity bought, for the scenario year, in parts per million. */
export const objective = (p, sc, g) => Number(objectiveExact(p, sc, g));
export const inBounds = (lo, hi, g) => GENES.every((k) => lo[k] <= g[k] && g[k] <= hi[k]);
export const outOfBounds = (lo, hi, g) => GENES.filter((k) => g[k] < lo[k] || g[k] > hi[k]);

/** One generation over designs. `state` is { held, budget }. Returns { state, verdict } with the working. */
export function designStep(p, sc, limit, state, cand) {
  const { held, budget } = state, base = marginsExact(p, sc, held), candM = marginsExact(p, sc, cand), radius = headroom(B(limit), base);
  const [verdict, remaining] = gate(base, candM, radius, budget, 1), oHeld = objectiveExact(p, sc, held), oCand = objectiveExact(p, sc, cand);
  let name;
  if (GENES.every((k) => cand[k] === held[k])) name = 'same';
  else if (!inBounds(p.lo, p.hi, cand)) name = 'bounds';
  else if (verdict !== 'ok') name = verdict;
  else if (oCand < oHeld) name = 'worse';
  else if (oCand === oHeld && headroom(B(limit), candM) <= radius) name = 'headroom';
  else name = 'ok';
  return { state: name === 'ok' ? { held: cand, budget: remaining } : state, verdict: name, base: base.map(Number), cand: candM.map(Number), radius: Number(radius), distance: Math.sqrt(Number(distSq(base, candM))), etaBefore: Number(oHeld), eta: Number(oCand) };
}

/** Replay a recorded run. Each row says what was recorded, what comes out now, and whether they agree. */
export function replay(model, run) {
  let state = { held: genome(run.start), budget: model.budget };
  return run.entries.map((e) => {
    const r = designStep(model.plant, model.scenario, model.limit, state, genome(e.design)), before = state;
    state = r.state;
    return { ...r, before, match: r.verdict === e.verdict && r.eta === e.eta && state.budget === e.budget, recorded: e };
  });
}

/** A hostile program: random designs, half of them wild and half close to the design held. Seeded, so it repeats. */
export function* attack(model, start, n = 3000, seed = 7) {
  let s = seed >>> 0;
  const rnd = () => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return s / 4294967296; };
  const step = { pcm_kwh: 100, capture_ppm: 5000, wall_u_mw: 4, floor_kw: 20, shed_ppm: 25000 }, { lo, hi } = model.plant;
  let state = { held: start, budget: model.budget };
  for (let i = 0; i < n; i++) {
    const cand = { ...state.held }, wild = rnd() < 0.5;
    for (const k of GENES) if (rnd() < 0.5) cand[k] = wild ? Math.round(lo[k] - 50 + rnd() * (hi[k] - lo[k] + 100)) : state.held[k] + (Math.floor(rnd() * 7) - 3) * step[k];
    const r = designStep(model.plant, model.scenario, model.limit, state, cand); state = r.state;
    yield { ...r, proposal: cand };
  }
}

// ------------------------------------------------------- the same design in builders' units
/** How long the store carries a full power cut, in minutes, counting the walls and lights too. */
export const rideMinutes = (p, g) => (g.pcm_kwh * 60) / ((p.p_it_w * (1 - g.shed_ppm / 1e6) + Number(qFix(p, g)) / 1e6) / 1000);
/** The least server load that still makes enough heat to run the cooling, in kW. Infinity when none does. */
export const selfCoolingFloor = (p, g) => { const gain = Number(coolGain(p, g)) / 1e12; return gain <= 0 ? Infinity : Number(qFix(p, g)) / 1e9 / gain; };

/** The biggest share of the way towards the best design that the gate will take in one go. For the careful button. */
export function carefulStep(model, state, best) {
  const go = (t, keys) => Object.fromEntries(GENES.map((k) => [k, keys.includes(k) ? Math.round(state.held[k] + (best[k] - state.held[k]) * t) : state.held[k]]));
  for (const keys of [GENES, GENES.filter((k) => k !== 'floor_kw'), ['floor_kw']]) for (let t = 1; t > 0.015; t *= 0.86) {
    const cand = go(t, keys);
    if (designStep(model.plant, model.scenario, model.limit, state, cand).verdict === 'ok') return cand;
  }
  return null;
}

/** The plant frame: sixteen float32 values, little end first, 64 bytes. The layout is Weft's. */
export function encodeFrame(values) { const v = new DataView(new ArrayBuffer(64)); for (let i = 0; i < 16; i++) v.setFloat32(i * 4, values[i], true); return new Uint8Array(v.buffer); }
export function decodeFrame(bytes) { const v = new DataView(bytes.buffer, bytes.byteOffset, 64); return Array.from({ length: 16 }, (_, i) => v.getFloat32(i * 4, true)); }
/** The frame at the design point: twelve margins, then the store, the load, the recooling temperature and the time. */
export const designFrame = (facts) => [...facts.campus.margins.vector.map((m) => m.utilisation), facts.campus.plant.thermal_budget.pcm_budget_kWh_th, facts.model.plant.p_it_w / 1e6, facts.campus.plant.second_law.certificate_recooling_design_C, 0];
