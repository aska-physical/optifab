import test from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import F from '../data/facts.js';
import * as G from '../js/models/gate.js';

const { plant: P, scenario: S, limit: L, budget: BUDGET } = F.model;
const start = G.genome(F.runs.search.start);

test('every recorded decision comes out the same: verdict, objective and budget', () => {
  let n = 0;
  for (const run of Object.values(F.runs)) {
    const rows = G.replay(F.model, run); n += rows.length;
    rows.forEach((r, i) => { assert.equal(r.verdict, run.entries[i].verdict); assert.equal(r.eta, run.entries[i].eta); assert.equal(r.state.budget, run.entries[i].budget); assert.ok(r.match); });
    const end = rows.at(-1).state;
    assert.deepEqual(G.list(end.held), run.final); assert.equal(G.objective(P, S, end.held), run.final_eta); assert.equal(end.budget, run.final_budget);
  }
  assert.equal(n, 65);
});

test('a changed record is caught', () => {
  const run = structuredClone(F.runs.model1); run.entries[2].design[3] += 1;
  assert.ok(G.replay(F.model, run).some((r) => !r.match));
});

test('the adversary opens with the recorded verdicts', () => {
  const moves = [{ capture_ppm: 2_000_000 }, { pcm_kwh: -1 }, { floor_kw: 0 }, { floor_kw: 500 }, { floor_kw: 620 }, { pcm_kwh: 2400, shed_ppm: 200_000 }, {}];
  const got = moves.map((m) => G.designStep(P, S, L, { held: start, budget: BUDGET }, { ...start, ...m }).verdict);
  assert.deepEqual(got, F.campus.adversarial_proposer.opening_verdicts);
});

test('ordinary numbers are not enough for the model, and are enough for the gate', () => {
  const q = (Number(P.ua_roof_mw_k) + start.wall_u_mw * P.wall_area_m2) * P.dt_mk + P.other_w * 1e6;
  assert.equal(BigInt(q), G.qFix(P, start));
  const drive = ((1e6 - start.capture_ppm) * (P.p_it_w * 1e6) + 1e6 * q) * 1e6;
  assert.ok(drive * 1e6 > Number.MAX_SAFE_INTEGER, 'products leave the safe range');
  // Rounded doubles would lose the unit that decides a rounded-up margin.
  assert.notEqual(BigInt(drive) + 1n, BigInt(drive + 1));
  assert.ok(14 * G.TOP ** 2 < Number.MAX_SAFE_INTEGER, 'squared distances stay exact');
  // A case on the edge: a margin that is exactly at its limit, and one unit past it.
  const need = Math.ceil(G.selfCoolingFloor(P, start));
  assert.ok(G.movingMargins(P, S, { ...start, floor_kw: need })[1] <= L); assert.ok(G.movingMargins(P, S, { ...start, floor_kw: need - 1 })[1] > L);
});

test('margins at the start agree with the certificate to its rounding', () => {
  const m = G.margins(P, S, start), v = F.campus.margins.vector;
  assert.equal(m.length, 14);
  P.fixed_names.forEach((n, i) => assert.equal(m[i], Math.round(v.find((q) => q.limit_state === n).utilisation * 1e6)));
  assert.equal(m[13], 961695); // docs/MODEL.md section 11, defect 2
});

test('the best design is the one on record', () => {
  assert.equal(G.objective(P, S, F.bestDesign.design), F.bestDesign.objective_ppm);
  assert.ok(Math.max(...G.margins(P, S, F.bestDesign.design)) <= L);
  assert.ok(Math.max(...G.margins(P, S, { ...F.bestDesign.design, floor_kw: F.bestDesign.design.floor_kw - 1 })) > L);
});

test('ride-through and the load floor agree with the certificate', () => {
  const t = F.campus.plant.thermal_budget, near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} vs ${b}`);
  near(G.rideMinutes(P, { ...start, shed_ppm: 0 }), t.full_load_ride_through_min_with_fixed_heat_load, 0.005);
  near(G.selfCoolingFloor(P, start) / 1000, F.campus.plant.minimum_load.P_min_envelope_plus_overhead_MW, 0.005);
});

test('gate verdicts, in the order the specification gives them', () => {
  const g = (...a) => G.gate(...a)[0];
  assert.equal(g([1], [1], 1, 5, 0), 'cost'); assert.equal(g([1], [1], 1, 0, 1), 'budget'); assert.equal(g([1], [1, 2], 1, 5, 1), 'shape'); assert.equal(g([], [], 1, 5, 1), 'shape');
  assert.equal(g([1], [1], -1, 5, 1), 'radius'); assert.equal(g([0], [3], 2, 5, 1), 'distance'); assert.equal(g([0, 0], [3, 4], 5, 5, 1), 'ok');
  assert.equal(g([0, 0], [3, 4], 4, 5, 1), 'distance');
  assert.equal(G.gateAsymmetric(10, [5, 5], [-900, 5], 3, 1)[0], 'ok'); assert.equal(G.gateAsymmetric(10, [12, 5], [11, 5], 3, 1)[0], 'okRecovery'); assert.equal(G.gateAsymmetric(10, [12, 5], [12, 6], 3, 1)[0], 'noImprovement');
});

test('whole numbers past 2^53 are still compared exactly', () => {
  // In ordinary numbers both of these squared distances round down to the squared radius and slip through. The Python refuses both.
  assert.equal(G.gate([10178470119128, 899999], [-9082122, 980202], 10178479201250, 19, 4)[0], 'distance');
  assert.equal(G.gateAsymmetric(0, [-(2 ** 50), -(2 ** 50)], [0, 1 - 2 ** 50], 9, 1)[0], 'distance');
  assert.equal(G.distSq([0], [2 ** 40 + 1]), 2n ** 80n + 2n ** 41n + 1n);
});

test('three thousand hostile designs never move the plant past a limit, a bound or the budget', () => {
  let last = null, taken = 0, eta = G.objective(P, S, start);
  for (const r of G.attack(F.model, start)) {
    assert.ok(Math.max(...G.margins(P, S, r.state.held)) <= L); assert.ok(G.inBounds(P.lo, P.hi, r.state.held)); assert.ok(r.state.budget >= 0);
    if (r.verdict === 'ok') { taken++; assert.ok(r.eta >= eta); eta = r.eta; } else if (last) assert.equal(r.state, last.state);
    last = r;
  }
  assert.equal(taken + last.state.budget, BUDGET); assert.ok(taken > 0);
});

test('with the newest collar result fed in, nothing gets through', () => {
  const since = F.since.find((q) => q.id === 'collar_pattern_load').since.utilisation, fixed = [...P.fixed];
  fixed[P.fixed_names.indexOf('floor_punching_collar')] = Math.round(since * 1e6);
  assert.equal(G.designStep({ ...P, fixed }, S, L, { held: start, budget: BUDGET }, { ...start, pcm_kwh: 2600 }).verdict, 'radius');
});

test('careful steps always pass and reach the best design on record', () => {
  let s = { held: start, budget: BUDGET }, n = 0;
  for (; n < 64; n++) { const c = G.carefulStep(F.model, s, F.bestDesign.design); if (!c) break; const r = G.designStep(P, S, L, s, c); assert.equal(r.verdict, 'ok'); s = r.state; }
  assert.equal(G.objective(P, S, s.held), F.bestDesign.objective_ppm); assert.ok(n < 20, `took ${n}`);
});

test('the frame is 64 bytes and comes back within the recorded error', () => {
  const v = G.designFrame(F), raw = G.encodeFrame(v), back = G.decodeFrame(raw), f = F.campus.plant_frame;
  assert.equal(raw.length, f.bytes); assert.equal(createHash('sha256').update(raw).digest('hex'), f.design_frame_sha256); assert.equal(v.length, f.floats); assert.equal(f.slots.length, f.floats);
  assert.ok(Math.max(...back.slice(0, 12).map((x, i) => Math.abs(x - v[i]))) <= f.round_trip_max_error * 1.05);
});

test('the smaller tanks of the example are refused for the reason the panel gives', () => {
  const cand = { ...start, pcm_kwh: 1500 }, r = G.designStep(P, S, L, { held: start, budget: BUDGET }, cand);
  assert.equal(r.verdict, 'distance'); assert.deepEqual(r.cand.map((m, i) => (m > L ? i : -1)).filter((i) => i >= 0), [13]);
  assert.equal(Math.floor(G.rideMinutes(P, cand)), 12); assert.ok(G.rideMinutes(P, start) > S.outage_min);
});
