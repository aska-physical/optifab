import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import * as W from '../js/models/wall.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_2_vibro_thermal_sandwich_wall;

test('heat leaks match the certificate', () => {
  near(W.uValue(W.WALLS.carbon), d.U_wall_cfrp_W_m2K, 0.00005); near(W.uValue(W.WALLS.ordinary), d.U_wall_steel_pcsp_W_m2K, 0.0005);
  near(W.uValue(W.WALLS.ordinary) / W.uValue(W.WALLS.carbon), 17.5, 0.05);
});
test('pins alone: steel triples the ordinary leak, the carbon grid adds under 3 per cent', () => {
  const u = (k) => W.uValue(W.WALLS[k]);
  near(u('ordinary') / u('ordinaryNoPins'), 3.02, 0.01); near(u('carbon') / u('oursNoPins'), 1.026, 0.001); near(u('steel') / u('carbon'), 5.67, 0.01);
});
test('the temperatures through each wall add up', () => {
  for (const w of Object.values(W.WALLS)) { const t = W.faces(w, 45, 25); near(t.at(-1) - 25, W.uValue(w) * 20 * 0.13, 1e-9); }
});
test('noise, weight and the time the air stays cold match', () => {
  near(W.quieter(d.nrc_poraver_helmholtz), d.hall_reverberant_noise_reduction_dBA, 0.005); near(W.MASS, d.wall_mass_kg_m2, 0.005);
  near(W.lasts(true), d.passive_ride_through_with_mpcm_min, 0.005); near(W.lasts(false), d.passive_ride_through_air_only_min, 0.005);
});
test('at full load the air gets twice the heat and lasts half as long', () => {
  assert.equal(W.LEAK_FULL, F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling.Q_air_rdhx_MW * 1000);
  near(W.lasts(true, W.LEAK_FULL), 14.15, 0.005); near(W.lasts(false, W.LEAK_FULL), 0.89, 0.005); near(W.lasts(true, 1713), 12.4, 0.05);
  for (const l of [true, false]) near(W.aisle(W.lasts(l, W.LEAK_FULL), l, W.LEAK_FULL), W.LIMIT, 1e-9);
});
test('the temperature curve reaches 35 C at the certified time and pauses while the wax melts', () => {
  for (const l of [true, false]) near(W.aisle(W.lasts(l), l), W.LIMIT, 1e-9);
  near(W.aisle(15, true), W.MELTS_AT, 1e-9); near(W.melted(W.lasts(true)), 1, 1e-9); near(W.melted(0), 0, 1e-9);
});
