import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import * as M from '../js/models/cooling.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, p = F.campus.plant, ml = p.minimum_load;

test('constants are the ones in the certificates', () => {
  assert.equal(M.COP, d.cop_ads_design); assert.equal(M.LOOP_COP, d.cop_loop_design);
  near(M.FIXED, ml.envelope_gain_MW + ml.other_overhead_MW, 1e-9); near(M.PASSIVE, p.pue_reproduction.passive_sinks_MW, 6e-4);
});
test('threshold and load floor match', () => {
  near(M.threshold(), d.alpha_liq_critical_for_self_cooling, 5e-5);
  near(M.loadFloor(0.85), ml.P_min_envelope_plus_overhead_MW, 5e-4);
  near(M.loadFloor(0.85, M.COP, ml.envelope_gain_MW), ml.P_min_envelope_only_MW, 5e-5);
  for (const [u, a] of Object.entries(ml.required_capture_fraction_by_utilisation)) near(M.captureNeeded(10 * u), a, 5e-5);
});
test('no load is enough below the threshold, and the floor is where the balance tips', () => {
  assert.equal(M.loadFloor(0.61), Infinity); assert.equal(M.balance(10, 0.61).selfCools, false);
  const f = M.loadFloor(0.85); assert.equal(M.balance(f * 1.001, 0.85).selfCools, true); assert.equal(M.balance(f * 0.999, 0.85).selfCools, false);
});
test('drive heat matches with and without the fixed heat', () => {
  near(M.balance(10, 0.85, M.COP, 0).drive, d.Q_drive_for_adsorption_MW, 5e-4); near(M.balance(10, 0.85).drive, ml.drive_heat_with_fixed_load_MW, 6e-4);
  near(M.balance(10, 0.85).water, d.Q_liquid_w45_MW, 1e-9);
});
test('electricity for cooling and both PUE values match', () => {
  near(M.pue(10, M.ours(10)), d.PUE_funi_frame, 5e-4); near(M.pue(10, M.ordinary(10)), d.PUE_conventional, 5e-4);
  near(M.pue(10, M.ours(10)), p.pue_reproduction.PUE_funi_reproduced, 1e-5); near(M.pue(10, M.ordinary(10)), p.pue_reproduction.PUE_conventional_reproduced, 1e-5);
  near((1 - M.ours(10) / M.ordinary(10)) * 100, d.cooling_electricity_reduction_pct, 0.005);
  near(M.ordinary(10) - M.ours(10), p.substation.freed_utility_power_MW, 5e-4);
});
test('an ordinary chiller runs out on the grid connection our design needs', () => {
  const g = M.ourSupply(10), P = M.ordinaryLoadOn(g); near(g, 10 * M.pue(10, M.ours(10)), 1e-9);
  near(P + M.ordinary(P) + M.OTHER, g, 1e-9); assert.ok(P < 10);
});
test('a better ordinary chiller narrows the gap', () => {
  near(M.ordinary(10, 6), 1.937, 5e-4); near(1 - M.ours(10) / M.ordinary(10, 6), 0.722, 5e-4);
  const g = M.ourSupply(10), P = M.ordinaryLoadOn(g, 6); near(P + M.ordinary(P, 6) + M.OTHER, g, 1e-9); assert.ok(P > M.ordinaryLoadOn(g) && P < 10);
});
test('what the panel prints is what the certificate says', async () => {
  const s = (await import('../js/stations/cooling.js')).default, text = JSON.stringify([s.value, s.site, s.hood]);
  for (const v of [`${Math.round(d.cooling_electricity_reduction_pct)}% less`, `${M.ours(10).toFixed(2)} MW against ${M.ordinary(10).toFixed(2)}`, `${Math.round((1 - M.ours(10) / M.ordinary(10, 6)) * 100)}% less`, String(d.PUE_funi_frame), d.PUE_conventional.toFixed(3), `${Math.round(d.potable_water_saved_million_L_yr)} million litres`, `${d.freed_substation_power_MW} MW less`, `${d.extra_it_power_at_fixed_supply_low_MW} to ${d.extra_it_power_at_fixed_supply_high_MW} MW`, `${(d.alpha_liq_critical_for_self_cooling * 100).toFixed(2)}%`, `${ml.P_min_envelope_plus_overhead_MW.toFixed(3)} MW`]) assert.ok(text.includes(v), v);
  near(10 * 8.76 * 1.8, d.potable_water_saved_million_L_yr, 0.005);
});
