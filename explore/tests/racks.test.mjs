import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { PUE, GRID, FREED, IT, RACKS, RACK_MW, most, mostRacks, fits, draw, overhead, water, coolingOrdinary, coolingOurs } from '../js/models/racks.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, p = F.campus.plant, s = p.substation;

test('both power shares match the certificate', () => {
  near(PUE.ordinary, p.pue_reproduction.PUE_conventional_reproduced, 0.000006); near(PUE.ours, p.pue_reproduction.PUE_funi_reproduced, 0.000006);
  near(PUE.ordinary, d.PUE_conventional, 0.0005); near(PUE.ours, d.PUE_funi_frame, 0.0005); near(GRID, 13.8, 0.005);
  near((1 - coolingOurs / coolingOrdinary) * 100, d.cooling_electricity_reduction_pct, 0.005);
});
test('freed power and the extra server load match', () => {
  near(FREED, s.freed_utility_power_MW, 0.0006); near(FREED, d.freed_substation_power_MW, 0.006);
  near(most('ours') - IT, s.extra_it_if_all_overhead_scales_MW, 0.0006); near(most('ours', 'loop') - IT, s.extra_it_if_auxiliaries_are_fixed_MW, 0.0006);
  near(most('ours') - IT, d.extra_it_power_at_fixed_supply_low_MW, 0.005); near(most('ours', 'loop') - IT, d.extra_it_power_at_fixed_supply_high_MW, 0.005);
});
test('the full load uses the whole connection and no more', () => {
  near(draw(IT, 'ordinary'), GRID, 1e-9); near(draw(most('ours'), 'ours'), GRID, 1e-9); near(draw(most('ours', 'loop'), 'ours', 'loop'), GRID, 1e-9);
  near(overhead(IT, 'ours'), overhead(IT, 'ours', 'loop'), 1e-12);
});
test('racks that fit', () => {
  const f = (n, k) => fits(n * RACK_MW, k);
  assert.equal(f(RACKS, 'ordinary'), 'yes'); assert.equal(f(RACKS + 1, 'ordinary'), 'no');
  assert.equal(f(RACKS + 34, 'ours'), 'yes'); assert.equal(f(RACKS + 35, 'ours'), 'maybe'); assert.equal(f(RACKS + 36, 'ours'), 'no');
});
test('a better ordinary chiller carries more racks on the same connection', () => {
  assert.deepEqual([3, 4, 5, 6].map((c) => mostRacks('ordinary', 'all', c)), [120, 127, 132, 136]); assert.equal(mostRacks('ours'), 154); assert.equal(mostRacks('ours', 'loop'), 155);
  for (const c of [4, 5, 6]) { const m = most('ordinary', 'all', c); near(draw(m, 'ordinary', 'all', c), GRID, 1e-9); assert.equal(fits(m * 1.001, 'ordinary', c), 'no'); }
});
test('water matches', () => near(water(IT), d.potable_water_saved_million_L_yr, 0.005));
