import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import * as M from '../js/models/sinks.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, c = F.campus.plant.second_law, n = F.campus.network_first_look, r = F.campus.plant.pue_reproduction;

test('design temperatures are the ones in the certificate', () => { assert.deepEqual([M.DRIVE, M.CHILLED, M.DESIGN, M.PLATE], [d.T_drive_supply_C, d.T_chilled_water_C, d.T_recooling_design_C, d.P_it_MW]); });
test('the reversible limit matches at every temperature', () => {
  for (const [t, v] of Object.entries(c.reversible_COP_by_recooling_C.chilled_18C)) near(M.reversible(+t), v, 5e-4);
  for (const [t, v] of Object.entries(c.reversible_COP_by_recooling_C.chilled_15C)) near(M.reversible(+t, 58, 15), v, 5e-4);
});
test('the warmest sink matches, and sits exactly where the limit is the claimed COP', () => {
  near(M.warmestSink(), d.T_recooling_max_for_design_cop_C, 0.005); near(M.warmestSink(0.62, 58, 15), c.max_recooling_C_at_chilled_15C, 0.005);
  near(M.reversible(M.warmestSink()), 0.62, 1e-9);
});
test('every site in the first look at a network matches', () => {
  near(M.SHARE, n.share_of_reversible_cop_at_design, 5e-5);
  for (const s of n.sites) { near(M.realCop(s.recooling_C), s.sorption_cop, 5e-4); if (s.load_floor_MW === null) assert.ok(!(M.floorAt(s.recooling_C) <= 10)); else near(M.floorAt(s.recooling_C), s.load_floor_MW, 5e-4); }
});
test('full load stops being enough between 40 and 41 degrees', () => { const t = M.lastSink(); assert.ok(t > 40 && t < 41); near(M.floorAt(t), 10, 1e-6); });
test('heat to the wells matches, by the hour and by the year', () => {
  const q = M.toWells(10, d.Q_energy_piles_MW, d.Q_sky_roof_peak_MW); near(q, r.Q_ates_MW, 6e-4); near(M.perYear(q), r.annual_heat_to_aquifer_GWh_th, 0.006);
});
test('water the wells must carry', () => { near(M.litresPerSecond(r.Q_ates_MW, 10), 230, 0.5); });
test('what the panel prints is what the certificate says', async () => {
  const s = (await import('../js/stations/sinks.js')).default, text = JSON.stringify([s.value, s.hood, s.sure]);
  for (const v of [`${r.Q_ates_MW.toFixed(2)} MW`, `${d.Q_energy_piles_MW} MW`, `${d.Q_sky_roof_peak_MW} MW`, `${d.T_recooling_max_for_design_cop_C} °C`, `${c.max_recooling_C_at_chilled_15C} °C`, `${Math.round(r.annual_heat_to_aquifer_GWh_th)} GWh`]) assert.ok(text.includes(v), v);
});
