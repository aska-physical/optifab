import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { compare, OURS, ORDINARY, COUNTS, LIMIT, shakingAtLimit, loadT, quake, QUAKE_S } from '../js/models/frame.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_4_top_down_seismic_cellular_frame;
const roof = F.frame.domain_1_funicular_radiative_roof.dead_mass_kg_m2, wall = F.frame.domain_2_vibro_thermal_sandwich_wall.wall_mass_kg_m2;
const x = compare(roof, wall);

test('weights and heights match the certificate', () => {
  near(x.ours.mass, d.structural_dead_mass_tonnes, 0.051); near(x.ordinary.mass, d.conv_structural_dead_mass_tonnes, 0.051);
  near((1 - x.ours.mass / x.ordinary.mass) * 100, d.structural_dead_mass_reduction_pct, 0.0051);
  near(OURS.height, d.total_building_height_m, 0.0051); near(ORDINARY.height - OURS.height, d.height_saved_vs_conv_m, 0.0051);
});
test('force and drift match the certificate', () => {
  near(x.ours.shear, d.seismic_base_shear_aska_kN, 0.051); near((1 - x.ours.shear / x.ordinary.shear) * 100, d.seismic_base_shear_reduction_pct, 0.0051);
  near(x.ours.drift, d.top_down_story_drift_aska_pct, 0.00051); near(x.ordinary.drift, d.top_down_story_drift_conv_unbraced_pct, 0.00051);
  assert.equal(LIMIT, d.risk_cat_iv_drift_limit_pct);
});
test('sway grows in step with shaking, and ours reaches the limit too', () => {
  const k = shakingAtLimit(x.ours.drift); near(k, 1.7774, 0.0001);
  near(compare(roof, wall, { shaking: k }).ours.drift, LIMIT, 1e-9);
  assert.ok(shakingAtLimit(x.ordinary.drift) < 0.25);
});
test('light alone is not enough: without the box of walls ours fails', () => { const o = compare(roof, wall, { boxed: false }).ours.drift; assert.ok(o > LIMIT && o < x.ordinary.drift); near(o, 2.677, 0.001); });
test('three of our shells weigh more than one ordinary one, two weigh less', () => assert.ok(3 * x.ours.mass > x.ordinary.mass && 2 * x.ours.mass < x.ordinary.mass));
test('the drawn quake peaks at one and ends still', () => { let m = 0; for (let t = 0; t < QUAKE_S; t += 0.01) m = Math.max(m, Math.abs(quake(t))); near(m, 1, 1e-6); assert.equal(quake(QUAKE_S), 0); });
test('any one extra count stays inside the limit, and any two go over', () => {
  const sway = (o) => compare(roof, wall, o).ours.drift, { roof: R, racks: K, strict: S, all } = COUNTS;
  near(sway(COUNTS.first), d.top_down_story_drift_aska_pct, 0.00051);
  for (const [o, want] of [[R, 0.696], [K, 0.938], [S, 0.844]]) { near(sway(o), want, 0.0006); assert.ok(sway(o) < LIMIT); }
  for (const [o, want] of [[{ ...R, ...K }, 1.071], [{ ...K, ...S }, 1.407], [{ ...R, ...S }, 1.044], [all, 1.607]]) { near(sway(o), want, 0.0006); assert.ok(sway(o) > LIMIT); }
  near(loadT(R) - loadT(), 1019.7, 0.05); near(loadT(), 2867.9, 0.05);
});
