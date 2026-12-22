import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import * as M from '../js/models/test.js';
import { punch, ORDINARY } from '../js/models/collar.js';
import { COUNTS } from '../js/models/frame.js';
import { cassette, RUPTURE } from '../js/models/floor.js';
import { strip, CRACK } from '../js/models/roof.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const f1 = F.frame.domain_1_funicular_radiative_roof, f2 = F.frame.domain_2_vibro_thermal_sandwich_wall, f4 = F.frame.domain_4_top_down_seismic_cellular_frame, f5 = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling;
const cas = F.floors.funicular_cassette_9mx3m_313psf, margin = (n) => F.campus.margins.vector.find((v) => v.limit_state === n);

test('the job: counts, warming energy and weights', () => {
  const j = M.job(F);
  assert.equal(j.pans, 93); assert.equal(j.trucks, 4); assert.equal(j.panWarmth_kWh, 8.712);
  near(j.panWarmth_kWh / M.PAN, cas.joule_activation_energy_kWh_m2, 5e-5);
  near((1 - j.concrete_m3 / j.otherConcrete_m3) * 100, cas.concrete_volume_reduction_vs_310mm_pt_pct, 0.01);
  near((1 - j.panel_t / j.otherPanel_t) * 100, f2['mass_reduction_vs_368kg_tiltup_pct'], 0.01); near(j.arch_t, 15.79, 0.01);
});
test('the build: a bare floor and a bare roof cannot take the full warm', () => {
  const w = M.warming(); assert.equal(w.empty_C, 79); assert.equal(w.bare_C, 73); near(w.floor_kPa, 5.57, 0.01); near(w.most_kPa, 13, 0.1); near(w.roof_kPa, 0.83, 0.005); near(w.roofStrip_t, 6.1, 0.05);
  assert.ok(cassette({ live: 0, T: 175 }).tension > RUPTURE && cassette({ live: w.floor_kPa + 0.01, T: 175 }).tension < RUPTURE); assert.ok(strip(0).pull > CRACK && strip(w.roof_kPa + 0.01).pull < CRACK);
  // Between the two warms the floor carries that first load without cracking underneath, but not the full 15 kPa
  assert.ok(cassette({ live: w.floor_kPa, T: w.bare_C }).tension < RUPTURE && cassette({ live: 15, T: w.bare_C }).tension > RUPTURE);
});
test('the ordinary floor has about four times the concrete, and is not four times as thick', () => { const j = M.job(F); near(j.otherConcrete_m3 / j.concrete_m3, 4.19, 0.01); });
test('the comparison masses used for the ordinary building are the certificate’s', () => {
  near((1 - f1.dead_mass_kg_m2 / M.OTHER_ROOF) * 100, f1.mass_reduction_vs_460kg_ballasted_roof_pct, 0.01);
  near((1 - cas.dead_mass_kg_m2 / M.OTHER_FLOOR) * 100, cas.dead_mass_reduction_vs_744kg_pt_pct, 0.01);
  near((M.PLAN * (M.OTHER_FLOOR + M.OTHER_ROOF) + 200 * 14.4 * M.OTHER_WALL) / 1000, f4.conv_structural_dead_mass_tonnes, 0.05);
});
test('tornado: suction, factored uplift and share of the tie-downs', () => {
  const t = M.tornado(F), m = margin('roof_tornado_uplift_factored');
  near(t.suction_kPa, 6.2, 5e-4); near(t.factored, m.demand, 1e-6); near(t.share, m.utilisation, 1e-5); assert.ok(t.ballastNet > 0); near(t.ballastNet, 154.1, 0.2);
});
test('earthquake: drift and base push', () => {
  const q = M.quake(F); near(q.ours, margin('storey_drift').demand, 5e-4); assert.ok(q.ours < q.limit && q.other > q.limit);
  near((1 - q.push / q.otherPush) * 100, f4.seismic_base_shear_reduction_pct, 0.005); near(q.push, f4.seismic_base_shear_aska_kN, 0.1); near(q.other, f4.top_down_story_drift_conv_unbraced_pct, 5e-4); near(q.lean_mm, 30.7, 0.05);
  // What the first sum leaves out, one thing at a time, then all of it
  for (const [k, x] of [['roof', 0.697], ['racks', 0.938], ['strict', 0.844], ['all', 1.607]]) near(M.quake(F, COUNTS[k]).ours, x, 0.001);
});
test('hot ground: the limit on the heat sink', () => {
  const s = F.campus.plant.second_law; near(M.warmestSink(0.62), f5.T_recooling_max_for_design_cop_C, 0.005);
  for (const [t, c] of Object.entries(s.reversible_COP_by_recooling_C.chilled_18C)) near(M.copLimit(+t), c, 5e-4);
  assert.ok(M.copLimit(42) < f5.cop_ads_design); near(M.copLimit(42), 0.586, 5e-4);
});
test('column heads: even load holds, one-sided load does not', () => {
  const c = M.columnHead(F), p = F.floors.aci318_punching_collar_313psf;
  near(c.ours, p.funi_floor_with_collar.utilization_active_collar, 5e-5); near(c.oneSide, F.since.find((s) => s.id === 'collar_pattern_load').since.utilisation, 5e-5);
  assert.ok(c.oneSide > 1 && c.ours < 1 && c.other > 1); near(c.other, 2.139, 0.001);
  const b = p.baseline_250mm_pt_uncollared_fails, own = punch(ORDINARY, 15); near(own.V, b.Vu_313psf_kN, 0.05); near(own.R, b.phi_Vc_uncollared_kN, 0.05); // the same sum gives the certificate's 250 mm slab
});
test('side by side agrees with the certificates', () => {
  const v = M.versus(F);
  near(v.height.other, 14.4, 1e-9); near((1 - v.weight.ours / v.weight.other) * 100, f4.structural_dead_mass_reduction_pct, 0.005);
  near((1 - v.power.ours / v.power.other) * 100, f5.cooling_electricity_reduction_pct, 0.01); near(v.power.other - v.power.ours, F.campus.plant.substation.freed_utility_power_MW, 0.001);
  near(v.water.other, 432000, 0.5); near(-10 * Math.log10(v.noise.energy), f2.hall_reverberant_noise_reduction_dBA, 1e-9);
  near((1 - v.carbon.ours / v.carbon.other) * 100, F.floors.embodied_carbon_and_eis_leak_twin.ai_datacenter_carbon_reduction_pct, 0.005);
  near(v.cold.ours * v.cold.oursTank / v.cold.otherTank, v.cold.other, 0.005); near(v.roofDepth.other, 2.4, 1e-9);
});
test('the notes in fairness to the ordinary building rebuild its own figures first', () => {
  const v = M.versus(F); near(M.chillerPower(f5.P_it_MW), v.power.other, 1e-3); near(v.power.better, 1.94, 0.005); assert.ok(v.power.better > v.power.ours);
  near(M.slabCarbon(), v.carbon.other, 0.005); near(v.carbon.sameMix, 65.4, 0.05); assert.ok(v.carbon.sameMix > v.carbon.ours);
  near(v.height.other - v.height.ours - v.height.fromRoof, 2 * (6 - 5.45), 1e-9);
});
test('a cone of the asked volume', () => { const r = M.coneRadius(775); near((Math.PI * r * r * 0.62 * r) / 3, 775, 1e-6); });
