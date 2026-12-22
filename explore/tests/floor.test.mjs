import test from 'node:test';
import assert from 'node:assert/strict';
import facts from '../data/facts.js';
import { FLOOR, RUPTURE, SQUEEZE, thickness, deadMass, recovery, energy, cassette, thrustLine, arch, judge, walking, stiffness, shear, DUCT, bareLimit, firstLoad } from '../js/models/floor.js';

const f = facts.floors.funicular_cassette_9mx3m_313psf, vib = facts.floors.dg11_vibration_benchmark;
const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} against ${b}`);

test('concrete, mass, pull and energy match the certificate', () => {
  near(thickness(), f.equivalent_concrete_thickness_mm, 0.005);
  near(100 * (1 - thickness() / 310), f.concrete_volume_reduction_vs_310mm_pt_pct, 0.005);
  near(deadMass(), f.dead_mass_kg_m2, 0.005);
  near(recovery(175), f.fe_sma_recovery_stress_MPa, 0.005);
  near(energy(175), f.joule_activation_energy_per_27m2_cassette_kWh, 0.0005);
});
test('the tightened floor matches the certificate at the design load', () => {
  const c = cassette();
  near(c.H, f.H_arch_service_kN, 0.005); near(c.M, f.M_crown_residual_service_kNm, 0.0005);
  near(c.squeeze, f.fc_crown_service_MPa, 0.0005); near(SQUEEZE, f['fc_service_limit_0.45fc_MPa'], 1e-9); near(RUPTURE, f.concrete_rupture_modulus_fr_MPa, 0.0005);
  near(cassette({ tie: 'glass' }).tension, f.passive_gfrp_tie_crown_tensile_stress_MPa, 0.005);
});
test('walking check matches the certificate, tight and slack', () => {
  near(stiffness() / 1e6, f.EI_2way_dyn_MNm2_per_m, 0.0005);
  for (const [tight, c] of [[true, vib.active_prestressed_cassette], [false, vib.passive_cracked_shell_fails]]) {
    const w = walking({ tight }); near(w.f, c.fn_Hz, 0.0005); near(w.a, c.ap_pct_g, 0.00005); near(w.W, c.W_modal_kN, 0.005);
  }
});
test('racks on one half push the force line as far out as the later result says', () => {
  const late = facts.since.find((s) => s.id === 'half_bay_pattern').since, c = cassette({ half: true });
  near(c.quarter.e, late.eccentricity_mm, 0.005); near(c.kern, late.rib_kern_mm, 0.005);
  near((thrustLine(0.25, { half: true }) - arch(0.25)) * 1000, late.eccentricity_mm, 0.005);
});
test('each state the visitor can reach is what the sums say', () => {
  assert.equal(judge({ T: 20 }).state, 'cracked');
  assert.equal(judge({ T: 175 }).state, 'tight');
  assert.equal(judge({ T: 175, half: true }).state, 'bends');
  assert.equal(judge({ T: 175, live: 35 }).state, 'crushed');
  assert.equal(judge({ T: 175, live: 22 }).state, 'over');
  assert.equal(judge({ T: 175, live: 0 }).state, 'tooTight');
  assert.equal(judge({ T: 20, live: 0 }).state, 'tight');
});
test('crown drop follows from the spread of the ends', () => {
  // The unit-crown shape of MECHANICS.md upstream: a = 128 f / (25 L), spread = a times drop.
  const c = cassette({ T: 20 }); near(c.drop * (128 * FLOOR.rise) / (25 * FLOOR.L), c.spread, 1e-9);
  assert.ok(c.drop > cassette().drop);
});
test('figures written into the text are the ones the sums give', () => {
  near(shear(FLOOR.L / 4), f.V_quarter_mep_demand_uls_kN, 0.005);
  const late = facts.since.find((s) => s.id === 'duct_hole_shear').since;
  near(shear(FLOOR.L / 2 - DUCT), 317, 0.5); assert.ok(shear(FLOOR.L / 2 - DUCT) > late.capacity_kN);
  // An empty floor warmed to 79 °C is whole and at 81 °C it is not. At the full 175 °C it needs about 5.6 kPa on it.
  assert.equal(judge({ T: 79, live: 0 }).state, 'tight'); assert.equal(judge({ T: 81, live: 0 }).state, 'tooTight');
  assert.equal(judge({ T: 175, live: 5.5 }).state, 'tooTight'); assert.equal(judge({ T: 175, live: 5.6 }).state, 'tight');
  assert.equal(bareLimit(), 79); assert.equal(bareLimit(-FLOOR.sdl), 73); assert.equal(firstLoad(), 5.6);
  near(cassette({ T: 20 }).drop, 107, 0.6); near(cassette().drop, 14, 0.5);
  // Carbon with the ordinary slab poured in our mix (132 kg a cubic metre, as upstream has it)
  const c = facts.floors.embodied_carbon_and_eis_leak_twin; near(100 * (1 - c.ai_datacenter_313psf_funi_kgCO2e_m2 / (0.31 * 132 + 24.5)), 41, 0.5);
});
test('warming in two goes, with the racks put on in between, cracks nothing at any step', () => {
  const whole = (o) => assert.ok(cassette(o).tension <= RUPTURE, JSON.stringify(o));
  for (let T = 20; T <= bareLimit(); T++) whole({ T, live: 0 });
  for (let live = 0; live <= FLOOR.live; live++) whole({ T: bareLimit(), live });
  for (let T = bareLimit(); T <= FLOOR.warm; T++) for (const live of [firstLoad(), FLOOR.live]) whole({ T, live });
});
