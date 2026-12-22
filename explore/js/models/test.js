// Sums behind the three whole-building modes: Build it, Side by side and Test it.
// Pure functions of the facts and of the floor, roof, collar and frame models, checked against the certificates in explore/tests/modes.test.mjs.
import { bareLimit, cassette, RUPTURE, FLOOR } from './floor.js';
import { strip, tonnes, CRACK, Q_PLANT } from './roof.js';
import { punch, THICKER } from './collar.js';
import { compare } from './frame.js';
const G = 9.80665, K = 273.15;
const D = (F, n) => F.frame[Object.keys(F.frame).find((k) => k.startsWith(`domain_${n}`))];

export const PLAN = 2500, PAN = 27, NEST = 25, STRIP = 24 * 3, OTHER_ROOF = 460, OTHER_WALL = 368, OTHER_FLOOR = 744, OTHER_SLAB_MM = 310;
// How the certificates' own verifiers price the ordinary way: funi-frame verify.py (chillers) and funi-floors verify.py (kg of CO2).
const CHILLER_COP = 3, CHILLER_AUX_MW = 0.27, ORDINARY_MIX = 310, OUR_MIX = 132, SLAB_STEEL = 24.5;
/** Electricity for the ordinary cooling plant, MW, if its chillers move `cop` units of heat for each unit of electricity. */
export const chillerPower = (heat_MW, cop = CHILLER_COP) => heat_MW / cop + CHILLER_AUX_MW;
/** Carbon in 1 m² of the ordinary 310 mm slab, kg, for a concrete mix of `mix` kg per m³. */
export const slabCarbon = (mix = ORDINARY_MIX) => (OTHER_SLAB_MM / 1000) * mix + SLAB_STEEL;

/** How many of each thing the job needs, and what it weighs. */
export function job(F) {
  const c = F.floors.funicular_cassette_9mx3m_313psf, roof = D(F, 1), wall = D(F, 2), pans = Math.ceil(PLAN / PAN);
  return {
    pans, trucks: Math.ceil(pans / NEST),
    panWarmth_kWh: c.joule_activation_energy_per_27m2_cassette_kWh,
    concrete_m3: (c.equivalent_concrete_thickness_mm / 1000) * PLAN, otherConcrete_m3: (OTHER_SLAB_MM / 1000) * PLAN,
    arch_t: (roof.dead_mass_kg_m2 * STRIP) / 1000, panel_t: (wall.wall_mass_kg_m2 * 3 * 10.9) / 1000, otherPanel_t: (OTHER_WALL * 3 * 10.9) / 1000,
  };
}

/** Halve [a, b] until `test` changes from true to false. */
const edge = (a, b, test) => { for (let i = 0; i < 50; i++) { const m = (a + b) / 2; if (test(m)) a = m; else b = m; } return a; };
const floorCracks = (live, T) => { const c = cassette({ live, T }); return c.side === 'top' && c.tension > RUPTURE; };
/**
 * In what order the strips can be warmed, from the floor and roof models. An empty floor cracks on top if warmed past `empty_C`
 * with its finishes on, or `bare_C` before them, in whole degrees. It needs `floor_kPa` on it before the full warm, and a roof strip needs `roof_kPa`.
 */
export function warming() {
  const roof = edge(0, Q_PLANT, (q) => strip(q).pull > CRACK);
  return { empty_C: Math.floor(edge(20, FLOOR.warm, (T) => !floorCracks(0, T))), bare_C: Math.floor(edge(20, FLOOR.warm, (T) => !floorCracks(-FLOOR.sdl, T))), full_C: FLOOR.warm,
    floor_kPa: edge(0, FLOOR.live, (q) => floorCracks(q, FLOOR.warm)),
    // A floor that has only had the gentle warm cracks underneath if too much goes on before the full one.
    most_kPa: edge(0, FLOOR.live, (q) => cassette({ live: q, T: bareLimit(-FLOOR.sdl) }).tension <= RUPTURE), roof_kPa: roof, roofStrip_t: tonnes(roof), roofPlant_t: tonnes(Q_PLANT) };
}

/** Roof uplift on one 24 m by 3 m strip, kN. The suction is worked back from the certificate's own net uplift. */
export function tornado(F) {
  const r = D(F, 1), kPa = (kg) => (kg * G) / 1000;
  const suction = r.tornado_net_uplift_kN / STRIP + 0.9 * kPa(r.dead_mass_kg_m2);
  return { suction_kPa: suction, net: r.tornado_net_uplift_kN, factored: 1.5 * r.tornado_net_uplift_kN, hold: r.tornado_tiedown_capacity_kN,
    share: (1.5 * r.tornado_net_uplift_kN) / r.tornado_tiedown_capacity_kN, ballastNet: (suction - 0.9 * kPa(OTHER_ROOF)) * STRIP };
}

/** Sideways lean of a storey as a share of its height, in percent, and the push at the base, kN. `count` says what to add to the certificate's own sum, as in COUNTS in frame.js. */
export function quake(F, count = {}) {
  const q = D(F, 4), { ours, ordinary } = compare(D(F, 1).dead_mass_kg_m2, D(F, 2).wall_mass_kg_m2, count);
  return { ours: ours.drift, other: ordinary.drift, limit: q.risk_cat_iv_drift_limit_pct, lean_mm: ours.drift * 54.5, push: ours.shear, otherPush: ordinary.shear };
}

/** The best cold any heat-driven chiller can make for each unit of heat, at a heat-sink temperature. Degrees C. */
export const copLimit = (sink, drive = 58, cold = 18) => ((cold + K) / (sink - cold)) * ((drive - sink) / (drive + K));
/** The warmest heat sink at which a chiller of this rating is still possible. */
export const warmestSink = (cop, drive = 58, cold = 18) => ((cold + K) * (drive + K) * (1 + cop)) / (cop * (drive + K) + cold + K) - K;

/** Load on the head of one column against what it holds. The plain slab is the 310 mm one used everywhere in these modes, by the certificate's own sum for a 250 mm slab. */
export function columnHead(F) {
  const p = F.floors.aci318_punching_collar_313psf, a = p.funi_floor_with_collar, b = punch(THICKER, 15);
  const s = F.since.find((x) => x.id === 'collar_pattern_load').since;
  return { load: a.Vu_313psf_kN, hold: a.phi_Vn_active_collar_kN, ours: a.Vu_313psf_kN / a.phi_Vn_active_collar_kN,
    otherLoad: b.V, otherHold: b.R, other: b.use,
    oneSide: s.vu_total_MPa / s.phi_vn_MPa, stress: s.vu_total_MPa, stressHold: s.phi_vn_MPa, twist: s.unbalanced_moment_kNm };
}

/** Our building against the ordinary one, question by question. */
export function versus(F) {
  const f1 = D(F, 1), f2 = D(F, 2), f4 = D(F, 4), f5 = D(F, 5), fl = F.floors.embodied_carbon_and_eis_leak_twin, cas = F.floors.funicular_cassette_9mx3m_313psf;
  const pue = F.campus.plant.pue_reproduction, rest = F.campus.plant.minimum_load.other_overhead_MW, mw = (x) => (x - 1) * f5.P_it_MW - rest;
  return {
    height: { ours: f4.total_building_height_m, other: f4.total_building_height_m + f4.height_saved_vs_conv_m, fromRoof: f1.plenum_height_saved_vs_2400mm_deep_truss_mm / 1000 },
    weight: { ours: f4.structural_dead_mass_tonnes, other: f4.conv_structural_dead_mass_tonnes },
    power: { ours: mw(pue.PUE_funi_reproduced), other: mw(pue.PUE_conventional_reproduced), better: chillerPower(f5.P_it_MW, 2 * CHILLER_COP) },
    water: { ours: f5.WUE_funi_frame_L_per_kWh, other: (f5.potable_water_saved_million_L_yr * 1e6) / 365, year: f5.potable_water_saved_million_L_yr },
    noise: { dB: f2.hall_reverberant_noise_reduction_dBA, energy: 10 ** (-f2.hall_reverberant_noise_reduction_dBA / 10) },
    carbon: { ours: fl.ai_datacenter_313psf_funi_kgCO2e_m2, other: fl.ai_datacenter_310mm_pt_kgCO2e_m2, sameMix: slabCarbon(OUR_MIX), oursPile: (cas.equivalent_concrete_thickness_mm / 1000) * PLAN, otherPile: (OTHER_SLAB_MM / 1000) * PLAN },
    cold: { ours: F.campus.plant.thermal_budget.full_load_ride_through_min, other: f5.water_only_ride_through_in_same_volume_min, oursTank: f5.pcm_ride_through_volume_m3, otherTank: f5.water_equivalent_volume_m3 },
    roofDepth: { ours: f1.vault_depth_mm / 1000, other: (f1.vault_depth_mm + f1.plenum_height_saved_vs_2400mm_deep_truss_mm) / 1000 },
  };
}
/** Radius of a cone of loose material with this volume, when its height is `slope` times its radius. */
export const coneRadius = (m3, slope = 0.62) => Math.cbrt((3 * m3) / (Math.PI * slope));
