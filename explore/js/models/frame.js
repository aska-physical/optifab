// Weight and earthquake sway of the whole building. Ported from solve_whole_frame_seismic in funi-frame/verify.py.
// Pure functions, checked against the certificate in explore/tests/frame.test.mjs.

export const G = 9.80665, PLAN = 2500, PERIMETER = 4 * Math.sqrt(2500);
/** Earthquake demand (SDS × Ie), the deflection factor Cd and the importance factor Ie. Stated in the solver. */
export const DEMAND = 1.2, CD = 4, IE = 1.5, LIMIT = 1.0;
/** The two buildings. `K` is the sideways stiffness of a storey in kN/m, `R` the code's allowance for ductility. */
export const OURS = { height: 2 * 5.45 + 1.48, storey: 5.45, floor: 195.12, R: 5, K: 880000 };
export const ORDINARY = { height: 2 * 6 + 2.4, storey: 6, floor: 744, roof: 460, wall: 368, R: 4.5, K: 185000 };

/** Tonnes of structure: two plan areas (floor and roof) plus the four walls. Weights in kg/m². */
export const deadMass = (b, roof = b.roof, wall = b.wall) => (PLAN * (b.floor + roof) + PERIMETER * b.height * wall) / 1000;
/** Tonnes the earthquake also has to move: a share of a 15 kPa rack floor (the certificate counts a quarter), and 7.5 kPa of plant. */
export const loadT = (racks = 0.25) => (PLAN * (racks * 15 * 101.97 + 7.5 * 101.97)) / 1000;
/** Sideways force at the base, kN. `shaking` is a multiple of the design earthquake. */
export const baseShear = (b, dead, shaking = 1, racks) => (DEMAND / b.R) * (dead + loadT(racks)) * G * shaking;
/** Storey drift: how far one floor moves past the one below, in percent of the storey height. */
export const drift = (b, V, K = b.K) => ((V * CD) / (K * IE * b.storey)) * 100;
/** The shaking, as a multiple of the design earthquake, that uses up the whole limit. The model is linear. */
export const shakingAtLimit = (driftAtDesign) => LIMIT / driftAtDesign;

/** Everything about both buildings at one level of shaking. Without its box of walls ours has the ordinary frame's stiffness. */
export function compare(roof, wall, { shaking = 1, boxed = true, racks } = {}) {
  const ma = deadMass(OURS, roof, wall), mc = deadMass(ORDINARY), Va = baseShear(OURS, ma, shaking, racks), Vc = baseShear(ORDINARY, mc, shaking, racks);
  return { ours: { mass: ma, shear: Va, drift: drift(OURS, Va, boxed ? OURS.K : ORDINARY.K) }, ordinary: { mass: mc, shear: Vc, drift: drift(ORDINARY, Vc) } };
}

/** The ground motion that is drawn: a swell of three waves, scaled so its largest value is 1. For the picture only. */
export const QUAKE_S = 9;
const raw = (t) => (t <= 0 || t >= QUAKE_S ? 0 : Math.sin(Math.PI * Math.min(1, t / 3) / 2) * Math.min(1, (QUAKE_S - t) / 3.5) * (Math.sin(4.7 * t) + 0.45 * Math.sin(8.3 * t + 1) + 0.25 * Math.sin(12.1 * t)));
let peak = 0; for (let t = 0; t < QUAKE_S; t += 0.01) peak = Math.max(peak, Math.abs(raw(t)));
export const quake = (t) => raw(t) / peak;
