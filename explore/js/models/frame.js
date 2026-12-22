// Weight and earthquake sway of the whole building. Ported from solve_whole_frame_seismic in funi-frame/verify.py.
// Pure functions, checked against the certificate in explore/tests/frame.test.mjs.
import { Q_HUNG, Q_PLANT } from './roof.js';

export const G = 9.80665, PLAN = 2500, PERIMETER = 4 * Math.sqrt(2500);
/**
 * The shaking (a bare 1.20 in the solver), the deflection factor Cd and the importance factor Ie. The solver divides the
 * sway by Ie and never says whether its 1.20 already includes Ie. If it does not, force and sway are both 1.5 times larger.
 */
export const DEMAND = 1.2, CD = 4, IE = 1.5, LIMIT = 1.0;
/** The two buildings. `K` is the sideways stiffness of a storey in kN/m, `R` the code's allowance for ductility. */
export const OURS = { height: 2 * 5.45 + 1.48, storey: 5.45, floor: 195.12, R: 5, K: 880000 };
export const ORDINARY = { height: 2 * 6 + 2.4, storey: 6, floor: 744, roof: 460, wall: 368, R: 4.5, K: 185000 };

/** Tonnes of structure: two plan areas (floor and roof) plus the four walls. Weights in kg/m². */
export const deadMass = (b, roof = b.roof, wall = b.wall) => (PLAN * (b.floor + roof) + PERIMETER * b.height * wall) / 1000;
/** Tonnes the earthquake also has to move: a share of a 15 kPa rack floor (the certificate counts a quarter), the plant on the roof, and `hung` kPa of services below it (the certificate counts none). */
export const loadT = ({ racks = 0.25, hung = 0 } = {}) => (PLAN * (racks * 15 + Q_PLANT + hung) * 101.97) / 1000;
/** What can be counted. The first is the certificate's own case. Each of the others adds one thing to it, and the last adds all three. */
export const COUNTS = { first: {}, roof: { hung: Q_HUNG }, racks: { racks: 1 }, strict: { strict: true }, all: { hung: Q_HUNG, racks: 1, strict: true } };
/** Sideways force at the base, kN. `shaking` is a multiple of the design earthquake. `strict` puts the importance factor in the force. */
export const baseShear = (b, dead, shaking = 1, count = {}) => (DEMAND / b.R) * (count.strict ? IE : 1) * (dead + loadT(count)) * G * shaking;
/** Storey drift: how far one floor moves past the one below, in percent of the storey height. */
export const drift = (b, V, K = b.K) => ((V * CD) / (K * IE * b.storey)) * 100;
/** The shaking, as a multiple of the design earthquake, that uses up the whole limit. The model is linear. */
export const shakingAtLimit = (driftAtDesign) => LIMIT / driftAtDesign;

/** Everything about both buildings at one level of shaking, with one of COUNTS or the same fields given singly. Without its box of walls ours has the ordinary frame's stiffness. */
export function compare(roof, wall, { shaking = 1, boxed = true, ...count } = {}) {
  const ma = deadMass(OURS, roof, wall), mc = deadMass(ORDINARY), Va = baseShear(OURS, ma, shaking, count), Vc = baseShear(ORDINARY, mc, shaking, count);
  return { ours: { mass: ma, shear: Va, drift: drift(OURS, Va, boxed ? OURS.K : ORDINARY.K) }, ordinary: { mass: mc, shear: Vc, drift: drift(ORDINARY, Vc) } };
}

/** The ground motion that is drawn: a swell of three waves, scaled so its largest value is 1. For the picture only. */
export const QUAKE_S = 9;
const raw = (t) => (t <= 0 || t >= QUAKE_S ? 0 : Math.sin(Math.PI * Math.min(1, t / 3) / 2) * Math.min(1, (QUAKE_S - t) / 3.5) * (Math.sin(4.7 * t) + 0.45 * Math.sin(8.3 * t + 1) + 0.25 * Math.sin(12.1 * t)));
let peak = 0; for (let t = 0; t < QUAKE_S; t += 0.01) peak = Math.max(peak, Math.abs(raw(t)));
export const quake = (t) => raw(t) / peak;
