// The arched floor. Pure functions, ported from verify.py of aska-physical/funi-floors and checked against
// its certificate in explore/tests. SI units inside, unless a name says otherwise.

export const FLOOR = {
  L: 9, w: 3, h: 380, shell: 55, crown: 115, rise: 0.285, rib: 65, ribs: 4,
  fc: 50, Af: 360, Ef: 195800, As: 980, Es: 165000, sdl: 1, live: 15, warm: 175, g: 9.80665,
};
const F = FLOOR;
const Ec = 4700 * Math.sqrt(F.fc);
const Iarch = F.ribs * (F.rib * F.crown ** 3) / 12 + (F.w * 1000 * F.shell ** 3) / 12;   // mm4
const EAtie = F.ribs * (F.Af * F.Ef + F.As * F.Es);                                     // N
const Acrown = F.w * 1000 * F.shell + F.ribs * F.rib * (F.crown - F.shell);             // mm2
const Scrown = Iarch / (F.crown / 2);                                                   // mm3
const ratio = (EA) => (15 * Ec * Iarch) / (8 * (F.rise * 1000) ** 2 * EA);

/** Most tension the concrete can take before it cracks, MPa. */
export const RUPTURE = 0.62 * Math.sqrt(F.fc);
/** Most sustained squeeze the design allows, MPa. */
export const SQUEEZE = 0.45 * F.fc;

/** Concrete spread evenly over the floor, mm. */
export const thickness = () => F.shell + (F.ribs * F.rib * 220) / (F.w * 1000);
/** Mass of the floor itself, kg per m2. */
export const deadMass = () => (thickness() / 1000) * 2400 + 6.4 + ((F.Af * 1600 + F.As * 7800) * 1e-6 * F.ribs) / F.w;
/** Pull the memory steel locks in when warmed to T °C, MPa. */
export const recovery = (T) => (T <= 50 ? 0 : 435 * Math.tanh((T - 50) / 58));
/** Same, for all the strips of one cassette, kN. */
export const pull = (T) => (F.ribs * F.As * recovery(T)) / 1000;
/** Electricity to warm the strips of one cassette, kWh. 68% of it is taken to end up in the steel. */
export const energy = (T) => (F.ribs * F.As * 1e-6 * F.L * 7800 * 500 * Math.max(0, T - 20)) / 0.68 / 3.6e6;

/**
 * One cassette under load. `live` in kPa, `T` the temperature the strips have been warmed to,
 * `half` puts the live load on one half of the span only.
 * Returns the thrust H, crown moment M, stresses (tension positive) and how far the thrust line leaves the arch.
 */
export function cassette({ live = F.live, T = F.warm, half = false, tie = 'ours' } = {}) {
  const dead = (deadMass() * F.g) / 1000, base = (dead + F.sdl) * F.w, w = base + live * F.w, avg = half ? base + (live * F.w) / 2 : w;
  const EA = tie === 'glass' ? F.ribs * F.Af * 46000 : EAtie, chi = ratio(EA), P = tie === 'glass' ? 0 : pull(T);
  const rigid = (avg * F.L ** 2) / (8 * F.rise), H = (rigid + chi * P) / (1 + chi);
  const M = (avg * F.L ** 2) / 8 - H * F.rise;                                          // kNm at the crown
  const axial = (H * 1000) / Acrown, bend = (Math.abs(M) * 1e6) / Scrown;
  // Worst of the two quarter points under a lopsided load
  const beamQ = half ? (3 / 32) * base * F.L ** 2 + (1 / 16) * live * F.w * F.L ** 2 : (3 / 32) * w * F.L ** 2;
  const Mq = beamQ - H * 0.75 * F.rise;
  const spread = ((H - P) * 1000 * F.L * 1000) / EA;                                    // mm the ends move apart
  return {
    H, M, P, chi, tension: bend - axial, squeeze: bend + axial, side: M >= 0 ? 'under' : 'top',
    quarter: { M: Mq, e: (Mq / H) * 1000 }, kern: F.crown / 6, spread, drop: (25 * F.L * spread) / (128 * F.rise),
    // One half pushed down and the other up: a beam of half the span under half the lopsided load, mm
    sway: half ? (5 * ((live * F.w) / 2) * (F.L * 500) ** 4) / (384 * Ec * Iarch) : 0,
  };
}
/** Height of the line of force above the tie, m, at u = 0..1 along the span. */
export function thrustLine(u, { live = F.live, T = F.warm, half = false } = {}) {
  const x = u * F.L, base = ((deadMass() * F.g) / 1000 + F.sdl) * F.w, q = live * F.w, { H } = cassette({ live, T, half });
  let m = (base * x * (F.L - x)) / 2;
  m += half ? (x <= F.L / 2 ? (3 * q * F.L * x) / 8 - (q * x * x) / 2 : (q * F.L * (F.L - x)) / 8) : (q * x * (F.L - x)) / 2;
  return m / H;
}
/** Height of the middle of the arch above the tie, m. */
export const arch = (u) => 4 * F.rise * u * (1 - u);
/** How far from the middle the big ducts pass through the ribs, m. Our drawing: upstream does not place them. */
export const DUCT = F.L / 2 - 0.66;
/** Shear in one cassette at the design load with code factors, kN, `x` m from the support, as a plain beam. */
export const shear = (x) => (1.2 * ((deadMass() * F.g) / 1000 + F.sdl) + 1.6 * F.live) * F.w * (F.L / 2 - x);
/** Plain word for the state of the floor. */
export function judge(o) {
  const c = cassette(o);
  if (c.squeeze > F.fc) return { ...c, state: 'crushed' };
  if (o.half && Math.abs(c.quarter.e) > c.kern) return { ...c, state: 'bends' };
  if (c.tension > RUPTURE) return { ...c, state: c.side === 'under' ? 'cracked' : 'tooTight' };
  if (c.squeeze > SQUEEZE) return { ...c, state: 'over' };
  return { ...c, state: 'tight' };
}
/** Hottest the strips of an empty floor can be made before its top cracks, whole °C. `live` of minus FLOOR.sdl is a floor without its finishes. */
export function bareLimit(live = 0) { let T = 20; while (judge({ T: T + 1, live }).state === 'tight') T++; return T; }
/** Least load on the floor before it can take the full warming, kPa to one decimal. */
export function firstLoad() { let i = 0; while (judge({ T: F.warm, live: i / 10 }).state === 'tooTight') i++; return i / 10; }
/** Walking check of AISC Design Guide 11. EI in N m2 per m. */
export function walking({ tight = true, live = 1 } = {}) {
  const EI = tight ? stiffness() : 8.4e6, beta = tight ? 0.03 : 0.025;
  const m = deadMass() + (live * 1000) / F.g, f = (Math.PI / (2 * F.L ** 2)) * Math.sqrt(EI / m), W = (m * F.g * F.L * 0.65 * F.L) / 1000;
  return { f, W, a: (100 * 0.29 * Math.exp(-0.35 * f)) / (beta * W) };
}
/** Bending stiffness of a tight floor, two-way, N m2 per m. */
export function stiffness() {
  const E = 1.2 * Ec, top = E * 1000 * F.shell, bot = EAtie / F.w, z = (F.h - F.shell / 2 - 32) / 1000;
  return 1.8 * (((top * bot) / (top + bot)) * z * z + (E * 1e6 * F.ribs * ((F.rib / 1000) * 0.255 ** 3 / 12)) / F.w);
}
