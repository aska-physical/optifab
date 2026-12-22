// One 3 m strip of the roof vault. Ported from solve_funicular_roof in funi-frame/verify.py and checked against
// its certificate in explore/tests/roof.test.mjs. Loads in kPa, forces in kN, stresses in MPa.

const G = 9.80665, L = 24, BAY = 3, RISE = 1.35, SHELL = 70, FC = 55, TIES = 4, H_CR = 220;
export const SPAN = L, STRIP_W = BAY, ROOF_RISE = RISE, AREA = L * BAY;
export const Q_PLANT = 7.5, Q_HUNG = 4, Q_DESIGN = Q_PLANT + Q_HUNG, Q_TORNADO = 6.2, ORDINARY_KG = 460;
/** Compression the design allows, the strength of the concrete, and the pull at which it cracks. */
export const FC_ALLOW = 0.45 * FC, FC_STRENGTH = FC, CRACK = 0.62 * Math.sqrt(FC);

const Af = 780, Asma = 1150, A_GLASS = 420, E_GLASS = 46000;
const deadKg = (SHELL / 1000) * 1850 + ((TIES * 0.075 * 0.28) / BAY) * 2150 + 16 + ((Af * 1e-6 * 1600 + Asma * 1e-6 * 7800) * TIES) / BAY;
const Ec = 4700 * Math.sqrt(FC);
const I = TIES * ((75 * H_CR ** 3) / 12) + (BAY * 1000 * SHELL ** 3) / 12, S = I / (0.5 * H_CR);
const A = BAY * 1000 * SHELL + TIES * 75 * (H_CR - SHELL);
const EA = TIES * (Af * 195800 + Asma * 165000);
/** Pull the warmed memory steel puts into the string before any load, kN. */
export const PRELOAD = TIES * Asma * 435 * Math.tanh((175 - 50) / 58) * 1e-3;
export const DEAD_KG = deadKg, DEAD_KPA = (deadKg * G) / 1000;

const stiff = (ea) => (15 * Ec * I) / (8 * (RISE * 1000) ** 2 * ea);
/**
 * The strip under an added load `q` in kPa. `tie`: 'memory' (carbon and memory steel), 'glass' (passive glass fibre) or 'none'.
 * H is the pull in the string, squeeze the worst compression at the crown, pull the worst tension there (negative means none), sag in mm.
 */
export function strip(q, tie = 'memory') {
  const w = (DEAD_KPA + q) * BAY, M0 = (w * L * L) / 8, Hr = M0 / RISE;
  let H = 0, sag = null;
  if (tie === 'memory') {
    const x = stiff(1 / (1 / EA + 1 / (Ec * A)));
    H = (Hr + x * PRELOAD) / (1 + x);
    const top = Ec * BAY * 1000 * SHELL, EI = ((top * EA) / (top + EA)) * ((1480 - 0.5 * SHELL - 38) * 1e-3) ** 2;
    sag = ((0.18 * 5 * q * BAY * 1e3 * L ** 4) / (384 * EI)) * 1000;
  } else if (tie === 'glass') {
    const ea = TIES * A_GLASS * E_GLASS, x = stiff(ea);
    H = Math.max(0, (Hr - (0.6 / 24000) * ea * 1e-3 * x) / (1 + x)) * 0.82;
  }
  const M = M0 - H * RISE, bend = Math.abs(M * 1e6) / S, axial = (H * 1e3) / A;
  return { w, H, M, squeeze: axial + bend, pull: bend - axial, sag };
}
/** Added load at which the crown reaches a given squeeze with our string, kPa. */
export function loadAt(squeeze) {
  let a = Q_DESIGN, b = 200;
  for (let i = 0; i < 60; i++) { const m = (a + b) / 2; if (strip(m).squeeze < squeeze) a = m; else b = m; }
  return a;
}
/** Tonnes on one strip for a load in kPa. */
export const tonnes = (q) => (q * AREA) / G;
/** Net pull upwards on one strip, kN, when the wind sucks at `suction` kPa on a roof of `kg` per square metre. 0.9 of the weight is counted. */
export const uplift = (kg = deadKg, suction = Q_TORNADO) => Math.max(0, (suction - (0.9 * kg * G) / 1000) * AREA);
/** How far each foot must slide, in metres, for two stiff halves hinged at the crown to go flat. */
export const footSlideToFlat = () => Math.hypot(L / 2, RISE) - L / 2;
export const uRoof = () => 1 / (0.15 / 0.022 + 0.07 / 0.16 + 0.85);
