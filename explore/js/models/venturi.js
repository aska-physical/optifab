// The duct collar. A port of venturi-collars/verify.py v1.0.0, the version this page pins, with the two terms that
// v1.1 changed left as options. Pure functions, checked against the certificate in explore/tests.

export const RHO = 1.204;                                        // air at 20 C, kg/m3
export const DUCT_M = 0.2, BETA = 0.64, REEDS = 6;                // duct bore, throat area share, number of reeds
const L = 0.07, W = 0.03, TC = 35e-6, TP = 84e-6, TIP_KG = 0.00035; // reed length and width, carbon core, film, magnet

const D_BEND = 95e9 * (W * TC ** 3) / 12 + 2.8e9 * 2 * W * (TP ** 3 / 12 + TP * (TC / 2 + TP / 2) ** 2);
const M_LEN = W * (1626 * TC + 2 * 1780 * TP) + TIP_KG / (0.24 * L);
const OMEGA = (1.875104 ** 2 / L ** 2) * Math.sqrt(D_BEND / M_LEN);
/** How often a reed swings, per second. It depends on the reed and not on the air. */
export const FLUTTER_HZ = OMEGA / (2 * Math.PI);
/** Air speed at the reeds below which nothing moves, m/s. */
export const CUT_IN = 0.95 * Math.sqrt(D_BEND / (RHO * W * L ** 3));

/** Two versions of the model. `sat` is the constant in the swing formula, `kExp` the loss in the widening cone. */
export const PINNED = { sat: 6, kExp: 0.13, kFric: 0 };
export const NEWER = { sat: 0, kExp: null, kFric: null };

function lossFactor(beta, v) {
  if (beta >= 1) return 0;
  const ar = 1 / beta, th = (7 * Math.PI) / 180;
  let exp = v.kExp, fric = v.kFric;
  if (exp === null) {
    const stall = 16 / (ar - 1) ** 0.35;
    exp = Math.min(1, 3.2 * Math.tan(th) ** 1.25 * (1 + 0.5 * Math.max(0, (14 - stall) / stall)));
    fric = (0.02 / (8 * Math.sin(th))) * (ar * ar - 1);
  }
  return 0.04 * (ar * ar - 1) + fric + exp * (ar - 1) ** 2;
}

/** Everything about one collar at one duct air speed. `beta` is 1 for a plain straight duct. */
export function collar(U, beta = BETA, v = PINNED) {
  const A = (Math.PI / 4) * DUCT_M ** 2, Ut = U / beta, q = 0.5 * RHO * U * U;
  const reedDrag = 0.5 * RHO * Ut * Ut * 0.9 * ((REEDS * W * 0.0035) / (beta * A));
  const dP = lossFactor(beta, v) * q + reedDrag, lost = A * U * dP * 1e3;
  if (Ut <= CUT_IN) return { U, Ut, dP, lost, amp: 0, power: 0, piezo: 0, moving: false };
  const amp = Math.min(0.004, 0.0026 * Math.sqrt((Ut ** 2 - CUT_IN ** 2) / (CUT_IN ** 2 + v.sat)));
  const strain = (3.52 * amp * (TC / 2 + TP)) / L ** 2, area = 6 * L * W;
  const Cp = (6 * 12 * 8.854187817e-12 * L * W) / 28e-6, I = OMEGA * 23e-12 * 2.8e9 * 0.55 * strain * area;
  const piezo = REEDS * 0.78 * 0.5 * I * I * (1 / (OMEGA * Cp)) * 1e3;
  const coil = (REEDS * 0.82 * ((1.85 * OMEGA * amp) / Math.SQRT2) ** 2 * 1e3) / (4 * 42);
  return { U, Ut, dP, lost, amp: amp * 1e3, power: piezo + coil, piezo, strain: strain * 100, moving: true };
}

/** Lowest duct air speed that gives at least `mW`, or null if none up to `max` does. */
export function wakeSpeed(mW, beta = BETA, v = PINNED, max = 6) {
  if (collar(max, beta, v).power < mW) return null;
  let a = 0, b = max;
  for (let i = 0; i < 50; i++) { const m = (a + b) / 2; if (collar(m, beta, v).power >= mW) b = m; else a = m; }
  return b;
}
