// Punching at a column head. Ported from evaluate_punching_shear_collar in verify.py of aska-physical/funi-floors
// (ACI 318M-19 sections 22.6 and 8.4.4.2) and checked against its certificate in explore/tests.

export const BAY = 9, PSF = 0.04788026;              // m, and kPa in one psf
export const ORDINARY = { col: 500, d: 210, dead: 6, clamp: 0, truss: 0, ring: false };
/** The 310 mm slab the other pages compare with. It weighs 744 kg/m², and its working depth is 40 mm less than its thickness, as above. */
export const THICKER = { ...ORDINARY, d: 270, dead: (744 * 9.80665) / 1000 };
export const OURS = { col: 500, d: 335, dead: (195.12 * 9.80665) / 1000, clamp: 3.8, truss: 480, ring: true };

/** Twist passed to the column when the live load fills one side only, kNm (ACI 318-19 section 8.4.2.3.2). */
export const twist = (live, col = 500) => 0.07 * (0.5 * 1.6 * live) * BAY * (BAY - col / 1000) ** 2;

/**
 * One column head. `live` in kPa, `lopsided` adds the twist.
 * Returns demand V and capacity R in kN, stresses v and r in MPa, and use = v / r.
 */
export function punch({ col, d, dead, clamp, truss, ring }, live, lopsided = false, fc = ring ? 50 : 40) {
  const b = col + d, b0 = 4 * b, area = BAY ** 2 - (b / 1000) ** 2, phi = 0.75;
  const V = (1.2 * (dead + 1) + 1.6 * live) * area;
  const size = Math.min(1, Math.sqrt(2 / (1 + 0.004 * d)));
  const bare = (phi * 0.33 * size * Math.sqrt(fc) * b0 * d) / 1000;
  const held = Math.min(phi * (((0.29 * Math.sqrt(Math.min(35, fc)) + 0.3 * clamp) * b0 * d) / 1000 + truss),
    phi * ((0.66 * Math.sqrt(fc) * b0 * d) / 1000 + 0.5 * truss));
  const R = ring ? held : bare, M = lopsided ? twist(live, col) : 0, share = 0.4;    // square column: 40% of the twist goes as shear
  const J = (d * b ** 3) / 6 + (b * d ** 3) / 6 + (d * b * b ** 2) / 2;
  const even = (V * 1000) / (b0 * d), extra = (share * M * 1e6 * (b / 2)) / J, r = (R * 1000) / (b0 * d);
  return { V, R, M, bare, even, extra, v: even + extra, r, use: (even + extra) / r };
}
/** Live load, kPa, at which a column head reaches its limit. */
export function limit(kind, lopsided = false) {
  let a = 0, z = 60;
  for (let i = 0; i < 50; i++) { const m = (a + z) / 2; if (punch(kind, m, lopsided).use > 1) z = m; else a = m; }
  return a;
}
