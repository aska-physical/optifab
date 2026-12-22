// Two hours in a furnace. The certificate of aska-physical/funi-floors works out the 120-minute point only.
// Its formulas are ported here from evaluate_2hr_fire_endurance in verify.py. For other minutes the furnace
// temperature of that minute goes in where upstream has the two-hour value, so 120 minutes gives the same answer.

export const GLUED = 20, GROUTED = 42 + 24;          // mm of cover over the carbon, and over the memory steel
export const SHELL = 55;                              // mm of concrete between the ribs, with nothing over the far side
export const SOFT = 82;                              // °C at which the epoxy goes soft

/** Complementary error function, good to 1e-7. */
export function erfc(x) {
  if (x < 0) return 2 - erfc(-x);
  if (x < 3) { let s = x, t = x; for (let n = 1; n < 60; n++) { t *= (-x * x) / n; s += t / (2 * n + 1); } return 1 - (2 / Math.sqrt(Math.PI)) * s; }
  let f = 0; for (let k = 40; k > 0; k--) f = k / 2 / (x + f);
  return Math.exp(-x * x) / Math.sqrt(Math.PI) / (x + f);
}
/** Furnace temperature of the ISO 834 test, °C, after t minutes. */
export const furnace = (t) => 20 + 345 * Math.log10(8 * t + 1);
/** Temperature at `depth` mm inside after t minutes, °C. */
export function inside(depth, t) {
  if (t <= 0) return 20;
  return 20 + (furnace(t) - 20) * erfc(depth / (2 * Math.sqrt(0.42 * t * 60)));
}
/** Pull the ties must hold in a fire, kN. `live` in kPa. */
export const demand = (live = 15, dead = (195.12 * 9.80665) / 1000) => ((1.2 * (dead + 1) + 0.5 * live) * 3 * 81) / (8 * 0.285);
/** Pull that carbon held by epoxy can still take at T °C, kN. */
export const glued = (T) => (4 * 360 * 3000 * Math.max(0.08, 0.5 * (1 - Math.tanh((T - SOFT) / 18)))) / 1000;
/** Pull that memory steel and end-locked carbon in mortar can still take at T °C, kN. */
export const grouted = (T) => (4 * (980 * 820 * Math.max(0.35, 1 - 0.39 * (Math.max(0, T - 100) / 400) ** 1.15) + 360 * 1800 * 0.65)) / 1000;

/** Everything at one minute. */
export function at(t, live = 15) {
  const glue = inside(GLUED, t), ours = inside(GROUTED, t), shell = inside(SHELL, t), need = demand(live);
  return { gas: furnace(t), glue, ours, shell, need, gluedHolds: glued(glue), oursHolds: grouted(ours) };
}
/** First minute at which the glued floor can no longer hold, or null. */
export function lost(live = 15, which = 'glued') {
  for (let t = 0; t <= 120; t += 0.05) { const a = at(t, live); if ((which === 'glued' ? a.gluedHolds : a.oursHolds) < a.need) return t; }
  return null;
}
