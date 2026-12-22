// The hot rock store. Pure functions, checked in explore/tests. The size of the store comes from the
// certificate. The shape of the hot front and the example day are drawn for the picture, not computed.

export const FULL_KWH = 20000, COOL_C = 100, HOT_C = 600;
/** The example day used in the picture. Hours of cheap power, and hours when the heat is wanted. */
export const CHEAP = [22, 6], WANTED = [16, 21];
export const within = (h, [a, b]) => (a < b ? h >= a && h < b : h >= a || h < b);
export const hoursIn = ([a, b]) => (b - a + 24) % 24;

/** Temperature at height y (0 bottom, 1 top) with a share `s` of the heat in store. Hot air enters at the top. */
export function rockTemp(y, s, width = 0.055) {
  if (s <= 0) return COOL_C; if (s >= 1) return HOT_C;
  return COOL_C + (HOT_C - COOL_C) / (1 + Math.exp(-(y - (1 - s)) / width));
}
/** Heat in each cubic metre, and the heat each kg takes per degree that this size implies (kJ per kg per K). */
export const density = (m3) => FULL_KWH / m3;
export const impliedHeat = (tonnes) => (FULL_KWH * 3600) / (tonnes * 1000 * (HOT_C - COOL_C));
/** Even rate, in MW, that fills the store in a number of hours. */
export const fillRate = (hours) => FULL_KWH / 1000 / hours;
/** What to do at each hour of the example day: 1 charge, -1 give back, 0 rest. */
export const plan = (h) => (within(h, CHEAP) ? 1 : within(h, WANTED) ? -1 : 0);
export const step = (kwh, mode, hours) => Math.min(FULL_KWH, Math.max(0, kwh + (mode > 0 ? 1000 * fillRate(hoursIn(CHEAP)) : mode < 0 ? -1000 * fillRate(hoursIn(WANTED)) : 0) * hours));
