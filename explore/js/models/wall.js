// The sandwich wall. Ported from solve_vibro_thermal_wall in funi-frame/verify.py and checked against its
// certificate in explore/tests/wall.test.mjs. Each layer is [name, thickness m, conductivity W/m K].

const mix = (share, pin, core) => (1 - share) * core + share * pin;
const FOAM = 0.022, FOAM_OLD = 0.036, STEEL = 50, CARBON = 0.8, SURFACE = 0.17;
export const SHARE = { carbon: 0.0008, steel: 0.0035 };
const ours = (share, k) => [['Outer concrete', 0.048, 1.45], ['Foam', 0.16, mix(share, k, FOAM)], ['Liner', 0.052, 0.16]];
const old = (share) => [['Outer concrete', 0.075, 1.8], ['Foam', 0.038, mix(share, STEEL, FOAM_OLD)], ['Inner concrete', 0.075, 1.8]];
/** Our wall with its carbon grid, our wall if it were pinned with steel, the ordinary wall, and both walls with no pins at all. */
export const WALLS = { carbon: ours(SHARE.carbon, CARBON), steel: ours(SHARE.steel, STEEL), ordinary: old(SHARE.steel), oursNoPins: ours(0, 0), ordinaryNoPins: old(0) };

/** Heat through one square metre for each degree across it, W/m2 K. */
export const uValue = (layers) => 1 / (SURFACE + layers.reduce((r, [, d, k]) => r + d / k, 0));
/** Temperatures from outside to inside: outer face, each joint, inner face. The air films are split 0.04 and 0.13. */
export function faces(layers, out, inside) {
  const q = uValue(layers) * (out - inside); let T = out - q * 0.04;
  return [T, ...layers.map(([, d, k]) => (T -= (q * d) / k))];
}

const FLOOR = 2500, STOREY = 5.45, FACE = 4 * Math.sqrt(FLOOR) * STOREY;
/** How much quieter the hall is with our liner and ceiling than with bare concrete, dB. `a` is the share of sound the wall takes in. */
export const quieter = (a = 0.72) => 10 * Math.log10((FACE * a + FLOOR * 0.35) / (FACE * 0.03 + FLOOR * 0.04));
export const SOAK = { liner: 0.72, bare: 0.03 };

export const RISE = 11, MELTS_AT = 28, LIMIT = 35, START = LIMIT - RISE, LEAK = 750, LEAK_FULL = 1500; // kW into the hall air: the source's figure, and the 15% that 10 MW of servers sends there
const AIR = 0.45 * FLOOR * STOREY * 1.18 * 1.006 * RISE; // kJ
const ACTIVE = 0.1 * (FACE + 1.65 * FLOOR) * 0.052 * 680; // kg of liner that reacts in time
const LINER = ACTIVE * 0.92 * RISE, MELT = ACTIVE * 0.28 * 195;
/** Minutes until the cold aisle reaches 35 C with the cooling off. `leak` is the heat going into the air, kW. */
export const lasts = (liner, leak = LEAK) => (AIR + (liner ? LINER + MELT : 0)) / (leak * 60);
/** Air temperature after `t` minutes. The wax holds it at 28 C while it melts. */
export function aisle(t, liner, leak = LEAK) {
  const used = leak * 60 * t;
  if (!liner) return START + (RISE * used) / AIR;
  const perDeg = (AIR + LINER) / RISE, toMelt = perDeg * (MELTS_AT - START);
  if (used < toMelt) return START + used / perDeg;
  if (used < toMelt + MELT) return MELTS_AT;
  return MELTS_AT + (used - toMelt - MELT) / perDeg;
}
/** Share of the wax that has melted after `t` minutes. */
export function melted(t, leak = LEAK) {
  const used = leak * 60 * t - ((AIR + LINER) / RISE) * (MELTS_AT - START);
  return Math.min(1, Math.max(0, used / MELT));
}
export const MASS = 0.048 * 2200 + 0.16 * 105 + 0.052 * 680 + 1.9;
