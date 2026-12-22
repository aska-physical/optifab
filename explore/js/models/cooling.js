// Heat-driven cooling. Pure functions, checked against the certificates in explore/tests.
// Loads in MW, shares from 0 to 1. Derivations: docs/MODEL.md sections 1 and 3.

export const COP = 0.62;            // cold made for each unit of drive heat, by the silica gel machine
export const FIXED = 0.01269 + 0.2; // heat that stays when the racks idle: walls and roof, then lights and the rest
export const PASSIVE = 0.25 + 0.55 * 0.2325; // piles, and the average share of the roof's peak
export const LOOP_COP = 28, OUR_AUX = 0.195, COMPRESSOR_COP = 3, ORDINARY_AUX = 0.27, OTHER = 0.2;

/** Share of the heat that must be caught in water before the machine can cool the rest, with no fixed heat. */
export const threshold = (cop = COP) => 1 / (1 + cop);
/** Smallest server load at which the building cools itself. Infinity when no load is enough. */
export function loadFloor(alpha, cop = COP, fixed = FIXED) { const k = (1 + cop) * alpha - 1; return k <= 0 ? Infinity : fixed / k; }
/** Share that must be caught in water at a given load, fixed heat included. */
export const captureNeeded = (P, cop = COP, fixed = FIXED) => (1 + fixed / P) / (1 + cop);
/** Where the heat goes at one moment. */
export function balance(P, alpha, cop = COP, fixed = FIXED) {
  const water = alpha * P, air = (1 - alpha) * P + fixed, canMake = cop * water, cold = Math.min(air, canMake);
  return { water, air, canMake, cold, short: Math.max(0, air - canMake), drive: cold / cop, selfCools: canMake >= air };
}
/** Electricity for cooling. */
export const ours = (P) => Math.max(0, P - PASSIVE) / LOOP_COP + OUR_AUX;
/** `cop` is how much heat the ordinary chiller moves for each unit of electricity. The source uses 3. */
export const ordinary = (P, cop = COMPRESSOR_COP) => P / cop + ORDINARY_AUX;
/** Everything the site draws, divided by what the servers draw. */
export const pue = (P, cooling) => (P + cooling + OTHER) / P;
/** Largest server load an ordinary chiller can serve on a grid connection of `grid` MW. */
export const ordinaryLoadOn = (grid, cop = COMPRESSOR_COP) => (grid - ORDINARY_AUX - OTHER) / (1 + 1 / cop);
/** The grid connection that our design needs at full load. */
export const ourSupply = (P = 10) => P + ours(P) + OTHER;
