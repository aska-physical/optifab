// Where the heat goes, and how warm that place may be. Pure functions, checked in explore/tests.
// Temperatures in degrees C. Derivations: docs/MODEL.md sections 2, 3 and 13.
import { COP, loadFloor } from './cooling.js';

export const DRIVE = 58, CHILLED = 18, DESIGN = 30, PLATE = 10, CAPTURE = 0.85, K = 273.15;

/** The most cold any heat-driven machine could make per unit of drive heat. First and second laws only. */
export function reversible(sink, drive = DRIVE, chilled = CHILLED) { const th = drive + K, ta = sink + K, tc = chilled + K; return ta <= tc ? Infinity : (tc / (ta - tc)) * ((th - ta) / th); }
/** The warmest sink at which a machine with this COP is still allowed by physics. */
export function warmestSink(cop = COP, drive = DRIVE, chilled = CHILLED) { const th = drive + K, tc = chilled + K; return (tc * th * (1 + cop)) / (cop * th + tc) - K; }
/** Assumption A-4: the machine keeps the share of the limit that it has at 30 degrees C. */
export const SHARE = COP / reversible(DESIGN);
export const realCop = (sink) => SHARE * reversible(sink);
/** Smallest server load, in MW, at which the campus still cools itself. Infinity when there is none. */
export const floorAt = (sink) => loadFloor(CAPTURE, realCop(sink));
/** The sink temperature at which even full load is no longer enough, by bisection. */
export function lastSink(P = PLATE) { let a = DESIGN, b = warmestSink(); for (let i = 0; i < 60; i++) { const m = (a + b) / 2; if (floorAt(m) <= P) a = m; else b = m; } return a; }
/** Heat sent down the wells, in MW, once the piles and the roof have taken their part. */
export const toWells = (P, piles, roofPeak, share = 0.55) => Math.max(0, P - piles - share * roofPeak);
/** Litres of water a second that carry this heat when the water warms by `rise` degrees. */
export const litresPerSecond = (MW, rise) => (MW * 1000) / (4.18 * rise);
export const perYear = (MW) => MW * 8.76;
