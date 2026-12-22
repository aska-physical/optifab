// Feeling a leak through the floor rib. A port of the Cole model in funi-floors/verify.py (seven-pitch sweep).
// Pure functions, checked against the certificate in explore/tests.

export const PITCHES_KHZ = [5, 12, 28, 50, 110, 250, 600];
/** Resistance at very high and very low pitch (ohm), relaxation time (s) and spread, for a dry and a soaked rib. */
export const DRY = { Rinf: 18, R0: 640, tau: 2.2e-6, alpha: 0.76 };
export const SOAKED = { Rinf: 17.8, R0: 390, tau: 5.4e-6, alpha: 0.71 };
/** A loaded rib as the certificate has it: strain 0.0035 and gauge factor 2.2 act on the high-pitch resistance. */
export const LOADED = { ...DRY, Rinf: 18 * (1 + 2.2 * 0.0035), R0: 622 + 18 * (1 + 2.2 * 0.0035) };

/** Impedance of the rib at one pitch. Returns resistance and reactance in ohm. */
export function impedance(kHz, { Rinf, R0, tau, alpha }) {
  // Z = Rinf + (R0 - Rinf) / (1 + (j w tau)^alpha)
  const m = (2 * Math.PI * kHz * 1e3 * tau) ** alpha, a = (alpha * Math.PI) / 2;
  const re = 1 + m * Math.cos(a), im = m * Math.sin(a), d = re * re + im * im;
  return { re: Rinf + ((R0 - Rinf) * re) / d, im: (-(R0 - Rinf) * im) / d };
}
/** A rib part-way between dry and soaked, 0 to 1. The two ends are certified. The straight line between is drawn. */
export function rib(wet, loaded = false) {
  const base = loaded ? LOADED : DRY, o = {};
  for (const k of Object.keys(DRY)) o[k] = base[k] + (SOAKED[k] - DRY[k]) * wet;
  return o;
}
/** Change in the reactance against a dry, unloaded rib, in per cent. Negative means it fell. */
export function shift(wet, loaded = false, kHz = 50) {
  const now = Math.abs(impedance(kHz, rib(wet, loaded)).im), dry = Math.abs(impedance(kHz, DRY).im);
  return (now / dry - 1) * 100;
}
/** How wet the rib must be before the reading has moved by `pct`. */
export function wetFor(pct) {
  let a = 0, b = 1;
  for (let i = 0; i < 50; i++) { const m = (a + b) / 2; if (Math.abs(shift(m)) >= pct) b = m; else a = m; }
  return b;
}
