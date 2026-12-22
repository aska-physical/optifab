// The path of the hum from machine to rack. Ported from _th and solve_vibration_cascade in funi-frame/verify.py.
// Pure functions, checked against the certificates in explore/tests/vibration.test.mjs.

/** The four tones of the plant: frequency in Hz and strength in g at the machine. */
export const TONES = [[29.5, 0.085], [49, 0.06], [60, 0.11], [120, 0.045]];
/** The three breaks: natural frequency in Hz and loss factor, or a plain share that gets through. */
export const STAGES = { springs: { fn: 4.5, eta: 0.16 }, head: { pass: 0.4 }, seat: { fn: 9.2, eta: 0.12 } };
/** Ordinary steel: rubber pads, then a bolted steel frame that barely damps. */
export const STEEL = { pads: { fn: 18, eta: 0.05 }, frame: { fn: 26, eta: 0.003 }, joint: { pass: 0.78 } };

/** Share of a hum at `f` that passes a spring with natural frequency `fn` and loss factor `eta`. Above 1 it is made worse. */
export const th = (f, fn, eta) => Math.sqrt((1 + eta ** 2) / ((1 - (f / fn) ** 2) ** 2 + eta ** 2));
export const pass = (stage, f) => stage.pass ?? th(f, stage.fn, stage.eta);
/** All the tones together after a list of breaks, in g. `rough` scales how hard the machine shakes. */
export const level = (stages, rough = 1) => rough * Math.sqrt(TONES.reduce((s, [f, a]) => s + stages.reduce((q, z) => q * pass(z, f), a) ** 2, 0));
/** Level at the machine and after each break in turn. A break that is switched off lets everything through. */
export const along = (stages, rough = 1) => Array.from({ length: stages.length + 1 }, (_, i) => level(stages.slice(0, i), rough));
/** Decibels. */
export const dB = (x) => 20 * Math.log10(x);
/** What is left of a tone when an equal and opposite copy arrives `tau` seconds late. Above 1 it is made worse. */
export const lateCopy = (f, tau) => 2 * Math.abs(Math.sin(Math.PI * f * tau));
/** Rings on the target: 0 at a tenth of the limit, 1 at the limit, one more for every ten times. */
export const rings = (g, limit) => Math.max(0, Math.log10(g / limit) + 1);
