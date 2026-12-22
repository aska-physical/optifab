// Small sounds made in the browser. Nothing plays until the visitor turns sound on or presses a listen button.
let ctx = null, on = false, out = null;
const ready = () => { ctx ??= new AudioContext(); out ??= (() => { const g = ctx.createGain(); g.gain.value = 0.5; g.connect(ctx.destination); return g; })(); if (ctx.state === 'suspended') ctx.resume(); return ctx; };
const env = (g, t, a, peak, d) => { g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(peak, t + a); g.gain.exponentialRampToValueAtTime(0.0001, t + a + d); };
function tone(f, d = 0.18, { type = 'sine', peak = 0.25, to = f, at = 0 } = {}) { const c = ready(), t = c.currentTime + at, o = c.createOscillator(), g = c.createGain(); o.type = type; o.frequency.setValueAtTime(f, t); o.frequency.exponentialRampToValueAtTime(to, t + d); env(g, t, 0.008, peak, d); o.connect(g).connect(out); o.start(t); o.stop(t + d + 0.1); }
let noiseBuf = null;
function noise() { const c = ready(); if (!noiseBuf) { noiseBuf = c.createBuffer(1, c.sampleRate * 2, c.sampleRate); const a = noiseBuf.getChannelData(0); let l = 0; for (let i = 0; i < a.length; i++) { l = 0.96 * l + 0.04 * (Math.random() * 2 - 1); a[i] = l * 5; } } const s = c.createBufferSource(); s.buffer = noiseBuf; s.loop = true; return s; }
function burst(freq, d, peak, type = 'lowpass') { const c = ready(), t = c.currentTime, n = noise(), f = c.createBiquadFilter(), g = c.createGain(); f.type = type; f.frequency.value = freq; env(g, t, 0.01, peak, d); n.connect(f).connect(g).connect(out); n.start(t); n.stop(t + d + 0.1); }
const kinds = {
  tick: () => tone(1800, 0.03, { peak: 0.06 }), clunk: () => { tone(150, 0.16, { type: 'triangle', to: 70, peak: 0.4 }); burst(900, 0.06, 0.25); },
  thud: () => { tone(80, 0.35, { to: 36, peak: 0.6 }); burst(240, 0.2, 0.5); }, crack: () => { burst(2600, 0.12, 0.7, 'highpass'); tone(210, 0.3, { type: 'sawtooth', to: 50, peak: 0.2 }); burst(500, 0.6, 0.5); },
  chime: () => { tone(660, 0.35, { peak: 0.16 }); tone(990, 0.5, { peak: 0.13, at: 0.09 }); }, fanfare: () => [523, 659, 784, 1047].forEach((f, i) => tone(f, 0.45, { peak: 0.14, at: i * 0.11 })),
  no: () => tone(190, 0.22, { type: 'triangle', to: 140, peak: 0.3 }), alarm: () => { tone(880, 0.16, { type: 'square', peak: 0.05 }); tone(660, 0.16, { type: 'square', peak: 0.05, at: 0.2 }); },
  whoosh: () => burst(700, 0.7, 0.35, 'bandpass'), drip: () => tone(900, 0.09, { to: 1500, peak: 0.12 }), step: () => burst(420, 0.05, 0.18),
};
export const sound = {
  get on() { return on; },
  set(v) { on = v; if (v) { ready(); kinds.tick(); } else sound.hush(); },
  /** One of: tick, clunk, thud, crack, chime, fanfare, no, alarm, whoosh, drip, step. */
  play(k) { if (on) try { kinds[k]?.(); } catch { /* no audio here */ } },
  _bed: null,
  /** Steady fan roar at a level in decibels below full. Plays even when sound is off, because a listen button asked for it. */
  roar(db = 0, cutoff = 1400) {
    try {
      const c = ready();
      if (!sound._bed) { const n = noise(), f = c.createBiquadFilter(), g = c.createGain(), hum = c.createOscillator(), hg = c.createGain(); f.type = 'lowpass'; g.gain.value = 0; hum.frequency.value = 118; hg.gain.value = 0.05; n.connect(f).connect(g).connect(out); hum.connect(hg).connect(g); n.start(); hum.start(); sound._bed = { n, f, g, hum }; }
      sound._bed.g.gain.setTargetAtTime(0.55 * 10 ** (db / 20), c.currentTime, 0.08); sound._bed.f.frequency.setTargetAtTime(cutoff, c.currentTime, 0.08);
    } catch { /* no audio here */ }
  },
  hush() { const b = sound._bed; if (b) { b.g.gain.setTargetAtTime(0, ctx.currentTime, 0.08); sound._bed = null; setTimeout(() => { b.n.stop(); b.hum.stop(); }, 500); } },
};
