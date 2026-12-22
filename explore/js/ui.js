// The page's own widgets. Everything a station shows beside the model is made here, so all of them match.
import { clamp } from './kit.js';

/** Make an element. `h('p.note', { title: 'x' }, 'text', child)`. Strings are always text, never markup. */
export function h(spec, props, ...kids) {
  const [t, ...cls] = spec.split('.');
  const el = document.createElement(t || 'div'); if (cls.length) el.className = cls.join(' ');
  if (props && (typeof props !== 'object' || props.nodeType || Array.isArray(props))) { kids.unshift(props); props = null; }
  for (const [k, v] of Object.entries(props ?? {})) {
    if (v === undefined || v === null) continue;
    if (k.startsWith('on')) el.addEventListener(k.slice(2).toLowerCase(), v);
    else if (k in el && typeof v !== 'string') el[k] = v; else el.setAttribute(k, v);
  }
  for (const c of kids.flat(3)) if (c !== null && c !== undefined && c !== false) el.append(c.nodeType ? c : document.createTextNode(String(c)));
  return el;
}
/** Text with **bold**, `code` and [links](https://...). Returns nodes. */
export function rich(s) {
  const out = []; let last = 0;
  for (const m of String(s).matchAll(/\*\*(.+?)\*\*|`(.+?)`|\[(.+?)\]\((https?:[^)\s]+|#[\w-]+|[\w./-]+\.html)\)/g)) {
    out.push(s.slice(last, m.index));
    out.push(m[1] ? h('strong', m[1]) : m[2] ? h('code', m[2]) : h('a', { href: m[4], ...(m[4].startsWith('http') ? { target: '_blank', rel: 'noopener' } : {}) }, m[3]));
    last = m.index + m[0].length;
  }
  out.push(s.slice(last)); return out;
}
export const fmt = (x, d = 0) => Number(x).toLocaleString('en-US', { minimumFractionDigits: d, maximumFractionDigits: d });

let uid = 0;
const id = (p) => `${p}-${++uid}`;

/** A slider with its value beside the label. `.set(v)` moves it without calling `onInput`. */
export function slider({ label, min, max, step = 1, value, unit = '', format, onInput, ends, hint }) {
  const i = id('s'), show = format ?? ((v) => `${fmt(v, step < 1 ? String(step).split('.')[1]?.length ?? 1 : 0)}${unit ? ' ' + unit : ''}`);
  const out = h('output', { for: i }, show(value));
  const input = h('input', { type: 'range', id: i, min: String(min), max: String(max), step: String(step) });
  input.value = value;
  const fill = () => { input.style.setProperty('--at', `${((input.value - min) / (max - min)) * 100}%`); out.textContent = show(+input.value); input.setAttribute('aria-valuetext', show(+input.value)); };
  input.addEventListener('input', () => { fill(); onInput?.(+input.value); }); fill();
  const el = h('div.slider', h('label', { for: i }, h('span', label), out), input, ends && h('div.ends', h('span', ends[0]), h('span', ends[1])), hint && h('p.hint', rich(hint)));
  Object.defineProperty(el, 'value', { get: () => +input.value });
  return Object.assign(el, { set(v) { input.value = v; fill(); }, input });
}
/** A row of buttons where one is on. Options are [value, label] pairs. */
export function choice({ label, options, value, onChange }) {
  const row = h('div.choice', { role: 'group', 'aria-label': label });
  const set = (v) => { [...row.children].forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.v === String(v)))); };
  for (const [v, t] of options) row.append(h('button', { type: 'button', 'data-v': String(v), onClick: () => { set(v); onChange(v); } }, t));
  set(value);
  return Object.assign(h('div.field', label && h('span.name', label), row), { set });
}
/** A button. `kind` is 'main' (one per panel), 'plain' or 'quiet'. */
export function button(label, onClick, { kind = 'plain', icon: ic } = {}) {
  const b = h(`button.btn.${kind}`, { type: 'button', onClick }, ic && icon(ic), h('span', label));
  b.label = (t) => { b.lastChild.textContent = t; return b; };
  return b;
}
export function toggle({ label, value = false, onChange }) {
  const b = h('button.toggle', { type: 'button', role: 'switch', 'aria-checked': String(value), onClick: () => { const v = b.getAttribute('aria-checked') !== 'true'; b.set(v); onChange(v); } }, h('span.knob'), h('span', label));
  b.set = (v) => b.setAttribute('aria-checked', String(v)); return b;
}
export const row = (...k) => h('div.row', ...k);
export const note = (s) => h('p.note', rich(s));

let ear = null, earT = 0;
/** Read a line out to a screen reader once it has stood still for a moment. A new line replaces one still waiting. */
export function announce(text) {
  if (!ear) document.body.append((ear = h('div.unseen', { role: 'status' })));
  clearTimeout(earT); earT = setTimeout(() => { ear.textContent = text; }, 900);
}
/** The pass or fail line. Always words as well as colour. `.say(state, text)`, state 'ok' | 'bad' | 'warn' | 'idle'. */
export function verdict(text = '', state = 'idle') {
  const w = h('strong'), t = h('span'), el = h('div.verdict', w, t);
  let old = '';
  el.say = (s, msg, word) => { const k = s + msg + word; if (k === old) return el; old = k; el.dataset.state = s; w.textContent = word ?? { ok: 'Holds', bad: 'Fails', warn: 'Careful', idle: '' }[s]; t.textContent = msg; if (el.isConnected) announce(`${w.textContent} ${msg}`.trim()); return el; };
  return el.say(state, text);
}
/** A few live numbers. `readouts({ key: ['Label', 'unit'] })` returns an element with `.set({ key: text })`. */
export function readouts(defs) {
  const cells = {}, el = h('dl.readouts');
  for (const [k, [label, unit]] of Object.entries(defs)) { const v = h('b', '–'); cells[k] = v; el.append(h('div', h('dt', label), h('dd', v, unit && h('small', ' ' + unit)))); }
  el.set = (o) => { for (const [k, v] of Object.entries(o)) if (cells[k] && cells[k].textContent !== String(v)) cells[k].textContent = v; return el; };
  return el;
}
/**
 * Bars on one scale. Rows: { id, name, value, text, kind: 'ours' | 'other' | 'hot' | 'cold' }.
 * `limit: { value, text }` draws a line across them. `.set(id, value, text)` updates a row.
 */
export function bars({ rows, max, limit, title }) {
  const el = h('figure.bars', title && h('figcaption', title)), m = {}, plot = h('div.plot');
  for (const r of rows) {
    const b = h('i'), t = h('b', r.text ?? fmt(r.value)), line = h('div.bar', { 'data-kind': r.kind ?? 'other' }, h('span', r.name), h('div.track', b), t);
    m[r.id ?? r.name] = { b, t, line }; plot.append(line);
  }
  if (limit) plot.append(h('div.limit', { style: `--x:${clamp(limit.value / max) * 100}%` }, h('span', limit.text)));
  el.append(plot);
  el.set = (k, v, text) => { const q = m[k]; q.b.style.width = `${clamp(v / max) * 100}%`; q.line.classList.toggle('over', !!limit && v > limit.value); q.line.classList.toggle('off', v > max); if (text !== undefined) q.t.textContent = text; return el; };
  rows.forEach((r) => el.set(r.id ?? r.name, r.value, r.text));
  return el;
}
const NS = 'http://www.w3.org/2000/svg';
const s = (n, a = {}) => { const e = document.createElementNS(NS, n); for (const [k, v] of Object.entries(a)) e.setAttribute(k, v); return e; };
/**
 * A small line chart with one pair of axes, a crosshair and direct labels.
 * `x`, `y`: { min, max, label, unit, ticks?: [numbers], fmt?: fn }.
 * `series`: [{ name, kind: 'ours' | 'other' | 'hot' | 'cold', pts: [[x, y], ...] }]. `limit`: { y, text } or { x, text }.
 * `.data(series)` replaces the lines. `.at(x)` moves a marker for "you are here", null hides it.
 */
export function chart({ title, x, y, series = [], limit, height = 170, alt }) {
  const svg = s('svg', { role: 'img', 'aria-label': alt ?? title ?? '' }), tip = h('div.tip', { hidden: true });
  const el = h('figure.chart', title && h('figcaption', title), h('div.box', svg, tip));
  const pad = { l: 40, r: 12, t: 10, b: 34 }; let W = 340, here = null, lines = series;
  const fx = (v) => pad.l + ((v - x.min) / (x.max - x.min)) * (W - pad.l - pad.r), fy = (v) => height - pad.b - (clamp((v - y.min) / (y.max - y.min), -0.02, 1.02)) * (height - pad.b - pad.t);
  const nice = (a) => a.ticks ?? [a.min, (a.min + a.max) / 2, a.max], fm = (a) => a.fmt ?? ((v) => fmt(v, Math.abs(v) < 10 && v % 1 ? 1 : 0));
  const near = (p, v) => p.reduce((a, q) => (Math.abs(q[0] - v) < Math.abs(a[0] - v) ? q : a), p[0]);
  function draw() {
    svg.replaceChildren(); svg.setAttribute('viewBox', `0 0 ${W} ${height}`); svg.setAttribute('height', height);
    for (const v of nice(y)) { const g = s('line', { x1: pad.l, x2: W - pad.r, y1: fy(v), y2: fy(v), class: 'grid' }), t = s('text', { x: pad.l - 6, y: fy(v) + 4, 'text-anchor': 'end' }); t.textContent = fm(y)(v); svg.append(g, t); }
    nice(x).forEach((v, i, a) => { const t = s('text', { x: fx(v), y: height - pad.b + 15, 'text-anchor': i === 0 ? 'start' : i === a.length - 1 ? 'end' : 'middle' }); t.textContent = fm(x)(v); svg.append(t); });
    const xl = s('text', { x: (pad.l + W - pad.r) / 2, y: height - 4, 'text-anchor': 'middle', class: 'axis' }); xl.textContent = x.label ?? ''; svg.append(xl);
    if (limit) { const v = limit.y !== undefined; svg.append(s('line', v ? { x1: pad.l, x2: W - pad.r, y1: fy(limit.y), y2: fy(limit.y), class: 'lim' } : { x1: fx(limit.x), x2: fx(limit.x), y1: pad.t, y2: height - pad.b, class: 'lim' })); const t = s('text', v ? { x: W - pad.r, y: fy(limit.y) - 5, 'text-anchor': 'end', class: 'limt' } : { x: fx(limit.x) - 5, y: pad.t + 10, 'text-anchor': 'end', class: 'limt' }); t.textContent = limit.text; svg.append(t); }
    const ends = [];
    for (const L of lines) {
      if (!L.pts.length) continue;
      svg.append(s('path', { d: 'M' + L.pts.map(([a, b]) => `${fx(a).toFixed(1)},${fy(b).toFixed(1)}`).join('L'), class: `line ${L.kind ?? 'ours'}` }));
      if (lines.length > 1 || L.label) { const p = L.pts[Math.floor(L.pts.length * (L.labelAt ?? 0.98))] ?? L.pts.at(-1); let ty = fy(p[1]) - 7; while (ends.some((q) => Math.abs(q - ty) < 13)) ty += 13; ends.push(ty); const t = s('text', { x: Math.min(fx(p[0]), W - pad.r), y: clamp(ty, 11, height - pad.b - 3), 'text-anchor': 'end', class: 'name' }); t.textContent = L.name; svg.append(t); }
      if (here !== null) { const p = near(L.pts, here); svg.append(s('circle', { cx: fx(here), cy: fy(p[1]), r: 5, class: `dot ${L.kind ?? 'ours'}` })); }
    }
  }
  const move = (e) => {
    const r = svg.getBoundingClientRect(), v = x.min + (((e.clientX - r.left) * (W / r.width) - pad.l) / (W - pad.l - pad.r)) * (x.max - x.min);
    if (v < x.min || v > x.max || !lines.length) { tip.hidden = true; return; }
    tip.replaceChildren(h('b', `${fm(x)(v)} ${x.unit ?? ''}`), ...lines.filter((L) => L.pts.length).map((L) => h('span', `${L.name}: ${fm(y)(near(L.pts, v)[1])} ${y.unit ?? ''}`)));
    tip.hidden = false; tip.style.left = `${clamp(e.clientX - r.left, 60, r.width - 60)}px`;
  };
  svg.addEventListener('pointermove', move); svg.addEventListener('pointerleave', () => (tip.hidden = true));
  new ResizeObserver(([e]) => { const w = Math.round(e.contentRect.width); if (w && w !== W) { W = w; draw(); } }).observe(el);
  el.data = (d) => { lines = d; draw(); return el; }; el.at = (v) => { here = v; draw(); return el; }; el.limit = (l) => { limit = l; draw(); return el; };
  draw(); return el;
}
/** Table with a header row. Cells are text or nodes. */
export function table(head, rows) { return h('div.scroll', h('table', h('thead', h('tr', head.map((c) => h('th', { scope: 'col' }, c)))), h('tbody', rows.map((r) => h('tr', r.map((c) => h('td', typeof c === 'string' ? rich(c) : c))))))); }
/** A formula, set apart. Use Unicode for symbols, `sub` with _x and `sup` with ^x are not parsed. */
export const formula = (t) => h('p.formula', t);

// Line icons, 24 by 24, drawn for this page
const I = {
  roof: 'M3 17C6 8 18 8 21 17M3 17h18M7 17v3M17 17v3M8 12v5M12 10v7M16 12v5', wall: 'M4 4h16v16H4zM9 4v16M15 4v16M9 8l6 4-6 4', frame: 'M4 21V4h16v17M4 12h16M7 21c1-2 2 2 3 0s2 2 3 0 2 2 3 0',
  floor: 'M2 7h20M2 7v4c4 0 5-1 10-1s6 1 10 1V7M5 15v5M19 15v5M9 15h6', collar: 'M10 21v-9h4v9M7 12h10V9H7zM3 9h18V5H3z', fire: 'M12 21c-4 0-6-3-6-6 0-4 4-5 4-11 4 2 8 6 8 11 0 3-2 6-6 6z',
  cooling: 'M12 3v18M4 7.5l16 9M20 7.5l-16 9', store: 'M6 5c0-1 12-1 12 0v14c0 1-12 1-12 0zM6 11h12M6 15h12', basalt: 'M4 18l3-7 5-2 4 3 4 6zM9 5c0-1 1-1 1-2M14 6c0-1 1-1 1-2', sinks: 'M3 9h18M7 9v9M12 9v12M17 9v9M12 3v3',
  venturi: 'M2 5c6 0 7 4 10 4s4-4 10-4M2 19c6 0 7-4 10-4s4 4 10 4M4 12h12M13 9l3 3-3 3', leak: 'M12 3c4 5 6 8 6 11a6 6 0 0 1-12 0c0-3 2-6 6-11z', vibration: 'M3 12h3l2-7 4 14 3-10 2 3h4',
  gate: 'M12 3l8 3v6c0 5-4 8-8 9-4-1-8-4-8-9V6zM8.5 12l2.5 2.5 4.5-5', loop: 'M20 12a8 8 0 1 1-2.5-5.8M20 3v4h-4', network: 'M4 6h6v5H4zM14 13h6v5h-6zM10 8.5h4a3 3 0 0 1 3 3V13', racks: 'M6 3h12v18H6zM9 7h6M9 11h6M9 15h6', workshop: 'M4 20h16M7 20v-5l4-5 5 2M11 10l-1-4M16 12l3-2M16 12l1 3',
  tour: 'M5 21V4h13l-3 4 3 4H5', walk: 'M12 4a1.5 1.5 0 1 0 .01 0M12 8l-3 3 2 3-2 6M12 8l3 3 2 1M11 14l3 2 1 4', open: 'M4 9l8-5 8 5M4 15h16M4 20h16M12 9v4', build: 'M4 21h16M8 21V4h11M8 8h9M17 4v5M15 12h4v3h-4z', compare: 'M12 3v18M4 8h5v10H4zM15 11h5v7h-5z', test: 'M13 3L5 14h6l-1 7 8-11h-6z', sure: 'M11 4a7 7 0 1 0 .01 0M16 16l5 5M8.5 11l2 2 3.5-4',
  sound: 'M4 9v6h4l5 4V5L8 9zM16 9c1.500 2 1.500 4 0 6M18.500 6.500c3 3.500 3 7.500 0 11', mute: 'M4 9v6h4l5 4V5L8 9zM16.500 9.500l5 5M21.500 9.500l-5 5', sun: 'M12 8a4 4 0 1 0 .01 0M12 2v3M12 19v3M2 12h3M19 12h3M5 5l2 2M17 17l2 2M19 5l-2 2M7 17l-2 2', moon: 'M20 14A8 8 0 1 1 10 4a6.500 6.500 0 0 0 10 10z',
  list: 'M4 6h16M4 12h16M4 18h16', close: 'M5 5l14 14M19 5L5 19', left: 'M15 5l-7 7 7 7', right: 'M9 5l7 7-7 7', check: 'M4 12l5 6L20 6', home: 'M4 11l8-7 8 7M6 10v10h12V10',
};
export function icon(name) { const v = s('svg', { viewBox: '0 0 24 24', class: 'ico', 'aria-hidden': 'true' }); v.append(s('path', { d: I[name] ?? I.check })); return v; }
