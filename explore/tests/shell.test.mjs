// The page around the exhibits: files it points to exist, colours are readable, and every part is listed once.
import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync, readdirSync } from 'node:fs';
import FACTS from '../data/facts.js';

const root = new URL('../../', import.meta.url), read = (p) => readFileSync(new URL(p, root), 'utf8');
const html = read('index.html'), css = read('explore/style.css'), main = read('explore/js/main.js');
const files = ['explore/js/', 'explore/js/stations/', 'explore/js/modes/'].flatMap((d) => readdirSync(new URL(d, root)).filter((f) => f.endsWith('.js')).map((f) => d + f));

test('every local file the page names is there', () => {
  const named = [...html.matchAll(/(?:href|src)="([^"#]+)"/g), ...html.matchAll(/"(\.\/explore[^"]+)"/g)].map((m) => m[1]).filter((u) => !/^(https?|data):/.test(u));
  const fonts = [...css.matchAll(/url\((vendor[^)]+)\)/g)].map((m) => 'explore/' + m[1]);
  const pages = files.flatMap((f) => [...read(f).matchAll(/href: '([\w./-]+\.html)'|\]\(([\w./-]+\.html)\)/g)].map((m) => m[1] ?? m[2]));
  assert.ok(named.length > 10 && fonts.length > 5);
  for (const f of [...named, ...fonts, ...pages]) assert.ok(existsSync(new URL(f, root)), f);
});

test('each station and mode has a module, and each module is on the list', () => {
  for (const [name, dir] of [['STATIONS', 'stations'], ['MODES', 'modes']]) {
    const list = main.match(new RegExp(`const ${name} = \\[(.*?)\\]`))[1].match(/\w+/g);
    assert.deepEqual([...list].sort(), readdirSync(new URL(`explore/js/${dir}/`, root)).map((f) => f.replace('.js', '')).sort());
  }
});

test('links between parts lead to a part', () => {
  const ids = new Set(['start', ...main.match(/const (?:STATIONS|MODES) = \[.*?\]/g).join().match(/'(\w+)'/g).map((s) => s.slice(1, -1))]);
  for (const f of [...files, 'index.html']) for (const m of read(f).matchAll(/\]\(#([\w-]+)\)|href="#([\w-]+)"|href: '#([\w-]+)'/g)) assert.ok(ids.has(m[1] ?? m[2] ?? m[3]), `${f} -> ${m[0]}`);
});

test('sources in this repository exist, and other sources have a pinned commit', () => {
  for (const f of files) for (const [, repo, path] of read(f).matchAll(/\['([\w-]+\/[\w-]+)', '([\w./-]+)'/g)) {
    if (repo === 'aska-physical/optifab') assert.ok(existsSync(new URL(path, root)), `${f} -> ${path}`); else assert.ok(FACTS.commits[repo], `${f} -> ${repo}`);
  }
});

test('the notes on newer results name real stations', () => {
  for (const n of FACTS.since) for (const s of n.stations) assert.ok(existsSync(new URL(`explore/js/stations/${s}.js`, root)), n.id);
});

test('text can be read in both themes', () => {
  const block = (sel) => Object.fromEntries([...css.slice(css.indexOf(sel)).split('}')[0].matchAll(/--([\w-]+):(#[0-9a-f]{6})\b/g)].map((m) => [m[1], m[2]]));
  const light = (h) => [1, 3, 5].map((i) => parseInt(h.slice(i, i + 2), 16) / 255).map((x) => (x <= 0.04045 ? x / 12.92 : ((x + 0.055) / 1.055) ** 2.4)).reduce((s, x, i) => s + x * [0.2126, 0.7152, 0.0722][i], 0);
  const ratio = (a, b) => { const [x, y] = [light(a), light(b)].sort((p, q) => q - p); return (x + 0.05) / (y + 0.05); };
  const day = block(':root{'), night = { ...day, ...block(':root[data-theme=dark]{') };
  const pairs = { ink: ['paper', 'paper-2', 'line', 'ok-bg', 'bad-bg', 'warn-bg', 'sky-1', 'sky-2', 'sky-3'], 'ink-2': ['paper', 'paper-2'], link: ['paper', 'paper-2', 'warn-bg'], ok: ['ok-bg'], bad: ['bad-bg', 'paper', 'paper-2'], warn: ['warn-bg'], 'act-ink': ['act', 'hivis'] };
  for (const [name, t] of [['day', day], ['night', night]]) for (const [a, list] of Object.entries(pairs)) for (const b of list) assert.ok(ratio(t[a], t[b]) >= 4.5, `${name}: ${a} on ${b} is ${ratio(t[a], t[b]).toFixed(2)}`);
});

test('no text is set smaller than 13 px', () => { // sizes under 5 are in the metres of the walking map, not in pixels
  for (const f of ['explore/style.css', ...files]) for (const m of read(f).matchAll(/font(?:-size)?:[^;'"`}]*?\b(\d+(?:\.\d+)?)px/g)) assert.ok(+m[1] >= 13 || +m[1] < 5, `${f}: ${m[0]}`);
});
