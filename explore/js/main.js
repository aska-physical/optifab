// Starts the page: builds the world, loads the stations and the ways of looking, and moves between them.
import FACTS from '../data/facts.js';
import * as kit from './kit.js';
import * as ui from './ui.js';
import { sound } from './sound.js';
import { WORD } from './words.js';
import { createWorld } from './world.js';
import { createBuilding, STATUS } from './building.js';

const { h, icon, rich, button } = ui, { V, damp } = kit;
const $ = (id) => document.getElementById(id);
const panel = $('panel'), dock = $('dock'), dialog = $('inside'), body = document.body, root = document.documentElement;

export const ZONES = {
  shell: 'The shell', floor: 'The floors', cool: 'The cooling', sense: 'The senses', point: 'The point of it all', brain: 'Software in the control room',
};
// The order people walk it in: things you can build first, software last. A station that fails to load is left out, and the rest still work.
const STATIONS = ['roof', 'wall', 'frame', 'floor', 'collar', 'fire', 'cooling', 'store', 'sinks', 'basalt', 'vibration', 'venturi', 'leak', 'racks', 'workshop', 'gate', 'loop', 'network'];
const MODES = ['tour', 'walk', 'open', 'build', 'compare', 'test', 'sure'];

// ----------------------------------------------------------- the visitor's own things
const store = { get(k, d) { try { return JSON.parse(localStorage.getItem('optifab.' + k)) ?? d; } catch { return d; } }, set(k, v) { try { localStorage.setItem('optifab.' + k, JSON.stringify(v)); } catch { /* private window */ } } };
const tried = new Set(store.get('tried', []));

// ------------------------------------------------------------------------- the world
let world, flat = false;
try { world = createWorld($('view'), $('tags')); } catch (e) { console.warn('No WebGL, showing the panels only.', e); flat = true; world = flatWorld(); }
const building = createBuilding(world);

function flatWorld() {
  // Without WebGL the panels, their sliders and charts still work.
  const ticks = new Set(), scene = new kit.THREE.Scene(), nil = () => () => {};
  return { THREE: kit.THREE, scene, camera: new kit.THREE.PerspectiveCamera(), controls: { target: V(), enabled: false, update() {} }, canvas: $('view'), overlay: $('tags'), calm: true, locked: false,
    flyTo: () => Promise.resolve(true), setInset() {}, onClick: nil, onDrag: nil, tag: () => ({ el: h('div'), at: V(), text() {}, remove() {} }), onTick(f) { ticks.add(f); return () => ticks.delete(f); },
    setNight() {}, isNight: () => false, onNight() {}, start() { let l = 0, c = 0; const go = (t) => { requestAnimationFrame(go); const dt = Math.min(0.05, (t - l) / 1000); l = t; c += dt; ticks.forEach((f) => f(dt, c)); }; requestAnimationFrame(go); } };
}

const HOME = { pos: V(110, 72, 139), target: V(-3, 9, 0) };
let openGoal = 0, now = null; // `now` is the station or mode on screen
world.onTick((dt) => { if (Math.abs(building.open - openGoal) > 0.0015) building.setOpen(world.calm ? openGoal : damp(building.open, openGoal, 3.2, dt)); });

/** Things a station adds while it is on screen. All of them go when the visitor leaves. */
function scope() {
  const undo = [];
  const keep = (f) => { undo.push(f); return f; };
  return {
    /** Label a point in the model. */
    tag(...a) { const t = world.tag(...a); keep(() => t.remove()); return t; },
    onClick: (...a) => keep(world.onClick(...a)), onDrag: (...a) => keep(world.onDrag(...a)), every: (f) => keep(world.onTick(f)),
    later(f, s) { const t = setTimeout(f, s * 1000); keep(() => clearTimeout(t)); return t; },
    leave: keep, end() { undo.splice(0).reverse().forEach((f) => { try { f(); } catch (e) { console.error(e); } }); },
  };
}

export const ctx = {
  world, building, kit, ui, sound, facts: FACTS, STATUS, ZONES, calm: world.calm, flat,
  stations: [], modes: {}, tried,
  go, home, done, toast,
  /** Lift the roof and upper floor. 0 closed, 1 fully open. */
  open(k) { openGoal = k; },
  fly: world.flyTo,
  /** Show or hide the pins that lead to the stations. */
  pins(on) { ctx.stations.forEach((s) => { s.tag.visible = on; }); },
  /** Fill the panel from a mode. Returns the body element. */
  sheet, closeSheet, store,
};

// ------------------------------------------------------------------------------ panel
const landing = () => body.classList.contains('landing');
const boxOf = (el) => { const r = el.getBoundingClientRect(); return [r.left - 6, r.top - 6, r.right + 6, r.bottom + 6]; };
let boxes = null; // where the words are, read again after the page changes shape
world.avoid = () => (boxes ??= [...$('bar').children, dock, ...(landing() ? $('hello').children : [])].filter((el) => el.offsetWidth).map(boxOf));
/** Keep the model in the middle of whatever the panel or the words leave free. */
function inset() {
  boxes = null;
  if (landing()) return overview(0);
  const small = innerWidth <= 760, on = !panel.hidden;
  world.setInset(on && !small ? 420 : 0, on && small ? panel.offsetHeight : 0);
}
/** Stand where the whole building fits beside the words on a wide screen, or below them on a narrow one. */
function overview(time = 1.8) {
  const words = $('hello').getBoundingClientRect(), low = dock.children.length ? dock.getBoundingClientRect().top : innerHeight, beside = matchMedia('(min-width:1001px), (min-width:641px) and (max-height:520px)').matches;
  const w = innerWidth - (beside ? words.right : 0), hgt = Math.max(low - (beside ? 60 : words.bottom), 150);
  world.setInset(beside ? words.right * 0.72 : 0, beside ? 0 : innerHeight - words.bottom - low);
  const k = Math.max((innerHeight * 1.02) / w, (innerHeight * 0.62) / hgt, 0.9);
  world.flyTo({ pos: HOME.pos.clone().sub(HOME.target).multiplyScalar(k).add(HOME.target), target: HOME.target, time, fit: false });
}
function sheet({ zone, title, lede, foot, onClose = home }) {
  document.title = `${title} | OptiFab`;
  const inner = h('div.body');
  const low = h('button.x.fold', { type: 'button', 'aria-label': 'Show the panel', 'aria-expanded': 'true', onClick: () => { const folded = panel.classList.toggle('low'); low.setAttribute('aria-expanded', String(!folded)); inset(); } }, icon('left'));
  low.hidden = innerWidth > 760;
  panel.classList.remove('low');
  panel.replaceChildren(h('div.head', h('div', zone && h('p.zone', zone), h('h2', { tabIndex: -1 }, title)), low, h('button.x', { type: 'button', 'aria-label': 'Close', onClick: onClose }, icon('close'))), inner);
  if (lede) inner.append(h('p.lede', rich(lede)));
  if (foot) panel.append(foot);
  panel.hidden = false; body.classList.add('panelled'); body.classList.remove('landing'); inset();
  return inner;
}
function closeSheet() { panel.hidden = true; panel.replaceChildren(); body.classList.remove('panelled'); document.title = 'Inside OptiFab'; if (!landing()) inset(); }
addEventListener('resize', inset);

/** On a phone the answer can sit below the fold. After a press it is brought into view, and again if it grows while the model moves. */
const answer = new ResizeObserver(([{ target }]) => {
  const page = panel.querySelector('.body'); if (!page?.contains(target)) return answer.disconnect();
  const a = page.getBoundingClientRect(), b = target.getBoundingClientRect(), under = Math.min(b.bottom + 12 - a.bottom, b.top - 8 - a.top), over = b.top - 8 - a.top;
  if (under > 0 || over < 0) page.scrollBy({ top: under > 0 ? under : over, behavior: world.calm ? 'auto' : 'smooth' });
});
panel.addEventListener('click', (e) => {
  answer.disconnect(); if (innerWidth > 760 || !e.target.closest('.try button')) return;
  const box = panel.querySelector('.verdict'); if (box) answer.observe(box); // it reports once straight away
});
for (const k of ['pointerdown', 'wheel']) panel.addEventListener(k, () => answer.disconnect(), { passive: true }); // the visitor is scrolling now

const REPO = 'https://github.com/';
const PALE_INK = new Set(['tested_code', 'missing']); // the two colours dark enough for white words
function statusChip(s) { return h('span.status', { style: `background:#${(STATUS[s] ?? STATUS.specified).toString(16).padStart(6, '0')};color:${PALE_INK.has(s) ? '#fff' : '#081217'}` }, (WORD[s]?.[0] ?? s).toLowerCase()); }
ctx.statusChip = statusChip;

const nodesOf = (list) => list.flatMap((x) => (typeof x === 'string' ? h('p', rich(x)) : x.nodeType ? x : [x.h && h('h3', x.h), x.p && h('p', rich(x.p)), x.eq && ui.formula(x.eq), x.list && h('ul', x.list.map((l) => h('li', rich(l)))), x.table && ui.table(...x.table)])).filter(Boolean);

function sureTab(s) {
  const out = [];
  for (const id of s.el ?? []) {
    const e = FACTS.unit.elements.find((q) => q.id === id);
    if (e) out.push(h('div', h('p', statusChip(e.status), ' ', h('strong', e.element)), h('p.note', WORD[e.status]?.[1] ?? ''), e.note && h('details', h('summary', 'The record’s own note, for researchers'), h('p.note', e.note))));
  }
  for (const n of FACTS.since.filter((q) => q.stations.includes(s.id))) out.push(h('div.since', h('strong', 'Found since'), n.plain, ' ', h('a', { href: `${REPO}${n.repo}/blob/${n.commit}/${n.path}`, target: '_blank', rel: 'noopener' }, 'See the result')));
  if (s.sure) out.push(...nodesOf(s.sure));
  if (s.sources?.length) {
    out.push(h('h3', 'Where the numbers come from'), h('ul', s.sources.map(([repo, path, what]) => {
      const c = FACTS.commits[repo], url = repo === 'aska-physical/optifab' ? `${REPO}${repo}/blob/main/${path}` : `${REPO}${repo}/blob/${c ?? 'main'}/${path}`;
      return h('li', h('a', { href: url, target: '_blank', rel: 'noopener' }, `${repo.split('/')[1]}/${path}`), what ? `: ${what}` : '');
    })));
  }
  return out;
}

function openStation(s) {
  const list = ctx.stations, i = list.indexOf(s), prev = list[(i - 1 + list.length) % list.length], next = list[(i + 1) % list.length];
  const inner = sheet({ zone: ZONES[s.zone], title: s.title, lede: s.lede,
    foot: h('div.foot', h('button', { type: 'button', onClick: () => go(prev.id) }, icon('left'), prev.name), h('button', { type: 'button', style: 'text-align:right', onClick: () => go(next.id) }, next.name, icon('right'))) });
  const box = h('div.try'), here = scope(); inner.append(box);
  ctx.pins(false);
  openGoal = s.open ?? 0; building.isolate(s.isolate ?? {});
  world.flyTo({ fov: 30, time: 1.7, ...s.view });
  s.live ??= s.setup?.(ctx) ?? {};
  if (s.live.group) { if (!s.live.group.parent) world.scene.add(s.live.group); s.live.group.visible = true; }
  s.live.enter?.(here, box);
  if (s.live.tick) here.every(s.live.tick);
  if (!box.childNodes.length) box.remove();
  if (s.value) inner.append(h('div.value', s.value.map((v) => h('div', h('b', v.big), h('span', v.label), v.was && h('s', v.was)))));
  const tabs = [['On site', () => nodesOf(s.site ?? [])], ['How it works', () => nodesOf(s.hood ?? [])], ['How sure are we?', () => sureTab(s)]];
  const page = h('div.tab', { role: 'tabpanel', id: 'tabpage' }), bar = h('div.tabs', { role: 'tablist', 'aria-label': 'About this part' });
  const pick = (k) => { [...bar.children].forEach((b, j) => { b.setAttribute('aria-selected', String(j === k)); b.tabIndex = j === k ? 0 : -1; }); page.setAttribute('aria-labelledby', `tab-${k}`); page.replaceChildren(...tabs[k][1]()); };
  tabs.forEach(([t], k) => bar.append(h('button', { type: 'button', role: 'tab', id: `tab-${k}`, 'aria-controls': 'tabpage', onClick: () => pick(k) }, t)));
  bar.addEventListener('keydown', (e) => {
    const k = [...bar.children].indexOf(e.target), n = tabs.length, to = { ArrowRight: (k + 1) % n, ArrowLeft: (k - 1 + n) % n, Home: 0, End: n - 1 }[e.key];
    if (k >= 0 && to !== undefined) { e.preventDefault(); pick(to); bar.children[to].focus(); }
  });
  inner.append(bar, page); pick(0);
  now = { id: s.id, end() { here.end(); s.live.exit?.(); if (s.live.group) s.live.group.visible = false; sound.hush(); } };
}

function openMode(m) {
  const here = scope(); ctx.pins(false);
  building.isolate(); openGoal = 0;
  m.enter(here, ctx);
  now = { id: m.id, end() { here.end(); m.exit?.(ctx); building.setLens(null); building.setBuild(null); sound.hush(); } };
}

// ------------------------------------------------------------------------- moving about
function leave() { const n = now; now = null; n?.end(); world.locked = false; world.controls.enabled = !flat; }
function show(id) {
  const s = ctx.stations.find((q) => q.id === id), m = ctx.modes[id], from = now?.id, had = panel.contains(document.activeElement);
  if (from === id) return;
  leave();
  body.classList.toggle('landing', !s && !m);
  if (!s && !m && (STATIONS.includes(id) || MODES.includes(id))) toast('That part is not here yet. It opens as soon as it has loaded.');
  try { if (s) openStation(s); else if (m) openMode(m); } catch (e) { console.error(e); toast('That part did not load. The rest still works.'); }
  if (!s && !m) {
    building.isolate(); openGoal = 0.62; ctx.pins(true); closeSheet(); overview();
    // Back to the pin they came in by, once it is on screen again
    if (had) setTimeout(() => { if (document.activeElement === body) (ctx.stations.find((q) => q.id === from)?.tag.el ?? dock.querySelector(`[data-id="${from}"]`))?.focus({ preventScroll: true }); }, 120);
  }
  boxes = null;
  [...dock.children].forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.id === id)));
  if ((s || m) && document.activeElement !== body) panel.querySelector('h2')?.focus({ preventScroll: true });
}
function go(id) {
  if (location.hash === '#' + id) return show(id);
  location.hash = id;
  setTimeout(() => { if (location.hash !== '#' + id) show(id); }); // some embedded frames do not let the address change
}
function home() { go('start'); }
addEventListener('hashchange', () => { dialog.open && dialog.close(); show(location.hash.slice(1) || 'start'); });
addEventListener('keydown', (e) => { if (e.key === 'Escape' && !dialog.open && now) home(); });

let toastT;
function toast(t) { const el = $('toast'); el.textContent = t; el.classList.add('on'); clearTimeout(toastT); toastT = setTimeout(() => el.classList.remove('on'), Math.max(2800, t.length * 75)); }

/** Stamp a station as tried. When all are stamped the roof gets its tree, as on a real site. */
function done(id) {
  if (tried.has(id) || !ctx.stations.some((s) => s.id === id)) return;
  tried.add(id); store.set('tried', [...tried]); mark();
  const left = ctx.stations.filter((s) => !tried.has(s.id)).length;
  sound.play('chime');
  if (left) toast(`Stamped. ${ctx.stations.length - left} of ${ctx.stations.length} parts tried.`); else topOut(true);
}
function mark() { ctx.stations.forEach((s) => { const yes = tried.has(s.id); s.tag.el.classList.toggle('done', yes); s.tag.el.setAttribute('aria-label', yes ? `${s.name}, tried` : s.name); }); }
let tree = null;
function topOut(fresh) {
  if (!tree) {
    const { group, cyl, mat, THREE } = kit; tree = group(cyl(0.12, 1.4, 'trunk'));
    for (let i = 0; i < 4; i++) tree.add(cyl(1.15 - i * 0.24, 1.1, 'leaf', 0, 0.8 + i * 0.7, 0, 0.05, 14));
    const flag = new THREE.Mesh(new THREE.PlaneGeometry(1.6, 0.9), mat('hot', { side: THREE.DoubleSide })); flag.position.set(0.9, 4.4, 0); tree.add(flag, cyl(0.03, 1.6, 'steel', 0.08, 3.4));
    tree.position.set(-12.5, 1.4, 14); tree.scale.setScalar(1.25); building.parts.roof.g.add(tree);
  }
  if (fresh) { sound.play('fanfare'); toast('Every part tried. The crew has put a tree on the roof: it is topped out.'); }
}

// --------------------------------------------------------------------- the full list
function fillDialog() {
  const cols = h('div.cols');
  for (const [z, name] of Object.entries(ZONES)) {
    const list = ctx.stations.filter((s) => s.zone === z); if (!list.length) continue;
    cols.append(h('section', h('h3', name), list.map((s) => h(`button.go${tried.has(s.id) ? '.done' : ''}`, { type: 'button', onClick: () => { dialog.close(); go(s.id); } }, icon(s.id), h('div', h('b', s.name), h('span', s.hook))))));
  }
  cols.append(h('div.more', h('a', { href: 'monograph.html' }, 'Read the monograph'), h('a', { href: REPO + 'aska-physical/optifab' }, 'Code, proofs and sums'), h('a', { href: REPO + 'aska-physical/optifab/blob/main/docs/MODEL.md' }, 'Every derivation'), h('a', { href: REPO + 'aska-physical' }, 'Aska Physical')));
  dialog.replaceChildren(h('div.top', h('h2', { id: 'inside-title' }, 'What’s inside'), h('button.x.tool', { type: 'button', 'aria-label': 'Close', onClick: () => dialog.close() }, icon('close'))), cols);
}
function openList() { fillDialog(); dialog.showModal(); }
dialog.addEventListener('click', (e) => { if (e.target === dialog) dialog.close(); });

// ----------------------------------------------------------------------------- toolbar
const nightBtn = h('button.tool', { type: 'button', onClick: () => setNight(!world.isNight(), true) });
const soundBtn = h('button.tool', { type: 'button', onClick: () => { sound.set(!sound.on); paintTools(); } });
function setNight(on, save) { world.setNight(on, !save); if ((root.dataset.theme === 'dark') !== on) root.dataset.theme = on ? 'dark' : 'light'; if (save) store.set('night', on); paintTools(); }
function paintTools() {
  const n = root.dataset.theme === 'dark';
  nightBtn.replaceChildren(icon(n ? 'sun' : 'moon')); nightBtn.setAttribute('aria-label', n ? 'Daylight' : 'Night'); nightBtn.title = n ? 'Daylight' : 'Night';
  soundBtn.replaceChildren(icon(sound.on ? 'sound' : 'mute')); soundBtn.setAttribute('aria-label', sound.on ? 'Turn sound off' : 'Turn sound on'); soundBtn.title = sound.on ? 'Turn sound off' : 'Turn sound on';
}
$('tools').append(soundBtn, nightBtn, h('button.tool', { type: 'button', onClick: openList, 'aria-label': 'What’s inside' }, icon('list'), h('span', 'What’s inside')));
setNight(store.get('night', null) ?? (root.dataset.theme ? root.dataset.theme === 'dark' : matchMedia('(prefers-color-scheme: dark)').matches));
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', (e) => { if (store.get('night', null) === null) setNight(e.matches); });
new MutationObserver(() => { const d = root.dataset.theme === 'dark'; if (d !== world.isNight()) { world.setNight(d); paintTools(); } }).observe(root, { attributes: true, attributeFilter: ['data-theme'] });

// ------------------------------------------------------------------------------- start
/** Put `x` into `list` at its place in `order`, however late it arrives. Returns that place. */
function slot(list, x, order) { const k = list.findIndex((q) => order.indexOf(q.id) > order.indexOf(x.id)), at = k < 0 ? list.length : k; list.splice(at, 0, x); return at; }
function addStation(s) {
  slot(ctx.stations, s, STATIONS);
  const at = V(...s.pin), base = at.y;
  s.tag = world.tag(h('div', icon(s.id), h('span', s.name)), at, { cls: 'pin', on: () => go(s.id), prio: s.prio ?? 1 });
  s.tag.el.title = s.hook; s.tag.visible = landing();
  if (s.ride) world.onTick(() => { at.y = base + building.parts[s.ride].g.position.y - building.parts[s.ride].home.y; });
  mark(); arrived(s.id);
}
const docked = [];
function addMode(m) {
  ctx.modes[m.id] = m; if (m.dock === false) return;
  const b = h('button', { type: 'button', 'data-id': m.id, title: m.hook, 'aria-label': m.name, onClick: () => (now?.id === m.id ? home() : go(m.id)) }, icon(m.id), h('span', m.name));
  dock.insertBefore(b, dock.children[slot(docked, m, MODES)] ?? null); boxes = null; arrived(m.id);
}
let open = false; // true once the visitor has been let in
function arrived(id) { if (open && !now && location.hash === '#' + id) show(id); }
/** Load modules side by side. One that fails is left out, and one that is slow joins the others when it arrives. */
const load = (dir, ids, add) => Promise.all(ids.map((id) => import(`./${dir}/${id}.js`).then((m) => add(m.default)).catch((e) => console.warn(`${dir}/${id} did not load:`, e?.message ?? e))));
world.start(); overview(0);
const all = Promise.all([load('stations', STATIONS, addStation), load('modes', flat ? MODES.filter((m) => m !== 'walk') : MODES, addMode)]);
all.then(() => { // a start button that leads nowhere gives way to the list
  const lost = [...$('starts').querySelectorAll('a')].filter((a) => !ctx.modes[a.hash.slice(1)]);
  if (lost.length) { lost.forEach((a) => a.remove()); $('starts').append(button('See what’s inside', openList)); }
});
await Promise.race([all, new Promise((res) => setTimeout(res, 6000))]);
if (ctx.stations.length && ctx.stations.every((s) => tried.has(s.id))) topOut(false);
if (flat) { body.classList.add('flat'); $('starts').prepend(h('p.note', { role: 'status' }, 'This browser cannot draw 3D here. The panels, numbers and charts still work.')); }
open = true; show(location.hash.slice(1) || 'start');
root.dataset.ready = 'yes';
if (new URLSearchParams(location.search).has('debug')) window.optifab = ctx;
