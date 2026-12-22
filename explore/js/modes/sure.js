// How sure: the whole building painted by how far each part of the design has got, the control loop with its gaps,
// and the map of every repository behind it. All counts are read from the facts, never typed in.
import { WORD } from '../words.js';

// -------------------------------------------------------------- the sums, with nothing drawn
const LINEAGE = new Set(['builds_on', 'stated', 'direction', 'consumes']);
export const isLineage = (e) => LINEAGE.has(e.type);
/** Elements by status, in the order the statuses are defined. */
export function tally(unit) { return Object.keys(unit.statuses).map((s) => ({ status: s, list: unit.elements.filter((e) => e.status === s) })); }
/** Everything a repository rests on, itself included, in the layers named. */
export function restsOn(graph, id, layers = ['L0', 'L1', 'L2', 'L3']) {
  const got = new Set([id]), queue = [id], node = Object.fromEntries(graph.nodes.map((n) => [n.id, n]));
  while (queue.length) { const d = queue.pop(); for (const e of graph.edges) if (e.dst === d && isLineage(e) && !got.has(e.src) && layers.includes(node[e.src].layer)) { got.add(e.src); queue.push(e.src); } }
  return [...got].map((k) => node[k]);
}
/** The few repositories the building's sums are read from, with this one, which joins them up. */
export const core = (graph, id = 'aska-physical/optifab') => [id, ...graph.edges.filter((e) => e.dst === id && e.type === 'consumes').map((e) => e.src)];
export function neighbours(graph, id) { return { from: graph.edges.filter((e) => e.dst === id), to: graph.edges.filter((e) => e.src === id) }; }
/** Order each layer so that linked repositories sit near each other. Returns id -> { row, i, n }. */
export function layout(graph) {
  const rows = Object.keys(graph.layers).map((l) => graph.nodes.filter((n) => n.layer === l).map((n) => n.id)), where = {};
  const set = () => rows.forEach((r) => r.forEach((id, i) => { where[id] = i - (r.length - 1) / 2; })); set();
  for (let pass = 0; pass < 24; pass++) {
    for (const r of rows) { const want = {}; for (const id of r) { const p = graph.edges.filter((e) => e.src === id || e.dst === id).map((e) => where[e.src === id ? e.dst : e.src]); want[id] = p.length ? p.reduce((a, b) => a + b, 0) / p.length : where[id] * 1.4; } r.sort((a, b) => want[a] - want[b] || (a < b ? -1 : 1)); }
    set();
  }
  return Object.fromEntries(rows.flatMap((r, row) => r.map((id, i) => [id, { row, i, n: r.length }])));
}

// ------------------------------------------------------------------------- plain words
const LINK = {
  L1: 'Building to sensors', L2: 'Sensors to message', L3: 'Message to gate', L4: 'Gate to scheduler', L5: 'Scheduler to computers', L6: 'Computers to cooling', L7: 'Stores to safety margins', L8: 'Gate to machines', L9: 'Every step to the record', L10: 'New ideas to the gate',
};
// Elements with no part of their own, and the part of the building where they would live
const LIVES = { S3: ['roof'], S4: ['floor1', 'roof'], N2: ['floor1'], N3: ['racks0', 'racks1'], N4: ['yardpipes', 'pipes0', 'pipes1'], W1: ['control'], W2: ['control'], W3: ['control'], R2: ['control'], R3: ['control'], M1: ['racks0', 'racks1'], M2: ['control'], M3: ['racks0', 'racks1'], M4: ['racks0', 'racks1'], K2: ['control'], K3: ['control'] };
const RUNG = [
  ['claimed', 'Claimed', 'Written up, and checked by the people and programs that made it.'],
  ['preprint', 'Preprint', 'The full method is out in public, so anyone can look for the mistake.'],
  ['peer reviewed', 'Reviewed or in use', 'Independent experts have been through it, or it is built and working.'],
  ['replicated', 'Repeated', 'Somebody else did it again from scratch and got the same answer.'],
  ['verified', 'Formally verified', 'A computer has checked a proof, and a person has approved what was proved.'],
];
const REL = { builds_on: ['builds on', 'is built on by'], stated: ['says it builds on', 'is named as a base by'], direction: ['follows a question from', 'set the direction for'], consumes: ['reads numbers from', 'gives numbers to'], governs: ['follows rules from', 'sets rules for'], mentions: ['is mentioned with', 'is mentioned with'], indexes: ['is listed by', 'lists'], checked_unrelated: ['was checked against, with no link found,', 'was checked against, with no link found,'] };
// What the building takes from each of the few it rests on
const GIVES = { 'aska-physical/optifab': 'Joins the others up, and checks them against each other. This page is part of it.', 'aska-physical/funi-frame': 'The roof, the walls, the frame, the cooling and the cold store.', 'aska-physical/funi-floors': 'The arched floors, the column collars and leak feeling.', 'aska-physical/venturi-collars': 'The airflow sensors in the ducts that make their own power.', 'Moissanite-Labs/weft': 'The rule the gate goes by.' };
const EVID = { claimed: 0x2f7fe0, preprint: 0x7a4fd6, none: 0x9aa5ab }, GH = 'https://github.com/', hex = (n) => '#' + n.toString(16).padStart(6, '0');
const WORDN = ['No', 'One', 'Two', 'Three', 'Four', 'Five', 'Six', 'Seven', 'Eight', 'Nine', 'Ten'], num = (n) => WORDN[n] ?? String(n);

const css = `
.su-keys{display:grid;gap:2px}
.su-key{display:grid;grid-template-columns:20px 1fr auto;gap:0 11px;align-items:center;min-height:44px;padding:5px 10px;border:0;border-radius:9px;background:none;text-align:left;font-weight:600;line-height:1.25}
.su-key:hover{background:var(--paper)}.su-key[aria-pressed=true]{background:var(--ink);color:var(--paper)}
.su-key i,.su-dot{width:20px;height:20px;border-radius:5px;display:block;flex:none;box-shadow:inset 0 0 0 1px #0002}
.su-key b{font:700 22px/1 var(--cond)}
.su-key span+b+em{grid-column:2/-1;font-style:normal;font-weight:400;font-size:14.5px;line-height:1.35;padding-bottom:4px}
.su-zero{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin:0;padding:0;list-style:none}
.su-zero li{border:2px dashed var(--ink-2);border-radius:9px;padding:8px 10px;font-size:14px;line-height:1.25;font-weight:600}.su-zero b{display:block;font:700 28px/1 var(--cond);margin-bottom:3px}
.su-org{border-bottom:1px solid var(--line)}
.su-org>summary{display:flex;align-items:center;gap:5px;min-height:48px;cursor:pointer;font-weight:700;list-style:none}
.su-org>summary::-webkit-details-marker{display:none}
.su-org>summary span:first-child{flex:1}.su-org>summary .su-dot{width:13px;height:13px;border-radius:4px}
.su-org>summary .ico{width:18px;height:18px;transform:rotate(90deg);transition:transform .15s}.su-org[open]>summary .ico{transform:rotate(-90deg)}
.su-list{list-style:none;margin:0 0 10px;padding:0;display:grid;gap:2px}
.su-list>li>button{display:flex;gap:11px;align-items:center;width:100%;min-height:44px;padding:6px 9px;border:0;border-radius:8px;background:none;text-align:left;line-height:1.25;font-weight:500}
.su-list>li>button:hover,.su-list>li>button[aria-expanded=true]{background:var(--paper-2)}
.su-list>li>button .su-dot{width:16px;height:16px;border-radius:5px}.su-list>li>button .round{border-radius:50%}
.su-more{padding:4px 9px 12px 36px;display:grid;gap:9px;font-size:15px;line-height:1.4}
.su-more .btn{justify-self:start;min-height:42px}
.su-num{flex:none;display:grid;place-items:center;width:28px;height:28px;border-radius:50%;font:700 15px/1 var(--cond);color:#fff}
.su-num.gap{background:none!important;border:2px dashed #e02f2f;color:var(--ink)}
.su-ladder{list-style:none;margin:0;padding:0;display:grid;gap:4px}
.su-ladder li{display:grid;grid-template-columns:30px 1fr;gap:2px 10px;padding:9px 12px;border-radius:8px;background:var(--paper-2);margin-left:calc(var(--k)*11px);line-height:1.35;font-size:15px}
.su-ladder li>b{font:700 26px/1 var(--cond)}.su-ladder li.on{background:var(--ink);color:var(--paper)}.su-ladder strong{display:block}
.su-legend{display:flex;flex-wrap:wrap;gap:6px 16px;font-size:14.5px;font-weight:600}.su-legend span{display:flex;gap:7px;align-items:center}.su-legend i{width:15px;height:15px;border-radius:50%}.su-legend i.bar{width:24px;height:4px;border-radius:2px}
.su-repo{display:grid;gap:11px}.su-repo h3{font-size:25px;overflow-wrap:anywhere}
.su-repo ul{list-style:none;margin:0;padding:0;display:grid;gap:3px}
.su-repo li button{display:inline;padding:7px 0;min-height:34px;border:0;background:none;font-weight:600;color:var(--link);text-decoration:underline;text-underline-offset:.18em;text-align:left;overflow-wrap:anywhere}
.su-repo li{line-height:1.35;font-size:15.5px;display:flex;gap:10px;align-items:baseline}.su-repo li .su-dot{width:12px;height:12px}.su-dot.round{border-radius:50%}
.su-layer{translate:calc(-100% - 8px) -50%;width:104px;text-align:right;font-size:13.5px;font-weight:600;line-height:1.15;color:var(--ink)}.su-layer.small{opacity:1}
@media (max-width:760px){.su-layer{display:none}}
.su-links{display:flex;flex-wrap:wrap;gap:8px 20px;padding-top:14px;margin-top:20px;border-top:1px solid var(--line);font-weight:600}
.su-page{display:grid;gap:16px}.su-page h3{font-size:22px}
button.su-pin{pointer-events:auto;border:0;cursor:pointer;font-size:13.5px;padding:3px 8px 4px}button.su-pin:hover{background:var(--hivis);color:#10222b}
button.su-pin.small{pointer-events:none}`;

let live = null;

export default {
  id: 'sure', name: 'How sure?', hook: 'See what is worked out, what is a drawing and what is missing',
  enter(here, ctx) {
    const { world, building, ui, kit, facts, STATUS, calm, stations } = ctx, { h, icon, rich } = ui, { V, THREE } = kit, U = facts.unit, G = facts.graph;
    live ??= make(ctx); const L = live; world.scene.add(L.g); here.leave(() => L.g.removeFromParent());
    const colour = (s) => STATUS[s] ?? STATUS.specified, groups = tally(U).filter((t) => t.list.length), byId = Object.fromEntries(U.elements.map((e) => [e.id, e]));
    const count = (s) => groups.find((t) => t.status === s)?.list.length ?? 0;
    const el = ctx.sheet({ title: 'How sure are we?', lede: 'This is a design on paper. The colours show how far each part has got. Green means a computer program has checked the sums. It does not mean tested, and some numbers fed into the sums were chosen, such as how stiff the frame is.' });
    const page = h('div.su-page'); let tags = [], view = null;
    const pick = ui.choice({ label: 'Show', options: [['parts', 'The building'], ['loop', 'The loop'], ['work', 'The research']], value: 'parts', onChange: (v) => open(v) });
    el.append(h('style', css), h('div', { style: 'margin:16px 0' }, pick), page, h('div.su-links', h('a', { href: 'monograph.html' }, 'Read the monograph'), h('a', { href: GH + 'aska-physical/optifab/blob/main/docs/MODEL.md', target: '_blank', rel: 'noopener' }, 'Every sum, line by line'), h('a', { href: GH + 'aska-physical/optifab/issues', target: '_blank', rel: 'noopener' }, 'Tell us what is wrong')));
    const clear = () => { tags.forEach((t) => t.remove()); tags = []; }, tag = (...a) => { const t = here.tag(...a); tags.push(t); return t; };
    const chip = (s) => { const c = ctx.statusChip(s); c.textContent = (WORD[s]?.[0] ?? s).toLowerCase(); return c; };
    // Results published since the numbers were pinned, by the part they touch
    const news = (e) => facts.since.filter((n) => n.stations.some((id) => stations.find((s) => s.id === id)?.el?.includes(e.id)));

    /** Fly somewhere. On a phone the panel hides half the picture, so the lens opens up to fit the same scene in what is left. */
    function fly(v) {
      const w = innerWidth, H = innerHeight, vis = H - (w <= 760 ? H * 0.56 : 0), k = w <= 760 ? Math.max((0.95 * H) / w, (0.95 * H) / vis) / Math.min(2.1, Math.max(1, (1.25 * vis) / w)) : 1;
      return world.flyTo({ ...v, fov: k > 1 ? (Math.atan(Math.tan(Math.PI / 12) * Math.min(k, 2)) * 360) / Math.PI : 30 });
    }
    // Which parts belong to an element, and showing them on their own
    const partsOf = (id) => building.names().filter((n) => building.parts[n].el === id && n !== 'soil' && n !== 'truck'), ALWAYS = ['soil', 'site'];
    function only(names, { soil = 1 } = {}) { building.isolate(names ? { hide: ['trees', 'people', 'truck'], ghost: building.names().filter((n) => !names.includes(n) && !ALWAYS.includes(n)), soil } : { hide: ['people', 'trees', 'truck'] }); }
    const lens = (keep) => building.setLens((id) => (!keep || keep.includes(id) ? byId[id]?.status ?? 'none' : 'none'));
    const wide = () => fly({ pos: [98, 62, 122], target: [4, 8, 0], time: 1.5 });
    function flyToParts(names, k) {
      const was = building.open; building.setOpen(k); const box = new THREE.Box3(), b1 = new THREE.Box3();
      for (const n of names) { building.parts[n].g.updateWorldMatrix(true, true); box.union(b1.setFromObject(building.parts[n].g)); } building.setOpen(was); ctx.open(k);
      const c = box.getCenter(V()), s = box.getSize(V()), low = c.y < -2, d = Math.max(s.x * 0.75 + s.z * 0.55, s.y * 1.7, 9) * 2.05 + 6;
      fly({ pos: c.clone().addScaledVector(low ? V(0.9, 0.12, 0.62).normalize() : V(0.58, 0.42, 0.85).normalize(), d), target: c, time: 1.5 }); return V(c.x, box.max.y, c.z);
    }

    // ----------------------------------------------------------------- 1. the building
    function parts() {
      let on = null; const keys = h('div.su-keys', { role: 'group', 'aria-label': 'Press one to see only those parts' }), rows = {}, list = h('div');
      const total = U.elements.length, seen = U.elements.filter((e) => partsOf(e.id).length).length;
      const tell = h('p.note', { role: 'status' });
      for (const { status, list: l } of groups) keys.append(h('button.su-key', { type: 'button', 'aria-pressed': 'false', 'data-s': status, onClick: () => only1(on === status ? null : status) }, h('i', { style: `background:${hex(colour(status))}` }), h('span', WORD[status][0]), h('b', String(l.length))));
      function only1(s) {
        on = s; clear(); shut(); L.show(null);
        for (const b of keys.children) { const me = b.dataset.s === s; b.setAttribute('aria-pressed', String(me)); b.querySelector('em')?.remove(); if (me) b.append(h('em', WORD[s][1])); }
        const l = s ? groups.find((t) => t.status === s).list : U.elements, names = s ? l.flatMap((e) => partsOf(e.id)) : null;
        for (const e of U.elements) rows[e.id].li.hidden = !!s && e.status !== s;
        for (const d of list.children) { const some = [...d.querySelectorAll('li')].some((q) => !q.hidden); d.hidden = !some; d.open = !!s && some; }
        lens(); ctx.open(0.7);
        if (!s) { only(null); [['S2', 'Sums checked. Not built.'], ['H2', 'Design only'], ['G3', 'Design only'], ['F1', 'Idea only']].forEach(([id, t]) => label(byId[id], partsOf(id), t));
          tell.textContent = `${seen} of the ${total} are things you can see in the model. The rest are software, sensors and rules. All of them are in the list below.`; wide(); return; }
        if (!names.length) {
          const homes = [...new Set(l.flatMap((e) => LIVES[e.id] ?? []))]; if (homes.length) { lens([]); only(homes); } else { building.setLens(null); only(null); } wide();
          for (const e of l) if (LIVES[e.id]) label(e, LIVES[e.id], `${short(e.element)} would live here`, s === 'missing' ? 'tag bad' : 'tag');
          tell.textContent = homes.length ? 'None of these is a part you can see in the model. The places they would live are lit.' : 'These are rules for how the work is done, so there is nothing to light up.'; return;
        }
        only(names, { soil: names.includes('piles') ? 0.3 : 1 }); wide(); const late = new Set(l.flatMap(news)).size;
        tell.textContent = `The parts still in colour are the ones marked “${WORD[s][0].toLowerCase()}”. To move them on: ${WORD[s][2][0].toLowerCase()}${WORD[s][2].slice(1)}${late ? ` ${num(late)} newer results have changed some of these sums. You can read them in the list, under the parts they touch.` : ''}`;
        for (const e of l) { const p = partsOf(e.id); if (p.length) label(e, p); }
      }
      function label(e, names, text = short(e.element), cls = 'tag') { const was = building.open; building.setOpen(0.7); const b = new THREE.Box3(), q = new THREE.Box3(), main = names.includes('wells') ? ['wells'] : names.includes('roof') ? ['roof'] : names.includes('floor1') ? ['floor1'] : names.slice(0, 1); for (const n of main) { building.parts[n].g.updateWorldMatrix(true, true); b.union(q.setFromObject(building.parts[n].g)); } building.setOpen(was); const c = b.getCenter(V()); tag(text, V(c.x, b.max.y, main[0] === 'floor1' ? b.max.z : c.z), { cls, solid: cls === 'tag bad' }); }
      function shut() { for (const r of Object.values(rows)) { r.more.hidden = true; r.b.setAttribute('aria-expanded', 'false'); } }
      function choose(e) {
        const r = rows[e.id], was = !r.more.hidden; shut(); clear(); if (was) { only1(on); return; } r.more.hidden = false; r.b.setAttribute('aria-expanded', 'true'); ctx.sound.play('tick');
        const own = partsOf(e.id), names = own.length ? own : LIVES[e.id] ?? []; lens(own.length ? [e.id] : []);
        if (!names.length) { only(null); lens(); wide(); return; }
        only(names, { soil: names.includes('piles') ? 0.28 : 1 }); const outside = names.every((n) => ['chiller', 'pcm', 'basalt', 'plinths', 'fab', 'wells', 'piles', 'substation', 'yardpipes', 'soil'].includes(n));
        const top = flyToParts(names.includes('control') ? ['control'] : names, outside ? 0 : 0.75); tag(own.length ? short(e.element) : `${short(e.element)} would live here`, top, { cls: e.status === 'missing' ? 'tag bad' : 'tag', prio: 9 });
      }
      for (const org of U.organs) {
        const l = U.elements.filter((e) => e.organ === org), ul = h('ul.su-list');
        for (const e of l) {
          const go = stations.find((s) => s.el?.includes(e.id)), has = partsOf(e.id).length;
          const more = h('div.su-more', { hidden: true }, h('p', chip(e.status), ' ', WORD[e.status][1]), h('p', e.note), news(e).map((n) => h('p', h('strong', 'Found since: '), n.plain, ' ', h('a', { href: `${GH}${n.repo}/blob/${n.commit}/${n.path}`, target: '_blank', rel: 'noopener' }, 'See the result'))), h('p', h('strong', 'Where: '), `${e.where}. `, has ? '' : LIVES[e.id] ? 'It has no part of its own in the model, so the place it would live is lit.' : 'It is not a thing with a place, so nothing is lit.'), h('p', h('strong', 'What would move it on: '), WORD[e.status][2]),
            e.repos.length ? h('p', h('strong', 'From: '), ...e.repos.flatMap((r, i) => [i ? ', ' : '', h('a', { href: GH + r, target: '_blank', rel: 'noopener' }, r.split('/')[1] === '.github' ? r : r.split('/')[1])])) : null, go ? ui.button(`Go to ${go.name}`, () => ctx.go(go.id)) : null);
          const b = h('button', { type: 'button', 'aria-expanded': 'false', onClick: () => choose(e) }, h('i.su-dot', { style: `background:${hex(colour(e.status))}` }), h('span', e.element)), li = h('li', b, more); rows[e.id] = { li, more, b }; ul.append(li);
        }
        list.append(h('details.su-org', h('summary', h('span', org), l.map((e) => h('i.su-dot', { style: `background:${hex(colour(e.status))}`, title: WORD[e.status][0] })), icon('right')), ul));
      }
      page.replaceChildren(h('ul.su-zero', ['built on a site', 'tested on a bench', 'reviewed by an outside engineer'].map((t) => h('li', h('b', '0'), t))), h('div.try', { style: 'margin-top:0' }, h('p', { style: 'font-weight:600' }, 'Press a colour to see only those parts'), keys, tell), h('div', h('h3', `All ${total}, by group`), list));
      only1(null);
      // Pressing the model finds the line in the list
      for (const n of building.names()) { const id = building.parts[n].el; if (byId[id] && n !== 'soil') offs.push(here.onClick(building.parts[n].g, () => { if (view !== 'parts') return; const r = rows[id]; r.li.hidden = false; const d = r.li.closest('details'); d.hidden = false; d.open = true; if (r.more.hidden) choose(byId[id]); r.li.scrollIntoView({ block: 'center', behavior: calm ? 'auto' : 'smooth' }); })); }
    }
    let offs = [];

    // ---------------------------------------------------------------------- 2. the loop
    function loop() {
      const I = U.interfaces, n = (s) => I.filter((q) => q.status === s).length, rest = I.length - n('checked') - n('missing'), rows = [], ul = h('ol.su-list', { style: 'margin-top:4px' });
      building.setLens(null); only(null); ctx.open(0); L.show('loop'); fly({ pos: [12, 82, 142], target: [0, 15, 2], time: 1.6 });
      const choose = (i, scroll) => { const was = !rows[i].more.hidden; rows.forEach((r) => { r.more.hidden = true; r.b.setAttribute('aria-expanded', 'false'); }); L.arc(was ? -1 : i); if (!was) { rows[i].more.hidden = false; rows[i].b.setAttribute('aria-expanded', 'true'); if (scroll) rows[i].b.scrollIntoView({ block: 'center', behavior: calm ? 'auto' : 'smooth' }); } ctx.sound.play('tick'); };
      I.forEach((q, i) => {
        const more = h('div.su-more', { hidden: true }, h('p', chip(q.status), ' ', WORD[q.status]?.[1] ?? ''), h('p', `From ${q.from} to ${q.to}. ${q.note}`), h('p', h('strong', 'What would close it: '), WORD[q.status]?.[2] ?? ''));
        const b = h('button', { type: 'button', 'aria-expanded': 'false', onClick: () => choose(i) }, h(`span.su-num${q.status === 'missing' ? '.gap' : ''}`, { style: `background:${hex(colour(q.status))}` }, String(i + 1)), h('span', { style: 'flex:1' }, LINK[q.id] ?? `${q.from} to ${q.to}`), chip(q.status)); rows.push({ more, b }); ul.append(h('li', b, more));
        tag(h('span', innerWidth <= 760 ? String(i + 1) : `${i + 1}  ${LINK[q.id] ?? q.to}`), L.arcAt(i), { cls: `tag${q.status === 'missing' ? ' bad' : q.status === 'checked' ? ' ok' : ''}`, prio: q.status === 'missing' ? 5 : 2 });
      });
      L.arcs.forEach((a, i) => offs.push(here.onClick(a, () => choose(i, true))));
      page.replaceChildren(h('div.try', { style: 'margin-top:0' }, h('p', { style: 'font-weight:600' }, `${num(n('checked'))} of the ${num(I.length).toLowerCase()} links have had their sums checked. ${num(n('missing'))} ${n('missing') === 1 ? 'is' : 'are'} missing.`), h('p', `The idea is a building that senses itself and adjusts itself, round and round. For that, every link has to hold in a real building. Follow the yellow ball: it drops at the first gap. The other ${num(rest).toLowerCase()} links are drawings or ideas.`)), ul,
        ui.note('Links 1 to 7 run round in order. Links 8 to 10 hang off the gate and the record, and are drawn in the same ring so you can count them.'), stations.some((s) => s.id === 'workshop') ? ui.button('See the unfinished parts', () => ctx.go('workshop')) : '');
    }

    // ------------------------------------------------------------------ 3. the research
    function work() {
      const few = core(G); let all = false;
      const body = restsOn(G, 'aska-physical/optifab'), at = (e) => body.filter((n) => (n.evidence ?? 'none') === e).length, rows = {};
      building.setLens(null); only(null); ctx.open(0); L.show('work');
      const name = (id) => (id.endsWith('/.github') ? id : id.split('/')[1]), dot = (n) => h('i.su-dot.round', { style: `background:${hex(EVID[n.evidence ?? 'none'])}` });
      const pins = {}, far = () => fly(!all ? innerWidth <= 760 ? { pos: [14, 58, 140], target: [-3, 48, 0], time: 1.7 } : { pos: [24, 56, 222], target: [-3, 40, 0], time: 1.7 } : { pos: [26, 62, 236], target: [-3, innerWidth <= 760 ? 55 : 47, 0], time: 1.7 });
      for (const n of G.nodes) pins[n.id] = tag(name(n.id), L.nodeAt(n.id), { cls: 'tag su-pin', on: () => choose(n.id), prio: n.id === 'aska-physical/optifab' ? 9 : 1 + neighbours(G, n.id).from.length });
      L.balls.forEach((o, id) => offs.push(here.onClick(o, () => choose(id))));
      const names_ = Object.entries(G.layers).map(([l, t], i) => tag(t, L.shelfAt(i), { cls: 'su-layer', solid: true, prio: -1 }));
      let extra = []; const top = h('div.try', { style: 'margin-top:0' });
      const say = (n) => (n.evidence ? n.evidence : 'claims no result');
      function intro() {
        extra.forEach((t) => t.remove()); extra = []; for (const [k, p] of Object.entries(pins)) p.visible = all || few.includes(k); L.pick(null); const rows = L.only(all ? null : few); names_.forEach((t, i) => { t.visible = rows.has(i); }); building.setLens(null); only(null); rest.hidden = !all;
        if (!all) top.replaceChildren(h('p', { style: 'font-weight:600' }, 'For researchers'), h('p', `The sums behind this building sit in ${num(few.length).toLowerCase()} code repositories. Press one to see what it holds up.`),
          h('ul.su-list', { style: 'margin:0' }, few.map((id) => h('li', h('button', { type: 'button', onClick: () => choose(id) }, h('i.su-dot.round', { style: `flex:none;background:${id === few[0] ? '#ffd21f' : hex(EVID[G.nodes.find((n) => n.id === id).evidence ?? 'none'])}` }), h('span', h('strong', { style: 'display:block' }, name(id)), GIVES[id] ?? ''))))),
          ui.button(`Show all ${G.nodes.length}`, () => { all = true; intro(); }));
        else top.replaceChildren(h('p', { style: 'font-weight:600' }, `For researchers: ${G.nodes.length} repositories in ${Object.keys(G.layers).length} layers, with ${G.edges.length} links between them`), h('p', 'Maths at the bottom, rules at the top, the building underneath. Press any ball to see what it is for and which part of the building it holds up.'),
          h('div.su-legend', [['claimed', 'Claimed'], ['preprint', 'Preprint'], ['none', 'Claims no result']].map(([k, t]) => h('span', h('i', { style: `background:${hex(EVID[k])}` }), t)), h('span', h('i.bar', { style: 'background:#b8894f' }), 'Work passed on'), h('span', h('i.bar', { style: 'background:#9aa5ab;height:2px' }), 'Mention, rule or list')), ui.button(`Show only the ${num(few.length).toLowerCase()} that hold up the building`, () => { all = false; intro(); }));
        far();
      }
      function choose(id) {
        const n = G.nodes.find((q) => q.id === id), { from, to } = neighbours(G, id), ids = new Set([id, ...from.map((e) => e.src), ...to.map((e) => e.dst)]); ctx.sound.play('tick');
        extra.forEach((t) => t.remove()); extra = []; for (const [k, p] of Object.entries(pins)) p.visible = ids.has(k); L.only(null); names_.forEach((t) => { t.visible = true; });
        const used = U.elements.filter((e) => e.repos.includes(id)), names = [...new Set(used.flatMap((e) => { const p = partsOf(e.id); return p.length ? p : LIVES[e.id] ?? []; }))];
        const ends = []; if (names.length) { lens(used.map((e) => e.id)); only(names, { soil: names.includes('piles') ? 0.4 : 1 }); for (const e of used) { const p = partsOf(e.id), q = p.length ? p : LIVES[e.id] ?? []; if (!q.length) continue; const b = new THREE.Box3().setFromObject(building.parts[q[0]].g), c = b.getCenter(V()); c.y = Math.min(b.max.y, 12.4); if (!ends.some((v) => v.distanceTo(c) < 6)) { ends.push(c); if (ends.length < 4) { const t = here.tag(short(e.element), c, { cls: 'tag hot', prio: 3 }); extra.push(t); tags.push(t); } } } } else { building.setLens(null); only(null); }
        L.pick(id, ends);
        // Come close enough to read the neighbours, and keep the parts of the building in view
        const box = new THREE.Box3().setFromPoints([...[...ids].map((k) => L.nodeAt(k)), ...ends]), c = box.getCenter(V()), s = box.getSize(V()), d = Math.max((s.x + 26) * 1.75, (s.y + 24) * 2.15, 70);
        fly({ pos: [c.x + d * 0.12, c.y + d * 0.07, c.z + d], target: c, time: 1.3 });
        const said = new Map(), put = (other, w) => said.set(other, [...(said.get(other) ?? []), w]); from.forEach((e) => put(e.src, REL[e.type][0])); to.forEach((e) => put(e.dst, REL[e.type][1]));
        const line = ([other, w]) => { const o = G.nodes.find((q) => q.id === other), t = w.join(' and '); return h('li', dot(o), h('span', `${t[0].toUpperCase()}${t.slice(1)} `, h('button', { type: 'button', onClick: () => choose(other) }, name(other)))); };
        const out = G.nodes.find((q) => q.id === id), spare = U.not_placed.find((q) => q.repo === id);
        top.replaceChildren(h('div.su-repo', h('h3', name(id)), h('p', n.role), h('p.note', `Layer: ${G.layers[n.layer].toLowerCase()}. Evidence level: ${say(out)}.`),
          used.length ? h('p', h('strong', 'In this building: '), used.map((e) => short(e.element)).join(', ') + '.') : h('p', h('strong', 'In this building: '), spare ? `not used. ${spare.why}` : 'no part of its own.'),
          from.length + to.length ? h('ul', { 'aria-label': 'Neighbours' }, [...said].map(line)) : h('p', 'It has no recorded link to the others.'),
          h('div.row', h('a.btn.main', { href: GH + id, target: '_blank', rel: 'noopener' }, 'Open it on GitHub'), ui.button('Back to the map', intro))));
        el.scrollTo?.({ top: 0, behavior: calm ? 'auto' : 'smooth' });
      }
      const ladder = h('ol.su-ladder', RUNG.map(([k, t, w], i) => { const c = at(k); return h(`li${c ? '.on' : ''}`, { style: `--k:${i}` }, h('b', String(c)), h('span', h('strong', t), w)); }).reverse());
      const list = h('div', Object.entries(G.layers).map(([l, t]) => { const ns = G.nodes.filter((n) => n.layer === l); return h('details.su-org', h('summary', h('span', t), h('b', String(ns.length)), icon('right')), h('ul.su-list', ns.map((n) => h('li', h('button', { type: 'button', onClick: () => choose(n.id) }, dot(n), h('span', n.id)))))); }));
      const rest = h('div', h('h3', 'All of them, layer by layer'), list);
      page.replaceChildren(top, h('div', h('h3', 'How far up the scale it is'), h('p', { style: 'margin:6px 0 12px' }, `The building and the physical work under it take up ${body.length} of the ${G.nodes.length} repositories in the group. ${num(at('claimed'))} are at “claimed”: written up and checked by whoever made them, with no independent review. ${num(at('preprint'))} ${at('preprint') === 1 ? 'is a preprint' : 'are preprints'}. ${num(at('none'))} set a direction and claim no result. Nothing is higher.`), ladder,
        h('p.note', { style: 'margin-top:10px' }, 'Each step says what gets work onto it. The most useful next ones here are an outside engineer going through the sums, and a bench test of one floor piece, one tank and one duct collar.')), rest);
      intro();
    }

    function open(v) { view = v; clear(); offs.splice(0).forEach((f) => f()); L.show(null); building.setLens(null); ({ parts, loop, work })[v](); page.parentNode.scrollTop = 0; }
    here.every((dt, t) => L.tick(calm ? 0 : dt, t)); here.leave(() => L.show(null));
    open('parts');
  },
  exit() {},
};
/** The part of an element's name before the detail. */
const short = (s) => { const t = s.split(/[:,]/)[0]; return t.length > 44 ? t.slice(0, 43).replace(/\s\S*$/, '') : t; };

// ----------------------------------------------------------------------- the ring and the shelves
function make({ world, kit, facts, STATUS, calm, sound }) {
  const { THREE, V, C, own, mat, box, cyl, ball, group, flow, clamp } = kit, g = group(), ring = group(), map = group(); g.add(ring, map); ring.visible = map.visible = false;
  const G = facts.graph, I = facts.unit.interfaces, N = I.length;

  // ---- the ring: one arc a link, broken where a link is missing
  const Rr = 39, Y = 21, arcs = [], step = (Math.PI * 2) / N, on = (a, r = Rr, y = Y) => V(Math.cos(a) * r, y, -Math.sin(a) * r);
  const angle = (i, u) => -Math.PI / 2 + (i + u - 1.5) * step; // left to right across the front, with the first gap in the middle
  const bit = (i, u0, u1, r, m) => { const c = new THREE.CatmullRomCurve3(Array.from({ length: 9 }, (_, k) => on(angle(i, u0 + ((u1 - u0) * k) / 8)))); const o = new THREE.Mesh(new THREE.TubeGeometry(c, 24, r, 14), m); o.castShadow = true; const e = [u0, u1].map((u) => ball(r, m).translateX(0)); e.forEach((b, k) => b.position.copy(on(angle(i, k ? u1 : u0)))); return group(o, ...e); };
  I.forEach((q, i) => {
    const m = own(STATUS[q.status] ?? STATUS.specified, { roughness: 0.45 }); m.emissive.copy(m.color); m.emissiveIntensity = 0.12; let a;
    if (q.status === 'missing') a = group(bit(i, 0.03, 0.13, 0.5, m), bit(i, 0.87, 0.97, 0.5, m), ...[0.3, 0.5, 0.7].map((u) => { const o = new THREE.Mesh(new THREE.TorusGeometry(0.75, 0.09, 8, 24), m); o.position.copy(on(angle(i, u))); o.lookAt(on(angle(i, u + 0.05))); return o; }));
    else if (q.status === 'checked') a = bit(i, 0.035, 0.965, 1.05, m); else if (q.status === 'designed') a = bit(i, 0.035, 0.965, 0.62, m); else a = group(...[0, 1, 2, 3].map((k) => bit(i, 0.06 + k * 0.24, 0.2 + k * 0.24, 0.5, m)));
    a.userData.m = m; ring.add(a); arcs.push(a);
    const post = cyl(0.13, Y, 'steel', 0, 0, 0, 0.13, 8), p = on(angle(i, 0)); post.position.set(p.x, Y / 2, p.z); ring.add(post, ball(0.85, 'carbon', p.x, Y, p.z));
  });
  const runner = ball(1.35, own(C.hivis, { glow: 0.45 })); ring.add(runner);
  const gap = I.findIndex((q) => q.status === 'missing'), lip = gap < 0 ? N : gap + 0.13; let run = 0, fall = 0, chosen = -1;

  // ---- the shelves: a layer each, every repository a ball on a stem
  const places = layout(G), rows = Object.keys(G.layers), dx = 10.8, y0 = 22, dy = 10.6, half = (Math.max(...Object.keys(G.layers).map((l) => G.nodes.filter((q) => q.layer === l).length)) * dx) / 2 + 1, bend = (x) => (x / 60) ** 2 * 20 - 8, spots = {}, balls = new Map(), rads = {}, shelves = [];
  rows.forEach((l, r) => {
    const pts = [], K = 20; for (let i = 0; i <= K; i++) { const x = -half + (2 * half * i) / K; pts.push([x, bend(x)]); }
    const s = new THREE.Shape([...pts.map(([x, z]) => new THREE.Vector2(x, -(z + 2.6))), ...pts.slice().reverse().map(([x, z]) => new THREE.Vector2(x, -(z - 2.6)))]);
    const shelf = new THREE.Mesh(new THREE.ExtrudeGeometry(s, { depth: 0.22, bevelEnabled: false }).rotateX(-Math.PI / 2), mat('glass', { opacity: 0.34, roughness: 0.15 })); shelf.position.y = y0 + r * dy - 0.22; map.add(shelf);
    const edge = new THREE.Mesh(new THREE.TubeGeometry(new THREE.CatmullRomCurve3(pts.map(([x, z]) => V(x, y0 + r * dy - 0.1, z + 2.6))), 40, 0.13, 6), mat('white')); map.add(edge); shelves.push([shelf, edge]);
  });
  
  const ballM = Object.fromEntries(Object.entries(EVID).map(([k, c]) => [k, own(c, { roughness: 0.35 })])), faint = own(0x9fb4bf, { opacity: 0.3 }), hotM = own(C.hot, { glow: 0.35, roughness: 0.4 }), star = own(C.hivis, { glow: 0.25, roughness: 0.4 });
  for (const n of G.nodes) {
    const { row, i, n: k } = places[n.id], x = (i - (k - 1) / 2) * dx, tall = i % 2 ? 6.5 : 1.3, y = y0 + row * dy, z = bend(x), { from, to } = neighbours(G, n.id), r = 0.95 + 0.09 * Math.min(9, from.length + to.length);
    const b = ball(r, n.id === 'aska-physical/optifab' ? star : ballM[n.evidence ?? 'none'], x, y + tall, z), holder = group(b, cyl(0.11, tall, 'steel', x, y, z, 0.11, 8), cyl(0.6, 0.12, 'carbon', x, y, z, 0.6, 20)); b.userData.m = b.material;
    map.add(holder); balls.set(n.id, holder); holder.userData.b = b; spots[n.id] = V(x, y + tall, z); rads[n.id] = r;
  }
  const edgeM = own(C.memory, { roughness: 0.6 }), thinM = own(0x9aa5ab, { roughness: 0.8 }), edges = G.edges.map((e) => {
    const a = spots[e.src], b = spots[e.dst], mid = a.clone().add(b).multiplyScalar(0.5); mid.z += 3 + a.distanceTo(b) * 0.1; const flat = Math.abs(a.y - b.y) < 5; if (flat) mid.y += Math.min(3.4, 0.6 + a.distanceTo(b) * 0.06);
    const c = new THREE.QuadraticBezierCurve3(a, mid, b), line = isLineage(e), m = line ? edgeM : thinM, o = new THREE.Mesh(new THREE.TubeGeometry(c, 26, line ? 0.17 : 0.07, 6), m), wide = new THREE.Mesh(new THREE.TubeGeometry(c, 26, 0.3, 8), hotM); wide.visible = false; map.add(o, wide); return { e, o, wide, m, c };
  });
  // They carry a little light of their own after dark
  world.onNight((k) => { for (const m of [...Object.values(ballM), star, edgeM, thinM, ...arcs.map((a) => a.userData.m)]) { m.emissive.copy(m.color); m.emissiveIntensity = 0.1 + 0.5 * k; } });
  let beads = [], beams = [];
  const drop = () => { [...beads, ...beams].forEach((o) => { o.removeFromParent(); o.geometry.dispose(); }); beads = []; beams = []; };

  return {
    g, arcs, balls, nodeAt: (id) => V(spots[id].x, spots[id].y + rads[id] * 0.8, spots[id].z), arcAt: (i) => on(angle(i, 0.5), Rr, Y + 1.2),
    shelfAt: (r) => V(-half, y0 + r * dy, bend(half)),
    show(k) { ring.visible = k === 'loop'; map.visible = k === 'work'; run = fall = 0; drop(); this.arc(-1); if (k !== 'work') this.pick(null); },
    arc(i) { chosen = i; arcs.forEach((a, k) => { a.userData.m.emissiveIntensity = k === i ? 0.75 : world.isNight() ? 0.5 : 0.12; }); },
    /** Show only these repositories and the links between them, or all with null. Returns the rows in use. */
    only(ids) {
      const on = (id) => !ids || ids.includes(id), used = new Set(ids ? ids.map((id) => places[id].row) : rows.keys());
      for (const [k, b] of balls) b.visible = on(k); if (ids) for (const { e, o } of edges) o.visible = on(e.src) && on(e.dst);
      shelves.forEach((s, r) => s.forEach((o) => { o.visible = used.has(r); })); return used;
    },
    pick(id, ends = []) {
      drop(); const near = new Set([id]); for (const { e, o, wide } of edges) { const hit = id && (e.src === id || e.dst === id); if (hit) { near.add(e.src); near.add(e.dst); } o.visible = !id; wide.visible = !!hit; }
      for (const [k, h] of balls) { const b = h.userData.b; b.material = !id || near.has(k) ? b.userData.m : faint; b.castShadow = !id || near.has(k); b.scale.setScalar(k === id ? 1.45 : 1); }
      if (!id) return;
      for (const { e, c } of edges) if (e.src === id || e.dst === id) { const f = flow(c, { color: 0xfff1e0, size: 0.44, gap: 4.5, speed: 7 }); map.add(f); beads.push(f); }
      // from the work down to the parts it holds up
      for (const p of ends) { const a = spots[id], c = new THREE.QuadraticBezierCurve3(a, V((a.x + p.x) / 2, (a.y + p.y) / 2 + 3, Math.max(a.z, p.z) + 14), p), beam = new THREE.Mesh(new THREE.TubeGeometry(c, 40, 0.2, 8), own(C.hot, { basic: true, opacity: 0.45 })), f = flow(c, { color: C.hot, size: 0.55, gap: 3.4, speed: 11 }); map.add(beam, f); beams.push(beam); beads.push(f); }
    },
    tick(dt) {
      if (map.visible && dt) beads.forEach((f) => f.tick(dt));
      if (!ring.visible) return;
      // The ball runs round until the first gap, then drops
      if (!dt) { runner.position.copy(on(angle(0, lip), Rr, Y + 1.7)); return; }
      if (run < lip) { run = Math.min(lip, run + dt * 0.42); const k = angle(0, run); runner.position.copy(on(k, Rr, Y + (run % 1 < 0.02 ? 1.9 : 2.1))); }
      else { const was = fall; fall += dt; const h = Y + 2.1 - 4.9 * 2.2 * fall * fall, k = angle(0, lip + Math.min(fall, 1) * 0.09), first = Math.sqrt((Y + 0.75) / (4.9 * 2.2)), b = fall - first; const y = b < 0 ? h : 1.35 + Math.abs(Math.sin(b * 5)) * 4 * Math.exp(-b * 2.4); if (b >= 0 && was < first) sound.play('thud'); runner.position.copy(on(k, Rr, y)); if (fall > 3.4) { run = fall = 0; } }
    },
  };
}
