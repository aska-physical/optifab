// Build it: the whole job from bare ground to switch-on, played or scrubbed. Every moving thing is a pure
// function of the step and how far through it we are, so the slider can run it backwards too.
import { job, warming, columnHead } from '../models/test.js';
import { sky, framer } from './test.js';

const css = `
.bd-now{background:var(--paper);border-radius:9px;padding:13px 15px;display:grid;gap:7px;line-height:1.42}
.bd-now h3{font-size:23px}.bd-now .was{color:var(--ink-2);font-size:15px}
.bd-now .ask{padding:7px 10px;border-radius:7px;background:var(--warn-bg);font-size:15px;line-height:1.35}
.bd-now .fig{display:flex;gap:10px;align-items:baseline;border-top:1px solid var(--line);padding-top:8px;font-size:15px;line-height:1.3}
.bd-now .fig b{flex:none;font:700 30px/1 var(--cond);white-space:nowrap}
.bd-list{list-style:none;margin:6px 0 0;padding:0;display:grid}
.bd-list button{display:flex;gap:11px;align-items:center;width:100%;min-height:44px;padding:5px 8px;border:0;border-radius:8px;background:none;text-align:left;font-weight:600;line-height:1.2}
.bd-list button:hover{background:var(--paper-2)}
.bd-list i{flex:none;display:grid;place-items:center;width:28px;height:28px;border-radius:50%;border:2px solid var(--line);font:600 15px/1 var(--cond)}
.bd-list .past i{background:var(--ink);border-color:var(--ink);color:var(--paper)}
.bd-list [aria-current] i{background:var(--act);border-color:var(--act);color:var(--act-ink)}
.bd-list [aria-current]{background:var(--paper-2)}`;

/** The steps in order. Everything below refers to them by name. */
const S = { ground: 0, columns: 1, pans: 2, pour: 3, gentle: 4, board: 5, walls: 6, arches: 7, roofLoad: 8, services: 9, racks: 10, full: 11, on: 12 };
const LIT = 0.5, GABLE = 0.86; // how far through the last step the lights come on, and through the roof step the arch ends are closed

let live = null;

export default {
  id: 'build', name: 'Build it', hook: 'Put the whole building up, from bare ground to switch-on',
  enter(here, ctx) {
    const { world, building, ui, facts, sound, toast } = ctx, { h, fmt } = ui;
    live ??= make(ctx); const L = live; world.scene.add(L.group); L.group.visible = true;
    const dark = sky(ctx, here), fly = framer(ctx, here), J = job(facts), steps = script(J, facts, fmt), N = steps.length;
    let P = 0, playing = false, shown = -1, mine = false, old = 0, tags = [];

    const el = ctx.sheet({ title: 'Build it yourself', lede: 'Put the building up from bare ground. Press the button, or pull the slider back and forth. The order is our own reading, and an engineer has to set it.' });
    const box = h('div.try'), go = ui.button('Start building', () => press(), { kind: 'main' });
    const bar = ui.slider({ label: 'The job', min: 0, max: N, step: 0.01, value: 0, format: (v) => (v >= N ? 'Finished' : `Step ${Math.min(N, Math.floor(v) + 1)} of ${N}`), onInput: (v) => { hold(); P = v; }, ends: ['Bare ground', 'Switched on'] });
    const title = h('h3'), say = h('p'), was = h('p.was'), ask = h('p.ask'), big = h('b'), what = h('span'), now = h('div.bd-now', { 'aria-live': 'polite' }, title, say, h('p.fig', big, what), was, ask);
    const list = h('ol.bd-list', steps.map((s, i) => h('li', h('button', { type: 'button', onClick: () => { reveal(); mine = false; P = i + (ctx.calm ? 0.999 : 0.001); if (!ctx.calm) start(); } }, h('i', String(i + 1)), h('span', s.title)))));
    box.append(h('style', css), go, bar, now); el.append(box, list, ui.note('Nothing here has been built or tested. One lift is drawn for many, and the machines are sized to suit the picture. The strips glow so that you can see them. Steel this warm would not. Other pages leave off the fire boards, to show the strips, and the plant on the roof. The hot rock silos and the workshop are only ideas, so this job leaves them out.'));

    function start() { playing = true; go.label('Pause'); }
    function hold() { playing = false; go.label(P >= N ? 'Build it again' : 'Keep building'); }
    /** On a phone, bring the step up past the introduction. */
    const reveal = () => { if (innerWidth <= 760) box.scrollIntoView({ block: 'start', behavior: ctx.calm ? 'auto' : 'smooth' }); };
    function press() {
      reveal();
      if (ctx.calm) { P = P >= N - 0.002 ? 0.999 : Math.min(N, Math.floor(P) + 1.999); return; } // reduced motion: one finished step at a time
      if (playing) return hold(); if (P >= N) { P = 0; } mine = false; start(); show(true);
    }
    function show(force) {
      const i = Math.min(N - 1, Math.floor(P)), late = !!steps[i].then && P - i >= steps[i].then.at, key = i + (late ? 0.5 : 0); if (key === shown && !force) return;
      const s = { ...steps[i], ...(late ? steps[i].then : {}) }, line = (el, word, text) => { el.hidden = !text; if (text) el.replaceChildren(...ui.rich(`**${word}:** ${text}`)); };
      if (key !== shown) { tags.forEach((t) => t.remove()); tags = (s.tags ?? []).map(([text, at, cls]) => here.tag(text, at, { cls: `tag ${cls ?? ''}`, prio: 2 })); }
      shown = key; title.textContent = s.title; say.replaceChildren(...ui.rich(s.say)); line(was, 'The usual way', s.was); line(ask, 'Not worked out yet', s.ask); big.textContent = s.big; what.textContent = s.what;
      [...list.children].forEach((li, k) => { const b = li.firstChild; b.classList.toggle('past', k < i); k === i ? b.setAttribute('aria-current', 'step') : b.removeAttribute('aria-current'); });
      building.isolate({ soil: s.soil ?? 1, ghost: s.ghost }); ctx.open(s.open ?? 0); dark.set(s.dusk ? 1 : 0);
      if (!mine) fly({ time: ctx.calm ? 0 : 1.7, ...s.view });
    }
    world.canvas.addEventListener('pointerdown', grab); function grab() { mine = playing; }
    here.leave(() => world.canvas.removeEventListener('pointerdown', grab));
    here.onClick(L.crane, press); // the crane is a play button too
    here.leave(() => { L.group.visible = false; L.restore(); });
    here.every((dt, t) => {
      if (playing) {
        P = Math.min(N, P + dt / steps[Math.min(N - 1, Math.floor(P))].secs);
        if (P >= N) { hold(); sound.play('fanfare'); toast('Finished. Hats off to the crew.'); }
      }
      if (P !== old && (playing || ctx.calm)) bar.set(P >= N - 0.002 ? N : Math.floor(P * 100) / 100); // rounded down, so the end of a step does not read as the next one
      if (ctx.calm && P !== old) go.label(P >= N - 0.002 ? 'Start again' : 'Next step');
      show();
      if (playing) L.sounds(old, P, sound);
      old = P; L.pose(P, dt, t, ctx.calm);
    });
    if (ctx.calm) { go.label('Next step'); P = 0.999; }
    show(true);
  },
  exit() {},
};

// ------------------------------------------------------------------ what the panel says, step by step
function script(J, F, fmt) {
  const col = F.floors.aci318_punching_collar_313psf.funi_floor_with_collar, cas = F.floors.funicular_cassette_9mx3m_313psf, W = warming(), head = columnHead(F), pct = (x) => `${fmt(x * 100)}%`;
  const f1 = F.frame.domain_1_funicular_radiative_roof, f4 = F.frame.domain_4_top_down_seismic_cellular_frame, f5 = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling;
  return [
    { title: 'Piles that do two jobs', secs: 12, soil: 0.32, view: { pos: [92, 30, 122], target: [0, 3, 0] }, tags: [['Water pipes inside each pile', [-23.75, -9, 22.5], 'cold']],
      say: 'The piles hold the building up. Each one also has water pipes cast inside, so it can pass heat into the ground. Test every loop for leaks before the pour and again after it. Then the ground slab goes on top.', ask: 'how the piles join the slab and the columns. Pile caps and drains are not designed.', big: '200', what: `piles, each 25 m long. Together they pass ${fmt(f5.Q_energy_piles_MW * 1000)} kW of heat into the ground.` },
    { title: 'Columns, each with a ring', secs: 8, view: { pos: [48, 25, 72], target: [-5, 6.5, 0] }, tags: [['Ring, still loose', [-18, 5.4, 18]]],
      say: 'A ring of carbon fibre and memory steel is set round the head of each column. It stays loose for now, because there is no floor for it to squeeze. Later it stops the column punching through the floor.', was: 'a thicker slab, or a wide concrete head cast on every column.', big: `${fmt(col.phi_Vn_active_collar_kN)} kN`, what: `is what each column head holds once the ring grips. Without the ring it is ${fmt(col.phi_Vc_uncollared_kN)} kN.` },
    { title: 'Floor pans that stack', secs: 13, view: { pos: [38, 36, 104], target: [-9, 8, 4] },
      say: 'The pans nest like paper cups. They are designed to stack 25 high on one flatbed. A crane lowers each one in between the columns.', was: 'plywood moulds, built up and taken down on every bay.', ask: 'what carries the pans that end between two columns. Two in every three do.', big: `${J.pans} pans`, what: `of 27 m² cover one floor. That is ${J.trucks} truckloads.` },
    { title: 'Pour, then wait', secs: 10, view: { pos: [46, 30, 74], target: [2, 5, 4] }, tags: [['Props here? Not worked out', [13.5, 3.2, 25]]],
      say: 'Concrete goes straight into the pans. Each pan is its own mould and stays there for good. Then the crew waits for the concrete to harden.', was: 'a flat slab with four times as much concrete, then all its formwork to strip out.', ask: 'whether the pans need props under the wet concrete, and how many days to wait.', big: `${fmt(J.concrete_m3)} m³`, what: `of concrete in one floor, before any solid column heads. A flat slab for the same load takes ${fmt(J.otherConcrete_m3)} m³.` },
    { title: 'A first gentle warm', secs: 8, view: { pos: [27, 1.5, 33], target: [12, 5.0, 14], fov: 42 }, tags: [['Memory-steel strips', [20.5, 4.9, 24.9], 'hot']],
      say: 'Strips of memory steel run under each rib. A current warms them, and they shrink and pull the floor tight. The column rings are warmed too, and begin to grip. Go gently. With no load on the floor, too much pull cracks the top.', was: 'steel cables, pulled one by one by a crew with jacks.', big: `${W.bare_C} °C`, what: `is the most this bare floor can take, by our sum. With its finishes on it is ${W.empty_C}\u00a0°C.` },
    { title: 'Close the channels against fire', secs: 8, view: { pos: [24, 1.4, 33], target: [11, 5.0, 15], fov: 42 }, tags: [['Fire board over mortar', [20.5, 4.85, 24.9]]],
      say: 'Mortar is packed round the strips, and a fire board closes each channel. The power leads stay within reach, because the strips are warmed again later.', was: 'an ordinary slab needs no board. Its steel sits inside the concrete.', big: '2 hours', what: 'is how long the strips keep their pull in a fire, by our sum. The thin concrete above them has not been checked.' },
    { title: 'Walls, held up by props', secs: 9, view: { pos: [74, 44, 92], target: [0, 5, 0] }, tags: [['Props stay until the roof is on', [12, 7.5, 27.5]]],
      say: 'Each panel is two thin skins with insulation between, tied by carbon pins. Carbon hardly carries heat, so the cold does not leak through. The walls only brace the building once every edge is joined, so until then each panel leans on a prop.', was: 'solid concrete panels, also propped, with steel pins that let heat through.', big: `${fmt(J.panel_t, 1)} t`, what: `for a full-height panel 3 m wide. The usual concrete one is ${fmt(J.otherPanel_t, 1)} t.` },
    { title: 'Roof arches, each in one piece', secs: 11, view: { pos: [72, 48, 92], target: [0, 8, 0] },
      say: 'Every arch comes down whole, with its carbon string already fitted. It needs a wide-load lorry and a big crane. Rods tie it to the columns, so it needs no gravel on top to stop the wind lifting it.', was: 'deep steel trusses, then a deck, then tonnes of ballast.', big: `${fmt(J.arch_t, 1)} t`, what: `for one arch, 24 m across and 3 m wide. It is ${fmt(f1.mass_reduction_vs_460kg_ballasted_roof_pct)}% lighter than a ballasted roof.` },
    { title: 'Load the roof, then tighten it', secs: 11, ghost: ['wallFront'], view: { pos: [20, 6, 84], target: [1, 10.2, 10], fov: 28 }, tags: [['Stand-ins for the plant', [12.5, 14.4, 23]], ['Strings pull the arches tight', [-12.5, 10.75, 24], 'hot']], then: { at: GABLE, ghost: [], tags: [['Stand-ins for the plant', [12.5, 14.4, 23]], ['Curved panels close the ends', [-12.5, 11.6, 25.3]]] },
      say: 'The plant goes up first. Then the memory steel in the strings is warmed, and it pulls the feet of each arch together. Do it the other way round and the full pull can crack a bare arch. Last, curved panels close the ends.', ask: 'where the plant stands on the roof.', big: `${fmt(W.roofStrip_t, 1)} t`, what: `has to be on each arch before the full pull, by our sum. Each one is designed for ${fmt(W.roofPlant_t)}\u00a0t of plant.` },
    { title: 'Ducts, pipes and power', secs: 10, view: { pos: [17, 3.2, 45], target: [5.5, 3.9, 20], fov: 30 }, tags: [['Small ones go through the ribs', [8.28, 5.45, 25], 'cold'], ['Big ducts stay below', [3, 4.9, 7.5]]],
      say: 'The wall props come out. The front wall is left off here so you can see in. Small ducts and pipes pass through holes in the ribs. The big ones still run below, over the aisles.', was: 'a flat slab with a second ceiling of ducts hung underneath.', big: `${cas.story_height_saved_vs_pt_plenum_mm} mm`, what: 'of height saved under the arched floor, if all the services can go through the ribs. That is not settled.' },
    { title: 'Racks, from both sides at once', secs: 10, open: 0.54, view: { pos: [70, 19.5, 22], target: [2, 11, 0] }, tags: [['Both sides together', [4, 13, 0], 'ok']],
      say: 'First the column rings get their full warm, because the racks need their grip. Then fill both sides of each row of columns together. With racks on one side only, the column heads twist and, by our sum, the rings fail. The lid is lifted here so you can see in.', ask: 'whether the rings can be warmed fully before the floor strips are.', was: 'one side of the hall first, then the other.', big: pct(head.oneSide), what: `of the strength of a ring is used with full racks on one side only. With the load even it is ${pct(head.ours)}.` },
    { title: 'The full warm', secs: 9, open: 0.52, view: { pos: [46, 1.6, 60], target: [5, 9.6, 8], fov: 34 }, tags: [['Weight on first', [6, 12.6, 15]], ['Then the full pull', [18, 8.9, 24.8], 'hot']],
      say: `Now there is weight on the floor, the strips are warmed again, this time all the way to ${W.full_C} °C. That gives the floor its full pull. It stays tight after it cools, with no jacks.`, ask: 'how to tighten the aisles and empty bays, which may never carry that much.', big: `${fmt(W.floor_kPa, 1)} kPa`, what: `has to be on the floor first, by our sum, and no more than about ${fmt(W.most_kPa)} kPa. Past that, a floor that has only been warmed gently cracks underneath.` },
    { title: 'The yard, then switch on', secs: 16, view: { pos: [92, 34, 64], target: [24, 2, 0] }, tags: [['Chiller run by waste heat', [36, 4.4, -6], 'hot'], ['Tanks of cold salt', [36, 4.4, 9], 'cold']], then: { at: LIT, dusk: true, open: 0.52, view: { pos: [78, 40, 104], target: [0, 6.5, 0] }, tags: [] },
      say: 'In the yard, a chiller runs on the servers’ own waste heat. Then the racks light up, warm water starts to move, and the building begins to cool itself.', was: 'compressor chillers, and often cooling towers that evaporate water.', big: `${fmt(f4.structural_dead_mass_tonnes)} t`, what: `of roof, walls and upper floor. The ordinary building in our sums has ${fmt(f4.conv_structural_dead_mass_tonnes)}\u00a0t. Columns and foundations are left out of both.` },
  ];
}

// ---------------------------------------------------------------------------------- the site
function make({ world, building, kit }) {
  const { THREE, V, mat, own, box, cyl, group, many, pipe, path, slabShape, flow, person, sign, clamp, lerp, smooth, damp } = kit;
  const B = building, parts = B.parts, DIM = B.DIM, g = group(), Y = V(0, 1, 0), m4 = new THREE.Matrix4(), q4 = new THREE.Quaternion(), v1 = V(), v2 = V(), s1 = V();
  g.name = 'build';
  const win = (u, a, b) => clamp((u - a) / (b - a));
  /** Struts between pairs of points, for lattice work. */
  const struts = (pairs, m, r) => many(new THREE.BoxGeometry(1, 1, 1), m, pairs.length, (i, d) => { const [a, b] = pairs[i]; v1.set(...a); v2.set(...b); d.position.copy(v1).add(v2).multiplyScalar(0.5); v2.sub(v1); d.scale.set(r, v2.length(), r); d.quaternion.setFromUnitVectors(Y, v2.normalize()); });
  /** A thin rod whose ends can move. */
  const rod = (r, m, k = r) => { const o = box(1, 1, 1, m); o.set = (a, b) => { o.position.copy(a).add(b).multiplyScalar(0.5); v2.copy(b).sub(a); o.scale.set(r, Math.max(v2.length(), 1e-3), k); o.quaternion.setFromUnitVectors(Y, v2.normalize()); return o; }; return o; };

  // ---- copies of a building part that arrive one by one
  const seqs = [];
  function seq(src, holder, rank, { w = 0.08, from = [0, 3, 0], grow = false } = {}) {
    const n = src.count, o = new THREE.InstancedMesh(src.geometry, src.material, n), base = [];
    for (let i = 0; i < n; i++) { const m = new THREE.Matrix4(); src.getMatrixAt(i, m); base.push(m); }
    o.castShadow = src.castShadow; o.receiveShadow = true; o.frustumCulled = false; holder.add(o);
    const r = base.map((m, i) => rank(i, v1.setFromMatrixPosition(m).clone())); let last = -1;
    o.set = (u) => {
      if (u === last) return; last = u; o.visible = u > 0; if (!o.visible) return;
      for (let i = 0; i < n; i++) {
        const e = clamp((u - r[i]) / w), k = 1 - (1 - e) ** 3;
        if (e <= 0) m4.makeScale(0, 0, 0); else if (grow) { m4.copy(base[i]); m4.elements[5] *= Math.max(k, 1e-3); m4.elements[13] -= (1 - k) * grow / 2; }
        else { m4.copy(base[i]); m4.elements[12] += from[0] * (1 - k); m4.elements[13] += from[1] * (1 - k); m4.elements[14] += from[2] * (1 - k); }
        o.setMatrixAt(i, m4);
      }
      o.instanceMatrix.needsUpdate = true;
    };
    seqs.push(o); return o;
  }
  const like = (name) => { const p = parts[name], o = group(); o.position.copy(p.home); o.quaternion.copy(p.g.quaternion); o.userData.follow = p; g.add(o); return o; };
  const inst = (name, k = 0) => parts[name].g.children.filter((c) => c.isInstancedMesh)[k];
  /** `n` lifts between u = a and b. Lift j has landed at `land(j)`. */
  const lifts = (n, a, b) => ({ n, a, b, c: (b - a) / n, land: (j) => a + (j + 0.6) * ((b - a) / n) });

  // ================================================================== the tower crane
  const C0 = V(0, 0, -31.5), MAST = 35, hookPos = V(-20, 20, 20);
  const crane = group(), slew = group();
  {
    const lat = [], seg = 17, a = 1;
    for (let i = 0; i < seg; i++) { const y0 = 1.2 + i * 2, y1 = y0 + 2, f = i % 2 ? 1 : -1;
      for (const s of [-1, 1]) lat.push([[-a * f, y0, a * s], [a * f, y1, a * s]], [[a * s, y0, -a * f], [a * s, y1, a * f]], [[-a, y1, a * s], [a, y1, a * s]], [[a * s, y1, -a], [a * s, y1, a]]); }
    crane.add(box(7, 1.2, 7, 'concrete'), struts([[-a, -a], [a, -a], [-a, a], [a, a]].map(([x, z]) => [[x, 1, z], [x, MAST, z]]), 'hivis', 0.26), struts(lat, 'hivis', 0.11), box(3, 0.7, 3, 'steel', 0, MAST), slew);
    slew.position.y = MAST + 0.7;
    const jib = [], jl = 72, step = 3;
    for (let x = 1; x < jl; x += step) { const e = Math.min(x + step, jl), mid = (x + e) / 2; for (const s of [-1, 1]) jib.push([[x, 0.8, s * 0.75], [mid, 2.4, 0]], [[mid, 2.4, 0], [e, 0.8, s * 0.75]]); jib.push([[x, 0.8, -0.75], [x, 0.8, 0.75]]); }
    slew.add(cyl(1.7, 0.8, 'steel', 0, 0), box(2.4, 1.2, 2.4, 'hivis', 0, 0.6),
      struts([[[1, 0.8, -0.75], [jl, 0.8, -0.75]], [[1, 0.8, 0.75], [jl, 0.8, 0.75]], [[1, 2.4, 0], [jl - 1, 2.4, 0]], [[-1, 1, -0.7], [-19, 1, -0.7]], [[-1, 1, 0.7], [-19, 1, 0.7]]], 'hivis', 0.2), struts(jib, 'hivis', 0.1),
      struts([[[-0.7, 1.6, -0.7], [0, 9.5, 0]], [[0.7, 1.6, -0.7], [0, 9.5, 0]], [[-0.7, 1.6, 0.7], [0, 9.5, 0]], [[0.7, 1.6, 0.7], [0, 9.5, 0]]], 'hivis', 0.2), struts([[[0, 9.4, 0], [28, 2.4, 0]], [[0, 9.4, 0], [54, 2.4, 0]], [[0, 9.4, 0], [-17, 1.2, 0]]], 'carbon', 0.1),
      box(6.5, 0.1, 1.6, 'galv', -9, 1.05), box(3, 1.5, 1.4, 'steel', -9, 1.15), ...[0, 1, 2].map((i) => box(1.2, 3, 1.7, 'concreteDark', -14.4 - i * 1.35, -1.6)),
      box(1.6, 1.9, 1.4, 'white', 1.9, -1.4, 1.5), box(0.06, 1.1, 1.2, 'carbon', 2.73, -0.8, 1.5), box(1.2, 0.8, 0.06, 'carbon', 2, -0.7, 2.23));
    crane.position.copy(C0); g.add(crane);
  }
  const trolley = group(box(1.7, 0.4, 1.7, 'steel', 0, -0.3)); trolley.position.y = 0.8; slew.add(trolley);
  const cables = [rod(0.07, 'carbon'), rod(0.07, 'carbon')], block = group(box(0.9, 1.1, 0.5, 'hivis', 0, -0.2), box(0.92, 0.22, 0.52, 'carbon', 0, 0.2), new THREE.Mesh(new THREE.TorusGeometry(0.3, 0.09, 8, 16, 4.6), mat('steel')));
  block.children[2].position.y = -0.55; g.add(...cables, block);
  const slings = Array.from({ length: 4 }, () => rod(0.05, 'carbon')); g.add(...slings);
  /** Put the hook at a point. The jib, trolley and cables follow. */
  function setHook(p) {
    hookPos.copy(p); const x = p.x - C0.x, z = p.z - C0.z, r = clamp(Math.hypot(x, z), 4, 71);
    slew.rotation.y = -Math.atan2(z, x); trolley.position.x = r; block.position.copy(p); block.rotation.y = slew.rotation.y;
    const top = MAST + 1.2; cables.forEach((c, i) => { v1.set((i ? 0.3 : -0.3) * Math.cos(-slew.rotation.y), 0, (i ? 0.3 : -0.3) * Math.sin(-slew.rotation.y)); s1.copy(p).add(v1); const a = s1.clone(); a.y = top; const b = s1.clone(); b.y += 0.8; c.set(a, b); });
  }
  function setSlings(on, w = 0, d = 0, turn = 0, drop = 0) {
    slings.forEach((s, i) => { s.visible = on; if (!on) return; const x = (i % 2 ? 1 : -1) * w, z = (i < 2 ? 1 : -1) * d, c = Math.cos(turn), n = Math.sin(turn); s.set(V(hookPos.x, hookPos.y - 0.8, hookPos.z), V(hookPos.x + x * c + z * n, hookPos.y - drop, hookPos.z - x * n + z * c)); });
  }
  // Loads that hang from the hook
  const loads = {}; let drop = {};
  const load = (name, o, w, d, dy) => { loads[name] = o; drop[name] = [w, d, dy]; o.visible = false; g.add(o); return o; };

  // ================================================================== the parts that arrive
  // ---- piles, set by two rigs
  const pileCol = (i) => i % 20;
  const piles = seq(inst('piles'), like('piles'), (i) => (pileCol(i) < 10 ? pileCol(i) : 19 - pileCol(i)) * 0.056 + (Math.floor(i / 20)) * 0.0025, { w: 0.07, from: [0, 26, 0] });
  function rig() {
    const lat = []; for (let i = 0; i < 13; i++) for (const s of [-1, 1]) lat.push([[-0.45, 1.5 + i * 2, s * 0.45], [0.45, 3.5 + i * 2, s * 0.45]], [[s * 0.45, 1.5 + i * 2, -0.45], [s * 0.45, 3.5 + i * 2, 0.45]]);
    const tracks = [-1.6, 1.6].map((z) => { const t = slabShape([[-3, 0.5], [-2.6, 0], [2.6, 0], [3, 0.5], [2.6, 1.05], [-2.6, 1.05]], 0.9, 'carbon'); t.position.z = z - 0.45; return t; });
    return group(...tracks, box(4.2, 0.5, 2.6, 'steel', 0, 0.9), box(5, 1.9, 2.9, 'hot', -0.6, 1.4), box(1.7, 1.9, 1.2, 'white', 1.6, 1.45, -1.5), box(0.06, 1.1, 1, 'carbon', 2.48, 2, -1.5), struts([[-0.45, -0.45], [0.45, -0.45], [-0.45, 0.45], [0.45, 0.45]].map(([x, z]) => [[x + 3.6, 0.3, z], [x + 3.6, 28, z]]), 'steel', 0.16),
      (() => { const o = struts(lat, 'steel', 0.08); o.position.x = 3.6; return o; })(), struts([[[-2, 3.2, 0.9], [3.2, 19, 0.3]], [[-2, 3.2, -0.9], [3.2, 19, -0.3]]], 'galv', 0.18), box(1.3, 1.6, 1.3, 'hot', 4.7, 25.5), box(1.8, 0.5, 1.3, 'steel', 4, 28));
  }
  const rigs = [rig(), rig()]; rigs[1].rotation.y = Math.PI; g.add(...rigs);

  // ---- columns, each with its ring
  const colLift = lifts(5, 0, 0.5), collarLift = lifts(5, 0.5, 0.92), row5 = (i) => Math.floor(i / 5);
  const H0 = DIM.storey - DIM.floorDepth;
  seqAct(S.columns, seq(inst('columns0'), like('columns0'), (i) => colLift.land(row5(i)) + (i % 5) * 0.012, { w: 0.04, from: [0, 2.5, 0] }));
  for (const k of [0, 1]) seqAct(S.columns, seq(inst('collars', k), like('collars'), (i) => collarLift.land(row5(i)) + (i % 5) * 0.012 - k * 0.004, { w: 0.05, from: [0, 1.6, 0] }));
  load('column', group(box(0.5, H0, 0.5, 'concrete', 0, -H0 - 2)), 0.2, 0.2, 2);
  load('collar', group(box(0.74, 0.16, 0.74, 'memory', 0, -1.7), box(0.66, 0.34, 0.66, 'carbon', 0, -2)), 0.3, 0.3, 1.5);

  // ---- pans: three troughs side by side, each following the arch of a rib
  function panGeo(L, W) {
    const n = 12, prof = [[-1.5, 0.03]], pts = [], idx = [];
    for (const c of [-1, 0, 1]) prof.push([c - 0.2, 0], [c - 0.07, 1], [c + 0.07, 1], [c + 0.2, 0]); prof.push([1.5, 0.03]);
    const m = prof.length;
    for (let i = 0; i <= n; i++) { const u = i / n, d = 0.265 * (1 - (2 * u - 1) ** 2) - 0.38; for (const [z, k] of prof) pts.push((u - 0.5) * (L - 0.06), k === 1 ? d : k ? -0.02 : -0.06, (z * (W - 0.05)) / 3); }
    for (let i = 0; i < n; i++) for (let j = 0; j < m - 1; j++) { const a = i * m + j, b = a + m; idx.push(a, a + 1, b, a + 1, b + 1, b); }
    const o = new THREE.BufferGeometry(); o.setAttribute('position', new THREE.Float32BufferAttribute(pts, 3)); o.setIndex(idx); o.computeVertexNormals(); return o;
  }
  const bays = [[0, 9], [-9, 9], [9, 9], [-18, 9], [-25, 7], [18, 7]], panMat = own(0x353d44, { side: THREE.DoubleSide, roughness: 0.55 }), panLift = lifts(6, 0.16, 0.93);
  const rowsZ = Array.from({ length: 17 }, (_, i) => (i === 0 ? [-23.75, 2.5] : i === 16 ? [23.75, 2.5] : [-24 + i * 3, 3]));
  const rest = [...Array(17).keys()].sort((a, b) => Math.abs(a - 9) - Math.abs(b - 9)), order = new Map(rest.map((r, i) => [r, i]));
  const pans = group(); g.add(pans);
  for (const L of [7, 9]) for (const W of [2.5, 3]) {
    const list = bays.flatMap(([x, l], b) => (l === L ? rowsZ.map(([z, w], r) => ({ x, z, w, r, b })).filter((p) => p.w === W) : []));
    const src = many(panGeo(L, W), panMat, list.length, (i, d) => d.position.set(list[i].x + L / 2, DIM.level1, list[i].z));
    seqAct(S.pans, seq(src, pans, (i) => panLift.land(list[i].b) + (order.get(list[i].r) ? 0.012 + order.get(list[i].r) * 0.0035 : 0), { w: 0.03, from: [0, 2.2, 0] }), S.pour);
  }
  const oneP = new THREE.Mesh(panGeo(9, 3), panMat); oneP.position.y = -3.4; oneP.castShadow = true; load('pan', group(oneP), 3.6, 1.2, 3.4);
  // The stack on the truck shrinks as the pans leave
  const truck = parts.truck.g, stack = (() => { let o; truck.traverse((c) => { if (c.isInstancedMesh && c.count === 25) o = c; }); return o; })();
  const DECK = V(-12 - 1.2, 3.4, 38.4);

  // ---- the pours, with a boom pump. Wet concrete is dark, and pales as it hardens
  const fresh = own(0xb3afa4, { roughness: 0.5 }), setM = own(0xffffff, { roughness: 0.6 }), WET = new THREE.Color(0x9b9a92), DRY = new THREE.Color().copy(mat('slab').color);
  const pour = (y, t) => { const o = group(box(50, t, 1, setM, 0, 0), box(50, t * 1.6, 1.4, fresh)); o.position.y = y; g.add(o); o.set = (u, dry = 0) => { o.visible = u > 0 && dry < 1; if (!o.visible) return; setM.color.lerpColors(WET, DRY, dry); o.children[1].visible = u < 1; const z = lerp(-25, 25, u); o.children[0].scale.z = Math.max(z + 25, 0.01); o.children[0].position.z = (z - 25) / 2; o.children[1].position.z = z - 0.6; }; return o; };
  const pour0 = pour(-0.38, 0.38), pour1 = pour(DIM.level1 - 0.055, 0.06);
  // Props nobody has worked out yet, drawn faintly
  const maybe = many(new THREE.BoxGeometry(0.16, 5, 0.16), own('hivis', { opacity: 0.42 }), 42, (i, d) => d.position.set([-21.5, -13.5, -4.5, 4.5, 13.5, 21.5][i % 6], 2.5, 24.3 - Math.floor(i / 6) * 3)); maybe.castShadow = false; g.add(maybe);
  const pump = group(box(9.5, 0.4, 2.5, 'steel', 0, 0.9), box(2.2, 2.4, 2.5, 'white', 5.6, 0.8), box(0.08, 0.9, 2.2, 'carbon', 6.7, 2), box(2.4, 1.4, 1.8, 'hot', -4.4, 1.3), cyl(0.7, 2, 'hot', 1.2, 1.3), many(new THREE.CylinderGeometry(0.5, 0.5, 0.4, 18).rotateX(Math.PI / 2), 'carbon', 8, (i, d) => d.position.set([-3.6, -2.4, 3, 5.4][i % 4], 0.5, i < 4 ? -1.05 : 1.05)), struts([[[-3, 0.2, -3], [-3, 0.9, -1]], [[-3, 0.2, 3], [-3, 0.9, 1]], [[3.6, 0.2, -3], [3.6, 0.9, -1]], [[3.6, 0.2, 3], [3.6, 0.9, 1]]], 'steel', 0.25));
  pump.position.set(9, 0, 30); g.add(pump);
  const boom = Array.from({ length: 4 }, (_, i) => rod(0.5 - i * 0.09, i % 2 ? 'white' : 'hot')), joints = Array.from({ length: 4 }, () => cyl(0.34, 0.8, 'steel')), hose = rod(0.2, 'carbon'); g.add(...boom, ...joints, hose);
  function setBoom(on, u, y) {
    pump.visible = on; for (const o of [...boom, ...joints, hose]) o.visible = on; if (!on) return;
    const T = V(Math.sin(u * 26) * 21, y + 3.4, lerp(-24, 23, u)), S = V(pump.position.x + 1.2, 3.3, 30), d = S.distanceTo(T), P = [];
    for (let i = 0; i <= 4; i++) { const k = i / 4; P.push(S.clone().lerp(T, k).add(V(0, 4 * k * (1 - k) * (7 + (60 - d) * 0.22) + (i === 1 ? 3 : 0), 0))); }
    for (let i = 0; i < 4; i++) { boom[i].set(P[i], P[i + 1]); joints[i].position.copy(P[i + 1]); joints[i].rotation.set(Math.PI / 2, 0, Math.atan2(T.x - S.x, T.z - S.z)); }
    hose.set(T, V(T.x, y + 0.2, T.z));
  }

  // ---- warming the strips: under the floor twice, and under the roof once
  const AMBER = [0xb8894f, 0xe0963c, 0xd9883a, 0xb8894f], BRIGHT = [0xb8894f, 0xffe08a, 0xff5a1f, 0xb8894f], kc = new THREE.Color(), kd = new THREE.Color();
  const glow = many(new THREE.BoxGeometry(50, 0.05, 0.15), own(0xffffff, { basic: true }), 50, (i, d) => d.position.set(0, 0, -24.85 + i)), glowRoof = many(new THREE.BoxGeometry(24.4, 0.1, 0.34), own(0xffffff, { basic: true }), 34, (i, d) => d.position.set(i < 17 ? -12.5 : 12.5, -0.23, -24 + (i % 17) * 3));
  glow.castShadow = glowRoof.castShadow = false; const underFloor = like('floor1'); underFloor.add(glow); like('roof').add(glowRoof);
  const cart = group(box(2.2, 1.5, 1.3, 'white', 0, 0.4), box(2.22, 0.3, 1.32, 'hot', 0, 0.75), many(new THREE.CylinderGeometry(0.22, 0.22, 0.15, 14).rotateX(Math.PI / 2), 'carbon', 4, (i, d) => d.position.set(i % 2 ? 0.75 : -0.75, 0.22, i < 2 ? -0.6 : 0.6)), box(0.8, 0.5, 0.05, 'carbon', 0, 1.2, 0.67)); g.add(cart);
  const leads = [rod(0.09, 'hot'), rod(0.09, 'carbon')]; g.add(...leads);
  /** A wave of heat from the front (z = 25) to the back. Returns where its front edge is. */
  function wave(o, u, colors, z) {
    o.visible = u > 0 && u < 1; const at = lerp(56, -14, u); if (!o.visible) return at;
    for (let i = 0; i < o.count; i++) { const e = clamp((z(i) + 24.85 - at) / 14), a = e * 3, k = Math.min(2, Math.floor(a)); o.setColorAt(i, kc.setHex(colors[k]).lerp(kd.setHex(colors[k + 1]), a - k)); }
    o.instanceColor.needsUpdate = true; return at;
  }
  function warm(u, on, bright) {
    cart.visible = on; leads.forEach((l) => (l.visible = on)); glow.position.y = DIM.level1 - (bright ? 0.48 : 0.415);
    const at = wave(glow, on ? u : 0, bright ? BRIGHT : AMBER, (i) => i - 24.85); if (!on) return;
    const z = clamp(-24.85 + at + 3, -20, 24.5), y = DIM.level1 - 0.39 + lift('floor1'); cart.position.set(28.2, 0, clamp(z, -18, 23)); cart.rotation.y = Math.PI / 2;
    leads[0].set(V(28, 1.9, cart.position.z + 0.3), V(25, y, z)); leads[1].set(V(28, 1.9, cart.position.z - 0.3), V(25, y, z - 1));
  }

  // ---- mortar and fire board under every rib. They stay on to the end
  seqAct(S.board, seq(many(new THREE.BoxGeometry(9.92, 0.05, 0.36), own(0xeadfc6, { roughness: 1 }), 250, (i, d) => d.position.set(-20 + (i % 5) * 10, DIM.level1 - 0.44, -24.87 + Math.floor(i / 5))), underFloor, (i) => (49 - Math.floor(i / 5)) * 0.0165 + (i % 5) * 0.012, { w: 0.08, from: [0, -2.6, 0] }), S.on);

  // ---- small ducts and pipes through the ribs, where building.js threads its own
  const thru = [[0.72, 0.072, 'galv'], [8.28, 0.072, 'galv'], [9.72, 0.06, 'cold'], [17.28, 0.06, 'hot'], [-0.72, 0.06, 'cold'], [-8.28, 0.072, 'galv'], [-9.72, 0.06, 'cold'], [24.28, 0.06, 'cold'], [-17.28, 0.072, 'galv'], [-18.72, 0.06, 'hot']].map(([x, r, m]) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(r, r, 49.4, 14).rotateX(Math.PI / 2), mat(m)); o.position.set(x, DIM.level1 - 0.2, 0); g.add(o); return o; });

  // ---- upper columns, and walls on props
  seqAct(S.walls, seq(inst('columns1'), like('columns1'), (i) => i * 0.025, { w: 0.08, from: [0, 3, 0] }));
  const wallOrder = ['wallBack', 'wallLeft', 'wallRight', 'wallFront'], wallLift = lifts(4, 0.16, 0.95);
  wallOrder.forEach((n, w) => { const holder = like(n); const rank = (i, p) => wallLift.land(w) + (Math.abs(p.x) / 24) * 0.075;
    parts[n].g.children.filter((c) => c.isInstancedMesh).forEach((c) => seqAct(S.walls, seq(c, holder, rank, { w: 0.045, from: [0, 9, 0] })));
    const at17 = (z, y) => (i, d) => { d.position.set(-24 + i * 3, y, z); }, tilt = Math.atan2(4.4, 7); // one raking prop and its footing for each panel
    seqAct(S.walls, seq(many(new THREE.BoxGeometry(0.17, Math.hypot(4.4, 7), 0.17), 'hivis', 17, (i, d) => { at17(2.45, 3.6)(i, d); d.rotation.x = -tilt; }), holder, rank, { w: 0.045, from: [0, 9, 0] }), S.roofLoad);
    seqAct(S.walls, seq(many(new THREE.BoxGeometry(0.9, 0.35, 1.1), 'concrete', 17, at17(4.75, 0.17)), holder, rank, { w: 0.045, from: [0, 9, 0] }), S.roofLoad); });
  // The curved panels that close the arch ends are part of the walls, and go on last
  const gables = ['wallFront', 'wallBack'].flatMap((n) => parts[n].g.children.filter((c) => c.geometry?.type === 'ExtrudeGeometry' && c.position.y === DIM.roofBase));
  load('panel', group(box(2.94, 10.9, 0.26, own(0xfbfaf6), 0, -13)), 1.3, 0.05, 2.1);

  // ---- roof arches
  const arc = (u) => DIM.rise * (1 - (2 * u - 1) ** 2), out = []; for (let i = 0; i <= 32; i++) out.push([(i / 32) * DIM.span, arc(i / 32)]); for (let i = 32; i >= 0; i--) out.push([(i / 32) * DIM.span, arc(i / 32) - 0.22]);
  const D3 = 49.6 / 17, stripGeo = slabShape(out, D3 - 0.03, 'white').geometry, roofLift = lifts(6, 0, 0.92), roofH = like('roof'), roofRank = (v, k) => roofLift.land(v * 3 + Math.min(2, Math.floor(k * 3))) + ((k * 3) % 1) * 0.07;
  { const src = many(stripGeo, 'white', 34, (i, d) => d.position.set(i < 17 ? -24.75 : 0.25, 0, -24.8 + (i % 17) * D3)); seqAct(S.arches, seq(src, roofH, (i) => roofRank(i < 17 ? 0 : 1, (i % 17) / 17), { w: 0.05, from: [0, 4, 0] })); }
  parts.roof.g.children.filter((c) => c.isInstancedMesh).forEach((c) => seqAct(S.arches, seq(c, roofH, (i, p) => roofRank(p.x < 0 ? 0 : 1, clamp((p.z + 24.8) / 49.6, 0, 0.999)), { w: 0.05, from: [0, 4, 0] })));
  { const s = new THREE.Mesh(stripGeo, mat('white')); s.position.set(-DIM.span / 2, -5.2, -D3 / 2); s.castShadow = true; const tie = new THREE.Mesh(new THREE.CylinderGeometry(0.06, 0.06, DIM.span, 8).rotateZ(Math.PI / 2), mat('carbon')); tie.position.y = -5.3; load('arch', group(s, tie, many(new THREE.BoxGeometry(0.06, 1.2, 0.06), 'steel', 3, (i, d) => { d.position.set((i - 1) * 7, -4.6, 0); d.scale.y = i === 1 ? 1.1 : 0.7; })), 9, 0.8, 4.2); }

  // ---- stand-ins for the plant on the roof, two to an arch. They stay on to the end
  const unitLift = lifts(4, 0, 0.44), roofUnit = (i, d) => d.position.set((i % 2 ? 12.5 : -12.5) + (i % 4 < 2 ? -3 : 3), DIM.rise + 0.12, -23.2 + Math.floor(i / 2) * 2.92);
  for (const [geo, m] of [[new THREE.BoxGeometry(4.6, 1.5, 1.9).translate(0, 1.05, 0), own(0xc3cdd0, { roughness: 0.6 })], [new THREE.BoxGeometry(4.2, 0.6, 1.5).translate(0, 0.1, 0), 'steel'], [new THREE.CylinderGeometry(0.72, 0.72, 0.1, 24).translate(-1.1, 1.84, 0), 'carbon'], [new THREE.CylinderGeometry(0.72, 0.72, 0.1, 24).translate(1.1, 1.84, 0), 'carbon']])
    seqAct(S.roofLoad, seq(many(geo, m, 34, roofUnit), roofH, (i) => unitLift.land((i % 2) * 2 + (i < 17 ? 0 : 1)) + (i % 17) * 0.004, { w: 0.05, from: [0, 4, 0] }), S.on);
  load('unit', group(box(4.6, 1.5, 1.9, own(0xc3cdd0, { roughness: 0.6 }), 0, -3.4)), 2, 0.8, 1.9);

  // ---- racks: both sides of one row of columns at a time, starting in the middle
  const rowOf = (z) => Math.floor((Math.abs(z) + 4.5) / 9); // 0 for the rows of racks beside the middle columns, then 1, then 2
  for (const k of [0, 1]) seqAct(S.racks, seq(inst(`racks${k}`), like(`racks${k}`), (i, p) => (k ? 0.06 : 0.1) + rowOf(p.z) * 0.3 + ((p.x + 8) / 17) * 0.2, { w: 0.06, from: [0, 2.6, 0] }));

  // ---- a crew of six, walking to where the work is
  const crew = Array.from({ length: 6 }, (_, i) => { const p = person(-30 + i * 2, 0, 30, 0, i % 3 ? 'hivis' : 'hot'); p.scale.setScalar(1.12); g.add(p); return p; });
  const L1 = DIM.level1;
  const posts = [
    [[30, 0, 26], [32, 0, 25], [-30, 0, 22], [28, 0, 4], [-28, 0, 28], [6, 0, 30]], [[12, 0, 14], [14.5, 0, 11], [6, 0, 21], [-4, 0, 16], [-12, 0, 12], [21, 0, 21]],
    [[-6, 0, 34.8], [-19, 0, 34.8], [13, 0, 21], [4, 0, 12], [-13, 0, 14], [20, 0, 4]], [[14, 0, 27], [27, 0, 12], [3, 0, 28.4], [27, 0, -4], [-27, 0, 8], [-9, 0, 27]],
    [[27.4, 0, 20], [29.4, 0, 24.4], [22, 0, 21], [15, 0, 19], [30.5, 0, 17], [10, 0, 22]], [[23, 0, 21], [20, 0, 23.2], [16, 0, 19.5], [13, 0, 21], [28, 0, 22], [9, 0, 20]],
    [[32, 0, 33], [33.5, 0, 20], [-33, 0, 27], [12, 0, 32.4], [-6, 0, 32.4], [33, 0, -8]], [[32, 0, 33], [33.5, 0, 20], [-34, 0, 14], [12, 0, 32.4], [-6, 0, 32.4], [-33, 0, 8]],
    [[32, 0, 33], [33.5, 0, 20], [-34, 0, 14], [12, 0, 32.4], [-6, 0, 32.4], [20, 0, 32]], [[2.6, 0, 21], [10.5, 0, 22.4], [12, 0, 18], [19, 0, 20], [-3, 0, 22], [-1, 0, 18]],
    [[-6, 0, 21], [8, 0, 20], [2, 0, 29], [-14, 0, 22], [18, 0, 21], [11, 0, 29]], [[30.4, 0, 21], [30.6, 0, 24.6], [14, 0, 29], [16, 0, 29.4], [2, 0, 29], [-6, 0, 30]],
    [[31, 0, 1], [40, 0, 14], [43, 0, -13], [33, 0, -13], [52.4, 0, 7], [40.5, 0, 3]], [[-7, 0, 29], [-3.5, 0, 30], [0, 0, 29], [3.5, 0, 30], [7, 0, 29], [10.5, 0, 30]], // the last line is where they stand to see it switched on
  ];
  // ---- light through the pipes at the end
  const beads = group(); g.add(beads); const runs = [];
  for (const k of [0, 1]) for (const c of ['hot', 'cold']) B.flows[c + k].forEach((p) => { const f = flow(p, { color: c, size: 0.19, gap: 1.6, speed: 4 }), w = group(f); w.userData.up = k; w.position.y = parts[`pipes${k}`].home.y; beads.add(w); runs.push(f); });
  for (const [n, c] of [['hotOut', 'hot'], ['coldBack', 'cold'], ['toStore', 'cold'], ['toWell', 'hot'], ['fromWell', 'cold']]) { const f = flow(B.flows.yard[n], { color: c, size: 0.33, gap: 2, speed: 5 }); beads.add(group(f)); runs.push(f); }

  // ================================================================== one pose for any moment
  /** Arrivals: [step, set of copies, last step they stay on for]. After that the real part of the building takes over. */
  const acts = seqAct.q;
  function seqAct(s, o, until = s) { (seqAct.q ??= []).push([s, o, until]); }
  const upper = new Set(['floor1', 'racks1', 'power1', 'pipes1', 'ducts1', 'lights1', 'columns1', 'control']);
  function lift(n) { return smooth(B.open) * (n === 'roof' ? 17 : upper.has(n) ? 8 : 0); }
  /** Which step puts each part in place, and which part of it. `from` is how far above its place it starts. */
  const T = {
    piles: [S.ground, 0.62, 0.62], wells: [S.ground, 0.35, 0.62, 27], slab: [S.ground, 1, 1], columns0: [S.columns, 1, 1], collars: [S.columns, 1, 1], floor1: [S.pour, 1, 1], columns1: [S.walls, 1, 1], wallBack: [S.walls, 1, 1], wallLeft: [S.walls, 1, 1], wallRight: [S.walls, 1, 1], wallFront: [S.walls, 1, 1], roof: [S.arches, 1, 1],
    ducts0: [S.services, 0.3, 0.6, 0, -52], ducts1: [S.services, 0.36, 0.64, 0, -52], pipes0: [S.services, 0.55, 0.85, 0, 60], pipes1: [S.services, 0.6, 0.9, 0, 60], power0: [S.services, 0.5, 0.8, 0, -40], power1: [S.services, 0.55, 0.85, 0, -40], racks0: [S.racks, 1, 1], racks1: [S.racks, 1, 1], control: [S.racks, 0.8, 0.95, 3], lights0: [S.on, 0.6, 0.6], lights1: [S.on, 0.6, 0.6],
    substation: [S.on, 0, 0.09, 14], chiller: [S.on, 0.06, 0.18, 16], pcm: [S.on, 0.18, 0.29, 16], plinths: [S.on, 0.29, 0.39, 16], yardpipes: [S.on, 0.39, 0.47, 5],
  };
  // How far the building's own sequence has got at the start of each step, for the parts not listed above
  const K = [0.002, 0.18, 0.3, 0.3, 0.42, 0.42, 0.42, 0.6, 0.66, 0.66, 0.8, 0.84, 0.84, 1];
  const yardAt = [['chiller', V(36, 6, -6)], ['pcm', V(36, 5.5, 9)], ['plinths', V(48, 5.5, 7)]];
  const LAY = V(-35, 14, 2), H = V(), hats = { t: 0 };
  /** Where the hook is for lift u of a cycle: loaded trip, then back empty. */
  function trip(A, Bp, u) {
    const loaded = u < 0.6, k = loaded ? u / 0.6 : (u - 0.6) / 0.4, a = loaded ? A : Bp, b = loaded ? Bp : A, top = Math.max(26, A.y + 4, Bp.y + 4);
    const up = smooth(win(k, 0, 0.3)), over = smooth(win(k, 0.18, 0.82)), dn = smooth(win(k, 0.7, 1));
    const pa = Math.atan2(a.z - C0.z, a.x - C0.x), pb = Math.atan2(b.z - C0.z, b.x - C0.x), ra = Math.hypot(a.x - C0.x, a.z - C0.z), rb = Math.hypot(b.x - C0.x, b.z - C0.z), an = lerp(pa, pb, over), r = lerp(ra, rb, over);
    H.set(C0.x + Math.cos(an) * r, over < 0.5 ? lerp(a.y, top, up) : lerp(top, b.y, dn), C0.z + Math.sin(an) * r); return loaded;
  }
  const jobs = {
    [S.columns]: (u) => (u < 0.5 ? [colLift, 'column', LAY, (j) => V(DIM.grid[j], H0 + 2.2, 0)] : [collarLift, 'collar', V(-31, 5, 18), (j) => V(DIM.grid[j], H0 + 1.7, 0)]),
    [S.pans]: () => [panLift, 'pan', DECK.clone().add(V(0, 3.2, 0)), (j) => V(bays[j][0] + bays[j][1] / 2, L1 + 3.5, 3)],
    [S.walls]: () => [wallLift, 'panel', V(-36, 15, 8), (j) => [V(0, 13.2, -25), V(-25, 13.2, 0), V(25, 13.2, 0), V(0, 13.2, 25)][j]],
    [S.arches]: () => [roofLift, 'arch', V(-38, 8, 4), (j) => V(j < 3 ? -12.5 : 12.5, DIM.roofBase + 5.3, -24.8 + 49.6 * ((j % 3) / 3) + D3 / 2)],
    [S.roofLoad]: () => [unitLift, 'unit', V(-38, 6, 6), (j) => V(j < 2 ? -9.5 : 9.5, DIM.roofBase + DIM.rise + 3.8, j % 2 ? 12 : -12)],
  };
  const turns = { panel: (j) => [0, Math.PI / 2, Math.PI / 2, 0][j] };
  let first = true;
  function pose(P, dt, t, calm) {
    const n = Math.min(S.on, Math.floor(P)), u = P >= S.on + 1 ? 1 : P - n, at = (s) => (n > s ? 1 : n < s ? 0 : u), lit = n === S.on && u >= LIT;
    B.setBuild(n === S.services ? lerp(0.66, 0.719, u) : n === S.racks ? lerp(0.72, K[n + 1], u) : lerp(K[n], K[n + 1], u));
    for (const [name, [s, a, b, h = 0, dx = 0]] of Object.entries(T)) {
      const p = parts[name].g, e = a === b ? (at(s) >= a ? 1 : 0) : win(at(s), a, b), k = 1 - (1 - e) ** 3;
      p.visible = e > 0; p.scale.set(1, 1, 1); p.position.copy(parts[name].home); p.position.y += lift(name) + (1 - k) * h; p.position.x += (1 - k) * dx;
      if ((name === 'wallFront' || name === 'wallRight') && e > 0) { const c = 1 - smooth(B.open * 1.8); p.scale.y = Math.max(c, 0.001); p.visible = c > 0.01 && !(name === 'wallFront' && n === S.services); }
    }
    for (const name of ['basalt', 'fab']) parts[name].g.visible = false; // ideas only
    { const e = win(at(S.roofLoad), GABLE, 0.98); for (const o of gables) { o.visible = e > 0; o.position.y = DIM.roofBase + 6 * (1 - e) ** 3; } }
    parts.trees.g.visible = lit; parts.people.g.visible = lit && u > 0.6;
    // Arrivals
    piles.set(at(S.ground) >= 0.62 ? 0 : at(S.ground));
    for (const [s, o, until] of acts) o.set(at(s) >= 1 ? (n > s && n <= until ? 1 : 0) : at(s));
    for (const o of g.children) if (o.userData.follow) { const f = o.userData.follow; o.position.copy(f.home); o.position.y += lift(f.name); }
    // Piling rigs
    rigs.forEach((r, i) => { r.visible = n === S.ground && u < 0.64; r.position.set((i ? -1 : 1) * lerp(-29, 1, win(u, 0, 0.56)) , 0, i ? 8 : -8); });
    // Pours
    const p0 = win(u, 0.66, 0.98), p1 = win(u, 0, 0.62);
    if (n === S.pour) { pour0.visible = false; pour1.set(p1, win(u, 0.7, 1) * 0.99); } else { pour1.visible = false; pour0.set(n === S.ground ? p0 : 0, u >= 1 ? 1 : 0); }
    if (n === S.pour) setBoom(u < 0.66, p1, L1); else setBoom(n === S.ground && u > 0.64, p0, 0);
    maybe.visible = n === S.pour;
    warm(calm ? 0.28 : u, n === S.gentle || n === S.full, n === S.full); // with no motion, show the strips hot at the front
    wave(glowRoof, n === S.roofLoad ? (calm && u < GABLE ? 0.28 : win(u, 0.46, 0.86)) : 0, BRIGHT, (i) => -24 + (i % 17) * 3);
    thru.forEach((o, i) => { const e = n === S.services ? win(u, i * 0.03, 0.2 + i * 0.03) : 0, k = 1 - (1 - e) ** 2; o.visible = e > 0; o.position.z = (1 - k) * 53; });
    // Truck
    const drive = n === S.pans ? smooth(win(u, 0, 0.14)) : n > S.pans ? 1 : 0, away = n === S.pour ? smooth(win(u, 0, 0.3)) : n > S.pour ? 1 : 0;
    parts.truck.g.visible = n === S.pans || (n === S.pour && away < 1) || lit; truck.position.x = lit ? 0 : lerp(lerp(-30, 18, drive), 74, away);
    stack.count = n < S.pans || lit ? 25 : n > S.pans ? 0 : clamp(25 - Math.floor((u - panLift.a) / panLift.c + 0.9) * 4, 0, 25);
    // Crane. It is taken down before the lights come on
    const J = jobs[n]?.(u); for (const o of Object.values(loads)) o.visible = false; setSlings(false);
    crane.visible = block.visible = !lit; cables.forEach((c) => (c.visible = !lit));
    if (J && u >= J[0].a && u < J[0].b) {
      const [Lf, what, A, to] = J, x = (u - Lf.a) / Lf.c, j = Math.min(Lf.n - 1, Math.floor(x)), loaded = trip(A, to(j), x - j); setHook(H);
      const o = loads[what]; o.visible = loaded && x - j > 0.03; o.position.copy(H); o.rotation.y = turns[what]?.(j) ?? 0;
      if (o.visible) setSlings(true, drop[what][0], drop[what][1], o.rotation.y, drop[what][2]);
    } else if (n === S.on && !lit) {
      const seg = yardAt.map(([name, p]) => ({ p, b: T[name][2], a: T[name][1], h: T[name][3] })), c = seg.find((s) => u < s.b) ?? seg.at(-1), i = seg.indexOf(c), pr = seg[i - 1] ?? { p: V(20, 24, 10) }, e = win(u, c.a, c.b), k = 1 - (1 - e) ** 3;
      H.lerpVectors(pr.p, c.p, smooth(e * 2.2)); H.y = c.p.y + (1 - k) * c.h + 1.5; setHook(H); if (e > 0.02 && e < 0.93) setSlings(true, 1.6, 1.2, 0, 1.6);
    } else { H.set(Math.sin(t * 0.18) * 14, 22, 6); if (first || calm) setHook(H); else setHook(H.lerpVectors(hookPos, H, 1 - Math.exp(-2 * dt))); }
    // Crew
    crew.forEach((p, i) => {
      const [x, y, z] = posts[lit ? S.on + 1 : n][i], jump = calm ? 1 : 1 - Math.exp(-1.6 * dt), dx = x - p.position.x, dz = z - p.position.z, far = Math.hypot(dx, dz);
      if (first || calm || far > 60) p.position.set(x, y, z); else { p.position.x += dx * jump; p.position.z += dz * jump; }
      const walk = far > 0.6 && !calm; p.position.y = walk ? Math.abs(Math.sin(t * 9 + i)) * 0.08 : 0;
      p.rotation.y = walk ? Math.atan2(dx, dz) : lit ? 0.25 : Math.atan2(-x * 0.8, -z) + Math.sin(i * 7) * 0.4;
      const hat = p.children.at(-1), b = lit && !calm ? win(u, 0.84 + i * 0.008, 0.985 + i * 0.0025) : 0; hat.position.y = 1.61 + 4 * b * (1 - b) * (4 + (i % 3)); hat.rotation.x = b * 12.566;
    });
    // Switch on
    const on = lit ? win(u, 0.6, 0.72) : 0;
    B.rackMats.face.emissiveIntensity = lit ? 2.6 * (on < 1 && !calm ? on * (Math.sin(t * 40) > -on * 1.4 ? 1 : 0.2) : on) : 0;
    beads.visible = lit && u > 0.66; if (beads.visible) { beads.children.forEach((w) => { if (w.userData.up !== undefined) w.position.y = parts[`pipes${w.userData.up}`].g.position.y; }); runs.forEach((f) => { f.amount = win(u, 0.66, 0.82); f.tick(calm ? 0 : dt); }); }
    first = false;
  }
  const beats = [];
  [[S.columns, colLift, 'clunk'], [S.columns, collarLift, 'clunk'], [S.pans, panLift, 'thud'], [S.walls, wallLift, 'thud'], [S.arches, roofLift, 'thud'], [S.roofLoad, unitLift, 'thud']].forEach(([s, l, k]) => { for (let j = 0; j < l.n; j++) beats.push([s + l.land(j), k]); });
  for (let i = 0; i < 9; i++) beats.push([i * 0.062 + 0.05, 'thud']);
  beats.push([S.ground + 0.67, 'whoosh'], [S.pour + 0.05, 'whoosh'], [S.gentle + 0.1, 'whoosh'], [S.board + 0.2, 'clunk'], [S.board + 0.6, 'clunk'], [S.roofLoad + 0.5, 'whoosh'], [S.roofLoad + 0.97, 'clunk'], [S.services + 0.1, 'whoosh'], [S.services + 0.5, 'clunk'], [S.racks + 0.15, 'clunk'], [S.racks + 0.45, 'clunk'], [S.racks + 0.75, 'clunk'], [S.full + 0.1, 'whoosh'], [S.full + 0.9, 'chime'],
    [S.on + 0.18, 'thud'], [S.on + 0.29, 'thud'], [S.on + 0.39, 'thud'], [S.on + 0.6, 'clunk'], [S.on + 0.72, 'chime']);
  return {
    group: g, crane, pose,
    sounds(a, b, s) { for (const [t, k] of beats) if (a < t && b >= t) s.play(k); },
    restore() {
      truck.position.x = 0; stack.count = 25; first = true; B.rackMats.face.emissiveIntensity = world.isNight() ? 2.6 : 1.1;
      for (const o of gables) { o.visible = true; o.position.y = DIM.roofBase; }
      for (const [n, p] of Object.entries(parts)) { p.g.visible = true; p.g.position.copy(p.home); } B.setBuild(null);
    },
  };
}
