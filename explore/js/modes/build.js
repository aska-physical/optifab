// Build it: the whole job from bare ground to switch-on, played or scrubbed. Every moving thing is a pure
// function of the step and how far through it we are, so the slider can run it backwards too.
import { job } from '../models/test.js';
import { sky, framer } from './test.js';

const css = `
.bd-now{background:var(--paper);border-radius:9px;padding:13px 15px;display:grid;gap:7px;line-height:1.42}
.bd-now h3{font-size:23px}.bd-now .was{color:var(--ink-2);font-size:15px}
.bd-now .fig{display:flex;gap:10px;align-items:baseline;border-top:1px solid var(--line);padding-top:8px;font-size:15px;line-height:1.3}
.bd-now .fig b{flex:none;font:700 30px/1 var(--cond);white-space:nowrap}
.bd-list{list-style:none;margin:6px 0 0;padding:0;display:grid}
.bd-list button{display:flex;gap:11px;align-items:center;width:100%;min-height:44px;padding:5px 8px;border:0;border-radius:8px;background:none;text-align:left;font-weight:600;line-height:1.2}
.bd-list button:hover{background:var(--paper-2)}
.bd-list i{flex:none;display:grid;place-items:center;width:28px;height:28px;border-radius:50%;border:2px solid var(--line);font:600 15px/1 var(--cond)}
.bd-list .past i{background:var(--ink);border-color:var(--ink);color:var(--paper)}
.bd-list [aria-current] i{background:var(--act);border-color:var(--act);color:var(--act-ink)}
.bd-list [aria-current]{background:var(--paper-2)}`;

let live = null;

export default {
  id: 'build', name: 'Build it', hook: 'Put the whole building up, from bare ground to switch-on',
  enter(here, ctx) {
    const { world, building, ui, facts, sound, toast } = ctx, { h, fmt } = ui;
    live ??= make(ctx); const L = live; world.scene.add(L.group); L.group.visible = true;
    const dark = sky(ctx, here), fly = framer(ctx, here), J = job(facts), steps = script(J, facts, fmt), N = steps.length;
    let P = 0, playing = false, step = -1, mine = false, old = 0;

    const el = ctx.sheet({ title: 'Build it yourself', lede: 'Put the building up from bare ground. Press the button, or pull the slider back and forth.' });
    const box = h('div.try'), go = ui.button('Start building', () => press(), { kind: 'main' });
    const bar = ui.slider({ label: 'The job', min: 0, max: N, step: 0.01, value: 0, format: (v) => (v >= N ? 'Finished' : `Step ${Math.min(N, Math.floor(v) + 1)} of ${N}`), onInput: (v) => { hold(); P = v; }, ends: ['Bare ground', 'Switched on'] });
    const title = h('h3'), say = h('p'), was = h('p.was'), big = h('b'), what = h('span'), now = h('div.bd-now', { 'aria-live': 'polite' }, title, say, was, h('p.fig', big, what));
    const list = h('ol.bd-list', steps.map((s, i) => h('li', h('button', { type: 'button', onClick: () => { mine = false; P = i + (ctx.calm ? 0.999 : 0.001); if (!ctx.calm) start(); } }, h('i', String(i + 1)), h('span', s.title)))));
    box.append(h('style', css), go, bar, now); el.append(box, list, ui.note('The order is an illustration, not a building programme. One lift is drawn for many, and the machines are sized to suit the picture. The memory-steel strips, the nested pans and the collars are designs worked out on paper. Nothing here has been built or tested.'));

    function start() { playing = true; go.label('Pause'); }
    function hold() { playing = false; go.label(P >= N ? 'Build it again' : 'Keep building'); }
    function press() {
      if (ctx.calm) { P = P >= N - 0.002 ? 0.999 : Math.min(N, Math.floor(P) + 1.999); return; } // reduced motion: one finished step at a time
      if (playing) return hold(); if (P >= N) { P = 0; } mine = false; start(); show(true);
    }
    function show(force) {
      const i = Math.min(N - 1, Math.floor(P)); if (i === step && !force) return; step = i;
      const s = steps[i]; title.textContent = s.title; say.replaceChildren(...ui.rich(s.say)); was.replaceChildren(...(s.was ? ui.rich(`**The usual way:** ${s.was}`) : [])); was.hidden = !s.was; big.textContent = s.big; what.textContent = s.what;
      [...list.children].forEach((li, k) => { const b = li.firstChild; b.classList.toggle('past', k < i); k === i ? b.setAttribute('aria-current', 'step') : b.removeAttribute('aria-current'); });
      building.isolate({ soil: s.soil ?? 1 }); ctx.open(s.open ?? 0); dark.set(i === N - 1 ? 1 : 0);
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
  const col = F.floors.aci318_punching_collar_313psf.funi_floor_with_collar, cas = F.floors.funicular_cassette_9mx3m_313psf;
  const f1 = F.frame.domain_1_funicular_radiative_roof, f3 = F.frame.domain_3_broadband_vibration_cascade, f4 = F.frame.domain_4_top_down_seismic_cellular_frame, f5 = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling;
  return [
    { title: 'Piles that do two jobs', secs: 8, soil: 0.32, view: { pos: [92, 30, 122], target: [0, 3, 0] },
      say: 'The piles hold the building up. Each one also has water pipes cast inside it, so it can pass heat into the ground.', was: 'the piles only carry weight.', big: '200', what: `piles, each 25 m long. Together they pass ${fmt(f5.Q_energy_piles_MW * 1000)} kW of heat into the ground.` },
    { title: 'The ground slab', secs: 5, view: { pos: [58, 34, 82], target: [0, 1, 2] },
      say: 'Plain concrete on the ground, poured from a pump.', big: '50 × 50 m', what: 'square, the same as the building above.' },
    { title: 'Columns with a tight collar', secs: 8, view: { pos: [48, 25, 72], target: [-5, 6.5, 0] },
      say: 'A collar of carbon fibre and memory steel goes round the head of each column. Warm the steel once and it tries to shrink, so it grips. That stops the column punching through the floor.', was: 'a thicker slab, or a wide concrete head cast on every column.', big: `${fmt(col.phi_Vn_active_collar_kN)} kN`, what: `held at each column head, with the load spread evenly. Without the collar it is ${fmt(col.phi_Vc_uncollared_kN)} kN.` },
    { title: 'Floor pans that stack', secs: 13, view: { pos: [38, 36, 104], target: [-9, 8, 4] },
      say: 'The pans nest like paper cups. They are designed to stack 25 high on one flatbed. A crane lowers each one in between the columns.', was: 'plywood moulds, props and shuttering, built up and taken down on every bay.', big: `${J.pans} pans`, what: `of 27 m² cover one floor. That is ${J.trucks} truckloads. The cut edge pieces make 102 in this model.` },
    { title: 'Pour, and leave the mould in', secs: 7, view: { pos: [46, 30, 74], target: [2, 5, 4] },
      say: 'Concrete goes straight into the pans. The pan is the mould, and it stays there for good. There is no formwork to strip.', was: 'a flat slab four times as thick, then all its formwork to strip out.', big: `${fmt(J.concrete_m3)} m³`, what: `of concrete in one floor. A flat slab for the same load takes ${fmt(J.otherConcrete_m3)} m³.` },
    { title: 'Tighten the floor with a current', secs: 8, view: { pos: [40, 2.0, 39], target: [15, 5.6, 9], fov: 26 },
      say: 'Bronze strips of memory steel run under each rib. Pass a current through them until they are hot, and they pull the floor tight by themselves. No hydraulic jacks.', was: 'steel cables pulled by a jack crew, one by one, and then grouted.', big: `${fmt(J.panWarmth_kWh, 1)} kWh`, what: `to tighten one pan. A 2 kW room heater uses that in about ${fmt(J.panWarmth_kWh / 2, 1)} hours.` },
    { title: 'Ducts go through the ribs', secs: 6, view: { pos: [11.8, 3.9, 31.5], target: [8.9, 5.0, 24.6], fov: 32 },
      say: 'Each rib has an eight-sided hole with carbon bracing round it. Air ducts and water pipes slide through the floor. They do not have to hang below it.', was: 'a flat slab with a second ceiling of ducts hung underneath.', big: `${cas.story_height_saved_vs_pt_plenum_mm} mm`, what: 'of height saved on each floor.' },
    { title: 'Light walls, up in panels', secs: 9, view: { pos: [74, 44, 92], target: [0, 5, 0] },
      say: 'Two thin skins with insulation between them, tied together by carbon pins. Carbon hardly carries heat, so the cold does not leak through the pins.', was: 'solid concrete panels tilted up, with steel pins that let heat through.', big: `${fmt(J.panel_t, 1)} t`, what: `for a full-height panel 3 m wide. The usual concrete one is ${fmt(J.otherPanel_t, 1)} t.` },
    { title: 'Roof arches, each in one piece', secs: 11, view: { pos: [72, 48, 92], target: [0, 8, 0] },
      say: 'Every arch comes down whole, with its carbon tie already fitted. Tie-downs hold it to the columns, so there is no gravel on top to stop the wind lifting it.', was: 'deep steel trusses, then a deck, then tonnes of ballast.', big: `${fmt(J.arch_t, 1)} t`, what: `for one arch, 24 m across and 3 m wide. It is ${fmt(f1.mass_reduction_vs_460kg_ballasted_roof_pct)}% lighter than the usual ballasted roof.` },
    { title: 'Pipes, power and racks', secs: 9, open: 0.52, view: { pos: [70, 48, 98], target: [0, 8, 0] },
      say: 'The lid is lifted here so you can see in. Warm water carries most of the heat away from the servers, so the pipes matter more than the fans.', was: 'cold air blown at everything by big fans.', big: '15 kPa', what: 'is what the floor is designed to carry (313 psf). That is about a family car on every square metre.' },
    { title: 'The plant yard', secs: 9, view: { pos: [92, 34, 64], target: [24, 2, 0] },
      say: 'A chiller that runs on the servers’ own waste heat. Tanks of salt that hold cold. Pumps and generators on memory-steel springs, so their shaking stays outside.', was: 'compressor chillers, and cooling towers that evaporate drinking water.', big: '0 litres', what: `of water evaporated. Shaking at the racks is ${fmt(f3.oem_utilization_pct)}% of the limit, by calculation.` },
    { title: 'Switch on', secs: 9, open: 0.52, view: { pos: [78, 40, 104], target: [0, 6.5, 0] },
      say: 'The racks light up. Warm water starts to move, and the building begins to cool itself.', big: `${f4.total_building_height_m} m`, what: `to the top, and ${fmt(f4.structural_dead_mass_tonnes)} tonnes of structure. The ordinary one is ${fmt(f4.total_building_height_m + f4.height_saved_vs_conv_m, 1)}\u00a0m and ${fmt(f4.conv_structural_dead_mass_tonnes)} tonnes.` },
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
  // ---- 1 piles, set by two rigs
  const pileCol = (i) => i % 20;
  const piles = seq(inst('piles'), like('piles'), (i) => (pileCol(i) < 10 ? pileCol(i) : 19 - pileCol(i)) * 0.093 + (Math.floor(i / 20)) * 0.004, { w: 0.11, from: [0, 26, 0] });
  function rig() {
    const lat = []; for (let i = 0; i < 13; i++) for (const s of [-1, 1]) lat.push([[-0.45, 1.5 + i * 2, s * 0.45], [0.45, 3.5 + i * 2, s * 0.45]], [[s * 0.45, 1.5 + i * 2, -0.45], [s * 0.45, 3.5 + i * 2, 0.45]]);
    const tracks = [-1.6, 1.6].map((z) => { const t = slabShape([[-3, 0.5], [-2.6, 0], [2.6, 0], [3, 0.5], [2.6, 1.05], [-2.6, 1.05]], 0.9, 'carbon'); t.position.z = z - 0.45; return t; });
    return group(...tracks, box(4.2, 0.5, 2.6, 'steel', 0, 0.9), box(5, 1.9, 2.9, 'hot', -0.6, 1.4), box(1.7, 1.9, 1.2, 'white', 1.6, 1.45, -1.5), box(0.06, 1.1, 1, 'carbon', 2.48, 2, -1.5), struts([[-0.45, -0.45], [0.45, -0.45], [-0.45, 0.45], [0.45, 0.45]].map(([x, z]) => [[x + 3.6, 0.3, z], [x + 3.6, 28, z]]), 'steel', 0.16),
      (() => { const o = struts(lat, 'steel', 0.08); o.position.x = 3.6; return o; })(), struts([[[-2, 3.2, 0.9], [3.2, 19, 0.3]], [[-2, 3.2, -0.9], [3.2, 19, -0.3]]], 'galv', 0.18), box(1.3, 1.6, 1.3, 'hot', 4.7, 25.5), box(1.8, 0.5, 1.3, 'steel', 4, 28));
  }
  const rigs = [rig(), rig()]; rigs[1].rotation.y = Math.PI; g.add(...rigs);

  // ---- 3 columns and collars
  const colLift = lifts(5, 0, 0.5), collarLift = lifts(5, 0.5, 0.92), row5 = (i) => Math.floor(i / 5);
  const H0 = DIM.storey - DIM.floorDepth;
  seqAct(2, seq(inst('columns0'), like('columns0'), (i) => colLift.land(row5(i)) + (i % 5) * 0.012, { w: 0.04, from: [0, 2.5, 0] }));
  for (const k of [0, 1]) seqAct(2, seq(inst('collars', k), like('collars'), (i) => collarLift.land(row5(i)) + (i % 5) * 0.012 - k * 0.004, { w: 0.05, from: [0, 1.6, 0] }));
  load('column', group(box(0.5, H0, 0.5, 'concrete', 0, -H0 - 2)), 0.2, 0.2, 2);
  load('collar', group(box(0.74, 0.16, 0.74, 'memory', 0, -1.7), box(0.66, 0.34, 0.66, 'carbon', 0, -2)), 0.3, 0.3, 1.5);

  // ---- 4 pans: three troughs side by side, each following the arch of a rib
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
    seqAct(3, seq(src, pans, (i) => panLift.land(list[i].b) + (order.get(list[i].r) ? 0.012 + order.get(list[i].r) * 0.0035 : 0), { w: 0.03, from: [0, 2.2, 0] }));
  }
  const oneP = new THREE.Mesh(panGeo(9, 3), panMat); oneP.position.y = -3.4; oneP.castShadow = true; load('pan', group(oneP), 3.6, 1.2, 3.4);
  // The stack on the truck shrinks as the pans leave
  const truck = parts.truck.g, stack = (() => { let o; truck.traverse((c) => { if (c.isInstancedMesh && c.count === 25) o = c; }); return o; })();
  const DECK = V(-12 - 1.2, 3.4, 38.4);

  // ---- 2 and 5 the pours, with a boom pump
  const fresh = own(0xc9c5ba, { roughness: 0.5 });
  const pour = (y, t) => { const o = group(box(50, t, 1, 'slab', 0, 0), box(50, t * 1.6, 1.4, fresh)); o.position.y = y; g.add(o); o.set = (u) => { o.visible = u > 0 && u < 1; const z = lerp(-25, 25, u); o.children[0].scale.z = Math.max(z + 25, 0.01); o.children[0].position.z = (z - 25) / 2; o.children[1].position.z = z - 0.6; }; return o; };
  const pour0 = pour(-0.38, 0.38), pour1 = pour(DIM.level1 - 0.055, 0.06);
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

  // ---- 6 warming the strips
  const hotC = [0xb8894f, 0xffe08a, 0xff5a1f, 0xb8894f].map((c) => new THREE.Color(c)), kc = new THREE.Color();
  const glow = many(new THREE.BoxGeometry(50, 0.05, 0.15), own(0xffffff, { basic: true }), 50, (i, d) => d.position.set(0, DIM.level1 - 0.415, -24.85 + i)); glow.castShadow = false; g.add(glow);
  const cart = group(box(2.2, 1.5, 1.3, 'white', 0, 0.4), box(2.22, 0.3, 1.32, 'hot', 0, 0.75), many(new THREE.CylinderGeometry(0.22, 0.22, 0.15, 14).rotateX(Math.PI / 2), 'carbon', 4, (i, d) => d.position.set(i % 2 ? 0.75 : -0.75, 0.22, i < 2 ? -0.6 : 0.6)), box(0.8, 0.5, 0.05, 'carbon', 0, 1.2, 0.67)); g.add(cart);
  const leads = [rod(0.09, 'hot'), rod(0.09, 'carbon')]; g.add(...leads);
  function warm(u, on) {
    glow.visible = on; cart.visible = on; leads.forEach((l) => (l.visible = on)); if (!on) return;
    const at = lerp(56, -14, u); // the wave runs from the front to the back
    for (let i = 0; i < 50; i++) { const e = clamp((i - at) / 14), a = e * 3, k = Math.min(2, Math.floor(a)); glow.setColorAt(i, kc.copy(hotC[k]).lerp(hotC[k + 1], a - k)); }
    glow.instanceColor.needsUpdate = true;
    const z = clamp(-24.85 + at + 3, -20, 24.5); cart.position.set(28.2, 0, clamp(z, -18, 23)); cart.rotation.y = Math.PI / 2;
    leads[0].set(V(28, 1.9, cart.position.z + 0.3), V(25, 5.06, z)); leads[1].set(V(28, 1.9, cart.position.z - 0.3), V(25, 5.06, z - 1));
  }

  // ---- 7 ducts and pipes through the ribs
  const thru = [[0.72, 0.072, 'galv'], [8.28, 0.072, 'galv'], [9.72, 0.06, 'cold'], [17.28, 0.06, 'hot'], [-8.28, 0.072, 'galv'], [-0.72, 0.06, 'cold']].map(([x, r, m]) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(r, r, 49.4, 14).rotateX(Math.PI / 2), mat(m)); o.position.set(x, DIM.level1 - 0.2, 0); g.add(o); return o; });

  // ---- 8 upper columns and walls
  seqAct(7, seq(inst('columns1'), like('columns1'), (i) => i * 0.025, { w: 0.08, from: [0, 3, 0] }));
  const wallOrder = ['wallBack', 'wallLeft', 'wallRight', 'wallFront'], wallLift = lifts(4, 0.16, 0.95);
  wallOrder.forEach((n, w) => { const holder = like(n); parts[n].g.children.filter((c) => c.isInstancedMesh).forEach((c) => seqAct(7, seq(c, holder, (i, p) => wallLift.land(w) + (Math.abs(p.x) / 24) * 0.075, { w: 0.045, from: [0, 9, 0] }))); });
  load('panel', group(box(2.94, 10.9, 0.26, own(0xfbfaf6), 0, -13)), 1.3, 0.05, 2.1);

  // ---- 9 roof arches
  const arc = (u) => DIM.rise * (1 - (2 * u - 1) ** 2), out = []; for (let i = 0; i <= 32; i++) out.push([(i / 32) * DIM.span, arc(i / 32)]); for (let i = 32; i >= 0; i--) out.push([(i / 32) * DIM.span, arc(i / 32) - 0.22]);
  const D3 = 49.6 / 17, stripGeo = slabShape(out, D3 - 0.03, 'white').geometry, roofLift = lifts(6, 0, 0.92), roofH = like('roof'), roofRank = (v, k) => roofLift.land(v * 3 + Math.min(2, Math.floor(k * 3))) + ((k * 3) % 1) * 0.07;
  { const src = many(stripGeo, 'white', 34, (i, d) => d.position.set(i < 17 ? -24.75 : 0.25, 0, -24.8 + (i % 17) * D3)); seqAct(8, seq(src, roofH, (i) => roofRank(i < 17 ? 0 : 1, (i % 17) / 17), { w: 0.05, from: [0, 4, 0] })); }
  parts.roof.g.children.filter((c) => c.isInstancedMesh).forEach((c) => seqAct(8, seq(c, roofH, (i, p) => roofRank(p.x < 0 ? 0 : 1, clamp((p.z + 24.8) / 49.6, 0, 0.999)), { w: 0.05, from: [0, 4, 0] })));
  { const s = new THREE.Mesh(stripGeo, mat('white')); s.position.set(-DIM.span / 2, -5.2, -D3 / 2); s.castShadow = true; const tie = new THREE.Mesh(new THREE.CylinderGeometry(0.06, 0.06, DIM.span, 8).rotateZ(Math.PI / 2), mat('carbon')); tie.position.y = -5.3; load('arch', group(s, tie, many(new THREE.BoxGeometry(0.06, 1.2, 0.06), 'steel', 3, (i, d) => { d.position.set((i - 1) * 7, -4.6, 0); d.scale.y = i === 1 ? 1.1 : 0.7; })), 9, 0.8, 4.2); }

  // ---- 10 racks
  for (const k of [0, 1]) seqAct(9, seq(inst(`racks${k}`), like(`racks${k}`), (i, p) => 0.38 + (k ? 0 : 0.22) + ((p.z + 16) / 32) * 0.28 + (i % 8) * 0.004, { w: 0.05, from: [0, 2.4, 0] }));

  // ---- a crew of six, walking to where the work is
  const crew = Array.from({ length: 6 }, (_, i) => { const p = person(-30 + i * 2, 0, 30, 0, i % 3 ? 'hivis' : 'hot'); p.scale.setScalar(1.12); g.add(p); return p; });
  const L1 = DIM.level1;
  const posts = [
    [[30, 0, 26], [32, 0, 25], [-30, 0, 22], [28, 0, 4], [-28, 0, 28], [6, 0, 30]], [[14, 0, 27], [27, 0, 12], [-8, 0, 27], [27, 0, -4], [-27, 0, 8], [4, 0, 27.4]],
    [[12, 0, 14], [14.5, 0, 11], [6, 0, 21], [-4, 0, 16], [-12, 0, 12], [21, 0, 21]], [[-6, 0, 34.8], [-19, 0, 34.8], [13, 0, 21], [4, 0, 12], [-13, 0, 14], [20, 0, 4]],
    [[14, 0, 27], [27, 0, 12], [3, 0, 28.4], [27, 0, -4], [-27, 0, 8], [-9, 0, 27]], [[27.4, 0, 20], [29.4, 0, 24.4], [22, 0, 21], [15, 0, 19], [30.5, 0, 17], [10, 0, 22]],
    [[2.6, 0, 20], [14.5, 0, 21], [12, 0, 12], [19, 0, 20], [-3, 0, 22], [-1, 0, 14]], [[28, 0, 27], [30, 0, 20], [-28, 0, 27], [12, 0, 30], [-6, 0, 30], [29, 0, -8]],
    [[28, 0, 27], [30, 0, 20], [-34, 0, 14], [12, 0, 30], [-6, 0, 30], [-33, 0, 8]], [[-6, 0, 21], [8, 0, 20], [2, 0, 29], [-14, 0, 22], [18, 0, 21], [11, 0, 29]],
    [[31, 0, 1], [40, 0, 14], [43, 0, -13], [33, 0, -13], [52.4, 0, 7], [40.5, 0, 3]], [[-7, 0, 29], [-3.5, 0, 30], [0, 0, 29], [3.5, 0, 30], [7, 0, 29], [10.5, 0, 30]],
  ];
  // ---- light through the pipes at the end
  const beads = group(); g.add(beads); const runs = [];
  for (const k of [0, 1]) for (const c of ['hot', 'cold']) B.flows[c + k].forEach((p) => { const f = flow(p, { color: c, size: 0.19, gap: 1.6, speed: 4 }), w = group(f); w.userData.up = k; w.position.y = parts[`pipes${k}`].home.y; beads.add(w); runs.push(f); });
  for (const [n, c] of [['hotOut', 'hot'], ['coldBack', 'cold'], ['toStore', 'cold'], ['toWell', 'hot'], ['fromWell', 'cold']]) { const f = flow(B.flows.yard[n], { color: c, size: 0.33, gap: 2, speed: 5 }); beads.add(group(f)); runs.push(f); }

  // ================================================================== one pose for any moment
  const acts = [];
  function seqAct(s, o) { (seqAct.q ??= []).push([s, o]); }
  acts.push(...seqAct.q);
  const upper = new Set(['floor1', 'racks1', 'power1', 'pipes1', 'ducts1', 'lights1', 'columns1', 'control']);
  const lift = (n) => smooth(B.open) * (n === 'roof' ? 17 : upper.has(n) ? 8 : 0);
  /** Which step puts each part in place, and which part of it. `from` is how far above its place it starts. */
  const T = {
    piles: [0, 1, 1], wells: [0, 0.55, 1, 27], slab: [1, 1, 1], columns0: [2, 1, 1], collars: [2, 1, 1], floor1: [4, 1, 1], columns1: [7, 1, 1], wallBack: [7, 1, 1], wallLeft: [7, 1, 1], wallRight: [7, 1, 1], wallFront: [7, 1, 1], roof: [8, 1, 1],
    ducts0: [9, 0.02, 0.2, 0, -52], ducts1: [9, 0.08, 0.26, 0, -52], pipes0: [9, 0.16, 0.36, 0, 60], pipes1: [9, 0.2, 0.4, 0, 60], power0: [9, 0.1, 0.3, 0, -40], power1: [9, 0.16, 0.36, 0, -40], racks0: [9, 1, 1], racks1: [9, 1, 1], control: [9, 0.8, 0.95, 3], lights0: [11, 0.3, 0.3], lights1: [11, 0.3, 0.3],
    substation: [10, 0, 0.12, 14], chiller: [10, 0.1, 0.26, 16], pcm: [10, 0.26, 0.42, 16], basalt: [10, 0.42, 0.58, 16], plinths: [10, 0.58, 0.76, 16], yardpipes: [10, 0.78, 0.9, 5], fab: [10, 0.88, 0.98, 5],
  };
  const K = [0.002, 0.14, 0.18, 0.3, 0.42, 0.42, 0.42, 0.44, 0.6, 0.72, 0.86, 0.94, 1];
  const yardAt = [['chiller', V(36, 6, -6)], ['pcm', V(36, 5.5, 9)], ['basalt', V(48, 7, -18)], ['plinths', V(48, 5.5, 7)]];
  const LAY = V(-35, 14, 2), H = V(), hats = { t: 0 };
  /** Where the hook is for lift u of a cycle: loaded trip, then back empty. */
  function trip(A, Bp, u) {
    const loaded = u < 0.6, k = loaded ? u / 0.6 : (u - 0.6) / 0.4, a = loaded ? A : Bp, b = loaded ? Bp : A, top = Math.max(26, A.y + 4, Bp.y + 4);
    const up = smooth(win(k, 0, 0.3)), over = smooth(win(k, 0.18, 0.82)), dn = smooth(win(k, 0.7, 1));
    const pa = Math.atan2(a.z - C0.z, a.x - C0.x), pb = Math.atan2(b.z - C0.z, b.x - C0.x), ra = Math.hypot(a.x - C0.x, a.z - C0.z), rb = Math.hypot(b.x - C0.x, b.z - C0.z), an = lerp(pa, pb, over), r = lerp(ra, rb, over);
    H.set(C0.x + Math.cos(an) * r, over < 0.5 ? lerp(a.y, top, up) : lerp(top, b.y, dn), C0.z + Math.sin(an) * r); return loaded;
  }
  const jobs = {
    2: (u) => (u < 0.5 ? [colLift, 'column', LAY, (j) => V(DIM.grid[j], H0 + 2.2, 0)] : [collarLift, 'collar', V(-31, 5, 18), (j) => V(DIM.grid[j], H0 + 1.7, 0)]),
    3: () => [panLift, 'pan', DECK.clone().add(V(0, 3.2, 0)), (j) => V(bays[j][0] + bays[j][1] / 2, L1 + 3.5, 3)],
    7: () => [wallLift, 'panel', V(-36, 15, 8), (j) => [V(0, 13.2, -25), V(-25, 13.2, 0), V(25, 13.2, 0), V(0, 13.2, 25)][j]],
    8: () => [roofLift, 'arch', V(-38, 8, 4), (j) => V(j < 3 ? -12.5 : 12.5, DIM.roofBase + 5.3, -24.8 + 49.6 * ((j % 3) / 3) + D3 / 2)],
  };
  const turns = { panel: (j) => [0, Math.PI / 2, Math.PI / 2, 0][j] };
  let first = true;
  function pose(P, dt, t, calm) {
    const n = Math.min(11, Math.floor(P)), u = P >= 12 ? 1 : P - n, at = (s) => (n > s ? 1 : n < s ? 0 : u);
    B.setBuild(lerp(K[n], K[n + 1], u));
    for (const [name, [s, a, b, h = 0, dx = 0]] of Object.entries(T)) {
      const p = parts[name].g, e = a === b ? (at(s) >= a ? 1 : 0) : win(at(s), a, b), k = 1 - (1 - e) ** 3;
      p.visible = e > 0; p.scale.set(1, 1, 1); p.position.copy(parts[name].home); p.position.y += lift(name) + (1 - k) * h; p.position.x += (1 - k) * dx;
      if ((name === 'wallFront' || name === 'wallRight') && e > 0) { const c = 1 - smooth(B.open * 1.8); p.scale.y = Math.max(c, 0.001); p.visible = c > 0.01; }
    }
    const end = n === 11; parts.trees.g.visible = end && u > 0.05; parts.people.g.visible = end && u > 0.3;
    // Arrivals. The copies give way to the real part when their step is over.
    piles.set(at(0) >= 1 ? 0 : at(0));
    for (const [s, o] of acts) o.set(at(s) >= 1 ? (s === 3 ? (n === 4 ? 1 : 0) : 0) : at(s));
    for (const o of g.children) if (o.userData.follow) { const f = o.userData.follow; o.position.copy(f.home); o.position.y += lift(f.name); }
    // Piling rigs
    rigs.forEach((r, i) => { r.visible = n === 0; r.position.set((i ? -1 : 1) * lerp(-29, 1, win(u, 0, 0.9)) , 0, i ? 8 : -8); });
    // Pours
    pour0.set(at(1)); pour1.set(at(4)); setBoom(n === 1 || n === 4, u, n === 1 ? 0 : L1);
    warm(calm ? 0.55 : u, n === 5); // with no motion, show the strips half way, hot
    thru.forEach((o, i) => { const e = win(at(6), i * 0.1, 0.45 + i * 0.1), k = 1 - (1 - e) ** 2; o.visible = e > 0 && n < 9; o.position.z = (1 - k) * 53; });
    // Truck
    const drive = n === 3 ? smooth(win(u, 0, 0.14)) : n > 3 ? 1 : 0, away = n === 4 ? smooth(win(u, 0, 0.3)) : n > 4 ? 1 : 0;
    parts.truck.g.visible = (n === 3 || (n === 4 && away < 1) || n === 11); truck.position.x = n === 11 ? 0 : lerp(lerp(-30, 18, drive), 74, away);
    stack.count = n < 3 || n === 11 ? 25 : n > 3 ? 0 : clamp(25 - Math.floor((u - panLift.a) / panLift.c + 0.9) * 4, 0, 25);
    // Crane
    const J = jobs[n]?.(u); for (const o of Object.values(loads)) o.visible = false; setSlings(false);
    crane.visible = block.visible = n < 11; cables.forEach((c) => (c.visible = n < 11));
    if (J && u >= J[0].a && u < J[0].b) {
      const [Lf, what, A, to] = J, x = (u - Lf.a) / Lf.c, j = Math.min(Lf.n - 1, Math.floor(x)), loaded = trip(A, to(j), x - j); setHook(H);
      const o = loads[what]; o.visible = loaded && x - j > 0.03; o.position.copy(H); o.rotation.y = turns[what]?.(j) ?? 0;
      if (o.visible) setSlings(true, drop[what][0], drop[what][1], o.rotation.y, drop[what][2]);
    } else if (n === 10) {
      const seg = yardAt.map(([name, p]) => ({ p, b: T[name][2], a: T[name][1], h: T[name][3] })), c = seg.find((s) => u < s.b) ?? seg.at(-1), i = seg.indexOf(c), pr = seg[i - 1] ?? { p: V(20, 24, 10) }, e = win(u, c.a, c.b), k = 1 - (1 - e) ** 3;
      H.lerpVectors(pr.p, c.p, smooth(e * 2.2)); H.y = c.p.y + (1 - k) * c.h + 1.5; setHook(H); if (e > 0.02 && e < 0.93) setSlings(true, 1.6, 1.2, 0, 1.6);
    } else { H.set(Math.sin(t * 0.18) * 14, 22, 6); if (first || calm) setHook(H); else setHook(H.lerpVectors(hookPos, H, 1 - Math.exp(-2 * dt))); }
    // Crew
    crew.forEach((p, i) => {
      const [x, y, z] = posts[n][i], jump = calm ? 1 : 1 - Math.exp(-1.6 * dt), dx = x - p.position.x, dz = z - p.position.z, far = Math.hypot(dx, dz);
      if (first || calm || far > 60) p.position.set(x, y, z); else { p.position.x += dx * jump; p.position.z += dz * jump; }
      const walk = far > 0.6 && !calm; p.position.y = walk ? Math.abs(Math.sin(t * 9 + i)) * 0.08 : 0;
      p.rotation.y = walk ? Math.atan2(dx, dz) : end ? 0.25 : Math.atan2(-x * 0.8, -z) + Math.sin(i * 7) * 0.4;
      const hat = p.children.at(-1), b = end && !calm ? win(u, 0.7 + i * 0.012, 0.97 + i * 0.005) : 0; hat.position.y = 1.61 + 4 * b * (1 - b) * (4 + (i % 3)); hat.rotation.x = b * 12.566;
    });
    // Switch on
    const on = end ? win(u, 0.3, 0.55) : 0, full = world.isNight() || end ? 2.6 : 1.1;
    B.rackMats.face.emissiveIntensity = end ? full * (on < 1 && !calm ? on * (Math.sin(t * 40) > -on * 1.4 ? 1 : 0.2) : on) : 0;
    beads.visible = end && u > 0.45; if (beads.visible) { beads.children.forEach((w) => { if (w.userData.up !== undefined) w.position.y = parts[`pipes${w.userData.up}`].g.position.y; }); runs.forEach((f) => { f.amount = win(u, 0.45, 0.75); f.tick(calm ? 0 : dt); }); }
    first = false;
  }
  const beats = [];
  [[2, colLift, 'clunk'], [2, collarLift, 'clunk'], [3, panLift, 'thud'], [7, wallLift, 'thud'], [8, roofLift, 'thud']].forEach(([s, l, k]) => { for (let j = 0; j < l.n; j++) beats.push([s + l.land(j), k]); });
  for (let i = 0; i < 9; i++) beats.push([i * 0.1 + 0.08, 'thud']);
  beats.push([1.05, 'whoosh'], [4.05, 'whoosh'], [5.1, 'alarm'], [6.3, 'whoosh'], [9.4, 'clunk'], [9.7, 'clunk'], [10.26, 'thud'], [10.42, 'thud'], [10.58, 'thud'], [10.76, 'thud'], [11.3, 'clunk'], [11.55, 'chime']);
  return {
    group: g, crane, pose,
    sounds(a, b, s) { for (const [t, k] of beats) if (a < t && b >= t) s.play(k); },
    restore() {
      truck.position.x = 0; stack.count = 25; first = true; B.rackMats.face.emissiveIntensity = world.isNight() ? 2.6 : 1.1;
      for (const [n, p] of Object.entries(parts)) { p.g.visible = true; p.g.position.copy(p.home); } B.setBuild(null);
    },
  };
}
