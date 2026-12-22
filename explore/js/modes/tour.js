// The tour: ten moving shots through the building, a caption for each, and a way into every exhibit.
// The camera follows a drawn path. Touch the model and the tour waits.

const css = `
.tr{position:fixed;left:50%;translate:-50% 0;bottom:16px;width:min(1060px,calc(100vw - 32px));border-radius:16px;background:var(--paper);box-shadow:var(--shadow);padding:14px 22px 16px;display:grid;gap:12px}
.tr-segs{display:flex;gap:5px;margin-right:44px}
.tr-segs button{flex:1;height:28px;padding:10px 0;border:0;background:none}
.tr-segs i{display:block;height:8px;border-radius:4px;background:var(--line);overflow:hidden}
.tr-segs button:hover i{background:var(--other)}
.tr-segs b{display:block;height:100%;width:0;background:var(--act)}
.tr-main{display:grid;grid-template-columns:1fr minmax(210px,270px);gap:8px 34px;align-items:center}
.tr h2{font-size:34px}
.tr-text p{font-size:19px;line-height:1.42;margin-top:7px;max-width:62ch}
.tr-fig b{display:block;font:700 48px/1 var(--cond)}
.tr-fig span{display:block;margin-top:5px;font-size:15.5px;line-height:1.3}
.tr-foot{display:flex;gap:8px;align-items:center}
.tr-foot .gap{flex:1}
.tr-x{position:absolute;right:10px;top:8px;width:44px;height:44px;display:grid;place-items:center;border:0;border-radius:9px;background:none}
.tr-x:hover{background:var(--paper-2)}
.tr-sum{display:grid;grid-template-columns:repeat(5,1fr);gap:12px 22px}
.tr-sum b{display:block;font:700 36px/1 var(--cond)}
.tr-sum span{display:block;font-size:15px;line-height:1.3;margin-top:5px}.tr-sum s{display:block;text-decoration:none;font-size:14px;line-height:1.3;color:var(--ink-2);margin-top:2px}
.tr-end{font-size:17px;line-height:1.4}
body.touring #dock{display:none}
.tr-back{position:fixed;left:calc(var(--panel) + (100vw - var(--panel))/2);translate:-50% 0;top:14px;display:flex;box-shadow:var(--shadow);border-radius:9px;overflow:hidden;background:var(--hivis);color:#10222b;font-weight:700}
.tr-back button{display:flex;align-items:center;gap:7px;min-height:44px;padding:0 14px;border:0;background:none}
.tr-back button:hover{background:#fff}.tr-back button+button{padding:0 11px;border-left:1px solid #10222b33}
@media (max-width:760px){
  .tr{left:0;right:0;bottom:0;translate:none;width:auto;border-radius:16px 16px 0 0;padding:8px 16px max(12px,env(safe-area-inset-bottom));gap:8px}
  .tr-main{grid-template-columns:1fr;gap:10px}
  .tr h2{font-size:25px}.tr-text p{font-size:16.5px;line-height:1.38;margin-top:5px}
  .tr-fig{display:flex;gap:12px;align-items:center}.tr-fig b{font-size:33px;flex:none;max-width:52%}.tr-fig span{margin:0;font-size:14.5px}
  .tr-foot{flex-wrap:wrap}.tr-foot .gap{display:none}.tr-foot .btn{flex:1 1 auto;padding:0 10px}
  .tr-foot .try1{order:5;flex-basis:100%}
  .tr-sum{grid-template-columns:1fr 1fr;gap:10px 16px}.tr-sum b{font-size:27px}.tr-sum span{font-size:14px;margin-top:3px}.tr-sum s{display:none}
  .tr-sum>:last-child{grid-column:1/-1}.tr-end{font-size:15px}
  .tr-back{top:64px;left:50%;white-space:nowrap}
}`;

const UPPER = ['floor1', 'racks1', 'power1', 'pipes1', 'ducts1', 'lights1', 'columns1', 'control'];
// Where the visitor left off. Kept while the page is open, so an exhibit can be tried and the tour picked up again.
const place = { at: 0, away: false };
let pill = null, pillOff = null;

function stopsFor(F, fmt) {
  const cool = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, fr = F.frame.domain_4_top_down_seismic_cellular_frame, roof = F.frame.domain_1_funicular_radiative_roof;
  const cas = F.floors.funicular_cassette_9mx3m_313psf, col = F.floors.aci318_punching_collar_313psf.funi_floor_with_collar, oneSide = F.since.find((s) => s.id === 'collar_pattern_load'), adv = F.campus.adversarial_proposer;
  const slow = F.venturi.hybrid_cfrp_pcb_coil_sweep[0];
  return [
    { id: 'racks', title: 'A building full of computers', secs: 15, still: 1,
      say: 'This is a data centre, the kind of place that runs websites and AI. It is a design, drawn at true size, and many of its parts work in a new way.',
      big: `${cool.P_it_MW} MW`, what: 'of computing on two storeys, in a building 50 m by 50 m',
      pos: [[-72, 6, 60], [-34, 8, 68], [22, 15, 80]], look: [[-14, 5, 14], [-6, 5, 10], [0, 5, 4]] },
    { id: 'roof', title: 'The roof stands like a bow', secs: 18, still: 0.8,
      say: 'Each arch is squeezed, and a carbon tie pulls its feet together like the string on a bow. It crosses 24 m without the usual deep truss.',
      big: `${fmt(roof.mass_reduction_vs_460kg_ballasted_roof_pct)}% lighter`, what: 'than a flat roof held down with gravel',
      open: (u) => Math.min(1, Math.max(0, (u - 0.1) / 0.3)) * 0.92, pos: [[24, 14, 82], [44, 24, 78], [58, 27, 66]], look: [[0, 10, 6], [-2, 17, 0], [-2, 17, 0]] },
    { id: 'floor', title: 'The floor is a row of flat arches', secs: 18, still: 0.62,
      say: 'An arch squeezes concrete, which is what concrete is good at. Strips of steel that shrink when they are warmed once hold the arch tight, like a belt.',
      big: `${fmt(cas.concrete_volume_reduction_vs_310mm_pt_pct)}% less`, what: 'concrete in each floor than a flat slab for the same racks',
      isolate: { hide: ['wallFront', 'trees', 'people', 'truck'] }, pos: [[25, 1.6, 37], [14, 2.6, 36], [5.5, 4.4, 35]], look: [[4, 4.4, 20], [4.5, 4.6, 23], [4.5, 4.55, 24]] },
    { id: 'collar', title: 'A tight collar on every column', secs: 16, still: 0.55,
      say: `A heavy floor can tear around a thin column. This ring of carbon and memory steel grips the floor and stops it, unless racks fill one side only: then it reaches ${fmt(oneSide.since.utilisation * 100)}% and needs a bigger head.`,
      big: `${fmt(col.utilization_active_collar * 100)}%`, what: 'of its strength is used with racks all round',
      isolate: { hide: ['wallFront', 'trees', 'people', 'truck'] }, pos: [[7.5, 2.6, 31], [3, 3, 29.5], [-4.5, 3.4, 29]], look: [[0, 4.3, 18], [0, 4.5, 18], [0, 4.5, 18]] },
    { id: 'cooling', title: 'Follow the hot water', secs: 23, still: 0.86,
      say: 'Water takes the heat straight off the chips and carries it outside. There, a chiller with no compressor uses that same heat to make cold water, and sends it back.',
      big: `${fmt(cool.cooling_electricity_reduction_pct)}% less`, what: 'electricity spent on cooling at full load, by calculation',
      isolate: { hide: ['roof', ...UPPER, 'wallFront', 'wallRight', 'trees', 'people', 'truck', 'ducts0'] }, pos: [[-2, 8.5, 13], [11, 8, 13], [26, 9, 13], [45, 12.5, 17]], look: [[-6, 2.2, -4.5], [11, 2, -5], [25, 1.6, -6], [33.6, 2, -5.6]] },
    { id: 'store', title: 'When the power fails', secs: 18, still: 0.5,
      say: 'The servers keep making heat while the generators start. Three tanks of salt soak it up by melting, the way ice keeps a cool box cold.',
      big: `${F.campus.plant.thermal_budget.full_load_ride_through_min} minutes`, what: `of full cooling. Plain water in the same tanks lasts ${fmt(cool.water_only_ride_through_in_same_volume_min, 2)} minutes`,
      isolate: { hide: ['trees', 'people'] }, pos: [[60, 13, 38], [57, 9, 34], [52, 6.5, 30]], look: [[36, 2, 7], [36, 2.2, 9], [36, 2.4, 9]] },
    { id: 'sinks', title: 'The heat goes into the ground', secs: 18, still: 0.8,
      say: 'All that heat has to end up somewhere. Most of it goes down a well into wet sand 25 m below, and the foundation piles pass some to the soil.',
      big: `${fmt(F.campus.plant.pue_reproduction.Q_ates_MW, 2)} MW`, what: 'of heat down the wells at full load, and no water evaporated',
      isolate: { hide: ['trees', 'people', 'truck'], soil: 0.3 }, pos: [[92, 26, 74], [122, 10, 80], [142, -3, 76]], look: [[26, 2, 4], [28, -10, 0], [28, -16, -2]] },
    { id: 'venturi', title: 'A sensor that runs on a breeze', secs: 16, still: 0.6,
      say: 'This collar squeezes the air in the duct, so a gentle breeze speeds up and makes six thin reeds flutter. That powers the sensor and its radio, with no battery to change.',
      big: `${slow.U_duct_m_s} m/s`, what: 'of air in the duct is enough, a brisk walking pace',
      isolate: { hide: ['wallFront', 'trees', 'people', 'truck'] }, pos: [[9.4, 3.1, 17.2], [7.6, 3.6, 15.4], [6.6, 3.9, 14.2]], look: [[4.5, 4.2, 11], [4.5, 4.45, 11.8], [4.5, 4.5, 12]] },
    { id: 'gate', title: 'Nothing changes without the gate', secs: 18, still: 0.62,
      say: 'People, programs and AI can all ask to change how the building runs. The gate checks each request against every limit, and turns away any that would break one.',
      big: fmt(adv.proposals), what: `requests came from a hostile program. ${adv.taken_up} were let in, and no limit was broken`,
      isolate: { hide: ['trees'] }, open: () => 0.85, pos: [[10, 21, 58], [-1, 17.2, 43], [-6, 16.4, 37.5]], look: [[-14, 13, 18], [-15.5, 14, 19], [-15.5, 14, 19.5]] },
    { id: null, title: 'What it adds up to', secs: 0, still: 1, end: true,
      pos: [[70, 30, 100], [92, 48, 118]], look: [[0, 8, 4], [2, 5, 0]],
      sum: [
        [`${Math.floor((cool.extra_it_power_at_fixed_supply_low_MW / cool.P_it_MW) * 100)}% more`, 'computing on the same grid connection', 'Power the cooling no longer needs'],
        [`${fmt(cool.cooling_electricity_reduction_pct)}% less`, 'electricity for cooling at full load', `Site power ${fmt(cool.PUE_funi_frame, 2)} times the servers’, not ${fmt(cool.PUE_conventional, 2)}`],
        ['0 litres', 'of water evaporated', `Usual cooling towers: ${fmt(cool.potable_water_saved_million_L_yr)} million a year`],
        [`${fmt(fr.structural_dead_mass_reduction_pct)}% lighter`, 'structure to make, move and lift', `${fmt(fr.structural_dead_mass_tonnes)} t against ${fmt(fr.conv_structural_dead_mass_tonnes)} t`],
        [`${fmt(cas.concrete_volume_reduction_vs_310mm_pt_pct)}% less`, 'concrete in every floor', `${fmt(F.floors.embodied_carbon_and_eis_leak_twin.ai_datacenter_carbon_reduction_pct)}% less carbon from making it`],
      ] },
  ];
}

export default {
  id: 'tour', name: 'Tour', hook: 'About three minutes, through the whole building',
  enter(here, ctx) {
    const { world, building, ui, kit, facts, sound, calm } = ctx, { h, icon, button, fmt } = ui, { V, clamp, lerp, THREE } = kit;
    ctx.closeSheet(); document.body.classList.add('touring'); pill?.remove(); pillOff?.(); pill = null; place.away = false;
    const stops = stopsFor(facts, fmt), show = props(ctx, facts);
    world.scene.add(show.g); here.leave(() => { show.end(); show.g.removeFromParent(); kit.dispose(show.g); });

    // ---------------------------------------------------------------- caption
    const title = h('h2'), say = h('p'), big = h('b'), what = h('span'), fig = h('div.tr-fig', big, what), text = h('div.tr-text', { 'aria-live': 'polite' }, title, say), main = h('div.tr-main', text, fig);
    const segs = stops.map((s, i) => h('button', { type: 'button', 'aria-label': `Stop ${i + 1} of ${stops.length}: ${s.title}`, title: s.title, onClick: () => to(i) }, h('i', h('b'))));
    const back = button('Back', () => to(i - 1)), hold = button('Pause', () => (going ? pause() : play())), next = button('Next', () => to(i + 1), { kind: 'main' });
    const tryIt = button('Try this one', () => { place.at = i; place.away = true; const id = stops[i].id; ctx.go(id); offerReturn(ctx); }); tryIt.classList.add('try1');
    const foot = h('div.tr-foot', back, calm ? null : hold, next, h('span.gap'), tryIt);
    const el = h('section.tr', { 'aria-label': 'Guided tour' }, h('style', css), h('div.tr-segs', segs), h('button.tr-x', { type: 'button', 'aria-label': 'Leave the tour', onClick: ctx.home }, icon('close')), main, foot);
    document.body.append(el); here.leave(() => { el.remove(); document.body.classList.remove('touring'); });

    // ----------------------------------------------------------------- camera
    let i = -1, T = 0, going = false, free = false, blend = 1, curves = null, tags = [];
    const from = { p: V(), t: V(), f: 30 }, P = V(), L = V();
    const ease = (t) => (t < 0.5 ? 4 * t * t * t : 1 - (-2 * t + 2) ** 3 / 2);
    /** Where the camera should be at `u` along this stop. A narrow screen stands further back. */
    function pose(u) {
      const s = clamp(u), v = s * s * (3 - 2 * s) * 0.35 + s * 0.65, w = innerWidth, hgt = innerHeight - el.offsetHeight, k = clamp(1.25 / (w / Math.max(hgt, 200)), 1, 2.1);
      curves.p.getPoint(v, P); curves.l.getPoint(v, L); P.sub(L).multiplyScalar(k).add(L);
    }
    const grab = () => { from.p.copy(world.camera.position); from.t.copy(world.controls.target); from.f = world.camera.fov; blend = 0; };
    function frame(dt) {
      if (i < 0) return; const s = stops[i];
      if (going && !free) T += dt;
      const u = calm ? s.still : s.secs ? clamp(T / s.secs) : clamp(T / 9);
      if (s.open) ctx.open(s.open(u));
      show.tick(s.id, calm ? 0 : dt, u, calm);
      if (!free) {
        pose(u); blend = calm ? 1 : Math.min(1, blend + dt / 2);
        const e = ease(blend), far = from.p.distanceTo(P);
        world.camera.position.lerpVectors(from.p, P, e); world.camera.position.y += Math.sin(Math.PI * e) * Math.min(14, far * 0.12);
        world.controls.target.lerpVectors(from.t, L, e); world.camera.fov = lerp(from.f, innerWidth <= 760 ? 41 : 30, e);
      }
      segs[i].querySelector('b').style.width = `${(s.end || calm ? 1 : u) * 100}%`;
      if (going && s.secs && T >= s.secs) to(i + 1, true);
    }
    here.every(frame);

    // ------------------------------------------------------------------ stops
    function to(k, auto) {
      k = clamp(k, 0, stops.length - 1); if (k === i) { T = 0; if (free) { free = false; grab(); } return play(); }
      const s = stops[k]; i = place.at = k; T = 0; free = false; tags.splice(0).forEach((t) => t.remove());
      curves = { p: new THREE.CatmullRomCurve3(s.pos.map((q) => V(...q))), l: new THREE.CatmullRomCurve3(s.look.map((q) => V(...q))) }; grab();
      building.isolate(s.isolate ?? {}); if (!s.open) ctx.open(0); show.begin(s.id, (t, at, o) => { const g = world.tag(t, at, o); tags.push(g); return g; });
      title.textContent = s.title; segs.forEach((b, n) => { b.querySelector('b').style.width = n < k ? '100%' : '0'; n === k ? b.setAttribute('aria-current', 'step') : b.removeAttribute('aria-current'); });
      if (s.end) {
        say.textContent = 'All of it is by calculation. Nobody has built it, and nothing in it has been measured.';
        fig.replaceWith(h('span', { hidden: true })); main.style.gridTemplateColumns = '1fr';
        el.querySelector('.tr-sum')?.remove(); main.after(h('div.tr-sum', s.sum.map(([b, t, w]) => h('div', h('b', b), h('span', t), h('s', w)))));
        const doors = [['walk', 'Walk in yourself'], ['open', 'Open it up'], ['build', 'Build it'], ['test', 'Try to break it'], ['sure', 'How sure are we']].filter(([id]) => ctx.modes[id]);
        foot.replaceChildren(...doors.map(([id, t], n) => button(t, () => { place.at = 0; ctx.go(id); }, { kind: n ? 'plain' : 'main' })), h('span.gap'), button('See it again', () => { rebuild(); to(0); }, { kind: 'quiet' }));
      } else {
        rebuild(); say.textContent = s.say; big.textContent = s.big; what.textContent = s.what; back.disabled = k === 0; tryIt.hidden = !ctx.stations.some((q) => q.id === s.id);
      }
      if (auto) sound.play('tick');
      requestAnimationFrame(fit); play();
    }
    /** Put the ordinary caption back after the last page. */
    function rebuild() {
      if (fig.isConnected) return;
      el.querySelector('.tr-sum')?.remove(); main.style.gridTemplateColumns = ''; main.replaceChildren(text, fig); foot.replaceChildren(...[back, calm ? null : hold, next, h('span.gap'), tryIt].filter(Boolean));
    }
    function play() { going = !calm; if (free) { free = false; grab(); } hold.label('Pause'); }
    function pause() { going = false; hold.label('Carry on'); }
    // Taking hold of the model stops the clock, so nobody is pulled away from what they are looking at
    const touch = () => { if (blend < 1 && calm) return; free = true; pause(); };
    world.canvas.addEventListener('pointerdown', touch); world.canvas.addEventListener('wheel', touch, { passive: true });
    const keys = (e) => { if (document.querySelector('dialog[open]') || /INPUT|TEXTAREA/.test(e.target.tagName)) return; if (e.key === 'ArrowRight') to(i + 1); else if (e.key === 'ArrowLeft') to(i - 1); };
    addEventListener('keydown', keys);
    const fit = () => world.setInset(0, el.isConnected ? el.offsetHeight + (innerWidth > 760 ? 16 : 0) : 0), later = () => setTimeout(fit, 0);
    addEventListener('resize', later);
    here.leave(() => { world.canvas.removeEventListener('pointerdown', touch); world.canvas.removeEventListener('wheel', touch); removeEventListener('keydown', keys); removeEventListener('resize', later); tags.forEach((t) => t.remove()); i = -1; world.setInset(0, 0); });
    to(place.at >= stops.length - 1 ? 0 : place.at);
  },
  exit() {},
};

/** A button that brings the visitor back to the stop they left, shown while they are at an exhibit. */
export function offerReturn(ctx, to = 'tour', label = 'Back to the tour') {
  const { h, icon } = ctx.ui; pill?.remove(); pillOff?.();
  const drop = () => { pill?.remove(); pill = null; pillOff?.(); pillOff = null; };
  pill = h('div.tr-back', h('style', css), h('button', { type: 'button', onClick: () => ctx.go(to) }, icon('left'), label), h('button', { type: 'button', 'aria-label': 'Hide this button', onClick: drop }, icon('close')));
  document.body.append(pill);
  const watch = () => { const id = location.hash.slice(1); if (!ctx.stations.some((s) => s.id === id)) drop(); };
  addEventListener('hashchange', watch); pillOff = () => removeEventListener('hashchange', watch);
}

// ------------------------------------------------------------- small things that move during the tour
function props({ world, building, kit, sound, calm }, F) {
  const { THREE, V, C, own, mat, box, cyl, group, flow, path, pipe, arrow, clamp, smooth } = kit, g = group();
  const on = {}, add = (id, o) => { g.add(o); (on[id] ??= []).push(o); o.visible = false; return o; };
  const beads = (id, pts, color, o = {}) => add(id, flow(pts, { color, size: 0.2, gap: 1.6, speed: 5, ...o }));

  // the floor: two pulls along the bottom of the first arch
  const ribs = [[1.1, 3.1], [7.9, 5.9]].map(([a, b]) => ({ a, b, o: add('floor', arrow([a, 5.02, 25.35], [b, 5.02, 25.35], 'hot', 0.085)) }));
  // and the arch itself, picked out in yellow on the first rib, with the strip that holds it in orange
  add('floor', pipe(new THREE.CatmullRomCurve3(Array.from({ length: 21 }, (_, k) => { const u = k / 20; return V(0.25 + u * 8.5, 5.09 + 0.265 * (1 - (2 * u - 1) ** 2), 25.06); })), 0.05, own(C.hivis, { glow: 0.35 }))); add('floor', pipe([[0.2, 5.05, 25.06], [8.8, 5.05, 25.06]], 0.035, own(C.hot, { glow: 0.35 })));
  // the collar: a warm band that tightens
  const warm = own(C.hot, { glow: 0.5 }), band = add('collar', group(...[-1, 1].flatMap((s) => [box(0.86, 0.17, 0.05, warm, 0, 0, s * 0.405), box(0.05, 0.17, 0.86, warm, s * 0.405, 0, 0)]))); band.position.set(0, 4.865, 18);
  // hot water out, cold water back, along the pipes that are already there
  const hoop = (f, r) => { f.geometry.dispose(); f.geometry = new THREE.CylinderGeometry(r, r, 0.42, 20, 1, true).rotateX(Math.PI / 2); return f; }, HOT = 0xffe0c2, COLD = 0xcfeaff;
  hoop(beads('cooling', [[-8, 2.95, -4.95], [12.2, 2.95, -4.95], [12.2, 2.2, -4.95], [12.2, 1.6, -4.7], [20.4, 1.6, -4.7]], HOT, { stretch: 1 }), 0.15); hoop(beads('cooling', [[20.6, 1.6, -4.7], [20.6, 1.6, -6.8], [32.8, 1.6, -6.8], [32.8, 2.9, -6.8]], HOT, { stretch: 1 }), 0.265);
  hoop(beads('cooling', [[32.4, 1.1, -5], [21.4, 1.1, -5]], COLD, { stretch: 1 }), 0.265); hoop(beads('cooling', [[21.4, 1.1, -4.2], [13, 1.1, -4.2], [13, 2.2, -4.05], [13, 2.75, -4.05], [-8, 2.75, -4.05]], COLD, { stretch: 1 }), 0.15);
  // the cold store: how much is left, as a blue sleeve that sinks and a warm one above it
  const cold = own(C.cold, { opacity: 0.55, roughness: 0.3 }), hot = own(C.warm, { opacity: 0.55, roughness: 0.3 }), tanks = [0, 1, 2].map((i) => {
    const lo = add('store', cyl(1.7, 1, cold, 36, 0.32, 9 + i * 4.1 - 4.1, 1.7, 40)), up = add('store', cyl(1.7, 1, hot, 36, 0.32, 9 + i * 4.1 - 4.1, 1.7, 40)); return { lo, up };
  });
  // wells: warm water down, cool water up, and heat spreading from the piles
  beads('sinks', building.flows.yard.toWell, 'warm', { size: 0.4, gap: 2.4, speed: 6 }); beads('sinks', building.flows.yard.fromWell, 'cool', { size: 0.4, gap: 2.4, speed: 6 });
  beads('sinks', [[56, 1.5, -30], [56, -26, -30]], 'hot', { size: 0.55, gap: 2.4, speed: 6 }); beads('sinks', [[56, -26, 26], [56, 1.5, 26]], 'cold', { size: 0.55, gap: 2.4, speed: 6 });
  beads('sinks', new THREE.CatmullRomCurve3([V(56, -26, -30), V(52, -26.5, -14), V(57, -25.5, 6), V(56, -26, 26)]), 'warm', { size: 0.5, gap: 2.8, speed: 3 });
  for (let i = 0; i < 8; i++) beads('sinks', [[-23.75 + i * 6.4, -0.9, 22.5], [-23.75 + i * 6.4, -25, 22.5]], 'hot', { size: 0.34, gap: 4, speed: 2.4 });
  // the duct collar: a narrow throat in a 200 mm branch, with a radio on top
  const neck = new THREE.Mesh(new THREE.LatheGeometry([[0.1, -0.42], [0.155, -0.42], [0.155, -0.36], [0.115, -0.16], [0.106, 0], [0.115, 0.1], [0.155, 0.36], [0.155, 0.42], [0.1, 0.42]].map(([x, y]) => new THREE.Vector2(x, y)), 36).rotateX(Math.PI / 2), mat('carbon', { roughness: 0.35 })); neck.castShadow = true;
  const ringM = [0, 1, 2].map(() => own(C.cold, { basic: true, opacity: 0.8 })), rings = ringM.map((m) => { const o = new THREE.Mesh(new THREE.TorusGeometry(1, 0.012, 8, 48), m); o.position.set(0.02, 0.36, 0); return o; });
  const node = add('venturi', group(neck, box(0.09, 0.07, 0.14, 'white', 0, 0.105, 0), cyl(0.007, 0.2, 'steel', 0.02, 0.17, 0), new THREE.Mesh(new THREE.TorusGeometry(0.156, 0.014, 8, 36), mat('memory')).translateZ(-0.39), new THREE.Mesh(new THREE.TorusGeometry(0.156, 0.014, 8, 36), mat('memory')).translateZ(0.39), ...rings)); node.position.set(4.5, 4.55, 12);
  beads('venturi', [[4.5, 4.8, 14.3], [4.5, 4.8, 14.32]], 'air', { size: 0.001 });
  beads('venturi', [[4.5, 3.75, 14.6], [4.5, 2.2, 14.8], [4.2, 0.9, 15.6]], 'cool', { size: 0.045, gap: 0.24, speed: 1.4 });
  // the gate: requests come to the control room, some go in and one is sent away
  const asks = [['good', 0, true], ['bad', 0.34, false], ['good', 0.67, true]].map(([c, at, ok]) => ({ at, ok, o: add('gate', box(0.62, 0.42, 0.62, own(C.white, { glow: 0.15 }))), c: new THREE.Color(C[c]) }));
  const lampM = own(C.good, { glow: 0.9 }), arch = add('gate', group(box(0.24, 2.6, 0.24, 'carbon', 0, 0, -1.2), box(0.24, 2.6, 0.24, 'carbon', 0, 0, 1.2), box(0.3, 0.26, 2.66, 'carbon', 0, 2.6, 0), box(0.34, 0.16, 1.3, lampM, 0, 2.94, 0)));
  const ups = () => building.parts.control.g.position.y, neutral = new THREE.Color(C.hivis);
  let t = 0, clock = null, last = 0;
  const gateAt = V();

  return {
    g,
    begin(id, tag) {
      for (const [k, list] of Object.entries(on)) list.forEach((o) => { o.visible = k === id; });
      t = 0; clock = null; last = 0;
      if (id === 'racks') tag('50 m wide, two storeys', V(-2, 13.4, 25), { cls: 'tag' });
      if (id === 'floor') { tag('Thin concrete arch', V(4.5, 5.5, 25), { prio: 1 }); tag('Memory steel pulls the ends together', V(4.5, 4.98, 25.3), { cls: 'tag hot', prio: 2 }).el.style.translate = '-50% 14px'; }
      if (id === 'collar') tag('Memory-steel collar', V(0.4, 5.12, 18.4), { cls: 'tag hot' });
      if (id === 'cooling') { tag(`Hot water, ${F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling.T_drive_supply_C} °C`, V(5, 3.15, -4.95), { cls: 'tag hot' }); tag('Chiller with no compressor', V(36, 3.5, -6), { prio: 3 }); tag(`Cold water, ${F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling.T_chilled_water_C} °C`, V(27, 1.2, -5), { cls: 'tag cold' }); }
      if (id === 'store') { tag('Power cut', V(20, 11, 10), { cls: 'tag bad' }); clock = tag('Cold left: 15 min', V(36, 4.1, 9), { cls: 'tag cold', prio: 4 }); sound.play('alarm'); }
      if (id === 'sinks') { tag('Warm water down', V(56, 2.6, -30), { cls: 'tag hot' }); tag('Cool water up', V(56, 2.6, 26), { cls: 'tag cold' }); tag('Wet sand, 25 m down', V(66, -23.4, 8), { cls: 'tag', prio: 2 }); tag('200 energy piles', V(-4, -9, 24), { cls: 'tag' }); }
      if (id === 'venturi') { tag('Narrow throat with six reeds', V(4.5, 4.4, 12.1), { cls: 'tag', prio: 2 }).el.style.translate = '-50% 34px'; }
      if (id === 'gate') { tag('The gate', gateAt, { cls: 'tag ok', prio: 3 }); }
    },
    tick(id, dt, u, still) {
      t += dt; for (const o of on[id] ?? []) if (o.tick && dt) o.tick(dt);
      if (id === 'floor') { const k = still ? 1 : 0.6 + 0.4 * Math.sin(t * 2.4); ribs.forEach(({ a, b, o }) => o.set(V(a, 5.02, 25.35), V(a + (b - a) * (0.55 + 0.45 * k), 5.02, 25.35))); }
      if (id === 'collar') { const k = still ? 1 : 0.5 + 0.5 * Math.sin(t * 2.2); warm.emissiveIntensity = 0.25 + 0.7 * k; band.scale.set(1.09 - 0.09 * k, 1, 1.09 - 0.09 * k); }
      if (id === 'store') {
        const left = 1 - clamp((u - 0.12) / 0.8), H = 3.1; tanks.forEach(({ lo, up }) => { lo.scale.y = Math.max(left * H, 0.001); lo.position.y = 0.32 + (left * H) / 2; up.scale.y = Math.max((1 - left) * H, 0.001); up.position.y = 0.32 + left * H + ((1 - left) * H) / 2; });
        const m = Math.ceil(left * F.campus.plant.thermal_budget.full_load_ride_through_min); if (clock && m !== last) { last = m; clock.text(m ? `Cold left: ${m} min` : 'Generators take over'); }
      }
      if (id === 'venturi') rings.forEach((o, n) => { const k = ((still ? 0.4 : t * 0.55) + n / 3) % 1; o.scale.setScalar(0.06 + k * 0.5); ringM[n].opacity = 0.85 * (1 - k); o.quaternion.copy(world.camera.quaternion); });
      if (id === 'gate') {
        const y = ups(); arch.position.set(-13.1, y, 21); gateAt.set(-13.1, y + 3.2, 21); let bad = false;
        for (const a of asks) {
          const v = ((still ? 0.22 : t / 7) + a.at) % 1, x = a.ok ? 1.5 - v * 18 : v < 0.62 ? 1.5 - Math.min(v, 0.5) * 26 : -11.5 + (v - 0.62) * 36, seen = a.ok ? v > 0.8 : v > 0.46;
          a.o.position.set(x, y + 0.75, 21 + (a.ok || v < 0.62 ? 0 : (v - 0.62) * 9)); a.o.material.color.copy(seen ? a.c : neutral); a.o.material.emissive.copy(a.o.material.color); a.o.scale.setScalar(smooth(clamp(Math.min(v, 1 - v) * 9))); if (!a.ok && v > 0.44 && v < 0.75) bad = true;
        }
        lampM.color.setHex(bad ? C.bad : C.good); lampM.emissive.copy(lampM.color);
      }
    },
    end() { for (const list of Object.values(on)) list.forEach((o) => { o.visible = false; }); },
  };
}
