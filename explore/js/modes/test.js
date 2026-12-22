// Test it: seven things to throw at the whole campus. Two of them beat our building, and it says so.
import { COUNTS } from '../models/frame.js';
import { tornado, quake, PLAN, columnHead, copLimit, warmestSink, versus, OTHER_SLAB_MM } from '../models/test.js';

/** A sky that can turn to dusk or storm behind the model, and goes back when the visitor leaves. */
export function sky(ctx, here) {
  const el = document.createElement('div'), dark = () => document.documentElement.dataset.theme === 'dark';
  const looks = { dusk: 'linear-gradient(#0b1c38,#274a78 55%,#d98a5b)', storm: 'linear-gradient(#46555c,#7d9093 55%,#c3c9b6)' };
  Object.assign(el.style, { position: 'fixed', inset: '0', opacity: '0', transition: 'opacity 1.2s' }); el.setAttribute('aria-hidden', 'true'); document.body.prepend(el);
  let state = '';
  const light = (e) => { if (ctx.world.renderer) ctx.world.renderer.toneMappingExposure = e; };
  here.leave(() => { el.remove(); light(1); ctx.world.setNight(dark()); });
  return { set(k, look = 'dusk') { const s = k ? look : ''; if (s === state) return; state = s; if (k) el.style.background = looks[look]; el.style.opacity = k ? '1' : '0'; ctx.world.setNight(dark() || s === 'dusk'); light(s === 'storm' ? 0.72 : 1); } };
}

/**
 * A camera flight for wide scenes. `width` is how many metres to show across the part of the screen no panel covers, as
 * [on a wide view, on a tall one]. Without it, `pos` is used as given, and moved back a little on a phone.
 */
export function framer(ctx, here) {
  const { world } = ctx, { camera: c, controls: o } = world, was = o.maxDistance; o.maxDistance = 900; here.leave(() => { o.maxDistance = was; });
  return ({ pos, target, width, fov = 30, ...more }) => {
    // Ask the stage how far it will step back by itself, then ask for what is missing.
    const p = c.position.clone(), t = o.target.clone(), f = c.fov; world.flyTo({ pos: [0, 0, 1], target: [0, 0, 0], time: 0 }); const own = c.position.length() || 1; c.position.copy(p); o.target.copy(t); c.fov = f;
    const small = innerWidth <= 760, clear = (small ? innerWidth : innerWidth - 420) / innerHeight; // shape of the clear part, against the full height
    let k = Math.max(1, (small ? 1.04 / clear : 1) / own);
    if (width) k = width[small || clear < 0.85 ? 1 : 0] / (Math.min(clear, 1.25) * 2 * Math.tan((fov * Math.PI) / 360)) / Math.hypot(...pos.map((x, i) => x - target[i])) / own;
    return world.flyTo({ fov, ...more, pos: pos.map((x, i) => target[i] + (x - target[i]) * k), target });
  };
}

/** Links to the sums behind both buildings, used here and in Side by side. */
export const sources = (F, ui) => ui.note(`The sums are in ${['funi-frame', 'funi-floors'].map((n) => `[${n}/verify.py](https://github.com/aska-physical/${n}/blob/${F.commits[`aska-physical/${n}`]}/verify.py)`).join(' and ')}, and the plant is worked through in [optifab/docs/MODEL.md](https://github.com/aska-physical/optifab/blob/main/docs/MODEL.md).`);

const css = `
.ts-grid{display:grid;grid-template-columns:1fr 1fr;gap:7px}
.ts-grid .btn{justify-content:flex-start;text-align:left;min-height:54px;padding:4px 10px;background:var(--paper);border-color:transparent;box-shadow:0 1px 3px #10222b30;font-size:15.5px;position:relative}
.ts-grid .btn:first-child{grid-column:1/-1}
.ts-grid .btn.first{background:var(--act);color:var(--act-ink);font-size:18px}
.ts-grid .btn:hover{background:var(--hivis);color:#10222b}
.ts-grid .btn[aria-pressed=true]{border-color:var(--act)}
.ts-grid .btn em{margin-left:auto;flex:none;font:600 13px/1.2 var(--cond);padding:2px 6px;border-radius:5px;background:var(--ok-bg);color:var(--ok)}
.ts-grid .btn em.lost{background:var(--bad-bg);color:var(--bad)}
.ts-out{display:grid;gap:12px}
.ts-out .side{display:block;font-size:14px;font-weight:600;color:var(--ink-2);margin-bottom:3px}
.ts-out details{font-size:15px;line-height:1.45}.ts-out summary{cursor:pointer;font-weight:600}.ts-out details>*+*{margin-top:8px}`;

const HOME = { pos: [84, 36, 112], target: [2, 3, 0] };
let live = null;

export default {
  id: 'test', name: 'Test it', hook: 'Throw a tornado, an earthquake or a power cut at the whole building',
  enter(here, ctx) {
    const { world, ui, facts, sound, store, calm } = ctx, { h, fmt } = ui;
    live ??= make(ctx); const L = live, E = results(facts, ui); world.scene.add(L.group); L.group.visible = true;
    const air = sky(ctx, here), fly = framer(ctx, here), log = store.get('test', {});
    let id = null, T = 0, ended = false, tags = [];
    const el = ctx.sheet({ title: 'Throw something at it', lede: 'Pick a bad day and watch. Two of these beat our building. The earthquake does too, once you count everything the building carries.' });
    const box = h('div.try'), grid = h('div.ts-grid'), score = h('p.note', { role: 'status' }), out = h('div.ts-out', { hidden: true }), tidy = ui.button('Clear up', () => clear(true), { kind: 'quiet' }), btn = {};
    for (const [k, e] of Object.entries(E)) grid.append((btn[k] = ui.button(e.name, () => play(k), { icon: e.icon })));
    box.append(h('style', css), grid, score, out); el.append(box, ui.note('Each scene is a picture of a sum. Nothing has been tested on a real building. The ordinary building is a plain reference in the same sums, simpler than anyone would build. [Side by side](#compare) says how.'));

    function mark() {
      const won = (k) => E[k].wins && log[k] !== 2, ks = Object.keys(E).filter((k) => log[k]), lost = ks.filter((k) => !won(k)).length; // 2: ours went over the limit once more was counted
      for (const k in btn) { btn[k].querySelector('em')?.remove(); if (log[k]) btn[k].append(h(`em${won(k) ? '' : '.lost'}`, won(k) ? E[k].chip ?? 'held' : 'lost')); btn[k].setAttribute('aria-pressed', String(k === id)); }
      btn.tornado.classList.toggle('first', !ks.length && !id);
      score.textContent = ks.length ? `${ks.length} of ${Object.keys(E).length} tried. The building held ${ks.length - lost} and lost ${lost}.` : 'Nothing tried yet. Start with the tornado.';
    }
    function clear(back) {
      if (id) L.ev[id].end?.(); L.reset(); tags.forEach((t) => t.remove()); tags = []; id = null; T = 0; ended = false; out.hidden = true;
      if (back) { air.set(0); ctx.building.isolate(); ctx.open(0); fly({ ...HOME, time: 1.2 }); mark(); }
    }
    function play(k) {
      clear(false); id = k; const e = L.ev[k]; mark();
      ctx.building.isolate(e.isolate ?? {}); ctx.open(e.open ?? 0); air.set(e.sky ? 1 : 0, e.sky);
      if (calm) ctx.building.setOpen(e.open ?? 0); fly({ time: 1.3, ...e.view });
      e.begin?.(); T = calm ? e.secs * (e.still ?? 1) - 0.001 : -0.6;
      out.hidden = false; out.replaceChildren(h('p', E[k].watch)); reveal();
    }
    const reveal = () => { if (innerWidth <= 760) out.scrollIntoView({ block: 'start', behavior: calm ? 'auto' : 'smooth' }); };
    function finish() {
      const e = E[id]; ended = true; const tally = (n) => { log[id] = n; store.set('test', log); mark(); }; tally(1);
      const go = ctx.stations.some((s) => s.id === e.go[0]);
      const said = ui.verdict('', 'idle').say(e.ours[0], e.ours[2], e.ours[1]), theirs = ui.verdict('', 'idle').say(e.other[0], e.other[2], e.other[1]), plot = e.plot?.(), side = (who, v) => h('div', h('span.side', who), v), scene = L.ev[id];
      /** Swap the first label in the scene. */
      const relabel = (text, cls) => { tags[0]?.remove(); tags[0] = world.tag(text, scene.tags[0][1].clone(), { cls: `tag ${cls}`, prio: 2 }); };
      out.replaceChildren(side('Our building', said), ...(e.more?.({ said, theirs, plot, scene, relabel, tally }) ?? []), side('The ordinary way', theirs), ...[plot, e.scale && ui.note(e.scale)].filter(Boolean), h('div.row', go && ui.button(e.go[1], () => ctx.go(e.go[0])), tidy), h('details', h('summary', 'The sums'), ...e.sums.map((x) => (x[0] === '=' ? ui.formula(x.slice(1)) : h('p', ui.rich(x)))), sources(facts, ui)));
      L.ev[id].tags?.forEach(([text, at, cls]) => tags.push(world.tag(text, at.clone(), { cls: `tag ${cls ?? ''}`, prio: 2 })));
      reveal(); sound.play(e.wins ? 'chime' : 'no');
    }
    here.leave(() => { if (id) L.ev[id].end?.(); L.reset(); tags.forEach((t) => t.remove()); L.group.visible = false; });
    here.every((dt, t) => {
      if (!id) return; const e = L.ev[id], was = T;
      if (!ended) T += dt; const u = Math.min(1, Math.max(0, T / e.secs));
      e.run(u, dt, t); if (T >= 0) for (const [at, k] of e.sound ?? []) if (was / e.secs < at && u >= at && !calm) sound.play(k);
      if (!ended && (T >= e.secs || calm)) finish();
    });
    mark(); fly({ ...HOME, time: 1.6 });
  },
  exit() {},
};

// ------------------------------------------------------------------ the results, from the facts
function results(F, ui) {
  const { fmt } = ui, t = tornado(F), q = quake(F), c = columnHead(F), v = versus(F), pct = (x) => `${fmt(x * 100)}%`;
  const f4 = F.frame.domain_4_top_down_seismic_cellular_frame, f5 = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, eis = F.floors.embodied_carbon_and_eis_leak_twin, tb = F.campus.plant.thermal_budget;
  const heavy = (r) => `An ordinary heavy frame without bracing leans ${fmt(r.other, 1)}%, ${fmt(r.other / r.limit, 1)} times the limit. It is heavier, so the push on it is bigger: ${fmt(r.otherPush)} kN against ${fmt(r.push)} kN. Bracing would cut the lean, and a real one would have it. Our sums have no figure for that.`;
  return {
    tornado: { name: 'Tornado', icon: 'roof', wins: true, chip: 'roof held', go: ['roof', 'See how the roof holds'], watch: 'Fast air over a roof sucks it upwards. The orange arrows are the pull. The green rods hold it down.',
      ours: ['ok', 'Roof held', `In an EF-2 tornado, with gusts of about 180 to 220 km/h, each roof strip is pulled up with ${fmt(t.factored)}\u00a0kN. The tie-downs are designed for ${fmt(t.hold)} kN, so ${pct(t.share)} is used. This checks the roof only. Glass, walls and flying debris are not worked out.`],
      other: ['bad', 'Weight is not enough', `A gravel-weighted roof relies on being heavy. At this wind each strip still has ${fmt(t.ballastNet)} kN of lift that its weight does not cancel, so it needs tie-downs as well.`],
      plot: () => ui.bars({ title: 'One roof strip, 24 m by 3 m', max: 900, rows: [{ name: 'Wind pulling up', value: t.factored, text: `${fmt(t.factored)} kN`, kind: 'hot' }, { name: 'Tie-downs holding', value: t.hold, text: `${fmt(t.hold)} kN`, kind: 'ours' }] }),
      sums: [`=net uplift = (suction − 0.9 × own weight) × 24 m × 3 m\n${fmt(t.net)} kN = (${fmt(t.suction_kPa, 1)} − 0.9 × 2.15 kPa) × 72 m²`, `=share used = 1.5 × ${fmt(t.net)} ÷ ${fmt(t.hold)} = ${fmt(t.share, 2)}`, 'The suction of 6.2 kPa is a stated value for an EF-2 tornado, and the pull is multiplied by 1.5 for safety. The ordinary roof uses the same sum, with 460 kg/m² of roof and ballast and no ties. The tie-down strength is a stated design value, not one worked out from a drawing.'] },
    quake: { name: 'Earthquake', icon: 'frame', wins: true, go: ['frame', 'See how the frame copes'], watch: 'Both frames get the same earthquake. Ours is the building. The red outline is an ordinary frame with no bracing.', scale: 'Leaning is drawn 12 times larger than the sum gives. The red outline keeps to our first sum.',
      ours: ['ok', 'Leans, and comes back', `By our first sum each storey leans ${fmt(q.ours, 2)}% of its height, about ${fmt(q.lean_mm)} mm. The limit for a building that must keep working is ${fmt(q.limit)}%. That sum leaves things out. Add them here.`],
      more({ said, theirs, plot, scene, relabel, tally }) {
        const count = {}, on = (label, key) => ui.toggle({ label, onChange: (v) => {
          for (const k of Object.keys(COUNTS[key])) if (v) count[k] = COUNTS[key][k]; else delete count[k];
          const now = quake(F, count), { ours } = now, over = ours > q.limit; scene.again(ours, over); tally(over ? 2 : 1); relabel(over ? 'Ours, bent too far' : 'Ours is back upright', over ? 'bad' : 'ok');
          plot.set('Ours', ours, `${fmt(ours, 2)}%`); plot.set('Ordinary, no bracing', now.other, `${fmt(now.other, 2)}%`); theirs.say('bad', heavy(now), 'Leans too far'); if (over) said.say('bad', `Counted this way each storey leans ${fmt(ours, 2)}%, past the limit of ${fmt(q.limit)}%. The frame needs to be stiffer, or lighter.`, 'This one beats us'); else said.say('ok', `Counted this way each storey leans ${fmt(ours, 2)}% of its height. The limit is ${fmt(q.limit)}%.`, 'Still inside');
        } });
        return [ui.row(on('Every rack, not a quarter', 'racks'), on('Services hung from the roof', 'roof'), on('The stricter reading of the code', 'strict'))];
      },
      other: ['bad', 'Leans too far', heavy(q)],
      plot: () => ui.bars({ title: 'Lean of one storey, share of its height', max: 10.5, limit: { value: q.limit, text: 'Limit 1%' }, rows: [{ name: 'Ours', value: q.ours, text: `${fmt(q.ours, 2)}%`, kind: 'ours' }, { name: 'Ordinary, no bracing', value: q.other, text: `${fmt(q.other, 2)}%` }] }),
      sums: ['=push at the base = (1.20 ÷ R) × (structure + roof plant + a quarter of the racks) × g\nR = 5.0 for ours, 4.5 for the ordinary frame', `=lean = 4 × push ÷ (1.5 × stiffness × storey height)`, 'The 1.5 is for a building that must keep working. The source never says whether its 1.20 already includes it. If not, the push is 1.5 times larger. That is the stricter reading.', `The services hung from the roof are 4.0 kPa, about ${fmt(Math.round((4 * PLAN) / 9.80665 / 10) * 10)} tonnes.`, `Ours is ${fmt(f4.structural_dead_mass_reduction_pct)}% lighter, and the push follows the weight. The back-and-forth movement is drawn. The sum gives the largest lean only.`] },
    power: { name: 'Power cut', icon: 'store', wins: true, go: ['store', 'See the cold battery'], watch: 'The cooling plant stops. Batteries keep the servers running. Three tanks of cold salt start to melt.',
      ours: ['ok', 'Still cool', `The salt soaks up the heat of every server for ${fmt(v.cold.ours)} minutes. That gives the generators time to start and take over.`],
      other: ['bad', `Warm after ${fmt(v.cold.other, 2)} minutes`, `The same three tanks full of plain chilled water run out well before that. To last as long, water needs ${fmt(v.cold.otherTank)} m³ of tank instead of ${fmt(v.cold.oursTank)} m³.`],
      plot: () => ui.bars({ title: 'Minutes of cooling from the same tanks', max: 16, rows: [{ name: 'Melting salt', value: v.cold.ours, text: `${v.cold.ours} min`, kind: 'ours' }, { name: 'Plain water', value: v.cold.other, text: `${v.cold.other} min` }] }),
      sums: ['=time = store ÷ load\n15 min = 2,500 kWh ÷ 10,000 kW', `That counts heat from the servers only. With lights and other fixed loads it is ${tb.full_load_ride_through_min_with_fixed_heat_load} minutes. The moment the generators start is drawn, not worked out.`, `The water is allowed to warm by about 10 °C. If it could warm by 20 °C it would last about ${fmt(2 * v.cold.other, 1)} minutes.`] },
    heat: { name: 'Hot ground', icon: 'sinks', wins: false, go: ['sinks', 'See where the heat goes'], watch: 'Our plant puts its heat into the ground all year round. If that heat builds up, the ground gets warmer. Here it goes from 30 °C to 42 °C.',
      ours: ['bad', 'This one beats us', `At 42 °C the chiller can no longer work as designed. No machine of this kind could, above ${f5.T_recooling_max_for_design_cop_C} °C. The campus must slow down, or bring in ordinary chillers.`],
      other: ['ok', 'Not affected', `Electric chillers and cooling towers put their heat into the air, so warm ground does not trouble them. In our sums the price is ${fmt(v.power.other, 1)} MW of electricity and ${fmt(v.water.other)} litres of water on an average day. A real site would mostly pay one or the other.`],
      plot: () => ui.chart({ title: 'The most cooling physics allows, per unit of heat', x: { min: 25, max: 45, label: 'Temperature of the heat sink, °C', unit: '°C' }, y: { min: 0, max: 4, label: '', ticks: [0, 1, 2, 3, 4] }, limit: { y: f5.cop_ads_design, text: `Our chiller needs ${f5.cop_ads_design}` }, series: [{ name: 'Best possible', kind: 'hot', pts: Array.from({ length: 41 }, (_, i) => [25 + i / 2, copLimit(25 + i / 2)]) }] }).at(42),
      sums: ['=best COP = Tc ÷ (Ta − Tc) × (Th − Ta) ÷ Th\nTh = 58 °C drive water, Tc = 18 °C chilled water, Ta = heat sink, all in kelvin', `At 30 °C the limit is ${fmt(copLimit(30), 2)}. At 42 °C it is ${fmt(copLimit(42), 3)}, below the ${f5.cop_ads_design} the design needs. The two meet at ${fmt(warmestSink(f5.cop_ads_design), 2)} °C.`, `A real chiller does worse than this limit, so it gives up sooner. The 30 °C design temperature is a proposal that nobody has confirmed yet. The plant would send about ${fmt(F.campus.plant.pue_reproduction.annual_heat_to_aquifer_GWh_th)} GWh of heat a year into the ground, all one way. How fast that would warm it has not been worked out.`, 'The ordinary chillers move 3 units of heat for each unit of electricity. That is typical of the air-cooled kind, which use no water. Our source charges them with the water as well.'] },
    leak: { name: 'A leak', icon: 'leak', wins: true, chip: 'noticed', go: ['leak', 'See the floor feel it'], watch: 'A joint drips onto the upper floor, beside a cooling unit where nobody is looking. In the model, the rib under the puddle feels it.',
      ours: ['ok', 'The reading changes', `In the model, the reading from the wet rib shifts by ${fmt(eis.eis_50khz_coolant_leak_reactance_shift_pct)}%, and the weight of the racks does not move it. Nothing is connected to read it yet, and it only works where the water gets into a rib. A puddle on top, as drawn here, may not do that in time.`],
      other: ['warn', 'Someone has to find it', 'An ordinary slab cannot tell wet from dry. It needs separate leak cables or trays, laid where a leak is expected. Our sums have no figure for how well those do.'],
      sums: ['The rib is part of a small electric circuit. Water changes how it stores charge, which shows up at 50 kHz as a change in reactance.', 'The rib also holds carbon and steel strips. They carry current far better than damp concrete, and could short it and hide the change. That is untested.', 'The path to the control room is drawn. In the design the reading goes there.'] },
    fill: { name: 'Fill it with racks', icon: 'racks', wins: true, go: ['collar', 'See the column collar'], watch: 'Racks go in everywhere, up to the full design load. In front stands one plain column under a plain flat slab, with the same load on it.',
      ours: ['ok', 'The floor holds', `With 15 kPa everywhere, like a family car on every square metre, each column head carries ${fmt(c.load)} kN. The collar holds ${fmt(c.hold)} kN. It is ${pct(c.ours)} used, the tightest part of the whole building.`],
      other: ['bad', 'A plain slab punches through', `This is a ${OTHER_SLAB_MM} mm slab with no thickening at the column, which nobody would use here. It gets ${fmt(c.otherLoad)} kN and holds ${fmt(c.otherHold)} kN. Real ones have a wide head on each column, or steel studs.`],
      plot: () => ui.bars({ title: 'Load on one column head, share of its strength', max: 3, limit: { value: 1, text: 'Limit 100%' }, rows: [{ name: 'Ours, with a collar', value: c.ours, text: pct(c.ours), kind: 'ours' }, { name: 'Flat slab, no collar', value: c.other, text: pct(c.other) }] }),
      sums: [`=share used = load on the head ÷ strength\n${fmt(c.ours, 3)} = ${fmt(c.load)} ÷ ${fmt(c.hold)}`, 'This is punching shear to ACI 318-19 with an even load. The next button changes one thing about it.', 'The solid concrete round each column head is assumed. It has not been designed.'] },
    side: { name: 'Racks on one side', icon: 'collar', wins: false, go: ['collar', 'See the column collar'], watch: 'The same racks, all on the left of one row of columns. Watch the collar.',
      ours: ['bad', 'This one beats us', `An uneven load twists the column head as well as pressing on it. The collar goes to ${pct(c.oneSide)} of its strength and fails. For now, both sides of a row of columns have to be loaded together.`],
      other: ['bad', 'Fails before this', `The plain flat slab is already at ${pct(c.other)} with an even load, so we have not run it with an uneven one.`],
      plot: () => ui.bars({ title: 'Our collar, share of its strength', max: 1.3, limit: { value: 1, text: 'Limit 100%' }, rows: [{ name: 'Racks spread evenly', value: c.ours, text: pct(c.ours), kind: 'ours' }, { name: 'Racks on one side', value: c.oneSide, text: pct(c.oneSide), kind: 'hot' }] }),
      sums: [`=share used = stress ÷ strength\n${fmt(c.oneSide, 3)} = ${fmt(c.stress, 2)} ÷ ${fmt(c.stressHold, 2)} MPa`, `The twist is ${fmt(c.twist)} kNm. The fix is a larger column head, or a frame that takes the twist. This was found after the first version of the design.`] },
  };
}

// ---------------------------------------------------------------------------------- the scenes
function make(ctx) {
  const { world, building: B, kit, facts } = ctx;
  const { THREE, V, mat, own, box, cyl, ball, group, many, arrow, flow, puffs, clamp, lerp, smooth, heat } = kit;
  const g = group(), parts = B.parts, DIM = B.DIM, d = new THREE.Object3D(), c = new THREE.Color(), Y = V(0, 1, 0);
  const win = (u, a, b) => clamp((u - a) / (b - a)), rnd = (i) => { const x = Math.sin(i * 127.1 + 311.7) * 43758.5; return x - Math.floor(x); };
  const struts = (pairs, m, r) => many(new THREE.BoxGeometry(1, 1, 1), m, pairs.length, (i, o) => { const a = V(...pairs[i][0]), b = V(...pairs[i][1]).sub(a); o.position.copy(a).addScaledVector(b, 0.5); o.scale.set(r, b.length(), r); o.quaternion.setFromUnitVectors(Y, b.normalize()); });
  const scene = (...k) => { const o = group(...k); o.visible = false; g.add(o); return o; };
  const floorY = () => parts.floor1.g.position.y + DIM.level1; // top of the upper floor, wherever the lid is
  const ev = {}, head = columnHead(facts);

  // ================================================================== tornado
  {
    const s = scene(), H = 64, R = 40, N = 30;
    const cv = document.createElement('canvas'); cv.width = 512; cv.height = 256; const x2 = cv.getContext('2d');
    for (let i = 0; i < 420; i++) { const y = rnd(i) * 256, x = rnd(i + 900) * 512, w = 40 + rnd(i + 50) * 210, k = rnd(i + 77); x2.strokeStyle = `rgba(${k > 0.55 ? '232,236,232' : '92,102,106'},${0.12 + rnd(i + 5) * 0.4})`; x2.lineWidth = 1 + rnd(i + 3) * 5; for (const o of [0, -512]) { x2.beginPath(); x2.moveTo(x + o, y); x2.bezierCurveTo(x + o + w * 0.3, y - 5, x + o + w * 0.6, y - 9, x + o + w, y - 16); x2.stroke(); } }
    const layers = [0.62, 0.84, 1].map((k, l) => {
      const tex = new THREE.CanvasTexture(cv); tex.wrapS = tex.wrapT = THREE.RepeatWrapping; tex.repeat.set(2, 1.5 + l * 0.5); tex.colorSpace = THREE.SRGBColorSpace;
      const geo = new THREE.CylinderGeometry(1, 1, 1, R, N, true), m = own([0x6d777a, 0x97a1a2, 0xc3cac8][l], { map: tex, opacity: [0.95, 0.75, 0.5][l], side: THREE.DoubleSide, roughness: 1 }), o = new THREE.Mesh(geo, m);
      o.frustumCulled = false; o.renderOrder = 3 + l; s.add(o); return { o, tex, k, geo };
    });
    const radius = (h) => 1.7 + 3.2 * h + 15 * h ** 3.2, bend = (h, t) => [Math.sin(h * 2.6 + t * 1.3) * 4.4 * h + h * h * -9, Math.cos(h * 2.1 + t * 1.05) * 3.2 * h];
    const cloud = many(new THREE.IcosahedronGeometry(1, 2), own(0x5d6a70, { roughness: 1 }), 46, () => {}); cloud.castShadow = false; cloud.frustumCulled = false; s.add(cloud);
    const bits = many(new THREE.BoxGeometry(1, 0.12, 0.35), own(0xffffff), 170, () => {}); bits.castShadow = false; bits.frustumCulled = false; const bc = [0x5b9a4a, 0x8a6a48, 0x9aa5ab, 0xc98d55, 0x3d5c34]; for (let i = 0; i < 170; i++) bits.setColorAt(i, c.setHex(bc[i % 5])); s.add(bits);
    const dust = many(new THREE.IcosahedronGeometry(1, 1), own(0xc9ab85, { opacity: 0.34, roughness: 1 }), 60, () => {}); dust.frustumCulled = false; s.add(dust);
    const lifts = Array.from({ length: 12 }, (_, i) => { const a = arrow([0, 0, 0], [0, 1, 0], 'hot', 0.32); a.at = V(i % 2 ? 12.5 : -12.5, DIM.roofBase + 1.7, -20 + Math.floor(i / 2) * 8); s.add(a); return a; });
    const tieM = own('good', { glow: 0.6 }), ties = many(new THREE.CylinderGeometry(0.13, 0.13, 10.9, 10), tieM, 15, (i, o) => o.position.set([-24.7, 0.5, 24.7][i % 3], 5.45, DIM.grid[Math.floor(i / 3)])); s.add(ties);
    const way = new THREE.CatmullRomCurve3([V(-92, 0, -34), V(-48, 0, -12), V(-14, 0, 2), V(10, 0, 0), V(34, 0, -18), V(78, 0, -58)]);
    ev.tornado = { secs: 8.5, still: 0.52, sky: 'storm', view: { pos: [70, 13, 122], target: [-6, 21, 0], fov: 34 }, isolate: { ghost: ['wallFront', 'wallRight'], hide: ['people', 'control'] },
      begin() { s.visible = true; }, end() { s.visible = false; }, sound: [[0.02, 'whoosh'], [0.2, 'whoosh'], [0.35, 'whoosh'], [0.48, 'whoosh'], [0.62, 'whoosh'], [0.8, 'whoosh']],
      tags: [['Wind pulls up', V(-12.5, 19.6, 4), 'hot'], ['Tie-downs hold', V(24.7, 6, 18), 'ok']],
      run(u, dt, t) {
        const p = way.getPoint(u < 0.35 ? smooth(u / 0.35) * 0.44 : u < 0.7 ? lerp(0.44, 0.6, (u - 0.35) / 0.35) : lerp(0.6, 0.86, smooth((u - 0.7) / 0.3))), up = smooth(win(u, 0, 0.12));
        for (const { o, tex, k, geo } of layers) {
          tex.offset.x -= dt * (1.5 - k * 0.7); tex.offset.y -= dt * 0.12; const a = geo.attributes.position;
          for (let j = 0, i = 0; j <= N; j++) { const h = 1 - j / N, [bx, bz] = bend(h, t), r = radius(h) * k; for (let q = 0; q <= R; q++, i++) { const an = (q / R) * 6.2832, w = r * (1 + 0.06 * Math.sin(an * 3 + h * 9 - t * 6)); a.setXYZ(i, bx + Math.sin(an) * w, h * H, bz + Math.cos(an) * w); } }
          a.needsUpdate = true; o.position.set(p.x, (1 - up) * 50, p.z); o.scale.set(1, 1, 1);
        }
        const [tx, tz] = bend(1, t);
        for (let i = 0; i < 46; i++) { const a = i * 2.4 + t * (0.5 + 0.2 * rnd(i)), r = 9 + 30 * Math.sqrt(rnd(i + 20)); d.position.set(p.x + tx + Math.cos(a) * r, H - 1 + 6 * rnd(i + 8), p.z + tz + Math.sin(a) * r); d.rotation.set(0, a, 0); d.scale.set(8 + 5 * rnd(i), 3.4 + 2 * rnd(i + 2), 8); d.updateMatrix(); cloud.setMatrixAt(i, d.matrix); } cloud.instanceMatrix.needsUpdate = true;
        for (let i = 0; i < 170; i++) { const h = ((rnd(i) + t * (0.05 + 0.08 * rnd(i + 4))) % 1) * 0.62, [bx, bz] = bend(h, t), a = i * 2.4 + t * (5.5 - 3 * h), r = radius(h) * (1.15 + rnd(i + 9) * 1.3) + 2 * rnd(i + 6); d.position.set(p.x + bx + Math.cos(a) * r, 0.6 + h * H, p.z + bz + Math.sin(a) * r); d.rotation.set(t * 3 + i, i + t * 4, i); d.scale.setScalar(up * (0.5 + rnd(i + 1) * 1.1)); d.updateMatrix(); bits.setMatrixAt(i, d.matrix); } bits.instanceMatrix.needsUpdate = true;
        for (let i = 0; i < 60; i++) { const a = i * 2.4 + t * 2.6, q = (rnd(i) + t * 0.3) % 1, r = 2.5 + q * 11; const over = Math.abs(p.x + Math.cos(a) * r) < 25 && Math.abs(p.z + Math.sin(a) * r) < 25; d.position.set(p.x + Math.cos(a) * r, (over ? 12.6 : 0.4) + q * 2, p.z + Math.sin(a) * r); d.rotation.set(0, a, 0); d.scale.setScalar(up * Math.sin(Math.PI * q) * (1.3 + 1.5 * rnd(i + 3))); d.updateMatrix(); dust.setMatrixAt(i, d.matrix); } dust.instanceMatrix.needsUpdate = true;
        lifts.forEach((a) => { const near = Math.exp(-(((a.at.x - p.x) / 24) ** 2 + ((a.at.z - p.z) / 24) ** 2)), k = u >= 0.999 ? 0.75 : near * win(u, 0.12, 0.3); a.visible = k > 0.06; if (a.visible) a.set(a.at, V(a.at.x, a.at.y + 1 + 6 * k * (1 + 0.08 * Math.sin(t * 20 + a.at.z)), a.at.z)); });
        tieM.emissiveIntensity = 0.3 + 0.7 * win(u, 0.2, 0.4);
      } };
  }

  // ================================================================ earthquake
  const shaken = ['slab', 'columns0', 'collars', 'floor1', 'racks0', 'racks1', 'power0', 'power1', 'pipes0', 'pipes1', 'ducts0', 'ducts1', 'columns1', 'control', 'wallFront', 'wallRight', 'wallBack', 'wallLeft', 'roof'], loose = ['chiller', 'pcm', 'basalt', 'plinths', 'yardpipes', 'fab', 'substation', 'trees', 'people', 'truck', 'site', 'soil', 'piles', 'wells'];
  const shear = new THREE.Matrix4();
  function shake(names, gx, gy, lean) { shear.set(1, lean, 0, gx, 0, 1, 0, gy, 0, 0, 1, 0, 0, 0, 0, 1); for (const n of names) { const o = parts[n].g; o.matrixAutoUpdate = false; o.updateMatrix(); o.matrix.premultiply(shear); o.matrixWorldNeedsUpdate = true; } }
  const still = () => { for (const n of [...shaken, ...loose]) { const o = parts[n].g; o.matrixAutoUpdate = true; o.updateMatrix(); } };
  {
    const q = quake(facts), red = own('bad', { glow: 0.25 }), X = [-25.5, 0, 25.5], Z = [-25.5, 25.5], lv = [6, 12, 14.4], L = [];
    for (const z of Z) { for (const x of X) L.push([[x, 0, z], [x, 14.4, z]]); for (const y of lv) L.push([[-25.5, y, z], [25.5, y, z]]); } for (const x of X) for (const y of lv) L.push([[x, y, -25.5], [x, y, 25.5]]);
    const frame = struts(L, red, 0.34); frame.matrixAutoUpdate = false;
    const rings = Array.from({ length: 4 }, () => { const o = new THREE.Mesh(new THREE.TorusGeometry(1, 0.012, 6, 90).rotateX(Math.PI / 2), own(0x8a5a35, { opacity: 0.8 })); return o; });
    const dust = puffs(V(0, 0.2, 26), { n: 30, rise: 3.5, spread: 28, size: 1.5, color: 0xd9c3a0, opacity: 0.3, speed: 1.6 });
    const s = scene(frame, ...rings, dust); let lean = q.ours / 100, stuck = false, kick = 0;
    ev.quake = { secs: 7, view: { pos: [44, 21, 118], target: [3, 4.5, 0] }, isolate: { hide: ['trees'] }, begin() { s.visible = true; }, end() { s.visible = false; still(); lean = q.ours / 100; stuck = false; kick = 0; },
      /** Shake once more with a new lean, in percent. Past the limit ours stays bent, like the other one. */
      again(pct, over) { lean = pct / 100; stuck = over; kick = ctx.calm ? 0 : 2.8; },
      sound: [[0.02, 'thud'], [0.1, 'thud'], [0.18, 'crack'], [0.28, 'thud'], [0.38, 'thud'], [0.5, 'crack'], [0.62, 'thud']],
      tags: [['Ours is back upright', V(-12, 13.4, 25), 'ok'], ['Ordinary frame, bent too far', V(33, 15.6, 25.5), 'bad']],
      run(u, dt, t) {
        kick = Math.max(0, kick - dt); const env = Math.max(smooth(win(u, 0.02, 0.18)) * (1 - smooth(win(u, 0.72, 0.95))), smooth(kick / 1.2)), w = 7.6, now = lean * 12, gx = env * (0.55 * Math.sin(t * w) + 0.25 * Math.sin(t * 17)), gy = env * 0.14 * Math.sin(t * 23);
        shake(loose, gx, gy, 0); shake(shaken, gx, gy, now * (stuck ? lerp(Math.sin(t * w - 0.9), 1, 1 - env) : env * Math.sin(t * w - 0.9)));
        const bent = (q.other / 100) * 12, k = lerp(env * Math.sin(t * w - 1.3), 1, smooth(win(u, 0.66, 0.9)));
        shear.set(1, bent * k, 0, gx, 0, 1, 0, gy, 0, 0, 1, 0, 0, 0, 0, 1); frame.matrix.copy(shear); frame.matrixWorldNeedsUpdate = true;
        rings.forEach((r, i) => { const e = (t * 0.55 + i / 4) % 1; r.visible = env > 0.05; r.position.set(-40, 0.12, 40); r.scale.set(4 + e * 95, 30, 4 + e * 95); r.material.opacity = 0.7 * (1 - e) * env; });
        dust.amount = env; dust.tick(dt);
      } };
  }

  // ================================================================= power cut
  {
    const on = own(0xffe6ae, { basic: true }), pool = own(0xffd98a, { opacity: 0.3, basic: true }), at = [[-28, 31], [-10, 31], [8, 31], [26, 31], [30, -16], [44, 22], [56, 4], [-30, 6]];
    const lamps = group(many(new THREE.CylinderGeometry(0.08, 0.12, 6.4, 8), 'steel', 8, (i, o) => o.position.set(at[i][0], 3.2, at[i][1])), many(new THREE.BoxGeometry(1.5, 0.18, 0.5), on, 8, (i, o) => o.position.set(at[i][0], 6.45, at[i][1])), many(new THREE.CircleGeometry(5.5, 32).rotateX(-Math.PI / 2), pool, 8, (i, o) => o.position.set(at[i][0], 0.05 + i * 0.002, at[i][1])));
    const ice = [], tanks = group(); for (let i = 0; i < 3; i++) { const z = 4.9 + i * 4.1, cold = cyl(1.5, 3.2, own('cold', { glow: 0.35 }), 36, 0.3, z, 1.5, 32), hot = cyl(1.5, 3.2, own('hot', { glow: 0.45 }), 36, 0.3, z, 1.5, 32); ice.push([cold, hot]); tanks.add(cold, hot, cyl(1.7, 3.4, own('glass', { opacity: 0.25, roughness: 0.1 }), 36, 0.25, z, 1.7, 32), cyl(1.75, 0.25, 'concrete', 36, 0, z, 1.75, 32), cyl(1.75, 0.15, 'steel', 36, 3.65, z, 1.75, 32)); }
    const sparks = many(new THREE.OctahedronGeometry(0.35), own(0xfff3a0, { basic: true }), 26, () => {}); sparks.frustumCulled = false;
    const run = flow(B.flows.yard.toStore, { color: 'cold', size: 0.36, gap: 1.7, speed: -6 }), run2 = flow(B.flows.yard.coldBack, { color: 'cold', size: 0.38, gap: 1.7, speed: 6 });
    const smoke = [9.2, 14.4].map((z) => puffs(V(50, 4.3, z), { n: 16, rise: 7, spread: 1.4, size: 0.7, color: 0xd9dde0, opacity: 0.4 })), dial = kit.sign('0:00', { w: 7, h: 2.4, bg: '#10222b', ink: '#ffd21f', size: 0.8 }); dial.position.set(31, 7.4, 15); dial.rotation.y = 0.82; Object.assign(dial.material, { emissiveMap: dial.material.map, emissiveIntensity: 0.9 }); dial.material.emissive.setHex(0xffffff);
    const post = box(0.2, 6.2, 0.2, 'steel', 31, 0, 14.9), s = scene(lamps, tanks, sparks, run, run2, ...smoke, dial, post), glass = mat('glass', { opacity: 0.35, roughness: 0.1 }), strip = parts.floor1.g.children.find((o) => o.isInstancedMesh && o.material.emissiveIntensity && o.material.emissive.getHex())?.material, hall = [parts.lights0, parts.lights1].filter(Boolean);
    let shown = '', was = 0.6;
    ev.power = { secs: 8, sky: 'dusk', open: 0.5, view: { pos: [84, 25, 78], target: [17, 7, 6] }, isolate: { hide: ['pcm', 'trees'] }, begin() { s.visible = true; was = strip?.emissiveIntensity; }, end() { s.visible = false; const n = world.isNight(); glass.emissiveIntensity = n ? 0.5 : 0; if (strip) strip.emissiveIntensity = was; B.rackMats.face.emissiveIntensity = n ? 2.6 : 1.1; B.rackMats.side.emissive.setHex(0); },
      sound: [[0.16, 'clunk'], [0.18, 'alarm'], [0.44, 'no'], [0.86, 'clunk']],
      tags: [['Racks never stopped', V(5, 13, 16)], ['Salt has melted', V(36, 4.4, 13.5), 'hot'], ['Generators running', V(48, 7.5, 12), 'ok']],
      run(u, dt, t) {
        const cut = u > 0.16, back = u > 0.86, lit = !cut || (back && (u > 0.9 || Math.sin(t * 50) > 0)), m = 15 * win(u, 0.18, 0.86), k = 1 - m / 15;
        on.color.setHex(lit ? 0xffe6ae : 0x3a4148); pool.opacity = lit ? 0.3 : 0; glass.emissiveIntensity = lit ? 0.6 : 0; if (strip) strip.emissiveIntensity = lit ? 2 : 0; hall.forEach((p) => (p.g.visible = lit)); // with the lights out, the racks are all you see
        B.rackMats.face.emissiveIntensity = lit ? 2.6 : 5; B.rackMats.side.emissive.setHex(0x0d5f8f); B.rackMats.side.emissiveIntensity = lit ? 0 : 0.7;
        ice.forEach(([a, b]) => { a.scale.y = Math.max(k, 0.01); a.position.y = 0.3 + 1.6 * k; b.scale.y = Math.max(1 - k, 0.01); b.position.y = 0.3 + 3.2 * k + 1.6 * (1 - k); });
        const f = win(u, 0.15, 0.3); sparks.visible = f > 0 && f < 1; for (let i = 0; i < 26; i++) { const a = i * 2.4, r = f * (3 + 5 * rnd(i)); d.position.set(-37 + Math.cos(a) * r, 5 + f * 6 * rnd(i + 3) - 9 * f * f, -30 + Math.sin(a) * r); d.scale.setScalar(1 - f); d.updateMatrix(); sparks.setMatrixAt(i, d.matrix); } sparks.instanceMatrix.needsUpdate = true;
        run.amount = run2.amount = cut ? 1 : 0; run.tick(dt); run2.tick(dt); smoke.forEach((q) => { q.amount = back ? 1 : 0; q.tick(dt); });
        const txt = `${Math.floor(m)}:${String(Math.floor((m % 1) * 60)).padStart(2, '0')} min`; if (txt !== shown) { shown = txt; dial.text(txt); }
      } };
  }

  // ================================================================= hot ground
  {
    const y = (T) => 2.2 + (T - 25) * 0.62, P = [31, 19.5], fluid = own('cold', { glow: 0.35 }), tube = cyl(0.62, 1, fluid, P[0], 0, P[1], 0.62, 24), bulb = ball(1.25, fluid, P[0], 1.7, P[1]);
    const aquifer = parts.soil.g.children[3].material, blue = aquifer.color.clone(), side = B.rackMats.side;
    const run = [['fromWell', -1], ['toWell', 1]].map(([n]) => flow(B.flows.yard[n], { color: 'cool', size: 0.36, gap: 2, speed: 5 })), chill = flow(B.flows.yard.coldBack, { color: 'cold', size: 0.38, gap: 1.7, speed: 6 });
    const steam = puffs(V(36, 4, -6), { n: 22, rise: 8, spread: 3.4, size: 0.9, color: 0xffa27a, opacity: 0.38 });
    const s = scene(cyl(1.6, 0.4, 'concrete', P[0], 0, P[1]), tube, bulb, cyl(0.95, y(45) - 1.6, own('glass', { opacity: 0.28, roughness: 0.1 }), P[0], 1.8, P[1], 0.95, 28), cyl(1, 0.3, 'white', P[0], y(45) + 0.1, P[1], 1), many(new THREE.BoxGeometry(1, 0.09, 0.09), 'carbon', 21, (i, o) => { o.position.set(P[0] + 1.35, y(25 + i), P[1]); o.scale.x = i % 5 ? 0.5 : 1; }),
      ...[30, 35, 40].map((T) => { const q = kit.sign(`${T}`, { w: 1.7, h: 1.1, bg: '#ffffff', size: 0.85 }); q.position.set(P[0] + 2.9, y(T), P[1]); q.rotation.y = 0.5; return q; }), (() => { const o = new THREE.Mesh(new THREE.TorusGeometry(1.15, 0.13, 10, 36).rotateX(Math.PI / 2), own('bad', { glow: 0.5 })); o.position.set(P[0], y(41.46), P[1]); return o; })(), ...run, chill, steam);
    const LIMIT = facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling.T_recooling_max_for_design_cop_C;
    ev.heat = { secs: 8, open: 0.5, view: { pos: [118, 17, 96], target: [25, -9, 6] }, isolate: { hide: ['trees', 'people'] }, begin() { s.visible = true; }, end() { s.visible = false; aquifer.color.copy(blue); side.emissive.setHex(0); },
      sound: [[0.1, 'whoosh'], [0.5, 'whoosh'], [0.8, 'alarm']], tags: [[`Limit ${LIMIT} °C`, V(P[0] - 5.5, y(LIMIT) - 1, P[1]), 'bad'], ['Chiller stalls', V(36, 9, -6), 'bad'], ['The ground is too warm', V(40, -21.5, 46), 'hot'], ['Hall air warming', V(-12, 13.4, 16), 'hot']],
      run(u, dt) {
        const T = lerp(30, 42, smooth(win(u, 0.08, 0.8))), h = y(T) - 1.7, k = win(T, 30, 42), over = win(u, 0.8, 0.96);
        tube.scale.y = h; tube.position.y = 1.7 + h / 2; heat(0.2 + 0.66 * k, fluid.color); fluid.emissive.copy(fluid.color);
        aquifer.color.copy(blue).lerp(c.setHex(0xe0662e), k * 0.95);
        run.forEach((f, i) => { f.color(heat(0.25 + 0.6 * k + i * 0.06, c).getHex()); f.tick(dt); });
        chill.amount = 1 - over; chill.speed = 6 * (1 - over); chill.color(c.setHex(0x1a86e0).lerp(new THREE.Color(0xff5a1f), over).getHex()); chill.tick(dt); steam.amount = over; steam.tick(dt); side.emissive.setHex(0xff3a10); side.emissiveIntensity = over * 0.5;
      } };
  }

  // ===================================================================== a leak
  {
    const floor = scene(), blue = own('cold', { roughness: 0.12, metalness: 0.2 }), pud = [[0, 0, 1], [0.75, 0.5, 0.66], [-0.6, 0.55, 0.6], [0.3, -0.75, 0.55], [-0.75, -0.4, 0.45]].map(([x, z, r]) => { const o = cyl(1, 0.03, blue, 14.4 + x * 1.35, 0.012, 3 + z * 0.8, 1, 36); o.userData.r = r * 1.45; o.castShadow = false; floor.add(o); return o; });
    const drops = many(new THREE.SphereGeometry(0.11, 10, 8), blue, 8, () => {}); drops.frustumCulled = false; const jet = pipeBit(); floor.add(drops, jet);
    function pipeBit() { return group(cyl(0.24, 0.34, 'steel', 14.4, 1.43, 4.3, 0.24, 14)); }
    const warmM = own('hot', { opacity: 0.55, glow: 0.5 }), pan = group(box(9, 0.03, 3, warmM, 13.5, 0.004, 3)), edge = struts([[[9, 0.05, 1.5], [18, 0.05, 1.5]], [[9, 0.05, 4.5], [18, 0.05, 4.5]], [[9, 0.05, 1.5], [9, 0.05, 4.5]], [[18, 0.05, 1.5], [18, 0.05, 4.5]]], own('hot', { glow: 0.7 }), 0.12);
    const pulse = flow([[13, 0.12, 3], [9, 0.12, 3], [9, 0.12, 17.6], [-13, 0.12, 17.6]], { color: 'hot', size: 0.2, gap: 1.5, speed: 11 }), lamp = ball(0.55, own('hot', { glow: 1 }), -13.4, 4, 17.6), post = cyl(0.07, 0.8, 'steel', -13.4, 3.3, 17.6);
    floor.add(pan, edge, pulse, lamp, post);
    ev.leak = { secs: 7, open: 0.62, view: { pos: [30, 44, 62], target: [0, 11, 7], fov: 30 }, isolate: { hide: ['people', 'roof', 'ducts1'] }, begin() { floor.visible = true; }, end() { floor.visible = false; }, sound: [[0.08, 'drip'], [0.16, 'drip'], [0.24, 'drip'], [0.32, 'drip'], [0.4, 'drip'], [0.5, 'alarm'], [0.75, 'alarm']],
      get tags() { const y0 = floorY(); return [['The leak', V(14.6, y0 + 2.2, 4.3), 'cold'], ['This rib feels it', V(17.2, y0 + 0.2, 2.2), 'hot'], ['Control room, not connected yet', V(-9.5, y0 + 5, 17.6)]]; },
      run(u, dt, t) {
        floor.position.y = floorY(); const w = Math.sqrt(win(u, 0.1, 0.95)), f = win(u, 0.42, 0.52);
        pud.forEach((o) => { const r = Math.max(o.userData.r * w, 0.001); o.scale.set(r, 1, r); });
        for (let i = 0; i < 8; i++) { const e = (t * 1.7 + i / 8) % 1; d.position.set(14.4 + 0.05 * Math.sin(i * 9), 1.45 - 1.42 * e * e, 4.15 - 0.5 * e); d.scale.setScalar(0.7 + 0.6 * e); d.updateMatrix(); drops.setMatrixAt(i, d.matrix); } drops.instanceMatrix.needsUpdate = true;
        pan.visible = edge.visible = f > 0; warmM.opacity = f * (0.36 + 0.16 * Math.sin(t * 6)); pulse.visible = u > 0.5; pulse.tick(dt); lamp.visible = post.visible = u > 0.62; lamp.scale.setScalar(1 + 0.18 * Math.sin(t * 9));
      } };
  }

  // ============================================================ racks, everywhere
  const rack = parts.racks0.g.children.find((o) => o.isInstancedMesh), taken = (k) => B.hall[k].spots.map(([x, z]) => [x + 0.6, z]);
  function spots(k) {
    const out = [], old = taken(k);
    for (let z = -23; z <= 23.1; z += 3.3) for (let x = -24 + 0.9; x < 19.6; x += 1.32) {
      if (old.some(([a, b]) => Math.abs(a - x) < 1.25 && Math.abs(b - z) < 1.3) || (x > 11 && x < 14.4 && [-13.5, -4.5, 4.5, 13.5].some((q) => Math.abs(q - z) < 1.4))) continue;
      if (DIM.grid.some((a) => Math.abs(a - x) < 0.85) && DIM.grid.some((b) => Math.abs(b - z) < 0.9)) continue;
      if (x < -16.8 && [-19, -14, -10.4, -4].some((q) => Math.abs(q - z) < 1.2)) continue; if (x < -19.4 && z > 2.4 && z < 10.1) continue; // cabinets, air unit if (k && x < -12.6 && z > 13.4) continue;
      out.push([x, z, k]);
    }
    return out;
  }
  const racksOf = (list) => { const o = new THREE.InstancedMesh(rack.geometry, rack.material, list.length); o.castShadow = o.receiveShadow = true; o.frustumCulled = false; return o; };
  function drop(o, list, u, from, w = 0.1) { list.forEach(([x, z, k], i) => { const e = win(u, list.r[i], list.r[i] + w), b = 1 - (1 - e) ** 2.4; d.position.set(x, 1.175 + (1 - b) * from + (k ? floorY() : 0), z); d.rotation.set(0, 0, 0); d.scale.setScalar(e > 0 ? 1 : 0); d.updateMatrix(); o.setMatrixAt(i, d.matrix); }); o.instanceMatrix.needsUpdate = true; }
  const heads = many(new THREE.BoxGeometry(0.86, 0.72, 0.86), own(0xffffff, { roughness: 0.5 }), 25, (i, o) => o.position.set(DIM.grid[Math.floor(i / 5)], DIM.storey - DIM.floorDepth - 0.3, DIM.grid[i % 5]));
  {
    const list = [...spots(0), ...spots(1)]; list.r = list.map(([x, z, k], i) => 0.04 + (k ? 0.3 : 0) + ((z + 23) / 46) * 0.26 + 0.06 * rnd(i)); const o = racksOf(list);
    // One ordinary column with a flat slab, standing in front
    const CX = 34, CZ = 30.5, slab = group(box(8, 0.3, 8, 'concreteDark', 0, 0), many(rack.geometry, rackGrey(), 12, (i, q) => q.position.set((i % 4 - 1.5) * 1.75, 1.5, (Math.floor(i / 4) - 1) * 2.4))), column = box(0.5, 5.4, 0.5, 'concrete', CX, 0, CZ), crumbs = many(new THREE.DodecahedronGeometry(0.28), 'concreteDark', 34, () => {}); crumbs.frustumCulled = false;
    function rackGrey() { return mat(0x3a4650); }
    const dust = puffs(V(CX, 0.6, CZ), { n: 26, rise: 4, spread: 6.5, size: 1.4, color: 0xcfcabd, opacity: 0.4, speed: 1.8 }), s = scene(o, slab, column, box(9, 0.3, 9, 'concrete', CX, 0, CZ), crumbs, dust);
    ev.fill = { secs: 7, open: 0.52, view: { pos: [40, 28, 110], target: [3.5, 7, 6] }, isolate: { hide: ['people', 'trees', 'truck'] }, begin() { s.visible = true; g.add(heads); heads.visible = true; }, end() { s.visible = false; heads.visible = false; },
      sound: [[0.06, 'clunk'], [0.16, 'thud'], [0.28, 'clunk'], [0.4, 'thud'], [0.52, 'clunk'], [0.64, 'thud'], [0.74, 'crack']],
      get tags() { return [['Full on both floors', V(-4, floorY() + 3, 23)], [`Column collars at ${Math.round(head.ours * 100)}%`, V(9, 5.6, 18), 'ok'], ['Ordinary flat slab', V(CX, 6.4, CZ), 'bad']]; },
      run(u, dt) {
        drop(o, list, u, 2.6); const k = win(u, 0.05, 0.7), f = win(u, 0.72, 0.8), y = 5.4 - f * f * 4.75;
        for (let i = 0; i < 25; i++) heads.setColorAt(i, c.setHex(0xb8894f).lerp(new THREE.Color(0xffb52e), k)); heads.instanceColor.needsUpdate = true;
        slab.position.set(CX, y, CZ); slab.rotation.z = f * 0.07; slab.children[1].visible = true; slab.children[1].count = Math.round(12 * win(u, 0.1, 0.62));
        crumbs.visible = f > 0; for (let i = 0; i < 34; i++) { const a = i * 2.4, e = win(u, 0.72, 0.9), r = 0.4 + e * (2 + 4.4 * rnd(i)); d.position.set(CX + Math.cos(a) * r, Math.max(0.35, 5.4 + 3 * e - 12 * e * e), CZ + Math.sin(a) * r); d.rotation.set(i, i * 2, e * 9); d.scale.setScalar(0.5 + rnd(i + 4)); d.updateMatrix(); crumbs.setMatrixAt(i, d.matrix); } crumbs.instanceMatrix.needsUpdate = true;
        dust.amount = f * (1 - win(u, 0.88, 0.98)); dust.tick(dt);
      } };
  }

  // ====================================================== racks on one side only
  {
    const list = []; for (let z = 23.2; z > -24; z -= 2.9) for (let x = -1.5; x > -9; x -= 1.32) list.push([x, z, 1]); list.r = list.map(([, z], i) => 0.05 + ((23.2 - z) / 47) * 0.4 + 0.05 * rnd(i)); const o = racksOf(list);
    const Z = 18, y0 = DIM.storey - DIM.floorDepth, hot = own('memory'), collar = box(0.9, 0.62, 0.9, hot, 0, y0 - 0.62, Z), cracks = [];
    for (let i = 0; i < 9; i++) { let a = (i / 9) * 6.283 + 0.2 * rnd(i), x = 0.42 * Math.cos(a), z = Z + 0.42 * Math.sin(a); for (let j = 0; j < 4; j++) { a += (rnd(i * 7 + j) - 0.5) * 0.9; const nx = x + Math.cos(a) * 0.55, nz = z + Math.sin(a) * 0.55; cracks.push([[x, y0 - 0.03, z], [nx, y0 - 0.03, nz], j]); x = nx; z = nz; } }
    const web = struts(cracks, own(0x2a0f0c, { roughness: 1 }), 0.05), legs = struts([[[0.27, y0 - 0.62, Z + 0.26], [0.1, y0 - 1.3, Z + 0.26]], [[0.1, y0 - 1.3, Z + 0.26], [0.2, y0 - 2, Z + 0.26]], [[-0.2, y0 - 0.7, Z + 0.26], [-0.02, y0 - 1.6, Z + 0.26]]], own(0x2a0f0c), 0.035);
    const chips = many(new THREE.DodecahedronGeometry(0.13), 'concreteDark', 26, () => {}); chips.frustumCulled = false; const dust = puffs(V(0, y0 - 1.2, Z), { n: 16, rise: 0.8, spread: 1.6, size: 0.4, color: 0xe2dccd, opacity: 0.45, speed: 1.6 });
    const push = Array.from({ length: 4 }, (_, i) => arrow([-1.7 - i * 1.9, 9.9, 24.4], [-1.7 - i * 1.9, 8.1, 24.4], 'hot', 0.12)); const turn = group(new THREE.Mesh(new THREE.TorusGeometry(0.95, 0.07, 10, 40, 3.7), mat('hot')), arrowHead()); function arrowHead() { const q = new THREE.Mesh(new THREE.ConeGeometry(0.2, 0.5, 14), mat('hot')); q.position.set(0.95, -0.1, 0); q.rotation.z = Math.PI; return q; } turn.position.set(0, y0 - 1.02, Z + 0.6);
    const s = scene(o, collar, web, legs, chips, dust, ...push, turn);
    ev.side = { secs: 6.5, view: { pos: [13, 2.8, 45], target: [-1.2, 5.6, 18], fov: 28 }, isolate: { hide: ['wallFront', 'wallRight', 'racks1', 'pipes1', 'control', 'trees', 'people', 'truck', 'roof', 'columns1', 'ducts1', 'power1'] }, begin() { s.visible = true; }, end() { s.visible = false; },
      sound: [[0.08, 'clunk'], [0.2, 'clunk'], [0.34, 'thud'], [0.5, 'no'], [0.66, 'crack'], [0.76, 'crack']], tags: [['Loaded side', V(-5, 9.9, 24), 'hot'], ['Empty side', V(5.5, 6.1, 24)], [`Collar at ${Math.round(head.oneSide * 100)}%`, V(0, y0 - 2.7, Z + 0.6), 'bad']],
      run(u, dt, t) {
        drop(o, list, u, 3); const k = win(u, 0.1, 0.62), f = win(u, 0.64, 0.8);
        hot.color.setHex(0xb8894f).lerp(c.setHex(0xe02214), k); hot.emissive.setHex(0xff2a10); hot.emissiveIntensity = k * 0.55 + (f && u < 0.999 ? 0.25 * Math.sin(t * 22) : 0); push.forEach((a, i) => (a.visible = u > 0.12 + i * 0.05)); turn.visible = u > 0.45; turn.rotation.z = 0.2 + (u < 0.999 ? 0.16 * Math.sin(t * 3) : 0);
        web.count = Math.round(cracks.length * f); web.visible = f > 0; legs.visible = f > 0.5;
        const e = win(u, 0.64, 0.98); chips.visible = e > 0; for (let i = 0; i < 26; i++) { const a = i * 2.4, q = clamp(e * 1.7 - rnd(i) * 0.6), r = 0.45 + q * 1.1 * rnd(i + 2); d.position.set(Math.cos(a) * r, Math.max(0.08, y0 - 0.2 - 7 * q * q), Z + Math.sin(a) * r); d.rotation.set(i, q * 9, i); d.scale.setScalar(q > 0 ? 0.5 + rnd(i + 8) : 0); d.updateMatrix(); chips.setMatrixAt(i, d.matrix); } chips.instanceMatrix.needsUpdate = true;
        dust.amount = f; dust.tick(dt);
      } };
  }
  return { group: g, ev, reset: still };
}
