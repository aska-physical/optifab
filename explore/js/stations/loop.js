import F from '../../data/facts.js';
import * as G from '../models/gate.js';
import { steps, ungated, tally, computing, saved } from '../models/loop.js';
import { campusRig, GENE, LIMITS, pct } from './gate.js';

const M = F.model, START = G.genome(F.runs.search.start), ETA0 = G.objective(M.plant, M.scenario, START), BEST = F.bestDesign.objective_ppm;
const n0 = (x, d = 0) => Number(x).toLocaleString('en-US', { minimumFractionDigits: d, maximumFractionDigits: d });
const RUNS = {
  search: { name: 'A search program', list: steps(M, F.runs.search), pace: 0.17, who: 'The search program' },
  model1: { name: 'An AI model', list: steps(M, F.runs.model1), pace: 2.8, who: 'The AI' },
  model2: { name: 'A fresh AI, given its notes', list: steps(M, F.runs.model2), pace: 2.8, who: 'The second AI' },
  none: { name: 'No gate at all', list: ungated(M, START), pace: 0.9, who: 'Nobody checked' },
};
for (const r of Object.values(RUNS)) { r.in = r.list.filter((s) => s.verdict === 'ok' || s.verdict === 'ungated').length; r.no = r.list.length - r.in; r.end = r.list.at(-1).eta; }
const REC = [RUNS.search, RUNS.model1, RUNS.model2], TOTAL = REC.reduce((n, r) => n + r.list.length, 0), { search: R1, model1: R2, model2: R3, none: R0 } = RUNS;
const WHY = { distance: 'too big a jump for the room left', worse: 'the score would have gone down', bounds: 'outside the declared range', same: 'nothing changed', headroom: 'nothing gained', budget: 'no changes left' };
const mwh = (eta) => Math.round(saved(M, ETA0, eta)), kept = (g) => `${n0(g.floor_kw)} kW`, idle = (M.plant.p_it_w * M.scenario.low_demand_fraction_ppm) / 1e9; // kW of real work at quiet times
const collar = F.since.find((q) => q.id === 'collar_pattern_load'), OLD = M.plant.fixed[M.plant.fixed_names.indexOf('floor_punching_collar')] / 1e4;
const changes = (a, b) => G.GENES.filter((k) => a[k] !== b[k]).map((k) => `${GENE[k].name.toLowerCase()} from ${GENE[k].show(a[k])} to ${GENE[k].show(b[k])}`);
const cap = (s) => s[0].toUpperCase() + s.slice(1), join = (l) => (l.length < 2 ? l.join('') : `${l.slice(0, -1).join(', ')} and ${l.at(-1)}`);

const station = {
  id: 'loop', zone: 'brain', el: ['R3', 'M2'], prio: 5, ride: 'floor1',
  pin: [-14, 8.8, 14], name: 'Self-improving', hook: 'Let a program cut the power bill, one checked step at a time',
  title: 'A building that improves its own design',
  lede: `The cooling runs on heat from the servers. So at quiet times it keeps ${kept(START)} of them busy, with work for only ${n0(idle)}. A program looks for safe ways to lower that, and the [gate](#gate) checks each try. No step broke a limit, with the [column collar](#collar) counted at its older ${n0(OLD)}%.`,
  view: { pos: [63, 23, 70], target: [28.5, 3.4, 22.5] },
  value: [
    { big: `${n0(mwh(BEST))} MWh`, label: 'less electricity a year for the same computing, in the model', was: `Out of ${n0(Math.round(computing(M) * 1e6 / ETA0 / 100) * 100)} MWh bought` },
    { big: kept(F.bestDesign.design), label: 'of servers kept busy at quiet times, in the best safe design', was: `${kept(START)} at the start` },
    { big: `0 of ${TOTAL}`, label: `decisions broke a limit, with the collar counted at ${n0(OLD)}%`, was: `With no gate, step ${R0.list.findIndex((s) => s.room < 0) + 1} already does` },
  ],
  site: [
    { h: 'What you would build', p: 'It works best with room to change: a pad with space for bigger tanks, and walls that can take more insulation. The program can suggest software settings all day. Anything made of steel still needs a crew and a person who says yes.' },
    { h: 'What is different on the job', p: 'Changes arrive as small, checked steps with a reason written beside each one, and not as one big redesign. Every step says what it was, who asked and what the gate answered.' },
    { h: 'Why it matters to the owner', p: 'A building is usually set up once and then left alone, because touching it is a risk. Here a change that would pass a limit is turned away before anyone acts on it, so trying things is safe in the model.' },
  ],
  hood: [
    { h: 'Hardware makes room, software uses it', p: 'Bigger tanks, more heat caught in water and thicker walls do not raise the score by themselves. More heat in the water and better walls lower the server load the campus needs to keep its own cooling running. Bigger tanks add room for a power cut, so work need not be paused. Then the software can let that load drop, and that is what saves electricity. On the stair, pale treads are things you build, dark treads are settings and bronze treads are both at once.' },
    { eq: `score = computing energy ÷ electricity bought, over one year\nyear  = 2,000 h at 3% load, the rest at full load,\n        12 power cuts of 20 min\nsaved = ${n0(computing(M))} MWh × (1 ÷ score at start − 1 ÷ score now)` },
    'At quiet times there is only 3% of the work to do. Servers kept busy beyond that, to feed the cooling, use electricity and count for nothing. Lowering that number is where nearly all of the gain comes from.',
    `The search ends at a score of ${pct(R1.end, 2)}, up from ${pct(ETA0, 2)}. It tries six single changes, keeps the best and sends that one. After a yes it reaches twice as far, after a no half as far. The two AI runs saw only the design, the 14 margins, the room left, the score and the changes left. The second also had the first one’s notes. ${R2.list.length} and ${R3.list.length} tries got them to ${pct(BEST, 2)}, the best a direct search found for any design within the limits.`,
  ],
  sure: [
    { h: 'Read this before quoting the saving', p: 'It is a calculation on a model. The year it is scored on was chosen by us. A different year gives a different number.' },
    { list: ['Two AI runs are two anecdotes. They show that the interface is enough to work from and that notes can be passed on. They do not measure how good an AI is at this.', `Both AI runs finish with one limit ${pct(1e6 - R2.list.at(-1).room, 2)} used up. The score rewards that, and nothing in the score rewards spare room. An owner may want a score that does.`, 'No sensor, server or machine was connected. Nothing in a real building moved.', ...(collar ? [`All these runs took the column collars at 80% of their limit. A newer sum puts them at ${n0(collar.since.utilisation * 100)}% when racks load one side only. With that number in, the gate would refuse every step until the collar is fixed.`] : [])] },
    { h: 'What would prove us wrong', p: 'A meter. Run one of these steps on a real plant and compare the electricity before and after. If the model’s score and the meter move in different directions, the model is wrong, and the loop has been climbing the wrong hill.' },
  ],
  sources: [['aska-physical/optifab', 'loop.py', 'the search and the ledger'], ['aska-physical/optifab', 'results/ledger.json', 'the 48 recorded steps'], ['aska-physical/optifab', 'results/model_run.json', 'the first AI run, with its reasons'], ['aska-physical/optifab', 'results/model_lessons.md', 'the notes it left'], ['aska-physical/optifab', 'results/model_run_2.json', 'the second AI run'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 12']],

  setup(ctx) {
    const { kit, ui, sound, done, building, calm } = ctx, { THREE, V, own, box, cyl, group, many, person, damp, clamp, lerp, puffs } = kit, { h } = ui;
    const rig = campusRig(kit, building, calm), g = group(rig.group), X1 = 32, Z = 30.2, DEEP = 2.6, MAX = 48;
    const rise = (eta) => 0.45 + ((eta - ETA0) / (BEST - ETA0)) * 7;

    // -------------------------------------------------------------- the stair: one tread for each change let in
    const unit = new THREE.BoxGeometry(1, 1, 1).translate(0, 0.5, 0), ims = (m, n = MAX) => { const o = new THREE.InstancedMesh(unit, m, n); o.castShadow = o.receiveShadow = true; o.frustumCulled = false; return o; };
    const body = ims(own(0xffffff)), tread = ims(own(0xffffff, { roughness: 0.6 })), post = ims(own('steel')), rail = ims(own('hivis')), D = new THREE.Object3D(), c = new THREE.Color();
    const pale = new THREE.Color(kit.C.concrete), dark = new THREE.Color(kit.C.carbon), both = new THREE.Color(kit.C.memory), red = new THREE.Color(kit.C.bad), riser = new THREE.Color(kit.C.concreteDark);
    // The landing at the top, with a flag at the best score any safe design can reach
    const top = rise(BEST), flag = new THREE.Mesh(new THREE.PlaneGeometry(1.9, 1.1, 8, 1), own('hivis', { side: THREE.DoubleSide })), landing = group(box(2.6, 0.22, DEEP + 0.2, 'concrete', 0, top - 0.22), many(new THREE.BoxGeometry(0.2, top - 0.2, 0.2), 'steel', 4, (i, d) => d.position.set(i % 2 ? 1.1 : -1.1, (top - 0.2) / 2, i < 2 ? -1.15 : 1.15)), many(new THREE.BoxGeometry(3.2, 0.09, 0.09), 'steel', 2, (i, d) => { d.position.set(0, top / 2, i ? 1.15 : -1.15); d.rotation.z = Math.atan2(top - 1, 2.2) * 0.98; d.scale.x = top / 3.4; }), cyl(0.06, 4.2, 'steel', 0.95, top, -0.9), flag);
    flag.position.set(-0.02, top + 3.5, -0.9); landing.position.set(X1 + 1.35, 0, Z); const walker = person(0, 0, 0, Math.PI / 2, 'hot');
    // Refused changes: red crates that bounce off and lie at the foot of the stair
    const NR = Math.max(...Object.values(RUNS).map((r) => r.no), 1), crates = Array.from({ length: NR }, () => { const k = group(box(1.05, 1.05, 1.05, 'bad', 0, -0.525), many(new THREE.BoxGeometry(1.12, 0.13, 1.12), own(0x8e1c1c), 2, (i, d) => d.position.set(0, i ? 0.43 : -0.43, 0))); k.visible = false; g.add(k); return k; });
    const stop = box(0.12, 2.6, DEEP + 0.4, own('bad', { opacity: 0.55 })); stop.visible = false;
    const smoke = [16, 21, 26].map((x) => { const p = puffs(V(x, 0.4, Z), { n: 12, rise: 4, spread: 2.4, size: 0.8, color: 0xcfc6b8, opacity: 0.45, speed: 1.4 }); p.amount = 0; p.tick(0); g.add(p); return p; });
    g.add(body, tread, post, rail, landing, walker, stop, ...smoke);

    let key = 'search', k = 0, playing = false, wait = 0, ui_ = null, collapse = 0, fallen = false, drop = null; const now = new Float64Array(MAX), played = { search: 0, model1: 0, model2: 0, none: 0 }, W = V(X1, 0.45, Z);
    const run = () => RUNS[key], at = () => (k ? run().list[k - 1] : null), tw = () => Math.min(20.5 / run().in, 3.1), x0 = () => X1 - tw() * run().in, letIn = (n) => run().list.slice(0, n).filter((s) => s.verdict === 'ok' || s.verdict === 'ungated');
    let shown = [], restless = true; const axis = { min: 0, max: 48, label: 'Suggestions made', unit: 'made' };
    function paint() {
      const w = tw(), a = x0(); let prev = 0.45;
      for (let i = 0; i < MAX; i++) {
        const s = shown[i], y = now[i], on = s && y > 0.02, bad = s && s.room < 0, tilt = bad ? collapse * (((i * 37) % 7) / 7 - 0.35) * 0.9 : 0, H = Math.max(y * (bad ? 1 - collapse * (0.45 + ((i * 13) % 5) * 0.09) : 1), 0.02), x = a + (i + 0.5) * w;
        const put = (m, px, py, pz, sx, sy, sz, r = 0) => { D.position.set(px, py, pz); D.rotation.set(tilt * 0.5, 0, r); D.scale.set(on ? sx : 1e-4, on ? sy : 1e-4, on ? sz : 1e-4); D.updateMatrix(); m.setMatrixAt(i, D.matrix); };
        put(body, x, 0, Z, w * 0.985, Math.max(H - 0.12, 0.02), DEEP, tilt); put(tread, x, H - 0.12, Z, w * 1.0, 0.14, DEEP + 0.16, tilt);
        put(post, x, H, Z - DEEP / 2, 0.05, 1.05, 0.05); const dy = H - prev, L = Math.hypot(w, dy); put(rail, x - w / 2, (H + prev) / 2 + 1.02, Z - DEEP / 2, L + 0.04, 0.07, 0.07, Math.atan2(dy, w)); prev = H;
        body.setColorAt(i, c.copy(riser).lerp(red, bad ? 0.75 : 0)); tread.setColorAt(i, bad ? red : s?.kind === 'software' ? dark : s?.kind === 'both' ? both : pale);
      }
      for (const m of [body, tread, post, rail]) m.instanceMatrix.needsUpdate = true; body.instanceColor.needsUpdate = tread.instanceColor.needsUpdate = true;
    }
    /** Where the walker is: on the last tread, or safely off to the side once the stair has fallen. */
    const standAt = () => { const p = lastTread(); return fallen ? p.set(p.x, 0, Z + 3.2) : p; };
    const lastTread = () => { const n = shown.length; return V(n ? x0() + (n - 0.5) * tw() : x0() - 0.9, n ? rise(shown[n - 1].eta) : 0, Z); };
    const rest = (j) => { const no = run().list.filter((s) => !['ok', 'ungated'].includes(s.verdict)), s = no[j]; return s && V(clamp(x0() + letIn(s.i).length * tw() + 0.4 + j * 0.25, 2, X1 + 1) - (j % 2) * 0.5, 0.53, Z + 3 + (j % 3) * 1.15); };
    function layCrates(skipLast) { let j = 0; const seen = run().list.slice(0, k).filter((s) => !['ok', 'ungated'].includes(s.verdict)).length; crates.forEach((q, i) => { q.visible = i < seen && !(skipLast && i === seen - 1); if (q.visible) { q.position.copy(rest(i)); q.rotation.set(0, i * 1.1, 0); } j = i; }); return seen; }
    /** Put the model at step n. `live` means it was reached by playing, so things may move. */
    function goTo(n, live = false) {
      k = n; shown = letIn(k); const s = at(), held = s ? s.held : START, over = !!s && s.room < 0; fallen = key === 'none' && k === run().list.length;
      const refusedNow = live && !calm && s && !['ok', 'ungated'].includes(s.verdict), seen = layCrates(refusedNow); drop = null;
      if (refusedNow) { const from = standAt(); drop = { t: 0, o: crates[seen - 1], from: V(from.x + tw() * 0.5 + 0.3, from.y + 1.6, Z), to: rest(seen - 1) }; drop.o.visible = true; stop.position.set(from.x + tw() * 0.5 + 0.9, from.y, Z); sound.play('no'); } else if (live && s) sound.play(over ? 'alarm' : 'step');
      stop.visible = false; rig.set(held, over ? clamp(0.35 + k * 0.12) : 0); played[key] = Math.max(played[key], k); restless = true;
      if (!live || calm) { for (let i = 0; i < MAX; i++) now[i] = shown[i] ? rise(shown[i].eta) : 0; collapse = fallen ? 1 : 0; W.copy(standAt()); walker.position.copy(W); paint(); }
      if (fallen && live) { sound.play('crack'); } if (!fallen) { collapse = 0; }
      if (k === run().list.length && k && live) { done('loop'); if (!fallen) sound.play('fanfare'); }
      say();
    }
    function say() {
      if (!ui_) return; const s = at(), r = run(), n = r.list.length;
      ui_.scrub.set(k); ui_.nums.set({ saved: n0(mwh(s ? s.eta : ETA0)), floor: n0((s ? s.held : START).floor_kw), in: `${letIn(k).length} of ${k}`, room: s ? (s.room < 0 ? 'None' : pct(s.room, 1)) : pct(G.headroom(M.limit, G.margins(M.plant, M.scenario, START)), 1) });
      ui_.go.label(playing ? 'Pause' : k === n ? 'Play it again' : k ? 'Carry on' : 'Let it cut the bill');
      ui_.why.hidden = !s?.why; if (s?.why) ui_.why.replaceChildren(h('strong', { style: 'display:block' }, `${r.who}, in its own words`), `“${s.why}”`);
      // The search is far longer than the other runs, so it gets its own scale. A line is named once it is long enough to hold its name.
      const long = key === 'search'; axis.max = long ? 48 : 20; axis.ticks = [0, 0.25, 0.5, 0.75, 1].map((u) => u * axis.max);
      ui_.chart.data(Object.entries(RUNS).filter(([id]) => id === key || (played[id] && (!long || id === 'model1'))).map(([id, q]) => {
        const end = Math.min(id === key ? k : played[id], axis.max), name = { search: 'Search program', model1: 'AI', model2: '2nd AI', none: 'No gate' }[id];
        return { name: name.length * 7 < (290 * end) / axis.max ? name : '', label: 1, labelAt: id === 'search' ? 0.8 : 0.98, kind: { search: 'other', model1: 'cold', model2: 'ours', none: 'hot' }[id], pts: [[0, 0], ...q.list.slice(0, end).map((p) => [p.i + 1, mwh(p.eta)])] };
      }));
      if (!s) return ui_.v.say('idle', key === 'none' ? 'Same start, same bill to cut, and nobody at the gate.' : `${r.who} made ${n} suggestions. Each step on the stair is one that was let in, and the height is electricity saved.`, '');
      const was = k > 1 ? r.list[k - 2].held : START, what = cap(join(changes(was, s.asked)));
      if (key === 'none') return ui_.v.say('bad', fallen ? `On paper it saves ${n0(mwh(s.eta))} MWh a year, more than any safe design. But at quiet times the cooling needs the heat of ${n0(s.needs)} kW of servers and gets ${n0(s.held.floor_kw)}, so it stops.` : `${what}. The bill went down. “${LIMITS.load_floor}” is now at ${pct(1e6 - s.room)} of its limit.`, fallen ? 'Biggest saving yet, and it overheats' : 'Nobody checked');
      if (k === n && s.verdict === 'ok' && !playing) return ui_.v.say('ok', `${n0(mwh(s.eta))} MWh less electricity a year, by calculation. It took ${n} tries: ${r.in} let in, ${r.no || 'none'} refused. Every limit held, with the collar counted at its older ${n0(OLD)}%.`, s.eta === BEST ? 'Reached the best safe design' : 'Close to the best safe design');
      ui_.v.say(s.verdict === 'ok' ? 'ok' : 'bad', s.verdict === 'ok' ? `${what}.` : `${what}: ${WHY[s.verdict]}.`, `Try ${k}: ${s.verdict === 'ok' ? 'let in' : 'refused'}`);
    }
    function play(on) { playing = on; wait = 0.05; if (on && k === run().list.length) goTo(0); if (on && calm) { playing = false; goTo(run().list.length); done('loop'); return; } say(); }

    // ------------------------------------------------------------------ for people who want to check
    const all = h('div', { style: 'display:grid;gap:10px' }), WORD = { ok: 'let in', distance: 'too far', worse: 'worse', ungated: 'not checked' };
    all.append(h('h3', 'The three recorded runs'), ui.table(['', 'Tries', 'Let in', 'Refused', 'Ended at'], REC.map((r) => [r.name, String(r.list.length), String(r.in), Object.entries(tally(r.list)).filter(([q]) => q !== 'ok').map(([q, n]) => `${n} ${WORD[q] ?? q}`).join(', ') || 'none', pct(r.end, 2)])),
      ui.note(`Your browser worked out all ${TOTAL} decisions when this page opened. ${REC.reduce((n, r) => n + r.list.filter((s) => s.match).length, 0)} match the record. “No gate at all” is not a recorded run: it is computed here, by lowering the load of servers kept busy 50 kW at a time from the same start.`),
      ...REC.map((r) => h('details', h('summary', { style: 'font-weight:600;cursor:pointer;padding:7px 0' }, `Every step: ${r.name.toLowerCase().replace('ai', 'AI')}`), ui.table(['', 'Change asked for', 'Answer', 'Score'], r.list.map((s, i) => { const was = i ? r.list[i - 1].held : START; return [String(i + 1), changes(was, s.asked).map(cap).join('. '), WORD[s.verdict] ?? s.verdict, pct(s.askedEta, 2)]; })))),
      h('h3', 'A record nobody can quietly edit'), h('p', ui.rich(`Each decision is stored with a fingerprint of the one before it, so changing an old entry breaks every later one. The search ends at \`${F.runs.search.final_hash.slice(0, 16)}…\`. The same decisions were worked out again by the proved Lean code: ${F.formal.replay.mismatches} mismatches in ${n0(F.formal.replay.decisions)}.`)), ui.note('Sizes of tanks, walls and lids follow the model. The stair stretches the score so half a percent can be seen. The person, the red crates and the falling stair are only a picture.'));
    station.hood = [...station.hood, all];

    return {
      group: g,
      enter(here, el) {
        building.isolate({ hide: rig.HIDE });
        if (innerWidth <= 760) ctx.fly({ pos: [64, 30, 87], target: [25.5, 6, 29], time: 1.7 });
        const v = ui.verdict(), nums = ui.readouts({ floor: ['Servers kept busy', 'kW'], saved: ['Saved a year', 'MWh'], in: ['Let in', ''], room: ['Room to a limit', ''] });
        const go = ui.button('Let it cut the bill', () => play(!playing), { kind: 'main' }), why = h('p.note', { style: 'background:var(--paper);padding:11px 14px;border-radius:9px', hidden: true });
        const slot = h('div'), mk = () => { const s = ui.slider({ label: 'Step through it', min: 0, max: run().list.length, value: k, format: (x) => `${x} of ${run().list.length}`, onInput: (x) => { playing = false; goTo(x); } }); slot.replaceChildren(s); return s; };
        const chart = ui.chart({ title: 'Electricity saved in a year, MWh', x: axis, y: { min: 0, max: 700, unit: 'MWh', ticks: [0, 200, 400, 600] }, limit: { y: mwh(BEST), text: 'Best safe design' }, height: 190, alt: 'The electricity saved by the design held after each suggestion, for each run played so far' });
        ui_ = { v, nums, go, why, chart, scrub: mk() };
        const who = ui.choice({ label: 'Who makes the suggestions', options: Object.entries(RUNS).map(([id, r]) => [id, r.name]), value: key, onChange: (x) => { key = x; playing = false; k = 0; ui_.scrub = mk(); goTo(0); play(true); } });
        el.append(go, v, who, slot, why, nums, chart, ui.note(`The year was made up for the exercise, with ${n0(M.scenario.low_demand_hours)} quiet hours in it. The whole saving is ${((1 - ETA0 / BEST) * 100).toFixed(1)}% of the electricity, so the stair is stretched.`));
        const tank = here.tag('Cold store', V(36, 5, 9), { cls: 'tag cold' }), me = here.tag('Start', V(0, 0, 0), { prio: 3 }), no = here.tag('Refused', V(0, 0, 0), { cls: 'tag bad', prio: 1 }), hot = here.tag('Racks overheating', V(4, 3.2, 12), { cls: 'tag bad', prio: 2 }); here.tag(innerWidth > 760 ? 'Best safe design we know of' : 'Best safe design', V(X1 + 1.4, top + 4.3, Z), { prio: 2 });
        here.onClick(walker, () => play(!playing)); here.onClick(landing, () => { playing = false; goTo(run().list.length); });
        here.every(() => {
          tank.at.y = rig.top() + 0.5; const s = at(), txt = `Cold store ${n0((s?.held ?? START).pcm_kwh)} kWh`; if (tank.txt !== txt) { tank.txt = txt; tank.text(txt); }
          me.at.copy(walker.position); me.at.y += 2.1; const m = s ? `${n0(mwh(s.eta))} MWh saved` : 'Start'; if (me.txt !== m) { me.txt = m; me.text(m); }
          const last = crates.filter((q) => q.visible).at(-1); no.visible = !!last && !drop; if (last) { no.at.copy(last.position); no.at.y += 0.6; } hot.visible = !!s && s.room < 0;
        });
        goTo(k);
      },
      tick(dt) {
        rig.tick(dt); if (calm) return;
        if (playing) { wait -= dt; if (wait <= 0) { if (k < run().list.length) { const s = run().list[k]; wait = run().pace * (key === 'search' && !['ok'].includes(s.verdict) ? 5 : 1); if (k + 1 === run().list.length) playing = false; goTo(k + 1, true); } else playing = false; } }
        let far = 0; if (restless) { for (let i = 0; i < MAX; i++) { const goal = shown[i] ? rise(shown[i].eta) : 0, d = goal - now[i]; now[i] = damp(now[i], goal, 9, dt); far = Math.max(far, Math.abs(d)); } if (fallen && collapse < 1) { collapse = Math.min(1, collapse + dt * 1.1); far = 1; } if (far < 0.002) restless = false; paint(); }
        smoke.forEach((p) => { if (fallen || p.amount) { p.amount = fallen ? 1 : 0; p.tick(dt); } });
        const to = standAt(); W.x = damp(W.x, to.x, 7, dt); W.y = damp(W.y, to.y, 7, dt); W.z = damp(W.z, to.z, 7, dt); const gap = Math.abs(to.x - W.x); walker.position.copy(W); walker.position.y += Math.abs(Math.sin(gap * 4)) * Math.min(gap, 0.35) + 0.02;
        flag.rotation.y = Math.sin(performance.now() / 700) * 0.18;
        if (drop) {
          drop.t += dt / 0.9; const u = clamp(drop.t), hit = 0.28, o = drop.o; stop.visible = u > hit - 0.05 && u < 0.62;
          if (u < hit) o.position.set(lerp(drop.from.x - 1.4, drop.from.x, u / hit), drop.from.y - (u / hit) * 0.9, Z); else { const q = (u - hit) / (1 - hit), y0 = drop.from.y - 0.9; o.position.set(lerp(drop.from.x, drop.to.x, q), lerp(y0, drop.to.y, q * q) + Math.sin(Math.PI * q) * 1.6 * (1 - q), lerp(Z, drop.to.z, q)); o.rotation.set(q * 6.283, q * 1.1, 0); }
          if (u === 1) { o.position.copy(drop.to); o.rotation.set(0, 0.5, 0); drop = null; stop.visible = false; sound.play('thud'); }
        }
      },
      exit() { ui_ = null; playing = false; drop = null; stop.visible = false; },
    };
  },
};
export default station;
