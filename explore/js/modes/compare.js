// Side by side: an ordinary data centre of the same size, at the same scale, on the plot next door.
// It is put together from the comparison figures in the same certificates. It is not a real building, and by the same sums it fails.
import { framer, sources } from './test.js';
import { versus, tornado, quake, columnHead, coneRadius, OTHER_FLOOR, OTHER_ROOF, OTHER_WALL, OTHER_SLAB_MM } from '../models/test.js';

const css = `
.cp-ask{display:grid;grid-template-columns:1fr 1fr;gap:6px}
.cp-ask button{min-height:46px;padding:4px 12px;border:2px solid transparent;border-radius:9px;background:var(--paper);box-shadow:0 1px 3px #10222b30;font-weight:600;text-align:left;line-height:1.2}
.cp-ask button:hover{background:var(--hivis);color:#10222b}
.cp-ask button[aria-pressed=true]{border-color:var(--act)}
@media (max-width:760px){.cp-ask{display:flex;overflow-x:auto;margin-inline:-16px;padding:2px 16px 5px;scrollbar-width:none}.cp-ask button{flex:none;white-space:nowrap}}
.cp-say{display:grid;gap:10px}.cp-say h3{font-size:25px}`;
// Centre of the ordinary building (ours is at 0), then where the answer for each one stands: in front of its own building, near the gap.
const X0 = -60, A = -47, Bx = -13, Z = 39;
// Every view looks straight at the gap, so neither building is nearer to the camera. A tall screen shows the halves that meet, at a readable size.
const FRONT = { pos: [-30, 34, 105], target: [-30, 9, 10], width: [126, 84] }, OPEN = { pos: [-30, 58, 116], target: [-30, 16, 6], width: [132, 94] };
const YARD = { pos: [-30, 70, 116], target: [-30, 7, 20], width: [120, 80] }, CLOSE = { pos: [-30, 30, 116], target: [-30, 7, 30], width: [88, 58] };

let live = null;

export default {
  id: 'compare', name: 'Side by side', hook: 'Stand it next to an ordinary data centre of the same size',
  enter(here, ctx) {
    const { world, building, ui, facts, sound, calm } = ctx, { h, fmt } = ui, v = versus(facts);
    live ??= make(ctx, v); const L = live; world.scene.add(L.group); L.group.visible = true;
    const fly = framer(ctx, here);
    building.isolate({ hide: ['soil', 'site', 'piles', 'wells', 'fab', 'trees', 'substation', 'truck'] }); // both stand on the same plain ground here
    const Q = questions(v, facts, ui, sound), el = ctx.sheet({ title: 'Side by side', lede: 'Ours is on the right. On the left is an ordinary one for the same servers. It is a plain reference that fails some of these sums, so nobody would build it exactly so.' });
    const box = h('div.try'), ask = h('div.cp-ask', { role: 'group', 'aria-label': 'What to compare' }), say = h('div.cp-say', { 'aria-live': 'polite' }), btn = {};
    let tags = [], up = false, q = null;
    const lift = (x) => { lid.set(x); ctx.open(x / 100); up = x > 30; };
    const lid = ui.slider({ label: 'Lift both roofs', min: 0, max: 100, step: 1, value: 0, format: (x) => (x < 2 ? 'Closed' : x > 97 ? 'Wide open' : `${x}%`), hint: 'Or tap either building.', onInput: (x) => {
      ctx.open(x / 100); sound.play('tick'); if (x > 30 !== up) { up = x > 30; fly({ time: 1.2, ...(up ? OPEN : q.view) }); } } });
    for (const [k, e] of Object.entries(Q)) ask.append((btn[k] = h('button', { type: 'button', onClick: () => pick(k) }, e.name)));
    box.append(h('style', css), ask, say, lid);
    el.append(box, h('div.since', ui.rich(plain(facts, fmt))), ui.note('Both buildings are models, from the same sums. Neither has been built or measured.'), h('details', h('summary', 'What the ordinary one is made of'), ui.table(['Part', 'Ordinary', 'Ours'], parts(v, facts, fmt, building.DIM)), sources(facts, ui)));
    function pick(k) {
      sound.hush(); q = Q[k]; for (const b in btn) btn[b].setAttribute('aria-pressed', String(b === k)); if (innerWidth <= 760) btn[k].scrollIntoView({ block: 'nearest', inline: 'center' });
      say.replaceChildren(h('h3', q.big), h('p', q.text), ...q.extra(), ui.note(`**To be fair:** ${q.fair}`), ...(ctx.stations.some((s) => s.id === q.go[0]) ? [ui.button(q.go[1], () => ctx.go(q.go[0]))] : []));
      tags.forEach((t) => t.remove()); tags = L.show(k, calm).map(([t, at, cls]) => here.tag(t, at, { cls: `tag ${cls ?? ''}`, prio: 2 }));
      lift((q.open ?? 0) * 100); fly({ time: 1.6, ...q.view }); sound.play('thud');
    }
    for (const o of [L.building, building.parts.roof.g]) here.onClick(o, () => { lift(building.open < 0.5 ? 85 : 0); fly({ time: 1.4, ...(up ? OPEN : q.view) }); sound.play('whoosh'); }); // tap a building to lift both lids
    here.every((dt, t) => L.tick(dt, t, calm)); here.leave(() => { L.group.visible = false; });
    pick('height');
  },
  exit() {},
};

/** What the ordinary building is, and that it does not work. Said once here, for every question. */
function plain(F, fmt) {
  const t = tornado(F), q = quake(F), c = columnHead(F);
  return `**Where the ordinary one fails.** It has a plain slab, no bracing and a roof held down by weight. By these sums that roof still lifts in a tornado (${fmt(t.ballastNet)} kN a strip), its columns punch through at full load (${fmt(c.other * 100)}% of their strength), and it sways ${fmt(q.other, 1)}% against a limit of ${fmt(q.limit)}%. A well designed one would do better, and nobody has worked out by how much.`;
}

function parts(v, F, fmt, DIM) {
  const f1 = F.frame.domain_1_funicular_radiative_roof, f2 = F.frame.domain_2_vibro_thermal_sandwich_wall, c = F.floors.funicular_cassette_9mx3m_313psf;
  return [
    ['Storeys', `Two, ${fmt((v.height.other - v.roofDepth.other) / 2, 2)} m each`, `Two, ${fmt(DIM.storey, 2)} m each`],
    ['Floors', `Flat slab ${OTHER_SLAB_MM} mm thick with no thickening, ${OTHER_FLOOR} kg/m², ducts hung below`, `Arched pans, ${fmt(c.dead_mass_kg_m2)} kg/m² before solid column heads. Small ducts go through the ribs, big ones below`],
    ['Roof', `Steel trusses ${fmt(v.roofDepth.other, 1)} m deep, with ballast, ${OTHER_ROOF} kg/m²`, `Tied arches ${fmt(v.roofDepth.ours, 2)} m deep, ${fmt(f1.dead_mass_kg_m2)} kg/m²`],
    ['Walls', `Concrete panels tilted up, thinly insulated, ${OTHER_WALL} kg/m²`, `Insulated panels, ${fmt(f2.wall_mass_kg_m2)} kg/m²`],
    ['Cooling', 'Electric chillers that move 3 units of heat for each unit of electricity, and cooling towers', 'A chiller run on waste heat, and the ground'],
    ['Size', `${F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling.P_it_MW} MW of servers on 50 m by 50 m`, 'The same'],
  ];
}

/** Each question: what it is called, the answer, the picture's caption, and what a critic of the comparison would say. */
function questions(v, F, ui, sound) {
  const { fmt } = ui, num = (x, d) => fmt(x, x % 1 ? d : 0), kettles = (mw) => fmt(Math.round((mw * 1000) / 3 / 10) * 10); // a kettle is about 3 kW
  const pair = (title, a, b, unit, d = 0) => ui.bars({ title, max: Math.max(a, b) * 1.02, rows: [{ name: 'Ordinary', value: a, text: `${num(a, d)}${unit}` }, { name: 'Ours', value: b, text: `${num(b, d)}${unit}`, kind: 'ours' }] });
  const cut = (a, b) => fmt((1 - b / a) * 100), less = v.height.other - v.height.ours;
  return {
    height: { name: 'How tall?', big: `${fmt(less, 2)} m shorter`, view: FRONT, go: ['roof', 'See the roof'], text: 'That is about the height of a doorway, for the same two floors of servers. Ours has no deep roof trusses, and each storey is lower.', extra: () => [pair('Height to the top', v.height.other, v.height.ours, ' m', 2)],
      fair: `${fmt(v.height.fromRoof, 2)} m of this is the roof, and ${fmt(less - v.height.fromRoof, 2)} m is lower storeys. The one arched floor accounts for only ${fmt(F.floors.funicular_cassette_9mx3m_313psf.story_height_saved_vs_pt_plenum_mm / 1000, 2)} m of that, and only if all the ducts and pipes can go through the ribs. That is not settled. The rest is the storey height chosen for each design.` },
    weight: { name: 'How heavy?', big: `${cut(v.weight.other, v.weight.ours)}% lighter`, view: YARD, go: ['frame', 'See the frame'], text: 'Each block is 100 tonnes, drawn as a cube of concrete about 3.5 m across. Less weight means less to lift, and a smaller push in an earthquake.', extra: () => [pair('Roof, one floor and walls', v.weight.other, v.weight.ours, ' tonnes')],
      fair: 'a steel deck roof held by anchors, with no ballast, could weigh less than ours. Columns, the ground slab and foundations are left out of both. Our solid column heads, and whatever carries the pans to the columns, are not designed and not counted.' },
    power: { name: 'Electricity for cooling?', big: `${cut(v.power.other, v.power.ours)}% less`, view: YARD, go: ['cooling', 'See the chiller'], text: `Each yellow block is 100 kW, running all the time. The ordinary one is like ${kettles(v.power.other)} kettles boiling at once. Ours is like ${kettles(v.power.ours)}.`, extra: () => [pair('Electricity to run the cooling', v.power.other, v.power.ours, ' MW', 2)],
      fair: `the ordinary chillers here move 3 units of heat for each unit of electricity. Chillers twice as good would need ${fmt(v.power.better, 1)} MW. Our warm-water servers with plain dry coolers would also need far less than ${fmt(v.power.other, 1)} MW, and nobody has worked that out here.` },
    water: { name: 'How much water?', big: 'None evaporated', view: CLOSE, go: ['sinks', 'See where the heat goes'], text: `The blue tank holds one average day of water for the ordinary building, drawn true to size. Its cooling towers evaporate ${fmt(v.water.other)} litres a day. Ours puts its heat into the ground.`, extra: () => [pair('Water evaporated in a year', v.water.year, 0, ' million litres')],
      fair: 'air-cooled chillers use no water either. The ordinary building is charged for the electricity of that kind and for the water of the other kind. Ours only manages while the ground stays cool enough.' },
    noise: { name: 'How loud inside?', big: 'About half as loud', open: 0.6, view: OPEN, go: ['wall', 'See the quiet wall'], text: `The same fans in two different rooms. Bare concrete bounces the sound around. Our lining soaks it up, and the hall is ${fmt(v.noise.dB)} decibels quieter. The ordinary hall holds ${fmt(1 / v.noise.energy, 1)} times the sound energy, drawn here as loudspeakers.`,
      extra: () => [ui.row(ui.button('Hear theirs', () => sound.roar(0, 2400), { icon: 'sound' }), ui.button('Hear ours', () => sound.roar(-v.noise.dB, 2400), { icon: 'sound' }), ui.button('Stop', () => sound.hush(), { kind: 'quiet' })), pair('Sound energy in the hall', 100, Math.round(v.noise.energy * 100), '%')],
      fair: 'an ordinary hall can be lined as well. Here its walls are left bare.' },
    carbon: { name: 'Carbon in the floors?', big: `${cut(v.carbon.other, v.carbon.ours)}% less`, view: YARD, go: ['floor', 'See the floor'], text: `The heaps show the concrete in one 2,500 m² floor: ${fmt(v.carbon.otherPile)} m³ against ${fmt(v.carbon.oursPile)} m³. Making cement gives off carbon dioxide. Ours uses less concrete, and a mix with less cement.`, extra: () => [pair('Carbon dioxide from making 1 m² of floor', Math.round(v.carbon.other), Math.round(v.carbon.ours), ' kg')],
      fair: `part of this is the mix. With the same mix, the ordinary floor would come to about ${fmt(v.carbon.sameMix)} kg. Our solid column heads are not counted yet.` },
    cold: { name: 'Cold in reserve?', big: `${num(v.cold.ours)} minutes, against ${num(v.cold.other, 2)}`, view: { ...CLOSE, target: [-32, 7, 30], pos: [-32, 30, 116], width: [88, 66] }, go: ['store', 'See the cold battery'], text: 'The cooling stops and the servers keep running. Both sides have the same three tanks. Tanks of melting salt soak up heat for longer than tanks of chilled water.', extra: () => [pair('Minutes of cooling from three tanks', v.cold.other, v.cold.ours, ' min', 2)],
      fair: `water lasts just as long in bigger tanks, ${fmt(v.cold.otherTank)} m³ in place of ${fmt(v.cold.oursTank)} m³. The empty tanks on the left show the extra. The water here may warm by about 10 °C. At 20 °C it would last about ${fmt(2 * v.cold.other, 1)} minutes.` },
  };
}

// ---------------------------------------------------------------------------------- the model
function make({ world, building: B, kit }, v) {
  const { THREE, V, mat, own, box, cyl, group, many, pipe, puffs, person, sign, clamp, smooth, damp } = kit, g = group(), Y = V(0, 1, 0), d = new THREE.Object3D();
  const struts = (pairs, m, r) => many(new THREE.BoxGeometry(1, 1, 1), m, pairs.length, (i, o) => { const a = V(...pairs[i][0]), b = V(...pairs[i][1]).sub(a); o.position.copy(a).addScaledVector(b, 0.5); o.scale.set(r, b.length(), r); o.quaternion.setFromUnitVectors(Y, b.normalize()); });
  // ---- one shared piece of ground, cut like a model base, with a line between the two plots
  const x0 = -96, x1 = 62, w = x1 - x0, xc = (x0 + x1) / 2;
  g.add(box(w, 0.4, 112, 'apron', xc, -0.42, 2), box(w, 2.2, 112, mat('soil1', { roughness: 1 }), xc, -2.6, 2), box(w, 0.04, 6.5, 'road', xc, -0.03, 54), many(new THREE.BoxGeometry(3, 0.02, 0.18), 'white', 21, (i, o) => o.position.set(x0 + 5 + i * 7.4, 0.03, 54)),
    many(new THREE.BoxGeometry(0.3, 0.03, 2.2), 'white', 26, (i, o) => o.position.set(-30, 0.02, -50 + i * 4)));
  for (const [x, z, c] of [[56, -30, 'hot'], [56, 26, 'cold']]) g.add(cyl(1.1, 0.5, 'concrete', x, 0, z), cyl(0.45, 1.2, 'galv', x, 0.5, z), box(0.9, 0.5, 0.5, c, x, 1.7, z)); // the tops of our wells

  // ---- the building, floor to floor 6 m, with a 2.4 m roof on top
  const T = 0.31, low = group(), up = group(), roof = group(), dull = 0xcfcdc6, b = group(low, up, roof); b.position.x = X0; g.add(b);
  const grid = B.DIM.grid.flatMap((x) => B.DIM.grid.map((z) => [x, z])), rackSrc = [0, 1].map((k) => B.parts[`racks${k}`].g.children.find((o) => o.isInstancedMesh));
  const twin = (src) => { const o = new THREE.InstancedMesh(src.geometry, src.material, src.count); o.instanceMatrix.copy(src.instanceMatrix); o.castShadow = o.receiveShadow = true; o.computeBoundingSphere(); return o; };
  function services(y) { // the second ceiling: big ducts on hangers, and a grid of tiles
    const hang = []; for (const z of [-13.5, -4.5, 4.5, 13.5]) for (let x = -21; x <= 21; x += 6) for (const s of [-0.75, 0.75]) hang.push([[x, y - 1.35, z + s], [x, y, z + s]]);
    return group(...[-13.5, -4.5, 4.5, 13.5].map((z) => box(46, 0.8, 1.4, 'galv', 0, y - 1.3, z)), many(new THREE.BoxGeometry(0.7, 0.5, 44), 'galv', 5, (i, o) => o.position.set(-18 + i * 9, y - 0.35, 0)), struts(hang, 'steel', 0.05),
      many(new THREE.BoxGeometry(49.4, 0.05, 0.12), 'white', 25, (i, o) => o.position.set(0, y - 1.62, -24 + i * 2)), many(new THREE.BoxGeometry(0.12, 0.05, 49.4), 'white', 25, (i, o) => o.position.set(-24 + i * 2, y - 1.62, 0)));
  }
  const fans = () => many(new THREE.BoxGeometry(1.6, 2.6, 7), 'steel', 6, (i, o) => o.position.set(i % 2 ? 21.5 : -22, 1.3, -15 + Math.floor(i / 2) * 15));
  const inner = own(dull), pane = own(0x9fb8c0, { roughness: 0.15 }), lamps = (y) => many(new THREE.BoxGeometry(5.4, 0.06, 0.16), B.lampMat, 30, (i, o) => o.position.set(-20 + (i % 5) * 9, y, -22.5 + Math.floor(i / 5) * 9));
  world.onNight((k) => { inner.emissive.set(0xffd9a0); inner.emissiveIntensity = k * 0.3; pane.emissive.set(0xffd9a0); pane.emissiveIntensity = k * 0.95; }); // lit at night like ours
  low.add(box(50, 0.4, 50, inner, 0, -0.4), many(new THREE.BoxGeometry(0.75, 6 - T, 0.75), inner, 25, (i, o) => o.position.set(grid[i][0], (6 - T) / 2, grid[i][1])), twin(rackSrc[0]), fans());
  up.add(box(50, T, 50, inner, 0, 6 - T), lamps(4.3), lamps(10.3), services(6 - T), twin(rackSrc[1]).translateY(6), fans().translateY(6), many(new THREE.BoxGeometry(0.75, 6, 0.75), inner, 5, (i, o) => o.position.set(0, 9, B.DIM.grid[i])), services(12).translateY(-0.05));
  const tr = []; for (let i = 0; i < 13; i++) { const z = -24.5 + i * 4.083; for (const s of [-24.6, 0.1]) { tr.push([[s, 12.1, z], [s + 24.5, 12.1, z]], [[s, 13.95, z], [s + 24.5, 13.95, z]]); for (let k = 0; k < 8; k++) { const a = s + k * 3.0625, c = a + 3.0625, f = k % 2; tr.push([[a, f ? 13.95 : 12.1, z], [c, f ? 12.1 : 13.95, z]], [[c, 12.1, z], [c, 13.95, z]]); } } }
  roof.add(struts(tr, 'steel', 0.16), many(new THREE.BoxGeometry(0.12, 0.14, 49.6), 'steel', 9, (i, o) => o.position.set(-24.5 + i * 6.12, 14.02, 0)), box(50.6, 0.12, 50.6, 'galv', 0, 14.08), box(50.2, 0.17, 50.2, own(0xc6c2b7, { roughness: 1 }), 0, 14.2),
    many(new THREE.OctahedronGeometry(0.24), 0xa39f95, 700, (i, o) => { o.position.set(Math.sin(i * 12.99) * 24.8, 14.36, Math.sin(i * 78.23) * 24.8); o.rotation.set(i, i * 2, 0); o.scale.setScalar(0.6 + (i % 5) * 0.18); }), many(new THREE.BoxGeometry(50.6, 0.34, 0.2), dull, 2, (i, o) => o.position.set(0, 14.23, i ? 25.2 : -25.2)), many(new THREE.BoxGeometry(0.2, 0.34, 50.6), dull, 2, (i, o) => o.position.set(i ? 25.2 : -25.2, 14.23, 0)));
  const wallM = own(0xe0ded7, { roughness: 1 }), walls = [0, 1, 2, 3].map((k) => { const q = group(many(new THREE.BoxGeometry(7.1, 14.05, 0.28), wallM, 7, (i, o) => o.position.set(-21.43 + i * 7.143, 7.02, 0)), many(new THREE.BoxGeometry(6.6, 0.09, 0.05), 0xa9a69c, 14, (i, o) => o.position.set(-21.43 + (i % 7) * 7.143, i < 7 ? 4.6 : 9.4, 0.15)));
    if (!k) { const n = sign('ORDINARY', { w: 9, h: 2, bg: '#e0ded7', ink: '#10222b', size: 0.8 }); n.position.set(19.8, 11.6, 0.18); // loading doors, an entrance and a row of office windows
      q.add(n, box(4.6, 4.8, 0.1, 'steel', -14.3, 0, 0.14), box(4.6, 4.8, 0.1, 'steel', -21.4, 0, 0.14), many(new THREE.BoxGeometry(5.5, 2.5, 0.08), 0x55606a, 8, (i, o) => o.position.set((i % 4) * 7.143, i < 4 ? 2.6 : 8.2, 0.16)), many(new THREE.BoxGeometry(5.2, 2.2, 0.08), pane, 8, (i, o) => o.position.set((i % 4) * 7.143, i < 4 ? 2.6 : 8.2, 0.22)), box(2.2, 2.7, 0.1, 0x55585a, -7.143, 0, 0.16)); }
    q.rotation.y = (k * Math.PI) / 2; q.position.copy(V(0, 0, 25.15).applyAxisAngle(Y, q.rotation.y)); b.add(q); return q; });

  // ---- electric chillers and cooling towers, behind the building
  const steam = [], plant = group(); plant.position.set(X0 + 13, 0, -41); g.add(plant);
  for (let i = 0; i < 3; i++) {
    const x = (i - 1) * 7.4;
    plant.add(box(6.2, 0.4, 6.2, 'concrete', x), box(5.6, 4.6, 5.6, 0x9fb0ad, x, 1.2), many(new THREE.BoxGeometry(5.7, 0.12, 5.7), 0x7f908d, 9, (j, o) => o.position.set(x, 1.7 + j * 0.42, 0)), many(new THREE.BoxGeometry(0.3, 0.9, 0.3), 'steel', 4, (j, o) => o.position.set(x + (j % 2 ? 2.5 : -2.5), 0.8, j < 2 ? 2.5 : -2.5)), cyl(2.1, 1.5, 'galv', x, 5.8, 0, 1.9, 28), cyl(1.85, 0.06, 'carbon', x, 7.2, 0, 1.85, 28));
    const p = puffs(V(x, 7.4, 0), { n: 22, rise: 13, spread: 3, size: 1.3, color: 0xffffff, opacity: 0.4 }); steam.push(p); plant.add(p);
    plant.add(box(6.2, 0.3, 3, 'concrete', x, 0, 10), box(5.8, 1.5, 2.4, 0x8ea0a6, x, 0.6, 10), box(5.9, 0.5, 2.5, 0x6f8087, x, 2.1, 10), many(new THREE.CylinderGeometry(0.75, 0.75, 0.25, 20), 'carbon', 3, (j, o) => o.position.set(x - 1.9 + j * 1.9, 2.7, 10)), pipe([[x + 1.4, 1.6, 8.7], [x + 1.4, 1.6, 2.8]], 0.24, 'hot'), pipe([[x - 1.4, 1.1, 8.7], [x - 1.4, 1.1, 2.8]], 0.24, 'cool'));
  }
  plant.add(pipe([[-10.5, 1.6, 12.6], [10.5, 1.6, 12.6]], 0.28, 'cold'), pipe([[-10.5, 0.8, 13.2], [10.5, 0.8, 13.2]], 0.28, 'warm'));
  g.add(person(-66, 0, 29.5, 0.2), person(-64.4, 0, 30, -0.8, 'hot'));

  // ================================================================ the answers, one in front of each building
  const show = {}, scene = (k, ...kids) => { const s = group(...kids); s.visible = false; g.add(s); show[k] = { s, step() {}, tags: [] }; return show[k]; };
  /** n blocks stacked on a square of side `n0`, falling into place. The last one is cut to size. */
  function stack(x, n, size, side, m) {
    const N = Math.ceil(n), o = many(new THREE.BoxGeometry(size * 0.93, size * 0.93, size * 0.93), m, N, () => {}); o.frustumCulled = false;
    o.set = (u) => { for (let i = 0; i < N; i++) { const e = clamp(u * 1.35 - (i / 42) * 1) / 0.35, q = clamp(e), k = Math.min(1, n - i), b_ = (1 - q) * 14; d.position.set(x + ((i % side) - (side - 1) / 2) * size, (Math.floor(i / side / side) + k / 2) * size + b_ * (1 - q), Z + ((Math.floor(i / side) % side) - (side - 1) / 2) * size); d.scale.set(q > 0 ? 1 : 0, q > 0 ? k : 0, q > 0 ? 1 : 0); d.updateMatrix(); o.setMatrixAt(i, d.matrix); } o.instanceMatrix.needsUpdate = true; };
    o.top = Math.ceil(n / side / side) * size; return o;
  }
  // ---- height
  {
    const Hh = v.height.other, h = v.height.ours, F0 = 26.2; // a surveyor's staff at the corner of each building, either side of the gap
    const staff = (x, H) => group(many(new THREE.BoxGeometry(0.9, 1, 0.9), 'white', Math.ceil(H / 2), (i, o) => { const k = Math.min(1, H - i * 2); o.scale.y = k; o.position.set(x, i * 2 + k / 2, F0); }), many(new THREE.BoxGeometry(0.9, 1, 0.9), 'hot', Math.ceil((H - 1) / 2), (i, o) => { const k = Math.min(1, H - (i * 2 + 1)); o.scale.y = k; o.position.set(x, i * 2 + 1 + k / 2, F0); }));
    const gap = box(50.4, Hh - h, 50.4, own('hot', { opacity: 0.32 }), 0, h, 0), line = box(59.4, 0.18, 0.18, 'hot', 0, Hh - 0.09, F0), man = person(6, h, 25.05, 0.2), s = scene('height', staff(-34.2, Hh), staff(-25.8, h), gap, line, man);
    s.step = (u) => { gap.visible = B.open < 0.04; gap.scale.y = Math.max(u, 0.01); gap.position.y = h + ((Hh - h) / 2) * u; line.visible = man.visible = gap.visible; line.scale.x = Math.max(u, 0.01); line.position.x = -34.2 + 29.7 * u; };
    s.tags = [[`${Hh.toFixed(2)} m`, V(-39, Hh + 0.2, F0)], [`${h.toFixed(2)} m`, V(-19, h - 2.2, F0)], [`${(Hh - h).toFixed(2)} m lower`, V(0, Hh + 0.4, 25), 'hot']];
  }
  const two = (k, a, c, ta, tc, clsA = 'hot') => { const s = scene(k, a, c); s.step = (u) => { a.set(u); c.set(u); }; s.tags = [[ta, V(A, a.top + 1, Z), clsA], [tc, V(Bx, c.top + 1, Z), 'ok']]; return s; };
  { const side = Math.cbrt(100 / 2.4), n = (x) => Math.round(x).toLocaleString('en-US'); two('weight', stack(A, v.weight.other / 100, side, 3, dull), stack(Bx, v.weight.ours / 100, side, 3, 'concrete'), `${n(v.weight.other)} tonnes`, `${n(v.weight.ours)} tonnes`); }
  { const lit = own('hivis', { glow: 0.28, roughness: 0.4 }); two('power', stack(A, v.power.other * 10, 2.9, 3, lit), stack(Bx, v.power.ours * 10, 2.9, 3, lit), `${v.power.other.toFixed(2)} MW`, `${v.power.ours.toFixed(2)} MW`); }
  // ---- water, one day, true volume
  {
    const base = 6, H = v.water.other / 1000 / base / base, blue = own('cold', { opacity: 0.72, roughness: 0.08 }), col = box(base, 1, base, blue, A, 0.4, Z), skin = own(0x8fd0f5, { opacity: 0.8, roughness: 0.05 }), top = box(base, 0.1, base, skin, A, 0, Z);
    const cage = (x) => { const e = base / 2 + 0.12, p = []; for (const a of [-e, e]) for (const c of [-e, e]) p.push([[x + a, 0, Z + c], [x + a, H + 1, Z + c]]); for (const y of [0.35, H + 1]) for (const a of [-e, e]) p.push([[x - e, y, Z + a], [x + e, y, Z + a]], [[x + a, y, Z - e], [x + a, y, Z + e]]); return group(struts(p, 'steel', 0.2), box(base + 0.8, 0.35, base + 0.8, 'concrete', x, 0, Z), box(base, H + 0.6, base, own(0xbfe6f2, { opacity: 0.16, roughness: 0.05 }), x, 0.4, Z)); };
    const s = scene('water', cage(A), cage(Bx), col, top, person(A + 5, 0, Z + 4, 0), person(Bx + 5, 0, Z + 4, 0)); s.step = (u, t) => { col.scale.y = Math.max(H * u, 0.01); col.position.y = 0.4 + (H * u) / 2; top.position.y = 0.4 + H * u + 0.04 * Math.sin(t * 2.2); };
    s.tags = [['One day of water', V(A, H + 1.8, Z), 'cold'], ['Ours, empty', V(Bx, H + 1.8, Z), 'ok']];
  }
  // ---- noise: a wall of loudspeakers, and rings of sound in both halls
  {
    const N = 1 / v.noise.energy, spk = (n, x) => { const k = Math.ceil(n), f = (i) => Math.min(1, n - i), at = (i, o, y, z) => o.position.set(x + (i % 5 - (Math.min(k, 5) - 1) / 2) * 2.1, Math.floor(i / 5) * 3.1 * 1 + y, Z + z); return group(many(new THREE.BoxGeometry(1.9, 2.9, 1.6), 'rack', k, (i, o) => { at(i, o, 1.45 * f(i), 0); o.scale.set(1, f(i), 1); }), ...[[0.62, 0.95], [0.36, 2.15]].map(([r, y]) => { const q = many(new THREE.CylinderGeometry(r, r * 0.6, 0.2, 24).rotateX(Math.PI / 2), 'hivis', Math.floor(n), (i, o) => at(i, o, y, 0.82)); return q; })); };
    const a = spk(N, A), c = spk(1, Bx), rings = [];
    for (const [x, amp, y] of [[X0, 1, 6], [0, v.noise.energy, 5.45]]) for (let i = 0; i < 12; i++) { const m = own(amp === 1 ? 'hot' : 'cold', { basic: true, opacity: 0.6 }), o = new THREE.Mesh(new THREE.TorusGeometry(1, 0.034, 5, 48).rotateX(Math.PI / 2), m); o.position.set(x + (i % 3 - 1) * 11, y, (i % 2 ? 9 : -9)); o.userData = { amp, i, y }; rings.push(o); }
    const s = scene('noise', a, c, ...rings);
    s.step = (u, t, calm) => { a.scale.setScalar(1); const open = smooth(B.open); for (const o of rings) { const { amp, i, y } = o.userData, e = calm ? ((i * 0.31) % 1) * 0.8 + 0.15 : (t * 0.55 + i * 0.29) % 1, r = 1 + e * 11; o.scale.set(r, 8 + amp * 14, r); o.position.y = y + 8 * open + 2.9; o.material.opacity = u * (1 - e) * (amp === 1 ? 0.85 : 0.3); o.visible = amp === 1 || i % 3 === 1; } };
    s.tags = [[`${N.toFixed(1)} times the sound energy`, V(A, 10.4, Z), 'hot'], ['Our hall', V(Bx, 4, Z), 'ok']];
  }
  // ---- carbon: heaps of concrete, true volume
  {
    const heap = (x, m3, m) => { const r = coneRadius(m3), H = r * 0.62, geo = new THREE.ConeGeometry(r, H, 40, 10), p = geo.attributes.position; for (let i = 0; i < p.count; i++) { const q = Math.hypot(p.getX(i), p.getZ(i)), k = 1 + 0.045 * Math.sin(Math.atan2(p.getZ(i), p.getX(i)) * 7 + q * 1.7); p.setX(i, p.getX(i) * k); p.setZ(i, p.getZ(i) * k); } geo.computeVertexNormals(); const o = group(new THREE.Mesh(geo, own(m, { roughness: 1 })), many(new THREE.IcosahedronGeometry(0.42), m, 90, (i, e) => { const a = i * 2.4, q = r * (0.35 + 0.72 * Math.abs(Math.sin(i * 5.7))); e.position.set(Math.cos(a) * q, Math.max(0.15, H * (1 - q / r)) - H / 2, Math.sin(a) * q); e.rotation.set(i, i, i); e.scale.setScalar(0.5 + (i % 4) * 0.25); })); o.children[0].castShadow = o.children[0].receiveShadow = true; o.position.set(x, 0, Z); o.H = H; return o; };
    const a = heap(A - 1, v.carbon.otherPile, 0xa9a69c), c = heap(Bx, v.carbon.oursPile, 0xe6e2d8), s = scene('carbon', a, c, person(A + 11, 0, Z + 6, 0), person(Bx + 8, 0, Z + 4, 0));
    s.step = (u) => { for (const o of [a, c]) { o.scale.setScalar(Math.max(Math.cbrt(u), 0.01)); o.position.y = (o.H / 2) * o.scale.y; } };
    s.tags = [[`${Math.round(v.carbon.otherPile)} m³ of concrete`, V(A, a.H + 0.8, Z), 'hot'], [`${Math.round(v.carbon.oursPile)} m³`, V(Bx, c.H + 0.8, Z), 'ok']];
  }
  // ---- cold: the same three tanks, then the ones water would still need
  {
    const each = v.cold.oursTank / 3, r = 1.63, H = each / (Math.PI * r * r), fill = [], tank = (x, z, ghost) => group(cyl(r + 0.08, H, own('glass', { opacity: ghost ? 0.3 : 0.24, roughness: 0.1 }), x, 0.25, z, r + 0.08, 32), cyl(r + 0.14, 0.25, ghost ? own(0xffffff, { opacity: 0.6 }) : mat('concrete'), x, 0, z, r + 0.14, 32), cyl(r + 0.12, 0.12, ghost ? own(0xffffff, { opacity: 0.6 }) : mat('steel'), x, H + 0.25, z, r + 0.12, 32));
    const kids = [], put = (x, salt) => { for (let i = 0; i < 3; i++) { const q = cyl(r, 1, own(salt ? 0xf2f8fb : 'cold', { roughness: 0.3, glow: salt ? 0 : 0.2 }), x + (i - 1) * 3.9, 0, Z, r, 32); fill.push([q, salt]); kids.push(q, tank(x + (i - 1) * 3.9, Z)); } }; put(A, false); put(Bx, true);
    const ghosts = group(), extra = v.cold.otherTank / each - 3; for (let i = 0; i < Math.ceil(extra); i++) { const x = A - 7.8 - Math.floor(i / 2) * 3.9, z = Z - (i % 2) * 4.1; ghosts.add(tank(x, z, true)); }
    const post = (x) => { const q = sign('0:00', { w: 6, h: 2, bg: '#10222b', ink: '#ffd21f', size: 0.8 }); q.position.set(x, 6.4, Z + 0.4); kids.push(q, box(0.16, 5.4, 0.16, 'steel', x, 0, Z + 2.2)); q.position.z = Z + 2.2; return q; }, c1 = post(A), c2 = post(Bx), s = scene('cold', ...kids, ghosts); let shown = '';
    const mmss = (m) => `${Math.floor(m + 1e-6)}:${String(Math.floor(((m + 1e-6) % 1) * 60)).padStart(2, '0')} min`;
    s.secs = 7; s.step = (u) => { const m = v.cold.ours * u, k = [1 - Math.min(1, m / v.cold.other), 1 - u]; for (const [q, salt] of fill) { const e = Math.max(k[+salt], 0.004); q.scale.y = H * e; q.position.y = 0.25 + (H * e) / 2; } ghosts.visible = m >= v.cold.other; const a = mmss(Math.min(m, v.cold.other)), c = mmss(m); if (a + c !== shown) { shown = a + c; c1.text(a); c2.text(c); } };
    s.tags = [['Plain water', V(A, 8, Z), 'cold'], ['Melting salt', V(Bx, 8, Z), 'ok']];
  }

  let now = null, u = 0;
  return {
    group: g, building: b,
    show(k, calm) { for (const s of Object.values(show)) s.s.visible = false; now = show[k]; now.s.visible = true; u = calm ? 1 : 0; now.step(u, 0, calm); return now.tags; },
    tick(dt, t, calm) {
      const k = smooth(B.open), s = 1 - smooth(B.open * 1.8); up.position.y = 8 * k; roof.position.y = 17 * k;
      for (const i of [0, 1]) { walls[i].scale.y = Math.max(s, 0.001); walls[i].visible = s > 0.01; }
      steam.forEach((p) => p.tick(calm ? 0 : dt));
      if (now) { u = now.secs ? Math.min(1, u + dt / now.secs) : damp(u, 1, 2.2, dt); now.step(calm ? 1 : u, t, calm); }
    },
  };
}
