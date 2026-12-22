// Open up: lift the building apart by hand, see one system at a time, and press anything to learn what it is.
import { bands } from './tour.js';

const PARTS = {
  soil: ['The ground', 'Water-bearing sand 25 m down takes most of the heat.', 'sinks'],
  piles: ['Energy piles', '200 foundation piles that also carry heat into the ground.', 'sinks'],
  wells: ['Wells', 'One well brings cool groundwater up. The other sends it back a little warmer. It would take several of each, and a permit.', 'sinks'],
  slab: ['Ground slab', 'It sits on the energy piles. How the two join is not designed yet.', 'sinks'],
  columns0: ['Columns', 'They hold up a structure about a third as heavy as usual, plus the racks.', 'frame'],
  columns1: ['Upper columns', 'One line of five. The roof spans the rest.', 'roof'],
  collars: ['Column collars', 'Memory-steel rings that stop the floor tearing around a column.', 'collar'],
  floor1: ['Arch floor', 'A thin concrete arch, pulled tight by warm steel. Small ducts and pipes pass through its ribs. The big ones run below.', 'floor'],
  racks0: ['Computer racks', 'Cooled by water, right at the chips.', 'racks'], racks1: ['Computer racks', 'Cooled by water, right at the chips.', 'racks'],
  power0: ['Power cabinets', 'They feed the racks from trays overhead.', 'racks'], power1: ['Power cabinets', 'They feed the racks from trays overhead.', 'racks'],
  pipes0: ['Coolant pipes', 'Orange is hot water leaving the racks. Blue is cold water coming back.', 'cooling'], pipes1: ['Coolant pipes', 'Orange is hot water leaving the racks. Blue is cold water coming back.', 'cooling'],
  ducts0: ['Air ducts', 'One air unit on each floor feeds two mains over the aisles and small branches. Water does most of the cooling.', 'venturi'], ducts1: ['Air ducts', 'One air unit on each floor feeds two mains over the aisles and small branches. Water does most of the cooling.', 'venturi'],
  control: ['Control room', 'Every change to the building has to pass the gate.', 'gate'],
  wallFront: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'], wallRight: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'],
  wallBack: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'], wallLeft: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'],
  roof: ['Vaulted roof', 'Two shallow arches held by a string, with panels that send heat to the sky. It is meant to carry plant too, and none is laid out yet.', 'roof'],
  chiller: ['Heat-driven chiller', 'Makes cold from the servers’ own waste heat.', 'cooling'],
  pcm: ['Cold battery', 'Keeps the racks cool through a power cut.', 'store'],
  basalt: ['Hot rocks', 'An idea: two tanks of crushed basalt that store heat. Nothing uses that heat yet, so they are not connected.', 'basalt'],
  plinths: ['Pumps and generators', 'They stand on memory-steel springs so the hum stays outside.', 'vibration'],
  yardpipes: ['Yard pipes', 'Hot water out to the chiller, cold water back.', 'cooling'],
  substation: ['Substation', 'Where the grid comes in.', 'racks'],
  fab: ['Workshop', 'The unfinished work, in the open.', 'workshop'],
  truck: ['Floor delivery', 'Twenty-five floor pans nest on one truck.', 'build'],
};
const SYSTEMS = {
  all: null,
  bones: ['slab', 'columns0', 'columns1', 'collars', 'floor1', 'roof', 'piles'],
  water: ['pipes0', 'pipes1', 'chiller', 'pcm', 'yardpipes', 'wells', 'piles'],
  air: ['ducts0', 'ducts1'],
  power: ['substation', 'power0', 'power1', 'racks0', 'racks1', 'control'],
};
const PLACE = ['soil', 'site', 'trees'];

export default {
  id: 'open', name: 'Open up', hook: 'Lift the building apart and press any part',
  enter(here, ctx) {
    const { building, world, ui, kit } = ctx, { h, slider, choice, button, row, fmt } = ui, { THREE } = kit, cool = ctx.facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling;
    const INTRO = {
      all: ['Nothing picked yet', 'Press the roof, a pipe, a rack, the ground.'],
      bones: ['What holds it up', 'Two arched roofs and an arched floor rest on slim columns. The columns stand on 200 piles. The part that carries the floor across to the columns is not designed yet, so it is not drawn.'],
      water: ['How the heat gets out', 'Orange is hot and blue is cold. Water leaves the racks hot, runs the chiller, and leaves its heat in the ground.'],
      air: ['What the air does', `Water takes ${fmt((cool.Q_liquid_w45_MW / cool.P_it_MW) * 100)}% of the heat straight off the chips. A cold-water door on each rack catches the rest, so the ducts have little to carry. The rack doors are not drawn, and nobody has sized the ducts.`],
      power: ['Where the power goes', 'It comes in at the substation, passes through the cabinets, and runs along trays above the racks.'],
    };
    const el = ctx.sheet({ title: 'Open it up', lede: 'Slide to lift the roof and the upper floor. Press any part to find out what it is.' });
    const name = h('b'), text = h('p'), more = h('div'), card = h('div.verdict', { 'aria-live': 'polite' }, h('div', name, text, more));
    const LOOK = kit.V(86, 49, 104).normalize(), view = () => world.flyTo({ pos: kit.V(3, 9, 0).addScaledVector(LOOK, innerWidth <= 760 ? 222 : 123), target: [3, 9, 0], time: 1.6 });
    let spot = null, system = 'all', off = [];
    const unspot = () => { spot?.remove(); spot = null; };
    const listen = (ids) => { off.splice(0).forEach((f) => f()); for (const id of ids) if (PARTS[id]) off.push(here.onClick(building.parts[id].g, (hit) => say(id, hit.point.clone()))); };
    /** Show one system, or everything. Faded parts do not catch the pointer, so what is behind them can be pressed. */
    function show(k) {
      const keep = SYSTEMS[k], ids = keep ?? Object.keys(PARTS); system = k; unspot();
      building.isolate(keep ? { ghost: building.names().filter((n) => !keep.includes(n) && !PLACE.includes(n)), soil: k === 'water' || k === 'bones' ? 0.25 : 1 } : {});
      beads.forEach((b) => { b.visible = b.system === k; });
      listen(ids); fill(ids);
      [name.textContent, text.textContent] = INTRO[k]; more.replaceChildren();
    }
    /** Pick a part: it stays solid, the rest fades, and the panel says what it is. */
    function say(id, at) {
      const p = PARTS[id], same = Object.keys(PARTS).filter((k) => PARTS[k][0] === p[0]);
      name.textContent = p[0]; text.textContent = p[1]; list.value = p[0]; unspot();
      more.replaceChildren(row(button(p[2] === 'build' ? 'See it built' : 'Go and play with it', () => ctx.go(p[2]), { kind: 'main' }), button('Bring back the rest', () => { show(system); view(); })));
      building.isolate(id === 'soil' ? {} : { ghost: building.names().filter((n) => !same.includes(n) && !PLACE.includes(n)), soil: id === 'piles' || id === 'wells' ? 0.25 : 1 });
      beads.forEach((b) => { b.visible = same.includes(b.on); });
      if (!at) { // picked from the list: go and find it
        const b = new THREE.Box3().setFromObject(building.parts[id].g), mid = b.getCenter(kit.V()), far = Math.max(45, 2.1 * b.getSize(kit.V()).length()) * (innerWidth <= 760 ? 1.3 : 1);
        at = mid.clone(); at.y = id === 'soil' ? 0 : b.max.y; if (id === 'wells') at.set(56, 2.3, 26);
        world.flyTo({ pos: mid.clone().addScaledVector(LOOK, far), target: mid, time: 1.2 });
      }
      spot = here.tag(p[0], at, { solid: true, prio: 20 }); ctx.sound.play('tick');
    }
    const list = h('select.btn', { 'aria-label': 'Pick a part', onChange: () => { const id = Object.keys(PARTS).find((k) => PARTS[k][0] === list.value); if (id) say(id); else show(system); } });
    list.style.cssText = 'width:100%;padding:0 12px;background:var(--paper);color:var(--ink);font:600 16px Barlow,sans-serif';
    const fill = (ids) => list.replaceChildren(h('option', { value: '' }, 'Or pick a part from the list'), ...[...new Set(ids.filter((id) => PARTS[id]).map((id) => PARTS[id][0]))].map((n) => h('option', { value: n }, n)));
    el.append(h('div.try',
      slider({ label: 'How far open', min: 0, max: 100, value: 70, format: (v) => (v < 3 ? 'closed' : v > 97 ? 'all the way' : `${Math.round(v)}%`), onInput: (v) => { unspot(); ctx.open(v / 100); } }),
      choice({ label: 'Show me', options: [['all', 'Everything'], ['bones', 'Bones'], ['water', 'Water'], ['air', 'Air'], ['power', 'Power']], value: 'all', onChange: show }),
      card, list), ui.note('Left out of this drawing: stairs, fire exits, sprinklers, a battery room, toilets, pile caps and drains.'));

    // Water, air and power on the move. Each run belongs to a part, so it rides up with it.
    const beads = [], Y = building.flows.yard, HOT = 0xffe0c2, COLD = 0xcfeaff, WATER = { gap: 2.6, speed: 4, stretch: 1 };
    function run(kind, on, pts, color, o, r) {
      const b = kit.flow(pts, { color, ...o }); if (r) bands(kit, b, r, 0.6);
      Object.assign(b, { system: kind, on, visible: false }); b.userData.keep = true; building.parts[on].g.add(b); beads.push(b);
      here.leave(() => { b.removeFromParent(); b.geometry.dispose(); b.material.dispose(); });
    }
    for (const [p, color] of [[Y.hotOut, HOT], [Y.coldBack, COLD], [Y.toStore, COLD], [Y.toWell, HOT], [Y.fromWell, COLD]]) run('water', 'yardpipes', p, color, WATER, 0.27);
    for (const k of [0, 1]) {
      for (const p of building.flows[`hot${k}`]) run('water', `pipes${k}`, p, HOT, WATER, 0.16);
      for (const p of building.flows[`cold${k}`]) run('water', `pipes${k}`, p, COLD, WATER, 0.16);
      building.flows[`air${k}`].forEach((p, i) => run('air', `ducts${k}`, p, 'cold', i < 2 ? { gap: 2.6, speed: 5, stretch: 1 } : { gap: 1.5, speed: 4, stretch: 1 }, i < 2 ? 0.38 : 0.13));
      for (const z of [-13.5, -4.5, 4.5, 13.5]) run('power', `power${k}`, [[-23, 3.75, z], [10, 3.75, z]], 'hivis', { size: 0.2, gap: 2.2, speed: 9, stretch: 2.6 });
    }
    here.every((dt) => { if (!world.calm) for (const b of beads) if (b.visible) b.tick(dt); });

    show('all'); ctx.open(0.7); view();
  },
  exit() {},
};
