// Open up: lift the building apart by hand, see one system at a time, and press anything to learn what it is.
const PARTS = {
  soil: ['The ground', 'Water-bearing sand 25 m down takes most of the heat.', 'sinks'],
  piles: ['Energy piles', '200 foundation piles that also carry heat into the ground.', 'sinks'],
  wells: ['Wells', 'One well brings cool groundwater up. The other sends it back a little warmer.', 'sinks'],
  slab: ['Ground slab', 'Sits on the energy piles.', 'sinks'],
  columns0: ['Columns', 'They carry less than half the usual weight.', 'frame'],
  columns1: ['Upper columns', 'One line of five. The roof spans the rest.', 'roof'],
  collars: ['Column collars', 'Memory-steel rings that stop the floor tearing around a column.', 'collar'],
  floor1: ['Arch floor', 'A thin concrete arch, pulled tight by warm steel.', 'floor'],
  racks0: ['Computer racks', 'Cooled by water, right at the chips.', 'racks'], racks1: ['Computer racks', 'Cooled by water, right at the chips.', 'racks'],
  power0: ['Power cabinets', 'They feed the racks from trays overhead.', 'racks'], power1: ['Power cabinets', 'They feed the racks from trays overhead.', 'racks'],
  pipes0: ['Coolant pipes', 'Orange is hot water leaving the racks. Blue is cold water coming back.', 'cooling'], pipes1: ['Coolant pipes', 'Orange is hot water leaving the racks. Blue is cold water coming back.', 'cooling'],
  ducts0: ['Air ducts', 'Small, because water does most of the cooling.', 'venturi'], ducts1: ['Air ducts', 'Small, because water does most of the cooling.', 'venturi'],
  control: ['Control room', 'Every change to the building has to pass the gate.', 'gate'],
  wallFront: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'], wallRight: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'],
  wallBack: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'], wallLeft: ['Wall', 'Concrete, insulation and a liner that soaks up sound and heat.', 'wall'],
  roof: ['Vaulted roof', 'Two shallow arches held by a string, with panels that send heat to the sky.', 'roof'],
  chiller: ['Heat-driven chiller', 'Makes cold from the servers’ own waste heat.', 'cooling'],
  pcm: ['Cold battery', 'Keeps the racks cool through a power cut.', 'store'],
  basalt: ['Hot rocks', 'Store heat in crushed basalt.', 'basalt'],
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
    const { building, world, ui, kit } = ctx, { h, slider, choice, button, row } = ui;
    const el = ctx.sheet({ title: 'Open it up', lede: 'Slide to lift the roof and the upper floor. Press any part to find out what it is.' });
    const name = h('b'), text = h('p'), more = h('div'), card = h('div.verdict', { 'aria-live': 'polite' }, h('div', name, text, more));
    let spot = null;
    const say = (id, at) => {
      const p = PARTS[id]; if (!p) return;
      name.textContent = p[0]; text.textContent = p[1];
      more.replaceChildren(row(button(p[2] === 'build' ? 'See it built' : 'Go and play with it', () => ctx.go(p[2]), { kind: 'main' })));
      if (at) { spot?.remove(); spot = here.tag(p[0], at, { solid: true, prio: 20 }); }
      ctx.sound.play('tick');
    };
    name.textContent = 'Nothing picked yet'; text.textContent = 'Press the roof, a pipe, a rack, the ground.';
    const show = (k) => {
      const keep = SYSTEMS[k];
      building.isolate(keep ? { ghost: building.names().filter((n) => !keep.includes(n) && !PLACE.includes(n)), soil: k === 'water' || k === 'bones' ? 0.25 : 1 } : {});
      beads.forEach((b) => { b.visible = k === 'water'; });
      spot?.remove(); spot = null; listen(keep);
    };
    // Faded parts do not catch the pointer, so what is behind them can be pressed
    let off = [];
    function listen(keep) {
      off.splice(0).forEach((f) => f());
      for (const id of keep ?? Object.keys(PARTS)) if (PARTS[id]) off.push(here.onClick(building.parts[id].g, (hit) => say(id, hit.point.clone())));
    }
    el.append(h('div.try',
      slider({ label: 'How far open', min: 0, max: 100, value: 70, format: (v) => (v < 3 ? 'closed' : v > 97 ? 'all the way' : `${Math.round(v)}%`), onInput: (v) => { spot?.remove(); spot = null; ctx.open(v / 100); } }),
      choice({ label: 'Show me', options: [['all', 'Everything'], ['bones', 'Bones'], ['water', 'Water'], ['air', 'Air'], ['power', 'Power']], value: 'all', onChange: show }),
      card));
    // Water beads for the yard, which does not move when the building opens
    const Y = building.flows.yard;
    const beads = [[Y.hotOut, 'hot'], [Y.coldBack, 'cold'], [Y.toStore, 'cold'], [Y.toWell, 'warm'], [Y.fromWell, 'cool']].map(([p, color]) => kit.flow(p, { color, size: 0.34, gap: 2.6, speed: 4 }));
    beads.forEach((b) => { b.visible = false; world.scene.add(b); here.every((dt) => b.visible && b.tick(dt)); here.leave(() => { b.removeFromParent(); kit.dispose(b); }); });
    listen();
    ctx.open(0.7);
    const far = innerWidth <= 760 ? 1.75 : 1;
    world.flyTo({ pos: [2 + 86 * far, 9 + 49 * far, 104 * far], target: [2, 9, 0], fov: 30, time: 1.6 });
  },
  exit() {},
};
