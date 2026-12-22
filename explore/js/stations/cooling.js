import * as M from '../models/cooling.js';

export default {
  id: 'cooling', zone: 'cool', el: ['H1'], prio: 9,
  pin: [36, 4.6, -6], name: 'Cooling run by heat', hook: 'Switch on the servers and watch their heat make the cold',
  title: 'The servers’ own heat runs the cooling',
  lede: 'The little packets of beads in a shoe box pull water out of the air. Here a tank full of them pulls vapour off water, and that chills the water. Hot water from the servers then dries the beads so they can start again. There is no compressor.',
  view: { pos: [47.6, 9.2, 19.2], target: [36.0, 2.55, -5.2] },
  isolate: { hide: ['trees', 'people', 'pcm', 'plinths', 'chiller', 'yardpipes', 'basalt'] },
  value: [
    { big: '85% less', label: 'electricity for cooling than a basic chiller (COP 3): 0.54 MW against 3.60', was: 'Against a good one (COP 6): 72% less' },
    { big: '1.074', label: 'PUE: watts the site draws for each watt the servers use', was: 'With the basic chiller: 1.38. Power supply losses are left out of both' },
    { big: '0 litres', label: 'of drinking water evaporated to get rid of heat', was: 'Cooling towers: 158 million litres a year. Chillers cooled by air: none' },
  ],
  site: [
    { h: 'What you would install', p: 'Steel vessels in a frame on a concrete pad. Inside are two beds of silica gel wrapped round finned tubes, with a cold tank below and a warm tank above. From the outside it is flanged pipes, valves and insulation.' },
    { h: 'What is different on the job', p: 'There is no compressor, no large motor and no refrigerant gas to handle. The vessels work under vacuum, so every weld and flange has to be leak tight and tested. The pipes bring it hot water from the racks as well as taking chilled water back.' },
    { h: 'Why it matters to the owner', p: 'The grid connection sets how many servers a site can run. In the model this cooling needs 3.06 MW less from the grid than a basic chiller does. On the same cable that is room for 2.85 to 2.96 MW more servers. Against a better chiller the gain is smaller.' },
  ],
  hood: [
    { h: 'Two beds, taking turns', p: 'Water at 58 °C from the cold plates heats one bed. The gel lets go of its vapour, which turns back to water in the warm tank on top. The other bed is dry and kept cool, so it draws vapour from the cold tank below. Evaporation takes heat with it, and the water in that tank’s tubes leaves at 15 to 18 °C. Then the valves swap the beds over.' },
    { h: 'When does it cool itself?', p: 'Liquid catches a share α of the server load P. The rest goes into the air, together with a fixed heat q from walls, roof and lights. Each unit of drive heat makes COP = 0.62 units of cold.' },
    { eq: 'cold needed   = (1 − α)·P + q\ncold possible = COP·α·P\nq = 0.0127 MW (walls, roof) + 0.2 MW (lights, other)' },
    'With no fixed heat, the load cancels out and only the share matters:',
    { eq: 'α* = 1/(1 + COP) = 61.73%' },
    'With fixed heat there is also a smallest load:',
    { eq: 'P_min = q / ((1 + COP)·α − 1)\n      = 0.564 MW at α = 85%' },
    { h: 'Electricity', p: 'The pumps still need power. The model charges 1 unit of electricity for every 28 units of heat moved to the ground, plus 0.195 MW for the plant. The ordinary chiller moves 3 units of heat for each unit of electricity, plus 0.27 MW. That 3 is its COP, and the slider takes it up to 6.' },
    { eq: 'PUE = (servers + cooling + 0.2 MW other) / servers\nours:     (10 + 0.539 + 0.2) / 10 = 1.074\nordinary: (10 + 3.603 + 0.2) / 10 = 1.380' },
    { h: 'Water', p: 'The 158 million litres is 1.8 litres for each kWh the servers use, over a year at full load. Both that rate and our own zero are typed into the upstream model. It charges the ordinary site for towers and for a COP of 3 together. In practice a COP of about 3 goes with chillers cooled by air, which use no water, and towers go with a COP of 5 or 6.' },
    { h: 'What is drawn and what is computed', p: 'Every number in the panel is computed as you move the sliders. The beads, the colours and the speed of the swap are drawn, and the swap is far faster than life. The racks stand outside only for this picture. The machine is laid out so you can see both beds at once.' },
  ],
  sure: [
    { h: 'What we are assuming', p: '' }, { list: ['The ordinary site runs compressors on all 10 MW of heat. The same warm-water servers with plain dry coolers (big radiators with fans) would also need far less than 3.6 MW. Nobody here has worked that case out, and it is the comparison to ask for.', 'Losses in the power supply, such as transformers and batteries, are not counted in either building. A real PUE would be higher.', 'The 0.62 is a stated value in the upstream model. It is not computed there and nobody has measured it for this design.', 'The machine keeps its 0.62, its 58 °C water and its 85% catch at every load. A real one may not at low load.', 'The 0.2 MW of lights and other loads stays on when the servers idle, and all of it ends up as heat in the hall.', 'The fixed heat leaves out sunshine, fresh air and people. Each would raise the smallest load.', 'The heat has somewhere cool to go. [That part](#sinks) has a hard limit of its own.'] },
    { h: 'What would prove us wrong', p: 'Run one machine on 58 °C water with 30 °C cooling water and measure the cold it makes. Below 0.62 the thresholds here all rise.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'heat flows, COP, both PUE values'], ['aska-physical/funi-frame', 'verify.py', 'pump and chiller electricity'], ['aska-physical/optifab', 'docs/MODEL.md', 'sections 1 and 3, the load floor']],

  setup({ kit, ui, sound, facts, done, building, world, calm }) {
    const { view } = this;
    const { THREE, V, own, mat, box, cyl, group, pipe, path, many, flow, puffs, heat, clamp, damp, C, sign } = kit;
    const d = facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, FULL = d.P_it_MW, GRID = M.ourSupply(FULL);
    const O = V(37, 0, -6), g = group(); g.position.copy(O); // everything below is measured from the middle of the pad
    const glass = (c) => mat(c, { opacity: 0.3, roughness: 0.15 }), PI = Math.PI;

    /** A drum with a window cut in the side that faces the camera. Stands on y = 0, or lies along x. */
    function drum(r, len, open, lie, outside = 'white', inside = 0xcdd6d9) {
      const a = open / 2, L = 2 * PI - open, t = 0.07, two = (c) => mat(c, { side: THREE.DoubleSide });
      const wall = (q, m) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(q, q, len, 44, 1, true, a, L), m); o.position.y = len / 2; o.receiveShadow = true; return o; };
      const o = group(wall(r, two(outside)), wall(r - t, two(inside)));
      o.children[0].castShadow = true;
      for (const y of [0, len]) { const e = new THREE.Mesh(new THREE.RingGeometry(r - t, r, 44, 1, a - PI / 2, L).rotateX(-PI / 2), two('steel')); e.position.y = y; o.add(e, cyl(r + 0.09, 0.09, 'steel', 0, y ? len - 0.02 : -0.07, 0, r + 0.09, 44)); }
      for (const s of [-1, 1]) { const e = box(t + 0.03, len, 0.05, 'steel', Math.sin(s * a) * (r - t / 2), 0, Math.cos(a) * (r - t / 2)); e.rotation.y = s * a; o.add(e); }
      const bolts = Math.round(r * 16); o.add(many(new THREE.CylinderGeometry(0.03, 0.03, 0.06, 6), 'carbon', bolts * 2, (i, q) => { const b = (i / bolts) * 2 * PI; q.position.set(Math.cos(b) * (r + 0.045), i < bolts ? 0.05 : len + 0.09, Math.sin(b) * (r + 0.045)); }));
      if (lie) { o.rotation.z = PI / 2; o.position.x = len / 2; const w = group(o); return w; }
      return o;
    }

    // ------------------------------------------------------------- pad and frame
    const pad = group(box(8.4, 0.3, 4.4, 'concrete')); g.add(pad);
    const gel = group(), comp = group(); g.add(gel, comp);
    gel.add(many(new THREE.BoxGeometry(0.16, 5.6, 0.16), 'steel', 4, (i, q) => q.position.set(i % 2 ? 3.75 : -3.75, 3.1, i < 2 ? -1.45 : 1.2)),
      many(new THREE.BoxGeometry(7.6, 0.14, 0.14), 'steel', 4, (i, q) => q.position.set(0, i % 2 ? 4.72 : 2.12, i < 2 ? -1.45 : -1.3)));

    // ----------------------------------------------------- cold tank and warm tank
    const evap = drum(0.78, 6.8, 1.9, true); evap.position.set(0, 1.22, 0);
    const cond = drum(0.62, 6.8, 1.9, true); cond.position.set(0, 5.35, 0);
    gel.add(evap, cond);
    gel.add(many(new THREE.CylinderGeometry(0.065, 0.065, 6.6, 10).rotateZ(PI / 2), 'cold', 6, (i, q) => q.position.set(0, 0.98 + Math.floor(i / 3) * 0.24, 0.42 - (i % 3) * 0.28)));
    const pool = box(6.6, 0.26, 1.05, own(0x7cc9f0, { opacity: 0.6, roughness: 0.1 }), 0, 0.66, 0); gel.add(pool);
    gel.add(many(new THREE.CylinderGeometry(0.055, 0.055, 6.6, 10).rotateZ(PI / 2), 'warm', 5, (i, q) => q.position.set(0, 5.18 + (i % 2) * 0.24, 0.34 - i * 0.14)));
    for (const x of [-2.6, 2.6]) gel.add(box(0.5, 0.42, 1.3, 'steel', x, 0.28, -0.05));

    // -------------------------------------------------------------------- two beds
    const X = [-1.85, 1.85], beds = [], NX = 15, NY = 12, NZ = 3, N = NX * NY * NZ, mix = new THREE.Color(), DRY = new THREE.Color(0xffe2a6), WET = new THREE.Color(0x1f6fc4), HOTGEL = new THREE.Color(0xff8a3a);
    const wiggle = (x, z = 0.72) => { const p = [[x - 1.0, 2.05, 1.35], [x - 1.0, 2.62, z]]; for (let k = 0; k < 4; k++) { const y = 2.62 + k * 0.42, s = k % 2 ? 1 : -1; p.push([x + s * 0.95, y, z], [x - s * 0.95, y, z]); } p.push([x - 0.95, 4.35, z], [x - 0.95, 4.5, 0.2]); return p; };
    X.forEach((x, b) => {
      const shell = drum(1.32, 1.98, 2.15, false); shell.position.set(x, 2.32, 0); shell.rotation.y = 0.12; gel.add(shell);
      const seeds = [];
      const grains = many(new THREE.IcosahedronGeometry(0.108, 0), own(0xffffff, { roughness: 0.35 }), N, (i, q) => {
        const ix = i % NX, iy = Math.floor(i / NX) % NY, iz = Math.floor(i / NX / NY), j = (k) => (((i * 97 + k * 31) % 17) / 17 - 0.5) * 0.07;
        const z = 0.5 - iz * 0.17 + j(1), w = Math.sqrt(1.2 ** 2 - z * z); q.position.set(x + ((ix + 0.5) / NX * 2 - 1) * (w - 0.05), 2.5 + iy * 0.15 + j(2) * 0.6, z); q.rotation.set(i, i * 1.7, 0);
        seeds.push(iy / (NY - 1));
      });
      grains.castShadow = false;
      const core = box(2.1, 1.85, 0.5, 'concreteDark', x, 2.4, -0.22), tubeMat = own('warm', { roughness: 0.4 });
      const coil = wiggle(x), tube = pipe(coil, 0.075, tubeMat, 8);
      const fins = many(new THREE.TorusGeometry(0.1, 0.018, 5, 12).rotateY(PI / 2), 'galv', 44, (i, q) => q.position.set(x - 0.8 + (i % 11) * 0.16, 2.62 + Math.floor(i / 11) * 0.42, 0.72));
      gel.add(grains, core, tube, fins);
      // vapour ducts with their valves, and the vapour itself
      const plates = [];
      for (const [y0, h] of [[1.86, 0.44], [4.3, 0.5]]) { gel.add(cyl(0.34, h, glass('glass'), x, y0, 0.32), cyl(0.38, 0.05, 'steel', x, y0, 0.32), cyl(0.38, 0.05, 'steel', x, y0 + h - 0.05, 0.32)); const p = cyl(0.3, 0.035, 'hivis', 0, -0.017, 0), q = group(p, cyl(0.03, 0.8, 'steel', 0, -0.4, 0)); q.children[1].rotation.x = PI / 2; q.children[1].position.set(0, 0, 0.1); q.position.set(x, y0 + h / 2, 0.32); gel.add(q); plates.push(q); }
      const soak = flow([[x, 1.25, 0.6], [x, 1.9, 0.52], [x, 2.5, 0.75], [x, 4.0, 0.82]], { color: 0xffffff, size: 0.055, gap: 0.2, speed: 0.9, stretch: 1.2 });
      const soak2 = flow([[x + 0.45, 1.2, 0.62], [x + 0.12, 1.9, 0.5], [x + 0.55, 2.6, 0.78], [x + 0.6, 3.6, 0.8]], { color: 0xffffff, size: 0.05, gap: 0.24, speed: 0.75, stretch: 1.2 });
      const dry = flow([[x, 2.6, 0.82], [x, 4.0, 0.75], [x, 4.6, 0.5], [x, 5.35, 0.5]], { color: 0xfff1d6, size: 0.055, gap: 0.2, speed: 0.9, stretch: 1.2 });
      const dry2 = flow([[x - 0.5, 2.9, 0.8], [x - 0.35, 3.9, 0.76], [x - 0.12, 4.6, 0.5], [x - 0.5, 5.3, 0.5]], { color: 0xfff1d6, size: 0.05, gap: 0.24, speed: 0.75, stretch: 1.2 });
      gel.add(soak, soak2, dry, dry2);
      const hit = box(2.7, 2.2, 0.4, own(0xffffff, { opacity: 0 }), x, 2.2, 1.1); hit.material.depthWrite = false; gel.add(hit);
      beds.push({ x, wet: b ? 0.08 : 0.92, grains, seeds, tubeMat, plates, soak: [soak, soak2], dry: [dry, dry2], coil, hit, tint: 0 });
    });

    // ------------------------------------------------------------------- the racks
    const RX = -8.7, racks = group(); g.add(racks);
    racks.add(box(1.9, 0.3, 4.4, 'concrete', RX, 0, -0.35));
    const { side, face } = building.rackMats, shut = many(new THREE.BoxGeometry(1.15, 2.35, 1.2), 'rack', 2, (i, q) => { q.position.set(RX, 1.475, -0.55 - i * 1.24); q.rotation.y = PI / 2; });
    shut.material = [side, side, side, side, face, face]; racks.add(shut);
    const chip = own('hot', { glow: 0.7 }), hazeMat = own(0xe02a10, { opacity: 0.001 }), doorMat = own('cold', { roughness: 0.4 });
    racks.add(box(1.2, 0.06, 1.15, 'rack', RX, 0.3, 0.7), box(1.2, 0.06, 1.15, 'rack', RX, 2.59, 0.7), box(1.2, 2.35, 0.04, 'rack', RX, 0.3, 0.13),
      many(new THREE.BoxGeometry(0.05, 2.35, 0.05), 'steel', 4, (i, q) => q.position.set(RX + (i % 2 ? 0.57 : -0.57), 1.475, i < 2 ? 0.16 : 1.25)),
      many(new THREE.BoxGeometry(1.08, 0.035, 1.05), 'galv', 7, (i, q) => q.position.set(RX, 0.46 + i * 0.3, 0.7)),
      many(new THREE.BoxGeometry(0.22, 0.07, 0.3), chip, 28, (i, q) => q.position.set(RX - 0.32 + (i % 2) * 0.42, 0.51 + Math.floor(i / 4) * 0.3, 0.42 + (Math.floor(i / 2) % 2) * 0.55)),
      many(new THREE.BoxGeometry(0.09, 0.09, 0.95), 'leaf', 7, (i, q) => q.position.set(RX - 0.47, 0.52 + i * 0.3, 0.7)),
      many(new THREE.CylinderGeometry(0.022, 0.022, 0.62, 6).rotateZ(PI / 2), 'hot', 14, (i, q) => q.position.set(RX + 0.2, 0.55 + Math.floor(i / 2) * 0.3, 0.42 + (i % 2) * 0.55)));
    racks.add(cyl(0.05, 2.3, 'hot', RX + 0.5, 0.34, 0.95), cyl(0.05, 2.3, 'cool', RX + 0.5, 0.34, 0.5));
    // Rear doors: fins on a cold pipe, one door for each rack
    racks.add(many(new THREE.BoxGeometry(0.1, 2.2, 1.12), doorMat, 3, (i, q) => q.position.set(RX + 0.72, 1.475, 0.69 - i * 1.24)), many(new THREE.BoxGeometry(0.05, 0.03, 1.02), 'white', 48, (i, q) => q.position.set(RX + 0.79, 0.52 + (i % 16) * 0.127, 0.69 - Math.floor(i / 16) * 1.24)));
    const haze = box(1.9, 2.7, 4.1, hazeMat, RX, 0.3, -0.5); racks.add(haze);
    const fume = puffs(V(RX, 2.6, -0.3), { n: 22, rise: 4.2, spread: 1.4, size: 0.55, color: 0xff8a5a, opacity: 0.34 }); fume.amount = 0; racks.add(fume);

    // ------------------------------------------------------------------- pipework
    const hotLine = [[RX + 0.5, 2.62, 0.95], [RX + 0.5, 3.15, 0.95], [-5.2, 3.15, 0.95], [-5.2, 2.05, 1.35]], header = [-4.2, 2.05, 1.35];
    const coldLine = [[-3.4, 1.05, 0.25], [-4.6, 1.05, 0.25], [-4.6, 0.62, -0.5], [RX + 1.05, 0.62, -0.5], [RX + 1.05, 1.2, -0.5], [RX + 0.76, 1.2, -0.5]];
    const backLine = [[RX + 0.76, 2.2, -0.9], [RX + 1.3, 2.2, -0.9], [RX + 1.3, 1.6, -0.9], [-4.3, 1.6, -0.9], [-4.3, 1.4, -0.1], [-3.4, 1.4, -0.1]];
    const spare = [[-5.2, 2.05, 1.35], [-5.2, 0.62, 1.9], [4.7, 0.62, 1.9], [4.7, 1.9, 0]], ground = [[3.9, 1.9, 0], [4.7, 1.9, 0], [6, 1.9, 0], [6, 1.9, -24], [18.6, 1.9, -24]];
    const reject = [[3.4, 5.35, 0], [4.7, 5.35, 0], [4.7, 1.9, 0]];
    const pipesG = group(pipe(hotLine, 0.17, glass('hot')), pipe(coldLine, 0.15, glass('cold')), pipe(backLine, 0.13, glass('cool')), pipe(ground, 0.24, glass('warm')), pipe(spare, 0.14, glass('hot'))); g.add(pipesG);
    const gelPipes = group(pipe([[-5.2, 2.05, 1.35], header, [X[1] - 1.0, 2.05, 1.35]], 0.12, glass('hot')), pipe(reject, 0.15, glass('warm')), pipe([[3.2, 4.9, 0.55], [3.2, 4.72, 0.95], [3.52, 4.72, 0.95], [3.52, 1.5, 0.75], [3.2, 1.3, 0.5]], 0.06, glass('cool'))); gel.add(gelPipes);
    g.add(many(new THREE.BoxGeometry(0.09, 0.62, 0.09), 'steel', 3, (i, q) => q.position.set(-7.6 + i * 1.25, 0.31, -0.5)), many(new THREE.BoxGeometry(0.1, 3.0, 0.1), 'steel', 1, (i, q) => q.position.set(-7, 1.5, 0.95)), box(0.16, 1.7, 0.16, 'steel', 6, 0, -2), box(0.16, 1.7, 0.16, 'steel', 6, 0, -8), box(0.16, 1.7, 0.16, 'steel', 6, 0, -14));
    const F = {
      hot: flow(hotLine, { size: 0.13, gap: 0.5, speed: 2 }), spare: flow(spare, { size: 0.105, gap: 0.5, speed: 2 }), ground: flow(ground, { color: 'warm', size: 0.17, gap: 0.75, speed: 2.4 }),
      cold: flow(coldLine, { color: 'cold', size: 0.11, gap: 0.42, speed: 1.6 }), back: flow(backLine, { color: 'cool', size: 0.1, gap: 0.42, speed: 1.6 }),
      reject: flow(reject, { color: 'warm', size: 0.11, gap: 0.42, speed: 1.6 }), drip: flow([[3.2, 4.9, 0.55], [3.2, 4.72, 0.95], [3.52, 4.72, 0.95], [3.52, 1.5, 0.75], [3.2, 1.3, 0.5]], { color: 'cool', size: 0.055, gap: 0.5, speed: 1.6, stretch: 1.8 }),
    };
    // Hot water runs through whichever bed is drying
    const drive = beds.map((b) => flow([[-5.2, 2.05, 1.35], ...b.coil], { size: 0.1, gap: 0.42, speed: 1.8 }));
    // Air through the open rack: warm off the chips, cold after the door if the door is cold
    const doorHeat = { v: 0 }, k1 = new THREE.Color(), air = [0.9, 1.5, 2.1].map((y) => flow([[RX - 1.1, y, 0.9], [RX - 0.6, y, 0.9], [RX + 0.7, y, 0.9], [RX + 1.9, y, 0.9]], { size: 0.06, gap: 0.24, speed: 1.1, stretch: 2.4 }));
    air.forEach((a) => a.color((u) => heat(u < 0.2 ? 0.22 : u < 0.6 ? 0.22 + (u - 0.2) * 1.5 : 0.24 + 0.58 * doorHeat.v, k1)));
    g.add(F.hot, F.ground, F.cold, F.back, ...air, F.spare); gel.add(F.reject, F.drip, ...drive);

    // ------------------------------------------------------- the ordinary machine
    const shake = group(); comp.add(shake);
    const evap2 = cyl(0.78, 6.6, 'cold', 0, 0, 0, 0.78, 36), cond2 = cyl(0.78, 6.6, 'warm', 0, 0, 0, 0.78, 36);
    for (const [o, z] of [[evap2, 0.95], [cond2, -0.95]]) { o.rotation.z = PI / 2; o.position.set(0, 1.35, z); }
    const motor = cyl(0.68, 2.3, 'steel', 0, 0, 0, 0.68, 30); motor.rotation.z = PI / 2; motor.position.set(0.9, 3.0, 0);
    const scroll = new THREE.Mesh(new THREE.TorusGeometry(0.62, 0.36, 16, 36).rotateY(PI / 2), mat('galv')); scroll.position.set(-0.9, 3.0, 0); scroll.castShadow = true;
    const eye = cyl(0.36, 0.5, 'galv'); eye.rotation.z = PI / 2; eye.position.set(-1.2, 3.0, 0);
    shake.add(evap2, cond2, motor, scroll, eye, many(new THREE.CylinderGeometry(0.88, 0.88, 0.1, 32).rotateZ(PI / 2), 'steel', 4, (i, q) => q.position.set(i % 2 ? 3.3 : -3.3, 1.35, i < 2 ? 0.95 : -0.95)),
      many(new THREE.TorusGeometry(0.7, 0.03, 6, 30).rotateY(PI / 2), 'carbon', 8, (i, q) => q.position.set(-0.05 + i * 0.27, 3.0, 0)), box(4.6, 0.2, 1.4, 'steel', 0, 2.12), box(1.1, 0.5, 0.5, 'hivis', 1, 3.62),
      pipe([[-1.6, 3, 0], [-2.4, 3, 0], [-2.4, 2.1, 0.95]], 0.24, 'galv'), pipe([[-0.9, 3.75, 0], [-0.9, 4.1, 0], [-3, 4.1, -0.95], [-3, 2.1, -0.95]], 0.2, 'galv'),
      many(new THREE.BoxGeometry(0.4, 0.4, 2.8), 'concreteDark', 2, (i, q) => q.position.set(i ? 2.4 : -2.4, 0.45, 0)));
    // -------------------------------------------- electricity, counted in blocks
    const BX = 5.7, BZ = 5.1, UNIT = 0.25, blockMat = own('hivis', { roughness: 0.55 }), dim = own(0xffd21f, { opacity: 0.001 });
    const MAXB = 16, blocks = Array.from({ length: MAXB }, (_, i) => { const o = box(0.62, 0.42, 0.62, blockMat, BX + (i % 2) * 0.68, 0.1 + Math.floor(i / 2) * 0.47, BZ); g.add(o); return o; });
    g.add(box(1.7, 0.1, 1, 'concrete', BX + 0.34, 0, BZ));
    const lamp = own(0x12a150, { glow: 0.9 }), lever = group(box(0.09, 0.5, 0.09, 'hot')); lever.position.set(BX - 1.15, 1.35, BZ + 0.42);
    const board = sign('GRID', { w: 0.8, h: 0.26 }); board.position.set(BX - 1.15, 0.8, BZ + 0.415);
    g.add(box(1, 2.2, 0.8, 'steel', BX - 1.15, 0, BZ), box(1.06, 0.08, 0.86, 'carbon', BX - 1.15, 2.2, BZ), kit.ball(0.12, lamp, BX - 1.15, 2.4, BZ), lever, board, box(0.5, 0.62, 0.03, 'carbon', BX - 1.15, 1.18, BZ + 0.4));
    const wire = [[BX - 1.62, 0.4, BZ], [BX - 2.2, 0.12, BZ], [2.8, 0.12, 3.2], [2.6, 0.36, 2.0]], cable = pipe(wire, 0.07, 'carbon'), volts = flow(wire, { color: 'hivis', size: 0.1, gap: 0.45, speed: 3 }); g.add(cable, volts);
    const smoke = puffs(V(BX - 1.15, 2.3, BZ), { n: 16, rise: 2.8, spread: 0.7, size: 0.4, color: 0x59636a, opacity: 0.5 }); g.add(smoke);

    // ----------------------------------------------------------------------- state
    let on = false, P = FULL, alpha = d.Q_liquid_w45_MW / FULL, machine = 'gel', cop = M.COMPRESSOR_COP, drying = 0, U = null, tags = null, spin = 0, shown = { short: 0, blocks: 0 };
    const spareHeat = (b) => Math.max(0, b.water - b.drive);
    const status = () => {
      const b = M.balance(P, alpha), power = machine === 'gel' ? M.ours(P) : M.ordinary(P, cop), site = P + power + M.OTHER;
      return { b, power, site, trip: on && machine === 'comp' && site > GRID, short: on && machine === 'gel' ? b.short / Math.max(b.air, 1e-6) : 0 };
    };
    let S = status();
    const pct = (x, k = 0) => `${ui.fmt(x * 100, k)}%`;
    function refresh() {
      const old = S; S = status(); const { b } = S, live = on && !S.trip;
      gel.visible = machine === 'gel'; comp.visible = machine === 'comp';
      const v = 0.35 + 0.65 * (P / FULL);
      F.hot.visible = F.ground.visible = live; air.forEach((a) => (a.visible = live)); F.hot.speed = 2.4 * v; F.ground.speed = 2.8 * v;
      F.cold.visible = F.back.visible = live && (machine === 'comp' || b.cold > 0.01); F.cold.speed = F.back.speed = 0.7 + 1.1 * Math.min(1, b.cold / 1.7);
      F.spare.visible = live && (machine === 'comp' || spareHeat(b) > 0.02); F.spare.speed = 0.7 + 1.6 * Math.min(1, spareHeat(b) / 6);
      F.reject.visible = F.drip.visible = live; volts.visible = live; volts.speed = machine === 'gel' ? 1.4 : 4.5;
      doorHeat.v = S.short; lamp.color.setHex(S.trip ? C.bad : C.good); lamp.emissive.setHex(S.trip ? C.bad : C.good); lever.rotation.z = S.trip ? 0.9 : 0; lever.position.y = S.trip ? 1.2 : 1.35;
      chip.emissiveIntensity = live ? 0.25 + 0.75 * (P / FULL) : 0; chip.color.setHex(live ? C.hot : 0x8c5a45);
      if (S.trip && !old.trip) sound.play('crack'); else if (S.short > 0.02 && !(old.short > 0.02)) sound.play('alarm'); else if (on && S.b.selfCools && !old.b.selfCools && machine === 'gel') sound.play('chime');
      setBeds();
      if (!U) return;
      const e = ui.fmt(S.power, 2);
      if (!on) U.v.say('idle', 'The servers are off, so there is nothing to cool and no heat to cool it with.');
      else if (machine === 'comp') S.trip ? U.v.say('bad', `Servers, compressor and lights would draw ${ui.fmt(S.site, 1)} MW. This grid connection gives ${ui.fmt(GRID, 1)} MW, which is what our design needs at full load. With this chiller it runs out at ${ui.fmt(M.ordinaryLoadOn(GRID, cop), 1)} MW of servers.`, 'Breaker tripped')
        : U.v.say('warn', `The compressor draws ${e} MW to keep the hall cold. Our machine would draw ${ui.fmt(M.ours(P), 2)} MW, which is ${ui.fmt((1 - M.ours(P) / S.power) * 100)}% less.`, 'Cold, at a price');
      else if (b.selfCools) U.v.say('ok', `The hall needs ${ui.fmt(b.air, 2)} MW of cold. The hot water can make ${ui.fmt(b.canMake, 2)} MW.`, 'Cools itself');
      else if (M.captureNeeded(P) > 0.95 || alpha > M.threshold() + 0.03) U.v.say('bad', `The racks are too quiet. Walls and lights still need cooling, and there is too little waste heat to do it. The hall warms up unless the ground loop or a chiller helps. At this setting the machine needs ${ui.fmt(M.loadFloor(alpha), 2)} MW of servers.`, `Short by ${ui.fmt(b.short, 2)} MW`);
      else U.v.say('bad', `Too much heat gets into the air and too little into the water. At this load the machine needs at least ${pct(M.captureNeeded(P), 1)} caught in water.`, `Short by ${ui.fmt(b.short, 2)} MW of cold`);
      U.bars.set('need', on ? b.air : 0, on ? `${ui.fmt(b.air, 2)} MW` : '–'); U.bars.set('can', on && machine === 'gel' ? b.canMake : 0, !on ? '–' : machine === 'gel' ? `${ui.fmt(b.canMake, 2)} MW` : 'not used');
      U.nums.set({ power: on ? e : '0', pue: on ? ui.fmt(M.pue(P, S.power), P < 1 ? 2 : 3) : '–' });
      U.capture.hidden = U.bars.hidden = machine === 'comp'; U.cop.hidden = U.fair.hidden = machine === 'gel';
      U.go.label(!on ? 'Turn on the servers' : machine === 'gel' ? 'Swap the two beds' : 'Back to hot water and gel');
      const name = (i) => (on ? (drying === i ? 'Drying out' : 'Soaking up') : beds[i].wet > 0.5 ? 'Wet beads' : 'Dry beads');
      tags.a.el.textContent = name(0); tags.b.el.textContent = name(1);
      tags.a.el.className = `tag ${!on ? '' : drying === 0 ? 'hot' : 'cold'}`; tags.b.el.className = `tag ${!on ? '' : drying === 1 ? 'hot' : 'cold'}`; tags.a.w = tags.b.w = 0;
      tags.a.visible = tags.b.visible = tags.evap.visible = machine === 'gel'; tags.comp.visible = machine === 'comp'; tags.power.el.textContent = S.trip ? `Would need ${e} MW` : on ? `${e} MW of electricity` : 'Electricity for cooling'; tags.power.w = 0;
      tags.rack.el.textContent = S.trip ? 'No power' : S.short > 0.02 ? 'Hall warming up' : 'Racks'; tags.rack.el.className = `tag ${S.trip || S.short > 0.02 ? 'bad' : ''}`; tags.rack.w = 0;
    }
    function setBeds() {
      const live = on && machine === 'gel';
      beds.forEach((b, i) => { const dryNow = i === drying; b.soak.forEach((f) => (f.visible = live && !dryNow)); b.dry.forEach((f) => (f.visible = live && dryNow)); drive[i].visible = live && dryNow; b.plates[0].children[0].rotation.x = dryNow || !on ? 0 : PI / 2 - 0.12; b.plates[1].children[0].rotation.x = dryNow && on ? PI / 2 - 0.12 : 0; });
    }
    function paintBeds(dt) {
      beds.forEach((b, i) => {
        b.tint = damp(b.tint, on && i === drying ? 1 : 0, calm ? 99 : 2.5, dt); b.tubeMat.color.setHex(C.cool).lerp(k1.setHex(C.hot), b.tint);
        for (let j = 0; j < N; j++) { const w = clamp((b.wet * 1.16 - 0.08 - b.seeds[j]) * 7 + 0.5); mix.copy(DRY).lerp(HOTGEL, b.tint * 0.75).lerp(WET, w); b.grains.setColorAt(j, mix); }
        b.grains.instanceColor.needsUpdate = true;
      });
    }
    function swap() { drying = 1 - drying; sound.play('clunk'); if (calm) { beds[drying].wet = 0.55; beds[1 - drying].wet = 0.45; } refresh(); paintBeds(1); }
    function layBlocks() { const n = shown.blocks / UNIT; if (tags) tags.power.at.y = 0.35 + Math.ceil(Math.ceil(n - 0.03) / 2) * 0.47; blocks.forEach((o, i) => { const k = clamp(n - i); o.visible = k > 0.03; o.scale.y = Math.max(k, 0.03); o.position.y = 0.1 + Math.floor(i / 2) * 0.47 + (0.42 * o.scale.y) / 2; }); }
    this.hood.splice(this.hood.findIndex((x) => x.h === 'Electricity'), 0, ui.chart({ title: 'Smallest load that cools itself. Dashed: 61.73%', x: { min: 0.6, max: 0.95, label: 'Heat caught in water', fmt: (v) => pct(v), ticks: [0.6, 0.7, 0.85, 0.95] }, y: { min: 0, max: 10, unit: 'MW', ticks: [0, 5, 10] }, series: [{ name: 'MW of servers', kind: 'ours', label: true, labelAt: 0.75, pts: Array.from({ length: 141 }, (_, i) => 0.6 + i * 0.0025).filter((a) => M.loadFloor(a) <= 11).map((a) => [a, M.loadFloor(a)]) }], limit: { x: M.threshold(), text: '' }, alt: 'The smallest load falls steeply as more heat is caught in water. Below 61.73 percent there is none.' }));
    refresh(); paintBeds(1); layBlocks();

    return {
      group: g,
      enter(here, el) {
        const v = ui.verdict(), nums = ui.readouts({ power: ['Electricity for cooling', 'MW'], pue: ['PUE'] });
        const go = ui.button('Turn on the servers', () => { if (!on) { on = true; sound.play('whoosh'); if (calm) { beds[drying].wet = 0.45; beds[1 - drying].wet = 0.55; } done('cooling'); refresh(); paintBeds(1); } else if (machine === 'gel') swap(); else { machine = 'gel'; pick.set('gel'); sound.play('clunk'); refresh(); } }, { kind: 'main' });
        const bars = ui.bars({ max: 6.5, rows: [{ id: 'need', name: 'Cold the hall needs', value: 0, kind: 'hot' }, { id: 'can', name: 'Cold the hot water can make', value: 0, kind: 'cold' }] });
        U = { v, nums, go, bars, fair: ui.note('Not shown: the same hot-water servers with plain dry coolers. They would also need far less than a chiller does. Nobody here has worked out how much.') };
        const act = (f) => (x) => { f(x); if (!on) { on = true; done('cooling'); } refresh(); };
        const pick = ui.choice({ label: 'Make the cold with', options: [['gel', 'Hot water and gel'], ['comp', 'Ordinary compressor']], value: machine, onChange: act((x) => { machine = x; sound.play('clunk'); }) });
        U.cop = ui.slider({ label: 'How good is the ordinary chiller?', min: 3, max: 6, step: 0.5, value: cop, format: (x) => `COP ${ui.fmt(x, 1)}`, onInput: act((x) => { cop = x; }), hint: 'COP is the heat moved for each unit of electricity. Chillers cooled by air reach about 3 and use no water. With cooling towers 5 or 6 is usual.' });
        U.capture = ui.slider({ label: 'Heat caught in water', min: 40, max: 95, step: 1, value: Math.round(alpha * 100), unit: '%', onInput: act((x) => { alpha = x / 100; }), hint: 'The rest gets into the air of the hall.' });
        el.append(go, v, pick, U.cop,
          ui.slider({ label: 'Server load', min: 0.2, max: 10, step: 0.1, value: P, unit: 'MW', onInput: act((x) => { P = x; }) }),
          U.capture, bars, nums, U.fair, ui.note('Each yellow block is 0.25 MW of electricity for cooling. You can also click a bed to swap them.'));
        if (innerWidth <= 760) { const { pos, target } = view; const at = [target[0] - 0.6, target[1] + 0.9, target[2]]; world.flyTo({ pos: pos.map((v, i) => at[i] + (v - target[i]) * 2.2), target: at, time: 1.7 }); } // a phone shows less width
        const T = (t, x, y, z, cls = 'tag', prio = 0) => here.tag(t, V(x + O.x, y + O.y, z + O.z), { cls, prio });
        tags = { a: T('Drying out', X[0], 4.35, 1.3, 'tag hot', 5), b: T('Soaking up', X[1], 4.35, 1.3, 'tag cold', 5), evap: T('Vapour leaves, water chills', 0, 1.35, 1.2, 'tag cold', 3), rack: T('Racks', RX, 3.2, 0.7, 'tag', 4), power: T('Electricity for cooling', BX + 0.34, 1, BZ, 'tag', 2), comp: T('Compressor', 0.4, 4.1, 0, 'tag', 5), gnd: T('To the ground', 6, 2.3, -2.2, 'tag hot', 1) };
        if (innerWidth <= 760) tags.gnd.visible = false;
        beds.forEach((b) => here.onClick(b.hit, () => { if (machine !== 'gel') return; if (!on) go.click(); else swap(); }));
        shown.blocks = on ? S.power : 0; refresh(); layBlocks();
      },
      tick(dt, t) {
        shown.blocks = damp(shown.blocks, on ? S.power : 0, calm ? 99 : 4, dt); layBlocks();
        shown.short = damp(shown.short, S.short, calm ? 99 : 1.8, dt);
        hazeMat.opacity = 0.42 * clamp(shown.short * 1.6) * (calm ? 1 : 0.85 + 0.15 * Math.sin(t * 5)); haze.visible = shown.short > 0.01;
        doorMat.color.setHex(C.cold).lerp(k1.setHex(C.hot), clamp(shown.short * 1.5)); fume.amount = clamp(shown.short * 2); fume.visible = fume.amount > 0.01; fume.tick(dt);
        smoke.visible = S.trip; if (S.trip) smoke.tick(dt);
        if (S.trip || !on) return;
        for (const f of Object.values(F)) if (f.visible) f.tick(dt); air.forEach((a) => a.tick(dt)); volts.tick(dt);
        if (machine === 'comp') { spin += dt; if (!calm) shake.position.set(Math.sin(spin * 90) * 0.008, Math.abs(Math.sin(spin * 70)) * 0.01, 0); return; }
        beds.forEach((b, i) => { if (i === drying) { b.dry.forEach((f) => f.tick(dt)); drive[i].tick(dt); } else b.soak.forEach((f) => f.tick(dt)); });
        if (calm) return;
        const r = (dt / 7) * (0.35 + 0.65 * Math.min(1, S.b.cold / 1.7));
        beds.forEach((b, i) => { b.wet = clamp(b.wet + (i === drying ? -r : r), 0.02, 0.98); });
        if (beds[1 - drying].wet > 0.97) swap(); else paintBeds(dt);
      },
      exit() { U = null; tags = null; },
    };
  },
};
