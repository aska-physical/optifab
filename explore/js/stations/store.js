import { rideThrough, waterCold, PCM_KWH } from '../models/store.js';

export default {
  id: 'store', zone: 'cool', el: ['G1'], prio: 6,
  pin: [36, 5.6, 9], name: 'Cold battery', hook: 'Cut the power and see how long the cold lasts',
  title: 'A battery that holds cold',
  lede: 'In a power cut, batteries keep the servers on and making heat, but the cooling stops. Three tanks of salt that melts at room temperature soak up the heat, like ice in a cool box, until the generators are running.',
  view: { pos: [67.5, 11, 24], target: [36.5, 2.6, 8.4] },
  isolate: { hide: ['trees', 'people', 'pcm', 'chiller', 'plinths', 'yardpipes', 'basalt', 'wells'] },
  value: [
    { big: '15 min', label: 'of cooling at full load with the plant off', was: 'Plain water: 5.75 min at a 10\u00a0°C rise, 11.5 at 20\u00a0°C' },
    { big: '83 m³', label: 'of tank for 2,500 kWh of cold', was: 'Plain water: 217 m³ at a 10 °C rise, 109 m³ at 20 °C' },
  ],
  site: [
    { h: 'What you would install', p: 'Three insulated tanks, each about 3.3 m across and 3.3 m high, on a plain concrete pad. Inside are sealed capsules of salt hydrate with water running between them. The tanks have no moving parts.' },
    { h: 'What is different on the job', p: 'The tanks take 62% less room than water tanks that may warm by 10 °C, so the pad is smaller too. Each one is a crane lift, two flanged pipe connections and a jacket of insulation.' },
    { h: 'Why it matters to the owner', p: 'Generators need time to start and take up the load. Until they do, this store carries the heat of the servers.' },
  ],
  hood: [
    { h: 'Why salt beats water', p: 'Water stores cold only by warming up. The upstream model allows it 11.5 kWh in each cubic metre, which is a rise of about 10 °C. That choice sets how badly water does. Let it warm by 20 °C and it holds twice as much. The salt also **melts**, and melting takes in a lot of heat at one temperature. With 40% of the tank filled with salt, a cubic metre holds 30 kWh between 23 and 32 °C.' },
    { eq: 'time = store ÷ (server load × (1 − share paused))\n15 min = 2,500 kWh ÷ 10,000 kW' },
    { h: 'It is a budget', p: 'Pause half the servers and the same store lasts twice as long. The [gate](#gate) spends this budget: every outage and every burst above the cooling capacity is charged to it.' },
    'The 15 minutes counts heat from the servers only. Lights, walls and other fixed loads add 0.213 MW. With those counted, full load lasts 14.69 minutes.',
    { h: 'What is drawn and what is computed', p: 'The minutes and the kWh are computed. The colours, the line between hot and cold and the size of the capsules are drawn. The racks and the generator stand beside the tanks only for this picture.' },
  ],
  sure: [
    { h: 'What we are assuming', list: ['30 kWh/m³ is a published figure for one product (HS24). No sample has been tested here.', 'Water is held to a 10 °C rise in the headline. Most of the servers’ heat arrives as 58 °C water, so a plain tank could warm further and still take it. The heat in the hall air needs colder water. How warm the tanks may get is not worked out, and the salt tanks would hold a little more too.', 'The store starts full. Nothing here models how it recharges.', 'Heat reaches the capsules as fast as the servers make it. Real capsules slow down as they melt.', 'The pumps that push water through the tanks stay on during the power cut, so they need battery power too.'] },
    { h: 'What would prove us wrong', p: 'A bench test of one tank at 3.3 MW, a third of the full load. If the capsules cannot take in heat that fast, the time is shorter.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'tank volume, water comparison'], ['aska-physical/funi-frame', 'docs/ENGINEERING_STUDIES.md', 'table II.2, the salt and its working range'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 4, the thermal budget']],

  setup({ kit, ui, sound, facts, done, building, world }) {
    const { THREE, V, C, own, mat, box, cyl, group, pipe, many, flow, clamp, heat, puffs, person, sign } = kit, PI = Math.PI;
    const VOL = facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling.pcm_ride_through_volume_m3;
    const g = group(), TX = 36, TZ = [13.1, 9, 4.9], ROWS = 14, PER = 30, N = ROWS * PER;

    // ------------------------------------------------------- three tanks with clear walls
    g.add(box(4.6, 0.1, 12.8, 'concrete', TX, 0, 9));
    const shell = mat('glass', { opacity: 0.22, roughness: 0.1 });
    const tanks = TZ.map((z) => {
      const caps = many(new THREE.SphereGeometry(0.17, 8, 6), own(0xffffff, { roughness: 0.4 }), N, (i, d) => {
        const y = Math.floor(i / PER), k = i % PER, a = k * 2.4 + y * 0.7, r = 1.45 * Math.sqrt((k + 0.5) / PER);
        d.position.set(Math.cos(a) * r, 0.5 + y * 0.225, Math.sin(a) * r);
      });
      const warm = cyl(1.58, 1, mat('hot', { roughness: 0.25 }), 0, 0, 0, 1.58, 40), cold = cyl(1.58, 1, mat('cold', { roughness: 0.25 }), 0, 0, 0, 1.58, 40), t = group(caps, warm, cold, cyl(1.66, 3.3, shell, 0, 0.3, 0, 1.66, 40), cyl(1.76, 0.26, 'concrete', 0, 0.06, 0, 1.76, 40), cyl(1.72, 0.14, 'cold', 0, 3.58, 0, 1.72, 40),
        many(new THREE.TorusGeometry(1.67, 0.035, 6, 48).rotateX(PI / 2), 'galv', 4, (i, d) => d.position.set(0, 0.42 + i * 1.04, 0)),
        many(new THREE.CylinderGeometry(0.04, 0.04, 0.09, 6), 'carbon', 20, (i, d) => d.position.set(Math.cos((i * PI) / 10) * 1.62, 3.74, Math.sin((i * PI) / 10) * 1.62)),
        cyl(0.3, 0.07, 'steel', 0, 3.72));
      t.position.set(TX, 0, z); g.add(t); return { caps, warm, cold };
    });

    // ----------------------------------- racks on the left, a generator on the right
    const RZ = 16.5, RX = 37, { face, side } = building.rackMats;
    const racks = many(new THREE.BoxGeometry(1.15, 2.35, 1.2), 'rack', 2, (i, d) => { d.position.set(RX, 1.4, RZ + i * 1.24); d.rotation.y = PI / 2; });
    racks.material = [side, side, side, side, face, face];
    const hazeMat = own(0xe02a10, { opacity: 0.4 }), haze = box(1.6, 2.7, 2.8, hazeMat, RX, 0.22, RZ + 0.62);
    const fume = puffs(V(RX, 2.7, RZ + 0.6), { n: 26, rise: 4.6, spread: 1.5, size: 0.6, color: 0xff8a5a, opacity: 0.36 });
    g.add(box(2, 0.22, 3.2, 'concrete', RX, 0, RZ + 0.62), racks, haze, fume);
    const GX = 37, GZ = -0.6, lamp = own(C.good, { glow: 0.9 }), gen = group(box(2.8, 0.3, 5.6, 'concrete', GX, 0, GZ), box(2.1, 2.2, 5, 'white', GX, 0.3, GZ), box(2.12, 0.4, 5.02, 'hot', GX, 0.55, GZ),
      many(new THREE.BoxGeometry(0.04, 0.05, 1.5), 'steel', 9, (i, d) => d.position.set(GX + 1.06, 1.3 + i * 0.11, GZ + 1.3)), box(0.04, 1.3, 0.85, 'galv', GX + 1.05, 1.05, GZ - 1.4), box(0.05, 0.12, 0.05, 'carbon', GX + 1.08, 1.65, GZ - 1.1),
      cyl(0.19, 1.1, 'steel', GX, 2.5, GZ - 1.7), cyl(0.24, 0.1, 'carbon', GX, 3.55, GZ - 1.7), kit.ball(0.13, lamp, GX + 0.8, 2.6, GZ + 2.2)); g.add(gen);
    const smoke = puffs(V(GX, 3.7, GZ - 1.7), { n: 16, rise: 3.6, spread: 0.7, size: 0.42, color: 0x9aa5ab, opacity: 0.4 }); g.add(smoke, person(39.4, 0, 2.6, 2.4));

    // --------------------- hot water in at the top of each tank, cool water out at the bottom
    const TOP = 4.5, LOW = 0.42, FX = 38.6, glass = (c) => mat(c, { opacity: 0.35, roughness: 0.15 });
    const hot = [[RX, 2.6, RZ + 0.62], [RX, TOP, RZ + 0.62], [TX, TOP, RZ - 0.9], [TX, TOP, TZ[2]], [TX, 3.75, TZ[2]]], cool = [[FX, LOW, TZ[2]], [FX, LOW, RZ + 0.62], [RX + 0.6, LOW, RZ + 0.62]];
    const drops = TZ.slice(0, 2).map((z) => [[TX, TOP, z], [TX, 3.75, z]]), stubs = TZ.map((z) => [[TX + 1.5, LOW, z], [FX, LOW, z]]);
    g.add(pipe(hot, 0.17, glass('hot')), pipe(cool, 0.15, glass('cool')), ...drops.map((p) => pipe(p, 0.14, glass('hot'))), ...stubs.map((p) => pipe(p, 0.13, glass('cool'))));
    const inn = flow(hot, { size: 0.13, gap: 0.55, speed: 2.4 }), out = flow(cool, { size: 0.12, gap: 0.55, speed: 2.4, color: 'cool' }); g.add(inn, out);

    // ------------------------------------------------------------ a clock you can read from afar
    const board = sign('0:00', { w: 4.6, h: 1.7, bg: '#10222b', ink: '#ffd21f', size: 0.86 }); board.position.set(33.1, 6.7, 9); board.rotation.y = PI / 2;
    Object.assign(board.material, { emissiveMap: board.material.map, emissiveIntensity: 0.7 }).emissive.set(0xffffff); // lit, so it reads at night
    g.add(board, box(0.12, 1.94, 4.86, 'carbon', 33, 5.73, 9), many(new THREE.BoxGeometry(0.14, 5.8, 0.14), 'steel', 2, (i, d) => d.position.set(33, 2.9, i ? 11 : 7)));

    // `state` runs: 'full', then 'out' while the power is off, then 'made' or 'spent'.
    let left = PCM_KWH, state = 'full', it = 10, shed = 0, fill = 'salt', T = 0, U = null, shown = '';
    const full = () => (fill === 'salt' ? PCM_KWH : VOL * waterCold(+fill)), c = new THREE.Color();
    const clock = (m, step = 1) => { const s = Math.floor((m * 60) / step) * step; return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}`; };
    function paint() {
      const u = 1 - left / full(), salt = fill === 'salt';
      tanks.forEach(({ caps, warm, cold }) => {
        caps.visible = salt; warm.visible = !salt && u > 0.005; cold.visible = !salt && u < 0.995;
        if (!salt) { warm.scale.y = 3.1 * Math.max(u, 0.005); cold.scale.y = 3.1 * Math.max(1 - u, 0.005); cold.position.y = 0.34 + cold.scale.y / 2; warm.position.y = 3.44 - warm.scale.y / 2; return; }
        for (let i = 0; i < N; i++) caps.setColorAt(i, c.setHex(0xf6fbff).lerp(hotSalt, clamp((u - (1 - Math.floor(i / PER) / ROWS) * 0.86) * 7)));
        caps.instanceColor.needsUpdate = true;
      });
      fume.amount = state === 'spent' ? 1 : 0; smoke.amount = state === 'made' ? 1 : 0; fume.visible = haze.visible = state === 'spent'; smoke.visible = state === 'made'; if (state !== 'out') { fume.tick(0); smoke.tick(0); }
      inn.visible = out.visible = state === 'out' || state === 'spent'; out.color(state === 'spent' ? 'hot' : 'cool');
      lamp.color.setHex(state === 'made' ? C.good : state === 'full' ? C.steel : C.bad); lamp.emissive.copy(lamp.color);
      const s = clock(T, state === 'out' ? 10 : 1); if (s !== shown) { shown = s; board.text(s); }
      if (!U) return;
      U.nums.set({ left: ui.fmt(left), time: clock(T) }); U.go.label({ full: 'Cut the power', out: 'Start the generators', made: 'Cut the power again', spent: 'Cut the power again' }[state]);
      U.gen.text(state === 'made' ? 'Generator running' : state === 'full' ? 'Generator, off' : 'Generator, not started'); U.gen.el.className = `tag ${state === 'made' ? 'ok' : ''}`;
      U.rack.text(state === 'spent' ? 'Too hot' : 'Racks'); U.rack.el.className = `tag ${state === 'spent' ? 'bad' : ''}`;
      U.tank.text(salt ? 'Capsules of salt' : 'Plain water');
      const mins = rideThrough(full(), it, shed);
      if (state === 'full') U.v.say('idle', `${salt ? 'The tanks are full of cold.' : `Plain water, allowed to warm by ${fill} °C.`} At this load they last ${ui.fmt(mins, mins < 100 ? 1 : 0)} minutes.`);
      else if (state === 'spent') U.v.say('bad', `The cold ran out after ${ui.fmt(T, 1)} minutes. Nothing is cooling the servers now.`, 'Too hot');
      else if (state === 'made') U.v.say('ok', `The generators took over after ${ui.fmt(T, 1)} minutes, with ${ui.fmt(left)} kWh of cold to spare.`, 'Made it');
      else if (left < full() * 0.25) U.v.say('warn', `${salt ? 'Nearly all the salt has melted' : 'Nearly all the cold water is used'}. Start the generators.`, 'Running out');
      else U.v.say('ok', salt ? 'The salt melts from the top down and keeps the water cool.' : 'Hot water fills the tanks from the top and pushes the cold water out below.', 'Still cool');
    }
    const hotSalt = heat(0.84), reset = () => { state = 'full'; left = full(); T = 0; paint(); };
    function press() {
      if (state === 'out') { state = 'made'; sound.play('clunk'); done('store'); } else { reset(); state = 'out'; sound.play('alarm'); }
      paint();
    }
    return {
      group: g,
      enter(here, el) {
        U = { v: ui.verdict(), nums: ui.readouts({ time: ['Time without power', 'min'], left: ['Cold left', 'kWh'] }), go: ui.button('Cut the power', press, { kind: 'main' }),
          tank: here.tag('Capsules of salt', V(TX, 3.95, TZ[1]), { prio: 3 }), rack: here.tag('Racks', V(RX, 3.1, RZ + 0.62), { prio: 4 }), gen: here.tag('Generator', V(GX, 3, GZ + 0.8), { prio: 4 }) };
        el.append(U.go, U.v, U.nums,
          ui.choice({ label: 'Fill the tanks with', options: [['salt', 'Salt'], ['10', 'Water +10 °C'], ['20', 'Water +20 °C']], value: fill, onChange: (x) => { fill = x; sound.play('clunk'); reset(); } }),
          ui.slider({ label: 'Server load', min: 1, max: 10, step: 0.5, value: it, unit: 'MW', onInput: (x) => { it = x; state === 'out' ? paint() : reset(); } }),
          ui.slider({ label: 'Servers paused when the power goes', min: 0, max: 80, step: 5, value: shed * 100, unit: '%', onInput: (x) => { shed = x / 100; state === 'out' ? paint() : reset(); }, hint: 'Pausing work that can wait makes the cold last longer.' }),
          ui.note('Time is sped up. The big clock shows the real minutes. You can also start the generator by clicking it.'));
        here.onClick(gen, () => state === 'out' && press());
        if (innerWidth <= 760) world.flyTo({ pos: [101, 21.5, 40], target: [36.5, 3.9, 7.9], time: 1.7 }); // a phone shows less width
        reset();
      },
      tick(dt) {
        if (state === 'spent') fume.tick(dt); if (state === 'made') smoke.tick(dt);
        if (inn.visible) { inn.tick(dt); out.tick(dt); }
        if (state !== 'out') return;
        // Full load runs at 75 times real speed. Longer runs are squeezed into about 20 seconds.
        const m = dt * Math.max(1.25, rideThrough(full(), it, shed) / 20); T += Math.min(m, rideThrough(left, it, shed)); left = Math.max(0, left - (it * (1 - shed) * 1000 * m) / 60);
        if (left <= 0) { state = 'spent'; sound.play('alarm'); done('store'); }
        paint();
      },
      exit() { state = 'full'; U = null; },
    };
  },
};
