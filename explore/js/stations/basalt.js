import * as M from '../models/basalt.js';

export default {
  id: 'basalt', zone: 'cool', el: ['G3'], prio: 4,
  pin: [50, 6.6, -18], name: 'Hot rocks', hook: 'Fill two silos of rock with cheap night power',
  title: 'Two silos of rock that store heat',
  lede: 'Night storage heaters warm a few bricks while power is cheap and let the heat out later. These silos do the same with 117 tonnes of crushed volcanic rock and air at up to 600 °C. Nothing on this site needs that heat yet, so for now it is an idea in the yard, joined to nothing.',
  view: { pos: [58, 7.9, 8.2], target: [50.75, 2.95, -17.6] },
  isolate: { hide: ['trees', 'people', 'plinths', 'chiller', 'yardpipes', 'basalt', 'pcm', 'wells'] },
  value: [
    { big: '20 MWh', label: 'of heat in 117 tonnes of crushed rock', was: 'The stones fill 89 m³, a cube about 4.5 m on each side' },
    { big: '$0.70', label: 'of rock for each kWh of heat it holds, a stated price', was: 'Silo, heater, fan and insulation are not counted' },
  ],
  site: [
    { h: 'What you would install', p: 'Two insulated steel silos, a duct at the top, a duct at the bottom, a fan and an electric heater. Crushed basalt is tipped in like any other stone. Basalt is a common road stone.' },
    { h: 'What is different on the job', p: 'The base carries a heavy load on a small footprint, and it has to be kept cool. The steel grows as it heats, so the ducts need sliding joints and the silos must be free to move. Everything near the top duct is a burn hazard.' },
    { h: 'Why it matters to the owner', p: 'Power is cheap when nobody wants it. A store lets a site buy then and use the heat later, once it has a use for it. Rock is easy to find and does not burn.' },
  ],
  hood: [
    { h: 'A hot front moving down', p: 'Hot air enters at the top and gives its heat to the first cool stones it meets. So the bed does not warm evenly. The top is fully hot, the bottom is still cool, and a thin band between them moves down as the bed fills. To take heat out, the fan turns round, and air leaves at the top still hot until the band gets there. Engineers call that band a thermocline.' },
    { h: 'How much it holds', p: 'E is the heat stored, m the mass of rock, c the heat each kilogram takes per degree and ΔT the swing in temperature.' },
    { eq: 'E = m · c · ΔT\n20 MWh in 117.06 t over 500 K (100 to 600 °C)\n20,000 kWh / 88.68 m³ = 225.5 kWh per m³' },
    { h: 'What about the cost?', p: 'Upstream lists 14,046 US dollars of rock. For 20,000 kWh that is 0.70 dollars for each kWh it can hold. Spread over 50 years it is 0.014 dollars a year, the yearly cost upstream gives. It counts the rock alone.' },
    'Upstream sets that beside 0.068 dollars for a lithium battery and calls rock 4.9 times cheaper. We do not rely on that. **Both numbers are typed in**, not worked out. They do not seem to measure the same thing either: a battery at 0.068 dollars a year for each kWh it holds would cost 3.40 dollars over 50 years, far below what batteries sell for. And rock gives back **heat**, while a battery gives back **electricity**, which can do more jobs.',
    { h: 'What is drawn and what is computed', p: 'The heat in the silos adds up correctly hour by hour. The day is an example made up for this page: cheap power from 22:00 to 06:00 and heat wanted from 16:00 to 21:00. Even rates of 2.5 MW in and 4 MW out follow from those hours. The thickness of the glowing band is drawn, the stones are larger than life and their glow is brighter.' },
  ],
  sure: [
    { h: 'What we are assuming', p: '' }, { list: ['The size and weight of the store are stated upstream, not worked out from tests.', 'Together they mean each kilogram of rock takes 1.23 kJ for each degree. That is at the high end for rock and needs a lab test. If the true value is lower, the silos have to grow.', 'No heat leaks out in this picture. Real silos lose some every hour.', 'Stones can crack and pack tighter as they heat and cool. The model does not count that.', 'The cost is for the rock alone. Silo, heater, fan and insulation would add to it.'] },
    { h: 'It is not connected yet', p: 'The plant contract, which is the list of limits the control room checks, does not use this store. Who would use heat at 600 °C on this site has not been decided.' },
    { h: 'What would prove us wrong', p: 'Fill a small column of the same rock, let it stand for a day and measure what comes back. That tests the heat per kilogram, the losses and how sharp the band stays.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'volume, mass, rock price, both yearly costs'], ['aska-physical/funi-frame', 'docs/ENGINEERING_STUDIES.md', 'table II.2, 100 to 600 °C and 225.5 kWh/m³'], ['aska-physical/funi-frame', 'HANDOFF.md', 'why the cost comparison is a stated input']],

  setup({ kit, ui, sound, facts, done, world, calm }) {
    const { view } = this;
    const { THREE, V, own, mat, box, cyl, group, pipe, many, flow, sign, clamp } = kit;
    const d = facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, PI = Math.PI, O = V(50, 0, -18), g = group(); g.position.copy(O);
    const glass = (c, o = 0.3) => mat(c, { opacity: o, roughness: 0.15 }), two = (c) => mat(c, { side: THREE.DoubleSide });

    // ---------------------------------------------------------------- the two silos, cut open
    const X = [-2.6, 2.6], R = 1.95, Ri = 1.72, Y0 = 0.62, H = 3.75, OPEN = 2.35, TURN = 0.28;
    const ROWS = 17, RING = [[1.56, 21], [1.28, 17], [0.98, 13]], PER = RING.reduce((a, r) => a + r[1], 0), N = ROWS * PER;
    const rockMat = own(0xffffff, { roughness: 0.95 });
    rockMat.onBeforeCompile = (s) => { s.fragmentShader = s.fragmentShader.replace('#include <emissivemap_fragment>', '#include <emissivemap_fragment>\ntotalEmissiveRadiance += vColor.rgb * smoothstep(0.12, 0.75, vColor.r - vColor.b) * 0.42;'); };
    const silos = X.map((x) => {
      const s = group(); s.position.x = x; g.add(s);
      const wall = (r, m) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(r, r, H + 0.25, 52, 1, true, TURN + OPEN / 2, 2 * PI - OPEN), m); o.position.y = Y0 + (H + 0.25) / 2 - 0.1; o.receiveShadow = o.castShadow = true; return o; };
      const ring = new THREE.Mesh(new THREE.RingGeometry(Ri, R, 52, 1, TURN + OPEN / 2 - PI / 2, 2 * PI - OPEN).rotateX(-PI / 2), two(0xf0d9a0)); ring.position.y = Y0 + H + 0.14;
      s.add(cyl(2.15, 0.3, 'concrete', 0, 0, 0, 2.15, 40), cyl(R + 0.05, 0.22, 'steel', 0, 0.3, 0, R + 0.05, 48), wall(R, two('galv')), wall(Ri, two(0x8a8378)), ring);
      for (const q of [-1, 1]) { const a = TURN + (q * OPEN) / 2, m = (Ri + R) / 2, e = box(R - Ri, H + 0.25, 0.05, 0xf0d9a0, Math.sin(a) * m, Y0 - 0.1, Math.cos(a) * m); e.rotation.y = a - PI / 2; s.add(e); } // the insulation, seen where the wall is cut
      s.add(many(new THREE.TorusGeometry(R + 0.02, 0.045, 6, 48, 2 * PI - OPEN).rotateX(PI / 2).rotateY(TURN + OPEN / 2 + 2 * PI - OPEN - PI / 2), 'steel', 4, (i, q) => q.position.set(0, Y0 + 0.35 + i * 1.05, 0)));
      s.add(cyl(R + 0.05, 0.12, 'steel', 0, Y0 + H + 0.14, 0, R + 0.05, 48), cyl(1.75, 0.62, 'galv', 0, Y0 + H + 0.26, 0, 0.42, 44), many(new THREE.CylinderGeometry(0.045, 0.045, 0.08, 6), 'carbon', 28, (i, q) => { const a = (i / 28) * 2 * PI; q.position.set(Math.cos(a) * 1.88, Y0 + H + 0.29, Math.sin(a) * 1.88); }));
      // Grate, core and stones
      s.add(cyl(Ri - 0.02, 0.05, 'carbon', 0, Y0 - 0.12, 0, Ri - 0.02, 40), cyl(0.95, H - 0.1, 0x2b2726, 0, Y0 - 0.05, 0));
      const level = [], rocks = many(new THREE.IcosahedronGeometry(0.2, 0), rockMat, N, (i, q) => {
        const row = Math.floor(i / PER); let k = i % PER, r = 0; while (k >= RING[r][1]) { k -= RING[r][1]; r++; }
        const j = (n) => { const v = Math.sin(i * 12.99 + n * 78.2 + x) * 43758.5; return v - Math.floor(v) - 0.5; };
        const a = TURN + (((k + 0.5 + (row % 2) * 0.5) / RING[r][1]) * 2 - 1) * 1.62 + j(1) * 0.05, y = Y0 + 0.08 + (row + 0.5) * ((H - 0.1) / ROWS) + j(2) * 0.07;
        q.position.set(Math.sin(a) * (RING[r][0] + j(3) * 0.08), y, Math.cos(a) * (RING[r][0] + j(3) * 0.08)); q.rotation.set(j(4) * 6, j(5) * 6, j(6) * 6); q.scale.set(1 + j(7) * 0.5, 0.85 + j(8) * 0.4, 1 + j(9) * 0.5);
        level.push(clamp((y - Y0) / H + j(5) * 0.02));
      });
      s.add(rocks);
      const f = [-0.75, 0, 0.75].map((q, i) => { const a = TURN + q, p = flow([[Math.sin(a) * 0.5, Y0 + H + 0.05, Math.cos(a) * 0.5], [Math.sin(a) * 1.82, Y0 + H - 0.3, Math.cos(a) * 1.82], [Math.sin(a) * 1.82, Y0 + 0.2, Math.cos(a) * 1.82], [Math.sin(a) * 0.6, Y0 - 0.02, Math.cos(a) * 0.6]], { color: 0xffffff, size: 0.055, gap: 0.42 + i * 0.03, speed: 1.6, stretch: 2.6 }); s.add(p); return p; });
      const hit = cyl(2.05, 4.6, own(0xffffff, { opacity: 0 }), 0, 0.4); hit.material.depthWrite = false; s.add(hit);
      return { rocks, level, f, hit };
    });
    const lit = new THREE.PointLight(0xff6a1f, 0, 9, 1.6); lit.position.set(0, 3.6, 3); g.add(lit);

    // ------------------------------------------------------------- ducts, heater and fan
    const topY = 5.72, hot = [[X[0], 4.95, 0], [X[0], topY, 0], [X[1], topY, 0], [X[1], 4.95, 0]], low = [[X[0], 0.42, 1.7], [X[0], 0.42, 2.6], [X[1], 0.42, 2.6], [X[1], 0.42, 1.7]];
    g.add(pipe(hot, 0.3, 'galv', 16), pipe(low, 0.2, 'galv', 14));
    const coilMat = own(0x5a4a44, { roughness: 0.5 }), heater = group(cyl(0.52, 1.7, glass('glass', 0.28)), many(new THREE.TorusGeometry(0.34, 0.045, 8, 26).rotateX(PI / 2), coilMat, 9, (i, q) => q.position.set(0, 0.2 + i * 0.165, 0)), cyl(0.58, 0.1, 'steel', 0, -0.05), cyl(0.58, 0.1, 'steel', 0, 1.65)); heater.rotation.z = PI / 2; heater.position.set(0.85, topY, 0); g.add(heater);
    const fan = group(cyl(0.6, 0.42, 'steel', 0, 0, 0, 0.6, 28), cyl(0.2, 0.5, 'hivis', 0, 0, 0)); const blades = group(...[0, 1, 2, 3, 4].map((i) => { const b = box(0.42, 0.03, 0.16, 'white', 0.3, 0.43, 0), q = group(b); q.rotation.y = (i / 5) * 2 * PI; return q; })); fan.add(blades); fan.rotation.x = PI / 2; fan.position.set(0, 0.95, 2.35); g.add(fan, box(0.9, 0.35, 0.7, 'concrete', 0, 0, 2.6));
    const riser = [[0, 0.95, 2.35], [0, 0.95, 0], [0, topY, 0]]; g.add(pipe(riser, 0.2, 'galv', 14));
    const outPipe = [[X[1], topY, 0], [5.4, topY, 0], [5.4, 1.2, 0], [6.7, 1.2, 0]]; g.add(pipe(outPipe, 0.28, glass('warm', 0.34), 14));
    const out = flow(outPipe, { size: 0.2, gap: 0.7, speed: 2.6, color: 'hot' }), wire = [[-6.6, 0.12, 0.8], [-4.9, 0.12, 0.8], [-4.9, topY + 0.55, -0.9], [0, topY + 0.55, -0.9], [0, topY + 0.5, 0]], volts = flow(wire, { color: 'hivis', size: 0.11, gap: 0.6, speed: 4 }); g.add(out, volts, pipe(wire, 0.055, 'carbon'));

    // ---------------------------------------------------- a clock with the cheap hours marked
    const cv = document.createElement('canvas'); cv.width = cv.height = 512; const q2 = cv.getContext('2d'), ang = (h) => ((h / 24) * 2 - 0.5) * PI;
    q2.fillStyle = '#fafaf7'; q2.beginPath(); q2.arc(256, 256, 256, 0, 7); q2.fill();
    for (const [[a, b], col] of [[M.CHEAP, '#1a86e0'], [M.WANTED, '#ff5a1f'], [[6, 16], '#d9e0e2'], [[21, 22], '#d9e0e2']]) { q2.beginPath(); q2.arc(256, 256, 200, ang(a), ang(b < a ? b + 24 : b)); q2.lineWidth = 66; q2.strokeStyle = col; q2.stroke(); }
    q2.fillStyle = '#10222b'; q2.textAlign = 'center'; q2.textBaseline = 'middle'; q2.font = '700 54px "Barlow Semi Condensed", sans-serif'; for (const h of [0, 6, 12, 18]) q2.fillText(String(h), 256 + Math.cos(ang(h)) * 132, 256 + Math.sin(ang(h)) * 132);
    for (let h = 0; h < 24; h++) { q2.beginPath(); q2.moveTo(256 + Math.cos(ang(h)) * 236, 256 + Math.sin(ang(h)) * 236); q2.lineTo(256 + Math.cos(ang(h)) * 250, 256 + Math.sin(ang(h)) * 250); q2.lineWidth = 5; q2.strokeStyle = '#10222b'; q2.stroke(); }
    const tex = new THREE.CanvasTexture(cv); tex.colorSpace = THREE.SRGBColorSpace; tex.anisotropy = 4;
    const face = new THREE.Mesh(new THREE.CircleGeometry(1.4, 48), new THREE.MeshStandardMaterial({ map: tex, roughness: 0.9 })); face.position.z = 0.09;
    const hand = group(box(0.09, 1.08, 0.05, 0x10222b, 0, -0.14, 0.16), cyl(0.13, 0.08, 'hot')); hand.children[1].rotation.x = PI / 2; hand.children[1].position.set(0, 0, 0.17);
    const back = cyl(1.5, 0.14, 'steel', 0, 0, 0, 1.5, 48); back.rotation.x = PI / 2; back.position.z = 0;
    const clock = group(back, face, hand); clock.position.set(-6.6, 3.5, 0.9); clock.rotation.y = 0.28; g.add(clock, cyl(0.09, 2.2, 'steel', -6.6, 0, 0.85), cyl(0.4, 0.12, 'concrete', -6.6, 0, 0.85), box(0.7, 1.1, 0.4, 'steel', -6.6, 0.12, 0.72));

    // ------------------------------------------- whoever uses the heat, which nobody has chosen
    const who = sign('?', { w: 1.5, h: 1.5, bg: '#fafaf7', size: 0.9 }); who.position.set(7.75, 1.2, 0.97);
    g.add(box(2.1, 0.14, 2.1, 'concrete', 7.75), box(1.9, 2, 1.9, 'galv', 7.75, 0.14), who, cyl(0.4, 0.1, 'steel', 0, 0, 0)); const flange = g.children.at(-1); flange.rotation.z = PI / 2; flange.position.set(6.76, 1.2, 0);

    // ------------------------------------------------------------------------- state
    let E = 0, h = M.CHEAP[0], left = 0, auto = false, mode = 0, bought = 0, cheap = 0, U = null, tags = null, spin = 0;
    const cold = new THREE.Color(0x55504f), dull = new THREE.Color(0x9c2410), glow = new THREE.Color(0xf4480c), bright = new THREE.Color(0xff9a2e), k = new THREE.Color();
    const tint = (t) => { const u = (t - M.COOL_C) / (M.HOT_C - M.COOL_C); return u < 0.4 ? k.copy(cold).lerp(dull, u / 0.4) : u < 0.8 ? k.copy(dull).lerp(glow, (u - 0.4) / 0.4) : k.copy(glow).lerp(bright, (u - 0.8) / 0.55); };
    const share = () => E / M.FULL_KWH, outAir = () => M.rockTemp(1, share());
    function paint() {
      const s = share();
      silos.forEach(({ rocks, level }) => { for (let i = 0; i < N; i++) rocks.setColorAt(i, tint(M.rockTemp(level[i], s))); rocks.instanceColor.needsUpdate = true; });
      lit.intensity = 9 * s; lit.position.y = 1.6 + 2.6 * (1 - s / 2);
      const inn = mode > 0 && E < M.FULL_KWH, ex = mode < 0;
      volts.visible = inn; out.visible = ex; if (ex) out.color(tint(outAir()).getHex());
      silos.forEach((q) => q.f.forEach((f) => { f.visible = inn || ex; f.speed = inn ? 1.6 : -1.6; }));
      coilMat.color.setHex(inn ? 0xff6a1c : 0x5a4a44); coilMat.emissive.setHex(inn ? 0xff5a1f : 0); hand.rotation.z = -(h / 24) * 2 * PI;
      if (!U) return;
      const hh = `${String(Math.floor(h) % 24).padStart(2, '0')}:${String(Math.floor((h % 1) * 60)).padStart(2, '0')}`, mwh = ui.fmt(E / 1000, 1), okHour = M.within(h, M.CHEAP);
      U.nums.set({ t: hh, e: mwh, a: ui.fmt(outAir()) }); tags.air.el.textContent = `Air out: ${ui.fmt(outAir())} °C`; tags.air.w = 0; tags.air.visible = ex;
      const spentDay = bought > 1 ? cheap / bought : 1;
      if (ex && E <= 0) U.v.say('bad', 'The cool band has reached the top, and the air comes out at 100 °C. Fill the rocks again before you ask for more.', 'Spent');
      else if (inn && !okHour) U.v.say('warn', `It is ${hh} and power is not cheap. The same heat costs more now.`, 'Paying the day price');
      else if (inn) U.v.say('ok', 'Cheap power heats the air. The hot band works its way down through the stones.', 'Filling');
      else if (ex) U.v.say('ok', `The fan has turned round. Air leaves the top at ${ui.fmt(outAir())} °C${spentDay > 0.99 ? ', heated with last night’s cheap power' : ''}.`, 'Giving heat back');
      else if (E >= M.FULL_KWH) U.v.say('ok', `Full: ${ui.fmt(M.FULL_KWH / 1000)} MWh.${bought > 1 ? ` ${ui.fmt(spentDay * 100)}% of it was bought in the cheap hours.` : ''}`, 'Rocks hot to the bottom');
      else if (E > 0) U.v.say('idle', `Resting with ${mwh} MWh in the rocks. In this picture no heat leaks out.`);
      else U.v.say('idle', bought > 1 && auto ? `The day is done. ${ui.fmt(bought / 1000)} MWh went in and came back out, ${ui.fmt(spentDay * 100)}% of it bought in the cheap hours.` : 'The rocks are at 100 °C, which counts as empty. It is 22:00 and power has just become cheap.');
    }
    function advance(hours) {
      while (hours > 1e-9) {
        const dh = Math.min(hours, 0.05); hours -= dh; if (auto) mode = M.plan(h);
        const e0 = E; E = M.step(E, mode, dh); if (E > e0) { bought += E - e0; if (M.within(h, M.CHEAP)) cheap += E - e0; if (E >= M.FULL_KWH - 1e-6) { E = M.FULL_KWH; sound.play('chime'); } } else if (e0 > 0 && E <= 1e-6) { E = 0; sound.play('no'); }
        h = (h + dh) % 24; if (auto) { left -= dh; if (left <= 1e-6) { left = 0; mode = 0; h = M.CHEAP[0]; break; } }
      }
    }
    function runDay() {
      if (calm && auto && left > 0) { advance(left > 15 ? 9 : left > 5 ? 6.5 : left); } else { E = 0; bought = cheap = 0; h = M.CHEAP[0]; auto = true; left = 24; mode = 1; if (calm) advance(5); else sound.play('whoosh'); }
      done('basalt'); U.pick.set(''); U.go.label(calm && left > 0 ? 'Later that day' : 'Run the day again'); paint();
    }
    function hold(m) { auto = false; left = 0; mode = m; if (calm) advance(m ? 3 : 0); done('basalt'); sound.play('clunk'); U.go.label('Run one day'); U.pick.set(String(m)); paint(); }
    paint();

    return {
      group: g,
      enter(here, el) {
        const v = ui.verdict(), nums = ui.readouts({ t: ['Time'], e: ['Heat in the rocks', 'MWh'], a: ['Top of the rocks', '°C'] }), go = ui.button('Run one day', runDay, { kind: 'main' });
        const pick = ui.choice({ label: 'Or work the fan yourself', options: [['1', 'Fill'], ['0', 'Rest'], ['-1', 'Take heat out']], value: mode || E ? String(mode) : '0', onChange: (x) => hold(+x) });
        U = { v, nums, go, pick };
        el.append(go, v, nums, pick, ui.note('The day is an example made up for this page. Blue on the clock is cheap power, orange is when the heat is wanted. You can also click a silo.'));
        const T = (t, x, y, z, cls = 'tag', prio = 1) => here.tag(t, V(x + O.x, y + O.y, z + O.z), { cls, prio });
        tags = { air: T('Air out', 5.4, 4.1, 0.3, 'tag hot', 6), r: T(`${ui.fmt(d.basalt_media_mass_tonnes)} tonnes of crushed basalt`, 0, 6.6, 0, 'tag', 5), clock: T('Cheap power in blue', -6.1, 5.1, 0.9, 'tag cold', 4), who: T('No user yet', 7.75, 2.4, 0.4, 'tag', 3) };
        silos.forEach((s) => here.onClick(s.hit, () => hold(mode > 0 ? -1 : 1)));
        if (innerWidth <= 760) { const { pos, target } = view; const at = [target[0], target[1] + 1, target[2]]; world.flyTo({ pos: pos.map((v, i) => at[i] + (v - target[i]) * 2.2), target: at, time: 1.7 }); } // a phone shows less width
        paint();
      },
      tick(dt) {
        const live = mode && !(mode > 0 && E >= M.FULL_KWH); if (!calm && live) { spin += dt * 9 * Math.sign(mode); blades.rotation.y = spin; }
        if (live) { silos.forEach((s) => s.f.forEach((f) => f.tick(dt))); volts.tick(dt); out.tick(dt); }
        if (calm) return;
        if (auto && left > 0) { advance(dt * 1.35); paint(); if (left <= 0) U?.go.label('Run the day again'); }
        else if (!auto && mode) { advance(dt * 1.1); paint(); }
      },
      exit() { auto = false; left = 0; mode = 0; U = null; tags = null; },
    };
  },
};
