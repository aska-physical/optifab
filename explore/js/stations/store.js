import { rideThrough, PCM_KWH, WATER_KWH_M3, PCM_KWH_M3 } from '../models/store.js';

export default {
  id: 'store', zone: 'cool', el: ['G1'], prio: 6,
  pin: [36, 5.6, 9], name: 'Cold battery', hook: 'Cut the power and see how long the cold lasts',
  title: 'A battery that holds cold',
  lede: 'When the power fails, the servers keep making heat but the cooling stops. Three tanks of salt that melts at room temperature soak it up, like ice in a cool box, while the generators start.',
  view: { pos: [58, 11, 33], target: [35, 2.6, 9] },
  isolate: { hide: ['trees', 'people'] },
  value: [
    { big: '15 min', label: 'of full cooling with the plant off', was: 'Plain water in the same tanks: 5.75 min' },
    { big: '83 m³', label: 'of tank for 2,500 kWh of cold', was: 'Water would need 217 m³' },
  ],
  site: [
    { h: 'What you would install', p: 'Three insulated tanks, each about 3.3 m across and 3.3 m high, on a plain concrete pad. Inside are sealed capsules of salt hydrate with water running between them. There is nothing to wind up and nothing that spins.' },
    { h: 'What is different on the job', p: 'The tanks take 62% less room than water tanks for the same job, so the pad and the pipe runs shrink with them. They need a crane lift, two flanged connections each and insulation.' },
    { h: 'Why it matters to the owner', p: 'Generators need time to start and pick up load. Until they do, this store is all that stands between the racks and a heat trip.' },
  ],
  hood: [
    { h: 'Why salt beats water', p: 'Water stores cold only by warming up. Over a 9 °C swing that gives 11.5 kWh in each cubic metre. The salt also **melts**, and melting takes in a lot of heat at one temperature. Packed at 40% by volume it holds 30 kWh in each cubic metre.' },
    { eq: 'time = store ÷ (IT load × (1 − share shed))\n15 min = 2,500 kWh ÷ 10,000 kW' },
    { h: 'It is a budget, not a constant', p: 'Shed half the load and the same store lasts twice as long. The [gate](#gate) spends this budget: every outage and every burst above the cooling capacity is charged to it.' },
    { p: 'The 15 minutes counts heat from the servers only. Lights, walls and other fixed loads add 0.213 MW, and with those counted full load lasts 14.69 minutes.' },
  ],
  sure: [
    { h: 'What we are assuming', list: ['30 kWh/m³ is a published figure for one product (HS24). No sample has been tested here.', 'The store starts full. Nothing here models how it recharges.', 'Heat reaches the capsules as fast as the racks make it. Real capsules slow down as they melt.'] },
    { h: 'What would prove us wrong', p: 'A bench test of one tank at 3.3 MW. If the capsules cannot take heat that fast, the time is shorter.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'tank volume, water comparison'], ['aska-physical/funi-frame', 'verify.py', 'store size and salt figures'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 4, the thermal budget']],

  setup({ kit, ui, sound, facts, done, building }) {
    const { THREE, V, own, cyl, group, clamp, heat, puffs } = kit;
    const f = facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, fixed = facts.campus.plant.minimum_load.envelope_gain_MW + facts.campus.plant.minimum_load.other_overhead_MW;
    // Cut-away tanks: glass shells with the melting salt inside, drawn over the closed ones
    const tanks = [], g = group();
    for (let i = 0; i < 3; i++) {
      const salt = own(0xffffff, { roughness: 0.4 });
      const caps = new THREE.InstancedMesh(new THREE.SphereGeometry(0.17, 12, 10), salt, 420), d = new THREE.Object3D();
      let n = 0;
      for (let y = 0; y < 14; y++) for (let k = 0; k < 30; k++) { const a = k * 2.4 + y * 0.7, r = 1.45 * Math.sqrt((k + 0.5) / 30); d.position.set(Math.cos(a) * r, 0.4 + y * 0.225, Math.sin(a) * r); d.updateMatrix(); caps.setMatrixAt(n++, d.matrix); }
      const t = group(caps, cyl(1.68, 3.35, own(0xbfe6f2, { opacity: 0.22, roughness: 0.1 }), 0, 0.25), cyl(1.72, 0.14, 'cold', 0, 3.55), cyl(1.75, 0.25, 'concrete'));
      t.position.set(36, 0, 9 + i * 4.1 - 4.1); g.add(t); tanks.push({ caps, salt });
    }
    const steam = puffs(V(36, 3.6, 9), { n: 18, rise: 4, spread: 2, color: 0xffb08a, opacity: 0.3 }); steam.amount = 0; g.add(steam);
    let left = PCM_KWH, off = false, it = 10, shed = 0, fill = 'salt', T = 0, speed = 45, ui_ = null;
    const full = () => (fill === 'salt' ? PCM_KWH : f.pcm_ride_through_volume_m3 * WATER_KWH_M3);
    const c = new THREE.Color();
    function paint() {
      const u = 1 - left / full();
      tanks.forEach(({ caps }) => { for (let i = 0; i < 420; i++) { const top = Math.floor(i / 30) / 14; const melted = clamp((u - (1 - top) * 0.86) * 7); caps.setColorAt(i, fill === 'salt' ? c.setHex(0xf6fbff).lerp(heat(0.86), melted) : heat(0.16 + 0.7 * u, c)); } caps.instanceColor.needsUpdate = true; });
      steam.amount = left <= 0 ? 1 : 0;
      if (!ui_) return;
      const mins = rideThrough(full(), it, shed);
      ui_.nums.set({ left: left <= 0 ? '0' : ui.fmt(left), time: `${Math.floor(T)}:${String(Math.floor((T % 1) * 60)).padStart(2, '0')}` });
      if (!off && left === full()) ui_.v.say('idle', `Fully charged. At this load it lasts ${mins > 600 ? 'over ten hours' : ui.fmt(mins, mins < 100 ? 1 : 0) + ' minutes'}.`);
      else if (left <= 0) ui_.v.say('bad', `The store ran out after ${ui.fmt(T, 1)} minutes. The racks are overheating.`, 'Too hot');
      else ui_.v.say(left < full() * 0.25 ? 'warn' : 'ok', off ? 'Heat is melting the salt from the top down. The servers have not noticed.' : `Power is back with ${ui.fmt(left)} kWh to spare.`, off ? 'Still cool' : 'Made it');
    }
    function reset() { off = false; left = full(); T = 0; ui_?.go.label('Cut the power'); paint(); }
    return {
      group: g,
      enter(here, el) {
        building.isolate({ hide: ['trees', 'people', 'pcm'] });
        const v = ui.verdict(), nums = ui.readouts({ time: ['Time without cooling', 'min'], left: ['Cold left', 'kWh'] });
        const go = ui.button('Cut the power', () => { if (left <= 0 || (off === false && left < full())) reset(); off = !off; sound.play(off ? 'alarm' : 'clunk'); go.label(off ? 'Power back on' : 'Refill and try again'); if (!off) done('store'); paint(); }, { kind: 'main' });
        ui_ = { v, nums, go };
        el.append(go, v, nums,
          ui.slider({ label: 'Server load', min: 1, max: 10, step: 0.5, value: it, unit: 'MW', onInput: (x) => { it = x; if (!off) reset(); } }),
          ui.slider({ label: 'Load shed when the power goes', min: 0, max: 80, step: 5, value: shed * 100, unit: '%', onInput: (x) => { shed = x / 100; if (!off) reset(); }, hint: 'Pausing work that can wait makes the cold last longer.' }),
          ui.choice({ label: 'Fill the tanks with', options: [['salt', 'Melting salt'], ['water', 'Plain water']], value: fill, onChange: (x) => { fill = x; reset(); } }));
        here.tag('Melting salt capsules', V(36, 3.9, 4.9)); here.tag(`${ui.fmt(f.pcm_ride_through_volume_m3)} m³ in three tanks`, V(36, 3.9, 13.1));
        reset();
      },
      tick(dt) {
        steam.tick(dt);
        if (!off || left <= 0) return;
        const m = (dt * speed) / 60; T += m; left = Math.max(0, left - (it * (1 - shed) * 1000 * m) / 60);
        if (left <= 0) { sound.play('alarm'); ui_.go.label('Refill and try again'); off = false; done('store'); }
        paint();
      },
      exit() { off = false; ui_ = null; },
    };
  },
};
