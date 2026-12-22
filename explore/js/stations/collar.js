import { ORDINARY, THICKER, OURS, PSF, limit, punch } from '../models/collar.js';

const TOP = 2.7, Z = 30.6, HALF = 2.2, BACK = -2.6, FRONT = 0.25, STEP = 1.875, MOST = 12;   // m, and kPa for each rack drawn
const WIDE = { ...OURS, col: 700 };
const share = (kind, lop) => `${Math.round(punch(kind, 15, lop).use * 100)}%`, EVEN = share(OURS), ONE = share(OURS, true);   // at the design load

// A phone shows a narrow strip, so the camera stands further back there
const back = (pos, target, k) => (innerWidth <= 760 ? { fov: 30, target: [target[0], target[1] + 0.9, target[2]], pos: pos.map((p, i) => target[i] + (p - target[i]) * k + (i === 1 ? 0.9 : 0)) } : { pos, target, fov: 30 });

export default {
  id: 'collar', zone: 'floor', el: ['S1'], prio: 7,
  pin: [0, 4.9, 18], name: 'Column collar', hook: 'Pile on racks until the column punches through',
  title: 'A collar that holds, if the racks stand evenly',
  lede: `Push a pencil against a sheet of paper and it goes straight through. A heavy floor on a thin column fails the same way. We squeeze the floor around the column with a belt of memory steel and stitch it with carbon bars. Loaded evenly it uses ${EVEN} of its strength. Fill one side first and it needs ${ONE}, so today it fails.`,
  get view() { return back([2.9, 4.1, 46.7], [0.25, 2.2, Z], 2.2); },
  isolate: { hide: ['trees', 'people', 'truck'] },
  value: [
    { big: EVEN, label: 'of its strength used with full racks all round', was: `A plain 310 mm slab would need ${share(THICKER)}. A real one would be thickened there` },
    { big: ONE, label: 'with full racks on one side only. It fails', was: 'It needs a wider column head, or a frame that takes the twist' },
  ],
  site: [
    { h: 'What you would install', p: 'A flat ring of memory steel and a set of short carbon bars at each column head, set in place before the concrete. Once the concrete has hardened, the ring is warmed with a current, as the floor strips are, and it squeezes the concrete around the column.' },
    { h: 'What is different on the job', p: `Racks usually go in on one side first. With this head, both sides of a column have to fill together. One side alone reaches the limit at about ${Math.floor(limit(OURS, true) / PSF)} psf, short of the 313 it is meant to carry.` },
    { h: 'What to ask us about', p: 'This is the tightest part of the whole building, and it is not ready to build. The one-sided load has to be designed out. The pads of the [quiet mounts](#vibration) sit at the same column head, and the two have not been fitted together in one design.' },
  ],
  hood: [
    { h: 'What is being checked', p: 'A slab fails at a column by a cone of concrete tearing out. The check draws a square around the column, half a slab depth out, and compares the force crossing it with the shear strength of the concrete there. The rules are those of ACI 318-19, sections 22.6 and 8.4.4.2.' },
    { eq: 'V = (1.2 D + 1.6 q) × (81 m² − b²)\nb = column + d,  b₀ = 4b\nD = floor weight + 1 kPa, q = racks, d = working depth' },
    { h: 'What the ring and bars add', p: 'Squeezing concrete sideways makes it harder to tear. With a squeeze of 3.8 MPa from the ring and 480 kN from the carbon bars, the strength is:' },
    { eq: 'R = 0.75 [ (0.29 √35 + 0.30 × 3.8) b₀ d\n           + 480 kN ] = 2,756 kN' },
    'The plain 310 mm slab has 1,276 kN against 2,730 needed. Take the ring off our own floor and it has 1,810 kN against 2,208 needed. The extra depth is not enough by itself.',
    { h: 'Racks on one side', p: 'Lopsided racks try to twist the floor off the column. The code sends 40% of that twist into the same square of concrete, and one edge gets the worst of it.' },
    { eq: 'M = 0.07 × 0.8 q × 9 m × (9 m − column)²\nv = V / (b₀ d) + 0.4 M (b/2) / J\nM = twist, v = highest shear stress\nat q = 15 kPa: 1.973 + 0.674 = 2.648 MPa against 2.463 allowed' },
    'J measures how well that square of concrete resists twist. The check keeps the full weight of both sides and adds the twist on top, which is cautious. Count only the racks that are there and our copy of the formula gives 73%. A checker would still expect the cautious sum to pass.',
    { h: 'What the wider head does', p: 'Swelling the top of the column from 500 to 700 mm makes the square bigger, so the same force is spread over more concrete. In our copy of the formula the lopsided case drops from 107% to 84%. It is not in the design yet and nobody upstream has checked it. A frame that takes the twist would be another way.' },
    { h: 'What is drawn and not computed', p: 'The slope of the cone, the moment the floor lets go and the way it falls. We drop a floor as soon as it passes the code limit. That limit has safety factors in it, so a real slab should hang on for longer. Both floors are cut off at the front, and our ring and bars are drawn in front of the cut, so you can see in.' },
  ],
  sure: [
    { h: 'What we are assuming', list: ['The ring keeps squeezing at 3.8 MPa for the life of the building.', 'The code rule for squeezed concrete was written for tensioned cables. We apply it to a ring.', 'The concrete round the column is solid and 335 mm deep to the steel. The floor pieces are a 55 mm shell on ribs, so a solid head has to be cast there. It is not designed, and its weight is not counted. Nor is the member that carries the ends of the pieces that stop between columns.', 'The ordinary slab is the plain case: 310 mm, as on every other page, with no studs and no thick pad. Heavy floors are normally given one or the other, and would then do much better than this one.', `Our source certificate runs the same sum on a thinner slab, 250 mm. That one carries 2,608 kN on 934 kN, so it needs ${share(ORDINARY)} of its strength.`] },
    { h: 'What would prove us wrong', p: 'One column head, cast full size and pushed from below until it fails, once evenly and once off centre. Before the safety factor is taken off, the sum expects 3,675 kN. If it breaks well short of that, the squeeze is not doing what we claim.' },
  ],
  sources: [['aska-physical/funi-floors', 'results/certificate.json', 'both column heads at 313 psf'], ['aska-physical/funi-floors', 'verify.py', 'the punching formula run on this page'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 5, the tightest margin']],

  setup({ kit, ui, sound, done, building, world, calm }) {
    const { THREE, V, C, own, box, group, many, person, puffs, damp, clamp } = kit;
    const g = group(), conc = own('concrete'), grey = own('concreteDark'), red = own('bad', { basic: true });
    conc.emissive = new THREE.Color(C.concrete); grey.emissive = new THREE.Color(C.concreteDark); world.onNight((q) => { conc.emissiveIntensity = grey.emissiveIntensity = 0.3 * q; });   // site lights after dark

    /** A solid between two plan rectangles. `top` and `bot` are [x0, x1, z0, z1]; `deep(x, z)` is its thickness. */
    function chunk(top, bot, deep, m, n = 14) {
      const P = [], put = (...q) => q.forEach((v) => P.push(...v));
      const pt = (r, u, w, y) => { const x = r[0] + (r[1] - r[0]) * u, z = r[2] + (r[3] - r[2]) * w; return [x, y === null ? -deep(x, z) : 0, z]; };
      const T = (u, w) => pt(top, u, w, 0), B = (u, w) => pt(bot, u, w, null), quad = (a, b, c, d) => put(a, b, c, a, c, d);
      quad(T(0, 1), T(1, 1), T(1, 0), T(0, 0));
      for (let i = 0; i < n; i++) {
        const a = i / n, b = (i + 1) / n;
        for (let j = 0; j < n; j++) quad(B(a, j / n), B(b, j / n), B(b, (j + 1) / n), B(a, (j + 1) / n));
        quad(B(a, 1), B(b, 1), T(b, 1), T(a, 1)); quad(B(b, 0), B(a, 0), T(a, 0), T(b, 0)); quad(B(0, a), B(0, b), T(0, b), T(0, a)); quad(B(1, b), B(1, a), T(1, a), T(1, b));
      }
      const G = new THREE.BufferGeometry(); G.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); G.computeVertexNormals();
      const o = new THREE.Mesh(G, m); o.castShadow = o.receiveShadow = true; return o;
    }
    const { face, side } = building.rackMats, rackGeo = new THREE.BoxGeometry(0.6, 1.9, 1.05), d = new THREE.Object3D();
    const slots = Array.from({ length: MOST }, (_, i) => { const c = [0, 1, 2][Math.floor(i / 2) % 3], s = i % 2 ? -1 : 1; return [s * (0.36 + c * 0.69), i < 6 ? -0.62 : -1.86]; });

    /** One column with the floor around it. */
    function rig(x, ours) {
      const deep = ours ? (px, pz) => 0.115 + 0.265 * (1 - (2 * Math.min(4.5, Math.max(0, Math.hypot(Math.max(0, Math.abs(px) - 0.25), Math.max(0, Math.abs(pz) - 0.25))))) / 9) ** 2 : () => 0.31;
      const t = deep(0, 0), out = 0.25 + t * 1.45, m = ours ? conc : grey, in_ = [-0.25, 0.25, -0.25, FRONT];
      const floor = group(
        chunk([-HALF, -out, BACK, FRONT], [-HALF, -0.25, BACK, FRONT], deep, m), chunk([out, HALF, BACK, FRONT], [0.25, HALF, BACK, FRONT], deep, m), chunk([-out, out, BACK, -out], [-0.25, 0.25, BACK, -0.25], deep, m));
      const plug = chunk([-out, out, -out, FRONT], in_, deep, m, 6);
      const col = box(0.5, TOP - t, 0.5, m); col.position.y -= TOP;
      const base = box(1.1, 0.3, 1.1, grey, 0, -TOP), head = chunk([-0.35, 0.35, -0.35, 0.35], in_, () => 0.26, conc, 1); head.position.y = -t; head.visible = false;
      const o = group(floor, plug, col, base, head); o.position.set(x, TOP, Z); g.add(o);
      // Rebar ends in the cut face
      floor.add(many(new THREE.CylinderGeometry(0.009, 0.009, 0.012, 8).rotateX(Math.PI / 2), 'steel', 22, (i, q) => { const s = i < 11 ? -1 : 1, px = s * (out + 0.06 + (i % 11) * 0.135); q.position.set(px, -0.032, FRONT + 0.002); }));
      // The cone, shown as red lines on the cut face
      const cone = group(); for (const s of [-1, 1]) { const L = Math.hypot(out - 0.25, t), l = new THREE.Mesh(new THREE.BoxGeometry(L, 0.022, 0.012).translate(L / 2, 0, 0), red); l.position.set(s * 0.25, -t, FRONT + 0.006); l.rotation.z = s > 0 ? Math.atan2(t, out - 0.25) : Math.PI - Math.atan2(t, out - 0.25); cone.add(l); } o.add(cone);
      if (ours) {
        // The ring and the bars, carried on in front of the cut so they can be seen
        const R = 0.56, band = group(box(2 * R + 0.03, 0.11, 0.035, 'memory', 0, -0.37, R), box(2 * R + 0.03, 0.15, 0.035, 'memory', 0, -0.27, -R), box(0.035, 0.15, 2 * R + 0.03, 'memory', R, -0.27), box(0.035, 0.15, 2 * R + 0.03, 'memory', -R, -0.27));
        band.add(box(0.13, 0.2, 0.06, 'steel', 0, -0.295, R + 0.04), many(new THREE.CylinderGeometry(0.018, 0.018, 0.05, 6).rotateX(Math.PI / 2), 'galv', 4, (i, q) => q.position.set((i % 2 ? 1 : -1) * 0.04, i < 2 ? -0.15 : -0.24, R + 0.085)));
        const bars = many(new THREE.CylinderGeometry(0.014, 0.014, 0.52, 10), 'carbon', 12, (i, q) => { const a = (Math.floor(i / 3) * Math.PI) / 2, off = (i % 3 - 1) * 0.15, r = 0.45; q.position.set(Math.sin(a) * r + Math.cos(a) * off, -0.175, Math.cos(a) * r - Math.sin(a) * off); q.rotation.set(0, a, 0); q.rotateX(Math.PI / 4 + Math.PI / 2); });
        // Two more bars lie in the cut itself, crossing the line where the cone would tear
        o.add(band, bars, many(new THREE.CylinderGeometry(0.017, 0.017, 0.44, 10), 'carbon', 2, (i, q) => { q.position.set((i ? 1 : -1) * 0.44, -0.2, FRONT + 0.02); q.rotation.z = (i ? 1 : -1) * 0.85; }));
      }
      const racks = new THREE.InstancedMesh(rackGeo, [side, side, side, side, face, face], MOST); racks.castShadow = true; racks.frustumCulled = false; floor.add(racks);
      const dust = puffs(V(0, -TOP + 0.05, -0.6), { n: 26, rise: 1.5, spread: 2.8, size: 0.5, color: 0xd9d2c4, opacity: 0.4, speed: 2 }); dust.amount = 0; o.add(dust);
      return { o, floor, plug, head, cone, racks, dust, t, ours, on: slots.map(() => 0), y: 0, v: 0, tilt: 0, down: false, res: null, land: (TOP - t) };
    }
    const A = rig(-2.55, false), B = rig(2.55, true), rigs = [A, B];
    const fence = group(box(19, 5.6, 0.06, 0x3b5866), many(new THREE.BoxGeometry(0.03, 5.6, 0.02), 0x2c4450, 15, (i, q) => q.position.set(-8.54 + i * 1.22, 2.8, 0.04)), box(19, 0.09, 0.12, 0x2c4450, 0, 5.6, 0), box(19, 0.16, 0.12, 0x2c4450)); fence.position.set(0, 0, 26.3); g.add(fence);
    g.add(person(0, 0, Z - 3.2, 0.2));

    let n = 0, lop = false, wide = false, ui_ = null, T = [];
    const live = () => n * STEP, psf = () => live() / PSF;
    function solve(silent) {
      A.res = punch(THICKER, live(), lop); B.res = punch(wide ? WIDE : OURS, live(), lop); B.head.visible = wide;
      for (const r of rigs) { const down = r.res.use > 1; if (down && !r.down) { r.v = 0; if (!silent) sound.play('crack'); } r.down = down; r.cone.visible = r.res.use > 0.7; r.cone.children.forEach((l) => l.scale.set(clamp((r.res.use - 0.65) / 0.35), 1, 1)); }
      if (!ui_) return;
      const pc = (r) => `${ui.fmt(r.res.use * 100)}%`, { v, bars, add, slide } = ui_, hold = ui.fmt(B.res.R), push = ui.fmt(B.res.V);
      bars.set('a', A.res.use, pc(A)).set('b', B.res.use, pc(B)); slide.set(n);
      T.a.text(`Plain slab: ${pc(A)}`); T.a.el.className = `tag ${A.down ? 'bad' : 'ok'}`; T.b.text(`Ours: ${pc(B)}`); T.b.el.className = `tag ${B.down ? 'bad' : 'ok'}`;
      T.cone.visible = A.down; T.ring.visible = T.bars.visible = !B.down; T.head.visible = wide && !B.down;
      add.label(n >= MOST || B.down ? 'Clear the racks' : 'Add racks');
      if (B.down) v.say('bad', lop ? `Racks on one side twist the floor off its column. Ours is at ${pc(B)} of its strength and tears out.${wide ? '' : ' It needs a wider column head, or a frame that takes the twist. Try the wider head below.'}` : `At ${ui.fmt(psf())} psf the load is ${push} kN and ours can hold ${hold}. That is past the limit, and as far as it goes.`, 'Ours fails too');
      else if (A.down) v.say('ok', wide && lop ? `With the wider head the same sum gives ${pc(B)}, even with the racks on one side. It is not in the design yet.` : `The plain slab dropped and left a cone of concrete on the column. A real one would be thickened there. Ours is at ${pc(B)}: ${push} kN on a head that can hold ${hold}.${n === 8 && !lop ? ' This is the full 313 psf. Now try one side only.' : ''}`, lop ? 'Ours holds' : 'Ours holds, evenly loaded');
      else v.say('idle', n ? `The plain slab is at ${pc(A)}. One more should do it.` : 'Two columns, each holding up its share of floor. Nothing on them yet but their own weight.');
    }
    function add() { const clear = n >= MOST || B.down; n = clear ? 0 : n + 1; sound.play(clear ? 'whoosh' : 'thud'); solve(); if (A.down) done('collar'); }

    function pose(dt) {
      for (const r of rigs) {
        const want = r.down ? (lop ? r.land * 0.56 : r.land - 0.01) : 0, lean = r.down && lop ? Math.asin(clamp((r.land - want) / HALF)) * 0.98 : 0;
        if (calm) { r.y = want; r.tilt = lean; r.dust.amount = 0; }
        else if (r.down) { const before = r.y; r.v += 9.8 * dt; r.y = Math.min(want, r.y + r.v * dt); r.tilt = lean * (r.y / (want || 1)); if (before < want && r.y >= want) { sound.play('thud'); r.dust.amount = 1; } }
        else { r.v = 0; r.y = damp(r.y, 0, 7, dt); r.tilt = damp(r.tilt, 0, 7, dt); }
        r.floor.position.y = -r.y; r.floor.rotation.z = -r.tilt;
        r.dust.visible = r.dust.amount > 0.02; if (r.dust.visible) { r.dust.amount *= Math.exp(-dt * 0.7); r.dust.tick(dt); }
        const spill = r.y / r.land;
        slots.forEach(([x, z], i) => {
          const need = lop ? (x > 0 ? Math.floor(i / 2) < Math.ceil(n / 2) : false) : i < n; r.on[i] = calm ? +need : damp(r.on[i], +need, 9, dt);
          const e = r.on[i], a = spill * (((i * 7) % 5) - 2) * 0.05;
          d.position.set(x + a * 1.2, 0.952 + (1 - e) * 2.4 + Math.abs(a) * 0.2, z); d.rotation.set(spill * (((i * 3) % 5) - 2) * 0.03, a, a * 0.9); d.scale.setScalar(e < 0.12 ? 1e-4 : Math.min(1, e * 1.5)); d.updateMatrix(); r.racks.setMatrixAt(i, d.matrix);
        });
        r.racks.instanceMatrix.needsUpdate = true;
      }
    }

    return {
      group: g,
      enter(here, el) {
        const v = ui.verdict(), btn = ui.button('Add racks', add, { kind: 'main' });
        const bars = ui.bars({ title: 'Share of its strength used', max: 1.6, limit: { value: 1, text: 'Code limit' }, rows: [{ id: 'a', name: 'Plain 310 mm slab', value: 0, text: '' }, { id: 'b', name: 'Ours, with the ring', value: 0, text: '', kind: 'ours' }] });
        const slide = ui.slider({ label: 'Load on both floors', min: 0, max: MOST, step: 1, value: n, format: (x) => `${ui.fmt(x * STEP, x ? 1 : 0)} kPa, ${ui.fmt((x * STEP) / PSF)} psf`, onInput: (x) => { n = x; solve(); if (A.down) done('collar'); } });
        const where = ui.choice({ label: 'Where the racks stand', options: [['all', 'All round'], ['one', 'One side only']], value: 'all', onChange: (x) => { lop = x === 'one'; if (lop && n < 8) n = 8; solve(); if (A.down) done('collar'); } });
        const fix = ui.toggle({ label: 'Give ours a wider column head, 700 mm', value: false, onChange: (x) => { wide = x; sound.play('clunk'); solve(); } });
        ui_ = { v, bars, add: btn, slide };
        el.append(btn, v, bars, slide, where, fix, ui.note(`Each rack drawn stands for a row of them: ${ui.fmt(STEP, 1)} kPa over the whole 9 m bay. Eight make the full design load. On one side only, half as many stand on half the floor. A floor falls here as soon as it passes the code limit.`));
        T = { a: here.tag('', V(-2.55, TOP + 2.35, Z - 0.6), { prio: 9 }), b: here.tag('', V(2.55, TOP + 2.35, Z - 0.6), { prio: 9 }), cone: here.tag('The cone it tore out', V(-2.55, TOP + 0.05, Z), { prio: 5 }), ring: here.tag('Memory-steel ring', V(2.55 - 0.55, TOP - 0.11, Z + 0.62), { prio: 6 }), bars: here.tag('Carbon bars', V(2.55 + 0.72, TOP - 0.06, Z + 0.3), { prio: 5 }), head: here.tag('Wider head', V(2.55, TOP - 0.95, Z + 0.3), { prio: 4 }) };
        rigs.forEach((r) => { here.onClick(r.floor, add); here.onClick(r.plug, add); });
        solve(true); pose(1);
      },
      tick: (dt) => pose(dt),
      exit() { n = 0; lop = wide = false; ui_ = null; solve(true); rigs.forEach((r) => { r.y = r.tilt = 0; }); },
    };
  },
};
