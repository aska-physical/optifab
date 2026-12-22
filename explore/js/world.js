// The stage: renderer, light, camera, picking, labels and time.
import * as THREE from 'three';
import { OrbitControls } from 'three/addons/OrbitControls.js';
import { V, clamp, lerp, damp } from './kit.js';

const ease = (t) => (t < 0.5 ? 4 * t * t * t : 1 - (-2 * t + 2) ** 3 / 2);

export function createWorld(canvas, overlay) {
  const calm = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true, powerPreference: 'high-performance' });
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  renderer.shadowMap.autoUpdate = false; // see `look` below
  renderer.toneMapping = THREE.NeutralToneMapping;
  renderer.toneMappingExposure = 1.0;

  const scene = new THREE.Scene();
  const camera = new THREE.PerspectiveCamera(30, 1, 0.3, 1200);
  camera.position.set(95, 62, 118);

  // ---------------------------------------------------------------- light
  const hemi = new THREE.HemisphereLight(0xeef7fc, 0xcdbfae, 1.9);
  const sun = new THREE.DirectionalLight(0xfff1dc, 3.0);
  sun.position.set(58, 92, 66);
  sun.castShadow = true;
  sun.shadow.mapSize.set(2048, 2048);
  sun.shadow.bias = -0.0004; sun.shadow.normalBias = 0.06;
  const sunDir = sun.position.clone().normalize();
  scene.add(hemi, sun, sun.target);
  let shadowSize = 0;
  const aimed = V(Infinity);
  /** Point the sharp part of the shadow at what is being looked at. Returns true when it has moved. */
  function aimShadow(at, size) {
    const wider = Math.abs(size - shadowSize) > shadowSize * 0.15;
    if (wider) {
      shadowSize = size;
      Object.assign(sun.shadow.camera, { left: -size, right: size, top: size, bottom: -size, near: 1, far: 420 });
      sun.shadow.camera.updateProjectionMatrix();
    }
    const step = size / 40; // snapped, so edges do not crawl
    sun.target.position.set(Math.round(at.x / step) * step, Math.round(at.y / step) * step, Math.round(at.z / step) * step);
    sun.position.copy(sun.target.position).addScaledVector(sunDir, 200);
    const moved = wider || !aimed.equals(sun.target.position); aimed.copy(sun.target.position);
    return moved;
  }

  let night = 0, nightGoal = 0;
  const nightHooks = [];
  const D = { hs: new THREE.Color(0xeef7fc), hg: new THREE.Color(0xcdbfae), s: new THREE.Color(0xfff1dc) };
  const N = { hs: new THREE.Color(0x5d86b8), hg: new THREE.Color(0x232c3d), s: new THREE.Color(0x9fc3f5) };
  function applyNight(k) {
    hemi.color.lerpColors(D.hs, N.hs, k); hemi.groundColor.lerpColors(D.hg, N.hg, k); hemi.intensity = lerp(1.9, 0.95, k);
    sun.color.lerpColors(D.s, N.s, k); sun.intensity = lerp(3.0, 0.75, k);
    nightHooks.forEach((f) => f(k));
  }

  // --------------------------------------------------------------- camera
  const controls = new OrbitControls(camera, canvas);
  Object.assign(controls, { enableDamping: true, dampingFactor: 0.08, minDistance: 2.5, maxDistance: 330, maxPolarAngle: 1.62, zoomToCursor: true, rotateSpeed: 0.7 });
  controls.target.set(0, 3, 0);
  let flight = null;
  const inset = { left: 0, bottom: 0, l: 0, b: 0 };
  /** Keep the subject centred in the part of the screen that no panel covers. Pixels. */
  function setInset(left, bottom) { inset.left = left; inset.bottom = bottom; }

  /** Where a view narrower than 5 to 4 has to stand, as a multiple of the distance it was drawn for. */
  const back = (w, h, most) => clamp(1.25 / (w / h), 1, most);
  /** Move the camera. A narrow view stands further back, unless `fit` is false. */
  function flyTo({ pos, target, fov = 30, time = 1.6, fit = true }) {
    const p1 = Array.isArray(pos) ? V(...pos) : pos.clone(), t1 = Array.isArray(target) ? V(...target) : target.clone();
    if (fit) p1.sub(t1).multiplyScalar(back(innerWidth - inset.left, innerHeight - inset.bottom, inset.bottom ? 2.1 : 3)).add(t1);
    flight?.done(false);
    if (calm || time === 0) { camera.position.copy(p1); controls.target.copy(t1); camera.fov = fov; return Promise.resolve(true); }
    const p0 = camera.position.clone(), t0 = controls.target.clone(), f0 = camera.fov;
    const far = p0.distanceTo(p1), lift = Math.min(16, far * 0.12);
    return new Promise((res) => {
      flight = { t: 0, step(dt) {
        this.t = Math.min(1, this.t + dt / time);
        const e = ease(this.t);
        camera.position.lerpVectors(p0, p1, e); camera.position.y += Math.sin(Math.PI * e) * lift;
        controls.target.lerpVectors(t0, t1, e); camera.fov = lerp(f0, fov, e);
        if (this.t === 1) this.done(true);
      }, done(ok) { flight = null; res(ok); } };
    });
  }
  // Touching the controls takes the camera back from a flight.
  const grab = () => flight?.done(false);
  canvas.addEventListener('pointerdown', grab); canvas.addEventListener('wheel', grab, { passive: true });

  // ------------------------------------------------------ picking, dragging
  const ray = new THREE.Raycaster(), ndc = new THREE.Vector2();
  const clickers = new Set(), drags = new Set();
  const shown = (o) => { for (; o; o = o.parent) if (!o.visible) return false; return true; };
  function hit(e, set) {
    const r = canvas.getBoundingClientRect();
    ndc.set(((e.clientX - r.left) / r.width) * 2 - 1, -((e.clientY - r.top) / r.height) * 2 + 1);
    ray.setFromCamera(ndc, camera);
    const list = [...set].filter((c) => shown(c.object));
    const hits = ray.intersectObjects(list.map((c) => c.object), true);
    for (const h of hits) for (let o = h.object; o; o = o.parent) { const c = list.find((q) => q.object === o); if (c) return { c, h }; }
    return null;
  }
  /** Call `fn(hit)` when the object is clicked or tapped. Returns a function that removes it. */
  function onClick(object, fn) { const c = { object, fn }; clickers.add(c); return () => clickers.delete(c); }
  /** Drag an object. `along` is a unit Vector3. `fn(metres moved, 'start' | 'move' | 'end')`. */
  function onDrag(object, along, fn) { const c = { object, along, fn }; drags.add(c); return () => drags.delete(c); }
  let down = null, dragging = null;
  function along(e, d) {
    // How far the pointer has gone along the axis, measured where the axis lies on screen.
    const a = d.at.clone().project(camera), b = d.at.clone().add(d.c.along).project(camera);
    const r = canvas.getBoundingClientRect(), dx = ((b.x - a.x) * r.width) / 2, dy = (-(b.y - a.y) * r.height) / 2, L2 = dx * dx + dy * dy || 1;
    return ((e.clientX - d.x) * dx + (e.clientY - d.y) * dy) / L2;
  }
  canvas.addEventListener('pointerdown', (e) => {
    down = { x: e.clientX, y: e.clientY };
    const d = drags.size && hit(e, drags);
    if (d) { dragging = { c: d.c, at: d.h.point.clone(), x: e.clientX, y: e.clientY }; controls.enabled = false; canvas.setPointerCapture(e.pointerId); d.c.fn(0, 'start'); }
  });
  canvas.addEventListener('pointermove', (e) => {
    if (dragging) return dragging.c.fn(along(e, dragging), 'move');
    if (e.pointerType === 'mouse' && !e.buttons) canvas.style.cursor = (drags.size && hit(e, drags)) ? 'grab' : (clickers.size && hit(e, clickers)) ? 'pointer' : '';
  });
  const up = (e) => {
    if (dragging) { dragging.c.fn(along(e, dragging), 'end'); dragging = null; controls.enabled = !api.locked; return; }
    if (down && Math.hypot(e.clientX - down.x, e.clientY - down.y) < 6 && e.type === 'pointerup') { const c = hit(e, clickers); c?.c.fn(c.h, e); }
    down = null;
  };
  canvas.addEventListener('pointerup', up); canvas.addEventListener('pointercancel', up);

  // --------------------------------------------------------------- labels
  const tags = new Set(), q = V();
  /** An HTML element pinned to a point. Options: `cls`, `on` (click), `prio` (higher wins when two overlap). */
  function tag(content, at, { cls = 'tag', on = null, prio = 0, solid = false } = {}) {
    const el = document.createElement(on ? 'button' : 'div');
    if (on) { el.type = 'button'; el.addEventListener('click', on); }
    el.className = cls;
    if (typeof content === 'string') el.textContent = content; else el.append(content);
    overlay.append(el);
    const t = { el, at: at.isVector3 ? at : V(...at), prio, solid, pin: cls === 'pin', edge: /^tag\b/.test(cls), visible: true, text(s) { el.textContent = s; t.w = 0; }, remove() { el.remove(); tags.delete(t); } };
    tags.add(t); return t;
  }
  // Pins are round, 34 pixels wide, and may carry a name on one side. Each finds a seat near its point, clear of the
  // others and of the words on the page. After that, the names are opened where there is room.
  const SEATS = [[0, 0], [36, 0], [-36, 0], [0, -38], [22, -34], [-22, -34], [38, -30], [-38, -30]];
  const R = 18, clash = (list, b) => list.some((o) => b[0] < o[2] && b[2] > o[0] && b[1] < o[3] && b[3] > o[1]);
  const seat = (t, [dx, dy]) => [t.x + dx - R, t.y + dy - 46, t.x + dx + R, t.y + dy - 9];
  const beside = (t, side, slack) => { const b = seat(t, SEATS[t.seat]); if (side > 0) b[2] += t.w - 34 + slack; else b[0] -= t.w - 34 + slack; return b; };
  let spots = '', still = 0;
  function placePins(pins, W, H) {
    // While the view moves a pin keeps the seat it has. Once the view has settled they are all seated afresh.
    const now = pins.map((t) => `${t.x.toFixed(1)},${t.y.toFixed(1)},${t.w}`).join(); still = now === spots ? still + 1 : 0; spots = now;
    if (still > 13) return; if (still === 13) pins.forEach((t) => { t.seat = t.side = 0; });
    const taken = [...api.avoid()], free = (b) => b[0] > 2 && b[1] > 2 && b[2] < W - 2 && b[3] < H - 2 && !clash(taken, b);
    const sat = pins.filter((t) => {
      const was = t.seat ?? 0; t.seat = [was, ...SEATS.keys()].find((k) => k < (W > 760 ? 9 : 4) && free(seat(t, SEATS[k])));
      if (t.seat !== undefined) taken.push(t.box = seat(t, SEATS[t.seat]));
      return t.seat !== undefined;
    });
    for (const t of sat) {
      taken.splice(taken.indexOf(t.box), 1);
      const was = t.side; t.side = [was, 1, -1].find((k) => k && free(beside(t, k, k === was ? 0 : 8))) ?? 0; // a little slack, so names do not flicker
      taken.push(t.side ? beside(t, t.side, 0) : t.box);
      const [dx, dy] = SEATS[t.seat], key = `${t.side},${t.seat}`;
      if (key !== t.key) {
        t.key = key; t.el.classList.toggle('small', !t.side); t.el.classList.toggle('west', t.side < 0);
        t.el.style.setProperty('--stem', `${Math.hypot(dx, 12 - dy)}px`); t.el.style.setProperty('--lean', `${Math.atan2(dx, 12 - dy)}rad`);
      }
      move(t, t.x + dx, t.y + dy); show(t, true);
    }
    for (const t of pins) if (t.seat === undefined) show(t, false);
  }
  const move = (t, x, y) => { const k = `translate(${x.toFixed(1)}px, ${y.toFixed(1)}px)`; if (k !== t.at_) t.el.style.transform = t.at_ = k; };
  const show = (t, on) => { if (t.on !== on) { t.on = on; t.el.style.visibility = on ? '' : 'hidden'; } };
  /** Slide a label in from the edges and out from under the buttons at the top. Its pointer stays on the point. */
  function nudge(t, W, bars) {
    const half = t.w / 2 + 6, left = t.x > inset.l ? inset.l : 0;
    let x = W - left > half * 2 ? clamp(t.x, left + half, W - half) : t.x, y = Math.max(t.y, t.h + 12);
    for (const b of bars) if (x + half > b[0] && x - half < b[2] && y - t.h - 6 < b[3] && y > b[1]) y = b[3] + t.h + 6;
    const tip = y > t.y + 1 ? 'none' : `${clamp(t.x - x, 10 - t.w / 2, t.w / 2 - 10).toFixed(0)}px`;
    if (tip !== t.tip) { t.tip = tip; t.el.style.setProperty('--tip', tip === 'none' ? '0px' : tip); t.el.style.setProperty('--stick', tip === 'none' ? '0px' : '7px'); }
    t.x = x; t.y = y;
  }
  function placeTags() {
    const W = canvas.clientWidth, H = canvas.clientHeight, taken = [], pins = [], bars = api.avoid().filter((b) => b[3] < 90);
    for (const t of [...tags].sort((a, b) => b.prio - a.prio)) {
      q.copy(t.at).project(camera);
      const on = t.visible && q.z < 1 && Math.abs(q.x) < 1 && Math.abs(q.y) < 1;
      if (!on) { show(t, false); continue; }
      t.x = ((q.x + 1) / 2) * W; t.y = ((1 - q.y) / 2) * H;
      if (!t.w) { if (t.pin) t.el.classList.remove('small'); t.w = (t.pin ? t.el.firstChild : t.el).offsetWidth; t.h = t.el.offsetHeight; t.key = ''; }
      if (t.pin) { pins.push(t); continue; }
      if (t.edge) nudge(t, W, bars);
      const b = [t.x - t.w / 2 - 3, t.y - t.h - 3, t.x + t.w / 2 + 3, t.y + 3], small = !t.solid && clash(taken, b);
      if (small !== t.el.classList.contains('small')) t.el.classList.toggle('small', small);
      if (!small) taken.push(b);
      move(t, t.x, t.y); show(t, true);
    }
    if (pins.length) placePins(pins, W, H); else spots = '';
  }
  // Names are measured once, and again when the fonts arrive or the page changes shape.
  const measure = () => { still = 0; spots = ''; tags.forEach((t) => { t.w = 0; }); };
  document.fonts?.ready.then(measure);

  // ------------------------------------------------------------------ time
  const ticks = new Set();
  /** Run `fn(dt, t)` each frame. Returns a function that stops it. */
  function onTick(fn) { ticks.add(fn); return () => ticks.delete(fn); }
  const DPR = Math.min(devicePixelRatio || 1, 2), MIN = Math.min(DPR, 0.85);
  let dpr = DPR, last = 0, clock = 0, wide = 0, W = 1, H = 1;
  function size() {
    W = canvas.clientWidth || 1; H = canvas.clientHeight || 1;
    renderer.setPixelRatio(dpr); renderer.setSize(W, H, false); camera.aspect = W / H; camera.updateProjectionMatrix(); redraw();
  }
  addEventListener('resize', () => {
    // Turning a phone changes how far back the camera has to stand to show the same thing.
    const k = back(innerWidth, innerHeight, 2.1);
    if (!api.locked && !flight && Math.abs(k / wide - 1) > 0.02) camera.position.sub(controls.target).multiplyScalar(k / wide).add(controls.target);
    wide = k; size(); measure();
  });

  /** Match the resolution to the machine: down a step after a slow second, and back up at most twice. A new size wipes the canvas, so it is drawn again at once. */
  let mean = 0.016, since = 0, ups = 2;
  function pace(raw) {
    if (raw > 0.4) return; // a hitch, such as a part being built, says nothing about the frame rate
    mean = lerp(mean, raw, 0.05); since += raw;
    if (mean > 0.03 && since > 1.2 && dpr > MIN) { dpr = Math.max(MIN, dpr * 0.8); since = 0; size(); renderer.render(scene, camera); }
    else if (mean < 0.0185 && since > 12 && dpr < DPR && ups) { ups--; dpr = Math.min(DPR, dpr / 0.8); since = 0; size(); renderer.render(scene, camera); }
  }

  // Nothing is drawn again until something on the stage has changed, and the shadows only when something that casts
  // one has moved. Each frame the scene is written down as a list of numbers and compared with the last list.
  const book = () => ({ was: new Float64Array(8192), n: 0, end: 0, changed: false });
  const put = (b, v) => { if (b.n === b.was.length) { const w = new Float64Array(b.n * 2); w.set(b.was); b.was = w; } if (b.was[b.n] !== v) { b.was[b.n] = v; b.changed = true; } b.n++; };
  const close = (b) => { const c = b.changed || b.n !== b.end; b.end = b.n; b.n = 0; b.changed = false; return c; };
  const looks = book(), casts = book();
  const tint = (c) => { if (c?.isColor) { put(looks, c.r); put(looks, c.g); put(looks, c.b); } };
  const image = (t) => { if (t) { put(looks, t.version); put(looks, t.offset.x); put(looks, t.offset.y); put(looks, t.repeat.x); put(looks, t.repeat.y); } };
  function paintOf(m) {
    put(looks, m.id); put(looks, m.version); put(looks, m.opacity); put(looks, m.visible ? 1 : 0); put(looks, m.emissiveIntensity ?? 0); put(looks, m.roughness ?? 0); put(looks, m.metalness ?? 0);
    tint(m.color); tint(m.emissive); image(m.map); image(m.emissiveMap); image(m.alphaMap);
    if (m.isShaderMaterial || Object.hasOwn(m, 'onBeforeCompile')) looks.changed = true; // its own numbers cannot be seen from here
  }
  function note(o) {
    if (!o.visible) return;
    const drawn = o.isMesh || o.isLine || o.isPoints || o.isSprite, b = drawn && !o.castShadow ? looks : casts, { position: p, quaternion: r, scale: s } = o;
    put(b, o.id);
    if (o.matrixAutoUpdate) { put(b, p.x); put(b, p.y); put(b, p.z); put(b, r.x); put(b, r.y); put(b, r.z); put(b, r.w); put(b, s.x); put(b, s.y); put(b, s.z); }
    else for (const v of o.matrix.elements) put(b, v);
    if (drawn) {
      const g = o.geometry;
      put(b, g.id); put(b, g.attributes.position?.version ?? 0); put(b, g.index?.version ?? 0); put(b, g.drawRange.start); put(b, g.drawRange.count); put(looks, g.attributes.color?.version ?? 0);
      if (o.isInstancedMesh) { put(b, o.count); put(b, o.instanceMatrix.version); put(looks, o.instanceColor?.version ?? 0); }
      if (Array.isArray(o.material)) o.material.forEach(paintOf); else paintOf(o.material);
    } else if (o.isLight && o !== sun) { put(looks, o.intensity); tint(o.color); tint(o.groundColor); }
    for (const c of o.children) note(c);
  }
  let due = 0, idle = 0, waits = 0;
  /** Draw the next frame whatever `note` finds. */
  function redraw() { idle = 9; waits = 9; }
  canvas.addEventListener('webglcontextrestored', redraw);
  function draw(raw) {
    const e = camera.matrixWorldInverse.elements, P = camera.projectionMatrix.elements;
    camera.updateMatrixWorld(); // also what the labels are placed with
    for (let i = 0; i < 16; i++) { put(looks, e[i]); put(looks, P[i]); }
    put(looks, night); put(looks, sun.intensity); put(looks, renderer.toneMappingExposure);
    const turned = aimShadow(controls.target, clamp(camera.position.distanceTo(controls.target) * 0.62, 7, 105));
    note(scene);
    const moved = close(casts); due = due || moved || turned; idle += raw; waits++;
    // Once a second it is drawn anyway, in case something changed that is not in the list.
    if (!close(looks) && !due && idle < 1) return false;
    // A machine that has already had to drop its resolution gets fresh shadows every third frame.
    if (due && (dpr === DPR || turned || waits > 2) || idle >= 1) { renderer.shadowMap.needsUpdate = true; due = false; waits = 0; }
    idle = 0; renderer.render(scene, camera); return true;
  }

  function frame(now) {
    requestAnimationFrame(frame);
    if (document.hidden) { last = now; return; }
    const raw = (now - last) / 1000; last = now;
    const dt = clamp(raw, 0, 0.05); clock += dt;
    if (flight) flight.step(dt);
    for (const f of ticks) f(dt, clock);
    if (Math.abs(night - nightGoal) > 0.002) applyNight((night = damp(night, nightGoal, calm ? 99 : 3, dt)));
    if (!api.locked) controls.update();
    for (const [k, goal] of [['l', inset.left], ['b', inset.bottom]]) inset[k] = calm || Math.abs(inset[k] - goal) < 0.3 ? goal : damp(inset[k], goal, 6, dt);
    camera.setViewOffset(W, H, -inset.l / 2, inset.b / 2, W, H);
    if (draw(raw)) pace(raw);
    placeTags();
  }

  const api = {
    THREE, renderer, scene, camera, controls, canvas, overlay, calm, locked: false,
    /** Boxes on the page that pins keep clear of, as [left, top, right, bottom]. Set by main.js. */
    avoid: () => [],
    flyTo, setInset, onClick, onDrag, tag, onTick,
    setNight(on, now) { nightGoal = on ? 1 : 0; if (now) applyNight((night = nightGoal)); }, isNight: () => nightGoal === 1,
    onNight(f) { nightHooks.push(f); f(night); },
    /** How much is hanging on the stage. For tests. */
    get load() { return { ticks: ticks.size, tags: tags.size, clickers: clickers.size, drags: drags.size, dpr }; },
    start() { wide = back(innerWidth, innerHeight, 2.1); size(); applyNight(night); requestAnimationFrame((t) => { last = t; frame(t); }); },
  };
  return api;
}
