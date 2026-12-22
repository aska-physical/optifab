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
  /** Point the sharp part of the shadow at what is being looked at. */
  function aimShadow(at, size) {
    if (Math.abs(size - shadowSize) > shadowSize * 0.15) {
      shadowSize = size;
      Object.assign(sun.shadow.camera, { left: -size, right: size, top: size, bottom: -size, near: 1, far: 420 });
      sun.shadow.camera.updateProjectionMatrix();
    }
    const step = size / 40; // snapped, so edges do not crawl
    sun.target.position.set(Math.round(at.x / step) * step, Math.round(at.y / step) * step, Math.round(at.z / step) * step);
    sun.position.copy(sun.target.position).addScaledVector(sunDir, 200);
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

  function flyTo({ pos, target, fov = 30, time = 1.6 }) {
    const p1 = Array.isArray(pos) ? V(...pos) : pos.clone(), t1 = Array.isArray(target) ? V(...target) : target.clone();
    // A tall, narrow view needs more distance to show the same width.
    const w = innerWidth - inset.left, h = innerHeight - inset.bottom, k = clamp(1.25 / (w / h), 1, inset.bottom ? 2.1 : 3);
    p1.sub(t1).multiplyScalar(k).add(t1);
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
    const t = { el, at: at.isVector3 ? at : V(...at), prio, solid, visible: true, text(s) { el.textContent = s; t.w = 0; }, remove() { el.remove(); tags.delete(t); } };
    tags.add(t); return t;
  }
  function placeTags() {
    const W = canvas.clientWidth, H = canvas.clientHeight, taken = [];
    for (const t of [...tags].sort((a, b) => b.prio - a.prio)) {
      q.copy(t.at).project(camera);
      let on = t.visible && q.z < 1 && Math.abs(q.x) < 1.05 && Math.abs(q.y) < 1.05;
      if (on) {
        const x = ((q.x + 1) / 2) * W, y = ((1 - q.y) / 2) * H;
        if (!t.w) { t.w = t.el.offsetWidth; t.h = t.el.offsetHeight; }
        const b = [x - t.w / 2 - 3, y - t.h - 3, x + t.w / 2 + 3, y + 3];
        const clash = taken.some((o) => b[0] < o[2] && b[2] > o[0] && b[1] < o[3] && b[3] > o[1]);
        if (clash && !t.solid) t.el.classList.add('small'); else { t.el.classList.remove('small'); taken.push(b); }
        t.el.style.transform = `translate(${x.toFixed(1)}px, ${y.toFixed(1)}px)`;
      }
      if (t.on !== on) { t.on = on; t.el.style.visibility = on ? '' : 'hidden'; }
    }
  }

  // ------------------------------------------------------------------ time
  const ticks = new Set();
  /** Run `fn(dt, t)` each frame. Returns a function that stops it. */
  function onTick(fn) { ticks.add(fn); return () => ticks.delete(fn); }
  let dpr = Math.min(devicePixelRatio || 1, 2), slow = 0, last = 0, clock = 0;
  function size() {
    const w = canvas.clientWidth, h = canvas.clientHeight;
    renderer.setPixelRatio(dpr); renderer.setSize(w, h, false); camera.aspect = w / h; camera.updateProjectionMatrix();
  }
  addEventListener('resize', size);
  const aim = V();
  function frame(now) {
    requestAnimationFrame(frame);
    if (document.hidden) { last = now; return; }
    const raw = (now - last) / 1000; last = now;
    const dt = clamp(raw, 0, 0.05); clock += dt;
    // Drop the resolution, one step at a time, on machines that cannot keep up.
    slow = raw > 0.034 ? slow + 1 : Math.max(0, slow - 0.5);
    if (slow > 45 && dpr > 0.85) { dpr = Math.max(0.85, dpr * 0.8); slow = 0; size(); }
    if (flight) flight.step(dt);
    for (const f of ticks) f(dt, clock);
    if (Math.abs(night - nightGoal) > 0.002) applyNight((night = damp(night, nightGoal, calm ? 99 : 3, dt)));
    if (!api.locked) controls.update();
    inset.l = calm ? inset.left : damp(inset.l, inset.left, 6, dt); inset.b = calm ? inset.bottom : damp(inset.b, inset.bottom, 6, dt);
    const W = canvas.clientWidth, H = canvas.clientHeight;
    camera.setViewOffset(W, H, -inset.l / 2, inset.b / 2, W, H);
    aim.copy(controls.target); aimShadow(aim, clamp(camera.position.distanceTo(aim) * 0.62, 7, 105));
    renderer.render(scene, camera);
    placeTags();
  }

  const api = {
    THREE, renderer, scene, camera, controls, canvas, overlay, calm, locked: false,
    flyTo, setInset, onClick, onDrag, tag, onTick,
    setNight(on, now) { nightGoal = on ? 1 : 0; if (now) applyNight((night = nightGoal)); }, isNight: () => nightGoal === 1,
    onNight(f) { nightHooks.push(f); f(night); },
    start() { size(); applyNight(night); requestAnimationFrame((t) => { last = t; frame(t); }); },
  };
  return api;
}
