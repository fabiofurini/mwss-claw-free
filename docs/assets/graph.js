// MWSS.createGraph: a small, dependency-free SVG view of a graph with fixed vertex positions, used by every example
// page. The page computes everything; the view only draws a "state" (classes of vertices, rings, highlighted edges,
// dashed segments, boxes, tags). Changing the state animates colours with CSS transitions (none with reduced motion).
//
// Label placement (the same rule on every page, in this file only): every weight label and every vertex tag is placed
// close to its vertex, at a small fixed distance, in the direction farthest from the incident edges (the bisector of
// the largest angular gap between them). If the label there would touch an edge, a dashed segment of the current
// state, a vertex (with its ring), a box, another label or the border of the figure, the nearest free position is used
// instead (48 directions, 4 distances, smallest change of direction first). Tags may ask for a direction with `pos`.
// The `w` field of a vertex only says that the vertex has a weight label; its value is not used for the direction
// unless the graph is created with `labelAnchors: 'data'`. API in docs/README.md.
window.MWSS = window.MWSS || {};
(() => {
  'use strict';
  const M = window.MWSS, NS = 'http://www.w3.org/2000/svg';
  const el = (tag, attrs = {}, parent) => {
    const e = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) if (v !== undefined && v !== null) e.setAttribute(k, v);
    if (parent) parent.appendChild(e);
    return e;
  };
  // "a_1" -> a with subscript 1; "u'" -> u with a prime; "Z_2" etc. Writes into an SVG <text>.
  function writeLabel(text, label, subSize) {
    text.textContent = '';
    const s = String(label).replace(/'/g, '′');
    const m = s.match(/^([^_]*)_\{?([^}]*)\}?(.*)$/);
    if (!m) { text.textContent = s; return; }
    text.appendChild(document.createTextNode(m[1]));
    const sub = el('tspan', {class: 'sub', dy: '0.35em'}, text); sub.textContent = m[2];
    if (subSize) sub.setAttribute('font-size', subSize);
    if (m[3]) { const rest = el('tspan', {dy: '-0.35em'}, text); rest.textContent = m[3]; }
  }
  M.writeLabel = writeLabel;
  M.plainLabel = l => String(l).replace(/_\{?([^}]*)\}?/, '$1').replace(/'/g, '′');
  M.texLabel = l => String(l).replace(/^([A-Za-z]+)_?\{?(\d+)\}?/, '$1_{$2}');
  const key = (a, b) => (a < b ? a + '|' + b : b + '|' + a);
  M.edgeKey = key;

  // ---- geometry for the placement of labels (rects are {x0, y0, x1, y1})
  const inflate = (r, p) => ({x0: r.x0 - p, y0: r.y0 - p, x1: r.x1 + p, y1: r.y1 + p});
  const rectHit = (a, b) => a.x0 < b.x1 && b.x0 < a.x1 && a.y0 < b.y1 && b.y0 < a.y1;
  const discHit = (r, c) => { const dx = Math.max(r.x0 - c.x, 0, c.x - r.x1), dy = Math.max(r.y0 - c.y, 0, c.y - r.y1); return dx * dx + dy * dy < c.r * c.r; };
  function segHit(r, s) { // Liang-Barsky clipping of the segment against the rect
    let t0 = 0, t1 = 1;
    const dx = s.x2 - s.x1, dy = s.y2 - s.y1;
    const tests = [[-dx, s.x1 - r.x0], [dx, r.x1 - s.x1], [-dy, s.y1 - r.y0], [dy, r.y1 - s.y1]];
    for (const [p, q] of tests) {
      if (p === 0) { if (q < 0) return false; continue; }
      const t = q / p;
      if (p < 0) { if (t > t1) return false; if (t > t0) t0 = t; } else { if (t < t0) return false; if (t < t1) t1 = t; }
    }
    return true;
  }
  // distance from point o to the segment p-q
  const segDist = (p, q, o) => { const dx = q.x - p.x, dy = q.y - p.y, L = dx * dx + dy * dy, t = L ? Math.max(0, Math.min(1, ((o.x - p.x) * dx + (o.y - p.y) * dy) / L)) : 0; return Math.hypot(p.x + t * dx - o.x, p.y + t * dy - o.y); };
  const DIRS = {top: -90, bottom: 90, left: 180, right: 0, tl: -135, tr: -45, bl: 135, br: 45};
  M.labelDirs = DIRS;

  // MWSS.gapDirs(angles, tie): the bisectors of the angular gaps between the directions `angles` (screen radians, y
  // down) of the edges at a vertex, largest gap first; equal gaps are ordered by their distance from `tie` (if given;
  // otherwise by increasing angle). With no edge, [tie] (default -45 degrees, up and right). The first element is the preferred direction of a label of that vertex.
  M.gapDirs = (angles, tie) => {
    const A = angles.slice().sort((x, y) => x - y);
    if (!A.length) return [tie === undefined ? -Math.PI / 4 : tie];
    const dist = d => { let x = Math.abs(d - tie) % (2 * Math.PI); return x > Math.PI ? 2 * Math.PI - x : x; };
    const gaps = A.map((a, i) => { const b = i + 1 < A.length ? A[i + 1] : A[0] + 2 * Math.PI; return {g: b - a, d: Math.atan2(Math.sin(a + (b - a) / 2), Math.cos(a + (b - a) / 2))}; });
    gaps.sort((p, q) => (Math.abs(q.g - p.g) > 1e-9 ? q.g - p.g : (tie === undefined ? 0 : dist(p.d) - dist(q.d))));
    return gaps.map(g => g.d);
  };
  // MWSS.placeLabel(x, y, r0, hw, hh, pref, obstacles, opts): the centre of a label of half-size hw x hh near the
  // point (x, y) (a vertex of radius r0), at the smallest distance that clears the disc, in the direction pref
  // (screen radians) or, if the label there touches an obstacle, in the nearest free direction (49 directions, every
  // 7.5 degrees from pref, then the larger distances opts.extras, then every degree if nothing is free).
  // obstacles = {segs: [{x1, y1, x2, y2}], discs: [{x, y, r}] (a disc centred at (x, y) itself is ignored),
  // rects: [{x0, y0, x1, y1}], bounds: {x0, y0, x1, y1} (optional)}. Returns {x, y, r (the rect), cost};
  // cost < 1000 means that no obstacle is touched. Push r into obstacles.rects before placing the next label.
  M.placeLabel = (x, y, r0, hw, hh, pref, obst = {}, opts = {}) => {
    const gap = opts.gap === undefined ? 3 : opts.gap, clear = opts.clear === undefined ? 4 : opts.clear, B = obst.bounds;
    const segs = obst.segs || [], discs = obst.discs || [], rects = obst.rects || [];
    let best = null;
    const tryAt = (a, extra, first) => {
      const ux = Math.cos(a), uy = Math.sin(a);
      const dmin = r0 + clear + Math.abs(ux) * hw + Math.abs(uy) * hh;
      const d = Math.max(opts.dist && first ? opts.dist : dmin, dmin) + extra;
      const cx = x + ux * d, cy = y + uy * d;
      const r = {x0: cx - hw, y0: cy - hh, x1: cx + hw, y1: cy + hh}, ri = inflate(r, gap);
      let hits = 0;
      if (B && (r.x0 < B.x0 || r.y0 < B.y0 || r.x1 > B.x1 || r.y1 > B.y1)) hits += 3;
      for (const s of segs) if (segHit(ri, s)) hits++;
      for (const c of discs) if (!(Math.abs(c.x - x) < 0.01 && Math.abs(c.y - y) < 0.01) && discHit(ri, c)) hits += 2;   // own disc: cleared by d
      for (const q of rects) if (rectHit(ri, q)) hits += 2;
      let da = Math.abs(a - pref) % (2 * Math.PI); if (da > Math.PI) da = 2 * Math.PI - da;
      const cost = hits * 1000 + da * 10 + extra * 0.6;
      if (!best || cost < best.cost) best = {cost, x: cx, y: cy, cx, cy, r};
    };
    const angles = [pref];
    for (let k = 1; k <= 24; k++) angles.push(pref + k * Math.PI / 24, pref - k * Math.PI / 24);
    for (const extra of opts.extras || [0, 7, 15, 26]) {
      angles.forEach((a, ai) => tryAt(a, extra, ai === 0 && extra === 0));
      if (best && best.cost < 1000) break;
    }
    // nothing free: a fine pass (every degree) close to the vertex, for narrow free windows between edges
    if (best.cost >= 1000) for (const extra of [0, 7]) for (let k = 1; k < 360; k++) tryAt(pref + k * Math.PI / 180, extra, false);
    return best;
  };

  // default names of the vertex classes, for the <title> of the vertices
  const CLASS_TEXT = {s: 'vertex s of the optimal pair', t: 'vertex t of the optimal pair', fs: 'in F_T(s)', ft: 'in F_T(t)',
    w: 'in W_T(s,t)', sf: 'in SF_T', focus: 'highlighted', dark: 'highlighted', fade: ''};

  M.createGraph = function (svg, spec) {
    const unit = spec.unit || 60, pad = spec.pad === undefined ? 46 : spec.pad, R = spec.r || 19, flip = spec.flipY !== false;
    const V = spec.vertices, byId = new Map(V.map(v => [v.id, v]));
    const P = new Map();
    V.forEach(v => P.set(v.id, {x: v.x * unit, y: (flip ? -v.y : v.y) * unit}));
    // direction of the largest angular gap between the edges at each vertex (screen coordinates, radians)
    const inc = new Map(V.map(v => [v.id, []]));
    (spec.edges || []).forEach(([a, b]) => {
      const pa = P.get(a), pb = P.get(b);
      inc.get(a).push(Math.atan2(pb.y - pa.y, pb.x - pa.x)); inc.get(b).push(Math.atan2(pa.y - pb.y, pa.x - pb.x));
    });
    const gapDir = new Map();
    V.forEach(v => gapDir.set(v.id, M.gapDirs(inc.get(v.id))[0]));
    M.gapDirection = id => gapDir.get(id);
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    const grow = (x, y, r) => { x0 = Math.min(x0, x - r); x1 = Math.max(x1, x + r); y0 = Math.min(y0, y - r); y1 = Math.max(y1, y + r); };
    V.forEach(v => {
      const p = P.get(v.id); grow(p.x, p.y, R + 7);
      if (v.w) { const a = gapDir.get(v.id), d = R + 22; grow(p.x + Math.cos(a) * d, p.y + Math.sin(a) * d, 20); }
    });
    (spec.extent || []).forEach(([x, y]) => grow(x * unit, (flip ? -y : y) * unit, 0));
    const W = x1 - x0 + 2 * pad, H = y1 - y0 + 2 * pad, ox = pad - x0, oy = pad - y0;
    P.forEach(p => { p.x += ox; p.y += oy; });
    svg.setAttribute('viewBox', `0 0 ${W.toFixed(1)} ${H.toFixed(1)}`);
    svg.classList.add('gv');
    if (!svg.getAttribute('role')) svg.setAttribute('role', 'group');
    if (spec.title) svg.setAttribute('aria-label', spec.title);
    svg.textContent = '';

    const gBoxes = el('g', {class: 'g-boxes'}, svg);
    const gEdges = el('g', {class: 'g-edges'}, svg);
    const gLines = el('g', {class: 'g-lines'}, svg);
    const gVerts = el('g', {class: 'g-vertices'}, svg);
    const gWeights = el('g', {class: 'g-weights'}, svg);
    const gTags = el('g', {class: 'g-tags'}, svg);

    const E = new Map(), edgeSegs = [];
    (spec.edges || []).forEach(([a, b]) => {
      const pa = P.get(a), pb = P.get(b);
      E.set(key(a, b), el('line', {class: 'g-edge', x1: pa.x.toFixed(1), y1: pa.y.toFixed(1), x2: pb.x.toFixed(1), y2: pb.y.toFixed(1)}, gEdges));
      edgeSegs.push({x1: pa.x, y1: pa.y, x2: pb.x, y2: pb.y});
    });
    const adj = new Set(E.keys());
    const discs = V.map(v => ({x: P.get(v.id).x, y: P.get(v.id).y, r: R + 7}));

    const labels = new Map(V.map(v => [v.id, v.label === undefined ? v.id : v.label]));
    const VE = new Map(), WE = new Map();
    V.forEach(v => {
      const p = P.get(v.id);
      const g = el('g', {class: 'g-vertex', 'data-id': v.id}, gVerts);
      const title = el('title', {}, g);
      el('circle', {class: 'ring', cx: p.x, cy: p.y, r: R + 6}, g);
      el('circle', {class: 'under', cx: p.x, cy: p.y, r: R + 1.5}, g);   // opaque underlay: faded vertices hide the edges
      el('circle', {class: 'body', cx: p.x, cy: p.y, r: R}, g);
      const t = el('text', {class: 'lab', x: p.x, y: p.y}, g);
      writeLabel(t, labels.get(v.id));
      if (spec.onVertexClick) {
        g.classList.add('clickable'); g.setAttribute('tabindex', '0'); g.setAttribute('role', 'button');
        g.addEventListener('click', () => spec.onVertexClick(v.id));
        g.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); spec.onVertexClick(v.id); } });
      }
      VE.set(v.id, {g, title});
      if (v.w) {
        const wg = el('g', {class: 'g-weight'}, gWeights);
        const rect = el('rect', {x: -14, y: -12, width: 28, height: 24, rx: 3}, wg);
        const wt = el('text', {x: 0, y: 0}, wg);
        const data = spec.labelAnchors === 'data' && Array.isArray(v.w);
        const pref = data ? Math.atan2(flip ? -v.w[1] : v.w[1], v.w[0]) : gapDir.get(v.id);
        const dist = data ? Math.hypot(v.w[0], v.w[1]) * unit : 0;
        WE.set(v.id, {wg, rect, wt, hw: 14, hh: 12, pref, dist, x: null, y: null});
      }
    });

    // ---- placement: returns the centre of a hw x hh half-size label near vertex id
    function place(id, hw, hh, pref, dist0, obstacles) {
      const p = P.get(id);
      // a ringed vertex keeps its labels outside the ring (radius R + 6, stroke 2.4)
      const rg = state.rings && (Array.isArray(state.rings) ? state.rings.includes(id) : state.rings[id]);
      return M.placeLabel(p.x, p.y, R, hw, hh, pref, {segs: obstacles.segs, discs, rects: obstacles.rects, bounds: {x0: 1, y0: 1, x1: W - 1, y1: H - 1}}, {dist: dist0, clear: rg ? 8.5 : 4});
    }
    let curLines = [], boxRects = [], boxSegs = [];
    function layoutWeights() {
      const segs = edgeSegs.concat(curLines, boxSegs), rects = boxRects.slice();
      WE.forEach((w, id) => {
        const b = place(id, w.hw, w.hh, w.pref, w.dist, {segs, rects});
        w.x = b.cx; w.y = b.cy; w.box = b.r; rects.push(b.r);
        w.wg.setAttribute('transform', `translate(${b.cx.toFixed(1)} ${b.cy.toFixed(1)})`);
      });
      return {segs, rects};
    }

    let weights = {}, lastExtra = '', lastRings = '', state = {};
    const api = {svg, pos: id => ({...P.get(id)}), width: W, height: H, adjacent: (a, b) => adj.has(key(a, b)), gapDirection: id => gapDir.get(id)};
    api.setLabels = map => {
      V.forEach(v => {
        const l = map && map[v.id] !== undefined ? map[v.id] : (v.label === undefined ? v.id : v.label);
        if (labels.get(v.id) === l) return;
        labels.set(v.id, l); writeLabel(VE.get(v.id).g.querySelector('text.lab'), l);
      });
      api._titles();
    };
    // weights: {id: number}; opts.changed: Set of ids drawn as edited; opts.fmt: formatter
    api.setWeights = (map, opts = {}) => {
      weights = {...map};
      const fmt = opts.fmt || M.fmt || String;
      WE.forEach((w, id) => {
        const txt = fmt(map[id]);
        w.wt.textContent = txt;
        const width = Math.max(24, 11 + 8.6 * txt.length);
        w.hw = width / 2;
        w.rect.setAttribute('x', (-w.hw).toFixed(1)); w.rect.setAttribute('width', width.toFixed(1));
        w.wg.classList.toggle('w-changed', !!(opts.changed && opts.changed.has(id)));
      });
      redrawExtra(true);
      api._titles();
    };
    api._titles = () => {
      VE.forEach((v, id) => {
        const cls = (state.classes || {})[id] || '';
        const parts = [M.plainLabel(labels.get(id))];
        if (weights[id] !== undefined) parts.push('weight ' + (M.fmt ? M.fmt(weights[id]) : weights[id]));
        cls.split(/\s+/).forEach(c => { const d = (spec.classText || CLASS_TEXT)[c]; if (d) parts.push(d); });
        const ring = state.rings && (Array.isArray(state.rings) ? state.rings.includes(id) : state.rings[id]);
        if (ring) parts.push('selected');
        v.title.textContent = parts.join(', ');
      });
    };

    // the extra layer: dashed segments, boxes, tags; then the placement of weights and tags
    function redrawExtra(force) {
      const s = state;
      const extra = JSON.stringify([s.lines || [], s.boxes || [], s.tags || {}]), rk = JSON.stringify(s.rings || null);
      if (!force && extra === lastExtra && rk === lastRings) return;   // rings change the clearance of the labels
      const changed = extra !== lastExtra;
      lastExtra = extra; lastRings = rk;
      if (changed) [gLines, gBoxes].forEach(g => { g.textContent = ''; });
      // a dashed segment that would cross another vertex is drawn as a slight curve around it
      const lineObst = [];
      const shapes = (s.lines || []).map(l => {
        const pa = P.get(l.a), pb = P.get(l.b), dx = pb.x - pa.x, dy = pb.y - pa.y, len = Math.hypot(dx, dy) || 1;
        const others = V.filter(v => v.id !== l.a && v.id !== l.b).map(v => P.get(v.id));
        const poly = bend => { const cx = (pa.x + pb.x) / 2 - dy / len * bend * len, cy = (pa.y + pb.y) / 2 + dx / len * bend * len, pts = [];
          for (let k = 0; k <= 12; k++) { const t = k / 12, u = 1 - t; pts.push({x: u * u * pa.x + 2 * u * t * cx + t * t * pb.x, y: u * u * pa.y + 2 * u * t * cy + t * t * pb.y}); }
          return {cx, cy, pts}; };
        const clear = pts => others.every(o => pts.every((p, k) => k === 0 || segDist(pts[k - 1], p, o) > R + 4));
        let best = {bend: 0, ...poly(0)};
        if (!clear([{x: pa.x, y: pa.y}, {x: pb.x, y: pb.y}])) for (const bend of [0.08, -0.08, 0.14, -0.14, 0.2, -0.2, 0.28, -0.28]) { const c = poly(bend); if (clear(c.pts)) { best = {bend, ...c}; break; } }
        if (best.bend) best.pts.forEach((p, k) => { if (k) lineObst.push({x1: best.pts[k - 1].x, y1: best.pts[k - 1].y, x2: p.x, y2: p.y}); });
        else lineObst.push({x1: pa.x, y1: pa.y, x2: pb.x, y2: pb.y});
        return {pa, pb, kind: l.kind, bend: best.bend, cx: best.cx, cy: best.cy};
      });
      curLines = lineObst;
      boxRects = []; boxSegs = [];
      if (changed) shapes.forEach(l => {
        const cls = 'g-extra g-anim x-' + (l.kind || 'nonedge');
        if (!l.bend) el('line', {class: cls, x1: l.pa.x, y1: l.pa.y, x2: l.pb.x, y2: l.pb.y}, gLines);
        else el('path', {class: cls, d: `M${l.pa.x.toFixed(1)} ${l.pa.y.toFixed(1)} Q${l.cx.toFixed(1)} ${l.cy.toFixed(1)} ${l.pb.x.toFixed(1)} ${l.pb.y.toFixed(1)}`}, gLines);
      });
      (s.boxes || []).forEach(b => {
        const pts = b.ids.map(id => P.get(id)), m = (b.margin || 12) + R;
        const bx0 = Math.min(...pts.map(p => p.x)) - m, bx1 = Math.max(...pts.map(p => p.x)) + m;
        const by0 = Math.min(...pts.map(p => p.y)) - m, by1 = Math.max(...pts.map(p => p.y)) + m;
        boxSegs.push({x1: bx0, y1: by0, x2: bx1, y2: by0}, {x1: bx1, y1: by0, x2: bx1, y2: by1}, {x1: bx1, y1: by1, x2: bx0, y2: by1}, {x1: bx0, y1: by1, x2: bx0, y2: by0});
        const below = b.labelPos === 'bottom', ly = below ? by1 + 15 : by0 - 13;
        if (b.label) boxRects.push({x0: (bx0 + bx1) / 2 - 16, y0: ly - 11, x1: (bx0 + bx1) / 2 + 16, y1: ly + 11});
        if (!changed) return;
        const g = el('g', {class: 'g-anim'}, gBoxes);
        el('rect', {class: 'g-box' + (b.kind ? ' b-' + b.kind : ''), x: bx0, y: by0, width: bx1 - bx0, height: by1 - by0, rx: 8}, g);
        if (b.label) { const t = el('text', {class: 'g-boxlabel', x: (bx0 + bx1) / 2, y: ly, 'text-anchor': 'middle', 'dominant-baseline': 'central'}, g); writeLabel(t, b.label, '13'); }
      });
      const obst = layoutWeights();
      // tags, placed after the weights and avoiding them
      gTags.textContent = '';
      Object.entries(s.tags || {}).forEach(([id, t0]) => {
        const t = typeof t0 === 'string' ? {text: t0} : t0;
        const width = Math.max(22, 12 + 7.4 * M.plainLabel(t.text).length), hw = width / 2, hh = 10.5;
        const pref = t.pos && DIRS[t.pos] !== undefined ? DIRS[t.pos] * Math.PI / 180 : gapDir.get(id);
        const b = place(id, hw, hh, pref, 0, obst);
        obst.rects.push(b.r);
        const g = el('g', {class: 'g-tag' + (t.kind ? ' t-' + t.kind : '') + (changed ? ' g-anim' : '')}, gTags);
        el('rect', {x: b.cx - hw, y: b.cy - hh, width, height: 2 * hh, rx: 3}, g);
        const tx = el('text', {x: b.cx, y: b.cy}, g); writeLabel(tx, t.text, '10');
      });
    }

    // state: see docs/README.md
    api.setState = (s = {}) => {
      state = s;
      const cls = s.classes || {}, fade = !!s.fadeOthers;
      const rings = Array.isArray(s.rings) ? Object.fromEntries(s.rings.map(id => [id, 'sel'])) : (s.rings || {});
      VE.forEach((v, id) => {
        const c = (cls[id] || '').split(/\s+/).filter(Boolean);
        v.g.setAttribute('class', 'g-vertex' + (spec.onVertexClick ? ' clickable' : '') + c.map(x => ' v-' + x).join('') +
          (fade && !c.length ? ' v-fade' : '') + (rings[id] ? ' ringed' + (rings[id] === 'pair' ? ' ring-pair' : '') : ''));
        const w = WE.get(id); if (w) w.wg.classList.toggle('w-fade', (fade && !c.length) || c.includes('fade'));
      });
      const ek = {};
      Object.entries(s.edges || {}).forEach(([k, v]) => { const [a, b] = k.split('|'); ek[key(a, b)] = v; });
      E.forEach((line, k) => {
        let c = ek[k];
        if (!c && fade) { const [a, b] = k.split('|'); if (!cls[a] || !cls[b] || /fade/.test(cls[a] + cls[b])) c = 'fade'; }
        if (!c && s.fadeEdges) c = 'fade';
        line.setAttribute('class', 'g-edge' + (c ? ' e-' + c : ''));
      });
      redrawExtra(false);
      api._titles();
    };
    redrawExtra(true);
    return api;
  };

  // MWSS.legend(el, items): items are keys or {key, text}. Keys: s, t, fs, ft, w, sf, focus, ring, conflict, sel, edge.
  const LEGEND = {
    s: ['sw v-s', '\\(s\\)'], t: ['sw v-t', '\\(t\\)'], fs: ['sw v-fs', '\\(\\Fs\\)'], ft: ['sw v-ft', '\\(\\Ft\\)'],
    w: ['sw v-w', '\\(\\Wst\\)'], sf: ['sw v-sf', '\\(\\SF\\)'], focus: ['sw v-focus', 'highlighted'],
    ring: ['sw ring', 'selected'], conflict: ['ln', 'edge that blocks'], sel: ['ln dash', 'non-edge of a candidate'], edge: ['ln grey', 'edge']
  };
  M.legend = (container, items) => {
    container.classList.add('legend'); container.textContent = '';
    items.forEach(it => {
      const k = typeof it === 'string' ? it : it.key, d = LEGEND[k] || ['sw', k];
      const text = (typeof it === 'object' && it.text) || d[1];
      const span = document.createElement('span'); span.className = 'lg';
      span.innerHTML = `<i class="${d[0]}" aria-hidden="true"></i><span>${text.replace(/\\\((.*?)\\\)/g, (_, t) => M.tex ? M.tex(t) : t)}</span>`;
      container.appendChild(span);
    });
  };
})();
