// Page script of trie.html (Example 2): the procedure ComplementaryTrie (Algorithm 1 of the paper) on the instance of
// Section S1.3 of the Supplementary Information, and the two calls that compute the candidate C_4 of the running
// example (Section S1.4). All the computation is done by TrieEngine (assets/trie-engine.js, no DOM); this file only
// draws: the graph (MWSS.createGraph), the trie (its own SVG), the strings, the pseudocode, the tables, and the step
// players (MWSS.createPlayer). Every step is recomputed from the current weights.
(() => {
  'use strict';
  const M = window.MWSS, E = window.TrieEngine, NS = 'http://www.w3.org/2000/svg';
  const f = x => M.fmt(x);
  const el = (tag, attrs = {}, parent) => {
    const e = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) if (v !== undefined && v !== null) e.setAttribute(k, v);
    if (parent) parent.appendChild(e);
    return e;
  };
  const $ = id => document.getElementById(id);
  const tx = s => M.tex(s);                                   // TeX -> HTML
  const tn = id => E.texName(id);                             // 'x1' -> 'x_{1}'
  const gl = id => String(id).replace(/^([A-Za-z]+)(\d+)/, '$1_$2');   // label for MWSS.createGraph
  const setTex = L => '\\{' + L.map(tn).join(',') + '\\}';
  const listTex = L => '(' + L.map(tn).join(',') + ')';
  const bitsTex = s => `\\mathtt{${s}}`;
  const sameJSON = (a, b) => JSON.stringify(a) === JSON.stringify(b);

  // ------------------------------------------------------------------ SVG text with subscripts: parts = strings or {id, cls}
  function vparts(id) { const m = String(id).match(/^([A-Za-z]+)(\d*)('*)$/); return m ? {b: m[1] + m[3].replace(/'/g, '′'), s: m[2]} : {b: String(id), s: ''}; }
  function writeRich(text, parts) {
    let down = false;
    const back = () => (down ? (down = false, {dy: '-4'}) : {});
    parts.forEach(p => {
      if (typeof p === 'string') { const t = el('tspan', back(), text); t.textContent = p; return; }
      const v = vparts(p.id), o = el('tspan', {class: p.cls || null, ...back()}, text);
      const b = el('tspan', {}, o); b.textContent = v.b;
      if (v.s) { const s = el('tspan', {class: 'sub', dy: '4'}, o); s.textContent = v.s; down = true; }
    });
    if (down) { const t = el('tspan', {dy: '-4'}, text); t.textContent = '\u200b'; }
  }
  // re-place the weight labels and the tags of a MWSS.createGraph view with the rule of graph.js (close to the vertex,
  // in the largest angular gap, never on an edge, a vertex or another label), but with obstacles known only here
  // (routed edges, the lines of a later step): segs in viewBox units, gapOf(id) and tagPref(id, text) screen radians
  // ringIds: vertices that are ringed in some step (their labels stay outside the ring, radius 19 + 6)
  function placeGraphLabels(v, ids, segs, gapOf, tagPref, ringIds = []) {
    const svg = v.svg, obst = {segs, discs: ids.map(id => { const p = v.pos(id); return {x: p.x, y: p.y, r: 19 + 4}; }), rects: []};
    const wl = [...svg.querySelectorAll('.g-weights .g-weight')];
    ids.forEach((id, k) => {
      const g = wl[k], r = g && g.querySelector('rect'); if (!r) return;
      const hw = +r.getAttribute('width') / 2, hh = +r.getAttribute('height') / 2, p = v.pos(id);
      const b = placeLabel(p.x, p.y, ringIds.includes(id) ? 25 : 19, hw, hh, gapOf(id), obst, {extras: [0, 6, 13, 22, 32]});
      g.setAttribute('transform', `translate(${b.x.toFixed(1)} ${b.y.toFixed(1)})`); obst.rects.push(b.r);
    });
    svg.querySelectorAll('.g-tags .g-tag').forEach(tg => {
      const r = tg.querySelector('rect'), t = tg.querySelector('text'); if (!r) return;
      const x0 = +r.getAttribute('x'), y0 = +r.getAttribute('y'), w2 = +r.getAttribute('width'), h2 = +r.getAttribute('height');
      const cx = x0 + w2 / 2, cy = y0 + h2 / 2;
      let near = null, dmin = Infinity;
      ids.forEach(id => { const p = v.pos(id), d = Math.hypot(p.x - cx, p.y - cy); if (d < dmin) { dmin = d; near = id; } });
      const p = v.pos(near), b = placeLabel(p.x, p.y, ringIds.includes(near) ? 25 : 19, w2 / 2, h2 / 2, tagPref(near, t.textContent), obst, {extras: [0, 6, 13, 22, 32, 44]});
      r.setAttribute('x', (b.x - w2 / 2).toFixed(1)); r.setAttribute('y', (b.y - h2 / 2).toFixed(1));
      t.setAttribute('x', b.x.toFixed(1)); t.setAttribute('y', b.y.toFixed(1)); obst.rects.push(b.r);
    });
  }
  // keep a formula and the punctuation after it on the same line (a comma alone at the start of a line otherwise)
  function glue(root) {
    if (!root) return;
    root.querySelectorAll('.katex').forEach(k => {
      let node = k;
      while (node.parentNode && node.parentNode !== root && node.parentNode.childNodes.length === 1 && node.parentNode.tagName === 'SPAN' && !node.parentNode.classList.contains('tr-nw')) node = node.parentNode;
      if (node.parentNode && node.parentNode.classList && node.parentNode.classList.contains('tr-nw')) return;
      const t = node.nextSibling;
      if (!t || t.nodeType !== 3) return;
      const m = t.nodeValue.match(/^[,.;:)\u2019]+/);
      if (!m) return;
      const span = document.createElement('span'); span.className = 'tr-nw';
      node.parentNode.insertBefore(span, node); span.appendChild(node);
      span.appendChild(document.createTextNode(m[0])); t.nodeValue = t.nodeValue.slice(m[0].length);
    });
  }
  // dashed boxes around groups of vertices of a MWSS.createGraph view, fitted to the vertices, their weight labels and
  // their tags (each tag belongs to its nearest vertex); drawn after the placement of the labels, so no label crosses
  // a box. groups: [{ids, label (writeRich parts), kind, above}]
  function fitBoxes(view, allIds, groups, pad = 7) {
    const svg = view.svg, wl = [...svg.querySelectorAll('.g-weights .g-weight')];
    let gb = svg.querySelector('.tr-boxes');
    if (!gb) { gb = el('g', {class: 'tr-boxes'}); svg.insertBefore(gb, svg.firstChild); }
    gb.textContent = '';
    const tagOwner = [...svg.querySelectorAll('.g-tags .g-tag')].map(tg => {
      const b = tg.getBBox(); if (!b.width) return null;
      const cx = b.x + b.width / 2, cy = b.y + b.height / 2;
      let near = null, dmin = Infinity;
      allIds.forEach(v2 => { const p = view.pos(v2), d = Math.hypot(p.x - cx, p.y - cy); if (d < dmin) { dmin = d; near = v2; } });
      return {b, near};
    }).filter(Boolean);
    groups.forEach(({ids, label, kind, above}) => {
      let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
      const grow = (a, b, c, d) => { x0 = Math.min(x0, a); y0 = Math.min(y0, b); x1 = Math.max(x1, c); y1 = Math.max(y1, d); };
      ids.forEach(id => {
        const p = view.pos(id); grow(p.x - 19, p.y - 19, p.x + 19, p.y + 19);
        const g = wl[allIds.indexOf(id)];
        if (g) { const b = g.getBBox(), m = (g.getAttribute('transform') || '').match(/translate\(([-\d.]+)[ ,]([-\d.]+)\)/); if (m && b.width) grow(+m[1] + b.x, +m[2] + b.y, +m[1] + b.x + b.width, +m[2] + b.y + b.height); }
      });
      tagOwner.forEach(({b, near}) => { if (ids.includes(near)) grow(b.x, b.y, b.x + b.width, b.y + b.height); });
      el('rect', {class: 'g-box b-' + kind, x: x0 - pad, y: y0 - pad, width: x1 - x0 + 2 * pad, height: y1 - y0 + 2 * pad, rx: 8}, gb);
      const t = el('text', {class: 'g-boxlabel', x: (x0 + x1) / 2, y: above ? y0 - pad - 9 : y1 + pad + 17, 'text-anchor': 'middle'}, gb);
      writeRich(t, label);
    });
  }
  const listParts = (L, cls, nm) => ['('].concat(...L.map((y, k) => (k ? [',', {id: nm(y), cls: cls(y)}] : [{id: nm(y), cls: cls(y)}]))).concat([')']);

  // ------------------------------------------------------------------ trie layout
  // The figures of the SI give the coordinates of the two tries of the paper's weights; any other trie is laid out
  // automatically (leaves in lexicographic order, every internal node centred above its children).
  const SI13_LAYOUT = {pos: E.SI_TRIE.trie, levelX: 5.9,
    side: {'': 'above', 0: 'nw', '00': 'left', '000': 'left', '0000': 'left', '01': 'right', '010': 'right', '0100': 'right', 1: 'right', 11: 'right', 111: 'right', 1111: 'right'},
    ghost: {'011': [3.85, -3], 10: [3.95, -2], 110: [3.95, -3]}};
  const SI14_LAYOUT = {pos: E.SI_G.trie1, levelX: 4.0, side: {'': 'above', 0: 'left', 1: 'right'}, ghost: {11: [3.0, -2]}};
  function layoutTrie(order, si) {
    const set = new Set(order);
    if (si && order.length === Object.keys(si.pos).length && order.every(s => si.pos[s])) return {...si, fromSI: true};
    const kids = s => ['0', '1'].map(b => s + b).filter(c => set.has(c));
    const pos = {}, side = {'': 'above'}; let k = 0;
    (function rec(s) {
      const c = kids(s);
      if (!c.length) { pos[s] = [k * 1.35, -s.length]; k++; return; }
      c.forEach(rec);
      pos[s] = [(pos[c[0]][0] + pos[c[c.length - 1]][0]) / 2, -s.length];
    })('');
    order.forEach(s => {
      if (s === '') return;
      const p = s.slice(0, -1), dx = pos[s][0] - pos[p][0];
      side[s] = dx < -1e-9 ? (p === '' ? 'nw' : 'left') : dx > 1e-9 ? 'right' : (p === '' ? 'right' : side[p]);
    });
    const maxX = Math.max(...order.map(s => pos[s][0]));
    return {pos, side, ghost: {}, levelX: maxX + 1.3, fromSI: false};
  }

  // ---- label placement in the trie: close to the object, in the largest angular gap of its edges, never on an edge,
  // a node, a leaf, a box or another label (the same rule as graph.js; 24 directions, 4 distances)
  const inflate = (r, p) => ({x0: r.x0 - p, y0: r.y0 - p, x1: r.x1 + p, y1: r.y1 + p});
  const rectHit = (a, b) => a.x0 < b.x1 && b.x0 < a.x1 && a.y0 < b.y1 && b.y0 < a.y1;
  const discHit = (r, c) => { const dx = Math.max(r.x0 - c.x, 0, c.x - r.x1), dy = Math.max(r.y0 - c.y, 0, c.y - r.y1); return dx * dx + dy * dy < c.r * c.r; };
  function segHit(r, s) {
    let t0 = 0, t1 = 1; const dx = s.x2 - s.x1, dy = s.y2 - s.y1;
    for (const [p, q] of [[-dx, s.x1 - r.x0], [dx, r.x1 - s.x1], [-dy, s.y1 - r.y0], [dy, r.y1 - s.y1]]) {
      if (p === 0) { if (q < 0) return false; continue; }
      const t = q / p;
      if (p < 0) { if (t > t1) return false; if (t > t0) t0 = t; } else { if (t < t0) return false; if (t < t1) t1 = t; }
    }
    return true;
  }
  function gapDirs(angles, tie) {   // bisectors of the angular gaps, largest first (screen radians)
    const A = angles.slice().sort((x, y) => x - y);
    if (!A.length) return [tie];
    const gaps = A.map((a, i) => { const b = i + 1 < A.length ? A[i + 1] : A[0] + 2 * Math.PI; return {g: b - a, d: a + (b - a) / 2}; });
    const dist = d => { let x = Math.abs(d - tie) % (2 * Math.PI); return x > Math.PI ? 2 * Math.PI - x : x; };
    gaps.sort((p, q) => (Math.abs(q.g - p.g) > 1e-6 ? q.g - p.g : dist(p.d) - dist(q.d)));
    return gaps.map(g => g.d);
  }
  function placeLabel(cx, cy, r0, hw, hh, pref, obst, opts = {}) {
    let best = null; const angles = [pref];
    for (let k = 1; k <= 12; k++) angles.push(pref + k * Math.PI / 12, pref - k * Math.PI / 12);
    for (const extra of opts.extras || [0, 6, 13, 22]) {
      angles.forEach(a => {
        const ux = Math.cos(a), uy = Math.sin(a), d = r0 + 3 + Math.abs(ux) * hw + Math.abs(uy) * hh + extra;
        const x = cx + ux * d, y = cy + uy * d, r = {x0: x - hw, y0: y - hh, x1: x + hw, y1: y + hh}, ri = inflate(r, 2.5);
        let hits = 0;
        for (const s of obst.segs) if (segHit(ri, s)) hits++;
        for (const c of obst.discs) if (!(Math.abs(c.x - cx) < 0.01 && Math.abs(c.y - cy) < 0.01) && discHit(ri, c)) hits += 2;   // own disc: cleared by d
        for (const q of obst.rects) if (rectHit(ri, q)) hits += 2;
        let da = Math.abs(a - pref) % (2 * Math.PI); if (da > Math.PI) da = 2 * Math.PI - da;
        const cost = hits * 1000 + da * 10 + extra * 0.7;
        if (!best || cost < best.cost) best = {cost, x, y, r};
      });
      if (best && best.cost < 1000) break;
    }
    return best;
  }
  function measure(t, fallbackChars) {
    let b = null; try { b = t.getBBox(); } catch (e) { b = null; }
    if (!b || !b.width) return {hw: 4.2 * fallbackChars, hh: 9, ox: 0, oy: 0};
    const x0 = +t.getAttribute('x') || 0, y0 = +t.getAttribute('y') || 0;
    return {hw: b.width / 2, hh: b.height / 2, ox: b.x + b.width / 2 - x0, oy: b.y + b.height / 2 - y0};
  }
  // put the centre of the bounding box of t at (x, y)
  const putAt = (t, m, x, y) => { t.setAttribute('x', (x - m.ox).toFixed(1)); t.setAttribute('y', (y - m.oy).toFixed(1)); };

  // ------------------------------------------------------------------ trie view (Figures S7, S8, S9)
  const U = 60;
  function drawTrie(svg, c, st) {
    const {run, inst, layout} = c, ell = run.ell, nm = v => inst.ids[v];
    const visible = st.trie ? st.trie.nodes : run.order;
    const lists = st.trie ? st.trie.lists : Object.fromEntries(run.order.map(s => [s, run.nodes.get(s).list]));
    function ghostPos(g) { if (layout.ghost[g]) return layout.ghost[g]; const p = layout.pos[g.slice(0, -1)]; return [p[0] + (g.endsWith('0') ? -0.7 : 0.7), -g.length]; }
    const P = s => { const p = layout.pos[s] || ghostPos(s); return [p[0] * U, -p[1] * U]; };
    const R = 0.18 * U, isLeaf = s => s.length === ell && s.length > 0;
    const leafW = s => Math.max(0.68, 0.22 + 0.36 * (lists[s] || []).length) * U, leafH = 0.5 * U;
    svg.textContent = '';
    const g = el('g', {}, svg);
    const gB = el('g', {}, g), gE = el('g', {}, g), gN = el('g', {}, g), gT = el('g', {}, g);
    const walk = st.phase === 'walk', cur = st.cur || {};
    const obst = {segs: [], discs: [], rects: []};
    const seg = (x1, y1, x2, y2) => obst.segs.push({x1, y1, x2, y2});
    const inc = {};                                   // incident edge directions per node (screen radians)
    const addInc = (s, a) => { (inc[s] = inc[s] || []).push(a); };
    // levels: position i, its vertex and its weight, in a column on the right
    const xL = layout.levelX * U;
    for (let i = 1; i <= ell; i++) {
      const y = (i - 0.5) * U, on = walk && cur.i === i;
      const t = el('text', {class: 't-level' + (on ? ' on' : ''), x: xL, y}, gT);
      const z = run.Zs[i - 1];
      writeRich(t, [`i=${i}: `, {id: nm(z)}, `, w=${f(inst.w[z])}`]);
      const m = measure(t, 14); obst.rects.push({x0: xL + m.ox - m.hw - 2, y0: y + m.oy - m.hh, x1: xL + m.ox + m.hw + 2, y1: y + m.oy + m.hh});
    }
    // edges
    const pathSet = new Set(st.path || []), edges = [];
    visible.forEach(s => {
      if (s === '') return;
      const p = s.slice(0, -1), [x1, y1] = P(p), [x2, y2] = P(s);
      let cls = 't-edge';
      if (st.phase === 'trie' && pathSet.has(s)) cls += ' ins';
      if (walk && pathSet.has(s)) cls += ' walk';
      el('line', {class: cls, x1, y1, x2, y2}, gE);
      seg(x1, y1, x2, y2); edges.push({s, x1, y1, x2, y2});
      addInc(p, Math.atan2(y2 - y1, x2 - x1)); addInc(s, Math.atan2(y1 - y2, x1 - x2));
    });
    // walk overlays: queried subtrees, absent children, stop
    // half width of the string written under a leaf (its font size depends on the screen width)
    const strHW = str => { const t = el('text', {class: 't-str', x: 0, y: 0}, gT); t.textContent = str; let w = 0; try { w = t.getBBox().width; } catch (e) { w = 0; } t.remove(); return (w || 8.4 * str.length) / 2; };
    const recLeaf = {}, skipLeaf = {}, pending = [];
    if (walk) {
      (st.queries || []).forEach(q => {
        const sub = visible.filter(s => s.startsWith(q.node));
        let bx0 = Infinity, bx1 = -Infinity, by0 = Infinity, by1 = -Infinity;
        sub.forEach(s => {
          const [x, y] = P(s), hw = isLeaf(s) ? Math.max(leafW(s) / 2, strHW(s)) : R;
          bx0 = Math.min(bx0, x - hw); bx1 = Math.max(bx1, x + hw); by0 = Math.min(by0, y - (isLeaf(s) ? leafH / 2 : R)); by1 = Math.max(by1, y + (isLeaf(s) ? leafH / 2 + 20 : R));
        });
        const pad = 9, now = cur.kind === 'query' && cur.i === q.i;
        const r = {x0: bx0 - pad, y0: by0 - pad, x1: bx1 + pad, y1: by1 + pad};
        el('rect', {class: 't-qbox' + (now ? ' now' : ''), x: r.x0, y: r.y0, width: r.x1 - r.x0, height: r.y1 - r.y0, rx: 8}, gB);
        seg(r.x0, r.y0, r.x1, r.y0); seg(r.x1, r.y0, r.x1, r.y1); seg(r.x1, r.y1, r.x0, r.y1); seg(r.x0, r.y1, r.x0, r.y0);
        pending.push({kind: 'box', text: `i=${q.i}`, cls: 't-qlab', cx: (r.x0 + r.x1) / 2, cy: r.y1, r0: 0, pref: Math.PI / 2});
        q.skipped.forEach(y => { skipLeaf[run.chi.get(y)] = true; });
        if (q.rec !== null) recLeaf[run.chi.get(q.rec)] = true;
      });
      const ghost = (gs, label, cls) => {
        const p = gs.slice(0, -1), [px, py] = P(p), [x, y] = P(gs);
        el('line', {class: 't-ghostedge', x1: px, y1: py, x2: x, y2: y}, gE);
        el('circle', {class: 't-ghost', cx: x, cy: y, r: R}, gN);
        seg(px, py, x, y); obst.discs.push({x, y, r: R + 3});
        addInc(p, Math.atan2(y - py, x - px));
        pending.push({kind: 'ghost', text: label, cls, cx: x, cy: y, r0: R, pref: gapDirs([Math.atan2(py - y, px - x)], Math.PI / 2)[0]});
      };
      (st.absent || []).forEach(a => ghost(a.node, `i=${a.i}`, 't-qlab'));
      if (st.stop) ghost(st.stop.ghost, 'stop', 't-stop');
    }
    if (st.phase === 'end' && st.best) recLeaf[run.chi.get(st.best.y)] = true;
    // nodes and leaves (with their strings below)
    visible.forEach(s => {
      const [x, y] = P(s), L = lists[s] || [], fresh = (st.fresh || []).includes(s);
      if (isLeaf(s)) {
        let cls = 't-leaf' + (fresh ? ' fresh' : '');
        if (recLeaf[s]) cls += ' rec'; else if (skipLeaf[s]) cls += ' skip';
        if (walk && st.end === s) cls += ' end';
        const w = leafW(s);
        el('rect', {class: cls, x: x - w / 2, y: y - leafH / 2, width: w, height: leafH, rx: 4}, gN);
        obst.rects.push({x0: x - w / 2, y0: y - leafH / 2, x1: x + w / 2, y1: y + leafH / 2});
        const t = el('text', {class: 't-leaflab', x, y}, gN);
        writeRich(t, [].concat(...L.map((v, k) => (k ? [', ', {id: nm(v)}] : [{id: nm(v)}]))));
        const ts = el('text', {class: 't-str', x, y: y + leafH / 2 + 15}, gT); ts.textContent = s;
        const m = measure(ts, s.length), sy = y + leafH / 2 + 15; obst.rects.push({x0: x + m.ox - m.hw, y0: sy + m.oy - m.hh, x1: x + m.ox + m.hw, y1: sy + m.oy + m.hh});
        el('title', {}, gN).textContent = `leaf ${s}: ${L.map(v => vparts(nm(v)).b + vparts(nm(v)).s).join(', ')}`;
        return;
      }
      let cls = 't-node' + (fresh ? ' fresh' : '');
      if (walk && st.beta === s) cls += ' cur';
      if (walk && cur.kind === 'query' && cur.node === s) cls = 't-node nu';
      el('circle', {class: cls, cx: x, cy: y, r: R}, gN);
      obst.discs.push({x, y, r: R + 2});
    });
    // lists of the internal nodes: the walks show only the list of the queried node (Figure S8 omits the lists)
    visible.forEach(s => {
      const L = lists[s] || [];
      if (isLeaf(s) || !L.length) return;
      const isNu = walk && cur.kind === 'query' && cur.node === s;
      if (walk && !isNu) return;
      if (st.phase === 'walkstart' || st.phase === 'end') { /* the full trie: all the lists */ }
      const [x, y] = P(s), side = layout.side[s] || 'right';
      const tie = {above: -Math.PI / 2, left: Math.PI, right: 0, nw: -3 * Math.PI / 4}[side];
      const t = el('text', {class: 't-list' + (isNu ? ' on' : ''), x: 0, y: 0, 'text-anchor': 'middle'}, gT);
      const clsOf = v => {
        if (st.phase === 'trie' && v === st.cur) return 'hl';
        if (isNu) { if (cur.skipped.includes(v)) return 'skip'; if (cur.rec === v) return 'rec'; }
        return null;
      };
      writeRich(t, listParts(L, clsOf, nm));
      const m = measure(t, 3 * L.length + 2), b = placeLabel(x, y, R, m.hw, m.hh, gapDirs(inc[s] || [], tie)[0], obst);
      putAt(t, m, b.x, b.y);
      obst.rects.push(b.r);
    });
    // bit labels of the edges: beside the middle of the edge, on the outer side (0 left, 1 right)
    edges.forEach(e => {
      const b = e.s.slice(-1), t = el('text', {class: 't-bit', x: 0, y: 0}, gT); t.textContent = b;
      const m = measure(t, 1), len = Math.hypot(e.x2 - e.x1, e.y2 - e.y1), nx = -(e.y2 - e.y1) / len, ny = (e.x2 - e.x1) / len;
      // the normal pointing to the side of the bit: for a 0-child (going left or down) the left side of the drawing
      const sgn = (b === '0') === (nx < 0 || (Math.abs(nx) < 1e-9 && ny < 0)) ? 1 : -1;
      let best = null;
      for (const tpos of [0.5, 0.42, 0.58, 0.34, 0.66]) for (const side of [sgn, -sgn]) for (const d of [m.hw + 4, m.hw + 9]) {
        const cx = e.x1 + (e.x2 - e.x1) * tpos + side * nx * d, cy = e.y1 + (e.y2 - e.y1) * tpos + side * ny * d;
        const r = {x0: cx - m.hw, y0: cy - m.hh, x1: cx + m.hw, y1: cy + m.hh}, ri = inflate(r, 1.5);
        let hits = 0;
        for (const s2 of obst.segs) if (segHit(ri, s2)) hits++;
        for (const c2 of obst.discs) if (discHit(ri, c2)) hits += 2;
        for (const q of obst.rects) if (rectHit(ri, q)) hits += 2;
        const cost = hits * 1000 + Math.abs(tpos - 0.5) * 20 + (side === sgn ? 0 : 15) + d * 0.1;
        if (!best || cost < best.cost) best = {cost, cx, cy, r};
      }
      putAt(t, m, best.cx, best.cy); obst.rects.push(best.r);
    });
    // labels of the queried subtrees, of the absent children and of the stop
    pending.forEach(p => {
      const t = el('text', {class: p.cls, x: 0, y: 0, 'dominant-baseline': 'central'}, gT); t.textContent = p.text;
      const m = measure(t, p.text.length), b = placeLabel(p.cx, p.cy, p.r0, m.hw, m.hh, p.pref, obst, {extras: [0, 5, 11, 18, 28]});
      putAt(t, m, b.x, b.y); obst.rects.push(b.r);
    });
    return g;
  }
  function fitTrie(svg, c) {
    if (c.viewBox) { svg.setAttribute('viewBox', c.viewBox); svg.style.maxWidth = c.maxW + 'px'; return; }
    const hidden = svg.hasAttribute('hidden'); svg.removeAttribute('hidden');
    const g = drawTrie(svg, c, {phase: 'measure'});
    let bb = null;
    try { bb = g.getBBox(); } catch (e) { bb = null; }
    if (!bb || !bb.width) {
      const xs = c.run.order.map(s => c.layout.pos[s][0]);
      bb = {x: (Math.min(...xs) - 1.8) * U, y: -0.8 * U, width: (c.layout.levelX - Math.min(...xs) + 4) * U, height: (c.run.ell + 1.4) * U};
    }
    const pad = 0.45 * U;
    c.viewBox = `${(bb.x - pad).toFixed(1)} ${(bb.y - pad).toFixed(1)} ${(bb.width + 2 * pad).toFixed(1)} ${(bb.height + 2 * pad + 0.35 * U).toFixed(1)}`;
    c.maxW = Math.round((bb.width + 2 * pad) * 0.9);
    svg.setAttribute('viewBox', c.viewBox);
    svg.toggleAttribute('hidden', hidden);
    svg.style.maxWidth = c.maxW + 'px';
  }

  // ------------------------------------------------------------------ strings grid (Figure S5)
  function stringsHTML(c, st) {
    const {run, inst} = c, X = inst.X, Y = inst.Y, ell = run.ell, cur = st.cur || {};
    const pending = st.phase === 'pre' && st.show !== 'strings';
    const colOn = st.phase === 'walk' && cur.i ? cur.i : 0;
    const rowCls = v => {
      const c2 = [];
      if (st.phase === 'trie' && st.cur === v) c2.push('ins');
      if (st.phase === 'walk' && st.x === v) c2.push('on');
      if (st.phase === 'walk' && cur.kind === 'query') { if (cur.skipped.includes(v)) c2.push('skip'); if (cur.rec === v) c2.push('rec'); }
      if (st.phase === 'end' && st.best && (st.best.x === v || st.best.y === v)) c2.push('rec');
      return c2.join(' ');
    };
    let h = '<table><thead>';
    [['i', i => String(i)], ['', i => tx(tn(inst.ids[run.Zs[i - 1]]))], ['w', i => f(inst.w[run.Zs[i - 1]])]].forEach(([lab, cell]) => {
      h += `<tr><th class="rh">${lab ? tx(lab) : ''}</th>`;
      for (let i = 1; i <= ell; i++) h += `<th class="col${colOn === i ? ' on' : ''}">${cell(i)}</th>`;
      h += '<th></th></tr>';
    });
    h += '</thead><tbody>';
    const row = (v, kind) => {
      const s = run.chi.get(v);
      let r = `<tr class="${kind} ${rowCls(v)}"><td class="rowname">${tx(`\\chi_{${tn(inst.ids[v])}}`)}</td>`;
      for (let i = 1; i <= ell; i++) r += `<td class="bit${s[i - 1] === '1' ? ' one' : ''}${pending ? ' pending' : ''}${colOn === i && (kind === 'x' ? st.x === v : true) ? ' col' : ''}">${pending ? '' : s[i - 1]}</td>`;
      return r + `<td class="wt">${f(inst.w[v])}</td></tr>`;
    };
    X.forEach(v => { h += row(v, 'x'); });
    h += `<tr class="sep"><td colspan="${ell + 2}"></td></tr>`;
    (st.phase === 'pre' ? Y : run.Ys).forEach(v => { h += row(v, 'y'); });
    h += '</tbody></table>';
    h += `<p class="cap">Adjacency strings (Figure S5): row \\(\\chi_v\\), column \\(i\\) headed by the vertex at position \\(i\\) and its weight; dark cells are bits equal to \\(\\mathtt{1}\\), and the weight of \\(v\\) is on the right${pending ? '. The strings are computed at line 4' : ''}.</p>`;
    return h.replace(/\\\((.*?)\\\)/g, (_, t) => tx(t));
  }
  function recHTML(c, st, label) {
    const R = st.R || [];
    if (st.phase === 'pre' || st.phase === 'trie') return '';
    const cur = st.cur || {};
    const items = R.map(r => {
      const isNew = cur.kind === 'query' && cur.rec === r.y && st.x === r.x && cur.i === r.i;
      const best = st.phase === 'end' && st.best && st.best === r || (st.phase === 'end' && st.best && st.best.x === r.x && st.best.y === r.y && st.best.z === r.z);
      return `<span class="r${isNew ? ' new' : ''}${best ? ' best' : ''}">${tx(setTex([r.x, r.y, r.z].map(v => c.inst.ids[v])))} ${f(r.weight)}</span>`;
    });
    return `<b>Recorded triples</b> ${tx('\\mathcal{R}')}${label ? ' (' + label + ')' : ''}: ${items.length ? items.join('') : tx('\\emptyset')}`;
  }

  // ------------------------------------------------------------------ pseudocode
  function pseudoInit(ol) {
    ol.innerHTML = E.PSEUDOCODE.map(([no, ind, html, cm]) =>
      `<li${no ? ` data-line="${no}"` : ' class="head"'}><span class="no">${no || ''}</span><span class="tx" style="padding-left:${ind * 1.1}em">${html}${cm ? ` <span class="cm">▷ ${cm}</span>` : ''}</span></li>`).join('');
    M.math(ol);
  }
  function pseudoMark(ol, lines) {
    const S = new Set(lines || []);
    ol.querySelectorAll('li[data-line]').forEach(li => li.classList.toggle('on', S.has(+li.dataset.line)));
  }

  // ------------------------------------------------------------------ weight editor
  function weightEditor(box, groups, defaults, onChange) {
    const inputs = {};
    groups.forEach(([title, list]) => {
      const h = document.createElement('div'); h.className = 'tr-wgroup'; h.innerHTML = title; box.appendChild(h);
      const grid = document.createElement('div'); grid.className = 'weights'; box.appendChild(grid);
      list.forEach(id => {
        const lab = document.createElement('label');
        lab.innerHTML = `<span class="vn">${tx(tn(id))}</span>`;
        const inp = document.createElement('input');
        inp.type = 'number'; inp.step = 'any'; inp.value = defaults[id]; inp.inputMode = 'decimal';
        inp.setAttribute('aria-label', 'Weight of vertex ' + M.plainLabel(gl(id)));
        inp.addEventListener('input', onChange);
        lab.appendChild(inp); grid.appendChild(lab); inputs[id] = inp;
      });
    });
    M.math(box);
    return inputs;
  }
  function readWeights(inputs, defaults, last) {
    let ok = true; const out = {};
    Object.keys(inputs).forEach(id => {
      const s = inputs[id].value.trim(), x = s === '' ? NaN : Number(s), bad = !Number.isFinite(x);
      inputs[id].classList.toggle('invalid', bad);
      inputs[id].classList.toggle('changed', !bad && x !== defaults[id]);
      if (bad) ok = false;
      out[id] = bad ? last[id] : x;
    });
    return ok ? out : null;
  }
  function wireButtons(root, inputs, defaults, update) {
    root.querySelector('[data-w=reset]').addEventListener('click', () => { Object.keys(inputs).forEach(id => { inputs[id].value = defaults[id]; }); update(); });
    root.querySelector('[data-w=int]').addEventListener('click', () => { Object.keys(inputs).forEach(id => { inputs[id].value = Math.floor(Math.random() * 21) - 5; }); update(); });
  }

  // ------------------------------------------------------------------ explorer: one step player over one or more calls
  const players = [];
  function Explorer(cfg) {
    const k = cfg.key, root = $('ex' + k);
    const svgG = $('graph' + k), svgT = $('trie' + k), strings = $('strings' + k), rec = $('rec' + k);
    const legend = $('legend' + k), cap = $('cap' + k), pseudo = $('pseudo' + k), status = $('status' + k);
    pseudoInit(pseudo);
    let w = {...cfg.defaults}, model = null, player = null, ready = false;
    const view = cfg.makeGraph(svgG, id => { const i = inputs[id]; if (i) { i.focus(); i.select(); } });
    const update = () => {
      const nw = readWeights(inputs, cfg.defaults, w);
      if (!nw) { status.className = 'status wait'; status.textContent = 'Enter a number in every field. The figure keeps the last valid weights.'; return; }
      w = nw; rebuild();
    };
    const inputs = weightEditor($('w' + k), cfg.groups, cfg.defaults, update);
    wireButtons(root, inputs, cfg.defaults, update);
    const isDefault = () => Object.keys(cfg.defaults).every(id => w[id] === cfg.defaults[id]);

    function show(step) {
      const c = step.call === undefined ? null : model.calls[step.call], st = step.state || {};
      const useTrie = c && st.phase && st.phase !== 'pre';
      svgG.toggleAttribute('hidden', !!useTrie); svgT.toggleAttribute('hidden', !useTrie);
      if (useTrie) { fitTrie(svgT, c); drawTrie(svgT, c, st); }
      else cfg.graphState(view, step, model, c);
      legend.innerHTML = useTrie ? trieLegend(st) : cfg.graphLegend;
      M.math(legend);
      cap.innerHTML = step.caption || '';
      M.math(cap);
      strings.innerHTML = c ? stringsHTML(c, st) : '';
      strings.hidden = !c;
      rec.innerHTML = c ? recHTML(c, st, model.calls.length > 1 ? `call ${step.call + 1}` : '') : (step.recHTML || '');
      rec.hidden = !rec.innerHTML;
      pseudoMark(pseudo, step.lines);
      let html = step.html;
      if (step.siNote && isDefault()) html += `<p class="small muted" style="margin-top:.6em">${step.siNote}</p>`;
      return html;
    }
    function rebuild() {
      model = cfg.build(w);
      view.setWeights(cfg.allWeights(w), {changed: new Set(Object.keys(cfg.defaults).filter(id => w[id] !== cfg.defaults[id]))});
      const steps = model.steps.map(s => ({title: s.title, titleHTML: s.titleHTML, ref: s.ref, show: () => show(s)}));
      const at = player ? Math.min(player.index, steps.length - 1) : 0;
      if (player) player.stop();
      player = M.createPlayer({controls: $('controls' + k), panel: $('explain' + k), steps, interval: 4500, keyboard: false, hash: false, start: at,
        onChange: i => { glue($('explain' + k)); glue(cap); if (M.setHashParam && ready) M.setHashParam('s' + k, i === 0 ? null : String(i + 1)); }});
      api.player = player;
      cfg.writeStatus(status, model, isDefault());
      cfg.writeTables(model, isDefault());
    }
    const api = {root, get player() { return player; }, set player(p) { player = p; }};
    players.push(api);
    rebuild();
    // deep link: trie.html#s13=12 (or trie.html?s13=12) opens step 12 of the example of Section S1.3
    const q = new URLSearchParams(location.hash.slice(1)).get('s' + k) || new URLSearchParams(location.search).get('s' + k);
    if (q && /^\d+$/.test(q)) {
      player.go(+q - 1);
      // scroll after the page has its final height (formulas typeset, figures drawn), so S1.4 is reached as S1.3
      if (location.hash) { const go = () => (root.closest('section') || root).scrollIntoView(); if (document.readyState === 'complete') setTimeout(go, 0); else window.addEventListener('load', () => setTimeout(go, 0)); }
    }
    ready = true;
    return api;
  }
  function trieLegend(st) {
    const items = [];
    if (st.phase === 'trie') items.push(['sw tr-leaf', 'leaf (a string of \\(Y\\))'], ['ln', 'path of the inserted vertex', 'border-top:3px solid var(--c-t)'], ['sw', 'new node', 'background:var(--c-t-soft);border-color:var(--c-t)']);
    else if (st.phase === 'walk') items.push(['ln tr-walk', 'path of the walk'], ['sw', 'current node \\(\\beta\\)', 'background:var(--c-w);border-color:var(--c-w)'], ['sw tr-q', 'queried subtree'], ['sw tr-rec', 'recorded'], ['sw tr-skip', 'skipped (adjacent to \\(x\\))'], ['sw tr-ghost', 'absent child']);
    else items.push(['sw tr-leaf', 'leaf (a string of \\(Y\\))'], ['sw', 'node, with its list', '']);
    if (st.phase === 'end') items.push(['sw tr-rec', 'vertex of the returned triple']);
    return items.map(([c, t, style]) => `<span class="lg"><i class="${c}"${style ? ` style="${style}"` : ''} aria-hidden="true"></i><span>${t}</span></span>`).join('');
  }

  // ------------------------------------------------------------------ keyboard: the arrows drive the example on screen
  document.addEventListener('keydown', e => {
    if (e.altKey || e.ctrlKey || e.metaKey || (e.key !== 'ArrowRight' && e.key !== 'ArrowLeft')) return;
    const t = e.target, tag = t && t.tagName;
    if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || (t && t.isContentEditable)) return;
    const vh = window.innerHeight;
    let best = null, area = 0;
    players.forEach(p => { const r = p.root.getBoundingClientRect(), a = Math.max(0, Math.min(r.bottom, vh) - Math.max(r.top, 0)); if (a > area) { area = a; best = p; } });
    if (!best || !best.player) return;
    e.preventDefault();
    if (e.key === 'ArrowRight') best.player.next(); else best.player.prev();
  });

  // ================================================================== Section S1.3
  const S = E.SI_TRIE, I13 = E.makeInstance(S);
  const SI13 = {   // fixed copy of the values printed in Section S1.3 (Figures S4-S8, Tables S2-S3)
    zOrder: [['z1', 10], ['z2', 8], ['z3', 6], ['z4', 4], ['z5', 2]],
    yOrder: [['y1', 7], ['y2', 3], ['y3', 2], ['y4', 1]],
    strings: {x1: '10001', x2: '10111', x3: '00111', y1: '01000', y2: '00001', y3: '11110', y4: '00000'},
    counts: [3, 4, 5],
    extendable: [['x1', 'y1', 'z3', 19], ['x1', 'y4', 'z2', 15], ['x2', 'y4', 'z2', 14], ['x3', 'y1', 'z1', 18], ['x3', 'y4', 'z1', 12]],
    best: [['x1', 'y1', 'z3'], 19], bestZ1: [['x3', 'y1', 'z1'], 18],
    trie: [16, 24],
    lists: {'': ['y1', 'y2', 'y3', 'y4'], 0: ['y1', 'y2', 'y4'], '00': ['y2', 'y4'], '000': ['y2', 'y4'], '0000': ['y2', 'y4'], '01': ['y1'], '010': ['y1'], '0100': ['y1'],
      1: ['y3'], 11: ['y3'], 111: ['y3'], 1111: ['y3'], '00000': ['y4'], '00001': ['y2'], '01000': ['y1'], '11110': ['y3']},
    walks: {
      x1: {q: [[2, '00', ['y2', 'y4'], ['y2'], ['x1', 'y4', 'z2'], 15], [3, '010', ['y1'], [], ['x1', 'y1', 'z3'], 19]], end: 'stop at i=3, 011 absent'},
      x2: {q: [[2, '00', ['y2', 'y4'], ['y2'], ['x2', 'y4', 'z2'], 14]], end: 'leaf 01000'},
      x3: {q: [[1, '0', ['y1', 'y2', 'y4'], [], ['x3', 'y1', 'z1'], 18], [2, '10', 'absent', [], null, null]], end: 'stop at i=3, 110 absent'}},
    skips: [2, 3],
    result: [['x1', 'y1', 'z3'], 19]
  };
  const siNote13 = ph => ({pre: 'With the paper’s weights, this is Figures S4 and S5 of the Supplementary Information.',
    trie: 'With the paper’s weights, the final trie is Figure S7 of the Supplementary Information.',
    walkstart: 'With the paper’s weights, this is the trie of Figure S7 of the Supplementary Information.',
    walk: 'With the paper’s weights, this walk is drawn in Figure S8, and its queries are listed in Table S3 of the Supplementary Information.',
    end: 'With the paper’s weights, these are the recorded triples of Table S3 and the heaviest triple of Table S2 of the Supplementary Information.'}[ph]);
  const live13 = (inst, run, ver) => {
    const id = v => inst.ids[v];
    const P = ver.pairs;
    const walks = {};
    run.walks.forEach(W => {
      const q = run.rows.filter(r => r.x === W.x).map(r => [r.i, r.node, r.absent ? 'absent' : r.list.map(id), r.skipped.map(id), r.rec === null ? null : [id(r.x), id(r.rec), id(r.z)], r.weight]);
      walks[id(W.x)] = {q, end: W.stop ? `stop at i=${W.stop.i}, ${W.stop.ghost} absent` : W.end !== null ? `leaf ${W.end}` : 'end'};
    });
    const zw = inst.idx.get('z1'), withZ1 = ver.brute.all.filter(t => t.z === zw).reduce((m, t) => (m === null || t.weight > m.weight ? t : m), null);
    return {
      zOrder: run.Zs.map(z => [id(z), inst.w[z]]), yOrder: run.Ys.map(y => [id(y), inst.w[y]]),
      strings: Object.fromEntries(inst.X.concat(inst.Y).map(v => [id(v), run.chi.get(v)])),
      counts: [P.filter(p => p.adjacent).length, P.filter(p => !p.adjacent && !p.extendable).length, P.filter(p => p.extendable).length],
      extendable: P.filter(p => p.extendable).map(p => [id(p.x), id(p.y), id(p.z), p.weight]),
      best: ver.brute.top === null ? null : [[id(ver.brute.optimal[0].x), id(ver.brute.optimal[0].y), id(ver.brute.optimal[0].z)], ver.brute.top],
      bestZ1: withZ1 ? [[id(withZ1.x), id(withZ1.y), id(withZ1.z)], withZ1.weight] : null,
      trie: [run.order.length, run.entries],
      lists: Object.fromEntries(run.order.map(s => [s, run.nodes.get(s).list.map(id)])),
      walks, skips: [run.skips, run.eXY],
      result: run.best ? [[id(run.best.x), id(run.best.y), id(run.best.z)], run.best.weight] : null
    };
  };
  // formatting of the comparison rows (the same function formats the printed copy and the live value)
  const F = {
    order: L => tx(L.map(([v]) => tn(v)).join(',')) + ' <span class="muted">(' + L.map(([, x]) => f(x)).join(', ') + ')</span>',
    triple: t => (t ? `${tx(setTex(t[0]))}, ${f(t[1])}` : '–'),
    extendable: L => L.map(([x, y, z, wt]) => `${tx(`(${tn(x)},${tn(y)})`)}: ${tx(tn(z))}, ${f(wt)}`).join('<br>'),
    lists: Lm => {
      const groups = [];
      Object.keys(Lm).sort((x, y) => x.length - y.length || (x < y ? -1 : 1)).forEach(s => {
        const key = Lm[s].join(','), g = groups.find(g2 => g2.key === key);
        if (g) g.nodes.push(s); else groups.push({key, nodes: [s], L: Lm[s]});
      });
      return groups.map(g => g.nodes.map(s => (s === '' ? 'root' : `<code>${s}</code>`)).join(', ') + ' ' + tx(listTex(g.L))).join('<br>');
    },
    walk: W => W.q.map(([i, node, L, sk, r, wt]) => `${tx(`i=${i}`)}: <code>${node}</code> ${L === 'absent' ? 'absent' : tx(listTex(L))}${sk.length ? ', skip ' + tx(sk.map(tn).join(',')) : ''}${r ? ', record ' + tx(setTex(r)) + ' ' + f(wt) : ''}`).join('<br>') +
      `${W.q.length ? '<br>' : 'no query<br>'}<span class="muted">${W.end.replace(/(\d{2,})/g, '<code>$1</code>')}</span>`
  };
  function compareTable(tbody, note, rows, isDefault) {
    tbody.innerHTML = rows.map(([q, si, live, same]) => `<tr><td>${q}</td><td>${si}</td><td>${live}</td><td>${same ? '<span class="st live">same</span>' : `<span class="st ${isDefault ? 'bad' : 'prep'}">differs</span>`}</td></tr>`).join('');
    const all = rows.every(r => r[3]);
    note.innerHTML = isDefault
      ? (all ? `With the weights of the paper, all ${rows.length} values computed in your browser coincide with the values printed in the Supplementary Information.` : '<strong>With the weights of the paper some values differ from the Supplementary Information.</strong>')
      : 'The weights have been edited, so the values computed in your browser need not coincide with those printed in the Supplementary Information. Use “Paper’s weights” to restore them.';
    M.math(tbody); M.math(note);
  }
  function preHTML(pre, n, m) {
    return `<strong style="color:var(--ink);font-weight:600">Precondition of Algorithm 1</strong> (structural: it holds for every choice of weights, and is re-tested here)<ul>
      <li class="${pre.disjoint ? '' : 'bad'}">\\(X\\), \\(Y\\), \\(Z\\) pairwise disjoint</li>
      <li class="${pre.zClique ? '' : 'bad'}">\\(Z\\) is a clique</li>
      <li class="${pre.clawFree ? '' : 'bad'}">the graph is claw-free (${n} vertices, ${m} edges, all checked)</li></ul>`;
  }
  function checksText(c) {
    const P = c.ver.pairs, nonadj = P.filter(p => !p.adjacent).length;
    return `the order of \\(Z\\) and \\(Y\\), the ${c.inst.X.length + c.inst.Y.length} strings, the ${c.run.order.length} nodes and the lists of the trie, Lemma 8 on the ${nonadj} non-adjacent pairs, Lemma 9 at every position of the ${c.inst.X.length} walks, ${c.run.skips} skip${c.run.skips === 1 ? '' : 's'} \\(\\le e(X,Y)=${c.run.eXY}\\)`;
  }

  Explorer({
    key: '13', defaults: {...S.w},
    groups: [['\\(X\\)', S.X], ['\\(Y\\)', S.Y], ['\\(Z\\)', S.Z]].map(([t, L]) => [tx(t.slice(2, -2)), L]),
    allWeights: w => w,
    makeGraph(svg, onClick) {
      const rv = 19 / 56;   // the routes of the edges x_j y_2 follow Figure S4, with the left verticals moved out by 0.25 to clear the box of X
      const routes = {
        x1: [[0, 1.3 + rv], [0, 3.45], [8.45, 3.45], [8.45, 0.6 + rv * 0.17], [7.2 + rv * 0.98, 0.6 + rv * 0.17]],
        x2: [[-rv, 0], [-1.2, 0], [-1.2, 3.85], [8.85, 3.85], [8.85, 0.6], [7.2 + rv, 0.6]],
        x3: [[-rv, -1.3], [-1.6, -1.3], [-1.6, 4.25], [9.25, 4.25], [9.25, 0.45], [7.2 + rv * 0.98, 0.6 - rv * 0.17]]
      };
      const edges = S.edges.split(/\s+/).map(e => e.split('-')).filter(([a, b]) => a[0] !== b[0] && !(a[0] === 'x' && b[0] === 'y'));
      // direction of each weight label: the largest angular gap between the incident edges, the routed edges x_j y_2
      // included (graph.js only sees straight edges, so the directions are computed here and passed as data)
      const inc = Object.fromEntries(S.ids.map(id => [id, []]));
      const ang = (a, b) => Math.atan2(-(b[1] - a[1]), b[0] - a[0]);
      edges.forEach(([a, b]) => { inc[a].push(ang(S.pos[a], S.pos[b])); inc[b].push(ang(S.pos[b], S.pos[a])); });
      Object.entries(routes).forEach(([x, pts]) => { inc[x].push(ang(S.pos[x], pts[1])); inc.y2.push(ang(S.pos.y2, pts[pts.length - 2])); });
      // a route that passes close to a vertex counts as an incident direction (towards its closest point)
      S.ids.forEach(id => Object.values(routes).forEach(pts => pts.slice(1).forEach((b, k) => {
        const a = pts[k], p = S.pos[id], dx = b[0] - a[0], dy = b[1] - a[1], L2 = dx * dx + dy * dy;
        const t = Math.max(0, Math.min(1, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / L2)), q = [a[0] + t * dx, a[1] + t * dy];
        const d = Math.hypot(q[0] - p[0], q[1] - p[1]);
        if (d > 0.45 && d < 1.0) inc[id].push(ang(p, q));
      })));
      const wdir = id => { const a = gapDirs(inc[id], Math.PI / 2)[0]; return [Math.cos(a) * 0.1, -Math.sin(a) * 0.1]; };
      const gapOf = id => gapDirs(inc[id], Math.PI / 2)[0];
      const v = M.createGraph(svg, {
        unit: 56, title: 'The graph of Section S1.3: three cliques X, Y, Z; the edges between different sets are drawn',
        vertices: S.ids.map(id => ({id, label: gl(id), x: S.pos[id][0], y: S.pos[id][1], w: wdir(id)})),
        edges, extent: [[-1.85, 4.5], [9.5, 4.5], [9.5, -3.4]], onVertexClick: onClick, labelAnchors: 'data',
        classText: {w: 'in X', ft: 'in Y', fs: 'in Z', focus: 'highlighted'}
      });
      const o = v.pos('x2'), gE = svg.querySelector('.g-edges');
      const P = ([x, y]) => [o.x + x * 56, o.y - y * 56];
      v.routes = {};
      Object.entries(routes).forEach(([x, pts]) => {
        const q = pts.map(P), r = 0.32 * 56;
        let d = `M${q[0][0].toFixed(1)},${q[0][1].toFixed(1)}`;
        for (let i = 1; i < q.length - 1; i++) {
          const [ax, ay] = q[i - 1], [bx, by] = q[i], [cx, cy] = q[i + 1];
          const l1 = Math.hypot(bx - ax, by - ay), l2 = Math.hypot(cx - bx, cy - by), rr = Math.min(r, l1 / 2, l2 / 2);
          d += ` L${(bx - (bx - ax) / l1 * rr).toFixed(1)},${(by - (by - ay) / l1 * rr).toFixed(1)} Q${bx.toFixed(1)},${by.toFixed(1)} ${(bx + (cx - bx) / l2 * rr).toFixed(1)},${(by + (cy - by) / l2 * rr).toFixed(1)}`;
        }
        d += ` L${q[q.length - 1][0].toFixed(1)},${q[q.length - 1][1].toFixed(1)}`;
        v.routes[x] = el('path', {class: 'g-edge', d, fill: 'none'}, gE);
        v.routeSegs = (v.routeSegs || []).concat(q.slice(1).map((b, i2) => ({x1: q[i2][0], y1: q[i2][1], x2: b[0], y2: b[1]})));
      });
      // re-place the weight labels and the tags with the routes as obstacles (graph.js only knows straight edges):
      // the same rule, close to the vertex, in the largest angular gap, never on an edge, a vertex or another label
      v.relabel = () => {
        const segs = v.routeSegs.slice();
        edges.forEach(([a, b]) => { const pa = v.pos(a), pb = v.pos(b); segs.push({x1: pa.x, y1: pa.y, x2: pb.x, y2: pb.y}); });
        placeGraphLabels(v, S.ids, segs, gapOf, id => gapOf(id) + Math.PI / 2);
      };
      return v;
    },
    graphLegend: ['w', 'ft', 'fs'].map((c, i) => `<span class="lg"><i class="sw v-${c}" aria-hidden="true"></i><span>\\(${'XYZ'[i]}\\)</span></span>`).join('') + '<span class="lg"><i class="ln grey" aria-hidden="true"></i><span>edge between two sets</span></span>',
    graphState(view, step, model, c) {
      const cls = {}; S.X.forEach(v => { cls[v] = 'w'; }); S.Y.forEach(v => { cls[v] = 'ft'; }); S.Z.forEach(v => { cls[v] = 'fs'; });
      const st = step.state || {}, tags = {}, edges = {};
      const run = c.run, id = v => c.inst.ids[v];
      if (st.show === 'Z') run.Zs.forEach((z, k) => { tags[id(z)] = {text: String(k + 1), kind: 's'}; });
      if (st.show === 'Y') run.Ys.forEach((y, k) => { tags[id(y)] = {text: String(k + 1), kind: 't'}; });
      if (st.show === 'strings') {
        const x = c.inst.X[0];
        cls[id(x)] = 'focus';
        c.inst.Z.forEach(z => { if (c.inst.has(x, z)) edges[id(x) + '|' + id(z)] = 'strong'; });
      }
      Object.values(view.routes).forEach(p => p.setAttribute('class', 'g-edge'));
      view.setState({classes: cls, tags, edges});
      view.relabel();
      // the boxes of X, Y, Z fit the vertices and their weight labels, as in Figure S4 (drawn after the placement of
      // the weight labels, so that no label crosses a box)
      fitBoxes(view, S.ids, [[S.X, 'X', 'w'], [S.Z, 'Z', 's'], [S.Y, 'Y', 't']].map(([ids, label, kind]) => ({ids, label: [label], kind})));
    },
    build(w) {
      const inst = E.withWeights(I13, S.ids.map(id => w[id])), run = E.run(inst, {fmt: f}), ver = E.verify(inst, run);
      const c = {inst, run, ver, layout: layoutTrie(run.order, SI13_LAYOUT)};
      const capOf = st => (st.phase === 'pre' ? 'The graph of Figure S4 (the 19 edges inside \\(X\\), \\(Y\\), \\(Z\\) are omitted), with the weights next to the vertices.'
        : `The trie of the strings of \\(Y\\)${c.layout.fromSI ? ', drawn as in Figure S7' : ' (with these weights its shape differs from Figure S7)'}. Edges between depth \\(i-1\\) and \\(i\\) read bit \\(i\\); the lists are next to the nodes.`);
      const steps = run.steps.map(s => ({...s, call: 0, caption: capOf(s.state), siNote: siNote13(s.state.phase)}));
      return {calls: [c], steps, pre: ver.pre, live: live13(inst, run, ver)};
    },
    writeStatus(status, model, isDefault) {
      const c = model.calls[0], ok = c.ver.ok;
      status.className = 'status' + (ok ? '' : ' bad');
      const b = c.run.best, id = v => c.inst.ids[v];
      status.innerHTML = ok
        ? `<strong>Checked exactly in your browser.</strong> Algorithm 1 returns ${b ? `\\(${setTex([id(b.x), id(b.y), id(b.z)])}\\), of weight ${f(b.weight)}` : 'that no \\((X,Y,Z)\\)-triple exists'}. Enumerating all ${c.ver.brute.count} triples of \\(X\\times Y\\times Z\\) (${c.ver.brute.all.length} of them stable) gives the same maximum weight. Also verified: ${checksText(c)}. ${isDefault ? 'These are the weights of the paper.' : 'Weights edited.'}`
        : `<strong>Check failed.</strong> ${c.ver.checks.filter(x => !x.ok).map(x => x.name + ' (' + x.detail + ')').join('; ')}. Please report the weights.`;
      M.math(status);
      $('k13-best').textContent = b ? f(b.weight) : '–';
      $('k13-enum').textContent = c.ver.brute.count;
      $('k13-nodes').textContent = c.run.order.length;
      $('k13-skips').textContent = `${c.run.skips} / ${c.run.eXY}`;
      $('pre13').innerHTML = preHTML(c.ver.pre, c.inst.n, c.inst.m); M.math($('pre13'));
    },
    writeTables(model, isDefault) {
      const c = model.calls[0], L = model.live, id = v => c.inst.ids[v];
      // pairs table (Table S2 / Figure S6)
      const top = c.ver.brute.top;
      $('pairs13').innerHTML = c.ver.pairs.map(p => {
        const mark = (s, oth) => {
          if (p.adjacent) return s;
          let h = '';
          for (let i = 1; i <= s.length; i++) {
            const ch = s[i - 1];
            h += p.first === null || i < p.first ? `<span class="d">${ch}</span>` : i === p.first ? `<span class="a">${ch}</span>` : ch;
          }
          return h;
        };
        const verdict = p.adjacent ? 'adjacent' : p.first === null ? 'differ everywhere: not extendable' : p.bit === '1' ? 'first agree on 1: common neighbour, not extendable' : `extendable, \\(k=${p.k}\\)`;
        const best = p.extendable && p.weight === top;
        return `<tr class="${p.adjacent ? 'adj' : ''}${p.extendable ? ' ext' : ''}${best ? ' best' : ''}"><td>${tx(`(${tn(id(p.x))},${tn(id(p.y))})`)}</td><td>${p.adjacent ? 'yes' : 'no'}</td>` +
          `<td class="bits">${mark(p.cx)}</td><td class="bits">${mark(p.cy)}</td><td class="num">${p.first === null ? '–' : p.first}</td><td>${p.bit === null ? '–' : `<code>${p.bit}</code>`}</td>` +
          `<td>${verdict}</td><td>${p.z === null ? '–' : tx(tn(id(p.z)))}</td><td class="num">${p.weight === null ? '–' : best ? `<strong>${f(p.weight)}</strong>` : f(p.weight)}</td></tr>`;
      }).join('');
      M.math($('pairs13'));
      const SIv = SI13;
      const rows = [
        ['Order of \\(Z\\), with the weights (line 1)', F.order(SIv.zOrder), F.order(L.zOrder), sameJSON(SIv.zOrder, L.zOrder)],
        ['Insertion order of \\(Y\\) (line 2)', F.order(SIv.yOrder), F.order(L.yOrder), sameJSON(SIv.yOrder, L.yOrder)],
        ...Object.keys(SIv.strings).map(v => [`\\(\\chi_{${tn(v)}}\\) (Figure S5)`, `<code>${SIv.strings[v]}</code>`, `<code>${L.strings[v]}</code>`, SIv.strings[v] === L.strings[v]]),
        ['Pairs: adjacent / not extendable / extendable', SIv.counts.join(' / '), L.counts.join(' / '), sameJSON(SIv.counts, L.counts)],
        ['Extendable pairs: \\(z_{k(x,y)}\\), weight (Table S2)', F.extendable(SIv.extendable), F.extendable(L.extendable), sameJSON(SIv.extendable, L.extendable)],
        ['Heaviest \\((X,Y,Z)\\)-triple (enumeration)', F.triple(SIv.best), F.triple(L.best), sameJSON(SIv.best, L.best)],
        ['Heaviest triple containing \\(z_1\\)', F.triple(SIv.bestZ1), F.triple(L.bestZ1), sameJSON(SIv.bestZ1, L.bestZ1)],
        ['Nodes of the trie / list entries', SIv.trie.join(' / '), L.trie.join(' / '), sameJSON(SIv.trie, L.trie)],
        ['Lists of the trie (Figure S7)', F.lists(SIv.lists), F.lists(L.lists), sameJSON(Object.entries(SIv.lists).sort(), Object.entries(L.lists).sort())],
        ...Object.keys(SIv.walks).map(x => [`Walk of \\(${tn(x)}\\) (Figure S8, Table S3)`, F.walk(SIv.walks[x]), L.walks[x] ? F.walk(L.walks[x]) : '–', sameJSON(SIv.walks[x], L.walks[x])]),
        ['Skips / \\(e(X,Y)\\)', SIv.skips.join(' / '), L.skips.join(' / '), sameJSON(SIv.skips, L.skips)],
        ['Returned triple (line 30)', F.triple(SIv.result), F.triple(L.result), sameJSON(SIv.result, L.result)]
      ];
      compareTable($('cmp13'), $('cmp13-note'), rows, isDefault);
    }
  });

  // ================================================================== Section S1.4
  const G = E.SI_G, edit14 = ['a1', 'a2', 'b1', 'b2', 'b3', 'c1', 'c2'];
  const SI14 = {   // fixed copy of the values printed in Section S1.4 (Figure S9) and Table S1
    Z: [['b1', 'b2'], ['b3']],
    strings1: {a1: '11', a2: '00', c1: '10', c2: '00'},
    lists1: {'': ['c1', 'c2'], 0: ['c2'], 1: ['c1'], '00': ['c2'], 10: ['c1']},
    walkA2: {q: [[1, '0', ['c2'], ['c2'], null, null], [2, '10', ['c1'], [], ['a2', 'c1', 'b2'], 25]], end: 'stop at i=2, 11 absent'},
    a1queries: 0,
    call1: [['a2', 'c1', 'b2'], 25], call2: [['a1', 'c2', 'b3'], 12],
    c4: [['a2', 'b2', 'c1'], 25]
  };
  Explorer({
    key: '14', defaults: Object.fromEntries(edit14.map(id => [id, G.w[id]])),
    groups: [['\\Wst', ['a1', 'a2']], ['\\Fs', ['b1', 'b2', 'b3']], ['\\Ft', ['c1', 'c2']]].map(([t, L]) => [tx(t), L]),
    allWeights: w => ({...G.w, ...w}),
    makeGraph(svg, onClick) {
      const edges = G.edges.split(/\s+/).map(e => e.split('-'));
      const v = M.createGraph(svg, {
        unit: 46, title: 'The running example G, with W_T(s,t), F_T(s), F_T(t) and the cliques Z_1, Z_2',
        vertices: G.ids.map(id => ({id, label: gl(id), x: G.pos[id][0], y: G.pos[id][1], w: G.wpos[id]})),
        edges, onVertexClick: onClick
      });
      // the labels keep the same place in every step: the three non-edges of the candidate C4 (drawn in the last
      // step) are obstacles from the first step on
      const inc = Object.fromEntries(G.ids.map(id => [id, []]));
      const ang = (a, b) => Math.atan2(-(b[1] - a[1]), b[0] - a[0]);
      edges.forEach(([a, b]) => { inc[a].push(ang(G.pos[a], G.pos[b])); inc[b].push(ang(G.pos[b], G.pos[a])); });
      const gapOf = id => gapDirs(inc[id], -Math.PI / 2)[0];
      v.relabel = c4set => {
        const seg = (a, b) => { const pa = v.pos(a), pb = v.pos(b); return {x1: pa.x, y1: pa.y, x2: pb.x, y2: pb.y}; };
        const segs = edges.map(([a, b]) => seg(a, b));
        if (c4set) [[0, 1], [0, 2], [1, 2]].forEach(([i, j]) => segs.push(seg(c4set[i], c4set[j])));
        placeGraphLabels(v, G.ids, segs, gapOf, (id, text) => (text === 'â' ? -Math.PI / 2 : G.Fs.includes(id) ? Math.PI / 2 : -Math.PI / 2), c4set || []);
      };
      return v;
    },
    graphLegend: [['w', '\\Wst'], ['fs', '\\Fs'], ['ft', '\\Ft']].map(([c, t]) => `<span class="lg"><i class="sw v-${c}" aria-hidden="true"></i><span>\\(${t}\\)</span></span>`).join('') +
      '<span class="lg"><i class="sw ring" aria-hidden="true"></i><span>\\(C_4\\)</span></span>',
    graphState(view, step, model, c) {
      const cls = {s: 's fade', t: 't fade', u: 'sf fade', "u'": 'sf fade'};
      G.W.forEach(v => { cls[v] = 'w'; }); G.Fs.forEach(v => { cls[v] = 'fs'; }); G.Ft.forEach(v => { cls[v] = 'ft'; });
      const st = step.state || {}, tags = {a1: {text: 'â', kind: 'w', pos: 'top'}}, s2 = {classes: cls, tags, fadeOthers: true};
      // no position tags on Z_1 here: next to b_2 every free place is on an edge, and the order of Z is the header
      // of the strings below (i, z_i, w)
      if (c && st.show === 'Y') c.run.Ys.forEach((y, k) => { tags[c.inst.ids[y]] = {text: String(k + 1), kind: 't', pos: 'top'}; });
      if (c && st.show) {
        const other = model.calls[1 - step.call]; other.inst.Z.forEach(z => { cls[c.inst.ids[z]] = 'fs fade'; });
        if (st.show === 'strings') { s2.edges = {}; c.inst.X.concat(c.inst.Y).forEach(v => c.inst.Z.forEach(z => { if (c.inst.has(v, z)) s2.edges[M.edgeKey(c.inst.ids[v], c.inst.ids[z])] = 'strong'; })); }
      }
      if (step.final && model.c4) {
        s2.rings = model.c4.set;
        s2.lines = [[0, 1], [0, 2], [1, 2]].map(([a, b]) => ({a: model.c4.set[a], b: model.c4.set[b], kind: 'sel'}));
      }
      view.setState(s2);
      view.relabel(model.c4 && model.c4.set);
      fitBoxes(view, G.ids, [{ids: model.Z1, label: [{id: 'Z1'}], kind: 's', above: true}, {ids: model.Z2, label: [{id: 'Z2'}], kind: 's'}], 5);
    },
    build(w) {
      const C = E.c4Calls({...G.w, ...w});
      const calls = C.calls.map((inst, j) => { const run = E.run(inst, {fmt: f}), ver = E.verify(inst, run); return {inst, run, ver, layout: layoutTrie(run.order, j === 0 ? SI14_LAYOUT : null)}; });
      const ids = C.calls[0].ids, id = v => ids[v];
      const res = calls.map(c => c.run.best);
      let bestCall = null; res.forEach((r, j) => { if (r && (bestCall === null || r.weight > res[bestCall].weight)) bestCall = j; });
      const c4 = bestCall === null ? null : {set: [id(res[bestCall].x), id(res[bestCall].z), id(res[bestCall].y)], weight: res[bestCall].weight, call: bestCall};
      const all = calls.reduce((A, c) => A.concat(c.ver.brute.all), []), top = all.reduce((m, t) => (m === null || t.weight > m ? t.weight : m), null);
      const fam = calls.reduce((s, c) => s + c.ver.brute.count, 0);
      const zT = j => setTex([C.Z1, C.Z2][j]);
      const intro = {title: 'The sets of the two calls', titleHTML: 'The sets of the two calls', ref: 'Algorithm 2, lines 11–15 · Lemma 5', lines: [],
        caption: 'The running example of Figure S3: \\(\\Wst\\) purple, \\(\\Fs\\) orange, \\(\\Ft\\) blue; \\(s\\), \\(t\\), \\(u\\), \\(u\'\\) are faded.',
        html: `<p>The optimal pair of the running example is \\(T=\\{s,t\\}\\), and the partition of Definition 4 gives \\(\\Wst=\\{a_1,a_2\\}\\), \\(\\Fs=\\{b_1,b_2,b_3\\}\\) and \\(\\Ft=\\{c_1,c_2\\}\\). Since \\(\\Wst\\ne\\emptyset\\), Algorithm 2 chooses a bound vertex \\(\\hat a=a_1\\) and splits \\(\\Fs\\) into \\(Z_1=\\Fs\\cap N(a_1)=${zT(0)}\\) and \\(Z_2=\\Fs\\setminus N(a_1)=${zT(1)}\\), which are cliques by Lemma 5 (line 14).</p>
          <p>It then calls ComplementaryTrie on \\((\\Wst,\\Ft,Z_1)\\) and on \\((\\Wst,\\Ft,Z_2)\\) (line 15): \\(X=\\Wst\\), \\(Y=\\Ft\\) and \\(Z\\) is one of the two cliques. Both calls satisfy the precondition of Algorithm 1: the three sets are pairwise disjoint, \\(Z_j\\) is a clique and \\(G\\) is claw-free.</p>`,
        siNote: 'This is Figure S3 and the beginning of Section S1.4 of the Supplementary Information.'};
      const callSteps = calls.map((c, j) => c.run.steps.map(s => ({...s, call: j,
        title: `Call ${j + 1}: ${s.title}`, titleHTML: `Call ${j + 1}, \\(Z=Z_${j + 1}\\): ${s.titleHTML}`,
        caption: s.state.phase === 'pre' ? `Call ${j + 1}: \\(X=\\Wst\\), \\(Y=\\Ft\\), \\(Z=Z_${j + 1}=${zT(j)}\\).`
          : `Call ${j + 1}: the trie of the strings of \\(\\Ft\\) with respect to <span class="tr-nw">\\(Z_${j + 1}\\)${j === 0 && c.layout.fromSI ? ',</span> drawn as in Figure S9.' : '.</span>'}`,
        siNote: j === 0 && s.state.phase !== 'pre' ? 'With the paper’s weights, the first call is drawn in Figure S9 of the Supplementary Information.' : ''})));
      const r1 = res[0], r2 = res[1], tri = r => (r ? `\\(${setTex([id(r.x), id(r.y), id(r.z)])}\\), of weight ${f(r.weight)}` : 'no triple');
      const final = {title: 'The candidate C4', titleHTML: 'The candidate \\(C_4\\)', ref: 'Algorithm 2, lines 16–19 · Theorem 11', lines: [], final: true,
        caption: 'The candidate \\(C_4\\) (rings) and its three non-edges (dashed).',
        html: `<p>The first call returns ${tri(r1)}, and the second one ${tri(r2)}. ` + (c4 ? `Hence \\(C_4=${setTex(c4.set)}\\), of weight <strong>${f(c4.weight)}</strong>, a heaviest returned triple (line 19). Since \\(\\Fs=Z_1\\cup Z_2\\) is a disjoint union, every stable triple with one vertex in each of \\(\\Wst\\), \\(\\Fs\\), \\(\\Ft\\) is found by exactly one of the two calls, so \\(C_4\\) is a heaviest such triple.</p>`
          : 'Both calls report that no triple exists, so \\(C_4\\) is not defined (line 17).</p>') +
          `<p>Enumerating the ${fam} triples of \\(\\Wst\\times\\Fs\\times\\Ft\\) gives ${all.length} stable ones, of maximum weight ${top === null ? '–' : f(top)}.</p>`,
        siNote: 'With the paper’s weights, \\(C_4=\\{a_2,b_2,c_1\\}\\), of weight 25, is the candidate of Table S1 and the optimal triple of the running example (Figure S3).'};
      const live = {
        Z: [C.Z1, C.Z2],
        strings1: Object.fromEntries(calls[0].inst.X.concat(calls[0].inst.Y).map(v => [id(v), calls[0].run.chi.get(v)])),
        lists1: Object.fromEntries(calls[0].run.order.map(s => [s, calls[0].run.nodes.get(s).list.map(id)])),
        walkA2: (() => { const W = calls[0].run.walks.find(W2 => id(W2.x) === 'a2'); return {q: calls[0].run.rows.filter(r => r.x === W.x).map(r => [r.i, r.node, r.absent ? 'absent' : r.list.map(id), r.skipped.map(id), r.rec === null ? null : [id(r.x), id(r.rec), id(r.z)], r.weight]), end: W.stop ? `stop at i=${W.stop.i}, ${W.stop.ghost} absent` : W.end !== null ? `leaf ${W.end}` : 'end'}; })(),
        a1queries: calls[0].run.walks.find(W2 => id(W2.x) === 'a1').queries.length,
        call1: r1 ? [[id(r1.x), id(r1.y), id(r1.z)], r1.weight] : null, call2: r2 ? [[id(r2.x), id(r2.y), id(r2.z)], r2.weight] : null,
        c4: c4 ? [c4.set, c4.weight] : null
      };
      return {calls, Z1: C.Z1, Z2: C.Z2, c4, top, fam, nStable: all.length, live, steps: [intro, ...callSteps[0], ...callSteps[1], final]};
    },
    writeStatus(status, model, isDefault) {
      const ok = model.calls.every(c => c.ver.ok) && (model.c4 ? model.c4.weight === model.top : model.top === null);
      status.className = 'status' + (ok ? '' : ' bad');
      status.innerHTML = ok
        ? `<strong>Checked exactly in your browser.</strong> The two calls give ${model.c4 ? `\\(C_4=${setTex(model.c4.set)}\\), of weight ${f(model.c4.weight)}` : 'no triple'}. Enumerating all ${model.fam} triples of \\(\\Wst\\times\\Fs\\times\\Ft\\) (${model.nStable} stable) gives the same maximum weight. In each call, the strings, the trie, Lemma 8, Lemma 9 and the skips are verified as above. ${isDefault ? 'These are the weights of the paper.' : 'Weights edited.'}`
        : `<strong>Check failed.</strong> Please report the weights.`;
      M.math(status);
      $('k14-c4').textContent = model.c4 ? f(model.c4.weight) : '–';
      $('k14-enum').textContent = model.fam;
      const pre = model.calls.map(c => c.ver.pre);
      $('pre14').innerHTML = preHTML({disjoint: pre.every(p => p.disjoint), zClique: pre.every(p => p.zClique), clawFree: pre.every(p => p.clawFree)}, model.calls[0].inst.n, model.calls[0].inst.m)
        .replace('\\(Z\\) is a clique', '\\(Z_1\\) and \\(Z_2\\) are cliques').replace('\\(X\\), \\(Y\\), \\(Z\\) pairwise disjoint', '\\(\\Wst\\), \\(\\Ft\\), \\(Z_j\\) pairwise disjoint');
      M.math($('pre14'));
    },
    writeTables(model, isDefault) {
      const L = model.live, Sv = SI14;
      const zl = Z => `\\(Z_1=${setTex(Z[0])}\\), \\(Z_2=${setTex(Z[1])}\\)`;
      const strs = m => Object.keys(m).map(v => `\\(\\chi_{${tn(v)}}=\\)<code>${m[v]}</code>`).join(', ');
      const ord = t => (t ? `${tx(setTex(t[0]))}, ${f(t[1])}` : '–');
      const rows = [
        ['The cliques split by \\(\\hat a=a_1\\)', zl(Sv.Z), zl(L.Z), sameJSON(Sv.Z, L.Z)],
        ['Strings of the first call', strs(Sv.strings1), strs(L.strings1), sameJSON(Sv.strings1, L.strings1)],
        ['Lists of the first trie (Figure S9)', F.lists(Sv.lists1), F.lists(L.lists1), sameJSON(Object.entries(Sv.lists1).sort(), Object.entries(L.lists1).sort())],
        ['Walk of \\(a_2\\) in the first call', F.walk(Sv.walkA2), F.walk(L.walkA2), sameJSON(Sv.walkA2, L.walkA2)],
        ['Queries of the walk of \\(a_1\\) in the first call', String(Sv.a1queries), String(L.a1queries), Sv.a1queries === L.a1queries],
        ['Triple returned by the first call', ord(Sv.call1), ord(L.call1), sameJSON(Sv.call1, L.call1)],
        ['Triple returned by the second call', ord(Sv.call2), ord(L.call2), sameJSON(Sv.call2, L.call2)],
        ['\\(C_4\\) (Table S1)', ord(Sv.c4), ord(L.c4), sameJSON(Sv.c4, L.c4)]
      ];
      compareTable($('cmp14'), $('cmp14-note'), rows, isDefault);
    }
  });
})();
