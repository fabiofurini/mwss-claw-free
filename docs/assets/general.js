// Example 3 (Supplementary Information, Section S2): the composition of strips and the recombination of Section 5 of
// the paper on the 14-vertex running example. Every weight-dependent quantity is recomputed in the browser by
// GeneralEngine (assets/general-engine.js, a port of checks/check_recombination.py) and checked against the
// enumeration of all the stable sets of G. The strip decomposition is structural data of the SI (not computed here).
(() => {
  'use strict';
  const M = window.MWSS, E = window.GeneralEngine;
  const ids = E.ids, N = E.N;

  // ------------------------------------------------------------------ state: weights and the live computation
  const inputs = [];
  let P = E.parseWeights(E.SI_WEIGHTS.map(String)), R = E.run(P.ints);
  const shownVariant = {};                               // strip index -> index of the boundary variant shown

  // ------------------------------------------------------------------ formatting helpers
  const f = x => E.fmt(x, P.scale, true);                 // exact decimal string of a scaled integer
  const real = x => x / P.scale;
  const setT = L => (L.length ? '\\{' + L.map(vT).join(', ') + '\\}' : '\\emptyset');
  const gTn = (i, j) => `g^{${i}}_{${j}}`;
  const gT = k => gTn(R.gstar[k].strip + 1, R.gstar[k].j);
  const gsetT = L => (L.length ? '\\{' + L.map(gT).join(', ') + '\\}' : '\\emptyset');
  const hT = name => name[0] + '_{' + name.slice(1) + '}';
  const eT = k => { const g = R.gstar[k]; return hT(g.ends[0]) + hT(g.ends[1]); };
  const msetT = L => (L.length ? '\\{' + L.map(eT).join(', ') + '\\}' : '\\emptyset');
  const T = s => `\\(${s}\\)`;
  const sum = L => L.reduce((a, b) => a + b, 0);
  const NS = 'http://www.w3.org/2000/svg';
  const sv = (tag, attrs, parent) => { const e = document.createElementNS(NS, tag); Object.entries(attrs || {}).forEach(([k, v]) => e.setAttribute(k, v)); if (parent) parent.appendChild(e); return e; };
  // base letter with superscript and subscript stacked (g^i_j) or subscript only, inside an SVG <text>
  function writeSupSub(text, base, sup, sub) {
    text.textContent = '';
    text.appendChild(document.createTextNode(base));
    const s1 = sv('tspan', {class: 'sub', dy: '0.38em'}, text); s1.textContent = sub;
    if (sup !== null && sup !== undefined) { const s2 = sv('tspan', {class: 'sup', dx: '-0.62em', dy: '-0.95em'}, text); s2.textContent = sup; }
  }
  const clsOfVertex = {};                                  // vertex -> class of its extremity (structural)
  E.STRIPS.forEach(s => s.ext.forEach((A, j) => A.forEach(v => { clsOfVertex[v] = s.cls[j]; })));
  const pc = c => 'p' + c.slice(1);                        // 'P2' -> 'p2'

  // ------------------------------------------------------------------ figure 1: the graph G (SI Figure S10)
  // The strips are drawn as boxes of the graph view (state.boxes), so that the placement of the labels of graph.js
  // avoids them; weight labels and tags are placed by graph.js (largest angular gap, collision checks).
  const U = 58;
  const svgG = document.getElementById('svg-g');
  // The boxes of the strips are the rectangles of the SI figure (\graphRc). graph.js draws a box around a set of
  // vertices with a margin, so each rectangle is obtained from two hidden anchor points near its corners; graph.js
  // then treats the box as an obstacle for the labels.
  // The anchors lie 24 px outside each corner (negative margin), so that the obstacle disc that graph.js keeps around
  // every vertex, of radius r + 7 = 24 px, does not reach into the box.
  const BOX_MARGIN = -17 - 24, INSET = (BOX_MARGIN + 17) / U;
  // the rectangles of \graphRc, except that the box of G_1 is 0.16 taller at the top and at the bottom, to leave room
  // for the weight labels of v_2 and v_3 inside it
  const BOXES = E.boxes.map((b, i) => (i === 0 ? [b[0], b[1] - 0.16, b[2], b[3] + 0.16] : b));
  const PHANTOMS = BOXES.flatMap(([x0, y0, x1, y1], i) => [{id: 'q' + i + 'a', label: '', x: x0 + INSET, y: y1 - INSET}, {id: 'q' + i + 'b', label: '', x: x1 - INSET, y: y0 + INSET}]);
  const gExtent = [[-0.6, 2.3], [12.1, -3.75]];
  // preferred direction of each weight label (graph.js still moves a label that would touch something): chosen in the
  // largest free angular sector at each vertex that has room inside the strip box, so that every weight sits next to
  // its own vertex. Up for the vertices of the horizontal paths, outwards for the vertices of G_4.
  const G_LABEL_DIR = {1: [0, 0.62], 2: [0, 0.62], 3: [0, -0.62], 4: [0, 0.62], 5: [0, 0.62], 6: [0, 0.62], 7: [0, 0.62], 8: [0, 0.62],
    9: [0, 0.62], 10: [0, 0.62], 11: [-0.62, 0], 12: [0.62, 0], 13: [0.62, 0], 14: [0, 0.62]};
  const classText = {p1: 'extremity in class P1', p2: 'extremity in class P2', p3: 'extremity in class P3', local: 'in S, local set of a selected gadget vertex',
    base: 'in S, baseline solution', forbid: 'not in this boundary variant', in: '', fade: '', cls: 'class of the composition', zero: 'weight zero', hidden: ''};
  const viewG = M.createGraph(svgG, {
    vertices: ids.map((id, i) => ({id, label: 'v_' + (i + 1), x: E.pos[i + 1][0], y: E.pos[i + 1][1], w: G_LABEL_DIR[i + 1]})).concat(PHANTOMS),
    labelAnchors: 'data',
    edges: E.G.edges.map(([a, b]) => [ids[a - 1], ids[b - 1]]),
    unit: U, pad: 0, r: 17, extent: gExtent, classText,
    title: 'The running example: a claw-free graph with 14 vertices and 18 edges, composed of five strips',
    onVertexClick: id => { const el = inputs[ids.indexOf(id)]; if (el) { el.focus(); el.select(); } }
  });
  // on: index of the highlighted strip, or null
  const stripBoxes = on => E.STRIPS.map((s, i) => ({ids: ['q' + i + 'a', 'q' + i + 'b'], label: 'G_' + (i + 1), margin: BOX_MARGIN,
    kind: on === null || on === undefined ? 'strip' : (i === on ? 'strip-on' : 'strip-off'), labelPos: i === 3 ? 'bottom' : 'top'}));
  const setG = (st, on) => {
    const classes = Object.assign({}, st.classes || {});
    PHANTOMS.forEach(p => { classes[p.id] = 'hidden'; });
    viewG.setState(Object.assign({}, st, {classes, boxes: stripBoxes(on)}));
    // on narrow screens the figure scrolls sideways: bring the highlighted strip into view
    const sc = svgG.parentNode;
    if (sc.scrollWidth > sc.clientWidth + 2) {
      let cx = 0.5;
      if (on !== null && on !== undefined) { const vb = svgG.viewBox.baseVal; cx = (viewG.pos('q' + on + 'a').x + viewG.pos('q' + on + 'b').x) / 2 / vb.width; }
      sc.scrollLeft = Math.max(0, cx * sc.scrollWidth - sc.clientWidth / 2);
    }
  };
  const mapper = (view, id, x0, y0) => { const o = view.pos(id); return {X: x => o.x + (x - x0) * U, Y: y => o.y - (y - y0) * U}; };

  // ------------------------------------------------------------------ figure 2: G* (SI Figure S11(a))
  const GS_POS = {g1_1: [1.2, 0.05], g2_1: [2.6, -0.6], g2_3: [3.62, 0.15], g2_2: [4.62, -0.6], g4_1: [6.0, 0.3],
    g3_1: [7.3, -0.6], g3_3: [8.33, 0.15], g3_2: [9.33, -0.6], g5_1: [10.75, 0.05]};
  const GS_REG = [['P1', 2.2, 1.95], ['P2', 6.0, 2.9], ['P3', 9.8, 2.05]];
  const svgGS = document.getElementById('svg-gs');
  const viewGS = M.createGraph(svgGS, {
    vertices: R.gstar.map(g => ({id: g.name, label: g.name, x: GS_POS[g.name][0], y: GS_POS[g.name][1], })),
    edges: [['g2_1', 'g2_2'], ['g3_1', 'g3_2']], unit: U, pad: 12, r: 17, classText,
    extent: [[0.25, 1.35], [11.85, -1.1]],
    title: 'The replacement graph G*: nine replacement vertices; the vertices in the region of a class are pairwise adjacent'
  });
  R.gstar.forEach(g => { const t = svgGS.querySelector(`.g-vertex[data-id="${g.name}"] text.lab`); writeSupSub(t, 'g', String(g.strip + 1), String(g.j)); });
  const mGS = mapper(viewGS, 'g1_1', 1.2, 0.05);
  const decoGS = sv('g', {class: 'gx'}); svgGS.insertBefore(decoGS, svgGS.firstChild);
  GS_REG.forEach(([c, cx, rx]) => {
    sv('ellipse', {class: 'gx-region ' + pc(c), cx: mGS.X(cx), cy: mGS.Y(0), rx: rx * U, ry: 1.05 * U}, decoGS);
    const t = sv('text', {class: 'gx-cls ' + pc(c), x: mGS.X(cx), y: mGS.Y(1.25)}, decoGS); writeSupSub(t, 'P', null, c.slice(1));
  });

  // ------------------------------------------------------------------ figure 3: H+ (SI Figure S11(b)), TikZ coordinates of \rootRc{-1}
  // (the drawing holds the edges of all the replacement vertices; those of weight zero, and y4 with the weights of
  // the SI, are hidden: the paper has only H+ since version 23)
  const H_POS = {y1: [0, 0], P1: [1.9, 0], x2: [3.8, -1.45], P2: [5.7, 0], x3: [7.6, -1.45], P3: [9.5, 0], y5: [11.4, 0], y4: [5.7, 1.3]};
  // labels of the edges of H+, drawn beside the edge (never on it): the weight on the outer side, the name of the
  // corresponding vertex of G* on the opposite side (only in the step that introduces H+). Unit outer normals, TikZ axes.
  const q = 1.45 / Math.hypot(1.9, 1.45), r = 1.9 / Math.hypot(1.9, 1.45);
  const H_OUT = {g1_1: [0, 1], g2_3: [0, 1], g3_3: [0, 1], g5_1: [0, 1], g4_1: [1, 0],
    g2_1: [-q, -r], g2_2: [q, -r], g3_1: [-q, -r], g3_2: [q, -r]};
  const svgH = document.getElementById('svg-h');
  const viewH = M.createGraph(svgH, {
    vertices: R.hVerts.map(v => ({id: v, label: v[0] + '_' + v.slice(1), x: H_POS[v][0], y: H_POS[v][1]})),
    edges: R.hEdges.map(e => [e.a, e.b]), unit: U, pad: 10, r: 17, classText, extent: [[-0.2, 1.75], [11.6, -1.95]],
    title: 'The root multigraph H+: the classes P1, P2, P3 and the vertices x2, x3, y1, y4, y5 of the gadgets'
  });
  const mH = mapper(viewH, 'y1', 0, 0);
  const labH = sv('g', {class: 'gx'}, svgH);
  function drawHLabels(st) {
    labH.textContent = '';
    R.gstar.forEach((g, k) => {
      if (st.hidden && st.hidden.has(k)) return;
      const [a, b] = g.ends, pa = H_POS[a], pb = H_POS[b];
      const mx = (mH.X(pa[0]) + mH.X(pb[0])) / 2, my = (mH.Y(pa[1]) + mH.Y(pb[1])) / 2;
      const [ox, oy] = H_OUT[g.name];
      // centre of a label of half-size hw x hh at distance 5 px from the edge, on side sgn (+1 outer, -1 inner)
      const at = (hw, hh, sgn) => { const ux = ox * sgn, uy = -oy * sgn, d = 5 + Math.abs(ux) * hw + Math.abs(uy) * hh; return [mx + ux * d, my + uy * d]; };
      const grp = sv('g', {class: 'gx-ew' + (st.sel && st.sel.has(k) ? ' sel' : '') + (g.w === 0 ? ' zero' : '')}, labH);
      if (st.faded && st.faded.has(k)) grp.setAttribute('opacity', '0.45');
      const txt = f(g.w), hw = Math.max(12, 4.5 + 3.8 * txt.length), hh = 10;
      const [wx, wy] = at(hw, hh, 1);
      sv('rect', {x: wx - hw, y: wy - hh, width: 2 * hw, height: 2 * hh, rx: 3}, grp);
      const t = sv('text', {x: wx, y: wy}, grp); t.textContent = txt;
      if (st.names) {
        // horizontal and vertical edges: the name on the inner side; the sides of a triangle: the name on the outer
        // side too, beyond the weight, so that it cannot be read as the name of another edge
        let nx, ny;
        if (ox && oy) { const ux = ox, uy = -oy, e = Math.abs(ux) * (hw + 11) + Math.abs(uy) * (hh + 9) + 2; nx = wx + ux * e; ny = wy + uy * e; }
        else [nx, ny] = at(10, 10, -1);
        const tn = sv('text', {class: 'gx-en', x: nx, y: ny}, grp);
        writeSupSub(tn, 'g', String(g.strip + 1), String(g.j));
      }
    });
  }

  // ------------------------------------------------------------------ figure 4: the doubled graph (SI Figure S13 until 23 December 2026)
  const dPos = (v, c) => { const [x, y] = H_POS[v]; return c === 0 ? [0.9 * x, 1.45 + 0.72 * y] : [0.9 * x, -1.45 - 0.72 * y]; };
  const svgD = document.getElementById('svg-d');
  const dEdges = [];
  R.hEdges.forEach(e => [0, 1].forEach(c => dEdges.push([e.a + '#' + c, e.b + '#' + c])));
  R.hVerts.forEach(v => dEdges.push([v + '#0', v + '#1']));
  const viewD = M.createGraph(svgD, {
    vertices: R.hVerts.flatMap(v => [0, 1].map(c => ({id: v + '#' + c, label: v[0] + '_' + v.slice(1), x: dPos(v, c)[0], y: dPos(v, c)[1]}))),
    edges: dEdges, unit: U, pad: 12, r: 16, classText, extent: [[-1.2, 2.5], [10.3, -2.5]],
    title: 'The doubled graph: two copies of the root graph joined by twin edges'
  });
  const mD = mapper(viewD, 'y1#0', 0, 1.45);
  [['0', 1.45], ['1', -1.45]].forEach(([c, y]) => { const t = sv('text', {class: 'gx-copy', x: mD.X(-0.55), y: mD.Y(y)}, svgD); writeSupSub(t, 'H', c, ''); t.querySelector('.sub').remove(); const s = t.querySelector('.sup'); s.setAttribute('dx', '0'); s.setAttribute('dy', '-0.5em'); });

  // ------------------------------------------------------------------ figure helpers
  const blocks = {g: 'blk-g', gs: 'blk-gs', h: 'blk-h', d: 'blk-d'};
  const showBlocks = list => Object.entries(blocks).forEach(([k, id]) => { document.getElementById(id).hidden = !list.includes(k); });
  const legendEl = document.getElementById('legend');
  const LG = {
    p1: ['sw p1', 'extremity in \\(P_1\\)'], p2: ['sw p2', 'extremity in \\(P_2\\)'], p3: ['sw p3', 'extremity in \\(P_3\\)'],
    ep: ['ln p2', 'edge between two extremities of a class'], ring: ['sw ring', 'selected'], forbid: ['sw zero', 'dashed: removed in this variant'],
    local: ['sw local', 'in \\(S\\): local set \\(S_i\\) of a selected gadget vertex'], base: ['sw base', 'in \\(S\\): baseline solution'],
    zero: ['sw zero', 'replacement vertex of weight zero'], ezero: ['ln zero', 'edge of weight zero'], sel: ['ln sel', 'edge of the matching'],
    card: ['ln lcard', 'a matching of maximum cardinality'], twin: ['ln zero', 'twin edge (weight 0)'], cls: ['sw', 'thick border: a class of the composition'],
    base0: ['sw base', 'baseline solution of a strip (no gadget vertex selected)']
  };
  const setLegend = keys => {
    legendEl.innerHTML = keys.map(k => { const d = LG[k]; return `<span class="lg"><i class="${d[0]}" aria-hidden="true"></i><span>${d[1]}</span></span>`; }).join('');
    M.math(legendEl);
  };
  const extremityClasses = (extra = {}) => {
    const c = {};
    Object.entries(clsOfVertex).forEach(([v, k]) => { c[ids[v - 1]] = pc(k); });
    return Object.assign(c, extra);
  };
  const classEdges = () => { const e = {}; E.G.classEdges.forEach(([a, b]) => { e[ids[a - 1] + '|' + ids[b - 1]] = pc(clsOfVertex[a]); }); return e; };
  const hClasses = (hiddenVerts = new Set(), fadedVerts = new Set()) => {
    const c = {};
    R.hVerts.forEach(v => { c[v] = (v[0] === 'P' ? pc(v) + ' cls' : '') + (hiddenVerts.has(v) ? ' hidden' : '') + (fadedVerts.has(v) ? ' fade' : ''); });
    return c;
  };
  // the root multigraph in one of three modes: 'H' (all edges), 'transition' (zero edges dashed and faded), 'Hplus'
  // (zero edges hidden: the multigraph H+ of the paper). The steps use only 'Hplus'; the other two modes are kept
  // for the drawing code and are not shown, since the paper has no multigraph H since version 23
  function setH(mode, sel = [], card = [], names = false) {
    const selS = new Set(sel), cardS = new Set(card), zero = new Set(R.zeroVerts), edges = {};
    const isolated = new Set(R.hVerts.filter(v => !R.hPlusVerts.includes(v)));
    R.gstar.forEach((g, k) => {
      const key = g.ends[0] + '|' + g.ends[1];
      if (zero.has(k)) edges[key] = mode === 'Hplus' ? 'hidden' : (mode === 'transition' ? 'zero fade' : 'zero');
      else if (selS.has(k)) edges[key] = 'sel';
      else if (cardS.has(k)) edges[key] = 'card';
    });
    const hidden = mode === 'Hplus' ? isolated : new Set(), faded = mode === 'transition' ? isolated : new Set();
    viewH.setState({classes: hClasses(hidden, faded), edges});
    drawHLabels({names, sel: selS, hidden: mode === 'Hplus' ? zero : new Set(), faded: mode === 'transition' ? zero : new Set()});
    document.getElementById('cap-h').innerHTML = mode === 'H' ? '<b>The root multigraph \\(H\\)</b>: one edge for each vertex of \\(G^*\\), labelled by ' + (names ? 'it and by its weight' : 'its weight')
      : (mode === 'transition' ? '<b>From \\(H\\) to \\(H^+\\)</b>: the edges of weight zero (dashed) and the vertices that become isolated are deleted'
        : '<b>The root multigraph \\(H^+\\)</b>: one edge for each vertex of \\(G^+\\), labelled by ' + (names ? 'it and by its weight' : 'its weight'));
    M.math(document.getElementById('cap-h'));
  }
  function setGS(rings = [], fadeZero = false) {
    const c = {};
    R.gstar.forEach((g, k) => { c[g.name] = (g.w === 0 ? 'zero' + (fadeZero ? ' fade' : '') : ''); });
    viewGS.setState({classes: c, rings: rings.map(k => R.gstar[k].name)});
  }

  // ------------------------------------------------------------------ the steps
  const stripTex = si => `G_{${si + 1}}`;
  const variantTex = (si, v) => v.tex.replace(/G_\{i\}/g, stripTex(si));
  // lists of optimal solutions: at most three are listed; with many ties (e.g. all weights zero) only one and the count
  const manyTeX = (L, F, noun) => (L.length <= 3 ? L.map(F).join('\\text{ or }') : `${F(L[0])}\\text{, one of ${L.length} optimal ${noun}}`);
  const setsList = sets => (sets.length <= 3 ? sets.map(s => T(setT(s))).join(' or ') : `${T(setT(sets[0]))}, one of ${sets.length} optimal sets`);

  const steps = [
    {title: 'The graph G and its five strips', ref: 'SI Section S2.1, Figure S10', show() {
      showBlocks(['g']);
      setG({classes: extremityClasses(), edges: classEdges()});
      setLegend(['p1', 'p2', 'p3', 'ep']);
      const exts = E.STRIPS.map((s, i) => `\\(${stripTex(i)}\\): ${s.ext.map((A, j) => `\\(A_${j + 1}=${setT(A)}\\in ${hT(s.cls[j])}\\)`).join(', ')}`).join('; ');
      return `<p>The running example \\(G\\) has \\(n=${R.n}\\) vertices and \\(m=${R.m}\\) edges. ${R.claw === null ? 'It is claw-free <span class="live-tag">checked in your browser</span>.' : '<strong>It is not claw-free.</strong>'} The number next to each vertex is its weight; change it in the panel on the left and every weight-dependent step is recomputed.</p>
        <p>\\(G\\) is the <em>composition</em> of five strips \\(G_1,\\dots,G_5\\) (boxes). A strip is a graph with one or two extremities, which are non-empty cliques; the extremities are coloured by their class of the partition \\(\\mathcal P=\\{P_1,P_2,P_3\\}\\). ${exts}.</p>
        <p class="how"><span class="pre-tag">Precomputed</span> This is the strip decomposition of the Supplementary Information, not computed in the browser. It is structural, so it does not depend on the weights. In the paper it is computed by the algorithm of Nobili and Sassano (Proposition 5.1), which is used as a black box; the strips of this example are chosen by hand and are not claimed to be its output.</p>`;
    }},
    {title: 'Composition: extremities of a class form a clique', ref: 'Section 5.1 (FOS14, Definition 2.3)', show() {
      showBlocks(['g']);
      const fe = {}; E.STRIPS.forEach(s => s.edges.forEach(([a, b]) => { fe[ids[a - 1] + '|' + ids[b - 1]] = 'fade'; }));
      const cls = extremityClasses(); Object.keys(cls).forEach(k => { cls[k] += ' cls'; });
      setG({classes: cls, edges: Object.assign(fe, classEdges()), fadeOthers: true});
      setLegend(['p1', 'p2', 'p3', 'ep']);
      const cl = E.CLASSES.map(c => `\\(${hT(c)}\\): \\(${setT(Object.keys(clsOfVertex).filter(v => clsOfVertex[v] === c).map(Number))}\\)`).join(', ');
      return `<p>In the composition, two vertices are adjacent if and only if they are adjacent in some strip, or they belong to two different extremities of the same class. Hence the union of the extremities of each class is a clique of \\(G\\): ${cl}.</p>
        <p>These are the ${E.G.classEdges.length} coloured edges; the other ${E.G.stripEdges.length} edges (grey) are edges of the strips. Both extremities of \\(G_4\\) are in \\(P_2\\), so \\(v_{11}\\) and \\(v_{13}\\) are adjacent in \\(G\\), although they are not adjacent in the strip \\(G_4\\).</p>
        <p class="how"><span class="pre-tag">Structural</span> fixed by the decomposition; the weights play no role here.</p>`;
    }},
    ...E.STRIPS.map((s, si) => stripStep(si)),
    {title: 'Baselines and replacement weights', ref: 'Section 5.1, Proposition 5.1(ii); SI Table S4', show() {
      showBlocks(['g']);
      const base = R.strips.flatMap(g => g.base[0]);
      const cls = {}; base.forEach(v => { cls[ids[v - 1]] = 'base'; });
      setG({classes: cls, rings: base.map(v => ids[v - 1])});
      setLegend(['base0', 'ring']);
      const rows = R.strips.map((g, si) => {
        const v = lab => { const x = g.variants.find(y => y.label === lab); return x ? f(x.val) : '–'; };
        const ws = [0, 1, 2].map(j => (g.gv[j] ? f(g.gv[j].w) : '–'));
        return `<tr><td>\\(${stripTex(si)}\\)</td><td>\\(${[...new Set(E.STRIPS[si].cls)].map(hT).join(',')}\\)</td><td class="num">${g.kase === 'ii' ? '–' : v('G')}</td><td class="num">${v('G\\A1')}</td><td class="num">${v('G\\A2')}</td><td class="num"><b>${f(g.delta)}</b></td><td class="num">${ws[0]}</td><td class="num">${ws[1]}</td><td class="num">${ws[2]}</td></tr>`;
      }).join('');
      const nonneg = R.checks.find(c => c.id === 'nonneg').ok;
      return `<div class="table-scroll"><table><thead><tr><th>strip</th><th>classes</th><th class="num">\\(\\alpha_w(G_i)\\)</th><th class="num">\\(\\setminus A_1\\)</th><th class="num">\\(\\setminus A_2\\)</th><th class="num">\\(\\delta_i\\)</th><th class="num">\\(w^*(g^i_1)\\)</th><th class="num">\\(w^*(g^i_2)\\)</th><th class="num">\\(w^*(g^i_3)\\)</th></tr></thead><tbody>${rows}</tbody></table></div>
        <p>The baselines sum to \\(\\sum_i\\delta_i=${R.deltas.map(f).join('+')}=\\mathbf{${f(R.sumDelta)}}\\). If no gadget vertex is selected, every strip contributes its baseline solution, which uses no extremity; these solutions are pairwise non-adjacent, and together they form the stable set \\(${setT(base.sort((a, b) => a - b))}\\) of weight ${f(R.sumDelta)} (ringed).</p>
        <p>By Proposition 5.1(ii), \\(\\delta_i\\) is the maximum weight of a stable set of \\(G\\) in \\(V(G_i)\\setminus U_i\\), where \\(U_i\\) is the union of the extremities of \\(G_i\\), and \\(\\delta_i+w^*(g)\\) is the maximum weight of a stable set in \\(V(G_i)\\setminus U_i(g)\\), where \\(U_i(g)\\subseteq U_i\\) is empty or one extremity. The empty set is a stable set, so \\(\\delta_i\\ge0\\) and \\(w^*\\ge0\\), even for negative vertex weights: ${nonneg ? '<span class="live-tag">checked in your browser</span>' : '<strong>check failed</strong>'}.</p>`;
    }},
    {title: 'Gadgets: the replacement graph G*', titleHTML: 'Gadgets: the replacement graph \\(G^*\\)', ref: 'Section 5.1, Proposition 5.1(i); SI Figure S11(a)', show() {
      showBlocks(['g', 'gs']);
      setG({classes: extremityClasses(), edges: classEdges()});
      setGS();
      setLegend(['p1', 'p2', 'p3', 'zero']);
      const gl = R.strips.map((g, si) => `\\(${stripTex(si)}\\) by ${g.gv.length === 1 ? `\\(K_1=\\{${gTn(si + 1, 1)}\\}\\)` : `\\(K_3=\\{${gTn(si + 1, 1)},${gTn(si + 1, 2)},${gTn(si + 1, 3)}\\}\\)`}`).join(', ');
      return `<p>Each strip is replaced by a gadget, a clique of \\(G^*\\): ${gl}. Each replacement vertex belongs to one or two classes. The vertex of a gadget \\(K_1\\) belongs to the class of the extremities of its strip; in a gadget \\(K_3\\), \\(g^i_1\\) belongs to the class of \\(A_1\\), \\(g^i_2\\) to the class of \\(A_2\\), and \\(g^i_3\\) to both. Hence \\(U_i(g^i_1)=A_2\\), \\(U_i(g^i_2)=A_1\\), and \\(U_i(g)=\\emptyset\\) in every other case: \\(\\delta_i+w^*(g)\\) is the value of the strip when it may use the extremities in the classes to which \\(g\\) belongs.</p>
        <p>Two replacement vertices are adjacent in \\(G^*\\) if and only if they lie in the same gadget or belong to a common class: the vertices of each class are pairwise adjacent (regions), and each gadget \\(K_3\\) adds the clique \\(\\{g^i_1,g^i_2\\}\\). These cliques cover all the edges, and every vertex lies in at most two of them: \\(G^*\\) is a line graph (FOS14, Lemma 2.1 and Corollary 2.9). The weights are \\(${R.gstar.map((g, k) => `w^*(${gT(k)})=${f(g.w)}`).join(',\\ ')}\\); ${R.zeroVerts.length ? `\\(${gsetT(R.zeroVerts)}\\) ${R.zeroVerts.length > 1 ? 'have' : 'has'} weight zero (dashed).` : 'no vertex has weight zero.'}</p>`;
    }},
    {title: 'Discard the weight-zero vertices: G+ and its root multigraph H+', titleHTML: 'Discard the weight-zero vertices: \\(G^+\\) and its root multigraph \\(H^+\\)', ref: 'Section 5.1; SI Figure S11', show() {
      showBlocks(['gs', 'h']);
      setGS([], true); setH('Hplus', [], [], true);
      setLegend(['cls', 'zero']);
      const ok = R.checks.find(c => c.id === 'lemma16').ok, lineOk = R.checks.find(c => c.id === 'line').ok;
      return `<p>The replacement weights are nonnegative, so \\(G^+\\), the subgraph of \\(G^*\\) induced by the replacement vertices of positive weight, is obtained by deleting the vertices of weight zero${R.zeroVerts.length ? `, here \\(${gsetT(R.zeroVerts)}\\) (dashed)` : ' (there are none here)'}. Deleting them from a stable set does not change its weight, so every maximum-weight stable set of \\(G^+\\) is one of \\(G^*\\): \\(\\alpha_{w^*}(G^+)=${f(R.alphaPlus)}=\\alpha_{w^*}(G^*)\\) ${ok ? '<span class="live-tag">checked</span>' : '<strong>(check failed)</strong>'}.</p>
        <p>The root multigraph \\(H^+\\) of \\(G^+\\) has one vertex for each class (\\(P_1,P_2,P_3\\), thick border), one vertex for each gadget (\\(x_2,x_3\\) for the gadgets \\(K_3\\), \\(y_1,y_4,y_5\\) for the gadgets \\(K_1\\)) and one edge for each vertex \\(g\\) of \\(G^+\\): it joins the two classes of \\(g\\), or its only class and its gadget. The vertices without an incident edge are deleted${R.hPlusVerts.length < R.hVerts.length ? `, here \\(${R.hVerts.filter(v => !R.hPlusVerts.includes(v)).map(hT).join(', ')}\\)` : ''}, so \\(H^+\\) has ${R.hPlusVerts.length} vertices and ${R.hPlusEdges.length} edges. A gadget \\(K_1\\) becomes a pendant edge at its class; a gadget \\(K_3\\) becomes a triangle on its two classes and its gadget vertex, where \\(g^i_3\\) joins the two classes.</p>
        <p>Every edge of \\(H^+\\) carries the weight of its vertex of \\(G^+\\), and two vertices of \\(G^+\\) are adjacent if and only if the two edges share an end vertex ${lineOk ? '<span class="live-tag">checked</span>' : '<strong>(check failed)</strong>'}. Hence the stable sets of \\(G^+\\) are the matchings of \\(H^+\\): ${R.stableGplusCount} stable sets, ${R.matchingHPlusCount} matchings, the empty set included. This is the construction of FOS14 (Corollary 2.9), applied to \\(G^+\\).</p>
        <p class="how"><span class="pre-tag">Structural</span> the shape of \\(G^*\\) depends only on the strips; the weights \\(w^*\\), and with them the vertices of weight zero, are recomputed.</p>`;
    }},
    {title: 'A maximum-weight matching of H+', titleHTML: 'A maximum-weight matching of \\(H^+\\)', ref: 'Proposition 5.1(iv); SI Section S2.1', show() {
      const Mh = R.optMatchingsHPlus[0];
      showBlocks(['gs', 'h']);
      setGS(Mh, true); setH('Hplus', Mh);
      setLegend(['sel', 'ring']);
      const ok = R.checks.find(c => c.id === 'identity').ok;
      return `<p>A maximum-weight matching of \\(H^+\\) is \\(${msetT(Mh)}\\), of weight \\(${Mh.map(k => f(R.gstar[k].w)).join('+') || '0'}=\\mathbf{${f(R.maxMatchingHPlus)}}\\)${R.optMatchingsHPlus.length > 1 ? ` (one of ${R.optMatchingsHPlus.length} matchings of this weight)` : ' (the only one)'}. It is the stable set \\(${gsetT(Mh)}\\) of \\(G^+\\) (ringed), so \\(\\alpha_{w^*}(G^*)=\\alpha_{w^*}(G^+)=${f(R.alphaPlus)}\\).</p>
        <p>The composition identity of Proposition 5.1(iv) gives
        \\[\\alpha_w(G)=\\sum_i\\delta_i+\\alpha_{w^*}(G^*)=${f(R.sumDelta)}+${f(R.alphaWstar)}=${f(R.sumDelta + R.alphaWstar)}.\\]
        <span class="live-tag">Checked in your browser</span> the maximum weight over all ${R.allStableCount} stable sets of \\(G\\) is ${f(R.alphaW)}${ok ? ', the same value.' : ': <strong>the identity fails</strong>.'}</p>
        <p class="how">How this page finds the matching: by enumerating all ${R.matchingHPlusCount} matchings of \\(H^+\\). The paper uses the weighted matching algorithm of Galil, Micali and Gabow (Section 5.3).</p>`;
    }},
    {title: 'Reconstruction of a maximum-weight stable set of G', titleHTML: 'Reconstruction of a maximum-weight stable set of \\(G\\)', ref: 'Proposition 5.1(iv), FOS14 Lemma 2.8; SI Figure S12', show() {
      showBlocks(['h', 'g']);
      setH('Hplus', R.splus);
      const cls = {}, tags = {};
      R.strips.forEach((g, si) => {
        const sel = R.selected.has(si);
        R.local[si].forEach(v => { cls[ids[v - 1]] = sel ? 'local' : 'base'; });
        
      });
      setG({classes: cls, rings: R.S.map(v => ids[v - 1]), tags});
      setLegend(['sel', 'local', 'base']);
      const rows = R.strips.map((g, si) => {
        const sel = R.selected.has(si), k = R.selected.get(si);
        return `<tr><td>\\(${stripTex(si)}\\)</td><td>${sel ? `\\(${gT(k)}\\)` : 'none'}</td><td>\\(${sel ? 'S_' + (si + 1) + '=' : ''}${setT(R.local[si])}\\)${sel ? '' : ' <span class="muted">baseline</span>'}</td><td class="num">${sel ? `${f(g.delta)}+${f(R.gstar[k].w)}` : f(g.delta)}</td></tr>`;
      }).join('');
      const ok = R.checks.find(c => c.id === 'recon').ok;
      return `<p>A maximum-weight stable set of \\(G^+\\) is \\(S^+=${gsetT(R.splus)}\\), the matching \\(${msetT(R.splus)}\\) of \\(H^+\\)${R.optPlus.length > 1 ? ` (one of ${R.optPlus.length})` : ''}. The reconstruction of FOS14 (Lemma 2.8) replaces each selected gadget vertex by an optimal stable set of its configuration, and every other strip by a baseline solution:</p>
        <table><thead><tr><th>strip</th><th>selected</th><th>inserted stable set</th><th class="num">weight</th></tr></thead><tbody>${rows}</tbody></table>
        <p>The result is \\(S=${setT(R.S)}\\), of weight ${f(R.weightS)} \\(=\\sum_i\\delta_i+w^*(S^+)\\). ${ok ? `<span class="live-tag">Checked in your browser</span> \\(S\\) is stable in \\(G\\) and its weight is \\(\\alpha_w(G)=${f(R.alphaW)}\\), the maximum over all ${R.allStableCount} stable sets.` : '<strong>Check failed.</strong>'}</p>`;
    }},
    {title: 'Cardinality of recombination matchings: every matching of H+ has at most α(G) edges', titleHTML: 'Cardinality of recombination matchings: at most \\(\\alpha(G)\\) edges', ref: 'Corollary 5.3; SI Section S2.2', show() {
      showBlocks(['h', 'g']);
      // a matching of maximum cardinality of H+, chosen with as few edges as possible in common with the optimal one
      const inSp = new Set(R.splus), overlap = M => M.filter(k => inSp.has(k)).length;
      const card = R.maxCardHPlusAll.reduce((b, M) => (overlap(M) < overlap(b) ? M : b), R.maxCardHPlusAll[0]);
      setH('Hplus', R.splus, card);
      const cls = {}, rings = {};
      R.strips.forEach((g, si) => { const sel = R.selected.has(si); R.local[si].forEach(v => { cls[ids[v - 1]] = sel ? 'local' : 'base'; rings[ids[v - 1]] = 'sel'; }); });
      setG({classes: cls, rings});
      setLegend(['sel', 'card', 'local', 'base']);
      const unitRows = R.strips.map((g, si) => {
        const k = card.find(x => R.gstar[x].strip === si), d = R.unitDeltas[si];
        return `<tr><td>\\(${stripTex(si)}\\)</td><td class="num">${d}</td><td>${k === undefined ? 'none' : `\\(${gT(k)}\\)`}</td><td class="num">${k === undefined ? '' : R.gstar[k].unitW}</td><td class="num">${d + (k === undefined ? 0 : R.gstar[k].unitW)}</td></tr>`;
      }).join('');
      const sizes = [...new Set(R.optPlus.map(s => s.length))].sort();
      const a = R.splus.length, b = R.S.length, c = R.alpha;
      const ok = R.checks.find(x => x.id === 'unit').ok && R.checks.find(x => x.id === 'cor5_3').ok && R.checks.find(x => x.id === 'reconall').ok;
      return `<p>By Corollary 5.3, every matching of \\(H^+\\), optimal or not, has at most \\(\\alpha(G)=${c}\\) edges. The gadgets and the graph \\(G^*\\) do not depend on the vertex weights, so the proof applies Proposition 5.1 with all the vertex weights equal to one. Let \\(\\bar\\delta_i\\) and \\(\\bar w^*\\) be the baselines and the replacement weights obtained in this way. The maximum weight of a stable set of \\(G\\) is then \\(\\alpha(G)\\), and a matching of \\(H^+\\) is a stable set \\(S^+\\) of \\(G^*\\), so the composition identity gives \\[\\alpha(G)\\;\\ge\\;\\sum_i\\bar\\delta_i+\\sum_{g\\in S^+}\\bar w^*(g).\\] For every \\(g\\in S^+\\) of a strip \\(G_i\\), \\(w^*(g)>0\\) implies \\(\\bar\\delta_i+\\bar w^*(g)\\ge1\\) (Proposition 5.1(ii)). Since \\(S^+\\) has at most one vertex in each gadget, the right-hand side is at least \\(|S^+|\\).</p>
        <p>Here the maximum-weight matchings have ${sizes.join(' or ')} edge${sizes.length === 1 && sizes[0] === 1 ? '' : 's'}, and the largest matchings of \\(H^+\\) have ${R.maxCardHPlus}, such as \\(${msetT(card)}\\) (dashed${overlap(card) ? '; an edge in both matchings is drawn as an edge of the optimal one' : ''}). For this matching, the values with unit weights are:</p>
        <table><thead><tr><th>strip</th><th class="num">\\(\\bar\\delta_i\\)</th><th>edge \\(g\\)</th><th class="num">\\(\\bar w^*(g)\\)</th><th class="num">sum</th></tr></thead><tbody>${unitRows}</tbody></table>
        <p>The total is ${R.unitValue(card)}, so that \\(${card.length}\\le ${R.unitValue(card)}\\le\\alpha(G)=${c}\\).</p>
        <p>For the reconstruction of the previous step, \\[|S^+|=${a}\\;\\le\\;|S|=${b}\\;\\le\\;\\alpha(G)=${c}.\\]
        ${a < b && b < c ? 'Both inequalities are strict here: the baseline solutions add vertices that correspond to no vertex of \\(S^+\\), and a maximum-weight stable set need not have maximum cardinality.' : ''} By the count of Section 5.3, the algorithm of Galil, Micali and Gabow performs as many augmentations as the cardinality of the matching it returns, so here ${a} augmentation${a === 1 ? '' : 's'}.</p>
        <p>${ok ? `<span class="live-tag">Checked in your browser</span> these inequalities for all ${R.unitMatchings} matchings of \\(H^+\\), and the reconstruction for all ${R.optPlus.length} maximum-weight stable set${R.optPlus.length > 1 ? 's' : ''} of \\(G^+\\) and all ${R.lemmaCombos} choice${R.lemmaCombos === 1 ? '' : 's'} of optimal local sets.` : '<strong>Check failed.</strong>'}</p>`;
    }},
    {title: 'Reduction to perfect matching', ref: 'Corollary 5.5, Section 5.4 (DP14, Section 1); SI Section S2.3 and Figure S13 until 23 December 2026', show() {
      showBlocks(['d']);
      const inPlus = new Set(R.hPlusVerts), plusE = new Set(R.plus), selE = new Set(R.splus), twins = new Set(R.double.twinsUsed);
      const cls = {}, edges = {};
      R.hVerts.forEach(v => [0, 1].forEach(c => { cls[v + '#' + c] = (v[0] === 'P' ? pc(v) + ' cls' : '') + (inPlus.has(v) ? '' : ' hidden'); }));
      R.gstar.forEach((g, k) => [0, 1].forEach(c => { edges[g.ends[0] + '#' + c + '|' + g.ends[1] + '#' + c] = !plusE.has(k) ? 'hidden' : (selE.has(k) ? 'sel' : ''); }));
      R.hVerts.forEach(v => { edges[v + '#0|' + v + '#1'] = !inPlus.has(v) ? 'hidden' : (twins.has(v) ? 'twinsel' : 'twin'); });
      Object.keys(edges).forEach(k => { if (!edges[k]) delete edges[k]; });
      viewD.setState({classes: cls, edges});
      setLegend(['sel', 'twin']);
      const nH = R.hPlusVerts.length, mHb = R.hBarEdges.length, ok = R.checks.find(c => c.id === 'double').ok;
      return `<p>For the matching step, Theorem 5.4 removes the parallel edges of \\(H^+\\), keeping a heaviest one for each pair of end vertices; ${R.hBarSimple ? 'here \\(H^+\\) is simple, so \\(\\bar H=H^+\\)' : `here this leaves ${mHb} of the ${R.hPlusEdges.length} edges`}. By Corollary 5.5, the rest of the algorithm is quadratic: what remains is one maximum-weight matching in a simple graph of linear size.</p>
        <p>For integer weights, Section 5.4 computes it with a maximum-weight <em>perfect</em> matching algorithm (Duan, Pettie and Su), through the standard reduction that it cites (Duan and Pettie 2014, Section 1), shown here on the graph \\(\\bar H^{\\times2}\\): two copies \\(H^0,H^1\\) of \\(\\bar H\\), with a twin edge of weight zero between the two copies of each vertex. It has \\(2\\cdot${nH}=${2 * nH}\\) vertices and \\(2\\cdot${mHb}+${nH}=${2 * mHb + nH}\\) edges.</p>
        <p>The matching \\(${msetT(R.splus)}\\), taken in both copies, is completed by the twin edges of ${R.double.twinsUsed.length ? `\\(${R.double.twinsUsed.map(hT).join(', ')}\\)` : 'no vertex'} to a perfect matching of weight \\(2\\cdot${f(R.alphaPlus)}=${f(2 * R.alphaPlus)}\\). ${ok ? `<span class="live-tag">Checked in your browser</span> the maximum weight of a perfect matching of \\(\\bar H^{\\times2}\\), by enumeration, is ${f(R.double.val)}.` : `<strong>Check failed</strong>: the maximum perfect matching has weight ${f(R.double.val)}.`}</p>
        <p class="how">The paper cites this reduction for integer weights; until 23 December 2026 the Supplementary Information illustrated it (Section S2.3, Figure S13). The identity between the two optima holds for any real weights.</p>`;
    }}
  ];

  function stripStep(si) {
    const s = E.STRIPS[si];
    const titles = {i: 'one extremity', ii: 'two extremities in the same class', iii: 'two extremities in different classes'};
    return {
      title: `Strip G${si + 1}: ${titles[s.kase]}`,
      titleHTML: `Strip \\(${stripTex(si)}\\): ${titles[s.kase]}`,
      ref: `Section 5.1, Proposition 5.1(i)-(iii) (formulas of FOS14, Section 2.1); SI Table S4`,
      show() {
        const g = R.strips[si];
        if (shownVariant[si] === undefined || shownVariant[si] >= g.variants.length) shownVariant[si] = g.variants.length - (g.kase === 'i' ? 1 : 1);
        const vi = shownVariant[si], v = g.variants[vi];
        showBlocks(['g']);
        const inStrip = new Set(s.verts), forbid = new Set(v.forbid), cls = {}, tags = {};
        s.verts.forEach(x => { cls[ids[x - 1]] = (clsOfVertex[x] ? pc(clsOfVertex[x]) : 'in') + (forbid.has(x) ? ' forbid' : ''); });
        const edges = {};
        if (s.kase === 'ii') edges['v11|v13'] = 'zero';
        setG({classes: cls, rings: v.sets[0].map(x => ids[x - 1]), tags, edges, fadeOthers: true}, si);
        setLegend([pc(s.cls[0]), ...(s.cls[1] && s.cls[1] !== s.cls[0] ? [pc(s.cls[1])] : []), 'ring', 'forbid']);
        const rows = g.variants.map((x, k) => {
          const isBase = k === g.variants.length - 1;
          return `<tr${k === vi ? ' class="shown"' : ''}><td>\\(${variantTex(si, x)}\\)${isBase ? ' \\(=\\delta_' + (si + 1) + '\\)' : ''}</td><td class="num"><b>${f(x.val)}</b></td><td>${setsList(x.sets)}</td><td><button type="button" class="row-btn" data-strip="${si}" data-var="${k}" aria-pressed="${k === vi}">show</button></td></tr>`;
        }).join('');
        const vals = Object.fromEntries(g.variants.map(x => [x.label, x.val]));
        const d = f(g.delta), di = `\\delta_${si + 1}`;
        let formulas;
        if (g.kase === 'i') formulas = `\\[${di}=\\alpha_w(${stripTex(si)}\\setminus A_1)=${d},\\qquad w^*(${gTn(si + 1, 1)})=\\alpha_w(${stripTex(si)})-${di}=${f(vals.G)}-${d}=${f(g.gv[0].w)}.\\]`;
        else if (g.kase === 'ii') formulas = `\\[${di}=\\alpha_w\\bigl(${stripTex(si)}\\setminus(A_1\\cup A_2)\\bigr)=${d},\\]\\[w^*(${gTn(si + 1, 1)})=\\max\\{${f(vals['G\\A1'])},${f(vals['G\\A2'])},${f(vals['G\\(A1^A2)'])}\\}-${d}=${f(g.gv[0].w)}.\\]`;
        else formulas = `\\[${di}=\\alpha_w\\bigl(${stripTex(si)}\\setminus(A_1\\cup A_2)\\bigr)=${d},\\]\\[w^*(${gTn(si + 1, 1)})=\\alpha_w(${stripTex(si)}\\setminus A_2)-${di}=${f(vals['G\\A2'])}-${d}=${f(g.gv[0].w)},\\]\\[w^*(${gTn(si + 1, 2)})=\\alpha_w(${stripTex(si)}\\setminus A_1)-${di}=${f(vals['G\\A1'])}-${d}=${f(g.gv[1].w)},\\]\\[w^*(${gTn(si + 1, 3)})=\\alpha_w(${stripTex(si)})-${di}=${f(vals.G)}-${d}=${f(g.gv[2].w)}.\\]`;
        const intro = {
          i: () => `\\(${stripTex(si)}\\) has the single extremity \\(A_1=${setT(s.ext[0])}\\) in \\(${hT(s.cls[0])}\\). It is replaced by a gadget \\(K_1=\\{${gTn(si + 1, 1)}\\}\\): selecting \\(${gTn(si + 1, 1)}\\) allows the stable set of the strip to use \\(A_1\\).${s.verts.length === s.ext[0].length ? ` No vertex lies outside the extremity, so the baseline is the empty set.` : ''}`,
          ii: () => `\\(${stripTex(si)}\\) has the extremities \\(A_1=${setT(s.ext[0])}\\) and \\(A_2=${setT(s.ext[1])}\\), both in \\(${hT(s.cls[0])}\\), so \\(v_{11}v_{13}\\) is an edge of \\(G\\) (dashed) but not of the strip. Each boundary variant omits \\(A_1\\) or \\(A_2\\), hence contains no such edge. The strip is replaced by a gadget \\(K_1=\\{${gTn(si + 1, 1)}\\}\\). The value \\(\\alpha_w(${stripTex(si)})\\) is not used.`,
          iii: () => `\\(${stripTex(si)}\\) has the extremities \\(A_1=${setT(s.ext[0])}\\in ${hT(s.cls[0])}\\) and \\(A_2=${setT(s.ext[1])}\\in ${hT(s.cls[1])}\\). It is replaced by a gadget \\(K_3\\): \\(${gTn(si + 1, 1)}\\) belongs to the class of \\(A_1\\) and allows the strip to use \\(A_1\\) only, \\(${gTn(si + 1, 2)}\\) belongs to the class of \\(A_2\\) and allows \\(A_2\\) only, \\(${gTn(si + 1, 3)}\\) belongs to both classes and allows both.`
        }[g.kase]();
        return `<p>${intro}</p>
          <table><thead><tr><th>boundary variant</th><th class="num">optimum</th><th>optimal stable sets</th><th></th></tr></thead><tbody>${rows}</tbody></table>
          <div class="formula-box">${formulas}</div>
          <p class="how">Shown on the figure: the optimal set of \\(${variantTex(si, v)}\\) (ringed); removed vertices dashed. How this page solves the variants: by enumerating the ${s.sets.length} stable sets of the strip, empty set included. The paper solves each variant with Theorem 4.6 (stability number at most three) or with the algorithm for claw-free and net-free graphs of Nobili and Sassano.</p>`;
      }
    };
  }

  // the "show" buttons of the boundary variants
  document.getElementById('explain').addEventListener('click', e => {
    const b = e.target.closest('button.row-btn'); if (!b) return;
    shownVariant[+b.dataset.strip] = +b.dataset.var;
    player.refresh();
    const nb = document.querySelector(`#explain button.row-btn[data-strip="${b.dataset.strip}"][data-var="${b.dataset.var}"]`); if (nb) nb.focus();
  });

  // ------------------------------------------------------------------ weight editor
  const box = document.getElementById('weights');
  ids.forEach((id, i) => {
    const lab = document.createElement('label');
    lab.innerHTML = `<span class="vn">${M.tex('v_{' + (i + 1) + '}')}</span>`;
    const inp = document.createElement('input');
    inp.type = 'text'; inp.value = String(E.SI_WEIGHTS[i]); inp.autocomplete = 'off'; inp.spellcheck = false;
    inp.setAttribute('aria-label', 'Weight of vertex v' + (i + 1));
    inp.addEventListener('input', update);
    lab.appendChild(inp); box.appendChild(lab); inputs.push(inp);
  });
  const status = document.getElementById('status');
  function update() {
    const strs = inputs.map(x => x.value);
    const p = E.parseWeights(strs);
    const bad = new Set(p.ok ? [] : p.errors.map(e => e.v - 1));
    inputs.forEach((inp, i) => {
      inp.classList.toggle('invalid', bad.has(i));
      const q = E.parseWeights([inp.value]);
      inp.classList.toggle('changed', !bad.has(i) && q.ok && q.ints[1] / q.scale !== E.SI_WEIGHTS[i]);
      inp.title = bad.has(i) ? p.errors.find(e => e.v - 1 === i).msg : '';
    });
    if (!p.ok) {
      status.className = 'status wait';
      status.textContent = `Enter a number with at most ${E.MAX_DEC} decimals and absolute value at most 10^6 in every field (${p.errors.map(e => 'v' + e.v + ': ' + e.msg).join('; ')}). The figure keeps the last valid weights.`;
      return;
    }
    P = p; R = E.run(P.ints);
    if (M.setHashParam) M.setHashParam('w', isDefault() ? null : strs.map(x => x.trim()).join(','));
    refresh();
  }
  const isDefault = () => P.ints.slice(1).every((x, i) => x === E.SI_WEIGHTS[i] * P.scale);
  function refresh() {
    const changed = new Set(ids.filter((id, i) => P.ints[i + 1] !== E.SI_WEIGHTS[i] * P.scale));
    viewG.setWeights(Object.fromEntries(ids.map((id, i) => [id, real(P.ints[i + 1])])), {changed});
    player.refresh();
    writeStatus();
    writeCompare();
  }
  function writeStatus() {
    const ok = R.allOk;
    status.className = 'status' + (ok ? '' : ' bad');
    const list = R.checks.map(c => `<li class="${c.ok ? '' : 'bad'}">${M.esc(c.text).replace(/alpha_w\*\(G\*\)/g, 'α_w*(G*)').replace(/alpha_w/g, 'α_w').replace(/alpha\(G\)/g, 'α(G)').replace(/&lt;=/g, '≤').replace(/delta_i/g, 'δ_i')}</li>`).join('');
    status.innerHTML = (ok
      ? `<strong>Checked exactly in your browser.</strong> The recombination gives a stable set of weight ${f(R.weightS)} \\(=\\sum_i\\delta_i+\\alpha_{w^*}(G^*)\\), and enumerating all ${R.allStableCount} stable sets of \\(G\\) gives the same maximum weight. ${isDefault() ? 'These are the weights of the paper.' : 'Weights edited.'} Nothing is uploaded.`
      : `<strong>Check failed.</strong> Some statement below does not hold for these weights. Please report the weights.`) +
      `<details${ok ? '' : ' open'}><summary>${R.checks.filter(c => c.ok).length} of ${R.checks.length} checks passed</summary><ul class="checks">${list}</ul></details>`;
    M.math(status);
    document.getElementById('k-aw').textContent = f(R.alphaW);
    document.getElementById('k-sum').textContent = `${f(R.sumDelta)} + ${f(R.alphaWstar)}`;
    document.getElementById('k-nst').textContent = R.allStableCount;
    document.getElementById('k-card').textContent = `${R.splus.length} ≤ ${R.S.length} ≤ ${R.alpha}`;
  }

  // ------------------------------------------------------------------ comparison with the values printed in the SI
  // Fixed copy of the values of Section S2 and Table S4 of the Supplementary Information (precomputed display only).
  const SI = {
    alpha: 7, alphaW: 57, opt: [2, 5, 7, 10, 12],
    table: [[16, 3, null, 3, [13]], [27, 12, 15, 8, [7, 4, 19]], [24, 13, 20, 7, [13, 6, 17]], [null, 9, 9, 9, [0]], [1, 0, null, 0, [1]]],
    g4sym: 9, g3sets: [[9], [7, 9], [8, 10], [7, 10]], sumDelta: 27, alphaWstar: 30, matching: ['g1_1', 'g3_3'], zero: ['g4_1'],
    local: [[2], [5], [7, 10], [12], []], card: [2, 5, 7], maxCard: 3, hplus: [7, 8], double: 60
  };
  function writeCompare() {
    const tb = document.getElementById('compare'), def = isDefault();
    const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
    const v = (g, lab) => { const x = g.variants.find(y => y.label === lab); return x ? x.val : null; };
    const fv = x => (x === null ? '–' : f(x)), sv0 = x => (x === null ? '–' : String(x));
    const rows = [
      ['\\(\\alpha(G)\\) (structural)', String(SI.alpha), String(R.alpha), R.alpha === SI.alpha],
      ['Maximum-weight stable set of \\(G\\)', `\\(${setT(SI.opt)}\\), ${SI.alphaW}, unique`, `\\(${manyTeX(R.optG, setT, 'sets')}\\), ${f(R.alphaW)}${R.optG.length === 1 ? ', unique' : ''}`, R.optG.length === 1 && same(R.optG[0], SI.opt) && R.alphaW === SI.alphaW * P.scale],
      ...R.strips.map((g, si) => {
        const t = SI.table[si];
        const live = [g.kase === 'ii' ? null : v(g, 'G'), v(g, 'G\\A1'), v(g, 'G\\A2'), g.delta, g.gv.map(x => x.w)];
        const fmtRow = (r, F) => `${F(r[0])}, ${F(r[1])}, ${F(r[2])}; \\(\\delta\\)=${F(r[3])}; \\(w^*\\)=${r[4].map(F).join(', ')}`;
        const scaled = [t[0], t[1], t[2], t[3]].map(x => (x === null ? null : x * P.scale)).concat([t[4].map(x => x * P.scale)]);
        return [`\\(${stripTex(si)}\\), classes \\(${[...new Set(E.STRIPS[si].cls)].map(hT).join(',')}\\): \\(\\alpha_w(G_i)\\), \\(\\alpha_w(G_i\\setminus A_1)\\), \\(\\alpha_w(G_i\\setminus A_2)\\); \\(\\delta_i\\); \\(w^*\\)`, fmtRow(t, sv0), fmtRow(live, fv), same(live, scaled)];
      }),
      ['\\(\\alpha_w(G_4\\setminus(A_1\\triangle A_2))\\)', String(SI.g4sym), f(v(R.strips[3], 'G\\(A1^A2)')), v(R.strips[3], 'G\\(A1^A2)') === SI.g4sym * P.scale],
      ['\\(G_3\\): optimal sets of \\(\\delta_3\\), \\(g^3_1\\), \\(g^3_2\\), \\(g^3_3\\)', SI.g3sets.map(s => T(setT(s))).join(', '), [R.strips[2].base, ...R.strips[2].gv.map(x => x.sets)].map(setsList).join(', '), same([R.strips[2].base, ...R.strips[2].gv.map(x => x.sets)], SI.g3sets.map(s => [s]))],
      ['\\(\\sum_i\\delta_i\\)', String(SI.sumDelta), f(R.sumDelta), R.sumDelta === SI.sumDelta * P.scale],
      ['Maximum-weight matching of \\(H^+\\), \\(\\alpha_{w^*}(G^*)\\)', `\\(\\{P_1y_1,P_2P_3\\}\\), ${SI.alphaWstar}`, `\\(${manyTeX(R.optMatchingsHPlus, msetT, 'matchings')}\\), ${f(R.alphaWstar)}`, R.optMatchingsHPlus.length === 1 && same(R.optMatchingsHPlus[0].map(k => R.gstar[k].name), SI.matching) && R.alphaWstar === SI.alphaWstar * P.scale],
      ['Vertices of weight zero of \\(G^*\\)', '\\(\\{g^4_1\\}\\)', T(gsetT(R.zeroVerts)), same(R.zeroVerts.map(k => R.gstar[k].name), SI.zero)],
      ['\\(H^+\\): vertices, edges', SI.hplus.join(', '), `${R.hPlusVerts.length}, ${R.hPlusEdges.length}`, same([R.hPlusVerts.length, R.hPlusEdges.length], SI.hplus)],
      ['Maximum-weight stable set \\(S^+\\) of \\(G^+\\)', '\\(\\{g^1_1,g^3_3\\}\\), unique', `\\(${manyTeX(R.optPlus, gsetT, 'sets')}\\)${R.optPlus.length === 1 ? ', unique' : ''}`, R.optPlus.length === 1 && same(R.optPlus[0].map(k => R.gstar[k].name), SI.matching)],
      ['Inserted sets in \\(G_1,\\dots,G_5\\)', SI.local.map(s => T(setT(s))).join(', '), R.local.map(s => T(setT(s))).join(', '), same(R.local, SI.local)],
      ['\\(|S^+|\\le|S|\\le\\alpha(G)\\)', SI.card.join(' ≤ '), [R.splus.length, R.S.length, R.alpha].join(' ≤ '), same([R.splus.length, R.S.length, R.alpha], SI.card)],
      ['Largest matching of \\(H^+\\) (edges)', String(SI.maxCard), String(R.maxCardHPlus), R.maxCardHPlus === SI.maxCard],
      ['Perfect matching of \\(\\bar H^{\\times2}\\)', `\\(2\\cdot30=${SI.double}\\)`, `\\(2\\cdot${f(R.alphaPlus)}=${f(R.double.val)}\\)`, R.double.val === SI.double * P.scale]
    ];
    tb.innerHTML = rows.map(r => `<tr><td>${r[0]}</td><td>${r[1]}</td><td>${r[2]}</td><td>${r[3] ? '<span class="st live">same</span>' : `<span class="st ${def ? 'bad' : 'prep'}">differs</span>`}</td></tr>`).join('');
    const allSame = rows.every(r => r[3]);
    document.getElementById('compare-note').innerHTML = def
      ? (allSame ? 'With the weights of the paper, every value computed in your browser is the value printed in the Supplementary Information.' : '<strong>With the weights of the paper some values differ from the Supplementary Information.</strong>')
      : 'The weights have been edited, so the values computed in your browser need not coincide with those printed in the Supplementary Information. Use “Paper’s weights” to restore them.';
    M.math(tb);
  }

  // ------------------------------------------------------------------ buttons and start
  const setAll = vals => { inputs.forEach((inp, i) => { inp.value = String(vals[i]); }); update(); };
  document.getElementById('w-reset').addEventListener('click', () => setAll(E.SI_WEIGHTS));
  document.getElementById('w-int').addEventListener('click', () => setAll(ids.map(() => Math.floor(Math.random() * 26) - 5)));

  const player = M.createPlayer({controls: document.getElementById('controls'), panel: document.getElementById('explain'), steps, interval: 6000});
  // optional initial weights from the address: general.html#w=3,16,4,...  (14 values), as on the other pages
  const qw = M.getHashParam && M.getHashParam('w');
  if (qw && qw.split(',').length === N) setAll(qw.split(',')); else refresh();
})();
