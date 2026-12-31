// GeneralEngine: pure logic of the page general.html (no DOM access). It recomputes, for arbitrary real vertex
// weights, every weight-dependent quantity of the 14-vertex example of Section S2 of the Supplementary Information
// (SI), following Section 5 of the paper and the reference script checks/check_recombination.py, of which it is a port:
//   - the optimal values of the boundary variants of the five strips;
//   - the baselines delta_i and the replacement weights w*, by the formulas of FOS14 (Section 2.1), which give them
//     in three cases according to the extremities of the strip and their classes (Proposition 5.1(i)-(ii));
//   - the replacement line graph G*, G+ and its root multigraph H+ (Section 5.1, Corollary 5.3); the multigraph H of
//     all the replacement vertices (H+ plus the edges of weight zero) is only a drawing aid of this page: the paper
//     builds H+ directly from G+ since version 23 (23 December 2026);
//   - the baselines and the replacement weights for unit vertex weights, used in the proof of Corollary 5.3, and the
//     inequality of that proof for every matching of H+;
//   - a maximum-weight matching of H+ (equivalently a maximum-weight stable set of G+, and of G*);
//   - the reconstruction of a maximum-weight stable set of G (FOS14, Lemma 2.8);
//   - the reduction to perfect matching (Section 5.4; SI Section S2.3 until 23 December 2026).
// The strip decomposition itself (strips, extremities, classes) is structural, i.e. weight-independent: it is the
// one of the SI, given below as data. It is NOT computed here (the paper uses the decomposition of NS21 as a black box).
//
// HOW the optimisation steps are done here (this is not how the paper's algorithm does them):
//   - boundary variants of a strip: exhaustive enumeration of the stable sets of the (at most 4-vertex) strip. The
//     paper solves them with Theorem 4.6 (stability number at most three) or the claw/net-free algorithm of NS16.
//   - the maximum-weight matching of H+: exhaustive enumeration of all matchings (at most 9 edges). The paper uses
//     the algorithm of Galil, Micali and Gabow (GMG86), or the perfect-matching algorithm of DPS18 for integers.
//   - the global check alpha_w(G) = sum_i delta_i + alpha_w*(G*): exhaustive enumeration of all the stable sets of G.
//
// Exact arithmetic: weights are decimal numbers with at most MAX_DEC decimals. They are scaled by 10^dec to
// integers (JavaScript safe integers), so every comparison and every tie below is exact.
(function (root) {
  'use strict';
  const E = {};

  // ------------------------------------------------------------------ data of the example (SI, Figure S10)
  E.N = 14;
  E.ids = Array.from({length: 14}, (_, i) => 'v' + (i + 1));          // vertex k (1..14) is ids[k-1]
  // TikZ coordinates of \graphRc in supplementary-information.tex (cm, y upwards)
  E.pos = {1: [0, 0], 2: [1.15, 0.7], 3: [1.15, -0.7], 4: [2.85, 0], 5: [3.95, 0], 6: [5.05, 0], 7: [6.75, 0],
    8: [7.85, 0], 9: [8.95, 0], 10: [10.05, 0], 11: [5.35, -1.7], 12: [5.9, -2.9], 13: [6.45, -1.7], 14: [11.55, 0]};
  // strip boxes (\graphRc): [x0, y0, x1, y1]
  E.boxes = [[-0.5, -1.62, 1.62, 1.62], [2.4, -0.5, 5.5, 0.98], [6.3, -0.5, 10.5, 0.98], [4.35, -3.35, 7.45, -1.25],
    [11.1, -0.5, 12.0, 0.98]];
  // the weights of the SI
  E.SI_WEIGHTS = [3, 16, 4, 15, 8, 12, 13, 2, 7, 11, 5, 9, 6, 1];
  E.CLASSES = ['P1', 'P2', 'P3'];
  // the five strips: vertices, edges of the strip, extremities (cliques) and the class of each extremity
  E.STRIPS = [
    {name: 'G1', verts: [1, 2, 3], edges: [[1, 2], [2, 3]], ext: [[2, 3]], cls: ['P1']},
    {name: 'G2', verts: [4, 5, 6], edges: [[4, 5], [5, 6]], ext: [[4], [6]], cls: ['P1', 'P2']},
    {name: 'G3', verts: [7, 8, 9, 10], edges: [[7, 8], [8, 9], [9, 10]], ext: [[7], [10]], cls: ['P2', 'P3']},
    {name: 'G4', verts: [11, 12, 13], edges: [[11, 12], [12, 13]], ext: [[11], [13]], cls: ['P2', 'P2']},
    {name: 'G5', verts: [14], edges: [], ext: [[14]], cls: ['P3']},
  ];
  E.caseOf = s => (s.ext.length === 1 ? 'i' : (s.cls[0] === s.cls[1] ? 'ii' : 'iii'));

  // ------------------------------------------------------------------ generic helpers
  const key = (a, b) => (a < b ? a + '|' + b : b + '|' + a);
  function makeAdj(verts, edges) {
    const adj = new Map(verts.map(v => [v, new Set()]));
    edges.forEach(([a, b]) => { adj.get(a).add(b); adj.get(b).add(a); });
    return adj;
  }
  // all the stable sets contained in pool (sorted arrays), the empty set included, in the order of check_recombination.py
  function stableSets(adj, pool) {
    const P = [...pool].sort((a, b) => a - b), res = [[]];
    (function rec(start, cur) {
      for (let i = start; i < P.length; i++) {
        const v = P[i];
        if (cur.every(u => !adj.get(u).has(v))) { const nxt = cur.concat([v]); res.push(nxt); rec(i + 1, nxt); }
      }
    })(0, []);
    return res;
  }
  const wsum = (w, set) => set.reduce((s, v) => s + w[v], 0);
  // maximum weight and all the sets attaining it (in enumeration order)
  function best(sets, wf) {
    let top = -Infinity;
    sets.forEach(s => { const x = wf(s); if (x > top) top = x; });
    return {val: top, sets: sets.filter(s => wf(s) === top)};
  }
  const isStable = (adj, set) => set.every((a, i) => set.slice(i + 1).every(b => !adj.get(a).has(b)));
  E.stableSets = stableSets;

  // ------------------------------------------------------------------ the composition (structural)
  // FOS14, Definition 2.3: adjacent in a strip, or in two different extremities of the same class.
  function compose() {
    const verts = E.STRIPS.flatMap(s => s.verts), edges = [], seen = new Set(), stripEdges = [], classEdges = [];
    const add = (a, b, list) => { const k = key(a, b); if (a === b || seen.has(k)) return; seen.add(k); edges.push([a, b]); list.push([Math.min(a, b), Math.max(a, b)]); };
    E.STRIPS.forEach(s => s.edges.forEach(([a, b]) => add(a, b, stripEdges)));
    const exts = E.STRIPS.flatMap((s, i) => s.ext.map((A, j) => ({A, c: s.cls[j], strip: i, j})));
    for (let p = 0; p < exts.length; p++) for (let q = p + 1; q < exts.length; q++) {
      if (exts[p].c !== exts[q].c) continue;
      exts[p].A.forEach(a => exts[q].A.forEach(b => add(a, b, classEdges)));
    }
    return {verts, edges, stripEdges, classEdges, adj: makeAdj(verts, edges), exts};
  }
  E.G = compose();

  function clawFree(adj) {
    for (const [v, N] of adj) {
      const L = [...N];
      for (let a = 0; a < L.length; a++) for (let b = a + 1; b < L.length; b++) for (let c = b + 1; c < L.length; c++)
        if (!adj.get(L[a]).has(L[b]) && !adj.get(L[a]).has(L[c]) && !adj.get(L[b]).has(L[c])) return [v, L[a], L[b], L[c]];
    }
    return null;
  }

  // structural data of the strips: adjacency and all local stable sets (weight-independent)
  E.STRIPS.forEach(s => { s.adj = makeAdj(s.verts, s.edges); s.sets = stableSets(s.adj, s.verts); s.kase = E.caseOf(s); });

  // ------------------------------------------------------------------ weights
  E.MAX_DEC = 3;
  E.MAX_ABS = 1e6;
  // parseWeights(array of 14 strings) -> {ok, ints (1-based array of scaled integers), scale, dec, errors}
  E.parseWeights = function (strs) {
    const errors = [], parts = [];
    let dec = 0;
    strs.forEach((raw, i) => {
      const s = String(raw).trim().replace(/^\+/, '').replace(/^−/, '-');
      const m = s.match(/^(-?)(\d*)(?:\.(\d*))?$/);
      if (!m || (m[2] === '' && (m[3] === undefined || m[3] === ''))) { errors.push({v: i + 1, msg: 'not a number'}); parts.push(null); return; }
      const frac = (m[3] || '').replace(/0+$/, '');
      if (frac.length > E.MAX_DEC) { errors.push({v: i + 1, msg: `at most ${E.MAX_DEC} decimals`}); parts.push(null); return; }
      if (Math.abs(Number(s)) > E.MAX_ABS) { errors.push({v: i + 1, msg: 'absolute value at most 10^6'}); parts.push(null); return; }
      dec = Math.max(dec, frac.length);
      parts.push({neg: m[1] === '-', int: m[2] || '0', frac});
    });
    if (errors.length) return {ok: false, errors};
    const scale = Math.pow(10, dec), ints = [0];
    parts.forEach(p => {
      const f = (p.frac + '0'.repeat(dec)).slice(0, dec);
      const x = Number(p.int) * scale + (dec ? Number(f) : 0);
      ints.push(p.neg ? -x : x + 0);
    });
    for (let i = 1; i < ints.length; i++) if (Object.is(ints[i], -0)) ints[i] = 0;
    return {ok: true, ints, scale, dec, errors: []};
  };
  // format a scaled integer back to a decimal string ("−" for negatives if pretty)
  E.fmt = function (x, scale, pretty) {
    if (x === null || x === undefined) return '–';
    const dec = Math.round(Math.log10(scale || 1));
    const neg = x < 0, a = Math.abs(x);
    let s = String(Math.floor(a / scale));
    if (dec) { const f = String(a % scale).padStart(dec, '0').replace(/0+$/, ''); if (f) s += '.' + f; }
    return (neg ? (pretty ? '−' : '-') : '') + s;
  };

  // ------------------------------------------------------------------ one strip: boundary variants, baseline, gadget
  // opt(forbid): alpha_w of the strip minus the forbidden vertices, with all the optimal local sets.
  function stripOpt(s, w, forbid) {
    const F = new Set(forbid);
    return best(s.sets.filter(x => x.every(v => !F.has(v))), x => wsum(w, x));
  }
  const union = (A, B) => [...new Set(A.concat(B))].sort((a, b) => a - b);
  const symdiff = (A, B) => A.filter(v => !B.includes(v)).concat(B.filter(v => !A.includes(v))).sort((a, b) => a - b);

  // The formulas of FOS14 (Section 2.1), in its three cases ('i': one extremity; 'ii': two extremities in the same
  // class; 'iii': two extremities in different classes), as gadget() of check_recombination.py. The paper restates
  // them as Proposition 5.1(i)-(ii), without the case names.
  // otherExt: the set U_i(g) of Section 5.1 (the other extremity if g belongs to the class of only one of two
  // extremities in different classes, the empty set otherwise).
  // Returns {kase, variants: [{label, tex, forbid, val, sets}], delta, base (baseline sets), gv: [gadget vertices]}
  // where each gadget vertex is {j, w (= w*), val (= delta + w*), sets (optimal local sets), classes, meaning}.
  function gadget(s, w) {
    const k = s.kase, A1 = s.ext[0], A2 = s.ext[1];
    const V = (label, tex, forbid) => Object.assign({label, tex, forbid}, stripOpt(s, w, forbid));
    if (k === 'i') {
      const full = V('G', '\\alpha_w(G_{i})', []), b = V('G\\A1', '\\alpha_w(G_{i}\\setminus A_1)', A1);
      return {kase: k, variants: [full, b], delta: b.val, base: b.sets,
        gv: [{j: 1, w: full.val - b.val, val: full.val, sets: full.sets, classes: [s.cls[0]], uses: 'A1', otherExt: []}]};
    }
    const b = V('G\\(A1uA2)', '\\alpha_w\\bigl(G_{i}\\setminus(A_1\\cup A_2)\\bigr)', union(A1, A2));
    if (k === 'ii') {
      const c1 = V('G\\A1', '\\alpha_w(G_{i}\\setminus A_1)', A1), c2 = V('G\\A2', '\\alpha_w(G_{i}\\setminus A_2)', A2),
        c3 = V('G\\(A1^A2)', '\\alpha_w\\bigl(G_{i}\\setminus(A_1\\mathbin{\\triangle}A_2)\\bigr)', symdiff(A1, A2));
      const top = Math.max(c1.val, c2.val, c3.val), arg = [];
      [c1, c2, c3].forEach(c => { if (c.val === top) c.sets.forEach(x => { if (!arg.some(y => y.join() === x.join())) arg.push(x); }); });
      return {kase: k, variants: [c1, c2, c3, b], delta: b.val, base: b.sets,
        gv: [{j: 1, w: top - b.val, val: top, sets: arg, classes: [s.cls[0]], uses: 'A1 or A2', otherExt: []}]};
    }
    const full = V('G', '\\alpha_w(G_{i})', []), m1 = V('G\\A1', '\\alpha_w(G_{i}\\setminus A_1)', A1),
      m2 = V('G\\A2', '\\alpha_w(G_{i}\\setminus A_2)', A2);
    return {kase: k, variants: [full, m1, m2, b], delta: b.val, base: b.sets,
      gv: [{j: 1, w: m2.val - b.val, val: m2.val, sets: m2.sets, classes: [s.cls[0]], uses: 'A1', otherExt: A2},   // A1 may be used, A2 not
        {j: 2, w: m1.val - b.val, val: m1.val, sets: m1.sets, classes: [s.cls[1]], uses: 'A2', otherExt: A1},        // A2 may be used, A1 not
        {j: 3, w: full.val - b.val, val: full.val, sets: full.sets, classes: [s.cls[0], s.cls[1]], uses: 'A1 and A2', otherExt: []}]};
  }

  // ------------------------------------------------------------------ matchings by enumeration
  function allMatchings(edges) {          // edges: [{a, b, ...}] -> arrays of edge indices
    const res = [[]];
    (function rec(start, cur, used) {
      for (let j = start; j < edges.length; j++) {
        const {a, b} = edges[j];
        if (!used.has(a) && !used.has(b)) {
          const nxt = cur.concat([j]); res.push(nxt);
          const u2 = new Set(used); u2.add(a); u2.add(b); rec(j + 1, nxt, u2);
        }
      }
    })(0, [], new Set());
    return res;
  }
  // maximum weight of a perfect matching (null if there is none), by recursion on the first free vertex
  function perfectMatching(verts, edges) {
    let bestVal = null, bestM = null;
    (function rec(free, total, chosen) {
      if (!free.length) { if (bestVal === null || total > bestVal) { bestVal = total; bestM = chosen.slice(); } return; }
      const v = free[0];
      edges.forEach((e, j) => {
        if (e.a !== v && e.b !== v) return;
        const u = e.a === v ? e.b : e.a;
        if (u === v || !free.includes(u)) return;
        chosen.push(j); rec(free.filter(t => t !== u && t !== v), total + e.w, chosen); chosen.pop();
      });
    })(verts.slice(), 0, []);
    return {val: bestVal, M: bestM};
  }

  // ------------------------------------------------------------------ the whole computation
  // run(w): w is a 1-based array of 14 (scaled integer) weights. Returns every intermediate result and the checks.
  E.run = function (w) {
    const G = E.G, R = {w, checks: []};
    const check = (id, ok, text) => R.checks.push({id, ok: !!ok, text});

    // (0) structure
    R.n = G.verts.length; R.m = G.edges.length;
    R.claw = clawFree(G.adj);
    R.stripsClawFree = E.STRIPS.every(s => {    // FOS14 Definition 2.5: add one new vertex adjacent to each extremity
      const adj = new Map([...s.adj].map(([v, N]) => [v, new Set(N)]));
      s.ext.forEach((A, i) => { const a = 100 + i; adj.set(a, new Set(A)); A.forEach(v => adj.get(v).add(a)); });
      return clawFree(adj) === null;
    });

    // (1) exhaustive enumeration of G (the reference)
    const allG = stableSets(G.adj, G.verts);
    R.allStableCount = allG.length;
    R.alpha = Math.max(...allG.map(s => s.length));
    const bg = best(allG, s => wsum(w, s));
    R.alphaW = bg.val; R.optG = bg.sets;

    // (2) strips
    R.strips = E.STRIPS.map((s, i) => Object.assign({i: i + 1, name: s.name}, gadget(s, w)));
    R.deltas = R.strips.map(g => g.delta);
    R.sumDelta = R.deltas.reduce((a, b) => a + b, 0);

    // (3) G* (Section 5.1, Proposition 5.1(i)) and the ends of the root edge of every replacement vertex; H (all the
    //     replacement vertices) is a drawing aid of this page, H+ is its subgraph of the edges of positive weight
    const gv = [];
    R.strips.forEach((g, si) => g.gv.forEach(x => {
      const name = `g${si + 1}_${x.j}`;
      let ends;
      if (g.gv.length === 1) ends = [x.classes[0], 'y' + (si + 1)];       // gadget K1: pendant edge at its class
      else if (x.j === 3) ends = [x.classes[0], x.classes[1]];             // g3 joins the two classes
      else ends = [x.classes[0], 'x' + (si + 1)];                          // g1, g2: class -- vertex of the gadget
      gv.push(Object.assign({}, x, {strip: si, name, ends}));
    }));
    R.gstar = gv;
    const gidx = gv.map((_, k) => k);
    const gadj = new Map(gidx.map(k => [k, new Set()]));
    for (let a = 0; a < gv.length; a++) for (let b = a + 1; b < gv.length; b++)
      if (gv[a].strip === gv[b].strip || gv[a].classes.some(c => gv[b].classes.includes(c))) { gadj.get(a).add(b); gadj.get(b).add(a); }
    R.gstarAdj = gadj;
    R.gstarEdges = [];
    gadj.forEach((N, a) => N.forEach(b => { if (a < b) R.gstarEdges.push([a, b]); }));
    R.hVerts = [...new Set(gv.flatMap(x => x.ends))];
    R.hEdges = gv.map((x, k) => ({a: x.ends[0], b: x.ends[1], w: x.w, g: k}));
    // G* is the line graph of H: two vertices of G* adjacent iff the two edges of H share an end vertex
    let lineOk = true;
    for (let a = 0; a < gv.length; a++) for (let b = a + 1; b < gv.length; b++)
      if (gadj.get(a).has(b) !== gv[a].ends.some(e => gv[b].ends.includes(e))) lineOk = false;
    R.lineGraphOk = lineOk;

    // (4) maximum-weight stable set of G* = maximum-weight matching of H (enumeration)
    const sstar = stableSets(gadj, gidx);
    const mH = allMatchings(R.hEdges);
    R.stableGstarCount = sstar.length; R.matchingHCount = mH.length;
    const bs = best(sstar, s => s.reduce((t, k) => t + gv[k].w, 0));
    R.alphaWstar = bs.val; R.optGstar = bs.sets;
    const bm = best(mH, M => M.reduce((t, j) => t + R.hEdges[j].w, 0));
    R.maxMatchingH = bm.val; R.optMatchingsH = bm.sets;     // edge j of H is gadget vertex j of G*

    // (5) G+ and H+ (Section 5.1, Corollary 5.3)
    const plus = gidx.filter(k => gv[k].w > 0);
    R.zeroVerts = gidx.filter(k => gv[k].w === 0);
    R.plus = plus;
    const padj = new Map(plus.map(k => [k, new Set([...gadj.get(k)].filter(x => plus.includes(x)))]));
    const splusAll = stableSets(padj, plus);
    const bp = best(splusAll, s => s.reduce((t, k) => t + gv[k].w, 0));
    R.alphaPlus = bp.val; R.optPlus = bp.sets;
    R.hPlusEdges = plus.map(k => ({a: gv[k].ends[0], b: gv[k].ends[1], w: gv[k].w, g: k}));
    R.hPlusVerts = R.hVerts.filter(v => R.hPlusEdges.some(e => e.a === v || e.b === v));
    const mPlus = allMatchings(R.hPlusEdges);
    R.stableGplusCount = splusAll.length; R.matchingHPlusCount = mPlus.length;
    const bmp = best(mPlus, M => M.reduce((t, j) => t + R.hPlusEdges[j].w, 0));
    R.maxMatchingHPlus = bmp.val; R.optMatchingsHPlus = bmp.sets.map(M => M.map(j => R.hPlusEdges[j].g));
    // G+ is the line graph of H+: two vertices of G+ adjacent iff the two edges of H+ share an end vertex
    R.lineGraphPlusOk = plus.every(a => plus.every(b => a === b || padj.get(a).has(b) === gv[a].ends.some(e => gv[b].ends.includes(e))));
    R.maxCardHPlus = Math.max(...mPlus.map(M => M.length));
    R.maxCardHPlusAll = mPlus.filter(M => M.length === R.maxCardHPlus).map(M => M.map(j => R.hPlusEdges[j].g));
    R.maxCardHPlusExample = R.maxCardHPlusAll[0];
    // proof of Corollary 5.3: Proposition 5.1 with all the vertex weights equal to one. unitDeltas and unitW are the
    // baselines and the replacement weights for unit weights. For every g of G+ (w*(g) > 0 with the given weights),
    // unitDelta_i + unitW(g) >= 1; for every matching M of H+, |M| <= sum_i unitDelta_i + sum_{g in M} unitW(g) <= alpha(G)
    const one = w.map(() => 1), unit = E.STRIPS.map(s => gadget(s, one));
    R.unitDeltas = unit.map(g => g.delta);
    R.sumUnitDelta = R.unitDeltas.reduce((a, b) => a + b, 0);
    gv.forEach(x => { x.unitW = unit[x.strip].gv.find(y => y.j === x.j).w; });
    R.unitValue = ks => R.sumUnitDelta + ks.reduce((t, k) => t + gv[k].unitW, 0);
    R.unitMatchings = mPlus.length;
    R.unitOk = R.unitDeltas.every(d => d >= 0) && plus.every(k => R.unitDeltas[gv[k].strip] + gv[k].unitW >= 1) &&
      mPlus.every(M => { const v = R.unitValue(M.map(j => R.hPlusEdges[j].g)); return M.length <= v && v <= R.alpha; });
    // w_k: maximum weight of a matching of H+ with exactly k edges (enumeration; not used by the algorithm)
    R.profile = [];
    mPlus.forEach(M => { const x = M.reduce((t, j) => t + R.hPlusEdges[j].w, 0); if (R.profile[M.length] === undefined || x > R.profile[M.length]) R.profile[M.length] = x; });

    // (6) reconstruction (FOS14 Lemma 2.8; first optimal local set of each configuration, as the script)
    const reconstruct = (splus, pick) => {
      const sel = new Map(splus.map(k => [gv[k].strip, k])), local = [];
      R.strips.forEach((g, si) => {
        const opts = sel.has(si) ? gv[sel.get(si)].sets : g.base;
        local.push(opts[pick ? pick(si, opts.length) : 0]);
      });
      return {local, S: local.flat().sort((a, b) => a - b)};
    };
    R.splus = R.optPlus[0];
    const rec = reconstruct(R.splus);
    R.local = rec.local; R.S = rec.S; R.weightS = wsum(w, R.S);
    R.selected = new Map(R.splus.map(k => [gv[k].strip, k]));
    // every maximum-weight stable set of G+ and every choice among the optimal local sets (Proposition 5.1(iv)); the
    // inequalities |S+| <= |S| <= alpha(G) are those of SI Section S2.2 (Lemma 16(ii) until version 21 of the paper)
    let lemmaOk = true, combos = 0;
    R.optPlus.forEach(sp => {
      const sizes = R.strips.map((g, si) => { const k = sp.find(x => gv[x].strip === si); return (k === undefined ? g.base : gv[k].sets).length; });
      const total = sizes.reduce((a, b) => a * b, 1);
      for (let c = 0; c < Math.min(total, 20000); c++) {
        let r = c;
        const choice = sizes.map(z => { const q = r % z; r = Math.floor(r / z); return q; });
        const { local, S } = reconstruct(sp, si => choice[si]);
        combos++;
        const ok = isStable(G.adj, S) && new Set(S).size === S.length && wsum(w, S) === R.alphaW &&
          sp.every(k => local[gv[k].strip].length > 0) && sp.length <= S.length && S.length <= R.alpha;
        if (!ok) lemmaOk = false;
      }
    });
    R.lemmaCombos = combos;

    // (7) reduction to perfect matching (Section 5.4; SI Section S2.3 until 23 December 2026): Hbar = H+ without parallel edges, doubled
    const bestPair = new Map();
    R.hPlusEdges.forEach(e => { const k = key(e.a, e.b); if (!bestPair.has(k) || e.w > bestPair.get(k).w) bestPair.set(k, e); });
    R.hBarEdges = [...bestPair.values()];
    R.hBarSimple = R.hBarEdges.length === R.hPlusEdges.length;
    const dv = R.hPlusVerts.flatMap(v => [v + '#0', v + '#1']);
    const de = [];
    R.hBarEdges.forEach(e => [0, 1].forEach(c => de.push({a: e.a + '#' + c, b: e.b + '#' + c, w: e.w, g: e.g, copy: c})));
    R.hPlusVerts.forEach(v => de.push({a: v + '#0', b: v + '#1', w: 0, twin: v}));
    R.double = {verts: dv, edges: de};
    const pm = perfectMatching(dv, de);
    R.double.val = pm.val; R.double.M = pm.M;
    // the perfect matching of SI Figure S13 (until 23 December 2026): the chosen matching in both copies + twin edges of the unmatched vertices
    const mm = R.splus.map(k => R.hPlusEdges.find(e => e.g === k));
    const covered = new Set(mm.flatMap(e => [e.a, e.b]));
    R.double.twinsUsed = R.hPlusVerts.filter(v => !covered.has(v));

    // ------------------------------------------------------------------ the checks
    check('nm', R.n === 14 && R.m === 18, `G has n = ${R.n} vertices and m = ${R.m} edges (SI: 14 and 18)`);
    check('claw', R.claw === null && R.stripsClawFree, 'G is claw-free and every strip is a claw-free strip (FOS14, Definition 2.5)');
    check('cases', R.strips.map(g => g.kase).join() === 'i,iii,iii,ii,i', 'G1 and G5 have one extremity, G2 and G3 two extremities in different classes, G4 two extremities in the same class (SI Section S2.1)');
    check('nonneg', R.deltas.every(d => d >= 0) && gv.every(x => x.w >= 0), 'every baseline and every replacement weight is nonnegative (Section 5.1, after Proposition 5.1)');
    check('line', R.lineGraphPlusOk, 'G+ is the line graph of its root multigraph H+ (Section 5.1)');
    check('hsize', R.hPlusEdges.length === R.plus.length && R.hPlusVerts.length <= 8,
      `H+ has one edge for each vertex of G+: ${R.hPlusVerts.length} vertices and ${R.hPlusEdges.length} edges (SI: 7 and 8)`);
    check('bij', R.stableGplusCount === R.matchingHPlusCount && R.alphaPlus === R.maxMatchingHPlus,
      `stable sets of G+ (${R.stableGplusCount}) correspond to matchings of H+ (${R.matchingHPlusCount}), same optimum`);
    check('identity', R.sumDelta + R.alphaWstar === R.alphaW, 'composition identity alpha_w(G) = sum delta_i + alpha_w*(G*) (Proposition 5.1(iv))');
    check('lemma16', R.alphaPlus === R.alphaWstar, 'every maximum-weight stable set of G+ is one of G*: same optimum (Section 5.1)');
    check('recon', isStable(G.adj, R.S) && R.weightS === R.alphaW, 'the reconstructed set S is stable in G and has maximum weight (FOS14, Lemma 2.8)');
    check('reconall', lemmaOk, `every reconstruction is a maximum-weight stable set of G, with non-empty local sets and |S+| <= |S| <= alpha(G), for all ${R.optPlus.length} optimal S+ and ${combos} reconstructions (Proposition 5.1(iv); SI Section S2.2)`);
    check('unit', R.unitOk, `with unit weights, |M| <= sum of the baselines + sum of the replacement weights of M <= alpha(G) for all ${R.unitMatchings} matchings M of H+ (proof of Corollary 5.3)`);
    check('cor5_3', R.maxCardHPlus <= R.alpha && R.optPlus.every(sp => sp.length <= R.alpha), 'every matching of H+ has at most alpha(G) edges (Corollary 5.3)');
    check('double', R.double.val === 2 * R.alphaPlus, 'the doubled graph has a perfect matching of weight 2 alpha_w*(G*) (Section 5.4)');
    R.allOk = R.checks.every(c => c.ok);
    return R;
  };

  E.vname = k => E.ids[k - 1];
  if (typeof module !== 'undefined' && module.exports) module.exports = E;
  else root.GeneralEngine = E;
})(typeof window !== 'undefined' ? window : this);
