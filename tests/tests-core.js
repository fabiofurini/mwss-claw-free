// Regression tests for the JavaScript algorithms of the three interactive examples of docs/.
//
// This file is engine-agnostic: it uses no Node or browser API. A wrapper (tests/run-tests.js for Node, tests/run-jsc.sh
// for JavaScriptCore) loads the engine files of docs/assets/ and calls
//   MWSSTests.runAll({MWSS, TrieEngine, GeneralEngine}, {seed, n, log})
// which returns {passed, failed, seed, n}. Two kinds of tests:
//   (a) SI regression: with the default weights, every intermediate value printed in the Supplementary Information
//       (SI, supplementary-information.tex of the manuscript) is reproduced exactly. The expected values below are
//       transcribed from the SI, never from the engines, with a comment citing the table, figure or paragraph.
//   (b) property tests: random weightings (fixed-seed PRNG; negative, zero, decimal and tied weights) of the three
//       example graphs; the final answer of the engines is compared with a brute-force enumeration written here,
//       which does not use any engine function. With ties only the weight and the validity of the answer are compared.
(function (root) {
  'use strict';

  // ================================================================== data transcribed from the SI
  // Example 1, SI Section S1.1, Figure S2 (macros \graphG and \weightsG): 11 vertices, 19 edges.
  const EX1 = {
    ids: ['s', 't', 'a1', 'a2', 'b1', 'b2', 'b3', 'c1', 'c2', 'u', "u'"],
    edges: "s-a1 s-a2 s-b1 s-b2 s-b3 t-a1 t-a2 t-c1 t-c2 a1-b1 a1-b2 a1-c1 a2-b3 a2-c2 b1-b2 b1-c1 b3-u u-u' u'-c2",
    w: {s: 11, t: 10, a1: 4, a2: 12, b1: 8, b2: 7, b3: 3, c1: 6, c2: 5, u: 2, "u'": 1}
  };
  // Example 2, SI Section S1.3, Figure S4 (instance) and Figure S5 (adjacency strings): 12 vertices, 37 edges; X, Y
  // and Z are cliques (19 edges inside them), 9 edges X-Z, 6 edges Y-Z and the 3 edges x_j y_2.
  const EX2 = {
    ids: ['x1', 'x2', 'x3', 'y1', 'y2', 'y3', 'y4', 'z1', 'z2', 'z3', 'z4', 'z5'],
    X: ['x1', 'x2', 'x3'], Y: ['y1', 'y2', 'y3', 'y4'], Z: ['z1', 'z2', 'z3', 'z4', 'z5'],
    edges: 'x1-x2 x1-x3 x2-x3 y1-y2 y1-y3 y1-y4 y2-y3 y2-y4 y3-y4 ' +
      'z1-z2 z1-z3 z1-z4 z1-z5 z2-z3 z2-z4 z2-z5 z3-z4 z3-z5 z4-z5 ' +
      'x1-z1 x1-z5 x2-z1 x2-z3 x2-z4 x2-z5 x3-z3 x3-z4 x3-z5 ' +
      'y1-z2 y2-z5 y3-z1 y3-z2 y3-z3 y3-z4 x1-y2 x2-y2 x3-y2',
    w: {x1: 6, x2: 5, x3: 1, y1: 7, y2: 3, y3: 2, y4: 1, z1: 10, z2: 8, z3: 6, z4: 4, z5: 2}
  };
  // Example 3, SI Section S2.1, Figure S10 (macros \graphRc and \weightsRc): 14 vertices, 18 edges; strips, extremities
  // and classes as stated in the first paragraph of Section S2.1.
  const EX3 = {
    ids: Array.from({length: 14}, (_, i) => 'v' + (i + 1)),
    edges: 'v1-v2 v2-v3 v4-v5 v5-v6 v7-v8 v8-v9 v9-v10 v11-v12 v12-v13 v2-v4 v4-v3 ' +
      'v6-v7 v7-v13 v13-v6 v6-v11 v11-v7 v11-v13 v10-v14',
    w: [3, 16, 4, 15, 8, 12, 13, 2, 7, 11, 5, 9, 6, 1],          // w(v_1), ..., w(v_14)
    strips: [
      {verts: [1, 2, 3], ext: [[2, 3]], cls: ['P1']},
      {verts: [4, 5, 6], ext: [[4], [6]], cls: ['P1', 'P2']},
      {verts: [7, 8, 9, 10], ext: [[7], [10]], cls: ['P2', 'P3']},
      {verts: [11, 12, 13], ext: [[11], [13]], cls: ['P2', 'P2']},
      {verts: [14], ext: [[14]], cls: ['P3']}
    ]
  };

  // ================================================================== small utilities (no engine code)
  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6D2B79F5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  const splitEdges = s => s.trim().split(/\s+/).map(e => e.split('-'));
  const edgeKey = (a, b) => (String(a) < String(b) ? a + '|' + b : b + '|' + a);
  const edgeSet = edges => edges.map(([a, b]) => edgeKey(a, b)).sort();
  const sorted = L => L.slice().sort();
  const J = x => JSON.stringify(x);
  const approx = (a, b) => a !== null && b !== null && Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(a), Math.abs(b));

  // plain graph: adjacency matrix over ids
  function graph(ids, edges) {
    const idx = {}, n = ids.length;
    ids.forEach((v, i) => { idx[v] = i; });
    const M = Array.from({length: n}, () => new Array(n).fill(false));
    edges.forEach(([a, b]) => { M[idx[a]][idx[b]] = true; M[idx[b]][idx[a]] = true; });
    return {ids, idx, n, adj: (i, j) => M[i][j]};
  }
  const stable = (g, S) => S.every((a, p) => S.every((b, q) => q <= p || (a !== b && !g.adj(a, b))));
  // all the stable sets with at most maxSize vertices (index arrays), the empty set included
  function stableSets(g, maxSize) {
    const out = [[]];
    (function rec(start, cur) {
      if (cur.length === maxSize) return;
      for (let v = start; v < g.n; v++) {
        if (cur.some(u => g.adj(u, v))) continue;
        const nxt = cur.concat([v]);
        out.push(nxt); rec(v + 1, nxt);
      }
    })(0, []);
    return out;
  }
  const wsum = (w, S) => { let s = 0; for (let k = 0; k < S.length; k++) s += w[S[k]]; return s; };
  function maxOver(sets, w) {
    let best = null;
    sets.forEach(S => { const x = wsum(w, S); if (best === null || x > best) best = x; });
    return best;
  }

  // random weightings, as decimal strings (the general page parses strings; the other engines take Number(s)).
  // Modes: positive integers, integers with negatives and zero, heavy ties, decimals, all equal, mixed per vertex.
  const MODES = ['positive integers', 'integers in [-10,10]', 'values in {0,1,2,3}', 'decimals (1-3 digits)', 'all equal', 'mixed'];
  function genWeights(rng, n, mode) {
    const ri = (a, b) => a + Math.floor(rng() * (b - a + 1));
    const dec = () => {
      const d = ri(1, 3), sc = Math.pow(10, d), v = ri(-50 * sc, 50 * sc), a = Math.abs(v);
      return (v < 0 ? '-' : '') + Math.floor(a / sc) + '.' + String(a % sc).padStart(d, '0');
    };
    const out = [];
    if (mode === 4) { const c = ['0', '1', '-1', '2.5', '7', '-3.25'][ri(0, 5)]; for (let i = 0; i < n; i++) out.push(c); return out; }
    for (let i = 0; i < n; i++) {
      if (mode === 0) out.push(String(ri(1, 20)));
      else if (mode === 1) out.push(String(ri(-10, 10)));
      else if (mode === 2) out.push(String(ri(0, 3)));
      else if (mode === 3) out.push(dec());
      else {
        const k = ri(0, 4);
        out.push(k === 0 ? String(ri(1, 30)) : k === 1 ? String(ri(-30, -1)) : k === 2 ? '0' : k === 3 ? dec() : (i ? out[i - 1] : '5'));
      }
    }
    return out;
  }

  // ================================================================== reporter
  function makeReporter(log) {
    const R = {passed: 0, failed: 0, sections: []};
    let cur = null;
    R.section = name => { cur = {name, passed: 0, failed: 0, msgs: []}; R.sections.push(cur); };
    R.ok = (cond, what, detail) => {
      if (cond) { R.passed++; cur.passed++; return true; }
      R.failed++; cur.failed++;
      if (cur.msgs.length < 15) cur.msgs.push(what + (detail ? ' -- ' + detail : ''));
      return false;
    };
    R.eq = (actual, expected, what) => R.ok(J(actual) === J(expected), what, 'got ' + J(actual) + ', expected ' + J(expected));
    R.endSection = () => {
      log((cur.failed ? 'FAIL ' : 'ok   ') + cur.name + ': ' + cur.passed + ' passed' + (cur.failed ? ', ' + cur.failed + ' FAILED' : ''));
      cur.msgs.forEach(m => log('       - ' + m));
      if (cur.failed > cur.msgs.length) log('       - ... and ' + (cur.failed - cur.msgs.length) + ' more');
    };
    // run fn inside the current section; an exception is a failure, not a crash of the whole run
    R.guard = (what, fn) => { try { fn(); } catch (e) { R.ok(false, what + ': exception', String(e && e.stack || e).split('\n').slice(0, 3).join(' | ')); } };
    return R;
  }

  // ================================================================== (a) SI regression, Example 1 (SI S1.1-S1.2, S1.4)
  function siExample1(env, t) {
    const A = env.MWSS.alg, D = env.MWSS.EX1, TE = env.TrieEngine;
    // the data of the page are those of Figure S2
    t.eq(D.vertices.map(v => v.id), EX1.ids, 'EX1: vertex list of the page = Figure S2');
    t.eq(edgeSet(D.edges), edgeSet(splitEdges(EX1.edges)), 'EX1: edges of the page = Figure S2 (\\graphG)');
    t.eq(EX1.ids.map(v => D.weights[v]), EX1.ids.map(v => EX1.w[v]), 'EX1: default weights of the page = Figure S2 (\\weightsG)');

    const G = A.makeGraph(EX1.ids, splitEdges(EX1.edges)), w = EX1.ids.map(v => EX1.w[v]);
    const nm = i => (i === null || i === undefined ? null : EX1.ids[i]), names = L => L.map(nm), set = L => sorted(names(L));
    t.eq([G.n, G.m], [11, 19], 'EX1: n = 11, m = 19 (Section S1.1)');
    t.ok(A.findClaw(G) === null, 'EX1: the graph is claw-free (Section S1.1)');

    const R = A.maxStableTriple(G, w), L = R.lemma3;
    // Section S1.1, paragraph after Figure S1: heaviest vertex a2 (12); case (i) {a2, b1} = 20; N(a2) = {s, t, b3, c2};
    // case (ii) {s, t} = 21; optimal pair T = {s, t}, of weight 21, which does not contain a2.
    t.eq(nm(L.h), 'a2', 'S1.1: heaviest vertex h = a2');
    t.eq(nm(L.hp), 'b1', "S1.1: heaviest vertex non-adjacent to a2 is b1");
    t.eq([set(L.caseI.pair), L.caseI.weight], [['a2', 'b1'], 20], 'S1.1: case (i) pair {a2,b1}, weight 20');
    t.eq(set(L.Nh), sorted(['s', 't', 'b3', 'c2']), 'S1.1: N(a2) = {s,t,b3,c2}');
    t.eq([set(L.caseII.pair), L.caseII.weight], [['s', 't'], 21], 'S1.1: case (ii) pair {s,t}, weight 21');
    t.eq([set(R.T.pair), R.T.weight], [['s', 't'], 21], 'S1.1 / Figure S2: optimal pair T = {s,t}, weight 21');
    t.eq([nm(R.s), nm(R.t)], ['s', 't'], 'roles: s heavier than t');
    // Section S1.2 first paragraph and caption of Figure S2: the partition, u the heaviest superfree vertex
    t.eq(set(R.part.W), ['a1', 'a2'], 'S1.2: W_T(s,t) = {a1,a2}');
    t.eq(set(R.part.Fs), ['b1', 'b2', 'b3'], 'S1.2: F_T(s) = {b1,b2,b3}');
    t.eq(set(R.part.Ft), ['c1', 'c2'], 'S1.2: F_T(t) = {c1,c2}');
    t.eq(set(R.part.SF), sorted(['u', "u'"]), "S1.2: SF_T(s,t) = {u,u'}");
    t.eq(nm(R.u), 'u', 'S1.2: u is the heaviest superfree vertex');
    // Section S1.2 and Figure S3: a-hat = a1 splits F_T(s) into Z1 = {b1,b2} and Z2 = {b3}
    t.eq(nm(R.ahat), 'a1', 'S1.2 / Figure S3: a-hat = a1');
    t.eq([set(R.Z1), set(R.Z2)], [['b1', 'b2'], ['b3']], 'S1.2 / Figure S3: Z1 = {b1,b2}, Z2 = {b3}');
    // Table S1: the four candidates
    const C = R.cand;
    t.eq([set(C.C1.set), C.C1.weight], [sorted(['s', 't', 'u']), 23], 'Table S1: C1 = {s,t,u}, 23');
    t.eq([set(C.C2.set), C.C2.weight], [sorted(['s', 'c1', 'c2']), 22], 'Table S1: C2 = {s,c1,c2}, 22');
    t.eq([set(C.C3.set), C.C3.weight], [sorted(['t', 'b1', 'b3']), 21], 'Table S1: C3 = {t,b1,b3}, 21');
    t.eq([set(C.C4.set), C.C4.weight], [sorted(['a2', 'b2', 'c1']), 25], 'Table S1: C4 = {a2,b2,c1}, 25');
    t.eq([R.bestName, set(R.best.set), R.best.weight], ['C4', sorted(['a2', 'b2', 'c1']), 25], 'Table S1 / S1.2: optimal triple C4 = {a2,b2,c1}, 25');
    // Section S1.2: {a2, b1, c1} (heaviest of W, F_T(s), F_T(t)) weighs 26 and is not stable (b1 ~ c1)
    t.ok(G.has(G.idx.get('b1'), G.idx.get('c1')) && wsum(w, ['a2', 'b1', 'c1'].map(v => G.idx.get(v))) === 26, 'S1.2: {a2,b1,c1} has weight 26 and b1 ~ c1');
    // brute force on the default weights (independent of the engine): unique optimal triple, of weight 25
    const g = graph(EX1.ids, splitEdges(EX1.edges)), tri = stableSets(g, 3).filter(S => S.length === 3);
    const top = maxOver(tri, w), arg = tri.filter(S => wsum(w, S) === top);
    t.eq([top, arg.map(S => sorted(S.map(i => EX1.ids[i])))], [25, [sorted(['a2', 'b2', 'c1'])]], 'brute force: unique optimal triple {a2,b2,c1}, 25');

    // Section S1.4 and Figure S9, with the implementation MWSS.alg.complementaryTrie (the one used by the page)
    const c1 = R.calls[0], c2 = R.calls[1];
    t.eq(names(c1.Z), ['b1', 'b2'], 'S1.4 / Figure S9: first call, z1 = b1 (8), z2 = b2 (7)');
    t.eq(names(c1.Y), ['c1', 'c2'], 'S1.4: first call, Y = F_T(t) sorted (c1, c2)');
    t.eq(['a1', 'a2', 'c1', 'c2'].map(v => c1.chi.get(G.idx.get(v))), ['11', '00', '10', '00'], 'S1.4: strings chi(a1)=11, chi(a2)=00, chi(c1)=10, chi(c2)=00');
    t.eq(sorted([...c1.nodes.keys()]), sorted(['', '0', '00', '1', '10']), 'Figure S9: nodes of the trie of the first call');
    t.eq([...c1.nodes.keys()].sort().map(k => [k, names(c1.nodes.get(k))]),
      [['', ['c1', 'c2']], ['0', ['c2']], ['00', ['c2']], ['1', ['c1']], ['10', ['c1']]], 'Figure S9: lists of the trie of the first call');
    const wa2 = c1.walks.find(W => nm(W.x) === 'a2'), wa1 = c1.walks.find(W => nm(W.x) === 'a1');
    t.eq(wa2.events.map(e => [e.type, e.i, e.node, e.type === 'query' ? names(e.skipped) : null, e.type === 'query' ? nm(e.record) : null]),
      [['query', 1, '0', ['c2'], null], ['move', 1, '1', null, null], ['query', 2, '10', [], 'c1'], ['stop', 2, '11', null, null]],
      'S1.4: walk of a2 skips c2 at node 0, records c1 at node 10, stops (11 absent)');
    t.ok(wa1.events.every(e => e.type !== 'query'), 'S1.4: the walk of a1 performs no query');
    t.eq(c1.recorded.map(r => [nm(r.x), nm(r.y), nm(r.z), r.weight]), [['a2', 'c1', 'b2', 25]], 'S1.4: first call records {a2,c1,b2}, 25');
    t.eq(names(c2.Z), ['b3'], 'S1.4: second call, Z = Z2 = {b3}');
    t.eq(c2.best && [nm(c2.best.x), nm(c2.best.y), nm(c2.best.z), c2.best.weight], ['a1', 'c2', 'b3', 12], 'S1.4: second call records {a1,c2,b3}, 12');

    // the same two calls with TrieEngine (page trie.html, Section S1.4 of the page)
    const CC = TE.c4Calls();
    t.eq([CC.Z1, CC.Z2], [['b1', 'b2'], ['b3']], 'TrieEngine.c4Calls: Z1 = {b1,b2}, Z2 = {b3}');
    const r1 = TE.run(CC.calls[0]), r2 = TE.run(CC.calls[1]), i1 = CC.calls[0].ids, tn = i => (i === null ? null : i1[i]);
    t.eq(r1.Zs.map(tn), ['b1', 'b2'], 'TrieEngine S1.4: first call z1 = b1, z2 = b2');
    t.eq(['a1', 'a2', 'c1', 'c2'].map(v => r1.chi.get(CC.calls[0].idx.get(v))), ['11', '00', '10', '00'], 'TrieEngine S1.4: strings');
    t.eq(sorted(r1.order).map(k => [k, r1.nodes.get(k).list.map(tn)]),
      [['', ['c1', 'c2']], ['0', ['c2']], ['00', ['c2']], ['1', ['c1']], ['10', ['c1']]], 'TrieEngine Figure S9: nodes and lists');
    const W2 = r1.walks.find(W => tn(W.x) === 'a2');
    t.eq(W2.queries.map(q => [q.i, q.node, q.skipped.map(tn), tn(q.rec)]), [[1, '0', ['c2'], null], [2, '10', [], 'c1']], 'TrieEngine S1.4: queries of the walk of a2');
    t.eq(W2.stop && [W2.stop.i, W2.stop.ghost], [2, '11'], 'TrieEngine S1.4: the walk of a2 stops at position 2 (node 11 absent)');
    t.eq(r1.walks.find(W => tn(W.x) === 'a1').queries.length, 0, 'TrieEngine S1.4: the walk of a1 performs no query');
    t.eq(r1.R.map(r => [tn(r.x), tn(r.y), tn(r.z), r.weight]), [['a2', 'c1', 'b2', 25]], 'TrieEngine S1.4: first call records {a2,c1,b2}, 25');
    t.eq(r2.best && [tn(r2.best.x), tn(r2.best.y), tn(r2.best.z), r2.best.weight], ['a1', 'c2', 'b3', 12], 'TrieEngine S1.4: second call returns {a1,c2,b3}, 12');
    t.ok(TE.verify(CC.calls[0], r1).ok && TE.verify(CC.calls[1], r2).ok, 'TrieEngine S1.4: built-in verification of both calls');
  }

  // ================================================================== (a) SI regression, Example 2 (SI S1.3)
  function siExample2(env, t) {
    const TE = env.TrieEngine, A = env.MWSS.alg, S = TE.SI_TRIE;
    t.eq([S.ids, S.X, S.Y, S.Z], [EX2.ids, EX2.X, EX2.Y, EX2.Z], 'EX2: vertices and X, Y, Z of the page = Figure S4');
    t.eq(edgeSet(splitEdges(S.edges)), edgeSet(splitEdges(EX2.edges)), 'EX2: edges of the page = Figure S4');
    t.eq(EX2.ids.map(v => S.w[v]), EX2.ids.map(v => EX2.w[v]), 'EX2: default weights of the page = Figures S4-S5');

    const inst = TE.makeInstance({ids: EX2.ids, edges: splitEdges(EX2.edges), X: EX2.X, Y: EX2.Y, Z: EX2.Z, w: EX2.w});
    const nm = i => (i === null || i === undefined ? null : EX2.ids[i]), names = L => L.map(nm);
    t.eq([inst.n, inst.m], [12, 37], 'S1.3: n = 12, m = 37');
    const pre = TE.preconditions(inst);
    t.ok(pre.ok && pre.xClique && pre.yClique, 'S1.3: X, Y, Z disjoint cliques, graph claw-free');
    const res = TE.run(inst);
    // Figure S5: z_i named in non-increasing order of weight; Y inserted as y1, y2, y3, y4 (paragraph before Figure S7)
    t.eq(names(res.Zs), ['z1', 'z2', 'z3', 'z4', 'z5'], 'Figure S5: positions z1..z5');
    t.eq(names(res.Ys), ['y1', 'y2', 'y3', 'y4'], 'S1.3: insertion order y1, y2, y3, y4');
    // Figure S5: adjacency strings
    const CHI = {x1: '10001', x2: '10111', x3: '00111', y1: '01000', y2: '00001', y3: '11110', y4: '00000'};
    t.eq(Object.keys(CHI).map(v => res.chi.get(inst.idx.get(v))), Object.keys(CHI).map(v => CHI[v]), 'Figure S5: adjacency strings');
    // Figure S7 (\stTrie): 16 nodes, 24 list entries; lists of the internal nodes and leaves (root list: all of Y, by definition;
    // node 0: (y1,y2,y4), stated in the paragraph after Table S3)
    const LISTS = {
      '': ['y1', 'y2', 'y3', 'y4'], '0': ['y1', 'y2', 'y4'], '1': ['y3'],
      '00': ['y2', 'y4'], '000': ['y2', 'y4'], '0000': ['y2', 'y4'], '01': ['y1'], '010': ['y1'], '0100': ['y1'],
      '11': ['y3'], '111': ['y3'], '1111': ['y3'], '00000': ['y4'], '00001': ['y2'], '01000': ['y1'], '11110': ['y3']
    };
    t.eq([res.order.length, res.entries], [16, 24], 'S1.3 / Figure S7: 16 nodes, |Y|(l+1) = 24 entries');
    t.eq(sorted(res.order).map(k => [k, names(res.nodes.get(k).list)]), sorted(Object.keys(LISTS)).map(k => [k, LISTS[k]]), 'Figure S7: nodes and lists of the trie');
    // Table S2: the twelve pairs [x, y, adjacent, first agreement i, bit, z_k, weight]
    const PAIRS = [
      ['x1', 'y1', false, 3, '0', 'z3', 19], ['x1', 'y2', true, null, null, null, null], ['x1', 'y3', false, 1, '1', null, null], ['x1', 'y4', false, 2, '0', 'z2', 15],
      ['x2', 'y1', false, null, null, null, null], ['x2', 'y2', true, null, null, null, null], ['x2', 'y3', false, 1, '1', null, null], ['x2', 'y4', false, 2, '0', 'z2', 14],
      ['x3', 'y1', false, 1, '0', 'z1', 18], ['x3', 'y2', true, null, null, null, null], ['x3', 'y3', false, 3, '1', null, null], ['x3', 'y4', false, 1, '0', 'z1', 12]
    ];
    t.eq(TE.pairs(inst, res).map(p => [nm(p.x), nm(p.y), p.adjacent, p.first, p.bit, nm(p.z), p.weight]), PAIRS, 'Table S2: the twelve pairs of X x Y');
    // Table S3 and the paragraph before it: queries [walk, i, node, list, skipped, recorded y, weight]
    const QUERIES = [
      ['x1', 2, '00', ['y2', 'y4'], ['y2'], 'y4', 15], ['x1', 3, '010', ['y1'], [], 'y1', 19],
      ['x2', 2, '00', ['y2', 'y4'], ['y2'], 'y4', 14], ['x3', 1, '0', ['y1', 'y2', 'y4'], [], 'y1', 18]
    ];
    t.eq(res.walks.flatMap(W => W.queries.map(q => [nm(W.x), q.i, q.node, names(q.list), names(q.skipped), nm(q.rec), q.weight])), QUERIES, 'Table S3: the queries of the three walks');
    t.eq(res.walks.flatMap(W => W.absent.map(a => [nm(W.x), a.i, a.node])), [['x3', 2, '10']], 'Table S3, last row: absent 0-child 10 for x3 at i = 2');
    const Wx = v => res.walks.find(W => nm(W.x) === v);
    t.eq([Wx('x1').stop, Wx('x2').end, Wx('x3').stop].map(s => (s && typeof s === 'object' ? [s.i, s.ghost] : s)),
      [[3, '011'], '01000', [3, '110']], 'S1.3: x1 stops (011 absent), x2 reaches the leaf of y1, x3 stops (110 absent)');
    t.eq(res.R.map(r => [nm(r.x), nm(r.y), nm(r.z), r.weight]),
      [['x1', 'y4', 'z2', 15], ['x1', 'y1', 'z3', 19], ['x2', 'y4', 'z2', 14], ['x3', 'y1', 'z1', 18]], 'Table S3: recorded triples');
    t.eq(res.best && [nm(res.best.x), nm(res.best.y), nm(res.best.z), res.best.weight], ['x1', 'y1', 'z3', 19], 'S1.3 / Tables S2-S3: best triple {x1,y1,z3}, 19');
    t.eq([res.skips, res.eXY], [2, 3], 'S1.3: 2 skips against e(X,Y) = 3');
    t.ok(TE.verify(inst, res).ok, 'TrieEngine built-in verification on the SI instance');
    // brute force: the heaviest (X,Y,Z)-triple is {x1,y1,z3} (19); the heaviest one containing z1 is {x3,y1,z1} (18)
    const g = graph(EX2.ids, splitEdges(EX2.edges)), w = EX2.ids.map(v => EX2.w[v]), trip = xyzTriples(g, EX2);
    const top = maxOver(trip, w), withZ1 = trip.filter(T => T[2] === g.idx.z1), topZ1 = maxOver(withZ1, w);
    t.eq([top, trip.filter(T => wsum(w, T) === top).map(names)], [19, [['x1', 'y1', 'z3']]], 'brute force: unique heaviest triple {x1,y1,z3}, 19');
    t.eq([topZ1, withZ1.filter(T => wsum(w, T) === topZ1).map(names)], [18, [['x3', 'y1', 'z1']]], 'S1.3: heaviest triple containing z1 is {x3,y1,z1}, 18');
    // the same instance with MWSS.alg.complementaryTrie (the implementation of the page of Example 1)
    const G = A.makeGraph(EX2.ids, splitEdges(EX2.edges)), wa = EX2.ids.map(v => EX2.w[v]), ix = L => L.map(v => G.idx.get(v));
    const c = A.complementaryTrie(G, wa, ix(EX2.X), ix(EX2.Y), ix(EX2.Z));
    t.eq(c.recorded.map(r => [nm(r.x), nm(r.y), nm(r.z), r.weight]),
      [['x1', 'y4', 'z2', 15], ['x1', 'y1', 'z3', 19], ['x2', 'y4', 'z2', 14], ['x3', 'y1', 'z1', 18]], 'MWSS.alg.complementaryTrie: recorded triples of Table S3');
    t.eq(c.best && [nm(c.best.x), nm(c.best.y), nm(c.best.z), c.best.weight], ['x1', 'y1', 'z3', 19], 'MWSS.alg.complementaryTrie: best triple {x1,y1,z3}, 19');
  }
  // all the (X,Y,Z)-triples [x, y, z] (stable, one vertex in each set) of an instance {X, Y, Z} given by ids
  function xyzTriples(g, I) {
    const out = [];
    I.X.forEach(x => I.Y.forEach(y => I.Z.forEach(z => {
      const T = [g.idx[x], g.idx[y], g.idx[z]];
      if (stable(g, T)) out.push(T);
    })));
    return out;
  }

  // ================================================================== (a) SI regression, Example 3 (SI S2)
  function siExample3(env, t) {
    const E = env.GeneralEngine;
    t.eq(edgeSet(E.G.edges.map(([a, b]) => ['v' + a, 'v' + b])), edgeSet(splitEdges(EX3.edges)), 'EX3: edges of the composition = Figure S10 (\\graphRc)');
    t.eq(E.SI_WEIGHTS, EX3.w, 'EX3: default weights = Figure S10 (\\weightsRc)');
    t.eq(E.STRIPS.map(s => ({verts: s.verts, ext: s.ext, cls: s.cls})), EX3.strips, 'EX3: strips, extremities and classes = Section S2.1');

    const P = E.parseWeights(EX3.w.map(String));
    t.ok(P.ok && P.scale === 1, 'parseWeights accepts the SI weights (integers, scale 1)');
    const R = E.run(P.ints);
    // Section S2.1, first paragraph: n = 14, m = 18, claw-free, alpha(G) = 7, unique MWSS {v2,v5,v7,v10,v12} of weight 57
    t.eq([R.n, R.m, R.claw], [14, 18, null], 'S2.1: n = 14, m = 18, claw-free');
    t.eq(R.alpha, 7, 'S2.1: alpha(G) = 7');
    t.eq([R.alphaW, R.optG], [57, [[2, 5, 7, 10, 12]]], 'S2.1: unique maximum-weight stable set {v2,v5,v7,v10,v12}, 57');
    // Section S2.1 and column "classes" of Table S4: G1, G5 one extremity; G2, G3 two extremities in different classes;
    // G4 two extremities in the same class (the three cases of the formulas of FOS14, Section 2.1)
    t.eq(R.strips.map(g => g.kase), ['i', 'iii', 'iii', 'ii', 'i'], 'S2.1: extremities and classes of G1..G5 (FOS14 cases i, iii, iii, ii, i)');
    // Table S4: [alpha(G_i), alpha(G_i \ A1), alpha(G_i \ A2), delta_i, w*(g1), w*(g2), w*(g3)] (null = "--"),
    // and alpha(G4 \ (A1 sym A2)) = 9 (caption)
    const val = (g, label) => { const v = g.variants.find(x => x.label === label); return v ? v.val : null; };
    const TABLE = [[16, 3, null, 3, 13, null, null], [27, 12, 15, 8, 7, 4, 19], [24, 13, 20, 7, 13, 6, 17], [null, 9, 9, 9, 0, null, null], [1, 0, null, 0, 1, null, null]];
    R.strips.forEach((g, i) => {
      const row = [val(g, 'G'), val(g, 'G\\A1'), val(g, 'G\\A2'), g.delta].concat([1, 2, 3].map(j => { const x = g.gv.find(y => y.j === j); return x ? x.w : null; }));
      t.eq(row, TABLE[i], 'Table S4: row of G' + (i + 1));
    });
    t.eq(val(R.strips[3], 'G\\(A1^A2)'), 9, 'Table S4 caption: alpha(G4 \\ (A1 sym A2)) = 9');
    // paragraph before Table S4: G3 baseline {v9}; g3_1 from {v7,v9} (20), g3_2 from {v8,v10} (13), g3_3 from {v7,v10} (24)
    const g3 = R.strips[2];
    t.eq([g3.base, g3.gv.map(x => [x.val, x.sets])], [[[9]], [[20, [[7, 9]]], [13, [[8, 10]]], [24, [[7, 10]]]]], 'S2.1: strip G3, baseline {v9}, local optima {v7,v9}, {v8,v10}, {v7,v10}');
    t.eq([R.deltas, R.sumDelta], [[3, 8, 7, 9, 0], 27], 'S2.1: baselines 3+8+7+9+0 = 27');
    // Figure S11(b) (\rootRc, \rootRcWeights): H+ has 7 vertices and 8 edges, with these ends and weights; the ends of
    // the root edge of g4_1 (weight zero, not in G+) are those that the construction of Section 5.1 would give it
    const H = {g1_1: ['P1', 'y1', 13], g2_1: ['P1', 'x2', 7], g2_2: ['P2', 'x2', 4], g2_3: ['P1', 'P2', 19], g3_1: ['P2', 'x3', 13],
      g3_2: ['P3', 'x3', 6], g3_3: ['P2', 'P3', 17], g4_1: ['P2', 'y4', 0], g5_1: ['P3', 'y5', 1]};
    const HP = Object.keys(H).filter(k => k !== 'g4_1');
    t.eq(sorted(R.hPlusVerts), sorted(['P1', 'P2', 'P3', 'x2', 'x3', 'y1', 'y5']), 'S2.1: the 7 vertices of H+');
    t.eq(R.hPlusEdges.map(e => [R.gstar[e.g].name].concat(sorted([e.a, e.b]), [e.w])).sort(),
      HP.sort().map(k => [k].concat(sorted(H[k].slice(0, 2)), [H[k][2]])), 'Figure S11(b): the 8 edges of H+ with their weights');
    // Figure S11(a) caption: vertices of G* in the region of a class are pairwise adjacent; the only other edges are
    // g2_1 g2_2 and g3_1 g3_2
    const cls = x => H[x].slice(0, 2).filter(c => c[0] === 'P'), exp = [], names = R.gstar.map(x => x.name);
    for (let a = 0; a < names.length; a++) for (let b = a + 1; b < names.length; b++)
      if (cls(names[a]).some(c => cls(names[b]).includes(c))) exp.push(edgeKey(names[a], names[b]));
    exp.push(edgeKey('g2_1', 'g2_2'), edgeKey('g3_1', 'g3_2'));
    t.eq(R.gstarEdges.map(([a, b]) => edgeKey(names[a], names[b])).sort(), exp.sort(), 'Figure S11(a): edges of the replacement graph G*');
    t.ok(R.lineGraphPlusOk, 'G+ is the line graph of H+ (Section 5.1)');
    // Section S2.1, last paragraph: maximum-weight matching {P1y1, P2P3} of H+, of weight 13+17 = 30; 27+30 = 57
    t.eq([R.maxMatchingHPlus, R.optMatchingsHPlus.map(M => sorted(M.map(k => names[k])))], [30, [['g1_1', 'g3_3']]], 'S2.1: unique maximum-weight matching {P1y1, P2P3} of H+, 30');
    t.eq([R.alphaWstar, R.sumDelta + R.alphaWstar], [30, 57], 'S2.1: composition identity 27 + 30 = 57');
    // Section S2.1: g4_1 has weight zero; G+ = G* - g4_1, so the gadget of G4 has no vertex in H+; S+ = {g1_1, g3_3} unique
    t.eq(R.zeroVerts.map(k => names[k]), ['g4_1'], 'S2.1: the only replacement vertex of weight zero is g4_1');
    t.eq(sorted(R.hPlusVerts), sorted(['P1', 'P2', 'P3', 'x2', 'x3', 'y1', 'y5']), 'S2.1: the gadget of G4 has no vertex in H+ (no y4)');
    t.eq([R.alphaPlus, R.optPlus.map(sp => sorted(sp.map(k => names[k])))], [30, [['g1_1', 'g3_3']]], 'S2.2 / Figure S12: unique S+ = {g1_1, g3_3}, weight 30');
    // Section S2.2: reconstruction S1 = {v2}, S3 = {v7,v10}, baselines {v5}, {v12}, {} ; S = {v2,v5,v7,v10,v12}
    t.eq(R.local, [[2], [5], [7, 10], [12], []], 'S2.2 / Figure S12: local sets {v2}, {v5}, {v7,v10}, {v12}, {}');
    t.eq([R.S, R.weightS], [[2, 5, 7, 10, 12], 57], 'S2.2: reconstructed S = {v2,v5,v7,v10,v12}, weight 57 = alpha_w(G)');
    t.eq([R.splus.length, R.S.length, R.alpha], [2, 5, 7], 'S2.2: |S+| = 2 <= |S| = 5 <= alpha(G) = 7');
    // proof of Corollary 5.3: baselines and replacement weights with all the vertex weights equal to one (computed by hand
    // from the paths G1..G5); the replacement weight can be 0 for a vertex of G+ (g2_1 and g2_2)
    t.eq(R.unitDeltas, [1, 1, 1, 1, 0], 'Corollary 5.3 (proof): baselines for unit weights');
    t.eq(R.gstar.map(x => [x.name, x.unitW]), [['g1_1', 1], ['g2_1', 0], ['g2_2', 0], ['g2_3', 1], ['g3_1', 1], ['g3_2', 1], ['g3_3', 1], ['g4_1', 0], ['g5_1', 1]],
      'Corollary 5.3 (proof): replacement weights for unit weights');
    t.eq(R.unitValue(['g1_1', 'g2_2', 'g5_1'].map(n => R.gstar.findIndex(x => x.name === n))), 6, 'Corollary 5.3 (proof): 3 <= 6 <= 7 for {y1P1, x2P2, P3y5}');
    t.ok(R.unitOk, 'Corollary 5.3 (proof): |M| <= sum of the baselines + replacement weights of M <= alpha(G), for every matching M of H+');
    // Section S2.2: H+ has matchings with three edges, such as {y1P1, x2P2, P3y5}
    t.ok(R.maxCardHPlus === 3 && R.maxCardHPlusAll.some(M => J(sorted(M.map(k => names[k]))) === J(['g1_1', 'g2_2', 'g5_1'])), 'S2.2: H+ has the 3-edge matching {y1P1, x2P2, P3y5}');
    // Section S2.3 and Figure S13 of the SI until 23 December 2026: H+ is simple; doubled graph has a perfect matching of weight 2*30 = 60, using the twin
    // edges of x2, x3 and y5
    t.ok(R.hBarSimple, 'S2.3: H+ is simple');
    t.eq([R.double.val, sorted(R.double.twinsUsed)], [60, sorted(['x2', 'x3', 'y5'])], 'S2.3 / Figure S13: perfect matching of weight 60, twin edges of x2, x3, y5');
    t.ok(R.allOk, 'GeneralEngine built-in checks all pass', R.checks.filter(c => !c.ok).map(c => c.id).join(','));
    // brute force on the default weights
    const g = graph(EX3.ids, splitEdges(EX3.edges)), all = stableSets(g, 14), wv = EX3.w;
    const top = maxOver(all, wv);
    t.eq([top, Math.max(...all.map(S => S.length)), all.filter(S => wsum(wv, S) === top).map(S => S.map(i => i + 1))], [57, 7, [[2, 5, 7, 10, 12]]], 'brute force: alpha_w(G) = 57 (unique set), alpha(G) = 7');
  }

  // ================================================================== (b) property tests
  function modeOf(k) { return k % MODES.length; }

  // Example 1: MaxStableTriple on the 11-vertex graph vs all the stable pairs and triples
  function propExample1(env, t, rng, n) {
    const A = env.MWSS.alg, G = A.makeGraph(EX1.ids, splitEdges(EX1.edges)), g = graph(EX1.ids, splitEdges(EX1.edges));
    const all = stableSets(g, 3), pairs = all.filter(S => S.length === 2), triples = all.filter(S => S.length === 3);
    for (let k = 0; k < n; k++) {
      const ws = genWeights(rng, g.n, modeOf(k)), w = ws.map(Number), tag = '#' + k + ' w=[' + ws.join(',') + ']';
      t.guard('EX1 ' + tag, () => {
        const R = A.maxStableTriple(G, w);
        const p = R.T && R.T.pair, bp = maxOver(pairs, w);
        t.ok(p && p.length === 2 && p[0] !== p[1] && stable(g, p) && approx(wsum(w, p), bp) && approx(R.T.weight, wsum(w, p)),
          'EX1 optimal pair ' + tag, 'engine ' + J(p && p.map(i => EX1.ids[i])) + ' = ' + (R.T && R.T.weight) + ', brute force ' + bp);
        const S = R.best && R.best.set, bt = maxOver(triples, w);
        t.ok(S && S.length === 3 && new Set(S).size === 3 && stable(g, S) && approx(wsum(w, S), bt) && approx(R.best.weight, wsum(w, S)),
          'EX1 optimal triple ' + tag, 'engine ' + J(S && S.map(i => EX1.ids[i])) + ' = ' + (R.best && R.best.weight) + ', brute force ' + bt);
        // C4 = heaviest stable triple of W x F(s) x F(t) for the engine's T, partition recomputed here
        const s = R.s, tt = R.t, Wl = [], Fs = [], Ft = [];
        for (let v = 0; v < g.n; v++) { if (v === s || v === tt) continue; const as = g.adj(v, s), at = g.adj(v, tt); if (as && at) Wl.push(v); else if (as) Fs.push(v); else if (at) Ft.push(v); }
        const cand = triples.filter(T => T.some(v => Wl.includes(v)) && T.some(v => Fs.includes(v)) && T.some(v => Ft.includes(v)));
        const b4 = maxOver(cand, w), c4 = R.cand.C4;
        t.ok(b4 === null ? c4 === null : (c4 !== null && stable(g, c4.set) && approx(c4.weight, b4) && approx(wsum(w, c4.set), b4)),
          'EX1 candidate C4 ' + tag, 'engine ' + (c4 && c4.weight) + ', brute force ' + b4);
      });
    }
  }

  // Example 2: ComplementaryTrie (TrieEngine and MWSS.alg) on the SI instance, and on the two C4 calls of Example 1
  function propExample2(env, t, rng, n) {
    const TE = env.TrieEngine, A = env.MWSS.alg;
    const g = graph(EX2.ids, splitEdges(EX2.edges)), trip = xyzTriples(g, EX2);
    const base = TE.makeInstance({ids: EX2.ids, edges: splitEdges(EX2.edges), X: EX2.X, Y: EX2.Y, Z: EX2.Z, w: EX2.w});
    const G = A.makeGraph(EX2.ids, splitEdges(EX2.edges)), ix = L => L.map(v => G.idx.get(v));
    // the two calls of Section S1.4 (fixed instances: X = {a1,a2}, Y = {c1,c2}, Z = {b1,b2} or {b3})
    const g1 = graph(EX1.ids, splitEdges(EX1.edges));
    const c4I = [{X: ['a1', 'a2'], Y: ['c1', 'c2'], Z: ['b1', 'b2']}, {X: ['a1', 'a2'], Y: ['c1', 'c2'], Z: ['b3']}].map(I => ({I, trip: xyzTriples(g1, I)}));
    const okTriple = (gg, I, r, w, top) => {
      if (top === null) return r === null;
      if (!r) return false;
      const T = [r.x, r.y, r.z];
      return I.X.includes(gg.ids[r.x]) && I.Y.includes(gg.ids[r.y]) && I.Z.includes(gg.ids[r.z]) && stable(gg, T) && approx(wsum(w, T), top) && approx(r.weight, wsum(w, T));
    };
    for (let k = 0; k < n; k++) {
      const ws = genWeights(rng, g.n, modeOf(k)), w = ws.map(Number), tag = '#' + k + ' w=[' + ws.join(',') + ']';
      t.guard('EX2 ' + tag, () => {
        const inst = TE.withWeights(base, w), res = TE.run(inst), top = maxOver(trip, w);
        t.ok(okTriple(g, EX2, res.best, w, top), 'EX2 TrieEngine result ' + tag, 'engine ' + (res.best && res.best.weight) + ', brute force ' + top);
        const ver = TE.verify(inst, res);
        t.ok(ver.ok, 'EX2 TrieEngine built-in verification ' + tag, ver.checks.filter(c => !c.ok).map(c => c.name).join(', '));
        const c = A.complementaryTrie(G, w, ix(EX2.X), ix(EX2.Y), ix(EX2.Z));
        t.ok(okTriple(g, EX2, c.best, w, top), 'EX2 MWSS.alg.complementaryTrie result ' + tag, 'engine ' + (c.best && c.best.weight) + ', brute force ' + top);
      });
      const ws1 = genWeights(rng, g1.n, modeOf(k)), w1 = ws1.map(Number), tag1 = '#' + k + ' w=[' + ws1.join(',') + ']';
      t.guard('EX2 c4Calls ' + tag1, () => {
        const wobj = {};
        EX1.ids.forEach((v, i) => { wobj[v] = w1[i]; });
        const CC = TE.c4Calls(wobj);
        CC.calls.forEach((inst, j) => {
          const res = TE.run(inst), top = maxOver(c4I[j].trip, w1);
          t.ok(okTriple(g1, c4I[j].I, res.best, w1, top), 'EX2 C4 call ' + (j + 1) + ' (TrieEngine) ' + tag1, 'engine ' + (res.best && res.best.weight) + ', brute force ' + top);
          t.ok(TE.verify(inst, res).ok, 'EX2 C4 call ' + (j + 1) + ' built-in verification ' + tag1);
        });
      });
    }
  }

  // Example 3: the whole recombination pipeline vs all the stable sets of the 14-vertex graph
  function propExample3(env, t, rng, n) {
    const E = env.GeneralEngine, g = graph(EX3.ids, splitEdges(EX3.edges)), all = stableSets(g, 14);
    const alpha = Math.max(...all.map(S => S.length));
    // baselines delta_i: best stable set of the strip avoiding all its extremities (recomputed here)
    const inner = EX3.strips.map(s => { const X = new Set([].concat(...s.ext)); return all.filter(S => S.every(i => s.verts.includes(i + 1) && !X.has(i + 1))); });
    for (let k = 0; k < n; k++) {
      const ws = genWeights(rng, g.n, modeOf(k)), w = ws.map(Number), tag = '#' + k + ' w=[' + ws.join(',') + ']';
      t.guard('EX3 ' + tag, () => {
        const P = E.parseWeights(ws);
        if (!t.ok(P.ok, 'EX3 parseWeights ' + tag, J(P.errors))) return;
        t.ok(P.ints.slice(1).every((x, i) => approx(x / P.scale, w[i])), 'EX3 parseWeights values ' + tag);
        const R = E.run(P.ints), sc = P.scale, top = maxOver(all, w);
        const S = R.S.map(v => v - 1);
        t.ok(new Set(S).size === S.length && stable(g, S) && approx(wsum(w, S), top) && approx(R.weightS / sc, top),
          'EX3 reconstructed MWSS ' + tag, 'engine S=' + J(R.S) + ' weight ' + R.weightS / sc + ', brute force ' + top);
        t.ok(approx((R.sumDelta + R.alphaWstar) / sc, top) && approx((R.sumDelta + R.maxMatchingHPlus) / sc, top) && approx(R.alphaPlus / sc, R.alphaWstar / sc),
          'EX3 composition identity alpha_w(G) = sum delta + max matching(H+) ' + tag, 'sum delta ' + R.sumDelta / sc + ', matching ' + R.maxMatchingHPlus / sc + ', brute force ' + top);
        t.ok(R.deltas.every((d, i) => approx(d / sc, Math.max(0, maxOver(inner[i], w)))), 'EX3 baselines delta_i ' + tag, J(R.deltas.map(d => d / sc)));
        t.ok(R.splus.length <= S.length && S.length <= alpha && R.alpha === alpha, 'EX3 |S+| <= |S| <= alpha(G) ' + tag, R.splus.length + ', ' + S.length + ', ' + alpha);
        t.ok(R.gstar.every(x => x.w >= 0) && R.optPlus.every(sp => sp.length <= alpha), 'EX3 nonnegative w*, Corollary 5.3 ' + tag);
        t.ok(R.allOk, 'EX3 built-in checks ' + tag, R.checks.filter(c => !c.ok).map(c => c.id).join(','));
      });
    }
  }

  // ================================================================== entry point
  function runAll(env, opts) {
    opts = opts || {};
    const log = opts.log || function () {}, seed = (opts.seed === undefined ? 20261206 : opts.seed) >>> 0, n = opts.n || 300;
    const t = makeReporter(log);
    log('MWSS JavaScript regression tests: seed=' + seed + ', ' + n + ' random weightings per example (modes: ' + MODES.join('; ') + ')');
    const missing = ['MWSS', 'TrieEngine', 'GeneralEngine'].filter(k => !env[k]);
    if (missing.length || !env.MWSS.alg || !env.MWSS.EX1) {
      t.section('loading'); t.ok(false, 'engine objects not loaded', missing.join(', ') || 'MWSS.alg / MWSS.EX1'); t.endSection();
      return {passed: t.passed, failed: t.failed, seed, n};
    }
    const sections = [
      ['SI regression, Example 1 (S1.1-S1.2, S1.4)', () => siExample1(env, t)],
      ['SI regression, Example 2 (S1.3)', () => siExample2(env, t)],
      ['SI regression, Example 3 (S2)', () => siExample3(env, t)],
      ['random weightings, Example 1 (MaxStableTriple)', () => propExample1(env, t, mulberry32(seed ^ 0x1111), n)],
      ['random weightings, Example 2 (ComplementaryTrie)', () => propExample2(env, t, mulberry32(seed ^ 0x2222), n)],
      ['random weightings, Example 3 (strips and recombination)', () => propExample3(env, t, mulberry32(seed ^ 0x3333), n)]
    ];
    sections.forEach(([name, fn]) => { t.section(name); t.guard(name, fn); t.endSection(); });
    log((t.failed ? 'FAILED: ' : 'OK: ') + t.passed + ' checks passed, ' + t.failed + ' failed (seed=' + seed + ', n=' + n + ')');
    return {passed: t.passed, failed: t.failed, seed, n};
  }

  const API = {runAll, mulberry32, genWeights, EX1, EX2, EX3};
  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else root.MWSSTests = API;
})(this);
