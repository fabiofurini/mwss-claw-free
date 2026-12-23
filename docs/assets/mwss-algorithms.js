// MWSS.alg: JavaScript implementation of the procedures of Sections 3-4 of the paper, used by the example pages to
// recompute every step in the browser, and exhaustive enumerations used to check the results. Vertices are indices
// 0..n-1 of the array `ids`; sets are arrays of indices. Ties: a "heaviest" vertex is the first one of maximum weight
// in the order of `ids`, and sorting by non-increasing weight is stable with respect to that order.
window.MWSS = window.MWSS || {};
(() => {
  'use strict';
  const A = {};

  // ---- graphs
  // makeGraph(ids, edges): ids = ['s','t',...], edges = [['s','a1'],...]
  A.makeGraph = (ids, edges) => {
    const idx = new Map(ids.map((v, i) => [v, i])), n = ids.length, adj = Array.from({length: n}, () => new Set());
    edges.forEach(([a, b]) => { const i = idx.get(a), j = idx.get(b); if (i === undefined || j === undefined || i === j) throw new Error('bad edge ' + a + '-' + b); adj[i].add(j); adj[j].add(i); });
    const m = edges.length;
    return {ids, idx, n, m, adj, has: (i, j) => adj[i].has(j)};
  };
  // weight of a set, summed in the order of the indices, so that the same set always gives the same float
  A.weightOf = (w, set) => [...set].sort((a, b) => a - b).reduce((s, v) => s + w[v], 0);
  A.isStable = (G, set) => { for (let a = 0; a < set.length; a++) for (let b = a + 1; b < set.length; b++) if (G.has(set[a], set[b])) return false; return true; };
  // claws (v: x, y, z): a vertex with three pairwise non-adjacent neighbours
  A.findClaw = G => {
    for (let v = 0; v < G.n; v++) {
      const N = [...G.adj[v]].sort((a, b) => a - b);
      for (let a = 0; a < N.length; a++) for (let b = a + 1; b < N.length; b++) {
        if (G.has(N[a], N[b])) continue;
        for (let c = b + 1; c < N.length; c++) if (!G.has(N[a], N[c]) && !G.has(N[b], N[c])) return [v, N[a], N[b], N[c]];
      }
    }
    return null;
  };
  A.isClique = (G, set) => { for (let a = 0; a < set.length; a++) for (let b = a + 1; b < set.length; b++) if (!G.has(set[a], set[b])) return false; return true; };

  // ---- exhaustive enumeration (the check of the pages): all stable sets with k vertices
  A.stableSets = (G, k, pool) => {
    const P = pool ? [...pool].sort((a, b) => a - b) : [...Array(G.n).keys()], out = [], cur = [];
    (function rec(start) {
      if (cur.length === k) { out.push(cur.slice()); return; }
      for (let i = start; i <= P.length - (k - cur.length); i++) {
        const v = P[i]; if (cur.some(u => G.has(u, v))) continue;
        cur.push(v); rec(i + 1); cur.pop();
      }
    })(0);
    return out;
  };
  // best stable set with k vertices: {weight, sets (all the optimal ones), count (number of stable k-sets)} or null
  A.bestStable = (G, w, k, pool) => {
    const all = A.stableSets(G, k, pool);
    if (!all.length) return {weight: null, sets: [], count: 0};
    let best = -Infinity, sets = [];
    all.forEach(S => { const x = A.weightOf(w, S); if (x > best) { best = x; sets = [S]; } else if (x === best) sets.push(S); });
    return {weight: best, sets, count: all.length};
  };

  // ---- elementary scans
  A.heaviest = (w, list) => { let b = null; list.forEach(v => { if (b === null || w[v] > w[b]) b = v; }); return b; };
  A.sortByWeight = (w, list) => [...list].sort((a, b) => (w[b] - w[a]) || (a - b));
  // heaviest pair of a set: a pair of non-adjacent vertices of maximum weight (Section 3.3); scans all the pairs
  A.heaviestPair = (G, w, set) => {
    const L = [...set].sort((a, b) => a - b), pairs = [];
    let best = null;
    for (let a = 0; a < L.length; a++) for (let b = a + 1; b < L.length; b++) {
      if (G.has(L[a], L[b])) continue;
      const p = {pair: [L[a], L[b]], weight: A.weightOf(w, [L[a], L[b]])};
      pairs.push(p); if (!best || p.weight > best.weight) best = p;
    }
    return {best, pairs, scanned: L.length * (L.length - 1) / 2};
  };

  // ---- Lemma 3.1: an optimal pair from a heaviest vertex h. Case (i) {h, h'} with h' heaviest in V \ N[h];
  // case (ii) a heaviest pair of N(h). The heavier of the two is optimal (ties: case (i)).
  A.lemma3 = (G, w) => {
    const all = [...Array(G.n).keys()];
    const h = A.heaviest(w, all);
    const outside = all.filter(v => v !== h && !G.has(h, v));
    const hp = outside.length ? A.heaviest(w, outside) : null;
    const caseI = hp === null ? null : {pair: [h, hp], weight: A.weightOf(w, [h, hp])};
    const Nh = [...G.adj[h]].sort((a, b) => a - b);
    const ii = A.heaviestPair(G, w, Nh);
    const caseII = ii.best;
    let T = null;
    // case (i) on ties; float sums of decimal weights are compared with a relative tolerance
    if (caseI && (!caseII || caseI.weight >= caseII.weight - 1e-9 * Math.max(1, Math.abs(caseI.weight), Math.abs(caseII.weight)))) T = {...caseI, from: 'i'};
    else if (caseII) T = {...caseII, from: 'ii'};
    return {h, hp, outside, Nh, caseI, caseII, pairsII: ii.pairs, T};
  };

  // ---- Definition 3.1: the partition induced by T = {s, t}
  A.partition = (G, s, t) => {
    const Fs = [], Ft = [], W = [], SF = [];
    for (let v = 0; v < G.n; v++) {
      if (v === s || v === t) continue;
      const as = G.has(v, s), at = G.has(v, t);
      if (as && at) W.push(v); else if (as) Fs.push(v); else if (at) Ft.push(v); else SF.push(v);
    }
    return {Fs, Ft, W, SF};
  };

  // ---- Algorithm 1: ComplementaryTrie(X, Y, Z), Z a clique. Returns the full trace:
  // Z sorted (z_1..z_l), Y sorted, the adjacency strings chi, the trie (node string -> list of y in insertion order),
  // the walks (events: query / skip / record / move / stop), the recorded triples and the best one (or null).
  A.complementaryTrie = (G, w, X, Y, Z) => {
    const Zs = A.sortByWeight(w, Z), Ys = A.sortByWeight(w, Y), l = Zs.length;
    const chi = new Map();
    [...X, ...Ys].forEach(v => chi.set(v, Zs.map(z => (G.has(v, z) ? '1' : '0')).join('')));
    const nodes = new Map([['', []]]);
    Ys.forEach(y => { const c = chi.get(y); for (let d = 0; d <= l; d++) { const p = c.slice(0, d); if (!nodes.has(p)) nodes.set(p, []); nodes.get(p).push(y); } });
    const recorded = [], walks = [];
    X.forEach(x => {
      const cx = chi.get(x), events = [];
      let beta = '';
      for (let i = 1; i <= l; i++) {
        const bit = cx[i - 1];
        if (bit === '0' && nodes.has(beta + '0')) {
          const nu = beta + '0', skipped = [];
          let hit = null;
          for (const y of nodes.get(nu)) { if (G.has(x, y)) { skipped.push(y); continue; } hit = y; break; }
          events.push({type: 'query', i, node: nu, skipped, record: hit});
          if (hit !== null) recorded.push({x, y: hit, z: Zs[i - 1], i, weight: A.weightOf(w, [x, hit, Zs[i - 1]])});
        }
        const main = beta + (bit === '0' ? '1' : '0');
        if (nodes.has(main)) { events.push({type: 'move', i, node: main}); beta = main; }
        else { events.push({type: 'stop', i, node: main}); break; }
      }
      walks.push({x, chi: cx, events});
    });
    let best = null;
    recorded.forEach(r => { if (!best || r.weight > best.weight) best = r; });
    return {Z: Zs, Y: Ys, X: [...X], chi, nodes, walks, recorded, best};
  };

  // ---- Algorithm 2: MaxStableTriple(G), with the trace of every step. roles: s is the heavier vertex of T (ties: index).
  A.maxStableTriple = (G, w) => {
    const L = A.lemma3(G, w);
    if (!L.T) return {lemma3: L, T: null, best: null};
    let [s, t] = L.T.pair;
    if (w[t] > w[s] || (w[t] === w[s] && t < s)) [s, t] = [t, s];
    const P = A.partition(G, s, t);
    const u = P.SF.length ? A.heaviest(w, P.SF) : null;
    const C = {};
    C.C1 = u === null ? null : {set: [s, t, u], weight: A.weightOf(w, [s, t, u])};
    const hpFt = A.heaviestPair(G, w, P.Ft), hpFs = A.heaviestPair(G, w, P.Fs);
    C.C2 = hpFt.best ? {set: [s, ...hpFt.best.pair], weight: A.weightOf(w, [s, ...hpFt.best.pair])} : null;
    C.C3 = hpFs.best ? {set: [t, ...hpFs.best.pair], weight: A.weightOf(w, [t, ...hpFs.best.pair])} : null;
    let ahat = null, Z1 = [], Z2 = [], calls = [];
    C.C4 = null;
    if (P.W.length) {
      ahat = P.W[0];
      Z1 = P.Fs.filter(b => G.has(b, ahat)); Z2 = P.Fs.filter(b => !G.has(b, ahat));
      calls = [A.complementaryTrie(G, w, P.W, P.Ft, Z1), A.complementaryTrie(G, w, P.W, P.Ft, Z2)];
      calls.forEach(c => { if (c.best && (!C.C4 || c.best.weight > C.C4.weight)) C.C4 = {set: [c.best.x, c.best.z, c.best.y], weight: c.best.weight, a: c.best.x, b: c.best.z, c: c.best.y}; });
    }
    let best = null, bestName = null;
    ['C1', 'C2', 'C3', 'C4'].forEach(k => { if (C[k] && (!best || C[k].weight > best.weight)) { best = C[k]; bestName = k; } });
    return {lemma3: L, T: L.T, s, t, part: P, u, hpFt, hpFs, ahat, Z1, Z2, calls, cand: C, best, bestName};
  };

  window.MWSS.alg = A;
})();
