// TrieEngine: pure logic of the page trie.html (no DOM access). It implements the procedure
// ComplementaryTrie(X, Y, Z) of Algorithm 1 of the paper (Section 4.3) line by line and records a step trace,
// and it checks every result by exhaustive enumeration of the (X,Y,Z)-triples.
//
// Vertices are indices 0..n-1 of inst.ids; X, Y and Z are arrays of indices, in the order in which the walks
// are performed (X) and in which ties are broken (Y, Z).
// Ties ("ties broken arbitrarily" in Section 4.1): the sorts of line 1 are stable, so vertices of equal weight
// keep their order in the arrays Y and Z of the instance; line 28 returns the first recorded triple of maximum
// weight. Weights are arbitrary finite reals; the weight of a triple {x, y, z} is always summed as w(x)+w(y)+w(z).
//
// Trace steps: {line: 'tr:...' (label of the paper), lines: [line numbers of Algorithm 1], title, ref, html, state}.
// The html is the explanation, with formulas between \( and \) (rendered with KaTeX by the page).
window.TrieEngine = (() => {
  'use strict';

  // line numbers of Algorithm 1 in the compiled paper
  const LINE = {
    'tr:sortZ': 1, 'tr:sortY': 1, 'tr:strings': 2, 'tr:root': 3, 'tr:insert': 4, 'tr:add': 5,
    'tr:lists': 6, 'tr:R': 8, 'tr:walk': 9, 'tr:start': 10, 'tr:pos': 11, 'tr:query': 12, 'tr:scan': 13,
    'tr:reached': 14, 'tr:record': 15, 'tr:test': 18, 'tr:move': 19, 'tr:stop': 21, 'tr:endwalks': 24,
    'tr:out': 25, 'tr:none': 26, 'tr:best': 28, 'tr:end': 29
  };
  // the pseudocode of Algorithm 1 as printed in the paper: [line number or null for \Statex, indentation, HTML, comment]
  const PSEUDOCODE = [
    [null, 0, '<em>Preprocessing</em>'],
    [1, 0, 'sort \\(Z\\) and \\(Y\\) by non-increasing weight'],
    [2, 0, 'compute the adjacency string \\(\\chi_v\\) of every vertex \\(v\\in X\\cup Y\\)'],
    [null, 0, '<em>The trie</em>'],
    [3, 0, '\\(\\mathcal{T}\\gets\\) the trie whose only node is the root, with an empty list'],
    [4, 0, '<b>for all</b> \\(y\\in Y\\), in non-increasing order of weight <b>do</b>'],
    [5, 1, 'add to \\(\\mathcal{T}\\) the prefixes of \\(\\chi_y\\) that are not nodes of \\(\\mathcal{T}\\)'],
    [6, 1, 'append \\(y\\) to the list of every prefix of \\(\\chi_y\\)', 'from the root to a leaf'],
    [7, 0, '<b>end for</b>'],
    [null, 0, '<em>The walks</em>'],
    [8, 0, '\\(R\\gets\\emptyset\\)', 'the heaviest recorded triple'],
    [9, 0, '<b>for all</b> \\(x\\in X\\) <b>do</b>'],
    [10, 1, '\\(\\beta\\gets\\) the root of \\(\\mathcal{T}\\)', 'the walk of \\(x\\)'],
    [11, 1, '<b>for</b> \\(i=1,2,\\dots,\\ell\\) <b>do</b>', '\\(\\beta\\) has depth \\(i-1\\)'],
    [12, 2, '<b>if</b> \\(\\chi_x(i)=\\mathtt{0}\\) and \\(\\beta\\) has a \\(\\mathtt{0}\\)-child \\(\\nu\\) <b>then</b>', 'query'],
    [13, 3, 'scan the list of \\(\\nu\\) in order, skipping the vertices adjacent to \\(x\\)'],
    [14, 3, '<b>if</b> a vertex \\(\\hat y\\) with \\(x\\not\\sim\\hat y\\) is reached <b>then</b>', 'the scan stops at \\(\\hat y\\)'],
    [15, 4, '\\(R\\gets\\{x,\\hat y,z_i\\}\\) if \\(R=\\emptyset\\) or \\(w(\\{x,\\hat y,z_i\\})>w(R)\\)', 'record'],
    [16, 3, '<b>end if</b>'],
    [17, 2, '<b>end if</b>'],
    [18, 2, '<b>if</b> \\(\\beta\\) has a main-path child <b>then</b>', 'its child with bit \\(\\ne\\chi_x(i)\\)'],
    [19, 3, '\\(\\beta\\gets\\) the main-path child of \\(\\beta\\)', 'move'],
    [20, 2, '<b>else</b>'],
    [21, 3, 'stop the walk of \\(x\\)'],
    [22, 2, '<b>end if</b>'],
    [23, 1, '<b>end for</b>'],
    [24, 0, '<b>end for</b>'],
    [25, 0, '<b>if</b> \\(R=\\emptyset\\) <b>then</b>'],
    [26, 1, '<b>return</b> “no \\((X,Y,Z)\\)-triple exists”'],
    [27, 0, '<b>else</b>'],
    [28, 1, '<b>return</b> \\(R\\)'],
    [29, 0, '<b>end if</b>']
  ];

  // ------------------------------------------------------------------ graphs and instances
  // makeInstance({ids, edges, X, Y, Z, w}): ids = ['x1', ...]; edges = [['x1','z1'], ...] or 'x1-z1 ...';
  // X, Y, Z = arrays of ids; w = {id: weight} or an array indexed like ids.
  function makeInstance(spec) {
    const ids = spec.ids.slice(), idx = new Map(ids.map((v, i) => [v, i])), n = ids.length;
    const adj = Array.from({length: n}, () => new Set());
    const edges = typeof spec.edges === 'string' ? spec.edges.trim().split(/\s+/).map(e => e.split('-')) : spec.edges;
    edges.forEach(([a, b]) => {
      const i = idx.get(a), j = idx.get(b);
      if (i === undefined || j === undefined || i === j) throw new Error('bad edge ' + a + '-' + b);
      adj[i].add(j); adj[j].add(i);
    });
    const m = adj.reduce((s, A) => s + A.size, 0) / 2;
    const toIdx = L => L.map(v => { const i = idx.get(v); if (i === undefined) throw new Error('unknown vertex ' + v); return i; });
    const w = Array.isArray(spec.w) ? spec.w.slice() : ids.map(v => spec.w[v]);
    return {ids, idx, n, m, adj, has: (i, j) => adj[i].has(j), X: toIdx(spec.X), Y: toIdx(spec.Y), Z: toIdx(spec.Z), w,
      tex: spec.tex || ids.map(texName), names: spec.names || {}};
  }
  // 'x1' -> 'x_{1}', 'u\'' -> "u'", 'a' -> 'a'
  function texName(id) { const m = String(id).match(/^([A-Za-z]+)_?(\d+)('*)$/); return m ? `${m[1]}_{${m[2]}}${m[3]}` : String(id); }
  const withWeights = (inst, w) => ({...inst, w: w.slice()});

  // ------------------------------------------------------------------ structural precondition (independent of w)
  // Algorithm 1 requires: X, Y, Z pairwise disjoint, Z a clique, G claw-free (locality only bounds the time).
  function preconditions(inst) {
    const {X, Y, Z, has, n, adj} = inst;
    const sx = new Set(X), sy = new Set(Y);
    const disjoint = X.every(v => !sy.has(v)) && Z.every(v => !sx.has(v) && !sy.has(v)) &&
      new Set(X).size === X.length && new Set(Y).size === Y.length && new Set(Z).size === Z.length;
    let zClique = true, missing = null;
    for (let a = 0; a < Z.length && zClique; a++) for (let b = a + 1; b < Z.length; b++) if (!has(Z[a], Z[b])) { zClique = false; missing = [Z[a], Z[b]]; break; }
    let claw = null;
    for (let v = 0; v < n && !claw; v++) {
      const N = [...adj[v]].sort((a, b) => a - b);
      for (let a = 0; a < N.length && !claw; a++) for (let b = a + 1; b < N.length && !claw; b++) {
        if (has(N[a], N[b])) continue;
        for (let c = b + 1; c < N.length; c++) if (!has(N[a], N[c]) && !has(N[b], N[c])) { claw = [v, N[a], N[b], N[c]]; break; }
      }
    }
    const isClique = S => S.every((a, i) => S.every((b, j) => j <= i || has(a, b)));
    return {disjoint, zClique, missing, clawFree: !claw, claw, ok: disjoint && zClique && !claw,
      xClique: isClique(X), yClique: isClique(Y), n: inst.n, m: inst.m};
  }

  // ------------------------------------------------------------------ helpers
  const sortDesc = (w, L) => L.map((v, k) => [v, k]).sort((a, b) => (w[b[0]] - w[a[0]]) || (a[1] - b[1])).map(p => p[0]);
  const tw = (w, x, y, z) => w[x] + w[y] + w[z];

  // ------------------------------------------------------------------ Algorithm 1, with the trace
  // run(inst, {fmt}) -> {ell, Zs, Ys, pos, chi, nodes, order, R, best, walks, rows, skips, eXY, steps, ...}
  function run(inst, opts = {}) {
    const fmt = opts.fmt || (x => String(x));
    const {X, Y, Z, w, has, tex} = inst;
    const T = v => tex[v];
    const bits = s => `\\mathtt{${s}}`;
    const node = s => (s === '' ? 'the root' : `node \\(${bits(s)}\\)`);
    const Node = s => (s === '' ? 'The root' : `Node \\(${bits(s)}\\)`);
    const listTex = L => (L.length ? `\\((${L.map(T).join(',')})\\)` : 'empty');
    const steps = [];
    // title: plain text (step buttons) and HTML with formulas (heading of the explanation)
    const titleHTML = t => t.replace(/\b([a-z])(\d+)\b/g, (_, a, d) => `\\(${a}_{${d}}\\)`).replace(/\bi=(\d+)/g, '\\(i=$1\\)')
      .replace(/\b(node|to) ([01]+)\b/g, (_, a, b) => `${a} \\(\\mathtt{${b}}\\)`).replace(/\b([XYZ])\b/g, '\\($1\\)');
    const push = (label, title, ref, html, state, extraLines) => {
      const lines = [LINE[label]].concat(extraLines || []).sort((a, b) => a - b);
      steps.push({line: label, lines, title, titleHTML: titleHTML(title), ref, html, state});
    };
    const triTex = (x, y, z) => `\\{${T(x)},${T(y)},${T(z)}\\}`;

    // line 1: sort Z and Y (first Z)
    const ell = Z.length;
    const Zs = sortDesc(w, Z);                 // Zs[i-1] = vertex at position i
    const pos = new Map(Zs.map((z, k) => [z, k + 1]));
    const zAt = i => Zs[i - 1];
    const posTex = i => `\\(i=${i}\\)`;
    const posVert = i => `\\(${T(zAt(i))}\\)`;
    const ordered = Zs.every((z, k) => z === Z[k]);
    push('tr:sortZ', 'Order the clique Z by weight', 'Algorithm 1, line 1 · Section 4.1',
      `\\(\\ell=|Z|=${ell}\\). The vertices of the clique \\(Z\\) are indexed by non-increasing weight: ` +
      Zs.map((z, k) => `position \\(${k + 1}\\): \\(${T(z)}\\) (\\(w=${fmt(w[z])}\\))`).join(', ') + '. ' +
      (ordered ? `The vertices are named so that the vertex at position \\(i\\) is \\(z_i\\), as in the paper.`
        : `With the present weights the order differs from the names: below, “position \\(i\\)” refers to this order.`) +
      ` Ties, if any, are broken by the order in which the vertices are listed.`,
      {phase: 'pre', show: 'Z'});

    // line 1: sort Z and Y (then Y)
    const Ys = sortDesc(w, Y);
    push('tr:sortY', 'Sort Y by non-increasing weight', 'Algorithm 1, line 1',
      `\\(Y\\) is sorted by non-increasing weight: ` + Ys.map(y => `\\(${T(y)}\\) (${fmt(w[y])})`).join(', ') +
      `. This is the order in which the vertices of \\(Y\\) are inserted in the trie, so every list of the trie will be sorted by non-increasing weight.`,
      {phase: 'pre', show: 'Y'});

    // line 2: adjacency strings
    const chi = new Map();
    X.concat(Y).forEach(v => chi.set(v, Zs.map(z => (has(v, z) ? '1' : '0')).join('')));
    const ex = X[0];
    push('tr:strings', 'Compute the adjacency strings', 'Algorithm 1, line 2 · Section 4.1',
      `For every \\(v\\in X\\cup Y\\), \\(\\chi_v(i)=\\mathtt{1}\\) if \\(v\\) is adjacent to the vertex at position \\(i\\), and \\(\\mathtt{0}\\) otherwise. ` +
      (ex !== undefined ? `For instance, \\(${T(ex)}\\) is adjacent to ` +
        (Zs.filter(z => has(ex, z)).map(z => `\\(${T(z)}\\)`).join(' and ') || 'no vertex of \\(Z\\)') +
        `, so \\(\\chi_{${T(ex)}}=${bits(chi.get(ex))}\\). ` : '') +
      `The table lists the ${X.length + Y.length} strings.`,
      {phase: 'pre', show: 'strings'});

    // lines 3-6: the trie
    const nodes = new Map();                    // string -> {str, depth, list: [y]}
    const order = [];                           // node strings in order of creation
    const addNode = s => { nodes.set(s, {str: s, depth: s.length, list: []}); order.push(s); };
    const snapshotTrie = () => ({nodes: order.slice(), lists: Object.fromEntries(order.map(s => [s, nodes.get(s).list.slice()]))});
    addNode('');
    push('tr:root', 'Start the trie', 'Algorithm 1, line 3 · Section 4.3',
      `\\(\\mathcal{T}\\) is the trie whose only node is the root, with an empty list. Every node is identified with the binary string that labels the path from the root to it; the edges between depth \\(i-1\\) and depth \\(i\\) read bit \\(i\\) of the strings, that is, the adjacency to the vertex at position \\(i\\).`,
      {phase: 'trie', trie: snapshotTrie(), cur: null, fresh: []});
    Ys.forEach((y, k) => {
      const s = chi.get(y), fresh = [];
      for (let d = 1; d <= ell; d++) if (!nodes.has(s.slice(0, d))) { addNode(s.slice(0, d)); fresh.push(s.slice(0, d)); }
      for (let d = 0; d <= ell; d++) nodes.get(s.slice(0, d)).list.push(y);
      const shared = ell - fresh.length;     // depth of the deepest prefix that already existed
      let txt = `Insert \\(${T(y)}\\), of weight ${fmt(w[y])}, with \\(\\chi_{${T(y)}}=${bits(s)}\\). `;
      if (k === 0) txt += `The trie only has the root, so the ${ell} non-empty prefixes of \\(\\chi_{${T(y)}}\\) become new nodes (line 5). `;
      else if (!fresh.length) txt += `All the prefixes of \\(\\chi_{${T(y)}}\\) are already nodes, since another vertex has the same string, so no node is added (line 5). `;
      else txt += `Its path shares ${shared ? `the prefix \\(${bits(s.slice(0, shared))}\\)` : 'only the root'} with the trie, and ${fresh.length} new node${fresh.length > 1 ? 's are' : ' is'} added below it (line 5). `;
      txt += `Then \\(${T(y)}\\) is appended to the lists of the ${ell + 1} prefixes of its string, from the root to the leaf (line 6). ` +
        (k > 0 ? `Since the vertices are inserted in non-increasing order of weight, \\(${T(y)}\\) comes after the vertices already in these lists.` : '');
      push('tr:insert', `Insert ${inst.ids[y]} into the trie`, 'Algorithm 1, lines 4–6 · Section 4.3', txt,
        {phase: 'trie', trie: snapshotTrie(), cur: y, fresh: fresh.slice(), path: [...Array(ell + 1).keys()].map(d => s.slice(0, d))},
        [LINE['tr:add'], LINE['tr:lists']]);
    });
    const trieFinal = snapshotTrie();
    const entries = order.reduce((s, k) => s + nodes.get(k).list.length, 0);

    // lines 8-24: the walks
    const R = [];                               // {x, y, z, i, weight}
    const walks = [], rows = [];                // rows: queries and absent 0-children (as Table S3)
    let skips = 0;
    push('tr:R', 'Start the walks', 'Algorithm 1, line 8 · Section 4.3',
      `The trie has ${order.length} nodes, and its lists contain \\(|Y|\\,(\\ell+1)=${Y.length}\\cdot${ell + 1}=${entries}\\) entries in total. ` +
      `The heaviest recorded triple \\(R\\) is empty: \\(R=\\emptyset\\). For each \\(x\\in X\\), the walk of \\(x\\) goes down the trie along the path whose bits are opposite to those of \\(\\chi_x\\), the <em>main path</em>, and at each position \\(i\\) with \\(\\chi_x(i)=\\mathtt{0}\\) it <em>queries</em> the \\(\\mathtt{0}\\)-child of the current node before moving.`,
      {phase: 'walkstart', trie: trieFinal, R: []});
    const childOf = (b, bit) => (nodes.has(b + bit) ? b + bit : null);
    X.forEach(x => {
      const sx = chi.get(x), main = [...sx].map(c => (c === '0' ? '1' : '0')).join('');
      const W = {x, chi: sx, main, path: [''], queries: [], absent: [], stop: null, end: null, skips: 0};
      walks.push(W);
      let beta = '';
      const snap = (cur, extra) => ({phase: 'walk', trie: trieFinal, x, chi: sx, main, beta, path: W.path.slice(),
        queries: W.queries.map(q => ({...q, skipped: q.skipped.slice()})), absent: W.absent.slice(),
        stop: W.stop, end: W.end, cur, R: R.map(r => ({...r})), ...extra});
      push('tr:start', `Walk of ${inst.ids[x]}: start at the root`, 'Algorithm 1, lines 9–10 · Section 4.3',
        `The walk of \\(${T(x)}\\) starts at the root (\\(\\beta\\gets\\) root). Since \\(\\chi_{${T(x)}}=${bits(sx)}\\), it tries to follow the main path \\(${bits(main)}\\): at every position it moves to the child whose bit differs from \\(\\chi_{${T(x)}}(i)\\).`,
        snap({kind: 'start'}), [LINE['tr:walk']]);
      for (let i = 1; i <= ell; i++) {
        const b = sx[i - 1], zi = zAt(i);
        const head = `Position ${posTex(i)} (vertex ${posVert(i)}, \\(w=${fmt(w[zi])}\\)), ${beta === '' ? '\\(\\beta\\) is the root' : `\\(\\beta=${bits(beta)}\\)`}, \\(\\chi_{${T(x)}}(${i})=${bits(b)}\\). `;
        // line 12: query?
        let qtxt = '', queried = false;
        const nu = childOf(beta, '0');
        if (b === '0' && nu !== null) {
          queried = true;
          const list = nodes.get(nu).list, skipped = [];
          let rec = null;
          for (const y of list) { if (has(x, y)) { skipped.push(y); continue; } rec = y; break; }
          skips += skipped.length; W.skips += skipped.length;
          const q = {i, node: nu, list: list.slice(), skipped: skipped.slice(), rec, z: zi, weight: rec === null ? null : tw(w, x, rec, zi)};
          W.queries.push(q); rows.push({x, ...q, absent: false});
          const prev = R.reduce((b, r) => (b === null || r.weight > b.weight ? r : b), null);
          if (rec !== null) R.push({x, y: rec, z: zi, i, weight: q.weight});
          const upd = rec === null ? '' : (prev === null ? `It becomes \\(R\\), the first recorded triple. `
            : q.weight > prev.weight ? `It replaces \\(R=${triTex(prev.x, prev.y, prev.z)}\\), of weight \\(${fmt(prev.weight)}\\), as the heaviest recorded triple. `
            : `It is not heavier than \\(R=${triTex(prev.x, prev.y, prev.z)}\\), of weight \\(${fmt(prev.weight)}\\), so \\(R\\) is unchanged. `);
          qtxt = head + `Since \\(\\chi_{${T(x)}}(${i})=\\mathtt{0}\\) and the \\(\\mathtt{0}\\)-child \\(\\nu=${bits(nu)}\\) exists, the walk queries \\(\\nu\\) (line 12). It scans the list ${listTex(list)} of \\(\\nu\\) (line 13)` +
            (skipped.length ? `, skips ${skipped.map(y => `\\(${T(y)}\\)`).join(', ')}, adjacent to \\(${T(x)}\\)` + (rec !== null ? ',' : '') : '') +
            (rec !== null ? ` and stops at \\(\\hat y=${T(rec)}\\), the first vertex non-adjacent to \\(${T(x)}\\). It records \\(${triTex(x, rec, zi)}\\), of weight \\(${fmt(w[x])}+${fmt(w[rec])}+${fmt(w[zi])}=${fmt(q.weight)}\\) (line 15). ` + upd +
              `By Lemma 4.2, the vertices of this list that are non-adjacent to \\(${T(x)}\\) are exactly the vertices of \\(Y_{${i}}(${T(x)})\\), those \\(y\\) for which \\((${T(x)},y)\\) is extendable with \\(k(${T(x)},y)=${i}\\); since the list is sorted by non-increasing weight, \\(${T(rec)}\\) is a heaviest of them.`
              : `, and reaches the end of the list without finding a vertex non-adjacent to \\(${T(x)}\\), so nothing is recorded (line 14): \\(Y_{${i}}(${T(x)})=\\emptyset\\).`);
          const mp = childOf(beta, '1');
          if (mp === null) qtxt += ` The query comes before the move, and here this matters: the main-path child \\(${bits(beta + '1')}\\) is absent, so a walk that moved first would stop before querying \\(\\nu\\).`;
          push('tr:query', `Walk of ${inst.ids[x]}, i=${i}: query node ${nu}`, 'Algorithm 1, lines 12–15 · Lemma 4.2', qtxt,
            snap({kind: 'query', i, node: nu, list: list.slice(), skipped: skipped.slice(), rec}), [LINE['tr:pos'], LINE['tr:scan'], LINE['tr:reached'], LINE['tr:record']]);
        } else {
          if (b === '0') { W.absent.push({i, node: beta + '0'}); rows.push({x, i, node: beta + '0', list: null, skipped: [], rec: null, z: zi, weight: null, absent: true}); }
          qtxt = head + (b === '1'
            ? `No query is issued, since \\(\\chi_{${T(x)}}(${i})=\\mathtt{1}\\): \\(${T(x)}\\) is adjacent to ${posVert(i)} (line 12). `
            : `We have \\(\\chi_{${T(x)}}(${i})=\\mathtt{0}\\), but the \\(\\mathtt{0}\\)-child \\(${bits(beta + '0')}\\) of the current node is absent, so no query is issued (line 12): no vertex of \\(Y\\) forms with \\(${T(x)}\\) an extendable pair whose strings first agree at position ${i}. `);
        }
        // lines 18-21: move or stop
        const bitMain = b === '0' ? '1' : '0', mp = childOf(beta, bitMain), from = beta;
        let mtxt;
        if (mp !== null) {
          beta = mp; W.path.push(mp);
          mtxt = `The main-path child \\(${bits(mp)}\\) (bit \\(${bits(bitMain)}\\ne\\chi_{${T(x)}}(${i})\\)) exists, so the walk moves to it (lines 18–19).`;
          if (i === ell) { W.end = mp; mtxt += ` This is a leaf, the end of the walk of \\(${T(x)}\\): \\(\\chi_{${T(x)}}\\) and the strings of the vertices of this leaf, ${listTex(nodes.get(mp).list)}, agree at no position.`; }
        } else {
          W.stop = {i, ghost: beta + bitMain};
          mtxt = `The main-path child \\(${bits(beta + bitMain)}\\) is absent, so the walk of \\(${T(x)}\\) stops (lines 18, 21): no string of \\(Y\\) differs from \\(\\chi_{${T(x)}}\\) ${i === 1 ? 'at position \\(1\\)' : `at all the positions \\(1,\\dots,${i}\\)`}, so no later query could meet a vertex of \\(Y\\).`;
        }
        if (queried) {
          push(mp !== null ? 'tr:move' : 'tr:stop', `Walk of ${inst.ids[x]}, i=${i}: ${mp !== null ? 'move to ' + mp : 'stop'}`,
            `Algorithm 1, ${mp !== null ? 'lines 18–19' : 'lines 18, 21'}`, `Position ${posTex(i)}, after the query. ` + mtxt,
            snap({kind: mp !== null ? 'move' : 'stop', i, from}), [LINE['tr:test']]);
        } else {
          push(mp !== null ? 'tr:move' : 'tr:stop', `Walk of ${inst.ids[x]}, i=${i}: no query, ${mp !== null ? 'move to ' + mp : 'stop'}`,
            `Algorithm 1, lines 12, ${mp !== null ? '18–19' : '18, 21'}`, qtxt + mtxt,
            snap({kind: mp !== null ? 'move' : 'stop', i, noquery: b === '1' ? 'bit1' : 'absent', absentNode: b === '0' ? from + '0' : null, from}),
            [LINE['tr:pos'], LINE['tr:query'], LINE['tr:test']]);
        }
        if (mp === null) break;
      }
    });

    // lines 25-29: the result
    let best = null;
    R.forEach(r => { if (best === null || r.weight > best.weight) best = r; });
    const eXY = X.reduce((s, x) => s + Y.filter(y => has(x, y)).length, 0);
    push(best ? 'tr:best' : 'tr:none', best ? 'Return the heaviest recorded triple' : 'No triple exists', best ? 'Algorithm 1, lines 25–28 · Proposition 4.3' : 'Algorithm 1, lines 25–26 · Proposition 4.3',
      (best ? `The procedure returns \\(R=${triTex(best.x, best.y, best.z)}\\), of weight \\(${fmt(best.weight)}\\), which is an \\((X,Y,Z)\\)-triple of maximum weight by Proposition 4.3. `
        : `No triple was recorded, so the procedure reports that no \\((X,Y,Z)\\)-triple exists, which is correct by Proposition 4.3. `) +
      `The walks made ${skips} skip${skips === 1 ? '' : 's'}, against \\(e(X,Y)=${eXY}\\): as in the proof of Proposition 4.3, every edge between \\(X\\) and \\(Y\\) causes at most one skip, since the subtrees queried by a walk are pairwise disjoint.`,
      {phase: 'end', trie: trieFinal, R: R.map(r => ({...r})), best}, [LINE['tr:out'], LINE['tr:endwalks']]);

    return {ell, Zs, Ys, pos, chi, nodes, order, entries, trie: trieFinal, R, best, walks, rows, skips, eXY, steps};
  }

  // ------------------------------------------------------------------ the pairs of X x Y (Section 4.1, Lemma 4.1)
  // For each pair: adjacent, first agreement i (or null), its bit, k(x,y) by definition (or null), weight of the triple.
  function pairs(inst, res) {
    const {X, Y, has, w} = inst, {chi, Zs, ell} = res, out = [];
    X.forEach(x => Y.forEach(y => {
      const cx = chi.get(x), cy = chi.get(y), adjacent = has(x, y);
      let first = null;
      for (let i = 1; i <= ell; i++) if (cx[i - 1] === cy[i - 1]) { first = i; break; }
      let k = null;
      for (let i = 1; i <= ell; i++) if (cx[i - 1] === '0' && cy[i - 1] === '0') { k = i; break; }
      const extendable = !adjacent && k !== null;
      out.push({x, y, adjacent, cx, cy, first: adjacent ? null : first, bit: adjacent || first === null ? null : cx[first - 1],
        extendable, k: extendable ? k : null, z: extendable ? Zs[k - 1] : null, weight: extendable ? tw(w, x, y, Zs[k - 1]) : null,
        verdict: adjacent ? 'adjacent' : first === null ? 'no agreement' : cx[first - 1] === '1' ? 'agree on 1' : 'extendable'});
    }));
    return out;
  }

  // ------------------------------------------------------------------ exhaustive enumeration
  function enumerate(inst) {
    const {X, Y, Z, has, w} = inst, all = [];
    X.forEach(x => Y.forEach(y => Z.forEach(z => {
      if (!has(x, y) && !has(x, z) && !has(y, z)) all.push({x, y, z, weight: tw(w, x, y, z)});
    })));
    let top = null;
    all.forEach(t => { if (top === null || t.weight > top) top = t.weight; });
    return {all, top, optimal: all.filter(t => t.weight === top), count: X.length * Y.length * Z.length};
  }

  // ------------------------------------------------------------------ verification of a run
  // Every check compares the run with a brute-force computation. Returns {ok, checks: [{name, ok, detail}], brute}.
  function verify(inst, res) {
    const {X, Y, Z, has, w} = inst, checks = [], add = (name, ok, detail) => checks.push({name, ok: !!ok, detail: detail || ''});
    const pre = preconditions(inst);
    add('precondition', pre.ok, `X, Y, Z pairwise disjoint: ${pre.disjoint}; Z a clique: ${pre.zClique}; graph claw-free: ${pre.clawFree}`);
    // line 1
    add('order of Z', res.Zs.length === Z.length && res.Zs.every((z, k) => k === 0 || w[res.Zs[k - 1]] >= w[z]) && new Set(res.Zs).size === Z.length, 'non-increasing weights');
    add('order of Y', res.Ys.length === Y.length && res.Ys.every((y, k) => k === 0 || w[res.Ys[k - 1]] >= w[y]) && new Set(res.Ys).size === Y.length, 'non-increasing weights');
    // line 2
    add('strings', X.concat(Y).every(v => res.chi.get(v) === res.Zs.map(z => (has(v, z) ? '1' : '0')).join('')), 'chi_v(i) = 1 iff v ~ z_i');
    // trie: nodes = root + all prefixes; lists = vertices with the prefix, sorted
    const pref = new Set(['']);
    Y.forEach(y => { const s = res.chi.get(y); for (let d = 1; d <= res.ell; d++) pref.add(s.slice(0, d)); });
    const nodesOk = pref.size === res.order.length && res.order.every(s => pref.has(s));
    const listsOk = res.order.every(s => {
      const L = res.nodes.get(s).list, want = res.Ys.filter(y => res.chi.get(y).startsWith(s));
      return L.length === want.length && L.every((y, k) => y === want[k]) && L.every((y, k) => k === 0 || w[L[k - 1]] >= w[y]);
    });
    add('trie', nodesOk && listsOk && res.entries === Y.length * (res.ell + 1), `${res.order.length} nodes, ${res.entries} list entries = |Y|(ℓ+1)`);
    // Lemma 4.1 on every non-adjacent pair
    const P = pairs(inst, res);
    const l8 = P.every(p => p.adjacent || (p.extendable === (p.first !== null && p.bit === '0') && (!p.extendable || p.k === p.first)));
    add('Lemma 4.1', l8, 'on all the non-adjacent pairs of X × Y');
    // Lemma 4.2 for every x and every position i
    let l9 = true;
    res.walks.forEach(W => {
      for (let i = 1; i <= res.ell; i++) {
        const Yi = P.filter(p => p.x === W.x && p.extendable && p.k === i).map(p => p.y);
        const q = W.queries.find(q => q.i === i);
        if (q && q.rec !== null && !Yi.includes(q.rec)) l9 = false;
        if (Yi.length) {
          if (!q || q.rec === null) l9 = false;
          else if (Yi.some(y => w[y] > w[q.rec])) l9 = false;
        }
      }
    });
    add('Lemma 4.2', l9, 'every recorded vertex is in Y_i(x), and a heaviest vertex of every non-empty Y_i(x) is recorded');
    // validity of R, skips
    add('recorded triples', res.R.every(r => !has(r.x, r.y) && !has(r.x, r.z) && !has(r.y, r.z)), `${res.R.length} recorded, all stable`);
    add('skips', res.skips <= res.eXY, `${res.skips} skips ≤ e(X,Y) = ${res.eXY}`);
    // result vs exhaustive enumeration
    const brute = enumerate(inst);
    const resOk = brute.top === null ? res.best === null
      : res.best !== null && res.best.weight === brute.top && brute.optimal.some(t => t.x === res.best.x && t.y === res.best.y && t.z === res.best.z);
    add('result', resOk, `${brute.count} triples of X × Y × Z enumerated, ${brute.all.length} stable; maximum ${brute.top === null ? 'none' : brute.top}`);
    const best = P.filter(p => p.extendable).reduce((m, p) => (m === null || p.weight > m ? p.weight : m), null);
    add('pairs table', best === brute.top, 'the heaviest triple {x, y, z_k(x,y)} over the extendable pairs has maximum weight');
    return {ok: checks.every(c => c.ok), checks, brute, pairs: P, pre};
  }

  // ------------------------------------------------------------------ data of the Supplementary Information
  // Section S1.3, Figure S4: 12 vertices, 37 edges; X, Y, Z cliques. TikZ coordinates of the figure; w: weight label
  // offsets of the figure.
  const SI_TRIE = {
    ids: ['x1', 'x2', 'x3', 'y1', 'y2', 'y3', 'y4', 'z1', 'z2', 'z3', 'z4', 'z5'],
    X: ['x1', 'x2', 'x3'], Y: ['y1', 'y2', 'y3', 'y4'], Z: ['z1', 'z2', 'z3', 'z4', 'z5'],
    edges: ('x1-x2 x1-x3 x2-x3 y1-y2 y1-y3 y1-y4 y2-y3 y2-y4 y3-y4 ' +
      'z1-z2 z1-z3 z1-z4 z1-z5 z2-z3 z2-z4 z2-z5 z3-z4 z3-z5 z4-z5 ' +
      'x1-z1 x1-z5 x2-z1 x2-z3 x2-z4 x2-z5 x3-z3 x3-z4 x3-z5 ' +
      'y1-z2 y2-z5 y3-z1 y3-z2 y3-z3 y3-z4 x1-y2 x2-y2 x3-y2'),
    w: {x1: 6, x2: 5, x3: 1, y1: 7, y2: 3, y3: 2, y4: 1, z1: 10, z2: 8, z3: 6, z4: 4, z5: 2},
    pos: {x1: [0, 1.3], x2: [0, 0], x3: [0, -1.3], z1: [3.6, 2.4], z2: [3.6, 1.2], z3: [3.6, 0], z4: [3.6, -1.2], z5: [3.6, -2.4],
      y1: [7.2, 1.8], y2: [7.2, 0.6], y3: [7.2, -0.6], y4: [7.2, -1.8]},
    wpos: {x1: [0, -0.56], x2: [0, -0.56], x3: [0, -0.56], y1: [0.6, 0], y2: [0.44, 0.44], y3: [0.6, 0], y4: [0.6, 0],
      z1: [0.5, 0.42], z2: [0.5, 0.42], z3: [0.5, 0.42], z4: [0.5, 0.42], z5: [0.5, -0.42]},
    // the three edges x_j y_2 of the figure, drawn as orthogonal paths above the picture (TikZ points)
    routes: {
      'x1-y2': [[0, 1.3, 'north'], [0, 3.45], [8.45, 3.45], [8.45, 0.6 + 0.1], [7.2, 0.6 + 0.1]],
      'x2-y2': [[0, 0, 'west'], [-0.95, 0], [-0.95, 3.85], [8.85, 3.85], [8.85, 0.6], [7.2, 0.6]],
      'x3-y2': [[0, -1.3, 'west'], [-1.35, -1.3], [-1.35, 4.25], [9.25, 4.25], [9.25, 0.45], [7.2, 0.6 - 0.1]]
    },
    // Figure S7: coordinates of the nodes of the trie (TikZ), keyed by string
    trie: {'': [3.2, 0], '0': [1.8, -1], '1': [4.6, -1], '00': [0.65, -2], '01': [2.9, -2], '11': [4.6, -2],
      '000': [0.65, -3], '010': [2.9, -3], '111': [4.6, -3], '0000': [0.65, -4], '0100': [2.9, -4], '1111': [4.6, -4],
      '00000': [0, -5], '00001': [1.3, -5], '01000': [2.9, -5], '11110': [4.6, -5]}
  };
  // Sections S1.2 and S1.4: the running example G (11 vertices, 19 edges), weights of Figure S2, coordinates of \graphG.
  const SI_G = {
    ids: ['s', 't', 'a1', 'a2', 'b1', 'b2', 'b3', 'c1', 'c2', 'u', "u'"],
    edges: "s-a1 s-a2 s-b1 s-b2 s-b3 t-a1 t-a2 t-c1 t-c2 a1-b1 a1-b2 a1-c1 a2-b3 a2-c2 b1-b2 b1-c1 b3-u u-u' u'-c2",
    w: {s: 11, t: 10, a1: 4, a2: 12, b1: 8, b2: 7, b3: 3, c1: 6, c2: 5, u: 2, "u'": 1},
    pos: {s: [-3.2, 0], t: [3.2, 0], a1: [0, 1.7], a2: [0, -1.7], b1: [-2.8, 3.5], b2: [-2.0, 1.7], b3: [-2.8, -3.3],
      c1: [2.8, 3.5], c2: [2.8, -3.3], u: [-1.4, -4.9], "u'": [1.4, -4.9]},
    wpos: {s: [-0.88, 0], t: [0.88, 0], a1: [0, -0.8], a2: [0, 0.8], b1: [-0.8, 0], b2: [0.5, 0.72], b3: [-0.8, 0],
      c1: [0.8, 0], c2: [0.8, 0], u: [-0.8, 0], "u'": [0.8, 0]},
    W: ['a1', 'a2'], Fs: ['b1', 'b2', 'b3'], Ft: ['c1', 'c2'], SF: ['u', "u'"], ahat: 'a1',
    // Figure S9: the trie of the first call (Z = Z_1 = {b_1, b_2})
    trie1: {'': [1.5, 0], '0': [0.5, -1], '1': [2.5, -1], '00': [0.5, -2], '10': [2.0, -2]}
  };
  // the two calls of Section S1.4: X = W_T(s,t), Y = F_T(t), Z = Z_1 = F_T(s) ∩ N(a_1) or Z_2 = F_T(s) \ N(a_1)
  function c4Calls(w) {
    const G = SI_G, base = {ids: G.ids, edges: G.edges, w: w || G.w, X: G.W, Y: G.Ft};
    const g0 = makeInstance({...base, X: [], Y: [], Z: []});
    const a = g0.idx.get(G.ahat);
    const Z1 = G.Fs.filter(b => g0.has(a, g0.idx.get(b))), Z2 = G.Fs.filter(b => !g0.has(a, g0.idx.get(b)));
    return {Z1, Z2, calls: [makeInstance({...base, Z: Z1}), makeInstance({...base, Z: Z2})]};
  }

  return {LINE, PSEUDOCODE, makeInstance, withWeights, texName, preconditions, run, pairs, enumerate, verify, sortDesc, SI_TRIE, SI_G, c4Calls};
})();
