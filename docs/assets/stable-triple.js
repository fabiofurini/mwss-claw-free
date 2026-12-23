// Example 1 (Supplementary Information, Sections S1.1-S1.2): the algorithm MaxStableTriple on the 11-vertex running
// example. Every step is recomputed in the browser from the current weights by MWSS.alg (Lemma 3.1, Definition 3.1,
// Lemma 3.2, Definition 3.2 with C4 by two calls of ComplementaryTrie, Proposition 3.1), and the result is checked by
// enumerating all the stable pairs and triples.
(() => {
  'use strict';
  const M = window.MWSS, A = M.alg, D = M.EX1;
  const ids = D.vertices.map(v => v.id), G = A.makeGraph(ids, D.edges);
  const label0 = Object.fromEntries(D.vertices.map(v => [v.id, v.label]));
  let label = {...label0};   // current names: s and t become s_0 and t_0 when the optimal pair is not {s, t}
  const tagPos = Object.fromEntries(D.vertices.map(v => [v.id, v.tag]));
  const X = (s, ...v) => M.tex(String.raw(s, ...v));            // X`\Fs` -> typeset formula
  const nm = i => M.texLabel(label[ids[i]]);                     // TeX name of vertex i
  const setT = L => L.length ? '\\{' + L.map(nm).join(', ') + '\\}' : '\\emptyset';
  const f = x => M.fmt(x);
  // weight sums are floats: equal up to a relative tolerance (decimal weights such as 8.3 + 18.2)
  const eq = (a, b) => a === b || (a !== null && b !== null && Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(a), Math.abs(b)));
  const N = id => G.idx.get(id);
  const sameSet = (a, b) => a.length === b.length && [...a].sort().join() === [...b].sort().join();

  // ---- weights and the live computation
  let w = ids.map(id => D.weights[id]), R = null, CHECK = null, valid = true;
  // shareable weights: page.html#w=11,10,4,... (in the order of the vertices)
  const hw = M.getHashParam && M.getHashParam('w');
  if (hw) { const a = hw.split(',').map(Number); if (a.length === ids.length && a.every(Number.isFinite)) w = a; }
  function compute() {
    R = A.maxStableTriple(G, w);
    const B2 = A.bestStable(G, w, 2), B3 = A.bestStable(G, w, 3);
    let bf = null, bfCount = 0;
    if (R.part) R.part.W.forEach(a => R.part.Fs.forEach(b => R.part.Ft.forEach(c => { bfCount++; if (A.isStable(G, [a, b, c])) { const x = A.weightOf(w, [a, b, c]); if (bf === null || x > bf) bf = x; } })));
    const c4 = R.cand && R.cand.C4 ? R.cand.C4.weight : null;
    CHECK = {
      claw: A.findClaw(G), B2, B3, bf, bfCount,
      pairOk: R.T && eq(R.T.weight, B2.weight),
      tripleOk: R.best ? (A.isStable(G, R.best.set) && eq(R.best.weight, B3.weight)) : B3.count === 0,
      c4Ok: eq(bf, c4),
      cliquesOk: A.isClique(G, R.Z1 || []) && A.isClique(G, R.Z2 || [])
    };
    label = {...label0};
    if (R.T && !(ids[R.s] === 's' && ids[R.t] === 't')) { label.s = 's_0'; label.t = 't_0'; }
    if (typeof view !== 'undefined') view.setLabels(label);
  }

  // ---- the figure
  const svg = document.getElementById('graph');
  const inputs = {};
  const view = M.createGraph(svg, {
    vertices: D.vertices, edges: D.edges, unit: 54, pad: 18, r: 21, extent: D.extent,
    title: 'The running example: a claw-free graph with 11 vertices and 19 edges',
    onVertexClick: id => { const el = inputs[id]; if (el) { el.focus(); el.select(); } }
  });
  M.legend(document.getElementById('legend'), ['s', 't', 'fs', 'ft', 'w', 'sf', 'focus', 'ring', 'conflict']);

  // roles: tags "s" and "t" when the optimal pair is not the pair of vertices named s and t in the paper
  const rolesDiffer = () => R.T && !(ids[R.s] === 's' && ids[R.t] === 't');
  const roleTags = (tags = {}) => {
    if (rolesDiffer()) { tags[ids[R.s]] = {text: 's', kind: 's', pos: tagPos[ids[R.s]]}; tags[ids[R.t]] = {text: 't', kind: 't', pos: tagPos[ids[R.t]]}; }
    return tags;
  };
  const partClasses = () => {
    const c = {}; c[ids[R.s]] = 's'; c[ids[R.t]] = 't';
    R.part.Fs.forEach(v => { c[ids[v]] = 'fs'; }); R.part.Ft.forEach(v => { c[ids[v]] = 'ft'; });
    R.part.W.forEach(v => { c[ids[v]] = 'w'; }); R.part.SF.forEach(v => { c[ids[v]] = 'sf'; });
    return c;
  };
  const nonEdges = (L, kind = 'sel') => {
    const out = [];
    for (let a = 0; a < L.length; a++) for (let b = a + 1; b < L.length; b++) if (!G.has(L[a], L[b])) out.push({a: ids[L[a]], b: ids[L[b]], kind});
    return out;
  };
  const rolesNote = () => rolesDiffer()
    ? `<p class="small muted">With these weights the optimal pair is not the pair named \\(s,t\\) in the Supplementary Information. The vertices named \\(s\\) and \\(t\\) there are shown as \\(s_0\\) and \\(t_0\\), and the tags <span class="chip v-s">s</span> and <span class="chip v-t">t</span> mark the roles: \\(s=${nm(R.s)}\\), the heavier vertex of the pair, and \\(t=${nm(R.t)}\\).</p>` : '';
  const pairTable = (pairs, best) => pairs.length
    ? `<table><thead><tr><th>Non-adjacent pair</th><th class="num">Weight</th></tr></thead><tbody>${pairs.map(p =>
      `<tr${best && p === best ? ' class="best"' : ''}><td>\\(${setT(p.pair)}\\)</td><td class="num">${f(p.weight)}</td></tr>`).join('')}</tbody></table>` : '';

  // ---- the steps
  const steps = [
    {title: 'The graph and its weights', ref: 'SI Section S1.1, Figure S2', show() {
      view.setState({});
      return `<p>The running example \\(G\\) has \\(n=${G.n}\\) vertices and \\(m=${G.m}\\) edges. The number next to each vertex is its weight. You can change the weights in the panel of the weights; every step is then recomputed.</p>
        <p>${CHECK.claw ? `<strong>Not claw-free:</strong> \\(${nm(CHECK.claw[0])}\\) has three pairwise non-adjacent neighbours.` : `\\(G\\) is claw-free: no vertex has three pairwise non-adjacent neighbours. <span class="live-tag">checked in your browser on every vertex</span>`}</p>
        <p>The problem <em>Max Stable Triple</em> asks for a stable set with three vertices of maximum weight. The algorithm of Section 4.4 first computes an optimal pair, then four candidate triples.</p>`;
    }},
    {title: 'A heaviest vertex h, and case (i) of Lemma 3.1', titleHTML: `A heaviest vertex ${X`h`}, and case (i) of Lemma 3.1`, ref: 'Lemma 3.1 (i)', show() {
      const L = R.lemma3, h = L.h, tags = {}, cls = {};
      cls[ids[h]] = 'dark'; tags[ids[h]] = {text: 'h', kind: '', pos: tagPos[ids[h]]};
      L.outside.forEach(v => { cls[ids[v]] = cls[ids[v]] || ''; });
      const st = {classes: cls, tags};
      if (L.hp !== null) { cls[ids[L.hp]] = 'focus'; tags[ids[L.hp]] = {text: "h'", kind: 'focus', pos: tagPos[ids[L.hp]]}; st.rings = {[ids[h]]: 'pair', [ids[L.hp]]: 'pair'}; st.lines = [{a: ids[h], b: ids[L.hp], kind: 'pair'}]; }
      // fade the neighbours of h: they cannot be h'
      L.Nh.forEach(v => { cls[ids[v]] = 'fade'; });
      view.setState(st);
      return `<p>A heaviest vertex is \\(h=${nm(h)}\\), of weight ${f(w[h])}. Lemma 3.1 says that some optimal pair is either \\(\\{h,h'\\}\\), with \\(h'\\) a heaviest vertex of \\(V\\setminus N[h]\\), or a pair of non-adjacent vertices of \\(N(h)\\).</p>
        ${L.hp !== null ? `<p>Case (i). The vertices non-adjacent to \\(h\\) are \\(${setT(L.outside)}\\). The heaviest of them is \\(h'=${nm(L.hp)}\\), of weight ${f(w[L.hp])}, so case (i) gives the pair <span class="calc">\\(${setT(L.caseI.pair)}\\), of weight ${f(w[h])} + ${f(w[L.hp])} = <strong>${f(L.caseI.weight)}</strong></span>.</p>`
          : `<p>Case (i). Every vertex is adjacent to \\(h\\), so case (i) gives no pair.</p>`}
        <p class="small muted">The neighbours of \\(h\\) are greyed out: they cannot be \\(h'\\).</p>`;
    }},
    {title: 'Case (ii) of Lemma 3.1: pairs inside N(h)', titleHTML: `Case (ii) of Lemma 3.1: pairs inside ${X`N(h)`}`, ref: 'Lemma 3.1 (ii)', show() {
      const L = R.lemma3, h = L.h, cls = {}, tags = {};
      cls[ids[h]] = 'dark'; tags[ids[h]] = {text: 'h', pos: tagPos[ids[h]]};
      L.Nh.forEach(v => { cls[ids[v]] = 'focus'; });
      const st = {classes: cls, tags, fadeOthers: true};
      if (L.caseII) { st.rings = Object.fromEntries(L.caseII.pair.map(v => [ids[v], 'pair'])); st.lines = [{a: ids[L.caseII.pair[0]], b: ids[L.caseII.pair[1]], kind: 'pair'}]; }
      view.setState(st);
      return `<p>Case (ii). The neighbours of \\(h=${nm(h)}\\) are \\(N(h)=${setT(L.Nh)}\\). The algorithm scans the pairs of \\(N(h)\\) and keeps a heaviest pair of non-adjacent vertices.</p>
        ${pairTable(L.pairsII, L.caseII)}
        ${L.caseII ? `<p>Case (ii) gives \\(${setT(L.caseII.pair)}\\), of weight <strong>${f(L.caseII.weight)}</strong>.</p>` : `<p>\\(N(h)\\) is a clique, so case (ii) gives no pair.</p>`}
        <p class="small muted">In a claw-free graph, \\(N(h)\\) is a local set with \\(\\OO(\\sqrt m)\\) vertices (Lemma 2.1), so this scan takes \\(\\OO(m+1)\\) time.</p>`;
    }},
    {title: 'The optimal pair T = {s, t}', titleHTML: `The optimal pair ${X`T=\{s,t\}`}`, ref: 'Lemma 3.1', show() {
      const L = R.lemma3, cls = {}, T = R.T.pair;
      cls[ids[R.s]] = 's'; cls[ids[R.t]] = 't';
      view.setState({classes: cls, rings: T.map(v => ids[v]), lines: [{a: ids[R.s], b: ids[R.t], kind: 'nonedge'}], tags: roleTags(), fadeOthers: true});
      const inT = T.includes(L.h);
      return `<p>The heavier of the two pairs is optimal: ${L.caseI ? `case (i) weighs ${f(L.caseI.weight)}` : 'case (i) gives no pair'} and ${L.caseII ? `case (ii) weighs ${f(L.caseII.weight)}` : 'case (ii) gives no pair'}. Hence
        <span class="calc">\\(T=${setT([R.s, R.t])}\\), of weight <strong>${f(R.T.weight)}</strong></span>${inT ? '.' : `, and it does not contain the heaviest vertex \\(h=${nm(L.h)}\\).`}</p>
        <p>We call \\(s\\) and \\(t\\) its two vertices (\\(s\\) the heavier one, a convention of this page; the definitions are symmetric).</p>
        ${rolesNote()}
        <p><span class="live-tag">Checked in your browser</span> the maximum weight over all ${CHECK.B2.count} stable pairs of \\(G\\) is ${f(CHECK.B2.weight)}${CHECK.pairOk ? ', the weight of \\(T\\).' : `, <strong>not</strong> the weight of \\(T\\).`}</p>`;
    }},
    {title: 'The partition induced by T', titleHTML: `The partition induced by ${X`T`}`, ref: 'Definition 3.1', show() {
      const P = R.part, tags = roleTags();
      if (R.u !== null) tags[ids[R.u]] = {text: 'u', kind: '', pos: tagPos[ids[R.u]]};
      view.setState({classes: partClasses(), tags, lines: [{a: ids[R.s], b: ids[R.t], kind: 'nonedge'}]});
      return `<p>The other vertices are split by their neighbours in \\(T\\):</p>
        <ul>
          <li><span class="chip v-fs">\\(\\Fs=N(s)\\setminus N(t)\\)</span> \\(=${setT(P.Fs)}\\), free vertices of \\(s\\);</li>
          <li><span class="chip v-ft">\\(\\Ft=N(t)\\setminus N(s)\\)</span> \\(=${setT(P.Ft)}\\), free vertices of \\(t\\);</li>
          <li><span class="chip v-w">\\(\\Wst=N(s)\\cap N(t)\\)</span> \\(=${setT(P.W)}\\), bound vertices;</li>
          <li><span class="chip v-sf">\\(\\SF=V\\setminus(N[s]\\cup N[t])\\)</span> \\(=${setT(P.SF)}\\), superfree vertices.</li>
        </ul>
        <p>${R.u !== null ? `The vertex \\(u\\) of the algorithm, a heaviest superfree vertex, is \\(${nm(R.u)}\\), of weight ${f(w[R.u])}.` : `\\(\\SF\\) is empty, so \\(u\\) is not defined.`} No edge joins \\(\\Wst\\) and \\(\\SF\\): a bound vertex adjacent to a superfree vertex would have three neighbours in a stable set, against Eq. (1).</p>
        ${rolesNote()}`;
    }},
    {title: 'A bound vertex splits F_T(s) into two cliques', titleHTML: `A bound vertex splits ${X`\Fs`} into two cliques`, ref: 'Lemma 3.2', show() {
      const P = R.part, cls = partClasses(), tags = roleTags();
      P.SF.forEach(v => { cls[ids[v]] = 'sf fade'; });
      if (R.ahat === null) {
        view.setState({classes: cls, tags});
        return `<p>\\(\\Wst\\) is empty: candidate \\(C_4\\) is not defined, and \\(\\Fs\\) need not be split.</p>${rolesNote()}`;
      }
      tags[ids[R.ahat]] = {text: '\u00e2', kind: 'w', pos: tagPos[ids[R.ahat]]};
      const boxes = [];
      if (R.Z1.length) boxes.push({ids: R.Z1.map(v => ids[v]), label: 'Z_1', kind: 's', margin: 8});
      if (R.Z2.length) boxes.push({ids: R.Z2.map(v => ids[v]), label: 'Z_2', kind: 's', margin: 8, labelPos: 'bottom'});
      view.setState({classes: cls, tags, boxes});
      return `<p>Choose any bound vertex, here the first one, \\(\\hat a=${nm(R.ahat)}\\). By Lemma 3.2, in a claw-free graph the sets
        \\[Z_1=\\Fs\\cap N(\\hat a)=${setT(R.Z1)},\\]\\[Z_2=\\Fs\\setminus N(\\hat a)=${setT(R.Z2)}\\]
        are cliques. ${CHECK.cliquesOk ? '<span class="live-tag">both checked in your browser</span>' : '<strong>Check failed: one of them is not a clique.</strong>'}</p>
        <p>Two non-adjacent vertices of \\(\\Fs\\) both adjacent to \\(\\hat a\\) would give the claw \\((\\hat a:b,b',t)\\); both non-adjacent to \\(\\hat a\\), the claw \\((s:\\hat a,b,b')\\). The procedure that computes \\(C_4\\) needs one of its three sets to be a clique.</p>${rolesNote()}`;
    }},
    candStep('C1', 'Candidate C1: keep both vertices of T', `Candidate ${X`C_1`}: keep both vertices of ${X`T`}`, 'Definition 3.2 (C1)'),
    candStep('C2', 'Candidate C2: replace t by two free neighbours of t', `Candidate ${X`C_2`}: replace ${X`t`} by two of its free neighbours`, 'Definition 3.2 (C2)'),
    candStep('C3', 'Candidate C3: replace s by two free neighbours of s', `Candidate ${X`C_3`}: replace ${X`s`} by two of its free neighbours`, 'Definition 3.2 (C3)'),
    {title: 'Candidate C4: replace both vertices of T', titleHTML: `Candidate ${X`C_4`}: replace both vertices of ${X`T`}`, ref: 'Definition 3.2 (C4), Algorithm 1, SI Section S1.4', show() {
      const P = R.part, cls = partClasses(), tags = roleTags(), c4 = R.cand.C4;
      cls[ids[R.s]] = 's fade'; cls[ids[R.t]] = 't fade'; P.SF.forEach(v => { cls[ids[v]] = 'sf fade'; });
      const st = {classes: cls, tags, edges: {}};
      // the heaviest vertices of the three sets, and the edges that block them
      let naive = '';
      if (P.W.length && P.Fs.length && P.Ft.length) {
        const a = A.heaviest(w, P.W), b = A.heaviest(w, P.Fs), c = A.heaviest(w, P.Ft), trio = [a, b, c];
        const blocked = [[a, b], [a, c], [b, c]].filter(([x, y]) => G.has(x, y));
        blocked.forEach(([x, y]) => { st.edges[ids[x] + '|' + ids[y]] = 'conflict'; });
        naive = blocked.length
          ? `<p>The heaviest vertices of the three sets, \\(${setT(trio)}\\), weigh ${f(A.weightOf(w, trio))} together, but they are not stable: ${blocked.map(([x, y]) => `\\(${nm(x)}\\sim ${nm(y)}\\)`).join(', ')} (red). The three choices are not independent.</p>`
          : `<p>Here the heaviest vertices of the three sets, \\(${setT(trio)}\\), happen to be stable.</p>`;
      }
      if (c4) { st.rings = c4.set.map(v => ids[v]); st.lines = nonEdges(c4.set); }
      const boxes = [];
      if (R.Z1.length) boxes.push({ids: R.Z1.map(v => ids[v]), label: 'Z_1', kind: 's', margin: 8});
      if (R.Z2.length) boxes.push({ids: R.Z2.map(v => ids[v]), label: 'Z_2', kind: 's', margin: 8, labelPos: 'bottom'});
      st.boxes = boxes;
      view.setState(st);
      const calls = R.calls.map((c, j) => callHTML(c, j + 1)).join('');
      return `<p>\\(C_4\\) is a stable triple of maximum weight with one vertex in each of \\(\\Wst\\), \\(\\Fs\\) and \\(\\Ft\\). Its three vertices are subject to three non-adjacency constraints.</p>
        ${naive}
        ${R.ahat === null ? '<p>\\(\\Wst\\) is empty, so \\(C_4\\) is not defined.</p>' : `<p>The algorithm calls the procedure <em>ComplementaryTrie</em> twice, with \\(X=\\Wst\\), \\(Y=\\Ft\\) and \\(Z=Z_1\\), then \\(Z=Z_2\\). <span class="live-tag">run in your browser</span></p>${calls}
        <p>${c4 ? `Hence \\(C_4=${setT(c4.set)}\\), of weight <strong>${f(c4.weight)}</strong>.` : 'Neither call records a triple, so \\(C_4\\) is not defined.'}</p>
        <p class="small muted">Cross-check by brute force over the ${CHECK.bfCount} triples of \\(\\Wst\\times\\Fs\\times\\Ft\\): ${CHECK.bf === null ? 'no stable triple' : 'maximum ' + f(CHECK.bf)}. ${CHECK.c4Ok ? 'Same result.' : '<strong>Different result.</strong>'} Section S1.3 of the Supplementary Information (Example 2 on this site) follows the procedure in detail.</p>`}
        ${rolesNote()}`;
    }},
    {title: 'The heaviest candidate is an optimal triple', ref: 'Proposition 3.1', show() {
      const C = R.cand, rows = ['C1', 'C2', 'C3', 'C4'].map(k => {
        const c = C[k];
        return `<tr${k === R.bestName ? ' class="best"' : ''}><td>\\(C_${k[1]}\\)</td><td>${c ? `\\(${setT(c.set)}\\)` : 'not defined'}</td><td class="num">${c ? f(c.weight) : '–'}</td></tr>`;
      }).join('');
      const st = {classes: partClasses(), tags: roleTags()};
      if (R.best) { st.rings = R.best.set.map(v => ids[v]); st.lines = nonEdges(R.best.set); }
      view.setState(st);
      return `<table><thead><tr><th>Candidate</th><th>Triple</th><th class="num">Weight</th></tr></thead><tbody>${rows}</tbody></table>
        <p>${R.best ? `The heaviest defined candidate is \\(C_${R.bestName[1]}=${setT(R.best.set)}\\), of weight <strong>${f(R.best.weight)}</strong>. By Proposition 3.1, it is an optimal triple of \\(G\\)${R.best.set.some(v => v === R.s || v === R.t) ? '.' : ', although it contains no vertex of the optimal pair.'}` : 'No candidate is defined, so \\(G\\) has no stable triple.'}</p>
        <p><span class="live-tag">Checked in your browser</span> the maximum weight over all ${CHECK.B3.count} stable triples of \\(G\\) (out of ${G.n * (G.n - 1) * (G.n - 2) / 6} triples of vertices) is ${f(CHECK.B3.weight)}${CHECK.tripleOk ? ', the weight of the triple returned by the algorithm.' : '. <strong>The algorithm returned a different weight.</strong>'}</p>`;
    }}
  ];

  function candStep(k, title, titleHTML, ref) {
    const j = k[1];
    return {title, titleHTML, ref, show() {
      const P = R.part, c = R.cand[k], cls = partClasses(), tags = roleTags();
      const st = {classes: cls, tags};
      Object.keys(cls).forEach(id => { cls[id] += ' fade'; });
      let body = '';
      if (k === 'C1') {
        if (c) { c.set.forEach(v => { cls[ids[v]] = cls[ids[v]].replace(' fade', ''); }); tags[ids[R.u]] = {text: 'u', pos: tagPos[ids[R.u]]}; }
        body = c ? `<p>\\(C_1=\\{s,t,u\\}=${setT(c.set)}\\): the optimal pair together with a heaviest superfree vertex. Its weight is <span class="calc">${c.set.map(v => f(w[v])).join(' + ')} = <strong>${f(c.weight)}</strong></span>.</p>`
          : `<p>\\(\\SF\\) is empty, so \\(C_1\\) is not defined.</p>`;
      } else {
        const keep = k === 'C2' ? R.s : R.t, Fset = k === 'C2' ? P.Ft : P.Fs, hp = k === 'C2' ? R.hpFt : R.hpFs;
        cls[ids[keep]] = cls[ids[keep]].replace(' fade', '');
        Fset.forEach(v => { cls[ids[v]] = cls[ids[v]].replace(' fade', ''); });
        const Fn = k === 'C2' ? '\\Ft' : '\\Fs', kn = k === 'C2' ? 's' : 't';
        body = `<p>\\(C_${j}\\) is the vertex \\(${kn}\\) together with a heaviest pair of non-adjacent vertices of \\(${Fn}=${setT(Fset)}\\). These vertices are not adjacent to \\(${kn}\\), by definition of \\(${Fn}\\).</p>
          ${pairTable(hp.pairs, hp.best)}
          ${c ? `<p>Hence \\(C_${j}=${setT(c.set)}\\), of weight <span class="calc">${c.set.map(v => f(w[v])).join(' + ')} = <strong>${f(c.weight)}</strong></span>.</p>` : `<p>\\(${Fn}\\) has no two non-adjacent vertices, so \\(C_${j}\\) is not defined.</p>`}`;
      }
      if (c) { st.rings = c.set.map(v => ids[v]); st.lines = nonEdges(c.set); }
      view.setState(st);
      return body + `<p class="small muted">${k === 'C1' ? 'An elementary scan: \\(u\\) was found with the partition.' : 'An elementary scan of the pairs of a local set, in \\(\\OO(m+1)\\) time.'}</p>${rolesNote()}`;
    }};
  }

  function callHTML(c, j) {
    if (!c.Z.length) return `<p><strong>Call ${j}</strong>: \\(Z_${j}\\) is empty, no triple.</p>`;
    const zs = c.Z.map((z, i) => `z_{${i + 1}}=${nm(z)}`).join(',\\ ');
    const strings = [...c.chi.entries()].map(([v, s]) => `\\(\\chi_{${nm(v)}}=\\)<code>${s}</code>`).join(', ');
    const walks = c.walks.map(wk => {
      const parts = [];
      wk.events.forEach(e => {
        if (e.type === 'query') {
          let t = `at position ${e.i} it queries node <code>${e.node}</code>`;
          if (e.skipped.length) t += ` and skips \\(${e.skipped.map(nm).join(', ')}\\) (adjacent to \\(${nm(wk.x)}\\))`;
          t += e.record !== null ? ` and records \\(${setT([wk.x, e.record, c.Z[e.i - 1]])}\\), of weight ${f(A.weightOf(w, [wk.x, e.record, c.Z[e.i - 1]]))}` : ', with no record';
          parts.push(t);
        } else if (e.type === 'stop') parts.push(`at position ${e.i} it stops, since the main-path child <code>${e.node}</code> is absent`);
      });
      return `<li>walk of \\(${nm(wk.x)}\\), \\(\\chi=\\)<code>${wk.chi}</code>: ${parts.length ? parts.join('; ') : 'no query'}.</li>`;
    }).join('');
    return `<p><strong>Call ${j}</strong>, \\(Z=Z_${j}\\) sorted by weight: \\(${zs}\\). Strings: ${strings}.</p><ul>${walks}</ul>
      <p>${c.best ? `Best recorded triple: \\(${setT([c.best.x, c.best.z, c.best.y])}\\), of weight ${f(c.best.weight)}.` : 'No triple recorded.'}</p>`;
  }

  // ---- weight editor
  const box = document.getElementById('weights');
  D.vertices.forEach(v => {
    const lab = document.createElement('label');
    lab.innerHTML = `<span class="vn">${M.tex(M.texLabel(v.label))}</span>`;
    const inp = document.createElement('input');
    inp.type = 'number'; inp.step = 'any'; inp.value = w[ids.indexOf(v.id)]; inp.inputMode = 'decimal';
    inp.setAttribute('aria-label', 'Weight of vertex ' + M.plainLabel(v.label));
    inp.addEventListener('input', update);
    lab.appendChild(inp); box.appendChild(lab); inputs[v.id] = inp;
  });
  const status = document.getElementById('status');
  function readWeights() {
    let ok = true;
    const nw = ids.map((id, i) => {
      const s = inputs[id].value.trim(), x = s === '' ? NaN : Number(s);
      const bad = !Number.isFinite(x);
      inputs[id].classList.toggle('invalid', bad);
      inputs[id].classList.toggle('changed', !bad && x !== D.weights[id]);
      if (bad) ok = false;
      return bad ? w[i] : x;
    });
    return ok ? nw : null;
  }
  function update() {
    const nw = readWeights();
    if (!nw) {
      valid = false;
      status.className = 'status wait';
      status.textContent = 'Enter a number in every field. The figure keeps the last valid weights.';
      return;
    }
    valid = true; w = nw;
    refresh();
  }
  function refresh() {
    compute();
    const changed = new Set(ids.filter((id, i) => w[i] !== D.weights[id]));
    M.setHashParam('w', changed.size ? w.join(',') : null);
    view.setWeights(Object.fromEntries(ids.map((id, i) => [id, w[i]])), {changed});
    player.refresh();
    writeStatus(changed.size === 0);
    writeCompare(changed.size === 0);
  }
  function writeStatus(isDefault) {
    const ok = CHECK.pairOk && CHECK.tripleOk && CHECK.c4Ok && !CHECK.claw;
    status.className = 'status' + (ok ? '' : ' bad');
    const tr = R.best ? `\\(${setT(R.best.set)}\\), of weight ${f(R.best.weight)}` : 'no triple';
    status.innerHTML = ok
      ? `<strong>Checked exactly in your browser.</strong> The algorithm returns ${tr}. Enumerating all ${CHECK.B3.count} stable triples and all ${CHECK.B2.count} stable pairs gives the same maximum weights, ${f(CHECK.B3.weight)} and ${f(CHECK.B2.weight)}. ${isDefault ? 'These are the weights of the paper.' : 'Weights edited.'} Nothing is uploaded.`
      : `<strong>Check failed.</strong> The algorithm and the enumeration disagree for these weights. Please report the weights.`;
    M.math(status);
    document.getElementById('k-pair').textContent = f(R.T.weight);
    document.getElementById('k-triple').textContent = R.best ? f(R.best.weight) : '–';
    document.getElementById('k-np').textContent = CHECK.B2.count;
    document.getElementById('k-nt').textContent = CHECK.B3.count;
  }

  // ---- comparison with the values printed in the Supplementary Information
  function writeCompare(isDefault) {
    const S = D.si, tb = document.getElementById('compare');
    const sT = L => '\\(' + (L.length ? '\\{' + L.map(id => M.texLabel(label0[id])).join(', ') + '\\}' : '\\emptyset') + '\\)';
    const liveT = L => '\\(' + setT(L) + '\\)';
    const idsOf = L => L.map(v => ids[v]);
    const cand = k => R.cand[k] ? [idsOf(R.cand[k].set), R.cand[k].weight] : null;
    const rows = [
      ['Heaviest vertex \\(h\\)', sT([S.h]), liveT([R.lemma3.h]), ids[R.lemma3.h] === S.h],
      ['Case (i) of Lemma 3.1', `${sT([S.h, S.hp])}, ${S.caseI}`, R.lemma3.caseI ? `${liveT(R.lemma3.caseI.pair)}, ${f(R.lemma3.caseI.weight)}` : '–', R.lemma3.caseI && R.lemma3.caseI.weight === S.caseI && sameSet(idsOf(R.lemma3.caseI.pair), [S.h, S.hp])],
      ['Case (ii) of Lemma 3.1', `${sT(S.pair)}, ${S.caseII}`, R.lemma3.caseII ? `${liveT(R.lemma3.caseII.pair)}, ${f(R.lemma3.caseII.weight)}` : '–', R.lemma3.caseII && R.lemma3.caseII.weight === S.caseII && sameSet(idsOf(R.lemma3.caseII.pair), S.pair)],
      ['Optimal pair \\(T\\)', `${sT(S.pair)}, ${S.pairWeight}`, `${liveT(R.T.pair)}, ${f(R.T.weight)}`, R.T.weight === S.pairWeight && sameSet(idsOf(R.T.pair), S.pair)],
      ['\\(\\Wst\\)', sT(S.W), liveT(R.part.W), sameSet(idsOf(R.part.W), S.W)],
      ['\\(\\Fs\\)', sT(S.Fs), liveT(R.part.Fs), sameSet(idsOf(R.part.Fs), S.Fs)],
      ['\\(\\Ft\\)', sT(S.Ft), liveT(R.part.Ft), sameSet(idsOf(R.part.Ft), S.Ft)],
      ['\\(\\SF\\), and its heaviest vertex', `${sT(S.SF)}, heaviest \\(${M.texLabel(label0[S.u])}\\)`, `${liveT(R.part.SF)}${R.u !== null ? `, heaviest \\(${nm(R.u)}\\)` : ''}`, sameSet(idsOf(R.part.SF), S.SF) && R.u !== null && ids[R.u] === S.u],
      ['\\(Z_1\\), \\(Z_2\\) (Lemma 3.2)', `${sT(S.Z1)}, ${sT(S.Z2)}`, `${liveT(R.Z1)}, ${liveT(R.Z2)}`, sameSet(idsOf(R.Z1), S.Z1) && sameSet(idsOf(R.Z2), S.Z2)],
      ...['C1', 'C2', 'C3', 'C4'].map(k => {
        const c = cand(k);
        return [`\\(C_${k[1]}\\)`, `${sT(S[k][0])}, ${S[k][1]}`, c ? `${liveT(R.cand[k].set)}, ${f(c[1])}` : 'not defined', !!c && c[1] === S[k][1] && sameSet(c[0], S[k][0])];
      }),
      ['Optimal triple', `${sT(S.triple)}, ${S.tripleWeight}`, R.best ? `${liveT(R.best.set)}, ${f(R.best.weight)}` : '–', !!R.best && R.best.weight === S.tripleWeight && sameSet(idsOf(R.best.set), S.triple)]
    ];
    tb.innerHTML = rows.map(r => `<tr><td>${r[0]}</td><td>${r[1]}</td><td>${r[2]}</td><td>${r[3] ? '<span class="st live">same</span>' : `<span class="st ${isDefault ? 'bad' : 'prep'}">differs</span>`}</td></tr>`).join('');
    const allSame = rows.every(r => r[3]);
    document.getElementById('compare-note').innerHTML = isDefault
      ? (allSame ? 'With the weights of the paper, every value computed in your browser is the value printed in the Supplementary Information.' : '<strong>With the weights of the paper some values differ from the Supplementary Information.</strong>')
      : 'The weights have been edited, so the values computed in your browser need not coincide with those printed in the Supplementary Information. Use “Paper’s weights” to restore them.';
    M.math(tb);
  }

  document.getElementById('w-reset').addEventListener('click', () => { D.vertices.forEach(v => { inputs[v.id].value = D.weights[v.id]; }); update(); });
  document.getElementById('w-int').addEventListener('click', () => { D.vertices.forEach(v => { inputs[v.id].value = Math.floor(Math.random() * 21) - 5; }); update(); });

  compute();
  const changed0 = new Set(ids.filter((id, i) => w[i] !== D.weights[id]));
  readWeights();
  view.setWeights(Object.fromEntries(ids.map((id, i) => [id, w[i]])), {changed: changed0});
  const player = M.createPlayer({controls: document.getElementById('controls'), panel: document.getElementById('explain'), steps, interval: 5000});
  writeStatus(changed0.size === 0); writeCompare(changed0.size === 0);
})();
