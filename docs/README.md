# Editing the website

This folder is the companion website of the paper *A linear-time algorithm for the maximum-weight stable set problem in claw-free graphs with bounded stability number* (F. Ciccarelli, F. Furini, P. Nobili). It is a static site served by GitHub Pages from `/docs`: plain HTML, CSS and JavaScript, no build step, no external CDN, relative links only. `docs/.nojekyll` disables Jekyll.

All external links are in one file, `assets/links.js` (see below).

## Local preview

```sh
python3 -m http.server --directory docs 8000
# then open http://localhost:8000/
```

Opening the files directly (`file://`) also works.

## Structure

```
docs/
  index.html              home page (short): title and authors, FIG. 01 (running example, checkable), the three example
                          cards, main result, two compact contribution cards, Table 2, Lean summary, paper (links,
                          abstract in a closed <details>, BibTeX)
  results.html            Scientific results: three phases, the two contributions in full, why bounded alpha (Lemma 2,
                          Turán), notes on Table 2 and implications, why claw-free (Proposition 22)
  formalization.html      Lean formalization: results of the paper and their Lean proofs, results of the literature
                          assumed, routine steps assumed, verification and trusted base (aligned with the root README.md)
  stable-triple.html      Example 1: SI Sections S1.1–S1.2 (11-vertex graph, optimal pair, partition, C1–C4, Proposition 7)
  trie.html               Example 2: SI Sections S1.3–S1.4 (complementary trie: strings, trie, walks; two players)
  general.html            Example 3: SI Section S2 (14-vertex general example: strips, gadgets, G*, H, H+, Corollary 17)
  assets/
    style.css             house style (palette, typography, header, sections, explorer, status, footer) + framework styles
    site.js               shared by all pages: menu toggle, links.js wiring, KaTeX helpers, number formatting, BibTeX
    links.js              THE ONE PLACE for external links (paper, SI, arXiv id, repository, Lean, FORMALIZATION.md)
    graph.js              MWSS.createGraph (SVG graph view) and MWSS.legend
    player.js             MWSS.createPlayer (step player)
    mwss-algorithms.js    MWSS.alg: the procedures of Sections 3–4 of the paper + exhaustive enumeration (the checks)
    data-example1.js      MWSS.EX1: graph, layout, default weights and SI values of Example 1
    stable-triple.js      page script of Example 1
    trie-engine.js        MWSS.TRIE: instances of SI Sections S1.3–S1.4 and the step-by-step model of Algorithm 1 (tested in tests/)
    trie.js               page script of Example 2 (graph, trie view, strings grid, pseudocode, tables, two players)
    trie.css              page styles of Example 2
    general-engine.js     MWSS.GEN: the 14-vertex example of SI Section S2 (strips, boundary variants, G*, H, matchings; tested in tests/)
    general.js            page script of Example 3
    general.css           page styles of Example 3
    favicon.svg
    katex/                KaTeX v0.19.1, self-hosted: katex.min.js, katex.min.css, contrib/auto-render.min.js, fonts/*.woff2, LICENSE
```

## Links: `assets/links.js`

```js
window.MWSS_LINKS = { paper: "", si: "", arxivId: "", year: "", repository: "", lean: "", formalization: "" };
```

Every link to one of these targets is written as

```html
<a class="button primary" data-link="paper" data-empty="Paper: in preparation">Read the paper <span>→</span></a>
```

`site.js` gives it its `href` if the value is set (external URLs open in a new tab). If the value is empty, the element is replaced by a `<span>` with the same classes plus `is-pending`, showing the `data-empty` text (default "in preparation"): a muted label, never a dead link. When the paper is public, set `paper` (and `si`, `arxivId`, `year`): every paper link on every page, the BibTeX block (`<pre data-bibtex>`) and the hero button become live with no other edit. `repository`, `lean` and `formalization` point to the public repository.

Links to Lean declarations are written as

```html
<a data-lean="lean/MwssClawFree/Cost/Main.lean#L89"><code>main_theorem18</code></a>
```

with the same `file#Lline` targets as the README.md at the root of the repository. `site.js` prefixes the value with `repository` + `/blob/main/`; if `repository` is empty, the name is shown without a link.

References to statements are plain text ("Lemma 3", "Proposition 7", "SI Section S1.2"), never links to PDFs.

## Navigation

All six pages share one header (Home · Results · Examples · Lean formalization · Paper) and one footer (paper, SI,
repository via `links.js`; Results, Lean formalization, Examples). The current page carries `aria-current="page"` in the
header; the example pages mark "Examples". "Examples" points to `index.html#examples`, "Paper" to `index.html#paper`.
Old anchors of the single-page version (`index.html#contributions`, `index.html#claws`) are redirected to
`results.html` by a two-line script at the end of `index.html`. When you change the header or footer, change it in all six files.

## Page skeleton

Copy `stable-triple.html`. Keep the header, footer and this script order:

```html
<link rel="stylesheet" href="assets/katex/katex.min.css">
<link rel="stylesheet" href="assets/style.css">
...
<script src="assets/katex/katex.min.js"></script>
<script src="assets/katex/contrib/auto-render.min.js"></script>
<script src="assets/links.js"></script>
<script src="assets/site.js"></script>
<script src="assets/graph.js"></script>
<script src="assets/player.js"></script>
<script src="assets/mwss-algorithms.js"></script>
<script src="assets/data-exampleN.js"></script>   <!-- your data -->
<script src="assets/your-page.js"></script>      <!-- your page script -->
```

House-style building blocks (classes in `style.css`): `.wrap`, `.section`, `.alt` (alternate background), `.page-head` (with `.back`, `.eyebrow` "Example N / SI Section …", `h1` with one red `<em>`, `.lead`, `.source`), `.section-head`, `.explorer` = `.side` (sidebar, 300px) + `.visual`, inside `.visual` a `.stage` = `.figure` (SVG + legend) + the explanation panel, `.status` (green) / `.status.bad` (red) / `.status.wait` (grey), `.counters`, `.demo-note`, `.live-tag` (green dot: computed in the browser), `.si-tag` (amber square: fixed values of the SI), `.st.live/.prep/.si/.bad` badges, `table.data` (headers in capitals; formulas in a header keep their case), `table.lean-table` (stacked on mobile, cells carry `data-label`), `a.ex-card` (example cards of the home page), `.section-tight` (shorter section padding on the home page), `.contrib-short` (compact contribution card with a `.more` link), `.lean-stats` (four number cells) + `.lean-more`, `details.help`, `.btn-sm`, `.weights` (weight editor grid). Breakpoints: 1100px and 760px (on mobile the figure comes before the sidebar). `prefers-reduced-motion` disables all transitions.

## Formulas: KaTeX

- In static HTML, write `\( ... \)` (inline) or `\[ ... \]` (display): `site.js` typesets the whole page on `DOMContentLoaded`.
- In generated HTML, call `MWSS.tex(src, display?)`, which returns the HTML of one formula, or `MWSS.math(element)` after writing `\( ... \)` into `element` (the player does this for its panel automatically).
- Macros available everywhere: `\OO` (𝒪), `\Fs` = F_T(s), `\Ft` = F_T(t), `\Wst` = W_T(s,t), `\SF` = SF_T, `\wmax`.
- In JavaScript strings, double the backslashes, or use ``String.raw`...` ``.

## Vertex classes and colours

One colour per class of the partition of Definition 4, the same on every page (CSS variables in `:root`, following the colour figures of the earlier drafts of the paper):

| class key | meaning | colour |
|---|---|---|
| `s` | vertex s of the optimal pair | orange, filled |
| `t` | vertex t of the optimal pair | blue, filled |
| `fs` | F_T(s), free vertices of s | light orange |
| `ft` | F_T(t), free vertices of t | light blue |
| `w` | W_T(s,t), bound vertices | light purple |
| `sf` | SF_T, superfree vertices | light grey |
| `focus` | highlighted vertex (e.g. h', N(h)) | amber |
| `dark` | emphasized vertex (e.g. the heaviest vertex h) | ink |
| `fade` | de-emphasized (combine: `'sf fade'`) | 35% over an opaque paper-coloured underlay: edges never show through |
| ring | selected vertex (candidate, optimal set) | green double circle |
| edge `conflict` | an edge that blocks a choice | red, thick |
| line `sel` | non-edge inside a selected set | green dashed |

For the trie of Example 2, the paper colours X, Y, Z as W_T(s,t), F_T(t), F_T(s): use `w`, `ft`, `fs`. Chips in running text: `<span class="chip v-fs">…</span>`.

## API: `MWSS.createGraph(svg, spec)` (assets/graph.js)

```js
const view = MWSS.createGraph(document.getElementById('graph'), {
  vertices: [{id: 's', label: 's', x: -3.2, y: 0, w: true}, ...], // TikZ coordinates (y up); label "a_1" -> a with subscript, "u'" -> u′;
                                                                // w: true = the vertex has a weight label (placed automatically, see below)
  edges: [['s', 'a1'], ...],
  unit: 54,          // pixels per TikZ unit (viewBox units; the SVG scales to its container)
  r: 21,             // vertex radius
  pad: 18,           // margin around the drawing
  extent: [[x, y]],  // extra points to include in the viewBox (room for tags and box labels)
  title: 'aria label of the figure',
  onVertexClick: id => {...},  // optional: makes vertices focusable buttons
  labelAnchors: 'auto'         // default; 'data' = use w: [dx, dy] (TikZ units) as the preferred weight direction
});
view.setWeights({s: 11, ...}, {changed: new Set(['a1'])});  // weight labels (edited ones drawn in amber)
view.setState({
  classes: {s: 's', t: 't', a1: 'w', b3: 'sf fade'},  // class keys above (space-separated)
  fadeOthers: true,          // vertices without a class and their edges are faded
  rings: ['a2', 'b2', 'c1'], // or {a2: 'sel', h: 'pair'} ('pair' = amber ring)
  edges: {'b1|c1': 'conflict'},                       // 'strong' | 'conflict' | 'sel' | 'fade'
  lines: [{a: 'a2', b: 'b2', kind: 'sel'}],           // extra dashed segments: 'nonedge' | 'sel' | 'pair' | 'conflict' (curved if they would cross a vertex)
  boxes: [{ids: ['b1', 'b2'], label: 'Z_1', kind: 's', labelPos: 'bottom', margin: 8}],  // dashed boxes, kind s|t|w
  tags: {a2: {text: 'h', kind: 'focus', pos: 'bottom'}}  // small labels: kind focus|sel|conf|s|t|w, pos top|bottom|left|right|tl|tr|bl|br
});
view.pos('s'); view.adjacent('s', 'a1');
view.setLabels({s: 's_0'});   // rename vertices on the fly (missing ids get back their spec label)
MWSS.legend(document.getElementById('legend'), ['s', 't', 'fs', 'ft', 'w', 'sf', 'focus', 'ring', 'conflict', 'sel', 'edge'
  /* or {key: 'w', text: '\\(X=\\Wst\\)'} */]);
```

**Label convention (all pages, implemented once in `graph.js`).** Every weight label and every vertex tag sits close to its vertex, at a small fixed distance (4 units from the disc; 8.5 units, just outside the selection ring, when the vertex is ringed), in the direction farthest from the incident edges: the bisector of the largest angular gap between the edges at that vertex (`view.gapDirection(id)`). If the label there would touch an edge, a dashed segment of the current state, another vertex disc (with its ring), a box or its label, another label, or the border of the figure, the nearest free position is used (48 directions around the preferred one, every 7.5°, then 4 increasing distances, smallest change of direction first; if nothing is free, every degree close to the vertex). Weight labels are placed first, then tags (which avoid the weights); the placement is redone when the rings, lines, boxes, tags or weights change. Tags may request a direction with `pos`; leave it out to use the same rule. Do not hard-code label offsets copied from the TikZ figures. The viewBox reserves room for the labels; use `extent` if a box label or tag needs more room at the border. Weights are shown next to every vertex in every step.

The rule is exposed for page-specific SVGs (e.g. the trie of Example 2, whose `trie.js` has its own copy of the same rule):

```js
MWSS.gapDirs(angles, tie?)   // bisectors of the angular gaps between the edge directions `angles` (screen radians, y down),
                             // largest gap first; equal gaps ordered by distance from `tie` (if given). No edge: [tie ?? -45°]
MWSS.placeLabel(x, y, r0, hw, hh, pref, obstacles, opts?)
  // centre {x, y, r: rect, cost} of a label of half-size hw x hh next to the disc (x, y, r0), direction pref (screen radians);
  // obstacles = {segs: [{x1,y1,x2,y2}], discs: [{x,y,r}] (the disc centred at (x, y) is ignored), rects: [{x0,y0,x1,y1}],
  //              bounds?: {x0,y0,x1,y1}}; opts = {clear: 4 (distance from the disc), gap: 3, extras: [0,7,15,26], dist}.
  // cost < 1000 = nothing touched. Push the returned r into obstacles.rects before placing the next label.
MWSS.labelDirs               // {top, bottom, left, right, tl, tr, bl, br} in degrees, for `pos`
```

`setState` replaces the whole state; vertex and edge colours change with CSS transitions, the extra layer (lines, boxes, tags) fades in when it changes. Vertex `<title>`s (name, weight, class) are kept up to date for screen readers. Helpers: `MWSS.texLabel('a_1')` → `a_{1}`, `MWSS.plainLabel`, `MWSS.fmt(x)` (integers as integers, reals to 6 decimals, true minus sign), `MWSS.esc`.

## API: `MWSS.createPlayer(opts)` (assets/player.js)

```js
const player = MWSS.createPlayer({
  controls: document.getElementById('controls'),  // gets Back / Forward / Reset / Autoplay, the counter and one button per step
  panel: document.getElementById('explain'),      // the explanation panel (aria-live="polite")
  steps: [{
    title: 'The optimal pair T = {s, t}',          // plain text (button tooltips, aria)
    titleHTML: 'optional HTML title (with MWSS.tex)',
    ref: 'Lemma 3',                                // shown as "Paper: Lemma 3"; refs starting with "SI" are shown as is
    show(i) { view.setState({...}); return '<p>HTML with \\(TeX\\)</p>'; }   // draws the figure, returns the explanation
  }, ...],
  interval: 5000,     // autoplay period (ms)
  keyboard: true,     // ← and → (ignored while typing in a field). With several players on one page, the arrows drive the
                      // player whose `scope` element (default: the <section> containing `controls`) is most visible
  scope: element,     // optional, see keyboard
  hash: true,         // deep links: page.html#step=4 opens step 4, and the hash follows the player
  hashKey: 'step',    // name of the hash parameter (give each player of a page its own, e.g. 's13', 's14')
                      // (other hash parameters are kept: MWSS.getHashParam(k), MWSS.setHashParam(k, v|null);
                      //  Example 1 stores edited weights as #w=11,10,4,... so a weighting can be shared)
  onChange(i, step) {}
});
player.go(3); player.next(); player.prev(); player.reset(); player.play(); player.stop();
player.refresh();     // re-run the current step's show(): call it after the data changed (e.g. edited weights)
player.index; player.length;
player.destroy();     // stop and unregister its keys (call it before replacing a player, e.g. after a rebuild)
```

Rule of the site: **a step shows only what the algorithm computes**. Each `show()` must draw the result of the actual computation for the current data (no decorative animation).

## API: `MWSS.alg` (assets/mwss-algorithms.js)

Vertices are indices `0..n-1` of `ids`. Ties: the first vertex of maximum weight in the order of `ids`; sorting by non-increasing weight is stable.

- `makeGraph(ids, edges)` → `G = {ids, idx, n, m, adj, has(i, j)}`
- `weightOf(w, set)` (sum in index order: the same set always gives the same float), `isStable`, `isClique`, `findClaw(G)` → `[centre, x, y, z]` or `null`
- `stableSets(G, k, pool?)`, `bestStable(G, w, k, pool?)` → `{weight, sets, count}`: exhaustive enumeration, the check of the pages
- `heaviest(w, list)`, `sortByWeight(w, list)`, `heaviestPair(G, w, set)` → `{best, pairs, scanned}`
- `lemma3(G, w)` → `{h, hp, outside, Nh, caseI, caseII, pairsII, T}` (Lemma 3)
- `partition(G, s, t)` → `{Fs, Ft, W, SF}` (Definition 4)
- `complementaryTrie(G, w, X, Y, Z)` → `{Z, Y, X, chi (Map v → '0101'), nodes (Map string → list of y in insertion order), walks: [{x, chi, events: [{type: 'query', i, node, skipped, record} | {type: 'move', i, node} | {type: 'stop', i, node}]}], recorded, best}` (Algorithm 1, line by line; positions i are 1-based)
- `maxStableTriple(G, w)` → `{lemma3, T, s, t, part, u, hpFt, hpFs, ahat, Z1, Z2, calls (the two trie traces), cand: {C1..C4: {set, weight} | null}, best, bestName}` (Algorithm 2; `s` is the heavier vertex of T)

The module was checked against every number of SI Sections S1.1–S1.4, including the walks of the two calls for C4, and against exhaustive enumeration on 3000 random weightings (integers, reals, negatives, ties).

## How to add an example page

1. Put the data in `assets/data-exampleN.js` (`window.MWSS.EXN = {vertices, edges, weights, si: {...values printed in the SI...}}`), with the TikZ coordinates of the paper and `w: true` on the vertices that show a weight.
2. Copy `stable-triple.html` to the page name already linked from `index.html` (`trie.html`, `general.html`), change the head, eyebrow, title, lead.
3. Write `assets/your-page.js`: compute with `MWSS.alg` (add new procedures to `mwss-algorithms.js`, documented here), check by enumeration, build the steps for `MWSS.createPlayer`, write the status box (`checked exactly in your browser … Nothing is uploaded.`) and a comparison table with the values of the SI (class `si-tag` for fixed values, `live-tag` for computed ones).
4. On `index.html`, add a card (`a.ex-card`, badge `st live` "interactive") in the `#examples` section.
5. Check at 1280px and at 390px wide (e.g. headless Chrome), and in the browser console that there are no errors.

Example 2 (`trie.js`) keeps its own handling of the keys and of the hash (`#s13=N`, `#s14=N`) because it rebuilds its two players at every change of the weights; with `hashKey` and `destroy()` it could use the player's.

Wording: computed values say "checked exactly in your browser", "nothing is uploaded"; fixed values say "the values shown are those of the Supplementary Information". No claim of optimality or lower bound; Proposition 22 is a conditional statement.
