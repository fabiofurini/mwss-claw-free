# Regression tests of the JavaScript algorithms

These tests check the JavaScript engines behind the three interactive examples of the website (`docs/`):

| File | Used by | What it computes |
|---|---|---|
| `docs/assets/mwss-algorithms.js` (`MWSS.alg`) | `stable-triple.html` | Lemma 3.1, the partition, the candidates C1–C4, `ComplementaryTrie`, `MaxStableTriple` |
| `docs/assets/data-example1.js` (`MWSS.EX1`) | `stable-triple.html`, `index.html` | the graph and weights of Example 1 |
| `docs/assets/trie-engine.js` (`TrieEngine`) | `trie.html` | Algorithm 1 (`ComplementaryTrie`) with its trace |
| `docs/assets/general-engine.js` (`GeneralEngine`) | `general.html` | strips, baselines δᵢ, replacement weights w*, G*, G⁺, H⁺, matchings, reconstruction |

The tests use no dependency and do not touch the DOM: the engine files are evaluated in a sandbox whose global object
is also `window`, in the same order as in the pages.

## What is tested

**(a) Regression against the Supplementary Information (SI).** With the default weights, every value printed in the
SI is reproduced exactly. The expected values are transcribed from the SI (`supplementary-information.tex` of the
manuscript), not from the engines; each check cites its table, figure or section.

* Example 1 (SI S1.1–S1.2, Table S1, Figures S2–S3): the graph and weights of the page against Figure S2, the heaviest
  vertex, both cases of Lemma 3.1, the optimal pair {s, t} (21), the partition W, F(s), F(t), SF, the vertex u, â = a₁,
  Z₁ = {b₁, b₂}, Z₂ = {b₃}, the candidates C1–C4 (23, 22, 21, 25) and the optimal triple {a₂, b₂, c₁} (25).
* Example 1, candidate C4 (SI S1.4, Figure S9): strings, trie nodes and lists, the walk of a₂ (skip c₂, record c₁,
  stop), the recorded triples {a₂, c₁, b₂} (25) and {a₁, c₂, b₃} (12), with both implementations
  (`MWSS.alg.complementaryTrie` and `TrieEngine`).
* Example 2 (SI S1.3, Figures S4, S5, S7, Tables S2, S3): the instance, the order of Z and Y, the seven adjacency
  strings, the 16 nodes and 24 list entries of the trie with all the lists, the twelve pairs of Table S2, the queries of
  Table S3 (with the absent 0-child), the ends of the walks, the four recorded triples, the result {x₁, y₁, z₃} (19), the
  2 skips against e(X, Y) = 3, and the heaviest triple containing z₁ (18).
* Example 3 (SI S2, Figure S10, Table S4, Figures S11–S12, and Figure S13 until 23 December 2026): the composition (14 vertices, 18 edges), strips, classes,
  cases, every entry of Table S4 (optimal values, δᵢ, w*), the baselines summing to 27, the 7 vertices and 8 weighted
  edges of H⁺, the edges of G*, the maximum-weight matching {P₁y₁, P₂P₃} of H⁺ (30), the identity 27 + 30 = 57, the unique
  S⁺ = {g¹₁, g³₃}, the local sets and the reconstructed set {v₂, v₅, v₇, v₁₀, v₁₂} of weight α_w(G) = 57,
  |S⁺| = 2 ≤ |S| = 5 ≤ α(G) = 7, the 3-edge matching of H⁺, the baselines and replacement weights for unit weights of the proof of Corollary 5.3, and the perfect matching of weight 60 of Section S2.3 (in the SI until 23 December 2026).

The built-in self-checks of `TrieEngine.verify` and `GeneralEngine.run` must also pass.

**(b) Property tests with random weights.** For each example, N random weightings (default N = 300) from a
fixed-seed PRNG (mulberry32). The weightings cycle through six modes: positive integers, integers in [−10, 10],
values in {0, 1, 2, 3} (many ties), decimals with 1–3 digits in [−50, 50], all weights equal, and a per-vertex mix.
The final answers are compared with a brute-force enumeration written in `tests-core.js`, which uses no engine code:

* Example 1: `MaxStableTriple` vs all the stable pairs and triples (optimal pair, optimal triple, and C4 vs all the
  stable triples of W × F(s) × F(t) for the partition of the computed pair).
* Example 2: `ComplementaryTrie` (both `TrieEngine.run` and `MWSS.alg.complementaryTrie`) on the instance of S1.3 vs
  all the (X, Y, Z)-triples, and `TrieEngine` on the two C4 calls of S1.4 (with random weights of Example 1).
* Example 3: the whole pipeline vs all the stable sets of the 14-vertex graph: the reconstructed set S is stable and
  has weight α_w(G), α_w(G) = Σδᵢ + (maximum weight of a matching of H⁺), the baselines δᵢ, |S⁺| ≤ |S| ≤ α(G), w* ≥ 0.
  Weights are passed as strings through `GeneralEngine.parseWeights`, as in the page.

Weights are compared with a relative tolerance of 1e-9 (decimal weights are floats in Examples 1–2). Under ties,
only the weight and the validity of the answer (stable, right cardinality, one vertex in each of X, Y, Z) are
compared, not the exact set.

## How to run

```sh
node tests/run-tests.js                     # Node >= 18 (this is what CI runs)
node tests/run-tests.js --seed 7 --n 1000   # another seed, more weightings
./tests/run-jsc.sh [SEED] [COUNT]           # JavaScriptCore, e.g. on a stock macOS without Node
./scripts/test-js.sh [SEED] [COUNT]         # Node if installed, JavaScriptCore otherwise
```

The default seed is `20261206`; it is printed on the first line of the output, and it can also be set with the
environment variable `MWSS_TEST_SEED`. Each section prints one line; failures are listed with the weighting that
produced them. The exit code is nonzero if any check fails. CI runs the tests in the `js-tests` job of
`.github/workflows/verify.yml`.

## Files

* `tests-core.js`: the tests, as pure functions of the loaded engine objects (no Node or browser API).
* `run-tests.js`: Node wrapper (loads the engines with the `vm` module).
* `run-jsc.sh`: JavaScriptCore wrapper.
