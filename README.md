# A linear-time algorithm for the maximum-weight stable set problem in claw-free graphs with bounded stability number

**Fabio Ciccarelli, Fabio Furini, Paolo Nobili**

[![verify](https://github.com/fabiofurini/mwss-claw-free/actions/workflows/verify.yml/badge.svg)](https://github.com/fabiofurini/mwss-claw-free/actions/workflows/verify.yml)

**[Interactive website](https://fabiofurini.github.io/mwss-claw-free/)** ·
Paper and Supplementary Information: in preparation ·
[Lean formalization](FORMALIZATION.md)

Companion repository of the paper. It contains an interactive website that runs the algorithms step by step on the
examples of the Supplementary Information. It also contains a Lean 4 formalization of the results of the paper:
correctness of the algorithms and running times. Finally, it contains regression tests of the website's algorithms.

## Contributions

* **Stable triples in linear time.** A maximum-weight stable triple of a claw-free graph with arbitrary real weights is
  found in O(n + m) time. Hence the MWSS problem with α(G) ≤ 3 is solved in linear time, and the
  logarithmic factor disappears from the optimization of the strips of the first kind.
* **Small recombination matchings.** Once the edges of weight zero are discarded, every recombination matching, in
  particular an optimal one, has at most α(G) edges. So the weighted matching algorithm of Galil, Micali and Gabow
  performs at most α(G) augmentations. This improves the recombination in terms of α(G). For arbitrary real weights it
  does not remove the logarithm in general (O(n² log n) when α(G) = Θ(n)).

Together: the MWSS problem is solved in O(n + m) time on every class of claw-free graphs with bounded stability number.

| Setting (claw-free graphs) | Previous bound | This paper |
|---|---|---|
| α(G) ≤ 3, real weights | O(m log n) | O(n + m) |
| Bounded α(G), real weights | O(n² log n) | **O(n + m)** |
| In terms of α = α(G), real weights | O(α (n + m) log n) | O(α log α (n + m)) |
| General, real weights | O(n² log n) | O(n² + n α log n) |
| General, integer weights bounded by a polynomial in n | O(n² log n) | O(n²) |

Previous bounds: Nobili and Sassano (2017, 2021). The bound in terms of α follows from theirs and Turán's bound
n² ≤ α(G)(n + 2m).

## Lean formalization

**What is proved.** Every numbered result of the paper is proved in Lean 4, except Proposition 12, which is a result
of the literature. The proved results are Lemmas 1, 2, 3, 5, 8, 9 and 15, Propositions 7, 10 and 14,
Theorems 11, 13, 17 and 20, and Corollaries 16, 18 and 19. The proofs cover both the correctness of the algorithms and
their running times. Running times are proved in an explicit unit-cost RAM model. Each algorithm is written as a Lean
program that counts its elementary steps, and the theorems bound that count with explicit constants. For example,
Theorem 11 states at most 1050 (n + m + 1) steps on a claw-free graph. That each step is a constant number of RAM
instructions is checked by reading the programs, not by Lean ([cost model](FORMALIZATION.md#cost-model)).

**What is assumed.** The results of earlier papers that the algorithms call are not re-proved. They enter every
theorem that uses them as explicit hypotheses, and each hypothesis is the published statement, cited with theorem and
page. No hypothesis contains a result of this paper.

**Trusted base.** Lean v4.19.0 and Mathlib (both pinned). All 3020 declarations depend only on the three standard
axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `admit`, `native_decide`, added axiom,
`unsafe`, `opaque` or `partial` definition.

### Results of the paper and their Lean proofs

| Result of the paper | Lean proof | Results of the literature assumed |
|---|---|---|
| Lemma 1 (degrees, Kloks, Kratsch and Müller) | [`lemma1_degree_sq_le`](lean/MwssClawFree/Cost/Local.lean#L96) | none (re-proved from Lemma 2) |
| Lemma 2 (Turán's bound) | [`lemma2_density`](lean/MwssClawFree/Auxiliary/Turan.lean#L88) | none (re-proved) |
| Lemma 3 (optimal pairs), correctness | [`lemma3_pair`](lean/MwssClawFree/StablePair.lean#L429), [`lemma3_optPair_spec`](lean/MwssClawFree/StablePair.lean#L486) | none |
| Lemma 3, time O(n + m) | [`lemma3_time_optPairM`](lean/MwssClawFree/Cost/PairAndCandidates.lean#L203) | none |
| Lemma 5 (structure of the partition) | [`lemma5_structure`](lean/MwssClawFree/Partition.lean#L107) | none |
| Proposition 7 (four candidate triples) | [`prop7_completeness`](lean/MwssClawFree/Candidates.lean#L300) | none |
| Lemma 8 (prefix complementarity) | [`lemma8_prefix`](lean/MwssClawFree/ComplementaryTrie.lean#L271) | none |
| Lemma 9 (walks in the trie) | [`lemma9_walk`](lean/MwssClawFree/ComplementaryTrie.lean#L728) | none |
| Proposition 10 (Algorithm 1), correctness | [`prop10_trie`](lean/MwssClawFree/ComplementaryTrie.lean#L855) | none |
| Proposition 10, time | [`time_complementaryTrieM`](lean/MwssClawFree/Cost/Trie.lean#L785), [`time_complementaryTrieM_linear`](lean/MwssClawFree/Cost/Trie.lean#L829) | none |
| Theorem 11 (Algorithm 2), correctness | [`thm11_maxStableTriple`](lean/MwssClawFree/MaxStableTriple.lean#L252) | none |
| Theorem 11, time O(n + m) | [`thm11_maxStableTripleM`](lean/MwssClawFree/Cost/MaxStableTriple.lean#L477) | none |
| Proposition 12 (Nobili and Sassano 2017) | result of the literature: hypothesis [`NS17Spec`](lean/MwssClawFree/Cost/Components.lean#L443) | NS17, Theorem 2.1 |
| Theorem 13 (α(G) ≤ 3), correctness | [`thm13_mwssAlphaLeThree`](lean/MwssClawFree/MaxStableTriple.lean#L302) | Proposition 12 |
| Theorem 13, time O(n + m) | [`thm13_mwssAlphaLeThreeM`](lean/MwssClawFree/Cost/AlphaThree.lean#L225) | Proposition 12 |
| Proposition 14 (decomposition into strips, (i)–(iv)) | [`ns21Spec_of_algSpec_weak`](lean/MwssClawFree/NS21/Spec.lean#L466), [`StripComposition.prop14_ii`](lean/MwssClawFree/Composition.lean#L662), [`StripComposition.gadget_clique`](lean/MwssClawFree/Composition.lean#L610), [`StripComposition.compositionIdentity`](lean/MwssClawFree/CompositionIdentityProof.lean#L372) | NS21, Theorems 4.1, 5.1, 5.2, 5.4, 6.1 and Lemmas 4.7, 4.12; FOS14, Lemma 3.1 |
| Lemma 15 (Phases I–II, G* and H⁺ in O(n²)) | [`time_phase2M_le`](lean/MwssClawFree/Cost/Strips.lean#L1140), [`time_phase3PrepM_le`](lean/MwssClawFree/Cost/Phase3.lean#L656), [`StripComposition.isLineGraphRoot`](lean/MwssClawFree/Composition.lean#L582) (H⁺ is the root multigraph of G⁺, Section 5.1) | as Proposition 14; NS16 for the strips of the second kind |
| Section 5.1, definition of G⁺ (Lemma 16 until version 22) | [`lemma16`](lean/MwssClawFree/Recombination.lean#L232), [`StripComposition.lemma16`](lean/MwssClawFree/Composition.lean#L781) | none |
| Corollary 16 (at most α(G) edges) | [`StripComposition.card_le_alpha_of_isStable`](lean/MwssClawFree/Composition.lean#L684), [`StripComposition.card_le_alpha_of_isMatching`](lean/MwssClawFree/Composition.lean#L743), [`StripComposition.cor16_matching_cardinality`](lean/MwssClawFree/Composition.lean#L761) | none |
| Section 5.3 (at most α(G) augmentations) | [`GMG86Spec.numAug_le`](lean/MwssClawFree/Cost/Matching.lean#L270), [`main_phase3_alpha`](lean/MwssClawFree/Cost/Main.lean#L114) | GMG86, (P1)–(P4) |
| Theorem 17 (O(n² + n α(G) log n)) | [`main_theorem17`](lean/MwssClawFree/Cost/Main.lean#L89), [`main_theorem17_quadratic`](lean/MwssClawFree/Cost/Main.lean#L101) | connected components; NS16; NS17; NS21; FOS14, Lemma 3.1; GMG86 |
| Corollary 18 (O(n²) plus one matching) | [`main_corollary18`](lean/MwssClawFree/Cost/Main.lean#L177), [`main_corollary18_bound`](lean/MwssClawFree/Cost/Main.lean#L194) | as Theorem 17, without GMG86 (any exact matching algorithm) |
| Corollary 19 (O(α log α (n + m)) for m ≥ 1 and α(G) ≥ 2; O(n + m) for bounded α) | [`main_corollary19`](lean/MwssClawFree/Cost/Main.lean#L134), [`main_corollary19_general`](lean/MwssClawFree/Cost/Main.lean#L148) (for every graph, O(α log(α + 2)(n + m + 1))), [`main_linear_time_bounded_alpha`](lean/MwssClawFree/Cost/Main.lean#L161) | as Theorem 17 |
| Theorem 20 (integer weights) | [`main_theorem20`](lean/MwssClawFree/Cost/Main.lean#L210), [`main_theorem20_polynomial`](lean/MwssClawFree/Cost/Main.lean#L228), [`theorem20_wordSize`](lean/MwssClawFree/Cost/WordSize.lean#L441) | as Theorem 17, with GMG86 on even integer weights; DPS18 |

**Extras.** Three results of earlier versions of the paper are kept in Lean, with their proofs; no result of the
current paper depends on them: Theorem 13 in O(m + 1) time when α(G) ≤ 3
([`main_theorem13_edges`](lean/MwssClawFree/Cost/Main.lean#L245); a remark until 9 December 2026), the former Lemma 16 (ii),
|S⁺| ≤ |S| ≤ α(G) for the reconstruction
([`StripComposition.recon_card_bound`](lean/MwssClawFree/Cost/Reconstruction.lean#L241); until version 21 of 15 December
2026), and the reduction from triangle detection of the former Section 6, Proposition 22
([`prop22_alpha_eq_three_iff`](lean/MwssClawFree/TriangleReduction.lean#L160), [`prop22_time`](lean/MwssClawFree/Cost/TriangleReduction.lean#L283); until version 18 of 15 December 2026).

All the final theorems are in [`Cost/Main.lean`](lean/MwssClawFree/Cost/Main.lean). Each one states, for every
claw-free graph, that the algorithm returns a maximum-weight stable set within the bound of the paper. The bound has an
explicit constant that depends only on the constants of the cited algorithms.

### Results of the literature assumed

| Lean hypothesis | Statement | Source |
|---|---|---|
| [`NS17Spec`](lean/MwssClawFree/Cost/Components.lean#L443) | a stable set of cardinality min{α(G), 4} of a claw-free graph in O(n + m) time | Nobili and Sassano (2017), Theorem 2.1 |
| [`NS16Spec`](lean/MwssClawFree/Cost/Components.lean#L456) | MWSS of a connected {claw, net}-free graph with α(G) ≥ 4 in O(n√m) time | Nobili and Sassano (2016) |
| [`NS21.NS21AlgSpec`](lean/MwssClawFree/NS21/Spec.lean#L447) | canonical stable set, S-articulation cliques and ungluing G_S in O(n²) time; at most two spikes per strip | Nobili and Sassano (2021), Theorems 4.1, 5.1, 5.2, 5.4, 6.1 |
| [`NS21.NS21Lemma47weak`](lean/MwssClawFree/NS21/Defs.lean#L309) | regular components of G⁺ are net-free | Nobili and Sassano (2021), Lemma 4.7, p. 418 |
| [`NS21.NS21Lemma412weak`](lean/MwssClawFree/NS21/Defs.lean#L347) | every 5-wheel lies in a strip C with α(C) ≤ 3 | Nobili and Sassano (2021), Lemma 4.12, p. 424 |
| [`NS21.FouquetLemma`](lean/MwssClawFree/NS21/Defs.lean#L358) | every vertex is regular or the centre of a 5-wheel | Faenza, Oriolo and Stauffer (2014), Lemma 3.1, p. 20:11 (Fouquet 1993) |
| [`GMG86Spec`](lean/MwssClawFree/Cost/Matching.lean#L233) | properties (P1)–(P4) of the weighted matching algorithm, as stated in Section 5.3 | Galil, Micali and Gabow (1986), Sections 4 and 6, pp. 124–129 |
| [`DPS18Spec`](lean/MwssClawFree/Cost/Integer.lean#L390) | maximum-weight perfect matching with integer weights in O(m√n log(nN)) time | Duan, Pettie and Su (2018), Theorem 4.3 |
| [`ComponentsSpec`](lean/MwssClawFree/Cost/Components.lean#L434) | connected components in O(n + m) time | Hopcroft and Tarjan (1973) |

The docstring of each hypothesis quotes the cited statement. Lemmas 4.7 and 4.12 of Nobili and Sassano (2021) are
taken in the form that follows from every reading of their statements. The docstring of `GMG86Spec` separates what is
quoted from Galil, Micali and Gabow from what is read off their algorithm in Section 5.3 of the paper.

### Routine steps assumed

Two routine steps are assumed, not re-proved:

* **Post-processing of the output of Nobili and Sassano (2021).** The specification `NS21.NS21AlgSpec` includes, within
  its O(n²) bound, the post-processing described in Section 5.1. This post-processing tests whether 𝒮 = ∅, lists the
  connected components of G_S with their adjacency lists, and attaches each spike to its strip. The correctness of
  the resulting decomposition is proved (Proposition 14). Only the time of this bookkeeping is assumed.
* **Word size (Theorem 20).** [`theorem20_wordSize`](lean/MwssClawFree/Cost/WordSize.lean#L441) proves that the
  integers formed by the algorithm have absolute value at most 3 (n w_max + 1), so they fit in ⌊log₂(n w_max)⌋ + 3
  bits plus a sign. The theorem covers the integers listed in its docstring. That this list contains every integer
  the algorithm forms outside the cited algorithms is checked by reading the code. Inside the cited algorithms, only
  their inputs are bounded in Lean. For the matching algorithm of Galil, Micali and Gabow, the integrality and
  magnitude of its dual variables are the results of Gabow and Tarjan (1991) and Gabow (2018) that the paper cites.

Details: [FORMALIZATION.md](FORMALIZATION.md).

## JavaScript tests

The algorithms of the three interactive examples are checked by a dependency-free regression suite. It checks the
values of the Supplementary Information and compares 300 seeded random weightings per example against brute-force
enumeration (**5,501 checks, 0 failures**). Details: [tests/README.md](tests/README.md).

## Quick start

```bash
./scripts/verify.sh                               # Lean: forbidden-construct scan, build, axiom audit (needs elan)
node tests/run-tests.js                           # JavaScript regression tests (Node ≥ 18; or ./scripts/test-js.sh)
python3 -m http.server 8000 --directory docs      # website at http://localhost:8000
```

Both verifications run in GitHub Actions on every push.

## Repository structure

| Path | Content |
|---|---|
| `docs/` | Static website (GitHub Pages) |
| `lean/` | Lean 4 project: `MwssClawFree/` (one module per part of the paper), `MwssClawFree/Cost/` (running times), `MwssClawFree/NS21/` (the decomposition of Nobili and Sassano), `AxiomCheck.lean` |
| `tests/` | JavaScript regression tests |
| `scripts/` | `verify.sh` (Lean), `test-js.sh` (JavaScript), `check-links.py` (links of the documentation to the Lean sources) |
| `FORMALIZATION.md` | Paper ↔ Lean correspondence, hypotheses and modelling choices |

## Citation

```bibtex
@misc{CiccarelliFuriniNobili,
  author = {Fabio Ciccarelli and Fabio Furini and Paolo Nobili},
  title  = {A linear-time algorithm for the maximum-weight stable set problem in claw-free graphs with bounded stability number},
  note   = {In preparation},
}
```

## Licence

Copyright 2026 Fabio Ciccarelli, Fabio Furini and Paolo Nobili. The Lean formalization, the scripts,
the tests and the website are released under the [Apache License 2.0](LICENSE). The self-hosted KaTeX files in
`docs/assets/katex/` keep their MIT licence.
