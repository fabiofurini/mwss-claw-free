import MwssClawFree.Cost.AlphaThree
import MwssClawFree.Cost.Pipeline
import MwssClawFree.Cost.Integer
import MwssClawFree.NS21.Spec

/-!
# The running times of the paper, assembled

The theorems of Section 5 (`MwssClawFree.Cost.Pipeline`, `MwssClawFree.Cost.Integer`) are stated
for an algorithm of Theorem 4.2 packaged with its linear running time (`Thm4_2Cost`). Here that
package is **constructed** from the algorithm of Theorem 4.2 written in the cost model and its proved
running time (`MwssClawFree.Cost.AlphaThree`, `MwssClawFree.Cost.MaxStableTriple`,
`MwssClawFree.Cost.Trie`, `MwssClawFree.Cost.PairAndCandidates`), so that no assumption is made
about Theorem 4.2 or about any other algorithm of the paper. The hypotheses of the final theorems
are the following specifications of external algorithms, each stated in its own definition with
the source it encodes:

* `ComponentsSpec`: the connected components in linear time (textbook; Hopcroft and Tarjan 1973);
* `NS17Spec`: the cardinality test of Nobili and Sassano (2017, Theorem 2.1; Proposition 4.2);
* `NS16Spec`: the algorithm of Nobili and Sassano (2016) for `{claw, net}`-free graphs;
* `NS21.NS21AlgSpec`: the output specification of the strip decomposition algorithm of Nobili and
  Sassano (2021) and its `O(n²)` running time ([NS21, Theorems 4.1, 5.1, 5.2, 5.4 and 6.1, Section 7]): a
  canonical stable set `S`, the S-articulation cliques and the ungluing `G_S`, whose components are
  returned as strips, or the answer `clawNetFree` when there is no S-articulation clique. The
  specification includes the routine `O(n²)` post-processing of the paper (components of `G_S`,
  spikes attached to their strips), a routine step assumed there, not re-proved (see its docstring);
* `NS21.NS21Lemma47weak`, `NS21.NS21Lemma412weak`: [NS21, Lemma 4.7, p. 418] and [NS21, Lemma 4.12,
  p. 424], in the form that follows from every reading of their statements: of the word "regular"
  in Lemma 4.7 (in `G⁺` or in `G`: `NS21.NS21Lemma47.weak`, `NS21.NS21Lemma47onG.weak`) and of `α(C)`
  in Lemma 4.12 (in `G_S` or in `G`: `NS21.NS21Lemma412.weak`; with `α(C) = α(G[V(C)])` it is the
  statement itself);
* `NS21.FouquetLemma`: [FOS14, Lemma 3.1, p. 20:11] (Fouquet 1993);
* `GMG86SpecAll`: properties (P1)–(P4) of the weighted matching algorithm of Galil, Micali and
  Gabow (1986), named so in Section 5.3 of the paper until 23 December 2026 (the paper now cites [Tar83, Sections 9.2
  and 9.4] and [GMG86, Section 6]). (P1), (P3) and the quoted parts of (P2) and
  (P4) are statements of [GMG86] (quoted with page in the docstring of `GMG86Spec`); the clause of
  (P2) that the matching changes only at augmentations and the per-stage form of (P4) are the
  paper's reading of the algorithm of [GMG86], as in Section 5.3 until 23 December 2026. No bound on the number of
  augmentations is assumed. In the extra Theorem 20 (removed from the paper on 23 December 2026)
  the weaker `GMG86SpecEven` is used: the same properties, only on even integer weights (the
  algorithm is run on the doubled weights `2 w*`); it follows from `GMG86SpecAll`
  (`GMG86SpecAll.even`);
* `DPS18Spec`: the scaling algorithm of Duan, Pettie and Su (2018) (the extra Theorem 20 and the paragraph of Section 5.4);
* `MatchCorrect`: Corollary 5.2 is stated for every matching algorithm that returns a
  maximum-weight matching (no running time is assumed; the time of its one call is part of the
  bound).

Proposition 5.1 of the paper (`NS21Spec`) is **proved** from the four [NS21] and [FOS14] hypotheses above
(`NS21.ns21Spec_of_algSpec_weak`), including what the paper derives from [NS21] and [FOS14]: that `G`
is the composition of the strips (`graph_eq`), the two kinds of strips (`kinds`), the
`{claw, net}`-free branch, and that every boundary variant is an induced subgraph of `G`. The
composition identity `α_w(G) = ∑ᵢ δᵢ + α_{w*}(G*)` ([FOS14, Lemma 2.8]) is also proved
(`StripComposition.compositionIdentity`). Apart from the routine post-processing included in
`NS21.NS21AlgSpec` (described there) and the reading of [GMG86] in (P2) and (P4) above, which were
those of the paper until 23 December 2026, no hypothesis assumes a running time or a result that the paper proves (Corollary 5.1, the bounds on the number of variants and on the size of the
decomposition are proved).

The "in particular" clauses of the paper are theorems: `main_theorem5_1_quadratic`
(`α(G) = O(n / log n)` gives `O(n²)`), `main_theorem20_polynomial` (`w_max ≤ n^k` gives `O(n²)`: the paragraph of Section 5.4),
`main_theorem4_2_edges` (`α(G) ≤ 3` gives `n ≤ 3 + √(6m)` and `O(m + 1)`), and
`main_phase3_alpha`, `main_phase3_bounded_alpha` (Phase III in `O(n α(G) log n)` time, `O(n log n)`
for bounded `α`).
-/

namespace MwssClawFree

open TimeM

/-- **The algorithm of Theorem 4.2 with its proved linear running time.** The algorithm is
`Cost.mwssAlphaLeThreeM` run on the certificate `cert` of Proposition 4.2 (passed as a computation
of cost zero, since in the pipeline the cardinality test is run, and charged, separately by
`chooseSolve`). Its value is `mwssAlphaLeThree G cert w I.vs` (`Cost.ret_mwssAlphaLeThreeM`) and it
takes at most `1250 (n + m + 1)` steps on a claw-free graph (`Cost.time_mwssAlphaLeThreeM_le`). -/
def thm4_2Proved (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] :
    Thm4_2Cost R where
  alg G _ I cert w := Cost.mwssAlphaLeThreeM (G := G) (fun _ => pure cert) I w
  C := 1250
  ret_eq G _ I cert w _ _ := Cost.ret_mwssAlphaLeThreeM (G := G) (fun _ => pure cert) I w
  time_le G _ I cert w hG _ := by
    have h := Cost.time_mwssAlphaLeThreeM_le hG (fun _ => pure cert) I w
    simpa using h

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {comps : CompAlg} {ns17 : GraphAlg Finset} {ns16 : MWSSAlg R}
  {ns21 : GraphAlg NS21Result} {mat : MatchAlg R} {cc c17 c16 c21 cG : ℕ}

/-- **Theorem 5.1** (`thm:global-real`): for arbitrary weights, the algorithm returns a
maximum-weight stable set of every claw-free graph in `O(n² + n α(G) log n)` time. Hypotheses: only
results of the literature. -/
theorem main_theorem5_1 (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hgmg : GMG86SpecAll mat cG) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      IsMWSS G w (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W ^ 2 + Fintype.card W * alpha G * Nat.log 2 (Fintype.card W) + 1) :=
  theorem5_1 hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak R h21 h47 h412 hF) hgmg

/-- **Theorem 5.1, "in particular"**: if `α(G) ⌊log₂ n⌋ ≤ K n` (that is, `α(G) = O(n / log n)`),
the algorithm runs in `O(n²)` time. -/
theorem main_theorem5_1_quadratic (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hgmg : GMG86SpecAll mat cG) (K : ℕ) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      alpha G * Nat.log 2 (Fintype.card W) ≤ K * Fintype.card W →
      IsMWSS G w (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W ^ 2 + 1) :=
  theorem5_1_quadratic hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak R h21 h47 h412 hF) hgmg K

/-- **Phase III in terms of `n` and `α(G)`** (Section 5.3): `O(n α(G) log n)` time with the
algorithm of [GMG86]. -/
theorem main_phase3_alpha {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : NS21Output V} (hV : o.Valid R G) {w : V → R}
    {T : Fin o.k → List (R × Finset V)} (hT : NS21Output.Phase2OK o w T) (hgmg : GMG86SpecAll mat cG) :
    (o.phase3M T mat).time ≤
      (200 + 28 * cG) * (Fintype.card V * alpha G * Nat.log 2 (Fintype.card V) +
        Fintype.card V + 1) :=
  NS21Output.time_phase3M_le_alpha hV hT hgmg

/-- **Phase III for bounded `α`** (Section 5.3): `O(n log n)` time when `α(G) ≤ r`. -/
theorem main_phase3_bounded_alpha {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : NS21Output V} (hV : o.Valid R G) {w : V → R}
    {T : Fin o.k → List (R × Finset V)} (hT : NS21Output.Phase2OK o w T) (hgmg : GMG86SpecAll mat cG)
    {r : ℕ} (hr : alpha G ≤ r) :
    (o.phase3M T mat).time ≤
      (200 + 28 * cG) * ((r + 1) * (Fintype.card V * Nat.log 2 (Fintype.card V) +
        Fintype.card V + 1)) :=
  NS21Output.time_phase3M_le_of_alpha_le hV hT hgmg hr

/-- **The remark at the end of Section 5.3** (Corollary 19 until 23 December 2026, then Theorem 5.2 until
24 December), in the form of the paper: under the assumptions
`m ≥ 1` and `α(G) ≥ 2` of Section 1, the same algorithm runs in `O(α(G) log α(G) (n + m))` time. -/
theorem main_corollary19 (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hgmg : GMG86SpecAll mat cG) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G → 2 ≤ alpha G → 1 ≤ G.edgeFinset.card →
      IsMWSS G w (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).time ≤
        C * (alpha G * Nat.log 2 (alpha G) * (Fintype.card W + G.edgeFinset.card)) :=
  ⟨_, fun G _ I w hcf hα hm => corollary19 (thm4_2 := thm4_2Proved R) hcomps h17 h16
    (NS21.ns21Spec_of_algSpec_weak R h21 h47 h412 hF) hgmg G I w hcf hα hm⟩

/-- **The remark at the end of Section 5.3, for every graph** (the form of the paper until version 23 of 23 December 2026,
before the assumptions `m ≥ 1` and `α(G) ≥ 2`): the same algorithm runs in
`O(α(G) log(α(G) + 2) (n + m + 1))` time. -/
theorem main_corollary19_general (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hgmg : GMG86SpecAll mat cG) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      IsMWSS G w (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).time ≤
        C * (alpha G * (Nat.log 2 (alpha G + 2) + 1) * (Fintype.card W + G.edgeFinset.card + 1) + 1) :=
  ⟨_, fun G _ I w hcf => corollary19_general (thm4_2 := thm4_2Proved R) hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak R h21 h47 h412 hF) hgmg G I w hcf⟩

/-- **Linear time for bounded stability number** (introduction and the paragraph at the end of
Section 5.3, from Lemma 2.2 and Theorem 5.1): for every bound `r` on the
stability number, the algorithm returns a maximum-weight stable set of every claw-free graph with
`α(G) ≤ r` in time linear in the size of the input, `O(n + m)`. -/
theorem main_linear_time_bounded_alpha (hcomps : ComponentsSpec comps cc)
    (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma)
    (hgmg : GMG86SpecAll mat cG) (r : ℕ) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G → alpha G ≤ r →
      IsMWSS G w (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W + G.edgeFinset.card + 1) :=
  corollary19_linear hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak R h21 h47 h412 hF) hgmg r

/-- **Corollary 5.2** (`cor:matching-reduction`): for every matching algorithm `mat` returning a
maximum-weight matching, the algorithm `mwssClawFreeOneMatch` returns a maximum-weight stable set of
every claw-free graph with **one** call of `mat`, on the graph `oneMatchGraph …` (the disjoint union
of the graphs `H̄` of the components), which is simple with at most `3n` vertices and `3n` edges,
and takes at most `C (n² + 1)` steps plus the time of that call. -/
theorem main_corollary5_2 (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hmat : MatchCorrect mat) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      IsMWSS G w (mwssClawFreeOneMatch comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).ret ∧
      (oneMatchGraph comps ns17 (thm4_2Proved R) ns16 ns21 G I w).Simple ∧
      (oneMatchGraph comps ns17 (thm4_2Proved R) ns16 ns21 G I w).nV ≤ 3 * Fintype.card W ∧
      (oneMatchGraph comps ns17 (thm4_2Proved R) ns16 ns21 G I w).nE ≤ 3 * Fintype.card W ∧
      (mwssClawFreeOneMatch comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W ^ 2 + 1) +
          (mat (oneMatchGraph comps ns17 (thm4_2Proved R) ns16 ns21 G I w)
            (oneMatchW comps ns17 (thm4_2Proved R) ns16 ns21 G I w)).time :=
  corollary5_2 hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak R h21 h47 h412 hF) hmat

/-- **Corollary 5.2 with a bound on the matching algorithm**: if `mat` runs in at most `f n_Γ m_Γ`
steps on simple graphs, with `f` monotone, the algorithm takes `O(n²) + f (3n) (3n)` steps. -/
theorem main_corollary5_2_bound (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hmat : MatchCorrect mat)
    (f : ℕ → ℕ → ℕ) (hmono : ∀ a b a' b', a ≤ a' → b ≤ b' → f a b ≤ f a' b')
    (hf : ∀ {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (c : E → R),
      Γ.Simple → (mat Γ c).time ≤ f Γ.nV Γ.nE) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      IsMWSS G w (mwssClawFreeOneMatch comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).ret ∧
      (mwssClawFreeOneMatch comps ns17 (thm4_2Proved R) ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W ^ 2 + 1) + f (3 * Fintype.card W) (3 * Fintype.card W) :=
  corollary5_2_bound hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak R h21 h47 h412 hF) hmat f hmono hf

/-- **Extra: Theorem 20** (`thm:global-int`, removed from the paper on 23 December 2026): for integer weights of magnitude at most `w_max ≥ 1`, the
algorithm with the interleaved matching computation runs in
`O(n² + min{n α(G) log n, n^{3/2} log(n w_max)})` time. -/
theorem main_theorem20 {comps : CompAlg} {ns17 : GraphAlg Finset} {ns16 : MWSSAlg ℤ}
    {ns21 : GraphAlg NS21Result} {gmg dps : MatchAlg ℤ} {cc c17 c16 c21 cG cD : ℕ}
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hgmg : GMG86SpecEven gmg cG)
    (hdps : DPS18Spec dps cD) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → ℤ) (Wm : ℕ), 1 ≤ Wm → (∀ v, |w v| ≤ Wm) → ClawFree G →
      IsMWSS G w (mwssClawFree comps ns17 (thm4_2Proved ℤ) ns16 ns21 (intMatch gmg dps) G I w).ret ∧
      (mwssClawFree comps ns17 (thm4_2Proved ℤ) ns16 ns21 (intMatch gmg dps) G I w).time ≤
        C * (Fintype.card W ^ 2 +
          min (Fintype.card W * alpha G * Nat.log 2 (Fintype.card W))
            (Fintype.card W * Nat.sqrt (Fintype.card W) * (Nat.log 2 (Fintype.card W * Wm) + 1)) +
          1) :=
  theorem20 hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak ℤ h21 h47 h412 hF) hgmg hdps

/-- **The paragraph of Section 5.4** (the "in particular" clause of Theorem 20 until 23 December 2026): for integer weights with `w_max ≤ n^k`, the algorithm runs in
`O(n²)` time. -/
theorem main_theorem20_polynomial {comps : CompAlg} {ns17 : GraphAlg Finset} {ns16 : MWSSAlg ℤ}
    {ns21 : GraphAlg NS21Result} {gmg dps : MatchAlg ℤ} {cc c17 c16 c21 cG cD : ℕ}
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21) (h47 : NS21.NS21Lemma47weak)
    (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma) (hgmg : GMG86SpecEven gmg cG)
    (hdps : DPS18Spec dps cD) (k : ℕ) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → ℤ) (Wm : ℕ), 1 ≤ Wm → Wm ≤ Fintype.card W ^ k →
      (∀ v, |w v| ≤ Wm) → ClawFree G →
      IsMWSS G w (mwssClawFree comps ns17 (thm4_2Proved ℤ) ns16 ns21 (intMatch gmg dps) G I w).ret ∧
      (mwssClawFree comps ns17 (thm4_2Proved ℤ) ns16 ns21 (intMatch gmg dps) G I w).time ≤
        C * (Fintype.card W ^ 2 + 1) :=
  theorem20_polynomial hcomps h17 h16 (NS21.ns21Spec_of_algSpec_weak ℤ h21 h47 h412 hF) hgmg hdps k

/-- **The remark after Theorem 4.2**: on a claw-free graph with `α(G) ≤ 3`, `n ≤ 3 + ⌊√(6m)⌋`, and
the algorithm of Theorem 4.2 (with the cardinality test of Proposition 4.2, constant `c₀`) returns a
maximum-weight stable set in `O(m + 1)` time, at most `7 (1250 + c₀)(m + 1)` steps. -/
theorem main_theorem4_2_edges {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ClawFree G) {c₀ : ℕ} {cardTest : AdjList G → TimeM (Finset V)}
    (hT : Cost.IsNS17CardTest G c₀ cardTest) (I : AdjList G) (w : V → R) (h3 : alpha G ≤ 3) :
    Fintype.card V ≤ 3 + Nat.sqrt (6 * G.edgeFinset.card) ∧
    (∃ S, (Cost.mwssAlphaLeThreeM cardTest I w).ret = .mwss S ∧ IsMWSS G w S) ∧
    (Cost.mwssAlphaLeThreeM cardTest I w).time ≤ 7 * (1250 + c₀) * (G.edgeFinset.card + 1) :=
  ⟨Cost.card_le_three_add_sqrt h3, (Cost.thm4_2_mwssAlphaLeThreeM hG hT I w).1 h3,
    Cost.thm4_2_time_le_edges hG hT I w h3⟩

end MwssClawFree
