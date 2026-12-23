import MwssClawFree.Cost.Main

/-!
# Theorem 20: the word size

Theorem 20 (`thm:global-int`, a Lean extra since 23 December 2026) was stated in the word RAM with
words of `O(log(n w_max))` bits (Section 2, model of computation, until that date), and its running time (`theorem20`, `main_theorem20`) counts
unit-cost operations on integers. This file justifies the unit cost: **every integer formed by our
algorithm** (outside the external algorithms) has absolute value at most `3 (n w_max + 1)`, hence
fits in `⌊log₂ (n w_max)⌋ + 3` bits plus a sign bit (`Fits.natAbs_lt`), when the vertex weights
satisfy `|w(v)| ≤ w_max` and `n w_max ≥ 1`.

## The integers formed by the algorithm

The algorithm only adds, subtracts and compares weights; the integers it forms are the following
(the files where they are formed are given in brackets).

* **Input weights** read from the weight array, on `G`, on a component of `G`, on a boundary
  variant or on a component of it [`Cost/Components`, `Cost/Strips`]: the weight function there is
  `w ∘ φ` for an injective relabelling `φ` (the subtype inclusions), so it is bounded by `w_max`
  pointwise, on a vertex type with at most `n` elements (`relabel_bounds`).
* **Theorem 4.2** (the algorithm of Section 4 for `α ≤ 3`, `Cost.mwssAlphaLeThreeM`, run on the
  components and on the components of the boundary variants) [`Cost/AlphaThree`,
  `Cost/MaxStableTriple`, `Cost/PairAndCandidates`, `Cost/Local`, `Cost/Trie`, `Cost/Sorting`]:
  the pair weights `w(a) + w(b)` (`Cost.pairWeightM`), the triple weights `w(a) + w(b) + w(c)` and
  their partial sum `w(a) + w(b)` (`tripleWt`, recomputed by `argmaxStepM`), and the accumulators of
  `Cost.wtM` (the weight of a candidate set, by one scan of its elements, `Cost.wtStep`): every
  accumulator is the sum of `w` over a sub-multiset of the scanned set (`Cost.wtM_multiset`). The
  sorts and the maxima only compare these values. Bounds: `thm4_2_integers`.
* **Phase II** [`Cost/Strips`]: the optimal value of every boundary variant, computed by
  `solveVariant` as `wt w S` (one addition per vertex of the returned set `S`, whose partial sums
  are sums over subsets of `S`, `abs_multiset_sum_le`) and stored in the table `T` returned by
  `NS21Output.phase2M`.
* **Phase III** [`Cost/Phase3`]: the values `vals.getD j 0` read from `T` by the replacement
  formulas and by the selection (`StripKind.deltaOf`, `StripKind.localOf`, `StripKind.selIdx`,
  including the maxima of case (ii)), the baselines `deltaOf`, the local values `localOf`, the
  replacement weights `NS21Output.replW` (one subtraction), which are the root edge weights given to
  the matching algorithm (`NS21Output.ret_phase3M`); the reconstruction (`selectM`, `unionM`) forms
  no new integer (indices of variants are at most `3`).
* **The integer matching algorithm** `intMatch` [`Cost/Integer`]: the nonnegativity test reads the
  weights `c(e)`; the [GMG86] route receives the doubled weights `2 c(e)`; the scaling route
  receives `Γ^{×2}` with the weights `doubleW c` (those of `Γ` on both copies, `0` on the vertical
  edges).
* Identifiers: the keys of the bucket sort of `removeParallelM` are `rootKey x < kc + k ≤ 3n`
  (`rootKey_lt`); the other indices and counters are vertex identifiers, list positions and step
  counts of `O(log n)` bits, as in the unit-cost RAM.

The weight of the returned stable set is not computed by the algorithm.

## What is not covered

The integers manipulated **inside the external algorithms** are the business of those papers and
are not bounded here; only their inputs are: the connected components (`ComponentsSpec`) and the
algorithms of [NS17] (`NS17Spec`) and [NS21] (`NS21.NS21AlgSpec`) receive no weights; [NS16] (`NS16Spec`)
receives the weights `w ∘ φ` of a component, bounded by `w_max`; [GMG86] (`GMG86SpecAll`) receives
the weights `2 w*` in `[0, 2 n w_max]`; [DPS18] (`DPS18Spec`) receives the weights of `H̄^{×2}` in
`[0, n w_max]`. In particular the statement of Section 5.4 about the integers computed inside the
primal–dual algorithm of [GMG86] run on the even weights `2 w*` is a property of the black box,
not formalized: the hypothesis on [GMG86] says nothing about its dual variables. It rests on two
literature statements, recorded here for the word-size claim (nothing in Lean depends on them):

* *integrality*: H. N. Gabow and R. E. Tarjan, *Faster scaling algorithms for general graph
  matching problems*, J. ACM 38(4) (1991), Section 1.1, p. 823: "If all given costs are even
  integers, and all y values are initialized to have the same parity, then all quantities
  computed by the algorithm are integers";
* *magnitude*: H. N. Gabow, *Data structures for weighted matching and extensions to b-matching
  and f-factors*, ACM Trans. Algorithms 14(3) (2018), Appendix B: every `y` and `z` value is at
  most `2 W b(V)`, where `W` is the largest edge weight; for ordinary matching `b ≡ 1`, so the
  bound is `2 n_Γ W`, with `W ≤ 2 n w_max` for the weights `2 w*`, a polynomial in `n w_max`; hence
  words of `O(log(n w_max))` bits suffice. The word size used inside [DPS18] is not covered either:
`DPS18Spec` bounds only its running time (the paper notes that [DPS18] does not fix a model).

## Results

* `abs_wt_le_card_mul`, `abs_wt_le`, `abs_multiset_sum_le`, `relabel_bounds`: sums of weights of
  vertex sets, and their partial sums, have absolute value at most `n w_max`;
* `thm4_2_integers`: the integers of Theorem 4.2 (`Cost.pairWeightM`, `tripleWt`, `Cost.wtStep`
  accumulators) are at most `3 w_max` in absolute value, or `n w_max` for the sums over sets;
* `phaseBounds`: the integers of Phases II and III and the inputs of the matching algorithm lie in
  `[0, n w_max]`, or `[0, 2 n w_max]` for `2 w*` (structure `PhaseBounds`);
* `solveConnected_wordBounds`: for the algorithm for a connected claw-free graph, whenever it runs
  Phases II and III (Theorem 4.2 answers `stableFour` and [NS21] returns strips), the run is Phase II
  followed by Phase III with the table `T` of Phase II, and `PhaseBounds` holds for `T`;
* **`theorem20_wordSize`**: for the algorithm of Theorem 20,
  `mwssClawFree comps ns17 (thm4_2Proved ℤ) ns16 ns21 (intMatch gmg dps)`, every integer listed
  above, on every component of `G`, satisfies `|x| ≤ 3 (n w_max + 1)` (`Fits`), hence fits in
  `⌊log₂ (n w_max)⌋ + 3` bits plus a sign (`Fits.natAbs_lt`).
-/

namespace MwssClawFree

open Finset TimeM

namespace WordSize

/-! ## The word bound -/

/-- **The word bound of Theorem 20**: `|x| ≤ 3 (n w_max + 1)`. -/
def Fits (n Wm : ℕ) (x : ℤ) : Prop := |x| ≤ 3 * ((n : ℤ) * Wm + 1)

/-- An integer of absolute value at most `K (N + 1)` has fewer than
`⌊log₂ N⌋ + ⌊log₂ K⌋ + 2` bits. -/
theorem natAbs_lt_two_pow {x : ℤ} {K N : ℕ} (h : |x| ≤ (K : ℤ) * ((N : ℤ) + 1)) :
    x.natAbs < 2 ^ (Nat.log 2 N + Nat.log 2 K + 2) := by
  have h1 : (x.natAbs : ℤ) ≤ ((K * (N + 1) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  have h2 : x.natAbs ≤ K * (N + 1) := by exact_mod_cast h1
  have hK := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) K
  have hNl := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
  have h3 : K * (N + 1) < 2 ^ (Nat.log 2 N + Nat.log 2 K + 2) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · simp
    calc K * (N + 1) ≤ K * 2 ^ (Nat.log 2 N).succ := Nat.mul_le_mul_left _ hNl
      _ < 2 ^ (Nat.log 2 K).succ * 2 ^ (Nat.log 2 N).succ :=
          Nat.mul_lt_mul_of_pos_right hK (by positivity)
      _ = 2 ^ (Nat.log 2 N + Nat.log 2 K + 2) := by rw [← pow_add]; congr 1; omega
  omega

/-- **An integer satisfying the word bound fits in `⌊log₂ (n w_max)⌋ + 3` bits** (plus a sign
bit), that is in `O(log(n w_max))` bits when `n w_max ≥ 1`. -/
theorem Fits.natAbs_lt {n Wm : ℕ} {x : ℤ} (h : Fits n Wm x) :
    x.natAbs < 2 ^ (Nat.log 2 (n * Wm) + 3) := by
  have h' : |x| ≤ ((3 : ℕ) : ℤ) * (((n * Wm : ℕ) : ℤ) + 1) := by
    unfold Fits at h; push_cast; exact h
  have := natAbs_lt_two_pow h'
  have h3 : Nat.log 2 3 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  rwa [h3] at this

theorem fits_of_mem {n Wm : ℕ} {x B : ℤ} (hB : B ≤ 3 * ((n : ℤ) * Wm + 1)) (h0 : 0 ≤ x)
    (hx : x ≤ B) : Fits n Wm x := by
  unfold Fits; rw [abs_of_nonneg h0]; exact hx.trans hB

/-! ## Sums of weights -/

section Sums

variable {V : Type}

/-- The sum of the weights of a set of `s` vertices has absolute value at most `s w_max`. -/
theorem abs_wt_le_card_mul (w : V → ℤ) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) (S : Finset V) :
    |wt w S| ≤ (S.card : ℤ) * Wm := by
  unfold wt
  calc |∑ v ∈ S, w v| ≤ ∑ v ∈ S, |w v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ S, (Wm : ℤ) := sum_le_sum fun v _ => hw v
    _ = _ := by simp

/-- **The sum of the weights of any vertex set has absolute value at most `n w_max`.** -/
theorem abs_wt_le [Fintype V] (w : V → ℤ) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) (S : Finset V) :
    |wt w S| ≤ (Fintype.card V : ℤ) * Wm :=
  (abs_wt_le_card_mul w Wm hw S).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (by positivity))

/-- **Partial sums.** A sum of the weights over a sub-multiset of (the list of the elements of) a
set `S` has absolute value at most `|S| w_max`: this covers every partial sum formed while the
weight of `S` is computed by one scan of its elements, in any order (the accumulators of
`Cost.wtM`, and the sum `wt w S` of `solveVariant`). -/
theorem abs_multiset_sum_le (w : V → ℤ) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) (S : Finset V)
    {s : Multiset V} (hs : s ≤ S.val) : |(s.map w).sum| ≤ (S.card : ℤ) * Wm := by
  have hnd : s.Nodup := Multiset.nodup_of_le hs S.nodup
  have e : (s.map w).sum = wt w ⟨s, hnd⟩ := by simp [wt, Finset.sum_eq_multiset_sum]
  rw [e]
  refine (abs_wt_le_card_mul w Wm hw _).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : (⟨s, hnd⟩ : Finset V).card ≤ S.card := Multiset.card_le_card hs
  exact_mod_cast this

/-- **Relabelled weights.** The weight functions used on a component of `G`, on a boundary variant
of a strip and on a component of a variant are `w ∘ φ` for an injective `φ` (subtype inclusions):
they are bounded by `w_max`, on a vertex type with at most `n` elements, so every sum over a vertex
set has absolute value at most `n w_max`. -/
theorem relabel_bounds [Fintype V] {X : Type} [Fintype X] (w : V → ℤ) (Wm : ℕ)
    (hw : ∀ v, |w v| ≤ Wm) (φ : X → V) (hφ : Function.Injective φ) :
    (∀ x, |w (φ x)| ≤ Wm) ∧ Fintype.card X ≤ Fintype.card V ∧
      ∀ S : Finset X, |wt (fun x => w (φ x)) S| ≤ (Fintype.card V : ℤ) * Wm := by
  have hc := Fintype.card_le_of_injective φ hφ
  refine ⟨fun x => hw (φ x), hc, fun S => ?_⟩
  refine (abs_wt_le (fun x => w (φ x)) Wm (fun x => hw (φ x)) S).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Sums

/-! ## Theorem 4.2 -/

section Thm4_2

variable {V : Type} [Fintype V]

/-- **The integers formed by the algorithm of Theorem 4.2** (`Cost.mwssAlphaLeThreeM`), for weights
bounded by `w_max` on a vertex type with `n` elements: the weights read, the pair weights
(`Cost.pairWeightM`), the triple weights `tripleWt` and their partial sums (`argmaxStepM`), and
every accumulator of `Cost.wtM` on a set `C` (the fold `Cost.wtStep` over a sub-multiset of the
elements of `C`). -/
theorem thm4_2_integers (w : V → ℤ) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) :
    (∀ p : V × V, |(Cost.pairWeightM w p).ret| ≤ 2 * Wm) ∧
    (∀ t : V × V × V, |w t.1 + w t.2.1| ≤ 2 * Wm ∧ |tripleWt w t| ≤ 3 * Wm) ∧
    (∀ (C : Finset V) (s : Multiset V), s ≤ C.val →
      |(s.foldr (Cost.wtStep w) (pure 0)).ret| ≤ (Fintype.card V : ℤ) * Wm) := by
  have h2 : ∀ a b : V, |w a + w b| ≤ 2 * Wm := fun a b => by
    have := abs_add_le (w a) (w b); have := hw a; have := hw b; linarith
  refine ⟨fun p => by simpa using h2 p.1 p.2, fun t => ⟨h2 _ _, ?_⟩, fun C s hs => ?_⟩
  · unfold tripleWt
    have := abs_add_le (w t.1 + w t.2.1) (w t.2.2); have := h2 t.1 t.2.1; have := hw t.2.2
    linarith
  · rw [(Cost.wtM_multiset w s).1]
    exact (abs_multiset_sum_le w Wm hw C hs).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ C) (by positivity))

/-- The integers of Theorem 4.2 satisfy the word bound (`n ≥ 1` since a vertex exists). -/
theorem thm4_2_fits (w : V → ℤ) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) :
    (∀ v, Fits (Fintype.card V) Wm (w v)) ∧
    (∀ p : V × V, Fits (Fintype.card V) Wm (Cost.pairWeightM w p).ret) ∧
    (∀ t : V × V × V, Fits (Fintype.card V) Wm (w t.1 + w t.2.1) ∧
      Fits (Fintype.card V) Wm (tripleWt w t)) ∧
    (∀ (C : Finset V) (s : Multiset V), s ≤ C.val →
      Fits (Fintype.card V) Wm (s.foldr (Cost.wtStep w) (pure 0)).ret) := by
  obtain ⟨hp, ht, hs⟩ := thm4_2_integers w Wm hw
  have hn : ∀ _v : V, (Wm : ℤ) ≤ (Fintype.card V : ℤ) * Wm := fun v => by
    have : (1 : ℤ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨v⟩
    nlinarith
  have hW : (0 : ℤ) ≤ Wm := by positivity
  refine ⟨fun v => ?_, fun p => ?_, fun t => ⟨?_, ?_⟩, fun C s h => ?_⟩ <;> unfold Fits
  · have := hw v; have := hn v; linarith
  · have := hp p; have := hn p.1; linarith
  · have := (ht t).1; have := hn t.1; linarith
  · have := (ht t).2; have := hn t.1; linarith
  · have := hs C s h; have : (0 : ℤ) ≤ (Fintype.card V : ℤ) * Wm := by positivity
    linarith

end Thm4_2

/-! ## Phases II and III -/

section Phases

variable {V : Type} [DecidableEq V]

/-- A list of integers in `[0, B]` read at any position with default `0` gives an integer in
`[0, B]`. -/
theorem getD_mem {l : List ℤ} {B : ℤ} (hB : 0 ≤ B) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ B) (j : ℕ) :
    0 ≤ l.getD j 0 ∧ l.getD j 0 ≤ B := by
  induction l generalizing j with
  | nil => simp [hB]
  | cons a l ih =>
    cases j with
    | zero => simpa using h a (by simp)
    | succ j => simpa using ih (fun x hx => h x (by simp [hx])) j

omit [DecidableEq V] in
/-- The local value computed by the replacement formulas from values in `[0, B]` lies in `[0, B]`
(case (ii) takes a maximum). -/
theorem localOf_mem (k : StripKind V) {vals : List ℤ} {B : ℤ}
    (h : ∀ j, 0 ≤ vals.getD j 0 ∧ vals.getD j 0 ≤ B) (g : Fin k.gadgetCard) :
    0 ≤ k.localOf vals g ∧ k.localOf vals g ≤ B := by
  cases k with
  | one A => exact h 1
  | sameClass A A' =>
    exact ⟨le_max_of_le_left (le_max_of_le_left (h 1).1),
      max_le (max_le (h 1).2 (h 2).2) (h 3).2⟩
  | diffClass A A' =>
    simp only [StripKind.localOf]
    fin_cases g
    · exact h 1
    · exact h 2
    · exact h 3

omit [DecidableEq V] in
/-- The optimal value of an induced subgraph on `U` lies in `[0, |U| w_max]` (the empty set is
stable; Section 5.4: "the optimal value of every boundary variant of the `i`-th strip is an
integer in `[0, n_i w_max]`"). -/
theorem alphaW_mem (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → ℤ) (Wm : ℕ)
    (hw : ∀ v, |w v| ≤ Wm) (U : Finset V) :
    0 ≤ alphaW H w U ∧ alphaW H w U ≤ (U.card : ℤ) * Wm := by
  refine ⟨alphaW_nonneg H w U, alphaW_le_iff.2 fun S hSU _ => ?_⟩
  refine (le_abs_self _).trans ((abs_wt_le_card_mul w Wm hw S).trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hSU) (by positivity)

/-- **The integers of Phases II and III and the inputs of the matching algorithm**, for the
decomposition `o` and the table `T` of Phase II, all in `[0, B]` (in `[0, 2B]` for the doubled
weights):

* `values`: the optimal values of the boundary variants stored in `T` (computed by `solveVariant`
  as `wt w S`);
* `reads`: every value `vals.getD j 0` read from `T` by the replacement formulas and by the
  selection `selIdx`;
* `delta`, `localVal`: the baselines `deltaOf` and the local values `localOf`;
* `repl`: the replacement weights `replW`, which are the root edge weights given to the matching
  algorithm (`NS21Output.ret_phase3M`), and which `intMatch` reads in its nonnegativity test;
* `doubled`: the weights `2 w*` given to [GMG86] by `intMatch`;
* `dblGraph`: the weights `doubleW w*` of `H̄^{×2}` given to [DPS18] by `intMatch`. -/
structure PhaseBounds (o : NS21Output V) (T : Fin o.k → List (ℤ × Finset V)) (B : ℤ) : Prop where
  values : ∀ i, ∀ r ∈ T i, 0 ≤ r.1 ∧ r.1 ≤ B
  reads : ∀ i (j : ℕ), 0 ≤ ((T i).map Prod.fst).getD j 0 ∧ ((T i).map Prod.fst).getD j 0 ≤ B
  delta : ∀ i, 0 ≤ StripKind.deltaOf ((T i).map Prod.fst) ∧
    StripKind.deltaOf ((T i).map Prod.fst) ≤ B
  localVal : ∀ i (g : Fin (o.C.strip i).kind.gadgetCard),
    0 ≤ (o.C.strip i).kind.localOf ((T i).map Prod.fst) g ∧
      (o.C.strip i).kind.localOf ((T i).map Prod.fst) g ≤ B
  repl : ∀ x, 0 ≤ o.replW T x ∧ o.replW T x ≤ B
  doubled : ∀ x, 0 ≤ 2 * o.replW T x ∧ 2 * o.replW T x ≤ 2 * B
  dblGraph : ∀ f : ReplVertex o.C.strip ⊕ ReplVertex o.C.strip ⊕ (Fin o.kc ⊕ Fin o.k),
    0 ≤ doubleW (o.replW T) f ∧ doubleW (o.replW T) f ≤ B

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The integers of Phases II and III lie in `[0, n w_max]`** (`[0, 2 n w_max]` for the doubled
weights), whenever the table `T` holds the optimal values of the boundary variants (`Phase2OK`,
which holds for the output of `phase2M`, `phase2OK_phase2M`). -/
theorem phaseBounds {o : NS21Output V} {T : Fin o.k → List (ℤ × Finset V)} {w : V → ℤ}
    (hT : NS21Output.Phase2OK o w T) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) :
    PhaseBounds o T ((Fintype.card V : ℤ) * Wm) := by
  set B : ℤ := (Fintype.card V : ℤ) * Wm
  have hB : 0 ≤ B := by positivity
  have hval : ∀ i, ∀ r ∈ T i, 0 ≤ r.1 ∧ r.1 ≤ B := by
    intro i r hr
    obtain ⟨p, -, hr1, -⟩ := (hT i).mem_right r hr
    rw [hr1]
    obtain ⟨h0, h1⟩ := alphaW_mem (o.C.strip i).graph w Wm hw ((o.C.strip i).vset p)
    exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_univ _) (by positivity))⟩
  have hreads : ∀ i (j : ℕ), 0 ≤ ((T i).map Prod.fst).getD j 0 ∧
      ((T i).map Prod.fst).getD j 0 ≤ B := fun i j =>
    getD_mem hB (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact hval i r hr) j
  have hrepl : ∀ x, 0 ≤ o.replW T x ∧ o.replW T x ≤ B := fun x =>
    ⟨(o.replW_bounds hT x).1, (o.replW_bounds hT x).2.trans (by
      calc ∑ v, |w v| ≤ ∑ _v : V, (Wm : ℤ) := sum_le_sum fun v _ => hw v
        _ = B := by simp [B])⟩
  refine ⟨hval, hreads, fun i => hreads i 0, fun i g => localOf_mem _ (hreads i) g, hrepl,
    fun x => ⟨by linarith [(hrepl x).1], by linarith [(hrepl x).2]⟩, ?_⟩
  rintro (e | e | x)
  · exact hrepl e
  · exact hrepl e
  · exact ⟨le_rfl, hB⟩

omit [DecidableEq V] [Fintype V] in
/-- `PhaseBounds` for `B = n w_max` gives the word bound for each of its integers. -/
theorem PhaseBounds.fits {o : NS21Output V} {T : Fin o.k → List (ℤ × Finset V)} {n Wm : ℕ}
    (h : PhaseBounds o T ((n : ℤ) * Wm)) :
    (∀ i, ∀ r ∈ T i, Fits n Wm r.1) ∧
    (∀ i (j : ℕ), Fits n Wm (((T i).map Prod.fst).getD j 0)) ∧
    (∀ i, Fits n Wm (StripKind.deltaOf ((T i).map Prod.fst))) ∧
    (∀ i (g : Fin (o.C.strip i).kind.gadgetCard),
      Fits n Wm ((o.C.strip i).kind.localOf ((T i).map Prod.fst) g)) ∧
    (∀ x, Fits n Wm (o.replW T x)) ∧ (∀ x, Fits n Wm (2 * o.replW T x)) ∧
    (∀ f : ReplVertex o.C.strip ⊕ ReplVertex o.C.strip ⊕ (Fin o.kc ⊕ Fin o.k),
      Fits n Wm (doubleW (o.replW T) f)) := by
  have hB : (n : ℤ) * Wm ≤ 3 * ((n : ℤ) * Wm + 1) := by
    have : (0 : ℤ) ≤ (n : ℤ) * Wm := by positivity
    linarith
  have hB2 : 2 * ((n : ℤ) * Wm) ≤ 3 * ((n : ℤ) * Wm + 1) := by
    have : (0 : ℤ) ≤ (n : ℤ) * Wm := by positivity
    linarith
  exact ⟨fun i r hr => fits_of_mem hB (h.values i r hr).1 (h.values i r hr).2,
    fun i j => fits_of_mem hB (h.reads i j).1 (h.reads i j).2,
    fun i => fits_of_mem hB (h.delta i).1 (h.delta i).2,
    fun i g => fits_of_mem hB (h.localVal i g).1 (h.localVal i g).2,
    fun x => fits_of_mem hB (h.repl x).1 (h.repl x).2,
    fun x => fits_of_mem hB2 (h.doubled x).1 (h.doubled x).2,
    fun f => fits_of_mem hB (h.dblGraph f).1 (h.dblGraph f).2⟩

omit [DecidableEq V] [Fintype V] in
/-- **The identifiers of the bucket sort** of `removeParallelM` are less than `kc + k ≤ 3n`. -/
theorem rootKey_lt (o : NS21Output V) (x : Fin o.kc ⊕ Fin o.k) : o.rootKey x < o.kc + o.k := by
  rcases x with c | i
  · simp only [NS21Output.rootKey, Sum.elim_inl]; omega
  · simp only [NS21Output.rootKey, Sum.elim_inr]; omega

theorem kc_add_k_le {o : NS21Output V} (hV : o.Valid ℤ G) : o.kc + o.k ≤ 3 * Fintype.card V := by
  have hk : o.k ≤ Fintype.card V := by simpa using o.C.card_le
  have := o.kc_le hV.cls_used
  omega

end Phases

/-! ## The algorithm for a connected graph, and the algorithm of Theorem 20 -/

section Algorithm

variable {comps : CompAlg} {ns17 : GraphAlg Finset} {thm4_2 : Thm4_2Cost ℤ} {ns16 : MWSSAlg ℤ}
  {ns21 : GraphAlg NS21Result} {mat : MatchAlg ℤ} {cc c17 c16 c21 : ℕ}

/-- **Word bounds for the algorithm for a connected claw-free graph.** Whenever the run of
`solveConnected` executes Phases II and III, that is the algorithm of Theorem 4.2 answers
`stableFour` (`hr`) and the decomposition of [NS21] returns the strips `o` (`hd`), the result is
that of Phase III run on the table `T` of Phase II, the matching algorithm receives `H̄` with the
weights `replW T`, and every integer of Phases II and III and every input weight of the matching
algorithm lies in `[0, n w_max]` (`[0, 2 n w_max]` for `2 w*`), for an arbitrary matching
algorithm `mat`. -/
theorem solveConnected_wordBounds (h17 : NS17Spec ns17 c17) (hcomps : ComponentsSpec comps cc)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec ℤ ns21 c21)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → ℤ) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) (hcf : ClawFree G)
    (hconn : G.Connected) {S : Finset W}
    (hr : (thm4_2.alg G I (ns17 G I).ret w).ret = .stableFour S)
    {o : NS21Output W} {hL : o.ListsOK} (hd : (ns21 G I).ret = .strips o hL) :
    (solveConnected comps ns17 thm4_2 ns16 ns21 mat G I w).ret =
        (o.phase3M (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret mat).ret ∧
      (o.phase3M (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret mat).ret =
        (o.unionM (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret
          (o.selectM (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret
            (o.barList (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret)
            (mat (o.barGraph (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret)
              (o.replW (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret)).ret).ret).ret ∧
      PhaseBounds o (NS21Output.phase2M comps ns17 thm4_2 ns16 hL I.vs w).ret
        ((Fintype.card W : ℤ) * Wm) := by
  obtain ⟨hcert, -⟩ := h17 G I hcf
  have hret := thm4_2.ret_eq G I _ w hcf hcert
  rw [hr] at hret
  have h4 := (thm4_2_eq_stableFour hcert hret.symm).2.2
  obtain ⟨hres, -⟩ := h21 G I hcf hconn h4
  rw [hd] at hres
  refine ⟨?_, NS21Output.ret_phase3M _ _ mat, phaseBounds
    (phase2OK_phase2M hres hL hcf hcomps h17 h16 I.vs w) Wm hw⟩
  unfold solveConnected
  simp only [ret_bind, hr, hd]

/-- **Word size of Theorem 20** (`thm:global-int`). For the algorithm of Theorem 20,
`mwssClawFree comps ns17 (thm4_2Proved ℤ) ns16 ns21 (intMatch gmg dps)`, on a claw-free graph with
`n` vertices and integer weights with `|w(v)| ≤ w_max`, the integers listed below satisfy
`|x| ≤ 3 (n w_max + 1)` (`Fits n w_max x`), hence fit in `⌊log₂ (n w_max)⌋ + 3` bits plus a sign
(`Fits.natAbs_lt`). The list is the set of weight-derived integers formed by the algorithm outside
the external algorithms, as identified by reading the code of the cost model (module docstring);
that it is exhaustive is not a Lean statement:

1. **Theorem 4.2 and relabelled weights**: for every weight function `w ∘ φ` used by the algorithm
   (`φ` injective: the subtype inclusions of the components of `G`, of the boundary variants and of
   their components), the weights read, the pair weights of `Cost.pairWeightM`, the triple weights
   `tripleWt` and their partial sums, the accumulators of `Cost.wtM` (sums over sub-multisets of a
   set), and the weight of every vertex set (computed by `solveVariant`, with the partial sums of
   item 1);
2. **Phases II and III**: on every component `K` of `G` on which the run executes Phases II and
   III (Theorem 4.2 answers `stableFour` and [NS21] returns strips `o`), the run of the component is
   Phase III on the table `T` of Phase II, and the values stored in `T`, the values read from it,
   the baselines, the local values, the replacement weights (the root edge weights given to
   `intMatch`), the doubled weights `2 w*` given to [GMG86] and the weights of `H̄^{×2}` given to
   [DPS18] satisfy the word bound.

The integers formed inside the external algorithms ([NS16], [GMG86], [DPS18]; the components,
[NS17] and [NS21] receive no weights) are not bounded here: only their inputs are. -/
theorem theorem20_wordSize {gmg dps : MatchAlg ℤ} (hcomps : ComponentsSpec comps cc)
    (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16) (h21 : NS21.NS21AlgSpec ns21 c21)
    (h47 : NS21.NS21Lemma47weak) (h412 : NS21.NS21Lemma412weak) (hF : NS21.FouquetLemma)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → ℤ) (Wm : ℕ) (hw : ∀ v, |w v| ≤ Wm) (hcf : ClawFree G) :
    -- 1. relabelled weights, Theorem 4.2, sums over vertex sets
    (∀ {X : Type} [Fintype X] (φ : X → W), Function.Injective φ →
      (∀ x, Fits (Fintype.card W) Wm (w (φ x))) ∧
      (∀ p : X × X, Fits (Fintype.card W) Wm (Cost.pairWeightM (fun x => w (φ x)) p).ret) ∧
      (∀ t : X × X × X, Fits (Fintype.card W) Wm (w (φ t.1) + w (φ t.2.1)) ∧
        Fits (Fintype.card W) Wm (tripleWt (fun x => w (φ x)) t)) ∧
      (∀ (C : Finset X) (s : Multiset X), s ≤ C.val →
        Fits (Fintype.card W) Wm (s.foldr (Cost.wtStep fun x => w (φ x)) (pure 0)).ret) ∧
      (∀ S : Finset X, Fits (Fintype.card W) Wm (wt (fun x => w (φ x)) S))) ∧
    -- 2. Phases II and III on every component
    (∀ K ∈ (comps G I).ret, ∀ {S : Finset {x // x ∈ K.D}} {o : NS21Output {x // x ∈ K.D}}
      {hL : o.ListsOK},
      ((thm4_2Proved ℤ).alg (indG G K.D) K.I (ns17 (indG G K.D) K.I).ret
        (fun x => w x.1)).ret = .stableFour S →
      (ns21 (indG G K.D) K.I).ret = .strips o hL →
      (solveConnected comps ns17 (thm4_2Proved ℤ) ns16 ns21 (intMatch gmg dps) (indG G K.D) K.I
          (fun x => w x.1)).ret =
        (o.phase3M (NS21Output.phase2M comps ns17 (thm4_2Proved ℤ) ns16 hL K.I.vs
          (fun x => w x.1)).ret (intMatch gmg dps)).ret ∧
      let T := (NS21Output.phase2M comps ns17 (thm4_2Proved ℤ) ns16 hL K.I.vs (fun x => w x.1)).ret
      (∀ i, ∀ r ∈ T i, Fits (Fintype.card W) Wm r.1) ∧
      (∀ i (j : ℕ), Fits (Fintype.card W) Wm (((T i).map Prod.fst).getD j 0)) ∧
      (∀ i, Fits (Fintype.card W) Wm (StripKind.deltaOf ((T i).map Prod.fst))) ∧
      (∀ i (g : Fin (o.C.strip i).kind.gadgetCard),
        Fits (Fintype.card W) Wm ((o.C.strip i).kind.localOf ((T i).map Prod.fst) g)) ∧
      (∀ x, Fits (Fintype.card W) Wm (o.replW T x)) ∧
      (∀ x, Fits (Fintype.card W) Wm (2 * o.replW T x)) ∧
      (∀ f : ReplVertex o.C.strip ⊕ ReplVertex o.C.strip ⊕ (Fin o.kc ⊕ Fin o.k),
        Fits (Fintype.card W) Wm (doubleW (o.replW T) f))) := by
  refine ⟨fun {X} _ φ hφ => ?_, fun K hK S o hL hr hd => ?_⟩
  · obtain ⟨hwφ, hc, hS⟩ := relabel_bounds w Wm hw φ hφ
    have hc' : (Fintype.card X : ℤ) * Wm ≤ (Fintype.card W : ℤ) * Wm :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    have hW : (0 : ℤ) ≤ Wm := by positivity
    obtain ⟨-, hp, ht, hs⟩ := thm4_2_fits (fun x => w (φ x)) Wm hwφ
    refine ⟨fun x => ?_, fun p => ?_, fun t => ⟨?_, ?_⟩, fun C s h => ?_, fun S => ?_⟩ <;>
      unfold Fits
    · have := hwφ x
      have : (Wm : ℤ) ≤ (Fintype.card W : ℤ) * Wm := by
        have : (1 : ℤ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos_iff.2 ⟨φ x⟩
        nlinarith
      linarith
    · have := hp p; unfold Fits at this; linarith
    · have := (ht t).1; unfold Fits at this; linarith
    · have := (ht t).2; unfold Fits at this; linarith
    · have := hs C s h; unfold Fits at this; linarith
    · have := hS S; have : (0 : ℤ) ≤ (Fintype.card W : ℤ) * Wm := by positivity
      linarith
  · obtain ⟨hLc, -⟩ := hcomps G I
    have hwK : ∀ x : {x // x ∈ K.D}, |w x.1| ≤ Wm := fun x => hw x.1
    obtain ⟨hrun, -, hB⟩ := solveConnected_wordBounds (thm4_2 := thm4_2Proved ℤ)
      (mat := intMatch gmg dps) h17 hcomps h16 (NS21.ns21Spec_of_algSpec_weak ℤ h21 h47 h412 hF) (indG G K.D) K.I (fun x => w x.1) Wm hwK
      (hcf.indG K.D) (hLc.connected K hK) hr hd
    refine ⟨hrun, ?_⟩
    have hcK : Fintype.card {x // x ∈ K.D} ≤ Fintype.card W :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    have hcard : (Fintype.card {x // x ∈ K.D} : ℤ) * Wm ≤ (Fintype.card W : ℤ) * Wm :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcK) (by positivity)
    have hB' : PhaseBounds o (NS21Output.phase2M comps ns17 (thm4_2Proved ℤ) ns16 hL K.I.vs
        (fun x => w x.1)).ret ((Fintype.card W : ℤ) * Wm) :=
      ⟨fun i r hr => ⟨(hB.values i r hr).1, (hB.values i r hr).2.trans hcard⟩,
        fun i j => ⟨(hB.reads i j).1, (hB.reads i j).2.trans hcard⟩,
        fun i => ⟨(hB.delta i).1, (hB.delta i).2.trans hcard⟩,
        fun i g => ⟨(hB.localVal i g).1, (hB.localVal i g).2.trans hcard⟩,
        fun x => ⟨(hB.repl x).1, (hB.repl x).2.trans hcard⟩,
        fun x => ⟨(hB.doubled x).1, (hB.doubled x).2.trans (by linarith)⟩,
        fun f => ⟨(hB.dblGraph f).1, (hB.dblGraph f).2.trans hcard⟩⟩
    exact hB'.fits

end Algorithm

end WordSize

end MwssClawFree
