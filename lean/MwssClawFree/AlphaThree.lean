import MwssClawFree.Basic

/-!
# Maximum-weight stable sets when `α(G) ≤ 3`

This file covers the following objects of the paper (Section 4.5, `sec:alpha3`):

* **Proposition 4.5** (`prop:cardinality`, from NS17, Theorem 2.1): enters only as an explicit
  hypothesis on the data received by the algorithm, `IsCardinalityCertificate G C`: the set `C`
  is a stable set with exactly `min{α(G), 4}` vertices. The existence of such a set is elementary
  and is proved here (`exists_isCardinalityCertificate`); the external content of NS17,
  Theorem 2.1 is its construction in `O(n + m)` time, which enters the running-time statements of
  `MwssClawFree.Cost.AlphaThree` as the hypothesis `IsNS17CardTest`.
* **Theorem 4.6** (`thm:alpha3`), correctness: the procedure `alphaThreeMWSS` of the proof of the
  theorem, written as a computable function parameterized by two solver functions (one for an
  optimal pair, one for an optimal triple), with its correctness theorems `thm4_6_alphaThree`,
  `thm4_6_eq_mwss`, `thm4_6_eq_stableFour` and `thm4_6_eq_mwss_iff`.

## The procedure

Following the proof of Theorem 4.6, `alphaThreeMWSS pairSolver tripleSolver C w vs`

1. stops with `stableFour C` if the certificate `C` has (at least) four vertices; then `C` is a
   stable set with four vertices, so `α(G) ≥ 4`;
2. otherwise `α(G) ≤ 3` is certified and the procedure returns `mwss S`, where `S` is a heaviest
   set among the empty set, a heaviest vertex, the optimal pair returned by `pairSolver` and the
   optimal triple returned by `tripleSolver`, whenever the last two exist.

The solvers are specified by `IsOptimalOfCardAnswer G w k`: the answer `some S` is a maximum-weight
stable set with `k` vertices, and `none` means that no stable set with `k` vertices exists. They
are instantiated with Lemma 3.1 (`optPair`) and Algorithm 2 (`MaxStableTriple`) in
`MwssClawFree.MaxStableTriple`.

## Modelling choices

* As in `MwssClawFree.StablePair`, the vertices are given as a list `vs` with `∀ v, v ∈ vs`
  (repetitions allowed), since a computable function cannot enumerate a `Fintype`.
* The correctness of the procedure needs neither claw-freeness nor any property of `G` beyond the
  specifications of the certificate and of the two solvers; claw-freeness enters only through
  them (NS17, Theorem 2.1, and Theorem 4.4).
* The paper's theorem produces "a stable set of cardinality at least four" when `α(G) ≥ 4`; the
  formal statement gives exactly four vertices, which is stronger.
-/

namespace MwssClawFree

open Finset

variable {V : Type*} {R : Type*} [AddCommGroup R] [LinearOrder R]

/-! ## Proposition 4.5: the cardinality certificate -/

section Certificate

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **External hypothesis** (NS17, Theorem 2.1): `C` is a stable set of `G` with exactly
`min{α(G), 4}` vertices. This is the output of the routine of **Proposition 4.5**
(prop:cardinality), which, for a claw-free graph `G`, constructs such a set in `O(n + m)` time;
the algorithm of Theorem 4.6 receives `C` as input. In this file only the property of the output
enters the statements; the construction time is a hypothesis of `MwssClawFree.Cost.AlphaThree`. The
mere existence of such a set is elementary (`exists_isCardinalityCertificate`), so this
hypothesis is satisfiable and encodes no open point. -/
def IsCardinalityCertificate (C : Finset V) : Prop :=
  IsStable G C ∧ C.card = min (alpha G) 4

/-- Some set satisfies the hypothesis `IsCardinalityCertificate` (with no assumption on `G`). -/
theorem exists_isCardinalityCertificate : ∃ C : Finset V, IsCardinalityCertificate G C := by
  obtain ⟨S, hS, hcard⟩ := exists_stable_card_alpha G
  obtain ⟨C, hCS, hC⟩ := Finset.exists_subset_card_eq (s := S) (n := min (alpha G) 4)
    (by rw [hcard]; exact min_le_left _ _)
  exact ⟨C, fun x hx y hy => hS (hCS hx) (hCS hy), hC⟩

variable {G}

omit [DecidableEq V] in
theorem IsCardinalityCertificate.card_eq_four_iff {C : Finset V}
    (hC : IsCardinalityCertificate G C) : 4 ≤ C.card ↔ 4 ≤ alpha G := by
  rw [hC.2]
  omega

end Certificate

/-! ## Specification of the solvers -/

variable (G : SimpleGraph V)

/-- Specification of a solver for maximum-weight stable sets with `k` vertices (optimal pairs for
`k = 2`, optimal triples for `k = 3`): the answer `some S` is a stable set with `k` vertices of
maximum weight among the stable sets with `k` vertices, and the answer `none` means that `G` has
no stable set with `k` vertices. -/
def IsOptimalOfCardAnswer (w : V → R) (k : ℕ) : Option (Finset V) → Prop
  | none => ∀ S : Finset V, S.card = k → ¬ IsStable G S
  | some S => IsMaxStableOfCard G w k S

/-! ## The procedure of Theorem 4.6 -/

/-- The output of the procedure of Theorem 4.6. -/
inductive AlphaThreeResult (V : Type*) where
  /-- A stable set with four vertices was produced: `α(G) ≥ 4`. -/
  | stableFour (S : Finset V)
  /-- `α(G) ≤ 3` is certified, and `S` is a maximum-weight stable set. -/
  | mwss (S : Finset V)
  deriving DecidableEq

/-- The candidate sets of the proof of **Theorem 4.6** (thm:alpha3): the empty set, a heaviest
vertex (the first heaviest vertex of `vs`, if `vs ≠ []`), the optimal pair `pair` and the optimal
triple `triple`, whenever they exist. -/
def alphaThreeCandidates (w : V → R) (vs : List V) (pair triple : Option (Finset V)) :
    List (Finset V) :=
  ∅ :: (((vs.argmax w).map fun h => ({h} : Finset V)).toList ++ pair.toList ++ triple.toList)

/-- The procedure of the proof of **Theorem 4.6** (thm:alpha3). It receives the certificate `cert`
of Proposition 4.5 (`IsCardinalityCertificate`), the weights `w`, the list `vs` of the vertices,
and two solver functions, `pairSolver` for an optimal pair (Lemma 3.1) and `tripleSolver` for an
optimal triple (Theorem 4.4). If `cert` has four vertices, it stops and reports `α(G) ≥ 4` with the
stable set `cert`. Otherwise it returns a heaviest among the empty set, a heaviest vertex, the
optimal pair and the optimal triple (whenever the last two exist). The solvers are called only
in the second case. -/
def alphaThreeMWSS (pairSolver tripleSolver : (V → R) → List V → Option (Finset V))
    (cert : Finset V) (w : V → R) (vs : List V) : AlphaThreeResult V :=
  if 4 ≤ cert.card then .stableFour cert
  else .mwss (((alphaThreeCandidates w vs (pairSolver w vs) (tripleSolver w vs)).argmax
    (wt w)).getD ∅)

/-! ## Correctness -/

section Correctness

variable {G} {w : V → R} {vs : List V} {pair triple : Option (Finset V)}

theorem IsOptimalOfCardAnswer.isStable {k : ℕ} {S : Finset V}
    (h : IsOptimalOfCardAnswer G w k (some S)) : IsStable G S := h.2.1

/-- Every candidate is a stable set. -/
theorem isStable_of_mem_alphaThreeCandidates (hpair : IsOptimalOfCardAnswer G w 2 pair)
    (htriple : IsOptimalOfCardAnswer G w 3 triple) {S : Finset V}
    (hS : S ∈ alphaThreeCandidates w vs pair triple) : IsStable G S := by
  simp only [alphaThreeCandidates, List.mem_cons, List.mem_append, Option.mem_toList,
    Option.mem_def, Option.map_eq_some_iff] at hS
  rcases hS with rfl | ((⟨h, -, rfl⟩ | hp) | ht)
  · intro x hx; simp at hx
  · intro x hx y hy
    rw [mem_singleton] at hx hy
    rw [hx, hy]
    exact G.loopless h
  · rw [hp] at hpair; exact hpair.isStable
  · rw [ht] at htriple; exact htriple.isStable

/-- Every stable set with at most three vertices weighs at most as much as some candidate. -/
theorem exists_mem_alphaThreeCandidates_ge (hvs : ∀ v, v ∈ vs)
    (hpair : IsOptimalOfCardAnswer G w 2 pair) (htriple : IsOptimalOfCardAnswer G w 3 triple)
    {S : Finset V} (hS : IsStable G S) (hcard : S.card ≤ 3) :
    ∃ T ∈ alphaThreeCandidates w vs pair triple, wt w S ≤ wt w T := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- the empty set
    rw [card_eq_zero] at h0
    exact ⟨∅, by simp [alphaThreeCandidates], by simp [h0]⟩
  · -- a single vertex is dominated by a heaviest vertex
    obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    obtain ⟨h, hh⟩ : ∃ h, vs.argmax w = some h := by
      rcases hm : vs.argmax w with _ | h
      · rw [List.argmax_eq_none] at hm
        exact absurd (hm ▸ hvs a) List.not_mem_nil
      · exact ⟨h, rfl⟩
    refine ⟨{h}, by simp [alphaThreeCandidates, hh], ?_⟩
    simp only [wt, sum_singleton]
    exact List.le_of_mem_argmax (hvs a) hh
  · -- a stable pair is dominated by the optimal pair
    cases pair with
    | none => exact absurd hS (hpair S h2)
    | some P => exact ⟨P, by simp [alphaThreeCandidates], hpair.2.2 S h2 hS⟩
  · -- a stable triple is dominated by the optimal triple
    cases triple with
    | none => exact absurd hS (htriple S h3)
    | some T => exact ⟨T, by simp [alphaThreeCandidates], htriple.2.2 S h3 hS⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- If `α(G) ≤ 3`, a heaviest candidate is a maximum-weight stable set. -/
theorem isMWSS_argmax_alphaThreeCandidates (hvs : ∀ v, v ∈ vs)
    (hpair : IsOptimalOfCardAnswer G w 2 pair) (htriple : IsOptimalOfCardAnswer G w 3 triple)
    (hα : alpha G ≤ 3) :
    IsMWSS G w (((alphaThreeCandidates w vs pair triple).argmax (wt w)).getD ∅) := by
  set L := alphaThreeCandidates w vs pair triple
  obtain ⟨T, hT⟩ : ∃ T, L.argmax (wt w) = some T := by
    rcases hm : L.argmax (wt w) with _ | T
    · rw [List.argmax_eq_none] at hm
      simp [L, alphaThreeCandidates] at hm
    · exact ⟨T, rfl⟩
  rw [hT, Option.getD_some]
  refine ⟨isStable_of_mem_alphaThreeCandidates hpair htriple (List.argmax_mem hT),
    fun S hS => ?_⟩
  obtain ⟨T', hT'L, hle⟩ := exists_mem_alphaThreeCandidates_ge hvs hpair htriple hS
    ((card_le_alpha G hS).trans hα)
  exact hle.trans (List.le_of_mem_argmax hT'L hT)

variable {pairSolver tripleSolver : (V → R) → List V → Option (Finset V)} {cert : Finset V}

/-- **Theorem 4.6** (thm:alpha3), correctness of the procedure `alphaThreeMWSS` of its proof.
Assume that `cert` is the output of Proposition 4.5 (`IsCardinalityCertificate`, external
hypothesis from NS17, Theorem 2.1), that `vs` lists all vertices, and that the two solvers meet
their specifications on `(w, vs)`. Then:

* if `α(G) ≤ 3`, the procedure certifies it and returns a maximum-weight stable set;
* if `α(G) ≥ 4`, the procedure returns the stable set `cert`, which has four vertices.

Since one of the two cases always occurs, the procedure either produces a stable set with four
vertices, or certifies `α(G) ≤ 3` and produces a maximum-weight stable set (see also
`thm4_6_eq_mwss`, `thm4_6_eq_stableFour` and `thm4_6_eq_mwss_iff`). -/
theorem thm4_6_alphaThree (hcert : IsCardinalityCertificate G cert) (hvs : ∀ v, v ∈ vs)
    (hpair : IsOptimalOfCardAnswer G w 2 (pairSolver w vs))
    (htriple : IsOptimalOfCardAnswer G w 3 (tripleSolver w vs)) :
    (alpha G ≤ 3 →
      ∃ S, alphaThreeMWSS pairSolver tripleSolver cert w vs = .mwss S ∧ IsMWSS G w S) ∧
    (4 ≤ alpha G →
      alphaThreeMWSS pairSolver tripleSolver cert w vs = .stableFour cert ∧
        IsStable G cert ∧ cert.card = 4) := by
  have hiff := hcert.card_eq_four_iff
  refine ⟨fun hα => ?_, fun hα => ?_⟩
  · have h4 : ¬ 4 ≤ cert.card := by rw [hiff]; omega
    exact ⟨_, by simp only [alphaThreeMWSS, if_neg h4],
      isMWSS_argmax_alphaThreeCandidates hvs hpair htriple hα⟩
  · have h4 : 4 ≤ cert.card := hiff.2 hα
    refine ⟨by simp only [alphaThreeMWSS, if_pos h4], hcert.1, ?_⟩
    rw [hcert.2]
    omega

/-- **Theorem 4.6** (thm:alpha3), soundness of the answer `mwss`: it certifies `α(G) ≤ 3`, and the
returned set is a maximum-weight stable set. -/
theorem thm4_6_eq_mwss (hcert : IsCardinalityCertificate G cert) (hvs : ∀ v, v ∈ vs)
    (hpair : IsOptimalOfCardAnswer G w 2 (pairSolver w vs))
    (htriple : IsOptimalOfCardAnswer G w 3 (tripleSolver w vs)) {S : Finset V}
    (h : alphaThreeMWSS pairSolver tripleSolver cert w vs = .mwss S) :
    alpha G ≤ 3 ∧ IsMWSS G w S := by
  by_cases hα : alpha G ≤ 3
  · obtain ⟨S', hS', hmw⟩ := (thm4_6_alphaThree hcert hvs hpair htriple).1 hα
    rw [h, AlphaThreeResult.mwss.injEq] at hS'
    exact ⟨hα, hS' ▸ hmw⟩
  · have := ((thm4_6_alphaThree hcert hvs hpair htriple).2 (by omega)).1
    rw [h] at this
    exact absurd this (by simp)

omit [DecidableEq V] in
/-- **Theorem 4.6** (thm:alpha3), soundness of the answer `stableFour` (which does not use the
solvers): the returned set is a stable set with four vertices, hence `α(G) ≥ 4`. -/
theorem thm4_6_eq_stableFour (hcert : IsCardinalityCertificate G cert) {S : Finset V}
    (h : alphaThreeMWSS pairSolver tripleSolver cert w vs = .stableFour S) :
    IsStable G S ∧ S.card = 4 ∧ 4 ≤ alpha G := by
  unfold alphaThreeMWSS at h
  split_ifs at h with h4
  rw [AlphaThreeResult.stableFour.injEq] at h
  subst h
  have hα := hcert.card_eq_four_iff.1 h4
  refine ⟨hcert.1, ?_, hα⟩
  rw [hcert.2]
  omega

omit [DecidableEq V] in
/-- **Theorem 4.6** (thm:alpha3): the procedure answers `mwss` exactly when `α(G) ≤ 3` (this
characterization uses only the certificate). -/
theorem thm4_6_eq_mwss_iff (hcert : IsCardinalityCertificate G cert) :
    (∃ S, alphaThreeMWSS pairSolver tripleSolver cert w vs = .mwss S) ↔ alpha G ≤ 3 := by
  have h3 : alpha G ≤ 3 ↔ ¬ 4 ≤ alpha G := by omega
  rw [h3, ← hcert.card_eq_four_iff]
  unfold alphaThreeMWSS
  split_ifs with h4 <;> simp [h4]

end Correctness

end MwssClawFree
