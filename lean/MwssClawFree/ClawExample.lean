import MwssClawFree.Candidates

/-!
# Examples for Sections 3 and 4.5

This file covers the following objects of the paper:

* The example of the paragraph "Finally, we point out where the claw-free hypothesis is used"
  (end of Section 4): a claw with centre `s`, leaves of weights `5, 4, 3`, and an isolated vertex
  `t`. The optimal pair is `{s, t}`, the three leaves form `F_T(s)`, the only defined candidate is
  `C_3`, of weight `10`, whereas the leaves form a stable triple of weight `12`. Hence the
  conclusion of Proposition 3.1 fails without claw-freeness (`ClawExample.prop3_1_fails`), for every
  choice of the maximizers.
* The running example of Section S1 of the Supplementary Information (`app:pair`,
  `app:candidates`): a claw-free graph with 11 vertices, its optimal pair, its partition and its
  four candidates (`SIExample`).

All facts are checked by `decide` (kernel reduction), and the optimality claims follow from the
correctness theorems of the algorithms.
-/

namespace MwssClawFree

open Finset

/-- The simple graph on `Fin n` with the given list of edges. -/
def graphOfEdges {n : ℕ} (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
  symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless := fun _ h => h.1 rfl

instance {n : ℕ} (E : List (Fin n × Fin n)) : DecidableRel (graphOfEdges E).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)))

namespace ClawExample

/-! Vertices: `0 = s` (the centre of the claw), `1, 2, 3` (the leaves), `4 = t`. -/

/-- A claw with centre `0` and leaves `1, 2, 3`, and the isolated vertex `4`. -/
abbrev G : SimpleGraph (Fin 5) := graphOfEdges [(0, 1), (0, 2), (0, 3)]

/-- The weights `w(s) = 10`, leaves `5, 4, 3`, `w(t) = 1`. -/
def w : Fin 5 → ℤ := ![10, 5, 4, 3, 1]

theorem not_clawFree : ¬ ClawFree G := by
  intro h
  rcases h (v := 0) (x := 1) (y := 2) (z := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) with h | h | h <;> revert h <;> decide

/-- `{s, t}` is an optimal pair (computed by the algorithm of Lemma 3.1). -/
theorem optimal_pair : IsMaxStableOfCard G w 2 {0, 4} :=
  lemma3_1_optPair_eq_some (vs := List.finRange 5) (by simp) (by decide +kernel)

/-- `{s, t}` is the only optimal pair. -/
theorem optimal_pair_unique (P : Finset (Fin 5)) (hP : IsMaxStableOfCard G w 2 P) :
    P = {0, 4} := by
  have h1 := hP.2.2 {0, 4} optimal_pair.1 optimal_pair.2.1
  have h2 := optimal_pair.2.2 P hP.1 hP.2.1
  have key : ∀ P : Finset (Fin 5), P.card = 2 → IsStable G P → wt w P = wt w {0, 4} →
      P = {0, 4} := by decide +kernel
  exact key P hP.1 hP.2.1 (le_antisymm h2 h1)

/-- The partition: `F_T(s)` is the set of the three leaves, the other sets are empty. -/
theorem partition : FT G 0 4 = {1, 2, 3} ∧ FT G 4 0 = ∅ ∧ WT G 0 4 = ∅ ∧ SFT G 0 4 = ∅ := by
  decide +kernel

/-- The three leaves form an optimal triple, of weight `12`. -/
theorem optimal_triple : IsMaxStableOfCard G w 3 {1, 2, 3} ∧ wt w {1, 2, 3} = 12 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_⟩, by decide +kernel⟩
  decide +kernel

/-- For every choice of the maximizers, the only defined candidate is `C_3`, of weight `10`. -/
theorem candidates {c1 c2 c3 c4 : Option (Finset (Fin 5))} (h1 : C1Spec G w 0 4 c1)
    (h2 : C2Spec G w 0 4 c2) (h3 : C3Spec G w 0 4 c3) (h4 : C4Spec G w 0 4 c4) :
    c1 = none ∧ c2 = none ∧ c4 = none ∧ ∃ C, c3 = some C ∧ wt w C = 10 := by
  obtain ⟨hF04, hF40, hW, hSF⟩ := partition
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨o, ho, rfl⟩ := h1
    cases o with
    | none => rfl
    | some u =>
      have : u ∈ SFT G 0 4 := ho.1
      simp [hSF] at this
  · obtain ⟨o, ho, rfl⟩ := h2
    cases o with
    | none => rfl
    | some p =>
      obtain ⟨hsub, hcard, -⟩ := ho.1
      rw [hF40, subset_empty] at hsub
      simp [hsub] at hcard
  · cases c4 with
    | none => rfl
    | some C =>
      obtain ⟨a, ha, -⟩ := h4.1
      simp [hW] at ha
  · obtain ⟨o, ho, rfl⟩ := h3
    have h12 : IsStablePairIn G (FT G 0 4) {1, 2} := by rw [hF04]; decide
    obtain ⟨p, rfl, hp, hle⟩ := ho.exists_ge h12
    have hmax : ∀ p : Finset (Fin 5), IsStablePairIn G {1, 2, 3} p → wt w p ≤ 9 := by
      decide +kernel
    rw [hF04] at hp
    have h4p : (4 : Fin 5) ∉ p := fun h => by simpa using hp.1 h
    refine ⟨insert 4 p, rfl, ?_⟩
    rw [wt_insert h4p, le_antisymm (hmax p hp) (by simpa [wt_pair] using hle)]
    rfl

/-- **The claw example** (end of Section 4): without claw-freeness, the conclusion of
Proposition 3.1 fails. With `{s, t}` the (unique) optimal pair, for every choice of the maximizers,
some candidate is defined, every defined candidate is strictly lighter than the optimal triple
formed by the three leaves, and hence no defined candidate is an optimal triple. -/
theorem prop3_1_fails {c1 c2 c3 c4 : Option (Finset (Fin 5))} (h1 : C1Spec G w 0 4 c1)
    (h2 : C2Spec G w 0 4 c2) (h3 : C3Spec G w 0 4 c3) (h4 : C4Spec G w 0 4 c4) :
    ¬ ClawFree G ∧ IsMaxStableOfCard G w 2 {0, 4} ∧ (∃ C, some C ∈ [c1, c2, c3, c4]) ∧
      ∀ C, some C ∈ [c1, c2, c3, c4] →
        wt w C < wt w {1, 2, 3} ∧ ¬ IsMaxStableOfCard G w 3 C := by
  obtain ⟨rfl, rfl, rfl, C3, rfl, hC3⟩ := candidates h1 h2 h3 h4
  have hlt : ∀ C, some C ∈ [none, none, some C3, none] → wt w C < wt w {1, 2, 3} := by
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Option.some.injEq] at hC
    subst hC
    rw [hC3, optimal_triple.2]
    decide
  refine ⟨not_clawFree, optimal_pair, ⟨C3, by simp⟩, fun C hC => ⟨hlt C hC, fun hopt => ?_⟩⟩
  have := hopt.2.2 {1, 2, 3} optimal_triple.1.1 optimal_triple.1.2.1
  exact absurd this (not_le.2 (hlt C hC))

end ClawExample

namespace SIExample

/-! Vertices: `0 = s`, `1 = t`, `2 = a₁`, `3 = a₂`, `4 = b₁`, `5 = b₂`, `6 = b₃`, `7 = c₁`,
`8 = c₂`, `9 = u`, `10 = u'` (Figure S2 of the Supplementary Information). -/

/-- The running example of Section S1: 11 vertices and 19 edges. -/
abbrev G : SimpleGraph (Fin 11) :=
  graphOfEdges [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 7), (1, 8), (2, 4),
    (2, 5), (2, 7), (3, 6), (3, 8), (4, 5), (4, 7), (6, 9), (9, 10), (10, 8)]

/-- The weights of Figure S2. -/
def w : Fin 11 → ℤ := ![11, 10, 4, 12, 8, 7, 3, 6, 5, 2, 1]

/-- The vertex list. -/
def vs : List (Fin 11) := List.finRange 11

theorem mem_vs (v : Fin 11) : v ∈ vs := List.mem_finRange v

theorem clawFree : ClawFree G := by
  have h : ∀ v : Fin 11, ∀ x ∈ nbhd G v, ∀ y ∈ nbhd G v, ∀ z ∈ nbhd G v, x ≠ y → x ≠ z →
      y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by decide +kernel
  exact fun v x y z hx hy hz => h v x ((mem_nbhd G).2 hx) y ((mem_nbhd G).2 hy) z
    ((mem_nbhd G).2 hz)

/-- Section S1.1 (app:pair): the heaviest vertex is `a₂`; case (i) of Lemma 3.1 gives `{a₂, b₁}`, of
weight `20`, case (ii) gives `{s, t}`, of weight `21`, and the optimal pair is `T = {s, t}`. -/
theorem optimal_pair :
    vs.argmax w = some 3 ∧ wt w {3, 4} = 20 ∧ wt w {0, 1} = 21 ∧ optPair G w vs = some (0, 1) ∧
      IsMaxStableOfCard G w 2 {0, 1} := by
  have h : optPair G w vs = some (0, 1) := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h,
    lemma3_1_optPair_eq_some mem_vs h⟩

/-- Section S1.2 (app:candidates): the partition, and the split of `F_T(s)` by `â = a₁`
(Lemma 3.2). -/
theorem partition :
    WT G 0 1 = {2, 3} ∧ FT G 0 1 = {4, 5, 6} ∧ FT G 1 0 = {7, 8} ∧ SFT G 0 1 = {9, 10} ∧
      FT G 0 1 ∩ nbhd G 2 = {4, 5} ∧ FT G 0 1 \ nbhd G 2 = {6} := by
  decide +kernel

/-- Table S1: the four candidates computed by the scans and by the exhaustive search for `C_4`,
with their weights `23, 22, 21, 25`. -/
theorem candidates :
    cand1 G w vs 0 1 = some {0, 1, 9} ∧ cand2 G w vs 0 1 = some {0, 7, 8} ∧
      cand3 G w vs 0 1 = some {1, 4, 6} ∧ cand4Brute G w vs 0 1 = some {3, 5, 7} ∧
      wt w {0, 1, 9} = 23 ∧ wt w {0, 7, 8} = 22 ∧ wt w {1, 4, 6} = 21 ∧ wt w {3, 5, 7} = 25 := by
  decide +kernel

/-- The optimal triple of the running example is `C_4 = {a₂, b₂, c₁}`, of weight `25` (Lemma 3.1 and
Proposition 3.1, through the correctness of `tripleBrute`). -/
theorem optimal_triple :
    tripleBrute G w vs = some {3, 5, 7} ∧ IsMaxStableOfCard G w 3 {3, 5, 7} := by
  have h : tripleBrute G w vs = some {3, 5, 7} := by decide +kernel
  exact ⟨h, tripleBrute_eq_some clawFree mem_vs h⟩

end SIExample

end MwssClawFree
