import MwssClawFree.Basic

/-!
# The bound of Turán (Lemma 2.2)

* **Lemma 2.2** (lem:density, [Tur41]): a graph with `n` vertices and `m` edges satisfies
  `n² ≤ α(G) (n + 2m)` (`lemma2_2_density`). The paper assumes `n ≥ 1`; the bound holds for `n = 0`
  as well, so the hypothesis is dropped.

Mathlib (at the pinned revision) contains Turán's extremal theorem for `K_{r+1}`-free graphs but
neither the Caro–Wei bound nor an edge count for Turán graphs, so we give a direct proof by the
classical greedy argument. For a finite set `U` of vertices, let `D(U) = ∑_{u ∈ U} |N(u) ∩ U|`
(twice the number of edges of `G[U]`). Pick `v ∈ U` of minimum degree `d` in `G[U]` and let
`U' := U \ N[v]`. Then `|U'| = |U| - (d + 1)`, `D(U') ≤ D(U) - d (d + 1)` (each of the `d + 1`
vertices of `N[v] ∩ U` has degree at least `d` in `G[U]`), and a stable set `S'` of `G[U']`
extends to the stable set `S' ∪ {v}`. Writing `n = |U|`, `k = d + 1`, `s = |S'|`, the induction
hypothesis `(n - k)² ≤ s (n - k + D(U'))` gives `n² ≤ (s + 1)(n + D(U))`, by the identity
`s (s + 1)(n + D) - s n² ≥ (n - k - s k)² ≥ 0` (case `s ≥ 1`; the case `s = 0` forces `n = k`).
-/

namespace MwssClawFree

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The arithmetic step of the induction (in the notation of the module docstring, `n' = n - k`,
`D'` = `D(U')`). -/
private theorem turan_step (n' d s D D' : ℕ) (hD : D' + (d + 1) * d ≤ D)
    (ih : n' ^ 2 ≤ s * (n' + D')) : (n' + (d + 1)) ^ 2 ≤ (s + 1) * (n' + (d + 1) + D) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : n' = 0 := by simpa using ih
    subst this
    nlinarith
  · have key : s * (n' + (d + 1)) ^ 2 ≤ s * ((s + 1) * (n' + (d + 1) + D)) := by
      zify at hD ih ⊢
      nlinarith [sq_nonneg ((n' : ℤ) - s * (d + 1)), mul_le_mul_of_nonneg_left hD
        (by positivity : (0 : ℤ) ≤ s * (s + 1))]
    exact Nat.le_of_mul_le_mul_left key hs

/-- Greedy form of the bound of Turán, for the subgraph induced by a finite set `U`: there is a
stable set `S ⊆ U` with `|U|² ≤ |S| (|U| + ∑_{u ∈ U} |N(u) ∩ U|)`. -/
theorem exists_stable_sq_le (U : Finset V) :
    ∃ S ⊆ U, IsStable G S ∧
      U.card ^ 2 ≤ S.card * (U.card + ∑ u ∈ U, (U.filter (G.Adj u)).card) := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, subset_refl _, by simp [IsStable], by simp⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image U (fun u => (U.filter (G.Adj u)).card) hne
  set N := U.filter (G.Adj v) with hN
  set d := N.card
  have hvN : v ∉ N := by simp [hN]
  have hNU : insert v N ⊆ U := insert_subset hv (filter_subset _ _)
  set U' := U \ insert v N with hU'
  have hvU' : v ∉ U' := by simp [hU']
  have hU'U : U' ⊂ U := ⟨sdiff_subset, fun h => hvU' (h hv)⟩
  obtain ⟨S', hS'U', hS', hineq⟩ := ih U' hU'U
  have hcardU : U.card = U'.card + (d + 1) := by
    rw [hU', card_sdiff hNU, card_insert_of_not_mem hvN]
    have := card_le_card hNU
    rw [card_insert_of_not_mem hvN] at this
    omega
  have hvS' : v ∉ S' := fun h => hvU' (hS'U' h)
  refine ⟨insert v S', insert_subset hv (hS'U'.trans sdiff_subset), ?_, ?_⟩
  · -- `v` has no neighbour in `S' ⊆ U \ N[v]`
    have hnadj : ∀ y ∈ S', ¬ G.Adj v y := fun y hy hadj => by
      have := hS'U' hy
      simp only [hU', mem_sdiff, mem_insert, hN, mem_filter, not_or, not_and] at this
      exact this.2.2 this.1 hadj
    intro x hx y hy
    rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
    · exact G.loopless _
    · exact hnadj y hy'
    · exact fun h => hnadj x hx' (G.symm h)
    · exact hS' hx' hy'
  · rw [card_insert_of_not_mem hvS', hcardU]
    apply turan_step _ d _ _ (∑ u ∈ U', (U'.filter (G.Adj u)).card) _ hineq
    rw [← sum_sdiff hNU]
    gcongr ?_ + ?_
    · exact sum_le_sum fun u _ => card_le_card (filter_subset_filter _ sdiff_subset)
    · have := card_nsmul_le_sum (insert v N) (fun u => (U.filter (G.Adj u)).card) d
        (fun u hu => hmin u (hNU hu))
      rwa [card_insert_of_not_mem hvN, smul_eq_mul] at this

/-- **Lemma 2.2** (lem:density, Turán [Tur41]): a graph with `n` vertices and `m` edges satisfies
`n² ≤ α(G) (n + 2m)`. (The paper assumes `n ≥ 1`; the statement here holds for every `n`.) -/
theorem lemma2_2_density [Fintype V] :
    Fintype.card V ^ 2 ≤ alpha G * (Fintype.card V + 2 * G.edgeFinset.card) := by
  obtain ⟨S, -, hS, h⟩ := exists_stable_sq_le G univ
  have hdeg : ∑ u ∈ (univ : Finset V), (univ.filter (G.Adj u)).card = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun u _ => ?_
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [hdeg, card_univ] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_le_alpha G hS))

/-- Lemma 2.2 with a bound on the stability number, the form used for the bound in terms of `n + m` at the end of Section 5.3: if
`α(G) ≤ k` then `n² ≤ k (n + 2m)`. -/
theorem lemma2_2_density_of_alpha_le [Fintype V] {k : ℕ} (hk : alpha G ≤ k) :
    Fintype.card V ^ 2 ≤ k * (Fintype.card V + 2 * G.edgeFinset.card) :=
  (lemma2_2_density G).trans (Nat.mul_le_mul_right _ hk)

end MwssClawFree
