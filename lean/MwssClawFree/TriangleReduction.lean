import MwssClawFree.Basic

/-!
# Stable triple detection in general graphs (Lean extra: Section 6 of version 18 of the paper)

**Lean extra.** Section 6 (`sec:barrier`) and its Proposition 22 (`prop:triangle`) were in the
paper until version 18 (15 December 2026) and were removed in version 19; they are kept here as an
extra, and the section, statement and equation labels below are those of version 18
(`history/paper-proposal-v18-2026-12-15-con-sezione-6.tex` in the research repository). No result
of the current paper depends on them.

Formalization of the combinatorial core of Section 6 (sec:barrier) of version 18 of the paper.

* **Proposition 22** (prop:triangle): the reduction of triangle detection to the promise problem
  "given `G` with `α(G) ≤ 3`, decide whether `α(G) = 3`" (eq:promise). Given a graph `J` on `V`,
  the graph `J'` (`tripleCopy J`) has vertex set `V × Fin 3` (three disjoint copies `V₁, V₂, V₃`
  of `V`) and `(u, i) ~ (v, j)` iff `i ≠ j` and `u ~ v` in `J`; the reduction graph is
  `G := J'ᶜ` (`triangleReductionGraph J`). We prove
  - `prop22_card_le_three`, `prop22_alpha_le_three`: every stable set of `G` has at most three
    vertices, so `α(G) ≤ 3` and `G` satisfies the promise;
  - `prop22_exists_stable_three_iff`, `prop22_alpha_eq_three_iff`: `G` has a stable set of size
    three, equivalently `α(G) = 3`, iff `J` has three pairwise adjacent vertices; the same with
    Mathlib's `¬ J.CliqueFree 3` (`prop22_alpha_eq_three_iff_not_cliqueFree`);
  - `prop22_reduction`: any decision procedure that is correct on the promise problem decides,
    on `G`, whether `J` has a triangle.
* The density remark after the proof: `G` has `3n` vertices (`card_vertices`) and contains the
  three disjoint cliques `V₁, V₂, V₃` of `n` vertices (`adj_same_copy`), hence at least
  `3 * (n choose 2)` edges (`three_mul_choose_two_le_card_edgeFinset`).

The running time `O(n² + φ(3n))` (construction plus one call of the algorithm for the promise
problem) is proved in the cost model in `MwssClawFree.Cost.TriangleReduction` (`prop22_time`). The
remarks of that Section 6 about the known algorithms for triangle detection and Boolean matrix
multiplication are statements about the literature, not results of the paper, and are not
formalized.
-/

namespace MwssClawFree

open Finset

variable {V : Type*} (J : SimpleGraph V)

/-- The graph `J'` of the proof of Proposition 22: three disjoint copies `V × {i}`, `i : Fin 3`, of
the vertex set of `J`, with `(u, i) ~ (v, j)` iff `i ≠ j` and `u ~ v` in `J`. -/
def tripleCopy : SimpleGraph (V × Fin 3) where
  Adj x y := x.2 ≠ y.2 ∧ J.Adj x.1 y.1
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance [DecidableRel J.Adj] : DecidableRel (tripleCopy J).Adj := fun x y =>
  inferInstanceAs (Decidable (x.2 ≠ y.2 ∧ J.Adj x.1 y.1))

@[simp] theorem tripleCopy_adj {x y : V × Fin 3} :
    (tripleCopy J).Adj x y ↔ x.2 ≠ y.2 ∧ J.Adj x.1 y.1 := Iff.rfl

/-- The graph `G := J'ᶜ` of the proof of Proposition 22 (the input of the promise problem). -/
def triangleReductionGraph : SimpleGraph (V × Fin 3) := (tripleCopy J)ᶜ

instance [DecidableEq V] [DecidableRel J.Adj] : DecidableRel (triangleReductionGraph J).Adj := fun x y =>
  inferInstanceAs (Decidable ((tripleCopy J)ᶜ.Adj x y))

theorem triangleReductionGraph_adj {x y : V × Fin 3} :
    (triangleReductionGraph J).Adj x y ↔ x ≠ y ∧ ¬ (x.2 ≠ y.2 ∧ J.Adj x.1 y.1) :=
  SimpleGraph.compl_adj _ _ _

variable [DecidableEq V]

omit [DecidableEq V] in
/-- A set is stable in `G = J'ᶜ` iff its distinct vertices are pairwise adjacent in `J'`. -/
theorem isStable_triangleReductionGraph_iff {S : Finset (V × Fin 3)} :
    IsStable (triangleReductionGraph J) S ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.2 ≠ y.2 ∧ J.Adj x.1 y.1 := by
  constructor
  · intro h x hx y hy hxy
    by_contra hn
    exact h hx hy ((triangleReductionGraph_adj J).2 ⟨hxy, hn⟩)
  · intro h x hx y hy hadj
    rw [triangleReductionGraph_adj] at hadj
    exact hadj.2 (h x hx y hy hadj.1)

omit [DecidableEq V] in
/-- The graph `G` has `3n` vertices. -/
theorem card_vertices [Fintype V] : Fintype.card (V × Fin 3) = 3 * Fintype.card V := by
  simp [mul_comm]

omit [DecidableEq V] in
/-- Each class `Vᵢ = V × {i}` is a clique of `G`. -/
theorem adj_same_copy {u v : V} (huv : u ≠ v) (i : Fin 3) :
    (triangleReductionGraph J).Adj (u, i) (v, i) := by
  simp [triangleReductionGraph_adj, huv]

omit [DecidableEq V] in
/-- The second projection is injective on a stable set of `G`: a stable set has at most one
vertex in each clique `Vᵢ`. -/
theorem injOn_snd_of_isStable {S : Finset (V × Fin 3)}
    (hS : IsStable (triangleReductionGraph J) S) : Set.InjOn Prod.snd (S : Set (V × Fin 3)) := by
  intro x hx y hy hxy
  by_contra hne
  exact ((isStable_triangleReductionGraph_iff J).1 hS x hx y hy hne).1 hxy

variable [Fintype V] [DecidableRel J.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
/-- **Proposition 22** (prop:triangle), first step of the proof: every stable set of `G` has at
most three vertices. -/
theorem prop22_card_le_three {S : Finset (V × Fin 3)}
    (hS : IsStable (triangleReductionGraph J) S) : S.card ≤ 3 := by
  simpa using card_le_card_of_injOn Prod.snd (t := (univ : Finset (Fin 3)))
    (fun _ _ => mem_univ _) (injOn_snd_of_isStable J hS)

/-- **Proposition 22** (prop:triangle): `α(G) ≤ 3`, so `G` satisfies the promise of
(eq:promise). -/
theorem prop22_alpha_le_three : alpha (triangleReductionGraph J) ≤ 3 := by
  obtain ⟨S, hS, hcard⟩ := exists_stable_card_alpha (triangleReductionGraph J)
  exact hcard ▸ prop22_card_le_three J hS

omit [Fintype V] [DecidableRel J.Adj] in
/-- **Proposition 22** (prop:triangle), core equivalence: `G` has a stable set with three vertices
iff `J` has a triangle, i.e. three pairwise adjacent vertices. -/
theorem prop22_exists_stable_three_iff :
    (∃ S : Finset (V × Fin 3), IsStable (triangleReductionGraph J) S ∧ S.card = 3) ↔
      ∃ x y z : V, J.Adj x y ∧ J.Adj x z ∧ J.Adj y z := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    have himg : S.image Prod.snd = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn (injOn_snd_of_isStable J hS), hcard, Fintype.card_fin]
    have hmem : ∀ i : Fin 3, ∃ a ∈ S, a.2 = i := fun i => by
      simpa using (himg ▸ mem_univ i : i ∈ S.image Prod.snd)
    obtain ⟨a, ha, ha2⟩ := hmem 0
    obtain ⟨b, hb, hb2⟩ := hmem 1
    obtain ⟨c, hc, hc2⟩ := hmem 2
    have h := (isStable_triangleReductionGraph_iff J).1 hS
    have hne : ∀ x y : V × Fin 3, x.2 ≠ y.2 → x ≠ y := fun x y h e => h (e ▸ rfl)
    refine ⟨a.1, b.1, c.1, (h a ha b hb (hne _ _ ?_)).2, (h a ha c hc (hne _ _ ?_)).2,
      (h b hb c hc (hne _ _ ?_)).2⟩ <;> simp [ha2, hb2, hc2]
  · rintro ⟨x, y, z, hxy, hxz, hyz⟩
    refine ⟨{(x, 0), (y, 1), (z, 2)}, ?_, ?_⟩
    · rw [isStable_triangleReductionGraph_iff]
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hpq <;>
        first
        | exact absurd rfl hpq
        | exact ⟨by simp, by dsimp only; first | assumption | exact J.symm (by assumption)⟩
    · rw [card_insert_of_not_mem (by simp), card_insert_of_not_mem (by simp), card_singleton]

omit [Fintype V] [DecidableRel J.Adj] in
/-- "`J` has a triangle", stated with Mathlib's `CliqueFree`, is the plain statement that `J` has
three pairwise adjacent vertices. -/
theorem not_cliqueFree_three_iff :
    ¬ J.CliqueFree 3 ↔ ∃ x y z : V, J.Adj x y ∧ J.Adj x z ∧ J.Adj y z := by
  simp only [SimpleGraph.CliqueFree, not_forall, not_not, SimpleGraph.is3Clique_iff]
  constructor
  · rintro ⟨s, x, y, z, hxy, hxz, hyz, -⟩
    exact ⟨x, y, z, hxy, hxz, hyz⟩
  · rintro ⟨x, y, z, hxy, hxz, hyz⟩
    exact ⟨_, x, y, z, hxy, hxz, hyz, rfl⟩

/-- **Proposition 22** (prop:triangle): `α(G) = 3` iff `J` has a triangle. -/
theorem prop22_alpha_eq_three_iff :
    alpha (triangleReductionGraph J) = 3 ↔ ∃ x y z : V, J.Adj x y ∧ J.Adj x z ∧ J.Adj y z := by
  rw [← prop22_exists_stable_three_iff]
  constructor
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_stable_card_alpha (triangleReductionGraph J)
    exact ⟨S, hS, hcard.trans h⟩
  · rintro ⟨S, hS, hcard⟩
    have := card_le_alpha _ hS
    have := prop22_alpha_le_three J
    omega

/-- **Proposition 22** (prop:triangle), with "has a triangle" in Mathlib's form. -/
theorem prop22_alpha_eq_three_iff_not_cliqueFree :
    alpha (triangleReductionGraph J) = 3 ↔ ¬ J.CliqueFree 3 := by
  rw [prop22_alpha_eq_three_iff, not_cliqueFree_three_iff]

/-- **Proposition 22** (prop:triangle), as a reduction: if `A` decides the promise problem
(eq:promise) correctly on every graph on `V × Fin 3` with stability number at most three (its
answer on other graphs being irrelevant), then `A` applied to `G = J'ᶜ` decides whether `J` has a
triangle. This is the correctness of the reduction, i.e. a corollary of
`prop22_alpha_eq_three_iff` for a `Prop`-valued decision procedure; the running-time bound
`O(n² + φ(3n))` is `prop22_time` in `MwssClawFree.Cost.TriangleReduction`. -/
theorem prop22_reduction (A : SimpleGraph (V × Fin 3) → Prop)
    (hA : ∀ (H : SimpleGraph (V × Fin 3)) [DecidableRel H.Adj], alpha H ≤ 3 → (A H ↔ alpha H = 3)) :
    A (triangleReductionGraph J) ↔ ∃ x y z : V, J.Adj x y ∧ J.Adj x z ∧ J.Adj y z := by
  rw [hA _ (prop22_alpha_le_three J), prop22_alpha_eq_three_iff]

/-- Every vertex `(v, i)` of `G` is adjacent to the other `n - 1` vertices of its clique `Vᵢ`. -/
theorem card_sub_one_le_degree (x : V × Fin 3) :
    Fintype.card V - 1 ≤ (triangleReductionGraph J).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (univ.erase x.1).image (fun u => (u, x.2)) ⊆
      (triangleReductionGraph J).neighborFinset x := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    rw [SimpleGraph.mem_neighborFinset]
    exact adj_same_copy J (Ne.symm (ne_of_mem_erase hu)) x.2
  calc Fintype.card V - 1 = ((univ.erase x.1).image (fun u => (u, x.2))).card := by
        rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_erase_of_mem
          (mem_univ _), card_univ]
    _ ≤ _ := card_le_card hsub

/-- Density remark after Proposition 22: `G` contains three disjoint cliques of `n` vertices,
hence at least `3 (n choose 2)` edges. -/
theorem three_mul_choose_two_le_card_edgeFinset :
    3 * (Fintype.card V).choose 2 ≤ (triangleReductionGraph J).edgeFinset.card := by
  set n := Fintype.card V
  have hdeg : 3 * (n * (n - 1)) ≤ 2 * (triangleReductionGraph J).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc 3 * (n * (n - 1)) = ∑ _x : V × Fin 3, (n - 1) := by
          simp [n, card_univ]; ring
      _ ≤ _ := sum_le_sum fun x _ => card_sub_one_le_degree J x
  have heven : 2 * (n.choose 2) = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  omega

end MwssClawFree
