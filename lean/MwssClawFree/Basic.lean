import Mathlib

/-!
# Basic definitions

Shared definitions for the formalization of the paper
*A linear-time algorithm for the maximum-weight stable set problem in claw-free graphs with bounded
stability number*
(Section 2).

* `IsStable G S`: `S` is a stable set of `G`.
* `ClawFree G`: `G` has no induced claw.
* `wt w S`: the weight `w(S) = ∑_{v ∈ S} w v` of a finite set (Section 2.1).
* `IsMaxStableOfCard G w k S`: `S` is a stable set with `k` vertices of maximum weight among the
  stable sets with `k` vertices. For `k = 2` and `k = 3` these are the *optimal pairs* and the
  *optimal triples* of Section 3.
* `IsMWSS G w S`: `S` is a maximum-weight stable set (the empty set is admissible).
* `alpha G`: the stability number `α(G)`.

Weights take values in an arbitrary linearly ordered additive commutative group `R`; the paper uses
`R = ℝ`, and every statement proved here specializes to it. The vertex type `V` is finite with
decidable equality, and the adjacency relation is decidable.
-/

namespace MwssClawFree

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- A finite set of vertices is *stable* if no two of its vertices are adjacent. Since adjacency is
irreflexive, distinctness need not be required. -/
def IsStable (S : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.Adj x y

instance [DecidableRel G.Adj] (S : Finset V) : Decidable (IsStable G S) := by
  unfold IsStable; infer_instance

/-- A graph is *claw-free* if no vertex `v` has three pairwise distinct and pairwise non-adjacent
neighbours `x, y, z` (the leaves of the claw `(v : x, y, z)`). -/
def ClawFree : Prop :=
  ∀ ⦃v x y z : V⦄, G.Adj v x → G.Adj v y → G.Adj v z → x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

section Weights

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The weight `w(A) := ∑_{v ∈ A} w(v)` of a finite set of vertices (Section 2.1). -/
def wt (w : V → R) (A : Finset V) : R := ∑ v ∈ A, w v

/-- `S` is a stable set with exactly `k` vertices and maximum weight among all stable sets with
exactly `k` vertices. Optimal pairs are the case `k = 2`, optimal triples the case `k = 3`. -/
def IsMaxStableOfCard (w : V → R) (k : ℕ) (S : Finset V) : Prop :=
  S.card = k ∧ IsStable G S ∧ ∀ S' : Finset V, S'.card = k → IsStable G S' → wt w S' ≤ wt w S

/-- `S` is a maximum-weight stable set: it is stable and no stable set is heavier. The empty set is
admissible, so the optimum is nonnegative (Section 2.1). -/
def IsMWSS (w : V → R) (S : Finset V) : Prop :=
  IsStable G S ∧ ∀ S' : Finset V, IsStable G S' → wt w S' ≤ wt w S

end Weights

section Alpha

variable [Fintype V] [DecidableRel G.Adj]

/-- The open neighbourhood `N(v)` as a finite set. -/
def nbhd (v : V) : Finset V := univ.filter (G.Adj v)

/-- The stability number `α(G)`: the maximum cardinality of a stable set. -/
def alpha : ℕ := ((univ : Finset V).powerset.filter (IsStable G)).sup Finset.card

theorem card_le_alpha {S : Finset V} (hS : IsStable G S) : S.card ≤ alpha G :=
  Finset.le_sup (f := Finset.card) (by simp [hS])

theorem exists_stable_card_alpha : ∃ S : Finset V, IsStable G S ∧ S.card = alpha G := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset V).powerset.filter (IsStable G)) ⟨∅, by simp [IsStable]⟩ Finset.card
  exact ⟨S, (by simpa using hS), h.symm⟩

@[simp] theorem mem_nbhd {v x : V} : x ∈ nbhd G v ↔ G.Adj v x := by simp [nbhd]

end Alpha

end MwssClawFree
