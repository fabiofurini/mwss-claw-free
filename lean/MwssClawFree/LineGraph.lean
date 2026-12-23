import MwssClawFree.Replacement

/-!
# Line graphs of multigraphs: stable sets are matchings

Paper objects covered (Section 5, `sec:fos` and proof of Corollary 5.1,
`cor:matching-cardinality`):

* loopless multigraphs with possibly parallel edges (`Multigraph`), their line graphs
  (`Multigraph.lineGraph`) and their matchings (`Multigraph.IsMatching`);
* the correspondence used in the construction of `H⁺` in Section 5.1 (Proposition 14 (iv) until version 22) and in the proof of Corollary 5.1: the stable sets
  of the line graph `L(H)` are exactly the matchings of `H` (`Multigraph.isStable_lineGraph_iff`),
  with the same cardinality and the same weight, also after the deletion of a set of edges
  (`Multigraph.isMaxWeightMatchingOn_iff`: an induced subgraph of `L(H)` is the line graph of the
  multigraph obtained by deleting the other edges).

Everything in this file is proved.

## Modelling

A multigraph on the vertex type `X` with edge type `E` assigns to every edge two distinct
endpoints. Distinct edges may have the same endpoints (parallel edges). Loops are excluded: the
root multigraph of FOS14, Corollary 2.9, which consists of pendant edges and triangles (Section 5.1
of the paper), has none, and with loops the word *matching* would need a convention. The line graph
has the edges of `H` as vertices, two distinct edges being adjacent when they share an endpoint.
-/

namespace MwssClawFree

open Finset

/-- A loopless multigraph with vertex type `X` and edge type `E`: every edge has two distinct
endpoints, and distinct edges may have the same endpoints. -/
structure Multigraph (X E : Type*) where
  /-- One endpoint of each edge. -/
  src : E → X
  /-- The other endpoint of each edge. -/
  tgt : E → X
  /-- No loops. -/
  src_ne_tgt : ∀ e, src e ≠ tgt e

namespace Multigraph

variable {X E : Type*} [DecidableEq X] [DecidableEq E] (H : Multigraph X E)

/-- The two endpoints of an edge. -/
def ends (e : E) : Finset X := {H.src e, H.tgt e}

/-- The line graph `L(H)`: its vertices are the edges of `H`, and two distinct edges are adjacent
if and only if they share an endpoint. -/
def lineGraph : SimpleGraph E where
  Adj e f := e ≠ f ∧ ¬ Disjoint (H.ends e) (H.ends f)
  symm _ _ h := ⟨h.1.symm, fun hd => h.2 hd.symm⟩
  loopless _ h := h.1 rfl

instance : DecidableRel H.lineGraph.Adj := fun e f =>
  inferInstanceAs (Decidable (e ≠ f ∧ ¬ Disjoint (H.ends e) (H.ends f)))

/-- A matching: a set of edges no two of which share an endpoint. -/
def IsMatching (M : Finset E) : Prop :=
  ∀ ⦃e⦄, e ∈ M → ∀ ⦃f⦄, f ∈ M → e ≠ f → Disjoint (H.ends e) (H.ends f)

omit [DecidableEq E] in
/-- **Stable sets of a line graph are matchings** (used in the construction of `H⁺` in Section 5.1 (Proposition 14 (iv) until version 22) and in the proof of
Corollary 5.1): a set of edges of `H` is a stable set of `L(H)` if and only if it is a matching of
`H`. The correspondence is the identity on sets of edges, so it preserves cardinality and weight. -/
theorem isStable_lineGraph_iff {M : Finset E} : IsStable H.lineGraph M ↔ H.IsMatching M := by
  constructor
  · intro h e he f hf hef
    by_contra hd
    exact h he hf ⟨hef, hd⟩
  · rintro h e he f hf ⟨hef, hd⟩
    exact hd (h he hf hef)

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- `M` is a maximum-weight matching of the multigraph obtained from `H` by keeping only the edges
in `F`, with respect to the edge weights `c`. -/
def IsMaxWeightMatchingOn (c : E → R) (F M : Finset E) : Prop :=
  M ⊆ F ∧ H.IsMatching M ∧ ∀ M', M' ⊆ F → H.IsMatching M' → wt c M' ≤ wt c M

omit [DecidableEq E] in
omit [IsOrderedAddMonoid R] in
/-- The maximum-weight matchings of `H` restricted to the edges in `F` are exactly the
maximum-weight stable sets of the subgraph of `L(H)` induced by `F`. -/
theorem isMaxWeightMatchingOn_iff {c : E → R} {F M : Finset E} :
    H.IsMaxWeightMatchingOn c F M ↔ IsMWSSOn H.lineGraph c F M := by
  simp only [IsMaxWeightMatchingOn, IsMWSSOn, isStable_lineGraph_iff]

end Multigraph

end MwssClawFree
