import MwssClawFree.Basic

/-!
# Optimal values of induced subgraphs and the replacement values of FOS14

Paper objects covered (Section 5.1, `sec:fos`):

* the optimal value `α_w(G[U])` of an induced subgraph (`alphaW`), its monotonicity under induced
  subgraphs (`alphaW_mono`), `α_w` of the empty graph (`alphaW_empty`) and its nonnegativity;
* the three replacement cases (i)–(iii) of FOS14, Section 2.1, whose explicit formulas the paper
  does not reproduce (it cites them after Proposition 5.1, and restates them as Proposition 5.1 (ii),
  proved from these formulas as `StripComposition.prop5_1_ii` in `MwssClawFree.Composition`): the
  strip data (`Strip`, `StripKind`), the baseline `δ_i` (`Strip.delta`), the value of the local
  configuration represented by a replacement vertex (`Strip.localValue`) and the replacement weight
  `w*(g)` (`Strip.wstar`);
* the nonnegativity of the baselines and of the replacement weights, `δ_i ≥ 0` and `w*(g) ≥ 0`
  (Section 5.1, paragraph after the description of `H`; `Strip.delta_nonneg`,
  `Strip.wstar_nonneg`). The paper derives it from Proposition 5.1 (ii); here it is proved from the
  formulas, for every strip;
* the strip `G_3` of the running example of SI Section S2.1 (`app:strips`, Table `tab:rc-values`),
  checked by `decide`.

Everything in this file is proved; no external result is used.

## Modelling

A strip `(G_i, 𝒜_i)` is represented by a simple graph `graph` on the ambient vertex type `V`, a
finite vertex set `verts` (the vertices of `G_i`), and its extremities together with the
replacement case (`StripKind`). The graph of the strip is the graph `graph` restricted to `verts`;
it need not be the subgraph of the composed graph induced by `verts` (in case (ii) it is not).
The boundary variant `G_i \ X` is the subgraph of the strip graph induced by `verts \ X`, and its
optimal value is `alphaW graph w (verts \ X)`.

The well-formedness conditions of FOS14, Definition 2.2 (the extremities are non-empty cliques of
`G_i` contained in `V(G_i)`) are not needed by any statement of this file, which therefore holds for
arbitrary finite sets `A₁`, `A₂`. The type `StripKind` allows only one or two extremities: for the
strips of NS21 this is NS21, Theorem 4.1 (every strip has at most two spikes); it is not used in
this file.

The replacement vertices `g_1`, `g_2`, `g_3` of a strip are the elements `0`, `1`, `2` of
`Fin k.gadgetCard`, where `k.gadgetCard` is `1` for a gadget `K_1` and `3` for a gadget `K_3`.
-/

namespace MwssClawFree

open Finset

open scoped symmDiff

variable {V : Type*} {R : Type*} [AddCommGroup R] [LinearOrder R]

/-! ## The optimal value of an induced subgraph -/

section AlphaW

variable (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → R)

/-- The stable sets of `G` contained in `U`, that is, the stable sets of the induced subgraph
`G[U]`. -/
def stableSubsets (U : Finset V) : Finset (Finset V) := U.powerset.filter (IsStable G)

theorem mem_stableSubsets {U S : Finset V} : S ∈ stableSubsets G U ↔ S ⊆ U ∧ IsStable G S := by
  simp [stableSubsets]

theorem empty_mem_stableSubsets (U : Finset V) : ∅ ∈ stableSubsets G U :=
  (mem_stableSubsets G).2 ⟨empty_subset U, by simp [IsStable]⟩

/-- The optimal value `α_w(G[U])` of the subgraph of `G` induced by `U`: the maximum weight of a
stable set of `G` contained in `U`. The empty set is admissible, so the maximum is taken over a
non-empty family. For `U = univ` this is `α_w(G)`. -/
def alphaW (U : Finset V) : R :=
  (stableSubsets G U).sup' ⟨∅, empty_mem_stableSubsets G U⟩ (wt w)

variable {G w}

theorem wt_le_alphaW {U S : Finset V} (hSU : S ⊆ U) (hS : IsStable G S) :
    wt w S ≤ alphaW G w U :=
  Finset.le_sup' (wt w) ((mem_stableSubsets G).2 ⟨hSU, hS⟩)

theorem alphaW_le_iff {U : Finset V} {c : R} :
    alphaW G w U ≤ c ↔ ∀ S, S ⊆ U → IsStable G S → wt w S ≤ c := by
  simp only [alphaW, Finset.sup'_le_iff, mem_stableSubsets, and_imp]

variable (G w) in
/-- The maximum defining `α_w(G[U])` is attained. -/
theorem exists_wt_eq_alphaW (U : Finset V) :
    ∃ S, S ⊆ U ∧ IsStable G S ∧ wt w S = alphaW G w U := by
  obtain ⟨S, hS, h⟩ :=
    Finset.exists_mem_eq_sup' ⟨∅, empty_mem_stableSubsets G U⟩ (wt w)
  obtain ⟨hSU, hSs⟩ := (mem_stableSubsets G).1 hS
  exact ⟨S, hSU, hSs, h.symm⟩

/-- **Monotonicity of `α_w` under induced subgraphs** (used in Section 5.1 after the three
replacement cases): if `G[U]` is an induced subgraph of `G[U']`, then
`α_w(G[U]) ≤ α_w(G[U'])`. -/
theorem alphaW_mono {U U' : Finset V} (h : U ⊆ U') : alphaW G w U ≤ alphaW G w U' := by
  obtain ⟨S, hSU, hS, he⟩ := exists_wt_eq_alphaW G w U
  exact he ▸ wt_le_alphaW (hSU.trans h) hS

variable (G w) in
/-- The optimal value of the empty graph is `0`. -/
@[simp] theorem alphaW_empty : alphaW G w ∅ = 0 := by
  refine le_antisymm (alphaW_le_iff.2 fun S hS _ => ?_) ?_
  · simp [Finset.subset_empty.1 hS, wt]
  · simpa [wt] using wt_le_alphaW (G := G) (w := w) (empty_subset (∅ : Finset V))
      (by simp [IsStable])

variable (G w) in
/-- `α_w(G[U]) ≥ 0` for arbitrary (possibly negative) weights, because the empty set is a stable
set. -/
theorem alphaW_nonneg (U : Finset V) : 0 ≤ alphaW G w U := by
  simpa using alphaW_mono (G := G) (w := w) (empty_subset U)

variable (G w) in
/-- `S` is a maximum-weight stable set of the induced subgraph `G[U]`. -/
def IsMWSSOn (U S : Finset V) : Prop :=
  S ⊆ U ∧ IsStable G S ∧ ∀ S', S' ⊆ U → IsStable G S' → wt w S' ≤ wt w S

variable (G w) in
theorem isMWSSOn_iff {U S : Finset V} :
    IsMWSSOn G w U S ↔ S ⊆ U ∧ IsStable G S ∧ wt w S = alphaW G w U := by
  constructor
  · rintro ⟨hSU, hS, hmax⟩
    exact ⟨hSU, hS, le_antisymm (wt_le_alphaW hSU hS) (alphaW_le_iff.2 hmax)⟩
  · rintro ⟨hSU, hS, he⟩
    exact ⟨hSU, hS, fun S' hS'U hS' => he ▸ wt_le_alphaW hS'U hS'⟩

omit [DecidableRel G.Adj] in
variable (G w) in
/-- On a finite vertex type, the maximum-weight stable sets of `G` are those of `G[univ]`. -/
theorem isMWSS_iff_isMWSSOn_univ [Fintype V] {S : Finset V} :
    IsMWSS G w S ↔ IsMWSSOn G w univ S := by
  simp [IsMWSS, IsMWSSOn]

variable (G w) in
theorem isMWSS_iff [Fintype V] {S : Finset V} :
    IsMWSS G w S ↔ IsStable G S ∧ wt w S = alphaW G w univ := by
  simp [isMWSS_iff_isMWSSOn_univ, isMWSSOn_iff]

/-- Deleting the vertices of weight zero does not change the optimal value:
`α_w(G[{v ∈ U : w(v) ≠ 0}]) = α_w(G[U])`. This holds for arbitrary weights, since deleting the
vertices of weight zero from a stable set does not change its weight. -/
theorem alphaW_filter_ne_zero (U : Finset V) :
    alphaW G w (U.filter (fun v => w v ≠ 0)) = alphaW G w U := by
  refine le_antisymm (alphaW_mono (filter_subset _ _)) (alphaW_le_iff.2 fun S hSU hS => ?_)
  have hsub : S.filter (fun v => w v ≠ 0) ⊆ U.filter (fun v => w v ≠ 0) :=
    filter_subset_filter _ hSU
  have hst : IsStable G (S.filter (fun v => w v ≠ 0)) :=
    fun x hx y hy => hS (mem_of_mem_filter x hx) (mem_of_mem_filter y hy)
  have heq : wt w (S.filter (fun v => w v ≠ 0)) = wt w S := by
    unfold wt
    rw [Finset.sum_filter_ne_zero]
  exact heq ▸ wt_le_alphaW hsub hst

end AlphaW

/-! ## Strips and the replacement values -/

variable [DecidableEq V] [IsOrderedAddMonoid R]

/-- The extremities of a strip, together with the replacement case of FOS14, Section 2.1, which
depends on the classes of the composition partition that contain them:
* `one A₁`: case (i), a 1-strip with extremity `A₁`;
* `sameClass A₁ A₂`: case (ii), a 2-strip whose extremities `A₁`, `A₂` lie in the same class;
* `diffClass A₁ A₂`: case (iii), a 2-strip whose extremities lie in different classes. -/
inductive StripKind (V : Type*) where
  | one (A₁ : Finset V)
  | sameClass (A₁ A₂ : Finset V)
  | diffClass (A₁ A₂ : Finset V)

/-- The number of vertices of the gadget: `1` for `K_1` (cases (i) and (ii)), `3` for `K_3`
(case (iii)). -/
def StripKind.gadgetCard : StripKind V → ℕ
  | .one _ => 1
  | .sameClass _ _ => 1
  | .diffClass _ _ => 3

/-- A strip `(G_i, 𝒜_i)`: the graph `graph` restricted to the vertex set `verts`, with its
extremities and replacement case `kind`. -/
structure Strip (V : Type*) where
  /-- The graph of the strip (only its restriction to `verts` matters). -/
  graph : SimpleGraph V
  /-- The vertex set `V(G_i)`. -/
  verts : Finset V
  /-- The extremities and the replacement case. -/
  kind : StripKind V

namespace StripKind

variable (Gi : SimpleGraph V) [DecidableRel Gi.Adj] (Vi : Finset V) (w : V → R)

/-- The baseline `δ_i` of FOS14, Section 2.1: `α_w(G_i \ A₁)` in case (i) and
`α_w(G_i \ (A₁ ∪ A₂))` in cases (ii) and (iii). -/
def delta : StripKind V → R
  | .one A₁ => alphaW Gi w (Vi \ A₁)
  | .sameClass A₁ A₂ => alphaW Gi w (Vi \ (A₁ ∪ A₂))
  | .diffClass A₁ A₂ => alphaW Gi w (Vi \ (A₁ ∪ A₂))

/-- The optimal value `δ_i + w*(g)` of the local configuration represented by the replacement
vertex `g`: `α_w(G_i)` in case (i); `max {α_w(G_i \ A₁), α_w(G_i \ A₂), α_w(G_i \ (A₁ △ A₂))}` in
case (ii); `α_w(G_i \ A₂)`, `α_w(G_i \ A₁)`, `α_w(G_i)` for `g_1`, `g_2`, `g_3` in case (iii). -/
def localValue : (k : StripKind V) → Fin k.gadgetCard → R
  | .one _, _ => alphaW Gi w Vi
  | .sameClass A₁ A₂, _ =>
      max (max (alphaW Gi w (Vi \ A₁)) (alphaW Gi w (Vi \ A₂))) (alphaW Gi w (Vi \ (A₁ ∆ A₂)))
  | .diffClass A₁ A₂, g => ![alphaW Gi w (Vi \ A₂), alphaW Gi w (Vi \ A₁), alphaW Gi w Vi] g

omit [IsOrderedAddMonoid R] in
theorem delta_le_localValue : (k : StripKind V) → (g : Fin k.gadgetCard) →
    k.delta Gi Vi w ≤ k.localValue Gi Vi w g
  | .one A₁, _ => alphaW_mono sdiff_subset
  | .sameClass A₁ A₂, _ =>
      le_max_of_le_left (le_max_of_le_left
        (alphaW_mono (sdiff_subset_sdiff subset_rfl subset_union_left)))
  | .diffClass A₁ A₂, g => by
      fin_cases g
      · exact alphaW_mono (sdiff_subset_sdiff subset_rfl subset_union_right)
      · exact alphaW_mono (sdiff_subset_sdiff subset_rfl subset_union_left)
      · exact alphaW_mono sdiff_subset

omit [IsOrderedAddMonoid R] in
theorem delta_nonneg : (k : StripKind V) → 0 ≤ k.delta Gi Vi w
  | .one _ => alphaW_nonneg _ _ _
  | .sameClass _ _ => alphaW_nonneg _ _ _
  | .diffClass _ _ => alphaW_nonneg _ _ _

end StripKind

namespace Strip

variable (s : Strip V) [DecidableRel s.graph.Adj] (w : V → R)

/-- **Baseline** `δ_i` of the strip (Section 5.1; FOS14, Section 2.1, cases (i)–(iii)). -/
def delta : R := s.kind.delta s.graph s.verts w

/-- The optimal value of the local configuration represented by the replacement vertex `g`
(Proposition 5.1 (ii)): `δ_i + w*(g)`, see `Strip.delta_add_wstar`. -/
def localValue (g : Fin s.kind.gadgetCard) : R := s.kind.localValue s.graph s.verts w g

/-- **Replacement weight** `w*(g)` of the replacement vertex `g` (Section 5.1; FOS14, Section 2.1,
cases (i)–(iii)): the value of the local configuration minus the baseline. -/
def wstar (g : Fin s.kind.gadgetCard) : R := s.localValue w g - s.delta w

omit [IsOrderedAddMonoid R] in
theorem delta_add_wstar (g : Fin s.kind.gadgetCard) : s.delta w + s.wstar w g = s.localValue w g :=
  add_sub_cancel _ _

omit [IsOrderedAddMonoid R] in
/-- **Baselines are nonnegative** (Section 5.1, paragraph after the description of `H`): `δ_i ≥ 0`
for arbitrary vertex weights, because `δ_i` is the optimal value of an induced subgraph and the empty set is a
stable set. -/
theorem delta_nonneg : 0 ≤ s.delta w := s.kind.delta_nonneg _ _ _

omit [IsOrderedAddMonoid R] in
/-- In each of the three cases of FOS14, every graph whose optimal value appears with a plus sign contains
the graph of the baseline as an induced subgraph; hence `δ_i ≤ δ_i + w*(g)`. -/
theorem delta_le_localValue (g : Fin s.kind.gadgetCard) : s.delta w ≤ s.localValue w g :=
  s.kind.delta_le_localValue _ _ _ g

/-- **Replacement weights are nonnegative** (Section 5.1, paragraph after the description of `H`):
`w*(g) ≥ 0` for
every replacement vertex `g` and arbitrary vertex weights. -/
theorem wstar_nonneg (g : Fin s.kind.gadgetCard) : 0 ≤ s.wstar w g :=
  sub_nonneg.2 (s.delta_le_localValue w g)

end Strip

/-! ## The strip `G_3` of the running example of SI Section S2.1

The path `v_7 v_8 v_9 v_10` with weights `13, 2, 7, 11`, extremities `{v_7}` and `{v_10}` in
different classes (case (iii)). Table `tab:rc-values` gives `δ_3 = 7`, `w*(g^3_1) = 13`,
`w*(g^3_2) = 6`, `w*(g^3_3) = 17`. The vertices `v_7, …, v_10` are `0, …, 3`. -/

section Example

/-- The path on `Fin 4`. -/
def examplePath : SimpleGraph (Fin 4) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm _ _ h := h.symm
  loopless a h := by rcases h with h | h <;> omega

instance : DecidableRel examplePath.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

/-- The strip `G_3` of the running example. -/
def exampleStrip : Strip (Fin 4) where
  graph := examplePath
  verts := univ
  kind := .diffClass {0} {3}

instance : DecidableRel exampleStrip.graph.Adj :=
  inferInstanceAs (DecidableRel examplePath.Adj)

/-- The weights `13, 2, 7, 11` of `v_7, …, v_10`. -/
def exampleWeight : Fin 4 → ℤ := ![13, 2, 7, 11]

/-- Table S4 of the supplementary material: `δ_3 = 7` and `w*(g_1), w*(g_2), w*(g_3) = 13, 6, 17`
for strip `G_3` of the 14-vertex example. -/
theorem exampleStrip_tableS4 : exampleStrip.delta exampleWeight = 7 ∧
    exampleStrip.wstar exampleWeight (0 : Fin 3) = 13 ∧
    exampleStrip.wstar exampleWeight (1 : Fin 3) = 6 ∧
    exampleStrip.wstar exampleWeight (2 : Fin 3) = 17 := by
  decide

end Example

end MwssClawFree
