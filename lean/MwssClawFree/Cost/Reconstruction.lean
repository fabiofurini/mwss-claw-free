import MwssClawFree.Cost.Strips

/-!
# The reconstruction of a maximum-weight stable set of `G` (proof of Theorem 5.4)

Paper objects covered (Proposition 5.1 (iv), the reconstruction of FOS14, Lemma 2.8, and the last
step of the proof of Theorem 5.4, `thm:global-real`): "a maximum-weight stable set of `G` is
reconstructed from it within the `O(n²)` bound". As in FOS14, the reconstruction replaces each
selected gadget vertex by a maximum-weight stable set of the corresponding boundary variant and
each unselected gadget by a baseline solution.

Here this step is **proved**, for the constructed composition `G` of `MwssClawFree.Composition`,
from the composition identity (Proposition 5.1 (iv)) and from the fact that the boundary variants
are induced subgraphs of `G` (Proposition 5.1 (iii)); it does not use the field `reconstruction` of
`FOS14Replacement` (FOS14, Lemma 2.8), which therefore is not needed by the algorithm of
Theorem 5.4. Let `M` be a maximum-weight stable set of `G⁺` (a maximum-weight matching of `H⁺`).
For every strip `i`, let `S_i` be a maximum-weight stable set of the boundary variant of `G_i`
selected by `selIdx`: the baseline variant if `M` contains no replacement vertex of strip `i`, the
variant of the selected vertex `g` otherwise. Then `⋃_i S_i` is a maximum-weight stable set of `G`
(`StripComposition.recon_isMWSS`):

* *stability*: two vertices in the same strip are not adjacent because the variant is an induced
  subgraph of `G`; two vertices of different strips adjacent in `G` lie in extremities of a common
  class, and a variant keeps a vertex of an extremity only if its gadget vertex belongs to the
  class of that extremity (`StripKind.keep_ext`), so the two selected gadget vertices would belong
  to a common class and be adjacent in `G*`;
* *weight*: `w(S_i) = δ_i + w*(g)` or `δ_i` (`StripKind.getD_selIdx` and the formulas of FOS14), so
  `w(⋃ S_i) = ∑ δ_i + w*(M) = α_w(G)` by the composition identity.
-/

namespace MwssClawFree

open Finset

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {V : Type} [DecidableEq V]

/-- The rule that deletes every vertex (used as the default of `List.getD`; never selected). -/
def ruleAll : Bool → Bool → Bool := fun _ _ => true

theorem Strip.vset_ruleAll (s : Strip V) : s.vset ruleAll = ∅ := by
  ext v; simp [Strip.vset, ruleAll]

theorem List.getD_map_of_eq {α β : Type*} (f : α → β) (l : List α) (n : ℕ) (d : α) {b : β}
    (h : f d = b) : (l.map f).getD n b = f (l.getD n d) := by
  subst h
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n <;> simp_all

/-- The value of the boundary variant of index `j` (the rule `ruleAll`, which deletes everything,
outside the range). -/
theorem Strip.getD_variantValues (s : Strip V) [DecidableRel s.graph.Adj] (w : V → R) (j : ℕ) :
    (s.variantValues w).getD j 0 = alphaW s.graph w (s.vset (s.kind.variantRules.getD j ruleAll)) :=
  List.getD_map_of_eq _ _ _ _ (by rw [Strip.vset_ruleAll, alphaW_empty])

namespace StripKind

variable {κ : Type*}

theorem length_extCls_le (c₁ c₂ : κ) (k : StripKind V) : (k.extCls c₁ c₂).length ≤ 2 := by
  cases k <;> simp [extCls]

/-- **A boundary variant keeps a vertex of an extremity only if its gadget vertex belongs to the
class of that extremity** (Proposition 5.1 (i), the classes to which a replacement vertex belongs;
the variants are those of the formulas of FOS14, Section 2.1). If the variant selected for `g` (`selIdx`) keeps the vertex
`v`, and `v` lies in an extremity of class `c`, then a gadget vertex is selected and it belongs to
`c`. -/
theorem keep_ext {c₁ c₂ : κ} (k : StripKind V) (hcons : k.ClassConsistent c₁ c₂) (vals : List R)
    (g : Option (Fin k.gadgetCard)) (v : V)
    (hv : (k.variantRules.getD (k.selIdx vals g) ruleAll) (decide (v ∈ k.A₁))
      (decide (v ∈ k.A₂)) = false)
    (pc : Finset V × κ) (hpc : pc ∈ k.extCls c₁ c₂) (hvA : v ∈ pc.1) :
    ∃ g', g = some g' ∧ pc.2 ∈ k.gadgetClasses c₁ c₂ g' := by
  rcases k with A | ⟨A, B⟩ | ⟨A, B⟩
  · simp only [extCls, List.mem_singleton] at hpc
    subst hpc
    rcases g with _ | g
    · simp [selIdx, variantRules, A₁] at hv; exact absurd hvA (by simpa using hv)
    · exact ⟨g, rfl, by simp [gadgetClasses]⟩
  · simp only [ClassConsistent] at hcons
    subst hcons
    have hc : pc.2 = c₁ := by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpc
      rcases hpc with rfl | rfl <;> rfl
    rcases g with _ | g
    · exfalso
      simp only [selIdx, variantRules, A₁, A₂, List.getD_cons_zero, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hv
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpc
      rcases hpc with rfl | rfl
      · exact hv.1 hvA
      · exact hv.2 hvA
    · exact ⟨g, rfl, by simp [gadgetClasses, hc]⟩
  · simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpc
    rcases g with _ | g
    · exfalso
      simp only [selIdx, variantRules, A₁, A₂, List.getD_cons_zero, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hv
      rcases hpc with rfl | rfl
      · exact hv.1 hvA
      · exact hv.2 hvA
    · refine ⟨g, rfl, ?_⟩
      fin_cases g
      · rcases hpc with rfl | rfl
        · simp [gadgetClasses]
        · exfalso
          simp [selIdx, variantRules, A₂] at hv
          exact hv hvA
      · rcases hpc with rfl | rfl
        · exfalso
          simp [selIdx, variantRules, A₁] at hv
          exact hv hvA
        · simp [gadgetClasses]
      · rcases hpc with rfl | rfl <;> simp [gadgetClasses]

end StripKind

namespace StripComposition

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype V]
  (C : StripComposition V ι κ) [∀ i, DecidableRel (C.strip i).graph.Adj]

/-- The rule of the variant of index `j` of strip `i`. -/
def ruleAt (i : ι) (j : ℕ) : Bool → Bool → Bool := (C.strip i).kind.variantRules.getD j ruleAll

/-- The selection of the variants by the matching `M`: for every strip `i`, either no replacement
vertex of `i` is in `M` and the baseline variant (index `0 = selIdx none`) is chosen, or some
`x ∈ M` belongs to `i` and the variant `selIdx (some x.2)` is chosen. -/
def Selects (w : V → R) (M : Finset (ReplVertex C.strip)) (A : ι → ℕ) : Prop :=
  ∀ i, (A i = 0 ∧ ∀ x ∈ M, x.1 ≠ i) ∨
    ∃ x ∈ M, x.1 = i ∧ A x.1 = (C.strip x.1).kind.selIdx ((C.strip x.1).variantValues w) (some x.2)

variable {C}

theorem Selects.lt_length {w : V → R} {M : Finset (ReplVertex C.strip)} {A : ι → ℕ}
    (hA : C.Selects w M A) (i : ι) : A i < (C.strip i).kind.variantRules.length := by
  rcases hA i with ⟨h, -⟩ | ⟨x, -, rfl, h⟩
  · rw [h]; exact StripKind.one_le_length_variantRules _
  · rw [h]; exact StripKind.selIdx_lt _ _ _

theorem Selects.ruleAt_mem {w : V → R} {M : Finset (ReplVertex C.strip)} {A : ι → ℕ}
    (hA : C.Selects w M A) (i : ι) : C.ruleAt i (A i) ∈ (C.strip i).kind.variantRules := by
  unfold ruleAt
  rw [List.getD_eq_getElem _ _ (hA.lt_length i)]
  exact List.getElem_mem _

/-- **The reconstruction** (Proposition 5.1 (iv) and proof of Theorem 5.4): with the composition identity
(Proposition 5.1 (iv)) and boundary variants that are induced subgraphs of `G` (Proposition 5.1
(iii)), the union of maximum-weight stable sets of the variants selected by a maximum-weight stable
set `M` of `G⁺` is a maximum-weight stable set of `G`. -/
theorem recon_isMWSS (w : V → R) (hcomp : CompositionIdentity C.strip w C.graph C.replGraph)
    (hind : ∀ i, ∀ p ∈ (C.strip i).kind.variantRules, ∀ u ∈ (C.strip i).vset p,
      ∀ v ∈ (C.strip i).vset p, ((C.strip i).graph.Adj u v ↔ C.graph.Adj u v))
    {M : Finset (ReplVertex C.strip)}
    (hM : IsMWSSOn C.replGraph (wstarFn C.strip w) (posVerts C.strip w) M)
    {A : ι → ℕ} (hA : C.Selects w M A) (S : ι → Finset V)
    (hS : ∀ i, IsMWSSOn (C.strip i).graph w ((C.strip i).vset (C.ruleAt i (A i))) (S i)) :
    IsMWSS C.graph w (univ.biUnion S) := by
  have hMst : IsStable C.replGraph M := hM.2.1
  -- two elements of `M` in the same strip coincide
  have huniq : ∀ x ∈ M, ∀ y ∈ M, x.1 = y.1 → x = y := by
    intro x hx y hy h
    by_contra hne
    exact hMst hx hy (C.replGraph_adj_of_fst_eq hne h)
  have hSsub : ∀ i, S i ⊆ (C.strip i).verts := fun i =>
    (hS i).1.trans (filter_subset _ _)
  -- the weight of each local set
  have hloc : ∀ i, wt w (S i) =
      (C.strip i).delta w + ∑ y ∈ M.filter (fun y => y.1 = i), wstarFn C.strip w y := by
    intro i
    have h1 : wt w (S i) = ((C.strip i).variantValues w).getD (A i) 0 := by
      rw [Strip.getD_variantValues, ((isMWSSOn_iff _ _).1 (hS i)).2.2]; rfl
    rcases hA i with ⟨h0, hnone⟩ | ⟨x, hx, rfl, hAx⟩
    · have hf : M.filter (fun y => y.1 = i) = ∅ :=
        filter_eq_empty_iff.2 fun y hy => hnone y hy
      rw [hf, sum_empty, add_zero, h1, h0]
      have := StripKind.getD_selIdx (C.strip i).kind ((C.strip i).variantValues w) none
      simp only [StripKind.selIdx, Option.elim] at this
      rw [this, Strip.deltaOf_variantValues]
    · have hf : M.filter (fun y => y.1 = x.1) = {x} := by
        ext y
        simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hy, h⟩ => huniq y hy x hx h, fun h => by subst h; exact ⟨hx, rfl⟩⟩
      rw [hf, sum_singleton, h1, hAx, StripKind.getD_selIdx]
      simp only [Option.elim]
      rw [Strip.localOf_variantValues, ← Strip.delta_add_wstar]
      rfl
  -- the local sets are pairwise disjoint
  have hdisj : (univ : Finset ι).toSet.PairwiseDisjoint S := fun i _ j _ hij =>
    Finset.disjoint_of_subset_left (hSsub i)
      (Finset.disjoint_of_subset_right (hSsub j) (C.verts_disjoint hij))
  have hwt : wt w (univ.biUnion S) = alphaW C.graph w univ := by
    rw [lemma16_composition hcomp hM, wt, sum_biUnion hdisj]
    change ∑ i, wt w (S i) = _
    simp only [hloc, sum_add_distrib]
    congr 1
    exact sum_fiberwise M (fun y => y.1) (wstarFn C.strip w)
  -- membership of a kept vertex in an extremity
  have hkeep : ∀ i, ∀ u ∈ S i, ∀ pc ∈ C.extCls i, u ∈ pc.1 →
      ∃ x ∈ M, x.1 = i ∧ pc.2 ∈ C.gadgetClasses x := by
    intro i u hu pc hpc hupc
    have hv := (mem_filter.1 ((hS i).1 hu)).2
    rcases hA i with ⟨h0, -⟩ | ⟨x, hx, rfl, hAx⟩
    · exfalso
      rw [h0] at hv
      obtain ⟨g', hg', -⟩ := StripKind.keep_ext (C.strip i).kind (C.cls_consistent i)
        ((C.strip i).variantValues w) none u (by simpa [StripKind.selIdx, ruleAt] using hv) pc
        hpc hupc
      exact Option.noConfusion hg'
    · obtain ⟨g', hg', hc⟩ := StripKind.keep_ext (C.strip x.1).kind (C.cls_consistent x.1)
        ((C.strip x.1).variantValues w) (some x.2) u (by rw [← hAx]; exact hv) pc hpc hupc
      cases hg'
      exact ⟨x, hx, rfl, hc⟩
  refine (isMWSS_iff _ _).2 ⟨?_, hwt⟩
  intro u hu v hv huv
  obtain ⟨i, -, hui⟩ := mem_biUnion.1 hu
  obtain ⟨j, -, hvj⟩ := mem_biUnion.1 hv
  by_cases hij : i = j
  · subst hij
    have hm := hA.ruleAt_mem i
    exact (hS i).2.1 hui hvj ((hind i _ hm u ((hS i).1 hui) v ((hS i).1 hvj)).2 huv)
  · obtain ⟨-, ⟨k, huk, hvk, -⟩ | ⟨i', j', p, hp, q, hq, hpq, hup, hvq⟩⟩ := huv
    · exact hij ((C.eq_of_mem_verts (hSsub i hui) huk).trans
        (C.eq_of_mem_verts (hSsub j hvj) hvk).symm)
    · have hi' : i' = i := C.eq_of_mem_verts
        (C.ext_subset i' p.1 (StripKind.fst_mem_exts_of_mem_extCls hp) hup) (hSsub i hui)
      have hj' : j' = j := C.eq_of_mem_verts
        (C.ext_subset j' q.1 (StripKind.fst_mem_exts_of_mem_extCls hq) hvq) (hSsub j hvj)
      subst hi' hj'
      obtain ⟨x, hx, hxi, hcx⟩ := hkeep i' u hui p hp hup
      obtain ⟨y, hy, hyj, hcy⟩ := hkeep j' v hvj q hq hvq
      have hxy : x ≠ y := fun h => hij (hxi.symm.trans (h ▸ hyj))
      exact hMst hx hy ⟨hxy, Or.inl ⟨p.2, hcx, hpq ▸ hcy⟩⟩

/-- **Lean extra: the former Lemma 16 (ii) for the reconstruction used by the algorithm** (item (ii)
of `lem:positive-charge` until version 21 of the paper, 15 December 2026): with
the hypotheses of `recon_isMWSS`, the reconstructed set `S = ⋃ᵢ Sᵢ` is a maximum-weight stable set
of `G` with `|M| ≤ |S| ≤ α(G)`, where `M` is the maximum-weight stable set of `G⁺` from which it is
reconstructed. -/
theorem recon_card_bound (w : V → R) (hcomp : CompositionIdentity C.strip w C.graph C.replGraph)
    (hind : ∀ i, ∀ p ∈ (C.strip i).kind.variantRules, ∀ u ∈ (C.strip i).vset p,
      ∀ v ∈ (C.strip i).vset p, ((C.strip i).graph.Adj u v ↔ C.graph.Adj u v))
    {M : Finset (ReplVertex C.strip)}
    (hM : IsMWSSOn C.replGraph (wstarFn C.strip w) (posVerts C.strip w) M)
    {A : ι → ℕ} (hA : C.Selects w M A) (S : ι → Finset V)
    (hS : ∀ i, IsMWSSOn (C.strip i).graph w ((C.strip i).vset (C.ruleAt i (A i))) (S i)) :
    IsMWSS C.graph w (univ.biUnion S) ∧ M.card ≤ (univ.biUnion S).card ∧
      (univ.biUnion S).card ≤ alpha C.graph := by
  have hmw := recon_isMWSS w hcomp hind hM hA S hS
  refine ⟨hmw, ?_, card_le_alpha C.graph hmw.1⟩
  have hMst : IsStable C.replGraph M := hM.2.1
  have huniq : ∀ x ∈ M, ∀ y ∈ M, x.1 = y.1 → x = y := by
    intro x hx y hy h
    by_contra hne
    exact hMst hx hy (C.replGraph_adj_of_fst_eq hne h)
  have hSsub : ∀ i, S i ⊆ (C.strip i).verts := fun i =>
    (hS i).1.trans (filter_subset _ _)
  refine card_le_card_of_local C.verts_disjoint C.gadget_clique hMst
    (fun x hx => (mem_posVerts_iff C.strip w).1 (hM.1 hx)) ?_
  intro x hx
  have hint : univ.biUnion S ∩ (C.strip x.1).verts = S x.1 := by
    ext u
    simp only [mem_inter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hu⟩
      obtain rfl := C.eq_of_mem_verts (hSsub j hj) hu
      exact hj
    · intro hu
      exact ⟨⟨x.1, hu⟩, hSsub _ hu⟩
  rw [hint]
  have h1 : wt w (S x.1) = ((C.strip x.1).variantValues w).getD (A x.1) 0 := by
    rw [Strip.getD_variantValues, ((isMWSSOn_iff _ _).1 (hS x.1)).2.2]; rfl
  rcases hA x.1 with ⟨-, hnone⟩ | ⟨y, hy, hyx, hAy⟩
  · exact absurd rfl (hnone x hx)
  · obtain rfl : y = x := huniq y hy x hx hyx
    rw [h1, hAy, StripKind.getD_selIdx]
    simp only [Option.elim]
    rw [Strip.localOf_variantValues]

end StripComposition

end MwssClawFree
