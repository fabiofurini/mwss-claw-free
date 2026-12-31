import MwssClawFree.Composition
import MwssClawFree.Recombination

/-!
# The composition identity of FOS14 and the cardinality of recombination matchings, proved

Paper objects covered (Proposition 5.1 (iv) and Section 5.2, `sec:charging`):

* Proposition 5.1 (iv), the composition identity
`α_w(G) = ∑_i δ_i + α_{w*}(G*)` of FOS14 (Lemma 2.8, iterated over all the strips as on
p. 20:10), for the constructed composition `G = C.graph` and replacement graph `G* = C.replGraph`
of `MwssClawFree.Composition` and for weights in an arbitrary linearly ordered additive commutative
group (`StripComposition.compositionIdentity`). FOS14 states it for real weights;
* **Corollary 5.3** (`cor:matching-cardinality`): every stable set of `G*` made of replacement
  vertices of positive weight, that is, every stable set of `G⁺` and not only the maximum-weight
  ones, has at most `α(G)` vertices (`StripComposition.card_le_alpha_of_isStable`); equivalently,
  every matching of `H⁺` has at most `α(G)` edges (`StripComposition.card_le_alpha_of_isMatching`).
  As in version 24 of the paper, it is Proposition 5.1 (ii) and (iv) with all the vertex weights
  equal to one. Until version 23 the paper, and this formalization, built a stable set of `G`
  directly, with one vertex for each edge of the matching;
* the clause "in particular" of Corollary 5.3 until version 22 (a Lean extra since version 23), for
  the maximum-weight matchings of `H⁺` and of `H` after their edges of weight zero are discarded
  (`StripComposition.cor5_3_matching_cardinality`,
  `StripComposition.cor5_3_filter_of_isMaxWeightMatching`).

Everything in this file is proved; no external result is used. Of the conditions of
`StripComposition`, the proof of the identity uses `verts_disjoint`, `verts_cover`, `ext_subset`, `ext_clique` and
`cls_consistent` (not `ext_nonempty`); no further hypothesis (such as every class containing an
extremity) is needed.

## Proof of the composition identity

The proof is global, via traces (FOS14, Section 2.1).

* `≤`: a stable set `T` of `G` is the disjoint union of its traces `T_i = T ∩ V(G_i)`. Each trace
  is a stable set of the strip meeting every class in at most one vertex (the class cliques). The
  extremities it meets determine a local configuration (`exists_traceValue_ge`): none (weight at
  most `δ_i`), or a gadget vertex `g` (weight at most `δ_i + w*(g)`); in case (ii), a trace meeting
  both extremities meets them in one vertex of `A₁ ∩ A₂`, hence avoids `A₁ △ A₂`. The selected
  gadget vertices form a stable set of `G*`: two of them in different strips belonging to a common
  class would give two vertices of `T` in extremities of that class.
* `≥`: a maximum-weight stable set `S*` of `G*` selects at most one vertex per gadget. For each
  strip take a maximum-weight stable set of the corresponding boundary variant
  (`exists_traceValue_eq`); in case (ii) of the variant attaining the maximum of the three values.
  Their union is a stable set of `G`: inside a strip by the extremities being cliques, across
  strips because a class edge between two of these sets would make the two selected gadget
  vertices adjacent in `G*`.
-/

namespace MwssClawFree

open Finset

open scoped symmDiff

variable {V : Type*} [DecidableEq V]
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

namespace CompositionIdentityProof

section OneStrip

variable {κ : Type*} (Gi : SimpleGraph V) [DecidableRel Gi.Adj] (Vi : Finset V) (w : V → R)

/-- The value of a local configuration: `δ_i` if no replacement vertex is selected, and
`δ_i + w*(g)` (`StripKind.localValue`) if `g` is selected. -/
def traceValue (k : StripKind V) : Option (Fin k.gadgetCard) → R
  | none => k.delta Gi Vi w
  | some g => k.localValue Gi Vi w g

/-- Two vertices of `T` lying in extremities of the same class coincide (the class cliques of the
composition, restricted to one strip). -/
def TraceClassStable (c₁ c₂ : κ) (k : StripKind V) (T : Finset V) : Prop :=
  ∀ p ∈ k.extCls c₁ c₂, ∀ q ∈ k.extCls c₁ c₂, p.2 = q.2 →
    ∀ u ∈ T, u ∈ p.1 → ∀ v ∈ T, v ∈ q.1 → u = v

variable {Gi Vi w}

omit [IsOrderedAddMonoid R] in
/-- **Upper bound for one strip.** A stable set `T` of the strip that meets each class in at most
one vertex has weight at most the value of the local configuration it determines; the selected
replacement vertex belongs only to classes of extremities met by `T`. -/
theorem exists_traceValue_ge {c₁ c₂ : κ} (k : StripKind V) (hcons : k.ClassConsistent c₁ c₂)
    {T : Finset V} (hTV : T ⊆ Vi) (hT : IsStable Gi T) (hcs : TraceClassStable c₁ c₂ k T) :
    ∃ o : Option (Fin k.gadgetCard), wt w T ≤ traceValue Gi Vi w k o ∧
      ∀ g, o = some g → ∀ c ∈ k.gadgetClasses c₁ c₂ g,
        ∃ p ∈ k.extCls c₁ c₂, p.2 = c ∧ ∃ u ∈ T, u ∈ p.1 := by
  have sub : ∀ X : Finset V, (∀ u ∈ T, u ∉ X) → T ⊆ Vi \ X :=
    fun X h u hu => mem_sdiff.2 ⟨hTV hu, h u hu⟩
  cases k with
  | one A₁ =>
    by_cases h1 : ∃ u ∈ T, u ∈ A₁
    · refine ⟨some (0 : Fin 1), wt_le_alphaW hTV hT, ?_⟩
      rintro g - c hc
      simp only [StripKind.gadgetClasses, List.mem_singleton] at hc
      exact ⟨(A₁, c₁), by simp [StripKind.extCls], hc.symm, h1⟩
    · push_neg at h1
      exact ⟨none, wt_le_alphaW (sub A₁ h1) hT, by simp⟩
  | sameClass A₁ A₂ =>
    simp only [StripKind.ClassConsistent] at hcons
    subst hcons
    have hm1 : (A₁, c₁) ∈ (StripKind.sameClass A₁ A₂).extCls c₁ c₁ := by simp [StripKind.extCls]
    have hm2 : (A₂, c₁) ∈ (StripKind.sameClass A₁ A₂).extCls c₁ c₁ := by simp [StripKind.extCls]
    have hcls : ∀ g, ∀ c ∈ (StripKind.sameClass A₁ A₂).gadgetClasses c₁ c₁ g, c = c₁ := by
      intro g c hc; simpa [StripKind.gadgetClasses] using hc
    by_cases h1 : ∃ u ∈ T, u ∈ A₁ <;> by_cases h2 : ∃ u ∈ T, u ∈ A₂
    · obtain ⟨u, huT, hu⟩ := h1
      obtain ⟨v, hvT, hv⟩ := h2
      have huv := hcs _ hm1 _ hm2 rfl u huT hu v hvT hv
      subst huv
      refine ⟨some (0 : Fin 1), le_max_of_le_right (wt_le_alphaW ?_ hT), ?_⟩
      · apply sub
        intro t ht hts
        rw [mem_symmDiff] at hts
        rcases hts with ⟨ht1, ht2⟩ | ⟨ht2, ht1⟩
        · have := hcs _ hm1 _ hm2 rfl t ht ht1 u huT hv
          exact ht2 (this ▸ hv)
        · have := hcs _ hm1 _ hm2 rfl u huT hu t ht ht2
          exact ht1 (this ▸ hu)
      · rintro g - c hc
        exact ⟨(A₁, c₁), hm1, (hcls g c hc).symm, u, huT, hu⟩
    · push_neg at h2
      refine ⟨some (0 : Fin 1), le_max_of_le_left (le_max_of_le_right (wt_le_alphaW (sub A₂ h2) hT)), ?_⟩
      rintro g - c hc
      exact ⟨(A₁, c₁), hm1, (hcls g c hc).symm, h1⟩
    · push_neg at h1
      refine ⟨some (0 : Fin 1), le_max_of_le_left (le_max_of_le_left (wt_le_alphaW (sub A₁ h1) hT)), ?_⟩
      rintro g - c hc
      exact ⟨(A₂, c₁), hm2, (hcls g c hc).symm, h2⟩
    · push_neg at h1 h2
      refine ⟨none, wt_le_alphaW (sub (A₁ ∪ A₂) fun u hu h => ?_) hT, by simp⟩
      rcases mem_union.1 h with h | h
      · exact h1 u hu h
      · exact h2 u hu h
  | diffClass A₁ A₂ =>
    have hm1 : (A₁, c₁) ∈ (StripKind.diffClass A₁ A₂).extCls c₁ c₂ := by simp [StripKind.extCls]
    have hm2 : (A₂, c₂) ∈ (StripKind.diffClass A₁ A₂).extCls c₁ c₂ := by simp [StripKind.extCls]
    by_cases h1 : ∃ u ∈ T, u ∈ A₁ <;> by_cases h2 : ∃ u ∈ T, u ∈ A₂
    · refine ⟨some (2 : Fin 3), wt_le_alphaW hTV hT, ?_⟩
      rintro g hg c hc
      cases hg
      simp [StripKind.gadgetClasses] at hc
      rcases hc with rfl | rfl
      · exact ⟨_, hm1, rfl, h1⟩
      · exact ⟨_, hm2, rfl, h2⟩
    · push_neg at h2
      refine ⟨some (0 : Fin 3), wt_le_alphaW (sub A₂ h2) hT, ?_⟩
      rintro g hg c hc
      cases hg
      simp [StripKind.gadgetClasses] at hc
      subst hc
      exact ⟨_, hm1, rfl, h1⟩
    · push_neg at h1
      refine ⟨some (1 : Fin 3), wt_le_alphaW (sub A₁ h1) hT, ?_⟩
      rintro g hg c hc
      cases hg
      simp [StripKind.gadgetClasses] at hc
      subst hc
      exact ⟨_, hm2, rfl, h2⟩
    · push_neg at h1 h2
      refine ⟨none, wt_le_alphaW (sub (A₁ ∪ A₂) fun u hu h => ?_) hT, by simp⟩
      rcases mem_union.1 h with h | h
      · exact h1 u hu h
      · exact h2 u hu h

omit [IsOrderedAddMonoid R] in
/-- **Realization for one strip.** For every local configuration `o` there is a stable set `X` of
the strip of weight `traceValue o` that meets each class in at most one vertex and meets only
extremities whose class is a class to which the selected replacement vertex belongs. Uses that the extremities
are cliques of the strip. -/
theorem exists_traceValue_eq {c₁ c₂ : κ} (k : StripKind V) (hcons : k.ClassConsistent c₁ c₂)
    (hcl : ∀ A ∈ k.exts, ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Gi.Adj u v) (o : Option (Fin k.gadgetCard)) :
    ∃ X, X ⊆ Vi ∧ IsStable Gi X ∧ TraceClassStable c₁ c₂ k X ∧ wt w X = traceValue Gi Vi w k o ∧
      ∀ p ∈ k.extCls c₁ c₂, ∀ u ∈ X, u ∈ p.1 → ∃ g, o = some g ∧ p.2 ∈ k.gadgetClasses c₁ c₂ g := by
  -- two vertices of a stable set in a common extremity coincide
  have heq : ∀ X, IsStable Gi X → ∀ A ∈ k.exts, ∀ u ∈ X, u ∈ A → ∀ v ∈ X, v ∈ A → u = v := by
    intro X hX A hA u hu huA v hv hvA
    by_contra h
    exact hX hu hv (hcl A hA u huA v hvA h)
  -- generic construction from an optimal stable set of a variant `G_i[U]`
  have fin : ∀ U ⊆ Vi, alphaW Gi w U = traceValue Gi Vi w k o →
      (∀ X ⊆ U, IsStable Gi X → TraceClassStable c₁ c₂ k X) →
      (∀ p ∈ k.extCls c₁ c₂, ∀ u ∈ U, u ∈ p.1 →
        ∃ g, o = some g ∧ p.2 ∈ k.gadgetClasses c₁ c₂ g) →
      ∃ X, X ⊆ Vi ∧ IsStable Gi X ∧ TraceClassStable c₁ c₂ k X ∧
        wt w X = traceValue Gi Vi w k o ∧
        ∀ p ∈ k.extCls c₁ c₂, ∀ u ∈ X, u ∈ p.1 →
          ∃ g, o = some g ∧ p.2 ∈ k.gadgetClasses c₁ c₂ g := by
    intro U hU hval hcs hmem
    obtain ⟨X, hXU, hX, hXw⟩ := exists_wt_eq_alphaW Gi w U
    exact ⟨X, hXU.trans hU, hX, hcs X hXU hX, hXw.trans hval,
      fun p hp u hu hup => hmem p hp u (hXU hu) hup⟩
  cases k with
  | one A₁ =>
    have hA : A₁ ∈ (StripKind.one A₁).exts := by simp [StripKind.exts]
    have hcs : ∀ X ⊆ Vi, IsStable Gi X → TraceClassStable c₁ c₂ (StripKind.one A₁) X := by
      intro X _ hX p hp q hq _ u hu hup v hv hvq
      simp only [StripKind.extCls, List.mem_singleton] at hp hq
      subst hp hq
      exact heq X hX A₁ hA u hu hup v hv hvq
    cases o with
    | none =>
      refine fin (Vi \ A₁) sdiff_subset rfl (fun X hX => hcs X (hX.trans sdiff_subset)) ?_
      intro p hp u hu hup
      simp only [StripKind.extCls, List.mem_singleton] at hp
      subst hp
      exact absurd hup (mem_sdiff.1 hu).2
    | some g =>
      refine fin Vi subset_rfl rfl hcs ?_
      intro p hp u _ _
      simp only [StripKind.extCls, List.mem_singleton] at hp
      subst hp
      exact ⟨g, rfl, by simp [StripKind.gadgetClasses]⟩
  | sameClass A₁ A₂ =>
    simp only [StripKind.ClassConsistent] at hcons
    subst hcons
    have hA₁ : A₁ ∈ (StripKind.sameClass A₁ A₂).exts := by simp [StripKind.exts]
    have hA₂ : A₂ ∈ (StripKind.sameClass A₁ A₂).exts := by simp [StripKind.exts]
    -- class stability when all the vertices of `U` in `A₁ ∪ A₂` lie in one extremity `A`
    have hcs : ∀ U, ∀ A ∈ (StripKind.sameClass A₁ A₂).exts, (∀ u ∈ U, u ∈ A₁ ∨ u ∈ A₂ → u ∈ A) →
        ∀ X ⊆ U, IsStable Gi X → TraceClassStable c₁ c₁ (StripKind.sameClass A₁ A₂) X := by
      intro U A hA hUA X hXU hX p hp q hq _ u hu hup v hv hvq
      simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hp hq
      have hu' : u ∈ A₁ ∨ u ∈ A₂ := by
        rcases hp with rfl | rfl
        · exact Or.inl hup
        · exact Or.inr hup
      have hv' : v ∈ A₁ ∨ v ∈ A₂ := by
        rcases hq with rfl | rfl
        · exact Or.inl hvq
        · exact Or.inr hvq
      exact heq X hX A hA u hu (hUA u (hXU hu) hu') v hv (hUA v (hXU hv) hv')
    cases o with
    | none =>
      refine fin (Vi \ (A₁ ∪ A₂)) sdiff_subset rfl
        (hcs _ A₁ hA₁ fun u hu h => absurd (mem_union.2 h) (mem_sdiff.1 hu).2) ?_
      intro p hp u hu hup
      simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hp
      have := (mem_sdiff.1 hu).2
      rcases hp with rfl | rfl
      · exact absurd (mem_union_left _ hup) this
      · exact absurd (mem_union_right _ hup) this
    | some g =>
      have hmem : ∀ U : Finset V, ∀ p ∈ (StripKind.sameClass A₁ A₂).extCls c₁ c₁, ∀ u ∈ U, u ∈ p.1 →
          ∃ g', some g = some g' ∧ p.2 ∈ (StripKind.sameClass A₁ A₂).gadgetClasses c₁ c₁ g' := by
        intro U p hp _ _ _
        simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hp
        refine ⟨g, rfl, ?_⟩
        rcases hp with rfl | rfl <;> simp [StripKind.gadgetClasses]
      have hlv : traceValue Gi Vi w (StripKind.sameClass A₁ A₂) (some g) =
          max (max (alphaW Gi w (Vi \ A₁)) (alphaW Gi w (Vi \ A₂)))
            (alphaW Gi w (Vi \ (A₁ ∆ A₂))) := rfl
      rcases max_choice (max (alphaW Gi w (Vi \ A₁)) (alphaW Gi w (Vi \ A₂)))
          (alphaW Gi w (Vi \ (A₁ ∆ A₂))) with h | h
      · rcases max_choice (alphaW Gi w (Vi \ A₁)) (alphaW Gi w (Vi \ A₂)) with h' | h'
        · refine fin (Vi \ A₁) sdiff_subset (by rw [hlv, h, h']) ?_ (hmem _)
          refine hcs _ A₂ hA₂ fun u hu h => ?_
          rcases h with h | h
          · exact absurd h (mem_sdiff.1 hu).2
          · exact h
        · refine fin (Vi \ A₂) sdiff_subset (by rw [hlv, h, h']) ?_ (hmem _)
          refine hcs _ A₁ hA₁ fun u hu h => ?_
          rcases h with h | h
          · exact h
          · exact absurd h (mem_sdiff.1 hu).2
      · refine fin (Vi \ (A₁ ∆ A₂)) sdiff_subset (by rw [hlv, h]) ?_ (hmem _)
        refine hcs _ A₁ hA₁ fun u hu h => ?_
        have := (mem_sdiff.1 hu).2
        rw [mem_symmDiff] at this
        tauto
  | diffClass A₁ A₂ =>
    simp only [StripKind.ClassConsistent] at hcons
    have hcs : ∀ X ⊆ Vi, IsStable Gi X → TraceClassStable c₁ c₂ (StripKind.diffClass A₁ A₂) X := by
      intro X _ hX p hp q hq hpq u hu hup v hv hvq
      have hpe := StripKind.fst_mem_exts_of_mem_extCls hp
      simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hp hq
      have hpq' : p = q := by
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · rfl
        · exact absurd hpq hcons
        · exact absurd hpq.symm hcons
        · rfl
      subst hpq'
      exact heq X hX p.1 hpe u hu hup v hv hvq
    have hext : ∀ p ∈ (StripKind.diffClass A₁ A₂).extCls c₁ c₂, p = (A₁, c₁) ∨ p = (A₂, c₂) := by
      intro p hp
      simpa [StripKind.extCls] using hp
    cases o with
    | none =>
      refine fin (Vi \ (A₁ ∪ A₂)) sdiff_subset rfl
        (fun X hX => hcs X (hX.trans sdiff_subset)) ?_
      intro p hp u hu hup
      have := (mem_sdiff.1 hu).2
      rcases hext p hp with rfl | rfl
      · exact absurd (mem_union_left _ hup) this
      · exact absurd (mem_union_right _ hup) this
    | some g =>
      fin_cases g
      · refine fin (Vi \ A₂) sdiff_subset rfl (fun X hX => hcs X (hX.trans sdiff_subset)) ?_
        intro p hp u hu hup
        have := (mem_sdiff.1 hu).2
        rcases hext p hp with rfl | rfl
        · exact ⟨_, rfl, by simp [StripKind.gadgetClasses]⟩
        · exact absurd hup this
      · refine fin (Vi \ A₁) sdiff_subset rfl (fun X hX => hcs X (hX.trans sdiff_subset)) ?_
        intro p hp u hu hup
        have := (mem_sdiff.1 hu).2
        rcases hext p hp with rfl | rfl
        · exact absurd hup this
        · exact ⟨_, rfl, by simp [StripKind.gadgetClasses]⟩
      · refine fin Vi subset_rfl rfl hcs ?_
        intro p hp _ _ _
        rcases hext p hp with rfl | rfl
        · exact ⟨_, rfl, by simp [StripKind.gadgetClasses]⟩
        · exact ⟨_, rfl, by simp [StripKind.gadgetClasses]⟩

end OneStrip

section Global

variable {ι : Type*} [Fintype ι] (strips : ι → Strip V) [∀ i, DecidableRel (strips i).graph.Adj]
  (w : V → R)

/-- The value `traceValue` of a local configuration of strip `i`. -/
def stripValue (i : ι) (o : Option (Fin (strips i).kind.gadgetCard)) : R :=
  traceValue (strips i).graph (strips i).verts w (strips i).kind o

/-- The replacement vertices selected by a choice `σ` of at most one gadget vertex per strip. -/
def starOf (σ : ∀ i, Option (Fin (strips i).kind.gadgetCard)) : Finset (ReplVertex strips) :=
  univ.filter fun x => σ x.1 = some x.2

omit [IsOrderedAddMonoid R] in
theorem wt_starOf (σ : ∀ i, Option (Fin (strips i).kind.gadgetCard)) :
    wt (wstarFn strips w) (starOf strips σ) =
      ∑ i, (stripValue strips w i (σ i) - (strips i).delta w) := by
  unfold wt starOf
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i with
  | none => simp [h, stripValue, traceValue, Strip.delta]
  | some g₀ =>
    simp [h, stripValue, traceValue, wstarFn, Strip.wstar, Strip.localValue, Strip.delta]

/-- The choice of gadget vertices made by a set `S` of replacement vertices (some vertex of the
gadget of strip `i` in `S`, if any). -/
noncomputable def selOf (S : Finset (ReplVertex strips)) (i : ι) :
    Option (Fin (strips i).kind.gadgetCard) :=
  open Classical in
  if h : ∃ g, (⟨i, g⟩ : ReplVertex strips) ∈ S then some h.choose else none

omit [DecidableEq V] [Fintype ι] [∀ i, DecidableRel (strips i).graph.Adj] in
/-- A stable set of `G*` meets every gadget (a clique) in at most one vertex, so it is the set
selected by its own choice. -/
theorem starOf_selOf {Gstar : SimpleGraph (ReplVertex strips)}
    (hclique : ∀ i (g g' : Fin (strips i).kind.gadgetCard), g ≠ g' → Gstar.Adj ⟨i, g⟩ ⟨i, g'⟩)
    [Fintype ι] {S : Finset (ReplVertex strips)} (hS : IsStable Gstar S) :
    starOf strips (selOf strips S) = S := by
  ext ⟨i, g⟩
  simp only [starOf, mem_filter, mem_univ, true_and, selOf]
  constructor
  · intro h
    split_ifs at h with h'
    exact (Option.some.inj h) ▸ h'.choose_spec
  · intro hg
    have h' : ∃ g, (⟨i, g⟩ : ReplVertex strips) ∈ S := ⟨g, hg⟩
    rw [dif_pos h']
    congr 1
    by_contra hne
    exact hS h'.choose_spec hg (hclique i _ _ hne)

end Global

end CompositionIdentityProof

open CompositionIdentityProof in
/-- **The composition identity** (FOS14, Lemma 2.8, iterated over all the strips as on p. 20:10;
Proposition 5.1 (iv)), proved for every linearly ordered additive commutative group of weights:
for every composition of strips `C` and every weight function `w`,
`α_w(G) = ∑_i δ_i + α_{w*}(G*)`, where `G = C.graph` is the composition and `G* = C.replGraph`
is the replacement graph. -/
theorem StripComposition.compositionIdentity {ι κ : Type*} [Fintype V] [Fintype ι]
    (C : StripComposition V ι κ) [∀ i, DecidableRel (C.strip i).graph.Adj]
    [DecidableRel C.graph.Adj] [DecidableRel C.replGraph.Adj] (w : V → R) :
    CompositionIdentity C.strip w C.graph C.replGraph := by
  classical
  unfold CompositionIdentity
  -- the weight of a union of traces
  have hdecomp : ∀ X : ι → Finset V, (∀ i, X i ⊆ (C.strip i).verts) →
      wt w (univ.biUnion X) = ∑ i, wt w (X i) := by
    intro X hX
    unfold wt
    rw [Finset.sum_biUnion]
    intro i _ j _ hij
    exact Finset.disjoint_of_subset_left (hX i)
      (Finset.disjoint_of_subset_right (hX j) (C.verts_disjoint hij))
  have hsum : ∀ σ : ∀ i, Option (Fin (C.strip i).kind.gadgetCard),
      ∑ i, stripValue C.strip w i (σ i) =
        ∑ i, (C.strip i).delta w + wt (wstarFn C.strip w) (starOf C.strip σ) := by
    intro σ
    rw [wt_starOf, ← Finset.sum_add_distrib]
    simp
  apply le_antisymm
  · -- every stable set of `G` decomposes into traces
    refine alphaW_le_iff.2 fun T _ hT => ?_
    set Tr : ι → Finset V := fun i => T.filter (· ∈ (C.strip i).verts) with hTrdef
    have hTr : T = univ.biUnion Tr := by
      ext v
      simp only [hTrdef, mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun hv => (C.verts_cover v).imp fun _ hi => ⟨hv, hi⟩, fun ⟨_, hv, _⟩ => hv⟩
    have hTrT : ∀ i, Tr i ⊆ T := fun i v hv => (mem_filter.1 hv).1
    have hTrV : ∀ i, Tr i ⊆ (C.strip i).verts := fun i v hv => (mem_filter.1 hv).2
    have hTrst : ∀ i, IsStable (C.strip i).graph (Tr i) := by
      intro i u hu v hv huv
      exact hT (hTrT i hu) (hTrT i hv) ⟨huv.ne, Or.inl ⟨i, hTrV i hu, hTrV i hv, huv⟩⟩
    have hTrcs : ∀ i, TraceClassStable (C.cls₁ i) (C.cls₂ i) (C.strip i).kind (Tr i) := by
      intro i p hp q hq hpq u hu hup v hv hvq
      by_contra hne
      exact hT (hTrT i hu) (hTrT i hv) ⟨hne, Or.inr ⟨i, i, p, hp, q, hq, hpq, hup, hvq⟩⟩
    choose σ hσ hσc using fun i => exists_traceValue_ge (w := w) (C.strip i).kind
      (C.cls_consistent i) (hTrV i) (hTrst i) (hTrcs i)
    have hstar : IsStable C.replGraph (starOf C.strip σ) := by
      rintro ⟨i, g⟩ hx ⟨j, g'⟩ hy ⟨hne, h⟩
      simp only [starOf, mem_filter, mem_univ, true_and] at hx hy
      by_cases hij : i = j
      · subst hij
        rw [hx] at hy
        exact hne (by rw [Option.some.inj hy])
      · rcases h with ⟨c, hcx, hcy⟩ | ⟨h, -, -⟩
        · obtain ⟨p, hp, hpc, u, hu, hup⟩ := hσc i g hx c hcx
          obtain ⟨q, hq, hqc, v, hv, hvq⟩ := hσc j g' hy c hcy
          have huv : u ≠ v := fun e => hij (C.eq_of_mem_verts (hTrV i hu) (e ▸ hTrV j hv))
          exact hT (hTrT i hu) (hTrT j hv)
            ⟨huv, Or.inr ⟨i, j, p, hp, q, hq, hpc.trans hqc.symm, hup, hvq⟩⟩
        · exact hij h
    calc wt w T = wt w (univ.biUnion Tr) := congrArg (wt w) hTr
      _ = ∑ i, wt w (Tr i) := hdecomp Tr hTrV
      _ ≤ ∑ i, stripValue C.strip w i (σ i) := Finset.sum_le_sum fun i _ => hσ i
      _ = _ := hsum σ
      _ ≤ _ := add_le_add_left (wt_le_alphaW (subset_univ _) hstar) _
  · -- an optimal stable set of `G*` is realized by a union of stable sets of the strips
    obtain ⟨Sstar, -, hSst, hSw⟩ := exists_wt_eq_alphaW C.replGraph (wstarFn C.strip w) univ
    set σ := selOf C.strip Sstar with hσdef
    have hσS : starOf C.strip σ = Sstar := starOf_selOf C.strip C.gadget_clique hSst
    choose X hXV hXst hXcs hXw hXmem using fun i =>
      exists_traceValue_eq (Gi := (C.strip i).graph) (Vi := (C.strip i).verts) (w := w)
        (C.strip i).kind (C.cls_consistent i) (C.ext_clique i) (σ i)
    have hY : IsStable C.graph (univ.biUnion X) := by
      rintro u hu v hv ⟨hne, h⟩
      obtain ⟨i, -, hui⟩ := mem_biUnion.1 hu
      obtain ⟨j, -, hvj⟩ := mem_biUnion.1 hv
      rcases h with ⟨k, huk, hvk, hadj⟩ | ⟨a, b, p, hp, q, hq, hpq, hup, hvq⟩
      · have e1 := C.eq_of_mem_verts (hXV i hui) huk
        have e2 := C.eq_of_mem_verts (hXV j hvj) hvk
        subst e1
        subst e2
        exact hXst _ hui hvj hadj
      · have e1 := C.eq_of_mem_verts (hXV i hui)
          (C.ext_subset a p.1 (StripKind.fst_mem_exts_of_mem_extCls hp) hup)
        have e2 := C.eq_of_mem_verts (hXV j hvj)
          (C.ext_subset b q.1 (StripKind.fst_mem_exts_of_mem_extCls hq) hvq)
        subst e1
        subst e2
        by_cases hij : i = j
        · subst hij
          exact hne (hXcs _ p hp q hq hpq u hui hup v hvj hvq)
        · obtain ⟨g, hg, hpg⟩ := hXmem i p hp u hui hup
          obtain ⟨g', hg', hqg⟩ := hXmem j q hq v hvj hvq
          have hx : (⟨i, g⟩ : ReplVertex C.strip) ∈ Sstar := by
            rw [← hσS]; simpa [starOf] using hg
          have hy : (⟨j, g'⟩ : ReplVertex C.strip) ∈ Sstar := by
            rw [← hσS]; simpa [starOf] using hg'
          refine hSst hx hy ⟨fun e => hij (congrArg Sigma.fst e), Or.inl ⟨p.2, hpg, ?_⟩⟩
          rw [hpq]
          exact hqg
    calc ∑ i, (C.strip i).delta w + alphaW C.replGraph (wstarFn C.strip w) univ
        = ∑ i, stripValue C.strip w i (σ i) := by rw [hsum σ, hσS, hSw]
      _ = ∑ i, wt w (X i) := Finset.sum_congr rfl fun i _ => (hXw i).symm
      _ = wt w (univ.biUnion X) := (hdecomp X hXV).symm
      _ ≤ _ := wt_le_alphaW (subset_univ _) hY

/-! ## Corollary 5.3: every matching of `H⁺` has at most `α(G)` edges -/

namespace StripComposition

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (C : StripComposition V ι κ)
variable [Fintype V] [Fintype ι] [∀ i, DecidableRel (C.strip i).graph.Adj] (w : V → R)

omit [DecidableEq ι] in
/-- **Every stable set of `G⁺` has at most `α(G)` vertices** (Corollary 5.3 of the paper, in the
form of its stable sets). Let `S⁺` be any stable set of the replacement graph `G*` all of whose
vertices have positive replacement weight `w*`. Then `|S⁺| ≤ α(G)`.

The proof is that of the paper (version 24): the gadgets and the graph `G*` do not depend on the
vertex weights, so Proposition 5.1 applies with all the vertex weights equal to one, with baselines
`δ̄_i` and replacement weights `w̄*`. By item (iv) (`compositionIdentity`),
`α(G) ≥ ∑_i δ̄_i + ∑_{g ∈ S⁺} w̄*(g)`. For `g ∈ S⁺` of the strip `G_i`, `w*(g) > 0` with the
original weights and item (ii) (`prop5_1_ii`) give a stable set of positive weight, hence a vertex,
in `V(G_i) \ U_i(g)`; item (ii) with unit weights gives `δ̄_i + w̄*(g) ≥ 1`. The baselines are
nonnegative and `S⁺` has at most one vertex per gadget, so the sum is at least `|S⁺|`. No optimality
of `S⁺` is used. -/
theorem card_le_alpha_of_isStable {S : Finset (ReplVertex C.strip)} (hS : IsStable C.replGraph S)
    (hpos : ∀ x ∈ S, 0 < wstarFn C.strip w x) : S.card ≤ alpha C.graph := by
  classical
  -- all the vertex weights equal to one
  set one : V → ℤ := fun _ => 1 with hone
  have hwt : ∀ T : Finset V, wt one T = T.card := fun T => by simp [wt, hone]
  have hα : alphaW C.graph one univ ≤ alpha C.graph :=
    alphaW_le_iff.2 fun T _ hT => by
      rw [hwt]; exact_mod_cast card_le_alpha C.graph hT
  -- Proposition 5.1 (iv)
  have hid : alphaW C.graph one univ = ∑ i, (C.strip i).delta one +
      alphaW C.replGraph (wstarFn C.strip one) univ := C.compositionIdentity one
  have hSle : ∑ x ∈ S, wstarFn C.strip one x ≤ alphaW C.replGraph (wstarFn C.strip one) univ :=
    wt_le_alphaW (subset_univ _) hS
  -- Proposition 5.1 (ii), with the original weights and with unit weights
  have hge : ∀ x ∈ S, 1 ≤ (C.strip x.1).delta one + wstarFn C.strip one x := by
    intro x hx
    obtain ⟨T, hTU, -, hTw⟩ := exists_wt_eq_alphaW C.graph w
      ((C.strip x.1).verts \ (C.strip x.1).kind.otherExt x.2)
    have hTpos : 0 < wt w T := by
      rw [hTw, ← (C.prop5_1_ii w x.1 x.2).2]
      exact add_pos_of_nonneg_of_pos ((C.strip x.1).delta_nonneg w) (hpos x hx)
    have hTne : T.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp [wt] at hTpos
    obtain ⟨v, hv⟩ := hTne
    have h1 := wt_le_alphaW (G := C.graph) (w := one) (singleton_subset_iff.2 (hTU hv))
      (by simp [IsStable])
    rw [← (C.prop5_1_ii one x.1 x.2).2, hwt] at h1
    simpa [wstarFn] using h1
  -- `S⁺` contains at most one vertex of each gadget, and the baselines are nonnegative
  have hinj : Set.InjOn (Sigma.fst : ReplVertex C.strip → ι) S := by
    intro x hx y hy h
    by_contra hne
    exact hS hx hy (C.replGraph_adj_of_fst_eq hne h)
  have hδ : ∑ x ∈ S, (C.strip x.1).delta one ≤ ∑ i, (C.strip i).delta one := by
    rw [← Finset.sum_image (f := fun i => (C.strip i).delta one) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => (C.strip i).delta_nonneg one
  have hcard : (S.card : ℤ) ≤ ∑ x ∈ S, ((C.strip x.1).delta one + wstarFn C.strip one x) := by
    simpa using Finset.sum_le_sum hge
  rw [Finset.sum_add_distrib] at hcard
  have : (S.card : ℤ) ≤ alpha C.graph := by linarith
  exact_mod_cast this

omit [DecidableEq ι] in
/-- **Every stable set of `G⁺` has at most `α(G)` vertices**, with `G⁺` the subgraph of `G*`
induced by `posVerts`, the replacement vertices of nonzero weight (Corollary 5.3 of the paper; no
optimality is required). -/
theorem card_le_alpha_of_isStable_posVerts {S : Finset (ReplVertex C.strip)}
    (hS : IsStable C.replGraph S) (hSpos : S ⊆ posVerts C.strip w) : S.card ≤ alpha C.graph :=
  C.card_le_alpha_of_isStable w hS fun _ hx => (mem_posVerts_iff C.strip w).1 (hSpos hx)

/-- **Every matching of `H⁺` has at most `α(G)` edges** (Corollary 5.3 of the paper; the matching
need not have maximum weight): every matching of the root
multigraph `H` all of whose edges have nonzero weight has at most `α(G)` edges. -/
theorem card_le_alpha_of_isMatching {M : Finset (ReplVertex C.strip)} (hM : C.root.IsMatching M)
    (hMpos : M ⊆ posEdges C.strip w (Equiv.refl _)) : M.card ≤ alpha C.graph := by
  refine C.card_le_alpha_of_isStable_posVerts w ?_ hMpos
  rw [C.replGraph_eq_lineGraph, Multigraph.isStable_lineGraph_iff]
  exact hM

/-- **The edges of nonzero weight of any matching of `H`** are at most `α(G)` (Corollary 5.3 of
the paper: the matching need not have maximum weight). -/
theorem card_filter_le_alpha_of_isMatching {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMatching M) :
    (M.filter fun e => rootWeight C.strip w (Equiv.refl _) e ≠ 0).card ≤ alpha C.graph := by
  refine C.card_le_alpha_of_isMatching w
    (fun e he f hf hef => hM (mem_of_mem_filter e he) (mem_of_mem_filter f hf) hef) ?_
  exact filter_subset_filter _ (subset_univ _)

/-- **Corollary 5.3** (cor:matching-cardinality) for the constructed composition `G`, replacement
graph `G*` and root multigraph `H`, without any external hypothesis: every maximum-weight matching
of the positive root `H⁺` has at most `α(G)` edges. -/
theorem cor5_3_matching_cardinality {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMaxWeightMatchingOn (rootWeight C.strip w (Equiv.refl _))
      (posEdges C.strip w (Equiv.refl _)) M) :
    M.card ≤ alpha C.graph :=
  C.card_le_alpha_of_isMatching w hM.2.1 hM.1

/-- **Corollary 5.3, for the maximum-weight matchings of `H`** (cor:matching-cardinality; the clause on `H` until version 22, a Lean extra since version 23), for the
constructed `G`, `G*`, `H`, without any external hypothesis: discarding the edges of weight zero
of a maximum-weight matching of `H` leaves at most `α(G)` edges. -/
theorem cor5_3_filter_of_isMaxWeightMatching {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMaxWeightMatchingOn (rootWeight C.strip w (Equiv.refl _)) univ M) :
    (M.filter fun e => rootWeight C.strip w (Equiv.refl _) e ≠ 0).card ≤ alpha C.graph :=
  C.card_filter_le_alpha_of_isMatching w hM.2.1

end StripComposition

end MwssClawFree
