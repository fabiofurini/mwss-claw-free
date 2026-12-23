import MwssClawFree.Recombination

/-!
# The composition of strips, the replacement graph and the root multigraph, constructed

Paper objects covered (Section 5.1, `sec:fos`, and Section 5.2, `sec:charging`):

* the composition `G` of a family of vertex-disjoint strips with respect to a partition of their
  extremities (FOS14, Definitions 2.2 and 2.3, recalled in the second paragraph of Section 5.1):
  `StripComposition` and `StripComposition.graph`;
* the union `U_i` of the extremities of a strip and the set `U_i(g)` associated with a replacement
  vertex `g` (third paragraph of Section 5.1): `StripKind.extUnion`, `StripKind.otherExt`, and the
  definition of the paper in terms of the classes, `StripKind.otherExt_spec`;
* the replacement graph `G*` (Section 5.1 and Proposition 5.1 (i): two distinct replacement
  vertices are adjacent if and only if they lie in the same gadget or belong to a common class):
  `StripComposition.replGraph`, `StripComposition.replGraph_adj_iff_fos14`;
* the root multigraph `H` (Section 5.1, paragraph after Proposition 5.1: one vertex for each class
  and one private vertex for each gadget; a replacement vertex that belongs to two classes is an
  edge joining their vertices, one that belongs to one class is an edge joining the vertex of this
  class to the private vertex of its gadget): `StripComposition.root`;
* Proposition 5.1 (i) (the gadgets, the classes to which their vertices belong, and the adjacency
  of `G*`): `StripKind.gadgetClasses`, `StripComposition.replGraph_adj_iff_fos14`,
  `StripComposition.gadget_clique`; Proposition 5.1 (ii) (baselines and replacement weights as
  optimal values over the stable sets of `G` contained in `V(G_i) \ U_i` and `V(G_i) \ U_i(g)`):
  `StripComposition.prop5_1_ii`; the root multigraph (`G*` is the line graph of `H`; Proposition 14 (iv) until version 22, while version 23 builds `H⁺` directly in Section 5.1):
  `StripComposition.isLineGraphRoot`; all proved from the construction, for every composition of
  strips;
* **Corollary 5.1** (`cor:matching-cardinality`): every stable set of `G*` made of
  replacement vertices of positive weight, that is, every stable set of `G⁺` and not only the
  maximum-weight ones, has at most `α(G)` vertices
  (`StripComposition.card_le_alpha_of_isStable`); equivalently, every matching of `H⁺` has at most
  `α(G)` edges (`StripComposition.card_le_alpha_of_isMatching`). As in the paper, the proof uses
  only the composition rule and items (i) and (ii) of Proposition 5.1, neither the optimality of
  the stable set nor the reconstruction of FOS14, Lemma 2.8;
* the clause "in particular" of Corollary 5.1 until version 22 (a Lean extra since version 23), for the
  maximum-weight matchings of `H⁺` and of `H`
  after their edges of weight zero are discarded, without any external hypothesis (`StripComposition.cor5_1_matching_cardinality`,
  `StripComposition.cor5_1_filter_of_isMaxWeightMatching`);
* **The remark on `G⁺` in Section 5.1** (Lemma 16, `lem:positive-charge`, until version 22) for the constructed `G*`, without any hypothesis
  (`StripComposition.lemma16`);
* a Lean extra, not in the paper since version 22 (15 December 2026), where it was Lemma 16 (ii):
  every maximum-weight stable set `S⁺` of `G⁺` is converted by the reconstruction of FOS14,
  Lemma 2.8, into a maximum-weight stable set `S` of `G` with `|S⁺| ≤ |S| ≤ α(G)`
  (`StripComposition.reconstruction_card_bound`, conditional on the reconstruction; for the
  reconstruction used by the algorithm it is proved without hypothesis,
  `StripComposition.recon_card_bound` in `MwssClawFree.Cost.Reconstruction`).

Everything in this file is proved; no external result is used.

## Modelling

A composition is a finite family `strip : ι → Strip V` of strips on the ambient vertex type `V`,
together with the class of each extremity in a type of classes `κ`: `cls₁ i` is the class of the
extremity `A₁` of strip `i` and `cls₂ i` that of `A₂` (ignored when the strip has one extremity).
A partition of the multi-family of extremities (FOS14, Definition 2.3) is the same as a map from
the extremities to a set of class labels, its classes being the non-empty fibres; unused labels are
harmless (they only add isolated vertices to `H`). The extremities form a multi-family: `A₁ = A₂`
is allowed, and so are nested extremities. The fields of `StripComposition` are the conditions of
FOS14, Definitions 2.2 and 2.3: the strips are vertex-disjoint and cover `V`
(`V(G) = ⋃ V(G_j)`); every extremity is a non-empty clique of its strip contained in its vertex
set; and the replacement case recorded in `Strip.kind` is the one determined by the classes (case
(ii) when both extremities lie in the same class, case (iii) when they lie in different classes).
Of these, only `verts_disjoint`, `ext_subset` and `cls_consistent` are used by the correctness
proofs below; `verts_cover` and `ext_nonempty` are used by the running-time proofs
(`MwssClawFree.Cost.Strips`), and `ext_clique` is used to prove that every boundary variant of
a strip is an induced subgraph of `G` (`StripComposition.variant_adj_iff` in
`MwssClawFree.Cost.Strips`).

The adjacency of the composition is that of FOS14, Definition 2.3: two distinct vertices are
adjacent if and only if they are adjacent in some strip containing both, or they belong to two
extremities `A ∈ 𝒜_i`, `A' ∈ 𝒜_j` (`i = j` and `A = A'` allowed) in the same class. Hence the union
of the extremities of a class is a clique of `G` (FOS14: a *partition-clique*). As in
`MwssClawFree.Replacement`, the graph of a strip is `Strip.graph` restricted to `Strip.verts`; in
case (ii) it is not the subgraph of `G` induced by the strip (FOS14, Lemma 2.4).

The replacement vertices are the type `ReplVertex strip` of `MwssClawFree.Recombination`, and their
weights are `wstarFn` (the formulas of FOS14, Section 2.1). A replacement vertex *belongs* to the
classes of the extremities of its gadget that contain it (FOS14, Section 2.1, the partitions `P'`;
Proposition 5.1 (i)): `g_1` of a gadget `K_1` belongs to the class of `A₁` (in case (ii) this is
also the class of `A₂`); in a gadget `K_3`, `g_1` belongs to the class of `A₁`, `g_2` to that of
`A₂`, and `g_3` to both. The root
multigraph `H` has vertex type `κ ⊕ ι`: `Sum.inl c` is the vertex of the class `c`, `Sum.inr i` the
private vertex of the gadget of strip `i`; its edges are the replacement vertices, the bijection
`φ` of `IsLineGraphRoot` being the identity.
-/

namespace MwssClawFree

open Finset

open scoped symmDiff

variable {V : Type*} [DecidableEq V]
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [DecidableEq V] [IsOrderedAddMonoid R] in
/-- If `α_w(G[U]) < α_w(G[U'])`, then `U'` is not contained in `U`. -/
theorem exists_mem_not_mem_of_alphaW_lt {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → R}
    {U U' : Finset V} (h : alphaW G w U < alphaW G w U') : ∃ v ∈ U', v ∉ U := by
  by_contra hc
  push_neg at hc
  exact absurd h (not_lt.2 (alphaW_mono hc))

omit [DecidableEq V] [IsOrderedAddMonoid R] in
/-- Two graphs that agree on `U` have the same optimal value on `U`. -/
theorem alphaW_congr {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {w : V → R} {U : Finset V} (h : ∀ u ∈ U, ∀ v ∈ U, (G.Adj u v ↔ G'.Adj u v)) :
    alphaW G w U = alphaW G' w U := by
  have key : ∀ (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj],
      (∀ u ∈ U, ∀ v ∈ U, (G.Adj u v ↔ G'.Adj u v)) → alphaW G w U ≤ alphaW G' w U := by
    intro G G' _ _ h
    refine alphaW_le_iff.2 fun S hSU hS => wt_le_alphaW hSU ?_
    intro x hx y hy hxy
    exact hS hx hy ((h x (hSU hx) y (hSU hy)).2 hxy)
  exact le_antisymm (key G G' h) (key G' G fun u hu v hv => (h u hu v hv).symm)

/-! ## Extremities, classes and gadget vertices of one strip -/

namespace StripKind

variable {ι κ : Type*}

/-- The multi-family `𝒜_i` of the extremities of a strip: `[A₁]` or `[A₁, A₂]` (possibly
`A₁ = A₂`). -/
def exts : StripKind V → List (Finset V)
  | .one A₁ => [A₁]
  | .sameClass A₁ A₂ => [A₁, A₂]
  | .diffClass A₁ A₂ => [A₁, A₂]

/-- The extremities of a strip, each with its class: `A₁` in the class `c₁` and `A₂` in the class
`c₂` (the class `c₂` is ignored for a strip with one extremity). -/
def extCls (c₁ c₂ : κ) : StripKind V → List (Finset V × κ)
  | .one A₁ => [(A₁, c₁)]
  | .sameClass A₁ A₂ => [(A₁, c₁), (A₂, c₂)]
  | .diffClass A₁ A₂ => [(A₁, c₁), (A₂, c₂)]

omit [DecidableEq V] in
theorem fst_mem_exts_of_mem_extCls {c₁ c₂ : κ} :
    ∀ {k : StripKind V} {p : Finset V × κ}, p ∈ k.extCls c₁ c₂ → p.1 ∈ k.exts
  | .one _, _, h => by
      simp only [extCls, List.mem_singleton] at h; subst h; simp [exts]
  | .sameClass _ _, _, h => by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [exts]
  | .diffClass _ _, _, h => by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [exts]

/-- The replacement case recorded in a `StripKind` is the one determined by the classes `c₁`, `c₂`
of the extremities (FOS14, Section 2.1): case (ii) if and only if the two extremities lie in the
same class. -/
def ClassConsistent (c₁ c₂ : κ) : StripKind V → Prop
  | .one _ => True
  | .sameClass _ _ => c₁ = c₂
  | .diffClass _ _ => c₁ ≠ c₂

/-- The classes to which the replacement vertex `g` belongs (Proposition 5.1 (i); FOS14, Section 2.1,
the partition `P'`):
`[c₁]` for the vertex `g_1` of a gadget `K_1`; `[c₁]`, `[c₂]`, `[c₁, c₂]` for `g_1`, `g_2`, `g_3` of
a gadget `K_3`, whose extremities are `{g_1, g_3}` in the class of `A₁` and `{g_2, g_3}` in the
class of `A₂`. -/
def gadgetClasses (c₁ c₂ : κ) : (k : StripKind V) → Fin k.gadgetCard → List κ
  | .one _, _ => [c₁]
  | .sameClass _ _, _ => [c₁]
  | .diffClass _ _, g => ![[c₁], [c₂], [c₁, c₂]] g

/-- The root edge of `g` is incident to the private vertex of its gadget: every `g_1` of a gadget
`K_1` (a pendant edge), and `g_1`, `g_2` of a gadget `K_3` (not `g_3`, which joins the two
classes). -/
def AtPrivate : (k : StripKind V) → Fin k.gadgetCard → Prop
  | .one _, _ => True
  | .sameClass _ _, _ => True
  | .diffClass _ _, g => g.val ≠ 2

instance instDecidableAtPrivate : ∀ (k : StripKind V) (g : Fin k.gadgetCard),
    Decidable (k.AtPrivate g)
  | .one _, _ => isTrue trivial
  | .sameClass _ _, _ => isTrue trivial
  | .diffClass _ _, g => inferInstanceAs (Decidable (g.val ≠ 2))

/-- One endpoint of the root edge of `g` (Section 5.1, description of `H⁺`; of `H` after Proposition 14 until version 22): the class of
`A₁` for `g_1` and `g_3`, the private vertex `Sum.inr i` for `g_2` of a gadget `K_3`. -/
def rootSrc (c₁ _c₂ : κ) (i : ι) : (k : StripKind V) → Fin k.gadgetCard → κ ⊕ ι
  | .one _, _ => .inl c₁
  | .sameClass _ _, _ => .inl c₁
  | .diffClass _ _, g => ![.inl c₁, .inr i, .inl c₁] g

/-- The other endpoint of the root edge of `g`: the private vertex `Sum.inr i` for `g_1`, the class
of `A₂` for `g_2` and `g_3` of a gadget `K_3`. -/
def rootTgt (_c₁ c₂ : κ) (i : ι) : (k : StripKind V) → Fin k.gadgetCard → κ ⊕ ι
  | .one _, _ => .inr i
  | .sameClass _ _, _ => .inr i
  | .diffClass _ _, g => ![.inr i, .inl c₂, .inl c₂] g

omit [DecidableEq V] in
theorem rootSrc_ne_rootTgt {c₁ c₂ : κ} (i : ι) :
    ∀ {k : StripKind V}, k.ClassConsistent c₁ c₂ → ∀ g : Fin k.gadgetCard,
      k.rootSrc c₁ c₂ i g ≠ k.rootTgt c₁ c₂ i g
  | .one _, _, _ => by simp [rootSrc, rootTgt]
  | .sameClass _ _, _, _ => by simp [rootSrc, rootTgt]
  | .diffClass _ _, h, g => by
      fin_cases g <;> simp [rootSrc, rootTgt]
      exact h

omit [DecidableEq V] in
/-- The class vertex `c` is an endpoint of the root edge of `g` if and only if `g` belongs to `c`. -/
theorem inl_mem_root_iff {c₁ c₂ : κ} (i : ι) (c : κ) :
    ∀ (k : StripKind V) (g : Fin k.gadgetCard),
      (Sum.inl c = k.rootSrc c₁ c₂ i g ∨ Sum.inl c = k.rootTgt c₁ c₂ i g) ↔
        c ∈ k.gadgetClasses c₁ c₂ g
  | .one _, _ => by simp [rootSrc, rootTgt, gadgetClasses]
  | .sameClass _ _, _ => by simp [rootSrc, rootTgt, gadgetClasses]
  | .diffClass _ _, g => by
      fin_cases g <;> simp [rootSrc, rootTgt, gadgetClasses]

omit [DecidableEq V] in
/-- The private vertex `Sum.inr j` is an endpoint of the root edge of the vertex `g` of the gadget
of strip `i` if and only if `j = i` and the root edge of `g` is incident to the private vertex. -/
theorem inr_mem_root_iff {c₁ c₂ : κ} (i j : ι) :
    ∀ (k : StripKind V) (g : Fin k.gadgetCard),
      (Sum.inr j = k.rootSrc c₁ c₂ i g ∨ Sum.inr j = k.rootTgt c₁ c₂ i g) ↔
        j = i ∧ k.AtPrivate g
  | .one _, _ => by simp [rootSrc, rootTgt, AtPrivate]
  | .sameClass _ _, _ => by simp [rootSrc, rootTgt, AtPrivate]
  | .diffClass _ _, g => by
      fin_cases g <;> simp [rootSrc, rootTgt, AtPrivate]

/-- The union `U_i` of the extremities of a strip (Section 5.1). -/
def extUnion : StripKind V → Finset V
  | .one A₁ => A₁
  | .sameClass A₁ A₂ => A₁ ∪ A₂
  | .diffClass A₁ A₂ => A₁ ∪ A₂

/-- The set `U_i(g)` of Section 5.1: the other extremity `A₂` or `A₁` for the vertex `g_1` or
`g_2` of a gadget `K_3`, and `∅` in every other case. -/
def otherExt : (k : StripKind V) → Fin k.gadgetCard → Finset V
  | .one _, _ => ∅
  | .sameClass _ _, _ => ∅
  | .diffClass A₁ A₂, g => ![A₂, A₁, ∅] g

theorem otherExt_subset_extUnion : ∀ (k : StripKind V) (g : Fin k.gadgetCard),
    k.otherExt g ⊆ k.extUnion
  | .one _, _ => empty_subset _
  | .sameClass _ _, _ => empty_subset _
  | .diffClass _ _, g => by
      fin_cases g
      · exact subset_union_right
      · exact subset_union_left
      · exact empty_subset _

theorem fst_subset_extUnion {c₁ c₂ : κ} :
    ∀ {k : StripKind V} {p : Finset V × κ}, p ∈ k.extCls c₁ c₂ → p.1 ⊆ k.extUnion
  | .one _, _, h => by
      simp only [extCls, List.mem_singleton] at h; subst h; exact subset_rfl
  | .sameClass _ _, _, h => by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
  | .diffClass _ _, _, h => by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right

omit [DecidableEq V] in
/-- **The definition of `U_i(g)` in Section 5.1.** If the strip has two extremities in different
classes and `g` belongs to the class of only one of them, then `U_i(g)` is the other extremity. In
every other case, `g` belongs to the class of every extremity of the strip, and `U_i(g) = ∅`. -/
theorem otherExt_spec {c₁ c₂ : κ} :
    ∀ {k : StripKind V}, k.ClassConsistent c₁ c₂ → ∀ g : Fin k.gadgetCard,
      (∃ A₁ A₂, k = .diffClass A₁ A₂ ∧
        ((c₁ ∈ k.gadgetClasses c₁ c₂ g ∧ c₂ ∉ k.gadgetClasses c₁ c₂ g ∧ k.otherExt g = A₂) ∨
          (c₂ ∈ k.gadgetClasses c₁ c₂ g ∧ c₁ ∉ k.gadgetClasses c₁ c₂ g ∧ k.otherExt g = A₁))) ∨
      ((∀ p ∈ k.extCls c₁ c₂, p.2 ∈ k.gadgetClasses c₁ c₂ g) ∧ k.otherExt g = ∅)
  | .one _, _, _ => Or.inr ⟨by simp [extCls, gadgetClasses], rfl⟩
  | .sameClass _ _, h, _ => by
      simp only [ClassConsistent] at h
      exact Or.inr ⟨by simp [extCls, gadgetClasses, h], rfl⟩
  | .diffClass A₁ A₂, h, g => by
      simp only [ClassConsistent] at h
      fin_cases g
      · exact Or.inl ⟨A₁, A₂, rfl, Or.inl ⟨by simp [gadgetClasses], by simp [gadgetClasses, Ne.symm h],
          rfl⟩⟩
      · exact Or.inl ⟨A₁, A₂, rfl, Or.inr ⟨by simp [gadgetClasses], by simp [gadgetClasses, h], rfl⟩⟩
      · exact Or.inr ⟨by simp [extCls, gadgetClasses], rfl⟩

omit [DecidableEq V] in
/-- **Every extremity of the strip that contains a vertex outside `U_i(g)` lies in a class to which
`g` belongs** (proof of Corollary 5.1). -/
theorem mem_gadgetClasses_of_not_mem_otherExt {c₁ c₂ : κ} :
    ∀ {k : StripKind V}, k.ClassConsistent c₁ c₂ → ∀ {g : Fin k.gadgetCard} {v : V},
      v ∉ k.otherExt g → ∀ p ∈ k.extCls c₁ c₂, v ∈ p.1 → p.2 ∈ k.gadgetClasses c₁ c₂ g
  | .one _, _, _, _, _, p, hp, _ => by
      simp only [extCls, List.mem_singleton] at hp; subst hp; simp [gadgetClasses]
  | .sameClass _ _, h, _, _, _, p, hp, _ => by
      simp only [ClassConsistent] at h
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [gadgetClasses, h]
  | .diffClass _ _, _, g, _, hv, p, hp, hvp => by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases g <;> simp_all [otherExt, gadgetClasses]

/-- The adjacency of a graph `G` on the vertex set `Vi` of a strip with extremities `k` in the
classes `c₁`, `c₂` is that of a composition: two distinct vertices of `Vi` are adjacent in `G` if
and only if they are adjacent in the strip or belong to two extremities of the strip in the same
class. -/
def ComposedOn (G Gi : SimpleGraph V) (Vi : Finset V) (k : StripKind V) (c₁ c₂ : κ) : Prop :=
  ∀ u ∈ Vi, ∀ v ∈ Vi, (G.Adj u v ↔ u ≠ v ∧
    (Gi.Adj u v ∨ ∃ p ∈ k.extCls c₁ c₂, ∃ q ∈ k.extCls c₁ c₂, p.2 = q.2 ∧ u ∈ p.1 ∧ v ∈ q.1))

variable {G Gi : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gi.Adj] {Vi : Finset V}
  {w : V → R} {c₁ c₂ : κ}

omit [DecidableEq V] [IsOrderedAddMonoid R] in
/-- On a set `U ⊆ Vi` on which every class edge of the strip is an edge of the strip, `G` and the
strip have the same optimal value. -/
theorem alphaW_eq_of_composedOn {k : StripKind V} (hG : ComposedOn G Gi Vi k c₁ c₂)
    {U : Finset V} (hU : U ⊆ Vi)
    (h : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ p ∈ k.extCls c₁ c₂, ∀ q ∈ k.extCls c₁ c₂, p.2 = q.2 →
      u ∈ p.1 → v ∈ q.1 → Gi.Adj u v) :
    alphaW G w U = alphaW Gi w U := by
  refine alphaW_congr fun u hu v hv => ?_
  rw [hG u (hU hu) v (hU hv)]
  constructor
  · rintro ⟨huv, ha | ⟨p, hp, q, hq, hpq, hup, hvq⟩⟩
    · exact ha
    · exact h u hu v hv huv p hp q hq hpq hup hvq
  · intro ha
    exact ⟨ha.ne, Or.inl ha⟩

omit [IsOrderedAddMonoid R] in
/-- **Proposition 5.1 (ii)**, for one strip: `δ_i` is the maximum weight of a stable set of `G`
contained in `V(G_i) \ U_i`, and `δ_i + w*(g)` is the maximum weight of a stable set of `G`
contained in `V(G_i) \ U_i(g)`. Here `G` is any graph whose adjacency on `V(G_i)` is that of a
composition (`ComposedOn`), the extremities are cliques of the strip, and the replacement case is
the one determined by the classes. For a strip with two extremities in the same class, the second
equality uses that the two extremities are complete to each other in `G`. -/
theorem delta_localValue_eq (k : StripKind V) (hG : ComposedOn G Gi Vi k c₁ c₂)
    (hcons : k.ClassConsistent c₁ c₂)
    (hclique : ∀ A ∈ k.exts, ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Gi.Adj u v) :
    k.delta Gi Vi w = alphaW G w (Vi \ k.extUnion) ∧
      ∀ g : Fin k.gadgetCard, k.localValue Gi Vi w g = alphaW G w (Vi \ k.otherExt g) := by
  -- no class edge survives in `Vi \ U_i`
  have hdelta : k.delta Gi Vi w = alphaW G w (Vi \ k.extUnion) := by
    rw [alphaW_eq_of_composedOn hG sdiff_subset fun u hu _ _ _ p hp _ _ _ hup _ =>
      absurd (fst_subset_extUnion hp hup) (mem_sdiff.1 hu).2]
    cases k <;> rfl
  refine ⟨hdelta, ?_⟩
  cases k with
  | one A₁ =>
    intro g
    have hA : A₁ ∈ (StripKind.one A₁).exts := by simp [exts]
    rw [alphaW_eq_of_composedOn hG sdiff_subset fun u _ v _ huv p hp q hq _ hup hvq => by
      simp only [extCls, List.mem_singleton] at hp hq
      subst hp; subst hq
      exact hclique A₁ hA u hup v hvq huv]
    simp [localValue, otherExt]
  | diffClass A₁ A₂ =>
    intro g
    simp only [ClassConsistent] at hcons
    have hA : A₁ ∈ (StripKind.diffClass A₁ A₂).exts := by simp [exts]
    have hB : A₂ ∈ (StripKind.diffClass A₁ A₂).exts := by simp [exts]
    rw [alphaW_eq_of_composedOn hG sdiff_subset fun u _ v _ huv p hp q hq hpq hup hvq => by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact hclique A₁ hA u hup v hvq huv
      · exact absurd hpq hcons
      · exact absurd hpq.symm hcons
      · exact hclique A₂ hB u hup v hvq huv]
    fin_cases g <;> simp [localValue, otherExt]
  | sameClass A₁ A₂ =>
    intro g
    simp only [ClassConsistent] at hcons
    subst hcons
    have hA : A₁ ∈ (StripKind.sameClass A₁ A₂).exts := by simp [exts]
    have hB : A₂ ∈ (StripKind.sameClass A₁ A₂).exts := by simp [exts]
    have hp₁ : (A₁, c₁) ∈ (StripKind.sameClass A₁ A₂).extCls c₁ c₁ := by simp [extCls]
    have hp₂ : (A₂, c₁) ∈ (StripKind.sameClass A₁ A₂).extCls c₁ c₁ := by simp [extCls]
    -- on each of the three variants, `G` and the strip agree
    have hvar : ∀ X : Finset V, (X = A₁ ∨ X = A₂ ∨ X = A₁ ∆ A₂) →
        alphaW G w (Vi \ X) = alphaW Gi w (Vi \ X) := by
      intro X hX
      refine alphaW_eq_of_composedOn hG sdiff_subset fun u hu v hv huv p hp q hq _ hup hvq => ?_
      have hu' := (mem_sdiff.1 hu).2
      have hv' := (mem_sdiff.1 hv).2
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp only at hup hvq
      · exact hclique A₁ hA u hup v hvq huv
      · rcases hX with rfl | rfl | rfl
        · exact absurd hup hu'
        · exact absurd hvq hv'
        · have : u ∈ A₂ := by by_contra h; exact hu' (mem_symmDiff.2 (Or.inl ⟨hup, h⟩))
          exact hclique A₂ hB u this v hvq huv
      · rcases hX with rfl | rfl | rfl
        · exact absurd hvq hv'
        · exact absurd hup hu'
        · have : u ∈ A₁ := by by_contra h; exact hu' (mem_symmDiff.2 (Or.inr ⟨hup, h⟩))
          exact hclique A₁ hA u this v hvq huv
      · exact hclique A₂ hB u hup v hvq huv
    simp only [localValue, otherExt, sdiff_empty]
    rw [← hvar A₁ (Or.inl rfl), ← hvar A₂ (Or.inr (Or.inl rfl)), ← hvar _ (Or.inr (Or.inr rfl))]
    refine le_antisymm ?_ ?_
    · refine max_le (max_le (alphaW_mono sdiff_subset) (alphaW_mono sdiff_subset))
        (alphaW_mono sdiff_subset)
    · -- a stable set of `G` meets the clique `A₁ ∪ A₂` of `G` in at most one vertex
      refine alphaW_le_iff.2 fun S hSV hS => ?_
      have hadj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∈ A₁ ∪ A₂ → y ∈ A₁ ∪ A₂ → False := by
        intro x hx y hy hxy hxA hyA
        refine hS hx hy ((hG x (hSV hx) y (hSV hy)).2 ⟨hxy, Or.inr ?_⟩)
        rcases mem_union.1 hxA with hx' | hx' <;> rcases mem_union.1 hyA with hy' | hy'
        · exact ⟨_, hp₁, _, hp₁, rfl, hx', hy'⟩
        · exact ⟨_, hp₁, _, hp₂, rfl, hx', hy'⟩
        · exact ⟨_, hp₂, _, hp₁, rfl, hx', hy'⟩
        · exact ⟨_, hp₂, _, hp₂, rfl, hx', hy'⟩
      by_cases h₁ : ∃ x ∈ S, x ∈ A₁
      · obtain ⟨x, hxS, hxA⟩ := h₁
        by_cases hx₂ : x ∈ A₂
        · refine le_max_of_le_right (wt_le_alphaW (fun y hy => mem_sdiff.2 ⟨hSV hy, ?_⟩) hS)
          intro hyd
          have hxy : x ≠ y := by
            rintro rfl
            rcases mem_symmDiff.1 hyd with h | h
            · exact h.2 hx₂
            · exact h.2 hxA
          exact hadj x hxS y hy hxy (mem_union_left _ hxA)
            (by rcases mem_symmDiff.1 hyd with h | h
                · exact mem_union_left _ h.1
                · exact mem_union_right _ h.1)
        · refine le_max_of_le_left (le_max_of_le_right
            (wt_le_alphaW (fun y hy => mem_sdiff.2 ⟨hSV hy, fun hyA => ?_⟩) hS))
          have hxy : x ≠ y := by rintro rfl; exact hx₂ hyA
          exact hadj x hxS y hy hxy (mem_union_left _ hxA) (mem_union_right _ hyA)
      · push_neg at h₁
        exact le_max_of_le_left (le_max_of_le_left
          (wt_le_alphaW (fun y hy => mem_sdiff.2 ⟨hSV hy, h₁ y hy⟩) hS))

end StripKind

/-! ## Compositions of strips -/

/-- **A composition of strips** (FOS14, Definitions 2.2 and 2.3; Section 5.1 of the paper, first
paragraph): vertex-disjoint strips `strip i` covering `V`, each with one or two extremities, and a
partition of the multi-family of all extremities into classes, given by the class `cls₁ i` of the
extremity `A₁` and the class `cls₂ i` of the extremity `A₂` of strip `i` (`cls₂ i` is ignored when
the strip has one extremity). The extremities form a multi-family: `A₁ = A₂` is allowed. The
replacement case `(strip i).kind` must agree with the classes (`cls_consistent`). -/
structure StripComposition (V ι κ : Type*) where
  /-- The strips `(G_i, 𝒜_i)`. -/
  strip : ι → Strip V
  /-- The class of the extremity `A₁` of strip `i`. -/
  cls₁ : ι → κ
  /-- The class of the extremity `A₂` of strip `i` (ignored for a strip with one extremity). -/
  cls₂ : ι → κ
  /-- The strips are vertex-disjoint (FOS14, Definition 2.3). -/
  verts_disjoint : Pairwise fun i j => Disjoint (strip i).verts (strip j).verts
  /-- `V(G) = ⋃_j V(G_j)` (FOS14, Definition 2.3). Used by the running-time proofs (`k ≤ n`, `∑ nᵢ = n`). -/
  verts_cover : ∀ v : V, ∃ i, v ∈ (strip i).verts
  /-- Every extremity is contained in the vertex set of its strip (FOS14, Definition 2.2). -/
  ext_subset : ∀ i, ∀ A ∈ (strip i).kind.exts, A ⊆ (strip i).verts
  /-- Every extremity is non-empty (FOS14, Definition 2.2). Used by the running-time proofs. -/
  ext_nonempty : ∀ i, ∀ A ∈ (strip i).kind.exts, A.Nonempty
  /-- Every extremity is a clique of its strip (FOS14, Definition 2.2). Used to prove that the
  boundary variants are induced subgraphs of the composition (`StripComposition.variant_adj_iff`). -/
  ext_clique : ∀ i, ∀ A ∈ (strip i).kind.exts, ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (strip i).graph.Adj u v
  /-- The replacement case of each strip is the one determined by the classes of its extremities
  (FOS14, Section 2.1, cases (i)–(iii)). -/
  cls_consistent : ∀ i, (strip i).kind.ClassConsistent (cls₁ i) (cls₂ i)

namespace StripComposition

variable {ι κ : Type*} (C : StripComposition V ι κ)

/-- The extremities of strip `i`, each with its class. -/
def extCls (i : ι) : List (Finset V × κ) := (C.strip i).kind.extCls (C.cls₁ i) (C.cls₂ i)

/-- **The composition `G`** of the strips with respect to the partition of their extremities
(FOS14, Definition 2.3; Section 5.1, first paragraph): two distinct vertices are adjacent if and
only if they are adjacent in some strip containing both, or they belong to two extremities of the
same class (the two extremities may coincide, and may belong to the same strip). -/
def graph : SimpleGraph V where
  Adj u v := u ≠ v ∧
    ((∃ i, u ∈ (C.strip i).verts ∧ v ∈ (C.strip i).verts ∧ (C.strip i).graph.Adj u v) ∨
      ∃ i j, ∃ p ∈ C.extCls i, ∃ q ∈ C.extCls j, p.2 = q.2 ∧ u ∈ p.1 ∧ v ∈ q.1)
  symm u v := by
    rintro ⟨h, ⟨i, hu, hv, ha⟩ | ⟨i, j, p, hp, q, hq, hpq, hu, hv⟩⟩
    · exact ⟨h.symm, Or.inl ⟨i, hv, hu, ha.symm⟩⟩
    · exact ⟨h.symm, Or.inr ⟨j, i, q, hq, p, hp, hpq.symm, hv, hu⟩⟩
  loopless _ h := h.1 rfl

instance [Fintype ι] [DecidableEq κ] [∀ i, DecidableRel (C.strip i).graph.Adj] :
    DecidableRel C.graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    ((∃ i, u ∈ (C.strip i).verts ∧ v ∈ (C.strip i).verts ∧ (C.strip i).graph.Adj u v) ∨
      ∃ i j, ∃ p ∈ C.extCls i, ∃ q ∈ C.extCls j, p.2 = q.2 ∧ u ∈ p.1 ∧ v ∈ q.1)))

/-- The classes to which the replacement vertex `x` belongs (`StripKind.gadgetClasses`). -/
def gadgetClasses (x : ReplVertex C.strip) : List κ :=
  (C.strip x.1).kind.gadgetClasses (C.cls₁ x.1) (C.cls₂ x.1) x.2

/-- The root edge of `x` is incident to the private vertex of its gadget (`StripKind.AtPrivate`). -/
def AtPrivate (x : ReplVertex C.strip) : Prop := (C.strip x.1).kind.AtPrivate x.2

instance (x : ReplVertex C.strip) : Decidable (C.AtPrivate x) :=
  StripKind.instDecidableAtPrivate _ _

/-- **The replacement graph `G*`** (Section 5.1 and Proposition 5.1 (i)): the vertices that belong
to a class are pairwise adjacent, and each gadget `K_3` contributes the further clique
`{g^i_1, g^i_2}`. Two distinct replacement vertices are adjacent if and only if they belong to a
common class, or they belong to the same gadget and both are incident to its private vertex (for a
gadget `K_3` these are `g_1` and `g_2`; a gadget `K_1` has a single vertex). The description of
Proposition 5.1 (i) and of FOS14, Section 2.1 (two distinct replacement vertices are adjacent if
and only if they lie in the same gadget or belong to a common class) is `replGraph_adj_iff_fos14`. -/
def replGraph : SimpleGraph (ReplVertex C.strip) where
  Adj x y := x ≠ y ∧ ((∃ c ∈ C.gadgetClasses x, c ∈ C.gadgetClasses y) ∨
    (x.1 = y.1 ∧ C.AtPrivate x ∧ C.AtPrivate y))
  symm x y := by
    rintro ⟨h, ⟨c, hx, hy⟩ | ⟨h1, hx, hy⟩⟩
    · exact ⟨h.symm, Or.inl ⟨c, hy, hx⟩⟩
    · exact ⟨h.symm, Or.inr ⟨h1.symm, hy, hx⟩⟩
  loopless _ h := h.1 rfl

instance [DecidableEq ι] [DecidableEq κ] : DecidableRel C.replGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((∃ c ∈ C.gadgetClasses x, c ∈ C.gadgetClasses y) ∨
    (x.1 = y.1 ∧ C.AtPrivate x ∧ C.AtPrivate y))))

/-- **The root multigraph `H`** (Section 5.1, paragraph after Proposition 5.1): one vertex
`Sum.inl c` for each class `c` and one private vertex `Sum.inr i` for each gadget; a replacement
vertex that belongs to two classes (`g_3` of a gadget `K_3`) is an edge joining the vertices of
these classes, and a replacement vertex that belongs to one class is an edge joining the vertex of
this class to the private vertex of its gadget. Hence the root edges of a gadget `K_3` form a
triangle on the vertices of its two classes and on its private vertex. The edges of `H` are the
replacement vertices. -/
def root : Multigraph (κ ⊕ ι) (ReplVertex C.strip) where
  src x := (C.strip x.1).kind.rootSrc (C.cls₁ x.1) (C.cls₂ x.1) x.1 x.2
  tgt x := (C.strip x.1).kind.rootTgt (C.cls₁ x.1) (C.cls₂ x.1) x.1 x.2
  src_ne_tgt x := StripKind.rootSrc_ne_rootTgt x.1 (C.cls_consistent x.1) x.2

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq V] in
theorem inl_mem_ends_iff (x : ReplVertex C.strip) (c : κ) :
    Sum.inl c ∈ C.root.ends x ↔ c ∈ C.gadgetClasses x := by
  simp only [Multigraph.ends, mem_insert, mem_singleton]
  exact StripKind.inl_mem_root_iff x.1 c _ x.2

omit [DecidableEq V] in
theorem inr_mem_ends_iff (x : ReplVertex C.strip) (j : ι) :
    Sum.inr j ∈ C.root.ends x ↔ j = x.1 ∧ C.AtPrivate x := by
  simp only [Multigraph.ends, mem_insert, mem_singleton]
  exact StripKind.inr_mem_root_iff x.1 j _ x.2

omit [DecidableEq V] in
/-- Two root edges share an endpoint if and only if they belong to a common class or to
the same gadget and are both incident to its private vertex. -/
theorem not_disjoint_ends_iff (x y : ReplVertex C.strip) :
    ¬ Disjoint (C.root.ends x) (C.root.ends y) ↔
      (∃ c ∈ C.gadgetClasses x, c ∈ C.gadgetClasses y) ∨
        (x.1 = y.1 ∧ C.AtPrivate x ∧ C.AtPrivate y) := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨z | j, hx, hy⟩
    · exact Or.inl ⟨z, (C.inl_mem_ends_iff x z).1 hx, (C.inl_mem_ends_iff y z).1 hy⟩
    · obtain ⟨h1, hx'⟩ := (C.inr_mem_ends_iff x j).1 hx
      obtain ⟨h2, hy'⟩ := (C.inr_mem_ends_iff y j).1 hy
      exact Or.inr ⟨h1.symm.trans h2, hx', hy'⟩
  · rintro (⟨c, hx, hy⟩ | ⟨h, hx, hy⟩)
    · exact ⟨_, (C.inl_mem_ends_iff x c).2 hx, (C.inl_mem_ends_iff y c).2 hy⟩
    · exact ⟨Sum.inr x.1, (C.inr_mem_ends_iff x _).2 ⟨rfl, hx⟩,
        (C.inr_mem_ends_iff y _).2 ⟨h, hy⟩⟩

omit [DecidableEq V] in
/-- **`G*` is the line graph of `H`** (FOS14, Corollary 2.9; Proposition 14 (iv) until version 22: version 23 builds directly `H⁺`, which is `H` without its edges of weight zero, in Section 5.1), proved from the
construction. -/
theorem replGraph_eq_lineGraph : C.replGraph = C.root.lineGraph := by
  ext x y
  simp only [replGraph, Multigraph.lineGraph, C.not_disjoint_ends_iff]

omit [DecidableEq V] in
/-- **`G*` is the line graph of `H`**, as the hypothesis `IsLineGraphRoot` of Corollary 5.1, with
the identity as the bijection between replacement vertices and root edges. -/
theorem isLineGraphRoot : IsLineGraphRoot C.replGraph C.root (Equiv.refl _) :=
  ⟨fun x y => by rw [C.replGraph_eq_lineGraph]; rfl⟩

omit [DecidableEq V] [DecidableEq ι] [DecidableEq κ] in
/-- Two distinct vertices of the same gadget are adjacent in `G*`. -/
theorem replGraph_adj_of_fst_eq {x y : ReplVertex C.strip} (hne : x ≠ y) (h : x.1 = y.1) :
    C.replGraph.Adj x y := by
  obtain ⟨i, g⟩ := x
  obtain ⟨j, g'⟩ := y
  simp only at h
  subst h
  have hg : g ≠ g' := fun h => hne (h ▸ rfl)
  refine ⟨hne, ?_⟩
  clear hne
  simp only [gadgetClasses, AtPrivate]
  generalize (C.strip i).kind = k at g g' hg
  generalize C.cls₁ i = c₁
  generalize C.cls₂ i = c₂
  cases k with
  | one _ => exact absurd (Subsingleton.elim (α := Fin 1) g g') hg
  | sameClass _ _ => exact absurd (Subsingleton.elim (α := Fin 1) g g') hg
  | diffClass _ _ =>
      fin_cases g <;> fin_cases g' <;>
        simp_all [StripKind.gadgetClasses, StripKind.AtPrivate]

omit [DecidableEq V] [DecidableEq ι] [DecidableEq κ] in
/-- **Every gadget is a clique of `G*`** (Proposition 5.1 (i); FOS14, Section 2.1), proved from the
construction: this is the field `gadget_clique` of `FOS14Replacement`. -/
theorem gadget_clique (i : ι) (g g' : Fin (C.strip i).kind.gadgetCard) (h : g ≠ g') :
    C.replGraph.Adj ⟨i, g⟩ ⟨i, g'⟩ :=
  C.replGraph_adj_of_fst_eq (fun he => h (by simpa using he)) rfl

omit [DecidableEq V] [DecidableEq ι] [DecidableEq κ] in
/-- **Adjacency in `G*`** (Proposition 5.1 (i), last clause; FOS14, Section 2.1: `G*` is the
composition of the gadgets): two distinct replacement vertices are adjacent if and only if they
lie in the same gadget (a complete graph `K_1` or `K_3`) or belong to a common class. -/
theorem replGraph_adj_iff_fos14 (x y : ReplVertex C.strip) :
    C.replGraph.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ ∃ c ∈ C.gadgetClasses x, c ∈ C.gadgetClasses y) := by
  constructor
  · rintro ⟨hne, h | ⟨h, -, -⟩⟩
    · exact ⟨hne, Or.inr h⟩
    · exact ⟨hne, Or.inl h⟩
  · rintro ⟨hne, h | h⟩
    · exact C.replGraph_adj_of_fst_eq hne h
    · exact ⟨hne, Or.inl h⟩

omit [DecidableEq V] [DecidableEq ι] [DecidableEq κ] in
theorem eq_of_mem_verts {v : V} {i j : ι} (hi : v ∈ (C.strip i).verts)
    (hj : v ∈ (C.strip j).verts) : i = j := by
  by_contra h
  exact Finset.disjoint_left.1 (C.verts_disjoint h) hi hj

omit [DecidableEq V] [DecidableEq ι] [DecidableEq κ] in
/-- The adjacency of the composition on the vertex set of one strip. -/
theorem composedOn (i : ι) :
    StripKind.ComposedOn C.graph (C.strip i).graph (C.strip i).verts (C.strip i).kind
      (C.cls₁ i) (C.cls₂ i) := by
  intro u hu v hv
  constructor
  · rintro ⟨huv, ⟨j, huj, hvj, ha⟩ | ⟨j, j', p, hp, q, hq, hpq, hup, hvq⟩⟩
    · obtain rfl := C.eq_of_mem_verts hu huj
      exact ⟨huv, Or.inl ha⟩
    · obtain rfl := C.eq_of_mem_verts hu
        (C.ext_subset j _ (StripKind.fst_mem_exts_of_mem_extCls hp) hup)
      obtain rfl := C.eq_of_mem_verts hv
        (C.ext_subset j' _ (StripKind.fst_mem_exts_of_mem_extCls hq) hvq)
      exact ⟨huv, Or.inr ⟨p, hp, q, hq, hpq, hup, hvq⟩⟩
  · rintro ⟨huv, ha | ⟨p, hp, q, hq, hpq, hup, hvq⟩⟩
    · exact ⟨huv, Or.inl ⟨i, hu, hv, ha⟩⟩
    · exact ⟨huv, Or.inr ⟨i, i, p, hp, q, hq, hpq, hup, hvq⟩⟩

/-! ## Stable sets of `G⁺` have at most `α(G)` vertices -/

variable [Fintype V] [Fintype ι] [∀ i, DecidableRel (C.strip i).graph.Adj] (w : V → R)

omit [Fintype V] [DecidableEq ι] [IsOrderedAddMonoid R] in
/-- **Proposition 5.1 (ii)** (`it:weights`), for every composition of strips: for every strip `G_i`
and every replacement vertex `g` of its gadget, `δ_i` is the maximum weight of a stable set of `G`
contained in `V(G_i) \ U_i`, and `δ_i + w*(g)` is the maximum weight of a stable set of `G`
contained in `V(G_i) \ U_i(g)`. -/
theorem prop5_1_ii (i : ι) (g : Fin (C.strip i).kind.gadgetCard) :
    (C.strip i).delta w = alphaW C.graph w ((C.strip i).verts \ (C.strip i).kind.extUnion) ∧
      (C.strip i).delta w + (C.strip i).wstar w g =
        alphaW C.graph w ((C.strip i).verts \ (C.strip i).kind.otherExt g) := by
  have h := StripKind.delta_localValue_eq (w := w) (C.strip i).kind (C.composedOn i)
    (C.cls_consistent i) (C.ext_clique i)
  exact ⟨h.1, ((C.strip i).delta_add_wstar w g).trans (h.2 g)⟩

omit [DecidableEq ι] in
/-- **Every stable set of `G⁺` has at most `α(G)` vertices** (Corollary 5.1 of the paper, in the
form of its stable sets). Let `S⁺` be any stable set of the replacement graph `G*` all of whose
vertices have positive replacement weight `w*`. Then `|S⁺| ≤ α(G)`.

No optimality of `S⁺`, no reconstruction (FOS14, Lemma 2.8) and no composition identity is used.
The proof is that of the paper: for every `g ∈ S⁺` of strip `i`, `w*(g) > 0` and Proposition 5.1 (ii)
(`prop5_1_ii`) give `α_w(G[V(G_i) \ U_i]) < α_w(G[V(G_i) \ U_i(g)])`, so `U_i \ U_i(g)` contains a
vertex `v_g` of `G_i` (`exists_mem_not_mem_of_alphaW_lt`); every extremity containing `v_g` lies in a
class to which `g` belongs (`StripKind.mem_gadgetClasses_of_not_mem_otherExt`, the two cases of the
definition of `U_i(g)`). Gadgets are cliques of `G*`, so `S⁺` has at most one vertex per strip and
`g ↦ v_g` is injective. If `v_g` and `v_{g'}` were adjacent in `G`, they would lie in extremities
of a common class (they lie in different strips), so `g` and `g'` would be adjacent in `G*`. Hence
`{v_g}` is a stable set of `G` with `|S⁺|` vertices. -/
theorem card_le_alpha_of_isStable {S : Finset (ReplVertex C.strip)} (hS : IsStable C.replGraph S)
    (hpos : ∀ x ∈ S, 0 < wstarFn C.strip w x) : S.card ≤ alpha C.graph := by
  have hw : ∀ x ∈ S, ∃ v ∈ (C.strip x.1).verts,
      v ∈ (C.strip x.1).kind.extUnion \ (C.strip x.1).kind.otherExt x.2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := C.prop5_1_ii w x.1 x.2
    have hlt : alphaW C.graph w ((C.strip x.1).verts \ (C.strip x.1).kind.extUnion) <
        alphaW C.graph w ((C.strip x.1).verts \ (C.strip x.1).kind.otherExt x.2) := by
      rw [← h1, ← h2]
      exact lt_add_of_pos_right _ (hpos x hx)
    obtain ⟨v, hv, hv'⟩ := exists_mem_not_mem_of_alphaW_lt hlt
    exact ⟨v, (mem_sdiff.1 hv).1, mem_sdiff.2 ⟨by_contra fun h => hv' (mem_sdiff.2
      ⟨(mem_sdiff.1 hv).1, h⟩), (mem_sdiff.1 hv).2⟩⟩
  choose f hfV hfW using hw
  set F : {x // x ∈ S} → V := fun x => f x.1 x.2 with hF
  -- vertices of `S⁺` in the same strip coincide
  have hfst : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y := by
    intro x hx y hy h
    by_contra hne
    exact hS hx hy (C.replGraph_adj_of_fst_eq hne h)
  -- the class of an extremity containing `v_x` is a class to which `x` belongs
  have hcls : ∀ (x : {x // x ∈ S}) (i : ι) (p : Finset V × κ), p ∈ C.extCls i → F x ∈ p.1 →
      p.2 ∈ C.gadgetClasses x.1 := by
    rintro ⟨x, hx⟩ i p hp hvp
    have hi : i = x.1 := C.eq_of_mem_verts
      (C.ext_subset i p.1 (StripKind.fst_mem_exts_of_mem_extCls hp) hvp) (hfV x hx)
    subst hi
    exact StripKind.mem_gadgetClasses_of_not_mem_otherExt (C.cls_consistent _)
      (mem_sdiff.1 (hfW x hx)).2 p hp hvp
  have hinj : Function.Injective F := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : f x hx = f y hy := hxy
    have h : x.1 = y.1 := C.eq_of_mem_verts (hfV x hx) (hxy' ▸ hfV y hy)
    exact Subtype.ext (hfst x hx y hy h)
  have hstab : IsStable C.graph (S.attach.image F) := by
    intro u hu v hv huv
    obtain ⟨x, -, rfl⟩ := mem_image.1 hu
    obtain ⟨y, -, rfl⟩ := mem_image.1 hv
    obtain ⟨hne, ⟨i, hxi, hyi, -⟩ | ⟨i, j, p, hp, q, hq, hpq, hxp, hyq⟩⟩ := huv
    · have h1 : x.1.1 = i := C.eq_of_mem_verts (hfV x.1 x.2) hxi
      have h2 : y.1.1 = i := C.eq_of_mem_verts (hfV y.1 y.2) hyi
      exact hne (congrArg F (Subtype.ext (hfst _ x.2 _ y.2 (h1.trans h2.symm))))
    · have hxy : x.1 ≠ y.1 := fun h => hne (congrArg F (Subtype.ext h))
      exact hS x.2 y.2 ⟨hxy, Or.inl ⟨p.2, hcls x i p hp hxp, hpq ▸ hcls y j q hq hyq⟩⟩
  calc S.card = S.attach.card := (card_attach).symm
    _ = (S.attach.image F).card := (card_image_of_injective _ hinj).symm
    _ ≤ alpha C.graph := card_le_alpha C.graph hstab

omit [DecidableEq ι] in
/-- **Every stable set of `G⁺` has at most `α(G)` vertices**, with `G⁺` the subgraph of `G*`
induced by `posVerts`, the replacement vertices of nonzero weight (Corollary 5.1 of the paper; no
optimality is required). -/
theorem card_le_alpha_of_isStable_posVerts {S : Finset (ReplVertex C.strip)}
    (hS : IsStable C.replGraph S) (hSpos : S ⊆ posVerts C.strip w) : S.card ≤ alpha C.graph :=
  C.card_le_alpha_of_isStable w hS fun _ hx => (mem_posVerts_iff C.strip w).1 (hSpos hx)

/-- **Every matching of `H⁺` has at most `α(G)` edges** (Corollary 5.1 of the paper; the matching
need not have maximum weight): every matching of the root
multigraph `H` all of whose edges have nonzero weight has at most `α(G)` edges. -/
theorem card_le_alpha_of_isMatching {M : Finset (ReplVertex C.strip)} (hM : C.root.IsMatching M)
    (hMpos : M ⊆ posEdges C.strip w (Equiv.refl _)) : M.card ≤ alpha C.graph := by
  refine C.card_le_alpha_of_isStable_posVerts w ?_ hMpos
  rw [C.replGraph_eq_lineGraph, Multigraph.isStable_lineGraph_iff]
  exact hM

/-- **The edges of nonzero weight of any matching of `H`** are at most `α(G)` (Corollary 5.1 of
the paper: the matching need not have maximum weight). -/
theorem card_filter_le_alpha_of_isMatching {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMatching M) :
    (M.filter fun e => rootWeight C.strip w (Equiv.refl _) e ≠ 0).card ≤ alpha C.graph := by
  refine C.card_le_alpha_of_isMatching w
    (fun e he f hf hef => hM (mem_of_mem_filter e he) (mem_of_mem_filter f hf) hef) ?_
  exact filter_subset_filter _ (subset_univ _)

/-- **Corollary 5.1** (cor:matching-cardinality) for the constructed composition `G`, replacement
graph `G*` and root multigraph `H`, without any external hypothesis: every maximum-weight matching
of the positive root `H⁺` has at most `α(G)` edges. -/
theorem cor5_1_matching_cardinality {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMaxWeightMatchingOn (rootWeight C.strip w (Equiv.refl _))
      (posEdges C.strip w (Equiv.refl _)) M) :
    M.card ≤ alpha C.graph :=
  C.card_le_alpha_of_isMatching w hM.2.1 hM.1

/-- **Corollary 5.1, for the maximum-weight matchings of `H`** (cor:matching-cardinality; the clause on `H` until version 22, a Lean extra since version 23), for the
constructed `G`, `G*`, `H`, without any external hypothesis: discarding the edges of weight zero
of a maximum-weight matching of `H` leaves at most `α(G)` edges. -/
theorem cor5_1_filter_of_isMaxWeightMatching {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMaxWeightMatchingOn (rootWeight C.strip w (Equiv.refl _)) univ M) :
    (M.filter fun e => rootWeight C.strip w (Equiv.refl _) e ≠ 0).card ≤ alpha C.graph :=
  C.card_filter_le_alpha_of_isMatching w hM.2.1

/-! ## The remark on `G⁺` (former Lemma 16) for the constructed `G*`, and the former Lemma 16 (ii) -/

omit [Fintype V] [IsOrderedAddMonoid R] in
/-- **The remark on `G⁺` of Section 5.1** (Lemma 16, `lem:positive-charge`, until version 22) for the constructed replacement graph `G*`, without any
hypothesis: `G⁺` has the same maximum weight of a stable set as `G*`, and every maximum-weight
stable set of `G⁺` is a maximum-weight stable set of `G*`. -/
theorem lemma16 :
    alphaW C.replGraph (wstarFn C.strip w) (posVerts C.strip w) =
        alphaW C.replGraph (wstarFn C.strip w) univ ∧
      ∀ Splus, IsMWSSOn C.replGraph (wstarFn C.strip w) (posVerts C.strip w) Splus →
        IsMWSS C.replGraph (wstarFn C.strip w) Splus :=
  MwssClawFree.lemma16 C.strip w C.replGraph

omit [Fintype V] [Fintype ι] [DecidableEq ι] [DecidableEq κ] [IsOrderedAddMonoid R] in
/-- For the constructed composition `G` and replacement graph `G*`, the interface
`FOS14Replacement` reduces to its field `reconstruction` (FOS14, Lemma 2.8; the
algorithm uses `StripComposition.recon_isMWSS` instead): the field `verts_disjoint` is the disjointness condition of the definition of
`StripComposition`, and `gadget_clique` is the theorem `gadget_clique`. -/
theorem fos14Replacement
    (hrec : ∀ Sstar, IsMWSS C.replGraph (wstarFn C.strip w) Sstar →
      ∃ S, IsReconstruction C.strip w C.graph Sstar S) :
    FOS14Replacement C.strip w C.graph C.replGraph where
  verts_disjoint := C.verts_disjoint
  gadget_clique := C.gadget_clique
  reconstruction := hrec

/-- **Lean extra: Lemma 16 with the former item (ii)** (the statement of the paper until version 21
of 15 December 2026) for the constructed `G` and `G*`, conditional only on the reconstruction of
FOS14, Lemma 2.8 (which provides that `S` is a maximum-weight stable set of `G`). For the
reconstruction used by the algorithm it is proved without hypothesis
(`StripComposition.recon_card_bound`); the bound `|S⁺| ≤ α(G)` alone is Corollary 5.1,
`card_le_alpha_of_isStable`. -/
theorem reconstruction_card_bound
    (hrec : ∀ Sstar, IsMWSS C.replGraph (wstarFn C.strip w) Sstar →
      ∃ S, IsReconstruction C.strip w C.graph Sstar S) :
    alphaW C.replGraph (wstarFn C.strip w) (posVerts C.strip w) =
        alphaW C.replGraph (wstarFn C.strip w) univ ∧
      ∀ Splus, IsMWSSOn C.replGraph (wstarFn C.strip w) (posVerts C.strip w) Splus →
        ∃ S, IsReconstruction C.strip w C.graph Splus S ∧ IsMWSS C.graph w S ∧
          Splus.card ≤ S.card ∧ S.card ≤ alpha C.graph :=
  MwssClawFree.reconstruction_card_bound (C.fos14Replacement w hrec)

end StripComposition

/-! ## Example: the instance of `Cor5_1Example` as a constructed composition

The two strips of `Cor5_1Example`: strip `0` is the single vertex `v = 1` whose extremity `{v}` is
listed twice, in the classes `P = 0` and `P' = 1` (case (iii)); strip `1` is the single vertex
`u = 0` with extremity `{u}` in the class `P'` (case (i)). The constructed composition is the edge
`uv`, so `α(G) = 1`. The strong bound applies to it, and the root multigraph constructed here still
has a maximum-weight matching with two edges, one of weight zero: the discarding of the edges of
weight zero in Corollary 5.1 cannot be dropped, also for the constructed `H`. -/

namespace CompositionExample

/-- The composition of the two strips of `Cor5_1Example`, with classes `P = 0`, `P' = 1`. -/
def C : StripComposition (Fin 2) (Fin 2) (Fin 2) where
  strip := Cor5_1Example.strips
  cls₁ := ![0, 1]
  cls₂ := ![1, 1]
  verts_disjoint := by unfold Pairwise; decide
  verts_cover := by decide
  ext_subset := by decide
  ext_nonempty := by decide
  ext_clique := by decide
  cls_consistent := by
    intro i; fin_cases i <;> simp [Cor5_1Example.strips, StripKind.ClassConsistent]

instance : ∀ i, DecidableRel (C.strip i).graph.Adj := inferInstanceAs
  (∀ i, DecidableRel (Cor5_1Example.strips i).graph.Adj)

/-- The constructed composition is the edge `uv`, the graph `G` of `Cor5_1Example`. -/
theorem graph_eq : C.graph = Cor5_1Example.G := by
  ext u v; revert u v; decide

/-- `α(G) = 1`. -/
theorem alpha_eq : alpha C.graph = 1 := by decide

/-- The maximum-weight matching `{g_1, g} = {Px, P'y}` of the constructed root `H`: it has two
edges, more than `α(G) = 1`; its edge `g_1` has weight zero. -/
theorem maxWeightMatching_exceeds_alpha :
    C.root.IsMaxWeightMatchingOn (rootWeight C.strip Cor5_1Example.w (Equiv.refl _)) univ
      {⟨0, (0 : Fin 3)⟩, ⟨1, (0 : Fin 1)⟩} ∧
    alpha C.graph < ({⟨0, (0 : Fin 3)⟩, ⟨1, (0 : Fin 1)⟩} : Finset (ReplVertex C.strip)).card := by
  unfold Multigraph.IsMaxWeightMatchingOn Multigraph.IsMatching
  refine ⟨⟨subset_univ _, ?_, ?_⟩, ?_⟩
  · decide
  · decide
  · decide

end CompositionExample

end MwssClawFree
