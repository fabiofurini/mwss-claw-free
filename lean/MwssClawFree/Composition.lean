import MwssClawFree.Recombination

/-!
# The composition of strips, the replacement graph and the root multigraph, constructed

Paper objects covered (Section 5.1, `sec:fos`, and Section 5.2, `sec:charging`):

* the composition `G` of a family of vertex-disjoint strips with respect to a partition of their
  extremities (FOS14, Definitions 2.2 and 2.3, recalled in the first paragraph of Section 5.1):
  `StripComposition` and `StripComposition.graph`;
* the replacement graph `G*` (Section 5.1, paragraph after Figure `fig:rc-cases`: "the vertices of
  each class are pairwise adjacent, and each gadget `K_3` contributes the further clique
  `{g^i_1, g^i_2}`"): `StripComposition.replGraph`;
* the root multigraph `H` (same paragraph: one vertex for each class and one private vertex for
  each gadget; a gadget `K_1` is a pendant edge at the vertex of its class; a gadget `K_3` is a
  triangle on the vertices of its two classes and its private vertex, `g^i_3` being the edge that
  joins the two classes): `StripComposition.root`;
* Proposition 14 (v) (every gadget is a clique of `G*`): `StripComposition.gadget_clique`, and
  Proposition 14 (iv) (`G*` is the line graph of `H`): `StripComposition.isLineGraphRoot`, both
  proved from the construction;
* **Corollary 17** (`cor:matching-cardinality`): every stable set of `G*` made of
  replacement vertices of positive weight, that is, every stable set of `G⁺` and not only the
  maximum-weight ones, has at most `α(G)` vertices
  (`StripComposition.card_le_alpha_of_isStable`); equivalently, every matching of `H⁺` has at most
  `α(G)` edges (`StripComposition.card_le_alpha_of_isMatching`). The proof uses neither the
  optimality of the stable set nor the reconstruction of FOS14, Lemma 2.8;
* the clause "in particular" of Corollary 17, for the maximum-weight matchings of `H⁺` and of `H`
  after their edges of weight zero are discarded, without any external hypothesis (`StripComposition.cor17_matching_cardinality`,
  `StripComposition.cor17_filter_of_isMaxWeightMatching`);
* the connection with `MwssClawFree.Recombination`: the constructed `(G, G*)` satisfies the fields
  `verts_disjoint` (a condition of the definition of `StripComposition`) and `gadget_clique` (a
  theorem) of `FOS14Replacement`, so that only the field
  `reconstruction` (FOS14, Lemma 2.8) remains a hypothesis of Lemma 16 in this file
  (`StripComposition.fos14Replacement`, `StripComposition.lemma16`). The algorithm does not need
  it: the reconstruction is proved in `MwssClawFree.Cost.Reconstruction`
  (`StripComposition.recon_isMWSS`).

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
weights are `wstarFn` (the formulas of FOS14, Section 2.1). A replacement vertex *occupies* the
classes of the extremities of its gadget that contain it (FOS14, Section 2.1, the partitions `P'`):
`g_1` of a gadget `K_1` occupies the class of `A₁` (in case (ii) this is also the class of `A₂`);
in a gadget `K_3`, `g_1` occupies the class of `A₁`, `g_2` that of `A₂`, and `g_3` both. The root
multigraph `H` has vertex type `κ ⊕ ι`: `Sum.inl c` is the vertex of the class `c`, `Sum.inr i` the
private vertex of the gadget of strip `i`; its edges are the replacement vertices, the bijection
`φ` of `IsLineGraphRoot` being the identity.
-/

namespace MwssClawFree

open Finset

variable {V : Type*} [DecidableEq V]
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [DecidableEq V] [IsOrderedAddMonoid R] in
/-- If `α_w(G[U]) < α_w(G[U'])`, then `U'` is not contained in `U`. -/
theorem exists_mem_not_mem_of_alphaW_lt {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → R}
    {U U' : Finset V} (h : alphaW G w U < alphaW G w U') : ∃ v ∈ U', v ∉ U := by
  by_contra hc
  push_neg at hc
  exact absurd h (not_lt.2 (alphaW_mono hc))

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

/-- The classes occupied by the replacement vertex `g` (FOS14, Section 2.1, the partition `P'`):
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

/-- One endpoint of the root edge of `g` (Section 5.1, after Figure `fig:rc-cases`): the class of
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
/-- The class vertex `c` is an endpoint of the root edge of `g` if and only if `g` occupies `c`. -/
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

/-- The set in which the vertex `v_g` of the proof of `StripComposition.card_le_alpha_of_isStable`
is chosen: `A₁` in case (i), `A₁ ∪ A₂` in case (ii), and `A₁ \ A₂`, `A₂ \ A₁`, `A₁ ∪ A₂` for `g_1`,
`g_2`, `g_3` in case (iii). -/
def witness : (k : StripKind V) → Fin k.gadgetCard → Finset V
  | .one A₁, _ => A₁
  | .sameClass A₁ A₂, _ => A₁ ∪ A₂
  | .diffClass A₁ A₂, g => ![A₁ \ A₂, A₂ \ A₁, A₁ ∪ A₂] g

omit [IsOrderedAddMonoid R] in
/-- **A vertex of positive replacement weight has a witness in its strip.** If `w*(g) > 0`, that
is, `δ_i < δ_i + w*(g)`, then the strip has a vertex in `witness g`. For instance, for `g_1` in
case (iii), `α_w(G_i \ A₂) > α_w(G_i \ (A₁ ∪ A₂))` forces `V(G_i) ∩ (A₁ \ A₂) ≠ ∅`. -/
theorem exists_mem_witness (Gi : SimpleGraph V) [DecidableRel Gi.Adj] (Vi : Finset V)
    (w : V → R) : ∀ (k : StripKind V) (g : Fin k.gadgetCard),
      k.delta Gi Vi w < k.localValue Gi Vi w g → ∃ v ∈ Vi, v ∈ k.witness g
  | .one A₁, _, h => by
      simp only [delta, localValue] at h
      obtain ⟨v, hv, hv'⟩ := exists_mem_not_mem_of_alphaW_lt h
      exact ⟨v, hv, by simpa [witness, mem_sdiff, hv] using hv'⟩
  | .sameClass A₁ A₂, _, h => by
      simp only [delta, localValue, lt_max_iff] at h
      rcases h with (h | h) | h <;>
      · obtain ⟨v, hv, hv'⟩ := exists_mem_not_mem_of_alphaW_lt h
        simp only [mem_sdiff, mem_union] at hv hv'
        exact ⟨v, hv.1, by simp only [witness, mem_union]; tauto⟩
  | .diffClass A₁ A₂, g, h => by
      fin_cases g <;> simp only [delta, localValue] at h <;>
      · obtain ⟨v, hv, hv'⟩ := exists_mem_not_mem_of_alphaW_lt h
        simp only [mem_sdiff, mem_union] at hv hv'
        have hvV : v ∈ Vi := by tauto
        refine ⟨v, hvV, ?_⟩
        simp [witness]
        tauto

/-- **Every extremity containing a witness lies in a class occupied by `g`.** -/
theorem mem_gadgetClasses_of_mem_witness {c₁ c₂ : κ} :
    ∀ {k : StripKind V}, k.ClassConsistent c₁ c₂ → ∀ {g : Fin k.gadgetCard} {v : V},
      v ∈ k.witness g → ∀ p ∈ k.extCls c₁ c₂, v ∈ p.1 → p.2 ∈ k.gadgetClasses c₁ c₂ g
  | .one _, _, _, _, _, p, hp, _ => by
      simp only [extCls, List.mem_singleton] at hp; subst hp; simp [gadgetClasses]
  | .sameClass _ _, h, _, _, _, p, hp, _ => by
      simp only [ClassConsistent] at h
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [gadgetClasses, h]
  | .diffClass _ _, _, g, _, hv, p, hp, hvp => by
      simp only [extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases g <;> simp_all [witness, gadgetClasses]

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

/-- The classes occupied by the replacement vertex `x` (`StripKind.gadgetClasses`). -/
def gadgetClasses (x : ReplVertex C.strip) : List κ :=
  (C.strip x.1).kind.gadgetClasses (C.cls₁ x.1) (C.cls₂ x.1) x.2

/-- The root edge of `x` is incident to the private vertex of its gadget (`StripKind.AtPrivate`). -/
def AtPrivate (x : ReplVertex C.strip) : Prop := (C.strip x.1).kind.AtPrivate x.2

instance (x : ReplVertex C.strip) : Decidable (C.AtPrivate x) :=
  StripKind.instDecidableAtPrivate _ _

/-- **The replacement graph `G*`** (Section 5.1, paragraph after Figure `fig:rc-cases`): the
vertices of each class are pairwise adjacent, and each gadget `K_3` contributes the further clique
`{g^i_1, g^i_2}`. Two distinct replacement vertices are adjacent if and only if they occupy a
common class, or they belong to the same gadget and both are incident to its private vertex (for a
gadget `K_3` these are `g_1` and `g_2`; a gadget `K_1` has a single vertex). The equivalent
description of FOS14, Section 2.1 (`G*` is the composition of the gadgets, which are complete
graphs) is `replGraph_adj_iff_fos14`. -/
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

/-- **The root multigraph `H`** (Section 5.1, paragraph after Figure `fig:rc-cases`): one vertex
`Sum.inl c` for each class `c` and one private vertex `Sum.inr i` for each gadget; the root edge of
the vertex `g_1` of a gadget `K_1` is a pendant edge at the vertex of its class; the root edges of a
gadget `K_3` form a triangle on the vertices of its two classes and on its private vertex, `g_3`
being the edge that joins the two classes. The edges of `H` are the replacement vertices. -/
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
/-- Two root edges share an endpoint if and only if they occupy a common class or they belong to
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
/-- **`G*` is the line graph of `H`** (Proposition 14 (iv); FOS14, Corollary 2.9), proved from the
construction. -/
theorem replGraph_eq_lineGraph : C.replGraph = C.root.lineGraph := by
  ext x y
  simp only [replGraph, Multigraph.lineGraph, C.not_disjoint_ends_iff]

omit [DecidableEq V] in
/-- **`G*` is the line graph of `H`**, as the hypothesis `IsLineGraphRoot` of Corollary 17, with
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
/-- **Every gadget is a clique of `G*`** (Proposition 14 (v); FOS14, Section 2.1), proved from the
construction: this is the field `gadget_clique` of `FOS14Replacement`. -/
theorem gadget_clique (i : ι) (g g' : Fin (C.strip i).kind.gadgetCard) (h : g ≠ g') :
    C.replGraph.Adj ⟨i, g⟩ ⟨i, g'⟩ :=
  C.replGraph_adj_of_fst_eq (fun he => h (by simpa using he)) rfl

omit [DecidableEq V] [DecidableEq ι] [DecidableEq κ] in
/-- **`G*` is the composition of the gadgets** (FOS14, Section 2.1): two distinct replacement
vertices are adjacent if and only if they belong to the same gadget (a complete graph `K_1` or
`K_3`) or occupy a common class. This is equivalent to the description of the paper used to
define `replGraph`. -/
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

/-! ## Stable sets of `G⁺` have at most `α(G)` vertices -/

variable [Fintype V] [Fintype ι] [∀ i, DecidableRel (C.strip i).graph.Adj] (w : V → R)

omit [DecidableEq ι] in
/-- **Every stable set of `G⁺` has at most `α(G)` vertices** (Corollary 17 of the paper, in the
form of its stable sets: no optimality is required, and neither the reconstruction of FOS14,
Lemma 2.8, nor the composition identity is used). Let `S⁺` be any stable set of the replacement graph `G*` all of
whose vertices have positive replacement weight `w*`. Then `|S⁺| ≤ α(G)`.

No optimality of `S⁺` and no reconstruction (FOS14, Lemma 2.8) is used. Proof: for every
`g ∈ S⁺` of strip `i`, choose `v_g ∈ V(G_i) ∩ witness g` (non-empty because `w*(g) > 0`,
`StripKind.exists_mem_witness`); every extremity containing `v_g` lies in a class occupied by `g`
(`StripKind.mem_gadgetClasses_of_mem_witness`). Gadgets are cliques of `G*`, so `S⁺` has at most one
vertex per strip and `g ↦ v_g` is injective. If `v_g` and `v_{g'}` were adjacent in `G`, they would
lie in the same strip or in extremities of a common class, so `g` and `g'` would be adjacent in
`G*`. Hence `{v_g}` is a stable set of `G` with `|S⁺|` vertices. -/
theorem card_le_alpha_of_isStable {S : Finset (ReplVertex C.strip)} (hS : IsStable C.replGraph S)
    (hpos : ∀ x ∈ S, 0 < wstarFn C.strip w x) : S.card ≤ alpha C.graph := by
  have hw : ∀ x ∈ S, ∃ v ∈ (C.strip x.1).verts, v ∈ (C.strip x.1).kind.witness x.2 :=
    fun x hx => StripKind.exists_mem_witness _ _ w _ x.2 (sub_pos.1 (hpos x hx))
  choose f hfV hfW using hw
  set F : {x // x ∈ S} → V := fun x => f x.1 x.2 with hF
  -- vertices of `S⁺` in the same strip coincide
  have hfst : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y := by
    intro x hx y hy h
    by_contra hne
    exact hS hx hy (C.replGraph_adj_of_fst_eq hne h)
  -- the class of an extremity containing `v_x` is occupied by `x`
  have hcls : ∀ (x : {x // x ∈ S}) (i : ι) (p : Finset V × κ), p ∈ C.extCls i → F x ∈ p.1 →
      p.2 ∈ C.gadgetClasses x.1 := by
    rintro ⟨x, hx⟩ i p hp hvp
    have hi : i = x.1 := C.eq_of_mem_verts
      (C.ext_subset i p.1 (StripKind.fst_mem_exts_of_mem_extCls hp) hvp) (hfV x hx)
    subst hi
    exact StripKind.mem_gadgetClasses_of_mem_witness (C.cls_consistent _) (hfW x hx) p hp hvp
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
induced by `posVerts`, the replacement vertices of nonzero weight (Corollary 17 of the paper; no
optimality is required). -/
theorem card_le_alpha_of_isStable_posVerts {S : Finset (ReplVertex C.strip)}
    (hS : IsStable C.replGraph S) (hSpos : S ⊆ posVerts C.strip w) : S.card ≤ alpha C.graph :=
  C.card_le_alpha_of_isStable w hS fun _ hx => (mem_posVerts_iff C.strip w).1 (hSpos hx)

/-- **Every matching of `H⁺` has at most `α(G)` edges** (Corollary 17 of the paper; the matching
need not have maximum weight): every matching of the root
multigraph `H` all of whose edges have nonzero weight has at most `α(G)` edges. -/
theorem card_le_alpha_of_isMatching {M : Finset (ReplVertex C.strip)} (hM : C.root.IsMatching M)
    (hMpos : M ⊆ posEdges C.strip w (Equiv.refl _)) : M.card ≤ alpha C.graph := by
  refine C.card_le_alpha_of_isStable_posVerts w ?_ hMpos
  rw [C.replGraph_eq_lineGraph, Multigraph.isStable_lineGraph_iff]
  exact hM

/-- **The edges of nonzero weight of any matching of `H`** are at most `α(G)` (Corollary 17 of
the paper: the matching need not have maximum weight). -/
theorem card_filter_le_alpha_of_isMatching {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMatching M) :
    (M.filter fun e => rootWeight C.strip w (Equiv.refl _) e ≠ 0).card ≤ alpha C.graph := by
  refine C.card_le_alpha_of_isMatching w
    (fun e he f hf hef => hM (mem_of_mem_filter e he) (mem_of_mem_filter f hf) hef) ?_
  exact filter_subset_filter _ (subset_univ _)

/-- **Corollary 17** (cor:matching-cardinality) for the constructed composition `G`, replacement
graph `G*` and root multigraph `H`, without any external hypothesis: every maximum-weight matching
of the positive root `H⁺` has at most `α(G)` edges. -/
theorem cor17_matching_cardinality {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMaxWeightMatchingOn (rootWeight C.strip w (Equiv.refl _))
      (posEdges C.strip w (Equiv.refl _)) M) :
    M.card ≤ alpha C.graph :=
  C.card_le_alpha_of_isMatching w hM.2.1 hM.1

/-- **Corollary 17, for the maximum-weight matchings of `H`** (cor:matching-cardinality), for the
constructed `G`, `G*`, `H`, without any external hypothesis: discarding the edges of weight zero
of a maximum-weight matching of `H` leaves at most `α(G)` edges. -/
theorem cor17_filter_of_isMaxWeightMatching {M : Finset (ReplVertex C.strip)}
    (hM : C.root.IsMaxWeightMatchingOn (rootWeight C.strip w (Equiv.refl _)) univ M) :
    (M.filter fun e => rootWeight C.strip w (Equiv.refl _) e ≠ 0).card ≤ alpha C.graph :=
  C.card_filter_le_alpha_of_isMatching w hM.2.1

/-! ## Connection with the interface `FOS14Replacement` of Lemma 16 -/

omit [Fintype V] [Fintype ι] [DecidableEq ι] [DecidableEq κ] [IsOrderedAddMonoid R] in
/-- For the constructed composition `G` and replacement graph `G*`, the hypothesis
`FOS14Replacement` of Lemma 16 reduces to its field `reconstruction` (FOS14, Lemma 2.8; the
algorithm uses `StripComposition.recon_isMWSS` instead): the field `verts_disjoint` is the disjointness condition of the definition of
`StripComposition`, and `gadget_clique` is the theorem `gadget_clique`. -/
theorem fos14Replacement
    (hrec : ∀ Sstar, IsMWSS C.replGraph (wstarFn C.strip w) Sstar →
      ∃ S, IsReconstruction C.strip w C.graph Sstar S) :
    FOS14Replacement C.strip w C.graph C.replGraph where
  verts_disjoint := C.verts_disjoint
  gadget_clique := C.gadget_clique
  reconstruction := hrec

/-- **Lemma 16** (lem:positive-charge) for the constructed `G` and `G*`, conditional only on the
reconstruction of FOS14, Lemma 2.8 (which provides that `S` is a maximum-weight stable set of `G`).
The bound `|S⁺| ≤ α(G)` alone needs no hypothesis, see `card_le_alpha_of_isStable`. -/
theorem lemma16
    (hrec : ∀ Sstar, IsMWSS C.replGraph (wstarFn C.strip w) Sstar →
      ∃ S, IsReconstruction C.strip w C.graph Sstar S) :
    alphaW C.replGraph (wstarFn C.strip w) (posVerts C.strip w) =
        alphaW C.replGraph (wstarFn C.strip w) univ ∧
      ∀ Splus, IsMWSSOn C.replGraph (wstarFn C.strip w) (posVerts C.strip w) Splus →
        ∃ S, IsReconstruction C.strip w C.graph Splus S ∧ IsMWSS C.graph w S ∧
          Splus.card ≤ S.card ∧ S.card ≤ alpha C.graph :=
  MwssClawFree.lemma16 (C.fos14Replacement w hrec)

end StripComposition

/-! ## Example: the instance of `Cor17Example` as a constructed composition

The two strips of `Cor17Example`: strip `0` is the single vertex `v = 1` whose extremity `{v}` is
listed twice, in the classes `P = 0` and `P' = 1` (case (iii)); strip `1` is the single vertex
`u = 0` with extremity `{u}` in the class `P'` (case (i)). The constructed composition is the edge
`uv`, so `α(G) = 1`. The strong bound applies to it, and the root multigraph constructed here still
has a maximum-weight matching with two edges, one of weight zero: the discarding of the edges of
weight zero in Corollary 17 cannot be dropped, also for the constructed `H`. -/

namespace CompositionExample

/-- The composition of the two strips of `Cor17Example`, with classes `P = 0`, `P' = 1`. -/
def C : StripComposition (Fin 2) (Fin 2) (Fin 2) where
  strip := Cor17Example.strips
  cls₁ := ![0, 1]
  cls₂ := ![1, 1]
  verts_disjoint := by unfold Pairwise; decide
  verts_cover := by decide
  ext_subset := by decide
  ext_nonempty := by decide
  ext_clique := by decide
  cls_consistent := by
    intro i; fin_cases i <;> simp [Cor17Example.strips, StripKind.ClassConsistent]

instance : ∀ i, DecidableRel (C.strip i).graph.Adj := inferInstanceAs
  (∀ i, DecidableRel (Cor17Example.strips i).graph.Adj)

/-- The constructed composition is the edge `uv`, the graph `G` of `Cor17Example`. -/
theorem graph_eq : C.graph = Cor17Example.G := by
  ext u v; revert u v; decide

/-- `α(G) = 1`. -/
theorem alpha_eq : alpha C.graph = 1 := by decide

/-- The maximum-weight matching `{g_1, g} = {Px, P'y}` of the constructed root `H`: it has two
edges, more than `α(G) = 1`; its edge `g_1` has weight zero. -/
theorem maxWeightMatching_exceeds_alpha :
    C.root.IsMaxWeightMatchingOn (rootWeight C.strip Cor17Example.w (Equiv.refl _)) univ
      {⟨0, (0 : Fin 3)⟩, ⟨1, (0 : Fin 1)⟩} ∧
    alpha C.graph < ({⟨0, (0 : Fin 3)⟩, ⟨1, (0 : Fin 1)⟩} : Finset (ReplVertex C.strip)).card := by
  unfold Multigraph.IsMaxWeightMatchingOn Multigraph.IsMatching
  refine ⟨⟨subset_univ _, ?_, ?_⟩, ?_⟩
  · decide
  · decide
  · decide

end CompositionExample

end MwssClawFree
