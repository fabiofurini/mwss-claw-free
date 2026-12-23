import MwssClawFree.NS21.Kinds
import MwssClawFree.Cost.Strips

/-!
# The output of the decomposition of [NS21], and Proposition 5.1 (iii) and the composition, proved

This file states the **output specification** of the decomposition algorithm of [NS21]
(`IsUngluingWith`, `IsUngluing`, `NS21AlgSpec`) in terms of the literal definitions of
`MwssClawFree.NS21.Defs`, and proves from it and from the statements of the literature
(`NS21Lemma47`, `NS21Lemma412` — through their weak forms `NS21Lemma47weak`, `NS21Lemma412weak` —
and `FouquetLemma`) the properties of the output used by the paper, in the form of the fields of
`NS21Output.Valid`:

* `graph_eq`: `G` is the composition of the strips, with one class for each S-articulation clique
  ([FOS14, Definition 2.3]; Section S3 of the Supplementary Information) — `IsUngluingWith.graph_eq`;
* `cls_used`: every class contains an extremity — `IsUngluingWith.cls_used`;
* `variant_induced`: every boundary variant of a strip is an induced subgraph of `G` —
  `IsUngluingWith.variant_induced`;
* `kinds`: every strip has all its boundary variants with stability number at most three, or is
  `{claw, net}`-free — `IsUngluingWith.kinds`;
* the `{claw, net}`-free branch (`𝒮 = ∅`) — `clawNetFree_of_sArt_eq_empty` (in `Kinds`).

It also proves that the specification is **consistent**: from [NS21, Theorem 4.1] (`NS21Thm41`),
an output with the specification exists (`exists_isUngluing`, `exists_isUngluing_sArt`). Its strips form a `StripComposition`, whose
fields (one or two non-empty extremities per strip, extremities cliques of their strip, contained
in it, strips vertex-disjoint and covering `V`, replacement case consistent with the classes) are
thereby proved; this is where [NS21, Theorem 4.1] (at most two spikes per strip) is used here.
Theorem 4.1 also enters the final theorems through the output type of `NS21AlgSpec` (see its
docstring).

Finally, `ns21Spec_of_algSpec` derives the hypothesis `NS21Spec` of `MwssClawFree.Cost.Strips` from
the output specification `NS21AlgSpec`, the literal statements `NS21Lemma47`, `NS21Lemma412`,
and `FouquetLemma` (the composition identity of [FOS14, Lemma 2.8] is proved, not assumed);
`ns21Spec_of_algSpec_weak` does the same from the weak forms.
-/

namespace MwssClawFree

namespace NS21

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The output specification -/

/-- **The output `o` is the ungluing of `G` with respect to `𝒮`, with classes `cl`** (the output
of the algorithm of [NS21], Sections 5–7, as used in Section 5.1 of the paper and in Section S3
of the Supplementary Information): the strips are the
connected components of `G_S` ([NS21, Definition 4.4]), each listed once, with the graph `G_S`; the
classes are the members of `𝒮`, each listed once (`cl` is a bijection onto `𝒮`: one class for each
S-articulation clique, as in [NS21, Section 7] and Section S3 of the Supplementary Information); the extremities of a strip, each with its class, are the
pairs `(K, c)` such that `K` is a spike of `cl c` contained in the strip, each listed once
([NS21, Definition 4.4]; [FOS14, Definition 2.2]). -/
structure IsUngluingWith (G : SimpleGraph V) [DecidableRel G.Adj] (𝒮 : Finset (Finset V))
    (o : NS21Output V) (cl : Fin o.kc → Finset V) : Prop where
  /-- One class for each member of `𝒮`. -/
  cl_inj : Function.Injective cl
  cl_mem : ∀ c, cl c ∈ 𝒮
  cl_surj : ∀ Q ∈ 𝒮, ∃ c, cl c = Q
  /-- Every strip is a connected component of `G_S`. -/
  comp : ∀ i, IsComponentOf (GS G 𝒮) univ (o.C.strip i).verts
  /-- Distinct strips have distinct vertex sets. -/
  verts_inj : Function.Injective fun i => (o.C.strip i).verts
  /-- The graph of each strip is `G_S` on its vertices. -/
  graph : ∀ i, ∀ u ∈ (o.C.strip i).verts, ∀ v ∈ (o.C.strip i).verts,
    ((o.C.strip i).graph.Adj u v ↔ (GS G 𝒮).Adj u v)
  /-- The extremities of each strip, with their classes, are its pairs (spike, class). -/
  ext : ∀ i (p : Finset V × Fin o.kc), p ∈ o.C.extCls i ↔
    IsSpike G 𝒮 (cl p.2) p.1 ∧ p.1 ⊆ (o.C.strip i).verts
  /-- Each pair is listed once. -/
  ext_nodup : ∀ i, (o.C.extCls i).Nodup

/-- The output `o` is the ungluing of `G` with respect to `𝒮`, for some bijection of its classes
with `𝒮`. -/
def IsUngluing (G : SimpleGraph V) [DecidableRel G.Adj] (𝒮 : Finset (Finset V))
    (o : NS21Output V) : Prop :=
  ∃ cl, IsUngluingWith G 𝒮 o cl

/-! ## The properties of the output -/

omit [Fintype V] in
/-- If a strip has two extremities `K_u ≠ K_v` of the same class, containing `u ∉ K_v` and
`v ∉ K_u`, then no boundary variant contains both `u` and `v`. -/
theorem variant_aux {κ : Type} (k : StripKind V) (c₁ c₂ c : κ) (hcons : k.ClassConsistent c₁ c₂)
    {Ku Kv : Finset V} (hne : Ku ≠ Kv) (hKu : (Ku, c) ∈ k.extCls c₁ c₂)
    (hKv : (Kv, c) ∈ k.extCls c₁ c₂) {u v : V} (hu : u ∈ Ku) (hu' : u ∉ Kv) (hv : v ∈ Kv)
    (hv' : v ∉ Ku) {p : Bool → Bool → Bool} (hp : p ∈ k.variantRules)
    (hpu : p (decide (u ∈ k.A₁)) (decide (u ∈ k.A₂)) = false)
    (hpv : p (decide (v ∈ k.A₁)) (decide (v ∈ k.A₂)) = false) : False := by
  cases k with
  | one A =>
    simp only [StripKind.extCls, List.mem_singleton, Prod.mk.injEq] at hKu hKv
    exact hne (hKu.1.trans hKv.1.symm)
  | diffClass A₁ A₂ =>
    simp only [StripKind.ClassConsistent] at hcons
    simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hKu hKv
    rcases hKu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hKv with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hne (h1.trans h3.symm)
    · exact hcons (h2.symm.trans h4)
    · exact hcons (h4.symm.trans h2)
    · exact hne (h1.trans h3.symm)
  | sameClass A₁ A₂ =>
    simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hKu hKv
    simp only [StripKind.variantRules, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hp
    simp only [StripKind.A₁, StripKind.A₂] at hpu hpv
    rcases hKu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hKv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hne rfl
    · rcases hp with rfl | rfl | rfl | rfl <;> simp_all
    · rcases hp with rfl | rfl | rfl | rfl <;> simp_all
    · exact hne rfl


section Valid

variable {G : SimpleGraph V} [DecidableRel G.Adj] {𝒮 : Finset (Finset V)} {o : NS21Output V}
  {cl : Fin o.kc → Finset V} (h : SProps G 𝒮) (hu : IsUngluingWith G 𝒮 o cl)
include h hu

/-- A spike containing a node of a strip is a spike contained in the strip. -/
theorem IsUngluingWith.mem_ext_of_mem {i : Fin o.k} {Q : Finset V} (hQ : Q ∈ 𝒮) {x : V}
    (hx : x ∈ Q) (hxi : x ∈ (o.C.strip i).verts) {c : Fin o.kc} (hc : cl c = Q) :
    (rcl G 𝒮 x, c) ∈ o.C.extCls i := by
  have hs := h.rcl_isSpike hQ hx
  refine (hu.ext i _).2 ⟨hc ▸ hs, hs.subset_comp h (hu.comp i) ?_ hxi⟩
  exact mem_rcl.2 (SimpleGraph.Reachable.refl x)

/-- **`G` is the composition of the strips** ([FOS14, Definition 2.3]) with respect to the partition
of their extremities into one class per S-articulation clique (Section S3 of the Supplementary Information): an edge of
`G` is missing from `G_S` iff it joins two different spikes of some `Q ∈ 𝒮`. -/
theorem IsUngluingWith.graph_eq (u v : V) : o.C.graph.Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨_, ⟨i, hu', hv', hadj⟩ | ⟨i, j, p, hp, q, hq, hpq, hup, hvq⟩⟩
    · exact ((hu.graph i u hu' v hv').1 hadj).1
    · obtain ⟨hsp, -⟩ := (hu.ext i p).1 hp
      obtain ⟨hsq, -⟩ := (hu.ext j q).1 hq
      rw [← hpq] at hsq
      exact h.clique hsp.mem (hsp.subset hup) (hsq.subset hvq) ‹u ≠ v›
  · intro hG
    refine ⟨G.ne_of_adj hG, ?_⟩
    obtain ⟨i, hui⟩ := o.C.verts_cover u
    by_cases hS : (GS G 𝒮).Adj u v
    · have hvi : v ∈ (o.C.strip i).verts := ((hu.comp i).mem_iff hui v).2 hS.reachable
      exact Or.inl ⟨i, hui, hvi, (hu.graph i u hui v hvi).2 hS⟩
    · obtain ⟨Q, hQ, huQ, hvQ, -⟩ : ∃ Q ∈ 𝒮, u ∈ Q ∧ v ∈ Q ∧ ¬ (GR G 𝒮).Reachable u v := by
        by_contra hc; exact hS ⟨hG, hc⟩
      obtain ⟨j, hvj⟩ := o.C.verts_cover v
      obtain ⟨c, hc⟩ := hu.cl_surj Q hQ
      exact Or.inr ⟨i, j, _, hu.mem_ext_of_mem h hQ huQ hui hc, _,
        hu.mem_ext_of_mem h hQ hvQ hvj hc, rfl, mem_rcl.2 (SimpleGraph.Reachable.refl u),
        mem_rcl.2 (SimpleGraph.Reachable.refl v)⟩

/-- **Every class contains an extremity**: every S-articulation clique has a spike. -/
theorem IsUngluingWith.cls_used [Nonempty V] (c : Fin o.kc) :
    ∃ i, ∃ p ∈ o.C.extCls i, p.2 = c := by
  obtain ⟨x, hx⟩ := (h.maxClique (hu.cl_mem c)).nonempty
  obtain ⟨i, hxi⟩ := o.C.verts_cover x
  exact ⟨i, _, hu.mem_ext_of_mem h (hu.cl_mem c) hx hxi rfl, rfl⟩

/-- **Every boundary variant of every strip is an induced subgraph of `G`** (Proposition 5.1 (iii)):
an edge of `G` inside a strip and missing from the strip joins two spikes of a common
S-articulation clique, which are then two disjoint extremities of the strip in the same class
(case (ii)), and every boundary variant of case (ii) omits one of them. -/
theorem IsUngluingWith.variant_induced (i : Fin o.k) :
    ∀ p ∈ (o.C.strip i).kind.variantRules, ∀ u ∈ (o.C.strip i).vset p,
      ∀ v ∈ (o.C.strip i).vset p, ((o.C.strip i).graph.Adj u v ↔ G.Adj u v) := by
  intro p hp u hu₁ v hv₁
  simp only [Strip.vset, mem_filter] at hu₁ hv₁
  rw [hu.graph i u hu₁.1 v hv₁.1]
  refine ⟨fun h' => h'.1, fun hG => ?_⟩
  by_contra hS
  obtain ⟨Q, hQ, huQ, hvQ, hr⟩ : ∃ Q ∈ 𝒮, u ∈ Q ∧ v ∈ Q ∧ ¬ (GR G 𝒮).Reachable u v := by
    by_contra hc; exact hS ⟨hG, hc⟩
  obtain ⟨c, hc⟩ := hu.cl_surj Q hQ
  have hKu := hu.mem_ext_of_mem h hQ huQ hu₁.1 hc
  have hKv := hu.mem_ext_of_mem h hQ hvQ hv₁.1 hc
  have hvu : v ∉ rcl G 𝒮 u := fun h' => hr (mem_rcl.1 h')
  have huv : u ∉ rcl G 𝒮 v := fun h' => hr (mem_rcl.1 h').symm
  have hne : rcl G 𝒮 u ≠ rcl G 𝒮 v := by
    intro e; apply hvu; rw [e]; exact mem_rcl.2 (SimpleGraph.Reachable.refl v)
  exact variant_aux _ _ _ c (o.C.cls_consistent i) hne hKu hKv
    (mem_rcl.2 (SimpleGraph.Reachable.refl u)) huv
    (mem_rcl.2 (SimpleGraph.Reachable.refl v)) hvu hp hu₁.2 hv₁.2

end Valid

section Kinds

variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {o : NS21Output V}
  {cl : Fin o.kc → Finset V}

/-- **Every strip is of the first kind (all its boundary variants have stability number at most
three) or of the second kind (`{claw, net}`-free)** (Proposition 5.1 (iii)), from Fouquet's lemma,
the weak form of [NS21, Lemma 4.12] and [NS21, Lemma 4.7]: a strip containing an irregular node
has `α(G[V(C)]) ≤ 3`, and its boundary variants are induced subgraphs of `G[V(C)]`; a strip whose
nodes are all regular is `{claw, net}`-free. -/
theorem IsUngluingWith.kinds (hF : FouquetLemma) (h412 : NS21Lemma412weak) (h47 : NS21Lemma47weak)
    (hconn : G.Connected) (hcf : ClawFree G) (hα : 4 ≤ alpha G) (hcan : IsCanonical G S)
    (hu : IsUngluingWith G (SArt G S) o cl) (i : Fin o.k) :
    (∀ p ∈ (o.C.strip i).kind.variantRules,
      alpha (indG (o.C.strip i).graph ((o.C.strip i).vset p)) ≤ 3) ∨
    ClawNetFree (indG (o.C.strip i).graph (o.C.strip i).verts) := by
  have h := sProps_sArt (G := G) S
  by_cases hreg : ∀ v ∈ (o.C.strip i).verts, Regular G v
  · right
    have := clawNetFree_of_regular_sArt h47 hconn hcf hα hcan (hu.comp i) hreg
    exact this.of_embedding id Function.injective_id fun x y => hu.graph i x.1 x.2 y.1 y.2
  · left
    push_neg at hreg
    obtain ⟨a, ha, hirr⟩ := hreg
    have h3 := alpha_le_three_of_irregular hF h412 hconn hcf hα hcan (hu.comp i) ha hirr
    intro p hp
    refine le_trans ?_ h3
    refine alpha_le_of_map (fun x => ⟨x.1, (mem_filter.1 x.2).1⟩)
      (fun x y e => Subtype.ext (by simpa using congrArg Subtype.val e)) fun x y hxy => ?_
    exact (hu.variant_induced h i p hp x.1 x.2 y.1 y.2).2 hxy

/-- **The fields of `NS21Output.Valid`**: from the output specification and the literal statements
of the literature, an output `o` that is the ungluing of `G` with respect to the family of
S-articulation cliques satisfies `NS21Output.Valid`, given its lists (`ListsOK`, the output
format). -/
theorem IsUngluing.valid (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hF : FouquetLemma) (h412 : NS21Lemma412weak) (h47 : NS21Lemma47weak)
    (hconn : G.Connected) (hcf : ClawFree G) (hα : 4 ≤ alpha G) (hcan : IsCanonical G S)
    (hu : IsUngluing G (SArt G S) o) (hL : o.ListsOK) :
    o.Valid R G := by
  obtain ⟨cl, hu⟩ := hu
  have h := sProps_sArt (G := G) S
  have : Nonempty V := hconn.nonempty
  exact { graph_eq := hu.graph_eq h
          lists := hL
          cls_used := hu.cls_used h
          kinds := hu.kinds hF h412 h47 hconn hcf hα hcan }

end Kinds

/-! ## Consistency: an output with the specification exists -/

section Exists

variable {G : SimpleGraph V} [DecidableRel G.Adj] {𝒮 : Finset (Finset V)}

/-- The replacement case and the classes of a strip from the list of its pairs (spike, class):
one pair gives case (i); two pairs give case (ii) if their classes coincide, case (iii)
otherwise. (Other lengths do not occur.) -/
def kindOf {κ : Type} [DecidableEq κ] (c₀ : κ) : List (Finset V × κ) → StripKind V × κ × κ
  | [p] => (.one p.1, p.2, p.2)
  | [p, q] => (if p.2 = q.2 then .sameClass p.1 q.1 else .diffClass p.1 q.1, p.2, q.2)
  | _ => (.one ∅, c₀, c₀)

omit [Fintype V] [DecidableEq V] in
theorem kindOf_spec {κ : Type} [DecidableEq κ] (c₀ : κ) (l : List (Finset V × κ))
    (hl : l.length = 1 ∨ l.length = 2) :
    (kindOf c₀ l).1.extCls (kindOf c₀ l).2.1 (kindOf c₀ l).2.2 = l ∧
    (kindOf c₀ l).1.ClassConsistent (kindOf c₀ l).2.1 (kindOf c₀ l).2.2 ∧
    ∀ A ∈ (kindOf c₀ l).1.exts, ∃ p ∈ l, p.1 = A := by
  match l, hl with
  | [p], _ => simp [kindOf, StripKind.extCls, StripKind.ClassConsistent, StripKind.exts]
  | [p, q], _ =>
    by_cases hpq : p.2 = q.2
    · simp only [kindOf, if_pos hpq, StripKind.extCls, StripKind.ClassConsistent,
        StripKind.exts]
      refine ⟨by simp, hpq, ?_⟩
      simp
    · simp only [kindOf, if_neg hpq, StripKind.extCls, StripKind.ClassConsistent,
        StripKind.exts]
      refine ⟨by simp, hpq, ?_⟩
      simp

variable (G 𝒮) in
/-- The pairs (spike, class) of the set `C`, for the classes `cl`. -/
noncomputable def pairsOf {κ : Type} [Fintype κ] (cl : κ → Finset V) (C : Finset V) :
    Finset (Finset V × κ) := by
  classical exact univ.filter fun p => IsSpike G 𝒮 (cl p.2) p.1 ∧ p.1 ⊆ C

theorem mem_pairsOf {κ : Type} [Fintype κ] {cl : κ → Finset V} {C : Finset V}
    {p : Finset V × κ} : p ∈ pairsOf G 𝒮 cl C ↔ IsSpike G 𝒮 (cl p.2) p.1 ∧ p.1 ⊆ C := by
  classical simp [pairsOf]

variable (G 𝒮) in
/-- The connected components of `G_S`. -/
noncomputable def compsOf : Finset (Finset V) := univ.image (comp (GS G 𝒮))

theorem isComponentOf_of_mem_compsOf {C : Finset V} (hC : C ∈ compsOf G 𝒮) :
    IsComponentOf (GS G 𝒮) univ C := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 hC
  exact isComponentOf_comp x

variable (G 𝒮) in
/-- The numbering of the strips (the components of `G_S`). -/
noncomputable def eι : Fin (compsOf G 𝒮).card ≃ {C // C ∈ compsOf G 𝒮} :=
  (compsOf G 𝒮).equivFin.symm

omit [Fintype V] in
variable (𝒮) in
/-- The numbering of the classes (the members of `𝒮`). -/
noncomputable def clOf : Fin 𝒮.card → Finset V := fun c => (𝒮.equivFin.symm c).1

omit [Fintype V] [DecidableEq V] in
theorem clOf_injective : Function.Injective (clOf 𝒮) :=
  fun _ _ e => 𝒮.equivFin.symm.injective (Subtype.ext e)

omit [Fintype V] [DecidableEq V] in
theorem clOf_mem (c : Fin 𝒮.card) : clOf 𝒮 c ∈ 𝒮 := (𝒮.equivFin.symm c).2

omit [Fintype V] [DecidableEq V] in
theorem clOf_surj {Q : Finset V} (hQ : Q ∈ 𝒮) : clOf 𝒮 (𝒮.equivFin ⟨Q, hQ⟩) = Q := by
  simp [clOf]

variable (G 𝒮) in
/-- The list of the pairs (spike, class) of strip `i`. -/
noncomputable def pairsAt (i : Fin (compsOf G 𝒮).card) : List (Finset V × Fin 𝒮.card) :=
  (pairsOf G 𝒮 (clOf 𝒮) (eι G 𝒮 i).1).toList

theorem mem_pairsAt {i : Fin (compsOf G 𝒮).card} {p : Finset V × Fin 𝒮.card} :
    p ∈ pairsAt G 𝒮 i ↔ IsSpike G 𝒮 (clOf 𝒮 p.2) p.1 ∧ p.1 ⊆ (eι G 𝒮 i).1 := by
  rw [pairsAt, mem_toList, mem_pairsOf]

/-- Every strip has one or two pairs (spike, class): at least one since `𝒮 ≠ ∅` and `G` is
connected (step F5), at most two by [NS21, Theorem 4.1] (`hT`) and step F4. -/
theorem length_pairsAt (h : SProps G 𝒮) (hne : 𝒮.Nonempty) (hconn : G.Connected)
    (hT : ∀ C, IsComponentOf (GS G 𝒮) univ C → IsStrip G 𝒮 C) (i : Fin (compsOf G 𝒮).card) :
    (pairsAt G 𝒮 i).length = 1 ∨ (pairsAt G 𝒮 i).length = 2 := by
  rw [pairsAt, length_toList]
  have hC := isComponentOf_of_mem_compsOf (eι G 𝒮 i).2
  have h2 := h.card_pairs_le_two (clOf 𝒮) clOf_injective hC (hT _ hC).2
    (pairsOf G 𝒮 (clOf 𝒮) (eι G 𝒮 i).1) fun p hp => mem_pairsOf.1 hp
  obtain ⟨Q, K, hs, hK⟩ := h.exists_spike_subset hne hconn hC
  have h1 : 0 < (pairsOf G 𝒮 (clOf 𝒮) (eι G 𝒮 i).1).card := by
    refine card_pos.2 ⟨(K, 𝒮.equivFin ⟨Q, hs.mem⟩), mem_pairsOf.2 ⟨?_, hK⟩⟩
    rw [clOf_surj]; exact hs
  omega

/-- **The output constructed from the ungluing** (consistency of the specification): the strips
are the connected components of `G_S` with the graph `G_S`, the classes the members of `𝒮`, and
the extremities of a strip its pairs (spike, class), of which there are one or two. -/
noncomputable def mkOutput (h : SProps G 𝒮) (hne : 𝒮.Nonempty) (hconn : G.Connected)
    (hT : ∀ C, IsComponentOf (GS G 𝒮) univ C → IsStrip G 𝒮 C) : NS21Output V :=
  let c₀ : Fin 𝒮.card := ⟨0, card_pos.2 hne⟩
  let kd : Fin (compsOf G 𝒮).card → StripKind V × Fin 𝒮.card × Fin 𝒮.card := fun i =>
    kindOf c₀ (pairsAt G 𝒮 i)
  have hlen := length_pairsAt h hne hconn hT
  { k := (compsOf G 𝒮).card
    kc := 𝒮.card
    C :=
      { strip := fun i => ⟨GS G 𝒮, (eι G 𝒮 i).1, (kd i).1⟩
        cls₁ := fun i => (kd i).2.1
        cls₂ := fun i => (kd i).2.2
        verts_disjoint := by
          intro i j hij
          rw [Finset.disjoint_left]
          intro x hxi hxj
          apply hij
          have := (isComponentOf_of_mem_compsOf (eι G 𝒮 i).2).eq_of_mem
            (isComponentOf_of_mem_compsOf (eι G 𝒮 j).2) hxi hxj
          exact (eι G 𝒮).injective (Subtype.ext this)
        verts_cover := by
          intro v
          refine ⟨(eι G 𝒮).symm ⟨comp (GS G 𝒮) v, mem_image_of_mem _ (mem_univ v)⟩, ?_⟩
          simp only [Equiv.apply_symm_apply]
          exact mem_comp.2 (SimpleGraph.Reachable.refl v)
        ext_subset := by
          intro i A hA
          obtain ⟨p, hp, rfl⟩ := (kindOf_spec c₀ _ (hlen i)).2.2 A hA
          exact (mem_pairsAt.1 hp).2
        ext_nonempty := by
          intro i A hA
          obtain ⟨p, hp, rfl⟩ := (kindOf_spec c₀ _ (hlen i)).2.2 A hA
          exact (mem_pairsAt.1 hp).1.nonempty
        ext_clique := by
          intro i A hA u hu v hv huv
          obtain ⟨p, hp, rfl⟩ := (kindOf_spec c₀ _ (hlen i)).2.2 A hA
          exact (mem_pairsAt.1 hp).1.clique h hu hv huv
        cls_consistent := fun i => (kindOf_spec c₀ _ (hlen i)).2.1 }
    dec := fun _ => Classical.decRel _
    vl := fun i => (eι G 𝒮 i).1.toList
    al := fun i u => (by classical exact ((eι G 𝒮 i).1.filter ((GS G 𝒮).Adj u)).toList)
    e₁ := fun i => (kd i).1.A₁.toList
    e₂ := fun i => (kd i).1.A₂.toList }

/-- **Consistency of the specification**: from [NS21, Theorem 4.1] (at most two spikes per
strip, `hT`), if `𝒮 ≠ ∅` and `G` is connected, the ungluing yields an output with the
specification `IsUngluing` and with lists encoding its strips. In particular all the fields of
`StripComposition` (one or two non-empty extremities per strip, cliques of their strip and
contained in it, vertex-disjoint strips covering `V`, case consistent with the classes) are proved
for the strips of the ungluing. -/
theorem exists_isUngluing (h : SProps G 𝒮) (hne : 𝒮.Nonempty) (hconn : G.Connected)
    (hT : ∀ C, IsComponentOf (GS G 𝒮) univ C → IsStrip G 𝒮 C) :
    ∃ o : NS21Output V, IsUngluing G 𝒮 o ∧ o.ListsOK := by
  classical
  have hlen := length_pairsAt h hne hconn hT
  refine ⟨mkOutput h hne hconn hT, ⟨clOf 𝒮, ?_⟩, ?_⟩
  · refine ⟨clOf_injective, clOf_mem, fun Q hQ => ⟨_, clOf_surj hQ⟩,
      fun i => isComponentOf_of_mem_compsOf (eι G 𝒮 i).2,
      fun i j e => (eι G 𝒮).injective (Subtype.ext e), fun _ _ _ _ _ => Iff.rfl, fun i p => ?_,
      fun i => ?_⟩
    · show p ∈ StripKind.extCls (kindOf _ (pairsAt G 𝒮 i)).2.1 (kindOf _ (pairsAt G 𝒮 i)).2.2
        (kindOf _ (pairsAt G 𝒮 i)).1 ↔ _
      rw [(kindOf_spec _ _ (hlen i)).1, mem_pairsAt]
      rfl
    · show (StripKind.extCls (kindOf _ (pairsAt G 𝒮 i)).2.1 (kindOf _ (pairsAt G 𝒮 i)).2.2
        (kindOf _ (pairsAt G 𝒮 i)).1).Nodup
      rw [(kindOf_spec _ _ (hlen i)).1]
      exact nodup_toList _
  · refine ⟨fun i => nodup_toList _, fun i v => mem_toList, fun i u => nodup_toList _,
      fun i u _ v => ?_, fun i => nodup_toList _, fun i => nodup_toList _, fun i v => mem_toList,
      fun i v => mem_toList⟩
    show v ∈ (Finset.toList _) ↔ _
    rw [mem_toList, mem_filter]
    rfl

end Exists

/-! ## The specification of the algorithm, and `NS21Spec` -/

/-- **Output specification of the decomposition algorithm of [NS21]** (Proposition 5.1 of the
paper). On a connected claw-free graph `G` with `α(G) ≥ 4` given by adjacency lists, the algorithm

* computes a canonical stable set `S` of `G` ([NS21, Theorem 5.1], `O(|E|)`), the S-cover and the
  F-cliques ([NS21, Theorem 5.2]), the family `𝒮 = SArt G S` of S-articulation cliques
  ([NS21, Theorem 5.4]) and the ungluing `G_S` ([NS21, Theorem 6.1]), each in `O(|V|²)` time;
* answers `clawNetFree` iff `𝒮 = ∅` — **this case split is an implementation choice of the paper**
  (Section 5.1), not a statement of [NS21];
* otherwise returns the connected components of `G_S` as strips, with the graph `G_S`, with
  extremities the pairs (spike, S-articulation clique) and one class per S-articulation clique
  (`IsUngluing`; [NS21, Definition 4.4 and Section 7]; [FOS14, Definitions 2.2 and 2.3]). The
  output type admits one or two extremities per strip, so the specification includes
  [NS21, Theorem 4.1] (every component of `G_S` contains at most two spikes); that every component
  contains at least one spike is proved (`SProps.exists_spike_subset`, `length_pairsAt`);
* runs in `O(n²)` time ([NS21, Theorems 5.1, 5.2, 5.4 and 6.1, Section 7]).

The lists of the output encode its strips (`ListsOK`, carried by the constructor `strips`).

**What is literal and what is routine.** By [NS21, Theorems 5.4 and 6.1, and Section 7], `S`, `𝒮`
and `G_S`, "along with the corresponding partitions of the cliques `Q ∈ 𝒮`" (end of the proof of
[NS21, Theorem 6.1], p. 435), are computed in `O(|V|²)` time. The
specification also includes, within the same bound, the routine post-processing of the paper
(Section 5.1 and Section S3 of the Supplementary Information): the test `𝒮 = ∅`, the connected components of
`G_S` with their adjacency lists (linear in the size of `G_S`), and the attachment of each spike
to the strip that contains it, with its class. The running time of this routine step is assumed
in the specification, not re-proved. Its correctness is proved: the output it describes exists
and has the required properties, given [NS21, Theorem 4.1] (`exists_isUngluing_sArt`, `length_pairsAt`,
`kindOf_spec`). -/
def NS21AlgSpec (ns21 : GraphAlg NS21Result) (c : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G), ClawFree G → G.Connected → 4 ≤ alpha G →
      (∃ S, IsCanonical G S ∧
        match (ns21 G I).ret with
        | .clawNetFree => SArt G S = ∅
        | .strips o _ => (SArt G S).Nonempty ∧ IsUngluing G (SArt G S) o) ∧
      (ns21 G I).time ≤ c * (Fintype.card W ^ 2 + 1)

/-- **`NS21Spec` from the output specification and the statements of the literature** (weak forms):
the hypothesis `NS21Spec` of `MwssClawFree.Cost.Strips` (Proposition 5.1) follows from

* the output specification `NS21AlgSpec` of the algorithm of [NS21] (with its time bound);
* the weak forms `NS21Lemma47weak` and `NS21Lemma412weak` of [NS21, Lemmas 4.7 and 4.12] and
  Fouquet's lemma [FOS14, Lemma 3.1] (`FouquetLemma`).

[NS21, Theorem 4.1] enters through `NS21AlgSpec`, whose output type admits at most two
extremities per strip; it is also used to prove that the specification is consistent
(`exists_isUngluing_sArt`). -/
theorem ns21Spec_of_algSpec_weak (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {ns21 : GraphAlg NS21Result} {c : ℕ} (hspec : NS21AlgSpec ns21 c) (h47 : NS21Lemma47weak)
    (h412 : NS21Lemma412weak) (hF : FouquetLemma) :
    NS21Spec R ns21 c := by
  intro W _ _ G _ I hcf hconn hα
  obtain ⟨⟨S, hcan, hout⟩, htime⟩ := hspec G I hcf hconn hα
  refine ⟨?_, htime⟩
  revert hout
  rcases (ns21 G I).ret with _ | ⟨o, hL⟩
  · exact fun hemp => clawNetFree_of_sArt_eq_empty hF h412 h47 hconn hcf hα hcan hemp
  · exact fun ⟨_, hu⟩ => hu.valid R hF h412 h47 hconn hcf hα hcan hL

/-- **`NS21Spec` from the output specification and the literal statements of the literature**:
`NS21AlgSpec`, [NS21, Lemma 4.7] (`NS21Lemma47`), [NS21, Lemma 4.12] (`NS21Lemma412`), Fouquet's
lemma [FOS14, Lemma 3.1] (`FouquetLemma`). -/
theorem ns21Spec_of_algSpec (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {ns21 : GraphAlg NS21Result} {c : ℕ} (hspec : NS21AlgSpec ns21 c) (h47 : NS21Lemma47)
    (h412 : NS21Lemma412) (hF : FouquetLemma) :
    NS21Spec R ns21 c :=
  ns21Spec_of_algSpec_weak R hspec h47.weak h412.weak hF

/-- **Consistency of the specification for the S-articulation cliques**: by [NS21, Theorem 4.1],
under the standing hypotheses of [NS21, Section 4], if `𝒮 = SArt G S ≠ ∅` there is an output that
is the ungluing of `G` with respect to `𝒮`, with lists encoding its strips; so the branch `strips`
of `NS21AlgSpec` can be realized, and the fields of `StripComposition` hold for the ungluing. -/
theorem exists_isUngluing_sArt (h41 : NS21Thm41) {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hconn : G.Connected) (hcf : ClawFree G) (hα : 4 ≤ alpha G)
    (hcan : IsCanonical G S) (hne : (SArt G S).Nonempty) :
    ∃ o : NS21Output V, IsUngluing G (SArt G S) o ∧ o.ListsOK :=
  exists_isUngluing (sProps_sArt S) hne hconn (h41 G S hconn hcf hα hcan)

end NS21

end MwssClawFree
