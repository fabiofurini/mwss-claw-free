import MwssClawFree.Cost.Components
import MwssClawFree.Composition

/-!
# Phases I and II: the decomposition and the strip optimization (Lemma 5.1)

Paper objects covered (Section 5.1, `sec:fos`):

* the boundary variants of a strip (`StripKind.variantRules`, `Strip.vset`): at most four for each
  strip (`StripKind.length_variantRules_le`, Proposition 5.1 (iii), proved from the formulas), and
  the computation of the baseline `δ_i` and of the replacement weights `w*(g)` from their optimal
  values, by the formulas of FOS14 (`Strip.deltaOf_variantValues`, `Strip.localOf_variantValues`),
  in `O(1)` time per strip (Proposition 5.1 (iii));
* **Proposition 5.1** of the paper ([NS21, FOS14]), as the statement `NS21Spec` on the
  decomposition algorithm, whose output (`NS21Output`) satisfies `NS21Output.Valid`; it is proved
  in `MwssClawFree.NS21.Spec` from the statements of [NS21] and [FOS14];
* the strip optimization of Phase II, written in the cost model: for each strip and each boundary
  variant, the adjacency lists of the variant are built from those of the strip
  (`variantListsM`), the variant is solved one connected component at a time with the choice of
  the algorithm of Section 5.1 (`solveVariant`), and the optimal value is computed; all the strips
  are processed by `phase2M`;
* **Lemma 5.1** (`lem:strips-cost`), its Phase II part: correctness of the computed values and
  stable sets (`NS21Output.solveStrip_spec`, `NS21Output.map_fst_solveStrip`) and the bound `O(n²)`
  (`NS21Output.time_phase2M_le`), proved from the sums
  `∑_i n_i = n`, `∑_i n_i² ≤ n²` and `∑_i (size of the adjacency lists of strip i) ≤ 2m`, the
  last one because the edges of a strip are edges of `G`. The total encoded size `O(n²)` of the
  strips, which Proposition 14 stated until version 16 of the paper, is therefore derived, not
  assumed.
-/

namespace MwssClawFree

open Finset TimeM

open scoped symmDiff

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ## Two general facts on the cost model -/

namespace TimeM

variable {α β : Type}

/-- Run `x`, whose value is proved to be `a`, and return the value together with this proof. The
running time is that of `x`; no step is added and the value is unchanged. -/
def withSpec (x : TimeM α) (a : α) (h : x.ret = a) : TimeM {b : α // b = a} :=
  ⟨⟨x.ret, h⟩, x.time⟩

@[simp] theorem time_withSpec (x : TimeM α) (a : α) (h : x.ret = a) :
    (withSpec x a h).time = x.time := rfl

@[simp] theorem ret_withSpec_val (x : TimeM α) (a : α) (h : x.ret = a) :
    (withSpec x a h).ret.val = a := h

theorem ret_mapM (f : α → TimeM β) (l : List α) : (l.mapM f).ret = l.map fun a => (f a).ret := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

theorem time_mapM (f : α → TimeM β) (l : List α) :
    (l.mapM f).time = (l.map fun a => (f a).time).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

end TimeM

/-! ## Boundary variants and the replacement formulas -/

variable {V : Type} [DecidableEq V]

namespace StripKind

/-- The extremity `A₁`. -/
def A₁ : StripKind V → Finset V
  | .one A => A
  | .sameClass A _ => A
  | .diffClass A _ => A

/-- The extremity `A₂` (empty for a strip with one extremity). -/
def A₂ : StripKind V → Finset V
  | .one _ => ∅
  | .sameClass _ B => B
  | .diffClass _ B => B

/-- **The boundary variants that must be solved** (Proposition 5.1 (iii), from the formulas of
FOS14, Section 2.1). Each variant `G_i \ X` is given by the rule that decides, from the membership
of a vertex in `A₁` and in `A₂`, whether it belongs to `X`. The first variant is that of the
baseline `δ_i`. Case (i): `X = A₁`, `∅`. Case (ii): `X = A₁ ∪ A₂`, `A₁`, `A₂`, `A₁ △ A₂`.
Case (iii): `X = A₁ ∪ A₂`, `A₂`, `A₁`, `∅` (the variants of `g_1`, `g_2`, `g_3`). -/
def variantRules : StripKind V → List (Bool → Bool → Bool)
  | .one _ => [fun a _ => a, fun _ _ => false]
  | .sameClass _ _ => [fun a b => a || b, fun a _ => a, fun _ b => b, fun a b => xor a b]
  | .diffClass _ _ => [fun a b => a || b, fun _ b => b, fun a _ => a, fun _ _ => false]

/-- At most four boundary variants per strip (Proposition 5.1 (iii)). -/
theorem length_variantRules_le (k : StripKind V) : k.variantRules.length ≤ 4 := by
  cases k <;> simp [variantRules]

theorem one_le_length_variantRules (k : StripKind V) : 1 ≤ k.variantRules.length := by
  cases k <;> simp [variantRules]

/-- The baseline from the optimal values of the variants: the value of the first variant. -/
def deltaOf (vals : List R) : R := vals.getD 0 0

/-- The optimal value `δ_i + w*(g)` of the local configuration of `g` from the optimal values of
the variants (FOS14, Section 2.1; Section 5.1 of the paper): the second value in case (i), the
maximum of the last three in case (ii), and the second, third or fourth value for `g_1`, `g_2`,
`g_3` in case (iii). -/
def localOf : (k : StripKind V) → List R → Fin k.gadgetCard → R
  | .one _, vals, _ => vals.getD 1 0
  | .sameClass _ _, vals, _ => max (max (vals.getD 1 0) (vals.getD 2 0)) (vals.getD 3 0)
  | .diffClass _ _, vals, g => ![vals.getD 1 0, vals.getD 2 0, vals.getD 3 0] g

/-- The index of the variant whose maximum-weight stable set is inserted by the reconstruction of
FOS14, Lemma 2.8, for the selected gadget vertex (`none`: no vertex selected, the baseline
variant). In case (ii) it is a variant attaining the maximum. -/
def selIdx : (k : StripKind V) → List R → Option (Fin k.gadgetCard) → ℕ
  | _, _, none => 0
  | .one _, _, some _ => 1
  | .sameClass _ _, vals, some _ =>
      if vals.getD 3 0 ≤ max (vals.getD 1 0) (vals.getD 2 0) then
        (if vals.getD 2 0 ≤ vals.getD 1 0 then 1 else 2) else 3
  | .diffClass _ _, _, some g => g.val + 1

theorem selIdx_lt (k : StripKind V) (vals : List R) (g : Option (Fin k.gadgetCard)) :
    k.selIdx vals g < k.variantRules.length := by
  cases g with
  | none => cases k <;> simp [selIdx, variantRules]
  | some g =>
    cases k with
    | one _ => simp [selIdx, variantRules]
    | sameClass _ _ => simp only [selIdx, variantRules]; split_ifs <;> simp
    | diffClass _ _ => have := g.2; simp only [selIdx, variantRules, gadgetCard] at this ⊢; simp; omega

/-- The value of the selected variant is the baseline (no vertex selected) or the local value of
the selected vertex. -/
theorem getD_selIdx (k : StripKind V) (vals : List R) :
    ∀ g : Option (Fin k.gadgetCard), vals.getD (k.selIdx vals g) 0 =
      g.elim (deltaOf vals) (k.localOf vals)
  | none => by cases k <;> rfl
  | some g => by
    cases k with
    | one _ => rfl
    | sameClass _ _ =>
      simp only [selIdx, localOf, Option.elim]
      split_ifs with h1 h2
      · rw [max_eq_left h1, max_eq_left h2]
      · rw [max_eq_left h1, max_eq_right (le_of_not_le h2)]
      · rw [max_eq_right (le_of_not_le h1)]
    | diffClass _ _ =>
      simp only [selIdx, localOf, Option.elim]
      fin_cases g <;> rfl

end StripKind

namespace Strip

/-- **The vertex set of a boundary variant**: the vertices of the strip not deleted by the rule
`p`. -/
def vset (s : Strip V) (p : Bool → Bool → Bool) : Finset V :=
  s.verts.filter fun v => p (decide (v ∈ s.kind.A₁)) (decide (v ∈ s.kind.A₂)) = false

/-- The optimal values of the boundary variants of `s`, in the order of `variantRules`. -/
def variantValues (s : Strip V) [DecidableRel s.graph.Adj] (w : V → R) : List R :=
  s.kind.variantRules.map fun p => alphaW s.graph w (s.vset p)

variable (s : Strip V) [DecidableRel s.graph.Adj] (w : V → R)

/-- **The baseline from the values of the variants** (formulas of FOS14, Section 2.1). -/
theorem deltaOf_variantValues : StripKind.deltaOf (s.variantValues w) = s.delta w := by
  obtain ⟨g, Vi, k⟩ := s
  cases k <;> simp only [variantValues, vset, StripKind.variantRules, StripKind.deltaOf,
    StripKind.A₁, StripKind.A₂, delta, StripKind.delta, List.map_cons, List.getD_cons_zero] <;>
    congr 1 <;> ext v <;> simp

/-- **The local values from the values of the variants** (formulas of FOS14, Section 2.1). -/
theorem localOf_variantValues (g : Fin s.kind.gadgetCard) :
    s.kind.localOf (s.variantValues w) g = s.localValue w g := by
  obtain ⟨gr, Vi, k⟩ := s
  cases k with
  | one A =>
    simp only [variantValues, vset, StripKind.variantRules, StripKind.localOf, StripKind.A₁,
      StripKind.A₂, localValue, StripKind.localValue, List.map_cons, List.map_nil]
    simp
  | sameClass A B =>
    simp only [variantValues, vset, StripKind.variantRules, StripKind.localOf, StripKind.A₁,
      StripKind.A₂, localValue, StripKind.localValue, List.map_cons, List.map_nil]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    congr 3 <;> ext v <;> simp [Finset.mem_symmDiff] <;> tauto
  | diffClass A B =>
    simp only [variantValues, vset, StripKind.variantRules, StripKind.localOf, StripKind.A₁,
      StripKind.A₂, localValue, StripKind.localValue, List.map_cons, List.map_nil]
    fin_cases g <;> simp <;> congr 1 <;> ext v <;> simp

end Strip

/-! ## Proposition 5.1: the output of the decomposition -/

/-- The output of the decomposition algorithm of [NS21] (Proposition 5.1): `k` strips forming a
composition `C` with `kc` classes, and for each strip the list `vl i` of its vertices, the
adjacency lists `al i` of the strip graph, and the lists `e₁ i`, `e₂ i` of its extremities. -/
structure NS21Output (V : Type) where
  /-- The number of strips. -/
  k : ℕ
  /-- The number of classes of the partition of the extremities. -/
  kc : ℕ
  /-- The strips and the partition of their extremities. -/
  C : StripComposition V (Fin k) (Fin kc)
  /-- Adjacency in the strips is decidable. -/
  dec : ∀ i, DecidableRel (C.strip i).graph.Adj
  /-- The vertices of each strip. -/
  vl : Fin k → List V
  /-- The adjacency lists of each strip. -/
  al : Fin k → V → List V
  /-- The extremity `A₁` of each strip. -/
  e₁ : Fin k → List V
  /-- The extremity `A₂` of each strip (empty for one extremity). -/
  e₂ : Fin k → List V

instance (o : NS21Output V) (i : Fin o.k) : DecidableRel (o.C.strip i).graph.Adj := o.dec i

/-- The lists of the output describe the strips (the encoding of the strips by the decomposition):
`vl i`, `al i u` and `e₁ i`, `e₂ i` list without repetitions the vertices of strip `i`, the
neighbours of `u` in strip `i`, and its extremities. -/
structure NS21Output.ListsOK (o : NS21Output V) : Prop where
  vl_nodup : ∀ i, (o.vl i).Nodup
  mem_vl : ∀ i v, v ∈ o.vl i ↔ v ∈ (o.C.strip i).verts
  al_nodup : ∀ i u, (o.al i u).Nodup
  mem_al : ∀ i, ∀ u ∈ (o.C.strip i).verts, ∀ v,
    v ∈ o.al i u ↔ v ∈ (o.C.strip i).verts ∧ (o.C.strip i).graph.Adj u v
  e₁_nodup : ∀ i, (o.e₁ i).Nodup
  e₂_nodup : ∀ i, (o.e₂ i).Nodup
  mem_e₁ : ∀ i v, v ∈ o.e₁ i ↔ v ∈ (o.C.strip i).kind.A₁
  mem_e₂ : ∀ i v, v ∈ o.e₂ i ↔ v ∈ (o.C.strip i).kind.A₂

/-- **Proposition 5.1** ([NS21, Sections 4–7; FOS14, Definitions 2.2–2.3, Section 2.1]), the
properties of the output `o` of the decomposition of a connected claw-free graph `G` with
`α(G) ≥ 4` that are used by the running time and by the correctness. For the output of the
algorithm of [NS21] every field is **proved** (`NS21.IsUngluing.valid`, in `MwssClawFree.NS21.Spec`),
from the output specification `NS21.NS21AlgSpec` and the literal statements of [NS21] and [FOS14]:

* `graph_eq`: `G` is the composition of the strips (statement of Proposition 5.1; not explicit in
  [NS21], derived in Section S3 of the Supplementary Information from [NS21, Definition 4.4]);
* the lists describe the strips: `vl`, `al`, `e₁`, `e₂` list, without repetitions, the vertices of
  each strip, their neighbours in the strip, and the two extremities (the output format of the
  decomposition; the bound `O(n²)` on its total size is *proved*, `sum_size_le`);
* `cls_used`: every class of the partition contains an extremity (a partition has non-empty
  classes);
* (iii) each strip is of the first kind (all its boundary variants have stability number at most
  three) or of the second kind (`{claw, net}`-free) (`kinds`); the other part of (iii), that every
  boundary variant of every strip is an induced subgraph of `G`, is **not** a field: it is proved
  from `graph_eq` and from the definition of a composition (`NS21Output.variant_induced_of_graph_eq`,
  `StripComposition.variant_adj_iff`, below);
* (v), the composition identity `α_w(G) = ∑_i δ_i + α_{w*}(G*)` ([FOS14, Lemma 2.8] iterated over
  the strips, p. 20:10), is **not** a field: it holds for every strip composition and is proved in
  `MwssClawFree.CompositionIdentityProof` (`StripComposition.compositionIdentity`).

Items (i), (ii) and (iv), and the rest of item (iii) (at most four boundary variants, baseline and
replacement weights in constant time), are proved from the formulas and from the construction of
`MwssClawFree.Composition`, for every composition of strips;
the running time `O(n²)` of the decomposition is part of `NS21Spec`, from `NS21.NS21AlgSpec`. -/
structure NS21Output.Valid (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (o : NS21Output V) : Prop where
  /-- `G` is the composition of the strips with respect to the partition of the extremities
  ([FOS14, Definitions 2.2 and 2.3]). Not explicit in [NS21] (the paper derives it in Section S3
  of the Supplementary Information, as stated after Proposition 5.1); **proved** for the ungluing (`NS21.IsUngluingWith.graph_eq`)
  from the definitions of the ungluing, of the spikes and of the strips
  ([NS21, Definition 4.4]). -/
  graph_eq : ∀ u v, o.C.graph.Adj u v ↔ G.Adj u v
  /-- The output lists encode the strips (vertices, adjacency lists, extremities). **Provenance:
  the output format** of the decomposition ([NS21, Section 7]; the total encoded size `O(n²)`
  was item (ii) of Proposition 14 until version 16 of the paper); not a mathematical property of the strips. The size bound is proved
  (`sum_size_le`). -/
  lists : o.ListsOK
  /-- Every class of the partition contains an extremity. The classes are those of a partition of the
  multi-family of the extremities ([FOS14, Definition 2.3]; in [NS21, Section 7] one class for
  each S-articulation clique); **proved** for the ungluing (`NS21.IsUngluingWith.cls_used`). -/
  cls_used : ∀ c, ∃ i, ∃ p ∈ o.C.extCls i, p.2 = c
  /-- Every strip is of the first kind (all its boundary variants have stability number at most
  three) or of the second kind (`{claw, net}`-free) (Proposition 5.1 (iii)). Derived in the paper
  (Section S3 of the Supplementary Information, as stated after Proposition 5.1); **proved** for the ungluing (`NS21.IsUngluingWith.kinds`) from the
  statements of [NS21, Lemmas 4.7 and 4.12] and of Fouquet's lemma [FOS14, Lemma 3.1]
  (`NS21.NS21Lemma47weak`, `NS21.NS21Lemma412weak`, `NS21.FouquetLemma`). -/
  kinds : ∀ i, (∀ p ∈ (o.C.strip i).kind.variantRules,
      alpha (indG (o.C.strip i).graph ((o.C.strip i).vset p)) ≤ 3) ∨
    ClawNetFree (indG (o.C.strip i).graph (o.C.strip i).verts)

/-! ## The boundary variants are induced subgraphs of the composition

Proposition 5.1 (iii), first part: every boundary variant `G_i \ X` of every strip is an induced
subgraph of the composition `G` (FOS14, Definitions 2.2 and 2.3; compare Lemma 2.4). This is
**proved** here from the definition of a composition, and is therefore not a field of
`NS21Output.Valid`. For two vertices `u`, `v` of `V(G_i) \ X`, an edge of the composition between
them is either an edge of a strip containing both, which is strip `i` by disjointness, or a class
edge between two extremities containing `u` and `v`; these extremities belong to strip `i` (they
are contained in its vertex set). A class edge inside one extremity is an edge of the strip (the
extremities are cliques, `StripComposition.ext_clique`). Two different extremities of strip `i` in
the same class occur only in case (ii), and there every variant removes `A₁`, `A₂` or `A₁ ∪ A₂`,
or (for `X = A₁ △ A₂`) leaves only vertices of `A₁ ∩ A₂` in the extremities, which lie in the
clique `A₁`. (The paper argues with `A₁ ∩ A₂ = ∅` in case (ii) [NS21, Lemma 4.3]; the proof below
does not need it.)

* `Strip.adj_of_classEdge`: the class edges inside a variant are edges of the strip;
* `StripComposition.variant_adj_iff`: the composition restricted to a variant is the strip graph
  restricted to it;
* `NS21Output.variant_induced_of_graph_eq`: every boundary variant is an induced subgraph of `G`,
  derived from the field `graph_eq` of `NS21Output.Valid`; `NS21Output.Valid.variant_induced` is
  the same statement for a valid output.
-/

namespace Strip

/-- **Class edges inside a boundary variant are edges of the strip.** If `u ≠ v` lie in
extremities `p.1`, `q.1` of the strip `s` with the same class, and both survive the variant `r`,
then `u` and `v` are adjacent in the strip. -/
theorem adj_of_classEdge {κ : Type*} (s : Strip V) {c₁ c₂ : κ}
    (hcons : s.kind.ClassConsistent c₁ c₂)
    (hclique : ∀ A ∈ s.kind.exts, ∀ u ∈ A, ∀ v ∈ A, u ≠ v → s.graph.Adj u v)
    {r : Bool → Bool → Bool} (hr : r ∈ s.kind.variantRules)
    {p q : Finset V × κ} (hp : p ∈ s.kind.extCls c₁ c₂) (hq : q ∈ s.kind.extCls c₁ c₂)
    (hpq : p.2 = q.2) {u v : V} (hup : u ∈ p.1) (hvq : v ∈ q.1) (huv : u ≠ v)
    (hu : u ∈ s.vset r) (hv : v ∈ s.vset r) : s.graph.Adj u v := by
  obtain ⟨g, Vi, k⟩ := s
  cases k with
  | one A =>
    simp only [StripKind.extCls, List.mem_singleton] at hp hq
    subst hp; subst hq
    exact hclique A (by simp [StripKind.exts]) u hup v hvq huv
  | diffClass A B =>
    simp only [StripKind.ClassConsistent] at hcons
    simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hclique A (by simp [StripKind.exts]) u hup v hvq huv
    · exact absurd hpq hcons
    · exact absurd hpq.symm hcons
    · exact hclique B (by simp [StripKind.exts]) u hup v hvq huv
  | sameClass A B =>
    have hA : A ∈ (StripKind.sameClass A B).exts := by simp [StripKind.exts]
    have hB : B ∈ (StripKind.sameClass A B).exts := by simp [StripKind.exts]
    simp only [StripKind.extCls, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hp hq
    simp only [StripKind.variantRules, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hr
    simp only [vset, StripKind.A₁, StripKind.A₂, mem_filter] at hu hv
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp only at hup hvq
    · exact hclique A hA u hup v hvq huv
    · rcases hr with rfl | rfl | rfl | rfl <;> simp_all
      exact hclique B hB u hu.2 v hvq huv
    · rcases hr with rfl | rfl | rfl | rfl <;> simp_all
      exact hclique B hB u hup v hv.2 huv
    · exact hclique B hB u hup v hvq huv

end Strip

namespace StripComposition

variable {ι κ : Type*} (C : StripComposition V ι κ)

omit [DecidableEq V] in
/-- A vertex of an extremity of strip `j` is a vertex of strip `j`. -/
theorem mem_verts_of_mem_extCls {j : ι} {p : Finset V × κ} (hp : p ∈ C.extCls j) {u : V}
    (hu : u ∈ p.1) : u ∈ (C.strip j).verts :=
  C.ext_subset j _ (StripKind.fst_mem_exts_of_mem_extCls hp) hu

/-- **Every boundary variant of every strip is an induced subgraph of the composition**
(FOS14, Definitions 2.2 and 2.3; Proposition 5.1 (iii)): on the vertices of a variant `G_i \ X`, the
adjacency of the composition `G` is that of the strip `G_i`. -/
theorem variant_adj_iff (i : ι) {r : Bool → Bool → Bool}
    (hr : r ∈ (C.strip i).kind.variantRules) {u v : V}
    (hu : u ∈ (C.strip i).vset r) (hv : v ∈ (C.strip i).vset r) :
    C.graph.Adj u v ↔ (C.strip i).graph.Adj u v := by
  have huV : u ∈ (C.strip i).verts := (mem_filter.1 hu).1
  have hvV : v ∈ (C.strip i).verts := (mem_filter.1 hv).1
  constructor
  · rintro ⟨huv, ⟨j, huj, hvj, ha⟩ | ⟨j, j', p, hp, q, hq, hpq, hup, hvq⟩⟩
    · obtain rfl := C.eq_of_mem_verts huV huj
      exact ha
    · obtain rfl := C.eq_of_mem_verts huV (C.mem_verts_of_mem_extCls hp hup)
      obtain rfl := C.eq_of_mem_verts hvV (C.mem_verts_of_mem_extCls hq hvq)
      exact (C.strip i).adj_of_classEdge (C.cls_consistent i) (C.ext_clique i) hr hp hq hpq
        hup hvq huv hu hv
  · intro ha
    exact ⟨ha.ne, Or.inl ⟨i, huV, hvV, ha⟩⟩

end StripComposition

/-- **Every boundary variant is an induced subgraph of `G`, derived from the field `graph_eq`** of
`NS21Output.Valid` (Proposition 5.1 (iii), first part): if `G` is the composition of the strips, then
every boundary variant of every strip is an induced subgraph of `G`. -/
theorem NS21Output.variant_induced_of_graph_eq {G : SimpleGraph V} (o : NS21Output V)
    (graph_eq : ∀ u v, o.C.graph.Adj u v ↔ G.Adj u v) :
    ∀ i, ∀ p ∈ (o.C.strip i).kind.variantRules,
      ∀ u ∈ (o.C.strip i).vset p, ∀ v ∈ (o.C.strip i).vset p,
        ((o.C.strip i).graph.Adj u v ↔ G.Adj u v) := by
  intro i p hp u hu v hv
  rw [← graph_eq]
  exact (o.C.variant_adj_iff i hp hu hv).symm


/-- **Every boundary variant of a valid output is an induced subgraph of `G`** (Proposition 5.1
(iii), first part), proved from the field `graph_eq` (`variant_induced_of_graph_eq`). -/
theorem NS21Output.Valid.variant_induced {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {o : NS21Output V} (hV : o.Valid R G) :
    ∀ i, ∀ p ∈ (o.C.strip i).kind.variantRules,
      ∀ u ∈ (o.C.strip i).vset p, ∀ v ∈ (o.C.strip i).vset p,
        ((o.C.strip i).graph.Adj u v ↔ G.Adj u v) :=
  o.variant_induced_of_graph_eq hV.graph_eq

/-- The result of the decomposition algorithm (Proposition 5.1): either `G` is recognized as
`{claw, net}`-free, or it is decomposed into strips. As for the input format `AdjList` of the cost
model, which carries the proofs that its lists are duplicate-free and complete, the output lists
of the strips carry the proof `ListsOK` that they encode the strips (the output format of the
decomposition); this makes the lists usable as adjacency lists (`mkAdj`) inside the algorithm. -/
inductive NS21Result (V : Type) where
  | clawNetFree
  | strips (o : NS21Output V) (hL : o.ListsOK)

/-- **Proposition 5.1** ([NS21, FOS14]): in `O(n²)` time, a connected claw-free graph `G` with
`α(G) ≥ 4` can either be recognized as `{claw, net}`-free, or be decomposed into a family of strips
with the properties `NS21Output.Valid`. This is the statement used by the running-time proofs of
Section 5; it is **not** a hypothesis of the final theorems: it is proved in
`MwssClawFree.NS21.Spec` (`NS21.ns21Spec_of_algSpec_weak`) from the output specification of the
algorithm of [NS21] (`NS21.NS21AlgSpec`), the statements of [NS21, Lemmas 4.7 and 4.12]
(`NS21.NS21Lemma47weak`, `NS21.NS21Lemma412weak`) and Fouquet's lemma (`NS21.FouquetLemma`). That every boundary variant is an induced subgraph of
`G` (Proposition 5.1 (iii), first part) is proved from `graph_eq`
(`NS21Output.variant_induced_of_graph_eq`). -/
def NS21Spec (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (ns21 : GraphAlg NS21Result) (c : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G), ClawFree G → G.Connected → 4 ≤ alpha G →
      (match (ns21 G I).ret with
        | .clawNetFree => ClawNetFree G
        | .strips o _ => o.Valid R G) ∧
      (ns21 G I).time ≤ c * (Fintype.card W ^ 2 + 1)

/-! ## Phase II in the cost model -/

section Phase2

/-- Writing `f v` into the cell of every vertex of `l`, in order. -/
theorem foldl_update_eq {α β : Type} [DecidableEq α] (f : α → β) (l : List α) (A : α → β) :
    l.foldl (fun A v => Function.update A v (f v)) A = fun u => if u ∈ l then f u else A u := by
  induction l generalizing A with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih]
    funext u
    by_cases hu : u ∈ l
    · simp [hu]
    · by_cases huv : u = v
      · subst huv; simp [hu]
      · simp [hu, huv, Function.update_of_ne huv]

/-- A membership array for the list `l`: one write per vertex to create it, one per element of
`l`. -/
def markM (xs l : List V) : TimeM (V → Bool) := do
  let A ← Arr.init xs false
  l.foldlM (fun A v => Arr.write A v true) A

theorem ret_markM (xs l : List V) : (markM xs l).ret = fun v => decide (v ∈ l) := by
  unfold markM
  simp only [ret_bind, Arr.ret_init, ret_foldlM, Arr.ret_write]
  rw [foldl_update_eq (fun _ => true)]
  funext v; by_cases h : v ∈ l <;> simp [h]

theorem time_markM (xs l : List V) : (markM xs l).time = xs.length + l.length := by
  unfold markM
  simp only [time_bind, Arr.time_init, Arr.ret_init]
  congr 1
  generalize (fun _ : V => false) = A
  induction l generalizing A with
  | nil => rfl
  | cons v l ih => simp only [List.foldlM, time_bind, Arr.time_write, Arr.ret_write, ih,
      List.length_cons]; omega

/-- Filter a list with a test written in the cost model (the result is in reverse order): the test
and one step per kept element. -/
def filterRevM (keep : V → TimeM Bool) (l : List V) : TimeM (List V) :=
  l.foldlM (fun acc v => do
    let b ← keep v
    if b then step (v :: acc) else pure acc) []

theorem ret_filterRevM (keep : V → TimeM Bool) (l : List V) :
    (filterRevM keep l).ret = (l.filter fun v => (keep v).ret).reverse := by
  unfold filterRevM
  rw [ret_foldlM]
  suffices h : ∀ acc : List V, l.foldl (fun acc v => ((do
      let b ← keep v
      if b then step (v :: acc) else pure acc) : TimeM (List V)).ret) acc =
      (l.filter fun v => (keep v).ret).reverse ++ acc by simpa using h []
  intro acc
  induction l generalizing acc with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih]
    by_cases hv : (keep v).ret <;> simp [hv, List.filter_cons]

theorem time_filterRevM_le (keep : V → TimeM Bool) (hk : ∀ v, (keep v).time ≤ 3) (l : List V) :
    (filterRevM keep l).time ≤ 4 * l.length := by
  unfold filterRevM
  refine (time_foldlM_le _ _ _ 4 fun acc v _ => ?_).trans (by rw [Nat.mul_comm])
  simp only [time_bind]
  have := hk v
  split <;> simp <;> omega

/-- The membership test of a boundary variant: read the two membership arrays, apply the rule. -/
def keepM (A₁ A₂ : V → Bool) (p : Bool → Bool → Bool) (v : V) : TimeM Bool := do
  let a ← Arr.read A₁ v
  let b ← Arr.read A₂ v
  step (!(p a b))

@[simp] theorem ret_keepM (A₁ A₂ : V → Bool) (p : Bool → Bool → Bool) (v : V) :
    (keepM A₁ A₂ p v).ret = !(p (A₁ v) (A₂ v)) := rfl

@[simp] theorem time_keepM (A₁ A₂ : V → Bool) (p : Bool → Bool → Bool) (v : V) :
    (keepM A₁ A₂ p v).time = 3 := rfl

namespace NS21Output

variable (o : NS21Output V)

/-- The test "the vertex `v` is kept in the boundary variant of rule `p` of strip `i`", from the
extremity lists. -/
def keepB (i : Fin o.k) (p : Bool → Bool → Bool) (v : V) : Bool :=
  !(p (decide (v ∈ o.e₁ i)) (decide (v ∈ o.e₂ i)))

/-- The vertex set of the boundary variant of rule `p` of strip `i`. -/
def vsetL (i : Fin o.k) (p : Bool → Bool → Bool) : Finset V :=
  (o.C.strip i).verts.filter fun v => o.keepB i p v = true

theorem vsetL_eq {o : NS21Output V} (hL : o.ListsOK) (i : Fin o.k) (p : Bool → Bool → Bool) :
    o.vsetL i p = (o.C.strip i).vset p := by
  ext v
  simp only [vsetL, Strip.vset, mem_filter, keepB, Bool.not_eq_true']
  rw [show decide (v ∈ o.e₁ i) = decide (v ∈ (o.C.strip i).kind.A₁) from
      decide_eq_decide.2 (hL.mem_e₁ i v),
    show decide (v ∈ o.e₂ i) = decide (v ∈ (o.C.strip i).kind.A₂) from
      decide_eq_decide.2 (hL.mem_e₂ i v)]

theorem vsetL_subset (i : Fin o.k) (p : Bool → Bool → Bool) : o.vsetL i p ⊆ (o.C.strip i).verts :=
  filter_subset _ _

/-- The vertex list of the variant (specification). -/
def vsS (i : Fin o.k) (p : Bool → Bool → Bool) : List V :=
  ((o.vl i).filter (o.keepB i p)).reverse

/-- The adjacency lists of the variant (specification). -/
def adjS (i : Fin o.k) (p : Bool → Bool → Bool) (u : V) : List V :=
  if u ∈ o.vsS i p then ((o.al i u).filter (o.keepB i p)).reverse else []

/-- **The adjacency lists of a boundary variant**, computed from those of the strip: filter the
vertex list and every adjacency list with the membership test of the variant. -/
def variantListsM (i : Fin o.k) (A₁ A₂ : V → Bool) (p : Bool → Bool → Bool) (xs : List V) :
    TimeM (List V × (V → List V)) := do
  let vs' ← filterRevM (keepM A₁ A₂ p) (o.vl i)
  let adj₀ ← Arr.init xs ([] : List V)
  let adj ← vs'.foldlM (fun A u => do
    let l ← filterRevM (keepM A₁ A₂ p) (o.al i u)
    Arr.write A u l) adj₀
  pure (vs', adj)

theorem ret_variantListsM (i : Fin o.k) (p : Bool → Bool → Bool) (xs : List V) :
    (o.variantListsM i (fun v => decide (v ∈ o.e₁ i)) (fun v => decide (v ∈ o.e₂ i)) p xs).ret =
      (o.vsS i p, o.adjS i p) := by
  unfold variantListsM
  simp only [ret_bind, ret_pure, ret_filterRevM, ret_keepM, Arr.ret_init, ret_foldlM,
    Arr.ret_write]
  rw [foldl_update_eq (fun u => ((o.al i u).filter fun v =>
    !(p (decide (v ∈ o.e₁ i)) (decide (v ∈ o.e₂ i)))).reverse)]
  rfl

/-- The total size of the adjacency lists of strip `i`. -/
def size (i : Fin o.k) : ℕ := ((o.vl i).map fun u => (o.al i u).length).sum

theorem time_variantListsM_le (i : Fin o.k) (A₁ A₂ : V → Bool) (p : Bool → Bool → Bool)
    (xs : List V) :
    (o.variantListsM i A₁ A₂ p xs).time ≤ 5 * (o.vl i).length + xs.length + 4 * o.size i := by
  unfold variantListsM
  simp only [time_bind, time_pure, Arr.time_init, Arr.ret_init]
  have h1 := time_filterRevM_le (keepM A₁ A₂ p) (fun v => by simp) (o.vl i)
  set vs' := (filterRevM (keepM A₁ A₂ p) (o.vl i)).ret
  have h2 := time_foldlM_le_sum (fun A u => do
      let l ← filterRevM (keepM A₁ A₂ p) (o.al i u)
      Arr.write A u l) (fun _ => []) vs' (fun u => 1 + 4 * (o.al i u).length) (fun A u _ => by
        simp only [time_bind, Arr.time_write]
        have := time_filterRevM_le (keepM A₁ A₂ p) (fun v => by simp) (o.al i u)
        omega)
  have h3 : (vs'.map fun u => 1 + 4 * (o.al i u).length).sum ≤
      ((o.vl i).map fun u => 1 + 4 * (o.al i u).length).sum := by
    simp only [vs', ret_filterRevM, List.map_reverse, List.sum_reverse]
    exact ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _)
  have h4 : ((o.vl i).map fun u => 1 + 4 * (o.al i u).length).sum =
      (o.vl i).length + 4 * o.size i := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp [size]
  simp only [Arr.ret_init] at h2
  omega

theorem mem_vsS {o : NS21Output V} (hL : o.ListsOK) {i : Fin o.k} {p : Bool → Bool → Bool} {v : V} :
    v ∈ o.vsS i p ↔ v ∈ o.vsetL i p := by
  simp [vsS, vsetL, hL.mem_vl]

theorem mem_adjS {o : NS21Output V} (hL : o.ListsOK) {i : Fin o.k} {p : Bool → Bool → Bool}
    {u v : V} (hu : u ∈ o.vsetL i p) :
    v ∈ o.adjS i p u ↔ v ∈ o.vsetL i p ∧ (o.C.strip i).graph.Adj u v := by
  have hu' : u ∈ o.vsS i p := (mem_vsS hL).2 hu
  simp only [adjS, if_pos hu', List.mem_reverse, List.mem_filter,
    hL.mem_al i u (o.vsetL_subset i p hu), vsetL, mem_filter]
  tauto

theorem nodup_vsS {o : NS21Output V} (hL : o.ListsOK) (i : Fin o.k) (p : Bool → Bool → Bool) :
    (o.vsS i p).Nodup :=
  List.nodup_reverse.2 ((hL.vl_nodup i).filter _)

theorem nodup_adjS {o : NS21Output V} (hL : o.ListsOK) (i : Fin o.k) (p : Bool → Bool → Bool)
    (u : V) : (o.adjS i p u).Nodup := by
  unfold adjS; split_ifs
  · exact List.nodup_reverse.2 ((hL.al_nodup i u).filter _)
  · exact List.nodup_nil

/-- **The adjacency lists of a boundary variant**, as an `AdjList` of the induced subgraph, built
from the lists computed by `variantListsM` (the coercion of a vertex to the subtype costs
nothing). -/
def mkAdj {o : NS21Output V} (hL : o.ListsOK) (i : Fin o.k) (p : Bool → Bool → Bool)
    (r : List V × (V → List V)) (hr : r = (o.vsS i p, o.adjS i p)) :
    AdjList (indG (o.C.strip i).graph (o.vsetL i p)) where
  vs := r.1.pmap Subtype.mk fun v hv => by rw [hr] at hv; exact (mem_vsS hL).1 hv
  adj u := (r.2 u.1).pmap Subtype.mk fun v hv => by
    rw [hr] at hv; exact ((mem_adjS hL u.2).1 hv).1
  vs_nodup := by
    subst hr
    exact (nodup_vsS hL i p).pmap fun _ _ _ _ h => congrArg Subtype.val h
  mem_vs v := by
    subst hr
    rw [List.mem_pmap]
    exact ⟨v.1, (mem_vsS hL).2 v.2, rfl⟩
  adj_nodup u := by
    subst hr
    exact (nodup_adjS hL i p u.1).pmap fun _ _ _ _ h => congrArg Subtype.val h
  mem_adj u v := by
    subst hr
    rw [List.mem_pmap, indG_adj]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ((mem_adjS hL u.2).1 ha).2
    · intro h; exact ⟨v.1, (mem_adjS hL u.2).2 ⟨v.2, h⟩, rfl⟩

theorem sum_length_mkAdj_le {o : NS21Output V} (hL : o.ListsOK) (i : Fin o.k)
    (p : Bool → Bool → Bool) (r : List V × (V → List V)) (hr : r = (o.vsS i p, o.adjS i p)) :
    ((mkAdj hL i p r hr).vs.map fun v => ((mkAdj hL i p r hr).adj v).length).sum ≤ o.size i := by
  subst hr
  simp only [mkAdj, List.map_pmap, List.length_pmap]
  rw [List.pmap_eq_map (f := fun a => (o.adjS i p a).length)]
  calc ((o.vsS i p).map fun a => (o.adjS i p a).length).sum
      ≤ ((o.vsS i p).map fun a => (o.al i a).length).sum := by
        refine List.sum_le_sum fun a _ => ?_
        unfold adjS; split_ifs
        · rw [List.length_reverse]; exact List.length_filter_le _ _
    _ ≤ o.size i := by
        simp only [vsS, List.map_reverse, List.sum_reverse, size]
        exact (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

end NS21Output

/-! ### Elementary bounds -/

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq (∑ i ∈ s, f i), Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]; exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) hi)

theorem card_edgeFinset_le_sq {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ Fintype.card W * Fintype.card W := by
  refine (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)).trans ?_
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem sqrt_edges_le {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.sqrt G.edgeFinset.card ≤ Fintype.card W := by
  have := Nat.sqrt_le_sqrt (card_edgeFinset_le_sq G)
  rwa [Nat.sqrt_eq] at this

/-- The stability number does not increase under induced embeddings. -/
theorem alpha_le_of_embedding {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W']
    [DecidableEq W'] {G : SimpleGraph W} [DecidableRel G.Adj] {G' : SimpleGraph W'}
    [DecidableRel G'.Adj] (φ : W' ↪ W) (hadj : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v)) :
    alpha G' ≤ alpha G := by
  obtain ⟨S, hS, hcard⟩ := exists_stable_card_alpha G'
  have hst : IsStable G (S.map φ) := by
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact hS hx' hy' ((hadj x' y').2 hxy)
  rw [← hcard, ← card_map φ]
  exact card_le_alpha G hst

/-! ### Solving one boundary variant -/

variable [Fintype V] (comps : CompAlg) (ns17 : GraphAlg Finset) (thm4_2 : Thm4_2Cost R)
  (ns16 : MWSSAlg R)

/-- **Cost of solving a graph one component at a time with the choice of the algorithm of
Section 5.1** (proof of Lemma 5.1): `O(n² + n + m + 1)`, using `∑_D n_D √m_D ≤ ∑_D n_D² ≤ n²`,
`∑_D n_D = n`, `∑_D m_D ≤ m` and at most `n` components. -/
theorem time_compsChoose_le {W : Type} [Fintype W] [DecidableEq W] (Gv : SimpleGraph W)
    [DecidableRel Gv.Adj] (J : AdjList Gv) (w : W → R) {cc c17 c16 : ℕ}
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (hcond : ∀ K ∈ (comps Gv J).ret, ClawFree (indG Gv K.D) ∧ (indG Gv K.D).Connected ∧
      (4 ≤ alpha (indG Gv K.D) → ClawNetFree (indG Gv K.D))) :
    (comps Gv J).time + (byComponents (comps Gv J).ret fun K =>
        chooseSolve _ ns17 thm4_2 ns16 K.I fun x => w x.1).time ≤
      (cc + (c17 + thm4_2.C + c16) + 2) * (Fintype.card W ^ 2 + 2 * Fintype.card W +
        Gv.edgeFinset.card + 1) := by
  obtain ⟨hLc, hct⟩ := hcomps Gv J
  beta_reduce at hct hLc
  set L := (comps Gv J).ret
  set n := Fintype.card W
  set m := Gv.edgeFinset.card
  have hb := time_byComponents_le L (fun K => chooseSolve _ ns17 thm4_2 ns16 K.I fun x => w x.1)
  have hterm : ∀ K ∈ L, (chooseSolve _ ns17 thm4_2 ns16 K.I fun x => w x.1).time + 2 * K.D.card +
      2 * (indG Gv K.D).edgeFinset.card ≤
      (c17 + thm4_2.C + c16) * (K.D.card ^ 2 + K.D.card + (indG Gv K.D).edgeFinset.card + 1) +
        2 * K.D.card + 2 * (indG Gv K.D).edgeFinset.card := by
    intro K hK
    obtain ⟨h1, h2, h3⟩ := hcond K hK
    have ht := time_chooseSolve_le (thm4_2 := thm4_2) h17 h16 K.I (fun x => w x.1) h1 h2 h3
    beta_reduce at ht
    rw [Fintype.card_coe] at ht
    have hs := sqrt_edges_le (indG Gv K.D)
    rw [Fintype.card_coe] at hs
    have h4 : K.D.card * Nat.sqrt (indG Gv K.D).edgeFinset.card ≤ K.D.card ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ hs
    have h5 := Nat.mul_le_mul_left (c17 + thm4_2.C + c16) (show K.D.card * Nat.sqrt (indG Gv K.D).edgeFinset.card +
      K.D.card + (indG Gv K.D).edgeFinset.card + 1 ≤ K.D.card ^ 2 + K.D.card +
      (indG Gv K.D).edgeFinset.card + 1 by omega)
    omega
  have hsum1 := List.sum_le_sum hterm
  rw [hLc.sum_map_eq, hLc.sum_map_eq] at hsum1
  rw [hLc.sum_map_eq] at hb
  have hn := hLc.sum_card_D
  have hm := hLc.sum_edges_le
  have hk := hLc.card_le
  have hsq : ∑ K ∈ L.toFinset, K.D.card ^ 2 ≤ n ^ 2 :=
    calc _ ≤ (∑ K ∈ L.toFinset, K.D.card) ^ 2 := sum_sq_le_sq_sum _ _
      _ = n ^ 2 := by rw [hn]
  have hdist : ∑ K ∈ L.toFinset, ((c17 + thm4_2.C + c16) * (K.D.card ^ 2 + K.D.card +
      (indG Gv K.D).edgeFinset.card + 1) + 2 * K.D.card + 2 * (indG Gv K.D).edgeFinset.card) =
      (c17 + thm4_2.C + c16) * (∑ K ∈ L.toFinset, K.D.card ^ 2 + ∑ K ∈ L.toFinset, K.D.card +
        ∑ K ∈ L.toFinset, (indG Gv K.D).edgeFinset.card + L.toFinset.card) +
      2 * ∑ K ∈ L.toFinset, K.D.card + 2 * ∑ K ∈ L.toFinset, (indG Gv K.D).edgeFinset.card := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib,
      sum_add_distrib, sum_add_distrib, card_eq_sum_ones]
  have hcp : (c17 + thm4_2.C + c16) * (∑ K ∈ L.toFinset, K.D.card ^ 2 + ∑ K ∈ L.toFinset, K.D.card +
      ∑ K ∈ L.toFinset, (indG Gv K.D).edgeFinset.card + L.toFinset.card) ≤
      (c17 + thm4_2.C + c16) * (n ^ 2 + 2 * n + m + 1) := Nat.mul_le_mul_left _ (by omega)
  have hcc : cc * (n + m + 1) ≤ cc * (n ^ 2 + 2 * n + m + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.add_mul]
  omega

namespace NS21Output

variable {o : NS21Output V}

/-- The core of the solution of a boundary variant given by its adjacency lists `J`: relabel it,
compute its connected components, solve each one with the choice of the algorithm of Section 5.1,
and take the union.

**Subtype indexing.** The variant is a graph on the vertex type `{v // v ∈ U}` (`U` its vertex set),
on which the algorithms index their arrays (`Arr.init` charged `|U|`) and read the weight of `x` as
`w x.1`. On a machine this is the relabelling of the variant to dense identifiers `0, …, |U| - 1`
(one pass over its vertices, writing the new identifier of each vertex in a global array of size
`n` allocated once, and one pass over its adjacency lists to translate them), which is **charged
explicitly** here: `|U| + 2 m_U` steps, one per vertex and one per cell of the adjacency lists `J`.
The components are relabelled in turn inside `byComponents` (`relabelCost`). -/
def variantCore (i : Fin o.k) (p : Bool → Bool → Bool) (w : V → R)
    (J : AdjList (indG (o.C.strip i).graph (o.vsetL i p))) : TimeM (Finset V) := do
  let _ ← steps (J.vs.length + (J.vs.map fun v => (J.adj v).length).sum) ()
  let L ← comps _ J
  let S ← byComponents L fun K => chooseSolve _ ns17 thm4_2 ns16 K.I fun x => w x.1.1
  steps S.card (S.map (Function.Embedding.subtype _))

/-- **Solving a boundary variant** (Section 5.1 and proof of Lemma 5.1): build its adjacency lists
from those of the strip, solve it one component at a time, and compute the optimal value (one
addition per vertex of the returned set). The membership arrays of the two extremities are given,
with the proof of their content. -/
def solveVariant (hL : o.ListsOK) (i : Fin o.k) (p : Bool → Bool → Bool) (xs : List V)
    (mA₁ : {f : V → Bool // f = fun v => decide (v ∈ o.e₁ i)})
    (mA₂ : {f : V → Bool // f = fun v => decide (v ∈ o.e₂ i)}) (w : V → R) :
    TimeM (R × Finset V) := do
  let r ← withSpec (o.variantListsM i mA₁.val mA₂.val p xs) (o.vsS i p, o.adjS i p)
    (by rw [mA₁.2, mA₂.2]; exact o.ret_variantListsM i p xs)
  let S ← variantCore comps ns17 thm4_2 ns16 i p w (mkAdj hL i p r.val r.property)
  steps (2 * S.card) (wt w S, S)

variable {comps ns17 thm4_2 ns16} {G : SimpleGraph V} [DecidableRel G.Adj] {cc c17 c16 : ℕ}

/-- The three conditions of `chooseSolve_isMWSS` hold on every component of a boundary variant:
it is claw-free (an induced subgraph of `G`, Proposition 5.1 (iii)), connected, and, if its stability
number is at least four, `{claw, net}`-free (the strip is then of the second kind, Proposition 5.1
(iii)). -/
theorem variant_component_conditions (hV : o.Valid R G) (hcf : ClawFree G) (i : Fin o.k)
    {p : Bool → Bool → Bool} (hp : p ∈ (o.C.strip i).kind.variantRules)
    {L : List (Component (indG (o.C.strip i).graph (o.vsetL i p)))}
    (hLc : IsComponentList _ L) {K : Component (indG (o.C.strip i).graph (o.vsetL i p))}
    (hK : K ∈ L) :
    ClawFree (indG (indG (o.C.strip i).graph (o.vsetL i p)) K.D) ∧
      (indG (indG (o.C.strip i).graph (o.vsetL i p)) K.D).Connected ∧
      (4 ≤ alpha (indG (indG (o.C.strip i).graph (o.vsetL i p)) K.D) →
        ClawNetFree (indG (indG (o.C.strip i).graph (o.vsetL i p)) K.D)) := by
  have hmem : ∀ x : {x // x ∈ K.D}, x.1.1 ∈ (o.C.strip i).vset p := fun x => by
    rw [← vsetL_eq hV.lists]; exact x.1.2
  refine ⟨hcf.of_embedding (fun x => x.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    fun x y => hV.variant_induced i p hp _ (hmem x) _ (hmem y), hLc.connected K hK, fun h4 => ?_⟩
  rcases hV.kinds i with h | h
  · exfalso
    have h3 := h p hp
    rw [← vsetL_eq hV.lists] at h3
    have := alpha_le_of_embedding (G := indG (o.C.strip i).graph (o.vsetL i p))
      (G' := indG (indG (o.C.strip i).graph (o.vsetL i p)) K.D)
      ⟨Subtype.val, Subtype.val_injective⟩ fun _ _ => Iff.rfl
    omega
  · exact h.of_embedding (fun x => ⟨x.1.1, o.vsetL_subset i p x.1.2⟩)
      (by
        intro x y hxy
        have h := congrArg Subtype.val hxy
        simp only at h
        exact Subtype.val_injective (Subtype.val_injective h))
      fun _ _ => Iff.rfl

omit [Fintype V] [IsOrderedAddMonoid R] in
theorem _root_.MwssClawFree.IsMWSSOn.congr_set {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → R}
    {U U' S : Finset V} (h : U = U') (hS : IsMWSSOn G w U S) : IsMWSSOn G w U' S := by
  subst h; exact hS

/-- **Correctness of the solution of a boundary variant**: a maximum-weight stable set of the
variant. -/
theorem variantCore_isMWSSOn (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (i : Fin o.k) {p : Bool → Bool → Bool} (hp : p ∈ (o.C.strip i).kind.variantRules)
    (w : V → R) (J : AdjList (indG (o.C.strip i).graph (o.vsetL i p))) :
    IsMWSSOn (o.C.strip i).graph w ((o.C.strip i).vset p)
      (variantCore comps ns17 thm4_2 ns16 i p w J).ret := by
  obtain ⟨hLc, -⟩ := hcomps _ J
  unfold variantCore
  simp only [ret_bind, ret_steps]
  have hS := byComponents_isMWSS hLc (fun y => w y.1) (sol := fun K =>
    chooseSolve _ ns17 thm4_2 ns16 K.I fun x => w x.1.1) fun K hK => by
      obtain ⟨h1, h2, h3⟩ := variant_component_conditions hV hcf i hp hLc hK
      exact chooseSolve_isMWSS h17 h16 K.I _ h1 h2 h3
  exact IsMWSSOn.congr_set (vsetL_eq hV.lists i p) (isMWSSOn_map_of_isMWSS_indG hS)

theorem card_vsetL_le (hL : o.ListsOK) (i : Fin o.k) (p : Bool → Bool → Bool) :
    (o.vsetL i p).card ≤ (o.vl i).length := by
  have h1 : (o.vl i).toFinset = (o.C.strip i).verts := by ext v; simp [hL.mem_vl]
  rw [← List.toFinset_card_of_nodup (hL.vl_nodup i), h1]
  exact card_le_card (o.vsetL_subset i p)

/-- **Cost of the solution of a boundary variant** with `n_U` vertices and `m_U` edges:
`O(n_U² + n_U + m_U + 1)`. -/
theorem time_variantCore_le (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (i : Fin o.k) {p : Bool → Bool → Bool} (hp : p ∈ (o.C.strip i).kind.variantRules)
    (w : V → R) (J : AdjList (indG (o.C.strip i).graph (o.vsetL i p))) :
    (variantCore comps ns17 thm4_2 ns16 i p w J).time ≤
      (cc + (c17 + thm4_2.C + c16) + 4) * ((o.vsetL i p).card ^ 2 + 2 * (o.vsetL i p).card +
        (indG (o.C.strip i).graph (o.vsetL i p)).edgeFinset.card + 1) := by
  obtain ⟨hLc, -⟩ := hcomps _ J
  beta_reduce at hLc
  have hJ1 := J.length_vs
  have hJ2 := J.sum_length_adj
  rw [Fintype.card_coe] at hJ1
  unfold variantCore
  simp only [time_bind, time_steps, ret_bind, ret_steps]
  rw [hJ1, hJ2]
  have h := time_compsChoose_le comps ns17 thm4_2 ns16 _ J (fun y => w y.1) hcomps h17 h16
    fun K hK => variant_component_conditions hV hcf i hp hLc hK
  beta_reduce at h
  rw [Fintype.card_coe] at h
  have hS := Finset.card_le_univ ((byComponents (comps _ J).ret fun K =>
    chooseSolve _ ns17 thm4_2 ns16 K.I fun x => w x.1.1).ret)
  rw [Fintype.card_coe] at hS
  set Y := (o.vsetL i p).card ^ 2 + 2 * (o.vsetL i p).card +
    (indG (o.C.strip i).graph (o.vsetL i p)).edgeFinset.card + 1
  have e : (cc + (c17 + thm4_2.C + c16) + 4) * Y = (cc + (c17 + thm4_2.C + c16) + 2) * Y + 2 * Y := by
    ring
  rw [e]
  omega

/-- **Correctness of `solveVariant`**: the computed value is the optimal value of the boundary
variant, and the computed set is a maximum-weight stable set of it. -/
theorem solveVariant_spec (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (i : Fin o.k) {p : Bool → Bool → Bool} (hp : p ∈ (o.C.strip i).kind.variantRules)
    (xs : List V) (mA₁ : {f : V → Bool // f = fun v => decide (v ∈ o.e₁ i)})
    (mA₂ : {f : V → Bool // f = fun v => decide (v ∈ o.e₂ i)}) (w : V → R) :
    (solveVariant comps ns17 thm4_2 ns16 hV.lists i p xs mA₁ mA₂ w).ret.1 =
        alphaW (o.C.strip i).graph w ((o.C.strip i).vset p) ∧
      IsMWSSOn (o.C.strip i).graph w ((o.C.strip i).vset p)
        (solveVariant comps ns17 thm4_2 ns16 hV.lists i p xs mA₁ mA₂ w).ret.2 := by
  unfold solveVariant
  simp only [ret_bind, ret_steps]
  suffices hJ : ∀ J, wt w (variantCore comps ns17 thm4_2 ns16 i p w J).ret =
      alphaW (o.C.strip i).graph w ((o.C.strip i).vset p) ∧
      IsMWSSOn (o.C.strip i).graph w ((o.C.strip i).vset p)
        (variantCore comps ns17 thm4_2 ns16 i p w J).ret from hJ _
  intro J
  have h := variantCore_isMWSSOn (thm4_2 := thm4_2) hV hcf hcomps h17 h16 i hp w J
  exact ⟨((isMWSSOn_iff _ _).1 h).2.2, h⟩

/-- **Cost of `solveVariant`**: `O(n + n_i² + n_i + size_i + 1)` for the `i`-th strip with
`n_i` vertices and adjacency lists of total size `size_i`, on a graph with `n` vertices. -/
theorem time_solveVariant_le (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (i : Fin o.k) {p : Bool → Bool → Bool} (hp : p ∈ (o.C.strip i).kind.variantRules)
    (xs : List V) (mA₁ : {f : V → Bool // f = fun v => decide (v ∈ o.e₁ i)})
    (mA₂ : {f : V → Bool // f = fun v => decide (v ∈ o.e₂ i)}) (w : V → R) :
    (solveVariant comps ns17 thm4_2 ns16 hV.lists i p xs mA₁ mA₂ w).time ≤
      (2 * (cc + (c17 + thm4_2.C + c16)) + 16) *
        (xs.length + (o.vl i).length ^ 2 + (o.vl i).length + o.size i + 1) := by
  unfold solveVariant
  simp only [time_bind, time_steps, ret_bind, time_withSpec]
  set r := (withSpec (o.variantListsM i mA₁.val mA₂.val p xs) (o.vsS i p, o.adjS i p)
    (by rw [mA₁.2, mA₂.2]; exact o.ret_variantListsM i p xs)).ret
  set J := mkAdj hV.lists i p r.val r.property
  have h1 := o.time_variantListsM_le i mA₁.val mA₂.val p xs
  have h2 := time_variantCore_le (thm4_2 := thm4_2) hV hcf hcomps h17 h16 i hp w J
  have h3 := (variantCore_isMWSSOn (thm4_2 := thm4_2) hV hcf hcomps h17 h16 i hp w J).1
  have hS : (variantCore comps ns17 thm4_2 ns16 i p w J).ret.card ≤ (o.vl i).length := by
    rw [← vsetL_eq hV.lists] at h3
    exact (card_le_card h3).trans (card_vsetL_le hV.lists i p)
  have hnU := card_vsetL_le hV.lists i p
  have hmU : (indG (o.C.strip i).graph (o.vsetL i p)).edgeFinset.card ≤ o.size i := by
    have := sum_length_mkAdj_le hV.lists i p r.val r.property
    rw [J.sum_length_adj] at this
    omega
  set K := cc + (c17 + thm4_2.C + c16) + 4
  set Y := xs.length + (o.vl i).length ^ 2 + (o.vl i).length + o.size i + 1
  have hsq := Nat.pow_le_pow_left hnU 2
  have h2' : K * ((o.vsetL i p).card ^ 2 + 2 * (o.vsetL i p).card +
      (indG (o.C.strip i).graph (o.vsetL i p)).edgeFinset.card + 1) ≤ K * (2 * Y) :=
    Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ 5 * Y + K * (2 * Y) + 2 * Y := by omega
    _ ≤ (2 * (cc + (c17 + thm4_2.C + c16)) + 16) * Y := by
      have e : 5 * Y + K * (2 * Y) + 2 * Y + Y = (2 * (cc + (c17 + thm4_2.C + c16)) + 16) * Y := by
        simp only [K]; ring
      omega

/-! ### One strip, and all the strips -/

variable (comps ns17 thm4_2 ns16)

/-- **Phase II for one strip**: the membership arrays of the two extremities, then the kind of the
strip is read (one step: the tag `one`/`sameClass`/`diffClass` of `(o.C.strip i).kind` is part of
the output of the decomposition, Proposition 5.1, and determines the at most four boundary variants
`variantRules`), then every boundary variant is solved; the result lists, for each variant, its
optimal value and a maximum-weight stable set.

**Array allocation.** The two membership arrays (`markM`) and, for every variant, the array of
adjacency lists (`variantListsM`) are allocated afresh over the whole vertex list `xs` of `G`,
at a cost of `n` steps each. This is at most `6 n` steps per strip, `O(k n) = O(n²)` over the `k ≤ n`
strips, which is within the `O(n²)` bound of Lemma 5.1 (`time_phase2M_le`) and is charged there. An
implementation that allocates these arrays once and resets only the entries it has written would
spend `O(n_i)` per strip, but this would not change any bound stated in the paper, so the simpler
version is formalized. -/
def solveStrip (hL : o.ListsOK) (i : Fin o.k) (xs : List V) (w : V → R) :
    TimeM (List (R × Finset V)) := do
  let mA₁ ← withSpec (markM xs (o.e₁ i)) _ (ret_markM xs (o.e₁ i))
  let mA₂ ← withSpec (markM xs (o.e₂ i)) _ (ret_markM xs (o.e₂ i))
  let kd ← step (o.C.strip i).kind
  kd.variantRules.mapM fun p =>
    solveVariant comps ns17 thm4_2 ns16 hL i p xs mA₁ mA₂ w

/-- **Phase II** (Lemma 5.1): all the strips are processed; the result is stored in an array
indexed by the strips. -/
def phase2M (hL : o.ListsOK) (xs : List V) (w : V → R) : TimeM (Fin o.k → List (R × Finset V)) := do
  let A ← Arr.init (List.finRange o.k) ([] : List (R × Finset V))
  (List.finRange o.k).foldlM (fun A i => do
    let r ← solveStrip comps ns17 thm4_2 ns16 hL i xs w
    Arr.write A i r) A

variable {comps ns17 thm4_2 ns16}

theorem ret_phase2M (hL : o.ListsOK) (xs : List V) (w : V → R) :
    (phase2M comps ns17 thm4_2 ns16 hL xs w).ret =
      fun i => (solveStrip comps ns17 thm4_2 ns16 hL i xs w).ret := by
  unfold phase2M
  simp only [ret_bind, Arr.ret_init, ret_foldlM, Arr.ret_write]
  rw [foldl_update_eq (fun i => (solveStrip comps ns17 thm4_2 ns16 hL i xs w).ret)]
  funext i; simp

/-- **Correctness of Phase II for one strip**: for every boundary variant, the computed value is
its optimal value and the computed set is a maximum-weight stable set of it. -/
theorem solveStrip_spec (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (i : Fin o.k) (xs : List V) (w : V → R) :
    List.Forall₂ (fun p (r : R × Finset V) =>
        r.1 = alphaW (o.C.strip i).graph w ((o.C.strip i).vset p) ∧
          IsMWSSOn (o.C.strip i).graph w ((o.C.strip i).vset p) r.2)
      (o.C.strip i).kind.variantRules (solveStrip comps ns17 thm4_2 ns16 hV.lists i xs w).ret := by
  unfold solveStrip
  simp only [ret_bind, ret_mapM, ret_step]
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro p hp
  exact solveVariant_spec hV hcf hcomps h17 h16 i hp xs _ _ w

/-- The values computed for strip `i` are the optimal values of its boundary variants. -/
theorem map_fst_solveStrip (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (i : Fin o.k) (xs : List V) (w : V → R) :
    (solveStrip comps ns17 thm4_2 ns16 hV.lists i xs w).ret.map Prod.fst =
      (o.C.strip i).variantValues w := by
  have h := solveStrip_spec (thm4_2 := thm4_2) hV hcf hcomps h17 h16 i xs w
  unfold Strip.variantValues
  generalize (solveStrip comps ns17 thm4_2 ns16 hV.lists i xs w).ret = l at h
  generalize (o.C.strip i).kind.variantRules = rs at h ⊢
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.1, ih]

end NS21Output

/-! ### Sums over the strips -/

namespace StripComposition

variable {κ : Type} {ι : Type} [Fintype ι] (C : StripComposition V ι κ)

theorem A₁_mem_exts (i : ι) : (C.strip i).kind.A₁ ∈ (C.strip i).kind.exts := by
  cases h : (C.strip i).kind <;> simp [StripKind.A₁, StripKind.exts]

theorem A₁_subset (i : ι) : (C.strip i).kind.A₁ ⊆ (C.strip i).verts :=
  C.ext_subset i _ (C.A₁_mem_exts i)

theorem A₂_subset (i : ι) : (C.strip i).kind.A₂ ⊆ (C.strip i).verts := by
  have := C.ext_subset i
  cases h : (C.strip i).kind with
  | one A => simp [StripKind.A₂]
  | sameClass A B => rw [h] at this; exact this B (by simp [StripKind.exts])
  | diffClass A B => rw [h] at this; exact this B (by simp [StripKind.exts])

theorem verts_nonempty (i : ι) : (C.strip i).verts.Nonempty :=
  (C.ext_nonempty i _ (C.A₁_mem_exts i)).mono (C.A₁_subset i)

theorem pairwiseDisjoint_verts :
    ((univ : Finset ι) : Set ι).PairwiseDisjoint fun i => (C.strip i).verts :=
  fun _ _ _ _ h => C.verts_disjoint h

theorem biUnion_verts : (univ : Finset ι).biUnion (fun i => (C.strip i).verts) = univ := by
  ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact C.verts_cover v

/-- `∑_i n_i = n` (Proposition 5.1: the vertex sets of the strips partition `V`). -/
theorem sum_card_verts : ∑ i, (C.strip i).verts.card = Fintype.card V := by
  rw [← card_biUnion C.pairwiseDisjoint_verts, C.biUnion_verts, card_univ]

include C in
/-- The number of strips is at most `n`. -/
theorem card_le : Fintype.card ι ≤ Fintype.card V := by
  rw [← C.sum_card_verts, ← card_univ, card_eq_sum_ones]
  exact sum_le_sum fun i _ => (C.verts_nonempty i).card_pos

end StripComposition

namespace NS21Output

variable {o : NS21Output V} {comps ns17 thm4_2 ns16} {G : SimpleGraph V} [DecidableRel G.Adj]
  {cc c17 c16 : ℕ}

theorem length_vl (hL : o.ListsOK) (i : Fin o.k) : (o.vl i).length = (o.C.strip i).verts.card := by
  rw [← List.toFinset_card_of_nodup (hL.vl_nodup i)]
  congr 1; ext v; simp [hL.mem_vl]

theorem length_e₁_le (hL : o.ListsOK) (i : Fin o.k) : (o.e₁ i).length ≤ (o.vl i).length := by
  rw [← List.toFinset_card_of_nodup (hL.e₁_nodup i), length_vl hL]
  exact card_le_card fun v hv => o.C.A₁_subset i ((hL.mem_e₁ i v).1 (List.mem_toFinset.1 hv))

theorem length_e₂_le (hL : o.ListsOK) (i : Fin o.k) : (o.e₂ i).length ≤ (o.vl i).length := by
  rw [← List.toFinset_card_of_nodup (hL.e₂_nodup i), length_vl hL]
  exact card_le_card fun v hv => o.C.A₂_subset i ((hL.mem_e₂ i v).1 (List.mem_toFinset.1 hv))

/-- `∑_i n_i = n`. -/
theorem sum_length_vl (hL : o.ListsOK) : ∑ i, (o.vl i).length = Fintype.card V := by
  simp_rw [length_vl hL]; exact o.C.sum_card_verts

/-- **The adjacency lists of all the strips have total size at most `2m`**: the edges of a strip
are edges of `G` (the total encoded size `O(n²)` of the strips, item (ii) of Proposition 5.1 until
version 16 of the paper, here proved). -/
theorem sum_size_le (hV : o.Valid R G) : ∑ i, o.size i ≤ 2 * G.edgeFinset.card := by
  have hL := hV.lists
  have hdeg : ∀ i, ∀ u ∈ (o.C.strip i).verts, (o.al i u).length ≤ G.degree u := by
    intro i u hu
    rw [← List.toFinset_card_of_nodup (hL.al_nodup i u), ← G.card_neighborFinset_eq_degree]
    refine card_le_card fun v hv => ?_
    obtain ⟨hvV, hadj⟩ := (hL.mem_al i u hu v).1 (List.mem_toFinset.1 hv)
    rw [SimpleGraph.mem_neighborFinset, ← hV.graph_eq]
    exact ⟨hadj.ne, Or.inl ⟨i, hu, hvV, hadj⟩⟩
  have hsize : ∀ i, o.size i ≤ ∑ u ∈ (o.C.strip i).verts, G.degree u := by
    intro i
    unfold size
    rw [← List.sum_toFinset _ (hL.vl_nodup i)]
    have : (o.vl i).toFinset = (o.C.strip i).verts := by ext v; simp [hL.mem_vl]
    rw [this]
    exact sum_le_sum fun u hu => hdeg i u hu
  calc ∑ i, o.size i ≤ ∑ i, ∑ u ∈ (o.C.strip i).verts, G.degree u := sum_le_sum fun i _ => hsize i
    _ = ∑ u, G.degree u := by
        rw [← sum_biUnion o.C.pairwiseDisjoint_verts, o.C.biUnion_verts]
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- **Cost of Phase II for one strip**: `O(n + n_i² + n_i + size_i + 1)`. -/
theorem time_solveStrip_le (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (i : Fin o.k) (xs : List V) (w : V → R) :
    (solveStrip comps ns17 thm4_2 ns16 hV.lists i xs w).time ≤
      (4 * (2 * (cc + (c17 + thm4_2.C + c16)) + 16) + 3) *
        (xs.length + (o.vl i).length ^ 2 + (o.vl i).length + o.size i + 1) := by
  unfold solveStrip
  simp only [time_bind, time_withSpec, time_markM, time_mapM, time_step, ret_step]
  set Cv := 2 * (cc + (c17 + thm4_2.C + c16)) + 16
  set Y := xs.length + (o.vl i).length ^ 2 + (o.vl i).length + o.size i + 1
  have hall : ∀ t ∈ (o.C.strip i).kind.variantRules.map (fun p =>
      (solveVariant comps ns17 thm4_2 ns16 hV.lists i p xs
        (withSpec (markM xs (o.e₁ i)) _ (ret_markM xs (o.e₁ i))).ret
        (withSpec (markM xs (o.e₂ i)) _ (ret_markM xs (o.e₂ i))).ret w).time), t ≤ Cv * Y := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact time_solveVariant_le hV hcf hcomps h17 h16 i hp xs _ _ w
  have hsum := List.sum_le_card_nsmul _ _ hall
  rw [smul_eq_mul, List.length_map] at hsum
  have h4 := Nat.mul_le_mul_right (Cv * Y) ((o.C.strip i).kind.length_variantRules_le)
  have he₁ := length_e₁_le hV.lists i
  have he₂ := length_e₂_le hV.lists i
  calc _ ≤ 3 * Y + 4 * (Cv * Y) := by omega
    _ = (4 * Cv + 3) * Y := by ring

/-- **Lemma 5.1** (`lem:strips-cost`), Phase II: on a graph with `n` vertices and `m` edges,
the optimal values and maximum-weight stable sets of all the boundary variants of all the strips
are computed in `O(n² + n + m + 1)` time, hence `O(n²)` (`m ≤ n²`). -/
theorem time_phase2M_le (hV : o.Valid R G) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (xs : List V) (hxs : xs.length = Fintype.card V) (w : V → R) :
    (phase2M comps ns17 thm4_2 ns16 hV.lists xs w).time ≤
      (2 * (4 * (2 * (cc + (c17 + thm4_2.C + c16)) + 16) + 3) + 2) *
        (Fintype.card V ^ 2 + Fintype.card V + G.edgeFinset.card + 1) := by
  unfold phase2M
  simp only [time_bind, Arr.time_init, List.length_finRange, Arr.ret_init]
  have hf := time_foldlM_le_sum (fun A i => do
      let r ← solveStrip comps ns17 thm4_2 ns16 hV.lists i xs w
      Arr.write A i r) (fun _ => []) (List.finRange o.k)
    (fun i => (4 * (2 * (cc + (c17 + thm4_2.C + c16)) + 16) + 3) * (xs.length + (o.vl i).length ^ 2 + (o.vl i).length + o.size i + 1) + 1)
    (fun A i _ => by
      simp only [time_bind, Arr.time_write]
      have := time_solveStrip_le (thm4_2 := thm4_2) hV hcf hcomps h17 h16 i xs w
      beta_reduce at this ⊢
      omega)
  set Cs := 4 * (2 * (cc + (c17 + thm4_2.C + c16)) + 16) + 3
  set n := Fintype.card V
  set m := G.edgeFinset.card
  rw [← Fin.sum_univ_def] at hf
  have hk : o.k ≤ n := by simpa using o.C.card_le
  have hn := sum_length_vl hV.lists
  have hsq : ∑ i, (o.vl i).length ^ 2 ≤ n ^ 2 :=
    calc _ ≤ (∑ i, (o.vl i).length) ^ 2 := sum_sq_le_sq_sum _ _
      _ = n ^ 2 := by rw [hn]
  have hsz := sum_size_le hV
  have hdist : ∑ i : Fin o.k, (Cs * (xs.length + (o.vl i).length ^ 2 + (o.vl i).length +
      o.size i + 1) + 1) = Cs * (o.k * xs.length + ∑ i, (o.vl i).length ^ 2 +
        ∑ i, (o.vl i).length + ∑ i, o.size i + o.k) + o.k := by
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib]
    simp
  rw [hdist] at hf
  have hkn : o.k * xs.length ≤ n ^ 2 := by rw [hxs, sq]; exact Nat.mul_le_mul_right _ hk
  have hY : Cs * (o.k * xs.length + ∑ i, (o.vl i).length ^ 2 + ∑ i, (o.vl i).length +
      ∑ i, o.size i + o.k) ≤ Cs * (2 * (n ^ 2 + n + m + 1)) := Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ o.k + (Cs * (2 * (n ^ 2 + n + m + 1)) + o.k) := by omega
    _ ≤ 2 * (n ^ 2 + n + m + 1) + Cs * (2 * (n ^ 2 + n + m + 1)) := by omega
    _ = (2 * Cs + 2) * (n ^ 2 + n + m + 1) := by ring

end NS21Output

end Phase2

end MwssClawFree
