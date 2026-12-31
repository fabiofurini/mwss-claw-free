import MwssClawFree.LineGraph

/-!
# The remark on `G⁺` (former Lemma 16) and Corollary 5.3 (Section 5.2: every matching of `H⁺` has at most `α(G)` edges)

Paper objects covered (Section 5):

* Proposition 5.1 (`prop:pipeline`, NS21/FOS14), the parts of items (i) and (iv) used here, and the root
  multigraph: the gadgets are cliques of `G*` (item (i)), `G*` is the line graph of `H` (item (iv)
  until version 22; version 23 builds directly `H⁺` in Section 5.1), and the composition identity and the
  reconstruction (item (iv); item (v) until version 22). In this file, which works for an
  arbitrary graph `G*`, they enter as the explicit hypotheses `FOS14Replacement`,
  `CompositionIdentity` and `IsLineGraphRoot`. For the composition built by the algorithm they are
  proved (`StripComposition.gadget_clique`, `StripComposition.isLineGraphRoot`,
  `StripComposition.compositionIdentity`, and `StripComposition.recon_isMWSS` for the
  reconstruction), so the final theorems of `MwssClawFree.Cost.Main` do not assume them. Item (ii)
  is proved for every composition in `MwssClawFree.Composition` (`StripComposition.prop5_1_ii`),
  from the explicit formulas of `MwssClawFree.Replacement`; item (iii) and the running times are in
  `MwssClawFree.Cost`.
* The remark on `G⁺` in Section 5.1 (Lemma 16, `lem:positive-charge`, until version 22): `lemma16`, with its two parts `lemma16_i` (same optimal value)
  and `lemma16_isMWSS` (every maximum-weight stable set of `G⁺` is one of `G*`). No hypothesis.
* Corollary 5.3 (`cor:matching-cardinality`), for an arbitrary `G*` satisfying the interface:
  `cor5_3_matching_cardinality` (maximum-weight matchings of the positive root `H⁺`),
  `cor5_3_filter_of_isMaxWeightMatching` (maximum-weight matchings of `H`, after their edges of
  weight zero are discarded; a Lean extra since version 23, where Corollary 5.3 is stated for `H⁺`
  only), and `isMaxWeightMatching_of_pos` (a maximum-weight matching of `H⁺`
  is a maximum-weight matching of `H`). The proof of the paper, for every stable set of `G⁺` and
  with no hypothesis, is `StripComposition.card_le_alpha_of_isStable` in
  `MwssClawFree.Composition`; the versions of this file go through the reconstruction.
* A Lean extra, Lemma 16 (ii) of the paper until version 21 and removed in version 22 (both of
  15 December 2026): every maximum-weight stable set `S⁺` of `G⁺` is converted by the reconstruction of FOS14 into a
  maximum-weight stable set `S` of `G` with `|S⁺| ≤ |S| ≤ α(G)` (`reconstruction_card_le`,
  `reconstruction_card_bound`, with the counting step `card_le_card_of_local`, and the composition
  step `lemma16_composition`).
* An example (`Cor5_3Example`) showing that the words "after the root edges of weight zero are
  discarded" in Corollary 5.3 cannot be dropped: a maximum-weight matching of `H` itself may have
  more than `α(G)` edges. It also shows that the hypotheses `FOS14Replacement`,
  `CompositionIdentity` and `IsLineGraphRoot` are jointly satisfiable.

## Modelling

The strips are a finite family `strips : ι → Strip V`. The vertices of the replacement graph `G*`
are the replacement vertices of all strips, the type `ReplVertex strips` of pairs `⟨i, g⟩` with
`g : Fin (strips i).kind.gadgetCard` (`g = 0, 1, 2` stand for `g^i_1, g^i_2, g^i_3`). Their weights
`w*` are given by the formulas of FOS14 (`Strip.wstar`); they are definitions, not hypotheses. The
graph `G*` itself is an arbitrary simple graph on `ReplVertex strips`, about which only the
properties listed in `FOS14Replacement` are assumed. The graph `G⁺` of Section 5.1 is the subgraph of
`G*` induced by `posVerts strips w`, the replacement vertices of nonzero weight; its stable sets are
the stable sets of `G*` contained in `posVerts strips w`, so a maximum-weight stable set of `G⁺` is
expressed by `IsMWSSOn`.

The root multigraph `H` is a loopless multigraph (`Multigraph`, possibly with parallel edges) with
a bijection `φ` between the replacement vertices and the edges of `H` that is an isomorphism from
`G*` onto the line graph `L(H)` (`IsLineGraphRoot`). The weight of a root edge `e` is the weight
`w*(φ⁻¹ e)` of the corresponding replacement vertex (`rootWeight`), as stated for `H⁺` in Section 5.1
(and, for `H`, after Proposition 14 until version 22). The positive root `H⁺` is `H` without the edges of weight
zero (`posEdges`).

## Use of FOS14 and NS21

The remark on `G⁺` (former Lemma 16) holds for an arbitrary composition of strips; its Lean version in this
file needs no hypothesis at all. The interface `FOS14Replacement` is used only by the extra
`reconstruction_card_bound` and by the versions of Corollary 5.3 of this file; the final theorems
do not use it. For the composition built by the algorithm (`MwssClawFree.Composition`, with the
strips of NS21 by `MwssClawFree.NS21.Spec`), the three hypotheses are proved, and the extra is
proved for the reconstruction used by the algorithm (`StripComposition.recon_card_bound`).
-/

namespace MwssClawFree

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {ι : Type*} [Fintype ι]

section Replacement

variable (strips : ι → Strip V)

/-- The vertices of the replacement graph `G*`: the pairs `⟨i, g⟩`, where `g` is a vertex of the
gadget (`K_1` or `K_3`) that replaces the strip `i`. -/
abbrev ReplVertex := Σ i : ι, Fin (strips i).kind.gadgetCard

variable [∀ i, DecidableRel (strips i).graph.Adj] (w : V → R)

/-- The replacement weights `w*` on `V(G*)` (Section 5.1, cases (i)–(iii)). -/
def wstarFn (x : ReplVertex strips) : R := (strips x.1).wstar w x.2

omit [Fintype V] [Fintype ι] in
theorem wstarFn_nonneg (x : ReplVertex strips) : 0 ≤ wstarFn strips w x :=
  (strips x.1).wstar_nonneg w x.2

/-- The vertex set of the graph `G⁺` of Section 5.1: the replacement vertices of nonzero weight. -/
def posVerts : Finset (ReplVertex strips) := univ.filter fun x => wstarFn strips w x ≠ 0

omit [Fintype V] in
/-- Since `w* ≥ 0`, the vertices of `G⁺` are exactly the replacement vertices of positive
weight. -/
theorem mem_posVerts_iff {x : ReplVertex strips} : x ∈ posVerts strips w ↔ 0 < wstarFn strips w x := by
  simp only [posVerts, mem_filter, mem_univ, true_and]
  exact ⟨fun h => lt_of_le_of_ne (wstarFn_nonneg strips w x) (Ne.symm h), ne_of_gt⟩

/-- `S` is a reconstruction of `S*` in the sense of FOS14, Lemma 2.8: `S` is a maximum-weight
stable set of `(G, w)`, and for every selected replacement vertex `g` of the strip `G_i`, the
stable set `S ∩ V(G_i)` inserted in the strip realizes the optimal value `δ_i + w*(g)` of the local
configuration represented by `g` (`Strip.localValue`, see `Strip.delta_add_wstar`). -/
def IsReconstruction (G : SimpleGraph V) (Sstar : Finset (ReplVertex strips)) (S : Finset V) :
    Prop :=
  IsMWSS G w S ∧ ∀ x ∈ Sstar, wt w (S ∩ (strips x.1).verts) = (strips x.1).localValue w x.2

/-- **Interface for the reconstruction** (FOS14, Definition 2.3, Section 2.1 and Lemma 2.8 iterated
over the strips as on p. 20:10; items (i) and (v) of Proposition 5.1 of the paper): `G` is the composition
of the vertex-disjoint strips `strips i`, `Gstar` is the graph `G*` obtained by replacing every
strip with its gadget, and the reconstruction of FOS14, Lemma 2.8, turns every maximum-weight
stable set of `(G*, w*)` into a maximum-weight stable set of `(G, w)`. The final theorems do not
assume it: for the composition built by the algorithm, the fields `verts_disjoint` and
`gadget_clique` are proved (`StripComposition.fos14Replacement`), and the reconstruction used by the
algorithm is proved (`StripComposition.recon_isMWSS`, `StripComposition.recon_card_bound`).

Only the three properties used by `reconstruction_card_le` are recorded. They are properties of the
FOS14 construction for an arbitrary composition of strips. The remark on `G⁺` does not use this interface.

In this file `G` and `Gstar` are parameters constrained by this interface; the composition and the
replacement graph are constructed in `MwssClawFree.Composition`. The field `reconstruction` includes, from FOS14,
Lemma 2.8, the conclusion that the reconstructed set is a maximum-weight stable set of `G`; it does
not include any cardinality bound, which is what `reconstruction_card_le` and the versions of
Corollary 5.3 of this file prove from it. -/
structure FOS14Replacement (G : SimpleGraph V) (Gstar : SimpleGraph (ReplVertex strips)) :
    Prop where
  /-- The strips are vertex-disjoint (FOS14, Definition 2.3; for NS21 the strips are connected
  components of the ungluing `G_S`, NS21, Definition 4.4). -/
  verts_disjoint : Pairwise fun i j => Disjoint (strips i).verts (strips j).verts
  /-- Every gadget is a clique of `G*` (FOS14, Section 2.1: the gadget is `K_1` or `K_3`;
  Proposition 5.1 (i)). -/
  gadget_clique : ∀ i (g g' : Fin (strips i).kind.gadgetCard), g ≠ g' → Gstar.Adj ⟨i, g⟩ ⟨i, g'⟩
  /-- The reconstruction (FOS14, Lemma 2.8 and its proof, iterated over the strips; Proposition
  5.1 (iv)). In FOS14 the reconstruction replaces a selected gadget vertex `g` of the strip `G_i` by
  a maximum-weight stable set `S_i` of the boundary variant represented by `g` (`G_i`,
  `G_i \ A₂`, `G_i \ A₁`, or in case (ii) the graph `Ĝ_i` whose optimum is the maximum of the three
  displayed values), so that `S ∩ V(G_i) = S_i` and `w(S_i) = δ_i + w*(g)`; only this weight is
  recorded. -/
  reconstruction : ∀ Sstar, IsMWSS Gstar (wstarFn strips w) Sstar →
    ∃ S, IsReconstruction strips w G Sstar S

/-- **The composition identity** (FOS14, Lemma 2.8 iterated over the strips, p. 20:10; Proposition
5.1 (iv)): the composition identity `α_w(G) = ∑_i δ_i + α_{w*}(G*)`. For the composition built by
the algorithm it is proved (`StripComposition.compositionIdentity`).

FOS14 proves it for an arbitrary composition of strips. For the strips of NS21 it presupposes that
`G` is their FOS14 composition, which is not explicit in NS21 and is derived in Section S3 of the
Supplementary Information (`app:ns21`), as stated after Proposition 5.1. The remark on `G⁺` does not need it;
it is used only in `lemma16_composition`. -/
def CompositionIdentity (G : SimpleGraph V) [DecidableRel G.Adj]
    (Gstar : SimpleGraph (ReplVertex strips)) [DecidableRel Gstar.Adj] : Prop :=
  alphaW G w univ = ∑ i, (strips i).delta w + alphaW Gstar (wstarFn strips w) univ

variable {strips w}

omit [Fintype V] [Fintype ι] in
/-- **The counting step of the extra `reconstruction_card_le`** (the proof of Lemma 16 (ii) in the
paper until version 21, 15 December 2026). Let `S⁺` be a
stable set of `G*` whose vertices have positive weight, and let `S` be a set that meets, for every
`⟨i, g⟩ ∈ S⁺`, the vertex set of the strip `G_i` in a set of weight `δ_i + w*(g)`. Then
`|S⁺| ≤ |S|`. Each such set has positive weight, because `δ_i ≥ 0` and `w*(g) > 0`, hence it is
non-empty; at most one vertex of `S⁺` belongs to each gadget, because gadgets are cliques; and the
strips are vertex-disjoint. -/
theorem card_le_card_of_local {Gstar : SimpleGraph (ReplVertex strips)}
    (hdisj : Pairwise fun i j => Disjoint (strips i).verts (strips j).verts)
    (hclique : ∀ i (g g' : Fin (strips i).kind.gadgetCard), g ≠ g' → Gstar.Adj ⟨i, g⟩ ⟨i, g'⟩)
    {Splus : Finset (ReplVertex strips)} (hstable : IsStable Gstar Splus)
    (hpos : ∀ x ∈ Splus, 0 < wstarFn strips w x) {S : Finset V}
    (hloc : ∀ x ∈ Splus, wt w (S ∩ (strips x.1).verts) = (strips x.1).localValue w x.2) :
    Splus.card ≤ S.card := by
  set T : ReplVertex strips → Finset V := fun x => S ∩ (strips x.1).verts
  -- distinct vertices of `S⁺` belong to distinct strips
  have hfst : ∀ x ∈ Splus, ∀ y ∈ Splus, x ≠ y → x.1 ≠ y.1 := by
    rintro ⟨i, g⟩ hx ⟨j, g'⟩ hy hxy (rfl : i = j)
    have hgg : g ≠ g' := fun h => hxy (h ▸ rfl)
    exact hstable hx hy (hclique i g g' hgg)
  -- every inserted local set is non-empty
  have hne : ∀ x ∈ Splus, (T x).Nonempty := by
    intro x hx
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 : wt w (T x) = (strips x.1).delta w + wstarFn strips w x := by
      rw [hloc x hx, ← (strips x.1).delta_add_wstar w x.2]; rfl
    have h2 : 0 < (strips x.1).delta w + wstarFn strips w x :=
      add_pos_of_nonneg_of_pos ((strips x.1).delta_nonneg w) (hpos x hx)
    rw [← h1, he] at h2
    simp [wt] at h2
  have hpd : (Splus : Set (ReplVertex strips)).PairwiseDisjoint T := by
    intro x hx y hy hxy
    exact Finset.disjoint_of_subset_left inter_subset_right
      (Finset.disjoint_of_subset_right inter_subset_right (hdisj (hfst x hx y hy hxy)))
  calc Splus.card = ∑ _x ∈ Splus, 1 := by simp
    _ ≤ ∑ x ∈ Splus, (T x).card :=
        Finset.sum_le_sum fun x hx => Finset.card_pos.2 (hne x hx)
    _ = (Splus.biUnion T).card := (Finset.card_biUnion hpd).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => inter_subset_left)

variable (strips w)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (Gstar : SimpleGraph (ReplVertex strips))
  [DecidableRel Gstar.Adj]

omit [Fintype V] [IsOrderedAddMonoid R] in
/-- **The remark on `G⁺`, first part** (Section 5.1; Lemma 16, `lem:positive-charge`, until version 22): the graph `G⁺`, obtained from `G*` by deleting
every replacement vertex of weight zero, has the same maximum weight of a stable set as `G*`. No
external hypothesis is needed. -/
theorem lemma16_i :
    alphaW Gstar (wstarFn strips w) (posVerts strips w) =
      alphaW Gstar (wstarFn strips w) univ :=
  alphaW_filter_ne_zero univ

variable {strips w G Gstar}

omit [Fintype V] [IsOrderedAddMonoid R] in
/-- **The remark on `G⁺`, second part** (Section 5.1; Lemma 16 until version 22): every maximum-weight stable set of `G⁺` is a
maximum-weight stable set of `G*`. -/
theorem lemma16_isMWSS {Splus : Finset (ReplVertex strips)}
    (hS : IsMWSSOn Gstar (wstarFn strips w) (posVerts strips w) Splus) :
    IsMWSS Gstar (wstarFn strips w) Splus := by
  rw [isMWSSOn_iff, lemma16_i] at hS
  exact (isMWSS_iff _ _).2 ⟨hS.2.1, hS.2.2⟩

variable (strips w Gstar) in
omit [Fintype V] [IsOrderedAddMonoid R] in
/-- **The remark on `G⁺`** (Section 5.1; Lemma 16, `lem:positive-charge`, until version 22), in the form of the paper: `G⁺` has the same maximum weight
of a stable set as `G*`, and every maximum-weight stable set of `G⁺` is a maximum-weight stable set
of `G*`. No hypothesis: the statement holds for every graph `G*` on the replacement vertices. -/
theorem lemma16 :
    alphaW Gstar (wstarFn strips w) (posVerts strips w) = alphaW Gstar (wstarFn strips w) univ ∧
      ∀ Splus, IsMWSSOn Gstar (wstarFn strips w) (posVerts strips w) Splus →
        IsMWSS Gstar (wstarFn strips w) Splus :=
  ⟨lemma16_i strips w Gstar, fun _ hS => lemma16_isMWSS hS⟩

omit [IsOrderedAddMonoid R] in
/-- **Composition step of the extra `reconstruction_card_bound`**: with the composition identity,
every maximum-weight stable set `S⁺` of `G⁺` satisfies `α_w(G) = ∑_i δ_i + w*(S⁺)`. -/
theorem lemma16_composition (hcomp : CompositionIdentity strips w G Gstar)
    {Splus : Finset (ReplVertex strips)}
    (hS : IsMWSSOn Gstar (wstarFn strips w) (posVerts strips w) Splus) :
    alphaW G w univ = ∑ i, (strips i).delta w + wt (wstarFn strips w) Splus := by
  rw [hcomp, ((isMWSS_iff _ _).1 (lemma16_isMWSS hS)).2]

/-- **Lean extra: the former Lemma 16 (ii)** (in the paper until version 21, 15 December 2026,
removed there because no proof used it and Corollary 5.3 supersedes it), in a strengthened form:
every maximum-weight stable set `S⁺` of `G⁺` is converted by the reconstruction of FOS14 into a
maximum-weight stable set `S` of `G`, and **every** such reconstruction satisfies
`|S⁺| ≤ |S| ≤ α(G)`. -/
theorem reconstruction_card_le (hF : FOS14Replacement strips w G Gstar)
    {Splus : Finset (ReplVertex strips)}
    (hS : IsMWSSOn Gstar (wstarFn strips w) (posVerts strips w) Splus) :
    (∃ S, IsReconstruction strips w G Splus S) ∧
      ∀ S, IsReconstruction strips w G Splus S → Splus.card ≤ S.card ∧ S.card ≤ alpha G := by
  refine ⟨hF.reconstruction Splus (lemma16_isMWSS hS), fun S hrec => ⟨?_, ?_⟩⟩
  · exact card_le_card_of_local hF.verts_disjoint hF.gadget_clique hS.2.1
      (fun x hx => (mem_posVerts_iff strips w).1 (hS.1 hx)) hrec.2
  · exact card_le_alpha G hrec.1.1

/-- **Lean extra: Lemma 16 with the former item (ii)** (the statement of the paper until
version 21, 15 December 2026): `G⁺` and `G*` have the same maximum weight of a stable set, and every
maximum-weight stable set `S⁺` of `G⁺` can be converted into a maximum-weight stable set `S` of `G`
with `|S⁺| ≤ |S| ≤ α(G)`. This version, for an arbitrary graph `G*`, takes the interface
`FOS14Replacement` as a hypothesis; for the composition built by the algorithm, the bound is proved
without it (`StripComposition.recon_card_bound`). -/
theorem reconstruction_card_bound (hF : FOS14Replacement strips w G Gstar) :
    alphaW Gstar (wstarFn strips w) (posVerts strips w) = alphaW Gstar (wstarFn strips w) univ ∧
    ∀ Splus, IsMWSSOn Gstar (wstarFn strips w) (posVerts strips w) Splus →
      ∃ S, IsReconstruction strips w G Splus S ∧ IsMWSS G w S ∧
        Splus.card ≤ S.card ∧ S.card ≤ alpha G := by
  refine ⟨lemma16_i strips w Gstar, fun Splus hS => ?_⟩
  obtain ⟨⟨S, hrec⟩, hall⟩ := reconstruction_card_le hF hS
  exact ⟨S, hrec, hrec.1, hall S hrec⟩

end Replacement

/-! ## Corollary 5.3 -/

section Root

variable {X E W : Type*} [DecidableEq X]

/-- **The root multigraph** (FOS14, Corollary 2.9, built on Lemma 2.1 (Krausz); Proposition
14 (iv) of the paper until version 22): `G*` is the line graph of the root multigraph `H`, the bijection `φ` between
the replacement vertices and the root edges being a graph isomorphism from `G*` onto `L(H)`. For
the composition built by the algorithm it is proved (`StripComposition.isLineGraphRoot`); the
paper described `H` after Proposition 14 until version 22, and builds `H⁺` directly since version 23. -/
structure IsLineGraphRoot (Gstar : SimpleGraph W) (H : Multigraph X E) (φ : W ≃ E) : Prop where
  /-- `φ` is an isomorphism from `G*` onto `L(H)`. -/
  adj_iff : ∀ a b, Gstar.Adj a b ↔ H.lineGraph.Adj (φ a) (φ b)

variable {Gstar : SimpleGraph W} {H : Multigraph X E} {φ : W ≃ E}

/-- Under the isomorphism `φ`, the stable sets of `G*` correspond to the matchings of `H`, with
the same cardinality (`Finset.card_map`). -/
theorem IsLineGraphRoot.isStable_iff (hroot : IsLineGraphRoot Gstar H φ) {S : Finset W} :
    IsStable Gstar S ↔ H.IsMatching (S.map φ.toEmbedding) := by
  rw [← Multigraph.isStable_lineGraph_iff]
  constructor
  · intro h e he f hf hadj
    obtain ⟨a, ha, rfl⟩ := mem_map.1 he
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hf
    exact h ha hb ((hroot.adj_iff a b).2 hadj)
  · intro h a ha b hb hadj
    exact h (mem_map_of_mem _ ha) (mem_map_of_mem _ hb) ((hroot.adj_iff a b).1 hadj)

omit [LinearOrder R] [IsOrderedAddMonoid R] in
/-- The weight of a set of replacement vertices equals the weight of the corresponding root edges,
when every root edge receives the weight of its replacement vertex. -/
theorem wt_map_equiv (φ : W ≃ E) (c : W → R) (S : Finset W) :
    wt (fun e => c (φ.symm e)) (S.map φ.toEmbedding) = wt c S := by
  simp [wt]

variable [Fintype E] (strips : ι → Strip V) [∀ i, DecidableRel (strips i).graph.Adj] (w : V → R)

/-- The weight of a root edge: the weight of the corresponding replacement vertex
(Section 5.1, description of `H⁺`; of `H` after Proposition 14 until version 22). -/
def rootWeight (φ : ReplVertex strips ≃ E) (e : E) : R := wstarFn strips w (φ.symm e)

/-- The edges of the positive root `H⁺`: the root edges of nonzero weight. -/
def posEdges (φ : ReplVertex strips ≃ E) : Finset E :=
  univ.filter fun e => rootWeight strips w φ e ≠ 0

variable {strips w} {G : SimpleGraph V} [DecidableRel G.Adj]
  {Gstar : SimpleGraph (ReplVertex strips)} [DecidableRel Gstar.Adj] {φ : ReplVertex strips ≃ E}

/-- **Corollary 5.3** (cor:matching-cardinality): after the root edges of weight zero are
discarded, every maximum-weight matching of the root multigraph has at most `α(G)` edges. Here `M`
is a maximum-weight matching of the positive root `H⁺`, that is, of `H` restricted to
`posEdges`. This version, for an arbitrary graph `G*`, takes `FOS14Replacement` and
`IsLineGraphRoot` as hypotheses and goes through the reconstruction; for every composition of
strips, the statement is proved without hypotheses, by the proof of the paper
(`StripComposition.cor5_3_matching_cardinality`). -/
theorem cor5_3_matching_cardinality (hF : FOS14Replacement strips w G Gstar)
    (hroot : IsLineGraphRoot Gstar H φ) {M : Finset E}
    (hM : H.IsMaxWeightMatchingOn (rootWeight strips w φ) (posEdges strips w φ) M) :
    M.card ≤ alpha G := by
  obtain ⟨hMF, hMm, hMmax⟩ := hM
  set Splus := M.map φ.symm.toEmbedding with hSplus
  have hback : Splus.map φ.toEmbedding = M := by
    ext e; simp [hSplus]
  have hS : IsMWSSOn Gstar (wstarFn strips w) (posVerts strips w) Splus := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e, he, rfl⟩ := mem_map.1 hx
      have := hMF he
      simp only [posEdges, rootWeight, mem_filter, mem_univ, true_and] at this
      simpa [posVerts] using this
    · rw [hroot.isStable_iff, hback]; exact hMm
    · intro S' hS'U hS'
      have h1 : S'.map φ.toEmbedding ⊆ posEdges strips w φ := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := mem_map.1 he
        have := hS'U hx
        simp only [posVerts, mem_filter, mem_univ, true_and] at this
        simpa [posEdges, rootWeight] using this
      have h2 := hMmax _ h1 (hroot.isStable_iff.1 hS')
      have hrw : rootWeight strips w φ = fun e => wstarFn strips w (φ.symm e) := rfl
      rw [hrw, wt_map_equiv, ← hback, wt_map_equiv] at h2
      exact h2
  obtain ⟨⟨S, hrec⟩, hall⟩ := reconstruction_card_le hF hS
  have := hall S hrec
  rw [hSplus, card_map] at this
  exact this.1.trans this.2

omit [Fintype V] [IsOrderedAddMonoid R] [Fintype ι] in
/-- A maximum-weight matching of the positive root `H⁺` is a maximum-weight matching of `H`: the
discarded edges have weight zero. -/
theorem isMaxWeightMatching_of_pos {M : Finset E}
    (hM : H.IsMaxWeightMatchingOn (rootWeight strips w φ) (posEdges strips w φ) M) :
    H.IsMaxWeightMatchingOn (rootWeight strips w φ) univ M := by
  refine ⟨subset_univ _, hM.2.1, fun M' _ hM' => ?_⟩
  have hsub : M'.filter (fun e => rootWeight strips w φ e ≠ 0) ⊆ posEdges strips w φ :=
    filter_subset_filter _ (subset_univ _)
  have hmat : H.IsMatching (M'.filter fun e => rootWeight strips w φ e ≠ 0) :=
    fun e he f hf hef => hM' (mem_of_mem_filter e he) (mem_of_mem_filter f hf) hef
  have := hM.2.2 _ hsub hmat
  rwa [wt, Finset.sum_filter_ne_zero] at this

/-- **Corollary 5.3, for the maximum-weight matchings of `H`** (cor:matching-cardinality; the clause on `H` until version 22, a Lean extra since version 23): if `M`
is a maximum-weight matching of the whole root multigraph `H`, then discarding its edges of weight
zero leaves at most `α(G)` edges. Without the discarding the bound can fail, see
`Cor5_3Example.maxWeightMatching_exceeds_alpha`. -/
theorem cor5_3_filter_of_isMaxWeightMatching (hF : FOS14Replacement strips w G Gstar)
    (hroot : IsLineGraphRoot Gstar H φ) {M : Finset E}
    (hM : H.IsMaxWeightMatchingOn (rootWeight strips w φ) univ M) :
    (M.filter fun e => rootWeight strips w φ e ≠ 0).card ≤ alpha G := by
  refine cor5_3_matching_cardinality hF hroot ⟨filter_subset_filter _ (subset_univ _), ?_, ?_⟩
  · exact fun e he f hf hef => hM.2.1 (mem_of_mem_filter e he) (mem_of_mem_filter f hf) hef
  · intro M' _ hM'
    have := hM.2.2 M' (subset_univ _) hM'
    unfold wt at this ⊢
    rwa [Finset.sum_filter_ne_zero]

end Root

/-! ## The discarding of the zero edges in Corollary 5.3 is necessary

A composition of two strips for which a maximum-weight matching of the root multigraph `H`
has more than `α(G)` edges (it uses an edge of weight zero). `G` is the edge `uv` with unit
weights. Strip `0` is the single vertex `v` whose extremity `{v}` is listed twice, in two different
classes `P` and `P'` (allowed by FOS14, Definition 2.2, and used in the paper for the spikes lying in
two S-articulation cliques); strip `1` is the single vertex `u` with extremity `{u}` in `P'`. The
composition is the edge `uv`, `α(G) = 1`, and `α_w(G) = 1`. The replacement weights are
`δ_0 = δ_1 = 0`, `w*(g_1) = w*(g_2) = 0`, `w*(g_3) = w*(g) = 1`. In the root, `g_1 = Px` and
`g = P'y` are disjoint, so `{g_1, g}` is a matching of weight `1 = α_{w*}(G*)` with two edges. -/

namespace Cor5_3Example

/-- The composed graph: the edge `uv`, with `u = 0` and `v = 1`. -/
def G : SimpleGraph (Fin 2) := ⊤

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- Strip `0`: the single vertex `v` with its extremity `{v}` listed twice, in two different classes
(case (iii)); strip `1`: the single vertex `u` with extremity `{u}` (case (i)). -/
def strips : Fin 2 → Strip (Fin 2)
  | 0 => ⟨⊥, {1}, .diffClass {1} {1}⟩
  | 1 => ⟨⊥, {0}, .one {0}⟩

instance : ∀ i, DecidableRel (strips i).graph.Adj
  | 0 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 2)).Adj)
  | 1 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 2)).Adj)

/-- Unit weights. -/
def w : Fin 2 → ℤ := fun _ => 1

/-- The root multigraph: vertices `P = 0`, `P' = 1`, `x = 2`, `y = 3`; edges `g_1 = Px`,
`g_2 = xP'`, `g_3 = PP'` of the triangle of strip `0`, and the pendant edge `g = P'y` of strip `1`. -/
def H : Multigraph (Fin 4) (Fin 4) where
  src := ![0, 2, 0, 1]
  tgt := ![2, 1, 1, 3]
  src_ne_tgt := by decide

/-- The bijection between replacement vertices and root edges. -/
def φfun : ReplVertex strips → Fin 4
  | ⟨0, g⟩ => (g : Fin 3).castLE (by decide)
  | ⟨1, _⟩ => 3

/-- Its inverse. -/
def φinv : Fin 4 → ReplVertex strips
  | 0 => ⟨0, (0 : Fin 3)⟩
  | 1 => ⟨0, (1 : Fin 3)⟩
  | 2 => ⟨0, (2 : Fin 3)⟩
  | 3 => ⟨1, (0 : Fin 1)⟩

/-- The bijection `φ`. -/
def φ : ReplVertex strips ≃ Fin 4 where
  toFun := φfun
  invFun := φinv
  left_inv := by decide
  right_inv := by decide

/-- The replacement graph: the triangle `g_1 g_2 g_3` and the vertex `g` adjacent to `g_2`, `g_3`. -/
def Gstar : SimpleGraph (ReplVertex strips) := H.lineGraph.comap φ

instance : DecidableRel Gstar.Adj := fun a b =>
  inferInstanceAs (Decidable (H.lineGraph.Adj (φ a) (φ b)))

/-- The hypothesis `FOS14Replacement` holds. -/
theorem fos14 : FOS14Replacement strips w G Gstar where
  verts_disjoint := by unfold Pairwise; decide
  gadget_clique := by decide
  reconstruction := by unfold IsReconstruction IsMWSS; decide

/-- The composition identity holds: `α_w(G) = 1 = 0 + α_{w*}(G*)`. -/
theorem comp : CompositionIdentity strips w G Gstar := by
  unfold CompositionIdentity; decide

/-- `G*` is the line graph of `H` (by construction). -/
theorem root : IsLineGraphRoot Gstar H φ := ⟨fun _ _ => Iff.rfl⟩

/-- `{g_1, g} = {Px, P'y}` is a maximum-weight matching of `H` (weight `0 + 1 = 1`). -/
theorem maxM : H.IsMaxWeightMatchingOn (rootWeight strips w φ) univ {0, 3} := by
  unfold Multigraph.IsMaxWeightMatchingOn Multigraph.IsMatching; decide

/-- It has two edges, while `α(G) = 1`. -/
theorem big : alpha G < ({0, 3} : Finset (Fin 4)).card := by decide

/-- The replacement weights: `w*(g_1) = w*(g_2) = 0` and `w*(g_3) = w*(g) = 1`. -/
theorem wstar_values :
    ∀ x : ReplVertex strips, wstarFn strips w x = if φ x = 2 ∨ φ x = 3 then 1 else 0 := by
  decide


/-- **The discarding in Corollary 5.3 is necessary**: for this instance all the hypotheses of
Corollary 5.3 hold, and `H` has a maximum-weight matching with more than `α(G)` edges. -/
theorem maxWeightMatching_exceeds_alpha :
    FOS14Replacement strips w G Gstar ∧ CompositionIdentity strips w G Gstar ∧
      IsLineGraphRoot Gstar H φ ∧
      ∃ M, H.IsMaxWeightMatchingOn (rootWeight strips w φ) univ M ∧ alpha G < M.card :=
  ⟨fos14, comp, root, _, maxM, big⟩

end Cor5_3Example

end MwssClawFree
