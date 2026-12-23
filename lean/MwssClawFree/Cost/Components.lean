import MwssClawFree.Cost.Matching
import MwssClawFree.MaxStableTriple

/-!
# Solving a graph one connected component at a time; the routines used on each component

Paper objects covered (Section 5.1, `sec:fos`):

* induced subgraphs on a finite set of vertices (`indG`) and the transfer of maximum-weight stable
  sets from an induced subgraph to the ambient graph (`isMWSSOn_map_of_isMWSS_indG`);
* the reduction to connected components, used twice in the paper: for the input graph ("a
  maximum-weight stable set of `G` is the union of maximum-weight stable sets of its components",
  last paragraph of Section 5.1) and for every boundary variant of every strip ("every boundary
  variant of every strip is solved one connected component at a time", paragraph "how Phase II
  chooses the algorithm for a strip"). The combinator `byComponents` runs a solver on every
  component and takes the union; its correctness (`byComponents_isMWSS`) and its cost
  (`time_byComponents_le`) are proved, together with the sums over the components used in the
  proofs of Lemma 5.1 and Theorem 5.1: `∑_D n_D = n` (`sum_card_D`), `∑_D m_D ≤ m` (`sum_edges_le`),
  `∑_D α(D) ≤ α(G)` (`sum_alpha_le`), and the number of components is at most `n`;
* the choice of the algorithm for a component (`chooseSolve`, Section 5.1): the routine of
  Theorem 4.2 decides, and the algorithm of [NS16] is called when it returns a stable set of
  cardinality four (`chooseSolve_isMWSS`, `time_chooseSolve_le`);
* **nets** and `{claw, net}`-free graphs (`NetFree`, `ClawNetFree`), hereditary for induced
  subgraphs (`ClawNetFree.indG`, `ClawFree.indG`).

## Literature hypotheses and the parameter of Theorem 4.2

* `ComponentsSpec` (linear-time computation of the connected components, [HT73]);
* `NS17Spec` (Proposition 4.2, [NS17, Theorem 2.1]);
* `NS16Spec` ([NS16]);
* `Thm4_2Cost`: **not a literature hypothesis**. It is the running time of the algorithm of
  Theorem 4.2, a result of the paper, proved in `MwssClawFree.Cost.AlphaThree` and packaged in
  `MwssClawFree.Cost.Main` (`thm4_2Proved`). It is taken here as an explicit parameter so that the final
  theorems can be instantiated with it.

Every algorithm takes as input a graph given by adjacency lists (`AdjList`) on a finite vertex type
in the universe `Type`. Sets of vertices returned by an algorithm are `Finset`s; relabelling or
concatenating a returned set of `s` vertices is charged `s` steps (the set is stored as a list).
-/

namespace MwssClawFree

open Finset TimeM

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ## Induced subgraphs on a finite set of vertices -/

section Induced

variable {W : Type} (G : SimpleGraph W)

/-- The subgraph `G[D]` induced by the finite set `D`, on the vertex type `{x // x ∈ D}`. -/
def indG (D : Finset W) : SimpleGraph {x // x ∈ D} := G.comap Subtype.val

instance [DecidableRel G.Adj] (D : Finset W) : DecidableRel (indG G D).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u.1 v.1))

variable {G}

@[simp] theorem indG_adj {D : Finset W} {u v : {x // x ∈ D}} : (indG G D).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

variable [DecidableEq W]

theorem isStable_indG_iff {D : Finset W} {S : Finset {x // x ∈ D}} :
    IsStable (indG G D) S ↔ IsStable G (S.map (Function.Embedding.subtype _)) := by
  constructor
  · intro h x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact h hx' hy'
  · intro h x hx y hy
    exact h (mem_map_of_mem _ hx) (mem_map_of_mem _ hy)

/-- A maximum-weight stable set of `G[D]` is a maximum-weight stable set of `G` among the subsets
of `D`. -/
theorem isMWSSOn_map_of_isMWSS_indG {D : Finset W} {w : W → R} {S : Finset {x // x ∈ D}}
    (h : IsMWSS (indG G D) (fun x => w x.1) S) :
    IsMWSSOn G w D (S.map (Function.Embedding.subtype _)) := by
  refine ⟨fun x hx => ?_, isStable_indG_iff.1 h.1, fun S' hS'D hS' => ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2
  · have hst : IsStable (indG G D) (S'.subtype (· ∈ D)) := by
      rw [isStable_indG_iff, Finset.subtype_map]
      exact fun x hx y hy => hS' (mem_of_mem_filter x hx) (mem_of_mem_filter y hy)
    have h1 := h.2 _ hst
    have e1 : wt (fun x : {x // x ∈ D} => w x.1) (S'.subtype (· ∈ D)) = wt w S' := by
      unfold wt
      rw [show (∑ v ∈ S'.subtype (· ∈ D), w v.1) =
          ∑ v ∈ (S'.subtype (· ∈ D)).map (Function.Embedding.subtype _), w v from
          by rw [Finset.sum_map]; rfl, Finset.subtype_map,
        Finset.filter_true_of_mem fun x hx => hS'D hx]
    have e2 : wt (fun x : {x // x ∈ D} => w x.1) S =
        wt w (S.map (Function.Embedding.subtype _)) := by
      unfold wt; rw [Finset.sum_map]; rfl
    rw [← e1, ← e2]; exact h1

/-- The weight of a set mapped from `G[D]` equals its weight in `G[D]`. -/
theorem wt_map_subtype {D : Finset W} (w : W → R) (S : Finset {x // x ∈ D}) :
    wt w (S.map (Function.Embedding.subtype _)) = wt (fun x => w x.1) S := by
  unfold wt; rw [Finset.sum_map]; rfl

end Induced

/-! ## Nets and `{claw, net}`-free graphs -/

section Net

/-- The net: a triangle `0 1 2` with a pendant vertex attached to each of its vertices
(`3` to `0`, `4` to `1`, `5` to `2`). -/
def netGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 4), s(2, 5)}

variable {W : Type} (G : SimpleGraph W)

/-- `G` has no induced net. -/
def NetFree : Prop :=
  ∀ f : Fin 6 → W, Function.Injective f → ¬ ∀ i j, G.Adj (f i) (f j) ↔ netGraph.Adj i j

/-- `G` is `{claw, net}`-free. -/
def ClawNetFree : Prop := ClawFree G ∧ NetFree G

variable {G} {W' : Type} {G' : SimpleGraph W'}

/-- Claw-freeness passes to every graph that embeds into `G` as an induced subgraph. -/
theorem ClawFree.of_embedding (hG : ClawFree G) (φ : W' → W) (hφ : Function.Injective φ)
    (hadj : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v)) : ClawFree G' := by
  intro v x y z hx hy hz hxy hxz hyz
  rw [hadj] at hx hy hz
  have := hG hx hy hz (hφ.ne hxy) (hφ.ne hxz) (hφ.ne hyz)
  simpa only [hadj] using this

/-- Net-freeness passes to every graph that embeds into `G` as an induced subgraph. -/
theorem NetFree.of_embedding (hG : NetFree G) (φ : W' → W) (hφ : Function.Injective φ)
    (hadj : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v)) : NetFree G' := by
  intro f hf h
  exact hG (φ ∘ f) (hφ.comp hf) fun i j => (hadj _ _).symm.trans (h i j)

theorem ClawNetFree.of_embedding (hG : ClawNetFree G) (φ : W' → W) (hφ : Function.Injective φ)
    (hadj : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v)) : ClawNetFree G' :=
  ⟨hG.1.of_embedding φ hφ hadj, hG.2.of_embedding φ hφ hadj⟩

theorem ClawFree.indG (hG : ClawFree G) (D : Finset W) : ClawFree (indG G D) :=
  hG.of_embedding Subtype.val Subtype.val_injective fun _ _ => Iff.rfl

theorem ClawNetFree.indG (hG : ClawNetFree G) (D : Finset W) : ClawNetFree (indG G D) :=
  hG.of_embedding Subtype.val Subtype.val_injective fun _ _ => Iff.rfl

end Net

/-! ## Connected components and the component-wise combinator -/

section Components

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A connected component returned by the component algorithm: its vertex set `D` and the
adjacency lists of `G[D]`. -/
structure Component (G : SimpleGraph W) [DecidableRel G.Adj] where
  /-- The vertex set of the component. -/
  D : Finset W
  /-- The adjacency lists of `G[D]`. -/
  I : AdjList (indG G D)

variable {G : SimpleGraph W} [DecidableRel G.Adj]

noncomputable instance : DecidableEq (Component G) := Classical.decEq _

/-- `L` lists the connected components of `G`: pairwise disjoint, non-empty, covering, closed under
adjacency, and each inducing a connected graph. -/
structure IsComponentList (G : SimpleGraph W) [DecidableRel G.Adj] (L : List (Component G)) :
    Prop where
  disj : L.Pairwise fun K K' => Disjoint K.D K'.D
  cover : ∀ v, ∃ K ∈ L, v ∈ K.D
  nonempty : ∀ K ∈ L, K.D.Nonempty
  closed : ∀ K ∈ L, ∀ u ∈ K.D, ∀ v, G.Adj u v → v ∈ K.D
  connected : ∀ K ∈ L, (indG G K.D).Connected

namespace IsComponentList

variable {L : List (Component G)} (hL : IsComponentList G L)
include hL

/-- Two listed components that share a vertex are equal. -/
theorem eq_of_mem {K K' : Component G} (hK : K ∈ L) (hK' : K' ∈ L) {v : W} (hv : v ∈ K.D)
    (hv' : v ∈ K'.D) : K = K' := by
  have hd := hL.disj
  clear hL
  induction L with
  | nil => simp at hK
  | cons K₀ L ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hK with h1 | h1 <;> rcases List.mem_cons.1 hK' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd hv' (Finset.disjoint_left.1 (hd.1 K' h2) hv)
    · subst h2; exact absurd hv (Finset.disjoint_left.1 (hd.1 K h1) hv')
    · exact ih h1 h2 hd.2

theorem nodup : L.Nodup := by
  have hd := hL.disj
  have hne := hL.nonempty
  clear hL
  induction L with
  | nil => simp
  | cons K₀ L ih =>
    rw [List.pairwise_cons] at hd
    refine List.nodup_cons.2 ⟨fun h => ?_, ih hd.2 fun K hK => hne K (List.mem_cons_of_mem _ hK)⟩
    obtain ⟨v, hv⟩ := hne K₀ List.mem_cons_self
    exact absurd hv (Finset.disjoint_left.1 (hd.1 K₀ h) hv)

theorem pairwiseDisjoint : (L.toFinset : Set (Component G)).PairwiseDisjoint Component.D := by
  intro K hK K' hK' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  exact hne (hL.eq_of_mem (List.mem_toFinset.1 hK) (List.mem_toFinset.1 hK') hv hv')

theorem biUnion_eq_univ : L.toFinset.biUnion Component.D = univ := by
  ext v
  simp only [mem_biUnion, List.mem_toFinset, mem_univ, iff_true]
  exact hL.cover v

/-- `∑_D n_D = n`. -/
theorem sum_card_D : ∑ K ∈ L.toFinset, K.D.card = Fintype.card W := by
  rw [← card_biUnion hL.pairwiseDisjoint, hL.biUnion_eq_univ, card_univ]

/-- The number of components is at most `n`. -/
theorem card_le : L.toFinset.card ≤ Fintype.card W := by
  rw [← hL.sum_card_D, card_eq_sum_ones]
  exact sum_le_sum fun K hK => (hL.nonempty K (List.mem_toFinset.1 hK)).card_pos

/-- A union of stable sets of distinct components is stable. -/
theorem isStable_biUnion (T : Component G → Finset W)
    (hT : ∀ K ∈ L, T K ⊆ K.D ∧ IsStable G (T K)) : IsStable G (L.toFinset.biUnion T) := by
  intro u hu v hv huv
  obtain ⟨K, hK, hu⟩ := mem_biUnion.1 hu
  obtain ⟨K', hK', hv⟩ := mem_biUnion.1 hv
  rw [List.mem_toFinset] at hK hK'
  have hvK : v ∈ K.D := hL.closed K hK u ((hT K hK).1 hu) v huv
  have := hL.eq_of_mem hK hK' hvK ((hT K' hK').1 hv)
  subst this
  exact (hT K hK).2 hu hv huv

/-- `∑_D α(G[D]) ≤ α(G)`. -/
theorem sum_alpha_le : ∑ K ∈ L.toFinset, alpha (indG G K.D) ≤ alpha G := by
  have hex : ∀ K : Component G, ∃ S : Finset {x // x ∈ K.D}, IsStable (indG G K.D) S ∧
      S.card = alpha (indG G K.D) := fun K => exists_stable_card_alpha _
  choose T hTs hTc using hex
  set T' : Component G → Finset W := fun K => (T K).map (Function.Embedding.subtype _)
  have hsub : ∀ K, T' K ⊆ K.D := fun K x hx => by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2
  have hst := hL.isStable_biUnion T' fun K _ => ⟨hsub K, isStable_indG_iff.1 (hTs K)⟩
  have hdisj : (L.toFinset : Set (Component G)).PairwiseDisjoint T' := fun K hK K' hK' hne =>
    Finset.disjoint_of_subset_left (hsub K) (Finset.disjoint_of_subset_right (hsub K')
      (hL.pairwiseDisjoint hK hK' hne))
  calc ∑ K ∈ L.toFinset, alpha (indG G K.D) = ∑ K ∈ L.toFinset, (T' K).card := by
        refine sum_congr rfl fun K _ => ?_; rw [card_map, hTc]
    _ = (L.toFinset.biUnion T').card := (card_biUnion hdisj).symm
    _ ≤ alpha G := card_le_alpha G hst

/-- `∑_D m_D ≤ m`. -/
theorem sum_edges_le : ∑ K ∈ L.toFinset, (indG G K.D).edgeFinset.card ≤ G.edgeFinset.card := by
  set f : Component G → Finset (Sym2 W) := fun K =>
    (indG G K.D).edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hfD : ∀ K, ∀ e ∈ f K, ∀ x ∈ e, x ∈ K.D := by
    intro K e he x hx
    obtain ⟨e', -, rfl⟩ := mem_map.1 he
    induction e' using Sym2.ind with
    | h a b =>
      simp only [Function.Embedding.coeFn_mk, Sym2.map_pair_eq, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact a.2
      · exact b.2
  have hdisj : (L.toFinset : Set (Component G)).PairwiseDisjoint f := by
    intro K hK K' hK' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | h a b =>
      exact Finset.disjoint_left.1 (hL.pairwiseDisjoint hK hK' hne)
        (hfD K _ he a (Sym2.mem_mk_left a b)) (hfD K' _ he' a (Sym2.mem_mk_left a b))
  have hsub : L.toFinset.biUnion f ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨K, -, he⟩ := mem_biUnion.1 he
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    induction e' using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
      simp only [Function.Embedding.coeFn_mk, Sym2.map_pair_eq, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact he'
  calc ∑ K ∈ L.toFinset, (indG G K.D).edgeFinset.card = ∑ K ∈ L.toFinset, (f K).card := by
        refine sum_congr rfl fun K _ => ?_; rw [card_map]
    _ = (L.toFinset.biUnion f).card := (card_biUnion hdisj).symm
    _ ≤ G.edgeFinset.card := card_le_card hsub

/-- A list sum over the components is the sum over the finite set of components. -/
theorem sum_map_eq (g : Component G → ℕ) : (L.map g).sum = ∑ K ∈ L.toFinset, g K :=
  (List.sum_toFinset g hL.nodup).symm

end IsComponentList

/-- The cost of relabelling a component with `n_D` vertices and `m_D` edges to dense identifiers:
one step per vertex and one per cell of its adjacency lists, `n_D + 2 m_D` in all
(`relabelCost_eq`). -/
def relabelCost (K : Component G) : ℕ :=
  K.I.vs.length + (K.I.vs.map fun v => (K.I.adj v).length).sum

/-- **The component-wise combinator** (Section 5.1): run `sol` on every listed component and take
the union of the returned stable sets, mapped back to `G` (`s` steps for a returned set of `s`
vertices).

**Subtype indexing.** The solver of a component `K` works on the vertex type `{x // x ∈ K.D}`
(arrays indexed by the vertices of `K`, `Arr.init` charged `n_D`), and reads the weight of a vertex
`x` of `K` as `w x.1`. On a machine, this is the standard relabelling of the component to dense
identifiers `0, …, n_D - 1`: one pass over its vertices writes the new identifier of each vertex in
a global array of size `n` (allocated once with the input) and copies its weight, and one pass over
its adjacency lists translates them, that is `O(n_D + m_D)` time, `O(n + m)` over all the
components. This relabelling is **charged explicitly** (`relabelCost K = n_D + 2 m_D` steps) before
`sol K` is run. -/
def byComponents (L : List (Component G)) (sol : (K : Component G) → TimeM (Finset {x // x ∈ K.D})) :
    TimeM (Finset W) :=
  L.foldlM (fun acc K => do
    let _ ← steps (relabelCost K) ()
    let S ← sol K
    steps S.card (acc ∪ S.map (Function.Embedding.subtype _))) ∅

theorem ret_byComponents (L : List (Component G))
    (sol : (K : Component G) → TimeM (Finset {x // x ∈ K.D})) :
    (byComponents L sol).ret =
      L.toFinset.biUnion fun K => (sol K).ret.map (Function.Embedding.subtype _) := by
  unfold byComponents
  rw [ret_foldlM]
  simp only [ret_bind, ret_steps]
  suffices h : ∀ A : Finset W, L.foldl (fun acc K =>
      acc ∪ (sol K).ret.map (Function.Embedding.subtype _)) A =
      A ∪ L.toFinset.biUnion fun K => (sol K).ret.map (Function.Embedding.subtype _) by
    rw [h]; simp
  intro A
  induction L generalizing A with
  | nil => simp
  | cons K L ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, Finset.biUnion_insert, Finset.union_assoc]

/-- **The union of maximum-weight stable sets of the components** is a maximum-weight stable set
of `G` (Section 5.1). -/
theorem IsComponentList.isMWSS_biUnion {L : List (Component G)} (hL : IsComponentList G L)
    (w : W → R) {sol : (K : Component G) → Finset {x // x ∈ K.D}}
    (hsol : ∀ K ∈ L, IsMWSS (indG G K.D) (fun x => w x.1) (sol K)) :
    IsMWSS G w (L.toFinset.biUnion fun K => (sol K).map (Function.Embedding.subtype _)) := by
  set T : Component G → Finset W := fun K => (sol K).map (Function.Embedding.subtype _)
  have hsub : ∀ K, T K ⊆ K.D := fun K x hx => by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2
  have hon : ∀ K ∈ L, IsMWSSOn G w K.D (T K) := fun K hK => isMWSSOn_map_of_isMWSS_indG (hsol K hK)
  refine ⟨hL.isStable_biUnion T fun K hK => ⟨hsub K, (hon K hK).2.1⟩, fun S' hS' => ?_⟩
  have hdisj : (L.toFinset : Set (Component G)).PairwiseDisjoint T := fun K hK K' hK' hne =>
    Finset.disjoint_of_subset_left (hsub K) (Finset.disjoint_of_subset_right (hsub K')
      (hL.pairwiseDisjoint hK hK' hne))
  have hdisj' : (L.toFinset : Set (Component G)).PairwiseDisjoint
      (fun K => S'.filter (· ∈ K.D)) := fun K hK K' hK' hne =>
    Finset.disjoint_of_subset_left (filter_subset_filter _ (subset_univ _) |>.trans
      (by intro x hx; exact (mem_filter.1 hx).2))
      (Finset.disjoint_of_subset_right (by intro x hx; exact (mem_filter.1 hx).2)
        (hL.pairwiseDisjoint hK hK' hne))
  have hS'eq : S' = L.toFinset.biUnion fun K => S'.filter (· ∈ K.D) := by
    ext v
    simp only [mem_biUnion, mem_filter, List.mem_toFinset]
    constructor
    · intro hv; obtain ⟨K, hK, hvK⟩ := hL.cover v; exact ⟨K, hK, hv, hvK⟩
    · rintro ⟨K, -, hv, -⟩; exact hv
  calc wt w S' = ∑ K ∈ L.toFinset, wt w (S'.filter (· ∈ K.D)) := by
        conv_lhs => rw [hS'eq]
        unfold wt; rw [Finset.sum_biUnion hdisj']
    _ ≤ ∑ K ∈ L.toFinset, wt w (T K) := by
        refine sum_le_sum fun K hK => (hon K (List.mem_toFinset.1 hK)).2.2 _
          (fun x hx => (mem_filter.1 hx).2) ?_
        exact fun x hx y hy => hS' (mem_of_mem_filter x hx) (mem_of_mem_filter y hy)
    _ = wt w (L.toFinset.biUnion T) := by unfold wt; rw [Finset.sum_biUnion hdisj]

/-- **Correctness of the component-wise combinator**: if `sol` returns a maximum-weight stable set
of every component, the union is a maximum-weight stable set of `G`. -/
theorem byComponents_isMWSS {L : List (Component G)} (hL : IsComponentList G L) (w : W → R)
    {sol : (K : Component G) → TimeM (Finset {x // x ∈ K.D})}
    (hsol : ∀ K ∈ L, IsMWSS (indG G K.D) (fun x => w x.1) (sol K).ret) :
    IsMWSS G w (byComponents L sol).ret := by
  rw [ret_byComponents]
  exact hL.isMWSS_biUnion w hsol

/-- **Cost of the component-wise combinator**: the solver calls plus one step per vertex of each
component for relabelling the returned set. -/
theorem relabelCost_eq (K : Component G) :
    relabelCost K = K.D.card + 2 * (indG G K.D).edgeFinset.card := by
  rw [relabelCost, K.I.sum_length_adj, K.I.length_vs, Fintype.card_coe]

theorem time_byComponents_le (L : List (Component G))
    (sol : (K : Component G) → TimeM (Finset {x // x ∈ K.D})) :
    (byComponents L sol).time ≤
      (L.map fun K => (sol K).time + 2 * K.D.card + 2 * (indG G K.D).edgeFinset.card).sum := by
  unfold byComponents
  refine time_foldlM_le_sum _ _ _ _ fun acc K _ => ?_
  simp only [time_bind, time_steps, ret_bind, ret_steps]
  have := Finset.card_le_univ (sol K).ret
  rw [Fintype.card_coe] at this
  rw [relabelCost_eq]
  omega

end Components

/-! ## The literature routines used on a component, and the parameter of Theorem 4.2 -/

section Routines

/-- The type of an algorithm that receives a graph given by adjacency lists. -/
abbrev GraphAlg (Out : (W : Type) → Type) :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    AdjList G → TimeM (Out W)

/-- The type of an algorithm for the maximum-weight stable set problem. -/
abbrev MWSSAlg (R : Type) :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    AdjList G → (W → R) → TimeM (Finset W)

/-- The type of an algorithm that computes the connected components. -/
abbrev CompAlg :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    AdjList G → TimeM (List (Component G))

/-- **Literature hypothesis: connected components in linear time** (Hopcroft and Tarjan,
*Algorithm 447: efficient algorithms for graph manipulation*, Comm. ACM 16 (1973) 372–378; any
graph search). The paper uses it in Section 5.1 ("the connected components of `G` are computed in
`O(n + m)` time"). The output lists the components, each with the adjacency lists of the subgraph
it induces (obtained in the same time by distributing the adjacency lists according to the
component labels). This hypothesis is not in the paper's list of cited results; it is a textbook
fact, stated here as a hypothesis. -/
def ComponentsSpec (comps : CompAlg) (c : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G), IsComponentList G (comps G I).ret ∧
      (comps G I).time ≤ c * (Fintype.card W + G.edgeFinset.card + 1)

/-- **Literature hypothesis: Proposition 4.2** ([NS17, Theorem 2.1]): for a claw-free graph `G`, in
`O(n + m)` time one can construct a stable set of `G` of cardinality `min{α(G), 4}`
(`IsCardinalityCertificate`). The paper writes `O(n + m)` for the `O(|E|)` of [NS17] to cover
isolated vertices (Section 4.5). -/
def NS17Spec (ns17 : GraphAlg Finset) (c : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G), ClawFree G → IsCardinalityCertificate G (ns17 G I).ret ∧
      (ns17 G I).time ≤ c * (Fintype.card W + G.edgeFinset.card + 1)

/-- **Literature hypothesis: the algorithm of Nobili and Sassano for `{claw, net}`-free graphs**
([NS16]: P. Nobili and A. Sassano, *An `O(n√m)` algorithm for the weighted stable set problem in
`{claw, net}`-free graphs with `α(G) ≥ 4`*, Discrete Optim. 19 (2016) 63–78): on a connected
`{claw, net}`-free graph with `α(G) ≥ 4` and arbitrary real weights, a maximum-weight stable set is
computed in `O(n √m)` time. The bound is written `c (n ⌊√m⌋ + n + m + 1)`, which is the same up to
the constant on these graphs (connected with `n ≥ 4`, so `1 ≤ m`, `n ≤ n √m` and `m ≤ n √m`); the
terms `n + m + 1` also cover reading the input, as in Lemma 5.1 ("a component with `n'` vertices and
`m'` edges is solved in `O(n' + m' + n' √m')` time"). -/
def NS16Spec (ns16 : MWSSAlg R) (c : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R), ClawNetFree G → G.Connected → 4 ≤ alpha G →
      IsMWSS G w (ns16 G I w).ret ∧
      (ns16 G I w).time ≤ c * (Fintype.card W * Nat.sqrt G.edgeFinset.card + Fintype.card W +
        G.edgeFinset.card + 1)

/-- **The running time of Theorem 4.2** (a result of the paper, proved and packaged in
`MwssClawFree.Cost.Main` (`thm4_2Proved`); not a hypothesis of the final theorems). `alg G I cert w` is the algorithm `mwssAlphaLeThree` of Theorem 4.2 written
in the cost model: on a claw-free graph given by adjacency lists `I`, with the certificate `cert` of
Proposition 4.2, it returns the value of `mwssAlphaLeThree G cert w I.vs` and takes at most
`C (n + m + 1)` steps. This structure is the interface through which the running time of Theorem 4.2 enters the
theorems of Section 5. -/
structure Thm4_2Cost (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] where
  /-- The algorithm of Theorem 4.2 in the cost model. -/
  alg : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    AdjList G → Finset W → (W → R) → TimeM (AlphaThreeResult W)
  /-- The constant of the linear bound. -/
  C : ℕ
  /-- The algorithm computes `mwssAlphaLeThree`. -/
  ret_eq : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (cert : Finset W) (w : W → R), ClawFree G → IsCardinalityCertificate G cert →
      (alg G I cert w).ret = mwssAlphaLeThree G cert w I.vs
  /-- The linear bound. -/
  time_le : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (cert : Finset W) (w : W → R), ClawFree G → IsCardinalityCertificate G cert →
      (alg G I cert w).time ≤ C * (Fintype.card W + G.edgeFinset.card + 1)

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- **The choice of the algorithm for a component** (Section 5.1, "how Phase II chooses the
algorithm for a strip"): run the cardinality test of Proposition 4.2 and the algorithm of
Theorem 4.2; if it certifies `α ≤ 3`, its maximum-weight stable set is returned; if it returns a
stable set of cardinality four, the algorithm of [NS16] is called. -/
def chooseSolve (ns17 : GraphAlg Finset) (thm4_2 : Thm4_2Cost R) (ns16 : MWSSAlg R)
    (I : AdjList G) (w : W → R) : TimeM (Finset W) := do
  let cert ← ns17 G I
  let r ← thm4_2.alg G I cert w
  match r with
  | .mwss S => pure S
  | .stableFour _ => ns16 G I w

variable {G} {ns17 : GraphAlg Finset} {thm4_2 : Thm4_2Cost R} {ns16 : MWSSAlg R} {c17 c16 : ℕ}

/-- **Correctness of the choice of the algorithm** (Section 5.1): on a connected claw-free graph
that is `{claw, net}`-free whenever its stability number is at least four, `chooseSolve` returns a
maximum-weight stable set. -/
theorem chooseSolve_isMWSS (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) (hconn : G.Connected)
    (hcnf : 4 ≤ alpha G → ClawNetFree G) :
    IsMWSS G w (chooseSolve G ns17 thm4_2 ns16 I w).ret := by
  obtain ⟨hcert, -⟩ := h17 G I hcf
  have hret := thm4_2.ret_eq G I _ w hcf hcert
  unfold chooseSolve
  simp only [ret_bind]
  revert hret
  generalize (thm4_2.alg G I (ns17 G I).ret w).ret = r
  intro hret
  cases r with
  | mwss S =>
    exact (thm4_2_mwssAlphaLeThree_eq_mwss hcf hcert I.mem_vs hret.symm).2
  | stableFour S =>
    have h4 := (thm4_2_eq_stableFour hcert hret.symm).2.2
    exact (h16 G I w (hcnf h4) hconn h4).1

/-- **Cost of the choice of the algorithm**: `O(n + m + n √m)` (proof of Lemma 5.1). -/
theorem time_chooseSolve_le (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) (hconn : G.Connected)
    (hcnf : 4 ≤ alpha G → ClawNetFree G) :
    (chooseSolve G ns17 thm4_2 ns16 I w).time ≤
      (c17 + thm4_2.C + c16) * (Fintype.card W * Nat.sqrt G.edgeFinset.card + Fintype.card W +
        G.edgeFinset.card + 1) := by
  obtain ⟨hcert, h17t⟩ := h17 G I hcf
  have hret := thm4_2.ret_eq G I _ w hcf hcert
  have h13t := thm4_2.time_le G I _ w hcf hcert
  beta_reduce at h17t h13t hret hcert
  have h16all : 4 ≤ alpha G → (ns16 G I w).time ≤ c16 * (Fintype.card W *
      Nat.sqrt G.edgeFinset.card + Fintype.card W + G.edgeFinset.card + 1) :=
    fun h4 => (h16 G I w (hcnf h4) hconn h4).2
  have hB : Fintype.card W + G.edgeFinset.card + 1 ≤ Fintype.card W * Nat.sqrt G.edgeFinset.card +
      Fintype.card W + G.edgeFinset.card + 1 := by omega
  have e1 := h17t.trans (Nat.mul_le_mul_left c17 hB)
  have e2 := h13t.trans (Nat.mul_le_mul_left thm4_2.C hB)
  generalize Fintype.card W * Nat.sqrt G.edgeFinset.card + Fintype.card W +
    G.edgeFinset.card + 1 = B' at e1 e2 h16all ⊢
  unfold chooseSolve
  simp only [time_bind]
  beta_reduce
  revert hret
  generalize (thm4_2.alg G I (ns17 G I).ret w) = r at e2
  intro hret
  cases hrr : r.ret with
  | mwss S =>
    simp only [time_pure, Nat.add_mul]
    omega
  | stableFour S =>
    rw [hrr] at hret
    have h4 := (thm4_2_eq_stableFour hcert hret.symm).2.2
    have h16t := h16all h4
    dsimp only
    beta_reduce
    rw [Nat.add_mul, Nat.add_mul]
    omega

end Routines

end MwssClawFree
