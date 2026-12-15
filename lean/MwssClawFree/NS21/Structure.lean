import MwssClawFree.NS21.Defs

/-!
# The structure of the ungluing: spikes, Lemmas 4.2–4.6 of [NS21], proved

Everything in this file is **proved** from the definitions of `MwssClawFree.NS21.Defs`; no result
of the literature is used. The family `𝒮` is arbitrary, subject to the three properties
`SProps G 𝒮` that the family of S-articulation cliques has by its definition
([NS21, Definition 4.2]; `sProps_sArt`): its members are weakly normal (in particular maximal)
cliques, and `N(Q ∩ K) ⊆ Q ∪ K` for any two distinct members.

Contents:

* general facts: every clique lies in a maximal clique; covering `N[v]` by two cliques suffices for
  regularity (`regular_of_cliques`); connected components of a graph;
* a node lies in at most two members of `𝒮` (`not_three_mem`; [NS21, Lemma 4.4] for members of
  `𝒮`);
* **spikes** (the elementary step F1 of this formalization; Section S3 of the Supplementary Information): an edge with exactly one end in `Q ∈ 𝒮` is soft,
  so every component of the rigid structure `G_R` that meets `Q` lies in `Q`; two nodes of `Q` are
  adjacent in `G_S` iff they lie in the same component of `G_R`; hence the spikes of `Q` are exactly
  the components of `G_R` meeting `Q` (`isSpike_iff`), they are cliques of `G_S`
  (`IsSpike.clique`), and two spikes that meet coincide ([NS21, Lemma 4.3], `IsSpike.eq_of_mem`);
  a spike meeting `Q' ∈ 𝒮` is contained in `Q'` ([NS21, Lemma 4.2], `IsSpike.subset_of_mem`);
* a node `x ∈ Q ∩ Q'` (`Q ≠ Q'`) has `Q ∩ Q'` as its spike, and this spike is a whole connected
  component of `G_S` (step F4, `inter_spike`);
* if `𝒮 ≠ ∅` and `G` is connected, every component of `G_S` contains a spike (step F5,
  `exists_spike_subset`);
* a component of `G_S` containing at most two spikes has at most two pairs (spike, clique)
  (`card_pairs_le_two`);
* [NS21, Lemma 4.5] (`lemma45`) and [NS21, Lemma 4.6] (`gplus_clawFree`); with `𝒮 = SArt G S`
  these are the literal statements `NS21Lemma45` and `NS21Lemma46` (`ns21Lemma45`, `ns21Lemma46`).
-/

namespace MwssClawFree

namespace NS21

open Finset

/-! ## General facts -/

section General

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

/-- The vertex set of the connected component of `x`. -/
noncomputable def comp (H : SimpleGraph W) (x : W) : Finset W := by
  classical exact univ.filter (H.Reachable x)

@[simp] theorem mem_comp {x y : W} : y ∈ comp H x ↔ H.Reachable x y := by
  classical simp [comp]

omit [DecidableEq W] in
theorem rtg_adjIn_univ {x y : W} : Relation.ReflTransGen (AdjIn H univ) x y ↔ H.Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have : AdjIn H univ = H.Adj := by funext a b; simp [AdjIn]
  rw [this]

omit [DecidableEq W] in
theorem IsComponentOf.mem_iff {K : Finset W} (hK : IsComponentOf H univ K) {a : W} (ha : a ∈ K)
    (y : W) : y ∈ K ↔ H.Reachable a y := by
  rw [hK.2 a ha y, rtg_adjIn_univ]; simp

theorem IsComponentOf.eq_comp {K : Finset W} (hK : IsComponentOf H univ K) {a : W} (ha : a ∈ K) :
    K = comp H a := by
  ext y; rw [hK.mem_iff ha, mem_comp]

theorem isComponentOf_comp (x : W) : IsComponentOf H univ (comp H x) := by
  refine ⟨⟨x, mem_comp.2 (SimpleGraph.Reachable.refl x)⟩, fun z hz y => ?_⟩
  rw [mem_comp] at hz
  rw [mem_comp, rtg_adjIn_univ]
  simp only [mem_univ, true_and]
  exact ⟨fun h => hz.symm.trans h, fun h => hz.trans h⟩

theorem isComponentOf_univ_iff {K : Finset W} : IsComponentOf H univ K ↔ ∃ x, K = comp H x :=
  ⟨fun hK => ⟨_, hK.eq_comp hK.1.choose_spec⟩, fun ⟨x, hx⟩ => hx ▸ isComponentOf_comp x⟩

/-- Two components of `H` that meet are equal. -/
theorem IsComponentOf.eq_of_mem {K K' : Finset W} (hK : IsComponentOf H univ K)
    (hK' : IsComponentOf H univ K') {a : W} (ha : a ∈ K) (ha' : a ∈ K') : K = K' :=
  (hK.eq_comp ha).trans (hK'.eq_comp ha').symm

/-- Every clique is contained in a maximal clique. -/
theorem exists_maxClique_superset {A : Finset W} (hA : IsCliqueF H A) :
    ∃ K, IsMaxClique H K ∧ A ⊆ K := by
  classical
  let F := (univ : Finset (Finset W)).filter fun K => IsCliqueF H K ∧ A ⊆ K
  obtain ⟨K, hK, hmax⟩ := F.exists_max_image card ⟨A, by simp [F, hA]⟩
  simp only [F, mem_filter, mem_univ, true_and] at hK hmax
  refine ⟨K, ⟨hK.1, fun K' hK' hKK' => ?_⟩, hK.2⟩
  exact (eq_of_subset_of_card_le hKK' (hmax K' ⟨hK', hK.2.trans hKK'⟩)).symm

/-- **Regularity from a cover by two cliques**: if `N[v]` is covered by two cliques, it is covered
by two maximal cliques. -/
theorem regular_of_cliques {v : W} {A B : Finset W} (hA : IsCliqueF H A) (hB : IsCliqueF H B)
    (hc : Covers H v A B) : Regular H v := by
  obtain ⟨K₁, hK₁, hAK⟩ := exists_maxClique_superset hA
  obtain ⟨K₂, hK₂, hBK⟩ := exists_maxClique_superset hB
  exact ⟨K₁, K₂, hK₁, hK₂, fun x hx => (hc x hx).imp (fun h => hAK h) (fun h => hBK h)⟩

omit [Fintype W] in
/-- A node outside a maximal clique has a non-neighbour in it. -/
theorem IsMaxClique.exists_nonadj {K : Finset W} (hK : IsMaxClique H K) {x : W} (hx : x ∉ K) :
    ∃ y ∈ K, y ≠ x ∧ ¬ H.Adj x y := by
  by_contra hc
  push_neg at hc
  have hcl : IsCliqueF H (insert x K) := by
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hc b hb (Ne.symm hab)
    · exact (hc a ha hab).symm
    · exact hK.1 ha hb hab
  have := hK.2 _ hcl (subset_insert _ _)
  exact hx (this ▸ mem_insert_self x K)

omit [Fintype W] in
/-- Two distinct maximal cliques `Q`, `K` have non-adjacent nodes `a ∈ Q \ K`, `b ∈ K \ Q`. -/
theorem IsMaxClique.exists_pair {Q K : Finset W} (hQ : IsMaxClique H Q) (hK : IsMaxClique H K)
    (hne : Q ≠ K) : ∃ a ∈ Q, a ∉ K ∧ ∃ b ∈ K, b ∉ Q ∧ a ≠ b ∧ ¬ H.Adj a b := by
  have hsub : ¬ Q ⊆ K := fun hs => hne (hQ.2 K hK.1 hs).symm
  obtain ⟨a, haQ, haK⟩ := not_subset.1 hsub
  obtain ⟨b, hbK, hba, hab⟩ := hK.exists_nonadj haK
  exact ⟨a, haQ, haK, b, hbK, fun hbQ => hab (hQ.1 haQ hbQ hba.symm), hba.symm, hab⟩

omit [Fintype W] [DecidableEq W] in
theorem IsMaxClique.nonempty {K : Finset W} (hK : IsMaxClique H K) [Nonempty W] : K.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  obtain ⟨v⟩ := ‹Nonempty W›
  have := hK.2 {v} (fun a ha b hb hab => by simp at ha hb; exact absurd (ha.trans hb.symm) hab)
    (empty_subset _)
  simp at this

end General

/-! ## The family of S-articulation cliques -/

section Family

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The properties of the family `𝒮` of S-articulation cliques used in the proofs; they follow from
its definition ([NS21, Definition 4.2]), see `sProps_sArt`. -/
structure SProps (G : SimpleGraph V) [DecidableRel G.Adj] (𝒮 : Finset (Finset V)) : Prop where
  /-- Every member is weakly normal (Definition 4.2 (i)); in particular a maximal clique. -/
  wn : ∀ Q ∈ 𝒮, WeaklyNormal G Q
  /-- `N(Q ∩ K) ⊆ Q ∪ K` for distinct members (Definition 4.2 (ii)). -/
  pw : ∀ Q ∈ 𝒮, ∀ K ∈ 𝒮, Q ≠ K → ∀ x, InNbhd G (Q ∩ K) x → x ∈ Q ∪ K

/-- The family of S-articulation cliques has the properties `SProps` ([NS21, Definition 4.2]). -/
theorem sProps_sArt (S : Finset V) : SProps G (SArt G S) := by
  classical
  have hmem : ∀ Q, Q ∈ SArt G S ↔ Q ∈ CF G S ∧ WeaklyNormal G Q ∧
      ∀ K ∈ CF G S, K ≠ Q → WeaklyNormal G K → ∀ x, InNbhd G (Q ∩ K) x → x ∈ Q ∪ K := by
    intro Q; unfold SArt; rw [mem_filter]
  refine ⟨fun Q hQ => ((hmem Q).1 hQ).2.1, fun Q hQ K hK hne x hx => ?_⟩
  have hK' := (hmem K).1 hK
  exact ((hmem Q).1 hQ).2.2 K hK'.1 (Ne.symm hne) hK'.2.1 x hx

variable {𝒮 : Finset (Finset V)} (h : SProps G 𝒮)
include h

omit [Fintype V] in
theorem SProps.clique {Q : Finset V} (hQ : Q ∈ 𝒮) : IsCliqueF G Q := (h.wn Q hQ).1.1

omit [Fintype V] in
theorem SProps.maxClique {Q : Finset V} (hQ : Q ∈ 𝒮) : IsMaxClique G Q := (h.wn Q hQ).1

omit [Fintype V] in
/-- **A node lies in at most two members of `𝒮`** (the argument of [NS21, Lemma 4.4], for members
of `𝒮`). -/
theorem SProps.not_three_mem {x : V} {Q₁ Q₂ Q₃ : Finset V} (h₁ : Q₁ ∈ 𝒮) (h₂ : Q₂ ∈ 𝒮)
    (h₃ : Q₃ ∈ 𝒮) (h₁₂ : Q₁ ≠ Q₂) (h₁₃ : Q₁ ≠ Q₃) (h₂₃ : Q₂ ≠ Q₃) (hx₁ : x ∈ Q₁) (hx₂ : x ∈ Q₂)
    (hx₃ : x ∈ Q₃) : False := by
  obtain ⟨a, ha₁, ha₂, b, hb₂, hb₁, hab, hnadj⟩ :=
    (h.maxClique h₁).exists_pair (h.maxClique h₂) h₁₂
  by_cases hb₃ : b ∈ Q₃
  · have ha₃ : a ∉ Q₃ := fun ha₃ => hnadj (h.clique h₃ ha₃ hb₃ hab)
    have hax : x ≠ a := fun e => ha₂ (e ▸ hx₂)
    have := h.pw Q₂ h₂ Q₃ h₃ h₂₃ a
      ⟨fun hm => ha₂ (mem_inter.1 hm).1, x, mem_inter.2 ⟨hx₂, hx₃⟩, h.clique h₁ hx₁ ha₁ hax⟩
    rcases mem_union.1 this with h' | h' <;> contradiction
  · have hbx : x ≠ b := fun e => hb₁ (e ▸ hx₁)
    have := h.pw Q₁ h₁ Q₃ h₃ h₁₃ b
      ⟨fun hm => hb₁ (mem_inter.1 hm).1, x, mem_inter.2 ⟨hx₁, hx₃⟩, h.clique h₂ hx₂ hb₂ hbx⟩
    rcases mem_union.1 this with h' | h' <;> contradiction

omit h [DecidableEq V] in
/-- An edge with exactly one end in `Q ∈ 𝒮` is soft. -/
theorem soft_of_mem_not_mem {Q : Finset V} (hQ : Q ∈ 𝒮) {x y : V} (hx : x ∈ Q) (hy : y ∉ Q) :
    Soft G 𝒮 x y :=
  Or.inl ⟨Q, hQ, Or.inl ⟨hx, hy⟩⟩

omit h in
theorem GR_adj_mem {Q : Finset V} (hQ : Q ∈ 𝒮) {x y : V} (hxy : (GR G 𝒮).Adj x y) (hx : x ∈ Q) :
    y ∈ Q := by
  by_contra hy
  exact hxy.2 (soft_of_mem_not_mem hQ hx hy)

omit h in
/-- **A component of the rigid structure that meets `Q ∈ 𝒮` lies in `Q`.** -/
theorem GR_reach_mem {Q : Finset V} (hQ : Q ∈ 𝒮) {x y : V} (hr : (GR G 𝒮).Reachable x y)
    (hx : x ∈ Q) : y ∈ Q := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | tail _ hbc ih => exact GR_adj_mem hQ hbc ih

omit h in
theorem GS_adj_iff {u v : V} :
    (GS G 𝒮).Adj u v ↔ G.Adj u v ∧ ∀ Q ∈ 𝒮, u ∈ Q → v ∈ Q → (GR G 𝒮).Reachable u v := by
  simp only [GS]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun Q hQ hu hv => by by_contra hr; exact h2 ⟨Q, hQ, hu, hv, hr⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨Q, hQ, hu, hv, hr⟩ => hr (h2 Q hQ hu hv)⟩

omit h in
theorem GS_adj_le {u v : V} (huv : (GS G 𝒮).Adj u v) : G.Adj u v := huv.1

omit h in
theorem GR_le_GS : GR G 𝒮 ≤ GS G 𝒮 := fun _ _ huv =>
  ⟨huv.1, fun ⟨_, _, _, _, hr⟩ => hr huv.reachable⟩

/-- Two nodes of `Q ∈ 𝒮` are adjacent in `G_S` iff they are distinct and in the same component of
`G_R`. -/
theorem SProps.GS_adj_of_mem_iff {Q : Finset V} (hQ : Q ∈ 𝒮) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) :
    (GS G 𝒮).Adj u v ↔ u ≠ v ∧ (GR G 𝒮).Reachable u v := by
  rw [GS_adj_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨G.ne_of_adj h1, h2 Q hQ hu hv⟩
  · rintro ⟨hne, hr⟩
    exact ⟨h.clique hQ hu hv hne, fun _ _ _ _ => hr⟩

omit h in
/-- The component of `x` in the rigid structure `G_R`. -/
noncomputable abbrev rcl (G : SimpleGraph V) [DecidableRel G.Adj] (𝒮 : Finset (Finset V)) (x : V) : Finset V :=
  comp (GR G 𝒮) x

omit h in
theorem mem_rcl {x y : V} : y ∈ rcl G 𝒮 x ↔ (GR G 𝒮).Reachable x y := mem_comp

omit h in
theorem rcl_eq_of_mem {x y : V} (hy : y ∈ rcl G 𝒮 x) : rcl G 𝒮 y = rcl G 𝒮 x := by
  rw [mem_rcl] at hy
  ext z; rw [mem_rcl, mem_rcl]
  exact ⟨fun h => hy.trans h, fun h => hy.symm.trans h⟩

omit h in
theorem rcl_subset {Q : Finset V} (hQ : Q ∈ 𝒮) {x : V} (hx : x ∈ Q) : rcl G 𝒮 x ⊆ Q :=
  fun _ hy => GR_reach_mem hQ (mem_rcl.1 hy) hx

theorem SProps.rtg_adjIn_GS_iff {Q : Finset V} (hQ : Q ∈ 𝒮) {x y : V} (hx : x ∈ Q) :
    Relation.ReflTransGen (AdjIn (GS G 𝒮) Q) x y ↔ y ∈ rcl G 𝒮 x := by
  rw [mem_rcl]
  constructor
  · intro hr
    induction hr with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      obtain ⟨hb, hc, hadj⟩ := hbc
      exact ih.trans ((h.GS_adj_of_mem_iff hQ hb hc).1 hadj).2
  · intro hr
    by_cases hxy : x = y
    · subst hxy; exact .refl
    · exact .single ⟨hx, GR_reach_mem hQ hr hx, (h.GS_adj_of_mem_iff hQ hx
        (GR_reach_mem hQ hr hx)).2 ⟨hxy, hr⟩⟩

/-- **The spikes of `Q ∈ 𝒮` are the components of `G_R` meeting `Q`** (step F1). -/
theorem SProps.isSpike_iff {Q K : Finset V} :
    IsSpike G 𝒮 Q K ↔ Q ∈ 𝒮 ∧ ∃ x ∈ Q, K = rcl G 𝒮 x := by
  constructor
  · rintro ⟨hQ, ⟨x, hxK⟩, hc⟩
    have hxQ : x ∈ Q := ((hc x hxK x).1 hxK).1
    refine ⟨hQ, x, hxQ, ?_⟩
    ext y
    rw [hc x hxK y, h.rtg_adjIn_GS_iff hQ hxQ]
    exact ⟨fun h => h.2, fun hy => ⟨rcl_subset hQ hxQ hy, hy⟩⟩
  · rintro ⟨hQ, x, hx, rfl⟩
    refine ⟨hQ, ⟨x, mem_rcl.2 (SimpleGraph.Reachable.refl x)⟩, fun z hz y => ?_⟩
    have hzQ : z ∈ Q := rcl_subset hQ hx hz
    rw [h.rtg_adjIn_GS_iff hQ hzQ, rcl_eq_of_mem hz]
    exact ⟨fun hy => ⟨rcl_subset hQ hx hy, hy⟩, fun h => h.2⟩

theorem SProps.rcl_isSpike {Q : Finset V} (hQ : Q ∈ 𝒮) {x : V} (hx : x ∈ Q) :
    IsSpike G 𝒮 Q (rcl G 𝒮 x) :=
  h.isSpike_iff.2 ⟨hQ, x, hx, rfl⟩

omit h in
theorem mem_spikes {K : Finset V} : K ∈ spikes G 𝒮 ↔ ∃ Q, IsSpike G 𝒮 Q K := by
  classical simp [spikes]

omit h in
theorem IsSpike.mem {Q K : Finset V} (hK : IsSpike G 𝒮 Q K) : Q ∈ 𝒮 := hK.1

omit h in
theorem IsSpike.nonempty {Q K : Finset V} (hK : IsSpike G 𝒮 Q K) : K.Nonempty := hK.2.1

omit h in
theorem IsSpike.subset {Q K : Finset V} (hK : IsSpike G 𝒮 Q K) : K ⊆ Q :=
  fun y hy => ((hK.2.2 y hy y).1 hy).1

theorem IsSpike.eq_rcl {Q K : Finset V} (hK : IsSpike G 𝒮 Q K) {x : V} (hx : x ∈ K) :
    K = rcl G 𝒮 x := by
  obtain ⟨-, y, -, rfl⟩ := h.isSpike_iff.1 hK
  exact (rcl_eq_of_mem hx).symm

/-- **[NS21, Lemma 4.3]**: two spikes that meet coincide. -/
theorem IsSpike.eq_of_mem {Q Q' K K' : Finset V} (hK : IsSpike G 𝒮 Q K) (hK' : IsSpike G 𝒮 Q' K')
    {x : V} (hx : x ∈ K) (hx' : x ∈ K') : K = K' :=
  (hK.eq_rcl h hx).trans (hK'.eq_rcl h hx').symm

/-- **[NS21, Lemma 4.2]**: a spike meeting `Q' ∈ 𝒮` is contained in `Q'`. -/
theorem IsSpike.subset_of_mem {Q Q' K : Finset V} (hK : IsSpike G 𝒮 Q K) (hQ' : Q' ∈ 𝒮) {x : V}
    (hx : x ∈ K) (hxQ' : x ∈ Q') : K ⊆ Q' := by
  rw [hK.eq_rcl h hx]; exact rcl_subset hQ' hxQ'

/-- Every spike is a clique of `G_S`. -/
theorem IsSpike.clique {Q K : Finset V} (hK : IsSpike G 𝒮 Q K) : IsCliqueF (GS G 𝒮) K := by
  intro a ha b hb hab
  have hab' : (GR G 𝒮).Reachable a b := by
    rw [hK.eq_rcl h ha] at hb; exact mem_rcl.1 hb
  exact (h.GS_adj_of_mem_iff hK.mem (hK.subset ha) (hK.subset hb)).2 ⟨hab, hab'⟩

/-- A spike meeting a component of `G_S` is contained in it. -/
theorem IsSpike.subset_comp {Q K C : Finset V} (hK : IsSpike G 𝒮 Q K)
    (hC : IsComponentOf (GS G 𝒮) univ C) {x : V} (hxK : x ∈ K) (hxC : x ∈ C) : K ⊆ C := by
  intro y hy
  rw [hC.mem_iff hxC]
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · exact (hK.clique h hxK hy hxy).reachable

/-- An edge inside `Q ∩ Q'`, for distinct `Q, Q' ∈ 𝒮`, is rigid (as observed in the proof of
[NS21, Theorem 6.1]). -/
theorem SProps.GR_adj_of_mem_inter {Q Q' : Finset V} (hQ : Q ∈ 𝒮) (hQ' : Q' ∈ 𝒮) (hne : Q ≠ Q')
    {x y : V} (hxQ : x ∈ Q) (hxQ' : x ∈ Q') (hyQ : y ∈ Q) (hyQ' : y ∈ Q') (hxy : x ≠ y) :
    (GR G 𝒮).Adj x y := by
  refine ⟨h.clique hQ hxQ hyQ hxy, ?_⟩
  rintro (⟨Q'', hQ'', ⟨hx'', hy''⟩ | ⟨hy'', hx''⟩⟩ | hcl)
  · exact h.not_three_mem hQ hQ' hQ'' hne (fun e => hy'' (e ▸ hyQ)) (fun e => hy'' (e ▸ hyQ'))
      hxQ hxQ' hx''
  · exact h.not_three_mem hQ hQ' hQ'' hne (fun e => hx'' (e ▸ hxQ)) (fun e => hx'' (e ▸ hxQ'))
      hyQ hyQ' hy''
  · obtain ⟨a, haQ, haQ', b, hbQ', hbQ, hab, hnadj⟩ :=
      (h.maxClique hQ).exists_pair (h.maxClique hQ') hne
    have hxa : x ≠ a := fun e => haQ' (e ▸ hxQ')
    have hya : y ≠ a := fun e => haQ' (e ▸ hyQ')
    have hxb : x ≠ b := fun e => hbQ (e ▸ hxQ)
    have hyb : y ≠ b := fun e => hbQ (e ▸ hyQ)
    have ha : a ∈ commonNbhd G x y := by
      simp only [commonNbhd, mem_filter, mem_univ, true_and]
      exact ⟨h.clique hQ hxQ haQ hxa, h.clique hQ hyQ haQ hya⟩
    have hb : b ∈ commonNbhd G x y := by
      simp only [commonNbhd, mem_filter, mem_univ, true_and]
      exact ⟨h.clique hQ' hxQ' hbQ' hxb, h.clique hQ' hyQ' hbQ' hyb⟩
    exact hnadj (hcl ha hb hab)

/-- **Step F4**: for `x ∈ Q ∩ Q'` with `Q ≠ Q'` in `𝒮`, the spike of `x` is `Q ∩ Q'`, and it is
closed under the adjacency of `G_S` (by Definition 4.2 (ii)), hence a connected component of
`G_S`. -/
theorem SProps.inter_spike {Q Q' : Finset V} (hQ : Q ∈ 𝒮) (hQ' : Q' ∈ 𝒮) (hne : Q ≠ Q') {x : V}
    (hxQ : x ∈ Q) (hxQ' : x ∈ Q') :
    rcl G 𝒮 x = Q ∩ Q' ∧ ∀ y, (GS G 𝒮).Reachable x y ↔ y ∈ rcl G 𝒮 x := by
  have h1 : rcl G 𝒮 x = Q ∩ Q' := by
    ext y
    constructor
    · intro hy; exact mem_inter.2 ⟨rcl_subset hQ hxQ hy, rcl_subset hQ' hxQ' hy⟩
    · intro hy
      obtain ⟨hyQ, hyQ'⟩ := mem_inter.1 hy
      rw [mem_rcl]
      by_cases hxy : x = y
      · subst hxy; exact SimpleGraph.Reachable.refl _
      · exact (h.GR_adj_of_mem_inter hQ hQ' hne hxQ hxQ' hyQ hyQ' hxy).reachable
  have hclosed : ∀ u ∈ rcl G 𝒮 x, ∀ v, (GS G 𝒮).Adj u v → v ∈ rcl G 𝒮 x := by
    intro u hu v huv
    rw [h1] at hu
    obtain ⟨huQ, huQ'⟩ := mem_inter.1 hu
    have hux : rcl G 𝒮 u = rcl G 𝒮 x := rcl_eq_of_mem (h1 ▸ mem_inter.2 ⟨huQ, huQ'⟩)
    by_cases hvQ : v ∈ Q
    · rw [← hux, mem_rcl]; exact ((h.GS_adj_of_mem_iff hQ huQ hvQ).1 huv).2
    by_cases hvQ' : v ∈ Q'
    · rw [← hux, mem_rcl]; exact ((h.GS_adj_of_mem_iff hQ' huQ' hvQ').1 huv).2
    exfalso
    have := h.pw Q hQ Q' hQ' hne v ⟨fun hm => hvQ (mem_inter.1 hm).1, u, hu, huv.1⟩
    rcases mem_union.1 this with h' | h' <;> contradiction
  refine ⟨h1, fun y => ⟨fun hr => ?_, fun hy => (mem_rcl.1 hy).mono GR_le_GS⟩⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact mem_rcl.2 (SimpleGraph.Reachable.refl _)
  | tail _ hbc ih => exact hclosed _ ih _ hbc

/-- **Step F5**: if `𝒮 ≠ ∅` and `G` is connected, every component of `G_S` meets some member of
`𝒮`. -/
theorem SProps.exists_mem_reach (hne : 𝒮.Nonempty) (hconn : G.Connected) (x : V) :
    ∃ Q ∈ 𝒮, ∃ y ∈ Q, (GS G 𝒮).Reachable x y := by
  by_contra hc
  push_neg at hc
  have hall : ∀ y, G.Reachable x y → (GS G 𝒮).Reachable x y := by
    intro y hy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      have hadj : (GS G 𝒮).Adj b c := ⟨hbc, fun ⟨Q, hQ, hb, _, _⟩ => hc Q hQ b hb ih⟩
      exact ih.trans hadj.reachable
  obtain ⟨Q, hQ⟩ := hne
  have : Nonempty V := hconn.nonempty
  obtain ⟨y, hy⟩ := (h.maxClique hQ).nonempty
  exact hc Q hQ y hy (hall y (hconn.preconnected x y))

/-- Every component of `G_S` contains a spike (if `𝒮 ≠ ∅` and `G` is connected). -/
theorem SProps.exists_spike_subset (hne : 𝒮.Nonempty) (hconn : G.Connected) {C : Finset V}
    (hC : IsComponentOf (GS G 𝒮) univ C) : ∃ Q K, IsSpike G 𝒮 Q K ∧ K ⊆ C := by
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨Q, hQ, y, hy, hr⟩ := h.exists_mem_reach hne hconn x
  have hyC : y ∈ C := (hC.mem_iff hx y).2 hr
  have hsp := h.rcl_isSpike hQ hy
  exact ⟨Q, _, hsp, hsp.subset_comp h hC (mem_rcl.2 (SimpleGraph.Reachable.refl y)) hyC⟩

/-- **At most two pairs (spike, clique) per strip**: if the component `C` of `G_S` contains at most
two spikes (the conclusion of [NS21, Theorem 4.1]), then every family `P` of pairs `(K, c)` with
`K ⊆ C` a spike of `cl c` (`cl` injective) has at most two elements. When a spike is a spike of two
members `Q ≠ Q'`, it is the whole component (step F4), and no third member contains it. -/
theorem SProps.card_pairs_le_two {κ : Type} [DecidableEq κ] (cl : κ → Finset V)
    (hcl : Function.Injective cl) {C : Finset V} (hC : IsComponentOf (GS G 𝒮) univ C)
    (h2 : ((spikes G 𝒮).filter (· ⊆ C)).card ≤ 2) (P : Finset (Finset V × κ))
    (hP : ∀ p ∈ P, IsSpike G 𝒮 (cl p.2) p.1 ∧ p.1 ⊆ C) : P.card ≤ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ := two_lt_card.1 hc
  have hmemf : ∀ p ∈ P, p.1 ∈ (spikes G 𝒮).filter (· ⊆ C) := fun p hp =>
    mem_filter.2 ⟨mem_spikes.2 ⟨_, (hP p hp).1⟩, (hP p hp).2⟩
  -- if two distinct pairs share their spike `K`, every pair has spike `K`
  have key : ∀ q₁ ∈ P, ∀ q₂ ∈ P, q₁ ≠ q₂ → q₁.1 = q₂.1 → ∀ r ∈ P, r.1 = q₁.1 := by
    intro q₁ hq₁ q₂ hq₂ hq hq' r hr
    have hcne : q₁.2 ≠ q₂.2 := fun e => hq (Prod.ext hq' e)
    have hs₁ := (hP q₁ hq₁).1
    have hs₂ : IsSpike G 𝒮 (cl q₂.2) q₁.1 := hq' ▸ (hP q₂ hq₂).1
    obtain ⟨x, hx⟩ := hs₁.nonempty
    have hxQ₁ := hs₁.subset hx
    have hxQ₂ := hs₂.subset hx
    obtain ⟨hr1, hr2⟩ := h.inter_spike hs₁.mem hs₂.mem (hcl.ne hcne) hxQ₁ hxQ₂
    have hxC : x ∈ C := (hP q₁ hq₁).2 hx
    have hCK : C ⊆ q₁.1 := by
      intro y hy
      rw [hs₁.eq_rcl h hx, ← hr2]; exact (hC.mem_iff hxC y).1 hy
    obtain ⟨z, hz⟩ := (hP r hr).1.nonempty
    exact (hP r hr).1.eq_of_mem h hs₁ hz (hCK ((hP r hr).2 hz))
  have hsame : p₁.1 = p₂.1 ∨ p₁.1 = p₃.1 ∨ p₂.1 = p₃.1 := by
    by_contra hd
    push_neg at hd
    have : 2 < ((spikes G 𝒮).filter (· ⊆ C)).card :=
      two_lt_card.2 ⟨_, hmemf p₁ hp₁, _, hmemf p₂ hp₂, _, hmemf p₃ hp₃, hd.1, hd.2.1, hd.2.2⟩
    omega
  obtain ⟨K, hall⟩ : ∃ K, ∀ r ∈ P, r.1 = K := by
    rcases hsame with e | e | e
    · exact ⟨_, key p₁ hp₁ p₂ hp₂ h₁₂ e⟩
    · exact ⟨_, key p₁ hp₁ p₃ hp₃ h₁₃ e⟩
    · exact ⟨_, key p₂ hp₂ p₃ hp₃ h₂₃ e⟩
  have hne : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → cl q.2 ≠ cl q'.2 := fun q hq q' hq' hqq' e =>
    hqq' (Prod.ext ((hall q hq).trans (hall q' hq').symm) (hcl e))
  have hs₁ := (hP p₁ hp₁).1
  obtain ⟨x, hx⟩ := hs₁.nonempty
  have hxK : ∀ q ∈ P, x ∈ cl q.2 := fun q hq =>
    (hP q hq).1.subset (by rw [hall q hq, ← hall p₁ hp₁]; exact hx)
  exact h.not_three_mem (hP p₁ hp₁).1.mem (hP p₂ hp₂).1.mem (hP p₃ hp₃).1.mem
    (hne _ hp₁ _ hp₂ h₁₂) (hne _ hp₁ _ hp₃ h₁₃) (hne _ hp₂ _ hp₃ h₂₃)
    (hxK _ hp₁) (hxK _ hp₂) (hxK _ hp₃)

/-! ## Lemmas 4.5 and 4.6 of [NS21] -/

/-- **[NS21, Lemma 4.5]**: if `wu, wv ∈ E_S` and `uv ∉ E_S`, then `uv ∉ E`. The proof is that of
[NS21, p. 417–418]. -/
theorem SProps.lemma45 {u v w : V} (hwu : (GS G 𝒮).Adj w u) (hwv : (GS G 𝒮).Adj w v)
    (huv : ¬ (GS G 𝒮).Adj u v) : ¬ G.Adj u v := by
  intro hG
  obtain ⟨Q, hQ, hu, hv, hr⟩ : ∃ Q ∈ 𝒮, u ∈ Q ∧ v ∈ Q ∧ ¬ (GR G 𝒮).Reachable u v := by
    by_contra hc; exact huv ⟨hG, hc⟩
  have hw : w ∉ Q := fun hw => hr (((h.GS_adj_of_mem_iff hQ hw hu).1 hwu).2.symm.trans
    ((h.GS_adj_of_mem_iff hQ hw hv).1 hwv).2)
  obtain ⟨w', hw'Q, hw'w, hnadj⟩ := (h.maxClique hQ).exists_nonadj hw
  have hsoft : Soft G 𝒮 u v := by
    by_contra hs; exact hr (show (GR G 𝒮).Adj u v from ⟨hG, hs⟩).reachable
  -- the core: `u ∈ Qh`, `v ∉ Qh` is impossible
  have core : ∀ a b, a ∈ Q → b ∈ Q → (GS G 𝒮).Adj w a → ∀ Qh ∈ 𝒮, a ∈ Qh → b ∉ Qh → False := by
    intro a b ha hb hwa Qh hQh haQh hbQh
    have hne : Q ≠ Qh := fun e => hbQh (e ▸ hb)
    have := h.pw Q hQ Qh hQh hne w ⟨fun hm => hw (mem_inter.1 hm).1, a, mem_inter.2 ⟨ha, haQh⟩,
      hwa.1.symm⟩
    have hwQh : w ∈ Qh := by
      rcases mem_union.1 this with h' | h'
      · exact absurd h' hw
      · exact h'
    exact hw (GR_reach_mem hQ ((h.GS_adj_of_mem_iff hQh hwQh haQh).1 hwa).2.symm ha)
  rcases hsoft with ⟨Qh, hQh, ⟨huh, hvh⟩ | ⟨hvh, huh⟩⟩ | hc
  · exact core u v hu hv hwu Qh hQh huh hvh
  · exact core v u hv hu hwv Qh hQh hvh huh
  · have hw'u : w' ≠ u := by rintro rfl; exact hnadj hwu.1
    have hw'v : w' ≠ v := by rintro rfl; exact hnadj hwv.1
    have h1 : w ∈ commonNbhd G u v := by
      simp only [commonNbhd, mem_filter, mem_univ, true_and]; exact ⟨hwu.1.symm, hwv.1.symm⟩
    have h2 : w' ∈ commonNbhd G u v := by
      simp only [commonNbhd, mem_filter, mem_univ, true_and]
      exact ⟨h.clique hQ hu hw'Q hw'u.symm, h.clique hQ hv hw'Q hw'v.symm⟩
    exact hnadj (hc h1 h2 hw'w.symm)

omit h in
@[simp] theorem gplus_inl_inl {u v : V} :
    (Gplus G 𝒮).Adj (.inl u) (.inl v) ↔ (GS G 𝒮).Adj u v := Iff.rfl

omit h in
@[simp] theorem gplus_inl_inr {u : V} {K : {K // K ∈ spikes G 𝒮}} :
    (Gplus G 𝒮).Adj (.inl u) (.inr K) ↔ u ∈ K.1 := Iff.rfl

omit h in
@[simp] theorem gplus_inr_inl {u : V} {K : {K // K ∈ spikes G 𝒮}} :
    (Gplus G 𝒮).Adj (.inr K) (.inl u) ↔ u ∈ K.1 := Iff.rfl

omit h in
@[simp] theorem gplus_inr_inr {K K' : {K // K ∈ spikes G 𝒮}} :
    ¬ (Gplus G 𝒮).Adj (.inr K) (.inr K') := id

/-- **[NS21, Lemma 4.6]**: the lifting `G⁺` is claw-free. The proof is that of [NS21, p. 418]. -/
theorem SProps.gplus_clawFree (hcf : ClawFree G) : ClawFree (Gplus G 𝒮) := by
  -- two lifting nodes adjacent to the same node coincide (Lemma 4.3)
  have hA : ∀ (w : V) (K₁ K₂ : {K // K ∈ spikes G 𝒮}), w ∈ K₁.1 → w ∈ K₂.1 → K₁ = K₂ := by
    intro w K₁ K₂ h₁ h₂
    obtain ⟨Q₁, hs₁⟩ := mem_spikes.1 K₁.2
    obtain ⟨Q₂, hs₂⟩ := mem_spikes.1 K₂.2
    exact Subtype.ext (hs₁.eq_of_mem h hs₂ h₁ h₂)
  -- one lifting leaf
  have hB : ∀ (w a b : V) (K : {K // K ∈ spikes G 𝒮}), (GS G 𝒮).Adj w a → (GS G 𝒮).Adj w b →
      w ∈ K.1 → a ∉ K.1 → b ∉ K.1 → a ≠ b → ¬ (GS G 𝒮).Adj a b → False := by
    intro w a b K hwa hwb hwK haK hbK hab hnab
    obtain ⟨Q, hs⟩ := mem_spikes.1 K.2
    have hwQ := hs.subset hwK
    have hnot : ∀ c, (GS G 𝒮).Adj w c → c ∉ K.1 → c ∉ Q := by
      intro c hwc hcK hcQ
      apply hcK
      rw [hs.eq_rcl h hwK, mem_rcl]
      exact ((h.GS_adj_of_mem_iff hs.mem hwQ hcQ).1 hwc).2
    have hGab := h.lemma45 hwa hwb hnab
    exact (h.wn Q hs.mem).2 a b ⟨hnot a hwa haK, w, hwQ, hwa.1⟩ ⟨hnot b hwb hbK, w, hwQ, hwb.1⟩
      hab hGab w hwQ ⟨hwa.1.symm, hwb.1.symm⟩
  intro c x y z hx hy hz hxy hxz hyz
  by_contra hn
  push_neg at hn
  obtain ⟨nxy, nxz, nyz⟩ := hn
  rcases c with w | K
  · rcases x with a | Ka <;> rcases y with b | Kb <;> rcases z with d | Kd <;>
      simp only [gplus_inl_inl, gplus_inl_inr, ne_eq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, not_false_eq_true] at hx hy hz hxy hxz hyz nxy nxz nyz
    · have := hcf hx.1 hy.1 hz.1 hxy hxz hyz
      rcases this with e | e | e
      · exact h.lemma45 hx hy nxy e
      · exact h.lemma45 hx hz nxz e
      · exact h.lemma45 hy hz nyz e
    · exact hB w a b Kd hx hy hz nxz nyz hxy nxy
    · exact hB w a d Kb hx hz hy nxy nyz hxz nxz
    · exact hyz (hA w Kb Kd hy hz)
    · exact hB w b d Ka hy hz hx nxy nxz hyz nyz
    · exact hxz (hA w Ka Kd hx hz)
    · exact hxy (hA w Ka Kb hx hy)
    · exact hxy (hA w Ka Kb hx hy)
  · rcases x with a | Ka
    · rcases y with b | Kb
      · simp only [gplus_inr_inl, gplus_inl_inl, ne_eq, Sum.inl.injEq] at hx hy hxy nxy
        obtain ⟨Q, hs⟩ := mem_spikes.1 K.2
        exact nxy (hs.clique h hx hy hxy)
      · exact gplus_inr_inr hy
    · exact gplus_inr_inr hx

end Family

/-! ## The literal statements of Lemmas 4.5 and 4.6, proved -/

/-- **[NS21, Lemma 4.5]**, proved (`NS21Lemma45` is not an assumption). -/
theorem ns21Lemma45 : NS21Lemma45 := by
  intro V _ _ G _ S _ _ _ _ u v w hwu hwv huv
  exact (sProps_sArt S).lemma45 hwu hwv huv

/-- **[NS21, Lemma 4.6]**, proved (`NS21Lemma46` is not an assumption). -/
theorem ns21Lemma46 : NS21Lemma46 := by
  intro V _ _ G _ S _ hcf _ _
  exact (sProps_sArt S).gplus_clawFree hcf

end NS21

end MwssClawFree
