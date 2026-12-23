import MwssClawFree.NS21.Structure

/-!
# The two kinds of strips and the `{claw, net}`-free case

This file proves, from `NS21Lemma47weak` and `NS21Lemma412weak` (consequences of the literal
statements `NS21Lemma47` and `NS21Lemma412`: `NS21Lemma47.weak`, `NS21Lemma412.weak`) and
`FouquetLemma`, the facts on the kinds of the strips used for Proposition 5.1 (iii) and derived in
Section S3 of the Supplementary Information:

* **regularity in the lifting** (`regular_gplus_inl_of_not_mem`, `regular_gplus_inl_of_mem`,
  `regular_gplus_inr`): a node of `G` in no member of `𝒮` that is regular in `G` is regular in
  `G⁺` (its neighbours are the same, and a clique of `G` in its closed neighbourhood stays a clique
  of `G⁺` by [NS21, Lemma 4.5]); a node `u` of some `Q ∈ 𝒮` is regular in `G⁺` (its closed
  neighbourhood is covered by its spike `K` together with the lifting node `q_K`, and by `u`
  together with `N_{G_S}(u) \ K`, a clique since `Q` is weakly normal and by Lemma 4.5); a lifting
  node is simplicial, hence regular;
* **a strip whose nodes are all regular in `G` is `{claw, net}`-free** (`clawNetFree_of_regular`):
  `G_S[C]` is an induced subgraph of `G⁺` (claw-free, [NS21, Lemma 4.6], proved) and of the
  connected component `C⁺` of `G⁺` containing `C`, which is a regular component, hence net-free
  ([NS21, Lemma 4.7]);
* **a strip with an irregular node has `α(G[V(C)]) ≤ 3`** (`alpha_le_three_of_irregular`): the
  irregular node is the hub of a 5-wheel (Fouquet, [FOS14, Lemma 3.1]), and the strip of
  [NS21, Lemma 4.12] containing the wheel is `C`;
* **if `𝒮 = ∅`, then `G` is `{claw, net}`-free** (`clawNetFree_of_sArt_eq_empty`): then `G_S = G`
  is connected, a 5-wheel would give `α(G) ≤ 3` by Lemma 4.12, so every node is regular, and `G` is
  net-free by Lemma 4.7.
-/

namespace MwssClawFree

namespace NS21

open Finset

/-! ## Stability numbers under embeddings -/

/-- If `φ` maps the stable sets of `H'` injectively to stable sets of `H`, then `α(H') ≤ α(H)`.
(The statement holds for any decidability instances.) -/
theorem alpha_le_of_map {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {H : SimpleGraph W} {H' : SimpleGraph W'} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (φ : W' → W) (hφ : Function.Injective φ) (hadj : ∀ u v, H.Adj (φ u) (φ v) → H'.Adj u v) :
    alpha H' ≤ alpha H := by
  obtain ⟨T, hT, hcard⟩ := exists_stable_card_alpha H'
  have hst : IsStable H (T.map ⟨φ, hφ⟩) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact hT ha hb (hadj a b hxy)
  rw [← hcard, ← card_map ⟨φ, hφ⟩]
  exact card_le_alpha H hst

/-- **The weak form of [NS21, Lemma 4.12] follows from its statement**: `G_S` is a spanning
subgraph of `G`, so `α(G[V(C)]) ≤ α(G_S[V(C)])`. -/
theorem NS21Lemma412.weak (h : NS21Lemma412) : NS21Lemma412weak := by
  intro V _ _ G _ S hconn hcf hα hcan a r hw
  obtain ⟨C, hC, ha, hr, hαC⟩ := h G S hconn hcf hα hcan a r hw
  refine ⟨C, hC, ha, hr, le_trans ?_ hαC⟩
  exact alpha_le_of_map id Function.injective_id fun u v huv => huv.1

section Family

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {𝒮 : Finset (Finset V)} (h : SProps G 𝒮)
include h

/-! ## Regularity in the lifting -/

/-- The closed neighbourhood of a lifting node `q_K` is the clique `K ∪ {q_K}`. -/
theorem lift_clique (K : {K // K ∈ spikes G 𝒮}) :
    IsCliqueF (Gplus G 𝒮) (insert (.inr K) (K.1.image Sum.inl)) := by
  obtain ⟨Q, hs⟩ := mem_spikes.1 K.2
  intro x hx y hy hxy
  simp only [mem_insert, mem_image] at hx hy
  rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
  · exact absurd rfl hxy
  · exact hb
  · exact ha
  · exact hs.clique h ha hb fun e => hxy (e ▸ rfl)

/-- **A lifting node is regular in `G⁺`** (it is simplicial, [NS21, p. 417]). -/
theorem regular_gplus_inr (K : {K // K ∈ spikes G 𝒮}) : Regular (Gplus G 𝒮) (.inr K) := by
  refine regular_of_cliques (lift_clique h K) (lift_clique h K) fun x hx => Or.inl ?_
  rcases hx with rfl | hx
  · exact mem_insert_self _ _
  · rcases x with u | K'
    · exact mem_insert_of_mem (mem_image_of_mem _ hx)
    · exact absurd hx (gplus_inr_inr)

/-- **A regular node of `G` in no member of `𝒮` is regular in `G⁺`.** -/
theorem regular_gplus_inl_of_not_mem {u : V} (hu : ∀ Q ∈ 𝒮, u ∉ Q) (hreg : Regular G u) :
    Regular (Gplus G 𝒮) (.inl u) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hcov⟩ := hreg
  have hGS : ∀ x, G.Adj u x → (GS G 𝒮).Adj u x := fun x hx =>
    ⟨hx, fun ⟨Q, hQ, huQ, _, _⟩ => hu Q hQ huQ⟩
  -- the part of a clique of `G` inside `N[u]` is a clique of `G⁺`
  have hcl : ∀ K, IsCliqueF G K →
      IsCliqueF (Gplus G 𝒮) ((K.filter fun x => x = u ∨ G.Adj u x).image Sum.inl) := by
    intro K hK x hx y hy hxy
    simp only [mem_image, mem_filter] at hx hy
    obtain ⟨a, ⟨haK, ha⟩, rfl⟩ := hx
    obtain ⟨b, ⟨hbK, hb⟩, rfl⟩ := hy
    have hab : a ≠ b := fun e => hxy (e ▸ rfl)
    show (GS G 𝒮).Adj a b
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hGS b hb
    · rcases hb with rfl | hb
      · exact (hGS a ha).symm
      · by_contra hn
        exact h.lemma45 (hGS a ha) (hGS b hb) hn (hK haK hbK hab)
  refine regular_of_cliques (hcl K₁ hK₁.1) (hcl K₂ hK₂.1) fun x hx => ?_
  have key : ∀ y, (y = u ∨ G.Adj u y) → (.inl y : LiftV G 𝒮) ∈
      (K₁.filter fun x => x = u ∨ G.Adj u x).image Sum.inl ∨
      (.inl y : LiftV G 𝒮) ∈ (K₂.filter fun x => x = u ∨ G.Adj u x).image Sum.inl := by
    intro y hy
    rcases hcov y hy with h1 | h1
    · exact Or.inl (mem_image_of_mem _ (mem_filter.2 ⟨h1, hy⟩))
    · exact Or.inr (mem_image_of_mem _ (mem_filter.2 ⟨h1, hy⟩))
  rcases hx with rfl | hx
  · exact key u (Or.inl rfl)
  · rcases x with y | K
    · exact key y (Or.inr (GS_adj_le hx))
    · exfalso
      obtain ⟨Q, hs⟩ := mem_spikes.1 K.2
      exact hu Q hs.mem (hs.subset hx)

/-- **A node of a member of `𝒮` is regular in `G⁺`**: `N⁺[u]` is covered by its spike `K` with the
lifting node `q_K`, and by `u` with its other neighbours, a clique since `Q` is weakly normal. -/
theorem regular_gplus_inl_of_mem {Q : Finset V} (hQ : Q ∈ 𝒮) {u : V} (hu : u ∈ Q) :
    Regular (Gplus G 𝒮) (.inl u) := by
  classical
  have hs := h.rcl_isSpike hQ hu
  have huK : u ∈ rcl G 𝒮 u := mem_rcl.2 (SimpleGraph.Reachable.refl u)
  let kK : {K // K ∈ spikes G 𝒮} := ⟨rcl G 𝒮 u, mem_spikes.2 ⟨Q, hs⟩⟩
  let B : Finset (LiftV G 𝒮) := insert (.inl u)
    ((univ.filter fun x => (GS G 𝒮).Adj u x ∧ x ∉ rcl G 𝒮 u).image Sum.inl)
  have hnotQ : ∀ x, (GS G 𝒮).Adj u x → x ∉ rcl G 𝒮 u → x ∉ Q := by
    intro x hux hxK hxQ
    exact hxK (mem_rcl.2 ((h.GS_adj_of_mem_iff hQ hu hxQ).1 hux).2)
  have hB : IsCliqueF (Gplus G 𝒮) B := by
    intro x hx y hy hxy
    simp only [B, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨a, ⟨hua, haK⟩, rfl⟩ <;> rcases hy with rfl | ⟨b, ⟨hub, hbK⟩, rfl⟩
    · exact absurd rfl hxy
    · exact hub
    · exact hua.symm
    · have hab : a ≠ b := fun e => hxy (e ▸ rfl)
      show (GS G 𝒮).Adj a b
      by_contra hn
      exact (h.wn Q hQ).2 a b ⟨hnotQ a hua haK, u, hu, hua.1⟩ ⟨hnotQ b hub hbK, u, hu, hub.1⟩ hab
        (h.lemma45 hua hub hn) u hu ⟨hua.1.symm, hub.1.symm⟩
  refine regular_of_cliques (lift_clique h kK) hB fun x hx => ?_
  rcases hx with rfl | hx
  · exact Or.inr (mem_insert_self _ _)
  · rcases x with y | K'
    · by_cases hyK : y ∈ rcl G 𝒮 u
      · exact Or.inl (mem_insert_of_mem (mem_image_of_mem _ hyK))
      · exact Or.inr (mem_insert_of_mem (mem_image_of_mem _
          (mem_filter.2 ⟨mem_univ _, hx, hyK⟩)))
    · left
      obtain ⟨Q', hs'⟩ := mem_spikes.1 K'.2
      have : K' = kK := Subtype.ext (hs'.eq_of_mem h hs hx huK)
      rw [this]; exact mem_insert_self _ _

/-! ## Components of `G_S` and of `G⁺` -/

omit h in
/-- The map `G⁺ → G_S` sending a lifting node to a node of its spike. -/
noncomputable def proj : LiftV G 𝒮 → V
  | .inl u => u
  | .inr K => (mem_spikes.1 K.2).choose_spec.nonempty.choose

theorem proj_reach_of_adj {a b : LiftV G 𝒮} (hab : (Gplus G 𝒮).Adj a b) :
    (GS G 𝒮).Reachable (proj a) (proj b) := by
  have hk : ∀ (K : {K // K ∈ spikes G 𝒮}) (u : V), u ∈ K.1 →
      (GS G 𝒮).Reachable u (proj (.inr K)) := by
    intro K u hu
    have hs := (mem_spikes.1 K.2).choose_spec
    have hk : proj (.inr K) ∈ K.1 := hs.nonempty.choose_spec
    by_cases e : u = proj (.inr K)
    · rw [e]
    · exact (hs.clique h hu hk e).reachable
  rcases a with u | K <;> rcases b with v | K'
  · exact (show (GS G 𝒮).Adj u v from hab).reachable
  · exact hk K' u hab
  · exact (hk K v hab).symm
  · exact absurd hab gplus_inr_inr

theorem reach_of_gplus_reach {x y : V} (hr : (Gplus G 𝒮).Reachable (.inl x) (.inl y)) :
    (GS G 𝒮).Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
  exact hr.lift' proj fun a b hab =>
    (SimpleGraph.reachable_iff_reflTransGen _ _).1 (proj_reach_of_adj h hab)

omit h in
theorem gplus_reach_of_reach {x y : V} (hr : (GS G 𝒮).Reachable x y) :
    (Gplus G 𝒮).Reachable (.inl x) (.inl y) :=
  hr.map (⟨Sum.inl, fun hab => hab⟩ : GS G 𝒮 →g Gplus G 𝒮)

/-- **A strip whose nodes are all regular is `{claw, net}`-free**: `G_S[C]` is an induced subgraph
of the claw-free graph `G⁺` ([NS21, Lemma 4.6]) and of the connected component `C⁺` of `G⁺`
containing `C`, which is a regular component and hence net-free (the hypothesis `h47`, which is
the weak form of [NS21, Lemma 4.7]). -/
theorem clawNetFree_of_regular (hcf : ClawFree G)
    (h47 : ∀ K : Finset (LiftV G 𝒮), IsComponentOf (Gplus G 𝒮) univ K →
      (∀ x ∈ K, Regular (Gplus G 𝒮) x) → (∀ v, Sum.inl v ∈ K → Regular G v) →
      NetFree (indG (Gplus G 𝒮) K))
    {C : Finset V} (hC : IsComponentOf (GS G 𝒮) univ C) (hreg : ∀ v ∈ C, Regular G v) :
    ClawNetFree (indG (GS G 𝒮) C) := by
  refine ⟨(h.gplus_clawFree hcf).of_embedding (fun x => .inl x.1)
    (fun x y e => Subtype.ext (Sum.inl_injective e)) fun _ _ => Iff.rfl, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hC.1
  let Cp := comp (Gplus G 𝒮) (.inl x₀)
  have hreg' : ∀ z ∈ Cp, Regular (Gplus G 𝒮) z := by
    intro z hz
    rcases z with y | K
    · have hyC : y ∈ C := (hC.mem_iff hx₀ y).2 (reach_of_gplus_reach h (mem_comp.1 hz))
      by_cases hy : ∃ Q ∈ 𝒮, y ∈ Q
      · obtain ⟨Q, hQ, hyQ⟩ := hy
        exact regular_gplus_inl_of_mem h hQ hyQ
      · push_neg at hy
        exact regular_gplus_inl_of_not_mem h hy (hreg y hyC)
    · exact regular_gplus_inr h K
  have hnf := h47 Cp (isComponentOf_comp _) hreg' fun y hy =>
    hreg y ((hC.mem_iff hx₀ y).2 (reach_of_gplus_reach h (mem_comp.1 hy)))
  refine hnf.of_embedding (fun y => ⟨.inl y.1, mem_comp.2 (gplus_reach_of_reach
    ((hC.mem_iff hx₀ y.1).1 y.2))⟩) (fun a b e => ?_) fun _ _ => Iff.rfl
  exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val e))

end Family

/-! ## The kinds of the strips of `G_S` for `𝒮 = SArt G S` -/

section Kinds

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V}

/-- **A strip whose nodes are all regular in `G` is `{claw, net}`-free**, from
[NS21, Lemma 4.7] (and Lemma 4.6, proved). -/
theorem clawNetFree_of_regular_sArt (h47 : NS21Lemma47weak) (hconn : G.Connected) (hcf : ClawFree G)
    (hα : 4 ≤ alpha G) (hcan : IsCanonical G S) {C : Finset V}
    (hC : IsComponentOf (GS G (SArt G S)) univ C) (hreg : ∀ v ∈ C, Regular G v) :
    ClawNetFree (indG (GS G (SArt G S)) C) :=
  clawNetFree_of_regular (sProps_sArt S) hcf (h47 G S hconn hcf hα hcan) hC hreg

/-- **A strip containing an irregular node has `α(G[V(C)]) ≤ 3`**, from Fouquet's lemma
([FOS14, Lemma 3.1]) and the weak form of [NS21, Lemma 4.12]. -/
theorem alpha_le_three_of_irregular (hF : FouquetLemma) (h412 : NS21Lemma412weak)
    (hconn : G.Connected) (hcf : ClawFree G) (hα : 4 ≤ alpha G) (hcan : IsCanonical G S)
    {C : Finset V} (hC : IsComponentOf (GS G (SArt G S)) univ C) {a : V} (ha : a ∈ C)
    (hirr : ¬ Regular G a) : alpha (indG G C) ≤ 3 := by
  obtain ⟨r, hr⟩ := (hF G hconn hcf (by omega) a).resolve_left hirr
  obtain ⟨C', hC', haC', -, hαC'⟩ := h412 G S hconn hcf hα hcan a r hr
  have : C' = C := hC'.1.eq_of_mem hC haC' ha
  exact this ▸ hαC'

/-- **The `{claw, net}`-free case**: if `𝒮 = ∅`, then `G` is `{claw, net}`-free (Section S3 of the
Supplementary Information, the first alternative of Proposition 5.1), from Fouquet's lemma and [NS21, Lemmas 4.7 and 4.12] (weak form). -/
theorem clawNetFree_of_sArt_eq_empty (hF : FouquetLemma) (h412 : NS21Lemma412weak)
    (h47 : NS21Lemma47weak) (hconn : G.Connected) (hcf : ClawFree G) (hα : 4 ≤ alpha G)
    (hcan : IsCanonical G S) (hemp : SArt G S = ∅) : ClawNetFree G := by
  have hGS : ∀ u v, (GS G (SArt G S)).Adj u v ↔ G.Adj u v := by
    intro u v; rw [GS_adj_iff, hemp]; simp
  obtain ⟨x₀⟩ := hconn.nonempty
  have hC : IsComponentOf (GS G (SArt G S)) univ univ := by
    rw [isComponentOf_univ_iff]
    refine ⟨x₀, ?_⟩
    ext y
    simp only [mem_univ, mem_comp, true_iff]
    have hr := hconn.preconnected x₀ y
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
    exact hr.mono fun a b hab => (hGS a b).2 hab
  have hreg : ∀ v ∈ (univ : Finset V), Regular G v := by
    intro v _
    by_contra hirr
    have h3 := alpha_le_three_of_irregular hF h412 hconn hcf hα hcan hC (mem_univ v) hirr
    have : alpha G ≤ alpha (indG G univ) :=
      alpha_le_of_map (fun v => ⟨v, mem_univ v⟩) (fun a b e => congrArg Subtype.val e)
        fun _ _ h => h
    omega
  have hcnf := clawNetFree_of_regular_sArt h47 hconn hcf hα hcan hC hreg
  exact hcnf.of_embedding (fun v => ⟨v, mem_univ v⟩) (fun a b e => congrArg Subtype.val e)
    fun u v => (hGS u v).symm

end Kinds

end NS21

end MwssClawFree
