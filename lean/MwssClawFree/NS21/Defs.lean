import MwssClawFree.Cost.Components

/-!
# The definitions of [NS21, Sections 2–4] and the statements used from [NS21] and [FOS14]

This file formalizes, as literally as possible, the definitions of

* [NS21] P. Nobili, A. Sassano, *An `O(n² log n)` algorithm for the weighted stable set problem
  in claw-free graphs*, Math. Program. 186 (2021) 409–437, Sections 2–4;
* [FOS14] Y. Faenza, G. Oriolo, G. Stauffer, *Solving the weighted stable set problem in claw-free
  graphs via decomposition*, J. ACM 61(4) (2014), Article 20,

that are needed to state the results of [NS21, Section 4] which the decomposition of Section 5.1 of
the paper (and its derivation in Section S3 of the Supplementary Information) uses, and it states those results as `Prop`s (they are **hypotheses**, never assumed
here). Every docstring of a literature statement quotes the statement verbatim, with its page.

Definitions (all on a finite simple graph):

* cliques and maximal cliques, regular and strongly regular nodes, 5-wheels ([NS21, p. 411]);
* connected components ([NS21, p. 411]), `IsComponentOf`;
* the neighbourhood `N(W)` of a set ([NS21, p. 410–411]), `InNbhd`;
* free nodes, similarity, the free dissimilarity graph `G_F`, F-cliques, the S-cover, Q-distant
  pairs and weakly normal cliques ([NS21, pp. 411–412]);
* canonical stable sets ([NS21, Definition 4.1, p. 414]);
* the family of S-articulation cliques ([NS21, Definition 4.2, p. 414]), `SArt`;
* soft and rigid edges and the rigid structure `G_R` ([NS21, Definition 4.3, p. 414]);
* the ungluing `G_S`, spikes and strips ([NS21, Definition 4.4, p. 415]);
* the lifting `G⁺` ([NS21, Definition 4.5, p. 417]) and regular components ([NS21, p. 415]).

Definitions 4.3–4.5 depend on `G` and on the family `𝒮` only; they are stated for an arbitrary
family `𝒮` of vertex sets, and applied to `𝒮 = SArt G S`.

Literature statements (hypotheses, `Prop`s): `NS21Thm41`, `NS21Lemma47`, `NS21Lemma412`,
`FouquetLemma`. The proofs use only the weak forms `NS21Lemma47weak` and `NS21Lemma412weak`, which
follow from the literal statements under either reading of an ambiguous word (`NS21Lemma47.weak`,
`NS21Lemma47onG.weak`, `NS21Lemma412.weak`).
The statements of [NS21, Lemmas 4.5 and 4.6] are also given (`NS21Lemma45`, `NS21Lemma46`), but
they are **proved** in `MwssClawFree.NS21.Structure`, not assumed.
-/

namespace MwssClawFree

namespace NS21

open Finset

/-! ## General graph notions -/

section General

variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)

/-- `K` is a clique: its vertices are pairwise adjacent ([NS21, p. 411]). -/
def IsCliqueF (K : Finset W) : Prop := ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → H.Adj x y

/-- `K` is a maximal clique: a clique contained in no other clique. -/
def IsMaxClique (K : Finset W) : Prop := IsCliqueF H K ∧ ∀ K', IsCliqueF H K' → K ⊆ K' → K' = K

/-- The cliques `K₁`, `K₂` cover the closed neighbourhood `N[v] = N(v) ∪ {v}` of `v`. -/
def Covers (v : W) (K₁ K₂ : Finset W) : Prop := ∀ x, (x = v ∨ H.Adj v x) → x ∈ K₁ ∨ x ∈ K₂

/-- **Regular node** ([NS21, p. 411]): "A node `v ∈ V` is said to be regular if its closed
neighborhood can be covered by two (not necessarily distinct) maximal cliques". This is also the
definition of [FOS14, p. 20:11]. -/
def Regular (v : W) : Prop := ∃ K₁ K₂, IsMaxClique H K₁ ∧ IsMaxClique H K₂ ∧ Covers H v K₁ K₂

/-- The maximal cliques `K₁`, `K₂` form a cover of `N[v]` **at `v`**: both contain `v` and together
they contain `N[v]`. -/
def CoversAt (v : W) (K₁ K₂ : Finset W) : Prop :=
  IsMaxClique H K₁ ∧ IsMaxClique H K₂ ∧ v ∈ K₁ ∧ v ∈ K₂ ∧ Covers H v K₁ K₂

/-- **Strongly regular node** ([NS21, p. 411]): "if such a cover is unique the node is said to be
strongly regular" (the cover is an unordered pair of maximal cliques).

The covers compared are those by two maximal cliques **containing `v`** (`CoversAt`). This is how
[NS21] uses the notion: in its example (p. 412) "the unique pair of maximal cliques covering
`N[3]` is `C₃ = {3, 4}`, `C̄₃ = {3, 5, 8}`", both containing `3`, and in the proof of
[NS21, Theorem 5.2] strong regularity of `s` is tested on `N(s)` alone (the complement of
`G[N(s)]`). Without this restriction no node of a maximal clique `K` with `N[v] ⊆ K` would be
strongly regular unless `G` is complete, since `(K, K)` and `(K, K')` would both be covers for any
other maximal clique `K'`. `Regular` is kept exactly as stated in [NS21] (any two maximal
cliques); for the existence of a cover the two readings agree, since a maximal clique meeting
`N[v]` can be replaced by a maximal clique containing `v` and that part of `N[v]`. -/
def StronglyRegular (v : W) : Prop :=
  Regular H v ∧ ∀ K₁ K₂ K₁' K₂', CoversAt H v K₁ K₂ → CoversAt H v K₁' K₂' →
      (K₁' = K₁ ∧ K₂' = K₂) ∨ (K₁' = K₂ ∧ K₂' = K₁)

/-- **5-wheel** ([NS21, p. 411]): "A 5-wheel `W₅ = (a : v₁, …, v₅)` is a graph consisting of a
chordless cycle `R = (v₁, …, v₅)` called rim of `W₅` and a node `a` (hub of `W₅`) adjacent to every
node of `R`." The rim is `r : Fin 5 → W`, its consecutive nodes being `r i`, `r (i + 1)`. This is
also the 5-wheel of [FOS14, p. 20:6] (a `k`-wheel with `k = 5`, centred in `a`). -/
def IsFiveWheel (a : W) (r : Fin 5 → W) : Prop :=
  Function.Injective r ∧ (∀ i, H.Adj a (r i)) ∧ ∀ i j, H.Adj (r i) (r j) ↔ (j = i + 1 ∨ i = j + 1)

/-- The adjacency of the subgraph `H[U]` induced by `U`, as a relation on `W`. -/
def AdjIn (U : Finset W) (x y : W) : Prop := x ∈ U ∧ y ∈ U ∧ H.Adj x y

/-- **Connected component** of the subgraph `H[U]` induced by `U` ([NS21, p. 411]: "If no edge in
`E` has exactly one end-node in `W` and `W` is minimal with this property we say that `W` is (or
induces) a connected component of `G`"): a non-empty set `K ⊆ U` which, for each of its nodes `x`,
consists of the nodes of `U` joined to `x` by a path of `H[U]`. For `U = univ`, these are the
connected components of `H`. -/
def IsComponentOf (U K : Finset W) : Prop :=
  K.Nonempty ∧ ∀ x ∈ K, ∀ y, y ∈ K ↔ (y ∈ U ∧ Relation.ReflTransGen (AdjIn H U) x y)

/-- **Regular component** ([NS21, p. 415]): "A connected component of a graph `G` containing only
regular nodes is called a regular component". -/
def IsRegularComponent (K : Finset W) : Prop :=
  IsComponentOf H univ K ∧ ∀ x ∈ K, Regular H x

end General

/-! ## Stable sets, wings, F-cliques, S-cover, weakly normal cliques -/

section Stable

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbourhood `N(W)` of a set ([NS21, pp. 410–411]): "the set of nodes in `V \ W` adjacent
in `G` to some node in `W`". `InNbhd G W x` means `x ∈ N(W)`. -/
def InNbhd (Wset : Finset V) (x : V) : Prop := x ∉ Wset ∧ ∃ w ∈ Wset, G.Adj w x

/-- A maximal stable set. -/
def IsMaximalStable (S : Finset V) : Prop :=
  IsStable G S ∧ ∀ v, v ∉ S → ¬ IsStable G (insert v S)

/-- **Free node** ([NS21, p. 411]): "any node `v ∈ V \ S` … is called … free if
`|N(v) ∩ S| = 1`". -/
def IsFree (S : Finset V) (v : V) : Prop := v ∉ S ∧ (S.filter (G.Adj v)).card = 1

/-- `F(T)` ([NS21, p. 411]): "the set of free nodes with respect to `S` which are adjacent to some
node `t ∈ T`". `InFreeOf G S T v` means `v ∈ F(T)`. -/
def InFreeOf (S T : Finset V) (v : V) : Prop := IsFree G S v ∧ ∃ t ∈ T, G.Adj v t

/-- **Canonical stable set** ([NS21, Definition 4.1, p. 414]): "Let `G(V, E)` be a connected
claw-free graph. A maximal stable set `S` of `G` with the property that, for each `s ∈ S`, `F(s)`
induces a clique in `G` is said to be canonical." -/
def IsCanonical (S : Finset V) : Prop :=
  IsMaximalStable G S ∧ ∀ s ∈ S, ∀ u v, InFreeOf G S {s} u → InFreeOf G S {s} v → u ≠ v → G.Adj u v

/-- **Free dissimilarity graph** `G_F(F(S), E_F)` ([NS21, p. 412]): "the graph with edge-set
`E_F = {uv ∈ E : u, v ∈ F(S), u ≁ v}`", where `u ∼ v` (similar) iff `N(u) ∩ S = N(v) ∩ S`. It is
written as a graph on `V` whose edges join free nodes only; its node set is `F(S)` (`freeSet`). -/
def GF (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ IsFree G S u ∧ IsFree G S v ∧ S.filter (G.Adj u) ≠ S.filter (G.Adj v)
  symm _ _ h := ⟨h.1.symm, h.2.2.1, h.2.1, fun e => h.2.2.2 e.symm⟩
  loopless _ h := h.1.ne rfl

/-- The node set `F(S)` of the free dissimilarity graph: the free nodes. -/
noncomputable def freeSet (S : Finset V) : Finset V := by
  classical exact univ.filter (IsFree G S)

/-- **F-clique** ([NS21, p. 412]): "A connected component `D` of `G_F` is said to be an F-clique
defined by `S` if it induces a maximal clique in `G`." -/
def IsFClique (S D : Finset V) : Prop :=
  IsComponentOf (GF G S) (freeSet G S) D ∧ IsMaxClique G D

/-- **The S-cover** ([NS21, p. 412]): "Let `Z` be the set of strongly regular nodes in `S`. For each
`s ∈ Z`, let `(C_s, C̄_s)` be the unique pair of maximal cliques covering `N[s]`. The family
`𝒞(S) = {(C_s, C̄_s) : s ∈ Z}` is said to be the S-cover of `G`. … we also say that some clique `C`
belongs to the S-cover `𝒞(S)` if `C ∈ {C_s, C̄_s}` for some pair `(C_s, C̄_s) ∈ 𝒞(S)`." -/
def InSCover (S C : Finset V) : Prop :=
  ∃ s ∈ S, StronglyRegular G s ∧ ∃ C', CoversAt G s C C'

/-- The family `𝒞 ∪ ℱ` of the cliques of the S-cover and of the F-cliques ([NS21, p. 414]: "We let
`𝒞 ≡ 𝒞(S)` be the S-cover of `G` and `ℱ ≡ ℱ(S)` the family of F-cliques"). -/
noncomputable def CF (S : Finset V) : Finset (Finset V) := by
  classical exact univ.filter fun Q => InSCover G S Q ∨ IsFClique G S Q

/-- **Weakly normal clique** ([NS21, p. 412]): "Two non-adjacent nodes `u, v ∈ N(Q)` are said to be
`Q`-distant if `N(u) ∩ N(v) ∩ Q = ∅` and `Q`-close otherwise. A maximal clique `Q` is … weakly
normal if every two non-adjacent nodes in `N(Q)` are `Q`-distant." -/
def WeaklyNormal (Q : Finset V) : Prop :=
  IsMaxClique G Q ∧ ∀ u v, InNbhd G Q u → InNbhd G Q v → u ≠ v → ¬ G.Adj u v →
    ∀ q ∈ Q, ¬ (G.Adj u q ∧ G.Adj v q)

/-- **S-articulation cliques** ([NS21, Definition 4.2, p. 414]): "The family of S-articulation
cliques `𝒮` is obtained from `𝒞 ∪ ℱ` by removing: (i) any clique `Q` which is not weakly normal;
(ii) any pair of weakly normal cliques `Q, K` such that `N(Q ∩ K) ⊄ (Q ∪ K)`."
The pairs of (ii) are pairs of distinct cliques of `𝒞 ∪ ℱ`, removed simultaneously (as in the
construction of `𝒮` in the proof of [NS21, Theorem 5.4], p. 431–432). -/
noncomputable def SArt (S : Finset V) : Finset (Finset V) := by
  classical exact (CF G S).filter fun Q => WeaklyNormal G Q ∧
    ∀ K ∈ CF G S, K ≠ Q → WeaklyNormal G K → ∀ x, InNbhd G (Q ∩ K) x → x ∈ Q ∪ K

end Stable

/-! ## Soft and rigid edges, ungluing, spikes, strips, lifting (Definitions 4.3–4.5) -/

section Ungluing

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (𝒮 : Finset (Finset V))

/-- The common neighbourhood `N(u) ∩ N(v)`. -/
def commonNbhd (u v : V) : Finset V := univ.filter fun x => G.Adj u x ∧ G.Adj v x

/-- `u` and `v` are distinguished by `T` ([NS21, p. 411]): "`u ∈ T` and `v ∉ T` or vice versa". -/
def Distinguished (T : Finset V) (u v : V) : Prop := (u ∈ T ∧ v ∉ T) ∨ (v ∈ T ∧ u ∉ T)

/-- **Soft edge** ([NS21, Definition 4.3, p. 414]): "An edge `uv ∈ E` is soft if `u` and `v` are
distinguished by some clique `Q ∈ 𝒮` or `N(u) ∩ N(v)` is a clique in `G`." -/
def Soft (u v : V) : Prop := (∃ Q ∈ 𝒮, Distinguished Q u v) ∨ IsCliqueF G (commonNbhd G u v)

theorem soft_comm {u v : V} : Soft G 𝒮 u v ↔ Soft G 𝒮 v u := by
  have h1 : ∀ T, Distinguished T u v ↔ Distinguished T v u := fun T => by
    unfold Distinguished; tauto
  have h2 : commonNbhd G u v = commonNbhd G v u := by
    ext x; simp [commonNbhd, and_comm]
  simp only [Soft, h1, h2]

/-- **Rigid structure** `G_R(V, E_R)` ([NS21, Definition 4.3, p. 414]): "An edge which is not soft
is said to be rigid in `G`. Let `E_R ⊆ E` be the set of rigid edges of `G`. The graph `G_R(V, E_R)`
is said to be the rigid structure of `G`". -/
def GR : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ Soft G 𝒮 u v
  symm _ _ h := ⟨h.1.symm, fun h' => h.2 ((soft_comm G 𝒮).1 h')⟩
  loopless _ h := h.1.ne rfl

/-- **Ungluing** `G_S(V, E_S)` ([NS21, Definition 4.4, p. 415]): "The ungluing of `G` is the graph
`G_S(V, E_S)` obtained by removing any edge `uv` belonging to some `Q ∈ 𝒮` and such that `u` and `v`
belong to different components of `G_R`." -/
def GS : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ∃ Q ∈ 𝒮, u ∈ Q ∧ v ∈ Q ∧ ¬ (GR G 𝒮).Reachable u v
  symm _ _ h := ⟨h.1.symm, fun ⟨Q, hQ, hv, hu, hr⟩ => h.2 ⟨Q, hQ, hu, hv, fun h' => hr h'.symm⟩⟩
  loopless _ h := h.1.ne rfl

noncomputable instance : DecidableRel (GS G 𝒮).Adj := Classical.decRel _

/-- **Spike** ([NS21, Definition 4.4, p. 415]): "For each clique `Q ∈ 𝒮`, any connected component
`K ⊆ Q` of `G_S[Q]` is said to be a spike of `Q`." -/
def IsSpike (Q K : Finset V) : Prop := Q ∈ 𝒮 ∧ IsComponentOf (GS G 𝒮) Q K

/-- The family `𝒦` of all the spikes ([NS21, Definition 4.4]: "We denote by `𝒦` the family of all
the spikes"). -/
noncomputable def spikes : Finset (Finset V) := by
  classical exact univ.filter fun K => ∃ Q, IsSpike G 𝒮 Q K

/-- **Strip** ([NS21, Definition 4.4, p. 415]): "call strip a connected component of `G_S`
containing at most two spikes". -/
def IsStrip (C : Finset V) : Prop :=
  IsComponentOf (GS G 𝒮) univ C ∧ ((spikes G 𝒮).filter (· ⊆ C)).card ≤ 2

/-- The node set `V⁺ = V ∪ L` of the lifting: the nodes of `G` and one lifting node `q_K` for each
spike `K ∈ 𝒦`. -/
abbrev LiftV := V ⊕ {K // K ∈ spikes G 𝒮}

/-- **Lifting** `G⁺(V⁺, E⁺)` ([NS21, Definition 4.5, p. 417]): "The graph `G⁺(V⁺, E⁺)` obtained
from `G_S` by adding the nodes `L = {q_K : K ∈ 𝒦}` and making each `q_K` complete to `K` is said to
be the lifting of `G` and the nodes in `L` are said to be the lifting nodes of `G⁺`." -/
def Gplus : SimpleGraph (LiftV G 𝒮) where
  Adj
    | .inl u, .inl v => (GS G 𝒮).Adj u v
    | .inl u, .inr K => u ∈ K.1
    | .inr K, .inl u => u ∈ K.1
    | .inr _, .inr _ => False
  symm := by
    rintro (u | K) (v | K') h <;> simp_all [(GS G 𝒮).adj_comm]
  loopless := by
    rintro (u | K) h
    · exact (GS G 𝒮).loopless u h
    · exact h

noncomputable instance : DecidableRel (Gplus G 𝒮).Adj := Classical.decRel _

end Ungluing

/-! ## The statements of [NS21] and [FOS14] used (hypotheses) -/

/-- **[NS21, Theorem 4.1, p. 415]**: "Every connected component of `G_S` is a strip."
Under the standing hypotheses of [NS21, Section 4, p. 414]: "we assume that a connected
claw-free graph `G(V, E)` with `α(G) ≥ 4` and a canonical stable set `S` of `G` are given", and
`𝒮` is the family of S-articulation cliques of Definition 4.2. -/
def NS21Thm41 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ∀ C, IsComponentOf (GS G (SArt G S)) univ C → IsStrip G (SArt G S) C

/-- **[NS21, Lemma 4.5, p. 417]**: "If `wu` and `wv` are edges in `E_S` while `uv ∉ E_S` then `uv`
does not belong to `E`." (Standing hypotheses of [NS21, Section 4, p. 414].)
**Proved** in `MwssClawFree.NS21.Structure` (`ns21Lemma45`), not assumed. -/
def NS21Lemma45 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ∀ u v w, (GS G (SArt G S)).Adj w u → (GS G (SArt G S)).Adj w v →
      ¬ (GS G (SArt G S)).Adj u v → ¬ G.Adj u v

/-- **[NS21, Lemma 4.6, p. 418]**: "The graph `G⁺` is claw-free." (Standing hypotheses of
[NS21, Section 4, p. 414].) **Proved** in `MwssClawFree.NS21.Structure` (`ns21Lemma46`), not
assumed. -/
def NS21Lemma46 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ClawFree (Gplus G (SArt G S))

/-- **[NS21, Lemma 4.7, p. 418]**: "Every regular connected component `C` of `G⁺` is net-free."
(Standing hypotheses of [NS21, Section 4, p. 414]; a regular component is one "containing only
regular nodes", [NS21, p. 415], regularity being that of the graph `G⁺` whose component it is.) -/
def NS21Lemma47 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ∀ K : Finset (LiftV G (SArt G S)), IsRegularComponent (Gplus G (SArt G S)) K →
      NetFree (indG (Gplus G (SArt G S)) K)

/-- **The weak form of [NS21, Lemma 4.7]**: a connected component `C` of `G⁺` whose nodes are all
regular in `G⁺` and whose nodes of `G` are all regular in `G` is net-free. It follows from the
statement of Lemma 4.7 whether "regular" is read in `G⁺` (`NS21Lemma47.weak`) or, for the nodes of
`G`, in `G` (`NS21Lemma47onG.weak`). Only this weak form is used. -/
def NS21Lemma47weak : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ∀ K : Finset (LiftV G (SArt G S)), IsComponentOf (Gplus G (SArt G S)) univ K →
      (∀ x ∈ K, Regular (Gplus G (SArt G S)) x) → (∀ v, Sum.inl v ∈ K → Regular G v) →
      NetFree (indG (Gplus G (SArt G S)) K)

/-- [NS21, Lemma 4.7] with the other reading of "regular": the nodes of `G` in the component are
regular in `G` (the lifting nodes are simplicial, hence regular in `G⁺`, in any case). -/
def NS21Lemma47onG : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ∀ K : Finset (LiftV G (SArt G S)), IsComponentOf (Gplus G (SArt G S)) univ K →
      (∀ v, Sum.inl v ∈ K → Regular G v) → NetFree (indG (Gplus G (SArt G S)) K)

theorem NS21Lemma47.weak (h : NS21Lemma47) : NS21Lemma47weak := by
  intro V _ _ G _ S hc hcf hα hcan K hK hreg _
  exact h G S hc hcf hα hcan K ⟨hK, hreg⟩

theorem NS21Lemma47onG.weak (h : NS21Lemma47onG) : NS21Lemma47weak := by
  intro V _ _ G _ S hc hcf hα hcan K hK _ hreg
  exact h G S hc hcf hα hcan K hK hreg

/-- **[NS21, Lemma 4.12, p. 424]**: "If `W = (a : v₁, …, v₅)` is a 5-wheel in `G` then there exists a
strip `C` of `G_S` with the property that `W ⊆ V(C)` and `α(C) ≤ 3`." (Standing hypotheses of
[NS21, Section 4, p. 414].) The strip `C` is a connected component of `G_S`, a subgraph of `G_S`,
so `α(C)` is the stability number of `G_S[V(C)]`. -/
def NS21Lemma412 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ∀ a (r : Fin 5 → V), IsFiveWheel G a r →
      ∃ C, IsStrip G (SArt G S) C ∧ a ∈ C ∧ (∀ i, r i ∈ C) ∧
        alpha (indG (GS G (SArt G S)) C) ≤ 3

/-- **The weak form of [NS21, Lemma 4.12]**: the same statement with `α(G[V(C)]) ≤ 3` in place of
`α(C) ≤ 3`. It follows from the statement of Lemma 4.12 whether `α(C)` is read as the stability
number of `G_S[V(C)]` (`NS21Lemma412.weak`, since `G_S` is a spanning subgraph of `G`) or of
`G[V(C)]` (then it is the statement itself). Only this weak form is used. -/
def NS21Lemma412weak : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), G.Connected → ClawFree G → 4 ≤ alpha G → IsCanonical G S →
    ∀ a (r : Fin 5 → V), IsFiveWheel G a r →
      ∃ C, IsStrip G (SArt G S) C ∧ a ∈ C ∧ (∀ i, r i ∈ C) ∧ alpha (indG G C) ≤ 3

/-- **[FOS14, Lemma 3.1, p. 20:11] (Fouquet 1993)**, first sentence: "If `G` is a connected
claw-free graph `G` with `α(G) ≥ 3`, then each vertex is either regular or is the center of a
five-wheel." (The second sentence, on long odd anti-wheels, is not used.) This is the fact cited
in [NS21, Section 4.2, p. 425] as [Fouquet 1993, Corollary 1.2]: "every irregular node of `G` is
the hub of a 5-wheel". -/
def FouquetLemma : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    G.Connected → ClawFree G → 3 ≤ alpha G → ∀ v, Regular G v ∨ ∃ r : Fin 5 → W, IsFiveWheel G v r

end NS21

end MwssClawFree
