import MwssClawFree.Candidates
import MwssClawFree.ComplementaryTrie
import MwssClawFree.AlphaThree

/-!
# Algorithm 2 (MaxStableTriple) and the assembled Theorem 4.6

This file covers the following objects of the paper (Sections 4.4–4.5):

* **Algorithm 2** (`alg:maxtriple`), `MaxStableTriple(G)`: the computable function
  `maxStableTriple`, which follows the pseudocode line by line (labels `mt:*`); the candidate `C_4`
  is computed by `cand4Trie` (lines `mt:c4`–`mt:endstep2`): a bound vertex `â`, the split of
  `F_T(s)` into `Z_1 = F_T(s) ∩ N(â)` and `Z_2 = F_T(s) ∖ N(â)`, and two calls of
  `ComplementaryTrie(W_T(s,t), F_T(t), Z_j)` (Algorithm 1, `complementaryTrie`).
* **Theorem 4.4** (`thm:maxtriple`), correctness: `thm4_4_maxStableTriple` (in a claw-free graph,
  the output is an optimal triple, or `none` exactly when `G` has no stable triple), with
  `thm4_4_eq_none_iff` and `thm4_4_eq_some`. The key step, that the two calls compute `C_4` as in
  Definition 3.4, is `cand4TrieAt_spec`; it holds for *every* choice of `â ∈ W_T(s,t)`.
* **Theorem 4.6** (`thm:alpha3`), assembled: `mwssAlphaLeThree` is the procedure
  `alphaThreeMWSS` of `MwssClawFree.AlphaThree` instantiated with Lemma 3.1 (`optPair`) and
  Algorithm 2; `thm4_6_mwssAlphaLeThree` is its correctness, conditional only on the external
  hypothesis `IsCardinalityCertificate` (Proposition 4.5, NS17, Theorem 2.1).

Running times are proved in `MwssClawFree.Cost.MaxStableTriple`.

## Modelling choices

* As in `MwssClawFree.StablePair`, the vertices are given as a list `vs` with `∀ v, v ∈ vs`
  (repetitions allowed). The sets of Definition 3.2 are obtained by filtering `vs`.
* Line `tr:sort` of Algorithm 1 (sorting `Z_j` and `F_T(t)` by non-increasing
  weight) are performed here by `sortByWeightList` (duplicate removal and a merge sort); the
  correctness theorem of Algorithm 1 (`prop4_3_trie`) holds for every such order, so the
  tie-breaking is irrelevant.
* The bound vertex `â` of line `mt:split` is the first vertex of `W_T(s,t)` in `vs`; since
  `cand4TrieAt_spec` holds for every `â ∈ W_T(s,t)`, this is no loss of generality.
* The output of Algorithm 2 is an `Option (Finset V)` (`none` is the report "`G` has no stable
  triple"), as for the candidates of `MwssClawFree.Candidates`.
-/

namespace MwssClawFree

open Finset

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Sorting by weight -/

section Sorting

variable {V' : Type*} [DecidableEq V']

/-- A list sorted by non-increasing weight, without repetitions (line `tr:sort`
of Algorithm 1). -/
def sortByWeightList (w : V' → R) (l : List V') : List V' :=
  l.dedup.mergeSort fun a b => decide (w b ≤ w a)

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem isWeightOrder_sortByWeightList (w : V' → R) {l : List V'} {S : Finset V'}
    (hl : ∀ v, v ∈ l ↔ v ∈ S) : IsWeightOrder w S (sortByWeightList w l) := by
  have hp := List.mergeSort_perm l.dedup fun a b => decide (w b ≤ w a)
  refine ⟨hp.nodup_iff.mpr (List.nodup_dedup l), fun v => ?_, ?_⟩
  · rw [sortByWeightList, hp.mem_iff, List.mem_dedup, hl]
  · have := List.sorted_mergeSort (le := fun a b => decide (w b ≤ w a))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hbc.trans hab)
      (fun a b => by simpa using le_total (w b) (w a)) l.dedup
    simpa using this

end Sorting

/-! ## The candidate `C_4` by two calls of `ComplementaryTrie` -/

/-- The set `{x, y, z}` of a triple `(x, y, z)`. -/
def tripleSet {V' : Type*} [DecidableEq V'] (p : V' × V' × V') : Finset V' := {p.1, p.2.1, p.2.2}

/-- Lines `mt:split`–`mt:c4get` of **Algorithm 2** (alg:maxtriple), for a given bound vertex
`â`: `Z_1 = F_T(s) ∩ N(â)`, `Z_2 = F_T(s) ∖ N(â)`, the two calls
`ComplementaryTrie(W_T(s,t), F_T(t), Z_j)` (line `mt:calls`), and a heaviest returned triple
(line `mt:c4get`), or `none` if both calls report that no triple exists (line `mt:c4set`). -/
def cand4TrieAt (w : V → R) (vs : List V) (s t a : V) : Option (Finset V) :=
  let W := vs.filter (· ∈ WT G s t)
  let Fs := vs.filter (· ∈ FT G s t)
  let Ft := sortByWeightList w (vs.filter (· ∈ FT G t s))
  let Z1 := sortByWeightList w (Fs.filter fun v => G.Adj a v)
  let Z2 := sortByWeightList w (Fs.filter fun v => ¬ G.Adj a v)
  bestOf (wt w) [(complementaryTrie G w W Ft Z1).map tripleSet,
    (complementaryTrie G w W Ft Z2).map tripleSet]

/-- Lines `mt:c4`–`mt:endstep2` of **Algorithm 2** (alg:maxtriple): `C_4` is undefined if
`W_T(s,t) = ∅`; otherwise a bound vertex `â` is chosen (the first vertex of `W_T(s,t)` in `vs`)
and `cand4TrieAt` is applied. -/
def cand4Trie (w : V → R) (vs : List V) (s t : V) : Option (Finset V) :=
  match vs.filter (· ∈ WT G s t) with
  | [] => none
  | a :: _ => cand4TrieAt G w vs s t a

variable {G}

section C4

variable {α : Type*} {P Q : α → Prop} {f : α → R} {o1 o2 : Option α}

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- The heavier of two maximizers is a maximizer on the union of the two families. -/
theorem MaxSpec.bestOf_two (h1 : MaxSpec P f o1) (h2 : MaxSpec Q f o2) :
    MaxSpec (fun a => P a ∨ Q a) f (bestOf f [o1, o2]) := by
  rcases hb : bestOf f [o1, o2] with _ | a
  · rw [bestOf_eq_none] at hb
    have e1 : o1 = none := hb o1 (by simp)
    have e2 : o2 = none := hb o2 (by simp)
    subst e1 e2
    rintro a (ha | ha)
    · exact h1 a ha
    · exact h2 a ha
  · obtain ⟨hmem, hle⟩ := bestOf_eq_some hb
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with e | e
      · rw [← e] at h1; exact Or.inl h1.1
      · rw [← e] at h2; exact Or.inr h2.1
    · rintro b (hb' | hb')
      · obtain ⟨a', e, -, hba'⟩ := h1.exists_ge hb'
        exact hba'.trans (hle a' (by simp [e]))
      · obtain ⟨a', e, -, hba'⟩ := h2.exists_ge hb'
        exact hba'.trans (hle a' (by simp [e]))

omit [Fintype V] in
/-- **Proposition 4.3** (prop:trie), restated as a maximizer specification on sets: the output of
`ComplementaryTrie`, seen as a set, is a heaviest `(X,Y,Z)`-triple, or `none` if there is none. -/
theorem prop4_3_maxSpec (hG : ClawFree G) {X Y Z : Finset V} (hXYZ : XYZHyp G X Y Z) {w : V → R}
    {xs ys zs : List V} (hxs : ∀ v, v ∈ xs ↔ v ∈ X) (hys : IsWeightOrder w Y ys)
    (hzs : IsWeightOrder w Z zs) :
    MaxSpec (fun C => ∃ x y z, IsXYZTriple G X Y Z x y z ∧ C = {x, y, z}) (wt w)
      ((complementaryTrie G w xs ys zs).map tripleSet) := by
  obtain ⟨hnone, hsome⟩ := prop4_3_trie hG hXYZ hxs hys hzs
  rcases hr : complementaryTrie G w xs ys zs with _ | ⟨x, y, z⟩
  · rintro C ⟨x, y, z, h, -⟩
    exact hnone.1 hr ⟨x, y, z, h⟩
  · obtain ⟨h, hmax⟩ := hsome x y z hr
    refine ⟨⟨x, y, z, h, rfl⟩, ?_⟩
    rintro C ⟨x', y', z', h', rfl⟩
    exact hmax x' y' z' h'

/-- The hypotheses of Algorithm 1 hold for the two calls of line `mt:calls`: `W_T(s,t)`,
`F_T(t)` and `Z_j` are pairwise disjoint, and `Z_j` is a clique by Lemma 3.3 (proof of
Theorem 4.4). -/
theorem xyzHyp_of_sub (hG : ClawFree G) {s t a : V} (hadj : ¬ G.Adj s t) (ha : a ∈ WT G s t)
    {Z : Finset V} (hZ : Z = FT G s t ∩ nbhd G a ∨ Z = FT G s t \ nbhd G a) :
    XYZHyp G (WT G s t) (FT G t s) Z := by
  have hZF : Z ⊆ FT G s t := by
    rcases hZ with rfl | rfl
    · exact inter_subset_left
    · exact sdiff_subset
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_FT.1 hx').2 (mem_WT.1 hx).1
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_FT.1 (hZF hx')).2 (mem_WT.1 hx).2
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_FT.1 (hZF hx')).2 (mem_FT.1 hx).1
  · rcases hZ with rfl | rfl
    · exact (lemma3_3_structure hG hadj ha).1
    · exact (lemma3_3_structure hG hadj ha).2

/-- The `C_4` triples are exactly the `(W_T(s,t), F_T(t), Z_1)`-triples and the
`(W_T(s,t), F_T(t), Z_2)`-triples, since `F_T(s)` is the disjoint union of `Z_1` and `Z_2`
(proof of Theorem 4.4). -/
theorem isC4Triple_iff_split {s t a : V} (C : Finset V) :
    IsC4Triple G s t C ↔
      (∃ x y z, IsXYZTriple G (WT G s t) (FT G t s) (FT G s t ∩ nbhd G a) x y z ∧
        C = {x, y, z}) ∨
      (∃ x y z, IsXYZTriple G (WT G s t) (FT G t s) (FT G s t \ nbhd G a) x y z ∧
        C = {x, y, z}) := by
  constructor
  · rintro ⟨a', ha', b, hb, c, hc, rfl, hst⟩
    have hst' : IsStable G {a', c, b} := by rwa [pair_comm]
    by_cases hab : b ∈ nbhd G a
    · exact Or.inl ⟨a', c, b, ⟨ha', hc, mem_inter.2 ⟨hb, hab⟩, hst'⟩, by rw [pair_comm]⟩
    · exact Or.inr ⟨a', c, b, ⟨ha', hc, mem_sdiff.2 ⟨hb, hab⟩, hst'⟩, by rw [pair_comm]⟩
  · rintro (⟨x, y, z, ⟨hx, hy, hz, hst⟩, rfl⟩ | ⟨x, y, z, ⟨hx, hy, hz, hst⟩, rfl⟩)
    · exact ⟨x, hx, z, (mem_inter.1 hz).1, y, hy, by rw [pair_comm], hst⟩
    · exact ⟨x, hx, z, (mem_sdiff.1 hz).1, y, hy, by rw [pair_comm], hst⟩

end C4

/-- Lines `mt:split`–`mt:endstep2` of Algorithm 2 compute `C_4` as in **Definition 3.4**
(def:candidates), for **every** bound vertex `â ∈ W_T(s,t)`: this is the core of the proof of
**Theorem 4.4** (thm:maxtriple), via Lemma 3.3 and Proposition 4.3. Only `s ≁ t` is used. -/
theorem cand4TrieAt_spec (hG : ClawFree G) (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs)
    {s t a : V} (hadj : ¬ G.Adj s t) (ha : a ∈ WT G s t) :
    C4Spec G w s t (cand4TrieAt G w vs s t a) := by
  have hW : ∀ v, v ∈ vs.filter (· ∈ WT G s t) ↔ v ∈ WT G s t := fun v => by simp [hvs]
  have hFt : IsWeightOrder w (FT G t s) (sortByWeightList w (vs.filter (· ∈ FT G t s))) :=
    isWeightOrder_sortByWeightList w fun v => by simp [hvs]
  have hZ1 : IsWeightOrder w (FT G s t ∩ nbhd G a)
      (sortByWeightList w ((vs.filter (· ∈ FT G s t)).filter fun v => G.Adj a v)) :=
    isWeightOrder_sortByWeightList w fun v => by simp [hvs]; tauto
  have hZ2 : IsWeightOrder w (FT G s t \ nbhd G a)
      (sortByWeightList w ((vs.filter (· ∈ FT G s t)).filter fun v => ¬ G.Adj a v)) :=
    isWeightOrder_sortByWeightList w fun v => by simp [hvs]; tauto
  have h1 := prop4_3_maxSpec hG (xyzHyp_of_sub hG hadj ha (Or.inl rfl)) hW hFt hZ1
  have h2 := prop4_3_maxSpec hG (xyzHyp_of_sub hG hadj ha (Or.inr rfl)) hW hFt hZ2
  exact (h1.bestOf_two h2).congr fun C => (isC4Triple_iff_split C).symm

/-- Lines `mt:c4`–`mt:endstep2` of **Algorithm 2** compute `C_4` as in **Definition 3.4**
(def:candidates): `cand4Trie` meets `C4Spec` (proof of **Theorem 4.4**, thm:maxtriple). -/
theorem cand4Trie_spec (hG : ClawFree G) (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs)
    {s t : V} (hadj : ¬ G.Adj s t) : C4Spec G w s t (cand4Trie G w vs s t) := by
  unfold cand4Trie
  rcases hW : vs.filter (· ∈ WT G s t) with _ | ⟨a, rest⟩
  · -- `W_T(s,t) = ∅`: no `C_4` triple
    rintro C ⟨a, ha, -⟩
    have : a ∈ vs.filter (· ∈ WT G s t) := List.mem_filter.2 ⟨hvs a, decide_eq_true ha⟩
    rw [hW] at this
    exact List.not_mem_nil this
  · have ha : a ∈ WT G s t := by
      have : a ∈ vs.filter (· ∈ WT G s t) := by rw [hW]; exact List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.1 this).2
    exact cand4TrieAt_spec hG w hvs hadj ha

/-! ## Algorithm 2 -/

variable (G)

/-- **Algorithm 2** (alg:maxtriple), `MaxStableTriple(G)`, where `vs` lists the vertices of `G`.
Step 1: an optimal pair `T = {s, t}` by Lemma 3.1 (line `mt:pair`), or the report that `G` has no
stable triple (`none`, line `mt:nopair`). Step 2: the defined candidates, `C_1 = {s, t, u}` with
`u` a heaviest vertex of `SF_T` (lines `mt:u`, `mt:c1`), `C_2`, `C_3` by a heaviest pair of
`F_T(t)`, `F_T(s)` (lines `mt:c2`, `mt:c3`), and `C_4` by two calls of `ComplementaryTrie`
(lines `mt:c4`–`mt:endstep2`). Step 3: a heaviest defined candidate, or `none` if no candidate is
defined (lines `mt:step3`–`mt:end`). -/
def maxStableTriple (w : V → R) (vs : List V) : Option (Finset V) :=
  match optPair G w vs with
  | none => none
  | some (s, t) =>
    bestOf (wt w) [cand1 G w vs s t, cand2 G w vs s t, cand3 G w vs s t, cand4Trie G w vs s t]

omit [IsOrderedAddMonoid R] in
/-- Algorithm 2 is the skeleton `tripleViaCandidates` of `MwssClawFree.Candidates` with the
procedure `cand4Trie` for `C_4`. -/
theorem maxStableTriple_eq_tripleViaCandidates (w : V → R) (vs : List V) :
    maxStableTriple G w vs = tripleViaCandidates G w vs (cand4Trie G w vs) := rfl

variable {G}

/-- **Theorem 4.4** (thm:maxtriple), correctness: for a claw-free graph `G` with arbitrary
weights, Algorithm 2 returns a maximum-weight stable triple, and it returns `none` (the report
"`G` has no stable triple") exactly when `G` has no stable triple. -/
theorem thm4_4_maxStableTriple (hG : ClawFree G) (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) :
    MaxSpec (fun S : Finset V => S.card = 3 ∧ IsStable G S) (wt w) (maxStableTriple G w vs) :=
  tripleViaCandidates_spec hG w hvs fun _ _ hT => cand4Trie_spec hG w hvs hT.pair_spec.2.1

/-- **Theorem 4.4** (thm:maxtriple): Algorithm 2 reports that `G` has no stable triple exactly
when this is the case. -/
theorem thm4_4_eq_none_iff (hG : ClawFree G) {w : V → R} {vs : List V} (hvs : ∀ v, v ∈ vs) :
    maxStableTriple G w vs = none ↔ ¬ ∃ S : Finset V, S.card = 3 ∧ IsStable G S := by
  rw [(thm4_4_maxStableTriple hG w hvs).eq_none_iff]
  simp

/-- **Theorem 4.4** (thm:maxtriple): if Algorithm 2 returns `S`, then `S` is an optimal triple. -/
theorem thm4_4_eq_some (hG : ClawFree G) {w : V → R} {vs : List V} (hvs : ∀ v, v ∈ vs)
    {S : Finset V} (h : maxStableTriple G w vs = some S) : IsMaxStableOfCard G w 3 S := by
  have := thm4_4_maxStableTriple hG w hvs
  rw [h] at this
  exact ⟨this.1.1, this.1.2, fun S' h1 h2 => this.2 S' ⟨h1, h2⟩⟩

/-! ## Theorem 4.6, assembled -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [IsOrderedAddMonoid R] in
/-- A maximizer specification of stable sets with `k` vertices meets the solver specification
`IsOptimalOfCardAnswer` of `MwssClawFree.AlphaThree`. -/
theorem isOptimalOfCardAnswer_of_maxSpec {w : V → R} {k : ℕ} {o : Option (Finset V)}
    (h : MaxSpec (fun S : Finset V => S.card = k ∧ IsStable G S) (wt w) o) :
    IsOptimalOfCardAnswer G w k o := by
  cases o with
  | none => exact fun S h1 h2 => h S ⟨h1, h2⟩
  | some S => exact ⟨h.1.1, h.1.2, fun S' h1 h2 => h.2 S' ⟨h1, h2⟩⟩

variable (G)

/-- The algorithm of **Theorem 4.6** (thm:alpha3), fully assembled: the procedure
`alphaThreeMWSS` with the optimal pair of Lemma 3.1 (`optPair`) and the optimal triple of
Algorithm 2 (`maxStableTriple`). It receives the stable set `cert` of Proposition 4.5. -/
def mwssAlphaLeThree (cert : Finset V) (w : V → R) (vs : List V) : AlphaThreeResult V :=
  alphaThreeMWSS (fun w vs => (optPair G w vs).map fun p => ({p.1, p.2} : Finset V))
    (fun w vs => maxStableTriple G w vs) cert w vs

variable {G}

/-- **Theorem 4.6** (thm:alpha3), correctness of the fully assembled algorithm, conditional only
on the external hypothesis `IsCardinalityCertificate G cert` (Proposition 4.5, NS17,
Theorem 2.1). Let `G` be claw-free with arbitrary weights and let `vs` list its vertices. Then:

* if `α(G) ≤ 3`, the algorithm certifies it and returns a maximum-weight stable set;
* if `α(G) ≥ 4`, it returns the stable set `cert`, which has four vertices.

See also `thm4_6_mwssAlphaLeThree_eq_mwss` and `thm4_6_eq_stableFour` for the soundness of each
answer. -/
theorem thm4_6_mwssAlphaLeThree (hG : ClawFree G) {cert : Finset V}
    (hcert : IsCardinalityCertificate G cert) (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) :
    (alpha G ≤ 3 → ∃ S, mwssAlphaLeThree G cert w vs = .mwss S ∧ IsMWSS G w S) ∧
    (4 ≤ alpha G →
      mwssAlphaLeThree G cert w vs = .stableFour cert ∧ IsStable G cert ∧ cert.card = 4) :=
  thm4_6_alphaThree hcert hvs (isOptimalOfCardAnswer_of_maxSpec (lemma3_1_optPair_spec w hvs))
    (isOptimalOfCardAnswer_of_maxSpec (thm4_4_maxStableTriple hG w hvs))

/-- **Theorem 4.6** (thm:alpha3), soundness of the answer `mwss` of the assembled algorithm: it
certifies `α(G) ≤ 3`, and the returned set is a maximum-weight stable set. -/
theorem thm4_6_mwssAlphaLeThree_eq_mwss (hG : ClawFree G) {cert : Finset V}
    (hcert : IsCardinalityCertificate G cert) {w : V → R} {vs : List V} (hvs : ∀ v, v ∈ vs)
    {S : Finset V} (h : mwssAlphaLeThree G cert w vs = .mwss S) :
    alpha G ≤ 3 ∧ IsMWSS G w S :=
  thm4_6_eq_mwss hcert hvs (isOptimalOfCardAnswer_of_maxSpec (lemma3_1_optPair_spec w hvs))
    (isOptimalOfCardAnswer_of_maxSpec (thm4_4_maxStableTriple hG w hvs)) h

end MwssClawFree
