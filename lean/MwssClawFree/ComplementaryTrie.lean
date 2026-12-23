import MwssClawFree.Basic

/-!
# The complementary trie (Sections 4.1–4.3)

Formalization of Sections 4.1–4.3 of the paper (labels `sec:subproblem`, `sec:prefix`,
`sec:trie`): adjacency strings, Eq. (2) (`eq:disjoint`, from NS17), Lemma 4.1 (`lem:prefix`),
Algorithm 1 `ComplementaryTrie` (`alg:trie`), Lemma 4.2 (`lem:walk`) and the correctness part of
Proposition 4.1 (`prop:trie`). The running times, with the trie as a data structure, are proved in
`MwssClawFree.Cost.Trie`.

## Setting

`X Y Z : Finset V` are pairwise disjoint and `Z` is a clique of a claw-free graph `G`
(structure `XYZHyp`). Locality of the three sets is used in the paper only for the running time
and is not assumed. The orders used by the algorithm are explicit inputs:

* `zs : List V` is the indexing `z_1, …, z_ℓ` of `Z` by non-increasing weight
  (`IsWeightOrder w Z zs`: no repetitions, same elements as `Z`, sorted); ties are arbitrary,
  since the theorems hold for *every* such list;
* `ys : List V` is `Y` sorted by non-increasing weight (`IsWeightOrder w Y ys`);
* `xs : List V` enumerates `X` in an arbitrary order (`∀ v, v ∈ xs ↔ v ∈ X`).

Positions are 0-based in Lean: the paper's position `i ∈ {1, …, ℓ}` is the Lean index `i - 1`.

## Paper objects

* adjacency string `χ_v` : `adjString G zs v : List Bool`, with `true` = bit `1` = `v ∼ z_i`
  (the paper's convention);
* extendable pair, `k(x, y)` : `IsExtendable`, `kPos` (with `kPos_spec`, the paper's definition
  of `k(x,y)` as a minimum), `Y_i(x)` : `InYi`;
* Eq. (2) : `eq2_disjoint` (proved from claw-freeness);
* Lemma 4.1 : `lemma4_1_prefix`;
* Algorithm 1 : `CTrie.build` (lines `tr:root`–`tr:lists`), `trieWalk` (lines `tr:start`–`tr:stop`),
  `trieRecords` (lines `tr:R`–`tr:endwalks`), `complementaryTrie` (lines `tr:out`–`tr:end`);
* Lemma 4.2 : `lemma4_2_recorded`, `lemma4_2_heaviest`, `lemma4_2_walk`;
* Proposition 4.1 (correctness) : `prop4_1_trie`.

## What is modelled and what is abstracted

The trie is a finite map from nodes to lists, `CTrie V := List Bool → Option (List V)`: as in the
paper, a node is identified with the binary string labelling the path from the root to it; `T β`
is `some L` if `β` is a node with list `L`, and `none` if `β` is not a node. The `b`-child of `β`
is `β ++ [b]`, when it is a node. `CTrie.build` performs the insertions of lines `tr:root`–`tr:lists`
literally (add the missing prefixes of `χ_y`, append `y` to the list of every prefix of `χ_y`, for
`y` in the order of `ys`), and `CTrie.build_apply` proves that the result is the abstract trie of
the paper: the nodes are the root and the prefixes of the strings `χ_y`, and the list of a node
`β` is the sublist of `ys` of the vertices `y` with `β` a prefix of `χ_y`. What is abstracted is
only the pointer structure (children pointers, constant-time child access), which matters only
for the running time. The heaviest recorded triple `R` of lines `tr:R`, `tr:record` and `tr:best`
is `List.argmax` of the list of the recorded triples, in order of recording: `List.argmax` is by
definition the left fold that replaces the current triple only by a strictly heavier one.
The sorting of line `tr:sort` is the responsibility of the caller (the lists `zs`,
`ys` are inputs); `complementaryTrieFinset` is a wrapper that sorts the three finsets itself
(using a linear order on `V` to enumerate them).

## API (for Algorithm 2, `MaxStableTriple`)

* `complementaryTrie G w xs ys zs : Option (V × V × V)`, computable;
* `prop4_1_trie` : under `ClawFree G`, `XYZHyp G X Y Z`, `∀ v, v ∈ xs ↔ v ∈ X`,
  `IsWeightOrder w Y ys`, `IsWeightOrder w Z zs`, the result is `none` iff no `(X,Y,Z)`-triple
  exists, and `some (x, y, z)` implies `IsMaxXYZTriple G w X Y Z x y z`;
* `prop4_1_trie_eq_none_iff`, `prop4_1_trie_eq_some` : the two halves of `prop4_1_trie`;
* `complementaryTrieFinset G w X Y Z` (needs `[LinearOrder V]`) with `prop4_1_trieFinset`;
* `IsXYZTriple.wt_eq` : the weight of an `(X,Y,Z)`-triple is `w x + w y + w z`.

The 12-vertex example of SI Section S1.3 is checked in `MwssClawFree.ComplementaryTrieExample`.
-/

namespace MwssClawFree

open Finset

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ## Setting and adjacency strings (Section 4.1, `sec:subproblem`) -/

section Setting

variable [DecidableEq V]

/-- The hypotheses of Section 4 on `X`, `Y`, `Z` that are used for correctness: the three sets are
pairwise disjoint and `Z` is a clique (locality is used only for the running time and is not
assumed). -/
structure XYZHyp (X Y Z : Finset V) : Prop where
  disjoint_XY : Disjoint X Y
  disjoint_XZ : Disjoint X Z
  disjoint_YZ : Disjoint Y Z
  isClique_Z : G.IsClique (Z : Set V)

/-- An *`(X,Y,Z)`-triple* (Section 4): a stable triple `{x, y, z}` with `x ∈ X`, `y ∈ Y`,
`z ∈ Z`. -/
def IsXYZTriple (X Y Z : Finset V) (x y z : V) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ z ∈ Z ∧ IsStable G {x, y, z}

/-- An `(X,Y,Z)`-triple of maximum weight among all `(X,Y,Z)`-triples. -/
def IsMaxXYZTriple (w : V → R) (X Y Z : Finset V) (x y z : V) : Prop :=
  IsXYZTriple G X Y Z x y z ∧
    ∀ x' y' z', IsXYZTriple G X Y Z x' y' z' → wt w {x', y', z'} ≤ wt w {x, y, z}

omit [DecidableRel G.Adj] in
variable {G} in
theorem isStable_triple_iff {x y z : V} :
    IsStable G {x, y, z} ↔ ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z := by
  constructor
  · intro h
    exact ⟨h (by simp) (by simp), h (by simp) (by simp), h (by simp) (by simp)⟩
  · rintro ⟨h1, h2, h3⟩ a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | exact G.irrefl | assumption
        | exact fun h => h1 h.symm | exact fun h => h2 h.symm | exact fun h => h3 h.symm

end Setting

/-- `l` lists the finite set `S` by non-increasing weight: no repetitions, the elements of `S`,
and `w(l₀) ≥ w(l₁) ≥ ⋯` (ties in any order). This models the indexing `z_1, …, z_ℓ` of `Z` at
line `tr:sort` and the sorted `Y` of line `tr:sort`. -/
structure IsWeightOrder (w : V → R) (S : Finset V) (l : List V) : Prop where
  nodup : l.Nodup
  mem_iff : ∀ v, v ∈ l ↔ v ∈ S
  sorted : l.Pairwise fun a b => w b ≤ w a

/-- The **adjacency string** `χ_v` (Section 4.1, `sec:subproblem`) with respect to the indexing
`zs = [z_1, …, z_ℓ]` of `Z`: its bit at position `i` is `true` (the paper's bit `1`) iff
`v ∼ z_i`, and `false` (bit `0`) otherwise. -/
def adjString (zs : List V) (v : V) : List Bool := zs.map fun z => decide (G.Adj v z)

variable {G}

@[simp] theorem length_adjString (zs : List V) (v : V) :
    (adjString G zs v).length = zs.length := by simp [adjString]

theorem adjString_getElem? (zs : List V) (v : V) (i : ℕ) :
    (adjString G zs v)[i]? = zs[i]?.map fun z => decide (G.Adj v z) := by
  simp [adjString]

theorem adjString_getElem?_of_lt {zs : List V} (v : V) {i : ℕ} (h : i < zs.length) :
    (adjString G zs v)[i]? = some (decide (G.Adj v zs[i])) := by
  simp [adjString, List.getElem?_eq_getElem h]

variable (G)

/-- A pair `(x, y)` is **extendable** (Section 4.1) if `x ≁ y` and some vertex of `Z` (listed by
`zs`) is adjacent to neither `x` nor `y`. -/
def IsExtendable (zs : List V) (x y : V) : Prop :=
  ¬G.Adj x y ∧ ∃ z ∈ zs, ¬G.Adj x z ∧ ¬G.Adj y z

/-- The test "`z` is adjacent to neither `x` nor `y`", that is, `χ_x(i) = χ_y(i) = 0` for
`z = z_i`. -/
def commonNonNbr (x y z : V) : Bool := !decide (G.Adj x z) && !decide (G.Adj y z)

/-- The position `k(x, y)` (Section 4.1), 0-based: the first index `i` with
`χ_x(i) = χ_y(i) = 0`. It is meaningful for extendable pairs (see `kPos_spec`), and equals
`zs.length` otherwise. -/
def kPos (zs : List V) (x y : V) : ℕ := zs.findIdx (commonNonNbr G x y)

/-- `Y_i(x)` (Section 4.3): the vertices `y ∈ Y` such that `(x, y)` is extendable and
`k(x, y) = i`. -/
def InYi (Y : Finset V) (zs : List V) (x : V) (i : ℕ) (y : V) : Prop :=
  y ∈ Y ∧ IsExtendable G zs x y ∧ kPos G zs x y = i

variable {G}

@[simp] theorem commonNonNbr_eq_true {x y z : V} :
    commonNonNbr G x y z = true ↔ ¬G.Adj x z ∧ ¬G.Adj y z := by
  simp [commonNonNbr]

/-- `k(x,y)` is the paper's minimum: for an extendable pair, `kPos` is a position at which both
strings carry bit `0`, and no earlier position has this property. -/
theorem kPos_spec {zs : List V} {x y : V} (h : IsExtendable G zs x y) :
    ∃ hk : kPos G zs x y < zs.length,
      ¬G.Adj x (zs[kPos G zs x y]'hk) ∧ ¬G.Adj y (zs[kPos G zs x y]'hk) ∧
      (adjString G zs x)[kPos G zs x y]? = some false ∧
      (adjString G zs y)[kPos G zs x y]? = some false ∧
      ∀ j < kPos G zs x y,
        ¬((adjString G zs x)[j]? = some false ∧ (adjString G zs y)[j]? = some false) := by
  obtain ⟨-, z, hz, hxz, hyz⟩ := h
  have hk : kPos G zs x y < zs.length :=
    List.findIdx_lt_length_of_exists ⟨z, hz, by simp [hxz, hyz]⟩
  have hp : commonNonNbr G x y (zs[kPos G zs x y]'hk) = true := List.findIdx_getElem (w := hk)
  simp only [commonNonNbr_eq_true] at hp
  refine ⟨hk, hp.1, hp.2, ?_, ?_, ?_⟩
  · simp [adjString_getElem?_of_lt _ hk, hp.1]
  · simp [adjString_getElem?_of_lt _ hk, hp.2]
  · intro j hj
    have hjl : j < zs.length := lt_of_lt_of_le hj List.findIdx_le_length
    have hq := List.not_of_lt_findIdx hj
    simp only [commonNonNbr, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hq
    simp only [adjString_getElem?_of_lt _ hjl, Option.some.injEq,
      decide_eq_false_iff_not]
    tauto

/-! ## Eq. (2) (Section 4.2, `eq:disjoint`) -/

omit [DecidableRel G.Adj] in
/-- **Eq. (2)** (eq:disjoint, from NS17, proof of Lemma 3.1 (iii)), pointwise form: if `Z` is a
clique of a claw-free graph and `x ≠ y` are non-adjacent vertices outside `Z` with a common
non-neighbour `z̄ ∈ Z`, then no vertex of `Z` is adjacent to both `x` and `y`. The hypothesis
`x ≠ y` is implicit in the paper ("non-adjacent vertices"); it is necessary. -/
theorem eq2_not_adj_both (hG : ClawFree G) {Z : Set V} (hZ : G.IsClique Z) {x y zbar : V}
    (hx : x ∉ Z) (hy : y ∉ Z) (hxy : x ≠ y) (hnxy : ¬G.Adj x y) (hzbar : zbar ∈ Z)
    (hxz : ¬G.Adj x zbar) (hyz : ¬G.Adj y zbar) {z' : V} (hz' : z' ∈ Z) :
    ¬(G.Adj x z' ∧ G.Adj y z') := by
  rintro ⟨hxz', hyz'⟩
  have hne : z' ≠ zbar := by rintro rfl; exact hxz hxz'
  have hxzb : x ≠ zbar := by rintro rfl; exact hx hzbar
  have hyzb : y ≠ zbar := by rintro rfl; exact hy hzbar
  rcases hG hxz'.symm hyz'.symm (hZ hz' hzbar hne) hxy hxzb hyzb with h | h | h
  · exact hnxy h
  · exact hxz h
  · exact hyz h

/-- **Eq. (2)** (eq:disjoint, from NS17, proof of Lemma 3.1 (iii)): let `Z` be a clique of a
claw-free graph and let `x, y ∈ V \ Z` be distinct non-adjacent vertices with a common
non-neighbour `z̄ ∈ Z`. Then `N(x) ∩ N(y) ∩ Z = ∅`. Proved here from claw-freeness. -/
theorem eq2_disjoint [Fintype V] [DecidableEq V] (hG : ClawFree G) {Z : Finset V}
    (hZ : G.IsClique (Z : Set V)) {x y zbar : V} (hx : x ∉ Z) (hy : y ∉ Z) (hxy : x ≠ y)
    (hnxy : ¬G.Adj x y) (hzbar : zbar ∈ Z) (hxz : ¬G.Adj x zbar) (hyz : ¬G.Adj y zbar) :
    nbhd G x ∩ nbhd G y ∩ Z = ∅ := by
  refine Finset.eq_empty_of_forall_not_mem fun z' hz => ?_
  simp only [Finset.mem_inter, mem_nbhd] at hz
  obtain ⟨⟨hxz', hyz'⟩, hz'⟩ := hz
  exact eq2_not_adj_both hG hZ (by simpa using hx) (by simpa using hy) hxy hnxy
    (by simpa using hzbar) hxz hyz (by simpa using hz') ⟨hxz', hyz'⟩

/-! ## Lemma 4.1 (Section 4.2, `lem:prefix`) -/

/-- The strings `χ_x` and `χ_y` agree at position `i` for the first time: they agree at `i` and
differ at every earlier position. -/
def IsFirstAgreement (G : SimpleGraph V) [DecidableRel G.Adj] (zs : List V) (x y : V) (i : ℕ) :
    Prop :=
  i < zs.length ∧ (adjString G zs x)[i]? = (adjString G zs y)[i]? ∧
    ∀ j < i, (adjString G zs x)[j]? ≠ (adjString G zs y)[j]?

/-- Core of Lemma 4.1 (index-free form): in a claw-free graph, if `(x, y)` is extendable, then every
vertex of `Z` before position `k(x, y)` is adjacent to exactly one of `x` and `y`. -/
theorem adj_iff_of_mem_take_kPos (hG : ClawFree G) {zs : List V}
    (hZ : G.IsClique {z | z ∈ zs}) {x y : V} (hx : x ∉ zs) (hy : y ∉ zs) (hxy : x ≠ y)
    (he : IsExtendable G zs x y) {z : V} (hz : z ∈ zs.take (kPos G zs x y)) :
    G.Adj y z ↔ ¬G.Adj x z := by
  obtain ⟨hk, hxk, hyk, -⟩ := kPos_spec he
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hz
  have hq := List.not_of_lt_findIdx (lt_of_lt_of_le hj (Nat.min_le_left _ _))
  simp only [commonNonNbr, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hq
  have h2 := eq2_not_adj_both hG hZ hx hy hxy he.1 (List.getElem_mem hk) hxk hyk
    (List.getElem_mem (lt_of_lt_of_le hj (Nat.min_le_right _ _)))
  unfold kPos at h2
  tauto

omit [DecidableRel G.Adj] in
/-- The consequences of `XYZHyp` used by Lemmas 4.1 and 4.2: `Z` (listed by `zs`) is a clique, and
`x ∈ X`, `y ∈ Y` are distinct vertices outside `Z`. -/
theorem XYZHyp.facts [DecidableEq V] {X Y Z : Finset V} (hXYZ : XYZHyp G X Y Z) {zs : List V}
    (hzs : ∀ v, v ∈ zs ↔ v ∈ Z) {x y : V} (hx : x ∈ X) (hy : y ∈ Y) :
    G.IsClique {z | z ∈ zs} ∧ x ∉ zs ∧ y ∉ zs ∧ x ≠ y := by
  refine ⟨fun a ha b hb hab => hXYZ.isClique_Z ((hzs a).mp ha) ((hzs b).mp hb) hab,
    fun h => Finset.disjoint_left.mp hXYZ.disjoint_XZ hx ((hzs x).mp h),
    fun h => Finset.disjoint_left.mp hXYZ.disjoint_YZ hy ((hzs y).mp h), ?_⟩
  rintro rfl; exact Finset.disjoint_left.mp hXYZ.disjoint_XY hx hy

/-- **Lemma 4.1** (lem:prefix, prefix complementarity). Let `G` be claw-free, `X, Y, Z` pairwise
disjoint with `Z` a clique (listed by `zs`, in any order), and let `x ∈ X`, `y ∈ Y` be
non-adjacent. Then
1. `(x, y)` is extendable iff `χ_x` and `χ_y` agree at some position and the bit at the first such
   position `i` is `0`;
2. in this case `k(x, y) = i`;
3. if `(x, y)` is extendable, then `χ_y(j) ≠ χ_x(j)` for every position `j < k(x, y)`. -/
theorem lemma4_1_prefix [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {zs : List V} (hzs : ∀ v, v ∈ zs ↔ v ∈ Z) {x y : V} (hx : x ∈ X)
    (hy : y ∈ Y) (hnadj : ¬G.Adj x y) :
    (IsExtendable G zs x y ↔
        ∃ i, IsFirstAgreement G zs x y i ∧ (adjString G zs x)[i]? = some false) ∧
      (∀ i, IsFirstAgreement G zs x y i → (adjString G zs x)[i]? = some false →
        kPos G zs x y = i) ∧
      (IsExtendable G zs x y → ∀ j < kPos G zs x y,
        (adjString G zs y)[j]? ≠ (adjString G zs x)[j]?) := by
  obtain ⟨hZ, hxZ, hyZ, hxy⟩ := hXYZ.facts hzs hx hy
  -- Part 3 (the strings differ before `k(x,y)`).
  have part3 : IsExtendable G zs x y → ∀ j < kPos G zs x y,
      (adjString G zs y)[j]? ≠ (adjString G zs x)[j]? := by
    intro he j hj
    have hjl : j < zs.length := lt_of_lt_of_le hj List.findIdx_le_length
    have hmem : zs[j] ∈ zs.take (kPos G zs x y) :=
      List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
    have := adj_iff_of_mem_take_kPos hG hZ hxZ hyZ hxy he hmem
    simp only [adjString_getElem?_of_lt _ hjl, ne_eq,
      Option.some.injEq, decide_eq_decide]
    tauto
  -- Part 2 (a first agreement with bit `0` is at `k(x,y)`); this does not need claw-freeness.
  have part2 : ∀ i, IsFirstAgreement G zs x y i → (adjString G zs x)[i]? = some false →
      kPos G zs x y = i := by
    rintro i ⟨hi, hagree, hfirst⟩ h0
    have hy0 : (adjString G zs y)[i]? = some false := hagree ▸ h0
    simp only [adjString_getElem?_of_lt _ hi,
      Option.some.injEq, decide_eq_false_iff_not] at h0 hy0
    refine (List.findIdx_eq hi).mpr ⟨by simp [h0, hy0], fun j hj => ?_⟩
    have hjl : j < zs.length := by omega
    have := hfirst j hj
    simp only [adjString_getElem?_of_lt _ hjl, ne_eq,
      Option.some.injEq, decide_eq_decide] at this
    simp only [commonNonNbr, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    tauto
  refine ⟨⟨fun he => ?_, ?_⟩, part2, part3⟩
  · -- Extendable: `k(x,y)` is the first agreement, with bit `0`.
    obtain ⟨hk, -, -, hx0, hy0, -⟩ := kPos_spec he
    exact ⟨kPos G zs x y, ⟨hk, hx0.trans hy0.symm, fun j hj => (part3 he j hj).symm⟩, hx0⟩
  · rintro ⟨i, ⟨hi, hagree, hfirst⟩, h0⟩
    have hy0 : (adjString G zs y)[i]? = some false := hagree ▸ h0
    simp only [adjString_getElem?_of_lt _ hi,
      Option.some.injEq, decide_eq_false_iff_not] at h0 hy0
    exact ⟨hnadj, zs[i], List.getElem_mem hi, h0, hy0⟩

/-! ## The trie (Section 4.3, lines `tr:root`–`tr:lists`) -/

/-- The trie `𝓣` of Algorithm 1, at the level of the paper: nodes are identified with the binary
strings labelling the paths from the root, and `T β = some L` means that `β` is a node of `T`
whose list is `L`, while `T β = none` means that `β` is not a node. The `b`-child of a node `β`
is the string `β ++ [b]`, when it is a node. (The pointer structure, relevant only for the running
time, is abstracted.) -/
abbrev CTrie (V : Type*) := List Bool → Option (List V)

namespace CTrie

/-- Line `tr:root`: the trie whose only node is the root `[]`, with an empty list. -/
def root : CTrie V := fun γ => if γ = [] then some [] else none

/-- Make `β` a node, with an empty list, if it is not a node yet (first statement of the loop of
line `tr:insert`). -/
def addNode (T : CTrie V) (β : List Bool) : CTrie V :=
  fun γ => if γ = β then some ((T γ).getD []) else T γ

/-- Append `y` to the list of the node `β` (line `tr:lists`). -/
def appendAt (y : V) (T : CTrie V) (β : List Bool) : CTrie V :=
  fun γ => if γ = β then (T γ).map (· ++ [y]) else T γ

/-- One iteration of the loop of line `tr:insert`, for the vertex `y` with string `s = χ_y`: add
to the trie the prefixes of `s` that are not nodes, then append `y` to the list of every prefix
of `s`, from the root to a leaf (`List.inits s` lists the prefixes of `s` by increasing length). -/
def insert (T : CTrie V) (y : V) (s : List Bool) : CTrie V :=
  s.inits.foldl (appendAt y) (s.inits.foldl addNode T)

/-- Lines `tr:root`–`tr:lists`: insert the vertices of `ys` (in the order of the list, that is, by
non-increasing weight when `ys` is sorted), with strings `str y`. -/
def build (str : V → List Bool) (ys : List V) : CTrie V :=
  ys.foldl (fun T y => T.insert y (str y)) root

/-- The list of the node `γ` in the abstract trie of the paper: the vertices `y` of `ys`, in the
order of `ys`, such that `γ` is a prefix of `str y`. -/
def nodeList (str : V → List Bool) (ys : List V) (γ : List Bool) : List V :=
  ys.filter fun y => γ.isPrefixOf (str y)

theorem foldl_addNode_apply (l : List (List Bool)) (T : CTrie V) (γ : List Bool) :
    l.foldl addNode T γ = if γ ∈ l then some ((T γ).getD []) else T γ := by
  induction l generalizing T with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    by_cases hγa : γ = a
    · subst hγa; simp [addNode]
    · by_cases hγl : γ ∈ l <;> simp [addNode, hγa, hγl]

theorem foldl_appendAt_apply (y : V) {l : List (List Bool)} (hl : l.Nodup) (T : CTrie V)
    (γ : List Bool) :
    l.foldl (appendAt y) T γ = if γ ∈ l then (T γ).map (· ++ [y]) else T γ := by
  induction l generalizing T with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    by_cases hγa : γ = a
    · subst hγa; simp [appendAt, hl.1]
    · by_cases hγl : γ ∈ l <;> simp [appendAt, hγa, hγl]

theorem nodup_inits (s : List Bool) : s.inits.Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.inits_cons, List.nodup_cons]
    exact ⟨by simp, ih.map List.cons_injective⟩

theorem insert_apply (T : CTrie V) (y : V) (s γ : List Bool) :
    T.insert y s γ = if γ <+: s then some ((T γ).getD [] ++ [y]) else T γ := by
  unfold insert
  rw [foldl_appendAt_apply y (nodup_inits s), foldl_addNode_apply]
  by_cases h : γ <+: s <;> simp [List.mem_inits, h]

/-- **The trie of lines `tr:root`–`tr:lists`** is the abstract trie of the paper: its nodes are
the root and the prefixes of the strings `str y`, `y ∈ ys`, and the list of every node `γ` is
`nodeList str ys γ`, the vertices `y` with `γ` a prefix of `str y`, in insertion order. -/
theorem build_apply (str : V → List Bool) (ys : List V) (γ : List Bool) :
    build str ys γ =
      if γ = [] ∨ ∃ y ∈ ys, γ <+: str y then some (nodeList str ys γ) else none := by
  induction ys using List.reverseRecOn with
  | nil => by_cases h : γ = [] <;> simp [build, root, nodeList, h]
  | append_singleton ys y ih =>
    have hb : build str (ys ++ [y]) = (build str ys).insert y (str y) := by
      simp [build, List.foldl_append]
    have hget : (build str ys γ).getD [] = nodeList str ys γ := by
      rw [ih]
      split_ifs with h
      · rfl
      · push_neg at h
        symm
        simpa [nodeList, List.filter_eq_nil_iff, List.isPrefixOf_iff_prefix] using h.2
    rw [hb, insert_apply]
    by_cases hγ : γ <+: str y
    · rw [if_pos hγ, if_pos (Or.inr ⟨y, by simp, hγ⟩), hget]
      simp [nodeList, List.filter_append, List.isPrefixOf_iff_prefix.mpr hγ]
    · rw [if_neg hγ, ih]
      have hl : nodeList str (ys ++ [y]) γ = nodeList str ys γ := by
        simp [nodeList, List.filter_append, List.isPrefixOf_iff_prefix, hγ]
      have hc : (γ = [] ∨ ∃ y' ∈ ys ++ [y], γ <+: str y') ↔ (γ = [] ∨ ∃ y' ∈ ys, γ <+: str y') := by
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨y', hy' | rfl, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨y', hy', h⟩
          · exact absurd h hγ
        · rintro (h | ⟨y', hy', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨y', Or.inl hy', h⟩
      simp only [hl, hc]

/-- A non-root string `γ` is a node iff its list is nonempty, and then this list is
`nodeList str ys γ`. -/
theorem build_apply_of_ne_nil (str : V → List Bool) (ys : List V) {γ : List Bool}
    (hγ : γ ≠ []) :
    build str ys γ = if (nodeList str ys γ).isEmpty then none else some (nodeList str ys γ) := by
  rw [build_apply]
  by_cases h : (nodeList str ys γ).isEmpty
  · rw [if_pos h, if_neg]
    simp only [nodeList, List.isEmpty_iff, List.filter_eq_nil_iff, List.isPrefixOf_iff_prefix]
      at h
    rintro (h' | ⟨y, hy, h'⟩)
    · exact hγ h'
    · exact h y hy h'
  · rw [if_neg h, if_pos]
    simp only [nodeList, List.isEmpty_iff, List.filter_eq_nil_iff, List.isPrefixOf_iff_prefix,
      not_forall, not_not] at h
    obtain ⟨y, hy, h'⟩ := h
    exact Or.inr ⟨y, hy, h'⟩

end CTrie

/-! ## The walks (Section 4.3, lines `tr:R`–`tr:end`) -/

variable (G)

/-- The query of the walk of `x` at position `i` (lines `tr:query`–`tr:record`), when the walk is
at the node `β` and `z = z_i`. If `χ_x(i) = 0` and `β` has a `0`-child `ν = β ++ [false]`, the list
of `ν` is scanned in order, skipping the vertices adjacent to `x` (`List.find?` returns the first
vertex non-adjacent to `x`); if such a vertex `ŷ` is reached, the triple `{x, ŷ, z_i}` is
recorded, as the entry `(i, ŷ, z_i)`. -/
def trieQuery (T : CTrie V) (x : V) (i : ℕ) (β : List Bool) (z : V) : List (ℕ × V × V) :=
  if decide (G.Adj x z) = false then                    -- `χ_x(i) = 0` (tr:query)
    match T (β ++ [false]) with                         -- `β` has a `0`-child `ν` (tr:query)
    | some L =>
      match L.find? fun y => !decide (G.Adj x y) with   -- scan, skipping `N(x)` (tr:scan)
      | some yh => [(i, yh, z)]                         -- record `{x, ŷ, z_i}` (tr:record)
      | none => []
    | none => []
  else []

/-- The walk of `x` (lines `tr:start`–`tr:stop`), from position `i` at node `β`, over the remaining
vertices `z_i, z_{i+1}, …` of `Z`. At each position, the query precedes the move: the walk moves to
the main-path child `β ++ [!χ_x(i)]` (the child whose bit differs from `χ_x(i)`, line `tr:move`)
if it is a node (line `tr:test`), and stops otherwise (line `tr:stop`). The walk of `x` of
Algorithm 1 is `trieWalk G T x 0 [] zs` (line `tr:start`: `β` is the root). It returns the
recorded entries `(i, ŷ, z_i)`. -/
def trieWalk (T : CTrie V) (x : V) : ℕ → List Bool → List V → List (ℕ × V × V)
  | _, _, [] => []
  | i, β, z :: rest =>
    trieQuery G T x i β z ++                               -- query (tr:query–tr:record)
      match T (β ++ [!decide (G.Adj x z)]) with           -- main-path child? (tr:test)
      | some _ => trieWalk T x (i + 1) (β ++ [!decide (G.Adj x z)]) rest   -- move (tr:move)
      | none => []                                        -- stop (tr:stop)

/-- The triples `(x, ŷ, z_i)` recorded at line `tr:record` by the walks of all `x ∈ X`
(enumerated by `xs`), in order of recording. -/
def trieRecords (T : CTrie V) (xs zs : List V) : List (V × V × V) :=
  xs.flatMap fun x => (trieWalk G T x 0 [] zs).map fun r => (x, r.2.1, r.2.2)

/-- The weight `w(x) + w(y) + w(z)` of a triple `(x, y, z)`. -/
def tripleWt (w : V → R) (t : V × V × V) : R := w t.1 + w t.2.1 + w t.2.2

/-- **Algorithm 1** (alg:trie), `ComplementaryTrie(X, Y, Z)`, with the orders as inputs:
`zs` is `Z` indexed by non-increasing weight (line `tr:sort`), `ys` is `Y` sorted by
non-increasing weight (line `tr:sort`), and `xs` enumerates `X`. The strings are `adjString G zs`
(line `tr:strings`), the trie is `CTrie.build` (lines `tr:root`–`tr:lists`), the walks give
`trieRecords` (lines `tr:walk`–`tr:endwalks`), and the result `R` is the heaviest recorded
triple, kept by the left fold `List.argmax` (lines `tr:R`, `tr:record`): `none` (no
`(X,Y,Z)`-triple, line `tr:none`) if no triple is recorded, and the first recorded triple of
maximum weight otherwise (line `tr:best`). -/
def complementaryTrie (w : V → R) (xs ys zs : List V) : Option (V × V × V) :=
  (trieRecords G (CTrie.build (adjString G zs) ys) xs zs).argmax (tripleWt w)

/-! ### Correctness of the walks -/

/-- The string `π_j` of the proof of Lemma 4.2: the string of length `j` whose bits are opposite to
those of `χ_x`. -/
def mainPath (zs : List V) (x : V) (j : ℕ) : List Bool :=
  (zs.take j).map fun z => !decide (G.Adj x z)

/-- The list of the `0`-child `π_j ++ [0]` of `π_j` (empty if it is not a node). -/
def queryList (zs ys : List V) (x : V) (j : ℕ) : List V :=
  CTrie.nodeList (adjString G zs) ys (mainPath G zs x j ++ [false])

variable {G}

@[simp] theorem mainPath_zero (zs : List V) (x : V) : mainPath G zs x 0 = [] := by
  simp [mainPath]

theorem mainPath_succ {zs : List V} (x : V) {i : ℕ} (h : i < zs.length) :
    mainPath G zs x (i + 1) = mainPath G zs x i ++ [!decide (G.Adj x zs[i])] := by
  rw [mainPath, mainPath, ← List.take_concat_get' zs i h, List.map_append]
  rfl

theorem mainPath_prefix {zs : List V} (x : V) {i j : ℕ} (h : i ≤ j) :
    mainPath G zs x i <+: mainPath G zs x j :=
  (List.take_prefix_take_left h).map _

/-- The query at position `i` records `(j, ŷ, z')` iff `j = i`, `z' = z_i`, `χ_x(i) = 0`, and
`ŷ` is the first vertex non-adjacent to `x` in the list of the `0`-child of the current node. -/
theorem mem_trieQuery_iff (str : V → List Bool) (ys : List V) (x : V) (i : ℕ) (β : List Bool)
    (z : V) (j : ℕ) (yh z' : V) :
    (j, yh, z') ∈ trieQuery G (CTrie.build str ys) x i β z ↔
      j = i ∧ z' = z ∧ ¬G.Adj x z ∧
        (CTrie.nodeList str ys (β ++ [false])).find? (fun y => !decide (G.Adj x y)) = some yh := by
  unfold trieQuery
  by_cases hb : G.Adj x z
  · simp [hb]
  · simp only [hb, decide_false, if_true, not_false_eq_true, true_and]
    rw [CTrie.build_apply_of_ne_nil str ys (by simp)]
    by_cases he : (CTrie.nodeList str ys (β ++ [false])).isEmpty
    · rw [List.isEmpty_iff] at he
      simp [he]
    · simp only [he, Bool.false_eq_true, if_false]
      cases hf : (CTrie.nodeList str ys (β ++ [false])).find? (fun y => !decide (G.Adj x y)) with
      | none => simp
      | some a =>
        simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq]
        tauto

/-- Characterization of the entries recorded by a walk: started at position `i` at node `π_i`,
the walk records `(j, ŷ, z)` iff `i ≤ j`, `z = z_j`, `χ_x(j) = 0`, and `ŷ` is the first vertex
non-adjacent to `x` in the list of the `0`-child of `π_j`. In particular, a stop never loses a
record: if the list of the `0`-child of `π_j` is nonempty, then all the main-path nodes
`π_{i+1}, …, π_j` exist. -/
theorem mem_trieWalk_iff {zs ys : List V} {x : V} (rest : List V) :
    ∀ (i : ℕ), rest = zs.drop i → ∀ (j : ℕ) (yh z : V),
      (j, yh, z) ∈ trieWalk G (CTrie.build (adjString G zs) ys) x i (mainPath G zs x i) rest ↔
        i ≤ j ∧ zs[j]? = some z ∧ ¬G.Adj x z ∧
          (queryList G zs ys x j).find? (fun y => !decide (G.Adj x y)) = some yh := by
  induction rest with
  | nil =>
    intro i hi j yh z
    simp only [trieWalk, List.not_mem_nil, false_iff, not_and]
    intro hij hz
    have h1 : zs.length ≤ i := List.drop_eq_nil_iff.mp hi.symm
    have h2 : j < zs.length := (List.getElem?_eq_some_iff.mp hz).1
    omega
  | cons z0 rest ih =>
    intro i hi j yh z
    have hil : i < zs.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (not_lt.mp h)] at hi
      exact List.cons_ne_nil _ _ hi
    rw [List.drop_eq_getElem_cons hil, List.cons.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    rw [trieWalk, ← mainPath_succ x hil, List.mem_append, mem_trieQuery_iff]
    constructor
    · rintro (⟨hji, hz, hx, hf⟩ | hrest)
      · subst hji hz
        exact ⟨le_rfl, List.getElem?_eq_getElem hil, hx, hf⟩
      · cases hT : CTrie.build (adjString G zs) ys (mainPath G zs x (j := i + 1)) with
        | none => rw [hT] at hrest; simp at hrest
        | some L =>
          rw [hT] at hrest
          have := (ih (i + 1) rfl j yh z).mp hrest
          exact ⟨by omega, this.2⟩
    · rintro ⟨hij, hz, hx, hf⟩
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · left
        rw [List.getElem?_eq_getElem hil, Option.some.injEq] at hz
        subst hz
        exact ⟨rfl, rfl, hx, hf⟩
      · right
        have hmem := List.mem_of_find?_eq_some hf
        simp only [queryList, CTrie.nodeList, List.mem_filter, List.isPrefixOf_iff_prefix] at hmem
        have hpre : mainPath G zs x (i + 1) <+: adjString G zs yh :=
          ((mainPath_prefix x hlt).trans (List.prefix_append _ _)).trans hmem.2
        rw [CTrie.build_apply, if_pos (Or.inr ⟨yh, hmem.1, hpre⟩)]
        exact (ih (i + 1) rfl j yh z).mpr ⟨hlt, hz, hx, hf⟩

/-- The `0`-child of `π_j` is a prefix of `χ_y` iff every vertex `z_{j'}`, `j' < j`, is adjacent
to exactly one of `x` and `y` (that is, `χ_y(j') ≠ χ_x(j')`), and `y ≁ z_j`. -/
theorem prefix_query_iff {zs : List V} {x y : V} {j : ℕ} (hj : j < zs.length) :
    (mainPath G zs x j ++ [false]) <+: adjString G zs y ↔
      (∀ z ∈ zs.take j, (G.Adj y z ↔ ¬G.Adj x z)) ∧ ¬G.Adj y zs[j] := by
  rw [List.prefix_iff_eq_take]
  have hlen : (mainPath G zs x j ++ [false]).length = j + 1 := by
    simp [mainPath]; omega
  have htake : (adjString G zs y).take (j + 1) =
      (zs.take j).map (fun z => decide (G.Adj y z)) ++ [decide (G.Adj y zs[j])] := by
    simp [adjString, List.take_succ, List.getElem?_eq_getElem hj]
  rw [hlen, htake, mainPath]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [List.map_inj_left] at h1
    refine ⟨fun z hz => ?_, ?_⟩
    · have := h1 z hz
      by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp_all
    · simpa using h2
  · rintro ⟨h1, h2⟩
    congr 1
    · rw [List.map_inj_left]
      intro z hz
      have := h1 z hz
      by_cases hx : G.Adj x z <;> simp_all
    · simp [h2]

/-- A vertex `y` non-adjacent to `x` whose string has the `0`-child of `π_i` as a prefix, where
`χ_x(i) = 0`, forms an extendable pair with `x`, with `k(x, y) = i`. This does not use
claw-freeness. -/
theorem extendable_kPos_of_prefix {zs : List V} {x y : V} {i : ℕ} (hil : i < zs.length)
    (hxy : ¬G.Adj x y) (hxi : ¬G.Adj x zs[i])
    (hpre : (mainPath G zs x i ++ [false]) <+: adjString G zs y) :
    IsExtendable G zs x y ∧ kPos G zs x y = i := by
  rw [prefix_query_iff hil] at hpre
  refine ⟨⟨hxy, zs[i], List.getElem_mem hil, hxi, hpre.2⟩, ?_⟩
  refine (List.findIdx_eq hil).mpr ⟨by simp [hxi, hpre.2], fun j hj => ?_⟩
  have hmem : zs[j] ∈ zs.take i := List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  have := hpre.1 _ hmem
  simp only [commonNonNbr, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
  tauto

/-- In a claw-free graph, every vertex of `Y_i(x)` belongs to the list of the `0`-child of `π_i`
(this is where Lemma 4.1 is used). -/
theorem mem_queryList_of_inYi [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {ys zs : List V} (hys : ∀ v, v ∈ ys ↔ v ∈ Y)
    (hzs : ∀ v, v ∈ zs ↔ v ∈ Z) {x y : V} (hx : x ∈ X) {i : ℕ} (hy : InYi G Y zs x i y) :
    y ∈ queryList G zs ys x i ∧ ¬G.Adj x y := by
  obtain ⟨hyY, he, rfl⟩ := hy
  obtain ⟨hZ, hxZ, hyZ, hxy⟩ := hXYZ.facts hzs hx hyY
  obtain ⟨hk, -, hyk, -⟩ := kPos_spec he
  refine ⟨?_, he.1⟩
  simp only [queryList, CTrie.nodeList, List.mem_filter, List.isPrefixOf_iff_prefix]
  exact ⟨(hys y).mpr hyY, (prefix_query_iff hk).mpr
    ⟨fun z hz => adj_iff_of_mem_take_kPos hG hZ hxZ hyZ hxy he hz, hyk⟩⟩

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- In a list sorted by non-increasing weight, `List.find?` returns a heaviest element satisfying
the predicate. -/
theorem find?_heaviest {w : V → R} {p : V → Bool} :
    ∀ {l : List V} {a b : V}, l.Pairwise (fun a b => w b ≤ w a) → l.find? p = some a →
      b ∈ l → p b = true → w b ≤ w a
  | [], _, _, _, hf, _, _ => by simp at hf
  | c :: l, a, b, hs, hf, hb, hpb => by
    rw [List.pairwise_cons] at hs
    rw [List.find?_cons] at hf
    cases hpc : p c
    · rw [hpc] at hf
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [hpc] at hpb; exact absurd hpb Bool.false_ne_true
      · exact find?_heaviest hs.2 hf hb hpb
    · rw [hpc, Option.some.injEq] at hf
      subst hf
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      · exact hs.1 b hb

/-! ### Lemma 4.2 (`lem:walk`) -/

/-- **Lemma 4.2** (lem:walk), first part: every vertex `ŷ` recorded by the query of the walk of `x`
at position `i` belongs to `Y_i(x)` (and the recorded vertex of `Z` is `z_i`). This part does not
use claw-freeness, nor the orders. -/
theorem lemma4_2_recorded {Y : Finset V} {ys zs : List V} (hys : ∀ v ∈ ys, v ∈ Y) {x yh z : V}
    {i : ℕ} (h : (i, yh, z) ∈ trieWalk G (CTrie.build (adjString G zs) ys) x 0 [] zs) :
    InYi G Y zs x i yh ∧ zs[i]? = some z := by
  rw [← mainPath_zero (G := G) zs x] at h
  obtain ⟨-, hz, -, hf⟩ := (mem_trieWalk_iff (G := G) (zs := zs) (ys := ys) (x := x) zs 0 (by simp) i yh z).mp h
  obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.mp hz
  have hmem := List.mem_of_find?_eq_some hf
  have hpx := List.find?_some hf
  simp only [queryList, CTrie.nodeList, List.mem_filter, List.isPrefixOf_iff_prefix] at hmem
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpx
  have hxi : ¬G.Adj x zs[i] := by
    have := (mem_trieWalk_iff (G := G) (zs := zs) (ys := ys) (x := x) zs 0 (by simp) i yh zs[i]).mp h
    exact this.2.2.1
  obtain ⟨he, hk⟩ := extendable_kPos_of_prefix hil hpx hxi hmem.2
  exact ⟨⟨hys yh hmem.1, he, hk⟩, hz⟩

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- **Lemma 4.2** (lem:walk), second part: if `Y_i(x) ≠ ∅`, then the walk of `x` performs a query
at position `i` that records a vertex, and every vertex recorded at position `i` is a heaviest
vertex of `Y_i(x)`. Only membership of `zs` in `Z` is used, not its order. -/
theorem lemma4_2_heaviest [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {w : V → R} {ys zs : List V} (hys : IsWeightOrder w Y ys)
    (hzs : ∀ v, v ∈ zs ↔ v ∈ Z) {x : V} (hx : x ∈ X) {i : ℕ} (hne : ∃ y, InYi G Y zs x i y) :
    (∃ yh z, (i, yh, z) ∈ trieWalk G (CTrie.build (adjString G zs) ys) x 0 [] zs) ∧
      ∀ yh z, (i, yh, z) ∈ trieWalk G (CTrie.build (adjString G zs) ys) x 0 [] zs →
        ∀ y, InYi G Y zs x i y → w y ≤ w yh := by
  have hwalk := mem_trieWalk_iff (G := G) (zs := zs) (ys := ys) (x := x) zs 0 (by simp)
  rw [mainPath_zero] at hwalk
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyq, hxy⟩ := mem_queryList_of_inYi hG hXYZ hys.mem_iff hzs hx hy
  obtain ⟨hyY, he, rfl⟩ := hy
  obtain ⟨hk, hxk, -, -⟩ := kPos_spec he
  refine ⟨?_, fun yh z hrec y' hy' => ?_⟩
  · cases hf : (queryList G zs ys x (kPos G zs x y)).find? (fun y => !decide (G.Adj x y)) with
    | none =>
      exact absurd (List.find?_eq_none.mp hf y hyq) (by simpa using hxy)
    | some yh =>
      exact ⟨yh, _, (hwalk _ yh _).mpr ⟨Nat.zero_le _, List.getElem?_eq_getElem hk, hxk, hf⟩⟩
  · obtain ⟨-, -, -, hf⟩ := (hwalk _ yh z).mp hrec
    obtain ⟨hy'q, hxy'⟩ := mem_queryList_of_inYi hG hXYZ hys.mem_iff hzs hx hy'
    exact find?_heaviest (hys.sorted.filter _) hf hy'q (by simpa using hxy')

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- **Lemma 4.2** (lem:walk): let `G` be claw-free, `x ∈ X` and `i` a position. Every vertex recorded
by the query of the walk of `x` at position `i` belongs to `Y_i(x)`. Moreover, if
`Y_i(x) ≠ ∅`, then the walk of `x` performs a query at position `i`, this query records a vertex,
and the recorded vertex is a heaviest vertex of `Y_i(x)`. -/
theorem lemma4_2_walk [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {w : V → R} {ys zs : List V} (hys : IsWeightOrder w Y ys)
    (hzs : ∀ v, v ∈ zs ↔ v ∈ Z) {x : V} (hx : x ∈ X) (i : ℕ) :
    (∀ yh z, (i, yh, z) ∈ trieWalk G (CTrie.build (adjString G zs) ys) x 0 [] zs →
        InYi G Y zs x i yh ∧ zs[i]? = some z) ∧
      ((∃ y, InYi G Y zs x i y) →
        (∃ yh z, (i, yh, z) ∈ trieWalk G (CTrie.build (adjString G zs) ys) x 0 [] zs) ∧
          ∀ yh z, (i, yh, z) ∈ trieWalk G (CTrie.build (adjString G zs) ys) x 0 [] zs →
            InYi G Y zs x i yh ∧ ∀ y, InYi G Y zs x i y → w y ≤ w yh) :=
  ⟨fun _ _ h => lemma4_2_recorded (fun v hv => (hys.mem_iff v).mp hv) h,
    fun hne => ⟨(lemma4_2_heaviest hG hXYZ hys hzs hx hne).1, fun yh z h =>
      ⟨(lemma4_2_recorded (fun v hv => (hys.mem_iff v).mp hv) h).1,
        (lemma4_2_heaviest hG hXYZ hys hzs hx hne).2 yh z h⟩⟩⟩

/-! ## Proposition 4.1 (`prop:trie`), correctness -/

omit [DecidableRel G.Adj] in
/-- The three vertices of an `(X,Y,Z)`-triple are distinct. -/
theorem IsXYZTriple.ne [DecidableEq V] {X Y Z : Finset V} (hXYZ : XYZHyp G X Y Z) {x y z : V}
    (h : IsXYZTriple G X Y Z x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨hx, hy, hz, -⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact Finset.disjoint_left.mp hXYZ.disjoint_XY hx hy
  · exact Finset.disjoint_left.mp hXYZ.disjoint_XZ hx hz
  · exact Finset.disjoint_left.mp hXYZ.disjoint_YZ hy hz

omit [DecidableRel G.Adj] [LinearOrder R] [IsOrderedAddMonoid R] in
/-- The weight of an `(X,Y,Z)`-triple `{x, y, z}` is `w(x) + w(y) + w(z)`. -/
theorem IsXYZTriple.wt_eq [DecidableEq V] {X Y Z : Finset V} (hXYZ : XYZHyp G X Y Z)
    {x y z : V} (h : IsXYZTriple G X Y Z x y z) (w : V → R) :
    wt w {x, y, z} = tripleWt w (x, y, z) := by
  obtain ⟨hxy, hxz, hyz⟩ := h.ne hXYZ
  unfold wt tripleWt
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton, add_assoc]

/-- Validity part of the proof of Proposition 4.1: every recorded triple is an `(X,Y,Z)`-triple.
This uses neither claw-freeness nor the orders (only that the lists enumerate subsets of
`X`, `Y`, `Z`). -/
theorem trieRecords_valid [DecidableEq V] {X Y Z : Finset V} {xs ys zs : List V}
    (hxs : ∀ v ∈ xs, v ∈ X) (hys : ∀ v ∈ ys, v ∈ Y) (hzs : ∀ v ∈ zs, v ∈ Z) {t : V × V × V}
    (ht : t ∈ trieRecords G (CTrie.build (adjString G zs) ys) xs zs) :
    IsXYZTriple G X Y Z t.1 t.2.1 t.2.2 := by
  simp only [trieRecords, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨x, hx, ⟨i, yh, z⟩, hr, rfl⟩ := ht
  obtain ⟨⟨hyY, he, rfl⟩, hz⟩ := lemma4_2_recorded hys hr
  obtain ⟨hk, hxk, hyk, -⟩ := kPos_spec he
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hz
  subst hz
  exact ⟨hxs x hx, hyY, hzs _ (List.getElem_mem hk),
    isStable_triple_iff.mpr ⟨he.1, hxk, hyk⟩⟩

/-- Optimality part of the proof of Proposition 4.1: for every `(X,Y,Z)`-triple `(x, y, z)` some
recorded triple weighs at least as much. -/
theorem trieRecords_complete [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {w : V → R} {xs ys zs : List V} (hxs : ∀ v, v ∈ xs ↔ v ∈ X)
    (hys : IsWeightOrder w Y ys) (hzs : IsWeightOrder w Z zs) {x y z : V}
    (h : IsXYZTriple G X Y Z x y z) :
    ∃ t ∈ trieRecords G (CTrie.build (adjString G zs) ys) xs zs,
      tripleWt w (x, y, z) ≤ tripleWt w t := by
  obtain ⟨hx, hy, hz, hst⟩ := h
  obtain ⟨hxy, hxz, hyz⟩ := isStable_triple_iff.mp hst
  have hzl : z ∈ zs := (hzs.mem_iff z).mpr hz
  have he : IsExtendable G zs x y := ⟨hxy, z, hzl, hxz, hyz⟩
  obtain ⟨hk, -, -, -⟩ := kPos_spec he
  -- `w(z_k) ≥ w(z)`, by the definition of `k` and the ordering of `Z`.
  have hwz : w z ≤ w (zs[kPos G zs x y]'hk) := by
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hzl
    have hkp : kPos G zs x y ≤ p := by
      by_contra hlt
      have := List.not_of_lt_findIdx (lt_of_not_le hlt)
      simp [commonNonNbr, hxz, hyz] at this
    rcases Nat.eq_or_lt_of_le hkp with heq | hlt
    · simp only [heq, le_refl]
    · exact List.pairwise_iff_getElem.mp hzs.sorted _ _ hk hp hlt
  -- `y ∈ Y_k(x)`, so the walk of `x` records at position `k` a vertex at least as heavy as `y`.
  have hyk : InYi G Y zs x (kPos G zs x y) y := ⟨hy, he, rfl⟩
  obtain ⟨⟨yh, z', hrec⟩, hheavy⟩ := lemma4_2_heaviest hG hXYZ hys
    (fun v => hzs.mem_iff v) hx ⟨y, hyk⟩
  have hz' := (lemma4_2_recorded (fun v hv => (hys.mem_iff v).mp hv) hrec).2
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hz'
  refine ⟨(x, yh, z'), ?_, ?_⟩
  · simp only [trieRecords, List.mem_flatMap, List.mem_map]
    exact ⟨x, (hxs x).mpr hx, _, hrec, rfl⟩
  · unfold tripleWt
    rw [← hz']
    exact add_le_add (add_le_add le_rfl (hheavy yh z' hrec y hyk)) hwz

/-- **Proposition 4.1** (prop:trie), first half: `ComplementaryTrie` reports that no
`(X,Y,Z)`-triple exists (returns `none`) iff no `(X,Y,Z)`-triple exists. -/
theorem prop4_1_trie_eq_none_iff [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {w : V → R} {xs ys zs : List V} (hxs : ∀ v, v ∈ xs ↔ v ∈ X)
    (hys : IsWeightOrder w Y ys) (hzs : IsWeightOrder w Z zs) :
    complementaryTrie G w xs ys zs = none ↔ ¬∃ x y z, IsXYZTriple G X Y Z x y z := by
  unfold complementaryTrie
  rw [List.argmax_eq_none]
  constructor
  · rintro hnil ⟨x, y, z, h⟩
    obtain ⟨t, ht, -⟩ := trieRecords_complete hG hXYZ hxs hys hzs h
    rw [hnil] at ht
    exact List.not_mem_nil ht
  · intro hno
    by_contra hne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    exact hno ⟨_, _, _, trieRecords_valid (fun v hv => (hxs v).mp hv)
      (fun v hv => (hys.mem_iff v).mp hv) (fun v hv => (hzs.mem_iff v).mp hv) ht⟩

/-- **Proposition 4.1** (prop:trie), second half: if `ComplementaryTrie` returns `(x, y, z)`, then
`{x, y, z}` is an `(X,Y,Z)`-triple of maximum weight. -/
theorem prop4_1_trie_eq_some [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {w : V → R} {xs ys zs : List V} (hxs : ∀ v, v ∈ xs ↔ v ∈ X)
    (hys : IsWeightOrder w Y ys) (hzs : IsWeightOrder w Z zs) {x y z : V}
    (h : complementaryTrie G w xs ys zs = some (x, y, z)) :
    IsMaxXYZTriple G w X Y Z x y z := by
  have hmem := List.argmax_mem h
  have hv := trieRecords_valid (fun v hv => (hxs v).mp hv)
    (fun v hv => (hys.mem_iff v).mp hv) (fun v hv => (hzs.mem_iff v).mp hv) hmem
  refine ⟨hv, fun x' y' z' h' => ?_⟩
  obtain ⟨t, ht, hle⟩ := trieRecords_complete hG hXYZ hxs hys hzs h'
  rw [h'.wt_eq hXYZ, hv.wt_eq hXYZ]
  exact hle.trans (List.le_of_mem_argmax ht h)

/-- **Proposition 4.1** (prop:trie), correctness. Let `G` be claw-free and let `X`, `Y`, `Z` be
pairwise disjoint sets of vertices with `Z` a clique (locality is not needed for correctness).
For every enumeration `xs` of `X` and every ordering `ys` of `Y` and `zs` of `Z` by non-increasing
weight (ties broken arbitrarily), Algorithm 1 returns `none` iff no `(X,Y,Z)`-triple exists, and
otherwise returns an `(X,Y,Z)`-triple of maximum weight. -/
theorem prop4_1_trie [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) {w : V → R} {xs ys zs : List V} (hxs : ∀ v, v ∈ xs ↔ v ∈ X)
    (hys : IsWeightOrder w Y ys) (hzs : IsWeightOrder w Z zs) :
    (complementaryTrie G w xs ys zs = none ↔ ¬∃ x y z, IsXYZTriple G X Y Z x y z) ∧
      ∀ x y z, complementaryTrie G w xs ys zs = some (x, y, z) →
        IsMaxXYZTriple G w X Y Z x y z :=
  ⟨prop4_1_trie_eq_none_iff hG hXYZ hxs hys hzs,
    fun _ _ _ h => prop4_1_trie_eq_some hG hXYZ hxs hys hzs h⟩

/-! ## A wrapper that sorts the three sets (line `tr:sort`) -/

section Sorting

variable [LinearOrder V]

variable (G) in
/-- `S` sorted by non-increasing weight (a stable merge sort of `S` listed increasingly for the
linear order of `V`; this fixes the tie-breaking, but any tie-breaking is covered by
`prop4_1_trie`). -/
def sortByWeight (w : V → R) (S : Finset V) : List V :=
  (S.sort (· ≤ ·)).mergeSort fun a b => decide (w b ≤ w a)

omit [DecidableRel G.Adj] [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem isWeightOrder_sortByWeight (w : V → R) (S : Finset V) :
    IsWeightOrder w S (sortByWeight w S) := by
  have hp := List.mergeSort_perm (S.sort (· ≤ ·)) fun a b => decide (w b ≤ w a)
  refine ⟨hp.nodup_iff.mpr (Finset.sort_nodup _ _), fun v => ?_, ?_⟩
  · rw [sortByWeight, hp.mem_iff, Finset.mem_sort]
  · have := List.sorted_mergeSort (le := fun a b => decide (w b ≤ w a))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hbc.trans hab)
      (fun a b => by simpa using le_total (w b) (w a)) (S.sort (· ≤ ·))
    simpa using this

variable (G) in
/-- Algorithm 1 on finsets: line `tr:sort` are performed by `sortByWeight`, and
`X` is enumerated increasingly for the linear order of `V`. -/
def complementaryTrieFinset (w : V → R) (X Y Z : Finset V) : Option (V × V × V) :=
  complementaryTrie G w (X.sort (· ≤ ·)) (sortByWeight w Y) (sortByWeight w Z)

/-- **Proposition 4.1** (prop:trie), correctness, for `complementaryTrieFinset`. -/
theorem prop4_1_trieFinset [DecidableEq V] (hG : ClawFree G) {X Y Z : Finset V}
    (hXYZ : XYZHyp G X Y Z) (w : V → R) :
    (complementaryTrieFinset G w X Y Z = none ↔ ¬∃ x y z, IsXYZTriple G X Y Z x y z) ∧
      ∀ x y z, complementaryTrieFinset G w X Y Z = some (x, y, z) →
        IsMaxXYZTriple G w X Y Z x y z :=
  prop4_1_trie hG hXYZ (fun _ => Finset.mem_sort _) (isWeightOrder_sortByWeight w Y)
    (isWeightOrder_sortByWeight w Z)

end Sorting

end MwssClawFree
