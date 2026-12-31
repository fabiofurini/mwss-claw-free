import MwssClawFree.Cost.PairAndCandidates
import MwssClawFree.Cost.Trie

/-!
# Running time of Algorithm 2 (`MaxStableTriple`) and of Theorem 4.4

This file covers the running-time claims of the following parts of the paper, for the verified
functions of `MwssClawFree.MaxStableTriple`, in the cost model of `MwssClawFree.Cost.Model`:

* Lines `mt:c4`–`mt:endstep2` of **Algorithm 2** (the candidate `C_4`): `cand4TrieM` runs the
  preparation `c4PrepM` (`W_T(s,t)`, `â`, `F_T(s)`, sorted `F_T(t)`, sorted `Z_1`, `Z_2`), the
  list `U = W_T(s,t) ++ F_T(s) ++ F_T(t)`, the local adjacency matrix of `G[U]` (realizing the constant-time adjacency tests of Section 2.1,
  `localMatrixM`), the two calls `ComplementaryTrie(W_T(s,t), F_T(t), Z_j)` of line `mt:calls`
  (Algorithm 1 in `TimeM`, `complementaryTrieM`), the sets of the returned triples and the heavier
  one. `ret_cand4TrieM`: its value is exactly `cand4Trie G w I.vs s t`; `time_cand4TrieM_le`: on a
  claw-free graph it performs at most `800 (n + m + 1)` steps, for any `s, t`.
  The edge term of Proposition 4.3 is bounded by `e(W_T(s,t), F_T(t)) ≤ m`
  (`length_flatMap_filter_adj_le` converts the list count of `time_complementaryTrieM` into the
  number of adjacent pairs, since the lists are duplicate-free, and `c4_edges_W_Ft_le` bounds it),
  and `(|W| + |F_T(t)|)(|Z_j| + 1) ≤ |U| (|U| + 1) ≤ 16m + n` by Lemma 2.1 (`c4_union_length_sq_le`).
* **Algorithm 2** and **Theorem 4.4** (thm:maxtriple): `maxStableTripleM` (Lemma 3.1, the four
  candidates and Step 3). `ret_maxStableTripleM`: its value is exactly `maxStableTriple G w I.vs`;
  `time_maxStableTripleM_le`: at most `1050 (n + m + 1)` steps on a claw-free graph;
  `thm4_4_maxStableTripleM`: correctness (via `thm4_4_maxStableTriple`) and running time together.

## Modelling choices

* All the conventions of `MwssClawFree.Cost.PairAndCandidates` and `MwssClawFree.Cost.Trie` apply
  (mark arrays, local adjacency matrix, one step per primitive operation).
* The weight `w(C)` of a candidate `C` (a set of at most three vertices) is computed by `wtM`: one
  scan of the elements of `C` (its underlying multiset, i.e. the list of its elements in the RAM),
  one read of the weight array and one addition per element, `2 |C| ≤ 6` steps
  (`time_wtM`). It is written as a fold `Multiset.foldr` in `TimeM`; the fold is well defined on
  the multiset because the iteration is left-commutative (same value up to the commutativity of
  the addition of weights, same number of steps), so the order of the elements is irrelevant.
  `time_bestOfM_le_of_mem` bounds the scan of the candidates using `|C| ≤ 3` for every candidate
  that occurs (`card_le_three_of_cand1`, …, `card_le_three_of_maxStableTriple`).
* The two list concatenations building `U` are charged one step per copied cell (`tappend`);
  building the set of a returned triple is charged `3` steps.
* Each candidate procedure (`cand1M`, `cand2M`, `cand3M`, `cand4TrieM`) recomputes the mark arrays
  of `N(s)`, `N(t)` it needs (`O(n)` each), instead of sharing them as in the proof of
  Theorem 4.4; this only changes the constant.
* All the bounds of the candidates hold for any vertices `s, t`; claw-freeness is used only
  through Lemma 2.1 (locality) and Lemma 3.1.
-/

namespace MwssClawFree

open Finset TimeM

namespace Cost

/-! ## Generic facts -/

section Generic

variable {α : Type} {R : Type} [LinearOrder R]

/-- `targmax` costs at most `(2c + 1)` steps per entry when the objective costs at most `c` on a
set `P` containing the entries and the initial candidate. -/
theorem time_targmax_le_of_mem (f : α → TimeM R) (c : ℕ) (P : α → Prop)
    (hf : ∀ x, P x → (f x).time ≤ c) :
    ∀ (acc : Option α), (∀ a, acc = some a → P a) → ∀ (l : List α), (∀ x ∈ l, P x) →
      (targmax f acc l).time ≤ (2 * c + 1) * l.length := by
  intro acc hacc l hl
  induction l generalizing acc with
  | nil => cases acc <;> simp [targmax]
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    have hl' : ∀ x ∈ l, P x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    cases acc with
    | none =>
      simp only [targmax, time_bind, time_step, ret_step, List.length_cons]
      have := ih (some b) (fun a ha => by cases ha; exact hb) hl'
      rw [Nat.mul_succ]; omega
    | some c' =>
      simp only [targmax, time_bind, time_step, ret_step, List.length_cons]
      have hc' := hacc c' rfl
      have := ih (if (f c').ret < (f b).ret then some b else some c')
        (fun a ha => by split at ha <;> cases ha <;> assumption) hl'
      have := hf b hb; have := hf c' hc'
      rw [Nat.mul_succ]; omega

theorem time_bestOfM_le_of_mem (f : α → TimeM R) (c : ℕ) (P : α → Prop)
    (hf : ∀ x, P x → (f x).time ≤ c) (l : List (Option α))
    (hl : ∀ o ∈ l, ∀ a, o = some a → P a) :
    (bestOfM f l).time ≤ (2 * c + 2) * l.length := by
  simp only [bestOfM, time_bind, time_tfilterSome]
  have h1 := time_targmax_le_of_mem f c P hf none (fun _ h => by cases h) (tfilterSome l).ret
    (fun x hx => by
      rw [ret_tfilterSome, List.mem_filterMap] at hx
      obtain ⟨o, ho, e⟩ := hx
      exact hl o ho x e)
  have h2 := length_ret_tfilterSome_le l
  have h3 := Nat.mul_le_mul_left (2 * c + 1) h2
  nlinarith

end Generic

/-! ## The weight of a small set -/

section Weight

variable {V : Type} {R : Type} [AddCommGroup R]

/-- One iteration of the computation of `w(C)`: after the previous iterations (the accumulated
value `acc`), read the weight of `v` (one step) and add it (one step). -/
def wtStep (w : V → R) (v : V) (acc : TimeM R) : TimeM R := do
  let a ← acc
  let x ← Arr.read w v
  step (a + x)

instance (w : V → R) : LeftCommutative (wtStep w) :=
  ⟨fun a b acc => by
    ext
    · simp only [wtStep, ret_bind, Arr.ret_read, ret_step]; abel
    · simp only [wtStep, time_bind, Arr.time_read, time_step]⟩

/-- The weight `w(C) = ∑_{v ∈ C} w(v)` of a set `C`, by one scan of its elements (the set is
stored as the list of its elements, the underlying `Multiset` of the `Finset`): one read of the
weight array and one addition per element, `2 |C|` steps. For the candidates of Algorithm 2 and
of Theorem 4.6, `|C| ≤ 3`, so this is at most `3` reads and `3` additions. -/
def wtM (w : V → R) (C : Finset V) : TimeM R := C.val.foldr (wtStep w) (pure 0)

theorem wtM_multiset (w : V → R) (s : Multiset V) :
    (s.foldr (wtStep w) (pure 0)).ret = (s.map w).sum ∧
      (s.foldr (wtStep w) (pure 0)).time = 2 * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.foldr_cons]
    simp only [wtStep, ret_bind, time_bind, Arr.ret_read, Arr.time_read, ret_step, time_step,
      ih.1, ih.2, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    exact ⟨add_comm _ _, by ring⟩

@[simp] theorem ret_wtM (w : V → R) (C : Finset V) : (wtM w C).ret = wt w C := by
  rw [wtM, (wtM_multiset w C.val).1, wt, Finset.sum_eq_multiset_sum]

@[simp] theorem time_wtM (w : V → R) (C : Finset V) : (wtM w C).time = 2 * C.card :=
  (wtM_multiset w C.val).2

end Weight

/-! ## The candidates have at most three vertices -/

section Small

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Type} [AddCommGroup R] [LinearOrder R]

omit [Fintype V] in
theorem card_tripleSet_le (p : V × V × V) : (tripleSet p).card ≤ 3 := card_le_three

omit [AddCommGroup R] in
theorem card_le_three_of_cand1 {w : V → R} {vs : List V} {s t : V} {C : Finset V}
    (h : cand1 G w vs s t = some C) : C.card ≤ 3 := by
  unfold cand1 at h
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact card_le_three

theorem card_le_three_of_cand2 {w : V → R} {vs : List V} {s t : V} {C : Finset V}
    (h : cand2 G w vs s t = some C) : C.card ≤ 3 := by
  unfold cand2 at h
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 hD
  exact card_le_three

theorem card_le_three_of_cand3 {w : V → R} {vs : List V} {s t : V} {C : Finset V}
    (h : cand3 G w vs s t = some C) : C.card ≤ 3 := card_le_three_of_cand2 h

theorem card_le_three_of_cand4Trie {w : V → R} {vs : List V} {s t : V} {C : Finset V}
    (h : cand4Trie G w vs s t = some C) : C.card ≤ 3 := by
  unfold cand4Trie at h
  split at h
  · cases h
  · unfold cand4TrieAt at h
    obtain ⟨hmem, -⟩ := bestOf_eq_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e <;>
    · obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 e.symm
      rw [← hp]; exact card_tripleSet_le p

theorem card_le_three_of_maxStableTriple {w : V → R} {vs : List V} {C : Finset V}
    (h : maxStableTriple G w vs = some C) : C.card ≤ 3 := by
  unfold maxStableTriple at h
  split at h
  · cases h
  · obtain ⟨hmem, -⟩ := bestOf_eq_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e | e | e
    · exact card_le_three_of_cand1 e.symm
    · exact card_le_three_of_cand2 e.symm
    · exact card_le_three_of_cand3 e.symm
    · exact card_le_three_of_cand4Trie e.symm

end Small

/-! ## Edges between two lists -/

section Edges

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
/-- The list-multiplicity edge count of `time_complementaryTrieM`, for duplicate-free lists `A`,
`B` with vertices in `X`, `Y`, is at most the number of adjacent pairs of `X × Y`. -/
theorem length_flatMap_filter_adj_le {A B : List V} (hA : A.Nodup) (hB : B.Nodup)
    {X Y : Finset V} (hAX : ∀ x ∈ A, x ∈ X) (hBY : ∀ y ∈ B, y ∈ Y) :
    (A.flatMap fun x => B.filter fun y => G.Adj x y).length ≤
      ((X ×ˢ Y).filter fun p => G.Adj p.1 p.2).card := by
  set L := A.flatMap fun x => (B.filter fun y => G.Adj x y).map (Prod.mk x) with hL
  have hlen : (A.flatMap fun x => B.filter fun y => G.Adj x y).length = L.length := by
    simp [hL, List.length_flatMap]
  have hnd : L.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun x _ => (hB.filter _).map (Prod.mk_right_injective x), ?_⟩
    refine hA.imp fun {a b} hab => ?_
    intro p hp hp'
    simp only [List.mem_map, List.mem_filter] at hp hp'
    obtain ⟨y, -, rfl⟩ := hp
    obtain ⟨y', -, e⟩ := hp'
    exact hab (Prod.ext_iff.1 e).1.symm
  rw [hlen, ← List.toFinset_card_of_nodup hnd]
  refine card_le_card fun p hp => ?_
  simp only [hL, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hp
  obtain ⟨x, hx, y, ⟨hy, hxy⟩, rfl⟩ := hp
  simp only [mem_filter, mem_product]
  exact ⟨⟨hAX x hx, hBY y hy⟩, hxy⟩

end Edges

/-! ## The candidate `C_4` in the cost model -/

section C4

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Type} [AddCommGroup R] [LinearOrder R]

/-- Lines `mt:calls`–`mt:c4get` of **Algorithm 2**, given the lists `W = W_T(s,t)`,
`Fs = F_T(s)`, `Ft = F_T(t)` (sorted), `Z₁`, `Z₂` (sorted) computed by `c4PrepM`: the list
`U = W ++ Fs ++ Ft` (two list copies), the local adjacency matrix of `G[U]` (the constant-time
adjacency tests of Section 2.1), the two calls `ComplementaryTrie(W, Ft, Z_j)` of line `mt:calls`
(Algorithm 1 in `TimeM`, `complementaryTrieM`), the sets of the two returned triples (`3` steps
each) and the heavier of them (`bestOfM`, the weight of each set computed by `wtM`). -/
def cand4CoreM (I : AdjList G) (w : V → R) (W Fs Ft Z₁ Z₂ : List V) :
    TimeM (Option (Finset V)) := do
  let U₁ ← tappend W Fs
  let U ← tappend U₁ Ft
  let M ← localMatrixM I U
  let r₁ ← complementaryTrieM M w W Ft Z₁
  let r₂ ← complementaryTrieM M w W Ft Z₂
  let c₁ ← steps 3 (r₁.map tripleSet)
  let c₂ ← steps 3 (r₂.map tripleSet)
  bestOfM (wtM w) [c₁, c₂]

/-- **Candidate `C_4`** of Algorithm 2 (lines `mt:partition`, `mt:c4`–`mt:endstep2`) in the cost
model: the preparation `c4PrepM` (`W_T(s,t)`, `â`, `F_T(s)`, sorted `F_T(t)`, sorted `Z_1`,
sorted `Z_2`, or `none` if `W_T(s,t) = ∅`), then `cand4CoreM`. -/
def cand4TrieM (I : AdjList G) (w : V → R) (s t : V) : TimeM (Option (Finset V)) := do
  let p ← c4PrepM I w s t
  match p with
  | none => pure none
  | some (_, W, Fs, Ft, Z₁, Z₂) => cand4CoreM I w W Fs Ft Z₁ Z₂

omit [Fintype V] [AddCommGroup R] in
theorem mem_sortByWeightList {w : V → R} {l : List V} {v : V} :
    v ∈ sortByWeightList w l ↔ v ∈ l := by
  unfold sortByWeightList; rw [List.mem_mergeSort, List.mem_dedup]

omit [AddCommGroup R] in
/-- The output of `c4PrepM`, when defined, consists of the lists of `cand4TrieAt`. -/
theorem c4PrepM_eq_some {I : AdjList G} {w : V → R} {s t a : V}
    {W Fs Ft Z₁ Z₂ : List V} (h : (c4PrepM I w s t).ret = some (a, W, Fs, Ft, Z₁, Z₂)) :
    W = I.vs.filter (· ∈ WT G s t) ∧ Fs = I.vs.filter (· ∈ FT G s t) ∧
      Ft = sortByWeightList w (I.vs.filter (· ∈ FT G t s)) ∧
      Z₁ = sortByWeightList w (Fs.filter fun v => G.Adj a v) ∧
      Z₂ = sortByWeightList w (Fs.filter fun v => ¬ G.Adj a v) := by
  rw [ret_c4PrepM] at h
  unfold c4PrepSpec at h
  split at h
  · cases h
  · rename_i a' rest e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ret_cand4CoreM (I : AdjList G) (w : V → R) {W Fs Ft Z₁ Z₂ : List V}
    (h₁ : ∀ v ∈ Z₁, v ∈ Fs) (h₂ : ∀ v ∈ Z₂, v ∈ Fs) :
    (cand4CoreM I w W Fs Ft Z₁ Z₂).ret =
      bestOf (wt w) [(complementaryTrie G w W Ft Z₁).map tripleSet,
        (complementaryTrie G w W Ft Z₂).map tripleSet] := by
  have hM := localMatrixM_spec I (W ++ Fs ++ Ft)
  let S : Set V := {v | v ∈ W ++ Fs ++ Ft}
  have hM' : ∀ u ∈ S, ∀ v ∈ S, (localMatrixM I (W ++ Fs ++ Ft)).ret u v = decide (G.Adj u v) :=
    fun u hu v hv => hM u hu v hv
  have hW : ∀ v ∈ W, v ∈ S := fun v hv => List.mem_append_left _ (List.mem_append_left _ hv)
  have hFt : ∀ v ∈ Ft, v ∈ S := fun v hv => List.mem_append_right _ hv
  have hZ₁ : ∀ v ∈ Z₁, v ∈ S := fun v hv =>
    List.mem_append_left _ (List.mem_append_right _ (h₁ v hv))
  have hZ₂ : ∀ v ∈ Z₂, v ∈ S := fun v hv =>
    List.mem_append_left _ (List.mem_append_right _ (h₂ v hv))
  have e₁ := ret_complementaryTrieM hM' hW hFt hZ₁ w
  have e₂ := ret_complementaryTrieM hM' hW hFt hZ₂ w
  unfold cand4CoreM
  simp only [ret_bind]
  rw [ret_tappend, ret_tappend, ret_steps, ret_steps, e₁, e₂]
  exact ret_bestOfM (wtM w) (wt w) (ret_wtM w) _

/-- **Candidate `C_4`**: `cand4TrieM` computes exactly the verified function `cand4Trie`
(whose correctness, `C4Spec`, is `cand4Trie_spec`). -/
theorem ret_cand4TrieM (I : AdjList G) (w : V → R) (s t : V) :
    (cand4TrieM I w s t).ret = cand4Trie G w I.vs s t := by
  rw [cand4Trie_eq_of_c4PrepM]
  simp only [cand4TrieM, ret_bind]
  rcases h : (c4PrepM I w s t).ret with _ | ⟨a, W, Fs, Ft, Z₁, Z₂⟩
  · rfl
  · obtain ⟨-, -, -, rfl, rfl⟩ := c4PrepM_eq_some h
    exact ret_cand4CoreM I w (fun v hv => (List.mem_filter.1 (mem_sortByWeightList.1 hv)).1)
      (fun v hv => (List.mem_filter.1 (mem_sortByWeightList.1 hv)).1)

/-! ### Cost of `C_4` -/

omit [Fintype V] [LinearOrder R] in
theorem map_tripleSet_card_le {o : Option (V × V × V)} {C : Finset V}
    (h : o.map tripleSet = some C) : C.card ≤ 3 := by
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact card_tripleSet_le p

/-- Cost of lines `mt:calls`–`mt:c4get`, under the locality facts: `U = W ++ Fs ++ Ft` has no
repetition and `|U|² ≤ 16m`, `|Z_j| ≤ |Fs|`, and the edge count of the trie theorem is at most
`m`. -/
theorem time_cand4CoreM_le (I : AdjList G) (w : V → R) {W Fs Ft Z₁ Z₂ : List V}
    (hnd : (W ++ Fs ++ Ft).Nodup) (hsq : (W ++ Fs ++ Ft).length ^ 2 ≤ 16 * G.edgeFinset.card)
    (hz₁ : Z₁.length ≤ Fs.length) (hz₂ : Z₂.length ≤ Fs.length)
    (hE : (W.flatMap fun x => Ft.filter fun y => G.Adj x y).length ≤ G.edgeFinset.card) :
    (cand4CoreM I w W Fs Ft Z₁ Z₂).time ≤
      650 * (Fintype.card V + G.edgeFinset.card + 1) := by
  have hM := localMatrixM_spec I (W ++ Fs ++ Ft)
  let S : Set V := {v | v ∈ W ++ Fs ++ Ft}
  have hM' : ∀ u ∈ S, ∀ v ∈ S, (localMatrixM I (W ++ Fs ++ Ft)).ret u v = decide (G.Adj u v) :=
    fun u hu v hv => hM u hu v hv
  have hW : ∀ v ∈ W, v ∈ S := fun v hv => List.mem_append_left _ (List.mem_append_left _ hv)
  have hFt : ∀ v ∈ Ft, v ∈ S := fun v hv => List.mem_append_right _ hv
  have t1 := time_localMatrixM_le I hnd
  have t2 := time_complementaryTrieM hM' hW hFt (zs := Z₁) w
  have t3 := time_complementaryTrieM hM' hW hFt (zs := Z₂) w
  have t4 := time_bestOfM_le_of_mem (wtM w) 6 (fun C => C.card ≤ 3)
    (fun C hC => by rw [time_wtM]; omega)
    [((complementaryTrieM (localMatrixM I (W ++ Fs ++ Ft)).ret w W Ft Z₁).ret.map tripleSet),
      ((complementaryTrieM (localMatrixM I (W ++ Fs ++ Ft)).ret w W Ft Z₂).ret.map tripleSet)]
    (fun o ho C hC => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> exact map_tripleSet_card_le hC)
  simp only [List.length_cons, List.length_nil] at t4
  unfold cand4CoreM
  simp only [time_bind, ret_bind]
  rw [ret_tappend, ret_tappend, time_tappend, time_tappend, time_steps, time_steps, ret_steps,
    ret_steps]
  have hL : (W ++ Fs ++ Ft).length = W.length + Fs.length + Ft.length := by
    simp only [List.length_append]
  have hLn := length_le_card_of_nodup hnd
  set L := (W ++ Fs ++ Ft).length with hLdef
  have p₁ : (W.length + Ft.length) * (Z₁.length + 1) ≤ L * (L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have p₂ : (W.length + Ft.length) * (Z₂.length + 1) ≤ L * (L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have q : L * (L + 1) ≤ 16 * G.edgeFinset.card + Fintype.card V := by
    rw [Nat.mul_succ, ← sq]; omega
  have hWFs : (W ++ Fs).length = W.length + Fs.length := List.length_append
  rw [hWFs]
  nlinarith

/-- **Candidate `C_4`**, running time: on a claw-free graph, `cand4TrieM` (which returns exactly
`cand4Trie G w I.vs s t`, `ret_cand4TrieM`) performs at most `800 (n + m + 1)` steps, for any
`s, t`. This is the `O(n + m)` bound of the proof of Theorem 4.4 for lines `mt:c4`–`mt:endstep2`:
the preparation (`O(n + m)`, `time_c4PrepM_le`), the local adjacency matrix on
`W_T(s,t) ∪ F_T(s) ∪ F_T(t)` (constant-time adjacency tests, Section 2.1, built in linear time by Lemma 2.1), and the two calls of Algorithm 1, each
`O((|X| + |Y|)(|Z| + 1) + e(X, Y)) = O(n + m)` by Proposition 4.3 with Lemma 2.1 and
`e(W_T(s,t), F_T(t)) ≤ m`. -/
theorem time_cand4TrieM_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (s t : V) :
    (cand4TrieM I w s t).time ≤ 800 * (Fintype.card V + G.edgeFinset.card + 1) := by
  have t0 := time_c4PrepM_le hG I w s t
  simp only [cand4TrieM, time_bind]
  rcases h : (c4PrepM I w s t).ret with _ | ⟨a, W, Fs, Ft, Z₁, Z₂⟩
  · simp only [time_pure]; omega
  · obtain ⟨hW, hFs, hFt, hZ₁, hZ₂⟩ := c4PrepM_eq_some h
    have hnd : (W ++ Fs ++ Ft).Nodup := by
      rw [hW, hFs, hFt]; exact c4_union_nodup I w s t
    have hsq : (W ++ Fs ++ Ft).length ^ 2 ≤ 16 * G.edgeFinset.card := by
      rw [hW, hFs, hFt]; exact c4_union_length_sq_le hG I w s t
    have hz₁ : Z₁.length ≤ Fs.length := by
      rw [hZ₁]; exact (length_sortByWeightList_le w _).trans (List.length_filter_le _ _)
    have hz₂ : Z₂.length ≤ Fs.length := by
      rw [hZ₂]; exact (length_sortByWeightList_le w _).trans (List.length_filter_le _ _)
    have hWnd : W.Nodup := (List.Nodup.of_append_left hnd).of_append_left
    have hFtnd : Ft.Nodup := List.Nodup.of_append_right hnd
    have hE : (W.flatMap fun x => Ft.filter fun y => G.Adj x y).length ≤ G.edgeFinset.card := by
      refine (length_flatMap_filter_adj_le hWnd hFtnd (X := WT G s t) (Y := FT G t s)
        (fun x hx => ?_) (fun y hy => ?_)).trans (c4_edges_W_Ft_le s t)
      · rw [hW] at hx; simpa using (List.mem_filter.1 hx).2
      · rw [hFt] at hy; simpa using (List.mem_filter.1 (mem_sortByWeightList.1 hy)).2
    have := time_cand4CoreM_le I w hnd hsq hz₁ hz₂ hE
    simp only; omega

end C4

/-! ## Algorithm 2 and Theorem 4.4 -/

section Alg2

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Type} [AddCommGroup R] [LinearOrder R]

/-- **Algorithm 2** (alg:maxtriple), `MaxStableTriple(G)`, in the cost model. Step 1: an optimal
pair by Lemma 3.1 (`optPairM`, line `mt:pair`), or the report `none` (line `mt:nopair`). Step 2:
the four candidates (`cand1M`, `cand2M`, `cand3M`, `cand4TrieM`, lines `mt:partition`–
`mt:endstep2`; each recomputes the mark arrays of `N(s)`, `N(t)` it needs, which only changes the
constant). Step 3: a heaviest defined candidate (`bestOfM`, the weight of each candidate, a set
of at most three vertices, computed by `wtM`: at most `3` reads and `3` additions), or `none`
(lines `mt:step3`–`mt:end`). -/
def maxStableTripleM (I : AdjList G) (w : V → R) : TimeM (Option (Finset V)) := do
  let op ← optPairM I w
  match op with
  | none => pure none
  | some (s, t) => do
    let c₁ ← cand1M I w s t
    let c₂ ← cand2M I w s t
    let c₃ ← cand3M I w s t
    let c₄ ← cand4TrieM I w s t
    bestOfM (wtM w) [c₁, c₂, c₃, c₄]

/-- **Theorem 4.4**, value: `maxStableTripleM` computes exactly the verified function
`maxStableTriple` (Algorithm 2, whose correctness is `thm4_4_maxStableTriple`). -/
theorem ret_maxStableTripleM (I : AdjList G) (w : V → R) :
    (maxStableTripleM I w).ret = maxStableTriple G w I.vs := by
  unfold maxStableTripleM maxStableTriple
  rw [ret_bind, ret_optPairM]
  rcases optPair G w I.vs with _ | ⟨s, t⟩
  · rfl
  · simp only [ret_bind]
    rw [ret_cand1M, ret_cand2M, ret_cand3M, ret_cand4TrieM]
    exact ret_bestOfM (wtM w) (wt w) (ret_wtM w) _

/-- **Theorem 4.4** (thm:maxtriple), running time: on a claw-free graph with `n` vertices and `m`
edges given by adjacency lists, Algorithm 2 in the cost model performs at most
`1050 (n + m + 1)` unit-cost steps. -/
theorem time_maxStableTripleM_le (hG : ClawFree G) (I : AdjList G) (w : V → R) :
    (maxStableTripleM I w).time ≤ 1050 * (Fintype.card V + G.edgeFinset.card + 1) := by
  have t0 := lemma3_1_time_optPairM hG I w
  unfold maxStableTripleM
  rw [time_bind]
  rcases (optPairM I w).ret with _ | ⟨s, t⟩
  · simp only [time_pure]; omega
  · simp only [time_bind]
    have t1 := time_cand1M_le I w s t
    have t2 := time_cand2M_le hG I w s t
    have t3 := time_cand3M_le hG I w s t
    have t4 := time_cand4TrieM_le hG I w s t
    have t5 := time_bestOfM_le_of_mem (wtM w) 6 (fun C => C.card ≤ 3)
      (fun C hC => by rw [time_wtM]; omega)
      [(cand1M I w s t).ret, (cand2M I w s t).ret, (cand3M I w s t).ret, (cand4TrieM I w s t).ret]
      (fun o ho C hC => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · rw [ret_cand1M] at hC; exact card_le_three_of_cand1 hC
        · rw [ret_cand2M] at hC; exact card_le_three_of_cand2 hC
        · rw [ret_cand3M] at hC; exact card_le_three_of_cand3 hC
        · rw [ret_cand4TrieM] at hC; exact card_le_three_of_cand4Trie hC)
    simp only [List.length_cons, List.length_nil] at t5
    omega

/-- **Theorem 4.4** (thm:maxtriple), correctness and running time together: for a claw-free graph
`G` with `n` vertices, `m` edges and arbitrary weights (in a linearly ordered abelian group, e.g.
the reals), given by adjacency lists, Algorithm 2 in the cost model returns a maximum-weight
stable triple, or `none` exactly when `G` has no stable triple, and performs at most
`1050 (n + m + 1)` steps, i.e. runs in `O(n + m)` time. -/
theorem thm4_4_maxStableTripleM [IsOrderedAddMonoid R] (hG : ClawFree G) (I : AdjList G)
    (w : V → R) :
    MaxSpec (fun S : Finset V => S.card = 3 ∧ IsStable G S) (wt w) (maxStableTripleM I w).ret ∧
      (maxStableTripleM I w).time ≤ 1050 * (Fintype.card V + G.edgeFinset.card + 1) := by
  rw [ret_maxStableTripleM]
  exact ⟨thm4_4_maxStableTriple hG w I.mem_vs, time_maxStableTripleM_le hG I w⟩

end Alg2

end Cost

end MwssClawFree
