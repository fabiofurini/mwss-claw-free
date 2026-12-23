import MwssClawFree.Cost.Model
import MwssClawFree.Auxiliary.Turan
import MwssClawFree.StablePair

/-!
# Local sets (Section 2.2), neighbourhood marks and the local adjacency matrix

This file covers the following objects of the paper (Section 2.2, `sec:local`):

* **Lemma 2.1** (`lem:local`, [KKM00, Lemma 4]): in a claw-free graph with `m` edges every vertex
  has degree at most `2√m` (`lemma2_1_degree_sq_le`, natural-number form `deg(v)² ≤ 4m`;
  `lemma2_1_degree_le_two_sqrt`, real form). It is *proved* here from Lemma 2.2 (Turán,
  `exists_stable_sq_le`) applied to `G[N(v)]`, whose stable sets have at most two vertices by
  claw-freeness, so it is not an assumption. Consequences: every local set `L ⊆ N[v]` has
  `|L| ≤ 1 + deg(v)`, `(|L| - 1)² ≤ 4m` and `|L|² ≤ 8m + 2` (`local_card_le`,
  `local_card_sub_one_sq_le`, `local_card_sq_le`); a union of `k` local sets has
  `|U|² ≤ k² (8m + 2)` (`union_local_card_sq_le`); list versions for the duplicate-free lists of
  vertices handled by the algorithms (`length_le_degree_of_adj`, `length_sq_le_of_adj`).
* Generic scans in the cost model: `tfilter` (a filter whose test is a `TimeM` computation),
  `targmax` (the first maximizer, exactly as `List.argmax`), `tfilterSome` and `bestOfM`
  (as `bestOf`), `pairsOfM` (as `pairsOf`), `heaviestPairM` (as `heaviestPair`, with the adjacency
  tests read from a matrix `M : V → V → Bool`).
* **Neighbourhood marks**: `nbrMarksM I v` builds the Boolean array of `N(v)` by scanning the
  adjacency list of `v` (`ret_nbrMarksM`: it is `fun u => decide (G.Adj v u)`; cost
  `n + deg(v)`), with a reuse/reset variant (`marksM`, `unmarksM`) for an already allocated
  all-false array (cost `deg(v)` each).
* **Local adjacency matrix** (it realizes the constant-time adjacency tests assumed in Section 2.1): `localMatrixM I U` returns
  `M : V → V → Bool` with `M u v = decide (G.Adj u v)` for all `u, v ∈ U`
  (`localMatrixM_spec`), in at most `n + 2|U| + |U|² + 2 ∑_{u ∈ U} deg(u)` steps
  (`time_localMatrixM`), hence at most `3n + |U|² + 4m` steps for a duplicate-free `U`
  (`time_localMatrixM_le`).

## Modelling choices

* The vertex and weight types live in `Type`: the bind of `TimeM` is universe-monomorphic and the
  algorithms mix Booleans, numbers and lists of vertices.
* The matrix of `G[U]` is built as in the RAM: an index array `idx : V → Option (Fin |U|)` (the
  position of a vertex in `U`, `none` outside `U`), allocated in `n` steps and written once per
  position, and a `|U| × |U|` Boolean array `Fin |U| → Fin |U| → Bool`, whose `|U|²` cells are
  initialized one step each; every cell set by the scan of an adjacency list costs one read of the
  index array and one write. The returned function `V → V → Bool` reads `idx u`, `idx v` and one
  cell: three array accesses, which the programs that use the matrix charge as one step (a lumped
  step of constant size, as stated in `MwssClawFree.Cost.Model`).
* `targmax` charges one step per comparison and evaluates the objective through a `TimeM`
  computation `f`, charged at every evaluation (for a vertex `v`: one read `Arr.read w v` of the
  weight array; for a pair: two reads and one addition).
-/

namespace MwssClawFree

open Finset TimeM

/-! ## Lemma 2.1 (KKM00) and local sets -/

section Lemma2_1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem degree_eq_card_nbhd (v : V) : G.degree v = (nbhd G v).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext u; simp [nbhd]

/-- `D + 2 deg(v) ≤ 2m`, where `D = ∑_{u ∈ N(v)} |N(u) ∩ N(v)|` is twice the number of edges of
`G[N(v)]`: the edges of `G[N(v)]` and the edges at `v` are distinct edges of `G`. -/
theorem sum_card_filter_nbhd_add_le (v : V) :
    (∑ u ∈ nbhd G v, ((nbhd G v).filter (G.Adj u)).card) + 2 * G.degree v ≤
      2 * G.edgeFinset.card := by
  have hvN : v ∉ nbhd G v := by simp
  -- for `u ∈ N(v)`: `|N(u) ∩ N(v)| + 1 ≤ deg(u)`, since `v ∈ N(u) \ N(v)`
  have h1 : ∀ u ∈ nbhd G v, ((nbhd G v).filter (G.Adj u)).card + 1 ≤ G.degree u := by
    intro u hu
    have hvu : G.Adj u v := ((mem_nbhd G).1 hu).symm
    have hsub : insert v ((nbhd G v).filter (G.Adj u)) ⊆ nbhd G u := by
      intro x hx
      rw [mem_insert, mem_filter] at hx
      rcases hx with rfl | ⟨-, hx⟩
      · exact (mem_nbhd G).2 hvu
      · exact (mem_nbhd G).2 hx
    have := card_le_card hsub
    rw [card_insert_of_not_mem (fun h => hvN (mem_filter.1 h).1)] at this
    rw [degree_eq_card_nbhd]; exact this
  have h2 : (∑ u ∈ nbhd G v, ((nbhd G v).filter (G.Adj u)).card) + G.degree v ≤
      ∑ u ∈ nbhd G v, G.degree u := by
    rw [degree_eq_card_nbhd, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum h1
  have h3 : ∑ u ∈ insert v (nbhd G v), G.degree u ≤ ∑ u, G.degree u :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert hvN, G.sum_degrees_eq_twice_card_edges] at h3
  omega

/-- **Lemma 2.1** (lem:local, [KKM00, Lemma 4]), natural-number form: in a claw-free graph with `m`
edges, every vertex satisfies `deg(v)² ≤ 4m`, i.e. `deg(v) ≤ 2√m`. Proof: by Lemma 2.2 (Turán) for
`G[N(v)]`, `deg(v)² ≤ |S| (deg(v) + D)` for a stable set `S ⊆ N(v)`, where `D` is twice the number
of edges of `G[N(v)]`; claw-freeness gives `|S| ≤ 2` (Eq. (1)), and `D + 2 deg(v) ≤ 2m`. -/
theorem lemma2_1_degree_sq_le (hG : ClawFree G) (v : V) :
    G.degree v ^ 2 ≤ 4 * G.edgeFinset.card := by
  obtain ⟨S, hSU, hS, h⟩ := exists_stable_sq_le G (nbhd G v)
  have hS2 : S.card ≤ 2 := by
    have := eq1_card_inter_cnbhd_le_two hG hS v
    have hsub : S ∩ cnbhd G v = S := inter_eq_left.2 (hSU.trans (subset_insert _ _))
    rwa [hsub] at this
  have key := sum_card_filter_nbhd_add_le (G := G) v
  rw [degree_eq_card_nbhd] at key ⊢
  calc (nbhd G v).card ^ 2
      ≤ S.card * ((nbhd G v).card + ∑ u ∈ nbhd G v, ((nbhd G v).filter (G.Adj u)).card) := h
    _ ≤ 2 * ((nbhd G v).card + ∑ u ∈ nbhd G v, ((nbhd G v).filter (G.Adj u)).card) :=
        Nat.mul_le_mul_right _ hS2
    _ ≤ 4 * G.edgeFinset.card := by omega

/-- **Lemma 2.1** (lem:local, [KKM00, Lemma 4]), as stated in the paper: in a claw-free graph with
`m` edges, every vertex has degree at most `2√m`. -/
theorem lemma2_1_degree_le_two_sqrt (hG : ClawFree G) (v : V) :
    (G.degree v : ℝ) ≤ 2 * Real.sqrt G.edgeFinset.card := by
  have h := lemma2_1_degree_sq_le hG v
  have h' : ((G.degree v : ℝ)) ^ 2 ≤ 4 * (G.edgeFinset.card : ℝ) := by exact_mod_cast h
  have e : Real.sqrt (4 * (G.edgeFinset.card : ℝ)) = 2 * Real.sqrt G.edgeFinset.card := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  calc (G.degree v : ℝ) = Real.sqrt ((G.degree v : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (4 * (G.edgeFinset.card : ℝ)) := Real.sqrt_le_sqrt h'
    _ = _ := e

/-- A local set `L ⊆ N[v]` has at most `1 + deg(v)` vertices. -/
theorem local_card_le {v : V} {L : Finset V} (hL : L ⊆ cnbhd G v) : L.card ≤ G.degree v + 1 := by
  rw [degree_eq_card_nbhd]
  exact (card_le_card hL).trans (card_insert_le _ _)

/-- **Lemma 2.1**, second statement, natural-number form of `|L| ≤ 1 + 2√m`: `(|L| - 1)² ≤ 4m` for a
local set `L ⊆ N[v]` of a claw-free graph. -/
theorem local_card_sub_one_sq_le (hG : ClawFree G) {v : V} {L : Finset V} (hL : L ⊆ cnbhd G v) :
    (L.card - 1) ^ 2 ≤ 4 * G.edgeFinset.card :=
  (Nat.pow_le_pow_left (by have := local_card_le hL; omega) 2).trans (lemma2_1_degree_sq_le hG v)

/-- **Lemma 2.1**, second statement, the real form `|L| ≤ 1 + 2√m`. -/
theorem local_card_le_one_add_two_sqrt (hG : ClawFree G) {v : V} {L : Finset V}
    (hL : L ⊆ cnbhd G v) : (L.card : ℝ) ≤ 1 + 2 * Real.sqrt G.edgeFinset.card := by
  have h1 : (L.card : ℝ) ≤ G.degree v + 1 := by exact_mod_cast local_card_le hL
  have h2 := lemma2_1_degree_le_two_sqrt hG v
  linarith

/-- A local set `L ⊆ N[v]` of a claw-free graph satisfies `|L|² ≤ 8m + 2 = O(m + 1)`. -/
theorem local_card_sq_le (hG : ClawFree G) {v : V} {L : Finset V} (hL : L ⊆ cnbhd G v) :
    L.card ^ 2 ≤ 8 * G.edgeFinset.card + 2 := by
  have h1 := local_card_le hL
  have h2 := lemma2_1_degree_sq_le hG v
  have h3 : L.card ^ 2 ≤ (G.degree v + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  nlinarith

/-- If every entry satisfies `a i ^ 2 ≤ B`, then `(∑ a)² ≤ k² B` for `k` entries. -/
theorem sq_sum_le_card_sq_mul {ι : Type*} (s : Finset ι) (a : ι → ℕ) (B : ℕ)
    (h : ∀ i ∈ s, a i ^ 2 ≤ B) : (∑ i ∈ s, a i) ^ 2 ≤ s.card ^ 2 * B := by
  have hij : ∀ i ∈ s, ∀ j ∈ s, a i * a j ≤ B := by
    intro i hi j hj
    rcases le_total (a i) (a j) with hle | hle
    · calc a i * a j ≤ a j * a j := Nat.mul_le_mul_right _ hle
        _ = a j ^ 2 := (sq _).symm
        _ ≤ B := h j hj
    · calc a i * a j ≤ a i * a i := Nat.mul_le_mul_left _ hle
        _ = a i ^ 2 := (sq _).symm
        _ ≤ B := h i hi
  rw [sq, sum_mul_sum]
  calc ∑ i ∈ s, ∑ j ∈ s, a i * a j ≤ ∑ i ∈ s, ∑ _j ∈ s, B :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hij i hi j hj
    _ = s.card ^ 2 * B := by simp [sq, Nat.mul_assoc]

/-- A union `U` of `k` local sets (contained in `⋃_{c ∈ cs} N[c]` with `|cs| = k`) of a claw-free
graph satisfies `|U|² ≤ k² (8m + 2) = O_k(m + 1)`. -/
theorem union_local_card_sq_le (hG : ClawFree G) (cs : Finset V) {U : Finset V}
    (hU : U ⊆ cs.biUnion (cnbhd G)) :
    U.card ^ 2 ≤ cs.card ^ 2 * (8 * G.edgeFinset.card + 2) := by
  have h1 : U.card ≤ ∑ c ∈ cs, (cnbhd G c).card := (card_le_card hU).trans card_biUnion_le
  exact (Nat.pow_le_pow_left h1 2).trans
    (sq_sum_le_card_sq_mul cs _ _ fun c _ => local_card_sq_le hG (subset_refl _))

/-! ### List versions -/

/-- A duplicate-free list of neighbours of `v` has at most `deg(v)` entries. -/
theorem length_le_degree_of_adj {v : V} {l : List V} (hl : l.Nodup) (h : ∀ x ∈ l, G.Adj v x) :
    l.length ≤ G.degree v := by
  rw [← List.toFinset_card_of_nodup hl, degree_eq_card_nbhd]
  exact card_le_card fun x hx => (mem_nbhd G).2 (h x (List.mem_toFinset.1 hx))

/-- In a claw-free graph, a duplicate-free list of neighbours of `v` has length `k` with
`k² ≤ 4m` (Lemma 2.1). -/
theorem length_sq_le_of_adj (hG : ClawFree G) {v : V} {l : List V} (hl : l.Nodup)
    (h : ∀ x ∈ l, G.Adj v x) : l.length ^ 2 ≤ 4 * G.edgeFinset.card :=
  (Nat.pow_le_pow_left (length_le_degree_of_adj hl h) 2).trans (lemma2_1_degree_sq_le hG v)

end Lemma2_1

/-! ## Generic scans in the cost model -/

namespace Cost

section Scans

variable {α : Type}

/-- A scan of a list keeping the entries that pass the test `p` (a `TimeM` computation); every
visited entry costs the test plus one step (the cons of a kept entry, or skipping it). -/
def tfilter (p : α → TimeM Bool) : List α → TimeM (List α)
  | [] => pure []
  | x :: l => do
    let b ← p x
    let r ← tfilter p l
    if b then step (x :: r) else step r

theorem ret_tfilter (p : α → TimeM Bool) (q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, (p x).ret = q x) : (tfilter p l).ret = l.filter q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [tfilter, ret_bind, List.filter_cons]
    rw [hx, ih']
    split <;> rfl

theorem time_tfilter_le (p : α → TimeM Bool) (c : ℕ) (l : List α)
    (h : ∀ x ∈ l, (p x).time ≤ c) : (tfilter p l).time ≤ (c + 1) * l.length := by
  induction l with
  | nil => simp [tfilter]
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [tfilter, time_bind, List.length_cons]
    have : (if (p x).ret = true then step (x :: (tfilter p l).ret)
        else step (tfilter p l).ret).time = 1 := by split <;> rfl
    rw [this, Nat.mul_succ]; omega

theorem length_ret_tfilter_le (p : α → TimeM Bool) (l : List α) :
    (tfilter p l).ret.length ≤ l.length := by
  rw [ret_tfilter p (fun x => (p x).ret) l fun _ _ => rfl]
  exact List.length_filter_le _ _

variable {R : Type} [LinearOrder R]

/-- The first maximizer of the objective `f` (a `TimeM` computation) over a list, scanning it
with the current candidate `acc`, exactly as `List.argmax = List.foldl (List.argAux ...) none`:
the first entry becomes the candidate (one step); every later entry `b` is compared with the
candidate `c` (both objectives evaluated, one comparison step) and replaces it iff `f c < f b`. -/
def targmax (f : α → TimeM R) : Option α → List α → TimeM (Option α)
  | acc, [] => pure acc
  | none, b :: l => do
    let r ← step (some b)
    targmax f r l
  | some c, b :: l => do
    let fb ← f b
    let fc ← f c
    let r ← step (if fc < fb then some b else some c)
    targmax f r l

theorem ret_targmax (f : α → TimeM R) (g : α → R) (hf : ∀ x, (f x).ret = g x)
    (acc : Option α) (l : List α) :
    (targmax f acc l).ret = l.foldl (List.argAux fun b c => g c < g b) acc := by
  induction l generalizing acc with
  | nil => cases acc <;> rfl
  | cons b l ih =>
    cases acc with
    | none => simp [targmax, ih, List.argAux]
    | some c => simp [targmax, ih, List.argAux, hf]

/-- `targmax` from the empty candidate is `List.argmax`. -/
theorem ret_targmax_none (f : α → TimeM R) (g : α → R) (hf : ∀ x, (f x).ret = g x)
    (l : List α) : (targmax f none l).ret = l.argmax g :=
  ret_targmax f g hf none l

theorem time_targmax_le (f : α → TimeM R) (c : ℕ) (hf : ∀ x, (f x).time ≤ c)
    (acc : Option α) (l : List α) : (targmax f acc l).time ≤ (2 * c + 1) * l.length := by
  induction l generalizing acc with
  | nil => cases acc <;> simp [targmax]
  | cons b l ih =>
    cases acc with
    | none =>
      simp only [targmax, time_bind, time_step, ret_step, List.length_cons]
      have := ih (some b); rw [Nat.mul_succ]; omega
    | some c' =>
      simp only [targmax, time_bind, time_step, ret_step, List.length_cons]
      have := ih (if (f c').ret < (f b).ret then some b else some c')
      have := hf b; have := hf c'
      rw [Nat.mul_succ]; omega

/-- The defined entries of a list of options (as `List.filterMap id`), one step per entry. -/
def tfilterSome : List (Option α) → TimeM (List α)
  | [] => pure []
  | o :: l => do
    let r ← tfilterSome l
    match o with
    | none => step r
    | some a => step (a :: r)

@[simp] theorem ret_tfilterSome (l : List (Option α)) : (tfilterSome l).ret = l.filterMap id := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp [tfilterSome, ih]

theorem time_tfilterSome (l : List (Option α)) : (tfilterSome l).time = l.length := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp [tfilterSome, ih]

theorem length_ret_tfilterSome_le (l : List (Option α)) : (tfilterSome l).ret.length ≤ l.length := by
  rw [ret_tfilterSome]; exact List.length_filterMap_le _ _

/-- `bestOf f l` (a heaviest defined entry of a list of options) in the cost model. -/
def bestOfM (f : α → TimeM R) (l : List (Option α)) : TimeM (Option α) := do
  let l' ← tfilterSome l
  targmax f none l'

theorem ret_bestOfM (f : α → TimeM R) (g : α → R) (hf : ∀ x, (f x).ret = g x)
    (l : List (Option α)) : (bestOfM f l).ret = bestOf g l := by
  simp [bestOfM, bestOf, ret_targmax_none f g hf]

theorem time_bestOfM_le (f : α → TimeM R) (c : ℕ) (hf : ∀ x, (f x).time ≤ c)
    (l : List (Option α)) : (bestOfM f l).time ≤ (2 * c + 2) * l.length := by
  simp only [bestOfM, time_bind, time_tfilterSome]
  have h1 := time_targmax_le f c hf none (tfilterSome l).ret
  have h2 := length_ret_tfilterSome_le l
  have h3 := Nat.mul_le_mul_left (2 * c + 1) h2
  nlinarith

/-- `l.map (a, ·)`: one step per cons, one for the end. -/
def tmapPair (a : α) : List α → TimeM (List (α × α))
  | [] => step []
  | b :: l => do
    let r ← tmapPair a l
    step ((a, b) :: r)

@[simp] theorem ret_tmapPair (a : α) (l : List α) : (tmapPair a l).ret = l.map (a, ·) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [tmapPair, ih]

@[simp] theorem time_tmapPair (a : α) (l : List α) : (tmapPair a l).time = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [tmapPair, ih]

/-- `xs ++ ys`: the cells of `xs` are copied (one step each), one step for the end. -/
def tappend {β : Type} : List β → List β → TimeM (List β)
  | [], ys => step ys
  | x :: xs, ys => do
    let r ← tappend xs ys
    step (x :: r)

@[simp] theorem ret_tappend {β : Type} (xs ys : List β) : (tappend xs ys).ret = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tappend, ih]

@[simp] theorem time_tappend {β : Type} (xs ys : List β) :
    (tappend xs ys).time = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tappend, ih]

/-- The list `pairsOf l` of the pairs `(l[i], l[j])`, `i < j`, built by the same recursion. -/
def pairsOfM : List α → TimeM (List (α × α))
  | [] => pure []
  | a :: l => do
    let p ← tmapPair a l
    let r ← pairsOfM l
    tappend p r

@[simp] theorem ret_pairsOfM (l : List α) : (pairsOfM l).ret = pairsOf l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairsOfM, ih, pairsOf]

theorem time_pairsOfM (l : List α) : (pairsOfM l).time = l.length * (l.length + 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pairsOfM, time_bind, time_tmapPair, ih, time_tappend, ret_tmapPair,
      List.length_map, List.length_cons]
    ring

theorem length_pairsOf_le (l : List α) : (pairsOf l).length ≤ l.length * l.length := by
  induction l with
  | nil => simp [pairsOf]
  | cons a l ih =>
    simp only [pairsOf, List.length_append, List.length_map, List.length_cons]
    nlinarith

end Scans

/-! ## Heaviest pair with adjacency tests read from a matrix -/

section HeaviestPair

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Type} [AddCommGroup R] [LinearOrder R]

/-- The weight `w(p.1) + w(p.2)` of a pair: two reads of the weight array and one addition. -/
def pairWeightM (w : V → R) (p : V × V) : TimeM R := do
  let a ← Arr.read w p.1
  let b ← Arr.read w p.2
  step (a + b)

omit [DecidableEq V] [LinearOrder R] in
@[simp] theorem ret_pairWeightM (w : V → R) (p : V × V) : (pairWeightM w p).ret = w p.1 + w p.2 :=
  rfl
omit [DecidableEq V] [LinearOrder R] in
@[simp] theorem time_pairWeightM (w : V → R) (p : V × V) : (pairWeightM w p).time = 3 := rfl

/-- The test `p.1 ≠ p.2 ∧ p.1 ≁ p.2` of a pair: one read of the matrix `M` and one comparison of
vertex identifiers combined with a Boolean operation. -/
def pairTestM (M : V → V → Bool) (p : V × V) : TimeM Bool := do
  let b ← Arr.read (M p.1) p.2
  step (decide (p.1 ≠ p.2) && !b)

/-- `heaviestPair G w l` in the cost model, with the adjacency tests read from a matrix `M` that
agrees with `G` on the vertices of `l` (the local adjacency matrix): the pairs of
`l` are listed (`pairsOfM`), the stable ones are kept (`tfilter` with one matrix read per pair),
and the first heaviest one is selected (`targmax`). This is the scan of the pairs of a local set of
the proof of Lemma 3.1 and of lines `mt:c2`–`mt:c3` of Algorithm 2. -/
def heaviestPairM (M : V → V → Bool) (w : V → R) (l : List V) : TimeM (Option (V × V)) := do
  let ps ← pairsOfM l
  let st ← tfilter (pairTestM M) ps
  targmax (pairWeightM w) none st

theorem ret_heaviestPairM (M : V → V → Bool) (w : V → R) (l : List V)
    (hM : ∀ u ∈ l, ∀ v ∈ l, M u v = decide (G.Adj u v)) :
    (heaviestPairM M w l).ret = heaviestPair G w l := by
  simp only [heaviestPairM, ret_bind, ret_pairsOfM]
  rw [ret_tfilter (pairTestM M) (fun p => decide (p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)) _ ?_,
    ret_targmax_none (pairWeightM w) (fun p => w p.1 + w p.2) (fun _ => rfl)]
  · rfl
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_pairsOf hp
    simp [pairTestM, hM _ h1 _ h2]

theorem time_heaviestPairM_le (M : V → V → Bool) (w : V → R) (l : List V) :
    (heaviestPairM M w l).time ≤ 11 * (l.length * l.length) + l.length := by
  simp only [heaviestPairM, time_bind, time_pairsOfM, ret_pairsOfM]
  have h1 := time_tfilter_le (pairTestM M) 2 (pairsOf l) fun p _ => le_of_eq rfl
  have h2 := time_targmax_le (pairWeightM w) 3 (fun p => le_of_eq rfl) none
    (tfilter (pairTestM M) (pairsOf l)).ret
  have h3 := length_ret_tfilter_le (pairTestM M) (pairsOf l)
  have h4 := length_pairsOf_le l
  nlinarith

end HeaviestPair

/-! ## Neighbourhood marks -/

section Marks

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
theorem foldl_update_true (l : List V) (A : V → Bool) :
    l.foldl (fun A u => Function.update A u true) A = fun x => A x || decide (x ∈ l) := by
  induction l generalizing A with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih]
    funext x
    by_cases h : x = y
    · subst h; simp
    · simp [Function.update_of_ne h, h]

omit [Fintype V] in
theorem foldl_update_false (l : List V) (A : V → Bool) :
    l.foldl (fun A u => Function.update A u false) A = fun x => A x && !decide (x ∈ l) := by
  induction l generalizing A with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih]
    funext x
    by_cases h : x = y
    · subst h; simp
    · simp [Function.update_of_ne h, h]

/-- Set to `true` the cells of the entries of `l` in the array `A` (one write per entry). -/
def marksM (A : V → Bool) (l : List V) : TimeM (V → Bool) :=
  l.foldlM (fun A u => Arr.write A u true) A

/-- Reset to `false` the cells of the entries of `l` in the array `A` (one write per entry). -/
def unmarksM (A : V → Bool) (l : List V) : TimeM (V → Bool) :=
  l.foldlM (fun A u => Arr.write A u false) A

omit [Fintype V] in
@[simp] theorem ret_marksM (A : V → Bool) (l : List V) :
    (marksM A l).ret = fun x => A x || decide (x ∈ l) := by
  rw [marksM, ret_foldlM]; exact foldl_update_true l A

omit [Fintype V] in
@[simp] theorem ret_unmarksM (A : V → Bool) (l : List V) :
    (unmarksM A l).ret = fun x => A x && !decide (x ∈ l) := by
  rw [unmarksM, ret_foldlM]; exact foldl_update_false l A

omit [Fintype V] in
theorem time_marksM_le (A : V → Bool) (l : List V) : (marksM A l).time ≤ l.length := by
  have := time_foldlM_le (fun A u => Arr.write A u true) A l 1 (fun _ _ _ => le_of_eq rfl)
  simpa [marksM] using this

omit [Fintype V] in
theorem time_unmarksM_le (A : V → Bool) (l : List V) : (unmarksM A l).time ≤ l.length := by
  have := time_foldlM_le (fun A u => Arr.write A u false) A l 1 (fun _ _ _ => le_of_eq rfl)
  simpa [unmarksM] using this

/-- **Neighbourhood marks** (the proofs of Lemma 3.1 and Theorem 4.1): the Boolean
array of `N(v)`, built by allocating an all-false array on the vertices (`n` steps) and scanning
the adjacency list of `v` (one write per neighbour). Afterwards each test `u ∈ N(v)` is one read. -/
def nbrMarksM (I : AdjList G) (v : V) : TimeM (V → Bool) := do
  let A ← Arr.init I.vs false
  marksM A (I.adj v)

@[simp] theorem ret_nbrMarksM (I : AdjList G) (v : V) :
    (nbrMarksM I v).ret = fun u => decide (G.Adj v u) := by
  funext u; simp [nbrMarksM, I.mem_adj]

theorem time_nbrMarksM_le (I : AdjList G) (v : V) :
    (nbrMarksM I v).time ≤ Fintype.card V + G.degree v := by
  simp only [nbrMarksM, time_bind, Arr.time_init, I.length_vs]
  have := time_marksM_le (Arr.init I.vs false).ret (I.adj v)
  rw [I.length_adj] at this; omega

/-- Reuse variant: marking `N(v)` in an already allocated all-false array costs `deg(v)` steps. -/
theorem ret_marksM_adj_of_false (I : AdjList G) (v : V) :
    (marksM (fun _ => false) (I.adj v)).ret = fun u => decide (G.Adj v u) := by
  funext u; simp [I.mem_adj]

/-- Reset variant: unmarking `N(v)` in its mark array gives back the all-false array, in
`deg(v)` steps (`time_unmarksM_le`, `AdjList.length_adj`). -/
theorem ret_unmarksM_adj (I : AdjList G) (v : V) :
    (unmarksM (fun u => decide (G.Adj v u)) (I.adj v)).ret = fun _ => false := by
  funext u; by_cases h : G.Adj v u <;> simp [I.mem_adj, h]

end Marks

/-! ## The local adjacency matrix (constant-time adjacency tests, Section 2.1) -/

section Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The index array of `U`: for every position `k < |U|`, the cell of the vertex `U[k]` is set to
`k` (one write per position). Afterwards the cell of a vertex of `U` holds a position of it in `U`,
and the cell of any other vertex keeps its initial value. On the RAM the positions, and the length
`|U|`, are produced by one walk of `U` with a counter, the walk that performs the writes. -/
def indexM (U : List V) : List (Fin U.length) → (V → Option (Fin U.length)) →
    TimeM (V → Option (Fin U.length))
  | [], A => pure A
  | k :: ks, A => do
    let A' ← Arr.write A (U.get k) (some k)
    indexM U ks A'

omit [Fintype V] in
theorem time_indexM (U : List V) (ks : List (Fin U.length)) (A : V → Option (Fin U.length)) :
    (indexM U ks A).time = ks.length := by
  induction ks generalizing A with
  | nil => rfl
  | cons k ks ih => simp only [indexM, time_bind, Arr.time_write, ih, List.length_cons]; omega

omit [Fintype V] in
/-- Every position stored in the index array is a position of the vertex in `U`. -/
theorem indexM_get (U : List V) (ks : List (Fin U.length)) (A : V → Option (Fin U.length))
    (hA : ∀ a k, A a = some k → U.get k = a) :
    ∀ a k, (indexM U ks A).ret a = some k → U.get k = a := by
  induction ks generalizing A with
  | nil => simpa [indexM] using hA
  | cons k ks ih =>
    simp only [indexM, ret_bind, Arr.ret_write]
    apply ih
    intro a k' h
    by_cases ha : a = U.get k
    · subst ha
      simp only [Function.update_self, Option.some.injEq] at h
      rw [h]
    · rw [Function.update_of_ne ha] at h
      exact hA a k' h

omit [Fintype V] in
/-- After the writes, the cell of every vertex written (or already set) holds a position. -/
theorem indexM_isSome (U : List V) (ks : List (Fin U.length)) (A : V → Option (Fin U.length))
    (a : V) (h : (A a).isSome ∨ ∃ k ∈ ks, U.get k = a) : ((indexM U ks A).ret a).isSome := by
  induction ks generalizing A with
  | nil => simpa [indexM] using h
  | cons k ks ih =>
    simp only [indexM, ret_bind, Arr.ret_write]
    apply ih
    rcases h with h | ⟨k', hk', rfl⟩
    · left
      by_cases ha : a = U.get k
      · subst ha; simp
      · rwa [Function.update_of_ne ha]
    · rcases List.mem_cons.1 hk' with rfl | hk'
      · left; simp
      · by_cases ha : U.get k' = U.get k
        · left; rw [ha]; simp
        · right; exact ⟨k', hk', rfl⟩

variable {n : ℕ}

/-- One entry `x` of the adjacency list of the vertex of row `i`: one read of the index array of
`x`; if `x` belongs to `U`, with position `j`, the cell `(i, j)` is set (one write), otherwise the
entry is skipped (one step). -/
def setCellM (idx : V → Option (Fin n)) (i : Fin n) (x : V) (C : Fin n → Fin n → Bool) :
    TimeM (Fin n → Fin n → Bool) := do
  let oj ← Arr.read idx x
  match oj with
  | some j => step (Function.update C i (Function.update (C i) j true))
  | none => step C

/-- Row `i`: `setCellM` for every entry of the list. -/
def rowM (idx : V → Option (Fin n)) (i : Fin n) : List V → (Fin n → Fin n → Bool) →
    TimeM (Fin n → Fin n → Bool)
  | [], C => pure C
  | x :: l, C => do
    let C' ← setCellM idx i x C
    rowM idx i l C'

/-- All rows: for every vertex `u` of the list, one read of its position `i` in the index array,
then the scan of the adjacency list of `u`, filling row `i`. -/
def rowsM (I : AdjList G) (idx : V → Option (Fin n)) : List V → (Fin n → Fin n → Bool) →
    TimeM (Fin n → Fin n → Bool)
  | [], C => pure C
  | u :: L, C => do
    let oi ← Arr.read idx u
    match oi with
    | some i => do
      let C' ← rowM idx i (I.adj u) C
      rowsM I idx L C'
    | none => rowsM I idx L C

/-- The local adjacency matrix (constant-time adjacency tests, Section 2.1) for a list `U` of vertices, as in the RAM:
an index array on the vertices (allocated in `n` steps), in which every vertex of `U` receives a
position in `{0, …, |U| - 1}` (`|U|` writes); a `|U| × |U|` Boolean array, indexed by these
positions, whose `|U|²` cells are initialized to `false`; and the scan of the adjacency list of
every vertex of `U`, setting the cell of every neighbour that belongs to `U`. The returned
function answers an adjacency test between two vertices `u, v` by two reads of the index array and
one read of the `|U| × |U|` array (`false` when one of the two cells of the index array is
empty). -/
def localMatrixM (I : AdjList G) (U : List V) : TimeM (V → V → Bool) := do
  let idx₀ ← Arr.init I.vs (none : Option (Fin U.length))
  let idx ← indexM U (List.finRange U.length) idx₀
  let C ← steps (U.length * U.length) (fun (_ _ : Fin U.length) => false)
  let C' ← rowsM I idx U C
  pure (fun u v => match idx u, idx v with
    | some i, some j => C' i j
    | _, _ => false)

omit [Fintype V] in
theorem ret_rowM (idx : V → Option (Fin n)) (i : Fin n) (l : List V) (C : Fin n → Fin n → Bool)
    (a b : Fin n) :
    (rowM idx i l C).ret a b = (C a b || decide (a = i ∧ ∃ x ∈ l, idx x = some b)) := by
  induction l generalizing C with
  | nil => simp [rowM]
  | cons x l ih =>
    simp only [rowM, ret_bind, setCellM, Arr.ret_read]
    rw [ih]
    rcases hx : idx x with _ | j
    · simp only [ret_step, List.mem_cons, exists_eq_or_imp, hx, reduceCtorEq, false_or]
    · simp only [ret_step, List.mem_cons, exists_eq_or_imp, hx, Option.some.injEq]
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = j
        · subst hb; simp
        · simp [Function.update_of_ne hb, Ne.symm hb]
      · simp [Function.update_of_ne ha, ha]

omit [Fintype V] in
theorem time_rowM (idx : V → Option (Fin n)) (i : Fin n) (l : List V) (C : Fin n → Fin n → Bool) :
    (rowM idx i l C).time = 2 * l.length := by
  induction l generalizing C with
  | nil => rfl
  | cons x l ih =>
    have : (setCellM idx i x C).time = 2 := by
      simp only [setCellM, time_bind, Arr.time_read, Arr.ret_read]; split <;> rfl
    simp only [rowM, time_bind, this, ih, List.length_cons]
    ring

theorem ret_rowsM (I : AdjList G) (idx : V → Option (Fin n)) (L : List V)
    (C : Fin n → Fin n → Bool) (a b : Fin n) :
    (rowsM I idx L C).ret a b =
      (C a b || decide (∃ u ∈ L, idx u = some a ∧ ∃ x, G.Adj u x ∧ idx x = some b)) := by
  induction L generalizing C with
  | nil => simp [rowsM]
  | cons u L ih =>
    rcases hu : idx u with _ | i
    · simp only [rowsM, ret_bind, Arr.ret_read, hu]
      rw [ih]
      simp [hu]
    · simp only [rowsM, ret_bind, Arr.ret_read, hu]
      rw [ih, ret_rowM]
      by_cases ha : a = i
      · subst ha; simp [I.mem_adj, hu, Bool.or_assoc]
      · simp [ha, hu, Ne.symm ha]

theorem time_rowsM_le (I : AdjList G) (idx : V → Option (Fin n)) (L : List V)
    (C : Fin n → Fin n → Bool) :
    (rowsM I idx L C).time ≤ L.length + 2 * (L.map fun u => G.degree u).sum := by
  induction L generalizing C with
  | nil => simp [rowsM]
  | cons u L ih =>
    rcases hu : idx u with _ | i
    · simp only [rowsM, time_bind, Arr.time_read, Arr.ret_read, hu, List.length_cons,
        List.map_cons, List.sum_cons]
      have := ih C
      omega
    · simp only [rowsM, time_bind, Arr.time_read, Arr.ret_read, hu, time_rowM, I.length_adj,
        List.length_cons, List.map_cons, List.sum_cons]
      have := ih (rowM idx i (I.adj u) C).ret
      omega

/-- **Correctness of the local adjacency matrix**: the returned function answers every
adjacency test between two vertices of `U`. -/
theorem localMatrixM_spec (I : AdjList G) (U : List V) :
    ∀ u ∈ U, ∀ v ∈ U, (localMatrixM I U).ret u v = decide (G.Adj u v) := by
  intro u hu v hv
  set idx := (indexM U (List.finRange U.length) (fun _ => none)).ret with hidx
  have hget : ∀ a k, idx a = some k → U.get k = a :=
    indexM_get U _ _ (by simp)
  have hsome : ∀ a ∈ U, (idx a).isSome := by
    intro a ha
    obtain ⟨k, rfl⟩ := List.get_of_mem ha
    exact indexM_isSome U _ _ _ (Or.inr ⟨k, List.mem_finRange k, rfl⟩)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (hsome u hu)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hsome v hv)
  have hiu := hget u i hi
  have hjv := hget v j hj
  simp only [localMatrixM, ret_bind, ret_pure, ret_steps, Arr.ret_init, ← hidx, hi, hj,
    ret_rowsM, Bool.false_or]
  congr 1
  apply propext
  constructor
  · rintro ⟨u', -, hu', x, hx, hx'⟩
    rw [← hget u' i hu', ← hget x j hx', hiu, hjv] at hx
    exact hx
  · intro h
    exact ⟨u, hu, hi, v, h, hj⟩

/-- Cost of the preprocessing: at most `n + 2|U| + |U|² + 2 ∑_{u ∈ U} deg(u)` steps. -/
theorem time_localMatrixM (I : AdjList G) (U : List V) :
    (localMatrixM I U).time ≤
      Fintype.card V + 2 * U.length + U.length * U.length +
        2 * (U.map fun u => G.degree u).sum := by
  simp only [localMatrixM, time_bind, time_pure, Arr.time_init, time_steps, time_indexM,
    List.length_finRange, I.length_vs]
  have := time_rowsM_le I (indexM U (List.finRange U.length) (fun _ => none)).ret U
    (fun _ _ => false)
  simp only [Arr.ret_init, ret_steps] at this ⊢
  omega

/-- For a duplicate-free list `U`, `∑_{u ∈ U} deg(u) ≤ 2m`. -/
theorem sum_degree_le_of_nodup {U : List V} (hU : U.Nodup) :
    (U.map fun u => G.degree u).sum ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← List.sum_toFinset _ hU]
  exact sum_le_sum_of_subset (subset_univ _)

theorem length_le_card_of_nodup {U : List V} (hU : U.Nodup) : U.length ≤ Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hU]; exact card_le_univ _

/-- **Cost of the local adjacency matrix**: for a duplicate-free list `U`, at most
`3n + |U|² + 4m` steps; hence `O(n + m)` when `|U|² = O(m + 1)`, e.g. for a union of a constant
number of local sets of a claw-free graph (Lemma 2.1). -/
theorem time_localMatrixM_le (I : AdjList G) {U : List V} (hU : U.Nodup) :
    (localMatrixM I U).time ≤ 3 * Fintype.card V + U.length ^ 2 + 4 * G.edgeFinset.card := by
  have h1 := time_localMatrixM I U
  have h2 := sum_degree_le_of_nodup (G := G) hU
  have h3 := length_le_card_of_nodup hU
  rw [sq]; omega

end Matrix

end Cost

end MwssClawFree
