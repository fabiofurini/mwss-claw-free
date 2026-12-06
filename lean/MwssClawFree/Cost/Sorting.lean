import MwssClawFree.Cost.Model
import MwssClawFree.MaxStableTriple

/-!
# Cost of sorting by weight (lines `tr:sortZ`–`tr:sortY` of Algorithm 1)

The verified algorithm sorts a list of vertices by non-increasing weight with
`sortByWeightList w l = l.dedup.mergeSort (fun a b => decide (w b ≤ w a))`
(`MwssClawFree.MaxStableTriple`). This file writes the same computation in the cost model:

* `memM`, `dedupM`: duplicate removal by equality tests on vertex identifiers (one step per test),
  mirroring `List.dedup = List.pwFilter (· ≠ ·)` (the last occurrence of each entry is kept);
* `lengthM`, `splitAtM`, `mergeM`, `mergeSortM`: the merge sort of the core library
  (`List.mergeSort`, which splits a list into its first `⌈k/2⌉` entries and the rest, sorts both
  halves recursively and merges them with `List.merge`), with every list cell visited, every cons
  and every comparison charged.

Main results:

* `ret_sortByWeightListM`: `(sortByWeightListM w l).ret = sortByWeightList w l`;
* `time_mergeSortM_le`: the merge sort performs at most `10 k ⌈log₂ k⌉ + 1` steps on a list of
  length `k`;
* `time_sortByWeightListM_le`: the whole sort costs at most `12 (k² + 1)` steps, the quadratic
  term coming from the duplicate removal by pairwise equality tests (the paper's lists are
  duplicate-free, but the verified function removes duplicates, so this cost is paid). The paper
  only applies the sort to local sets, for which `k² = O(m + 1)` by Lemma 1, so this is enough
  for the bound `O(n + m)` of Proposition 10.

Universe note: the vertex type and the weight type live in `Type` (the monad `TimeM` of the cost
model is universe-monomorphic in its bind, and the computations mix Booleans, numbers and lists of
vertices).
-/

namespace MwssClawFree

open TimeM

namespace Cost

variable {α : Type}

/-! ## Membership test and duplicate removal -/

/-- Membership test `x ∈ l` by a scan with one equality test of vertex identifiers per visited
entry, and one step for reaching the end of the list. -/
def memM [DecidableEq α] (x : α) : List α → TimeM Bool
  | [] => step false
  | y :: l => if x = y then step true else do
      let b ← memM x l
      step b

@[simp] theorem ret_memM [DecidableEq α] (x : α) (l : List α) : (memM x l).ret = decide (x ∈ l) := by
  induction l with
  | nil => simp [memM]
  | cons y l ih =>
    by_cases h : x = y
    · subst h; simp [memM]
    · simp [memM, h, ih]

theorem time_memM_le [DecidableEq α] (x : α) (l : List α) : (memM x l).time ≤ l.length + 1 := by
  induction l with
  | nil => simp [memM]
  | cons y l ih =>
    by_cases h : x = y
    · simp [memM, h]
    · simp [memM, h]; omega

/-- Duplicate removal, mirroring `List.dedup` (which keeps the last occurrence of every entry):
the tail is deduplicated recursively, then the head is kept iff it does not occur in the result
(a scan with `memM`), and one cons is charged when it is kept. -/
def dedupM [DecidableEq α] : List α → TimeM (List α)
  | [] => pure []
  | x :: l => do
    let r ← dedupM l
    let b ← memM x r
    if b then pure r else step (x :: r)

@[simp] theorem ret_dedupM [DecidableEq α] (l : List α) : (dedupM l).ret = l.dedup := by
  induction l with
  | nil => simp [dedupM]
  | cons x l ih =>
    by_cases h : x ∈ l
    · simp [dedupM, ih, h, List.dedup_cons_of_mem h]
    · simp [dedupM, ih, h, List.dedup_cons_of_not_mem h]

theorem time_dedupM_le [DecidableEq α] (l : List α) :
    (dedupM l).time ≤ l.length * (l.length + 2) := by
  induction l with
  | nil => simp [dedupM]
  | cons x l ih =>
    have hm := time_memM_le x (dedupM l).ret
    have hlen : (dedupM l).ret.length ≤ l.length := by
      rw [ret_dedupM]; exact (List.dedup_sublist l).length_le
    simp only [dedupM, time_bind, List.length_cons]
    have hif : (if (memM x (dedupM l).ret).ret = true then (pure (dedupM l).ret : TimeM (List α))
        else step (x :: (dedupM l).ret)).time ≤ 1 := by
      split <;> simp
    nlinarith

/-! ## Merge sort -/

/-- The length of a list, by a scan (one step per cell and one for the end). -/
def lengthM : List α → TimeM ℕ
  | [] => step 0
  | _ :: l => do
    let k ← lengthM l
    step (k + 1)

@[simp] theorem ret_lengthM (l : List α) : (lengthM l).ret = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [lengthM, ih]

@[simp] theorem time_lengthM (l : List α) : (lengthM l).time = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [lengthM, ih]

/-- `List.splitAt k l = (l.take k, l.drop k)`, copying the first `k` cells (one step per cell). -/
def splitAtM : ℕ → List α → TimeM (List α × List α)
  | 0, l => step ([], l)
  | _ + 1, [] => step ([], [])
  | k + 1, x :: l => do
    let p ← splitAtM k l
    step (x :: p.1, p.2)

@[simp] theorem ret_splitAtM (k : ℕ) (l : List α) : (splitAtM k l).ret = (l.take k, l.drop k) := by
  induction k generalizing l with
  | zero => simp [splitAtM]
  | succ k ih =>
    cases l with
    | nil => simp [splitAtM]
    | cons x l => simp [splitAtM, ih]

theorem time_splitAtM_le (k : ℕ) (l : List α) : (splitAtM k l).time ≤ k + 1 := by
  induction k generalizing l with
  | zero => simp [splitAtM]
  | succ k ih =>
    cases l with
    | nil => simp [splitAtM]
    | cons x l => simp [splitAtM]; have := ih l; omega

/-- `List.merge xs ys le`: at every cons-cons step, the comparison `le x y` and the cons are
charged `4` steps (for the sort by weight: two weight reads, one weight comparison, one cons);
reaching an empty list costs one step (the remaining list is linked as it is). -/
def mergeM (le : α → α → Bool) : List α → List α → TimeM (List α)
  | [], ys => step ys
  | x :: xs, [] => step (x :: xs)
  | x :: xs, y :: ys =>
    if le x y then do
      let r ← mergeM le xs (y :: ys)
      steps 4 (x :: r)
    else do
      let r ← mergeM le (x :: xs) ys
      steps 4 (y :: r)
termination_by xs ys => xs.length + ys.length

@[simp] theorem ret_mergeM (le : α → α → Bool) (xs ys : List α) :
    (mergeM le xs ys).ret = xs.merge ys le := by
  match xs, ys with
  | [], ys => simp [mergeM]
  | x :: xs, [] => simp [mergeM]
  | x :: xs, y :: ys =>
    rw [mergeM, List.cons_merge_cons]
    by_cases h : le x y
    · simp only [h, if_true, ret_bind, ret_steps, ret_mergeM le xs (y :: ys)]
    · simp only [h, if_false, Bool.false_eq_true, ret_bind, ret_steps,
        ret_mergeM le (x :: xs) ys]
termination_by xs.length + ys.length

theorem time_mergeM_le (le : α → α → Bool) (xs ys : List α) :
    (mergeM le xs ys).time ≤ 4 * (xs.length + ys.length) + 1 := by
  match xs, ys with
  | [], ys => simp [mergeM]
  | x :: xs, [] => simp [mergeM]
  | x :: xs, y :: ys =>
    rw [mergeM]
    by_cases h : le x y
    · have := time_mergeM_le le xs (y :: ys)
      simp only [h, if_true, time_bind, time_steps, List.length_cons] at this ⊢
      omega
    · have := time_mergeM_le le (x :: xs) ys
      simp only [h, if_false, Bool.false_eq_true, time_bind, time_steps,
        List.length_cons] at this ⊢
      omega
termination_by xs.length + ys.length

/-- The merge sort of the core library (`List.mergeSort`), in the cost model: lists of length at
most one are returned (one step); otherwise the length `k` is computed by a scan, the list is split
into its first `⌈k/2⌉ = (k+1)/2` entries and the rest (`splitAtM`), both halves are sorted
recursively and the results are merged (`mergeM`). The recursive calls are made on the two lists
returned by the split (`p.ret.1`, `p.ret.2`, the values bound by `← p`). -/
def mergeSortM (le : α → α → Bool) : List α → TimeM (List α)
  | [] => step []
  | [a] => step [a]
  | a :: b :: xs =>
    let n := lengthM (a :: b :: xs)
    let p := splitAtM ((n.ret + 1) / 2) (a :: b :: xs)
    do
      let _ ← n
      let _ ← p
      let s₁ ← mergeSortM le p.ret.1
      let s₂ ← mergeSortM le p.ret.2
      mergeM le s₁ s₂
termination_by l => l.length
decreasing_by
  all_goals simp only [ret_splitAtM, ret_lengthM, List.length_take, List.length_drop,
    List.length_cons]
  all_goals omega

@[simp] theorem ret_mergeSortM (le : α → α → Bool) (l : List α) :
    (mergeSortM le l).ret = l.mergeSort le := by
  match l with
  | [] => simp [mergeSortM]
  | [a] => simp [mergeSortM]
  | a :: b :: xs =>
    have h1 : ((a :: b :: xs).take ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp; omega
    have h2 : ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp
    rw [mergeSortM, List.mergeSort]
    simp only [ret_bind, ret_mergeM, ret_splitAtM, ret_lengthM, List.length_cons,
      List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
    rw [ret_mergeSortM le _, ret_mergeSortM le _]
termination_by l.length

/-- One level of the merge sort costs at most `8 k` steps on a list of length `k ≥ 2`. -/
theorem time_mergeSortM_cons_cons (le : α → α → Bool) (a b : α) (xs : List α) :
    (mergeSortM le (a :: b :: xs)).time ≤
      (mergeSortM le ((a :: b :: xs).take ((xs.length + 3) / 2))).time +
      (mergeSortM le ((a :: b :: xs).drop ((xs.length + 3) / 2))).time +
      8 * (xs.length + 2) := by
  rw [mergeSortM]
  simp only [time_bind, time_lengthM, ret_lengthM, ret_splitAtM, ret_mergeSortM, List.length_cons]
  have hs := time_splitAtM_le ((xs.length + 1 + 1 + 1) / 2) (a :: b :: xs)
  have hm := time_mergeM_le le (((a :: b :: xs).take ((xs.length + 1 + 1 + 1) / 2)).mergeSort le)
    (((a :: b :: xs).drop ((xs.length + 1 + 1 + 1) / 2)).mergeSort le)
  simp only [List.length_mergeSort, List.length_take, List.length_drop, List.length_cons] at hm
  have e : (xs.length + 1 + 1 + 1) / 2 = (xs.length + 3) / 2 := rfl
  rw [e] at hs hm ⊢
  have : min ((xs.length + 3) / 2) (xs.length + 2) + (xs.length + 2 - (xs.length + 3) / 2) =
    xs.length + 2 := by omega
  omega

/-- **Running time of the merge sort**: at most `10 k ⌈log₂ k⌉ + 1` steps on a list of length
`k` (an `O(k log k)` comparison sort, as in lines `tr:sortZ`–`tr:sortY`). -/
theorem time_mergeSortM_le (le : α → α → Bool) (l : List α) :
    (mergeSortM le l).time ≤ 10 * l.length * Nat.clog 2 l.length + 1 := by
  match l with
  | [] => simp [mergeSortM]
  | [a] => simp [mergeSortM]
  | a :: b :: xs =>
    have h1 : ((a :: b :: xs).take ((xs.length + 3) / 2)).length < xs.length + 2 := by
      simp; omega
    have h2 : ((a :: b :: xs).drop ((xs.length + 3) / 2)).length < xs.length + 2 := by
      simp
    have ih1 := time_mergeSortM_le le ((a :: b :: xs).take ((xs.length + 3) / 2))
    have ih2 := time_mergeSortM_le le ((a :: b :: xs).drop ((xs.length + 3) / 2))
    have hstep := time_mergeSortM_cons_cons le a b xs
    simp only [List.length_take, List.length_drop, List.length_cons] at ih1 ih2 ⊢
    set k := xs.length + 2 with hk
    have hA : min ((xs.length + 3) / 2) k = (k + 1) / 2 := by omega
    have hB : k - (xs.length + 3) / 2 = k / 2 := by omega
    rw [hA] at ih1
    rw [hB] at ih2
    have hL : Nat.clog 2 k = Nat.clog 2 ((k + 1) / 2) + 1 := by
      have := Nat.clog_of_two_le (b := 2) (n := k) (by norm_num) (by omega)
      simpa using this
    have hmono : Nat.clog 2 (k / 2) ≤ Nat.clog 2 ((k + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    set L := Nat.clog 2 ((k + 1) / 2)
    have e1 : 10 * (k / 2) * Nat.clog 2 (k / 2) ≤ 10 * (k / 2) * L :=
      Nat.mul_le_mul_left _ hmono
    have e2 : (k + 1) / 2 + k / 2 = k := by omega
    rw [hL]
    have e3 : 10 * ((k + 1) / 2) * L + 10 * (k / 2) * L = 10 * k * L := by
      rw [← Nat.add_mul, ← Nat.mul_add, e2]
    nlinarith
termination_by l.length

theorem clog_two_le_self (k : ℕ) : Nat.clog 2 k ≤ k :=
  (Nat.le_pow_iff_clog_le (by norm_num)).1 (Nat.lt_two_pow_self).le

/-- The merge sort costs at most `10 k² + 1` steps. -/
theorem time_mergeSortM_le_sq (le : α → α → Bool) (l : List α) :
    (mergeSortM le l).time ≤ 10 * l.length ^ 2 + 1 := by
  have h := time_mergeSortM_le le l
  have := Nat.mul_le_mul_left (10 * l.length) (clog_two_le_self l.length)
  nlinarith

/-! ## Sorting by weight -/

section Weight

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Lines `tr:sortZ`–`tr:sortY` of **Algorithm 1** (alg:trie) in the cost model: the list sorted by
non-increasing weight, without repetitions, computed exactly as `sortByWeightList` (duplicate
removal, then the merge sort with the comparison `w b ≤ w a`). -/
def sortByWeightListM (w : α → R) (l : List α) [DecidableEq α] : TimeM (List α) := do
  let d ← dedupM l
  mergeSortM (fun a b => decide (w b ≤ w a)) d

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem ret_sortByWeightListM [DecidableEq α] (w : α → R) (l : List α) :
    (sortByWeightListM w l).ret = sortByWeightList w l := by
  simp [sortByWeightListM, sortByWeightList]

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- **Cost of sorting by weight**: at most `12 (k² + 1)` steps on a list of length `k`. -/
theorem time_sortByWeightListM_le [DecidableEq α] (w : α → R) (l : List α) :
    (sortByWeightListM w l).time ≤ 12 * (l.length ^ 2 + 1) := by
  simp only [sortByWeightListM, time_bind]
  have h1 := time_dedupM_le l
  have h2 := time_mergeSortM_le_sq (fun a b => decide (w b ≤ w a)) (dedupM l).ret
  have hlen : (dedupM l).ret.length ≤ l.length := by
    rw [ret_dedupM]; exact (List.dedup_sublist l).length_le
  have h3 : (dedupM l).ret.length ^ 2 ≤ l.length ^ 2 := Nat.pow_le_pow_left hlen 2
  nlinarith

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- On a list of length `k`, sorting by weight costs at most
`k (k + 2) + 10 k ⌈log₂ k⌉ + 1` steps. -/
theorem time_sortByWeightListM_le_log [DecidableEq α] (w : α → R) (l : List α) :
    (sortByWeightListM w l).time ≤
      l.length * (l.length + 2) + 10 * l.length * Nat.clog 2 l.length + 1 := by
  simp only [sortByWeightListM, time_bind]
  have h1 := time_dedupM_le l
  have h2 := time_mergeSortM_le (fun a b => decide (w b ≤ w a)) (dedupM l).ret
  have hlen : (dedupM l).ret.length ≤ l.length := by
    rw [ret_dedupM]; exact (List.dedup_sublist l).length_le
  have h3 : Nat.clog 2 (dedupM l).ret.length ≤ Nat.clog 2 l.length := Nat.clog_mono_right 2 hlen
  have h4 : 10 * (dedupM l).ret.length * Nat.clog 2 (dedupM l).ret.length ≤
      10 * l.length * Nat.clog 2 l.length :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 10 hlen) h3
  omega

end Weight

end Cost

end MwssClawFree
