import MwssClawFree.Cost.Local
import MwssClawFree.Cost.Sorting
import MwssClawFree.MaxStableTriple

/-!
# Running time of Lemma 3, of the candidates `C_1`, `C_2`, `C_3` and of the preparation of `C_4`

This file covers the running-time claims of the following parts of the paper, for the verified
functions of `MwssClawFree.StablePair`, `MwssClawFree.Candidates` and
`MwssClawFree.MaxStableTriple`:

* **Lemma 3** (lem:pair), "if `G` is claw-free, an optimal pair is computed in `O(n + m)` time":
  `optPairM` returns exactly `optPair G w I.vs` (`ret_optPairM`) and performs at most
  `60 (n + m + 1)` steps on a claw-free graph (`lemma3_time_optPairM`).
* **Algorithm 2** (alg:maxtriple), lines `mt:u`, `mt:c1`–`mt:c3` and the proof of Theorem 11
  ("`C_1` costs `O(1)`", "`C_2` and `C_3` cost `O(m + 1)`", after the `O(n)` marking of `N(s)`,
  `N(t)` and the `O(n + m)` preprocessing of Section 2.2): `cand1M`, `cand2M`, `cand3M` return
  exactly `cand1`, `cand2`, `cand3` (`ret_cand1M`, `ret_cand2M`, `ret_cand3M`) in at most
  `11 (n + m + 1)` resp. `60 (n + m + 1)` steps (`time_cand1M_le`, `time_cand2M_le`,
  `time_cand3M_le`), for any two vertices `s, t` of a claw-free graph.
* Lines `mt:partition`, `mt:split` of Algorithm 2 and lines `tr:sortZ`–`tr:sortY` of the two calls
  of Algorithm 1 made by `cand4Trie`: `c4PrepM` computes `â`, `W_T(s,t)`, `F_T(s)`, the sorted
  `F_T(t)`, `Z_1`, `Z_2` exactly as in `cand4Trie`/`cand4TrieAt` (`ret_c4PrepM`,
  `cand4Trie_eq_of_c4PrepM`) in at most `150 (n + m + 1)` steps (`time_c4PrepM_le`), the two calls
  of `ComplementaryTrie` being excluded (they are costed in `MwssClawFree.Cost.Trie`).
* Locality (Section 2.3): `W_T(s,t), F_T(s) ⊆ N(s)` and `F_T(t) ⊆ N(t)`; the list
  `U = W ++ F_T(s) ++ F_T(t)` is duplicate-free with `|U|² ≤ 16m` (`c4_union_nodup`,
  `c4_union_length_sq_le`), so the local adjacency matrix on `U` costs at most `3n + 20m` steps
  (`time_localMatrixM_c4_union_le`); `|W ∪ F_T(s) ∪ F_T(t)|² ≤ 4 (8m + 2)` as a finset
  (`c4_union_card_sq_le`); and `e(W_T(s,t), F_T(t)) ≤ m` (`c4_edges_W_Ft_le`).

## Modelling choices

* Every membership test in `N(h)`, `N(s)`, `N(t)`, `N(â)` is one read of a mark array built by
  `nbrMarksM` (cost `n + deg`), and every adjacency test inside a local set is one read of the
  local adjacency matrix built by `localMatrixM` (Section 2.2). No other adjacency test is made.
* A weight is read with `Arr.read w v` (one step); a comparison or addition of weights is one
  step; a comparison of vertex identifiers combined with Boolean operations is one step.
* Building the returned set `{s, t, u}` or `{s, c, c'}` of three vertices is charged `3` steps.
* All the bounds hold for *any* vertices `s, t` (optimality of the pair is not needed).
-/

namespace MwssClawFree

open Finset TimeM

namespace Cost

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ## Tests read from mark arrays -/

/-- Test `v ≠ h ∧ v ∉ N(h)` with the mark array `A` of `N(h)`: one read, one step. -/
def notNbrTestM (A : V → Bool) (h v : V) : TimeM Bool := do
  let b ← Arr.read A v
  step (decide (v ≠ h) && !b)

/-- Test `x ∈ SF_T = V ∖ (N[s] ∪ N[t])` with the mark arrays `As`, `At` of `N(s)`, `N(t)`: two
reads, one step. -/
def sfTestM (As At : V → Bool) (s t x : V) : TimeM Bool := do
  let a ← Arr.read As x
  let b ← Arr.read At x
  step (decide (x ≠ s) && decide (x ≠ t) && !a && !b)

/-- Test `x ∈ F_T(p) = N(p) ∖ N(q)` with the mark arrays `Ap`, `Aq` of `N(p)`, `N(q)`: two reads,
one step. -/
def ftTestM (Ap Aq : V → Bool) (x : V) : TimeM Bool := do
  let a ← Arr.read Ap x
  let b ← Arr.read Aq x
  step (a && !b)

/-- Test `x ∈ W_T(s,t) = N(s) ∩ N(t)`: two reads, one step. -/
def wtTestM (As At : V → Bool) (x : V) : TimeM Bool := do
  let a ← Arr.read As x
  let b ← Arr.read At x
  step (a && b)

/-- Test `x ∉ N(a)` with the mark array of `N(a)`: one read, one step. -/
def notTestM (A : V → Bool) (x : V) : TimeM Bool := do
  let b ← Arr.read A x
  step (!b)

omit [Fintype V] in
@[simp] theorem time_notNbrTestM (A : V → Bool) (h v : V) : (notNbrTestM A h v).time = 2 := rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem time_ftTestM (Ap Aq : V → Bool) (x : V) : (ftTestM Ap Aq x).time = 3 := rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem time_wtTestM (As At : V → Bool) (x : V) : (wtTestM As At x).time = 3 := rfl
omit [Fintype V] in
@[simp] theorem time_sfTestM (As At : V → Bool) (s t x : V) : (sfTestM As At s t x).time = 3 :=
  rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem time_notTestM (A : V → Bool) (x : V) : (notTestM A x).time = 2 := rfl

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem ret_tfilter_read (A : V → Bool) (l : List V) : (tfilter (Arr.read A) l).ret = l.filter A :=
  ret_tfilter _ _ l fun _ _ => rfl

omit [DecidableRel G.Adj] in
/-- A filter of the vertex list with a test of cost at most `c` costs at most `(c + 1) n`. -/
theorem time_tfilter_vs_le (I : AdjList G) (p : V → TimeM Bool) (c : ℕ)
    (h : ∀ x, (p x).time ≤ c) : (tfilter p I.vs).time ≤ (c + 1) * Fintype.card V := by
  rw [← I.length_vs]; exact time_tfilter_le p c I.vs fun x _ => h x

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem time_tfilter_read_le (A : V → Bool) (l : List V) :
    (tfilter (Arr.read A) l).time ≤ 2 * l.length :=
  time_tfilter_le _ 1 l fun _ _ => le_of_eq rfl

omit [Fintype V] [DecidableEq V] [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem time_targmax_read_le (w : V → R) (acc : Option V) (l : List V) :
    (targmax (Arr.read w) acc l).time ≤ 3 * l.length :=
  time_targmax_le _ 1 (fun _ => le_of_eq rfl) acc l

omit [DecidableEq V] in
theorem degree_le_card (v : V) : G.degree v ≤ Fintype.card V := (G.degree_lt_card_verts v).le

/-! ## Lemma 3: the optimal pair -/

/-- The proof of **Lemma 3** (lem:pair), after the choice of a heaviest vertex `h`: the mark array
of `N(h)` (`O(n)`), a scan for a heaviest vertex `h'` of `V ∖ N[h]` (`O(n)`), the list of `N(h)`
(`O(n)`), the adjacency matrix of the local set `N(h)` (Section 2.2, `O(n + m)`), the scan of the
pairs of `N(h)` for a heaviest stable one (`O(|N(h)|²) = O(m + 1)` by Lemma 1), and the heavier of
the two candidates. -/
def optPairAtM (I : AdjList G) (w : V → R) (h : V) : TimeM (Option (V × V)) := do
  let A ← nbrMarksM I h
  let nonN ← tfilter (notNbrTestM A h) I.vs
  let oh' ← targmax (Arr.read w) none nonN
  let c₁ ← step (oh'.map fun h' => (h, h'))
  let Nh ← tfilter (Arr.read A) I.vs
  let M ← localMatrixM I Nh
  let c₂ ← heaviestPairM M w Nh
  bestOfM (pairWeightM w) [c₁, c₂]

/-- **Lemma 3** (lem:pair), the algorithm `optPair` in the cost model: a scan for the first
heaviest vertex `h` (`targmax`, as `List.argmax`), then `optPairAtM`. -/
def optPairM (I : AdjList G) (w : V → R) : TimeM (Option (V × V)) := do
  let oh ← targmax (Arr.read w) none I.vs
  match oh with
  | none => pure none
  | some h => optPairAtM I w h

omit [IsOrderedAddMonoid R] in
theorem ret_optPairAtM (I : AdjList G) (w : V → R) (h : V) :
    (optPairAtM I w h).ret =
      bestOf (fun p : V × V => w p.1 + w p.2)
        [((I.vs.filter (fun v => v ≠ h ∧ ¬ G.Adj h v)).argmax w).map (fun h' => (h, h')),
          heaviestPair G w (I.vs.filter (G.Adj h))] := by
  simp only [optPairAtM, ret_bind, ret_step]
  rw [ret_bestOfM (pairWeightM w) (fun p => w p.1 + w p.2) (fun _ => rfl)]
  have e1 : (tfilter (notNbrTestM (nbrMarksM I h).ret h) I.vs).ret =
      I.vs.filter (fun v => v ≠ h ∧ ¬ G.Adj h v) :=
    ret_tfilter _ _ _ fun v _ => by simp [notNbrTestM]
  have e2 : (tfilter (Arr.read (nbrMarksM I h).ret) I.vs).ret = I.vs.filter (G.Adj h) := by
    rw [ret_tfilter_read, ret_nbrMarksM]
  rw [e1, e2, ret_targmax_none (Arr.read w) w (fun _ => rfl),
    ret_heaviestPairM _ w _ (localMatrixM_spec I _)]

omit [IsOrderedAddMonoid R] in
/-- **Lemma 3** (lem:pair): `optPairM` computes exactly the verified function `optPair`. -/
theorem ret_optPairM (I : AdjList G) (w : V → R) : (optPairM I w).ret = optPair G w I.vs := by
  simp only [optPairM, ret_bind]
  rw [ret_targmax_none (Arr.read w) w (fun _ => rfl)]
  unfold optPair
  cases I.vs.argmax w with
  | none => rfl
  | some h => exact ret_optPairAtM I w h

omit [IsOrderedAddMonoid R] in
theorem time_optPairAtM_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (h : V) :
    (optPairAtM I w h).time ≤ 14 * Fintype.card V + 52 * G.edgeFinset.card + 17 := by
  simp only [optPairAtM, time_bind, time_step, ret_step]
  set A := (nbrMarksM I h).ret with hA
  set n := Fintype.card V
  have t1 := time_nbrMarksM_le I h
  have t1' := degree_le_card (G := G) h
  have t2 := time_tfilter_vs_le I (notNbrTestM A h) 2 fun _ => le_of_eq rfl
  have t3 := time_targmax_read_le w none (tfilter (notNbrTestM A h) I.vs).ret
  have t3' := length_ret_tfilter_le (notNbrTestM A h) I.vs
  have t4 := time_tfilter_vs_le I (Arr.read A) 1 fun _ => le_of_eq rfl
  set Nh := (tfilter (Arr.read A) I.vs).ret with hNh
  have hNh' : Nh = I.vs.filter (G.Adj h) := by rw [hNh, ret_tfilter_read, hA, ret_nbrMarksM]
  have hnd : Nh.Nodup := hNh' ▸ I.vs_nodup.filter _
  have hadj : ∀ x ∈ Nh, G.Adj h x := fun x hx => by
    rw [hNh'] at hx; simpa using (List.mem_filter.1 hx).2
  have hk2 := length_sq_le_of_adj hG hnd hadj
  have hk := length_le_card_of_nodup hnd
  have t5 := time_localMatrixM_le I hnd
  have t6 := time_heaviestPairM_le (localMatrixM I Nh).ret w Nh
  have t7 := time_bestOfM_le (pairWeightM w) 3 (fun _ => le_of_eq rfl)
    [((targmax (Arr.read w) none (tfilter (notNbrTestM A h) I.vs).ret).ret.map fun h' => (h, h')),
      (heaviestPairM (localMatrixM I Nh).ret w Nh).ret]
  have hlen : I.vs.length = n := I.length_vs
  simp only [List.length_cons, List.length_nil] at t7
  rw [hlen] at t3'
  nlinarith

omit [IsOrderedAddMonoid R] in
/-- **Lemma 3** (lem:pair), running time: on a claw-free graph with `n` vertices and `m` edges,
given by adjacency lists, `optPairM` (which returns exactly `optPair G w I.vs`, `ret_optPairM`)
performs at most `60 (n + m + 1)` unit-cost steps. -/
theorem lemma3_time_optPairM (hG : ClawFree G) (I : AdjList G) (w : V → R) :
    (optPairM I w).time ≤ 60 * (Fintype.card V + G.edgeFinset.card + 1) := by
  simp only [optPairM, time_bind]
  have t0 := time_targmax_read_le w none I.vs
  rw [I.length_vs] at t0
  cases (targmax (Arr.read w) none I.vs).ret with
  | none => simp only [time_pure]; omega
  | some h =>
    have := time_optPairAtM_le hG I w h
    simp only; omega

/-! ## The candidates `C_1`, `C_2`, `C_3` -/

/-- Lines `mt:u` and `mt:c1` of **Algorithm 2**, with the mark arrays `As`, `At` of `N(s)`,
`N(t)`: a scan of the vertices for `SF_T` (two reads per vertex), a scan for a heaviest vertex `u`
of `SF_T`, and the triple `{s, t, u}`. -/
def cand1AtM (As At : V → Bool) (vs : List V) (w : V → R) (s t : V) :
    TimeM (Option (Finset V)) := do
  let sf ← tfilter (sfTestM As At s t) vs
  let ou ← targmax (Arr.read w) none sf
  steps 3 (ou.map fun u => ({s, t, u} : Finset V))

/-- Candidate `C_1` in the cost model: the mark arrays of `N(s)`, `N(t)` (the marking of Step 1
of the proof of Theorem 11), then `cand1AtM`. -/
def cand1M (I : AdjList G) (w : V → R) (s t : V) : TimeM (Option (Finset V)) := do
  let As ← nbrMarksM I s
  let At ← nbrMarksM I t
  cand1AtM As At I.vs w s t

/-- Lines `mt:c2` (and `mt:c3`) of **Algorithm 2**, given the list `ft` of `F_T(t)` and a matrix
`M` answering the adjacency tests inside it: a heaviest pair `{c, c'}` of `F_T(t)` by the scan of
its pairs, and the triple `{s, c, c'}`. -/
def cand2CoreM (M : V → V → Bool) (ft : List V) (w : V → R) (s : V) :
    TimeM (Option (Finset V)) := do
  let op ← heaviestPairM M w ft
  steps 3 ((op.map fun p => ({p.1, p.2} : Finset V)).map (insert s))

/-- Candidate `C_2` in the cost model: the mark arrays of `N(s)`, `N(t)`, the list of `F_T(t)` by
a scan of the vertices, the adjacency matrix of the local set `F_T(t) ⊆ N(t)` (Section 2.2), and
`cand2CoreM`. -/
def cand2M (I : AdjList G) (w : V → R) (s t : V) : TimeM (Option (Finset V)) := do
  let As ← nbrMarksM I s
  let At ← nbrMarksM I t
  let ft ← tfilter (ftTestM At As) I.vs
  let M ← localMatrixM I ft
  cand2CoreM M ft w s

/-- Candidate `C_3` in the cost model: `C_2` with the roles of `s` and `t` exchanged (as
`cand3 = cand2` with `s`, `t` exchanged). -/
def cand3M (I : AdjList G) (w : V → R) (s t : V) : TimeM (Option (Finset V)) := cand2M I w t s

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem ret_cand1M (I : AdjList G) (w : V → R) (s t : V) :
    (cand1M I w s t).ret = cand1 G w I.vs s t := by
  simp only [cand1M, cand1AtM, ret_bind, ret_steps]
  rw [ret_tfilter _ (fun x => decide (x ∈ SFT G s t)) _ fun x _ => ?_,
    ret_targmax_none (Arr.read w) w (fun _ => rfl)]
  · rfl
  · simp [sfTestM, mem_SFT, Bool.and_assoc]

omit [IsOrderedAddMonoid R] in
theorem ret_cand2M (I : AdjList G) (w : V → R) (s t : V) :
    (cand2M I w s t).ret = cand2 G w I.vs s t := by
  simp only [cand2M, cand2CoreM, ret_bind, ret_steps]
  have e : (tfilter (ftTestM (nbrMarksM I t).ret (nbrMarksM I s).ret) I.vs).ret =
      I.vs.filter (· ∈ FT G t s) := ret_tfilter _ _ _ fun x _ => by simp [ftTestM]
  rw [ret_heaviestPairM _ w _ (localMatrixM_spec I _), e]
  rfl

omit [IsOrderedAddMonoid R] in
theorem ret_cand3M (I : AdjList G) (w : V → R) (s t : V) :
    (cand3M I w s t).ret = cand3 G w I.vs s t := ret_cand2M I w t s

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- **Candidate `C_1`**, running time: at most `11 (n + m + 1)` steps (`O(n)`), for any `s, t`. -/
theorem time_cand1M_le (I : AdjList G) (w : V → R) (s t : V) :
    (cand1M I w s t).time ≤ 11 * (Fintype.card V + G.edgeFinset.card + 1) := by
  simp only [cand1M, cand1AtM, time_bind, time_steps]
  have t1 := time_nbrMarksM_le I s
  have t2 := time_nbrMarksM_le I t
  have d1 := degree_le_card (G := G) s
  have d2 := degree_le_card (G := G) t
  have t3 := time_tfilter_vs_le I (sfTestM (nbrMarksM I s).ret (nbrMarksM I t).ret s t) 3
    fun _ => le_of_eq rfl
  have t4 := time_targmax_read_le w none
    (tfilter (sfTestM (nbrMarksM I s).ret (nbrMarksM I t).ret s t) I.vs).ret
  have t5 := length_ret_tfilter_le (sfTestM (nbrMarksM I s).ret (nbrMarksM I t).ret s t) I.vs
  rw [I.length_vs] at t5
  omega

omit [Fintype V] [IsOrderedAddMonoid R] in
theorem time_cand2CoreM_le (M : V → V → Bool) (ft : List V) (w : V → R) (s : V) :
    (cand2CoreM M ft w s).time ≤ 11 * (ft.length * ft.length) + ft.length + 3 := by
  simp only [cand2CoreM, time_bind, time_steps]
  have := time_heaviestPairM_le M w ft
  omega

omit [IsOrderedAddMonoid R] in
/-- **Candidate `C_2`**, running time: at most `60 (n + m + 1)` steps on a claw-free graph, for
any `s, t` (`F_T(t) ⊆ N(t)` is local, so it has `O(m + 1)` pairs by Lemma 1). -/
theorem time_cand2M_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (s t : V) :
    (cand2M I w s t).time ≤ 60 * (Fintype.card V + G.edgeFinset.card + 1) := by
  simp only [cand2M, time_bind]
  set As := (nbrMarksM I s).ret with hAs
  set At := (nbrMarksM I t).ret with hAt
  have t1 := time_nbrMarksM_le I s
  have t2 := time_nbrMarksM_le I t
  have d1 := degree_le_card (G := G) s
  have d2 := degree_le_card (G := G) t
  have t3 := time_tfilter_vs_le I (ftTestM At As) 3 fun _ => le_of_eq rfl
  set ft := (tfilter (ftTestM At As) I.vs).ret with hft
  have hft' : ft = I.vs.filter (· ∈ FT G t s) :=
    ret_tfilter _ _ _ fun x _ => by simp [hAs, hAt, ftTestM]
  have hnd : ft.Nodup := hft' ▸ I.vs_nodup.filter _
  have hadj : ∀ x ∈ ft, G.Adj t x := fun x hx => by
    rw [hft'] at hx; simpa using (mem_FT.1 (by simpa using (List.mem_filter.1 hx).2)).1
  have hk2 := length_sq_le_of_adj hG hnd hadj
  have hk := length_le_card_of_nodup hnd
  have t4 := time_localMatrixM_le I hnd
  have t5 := time_cand2CoreM_le (localMatrixM I ft).ret ft w s
  nlinarith

omit [IsOrderedAddMonoid R] in
/-- **Candidate `C_3`**, running time: at most `60 (n + m + 1)` steps on a claw-free graph. -/
theorem time_cand3M_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (s t : V) :
    (cand3M I w s t).time ≤ 60 * (Fintype.card V + G.edgeFinset.card + 1) :=
  time_cand2M_le hG I w t s

/-! ## The preparation of `C_4` (lines `mt:partition`, `mt:split`, `tr:sortZ`–`tr:sortY`) -/

/-- After the choice of `â` (lines `mt:split` of Algorithm 2 and `tr:sortZ`–`tr:sortY` of the two
calls of Algorithm 1): the mark array of `N(â)`, the lists of `F_T(s)` and `F_T(t)` by scans of
the vertices, `Z_1 = F_T(s) ∩ N(â)` and `Z_2 = F_T(s) ∖ N(â)` by scans of `F_T(s)`, and the sorts
of `F_T(t)`, `Z_1`, `Z_2` by non-increasing weight. -/
def c4PrepAtM (I : AdjList G) (w : V → R) (As At : V → Bool) (W : List V) (a : V) :
    TimeM (Option (V × List V × List V × List V × List V × List V)) := do
  let Aa ← nbrMarksM I a
  let Fs ← tfilter (ftTestM As At) I.vs
  let Ft₀ ← tfilter (ftTestM At As) I.vs
  let Ft ← sortByWeightListM w Ft₀
  let Z₁₀ ← tfilter (Arr.read Aa) Fs
  let Z₁ ← sortByWeightListM w Z₁₀
  let Z₂₀ ← tfilter (notTestM Aa) Fs
  let Z₂ ← sortByWeightListM w Z₂₀
  pure (some (a, W, Fs, Ft, Z₁, Z₂))

/-- The preparation of the two calls of `ComplementaryTrie` made by `cand4Trie` (lines
`mt:partition`, `mt:c4`, `mt:split` of **Algorithm 2** and lines `tr:sortZ`–`tr:sortY` of
**Algorithm 1**): the mark arrays of `N(s)`, `N(t)`, the list `W` of `W_T(s,t)` by a scan of the
vertices; if it is empty, `C_4` is undefined (`none`); otherwise `â` is its first vertex (as in
`cand4Trie`) and `c4PrepAtM` returns `(â, W, F_T(s), sorted F_T(t), sorted Z_1, sorted Z_2)`. -/
def c4PrepM (I : AdjList G) (w : V → R) (s t : V) :
    TimeM (Option (V × List V × List V × List V × List V × List V)) := do
  let As ← nbrMarksM I s
  let At ← nbrMarksM I t
  let W ← tfilter (wtTestM As At) I.vs
  match W with
  | [] => pure none
  | a :: _ => c4PrepAtM I w As At W a

/-- The value computed by `c4PrepM`, written with the filters of `cand4TrieAt`. -/
def c4PrepSpec (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → R) (vs : List V) (s t : V) :
    Option (V × List V × List V × List V × List V × List V) :=
  match vs.filter (· ∈ WT G s t) with
  | [] => none
  | a :: _ => some (a, vs.filter (· ∈ WT G s t), vs.filter (· ∈ FT G s t),
      sortByWeightList w (vs.filter (· ∈ FT G t s)),
      sortByWeightList w ((vs.filter (· ∈ FT G s t)).filter fun v => G.Adj a v),
      sortByWeightList w ((vs.filter (· ∈ FT G s t)).filter fun v => ¬ G.Adj a v))

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem ret_c4PrepM (I : AdjList G) (w : V → R) (s t : V) :
    (c4PrepM I w s t).ret = c4PrepSpec G w I.vs s t := by
  simp only [c4PrepM, ret_bind]
  have eW : (tfilter (wtTestM (nbrMarksM I s).ret (nbrMarksM I t).ret) I.vs).ret =
      I.vs.filter (· ∈ WT G s t) := ret_tfilter _ _ _ fun x _ => by simp [wtTestM]
  rw [eW]
  unfold c4PrepSpec
  cases I.vs.filter (· ∈ WT G s t) with
  | nil => rfl
  | cons a rest =>
    simp only [c4PrepAtM, ret_bind, ret_pure, ret_sortByWeightListM]
    have eFs : (tfilter (ftTestM (nbrMarksM I s).ret (nbrMarksM I t).ret) I.vs).ret =
        I.vs.filter (· ∈ FT G s t) := ret_tfilter _ _ _ fun x _ => by simp [ftTestM]
    have eFt : (tfilter (ftTestM (nbrMarksM I t).ret (nbrMarksM I s).ret) I.vs).ret =
        I.vs.filter (· ∈ FT G t s) := ret_tfilter _ _ _ fun x _ => by simp [ftTestM]
    have eZ : ∀ l, (tfilter (notTestM (fun u => decide (G.Adj a u))) l).ret =
        l.filter (fun v => decide (¬ G.Adj a v)) :=
      fun l => ret_tfilter _ _ _ fun x _ => by simp [notTestM]
    rw [eFs, eFt, ret_tfilter_read, ret_nbrMarksM, eZ]

omit [IsOrderedAddMonoid R] in
/-- The candidate `C_4` of Algorithm 2 (`cand4Trie`) is obtained from the output of `c4PrepM` by
the two calls of `ComplementaryTrie` (line `mt:calls`) and a heaviest returned triple (lines
`mt:c4set`–`mt:c4get`). -/
theorem cand4Trie_eq_of_c4PrepM (I : AdjList G) (w : V → R) (s t : V) :
    cand4Trie G w I.vs s t =
      match (c4PrepM I w s t).ret with
      | none => none
      | some (_, W, _, Ft, Z₁, Z₂) =>
        bestOf (wt w) [(complementaryTrie G w W Ft Z₁).map tripleSet,
          (complementaryTrie G w W Ft Z₂).map tripleSet] := by
  rw [ret_c4PrepM]
  unfold cand4Trie c4PrepSpec cand4TrieAt
  cases I.vs.filter (· ∈ WT G s t) <;> rfl

/-! ### Locality -/

omit [Fintype V] [DecidableEq V] [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem length_sortByWeightList_le (w : V → R) (l : List V) [DecidableEq V] :
    (sortByWeightList w l).length ≤ l.length := by
  rw [sortByWeightList, List.length_mergeSort]; exact (List.dedup_sublist l).length_le

theorem WT_subset_nbhd (s t : V) : WT G s t ⊆ nbhd G s := inter_subset_left
theorem FT_subset_nbhd (s t : V) : FT G s t ⊆ nbhd G s := sdiff_subset

/-- `W_T(s,t)`, `F_T(s)`, `F_T(t)` are local sets: `W_T(s,t) ∪ F_T(s) ⊆ N[s]`,
`F_T(t) ⊆ N[t]` (Section 2.3). -/
theorem c4_sets_local (s t : V) :
    WT G s t ∪ FT G s t ⊆ cnbhd G s ∧ FT G t s ⊆ cnbhd G t :=
  ⟨union_subset ((WT_subset_nbhd s t).trans (subset_insert _ _))
      ((FT_subset_nbhd s t).trans (subset_insert _ _)),
    (FT_subset_nbhd t s).trans (subset_insert _ _)⟩

/-- `|W_T(s,t) ∪ F_T(s) ∪ F_T(t)|² ≤ 4 (8m + 2)` in a claw-free graph (a union of two local
sets, Lemma 1). -/
theorem c4_union_card_sq_le (hG : ClawFree G) (s t : V) :
    (WT G s t ∪ FT G s t ∪ FT G t s).card ^ 2 ≤ 4 * (8 * G.edgeFinset.card + 2) := by
  have h := union_local_card_sq_le hG {s, t} (U := WT G s t ∪ FT G s t ∪ FT G t s) (by
    intro x hx
    simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    rcases mem_union.1 hx with hx | hx
    · exact Or.inl ((c4_sets_local s t).1 hx)
    · exact Or.inr ((c4_sets_local s t).2 hx))
  have hc : ({s, t} : Finset V).card ≤ 2 := card_le_two
  have : ({s, t} : Finset V).card ^ 2 ≤ 4 := by
    calc _ ≤ 2 ^ 2 := Nat.pow_le_pow_left hc 2
      _ = 4 := by norm_num
  exact h.trans (Nat.mul_le_mul_right _ this)

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- The list `U = W ++ F_T(s) ++ F_T(t)` (with `F_T(t)` sorted as in `cand4TrieAt`) has no
repetition: the three sets are pairwise disjoint and the vertex list has no repetition. -/
theorem c4_union_nodup (I : AdjList G) (w : V → R) (s t : V) :
    (I.vs.filter (· ∈ WT G s t) ++ I.vs.filter (· ∈ FT G s t) ++
      sortByWeightList w (I.vs.filter (· ∈ FT G t s))).Nodup := by
  have hsort : (sortByWeightList w (I.vs.filter (· ∈ FT G t s))).Nodup := by
    unfold sortByWeightList
    exact (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)
  have hmem : ∀ x, x ∈ sortByWeightList w (I.vs.filter (· ∈ FT G t s)) → x ∈ FT G t s := by
    intro x hx
    unfold sortByWeightList at hx
    rw [List.mem_mergeSort, List.mem_dedup, List.mem_filter] at hx
    simpa using hx.2
  refine List.Nodup.append (List.Nodup.append (I.vs_nodup.filter _) (I.vs_nodup.filter _) ?_)
    hsort ?_
  · intro x hx hx'
    simp only [List.mem_filter, decide_eq_true_eq, mem_WT, mem_FT] at hx hx'
    exact hx'.2.2 hx.2.2
  · intro x hx hx'
    have := mem_FT.1 (hmem x hx')
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, mem_WT, mem_FT] at hx
    rcases hx with hx | hx
    · exact this.2 hx.2.1
    · exact this.2 hx.2.1

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- `|U|² ≤ 16m` for the list `U = W ++ F_T(s) ++ F_T(t)` of a claw-free graph: `W ++ F_T(s)` is a
duplicate-free list of neighbours of `s`, and `F_T(t)` of neighbours of `t` (Lemma 1). -/
theorem c4_union_length_sq_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (s t : V) :
    (I.vs.filter (· ∈ WT G s t) ++ I.vs.filter (· ∈ FT G s t) ++
      sortByWeightList w (I.vs.filter (· ∈ FT G t s))).length ^ 2 ≤ 16 * G.edgeFinset.card := by
  have hnd := c4_union_nodup I w s t
  have h1 : (I.vs.filter (· ∈ WT G s t) ++ I.vs.filter (· ∈ FT G s t)).length ≤ G.degree s := by
    refine length_le_degree_of_adj (List.Nodup.of_append_left hnd) fun x hx => ?_
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, mem_WT, mem_FT] at hx
    rcases hx with hx | hx
    · exact hx.2.1
    · exact hx.2.1
  have h2 : (I.vs.filter (· ∈ FT G t s)).length ≤ G.degree t := by
    refine length_le_degree_of_adj (I.vs_nodup.filter _) fun x hx => ?_
    simp only [List.mem_filter, decide_eq_true_eq, mem_FT] at hx
    exact hx.2.1
  have h3 := length_sortByWeightList_le w (I.vs.filter (· ∈ FT G t s))
  have e1 := lemma1_degree_sq_le hG s
  have e2 := lemma1_degree_sq_le hG t
  rw [List.length_append]
  set a := (I.vs.filter (· ∈ WT G s t) ++ I.vs.filter (· ∈ FT G s t)).length
  set b := (sortByWeightList w (I.vs.filter (· ∈ FT G t s))).length
  have hb : b ≤ G.degree t := h3.trans h2
  have : (a + b) ^ 2 ≤ (G.degree s + G.degree t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- The adjacency matrix of `U = W ++ F_T(s) ++ F_T(t)` (line `tr:adj` of Algorithm 1 for the two
calls of line `mt:calls`, or line `mt:adj` of Algorithm 2) costs at most `3n + 20m` steps on a
claw-free graph (Section 2.2 with Lemma 1). -/
theorem time_localMatrixM_c4_union_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (s t : V) :
    (localMatrixM I (I.vs.filter (· ∈ WT G s t) ++ I.vs.filter (· ∈ FT G s t) ++
      sortByWeightList w (I.vs.filter (· ∈ FT G t s)))).time ≤
      3 * Fintype.card V + 20 * G.edgeFinset.card := by
  have := time_localMatrixM_le I (c4_union_nodup I w s t)
  have := c4_union_length_sq_le hG I w s t
  omega

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
/-- If `A` and `B` are disjoint, the number `e(A, B)` of edges with one end in `A` and the other
in `B` is at most `m`. -/
theorem card_edges_between_le [Fintype V] [DecidableRel G.Adj] [DecidableEq V] {A B : Finset V}
    (hAB : Disjoint A B) :
    ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card ≤ G.edgeFinset.card := by
  refine card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp => ?_) ?_
  · simp only [mem_filter] at hp
    simpa using hp.2
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
    simp only [coe_filter, Set.mem_setOf_eq, mem_product] at hp hp'
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
    rcases he with he | ⟨rfl, rfl⟩
    · exact Prod.ext he.1 he.2
    · exact (disjoint_left.1 hAB hp.1.1 hp'.1.2).elim

/-- `e(W_T(s,t), F_T(t)) ≤ m` (proof of Proposition 10, for the two calls of line `mt:calls`). -/
theorem c4_edges_W_Ft_le (s t : V) :
    ((WT G s t ×ˢ FT G t s).filter (fun p => G.Adj p.1 p.2)).card ≤ G.edgeFinset.card := by
  refine card_edges_between_le (disjoint_left.2 fun x hx hx' => ?_)
  exact (mem_FT.1 hx').2 (mem_WT.1 hx).1

/-! ### Cost of the preparation -/

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem time_c4PrepAtM_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (s t : V) (W : List V)
    (a : V) :
    (c4PrepAtM I w (nbrMarksM I s).ret (nbrMarksM I t).ret W a).time ≤
      18 * Fintype.card V + 144 * G.edgeFinset.card + 36 := by
  simp only [c4PrepAtM, time_bind, time_pure]
  set As := (nbrMarksM I s).ret with hAs
  set At := (nbrMarksM I t).ret with hAt
  set Aa := (nbrMarksM I a).ret with hAa
  have t1 := time_nbrMarksM_le I a
  have d1 := degree_le_card (G := G) a
  have t2 := time_tfilter_vs_le I (ftTestM As At) 3 fun _ => le_of_eq rfl
  have t3 := time_tfilter_vs_le I (ftTestM At As) 3 fun _ => le_of_eq rfl
  set Fs := (tfilter (ftTestM As At) I.vs).ret with hFs
  set Ft₀ := (tfilter (ftTestM At As) I.vs).ret with hFt₀
  have hFs' : Fs = I.vs.filter (· ∈ FT G s t) :=
    ret_tfilter _ _ _ fun x _ => by simp [hAs, hAt, ftTestM]
  have hFt₀' : Ft₀ = I.vs.filter (· ∈ FT G t s) :=
    ret_tfilter _ _ _ fun x _ => by simp [hAs, hAt, ftTestM]
  have kFs : Fs.length ^ 2 ≤ 4 * G.edgeFinset.card := by
    refine length_sq_le_of_adj (v := s) hG (hFs' ▸ I.vs_nodup.filter _) fun x hx => ?_
    rw [hFs'] at hx; simp only [List.mem_filter, decide_eq_true_eq, mem_FT] at hx; exact hx.2.1
  have kFt : Ft₀.length ^ 2 ≤ 4 * G.edgeFinset.card := by
    refine length_sq_le_of_adj (v := t) hG (hFt₀' ▸ I.vs_nodup.filter _) fun x hx => ?_
    rw [hFt₀'] at hx; simp only [List.mem_filter, decide_eq_true_eq, mem_FT] at hx; exact hx.2.1
  have lFs : Fs.length ≤ Fintype.card V := I.length_vs ▸ length_ret_tfilter_le _ _
  have s1 := time_sortByWeightListM_le w Ft₀
  have t4 := time_tfilter_read_le Aa Fs
  have l4 := length_ret_tfilter_le (Arr.read Aa) Fs
  have s2 := time_sortByWeightListM_le w (tfilter (Arr.read Aa) Fs).ret
  have t5 := time_tfilter_le (notTestM Aa) 2 Fs fun _ _ => le_of_eq rfl
  have l5 := length_ret_tfilter_le (notTestM Aa) Fs
  have s3 := time_sortByWeightListM_le w (tfilter (notTestM Aa) Fs).ret
  have q4 : (tfilter (Arr.read Aa) Fs).ret.length ^ 2 ≤ Fs.length ^ 2 := Nat.pow_le_pow_left l4 2
  have q5 : (tfilter (notTestM Aa) Fs).ret.length ^ 2 ≤ Fs.length ^ 2 := Nat.pow_le_pow_left l5 2
  nlinarith

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- **Preparation of `C_4`**, running time: on a claw-free graph, `c4PrepM` (which computes the
lists `W_T(s,t)`, `F_T(s)`, sorted `F_T(t)`, sorted `Z_1`, sorted `Z_2` exactly as `cand4Trie`,
`ret_c4PrepM`) performs at most `150 (n + m + 1)` steps, for any `s, t`. -/
theorem time_c4PrepM_le (hG : ClawFree G) (I : AdjList G) (w : V → R) (s t : V) :
    (c4PrepM I w s t).time ≤ 150 * (Fintype.card V + G.edgeFinset.card + 1) := by
  simp only [c4PrepM, time_bind]
  have t1 := time_nbrMarksM_le I s
  have t2 := time_nbrMarksM_le I t
  have d1 := degree_le_card (G := G) s
  have d2 := degree_le_card (G := G) t
  have t3 := time_tfilter_vs_le I (wtTestM (nbrMarksM I s).ret (nbrMarksM I t).ret) 3
    fun _ => le_of_eq rfl
  cases (tfilter (wtTestM (nbrMarksM I s).ret (nbrMarksM I t).ret) I.vs).ret with
  | nil => simp only [time_pure]; omega
  | cons a rest =>
    have := time_c4PrepAtM_le hG I w s t (a :: rest) a
    simp only; omega

end Cost

end MwssClawFree
