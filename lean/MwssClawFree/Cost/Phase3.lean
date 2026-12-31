import MwssClawFree.Cost.Reconstruction
import MwssClawFree.CompositionIdentityProof

/-!
# Phase III: the recombination matching and the reconstruction, in the cost model

Paper objects covered (Section 5, proofs of Lemma 5.2 and of Theorem 5.4, `thm:global-real`):

* the replacement weights `w*`, computed from the optimal values of the boundary variants in
  constant time per replacement vertex (`NS21Output.weightsM`, Proposition 5.1 (iii), Lemma 5.2);
* "we discard the vertices of `G*` of weight zero": the root edges of weight zero are filtered out
  (`filterRevM`), and the vertices that become isolated are deleted (`NS21Output.nonIsolatedM`),
  which gives the positive root `H⁺`;
* "we then remove the parallel edges of `H⁺`" (`Multigraph.removeParallelM` of
  `MwssClawFree.Cost.Matching`), giving the simple graph `H̄`;
* one call of a maximum-weight matching algorithm on `H̄` (any algorithm `mat : MatchAlg R`; for
  Theorem 5.4 it is the algorithm of [GMG86], `GMG86Spec`); the construction of `H̄` and the
  reconstruction are also available separately (`NS21Output.phase3PrepM`,
  `NS21Output.phase3FinishM`), for the algorithm of Corollary 5.5, which makes one matching call
  for all the components;
* the reconstruction: the variant selected for every strip (`NS21Output.selectM`) and the union of
  the stored maximum-weight stable sets of the selected variants (`NS21Output.unionM`).

Results:

* `NS21Output.phase3M_isMWSS`: if the values and stable sets of Phase II are correct and the
  matching algorithm returns maximum-weight matchings of simple graphs (P3), the result is a
  maximum-weight stable set of `G`. The reconstruction is proved (`StripComposition.recon_isMWSS`);
* `NS21Output.cardBound`: every maximum-weight matching of `H̄` has at most `α(G)` edges (Corollary
  5.3, proved in `MwssClawFree.CompositionIdentityProof`, applied to `H̄`, whose edges are edges of `H⁺`);
* `NS21Output.simple_bar`, `NS21Output.nV_bar_le`, `NS21Output.nE_bar_le`: `H̄` is simple, with at
  most `3n` vertices and `3n` edges;
* `NS21Output.time_phase3M_le`: Phase III takes `O(n)` steps plus the time of the matching call.

## Modelling choices

* The matching returned by `mat` is a `Finset` of root edges, stored as the list of its edges; the
  test "`x` is in the matching" costs one step, after a membership array indexed by all the
  replacement vertices (at most `3k` cells) has been built and charged (`selectM`).
* Computing `w*(g)` from the at most four stored values of its strip, and the index of the selected
  variant, is charged six steps (one read, at most two comparisons for the maximum of case (ii),
  one subtraction, list accesses at positions at most three).
* The root multigraph `H` is the constructed `StripComposition.root`; its vertex list is the list of
  the classes followed by the list of the strips (`rootVerts`, `kc + k ≤ 3k` vertices). As in the
  paper, the isolated vertices of `H⁺` are deleted before the matching call, so that `H̄` has at
  most `2 m_{H̄}` vertices (`barVerts`); the arrays of the removal of parallel edges are indexed by
  all the `kc + k` vertices of `H`.
* The test "`w*(x) ≠ 0`" is charged two steps (one read, one comparison); the smaller and the
  larger end of a root edge five steps each (`MwssClawFree.Cost.Matching`).
-/

namespace MwssClawFree

open Finset TimeM

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The type of a maximum-weight matching algorithm on graphs given by edge lists. -/
abbrev MatchAlg (R : Type) :=
  ∀ {X E : Type} [DecidableEq X] [DecidableEq E], EdgeListGraph X E → (E → R) → TimeM (Finset E)

/-- (P3) alone: the algorithm returns a maximum-weight matching of every simple graph. -/
def MatchCorrect (mat : MatchAlg R) : Prop :=
  ∀ {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (c : E → R), Γ.Simple →
    Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset (mat Γ c).ret

/-- **Literature hypothesis: (P1)–(P4) of [GMG86]** for all vertex and edge types
(`GMG86Spec`; Section 5.3 until 23 December 2026), with weights in `R`. For `R = ℝ`, the real weights of the paper, it is the
statement of Section 5.3 until that date. For integer weights the algorithm performs halvings, so
the extra Theorem 20 uses instead `GMG86SpecEven`, on the doubled weights (Section 5.4). -/
def GMG86SpecAll (mat : MatchAlg R) (c : ℕ) : Prop :=
  ∀ {X E : Type} [DecidableEq X] [DecidableEq E], GMG86Spec (mat (X := X) (E := E)) c

theorem GMG86SpecAll.matchCorrect {mat : MatchAlg R} {c : ℕ} (h : GMG86SpecAll mat c) :
    MatchCorrect mat := fun Γ w hΓ => (h (X := _) (E := _)).isMaxWeightMatching hΓ w

/-- A generic list lemma: related lists are related at every index. -/
theorem _root_.List.Forall₂.getD_of_lt {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ (d₁ : α) (d₂ : β) {j : ℕ},
      j < l₁.length → P (l₁.getD j d₁) (l₂.getD j d₂)
  | _, _, .nil, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _, _, .cons hab hl, d₁, d₂, j, h => by
    cases j with
    | zero => simpa using hab
    | succ j =>
      simp only [List.getD_cons_succ]
      exact hl.getD_of_lt d₁ d₂ (by simpa using h)

theorem _root_.List.Forall₂.mem_right {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab hl, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := hl.mem_right b h
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

namespace NS21Output

variable {V : Type} [DecidableEq V] (o : NS21Output V)

/-! ## The lists of the root multigraph -/

/-- All the replacement vertices (the edges of `H`), strip by strip. -/
def allRepl : List (ReplVertex o.C.strip) :=
  (List.finRange o.k).flatMap fun i =>
    (List.finRange (o.C.strip i).kind.gadgetCard).map fun g => ⟨i, g⟩

theorem mem_allRepl (x : ReplVertex o.C.strip) : x ∈ o.allRepl := by
  obtain ⟨i, g⟩ := x
  simp only [allRepl, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨i, g, rfl⟩

theorem nodup_allRepl : o.allRepl.Nodup := by
  unfold allRepl
  refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange _).map fun g g' h => ?_, ?_⟩
  · simpa using h
  · refine (List.nodup_finRange o.k).pairwise_of_forall_ne fun i _ j _ hij => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g', -, h⟩ := List.mem_map.1 hx'
    exact hij (congrArg Sigma.fst h).symm

theorem gadgetCard_le_three (k : StripKind V) : k.gadgetCard ≤ 3 := by
  cases k <;> simp [StripKind.gadgetCard]

theorem length_allRepl_le : o.allRepl.length ≤ 3 * o.k := by
  unfold allRepl
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  have h := List.sum_le_card_nsmul ((List.finRange o.k).map fun i =>
    (o.C.strip i).kind.gadgetCard) 3 (by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact gadgetCard_le_three _)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at h
  omega

/-- The vertices of `H`: the classes, then the private vertices of the gadgets. -/
def rootVerts : List (Fin o.kc ⊕ Fin o.k) :=
  (List.finRange o.kc).map Sum.inl ++ (List.finRange o.k).map Sum.inr

theorem mem_rootVerts (x : Fin o.kc ⊕ Fin o.k) : x ∈ o.rootVerts := by
  cases x <;> simp [rootVerts]

theorem nodup_rootVerts : o.rootVerts.Nodup := by
  unfold rootVerts
  refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
    ((List.nodup_finRange _).map Sum.inr_injective) ?_
  rw [List.disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, -, h⟩ := List.mem_map.1 hx'
  exact Sum.inr_ne_inl h

theorem length_rootVerts : o.rootVerts.length = o.kc + o.k := by simp [rootVerts]

/-- The identifiers of the vertices of `H` used by the bucket sort: `0, …, kc - 1` for the classes
and `kc, …, kc + k - 1` for the strips. -/
def rootKey : Fin o.kc ⊕ Fin o.k → ℕ := Sum.elim (fun c => c.val) (fun i => o.kc + i.val)

theorem rootKey_injective : Function.Injective o.rootKey := by
  intro x y h
  rcases x with a | a <;> rcases y with b | b <;> simp only [rootKey, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext h)
  · have := a.2; omega
  · have := b.2; omega
  · exact congrArg _ (Fin.ext (by omega))

/-- Every class contains an extremity, so `kc ≤ 2k`. -/
theorem kc_le (hcls : ∀ c, ∃ i, ∃ p ∈ o.C.extCls i, p.2 = c) : o.kc ≤ 2 * o.k := by
  have hsub : (univ : Finset (Fin o.kc)) ⊆
      univ.biUnion fun i => ((o.C.extCls i).map Prod.snd).toFinset := by
    intro c _
    obtain ⟨i, p, hp, rfl⟩ := hcls c
    exact mem_biUnion.2 ⟨i, mem_univ _, List.mem_toFinset.2 (List.mem_map_of_mem hp)⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := (univ : Finset (Fin o.k)))
    (t := fun i => ((o.C.extCls i).map Prod.snd).toFinset)
  have h3 : ∑ i : Fin o.k, (((o.C.extCls i).map Prod.snd).toFinset).card ≤ ∑ _i : Fin o.k, 2 :=
    sum_le_sum fun i _ => (List.toFinset_card_le _).trans
      (by rw [List.length_map]; exact StripKind.length_extCls_le _ _ _)
  simp only [card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at h1 h3
  omega

/-! ## The algorithm -/

variable (T : Fin o.k → List (R × Finset V))

/-- The replacement weight of `x`, from the optimal values of the variants of its strip (formulas
of FOS14, Section 2.1): the local value of `x` minus the baseline. -/
def replW (x : ReplVertex o.C.strip) : R :=
  (o.C.strip x.1).kind.localOf ((T x.1).map Prod.fst) x.2 - StripKind.deltaOf ((T x.1).map Prod.fst)

/-- The index of the variant selected by the replacement vertex `x`. -/
def selOf (x : ReplVertex o.C.strip) : ℕ :=
  (o.C.strip x.1).kind.selIdx ((T x.1).map Prod.fst) (some x.2)

/-- The array of the replacement weights: one cell per root edge, six steps to compute it. -/
def weightsM (es : List (ReplVertex o.C.strip)) : TimeM (ReplVertex o.C.strip → R) := do
  let A ← Arr.init es (0 : R)
  es.foldlM (fun A x => do
    let a ← steps 6 (o.replW T x)
    Arr.write A x a) A

/-- **Deletion of the isolated vertices of `H⁺`** (proof of Theorem 5.4: "a root graph `H⁺` … is
obtained from `H` by deleting the edges of weight zero and the vertices that become isolated, in
linear time"): a Boolean array on the vertices `xs` of `H`, the two ends of every edge of `pos`
marked (one step to read each stored end, one write), then the marked vertices are listed by one
scan (one read per vertex, one step per kept vertex). -/
def nonIsolatedM (xs : List (Fin o.kc ⊕ Fin o.k)) (pos : List (ReplVertex o.C.strip)) :
    TimeM (List (Fin o.kc ⊕ Fin o.k)) := do
  let A ← Arr.init xs false
  let A ← pos.foldlM (fun A x => do
    let s ← step (o.C.root.src x)
    let A ← Arr.write A s true
    let t ← step (o.C.root.tgt x)
    Arr.write A t true) A
  filterRevM (fun v => Arr.read A v) xs

/-- The array of the selected variants: initially the baseline variant `0` of every strip; for
every edge of the matching `M`, the variant of its gadget vertex.

The membership of an edge of `H̄` in `M` is read from a Boolean array indexed by the replacement
vertices (the edges of `H`, at most `3k` of them, `o.allRepl`), whose construction is **charged
explicitly** at its true size: `|allRepl|` writes to initialize it to `false`, then one write per
edge of `M` (the matching is returned as a list of its edges), `|allRepl| + |M|` steps in all;
each membership test is then one read (`Arr.read`). -/
def selectM (es : List (ReplVertex o.C.strip)) (M : Finset (ReplVertex o.C.strip)) :
    TimeM (Fin o.k → ℕ) := do
  let mem ← steps (o.allRepl.length + M.card) (fun x => decide (x ∈ M))
  let A ← Arr.init (List.finRange o.k) 0
  es.foldlM (fun A x => do
    let b ← Arr.read mem x
    if b then do
      let j ← steps 6 (o.selOf T x)
      Arr.write A x.1 j
    else pure A) A

/-- The union of the stored stable sets of the selected variants (`s` steps for a set of `s`
vertices). -/
def unionM (idx : Fin o.k → ℕ) : TimeM (Finset V) :=
  (List.finRange o.k).foldlM (fun acc i => do
    let S ← steps 5 ((T i).getD (idx i) (0, ∅)).2
    steps S.card (acc ∪ S)) ∅

/-- **Phase III, the construction of `H̄`** (proof of Theorem 5.4): the replacement weights, the
positive root `H⁺` (edges of weight zero discarded, then the vertices that become isolated
deleted), and the simple graph `H̄` (parallel edges removed). Returns the vertex list and the edge
list of `H̄` and the array of the weights.

The first line lists the root edges (the replacement vertices) **with their two ends**, three steps
per edge. The ends of the root edge of a gadget vertex `g` of strip `i` (`o.C.root`, that is
`rootSrc`/`rootTgt`) are determined by the kind of the strip, the index of `g` in its gadget and
the classes `cls₁ i`, `cls₂ i` of the extremities of the strip. These are part of the output of the
decomposition (Proposition 5.1: the kind tag of `o.C.strip i`, and the at most two pairs
(extremity, class) of the list `o.C.extCls i`), so each end is computed in `O(1)` time from the
output, and is charged one step; afterwards the ends are stored, and reading one is one step.
The test "weight `≠ 0`" is one read and one comparison. The parallel edges are removed by
`Multigraph.removeParallelM`, whose bucket arrays are indexed by all the `kc + k` vertices of
`H`. -/
def phase3PrepM : TimeM (List (Fin o.kc ⊕ Fin o.k) × List (ReplVertex o.C.strip) ×
    (ReplVertex o.C.strip → R)) := do
  let es ← steps (3 * o.allRepl.length) o.allRepl
  let wts ← o.weightsM T es
  let pos ← filterRevM (fun x => steps 2 (decide (wts x ≠ 0))) es
  let xsH ← steps (o.kc + o.k) o.rootVerts
  let vsH ← o.nonIsolatedM xsH pos
  let es' ← o.C.root.removeParallelM o.rootKey wts xsH pos
  pure (vsH, es', wts)

/-- **Phase III, the reconstruction** (proof of Theorem 5.4), from a matching `M` of `H̄` whose edge
list is `es`: the variant selected for every strip, and the union of the stored maximum-weight
stable sets of the selected variants. -/
def phase3FinishM (es : List (ReplVertex o.C.strip)) (M : Finset (ReplVertex o.C.strip)) :
    TimeM (Finset V) := do
  let idx ← o.selectM T es M
  o.unionM T idx

/-- **Phase III** (proof of Theorem 5.4): the construction of `H̄` (`phase3PrepM`), one call of the
matching algorithm on `H̄`, given as an edge list whose ends are stored, and the reconstruction
(`phase3FinishM`). `T i` lists, for every boundary variant of strip `i`, its optimal value and a
maximum-weight stable set (the output of Phase II). -/
def phase3M (mat : MatchAlg R) : TimeM (Finset V) := do
  let r ← o.phase3PrepM T
  let M ← mat ⟨o.C.root, r.1, r.2.1⟩ r.2.2
  o.phase3FinishM T r.2.1 M

/-! ## Values -/

theorem ret_weightsM : (o.weightsM T o.allRepl).ret = o.replW T := by
  unfold weightsM
  simp only [ret_bind, Arr.ret_init, ret_foldlM, ret_steps, Arr.ret_write]
  rw [foldl_update_eq (o.replW T)]
  funext x; simp [o.mem_allRepl x]

/-- The marks of `nonIsolatedM`: after the edges of `l`, a vertex is marked if and only if it was
marked or it is an end of an edge of `l`. -/
theorem foldl_marks (l : List (ReplVertex o.C.strip)) (A : Fin o.kc ⊕ Fin o.k → Bool) :
    l.foldl (fun A x => Function.update (Function.update A (o.C.root.src x) true)
      (o.C.root.tgt x) true) A =
      fun v => A v || decide (∃ x ∈ l, v = o.C.root.src x ∨ v = o.C.root.tgt x) := by
  induction l generalizing A with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    funext v
    by_cases h1 : v = o.C.root.tgt x
    · subst h1; simp
    · by_cases h2 : v = o.C.root.src x
      · subst h2; simp [Function.update_of_ne h1]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2, h1, h2]

/-- The vertices of `H` that are an end of an edge of `pos`. -/
def nonIsolated (pos : List (ReplVertex o.C.strip)) : List (Fin o.kc ⊕ Fin o.k) :=
  (o.rootVerts.filter fun v => decide (∃ x ∈ pos, v = o.C.root.src x ∨ v = o.C.root.tgt x)).reverse

theorem ret_nonIsolatedM (pos : List (ReplVertex o.C.strip)) :
    (o.nonIsolatedM o.rootVerts pos).ret = o.nonIsolated pos := by
  unfold nonIsolatedM nonIsolated
  simp only [ret_bind, Arr.ret_init, ret_foldlM, ret_step, Arr.ret_write, ret_filterRevM,
    Arr.ret_read]
  rw [foldl_marks]
  simp

/-- The positive root edges. -/
def posList : List (ReplVertex o.C.strip) :=
  (o.allRepl.filter fun x => decide (o.replW T x ≠ 0)).reverse

/-- The vertices of `H̄`: those of `H⁺`, the vertices of `H` that are an end of a positive root
edge. -/
def barVerts : List (Fin o.kc ⊕ Fin o.k) := o.nonIsolated (o.posList T)

/-- The edges of `H̄`. -/
def barList : List (ReplVertex o.C.strip) :=
  (o.C.root.removeParallelM o.rootKey (o.replW T) o.rootVerts (o.posList T)).ret

/-- The graph `H̄` given to the matching algorithm. -/
def barGraph : EdgeListGraph (Fin o.kc ⊕ Fin o.k) (ReplVertex o.C.strip) :=
  ⟨o.C.root, o.barVerts T, o.barList T⟩

theorem keepsHeaviest_bar : o.C.root.KeepsHeaviest (o.replW T) (o.posList T) (o.barList T) :=
  o.C.root.removeParallelM_keepsHeaviest o.rootKey (o.replW T) o.rootKey_injective
    o.nodup_rootVerts o.mem_rootVerts _

theorem mem_barVerts_of_mem_pos {x : ReplVertex o.C.strip} (hx : x ∈ o.posList T) :
    o.C.root.src x ∈ o.barVerts T ∧ o.C.root.tgt x ∈ o.barVerts T := by
  simp only [barVerts, nonIsolated, List.mem_reverse, List.mem_filter, decide_eq_true_eq]
  exact ⟨⟨o.mem_rootVerts _, x, hx, Or.inl rfl⟩, ⟨o.mem_rootVerts _, x, hx, Or.inr rfl⟩⟩

/-- `H̄` is a simple graph. -/
theorem simple_bar : (o.barGraph T).Simple where
  vs_nodup := List.nodup_reverse.2 (o.nodup_rootVerts.filter _)
  es_nodup := (o.keepsHeaviest_bar T).nodup
  src_mem e he := (o.mem_barVerts_of_mem_pos T ((o.keepsHeaviest_bar T).sub e he)).1
  tgt_mem e he := (o.mem_barVerts_of_mem_pos T ((o.keepsHeaviest_bar T).sub e he)).2
  no_parallel := (o.keepsHeaviest_bar T).no_parallel

theorem nV_bar_le : (o.barGraph T).nV ≤ o.kc + o.k := by
  change (o.barVerts T).length ≤ _
  simp only [barVerts, nonIsolated, List.length_reverse]
  exact (List.length_filter_le _ _).trans o.length_rootVerts.le

theorem length_barList_le_pos : (o.barList T).length ≤ (o.posList T).length := by
  rw [← List.toFinset_card_of_nodup (o.keepsHeaviest_bar T).nodup]
  exact (card_le_card fun x hx => List.mem_toFinset.2 ((o.keepsHeaviest_bar T).sub x
    (List.mem_toFinset.1 hx))).trans (List.toFinset_card_le _)

theorem length_posList_le : (o.posList T).length ≤ o.allRepl.length := by
  simp only [posList, List.length_reverse]; exact List.length_filter_le _ _

theorem nE_bar_le : (o.barGraph T).nE ≤ 3 * o.k :=
  (o.length_barList_le_pos T).trans ((o.length_posList_le T).trans o.length_allRepl_le)

theorem ret_phase3PrepM : (o.phase3PrepM T).ret = (o.barVerts T, o.barList T, o.replW T) := by
  unfold phase3PrepM
  simp only [ret_bind, ret_pure]
  rw [ret_steps, ret_steps, ret_weightsM, ret_filterRevM]
  simp only [ret_steps]
  rw [ret_nonIsolatedM]
  rfl

theorem ret_phase3M (mat : MatchAlg R) :
    (o.phase3M T mat).ret =
      (o.unionM T (o.selectM T (o.barList T) (mat (o.barGraph T) (o.replW T)).ret).ret).ret := by
  unfold phase3M phase3FinishM
  simp only [ret_bind]
  rw [ret_phase3PrepM]
  rfl

/-- The invariant of the selection: after the edges of `P`, every strip has its baseline variant
and no edge of `M ∩ P`, or the variant of an edge of `M ∩ P`. -/
def SelInv (M : Finset (ReplVertex o.C.strip)) (P : List (ReplVertex o.C.strip))
    (A : Fin o.k → ℕ) : Prop :=
  ∀ i, (A i = 0 ∧ ∀ x ∈ P, x ∈ M → x.1 ≠ i) ∨ ∃ x ∈ P, x ∈ M ∧ x.1 = i ∧ A i = o.selOf T x

theorem selInv_foldl (M : Finset (ReplVertex o.C.strip)) :
    ∀ (l P : List (ReplVertex o.C.strip)) (A : Fin o.k → ℕ), o.SelInv T M P A →
      o.SelInv T M (P ++ l) (l.foldl (fun A x =>
        if decide (x ∈ M) = true then Function.update A x.1 (o.selOf T x) else A) A)
  | [], P, A, h => by simpa using h
  | e :: l, P, A, h => by
    rw [List.foldl_cons, show P ++ e :: l = (P ++ [e]) ++ l by simp]
    refine selInv_foldl M l _ _ fun i => ?_
    by_cases he : e ∈ M
    · simp only [he, decide_true, if_true]
      by_cases hi : e.1 = i
      · subst hi
        exact Or.inr ⟨e, by simp, he, rfl, by simp⟩
      · rw [Function.update_of_ne (Ne.symm hi)]
        rcases h i with ⟨h0, hn⟩ | ⟨x, hx, hxM, hxi, hA⟩
        · refine Or.inl ⟨h0, fun x hx hxM => ?_⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact hn x hx hxM
          · rw [List.mem_singleton.1 hx]; exact hi
        · exact Or.inr ⟨x, List.mem_append_left _ hx, hxM, hxi, hA⟩
    · simp only [he, decide_false]
      rcases h i with ⟨h0, hn⟩ | ⟨x, hx, hxM, hxi, hA⟩
      · refine Or.inl ⟨h0, fun x hx hxM => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hn x hx hxM
        · rw [List.mem_singleton.1 hx] at hxM; exact absurd hxM he
      · exact Or.inr ⟨x, List.mem_append_left _ hx, hxM, hxi, hA⟩

theorem selInv_selectM (es : List (ReplVertex o.C.strip)) (M : Finset (ReplVertex o.C.strip)) :
    o.SelInv T M es (o.selectM T es M).ret := by
  unfold selectM
  simp only [ret_bind, ret_steps, Arr.ret_init, ret_foldlM]
  have h := o.selInv_foldl T M es [] (fun _ => 0) fun i => Or.inl ⟨rfl, by simp⟩
  simp only [List.nil_append] at h
  convert h using 2
  funext A x
  by_cases hx : x ∈ M <;> simp [hx]

theorem ret_unionM (idx : Fin o.k → ℕ) :
    (o.unionM T idx).ret = univ.biUnion fun i => ((T i).getD (idx i) (0, ∅)).2 := by
  unfold unionM
  rw [ret_foldlM]
  simp only [ret_bind, ret_steps]
  suffices h : ∀ (l : List (Fin o.k)) (A : Finset V),
      l.foldl (fun acc i => acc ∪ ((T i).getD (idx i) (0, ∅)).2) A =
      A ∪ l.toFinset.biUnion fun i => ((T i).getD (idx i) (0, ∅)).2 by
    rw [h]; simp
  intro l A
  induction l generalizing A with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons, ih, List.toFinset_cons, biUnion_insert, union_assoc]

/-! ## Correctness -/

variable {o T}
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The correctness of Phase II, as used by Phase III: for every strip, the stored list is related
to the list of its boundary variants (value and maximum-weight stable set). -/
def Phase2OK (o : NS21Output V) (w : V → R) (T : Fin o.k → List (R × Finset V)) : Prop :=
  ∀ i, List.Forall₂ (fun p (r : R × Finset V) =>
      r.1 = alphaW (o.C.strip i).graph w ((o.C.strip i).vset p) ∧
        IsMWSSOn (o.C.strip i).graph w ((o.C.strip i).vset p) r.2)
    (o.C.strip i).kind.variantRules (T i)

theorem Phase2OK.map_fst {w : V → R} (hT : Phase2OK o w T) (i : Fin o.k) :
    (T i).map Prod.fst = (o.C.strip i).variantValues w := by
  have h := hT i
  unfold Strip.variantValues
  generalize T i = l at h
  generalize (o.C.strip i).kind.variantRules = rs at h ⊢
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.1, ih]

theorem Phase2OK.replW_eq {w : V → R} (hT : Phase2OK o w T) : o.replW T = wstarFn o.C.strip w := by
  funext x
  simp only [replW, hT.map_fst, Strip.localOf_variantValues, Strip.deltaOf_variantValues,
    wstarFn, Strip.wstar]

theorem Phase2OK.subset_verts {w : V → R} (hT : Phase2OK o w T) (i : Fin o.k) (j : ℕ) :
    ((T i).getD j (0, ∅)).2 ⊆ (o.C.strip i).verts := by
  by_cases hj : j < (T i).length
  · rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨p, -, -, hS⟩ := (hT i).mem_right _ (List.getElem_mem hj)
    exact hS.1.trans (filter_subset _ _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact empty_subset _

theorem posList_toFinset {w : V → R} (hT : Phase2OK o w T) :
    (o.posList T).toFinset = posVerts o.C.strip w := by
  ext x
  simp [posList, posVerts, o.mem_allRepl, hT.replW_eq]

/-- **Corollary 5.3 for `H̄`**: every maximum-weight matching of `H̄` (indeed every matching) has at
most `α(G)` edges, because its edges are edges of `H⁺`. -/
theorem cardBound (hV : o.Valid R G) {w : V → R} (hT : Phase2OK o w T)
    (M : Finset (ReplVertex o.C.strip))
    (hM : (o.barGraph T).H.IsMaxWeightMatchingOn (o.replW T) (o.barGraph T).es.toFinset M) :
    M.card ≤ alpha G := by
  have hsub : M ⊆ posEdges o.C.strip w (Equiv.refl _) := by
    intro x hx
    have h1 := (o.keepsHeaviest_bar T).sub x (List.mem_toFinset.1 (hM.1 hx))
    have h2 := List.mem_toFinset.2 h1
    rw [posList_toFinset hT] at h2
    simpa [posEdges, rootWeight, posVerts] using h2
  have h := o.C.card_le_alpha_of_isMatching w hM.2.1 hsub
  refine h.trans ?_
  obtain ⟨S, hS, hcard⟩ := exists_stable_card_alpha o.C.graph
  rw [← hcard]
  exact card_le_alpha G fun u hu v hv huv => hS hu hv ((hV.graph_eq u v).2 huv)

/-- **Correctness of the reconstruction of Phase III**: with correct values and stable sets from
Phase II, for every maximum-weight matching `M` of `H̄`, the reconstructed set is a maximum-weight
stable set of `G`. -/
theorem phase3FinishM_isMWSS (hV : o.Valid R G) {w : V → R} (hT : Phase2OK o w T)
    {M : Finset (ReplVertex o.C.strip)}
    (hM1 : o.C.root.IsMaxWeightMatchingOn (o.replW T) (o.barList T).toFinset M) :
    IsMWSS G w (o.phase3FinishM T (o.barList T) M).ret := by
  unfold phase3FinishM
  rw [ret_bind, ret_unionM]
  have hM2 := (o.keepsHeaviest_bar T).isMaxWeightMatchingOn hM1
  rw [posList_toFinset hT, hT.replW_eq] at hM2
  -- `M` is a maximum-weight stable set of `G⁺`
  have hMon : IsMWSSOn o.C.replGraph (wstarFn o.C.strip w) (posVerts o.C.strip w) M := by
    refine ⟨hM2.1, ?_, fun S' hS'U hS' => hM2.2.2 S' hS'U ?_⟩
    · rw [o.C.replGraph_eq_lineGraph, Multigraph.isStable_lineGraph_iff]; exact hM2.2.1
    · rw [o.C.replGraph_eq_lineGraph, Multigraph.isStable_lineGraph_iff] at hS'; exact hS'
  -- the selection
  set idx := (o.selectM T (o.barList T) M).ret
  have hsel : o.C.Selects w M idx := by
    intro i
    rcases o.selInv_selectM T (o.barList T) M i with ⟨h0, hn⟩ | ⟨x, -, hxM, rfl, hA⟩
    · exact Or.inl ⟨h0, fun x hx => hn x (List.mem_toFinset.1 (hM1.1 hx)) hx⟩
    · refine Or.inr ⟨x, hxM, rfl, ?_⟩
      change (o.selectM T (o.barList T) M).ret x.1 = _
      rw [hA]; simp only [selOf, hT.map_fst]
  -- the stored sets are maximum-weight stable sets of the selected variants
  have hS : ∀ i, IsMWSSOn (o.C.strip i).graph w ((o.C.strip i).vset (o.C.ruleAt i (idx i)))
      ((T i).getD (idx i) (0, ∅)).2 := by
    intro i
    have hlt := hsel.lt_length i
    exact ((hT i).getD_of_lt ruleAll (0, ∅) hlt).2
  have hrec := o.C.recon_isMWSS w (o.C.compositionIdentity w)
    (fun i p hp u hu v hv => (o.C.variant_adj_iff i hp hu hv).symm)
    hMon hsel _ hS
  refine ⟨fun u hu v hv huv => hrec.1 hu hv ((hV.graph_eq u v).2 huv), fun S' hS' => ?_⟩
  exact hrec.2 S' fun u hu v hv huv => hS' hu hv ((hV.graph_eq u v).1 huv)

/-- **Correctness of Phase III**: with correct values and stable sets from Phase II and a matching
algorithm satisfying (P3), the reconstructed set is a maximum-weight stable set of `G`. -/
theorem phase3M_isMWSS (hV : o.Valid R G) {w : V → R} (hT : Phase2OK o w T) {mat : MatchAlg R}
    (hmat : MatchCorrect mat) : IsMWSS G w (o.phase3M T mat).ret := by
  have h := phase3FinishM_isMWSS hV hT (hmat (o.barGraph T) (o.replW T) (o.simple_bar T))
  unfold phase3M
  simp only [ret_bind]
  rw [ret_phase3PrepM]
  exact h

/-! ## The magnitude of the root weights -/

omit [DecidableEq V] in
theorem _root_.MwssClawFree.wt_le_sum_abs (w : V → R) (S : Finset V) : wt w S ≤ ∑ v, |w v| :=
  (sum_le_sum fun v _ => le_abs_self (w v)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun v _ _ => abs_nonneg (w v))

theorem _root_.MwssClawFree.alphaW_le_sum_abs (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → R)
    (U : Finset V) : alphaW H w U ≤ ∑ v, |w v| :=
  alphaW_le_iff.2 fun S _ _ => wt_le_sum_abs w S

theorem _root_.MwssClawFree.Strip.localValue_le_sum_abs (s : Strip V) [DecidableRel s.graph.Adj]
    (w : V → R) (g : Fin s.kind.gadgetCard) : s.localValue w g ≤ ∑ v, |w v| := by
  obtain ⟨gr, Vi, k⟩ := s
  cases k with
  | one A => exact alphaW_le_sum_abs _ _ _
  | sameClass A B =>
    exact max_le (max_le (alphaW_le_sum_abs _ _ _) (alphaW_le_sum_abs _ _ _))
      (alphaW_le_sum_abs _ _ _)
  | diffClass A B =>
    simp only [Strip.localValue, StripKind.localValue]
    fin_cases g <;> exact alphaW_le_sum_abs _ _ _

/-- **The weights of the edges of `H̄` lie in `[0, ∑_v |w(v)|]`** (proof of Theorem 20: the root
edges have weights in `[0, n w_max]`): `w* ≥ 0`, and `w*(g) ≤ δ_i + w*(g)`, which is the weight of
a stable set. -/
theorem replW_bounds {w : V → R} (hT : Phase2OK o w T) (x : ReplVertex o.C.strip) :
    0 ≤ o.replW T x ∧ o.replW T x ≤ ∑ v, |w v| := by
  rw [hT.replW_eq]
  refine ⟨wstarFn_nonneg _ _ _, ?_⟩
  change (o.C.strip x.1).localValue w x.2 - (o.C.strip x.1).delta w ≤ _
  exact (sub_le_self _ ((o.C.strip x.1).delta_nonneg w)).trans
    ((o.C.strip x.1).localValue_le_sum_abs w x.2)

/-! ## Cost -/

theorem time_weightsM (es : List (ReplVertex o.C.strip)) :
    (o.weightsM T es).time = 8 * es.length := by
  unfold weightsM
  simp only [time_bind, Arr.time_init, Arr.ret_init]
  suffices h : ∀ A : ReplVertex o.C.strip → R, (es.foldlM (fun A x => do
      let a ← steps 6 (o.replW T x)
      Arr.write A x a) A).time = 7 * es.length by rw [h]; ring
  intro A
  induction es generalizing A with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldlM, time_bind, time_steps, Arr.time_write, ret_bind, ret_steps, ih,
      List.length_cons]
    ring

theorem time_selectM_le (es : List (ReplVertex o.C.strip)) (M : Finset (ReplVertex o.C.strip)) :
    (o.selectM T es M).time ≤ o.allRepl.length + M.card + o.k + 8 * es.length := by
  unfold selectM
  simp only [time_bind, time_steps, ret_steps, Arr.time_init, List.length_finRange]
  have := time_foldlM_le (fun A x => do
    let b ← Arr.read (fun x => decide (x ∈ M)) x
    if b then do
      let j ← steps 6 (o.selOf T x)
      Arr.write A x.1 j
    else pure A) (Arr.init (List.finRange o.k) 0).ret es 8 (fun A x _ => by
      simp only [time_bind, Arr.time_read, Arr.ret_read]
      split <;> simp)
  omega

theorem time_unionM_le {w : V → R} (hT : Phase2OK o w T) (idx : Fin o.k → ℕ) :
    (o.unionM T idx).time ≤ 5 * o.k + Fintype.card V := by
  unfold unionM
  have h := time_foldlM_le_sum (fun acc i => do
    let S ← steps 5 ((T i).getD (idx i) (0, ∅)).2
    steps S.card (acc ∪ S)) ∅ (List.finRange o.k)
    (fun i => 5 + (o.C.strip i).verts.card) (fun acc i _ => by
      simp only [time_bind, time_steps, ret_steps]
      have := card_le_card (hT.subset_verts i (idx i))
      omega)
  refine h.trans (le_of_eq ?_)
  rw [List.sum_map_add, ← o.C.sum_card_verts, Fin.sum_univ_def]
  simp only [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  ring

omit [Fintype V] in
theorem time_nonIsolatedM_le (xs : List (Fin o.kc ⊕ Fin o.k)) (pos : List (ReplVertex o.C.strip)) :
    (o.nonIsolatedM xs pos).time ≤ 5 * xs.length + 4 * pos.length := by
  unfold nonIsolatedM
  simp only [time_bind, Arr.time_init]
  have h1 := time_foldlM_le (fun A x => do
    let s ← step (o.C.root.src x)
    let A ← Arr.write A s true
    let t ← step (o.C.root.tgt x)
    Arr.write A t true) (Arr.init xs false).ret pos 4 (fun A x _ => by simp)
  have h2 := time_filterRevM_le (fun v => Arr.read ((pos.foldlM (fun A x => do
    let s ← step (o.C.root.src x)
    let A ← Arr.write A s true
    let t ← step (o.C.root.tgt x)
    Arr.write A t true) (Arr.init xs false).ret).ret) v) (fun _ => by simp) xs
  omega

/-- **Cost of the construction of `H̄`**: at most `162 n` steps. -/
theorem time_phase3PrepM_le (hV : o.Valid R G) : (o.phase3PrepM T).time ≤ 162 * Fintype.card V := by
  unfold phase3PrepM
  simp only [time_bind, time_pure]
  rw [time_steps, ret_steps, time_weightsM, ret_weightsM, time_steps, ret_steps, ret_filterRevM]
  simp only [ret_steps]
  have hk : o.k ≤ Fintype.card V := by
    have := o.C.card_le; simpa using this
  have hkc := o.kc_le hV.cls_used
  have hA := o.length_allRepl_le
  have hf := time_filterRevM_le (fun x => steps 2 (decide (o.replW T x ≠ 0)))
    (fun _ => by simp) o.allRepl
  have hpos := o.length_posList_le T
  have hni := o.time_nonIsolatedM_le o.rootVerts (o.posList T)
  have hrp := o.C.root.removeParallelM_time_le o.rootKey (o.replW T) o.nodup_rootVerts
    o.mem_rootVerts (o.posList T)
  rw [o.length_rootVerts] at hrp hni
  simp only [ret_steps] at hf ⊢
  unfold posList at hpos hni hrp
  omega

/-- **Cost of the reconstruction of Phase III**: at most `37 n` steps for a matching of `H̄`. -/
theorem time_phase3FinishM_le (hV : o.Valid R G) {w : V → R} (hT : Phase2OK o w T)
    {M : Finset (ReplVertex o.C.strip)} (hM : M ⊆ (o.barList T).toFinset) :
    (o.phase3FinishM T (o.barList T) M).time ≤ 37 * Fintype.card V := by
  unfold phase3FinishM
  simp only [time_bind]
  have hMc : M.card ≤ (o.barList T).length :=
    (card_le_card hM).trans (List.toFinset_card_le _)
  have hk : o.k ≤ Fintype.card V := by
    have := o.C.card_le; simpa using this
  have hA := o.length_allRepl_le
  have hsel := time_selectM_le (o := o) (T := T) (o.barList T) M
  have hbar : (o.barList T).length ≤ 3 * o.k := o.nE_bar_le T
  have hun := time_unionM_le hT ((o.selectM T (o.barList T) M).ret)
  omega

/-- **Cost of Phase III**: `O(n)` steps besides the matching call, whose input is `H̄`. -/
theorem time_phase3M_eq (mat : MatchAlg R) :
    (o.phase3M T mat).time = (o.phase3PrepM T).time + ((mat (o.barGraph T) (o.replW T)).time +
      (o.phase3FinishM T (o.barList T) (mat (o.barGraph T) (o.replW T)).ret).time) := by
  unfold phase3M
  simp only [time_bind, ret_bind]
  rw [ret_phase3PrepM]
  rfl

/-- **Cost of Phase III**: `O(n)` steps besides the matching call, whose input is `H̄`. The matching
algorithm is assumed correct (P3) only to bound the size `|M| ≤ m_{H̄}` of the returned matching,
which is scanned by `selectM`. -/
theorem time_phase3M_le (hV : o.Valid R G) {w : V → R} (hT : Phase2OK o w T) {mat : MatchAlg R}
    (hmat : MatchCorrect mat) :
    (o.phase3M T mat).time ≤ 200 * Fintype.card V + (mat (o.barGraph T) (o.replW T)).time := by
  rw [time_phase3M_eq]
  have h1 := time_phase3PrepM_le (o := o) (T := T) hV
  have h2 := time_phase3FinishM_le (o := o) (T := T) hV hT
    (hmat (o.barGraph T) (o.replW T) (o.simple_bar T)).1
  beta_reduce at h2
  omega

end NS21Output

end MwssClawFree
