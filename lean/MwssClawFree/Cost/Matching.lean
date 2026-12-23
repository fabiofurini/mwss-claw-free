import MwssClawFree.Cost.Model
import MwssClawFree.LineGraph

/-!
# Weighted matching with few augmentations (opening of Section 5.3) and the removal of parallel edges

Paper objects covered (Section 5.3, `sec:proof-real`):

* the graphs `Γ` on which the weighted matching algorithm is run, given by a vertex list and an
  edge list (`EdgeListGraph`), with `n_Γ` vertices and `m_Γ` edges, simple (`EdgeListGraph.Simple`);
* **the algorithm of Galil, Micali and Gabow [GMG86]** as an abstract stage-based process
  (`GMGTrace`), and its four properties (P1)–(P4) (the names of Section 5.3 until 23 December 2026) as the explicit literature
  hypothesis `GMG86Spec`;
* **the count of Section 5.3**: the number of augmentations equals the cardinality of the returned
  matching (`GMGTrace.numAug_eq_card_result`), hence, if every maximum-weight matching of `Γ` has at
  most `r` edges, at most `r` augmentations and `r + 1` stages are performed
  (`GMG86Spec.numAug_le`, `GMG86Spec.numStages_le`) and the running time is
  `O(n_Γ + m_Γ + (r + 1)(n_Γ + m_Γ log n_Γ))` (`GMG86Spec.time_le`). This is **proved** from
  (P1)–(P4);
  no hypothesis bounds the number of augmentations. The paper recalls this count as a standard
  property of the matching algorithms that proceed by successive augmentations ([Tar83]:
  R. E. Tarjan, *Data Structures and Network Algorithms*, SIAM, 1983, Section 9.2), and repeats
  the analysis of [GMG86, Section 6] with the cardinality of the returned matching in place of the
  number of vertices; here it is proved from (P1)–(P4), without [Tar83];
* **the removal of parallel edges** of the proof of Theorem 5.1 (`thm:global-real`): for each pair of
  end vertices, one edge of maximum weight is kept, in `O(n + m)` time (`removeParallelM`,
  `removeParallelM_keepsHeaviest`, `removeParallelM_time_le`); the maximum-weight matchings of the
  simple graph obtained are maximum-weight matchings of the original multigraph
  (`KeepsHeaviest.isMaxWeightMatchingOn`).

## Modelling choices

* A run of [GMG86] is recorded by a `GMGTrace`: the cost of the initialization, the list of the
  stages that end with an augmentation, each with its cost and with the matching held after the
  augmentation, and the cost of the last stage, which ends with the termination. (P1) is built
  into `GMGTrace.matchings` (the first matching is `∅`); (P2) is the condition that every
  augmentation increases the cardinality by one and that the matching changes only at
  augmentations, so that the returned matching is the one held after the last augmentation (or `∅`
  if there is none); (P3) and (P4) are conditions of `GMG86Spec`. The number of stages is a free
  quantity of the trace: it is bounded by the theorems of this file, not by the hypothesis.
* (P4) is stated as: the initialization costs at most `c (n_Γ + m_Γ + 1)` and every stage costs at
  most `c (n_Γ + m_Γ ⌊log₂ n_Γ⌋ + 1)` (see the docstring of `GMG86Spec` for the quotations of
  [GMG86] and for the reason of the term `n_Γ`: the augmentation that ends a stage takes `O(n_Γ)`
  time). The additive `1` is the usual reading of an `O(·)` bound by a function that can vanish (a
  stage performs at least one operation); `⌊log₂⌋` is `Nat.log 2`.
* The edge weights take values in an arbitrary linearly ordered additive commutative group (real
  weights in the paper); [GMG86] is applied in this file to simple graphs only (`Simple`).
* For the removal of parallel edges the vertex identifiers are given by an injective map
  `key : X → ℕ` (vertex identifiers are integers of `O(log n)` bits, Section 2.1); comparing two
  identifiers is one step, and the smaller or the larger end of an edge costs five steps (two ends,
  two identifiers, one comparison). The paper groups the edges by their pairs of end vertices "with
  two passes of bucket sort over the `O(n)` vertices" and keeps one heaviest edge of each group.
  Here the first pass is a bucket sort by the smaller end (`bucketM`). The second pass, by the
  larger end, is performed bucket by bucket: the edges of the bucket of `a` are distributed into
  the cells, indexed by the larger end, of one array of `n` cells allocated once (`bestStep`), and
  each cell keeps only the heaviest edge of its group instead of the whole group, which is all
  that the selection needs; a second scan of the bucket emits the recorded edges and empties the
  cells it used (`emitStep`), so that the array is clean for the next bucket. The groups formed
  are exactly those of the two passes of bucket sort (the edges with the same smaller and the same
  larger end), the edge kept in each group is a heaviest one, and the cost is `O(n + m)`, as for
  the two passes followed by a scan of the groups; the only difference is that a group is never
  stored as a list (`KeepsHeaviest` is the specification of the output, `dedup_bucket` its proof
  for one bucket).
-/

namespace MwssClawFree

open Finset TimeM

/-! ## Two general facts on the cost model -/

namespace TimeM

universe u v
variable {β : Type u} {δ : Type v}

/-- If iteration `d` of a monadic left fold costs at most `g d`, the fold costs at most
`∑_d g d`. -/
theorem time_foldlM_le_sum (f : β → δ → TimeM β) (b : β) (l : List δ) (g : δ → ℕ)
    (h : ∀ b d, d ∈ l → (f b d).time ≤ g d) : (l.foldlM f b).time ≤ (l.map g).sum := by
  induction l generalizing b with
  | nil => simp [List.foldlM]
  | cons d l ih =>
    simp only [List.foldlM, time_bind, List.map_cons, List.sum_cons]
    have h1 := h b d List.mem_cons_self
    have h2 := ih (f b d).ret fun b' d' hd' => h b' d' (List.mem_cons_of_mem _ hd')
    omega

end TimeM

/-! ## Graphs given by a vertex list and an edge list -/

/-- A graph `Γ` on which a matching algorithm is run: the edges `es` of a multigraph `H` and a list
`vs` of vertices. `n_Γ = |vs|`, `m_Γ = |es|`. -/
structure EdgeListGraph (X E : Type*) where
  /-- The endpoints of the edges. -/
  H : Multigraph X E
  /-- The vertices. -/
  vs : List X
  /-- The edges. -/
  es : List E

namespace EdgeListGraph

variable {X E : Type*} [DecidableEq X] (Γ : EdgeListGraph X E)

/-- The number of vertices `n_Γ`. -/
def nV : ℕ := Γ.vs.length

/-- The number of edges `m_Γ`. -/
def nE : ℕ := Γ.es.length

/-- `Γ` is a simple graph on the vertex list `vs`: no repeated vertex or edge, every edge has its
ends in `vs`, and no two edges have the same ends. (Loops are excluded by `Multigraph`.) -/
structure Simple : Prop where
  vs_nodup : Γ.vs.Nodup
  es_nodup : Γ.es.Nodup
  src_mem : ∀ e ∈ Γ.es, Γ.H.src e ∈ Γ.vs
  tgt_mem : ∀ e ∈ Γ.es, Γ.H.tgt e ∈ Γ.vs
  no_parallel : ∀ e ∈ Γ.es, ∀ f ∈ Γ.es, Γ.H.ends e = Γ.H.ends f → e = f

end EdgeListGraph

/-! ## The algorithm of Galil, Micali and Gabow as a stage-based process -/

/-- A run of the weighted matching algorithm of [GMG86], recorded stage by stage (Section 5.3 until 23 December 2026: a
*stage* is the part of the computation that follows the previous augmentation, or the start of the
algorithm, and ends with the next augmentation or with the termination of the algorithm). -/
structure GMGTrace (E : Type*) where
  /-- The cost of the initialization. -/
  initCost : ℕ
  /-- The stages that end with an augmentation: the cost of the stage and the matching held after
  the augmentation. -/
  augStages : List (ℕ × Finset E)
  /-- The cost of the last stage, which ends with the termination of the algorithm. -/
  lastCost : ℕ

namespace GMGTrace

variable {E : Type*} (t : GMGTrace E)

/-- The matchings held by the algorithm: `∅` at the start (P1), then the matching after each
augmentation. -/
def matchings : List (Finset E) := ∅ :: t.augStages.map Prod.snd

/-- The returned matching: the matching changes only at augmentations (P2), so the algorithm
returns the matching held after the last augmentation, or `∅` if there is none. -/
def result : Finset E := (t.augStages.map Prod.snd).getLastD ∅

/-- The number of augmentations. -/
def numAug : ℕ := t.augStages.length

/-- The number of stages: every stage but the last ends with an augmentation. -/
def numStages : ℕ := t.numAug + 1

/-- The costs of the stages. -/
def stageCosts : List ℕ := t.augStages.map Prod.fst ++ [t.lastCost]

/-- The running time of the run: initialization plus all the stages. -/
def time : ℕ := t.initCost + t.stageCosts.sum

/-- (P2), cardinality part: every augmentation increases the cardinality of the matching by one. -/
def AugmentsByOne : Prop :=
  List.Chain (fun M M' : Finset E => M'.card = M.card + 1) ∅ (t.augStages.map Prod.snd)

theorem length_stageCosts : t.stageCosts.length = t.numStages := by
  simp [stageCosts, numStages, numAug]

/-- Along a chain in which every step increases the cardinality by one, the last set has `ℓ` more
elements than the first, where `ℓ` is the number of steps. -/
theorem card_getLastD_of_chain : ∀ (a : Finset E) (l : List (Finset E)),
    List.Chain (fun M M' : Finset E => M'.card = M.card + 1) a l →
      (l.getLastD a).card = a.card + l.length
  | a, [], _ => by simp
  | a, b :: l, h => by
    rw [List.chain_cons] at h
    rw [List.getLastD_cons, card_getLastD_of_chain b l h.2, h.1, List.length_cons]
    omega

/-- **The number of augmentations equals the cardinality of the returned matching** (Section 5.3 until 23 December 2026:
"by (P1) and (P2), the matching held by the algorithm after `j` augmentations has exactly `j`
edges"). -/
theorem numAug_eq_card_result (h : t.AugmentsByOne) : t.numAug = t.result.card := by
  have := card_getLastD_of_chain ∅ _ h
  simp only [card_empty, zero_add, List.length_map] at this
  rw [result, this, numAug]

end GMGTrace

variable {X E R : Type} [DecidableEq X] [DecidableEq E]
variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Literature hypothesis: properties (P1)–(P4) of the algorithm of Galil, Micali and Gabow**
([GMG86]: Z. Galil, S. Micali and H. Gabow, *An `O(EV log V)` algorithm for finding a maximal
weighted matching in general graphs*, SIAM J. Comput. 15 (1986) 120–130, as read off in Section 5.3
of the paper until 23 December 2026, `sec:proof-real`). `alg Γ w` is the algorithm run on the graph `Γ` with edge weights `w`,
written in the cost model, and `c` is the constant of (P4). For every simple graph `Γ`, there is a
run of the algorithm, recorded stage by stage, such that the value and the running time of
`alg Γ w` are the result and the time of the run, and:

* (P1) the algorithm starts from the empty matching (built into `GMGTrace.matchings`).
  [GMG86, Section 4.1, p. 124]: "We start with M = ∅ and u_i = (max w)/2 for all i and no
  blossoms (and no z_k's)."
* (P2) every stage ends either with an augmentation, which increases the cardinality of the
  matching by one, or with the termination; the matching changes only at augmentations
  (`GMGTrace.AugmentsByOne`, and `GMGTrace.result` is the matching after the last augmentation).
  [GMG86, Section 4.2, p. 124]: "the matching is augmented and we have two less exposed vertices
  … Each augmentation terminates a stage."; [GMG86, Section 4.3, p. 125]: "if δ = δ1, then after
  the change (2) is satisfied and we have a matching with maximal weight". The clause "the matching
  changes only at augmentations" (the rematching inside a blossom, which [GMG86, Section 4.3, p. 126]
  defers: "finding the alternating path within a blossom can be deferred to the time we expand it",
  belongs to the augmentation that requires it) is **read off**
  [GMG86] in Section 5.3 of the paper until 23 December 2026; it is not a verbatim statement of [GMG86].
* (P3) the returned matching has maximum weight. [GMG86, Section 4.1, p. 124]: "The resulting
  matching therefore has maximal weight".
* (P4) the initialization costs at most `c (n_Γ + m_Γ + 1)` and every stage costs at most
  `c (n_Γ + m_Γ ⌊log₂ n_Γ⌋ + 1)`. [GMG86, Section 6, p. 129]: "There are at most V augmentations.
  Between two augmentations we consider each edge at most twice and have O(E) operations on
  (generalized) p.q.'s.", each operation on a generalized priority queue taking `O(log V)` time
  ([GMG86, abstract and Section 2]); and on the same page: "the total number of blossoms that we
  traverse in one stage is O(V)". As stated in the paper's (P4) until 23 December 2026, the augmentation that ends a
  stage, including the rematching inside the blossoms of the augmenting path, takes `O(n_Γ)` time,
  and the last stage performs the same search as the others; this is why the per-stage bound is
  written `c (n_Γ + m_Γ log n_Γ + 1)`, with the term `n_Γ` (the additive `1` is the usual reading
  of an `O(·)` bound by a function that can vanish). The per-stage form of (P4) is **read off**
  [GMG86] in Section 5.3 of the paper until 23 December 2026; it is not a verbatim statement of [GMG86]. The term `n_Γ`
  also makes the hypothesis literal on graphs with isolated vertices (Phase III deletes the
  isolated vertices of `H⁺` before the call, so that `n_Γ ≤ 2 m_Γ` there, but the hypothesis is
  stated for every simple graph).

No bound on the number of stages or on the cardinality of the returned matching is assumed: both
are proved below (`GMG86Spec.numAug_le`). -/
structure GMG86Spec (alg : EdgeListGraph X E → (E → R) → TimeM (Finset E)) (c : ℕ) : Prop where
  run : ∀ (Γ : EdgeListGraph X E) (w : E → R), Γ.Simple → ∃ t : GMGTrace E,
    (alg Γ w).ret = t.result ∧ (alg Γ w).time = t.time ∧
    t.AugmentsByOne ∧
    Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset t.result ∧
    t.initCost ≤ c * (Γ.nV + Γ.nE + 1) ∧
    ∀ s ∈ t.stageCosts, s ≤ c * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)

namespace GMG86Spec

variable {alg : EdgeListGraph X E → (E → R) → TimeM (Finset E)} {c : ℕ}

/-- (P3): the returned matching has maximum weight. -/
theorem isMaxWeightMatching (h : GMG86Spec alg c) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple)
    (w : E → R) : Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset (alg Γ w).ret := by
  obtain ⟨t, hret, -, -, hP3, -⟩ := h.run Γ w hΓ
  rw [hret]; exact hP3

/-- **The count of Section 5.3.** If every maximum-weight matching of `Γ` has at most `r` edges,
every run of [GMG86] performs at most `r` augmentations and at most `r + 1` stages, and its running
time is at most `c (n_Γ + m_Γ + 1) + (r + 1) c (n_Γ + m_Γ ⌊log₂ n_Γ⌋ + 1)`. Proved from
(P1)–(P4). -/
theorem trace_bounds (h : GMG86Spec alg c) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) (w : E → R)
    {r : ℕ} (hr : ∀ M, Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset M → M.card ≤ r) :
    ∃ t : GMGTrace E, (alg Γ w).ret = t.result ∧ t.numAug ≤ r ∧ t.numStages ≤ r + 1 ∧
      (alg Γ w).time ≤ c * (Γ.nV + Γ.nE + 1) + (r + 1) * (c * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)) := by
  obtain ⟨t, hret, htime, hP2, hP3, hinit, hstage⟩ := h.run Γ w hΓ
  have haug : t.numAug ≤ r := by rw [t.numAug_eq_card_result hP2]; exact hr _ hP3
  have hst : t.numStages ≤ r + 1 := by simp only [GMGTrace.numStages]; omega
  refine ⟨t, hret, haug, hst, ?_⟩
  have hsum := List.sum_le_card_nsmul t.stageCosts _ hstage
  rw [smul_eq_mul, t.length_stageCosts] at hsum
  rw [htime, GMGTrace.time]
  have := Nat.mul_le_mul_right (c * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)) hst
  omega

/-- At most `r` augmentations (Section 5.3). -/
theorem numAug_le (h : GMG86Spec alg c) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) (w : E → R)
    {r : ℕ} (hr : ∀ M, Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset M → M.card ≤ r) :
    ∃ t : GMGTrace E, (alg Γ w).ret = t.result ∧ t.numAug ≤ r := by
  obtain ⟨t, h1, h2, -, -⟩ := h.trace_bounds hΓ w hr
  exact ⟨t, h1, h2⟩

/-- At most `r + 1` stages (Section 5.3). -/
theorem numStages_le (h : GMG86Spec alg c) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) (w : E → R)
    {r : ℕ} (hr : ∀ M, Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset M → M.card ≤ r) :
    ∃ t : GMGTrace E, (alg Γ w).ret = t.result ∧ t.numStages ≤ r + 1 := by
  obtain ⟨t, h1, -, h2, -⟩ := h.trace_bounds hΓ w hr
  exact ⟨t, h1, h2⟩

/-- **Running time of [GMG86] with few augmentations** (Section 5.3): if every maximum-weight
matching of `Γ` has at most `r` edges, the algorithm runs in
`c (n_Γ + m_Γ + 1) + (r + 1) c (n_Γ + m_Γ ⌊log₂ n_Γ⌋ + 1)` time, that is
`O(n_Γ + m_Γ + (r + 1)(n_Γ + m_Γ log n_Γ))`. -/
theorem time_le (h : GMG86Spec alg c) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) (w : E → R)
    {r : ℕ} (hr : ∀ M, Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset M → M.card ≤ r) :
    (alg Γ w).time ≤ c * (Γ.nV + Γ.nE + 1) + (r + 1) * (c * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)) := by
  obtain ⟨t, -, -, -, h4⟩ := h.trace_bounds hΓ w hr
  exact h4

end GMG86Spec

/-! ## Keeping one heaviest edge for each pair of end vertices -/

namespace Multigraph

variable (H : Multigraph X E)

/-- The specification of the removal of parallel edges (proof of Theorem 5.1): `es'` is a sublist
of `es` without repetitions and without two edges with the same ends, and for every edge of `es`
it contains an edge with the same ends and at least the same weight. -/
structure KeepsHeaviest (c : E → R) (es es' : List E) : Prop where
  sub : ∀ e ∈ es', e ∈ es
  nodup : es'.Nodup
  no_parallel : ∀ e ∈ es', ∀ f ∈ es', H.ends e = H.ends f → e = f
  heaviest : ∀ e ∈ es, ∃ e' ∈ es', H.ends e' = H.ends e ∧ c e ≤ c e'

omit [DecidableEq E] in
theorem src_mem_ends (e : E) : H.src e ∈ H.ends e := by simp [ends]

variable {H}

/-- **The maximum-weight matchings of `H̄` are maximum-weight matchings of `H⁺`** (proof of
Theorem 5.1): "a matching uses at most one edge between two vertices". If `es'` keeps a heaviest
edge of `es` for each pair of ends, every maximum-weight matching of the edges `es'` is a
maximum-weight matching of the edges `es`. -/
theorem KeepsHeaviest.isMaxWeightMatchingOn {c : E → R} {es es' : List E}
    (hk : H.KeepsHeaviest c es es') {M : Finset E}
    (hM : H.IsMaxWeightMatchingOn c es'.toFinset M) : H.IsMaxWeightMatchingOn c es.toFinset M := by
  obtain ⟨hMsub, hMm, hMmax⟩ := hM
  refine ⟨fun e he => List.mem_toFinset.2 (hk.sub e (List.mem_toFinset.1 (hMsub he))), hMm,
    fun M' hM'sub hM'm => ?_⟩
  have hrep : ∀ e ∈ es, ∃ e' ∈ es', H.ends e' = H.ends e ∧ c e ≤ c e' := hk.heaviest
  choose! f hfmem hfends hfle using hrep
  have hM'es : ∀ e ∈ M', e ∈ es := fun e he => List.mem_toFinset.1 (hM'sub he)
  -- distinct edges of a matching have disjoint ends, hence distinct representatives
  have hinj : Set.InjOn f M' := by
    intro e he e' he' hee'
    by_contra hne
    have hd := hM'm he he' hne
    rw [← hfends e (hM'es e he), ← hfends e' (hM'es e' he'), hee'] at hd
    exact Finset.disjoint_self_iff_empty _ |>.1 hd |>.symm ▸ (H.src_mem_ends (f e')) |>
      fun h => by simp at h
  have hmat : H.IsMatching (M'.image f) := by
    intro x hx y hy hxy
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    obtain ⟨e', he', rfl⟩ := mem_image.1 hy
    have hne : e ≠ e' := fun h => hxy (h ▸ rfl)
    rw [hfends e (hM'es e he), hfends e' (hM'es e' he')]
    exact hM'm he he' hne
  have hsub : M'.image f ⊆ es'.toFinset := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact List.mem_toFinset.2 (hfmem e (hM'es e he))
  calc wt c M' ≤ ∑ e ∈ M', c (f e) := Finset.sum_le_sum fun e he => hfle e (hM'es e he)
    _ = wt c (M'.image f) := by rw [wt, Finset.sum_image hinj]
    _ ≤ wt c M := hMmax _ hsub hmat

/-! ### The smaller and the larger end of an edge -/

variable (H) (key : X → ℕ)

/-- The end of `e` with the smaller identifier. -/
def lo (e : E) : X := if key (H.src e) ≤ key (H.tgt e) then H.src e else H.tgt e

/-- The end of `e` with the larger identifier. -/
def hi (e : E) : X := if key (H.src e) ≤ key (H.tgt e) then H.tgt e else H.src e

omit [DecidableEq E] in
theorem ends_eq_lo_hi (e : E) : H.ends e = {H.lo key e, H.hi key e} := by
  unfold ends lo hi
  split_ifs
  · rfl
  · exact Finset.pair_comm _ _

omit [DecidableEq E] in
theorem key_lo_lt_key_hi (hkey : Function.Injective key) (e : E) :
    key (H.lo key e) < key (H.hi key e) := by
  have hne : key (H.src e) ≠ key (H.tgt e) := fun h => H.src_ne_tgt e (hkey h)
  unfold lo hi
  split_ifs with h <;> omega

omit [DecidableEq E] in
/-- Two edges have the same ends if and only if they have the same smaller and larger ends. -/
theorem ends_eq_iff (hkey : Function.Injective key) (e f : E) :
    H.ends e = H.ends f ↔ H.lo key e = H.lo key f ∧ H.hi key e = H.hi key f := by
  constructor
  · intro h
    rw [H.ends_eq_lo_hi key e, H.ends_eq_lo_hi key f] at h
    have he := H.key_lo_lt_key_hi key hkey e
    have hf := H.key_lo_lt_key_hi key hkey f
    generalize H.lo key e = a at h he ⊢
    generalize H.hi key e = b at h he ⊢
    generalize H.lo key f = a' at h hf ⊢
    generalize H.hi key f = b' at h hf ⊢
    have h1 : a ∈ ({a', b'} : Finset X) := h ▸ by simp
    have h2 : b ∈ ({a', b'} : Finset X) := h ▸ by simp
    have h3 : a' ∈ ({a, b} : Finset X) := h.symm ▸ by simp
    simp only [mem_insert, mem_singleton] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with h3 | h3 <;>
      first | exact ⟨rfl, rfl⟩ | (subst h3; omega) | omega
  · rintro ⟨h1, h2⟩
    rw [H.ends_eq_lo_hi key e, H.ends_eq_lo_hi key f, h1, h2]

/-! ### The algorithm -/

variable (c : E → R)

/-- Pass 1: bucket sort of the edges by their smaller end. One array cell per vertex; for each
edge, its smaller end (five steps: read the two ends, read their two identifiers, compare them),
one read and one write. -/
def bucketM (xs : List X) (es : List E) : TimeM (X → List E) := do
  let B ← Arr.init xs []
  es.foldlM (fun B e => do
    let a ← steps 5 (H.lo key e)
    let l ← Arr.read B a
    Arr.write B a (e :: l)) B

/-- One step of the first scan of a bucket: record `e` in the cell of its larger end if the cell
is empty or holds a lighter edge. The larger end costs five steps (two ends, two identifiers, one
comparison); the test costs four (the emptiness test of the cell, two weight reads, one weight
comparison). -/
def bestStep (best : X → Option E) (e : E) : TimeM (X → Option E) := do
  let b ← steps 5 (H.hi key e)
  let cur ← Arr.read best b
  let better ← steps 4 (cur.all fun e' => decide (c e' < c e))
  if better then Arr.write best b (some e) else pure best

/-- One step of the second scan of a bucket: if the cell of the larger end of `e` holds an edge,
emit it and empty the cell (the larger end costs five steps, as in `bestStep`). -/
def emitStep (st : (X → Option E) × List E) (e : E) : TimeM ((X → Option E) × List E) := do
  let b ← steps 5 (H.hi key e)
  let cur ← Arr.read st.1 b
  match cur with
  | none => pure st
  | some e' => do
    let best ← Arr.write st.1 b none
    step (best, e' :: st.2)

/-- **Removal of parallel edges** (proof of Theorem 5.1): bucket the edges by their smaller end;
then, for each vertex `a`, scan the bucket of `a` twice, the first time to record in the array
`best` the heaviest edge for each larger end, the second time to emit the recorded edges and reset
the array. The vertex list `xs` lists every vertex once. -/
def removeParallelM (xs : List X) (es : List E) : TimeM (List E) := do
  let B ← H.bucketM key xs es
  let best ← Arr.init xs (none : Option E)
  let st ← xs.foldlM (fun st a => do
    let l ← Arr.read B a
    let best' ← l.foldlM (H.bestStep key c) st.1
    l.foldlM (H.emitStep key) (best', st.2)) (best, [])
  pure st.2

/-! ### Values -/

/-- The value of `bestStep`. -/
def bestUpd (best : X → Option E) (e : E) : X → Option E :=
  if (best (H.hi key e)).all (fun e' => decide (c e' < c e)) then
    Function.update best (H.hi key e) (some e) else best

/-- The value of `emitStep`. -/
def emitUpd (st : (X → Option E) × List E) (e : E) : (X → Option E) × List E :=
  match st.1 (H.hi key e) with
  | none => st
  | some e' => (Function.update st.1 (H.hi key e) none, e' :: st.2)

theorem ret_bestStep (best : X → Option E) (e : E) :
    (H.bestStep key c best e).ret = H.bestUpd key c best e := by
  unfold bestStep bestUpd
  simp only [ret_bind, ret_steps, Arr.ret_read]
  split_ifs <;> rfl

theorem time_bestStep_le (best : X → Option E) (e : E) : (H.bestStep key c best e).time ≤ 11 := by
  unfold bestStep
  simp only [time_bind, time_steps, Arr.time_read, ret_steps, Arr.ret_read]
  split_ifs <;> simp

theorem ret_emitStep (st : (X → Option E) × List E) (e : E) :
    (H.emitStep key st e).ret = H.emitUpd key st e := by
  unfold emitStep emitUpd
  simp only [ret_bind, ret_steps, ret_step, Arr.ret_read]
  split <;> rfl

theorem time_emitStep_le (st : (X → Option E) × List E) (e : E) :
    (H.emitStep key st e).time ≤ 8 := by
  unfold emitStep
  simp only [time_bind, time_steps, time_step, Arr.time_read, ret_steps, Arr.ret_read]
  split <;> simp

theorem ret_bucketM (xs : List X) (es : List E) :
    (H.bucketM key xs es).ret = fun a => (es.filter fun e => H.lo key e = a).reverse := by
  unfold bucketM
  simp only [ret_bind, Arr.ret_init, ret_foldlM, ret_steps, Arr.ret_read, Arr.ret_write]
  suffices h : ∀ (B : X → List E) (l : List E),
      l.foldl (fun B e => Function.update B (H.lo key e) (e :: B (H.lo key e))) B =
        fun a => (l.filter fun e => H.lo key e = a).reverse ++ B a by
    rw [h]; funext a; simp
  intro B l
  induction l generalizing B with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons, ih]
    funext a
    by_cases h : H.lo key e = a
    · subst h; simp
    · simp [h, Function.update_of_ne (Ne.symm h)]

/-! ### Correctness of the scans of one bucket -/

/-- The invariant of the first scan, after the prefix `p` of the bucket: the cell of `b` is empty
if no edge of `p` has larger end `b`, and otherwise holds a heaviest such edge. -/
def BestInv (p : List E) (best : X → Option E) : Prop :=
  ∀ b, match best b with
    | none => ∀ e ∈ p, H.hi key e ≠ b
    | some e' => e' ∈ p ∧ H.hi key e' = b ∧ ∀ e ∈ p, H.hi key e = b → c e ≤ c e'

theorem bestInv_nil : H.BestInv key c [] (fun _ => none) := fun _ => by simp

theorem bestInv_step {p : List E} {best : X → Option E} (h : H.BestInv key c p best) (e : E) :
    H.BestInv key c (p ++ [e]) (H.bestUpd key c best e) := by
  intro b
  unfold bestUpd
  have hb := h (H.hi key e)
  split_ifs with hbet
  · by_cases hbe : b = H.hi key e
    · subst hbe
      rw [Function.update_self]
      refine ⟨by simp, rfl, fun x hx hxb => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · revert hb hbet
        cases best (H.hi key e) with
        | none => intro hb _; exact absurd hxb (hb x hx)
        | some e' =>
          intro hb hbet
          simp only [Option.all_some, decide_eq_true_eq] at hbet
          exact (hb.2.2 x hx hxb).trans hbet.le
      · simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
    · rw [Function.update_of_ne hbe]
      have hb' := h b
      revert hb'
      cases best b with
      | none =>
        intro hb' x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hb' x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact Ne.symm hbe
      | some e' =>
        intro hb'
        refine ⟨List.mem_append_left _ hb'.1, hb'.2.1, fun x hx hxb => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hb'.2.2 x hx hxb
        · simp only [List.mem_singleton] at hx; subst hx; exact absurd hxb (Ne.symm hbe)
  · -- the cell of `hi e` holds an edge at least as heavy as `e`
    revert hb hbet
    cases hcell : best (H.hi key e) with
    | none => intro _ hbet; simp at hbet
    | some e' =>
      intro hb hbet
      simp only [Option.all_some, decide_eq_true_eq, not_lt] at hbet
      have hb' := h b
      revert hb'
      cases hbb : best b with
      | none =>
        intro hb' x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hb' x hx
        · simp only [List.mem_singleton] at hx; subst hx
          intro hxb; subst hxb; rw [hcell] at hbb; exact absurd hbb (by simp)
      | some e'' =>
        intro hb'
        refine ⟨List.mem_append_left _ hb'.1, hb'.2.1, fun x hx hxb => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hb'.2.2 x hx hxb
        · simp only [List.mem_singleton] at hx; subst hx; subst hxb
          rw [hcell] at hbb; cases hbb; exact hbet

theorem bestInv_foldl (l : List E) : ∀ (p : List E) (best : X → Option E),
    H.BestInv key c p best → H.BestInv key c (p ++ l) (l.foldl (H.bestUpd key c) best) := by
  induction l with
  | nil => intro p best h; simpa using h
  | cons e l ih =>
    intro p best h
    rw [List.foldl_cons, show p ++ e :: l = (p ++ [e]) ++ l by simp]
    exact ih _ _ (H.bestInv_step key c h e)

/-- The invariant of the second scan, after the prefix `p` of the bucket `l`, starting from the
array `best₁` produced by the first scan: the emitted list is `R ++ acc`, the cells of the larger
ends of `p` are empty and the others unchanged, the emitted edges are recorded edges with pairwise
distinct larger ends, and every larger end of `p` has been emitted. -/
def EmitInv (best₁ : X → Option E) (acc p : List E) (st : (X → Option E) × List E) : Prop :=
  ∃ R : List E, st.2 = R ++ acc ∧
    (∀ b, st.1 b = if ∃ e ∈ p, H.hi key e = b then none else best₁ b) ∧
    (∀ e' ∈ R, best₁ (H.hi key e') = some e' ∧ ∃ e ∈ p, H.hi key e = H.hi key e') ∧
    (R.map (H.hi key)).Nodup ∧
    (∀ e ∈ p, ∃ e' ∈ R, H.hi key e' = H.hi key e)

theorem emitInv_nil (best₁ : X → Option E) (acc : List E) :
    H.EmitInv key best₁ acc [] (best₁, acc) :=
  ⟨[], by simp, fun b => by simp, by simp, by simp, by simp⟩

theorem emitInv_step {best₁ : X → Option E} {acc p : List E} {st : (X → Option E) × List E}
    (h : H.EmitInv key best₁ acc p st) (hrec₁ : ∀ b e', best₁ b = some e' → H.hi key e' = b)
    (e : E) (he : best₁ (H.hi key e) ≠ none) :
    H.EmitInv key best₁ acc (p ++ [e]) (H.emitUpd key st e) := by
  obtain ⟨R, hR, hcell, hrec, hnd, hcov⟩ := h
  unfold emitUpd
  have hce := hcell (H.hi key e)
  split
  · -- the cell is empty: the larger end of `e` was already emitted
    rename_i hnone
    rw [hnone] at hce
    have hex : ∃ x ∈ p, H.hi key x = H.hi key e := by
      by_contra hn
      rw [if_neg hn] at hce
      exact he hce.symm
    refine ⟨R, hR, fun b => ?_, fun e' he' => ?_, hnd, fun x hx => ?_⟩
    · rw [hcell b]
      by_cases hb : b = H.hi key e
      · subst hb
        rw [if_pos hex, if_pos]
        obtain ⟨x, hx, hxe⟩ := hex
        exact ⟨x, List.mem_append_left _ hx, hxe⟩
      · congr 1
        apply propext
        constructor
        · rintro ⟨x, hx, hxb⟩; exact ⟨x, List.mem_append_left _ hx, hxb⟩
        · rintro ⟨x, hx, hxb⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact ⟨x, hx, hxb⟩
          · simp only [List.mem_singleton] at hx; subst hx; exact absurd hxb.symm hb
    · obtain ⟨h1, x, hx, hxe⟩ := hrec e' he'
      exact ⟨h1, x, List.mem_append_left _ hx, hxe⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hcov x hx
      · simp only [List.mem_singleton] at hx; subst hx
        obtain ⟨y, hy, hye⟩ := hex
        obtain ⟨e', he', he'y⟩ := hcov y hy
        exact ⟨e', he', he'y.trans hye⟩
  · -- the cell holds `e'`: emit it
    rename_i e' hsome
    rw [hsome] at hce
    have hnex : ¬ ∃ x ∈ p, H.hi key x = H.hi key e := by
      intro hex; rw [if_pos hex] at hce; exact absurd hce (by simp)
    rw [if_neg hnex] at hce
    have hhi : H.hi key e' = H.hi key e := hrec₁ _ _ hce.symm
    refine ⟨e' :: R, by simp [hR], fun b => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · by_cases hb : b = H.hi key e
      · subst hb
        dsimp only
        rw [Function.update_self, if_pos ⟨e, by simp, rfl⟩]
      · dsimp only
        rw [Function.update_of_ne hb, hcell b]
        congr 1
        apply propext
        constructor
        · rintro ⟨x, hx, hxb⟩; exact ⟨x, List.mem_append_left _ hx, hxb⟩
        · rintro ⟨x, hx, hxb⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact ⟨x, hx, hxb⟩
          · simp only [List.mem_singleton] at hx; subst hx; exact absurd hxb.symm hb
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by rw [hhi]; exact hce.symm, e, by simp, hhi.symm⟩
      · obtain ⟨h1, y, hy, hye⟩ := hrec x hx
        exact ⟨h1, y, List.mem_append_left _ hy, hye⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hnd⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hmem
      obtain ⟨-, y, hy, hyx⟩ := hrec x hx
      exact hnex ⟨y, hy, hyx.trans (hxe.trans hhi)⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, hyx⟩ := hcov x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hyx⟩
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨e', by simp, hhi⟩

theorem emitInv_foldl {best₁ : X → Option E} (hrec₁ : ∀ b e', best₁ b = some e' → H.hi key e' = b)
    {acc : List E} (l : List E) : ∀ (p : List E) (st : (X → Option E) × List E),
    (∀ e ∈ l, best₁ (H.hi key e) ≠ none) → H.EmitInv key best₁ acc p st →
      H.EmitInv key best₁ acc (p ++ l) (l.foldl (H.emitUpd key) st) := by
  induction l with
  | nil => intro p st _ h; simpa using h
  | cons e l ih =>
    intro p st hl h
    rw [List.foldl_cons, show p ++ e :: l = (p ++ [e]) ++ l by simp]
    exact ih _ _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (H.emitInv_step key h hrec₁ e (hl e List.mem_cons_self))

/-- **The two scans of one bucket**, starting from the empty array: they leave the array empty,
and they prepend to the output a list `R` of edges of the bucket with pairwise distinct larger ends
that contains, for every edge of the bucket, an edge with the same larger end and at least the
same weight. -/
theorem dedup_bucket (l acc : List E) :
    (l.foldl (H.emitUpd key) (l.foldl (H.bestUpd key c) (fun _ => none), acc)).1 =
        (fun _ => none) ∧
      ∃ R, (l.foldl (H.emitUpd key) (l.foldl (H.bestUpd key c) (fun _ => none), acc)).2 =
          R ++ acc ∧ (∀ e' ∈ R, e' ∈ l) ∧ (R.map (H.hi key)).Nodup ∧
        ∀ e ∈ l, ∃ e' ∈ R, H.hi key e' = H.hi key e ∧ c e ≤ c e' := by
  set best₁ := l.foldl (H.bestUpd key c) (fun _ => none) with hbest₁
  have hinv : H.BestInv key c l best₁ := by
    simpa using H.bestInv_foldl key c l [] _ (H.bestInv_nil key c)
  have hrec₁ : ∀ b e', best₁ b = some e' → H.hi key e' = b := by
    intro b e' h; have := hinv b; rw [h] at this; exact this.2.1
  have hmem₁ : ∀ b e', best₁ b = some e' → e' ∈ l ∧ ∀ e ∈ l, H.hi key e = b → c e ≤ c e' := by
    intro b e' h; have := hinv b; rw [h] at this; exact ⟨this.1, this.2.2⟩
  have hne : ∀ e ∈ l, best₁ (H.hi key e) ≠ none := by
    intro e he h; have := hinv (H.hi key e); rw [h] at this; exact this e he rfl
  obtain ⟨R, hR, hcell, hrec, hnd, hcov⟩ := by
    simpa using H.emitInv_foldl key hrec₁ l [] _ hne (H.emitInv_nil key best₁ acc)
  refine ⟨funext fun b => ?_, R, hR, fun e' he' => (hmem₁ _ _ (hrec e' he').1).1, hnd,
    fun e he => ?_⟩
  · rw [hcell b]
    split_ifs with h
    · rfl
    · cases hb : best₁ b with
      | none => rfl
      | some e' =>
        exact absurd ⟨e', (hmem₁ b e' hb).1, hrec₁ b e' hb⟩ h
  · obtain ⟨e', he', hhi⟩ := hcov e he
    refine ⟨e', he', hhi, ?_⟩
    have h1 := (hrec e' he').1
    exact (hmem₁ _ _ h1).2 e he hhi.symm

/-- The value of one iteration of the outer loop of `removeParallelM`. -/
def outerUpd (B : X → List E) (st : (X → Option E) × List E) (a : X) :
    (X → Option E) × List E :=
  (B a).foldl (H.emitUpd key) ((B a).foldl (H.bestUpd key c) st.1, st.2)

/-- The invariant of the outer loop of `removeParallelM`, after the vertices `P`. -/
def OutInv (es : List E) (P : List X) (st : (X → Option E) × List E) : Prop :=
  st.1 = (fun _ => none) ∧ (∀ e' ∈ st.2, e' ∈ es ∧ H.lo key e' ∈ P) ∧
    st.2.Pairwise (fun e f => ¬ (H.lo key e = H.lo key f ∧ H.hi key e = H.hi key f)) ∧
    ∀ e ∈ es, H.lo key e ∈ P →
      ∃ e' ∈ st.2, H.lo key e' = H.lo key e ∧ H.hi key e' = H.hi key e ∧ c e ≤ c e'

theorem outInv_foldl (es : List E) (xs : List X) : ∀ (P : List X) (st : (X → Option E) × List E),
    xs.Nodup → (∀ a ∈ xs, a ∉ P) → H.OutInv key c es P st →
      H.OutInv key c es (P ++ xs)
        (xs.foldl (H.outerUpd key c fun a => (es.filter fun e => H.lo key e = a).reverse) st) := by
  induction xs with
  | nil => intro P st _ _ h; simpa using h
  | cons a xs ih =>
    intro P st hnd hP h
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, show P ++ a :: xs = (P ++ [a]) ++ xs by simp]
    refine ih _ _ hnd.2 (fun b hb hbP => ?_) ?_
    · rcases List.mem_append.1 hbP with h' | h'
      · exact hP b (List.mem_cons_of_mem _ hb) h'
      · simp only [List.mem_singleton] at h'; subst h'; exact hnd.1 hb
    obtain ⟨h1, h2, h3, h4⟩ := h
    set l := (es.filter fun e => H.lo key e = a).reverse with hl
    have hlmem : ∀ e, e ∈ l ↔ e ∈ es ∧ H.lo key e = a := by
      intro e; simp [hl]
    unfold outerUpd
    rw [h1]
    obtain ⟨hz, R, hR, hRl, hRnd, hRcov⟩ := H.dedup_bucket key c l st.2
    refine ⟨hz, ?_, ?_, ?_⟩
    · rw [hR]
      intro e' he'
      rcases List.mem_append.1 he' with he' | he'
      · obtain ⟨hes, hlo⟩ := (hlmem e').1 (hRl e' he')
        exact ⟨hes, by simp [hlo]⟩
      · obtain ⟨hes, hlo⟩ := h2 e' he'
        exact ⟨hes, List.mem_append_left _ hlo⟩
    · rw [hR, List.pairwise_append]
      refine ⟨?_, h3, ?_⟩
      · have := (List.pairwise_map).1 hRnd
        exact this.imp fun hne hh => hne hh.2
      · intro e he f hf hh
        have hloe := ((hlmem e).1 (hRl e he)).2
        have hlof := (h2 f hf).2
        rw [← hh.1, hloe] at hlof
        exact hP a List.mem_cons_self hlof
    · intro e he hlo
      rcases List.mem_append.1 hlo with hlo | hlo
      · obtain ⟨e', he', h5, h6, h7⟩ := h4 e he hlo
        exact ⟨e', by rw [hR]; exact List.mem_append_right _ he', h5, h6, h7⟩
      · simp only [List.mem_singleton] at hlo
        obtain ⟨e', he', h5, h6⟩ := hRcov e ((hlmem e).2 ⟨he, hlo⟩)
        refine ⟨e', by rw [hR]; exact List.mem_append_left _ he', ?_, h5, h6⟩
        rw [((hlmem e').1 (hRl e' he')).2, hlo]

theorem ret_removeParallelM (xs : List X) (es : List E) :
    (H.removeParallelM key c xs es).ret =
      (xs.foldl (H.outerUpd key c fun a => (es.filter fun e => H.lo key e = a).reverse)
        ((fun _ => none), [])).2 := by
  unfold removeParallelM
  simp only [ret_bind, ret_pure, Arr.ret_init, ret_foldlM, Arr.ret_read, ret_bucketM]
  congr 1
  congr 1
  funext st a
  simp only [outerUpd, ret_foldlM, ret_bestStep, ret_emitStep]

/-- **Correctness of the removal of parallel edges**: the output keeps exactly one heaviest edge
for each pair of end vertices of the input edges. -/
theorem removeParallelM_keepsHeaviest (hkey : Function.Injective key) {xs : List X}
    (hxs : xs.Nodup) (hall : ∀ x, x ∈ xs) (es : List E) :
    H.KeepsHeaviest c es (H.removeParallelM key c xs es).ret := by
  rw [ret_removeParallelM]
  have h0 : H.OutInv key c es [] ((fun _ => none), []) := ⟨rfl, by simp, by simp, by simp⟩
  obtain ⟨-, h2, h3, h4⟩ := by
    simpa using H.outInv_foldl key c es xs [] _ hxs (by simp) h0
  have hsymm : Symmetric (fun e f : E => ¬ (H.lo key e = H.lo key f ∧ H.hi key e = H.hi key f)) :=
    fun e f h hh => h ⟨hh.1.symm, hh.2.symm⟩
  refine ⟨fun e he => (h2 e he).1, ?_, ?_, ?_⟩
  · exact h3.imp fun h he => h ⟨congrArg _ he, congrArg _ he⟩
  · intro e he f hf hef
    by_contra hne
    exact h3.forall hsymm he hf hne ((H.ends_eq_iff key hkey e f).1 hef)
  · intro e he
    obtain ⟨e', he', h5, h6, h7⟩ := h4 e he (hall _)
    exact ⟨e', he', (H.ends_eq_iff key hkey e' e).2 ⟨h5, h6⟩, h7⟩

/-! ### Cost -/

/-- The buckets of a bucket sort have `m` entries in total. -/
theorem sum_length_filter {f : E → X} {xs : List X} (hxs : xs.Nodup) (hmem : ∀ x, x ∈ xs)
    (es : List E) : (xs.map fun a => (es.filter fun e => f e = a).length).sum = es.length := by
  classical
  rw [← List.sum_toFinset _ hxs]
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.filter_cons, List.length_cons]
    have : ∀ a, (List.filter (fun x => decide (f x = a)) (e :: es)).length =
        (if f e = a then 1 else 0) + (es.filter fun x => f x = a).length := by
      intro a; by_cases h : f e = a <;> simp [List.filter_cons, h, Nat.add_comm]
    simp only [List.filter_cons] at this
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp [hmem, Nat.add_comm]

/-- **The removal of parallel edges takes `O(n + m)` time**: at most `3 n + 26 m` steps, for `n`
vertices and `m` edges. -/
theorem removeParallelM_time_le {xs : List X} (hxs : xs.Nodup) (hall : ∀ x, x ∈ xs)
    (es : List E) : (H.removeParallelM key c xs es).time ≤ 3 * xs.length + 26 * es.length := by
  unfold removeParallelM
  simp only [time_bind, time_pure, Arr.time_init, ret_bucketM]
  have hb : (H.bucketM key xs es).time ≤ xs.length + 7 * es.length := by
    unfold bucketM
    simp only [time_bind, Arr.time_init]
    have := time_foldlM_le (fun B e => do
      let a ← steps 5 (H.lo key e)
      let l ← Arr.read B a
      Arr.write B a (e :: l)) (fun _ : X => ([] : List E)) es 7 (fun b d _ => by simp)
    simp only [Arr.ret_init] at this
    exact Nat.add_le_add_left this _
  have ho := time_foldlM_le_sum (fun st a => do
      let l ← Arr.read (fun a => (es.filter fun e => H.lo key e = a).reverse) a
      let best' ← l.foldlM (H.bestStep key c) st.1
      l.foldlM (H.emitStep key) (best', st.2)) ((fun _ => none), []) xs
    (fun a => 1 + 19 * (es.filter fun e => H.lo key e = a).length) (fun st a _ => by
      simp only [time_bind, Arr.time_read, Arr.ret_read]
      have h1 := time_foldlM_le (H.bestStep key c) st.1
        (es.filter fun e => H.lo key e = a).reverse 11 (fun b d _ => H.time_bestStep_le key c b d)
      have h2 := time_foldlM_le (H.emitStep key)
        (((es.filter fun e => H.lo key e = a).reverse.foldlM (H.bestStep key c) st.1).ret, st.2)
        (es.filter fun e => H.lo key e = a).reverse 8 (fun b d _ => H.time_emitStep_le key b d)
      simp only [List.length_reverse] at h1 h2
      omega)
  have hsum : (xs.map fun a => 1 + 19 * (es.filter fun e => H.lo key e = a).length).sum =
      xs.length + 19 * es.length := by
    rw [List.sum_map_add, List.sum_map_mul_left, sum_length_filter hxs hall]
    simp
  rw [hsum] at ho
  simp only [Arr.ret_init, Nat.add_zero]
  calc _ ≤ (xs.length + 7 * es.length) + (xs.length + (xs.length + 19 * es.length)) :=
        Nat.add_le_add hb (Nat.add_le_add_left ho _)
    _ = _ := by ring

end Multigraph

/-! ## The disjoint union of a family of graphs (proof of Corollary 5.2) -/

section Sigma

variable {ι : Type} [DecidableEq ι] {X E : ι → Type} [∀ i, DecidableEq (X i)]
  [∀ i, DecidableEq (E i)]

/-- The disjoint union of a family of multigraphs: the vertices and the edges of the `i`-th one
are tagged with `i`. -/
def Multigraph.sigma (H : (i : ι) → Multigraph (X i) (E i)) :
    Multigraph (Σ i, X i) (Σ i, E i) where
  src e := ⟨e.1, (H e.1).src e.2⟩
  tgt e := ⟨e.1, (H e.1).tgt e.2⟩
  src_ne_tgt e h := (H e.1).src_ne_tgt e.2 (sigma_mk_injective h)

theorem Multigraph.ends_sigma (H : (i : ι) → Multigraph (X i) (E i)) (i : ι) (e : E i) :
    (Multigraph.sigma H).ends ⟨i, e⟩ = ((H i).ends e).map (Function.Embedding.sigmaMk i) := by
  simp [Multigraph.ends, Multigraph.sigma, Finset.map_insert]

theorem Multigraph.fst_of_mem_ends_sigma (H : (i : ι) → Multigraph (X i) (E i))
    {e : Σ i, E i} {x : Σ i, X i} (hx : x ∈ (Multigraph.sigma H).ends e) : x.1 = e.1 := by
  simp only [Multigraph.ends, Multigraph.sigma, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> rfl

/-- **The disjoint union of graphs given by edge lists** (proof of Corollary 5.2): the graphs
`Γ i` for the indices of the list `idx`, with tagged vertices and edges. -/
def EdgeListGraph.sigma (Γ : (i : ι) → EdgeListGraph (X i) (E i)) (idx : List ι) :
    EdgeListGraph (Σ i, X i) (Σ i, E i) :=
  ⟨Multigraph.sigma fun i => (Γ i).H, idx.flatMap fun i => (Γ i).vs.map (Sigma.mk i),
    idx.flatMap fun i => (Γ i).es.map (Sigma.mk i)⟩

/-- The edges of `M` in the `i`-th graph of a disjoint union. -/
noncomputable def EdgeListGraph.restr (M : Finset (Σ i, E i)) (i : ι) : Finset (E i) :=
  M.preimage (Sigma.mk i) sigma_mk_injective.injOn

namespace EdgeListGraph

variable (Γ : (i : ι) → EdgeListGraph (X i) (E i)) (idx : List ι)

theorem mem_es_sigma (i : ι) (e : E i) :
    (⟨i, e⟩ : Σ i, E i) ∈ (EdgeListGraph.sigma Γ idx).es ↔ i ∈ idx ∧ e ∈ (Γ i).es := by
  simp only [EdgeListGraph.sigma, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨j, hj, f, hf, h⟩
    cases h; exact ⟨hj, hf⟩
  · rintro ⟨hi, he⟩; exact ⟨i, hi, e, he, rfl⟩

theorem mem_vs_sigma (i : ι) (x : X i) :
    (⟨i, x⟩ : Σ i, X i) ∈ (EdgeListGraph.sigma Γ idx).vs ↔ i ∈ idx ∧ x ∈ (Γ i).vs := by
  simp only [EdgeListGraph.sigma, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨j, hj, f, hf, h⟩
    cases h; exact ⟨hj, hf⟩
  · rintro ⟨hi, he⟩; exact ⟨i, hi, x, he, rfl⟩

theorem nV_sigma : (EdgeListGraph.sigma Γ idx).nV = (idx.map fun i => (Γ i).nV).sum := by
  simp [EdgeListGraph.sigma, nV, List.length_flatMap]

theorem nE_sigma : (EdgeListGraph.sigma Γ idx).nE = (idx.map fun i => (Γ i).nE).sum := by
  simp [EdgeListGraph.sigma, nE, List.length_flatMap]

theorem nodup_flatMap_sigma {Y : ι → Type} (l : (i : ι) → List (Y i)) (hidx : idx.Nodup)
    (hl : ∀ i ∈ idx, (l i).Nodup) :
    (idx.flatMap fun i => (l i).map (Sigma.mk i)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i hi => (hl i hi).map sigma_mk_injective, ?_⟩
  refine hidx.pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, -, h⟩ := List.mem_map.1 hx'
  exact hij (congrArg Sigma.fst h).symm

/-- The disjoint union of simple graphs is simple. -/
theorem simple_sigma (hidx : idx.Nodup) (hΓ : ∀ i ∈ idx, (Γ i).Simple) :
    (EdgeListGraph.sigma Γ idx).Simple where
  vs_nodup := nodup_flatMap_sigma idx (fun i => (Γ i).vs) hidx fun i hi => (hΓ i hi).vs_nodup
  es_nodup := nodup_flatMap_sigma idx (fun i => (Γ i).es) hidx fun i hi => (hΓ i hi).es_nodup
  src_mem := by
    rintro ⟨i, e⟩ he
    obtain ⟨hi, he⟩ := (mem_es_sigma Γ idx i e).1 he
    exact (mem_vs_sigma Γ idx i _).2 ⟨hi, (hΓ i hi).src_mem e he⟩
  tgt_mem := by
    rintro ⟨i, e⟩ he
    obtain ⟨hi, he⟩ := (mem_es_sigma Γ idx i e).1 he
    exact (mem_vs_sigma Γ idx i _).2 ⟨hi, (hΓ i hi).tgt_mem e he⟩
  no_parallel := by
    rintro ⟨i, e⟩ he ⟨j, f⟩ hf hef
    obtain ⟨hi, he⟩ := (mem_es_sigma Γ idx i e).1 he
    obtain ⟨hj, hf⟩ := (mem_es_sigma Γ idx j f).1 hf
    have hsrc : (⟨i, (Γ i).H.src e⟩ : Σ i, X i) ∈ (EdgeListGraph.sigma Γ idx).H.ends ⟨j, f⟩ := by
      rw [← hef]; simp [Multigraph.ends, EdgeListGraph.sigma, Multigraph.sigma]
    have hij : i = j := Multigraph.fst_of_mem_ends_sigma (H := fun i => (Γ i).H) (e := ⟨j, f⟩)
      (x := ⟨i, (Γ i).H.src e⟩) hsrc
    subst hij
    change (Multigraph.sigma fun i => (Γ i).H).ends ⟨i, e⟩ =
      (Multigraph.sigma fun i => (Γ i).H).ends ⟨i, f⟩ at hef
    rw [Multigraph.ends_sigma, Multigraph.ends_sigma] at hef
    rw [(hΓ i hi).no_parallel e he f hf (Finset.map_injective _ hef)]

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **A maximum-weight matching of a disjoint union restricts to a maximum-weight matching of each
graph** (proof of Corollary 5.2: "a maximum-weight matching of their disjoint union restricts to a
maximum-weight matching of each of them"). -/
theorem isMaxWeightMatchingOn_restr {c : (Σ i, E i) → R} {M : Finset (Σ i, E i)}
    (hM : (EdgeListGraph.sigma Γ idx).H.IsMaxWeightMatchingOn c
      (EdgeListGraph.sigma Γ idx).es.toFinset M) {i : ι} (hi : i ∈ idx) :
    (Γ i).H.IsMaxWeightMatchingOn (fun e => c ⟨i, e⟩) (Γ i).es.toFinset (restr M i) := by
  obtain ⟨hMF, hMm, hMmax⟩ := hM
  have hdisj : ∀ (a b : Σ i, E i), a.1 ≠ b.1 →
      Disjoint ((Multigraph.sigma fun i => (Γ i).H).ends a)
        ((Multigraph.sigma fun i => (Γ i).H).ends b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab ((Multigraph.fst_of_mem_ends_sigma _ hxa).symm.trans
      (Multigraph.fst_of_mem_ends_sigma _ hxb))
  refine ⟨fun e he => ?_, fun e he f hf hef => ?_, fun M' hM'F hM' => ?_⟩
  · have := List.mem_toFinset.1 (hMF (mem_preimage.1 he))
    exact List.mem_toFinset.2 ((mem_es_sigma Γ idx i e).1 this).2
  · have h := hMm (mem_preimage.1 he) (mem_preimage.1 hf) (fun h => hef (sigma_mk_injective h))
    change Disjoint ((Multigraph.sigma fun i => (Γ i).H).ends ⟨i, e⟩)
      ((Multigraph.sigma fun i => (Γ i).H).ends ⟨i, f⟩) at h
    rwa [Multigraph.ends_sigma, Multigraph.ends_sigma, Finset.disjoint_map] at h
  · -- replace the edges of `M` in the `i`-th graph by `M'`
    set Mo := M.filter fun a => a.1 ≠ i
    set M'' := Mo ∪ M'.map (Function.Embedding.sigmaMk i)
    have hdo : Disjoint Mo (M'.map (Function.Embedding.sigmaMk i)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b, -, rfl⟩ := mem_map.1 hb
      exact (mem_filter.1 ha).2 rfl
    have hsub : M'' ⊆ (EdgeListGraph.sigma Γ idx).es.toFinset := by
      intro a ha
      rcases mem_union.1 ha with ha | ha
      · exact hMF (mem_filter.1 ha).1
      · obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
        exact List.mem_toFinset.2 ((mem_es_sigma Γ idx i b).2 ⟨hi, List.mem_toFinset.1 (hM'F hb)⟩)
    have hmat : (EdgeListGraph.sigma Γ idx).H.IsMatching M'' := by
      intro a ha b hb hab
      change Disjoint ((Multigraph.sigma fun i => (Γ i).H).ends a)
        ((Multigraph.sigma fun i => (Γ i).H).ends b)
      rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
      · exact hMm (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab
      · obtain ⟨f, -, rfl⟩ := mem_map.1 hb
        exact hdisj _ _ (mem_filter.1 ha).2
      · obtain ⟨e, -, rfl⟩ := mem_map.1 ha
        exact hdisj _ _ (Ne.symm (mem_filter.1 hb).2)
      · obtain ⟨e, he, rfl⟩ := mem_map.1 ha
        obtain ⟨f, hf, rfl⟩ := mem_map.1 hb
        have hef : e ≠ f := fun h => hab (h ▸ rfl)
        change Disjoint ((Multigraph.sigma fun i => (Γ i).H).ends ⟨i, e⟩)
          ((Multigraph.sigma fun i => (Γ i).H).ends ⟨i, f⟩)
        rw [Multigraph.ends_sigma, Multigraph.ends_sigma, Finset.disjoint_map]
        exact hM' he hf hef
    have h1 := hMmax M'' hsub hmat
    have hfi : M.filter (fun a => ¬ a.1 ≠ i) = (restr M i).map (Function.Embedding.sigmaMk i) := by
      ext ⟨j, e⟩
      simp only [mem_filter, not_not, mem_map, restr, mem_preimage,
        Function.Embedding.sigmaMk_apply]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨e, h, rfl⟩
      · rintro ⟨b, hb, h⟩; cases h; exact ⟨hb, rfl⟩
    have e1 : wt c M'' = wt c Mo + wt (fun e => c ⟨i, e⟩) M' := by
      unfold wt; rw [sum_union hdo, sum_map]; rfl
    have e2 : wt c M = wt c Mo + wt (fun e => c ⟨i, e⟩) (restr M i) := by
      unfold wt
      rw [← sum_filter_add_sum_filter_not M (fun a => a.1 ≠ i), hfi, sum_map]; rfl
    rw [e1, e2] at h1
    exact le_of_add_le_add_left h1

end EdgeListGraph

end Sigma

end MwssClawFree
