import MwssClawFree.Cost.MaxStableTriple
import MwssClawFree.Auxiliary.Turan

/-!
# Running time of Theorem 4.6 (maximum-weight stable sets when `α(G) ≤ 3`)

This file covers the running-time claim of **Theorem 4.6** (thm:alpha3): "Let `G` be a claw-free
graph with `n` vertices, `m` edges and arbitrary real vertex weights. In `O(n + m)` deterministic
time one can either produce a stable set of cardinality at least four, or certify that
`α(G) ≤ 3` and produce a maximum-weight stable set of `G`."

* **Proposition 4.5** (prop:cardinality, [NS17, Theorem 2.1]) is a literature result and enters as
  an explicit hypothesis `IsNS17CardTest G c₀ cardTest` on a procedure
  `cardTest : AdjList G → TimeM (Finset V)`: its output is a stable set with `min{α(G), 4}`
  vertices (`IsCardinalityCertificate`) and it performs at most `c₀ (n + m + 1)` steps.
  `NS17Hypothesis c₀ T` is the same hypothesis for a family `T` of procedures, one for every
  graph, with one constant `c₀`.
* `mwssAlphaLeThreeM cardTest I w` is the algorithm of the proof of Theorem 4.6: run `cardTest`,
  count the vertices of the certificate; if there are four, stop; otherwise a heaviest vertex
  (scan), an optimal pair (`optPairM`, Lemma 3.1), an optimal triple (`maxStableTripleM`,
  Theorem 4.4) and a heaviest of the at most four candidate sets.
* `ret_mwssAlphaLeThreeM`: its value is exactly `mwssAlphaLeThree G (cardTest I).ret w I.vs` (for
  every `cardTest`, with no hypothesis); `time_mwssAlphaLeThreeM_le`: on a claw-free graph it
  performs at most `(cardTest I).time + 1250 (n + m + 1)` steps (for every `cardTest`);
  `thm4_6_time_mwssAlphaLeThreeM`: under `IsNS17CardTest G c₀ cardTest`, value and
  `(1250 + c₀)(n + m + 1)` steps; `thm4_6_mwssAlphaLeThreeM`: correctness (via
  `thm4_6_mwssAlphaLeThree`) and running time together; `thm4_6_time_uniform`: the uniform
  statement over all `V : Type` and all claw-free graphs, used by Section 5.

## Modelling choices

* The certificate is a `Finset V`, stored as the list of its elements; its cardinality is counted
  by one scan (`cardM`, one step per element, written as a `Multiset.foldr` in `TimeM`), which
  costs at most `n` steps with no hypothesis (and at most `4` under `IsCardinalityCertificate`),
  followed by one comparison with `4`.
* The singleton of the heaviest vertex costs `1` step, the set of the optimal pair `2` steps, the
  list of the candidates one step per cell; the weight of each candidate (at most three vertices)
  is computed by `wtM` (`2 |C| ≤ 6` steps), the scan for a heaviest candidate is `targmax`
  (exactly `List.argmax`), and building the result `1` step.
* `optPairM` is run once by this algorithm and once inside `maxStableTripleM` (which needs the
  pair `s, t`); this only changes the constant.
-/

namespace MwssClawFree

open Finset TimeM

namespace Cost

/-! ## Counting the vertices of a set -/

section Count

variable {V : Type}

/-- One iteration of a count: after the previous iterations, add one to the counter (one
step). -/
def cntStep (_v : V) (acc : TimeM ℕ) : TimeM ℕ := do
  let k ← acc
  step (k + 1)

instance : LeftCommutative (cntStep (V := V)) :=
  ⟨fun _ _ acc => by
    ext
    · simp only [cntStep, ret_bind, ret_step]
    · simp only [cntStep, time_bind, time_step]⟩

/-- The cardinality of a set, by one scan of its elements (the set is stored as the list of its
elements, the underlying `Multiset` of the `Finset`): one step per element. -/
def cardM (C : Finset V) : TimeM ℕ := C.val.foldr cntStep (pure 0)

theorem cardM_multiset (s : Multiset V) :
    (s.foldr cntStep (pure 0)).ret = Multiset.card s ∧
      (s.foldr cntStep (pure 0)).time = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.foldr_cons]
    simp only [cntStep, ret_bind, time_bind, ret_step, time_step, ih.1, ih.2,
      Multiset.card_cons]
    exact ⟨trivial, trivial⟩

@[simp] theorem ret_cardM (C : Finset V) : (cardM C).ret = C.card := (cardM_multiset C.val).1

@[simp] theorem time_cardM (C : Finset V) : (cardM C).time = C.card := (cardM_multiset C.val).2

end Count

/-! ## The algorithm of Theorem 4.6 -/

section Alg

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Type} [AddCommGroup R] [LinearOrder R]

/-- The algorithm of the proof of **Theorem 4.6** (thm:alpha3) in the cost model. -/
def mwssAlphaLeThreeM (cardTest : AdjList G → TimeM (Finset V)) (I : AdjList G) (w : V → R) :
    TimeM (AlphaThreeResult V) := do
  let cert ← cardTest I
  let k ← cardM cert
  let big ← step (decide (4 ≤ k))
  if big then step (.stableFour cert)
  else do
    let oh ← targmax (Arr.read w) none I.vs
    let hs ← step (oh.map fun h => ({h} : Finset V))
    let op ← optPairM I w
    let ps ← steps 2 (op.map fun p => ({p.1, p.2} : Finset V))
    let ot ← maxStableTripleM I w
    let cands ← steps (1 + hs.toList.length + ps.toList.length + ot.toList.length)
      ((∅ : Finset V) :: (hs.toList ++ ps.toList ++ ot.toList))
    let best ← targmax (wtM w) none cands
    step (.mwss (best.getD ∅))

theorem ret_mwssAlphaLeThreeM (cardTest : AdjList G → TimeM (Finset V)) (I : AdjList G)
    (w : V → R) :
    (mwssAlphaLeThreeM cardTest I w).ret = mwssAlphaLeThree G (cardTest I).ret w I.vs := by
  unfold mwssAlphaLeThreeM mwssAlphaLeThree alphaThreeMWSS
  simp only [ret_bind, ret_cardM, ret_step]
  by_cases h : 4 ≤ (cardTest I).ret.card
  · simp only [h, decide_true, if_true, ret_step]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, ret_bind, ret_step]
    rw [ret_targmax_none (Arr.read w) w (fun _ => rfl), ret_optPairM, ret_maxStableTripleM,
      ret_steps, ret_steps, ret_targmax_none (wtM w) (wt w) (ret_wtM w)]
    rfl


omit [AddCommGroup R] in
theorem length_toList_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

/-- Running time of the algorithm of Theorem 4.6, excluding the cardinality test: for any
procedure `cardTest`, at most `(cardTest I).time + 1250 (n + m + 1)` steps on a claw-free
graph. -/
theorem time_mwssAlphaLeThreeM_le (hG : ClawFree G) (cardTest : AdjList G → TimeM (Finset V))
    (I : AdjList G) (w : V → R) :
    (mwssAlphaLeThreeM cardTest I w).time ≤
      (cardTest I).time + 1250 * (Fintype.card V + G.edgeFinset.card + 1) := by
  have hc : (cardTest I).ret.card ≤ Fintype.card V := card_le_univ _
  unfold mwssAlphaLeThreeM
  simp only [time_bind, ret_bind, time_cardM, ret_cardM, time_step, ret_step]
  split
  · simp only [time_step]; omega
  · simp only [time_bind, ret_bind, time_step, ret_step, time_steps, ret_steps]
    set oh := (targmax (Arr.read w) none I.vs).ret
    set op := (optPairM I w).ret
    set ot := (maxStableTripleM I w).ret
    have t1 := time_targmax_read_le w none I.vs
    rw [I.length_vs] at t1
    have t2 := lemma3_1_time_optPairM hG I w
    have t3 := time_maxStableTripleM_le hG I w
    have l1 := length_toList_le (oh.map fun h => ({h} : Finset V))
    have l2 := length_toList_le (op.map fun p => ({p.1, p.2} : Finset V))
    have l3 := length_toList_le ot
    have t4 := time_targmax_le_of_mem (wtM w) 6 (fun C => C.card ≤ 3)
      (fun C hC => by rw [time_wtM]; omega) none (fun _ h => by cases h)
      ((∅ : Finset V) :: ((oh.map fun h => ({h} : Finset V)).toList ++
        (op.map fun p => ({p.1, p.2} : Finset V)).toList ++ ot.toList))
      (fun C hC => by
        simp only [List.mem_cons, List.mem_append, Option.mem_toList, Option.mem_def,
          Option.map_eq_some_iff] at hC
        rcases hC with rfl | ((⟨h, -, rfl⟩ | ⟨p, -, rfl⟩) | hC)
        · simp
        · simp
        · exact card_le_two.trans (by norm_num)
        · exact card_le_three_of_maxStableTriple ((ret_maxStableTripleM I w).symm.trans hC))
    simp only [List.length_cons, List.length_append] at t4
    nlinarith

/-! ## The hypothesis of Proposition 4.5 (NS17, Theorem 2.1) -/

/-- **External hypothesis: Proposition 4.5** (prop:cardinality), the linear-time cardinality test
of Nobili and Sassano [NS17, Theorem 2.1]: "Let `G` be a claw-free graph. In `O(n + m)` time one
can construct a stable set of `G` of cardinality `min{α(G), 4}`." For a procedure
`cardTest : AdjList G → TimeM (Finset V)` working on the adjacency lists and a constant `c₀`:

* `cert`: its output is a stable set with exactly `min{α(G), 4}` vertices
  (`IsCardinalityCertificate`, as in `MwssClawFree.AlphaThree`);
* `time_le`: it performs at most `c₀ (n + m + 1)` steps.

The paper states the bound as `O(n + m)` ([NS17, Theorem 2.1, p. 3] states `O(|E|)` for every
claw-free graph; the paper's remark after Proposition 4.5 writes `O(n + m)` to cover isolated
vertices, which are removed in `O(n)` time, the returned set being completed with them). The form
`c₀ (n + m + 1)` is implied by `O(n + m)` (the `+ 1` only matters for the empty graph). This is a
literature result, not a contribution of the paper; it is the only hypothesis of the running-time
statements of Theorem 4.6. -/
structure IsNS17CardTest (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ : ℕ)
    (cardTest : AdjList G → TimeM (Finset V)) : Prop where
  cert : ∀ I, IsCardinalityCertificate G (cardTest I).ret
  time_le : ∀ I, (cardTest I).time ≤ c₀ * (Fintype.card V + G.edgeFinset.card + 1)

omit [Fintype V] [DecidableEq V] [AddCommGroup R] [LinearOrder R] in
/-- Some procedure satisfies the correctness part of the hypothesis (`cert`); only the time bound
is the external content of NS17. -/
theorem exists_cardTest_cert [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ T : AdjList G → TimeM (Finset V),
      ∀ I, IsCardinalityCertificate G (T I).ret := by
  obtain ⟨C, hC⟩ := exists_isCardinalityCertificate G
  exact ⟨fun _ => pure C, fun _ => hC⟩

/-! ## Theorem 4.6 -/

/-- **Theorem 4.6** (thm:alpha3), value and running time: the algorithm in the cost model returns
exactly `mwssAlphaLeThree G (cardTest I).ret w I.vs` (the verified function), and, under the
hypothesis of Proposition 4.5 (NS17) with constant `c₀`, performs at most
`(1250 + c₀)(n + m + 1)` steps on a claw-free graph. -/
theorem thm4_6_time_mwssAlphaLeThreeM (hG : ClawFree G) {c₀ : ℕ}
    {cardTest : AdjList G → TimeM (Finset V)} (hT : IsNS17CardTest G c₀ cardTest)
    (I : AdjList G) (w : V → R) :
    (mwssAlphaLeThreeM cardTest I w).ret = mwssAlphaLeThree G (cardTest I).ret w I.vs ∧
      (mwssAlphaLeThreeM cardTest I w).time ≤
        (1250 + c₀) * (Fintype.card V + G.edgeFinset.card + 1) := by
  refine ⟨ret_mwssAlphaLeThreeM cardTest I w, ?_⟩
  have h1 := time_mwssAlphaLeThreeM_le hG cardTest I w
  have h2 := hT.time_le I
  rw [Nat.add_mul]; omega

/-- **Theorem 4.6** (thm:alpha3), correctness and running time together. Let `G` be a claw-free
graph with `n` vertices, `m` edges and arbitrary weights, given by adjacency lists, and let
`cardTest` be the cardinality test of Proposition 4.5 (NS17, Theorem 2.1, hypothesis
`IsNS17CardTest` with constant `c₀`). Then the algorithm in the cost model

* returns a stable set with four vertices (the certificate) when `α(G) ≥ 4`;
* certifies `α(G) ≤ 3` and returns a maximum-weight stable set when `α(G) ≤ 3`;
* performs at most `(1250 + c₀)(n + m + 1)` steps, i.e. runs in `O(n + m)` time. -/
theorem thm4_6_mwssAlphaLeThreeM [IsOrderedAddMonoid R] (hG : ClawFree G) {c₀ : ℕ}
    {cardTest : AdjList G → TimeM (Finset V)} (hT : IsNS17CardTest G c₀ cardTest)
    (I : AdjList G) (w : V → R) :
    (alpha G ≤ 3 → ∃ S, (mwssAlphaLeThreeM cardTest I w).ret = .mwss S ∧ IsMWSS G w S) ∧
    (4 ≤ alpha G → (mwssAlphaLeThreeM cardTest I w).ret = .stableFour (cardTest I).ret ∧
        IsStable G (cardTest I).ret ∧ (cardTest I).ret.card = 4) ∧
    (mwssAlphaLeThreeM cardTest I w).time ≤
        (1250 + c₀) * (Fintype.card V + G.edgeFinset.card + 1) := by
  obtain ⟨hret, htime⟩ := thm4_6_time_mwssAlphaLeThreeM hG hT I w
  rw [hret]
  exact ⟨(thm4_6_mwssAlphaLeThree hG (hT.cert I) w I.mem_vs).1,
    (thm4_6_mwssAlphaLeThree hG (hT.cert I) w I.mem_vs).2, htime⟩

/-! ## The remark after Theorem 4.6: `O(m + 1)` when `α(G) ≤ 3` -/

/-- **The remark after Theorem 4.6** (first part): "When `α(G) ≤ 3`, Lemma 2.2 gives
`n² ≤ 3 (n + 2m)`, hence `n ≤ 3 + √(6m)`" (with `⌊√·⌋`, `Nat.sqrt`). -/
theorem card_le_three_add_sqrt (h3 : alpha G ≤ 3) :
    Fintype.card V ≤ 3 + Nat.sqrt (6 * G.edgeFinset.card) := by
  have hden := lemma2_2_density_of_alpha_le G h3
  set n := Fintype.card V
  set m := G.edgeFinset.card
  by_cases hn : n ≤ 3
  · omega
  obtain ⟨d, hnd⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
  rw [hnd] at hden ⊢
  have hd : d * d ≤ 6 * m := by nlinarith
  have := Nat.le_sqrt.2 hd
  omega

/-- `n + m + 1 ≤ 7 (m + 1)` when `α(G) ≤ 3`. -/
theorem card_add_edges_le_of_alpha_le_three (h3 : alpha G ≤ 3) :
    Fintype.card V + G.edgeFinset.card + 1 ≤ 7 * (G.edgeFinset.card + 1) := by
  have h1 := card_le_three_add_sqrt h3
  have h2 := Nat.sqrt_le_self (6 * G.edgeFinset.card)
  omega

/-- **The remark after Theorem 4.6** (second part): "so the bound of Theorem 4.6 is `O(m + 1)`":
under the hypothesis of Proposition 4.5 (NS17) with constant `c₀`, on a claw-free graph with
`α(G) ≤ 3` the algorithm of Theorem 4.6 performs at most `7 (1250 + c₀)(m + 1)` steps. -/
theorem thm4_6_time_le_edges (hG : ClawFree G) {c₀ : ℕ}
    {cardTest : AdjList G → TimeM (Finset V)} (hT : IsNS17CardTest G c₀ cardTest)
    (I : AdjList G) (w : V → R) (h3 : alpha G ≤ 3) :
    (mwssAlphaLeThreeM cardTest I w).time ≤ 7 * (1250 + c₀) * (G.edgeFinset.card + 1) := by
  have h := (thm4_6_time_mwssAlphaLeThreeM hG hT I w).2
  have h2 := Nat.mul_le_mul_left (1250 + c₀) (card_add_edges_le_of_alpha_le_three h3)
  calc _ ≤ _ := h
    _ ≤ (1250 + c₀) * (7 * (G.edgeFinset.card + 1)) := h2
    _ = _ := by ring

end Alg

/-! ## Interface: Theorem 4.6 for every graph, with a uniform constant -/

/-- A cardinality test for every graph (on `V : Type`): the procedure of Proposition 4.5. -/
abbrev CardTestFamily : Type 1 :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    AdjList G → TimeM (Finset V)

/-- **External hypothesis: Proposition 4.5** (NS17, Theorem 2.1) for every claw-free graph, with
one constant `c₀`: `IsNS17CardTest G c₀ (T G)` for every claw-free `G`. -/
def NS17Hypothesis (c₀ : ℕ) (T : CardTestFamily) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ClawFree G → IsNS17CardTest G c₀ (T G)

/-- **Theorem 4.6, running time, uniform form** (the interface used by the running-time results
of Section 5): under the hypothesis of Proposition 4.5 (NS17) with constant `c₀`, for every
`V : Type`, every claw-free graph `G` on `V` given by adjacency lists `I`, and all weights `w`,
the algorithm `mwssAlphaLeThreeM (T G)` returns exactly `mwssAlphaLeThree G (T G I).ret w I.vs`
and performs at most `(1250 + c₀)(n + m + 1)` steps. -/
theorem thm4_6_time_uniform {c₀ : ℕ} {T : CardTestFamily} (hT : NS17Hypothesis c₀ T) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ClawFree G → ∀ (I : AdjList G) {R : Type} [AddCommGroup R] [LinearOrder R] (w : V → R),
        (mwssAlphaLeThreeM (T G) I w).ret = mwssAlphaLeThree G (T G I).ret w I.vs ∧
        (mwssAlphaLeThreeM (T G) I w).time ≤
          (1250 + c₀) * (Fintype.card V + G.edgeFinset.card + 1) :=
  fun G _ hG I _ _ _ w => thm4_6_time_mwssAlphaLeThreeM hG (hT G hG) I w

end Cost

end MwssClawFree
