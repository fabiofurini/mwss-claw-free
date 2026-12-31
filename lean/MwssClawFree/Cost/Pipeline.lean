import MwssClawFree.Cost.Phase3
import MwssClawFree.Auxiliary.Turan

/-!
# Theorem 5.4, Corollary 5.5 and the end of Section 5.3: the running time for real weights

Paper objects covered (Section 5.1, the two paragraphs before Lemma 5.2, and Section 5.3,
`sec:proof-real`):

* the algorithm for a connected claw-free graph (`solveConnected`): the cardinality test of
  Proposition 4.5 and the algorithm of Theorem 4.6; if `α ≥ 4`, the decomposition of
  Proposition 5.1 ([NS21]); a `{claw, net}`-free graph is solved by [NS16]; otherwise Phase II
  (`NS21Output.phase2M`) and Phase III (`NS21Output.phase3M`);
* the reduction to connected graphs (`mwssClawFree`): the components are computed and solved one
  at a time, and the union of the returned sets is returned (Section 5.1, "finally, we reduce the
  problem to connected graphs"), with the sums `∑_D n_D² ≤ n²`, `∑_D n_D α(D) log n_D ≤
  n α(G) log n`, `∑_D m_D ≤ m` and at most `n` components;
* **Theorem 5.4** (`thm:global-real`): `theorem5_4`, the correctness and the bound
  `C (n² + n α(G) ⌊log₂ n⌋ + 1)`, with an explicit constant `C5_4` depending only on the constants of
  the literature hypotheses and on the constant of Theorem 4.6; and its "in particular" clause,
  `theorem5_4_quadratic`: `O(n²)` when `α(G) ⌊log₂ n⌋ ≤ K n`;
* the cost of Phase III in terms of `n` and `α(G)` (Section 5.3):
  `NS21Output.time_phase3M_le_alpha`, `O(n α(G) log n)`, and
  `NS21Output.time_phase3M_le_of_alpha_le`, `O(n log n)` for bounded `α`;
* **Corollary 5.5** (`cor:matching-reduction`): the algorithm `mwssClawFreeOneMatch` runs the
  algorithm for a connected graph on every component up to the construction of `H̄`
  (`prepConnected`), makes **one** call of the matching algorithm on the disjoint union `Γ` of the
  graphs `H̄` (`EdgeListGraph.sigma`), splits the matching among the components (a maximum-weight
  matching of `Γ` restricts to a maximum-weight matching of every `H̄`,
  `EdgeListGraph.isMaxWeightMatchingOn_restr`), and reconstructs every component. `corollary5_5`:
  for every matching algorithm returning a maximum-weight matching, it returns a maximum-weight
  stable set, `Γ` is simple with at most `3n` vertices and `3n` edges, and the running time is at
  most `C (n² + 1)` plus the time of the one call (`C = C5_5 …`, constants of the literature
  hypotheses and of Theorem 4.6 only); `corollary5_5_bound`: `C (n² + 1) + f (3n) (3n)` when the
  matching algorithm runs in at most `f n_Γ m_Γ` steps, `f` monotone;
* **the end of Section 5.3** (Corollary 19 until 23 December 2026, then Theorem 5.2 until 24 December, now a
  paragraph and a remark without a number): `corollary19`, the bound `C α(G) ⌊log₂ α(G)⌋ (n + m)`
  under the assumptions `m ≥ 1` and `α(G) ≥ 2` of the paper; `corollary19_general`, the bound
  `C (α(G) (⌊log₂ (α(G) + 2)⌋ + 1) (n + m + 1) + 1)` for every graph (the form of the paper until
  version 23 of 23 December 2026); and `corollary19_linear`: linear time
  `C_r (n + m + 1)` on claw-free graphs with `α(G) ≤ r`, for every fixed `r` (the central claim).

`⌊log₂⌋` is `Nat.log 2` throughout.

## Hypotheses

The literature results enter as the explicit hypotheses `ComponentsSpec` (linear-time connected
components), `NS17Spec` (Proposition 4.5), `NS16Spec` ([NS16]), `NS21Spec` (Proposition 5.1, proved in
`MwssClawFree.NS21.Spec` from the statements of [NS21] and [FOS14]) and
`GMG86SpecAll` ((P1)–(P4) of [GMG86], the names of Section 5.3 until 23 December 2026); the running time of Theorem 4.6 is the parameter
`thm4_6 : Thm4_6Cost R`, a result of the paper proved in `MwssClawFree.Cost.AlphaThree` and packaged in
`MwssClawFree.Cost.Main` (`thm4_6Proved`), not a hypothesis of the final theorems. No hypothesis bounds the number of augmentations or the cardinality
of a matching: the bound `α(G)` is Corollary 5.3 (`NS21Output.cardBound`) and the count of stages is
`GMG86Spec.time_le`.
-/

namespace MwssClawFree

open Finset TimeM

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ## The algorithm -/

section Algorithm

variable (comps : CompAlg) (ns17 : GraphAlg Finset) (thm4_6 : Thm4_6Cost R) (ns16 : MWSSAlg R)
  (ns21 : GraphAlg NS21Result) (mat : MatchAlg R)

/-- **The algorithm for a connected claw-free graph** (Section 5.1, last paragraph, and proof of
Theorem 5.4): run the test of Proposition 4.5 and the algorithm of Theorem 4.6; if it returns a
maximum-weight stable set (`α ≤ 3`), return it; otherwise (`α ≥ 4`) decompose with
Proposition 5.1; a `{claw, net}`-free graph is solved by [NS16], a decomposed graph by Phases II and
III. -/
def solveConnected {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) : TimeM (Finset W) := do
  let cert ← ns17 G I
  let r ← thm4_6.alg G I cert w
  match r with
  | .mwss S => pure S
  | .stableFour _ => do
    let d ← ns21 G I
    match d with
    | .clawNetFree => ns16 G I w
    | .strips o hL => do
      let T ← NS21Output.phase2M comps ns17 thm4_6 ns16 hL I.vs w
      o.phase3M T mat

/-- **The algorithm of Theorem 5.4**: compute the connected components, solve each of them with
`solveConnected`, and return the union of the returned stable sets. A component `K` is solved as a
graph on the vertex type `{x // x ∈ K.D}` with the weights `fun x => w x.1`; this is the relabelling
of the component to dense identifiers, charged `n_D + 2 m_D` steps by `byComponents`
(`relabelCost`). -/
def mwssClawFree {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) : TimeM (Finset W) := do
  let L ← comps G I
  byComponents L fun K => solveConnected comps ns17 thm4_6 ns16 ns21 mat _ K.I fun x => w x.1

end Algorithm

/-! ## Correctness -/

section Correctness

variable {comps : CompAlg} {ns17 : GraphAlg Finset} {thm4_6 : Thm4_6Cost R} {ns16 : MWSSAlg R}
  {ns21 : GraphAlg NS21Result} {mat : MatchAlg R} {cc c17 c16 c21 : ℕ}

theorem phase2OK_phase2M {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : NS21Output V} (hV : o.Valid R G) (hL : o.ListsOK) (hcf : ClawFree G)
    (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17) (h16 : NS16Spec ns16 c16)
    (xs : List V) (w : V → R) :
    NS21Output.Phase2OK o w (NS21Output.phase2M comps ns17 thm4_6 ns16 hL xs w).ret := by
  intro i
  rw [NS21Output.ret_phase2M]
  exact NS21Output.solveStrip_spec hV hcf hcomps h17 h16 i xs w

/-- **Correctness of the algorithm for a connected claw-free graph.** -/
theorem solveConnected_isMWSS (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) (hconn : G.Connected) :
    IsMWSS G w (solveConnected comps ns17 thm4_6 ns16 ns21 mat G I w).ret := by
  obtain ⟨hcert, -⟩ := h17 G I hcf
  have hret := thm4_6.ret_eq G I _ w hcf hcert
  unfold solveConnected
  simp only [ret_bind]
  revert hret
  generalize (thm4_6.alg G I (ns17 G I).ret w).ret = r
  intro hret
  cases r with
  | mwss S =>
    exact (thm4_6_mwssAlphaLeThree_eq_mwss hcf hcert I.mem_vs hret.symm).2
  | stableFour S =>
    have h4 := (thm4_6_eq_stableFour hcert hret.symm).2.2
    obtain ⟨hres, -⟩ := h21 G I hcf hconn h4
    dsimp only
    rw [ret_bind]
    revert hres
    generalize (ns21 G I).ret = d
    intro hres
    cases d with
    | clawNetFree => exact (h16 G I w hres hconn h4).1
    | strips o hL =>
      rw [ret_bind]
      exact NS21Output.phase3M_isMWSS hres
        (phase2OK_phase2M hres hL hcf hcomps h17 h16 I.vs w) hmat

/-- **Correctness of the algorithm of Theorem 5.4**: it returns a maximum-weight stable set of every
claw-free graph, for arbitrary weights. -/
theorem mwssClawFree_isMWSS (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) :
    IsMWSS G w (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).ret := by
  obtain ⟨hLc, -⟩ := hcomps G I
  unfold mwssClawFree
  simp only [ret_bind]
  exact byComponents_isMWSS hLc w fun K hK =>
    solveConnected_isMWSS hcomps h17 h16 h21 hmat _ K.I _ (hcf.indG K.D) (hLc.connected K hK)

end Correctness

/-! ## Elementary arithmetic -/

section Arith

theorem log_three_mul_le (n : ℕ) : Nat.log 2 (3 * n) ≤ Nat.log 2 n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : Nat.log 2 (3 * n) ≤ Nat.log 2 (n * 2 * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by norm_num) (by positivity),
    Nat.log_mul_base (by norm_num) (by omega)] at h1
  exact h1

theorem log_mul_le (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) a
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) b
  have h3 : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a).succ * 2 ^ (Nat.log 2 b).succ := Nat.mul_lt_mul'' h1 h2
      _ = _ := by rw [← pow_add]; congr 1; omega
  have := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) h3
  omega

/-- **The algebra of the remark at the end of Section 5.3, for every graph** (the form of the paper until version 23 of
23 December 2026, before the assumptions `m ≥ 1` and `α(G) ≥ 2`): if `r ≤ n` and
`n² ≤ r (n + 2m)` (Lemma 2.2), then `n² + n r log n + 1 ≤ 5 r (log(r + 2) + 1)(n + m + 1) + 1`. As in the paper,
`n r log n ≤ r log r · n + n²` (here `log n ≤ log r + log(⌊n/r⌋ + 1) + 1` and
`r log(⌊n/r⌋ + 1) ≤ r ⌊n/r⌋ ≤ n`). -/
theorem cor19_algebra_general (n m r : ℕ) (hr : r ≤ n) (hden : n ^ 2 ≤ r * (n + 2 * m)) :
    n ^ 2 + n * r * Nat.log 2 n + 1 ≤ 5 * (r * (Nat.log 2 (r + 2) + 1) * (n + m + 1)) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hden; omega
    · exact h
  set q := n / r
  have hq : n < r * (q + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < r by omega); simpa [q, Nat.mul_comm] using this
  have hrq : r * q ≤ n := Nat.mul_div_le n r
  clear_value q
  have hlog : Nat.log 2 n ≤ Nat.log 2 r + Nat.log 2 (q + 1) + 1 :=
    (Nat.log_mono_right hq.le).trans (log_mul_le r (q + 1) (by omega) (by omega))
  have hlq : Nat.log 2 (q + 1) ≤ q := by
    have := Nat.log_lt_self 2 (show q + 1 ≠ 0 by omega); omega
  have hA : n * r * Nat.log 2 n ≤ n * r * (Nat.log 2 r + 1) + n ^ 2 := by
    calc n * r * Nat.log 2 n ≤ n * r * (Nat.log 2 r + 1 + q) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = n * r * (Nat.log 2 r + 1) + n * (r * q) := by ring
      _ ≤ n * r * (Nat.log 2 r + 1) + n * n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hrq) _
      _ = _ := by ring
  have hL : Nat.log 2 r ≤ Nat.log 2 (r + 2) := Nat.log_mono_right (by omega)
  set L := Nat.log 2 (r + 2)
  have hB : n * r * (Nat.log 2 r + 1) ≤ r * (L + 1) * (n + m + 1) := by
    calc n * r * (Nat.log 2 r + 1) ≤ (n + m + 1) * r * (L + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = _ := by ring
  have hC : n ^ 2 ≤ 2 * (r * (L + 1) * (n + m + 1)) := by
    calc n ^ 2 ≤ r * (n + 2 * m) := hden
      _ ≤ r * (2 * (n + m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ r * (2 * ((L + 1) * (n + m + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
      _ = _ := by ring
  omega

/-- **The algebra of the remark at the end of Section 5.3** (Corollary 19 until 23 December 2026), under the assumptions of the paper
`m ≥ 1` and `α(G) ≥ 2` (Section 1): if `2 ≤ r ≤ n`, `m ≥ 1` and `n² ≤ r (n + 2m)` (Lemma 2.2), then
`n² + n r log n + 1 ≤ 31 r log r (n + m)`. Derived from `cor19_algebra_general` with
`log(r + 2) + 1 ≤ 3 log r` (since `log(r + 2) ≤ log(2r) = log r + 1` and `log r ≥ 1`),
`n + m + 1 ≤ 2 (n + m)` and `1 ≤ r log r (n + m)`. -/
theorem cor19_algebra (n m r : ℕ) (hr : r ≤ n) (hden : n ^ 2 ≤ r * (n + 2 * m)) (hr2 : 2 ≤ r)
    (hm : 1 ≤ m) :
    n ^ 2 + n * r * Nat.log 2 n + 1 ≤ 31 * (r * Nat.log 2 r * (n + m)) := by
  have h := cor19_algebra_general n m r hr hden
  have hL1 : 1 ≤ Nat.log 2 r := Nat.log_pos (by norm_num) hr2
  have hL : Nat.log 2 (r + 2) + 1 ≤ 3 * Nat.log 2 r := by
    have h1 : Nat.log 2 (r + 2) ≤ Nat.log 2 (r * 2) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (r * 2) = Nat.log 2 r + 1 := Nat.log_mul_base (by norm_num) (by omega)
    omega
  have hN : n + m + 1 ≤ 2 * (n + m) := by omega
  have hrL : 1 ≤ r * Nat.log 2 r := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpos : 1 ≤ r * Nat.log 2 r * (n + m) := by
    calc 1 = 1 * 1 := rfl
      _ ≤ r * Nat.log 2 r * (n + m) := Nat.mul_le_mul hrL (by omega)
  calc n ^ 2 + n * r * Nat.log 2 n + 1
      ≤ 5 * (r * (Nat.log 2 (r + 2) + 1) * (n + m + 1)) + 1 := h
    _ ≤ 5 * (r * (3 * Nat.log 2 r) * (2 * (n + m))) + r * Nat.log 2 r * (n + m) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.mul_le_mul_left r hL) hN)) hpos
    _ = 31 * (r * Nat.log 2 r * (n + m)) := by ring

/-- The bound of Section 5.3 for `n_Γ ≤ 3n`, `m_Γ ≤ 3n` and `r = a ≤ n`, in the form of
Theorem 5.4. -/
theorem gmg_budget_le (c n a : ℕ) (ha : a ≤ n) :
    c * (6 * n + 1) + (a + 1) * (c * (3 * n + 3 * n * (Nat.log 2 n + 2) + 1)) ≤
      28 * c * (n ^ 2 + n * a * Nat.log 2 n + 1) := by
  have hL : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  set L := Nat.log 2 n
  have h1 : n * a ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ ha
  have h2 : n * L ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hL
  have h3 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have e : (a + 1) * (3 * n + 3 * n * (L + 2) + 1) ≤ 22 * (n ^ 2 + n * a * L + 1) := by
    have : (a + 1) * (3 * n + 3 * n * (L + 2) + 1) =
        3 * (n * a * L) + 9 * (n * a) + a + 3 * (n * L) + 9 * n + 1 := by ring
    rw [this]; omega
  calc c * (6 * n + 1) + (a + 1) * (c * (3 * n + 3 * n * (L + 2) + 1))
      = c * (6 * n + 1) + c * ((a + 1) * (3 * n + 3 * n * (L + 2) + 1)) := by ring
    _ ≤ c * (6 * (n ^ 2 + n * a * L + 1)) + c * (22 * (n ^ 2 + n * a * L + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ e)
    _ = _ := by ring

theorem alpha_le_card {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    alpha G ≤ Fintype.card W := by
  obtain ⟨S, -, h⟩ := exists_stable_card_alpha G
  rw [← h]; exact card_le_univ S

theorem mul_le_mul_of_le_k {c a X k : ℕ} (h : a ≤ k * X) : c * a ≤ k * (c * X) := by
  calc c * a ≤ c * (k * X) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end Arith

/-! ## Running time -/

section Time

variable {comps : CompAlg} {ns17 : GraphAlg Finset} {thm4_6 : Thm4_6Cost R} {ns16 : MWSSAlg R}
  {ns21 : GraphAlg NS21Result} {mat : MatchAlg R} {cc c17 c16 c21 : ℕ}

/-- The constant of Phase II (`NS21Output.time_phase2M_le`). -/
def phase2Const (cc c17 c16 C4_6 : ℕ) : ℕ := 2 * (4 * (2 * (cc + (c17 + C4_6 + c16)) + 16) + 3) + 2

/-- The constant of the quadratic part of the algorithm for a connected graph. -/
def connConst (cc c17 c16 c21 C4_6 : ℕ) : ℕ :=
  2 * c17 + 2 * C4_6 + c21 + 3 * c16 + 3 * phase2Const cc c17 c16 C4_6 + 200

/-- **Cost of the algorithm for a connected claw-free graph** (Lemma 5.2 and proof of Theorem 5.4):
`O(n²)` plus the time `B` of the matching call, where `B` bounds the running time of the matching
algorithm on every simple graph with at most `3n` vertices and `3n` edges all of whose
maximum-weight matchings have at most `α(G)` edges and whose edge weights lie in `[0, Wb]`, for a
bound `Wb ≥ ∑_v |w(v)|`. The matching algorithm is assumed correct (P3) only to bound the size of
the matching it returns (`NS21Output.time_phase3M_le`). -/
theorem time_solveConnected_le (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) (hconn : G.Connected) {Wb : R}
    (hWb : ∑ v, |w v| ≤ Wb) {B : ℕ}
    (hB : ∀ {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (c : E → R),
      Γ.Simple → Γ.nV ≤ 3 * Fintype.card W → Γ.nE ≤ 3 * Fintype.card W →
      (∀ M, Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset M → M.card ≤ alpha G) →
      (∀ e ∈ Γ.es, 0 ≤ c e ∧ c e ≤ Wb) → (mat Γ c).time ≤ B) :
    (solveConnected comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
      connConst cc c17 c16 c21 thm4_6.C * (Fintype.card W ^ 2 + 1) + B := by
  obtain ⟨hcert, h17t⟩ := h17 G I hcf
  have hret := thm4_6.ret_eq G I _ w hcf hcert
  have h13t := thm4_6.time_le G I _ w hcf hcert
  beta_reduce at h17t h13t hret hcert
  have hm : G.edgeFinset.card ≤ Fintype.card W ^ 2 := by
    rw [sq]; exact card_edgeFinset_le_sq G
  have hn : Fintype.card W ≤ Fintype.card W ^ 2 := Nat.le_self_pow (by norm_num) _
  have hs : Fintype.card W * Nat.sqrt G.edgeFinset.card ≤ Fintype.card W ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (sqrt_edges_le G)
  have e17 : (ns17 G I).time ≤ 2 * (c17 * (Fintype.card W ^ 2 + 1)) :=
    h17t.trans (mul_le_mul_of_le_k (by omega))
  have e13 : (thm4_6.alg G I (ns17 G I).ret w).time ≤ 2 * (thm4_6.C * (Fintype.card W ^ 2 + 1)) :=
    h13t.trans (mul_le_mul_of_le_k (by omega))
  unfold solveConnected
  simp only [time_bind]
  revert hret
  generalize (thm4_6.alg G I (ns17 G I).ret w) = r at e13
  intro hret
  simp only [connConst, Nat.add_mul, Nat.mul_assoc]
  cases hrr : r.ret with
  | mwss S =>
    simp only [time_pure]
    omega
  | stableFour S =>
    rw [hrr] at hret
    have h4 := (thm4_6_eq_stableFour hcert hret.symm).2.2
    obtain ⟨hres, h21t⟩ := h21 G I hcf hconn h4
    have e21 : (ns21 G I).time ≤ c21 * (Fintype.card W ^ 2 + 1) := h21t
    dsimp only
    rw [time_bind]
    beta_reduce at hres
    revert hres
    generalize (ns21 G I) = d at e21
    intro hres
    cases hd : d.ret with
    | clawNetFree =>
      rw [hd] at hres
      have e16 : (ns16 G I w).time ≤ 3 * (c16 * (Fintype.card W ^ 2 + 1)) :=
        (h16 G I w hres hconn h4).2.trans (mul_le_mul_of_le_k (by omega))
      dsimp only
      omega
    | strips o hL =>
      rw [hd] at hres
      dsimp only
      rw [time_bind]
      have e2 : (NS21Output.phase2M comps ns17 thm4_6 ns16 hL I.vs w).time ≤
          phase2Const cc c17 c16 thm4_6.C *
            (Fintype.card W ^ 2 + Fintype.card W + G.edgeFinset.card + 1) :=
        NS21Output.time_phase2M_le hres hcf hcomps h17 h16 I.vs I.length_vs w
      have e2' := e2.trans (mul_le_mul_of_le_k (k := 3) (X := Fintype.card W ^ 2 + 1)
        (by omega))
      have hT := phase2OK_phase2M (thm4_6 := thm4_6) hres hL hcf hcomps h17 h16 I.vs w
      set T := (NS21Output.phase2M comps ns17 thm4_6 ns16 hL I.vs w).ret
      have e3 := NS21Output.time_phase3M_le hres hT hmat
      have hk : o.k ≤ Fintype.card W := by
        have := o.C.card_le; simpa using this
      have hkc := o.kc_le hres.cls_used
      have eB := hB (o.barGraph T) (o.replW T) (o.simple_bar T)
        ((o.nV_bar_le T).trans (by omega)) ((o.nE_bar_le T).trans (by omega))
        (fun M hM => NS21Output.cardBound hres hT M hM)
        (fun e _ => ⟨(o.replW_bounds hT e).1, (o.replW_bounds hT e).2.trans hWb⟩)
      omega

/-- **Cost of the algorithm of Theorem 5.4, component by component**: the components cost
`O(n + m)` (including the relabelling of every component, `n_D + 2 m_D` steps), and each component
`D` costs `O(n_D²)` plus the time of its matching call, bounded by `Bf n_D α(D)`. -/
theorem time_mwssClawFree_le_sum (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) {Wb : R} (hWb : ∑ v, |w v| ≤ Wb)
    {Bf : ℕ → ℕ → ℕ}
    (hB : ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (G' : SimpleGraph W') [DecidableRel G'.Adj]
      {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (c : E → R),
      Γ.Simple → Γ.nV ≤ 3 * Fintype.card W' → Γ.nE ≤ 3 * Fintype.card W' →
      (∀ M, Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset M → M.card ≤ alpha G') →
      (∀ e ∈ Γ.es, 0 ≤ c e ∧ c e ≤ Wb) → (mat Γ c).time ≤ Bf (Fintype.card W') (alpha G')) :
    (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
      (cc + 2) * (Fintype.card W + G.edgeFinset.card + 1) +
        ∑ K ∈ (comps G I).ret.toFinset, (connConst cc c17 c16 c21 thm4_6.C * (K.D.card ^ 2 + 1) +
          Bf K.D.card (alpha (indG G K.D)) + K.D.card) := by
  obtain ⟨hLc, hct⟩ := hcomps G I
  beta_reduce at hLc hct
  unfold mwssClawFree
  simp only [time_bind]
  have hb := time_byComponents_le (comps G I).ret (fun K =>
    solveConnected comps ns17 thm4_6 ns16 ns21 mat _ K.I fun x => w x.1)
  have hterm : ∀ K ∈ (comps G I).ret,
      (solveConnected comps ns17 thm4_6 ns16 ns21 mat _ K.I fun x => w x.1).time + 2 * K.D.card +
        2 * (indG G K.D).edgeFinset.card ≤
      (connConst cc c17 c16 c21 thm4_6.C * (K.D.card ^ 2 + 1) +
        Bf K.D.card (alpha (indG G K.D)) + K.D.card) + (K.D.card + 2 * (indG G K.D).edgeFinset.card) := by
    intro K hK
    have hWK : ∑ x : {x // x ∈ K.D}, |w x.1| ≤ Wb := by
      refine le_trans ?_ hWb
      rw [Finset.sum_coe_sort K.D (fun v => |w v|)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => abs_nonneg (w v)
    have h := time_solveConnected_le (thm4_6 := thm4_6) (mat := mat) hcomps h17 h16 h21 hmat _ K.I
      (fun x => w x.1) (hcf.indG K.D) (hLc.connected K hK) hWK (hB (indG G K.D))
    rw [Fintype.card_coe] at h
    have h' := Nat.add_le_add_right h (2 * K.D.card + 2 * (indG G K.D).edgeFinset.card)
    rw [← Nat.add_assoc] at h'
    refine h'.trans (le_of_eq ?_)
    ring
  have hs := List.sum_le_sum hterm
  rw [hLc.sum_map_eq, hLc.sum_map_eq] at hs
  rw [hLc.sum_map_eq] at hb
  have hsplit : ∑ K ∈ (comps G I).ret.toFinset,
      ((connConst cc c17 c16 c21 thm4_6.C * (K.D.card ^ 2 + 1) +
        Bf K.D.card (alpha (indG G K.D)) + K.D.card) + (K.D.card + 2 * (indG G K.D).edgeFinset.card)) =
      ∑ K ∈ (comps G I).ret.toFinset, (connConst cc c17 c16 c21 thm4_6.C * (K.D.card ^ 2 + 1) +
        Bf K.D.card (alpha (indG G K.D)) + K.D.card) +
      (∑ K ∈ (comps G I).ret.toFinset, K.D.card +
        2 * ∑ K ∈ (comps G I).ret.toFinset, (indG G K.D).edgeFinset.card) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  rw [hsplit] at hs
  have hn := hLc.sum_card_D
  have hm := hLc.sum_edges_le
  rw [Nat.add_mul cc 2]
  omega

/-- The explicit constant of Theorem 5.4. -/
def C5_4 (cc c17 c16 c21 cG C4_6 : ℕ) : ℕ :=
  2 * (connConst cc c17 c16 c21 C4_6 + 28 * cG) + 3 * (cc + 2) + 1

/-- **Theorem 5.4** (`thm:global-real`), with its explicit constant: the algorithm `mwssClawFree`
(with the algorithm of [GMG86] as matching algorithm) returns a maximum-weight stable set of every
claw-free graph with arbitrary real weights, in at most
`C5_4 · (n² + n α(G) ⌊log₂ n⌋ + 1)` steps. -/
theorem theorem5_4_explicit (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) {cG : ℕ} (hgmg : GMG86SpecAll mat cG)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) :
    IsMWSS G w (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
    (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
      C5_4 cc c17 c16 c21 cG thm4_6.C *
        (Fintype.card W ^ 2 + Fintype.card W * alpha G * Nat.log 2 (Fintype.card W) + 1) := by
  refine ⟨mwssClawFree_isMWSS hcomps h17 h16 h21 hgmg.matchCorrect G I w hcf, ?_⟩
  -- the budget of a matching call, from the count of Section 5.3 and Corollary 5.3
  set Bf : ℕ → ℕ → ℕ := fun n a =>
    cG * (6 * n + 1) + (a + 1) * (cG * (3 * n + 3 * n * (Nat.log 2 n + 2) + 1))
  have hB : ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (G' : SimpleGraph W') [DecidableRel G'.Adj]
      {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (c : E → R),
      Γ.Simple → Γ.nV ≤ 3 * Fintype.card W' → Γ.nE ≤ 3 * Fintype.card W' →
      (∀ M, Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset M → M.card ≤ alpha G') →
      (∀ e ∈ Γ.es, 0 ≤ c e ∧ c e ≤ ∑ v, |w v|) →
      (mat Γ c).time ≤ Bf (Fintype.card W') (alpha G') := by
    intro W' _ _ G' _ X E _ _ Γ c hΓ hnV hnE hr _
    have h := (hgmg (X := X) (E := E)).time_le hΓ c hr
    beta_reduce at h
    have hlog : Nat.log 2 Γ.nV ≤ Nat.log 2 (Fintype.card W') + 2 :=
      (Nat.log_mono_right hnV).trans (log_three_mul_le _)
    have h1 : Γ.nE * Nat.log 2 Γ.nV ≤ 3 * Fintype.card W' * (Nat.log 2 (Fintype.card W') + 2) :=
      Nat.mul_le_mul hnE hlog
    have h2 := Nat.mul_le_mul_left (alpha G' + 1) (Nat.mul_le_mul_left cG
      (show Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1 ≤
        3 * Fintype.card W' + 3 * Fintype.card W' * (Nat.log 2 (Fintype.card W') + 2) + 1 by omega))
    have h3 := Nat.mul_le_mul_left cG (show Γ.nV + Γ.nE + 1 ≤ 6 * Fintype.card W' + 1 by omega)
    simp only [Bf]
    omega
  have ht := time_mwssClawFree_le_sum (thm4_6 := thm4_6) hcomps h17 h16 h21 hgmg.matchCorrect G I w
    hcf le_rfl hB
  obtain ⟨hLc, -⟩ := hcomps G I
  beta_reduce at hLc ht
  set L := (comps G I).ret
  set n := Fintype.card W with hn_def
  set α := alpha G
  set lg := Nat.log 2 n
  set Kc := connConst cc c17 c16 c21 thm4_6.C
  -- per component
  have hper : ∀ K ∈ L.toFinset, Kc * (K.D.card ^ 2 + 1) + Bf K.D.card (alpha (indG G K.D)) +
      K.D.card ≤ (Kc + 28 * cG) * K.D.card ^ 2 + (Kc + 28 * cG) * (n * alpha (indG G K.D) * lg) +
        (Kc + 28 * cG) + K.D.card := by
    intro K hK
    have ha : alpha (indG G K.D) ≤ K.D.card := by
      have := alpha_le_card (indG G K.D); rwa [Fintype.card_coe] at this
    have hb := gmg_budget_le cG K.D.card _ ha
    have hDn : K.D.card ≤ n := card_le_univ _
    have hlg : Nat.log 2 K.D.card ≤ lg := Nat.log_mono_right hDn
    have hmono : K.D.card * alpha (indG G K.D) * Nat.log 2 K.D.card ≤
        n * alpha (indG G K.D) * lg := Nat.mul_le_mul (Nat.mul_le_mul_right _ hDn) hlg
    have := Nat.mul_le_mul_left (28 * cG) hmono
    simp only [Bf]
    have e : (Kc + 28 * cG) * K.D.card ^ 2 + (Kc + 28 * cG) * (n * alpha (indG G K.D) * lg) +
        (Kc + 28 * cG) + K.D.card = Kc * (K.D.card ^ 2 + 1) + Kc * (n * alpha (indG G K.D) * lg) +
        28 * cG * (K.D.card ^ 2 + n * alpha (indG G K.D) * lg + 1) + K.D.card := by ring
    rw [e]
    have e2 : 28 * cG * (K.D.card ^ 2 + K.D.card * alpha (indG G K.D) * Nat.log 2 K.D.card + 1) =
        28 * cG * K.D.card ^ 2 + 28 * cG * (K.D.card * alpha (indG G K.D) * Nat.log 2 K.D.card) +
          28 * cG := by ring
    have e3 : 28 * cG * (K.D.card ^ 2 + n * alpha (indG G K.D) * lg + 1) =
        28 * cG * K.D.card ^ 2 + 28 * cG * (n * alpha (indG G K.D) * lg) + 28 * cG := by ring
    omega
  have hsum := sum_le_sum hper
  have hg : ∑ K ∈ L.toFinset, ((Kc + 28 * cG) * K.D.card ^ 2 +
      (Kc + 28 * cG) * (n * alpha (indG G K.D) * lg) + (Kc + 28 * cG) + K.D.card) =
      (Kc + 28 * cG) * ∑ K ∈ L.toFinset, K.D.card ^ 2 +
      (Kc + 28 * cG) * ∑ K ∈ L.toFinset, n * alpha (indG G K.D) * lg +
      L.toFinset.card * (Kc + 28 * cG) + ∑ K ∈ L.toFinset, K.D.card := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
    ring
  rw [hg] at hsum
  have hsq : ∑ K ∈ L.toFinset, K.D.card ^ 2 ≤ n ^ 2 :=
    (sum_sq_le_sq_sum _ _).trans (by rw [hLc.sum_card_D])
  have hal : ∑ K ∈ L.toFinset, n * alpha (indG G K.D) * lg ≤ n * α * lg := by
    have : ∑ K ∈ L.toFinset, n * alpha (indG G K.D) * lg =
        n * (∑ K ∈ L.toFinset, alpha (indG G K.D)) * lg := by rw [mul_sum, sum_mul]
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLc.sum_alpha_le)
  have hcard := hLc.card_le
  have hnD := hLc.sum_card_D
  rw [← hn_def] at hcard hnD
  have hm : G.edgeFinset.card ≤ n ^ 2 := by rw [sq]; exact card_edgeFinset_le_sq G
  have hn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) _
  have q1 := Nat.mul_le_mul_left (Kc + 28 * cG) hsq
  have q2 := Nat.mul_le_mul_left (Kc + 28 * cG) hal
  have q3 := Nat.mul_le_mul_right (Kc + 28 * cG) hcard
  have q4 := Nat.mul_le_mul_left (cc + 2) (show n + G.edgeFinset.card + 1 ≤
    3 * (n ^ 2 + n * α * lg + 1) by omega)
  have q5 := Nat.mul_le_mul_left (Kc + 28 * cG) hn
  have e : C5_4 cc c17 c16 c21 cG thm4_6.C * (n ^ 2 + n * α * lg + 1) =
      2 * ((Kc + 28 * cG) * n ^ 2) + 2 * ((Kc + 28 * cG) * (n * α * lg)) + 2 * (Kc + 28 * cG) +
        3 * ((cc + 2) * (n ^ 2 + n * α * lg + 1)) + (n ^ 2 + n * α * lg + 1) := by
    simp only [C5_4, Kc]; ring
  rw [e]
  have e4 : (cc + 2) * (3 * (n ^ 2 + n * α * lg + 1)) =
      3 * ((cc + 2) * (n ^ 2 + n * α * lg + 1)) := by ring
  have e5 : n * (Kc + 28 * cG) = (Kc + 28 * cG) * n := by ring
  omega

/-- **Theorem 5.4** (`thm:global-real`): there is a constant `C`, depending only on the constants
of the literature hypotheses and on the constant of Theorem 4.6, such that the algorithm returns a
maximum-weight stable set of every claw-free graph with arbitrary real weights in at most
`C (n² + n α(G) ⌊log₂ n⌋ + 1)` steps. -/
theorem theorem5_4 (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) {cG : ℕ} (hgmg : GMG86SpecAll mat cG) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      IsMWSS G w (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W ^ 2 + Fintype.card W * alpha G * Nat.log 2 (Fintype.card W) + 1) :=
  ⟨C5_4 cc c17 c16 c21 cG thm4_6.C, fun G _ I w hcf =>
    theorem5_4_explicit hcomps h17 h16 h21 hgmg G I w hcf⟩

/-- **The remark at the end of Section 5.3, for every graph** (the form of the paper until version 23 of 23 December 2026,
before the assumptions `m ≥ 1` and `α(G) ≥ 2`; `corollary19` derives the current form): the
algorithm of Theorem 5.4 runs in `O(α(G) log(α(G) + 2) (n + m + 1))` time: at most
`5 C5_4 (α(G) (⌊log₂(α(G) + 2)⌋ + 1)(n + m + 1) + 1)` steps (the `+ 1` only matters for the empty
graph, see `corollary19_general_nonempty`). Proved from Theorem 5.4, Lemma 2.2 (`lemma2_2_density`) and
`cor19_algebra_general`. -/
theorem corollary19_general (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) {cG : ℕ} (hgmg : GMG86SpecAll mat cG)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) :
    IsMWSS G w (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
    (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
      5 * C5_4 cc c17 c16 c21 cG thm4_6.C * (alpha G * (Nat.log 2 (alpha G + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1) + 1) := by
  obtain ⟨h1, h2⟩ := theorem5_4_explicit (thm4_6 := thm4_6) hcomps h17 h16 h21 hgmg G I w hcf
  refine ⟨h1, h2.trans ?_⟩
  have ha := cor19_algebra_general (Fintype.card W) G.edgeFinset.card (alpha G) (alpha_le_card G)
    (lemma2_2_density G)
  calc C5_4 cc c17 c16 c21 cG thm4_6.C *
        (Fintype.card W ^ 2 + Fintype.card W * alpha G * Nat.log 2 (Fintype.card W) + 1)
      ≤ C5_4 cc c17 c16 c21 cG thm4_6.C * (5 * (alpha G * (Nat.log 2 (alpha G + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1)) + 1) := Nat.mul_le_mul_left _ ha
    _ ≤ C5_4 cc c17 c16 c21 cG thm4_6.C * (5 * (alpha G * (Nat.log 2 (alpha G + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1) + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- **The remark at the end of Section 5.3, for non-empty graphs**: `C (α(G) (⌊log₂(α(G) + 2)⌋ + 1)(n + m + 1))`, with no
additive term. -/
theorem corollary19_general_nonempty (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) {cG : ℕ} (hgmg : GMG86SpecAll mat cG)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) :
    (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
      10 * C5_4 cc c17 c16 c21 cG thm4_6.C * (alpha G * (Nat.log 2 (alpha G + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1)) := by
  have h := (corollary19_general (thm4_6 := thm4_6) hcomps h17 h16 h21 hgmg G I w hcf).2
  have hα : 1 ≤ alpha G := by
    obtain ⟨v⟩ := ‹Nonempty W›
    exact card_le_alpha G (S := {v}) (by simp [IsStable])
  have hpos : 1 ≤ alpha G * (Nat.log 2 (alpha G + 2) + 1) * (Fintype.card W + G.edgeFinset.card + 1) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  refine h.trans ?_
  calc 5 * C5_4 cc c17 c16 c21 cG thm4_6.C * (alpha G * (Nat.log 2 (alpha G + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1) + 1)
      ≤ 5 * C5_4 cc c17 c16 c21 cG thm4_6.C * (2 * (alpha G * (Nat.log 2 (alpha G + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1))) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- **The remark at the end of Section 5.3** (Corollary 19 until 23 December 2026), in the form of the paper: under the assumptions
`m ≥ 1` and `α(G) ≥ 2` of Section 1, the algorithm of Theorem 5.4 returns a maximum-weight stable set
in `O(α(G) log α(G) (n + m))` time, at most `31 C5_4 α(G) ⌊log₂ α(G)⌋ (n + m)` steps. Proved from
Theorem 5.4, Lemma 2.2 (`lemma2_2_density`) and `cor19_algebra`. -/
theorem corollary19 (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) {cG : ℕ} (hgmg : GMG86SpecAll mat cG)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) (hcf : ClawFree G) (hα : 2 ≤ alpha G)
    (hm : 1 ≤ G.edgeFinset.card) :
    IsMWSS G w (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
    (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
      31 * C5_4 cc c17 c16 c21 cG thm4_6.C *
        (alpha G * Nat.log 2 (alpha G) * (Fintype.card W + G.edgeFinset.card)) := by
  obtain ⟨h1, h2⟩ := theorem5_4_explicit (thm4_6 := thm4_6) hcomps h17 h16 h21 hgmg G I w hcf
  refine ⟨h1, h2.trans ?_⟩
  have ha := cor19_algebra (Fintype.card W) G.edgeFinset.card (alpha G) (alpha_le_card G)
    (lemma2_2_density G) hα hm
  calc C5_4 cc c17 c16 c21 cG thm4_6.C *
        (Fintype.card W ^ 2 + Fintype.card W * alpha G * Nat.log 2 (Fintype.card W) + 1)
      ≤ C5_4 cc c17 c16 c21 cG thm4_6.C * (31 * (alpha G * Nat.log 2 (alpha G) *
        (Fintype.card W + G.edgeFinset.card))) := Nat.mul_le_mul_left _ ha
    _ = _ := by ring

/-- **Linear time for bounded stability number** (the paragraph at the end of Section 5.3; the
central claim): for every
`r`, there is a constant `C_r` such that the algorithm runs in at most `C_r (n + m + 1)` steps on
every claw-free graph with `α(G) ≤ r`. -/
theorem corollary19_linear (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) {cG : ℕ} (hgmg : GMG86SpecAll mat cG)
    (r : ℕ) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G → alpha G ≤ r →
      IsMWSS G w (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W + G.edgeFinset.card + 1) := by
  refine ⟨5 * C5_4 cc c17 c16 c21 cG thm4_6.C * (r * (Nat.log 2 (r + 2) + 1) + 1), ?_⟩
  intro W _ _ G _ I w hcf hr
  obtain ⟨h1, h2⟩ := corollary19_general (thm4_6 := thm4_6) hcomps h17 h16 h21 hgmg G I w hcf
  refine ⟨h1, h2.trans ?_⟩
  have hl : Nat.log 2 (alpha G + 2) ≤ Nat.log 2 (r + 2) := Nat.log_mono_right (by omega)
  have hx : alpha G * (Nat.log 2 (alpha G + 2) + 1) ≤ r * (Nat.log 2 (r + 2) + 1) :=
    Nat.mul_le_mul hr (by omega)
  have hy := Nat.mul_le_mul_right (Fintype.card W + G.edgeFinset.card + 1) hx
  calc 5 * C5_4 cc c17 c16 c21 cG thm4_6.C * (alpha G * (Nat.log 2 (alpha G + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1) + 1)
      ≤ 5 * C5_4 cc c17 c16 c21 cG thm4_6.C * (r * (Nat.log 2 (r + 2) + 1) *
        (Fintype.card W + G.edgeFinset.card + 1) + (Fintype.card W + G.edgeFinset.card + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- **Theorem 5.4, "in particular"** (`thm:global-real`): when `α(G) = O(n / log n)`, that is
`α(G) ⌊log₂ n⌋ ≤ K n` for a constant `K`, the algorithm runs in `O(n²)` time: at most
`C5_4 (K + 1) (n² + 1)` steps. -/
theorem theorem5_4_quadratic (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) {cG : ℕ} (hgmg : GMG86SpecAll mat cG)
    (K : ℕ) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      alpha G * Nat.log 2 (Fintype.card W) ≤ K * Fintype.card W →
      IsMWSS G w (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
      (mwssClawFree comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤ C * (Fintype.card W ^ 2 + 1) := by
  refine ⟨C5_4 cc c17 c16 c21 cG thm4_6.C * (K + 1), ?_⟩
  intro W _ _ G _ I w hcf hK
  obtain ⟨h1, h2⟩ := theorem5_4_explicit hcomps h17 h16 h21 hgmg G I w hcf
  refine ⟨h1, h2.trans ?_⟩
  set n := Fintype.card W
  have h3 : n * alpha G * Nat.log 2 n ≤ K * n ^ 2 := by
    calc n * alpha G * Nat.log 2 n = n * (alpha G * Nat.log 2 n) := by ring
      _ ≤ n * (K * n) := Nat.mul_le_mul_left _ hK
      _ = K * n ^ 2 := by ring
  refine le_trans (Nat.mul_le_mul_left (C5_4 cc c17 c16 c21 cG thm4_6.C) ?_) (le_of_eq (mul_assoc _ _ _).symm)
  have : (K + 1) * (n ^ 2 + 1) = K * n ^ 2 + n ^ 2 + K + 1 := by ring
  omega

end Time

/-! ## The cost of Phase III in terms of `n` and `α(G)` -/

section Phase3Alpha

theorem one_le_alpha {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (h : 1 ≤ Fintype.card W) : 1 ≤ alpha G := by
  obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.1 h
  have := card_le_alpha G (S := {v}) fun x hx y hy => by
    rw [mem_singleton] at hx hy; subst hx; subst hy; exact G.loopless _
  simpa using this

/-- The bound of Section 5.3 for `n_Γ ≤ 3n`, `m_Γ ≤ 3n` and `r = a ≤ n` (with `a ≥ 1` when
`n ≥ 1`), in the form `O(n a log n + n + 1)`. -/
theorem gmg_budget_le_alpha (c n a : ℕ) (ha : a ≤ n) (ha1 : 1 ≤ n → 1 ≤ a) :
    c * (6 * n + 1) + (a + 1) * (c * (3 * n + 3 * n * (Nat.log 2 n + 2) + 1)) ≤
      28 * c * (n * a * Nat.log 2 n + n + 1) := by
  set L := Nat.log 2 n with hLdef
  have h1 : n * a ≤ n * a * L + n := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : n * a ≤ n * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    · have hL : 0 < L := Nat.log_pos (by norm_num) hn
      have := Nat.le_mul_of_pos_right (n * a) hL
      omega
  have h2 : n * L ≤ n * a * L + n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have : n * L ≤ n * a * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (ha1 hn))
      omega
  have e : (a + 1) * (3 * n + 3 * n * (L + 2) + 1) ≤ 22 * (n * a * L + n + 1) := by
    have : (a + 1) * (3 * n + 3 * n * (L + 2) + 1) =
        3 * (n * a * L) + 9 * (n * a) + a + 3 * (n * L) + 9 * n + 1 := by ring
    rw [this]; omega
  calc c * (6 * n + 1) + (a + 1) * (c * (3 * n + 3 * n * (L + 2) + 1))
      = c * (6 * n + 1) + c * ((a + 1) * (3 * n + 3 * n * (L + 2) + 1)) := by ring
    _ ≤ c * (6 * (n * a * L + n + 1)) + c * (22 * (n * a * L + n + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ e)
    _ = _ := by ring

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o : NS21Output V} {w : V → R} {T : Fin o.k → List (R × Finset V)} {mat : MatchAlg R} {cG : ℕ}

/-- **The cost of Phase III in terms of `n` and `α(G)`** (Section 5.3): with the algorithm of
[GMG86] as matching algorithm, Phase III takes `O(n α(G) log n)` time, precisely at most
`(200 + 28 c_G)(n α(G) ⌊log₂ n⌋ + n + 1)` steps (the construction of `H̄` and the reconstruction,
`O(n)`, and the matching call, bounded by the count of Section 5.3 with `r = α(G)`, Corollary 5.3). -/
theorem NS21Output.time_phase3M_le_alpha (hV : o.Valid R G) (hT : Phase2OK o w T)
    (hgmg : GMG86SpecAll mat cG) :
    (o.phase3M T mat).time ≤
      (200 + 28 * cG) * (Fintype.card V * alpha G * Nat.log 2 (Fintype.card V) +
        Fintype.card V + 1) := by
  have h1 := NS21Output.time_phase3M_le hV hT hgmg.matchCorrect
  have h2 := (hgmg (X := _) (E := _)).time_le (o.simple_bar T) (o.replW T) (r := alpha G)
    fun M hM => NS21Output.cardBound hV hT M hM
  beta_reduce at h2
  set n := Fintype.card V
  have hk : o.k ≤ n := by have := o.C.card_le; simpa using this
  have hkc := o.kc_le hV.cls_used
  have hnV : (o.barGraph T).nV ≤ 3 * n := (o.nV_bar_le T).trans (by omega)
  have hnE : (o.barGraph T).nE ≤ 3 * n := (o.nE_bar_le T).trans (by omega)
  have hlog : Nat.log 2 (o.barGraph T).nV ≤ Nat.log 2 n + 2 :=
    (Nat.log_mono_right hnV).trans (log_three_mul_le _)
  have g1 : (o.barGraph T).nE * Nat.log 2 (o.barGraph T).nV ≤ 3 * n * (Nat.log 2 n + 2) :=
    Nat.mul_le_mul hnE hlog
  have g2 := Nat.mul_le_mul_left (alpha G + 1) (Nat.mul_le_mul_left cG
    (show (o.barGraph T).nV + (o.barGraph T).nE * Nat.log 2 (o.barGraph T).nV + 1 ≤
      3 * n + 3 * n * (Nat.log 2 n + 2) + 1 by omega))
  have g3 := Nat.mul_le_mul_left cG
    (show (o.barGraph T).nV + (o.barGraph T).nE + 1 ≤ 6 * n + 1 by omega)
  have hb := gmg_budget_le_alpha cG n (alpha G) (alpha_le_card G) (one_le_alpha G)
  have e : (200 + 28 * cG) * (n * alpha G * Nat.log 2 n + n + 1) =
      200 * (n * alpha G * Nat.log 2 n + n + 1) + 28 * cG * (n * alpha G * Nat.log 2 n + n + 1) := by
    ring
  omega

/-- **The cost of Phase III for bounded `α`** (Section 5.3): if `α(G) ≤ r`, Phase III takes
`O(n log n)` time, at most `(200 + 28 c_G)(r + 1)(n ⌊log₂ n⌋ + n + 1)` steps. -/
theorem NS21Output.time_phase3M_le_of_alpha_le (hV : o.Valid R G) (hT : Phase2OK o w T)
    (hgmg : GMG86SpecAll mat cG) {r : ℕ} (hr : alpha G ≤ r) :
    (o.phase3M T mat).time ≤
      (200 + 28 * cG) * ((r + 1) * (Fintype.card V * Nat.log 2 (Fintype.card V) +
        Fintype.card V + 1)) := by
  refine (NS21Output.time_phase3M_le_alpha hV hT hgmg).trans (Nat.mul_le_mul_left _ ?_)
  set n := Fintype.card V
  have h1 : n * alpha G * Nat.log 2 n ≤ r * (n * Nat.log 2 n) := by
    calc n * alpha G * Nat.log 2 n ≤ n * r * Nat.log 2 n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
      _ = r * (n * Nat.log 2 n) := by ring
  have e : (r + 1) * (n * Nat.log 2 n + n + 1) = r * (n * Nat.log 2 n) + r * n + r +
      n * Nat.log 2 n + n + 1 := by ring
  omega

end Phase3Alpha

/-! ## Corollary 5.5: one matching computation for all the components -/

section OneMatch

/-- The state of a connected component after the part of the algorithm that precedes the matching
computation (proof of Corollary 5.5). -/
inductive Prepared (R W : Type) where
  /-- The component is solved (by Theorem 4.6 or by [NS16]): its maximum-weight stable set. -/
  | done (S : Finset W)
  /-- The component is decomposed: the output `o` of [NS21], the table `T` of Phase II, and the
  vertex list, the edge list and the weight array of the simple graph `H̄`. -/
  | strips (o : NS21Output W) (T : Fin o.k → List (R × Finset W))
      (vs : List (Fin o.kc ⊕ Fin o.k)) (es : List (ReplVertex o.C.strip))
      (wts : ReplVertex o.C.strip → R)

namespace Prepared

variable {W : Type}

/-- The vertex type of the graph `H̄` of a component (empty if the component is solved). -/
def VT : Prepared R W → Type
  | .done _ => PEmpty
  | .strips o _ _ _ _ => Fin o.kc ⊕ Fin o.k

/-- The edge type of the graph `H̄` of a component (empty if the component is solved). -/
def ET : Prepared R W → Type
  | .done _ => PEmpty
  | .strips o _ _ _ _ => ReplVertex o.C.strip

instance instDecEqVT : (p : Prepared R W) → DecidableEq p.VT
  | .done _ => fun a => PEmpty.elim a
  | .strips o _ _ _ _ => inferInstanceAs (DecidableEq (Fin o.kc ⊕ Fin o.k))

instance instDecEqET : (p : Prepared R W) → DecidableEq p.ET
  | .done _ => fun a => PEmpty.elim a
  | .strips o _ _ _ _ => inferInstanceAs (DecidableEq (ReplVertex o.C.strip))

/-- The graph `H̄` of a component (the empty graph if the component is solved). -/
def graph : (p : Prepared R W) → EdgeListGraph p.VT p.ET
  | .done _ => ⟨⟨fun e => PEmpty.elim e, fun e => PEmpty.elim e, fun e => PEmpty.elim e⟩, [], []⟩
  | .strips o _ vs es _ => ⟨o.C.root, vs, es⟩

/-- The edge weights of `H̄`. -/
def wts : (p : Prepared R W) → p.ET → R
  | .done _ => fun e => PEmpty.elim e
  | .strips _ _ _ _ c => c

variable [DecidableEq W]

/-- The reconstruction of a component from a matching `M` of its graph `H̄` (`phase3FinishM`), or
its stored maximum-weight stable set. -/
def finish : (p : Prepared R W) → Finset p.ET → TimeM (Finset W)
  | .done S, _ => pure S
  | .strips o T _ es _, M => o.phase3FinishM T es M

variable [Fintype W]

/-- The correctness of the state of a component `G` with weights `w`: a maximum-weight stable set,
or a valid decomposition with correct values (`Phase2OK`) and the graph `H̄` with its weights. -/
def Good (G : SimpleGraph W) [DecidableRel G.Adj] (w : W → R) : Prepared R W → Prop
  | .done S => IsMWSS G w S
  | .strips o T vs es c => o.Valid R G ∧ NS21Output.Phase2OK o w T ∧ vs = o.barVerts T ∧
      es = o.barList T ∧ c = o.replW T

variable {G : SimpleGraph W} [DecidableRel G.Adj] {w : W → R}

theorem Good.simple {p : Prepared R W} (hp : p.Good G w) : p.graph.Simple := by
  cases p with
  | done S =>
    exact ⟨List.nodup_nil, List.nodup_nil, fun e _ => PEmpty.elim e, fun e _ => PEmpty.elim e,
      fun e _ => PEmpty.elim e⟩
  | strips o T vs es c =>
    obtain ⟨-, -, rfl, rfl, rfl⟩ := hp
    exact o.simple_bar T

theorem Good.nV_le {p : Prepared R W} (hp : p.Good G w) : p.graph.nV ≤ 3 * Fintype.card W := by
  cases p with
  | done S => simp [graph, EdgeListGraph.nV]
  | strips o T vs es c =>
    obtain ⟨hV, -, rfl, rfl, rfl⟩ := hp
    have h1 := o.nV_bar_le T
    have hk : o.k ≤ Fintype.card W := by have := o.C.card_le; simpa using this
    have := o.kc_le hV.cls_used
    exact h1.trans (by omega)

theorem Good.nE_le {p : Prepared R W} (hp : p.Good G w) : p.graph.nE ≤ 3 * Fintype.card W := by
  cases p with
  | done S => simp [graph, EdgeListGraph.nE]
  | strips o T vs es c =>
    obtain ⟨-, -, rfl, rfl, rfl⟩ := hp
    have hk : o.k ≤ Fintype.card W := by have := o.C.card_le; simpa using this
    exact (o.nE_bar_le T).trans (by omega)

/-- **Correctness of the reconstruction of a component** from a maximum-weight matching of its
graph `H̄`. -/
theorem Good.finish_isMWSS {p : Prepared R W} (hp : p.Good G w) {M : Finset p.ET}
    (hM : p.graph.H.IsMaxWeightMatchingOn p.wts p.graph.es.toFinset M) :
    IsMWSS G w (p.finish M).ret := by
  cases p with
  | done S => exact hp
  | strips o T vs es c =>
    obtain ⟨hV, hT, rfl, rfl, rfl⟩ := hp
    exact NS21Output.phase3FinishM_isMWSS hV hT hM

/-- **Cost of the reconstruction of a component**: at most `37 n` steps. -/
theorem Good.time_finish_le {p : Prepared R W} (hp : p.Good G w) {M : Finset p.ET}
    (hM : M ⊆ p.graph.es.toFinset) : (p.finish M).time ≤ 37 * Fintype.card W := by
  cases p with
  | done S => simp [finish]
  | strips o T vs es c =>
    obtain ⟨hV, hT, rfl, rfl, rfl⟩ := hp
    exact NS21Output.time_phase3FinishM_le (T := T) hV hT hM

end Prepared

variable (comps : CompAlg) (ns17 : GraphAlg Finset) (thm4_6 : Thm4_6Cost R) (ns16 : MWSSAlg R)
  (ns21 : GraphAlg NS21Result) (mat : MatchAlg R)

/-- **The part of the algorithm for a connected claw-free graph that precedes the matching
computation** (proofs of Theorem 5.4 and of Corollary 5.5): as `solveConnected`, but a decomposed
graph stops after the construction of `H̄` (`phase3PrepM`). -/
def prepConnected {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → R) : TimeM (Prepared R W) := do
  let cert ← ns17 G I
  let r ← thm4_6.alg G I cert w
  match r with
  | .mwss S => pure (.done S)
  | .stableFour _ => do
    let d ← ns21 G I
    match d with
    | .clawNetFree => do
      let S ← ns16 G I w
      pure (.done S)
    | .strips o hL => do
      let T ← NS21Output.phase2M comps ns17 thm4_6 ns16 hL I.vs w
      let r ← o.phase3PrepM T
      pure (.strips o T r.1 r.2.1 r.2.2)

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- All the components are prepared, and their states are stored in an array indexed by the
components (one write each); the relabelling of every component is charged (`relabelCost`), as in
`byComponents`. -/
noncomputable def prepAllM (L : List (Component G))
    (prep : (K : Component G) → TimeM (Prepared R {x // x ∈ K.D})) :
    TimeM ((K : Component G) → Prepared R {x // x ∈ K.D}) := do
  let A ← steps L.length (fun _ => Prepared.done ∅)
  L.foldlM (fun A K => do
    let _ ← steps (relabelCost K) ()
    let p ← prep K
    step (Function.update A K p)) A

/-- **The disjoint union of the graphs `H̄` of the components** (proof of Corollary 5.5). -/
def oneGraph (L : List (Component G)) (P : (K : Component G) → Prepared R {x // x ∈ K.D}) :
    EdgeListGraph (Σ K : Component G, (P K).VT) (Σ K : Component G, (P K).ET) :=
  EdgeListGraph.sigma (fun K => (P K).graph) L

/-- The edge weights of the disjoint union. -/
def oneW (P : (K : Component G) → Prepared R {x // x ∈ K.D}) :
    (Σ K : Component G, (P K).ET) → R :=
  fun e => (P e.1).wts e.2

/-- The reconstruction of all the components, from the restrictions `Ms K` of the matching, and the
union of the stable sets mapped back to `G` (`s` steps for a set of `s` vertices). -/
def finishAllM (L : List (Component G)) (P : (K : Component G) → Prepared R {x // x ∈ K.D})
    (Ms : (K : Component G) → Finset (P K).ET) : TimeM (Finset W) :=
  L.foldlM (fun acc K => do
    let S ← (P K).finish (Ms K)
    steps S.card (acc ∪ S.map (Function.Embedding.subtype _))) ∅

/-- **The algorithm of Corollary 5.5** (`cor:matching-reduction`): compute the connected components;
for every component, run the algorithm for a connected graph up to the construction of `H̄`
(`prepConnected`); form the disjoint union `Γ` of the graphs `H̄` (one step per component, per
vertex and per edge, to copy them with the tag of their component); make **one** call of the
matching algorithm on `Γ`; split the returned matching among the components (an array indexed by
the components, and two steps per edge of the matching: read its tag, append it to the list of its
component); reconstruct every component, and return the union. -/
noncomputable def mwssClawFreeOneMatch (G : SimpleGraph W) [DecidableRel G.Adj] (I : AdjList G)
    (w : W → R) : TimeM (Finset W) := do
  let L ← comps G I
  let P ← prepAllM L fun K => prepConnected comps ns17 thm4_6 ns16 ns21 _ K.I fun x => w x.1
  let Γ ← steps (L.length + (oneGraph L P).nV + (oneGraph L P).nE) (oneGraph L P)
  let M ← mat Γ (oneW P)
  let Ms ← steps (L.length + 2 * M.card) (fun K => EdgeListGraph.restr M K)
  finishAllM L P Ms

/-- The states of the components computed by the algorithm of Corollary 5.5. -/
noncomputable def oneMatchPrep (G : SimpleGraph W) [DecidableRel G.Adj] (I : AdjList G)
    (w : W → R) : (K : Component G) → Prepared R {x // x ∈ K.D} :=
  (prepAllM (comps G I).ret fun K =>
    prepConnected comps ns17 thm4_6 ns16 ns21 _ K.I fun x => w x.1).ret

/-- **The graph `Γ` on which the algorithm of Corollary 5.5 calls the matching algorithm**: the
disjoint union of the graphs `H̄` of the components. -/
noncomputable def oneMatchGraph (G : SimpleGraph W) [DecidableRel G.Adj] (I : AdjList G)
    (w : W → R) :=
  oneGraph (comps G I).ret (oneMatchPrep comps ns17 thm4_6 ns16 ns21 G I w)

/-- The edge weights given with `Γ` to the matching algorithm. -/
noncomputable def oneMatchW (G : SimpleGraph W) [DecidableRel G.Adj] (I : AdjList G)
    (w : W → R) :=
  oneW (oneMatchPrep comps ns17 thm4_6 ns16 ns21 G I w)

variable {comps ns17 thm4_6 ns16 ns21 mat}

/-- The value of the array of the states. -/
theorem foldl_update_dep {α : Type*} [DecidableEq α] {β : α → Type*} (g : ∀ a, β a)
    (l : List α) (A : ∀ a, β a) (a : α) :
    l.foldl (fun A x => Function.update A x (g x)) A a = if a ∈ l then g a else A a := by
  induction l generalizing A with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    by_cases h : a ∈ l
    · simp [h]
    · by_cases hx : a = x
      · subst hx; simp [h]
      · simp [h, hx, Function.update_of_ne hx]

theorem ret_prepAllM (L : List (Component G))
    (prep : (K : Component G) → TimeM (Prepared R {x // x ∈ K.D})) {K : Component G}
    (hK : K ∈ L) : (prepAllM L prep).ret K = (prep K).ret := by
  unfold prepAllM
  simp only [ret_bind, ret_steps, ret_foldlM, ret_step]
  rw [foldl_update_dep (fun K => (prep K).ret)]
  simp [hK]

theorem time_prepAllM_le (L : List (Component G))
    (prep : (K : Component G) → TimeM (Prepared R {x // x ∈ K.D})) :
    (prepAllM L prep).time ≤ L.length + (L.map fun K => relabelCost K + (prep K).time + 1).sum := by
  unfold prepAllM
  simp only [time_bind, time_steps, ret_steps]
  refine Nat.add_le_add_left (time_foldlM_le_sum _ _ _ _ fun A K _ => ?_) _
  simp only [time_bind, time_steps, time_step]; omega

theorem ret_finishAllM (L : List (Component G)) (P : (K : Component G) → Prepared R {x // x ∈ K.D})
    (Ms : (K : Component G) → Finset (P K).ET) :
    (finishAllM L P Ms).ret =
      L.toFinset.biUnion fun K => ((P K).finish (Ms K)).ret.map (Function.Embedding.subtype _) := by
  unfold finishAllM
  rw [ret_foldlM]
  simp only [ret_bind, ret_steps]
  suffices h : ∀ A : Finset W, L.foldl (fun acc K =>
      acc ∪ ((P K).finish (Ms K)).ret.map (Function.Embedding.subtype _)) A =
      A ∪ L.toFinset.biUnion fun K => ((P K).finish (Ms K)).ret.map (Function.Embedding.subtype _) by
    rw [h]; simp
  intro A
  induction L generalizing A with
  | nil => simp
  | cons K L ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, Finset.biUnion_insert, Finset.union_assoc]

theorem time_finishAllM_le (L : List (Component G))
    (P : (K : Component G) → Prepared R {x // x ∈ K.D}) (Ms : (K : Component G) → Finset (P K).ET) :
    (finishAllM L P Ms).time ≤ (L.map fun K => ((P K).finish (Ms K)).time + K.D.card).sum := by
  unfold finishAllM
  refine time_foldlM_le_sum _ _ _ _ fun acc K _ => ?_
  simp only [time_bind, time_steps]
  have := Finset.card_le_univ ((P K).finish (Ms K)).ret
  rw [Fintype.card_coe] at this
  omega

variable {cc c17 c16 c21 : ℕ}

/-- **Correctness of the preparation of a connected claw-free graph.** -/
theorem prepConnected_good (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : AdjList G) (w : V → R) (hcf : ClawFree G) (hconn : G.Connected) :
    (prepConnected comps ns17 thm4_6 ns16 ns21 G I w).ret.Good G w := by
  obtain ⟨hcert, -⟩ := h17 G I hcf
  have hret := thm4_6.ret_eq G I _ w hcf hcert
  unfold prepConnected
  simp only [ret_bind]
  revert hret
  generalize (thm4_6.alg G I (ns17 G I).ret w).ret = r
  intro hret
  cases r with
  | mwss S =>
    exact (thm4_6_mwssAlphaLeThree_eq_mwss hcf hcert I.mem_vs hret.symm).2
  | stableFour S =>
    have h4 := (thm4_6_eq_stableFour hcert hret.symm).2.2
    obtain ⟨hres, -⟩ := h21 G I hcf hconn h4
    dsimp only
    rw [ret_bind]
    revert hres
    generalize (ns21 G I).ret = d
    intro hres
    cases d with
    | clawNetFree =>
      simp only [ret_bind, ret_pure]
      exact (h16 G I w hres hconn h4).1
    | strips o hL =>
      simp only [ret_bind, ret_pure]
      rw [NS21Output.ret_phase3PrepM]
      exact ⟨hres, phase2OK_phase2M hres hL hcf hcomps h17 h16 I.vs w, rfl, rfl, rfl⟩

/-- **Cost of the preparation of a connected claw-free graph**: `O(n²)` (Lemma 5.2 and the
construction of `H̄`). -/
theorem time_prepConnected_le (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : AdjList G) (w : V → R) (hcf : ClawFree G) (hconn : G.Connected) :
    (prepConnected comps ns17 thm4_6 ns16 ns21 G I w).time ≤
      connConst cc c17 c16 c21 thm4_6.C * (Fintype.card V ^ 2 + 1) := by
  obtain ⟨hcert, h17t⟩ := h17 G I hcf
  have hret := thm4_6.ret_eq G I _ w hcf hcert
  have h13t := thm4_6.time_le G I _ w hcf hcert
  beta_reduce at h17t h13t hret hcert
  have hm : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
    rw [sq]; exact card_edgeFinset_le_sq G
  have hn : Fintype.card V ≤ Fintype.card V ^ 2 := Nat.le_self_pow (by norm_num) _
  have hs : Fintype.card V * Nat.sqrt G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (sqrt_edges_le G)
  have e17 : (ns17 G I).time ≤ 2 * (c17 * (Fintype.card V ^ 2 + 1)) :=
    h17t.trans (mul_le_mul_of_le_k (by omega))
  have e13 : (thm4_6.alg G I (ns17 G I).ret w).time ≤ 2 * (thm4_6.C * (Fintype.card V ^ 2 + 1)) :=
    h13t.trans (mul_le_mul_of_le_k (by omega))
  unfold prepConnected
  simp only [time_bind]
  revert hret
  generalize (thm4_6.alg G I (ns17 G I).ret w) = r at e13
  intro hret
  simp only [connConst, Nat.add_mul, Nat.mul_assoc]
  cases hrr : r.ret with
  | mwss S =>
    simp only [time_pure]
    omega
  | stableFour S =>
    rw [hrr] at hret
    have h4 := (thm4_6_eq_stableFour hcert hret.symm).2.2
    obtain ⟨hres, h21t⟩ := h21 G I hcf hconn h4
    have e21 : (ns21 G I).time ≤ c21 * (Fintype.card V ^ 2 + 1) := h21t
    dsimp only
    rw [time_bind]
    beta_reduce at hres
    revert hres
    generalize (ns21 G I) = d at e21
    intro hres
    cases hd : d.ret with
    | clawNetFree =>
      rw [hd] at hres
      have e16 : (ns16 G I w).time ≤ 3 * (c16 * (Fintype.card V ^ 2 + 1)) :=
        (h16 G I w hres hconn h4).2.trans (mul_le_mul_of_le_k (by omega))
      simp only [time_bind, time_pure]
      omega
    | strips o hL =>
      rw [hd] at hres
      simp only [time_bind, time_pure]
      have e2 : (NS21Output.phase2M comps ns17 thm4_6 ns16 hL I.vs w).time ≤
          phase2Const cc c17 c16 thm4_6.C *
            (Fintype.card V ^ 2 + Fintype.card V + G.edgeFinset.card + 1) :=
        NS21Output.time_phase2M_le hres hcf hcomps h17 h16 I.vs I.length_vs w
      have e2' := e2.trans (mul_le_mul_of_le_k (k := 3) (X := Fintype.card V ^ 2 + 1)
        (by omega))
      have e3 := NS21Output.time_phase3PrepM_le
        (T := (NS21Output.phase2M comps ns17 thm4_6 ns16 hL I.vs w).ret) hres
      omega

/-- **Correctness of the algorithm of Corollary 5.5**: it returns a maximum-weight stable set of
every claw-free graph, for arbitrary weights, for every matching algorithm satisfying (P3). -/
theorem mwssClawFreeOneMatch_isMWSS (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat)
    (G : SimpleGraph W) [DecidableRel G.Adj] (I : AdjList G) (w : W → R) (hcf : ClawFree G) :
    IsMWSS G w (mwssClawFreeOneMatch comps ns17 thm4_6 ns16 ns21 mat G I w).ret := by
  obtain ⟨hLc, -⟩ := hcomps G I
  have hgood : ∀ K ∈ (comps G I).ret,
      (oneMatchPrep comps ns17 thm4_6 ns16 ns21 G I w K).Good (indG G K.D) (fun x => w x.1) := by
    intro K hK
    rw [oneMatchPrep, ret_prepAllM _ _ hK]
    exact prepConnected_good hcomps h17 h16 h21 _ K.I _ (hcf.indG K.D) (hLc.connected K hK)
  have hsimple : (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w).Simple :=
    EdgeListGraph.simple_sigma _ _ hLc.nodup fun K hK => (hgood K hK).simple
  have hM := hmat _ (oneMatchW comps ns17 thm4_6 ns16 ns21 G I w) hsimple
  unfold mwssClawFreeOneMatch
  simp only [ret_bind, ret_steps]
  rw [ret_finishAllM]
  exact hLc.isMWSS_biUnion w fun K hK =>
    (hgood K hK).finish_isMWSS (EdgeListGraph.isMaxWeightMatchingOn_restr _ _ hM hK)

/-- **The graph `Γ` of Corollary 5.5 is simple, with at most `3n` vertices and `3n` edges.** -/
theorem oneMatchGraph_spec (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21)
    (G : SimpleGraph W) [DecidableRel G.Adj] (I : AdjList G) (w : W → R) (hcf : ClawFree G) :
    (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w).Simple ∧
      (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w).nV ≤ 3 * Fintype.card W ∧
      (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w).nE ≤ 3 * Fintype.card W := by
  obtain ⟨hLc, -⟩ := hcomps G I
  have hgood : ∀ K ∈ (comps G I).ret,
      (oneMatchPrep comps ns17 thm4_6 ns16 ns21 G I w K).Good (indG G K.D) (fun x => w x.1) := by
    intro K hK
    rw [oneMatchPrep, ret_prepAllM _ _ hK]
    exact prepConnected_good hcomps h17 h16 h21 _ K.I _ (hcf.indG K.D) (hLc.connected K hK)
  have hsum : ((comps G I).ret.map fun K => 3 * K.D.card).sum = 3 * Fintype.card W := by
    rw [hLc.sum_map_eq, ← mul_sum, hLc.sum_card_D]
  refine ⟨EdgeListGraph.simple_sigma _ _ hLc.nodup fun K hK => (hgood K hK).simple, ?_, ?_⟩
  · rw [oneMatchGraph, oneGraph, EdgeListGraph.nV_sigma, ← hsum]
    refine List.sum_le_sum fun K hK => ?_
    have := (hgood K hK).nV_le
    rwa [Fintype.card_coe] at this
  · rw [oneMatchGraph, oneGraph, EdgeListGraph.nE_sigma, ← hsum]
    refine List.sum_le_sum fun K hK => ?_
    have := (hgood K hK).nE_le
    rwa [Fintype.card_coe] at this

/-- The explicit constant of Corollary 5.5. -/
def C5_5 (cc c17 c16 c21 C4_6 : ℕ) : ℕ := 2 * cc + 2 * connConst cc c17 c16 c21 C4_6 + 60

/-- **Cost of the algorithm of Corollary 5.5**: at most `C5_5 (n² + 1)` steps plus the time of the one
matching call on `Γ` (`oneMatchGraph`), for every matching algorithm satisfying (P3). -/
theorem time_mwssClawFreeOneMatch_le (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat)
    (G : SimpleGraph W) [DecidableRel G.Adj] (I : AdjList G) (w : W → R) (hcf : ClawFree G) :
    (mwssClawFreeOneMatch comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
      C5_5 cc c17 c16 c21 thm4_6.C * (Fintype.card W ^ 2 + 1) +
        (mat (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w)
          (oneMatchW comps ns17 thm4_6 ns16 ns21 G I w)).time := by
  obtain ⟨hLc, hct⟩ := hcomps G I
  beta_reduce at hLc hct
  obtain ⟨hsimple, hnV, hnE⟩ := oneMatchGraph_spec (thm4_6 := thm4_6) hcomps h17 h16 h21 G I w hcf
  set L := (comps G I).ret with hL
  set P := oneMatchPrep comps ns17 thm4_6 ns16 ns21 G I w with hP
  set Γ := oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w with hΓ
  set n := Fintype.card W with hn_def
  set Kc := connConst cc c17 c16 c21 thm4_6.C
  have hgood : ∀ K ∈ L, (P K).Good (indG G K.D) (fun x => w x.1) := by
    intro K hK
    rw [hP, oneMatchPrep, ret_prepAllM _ _ hK]
    exact prepConnected_good hcomps h17 h16 h21 _ K.I _ (hcf.indG K.D) (hLc.connected K hK)
  have hM := hmat Γ (oneMatchW comps ns17 thm4_6 ns16 ns21 G I w) hsimple
  set M := (mat Γ (oneMatchW comps ns17 thm4_6 ns16 ns21 G I w)).ret
  have hMc : M.card ≤ Γ.nE := (card_le_card hM.1).trans (List.toFinset_card_le _)
  -- the preparation
  have hprep := time_prepAllM_le L fun K =>
    prepConnected comps ns17 thm4_6 ns16 ns21 _ K.I fun x => w x.1
  have hprepK : ∀ K ∈ L, relabelCost K +
      (prepConnected comps ns17 thm4_6 ns16 ns21 _ K.I fun x => w x.1).time + 1 ≤
      (Kc * K.D.card ^ 2 + Kc + 1) + (K.D.card + 2 * (indG G K.D).edgeFinset.card) := by
    intro K hK
    have h := time_prepConnected_le (thm4_6 := thm4_6) hcomps h17 h16 h21 _ K.I (fun x => w x.1)
      (hcf.indG K.D) (hLc.connected K hK)
    rw [Fintype.card_coe, show connConst cc c17 c16 c21 thm4_6.C = Kc from rfl] at h
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left h _) _) ?_
    rw [relabelCost_eq]
    have e : Kc * (K.D.card ^ 2 + 1) = Kc * K.D.card ^ 2 + Kc := by ring
    omega
  have hs1 := List.sum_le_sum hprepK
  -- the reconstruction
  have hfin := time_finishAllM_le L P fun K => EdgeListGraph.restr M K
  have hfinK : ∀ K ∈ L, ((P K).finish (EdgeListGraph.restr M K)).time + K.D.card ≤
      38 * K.D.card := by
    intro K hK
    have hsub := (EdgeListGraph.isMaxWeightMatchingOn_restr _ _ hM hK).1
    have h := (hgood K hK).time_finish_le hsub
    rw [Fintype.card_coe] at h
    omega
  have hs2 := List.sum_le_sum hfinK
  have h38 : (L.map fun K => 38 * K.D.card).sum = 38 * n := by
    rw [hLc.sum_map_eq, ← mul_sum, hLc.sum_card_D]
  rw [h38] at hs2
  rw [hLc.sum_map_eq, hLc.sum_map_eq] at hs1
  rw [hLc.sum_map_eq] at hs2
  rw [hLc.sum_map_eq] at hprep hfin
  have hsplit : ∑ K ∈ L.toFinset, ((Kc * K.D.card ^ 2 + Kc + 1) +
      (K.D.card + 2 * (indG G K.D).edgeFinset.card)) =
      Kc * ∑ K ∈ L.toFinset, K.D.card ^ 2 + L.toFinset.card * Kc + L.toFinset.card +
        ∑ K ∈ L.toFinset, K.D.card + 2 * ∑ K ∈ L.toFinset, (indG G K.D).edgeFinset.card := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
    ring
  rw [hsplit] at hs1
  have hsq : ∑ K ∈ L.toFinset, K.D.card ^ 2 ≤ n ^ 2 :=
    (sum_sq_le_sq_sum _ _).trans (by rw [hLc.sum_card_D])
  have hcard := hLc.card_le
  have hnD := hLc.sum_card_D
  have hmD := hLc.sum_edges_le
  have hlen : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hLc.nodup).symm
  rw [← hn_def] at hcard hnD
  have hm : G.edgeFinset.card ≤ n ^ 2 := by rw [sq]; exact card_edgeFinset_le_sq G
  have hnn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) _
  have q1 := Nat.mul_le_mul_left Kc hsq
  have q2 := Nat.mul_le_mul_right Kc (hcard.trans hnn)
  have q3 := Nat.mul_le_mul_left cc (show n + G.edgeFinset.card + 1 ≤ 2 * (n ^ 2 + 1) by omega)
  unfold mwssClawFreeOneMatch
  simp only [time_bind, time_steps, ret_steps]
  change (comps G I).time + ((prepAllM L fun K =>
      prepConnected comps ns17 thm4_6 ns16 ns21 _ K.I fun x => w x.1).time +
    ((L.length + Γ.nV + Γ.nE) + ((mat Γ (oneMatchW comps ns17 thm4_6 ns16 ns21 G I w)).time +
    ((L.length + 2 * M.card) + (finishAllM L P fun K => EdgeListGraph.restr M K).time)))) ≤ _
  have e : C5_5 cc c17 c16 c21 thm4_6.C * (n ^ 2 + 1) =
      2 * (cc * (n ^ 2 + 1)) + 2 * (Kc * n ^ 2) + 2 * Kc + 60 * (n ^ 2 + 1) := by
    simp only [C5_5, Kc]; ring
  rw [e]
  have e2 : cc * (2 * (n ^ 2 + 1)) = 2 * (cc * (n ^ 2 + 1)) := by ring
  have e3 : n ^ 2 * Kc = Kc * n ^ 2 := by ring
  omega

end OneMatch

/-! ## Corollary 5.5 -/

section Corollary5_5

variable {comps : CompAlg} {ns17 : GraphAlg Finset} {thm4_6 : Thm4_6Cost R} {ns16 : MWSSAlg R}
  {ns21 : GraphAlg NS21Result} {mat : MatchAlg R} {cc c17 c16 c21 : ℕ}

/-- **Corollary 5.5** (`cor:matching-reduction`): for every matching algorithm `mat` that returns a
maximum-weight matching of every simple graph (P3), the algorithm `mwssClawFreeOneMatch` returns a
maximum-weight stable set of every claw-free graph, it calls `mat` **once**, on the graph
`Γ = oneMatchGraph …` (the disjoint union of the graphs `H̄` of the components), which is simple
with at most `3n` vertices and `3n` edges, and it takes at most `C (n² + 1)` steps plus the time of
that call. The constant `C = C5_5 …` depends only on the constants of the literature hypotheses
and on the constant of Theorem 4.6; no hypothesis is made on the running time of `mat`. -/
theorem corollary5_5 (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      IsMWSS G w (mwssClawFreeOneMatch comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
      (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w).Simple ∧
      (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w).nV ≤ 3 * Fintype.card W ∧
      (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w).nE ≤ 3 * Fintype.card W ∧
      (mwssClawFreeOneMatch comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W ^ 2 + 1) +
          (mat (oneMatchGraph comps ns17 thm4_6 ns16 ns21 G I w)
            (oneMatchW comps ns17 thm4_6 ns16 ns21 G I w)).time :=
  ⟨C5_5 cc c17 c16 c21 thm4_6.C, fun G _ I w hcf =>
    have hs := oneMatchGraph_spec (thm4_6 := thm4_6) hcomps h17 h16 h21 G I w hcf
    ⟨mwssClawFreeOneMatch_isMWSS hcomps h17 h16 h21 hmat G I w hcf, hs.1, hs.2.1, hs.2.2,
      time_mwssClawFreeOneMatch_le hcomps h17 h16 h21 hmat G I w hcf⟩⟩

/-- **Corollary 5.5 with a bound on the matching algorithm**: if `mat` satisfies (P3) and runs in at
most `f n_Γ m_Γ` steps on every simple graph with `n_Γ` vertices and `m_Γ` edges, for a function
`f` monotone in both arguments, the algorithm takes at most `C (n² + 1) + f (3n) (3n)` steps: `O(n²)`
plus the time of one maximum-weight matching computation on a simple graph with `O(n)` vertices and
`O(n)` edges. -/
theorem corollary5_5_bound (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec R ns21 c21) (hmat : MatchCorrect mat)
    (f : ℕ → ℕ → ℕ) (hmono : ∀ a b a' b', a ≤ a' → b ≤ b' → f a b ≤ f a' b')
    (hf : ∀ {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (c : E → R),
      Γ.Simple → (mat Γ c).time ≤ f Γ.nV Γ.nE) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → R), ClawFree G →
      IsMWSS G w (mwssClawFreeOneMatch comps ns17 thm4_6 ns16 ns21 mat G I w).ret ∧
      (mwssClawFreeOneMatch comps ns17 thm4_6 ns16 ns21 mat G I w).time ≤
        C * (Fintype.card W ^ 2 + 1) + f (3 * Fintype.card W) (3 * Fintype.card W) := by
  obtain ⟨C, hC⟩ := corollary5_5 (thm4_6 := thm4_6) hcomps h17 h16 h21 hmat
  refine ⟨C, fun G _ I w hcf => ?_⟩
  obtain ⟨h1, hs, hnV, hnE, ht⟩ := hC G I w hcf
  exact ⟨h1, ht.trans (Nat.add_le_add_left ((hf _ _ hs).trans (hmono _ _ _ _ hnV hnE)) _)⟩

end Corollary5_5

end MwssClawFree
