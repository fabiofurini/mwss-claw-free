import MwssClawFree.Cost.Local
import MwssClawFree.TriangleReduction

/-!
# Running time of Proposition 22 (Lean extra: Section 6 of version 18 of the paper)

**Lean extra.** Section 6 (`sec:barrier`) and its Proposition 22 (`prop:triangle`) were in the
paper until version 18 (15 December 2026) and were removed in version 19; they are kept here as an
extra, and the section, statement and equation labels below are those of version 18
(`history/paper-proposal-v18-2026-12-15-con-sezione-6.tex` in the research repository). No result
of the current paper depends on them.

**Proposition 22** (`prop:triangle`): if the promise problem (eq:promise) "given a graph `G` with
`α(G) ≤ 3`, decide whether `α(G) = 3`" is solved in time `φ(N)` on graphs with `N` vertices, then
triangle detection is solved in time `O(n² + φ(3n))` on graphs with `n` vertices.

The combinatorial part (the graph `G = J'ᶜ`, `α(G) ≤ 3`, and `α(G) = 3` iff `J` has a triangle) is
proved in `MwssClawFree.TriangleReduction`. This file proves the running time in the cost model
of `MwssClawFree.Cost.Model`.

## Input model

The paper fixes the model of computation once (Section 2.1): *the graph is given by adjacency
lists*. Section 6 of version 18 did not change it, so the input graph `J` is given as an `AdjList J`, and the
algorithm for the promise problem receives its input graph `G` as an `AdjList G` as well. The
adjacency matrix of `J` used to build `G` is computed by the algorithm, with the preprocessing of
the constant-time adjacency tests assumed in Section 2.1 (`localMatrixM` applied to the list of all vertices), and is charged.

## The algorithm (`prop22M`)

1. `localMatrixM I I.vs`: the adjacency matrix `M` of `J` (`n` steps for the index array, `n`
   writes in it, `n²` cells initialized, one scan of every adjacency list: at most
   `3n + n² + 2 ∑ deg ≤ 3n + 3n²` steps).
2. `copies3M I.vs`: the list of the `3n` vertices `(v, i)` of `G` (three conses per vertex).
3. `Arr.init`: the array of the `3n` adjacency lists of `G`, all empty (`3n` steps).
4. `redRowsM`: for every vertex `x` of `G`, a scan of the `3n` vertices `y` of `G` keeping those
   adjacent to `x` in `G = J'ᶜ`; the test (`redTestM`) is one read `M x.1 y.1` of the matrix plus
   four word operations (two comparisons of identifiers, two Boolean operations), the kept entry is
   one cons (`tfilter`), and the list is written in the array (one write).
5. One call of the arbitrary algorithm `A` for the promise problem on the adjacency lists of `G`.

Steps 1–4 return exactly the adjacency lists of `triangleReductionGraph J` (`ret_redDataM`), so
the input of `A` is an `AdjList (triangleReductionGraph J)` (`redAdjList`), and they cost at most
`57 n² + 14 n ≤ 71 (n² + 1)` steps (`time_redDataM_le`).

## Hypotheses on the algorithm `A`

`A` is an arbitrary function from the adjacency lists of a graph on the vertex type `V × Fin 3` to
`TimeM Bool`, with exactly two hypotheses, both only on graphs `H` with `α(H) ≤ 3` (the promise):
* correctness: `(A H I).ret = decide (α(H) = 3)`;
* time: `(A H I).time ≤ φ N`, where `N = Fintype.card (V × Fin 3)` is the number of vertices of `H`.
No monotonicity of `φ` is needed: `G` has exactly `3n` vertices (`card_vertices`). Since only
graphs on `V × Fin 3` are used, the hypotheses are weaker than those for an algorithm defined on
all graphs (`prop22_time_poly` derives the statement for such an algorithm).
-/

namespace MwssClawFree

namespace Cost

open TimeM

section TriangleReduction

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

/-! ## The vertex list of `G` -/

/-- The list of the vertices `(v, i)`, `i : Fin 3`, for `v` in `l`. -/
def copies3 (l : List V) : List (V × Fin 3) := l.flatMap fun v => [(v, 0), (v, 1), (v, 2)]

/-- `copies3 l` in the cost model: three conses per entry of `l`. -/
def copies3M : List V → TimeM (List (V × Fin 3))
  | [] => pure []
  | v :: l => do
    let r ← copies3M l
    steps 3 ((v, 0) :: (v, 1) :: (v, 2) :: r)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem ret_copies3M (l : List V) : (copies3M l).ret = copies3 l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [copies3M, ih, copies3]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem time_copies3M (l : List V) : (copies3M l).time = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [copies3M, ih]; ring

omit [Fintype V] [DecidableEq V] in
theorem length_copies3 (l : List V) : (copies3 l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [copies3, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    rw [ih]; ring

omit [Fintype V] [DecidableEq V] in
theorem mem_copies3 (l : List V) (x : V × Fin 3) : x ∈ copies3 l ↔ x.1 ∈ l := by
  obtain ⟨a, b⟩ := x
  simp only [copies3, List.mem_flatMap, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ <;> exact hv
  · intro h
    refine ⟨a, h, ?_⟩
    fin_cases b <;> simp

omit [Fintype V] [DecidableEq V] in
theorem nodup_copies3 {l : List V} (hl : l.Nodup) : (copies3 l).Nodup := by
  induction l with
  | nil => simp [copies3]
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    have h := ih hl.2
    have hv : ∀ i : Fin 3, (v, i) ∉ copies3 l := fun i hi => hl.1 ((mem_copies3 l _).1 hi)
    have e : copies3 (v :: l) = (v, 0) :: (v, 1) :: (v, 2) :: copies3 l := by
      simp [copies3]
    rw [e]
    simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, h⟩
    · rintro (h1 | h1 | h1)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact hv 0 h1
    · rintro (h1 | h1)
      · exact absurd h1 (by decide)
      · exact hv 1 h1
    · exact hv 2

/-! ## The adjacency lists of `G` -/

/-- The adjacency test of `G = J'ᶜ` for the pair `(x, y)`: one read `M x.1 y.1` of the adjacency
matrix of `J`, and four word operations (the comparisons `x.1 = y.1` and `x.2 = y.2` of
identifiers and two Boolean operations) for `x ≠ y ∧ ¬ (x.2 ≠ y.2 ∧ x.1 ~ y.1)`. -/
def redTestM (M : V → V → Bool) (x y : V × Fin 3) : TimeM Bool := do
  let b ← Arr.read (M x.1) y.1
  steps 4 (decide (x ≠ y ∧ ¬ (x.2 ≠ y.2 ∧ b = true)))

omit [Fintype V] in
@[simp] theorem time_redTestM (M : V → V → Bool) (x y : V × Fin 3) :
    (redTestM M x y).time = 5 := rfl

/-- The loop over the vertices `x` of `l`: the adjacency list of `x` in `G` is obtained by
scanning the list `vs3` of the vertices of `G` with `redTestM` (`tfilter`), and is written in the
array `A` of the adjacency lists (one write). -/
def redRowsM (M : V → V → Bool) (vs3 : List (V × Fin 3)) :
    List (V × Fin 3) → (V × Fin 3 → List (V × Fin 3)) → TimeM (V × Fin 3 → List (V × Fin 3))
  | [], A => pure A
  | x :: l, A => do
    let L ← tfilter (redTestM M x) vs3
    let A' ← Arr.write A x L
    redRowsM M vs3 l A'

omit [Fintype V] in
theorem ret_redRowsM (M : V → V → Bool) (vs3 l : List (V × Fin 3))
    (A : V × Fin 3 → List (V × Fin 3)) (y : V × Fin 3) :
    (redRowsM M vs3 l A).ret y = if y ∈ l then (tfilter (redTestM M y) vs3).ret else A y := by
  induction l generalizing A with
  | nil => simp [redRowsM]
  | cons x l ih =>
    simp only [redRowsM, ret_bind, Arr.ret_write]
    rw [ih]
    by_cases hy : y ∈ l
    · simp [hy]
    · by_cases hxy : y = x
      · subst hxy; simp
      · simp [hy, hxy, Function.update_of_ne hxy]

omit [Fintype V] in
theorem time_redRowsM (M : V → V → Bool) (vs3 l : List (V × Fin 3))
    (A : V × Fin 3 → List (V × Fin 3)) :
    (redRowsM M vs3 l A).time ≤ l.length * (6 * vs3.length + 1) := by
  induction l generalizing A with
  | nil => simp [redRowsM]
  | cons x l ih =>
    simp only [redRowsM, time_bind, Arr.time_write, Arr.ret_write, List.length_cons]
    have h1 := time_tfilter_le (redTestM M x) 5 vs3 fun y _ => le_of_eq rfl
    have h2 := ih (Function.update A x (tfilter (redTestM M x) vs3).ret)
    rw [Nat.succ_mul]; omega

/-- **Construction of the input of the promise problem** (proof of Proposition 22): the vertex
list and the adjacency lists of `G = J'ᶜ`, computed from the adjacency lists of `J`. -/
def redDataM (I : AdjList J) :
    TimeM (List (V × Fin 3) × (V × Fin 3 → List (V × Fin 3))) := do
  let M ← localMatrixM I I.vs
  let vs3 ← copies3M I.vs
  let A₀ ← Arr.init vs3 []
  let adj ← redRowsM M vs3 vs3 A₀
  pure (vs3, adj)

/-- The adjacency list of `x` in `G`, as a filter of the vertex list `copies3 I.vs`. -/
def redAdj (I : AdjList J) (x : V × Fin 3) : List (V × Fin 3) :=
  (copies3 I.vs).filter fun y => decide ((triangleReductionGraph J).Adj x y)

/-- **Value of the construction**: `redDataM` returns exactly the vertex list `copies3 I.vs` and
the adjacency lists of `triangleReductionGraph J`. -/
theorem ret_redDataM (I : AdjList J) : (redDataM I).ret = (copies3 I.vs, redAdj I) := by
  simp only [redDataM, ret_bind, ret_pure, ret_copies3M, Arr.ret_init, Prod.mk.injEq, true_and]
  funext x
  rw [ret_redRowsM, if_pos ((mem_copies3 _ _).2 (I.mem_vs _))]
  rw [ret_tfilter _ (fun y => decide ((triangleReductionGraph J).Adj x y))]
  · rfl
  · intro y _
    have hM := localMatrixM_spec I I.vs x.1 (I.mem_vs _) y.1 (I.mem_vs _)
    simp only [redTestM, ret_bind, Arr.ret_read, ret_steps, hM, decide_eq_true_eq]
    exact decide_eq_decide.2 (triangleReductionGraph_adj J).symm

/-- The adjacency lists of `G = triangleReductionGraph J` returned by `redDataM`, as an input in
the format of the paper. -/
def redAdjList (I : AdjList J) : AdjList (triangleReductionGraph J) where
  vs := (redDataM I).ret.1
  adj := (redDataM I).ret.2
  vs_nodup := by rw [ret_redDataM]; exact nodup_copies3 I.vs_nodup
  mem_vs x := by rw [ret_redDataM]; exact (mem_copies3 _ _).2 (I.mem_vs _)
  adj_nodup x := by rw [ret_redDataM]; exact (nodup_copies3 I.vs_nodup).filter _
  mem_adj x y := by
    rw [ret_redDataM]
    simp [redAdj, (mem_copies3 _ _).2 (I.mem_vs y.1)]

/-- The construction in the cost model with its result packaged as an `AdjList`: the value is the
value of `redDataM I` and the time is its time. -/
def redAdjListM (I : AdjList J) : TimeM (AdjList (triangleReductionGraph J)) :=
  ⟨redAdjList I, (redDataM I).time⟩

@[simp] theorem ret_redAdjListM (I : AdjList J) : (redAdjListM I).ret = redAdjList I := rfl
@[simp] theorem time_redAdjListM (I : AdjList J) :
    (redAdjListM I).time = (redDataM I).time := rfl

/-- `∑_{v} deg(v) ≤ n²` over the vertex list. -/
theorem sum_degree_vs_le (I : AdjList J) :
    (I.vs.map fun u => J.degree u).sum ≤ Fintype.card V * Fintype.card V := by
  have h := List.sum_le_card_nsmul (I.vs.map fun u => J.degree u) (Fintype.card V) (by
    intro d hd
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hd
    exact (J.degree_lt_card_verts u).le)
  simpa [I.length_vs] using h

/-- **Cost of the construction**: at most `57 n² + 14 n` steps. -/
theorem time_redDataM (I : AdjList J) :
    (redDataM I).time ≤ 57 * Fintype.card V ^ 2 + 14 * Fintype.card V := by
  simp only [redDataM, time_bind, time_pure, ret_copies3M, time_copies3M, Arr.time_init,
    Arr.ret_init, length_copies3, I.length_vs]
  have h1 := time_localMatrixM I I.vs
  rw [I.length_vs] at h1
  have h2 := sum_degree_vs_le I
  have h3 := time_redRowsM (localMatrixM I I.vs).ret (copies3 I.vs) (copies3 I.vs)
    (fun _ => [])
  rw [length_copies3, I.length_vs] at h3
  have e : 3 * Fintype.card V * (6 * (3 * Fintype.card V) + 1) =
      54 * Fintype.card V ^ 2 + 3 * Fintype.card V := by ring
  have e' : Fintype.card V * Fintype.card V = Fintype.card V ^ 2 := by ring
  rw [e] at h3
  rw [e'] at h1 h2
  omega

/-- **Cost of the construction**, in the form `O(n²)`: at most `71 (n² + 1)` steps. -/
theorem time_redDataM_le (I : AdjList J) :
    (redDataM I).time ≤ 71 * (Fintype.card V ^ 2 + 1) := by
  have h := time_redDataM I
  have hn : Fintype.card V ≤ Fintype.card V ^ 2 + 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · omega
    · nlinarith
  omega

/-! ## Proposition 22 -/

/-- **The algorithm of Proposition 22**: construct the adjacency lists of `G = J'ᶜ` from those of
`J` (`redAdjListM`), then run the algorithm `A` for the promise problem (eq:promise) on them. -/
def prop22M (A : (H : SimpleGraph (V × Fin 3)) → AdjList H → TimeM Bool) (I : AdjList J) :
    TimeM Bool :=
  redAdjListM I >>= A (triangleReductionGraph J)

/-- **Proposition 22** (prop:triangle), running time. Let `A` be an arbitrary algorithm, in the
cost model, that receives the adjacency lists of a graph `H` on the vertex type `V × Fin 3`, and
assume only that, on every such graph with `α(H) ≤ 3`, it returns `decide (α(H) = 3)` (`hA`) in at
most `φ N` steps, `N = |V × Fin 3|` being the number of vertices of `H` (`hφ`). Then `prop22M A`,
given the adjacency lists of `J` on `n` vertices, decides whether `J` has a triangle in at most
`71 (n² + 1) + φ(3n)` steps. -/
theorem prop22_time (φ : ℕ → ℕ) (A : (H : SimpleGraph (V × Fin 3)) → AdjList H → TimeM Bool)
    (hA : ∀ (H : SimpleGraph (V × Fin 3)) [DecidableRel H.Adj] (I : AdjList H),
      alpha H ≤ 3 → (A H I).ret = decide (alpha H = 3))
    (hφ : ∀ (H : SimpleGraph (V × Fin 3)) [DecidableRel H.Adj] (I : AdjList H),
      alpha H ≤ 3 → (A H I).time ≤ φ (Fintype.card (V × Fin 3)))
    (I : AdjList J) :
    (prop22M A I).ret = decide (∃ x y z : V, J.Adj x y ∧ J.Adj x z ∧ J.Adj y z) ∧
      (prop22M A I).time ≤ 71 * (Fintype.card V ^ 2 + 1) + φ (3 * Fintype.card V) := by
  have hα := prop22_alpha_le_three J
  constructor
  · simp only [prop22M, ret_bind, ret_redAdjListM]
    rw [hA _ _ hα]
    exact decide_eq_decide.2 (prop22_alpha_eq_three_iff J)
  · simp only [prop22M, time_bind, time_redAdjListM, ret_redAdjListM]
    have h1 := time_redDataM_le I
    have h2 := hφ _ (redAdjList I) hα
    rw [card_vertices] at h2
    omega

/-- **Proposition 22** (prop:triangle), running time, for an algorithm `A` for the promise problem
defined on graphs on every finite vertex type (the form of the statement of the paper): the
hypotheses of `prop22_time` are the instances of those of `A` at the vertex type `V × Fin 3`. -/
theorem prop22_time_poly (φ : ℕ → ℕ)
    (A : {W : Type} → [Fintype W] → [DecidableEq W] → (H : SimpleGraph W) → AdjList H → TimeM Bool)
    (hA : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (I : AdjList H), alpha H ≤ 3 → (A H I).ret = decide (alpha H = 3))
    (hφ : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (I : AdjList H), alpha H ≤ 3 → (A H I).time ≤ φ (Fintype.card W))
    (I : AdjList J) :
    (prop22M (fun H => A H) I).ret = decide (∃ x y z : V, J.Adj x y ∧ J.Adj x z ∧ J.Adj y z) ∧
      (prop22M (fun H => A H) I).time ≤ 71 * (Fintype.card V ^ 2 + 1) + φ (3 * Fintype.card V) :=
  prop22_time φ (fun H => A H) (fun H _ I h => hA _ H I h) (fun H _ I h => hφ _ H I h) I

end TriangleReduction

end Cost

end MwssClawFree
