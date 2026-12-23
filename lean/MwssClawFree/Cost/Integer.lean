import MwssClawFree.Cost.Pipeline

/-!
# Theorem 20 (a Lean extra since 23 December 2026) and Section 5.4: the running time for integer weights

Paper objects covered (Section 5.4, `sec:proof-int`):

* the doubled graph `Γ^{×2}` of [DP14, Section 1] and [DPS18, Section 1.1]: two disjoint copies of
  `Γ` and an edge of weight zero between the two copies of every vertex
  (`EdgeListGraph.double`, `doubleW`), built in `O(n_Γ + m_Γ)` time; it is simple if `Γ` is, and
  a maximum-weight perfect matching of `Γ^{×2}` restricts to a maximum-weight matching of `Γ` in the
  first copy (`isMaxWeightMatchingOn_restrict`, **proved**);
* the algorithm of Duan, Pettie and Su [DPS18] as the explicit literature hypothesis `DPS18Spec`;
* the algorithm of [GMG86] on the doubled weights `2w*` (same maximum-weight matchings,
  `isMaxWeightMatchingOn_two_mul`), materialized in an array (`doubleArrM`, `4 m_Γ` steps), with
  the weaker literature hypothesis `GMG86SpecEven`: (P1)–(P4) are required only for even integer
  weights, the only inputs on which [GMG86] is run here (implied by `GMG86SpecAll`,
  `GMG86SpecAll.even`);
* the weights of `Γ^{×2}`, materialized in an array (`doubleWArrM`, `3 (2 m_Γ + n_Γ)` steps)
  before the call of [DPS18];
* the interleaved execution of the two algorithms, which stops as soon as one of them terminates
  (`interleave`, a primitive of the cost model introduced in this file, described below), and the resulting matching
  algorithm `intMatch`;
* **Theorem 20** (`thm:global-int`, removed from the paper on 23 December 2026 and kept as an extra):
  `theorem20`, the correctness and the bound
  `C (n² + min {n α(G) ⌊log₂ n⌋, n ⌊√n⌋ (⌊log₂ (n W)⌋ + 1)} + 1)` for integer weights of magnitude
  at most `W ≥ 1`; and its "in particular" clause, `theorem20_polynomial`: `O(n²)` when
  `W ≤ n^k` for a constant `k`, which is the paragraph of Section 5.4 of the current paper.

## Modelling choices

* **`interleave`** is a primitive added in this file: `interleave a b` returns the value of the
  computation with the smaller number of steps and costs `2 min(t_a, t_b) + 1` steps. It models the
  execution of the two algorithms step by step in alternation, stopping as soon as one of them
  terminates (Section 5.4: "the two algorithms are run in an interleaved fashion, and the
  computation stops as soon as one of them terminates"): after `2 min(t_a, t_b)` alternating steps
  the faster one has finished; the `+ 1` is the final test. Its cost is defined from the costs of
  its two arguments, which is the only place in the library where a primitive inspects the cost of
  a computation.
* The weights are integers (`R = ℤ`); the word-RAM model with `O(log(n w_max))`-bit words is the
  same unit-cost model `TimeM` (Section 2.1).
* [DPS18] is stated for simple graphs with nonnegative integer weights at most `N`, `N ≥ 1`, that
  have a perfect matching; the bound is written
  `c (m_Γ ⌊√n_Γ⌋ (⌊log₂ (n_Γ N)⌋ + 1) + n_Γ + m_Γ + 1)`, the terms `+ 1` and `n_Γ + m_Γ + 1` being
  the usual reading of the `O(·)` bound (reading the input).
* The integer algorithm first checks, in `m_Γ` steps, that all the weights are nonnegative (they
  are, for the root weights, `NS21Output.replW_bounds`); otherwise it runs [GMG86] alone. This makes
  it a correct matching algorithm on every input, as required by `MatchCorrect`.
-/

namespace MwssClawFree

open Finset TimeM

/-! ## Interleaving -/

namespace TimeM

variable {α : Type}

/-- **Interleaved execution (a primitive of the cost model).** Run `a` and `b` one
step each in alternation and stop as soon as one of them terminates, returning its value: the cost
is `2 min(t_a, t_b) + 1`. -/
def interleave (a b : TimeM α) : TimeM α :=
  if a.time ≤ b.time then ⟨a.ret, 2 * a.time + 1⟩ else ⟨b.ret, 2 * b.time + 1⟩

theorem time_interleave (a b : TimeM α) : (interleave a b).time = 2 * min a.time b.time + 1 := by
  unfold interleave
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]

theorem ret_interleave (a b : TimeM α) :
    (interleave a b).ret = a.ret ∨ (interleave a b).ret = b.ret := by
  unfold interleave
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end TimeM

/-! ## Perfect matchings and the doubled graph -/

namespace Multigraph

variable {X E : Type} [DecidableEq X] [DecidableEq E]

/-- A perfect matching of the multigraph with vertex list `vs` and edge set `F`. -/
def IsPerfectMatchingOn (H : Multigraph X E) (vs : List X) (F M : Finset E) : Prop :=
  M ⊆ F ∧ H.IsMatching M ∧ ∀ v ∈ vs, ∃ e ∈ M, v ∈ H.ends e

/-- A maximum-weight perfect matching. -/
def IsMaxWeightPerfectMatchingOn (H : Multigraph X E) (vs : List X) (c : E → ℤ)
    (F M : Finset E) : Prop :=
  H.IsPerfectMatchingOn vs F M ∧ ∀ M', H.IsPerfectMatchingOn vs F M' → wt c M' ≤ wt c M

/-- **The doubled multigraph** ([DP14, Section 1], [DPS18, Section 1.1]): two copies of `H` on the
vertices `Sum.inl x` and `Sum.inr x`, and the edge `Sum.inr (Sum.inr x)` joining the two copies of
every vertex `x`. -/
def double (H : Multigraph X E) : Multigraph (X ⊕ X) (E ⊕ E ⊕ X) where
  src := fun
    | .inl e => .inl (H.src e)
    | .inr (.inl e) => .inr (H.src e)
    | .inr (.inr x) => .inl x
  tgt := fun
    | .inl e => .inl (H.tgt e)
    | .inr (.inl e) => .inr (H.tgt e)
    | .inr (.inr x) => .inr x
  src_ne_tgt := by
    rintro (e | e | x) <;> simp [H.src_ne_tgt]

variable (H : Multigraph X E)

theorem ends_double_inl (e : E) : H.double.ends (.inl e) = (H.ends e).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext v; rcases v with v | v <;> simp [ends, double]

theorem ends_double_inr_inl (e : E) :
    H.double.ends (.inr (.inl e)) = (H.ends e).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext v; rcases v with v | v <;> simp [ends, double]

theorem ends_double_inr_inr (x : X) : H.double.ends (.inr (.inr x)) = {.inl x, .inr x} := by
  simp [ends, double]

end Multigraph

/-- The weights of the doubled graph: those of `Γ` on both copies, zero on the vertical edges. -/
def doubleW {E X : Type} (c : E → ℤ) : E ⊕ E ⊕ X → ℤ
  | .inl e => c e
  | .inr (.inl e) => c e
  | .inr (.inr _) => 0

namespace EdgeListGraph

variable {X E : Type} [DecidableEq X] [DecidableEq E]

/-- **The doubled graph `Γ^{×2}`**, with `2 n_Γ` vertices and `2 m_Γ + n_Γ` edges. -/
def double (Γ : EdgeListGraph X E) : EdgeListGraph (X ⊕ X) (E ⊕ E ⊕ X) :=
  ⟨Γ.H.double, Γ.vs.map Sum.inl ++ Γ.vs.map Sum.inr,
    Γ.es.map Sum.inl ++ Γ.es.map (Sum.inr ∘ Sum.inl) ++ Γ.vs.map (Sum.inr ∘ Sum.inr)⟩

variable (Γ : EdgeListGraph X E)

theorem nV_double : Γ.double.nV = 2 * Γ.nV := by simp [double, nV]; ring

theorem nE_double : Γ.double.nE = 2 * Γ.nE + Γ.nV := by simp [double, nE, nV]; ring

theorem mem_es_double (e : E ⊕ E ⊕ X) : e ∈ Γ.double.es ↔
    (∃ f ∈ Γ.es, e = .inl f) ∨ (∃ f ∈ Γ.es, e = .inr (.inl f)) ∨ ∃ x ∈ Γ.vs, e = .inr (.inr x) := by
  rcases e with e | e | x <;> simp [double, eq_comm]

/-- `Γ^{×2}` is simple if `Γ` is (Section 5.4). -/
theorem simple_double {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) : Γ.double.Simple where
  vs_nodup := by
    refine List.Nodup.append (hΓ.vs_nodup.map Sum.inl_injective)
      (hΓ.vs_nodup.map Sum.inr_injective) ?_
    rw [List.disjoint_left]; intro a ha hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, h⟩ := List.mem_map.1 hb
    exact Sum.inr_ne_inl h
  es_nodup := by
    refine List.Nodup.append (List.Nodup.append (hΓ.es_nodup.map Sum.inl_injective)
      (hΓ.es_nodup.map (Sum.inr_injective.comp Sum.inl_injective)) ?_)
      (hΓ.vs_nodup.map (Sum.inr_injective.comp Sum.inr_injective)) ?_
    · rw [List.disjoint_left]; intro a ha hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, h⟩ := List.mem_map.1 hb
      simp at h
    · rw [List.disjoint_left]; intro a ha hb
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      rcases List.mem_append.1 ha with h | h <;> obtain ⟨x, -, h'⟩ := List.mem_map.1 h <;>
        simp at h'
  src_mem := by
    intro e he
    rcases (Γ.mem_es_double e).1 he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩
    · simp [double, Multigraph.double, hΓ.src_mem f hf]
    · simp [double, Multigraph.double, hΓ.src_mem f hf]
    · simp [double, Multigraph.double, hx]
  tgt_mem := by
    intro e he
    rcases (Γ.mem_es_double e).1 he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩
    · simp [double, Multigraph.double, hΓ.tgt_mem f hf]
    · simp [double, Multigraph.double, hΓ.tgt_mem f hf]
    · simp [double, Multigraph.double, hx]
  no_parallel := by
    intro e he f hf hef
    simp only [double] at hef
    rcases (Γ.mem_es_double e).1 he with ⟨e, he', rfl⟩ | ⟨e, he', rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases (Γ.mem_es_double f).1 hf with ⟨f, hf', rfl⟩ | ⟨f, hf', rfl⟩ | ⟨y, hy, rfl⟩
    · rw [Γ.H.ends_double_inl, Γ.H.ends_double_inl] at hef
      rw [hΓ.no_parallel e he' f hf' (Finset.map_injective _ hef)]
    · exfalso
      have h := congrArg (fun s => Sum.inl (Γ.H.src e) ∈ s) hef
      simp [Multigraph.ends, Multigraph.double] at h
    · exfalso
      have h := congrArg (fun s => Sum.inr y ∈ s) hef
      simp [Multigraph.ends, Multigraph.double] at h
    · exfalso
      have h := congrArg (fun s => Sum.inr (Γ.H.src e) ∈ s) hef
      simp [Multigraph.ends, Multigraph.double] at h
    · rw [Γ.H.ends_double_inr_inl, Γ.H.ends_double_inr_inl] at hef
      rw [hΓ.no_parallel e he' f hf' (Finset.map_injective _ hef)]
    · exfalso
      have h := congrArg (fun s => Sum.inl y ∈ s) hef
      simp [Multigraph.ends, Multigraph.double] at h
    · exfalso
      have h := congrArg (fun s => Sum.inr x ∈ s) hef
      simp [Multigraph.ends, Multigraph.double] at h
    · exfalso
      have h := congrArg (fun s => Sum.inl x ∈ s) hef
      simp [Multigraph.ends, Multigraph.double] at h
    · have h := congrArg (fun s => Sum.inl x ∈ s) hef
      simp [Multigraph.ends, Multigraph.double] at h
      rw [h]

end EdgeListGraph

namespace EdgeListGraph

variable {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E)

/-- The edges of `P` in the first copy. -/
noncomputable def restrict₁ (P : Finset (E ⊕ E ⊕ X)) : Finset E := P.preimage Sum.inl Sum.inl_injective.injOn

/-- The edges of `P` in the second copy. -/
noncomputable def restrict₂ (P : Finset (E ⊕ E ⊕ X)) : Finset E :=
  P.preimage (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective).injOn

/-- The vertical edges of `P`. -/
noncomputable def restrict₃ (P : Finset (E ⊕ E ⊕ X)) : Finset X :=
  P.preimage (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective).injOn

/-- The perfect matching of `Γ^{×2}` made of a matching `M` of `Γ` in both copies and of the
vertical edges at the vertices not covered by `M`. -/
def dbl (M : Finset E) : Finset (E ⊕ E ⊕ X) :=
  M.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    M.map ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩ ∪
    (Γ.vs.toFinset.filter fun x => ∀ e ∈ M, x ∉ Γ.H.ends e).map
      ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩

theorem mem_dbl {M : Finset E} (e : E ⊕ E ⊕ X) : e ∈ Γ.dbl M ↔
    (∃ f ∈ M, e = .inl f) ∨ (∃ f ∈ M, e = .inr (.inl f)) ∨
      ∃ x ∈ Γ.vs, (∀ f ∈ M, x ∉ Γ.H.ends f) ∧ e = .inr (.inr x) := by
  rcases e with e | e | x <;> simp [dbl, eq_comm]

theorem split_eq (P : Finset (E ⊕ E ⊕ X)) :
    P = ((restrict₁ P).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (restrict₂ P).map ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩) ∪
      (restrict₃ P).map ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩ := by
  ext e; rcases e with e | e | x <;> simp [restrict₁, restrict₂, restrict₃]

theorem wt_split (c : E → ℤ) (P : Finset (E ⊕ E ⊕ X)) :
    wt (doubleW c) P = wt c (restrict₁ P) + wt c (restrict₂ P) := by
  conv_lhs => rw [split_eq P]
  unfold wt
  rw [sum_union, sum_union, sum_map, sum_map, sum_map]
  · simp [doubleW]
  · rw [disjoint_left]; intro a ha hb
    simp only [mem_map, Function.Embedding.coeFn_mk] at ha hb
    obtain ⟨x, -, rfl⟩ := ha; obtain ⟨y, -, h⟩ := hb; simp at h
  · rw [disjoint_left]; intro a ha hb
    simp only [mem_union, mem_map, Function.Embedding.coeFn_mk] at ha hb
    obtain ⟨y, -, rfl⟩ := hb
    rcases ha with ⟨x, -, h⟩ | ⟨x, -, h⟩ <;> simp at h

theorem wt_dbl (c : E → ℤ) (M : Finset E) : wt (doubleW c) (Γ.dbl M) = 2 * wt c M := by
  have h1 : restrict₁ (Γ.dbl M) = M := by ext e; simp [restrict₁, dbl]
  have h2 : restrict₂ (Γ.dbl M) = M := by ext e; simp [restrict₂, dbl]
  rw [wt_split, h1, h2]; ring

variable {Γ}

/-- `dbl M` is a perfect matching of `Γ^{×2}` for every matching `M` of `Γ`. -/
theorem isPerfect_dbl {M : Finset E} (hMF : M ⊆ Γ.es.toFinset) (hM : Γ.H.IsMatching M) :
    Γ.double.H.IsPerfectMatchingOn Γ.double.vs Γ.double.es.toFinset (Γ.dbl M) := by
  refine ⟨fun e he => ?_, fun e he f hf hef => ?_, fun v hv => ?_⟩
  · rw [List.mem_toFinset, mem_es_double]
    rcases (Γ.mem_dbl e).1 he with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨x, hx, -, rfl⟩
    · exact Or.inl ⟨g, List.mem_toFinset.1 (hMF hg), rfl⟩
    · exact Or.inr (Or.inl ⟨g, List.mem_toFinset.1 (hMF hg), rfl⟩)
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  · simp only [double]
    rcases (Γ.mem_dbl e).1 he with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨x, hx, hxM, rfl⟩ <;>
    rcases (Γ.mem_dbl f).1 hf with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩ | ⟨y, hy, hyM, rfl⟩
    · rw [Γ.H.ends_double_inl, Γ.H.ends_double_inl, disjoint_map]
      exact hM hg hg' fun h => hef (h ▸ rfl)
    · rw [Γ.H.ends_double_inl, Γ.H.ends_double_inr_inl, disjoint_left]
      intro a ha hb; simp only [mem_map, Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨_, -, rfl⟩ := ha; obtain ⟨_, -, h⟩ := hb; simp at h
    · rw [Γ.H.ends_double_inl, Γ.H.ends_double_inr_inr, disjoint_left]
      intro a ha hb; simp only [mem_map, Function.Embedding.coeFn_mk] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hb
      exact hyM g hg (hb ▸ hu)
    · rw [Γ.H.ends_double_inr_inl, Γ.H.ends_double_inl, disjoint_left]
      intro a ha hb; simp only [mem_map, Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨_, -, rfl⟩ := ha; obtain ⟨_, -, h⟩ := hb; simp at h
    · rw [Γ.H.ends_double_inr_inl, Γ.H.ends_double_inr_inl, disjoint_map]
      exact hM hg hg' fun h => hef (h ▸ rfl)
    · rw [Γ.H.ends_double_inr_inl, Γ.H.ends_double_inr_inr, disjoint_left]
      intro a ha hb; simp only [mem_map, Function.Embedding.coeFn_mk] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or] at hb
      exact hyM g hg (hb ▸ hu)
    · rw [Γ.H.ends_double_inr_inr, Γ.H.ends_double_inl, disjoint_left]
      intro a ha hb; simp only [mem_map, Function.Embedding.coeFn_mk] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at ha
      exact hxM g' hg' (ha ▸ hu)
    · rw [Γ.H.ends_double_inr_inr, Γ.H.ends_double_inr_inl, disjoint_left]
      intro a ha hb; simp only [mem_map, Function.Embedding.coeFn_mk] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or] at ha
      exact hxM g' hg' (ha ▸ hu)
    · rw [Γ.H.ends_double_inr_inr, Γ.H.ends_double_inr_inr, disjoint_left]
      have hxy : x ≠ y := fun h => hef (h ▸ rfl)
      intro a ha hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp_all
  · simp only [double, List.mem_append, List.mem_map] at hv
    by_cases hc : ∃ g ∈ M, ∃ x, v = .inl x ∧ x ∈ Γ.H.ends g ∨ v = .inr x ∧ x ∈ Γ.H.ends g
    · obtain ⟨g, hg, x, ⟨rfl, hxg⟩ | ⟨rfl, hxg⟩⟩ := hc
      · refine ⟨.inl g, (Γ.mem_dbl _).2 (Or.inl ⟨g, hg, rfl⟩), ?_⟩
        simp only [double]; rw [Γ.H.ends_double_inl]; simpa using hxg
      · refine ⟨.inr (.inl g), (Γ.mem_dbl _).2 (Or.inr (Or.inl ⟨g, hg, rfl⟩)), ?_⟩
        simp only [double]; rw [Γ.H.ends_double_inr_inl]; simpa using hxg
    · push_neg at hc
      rcases hv with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · refine ⟨.inr (.inr x), (Γ.mem_dbl _).2 (Or.inr (Or.inr ⟨x, hx,
          fun g hg hxg => (hc g hg x).1 rfl hxg, rfl⟩)), ?_⟩
        simp only [double]; rw [Γ.H.ends_double_inr_inr]; simp
      · refine ⟨.inr (.inr x), (Γ.mem_dbl _).2 (Or.inr (Or.inr ⟨x, hx,
          fun g hg hxg => (hc g hg x).2 rfl hxg, rfl⟩)), ?_⟩
        simp only [double]; rw [Γ.H.ends_double_inr_inr]; simp

theorem restrict₁_isMatching {P : Finset (E ⊕ E ⊕ X)}
    (hP : Γ.double.H.IsPerfectMatchingOn Γ.double.vs Γ.double.es.toFinset P) :
    restrict₁ P ⊆ Γ.es.toFinset ∧ Γ.H.IsMatching (restrict₁ P) := by
  refine ⟨fun e he => ?_, fun e he f hf hef => ?_⟩
  · have := List.mem_toFinset.1 (hP.1 (mem_preimage.1 he))
    rw [mem_es_double] at this
    rcases this with ⟨g, hg, h⟩ | ⟨g, -, h⟩ | ⟨x, -, h⟩
    · cases h; exact List.mem_toFinset.2 hg
    · cases h
    · cases h
  · have h := hP.2.1 (mem_preimage.1 he) (mem_preimage.1 hf) (fun h => hef (Sum.inl_injective h))
    simp only [double] at h
    rwa [Γ.H.ends_double_inl, Γ.H.ends_double_inl, disjoint_map] at h

theorem restrict₂_isMatching {P : Finset (E ⊕ E ⊕ X)}
    (hP : Γ.double.H.IsPerfectMatchingOn Γ.double.vs Γ.double.es.toFinset P) :
    restrict₂ P ⊆ Γ.es.toFinset ∧ Γ.H.IsMatching (restrict₂ P) := by
  refine ⟨fun e he => ?_, fun e he f hf hef => ?_⟩
  · have := List.mem_toFinset.1 (hP.1 (mem_preimage.1 he))
    rw [mem_es_double] at this
    rcases this with ⟨g, -, h⟩ | ⟨g, hg, h⟩ | ⟨x, -, h⟩
    · cases h
    · simp only [Function.comp_apply, Sum.inr.injEq, Sum.inl.injEq] at h
      subst h; exact List.mem_toFinset.2 hg
    · simp at h
  · have h := hP.2.1 (mem_preimage.1 he) (mem_preimage.1 hf)
      (fun h => hef (by simpa using h))
    simp only [double, Function.comp_apply] at h
    rwa [Γ.H.ends_double_inr_inl, Γ.H.ends_double_inr_inl, disjoint_map] at h

/-- **A maximum-weight perfect matching of `Γ^{×2}` restricts to a maximum-weight matching of `Γ`**
in the first copy ([DP14, Section 1]; Section 5.4: "a maximum-weight perfect matching of `Γ^{×2}`
corresponds to a pair of maximum-weight matchings of `Γ`, one in each copy"). -/
theorem isMaxWeightMatchingOn_restrict {c : E → ℤ} {P : Finset (E ⊕ E ⊕ X)}
    (hP : Γ.double.H.IsMaxWeightPerfectMatchingOn Γ.double.vs (doubleW c) Γ.double.es.toFinset P) :
    Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset (restrict₁ P) := by
  obtain ⟨h1F, h1M⟩ := restrict₁_isMatching hP.1
  obtain ⟨h2F, h2M⟩ := restrict₂_isMatching hP.1
  refine ⟨h1F, h1M, fun M' hM'F hM' => ?_⟩
  have e0 := wt_split c P
  have a := hP.2 _ (isPerfect_dbl hM'F hM')
  have b := hP.2 _ (isPerfect_dbl h1F h1M)
  have d := hP.2 _ (isPerfect_dbl h2F h2M)
  rw [wt_dbl] at a b d
  omega

end EdgeListGraph

/-! ## The literature hypothesis [DPS18] and the integer matching algorithm -/

/-- **Literature hypothesis: the algorithm of Duan, Pettie and Su** ([DPS18]: R. Duan, S. Pettie and
H.-H. Su, *Scaling algorithms for weighted matching in general graphs*, ACM Trans. Algorithms 14
(2018), abstract and Theorem 4.3, with the doubled graph of Section 1.1): on a simple graph with `n_Γ` vertices, `m_Γ` edges and
nonnegative integer edge weights at most `N` (`N ≥ 1`) that has a perfect matching, a
maximum-weight perfect matching is computed in `O(m_Γ √n_Γ log(n_Γ N))` time, written
`c (m_Γ ⌊√n_Γ⌋ (⌊log₂ (n_Γ N)⌋ + 1) + n_Γ + m_Γ + 1)`. -/
def DPS18Spec (dps : MatchAlg ℤ) (c : ℕ) : Prop :=
  ∀ {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (w : E → ℤ) (N : ℕ),
    Γ.Simple → 1 ≤ N → (∀ e ∈ Γ.es, 0 ≤ w e ∧ w e ≤ N) →
    (∃ M, Γ.H.IsPerfectMatchingOn Γ.vs Γ.es.toFinset M) →
    Γ.H.IsMaxWeightPerfectMatchingOn Γ.vs w Γ.es.toFinset (dps Γ w).ret ∧
    (dps Γ w).time ≤ c * (Γ.nE * Nat.sqrt Γ.nV * (Nat.log 2 (Γ.nV * N) + 1) + Γ.nV + Γ.nE + 1)

section IntMatch

variable {X E : Type} [DecidableEq X] [DecidableEq E]

/-- **Literature hypothesis: (P1)–(P4) of [GMG86] for even integer weights.** In Theorem 20 (until 23 December 2026), the
algorithm of [GMG86] is run in the word RAM on the doubled weights `2 w*`, which are even integers
(Section 5.4 until 23 December 2026: "with even integer edge weights, the halvings of the algorithm produce only
integers"). The hypothesis is therefore required only on the inputs on which it is used: simple
graphs whose edge weights are even integers. Its content is that of `GMG86Spec` (see there for
the quotations of [GMG86]), restricted to these inputs; it is implied by `GMG86SpecAll` on `ℤ`
(`GMG86SpecAll.even`). -/
def GMG86SpecEven (gmg : MatchAlg ℤ) (c : ℕ) : Prop :=
  ∀ {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (w : E → ℤ), Γ.Simple →
    (∀ e ∈ Γ.es, Even (w e)) → ∃ t : GMGTrace E,
      (gmg Γ w).ret = t.result ∧ (gmg Γ w).time = t.time ∧ t.AugmentsByOne ∧
      Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset t.result ∧
      t.initCost ≤ c * (Γ.nV + Γ.nE + 1) ∧
      ∀ s ∈ t.stageCosts, s ≤ c * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)

theorem GMG86SpecAll.even {gmg : MatchAlg ℤ} {c : ℕ} (h : GMG86SpecAll gmg c) :
    GMG86SpecEven gmg c := fun Γ w hΓ _ => (h (X := _) (E := _)).run Γ w hΓ

namespace GMG86SpecEven

variable {gmg : MatchAlg ℤ} {cG : ℕ}

/-- (P3) on even weights. -/
theorem isMaxWeightMatching (h : GMG86SpecEven gmg cG) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple)
    {w : E → ℤ} (hw : ∀ e ∈ Γ.es, Even (w e)) :
    Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset (gmg Γ w).ret := by
  obtain ⟨t, hret, -, -, hP3, -⟩ := h Γ w hΓ hw
  rw [hret]; exact hP3

/-- **The count of Section 5.3 on even weights** (as `GMG86Spec.time_le`). -/
theorem time_le (h : GMG86SpecEven gmg cG) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) {w : E → ℤ}
    (hw : ∀ e ∈ Γ.es, Even (w e)) {r : ℕ}
    (hr : ∀ M, Γ.H.IsMaxWeightMatchingOn w Γ.es.toFinset M → M.card ≤ r) :
    (gmg Γ w).time ≤ cG * (Γ.nV + Γ.nE + 1) + (r + 1) * (cG * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)) := by
  obtain ⟨t, -, htime, hP2, hP3, hinit, hstage⟩ := h Γ w hΓ hw
  have haug : t.numAug ≤ r := by rw [t.numAug_eq_card_result hP2]; exact hr _ hP3
  have hst : t.numStages ≤ r + 1 := by simp only [GMGTrace.numStages]; omega
  have hsum := List.sum_le_card_nsmul t.stageCosts _ hstage
  rw [smul_eq_mul, t.length_stageCosts] at hsum
  rw [htime, GMGTrace.time]
  have := Nat.mul_le_mul_right (cG * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)) hst
  omega

end GMG86SpecEven

/-- Weights that agree on `F` have the same maximum-weight matchings on `F`. -/
theorem isMaxWeightMatchingOn_congr {H : Multigraph X E} {c c' : E → ℤ} {F M : Finset E}
    (hcc : ∀ e ∈ F, c e = c' e) (h : H.IsMaxWeightMatchingOn c F M) :
    H.IsMaxWeightMatchingOn c' F M := by
  have hw : ∀ N ⊆ F, wt c N = wt c' N := fun N hN =>
    Finset.sum_congr rfl fun e he => hcc e (hN he)
  refine ⟨h.1, h.2.1, fun M' hF hM' => ?_⟩
  rw [← hw M' hF, ← hw M h.1]
  exact h.2.2 M' hF hM'

/-- Weights that agree on `F` have the same maximum-weight perfect matchings on `F`. -/
theorem isMaxWeightPerfectMatchingOn_congr {H : Multigraph X E} {vs : List X} {c c' : E → ℤ}
    {F M : Finset E} (hcc : ∀ e ∈ F, c e = c' e)
    (h : H.IsMaxWeightPerfectMatchingOn vs c F M) : H.IsMaxWeightPerfectMatchingOn vs c' F M := by
  have hw : ∀ N ⊆ F, wt c N = wt c' N := fun N hN =>
    Finset.sum_congr rfl fun e he => hcc e (hN he)
  refine ⟨h.1, fun M' hM' => ?_⟩
  rw [← hw M' hM'.1, ← hw M h.1.1]
  exact h.2 M' hM'

/-- **The doubled weights `2c`, materialized** in an array indexed by the edges of `Γ`: one write
per edge to initialize it, then, for every edge, one read of `c`, one addition and one write. -/
def doubleArrM (Γ : EdgeListGraph X E) (c : E → ℤ) : TimeM (E → ℤ) := do
  let A ← Arr.init Γ.es 0
  Γ.es.foldlM (fun A e => do
    let x ← Arr.read c e
    let y ← step (x + x)
    Arr.write A e y) A

theorem ret_doubleArrM (Γ : EdgeListGraph X E) (c : E → ℤ) :
    (doubleArrM Γ c).ret = fun e => if e ∈ Γ.es then 2 * c e else 0 := by
  unfold doubleArrM
  simp only [ret_bind, Arr.ret_init, ret_foldlM, Arr.ret_read, ret_step, Arr.ret_write]
  rw [foldl_update_eq (fun e => c e + c e)]
  funext e; split_ifs <;> ring

theorem ret_doubleArrM_apply (Γ : EdgeListGraph X E) (c : E → ℤ) (e : E) :
    (doubleArrM Γ c).ret e = if e ∈ Γ.es then 2 * c e else 0 := by
  rw [ret_doubleArrM]

theorem time_doubleArrM (Γ : EdgeListGraph X E) (c : E → ℤ) :
    (doubleArrM Γ c).time = 4 * Γ.nE := by
  unfold doubleArrM
  simp only [time_bind, Arr.time_init, Arr.ret_init]
  suffices h : ∀ A : E → ℤ, (Γ.es.foldlM (fun A e => do
      let x ← Arr.read c e
      let y ← step (x + x)
      Arr.write A e y) A).time = 3 * Γ.es.length by rw [h, EdgeListGraph.nE]; ring
  intro A
  generalize Γ.es = l
  induction l generalizing A with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldlM, time_bind, Arr.time_read, Arr.ret_read, time_step, ret_step,
      Arr.time_write, ih, List.length_cons]
    ring

/-- The doubled weights are even integers. -/
theorem even_ret_doubleArrM (Γ : EdgeListGraph X E) (c : E → ℤ) (e : E) :
    Even ((doubleArrM Γ c).ret e) := by
  rw [ret_doubleArrM_apply]; split_ifs
  · exact even_two_mul _
  · exact even_zero

/-- **The weights of `Γ^{×2}`, materialized** in an array indexed by its `2 m_Γ + n_Γ` edges: one
write per edge to initialize it, then, for every edge, one read (of `c` for the two copies of an
edge, of the constant `0` for a vertical edge) and one write. -/
def doubleWArrM (Γ : EdgeListGraph X E) (c : E → ℤ) : TimeM (E ⊕ E ⊕ X → ℤ) := do
  let A ← Arr.init Γ.double.es 0
  Γ.double.es.foldlM (fun A f => do
    let x ← step (doubleW c f)
    Arr.write A f x) A

theorem ret_doubleWArrM (Γ : EdgeListGraph X E) (c : E → ℤ) :
    (doubleWArrM Γ c).ret = fun f => if f ∈ Γ.double.es.toFinset then doubleW c f else 0 := by
  unfold doubleWArrM
  simp only [ret_bind, Arr.ret_init, ret_foldlM, ret_step, Arr.ret_write]
  rw [foldl_update_eq (doubleW c)]
  funext f
  by_cases h : f ∈ Γ.double.es <;> simp [h]

theorem ret_doubleWArrM_apply (Γ : EdgeListGraph X E) (c : E → ℤ) (f : E ⊕ E ⊕ X)
    (hf : f ∈ Γ.double.es) : (doubleWArrM Γ c).ret f = doubleW c f := by
  rw [ret_doubleWArrM]; exact if_pos (List.mem_toFinset.2 hf)

theorem time_doubleWArrM (Γ : EdgeListGraph X E) (c : E → ℤ) :
    (doubleWArrM Γ c).time = 3 * (2 * Γ.nE + Γ.nV) := by
  unfold doubleWArrM
  simp only [time_bind, Arr.time_init, Arr.ret_init]
  suffices h : ∀ A : E ⊕ E ⊕ X → ℤ, (Γ.double.es.foldlM (fun A f => do
      let x ← step (doubleW c f)
      Arr.write A f x) A).time = 2 * Γ.double.es.length by
    rw [h]; have := Γ.nE_double; rw [EdgeListGraph.nE] at this; rw [this]; ring
  intro A
  generalize Γ.double.es = l
  induction l generalizing A with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldlM, time_bind, time_step, ret_step, Arr.time_write, ih, List.length_cons]
    ring

/-- **The scaling route** (Section 5.4): build `Γ^{×2}` (`3 n_Γ + 2 m_Γ` steps) and the array of its
weights (`doubleWArrM`), compute a maximum-weight perfect matching with [DPS18], and read off the
edges of the first copy. -/
noncomputable def dpsRoute (dps : MatchAlg ℤ) (Γ : EdgeListGraph X E) (c : E → ℤ) : TimeM (Finset E) := do
  let Γ₂ ← steps (3 * Γ.nV + 2 * Γ.nE) Γ.double
  let c₂ ← doubleWArrM Γ c
  let P ← dps Γ₂ c₂
  steps P.card (EdgeListGraph.restrict₁ P)

/-- **The integer matching algorithm of Theorem 20**: the doubled weights `2c` are materialized in
an array (`doubleArrM`); if all the weights are nonnegative (checked in `m_Γ` steps), [GMG86] on
the doubled weights and the scaling route are interleaved; otherwise [GMG86] alone is run. -/
noncomputable def intMatch (gmg dps : MatchAlg ℤ) : MatchAlg ℤ := fun {_ _} _ _ Γ c => do
  let ok ← steps Γ.nE (decide (∀ e ∈ Γ.es, 0 ≤ c e))
  let c2 ← doubleArrM Γ c
  if ok then TimeM.interleave (gmg Γ c2) (dpsRoute dps Γ c)
  else gmg Γ c2

omit [DecidableEq E] in
theorem isMaxWeightMatchingOn_two_mul {H : Multigraph X E} {c : E → ℤ} {F M : Finset E}
    (h : H.IsMaxWeightMatchingOn (fun e => 2 * c e) F M) : H.IsMaxWeightMatchingOn c F M := by
  refine ⟨h.1, h.2.1, fun M' hF hM' => ?_⟩
  have := h.2.2 M' hF hM'
  simp only [wt, ← mul_sum] at this
  unfold wt; omega

/-- The matchings computed by [GMG86] on the array of the doubled weights are maximum-weight
matchings for `c`. -/
theorem gmg_doubleArr_isMax {gmg : MatchAlg ℤ} {cG : ℕ} (hgmg : GMG86SpecEven gmg cG)
    {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) (c : E → ℤ) :
    Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset (gmg Γ (doubleArrM Γ c).ret).ret := by
  have h := hgmg.isMaxWeightMatching hΓ (w := (doubleArrM Γ c).ret)
    fun e _ => even_ret_doubleArrM Γ c e
  refine isMaxWeightMatchingOn_two_mul (isMaxWeightMatchingOn_congr (fun e he => ?_) h)
  rw [ret_doubleArrM_apply, if_pos (List.mem_toFinset.1 he)]

theorem dpsRoute_isMaxWeightMatchingOn {dps : MatchAlg ℤ} {cD : ℕ} (hdps : DPS18Spec dps cD)
    {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) {c : E → ℤ} (hc : ∀ e ∈ Γ.es, 0 ≤ c e) :
    Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset (dpsRoute dps Γ c).ret := by
  set N : ℕ := ∑ e ∈ Γ.es.toFinset, (c e).toNat + 1
  have hN : ∀ e ∈ Γ.double.es, 0 ≤ (doubleWArrM Γ c).ret e ∧ (doubleWArrM Γ c).ret e ≤ N := by
    intro e he
    rw [ret_doubleWArrM_apply Γ c e he]
    have hle : ∀ f ∈ Γ.es, c f ≤ N := by
      intro f hf
      have h1 : (c f).toNat ≤ ∑ e ∈ Γ.es.toFinset, (c e).toNat :=
        single_le_sum (f := fun e => (c e).toNat) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.2 hf)
      have h2 := Int.self_le_toNat (c f)
      have h3 : ((c f).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast (show (c f).toNat ≤ N by omega)
      omega
    rcases (Γ.mem_es_double e).1 he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨x, -, rfl⟩
    · exact ⟨hc f hf, hle f hf⟩
    · exact ⟨hc f hf, hle f hf⟩
    · simp [doubleW]
  have hP := (hdps Γ.double ((doubleWArrM Γ c).ret) N (EdgeListGraph.simple_double hΓ) (by omega) hN
    ⟨_, EdgeListGraph.isPerfect_dbl (M := ∅) (empty_subset _) (fun _ h => absurd h (not_mem_empty _))⟩).1
  have hP' := isMaxWeightPerfectMatchingOn_congr (c' := doubleW c) (fun f hf => by
    rw [ret_doubleWArrM_apply Γ c f (List.mem_toFinset.1 hf)]) hP
  unfold dpsRoute
  simp only [ret_bind, ret_steps]
  exact EdgeListGraph.isMaxWeightMatchingOn_restrict hP'

/-- **Correctness of the integer matching algorithm**: it returns a maximum-weight matching of every
simple graph ((P3) for [GMG86] on the even doubled weights, [DPS18] and the doubling on the scaling
route). -/
theorem intMatch_correct {gmg dps : MatchAlg ℤ} {cG cD : ℕ} (hgmg : GMG86SpecEven gmg cG)
    (hdps : DPS18Spec dps cD) : MatchCorrect (intMatch gmg dps) := by
  intro X E _ _ Γ c hΓ
  have hG := gmg_doubleArr_isMax hgmg hΓ c
  unfold intMatch
  simp only [ret_bind, ret_steps]
  split_ifs with hok
  · rcases TimeM.ret_interleave (gmg Γ (doubleArrM Γ c).ret) (dpsRoute dps Γ c) with h | h <;>
      rw [h]
    · exact hG
    · exact dpsRoute_isMaxWeightMatchingOn hdps hΓ (by simpa using hok)
  · exact hG

end IntMatch

/-! ## Arithmetic for Theorem 20 -/

section Arith21

theorem sqrt_six_mul_le (x : ℕ) : Nat.sqrt (6 * x) ≤ 3 * Nat.sqrt x + 2 := by
  have h := Nat.lt_succ_sqrt' x
  have : Nat.sqrt (6 * x) < 3 * Nat.sqrt x + 3 := by
    rw [Nat.sqrt_lt']
    have e : (3 * Nat.sqrt x + 3) ^ 2 = 9 * (Nat.sqrt x).succ ^ 2 := by
      simp only [Nat.succ_eq_add_one]; ring
    rw [e]; omega
  omega

theorem log_six_mul_le (n : ℕ) : Nat.log 2 (6 * n) ≤ Nat.log 2 n + 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : Nat.log 2 (6 * n) ≤ Nat.log 2 (n * 2 * 2 * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by norm_num) (by positivity), Nat.log_mul_base (by norm_num) (by positivity),
    Nat.log_mul_base (by norm_num) (by omega)] at h1
  omega

/-- `log(6 n_K (n W + 1)) + 1 ≤ 6 (log(n W) + 1)` for `1 ≤ n_K ≤ n` and `W ≥ 1`. -/
theorem log_dps_le {nK n W : ℕ} (h1 : 1 ≤ nK) (h2 : nK ≤ n) (hW : 1 ≤ W) :
    Nat.log 2 (6 * nK * (n * W + 1)) + 1 ≤ 6 * (Nat.log 2 (n * W) + 1) := by
  have hn : 1 ≤ n := h1.trans h2
  have hnW : 1 ≤ n * W := Nat.one_le_iff_ne_zero.2 (by positivity)
  have a := Nat.log_mono_right (b := 2) (show 6 * nK * (n * W + 1) ≤ 6 * n * (n * W + 1) from
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2))
  have b := log_mul_le (6 * n) (n * W + 1) (by omega) (by omega)
  have c := log_six_mul_le n
  have d : Nat.log 2 (n * W + 1) ≤ Nat.log 2 (n * W) + 1 := by
    have := Nat.log_mono_right (b := 2) (show n * W + 1 ≤ n * W * 2 by omega)
    rwa [Nat.log_mul_base (by norm_num) (by omega)] at this
  have e : Nat.log 2 n ≤ Nat.log 2 (n * W) := Nat.log_mono_right (Nat.le_mul_of_pos_right _ hW)
  omega

theorem min_add_add_le (a b c d : ℕ) : min (c + a) (d + b) ≤ min a b + c + d := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (by omega)

theorem sum_min_le {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    ∑ i ∈ s, min (f i) (g i) ≤ min (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  le_min (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum fun _ _ => min_le_right _ _)

theorem min_mul_le (p q x y : ℕ) : min (p * x) (q * y) ≤ (p + q) * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (Nat.mul_le_mul_right _ (by omega))

theorem sq_half_le_two_pow : ∀ L : ℕ, ((L + 2) / 2) ^ 2 ≤ 2 ^ L
  | 0 => by norm_num
  | 1 => by norm_num
  | L + 2 => by
    have ih := sq_half_le_two_pow L
    have e : (L + 2 + 2) / 2 = (L + 2) / 2 + 1 := by omega
    have ht : 1 ≤ (L + 2) / 2 := by omega
    rw [e, pow_add]
    nlinarith

/-- `⌊log₂ n⌋ + 1 ≤ 2 ⌊√n⌋` for `n ≥ 1`. -/
theorem log_add_one_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ 2 * Nat.sqrt n := by
  set L := Nat.log 2 n
  have h1 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : (L + 2) / 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    have := sq_half_le_two_pow L
    rw [sq] at this; omega
  omega

/-- `⌊log₂ (n^j)⌋ ≤ j (⌊log₂ n⌋ + 1)`. -/
theorem log_pow_le (n j : ℕ) : Nat.log 2 (n ^ j) ≤ j * (Nat.log 2 n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [Nat.zero_pow hj]
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h2 : n ^ j ≤ 2 ^ ((Nat.log 2 n + 1) * j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h.le j
  refine (Nat.log_mono_right h2).trans ?_
  rw [Nat.log_pow (by norm_num), mul_comm]

end Arith21

/-! ## Cost of the integer matching algorithm -/

section IntTime

variable {X E : Type} [DecidableEq X] [DecidableEq E]

/-- **Cost of the integer matching algorithm** on a simple graph with nonnegative integer weights at
most `N ≥ 1` all of whose maximum-weight matchings have at most `r` edges: the test (`m_Γ`), the array
of the doubled weights (`4 m_Γ`), then the interleaving, `2 min(t_GMG, t_DPS) + 1`, with `t_GMG`
bounded by the count of Section 5.3 and `t_DPS` by the construction of `Γ^{×2}`, the array of its
weights (`3 (2 m_Γ + n_Γ)`) and [DPS18]. -/
theorem time_intMatch_le {gmg dps : MatchAlg ℤ} {cG cD : ℕ} (hgmg : GMG86SpecEven gmg cG)
    (hdps : DPS18Spec dps cD) {Γ : EdgeListGraph X E} (hΓ : Γ.Simple) {c : E → ℤ} {N : ℕ}
    (hN : 1 ≤ N) (hc : ∀ e ∈ Γ.es, 0 ≤ c e ∧ c e ≤ N) {r : ℕ}
    (hr : ∀ M, Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset M → M.card ≤ r) :
    (intMatch gmg dps Γ c).time ≤ Γ.nE + 4 * Γ.nE + 2 * min
      (cG * (Γ.nV + Γ.nE + 1) + (r + 1) * (cG * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)))
      (3 * Γ.nV + 2 * Γ.nE + 3 * (2 * Γ.nE + Γ.nV) + cD * ((2 * Γ.nE + Γ.nV) *
        Nat.sqrt (2 * Γ.nV) * (Nat.log 2 (2 * Γ.nV * N) + 1) + 2 * Γ.nV + (2 * Γ.nE + Γ.nV) + 1) +
        (2 * Γ.nE + Γ.nV)) + 1 := by
  have hcc : ∀ e ∈ Γ.es.toFinset, (doubleArrM Γ c).ret e = 2 * c e := fun e he => by
    rw [ret_doubleArrM_apply, if_pos (List.mem_toFinset.1 he)]
  have hg := hgmg.time_le hΓ (w := (doubleArrM Γ c).ret) (fun e _ => even_ret_doubleArrM Γ c e)
    (r := r) fun M hM => hr M (isMaxWeightMatchingOn_two_mul
      (isMaxWeightMatchingOn_congr (c' := fun e => 2 * c e) hcc hM))
  have hok : decide (∀ e ∈ Γ.es, 0 ≤ c e) = true := by
    simp only [decide_eq_true_eq]; exact fun e he => (hc e he).1
  have hN' : ∀ e ∈ Γ.double.es, 0 ≤ (doubleWArrM Γ c).ret e ∧ (doubleWArrM Γ c).ret e ≤ N := by
    intro e he
    rw [ret_doubleWArrM_apply Γ c e he]
    rcases (Γ.mem_es_double e).1 he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨x, -, rfl⟩
    · exact hc f hf
    · exact hc f hf
    · simp [doubleW]
  obtain ⟨hPd, hdt⟩ := hdps Γ.double ((doubleWArrM Γ c).ret) N (EdgeListGraph.simple_double hΓ) hN hN'
    ⟨_, EdgeListGraph.isPerfect_dbl (M := ∅) (empty_subset _) (fun _ h => absurd h (not_mem_empty _))⟩
  beta_reduce at hdt hPd
  rw [Γ.nV_double, Γ.nE_double] at hdt
  have hPc : (dps Γ.double (doubleWArrM Γ c).ret).ret.card ≤ 2 * Γ.nE + Γ.nV := by
    have := (card_le_card hPd.1.1).trans (List.toFinset_card_le _)
    rw [← Γ.nE_double]; exact this
  have hd : (dpsRoute dps Γ c).time ≤ 3 * Γ.nV + 2 * Γ.nE + 3 * (2 * Γ.nE + Γ.nV) + cD *
      ((2 * Γ.nE + Γ.nV) * Nat.sqrt (2 * Γ.nV) * (Nat.log 2 (2 * Γ.nV * N) + 1) + 2 * Γ.nV +
        (2 * Γ.nE + Γ.nV) + 1) + (2 * Γ.nE + Γ.nV) := by
    unfold dpsRoute
    simp only [time_bind, time_steps, ret_steps, time_doubleWArrM]
    omega
  unfold intMatch
  simp only [time_bind, time_steps, ret_steps, hok, if_true, TimeM.time_interleave,
    time_doubleArrM]
  have := min_le_min hg hd
  omega

end IntTime

/-! ## Theorem 20 -/

section Theorem20

variable {comps : CompAlg} {ns17 : GraphAlg Finset} {thm4_2 : Thm4_2Cost ℤ} {ns16 : MWSSAlg ℤ}
  {ns21 : GraphAlg NS21Result} {gmg dps : MatchAlg ℤ} {cc c17 c16 c21 cG cD : ℕ}

/-- The budget of the [GMG86] route on a graph with `n_Γ ≤ 3n`, `m_Γ ≤ 3n`, `r = a`. -/
def budgetG (cG n a : ℕ) : ℕ :=
  cG * (6 * n + 1) + (a + 1) * (cG * (3 * n + 3 * n * (Nat.log 2 n + 2) + 1))

/-- The budget of the scaling route on a graph with `n_Γ ≤ 3n`, `m_Γ ≤ 3n`, weights at most `N`. -/
def budgetD (cD N n : ℕ) : ℕ :=
  51 * n + cD * (9 * n * (3 * Nat.sqrt n + 2) * (Nat.log 2 (6 * n * N) + 1) + 15 * n + 1)

/-- The explicit constant of Theorem 20. -/
def C20 (cc c17 c16 c21 cG cD C4_2 : ℕ) : ℕ :=
  3 * (cc + 2) + 2 * (connConst cc c17 c16 c21 C4_2 + 56 * cG + 32 * cD + 120) + 2 * (28 * cG + 270 * cD)

/-- **Theorem 20** (`thm:global-int`), with its explicit constant: for integer weights of magnitude at
most `W ≥ 1`, the algorithm `mwssClawFree` with the integer matching algorithm `intMatch` (the
interleaving of [GMG86] on the weights `2w*` and of [DPS18] on `H̄^{×2}`) returns a maximum-weight
stable set in at most `C20 (n² + min {n α(G) ⌊log₂ n⌋, n ⌊√n⌋ (⌊log₂ (n W)⌋ + 1)} + 1)` steps. -/
theorem theorem20_explicit (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec ℤ ns21 c21) (hgmg : GMG86SpecEven gmg cG)
    (hdps : DPS18Spec dps cD)
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : AdjList G) (w : W → ℤ) (Wm : ℕ) (hWm : 1 ≤ Wm) (hw : ∀ v, |w v| ≤ Wm)
    (hcf : ClawFree G) :
    IsMWSS G w (mwssClawFree comps ns17 thm4_2 ns16 ns21 (intMatch gmg dps) G I w).ret ∧
    (mwssClawFree comps ns17 thm4_2 ns16 ns21 (intMatch gmg dps) G I w).time ≤
      C20 cc c17 c16 c21 cG cD thm4_2.C * (Fintype.card W ^ 2 +
        min (Fintype.card W * alpha G * Nat.log 2 (Fintype.card W))
          (Fintype.card W * Nat.sqrt (Fintype.card W) * (Nat.log 2 (Fintype.card W * Wm) + 1)) +
        1) := by
  refine ⟨mwssClawFree_isMWSS hcomps h17 h16 h21 (intMatch_correct hgmg hdps) G I w hcf, ?_⟩
  set n := Fintype.card W with hn_def
  set N := n * Wm + 1
  have hWb : ∑ v, |w v| ≤ ((n * Wm : ℕ) : ℤ) := by
    calc ∑ v, |w v| ≤ ∑ _v : W, (Wm : ℤ) := sum_le_sum fun v _ => hw v
      _ = _ := by simp [n]
  set Bf : ℕ → ℕ → ℕ := fun n' a => 15 * n' + 2 * min (budgetG cG n' a) (budgetD cD N n') + 1
  have hB : ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (G' : SimpleGraph W') [DecidableRel G'.Adj]
      {X E : Type} [DecidableEq X] [DecidableEq E] (Γ : EdgeListGraph X E) (c : E → ℤ),
      Γ.Simple → Γ.nV ≤ 3 * Fintype.card W' → Γ.nE ≤ 3 * Fintype.card W' →
      (∀ M, Γ.H.IsMaxWeightMatchingOn c Γ.es.toFinset M → M.card ≤ alpha G') →
      (∀ e ∈ Γ.es, 0 ≤ c e ∧ c e ≤ ((n * Wm : ℕ) : ℤ)) →
      (intMatch gmg dps Γ c).time ≤ Bf (Fintype.card W') (alpha G') := by
    intro W' _ _ G' _ X E _ _ Γ c hΓ hnV hnE hr hc
    have hc' : ∀ e ∈ Γ.es, 0 ≤ c e ∧ c e ≤ (N : ℤ) := fun e he =>
      ⟨(hc e he).1, (hc e he).2.trans (by simp [N])⟩
    have h := time_intMatch_le hgmg hdps hΓ (by simp [N]) hc' hr
    set n' := Fintype.card W'
    -- the [GMG86] route
    have hlog : Nat.log 2 Γ.nV ≤ Nat.log 2 n' + 2 :=
      (Nat.log_mono_right hnV).trans (log_three_mul_le _)
    have g1 : Γ.nE * Nat.log 2 Γ.nV ≤ 3 * n' * (Nat.log 2 n' + 2) := Nat.mul_le_mul hnE hlog
    have g2 := Nat.mul_le_mul_left (alpha G' + 1) (Nat.mul_le_mul_left cG
      (show Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1 ≤ 3 * n' + 3 * n' * (Nat.log 2 n' + 2) + 1 by omega))
    have g3 := Nat.mul_le_mul_left cG (show Γ.nV + Γ.nE + 1 ≤ 6 * n' + 1 by omega)
    have hG : cG * (Γ.nV + Γ.nE + 1) + (alpha G' + 1) * (cG * (Γ.nV + Γ.nE * Nat.log 2 Γ.nV + 1)) ≤
        budgetG cG n' (alpha G') := by unfold budgetG; omega
    -- the scaling route
    have d1 : Nat.sqrt (2 * Γ.nV) ≤ 3 * Nat.sqrt n' + 2 :=
      (Nat.sqrt_le_sqrt (show 2 * Γ.nV ≤ 6 * n' by omega)).trans (sqrt_six_mul_le n')
    have d2 : Nat.log 2 (2 * Γ.nV * N) ≤ Nat.log 2 (6 * n' * N) :=
      Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))
    have d3 : (2 * Γ.nE + Γ.nV) * Nat.sqrt (2 * Γ.nV) * (Nat.log 2 (2 * Γ.nV * N) + 1) ≤
        9 * n' * (3 * Nat.sqrt n' + 2) * (Nat.log 2 (6 * n' * N) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) d1) (by omega)
    have d4 := Nat.mul_le_mul_left cD (show (2 * Γ.nE + Γ.nV) * Nat.sqrt (2 * Γ.nV) *
        (Nat.log 2 (2 * Γ.nV * N) + 1) + 2 * Γ.nV + (2 * Γ.nE + Γ.nV) + 1 ≤
        9 * n' * (3 * Nat.sqrt n' + 2) * (Nat.log 2 (6 * n' * N) + 1) + 15 * n' + 1 by omega)
    have hD : 3 * Γ.nV + 2 * Γ.nE + 3 * (2 * Γ.nE + Γ.nV) + cD * ((2 * Γ.nE + Γ.nV) * Nat.sqrt (2 * Γ.nV) *
        (Nat.log 2 (2 * Γ.nV * N) + 1) + 2 * Γ.nV + (2 * Γ.nE + Γ.nV) + 1) +
        (2 * Γ.nE + Γ.nV) ≤ budgetD cD N n' := by unfold budgetD; omega
    have := min_le_min hG hD
    simp only [Bf]
    omega
  have ht := time_mwssClawFree_le_sum (thm4_2 := thm4_2) hcomps h17 h16 h21
    (intMatch_correct hgmg hdps) G I w hcf hWb hB
  obtain ⟨hLc, -⟩ := hcomps G I
  beta_reduce at hLc ht
  rw [← hn_def] at ht
  set L := (comps G I).ret
  set α := alpha G
  set lg := Nat.log 2 n
  set Λ := Nat.log 2 (n * Wm) + 1
  set Kc := connConst cc c17 c16 c21 thm4_2.C
  set Q := Kc + 56 * cG + 32 * cD + 120
  -- per component
  have hper : ∀ K ∈ L.toFinset, Kc * (K.D.card ^ 2 + 1) + Bf K.D.card (alpha (indG G K.D)) +
      K.D.card ≤ Q * (K.D.card ^ 2 + 1) + 2 * min (28 * cG * (n * alpha (indG G K.D) * lg))
        (270 * cD * (K.D.card * (Nat.sqrt n * Λ))) := by
    intro K hK
    set d := K.D.card
    set a := alpha (indG G K.D)
    have hd1 : 1 ≤ d := card_pos.2 (hLc.nonempty K (List.mem_toFinset.1 hK))
    have hdn : d ≤ n := card_le_univ _
    have ha : a ≤ d := by
      have := alpha_le_card (indG G K.D); rwa [Fintype.card_coe] at this
    -- the [GMG86] budget
    have bG := gmg_budget_le cG d a ha
    have hlg : Nat.log 2 d ≤ lg := Nat.log_mono_right hdn
    have hmono : d * a * Nat.log 2 d ≤ n * a * lg := Nat.mul_le_mul (Nat.mul_le_mul_right _ hdn) hlg
    have bG' : budgetG cG d a ≤ 28 * cG * (d ^ 2 + 1) + 28 * cG * (n * a * lg) := by
      have e1 : 28 * cG * (d ^ 2 + d * a * Nat.log 2 d + 1) =
          28 * cG * (d ^ 2 + 1) + 28 * cG * (d * a * Nat.log 2 d) := by ring
      have := Nat.mul_le_mul_left (28 * cG) hmono
      unfold budgetG; omega
    -- the scaling budget
    have hs1 : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.2 hd1
    have hs2 : Nat.sqrt d ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hdn
    have hL := log_dps_le (W := Wm) hd1 hdn hWm
    have b1 : 9 * d * (3 * Nat.sqrt d + 2) * (Nat.log 2 (6 * d * N) + 1) ≤
        270 * (d * (Nat.sqrt n * Λ)) := by
      calc 9 * d * (3 * Nat.sqrt d + 2) * (Nat.log 2 (6 * d * N) + 1)
          ≤ 9 * d * (5 * Nat.sqrt n) * (6 * Λ) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by simpa [N, Λ] using hL)
        _ = 270 * (d * (Nat.sqrt n * Λ)) := by ring
    have bD' : budgetD cD N d ≤ 51 * d + cD * (15 * d + 1) + 270 * cD * (d * (Nat.sqrt n * Λ)) := by
      have := Nat.mul_le_mul_left cD b1
      have e1 : cD * (9 * d * (3 * Nat.sqrt d + 2) * (Nat.log 2 (6 * d * N) + 1) + 15 * d + 1) =
          cD * (9 * d * (3 * Nat.sqrt d + 2) * (Nat.log 2 (6 * d * N) + 1)) + cD * (15 * d + 1) := by
        ring
      have e2 : cD * (270 * (d * (Nat.sqrt n * Λ))) = 270 * cD * (d * (Nat.sqrt n * Λ)) := by ring
      unfold budgetD; omega
    have hmin := (min_le_min bG' bD').trans (min_add_add_le _ _ _ _)
    have hdd : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
    have e3 : cD * (15 * d + 1) = 15 * (cD * d) + cD := by ring
    have e4 : cD * d ≤ cD * d ^ 2 := Nat.mul_le_mul_left _ hdd
    have e5 : Q * (d ^ 2 + 1) = Kc * (d ^ 2 + 1) + 56 * (cG * (d ^ 2 + 1)) + 32 * (cD * d ^ 2) +
        32 * cD + 120 * d ^ 2 + 120 := by simp only [Q]; ring
    have e6 : 28 * cG * (d ^ 2 + 1) = 28 * (cG * (d ^ 2 + 1)) := by ring
    simp only [Bf]
    omega
  have hsum := sum_le_sum hper
  have hR : ∑ K ∈ L.toFinset, (Q * (K.D.card ^ 2 + 1) + 2 * min (28 * cG * (n * alpha (indG G K.D) * lg))
      (270 * cD * (K.D.card * (Nat.sqrt n * Λ)))) = Q * ∑ K ∈ L.toFinset, (K.D.card ^ 2 + 1) +
      2 * ∑ K ∈ L.toFinset, min (28 * cG * (n * alpha (indG G K.D) * lg))
        (270 * cD * (K.D.card * (Nat.sqrt n * Λ))) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [hR] at hsum
  have hmins := sum_min_le L.toFinset (fun K => 28 * cG * (n * alpha (indG G K.D) * lg))
    (fun K => 270 * cD * (K.D.card * (Nat.sqrt n * Λ)))
  simp only at hmins
  have ea : ∑ K ∈ L.toFinset, 28 * cG * (n * alpha (indG G K.D) * lg) =
      28 * cG * ∑ K ∈ L.toFinset, n * alpha (indG G K.D) * lg := by rw [← mul_sum]
  have eb : ∑ K ∈ L.toFinset, 270 * cD * (K.D.card * (Nat.sqrt n * Λ)) =
      270 * cD * (n * (Nat.sqrt n * Λ)) := by
    rw [← mul_sum, ← sum_mul, hLc.sum_card_D]
  rw [ea, eb] at hmins
  have hal : ∑ K ∈ L.toFinset, n * alpha (indG G K.D) * lg ≤ n * α * lg := by
    rw [← sum_mul, ← mul_sum]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLc.sum_alpha_le)
  have hmin2 : min (28 * cG * ∑ K ∈ L.toFinset, n * alpha (indG G K.D) * lg)
      (270 * cD * (n * (Nat.sqrt n * Λ))) ≤ (28 * cG + 270 * cD) *
        min (n * α * lg) (n * Nat.sqrt n * Λ) := by
    refine (min_le_min (Nat.mul_le_mul_left _ hal) le_rfl).trans ?_
    rw [show n * (Nat.sqrt n * Λ) = n * Nat.sqrt n * Λ by ring]
    exact min_mul_le _ _ _ _
  have hsq : ∑ K ∈ L.toFinset, (K.D.card ^ 2 + 1) ≤ 2 * (n ^ 2 + 1) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one]
    have h1 : ∑ K ∈ L.toFinset, K.D.card ^ 2 ≤ n ^ 2 :=
      (sum_sq_le_sq_sum _ _).trans (by rw [hLc.sum_card_D])
    have h2 := hLc.card_le
    rw [← hn_def] at h2
    have h3 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hm : G.edgeFinset.card ≤ n ^ 2 := by rw [sq]; exact card_edgeFinset_le_sq G
  have hn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) _
  have q1 := Nat.mul_le_mul_left Q hsq
  have q2 := Nat.mul_le_mul_left (cc + 2) (show n + G.edgeFinset.card + 1 ≤ 3 * (n ^ 2 + 1) by omega)
  have e : C20 cc c17 c16 c21 cG cD thm4_2.C * (n ^ 2 + min (n * α * lg) (n * Nat.sqrt n * Λ) + 1) =
      3 * ((cc + 2) * (n ^ 2 + 1)) + 2 * (Q * (n ^ 2 + 1)) +
        2 * ((28 * cG + 270 * cD) * min (n * α * lg) (n * Nat.sqrt n * Λ)) +
        (3 * (cc + 2) + 2 * Q) * min (n * α * lg) (n * Nat.sqrt n * Λ) +
        2 * (28 * cG + 270 * cD) * (n ^ 2 + 1) := by
    simp only [C20, Q, Kc]; ring
  rw [e]
  have e2 : (cc + 2) * (3 * (n ^ 2 + 1)) = 3 * ((cc + 2) * (n ^ 2 + 1)) := by ring
  have e3 : Q * (2 * (n ^ 2 + 1)) = 2 * (Q * (n ^ 2 + 1)) := by ring
  omega

/-- **Theorem 20** (`thm:global-int`): there is a constant `C`, depending only on the constants of
the literature hypotheses and on the constant of Theorem 4.2, such that for every claw-free graph
with integer weights of magnitude at most `W ≥ 1` the algorithm returns a maximum-weight stable set
in at most `C (n² + min {n α(G) ⌊log₂ n⌋, n ⌊√n⌋ (⌊log₂ (n W)⌋ + 1)} + 1)` steps. -/
theorem theorem20 (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec ℤ ns21 c21) (hgmg : GMG86SpecEven gmg cG)
    (hdps : DPS18Spec dps cD) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → ℤ) (Wm : ℕ), 1 ≤ Wm → (∀ v, |w v| ≤ Wm) → ClawFree G →
      IsMWSS G w (mwssClawFree comps ns17 thm4_2 ns16 ns21 (intMatch gmg dps) G I w).ret ∧
      (mwssClawFree comps ns17 thm4_2 ns16 ns21 (intMatch gmg dps) G I w).time ≤
        C * (Fintype.card W ^ 2 +
          min (Fintype.card W * alpha G * Nat.log 2 (Fintype.card W))
            (Fintype.card W * Nat.sqrt (Fintype.card W) * (Nat.log 2 (Fintype.card W * Wm) + 1)) +
          1) :=
  ⟨C20 cc c17 c16 c21 cG cD thm4_2.C, fun G _ I w Wm hWm hw hcf =>
    theorem20_explicit hcomps h17 h16 h21 hgmg hdps G I w Wm hWm hw hcf⟩

/-- **Theorem 20, "in particular"** (`thm:global-int`): for integer weights of magnitude
polynomial in `n`, `W ≤ n^k` for a constant `k`, the algorithm runs in `O(n²)` time: at most
`C20 (2k + 4)(n² + 1)` steps (since `n ⌊√n⌋ (⌊log₂(n W)⌋ + 1) ≤ (2k + 3) n²`). -/
theorem theorem20_polynomial (hcomps : ComponentsSpec comps cc) (h17 : NS17Spec ns17 c17)
    (h16 : NS16Spec ns16 c16) (h21 : NS21Spec ℤ ns21 c21) (hgmg : GMG86SpecEven gmg cG)
    (hdps : DPS18Spec dps cD) (k : ℕ) :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (I : AdjList G) (w : W → ℤ) (Wm : ℕ), 1 ≤ Wm → Wm ≤ Fintype.card W ^ k →
      (∀ v, |w v| ≤ Wm) → ClawFree G →
      IsMWSS G w (mwssClawFree comps ns17 thm4_2 ns16 ns21 (intMatch gmg dps) G I w).ret ∧
      (mwssClawFree comps ns17 thm4_2 ns16 ns21 (intMatch gmg dps) G I w).time ≤
        C * (Fintype.card W ^ 2 + 1) := by
  refine ⟨C20 cc c17 c16 c21 cG cD thm4_2.C * (2 * k + 4), ?_⟩
  intro W _ _ G _ I w Wm hWm hWk hw hcf
  obtain ⟨h1, h2⟩ := theorem20_explicit hcomps h17 h16 h21 hgmg hdps G I w Wm hWm hw hcf
  refine ⟨h1, h2.trans ?_⟩
  set n := Fintype.card W
  set s := Nat.sqrt n
  have key : n * s * (Nat.log 2 (n * Wm) + 1) ≤ (2 * k + 3) * n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]; simp
    have hs1 : 1 ≤ s := Nat.sqrt_pos.2 hn
    have hss : s * s ≤ n := Nat.sqrt_le n
    have hL := log_add_one_le_two_sqrt n hn
    have hlog : Nat.log 2 (n * Wm) ≤ (k + 1) * (Nat.log 2 n + 1) := by
      refine (Nat.log_mono_right (show n * Wm ≤ n ^ (k + 1) from ?_)).trans (log_pow_le n (k + 1))
      rw [pow_succ']; exact Nat.mul_le_mul_left _ hWk
    have hΛ : Nat.log 2 (n * Wm) + 1 ≤ (2 * k + 3) * s := by
      have := Nat.mul_le_mul_left (k + 1) hL
      nlinarith
    calc n * s * (Nat.log 2 (n * Wm) + 1) ≤ n * s * ((2 * k + 3) * s) := Nat.mul_le_mul_left _ hΛ
      _ = (2 * k + 3) * (n * (s * s)) := by ring
      _ ≤ (2 * k + 3) * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hss)
      _ = (2 * k + 3) * n ^ 2 := by ring
  have hmin := (min_le_right (n * alpha G * Nat.log 2 n) _).trans key
  refine le_trans (Nat.mul_le_mul_left (C20 cc c17 c16 c21 cG cD thm4_2.C) ?_)
    (le_of_eq (mul_assoc _ _ _).symm)
  have e : (2 * k + 4) * (n ^ 2 + 1) = (2 * k + 3) * n ^ 2 + n ^ 2 + 2 * k + 4 := by ring
  omega

end Theorem20

end MwssClawFree
