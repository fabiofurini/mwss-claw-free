import MwssClawFree.Basic

/-!
# The cost model

The running times of the paper are stated in the usual unit-cost RAM (implicit in the paper, whose Section 2.1 assumes adjacency lists and constant-time adjacency tests): integers
of `O(log n)` bits (vertex identifiers, indices, counters) are handled by unit-cost word
operations, every real weight occupies one cell, and additions, subtractions and comparisons of
weights cost one step. For integer weights (Section 5.5) the word RAM with `O(log(n w_max))`-bit
words is used, with the same unit costs.

This file fixes that model in Lean.

* `TimeM α` is a computation that returns a value of type `α` together with the number of
  unit-cost steps it performs. Sequencing adds the steps (`TimeM.time_bind`).
* `TimeM.step a` is one unit-cost step returning `a`. **Convention**: `step` is applied only to
  an operation that the RAM performs with a constant number of instructions (one comparison,
  addition or subtraction of weights, one array read or write, one list cons, head or tail, one
  Boolean or integer operation, or a fixed combination of a few of them, such as a read of the
  local adjacency matrix: two reads of its index array and one read of a cell), and `steps k` to
  `O(k)` such operations. Every loop of an algorithm is written as an explicit recursion or fold
  in `TimeM`, so that each iteration is charged, except a few simple passes (copying or
  concatenating lists whose length is known, a union of disjoint lists) that are charged in one
  `steps k` with `k` their number of elementary operations.
* **What Lean proves and what rests on the convention.** Lean proves the value of every program
  and a bound on its number of steps. That each step is a constant number of RAM instructions is
  the convention above, checked by reading the programs; it is the only link between the step
  counts and the RAM of the paper. The explicit constants of the theorems count steps, not RAM
  instructions; the asymptotic bounds are the same in both units. Also justified in the RAM model,
  not in Lean: vertex, edge and component identifiers are array indices (a component or a boundary
  variant is relabelled to dense identifiers, a pass that is charged, through one global array of
  size `n` allocated once, `O(n)` steps not counted); a union of disjoint lists is a
  concatenation (the disjointness is proved); the primitive `TimeM.interleave` of
  `MwssClawFree.Cost.Integer` is the alternating execution of two programs with separate memory;
  the fields of the output of [NS21] are read in constant time (an assumption on the representation
  of the output: `NS21.NS21AlgSpec` bounds only its value and its time); the positions of a list
  are produced by a walk with a counter (`Cost.indexM`). The hypotheses
  on the external algorithms bound the step counts of Lean programs; they are meaningful when
  these programs are RAM algorithms, as in the cited papers.
* Arrays indexed by the vertices are functions `V → α`. Creating one costs one step per vertex
  (`Arr.init`); reading or writing one cell costs one step (`Arr.read`, `Arr.write`). This is the
  usual array of the RAM, with the vertex identifiers `0, …, n - 1` as indices (the same holds for
  arrays indexed by the edges, or by the replacement vertices and classes of Section 5, whose
  identifiers are numbered when they are created).
* `AdjList G` is the input format of the paper: the list of the vertices and, for each vertex, the
  list of its neighbours (Section 2.1: "the graph is given by adjacency lists").

Every algorithm whose running time is proved is written in `TimeM` and is proved to return
exactly the value of the corresponding function whose correctness is proved in the other modules
of the library; so the time bound is about the algorithm whose correctness is verified.
-/

namespace MwssClawFree

universe u v

/-- A computation returning a value of type `α` together with the number of unit-cost steps it
performs. -/
@[ext] structure TimeM (α : Type u) where
  /-- The returned value. -/
  ret : α
  /-- The number of unit-cost steps. -/
  time : ℕ

namespace TimeM

variable {α β γ : Type u}

/-- Sequencing: run `x`, then `f` on its value; the steps add up. -/
def bind' (x : TimeM α) (f : α → TimeM β) : TimeM β :=
  ⟨(f x.ret).ret, x.time + (f x.ret).time⟩

instance : Monad TimeM where
  pure a := ⟨a, 0⟩
  bind := bind'

@[simp] theorem ret_pure (a : α) : (pure a : TimeM α).ret = a := rfl
@[simp] theorem time_pure (a : α) : (pure a : TimeM α).time = 0 := rfl
@[simp] theorem ret_bind (x : TimeM α) (f : α → TimeM β) : (x >>= f).ret = (f x.ret).ret := rfl
@[simp] theorem time_bind (x : TimeM α) (f : α → TimeM β) :
    (x >>= f).time = x.time + (f x.ret).time := rfl
@[simp] theorem ret_map (f : α → β) (x : TimeM α) : (f <$> x).ret = f x.ret := rfl
@[simp] theorem time_map (f : α → β) (x : TimeM α) : (f <$> x).time = x.time := by
  show x.time + 0 = x.time; rfl

instance : LawfulMonad TimeM := LawfulMonad.mk'
  (id_map := fun x => by ext <;> rfl)
  (pure_bind := fun a f => by ext <;> simp)
  (bind_assoc := fun x f g => by ext <;> simp [Nat.add_assoc])

/-- One unit-cost primitive operation returning `a`. -/
def step (a : α) : TimeM α := ⟨a, 1⟩

/-- `k` unit-cost primitive operations returning `a`. -/
def steps (k : ℕ) (a : α) : TimeM α := ⟨a, k⟩

@[simp] theorem ret_step (a : α) : (step a).ret = a := rfl
@[simp] theorem time_step (a : α) : (step a).time = 1 := rfl
@[simp] theorem ret_steps (k : ℕ) (a : α) : (steps k a).ret = a := rfl
@[simp] theorem time_steps (k : ℕ) (a : α) : (steps k a).time = k := rfl

/-- The value of a monadic left fold is the pure left fold of the values. -/
theorem ret_foldlM {δ : Type v} (f : β → δ → TimeM β) (b : β) (l : List δ) :
    (l.foldlM f b).ret = l.foldl (fun b d => (f b d).ret) b := by
  induction l generalizing b with
  | nil => rfl
  | cons d l ih => simp [List.foldlM, ih]

/-- If every iteration of a monadic left fold costs at most `c`, the fold costs at most
`c · length`. -/
theorem time_foldlM_le {δ : Type v} (f : β → δ → TimeM β) (b : β) (l : List δ) (c : ℕ)
    (h : ∀ b d, d ∈ l → (f b d).time ≤ c) : (l.foldlM f b).time ≤ c * l.length := by
  induction l generalizing b with
  | nil => simp [List.foldlM]
  | cons d l ih =>
    simp only [List.foldlM, time_bind, List.length_cons]
    have h1 := h b d List.mem_cons_self
    have h2 := ih (f b d).ret fun b' d' hd' => h b' d' (List.mem_cons_of_mem _ hd')
    rw [Nat.mul_succ]; omega

end TimeM

open TimeM

/-! ## Arrays indexed by the vertices -/

namespace Arr

variable {V : Type*} {α : Type u}

/-- Create an array on the vertices of `vs`, every cell holding `a`: one write per vertex. -/
def init (vs : List V) (a : α) : TimeM (V → α) := steps vs.length fun _ => a

/-- Read one cell. -/
def read (A : V → α) (v : V) : TimeM α := step (A v)

/-- Write one cell. -/
def write [DecidableEq V] (A : V → α) (v : V) (a : α) : TimeM (V → α) :=
  step (Function.update A v a)

@[simp] theorem ret_init (vs : List V) (a : α) : (init vs a).ret = fun _ => a := rfl
@[simp] theorem time_init (vs : List V) (a : α) : (init vs a).time = vs.length := rfl
@[simp] theorem ret_read (A : V → α) (v : V) : (read A v).ret = A v := rfl
@[simp] theorem time_read (A : V → α) (v : V) : (read A v).time = 1 := rfl
@[simp] theorem ret_write [DecidableEq V] (A : V → α) (v : V) (a : α) :
    (write A v a).ret = Function.update A v a := rfl
@[simp] theorem time_write [DecidableEq V] (A : V → α) (v : V) (a : α) :
    (write A v a).time = 1 := rfl

end Arr

/-! ## The input: adjacency lists -/

/-- The input format of the paper (Section 2.1): the list `vs` of the vertices, each exactly once,
and for every vertex `v` the list `adj v` of its neighbours, each exactly once. -/
structure AdjList {V : Type*} [Fintype V] (G : SimpleGraph V) where
  /-- The vertices. -/
  vs : List V
  /-- The adjacency lists. -/
  adj : V → List V
  vs_nodup : vs.Nodup
  mem_vs : ∀ v, v ∈ vs
  adj_nodup : ∀ v, (adj v).Nodup
  mem_adj : ∀ u v, v ∈ adj u ↔ G.Adj u v

namespace AdjList

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (I : AdjList G)

/-- The adjacency list of `v` lists exactly the neighbourhood `N(v)`. -/
theorem toFinset_adj (v : V) : (I.adj v).toFinset = nbhd G v := by
  ext u; simp [nbhd, I.mem_adj]

/-- The adjacency list of `v` has `deg(v)` entries. -/
theorem length_adj (v : V) : (I.adj v).length = G.degree v := by
  rw [← List.toFinset_card_of_nodup (I.adj_nodup v), I.toFinset_adj, ← G.card_neighborFinset_eq_degree]
  congr 1; ext u; simp [nbhd]

omit [DecidableRel G.Adj] in
/-- The vertex list has `n` entries. -/
theorem length_vs : I.vs.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup I.vs_nodup]
  congr 1; ext v; simp [I.mem_vs]

/-- The adjacency lists have `2m` entries in total (handshake lemma). -/
theorem sum_length_adj : (I.vs.map fun v => (I.adj v).length).sum = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  have : (I.vs.map fun v => (I.adj v).length).sum = ∑ v ∈ I.vs.toFinset, (I.adj v).length := by
    rw [List.sum_toFinset _ I.vs_nodup]
  rw [this]
  have hu : I.vs.toFinset = Finset.univ := by ext v; simp [I.mem_vs]
  rw [hu]; exact Finset.sum_congr rfl fun v _ => I.length_adj v

end AdjList

end MwssClawFree
