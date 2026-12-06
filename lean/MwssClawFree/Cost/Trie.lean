import MwssClawFree.Cost.Model
import MwssClawFree.ComplementaryTrie

/-!
# Running time of Algorithm 1 (`ComplementaryTrie`, Proposition 10)

Cost part of Proposition 10 (`prop:trie`): excluding the sorting of lines `tr:sortZ`–`tr:sortY`
and the preparation of the adjacency tests of line `tr:adj` (both done by the caller), Algorithm 1
runs in `O((|X| + |Y|)(|Z| + 1) + e(X, Y))` time. The cost model is `MwssClawFree.Cost.Model`.

## The algorithm

`complementaryTrieM M w xs ys zs` is Algorithm 1 written in `TimeM`, on a **concrete pointer
trie** `Trie V` (`empty` = null pointer, `node L c0 c1` = a node with list `L` and child pointers
`c0`, `c1`). Its inputs are the orders `xs` (any enumeration of `X`), `ys` (`Y` sorted by
non-increasing weight), `zs` (`z_1, …, z_ℓ`), and the adjacency oracle `M : V → V → Bool` (the
local adjacency matrix of line `tr:adj`, built by the caller), each read of which costs one step.

* `insM`, `buildM` (lines `tr:strings` for `Y`, `tr:root`–`tr:lists`): `y` is inserted in the
  order of `ys`; the bits `χ_y(i)` are read from `M` while descending (this computes the string
  `χ_y` of line `tr:strings` on the fly: `ℓ` reads per `y`); at each level the child pointer is
  followed (a missing node is created) and `y` is **consed** to the list of the node. Hence the
  lists are built in reverse insertion order; `revAllM` then reverses every list once (cost: one
  step per pointer and per list entry, `O(|Y| (ℓ + 1))` by `sz_foldl_ins_le`), so that every list
  is in insertion order, i.e. the order of `ys`.
* `walkM`, `queryIfM`, `queryM`, `scanM`, `walksM` (lines `tr:R`–`tr:endwalks`): the walk of `x`
  reads `χ_x(i)` from `M`, queries the `0`-child if `χ_x(i) = 0` (the scan reads `M[x][y]` for
  each scanned `y` and stops at the first `y ≁ x`), then follows the main-path pointer or stops.
  Recorded triples are consed to the record list `𝓡`.
* `revM`, `argmaxM` (lines `tr:out`–`tr:end`): `𝓡` is reversed into the order of recording and
  scanned once (`List.argmax`, which keeps the first of equally heavy triples).

## What each step charges

One `step` (or `steps k`, `k ≤ 11`) for: one read of `M` (`readM`); following or testing one
child pointer; one cons together with the write of a node; one list cell visited by a scan or a
reversal; one iteration of the final scan of `𝓡` (`argmaxStepM`, `steps 11`: the two triple
weights are recomputed, six weight reads and four additions, plus one comparison); setting `β` to
the root at the start of a walk. Every loop (insertion levels, insertions, positions of a walk,
scans, reversals, walks, final scan) is an explicit recursion or fold in `TimeM` that charges
every iteration. The weight type `W` is used only through additions and comparisons (real RAM).

## Main results

* `ret_complementaryTrieM` : `(complementaryTrieM M w xs ys zs).ret = complementaryTrie G w xs ys zs`
  when `M` agrees with `G.Adj` on a set `U` containing `xs`, `ys`, `zs`. So the time bound is about
  the algorithm whose correctness is `prop10_trie`. The concrete trie represents the paper's trie
  exactly (`get_builtTrie`: same nodes, lists `CTrie.nodeList` in the order of `ys`), and the
  concrete walks perform exactly the walks `trieWalk` (`ret_walkM`).
* `time_complementaryTrieM` : the time is at most
  `17 ((|xs| + |ys|)(|zs| + 1) + e(X, Y) + 1)`, where
  `e(X, Y) = (xs.flatMap fun x => ys.filter fun y => G.Adj x y).length`.
* `time_complementaryTrieM_linear` : under `(|xs| + |ys| + |zs|)² ≤ K (m + 1)` and
  `e(X, Y) ≤ m`, the time is at most `17 (2K + 1)(m + 1)`.

## The amortization of the skips

`time_walkM_le` bounds the walk of `x` from a node `β` by `5` steps per position plus the
potential `|{y in the list of β : y ∼ x}|`. A query at `β` scans the list of the `0`-child
`β0` and skips only neighbours of `x`, and the walk continues into the `1`-child `β1`; the lists of
`β0` and `β1` are disjoint and contained in the list of `β` (`nodeList_children_le`), so the
potential pays for the skips. At the root the potential is the number of neighbours of `x` in
`ys`, and the sum over `x ∈ xs` is `e(X, Y)`. This is the paper's argument "the subtrees queried
at different positions are pairwise disjoint", whose global form is `queryList_disjoint`.
-/

namespace MwssClawFree

open TimeM

/-! ## The concrete trie -/

/-- A concrete binary trie with pointers. `empty` is the null pointer (no node); `node L c0 c1`
is a node whose list is `L` and whose `0`-child and `1`-child are `c0` and `c1` (`empty` if the
child does not exist). Following a child pointer, testing a pointer for `empty`, reading the
list of a node and consing to it are `O(1)` operations. -/
inductive Trie (V : Type*) where
  | empty : Trie V
  | node (L : List V) (c0 c1 : Trie V) : Trie V

namespace Trie

variable {V : Type*}

/-- The list stored at a node (empty for the null pointer). -/
def list : Trie V → List V
  | empty => []
  | node L _ _ => L

/-- The `b`-child pointer of a node (`empty` for the null pointer). -/
def child : Trie V → Bool → Trie V
  | empty, _ => empty
  | node _ c0 _, false => c0
  | node _ _ c1, true => c1

/-- The trie with only the root, with an empty list (line `tr:root`). -/
def root : Trie V := node [] empty empty

/-- The abstract trie represented by a concrete trie: `get t β = some L` iff following the bits
of `β` from the root of `t` leads to a node with list `L`. -/
def get : Trie V → List Bool → Option (List V)
  | empty, _ => none
  | node L _ _, [] => some L
  | node _ c0 _, false :: γ => get c0 γ
  | node _ _ c1, true :: γ => get c1 γ

/-- The subtrie reached by following the bits of `β` (`empty` if `β` is not a node). -/
def sub : Trie V → List Bool → Trie V
  | t, [] => t
  | t, b :: β => sub (t.child b) β

@[simp] theorem get_empty (γ : List Bool) : get (empty : Trie V) γ = none := by
  cases γ with
  | nil => rfl
  | cons b γ => cases b <;> rfl

@[simp] theorem get_node_nil (L : List V) (c0 c1 : Trie V) : get (node L c0 c1) [] = some L := rfl

theorem get_cons (t : Trie V) (b : Bool) (γ : List Bool) : get t (b :: γ) = get (t.child b) γ := by
  cases t with
  | empty => simp [child]
  | node L c0 c1 => cases b <;> rfl

theorem get_append (t : Trie V) (β γ : List Bool) : get t (β ++ γ) = get (sub t β) γ := by
  induction β generalizing t with
  | nil => rfl
  | cons b β ih => rw [List.cons_append, get_cons, ih]; rfl

theorem sub_append_singleton (t : Trie V) (β : List Bool) (b : Bool) :
    sub t (β ++ [b]) = (sub t β).child b := by
  induction β generalizing t with
  | nil => rfl
  | cons a β ih => exact ih _

theorem get_nil (t : Trie V) : get t [] = match t with | empty => none | node L _ _ => some L := by
  cases t <;> rfl

/-- Insertion of `y` with string `s` (one iteration of the loop of line `tr:insert`): create the
missing nodes on the path of `s` and cons `y` to the list of every node of the path. Lists are
kept in **reverse** insertion order during the construction (consing is `O(1)`); they are reversed
once at the end by `revAll`. -/
def ins (y : V) : Trie V → List Bool → Trie V
  | t, [] => node (y :: t.list) (t.child false) (t.child true)
  | t, false :: s => node (y :: t.list) (ins y (t.child false) s) (t.child true)
  | t, true :: s => node (y :: t.list) (t.child false) (ins y (t.child true) s)

/-- Reverse the list of every node. -/
def revAll : Trie V → Trie V
  | empty => empty
  | node L c0 c1 => node L.reverse (revAll c0) (revAll c1)

/-- The size of a concrete trie: the number of pointers (nodes and null pointers) plus the total
length of the lists. It is the cost of `revAllM`. -/
def sz : Trie V → ℕ
  | empty => 1
  | node L c0 c1 => L.length + sz c0 + sz c1 + 1

theorem get_ins (y : V) (t : Trie V) (s γ : List Bool) :
    get (ins y t s) γ = if γ <+: s then some (y :: (get t γ).getD []) else get t γ := by
  induction s generalizing t γ with
  | nil =>
    cases γ with
    | nil => cases t <;> simp [ins, list]
    | cons b γ =>
      have : ¬ (b :: γ) <+: ([] : List Bool) := by simp
      rw [if_neg this, ins, get_cons, get_cons]
      cases t <;> cases b <;> rfl
  | cons a s ih =>
    cases γ with
    | nil => cases t <;> cases a <;> simp [ins, list]
    | cons b γ =>
      have hp : (b :: γ) <+: (a :: s) ↔ b = a ∧ γ <+: s := List.cons_prefix_cons
      rw [get_cons, get_cons]
      by_cases hba : b = a
      · subst hba
        have hc : (ins y t (b :: s)).child b = ins y (t.child b) s := by cases b <;> rfl
        rw [hc, ih]
        simp [hp]
      · have hc : (ins y t (a :: s)).child b = t.child b := by
          cases a <;> cases b <;> first | exact absurd rfl hba | rfl
        rw [hc, if_neg (by rw [hp]; exact fun h => hba h.1)]

theorem get_revAll (t : Trie V) (γ : List Bool) : get (revAll t) γ = (get t γ).map List.reverse := by
  induction t generalizing γ with
  | empty => simp [revAll]
  | node L c0 c1 ih0 ih1 =>
    cases γ with
    | nil => rfl
    | cons b γ => cases b <;> simp [revAll, get, ih0, ih1]

theorem sz_ins_le (y : V) (t : Trie V) (s : List Bool) : sz (ins y t s) ≤ sz t + 3 * (s.length + 1) := by
  induction s generalizing t with
  | nil => cases t <;> simp [ins, sz, list, child]; omega
  | cons a s ih =>
    cases t with
    | empty =>
      have := ih empty
      cases a <;> (simp only [ins, sz, list, child, List.length_cons, List.length_nil] at *; omega)
    | node L c0 c1 =>
      cases a
      · have := ih c0; simp only [ins, sz, list, child, List.length_cons] at *; omega
      · have := ih c1; simp only [ins, sz, list, child, List.length_cons] at *; omega

end Trie

/-! ## Construction of the trie (lines `tr:strings`, `tr:root`–`tr:lists`) -/

section Build

universe u

variable {V : Type u}

/-- One read of the adjacency oracle `M` (the local adjacency matrix of line `tr:adj`): one step.
The bit is wrapped in `ULift` only so that it lives in the universe of `V` (the bind of `TimeM`
is within one universe). -/
def readM (M : V → V → Bool) (u v : V) : TimeM (ULift.{u} Bool) := step ⟨M u v⟩

@[simp] theorem ret_readM (M : V → V → Bool) (a b : V) : (readM M a b).ret = ⟨M a b⟩ := rfl
@[simp] theorem time_readM (M : V → V → Bool) (a b : V) : (readM M a b).time = 1 := rfl

/-- One iteration of the loop of line `tr:insert` (lines `tr:strings`, `tr:insert`–`tr:lists` for
one vertex `y`): insert `y` from the root to a leaf, along its adjacency string
`χ_y = (M[y][z_1], …, M[y][z_ℓ])`. At each level `i`: read the bit `χ_y(i)` from the matrix
(line `tr:strings`), follow the corresponding child pointer (`empty` if the node is missing, which
creates it), recurse, then cons `y` to the list of the node and write the node back. The list of
a node is kept in reverse insertion order. -/
def insM (M : V → V → Bool) (y : V) : Trie V → List V → TimeM (Trie V)
  | t, [] => steps 2 (.node (y :: t.list) (t.child false) (t.child true))   -- cons `y`, write
  | t, z :: zs => do
    let b ← readM M y z                -- the bit `χ_y(i)`, `z = z_i` (tr:strings)
    let c ← step (t.child b.down)      -- follow the `χ_y(i)`-pointer
    let c' ← insM M y c zs
    steps 2 (if b.down then .node (y :: t.list) (t.child false) c'      -- cons `y`, write
      else .node (y :: t.list) c' (t.child true))

@[simp] theorem time_insM (M : V → V → Bool) (y : V) (t : Trie V) (zs : List V) :
    (insM M y t zs).time = 4 * zs.length + 2 := by
  induction zs generalizing t with
  | nil => rfl
  | cons z zs ih => simp [insM, ih]; ring

@[simp] theorem ret_insM (M : V → V → Bool) (y : V) (t : Trie V) (zs : List V) :
    (insM M y t zs).ret = Trie.ins y t (zs.map fun z => M y z) := by
  induction zs generalizing t with
  | nil => rfl
  | cons z zs ih => cases h : M y z <;> simp [insM, ih, Trie.ins, h]

/-- Lines `tr:strings` (for the vertices of `Y`) and `tr:root`–`tr:lists`: start from the root
(line `tr:root`) and, for every `y` in the order of `ys` (line `tr:insert`), insert `y` along
`χ_y` (`insM`). The lists are in reverse insertion order (see `revAllM`). -/
def buildM (M : V → V → Bool) (ys zs : List V) : TimeM (Trie V) :=
  ys.foldlM (fun t y => insM M y t zs) Trie.root

theorem time_buildM (M : V → V → Bool) (ys zs : List V) :
    (buildM M ys zs).time ≤ (4 * zs.length + 2) * ys.length := by
  unfold buildM
  refine (time_foldlM_le _ _ _ _ fun t y _ => ?_)
  simp

theorem ret_buildM (M : V → V → Bool) (ys zs : List V) :
    (buildM M ys zs).ret = ys.foldl (fun t y => Trie.ins y t (zs.map fun z => M y z)) Trie.root := by
  unfold buildM; rw [ret_foldlM]; simp

/-- Reverse the list `l` onto `acc`, one cons per element. -/
def revM {α : Type*} : List α → List α → TimeM (List α)
  | [], acc => pure acc
  | a :: l, acc => do let acc' ← step (a :: acc); revM l acc'

@[simp] theorem time_revM {α : Type*} (l acc : List α) : (revM l acc).time = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp [revM, ih]; omega

@[simp] theorem ret_revM {α : Type*} (l acc : List α) : (revM l acc).ret = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp [revM, ih]

/-- After line `tr:lists`: reverse the list of every node, so that every list is in insertion
order, that is, in the order of `ys` (one visit per pointer and one cons per list entry). -/
def revAllM : Trie V → TimeM (Trie V)
  | .empty => step .empty
  | .node L c0 c1 => do
    let L' ← revM L []
    let c0' ← revAllM c0
    let c1' ← revAllM c1
    step (.node L' c0' c1')

@[simp] theorem time_revAllM (t : Trie V) : (revAllM t).time = t.sz := by
  induction t with
  | empty => rfl
  | node L c0 c1 ih0 ih1 => simp [revAllM, ih0, ih1, Trie.sz]; omega

@[simp] theorem ret_revAllM (t : Trie V) : (revAllM t).ret = t.revAll := by
  induction t with
  | empty => rfl
  | node L c0 c1 ih0 ih1 => simp [revAllM, ih0, ih1, Trie.revAll]

/-- The size of the trie built by `buildM`: `O(|Y| (ℓ + 1))` nodes and list entries. -/
theorem sz_foldl_ins_le (str : V → List Bool) (n : ℕ) (hn : ∀ y, (str y).length = n) (ys : List V)
    (t : Trie V) :
    (ys.foldl (fun t y => Trie.ins y t (str y)) t).sz ≤ t.sz + 3 * (n + 1) * ys.length := by
  induction ys generalizing t with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    have h1 := ih (Trie.ins y t (str y))
    have h2 := Trie.sz_ins_le y t (str y)
    rw [hn] at h2
    simp only [List.length_cons]
    nlinarith

/-- The concrete trie (with lists in reverse order) represents the abstract trie `CTrie.build`
with every list reversed. -/
theorem get_foldl_ins (str : V → List Bool) (ys : List V) (t : Trie V) (T : CTrie V)
    (h : ∀ γ, t.get γ = (T γ).map List.reverse) (γ : List Bool) :
    (ys.foldl (fun t y => Trie.ins y t (str y)) t).get γ =
      (ys.foldl (fun T y => T.insert y (str y)) T γ).map List.reverse := by
  induction ys generalizing t T with
  | nil => exact h γ
  | cons y ys ih =>
    simp only [List.foldl_cons]
    refine ih _ _ fun γ => ?_
    rw [Trie.get_ins, CTrie.insert_apply, h]
    split_ifs
    · cases T γ <;> simp
    · rfl

end Build

/-! ## Correctness of the concrete trie -/

section TrieCorrect

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableRel G.Adj]

theorem get_root (γ : List Bool) : (Trie.root : Trie V).get γ = (CTrie.root γ).map List.reverse := by
  cases γ with
  | nil => rfl
  | cons b γ => cases b <;> simp [Trie.root, Trie.get, CTrie.root]

/-- **The concrete trie represents the trie of Algorithm 1**: after `buildM` (lines
`tr:strings`, `tr:root`–`tr:lists`) and `revAllM`, the concrete trie has exactly the nodes and the
lists of `CTrie.build (adjString G zs) ys` (the root and the prefixes of the strings `χ_y`, with
the list `CTrie.nodeList` in the order of `ys`; see `CTrie.build_apply`). -/
theorem get_builtTrie {M : V → V → Bool} {U : Set V}
    (hM : ∀ u ∈ U, ∀ v ∈ U, M u v = decide (G.Adj u v)) {ys zs : List V}
    (hys : ∀ v ∈ ys, v ∈ U) (hzs : ∀ v ∈ zs, v ∈ U) :
    ((buildM M ys zs).ret.revAll).get = CTrie.build (adjString G zs) ys := by
  funext γ
  have hf : ys.foldl (fun t y => Trie.ins y t (zs.map fun z => M y z)) Trie.root =
      ys.foldl (fun t y => Trie.ins y t (adjString G zs y)) Trie.root := by
    refine List.foldl_ext _ _ _ fun t y hy => ?_
    congr 1
    exact List.map_congr_left fun z hz => hM y (hys y hy) z (hzs z hz)
  rw [Trie.get_revAll, ret_buildM, hf, get_foldl_ins (adjString G zs) ys Trie.root CTrie.root get_root]
  simp [CTrie.build]

end TrieCorrect

/-! ## The walks (lines `tr:R`–`tr:endwalks`) -/

section Walk

universe u

variable {V : Type u}

/-- Line `tr:scan`: scan the list `L` in order, skipping the vertices adjacent to `x` (one read of
`M` per scanned vertex); return the first vertex non-adjacent to `x`, if any. -/
def scanM (M : V → V → Bool) (x : V) : List V → TimeM (Option V)
  | [] => step none                       -- end of the list
  | y :: L => do
    let b ← readM M x y                   -- is `y` adjacent to `x`?
    if b.down then scanM M x L            -- skip `y`
    else step (some y)                    -- the scan stops at `ŷ = y`

theorem ret_scanM (M : V → V → Bool) (x : V) (L : List V) :
    (scanM M x L).ret = L.find? fun y => !M x y := by
  induction L with
  | nil => rfl
  | cons y L ih => cases h : M x y <;> simp [scanM, h, ih]

/-- The cost of a scan: one step per skipped vertex (each adjacent to `x`), plus two. -/
theorem time_scanM_le (M : V → V → Bool) (x : V) (L : List V) :
    (scanM M x L).time ≤ (L.filter fun y => M x y).length + 2 := by
  induction L with
  | nil => simp [scanM]
  | cons y L ih => cases h : M x y <;> simp [scanM, h, List.filter_cons]; omega

/-- Lines `tr:query`–`tr:record` (when `χ_x(i) = 0`): if the `0`-child `ν` of the current node
exists, scan its list (line `tr:scan`) and, if a vertex `ŷ` non-adjacent to `x` is reached, record
the triple `(x, ŷ, z_i)` by consing it to the record list `R` (line `tr:record`). -/
def queryM (M : V → V → Bool) (x z : V) (ν : Trie V) (R : List (V × V × V)) :
    TimeM (List (V × V × V)) :=
  match ν with
  | .empty => step R                      -- the current node has no `0`-child
  | .node L _ _ => do
    let o ← scanM M x L                   -- tr:scan
    match o with
    | none => step R                      -- no vertex reached
    | some yh => step ((x, yh, z) :: R)   -- record `{x, ŷ, z_i}` (tr:record)

/-- Line `tr:query`: if `χ_x(i) = b` is `0`, query the `0`-child of the current node `u`
(`queryM`); otherwise do nothing. -/
def queryIfM (M : V → V → Bool) (x z : V) (b : Bool) (u : Trie V) (R : List (V × V × V)) :
    TimeM (List (V × V × V)) :=
  if b then pure R else queryM M x z (u.child false) R

/-- The walk of `x` (lines `tr:start`–`tr:stop`), at the current node `u` (the walk starts at the
root, line `tr:start`), over the remaining vertices `z_i, z_{i+1}, …` of `Z` (the loop of line
`tr:pos`), consing the recorded triples to `R`. At each position: read `χ_x(i)` from the matrix;
if it is `0`, query the `0`-child (lines `tr:query`–`tr:record`); then follow the pointer to the
main-path child (the child with bit `≠ χ_x(i)`, line `tr:test`), and move to it (line `tr:move`)
or stop if it is `empty` (line `tr:stop`). -/
def walkM (M : V → V → Bool) (x : V) : Trie V → List V → List (V × V × V) →
    TimeM (List (V × V × V))
  | _, [], R => pure R
  | u, z :: rest, R => do
    let b ← readM M x z                                          -- `χ_x(i)` (tr:query)
    let R' ← queryIfM M x z b.down u R                           -- tr:query–tr:record
    let c ← step (u.child (!b.down))                             -- main-path child (tr:test)
    match c with
    | .empty => pure R'                                          -- stop (tr:stop)
    | .node L c0 c1 => walkM M x (.node L c0 c1) rest R'         -- move (tr:move)

/-- Lines `tr:R`–`tr:endwalks`: `𝓡 ← ∅` (line `tr:R`), then the walk of every `x ∈ X` (line
`tr:walk`), in the order of `xs`, from the root `t`. The record list is built by consing, so it
is returned in reverse order of recording. -/
def walksM (M : V → V → Bool) (xs zs : List V) (t : Trie V) : TimeM (List (V × V × V)) :=
  xs.foldlM (fun R x => do
    let β ← step t              -- `β ←` the root (tr:start)
    walkM M x β zs R) []

end Walk

/-! ### The concrete walks compute the walks of `trieWalk` -/

section WalkCorrect

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Trie.get_append_singleton (t : Trie V) (β : List Bool) (b : Bool) :
    t.get (β ++ [b]) = ((t.sub β).child b).get [] := by
  rw [Trie.get_append, Trie.get_cons]

theorem find?_congr' {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp),
      find?_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- One query of the concrete walk (lines `tr:query`–`tr:record`) records what `trieQuery`
records. -/
theorem ret_query (M : V → V → Bool) (x z : V) (t0 : Trie V)
    (hT : ∀ γ L, t0.get γ = some L → ∀ y ∈ L, M x y = decide (G.Adj x y))
    (hxz : M x z = decide (G.Adj x z)) (i : ℕ) (β : List Bool) (R : List (V × V × V)) :
    (queryIfM M x z (M x z) (t0.sub β) R).ret =
      ((trieQuery G t0.get x i β z).map fun r => (x, r.2.1, r.2.2)).reverse ++ R := by
  rw [hxz, queryIfM]
  by_cases hadj : G.Adj x z
  · simp [hadj, trieQuery]
  · simp only [hadj, decide_false, Bool.false_eq_true, if_false, trieQuery, if_true,
      Trie.get_append_singleton]
    cases hν : (t0.sub β).child false with
    | empty => simp [queryM]
    | node L c0 c1 =>
      have hL : t0.get (β ++ [false]) = some L := by
        rw [Trie.get_append_singleton, hν]; rfl
      have hf : L.find? (fun y => !M x y) = L.find? (fun y => !decide (G.Adj x y)) :=
        find?_congr' fun y hy => by rw [hT _ L hL y hy]
      simp only [queryM, ret_bind, ret_scanM, hf, Trie.get_node_nil]
      cases L.find? (fun y => !decide (G.Adj x y)) <;> simp

/-- **The concrete walk of `x` performs the walk of Algorithm 1**: started at the node `β` (the
subtrie `t0.sub β`) over the remaining vertices of `Z`, it conses to `R` the triples `(x, ŷ, z_i)`
of the entries `(i, ŷ, z_i)` recorded by `trieWalk` on the abstract trie `t0.get`, in reverse
order. -/
theorem ret_walkM (M : V → V → Bool) (x : V) (t0 : Trie V)
    (hT : ∀ γ L, t0.get γ = some L → ∀ y ∈ L, M x y = decide (G.Adj x y)) (rest : List V)
    (hrest : ∀ z ∈ rest, M x z = decide (G.Adj x z)) (i : ℕ) (β : List Bool)
    (R : List (V × V × V)) :
    (walkM M x (t0.sub β) rest R).ret =
      ((trieWalk G t0.get x i β rest).map fun r => (x, r.2.1, r.2.2)).reverse ++ R := by
  induction rest generalizing i β R with
  | nil => simp [walkM, trieWalk]
  | cons z rest ih =>
    have hxz := hrest z (by simp)
    have hrest' : ∀ z ∈ rest, M x z = decide (G.Adj x z) :=
      fun z' hz' => hrest z' (List.mem_cons_of_mem _ hz')
    have hq := ret_query M x z t0 hT hxz i β R
    simp only [walkM, trieWalk, ret_bind, ret_readM, ret_step] at hq ⊢
    rw [List.map_append, List.reverse_append, List.append_assoc, ← hq, ← hxz,
      Trie.get_append_singleton]
    cases hc : (t0.sub β).child (!M x z) with
    | empty => simp
    | node L c0 c1 =>
      have hsub : t0.sub (β ++ [!M x z]) = .node L c0 c1 := by
        rw [Trie.sub_append_singleton, hc]
      simp only [Trie.get_node_nil]
      rw [← hsub, ih hrest' (i + 1)]

end WalkCorrect

/-! ### The cost of the walks: amortization of the skips -/

section WalkTime

universe u

variable {V : Type u}

/-- If two Boolean predicates `p`, `q` are disjoint and both imply `r`, the elements of a list
satisfying `p` and those satisfying `q` are together at most those satisfying `r`. -/
theorem filter_length_add_le {α : Type*} (l : List α) (p q r : α → Bool)
    (hp : ∀ a, p a = true → r a = true) (hq : ∀ a, q a = true → r a = true)
    (hpq : ∀ a, p a = true → q a = true → False) :
    (l.filter p).length + (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hpa : p a = true
    · have hra := hp a hpa
      have hqa : q a = false := by
        cases h : q a
        · rfl
        · exact absurd (hpq a hpa h) id
      simp [List.filter_cons, hpa, hqa, hra]; omega
    · by_cases hqa : q a = true
      · have hra := hq a hqa
        simp [List.filter_cons, hpa, hqa, hra]; omega
      · simp only [Bool.not_eq_true] at hpa hqa
        simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, if_false]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- **Disjointness of sibling subtrees**: the strings through the `0`-child of a node `β` and
those through its `1`-child are disjoint sets, both contained in the strings through `β`.
Hence, for every predicate `f` (below: adjacency to `x`), the vertices of the lists of the two
children satisfying `f` are together at most the vertices of the list of `β` satisfying `f`. -/
theorem nodeList_children_le (str : V → List Bool) (ys : List V) (β : List Bool) (f : V → Bool) :
    ((CTrie.nodeList str ys (β ++ [false])).filter f).length +
        ((CTrie.nodeList str ys (β ++ [true])).filter f).length ≤
      ((CTrie.nodeList str ys β).filter f).length := by
  simp only [CTrie.nodeList, List.filter_filter]
  have hsub : ∀ (b : Bool) (s : List Bool), (β ++ [b]) <+: s → β <+: s :=
    fun b s h => (List.prefix_append β [b]).trans h
  apply filter_length_add_le
  · intro a h
    simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h ⊢
    exact ⟨h.1, hsub _ _ h.2⟩
  · intro a h
    simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h ⊢
    exact ⟨h.1, hsub _ _ h.2⟩
  · intro a h0 h1
    simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h0 h1
    have h := List.prefix_of_prefix_length_le h0.2 h1.2 (by simp)
    have := h.eq_of_length (by simp)
    simp at this

theorem nodeList_child_le (str : V → List Bool) (ys : List V) (β : List Bool) (b : Bool)
    (f : V → Bool) :
    ((CTrie.nodeList str ys (β ++ [b])).filter f).length ≤
      ((CTrie.nodeList str ys β).filter f).length := by
  have := nodeList_children_le str ys β f
  cases b <;> omega

theorem nodeList_nil (str : V → List Bool) (ys : List V) : CTrie.nodeList str ys [] = ys := by
  simp [CTrie.nodeList]

/-- The cost of a query at the node `β` (lines `tr:query`–`tr:record`): at most three steps plus
one step per skipped vertex, and the skipped vertices are vertices of the list of the `0`-child
`β ++ [0]` adjacent to `x`. -/
theorem time_queryM_le (M : V → V → Bool) (x z : V) (str : V → List Bool) (ys : List V)
    (t0 : Trie V) (hT : ∀ γ L, t0.get γ = some L → L = CTrie.nodeList str ys γ) (β : List Bool)
    (R : List (V × V × V)) :
    (queryM M x z ((t0.sub β).child false) R).time ≤
      ((CTrie.nodeList str ys (β ++ [false])).filter fun y => M x y).length + 3 := by
  cases hν : (t0.sub β).child false with
  | empty => simp [queryM]
  | node L c0 c1 =>
    have hL : L = CTrie.nodeList str ys (β ++ [false]) :=
      hT _ L (by rw [Trie.get_append_singleton, hν]; rfl)
    have hs := time_scanM_le M x L
    subst hL
    simp only [queryM, time_bind]
    split <;> simp <;> omega

/-- **Amortized cost of a walk.** Let `t0` be a concrete trie whose lists are those of the
abstract trie of the strings `str y`, `y ∈ ys` (`hT`). The walk of `x` started at the node `β`
over `rest` costs at most `5` steps per position plus the number of vertices of the list of `β`
adjacent to `x`. The second term is a potential: a query at `β` (when `χ_x(i) = 0`) scans the
list of the `0`-child `β ++ [0]` and skips only vertices adjacent to `x`, while the walk continues
into the `1`-child `β ++ [1]`, whose list is disjoint from that of the `0`-child
(`nodeList_children_le`); so every vertex adjacent to `x` is skipped at most once. -/
theorem time_walkM_le (M : V → V → Bool) (x : V) (str : V → List Bool) (ys : List V)
    (t0 : Trie V) (hT : ∀ γ L, t0.get γ = some L → L = CTrie.nodeList str ys γ)
    (rest : List V) (β : List Bool) (R : List (V × V × V)) :
    (walkM M x (t0.sub β) rest R).time ≤
      5 * rest.length + ((CTrie.nodeList str ys β).filter fun y => M x y).length := by
  induction rest generalizing β R with
  | nil => simp [walkM]
  | cons z rest ih =>
    have hch := nodeList_children_le str ys β (fun y => M x y)
    simp only [walkM, time_bind, time_readM, ret_readM, time_step, ret_step, List.length_cons]
    cases hb : M x z with
    | true =>
      simp only [queryIfM, if_true, time_pure, ret_pure, Bool.not_true]
      cases hc : (t0.sub β).child false with
      | empty => simp; omega
      | node L c0 c1 =>
        have hsub : t0.sub (β ++ [false]) = .node L c0 c1 := by
          rw [Trie.sub_append_singleton, hc]
        have := ih (β ++ [false]) R
        rw [hsub] at this
        simp only
        omega
    | false =>
      have hq := time_queryM_le M x z str ys t0 hT β R
      simp only [queryIfM, Bool.false_eq_true, if_false, Bool.not_false]
      cases hc : (t0.sub β).child true with
      | empty => simp; omega
      | node L c0 c1 =>
        have hsub : t0.sub (β ++ [true]) = .node L c0 c1 := by
          rw [Trie.sub_append_singleton, hc]
        have := ih (β ++ [true]) (queryM M x z ((t0.sub β).child false) R).ret
        rw [hsub] at this
        simp only
        omega

/-- At most one record per position: the walk conses at most `|rest|` triples to `R`. -/
theorem length_walkM_le (M : V → V → Bool) (x : V) (u : Trie V) (rest : List V)
    (R : List (V × V × V)) : (walkM M x u rest R).ret.length ≤ R.length + rest.length := by
  induction rest generalizing u R with
  | nil => simp [walkM]
  | cons z rest ih =>
    have hq : ∀ b, (queryIfM M x z b u R).ret.length ≤ R.length + 1 := by
      intro b
      unfold queryIfM
      split
      · simp
      · unfold queryM
        split
        · simp
        · simp only [ret_bind]; split <;> simp
    simp only [walkM, ret_bind, ret_readM, ret_step, List.length_cons]
    split
    · have := hq (M x z); simp only [ret_pure]; omega
    · rename_i L c0 c1 _
      have := hq (M x z); have := ih (.node L c0 c1) (queryIfM M x z (M x z) u R).ret; omega

/-- **The disjointness argument of the paper** (proof of Proposition 10, running time), stated on
the abstract trie: for a fixed `x`, if `χ_x(i) = 0`, then the list queried at position `i` (the
list of the `0`-child of `π_i`) and the list queried at any later position `j > i` (contained in
the subtree of the `1`-child `π_{i+1}` of `π_i`) have no common vertex. Hence every vertex of `Y`
is scanned by at most one query of the walk of `x`. (The cost bound `time_walkM_le` uses the
equivalent local form `nodeList_children_le`, as a potential.) -/
theorem queryList_disjoint {G : SimpleGraph V} [DecidableRel G.Adj] {zs ys : List V} {x y : V}
    {i j : ℕ} (hij : i < j) (hi : i < zs.length) (hx : ¬G.Adj x zs[i])
    (hyi : y ∈ queryList G zs ys x i) (hyj : y ∈ queryList G zs ys x j) : False := by
  simp only [queryList, CTrie.nodeList, List.mem_filter, List.isPrefixOf_iff_prefix] at hyi hyj
  have hlen1 : (mainPath G zs x i ++ [false]).length = i + 1 := by simp [mainPath]; omega
  have hlen2 : (mainPath G zs x j ++ [false]).length = min j zs.length + 1 := by simp [mainPath]
  have h := List.prefix_of_prefix_length_le hyi.2 hyj.2 (by rw [hlen1, hlen2]; omega)
  rw [List.prefix_iff_eq_take, hlen1] at h
  have ht : (mainPath G zs x j ++ [false]).take (i + 1) = mainPath G zs x (i + 1) := by
    rw [List.take_append_of_le_length (by simp [mainPath]; omega)]
    simp only [mainPath, ← List.map_take, List.take_take]
    congr 2
    omega
  rw [ht, mainPath_succ x hi] at h
  simp [hx] at h

end WalkTime

/-! ## Algorithm 1 in `TimeM` -/

section Main

universe u v

variable {V : Type u} {W : Type v} [AddCommGroup W] [LinearOrder W]

/-- One iteration of the scan of `𝓡` of line `tr:best`: compare the weight of the new triple `t`
with that of the best triple so far, keeping the earlier one in case of ties (as `List.argmax`).
The weights are recomputed, not stored: `tripleWt` of each of the two triples costs three weight
reads and two additions, and the comparison one more step, `11` steps in all. -/
def argmaxStepM (w : V → W) (o : Option (V × V × V)) (t : V × V × V) :
    TimeM (Option (V × V × V)) :=
  match o with
  | none => step (some t)
  | some c => steps 11 (if tripleWt w c < tripleWt w t then some t else some c)

/-- Lines `tr:out`–`tr:end`: report that no triple exists if `𝓡 = ∅` (the result `none`), and
otherwise return a triple of maximum weight in `𝓡`, by one scan of the list `𝓡`. -/
def argmaxM (w : V → W) (l : List (V × V × V)) : TimeM (Option (V × V × V)) :=
  l.foldlM (argmaxStepM w) none

theorem ret_argmaxM (w : V → W) (l : List (V × V × V)) :
    (argmaxM w l).ret = l.argmax (tripleWt w) := by
  rw [argmaxM, ret_foldlM, List.argmax]
  congr 1
  funext o t
  cases o <;> rfl

theorem time_argmaxM_le (w : V → W) (l : List (V × V × V)) :
    (argmaxM w l).time ≤ 11 * l.length := by
  refine time_foldlM_le _ _ _ _ fun o t _ => ?_
  cases o <;> simp [argmaxStepM]

/-- **Algorithm 1** (`alg:trie`) in `TimeM`, excluding the sorting of lines `tr:sortZ`–`tr:sortY`
(the lists `ys`, `zs` are inputs, sorted by the caller) and the preparation of the adjacency tests
of line `tr:adj` (the matrix `M` is an input):
* lines `tr:strings` (for `Y`) and `tr:root`–`tr:lists`: `buildM`, then `revAllM` puts every
  node list in insertion order;
* lines `tr:R`–`tr:endwalks`: `walksM` (the strings `χ_x` are read from `M` during the walks);
* lines `tr:out`–`tr:end`: `revM` puts `𝓡` in the order of recording, and `argmaxM` scans it. -/
def complementaryTrieM (M : V → V → Bool) (w : V → W) (xs ys zs : List V) :
    TimeM (Option (V × V × V)) := do
  let t ← buildM M ys zs          -- lines tr:strings (for Y), tr:root–tr:lists
  let t ← revAllM t               -- every node list in insertion order
  let rs ← walksM M xs zs t       -- lines tr:R–tr:endwalks
  let rs ← revM rs []             -- 𝓡 in the order of recording
  argmaxM w rs                    -- lines tr:out–tr:end

/-- If the iteration on `d` of a monadic left fold costs at most `g d`, the fold costs at most
`∑ g d`. -/
theorem time_foldlM_le_sum {β : Type u} {δ : Type*} (f : β → δ → TimeM β) (b : β) (l : List δ)
    (g : δ → ℕ) (h : ∀ b d, d ∈ l → (f b d).time ≤ g d) :
    (l.foldlM f b).time ≤ (l.map g).sum := by
  induction l generalizing b with
  | nil => simp [List.foldlM]
  | cons d l ih =>
    simp only [List.foldlM, time_bind, List.map_cons, List.sum_cons]
    have h1 := h b d List.mem_cons_self
    have h2 := ih (f b d).ret fun b' d' hd' => h b' d' (List.mem_cons_of_mem _ hd')
    omega

/-- The concrete trie built by lines `tr:strings`, `tr:root`–`tr:lists` (and `revAllM`)
represents `CTrie.build` for the strings read from `M` (no hypothesis on `M`). -/
theorem get_builtTrie_M (M : V → V → Bool) (ys zs : List V) :
    ((buildM M ys zs).ret.revAll).get = CTrie.build (fun y => zs.map fun z => M y z) ys := by
  funext γ
  rw [Trie.get_revAll, ret_buildM, get_foldl_ins _ ys Trie.root CTrie.root get_root]
  simp [CTrie.build]

theorem CTrie.eq_nodeList_of_build {str : V → List Bool} {ys : List V} {γ : List Bool}
    {L : List V} (h : CTrie.build str ys γ = some L) : L = CTrie.nodeList str ys γ := by
  rw [CTrie.build_apply] at h
  split_ifs at h
  exact (Option.some.inj h).symm

theorem ret_walksM {G : SimpleGraph V} [DecidableRel G.Adj] (M : V → V → Bool) (t0 : Trie V)
    (zs : List V) :
    ∀ (xs : List V), (∀ x ∈ xs, ∀ z ∈ zs, M x z = decide (G.Adj x z)) →
      (∀ x ∈ xs, ∀ γ L, t0.get γ = some L → ∀ y ∈ L, M x y = decide (G.Adj x y)) →
      ∀ acc, (xs.foldl (fun r x => (walkM M x t0 zs r).ret) acc) =
        (trieRecords G t0.get xs zs).reverse ++ acc
  | [], _, _, acc => by simp [trieRecords]
  | x :: xs, h1, h2, acc => by
    rw [List.foldl_cons, ret_walksM M t0 zs xs (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))]
    have := ret_walkM (G := G) M x t0 (h2 x (by simp)) zs (h1 x (by simp)) 0 [] acc
    simp only [Trie.sub] at this
    rw [this]
    simp [trieRecords, List.flatMap_cons]

theorem length_foldl_walkM_le (M : V → V → Bool) (t0 : Trie V) (zs : List V) :
    ∀ (xs : List V) (acc : List (V × V × V)),
      (xs.foldl (fun r x => (walkM M x t0 zs r).ret) acc).length ≤
        acc.length + xs.length * zs.length
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons]
    have h1 := length_foldl_walkM_le M t0 zs xs (walkM M x t0 zs acc).ret
    have h2 := length_walkM_le M x t0 zs acc
    simp only [List.length_cons]
    nlinarith

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Algorithm 1 in `TimeM` returns exactly `complementaryTrie`** (whose correctness is
Proposition 10, `prop10_trie`), provided the matrix `M` answers the adjacency tests correctly on
a set `U` containing the vertices of `xs`, `ys`, `zs`. -/
theorem ret_complementaryTrieM {M : V → V → Bool} {U : Set V}
    (hM : ∀ u ∈ U, ∀ v ∈ U, M u v = decide (G.Adj u v)) {xs ys zs : List V}
    (hxs : ∀ v ∈ xs, v ∈ U) (hys : ∀ v ∈ ys, v ∈ U) (hzs : ∀ v ∈ zs, v ∈ U) (w : V → W) :
    (complementaryTrieM M w xs ys zs).ret = complementaryTrie G w xs ys zs := by
  have hget := get_builtTrie (G := G) hM hys hzs
  simp only [complementaryTrieM, ret_bind, ret_revAllM, ret_revM, ret_argmaxM, walksM, ret_foldlM,
    ret_step]
  rw [ret_walksM (G := G) M _ zs xs (fun x hx z hz => hM x (hxs x hx) z (hzs z hz)) ?_ [], hget]
  · simp [complementaryTrie]
  · intro x hx γ L hL y hy
    rw [hget] at hL
    have := CTrie.eq_nodeList_of_build hL
    subst this
    simp only [CTrie.nodeList, List.mem_filter] at hy
    exact hM x (hxs x hx) y (hys y hy.1)

/-- **Proposition 10, running time** (excluding the sorting of lines `tr:sortZ`–`tr:sortY` and
the preparation of the matrix at line `tr:adj`, done by the caller): Algorithm 1 performs at most
`17 ((|X| + |Y|) (|Z| + 1) + e(X, Y) + 1)` steps, where `e(X, Y)` is the number of adjacent pairs
`(x, y) ∈ xs × ys` (counted with multiplicity in the lists). -/
theorem time_complementaryTrieM {M : V → V → Bool} {U : Set V}
    (hM : ∀ u ∈ U, ∀ v ∈ U, M u v = decide (G.Adj u v)) {xs ys zs : List V}
    (hxs : ∀ v ∈ xs, v ∈ U) (hys : ∀ v ∈ ys, v ∈ U) (w : V → W) :
    (complementaryTrieM M w xs ys zs).time ≤
      17 * ((xs.length + ys.length) * (zs.length + 1) +
        (xs.flatMap fun x => ys.filter fun y => G.Adj x y).length + 1) := by
  set str : V → List Bool := fun y => zs.map fun z => M y z with hstr
  set t0 := (buildM M ys zs).ret.revAll with ht0
  have hget : t0.get = CTrie.build str ys := get_builtTrie_M M ys zs
  have hT : ∀ γ L, t0.get γ = some L → L = CTrie.nodeList str ys γ := fun γ L h =>
    CTrie.eq_nodeList_of_build (by rw [← hget]; exact h)
  -- the construction
  have hb := time_buildM M ys zs
  have hsz : (buildM M ys zs).ret.sz ≤ 3 + 3 * (zs.length + 1) * ys.length := by
    rw [ret_buildM]
    have := sz_foldl_ins_le str zs.length (fun y => by simp [hstr]) ys Trie.root
    simpa [Trie.root, Trie.sz] using this
  -- the walks
  have hw : (walksM M xs zs t0).time ≤
      (xs.map fun x => (5 * zs.length + 1) + (ys.filter fun y => M x y).length).sum := by
    refine time_foldlM_le_sum _ _ _ _ fun r x _ => ?_
    have := time_walkM_le M x str ys t0 hT zs [] r
    simp only [Trie.sub, nodeList_nil] at this
    simp only [time_bind, time_step, ret_step]
    omega
  have hsum : (xs.map fun x => (5 * zs.length + 1) + (ys.filter fun y => M x y).length).sum =
      (5 * zs.length + 1) * xs.length +
        (xs.flatMap fun x => ys.filter fun y => G.Adj x y).length := by
    rw [List.sum_map_add, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    congr 1
    · ring
    · congr 1
      refine List.map_congr_left fun x hx => ?_
      congr 1
      exact List.filter_congr fun y hy => hM x (hxs x hx) y (hys y hy)
  -- the records
  have hR : (walksM M xs zs t0).ret.length ≤ xs.length * zs.length := by
    have := length_foldl_walkM_le M t0 zs xs []
    simpa [walksM, ret_foldlM, ret_bind, ret_step] using this
  have ha := time_argmaxM_le w ((walksM M xs zs t0).ret.reverse ++ [])
  simp only [List.length_append, List.length_reverse, List.length_nil, add_zero] at ha
  simp only [complementaryTrieM, time_bind, time_revAllM, time_revM, ret_revAllM, ret_revM]
  rw [← ht0]
  nlinarith

/-- **Proposition 10, running time, in terms of two parameters `K` and `m`**: if the three lists
have `(|X| + |Y| + |Z|)² ≤ K (m + 1)` and `e(X, Y) ≤ m`, then Algorithm 1 (excluding lines
`tr:sortZ`–`tr:adj`) performs at most `17 (2K + 1)(m + 1)` steps. Here `m` is any number with these
properties; the algorithm of Theorem 11 uses `time_complementaryTrieM` directly, with `m` the
number of edges of the input graph (`time_cand4CoreM_le`). -/
theorem time_complementaryTrieM_linear {M : V → V → Bool} {U : Set V}
    (hM : ∀ u ∈ U, ∀ v ∈ U, M u v = decide (G.Adj u v)) {xs ys zs : List V}
    (hxs : ∀ v ∈ xs, v ∈ U) (hys : ∀ v ∈ ys, v ∈ U) (w : V → W) {K m : ℕ}
    (hsize : (xs.length + ys.length + zs.length) ^ 2 ≤ K * (m + 1))
    (hE : (xs.flatMap fun x => ys.filter fun y => G.Adj x y).length ≤ m) :
    (complementaryTrieM M w xs ys zs).time ≤ 17 * (2 * K + 1) * (m + 1) := by
  have h := time_complementaryTrieM (zs := zs) hM hxs hys w
  set a := xs.length + ys.length
  set l := zs.length
  have h0 : a ≤ a * a := Nat.le_mul_self a
  have h1 : a * (l + 1) ≤ 2 * (a + l) ^ 2 := by nlinarith
  nlinarith

end Main

end MwssClawFree
