import MwssClawFree.ComplementaryTrie

/-!
# The 12-vertex example of the Supplementary Information (Section S1.3, `app:trie`)

The instance of Figure `fig:st-instance`: `X = {x₁, x₂, x₃}`, `Y = {y₁, …, y₄}`,
`Z = {z₁, …, z₅}` (all cliques), with the 18 edges between different sets drawn in the figure and
the weights displayed there. Vertices are `Fin 12`: `x₁, x₂, x₃ = 0, 1, 2`,
`y₁, …, y₄ = 3, …, 6`, `z₁, …, z₅ = 7, …, 11`. We check by `decide` the edge count, the
hypotheses of Section 4 (disjointness, `Z` a clique), the adjacency strings of Figure
`fig:st-strings`, that Algorithm 1 returns `{x₁, y₁, z₃}`, and, by brute force, that this is an
`(X,Y,Z)`-triple of maximum weight (19), as stated in the SI. (Claw-freeness of the graph, asserted
in the SI, is not checked here: a kernel `decide` over the 12⁴ quadruples is too slow.)
-/

namespace MwssClawFree.TrieExample

/-- The block of a vertex: `0` for `X`, `1` for `Y`, `2` for `Z`. -/
def block (a : Fin 12) : ℕ := if a.val < 3 then 0 else if a.val < 7 then 1 else 2

/-- The 18 edges between different sets (Figure `fig:st-instance`). -/
def crossEdges : List (Fin 12 × Fin 12) :=
  [(0, 7), (0, 11), (1, 7), (1, 9), (1, 10), (1, 11), (2, 9), (2, 10), (2, 11),
   (3, 8), (4, 11), (5, 7), (5, 8), (5, 9), (5, 10),
   (0, 4), (1, 4), (2, 4)]

def adjB (a b : Fin 12) : Bool :=
  a != b && (block a == block b || crossEdges.contains (a, b) || crossEdges.contains (b, a))

/-- The graph of the example (12 vertices, 37 edges). -/
def G : SimpleGraph (Fin 12) where
  Adj a b := adjB a b = true
  symm := by unfold Symmetric; decide
  loopless := by unfold Irreflexive; decide

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

/-- The weights of Figure `fig:st-instance`. -/
def w : Fin 12 → ℤ := ![6, 5, 1, 7, 3, 2, 1, 10, 8, 6, 4, 2]

def X : Finset (Fin 12) := {0, 1, 2}
def Y : Finset (Fin 12) := {3, 4, 5, 6}
def Z : Finset (Fin 12) := {7, 8, 9, 10, 11}

theorem edge_count : (Finset.univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ G.Adj p.1 p.2).card
    = 37 := by decide

theorem hyp : XYZHyp G X Y Z := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro a ha b hb hab
  simp only [Z, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hab | decide

/-- The adjacency strings of Figure `fig:st-strings`. -/
theorem strings :
    [0, 1, 2, 3, 4, 5, 6].map (adjString G [7, 8, 9, 10, 11]) =
      [[true, false, false, false, true], [true, false, true, true, true],
       [false, false, true, true, true], [false, true, false, false, false],
       [false, false, false, false, true], [true, true, true, true, false],
       [false, false, false, false, false]] := by decide

/-- Algorithm 1 returns `{x₁, y₁, z₃}`. -/
theorem result : complementaryTrie G w [0, 1, 2] [3, 4, 5, 6] [7, 8, 9, 10, 11] = some (0, 3, 9) := by
  decide

/-- Brute force over `X × Y × Z`: every `(X,Y,Z)`-triple weighs at most 19. -/
theorem brute_force : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z,
    (!(!adjB a b && !adjB a c && !adjB b c) || decide (w a + w b + w c ≤ 19)) = true := by
  decide

/-- The output `{x₁, y₁, z₃}` of Algorithm 1 is an `(X,Y,Z)`-triple of maximum weight, of
weight 19 (checked by brute force, independently of Proposition 4.1). -/
theorem result_isMax : IsMaxXYZTriple G w X Y Z 0 3 9 ∧ wt w {0, 3, 9} = 19 := by
  have h0 : IsXYZTriple G X Y Z 0 3 9 := ⟨by decide, by decide, by decide, by decide⟩
  have hw : wt w {0, 3, 9} = 19 := by rw [h0.wt_eq hyp]; decide
  refine ⟨⟨h0, fun a b c h => ?_⟩, hw⟩
  rw [hw, h.wt_eq hyp]
  obtain ⟨ha, hb, hc, hs⟩ := h
  obtain ⟨hab, hac, hbc⟩ := isStable_triple_iff.mp hs
  have := brute_force a ha b hb c hc
  simp only [G] at hab hac hbc
  simpa [tripleWt, hab, hac, hbc] using this

end MwssClawFree.TrieExample
