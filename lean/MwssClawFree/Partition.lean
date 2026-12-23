import MwssClawFree.StablePair

/-!
# The partition induced by a stable pair

This file covers the following objects of the paper (Section 3.2):

* **Definition 3.1** (`def:partition`): the sets `F_T(s)`, `F_T(t)`, `W_T(s,t)` and `SF_T`
  (`FT G s t`, `FT G t s`, `WT G s t`, `SFT G s t`).
* The facts stated after Definition 3.1: the sets `{s}`, `{t}`, `W_T(s,t)`, `F_T(s)`, `F_T(t)` and
  `SF_T` partition `V` (`def3_1_partition`), `N(s) = W_T(s,t) ∪ F_T(s)` and
  `N(t) = W_T(s,t) ∪ F_T(t)` (`nbhd_eq_WT_union_FT`, `nbhd_eq_WT_union_FT'`).
* The claim of the caption of Figure 2 (`fig:zones`): in a claw-free graph no edge joins
  `W_T(s,t)` and `SF_T` (`fig2_no_edge_WT_SFT`); also `s` has no neighbour in `F_T(t) ∪ SF_T`.
* **Lemma 3.2** (`lem:structure`): `F_T(s) ∩ N(â)` and `F_T(s) ∖ N(â)` are cliques
  (`lemma3_2_structure`).

## API

`FT G s t` is `F_T(s) = N(s) ∖ N(t)`, so `F_T(t)` is `FT G t s`; `WT G s t = N(s) ∩ N(t)`;
`SFT G s t = V ∖ (N[s] ∪ N[t])`. Membership lemmas: `mem_FT`, `mem_WT`, `mem_SFT` (all `simp`);
symmetry: `WT_comm`, `SFT_comm`. The definitions make sense for any two vertices; the hypotheses
(`s ≠ t`, `s ≁ t`, optimality) are added in each statement only where they are needed.
-/

namespace MwssClawFree

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Definition 3.1** (def:partition): `F_T(s) := N(s) ∖ N(t)`, the free vertices adjacent to `s`.
The set `F_T(t)` is `FT G t s`. -/
def FT (s t : V) : Finset V := nbhd G s \ nbhd G t

/-- **Definition 3.1** (def:partition): `W_T(s,t) := N(s) ∩ N(t)`, the bound vertices. -/
def WT (s t : V) : Finset V := nbhd G s ∩ nbhd G t

/-- **Definition 3.1** (def:partition): `SF_T := V ∖ (N[s] ∪ N[t])`, the superfree vertices. -/
def SFT (s t : V) : Finset V := univ \ (cnbhd G s ∪ cnbhd G t)

variable {G}

@[simp] theorem mem_FT {s t x : V} : x ∈ FT G s t ↔ G.Adj s x ∧ ¬ G.Adj t x := by
  simp [FT]

@[simp] theorem mem_WT {s t x : V} : x ∈ WT G s t ↔ G.Adj s x ∧ G.Adj t x := by
  simp [WT]

@[simp] theorem mem_SFT {s t x : V} :
    x ∈ SFT G s t ↔ x ≠ s ∧ x ≠ t ∧ ¬ G.Adj s x ∧ ¬ G.Adj t x := by
  simp only [SFT, mem_sdiff, mem_univ, mem_union, mem_cnbhd, true_and]
  tauto

theorem WT_comm (s t : V) : WT G s t = WT G t s := by
  ext x; simp [and_comm]

theorem SFT_comm (s t : V) : SFT G s t = SFT G t s := by
  ext x; simp only [mem_SFT]; tauto

/-- `N(s) = W_T(s,t) ∪ F_T(s)` (Section 3.2). No hypothesis is needed. -/
theorem nbhd_eq_WT_union_FT (s t : V) : nbhd G s = WT G s t ∪ FT G s t := by
  ext x; simp only [mem_nbhd, mem_union, mem_WT, mem_FT]; tauto

/-- `N(t) = W_T(s,t) ∪ F_T(t)` (Section 3.2). No hypothesis is needed. -/
theorem nbhd_eq_WT_union_FT' (s t : V) : nbhd G t = WT G s t ∪ FT G t s := by
  rw [WT_comm]; exact nbhd_eq_WT_union_FT t s

/-- **Definition 3.1** (def:partition) and the remark after it: if `T = {s, t}` is a stable pair,
the six sets `{s}`, `{t}`, `W_T(s,t)`, `F_T(s)`, `F_T(t)`, `SF_T` are pairwise disjoint and their
union is `V`. (Optimality of `T` is not needed.) -/
theorem def3_1_partition {s t : V} (hst : s ≠ t) (hadj : ¬ G.Adj s t) :
    [{s}, {t}, WT G s t, FT G s t, FT G t s, SFT G s t].Pairwise Disjoint ∧
      {s} ∪ {t} ∪ WT G s t ∪ FT G s t ∪ FT G t s ∪ SFT G s t = univ := by
  have hadj' : ¬ G.Adj t s := fun h => hadj h.symm
  have hs : ¬ G.Adj s s := G.irrefl
  have ht : ¬ G.Adj t t := G.irrefl
  refine ⟨?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, disjoint_left, mem_singleton, mem_WT, mem_FT,
      mem_SFT]
    and_intros <;> intro x <;> (try intro hx) <;> tauto
  · ext x
    simp only [mem_union, mem_singleton, mem_WT, mem_FT, mem_SFT, mem_univ, iff_true]
    tauto

/-- The caption of Figure 2 (fig:zones): `s` has no neighbour in `F_T(t) ∪ SF_T`. -/
theorem not_adj_of_mem_FT_or_SFT {s t x : V} (hx : x ∈ FT G t s ∪ SFT G s t) : ¬ G.Adj s x := by
  simp only [mem_union, mem_FT, mem_SFT] at hx
  tauto

/-- The caption of Figure 2 (fig:zones): in a claw-free graph, if `{s, t}` is a stable pair, then
no edge joins `W_T(s,t)` and `SF_T`. (A bound vertex `a` adjacent to a superfree vertex `v` would
be the centre of the claw `(a : s, t, v)`.) Optimality of `{s, t}` is not needed. -/
theorem fig2_no_edge_WT_SFT (hG : ClawFree G) {s t : V} (hst : s ≠ t) (hadj : ¬ G.Adj s t)
    {a v : V} (ha : a ∈ WT G s t) (hv : v ∈ SFT G s t) : ¬ G.Adj a v := by
  intro hav
  rw [mem_WT] at ha
  rw [mem_SFT] at hv
  rcases hG ha.1.symm ha.2.symm hav hst (Ne.symm hv.1) (Ne.symm hv.2.1) with h | h | h
  · exact hadj h
  · exact hv.2.2.1 h
  · exact hv.2.2.2 h

/-- **Lemma 3.2** (lem:structure): let `G` be claw-free, let `{s, t}` be a stable pair (only `s ≁ t`
is used) and let `â ∈ W_T(s,t)`. Then `F_T(s) ∩ N(â)` and `F_T(s) ∖ N(â)` are cliques. -/
theorem lemma3_2_structure (hG : ClawFree G) {s t a : V} (hadj : ¬ G.Adj s t) (ha : a ∈ WT G s t) :
    G.IsClique (↑(FT G s t ∩ nbhd G a) : Set V) ∧ G.IsClique (↑(FT G s t \ nbhd G a) : Set V) := by
  rw [mem_WT] at ha
  constructor
  · intro b hb b' hb' hne
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_FT, mem_nbhd] at hb hb'
    by_contra hbb
    -- the claw `(â : b, b', t)`
    have hbt : b ≠ t := fun e => hadj (e ▸ hb.1.1)
    have hb't : b' ≠ t := fun e => hadj (e ▸ hb'.1.1)
    rcases hG hb.2 hb'.2 ha.2.symm hne hbt hb't with h | h | h
    · exact hbb h
    · exact hb.1.2 h.symm
    · exact hb'.1.2 h.symm
  · intro b hb b' hb' hne
    simp only [coe_sdiff, Set.mem_diff, mem_coe, mem_FT, mem_nbhd] at hb hb'
    by_contra hbb
    -- the claw `(s : â, b, b')`
    have hab : a ≠ b := fun e => hb.1.2 (e ▸ ha.2)
    have hab' : a ≠ b' := fun e => hb'.1.2 (e ▸ ha.2)
    rcases hG ha.1 hb.1.1 hb'.1.1 hab hab' hne with h | h | h
    · exact hb.2 h
    · exact hb'.2 h
    · exact hbb h

end MwssClawFree
