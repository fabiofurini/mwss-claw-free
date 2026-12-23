import MwssClawFree.Partition

/-!
# Four candidate triples

This file covers the following objects of the paper (Section 3.3):

* **Definition 3.2** (`def:candidates`): the candidates `C_1, C_2, C_3, C_4`, specified by
  `C1Spec`, `C2Spec`, `C3Spec`, `C4Spec` (each candidate is an `Option (Finset V)`, `none` when
  "the vertices it requires" do not exist), with the family `IsC4Triple` of `C_4`.
* **Proposition 3.1** (`prop:completeness`): `prop3_1_completeness`, with the dominance statement
  `prop3_1_dominance` and the reformulation `prop3_1_bestOf` for a heaviest defined candidate.
* The remark after Proposition 3.1 (test for the existence of a stable triple): part (2) of
  `prop3_1_completeness` is an equivalence.

## API (for the formalization of Algorithm 2)

* Specifications, valid for *every* choice of the maximizers (ties broken arbitrarily):
  - `C1Spec G w s t c`: `c = {s, t, u}` for some heaviest vertex `u` of `SF_T`, or `c = none` and
    `SF_T = ∅`;
  - `C2Spec G w s t c`: `c = {s} ∪ P` for some heaviest pair `P` of `F_T(t)`, or `c = none` and
    `F_T(t)` has no stable pair;
  - `C3Spec G w s t c := C2Spec G w t s c` (`t` together with a heaviest pair of `F_T(s)`);
  - `C4Spec G w s t c := MaxSpec (IsC4Triple G s t) (wt w) c`: a stable triple of maximum weight
    with one vertex in each of `W_T(s,t)`, `F_T(s)`, `F_T(t)`, or `none` if there is none.
* Computable candidates meeting the specifications, where the list `vs` contains every vertex:
  `cand1`, `cand2`, `cand3` (elementary scans) and `cand4Brute` (exhaustive search, a reference
  implementation of `C_4`), with `cand1_spec`, `cand2_spec`, `cand3_spec`, `cand4Brute_spec`.
* `prop3_1_bestOf`: for any candidates meeting the specifications, `bestOf (wt w) [c1, c2, c3, c4]`
  is an optimal triple, or `none` exactly when `G` has no stable triple.
* `tripleViaCandidates G w vs c4`: optimal pair by `optPair` (Lemma 3.1), then the heaviest of the
  four candidates, where `c4 s t` is *any* procedure computing `C_4`. Correctness:
  `tripleViaCandidates_spec`, assuming only that `c4 s t` meets `C4Spec` whenever `{s, t}` is an
  optimal pair. Algorithm 2 is obtained by plugging in the procedure of Section 4.
-/

namespace MwssClawFree

open Finset

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Definition 3.2 -/

/-- The family of the candidate `C_4`: stable triples `{a, b, c}` with `a ∈ W_T(s,t)`,
`b ∈ F_T(s)` and `c ∈ F_T(t)`. -/
def IsC4Triple (s t : V) (C : Finset V) : Prop :=
  ∃ a ∈ WT G s t, ∃ b ∈ FT G s t, ∃ c ∈ FT G t s, C = {a, b, c} ∧ IsStable G C

/-- **Definition 3.2** (def:candidates), candidate `C_1`: the triple `{s, t, u}`, where `u` is a
heaviest vertex of `SF_T` (any choice); undefined (`none`) when `SF_T = ∅`. -/
def C1Spec (w : V → R) (s t : V) (c : Option (Finset V)) : Prop :=
  ∃ o : Option V, MaxSpec (· ∈ SFT G s t) w o ∧ c = o.map (fun u => {s, t, u})

/-- **Definition 3.2** (def:candidates), candidate `C_2`: the vertex `s` together with a heaviest
pair of `F_T(t)` (any choice); undefined (`none`) when `F_T(t)` contains no two non-adjacent
vertices. -/
def C2Spec (w : V → R) (s t : V) (c : Option (Finset V)) : Prop :=
  ∃ o : Option (Finset V), MaxSpec (IsStablePairIn G (FT G t s)) (wt w) o ∧ c = o.map (insert s)

/-- **Definition 3.2** (def:candidates), candidate `C_3`: the vertex `t` together with a heaviest
pair of `F_T(s)`; this is `C_2` with the roles of `s` and `t` exchanged. -/
def C3Spec (w : V → R) (s t : V) (c : Option (Finset V)) : Prop := C2Spec G w t s c

/-- **Definition 3.2** (def:candidates), candidate `C_4`: a stable triple `{a, b, c}` of maximum
weight with `a ∈ W_T(s,t)`, `b ∈ F_T(s)` and `c ∈ F_T(t)` (any choice); undefined (`none`) when no
such triple exists. -/
def C4Spec (w : V → R) (s t : V) (c : Option (Finset V)) : Prop :=
  MaxSpec (IsC4Triple G s t) (wt w) c

variable {G}

theorem c4_distinct {s t a b c : V} (ha : a ∈ WT G s t) (hb : b ∈ FT G s t) (hc : c ∈ FT G t s) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [mem_WT] at ha
  rw [mem_FT] at hb hc
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> tauto

/-! ### Domination lemmas -/

section Dom

variable {w : V → R} {s t : V} {c : Option (Finset V)}

theorem C1Spec.dom (h : C1Spec G w s t c) (hst : s ≠ t) {x : V} (hx : x ∈ SFT G s t) :
    ∃ C, c = some C ∧ w s + w t + w x ≤ wt w C := by
  obtain ⟨o, ho, rfl⟩ := h
  obtain ⟨u, rfl, hu, hle⟩ := ho.exists_ge hx
  rw [mem_SFT] at hu
  refine ⟨{s, t, u}, rfl, ?_⟩
  rw [wt_triple hst (Ne.symm hu.1) (Ne.symm hu.2.1)]
  exact add_le_add_left hle _

theorem C2Spec.dom (h : C2Spec G w s t c) (hadj : ¬ G.Adj s t) {x y : V} (hx : x ∈ FT G t s)
    (hy : y ∈ FT G t s) (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) :
    ∃ C, c = some C ∧ w s + (w x + w y) ≤ wt w C := by
  obtain ⟨o, ho, rfl⟩ := h
  have hP : IsStablePairIn G (FT G t s) {x, y} := by
    refine ⟨fun z hz => ?_, card_pair hxy, (isStable_pair G).2 hxy'⟩
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  obtain ⟨p, rfl, hp, hle⟩ := ho.exists_ge hP
  have hs : s ∉ p := fun hs => hadj (mem_FT.1 (hp.1 hs)).1.symm
  refine ⟨insert s p, rfl, ?_⟩
  rw [wt_insert hs, ← wt_pair hxy]
  exact add_le_add_left hle _

omit [IsOrderedAddMonoid R] in
theorem C4Spec.dom (h : C4Spec G w s t c) {S : Finset V} (hS : IsC4Triple G s t S) :
    ∃ C, c = some C ∧ wt w S ≤ wt w C := by
  obtain ⟨C, hC, -, hle⟩ := MaxSpec.exists_ge h hS
  exact ⟨C, hC, hle⟩

/-! ### Every defined candidate is a stable triple -/

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem C1Spec.isStableTriple (h : C1Spec G w s t c) (hst : s ≠ t) (hadj : ¬ G.Adj s t)
    {C : Finset V} (hC : c = some C) : C.card = 3 ∧ IsStable G C := by
  obtain ⟨o, ho, rfl⟩ := h
  cases o with
  | none => simp at hC
  | some u =>
    simp only [Option.map_some', Option.some.injEq] at hC
    subst hC
    have hu := mem_SFT.1 ho.1
    exact ⟨card_eq_three.2 ⟨s, t, u, hst, Ne.symm hu.1, Ne.symm hu.2.1, rfl⟩,
      (isStable_triple G).2 ⟨hadj, hu.2.2.1, hu.2.2.2⟩⟩

omit [IsOrderedAddMonoid R] in
theorem C2Spec.isStableTriple (h : C2Spec G w s t c) (hadj : ¬ G.Adj s t)
    {C : Finset V} (hC : c = some C) : C.card = 3 ∧ IsStable G C := by
  obtain ⟨o, ho, rfl⟩ := h
  cases o with
  | none => simp at hC
  | some p =>
    simp only [Option.map_some', Option.some.injEq] at hC
    subst hC
    obtain ⟨hsub, hcard, hst⟩ := ho.1
    have hs : s ∉ p := fun hs => hadj (mem_FT.1 (hsub hs)).1.symm
    refine ⟨by rw [card_insert_of_not_mem hs, hcard], (isStable_insert G).2 ⟨fun b hb => ?_, hst⟩⟩
    exact (mem_FT.1 (hsub hb)).2

omit [IsOrderedAddMonoid R] in
theorem C4Spec.isStableTriple (h : C4Spec G w s t c) {C : Finset V} (hC : c = some C) :
    C.card = 3 ∧ IsStable G C := by
  subst hC
  obtain ⟨a, ha, b, hb, c, hc, rfl, hst⟩ := h.1
  obtain ⟨hab, hac, hbc⟩ := c4_distinct ha hb hc
  exact ⟨card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, hst⟩

end Dom

/-! ## Proposition 3.1 -/

section Prop3_1

variable {w : V → R} {s t : V} {c1 c2 c3 c4 : Option (Finset V)}

omit [IsOrderedAddMonoid R] in
/-- **Proposition 3.1** (prop:completeness), first part: every defined candidate is a stable
triple. Only `s ≠ t` and `s ≁ t` are used (no claw-freeness, no optimality). -/
theorem prop3_1_candidates_stable (hst : s ≠ t) (hadj : ¬ G.Adj s t) (h1 : C1Spec G w s t c1)
    (h2 : C2Spec G w s t c2) (h3 : C3Spec G w s t c3) (h4 : C4Spec G w s t c4) :
    ∀ C, some C ∈ [c1, c2, c3, c4] → C.card = 3 ∧ IsStable G C := by
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with hC | hC | hC | hC
  · exact h1.isStableTriple hst hadj hC.symm
  · exact h2.isStableTriple hadj hC.symm
  · exact C2Spec.isStableTriple h3 (fun h => hadj h.symm) hC.symm
  · exact h4.isStableTriple hC.symm

/-- **Proposition 3.1** (prop:completeness), core of the proof: in a claw-free graph, with
`T = {s, t}` an optimal pair, every stable triple `S` is at most as heavy as some defined
candidate. -/
theorem prop3_1_dominance (hG : ClawFree G) (hT : IsMaxStableOfCard G w 2 {s, t})
    (h1 : C1Spec G w s t c1) (h2 : C2Spec G w s t c2) (h3 : C3Spec G w s t c3)
    (h4 : C4Spec G w s t c4) {S : Finset V} (hS3 : S.card = 3) (hS : IsStable G S) :
    ∃ C, some C ∈ [c1, c2, c3, c4] ∧ wt w S ≤ wt w C := by
  obtain ⟨hst, hadj, hopt⟩ := hT.pair_spec
  have hadj' : ¬ G.Adj t s := fun h => hadj h.symm
  -- Case (A): `S` contains a superfree vertex `x` (this covers Case 1 of the paper and the
  -- subcases of Cases 2 and 3 that lead to `C_1`)
  by_cases hA : ∃ x ∈ S, x ∈ SFT G s t
  · obtain ⟨x, hxS, hx⟩ := hA
    obtain ⟨y, z, hyz, hyz'⟩ := card_eq_two.1 (by rw [card_erase_of_mem hxS, hS3] :
      (S.erase x).card = 2)
    have hy : y ∈ S.erase x := by rw [hyz']; simp
    have hz : z ∈ S.erase x := by rw [hyz']; simp
    have hadjyz : ¬ G.Adj y z := hS (mem_of_mem_erase hy) (mem_of_mem_erase hz)
    obtain ⟨C, hC, hle⟩ := h1.dom hst hx
    refine ⟨C, by simp [hC], ?_⟩
    rw [wt_eq_add_erase hxS, hyz', wt_pair hyz]
    calc w x + (w y + w z) ≤ w x + (w s + w t) := add_le_add_left (hopt y z hyz hadjyz) _
      _ = w s + w t + w x := add_comm _ _
      _ ≤ wt w C := hle
  push_neg at hA
  have hcov : ∀ v ∈ S, v ≠ s → v ≠ t → G.Adj s v ∨ G.Adj t v := by
    intro v hv hvs hvt
    by_contra hcon
    push_neg at hcon
    exact hA v hv (mem_SFT.2 ⟨hvs, hvt, hcon.1, hcon.2⟩)
  -- Case (B): `S` contains `s'` (one of `s`, `t`) and no superfree vertex (Case 2 of the paper)
  have caseB : ∀ s' t' : V, ¬ G.Adj s' t' →
      (∀ v ∈ S, v ≠ s' → v ≠ t' → G.Adj s' v ∨ G.Adj t' v) →
      ∀ c, C2Spec G w s' t' c → s' ∈ S → ∃ C, c = some C ∧ wt w S ≤ wt w C := by
    intro s' t' hadj'' hcov' c hc hs'
    obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.1 (by rw [card_erase_of_mem hs', hS3] :
      (S.erase s').card = 2)
    have hx : x ∈ S.erase s' := by rw [hxy']; simp
    have hy : y ∈ S.erase s' := by rw [hxy']; simp
    have hxS := mem_of_mem_erase hx
    have hyS := mem_of_mem_erase hy
    have hsx : ¬ G.Adj s' x := hS hs' hxS
    have hsy : ¬ G.Adj s' y := hS hs' hyS
    have hxyadj : ¬ G.Adj x y := hS hxS hyS
    have hxt : x ≠ t' := by
      rintro rfl
      rcases hcov' y hyS (ne_of_mem_erase hy) hxy.symm with h | h
      · exact hsy h
      · exact hxyadj h
    have hyt : y ≠ t' := by
      rintro rfl
      rcases hcov' x hxS (ne_of_mem_erase hx) hxy with h | h
      · exact hsx h
      · exact hxyadj h.symm
    have htx : G.Adj t' x := (hcov' x hxS (ne_of_mem_erase hx) hxt).resolve_left hsx
    have hty : G.Adj t' y := (hcov' y hyS (ne_of_mem_erase hy) hyt).resolve_left hsy
    obtain ⟨C, hC, hle⟩ := hc.dom hadj'' (mem_FT.2 ⟨htx, hsx⟩) (mem_FT.2 ⟨hty, hsy⟩) hxy hxyadj
    refine ⟨C, hC, ?_⟩
    rw [wt_eq_add_erase hs', hxy', wt_pair hxy]
    exact hle
  by_cases hsS : s ∈ S
  · obtain ⟨C, hC, hle⟩ := caseB s t hadj hcov c2 h2 hsS
    exact ⟨C, by simp [hC], hle⟩
  by_cases htS : t ∈ S
  · obtain ⟨C, hC, hle⟩ := caseB t s hadj' (fun v hv h1 h2 => (hcov v hv h2 h1).symm) c3 h3 htS
    exact ⟨C, by simp [hC], hle⟩
  -- Case (C): `S` contains neither `s` nor `t`, and no superfree vertex (Case 3 of the paper)
  have hcov2 : ∀ v ∈ S, G.Adj s v ∨ G.Adj t v := fun v hv =>
    hcov v hv (fun e => hsS (e ▸ hv)) (fun e => htS (e ▸ hv))
  -- by Eq. (1), each of `s`, `t` has a non-neighbour in `S`
  have hex : ∀ u, ∃ x ∈ S, ¬ G.Adj u x := by
    intro u
    by_contra hcon
    push_neg at hcon
    have hsub : S ⊆ S ∩ cnbhd G u := fun x hx => mem_inter.2 ⟨hx, mem_cnbhd.2 (Or.inr (hcon x hx))⟩
    have := (card_le_card hsub).trans (eq1_card_inter_cnbhd_le_two hG hS u)
    omega
  obtain ⟨x, hxS, hsx⟩ := hex s
  obtain ⟨y, hyS, hty⟩ := hex t
  have htx : G.Adj t x := (hcov2 x hxS).resolve_left hsx
  have hsy : G.Adj s y := (hcov2 y hyS).resolve_right hty
  have hxy : x ≠ y := fun e => hty (e ▸ htx)
  obtain ⟨z, hzS, hz⟩ := exists_mem_not_mem_of_card_lt_card (s := {x, y}) (t := S)
    (by rw [card_pair hxy, hS3]; norm_num)
  have hzx : z ≠ x := fun e => hz (by simp [e])
  have hzy : z ≠ y := fun e => hz (by simp [e])
  have hSeq : S = {x, y, z} := by
    refine (eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · rw [hS3, card_eq_three.2 ⟨x, y, z, hxy, Ne.symm hzx, Ne.symm hzy, rfl⟩]
  have wS : wt w S = w x + w y + w z := by rw [hSeq, wt_triple hxy (Ne.symm hzx) (Ne.symm hzy)]
  have hxz' : ¬ G.Adj x z := hS hxS hzS
  have hyz' : ¬ G.Adj y z := hS hyS hzS
  by_cases hsz : G.Adj s z <;> by_cases htz : G.Adj t z
  · -- `z ∈ W_T(s,t)`: candidate `C_4`
    have hC4 : IsC4Triple G s t S := ⟨z, mem_WT.2 ⟨hsz, htz⟩, y, mem_FT.2 ⟨hsy, hty⟩, x,
      mem_FT.2 ⟨htx, hsx⟩, by rw [hSeq]; ext v; simp only [mem_insert, mem_singleton]; tauto, hS⟩
    obtain ⟨C, hC, hle⟩ := h4.dom hC4
    exact ⟨C, by simp [hC], hle⟩
  · -- `y, z ∈ F_T(s)`: candidate `C_3`, and `w(x) ≤ w(t)` since `{s, x}` is a stable pair
    obtain ⟨C, hC, hle⟩ := C2Spec.dom h3 hadj' (mem_FT.2 ⟨hsy, hty⟩) (mem_FT.2 ⟨hsz, htz⟩)
      (Ne.symm hzy) hyz'
    have hxs : s ≠ x := fun e => hadj' (e ▸ htx)
    have hxt : w x ≤ w t := le_of_add_le_add_left (hopt s x hxs hsx)
    refine ⟨C, by simp [hC], ?_⟩
    rw [wS, add_assoc]
    exact (add_le_add_right hxt _).trans hle
  · -- `x, z ∈ F_T(t)`: candidate `C_2`, and `w(y) ≤ w(s)` since `{y, t}` is a stable pair
    obtain ⟨C, hC, hle⟩ := C2Spec.dom h2 hadj (mem_FT.2 ⟨htx, hsx⟩) (mem_FT.2 ⟨htz, hsz⟩)
      (Ne.symm hzx) hxz'
    have hyt : y ≠ t := fun e => hadj (e ▸ hsy)
    have hys : w y ≤ w s := le_of_add_le_add_right (hopt y t hyt (fun h => hty h.symm))
    refine ⟨C, by simp [hC], ?_⟩
    calc wt w S = w y + (w x + w z) := by rw [wS]; abel
      _ ≤ w s + (w x + w z) := add_le_add_right hys _
      _ ≤ wt w C := hle
  · exact absurd (hcov2 z hzS) (by tauto)

/-- **Proposition 3.1** (prop:completeness). Let `G` be claw-free and let `T = {s, t}` be an optimal
pair. Let `c1, c2, c3, c4` be candidates as in Definition 3.2, for an *arbitrary* choice of the
maximizers. Then
1. every defined candidate is a stable triple;
2. `G` has a stable triple if and only if at least one candidate is defined (the paper states the
   direction "⇒"; the converse is part 1);
3. a heaviest defined candidate is an optimal triple. -/
theorem prop3_1_completeness (hG : ClawFree G) (hT : IsMaxStableOfCard G w 2 {s, t})
    (h1 : C1Spec G w s t c1) (h2 : C2Spec G w s t c2) (h3 : C3Spec G w s t c3)
    (h4 : C4Spec G w s t c4) :
    (∀ C, some C ∈ [c1, c2, c3, c4] → C.card = 3 ∧ IsStable G C) ∧
      ((∃ S : Finset V, S.card = 3 ∧ IsStable G S) ↔ ∃ C, some C ∈ [c1, c2, c3, c4]) ∧
      (∀ C, some C ∈ [c1, c2, c3, c4] →
        (∀ C', some C' ∈ [c1, c2, c3, c4] → wt w C' ≤ wt w C) → IsMaxStableOfCard G w 3 C) := by
  obtain ⟨hst, hadj, -⟩ := hT.pair_spec
  have hstab := prop3_1_candidates_stable hst hadj h1 h2 h3 h4
  refine ⟨hstab, ⟨fun ⟨S, hS3, hS⟩ => ?_, fun ⟨C, hC⟩ => ⟨C, hstab C hC⟩⟩, fun C hC hmax => ?_⟩
  · obtain ⟨C, hC, -⟩ := prop3_1_dominance hG hT h1 h2 h3 h4 hS3 hS
    exact ⟨C, hC⟩
  · refine ⟨(hstab C hC).1, (hstab C hC).2, fun S hS3 hS => ?_⟩
    obtain ⟨C', hC', hle⟩ := prop3_1_dominance hG hT h1 h2 h3 h4 hS3 hS
    exact hle.trans (hmax C' hC')

/-- **Proposition 3.1** (prop:completeness), algorithmic form: the heaviest defined candidate
computed by `bestOf` is an optimal triple, and it is `none` exactly when `G` has no stable
triple. -/
theorem prop3_1_bestOf (hG : ClawFree G) (hT : IsMaxStableOfCard G w 2 {s, t})
    (h1 : C1Spec G w s t c1) (h2 : C2Spec G w s t c2) (h3 : C3Spec G w s t c3)
    (h4 : C4Spec G w s t c4) :
    MaxSpec (fun S : Finset V => S.card = 3 ∧ IsStable G S) (wt w)
      (bestOf (wt w) [c1, c2, c3, c4]) := by
  obtain ⟨hstab, hex, hopt⟩ := prop3_1_completeness hG hT h1 h2 h3 h4
  cases hb : bestOf (wt w) [c1, c2, c3, c4] with
  | none =>
    rw [bestOf_eq_none] at hb
    rintro S hS
    obtain ⟨C, hC⟩ := hex.1 ⟨S, hS⟩
    exact absurd (hb _ hC) (by simp)
  | some C =>
    obtain ⟨hC, hmax⟩ := bestOf_eq_some hb
    have := hopt C hC hmax
    exact ⟨⟨this.1, this.2.1⟩, fun S hS => this.2.2 S hS.1 hS.2⟩

end Prop3_1

/-! ## Computable candidates -/

section Compute

variable (G)

/-- Candidate `C_1` by a scan: `{s, t, u}` with `u` the first heaviest vertex of `SF_T` in `vs`. -/
def cand1 (w : V → R) (vs : List V) (s t : V) : Option (Finset V) :=
  ((vs.filter (· ∈ SFT G s t)).argmax w).map (fun u => {s, t, u})

/-- Candidate `C_2` by a scan: `s` together with a heaviest pair of `F_T(t)`. -/
def cand2 (w : V → R) (vs : List V) (s t : V) : Option (Finset V) :=
  ((heaviestPair G w (vs.filter (· ∈ FT G t s))).map (fun p => ({p.1, p.2} : Finset V))).map
    (insert s)

/-- Candidate `C_3`: `t` together with a heaviest pair of `F_T(s)`. -/
def cand3 (w : V → R) (vs : List V) (s t : V) : Option (Finset V) := cand2 G w vs t s

/-- The list of the triples `(a, b, c)` of vertices of `vs` with `a ∈ W_T(s,t)`, `b ∈ F_T(s)` and
`c ∈ F_T(t)`. -/
def c4Triples (vs : List V) (s t : V) : List (V × V × V) :=
  (vs.filter (· ∈ WT G s t)).flatMap fun a => (vs.filter (· ∈ FT G s t)).flatMap fun b =>
    (vs.filter (· ∈ FT G t s)).map fun c => (a, b, c)

/-- Candidate `C_4` by exhaustive search over the triples of `W_T(s,t) × F_T(s) × F_T(t)` (a
reference implementation; Section 4 of the paper computes `C_4` in linear time). -/
def cand4Brute (w : V → R) (vs : List V) (s t : V) : Option (Finset V) :=
  ((c4Triples G vs s t).filter
      (fun p => ¬ G.Adj p.1 p.2.1 ∧ ¬ G.Adj p.1 p.2.2 ∧ ¬ G.Adj p.2.1 p.2.2)).argmax
      (fun p => w p.1 + w p.2.1 + w p.2.2) |>.map fun p => ({p.1, p.2.1, p.2.2} : Finset V)

variable {G}

omit [Fintype V] [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem toFinset_filter_mem {vs : List V} (hvs : ∀ v, v ∈ vs) (A : Finset V) :
    (vs.filter (· ∈ A)).toFinset = A := by
  ext v; simp [hvs]

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
theorem cand1_spec (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) (s t : V) :
    C1Spec G w s t (cand1 G w vs s t) :=
  ⟨_, (maxSpec_argmax w _).congr fun v => by simp [hvs], rfl⟩

omit [IsOrderedAddMonoid R] in
theorem cand2_spec (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) (s t : V) :
    C2Spec G w s t (cand2 G w vs s t) := by
  refine ⟨_, ?_, rfl⟩
  have := heaviestPair_maxSpec (G := G) w (vs.filter (· ∈ FT G t s))
  rwa [toFinset_filter_mem hvs] at this

omit [IsOrderedAddMonoid R] in
theorem cand3_spec (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) (s t : V) :
    C3Spec G w s t (cand3 G w vs s t) :=
  cand2_spec w hvs t s

omit [IsOrderedAddMonoid R] in
theorem mem_c4Triples {vs : List V} (hvs : ∀ v, v ∈ vs) {s t a b c : V} :
    (a, b, c) ∈ c4Triples G vs s t ↔ a ∈ WT G s t ∧ b ∈ FT G s t ∧ c ∈ FT G t s := by
  simp [c4Triples, hvs]

omit [IsOrderedAddMonoid R] in
theorem cand4Brute_spec (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) (s t : V) :
    C4Spec G w s t (cand4Brute G w vs s t) := by
  refine (maxSpec_argmax _ _).map (fun C => ?_) (fun p hp => ?_)
  · constructor
    · rintro ⟨a, ha, b, hb, c, hc, rfl, hst⟩
      rw [isStable_triple] at hst
      exact ⟨(a, b, c), List.mem_filter.2 ⟨(mem_c4Triples hvs).2 ⟨ha, hb, hc⟩,
        decide_eq_true hst⟩, rfl⟩
    · rintro ⟨⟨a, b, c⟩, hp, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq, mem_c4Triples hvs] at hp
      obtain ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩ := hp
      exact ⟨a, ha, b, hb, c, hc, rfl, (isStable_triple G).2 ⟨hab, hac, hbc⟩⟩
  · obtain ⟨a, b, c⟩ := p
    rw [List.mem_filter, mem_c4Triples hvs] at hp
    obtain ⟨hab, hac, hbc⟩ := c4_distinct hp.1.1 hp.1.2.1 hp.1.2.2
    exact wt_triple hab hac hbc

/-! ## Optimal triple from the four candidates -/

variable (G)

/-- The optimal triple obtained from the optimal pair of Lemma 3.1 and the four candidates, where
`c4 s t` is any procedure computing the candidate `C_4` with respect to the pair `(s, t)`. With
the procedure of Section 4 for `c4`, this is Algorithm 2 (MaxStableTriple). -/
def tripleViaCandidates (w : V → R) (vs : List V) (c4 : V → V → Option (Finset V)) :
    Option (Finset V) :=
  match optPair G w vs with
  | none => none
  | some (s, t) => bestOf (wt w) [cand1 G w vs s t, cand2 G w vs s t, cand3 G w vs s t, c4 s t]

/-- The reference algorithm for Problem `TaskG`, with the exhaustive search `cand4Brute` for
`C_4`. -/
def tripleBrute (w : V → R) (vs : List V) : Option (Finset V) :=
  tripleViaCandidates G w vs (cand4Brute G w vs)

variable {G}

/-- Correctness of `tripleViaCandidates` (Lemma 3.1 + Proposition 3.1): in a claw-free graph, if
`c4 s t` meets `C4Spec` whenever `{s, t}` is an optimal pair, the result is an optimal triple, or
`none` exactly when `G` has no stable triple. -/
theorem tripleViaCandidates_spec (hG : ClawFree G) (w : V → R) {vs : List V}
    (hvs : ∀ v, v ∈ vs) {c4 : V → V → Option (Finset V)}
    (hc4 : ∀ s t, IsMaxStableOfCard G w 2 {s, t} → C4Spec G w s t (c4 s t)) :
    MaxSpec (fun S : Finset V => S.card = 3 ∧ IsStable G S) (wt w)
      (tripleViaCandidates G w vs c4) := by
  unfold tripleViaCandidates
  rcases hp : optPair G w vs with _ | ⟨s, t⟩
  · rw [lemma3_1_optPair_eq_none_iff hvs] at hp
    rintro S ⟨hS3, hS⟩
    obtain ⟨x, y, z, hxy, -, -, rfl⟩ := card_eq_three.1 hS3
    exact hp ⟨{x, y}, card_pair hxy, hS.mono (by intro v; simp; tauto)⟩
  · have hT := lemma3_1_optPair_eq_some hvs hp
    exact prop3_1_bestOf hG hT (cand1_spec w hvs s t) (cand2_spec w hvs s t)
      (cand3_spec w hvs s t) (hc4 s t hT)

/-- Correctness of the reference algorithm `tripleBrute`. -/
theorem tripleBrute_spec (hG : ClawFree G) (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) :
    MaxSpec (fun S : Finset V => S.card = 3 ∧ IsStable G S) (wt w) (tripleBrute G w vs) :=
  tripleViaCandidates_spec hG w hvs fun s t _ => cand4Brute_spec w hvs s t

/-- If `tripleBrute` returns `C`, then `C` is an optimal triple. -/
theorem tripleBrute_eq_some (hG : ClawFree G) {w : V → R} {vs : List V} (hvs : ∀ v, v ∈ vs)
    {C : Finset V} (h : tripleBrute G w vs = some C) : IsMaxStableOfCard G w 3 C := by
  have := tripleBrute_spec hG w hvs
  rw [h] at this
  exact ⟨this.1.1, this.1.2, fun S h1 h2 => this.2 S ⟨h1, h2⟩⟩

end Compute

end MwssClawFree
