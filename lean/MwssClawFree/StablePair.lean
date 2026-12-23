import MwssClawFree.Basic

/-!
# Neighbours in a stable set and optimal pairs

This file covers the following objects of the paper:

* **Eq. (1)** (`eq:two`, Section 2.3): in a claw-free graph, `|S ∩ N[v]| ≤ 2` for every stable set
  `S` and every vertex `v` (`eq1_card_inter_cnbhd_le_two`).
* **Lemma 3.1** (`lem:pair`, Section 3.1): the structural statement on optimal pairs, for arbitrary
  graphs (`lemma3_1_pair`), and the computable function `optPair` that follows the lemma, with its
  correctness theorem (`lemma3_1_optPair_spec`, `lemma3_1_optPair_eq_some`,
  `lemma3_1_optPair_eq_none_iff`). The running time is proved in `MwssClawFree.Cost.PairAndCandidates`.

It also provides general-purpose tools reused by `MwssClawFree.Partition`,
`MwssClawFree.Candidates` and by the later formalization of Algorithm 2.

## API

* `MaxSpec P f o`: the option `o` is a maximizer of `f` on `{a | P a}` (ties broken arbitrarily),
  and `o = none` exactly when no `a` satisfies `P`. This is how every "heaviest ..., when it
  exists" of the paper is specified. Lemmas: `MaxSpec.eq_none_iff`, `MaxSpec.exists_ge`,
  `MaxSpec.congr`, `MaxSpec.map`, `MaxSpec.val_eq`.
* `maxSpec_argmax`: `List.argmax` meets `MaxSpec`.
* `bestOf f l`: a computable maximizer of `f` among the defined entries of a list of options
  (`bestOf_eq_none`, `bestOf_eq_some`, `bestOf_ge`).
* Weights: `wt_insert`, `wt_pair`, `wt_triple`, `wt_eq_add_erase`.
* Stability: `isStable_insert`, `isStable_singleton`, `isStable_pair`, `isStable_triple`,
  `IsStable.mono`.
* `IsStablePairIn G A P`: `P` is a stable pair contained in `A`.
* `cnbhd G v`: the closed neighbourhood `N[v]`.
* `pairsOf l`, `heaviestPair G w l`: a computable heaviest pair (pair of non-adjacent vertices of
  maximum weight) of the vertices of a list (`heaviestPair_some`, `heaviestPair_ge`,
  `heaviestPair_maxSpec`).
* `exists_isMaxStableOfCard`: an optimal stable set with `k` vertices exists as soon as a stable
  set with `k` vertices exists.
* `optPair G w vs`: the algorithm of Lemma 3.1, where the list `vs` contains every vertex.

## Modelling choices

The vertex set is a `Fintype`, but a computable function cannot enumerate it, so the algorithms
take as input a list `vs` of vertices, and their correctness theorems assume `∀ v, v ∈ vs`
(repetitions are allowed). This corresponds to the paper's input by adjacency lists.
-/

namespace MwssClawFree

open Finset

/-! ## Maximizers -/

section MaxSpec

variable {R : Type*} [LinearOrder R] {α : Type*}

/-- `MaxSpec P f o`: `o` is a maximizer of `f` on `{a | P a}` (ties are broken arbitrarily), and
`o = none` exactly when no element satisfies `P`. This is the specification of every choice of a
"heaviest" object, "when one exists", in the paper (Section 2.1: ties among equal weights are
broken arbitrarily). -/
def MaxSpec (P : α → Prop) (f : α → R) : Option α → Prop
  | none => ∀ a, ¬ P a
  | some a => P a ∧ ∀ b, P b → f b ≤ f a

namespace MaxSpec

variable {P Q : α → Prop} {f : α → R} {o : Option α}

theorem eq_none_iff (h : MaxSpec P f o) : o = none ↔ ∀ a, ¬ P a := by
  cases o with
  | none => simpa using h
  | some a => simpa using ⟨a, h.1⟩

theorem exists_ge (h : MaxSpec P f o) {b : α} (hb : P b) : ∃ a, o = some a ∧ P a ∧ f b ≤ f a := by
  cases o with
  | none => exact absurd hb (h b)
  | some a => exact ⟨a, rfl, h.1, h.2 b hb⟩

theorem congr (h : MaxSpec P f o) (hPQ : ∀ a, P a ↔ Q a) : MaxSpec Q f o := by
  cases o with
  | none => exact fun a ha => h a ((hPQ a).2 ha)
  | some a => exact ⟨(hPQ a).1 h.1, fun b hb => h.2 b ((hPQ b).2 hb)⟩

theorem map {β : Type*} {Q : β → Prop} {g : α → β} {f' : β → R}
    (hQ : ∀ b, Q b ↔ ∃ a, P a ∧ g a = b) (hf : ∀ a, P a → f' (g a) = f a)
    (h : MaxSpec P f o) : MaxSpec Q f' (o.map g) := by
  cases o with
  | none =>
    intro b hb
    obtain ⟨a, ha, -⟩ := (hQ b).1 hb
    exact h a ha
  | some a =>
    refine ⟨(hQ _).2 ⟨a, h.1, rfl⟩, fun b hb => ?_⟩
    obtain ⟨a', ha', rfl⟩ := (hQ b).1 hb
    rw [hf a' ha', hf a h.1]
    exact h.2 a' ha'

/-- Two maximizers have the same value. -/
theorem val_eq {a b : α} (ha : MaxSpec P f (some a)) (hb : MaxSpec P f (some b)) : f a = f b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

end MaxSpec

/-- `List.argmax` is a maximizer of `f` on the elements of the list. -/
theorem maxSpec_argmax (f : α → R) (l : List α) : MaxSpec (· ∈ l) f (l.argmax f) := by
  cases h : l.argmax f with
  | none =>
    rw [List.argmax_eq_none] at h
    subst h
    simp [MaxSpec]
  | some a => exact ⟨List.argmax_mem h, fun b hb => List.le_of_mem_argmax hb h⟩

/-- A maximizer of `f` among the defined entries of a list of options (the first one, in case of
ties). -/
def bestOf (f : α → R) (l : List (Option α)) : Option α := (l.filterMap id).argmax f

theorem maxSpec_bestOf (f : α → R) (l : List (Option α)) :
    MaxSpec (fun a => some a ∈ l) f (bestOf f l) :=
  (maxSpec_argmax f _).congr fun a => by simp [List.mem_filterMap]

theorem bestOf_eq_none {f : α → R} {l : List (Option α)} :
    bestOf f l = none ↔ ∀ o ∈ l, o = none := by
  rw [(maxSpec_bestOf f l).eq_none_iff]
  constructor
  · intro h o ho
    cases o with
    | none => rfl
    | some a => exact absurd ho (h a)
  · intro h a ha
    simpa using h _ ha

theorem bestOf_eq_some {f : α → R} {l : List (Option α)} {a : α} (h : bestOf f l = some a) :
    some a ∈ l ∧ ∀ b, some b ∈ l → f b ≤ f a := by
  have := maxSpec_bestOf f l
  rw [h] at this
  exact this

theorem bestOf_ge {f : α → R} {l : List (Option α)} {b : α} (hb : some b ∈ l) :
    ∃ a, bestOf f l = some a ∧ f b ≤ f a := by
  obtain ⟨a, ha, -, hle⟩ := (maxSpec_bestOf f l).exists_ge hb
  exact ⟨a, ha, hle⟩

end MaxSpec

/-! ## Weights and stable sets -/

section Sets

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

section Weights

variable {R : Type*} [AddCommGroup R] {w : V → R} {a b c : V} {S : Finset V}

theorem wt_insert (h : a ∉ S) : wt w (insert a S) = w a + wt w S := Finset.sum_insert h

theorem wt_pair (h : a ≠ b) : wt w {a, b} = w a + w b := Finset.sum_pair h

theorem wt_triple (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wt w {a, b, c} = w a + w b + w c := by
  rw [wt_insert (by simp [hab, hac]), wt_pair hbc, add_assoc]

theorem wt_eq_add_erase (h : a ∈ S) : wt w S = w a + wt w (S.erase a) :=
  (Finset.add_sum_erase S w h).symm

end Weights

variable {G}

omit [DecidableEq V] in
theorem IsStable.mono {S T : Finset V} (h : IsStable G S) (hT : T ⊆ S) : IsStable G T :=
  fun _ hx _ hy => h (hT hx) (hT hy)

variable (G)

omit [DecidableEq V] in
theorem isStable_singleton (a : V) : IsStable G {a} := by
  intro x hx y hy
  rw [mem_singleton] at hx hy
  subst hx hy
  exact G.irrefl

theorem isStable_insert {a : V} {S : Finset V} :
    IsStable G (insert a S) ↔ (∀ b ∈ S, ¬ G.Adj a b) ∧ IsStable G S := by
  constructor
  · intro h
    exact ⟨fun b hb => h (mem_insert_self _ _) (mem_insert_of_mem hb),
      fun x hx y hy => h (mem_insert_of_mem hx) (mem_insert_of_mem hy)⟩
  · rintro ⟨h1, h2⟩ x hx y hy
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact G.irrefl
    · exact h1 y hy
    · exact fun h => h1 x hx h.symm
    · exact h2 hx hy

theorem isStable_pair {a b : V} : IsStable G {a, b} ↔ ¬ G.Adj a b := by
  simp [isStable_insert, isStable_singleton]

theorem isStable_triple {a b c : V} :
    IsStable G {a, b, c} ↔ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c := by
  simp [isStable_insert, isStable_singleton, and_assoc]

/-- `P` is a stable pair contained in `A`. A *heaviest pair* of `A` (Section 3.3) is a maximizer of
the weight among the sets satisfying `IsStablePairIn G A`. -/
def IsStablePairIn (A P : Finset V) : Prop := P ⊆ A ∧ P.card = 2 ∧ IsStable G P

instance [DecidableRel G.Adj] (A P : Finset V) : Decidable (IsStablePairIn G A P) := by
  unfold IsStablePairIn; infer_instance

theorem card_pair_eq_two_iff {a b : V} : ({a, b} : Finset V).card = 2 ↔ a ≠ b := by
  constructor
  · intro h hab
    subst hab
    simp at h
  · exact card_pair

/-! ## Heaviest pair of a list -/

section HeaviestPair

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [DecidableRel G.Adj]

/-- The list of the pairs `(l[i], l[j])` with `i < j`. -/
def pairsOf {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairsOf l

theorem mem_pairsOf {α : Type*} {l : List α} {p : α × α} (h : p ∈ pairsOf l) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [pairsOf] at h
  | cons a l ih =>
    simp only [pairsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · simp [hb]
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem pairsOf_complete {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : (a, b) ∈ pairsOf l ∨ (b, a) ∈ pairsOf l := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq]
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inl (Or.inl ⟨b, hb, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl, rfl⟩)
    · rcases ih ha hb with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- A heaviest pair of the vertices of the list `l`: a pair of distinct non-adjacent vertices of
`l` of maximum weight, or `none` if there is no such pair. -/
def heaviestPair (w : V → R) (l : List V) : Option (V × V) :=
  ((pairsOf l).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).argmax (fun p => w p.1 + w p.2)

variable {G}

theorem heaviestPair_some {w : V → R} {l : List V} {p : V × V} (h : heaviestPair G w l = some p) :
    p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
      ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬ G.Adj x y → w x + w y ≤ w p.1 + w p.2 := by
  have hm := maxSpec_argmax (fun p : V × V => w p.1 + w p.2)
    ((pairsOf l).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2))
  rw [← heaviestPair, h] at hm
  obtain ⟨hp, hle⟩ := hm
  simp only [List.mem_filter, decide_eq_true_eq] at hp hle
  refine ⟨(mem_pairsOf hp.1).1, (mem_pairsOf hp.1).2, hp.2.1, hp.2.2, fun x hx y hy hxy hadj => ?_⟩
  rcases pairsOf_complete hx hy hxy with h' | h'
  · exact hle (x, y) ⟨h', hxy, hadj⟩
  · rw [add_comm]
    exact hle (y, x) ⟨h', hxy.symm, fun h'' => hadj h''.symm⟩

theorem heaviestPair_ge {w : V → R} {l : List V} {x y : V} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) (hadj : ¬ G.Adj x y) :
    ∃ p, heaviestPair G w l = some p ∧ w x + w y ≤ w p.1 + w p.2 := by
  have hm := maxSpec_argmax (fun p : V × V => w p.1 + w p.2)
    ((pairsOf l).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2))
  rw [← heaviestPair] at hm
  rcases pairsOf_complete hx hy hxy with h' | h'
  · obtain ⟨p, hp, -, hle⟩ := hm.exists_ge (b := (x, y)) (by simp [h', hxy, hadj])
    exact ⟨p, hp, hle⟩
  · obtain ⟨p, hp, -, hle⟩ := hm.exists_ge (b := (y, x))
      (List.mem_filter.2 ⟨h', by simpa using ⟨hxy.symm, fun h'' : G.Adj y x => hadj h''.symm⟩⟩)
    exact ⟨p, hp, by rw [add_comm]; exact hle⟩

/-- `heaviestPair` computes a heaviest pair of `l` in the sense of Section 3.3: a maximizer of the
weight among the stable pairs contained in `l`, and `none` exactly when there is no such pair. -/
theorem heaviestPair_maxSpec (w : V → R) (l : List V) :
    MaxSpec (IsStablePairIn G l.toFinset) (wt w)
      ((heaviestPair G w l).map (fun p => ({p.1, p.2} : Finset V))) := by
  cases h : heaviestPair G w l with
  | none =>
    rintro P ⟨hsub, hcard, hst⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hcard
    obtain ⟨p, hp, -⟩ := heaviestPair_ge (w := w) (List.mem_toFinset.1 (hsub (by simp)))
      (List.mem_toFinset.1 (hsub (by simp))) hab ((isStable_pair G).1 hst)
    rw [h] at hp
    exact absurd hp (by simp)
  | some p =>
    obtain ⟨h1, h2, hne, hadj, hle⟩ := heaviestPair_some h
    refine ⟨⟨?_, card_pair hne, (isStable_pair G).2 hadj⟩, ?_⟩
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa
    · rintro P ⟨hsub, hcard, hst⟩
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hcard
      show wt w {a, b} ≤ wt w {p.1, p.2}
      rw [wt_pair hab, wt_pair hne]
      exact hle a (List.mem_toFinset.1 (hsub (by simp))) b (List.mem_toFinset.1 (hsub (by simp)))
        hab ((isStable_pair G).1 hst)

end HeaviestPair

end Sets

/-! ## Eq. (1) and Lemma 3.1 -/

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed neighbourhood `N[v] := N(v) ∪ {v}`. -/
def cnbhd (v : V) : Finset V := insert v (nbhd G v)

variable {G}

@[simp] theorem mem_cnbhd {v x : V} : x ∈ cnbhd G v ↔ x = v ∨ G.Adj v x := by
  simp [cnbhd]

/-- **Eq. (1)** (eq:two): in a claw-free graph, every stable set `S` and every vertex `v` satisfy
`|S ∩ N[v]| ≤ 2`. -/
theorem eq1_card_inter_cnbhd_le_two (hG : ClawFree G) {S : Finset V} (hS : IsStable G S) (v : V) :
    (S ∩ cnbhd G v).card ≤ 2 := by
  by_cases hv : v ∈ S
  · -- `S ∩ N[v] = {v}`
    have : S ∩ cnbhd G v ⊆ {v} := by
      intro x hx
      rw [mem_inter, mem_cnbhd] at hx
      rcases hx.2 with rfl | hadj
      · exact mem_singleton_self _
      · exact absurd hadj (hS hv hx.1)
    exact (card_le_card this).trans (by simp)
  · by_contra hlt
    rw [not_le, two_lt_card] at hlt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := hlt
    simp only [mem_inter, mem_cnbhd] at hx hy hz
    have adj : ∀ u, u ∈ S ∧ (u = v ∨ G.Adj v u) → G.Adj v u := by
      rintro u ⟨hu, rfl | h⟩
      · exact absurd hu hv
      · exact h
    rcases hG (adj x hx) (adj y hy) (adj z hz) hxy hxz hyz with h | h | h
    · exact hS hx.1 hy.1 h
    · exact hS hx.1 hz.1 h
    · exact hS hy.1 hz.1 h

/-- If `S` is stable and `v ∈ S`, then `S ∩ N[v] = {v}` (Section 2.3). -/
theorem inter_cnbhd_eq_singleton {S : Finset V} (hS : IsStable G S) {v : V} (hv : v ∈ S) :
    S ∩ cnbhd G v = {v} := by
  ext x
  simp only [mem_inter, mem_cnbhd, mem_singleton]
  constructor
  · rintro ⟨hx, rfl | hadj⟩
    · rfl
    · exact absurd hadj (hS hv hx)
  · rintro rfl
    exact ⟨hv, Or.inl rfl⟩

variable (G)

omit [IsOrderedAddMonoid R] [DecidableEq V] in
/-- An optimal stable set with `k` vertices exists when some stable set has `k` vertices. -/
theorem exists_isMaxStableOfCard (w : V → R) {k : ℕ}
    (h : ∃ S : Finset V, S.card = k ∧ IsStable G S) : ∃ S, IsMaxStableOfCard G w k S := by
  obtain ⟨S₀, hS₀⟩ := h
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset V)).filter (fun S => S.card = k ∧ IsStable G S)) (wt w)
    ⟨S₀, by simpa using hS₀⟩
  simp only [mem_filter, mem_univ, true_and] at hS hmax
  exact ⟨S, hS.1, hS.2, fun S' h1 h2 => hmax S' ⟨h1, h2⟩⟩

variable {G}

omit [IsOrderedAddMonoid R] [Fintype V] [DecidableRel G.Adj] in
/-- Unpacking an optimal pair `{s, t}`: `s ≠ t`, `s ≁ t`, and every stable pair `{x, y}` satisfies
`w(x) + w(y) ≤ w(s) + w(t)`. -/
theorem IsMaxStableOfCard.pair_spec {w : V → R} {s t : V} (hT : IsMaxStableOfCard G w 2 {s, t}) :
    s ≠ t ∧ ¬ G.Adj s t ∧ ∀ x y, x ≠ y → ¬ G.Adj x y → w x + w y ≤ w s + w t := by
  have hst : s ≠ t := card_pair_eq_two_iff.1 hT.1
  refine ⟨hst, (isStable_pair G).1 hT.2.1, fun x y hxy hadj => ?_⟩
  have := hT.2.2 {x, y} (card_pair hxy) ((isStable_pair G).2 hadj)
  rwa [wt_pair hxy, wt_pair hst] at this

omit [IsOrderedAddMonoid R] [Fintype V] [DecidableRel G.Adj] in
/-- Characterization of the optimal pairs in terms of the weights of the stable pairs. -/
theorem isMaxStableOfCard_two_iff {w : V → R} {s t : V} :
    IsMaxStableOfCard G w 2 {s, t} ↔
      s ≠ t ∧ ¬ G.Adj s t ∧ ∀ x y, x ≠ y → ¬ G.Adj x y → w x + w y ≤ w s + w t := by
  refine ⟨IsMaxStableOfCard.pair_spec, fun ⟨hst, hadj, hle⟩ => ⟨card_pair hst,
    (isStable_pair G).2 hadj, fun S hS hSt => ?_⟩⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hS
  rw [wt_pair hxy, wt_pair hst]
  exact hle x y hxy ((isStable_pair G).1 hSt)

/-- Core of the proof of Lemma 3.1: if `h` is a heaviest vertex and `{x, y}` is a stable pair with
`x = h` or `x ≁ h`, then `V ∖ N[h]` is nonempty and `w(x) + w(y) ≤ w(h) + w(h')` for every heaviest
vertex `h'` of `V ∖ N[h]`. -/
theorem lemma3_1_aux {w : V → R} {h : V} (hh : ∀ v, w v ≤ w h) {x y : V} (hxy : x ≠ y)
    (hadj : ¬ G.Adj x y) (hx : x = h ∨ ¬ G.Adj h x) :
    (univ \ cnbhd G h).Nonempty ∧
      ∀ h', MaxSpec (· ∈ univ \ cnbhd G h) w (some h') → w x + w y ≤ w h + w h' := by
  rcases hx with rfl | hx
  · have hy : y ∈ univ \ cnbhd G x := by simp [hxy.symm, hadj]
    exact ⟨⟨y, hy⟩, fun h' hh' => add_le_add_left (hh'.2 y hy) _⟩
  · by_cases hxh : x = h
    · subst hxh
      have hy : y ∈ univ \ cnbhd G x := by simp [hxy.symm, hadj]
      exact ⟨⟨y, hy⟩, fun h' hh' => add_le_add_left (hh'.2 y hy) _⟩
    · have hx' : x ∈ univ \ cnbhd G h := by simp [hxh, hx]
      refine ⟨⟨x, hx'⟩, fun h' hh' => ?_⟩
      rw [add_comm (w h)]
      exact add_le_add (hh'.2 x hx') (hh y)

/-- **Lemma 3.1** (lem:pair), structural part. Let `G` be any graph (claw-freeness is not needed)
with a stable pair, and let `h` be a heaviest vertex. Then either
(i) `V ∖ N[h]` is nonempty and `{h, h'}` is an optimal pair for *every* heaviest vertex `h'` of
`V ∖ N[h]`, or
(ii) some optimal pair is a pair of non-adjacent vertices of `N(h)`.
This is the statement of the paper, with case (i) strengthened to every choice of `h'`. -/
theorem lemma3_1_pair {w : V → R} {h : V} (hh : ∀ v, w v ≤ w h)
    (hP : ∃ P : Finset V, P.card = 2 ∧ IsStable G P) :
    ((univ \ cnbhd G h).Nonempty ∧
        ∀ h', MaxSpec (· ∈ univ \ cnbhd G h) w (some h') → IsMaxStableOfCard G w 2 {h, h'}) ∨
      ∃ P, P ⊆ nbhd G h ∧ IsMaxStableOfCard G w 2 P := by
  obtain ⟨P, hPopt⟩ := exists_isMaxStableOfCard G w hP
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hPopt.1
  have hadj : ¬ G.Adj p q := (isStable_pair G).1 hPopt.2.1
  -- if `p = h` or `p ≁ h`, case (i) holds
  have key : ∀ x y, x ≠ y → ¬ G.Adj x y → ({x, y} : Finset V) = {p, q} →
      (x = h ∨ ¬ G.Adj h x) → (univ \ cnbhd G h).Nonempty ∧
        ∀ h', MaxSpec (· ∈ univ \ cnbhd G h) w (some h') → IsMaxStableOfCard G w 2 {h, h'} := by
    intro x y hxy hxy' heq hx
    obtain ⟨hne, hle⟩ := lemma3_1_aux hh hxy hxy' hx
    refine ⟨hne, fun h' hh' => isMaxStableOfCard_two_iff.2 ⟨?_, ?_, fun a b hab hab' => ?_⟩⟩
    · have := hh'.1
      simp only [mem_sdiff, mem_univ, mem_cnbhd, true_and, not_or] at this
      exact fun e => this.1 e.symm
    · have := hh'.1
      simp only [mem_sdiff, mem_univ, mem_cnbhd, true_and, not_or] at this
      exact this.2
    · have := hPopt.2.2 {a, b} (card_pair hab) ((isStable_pair G).2 hab')
      rw [wt_pair hab, ← heq, wt_pair hxy] at this
      exact this.trans (hle h' hh')
  by_cases hp : p = h ∨ ¬ G.Adj h p
  · exact Or.inl (key p q hpq hadj rfl hp)
  by_cases hq : q = h ∨ ¬ G.Adj h q
  · exact Or.inl (key q p hpq.symm (fun e => hadj e.symm) (pair_comm _ _) hq)
  push_neg at hp hq
  refine Or.inr ⟨{p, q}, ?_, hPopt⟩
  intro x hx
  rw [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (mem_nbhd G).2 hp.2
  · exact (mem_nbhd G).2 hq.2

/-! ### The algorithm of Lemma 3.1 -/

variable (G)

/-- The algorithm of **Lemma 3.1** (lem:pair). Here `vs` lists the vertices of `G`. Let `h` be the
first heaviest vertex of `vs`. The two candidates are `{h, h'}`, with `h'` a heaviest vertex of
`V ∖ N[h]` (case (i)), and a heaviest pair of `N(h)` (case (ii)); the heavier defined one is
returned, and `none` reports that `G` has no stable pair. -/
def optPair (w : V → R) (vs : List V) : Option (V × V) :=
  match vs.argmax w with
  | none => none
  | some h =>
    bestOf (fun p : V × V => w p.1 + w p.2)
      [((vs.filter (fun v => v ≠ h ∧ ¬ G.Adj h v)).argmax w).map (fun h' => (h, h')),
        heaviestPair G w (vs.filter (G.Adj h))]

variable {G}

/-- **Lemma 3.1** (lem:pair), correctness of the algorithm `optPair` (for arbitrary graphs): the
returned pair, seen as a set, is an optimal pair, and `none` is returned exactly when `G` has no
stable pair. -/
theorem lemma3_1_optPair_spec (w : V → R) {vs : List V} (hvs : ∀ v, v ∈ vs) :
    MaxSpec (fun P : Finset V => P.card = 2 ∧ IsStable G P) (wt w)
      ((optPair G w vs).map (fun p => ({p.1, p.2} : Finset V))) := by
  rcases hh : vs.argmax w with _ | h
  · -- no vertex at all
    rw [List.argmax_eq_none] at hh
    simp only [optPair, hh, List.argmax_nil, Option.map_none]
    rintro P ⟨hP, -⟩
    obtain ⟨v, -⟩ := card_pos.1 (by omega : 0 < P.card)
    exact absurd (hh ▸ hvs v) (by simp)
  · have hmax : ∀ v, w v ≤ w h := fun v => List.le_of_mem_argmax (hvs v) hh
    simp only [optPair, hh]
    have hA : MaxSpec (fun v => v ≠ h ∧ ¬ G.Adj h v) w
        ((vs.filter (fun v => v ≠ h ∧ ¬ G.Adj h v)).argmax w) :=
      (maxSpec_argmax w _).congr fun v => by simp [hvs v]
    generalize (vs.filter (fun v => v ≠ h ∧ ¬ G.Adj h v)).argmax w = a1 at hA ⊢
    generalize ho2 : heaviestPair G w (vs.filter (G.Adj h)) = o2
    -- every defined candidate is a stable pair
    have hstab : ∀ p, some p ∈ [a1.map (fun h' => (h, h')), o2] → p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp
      · cases a1 with
        | none => exact absurd hp (by simp)
        | some b =>
          rw [Option.map_some', Option.some.injEq] at hp
          subst hp
          exact ⟨fun e => hA.1.1 e.symm, hA.1.2⟩
      · obtain ⟨-, -, hne, hadj, -⟩ := heaviestPair_some (ho2.trans hp.symm)
        exact ⟨hne, hadj⟩
    -- every stable pair is dominated by a defined candidate
    have hdom : ∀ x y, x ≠ y → ¬ G.Adj x y →
        ∃ p, some p ∈ [a1.map (fun h' => (h, h')), o2] ∧ w x + w y ≤ w p.1 + w p.2 := by
      have case1 : ∀ x y, x ≠ y → ¬ G.Adj x y → (x = h ∨ ¬ G.Adj h x) →
          ∃ p, some p ∈ [a1.map (fun h' => (h, h')), o2] ∧ w x + w y ≤ w p.1 + w p.2 := by
        intro x y hxy hadj hx
        obtain ⟨hne, hle⟩ := lemma3_1_aux hmax hxy hadj hx
        obtain ⟨v, hv⟩ := hne
        simp only [mem_sdiff, mem_univ, mem_cnbhd, true_and, not_or] at hv
        obtain ⟨b, rfl, hbP, -⟩ := hA.exists_ge (b := v) hv
        refine ⟨(h, b), by simp, hle b ⟨by simp [hbP.1, hbP.2], fun u hu => hA.2 u ?_⟩⟩
        simp only [mem_sdiff, mem_univ, mem_cnbhd, true_and, not_or] at hu
        exact hu
      intro x y hxy hadj
      by_cases hx : x = h ∨ ¬ G.Adj h x
      · exact case1 x y hxy hadj hx
      by_cases hy : y = h ∨ ¬ G.Adj h y
      · obtain ⟨p, hp, hle⟩ := case1 y x hxy.symm (fun e => hadj e.symm) hy
        exact ⟨p, hp, by rw [add_comm]; exact hle⟩
      push_neg at hx hy
      obtain ⟨p, hp, hle⟩ := heaviestPair_ge (w := w) (G := G) (l := vs.filter (G.Adj h))
        (by simp [hvs, hx.2]) (by simp [hvs, hy.2]) hxy hadj
      exact ⟨p, by simp [← ho2, hp], hle⟩
    rcases hr : bestOf (fun p : V × V => w p.1 + w p.2) [a1.map (fun h' => (h, h')), o2] with _ | p
    · rw [bestOf_eq_none] at hr
      rintro P ⟨hP, hPs⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hP
      obtain ⟨p, hp, -⟩ := hdom x y hxy ((isStable_pair G).1 hPs)
      exact absurd (hr _ hp) (by simp)
    · obtain ⟨hp, hle⟩ := bestOf_eq_some hr
      obtain ⟨hne, hadj⟩ := hstab p hp
      refine ⟨⟨card_pair hne, (isStable_pair G).2 hadj⟩, fun P ⟨hP, hPs⟩ => ?_⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hP
      obtain ⟨q, hq, hle'⟩ := hdom x y hxy ((isStable_pair G).1 hPs)
      rw [wt_pair hxy, wt_pair hne]
      exact hle'.trans (hle q hq)

/-- **Lemma 3.1** (lem:pair): if `optPair` returns `(s, t)`, then `{s, t}` is an optimal pair. -/
theorem lemma3_1_optPair_eq_some {w : V → R} {vs : List V} (hvs : ∀ v, v ∈ vs) {s t : V}
    (h : optPair G w vs = some (s, t)) : IsMaxStableOfCard G w 2 {s, t} := by
  have := lemma3_1_optPair_spec (G := G) w hvs
  rw [h] at this
  exact ⟨this.1.1, this.1.2, fun S h1 h2 => this.2 S ⟨h1, h2⟩⟩

/-- **Lemma 3.1** (lem:pair): `optPair` reports `none` exactly when `G` has no stable pair. -/
theorem lemma3_1_optPair_eq_none_iff {w : V → R} {vs : List V} (hvs : ∀ v, v ∈ vs) :
    optPair G w vs = none ↔ ¬ ∃ P : Finset V, P.card = 2 ∧ IsStable G P := by
  have := (lemma3_1_optPair_spec (G := G) w hvs).eq_none_iff
  rw [Option.map_eq_none_iff] at this
  rw [this]
  simp

end MwssClawFree
