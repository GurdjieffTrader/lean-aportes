/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Gonzalo Olivares Velázquez.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-! The definitions `IsDicutShore`, `outArcs` and `IsDijoin` and the statement
`woodall_conjecture.variants.lucchesi_younger` are copied verbatim from
google-deepmind/formal-conjectures (commit 738549022),
FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [LY78] C. L. Lucchesi and D. H. Younger, *A minimax theorem for directed graphs*,
  J. London Math. Soc. (2) 17 (1978), pp. 369--374. -/

open Function

namespace WoodallConjecture

variable {V : Type*}

/-- `X` is the shore of a directed cut of `G`: a nonempty proper vertex set that no arc enters.
The dicut itself is `outArcs G X`. -/
def IsDicutShore (G : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ X → u ∈ X

/-- The arcs of `G` leaving `X`. -/
def outArcs (G : Digraph V) (X : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X}

/-- A dijoin of `G`: a set of arcs of `G` meeting every directed cut. -/
def IsDijoin (G : Digraph V) (J : Set (V × V)) : Prop :=
  (∀ e ∈ J, G.Adj e.1 e.2) ∧ ∀ X, IsDicutShore G X → (J ∩ outArcs G X).Nonempty

end WoodallConjecture

/-!
# The Lucchesi–Younger theorem

Lucchesi and Younger (J. London Math. Soc. 17, 1978): in a finite digraph, the minimum size of a
dijoin is the maximum number of pairwise disjoint directed cuts.

The proof follows the plan of Lovász's proof (1976). It is an induction on the number of arcs, for a
relation `R` that restricts the shores and a set `J` of arcs of `R` that are counted. Contracting an
arc `b` is adding the reversed arc to `R` and removing `b` from `J`.

* `halve`: a family of `2 m + 1` shores in which every arc `e` leaves at most `2 c e` members yields
  `m + 1` shores in which `e` leaves at most `c e`. The family is made cross-free (`uncross`); then
  signs are given to its members so that they add up to `-1`, `0` or `1` on the shores left by any arc
  (`signs`).
* `ly`: if there were no `m + 1` disjoint cuts, take a maximal set `B` of arcs such that there are none
  either when the arcs of `B` may be used twice, and an arc `b` outside `B`. The `m + 1` cuts that use
  `b` twice, together with `m` disjoint cuts that avoid `b`, contradict `halve`.
-/

namespace LucchesiYounger

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {R : V → V → Prop}

/-- A nonempty proper set of vertices that no arc of `R` enters. -/
def Sh (R : V → V → Prop) (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ univ ∧ ∀ u v, R u v → v ∈ U → u ∈ U

/-- The number of members of the family `X` that the arc `e` leaves. -/
def cnt {N : ℕ} (X : Fin N → Finset V) (e : V × V) : ℕ :=
  ∑ i, if e.1 ∈ X i ∧ e.2 ∉ X i then 1 else 0

/-- There are `n` shores such that every arc `e` of `J` leaves at most `c e` of them. -/
def Has (R : V → V → Prop) (J : Finset (V × V)) (c : V × V → ℕ) (n : ℕ) : Prop :=
  ∃ X : Fin n → Finset V, (∀ i, Sh R (X i)) ∧ ∀ e ∈ J, cnt X e ≤ c e

/- ### Uncrossing -/

omit [Fintype V] [DecidableEq V] in
theorem sum_swap {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Finset V → M) (Y : Fin N → Finset V)
    {i j : Fin N} (hij : i ≠ j) (A B : Finset V) :
    ∑ l, f (Function.update (Function.update Y i A) j B l) + (f (Y i) + f (Y j)) =
      ∑ l, f (Y l) + (f A + f B) := by
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase (univ.erase i) _ hj,
    ← add_sum_erase univ (fun l => f (Y l)) (mem_univ i),
    ← add_sum_erase (univ.erase i) (fun l => f (Y l)) hj]
  have h : ∑ l ∈ (univ.erase i).erase j, f (Function.update (Function.update Y i A) j B l) =
      ∑ l ∈ (univ.erase i).erase j, f (Y l) := by
    refine sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hl),
      Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hl))]
  rw [h, Function.update_self, Function.update_of_ne hij, Function.update_self]
  abel

omit [Fintype V] in
theorem card_sq_lt {A B : Finset V} (h1 : ¬ A ⊆ B) (h2 : ¬ B ⊆ A) :
    A.card ^ 2 + B.card ^ 2 < (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 := by
  have h := card_union_add_card_inter A B
  have ha : (A ∩ B).card < A.card :=
    card_lt_card ⟨inter_subset_left, fun h => h1 fun x hx => (mem_inter.1 (h hx)).2⟩
  have hb : (A ∩ B).card < B.card :=
    card_lt_card ⟨inter_subset_right, fun h => h2 fun x hx => (mem_inter.1 (h hx)).1⟩
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt ha
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt hb
  have hu : (A ∪ B).card = (A ∩ B).card + p + q + 2 := by omega
  rw [hp, hq, hu]
  nlinarith [Nat.zero_le (p * q)]

theorem uncross {N : ℕ} (X : Fin N → Finset V) (hX : ∀ i, Sh R (X i)) :
    ∃ Y : Fin N → Finset V, (∀ i, Sh R (Y i)) ∧ (∀ e : V × V, R e.1 e.2 → cnt Y e = cnt X e) ∧
      ∀ i j, Y i ⊆ Y j ∨ Y j ⊆ Y i ∨ Disjoint (Y i) (Y j) ∨ Y i ∪ Y j = univ := by
  classical
  obtain ⟨Y, hY, hmax⟩ := exists_max_image
    ((univ : Finset (Fin N → Finset V)).filter fun Y =>
      (∀ i, Sh R (Y i)) ∧ ∀ e : V × V, R e.1 e.2 → cnt Y e = cnt X e)
    (fun Y => ∑ i, (Y i).card ^ 2) ⟨X, by simpa using hX⟩
  simp only [mem_filter, mem_univ, true_and] at hY hmax
  refine ⟨Y, hY.1, hY.2, fun i j => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hij : i ≠ j := fun h => h1 (h ▸ Subset.rfl)
  obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.1 h3
  have hi := hY.1 i
  have hj := hY.1 j
  have key := hmax (Function.update (Function.update Y i (Y i ∩ Y j)) j (Y i ∪ Y j)) ⟨?_, ?_⟩
  · have e := sum_swap (fun U : Finset V => U.card ^ 2) Y hij (Y i ∩ Y j) (Y i ∪ Y j)
    have l := card_sq_lt h1 h2
    omega
  · intro l
    by_cases hlj : l = j
    · subst hlj
      rw [Function.update_self]
      refine ⟨⟨x, mem_union_left _ hxi⟩, h4, fun u v huv hv => ?_⟩
      rcases mem_union.1 hv with hv | hv
      · exact mem_union_left _ (hi.2.2 u v huv hv)
      · exact mem_union_right _ (hj.2.2 u v huv hv)
    · rw [Function.update_of_ne hlj]
      by_cases hli : l = i
      · subst hli
        rw [Function.update_self]
        refine ⟨⟨x, mem_inter.2 ⟨hxi, hxj⟩⟩, fun h => h1 fun y _ => ?_, fun u v huv hv => ?_⟩
        · exact (mem_inter.1 (h ▸ mem_univ y)).2
        · exact mem_inter.2 ⟨hi.2.2 u v huv (mem_inter.1 hv).1, hj.2.2 u v huv (mem_inter.1 hv).2⟩
      · rw [Function.update_of_ne hli]
        exact hY.1 l
  · intro e he
    rw [← hY.2 e he]
    have s := sum_swap (fun U : Finset V => if e.1 ∈ U ∧ e.2 ∉ U then 1 else 0) Y hij
      (Y i ∩ Y j) (Y i ∪ Y j)
    have a1 := hi.2.2 _ _ he
    have a2 := hj.2.2 _ _ he
    have l : ((if e.1 ∈ Y i ∩ Y j ∧ e.2 ∉ Y i ∩ Y j then 1 else 0) +
        if e.1 ∈ Y i ∪ Y j ∧ e.2 ∉ Y i ∪ Y j then 1 else 0) =
        (if e.1 ∈ Y i ∧ e.2 ∉ Y i then 1 else 0) + if e.1 ∈ Y j ∧ e.2 ∉ Y j then 1 else 0 := by
      simp only [mem_inter, mem_union]
      by_cases b1 : e.1 ∈ Y i <;> by_cases b2 : e.2 ∈ Y i <;> by_cases b3 : e.1 ∈ Y j <;>
        by_cases b4 : e.2 ∈ Y j <;> simp_all
    unfold cnt
    omega

/- ### Signs on a cross-free family -/

theorem sum_neg_one_pow : ∀ p : ℕ, (Even p ∧ ∑ l ∈ Icc 1 p, (-1 : ℤ) ^ l = 0) ∨
    (Odd p ∧ ∑ l ∈ Icc 1 p, (-1 : ℤ) ^ l = -1)
  | 0 => Or.inl ⟨Even.zero, by simp⟩
  | p + 1 => by
    rw [sum_Icc_succ_top (by omega)]
    rcases sum_neg_one_pow p with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inr ⟨h.add_one, by rw [e, h.add_one.neg_one_pow]; rfl⟩
    · exact Or.inl ⟨h.add_one, by rw [e, h.add_one.neg_one_pow]; rfl⟩

omit [Fintype V] in
/-- In a finite laminar family, the members that contain a point have depths `1, 2, …`. -/
theorem sum_depth {N : ℕ} (L : Fin N → Finset V)
    (hL : ∀ i j, L i ⊆ L j ∨ L j ⊆ L i ∨ Disjoint (L i) (L j)) :
    ∃ d : Fin N → ℕ, ∀ x, ∑ i with x ∈ L i, (-1 : ℤ) ^ d i = 0 ∨
      ∑ i with x ∈ L i, (-1 : ℤ) ^ d i = -1 := by
  classical
  let le : Fin N → Fin N → Prop := fun i j => L i ⊆ L j ∧ (L j ⊆ L i → i ≤ j)
  have hrefl : ∀ i, le i i := fun i => ⟨Subset.rfl, fun _ => le_rfl⟩
  have htrans : ∀ i j l, le i j → le j l → le i l := fun i j l h1 h2 =>
    ⟨h1.1.trans h2.1, fun h => (h1.2 (h2.1.trans h)).trans (h2.2 (h.trans h1.1))⟩
  have hanti : ∀ i j, le i j → le j i → i = j := fun i j h1 h2 =>
    le_antisymm (h1.2 h2.1) (h2.2 h1.1)
  refine ⟨fun i => (univ.filter (le i)).card, fun x => ?_⟩
  set P := univ.filter fun i => x ∈ L i with hP
  have htot : ∀ i ∈ P, ∀ j ∈ P, le i j ∨ le j i := by
    intro i hi j hj
    simp only [hP, mem_filter, mem_univ, true_and] at hi hj
    by_cases h1 : L i ⊆ L j <;> by_cases h2 : L j ⊆ L i
    · rcases le_total i j with h | h
      · exact Or.inl ⟨h1, fun _ => h⟩
      · exact Or.inr ⟨h2, fun _ => h⟩
    · exact Or.inl ⟨h1, fun h => absurd h h2⟩
    · exact Or.inr ⟨h2, fun h => absurd h h1⟩
    · rcases hL i j with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd hj (disjoint_left.1 h hi)
  have hlt : ∀ i j, le i j → i ≠ j → (univ.filter (le j)).card < (univ.filter (le i)).card := by
    intro i j h hne
    refine card_lt_card ⟨fun l hl => ?_, fun hs => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hl ⊢
      exact htrans _ _ _ h hl
    · have := hs (mem_filter.2 ⟨mem_univ i, hrefl i⟩)
      exact hne (hanti _ _ h (mem_filter.1 this).2)
  have hinj : Set.InjOn (fun i => (univ.filter (le i)).card) (P : Set (Fin N)) := by
    intro i hi j hj h
    by_contra hne
    rcases htot i hi j hj with h' | h'
    · exact (hlt _ _ h' hne).ne' h
    · exact (hlt _ _ h' (Ne.symm hne)).ne h
  have himg : P.image (fun i => (univ.filter (le i)).card) = Icc 1 P.card := by
    refine eq_of_subset_of_card_le (fun d hd => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hd
      refine mem_Icc.2 ⟨card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hrefl i⟩⟩, card_le_card ?_⟩
      intro j hj
      exact mem_filter.2 ⟨mem_univ j, (mem_filter.1 hj).2.1 (mem_filter.1 hi).2⟩
    · rw [card_image_of_injOn hinj, Nat.card_Icc]
      omega
  have hs : ∑ i ∈ P, (-1 : ℤ) ^ (univ.filter (le i)).card = ∑ l ∈ Icc 1 P.card, (-1 : ℤ) ^ l := by
    rw [← himg, sum_image hinj]
  rw [hs]
  rcases sum_neg_one_pow P.card with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- Signs on a cross-free family of shores, balanced on the shores left by any arc. -/
theorem signs {N : ℕ} (Y : Fin N → Finset V) (hY : ∀ i, Sh R (Y i))
    (hc : ∀ i j, Y i ⊆ Y j ∨ Y j ⊆ Y i ∨ Disjoint (Y i) (Y j) ∨ Y i ∪ Y j = univ) (r : V) :
    ∃ σ : Fin N → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ e : V × V, R e.1 e.2 → |∑ i, if e.1 ∈ Y i ∧ e.2 ∉ Y i then σ i else 0| ≤ 1 := by
  classical
  let L : Fin N → Finset V := fun i => if r ∈ Y i then (Y i)ᶜ else Y i
  have hmem : ∀ i x, x ∈ L i ↔ ((r ∈ Y i ∧ x ∉ Y i) ∨ (r ∉ Y i ∧ x ∈ Y i)) := by
    intro i x
    by_cases h : r ∈ Y i <;> simp [L, h]
  have hL : ∀ i j, L i ⊆ L j ∨ L j ⊆ L i ∨ Disjoint (L i) (L j) := by
    intro i j
    simp only [subset_iff, disjoint_left, hmem]
    by_cases hi : r ∈ Y i <;> by_cases hj : r ∈ Y j <;>
      simp only [hi, hj, true_and, false_and, or_false, false_or, not_true, not_false_iff]
    · rcases hc i j with h | h | h | h
      · exact Or.inr (Or.inl fun x hx hx' => hx (h hx'))
      · exact Or.inl fun x hx hx' => hx (h hx')
      · exact absurd hj (disjoint_left.1 h hi)
      · refine Or.inr (Or.inr fun x hx hx' => ?_)
        have := mem_union.1 (h ▸ mem_univ x)
        tauto
    · rcases hc i j with h | h | h | h
      · exact absurd (h hi) hj
      · exact Or.inr (Or.inr fun x hx hx' => hx (h hx'))
      · exact Or.inr (Or.inl fun x hx hx' => disjoint_left.1 h hx' hx)
      · refine Or.inl fun x hx => ?_
        have := mem_union.1 (h ▸ mem_univ x)
        tauto
    · rcases hc i j with h | h | h | h
      · exact Or.inr (Or.inr fun x hx hx' => hx' (h hx))
      · exact absurd (h hj) hi
      · exact Or.inl fun x hx hx' => disjoint_left.1 h hx hx'
      · refine Or.inr (Or.inl fun x hx => ?_)
        have := mem_union.1 (h ▸ mem_univ x)
        tauto
    · rcases hc i j with h | h | h | h
      · exact Or.inl fun x hx => h hx
      · exact Or.inr (Or.inl fun x hx => h hx)
      · exact Or.inr (Or.inr fun x hx hx' => disjoint_left.1 h hx hx')
      · have := mem_union.1 (h ▸ mem_univ r)
        tauto
  obtain ⟨d, hd⟩ := sum_depth L hL
  refine ⟨fun i => (if r ∈ Y i then -1 else 1) * (-1) ^ d i, fun i => ?_, fun e he => ?_⟩
  · rcases neg_one_pow_eq_or ℤ (d i) with h | h <;> by_cases hr : r ∈ Y i <;> simp [h, hr]
  have key : (∑ i, if e.1 ∈ Y i ∧ e.2 ∉ Y i then (if r ∈ Y i then -1 else 1) * (-1 : ℤ) ^ d i else 0)
      = ∑ i with e.1 ∈ L i, (-1 : ℤ) ^ d i - ∑ i with e.2 ∈ L i, (-1 : ℤ) ^ d i := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := (hY i).2.2 _ _ he
    simp only [hmem]
    by_cases b1 : e.1 ∈ Y i <;> by_cases b2 : e.2 ∈ Y i <;> by_cases b3 : r ∈ Y i <;> simp_all
  rw [key, abs_le]
  rcases hd e.1 with h1 | h1 <;> rcases hd e.2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- Half of a family of `2 m + 1` shores. -/
theorem halve {J : Finset (V × V)} (hJ : ∀ e ∈ J, R e.1 e.2) {m : ℕ} (c : V × V → ℕ)
    (X : Fin (m + 1 + m) → Finset V) (hX : ∀ i, Sh R (X i)) (h : ∀ e ∈ J, cnt X e ≤ 2 * c e) :
    Has R J c (m + 1) := by
  classical
  obtain ⟨Y, hY, hYX, hcf⟩ := uncross X hX
  obtain ⟨r, -⟩ := (hX ⟨0, by omega⟩).1
  obtain ⟨σ, hσ, hb⟩ := signs Y hY hcf r
  have hcard : (univ.filter fun i => σ i = 1).card + (univ.filter fun i => σ i = -1).card =
      m + 1 + m := by
    have : (univ.filter fun i => σ i = -1) = univ.filter fun i => ¬ σ i = 1 := by
      refine filter_congr fun i _ => ?_
      rcases hσ i with h | h <;> rw [h] <;> norm_num
    rw [this, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  obtain ⟨s, hs, hsc⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ m + 1 ≤ (univ.filter fun i => σ i = s).card := by
    rcases Nat.lt_or_ge m (univ.filter fun i => σ i = 1).card with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  let f := orderEmbOfCardLe _ hsc
  have hf : ∀ i, σ (f i) = s := fun i => (mem_filter.1 (orderEmbOfCardLe_mem _ hsc i)).2
  refine ⟨fun i => Y (f i), fun i => hY _, fun e he => ?_⟩
  have h1 : cnt (fun i => Y (f i)) e ≤
      ∑ i, if e.1 ∈ Y i ∧ e.2 ∉ Y i then (if σ i = s then 1 else 0) else 0 := by
    have : cnt (fun i => Y (f i)) e =
        ∑ i ∈ univ.map f.toEmbedding, if e.1 ∈ Y i ∧ e.2 ∉ Y i then (if σ i = s then 1 else 0) else 0 := by
      rw [sum_map]
      refine sum_congr rfl fun i _ => ?_
      simp [hf i]
    rw [this]
    exact sum_le_sum_of_subset (subset_univ _)
  have h2 : 2 * ((∑ i, if e.1 ∈ Y i ∧ e.2 ∉ Y i then (if σ i = s then 1 else 0) else 0 : ℕ) : ℤ) =
      (cnt Y e : ℤ) + s * ∑ i, if e.1 ∈ Y i ∧ e.2 ∉ Y i then σ i else 0 := by
    unfold cnt
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases b : e.1 ∈ Y i ∧ e.2 ∉ Y i
    · rw [ite_eq_left b, ite_eq_left b, ite_eq_left b]
      rcases hs with rfl | rfl <;> rcases hσ i with h | h <;> rw [h] <;> norm_num
    · rw [ite_eq_right b, ite_eq_right b, ite_eq_right b]
      simp
  have h3 := abs_le.1 (hb e (hJ e he))
  have h4 := h e he
  rw [← hYX e (hJ e he)] at h4
  rcases hs with rfl | rfl <;> omega

/- ### The theorem -/

omit [Fintype V] in
theorem cnt_append {a b : ℕ} (X : Fin a → Finset V) (Y : Fin b → Finset V) (e : V × V) :
    cnt (Fin.append X Y) e = cnt X e + cnt Y e := by
  simp only [cnt, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem ly : ∀ (n : ℕ) (R : V → V → Prop) (J : Finset (V × V)), J.card = n →
    (∀ e ∈ J, R e.1 e.2) → ∀ k : ℕ,
    (∀ T ⊆ J, (∀ U, Sh R U → ∃ e ∈ T, e.1 ∈ U ∧ e.2 ∉ U) → k ≤ T.card) →
    Has R J (fun _ => 1) k := by
  intro n
  induction n with
  | zero =>
    intro R J hn _ k h
    obtain rfl := card_eq_zero.1 hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
    obtain ⟨U, hU⟩ : ∃ U, Sh R U := by
      by_contra hc
      push Not at hc
      have := h ∅ Subset.rfl fun U hU => absurd hU (hc U)
      simp at this
      omega
    exact ⟨fun _ => U, fun _ => hU, by simp⟩
  | succ n ih =>
    intro R J hn hJ k h
    obtain _ | m := k
    · exact ⟨fun i => i.elim0, fun i => i.elim0, fun e _ => by simp [cnt]⟩
    classical
    by_contra hno
    -- the induction hypothesis for the contraction of `b`
    have con : ∀ b ∈ J, ∃ X : Fin m → Finset V, (∀ i, Sh R (X i)) ∧ (∀ e ∈ J, cnt X e ≤ 1) ∧
        cnt X b = 0 := by
      intro b hb
      obtain ⟨X, hX, hXJ⟩ := ih (fun u v => R u v ∨ (u = b.2 ∧ v = b.1)) (J.erase b)
        (by rw [card_erase_of_mem hb, hn]; rfl) (fun e he => Or.inl (hJ e (mem_of_mem_erase he))) m
        (by
          intro T hT hd
          have := h (insert b T) (insert_subset hb (hT.trans (erase_subset _ _))) (by
            intro U hU
            by_cases hbU : b.1 ∈ U ∧ b.2 ∉ U
            · exact ⟨b, mem_insert_self _ _, hbU⟩
            · obtain ⟨e, he, heU⟩ := hd U ⟨hU.1, hU.2.1, by
                rintro u v (huv | ⟨rfl, rfl⟩) hv
                · exact hU.2.2 u v huv hv
                · by_contra hc
                  exact hbU ⟨hv, hc⟩⟩
              exact ⟨e, mem_insert_of_mem he, heU⟩)
          have := card_insert_le b T
          omega)
      have hb0 : cnt X b = 0 := by
        refine sum_eq_zero fun i _ => ?_
        rw [ite_eq_right]
        exact fun hc => hc.2 ((hX i).2.2 b.2 b.1 (Or.inr ⟨rfl, rfl⟩) hc.1)
      refine ⟨X, fun i => ⟨(hX i).1, (hX i).2.1, fun u v huv => (hX i).2.2 u v (Or.inl huv)⟩,
        fun e he => ?_, hb0⟩
      by_cases hebb : e = b
      · rw [hebb, hb0]; exact Nat.zero_le _
      · exact hXJ e (mem_erase.2 ⟨hebb, he⟩)
    obtain ⟨U, hU⟩ : ∃ U, Sh R U := by
      by_contra hc
      push Not at hc
      have := h ∅ (empty_subset _) fun U hU => absurd hU (hc U)
      simp at this
    -- a maximal set of arcs that may be used twice
    obtain ⟨B, hB, hmax⟩ := exists_max_image
      (J.powerset.filter fun B => ¬ Has R J (fun e => if e ∈ B then 2 else 1) (m + 1)) card
      ⟨∅, by simpa using hno⟩
    simp only [mem_filter, mem_powerset] at hB hmax
    obtain ⟨b, hbJ, hbB⟩ : ∃ b ∈ J, b ∉ B := by
      by_contra hc
      push Not at hc
      obtain ⟨b, hb⟩ : J.Nonempty := card_pos.1 (by omega)
      obtain ⟨X, hX, hXJ, -⟩ := con b hb
      refine hB.2 ⟨Fin.cons U X, fun i => ?_, fun e he => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hU
        · simpa using hX i
      · have := hXJ e he
        simp only [cnt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hc e he, ite_true] at this ⊢
        split_ifs <;> omega
    obtain ⟨Y, hY, hYJ⟩ : Has R J (fun e => if e ∈ insert b B then 2 else 1) (m + 1) := by
      by_contra hc
      have := hmax (insert b B) ⟨insert_subset hbJ hB.1, hc⟩
      rw [card_insert_of_notMem hbB] at this
      omega
    obtain ⟨X, hX, hXJ, hXb⟩ := con b hbJ
    refine hB.2 (halve hJ _ (Fin.append Y X) (fun i => ?_) fun e he => ?_)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hY i
      · simpa using hX i
    · rw [cnt_append]
      have h1 := hYJ e he
      have h2 := hXJ e he
      by_cases heb : e = b
      · subst heb
        simp only [mem_insert_self, ite_true, hbB, ite_false] at h1 ⊢
        omega
      · simp only [mem_insert, heb, false_or] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega

open WoodallConjecture in
/-- **The Lucchesi–Younger theorem.** -/
theorem lucchesi_younger {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (h : ∀ J, IsDijoin G J → k ≤ J.ncard) :
    ∃ X : Fin k → Set V, (∀ i, IsDicutShore G (X i)) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ outArcs G (X i)) := by
  classical
  obtain ⟨X, hX, hXJ⟩ := ly _ G.Adj (univ.filter fun e : V × V => G.Adj e.1 e.2) rfl
    (fun e he => (mem_filter.1 he).2) k (by
      intro T hT hd
      rw [← Set.ncard_coe_finset]
      refine h _ ⟨fun e he => (mem_filter.1 (hT he)).2, fun U hU => ?_⟩
      have hSh : Sh G.Adj U.toFinset := by
        refine ⟨by simpa using hU.1, fun hc => ?_, fun u v huv hv => ?_⟩
        · obtain ⟨x, hx⟩ := hU.2.1
          exact hx (Set.mem_toFinset.1 (hc ▸ mem_univ x))
        · simpa using hU.2.2 u v huv (by simpa using hv)
      obtain ⟨e, he, h1, h2⟩ := hd _ hSh
      exact ⟨e, he, (mem_filter.1 (hT he)).2, by simpa using h1, by simpa using h2⟩)
  refine ⟨fun i => (X i : Set V), fun i => ⟨by simpa using (hX i).1, ?_, fun u v huv hv => ?_⟩,
    fun i j hij => Set.disjoint_left.2 fun e hi hj => ?_⟩
  · by_contra hc
    exact (hX i).2.1 (by simpa [Set.not_nonempty_iff_eq_empty] using hc)
  · exact (hX i).2.2 u v huv hv
  · have h1 : cnt X e ≤ 1 := hXJ e (mem_filter.2 ⟨mem_univ e, hi.1⟩)
    have h2 : ∑ l ∈ {i, j}, (if e.1 ∈ X l ∧ e.2 ∉ X l then 1 else 0) ≤ cnt X e :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair hij, ite_eq_left ⟨by simpa using hi.2.1, by simpa using hi.2.2⟩,
      ite_eq_left ⟨by simpa using hj.2.1, by simpa using hj.2.2⟩] at h2
    omega

end LucchesiYounger

namespace WoodallConjecture

/-- **The Lucchesi–Younger theorem.** If every dijoin of a finite digraph has at least $k$ arcs,
then there are $k$ directed cuts with pairwise disjoint arc sets [LY78]. If the digraph is not
weakly connected there is no dijoin, and the conclusion holds by repeating an empty dicut. -/
theorem woodall_conjecture.variants.lucchesi_younger {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (h : ∀ J, IsDijoin G J → k ≤ J.ncard) :
    ∃ X : Fin k → Set V, (∀ i, IsDicutShore G (X i)) ∧
      Pairwise (Disjoint on fun i ↦ outArcs G (X i)) := by
  exact LucchesiYounger.lucchesi_younger G k h

end WoodallConjecture

end
