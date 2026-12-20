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

/-! The definitions `WoodallConjecture.IsDicutShore`, `WoodallConjecture.outArcs` and
`WoodallConjecture.IsDijoin` and the statement `woodall_conjecture.variants.edmonds_giles_false` are copied
verbatim from google-deepmind/formal-conjectures (commit e688457d9),
FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [Sc80] A. Schrijver, *A counterexample to a conjecture of Edmonds and Giles*,
  Discrete Math. 32 (1980), 213-214.
* [CEKSS16] M. Chudnovsky, K. Edwards, R. Kim, A. Scott and P. Seymour, *Disjoint dijoins*,
  J. Combin. Theory Ser. B 120 (2016), 18-35, arXiv:1412.1415. -/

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
# The Edmonds-Giles conjecture is false

Schrijver (Discrete Math. 32, 1980) found a digraph with a set `S` of arcs that meets every directed cut
at least twice and does not contain two disjoint dijoins.

The digraph used here has the vertices `a i, b i, c i, d i` for `i` modulo 3, coded as `4 i`, `4 i + 1`,
`4 i + 2`, `4 i + 3`. The set `S` consists of the three paths `a i → b i ← c i → d i`, and the other
arcs are `a i → b (i + 2)`, `c i → a (i + 1)`, `c i → d (i + 2)` and `d i → b (i + 1)`.

In two disjoint dijoins contained in `S`, the arcs of each path alternate, because `b i` is a sink and
`c i` is a source and each of them has two arcs in `S`. That leaves two choices for each path. Four more
directed cuts, with three arcs of `S` each, rule out the eight combinations.
-/

namespace EdmondsGiles

open WoodallConjecture

/-- The three paths `a i → b i ← c i → d i`. -/
def S : Finset (Fin 12 × Fin 12) :=
  {(0, 1), (2, 1), (2, 3), (4, 5), (6, 5), (6, 7), (8, 9), (10, 9), (10, 11)}

/-- The arcs outside `S`. -/
def T : Finset (Fin 12 × Fin 12) :=
  {(0, 9), (4, 1), (8, 5), (2, 4), (6, 8), (10, 0), (2, 11), (6, 3), (10, 7), (3, 5), (7, 9), (11, 1)}

/-- The digraph. -/
def G : Digraph (Fin 12) where
  Adj u v := (u, v) ∈ S ∪ T

/-- Every directed cut has two arcs in `S`, as a statement about membership vectors. -/
theorem two_le_bool : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : Bool,
    (
      (!x₁ || x₀) && (!x₁ || x₂) && (!x₃ || x₂) && (!x₅ || x₄) && (!x₅ || x₆) && (!x₇ || x₆) &&
      (!x₉ || x₈) && (!x₉ || x₁₀) && (!x₁₁ || x₁₀) && (!x₉ || x₀) && (!x₁ || x₄) &&
      (!x₅ || x₈) && (!x₄ || x₂) && (!x₈ || x₆) && (!x₀ || x₁₀) && (!x₁₁ || x₂) && (!x₃ || x₆) &&
      (!x₇ || x₁₀) && (!x₅ || x₃) && (!x₉ || x₇) && (!x₁ || x₁₁)) = true →
    (
      x₀ || x₁ || x₂ || x₃ || x₄ || x₅ || x₆ || x₇ || x₈ || x₉ || x₁₀ || x₁₁) = true →
    (
      x₀ && x₁ && x₂ && x₃ && x₄ && x₅ && x₆ && x₇ && x₈ && x₉ && x₁₀ && x₁₁) = false →
    2 ≤
      (x₀ && !x₁).toNat + (x₂ && !x₁).toNat + (x₂ && !x₃).toNat + (x₄ && !x₅).toNat +
      (x₆ && !x₅).toNat + (x₆ && !x₇).toNat + (x₈ && !x₉).toNat + (x₁₀ && !x₉).toNat +
      (x₁₀ && !x₁₁).toNat := by
  decide +kernel

theorem two_le (X : Set (Fin 12)) (hX : IsDicutShore G X) :
    2 ≤ ((S : Set (Fin 12 × Fin 12)) ∩ outArcs G X).ncard := by
  classical
  obtain ⟨f, rfl⟩ : ∃ f : Fin 12 → Bool, X = {v | f v = true} :=
    ⟨fun v => decide (v ∈ X), by ext v; simp⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hc⟩ := hX
  have h1 : ∀ e ∈ S ∪ T, (!f e.2 || f e.1) = true := by
    intro e he
    have := hc e.1 e.2 he
    simp only [Set.mem_ofPred_eq] at this
    cases h : f e.2 <;> simp_all
  have h := two_le_bool (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11)
    (by
      simp only [Bool.and_eq_true]
      repeat' apply And.intro
      all_goals first
        | exact h1 (0, 1) (by decide)
        | exact h1 (2, 1) (by decide)
        | exact h1 (2, 3) (by decide)
        | exact h1 (4, 5) (by decide)
        | exact h1 (6, 5) (by decide)
        | exact h1 (6, 7) (by decide)
        | exact h1 (8, 9) (by decide)
        | exact h1 (10, 9) (by decide)
        | exact h1 (10, 11) (by decide)
        | exact h1 (0, 9) (by decide)
        | exact h1 (4, 1) (by decide)
        | exact h1 (8, 5) (by decide)
        | exact h1 (2, 4) (by decide)
        | exact h1 (6, 8) (by decide)
        | exact h1 (10, 0) (by decide)
        | exact h1 (2, 11) (by decide)
        | exact h1 (6, 3) (by decide)
        | exact h1 (10, 7) (by decide)
        | exact h1 (3, 5) (by decide)
        | exact h1 (7, 9) (by decide)
        | exact h1 (11, 1) (by decide))
    (by
      by_contra hn
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hn
      have : f x = true := hx
      fin_cases x <;> simp_all)
    (by
      by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have : ¬ f y = true := hy
      fin_cases y <;> simp_all)
  refine h.trans (le_of_eq ?_)
  have e : ((S : Set (Fin 12 × Fin 12)) ∩ outArcs G {v | f v = true}) =
      ((S.filter fun e => (f e.1 && !f e.2) = true : Finset (Fin 12 × Fin 12)) :
        Set (Fin 12 × Fin 12)) := by
    ext e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, outArcs, Set.mem_inter_iff, Finset.mem_coe,
      Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true]
    exact ⟨fun ⟨a, _, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, Finset.mem_union_left _ a, b, c⟩⟩
  rw [e, Set.ncard_coe_finset, Finset.card_filter]
  have b : ∀ c : Bool, (if c = true then 1 else 0) = c.toNat := by decide
  simp only [b]
  simp [S, Finset.sum_insert, add_assoc]

/-- A dijoin inside `S` meets the arcs of `S` that leave a given shore. -/
theorem meets {J : Set (Fin 12 × Fin 12)} (hJ : IsDijoin G J) (hJS : J ⊆ (S : Set (Fin 12 × Fin 12)))
    (U : Finset (Fin 12)) (C : Finset (Fin 12 × Fin 12)) (h0 : U.Nonempty) (h1 : Uᶜ.Nonempty)
    (hc : ∀ e ∈ S ∪ T, e.2 ∈ U → e.1 ∈ U) (hC : S.filter (fun e => e.1 ∈ U ∧ e.2 ∉ U) = C) :
    ∃ e ∈ C, e ∈ J := by
  obtain ⟨e, he, -, h2, h3⟩ := hJ.2 (U : Set (Fin 12)) ⟨Finset.coe_nonempty.2 h0, by
    rw [← Finset.coe_compl]; exact Finset.coe_nonempty.2 h1, fun u v huv hv => hc (u, v) huv hv⟩
  exact ⟨e, hC ▸ Finset.mem_filter.2 ⟨hJS he, h2, h3⟩, he⟩

theorem alternate {p q r p' q' r' : Prop} (h₁ : p → p' → False) (h₂ : q → q' → False)
    (h₃ : r → r' → False) (a : p ∨ q) (b : q ∨ r) (c : p' ∨ q') (d : q' ∨ r') :
    (p ∧ ¬ p' ∧ ¬ q ∧ q' ∧ r ∧ ¬ r') ∨ (¬ p ∧ p' ∧ q ∧ ¬ q' ∧ ¬ r ∧ r') := by
  by_cases hq : q
  · have hq' : ¬ q' := h₂ hq
    have hp' := c.resolve_right hq'
    have hr' := d.resolve_left hq'
    exact Or.inr ⟨fun h => h₁ h hp', hp', hq, hq', fun h => h₃ h hr', hr'⟩
  · have hp := a.resolve_right hq
    have hr := b.resolve_left hq
    have hq' := c.resolve_left (h₁ hp)
    exact Or.inl ⟨hp, h₁ hp, hq, hq', hr, h₃ hr⟩

theorem not_two_dijoins : ¬ ∃ J₁ J₂ : Set (Fin 12 × Fin 12), J₁ ⊆ (S : Set (Fin 12 × Fin 12)) ∧
    J₂ ⊆ (S : Set (Fin 12 × Fin 12)) ∧ Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧ IsDijoin G J₂ := by
  rintro ⟨J₁, J₂, s₁, s₂, hd, h₁, h₂⟩
  have dis : ∀ e, e ∈ J₁ → e ∈ J₂ → False := fun e a b => Set.disjoint_left.1 hd a b
  -- the ten cuts
  have cuts : ∀ J, IsDijoin G J → J ⊆ (S : Set (Fin 12 × Fin 12)) →
      (((0, 1) ∈ J ∨ (2, 1) ∈ J) ∧ ((2, 1) ∈ J ∨ (2, 3) ∈ J) ∧
       ((4, 5) ∈ J ∨ (6, 5) ∈ J) ∧ ((6, 5) ∈ J ∨ (6, 7) ∈ J) ∧
       ((8, 9) ∈ J ∨ (10, 9) ∈ J) ∧ ((10, 9) ∈ J ∨ (10, 11) ∈ J)) ∧
      ((0, 1) ∈ J ∨ (6, 5) ∈ J ∨ (10, 11) ∈ J) ∧ ((2, 1) ∈ J ∨ (6, 5) ∈ J ∨ (10, 9) ∈ J) ∧
      ((2, 1) ∈ J ∨ (6, 7) ∈ J ∨ (8, 9) ∈ J) ∧ ((2, 3) ∈ J ∨ (4, 5) ∈ J ∨ (10, 9) ∈ J) := by
    intro J hJ hS
    have c₁ := meets hJ hS {1}ᶜ
      {(0, 1), (2, 1)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₂ := meets hJ hS {2}
      {(2, 1), (2, 3)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₃ := meets hJ hS {5}ᶜ
      {(4, 5), (6, 5)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₄ := meets hJ hS {6}
      {(6, 5), (6, 7)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₅ := meets hJ hS {9}ᶜ
      {(8, 9), (10, 9)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₆ := meets hJ hS {10}
      {(10, 9), (10, 11)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₇ := meets hJ hS {0, 6, 7, 8, 9, 10}
      {(0, 1), (6, 5), (10, 11)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₈ := meets hJ hS {2, 3, 6, 7, 10, 11}
      {(2, 1), (6, 5), (10, 9)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₉ := meets hJ hS {2, 3, 4, 5, 6, 8}
      {(2, 1), (6, 7), (8, 9)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have c₀ := meets hJ hS {0, 1, 2, 4, 10, 11}
      {(2, 3), (4, 5), (10, 9)}
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₀
    exact ⟨⟨c₁, c₂, c₃, c₄, c₅, c₆⟩, c₇, c₈, c₉, c₀⟩
  obtain ⟨⟨p₁, p₂, p₃, p₄, p₅, p₆⟩, p₇, p₈, p₉, p₀⟩ := cuts J₁ h₁ s₁
  obtain ⟨⟨q₁, q₂, q₃, q₄, q₅, q₆⟩, q₇, q₈, q₉, q₀⟩ := cuts J₂ h₂ s₂
  -- on each path the two dijoins alternate
  have alt : ∀ e f g, (e ∈ J₁ ∨ f ∈ J₁) → (f ∈ J₁ ∨ g ∈ J₁) → (e ∈ J₂ ∨ f ∈ J₂) → (f ∈ J₂ ∨ g ∈ J₂) →
      (e ∈ J₁ ∧ e ∉ J₂ ∧ f ∉ J₁ ∧ f ∈ J₂ ∧ g ∈ J₁ ∧ g ∉ J₂) ∨
      (e ∉ J₁ ∧ e ∈ J₂ ∧ f ∈ J₁ ∧ f ∉ J₂ ∧ g ∉ J₁ ∧ g ∈ J₂) :=
    fun e f g => alternate (dis e) (dis f) (dis g)
  rcases alt _ _ _ p₁ p₂ q₁ q₂ with ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ | ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ <;>
    rcases alt _ _ _ p₃ p₄ q₃ q₄ with ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ | ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ <;>
    rcases alt _ _ _ p₅ p₆ q₅ q₆ with ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ | ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ <;>
    simp_all only [or_false, false_or, or_self]

/-- **Schrijver:** the conjecture of Edmonds and Giles is false. -/
theorem edmonds_giles_false : ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (S : Set (V × V)),
    (∀ e ∈ S, G.Adj e.1 e.2) ∧ (∀ X, IsDicutShore G X → 2 ≤ (S ∩ outArcs G X).ncard) ∧
    ¬ ∃ J₁ J₂ : Set (V × V), J₁ ⊆ S ∧ J₂ ⊆ S ∧ Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧ IsDijoin G J₂ :=
  ⟨Fin 12, inferInstance, G, S, fun _ he => Finset.mem_union_left _ he, two_le, not_two_dijoins⟩

end EdmondsGiles

namespace WoodallConjecture

/-- **The Edmonds–Giles conjecture is false.** There is a digraph with a set $S$ of arcs meeting
every directed cut in at least two arcs such that $S$ does not contain two disjoint dijoins
[Sc80]; see also [CEKSS16]. Schrijver's example has no parallel arcs after subdividing each arc
and putting both halves of each arc of $S$ into the new set. -/
theorem woodall_conjecture.variants.edmonds_giles_false :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (S : Set (V × V)),
      (∀ e ∈ S, G.Adj e.1 e.2) ∧ (∀ X, IsDicutShore G X → 2 ≤ (S ∩ outArcs G X).ncard) ∧
      ¬ ∃ J₁ J₂ : Set (V × V), J₁ ⊆ S ∧ J₂ ⊆ S ∧ Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧
        IsDijoin G J₂ := by
  exact EdmondsGiles.edmonds_giles_false

end WoodallConjecture

end
