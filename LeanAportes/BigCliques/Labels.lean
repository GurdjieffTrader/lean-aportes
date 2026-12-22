/-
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
public import LeanAportes.BigCliques.Minimal
public import LeanAportes.BigCliques.Transitivity

/-!
# Labels

The components of the parts carry labels, so that a component keeps its name when a vertex enters or
leaves it. These are the clubs of Cranston and Rabern.
-/

@[expose] public section

open Finset

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {L : Type*} [DecidableEq L] {part : L → Fin 4}

/-- The vertices with label `Y`. -/
def fib (l : V → L) (Y : L) : Finset V := univ.filter (fun a => l a = Y)

omit [DecidableEq V] in
@[simp] lemma mem_fib {l : V → L} {Y : L} {a : V} : a ∈ fib l Y ↔ l a = Y := by simp [fib]

/-- The fibre of `Y` is a clique of `n` vertices. -/
def Clq (G : SimpleGraph V) (l : V → L) (Y : L) (n : ℕ) : Prop :=
  #(fib l Y) = n ∧ ∀ a b, l a = Y → l b = Y → a ≠ b → G.Adj a b

/-- Every vertex with label `X` is adjacent to every vertex with label `Y`. -/
def Joined (G : SimpleGraph V) (l : V → L) (X Y : L) : Prop :=
  ∀ a b, l a = X → l b = Y → G.Adj a b

/-- A configuration: the labels agree with the parts and the fibre of `X` is the active `K₄`. -/
structure Conf (G : SimpleGraph V) [DecidableRel G.Adj] (part : L → Fin 4) (l : V → L) (X : L) :
    Prop where
  good : ∀ a, l a = X → Good G (part ∘ l) a
  adj : ∀ a b, G.Adj a b → part (l a) = part (l b) → l a = l b
  conn : ∀ (S : Finset V) (Y : L), S.Nonempty → (∀ a ∈ S, l a = Y) →
    (∀ a ∈ S, ∀ b, l b = Y → G.Adj a b → b ∈ S) → ∀ b, l b = Y → b ∈ S
  act : Clq G l X 4

lemma Conf.full {l : V → L} {X : L} (h : Conf G part l X) {Y : L} {n : ℕ} (hY : Clq G l Y n) :
    Full G (part ∘ l) (part Y) (fib l Y) n where
  card := hY.1
  clique a ha b hb hab := hY.2 a b (mem_fib.1 ha) (mem_fib.1 hb) hab
  part a ha := by simp [mem_fib.1 ha]
  closed a ha b hb hab := by
    rw [mem_fib] at ha ⊢
    rw [← ha]
    exact (h.adj a b hab (by rw [ha]; exact hb.symm)).symm

/-- One move: `u` leaves the active `K₄` for a part where it has three neighbours. -/
lemma Conf.step (hB : Brooks3 V) (hG : ¬ G.Colorable 12) {l : V → L} {X : L}
    (h : Conf G part l X) {u : V} (hu : l u = X) {i : Fin 4} (hi : part X ≠ i)
    (h3 : #(nb G (part ∘ l) u i) = 3) :
    ∃ Y, part Y = i ∧ fib l Y = nb G (part ∘ l) u i ∧ Clq G l Y 3 ∧
      Conf G part (Function.update l u Y) Y := by
  have hpu : (part ∘ l) u ≠ i := by simpa [hu] using hi
  obtain ⟨hT, hA, hAg⟩ := (h.good u hu).target hB hG hpu h3
  obtain ⟨t, ht⟩ : (nb G (part ∘ l) u i).Nonempty := card_pos.1 (by omega)
  have hYi : part (l t) = i := (mem_nb.1 ht).2
  have hsame : ∀ a ∈ nb G (part ∘ l) u i, l a = l t := by
    intro a ha
    by_cases hat : a = t
    · rw [hat]
    · exact h.adj a t (hT.clique a ha t ht hat) ((mem_nb.1 ha).2.trans hYi.symm)
  have hfib : fib l (l t) = nb G (part ∘ l) u i := by
    ext b
    rw [mem_fib]
    refine ⟨fun hb => h.conn _ (l t) ⟨t, ht⟩ hsame (fun a ha b hb hab => ?_) b hb, hsame b⟩
    exact hT.closed a ha b (by simp only [Function.comp_apply]; rw [hb]; exact hYi) hab
  have hYX : l t ≠ X := fun e => hi (by rw [← e]; exact hYi)
  have hp : part ∘ Function.update l u (l t) = Function.update (part ∘ l) u i := by
    ext a
    by_cases hau : a = u
    · subst hau; simp [hYi]
    · simp [Function.update_of_ne hau]
  have hfib' : ∀ a, Function.update l u (l t) a = l t ↔ a ∈ insert u (nb G (part ∘ l) u i) := by
    intro a
    by_cases hau : a = u
    · subst hau; simp
    · rw [Function.update_of_ne hau, mem_insert, ← hfib, mem_fib]; simp [hau]
  refine ⟨l t, hYi, hfib, ⟨by rw [hfib, h3], fun a b ha hb hab => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hT.clique a (hfib ▸ mem_fib.2 ha) b (hfib ▸ mem_fib.2 hb) hab
  · intro a ha
    rw [hp]; exact hAg a ((hfib' a).1 ha)
  · intro a b hab hpab
    by_cases hau : a = u
    · subst hau
      have hba : b ≠ a := hab.ne'
      rw [Function.update_self, Function.update_of_ne hba] at hpab ⊢
      exact (hsame b (mem_nb.2 ⟨hab, hpab.symm.trans hYi⟩)).symm
    · by_cases hbu : b = u
      · subst hbu
        rw [Function.update_self, Function.update_of_ne hau] at hpab ⊢
        exact hsame a (mem_nb.2 ⟨hab.symm, hpab.trans hYi⟩)
      · rw [Function.update_of_ne hau, Function.update_of_ne hbu] at hpab ⊢
        exact h.adj a b hab hpab
  · intro S Z hS hSZ hcl b hb
    -- if the new fibre is a clique, there is nothing to prove
    have clique_case : (∀ a b, Function.update l u (l t) a = Z →
        Function.update l u (l t) b = Z → a ≠ b → G.Adj a b) → b ∈ S := by
      intro hc
      obtain ⟨s, hs⟩ := hS
      by_cases hsb : s = b
      · exact hsb ▸ hs
      · exact hcl s hs b hb (hc s b (hSZ s hs) hb hsb)
    by_cases hZY : Z = l t
    · refine clique_case fun a b ha hb hab => ?_
      rw [hZY] at ha hb
      exact hA.clique a ((hfib' a).1 ha) b ((hfib' b).1 hb) hab
    by_cases hZX : Z = X
    · refine clique_case fun a b ha hb hab => ?_
      have hau : a ≠ u := by
        rintro rfl; rw [Function.update_self] at ha; exact hZY ha.symm
      have hbu : b ≠ u := by
        rintro rfl; rw [Function.update_self] at hb; exact hZY hb.symm
      rw [Function.update_of_ne hau] at ha
      rw [Function.update_of_ne hbu] at hb
      exact h.act.2 a b (ha.trans hZX) (hb.trans hZX) hab
    · have hne : ∀ a, Function.update l u (l t) a = Z → a ≠ u := by
        rintro a ha rfl; rw [Function.update_self] at ha; exact hZY ha.symm
      have hneo : ∀ a, l a = Z → a ≠ u := by
        rintro a ha rfl; exact hZX (ha.symm.trans hu)
      refine h.conn S Z hS (fun a ha => ?_) (fun a ha b hb hab => ?_) b ?_
      · have := hSZ a ha
        rwa [Function.update_of_ne (hne a this)] at this
      · exact hcl a ha b (by rw [Function.update_of_ne (hneo b hb)]; exact hb) hab
      · rwa [Function.update_of_ne (hne b hb)] at hb
  · constructor
    · have : fib (Function.update l u (l t)) (l t) = insert u (nb G (part ∘ l) u i) := by
        ext a; rw [mem_fib, hfib']
      rw [this]; exact hA.card
    · intro a b ha hb hab
      exact hA.clique a ((hfib' a).1 ha) b ((hfib' b).1 hb) hab

/-- Lemma 6 (a) with labels. -/
lemma Conf.six_a (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {l : V → L} {X Y : L}
    (h : Conf G part l X) (hY : Clq G l Y 3) (hXY : part X ≠ part Y) {x y₁ y₂ : V} (hx : l x = X)
    (h1 : l y₁ = Y) (h2 : l y₂ = Y) (h12 : y₁ ≠ y₂) (a1 : G.Adj x y₁) (a2 : G.Adj x y₂) :
    ∀ y, l y = Y → G.Adj x y := by
  intro y hy
  refine triangle hG hd (h.good x hx).state (h.full hY) (by simpa [hx] using hXY) ?_ y
    (mem_fib.2 hy)
  exact one_lt_card.2 ⟨y₁, by simp [h1, a1], y₂, by simp [h2, a2], h12⟩

/-- Lemma 6 (b) with labels. -/
lemma Conf.six_b (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {l : V → L} {X Y : L}
    (h : Conf G part l X) (hY : Clq G l Y 3) (hXY : part X ≠ part Y) {x y₁ y₂ : V} (hx : l x = X)
    (h1 : l y₁ = Y) (h2 : l y₂ = Y) (h12 : y₁ ≠ y₂) (a1 : G.Adj x y₁) (a2 : G.Adj x y₂)
    {y x₁ x₂ : V} (hy : l y = Y) (g1 : l x₁ = X) (g2 : l x₂ = X) (g12 : x₁ ≠ x₂) (n1 : x₁ ≠ x)
    (n2 : x₂ ≠ x) (b1 : G.Adj y x₁) (b2 : G.Adj y x₂) : ∀ a, l a = X → G.Adj y a := by
  intro a ha
  refine joined_of_two hG hd hXY.symm (h.full h.act) (h.full hY) (mem_fib.2 hx)
    (h.good x hx).state (mem_fib.2 hy) ?_ ?_ a (mem_fib.2 ha)
  · exact one_lt_card.2 ⟨y₁, by simp [h1, a1], y₂, by simp [h2, a2], h12⟩
  · exact one_lt_card.2 ⟨x₁, by simp [g1, b1, n1], x₂, by simp [g2, b2, n2], g12⟩

/-- If the active `K₄` without `u` is joined to `Y`, then all of it is. -/
lemma Conf.extend_joined (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {l : V → L}
    {X Y : L} (h : Conf G part l X) (hY : Clq G l Y 3) (hXY : part X ≠ part Y) {u : V}
    (hu : l u = X) (hj : ∀ a, l a = X → a ≠ u → ∀ y, l y = Y → G.Adj a y) :
    Joined G l X Y := by
  have hc : #((fib l X).erase u) = 3 := by rw [card_erase_of_mem (mem_fib.2 hu), h.act.1]
  obtain ⟨x, x₁, x₂, n1, n2, g12, hE⟩ := card_eq_three.1 hc
  have m : ∀ a, a = x ∨ a = x₁ ∨ a = x₂ → l a = X ∧ a ≠ u := by
    intro a ha
    have : a ∈ (fib l X).erase u := by rw [hE]; simpa using ha
    exact ⟨mem_fib.1 (mem_of_mem_erase this), ne_of_mem_erase this⟩
  obtain ⟨y₁, y₂, y₃, h12, -, -, hYe⟩ := card_eq_three.1 hY.1
  have h1 : l y₁ = Y := mem_fib.1 (by rw [hYe]; simp)
  have h2 : l y₂ = Y := mem_fib.1 (by rw [hYe]; simp)
  have mx := m x (by simp)
  have m1 := m x₁ (by simp)
  have m2 := m x₂ (by simp)
  intro a y ha hy
  exact (h.six_b hG hd hY hXY mx.1 h1 h2 h12 (hj x mx.1 mx.2 _ h1) (hj x mx.1 mx.2 _ h2) hy
    m1.1 m2.1 g12 n1.symm n2.symm (hj x₁ m1.1 m1.2 y hy).symm (hj x₂ m2.1 m2.2 y hy).symm a
    ha).symm

end BigCliques

end
