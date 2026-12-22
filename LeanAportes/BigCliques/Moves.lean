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
public import LeanAportes.BigCliques.Labels

/-!
# Sequences of moves

A run is a sequence of moves. In each one a vertex of the active `K₄` that has not moved before goes to a
triangle that the `K₄` is not joined to. Lemma 7 (joins are inherited backwards) and Lemma 9 (no label is
active four times, so the active `K₄` always has a vertex that has not moved).
-/

@[expose] public section

open Finset

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {L : Type*} [DecidableEq L] {part : L → Fin 4}

/-- A sequence of `n` allowed moves. -/
structure Run (G : SimpleGraph V) [DecidableRel G.Adj] (part : L → Fin 4) (n : ℕ)
    (l : ℕ → V → L) (X : ℕ → L) (u : ℕ → V) : Prop where
  conf : ∀ t ≤ n, Conf G part (l t) (X t)
  mem : ∀ t < n, l t (u t) = X t
  step : ∀ t < n, l (t + 1) = Function.update (l t) (u t) (X (t + 1))
  ne : ∀ t < n, part (X t) ≠ part (X (t + 1))
  tri : ∀ t < n, Clq G (l t) (X (t + 1)) 3
  unj : ∀ t < n, ¬ Joined G (l t) (X t) (X (t + 1))
  inj : ∀ s t, s < n → t < n → u s = u t → s = t
  rep : ∀ t₁ t₂ t₃, t₁ < t₂ → t₂ < t₃ → t₃ < n → X t₁ = X t₂ → X t₂ = X t₃ →
    X (t₁ + 1) = X (t₂ + 1) ∨ X (t₁ + 1) = X (t₃ + 1) ∨ X (t₂ + 1) = X (t₃ + 1)

variable {n : ℕ} {l : ℕ → V → L} {X : ℕ → L} {u : ℕ → V}

namespace Run

omit [Fintype V] in
lemma stay' (hstep : ∀ t < n, l (t + 1) = Function.update (l t) (u t) (X (t + 1))) {a : V}
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) (ha : ∀ r, s ≤ r → r < t → u r ≠ a) : l t a = l s a := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [hstep t (by omega), Function.update_of_ne (ha t hst (by omega)).symm]
    exact ih (by omega) fun r h1 h2 => ha r h1 (by omega)

lemma stay (h : Run G part n l X u) {a : V} {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n)
    (ha : ∀ r, s ≤ r → r < t → u r ≠ a) : l t a = l s a := stay' h.step hst htn ha

/-- A vertex that has moved stays where it arrived. -/
lemma after (h : Run G part n l X u) {s t : ℕ} (hst : s < t) (htn : t ≤ n) :
    l t (u s) = X (s + 1) := by
  rw [h.stay (s := s + 1) hst htn, h.step s (by omega), Function.update_self]
  intro r h1 h2 he
  have := h.inj r s (by omega) (by omega) he
  omega

/-- Before it moves, a vertex has always had the same label. -/
lemma before (h : Run G part n l X u) {s t : ℕ} (hst : s ≤ t) (htn : t < n) :
    l s (u t) = X t := by
  rw [← h.mem t htn]
  symm
  refine h.stay hst htn.le fun r h1 h2 he => ?_
  have := h.inj r t (by omega) htn he
  omega

/-- Vertices leave a label only while it is active. -/
lemma keep (h : Run G part n l X u) {a : V} {Y : L} {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n)
    (hX : ∀ r, s ≤ r → r < t → X r ≠ Y) (ha : l s a = Y) : l t a = Y := by
  induction t, hst using Nat.le_induction with
  | base => exact ha
  | succ t hst ih =>
    have h1 := ih (by omega) fun r h1 h2 => hX r h1 (by omega)
    rw [h.step t (by omega), Function.update_of_ne]
    · exact h1
    · rintro rfl
      exact hX t hst (by omega) ((h.mem t (by omega)).symm.trans h1)

/-- A label that is active or a triangle at some time is so from then on. -/
lemma touched (h : Run G part n l X u) {Y : L} {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n)
    (hs : X s = Y ∨ Clq G (l s) Y 3) : X t = Y ∨ Clq G (l t) Y 3 := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ t hst ih =>
    have ht : t < n := by omega
    by_cases h1 : X (t + 1) = Y
    · exact Or.inl h1
    right
    have hn : ∀ a, l (t + 1) a = Y ↔ l t a = Y ∧ a ≠ u t := by
      intro a
      rw [h.step t ht]
      by_cases ha : a = u t
      · subst ha; simp [h1]
      · simp [Function.update_of_ne ha, ha]
    have hcl : ∀ a b, l t a = Y → l t b = Y → a ≠ b → G.Adj a b := by
      rcases ih (by omega) with h2 | h2
      · exact fun a b ha hb => (h.conf t ht.le).act.2 a b (ha.trans h2.symm) (hb.trans h2.symm)
      · exact h2.2
    refine ⟨?_, fun a b ha hb => hcl a b ((hn a).1 ha).1 ((hn b).1 hb).1⟩
    have hf : fib (l (t + 1)) Y = (fib (l t) Y).erase (u t) := by
      ext a; rw [mem_erase, mem_fib, mem_fib, hn]; tauto
    by_cases h2 : X t = Y
    · rw [hf, card_erase_of_mem (mem_fib.2 ((h.mem t ht).trans h2)), ← h2,
        (h.conf t ht.le).act.1]
    · rw [hf, erase_eq_of_notMem fun h3 => h2 ((h.mem t ht).symm.trans (mem_fib.1 h3))]
      exact ((ih (by omega)).resolve_left h2).1

/-- Joins are inherited backwards, one step (Lemma 7). -/
lemma joined_pred (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) (h : Run G part n l X u)
    {Y Z : L} {t : ℕ} (ht : t < n) (hYZ : part Y ≠ part Z) (hY : X t = Y ∨ Clq G (l t) Y 3)
    (hZ : X t = Z ∨ Clq G (l t) Z 3) (hj : Joined G (l (t + 1)) Y Z) : Joined G (l t) Y Z := by
  have hc := h.conf t ht.le
  have hc' := h.conf (t + 1) ht
  have hu := h.mem t ht
  have hu' : l (t + 1) (u t) = X (t + 1) := h.after (by omega) ht
  have hold : ∀ a, a ≠ u t → l (t + 1) a = l t a := fun a ha => by
    rw [h.step t ht, Function.update_of_ne ha]
  have main : ∀ {Y Z : L}, part Y ≠ part Z → (X t = Z ∨ Clq G (l t) Z 3) →
      Joined G (l (t + 1)) Y Z → l t (u t) = Y → ∀ b, l t b = Z → G.Adj (u t) b := by
    intro Y Z hYZ hZ hj hY b hb
    have hXY : X t = Y := hu.symm.trans hY
    have hbu : b ≠ u t := by
      rintro rfl; exact hYZ (by rw [← hY, ← hb])
    by_cases hZ' : X (t + 1) = Z
    · exact hc'.act.2 (u t) b hu' (by rw [hold b hbu, hb, hZ']) hbu.symm
    · have hZ3 : Clq G (l t) Z 3 := hZ.resolve_left fun e => hYZ (by rw [← hXY, e])
      subst hXY
      refine hc.extend_joined hG hd hZ3 hYZ hu (fun a ha hau y hy => ?_) (u t) b hu hb
      have hyu : y ≠ u t := by rintro rfl; exact hYZ (by rw [← hu, ← hy])
      exact hj a y (by rw [hold a hau, ha]) (by rw [hold y hyu, hy])
  intro a b ha hb
  by_cases hau : a = u t
  · subst hau; exact main hYZ hZ hj ha b hb
  by_cases hbu : b = u t
  · subst hbu
    exact (main hYZ.symm hY (fun a b ha hb => (hj b a hb ha).symm) hb a ha).symm
  · exact hj a b (by rw [hold a hau, ha]) (by rw [hold b hbu, hb])

/-- Joins are inherited backwards (Lemma 7). -/
lemma joined_back (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) (h : Run G part n l X u)
    {Y Z : L} {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) (hYZ : part Y ≠ part Z)
    (hY : X s = Y ∨ Clq G (l s) Y 3) (hZ : X s = Z ∨ Clq G (l s) Z 3)
    (hj : Joined G (l t) Y Z) : Joined G (l s) Y Z := by
  induction t, hst using Nat.le_induction with
  | base => exact hj
  | succ t hst ih =>
    exact ih (by omega) (h.joined_pred hG hd (by omega) hYZ (h.touched hst (by omega) hY)
      (h.touched hst (by omega) hZ) hj)

/-- Two other vertices of the active `K₄`. -/
lemma two_others (h : Run G part n l X u) {t : ℕ} (ht : t ≤ n) {a b : V} (ha : l t a = X t)
    (hb : l t b = X t) (hab : a ≠ b) : ∃ x y, x ≠ y ∧ l t x = X t ∧ l t y = X t ∧ x ≠ a ∧
      x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  have hc : #(((fib (l t) (X t)).erase a).erase b) = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_fib.2 hb⟩),
      card_erase_of_mem (mem_fib.2 ha), (h.conf t ht).act.1]
  obtain ⟨x, y, hxy, hE⟩ := card_eq_two.1 hc
  have hx : x ∈ ((fib (l t) (X t)).erase a).erase b := by rw [hE]; simp
  have hy : y ∈ ((fib (l t) (X t)).erase a).erase b := by rw [hE]; simp
  simp only [mem_erase, mem_fib] at hx hy
  exact ⟨x, y, hxy, hx.2.2, hy.2.2, hx.2.1, hx.1, hy.2.1, hy.1⟩

/-- The main step of Lemma 9: `X₀` cannot send vertices to `Y` twice, with at most one activation in
between, and then be active again. -/
lemma key (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) (h : Run G part n l X u)
    {a d b c : ℕ} (had : a < d) (hdb : d ≤ b) (hbc : b < c) (hcn : c ≤ n) (hXd : X d = X a)
    (hXb : X b = X a) (hXc : X c = X a) (hY : X (a + 1) = X (b + 1))
    (h1 : ∀ s, a < s → s < d → X s ≠ X a) (h2 : ∀ s, d < s → s < b → X s ≠ X a)
    (h3 : ∀ s, b < s → s < c → X s ≠ X a) : False := by
  have hne : part (X a) ≠ part (X (a + 1)) := h.ne a (by omega)
  have hYX : X (b + 1) ≠ X a := fun e => hne (by rw [hY, e])
  have hb1 : b + 1 < c := by
    rcases Nat.lt_or_ge (b + 1) c with h' | h'
    · exact h'
    · exact absurd ((show b + 1 = c by omega) ▸ hXc) hYX
  have Ta : ∀ s, a < s → s ≤ n → l s (u a) = X (a + 1) := fun s h1 h2 => h.after h1 h2
  have Tw : ∀ s, s ≤ b + 1 → l s (u (b + 1)) = X (a + 1) := fun s h1 => by
    rw [hY]; exact h.before h1 (by omega)
  have Tb : ∀ s, s ≤ b → l s (u b) = X a := fun s h1 => by
    rw [← hXb]; exact h.before h1 (by omega)
  have Tb' : ∀ s, b < s → s ≤ n → l s (u b) = X (a + 1) := fun s h1 h2 => by
    rw [hY]; exact h.after h1 h2
  have naw : u a ≠ u (b + 1) := fun e => by
    have := h.inj a (b + 1) (by omega) (by omega) e; omega
  have nab : u a ≠ u b := fun e => by
    have := h.inj a b (by omega) (by omega) e; omega
  have nbw : u b ≠ u (b + 1) := fun e => by
    have := h.inj b (b + 1) (by omega) (by omega) e; omega
  have act1 := (h.conf (b + 1) (by omega)).act.2
  have eba : G.Adj (u b) (u a) := act1 _ _ (h.after (by omega) (by omega))
    ((Ta _ (by omega) (by omega)).trans hY) nab.symm
  have ebw : G.Adj (u b) (u (b + 1)) := act1 _ _ (h.after (by omega) (by omega))
    (h.mem _ (by omega)) nbw
  have hYtouch : ∀ s, a < s → s ≤ n → X s = X a → Clq G (l s) (X (a + 1)) 3 := by
    intro s h1 h2 h3
    refine (h.touched (s := a + 1) h1 h2 (Or.inl rfl)).resolve_left fun e => hne ?_
    rw [← e, h3]
  -- a join from Lemma 6 (b), applied to `u a`
  have B : ∀ s, a < s → s ≤ b → X s = X a → ∀ x₁ x₂, x₁ ≠ x₂ → l s x₁ = X a → l s x₂ = X a →
      x₁ ≠ u b → x₂ ≠ u b → G.Adj (u a) x₁ → G.Adj (u a) x₂ →
      ∀ x, l s x = X a → G.Adj (u a) x := by
    intro s h1 h2 h3 x₁ x₂ h12 l1 l2 m1 m2 e1 e2
    have hc := h.conf s (by omega)
    rw [h3] at hc
    exact hc.six_b hG hd (hYtouch s h1 (by omega) h3) hne (Tb s h2) (Ta s h1 (by omega))
      (Tw s (by omega)) naw eba ebw (Ta s h1 (by omega)) l1 l2 h12 m1 m2 e1 e2
  -- from one activation to the next
  have next : ∀ s t, a ≤ s → s < t → t ≤ b → X s = X a → X t = X a →
      (∀ r, s < r → r < t → X r ≠ X a) → u s ≠ u b →
      (∀ x, l s x = X a → x ≠ u a → G.Adj (u a) x) → ∀ x, l t x = X a → G.Adj (u a) x := by
    intro s t has hst htb hs ht hr hsb hadj
    obtain ⟨x, y, hxy, lx, ly, x1, x2, y1, y2⟩ := h.two_others (t := s) (by omega) (a := u s)
      (b := u b) (h.mem s (by omega)) (by rw [hs]; exact Tb s (by omega)) hsb
    rw [hs] at lx ly
    have mv : ∀ z, l s z = X a → z ≠ u s → l t z = X a := by
      intro z hz hzs
      refine h.keep (s := s + 1) hst (by omega) (fun r h1 h2 => hr r (by omega) h2) ?_
      rw [h.step s (by omega), Function.update_of_ne hzs]; exact hz
    have hxa : ∀ z, l s z = X a → z ≠ u s → z ≠ u a := by
      intro z hz hzs he
      rcases Nat.eq_or_lt_of_le has with e | e
      · exact hzs (by rw [he, e])
      · subst he; rw [Ta s e (by omega)] at hz; exact hYX (hY ▸ hz)
    exact B t (by omega) htb ht x y hxy (mv x lx x1) (mv y ly y1) x2 y2
      (hadj x lx (hxa x lx x1)) (hadj y ly (hxa y ly y1))
  have C2 : ∀ x, l d x = X a → G.Adj (u a) x :=
    next a d le_rfl had hdb rfl hXd h1 nab fun x hx hxa =>
      (h.conf a (by omega)).act.2 (u a) x (h.mem a (by omega)) hx hxa.symm
  have C3 : ∀ x, l b x = X a → G.Adj (u a) x := by
    rcases Nat.eq_or_lt_of_le hdb with e | e
    · subst e; exact C2
    · refine next d b had.le e le_rfl hXd hXb h2 (fun he => ?_) fun x hx _ => C2 x hx
      have := h.inj d b (by omega) (by omega) he; omega
  -- at time `c`
  have hcc := h.conf c hcn
  rw [hXc] at hcc
  have hYc := hYtouch c (by omega) hcn hXc
  have C4 : ∀ x, l b x = X a → x ≠ u b → l c x = X a ∧ ∀ y, l c y = X (a + 1) → G.Adj x y := by
    intro x hx hxb
    have hxc : l c x = X a := by
      refine h.keep (s := b + 1) hbc hcn (fun r h1 h2 => h3 r (by omega) h2) ?_
      rw [h.step b (by omega), Function.update_of_ne hxb]; exact hx
    refine ⟨hxc, hcc.six_a hG hd hYc hne hxc (Ta c (by omega) hcn) (Tb' c hbc hcn) nab
      (C3 x hx).symm ?_⟩
    exact (h.conf b (by omega)).act.2 x (u b) (by rw [hXb]; exact hx) (h.mem b (by omega)) hxb
  -- `X₀` and `Y` are joined at time `c`, so they were joined at time `b`
  have hc3 : #((fib (l b) (X a)).erase (u b)) = 3 := by
    rw [card_erase_of_mem (mem_fib.2 (Tb b le_rfl))]
    have := (h.conf b (by omega)).act.1
    rw [hXb] at this; rw [this]
  obtain ⟨x, x₁, x₂, n1, n2, g12, hE⟩ := card_eq_three.1 hc3
  have m : ∀ z, z = x ∨ z = x₁ ∨ z = x₂ → l b z = X a ∧ z ≠ u b := by
    intro z hz
    have : z ∈ (fib (l b) (X a)).erase (u b) := by rw [hE]; simpa using hz
    exact ⟨mem_fib.1 (mem_of_mem_erase this), ne_of_mem_erase this⟩
  have mx := C4 x (m x (by simp)).1 (m x (by simp)).2
  have m1 := C4 x₁ (m x₁ (by simp)).1 (m x₁ (by simp)).2
  have m2 := C4 x₂ (m x₂ (by simp)).1 (m x₂ (by simp)).2
  have hJ : Joined G (l c) (X a) (X (a + 1)) := by
    intro z y hz hy
    exact (hcc.six_b hG hd hYc hne mx.1 (Ta c (by omega) hcn) (Tb' c hbc hcn) nab
      (mx.2 _ (Ta c (by omega) hcn)) (mx.2 _ (Tb' c hbc hcn)) hy m1.1 m2.1 g12 n1.symm n2.symm
      (m1.2 y hy).symm (m2.2 y hy).symm z hz).symm
  have hJb := h.joined_back hG hd hbc.le hcn hne (Or.inl hXb)
    (Or.inr (hYtouch b (by omega) (by omega) hXb)) hJ
  refine h.unj b (by omega) ?_
  rw [hXb, ← hY]; exact hJb

omit [DecidableEq L] in
/-- The last activation before `s`. -/
lemma exists_prev {X₀ : L} {t s : ℕ} (hts : t < s) (ht : X t = X₀) :
    ∃ t', t ≤ t' ∧ t' < s ∧ X t' = X₀ ∧ ∀ r, t' < r → r < s → X r ≠ X₀ := by
  classical
  refine ⟨Nat.findGreatest (fun r => X r = X₀) (s - 1), ?_, ?_, ?_, ?_⟩
  · exact Nat.le_findGreatest (by omega) ht
  · have := Nat.findGreatest_le (P := fun r => X r = X₀) (s - 1); omega
  · exact Nat.findGreatest_spec (P := fun r => X r = X₀) (show t ≤ s - 1 by omega) ht
  · exact fun r h1 h2 => Nat.findGreatest_is_greatest h1 (by omega)

/-- No label is active four times (Lemma 9). -/
lemma no_four (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) (h : Run G part n l X u)
    {t₁ t₂ t₃ t₄ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h4 : t₄ ≤ n)
    (e1 : X t₁ = X t₄) (e2 : X t₂ = X t₄) (e3 : X t₃ = X t₄) : False := by
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_prev h34 e3
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_prev (show t₂ < c by omega) e2
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_prev (show t₁ < b by omega) e1
  rcases h.rep a b c ha2 hb2 (by omega) (ha3.trans hb3.symm) (hb3.trans hc3.symm) with e | e | e
  · exact h.key hG hd ha2 le_rfl hb2 (by omega) (hb3.trans ha3.symm) (hb3.trans ha3.symm)
      (hc3.trans ha3.symm) e (by rw [ha3]; exact ha4) (fun s _ _ => by omega)
      (by rw [ha3]; exact hb4)
  · exact h.key hG hd ha2 hb2.le hc2 h4 (hb3.trans ha3.symm) (hc3.trans ha3.symm) ha3.symm e
      (by rw [ha3]; exact ha4) (by rw [ha3]; exact hb4) (by rw [ha3]; exact hc4)
  · exact h.key hG hd hb2 le_rfl hc2 h4 (hc3.trans hb3.symm) (hc3.trans hb3.symm) hb3.symm e
      (by rw [hb3]; exact hb4) (fun s _ _ => by omega) (by rw [hb3]; exact hc4)

/-- The label active at the end was not active at three earlier times. -/
lemma no_three (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) (h : Run G part n l X u)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a < n) (hb : b < n) (hc : c < n)
    (e1 : X a = X n) (e2 : X b = X n) (e3 : X c = X n) : False := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  · exact h.no_four hG hd h1 h3 hc le_rfl e1 e2 e3
  · exact h.no_four hG hd h2 h3 hb le_rfl e1 e3 e2
  · omega
  · exact h.no_four hG hd h2 h1 hb le_rfl e3 e1 e2
  · exact h.no_four hG hd h1 h2 hc le_rfl e2 e1 e3
  · omega
  · exact h.no_four hG hd h3 h2 ha le_rfl e2 e3 e1
  · exact h.no_four hG hd h3 h1 ha le_rfl e3 e2 e1

/-- The active `K₄` at the end has a vertex that never moved. -/
lemma exists_unmoved (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13)
    (h : Run G part n l X u) : ∃ x, l n x = X n ∧ ∀ t < n, u t ≠ x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hE⟩ :=
    card_eq_four.1 (h.conf n le_rfl).act.1
  have key : ∀ x, x ∈ fib (l n) (X n) → ∃ t < n, u t = x ∧ X (t + 1) = X n := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hcon x (mem_fib.1 hx)
    exact ⟨t, ht, rfl, (h.after ht le_rfl).symm.trans (mem_fib.1 hx)⟩
  obtain ⟨ta, ha1, rfl, ha2⟩ := key a (by rw [hE]; simp)
  obtain ⟨tb, hb1, rfl, hb2⟩ := key b (by rw [hE]; simp)
  obtain ⟨tc, hc1, rfl, hc2⟩ := key c (by rw [hE]; simp)
  obtain ⟨td, hd1, rfl, hd2⟩ := key d (by rw [hE]; simp)
  have nab : ta ≠ tb := fun e => hab (by rw [e])
  have nac : ta ≠ tc := fun e => hac (by rw [e])
  have nad : ta ≠ td := fun e => had (by rw [e])
  have nbc : tb ≠ tc := fun e => hbc (by rw [e])
  have nbd : tb ≠ td := fun e => hbd (by rw [e])
  have ncd : tc ≠ td := fun e => hcd (by rw [e])
  -- at most one of the four arrived in the last move
  by_cases la : ta + 1 = n
  · exact h.no_three hG hd (a := tb + 1) (b := tc + 1) (c := td + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hb2 hc2 hd2
  by_cases lb : tb + 1 = n
  · exact h.no_three hG hd (a := ta + 1) (b := tc + 1) (c := td + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha2 hc2 hd2
  by_cases lc : tc + 1 = n
  · exact h.no_three hG hd (a := ta + 1) (b := tb + 1) (c := td + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha2 hb2 hd2
  · exact h.no_three hG hd (a := ta + 1) (b := tb + 1) (c := tc + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha2 hb2 hc2

end Run

end BigCliques

end
