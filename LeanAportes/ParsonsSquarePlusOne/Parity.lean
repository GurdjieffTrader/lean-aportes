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

public import LeanAportes.ParsonsSquarePlusOne.Quotient

@[expose] public section

/-! For `q = 5`: if `z` and `w` are integer vectors with `z ∘ far = -z`, `w ∘ far = -w` and `Az`,
`Aw` even, then `4 ∣ z · w`, since `(Az) · (Aw) = 6 z · w`. Every induced quadrangle of the
quotient meets every closed neighbourhood class evenly, from `Σ c² = 2 Σ c` for its count `c`. -/

open Finset SimpleGraph

namespace ParsonsSqSucc

/-- A sum of a function invariant under a fixed-point-free involution is even. -/
theorem even_sum_of_invol {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (hf : ∀ x, f x ≠ x) (hff : ∀ x, f (f x) = x) (g : α → ℤ) (hg : ∀ x, g (f x) = g x) :
    Even (∑ x, g x) := by
  have hT := even_card_of_involution f _ (univ.filter fun x => Odd (g x)) rfl
    (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; rwa [hg])
    (fun x _ => hf x) (fun x _ => hff x)
  have e : ∑ x, g x = ∑ x, (if Odd (g x) then 1 else 0) + 2 * ∑ x, g x / 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with ho
    · have := Int.mul_ediv_add_emod (g x) 2
      rw [Int.odd_iff.1 ho] at this; omega
    · have := Int.mul_ediv_add_emod (g x) 2
      rw [Int.not_odd_iff.1 ho] at this; omega
  rw [e, sum_boole]
  obtain ⟨k, hk⟩ := hT
  exact ⟨k + ∑ x, g x / 2, by push_cast [hk]; ring⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- Integer adjacency indicator. -/
def ia (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : ℤ := if G.Adj v u then 1 else 0

/-- The action of the adjacency matrix on integer vectors. -/
def act (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) (v : V) : ℤ := ∑ u, ia G v u * f u

namespace Hyp

variable (h : Hyp G q)
include h

theorem common_int (u u' : V) :
    ∑ v, ia G v u * ia G v u' =
      1 + q * (if u' = u then 1 else 0) - (if u' = h.far u then 1 else 0) := by
  have e : ∑ v, ia G v u * ia G v u' = #((G.neighborFinset u).filter fun w => G.Adj w u') := by
    simp only [ia, ite_mul, one_mul, zero_mul, ← ite_and]
    rw [sum_boole]
    congr 2
    ext w; simp [mem_neighborFinset, G.adj_comm u w]
  rw [e, h.card_common]
  have := h.far_ne u
  split_ifs with h1 h2 h3 <;> push_cast
  · subst h1; exact absurd h2.symm this
  · ring
  · ring
  · ring

theorem far_inj {a b : V} : h.far a = h.far b ↔ a = b :=
  ⟨fun e => by rw [← h.far_far a, e, h.far_far], fun e => e ▸ rfl⟩

theorem sum_anti {w : V → ℤ} (hw : ∀ v, w (h.far v) = - w v) : ∑ v, w v = 0 := by
  have e : ∑ v, w (h.far v) = ∑ v, w v :=
    Equiv.sum_comp (Function.Involutive.toPerm h.far h.far_far) w
  simp only [hw, sum_neg_distrib] at e
  linarith

theorem sum_mul_common {w : V → ℤ} (hw : ∀ v, w (h.far v) = - w v) (u : V) :
    ∑ u', w u' * (1 + q * (if u' = u then 1 else 0) - (if u' = h.far u then 1 else 0)) =
      (q + 1) * w u := by
  have e : ∀ u', w u' * (1 + q * (if u' = u then 1 else 0) - (if u' = h.far u then 1 else 0)) =
      w u' + q * (if u' = u then w u' else 0) - (if u' = h.far u then w u' else 0) := by
    intro u'; split_ifs <;> ring
  rw [sum_congr rfl fun u' _ => e u', sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq',
    sum_ite_eq', h.sum_anti hw, hw]
  simp only [mem_univ, ite_true]; ring

theorem act_dot {z w : V → ℤ} (hw : ∀ v, w (h.far v) = - w v) :
    ∑ v, act G z v * act G w v = (q + 1) * ∑ v, z v * w v := by
  have step : ∑ v, act G z v * act G w v =
      ∑ u, z u * ∑ u', w u' * ∑ v, ia G v u * ia G v u' := by
    calc ∑ v, act G z v * act G w v
        = ∑ v, ∑ u, ∑ u', (ia G v u * z u) * (ia G v u' * w u') :=
          sum_congr rfl fun v _ => by simp only [act]; rw [sum_mul_sum]
      _ = ∑ u, ∑ v, ∑ u', (ia G v u * z u) * (ia G v u' * w u') := sum_comm
      _ = ∑ u, ∑ u', ∑ v, (ia G v u * z u) * (ia G v u' * w u') :=
          sum_congr rfl fun u _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun u' _ => ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun v _ => ?_
          ring
  rw [step]
  simp only [h.common_int, h.sum_mul_common hw, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  ring

theorem act_anti {f : V → ℤ} (hf : ∀ v, f (h.far v) = - f v) (v : V) :
    act G f (h.far v) = - act G f v := by
  have e : ∑ u, ia G (h.far v) (h.far u) * f (h.far u) = ∑ u, ia G (h.far v) u * f u :=
    Equiv.sum_comp (Function.Involutive.toPerm h.far h.far_far) (fun u => ia G (h.far v) u * f u)
  simp only [act]
  rw [← e]
  simp only [ia, h.adj_far_iff, hf, mul_neg, sum_neg_distrib]

/-- **Isotropy modulo 4.** -/
theorem four_dvd (hq : q = 5) {z w : V → ℤ} (hz : ∀ v, z (h.far v) = - z v)
    (hw : ∀ v, w (h.far v) = - w v) (ez : ∀ v, Even (act G z v)) (ew : ∀ v, Even (act G w v)) :
    4 ∣ ∑ v, z v * w v := by
  choose a ha using ez
  choose b hb using ew
  have key := h.act_dot (z := z) hw
  have hab : Even (∑ v, a v * b v) := by
    refine even_sum_of_invol h.far h.far_ne h.far_far _ fun v => ?_
    have h1 := h.act_anti hz v
    have h2 := h.act_anti hw v
    rw [ha, ha] at h1
    rw [hb, hb] at h2
    have e1 : a (h.far v) = - a v := by linarith
    have e2 : b (h.far v) = - b v := by linarith
    rw [e1, e2]; ring
  have e : ∑ v, act G z v * act G w v = 4 * ∑ v, a v * b v := by
    rw [mul_sum]; refine sum_congr rfl fun v _ => ?_; rw [ha, hb]; ring
  rw [e, hq] at key
  obtain ⟨k, hk⟩ := hab
  rw [hk] at key
  push_cast at key
  omega

open Classical in
/-- Indicator of adjacency in the quotient. -/
noncomputable def hi (v s : V) : ℤ := if h.HA v s then 1 else 0

theorem hi_eq (v s : V) : h.hi v s = ia G v s + ia G v (h.far s) := by
  have := h.far_no s v
  by_cases h1 : G.Adj v s <;> by_cases h2 : G.Adj v (h.far s) <;>
    simp_all [hi, ia, HA, G.adj_comm]

omit [Fintype V] [DecidableEq V] h in
theorem ia_sq (v s : V) : ia G v s * ia G v s = ia G v s := by
  unfold ia; split_ifs <;> norm_num

theorem sum_ia (s : V) : ∑ v, ia G v s = q + 1 := by
  rw [← sum_congr rfl fun v _ => ia_sq (G := G) v s, h.common_int]
  have := (h.far_ne s).symm
  simp [this]; ring

theorem sum_hi (s : V) : ∑ v, h.hi v s = 2 * (q + 1) := by
  simp only [h.hi_eq, sum_add_distrib, h.sum_ia]; ring

theorem sum_hi_self (s : V) : ∑ v, h.hi v s * h.hi v s = 2 * (q + 1) := by
  simp only [h.hi_eq, add_mul, mul_add, sum_add_distrib, h.common_int, h.far_far]
  have := h.far_ne s
  simp [this, this.symm]; ring

theorem sum_hi_mul {s t : V} (hst : ¬ h.Cl s t) : ∑ v, h.hi v s * h.hi v t = 4 := by
  simp only [Cl, not_or] at hst
  obtain ⟨e1, e2⟩ := hst
  have e3 : h.far t ≠ s := fun e => e2 (by rw [← e, h.far_far])
  have e4 : h.far t ≠ h.far s := fun e => e1 (h.far_inj.1 e)
  have e5 : t ≠ h.far (h.far s) := by rw [h.far_far]; exact e1
  have e6 : h.far t ≠ h.far (h.far s) := by rw [h.far_far]; exact e3
  simp only [h.hi_eq, add_mul, mul_add, sum_add_distrib, h.common_int]
  simp [e1, e2, e3, e4, e5, e6]

end Hyp

end ParsonsSqSucc

open Finset SimpleGraph

namespace ParsonsSqSucc

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
variable (h : Hyp G q)
include h

theorem two_common {p p' r r' v : V} (cpp : ¬ h.Cl p p') (crr : ¬ h.Cl r r')
    (h1 : h.HA p r) (h2 : h.HA p' r) (h3 : h.HA p r') (h4 : h.HA p' r')
    (hv1 : h.HA p v) (hv2 : h.HA p' v) : h.Cl r v ∨ h.Cl r' v := by
  rcases h.cl_cnb cpp h1 h2 with a1 | a1 <;> rcases h.cl_cnb cpp h3 h4 with a2 | a2 <;>
    rcases h.cl_cnb cpp hv1 hv2 with a3 | a3
  all_goals first
    | exact absurd (h.cl_trans (h.cl_symm a1) a2) crr
    | exact Or.inl (h.cl_trans (h.cl_symm a1) a3)
    | exact Or.inr (h.cl_trans (h.cl_symm a2) a3)

theorem hi_nonneg (v s : V) : 0 ≤ h.hi v s := by
  unfold hi; split_ifs <;> norm_num

/-- **Evenness of an induced quadrangle of the quotient.** -/
theorem even_count (hq : q = 5) (hm : h.m₁ = 0) {p r p' r' : V}
    (h1 : h.HA p r) (h2 : h.HA r p') (h3 : h.HA p' r') (h4 : h.HA r' p)
    (hpp : ¬ h.HA p p') (hrr : ¬ h.HA r r') (cpp : ¬ h.Cl p p') (crr : ¬ h.Cl r r') (v : V) :
    Even (h.hi v p + h.hi v r + h.hi v p' + h.hi v r') := by
  set c : V → ℤ := fun v => h.hi v p + h.hi v r + h.hi v p' + h.hi v r' with hc
  have hb : ∀ v, 0 ≤ c v ∧ c v ≤ 2 := by
    intro v
    refine ⟨by simp only [hc]; linarith [h.hi_nonneg v p, h.hi_nonneg v r, h.hi_nonneg v p',
      h.hi_nonneg v r'], ?_⟩
    have P1 : h.HA v p → h.HA v p' → ¬ h.HA v r ∧ ¬ h.HA v r' := by
      intro a1 a3
      have := h.two_common cpp crr h1 h2.symm h4.symm h3 a1.symm a3.symm
      rcases this with e | e
      · exact ⟨fun hh => h.not_HA_self hm r (h.HA_of_cl_left (h.cl_symm e) hh),
          fun hh => hrr (h.HA_of_cl_left (h.cl_symm e) hh)⟩
      · exact ⟨fun hh => hrr (h.HA_of_cl_left (h.cl_symm e) hh).symm,
          fun hh => h.not_HA_self hm r' (h.HA_of_cl_left (h.cl_symm e) hh)⟩
    have P2 : h.HA v r → h.HA v r' → ¬ h.HA v p ∧ ¬ h.HA v p' := by
      intro a2 a4
      have := h.two_common crr cpp h1.symm h4 h2 h3.symm a2.symm a4.symm
      rcases this with e | e
      · exact ⟨fun hh => h.not_HA_self hm p (h.HA_of_cl_left (h.cl_symm e) hh),
          fun hh => hpp (h.HA_of_cl_left (h.cl_symm e) hh)⟩
      · exact ⟨fun hh => hpp (h.HA_of_cl_left (h.cl_symm e) hh).symm,
          fun hh => h.not_HA_self hm p' (h.HA_of_cl_left (h.cl_symm e) hh)⟩
    simp only [hc, hi]
    by_cases a1 : h.HA v p <;> by_cases a2 : h.HA v r <;> by_cases a3 : h.HA v p' <;>
      by_cases a4 : h.HA v r' <;> simp only [a1, a2, a3, a4, ite_true, ite_false]
    all_goals first
      | (norm_num; done)
      | exact absurd a2 (P1 a1 a3).1
      | exact absurd a4 (P1 a1 a3).2
      | exact absurd a1 (P2 a2 a4).1
      | exact absurd a3 (P2 a2 a4).2
  have npr := h.ne_of_HA hm h1
  have npr' := h.ne_of_HA hm h4.symm
  have nrp' := h.ne_of_HA hm h2
  have np'r' := h.ne_of_HA hm h3
  have hsum : ∑ v, (c v * c v - 2 * c v) = 0 := by
    have e : ∀ v, c v * c v - 2 * c v =
        (h.hi v p * h.hi v p + h.hi v r * h.hi v r + h.hi v p' * h.hi v p' + h.hi v r' * h.hi v r')
        + 2 * (h.hi v p * h.hi v r + h.hi v p * h.hi v p' + h.hi v p * h.hi v r'
          + h.hi v r * h.hi v p' + h.hi v r * h.hi v r' + h.hi v p' * h.hi v r')
        - 2 * (h.hi v p + h.hi v r + h.hi v p' + h.hi v r') := by
      intro v; simp only [hc]; ring
    rw [sum_congr rfl fun v _ => e v]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, h.sum_hi_self, h.sum_hi,
      h.sum_hi_mul npr, h.sum_hi_mul npr', h.sum_hi_mul nrp', h.sum_hi_mul np'r',
      h.sum_hi_mul cpp, h.sum_hi_mul crr]
    rw [hq]; norm_num
  have hz := (sum_eq_zero_iff_of_nonpos fun v _ => by
    obtain ⟨b1, b2⟩ := hb v; nlinarith).1 hsum v (mem_univ v)
  obtain ⟨b1, b2⟩ := hb v
  have : c v = 0 ∨ c v = 2 := by
    have : c v * (c v - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl e
    · exact Or.inr (by linarith)
  rcases this with e | e
  · exact ⟨0, by simp only [hc] at e; linarith⟩
  · exact ⟨1, by simp only [hc] at e; linarith⟩

end Hyp

end ParsonsSqSucc
