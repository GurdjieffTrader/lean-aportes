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

@[expose] public section

/-! The colouring of the complete graph on `Bool × ZMod p`, for an odd prime `p`. The factor `F_k`
joins `(s, a)` and `(s, b)` when `a + b = 2k`, and `(false, k)` to `(true, k)`; the factor `G_d`,
for `d ≠ 0`, joins `(false, a)` to `(true, a + d)`. These are `2p - 1` perfect matchings, and
each vertex meets every colour once. -/

namespace PerfectTwoP

variable {p : ℕ} [hp : Fact p.Prime]

/-- Vertices: `false` is the side `X`, `true` the side `Y`. -/
abbrev W (p : ℕ) := Bool × ZMod p

/-- The `Y` coordinate minus the `X` coordinate of a cross pair. -/
def yx (u v : W p) : ZMod p := if u.1 then u.2 - v.2 else v.2 - u.2

/-- The factor `F_k`: pairs on one side with coordinates summing to `2k`, and the cross pair at `k`. -/
def isF (k : ZMod p) (u v : W p) : Prop :=
  (u.1 = v.1 ∧ u.2 + v.2 = 2 * k) ∨ (u.1 ≠ v.1 ∧ u.2 = k ∧ v.2 = k)

/-- The factor `G_d`: cross pairs whose `Y` coordinate exceeds the `X` coordinate by `d`. -/
def isG (d : ZMod p) (u v : W p) : Prop := u.1 ≠ v.1 ∧ yx u v = d

/-- The colour of a pair: `k` for `F_k`, and `p - 1 + d` for `G_d`. -/
def col (u v : W p) : ℕ :=
  if u.1 = v.1 then ((u.2 + v.2) * (2 : ZMod p)⁻¹).val
  else if yx u v = 0 then u.2.val else p - 1 + (yx u v).val

lemma two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h'
  exact hp2 this

lemma yx_symm (u v : W p) (h : u.1 ≠ v.1) : yx v u = yx u v := by
  unfold yx
  rcases u with ⟨a, x⟩; rcases v with ⟨b, y⟩
  cases a <;> cases b <;> simp_all

lemma col_lt (u v : W p) : col u v < 2 * p - 1 := by
  have h1 := hp.out.two_le
  unfold col
  split_ifs with h h'
  · have := ZMod.val_lt ((u.2 + v.2) * (2 : ZMod p)⁻¹); omega
  · have := ZMod.val_lt u.2; omega
  · have := ZMod.val_lt (yx u v)
    have : (yx u v).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    omega

lemma col_comm (u v : W p) : col u v = col v u := by
  unfold col
  by_cases h : u.1 = v.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h.symm)]
    rw [add_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h)), yx_symm u v h]
    by_cases h0 : yx u v = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true h0)]
      unfold yx at h0
      rcases u with ⟨a, x⟩; rcases v with ⟨b, y⟩
      cases a <;> cases b <;> simp_all [sub_eq_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h0)]

lemma col_eq_F (hp2 : p ≠ 2) (k : ZMod p) (u v : W p) : col u v = k.val ↔ isF k u v := by
  have h2 := two_ne_zero' hp2
  unfold col isF
  by_cases h : u.1 = v.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    constructor
    · intro e
      left
      refine ⟨h, ?_⟩
      have := ZMod.val_injective p e
      rw [← this]; field_simp
    · rintro (⟨-, e⟩ | ⟨h', -⟩)
      · rw [e]; congr 1; field_simp
      · exact absurd h h'
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases h0 : yx u v = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      have hyx : v.2 = u.2 := by
        unfold yx at h0
        rcases u with ⟨a, x⟩; rcases v with ⟨b, y⟩
        cases a <;> simp_all [sub_eq_zero]
      constructor
      · intro e
        have := ZMod.val_injective p e
        exact Or.inr ⟨h, this, hyx.trans this⟩
      · rintro (⟨h', -⟩ | ⟨-, e, -⟩)
        · exact absurd h' h
        · rw [e]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      constructor
      · intro e
        have := ZMod.val_lt k
        have : (yx u v).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
        omega
      · rintro (⟨h', -⟩ | ⟨-, e1, e2⟩)
        · exact absurd h' h
        · exfalso; apply h0
          unfold yx
          rw [e1, e2]; simp

lemma col_eq_G (d : ZMod p) (hd : d ≠ 0) (u v : W p) :
    col u v = p - 1 + d.val ↔ isG d u v := by
  have h1 := hp.out.two_le
  have hdv : d.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  unfold col isG
  by_cases h : u.1 = v.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have := ZMod.val_lt ((u.2 + v.2) * (2 : ZMod p)⁻¹)
    constructor
    · intro e; omega
    · rintro ⟨h', -⟩; exact absurd h h'
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases h0 : yx u v = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      have := ZMod.val_lt u.2
      constructor
      · intro e; omega
      · rintro ⟨-, e⟩; exact absurd (e ▸ h0) hd
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      constructor
      · intro e
        exact ⟨h, ZMod.val_injective p (by omega)⟩
      · rintro ⟨-, e⟩; rw [e]

/-- Every colour is the colour of some `F_k` or `G_d`. -/
lemma colour_cases (i : ℕ) (hi : i < 2 * p - 1) :
    (∃ k : ZMod p, i = k.val) ∨ (∃ d : ZMod p, d ≠ 0 ∧ i = p - 1 + d.val) := by
  have h1 := hp.out.two_le
  by_cases h : i < p
  · left
    refine ⟨(i : ZMod p), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]
  · right
    refine ⟨((i - (p - 1) : ℕ) : ZMod p), ?_, ?_⟩
    · intro e
      rw [ZMod.natCast_eq_zero_iff] at e
      have : i - (p - 1) < p := by omega
      have := Nat.eq_zero_of_dvd_of_lt e this
      omega
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega

end PerfectTwoP

namespace PerfectTwoP

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
lemma pair_ext {u v : W p} (h1 : u.1 = v.1) (h2 : u.2 = v.2) : u = v := Prod.ext h1 h2

lemma bool_eq_of_ne {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma F_unique (hp2 : p ≠ 2) {k : ZMod p} {u v w : W p} (huv : u ≠ v) (huw : u ≠ w)
    (hv : isF k u v) (hw : isF k u w) : v = w := by
  have h2 := two_ne_zero' hp2
  rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩ <;> rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2, hw3⟩
  · exact pair_ext (hv1.symm.trans hw1) (by linear_combination hv2 - hw2)
  · exfalso; apply huv
    refine pair_ext hv1 ?_
    have : u.2 + v.2 = 2 * u.2 := by rw [hv2, hw2]
    linear_combination -this
  · exfalso; apply huw
    refine pair_ext hw1 ?_
    have : u.2 + w.2 = 2 * u.2 := by rw [hw2, hv2]
    linear_combination -this
  · exact pair_ext (bool_eq_of_ne hv1 hw1) (hv3.trans hw3.symm)

lemma G_unique {d : ZMod p} {u v w : W p} (hv : isG d u v) (hw : isG d u w) : v = w := by
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  have hb := bool_eq_of_ne hv1 hw1
  refine pair_ext hb ?_
  unfold yx at hv2 hw2
  split_ifs at hv2 hw2 <;> first | linear_combination hw2 - hv2 | linear_combination hv2 - hw2

lemma col_ne (hp2 : p ≠ 2) {u v w : W p} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    col u v ≠ col u w := by
  intro e
  rcases colour_cases (col u v) (col_lt u v) with ⟨k, hk⟩ | ⟨d, hd, hk⟩
  · exact hvw (F_unique hp2 huv huw ((col_eq_F hp2 k u v).1 hk) ((col_eq_F hp2 k u w).1 (e ▸ hk)))
  · exact hvw (G_unique ((col_eq_G d hd u v).1 hk) ((col_eq_G d hd u w).1 (e ▸ hk)))

lemma isF_symm {k : ZMod p} {u v : W p} (h : isF k u v) : isF k v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.symm, by rw [add_comm]; exact h2⟩
  · exact Or.inr ⟨Ne.symm h1, h3, h2⟩

lemma isG_symm {d : ZMod p} {u v : W p} (h : isG d u v) : isG d v u :=
  ⟨Ne.symm h.1, by rw [yx_symm u v h.1]; exact h.2⟩

/-- Stepping by a nonzero `t` reaches every coordinate on one side. -/
lemma reach_side {G : SimpleGraph (W p)} (s : Bool) (t : ZMod p) (ht : t ≠ 0)
    (h : ∀ a, G.Reachable (s, a) (s, a + t)) (a b : ZMod p) : G.Reachable (s, a) (s, b) := by
  have key : ∀ n : ℕ, G.Reachable (s, a) (s, a + n * t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (a + n * t)
      push_cast
      rw [add_mul, one_mul, ← add_assoc]
      exact ih.trans this
  have := key ((b - a) * t⁻¹).val
  rw [ZMod.natCast_zmod_val] at this
  rwa [mul_assoc, inv_mul_cancel₀ ht, mul_one, add_sub_cancel] at this

end PerfectTwoP
