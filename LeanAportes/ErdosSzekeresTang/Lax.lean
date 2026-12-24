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

/-! # Lax's inequality and the O'Hara–Rodriguez bound for roots on the unit circle

For a nonconstant `P ∈ ℂ[X]` of degree `N` whose roots all lie on the unit circle:

* `lax`: `‖P'(z)‖ ≤ (N/2) · sup ‖P‖` on the circle;
* `ohara_rodriguez`: `∑ ‖cₖ‖² ≤ (sup ‖P‖)² / 2`.

* P. D. Lax, *Proof of a conjecture of P. Erdős on the derivative of a polynomial*, Bull. Amer.
  Math. Soc. 50 (1944), 509-513.
* P. J. O'Hara and R. S. Rodriguez, *Some properties of self-inversive polynomials*, Proc. Amer.
  Math. Soc. 44 (1974), 331-335, Corollary 1.
-/

open Polynomial Metric Complex Real Filter Topology

namespace LeanAportes.ErdosSzekeresTang

/-- The supremum of `‖Q‖` on the unit circle. -/
noncomputable def supC (Q : ℂ[X]) : ℝ := sSup ((fun z : ℂ ↦ ‖Q.eval z‖) '' sphere (0 : ℂ) 1)

theorem bdd_supC (Q : ℂ[X]) : BddAbove ((fun z : ℂ ↦ ‖Q.eval z‖) '' sphere (0 : ℂ) 1) :=
  (isCompact_sphere (0 : ℂ) 1).bddAbove_image Q.continuous.norm.continuousOn

theorem le_supC (Q : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) : ‖Q.eval z‖ ≤ supC Q :=
  le_csSup (bdd_supC Q) ⟨z, by simpa using hz, rfl⟩

theorem supC_nonneg (Q : ℂ[X]) : 0 ≤ supC Q :=
  (norm_nonneg _).trans (le_supC Q (z := 1) (by simp))

theorem supC_le (Q : ℂ[X]) {B : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ B) : supC Q ≤ B := by
  refine csSup_le ⟨_, ⟨1, by simp, rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (by simpa using hz)

/-- The reflected polynomial is bounded by `supC Q` on the closed unit disk (maximum modulus). -/
theorem norm_eval_reflect_le (Q : ℂ[X]) {d : ℕ} (hd : Q.natDegree ≤ d) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(reflect d Q).eval u‖ ≤ supC Q := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    (reflect d Q).differentiable.diffContOnCl ?_ (by rw [closure_ball _ one_ne_zero]; simpa using hu)
  intro v hv
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  let _ : Invertible v⁻¹ := invertibleOfNonzero (inv_ne_zero hv0)
  have e := eval₂_reflect_mul_pow (RingHom.id ℂ) v⁻¹ d Q hd
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at e
  have e' : ‖(reflect d Q).eval v‖ = ‖Q.eval v⁻¹‖ := by
    have := congrArg norm e
    rwa [norm_mul, norm_pow, norm_inv, hv, inv_one, one_pow, mul_one] at this
  rw [e']
  exact le_supC Q (by rw [norm_inv, hv, inv_one])

/-- Outside the disk, `‖Q(β)‖ ≤ ‖β‖ ^ d · supC Q`. -/
theorem norm_eval_le (Q : ℂ[X]) {d : ℕ} (hd : Q.natDegree ≤ d) {β : ℂ} (hβ : 1 ≤ ‖β‖) :
    ‖Q.eval β‖ ≤ ‖β‖ ^ d * supC Q := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ; linarith
  let _ : Invertible β := invertibleOfNonzero hβ0
  have e := eval₂_reflect_mul_pow (RingHom.id ℂ) β d Q hd
  rw [invOf_eq_inv, eval₂_id, eval₂_id] at e
  have hu : ‖β⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hβ
  have := norm_eval_reflect_le Q hd hu
  have e' : ‖Q.eval β‖ = ‖(reflect d Q).eval β⁻¹‖ * ‖β‖ ^ d := by
    have := congrArg norm e
    rw [norm_mul, norm_pow] at this
    exact this.symm
  rw [e', mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem norm_coeff_le (Q : ℂ[X]) {d : ℕ} (hd : Q.natDegree ≤ d) : ‖Q.coeff d‖ ≤ supC Q := by
  have := norm_eval_reflect_le Q hd (u := 0) (by simp)
  rwa [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le d), Nat.sub_zero] at this

/-- The real part of `x / (x - α)`. -/
theorem re_div_sub (x α : ℂ) (h : x ≠ α) :
    (x / (x - α)).re = 1 / 2 + (‖x‖ ^ 2 - ‖α‖ ^ 2) / (2 * ‖x - α‖ ^ 2) := by
  have hne : normSq (x - α) ≠ 0 := by rwa [Ne, normSq_eq_zero, sub_eq_zero]
  rw [div_re, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  rw [normSq_apply] at hne ⊢
  rw [normSq_apply, normSq_apply]
  simp only [sub_re, sub_im] at hne ⊢
  generalize hD : (x.re - α.re) * (x.re - α.re) + (x.im - α.im) * (x.im - α.im) = D at hne ⊢
  field_simp
  rw [← hD]
  ring

theorem sq_norm_natCast_sub (n : ℕ) (w : ℂ) :
    ‖(n : ℂ) - w‖ ^ 2 = ‖w‖ ^ 2 + (n : ℝ) ^ 2 - 2 * n * w.re := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, natCast_re, natCast_im]
  ring

theorem re_multiset_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem msum_pos {s : Multiset ℝ} (h : ∀ x ∈ s, 0 < x) (hs : s ≠ 0) : 0 < s.sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  rw [← Multiset.cons_erase ha, Multiset.sum_cons]
  have := Multiset.sum_nonneg (s := s.erase a)
    (fun x (hx : x ∈ s.erase a) ↦ (h x (Multiset.mem_of_mem_erase hx)).le)
  linarith [h a ha]

/-- The logarithmic derivative as a sum over the roots. -/
theorem mul_deriv_div (P : ℂ[X]) {x : ℂ} (hx : P.eval x ≠ 0) :
    x * P.derivative.eval x / P.eval x = (P.roots.map fun α ↦ x / (x - α)).sum := by
  rw [mul_div_assoc, (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hx,
    ← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun α _ ↦ mul_one_div x (x - α)

theorem re_w (P : ℂ[X]) {x : ℂ} (hx : P.eval x ≠ 0) :
    (x * P.derivative.eval x / P.eval x).re =
      P.natDegree / 2 + (P.roots.map fun α ↦ (‖x‖ ^ 2 - ‖α‖ ^ 2) / (2 * ‖x - α‖ ^ 2)).sum := by
  have hroot : ∀ α ∈ P.roots, x ≠ α := by
    intro α hα h
    subst h
    exact hx (isRoot_of_mem_roots hα)
  rw [mul_deriv_div P hx, re_multiset_sum, Multiset.map_map]
  rw [Multiset.map_congr (f := Complex.re ∘ fun α ↦ x / (x - α))
      (g := fun α ↦ 1 / 2 + (‖x‖ ^ 2 - ‖α‖ ^ 2) / (2 * ‖x - α‖ ^ 2)) rfl
      (fun α hα ↦ re_div_sub x α (hroot α hα))]
  rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
    IsAlgClosed.card_roots_eq_natDegree, nsmul_eq_mul]
  ring

/-- If all roots lie on the unit circle, `‖N P(z) - z P'(z)‖ = ‖z P'(z)‖` on it. -/
theorem norm_sub_eq (P : ℂ[X]) (hP : ∀ α ∈ P.roots, ‖α‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(P.natDegree : ℂ) * P.eval z - z * P.derivative.eval z‖ = ‖z * P.derivative.eval z‖ := by
  rcases eq_or_ne (P.eval z) 0 with h | h
  · rw [h, mul_zero, zero_sub, norm_neg]
  set w := z * P.derivative.eval z / P.eval z with hwdef
  have hw : z * P.derivative.eval z = w * P.eval z := by rw [hwdef]; field_simp
  have hre : w.re = P.natDegree / 2 := by
    rw [hwdef, re_w P h]
    have : (P.roots.map fun α ↦ (‖z‖ ^ 2 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)) =
        P.roots.map fun _ ↦ (0 : ℝ) :=
      Multiset.map_congr rfl fun α hα ↦ by rw [hz, hP α hα]; simp
    rw [this, Multiset.map_const', Multiset.sum_replicate, smul_zero, add_zero]
  rw [hw, show (P.natDegree : ℂ) * P.eval z - w * P.eval z = ((P.natDegree : ℂ) - w) * P.eval z by
    ring, norm_mul, norm_mul]
  congr 1
  have h' : ‖(P.natDegree : ℂ) - w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [sq_norm_natCast_sub, hre]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- **Lax's inequality** for a polynomial with all its roots on the unit circle:
`‖P'(z)‖ ≤ (N/2) · supC P` on the circle. For `‖c‖ > supC P` the polynomial `c Xᴺ - P` has all its
roots in the open disk, which gives `‖z P'(z)‖ < ‖N c zᴺ - z P'(z)‖`; choosing the argument of `c`
yields the bound without Bernstein's inequality. -/
theorem lax (P : ℂ[X]) (hP : ∀ α ∈ P.roots, ‖α‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖P.derivative.eval z‖ ≤ P.natDegree / 2 * supC P := by
  set N := P.natDegree with hN
  set M := supC P with hMdef
  set D := P.derivative.eval z with hDdef
  have hM0 : 0 ≤ M := supC_nonneg P
  rcases eq_or_ne D 0 with hD | hD
  · rw [hD, norm_zero]; positivity
  have hN1 : 1 ≤ N := by
    by_contra h
    have h0 : P.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at h0
    obtain ⟨c, hc⟩ := h0
    apply hD
    rw [hDdef, ← hc, derivative_C, eval_zero]
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hDn : (0 : ℝ) < ‖D‖ := norm_pos_iff.2 hD
  have key : ∀ t : ℝ, M < t → ‖D‖ ≤ N * t / 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hM0 ht
    set c : ℂ := (t : ℂ) * (D / (‖D‖ : ℂ)) / z ^ (N - 1) with hc
    have hcn : ‖c‖ = t := by
      rw [hc, norm_div, norm_mul, norm_div, norm_pow, hz, one_pow, div_one]
      simp [abs_of_pos ht0, hD]
    set F : ℂ[X] := C c * X ^ N - P with hF
    have hlead : ‖P.coeff N‖ ≤ M := norm_coeff_le P le_rfl
    have hFc : F.coeff N ≠ 0 := by
      rw [hF, coeff_sub, coeff_C_mul_X_pow, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), sub_ne_zero]
      intro h
      rw [← h, hcn] at hlead
      linarith
    have hF0 : F ≠ 0 := fun h ↦ hFc (by rw [h, coeff_zero])
    have hFdeg : F.natDegree = N := by
      apply natDegree_eq_of_le_of_coeff_ne_zero _ hFc
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le c N) le_rfl)
    have hFroots : ∀ β ∈ F.roots, ‖β‖ < 1 := by
      intro β hβ
      have hβ' : F.eval β = 0 := (mem_roots hF0).1 hβ
      by_contra hb
      push Not at hb
      have e : c * β ^ N = P.eval β := by
        rw [hF, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hβ'
        exact hβ'
      have hle := norm_eval_le P le_rfl hb
      rw [← e, norm_mul, norm_pow, hcn] at hle
      have hp : 0 < ‖β‖ ^ N := by positivity
      nlinarith
    have hFz : F.eval z ≠ 0 := by
      intro h
      have := hFroots z ((mem_roots hF0).2 h)
      linarith
    set w := z * F.derivative.eval z / F.eval z with hwdef
    have hwF : (N : ℝ) / 2 < w.re := by
      rw [hwdef, re_w F hFz, hFdeg]
      have : 0 < (F.roots.map fun α ↦ (‖z‖ ^ 2 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum := by
        apply msum_pos
        · intro y hy
          obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hy
          have h1 := hFroots α hα
          have hne : z - α ≠ 0 := by
            rw [sub_ne_zero]; rintro rfl; linarith
          apply div_pos
          · rw [hz]; nlinarith [norm_nonneg α]
          · have := norm_pos_iff.2 hne; positivity
        · rw [Ne, Multiset.map_eq_zero, ← Multiset.card_eq_zero,
            IsAlgClosed.card_roots_eq_natDegree, hFdeg]
          omega
      linarith
    have hwmul : z * F.derivative.eval z = w * F.eval z := by rw [hwdef]; field_simp
    have h1 : ‖(N : ℂ) * F.eval z - z * F.derivative.eval z‖ < ‖z * F.derivative.eval z‖ := by
      rw [hwmul, show (N : ℂ) * F.eval z - w * F.eval z = ((N : ℂ) - w) * F.eval z by ring,
        norm_mul, norm_mul]
      apply mul_lt_mul_of_pos_right _ (norm_pos_iff.2 hFz)
      have hsq := sq_norm_natCast_sub N w
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
      have : ‖(N : ℂ) - w‖ ^ 2 < ‖w‖ ^ 2 := by rw [hsq]; nlinarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have h2 := norm_sub_eq P hP hz
    have hzN : z ^ N = z * z ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    have hFd : F.derivative.eval z = c * N * z ^ (N - 1) - D := by
      rw [hF, derivative_sub, derivative_C_mul_X_pow, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
        hDdef]
    have h3 : (N : ℂ) * F.eval z - z * F.derivative.eval z =
        -((N : ℂ) * P.eval z - z * D) := by
      rw [hFd, hF, eval_sub, eval_mul, eval_C, eval_pow, eval_X, hzN]
      ring
    rw [h3, norm_neg, h2, hFd] at h1
    have e : z * (c * N * z ^ (N - 1) - D) = z * (((N * t / ‖D‖ - 1 : ℝ) : ℂ) * D) := by
      have hzp : z ^ (N - 1) ≠ 0 := pow_ne_zero _ hz0
      have hDc : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast hDn.ne'
      rw [hc]
      push_cast
      field_simp
    rw [e, norm_mul, norm_mul, norm_mul, hz, one_mul, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have hs : 1 < |N * t / ‖D‖ - 1| := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_right hcon (norm_nonneg D)
      linarith
    have hpos : 0 < N * t / ‖D‖ := by
      have : (0 : ℝ) < N := by exact_mod_cast hN1
      positivity
    have hs' : 2 < N * t / ‖D‖ := by
      rcases le_or_gt 0 (N * t / ‖D‖ - 1) with h | h
      · rw [abs_of_nonneg h] at hs; linarith
      · rw [abs_of_neg h] at hs; linarith
    rw [lt_div_iff₀ hDn] at hs'
    linarith
  by_contra h
  push Not at h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have := key (M + (‖D‖ - N / 2 * M) / N) (by
    have : 0 < (‖D‖ - N / 2 * M) / N := div_pos (by linarith) hN0
    linarith)
  have e : (N : ℝ) * (M + (‖D‖ - N / 2 * M) / N) / 2 = N / 2 * M + (‖D‖ - N / 2 * M) / 2 := by
    field_simp
  rw [e] at this
  linarith


/-- Pointwise inequality: if `Re (x A'(x)/A(x)) ≥ N/2`, then
`N² ‖A(x)‖² ≤ 2 Re (N A(x) / (x A'(x))) ‖x A'(x)‖²`. -/
theorem pointwise {A : ℂ[X]} {x : ℂ} (ha : A.eval x ≠ 0) (N : ℕ)
    (hre : (N : ℝ) / 2 ≤ (x * A.derivative.eval x / A.eval x).re)
    (hd : x * A.derivative.eval x ≠ 0) :
    (N : ℝ) ^ 2 * ‖A.eval x‖ ^ 2 ≤
      2 * ((N : ℂ) * A.eval x / (x * A.derivative.eval x)).re * ‖x * A.derivative.eval x‖ ^ 2 := by
  set a := A.eval x
  set w := x * A.derivative.eval x / a with hw
  have hxa : x * A.derivative.eval x = w * a := by rw [hw]; field_simp
  have hw0 : w ≠ 0 := by rintro h; rw [h, zero_mul] at hxa; exact hd hxa
  rw [hxa, show (N : ℂ) * a / (w * a) = (N : ℂ) / w by field_simp]
  have hns : normSq w ≠ 0 := by rwa [Ne, normSq_eq_zero]
  have e1 : ((N : ℂ) / w).re = N * w.re / normSq w := by
    rw [div_re]; simp
  rw [e1, norm_mul, mul_pow, Complex.sq_norm w]
  have e2 : (N : ℝ) * w.re / normSq w * normSq w = N * w.re := by field_simp
  have hN : (0 : ℝ) ≤ N := by positivity
  calc (N : ℝ) ^ 2 * ‖a‖ ^ 2 ≤ 2 * (N * w.re) * ‖a‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hN (sq_nonneg ‖a‖)) (by linarith : 0 ≤ 2 * w.re - N)]
    _ = 2 * (N * w.re / normSq w * normSq w) * ‖a‖ ^ 2 := by rw [e2]
    _ = 2 * (N * w.re / normSq w) * (normSq w * ‖a‖ ^ 2) := by ring

/-- Outside the open unit disk, a polynomial with all its roots inside it does not vanish and
`Re (x A'(x)/A(x)) > N/2`. -/
theorem outside (A : ℂ[X]) (hN : 1 ≤ A.natDegree) (hA : ∀ α ∈ A.roots, ‖α‖ < 1) {x : ℂ}
    (hx : 1 ≤ ‖x‖) :
    A.eval x ≠ 0 ∧ (A.natDegree : ℝ) / 2 < (x * A.derivative.eval x / A.eval x).re := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hN
  have hax : A.eval x ≠ 0 := by
    intro h
    have := hA x ((mem_roots hA0).2 h)
    linarith
  refine ⟨hax, ?_⟩
  rw [re_w A hax]
  have : 0 < (A.roots.map fun α ↦ (‖x‖ ^ 2 - ‖α‖ ^ 2) / (2 * ‖x - α‖ ^ 2)).sum := by
    apply msum_pos
    · intro y hy
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hy
      have h1 := hA α hα
      have hne : x - α ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl; linarith
      apply div_pos
      · nlinarith [norm_nonneg α]
      · have := norm_pos_iff.2 hne; positivity
    · rw [Ne, Multiset.map_eq_zero, ← Multiset.card_eq_zero, IsAlgClosed.card_roots_eq_natDegree]
      omega
  linarith

theorem outside_deriv (A : ℂ[X]) (hN : 1 ≤ A.natDegree) (hA : ∀ α ∈ A.roots, ‖α‖ < 1) {x : ℂ}
    (hx : 1 ≤ ‖x‖) : x * A.derivative.eval x ≠ 0 := by
  intro h
  have hre := (outside A hN hA hx).2
  rw [h, zero_div, zero_re] at hre
  have : (0 : ℝ) < A.natDegree := by exact_mod_cast hN
  linarith

/-- Mean value at infinity: if all roots lie in the open unit disk, the average of
`N A(ζ) / (ζ A'(ζ))` on the unit circle is `1`. -/
theorem circleAverage_h (A : ℂ[X]) (hN : 1 ≤ A.natDegree) (hA : ∀ α ∈ A.roots, ‖α‖ < 1) :
    circleAverage (fun ζ ↦ (A.natDegree : ℂ) * A.eval ζ / (ζ * A.derivative.eval ζ)) 0 1 = 1 := by
  set N := A.natDegree with hNdef
  have hA0 : A ≠ 0 := by rintro rfl; simp [hNdef] at hN
  have hlead : A.coeff N ≠ 0 := by rw [hNdef]; exact leadingCoeff_ne_zero.2 hA0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hdeg' : A.derivative.natDegree ≤ N - 1 := natDegree_derivative_le A
  set K : ℂ → ℂ := fun u ↦ (N : ℂ) * (reflect N A).eval u / (reflect (N - 1) A.derivative).eval u
    with hK
  -- the denominator of `K` does not vanish on the closed disk
  have hden : ∀ u : ℂ, ‖u‖ ≤ 1 → (reflect (N - 1) A.derivative).eval u ≠ 0 := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero,
        coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ N)]
      apply mul_ne_zero hlead
      exact_mod_cast (show (N - 1 : ℕ) + 1 ≠ 0 by omega)
    · have hx : 1 ≤ ‖u⁻¹‖ := by rw [norm_inv]; exact one_le_inv₀ (norm_pos_iff.2 hu0) |>.2 hu
      let _ : Invertible u⁻¹ := invertibleOfNonzero (inv_ne_zero hu0)
      have e := eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ (N - 1) A.derivative hdeg'
      rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at e
      intro h0
      rw [h0, zero_mul] at e
      exact outside_deriv A hN hA hx (by rw [← e, mul_zero])
  have hdiff : DifferentiableOn ℂ K (closedBall 0 1) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    exact ((((reflect N A).differentiable u).const_mul _).div
      ((reflect (N - 1) A.derivative).differentiable u) (hden u hu)).differentiableWithinAt
  have hK0 : K 0 = 1 := by
    simp only [hK]
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_reflect, coeff_reflect,
      revAt_le (Nat.zero_le _), revAt_le (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero,
      coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    have : ((N - 1 : ℕ) : ℂ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
    rw [this]
    field_simp
  have hcl : DiffContOnCl ℂ K (ball (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact DifferentiableOn.diffContOnCl (by rwa [closure_ball _ one_ne_zero])
  have hEq : Set.EqOn (fun u ↦ (fun ζ ↦ (N : ℂ) * A.eval ζ / (ζ * A.derivative.eval ζ)) u⁻¹) K
      (sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro u hu
    rw [abs_one, mem_sphere_zero_iff_norm] at hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hx : 1 ≤ ‖u⁻¹‖ := by rw [norm_inv, hu, inv_one]
    let _ : Invertible u⁻¹ := invertibleOfNonzero (inv_ne_zero hu0)
    have e1 := eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ N A le_rfl
    have e2 := eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ (N - 1) A.derivative hdeg'
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at e1 e2
    have hd := outside_deriv A hN hA hx
    have hd' : A.derivative.eval u⁻¹ ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    simp only [hK, ← e1, ← e2]
    have hNp : (u⁻¹) ^ N = u⁻¹ * u⁻¹ ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hNp]
    have : (reflect (N - 1) A.derivative).eval u ≠ 0 := hden u hu.le
    field_simp
  calc circleAverage (fun ζ ↦ (N : ℂ) * A.eval ζ / (ζ * A.derivative.eval ζ)) 0 1
      = circleAverage (fun u ↦ (fun ζ ↦ (N : ℂ) * A.eval ζ / (ζ * A.derivative.eval ζ)) u⁻¹)
          0 1 := circleAverage_zero_one_congr_inv.symm
    _ = circleAverage K 0 1 := circleAverage_congr_sphere hEq
    _ = 1 := by rw [hcl.circleAverage, hK0]

/-- **O'Hara and Rodriguez (1974), Corollary 1**, in the case used by Tang: if `P` is not constant
and all its roots lie on the unit circle, then `∑ ‖cₖ‖² ≤ (sup ‖P‖)² / 2`. On the circle of radius
`R > 1`, `N² ‖P‖² ≤ 2 Re (N P / (z P')) ‖z P'‖²`, `‖z P'‖ ≤ Rᴺ (N/2) sup ‖P‖` by Lax's inequality, and
the average of `N P / (z P')` is `1`; Parseval and `R → 1` finish. -/
theorem ohara_rodriguez (P : ℂ[X]) (hP0 : P ≠ 0) (hN : 1 ≤ P.natDegree)
    (hP : ∀ α ∈ P.roots, ‖α‖ = 1) :
    ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 ≤ supC P ^ 2 / 2 := by
  set N := P.natDegree with hNdef
  set M := supC P with hMdef
  set S := ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 with hS
  have hM0 : 0 ≤ M := supC_nonneg P
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : ∀ β : ℂ, 1 ≤ ‖β‖ → ‖P.derivative.eval β‖ ≤ ‖β‖ ^ (N - 1) * (N / 2 * M) := by
    intro β hβ
    have h1 := norm_eval_le P.derivative (natDegree_derivative_le P) hβ
    have h2 : supC P.derivative ≤ N / 2 * M := supC_le _ fun z hz ↦ lax P hP hz
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have key : ∀ R : ℝ, 1 < R → S ≤ R ^ (2 * N) * M ^ 2 / 2 := by
    intro R hR
    have hR0 : (0 : ℝ) < R := by linarith
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    obtain ⟨A, hAdef⟩ : ∃ A : ℂ[X], A = P.comp (C (R : ℂ) * X) := ⟨_, rfl⟩
    have hA0 : A ≠ 0 := by
      rw [hAdef, Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hRc)]
      exact hP0
    have hAdeg : A.natDegree = N := by
      rw [hAdef, natDegree_comp, natDegree_C_mul_X _ hRc, mul_one]
    have hAeval : ∀ ζ, A.eval ζ = P.eval (R * ζ) := fun ζ ↦ by simp [hAdef]
    have hAder : ∀ ζ, A.derivative.eval ζ = R * P.derivative.eval (R * ζ) := fun ζ ↦ by
      simp [hAdef, derivative_comp]
    have hAroots : ∀ α ∈ A.roots, ‖α‖ < 1 := by
      intro α hα
      have h0 : A.eval α = 0 := (mem_roots hA0).1 hα
      rw [hAeval] at h0
      have h1 := hP _ ((mem_roots hP0).2 h0)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0] at h1
      nlinarith [norm_nonneg α]
    have hAN : 1 ≤ A.natDegree := hAdeg ▸ hN
    set B := R ^ N * (N / 2 * M) with hB
    obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ,
        h = fun ζ ↦ (A.natDegree : ℂ) * A.eval ζ / (ζ * A.derivative.eval ζ) := ⟨_, rfl⟩
    have hpt : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
        (N : ℝ) ^ 2 * ‖A.eval ζ‖ ^ 2 ≤ (2 * B ^ 2) * (h ζ).re := by
      intro ζ hζ
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      obtain ⟨ha, hre⟩ := outside A hAN hAroots hζ.symm.le
      have hd := outside_deriv A hAN hAroots hζ.symm.le
      have hp := pointwise ha A.natDegree hre.le hd
      rw [hAdeg] at hp
      have hb : ‖ζ * A.derivative.eval ζ‖ ≤ B := by
        rw [hAder, norm_mul, hζ, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR0]
        have hRz : ‖(R : ℂ) * ζ‖ = R := by
          rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
        have h3 := hD ((R : ℂ) * ζ) (by rw [hRz]; exact hR.le)
        rw [hRz] at h3
        calc R * ‖P.derivative.eval (R * ζ)‖ ≤ R * (R ^ (N - 1) * (N / 2 * M)) := by gcongr
          _ = B := by
            rw [hB, ← mul_assoc, ← pow_succ']
            congr 2
            omega
      have hpos : 0 < (N : ℝ) ^ 2 * ‖A.eval ζ‖ ^ 2 := by
        have := norm_pos_iff.2 ha; positivity
      have hre0 : 0 ≤ (h ζ).re := by
        by_contra hneg
        push Not at hneg
        have : 2 * (h ζ).re * ‖ζ * A.derivative.eval ζ‖ ^ 2 ≤ 0 := by
          have := sq_nonneg ‖ζ * A.derivative.eval ζ‖
          nlinarith
        rw [hh, hAdeg] at this
        linarith
      calc (N : ℝ) ^ 2 * ‖A.eval ζ‖ ^ 2
          ≤ 2 * (h ζ).re * ‖ζ * A.derivative.eval ζ‖ ^ 2 := by rw [hh, hAdeg]; exact hp
        _ ≤ 2 * (h ζ).re * B ^ 2 := by gcongr
        _ = (2 * B ^ 2) * (h ζ).re := by ring
    have hcontA : Continuous fun ζ : ℂ ↦ (N : ℝ) ^ 2 * ‖A.eval ζ‖ ^ 2 := by
      have := A.continuous; fun_prop
    have hconth : ContinuousOn h (sphere (0 : ℂ) |(1 : ℝ)|) := by
      have h1 : ContinuousOn (fun ζ : ℂ ↦ (A.natDegree : ℂ) * A.eval ζ) (sphere (0 : ℂ) |(1 : ℝ)|) :=
        (continuous_const.mul A.continuous).continuousOn
      have h2 : ContinuousOn (fun ζ : ℂ ↦ ζ * A.derivative.eval ζ) (sphere (0 : ℂ) |(1 : ℝ)|) :=
        (continuous_id.mul A.derivative.continuous).continuousOn
      have h3 : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, ζ * A.derivative.eval ζ ≠ 0 := by
        intro ζ hζ
        rw [abs_one, mem_sphere_zero_iff_norm] at hζ
        exact outside_deriv A hAN hAroots hζ.symm.le
      rw [hh]
      exact ContinuousOn.div (f := fun ζ : ℂ ↦ (A.natDegree : ℂ) * A.eval ζ)
        (g := fun ζ : ℂ ↦ ζ * A.derivative.eval ζ) h1 h2 h3
    have hint_h : CircleIntegrable h 0 1 := hconth.circleIntegrable'
    have hre_c : ContinuousOn (fun ζ ↦ (h ζ).re) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      Complex.continuous_re.comp_continuousOn hconth
    have hint2 : CircleIntegrable (fun ζ ↦ (2 * B ^ 2) * (h ζ).re) 0 1 :=
      (ContinuousOn.mul (f := fun _ ↦ 2 * B ^ 2) continuousOn_const hre_c).circleIntegrable'
    have hint1 : CircleIntegrable (fun ζ : ℂ ↦ (N : ℝ) ^ 2 * ‖A.eval ζ‖ ^ 2) 0 1 :=
      hcontA.continuousOn.circleIntegrable'
    have hmono := circleAverage_mono hint1 hint2 hpt
    have eA : circleAverage (fun ζ : ℂ ↦ (N : ℝ) ^ 2 * ‖A.eval ζ‖ ^ 2) 0 1 =
        (N : ℝ) ^ 2 * circleAverage (fun ζ : ℂ ↦ ‖A.eval ζ‖ ^ 2) 0 1 := by
      have := circleAverage_fun_smul (a := (N : ℝ) ^ 2) (f := fun ζ : ℂ ↦ ‖A.eval ζ‖ ^ 2)
        (c := 0) (R := 1)
      simpa only [smul_eq_mul] using this
    have eB : circleAverage (fun ζ ↦ (2 * B ^ 2) * (h ζ).re) 0 1 = 2 * B ^ 2 := by
      have e1 : circleAverage (fun ζ ↦ (2 * B ^ 2) * (h ζ).re) 0 1 =
          (2 * B ^ 2) * circleAverage (fun ζ ↦ (h ζ).re) 0 1 := by
        have := circleAverage_fun_smul (a := 2 * B ^ 2) (f := fun ζ : ℂ ↦ (h ζ).re)
          (c := 0) (R := 1)
        simpa only [smul_eq_mul] using this
      have e2 : circleAverage (fun ζ ↦ (h ζ).re) 0 1 = (circleAverage h 0 1).re :=
        reCLM.circleAverage_comp_comm hint_h
      rw [e1, e2, hh, circleAverage_h A hAN hAroots, one_re, mul_one]
    rw [eA, eB, ← sum_sq_norm_coeff_eq_circleAverage] at hmono
    have hsupp : A.support = P.support := by
      ext i
      simp [mem_support_iff, hAdef, hRc]
    have hSA : S ≤ ∑ i ∈ A.support, ‖A.coeff i‖ ^ 2 := by
      rw [hsupp, hS]
      apply Finset.sum_le_sum
      intro i _
      rw [hAdef, comp_C_mul_X_coeff, norm_mul, mul_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR0]
      have : 1 ≤ (R ^ i) ^ 2 := one_le_pow₀ (one_le_pow₀ hR.le)
      have := sq_nonneg ‖P.coeff i‖
      nlinarith
    have e3 : 2 * B ^ 2 = (N : ℝ) ^ 2 * (R ^ (2 * N) * M ^ 2 / 2) := by
      rw [hB, pow_mul]; ring
    rw [e3] at hmono
    have := (mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).1 hmono
    linarith
  have ht : Tendsto (fun R : ℝ ↦ R ^ (2 * N) * M ^ 2 / 2) (𝓝[>] 1) (𝓝 (M ^ 2 / 2)) := by
    have hc : Continuous fun R : ℝ ↦ R ^ (2 * N) * M ^ 2 / 2 := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun R hR ↦ key R hR)

end LeanAportes.ErdosSzekeresTang

end
