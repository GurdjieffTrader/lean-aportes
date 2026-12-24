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

public import LeanAportes.ErdosSzekeresLower.Tang

@[expose] public section

/-! # Erdős problem 256: `f(n) > √(2n)`

The statement `erdos_256.variants.sqrt_two_mul_lt_f` of `Challenge.lean`, over the same definitions,
copied below. For `P = ∏ (1 - z^{aᵢ})` let `S = ∑ cₖ²` and `T` the sum of the squares of the
coefficients of `P²`. Tang's Theorem 3.2 (`Tang.lean`) gives `S ≥ 2n`. By Parseval, `S` and `T` are
the averages of `|P|²` and `|P|⁴` on the unit circle, so `T ≤ ‖P‖∞² S`, and `T - S²` is the average of
`(|P|² - S)²`, which is positive because `P(1) = 0`. As `T` and `S` are integers, `T ≥ S² + 1`, hence
`‖P‖∞² ≥ S + 1/S ≥ 2n + 1/(2n)` for every choice of exponents, and `f(n) ≥ √(2n + 1/(2n))`.

* [ErSz59] Erdős, P. and Szekeres, G., *On the product $\prod_{k=1}^{n}(1-z^{a_k})$*. Acad. Serbe
  Sci. Publ. Inst. Math. (1959), 29-34.
* Q. Tang, *An improved lower bound for Erdős–Szekeres products*, arXiv:2509.14182 (2025).
* [erdosproblems.com/256](https://www.erdosproblems.com/256)
-/

namespace Erdos256

open Metric

/-- The supremum of $\lvert\prod_i (1 - z^{a_i})\rvert$ on the unit circle. -/
noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)

/--
$f(n)$ is the largest constant such that
$\max_{|z|=1} \lvert\prod_i (1 - z^{a_i})\rvert \ge f(n)$
for every integers $1 \le a_1 \le \cdots \le a_n$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a}

end Erdos256

open Polynomial Finset Real Metric

namespace LeanAportes.ErdosSzekeresLower

/-- The circle average of a continuous nonnegative function that is positive at `1` is positive. -/
theorem circleAverage_pos {h : ℂ → ℝ} (hc : Continuous h) (h0 : ∀ z, 0 ≤ h z) (h1 : 0 < h 1) :
    0 < circleAverage h 0 1 := by
  rw [circleAverage_def, smul_eq_mul]
  refine mul_pos (inv_pos.2 two_pi_pos) (intervalIntegral.integral_pos two_pi_pos ?_
    (fun x _ => h0 _) ⟨0, ⟨le_rfl, two_pi_pos.le⟩, by simpa [circleMap] using h1⟩)
  exact (hc.comp (continuous_circleMap 0 1)).continuousOn

theorem pow_dvd_prod {n : ℕ} (a : Fin n → ℕ) :
    (X - C 1) ^ n ∣ ∏ i, (1 - X ^ a i : ℤ[X]) := by
  have : (X - C 1 : ℤ[X]) ^ n = ∏ _i : Fin n, (X - C 1) := by simp
  rw [this]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (X : ℤ[X]) 1 (a i)
  rw [one_pow] at this
  simpa using dvd_neg.mpr this

theorem prod_ne_zero {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∏ i, (1 - X ^ a i : ℤ[X]) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _ h
  have := congrArg (fun p ↦ p.coeff 0) h
  have h0 : a i ≠ 0 := by have := ha i; omega
  simp [coeff_X_pow, h0.symm] at this

/-- Parseval's identity with integer coefficients. -/
theorem parseval_int (p : ℤ[X]) :
    ((∑ i ∈ p.support, p.coeff i ^ 2 : ℤ) : ℝ) =
      circleAverage (fun z ↦ ‖(p.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1 := by
  rw [← sum_sq_norm_coeff_eq_circleAverage, support_map_of_injective _ (RingHom.injective_int _)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [coeff_map, Complex.norm_intCast, sq_abs]

theorem sum_sq_ge {n : ℕ} (p : ℤ[X]) (hp : p ≠ 0) (h : (X - C 1) ^ n ∣ p) :
    2 * (n : ℤ) ≤ ∑ i ∈ p.support, p.coeff i ^ 2 := by
  have h1 := two_mul_le_sum_natAbs p hp n h
  have h2 : ∑ i ∈ range (p.natDegree + 1), (p.coeff i).natAbs =
      ∑ i ∈ p.support, (p.coeff i).natAbs := by
    refine (Finset.sum_subset (supp_subset_range_natDegree_succ) fun i _ hi => ?_).symm
    rw [notMem_support_iff] at hi; simp [hi]
  rw [h2] at h1
  calc 2 * (n : ℤ) ≤ ((∑ i ∈ p.support, (p.coeff i).natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    _ ≤ ∑ i ∈ p.support, p.coeff i ^ 2 := by
      push_cast
      exact Finset.sum_le_sum fun i _ => by rw [← Int.natCast_natAbs]; exact Int.natAbs_le_self_sq _

/-- The uniform bound: `Erdos256.supNorm a ≥ √(2n + 1/(2n))` for every admissible `a`. -/
theorem sqrt_le_supNorm {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    √(2 * n + 1 / (2 * n)) ≤ Erdos256.supNorm a := by
  set P : ℤ[X] := ∏ i, (1 - X ^ a i)
  set Q : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hQ : ∀ z : ℂ, Q.eval z = ∏ i, (1 - z ^ a i) := by
    intro z
    simp [Q, P, Polynomial.map_prod, eval_prod]
  have hQ2 : ∀ z : ℂ, ((P ^ 2).map (Int.castRingHom ℂ)).eval z = (Q.eval z) ^ 2 := by
    intro z; simp [Q, Polynomial.map_pow]
  set g : ℂ → ℝ := fun z ↦ ‖Q.eval z‖ ^ 2
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ z, 0 ≤ g z := fun z => by positivity
  set S : ℤ := ∑ i ∈ P.support, P.coeff i ^ 2
  set T : ℤ := ∑ i ∈ (P ^ 2).support, (P ^ 2).coeff i ^ 2
  have hS : (S : ℝ) = circleAverage g 0 1 := parseval_int P
  have hT : (T : ℝ) = circleAverage (fun z ↦ g z ^ 2) 0 1 := by
    rw [parseval_int (P ^ 2)]
    congr 1; funext z
    rw [hQ2, norm_pow]
  have hP0 : P ≠ 0 := prod_ne_zero a ha
  have hSn : 2 * (n : ℤ) ≤ S := sum_sq_ge P hP0 (pow_dvd_prod a)
  have hSr : (2 * n : ℝ) ≤ S := by exact_mod_cast hSn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the upper bound by the supremum
  set M := Erdos256.supNorm a
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1) := by
    refine ⟨2 ^ n, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    dsimp only
    rw [norm_prod]
    calc ∏ i, ‖1 - z ^ a i‖ ≤ ∏ _i : Fin n, (2 : ℝ) := by
          gcongr with i
          calc ‖1 - z ^ a i‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ a i‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, hz]; norm_num
      _ = 2 ^ n := by simp
  have hle : ∀ z ∈ sphere (0 : ℂ) 1, g z ≤ M ^ 2 := by
    intro z hz
    have : ‖Q.eval z‖ ≤ M := by rw [hQ]; exact le_csSup hbdd ⟨z, hz, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hgi : ∀ {h : ℂ → ℝ}, Continuous h → CircleIntegrable h 0 1 :=
    fun hc => hc.continuousOn.circleIntegrable'
  have hTM : (T : ℝ) ≤ M ^ 2 * S := by
    rw [hT, hS, ← smul_eq_mul, ← circleAverage_fun_smul]
    refine circleAverage_mono (hgi (by fun_prop)) (hgi (by fun_prop)) fun z hz => ?_
    rw [abs_one] at hz
    rw [smul_eq_mul, sq]
    exact mul_le_mul_of_nonneg_right (hle z hz) (hg0 z)
  -- strict Jensen inequality
  have hvar : (T : ℝ) - (S : ℝ) ^ 2 = circleAverage (fun z ↦ (g z - S) ^ 2) 0 1 := by
    have he : (fun z ↦ (g z - S) ^ 2) =
        fun z ↦ (g z ^ 2 - (2 * (S : ℝ)) • g z) + (S : ℝ) ^ 2 := by
      funext z; rw [smul_eq_mul]; ring
    rw [he, circleAverage_fun_add (hgi (by fun_prop)) (hgi continuous_const),
      circleAverage_fun_sub (hgi (by fun_prop)) (hgi (by fun_prop)), circleAverage_fun_smul,
      circleAverage_const, ← hT, ← hS, smul_eq_mul]
    ring
  have hg1 : g 1 = 0 := by
    have : Q.eval 1 = 0 := by
      rw [hQ]
      exact Finset.prod_eq_zero (i := ⟨0, hn⟩) (Finset.mem_univ _) (by simp)
    simp [g, this]
  have hpos : 0 < (T : ℝ) - (S : ℝ) ^ 2 := by
    rw [hvar]
    refine circleAverage_pos (by fun_prop) (fun z => by positivity) ?_
    rw [hg1]
    have : (0 : ℝ) < S := by linarith
    rw [zero_sub, neg_sq]
    positivity
  have hTS : S ^ 2 + 1 ≤ T := by
    have : (S : ℝ) ^ 2 < T := by linarith
    have : S ^ 2 < T := by exact_mod_cast this
    omega
  have hTSr : (S : ℝ) ^ 2 + 1 ≤ T := by exact_mod_cast hTS
  -- conclusion
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_csSup hbdd ⟨1, by simp, rfl⟩)
  rw [← Real.sqrt_sq hM0]
  apply Real.sqrt_le_sqrt
  have hSpos : (0 : ℝ) < S := by linarith
  have h2n : (0 : ℝ) < 2 * n := by linarith
  have key : (S : ℝ) ^ 2 + 1 ≤ M ^ 2 * S := hTSr.trans hTM
  rw [show (2 * n : ℝ) + 1 / (2 * n) = (4 * n ^ 2 + 1) / (2 * n) by field_simp; ring,
    div_le_iff₀ h2n]
  have hfac : 0 ≤ ((S : ℝ) - 2 * n) * (2 * n * S - 1) := by
    apply mul_nonneg (by linarith); nlinarith
  nlinarith

end LeanAportes.ErdosSzekeresLower

namespace Erdos256

open Real

/--
Erdős and Szekeres [ErSz59] stated that $f(n) > \sqrt{2n}$. Their argument has a gap; the proof here is
the one described in the module docstring, from Tang's bound and Parseval.
-/
theorem erdos_256.variants.sqrt_two_mul_lt_f (n : ℕ) (hn : 0 < n) :
    √(2 * (n : ℝ)) < f n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : √(2 * n + 1 / (2 * n)) ≤ f n := by
    refine le_csInf ⟨_, fun _ ↦ 1, fun _ ↦ le_rfl, monotone_const, rfl⟩ ?_
    rintro _ ⟨a, ha, -, rfl⟩
    exact LeanAportes.ErdosSzekeresLower.sqrt_le_supNorm hn a ha
  refine lt_of_lt_of_le (Real.sqrt_lt_sqrt (by positivity) ?_) hlow
  have : 0 < 1 / (2 * (n : ℝ)) := by positivity
  linarith

end Erdos256

end
