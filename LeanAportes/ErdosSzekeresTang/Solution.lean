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

public import LeanAportes.ErdosSzekeresTang.Tang
public import LeanAportes.ErdosSzekeresTang.Lax

@[expose] public section

/-! # Erdős problem 256: Tang's bound `f(n) ≥ 2 √n`

The statement `two_mul_sqrt_le_f` of `Challenge.lean`, over the same definitions, copied below.
For `P = ∏ (1 - z^{aᵢ}) = ∑ cₖ zᵏ`, Tang's Theorem 3.2 (`Tang.lean`) gives `∑ cₖ² ≥ 2n`, because
`(1 - z)ⁿ` divides `P`. All roots of `P` are roots of unity, so the O'Hara–Rodriguez bound
(`Lax.lean`) gives `(sup ‖P‖)² ≥ 2 ∑ cₖ² ≥ 4n`.

* [ErSz59] Erdős, P. and Szekeres, G., *On the product $\prod_{k=1}^{n}(1-z^{a_k})$*. Acad. Serbe
  Sci. Publ. Inst. Math. (1959), 29-34.
* [Ta26] Q. Tang, *An improved lower bound for Erdős–Szekeres products*, Proc. Amer. Math. Soc. 154
  (2026), 3381-3388, arXiv:2509.14182.
* P. J. O'Hara and R. S. Rodriguez, *Some properties of self-inversive polynomials*, Proc. Amer.
  Math. Soc. 44 (1974), 331-335.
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

open Polynomial Metric Complex Real Finset

namespace LeanAportes.ErdosSzekeresTang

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

/-- For every admissible `a`, `supNorm a ≥ 2 √n`. -/
theorem two_sqrt_le_supNorm {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    2 * √(n : ℝ) ≤ Erdos256.supNorm a := by
  set P : ℤ[X] := ∏ i, (1 - X ^ a i) with hPdef
  set Q : ℂ[X] := P.map (Int.castRingHom ℂ) with hQdef
  have hQ : ∀ z : ℂ, Q.eval z = ∏ i, (1 - z ^ a i) := by
    intro z
    simp [Q, P, Polynomial.map_prod, eval_prod]
  have hsup : Erdos256.supNorm a = supC Q := by
    simp only [Erdos256.supNorm, supC, hQ]
  rw [hsup]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using supC_nonneg Q
  have hP0 : P ≠ 0 := prod_ne_zero a ha
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hP0
  have hroots : ∀ α ∈ Q.roots, ‖α‖ = 1 := by
    intro α hα
    have h0 : Q.eval α = 0 := (mem_roots hQ0).1 hα
    rw [hQ, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    have h1 : α ^ a i = 1 := (sub_eq_zero.1 hi).symm
    have h2 : ‖α‖ ^ a i = 1 := by rw [← norm_pow, h1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg α) (by have := ha i; omega)).1 h2
  have hdeg : 1 ≤ Q.natDegree := by
    by_contra h
    have h0 : Q.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at h0
    obtain ⟨c, hc⟩ := h0
    have h1 : Q.eval 1 = 0 := by
      rw [hQ]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)
    rw [← hc, eval_C] at h1
    exact hQ0 (by rw [← hc, h1, C_0])
  have hS : (2 * (n : ℝ)) ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ ^ 2 := by
    have h1 := sum_sq_ge P hP0 (pow_dvd_prod a)
    have h2 := parseval_int P
    rw [sum_sq_norm_coeff_eq_circleAverage, ← h2]
    exact_mod_cast h1
  have hOR := ohara_rodriguez Q hQ0 hdeg hroots
  have hM0 := supC_nonneg Q
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hsq := Real.sq_sqrt hn0
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  nlinarith

end LeanAportes.ErdosSzekeresTang

namespace Erdos256

open Real

/--
Tang [Ta26, Theorem 1.2] proved that $f(n) \ge 2\sqrt{n}$ for every $n$.
-/
theorem two_mul_sqrt_le_f (n : ℕ) : 2 * √(n : ℝ) ≤ f n := by
  refine le_csInf ⟨_, fun _ ↦ 1, fun _ ↦ le_rfl, monotone_const, rfl⟩ ?_
  rintro _ ⟨a, ha, -, rfl⟩
  exact LeanAportes.ErdosSzekeresTang.two_sqrt_le_supNorm a ha

end Erdos256

end
