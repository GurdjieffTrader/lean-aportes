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

/-! The definitions `supNorm` and `f`, the notation `≪` and the statements
`erdos_256.variants.belov_konyagin` and `erdos_256.variants.odlyzko` are copied verbatim from
google-deepmind/formal-conjectures (commit eba4bb653), FormalConjectures/ErdosProblems/256.lean and
FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean, without the `@[category]` attributes.

* [BeKo96] Belov, A. S. and Konyagin, S. V., *An estimate for the free term of a nonnegative
  trigonometric polynomial with integer coefficients*. Mat. Zametki 59 (1996), 627-629. English
  translation in Math. Notes 59 (1996), 451-453.
* [Od82] Odlyzko, A. M., *Minima of cosine sums and maxima of polynomials on the unit circle*.
  J. London Math. Soc. (2) 26 (1982), 412-420.
* [erdosproblems.com/256](https://www.erdosproblems.com/256) -/

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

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

/-!
# Products `∏ (1 - z ^ a i)` that are small on the whole unit circle

Let `f n` be the least possible maximum of `|∏ (1 - z ^ a i)|` on `|z| = 1` over `n` positive
integers `a i`. Then `log f n = O((log n) ^ 4)`.

1. *From products to cosine sums* (`prod_norm_le`). If `∑ cos (a i θ) ≥ -c` for all `θ`, then
   `|∏ (1 - z ^ a i)| ≤ exp (1 + 2 c log (∑ a i + 1))`. Inside the disc `log |1 - u ^ k|` is a
   power series, and Schwarz's lemma bounds the real part of `∑ u ^ a i` below by `-2 c |u|`
   (`re_lower`).
2. *Cosine sums with `c = O((log n) ^ 3)`* (`exists_expo`). The exponents are a union of intervals
   `[1, l]`, so the cosine sum is a sum of Dirichlet kernels. For each scale `2 ^ i` the lengths
   come in pairs `ω`, `2 ^ i - 1 - ω` with `ω` chosen among the `2 ^ i` possible values, so the
   number of exponents does not depend on the choice. The mean of a kernel over `ω` is a Fejér
   kernel, which is nonnegative, and large where `θ` is about `1 / 2 ^ i`. With about `(log n) ^ 2`
   pairs at each scale, some choice stays close to the mean at all the points of a fine grid
   (`select`, `exists_lengths`). One more interval makes the number of exponents exactly `n`.
-/

open Finset

namespace BelovKonyagin

open Erdos256 (supNorm f)

/-- A function with real part at least `-c` on the unit circle and value `0` at the origin has
real part at least `-2 c |z|` inside the disc. -/
theorem re_lower {H : ℂ → ℂ} (hd : Differentiable ℂ H) (h0 : H 0 = 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ z : ℂ, ‖z‖ = 1 → -c ≤ (H z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    -(2 * c * ‖z‖) ≤ (H z).re := by
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) 1, -c ≤ (H w).re := by
    intro w hw
    have hdiff : Differentiable ℂ (fun v => Complex.exp (-H v)) := hd.neg.cexp
    have := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
      Metric.isBounded_ball hdiff.diffContOnCl (C := Real.exp c) (fun v hv => by
        rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hv
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_exp.2 (by linarith [h v hv])) (subset_closure hw)
    rw [Complex.norm_exp, Complex.neg_re] at this
    linarith [Real.exp_le_exp.1 this]
  have hre : ∀ w : ℂ, (H w + (2 * c : ℝ)).re = (H w).re + 2 * c := fun w => by
    rw [Complex.add_re, Complex.ofReal_re]
  have him : ∀ w : ℂ, (H w + (2 * c : ℝ)).im = (H w).im := fun w => by
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, H w + (2 * c : ℝ) ≠ 0 := by
    intro w hw h1
    have h2 := congrArg Complex.re h1
    rw [hre, Complex.zero_re] at h2
    linarith [hball w hw]
  have key := Complex.norm_le_norm_of_mapsTo_ball (f := fun w => H w / (H w + (2 * c : ℝ)))
    (R := 1) (z := z) (hd.differentiableOn.div (hd.differentiableOn.add_const _) hne)
    (fun w hw => by
      rw [mem_closedBall_zero_iff, norm_div]
      refine div_le_one_of_le₀ (le_of_sq_le_sq ?_ (norm_nonneg _)) (norm_nonneg _)
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre, him]
      nlinarith [hball w hw]) (by simp [h0]) hz
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hb := hball z hzb
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z hzb))] at key
  have k2 := pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm (H z + _), Complex.normSq_apply,
    Complex.normSq_apply, hre, him] at k2
  set x := (H z).re
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr hz.le
  have k3 : (-x) ^ 2 ≤ (r * (x + 2 * c)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr2) (mul_self_nonneg (H z).im)]
  have k4 := le_of_sq_le_sq k3 (mul_nonneg hr (by linarith))
  rcases le_total 0 x with hx | hx
  · nlinarith [mul_nonneg hc.le hr]
  · nlinarith [mul_nonneg hr (neg_nonneg.2 hx)]

/-- The sum of `log |1 - u ^ k|` over `k ∈ A` as a power series in `u`. -/
theorem hasSum_log (A : Multiset ℕ) (hA : ∀ k ∈ A, 1 ≤ k) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun j : ℕ => (A.map (fun k => (u ^ j) ^ k)).sum.re / j)
      (-(A.map (fun k => Real.log ‖1 - u ^ k‖)).sum) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons k A ih =>
    have hk : 1 ≤ k := hA k (by simp)
    have h1 : ‖u ^ k‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by omega)
    have h2 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h1)
    have h3 := h2.add (ih fun k hk => hA k (by simp [hk]))
    convert h3 using 1
    · funext j
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, add_div]
      congr 1
      rw [← pow_mul, ← pow_mul, mul_comm, Complex.div_natCast_re]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Complex.neg_re, Complex.log_re]
      ring

/-- For `|w| = 1` and `0 ≤ r ≤ 1`, the distance from `r w` to `1` is at least `r |1 - w|`. -/
theorem radial {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r * ‖1 - w‖ ≤ ‖1 - (r : ℂ) * w‖ := by
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this; linarith
  have hx : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_sub]
  have e1 : r ^ 2 * ((1 - w.re) * (1 - w.re) + -w.im * -w.im) = r ^ 2 * (2 - 2 * w.re) := by
    linear_combination r ^ 2 * hw2
  have e2 : (1 - r * w.re) * (1 - r * w.re) + -(r * w.im) * -(r * w.im)
      = 1 - 2 * r * w.re + r ^ 2 := by linear_combination r ^ 2 * hw2
  rw [e1, e2]
  nlinarith [mul_nonneg (sub_nonneg.2 hr1) (mul_nonneg hr (sub_nonneg.2 hx)),
    mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr1)]

theorem prod_radial (A : Multiset ℕ) {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ A.sum * (A.map (fun k => ‖1 - z ^ k‖)).prod
      ≤ (A.map (fun k => ‖1 - ((r : ℂ) * z) ^ k‖)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons k A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
    have h1 := radial (w := z ^ k) (by rw [norm_pow, hz, one_pow]) (pow_nonneg hr k)
      (pow_le_one₀ hr hr1)
    rw [Complex.ofReal_pow, ← mul_pow] at h1
    have h2 : 0 ≤ (A.map (fun k => ‖1 - z ^ k‖)).prod :=
      Multiset.prod_nonneg (by simp only [Multiset.mem_map]; rintro _ ⟨k, _, rfl⟩; positivity)
    calc r ^ k * r ^ A.sum * (‖1 - z ^ k‖ * (A.map (fun k => ‖1 - z ^ k‖)).prod)
        = (r ^ k * ‖1 - z ^ k‖) * (r ^ A.sum * (A.map (fun k => ‖1 - z ^ k‖)).prod) := by ring
      _ ≤ _ := mul_le_mul h1 ih (by positivity) (norm_nonneg _)

theorem prod_exp_log (A : Multiset ℕ) (hA : ∀ k ∈ A, 1 ≤ k) {u : ℂ} (hu : ‖u‖ < 1) :
    (A.map (fun k => ‖1 - u ^ k‖)).prod
      = Real.exp (A.map (fun k => Real.log ‖1 - u ^ k‖)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons k A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Real.exp_add]
    rw [ih fun k hk => hA k (by simp [hk]), Real.exp_log]
    have hk : 1 ≤ k := hA k (by simp)
    have h1 : ‖u ^ k‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by omega)
    refine norm_pos_iff.2 fun h => ?_
    rw [← sub_eq_zero.1 h, norm_one] at h1
    exact lt_irrefl _ h1

/-- From a lower bound for the cosine sum of the exponents `A` to an upper bound for the product of
the `|1 - z ^ k|` on the unit circle. -/
theorem prod_norm_le (A : Multiset ℕ) (hA : ∀ k ∈ A, 1 ≤ k) (hD : 1 ≤ A.sum) {c : ℝ} (hc : 0 < c)
    (h : ∀ z : ℂ, ‖z‖ = 1 → -c ≤ (A.map (fun k => z ^ k)).sum.re) {z : ℂ} (hz : ‖z‖ = 1) :
    (A.map (fun k => ‖1 - z ^ k‖)).prod ≤ Real.exp (1 + 2 * c * Real.log (A.sum + 1)) := by
  set D := A.sum
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set r : ℝ := D / (D + 1) with hrdef
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hu : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hu1 : ‖(r : ℂ) * z‖ < 1 := by rw [hu]; exact hr1
  have hdiff : Differentiable ℂ (fun v : ℂ => (A.map (fun k => v ^ k)).sum) := by
    clear h hA hD hD0 hrdef hr hr1 hu hu1
    induction A using Multiset.induction_on with
    | empty => simp
    | cons k A ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (differentiable_id.pow k).add ih
  have hzero : (A.map (fun k => (0 : ℂ) ^ k)).sum = 0 := by
    refine Multiset.sum_eq_zero ?_
    simp only [Multiset.mem_map]
    rintro _ ⟨k, hk, rfl⟩
    exact zero_pow (by have := hA k hk; omega)
  have s1 := hasSum_log A hA hu1
  have s2 := (hasSum_log {1} (by simp) (u := (r : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hr1)).mul_left (-(2 * c))
  have s3 := hasSum_le (fun j => ?_) s2 s1
  · have e1 : ‖(1 : ℂ) - (r : ℂ) ^ 1‖ = 1 / (D + 1) := by
      rw [pow_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), hrdef]
      field_simp; ring
    simp only [Multiset.map_singleton, Multiset.sum_singleton, e1, one_div, Real.log_inv] at s3
    have p1 := prod_radial A hz hr.le hr1.le
    rw [prod_exp_log A hA hu1] at p1
    have p2 : 1 ≤ Real.exp 1 * r ^ D := by
      have q1 : (1 / r) ^ D ≤ Real.exp 1 := by
        have q2 : 1 / r ≤ Real.exp (1 / D) := by
          have := Real.add_one_le_exp (1 / (D : ℝ))
          refine le_trans (le_of_eq ?_) this
          rw [hrdef]; field_simp; ring
        calc (1 / r) ^ D ≤ Real.exp (1 / D) ^ D := pow_le_pow_left₀ (by positivity) q2 _
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at q1
      exact q1
    have p0 : 0 ≤ (A.map (fun k => ‖1 - z ^ k‖)).prod :=
      Multiset.prod_nonneg (by simp only [Multiset.mem_map]; rintro _ ⟨k, _, rfl⟩; positivity)
    calc (A.map (fun k => ‖1 - z ^ k‖)).prod
        ≤ (Real.exp 1 * r ^ D) * (A.map (fun k => ‖1 - z ^ k‖)).prod :=
          le_mul_of_one_le_left p0 p2
      _ = Real.exp 1 * (r ^ D * (A.map (fun k => ‖1 - z ^ k‖)).prod) := by ring
      _ ≤ Real.exp 1 * Real.exp (2 * c * Real.log (D + 1)) := by
          gcongr
          exact p1.trans (Real.exp_le_exp.2 (by linarith))
      _ = _ := by rw [← Real.exp_add]
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      have hn : ‖((r : ℂ) * z) ^ j‖ = r ^ j := by rw [norm_pow, hu]
      have := re_lower hdiff hzero hc h (z := ((r : ℂ) * z) ^ j)
        (by rw [hn]; exact pow_lt_one₀ hr.le hr1 (by omega))
      rw [hn] at this
      simp only [Multiset.map_singleton, Multiset.sum_singleton, pow_one]
      rw [← Complex.ofReal_pow, Complex.ofReal_re, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hj'.le

/-- Choosing one value for each variable so that no test sum is far from its mean. -/
theorem select {ι κ : Type*} [DecidableEq ι] (s : Finset ι) (Q : Finset κ) (N : ι → ℕ)
    (hN : ∀ i, 0 < N i) (g : ι → ℕ → κ → ℝ) {σ : ℝ} (hσ1 : σ ≤ 1)
    (hg : ∀ i ω j, |g i ω j| ≤ σ) (h0 : ∀ i j, ∑ ω ∈ range (N i), g i ω j = 0) :
    ∃ ω : ι → ℕ, (∀ i, ω i < N i) ∧
      ∑ j ∈ Q, Real.exp (∑ i ∈ s, g i (ω i) j) ≤ Q.card * Real.exp (s.card * σ ^ 2) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, hN, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ω, hω, hb⟩ := ih
    have hstep : ∀ j, ∑ x ∈ range (N a), Real.exp (g a x j) ≤ N a * Real.exp (σ ^ 2) := by
      intro j
      calc ∑ x ∈ range (N a), Real.exp (g a x j)
          ≤ ∑ x ∈ range (N a), (g a x j + (1 + σ ^ 2)) := by
            refine sum_le_sum fun x _ => ?_
            have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ((hg a x j).trans hσ1))).2
            have h2 : g a x j ^ 2 ≤ σ ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg a x j) 2
            linarith
        _ = N a * (1 + σ ^ 2) := by
            rw [sum_add_distrib, h0, zero_add, sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (σ ^ 2)]
    obtain ⟨x, hx, hxb⟩ : ∃ x ∈ range (N a),
        ∑ j ∈ Q, Real.exp (∑ i ∈ s, g i (ω i) j) * Real.exp (g a x j)
          ≤ Real.exp (σ ^ 2) * ∑ j ∈ Q, Real.exp (∑ i ∈ s, g i (ω i) j) := by
      refine Finset.exists_le_of_sum_le (nonempty_range_iff.2 (hN a).ne') ?_
      rw [sum_comm, sum_const, card_range, nsmul_eq_mul, mul_sum, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum]
      calc _ ≤ Real.exp (∑ i ∈ s, g i (ω i) j) * (N a * Real.exp (σ ^ 2)) := by
            gcongr; exact hstep j
        _ = _ := by ring
    refine ⟨Function.update ω a x, fun i => ?_, ?_⟩
    · rcases eq_or_ne i a with rfl | hi
      · simpa using hx
      · rw [Function.update_of_ne hi]; exact hω i
    · calc ∑ j ∈ Q, Real.exp (∑ i ∈ insert a s, g i (Function.update ω a x i) j)
          = ∑ j ∈ Q, Real.exp (∑ i ∈ s, g i (ω i) j) * Real.exp (g a x j) := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_insert ha, Function.update_self, add_comm, Real.exp_add]
            congr 2
            refine sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
        _ ≤ _ := hxb
        _ ≤ Real.exp (σ ^ 2) * (Q.card * Real.exp (s.card * σ ^ 2)) := by gcongr
        _ = _ := by
            rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
              Real.exp_add]
            ring
/-- The numerator of the Dirichlet kernel of length `l`. -/
noncomputable def X (l : ℕ) (θ : ℝ) : ℝ := Real.sin ((l + 1 / 2) * θ)

/-- Two kernels of complementary lengths `ω` and `N - 1 - ω`. -/
noncomputable def G (N ω : ℕ) (θ : ℝ) : ℝ := X ω θ + X (N - 1 - ω) θ

/-- The mean of `G N ω θ` over `ω < N`. -/
noncomputable def mean (N : ℕ) (θ : ℝ) : ℝ := 2 * (∑ ω ∈ range N, X ω θ) / N

theorem dirichlet (l : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ k ∈ Icc 1 l, Real.cos (k * θ) = X l θ - Real.sin (θ / 2) := by
  unfold X
  induction l with
  | zero => simp [div_eq_inv_mul]
  | succ l ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    have e1 : ((l + 1 : ℕ) + 1 / 2 : ℝ) * θ = (l + 1 : ℕ) * θ + θ / 2 := by ring
    have e2 : ((l : ℝ) + 1 / 2) * θ = (l + 1 : ℕ) * θ - θ / 2 := by push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]; ring

theorem sum_X (N : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ ω ∈ range N, X ω θ = 1 - Real.cos (N * θ) := by
  unfold X
  induction N with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, mul_add, ih]
    have e1 : ((l + 1 : ℕ) : ℝ) * θ = (l + 1 / 2) * θ + θ / 2 := by push_cast; ring
    have e2 : (l : ℝ) * θ = (l + 1 / 2) * θ - θ / 2 := by ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

theorem sum_G (N : ℕ) (hN : 0 < N) (θ : ℝ) : ∑ ω ∈ range N, G N ω θ = N * mean N θ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold G mean
  rw [sum_add_distrib, sum_range_reflect (fun ω => X ω θ) N]
  field_simp; ring

theorem abs_X (l : ℕ) (θ : ℝ) : |X l θ| ≤ 1 := Real.abs_sin_le_one _

theorem abs_G (N ω : ℕ) (θ : ℝ) : |G N ω θ| ≤ 2 :=
  (abs_add_le _ _).trans (by linarith [abs_X ω θ, abs_X (N - 1 - ω) θ])

theorem abs_mean (N : ℕ) (hN : 0 < N) (θ : ℝ) : |mean N θ| ≤ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold mean
  rw [abs_div, abs_mul, abs_two, Nat.abs_cast, div_le_iff₀ hN']
  have : |∑ ω ∈ range N, X ω θ| ≤ N :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ω _ => abs_X ω θ).trans (by simp))
  linarith

theorem sin_half_pos {θ : ℝ} (h : 0 < θ) (h' : θ ≤ Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

theorem sum_X_nonneg (N : ℕ) {θ : ℝ} (h : 0 < θ) (h' : θ ≤ Real.pi) :
    0 ≤ ∑ ω ∈ range N, X ω θ := by
  have h1 := sum_X N θ
  have h2 := sin_half_pos h h'
  by_contra! h3
  nlinarith [Real.cos_le_one (N * θ)]

theorem mean_nonneg (N : ℕ) {θ : ℝ} (h : 0 < θ) (h' : θ ≤ Real.pi) : 0 ≤ mean N θ := by
  have := sum_X_nonneg N h h'
  unfold mean; positivity

/-- At the scale `N ≈ 1 / θ` the mean is at least `1 / 2`. -/
theorem mean_big (N : ℕ) {θ : ℝ} (h : 0 < θ) (h' : θ ≤ Real.pi) (h1 : Real.pi / 2 < N * θ)
    (h2 : N * θ ≤ Real.pi) : 1 / 2 ≤ mean N θ := by
  have hN : (0 : ℝ) < N := by
    by_contra! hc
    nlinarith [Real.pi_pos]
  have h3 := sum_X N θ
  have h4 : Real.cos (N * θ) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le h1.le (by linarith [Real.pi_pos])
  have h5 : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  have h6 := sum_X_nonneg N h h'
  unfold mean
  rw [le_div_iff₀ hN]
  set T := ∑ ω ∈ range N, X ω θ
  have h7 : 1 ≤ θ * T := by nlinarith
  have h8 : (N : ℝ) ≤ N * θ * T := by nlinarith
  nlinarith [Real.pi_lt_four]

theorem G_lipschitz (N ω : ℕ) (h : ω < N) (θ φ : ℝ) : |G N ω θ - G N ω φ| ≤ N * |θ - φ| := by
  have key : ∀ l : ℕ, |X l θ - X l φ| ≤ (l + 1 / 2) * |θ - φ| := fun l => by
    refine (Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1 / 2)]
  have e : ((N - 1 - ω : ℕ) : ℝ) = N - 1 - ω := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  calc |G N ω θ - G N ω φ| = |(X ω θ - X ω φ) + (X (N - 1 - ω) θ - X (N - 1 - ω) φ)| := by
        unfold G; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (key _) (key _))
    _ = _ := by rw [e]; ring

theorem dyadic (I : ℕ) {θ : ℝ} (h : θ ≤ Real.pi) (h' : Real.pi < 2 ^ I * θ) :
    ∃ i < I, Real.pi / 2 < 2 ^ i * θ ∧ 2 ^ i * θ ≤ Real.pi := by
  induction I with
  | zero => simp at h'; linarith
  | succ I ih =>
    by_cases hc : Real.pi < 2 ^ I * θ
    · obtain ⟨i, hi, hh⟩ := ih hc
      exact ⟨i, by omega, hh⟩
    · refine ⟨I, by omega, ?_, not_lt.1 hc⟩
      rw [pow_succ] at h'; linarith

/-- The index set: `cnt i` pairs of kernels at scale `2 ^ i`, for `i ≤ I`. -/
def idx (I : ℕ) (cnt : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (I + 1)).sigma fun i => range (cnt i)

theorem X_nonneg_of_small {I l : ℕ} (hl : l < 2 ^ I) {θ : ℝ} (h0 : 0 < θ)
    (h : 2 ^ I * θ ≤ Real.pi) : 0 ≤ X l θ := by
  have hl' : (l : ℝ) + 1 ≤ 2 ^ I := by exact_mod_cast hl
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (le_trans ?_ h)
  gcongr; linarith

/-- There are lengths `ω` for which the sum of all the kernels is nonnegative on `(0, π]`, also
after adding one more kernel of any length `r < 2 ^ I`. -/
theorem exists_lengths (I R : ℕ) (cnt : ℕ → ℕ) (hcnt : ∀ i < I, R ≤ cnt i) (g : ℕ) (hg : 0 < g)
    (hJg : 4 * (idx I cnt).card * 2 ^ I ≤ g) {t : ℝ} (ht : 0 < t) (ht1 : 4 * t ≤ 1)
    (hmain : Real.log g / t + 16 * (idx I cnt).card * t + 2 ≤ R / 2) :
    ∃ ω : (Σ _ : ℕ, ℕ) → ℕ, (∀ p, ω p < 2 ^ p.1) ∧ ∀ r < 2 ^ I, ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi →
      0 ≤ ∑ p ∈ idx I cnt, G (2 ^ p.1) (ω p) θ + X r θ := by
  classical
  set s := idx I cnt with hs
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hpos : ∀ p : (Σ _ : ℕ, ℕ), 0 < 2 ^ p.1 := fun p => by positivity
  obtain ⟨ω, hω, hsel⟩ := select s (Icc 1 g) (fun p => 2 ^ p.1) hpos
    (fun p x j => t * (mean (2 ^ p.1) (Real.pi * j / g) - G (2 ^ p.1) x (Real.pi * j / g)))
    ht1 (fun p x j => by
      rw [abs_mul, abs_of_pos ht, mul_comm 4 t]
      gcongr
      refine (abs_sub _ _).trans ?_
      linarith [abs_mean (2 ^ p.1) (hpos p) (Real.pi * j / g),
        abs_G (2 ^ p.1) x (Real.pi * j / g)])
    (fun p j => by
      rw [← mul_sum, sum_sub_distrib, sum_G _ (hpos p), sum_const, card_range, nsmul_eq_mul]
      simp)
  refine ⟨ω, hω, fun r hr θ h0 hpi => ?_⟩
  have hmem : ∀ p ∈ s, p.1 ≤ I := fun p hp => by
    rw [hs, idx, mem_sigma, mem_range] at hp; omega
  by_cases hsmall : 2 ^ I * θ ≤ Real.pi
  · refine add_nonneg (sum_nonneg fun p hp => ?_) (X_nonneg_of_small hr h0 hsmall)
    have h1 : 2 ^ p.1 ≤ 2 ^ I := Nat.pow_le_pow_right (by norm_num) (hmem p hp)
    have h2 := hω p
    exact add_nonneg (X_nonneg_of_small (by omega) h0 hsmall)
      (X_nonneg_of_small (by omega) h0 hsmall)
  push Not at hsmall
  set j := ⌈θ * g / Real.pi⌉₊ with hj
  have hj1 : θ * g / Real.pi ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < θ * g / Real.pi + 1 := Nat.ceil_lt_add_one (by positivity)
  have hjpos : 0 < j := Nat.ceil_pos.2 (by positivity)
  have hjg : j ≤ g := Nat.ceil_le.2 (by
    rw [div_le_iff₀ Real.pi_pos, mul_comm (g : ℝ)]; gcongr)
  set φ := Real.pi * j / g with hφ
  have hθφ : θ ≤ φ := by
    rw [hφ, le_div_iff₀ hgr]; rw [div_le_iff₀ Real.pi_pos] at hj1; linarith
  have hφθ : φ - θ ≤ Real.pi / g := by
    rw [hφ, le_div_iff₀ hgr, sub_mul, div_mul_cancel₀ _ hgr.ne']
    have := mul_lt_mul_of_pos_left hj2 Real.pi_pos
    rw [mul_add, mul_div_cancel₀ _ Real.pi_pos.ne'] at this; linarith
  have hφpi : φ ≤ Real.pi := by
    rw [hφ, div_le_iff₀ hgr]; gcongr
  have hφ0 : 0 < φ := h0.trans_le hθφ
  -- the selected lengths are good at the grid point
  have hlog : t * (∑ p ∈ s, mean (2 ^ p.1) φ - ∑ p ∈ s, G (2 ^ p.1) (ω p) φ)
      ≤ Real.log g + s.card * (4 * t) ^ 2 := by
    have h1 : Real.exp (∑ p ∈ s, t * (mean (2 ^ p.1) φ - G (2 ^ p.1) (ω p) φ))
        ≤ g * Real.exp (s.card * (4 * t) ^ 2) := by
      refine le_trans ?_ (hsel.trans (by simp))
      exact single_le_sum (f := fun j : ℕ => Real.exp (∑ p ∈ s, t * (mean (2 ^ p.1)
        (Real.pi * j / g) - G (2 ^ p.1) (ω p) (Real.pi * j / g)))) (fun _ _ => (Real.exp_pos _).le)
        (mem_Icc.2 ⟨hjpos, hjg⟩)
    rw [← sum_sub_distrib, mul_sum]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp, Real.log_mul hgr.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  -- the mean is large at the grid point
  have hmean : (R : ℝ) / 2 ≤ ∑ p ∈ s, mean (2 ^ p.1) φ := by
    obtain ⟨i, hi, h1, h2⟩ := dyadic I hφpi
      (hsmall.trans_le (mul_le_mul_of_nonneg_left hθφ (by positivity)))
    have h3 : 1 / 2 ≤ mean (2 ^ i) φ := mean_big _ hφ0 hφpi (by push_cast; exact h1)
      (by push_cast; exact h2)
    rw [hs, idx, sum_sigma]
    calc (R : ℝ) / 2 ≤ cnt i * mean (2 ^ i) φ := by
          have : (R : ℝ) ≤ cnt i := by exact_mod_cast hcnt i hi
          nlinarith
      _ = ∑ _x ∈ range (cnt i), mean (2 ^ i) φ := by simp
      _ ≤ _ := single_le_sum (f := fun i => ∑ _x ∈ range (cnt i), mean (2 ^ i) φ)
          (fun k _ => sum_nonneg fun _ _ => mean_nonneg _ hφ0 hφpi) (mem_range.2 (by omega))
  -- and `θ` is close to the grid point
  have hlip : ∑ p ∈ s, G (2 ^ p.1) (ω p) φ - ∑ p ∈ s, G (2 ^ p.1) (ω p) θ ≤ 1 := by
    rw [← sum_sub_distrib]
    calc ∑ p ∈ s, (G (2 ^ p.1) (ω p) φ - G (2 ^ p.1) (ω p) θ)
        ≤ ∑ _p ∈ s, (2 : ℝ) ^ I * (Real.pi / g) := by
          refine sum_le_sum fun p hp => ?_
          refine (le_abs_self _).trans ((G_lipschitz _ _ (hω p) _ _).trans ?_)
          rw [abs_of_nonneg (by linarith)]
          push_cast
          gcongr
          · norm_num
          · exact hmem p hp
      _ = s.card * 2 ^ I * Real.pi / g := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 := by
          rw [div_le_one hgr]
          have h4 : (4 * s.card * 2 ^ I : ℝ) ≤ g := by exact_mod_cast hJg
          have h5 : (0 : ℝ) ≤ s.card * 2 ^ I := by positivity
          nlinarith [Real.pi_lt_four]
  have hX := (abs_le.1 (abs_X r θ)).1
  have hfin : ∑ p ∈ s, mean (2 ^ p.1) φ - ∑ p ∈ s, G (2 ^ p.1) (ω p) φ
      ≤ Real.log g / t + 16 * s.card * t := by
    rw [← sub_le_iff_le_add, ← sub_nonneg]
    have : 0 ≤ (Real.log g + s.card * (4 * t) ^ 2
      - t * (∑ p ∈ s, mean (2 ^ p.1) φ - ∑ p ∈ s, G (2 ^ p.1) (ω p) φ)) / t :=
      div_nonneg (by linarith) ht.le
    convert this using 1
    field_simp; ring
  linarith
/-- The sum of `F` over a multiset, as an additive map of the multiset. -/
def msum {M : Type*} [AddCommMonoid M] (F : ℕ → M) : Multiset ℕ →+ M :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom F)

theorem msum_apply {M : Type*} [AddCommMonoid M] (F : ℕ → M) (A : Multiset ℕ) :
    msum F A = (A.map F).sum := rfl

theorem msum_Icc {M : Type*} [AddCommMonoid M] (F : ℕ → M) (l : ℕ) :
    msum F (Icc 1 l).val = ∑ k ∈ Icc 1 l, F k := rfl

/-- The exponents: the intervals `[1, ω p]`, `[1, 2 ^ i - 1 - ω p]` and `[1, r]`. -/
def expo (s : Finset (Σ _ : ℕ, ℕ)) (ω : (Σ _ : ℕ, ℕ) → ℕ) (r : ℕ) : Multiset ℕ :=
  ∑ p ∈ s, ((Icc 1 (ω p)).val + (Icc 1 (2 ^ p.1 - 1 - ω p)).val) + (Icc 1 r).val

theorem msum_expo {M : Type*} [AddCommMonoid M] (F : ℕ → M) (s : Finset (Σ _ : ℕ, ℕ))
    (ω : (Σ _ : ℕ, ℕ) → ℕ) (r : ℕ) :
    msum F (expo s ω r) = ∑ p ∈ s, (∑ k ∈ Icc 1 (ω p), F k + ∑ k ∈ Icc 1 (2 ^ p.1 - 1 - ω p), F k)
      + ∑ k ∈ Icc 1 r, F k := by
  simp only [expo, map_add, map_sum, msum_Icc]

theorem mem_expo {s : Finset (Σ _ : ℕ, ℕ)} {ω : (Σ _ : ℕ, ℕ) → ℕ} {r I k : ℕ}
    (hs : ∀ p ∈ s, p.1 ≤ I) (hω : ∀ p, ω p < 2 ^ p.1) (hr : r < 2 ^ I) (hk : k ∈ expo s ω r) :
    1 ≤ k ∧ k ≤ 2 ^ I := by
  rw [expo, Multiset.mem_add, Multiset.mem_sum] at hk
  rcases hk with ⟨p, hp, hk⟩ | hk
  · have h1 : 2 ^ p.1 ≤ 2 ^ I := Nat.pow_le_pow_right (by norm_num) (hs p hp)
    have h2 := hω p
    rw [Multiset.mem_add, mem_val, mem_val, mem_Icc, mem_Icc] at hk
    omega
  · rw [mem_val, mem_Icc] at hk; omega

theorem card_expo {s : Finset (Σ _ : ℕ, ℕ)} {ω : (Σ _ : ℕ, ℕ) → ℕ} {r : ℕ}
    (hω : ∀ p, ω p < 2 ^ p.1) :
    (expo s ω r).card = ∑ p ∈ s, (2 ^ p.1 - 1) + r := by
  have h := msum_expo (fun _ => 1) s ω r
  rw [msum_apply, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at h
  rw [h]
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  have := hω p
  omega

theorem re_pow_arg {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) : (z ^ k).re = Real.cos (k * |z.arg|) := by
  have h1 : z = Complex.exp (z.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this; exact this.symm
  have h2 : z ^ k = Complex.exp (((k * z.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [h1]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, abs_mul, Nat.abs_cast]

theorem re_expo {s : Finset (Σ _ : ℕ, ℕ)} {ω : (Σ _ : ℕ, ℕ) → ℕ} {r : ℕ}
    (h : ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → 0 ≤ ∑ p ∈ s, G (2 ^ p.1) (ω p) θ + X r θ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    -((s.card : ℝ) + 1) ≤ ((expo s ω r).map (fun k => z ^ k)).sum.re := by
  have e1 : ((expo s ω r).map (fun k => z ^ k)).sum.re
      = msum (fun k : ℕ => Real.cos (k * |z.arg|)) (expo s ω r) := by
    have : ∀ A : Multiset ℕ, (A.map (fun k => z ^ k)).sum.re
        = msum (fun k : ℕ => Real.cos (k * |z.arg|)) A := fun A => by
      induction A using Multiset.induction_on with
      | empty => simp [msum_apply]
      | cons k A ih =>
        rw [msum_apply] at ih ⊢
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, re_pow_arg hz, ih]
    exact this _
  rw [e1, msum_expo]
  set θ := |z.arg|
  have hθ : θ ≤ Real.pi := Complex.abs_arg_le_pi z
  rcases (abs_nonneg z.arg).eq_or_lt with h0 | h0
  · have h0' : θ = 0 := h0.symm
    have hc : ∀ k : ℕ, 0 ≤ Real.cos (k * θ) := fun k => by
      rw [h0', mul_zero, Real.cos_zero]; exact zero_le_one
    refine le_trans (b := 0) (neg_nonpos.2 (add_nonneg (Nat.cast_nonneg _) zero_le_one)) ?_
    exact add_nonneg (sum_nonneg fun p _ => add_nonneg (sum_nonneg fun k _ => hc k)
      (sum_nonneg fun k _ => hc k)) (sum_nonneg fun k _ => hc k)
  · have hsin := sin_half_pos h0 hθ
    have h1 := h θ h0 hθ
    set W := ∑ p ∈ s, (∑ k ∈ Icc 1 (ω p), Real.cos (k * θ)
      + ∑ k ∈ Icc 1 (2 ^ p.1 - 1 - ω p), Real.cos (k * θ)) + ∑ k ∈ Icc 1 r, Real.cos (k * θ)
    have h2 : 2 * Real.sin (θ / 2) * W = ∑ p ∈ s, G (2 ^ p.1) (ω p) θ + X r θ
        - (2 * s.card + 1) * Real.sin (θ / 2) := by
      rw [mul_add, mul_sum, dirichlet]
      have : ∀ p ∈ s, 2 * Real.sin (θ / 2) * (∑ k ∈ Icc 1 (ω p), Real.cos (k * θ)
          + ∑ k ∈ Icc 1 (2 ^ p.1 - 1 - ω p), Real.cos (k * θ))
          = G (2 ^ p.1) (ω p) θ - 2 * Real.sin (θ / 2) := fun p _ => by
        rw [mul_add, dirichlet, dirichlet, G]; ring
      rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    by_contra! hc
    nlinarith

set_option maxHeartbeats 1000000 in
/-- For all large `n` there are `n` positive integers `k ≤ n` whose cosines `cos (k θ)` have sum
at least `-C (log n) ^ 3` for every `θ`. Here `Λ = 5 (log₂ n + 1)`. -/
theorem exists_expo (n Λ : ℕ) (hΛ : Λ = 5 * (Nat.log 2 n + 1)) (hn : 4 * (264 * Λ ^ 2) ≤ n) :
    ∃ A : Multiset ℕ, A.card = n ∧ (∀ k ∈ A, 1 ≤ k ∧ k ≤ n) ∧
      ∀ z : ℂ, ‖z‖ = 1 → -(264 * (Λ : ℝ) ^ 3 + 1) ≤ (A.map (fun k => z ^ k)).sum.re := by
  set L := Nat.log 2 n with hL
  set R := 264 * Λ ^ 2 with hR
  have hΛ5 : 5 ≤ Λ := by omega
  have hR1 : 264 * 25 ≤ R := by rw [hR]; nlinarith
  have hn0 : n ≠ 0 := by omega
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) (by omega)
  have hnL : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set I := Nat.log 2 (n / (2 * R)) with hI
  have hdiv : 2 ≤ n / (2 * R) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hI1 : 1 ≤ I := Nat.log_pos (by norm_num) hdiv
  have hIL : I ≤ L := Nat.log_mono_right (Nat.div_le_self _ _)
  have hlow : 2 ^ I * (2 * R) ≤ n :=
    (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 (by omega))
  have hup : n < 2 * R * (2 ^ I * 2) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n / (2 * R))
    rw [← hI, Nat.succ_eq_add_one, pow_succ] at this
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).1 this
  have hP2 : 2 ≤ 2 ^ I := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ I := Nat.pow_le_pow_right (by norm_num) hI1
  set P := 2 ^ I with hP
  set S0 := ∑ i ∈ range I, R * (2 ^ i - 1) with hS0
  have hS0le : S0 ≤ R * P := by
    have h1 : ∀ m, ∑ i ∈ range m, 2 ^ i ≤ 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, pow_succ]; omega
    rw [hS0, ← mul_sum]
    exact Nat.mul_le_mul_left _ ((sum_le_sum fun i _ => Nat.sub_le _ _).trans (h1 I))
  set q := (n - S0) / (P - 1) with hq
  set r := (n - S0) % (P - 1) with hr
  have hqr : (P - 1) * q + r = n - S0 := Nat.div_add_mod _ _
  have hrP : r < P := (Nat.mod_lt _ (by omega)).trans_le (Nat.sub_le _ _)
  have hS0n : S0 ≤ n := by nlinarith
  have hq8 : q ≤ 8 * R := by
    by_contra! hc
    obtain ⟨Q, hQ⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
    have hQ1 : 1 ≤ Q := by omega
    rw [hQ, Nat.add_sub_cancel] at hqr
    rw [hQ] at hup
    have : Q * (8 * R + 1) ≤ Q * q := Nat.mul_le_mul_left _ hc
    nlinarith [Nat.sub_le n S0]
  set cnt : ℕ → ℕ := fun i => if i < I then R else q with hcnt
  have hcardsum : ∀ F : ℕ → ℕ, ∑ p ∈ idx I cnt, F p.1 = ∑ i ∈ range I, R * F i + q * F I := by
    intro F
    rw [idx, sum_sigma, sum_range_succ]
    simp only [sum_const, card_range, smul_eq_mul, hcnt, lt_irrefl, ite_false]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (mem_range.1 hi)]
  have hJ : (idx I cnt).card = I * R + q := by
    have := hcardsum fun _ => 1
    simpa using this
  have hJ1 : 1 ≤ (idx I cnt).card := by
    rw [hJ]
    exact (Nat.mul_le_mul hI1 (by omega : 1 ≤ R)).trans (Nat.le_add_right _ _)
  have hJΛ : (idx I cnt).card ≤ Λ * R := by
    rw [hJ]
    calc I * R + q ≤ I * R + 8 * R := by omega
      _ = (I + 8) * R := by ring
      _ ≤ Λ * R := Nat.mul_le_mul_right _ (by omega)
  generalize hJdef : (idx I cnt).card = J at hJ1 hJΛ
  have hLn : L ≤ n := Nat.log_le_self _ _
  have hPn : P ≤ n := by nlinarith
  have hJn : J ≤ n * n := by
    have h1 : R ≤ n := by omega
    have h2 : Λ ≤ n := by
      have : Λ * 1 ≤ Λ * Λ := Nat.mul_le_mul_left _ (by omega)
      have h3 : Λ * Λ = Λ ^ 2 := (sq Λ).symm
      omega
    exact hJΛ.trans (Nat.mul_le_mul h2 h1)
  have hg : 0 < 4 * J * P := by positivity
  have hΛr : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
  have hΛ5r : (5 : ℝ) ≤ Λ := by exact_mod_cast hΛ5
  have hlog : Real.log (4 * J * P : ℕ) ≤ Λ := by
    have h1 : 4 * J * P ≤ 2 ^ (4 * (L + 1)) := by
      calc 4 * J * P ≤ n * (n * n) * n := by gcongr; omega
        _ = n ^ 4 := by ring
        _ ≤ (2 ^ (L + 1)) ^ 4 := Nat.pow_le_pow_left hnL.le 4
        _ = _ := by rw [← pow_mul]; ring_nf
    calc Real.log (4 * J * P : ℕ) ≤ Real.log ((2 : ℝ) ^ (4 * (L + 1))) :=
          Real.log_le_log (by exact_mod_cast hg) (by exact_mod_cast h1)
      _ = (4 * (L + 1) : ℕ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (4 * (L + 1) : ℕ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
      _ ≤ Λ := by rw [mul_one]; exact_mod_cast (by omega)
  have hRr : (R : ℝ) = 264 * (Λ : ℝ) ^ 2 := by rw [hR]; push_cast; ring
  have hJr : (J : ℝ) ≤ 264 * (Λ : ℝ) ^ 3 := by
    have : (J : ℝ) ≤ Λ * R := by exact_mod_cast hJΛ
    rw [hRr] at this; linarith
  have ht0 : (0 : ℝ) < 1 / (64 * Λ) := by positivity
  have ht1 : 4 * (1 / (64 * (Λ : ℝ))) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]; linarith
  have hmain : Real.log (4 * J * P : ℕ) / (1 / (64 * Λ)) + 16 * (J : ℝ) * (1 / (64 * Λ)) + 2
      ≤ (R : ℝ) / 2 := by
    have h1 : Real.log (4 * J * P : ℕ) / (1 / (64 * Λ)) ≤ 64 * (Λ : ℝ) ^ 2 := by
      rw [div_div_eq_mul_div, div_one]
      calc Real.log (4 * J * P : ℕ) * (64 * Λ) ≤ Λ * (64 * Λ) := by gcongr
        _ = _ := by ring
    have h2 : 16 * (J : ℝ) * (1 / (64 * Λ)) ≤ 66 * (Λ : ℝ) ^ 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      calc 16 * (J : ℝ) ≤ 16 * (264 * (Λ : ℝ) ^ 3) := by gcongr
        _ = _ := by ring
    have h3 : (5 : ℝ) ^ 2 ≤ (Λ : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hΛ5r 2
    rw [hRr]; linarith
  obtain ⟨ω, hω, hpos⟩ := exists_lengths I R cnt
    (fun i hi => by simp only [hcnt, ite_eq_left hi, le_refl])
    (4 * J * P) hg (by rw [hJdef]) ht0 ht1 (by rw [hJdef]; exact hmain)
  have hle : ∀ p ∈ idx I cnt, p.1 ≤ I := fun p hp => by
    rw [idx, mem_sigma, mem_range] at hp; omega
  refine ⟨expo (idx I cnt) ω r, ?_, fun k hk => ?_, fun z hz => ?_⟩
  · rw [card_expo hω, hcardsum fun i => 2 ^ i - 1, ← hS0, ← hP, mul_comm q, add_assoc, hqr]
    omega
  · obtain ⟨h1, h2⟩ := mem_expo hle hω hrP hk
    exact ⟨h1, h2.trans hPn⟩
  · refine le_trans ?_ (re_expo (hpos r hrP) hz)
    rw [hJdef]; exact neg_le_neg (by linarith)

theorem exists_tuple (A : Multiset ℕ) {n : ℕ} (hn : A.card = n) :
    ∃ a : Fin n → ℕ, Monotone a ∧ (∀ i, a i ∈ A) ∧
      (∀ F : ℕ → ℝ, ∏ i, F (a i) = (A.map F).prod) ∧ ∀ F : ℕ → ℝ, ∑ i, F (a i) = (A.map F).sum := by
  subst hn
  have hl : (A.sort (· ≤ ·)).length = A.card := Multiset.length_sort _
  have hs : ((A.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = A := Multiset.sort_eq _ _
  have hp : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  generalize A.sort (· ≤ ·) = l at hl hs hp
  subst hs
  refine ⟨fun i => l[i.1]'i.2, (List.Pairwise.sortedLE hp).monotone_get, fun i => ?_,
    fun F => ?_, fun F => ?_⟩
  · exact Multiset.mem_coe.2 (List.getElem_mem _)
  · rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]; rfl
  · rw [Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem]; rfl

theorem Λ_le {n : ℕ} (hn : 2 ≤ n) : ((5 * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ 15 * Real.log n := by
  have h1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have h2 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have h3 : (1 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h1
  push_cast
  nlinarith [Real.log_two_gt_d9]

theorem eventually_large :
    ∀ᶠ n : ℕ in Filter.atTop, 4 * (264 * (5 * (Nat.log 2 n + 1)) ^ 2) ≤ n := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < 1 / (4 * 264 * 225) by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, Filter.eventually_ge_atTop 2]
    with n hn h2
  have h3 := Λ_le h2
  simp only [id, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))), Nat.abs_cast]
    at hn
  have h5 := pow_le_pow_left₀ (by positivity) h3 2
  have : ((4 * (264 * (5 * (Nat.log 2 n + 1)) ^ 2) : ℕ) : ℝ) ≤ n := by
    push_cast at h5 ⊢
    nlinarith
  exact_mod_cast this

/-- The free term: for all large `n` there are `n` positive integers whose cosine sum is at least
`-C (log n) ^ 3`. -/
theorem free_term : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧
    Monotone a ∧ ∀ θ : ℝ, 0 ≤ C * Real.log n ^ 3 + ∑ i, Real.cos (a i * θ) := by
  refine ⟨265 * 15 ^ 3, ?_⟩
  filter_upwards [eventually_large, Filter.eventually_ge_atTop 2] with n hn h2
  obtain ⟨A, hA, hk, hre⟩ := exists_expo n _ rfl hn
  obtain ⟨a, ha, hmem, -, hsum⟩ := exists_tuple A hA
  refine ⟨a, fun i => (hk _ (hmem i)).1, ha, fun θ => ?_⟩
  have h1 := hre (Complex.exp (θ * Complex.I)) (Complex.norm_exp_ofReal_mul_I θ)
  have h3 : (A.map (fun k => Complex.exp (θ * Complex.I) ^ k)).sum.re
      = ∑ i, Real.cos (a i * θ) := by
    rw [hsum fun k => Real.cos (k * θ)]
    clear hsum hre hk hA h1 hmem
    induction A using Multiset.induction_on with
    | empty => simp
    | cons k A ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]
      rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
  rw [h3] at h1
  have h4 := pow_le_pow_left₀ (by positivity) (Λ_le h2) 3
  have h5 : (1 : ℝ) ≤ ((5 * (Nat.log 2 n + 1) : ℕ) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast (by omega))
  rw [mul_pow] at h4
  linarith

theorem one_le_supNorm {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) : 1 ≤ supNorm a := by
  have hdiff : Differentiable ℂ (fun z : ℂ => ∏ i, (1 - z ^ a i)) := by fun_prop
  have hcont : Continuous (fun z : ℂ => ‖∏ i, (1 - z ^ a i)‖) := hdiff.continuous.norm
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' Metric.sphere (0 : ℂ) 1) :=
    ((isCompact_sphere _ _).image hcont).bddAbove
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball hdiff.diffContOnCl (C := supNorm a) (fun v hv => by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hv
      exact le_csSup hbdd ⟨v, hv, rfl⟩) (subset_closure (Metric.mem_ball_self one_pos))
  have e : ∏ i, (1 - (0 : ℂ) ^ a i) = 1 :=
    prod_eq_one fun i _ => by rw [zero_pow (by have := ha i; omega), sub_zero]
  rwa [e, norm_one] at h

theorem one_le_f (n : ℕ) : 1 ≤ f n := by
  refine le_csInf ⟨_, fun _ => 1, fun _ => le_rfl, monotone_const, rfl⟩ ?_
  rintro _ ⟨a, ha, -, rfl⟩
  exact one_le_supNorm a ha

theorem log_f_le {n : ℕ} (hn : 4 * (264 * (5 * (Nat.log 2 n + 1)) ^ 2) ≤ n) :
    Real.log (f n) ≤ 600 * ((5 * (Nat.log 2 n + 1) : ℕ) : ℝ) ^ 4 := by
  obtain ⟨A, hA, hk, hre⟩ := exists_expo n _ rfl hn
  obtain ⟨a, ha, hmem, hprod, -⟩ := exists_tuple A hA
  set Λ := 5 * (Nat.log 2 n + 1) with hΛ
  have hn1 : 1 ≤ n := by nlinarith
  have hD1 : 1 ≤ A.sum := by
    have := Multiset.card_nsmul_le_sum (s := A) (a := 1) fun k h => (hk k h).1
    rw [hA, smul_eq_mul, mul_one] at this; omega
  have hD2 : A.sum ≤ n * n := by
    have := Multiset.sum_le_card_nsmul A n fun k h => (hk k h).2
    rwa [hA, smul_eq_mul] at this
  have hΛ5 : (5 : ℝ) ≤ Λ := by exact_mod_cast (by omega : 5 ≤ Λ)
  have hlog : Real.log (A.sum + 1) ≤ Λ := by
    have h0 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h1 : A.sum + 1 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
      rw [two_mul, pow_add]
      nlinarith [Nat.mul_le_mul h0 h0]
    calc Real.log (A.sum + 1) ≤ Real.log ((2 : ℝ) ^ (2 * (Nat.log 2 n + 1))) :=
          Real.log_le_log (by positivity) (by exact_mod_cast h1)
      _ = (2 * (Nat.log 2 n + 1) : ℕ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (2 * (Nat.log 2 n + 1) : ℕ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
      _ ≤ Λ := by rw [mul_one]; exact_mod_cast (by omega)
  have hf : f n ≤ Real.exp (600 * (Λ : ℝ) ^ 4) := by
    have hbdd : BddBelow {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a} :=
      ⟨1, by rintro _ ⟨a, ha, -, rfl⟩; exact one_le_supNorm a ha⟩
    refine (csInf_le hbdd ⟨a, fun i => (hk _ (hmem i)).1, ha, rfl⟩).trans ?_
    refine csSup_le ⟨_, 1, by simp, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    simp only [norm_prod]
    rw [hprod fun k => ‖1 - z ^ k‖]
    refine (prod_norm_le A (fun k h => (hk k h).1) hD1 (by positivity) hre hz).trans ?_
    refine Real.exp_le_exp.2 ?_
    calc 1 + 2 * (264 * (Λ : ℝ) ^ 3 + 1) * Real.log (A.sum + 1)
        ≤ 1 + 2 * (264 * (Λ : ℝ) ^ 3 + 1) * Λ := by gcongr
      _ ≤ _ := by
        have h3 : (125 : ℝ) ≤ (Λ : ℝ) ^ 3 := by
          calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) hΛ5 3
        nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ Λ)]
  calc Real.log (f n) ≤ Real.log (Real.exp (600 * (Λ : ℝ) ^ 4)) :=
        Real.log_le_log (one_pos.trans_le (one_le_f n)) hf
    _ = _ := Real.log_exp _

theorem belov_konyagin : Asymptotics.IsBigO Filter.atTop (fun n : ℕ => Real.log (f n))
    (fun n : ℕ => Real.log n ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (600 * 15 ^ 4) ?_
  filter_upwards [eventually_large, Filter.eventually_ge_atTop 2] with n hn h2
  rw [Real.norm_of_nonneg (Real.log_nonneg (one_le_f n)), Real.norm_of_nonneg (by positivity)]
  have h4 := pow_le_pow_left₀ (by positivity) (Λ_le h2) 4
  rw [mul_pow] at h4
  linarith [log_f_le hn]

theorem odlyzko : Asymptotics.IsBigO Filter.atTop (fun n : ℕ => Real.log (f n))
    (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (4 / 3 : ℝ)) := by
  refine belov_konyagin.trans ?_
  have h : Asymptotics.IsBigO Filter.atTop (fun x : ℝ => Real.log x ^ 4)
      (fun x : ℝ => x ^ (1 / 3 : ℝ) * Real.log x ^ (4 / 3 : ℝ)) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1 / 3 by norm_num)).isBigO
    have h2 : Asymptotics.IsBigO Filter.atTop (fun x : ℝ => x ^ (1 / 3 : ℝ))
        (fun x : ℝ => x ^ (1 / 3 : ℝ) * Real.log x ^ (4 / 3 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
      have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
      have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
      rw [one_mul, norm_mul]
      refine le_mul_of_one_le_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.one_le_rpow hl (by norm_num)
    refine Asymptotics.IsBigO.trans ?_ h2
    exact_mod_cast h1
  exact h.comp_tendsto tendsto_natCast_atTop_atTop

end BelovKonyagin

namespace Erdos256

open Real

/--
Belov and Konyagin [BeKo96] proved that $\log f(n) \ll (\log n)^4$.
-/
theorem erdos_256.variants.belov_konyagin :
    (fun n ↦ log (f n)) ≪ (fun n ↦ (log n) ^ 4) := by
  exact BelovKonyagin.belov_konyagin

/--
Odlyzko [Od82] proved that $\log f(n) \ll n^{1/3} (\log n)^{4/3}$.
-/
theorem erdos_256.variants.odlyzko :
    (fun n ↦ log (f n)) ≪
      (fun n ↦ (n : ℝ) ^ (1 / 3 : ℝ) * (log n) ^ (4 / 3 : ℝ)) := by
  exact BelovKonyagin.odlyzko

end Erdos256

end
