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

/-! # The number of real roots below a level is locally constant

Let `P t` be real polynomials of degree at most `d` whose coefficients depend continuously on `t`.
Near a parameter `t₀` where the coefficient of `X^d` does not vanish and every real root of `P t₀`
is simple, the real roots of `P t` stay in small disjoint intervals around those of `P t₀`, one in
each. So the number of roots below a level `σ t` does not change, if `σ` is continuous and either
avoids the roots at `t₀` or is itself a root for every `t`. This is what keeps the vertical order of
Sharir and Zahl's argument (Appendix A, Lemma A.3) fixed along an arc. -/

namespace LeanAportes.Erdos1208.Incidence

open Polynomial Filter Topology Set Finset

/-- The number of distinct real roots of `p` below `σ`. -/
noncomputable def cntLt (p : ℝ[X]) (σ : ℝ) : ℕ := (p.roots.toFinset.filter (· < σ)).card

theorem abs_eval_le {Q : ℝ[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) {M s : ℝ} (hs : |s| ≤ M) :
    |Q.eval s| ≤ ∑ k ∈ range (d + 1), |Q.coeff k| * M ^ k := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs k) (abs_nonneg _)

/-- Rolle: a polynomial whose derivative does not vanish on `[a, b]` has at most one root there. -/
theorem eq_of_roots_of_derivative_ne {p : ℝ[X]} {a b x y : ℝ}
    (hd : ∀ u ∈ Icc a b, p.derivative.eval u ≠ 0) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hpx : p.eval x = 0) (hpy : p.eval y = 0) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero h p.continuous.continuousOn (hpx.trans hpy.symm)
    rw [Polynomial.deriv] at hc'
    exact hd c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩ hc'
  · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero h p.continuous.continuousOn (hpy.trans hpx.symm)
    rw [Polynomial.deriv] at hc'
    exact hd c ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩ hc'

/-- A simple root inside an interval where the derivative does not vanish is a sign change. -/
theorem eval_mul_eval_neg {p : ℝ[X]} {r δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ u ∈ Icc (r - δ) (r + δ), p.derivative.eval u ≠ 0) (hr : p.eval r = 0) :
    p.eval (r - δ) * p.eval (r + δ) < 0 := by
  have hmem : r ∈ Icc (r - δ) (r + δ) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (fun u => p.derivative.eval u) (Icc (r - δ) (r + δ)) :=
    p.derivative.continuous.continuousOn
  have hconv : Convex ℝ (Icc (r - δ) (r + δ)) := convex_Icc _ _
  have hpc : ContinuousOn (fun u => p.eval u) (Icc (r - δ) (r + δ)) := p.continuous.continuousOn
  rcases lt_or_gt_of_ne (hd r hmem) with hneg | hpos
  · have hall : ∀ u ∈ Icc (r - δ) (r + δ), p.derivative.eval u < 0 := by
      intro u hu
      by_contra h
      push Not at h
      obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value hmem hu hcont
        ⟨hneg.le, h⟩
      exact hd c hc hc0
    have hanti : StrictAntiOn (fun u => p.eval u) (Icc (r - δ) (r + δ)) :=
      strictAntiOn_of_deriv_neg hconv hpc fun u hu => by
        rw [Polynomial.deriv]; exact hall u (interior_subset hu)
    have h1 := hanti ⟨le_rfl, by linarith⟩ hmem (by linarith : r - δ < r)
    have h2 := hanti hmem ⟨by linarith, le_rfl⟩ (by linarith : r < r + δ)
    simp only at h1 h2
    rw [hr] at h1 h2
    nlinarith
  · have hall : ∀ u ∈ Icc (r - δ) (r + δ), 0 < p.derivative.eval u := by
      intro u hu
      by_contra h
      push Not at h
      obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value hu hmem hcont
        ⟨h, hpos.le⟩
      exact hd c hc hc0
    have hmono : StrictMonoOn (fun u => p.eval u) (Icc (r - δ) (r + δ)) :=
      strictMonoOn_of_deriv_pos hconv hpc fun u hu => by
        rw [Polynomial.deriv]; exact hall u (interior_subset hu)
    have h1 := hmono ⟨le_rfl, by linarith⟩ hmem (by linarith : r - δ < r)
    have h2 := hmono hmem ⟨by linarith, le_rfl⟩ (by linarith : r < r + δ)
    simp only at h1 h2
    rw [hr] at h1 h2
    nlinarith

theorem exists_pos_le_of_isCompact {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn h hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- A sign change gives a root in between. -/
theorem exists_root_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b) (h : p.eval a * p.eval b < 0) :
    ∃ c ∈ Ioo a b, p.eval c = 0 := by
  have hc : ContinuousOn (fun u => p.eval u) (Icc a b) := p.continuous.continuousOn
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h.ne) with ha | ha
  · have hb : 0 < p.eval b := by nlinarith
    obtain ⟨c, hc', hc0⟩ := intermediate_value_Ioo hab hc ⟨ha, hb⟩
    exact ⟨c, hc', hc0⟩
  · have hb : p.eval b < 0 := by nlinarith
    obtain ⟨c, hc', hc0⟩ := intermediate_value_Ioo' hab hc ⟨hb, ha⟩
    exact ⟨c, hc', hc0⟩

/-- The Cauchy bound, with a fixed degree. -/
theorem abs_lt_of_root {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) {s : ℝ}
    (hs : p.eval s = 0) : |s| < (∑ k ∈ range (d + 1), |p.coeff k|) / |p.coeff d| + 1 := by
  have hdeg : p.natDegree = d := le_antisymm hd (le_natDegree_of_ne_zero hc)
  have hp : p ≠ 0 := fun h => hc (by rw [h, coeff_zero])
  have h1 := IsRoot.norm_lt_cauchyBound hp hs
  have h2 : cauchyBound p ≤ (∑ k ∈ range (d + 1), ‖p.coeff k‖₊) / ‖p.coeff d‖₊ + 1 := by
    unfold cauchyBound
    rw [hdeg, leadingCoeff, hdeg]
    gcongr
    refine Finset.sup_le fun k hk => ?_
    exact single_le_sum (f := fun k => ‖p.coeff k‖₊) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
  have h3 := h1.trans_le h2
  have h4 : ((‖s‖₊ : NNReal) : ℝ) < (((∑ k ∈ range (d + 1), ‖p.coeff k‖₊) / ‖p.coeff d‖₊ + 1 :
      NNReal) : ℝ) := by exact_mod_cast h3
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using h4

/-- Coefficient distance, for the polynomial and its derivative. -/
noncomputable def coeffDist (p q : ℝ[X]) (d : ℕ) (M : ℝ) : ℝ :=
  ∑ k ∈ range (d + 1), |(p - q).coeff k| * M ^ k +
    ∑ k ∈ range (d + 1), |(derivative (p - q)).coeff k| * M ^ k

theorem tendsto_coeffDist {S : Set ℝ} {t₀ : ℝ} {P : ℝ → ℝ[X]} (d : ℕ) (M : ℝ)
    (hc : ∀ k, ContinuousWithinAt (fun t => (P t).coeff k) S t₀) :
    Tendsto (fun t => coeffDist (P t) (P t₀) d M) (𝓝[S] t₀) (𝓝 0) := by
  have hk : ∀ k, Tendsto (fun t => |(P t - P t₀).coeff k|) (𝓝[S] t₀) (𝓝 0) := by
    intro k
    have h := ((hc k).tendsto.sub_const ((P t₀).coeff k)).abs
    simpa [coeff_sub] using h
  have h1 : Tendsto (fun t => ∑ k ∈ range (d + 1), |(P t - P t₀).coeff k| * M ^ k) (𝓝[S] t₀)
      (𝓝 0) := by
    simpa using tendsto_finsetSum (range (d + 1)) fun k _ => (hk k).mul_const (M ^ k)
  have h2 : Tendsto (fun t => ∑ k ∈ range (d + 1), |(derivative (P t - P t₀)).coeff k| * M ^ k)
      (𝓝[S] t₀) (𝓝 0) := by
    have : ∀ k, Tendsto (fun t => |(derivative (P t - P t₀)).coeff k| * M ^ k) (𝓝[S] t₀)
        (𝓝 0) := by
      intro k
      have h := ((hk (k + 1)).mul_const |((k : ℝ) + 1)|).mul_const (M ^ k)
      simp only [zero_mul] at h
      refine h.congr fun t => ?_
      rw [coeff_derivative, abs_mul]
    simpa using tendsto_finsetSum (range (d + 1)) fun k _ => this k
  simpa [coeffDist] using h1.add h2

theorem abs_eval_sub_le {p q : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    {M s : ℝ} (hM : 0 ≤ M) (hs : |s| ≤ M) :
    |p.eval s - q.eval s| ≤ coeffDist p q d M ∧
      |p.derivative.eval s - q.derivative.eval s| ≤ coeffDist p q d M := by
  have hpq : (p - q).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le hp hq)
  have hd : (derivative (p - q)).natDegree ≤ d := (natDegree_derivative_le _).trans (by omega)
  have h1 := abs_eval_le hpq hs
  have h2 := abs_eval_le hd hs
  have n1 : 0 ≤ ∑ k ∈ range (d + 1), |(p - q).coeff k| * M ^ k :=
    sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hM _)
  have n2 : 0 ≤ ∑ k ∈ range (d + 1), |(derivative (p - q)).coeff k| * M ^ k :=
    sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hM _)
  rw [eval_sub] at h1
  have e : (derivative (p - q)).eval s = p.derivative.eval s - q.derivative.eval s := by
    rw [derivative_sub, eval_sub]
  rw [e] at h2
  exact ⟨by unfold coeffDist; linarith, by unfold coeffDist; linarith⟩


theorem mul_pos_of_abs_sub_lt {a b : ℝ} (h : |b - a| < |a|) : 0 < a * b := by
  rw [abs_lt] at h
  rcases abs_cases a with ⟨ha, ha0⟩ | ⟨ha, ha0⟩ <;> rw [ha] at h
  · have : 0 < a := by
      rcases ha0.lt_or_eq with h' | h'
      · exact h'
      · subst h'; linarith [h.1, h.2]
    nlinarith [h.1]
  · nlinarith [h.2]

/-- **The count, by matching roots.** If every root of `q` lies within `δ` of a root of `p₀`, each
root `r` of `p₀` has exactly one root of `q` within `δ`, the roots of `p₀` are more than `3δ` apart,
and the level moves by less than `δ` and either stays `3δ` away from the roots of `p₀` or is a root
of both, then `q` has as many roots below the new level as `p₀` below the old one. -/
theorem cntLt_eq_of_match {p₀ q : ℝ[X]} (hp₀ : p₀ ≠ 0) (hq : q ≠ 0) {δ σ σ₀ : ℝ}
    (hroot : ∀ s, q.eval s = 0 → ∃ r, p₀.eval r = 0 ∧ |s - r| < δ)
    (hex : ∀ r, p₀.eval r = 0 → ∃ s ∈ Ioo (r - δ) (r + δ), q.eval s = 0)
    (huniq : ∀ r, p₀.eval r = 0 → ∀ s s', s ∈ Icc (r - δ) (r + δ) → s' ∈ Icc (r - δ) (r + δ) →
      q.eval s = 0 → q.eval s' = 0 → s = s')
    (hsep : ∀ r r', p₀.eval r = 0 → p₀.eval r' = 0 → r ≠ r' → 3 * δ < |r - r'|)
    (hσ : |σ - σ₀| < δ)
    (hlev : (∀ r, p₀.eval r = 0 → 3 * δ < |σ₀ - r|) ∨ (q.eval σ = 0 ∧ p₀.eval σ₀ = 0)) :
    cntLt q σ = cntLt p₀ σ₀ := by
  classical
  have hR : ∀ r, r ∈ p₀.roots.toFinset ↔ p₀.eval r = 0 := fun r => by
    simp [mem_roots hp₀, IsRoot.def]
  have hQ : ∀ r, r ∈ q.roots.toFinset ↔ q.eval r = 0 := fun r => by
    simp [mem_roots hq, IsRoot.def]
  choose! φ hφ1 hφ2 using hex
  have hφ : ∀ r, p₀.eval r = 0 → φ r ∈ Ioo (r - δ) (r + δ) ∧ q.eval (φ r) = 0 := fun r h =>
    ⟨hφ1 r h, hφ2 r h⟩
  have hφd : ∀ r, p₀.eval r = 0 → |φ r - r| < δ := fun r h => by
    obtain ⟨⟨h1, h2⟩, _⟩ := hφ r h
    rw [abs_lt]; constructor <;> linarith
  -- a root of `q` is the image of the root of `p₀` next to it
  have hpre : ∀ s, q.eval s = 0 → ∃ r, p₀.eval r = 0 ∧ φ r = s := fun s hs => by
    obtain ⟨r, hr, hsr⟩ := hroot s hs
    refine ⟨r, hr, huniq r hr _ _ ?_ ?_ (hφ r hr).2 hs⟩
    · exact Ioo_subset_Icc_self (hφ r hr).1
    · rw [abs_lt] at hsr; exact ⟨by linarith [hsr.1], by linarith [hsr.2]⟩
  -- the order is kept
  have hord : ∀ r, p₀.eval r = 0 → (r < σ₀ ↔ φ r < σ) := by
    intro r hr
    have h1 := hφd r hr
    rw [abs_lt] at h1 hσ
    rcases hlev with hA | ⟨hqσ, hσ₀⟩
    · have h2 := hA r hr
      constructor
      · intro hlt
        rw [abs_of_pos (by linarith)] at h2
        linarith [h1.2, hσ.1]
      · intro hlt
        by_contra hge
        push Not at hge
        rw [abs_of_nonpos (by linarith)] at h2
        linarith [h1.1, hσ.2]
    · obtain ⟨r', hr', hr'σ⟩ := hpre σ hqσ
      have hrr : r' = σ₀ := by
        by_contra hne
        have := hsep r' σ₀ hr' hσ₀ hne
        have h3 := hφd r' hr'
        rw [hr'σ, abs_lt] at h3
        rw [lt_abs] at this
        rcases this with h | h <;> linarith [h3.1, h3.2]
      subst hrr
      by_cases hre : r = r'
      · subst hre; rw [hr'σ]; simp
      · have h2 := hsep r r' hr hr' hre
        constructor
        · intro hlt
          rw [abs_of_neg (by linarith)] at h2
          linarith [h1.2, hσ.1]
        · intro hlt
          by_contra hge
          push Not at hge
          rw [abs_of_pos (by have := lt_of_le_of_ne hge (Ne.symm hre); linarith)] at h2
          linarith [h1.1, hσ.2]
  unfold cntLt
  symm
  refine card_bij (fun r _ => φ r) ?_ ?_ ?_
  · intro r hr
    rw [mem_filter, hR] at hr
    rw [mem_filter, hQ]
    exact ⟨(hφ r hr.1).2, (hord r hr.1).mp hr.2⟩
  · intro r₁ h₁ r₂ h₂ he
    rw [mem_filter, hR] at h₁ h₂
    by_contra hne
    have := hsep r₁ r₂ h₁.1 h₂.1 hne
    have a1 := hφd r₁ h₁.1
    have a2 := hφd r₂ h₂.1
    rw [he] at a1
    rw [abs_lt] at a1 a2
    rw [lt_abs] at this
    rcases this with h | h <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro s hs
    rw [mem_filter, hQ] at hs
    obtain ⟨r, hr, rfl⟩ := hpre s hs.1
    exact ⟨r, by rw [mem_filter, hR]; exact ⟨hr, (hord r hr).mpr hs.2⟩, rfl⟩

/-- **Local constancy of the number of roots below a level.** -/
theorem eventually_cntLt_eq {S : Set ℝ} {t₀ : ℝ} {P : ℝ → ℝ[X]} {d : ℕ}
    (hd : ∀ t, (P t).natDegree ≤ d)
    (hc : ∀ k, ContinuousWithinAt (fun t => (P t).coeff k) S t₀)
    (hlc : (P t₀).coeff d ≠ 0)
    (hsimple : ∀ s, (P t₀).eval s = 0 → (P t₀).derivative.eval s ≠ 0)
    {σ : ℝ → ℝ} (hσ : ContinuousWithinAt σ S t₀)
    (hvar : (P t₀).eval (σ t₀) ≠ 0 ∨ ∀ᶠ t in 𝓝[S] t₀, (P t).eval (σ t) = 0) :
    ∀ᶠ t in 𝓝[S] t₀, cntLt (P t) (σ t) = cntLt (P t₀) (σ t₀) := by
  set p₀ := P t₀ with hp₀def
  have hp₀ : p₀ ≠ 0 := fun h => hlc (by rw [h, coeff_zero])
  set R₀ := p₀.roots.toFinset with hR₀
  have hR : ∀ r, r ∈ R₀ ↔ p₀.eval r = 0 := fun r => by
    simp [R₀, mem_roots hp₀, IsRoot.def]
  -- the bound on the roots
  set B : ℝ → ℝ := fun t => (∑ k ∈ range (d + 1), |(P t).coeff k|) / |(P t).coeff d| + 1
  have hB : Tendsto B (𝓝[S] t₀) (𝓝 (B t₀)) := by
    have hs : Tendsto (fun t => ∑ k ∈ range (d + 1), |(P t).coeff k|) (𝓝[S] t₀)
        (𝓝 (∑ k ∈ range (d + 1), |(P t₀).coeff k|)) :=
      tendsto_finsetSum _ fun k _ => (hc k).tendsto.abs
    exact (hs.div (hc d).tendsto.abs (abs_ne_zero.mpr hlc)).add_const 1
  set M := B t₀ + 1
  have hM0 : 0 ≤ M := by
    have : 0 ≤ (∑ k ∈ range (d + 1), |(P t₀).coeff k|) / |(P t₀).coeff d| :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
    simp only [M, B]; linarith
  have hRM : ∀ r ∈ R₀, |r| < M - 1 := fun r hr => by
    have := abs_lt_of_root (hd t₀) hlc ((hR r).mp hr)
    simp only [M, B]; linarith
  -- the choice of `δ`
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun δ h => h.2
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ R₀, ∀ u ∈ Icc (r - δ) (r + δ),
      p₀.derivative.eval u ≠ 0 := by
    refine (eventually_all_finset R₀).2 fun r hr => ?_
    have h := hsimple r ((hR r).mp hr)
    have hcont : ContinuousAt (fun u => p₀.derivative.eval u) r :=
      p₀.derivative.continuous.continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne h)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ u hu
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, hδ.2])
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ R₀, ∀ r' ∈ R₀, r ≠ r' → 3 * δ < |r - r'| := by
    refine (eventually_all_finset R₀).2 fun r hr => (eventually_all_finset R₀).2 fun r' hr' => ?_
    by_cases hrr : r = r'
    · exact Filter.Eventually.of_forall fun _ h => absurd hrr h
    · have : 0 < |r - r'| / 3 := by
        have := abs_pos.mpr (sub_ne_zero.mpr hrr); positivity
      filter_upwards [Ioo_mem_nhdsGT this] with δ hδ _
      linarith [hδ.2]
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p₀.eval (σ t₀) ≠ 0 → ∀ r ∈ R₀, 3 * δ < |σ t₀ - r| := by
    by_cases h0 : p₀.eval (σ t₀) = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd h0 h
    · have : ∀ r ∈ R₀, ∀ᶠ δ in 𝓝[>] (0 : ℝ), 3 * δ < |σ t₀ - r| := fun r hr => by
        have hne : σ t₀ ≠ r := fun h => h0 (by rw [h]; exact (hR r).mp hr)
        have : 0 < |σ t₀ - r| / 3 := by
          have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
        filter_upwards [Ioo_mem_nhdsGT this] with δ hδ
        linarith [hδ.2]
      filter_upwards [(eventually_all_finset R₀).2 this] with δ hδ _ using hδ
  have e5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨δ, ⟨⟨⟨⟨hδ1, hδd⟩, hδr⟩, hδσ⟩, hδ0⟩⟩ := ((((e1.and e2).and e3).and e4).and e5).exists
  have hδ0 : (0 : ℝ) < δ := hδ0
  -- the compact sets and the lower bounds
  set K₁ := Icc (-M) M \ ⋃ r ∈ R₀, Ioo (r - δ) (r + δ)
  have hK₁ : IsCompact K₁ :=
    isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
  have hK₁pos : ∀ s ∈ K₁, 0 < |p₀.eval s| := by
    intro s hs
    refine abs_pos.mpr fun h => hs.2 ?_
    exact mem_biUnion ((hR s).mpr h) ⟨by linarith, by linarith⟩
  obtain ⟨m₁, hm₁, hm₁le⟩ := exists_pos_le_of_isCompact hK₁
    p₀.continuous.continuousOn.abs hK₁pos
  have hm₁le' : ∀ x ∈ K₁, m₁ ≤ |p₀.eval x| := hm₁le
  set K₂ := ⋃ r ∈ R₀, Icc (r - δ) (r + δ)
  have hK₂ : IsCompact K₂ := R₀.isCompact_biUnion fun _ _ => isCompact_Icc
  have hK₂pos : ∀ s ∈ K₂, 0 < |p₀.derivative.eval s| := by
    intro s hs
    obtain ⟨r, hr, hs⟩ := mem_iUnion₂.mp hs
    exact abs_pos.mpr (hδd r hr s hs)
  obtain ⟨m₂, hm₂, hm₂le⟩ := exists_pos_le_of_isCompact hK₂
    p₀.derivative.continuous.continuousOn.abs hK₂pos
  have hm₂le' : ∀ x ∈ K₂, m₂ ≤ |p₀.derivative.eval x| := hm₂le
  -- the endpoints lie in `K₁`
  have hnotin : ∀ r ∈ R₀, ∀ x, |x - r| = δ → x ∉ ⋃ r' ∈ R₀, Ioo (r' - δ) (r' + δ) := by
    intro r hr x hx h
    obtain ⟨r', hr', hin⟩ := mem_iUnion₂.mp h
    have hin' : |x - r'| < δ := abs_lt.mpr ⟨by linarith [hin.1], by linarith [hin.2]⟩
    by_cases hrr : r = r'
    · subst hrr; linarith
    · have h3 := hδr r hr r' hr' hrr
      have h4 : |r - r'| < 3 * δ := by
        rw [abs_lt] at hin' ⊢
        rcases (abs_eq hδ0.le).mp hx with h | h <;> constructor <;> linarith [hin'.1, hin'.2]
      linarith
  have hIM : ∀ r ∈ R₀, ∀ u ∈ Icc (r - δ) (r + δ), |u| ≤ M := by
    intro r hr u hu
    have := hRM r hr
    rw [abs_lt] at this
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hend : ∀ r ∈ R₀, r - δ ∈ K₁ ∧ r + δ ∈ K₁ := by
    intro r hr
    have h1 := hIM r hr (r - δ) ⟨le_rfl, by linarith⟩
    have h2 := hIM r hr (r + δ) ⟨by linarith, le_rfl⟩
    refine ⟨⟨abs_le.mp h1, hnotin r hr _ ?_⟩, ⟨abs_le.mp h2, hnotin r hr _ ?_⟩⟩
    · rw [show r - δ - r = -δ by ring, abs_neg, abs_of_pos hδ0]
    · rw [show r + δ - r = δ by ring, abs_of_pos hδ0]
  -- the parameters near `t₀`
  have f1 : ∀ᶠ t in 𝓝[S] t₀, B t < M :=
    hB.eventually (gt_mem_nhds (by simp only [M]; linarith))
  have f2 : ∀ᶠ t in 𝓝[S] t₀, (P t).coeff d ≠ 0 := (hc d).tendsto.eventually_ne hlc
  have f3 : ∀ᶠ t in 𝓝[S] t₀, coeffDist (P t) p₀ d M < min m₁ m₂ :=
    (tendsto_coeffDist d M hc).eventually (gt_mem_nhds (lt_min hm₁ hm₂))
  have f4 : ∀ᶠ t in 𝓝[S] t₀, |σ t - σ t₀| < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hσ.tendsto δ hδ0] with t ht
    rwa [Real.dist_eq] at ht
  have f5 : ∀ᶠ t in 𝓝[S] t₀, p₀.eval (σ t₀) ≠ 0 ∨ (P t).eval (σ t) = 0 := by
    rcases hvar with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · exact h.mono fun _ h => Or.inr h
  filter_upwards [f1, f2, f3, f4, f5] with t hB1 hc1 hcd hσt hv
  set q := P t with hqdef
  have hq : q ≠ 0 := fun h => hc1 (by rw [h, coeff_zero])
  have hclose : ∀ s, |s| ≤ M → |q.eval s - p₀.eval s| < m₁ ∧
      |q.derivative.eval s - p₀.derivative.eval s| < m₂ := by
    intro s hs
    have a := abs_eval_sub_le (p := q) (q := p₀) (hd t) (hd t₀) hM0 hs
    exact ⟨a.1.trans_lt (hcd.trans_le (min_le_left _ _)),
      a.2.trans_lt (hcd.trans_le (min_le_right _ _))⟩
  refine cntLt_eq_of_match hp₀ hq ?_ ?_ ?_ ?_ hσt ?_
  · intro s hs
    have hsB : |s| < B t := abs_lt_of_root (hd t) hc1 hs
    have hsM : |s| ≤ M := (hsB.trans hB1).le
    by_contra hno
    push Not at hno
    have hK : s ∈ K₁ := by
      refine ⟨abs_le.mp hsM, fun h => ?_⟩
      obtain ⟨r, hr, hin⟩ := mem_iUnion₂.mp h
      have h1 := hno r ((hR r).mp hr)
      have h2 : |s - r| < δ := abs_lt.mpr ⟨by linarith [hin.1], by linarith [hin.2]⟩
      linarith
    have h1 := hm₁le' s hK
    have h2 := (hclose s hsM).1
    rw [hs, zero_sub, abs_neg] at h2
    linarith
  · intro r hr
    have hr' := (hR r).mpr hr
    obtain ⟨hl, hu⟩ := hend r hr'
    have hp := eval_mul_eval_neg hδ0 (hδd r hr') hr
    have hlM : |r - δ| ≤ M := hIM r hr' _ ⟨le_rfl, by linarith⟩
    have huM : |r + δ| ≤ M := hIM r hr' _ ⟨by linarith, le_rfl⟩
    have s1 := mul_pos_of_abs_sub_lt ((hclose _ hlM).1.trans_le (hm₁le' _ hl))
    have s2 := mul_pos_of_abs_sub_lt ((hclose _ huM).1.trans_le (hm₁le' _ hu))
    have hneg : q.eval (r - δ) * q.eval (r + δ) < 0 := by
      have e : (q.eval (r - δ) * q.eval (r + δ)) * (p₀.eval (r - δ) * p₀.eval (r + δ)) =
          (p₀.eval (r - δ) * q.eval (r - δ)) * (p₀.eval (r + δ) * q.eval (r + δ)) := by ring
      have := mul_pos s1 s2
      rw [← e] at this
      by_contra hc'
      push Not at hc'
      nlinarith
    obtain ⟨c, hc', hc0⟩ := exists_root_of_mul_neg (by linarith) hneg
    exact ⟨c, hc', hc0⟩
  · intro r hr s s' hs hs' h1 h2
    have hr' := (hR r).mpr hr
    refine eq_of_roots_of_derivative_ne (fun u hu => ?_) hs hs' h1 h2
    have hK : u ∈ K₂ := mem_iUnion₂.mpr ⟨r, hr', hu⟩
    have a1 := hm₂le' u hK
    have a2 := (hclose u (hIM r hr' u hu)).2
    intro h0
    rw [h0, zero_sub, abs_neg] at a2
    linarith
  · exact fun r r' h h' hne => hδr r ((hR r).mpr h) r' ((hR r').mpr h') hne
  · by_cases h0 : p₀.eval (σ t₀) = 0
    · exact Or.inr ⟨hv.resolve_left (not_not.mpr h0), h0⟩
    · exact Or.inl fun r hr => hδσ h0 r ((hR r).mpr hr)

end LeanAportes.Erdos1208.Incidence
