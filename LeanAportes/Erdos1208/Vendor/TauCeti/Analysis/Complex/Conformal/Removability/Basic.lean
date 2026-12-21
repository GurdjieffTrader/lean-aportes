/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Removability.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Removability/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ahlfors, *Complex Analysis*, Chapter 4.6.
* Rudin, *Real and Complex Analysis*, Chapter 11.
 -/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Set intervalIntegral MeasureTheory
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set ℂ} {F : ℂ → E}

/-- A rectangle whose open imaginary range avoids `0` has a vanishing boundary integral for any
function continuous on a domain `Ω` containing the (closed) rectangle and holomorphic on the part
of `Ω` off the real axis. This is the per-rectangle input to Morera's theorem; it is applied both
to axis-avoiding rectangles directly and to the two axis-bounded halves of a straddling
rectangle. -/
private lemma boundaryIntegral_eq_zero_off_axis
    (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ 0}))
    {z w : ℂ} (hsub : Complex.Rectangle z w ⊆ Ω) (haxis : (0 : ℝ) ∉ uIoo z.im w.im) :
    ((∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))) = 0 := by
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w
    (hcont.mono hsub) (hdiff.mono fun p hp => ?_)
  rw [Complex.mem_reProdIm, Ioo_min_max, Ioo_min_max] at hp
  exact ⟨hsub (Complex.mem_reProdIm.mpr ⟨uIoo_subset_uIcc_self hp.1, uIoo_subset_uIcc_self hp.2⟩),
    fun h0 => haxis (h0 ▸ hp.2)⟩

/-- The integral of `F` along a vertical edge of the rectangle — the edge with fixed real part `a`
— splits at the real axis: the interval integral over `[[z.im, w.im]]` equals the sum of the
integrals over `z.im → 0` and `0 → w.im`, whenever `F` is continuous on a domain `Ω` containing the
rectangle and `0` lies in the imaginary range `[[z.im, w.im]]`. This is the edge-splitting step
used to recombine the two halves of a straddling rectangle. -/
private lemma vertical_edge_split_at_zero
    (hcont : ContinuousOn F Ω) {z w : ℂ} (hsub : Complex.Rectangle z w ⊆ Ω)
    (h0mem : (0 : ℝ) ∈ [[z.im, w.im]]) {a : ℝ} (ha : a ∈ [[z.re, w.re]]) :
    (∫ y : ℝ in z.im..w.im, F (↑a + ↑y * I)) =
      (∫ y : ℝ in z.im..(0 : ℝ), F (↑a + ↑y * I)) +
        ∫ y : ℝ in (0 : ℝ)..w.im, F (↑a + ↑y * I) := by
  -- `F` is continuous along the edge, hence interval-integrable on the parts below and above `0`.
  have contV : ContinuousOn (fun t : ℝ => F (↑a + ↑t * I)) [[z.im, w.im]] :=
    hcont.comp (by fun_prop) fun t ht => hsub (by
      rw [Complex.Rectangle, Complex.mem_reProdIm]
      exact ⟨by simpa using ha, by simpa using ht⟩)
  refine (integral_add_adjacent_intervals ?_ ?_).symm
  · exact (contV.mono (uIcc_subset_uIcc left_mem_uIcc h0mem)).intervalIntegrable
  · exact (contV.mono (uIcc_subset_uIcc h0mem right_mem_uIcc)).intervalIntegrable

/-- A rectangle that *straddles* the real axis — `0` lies strictly inside its imaginary range — has
a vanishing boundary integral: split it at the axis into a lower and an upper half, each an
axis-bounded rectangle handled by `boundaryIntegral_eq_zero_off_axis`, and recombine, the shared
axis edge cancelling. -/
private lemma boundaryIntegral_eq_zero_of_straddling
    (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ 0}))
    {z w : ℂ} (hsub : Complex.Rectangle z w ⊆ Ω) (hstr : (0 : ℝ) ∈ uIoo z.im w.im) :
    ((∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))) = 0 := by
  have h0mem : (0 : ℝ) ∈ [[z.im, w.im]] := uIoo_subset_uIcc_self hstr
  -- The lower half `[z, ↑w.re]` and the upper half `[↑z.re, w]`, each bounded by the axis.
  have R1 := boundaryIntegral_eq_zero_off_axis hcont hdiff (z := z) (w := w.re)
    (fun p hp => hsub <| by
      simp only [Complex.Rectangle, Complex.mem_reProdIm, Complex.ofReal_re,
        Complex.ofReal_im] at hp ⊢
      exact ⟨hp.1, uIcc_subset_uIcc left_mem_uIcc h0mem hp.2⟩) (by simp)
  have R2 := boundaryIntegral_eq_zero_off_axis hcont hdiff (z := z.re) (w := w)
    (fun p hp => hsub <| by
      simp only [Complex.Rectangle, Complex.mem_reProdIm, Complex.ofReal_re,
        Complex.ofReal_im] at hp ⊢
      exact ⟨hp.1, uIcc_subset_uIcc h0mem right_mem_uIcc hp.2⟩) (by simp)
  simp only [Complex.ofReal_re, Complex.ofReal_im] at R1 R2
  -- Split each vertical edge at the axis into its part below and its part above.
  rw [vertical_edge_split_at_zero hcont hsub h0mem right_mem_uIcc,
    vertical_edge_split_at_zero hcont hsub h0mem left_mem_uIcc, smul_add, smul_add]
  linear_combination (norm := module) R1 + R2

variable [CompleteSpace E]

/-- **Painlevé removability of the real axis.** A function continuous on an open set `Ω ⊆ ℂ` and
holomorphic on the part of `Ω` off the real axis is holomorphic on all of `Ω`.

This is the base case of removability across a line: an arbitrary line is reduced to it by an
affine change of variable in
`TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω)
    (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ 0})) :
    DifferentiableOn ℂ F Ω := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hΩ).mp ⟨?_, hcont⟩
  intro z w hsub
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  by_cases hstr : (0 : ℝ) ∈ uIoo z.im w.im
  · exact boundaryIntegral_eq_zero_of_straddling hcont hdiff hsub hstr
  · exact boundaryIntegral_eq_zero_off_axis hcont hdiff hsub hstr

private theorem
    differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap_of_ne
    {p q : ℂ} {S : Set ℂ}
    (hpq : p ≠ q) (hS : S ⊆ Set.range (AffineMap.lineMap (k := ℝ) p q))
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω \ S)) :
    DifferentiableOn ℂ F Ω := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hφdiff : Differentiable ℂ (fun w : ℂ => p + (q - p) * w) := by fun_prop
  have hψdiff : Differentiable ℂ (fun z : ℂ => (z - p) / (q - p)) := by fun_prop
  -- `w ↦ p + (q - p) * w` is a biholomorphism of `ℂ`, with inverse `z ↦ (z - p) / (q - p)`.
  have hφinv : ∀ z : ℂ, p + (q - p) * ((z - p) / (q - p)) = z := fun z => by
    rw [mul_div_cancel₀ _ hd]; ring
  have hΩ'open : IsOpen ((fun w : ℂ => p + (q - p) * w) ⁻¹' Ω) := hΩ.preimage hφdiff.continuous
  -- Pulled back along the chart, the removable set is swallowed by the real axis.
  have key : DifferentiableOn ℂ (F ∘ fun w : ℂ => p + (q - p) * w)
      ((fun w : ℂ => p + (q - p) * w) ⁻¹' Ω) := by
    refine differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hΩ'open
      (hcont.comp hφdiff.continuous.continuousOn fun w hw => hw) ?_
    refine hdiff.comp hφdiff.differentiableOn fun w hw => ⟨hw.1, fun hmem => hw.2 ?_⟩
    obtain ⟨t, ht⟩ := hS hmem
    rw [AffineMap.lineMap_apply_module', Complex.real_smul] at ht
    -- `t * (q - p) + p = p + (q - p) * w` forces `w = t`, hence `w.im = 0`.
    have hwt : (q - p) * w = (q - p) * (t : ℂ) := by linear_combination -ht
    simp [mul_left_cancel₀ hd hwt]
  -- Transport back along the inverse chart.
  refine (key.comp hψdiff.differentiableOn fun z hz => ?_).congr fun z _ => ?_
  · simpa only [Set.mem_preimage, hφinv z] using hz
  · simp only [Function.comp_apply, hφinv z]

/-- **Painlevé removability across a line.** Let `S` be any subset of the line through points
`p` and `q`, such as the whole line or a segment. A function continuous on an open set `Ω ⊆ ℂ`
and holomorphic on `Ω \ S` is holomorphic on all of `Ω`.

For distinct `p` and `q`, the line is straightened to the real axis by the affine chart
`w ↦ p + (q - p) * w`; when `p = q`, `S` is a singleton and is contained in any nondegenerate
line through `p`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap
    {p q : ℂ} {S : Set ℂ}
    (hS : S ⊆ Set.range (AffineMap.lineMap (k := ℝ) p q))
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω \ S)) :
    DifferentiableOn ℂ F Ω := by
  by_cases hpq : p = q
  · subst q
    refine differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap_of_ne
      (p := p) (q := p + 1) (by simp) (fun z hz => ?_) hΩ hcont hdiff
    obtain ⟨t, rfl⟩ := hS hz
    exact ⟨0, by simp⟩
  · exact differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap_of_ne
      hpq hS hΩ hcont hdiff

end TauCeti
