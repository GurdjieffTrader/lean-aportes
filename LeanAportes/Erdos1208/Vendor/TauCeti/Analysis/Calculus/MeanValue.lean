/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.MeanValue` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/MeanValue.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Operator.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set

namespace Convex

end Convex

namespace UniformContinuousOn

open Metric

end UniformContinuousOn

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Direction

variable {𝕂 : Type*} [RCLike 𝕂] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕂 G]

end Direction

end TauCeti

namespace Convex

variable {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f f' : 𝕜 → G} {s : Set 𝕜} {x y : 𝕜}

end Convex

/-- A chord in a closed unit ball remains uniformly close in the image to its initial point,
relative to the image distance to a prescribed intermediate point, if the parametrization
has bounded derivative and is antilipschitz on the ball. -/
theorem Differentiable.norm_sub_le_mul_of_segment {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {φ : P → Q} (hφd : Differentiable ℝ φ) {C κ : ℝ}
    (hbound : ∀ x ∈ Metric.closedBall (0 : P) 1, ‖fderiv ℝ φ x‖ ≤ C)
    (hanti : ∀ a ∈ Metric.closedBall (0 : P) 1, ∀ b ∈ Metric.closedBall (0 : P) 1,
      ‖a - b‖ ≤ κ * ‖φ a - φ b‖)
    {a b : P} (ha : a ∈ Metric.closedBall (0 : P) 1)
    (hb : b ∈ Metric.closedBall (0 : P) 1) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) s) :
    ‖φ a - φ (a + t • (b - a))‖ ≤ C * κ * ‖φ a - φ (a + s • (b - a))‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0 (by simp))
  have hsnorm : s * ‖b - a‖ ≤ κ * ‖φ a - φ (a + s • (b - a))‖ := by
    have h1 := hanti a ha _ ((convex_closedBall (0 : P) 1).add_smul_sub_mem ha hb hs)
    have heq : a - (a + s • (b - a)) = -(s • (b - a)) := by module
    simpa only [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] using h1
  have hconv := convex_closedBall (0 : P) 1
  have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ ↦ (hφd x).hasFDerivAt.hasFDerivWithinAt) hbound ha
      ((convex_closedBall (0 : P) 1).add_smul_sub_mem ha hb ⟨ht.1, ht.2.trans hs.2⟩)
  have heq : (a + t • (b - a)) - a = t • (b - a) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
  rw [norm_sub_rev]
  refine hmv.trans ?_
  have htnorm : t * ‖b - a‖ ≤ κ * ‖φ a - φ (a + s • (b - a))‖ :=
    (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans hsnorm
  calc C * (t * ‖b - a‖) ≤ C * (κ * ‖φ a - φ (a + s • (b - a))‖) :=
        mul_le_mul_of_nonneg_left htnorm hC
    _ = C * κ * ‖φ a - φ (a + s • (b - a))‖ := by ring

/-- The mean value estimate along a parametrized chord, with bounds on the coordinate
derivatives of a real-valued function and the derivative of the parametrization. -/
theorem Differentiable.abs_sub_le_of_basis_bound {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {φ : P → (Fin n → ℝ)} (hφd : Differentiable ℝ φ)
    {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f) {C D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Metric.closedBall (0 : P) 1, ‖fderiv ℝ φ x‖ ≤ C)
    {a b : P} (ha : a ∈ Metric.closedBall (0 : P) 1)
    (hb : b ∈ Metric.closedBall (0 : P) 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcoord : ∀ t ∈ Set.Ico (0 : ℝ) s, ∀ j : Fin n,
      |fderiv ℝ f (φ (a + t • (b - a))) (Pi.single j (1 : ℝ))| ≤ D) :
    |f (φ (a + s • (b - a))) - f (φ a)| ≤ n * (C * ‖b - a‖) * D * s := by
  let g : ℝ → ℝ := fun t ↦ f (φ (a + t • (b - a)))
  let g' : ℝ → ℝ := fun t ↦
    fderiv ℝ f (φ (a + t • (b - a))) (fderiv ℝ φ (a + t • (b - a)) (b - a))
  have hcurve (t : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
  have hgd (t : ℝ) : HasDerivAt g (g' t) t :=
    (hf _).hasFDerivAt.comp_hasDerivAt t
      ((hφd _).hasFDerivAt.comp_hasDerivAt t (hcurve t))
  have hderiv : ∀ t ∈ Ico (0 : ℝ) s, ‖g' t‖ ≤ n * (C * ‖b - a‖) * D := by
    intro t ht
    have hball := (convex_closedBall (0 : P) 1).add_smul_sub_mem ha hb
      ⟨ht.1, ht.2.le.trans hs.2⟩
    have hvnorm : ‖fderiv ℝ φ (a + t • (b - a)) (b - a)‖ ≤ C * ‖b - a‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound _ hball) (norm_nonneg _))
    have hcoord_bound := (fderiv ℝ f (φ (a + t • (b - a)))).abs_apply_le_card_mul_norm
      (fderiv ℝ φ (a + t • (b - a)) (b - a)) (hcoord t ht)
    have hscalar : |g' t| ≤ n * ‖fderiv ℝ φ (a + t • (b - a)) (b - a)‖ * D := by
      simpa only [g', Fintype.card_fin] using hcoord_bound
    exact hscalar.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvnorm (Nat.cast_nonneg n)) hD)
  have hmain := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ ↦ (hgd t).hasDerivWithinAt) hderiv s (right_mem_Icc.mpr hs.1)
  simpa only [g, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hmain

namespace ContDiff

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ContDiff

namespace IsPreconnected

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G} {s : Set ℝ}

end IsPreconnected

section SecondDifference

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : E → G} {s : Set E} {C L : ℝ}

end SecondDifference
