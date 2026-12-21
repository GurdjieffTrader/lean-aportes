/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Crosscut/Endpoints.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* P. L. Duren, *Univalent Functions*, Ch. 3.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Crosscut.Basic
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Metric

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Metric Set Topology
open scoped Real

variable {c ζ : ℂ} {r ρ : ℝ}

/-- **The half-angle of a genuine circular crosscut is positive**, so the crosscut occupies a
nondegenerate arc of angles. This is `Real.arccos_pos` at `ρ / (2 * r)`, the argument being below
`1` exactly because `ρ < 2 * r`. -/
theorem arccos_div_two_mul_pos (hr : 0 < r) (hρr : ρ < 2 * r) :
    0 < Real.arccos (ρ / (2 * r)) :=
  Real.arccos_pos.mpr ((div_lt_one (by linarith)).mpr hρr)

/-- **A genuine circular crosscut spans less than a half turn**: its half-angle is below `π / 2`.
This is `Real.arccos_lt_pi_div_two` at `ρ / (2 * r)`, the argument being positive exactly because
`0 < ρ`.

The bound is what makes the chord distance along a crosscut unimodal
(`TauCeti.isPreconnected_ball_inter_sphere_inter_ball`) and what keeps the closed arc of angles
inside one period, so that `TauCeti.circleMap` is injective on it. -/
theorem arccos_div_two_mul_lt_pi_div_two (hρ : 0 < ρ) (hr : 0 < r) :
    Real.arccos (ρ / (2 * r)) < π / 2 :=
  Real.arccos_lt_pi_div_two.mpr (div_pos hρ (by linarith))

/-- A point of `sphere ζ ρ`, in angular coordinates, lies in `closedBall c r` exactly when its
angle satisfies the weak cosine inequality complementary to
`TauCeti.circleMap_mem_ball_iff`.

This is the general criterion `TauCeti.circleMap_mem_closedBall_iff_sq` at `dist ζ c = r`, where
the two squared radii cancel and the surviving condition
`ρ ^ 2 ≤ 2 * ρ * r * cos (θ - arg (c - ζ))` may be divided by `ρ > 0`. -/
theorem circleMap_mem_closedBall_iff (hζ : dist ζ c = r) (hρ : 0 < ρ) (θ : ℝ) :
    circleMap ζ ρ θ ∈ closedBall c r ↔
      ρ ≤ 2 * r * Real.cos (θ - (c - ζ).arg) := by
  rw [circleMap_mem_closedBall_iff_sq (hζ ▸ dist_nonneg) ρ θ, hζ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The `simp`-normal form of `TauCeti.circleMap_mem_closedBall_iff`. -/
@[simp]
theorem dist_circleMap_le_iff (hζ : dist ζ c = r) (hρ : 0 < ρ) (θ : ℝ) :
    dist (circleMap ζ ρ θ) c ≤ r ↔
      ρ ≤ 2 * r * Real.cos (θ - (c - ζ).arg) :=
  circleMap_mem_closedBall_iff hζ hρ θ

/-- A point of `sphere ζ ρ`, in angular coordinates, lies on `sphere c r` exactly when its angle
satisfies the corresponding cosine equality. -/
theorem circleMap_mem_sphere_iff (hζ : dist ζ c = r) (hρ : 0 < ρ) (θ : ℝ) :
    circleMap ζ ρ θ ∈ sphere c r ↔
      ρ = 2 * r * Real.cos (θ - (c - ζ).arg) := by
  rw [mem_sphere, eq_iff_le_not_lt, dist_circleMap_le_iff hζ hρ,
    dist_circleMap_lt_iff hζ hρ, eq_iff_le_not_lt]

/-- A genuine circular crosscut is exactly one open angular arc. -/
theorem ball_inter_sphere_eq_circleMap_image_Ioo (hζ : dist ζ c = r) (hρ : 0 < ρ)
    (hρr : ρ < 2 * r) :
    ball c r ∩ sphere ζ ρ =
      circleMap ζ ρ '' Ioo
        ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
        ((c - ζ).arg + Real.arccos (ρ / (2 * r))) := by
  have hr : 0 < r := by linarith
  have hx0 : 0 < ρ / (2 * r) := div_pos hρ (by positivity)
  ext z
  constructor
  · rintro ⟨hzball, hzsphere⟩
    obtain ⟨t, ht, rfl⟩ := exists_mem_Icc_circleMap_eq (c - ζ).arg hzsphere
    rw [circleMap_mem_ball_iff hζ hρ] at hzball
    have hcos : ρ / (2 * r) < Real.cos t := by
      rw [div_lt_iff₀ (by positivity)]
      simpa only [add_sub_cancel_left, mul_comm] using hzball
    have ht' := (Real.lt_cos_iff_mem_Ioo (by linarith) ht).mp hcos
    exact ⟨(c - ζ).arg + t, by constructor <;> linarith [ht'.1, ht'.2], rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨?_, circleMap_mem_sphere ζ hρ.le θ⟩
    rw [circleMap_mem_ball_iff hζ hρ]
    have ht : θ - (c - ζ).arg ∈ Icc (-π) π := by
      have hφπ2 := arccos_div_two_mul_lt_pi_div_two hρ hr
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    have hcos := (Real.lt_cos_iff_mem_Ioo (by linarith) ht).mpr
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    simpa only [mul_comm] using ((div_lt_iff₀ (by positivity)).mp hcos)

/-- The closure-side companion of
`TauCeti.ball_inter_sphere_eq_circleMap_image_Ioo`: a genuine circular crosscut together with its
two endpoints is one closed angular arc. -/
theorem closedBall_inter_sphere_eq_circleMap_image_Icc (hζ : dist ζ c = r) (hρ : 0 < ρ)
    (hρr : ρ < 2 * r) :
    closedBall c r ∩ sphere ζ ρ =
      circleMap ζ ρ '' Icc
        ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
        ((c - ζ).arg + Real.arccos (ρ / (2 * r))) := by
  have hr : 0 < r := by linarith
  have hx1 : ρ / (2 * r) < 1 := (div_lt_one (by positivity)).mpr hρr
  ext z
  constructor
  · rintro ⟨hzball, hzsphere⟩
    obtain ⟨t, ht, rfl⟩ := exists_mem_Icc_circleMap_eq (c - ζ).arg hzsphere
    rw [circleMap_mem_closedBall_iff hζ hρ] at hzball
    have hcos : ρ / (2 * r) ≤ Real.cos t := by
      rw [div_le_iff₀ (by positivity)]
      simpa only [add_sub_cancel_left, mul_comm] using hzball
    have ht' := (Real.le_cos_iff_mem_Icc hx1.le ht).mp hcos
    exact ⟨(c - ζ).arg + t, by constructor <;> linarith [ht'.1, ht'.2], rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨?_, circleMap_mem_sphere ζ hρ.le θ⟩
    rw [circleMap_mem_closedBall_iff hζ hρ]
    have ht : θ - (c - ζ).arg ∈ Icc (-π) π := by
      have hφπ2 := arccos_div_two_mul_lt_pi_div_two hρ hr
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    have hcos := (Real.le_cos_iff_mem_Icc hx1.le ht).mpr
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    simpa only [mul_comm] using ((div_le_iff₀ (by positivity)).mp hcos)

/-- The two angular endpoints of a genuine circular crosscut are distinct. -/
theorem circleMap_crosscut_endpoints_ne (hρ : 0 < ρ) (hρr : ρ < 2 * r) (c ζ : ℂ) :
    circleMap ζ ρ ((c - ζ).arg - Real.arccos (ρ / (2 * r))) ≠
      circleMap ζ ρ ((c - ζ).arg + Real.arccos (ρ / (2 * r))) := by
  have hr : 0 < r := by linarith
  have hφ0 := arccos_div_two_mul_pos hr hρr
  have hφπ2 := arccos_div_two_mul_lt_pi_div_two hρ hr
  intro h
  have heq := eq_of_circleMap_eq hρ.ne'
    (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos]) h
  linarith

/-- The two circles bounding a genuine circular crosscut meet at exactly its two angular
endpoints. -/
theorem sphere_inter_sphere_eq_pair_circleMap (hζ : dist ζ c = r) (hρ : 0 < ρ)
    (hρr : ρ < 2 * r) :
    sphere c r ∩ sphere ζ ρ =
      {circleMap ζ ρ ((c - ζ).arg - Real.arccos (ρ / (2 * r))),
        circleMap ζ ρ ((c - ζ).arg + Real.arccos (ρ / (2 * r)))} := by
  have hr : 0 < r := by linarith
  let φ := Real.arccos (ρ / (2 * r))
  let p := circleMap ζ ρ ((c - ζ).arg - φ)
  let q := circleMap ζ ρ ((c - ζ).arg + φ)
  have hx0 : 0 < ρ / (2 * r) := div_pos hρ (by positivity)
  have hx1 : ρ / (2 * r) < 1 := (div_lt_one (by positivity)).mpr hρr
  have hcos : Real.cos φ = ρ / (2 * r) := Real.cos_arccos (by linarith) hx1.le
  have hpζ : p ∈ sphere ζ ρ := circleMap_mem_sphere ζ hρ.le _
  have hqζ : q ∈ sphere ζ ρ := circleMap_mem_sphere ζ hρ.le _
  have hpc : p ∈ sphere c r := by
    rw [circleMap_mem_sphere_iff hζ hρ]
    dsimp [p, φ]
    rw [sub_sub_cancel_left, Real.cos_neg, hcos]
    field_simp
  have hqc : q ∈ sphere c r := by
    rw [circleMap_mem_sphere_iff hζ hρ]
    dsimp [q, φ]
    rw [add_sub_cancel_left, hcos]
    field_simp
  have hpq : p ≠ q := circleMap_crosscut_endpoints_ne hρ hρr c ζ
  ext z
  constructor
  · rintro ⟨hzc, hzζ⟩
    have hne : c ≠ ζ := by
      intro h
      rw [h, dist_self] at hζ
      linarith
    have hz := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (P := ℂ) (V := ℂ) (by norm_num) hne hpq hpc hqc hzc hpζ hqζ hzζ
    simpa only [mem_insert_iff, mem_singleton_iff] using hz
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨hpc, hpζ⟩
    · exact ⟨hqc, hqζ⟩

/-- Closing a genuine open circular crosscut adds exactly its two endpoints. -/
theorem closure_ball_inter_sphere (hζ : dist ζ c = r) (hρ : 0 < ρ) (hρr : ρ < 2 * r) :
    closure (ball c r ∩ sphere ζ ρ) = closedBall c r ∩ sphere ζ ρ := by
  rw [ball_inter_sphere_eq_circleMap_image_Ioo hζ hρ hρr,
    closedBall_inter_sphere_eq_circleMap_image_Icc hζ hρ hρr]
  have hφ0 := arccos_div_two_mul_pos (show (0 : ℝ) < r by linarith) hρr
  let a := (c - ζ).arg - Real.arccos (ρ / (2 * r))
  let b := (c - ζ).arg + Real.arccos (ρ / (2 * r))
  have hab : a < b := by dsimp [a, b]; linarith
  apply le_antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image (continuous_circleMap ζ ρ)).isClosed
  · rintro z ⟨θ, hθ, rfl⟩
    exact mem_closure_image (continuous_circleMap ζ ρ).continuousAt
      (by rwa [closure_Ioo hab.ne])

end TauCeti
