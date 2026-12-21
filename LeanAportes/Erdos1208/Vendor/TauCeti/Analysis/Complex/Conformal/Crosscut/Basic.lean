/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Crosscut.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Crosscut/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, §2.2 (crosscuts).
 -/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.Ball.Cut
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ClusterSet
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Metric

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Filter Metric Set Topology
open scoped Real

variable {c ζ z : ℂ} {r ρ : ℝ}

/-- **The inversion at a boundary point carries a disc to a half-plane.** If `ζ` lies on the circle
`sphere c r`, then a point `z` lies in `ball c r` exactly when its image `(z - ζ)⁻¹` under the
inversion centred at `ζ` lies in the open half-plane `{w | 1 < 2 * ((c - ζ) * w).re}`.

This is the classical fact that a Möbius map sends a circle through the centre of the inversion to
a line, in the form the crosscut decomposition needs: which *side* of that line the disc goes to.
Multiplied by `normSq (z - ζ)`, the half-plane condition becomes
`normSq (z - c) < normSq (c - ζ) = r ^ 2`. -/
theorem mem_ball_iff_one_lt_two_mul_re_mul_inv (hζ : dist ζ c = r) :
    z ∈ ball c r ↔ 1 < 2 * ((c - ζ) * (z - ζ)⁻¹).re := by
  -- at `z = ζ` both sides are false
  obtain rfl | hz := eq_or_ne z ζ
  · simp [hζ]
  have hns : 0 < normSq (z - ζ) := normSq_pos.mpr (sub_ne_zero.mpr hz)
  -- the half-plane condition, cleared of the denominator `normSq (z - ζ)`
  have key : (2 * ((c - ζ) * (z - ζ)⁻¹).re - 1) * normSq (z - ζ) =
      normSq (c - ζ) - normSq (z - c) := by
    rw [mul_re, inv_re, inv_im]
    field_simp
    simp only [normSq_apply, sub_re, sub_im]
    ring
  -- membership in the disc, compared through squared distances
  have hball : z ∈ ball c r ↔ normSq (z - c) < normSq (c - ζ) := by
    rw [mem_ball, ← hζ, dist_comm ζ, dist_eq, dist_eq, normSq_eq_norm_sq, normSq_eq_norm_sq,
      sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [hball]
  constructor <;> intro h <;> nlinarith

/-- **A circular crosscut is an arc of angles around the direction of the centre.** For `ζ` on the
circle `sphere c r` and `ρ > 0`, the point of `sphere ζ ρ` at angle `θ` lies in `ball c r` exactly
when `ρ < 2 * r * cos (θ - arg (c - ζ))`.

This is the boundary-point case `dist ζ c = r` of `TauCeti.circleMap_mem_ball_iff_sq`. For `r = 0`
both sides are false.

This is not a `simp` lemma, since `Metric.mem_ball` rewrites its left-hand side; the `simp`-normal
companion is `TauCeti.dist_circleMap_lt_iff`. -/
theorem circleMap_mem_ball_iff (hζ : dist ζ c = r) (hρ : 0 < ρ) (θ : ℝ) :
    circleMap ζ ρ θ ∈ ball c r ↔ ρ < 2 * r * Real.cos (θ - (c - ζ).arg) := by
  rw [circleMap_mem_ball_iff_sq (hζ ▸ dist_nonneg) ρ θ, hζ]
  constructor <;> intro h <;> nlinarith

/-- **A circular crosscut is an arc of angles around the direction of the centre**, stated in
`simp` normal form: `TauCeti.circleMap_mem_ball_iff` with the membership in `ball c r` unfolded by
`Metric.mem_ball`. -/
@[simp]
theorem dist_circleMap_lt_iff (hζ : dist ζ c = r) (hρ : 0 < ρ) (θ : ℝ) :
    dist (circleMap ζ ρ θ) c < r ↔ ρ < 2 * r * Real.cos (θ - (c - ζ).arg) :=
  circleMap_mem_ball_iff hζ hρ θ

/-- Every point of a circle has an angular representative in the period of length `2 * π` centred
at any prescribed angle. This also covers radius zero; a negative-radius sphere is empty. -/
theorem exists_mem_Icc_circleMap_eq (α : ℝ) {z : ℂ} (hz : z ∈ sphere ζ ρ) :
    ∃ t ∈ Icc (-π) π, circleMap ζ ρ (α + t) = z := by
  obtain ⟨θ, hθ, rfl⟩ : z ∈ circleMap ζ ρ '' Icc (α - π) (α - π + 2 * π) := by
    rwa [(periodic_circleMap ζ ρ).image_Icc Real.two_pi_pos, range_circleMap,
      abs_of_nonneg (nonneg_of_mem_sphere hz)]
  exact ⟨θ - α, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by rw [add_sub_cancel]⟩

/-- The inversion model of a disc punctured by a crosscut: the intersection of the open half-plane
`{w | 1 < 2 * (a * w).re}` with `ball 0 R` is convex, being an intersection of a half-space with a
ball. -/
private lemma convex_halfPlane_inter_ball (a : ℂ) (R : ℝ) :
    Convex ℝ ({w : ℂ | 1 < 2 * (a * w).re} ∩ ball 0 R) := by
  have hlin : IsLinearMap ℝ fun w : ℂ => 2 * (a * w).re :=
    { map_add := by intro x y; simp [mul_add, Complex.mul_re]
      map_smul := by intro s x; simp [Complex.real_smul, Complex.mul_re]; ring }
  exact (convex_halfSpace_gt hlin 1).inter (convex_ball _ _)

/-- A point of the half-plane `{w | 1 < 2 * (a * w).re}` is nonzero, since at `w = 0` the defining
quantity is `0`. -/
private lemma ne_zero_of_one_lt_two_mul_re_mul {a w : ℂ} (hw : 1 < 2 * (a * w).re) : w ≠ 0 := by
  rintro rfl
  rw [mul_zero, Complex.zero_re] at hw
  linarith

/-- The inversion model region is nonempty when the crosscut radius is less than the diameter,
`ρ < 2 * ‖a‖`; a witness is a real multiple `s / a` with `1 / 2 < s < ‖a‖ / ρ`. -/
private lemma nonempty_halfPlane_inter_ball {a : ℂ} (hρ : 0 < ρ) (hρ' : ρ < 2 * ‖a‖) :
    ({w : ℂ | 1 < 2 * (a * w).re} ∩ ball 0 ρ⁻¹).Nonempty := by
  have hr : 0 < ‖a‖ := by linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (show (1 : ℝ) / 2 < ‖a‖ / ρ by
    rw [lt_div_iff₀ hρ]; linarith)
  refine ⟨(s : ℂ) / a, ?_, ?_⟩
  · rw [mem_ofPred_eq, mul_div_cancel₀ _ (norm_pos_iff.mp hr), ofReal_re]
    linarith
  · rwa [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg (by linarith),
      div_lt_iff₀ hr, inv_mul_eq_div]

/-- The inversion `w ↦ ζ + w⁻¹` carries the model region onto the disc-minus-crosscut region: the
half-plane factor becomes `ball c r` by `TauCeti.mem_ball_iff_one_lt_two_mul_re_mul_inv`, and the
ball factor becomes the complement of `closedBall ζ ρ`. -/
private lemma image_add_inv_halfPlane_inter_ball (hζ : dist ζ c = r) (hρ : 0 < ρ) :
    (fun w : ℂ => ζ + w⁻¹) '' ({w : ℂ | 1 < 2 * ((c - ζ) * w).re} ∩ ball 0 ρ⁻¹)
      = ball c r \ closedBall ζ ρ := by
  ext y
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hw0 : w ≠ 0 := ne_zero_of_one_lt_two_mul_re_mul hw1
    have hne : ζ + w⁻¹ ≠ ζ := by simpa using hw0
    refine ⟨by rwa [mem_ball_iff_one_lt_two_mul_re_mul_inv hζ, add_sub_cancel_left, inv_inv],
      ?_⟩
    rw [mem_ball_zero_iff, lt_inv_comm₀ (norm_pos_iff.mpr hw0) hρ, ← norm_inv] at hw2
    simpa [dist_eq_norm] using hw2
  · rintro ⟨hy1, hy2⟩
    have hyne : y ≠ ζ := by rintro rfl; exact hy2 (mem_closedBall_self hρ.le)
    refine ⟨(y - ζ)⁻¹, ⟨(mem_ball_iff_one_lt_two_mul_re_mul_inv hζ).mp hy1, ?_⟩, by simp⟩
    rw [mem_closedBall, not_le, dist_eq_norm] at hy2
    rwa [mem_ball_zero_iff, norm_inv, inv_lt_inv₀ (hρ.trans hy2) hρ]

/-- **The part of a disc outside a circular crosscut is connected.** For `ζ` on the circle
`sphere c r` and `0 < ρ < 2 * r`, the set `ball c r \ closedBall ζ ρ` is connected, and in
particular nonempty.

The set is not convex; it is the image of a convex set under the inversion `w ↦ ζ + w⁻¹`, as
explained in the module docstring. -/
theorem isConnected_ball_diff_closedBall (hζ : dist ζ c = r) (hρ : 0 < ρ)
    (hρ' : ρ < 2 * r) : IsConnected (ball c r \ closedBall ζ ρ) := by
  have hac : ‖c - ζ‖ = r := by rw [← dist_eq_norm, dist_comm, hζ]
  rw [← image_add_inv_halfPlane_inter_ball hζ hρ]
  refine ((convex_halfPlane_inter_ball _ _).isConnected
    (nonempty_halfPlane_inter_ball hρ (by rw [hac]; exact hρ'))).image _ fun w hw => ?_
  exact (continuousAt_const.add
    (continuousAt_inv₀ (ne_zero_of_one_lt_two_mul_re_mul hw.1))).continuousWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a : E} {C r₀ : ℝ}

end TauCeti
