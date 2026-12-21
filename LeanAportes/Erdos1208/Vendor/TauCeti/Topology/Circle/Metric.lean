/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Circle.Metric` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Circle/Metric.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

/-- The distance on `Circle` is the distance of the underlying complex numbers. `Circle` is a
plain definition whose metric is transferred from the subtype `Submonoid.unitSphere ℂ`, so this
is `Subtype.dist_eq` seen through that definition. -/
theorem Circle.dist_eq_norm_coe_sub (z w : Circle) : dist z w = ‖(z : ℂ) - w‖ := by
  rw [← Complex.dist_eq]
  exact Subtype.dist_eq _ _

namespace TauCeti

open Metric Set

open scoped Real

/-- The chord of the circle between the angles `a` and `b`, normalized to the chord from angle
`a - b` to angle `0`, which is the quantity Mathlib's `Complex.norm_exp_I_mul_ofReal_sub_one` and
`Real.norm_exp_I_mul_ofReal_sub_one_le` describe. -/
private lemma dist_circleExp_eq_norm_exp_sub_one (a b : ℝ) :
    dist (Circle.exp a) (Circle.exp b) = ‖Complex.exp (Complex.I * (a - b : ℝ)) - 1‖ := by
  have hsplit : Circle.exp a = Circle.exp (a - b) * Circle.exp b := by
    rw [← Circle.exp_add]
    ring_nf
  have hfactor : ((Circle.exp a : ℂ) - (Circle.exp b : ℂ)) =
      ((Circle.exp (a - b) : ℂ) - 1) * (Circle.exp b : ℂ) := by
    rw [hsplit, Circle.coe_mul]
    ring
  rw [Circle.dist_eq_norm_coe_sub, hfactor, norm_mul, Circle.norm_coe, mul_one, Circle.coe_exp,
    mul_comm ((a - b : ℝ) : ℂ) Complex.I]

/-- **The chord formula for the unit circle**: two points of the circle at angles `a` and `b` are at
distance `2 * |sin ((a - b) / 2)|`. -/
theorem dist_circleExp_eq_two_mul_abs_sin (a b : ℝ) :
    dist (Circle.exp a) (Circle.exp b) = 2 * |Real.sin ((a - b) / 2)| := by
  rw [dist_circleExp_eq_norm_exp_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul]
  norm_num

/-- **The chord of a circle of arbitrary centre and radius.** The two points of `circleMap ζ ρ` at
angles `θ` and `θ'` are at distance `2 * |ρ| * |sin ((θ - θ') / 2)|`; nothing is assumed of the
radius, a negative `ρ` tracing the same circle in the other sense.

This is the unit-circle formula `TauCeti.dist_circleExp_eq_two_mul_abs_sin` transported along the
translation and real scaling that carry `Circle.exp` to `circleMap ζ ρ`. -/
theorem dist_circleMap_eq_two_mul_abs_sin (ζ : ℂ) (ρ θ θ' : ℝ) :
    dist (circleMap ζ ρ θ) (circleMap ζ ρ θ') = 2 * |ρ| * |Real.sin ((θ - θ') / 2)| := by
  have hsub : circleMap ζ ρ θ - circleMap ζ ρ θ' =
      (ρ : ℂ) * ((Circle.exp θ : ℂ) - (Circle.exp θ' : ℂ)) := by
    simp only [circleMap, Circle.coe_exp]
    ring
  have hchord : ‖(Circle.exp θ : ℂ) - (Circle.exp θ' : ℂ)‖ = 2 * |Real.sin ((θ - θ') / 2)| := by
    rw [← dist_circleExp_eq_two_mul_abs_sin, Circle.dist_eq_norm_coe_sub]
  rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hchord]
  ring

/-- **The chord with the sign of the angular difference cleared.** For angles at most a full turn
apart the chord `TauCeti.dist_circleMap_eq_two_mul_abs_sin` is `2 * |ρ| * sin (|θ - θ'| / 2)`: the
absolute value moves from outside the sine to inside it.

The width restriction is what makes the two forms differ: it puts the half-angle in `[0, π]`, where
the sine is nonnegative, and past a full turn the half-angle leaves that interval and `|sin|` and
`sin ∘ |·|` part company. Up to `π` the right-hand side is moreover an increasing function of the
angular gap, the half-angle then staying in `[0, π / 2]`; beyond `π` the formula still holds but the
chord shrinks again as the gap widens. -/
theorem dist_circleMap_eq_two_mul_sin_abs (ζ : ℂ) (ρ : ℝ) {θ θ' : ℝ} (h : |θ - θ'| ≤ 2 * π) :
    dist (circleMap ζ ρ θ) (circleMap ζ ρ θ') = 2 * |ρ| * Real.sin (|θ - θ'| / 2) := by
  have habs : |(θ - θ') / 2| = |θ - θ'| / 2 := by rw [abs_div, abs_two]
  rw [dist_circleMap_eq_two_mul_abs_sin,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [habs]; linarith), habs]

/-- **The sine of a half-angle is smallest at an end of the range of angles.** For
`0 < m ≤ t ≤ w < 2 * π`, `sin (t / 2)` is at least `min (sin (m / 2)) (sin (w / 2))`, a positive
number: the half-angle stays in `[0, π]`, where the sine rises to `π / 2` and falls back, so it is
bounded below by its value at whichever end of `[m / 2, w / 2]` the half-angle has not passed.

If `w ≤ π` the first of the two is the binding one and the second is slack; both are needed exactly
because an arc of angular width beyond `π` is allowed. -/
private lemma min_sin_div_two_le_sin_div_two {m t w : ℝ} (hm : 0 < m) (hmt : m ≤ t) (htw : t ≤ w)
    (hw : w < 2 * π) : min (Real.sin (m / 2)) (Real.sin (w / 2)) ≤ Real.sin (t / 2) := by
  rcases le_total (t / 2) (π / 2) with h | h
  · exact (min_le_left _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h (by linarith))
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub (w / 2), ← Real.sin_pi_sub (t / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

/-- **On a non-wrapping arc, closeness in the plane is closeness in angle.** A point of the arc
`circleMap ζ ρ '' Ioo a b` lying within `2 * |ρ| * min (sin (m / 2)) (sin ((b - a) / 2))` of
`circleMap ζ ρ θ₀` is the image of an angle within `m` of `θ₀`. -/
theorem exists_mem_Ioo_circleMap_eq_and_abs_sub_lt_of_mem_ball_circleMap_image_Ioo (ζ : ℂ)
    (ρ : ℝ) {a b θ₀ m : ℝ}
    (hab2π : b - a < 2 * π) (hθ₀ : θ₀ ∈ Icc a b) (hm0 : 0 < m) {x : ℂ}
    (hx : x ∈ circleMap ζ ρ '' Ioo a b ∩
      ball (circleMap ζ ρ θ₀) (2 * |ρ| * min (Real.sin (m / 2)) (Real.sin ((b - a) / 2)))) :
    ∃ θ ∈ Ioo a b, circleMap ζ ρ θ = x ∧ |θ - θ₀| < m := by
  obtain ⟨⟨θ, hθ, rfl⟩, hx⟩ := hx
  refine ⟨θ, hθ, rfl, ?_⟩
  have hwidth : |θ - θ₀| ≤ b - a := by
    rw [abs_le]
    constructor <;> [linarith [hθ.1, hθ₀.2]; linarith [hθ.2, hθ₀.1]]
  have hπ : |θ - θ₀| ≤ 2 * π := by linarith
  rw [mem_ball, dist_circleMap_eq_two_mul_sin_abs ζ ρ hπ] at hx
  rcases lt_or_ge |θ - θ₀| m with hlt | hcon
  · exact hlt
  · exfalso
    -- the chord grows with the angular gap up to the width of the arc
    have hmono : min (Real.sin (m / 2)) (Real.sin ((b - a) / 2)) ≤ Real.sin (|θ - θ₀| / 2) :=
      min_sin_div_two_le_sin_div_two hm0 hcon hwidth hab2π
    nlinarith [abs_nonneg ρ]

/-- **The law of cosines for a point of a circle.** The point of `circleMap ζ ρ` at angle `θ` is at
distance `ρ ^ 2 + dist ζ c ^ 2 - 2 * ρ * dist ζ c * cos (θ - arg (c - ζ))`, squared, from an
arbitrary point `c`. For `ρ ≥ 0` this is the law of cosines as usually read: in the triangle with
vertices `ζ`, `circleMap ζ ρ θ` and `c`, the angle at `ζ` between the two sides of lengths `ρ` and
`dist ζ c` is `θ - arg (c - ζ)`. It is the chord formula
`TauCeti.dist_circleMap_eq_two_mul_abs_sin` with one endpoint allowed off the circle.

Nothing is assumed, and the identity is the signed-radius extension of that reading. For `ρ < 0`
the point `circleMap ζ ρ θ` is the one at angle `θ + π` on the circle of radius `-ρ`, so the side
at `ζ` has length `-ρ` and points in the direction `θ + π`; the identity still holds as stated
because only `ρ ^ 2` and `ρ * cos` occur, and the two sign changes cancel. For `c = ζ` both terms
carrying `dist ζ c` vanish, so the junk value `arg 0 = 0` does no harm and the identity reads
`dist (circleMap ζ ρ θ) ζ ^ 2 = ρ ^ 2`. -/
theorem dist_circleMap_sq (ζ c : ℂ) (ρ θ : ℝ) :
    dist (circleMap ζ ρ θ) c ^ 2
      = ρ ^ 2 + dist ζ c ^ 2 - 2 * ρ * dist ζ c * Real.cos (θ - (c - ζ).arg) := by
  have hdist : dist ζ c = ‖c - ζ‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hsub : circleMap ζ ρ θ - c
      = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (c - ζ) := by
    simp only [circleMap]; ring
  -- the conjugate of `c - ζ` in polar form, valid at `c = ζ` as well
  have hconj : (starRingEnd ℂ) (c - ζ)
      = ((‖c - ζ‖ : ℝ) : ℂ) * Complex.exp (((-(c - ζ).arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (c - ζ)]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    push_cast
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  -- the cross term is the cosine of the angle at `ζ`
  have hre : ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) (c - ζ)).re
      = ρ * ‖c - ζ‖ * Real.cos (θ - (c - ζ).arg) := by
    have hmul : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) (c - ζ)
        = ((ρ * ‖c - ζ‖ : ℝ) : ℂ)
            * Complex.exp (((θ - (c - ζ).arg : ℝ) : ℂ) * Complex.I) := by
      rw [hconj, mul_mul_mul_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hunit : Complex.normSq ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = ρ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    ring
  rw [dist_eq_norm, Complex.sq_norm, hsub, Complex.normSq_sub, hunit, hre,
    Complex.normSq_eq_norm_sq, hdist]
  ring

/-- **When a point of a circle lies in a disc**, read off the law of cosines. For `r ≥ 0` and a
disc `ball c r` whose centre is unrelated to the centre `ζ` of the circle, the point
`circleMap ζ ρ θ` lies in `ball c r` exactly when
`ρ ^ 2 + dist ζ c ^ 2 - r ^ 2 < 2 * ρ * dist ζ c * cos (θ - arg (c - ζ))`.

This is `TauCeti.dist_circleMap_sq` compared with `r ^ 2`, both sides of `dist … < r` being
nonnegative. Nothing is assumed of `ρ`: for `ρ > 0` the point described is the point of
`sphere ζ ρ` at angle `θ`, and for `ρ < 0` it is the point of `sphere ζ (-ρ)` at angle `θ + π`,
the criterion following it as the law of cosines does. Since the right-hand side depends on `θ`
only through `cos (θ - arg (c - ζ))`, the angles it admits form an arc
(`TauCeti.circleMap_mem_ball_of_mem_Icc`).

At a point `ζ` of the boundary circle `sphere c r` the two squared radii cancel and, for `ρ > 0`,
the surviving condition `ρ ^ 2 < 2 * ρ * r * cos (θ - arg (c - ζ))` may be divided by `ρ`; that
case is `TauCeti.circleMap_mem_ball_iff` of
`TauCeti/Analysis/Complex/Conformal/Crosscut/Basic.lean`. -/
theorem circleMap_mem_ball_iff_sq {c ζ : ℂ} {r : ℝ} (hr : 0 ≤ r) (ρ θ : ℝ) :
    circleMap ζ ρ θ ∈ ball c r ↔
      ρ ^ 2 + dist ζ c ^ 2 - r ^ 2 < 2 * ρ * dist ζ c * Real.cos (θ - (c - ζ).arg) := by
  rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hr, dist_circleMap_sq]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **When a point of a circle lies in a closed disc.** The weak companion of
`TauCeti.circleMap_mem_ball_iff_sq`: for `r ≥ 0` and an arbitrary centre `ζ`, the point
`circleMap ζ ρ θ` lies in `closedBall c r` exactly when
`ρ ^ 2 + dist ζ c ^ 2 - r ^ 2 ≤ 2 * ρ * dist ζ c * cos (θ - arg (c - ζ))`. Nothing is assumed of
`ρ`, whose sign is read as it is there.

At a point `ζ` of the boundary circle `sphere c r` the two squared radii cancel and, for `ρ > 0`,
the surviving condition may be divided by `ρ`; that case is
`TauCeti.circleMap_mem_closedBall_iff` of
`TauCeti/Analysis/Complex/Conformal/Crosscut/Endpoints.lean`. -/
theorem circleMap_mem_closedBall_iff_sq {c ζ : ℂ} {r : ℝ} (hr : 0 ≤ r) (ρ θ : ℝ) :
    circleMap ζ ρ θ ∈ closedBall c r ↔
      ρ ^ 2 + dist ζ c ^ 2 - r ^ 2 ≤ 2 * ρ * dist ζ c * Real.cos (θ - (c - ζ).arg) := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_circleMap_sq]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **A circle meets a disc in a connected set of angles.** If the angles `a` and `b` both lie
within `π` of the direction `arg (c - ζ)` from the centre `ζ` of the circle to the centre `c` of
the disc, and both put the point of `sphere ζ ρ` they name inside `ball c r`, then so does every
angle in `[a, b]`.

This is `TauCeti.circleMap_mem_ball_iff_sq` read through the unimodality of `cos` on a period
centred at `arg (c - ζ)`, which is `Real.lt_cos_of_mem_Icc`. Neither `0 < r` nor any relation
between `ζ` and the disc is assumed: the first is forced by the hypotheses, and the second is not
needed, so the conclusion covers a cutting circle centred anywhere and not only the circular
crosscut at a boundary point `ζ` of the disc. Two
degenerate cases are covered as well, in both of which the criterion is independent of the angle: a
circle centred at `c` itself, whose points are all at the same distance from `c`, and the circle of
radius `ρ = 0`, which is the single point `ζ`. -/
theorem circleMap_mem_ball_of_mem_Icc {c ζ : ℂ} {r ρ : ℝ} (hρ : 0 ≤ ρ) {a b θ : ℝ}
    (ha : -π ≤ a - (c - ζ).arg) (hb : b - (c - ζ).arg ≤ π) (hθ : θ ∈ Icc a b)
    (hain : circleMap ζ ρ a ∈ ball c r) (hbin : circleMap ζ ρ b ∈ ball c r) :
    circleMap ζ ρ θ ∈ ball c r := by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hain)
  rw [circleMap_mem_ball_iff_sq hr.le] at hain hbin ⊢
  have hnn : (0 : ℝ) ≤ 2 * ρ * dist ζ c := mul_nonneg (by linarith) dist_nonneg
  rcases hnn.eq_or_lt with hd | hpos
  · -- a circle centred at `c`, or one of radius zero: the criterion does not see the angle at all
    rw [← hd] at hain ⊢
    linarith
  · -- otherwise divide by `2 * ρ * dist ζ c` and use that `cos` has no interior minimum
    have hkey : ∀ x : ℝ, (ρ ^ 2 + dist ζ c ^ 2 - r ^ 2
          < 2 * ρ * dist ζ c * Real.cos (x - (c - ζ).arg))
        ↔ (ρ ^ 2 + dist ζ c ^ 2 - r ^ 2) / (2 * ρ * dist ζ c)
          < Real.cos (x - (c - ζ).arg) := fun x => by
      rw [div_lt_iff₀ hpos, mul_comm]
    rw [hkey] at hain hbin ⊢
    exact Real.lt_cos_of_mem_Icc ha hb ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hain hbin

end TauCeti
