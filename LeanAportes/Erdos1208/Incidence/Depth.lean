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

public import LeanAportes.Erdos1208.Incidence.Arcs

@[expose] public section

/-! # Lenses of circles are depth cycles of their slopes

The slope of the circle `c = (o, r)` at a point `z` is `-(z - o).re / (z - o).im`, the slope of the
tangent line. If two distinct circles meet at two points `z ≠ w`, and `z`, `w` lie on the same open
half of each circle (upper or lower), then the difference of the slopes changes sign between `z`
and `w`. This is the step of Sharir and Zahl (§2.5) that turns a lens into a depth cycle; for
circles it is an identity: the difference at `z` is `cross(z - o, o' - o) / ((z - o).im (z - o').im)`,
and `z`, `w` are mirror images in the line of the centers. -/

namespace LeanAportes.Erdos1208.Incidence

open Real

/-- The slope of the tangent to `c` at `z`. -/
noncomputable def slope (c : Point × ℝ) (z : Point) : ℝ :=
  -(toC z - toC c.1).re / (toC z - toC c.1).im

theorem normSq_eq_of_dist {z p : Point} {r : ℝ} (h : dist z p = r) :
    (toC z - toC p).re ^ 2 + (toC z - toC p).im ^ 2 = r ^ 2 := by
  have := norm_toC_sub z p
  rw [h] at this
  rw [← this, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Two points with the same distance to `0` and the same projection on `v ≠ 0` are equal or
mirror images: their cross products with `v` are opposite and nonzero. -/
theorem cross_neg_of {a1 a2 b1 b2 v1 v2 : ℝ} (hv : v1 ≠ 0 ∨ v2 ≠ 0)
    (hr : a1 ^ 2 + a2 ^ 2 = b1 ^ 2 + b2 ^ 2) (hx : a1 * v1 + a2 * v2 = b1 * v1 + b2 * v2)
    (hab : a1 ≠ b1 ∨ a2 ≠ b2) :
    (a1 * v2 - a2 * v1) * (b1 * v2 - b2 * v1) < 0 := by
  have hv2 : 0 < v1 ^ 2 + v2 ^ 2 := by
    rcases hv with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  set X := a1 * v1 + a2 * v2
  set Ya := a1 * v2 - a2 * v1
  set Yb := b1 * v2 - b2 * v1
  have ea : X ^ 2 + Ya ^ 2 = (a1 ^ 2 + a2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by simp only [X, Ya]; ring
  have eb : X ^ 2 + Yb ^ 2 = (b1 ^ 2 + b2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
    rw [hx]; simp only [Yb]; ring
  have hsq : Ya ^ 2 = Yb ^ 2 := by nlinarith
  -- `a` is determined by `X` and `Ya`
  have ha1 : a1 * (v1 ^ 2 + v2 ^ 2) = X * v1 + Ya * v2 := by simp only [X, Ya]; ring
  have ha2 : a2 * (v1 ^ 2 + v2 ^ 2) = X * v2 - Ya * v1 := by simp only [X, Ya]; ring
  have hb1 : b1 * (v1 ^ 2 + v2 ^ 2) = X * v1 + Yb * v2 := by rw [hx]; simp only [Yb]; ring
  have hb2 : b2 * (v1 ^ 2 + v2 ^ 2) = X * v2 - Yb * v1 := by rw [hx]; simp only [Yb]; ring
  have hne : Ya ≠ Yb := by
    intro h
    rcases hab with h1 | h2
    · apply h1
      have : a1 * (v1 ^ 2 + v2 ^ 2) = b1 * (v1 ^ 2 + v2 ^ 2) := by rw [ha1, hb1, h]
      exact mul_right_cancel₀ hv2.ne' this
    · apply h2
      have : a2 * (v1 ^ 2 + v2 ^ 2) = b2 * (v1 ^ 2 + v2 ^ 2) := by rw [ha2, hb2, h]
      exact mul_right_cancel₀ hv2.ne' this
  have hopp : Yb = -Ya := by
    have : (Ya - Yb) * (Ya + Yb) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linarith
  have hYa : Ya ≠ 0 := by
    intro h; apply hne; rw [hopp, h, neg_zero]
  rw [hopp]
  have := pow_pos (abs_pos.mpr hYa) 2
  rw [sq_abs] at this
  nlinarith

/-- **Lens to depth cycle.** -/
theorem slope_sub_mul_slope_sub_neg {c c' : Point × ℝ} (hcc : c ≠ c') {z w : Point} (hzw : z ≠ w)
    (hz : dist z c.1 = c.2) (hw : dist w c.1 = c.2) (hz' : dist z c'.1 = c'.2)
    (hw' : dist w c'.1 = c'.2)
    (hs : 0 < (toC z - toC c.1).im * (toC w - toC c.1).im)
    (hs' : 0 < (toC z - toC c'.1).im * (toC w - toC c'.1).im) :
    (slope c z - slope c' z) * (slope c w - slope c' w) < 0 := by
  have hp : c.1 ≠ c'.1 := by
    intro h
    apply hcc
    refine Prod.ext h ?_
    rw [← hz, ← hz', h]
  have hpq : toC c.1 ≠ toC c'.1 := fun h => hp (toC_injective h)
  have hZW : toC z ≠ toC w := fun h => hzw (toC_injective h)
  have rz := normSq_eq_of_dist hz
  have rw' := normSq_eq_of_dist hw
  have rz' := normSq_eq_of_dist hz'
  have rw'' := normSq_eq_of_dist hw'
  unfold slope
  simp only [Complex.sub_re, Complex.sub_im] at rz rw' rz' rw'' hs hs' ⊢
  generalize toC c.1 = p at *
  generalize toC c'.1 = q at *
  generalize toC z = Z at *
  generalize toC w = W at *
  -- coordinates relative to `p`
  have hv : (q.re - p.re) ≠ 0 ∨ (q.im - p.im) ≠ 0 := by
    by_contra h
    push Not at h
    exact hpq (Complex.ext (by linarith [h.1]) (by linarith [h.2]))
  have hab : (Z.re - p.re) ≠ (W.re - p.re) ∨ (Z.im - p.im) ≠ (W.im - p.im) := by
    by_contra h
    push Not at h
    exact hZW (Complex.ext (by linarith [h.1]) (by linarith [h.2]))
  have hr : (Z.re - p.re) ^ 2 + (Z.im - p.im) ^ 2 = (W.re - p.re) ^ 2 + (W.im - p.im) ^ 2 := by
    rw [rz, rw']
  have hx : (Z.re - p.re) * (q.re - p.re) + (Z.im - p.im) * (q.im - p.im) =
      (W.re - p.re) * (q.re - p.re) + (W.im - p.im) * (q.im - p.im) := by
    have e1 : (Z.re - q.re) ^ 2 + (Z.im - q.im) ^ 2 = (W.re - q.re) ^ 2 + (W.im - q.im) ^ 2 := by
      rw [rz', rw'']
    nlinarith
  have key := cross_neg_of hv hr hx hab
  -- the slope differences
  have hzi : Z.im - p.im ≠ 0 := fun h => by rw [h, zero_mul] at hs; exact lt_irrefl _ hs
  have hwi : W.im - p.im ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact lt_irrefl _ hs
  have hzi' : Z.im - q.im ≠ 0 := fun h => by rw [h, zero_mul] at hs'; exact lt_irrefl _ hs'
  have hwi' : W.im - q.im ≠ 0 := fun h => by rw [h, mul_zero] at hs'; exact lt_irrefl _ hs'
  have ez : -(Z.re - p.re) / (Z.im - p.im) - -(Z.re - q.re) / (Z.im - q.im) =
      ((Z.re - p.re) * (q.im - p.im) - (Z.im - p.im) * (q.re - p.re)) /
        ((Z.im - p.im) * (Z.im - q.im)) := by
    field_simp
    ring
  have ew : -(W.re - p.re) / (W.im - p.im) - -(W.re - q.re) / (W.im - q.im) =
      ((W.re - p.re) * (q.im - p.im) - (W.im - p.im) * (q.re - p.re)) /
        ((W.im - p.im) * (W.im - q.im)) := by
    field_simp
    ring
  rw [ez, ew, div_mul_div_comm]
  apply div_neg_of_neg_of_pos key
  have : 0 < ((Z.im - p.im) * (W.im - p.im)) * ((Z.im - q.im) * (W.im - q.im)) := mul_pos hs hs'
  calc (0 : ℝ) < _ := this
    _ = (Z.im - p.im) * (Z.im - q.im) * ((W.im - p.im) * (W.im - q.im)) := by ring

end LeanAportes.Erdos1208.Incidence
