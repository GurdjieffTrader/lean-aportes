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

public import LeanAportes.Erdos1208.Incidence.Basic

@[expose] public section

/-! # Arcs of circles as paths in `ℂ`

A point `z` on the circle `c = (o, r)` has the angle `ang c z = arg (z - o)` in `(-π, π]`, and
`z = o + r e^{i ang c z}`. The arc between two points of the circle is drawn by moving the angle
linearly; it is injective because all its angles lie in `(-π, π]`. -/

namespace LeanAportes.Erdos1208.Incidence

open Real

/-- A point of the plane as a complex number. -/
def toC (p : Point) : ℂ := ⟨p 0, p 1⟩

theorem toC_injective : Function.Injective toC := fun _ _ h =>
  point_ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem norm_toC_sub (p q : Point) : ‖toC p - toC q‖ = dist p q := by
  obtain ⟨h0, h⟩ := (dist_eq_iff p q (dist p q)).mp rfl
  have hsq : ‖toC p - toC q‖ ^ 2 = dist p q ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← h]
    simp only [toC, Complex.sub_re, Complex.sub_im]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) h0).mp hsq

/-- The angle of `z` seen from the center of `c`. -/
noncomputable def ang (c : Point × ℝ) (z : Point) : ℝ := Complex.arg (toC z - toC c.1)

theorem ang_mem (c : Point × ℝ) (z : Point) : ang c z ∈ Set.Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- The point of `c` at angle `θ`. -/
noncomputable def arcPt (c : Point × ℝ) (θ : ℝ) : ℂ := toC c.1 + c.2 * Complex.exp (θ * Complex.I)

theorem arcPt_ang {c : Point × ℝ} {z : Point} (hz : dist z c.1 = c.2) : arcPt c (ang c z) = toC z := by
  unfold arcPt ang
  have := Complex.norm_mul_exp_arg_mul_I (toC z - toC c.1)
  rw [norm_toC_sub, hz] at this
  rw [this]
  ring

theorem norm_arcPt_sub {c : Point × ℝ} (hc : 0 < c.2) (θ : ℝ) : ‖arcPt c θ - toC c.1‖ = c.2 := by
  unfold arcPt
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc]

theorem arg_arcPt_sub {c : Point × ℝ} (hc : 0 < c.2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (-π) π) :
    Complex.arg (arcPt c θ - toC c.1) = θ := by
  unfold arcPt
  rw [add_sub_cancel_left, Complex.arg_real_mul _ hc, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I hθ

/-- A point drawn at angle `θ ∈ (-π, π]` lies on the circle, at angle `θ`. -/
theorem of_toC_eq_arcPt {c : Point × ℝ} (hc : 0 < c.2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (-π) π) {w : Point}
    (hw : toC w = arcPt c θ) : dist w c.1 = c.2 ∧ ang c w = θ := by
  refine ⟨?_, ?_⟩
  · rw [← norm_toC_sub, hw, norm_arcPt_sub hc]
  · unfold ang
    rw [hw, arg_arcPt_sub hc hθ]

theorem arcPt_inj {c : Point × ℝ} (hc : 0 < c.2) {θ θ' : ℝ} (hθ : θ ∈ Set.Ioc (-π) π)
    (hθ' : θ' ∈ Set.Ioc (-π) π) (h : arcPt c θ = arcPt c θ') : θ = θ' := by
  rw [← arg_arcPt_sub hc hθ, ← arg_arcPt_sub hc hθ', h]

theorem ang_inj {c : Point × ℝ} {z w : Point} (hz : dist z c.1 = c.2) (hw : dist w c.1 = c.2)
    (h : ang c z = ang c w) : z = w := by
  apply toC_injective
  rw [← arcPt_ang hz, ← arcPt_ang hw, h]

/-- Angles between two angles of `(-π, π]`. -/
theorem mem_Ioc_of_between {a b θ : ℝ} (ha : a ∈ Set.Ioc (-π) π) (hb : b ∈ Set.Ioc (-π) π)
    (h1 : min a b ≤ θ) (h2 : θ ≤ max a b) : θ ∈ Set.Ioc (-π) π := by
  constructor
  · exact lt_of_lt_of_le (lt_min ha.1 hb.1) h1
  · exact h2.trans (max_le ha.2 hb.2)

/-- The angle at time `t` of the arc from angle `a` to angle `b`. -/
def lerp (a b t : ℝ) : ℝ := a + t * (b - a)

theorem lerp_between {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ lerp a b t ∧ lerp a b t ≤ max a b := by
  unfold lerp
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

theorem lerp_strict {a b t : ℝ} (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    min a b < lerp a b t ∧ lerp a b t < max a b := by
  unfold lerp
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor <;> nlinarith

theorem lerp_inj {a b t t' : ℝ} (hab : a ≠ b) (h : lerp a b t = lerp a b t') : t = t' := by
  unfold lerp at h
  have : (t - t') * (b - a) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact absurd (by linarith : a = b) hab

theorem lerp_symm (a b t : ℝ) : lerp b a t = lerp a b (1 - t) := by
  unfold lerp; ring

/-- The arc of `c` from `x` to `y`, as a path in `ℂ`. -/
noncomputable def arcPath (c : Point × ℝ) {x y : Point} (hx : dist x c.1 = c.2) (hy : dist y c.1 = c.2) :
    Path (toC x) (toC y) where
  toFun t := arcPt c (lerp (ang c x) (ang c y) t)
  continuous_toFun := by unfold arcPt lerp; fun_prop
  source' := by
    show arcPt c (lerp _ _ ((0 : unitInterval) : ℝ)) = _
    rw [Set.Icc.coe_zero]; unfold lerp; rw [zero_mul, add_zero]; exact arcPt_ang hx
  target' := by
    show arcPt c (lerp _ _ ((1 : unitInterval) : ℝ)) = _
    rw [Set.Icc.coe_one]; unfold lerp; rw [one_mul, add_sub_cancel]; exact arcPt_ang hy

theorem arcPath_apply (c : Point × ℝ) {x y : Point} (hx : dist x c.1 = c.2) (hy : dist y c.1 = c.2)
    (t : unitInterval) : arcPath c hx hy t = arcPt c (lerp (ang c x) (ang c y) t) := rfl

theorem arcPath_injective {c : Point × ℝ} (hc : 0 < c.2) {x y : Point} (hx : dist x c.1 = c.2)
    (hy : dist y c.1 = c.2) (hxy : x ≠ y) : Function.Injective (arcPath c hx hy) := by
  intro t t' h
  rw [arcPath_apply, arcPath_apply] at h
  have hab : ang c x ≠ ang c y := fun e => hxy (ang_inj hx hy e)
  have h1 := lerp_between (a := ang c x) (b := ang c y) t.2.1 t.2.2
  have h2 := lerp_between (a := ang c x) (b := ang c y) t'.2.1 t'.2.2
  have := arcPt_inj hc (mem_Ioc_of_between (ang_mem c x) (ang_mem c y) h1.1 h1.2)
    (mem_Ioc_of_between (ang_mem c x) (ang_mem c y) h2.1 h2.2) h
  exact Subtype.ext (lerp_inj hab this)

theorem range_arcPath_symm (c : Point × ℝ) {x y : Point} (hx : dist x c.1 = c.2)
    (hy : dist y c.1 = c.2) : Set.range (arcPath c hy hx) = Set.range (arcPath c hx hy) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨unitInterval.symm t, ?_⟩
    rw [arcPath_apply, arcPath_apply, unitInterval.coe_symm_eq, ← lerp_symm]
  · rintro ⟨t, rfl⟩
    refine ⟨unitInterval.symm t, ?_⟩
    rw [arcPath_apply, arcPath_apply, unitInterval.coe_symm_eq, ← lerp_symm]

/-- An interior point of an arc is drawn at an angle strictly between its ends. -/
theorem mem_image_Ioo_arcPath {c : Point × ℝ} {x y : Point} (hx : dist x c.1 = c.2)
    (hy : dist y c.1 = c.2) (hxy : x ≠ y) {z : ℂ}
    (hz : z ∈ arcPath c hx hy '' Set.Ioo (0 : unitInterval) 1) :
    ∃ θ, min (ang c x) (ang c y) < θ ∧ θ < max (ang c x) (ang c y) ∧ z = arcPt c θ := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  have hab : ang c x ≠ ang c y := fun e => hxy (ang_inj hx hy e)
  have h := lerp_strict hab (show (0 : ℝ) < t from ht0) (show (t : ℝ) < 1 from ht1)
  exact ⟨_, h.1, h.2, rfl⟩

end LeanAportes.Erdos1208.Incidence
