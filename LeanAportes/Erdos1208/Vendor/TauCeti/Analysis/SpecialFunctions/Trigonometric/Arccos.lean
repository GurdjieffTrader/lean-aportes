/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/SpecialFunctions/Trigonometric/Arccos.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Real

open Set

/-- **An arccosine is at most an angle exactly when the angle's cosine is at most the value.** For
`-1 ≤ x` and an angle `y ∈ [0, π]`, `arccos x ≤ y ↔ cos y ≤ x`. No upper bound on `x` is needed:
for `1 ≤ x` both sides hold. The `Real.arccos` counterpart of Mathlib's
`Real.le_arcsin_iff_sin_le`, with the sides swapped because `Real.arccos` is antitone. -/
theorem arccos_le_iff_cos_le {x y : ℝ} (hx : -1 ≤ x) (hy : y ∈ Icc 0 π) :
    arccos x ≤ y ↔ cos y ≤ x := by
  rcases le_total x 1 with hx₁ | hx₁
  · rw [← strictAntiOn_cos.le_iff_ge hy ⟨arccos_nonneg x, arccos_le_pi x⟩,
      cos_arccos hx hx₁]
  · exact iff_of_true (arccos_of_one_le hx₁ ▸ hy.1) ((cos_le_one y).trans hx₁)

/-- **An angle is at most an arccosine exactly when the value is at most the angle's cosine.** For
`x ≤ 1` and an angle `y ∈ [0, π]`, `y ≤ arccos x ↔ x ≤ cos y`. No lower bound on `x` is needed:
for `x ≤ -1` both sides hold. The `Real.arccos` counterpart of Mathlib's
`Real.arcsin_le_iff_le_sin`. -/
theorem le_arccos_iff_le_cos {x y : ℝ} (hx : x ≤ 1) (hy : y ∈ Icc 0 π) :
    y ≤ arccos x ↔ x ≤ cos y := by
  rcases le_total (-1) x with hx₁ | hx₁
  · rw [← strictAntiOn_cos.le_iff_ge ⟨arccos_nonneg x, arccos_le_pi x⟩ hy,
      cos_arccos hx₁ hx]
  · exact iff_of_true (arccos_of_le_neg_one hx₁ ▸ hy.2) (hx₁.trans (neg_one_le_cos y))

/-- **An angle is below an arccosine exactly when the value is below the angle's cosine.** The
strict form of `Real.le_arccos_iff_le_cos`, for `-1 ≤ x` and an angle `y ∈ [0, π]`; it is the
negation of `Real.arccos_le_iff_cos_le`. -/
theorem lt_arccos_iff_lt_cos {x y : ℝ} (hx : -1 ≤ x) (hy : y ∈ Icc 0 π) :
    y < arccos x ↔ x < cos y :=
  not_le.symm.trans <| (not_congr (arccos_le_iff_cos_le hx hy)).trans not_le

/-- **The cosine exceeds a threshold on a symmetric interval.** For `-1 ≤ x`, the angles of the
period `[-π, π]` at which `Real.cos` exceeds `x` are exactly those of `(-arccos x, arccos x)`. -/
theorem lt_cos_iff_mem_Ioo {x t : ℝ} (hx : -1 ≤ x) (ht : t ∈ Icc (-π) π) :
    x < cos t ↔ t ∈ Ioo (-arccos x) (arccos x) := by
  rw [← cos_abs, ← lt_arccos_iff_lt_cos hx ⟨abs_nonneg t, abs_le.mpr ⟨ht.1, ht.2⟩⟩,
    abs_lt, mem_Ioo]

/-- **The cosine reaches a threshold on a symmetric closed interval.** For `x ≤ 1`, the angles of
the period `[-π, π]` at which `Real.cos` is at least `x` are exactly those of
`[-arccos x, arccos x]`. The weak companion of `Real.lt_cos_iff_mem_Ioo`. -/
theorem le_cos_iff_mem_Icc {x t : ℝ} (hx : x ≤ 1) (ht : t ∈ Icc (-π) π) :
    x ≤ cos t ↔ t ∈ Icc (-arccos x) (arccos x) := by
  rw [← cos_abs, ← le_arccos_iff_le_cos hx ⟨abs_nonneg t, abs_le.mpr ⟨ht.1, ht.2⟩⟩,
    abs_le, mem_Icc]

/-- **The cosine has no interior minimum on `[-π, π]`.** If `k < cos a` and `k < cos b`, with
`-π ≤ a` and `b ≤ π`, then `k < cos θ` for every `θ ∈ [a, b]`.

This is `Real.lt_cos_iff_mem_Ioo` read as unimodality: below `-1` the bound is vacuous, and above it
the angles admitted form an interval, which therefore contains `[a, b]` as soon as it contains both
endpoints. -/
theorem lt_cos_of_mem_Icc {k a b θ : ℝ} (ha : -π ≤ a) (hb : b ≤ π) (hθ : θ ∈ Icc a b)
    (hka : k < cos a) (hkb : k < cos b) : k < cos θ := by
  rcases lt_or_ge k (-1) with hk | hk
  · exact hk.trans_le (neg_one_le_cos θ)
  have hab : a ≤ b := hθ.1.trans hθ.2
  rw [lt_cos_iff_mem_Ioo hk ⟨ha, hab.trans hb⟩] at hka
  rw [lt_cos_iff_mem_Ioo hk ⟨ha.trans hab, hb⟩] at hkb
  rw [lt_cos_iff_mem_Ioo hk ⟨ha.trans hθ.1, hθ.2.trans hb⟩]
  exact ordConnected_Ioo.out hka hkb hθ

end Real
