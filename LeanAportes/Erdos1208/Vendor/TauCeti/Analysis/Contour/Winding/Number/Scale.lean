/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Winding.Number.Scale` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Winding/Number/Scale.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

namespace TauCeti.Contour

variable {γ : ℝ → ℂ} {a b : ℝ} {z₀ c : ℂ} {Ω : Set ℂ}

/-- The kernel integrand used to define the generalized winding number about `z₀`. This local
abbreviation keeps the scaling statements readable. -/
local notation "κ[" z "]" => (fun w : ℂ => (w - z)⁻¹)

private lemma inv_sub_const_mul_eq (hc : c ≠ 0) (w : ℂ) :
    c⁻¹ * (c⁻¹ * (c * w) - z₀)⁻¹ = (c * w - c * z₀)⁻¹ := by
  simp only [inv_mul_cancel_left₀ hc]
  rw [← mul_sub, mul_inv]

/-- The generalized winding number is invariant under simultaneous multiplication of the curve
and the base point by a nonzero complex number. -/
theorem windingNumber_const_mul (hc : c ≠ 0) :
    windingNumber (fun t => c * γ t) a b (c * z₀) = windingNumber γ a b z₀ := by
  rw [windingNumber_eq_cauchyPVAt, windingNumber_eq_cauchyPVAt]
  congr 1
  rw [cauchyPVAt_congr_along_curve (γ := fun t => c * γ t)
    (f := κ[c * z₀]) (g := fun z => c⁻¹ * κ[z₀] (c⁻¹ * z)) (z₀ := c * z₀)]
  · exact cauchyPVAt_const_mul_curve (γ := γ) (a := a) (b := b) (f := κ[z₀]) (z₀ := z₀) hc
  · intro t _
    exact (inv_sub_const_mul_eq (z₀ := z₀) hc (γ t)).symm

end TauCeti.Contour

end
