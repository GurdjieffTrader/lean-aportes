/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Winding.Number.Affine` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Winding/Number/Affine.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.Scale
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.Translate

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

namespace TauCeti.Contour

variable {γ : ℝ → ℂ} {a b : ℝ} {z₀ z c d : ℂ} {Ω : Set ℂ}

/-- The kernel integrand used to define the generalized winding number about `z₀`. This local
abbreviation keeps the affine principal-value statements readable. -/
local notation "κ[" z "]" => (fun w : ℂ => (w - z)⁻¹)

/-- The generalized winding number is invariant under simultaneous affine coordinate change of
the curve and base point, provided the linear coefficient is nonzero. -/
theorem windingNumber_affine (hc : c ≠ 0) :
    windingNumber (fun t => c * γ t + d) a b (c * z₀ + d) = windingNumber γ a b z₀ := by
  calc
    windingNumber (fun t => c * γ t + d) a b (c * z₀ + d)
        = windingNumber (fun t => c * γ t) a b (c * z₀) := by
          exact windingNumber_translate (γ := fun t => c * γ t) (a := a) (b := b)
            (z₀ := c * z₀) d
    _ = windingNumber γ a b z₀ := windingNumber_const_mul (γ := γ) (a := a) (b := b)
      (z₀ := z₀) hc

end TauCeti.Contour

end
