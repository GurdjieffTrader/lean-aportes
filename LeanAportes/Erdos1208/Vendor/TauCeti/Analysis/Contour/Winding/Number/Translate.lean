/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Winding.Number.Translate` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Winding/Number/Translate.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open Filter Topology

namespace TauCeti.Contour

variable {γ : ℝ → ℂ} {a b : ℝ} {z₀ c : ℂ} {Ω : Set ℂ}

/-- The kernel integrand used to define the generalized winding number about `z₀`. This local
abbreviation keeps the translation statements readable. -/
local notation "κ[" z "]" => (fun w : ℂ => (w - z)⁻¹)

/-- The generalized winding number is invariant under simultaneous translation of the curve and
the base point. -/
theorem windingNumber_translate (c : ℂ) :
    windingNumber (fun t => γ t + c) a b (z₀ + c) = windingNumber γ a b z₀ := by
  rw [windingNumber_eq_cauchyPVAt, windingNumber_eq_cauchyPVAt]
  congr 1
  rw [cauchyPVAt_congr_along_curve (γ := fun t => γ t + c)
    (f := κ[z₀ + c]) (g := fun z => κ[z₀] (z - c)) (z₀ := z₀ + c)]
  · exact cauchyPVAt_translate (γ := γ) (a := a) (b := b) (f := κ[z₀]) (z₀ := z₀) c
  · intro t _
    congr 1
    ring

end TauCeti.Contour

end
