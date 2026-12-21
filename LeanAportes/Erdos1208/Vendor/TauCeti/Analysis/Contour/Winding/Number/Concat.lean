/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Winding.Number.Concat` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Winding/Number/Concat.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

namespace TauCeti.Contour

open Filter Topology

variable {γ : ℝ → ℂ} {a b c : ℝ} {z₀ : ℂ} {Ω : Set ℂ}

/-- The kernel integrand used to define the generalized winding number about `z₀`. This local
abbreviation keeps the concatenation statements readable. -/
local notation "κ[" z "]" => (fun w : ℂ => (w - z)⁻¹)

/-- **Additivity of the generalized winding number from explicit principal-value witnesses.**
If the index-integrand principal values about `z₀` on `[a, b]` and `[b, c]` are `L₁` and `L₂`,
then the winding number over `[a, c]` is the sum of the two winding numbers. -/
theorem windingNumber_eq_add_of_hasCauchyPVAt {L₁ L₂ : ℂ} (h_ab : HasCauchyPVAt γ a b κ[z₀] z₀ L₁)
    (h_bc : HasCauchyPVAt γ b c κ[z₀] z₀ L₂) :
    windingNumber γ a c z₀ = windingNumber γ a b z₀ + windingNumber γ b c z₀ := by
  rw [windingNumber_eq_of_hasCauchyPVAt (h_ab.concat h_bc),
    windingNumber_eq_of_hasCauchyPVAt h_ab, windingNumber_eq_of_hasCauchyPVAt h_bc]
  ring

/-- **Additivity of the generalized winding number over adjacent intervals.** It is enough to know
that the principal values defining the two summand winding numbers exist; the principal value on
the concatenated interval is then supplied by `HasCauchyPVAt.concat`. -/
theorem windingNumber_concat (h_ab : CauchyPVExistsAt γ a b κ[z₀] z₀)
    (h_bc : CauchyPVExistsAt γ b c κ[z₀] z₀) :
    windingNumber γ a c z₀ = windingNumber γ a b z₀ + windingNumber γ b c z₀ := by
  exact windingNumber_eq_add_of_hasCauchyPVAt
    h_ab.hasCauchyPVAt_cauchyPVAt h_bc.hasCauchyPVAt_cauchyPVAt

end TauCeti.Contour

end
