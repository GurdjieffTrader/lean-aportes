/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Concat` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Winding/AbsolutelyContinuous/Concat.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.Concat

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set TauCeti.Contour

namespace AbsolutelyContinuousOnInterval

/-- Off-trace additivity of the winding number over adjacent parameter intervals for an absolutely
continuous curve, in either orientation. -/
theorem windingNumber_concat {γ : ℝ → ℂ} {a b c : ℝ} {z : ℂ}
    (h_ab : AbsolutelyContinuousOnInterval γ a b) (h_bc : AbsolutelyContinuousOnInterval γ b c)
    (hz_ab : z ∉ γ '' uIcc a b) (hz_bc : z ∉ γ '' uIcc b c) :
    windingNumber γ a c z = windingNumber γ a b z + windingNumber γ b c z :=
  TauCeti.Contour.windingNumber_concat
    (cauchyPVExistsAt_of_avoidance h_ab.continuousOn (fun t ht heq ↦ hz_ab ⟨t, ht, heq⟩)
      (h_ab.intervalIntegrable_inv_sub_mul_deriv hz_ab))
    (cauchyPVExistsAt_of_avoidance h_bc.continuousOn (fun t ht heq ↦ hz_bc ⟨t, ht, heq⟩)
      (h_bc.intervalIntegrable_inv_sub_mul_deriv hz_bc))

end AbsolutelyContinuousOnInterval
