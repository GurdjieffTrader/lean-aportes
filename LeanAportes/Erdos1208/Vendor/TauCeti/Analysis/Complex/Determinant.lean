/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Determinant` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Determinant.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.LinearAlgebra.Complex.Determinant
import LeanAportes.Erdos1208.Vendor.TauCeti.LinearAlgebra.Complex.Determinant

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace ContinuousLinearMap

/-- **The Jacobian of a complex dilation-rotation.** Multiplication by `c : ℂ`, read as an
`ℝ`-linear map of the plane, has determinant `‖c‖ ^ 2`. -/
theorem det_restrictScalars_smulRight_one (c : ℂ) :
    ((smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [det, coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    Complex.normSq_eq_norm_sq]
  simp [smulRight_one_eq_toSpanSingleton]

end ContinuousLinearMap

namespace Complex

end Complex
