/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.FieldTheory.RealClosure.Sqrt` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/FieldTheory/RealClosure/Sqrt.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IsRealClosed.Real
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Order.Ring.Square

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti.RealClosure

section

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The nonnegative square root of a nonnegative element in a real closed field. -/
noncomputable def nonnegSqrt [IsRealClosed R] {a : R} (ha : 0 ≤ a) : R :=
  Classical.choose ((IsSquare.of_nonneg ha).exists_nonneg_sq)

/-- The selected square root is nonnegative. -/
@[simp]
theorem nonnegSqrt_nonneg
    [IsRealClosed R] {a : R} (ha : 0 ≤ a) :
    0 ≤ nonnegSqrt ha :=
  (Classical.choose_spec ((IsSquare.of_nonneg ha).exists_nonneg_sq)).1

/-- The selected square root squares to its input. -/
@[simp]
theorem sq_nonnegSqrt
    [IsRealClosed R] {a : R} (ha : 0 ≤ a) :
    (nonnegSqrt ha) ^ 2 = a :=
  (Classical.choose_spec ((IsSquare.of_nonneg ha).exists_nonneg_sq)).2

end

end TauCeti.RealClosure
