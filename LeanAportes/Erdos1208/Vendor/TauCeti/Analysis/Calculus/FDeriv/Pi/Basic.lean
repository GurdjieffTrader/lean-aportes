/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.FDeriv.Pi.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/FDeriv/Pi/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Filter Function Topology ContinuousLinearMap

namespace TauCeti

section Update

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Finite ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : (∀ i, E i) → F} {y : ∀ i, E i}

end Update

section SumCompEval

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {φ : ι → 𝕜 → 𝕜} {y : ι → 𝕜}

end SumCompEval

section ProdCompEval

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {φ : ι → 𝕜 → 𝕜}
  {y : ι → 𝕜}

end ProdCompEval

end TauCeti

/-- The derivative of a map that replaces one coordinate of its argument by a scalar or
coordinate-valued function is obtained by replacing that row of the identity derivative. -/
theorem HasFDerivAt.update_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]
    (i : ι) {w : (∀ j, E j) → E i} {w' : (∀ j, E j) →L[𝕜] E i} {x : ∀ j, E j}
    (hw : HasFDerivAt w w' x) :
    HasFDerivAt (fun x ↦ Function.update x i (w x))
      (ContinuousLinearMap.pi (Function.update (fun j ↦
        (ContinuousLinearMap.proj j : (∀ k, E k) →L[𝕜] E j)) i w')) x := by
  let := Fintype.ofFinite ι
  refine hasFDerivAt_pi'' fun j ↦ ?_
  rw [ContinuousLinearMap.proj_pi]
  rcases eq_or_ne j i with rfl | hji
  · simpa using hw
  · simpa [Function.update_apply, hji] using hasFDerivAt_apply (𝕜 := 𝕜) j x
