/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.MvPolynomial.Jacobian` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/MvPolynomial/Jacobian.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open MvPolynomial

variable {𝕜 σ ι : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]

/-- The derivative of polynomial evaluation is the sum of its evaluated formal partial
derivatives times the coordinate projections. -/
theorem MvPolynomial.hasFDerivAt_eval (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasFDerivAt (fun y ↦ eval y p)
      (∑ j, eval x (pderiv j p) • (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert! hasFDerivAt_const (𝕜 := 𝕜) a x using 1
    · simp
    · ext y
      simp
  | add p q hp hq =>
    convert! hp.add hq using 1
    · ext y
      simp
    · ext y
      simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    convert! hp.mul (hasFDerivAt_apply i x) using 1
    · ext y
      simp
    · ext y
      simp [Finset.sum_add_distrib, mul_add, Finset.mul_sum,
        Pi.single_apply, apply_ite, mul_comm, mul_left_comm]

section

variable {𝕜 : Type*} [RCLike 𝕜]

namespace MvPolynomial

end MvPolynomial

end

namespace TauCeti

/-- The evaluation map of a polynomial family is analytic. -/
theorem analyticOnNhd_eval_family [Fintype ι] (p : ι → MvPolynomial σ 𝕜) :
    AnalyticOnNhd 𝕜 (fun x : σ → 𝕜 ↦ fun i ↦ eval x (p i)) Set.univ :=
  AnalyticOnNhd.pi fun i ↦
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id 𝕜 (σ → 𝕜)) (p i)

end TauCeti
