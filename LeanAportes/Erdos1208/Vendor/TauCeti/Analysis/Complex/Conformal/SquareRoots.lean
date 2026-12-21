/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.SquareRoots` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/SquareRoots.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Mathlib PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505), the preceding
  human-curated Riemann-mapping development and its local analytic prerequisites.

* W. Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 13.11.
 -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.BranchLogRoot
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Inverse.Function

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Function Set

variable {U : Set ℂ}

/-- A set `U ⊆ ℂ` **has holomorphic square roots** if every function holomorphic and nowhere zero
on `U` is, on `U`, the square of a function holomorphic on `U`. It is introduced by the anonymous
constructor and eliminated by `TauCeti.HasHolomorphicSquareRoots.exists_differentiableOn_sq_eq`. -/
structure HasHolomorphicSquareRoots (U : Set ℂ) : Prop where
  /-- A function holomorphic and nowhere zero on `U` is, on `U`, the square of a function
  holomorphic on `U`. -/
  exists_differentiableOn_sq_eq ⦃g : ℂ → ℂ⦄ : DifferentiableOn ℂ g U → 0 ∉ g '' U →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ EqOn (fun z => f z ^ 2) g U

/-- **A simply connected open set has holomorphic square roots.** This is the case `n = 2` of
`TauCeti.exists_differentiableOn_pow_eq`. -/
theorem _root_.IsSimplyConnected.hasHolomorphicSquareRoots (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) : HasHolomorphicSquareRoots U :=
  ⟨fun _ hg hg₀ => exists_differentiableOn_pow_eq hUc hUo hg hg₀ two_ne_zero⟩

/-- **Holomorphic square roots are carried along injective holomorphic maps.** If `U` is open and
has holomorphic square roots, and `φ` is holomorphic and injective on `U`, then `φ '' U` has
holomorphic square roots: a root of `g ∘ φ` on `U`, composed with the holomorphic inverse
`Function.invFunOn φ U`, is a root of `g` on `φ '' U`. -/
theorem HasHolomorphicSquareRoots.image (hU : HasHolomorphicSquareRoots U) (hUo : IsOpen U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) (hφi : InjOn φ U) :
    HasHolomorphicSquareRoots (φ '' U) := by
  refine ⟨fun g hg hg₀ => ?_⟩
  have hmaps : MapsTo φ U (φ '' U) := mapsTo_image φ U
  obtain ⟨f, hfd, hfsq⟩ := hU.exists_differentiableOn_sq_eq (hg.comp hφ hmaps) (by
    rintro ⟨z, hz, hgz⟩
    exact hg₀ ⟨φ z, hmaps hz, hgz⟩)
  have hinv := (surjOn_image φ U).mapsTo_invFunOn
  refine ⟨f ∘ invFunOn φ U, hfd.comp (DifferentiableOn.invFunOn hφ hUo hφi) hinv, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa only [comp_apply, hφi.leftInvOn_invFunOn hz] using hfsq hz

end TauCeti
