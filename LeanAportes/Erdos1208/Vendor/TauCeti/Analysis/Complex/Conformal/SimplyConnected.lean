/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.SimplyConnected` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/SimplyConnected.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Mathlib PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505), the preceding
  human-curated Riemann-mapping development and its local analytic prerequisites.

* W. Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 13.11.
* L. Ahlfors, *Complex Analysis*, Ch. 4, §4.2.
 -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.SquareRoots
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.FilledHull
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Primitive
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.PlaneSeparation.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ConnectedComponents
import Mathlib.Analysis.Complex.BranchLogRoot

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Set

variable {U : Set ℂ}

/-- **An open set without holes has holomorphic square roots.** If every connected component of
the complement of the open set `U` is unbounded, every nowhere-zero holomorphic function on `U` is
the square of a holomorphic function: this is the case `n = 2` of
`TauCeti.Contour.exists_differentiableOn_pow_eq_of_filledHull_subset`. -/
theorem hasHolomorphicSquareRoots_of_filledHull_subset (hUo : IsOpen U)
    (hUf : filledHull U ⊆ U) : HasHolomorphicSquareRoots U :=
  ⟨fun _ hg hg₀ =>
    Contour.exists_differentiableOn_pow_eq_of_filledHull_subset hUo hUf hg hg₀ two_ne_zero⟩

/-- **A plane domain without holes is simply connected.** If `U ⊆ ℂ` is open and connected and
every connected component of `ℂ \ U` is unbounded, then `U` is simply connected. -/
theorem isSimplyConnected_of_filledHull_subset (hUo : IsOpen U) (hUc : IsConnected U)
    (hUf : filledHull U ⊆ U) : IsSimplyConnected U :=
  (hasHolomorphicSquareRoots_of_filledHull_subset hUo hUf).isSimplyConnected hUo hUc

/-- **A plane domain with connected frontier is simply connected**, provided its complement is
unbounded. Such a domain has no holes (`TauCeti.filledHull_eq_self_of_isPreconnected_frontier`).
This covers every bounded domain whose frontier is a Jordan curve, and also unbounded domains such
as a half-plane. -/
theorem isSimplyConnected_of_isPreconnected_frontier (hUo : IsOpen U) (hUc : IsConnected U)
    (hf : IsPreconnected (frontier U)) (hu : ¬ IsBounded Uᶜ) : IsSimplyConnected U :=
  isSimplyConnected_of_filledHull_subset hUo hUc
    (filledHull_eq_self_of_isPreconnected_frontier hUo hf hu).le

end TauCeti
