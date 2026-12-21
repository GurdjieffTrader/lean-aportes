/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.PlaneSeparation.RiemannSphere` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/PlaneSeparation/RiemannSphere.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. Hatcher, *Algebraic Topology*, Section 2.B, Corollary 2B.2.
 -/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.JordanBrouwer

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set Topology
open scoped OnePoint

/-- **The Jordan curve theorem on the Riemann sphere.** The complement of a Jordan curve in
`OnePoint ℂ` has exactly two path components. -/
theorem IsJordanCurve.natCard_zerothHomotopy_compl_eq_two_onePoint {J : Set (OnePoint ℂ)}
    (hJ : IsJordanCurve J) : Nat.card (ZerothHomotopy ↥Jᶜ) = 2 := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hJ
  -- stereographic projection carries `J` to an embedded circle of the sphere
  let Φ : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let φ := sphereCircleHomeomorph (0 : ℂ) one_pos
  have hrange : (range (Φ ∘ jordanParam e ∘ φ))ᶜ = Φ '' Jᶜ := by
    rw [range_comp, range_comp, φ.range_coe, image_univ, range_jordanParam, Φ.image_compl]
  let f : ↥Jᶜ ≃ₜ ↥(range (Φ ∘ jordanParam e ∘ φ))ᶜ :=
    (Φ.image Jᶜ).trans (Homeomorph.setCongr hrange.symm)
  rw [← natCard_zerothHomotopy_sphere_compl_range_eq_two (h := Φ ∘ jordanParam e ∘ φ) (by simp)
    (Φ.continuous.comp ((continuous_jordanParam e).comp φ.continuous))
    (Φ.injective.comp ((jordanParam_injective e).comp φ.injective))]
  -- the homeomorphism `f` and its inverse carry paths to paths
  exact Nat.card_congr
    { toFun := ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f) fun _ _ p =>
        ZerothHomotopy.sound (p.map f.continuous)
      invFun := ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f.symm) fun _ _ p =>
        ZerothHomotopy.sound (p.map f.symm.continuous)
      left_inv := fun c => by induction c with | mk x => simp
      right_inv := fun c => by induction c with | mk x => simp }

end TauCeti
