/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.PlaneSeparation.Inside` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/PlaneSeparation/Inside.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. Hatcher, *Algebraic Topology*, Section 2.B, Corollary 2B.2.
* J. R. Munkres, *Topology*, §61–63.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.PlaneSeparation.RiemannSphere
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Field.Inversion
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ConnectedComponents
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Compactification.OnePoint.FilledHull
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Frontier

set_option autoImplicit true
set_option relaxedAutoImplicit true

-- Supplies the locally convex, hence locally connected, instance on the complex plane.

public section

namespace TauCeti

open Bornology Set
open scoped OnePoint

/-- **A Jordan curve has only one bounded complementary component.** Two points of the inside
`filledHull C \ C` of a Jordan curve `C ⊆ ℂ` lie in the same component of `Cᶜ`. -/
theorem IsJordanCurve.mem_connectedComponentIn_of_mem_filledHull_sdiff {C : Set ℂ}
    (hC : IsJordanCurve C) {x y : ℂ} (hx : x ∈ filledHull C \ C) (hy : y ∈ filledHull C \ C) :
    y ∈ connectedComponentIn Cᶜ x := by
  by_contra hxy
  set J : Set (OnePoint ℂ) := (↑) '' C
  have hJ : IsJordanCurve J :=
    hC.image OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn
  have hmem (z : ℂ) (hz : z ∉ C) : (z : OnePoint ℂ) ∈ Jᶜ :=
    fun ⟨w, hw, hwz⟩ => hz (OnePoint.coe_injective hwz ▸ hw)
  have hinf : ∞ ∈ Jᶜ := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  -- A point outside the image of the component of `z` is in another path component of `Jᶜ`.
  have hsep (z : ℂ) (hz : z ∈ filledHull C \ C) (w : OnePoint ℂ) (hw : w ∈ Jᶜ)
      (hwz : w ∉ ((↑) : ℂ → OnePoint ℂ) '' connectedComponentIn Cᶜ z) :
      ZerothHomotopy.mk (⟨w, hw⟩ : ↥Jᶜ) ≠ ZerothHomotopy.mk ⟨z, hmem z hz.2⟩ := fun heq => by
    have hj : ⟨w, hw⟩ ∈ pathComponent (⟨z, hmem z hz.2⟩ : ↥Jᶜ) := by
      rw [← ZerothHomotopy.preimage_singleton_eq_pathComponent, mem_preimage, heq,
        mem_singleton_iff]
    exact not_joinedIn_compl_image_coe hC.isClosed hz hwz ((joinedIn_iff_joined _ _).mpr hj)
  have hinfD (z : ℂ) : ∞ ∉ ((↑) : ℂ → OnePoint ℂ) '' connectedComponentIn Cᶜ z :=
    fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  -- The images of `x` and `y` lie in the unique path component other than that of `∞`.
  obtain ⟨c, -, hc⟩ := (Nat.card_eq_two_iff' (ZerothHomotopy.mk (⟨∞, hinf⟩ : ↥Jᶜ))).mp
    hJ.natCard_zerothHomotopy_compl_eq_two_onePoint
  refine hsep x hx y (hmem y hy.2) (fun ⟨w, hw, hwy⟩ => hxy (OnePoint.coe_injective hwy ▸ hw)) ?_
  rw [hc _ (hsep x hx ∞ hinf (hinfD x)).symm, hc _ (hsep y hy ∞ hinf (hinfD y)).symm]

/-- **The inside of a Jordan curve is a single complementary component.** For a Jordan curve
`C ⊆ ℂ` and any point `x` of its inside, `filledHull C \ C` is the component of `Cᶜ` containing
`x`. -/
theorem IsJordanCurve.filledHull_sdiff_eq_connectedComponentIn {C : Set ℂ} (hC : IsJordanCurve C)
    {x : ℂ} (hx : x ∈ filledHull C \ C) : filledHull C \ C = connectedComponentIn Cᶜ x := by
  refine Subset.antisymm (fun y hy => hC.mem_connectedComponentIn_of_mem_filledHull_sdiff hx hy)
    fun y hy => ⟨(mem_filledHull_iff_of_mem_connectedComponentIn hy).mpr hx.1,
      connectedComponentIn_subset _ _ hy⟩

/-- **The inside of a Jordan curve is connected.** -/
theorem IsJordanCurve.isConnected_filledHull_sdiff {C : Set ℂ} (hC : IsJordanCurve C) :
    IsConnected (filledHull C \ C) := by
  obtain ⟨x, hx⟩ := hC.nonempty_filledHull_sdiff
  rw [hC.filledHull_sdiff_eq_connectedComponentIn hx]
  exact isConnected_connectedComponentIn_iff.mpr hx.2

/-- **A Jordan curve bounds its inside.** The frontier of the inside `filledHull C \ C` of a Jordan
curve `C ⊆ ℂ` is `C`. -/
theorem IsJordanCurve.frontier_filledHull_sdiff {C : Set ℂ} (hC : IsJordanCurve C) :
    frontier (filledHull C \ C) = C := by
  obtain ⟨x, hx⟩ := hC.nonempty_filledHull_sdiff
  rw [hC.filledHull_sdiff_eq_connectedComponentIn hx]
  exact hC.frontier_connectedComponentIn hx.2

/-- **A Jordan curve bounds its filled hull.** The frontier of `filledHull C` for a Jordan curve
`C ⊆ ℂ` is `C`; equivalently (`frontier_compl`) the curve is the frontier of its outside
`(filledHull C)ᶜ`. -/
@[simp]
theorem IsJordanCurve.frontier_filledHull {C : Set ℂ} (hC : IsJordanCurve C) :
    frontier (filledHull C) = C := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  obtain ⟨x, hx⟩ := nonempty_compl_filledHull hC.isCompact.isBounded
  rw [← frontier_compl, compl_filledHull_eq_connectedComponentIn hrank hC.isCompact.isBounded hx]
  exact hC.frontier_connectedComponentIn fun h => hx (subset_filledHull h)

/-- The interior of the filled hull of a Jordan curve `C ⊆ ℂ` is its inside `filledHull C \ C`. -/
@[simp]
theorem IsJordanCurve.interior_filledHull {C : Set ℂ} (hC : IsJordanCurve C) :
    interior (filledHull C) = filledHull C \ C := by
  rw [← self_sdiff_frontier, hC.frontier_filledHull]

/-- The closure of the inside `filledHull C \ C` of a Jordan curve `C ⊆ ℂ` is its filled hull. -/
@[simp]
theorem IsJordanCurve.closure_filledHull_sdiff {C : Set ℂ} (hC : IsJordanCurve C) :
    closure (filledHull C \ C) = filledHull C := by
  rw [closure_eq_self_union_frontier, hC.frontier_filledHull_sdiff, sdiff_union_self,
    union_eq_left.mpr subset_filledHull]

/-- The closure of the outside `(filledHull C)ᶜ` of a Jordan curve `C ⊆ ℂ` is the complement of its
inside. -/
theorem IsJordanCurve.closure_compl_filledHull {C : Set ℂ} (hC : IsJordanCurve C) :
    closure (filledHull C)ᶜ = (filledHull C \ C)ᶜ := by
  rw [closure_compl, hC.interior_filledHull]

/-- A point of the inside of a Jordan curve `C ⊆ ℂ` lies off the closure of its outside. -/
theorem IsJordanCurve.notMem_closure_compl_filledHull {C : Set ℂ} (hC : IsJordanCurve C) {p : ℂ}
    (hp : p ∈ filledHull C \ C) : p ∉ closure (filledHull C)ᶜ := by
  rw [hC.closure_compl_filledHull]
  exact not_not_intro hp

/-- **The inverted outside of a Jordan curve is bounded by the inverted curve.** Inverting the
outside `(filledHull C)ᶜ` of a Jordan curve `C ⊆ ℂ` about a point `p` of its inside and adding `0`,
the image of infinity, gives an open set whose frontier is the image of `C`. -/
theorem IsJordanCurve.frontier_insert_zero_image_inv_sub_compl_filledHull {C : Set ℂ}
    (hC : IsJordanCurve C) {p : ℂ} (hp : p ∈ filledHull C \ C) :
    frontier (insert 0 ((fun z : ℂ => (z - p)⁻¹) '' (filledHull C)ᶜ)) =
      (fun z : ℂ => (z - p)⁻¹) '' C := by
  have hUc : IsBounded (filledHull C)ᶜᶜ := by
    rw [compl_compl]
    exact isBounded_filledHull.mpr hC.isCompact.isBounded
  rw [frontier_insert_zero_image_inv_sub hC.isClosed.isClosed_filledHull.isOpen_compl
    (hC.notMem_closure_compl_filledHull hp) hUc, frontier_compl, hC.frontier_filledHull]

end TauCeti
