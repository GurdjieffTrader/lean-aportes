/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Jordan.Domain` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Jordan/Domain.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
 -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.FilledHull
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.UniformlyLocallyConnected
import Mathlib.Analysis.Normed.Module.Connected
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Biholomorph
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.SimplyConnected
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.PlaneSeparation.Inside
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Field.Inversion

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set Topology

variable {U : Set ℂ} {f F : ℂ → ℂ} {c : ℂ} {r : ℝ}

/-- A **Jordan domain**: a bounded domain of `ℂ` bounded by a Jordan curve.

Boundedness is part of the definition: the two complementary domains of a Jordan curve in the
sphere have the same boundary, and it is the bounded one — the *interior* of the curve — that the
Carathéodory correspondence compares to the unit disc. -/
structure IsJordanDomain (U : Set ℂ) : Prop where
  /-- A Jordan domain is open. -/
  isOpen : IsOpen U
  /-- A Jordan domain is connected, in particular nonempty. -/
  isConnected : IsConnected U
  /-- A Jordan domain is bounded. -/
  isBounded : Bornology.IsBounded U
  /-- The frontier of a Jordan domain is a Jordan curve. -/
  isJordanCurve_frontier : IsJordanCurve (frontier U)

/-- **The inside of a Jordan curve is a Jordan domain.** For a Jordan curve `C ⊆ ℂ`, its filled
hull minus `C`, the bounded complementary component, is a Jordan domain with frontier `C`. -/
theorem IsJordanCurve.isJordanDomain_filledHull_sdiff {C : Set ℂ} (hC : IsJordanCurve C) :
    IsJordanDomain (filledHull C \ C) where
  isOpen := hC.isClosed.isOpen_filledHull_sdiff
  isConnected := hC.isConnected_filledHull_sdiff
  isBounded := (isBounded_filledHull.mpr hC.isCompact.isBounded).subset sdiff_subset
  isJordanCurve_frontier := hC.frontier_filledHull_sdiff.symm ▸ hC

/-- **The inverted outside of a Jordan curve is a Jordan domain.** Inverting the outside
`(filledHull C)ᶜ` of a Jordan curve `C ⊆ ℂ` about a point `p` of its inside and adding `0`, the
image of infinity, gives a bounded domain whose frontier, the image of `C`
(`TauCeti.IsJordanCurve.frontier_insert_zero_image_inv_sub_compl_filledHull`), is a Jordan
curve. -/
theorem IsJordanCurve.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull {C : Set ℂ}
    (hC : IsJordanCurve C) {p : ℂ} (hp : p ∈ filledHull C \ C) :
    IsJordanDomain (insert 0 ((fun z : ℂ => (z - p)⁻¹) '' (filledHull C)ᶜ)) := by
  have hpU := hC.notMem_closure_compl_filledHull hp
  have hUc : Bornology.IsBounded (filledHull C)ᶜᶜ := by
    rw [compl_compl]
    exact isBounded_filledHull.mpr hC.isCompact.isBounded
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hUb : ¬Bornology.IsBounded (filledHull C)ᶜ := fun h =>
    NormedSpace.unbounded_univ ℝ ℂ (by simpa using h.union hUc)
  refine ⟨isOpen_insert_zero_image_inv_sub hC.isClosed.isClosed_filledHull.isOpen_compl hUc,
    ?_, (isBounded_image_inv_sub hpU).insert 0, ?_⟩
  · -- the inverted outside is connected, and `0`, the image of infinity, lies in its closure
    have hcont : ContinuousOn (fun z : ℂ => (z - p)⁻¹) (filledHull C)ᶜ :=
      ContinuousOn.inv₀ (by fun_prop) fun z hz =>
        sub_ne_zero.mpr fun h => hpU (h ▸ subset_closure hz)
    refine ((isConnected_compl_filledHull hrank hC.isCompact.isBounded).image _
      hcont).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    rw [closure_image_inv_sub hUb]
    exact mem_insert _ _
  · rw [hC.frontier_insert_zero_image_inv_sub_compl_filledHull hp]
    exact hC.image
      (ContinuousOn.inv₀ (by fun_prop) fun z hz => sub_ne_zero.mpr fun h => hp.2 (h ▸ hz))
      (inv_injective.comp (sub_left_injective (b := p))).injOn

/-- **A Jordan domain is simply connected.** Its frontier is a Jordan curve, hence connected, and
its complement is unbounded because the domain is bounded, so it has no holes
(`TauCeti.isSimplyConnected_of_isPreconnected_frontier`). Together with
`TauCeti.IsJordanDomain.ne_univ`, this says that a Jordan domain satisfies the hypotheses of the
Riemann mapping theorem. -/
theorem IsJordanDomain.isSimplyConnected (h : IsJordanDomain U) : IsSimplyConnected U :=
  isSimplyConnected_of_isPreconnected_frontier h.isOpen h.isConnected
    h.isJordanCurve_frontier.isConnected.isPreconnected fun hc =>
      NormedSpace.unbounded_univ ℝ ℂ (by simpa using h.isBounded.union hc)

end TauCeti
