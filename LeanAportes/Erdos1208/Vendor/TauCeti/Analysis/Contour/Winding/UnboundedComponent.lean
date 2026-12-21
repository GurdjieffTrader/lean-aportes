/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Winding.UnboundedComponent` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Winding/UnboundedComponent.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* N. Hungerbühler and M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Section 2.
 -/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.LocallyConstant
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Vanishing
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.FilledHull
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Bornology Complex MeasureTheory Set

open scoped Topology

namespace TauCeti.Contour

/-- A continuous curve with integrable derivative and integer indices has zero winding
number on every unbounded component of its trace complement. -/
theorem _root_.ContinuousOn.windingNumber_eq_zero_of_unbounded_component_of_integer
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (uIcc a b))
    (hderiv : IntervalIntegrable (deriv γ) volume a b)
    (hint : ∀ z, z ∉ γ '' uIcc a b → ∃ n : ℤ, windingNumber γ a b z = n)
    {z : ℂ} (hz : ¬IsBounded (connectedComponentIn ((γ '' uIcc a b)ᶜ) z)) :
    windingNumber γ a b z = 0 := by
  obtain ⟨K, hK, hKgood⟩ := Filter.mem_cocompact.mp
    (hγ.windingNumber_eventually_zero_cocompact_of_integer hderiv hint)
  have hnot : ¬connectedComponentIn ((γ '' uIcc a b)ᶜ) z ⊆ K :=
    fun hsubset ↦ hz (hK.isBounded.subset hsubset)
  obtain ⟨w, hw, hwK⟩ := Set.not_subset.mp hnot
  exact (hγ.windingNumber_eq_of_mem_connectedComponentIn_of_integer hderiv hint hw).symm.trans
    (hKgood hwK).2

/-- **The winding number vanishes on every unbounded component of the curve complement.**
For a closed curve with the usual off-curve regularity, if the connected component of `w` in
`ℂ \ γ '' [[a, b]]` is unbounded, then the winding number about `w` is zero. Unboundedness also
ensures that `w` lies outside the curve.

Indeed, far-field vanishing holds outside some compact set. An unbounded component cannot be
contained in that compact set, so it contains a far-field point with winding number zero; the
winding number is constant on the component. -/
theorem windingNumber_eq_zero_of_unbounded_component {γ : ℝ → ℂ} {a b : ℝ} {P : Set ℝ}
    (hclosed : γ a = γ b) (hP : P.Countable) (hγ_cont : ContinuousOn γ (uIcc a b))
    (hγ_diff : ∀ t ∈ Ioo (min a b) (max a b) \ P, DifferentiableAt ℝ γ t)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b)
    {w : ℂ} (hcomp : ¬IsBounded (connectedComponentIn ((γ '' uIcc a b)ᶜ) w)) :
    windingNumber γ a b w = 0 := by
  have hac := hγ_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hP
    (fun t ht ↦ (hγ_diff t ht).hasDerivAt) hderiv_int
  exact hγ_cont.windingNumber_eq_zero_of_unbounded_component_of_integer hderiv_int
    (fun _ hz ↦ hac.exists_int_windingNumber hclosed hz) hcomp

/-- **Piecewise-`C¹` form of vanishing on the unbounded component.** If the component of `w` in the
complement of a closed piecewise-`C¹` curve is unbounded, its winding number about `w` is zero. The
finite breakpoint set supplies all raw regularity hypotheses of
`windingNumber_eq_zero_of_unbounded_component`. -/
theorem _root_.TauCeti.IsPiecewiseC1On.windingNumber_eq_zero_of_unbounded_component
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    {w : ℂ} (hcomp : ¬IsBounded (connectedComponentIn ((γ '' uIcc a b)ᶜ) w)) :
    windingNumber γ a b w = 0 := by
  obtain ⟨P, hP, hγ_diff⟩ := hγ.exists_countable_differentiableAt
  exact TauCeti.Contour.windingNumber_eq_zero_of_unbounded_component hclosed hP
    hγ.continuousOn hγ_diff hγ.intervalIntegrable_deriv hcomp

/-- **A closed curve in a set without holes is null-homologous there.** If `filledHull U ⊆ U`,
that is, if every connected component of `ℂ \ U` is unbounded, then every closed piecewise-`C¹`
curve in `U` has winding number zero about every point outside `U`. For open `U`, the hypothesis
is the plane form of the connectedness of the complement of `U` in the Riemann sphere. -/
theorem _root_.TauCeti.IsPiecewiseC1On.isNullHomologous_of_filledHull_subset
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} (hγ : IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hγU : MapsTo γ (uIcc a b) U)
    (hU : filledHull U ⊆ U) : IsNullHomologous γ a b U := by
  rw [isNullHomologous_iff]
  intro w hw
  refine hγ.windingNumber_eq_zero_of_unbounded_component hclosed fun hbdd => hw (hU ?_)
  refine (mem_filledHull_iff (K := U)).2 (hbdd.subset (connectedComponentIn_mono w ?_))
  rintro _ hx ⟨t, ht, rfl⟩
  exact hx (hγU ht)

end TauCeti.Contour
