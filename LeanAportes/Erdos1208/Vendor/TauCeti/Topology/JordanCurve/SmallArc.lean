/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.JordanCurve.SmallArc` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/JordanCurve/SmallArc.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
 -/
module

import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Arc
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Metric
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Separation
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set Topology

open scoped Real

variable {X : Type*} [PseudoMetricSpace X] {C : Set X} {ε : ℝ}

/-- **A Jordan curve has, near any of its points, a compact preconnected arc
missing that point whose complement lies in a given ball around it.**  The
compact arc `S` is the image of a closed circle arc under the Jordan
parametrization, chosen small enough that its complement `C \ S` — the open
window through `a` — stays inside `ball a r`. For a point `a` off the curve, `S = C` works. -/
theorem IsJordanCurve.exists_isCompact_isPreconnected_notMem_sdiff_subset_ball
    (hJ : IsJordanCurve C) {a : X} {r : ℝ} (hr : 0 < r) :
    ∃ S ⊆ C, IsCompact S ∧ IsPreconnected S ∧ a ∉ S ∧ C \ S ⊆ ball a r := by
  by_cases ha : a ∈ C
  swap
  · exact ⟨C, subset_rfl, hJ.isCompact, hJ.isConnected.isPreconnected, ha, by simp⟩
  obtain ⟨e⟩ := isJordanCurve_iff.mp hJ
  set g : Circle → X := jordanParam e
  have hginj : Function.Injective g := jordanParam_injective e
  have hgrange : range g = C := range_jordanParam e
  have hgc : Continuous g := continuous_jordanParam e
  obtain ⟨u₀, hu₀⟩ : a ∈ range g := by rw [hgrange]; exact ha
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective u₀
  have hga : g (Circle.exp θ₀) = a := by rw [hθ₀, hu₀]
  have hcont : ContinuousAt (fun θ : ℝ => g (Circle.exp θ)) θ₀ :=
    (hgc.comp Circle.exp.continuous).continuousAt
  obtain ⟨η₀, hη₀, hη⟩ := Metric.continuousAt_iff.mp hcont r hr
  set η : ℝ := min η₀ (π / 2)
  have hηpos : 0 < η := lt_min hη₀ (by positivity)
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  set K : Set Circle := Circle.exp '' Icc (θ₀ + η) (θ₀ - η + 2 * π)
  set S : Set X := g '' K
  have hSC : S ⊆ C := by rw [← hgrange]; exact image_subset_range _ _
  have hScompact : IsCompact S :=
    (isCompact_Icc.image Circle.exp.continuous).image hgc
  have hSpre : IsPreconnected S :=
    (isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn).image _ hgc.continuousOn
  refine ⟨S, hSC, hScompact, hSpre, ?_, ?_⟩
  · rintro ⟨u, huK, hu⟩
    have : u = Circle.exp θ₀ := hginj (hu.trans hga.symm)
    subst this
    obtain ⟨θ, hθ, hθeq⟩ := huK
    have hnot : Circle.exp θ₀ ∈ (Circle.exp '' Icc (θ₀ + η) (θ₀ - η + 2 * π))ᶜ := by
      rw [compl_circleExp_image_Icc]
      refine ⟨θ₀ + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hnot ⟨θ, hθ, hθeq⟩
  · rintro z ⟨hzC, hzS⟩
    rw [← hgrange] at hzC
    obtain ⟨u, rfl⟩ := hzC
    have huK : u ∉ K := fun h => hzS ⟨u, h, rfl⟩
    have hu : u ∈ Circle.exp '' Ioo (θ₀ - η + 2 * π) (θ₀ + η + 2 * π) := by
      have huK' : u ∈ (Circle.exp '' Icc (θ₀ + η) (θ₀ - η + 2 * π))ᶜ := huK
      rwa [compl_circleExp_image_Icc] at huK'
    obtain ⟨θ, hθ, rfl⟩ := hu
    have hshift : Circle.exp θ = Circle.exp (θ - 2 * π) := by
      have hθ2 : θ = (θ - 2 * π) + 2 * π := by ring
      conv_lhs => rw [hθ2]
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [hshift, mem_ball, ← hga]
    apply hη
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]

end TauCeti
