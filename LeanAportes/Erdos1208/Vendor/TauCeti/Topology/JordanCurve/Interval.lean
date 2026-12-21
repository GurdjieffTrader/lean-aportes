/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.JordanCurve.Interval` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/JordanCurve/Interval.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Instances.AddCircle.LiftIco

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {C : Set X} {γ : ℝ → X} {a b : ℝ}

/-- **The trace of a simple closed curve is a Jordan curve.** If `γ` is continuous on `[a, b]`
with `a < b`, satisfies `γ a = γ b`, and is injective on `[a, b)`, then `γ '' [a, b]` is
homeomorphic to the circle. No regularity of `γ` beyond continuity is needed. -/
theorem isJordanCurve_image_Icc [T2Space X] (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) : IsJordanCurve (γ '' Icc a b) := by
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  have hb : a + (b - a) = b := add_sub_cancel a b
  have hf : γ a = γ (a + (b - a)) := by rwa [hb]
  set f := AddCircle.liftIco (b - a) a γ
  have hfc : Continuous f := AddCircle.liftIco_continuous hf (by rwa [hb])
  have hfi : Function.Injective f := AddCircle.injective_liftIco_iff.2 (by rwa [hb])
  have hrange : f '' univ = γ '' Icc a b := by
    rw [← AddCircle.coe_image_Icc_eq (p := b - a) a, image_image, hb]
    exact image_congr fun t ht ↦ AddCircle.liftIco_coe_apply_of_mem_Icc hf (by rwa [hb])
  have huniv : IsJordanCurve (univ : Set (AddCircle (b - a))) :=
    isJordanCurve_iff.mpr ⟨(Homeomorph.Set.univ _).trans
      (AddCircle.homeomorphCircle (sub_pos.2 hab).ne')⟩
  exact hrange ▸ huniv.image hfc.continuousOn hfi.injOn

end TauCeti
