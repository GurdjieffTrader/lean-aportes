/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Normed.Module.Normalize` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Normed/Module/Normalize.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Module.Normalize

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open Filter Metric NormedSpace Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` tends to a nonzero vector `x`, then the normalization of `f` tends to the normalization
of `x`. -/
theorem _root_.Filter.Tendsto.normalize {α : Type*} {l : Filter α} {f : α → E} {x : E}
    (hf : Tendsto f l (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun a => NormedSpace.normalize (f a)) l (𝓝 (NormedSpace.normalize x)) := by
  simp only [NormedSpace.normalize]
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul hf

/-- Radial projection sends a continuous nowhere-zero map into a real normed space continuously
to its unit sphere. -/
noncomputable def normalizeToSphere {Y : Type*} [TopologicalSpace Y] (f : Y → E)
    (hf : Continuous f) (h0 : ∀ y, f y ≠ 0) : C(Y, sphere (0 : E) 1) where
  toFun y := ⟨normalize (f y), mem_sphere_zero_iff_norm.mpr (norm_normalize (h0 y))⟩
  continuous_toFun :=
    (continuous_iff_continuousAt.2 fun y => (hf.tendsto y).normalize (h0 y)).subtype_mk _

/-- The underlying vector of `normalizeToSphere f hf h0 y` is the normalization of `f y`. -/
@[simp]
theorem coe_normalizeToSphere_apply {Y : Type*} [TopologicalSpace Y] (f : Y → E)
    (hf : Continuous f) (h0 : ∀ y, f y ≠ 0) (y : Y) :
    ((normalizeToSphere f hf h0 y : sphere (0 : E) 1) : E) = normalize (f y) :=
  (rfl)

section Direction

variable (e : sphere (0 : E) 1) {x : E}

end Direction

end TauCeti

end
