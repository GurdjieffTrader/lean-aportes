/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.InverseFunctionTheorem` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/InverseFunctionTheorem.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix A.3.
 -/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

section Approximation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a set on which `f` approximates the continuous linear map `L` with constant `c`, every
Fréchet derivative of `f` at an interior point is within `c` of `L` in operator norm. -/
theorem ApproximatesLinearOn.norm_sub_le_of_hasFDerivAt {f : E → F} {L A : E →L[𝕜] F} {s : Set E}
    {c : ℝ≥0} (hf : ApproximatesLinearOn f L s c) {x : E} (hs : s ∈ 𝓝 x)
    (hA : HasFDerivAt f A x) : ‖A - L‖ ≤ c := by
  exact (hA.sub L.hasFDerivAt).le_of_lipschitzOn hs hf.lipschitzOnWith

namespace HasStrictFDerivAt

variable [CompleteSpace E] {f : E → F} {L : E ≃L[𝕜] F} {a : E}

/-- On the source of the homeomorphism built by the inverse function theorem, `f` approximates its
derivative at the base point with the constant `‖L⁻¹‖⁻¹ / 2` that the construction chose. -/
theorem approximatesLinearOn_toOpenPartialHomeomorph_source
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) :
    ApproximatesLinearOn f (L : E →L[𝕜] F) (hf.toOpenPartialHomeomorph f).source
      (‖(L.symm : F →L[𝕜] E)‖₊⁻¹ / 2) := by
  have h := (Classical.choose_spec hf.approximates_deriv_on_open_nhds).2.2
  convert h using 1
  exact ApproximatesLinearOn.toOpenPartialHomeomorph_source ..

/-- **The derivative of `f` is invertible throughout the inverse-function neighbourhood.**
Invertibility of the derivative is assumed at the base point only, but it propagates to every
point of the source of `HasStrictFDerivAt.toOpenPartialHomeomorph`. -/
theorem isInvertible_of_mem_toOpenPartialHomeomorph_source
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) {x : E}
    (hx : x ∈ (hf.toOpenPartialHomeomorph f).source) {A : E →L[𝕜] F} (hA : HasFDerivAt f A x) :
    A.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_norm_sub_le_half L ?_
  have hbound := hf.approximatesLinearOn_toOpenPartialHomeomorph_source.norm_sub_le_of_hasFDerivAt
    ((hf.toOpenPartialHomeomorph f).open_source.mem_nhds hx) hA
  rwa [← NNReal.coe_le_coe, coe_nnNorm]

/-- **The local inverse of the inverse function theorem is `C^n` at every point of its target.**
The original inverse-function hypotheses provide an invertible derivative only at the base point.
Here we prove the missing invertibility throughout the constructed source, then apply Mathlib's
`OpenPartialHomeomorph.contDiffAt_symm` pointwise on the target. -/
theorem contDiffAt_toOpenPartialHomeomorph_symm {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) {y : F}
    (hy : y ∈ (hf.toOpenPartialHomeomorph f).target)
    (hcont : ContDiffAt 𝕜 n f ((hf.toOpenPartialHomeomorph f).symm y)) :
    ContDiffAt 𝕜 n (hf.toOpenPartialHomeomorph f).symm y := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffAt_zero.2 ⟨_, (hf.toOpenPartialHomeomorph f).open_target.mem_nhds hy,
      (hf.toOpenPartialHomeomorph f).continuousOn_symm⟩
  set x := (hf.toOpenPartialHomeomorph f).symm y with _
  have hxs : x ∈ (hf.toOpenPartialHomeomorph f).source :=
    (hf.toOpenPartialHomeomorph f).map_target hy
  have hA : HasFDerivAt f (fderiv 𝕜 f x) x := (hcont.differentiableAt hn).hasFDerivAt
  obtain ⟨A, hA'⟩ := hf.isInvertible_of_mem_toOpenPartialHomeomorph_source hxs hA
  refine (hf.toOpenPartialHomeomorph f).contDiffAt_symm (f₀' := A) hy ?_ ?_
  · simpa [hA'] using hA
  · simpa using hcont

end HasStrictFDerivAt

end Approximation

section ContDiffInverse

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end ContDiffInverse

namespace TauCeti

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {n : WithTop ℕ∞} {g : E → F} {s : Set E} {a : E}

end TauCeti

end

end
