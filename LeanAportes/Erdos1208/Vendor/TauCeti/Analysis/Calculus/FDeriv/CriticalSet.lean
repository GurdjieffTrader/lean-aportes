/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.FDeriv.CriticalSet` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/FDeriv/CriticalSet.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Operator.Surjective

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set

namespace IsCompact

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The image of the critical points of `f` lying in a compact set `K` on which `f` and `Df` are
continuous is compact, since the critical points form a closed set. -/
theorem image_inter_setOf_not_surjective_fderiv {f : E → F} {K : Set E}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hf' : ContinuousOn (fderiv 𝕜 f) K) :
    IsCompact (f '' ({x | ¬ Surjective (fderiv 𝕜 f x)} ∩ K)) := by
  have hCK : IsCompact ({x | ¬ Surjective (fderiv 𝕜 f x)} ∩ K) := by
    refine hK.of_isClosed_subset ?_ inter_subset_right
    have hclosed : IsClosed (K ∩ (fderiv 𝕜 f) ⁻¹' {A : E →L[𝕜] F | Surjective A}ᶜ) :=
      hf'.preimage_isClosed_of_isClosed hK.isClosed
        TauCeti.isOpen_setOf_surjective.isClosed_compl
    rwa [inter_comm] at hclosed
  exact hCK.image_of_continuousOn (hf.mono inter_subset_right)

end IsCompact
