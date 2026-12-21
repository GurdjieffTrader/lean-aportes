/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Biholomorph` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Biholomorph.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Inverse.Function

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace DifferentiableOn

open Complex Set

variable {U : Set ℂ} {f : ℂ → ℂ}

/-- Package an injective holomorphic map on an open set as an open partial homeomorphism onto its
image.

On the image, `Function.invFunOn f U` selects the unique preimage in `U`; no injectivity of `f`
outside `U` is required. -/
noncomputable def toOpenPartialHomeomorph
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) :
    OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hf.continuousOn
    (TauCeti.isOpenEmbedding_domRestrict_of_differentiableOn_of_injOn hU hf hinj).isOpenMap hU

/-- The source of the partial homeomorphism associated to an injective holomorphic map is its
given domain. -/
@[simp]
theorem toOpenPartialHomeomorph_source
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) :
    (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).source = U :=
  (rfl)

/-- The target of the partial homeomorphism associated to an injective holomorphic map is its
image. -/
@[simp]
theorem toOpenPartialHomeomorph_target
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) :
    (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).target = f '' U :=
  (rfl)

/-- The partial homeomorphism associated to an injective holomorphic map applies as the original
map. -/
@[simp]
theorem toOpenPartialHomeomorph_apply
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) (z : ℂ) :
    DifferentiableOn.toOpenPartialHomeomorph hf hU hinj z = f z :=
  (rfl)

/-- The underlying function of the partial homeomorphism associated to an injective holomorphic
map is the original map. -/
@[simp]
theorem toOpenPartialHomeomorph_coe
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) :
    (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj : ℂ → ℂ) = f :=
  funext (DifferentiableOn.toOpenPartialHomeomorph_apply hf hU hinj)

/-- The inverse of the partial homeomorphism associated to an injective holomorphic map is
`Function.invFunOn` for the specified domain. -/
@[simp]
theorem toOpenPartialHomeomorph_symm_apply
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) (w : ℂ) :
    (DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).symm w =
      Function.invFunOn f U w :=
  (rfl)

/-- The underlying inverse function of the partial homeomorphism associated to an injective
holomorphic map is `Function.invFunOn` for the specified domain. -/
@[simp]
theorem toOpenPartialHomeomorph_coe_symm
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) :
    ((DifferentiableOn.toOpenPartialHomeomorph hf hU hinj).symm : ℂ → ℂ) =
      Function.invFunOn f U :=
  funext (DifferentiableOn.toOpenPartialHomeomorph_symm_apply hf hU hinj)

/-- Package a holomorphic bijection from an open set `U` onto a set `V` as a homeomorphism between
the corresponding subtypes.

This is the subtype equivalence carried by
`DifferentiableOn.toOpenPartialHomeomorph`, with its target identified using the supplied
`BijOn` hypothesis. -/
noncomputable def toHomeomorphOfBijOn {V : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hbij : BijOn f U V) : U ≃ₜ V :=
  (DifferentiableOn.toOpenPartialHomeomorph hf hU hbij.injOn)
    |>.homeomorphOfImageSubsetSource
      (by
        rw [DifferentiableOn.toOpenPartialHomeomorph_source hf hU hbij.injOn])
      (by
        simpa only [DifferentiableOn.toOpenPartialHomeomorph_apply hf hU hbij.injOn]
          using hbij.image_eq)

end DifferentiableOn
