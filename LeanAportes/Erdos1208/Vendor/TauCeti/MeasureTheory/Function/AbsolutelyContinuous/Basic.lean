/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/MeasureTheory/Function/AbsolutelyContinuous/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.MetricSpace.Kuratowski

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- An absolutely continuous curve in a pseudometric space is continuous on its interval. This
generalizes `AbsolutelyContinuousOnInterval.continuousOn` from seminormed groups to pseudometric
spaces. -/
theorem continuousOn' (hγ : AbsolutelyContinuousOnInterval γ a b) : ContinuousOn γ (uIcc a b) :=
  have he := TauCeti.isometry_kuratowskiEmbedding (γ a)
  he.isUniformInducing.isInducing.continuousOn_iff.2
    (he.lipschitzWith.comp_absolutelyContinuousOnInterval hγ).continuousOn

end AbsolutelyContinuousOnInterval
