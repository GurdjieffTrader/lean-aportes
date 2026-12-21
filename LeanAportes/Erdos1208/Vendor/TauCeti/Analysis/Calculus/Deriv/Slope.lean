/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.Deriv.Slope` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/Deriv/Slope.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.AffineSpace.Ordered

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Filter Set Topology

/-- If `f : ℝ → ℝ` has positive right derivative at `a`, then `f a < f x` for every `x > a`
close to `a`. -/
theorem HasDerivWithinAt.eventually_nhdsGT_lt_of_pos {f : ℝ → ℝ} {f' a : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi a) a) (hf' : 0 < f') : ∀ᶠ x in 𝓝[>] a, f a < f x := by
  filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf).eventually
    (lt_mem_nhds hf'), self_mem_nhdsWithin] with x hx hax
  exact (slope_pos_iff hax).mp hx

/-- If `f : ℝ → ℝ` has positive left derivative at `a`, then `f x < f a` for every `x < a`
close to `a`. -/
theorem HasDerivWithinAt.eventually_nhdsLT_lt_of_pos {f : ℝ → ℝ} {f' a : ℝ}
    (hf : HasDerivWithinAt f f' (Iio a) a) (hf' : 0 < f') : ∀ᶠ x in 𝓝[<] a, f x < f a := by
  filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hf).eventually
    (lt_mem_nhds hf'), self_mem_nhdsWithin] with x hx hxa
  exact (slope_pos_iff_gt hxa).mp hx

namespace TauCeti

end TauCeti
