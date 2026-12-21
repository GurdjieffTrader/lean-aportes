/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.Sard.VanishingDerivative` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/Sard/VanishingDerivative.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. P. Morse, *The behavior of a function on its critical set*, Ann. of Math. 40 (1939),
  62–70.
* A. Norton, *A critical set with nonnull image has large Hausdorff dimension*, Trans. Amer. Math.
  Soc. 296 (1986), Sections 4 and 5, in their integer-regularity case.
* The coordinate reduction follows [KLS](https://github.com/human-ai-mathematics/kls-lean) at
  commit `65810c73f9dd7945fc646ab484cb19d673f5291d`,
  `formalization/FunctionalInequalities/Analysis/Sard/Sharp.lean`.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.Sard.Oscillation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.Sard.MorseVanishing.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.FDeriv.Equiv
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import LeanAportes.Erdos1208.Vendor.TauCeti.MeasureTheory.Measure.LocallyNull

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function MeasureTheory MeasureTheory.Measure Module Set

open scoped ContDiff Topology

namespace TauCeti

section Sard

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] (ν : Measure F) [IsAddHaarMeasure ν]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → F} {s : Set E} {k : ℕ}

/-- The vanishing-derivative locus of a globally `C^(k+1)` map out of a coordinate space has null
image when `m ≤ (k + 1) * d`. -/
private theorem addHaar_image_vanishingFDeriv_eq_zero_pi {m : ℕ} {u : (Fin m → ℝ) → F}
    (hu : ContDiff ℝ (k + 1) u) (hdim : m ≤ (k + 1) * finrank ℝ F) :
    ν (u '' {x | fderiv ℝ u x = 0}) = 0 := by
  obtain ⟨A₀, P, hA₀, hP, hcov, hmod⟩ :=
    exists_cover_of_fderiv_eq_zero {x : Fin m → ℝ | fderiv ℝ u x = 0} hu fun x hx ↦ hx
  refine measure_mono_null (image_mono hcov) ?_
  rw [image_union]
  refine measure_union_null ((hA₀.image u).measure_zero _) ?_
  rw [sUnion_eq_biUnion, image_iUnion₂]
  refine (measure_biUnion_null_iff hP).mpr fun S hS ↦ ?_
  exact addHaar_image_eq_zero_of_oscillation_pow ν (hmod S hS).1 (by simpa using hdim)
    (hmod S hS).2

/-- **Sard's theorem on the locus where the derivative vanishes.** Let `f` be a map between
finite-dimensional real normed spaces with nontrivial target, and let `s` be a set at each point
of which `f` is `C^n` and its Fréchet derivative vanishes. If `k ≤ n` and
`finrank ℝ E ≤ k * finrank ℝ F`, then `f '' s` has additive Haar measure zero. The set `s` need
not be open or measurable. -/
theorem addHaar_image_eq_zero_of_fderiv_eq_zero {n : ℕ∞ω} (hf : ∀ x ∈ s, ContDiffAt ℝ n f x)
    (hk : (k : ℕ∞ω) ≤ n) (hdim : finrank ℝ E ≤ k * finrank ℝ F)
    (hs : ∀ x ∈ s, fderiv ℝ f x = 0) : ν (f '' s) = 0 := by
  replace hf : ∀ x ∈ s, ContDiffAt ℝ k f x := fun x hx ↦ (hf x hx).of_le hk
  clear hk
  rcases k with _ | k
  · have : Subsingleton E := Module.finrank_zero_iff.mp (by simpa using hdim)
    exact (Set.Subsingleton.image (fun x _ y _ ↦ Subsingleton.elim x y) f).measure_zero ν
  refine measure_image_null_of_locally_null (HereditarilyLindelofSpace.isLindelof _)
    fun x hx ↦ ?_
  -- Near `x`, replace `f` by a globally `C^(k+1)` map with the same values and derivatives.
  obtain ⟨g, hg, -, hgf⟩ := (hf x hx).exists_contDiff_eventuallyEq_of_finiteDimensional _
  obtain ⟨U, hU, hUopen, hxU⟩ := _root_.mem_nhds_iff.1 (hgf.and (hgf.fderiv (𝕜 := ℝ)))
  refine ⟨s ∩ U, inter_mem_nhdsWithin s (hUopen.mem_nhds hxU), ?_⟩
  let e : (Fin (finrank ℝ E) → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hnull : ν (g '' {y | fderiv ℝ g y = 0}) = 0 := by
    rw [e.image_vanishingFDeriv_comp g]
    exact addHaar_image_vanishingFDeriv_eq_zero_pi ν (hg.comp e.contDiff) hdim
  refine measure_mono_null ?_ hnull
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, (hU hy.2).2.trans (hs y hy.1), (hU hy.2).1⟩

section OneDimensional

variable (hF : finrank ℝ F = 1)

include hF

end OneDimensional

end Sard

end TauCeti

end
