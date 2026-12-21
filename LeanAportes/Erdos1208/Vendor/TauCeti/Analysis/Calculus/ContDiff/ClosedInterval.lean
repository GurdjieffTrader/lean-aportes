/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.ContDiff.ClosedInterval` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/ContDiff/ClosedInterval.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.ProjIcc

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set Filter Topology
open scoped ContDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {f g : ℝ → F}

end TauCeti

/-- The derivative of a function that is `C¹` on a closed interval has bounded image on that
interval. At the two endpoints `deriv f` may differ from the one-sided derivative, but these
contribute only two values. -/
theorem ContDiffOn.isBounded_image_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f (Icc a b)) (hn : 1 ≤ n) :
    Bornology.IsBounded (deriv f '' Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  swap
  · exact ((subsingleton_Icc_of_ge hba).image _).finite.isBounded
  have hdw : Bornology.IsBounded (derivWithin f (Icc a b) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) hn)).isBounded
  refine (hdw.union (Set.toFinite {deriv f a, deriv f b}).isBounded).subset ?_
  rintro y ⟨t, ht, rfl⟩
  rcases eq_or_ne t a with rfl | hta
  · simp
  rcases eq_or_ne t b with rfl | htb
  · simp
  exact Or.inl ⟨t, ht, derivWithin_of_mem_nhds (Icc_mem_nhds (ht.1.lt_of_ne' hta)
    (ht.2.lt_of_ne htb))⟩
