/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.ContDiff.Approximation` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/ContDiff/Approximation.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ContinuousMap

/-- Mathlib's `n`-th Bernstein approximation of `f`, read as a polynomial function on all of `ℝ`.
Keeping the polynomial off the unit interval makes its smoothness immediate, while
`bernsteinCurve_apply` connects it to Mathlib's uniform approximation theorem. -/
private def bernsteinCurve (n : ℕ) (f : C(I, E)) (t : ℝ) : E :=
  ∑ k : Fin (n + 1), Polynomial.aeval t (bernsteinPolynomial ℝ n k) • f (bernstein.z k)

private theorem bernsteinCurve_apply (n : ℕ) (f : C(I, E)) (t : I) :
    bernsteinCurve n f t = bernsteinApproximation n f t := by
  simp [bernsteinCurve, bernsteinApproximation.apply, bernstein, Polynomial.coe_aeval_eq_eval]

private theorem contDiff_bernsteinCurve (n : ℕ) (f : C(I, E)) :
    ContDiff ℝ ⊤ (bernsteinCurve n f) :=
  ContDiff.sum fun _ _ => (Polynomial.contDiff_aeval _ _).smul_const _

/-- **Endpoint-preserving smooth approximation of a continuous path.** Every continuous map
from the unit interval to a real normed space is uniformly approximated, to any positive
tolerance, by a smooth curve on `ℝ` with the same values at `0` and `1`.

The approximants are Mathlib's Bernstein approximations, read as polynomial functions on `ℝ`; a
consumer needing only piecewise-`C¹` regularity gets it from `IsPiecewiseC1On.of_contDiffOn`. -/
theorem exists_contDiff_eq_endpoints_dist_lt (f : C(I, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → E, ContDiff ℝ ⊤ γ ∧ γ 0 = f 0 ∧ γ 1 = f 1 ∧ ∀ t : I, dist (γ t) (f t) < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform f) ε hε
  refine ⟨bernsteinCurve (N + 1) f, contDiff_bernsteinCurve _ f, ?_, ?_, fun t => ?_⟩
  · exact (bernsteinCurve_apply _ f 0).trans (bernsteinApproximation.apply_zero _ f)
  · exact (bernsteinCurve_apply _ f 1).trans (bernsteinApproximation.apply_one N.succ_ne_zero f)
  · rw [bernsteinCurve_apply]
    exact (dist_apply_le_dist t).trans_lt (hN _ N.le_succ)

end ContinuousMap

/-- **Smoothing a path inside an open set.** Two points joined by a path in an open set `U` of a
real normed space are joined by a smooth curve on `ℝ` that maps the unit interval into `U`. -/
theorem JoinedIn.exists_contDiff_mapsTo {U : Set E} {z w : E} (h : JoinedIn U z w)
    (hU : IsOpen U) :
    ∃ γ : ℝ → E, ContDiff ℝ ⊤ γ ∧ γ 0 = z ∧ γ 1 = w ∧ Set.MapsTo γ (Set.Icc 0 1) U := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_range π.continuous).exists_thickening_subset_open hU
    (Set.range_subset_iff.2 hπ)
  obtain ⟨γ, hγ, hγ0, hγ1, hγδ⟩ := π.toContinuousMap.exists_contDiff_eq_endpoints_dist_lt hδ
  refine ⟨γ, hγ, hγ0.trans π.source, hγ1.trans π.target, fun t ht => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨π ⟨t, ht⟩, ⟨_, rfl⟩, by simpa using hγδ ⟨t, ht⟩⟩

end
