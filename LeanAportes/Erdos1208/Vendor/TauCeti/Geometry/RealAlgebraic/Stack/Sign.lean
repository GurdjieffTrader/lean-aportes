/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Stack.Sign` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Stack/Sign.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1.
 -/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.SignInvariant
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Stack.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Polynomial Set

namespace TauCeti

variable {X α R : Type*} {k : ℕ} [TopologicalSpace X] [PreconnectedSpace X]
  [Zero R] [LinearOrder R] [TopologicalSpace R] [OrderTopology R]

/-- Over a preconnected base, a function on the cylinder is sign-invariant on the section of a
continuous function `θ i` of a stack whose sections are disjoint, provided its zeros are exactly
the points of the sections indexed by some set `I`. It vanishes on the section if `i ∈ I`, and is
nowhere zero on it otherwise. -/
theorem signInvariant_sectionSet [TopologicalSpace α] {θ : Fin k → X → α} {f : X × α → R}
    {I : Set (Fin k)} {i : Fin k} (hf : ContinuousOn f (sectionSet θ i))
    (hc : Continuous (θ i)) (hθ : ∀ x, Injective fun i ↦ θ i x)
    (hzero : ∀ z, f z = 0 ↔ ∃ i ∈ I, z ∈ sectionSet θ i) :
    SignInvariant f (sectionSet θ i) := by
  by_cases hi : i ∈ I
  · exact (signInvariant_const 0).congr fun z hz ↦ ((hzero z).2 ⟨i, hi, hz⟩).symm
  · refine (isPreconnected_sectionSet hc).signInvariant hf fun z hz h ↦ hi ?_
    -- A zero on section `i` lies on a section indexed by `I`, which must be section `i` itself.
    obtain ⟨i', hi', hz'⟩ := (hzero z).1 h
    rwa [← hθ z.1 ((mem_sectionSet.1 hz').trans (mem_sectionSet.1 hz).symm)]

/-- Over a preconnected base, a function on the cylinder whose zeros all lie on sections is
sign-invariant on each sector of a stack of continuous, pointwise strictly ordered real
functions. -/
theorem signInvariant_sectorSet {θ : Fin k → X → ℝ} {f : X × ℝ → R} {j : Fin (k + 1)}
    (hf : ContinuousOn f (sectorSet θ j)) (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (hzero : ∀ z, f z = 0 → ∃ i, z ∈ sectionSet θ i) :
    SignInvariant f (sectorSet θ j) :=
  (isPreconnected_sectorSet hc hθ j).signInvariant hf fun z hz h ↦
    let ⟨i, hi⟩ := hzero z h
    disjoint_left.1 (disjoint_sectionSet_sectorSet θ i j) hi hz

/-- Let `P` be a family of polynomials over a preconnected base, with jointly continuous
evaluation, which is either zero everywhere or nowhere zero. If the roots of each nonzero `P x`
are exactly the values `θ i x` for `i ∈ I`, where the `θ i x` are pointwise distinct, then the
evaluation of `P` is sign-invariant on the section of each continuous `θ i`. -/
theorem signInvariant_eval_sectionSet {K : Type*} [Semiring K] [LinearOrder K]
    [TopologicalSpace K] [OrderTopology K] {θ : Fin k → X → K} {P : X → K[X]}
    {I : Set (Fin k)} {i : Fin k} (hP : Continuous fun z : X × K ↦ (P z.1).eval z.2)
    (hc : Continuous (θ i)) (hθ : ∀ x, Injective fun i ↦ θ i x)
    (hnull : (∀ x, P x = 0) ∨ ∀ x, P x ≠ 0)
    (hroots : ∀ x, P x ≠ 0 → ∀ t, (P x).eval t = 0 ↔ ∃ i ∈ I, θ i x = t) :
    SignInvariant (fun z : X × K ↦ (P z.1).eval z.2) (sectionSet θ i) := by
  rcases hnull with h | h
  · exact (signInvariant_const 0).congr fun z _ ↦ by simp [h]
  · exact signInvariant_sectionSet hP.continuousOn hc hθ fun z ↦ by
      simpa only [mem_sectionSet] using hroots z.1 (h z.1) z.2

/-- Let `P` be a family of real polynomials over a preconnected base, with jointly continuous
evaluation, which is either zero everywhere or nowhere zero. If every root of each nonzero `P x`
is one of the values `θ i x` of a stack of continuous, pointwise strictly ordered functions, then
the evaluation of `P` is sign-invariant on each sector of the stack. -/
theorem signInvariant_eval_sectorSet {θ : Fin k → X → ℝ} {P : X → ℝ[X]} {j : Fin (k + 1)}
    (hP : Continuous fun z : X × ℝ ↦ (P z.1).eval z.2) (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (hnull : (∀ x, P x = 0) ∨ ∀ x, P x ≠ 0)
    (hroots : ∀ x, P x ≠ 0 → ∀ t, (P x).eval t = 0 → ∃ i, θ i x = t) :
    SignInvariant (fun z : X × ℝ ↦ (P z.1).eval z.2) (sectorSet θ j) := by
  rcases hnull with h | h
  · exact (signInvariant_const 0).congr fun z _ ↦ by simp [h]
  · exact signInvariant_sectorSet hP.continuousOn hc hθ fun z hz ↦ by
      simpa only [mem_sectionSet] using hroots z.1 (h z.1) z.2 hz

end TauCeti
