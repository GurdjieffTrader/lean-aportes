/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/RiemannMapping/Normalization.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* L. Ahlfors, *Complex Analysis*, Ch. 6 §1.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. VII §4.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Koebe
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Data.Set.Function
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Moebius
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Isometry

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open _root_.Complex Filter Metric Set
open scoped ComplexOrder Topology

variable {Ω : Set ℂ} {f g : ℂ → ℂ} {z₀ : ℂ}

/-- Multiplying by a unimodular constant preserves a bijection onto a ball about the origin:
rotations of the ball are bijections of it. Neither the domain nor the radius plays any role, so
this is stated for an arbitrary source set and an arbitrary radius. -/
private theorem bijOn_ball_const_mul {α : Type*} {s : Set α} {F : α → ℂ} {r : ℝ} {u : ℂ}
    (hu : ‖u‖ = 1) (hF : BijOn F s (ball (0 : ℂ) r)) :
    BijOn (fun z => u * F z) s (ball (0 : ℂ) r) := by
  -- Multiplication by `u` is the rotation `rotation ⟨u, hu⟩`, a linear isometry equivalence of `ℂ`
  -- fixing `0`, so it carries the ball about the origin bijectively onto itself.
  have hrot : BijOn (fun w : ℂ => u * w) (ball (0 : ℂ) r) (ball (0 : ℂ) r) := by
    have h := (rotation ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).injective.injOn.bijOn_image
      (s := ball (0 : ℂ) r)
    rwa [LinearIsometryEquiv.image_ball, map_zero] at h
  exact hrot.comp hF

/-- A **normalized Riemann map** of a domain `Ω` at a base point `z₀ ∈ Ω`: a holomorphic bijection
of `Ω` onto the open unit disc that sends `z₀` to the origin and has a *positive real* derivative
there.

The order on `deriv f z₀` is the scoped `ComplexOrder` one, so `0 < deriv f z₀` unfolds to
`0 < (deriv f z₀).re ∧ 0 = (deriv f z₀).im`.

This normalization is what makes the Riemann map unique: `TauCeti.riemannMapping` produces a map
only up to a disc automorphism, whereas by `TauCeti.riemannMapping_normalized` any two functions
satisfying the predicate below agree on `Ω`. Uniqueness can only be uniqueness on `Ω`, since the
predicate says nothing about the values of `f` outside `Ω`. -/
structure IsNormalizedRiemannMapOn (f : ℂ → ℂ) (Ω : Set ℂ) (z₀ : ℂ) : Prop where
  /-- The base point of a normalized Riemann map lies in its domain, so that the conditions at the
  base point really do constrain the map on `Ω`. -/
  base_mem : z₀ ∈ Ω
  /-- A normalized Riemann map is holomorphic on its domain. -/
  differentiableOn : DifferentiableOn ℂ f Ω
  /-- A normalized Riemann map is a bijection of its domain onto the open unit disc. -/
  bijOn : BijOn f Ω (ball (0 : ℂ) 1)
  /-- A normalized Riemann map sends the base point to the origin. -/
  map_base : f z₀ = 0
  /-- A normalized Riemann map has positive real derivative at the base point. -/
  deriv_pos : 0 < deriv f z₀

namespace IsNormalizedRiemannMapOn

variable (hf : IsNormalizedRiemannMapOn f Ω z₀)
include hf

theorem injOn : InjOn f Ω := hf.bijOn.injOn

theorem image_eq : f '' Ω = ball (0 : ℂ) 1 := hf.bijOn.image_eq

end IsNormalizedRiemannMapOn

/-- **Existence of the normalized Riemann map.** Every nonempty, simply connected, open, proper
subset `Ω` of `ℂ` carries, at each of its points `z₀`, a holomorphic bijection onto the open unit
disc sending `z₀` to `0` with positive real derivative there.

The extremal map of `TauCeti.exists_isMaxOn_norm_deriv_of_hasHolomorphicSquareRoots` already fixes
the base point and is onto by `TauCeti.surjOn_ball_of_isMaxOn`; only a rotation is needed to make
its derivative positive. -/
theorem exists_isNormalizedRiemannMapOn (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω)
    (hΩ : Ω ≠ univ) (hz₀ : z₀ ∈ Ω) :
    ∃ f : ℂ → ℂ, IsNormalizedRiemannMapOn f Ω z₀ := by
  obtain ⟨g, hg, hmax⟩ := exists_isMaxOn_norm_deriv_of_hasHolomorphicSquareRoots
    (hΩc.hasHolomorphicSquareRoots hΩo) hΩo hΩc.isPathConnected.isConnected.isPreconnected hΩ hz₀
  have hbij : BijOn g Ω (ball (0 : ℂ) 1) :=
    ⟨hg.mapsTo, hg.injOn,
      surjOn_ball_of_isMaxOn hΩo (hΩc.hasHolomorphicSquareRoots hΩo) hz₀ hg hmax⟩
  have hc : deriv g z₀ ≠ 0 := hg.deriv_ne_zero hΩo hz₀
  have hcpos : 0 < ‖deriv g z₀‖ := norm_pos_iff.mpr hc
  -- The rotation that turns `deriv g z₀` into its own modulus.
  set u : ℂ := ((‖deriv g z₀‖ : ℝ) : ℂ) / deriv g z₀ with hu_def
  have hnu : ‖u‖ = 1 := by
    rw [hu_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos,
      div_self hcpos.ne']
  refine ⟨fun z => u * g z, hz₀, hg.differentiableOn.const_mul u,
    bijOn_ball_const_mul hnu hbij, ?_, ?_⟩
  · rw [hg.map_base, mul_zero]
  · rw [deriv_const_mul_field, hu_def, div_mul_cancel₀ _ hc]
    exact Complex.zero_lt_real.mpr hcpos

end TauCeti
