/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.CohenMacaulay.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/CohenMacaulay/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Depth.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Module

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe u v w

open IsLocalRing RingTheory.Sequence Pointwise

namespace Module

variable (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R]
  (M : Type v) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` over a local ring `R` is *Cohen–Macaulay* if it is zero or its depth equals
the dimension of its support. This is meant for finite modules over a Noetherian local ring, where
the depth never exceeds the dimension of the support. Stacks, Definition 10.103.1 (00N3). -/
@[stacks 00N3]
def IsCohenMacaulay : Prop :=
  Subsingleton M ∨ (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M

/-- Unfolds `Module.IsCohenMacaulay`. -/
theorem isCohenMacaulay_iff : IsCohenMacaulay R M ↔
    Subsingleton M ∨ (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M :=
  Iff.rfl

variable {R M}

/-- The zero module is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_subsingleton [Subsingleton M] : IsCohenMacaulay R M :=
  Or.inl ‹_›

/-- A nonzero module is Cohen–Macaulay if and only if its depth equals the dimension of its
support. -/
theorem isCohenMacaulay_iff_depth_eq [Nontrivial M] :
    IsCohenMacaulay R M ↔ (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M := by
  rw [isCohenMacaulay_iff, or_iff_right (not_subsingleton M)]

/-- The depth of a nonzero Cohen–Macaulay module equals the dimension of its support. -/
theorem IsCohenMacaulay.depth_eq [Nontrivial M] (h : IsCohenMacaulay R M) :
    (depth (ModuleCat.of R M) : WithBot ℕ∞) = supportDim R M :=
  isCohenMacaulay_iff_depth_eq.1 h

/-- A finite nonzero module over a Noetherian local ring is Cohen–Macaulay if and only if the
dimension of its support is at most its depth, the reverse inequality being
`IsLocalRing.depth_le_supportDim`. -/
theorem isCohenMacaulay_iff_supportDim_le_depth [IsNoetherianRing R] [Module.Finite R M]
    [Nontrivial M] :
    IsCohenMacaulay R M ↔ supportDim R M ≤ (depth (ModuleCat.of R M) : WithBot ℕ∞) := by
  rw [isCohenMacaulay_iff_depth_eq, le_antisymm_iff, and_iff_right depth_le_supportDim]

end Module

namespace LinearEquiv

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R] [Small.{w} R]
  {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]

/-- Being Cohen–Macaulay is invariant under linear equivalence. -/
theorem isCohenMacaulay_iff (e : M ≃ₗ[R] N) :
    Module.IsCohenMacaulay R M ↔ Module.IsCohenMacaulay R N := by
  rw [Module.isCohenMacaulay_iff, Module.isCohenMacaulay_iff, e.toEquiv.subsingleton_congr,
    depth_eq_of_linearEquiv e, Module.supportDim_eq_of_equiv e]

end LinearEquiv

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

end RingEquiv

namespace Module

variable {R : Type u} {T : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing T] [IsLocalRing T] [Algebra R T]

end Module

namespace IsLocalization.AtPrime

variable {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime]
  (B : Type v) [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalization.AtPrime B p]

end IsLocalization.AtPrime

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Module

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]

end Module
