/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Depth.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Depth/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Homology.Ext.Equivalence
import Mathlib.Data.ENat.Monoid
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Regular
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Localization.Module

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe u v w t

open IsLocalRing RingTheory.Sequence Pointwise

namespace ModuleCat

open CategoryTheory Abelian

variable {R : Type u} [CommRing R] [Small.{v} R]

end ModuleCat

namespace Ideal

section Exact

variable {R : Type u} [CommRing R] (I : Ideal R)
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

end Exact

end Ideal

namespace IsLocalRing

section Exact

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

end Exact

section Free

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]

end Free

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- The depth of a finite nonzero module `M` over a Noetherian local ring is at most the dimension
of its support. Stacks, Lemma 10.72.3 (00LK). -/
@[stacks 00LK]
theorem depth_le_supportDim [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M] :
    (depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ Module.supportDim R M := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 (Module.supportDim_ne_bot_of_nontrivial R M)
  rw [← hd, WithBot.coe_le_coe, depth_eq_sSup_length_isRegular]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, -, rfl⟩
  exact WithBot.coe_le_coe.1 (hd ▸ reg.length_le_supportDim)

/-- Restriction of scalars along a bijective homomorphism of local rings preserves depth,
without finiteness or Noetherian hypotheses. -/
theorem depth_eq_depth_of_bijective {T : Type*} [CommRing T] [IsLocalRing T] [Algebra R T]
    [Small.{v} T] [Module T M] [IsScalarTower R T M]
    (hbij : Function.Bijective (algebraMap R T)) :
    depth (ModuleCat.of R M) = depth (ModuleCat.of T M) := by
  let e := RingEquiv.ofBijective (algebraMap R T) hbij
  let E : ModuleCat.{v} T ≌ ModuleCat.{v} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  have h (X Y : ModuleCat.{v} T) : X.depth Y = (E.functor.obj X).depth (E.functor.obj Y) := by
    simp only [ModuleCat.depth]
    congr 1
    ext n
    exact forall₂_congr fun i _ ↦ (E.extAddEquiv X Y i).toEquiv.subsingleton_congr
  let eR : R ≃ₐ[R] T := AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl
  let k := (Ideal.quotientEquivAlg (maximalIdeal R) (maximalIdeal T) eR
    (map_ringEquiv_maximalIdeal e).symm).toLinearEquiv
  -- Transfer the quotient's scalar tower to the small model used in the definition of depth.
  have : IsScalarTower R T (Shrink.{v} (T ⧸ maximalIdeal T)) :=
    (equivShrink (T ⧸ maximalIdeal T)).symm.isScalarTower R T
  unfold depth Ideal.depth
  refine ((h _ _).trans ?_).symm
  have he : e.toRingHom = algebraMap R T := by ext; rfl
  dsimp only [E, ModuleCat.restrictScalarsEquivalenceOfRingEquiv]
  rw [he, ModuleCat.depth_eq_of_iso_left _
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := T) (Shrink.{v} (T ⧸ maximalIdeal T))),
    ModuleCat.depth_eq_of_iso_right _
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := T) M)]
  exact ModuleCat.depth_eq_of_linearEquiv
    ((Shrink.linearEquiv.{v} R (T ⧸ maximalIdeal T)).trans
      (k.symm.trans (Shrink.linearEquiv.{v} R (R ⧸ maximalIdeal R)).symm))
    (LinearEquiv.refl R M)

/-- The depth of a module localized at a prime is independent of the presentations of
both the local ring and the localized module. -/
theorem depth_eq_of_isLocalizedModule {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (p : Ideal R) [p.IsPrime] (B : Type*) [CommRing B] [IsLocalRing B] [Algebra R B]
    [IsLocalization.AtPrime B p] {N : Type w} [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] [Small.{w} B] (f : M →ₗ[R] N) [IsLocalizedModule p.primeCompl f] :
    depth (ModuleCat.of B N) =
      depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) := by
  let A := Localization.AtPrime p
  let e : A ≃ₐ[R] B := IsLocalization.algEquiv p.primeCompl A B
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module A N := .compHom N (algebraMap A B)
  have : IsScalarTower A B N := .of_compHom A B N
  have : IsScalarTower R A B := .of_algHom e.toAlgHom
  have : IsScalarTower R A N := .to₁₂₄ R A B N
  have : Small.{w} A := small_map e.toEquiv
  rw [← depth_eq_depth_of_bijective (R := A) e.bijective]
  exact (depth_eq_of_linearEquiv
    ((IsLocalizedModule.iso p.primeCompl f).extendScalarsOfIsLocalization p.primeCompl A)).symm

end IsLocalRing

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

end RingEquiv

namespace Ideal

end Ideal

namespace TauCeti

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]

open Module

end TauCeti
