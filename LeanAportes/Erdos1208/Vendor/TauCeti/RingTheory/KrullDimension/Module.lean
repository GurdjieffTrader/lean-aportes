/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.KrullDimension.Module` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/KrullDimension/Module.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.KrullDimension
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Maps

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open IsLocalRing

namespace Module

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Restriction of scalars along a surjective ring homomorphism preserves the support dimension
of a module: contraction gives an order isomorphism between the two supports. -/
theorem supportDim_eq_of_surjective {S : Type*} [CommRing S] [Algebra R S]
    [Module S M] [IsScalarTower R S M]
    (hsurj : Function.Surjective (algebraMap R S)) : supportDim R M = supportDim S M := by
  have hmem (q : PrimeSpectrum S) :
      q.comap (algebraMap R S) ∈ support R M ↔ q ∈ support S M := by
    refine ⟨?_, fun h ↦ support_subset_preimage_comap (R := R) (A := S) h⟩
    simp only [mem_support_iff']
    rintro ⟨m, h⟩
    refine ⟨m, fun s hs ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hsurj s
    simpa only [algebraMap_smul] using h r hs
  let e : support S M ↪o support R M :=
    { toFun := fun q ↦ ⟨q.val.comap (algebraMap R S), (hmem q.val).2 q.property⟩
      inj' := fun _ _ h ↦ Subtype.ext <|
        PrimeSpectrum.comap_injective_of_surjective _ hsurj (congrArg Subtype.val h)
      map_rel_iff' := Ideal.comap_le_comap_iff_of_surjective _ hsurj _ _ }
  refine (Order.krullDim_eq_of_orderIso (OrderIso.ofSurjective e ?_)).symm
  intro p
  have hp : p.val ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [range_comap_of_surjective S (algebraMap R S) hsurj,
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    exact ((Ideal.ker_le_comap (algebraMap R S)).trans_eq Module.comap_annihilator).trans
      (annihilator_le_of_mem_support p.property)
  obtain ⟨q, hq⟩ := hp
  exact ⟨⟨q, (hmem q).1 (hq ▸ p.property)⟩, Subtype.ext hq⟩

/-- The support dimension of a localized module is independent of the presentations of
both the localized ring and the localized module. -/
theorem supportDim_eq_of_isLocalizedModule (T : Submonoid R)
    (B : Type*) [CommRing B] [Algebra R B] [IsLocalization T B]
    {N : Type*} [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (f : M →ₗ[R] N) [IsLocalizedModule T f] :
    supportDim B N = supportDim (Localization T) (LocalizedModule T M) := by
  let A := Localization T
  let e : A ≃ₐ[R] B := IsLocalization.algEquiv T A B
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module A N := .compHom N (algebraMap A B)
  have : IsScalarTower A B N := .of_compHom A B N
  have : IsScalarTower R A B := .of_algHom e.toAlgHom
  have : IsScalarTower R A N := .to₁₂₄ R A B N
  rw [← supportDim_eq_of_surjective (R := A) e.surjective]
  exact (supportDim_eq_of_equiv
    ((IsLocalizedModule.iso T f).extendScalarsOfIsLocalization T A)).symm

/-- The support of a nonzero module over a ring of finite Krull dimension, such as a Noetherian
local ring, has finite dimension: it is neither `⊥` nor `⊤`. -/
theorem exists_supportDim_eq_natCast [FiniteRingKrullDim R] [Nontrivial M] :
    ∃ k : ℕ, supportDim R M = k := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 (supportDim_ne_bot_of_nontrivial R M)
  have hd_top : d ≠ ⊤ := by
    rintro rfl
    exact (hd ▸ (supportDim_le_ringKrullDim R M).trans_lt ringKrullDim_lt_top).ne rfl
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hd_top
  exact ⟨k, hd.symm⟩

end Module
