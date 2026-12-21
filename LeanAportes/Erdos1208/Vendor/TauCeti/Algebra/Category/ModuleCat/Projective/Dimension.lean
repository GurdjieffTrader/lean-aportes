/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Category.ModuleCat.Projective.Dimension` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Category/ModuleCat/Projective/Dimension.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Category.ModuleCat.Products
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import LeanAportes.Erdos1208.Vendor.TauCeti.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.Algebra.Category.ModuleCat.Projective
import LeanAportes.Erdos1208.Vendor.TauCeti.LinearAlgebra.FreeModule.PID

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open CategoryTheory

universe u v

variable {R : Type u} [Ring R]

/-- **Global dimension is attained on cyclic modules.** If every cyclic module `R ⧸ I` has
projective dimension at most `n`, then every `R`-module has projective dimension at most `n`.
Stacks, Lemma 10.109.12 (065T). -/
theorem _root_.ModuleCat.hasProjectiveDimensionLE_of_quotients [Small.{v} R] (n : ℕ)
    (h : ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} (R ⧸ I))) n)
    (M : ModuleCat.{v} R) : HasProjectiveDimensionLE M n := by
  -- By Baer's criterion every module has injective dimension at most `n` ...
  have hinj (N : ModuleCat.{v} R) : HasInjectiveDimensionLE N n :=
    ModuleCat.hasInjectiveDimensionLE_of_quotients N n fun I ↦
      HasProjectiveDimensionLT.subsingleton _ (n + 1) (n + 1) le_rfl N
  -- ... so every `Ext^{n+1}(M, N)` vanishes.
  exact hasProjectiveDimensionLT_of_enoughInjectives M (n + 1) fun N ↦
    HasInjectiveDimensionLT.subsingleton _ (n + 1) (n + 1) le_rfl M

end TauCeti

namespace ModuleCat

open CategoryTheory

universe u v

/-- Every module over a principal ideal ring without zero divisors has projective dimension at
most one. -/
instance hasProjectiveDimensionLE_one_of_isPrincipalIdealRing {R : Type u} [CommRing R]
    [NoZeroDivisors R] [IsPrincipalIdealRing R] [Small.{v} R] (M : ModuleCat.{v} R) :
    HasProjectiveDimensionLE M 1 := by
  apply (forall_hasProjectiveDimensionLE_one_iff_projective_of_mono (ModuleCat.{v} R)).mpr ?_ M
  intro X Y f _ _
  have : Module.Free R X := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing f.hom
    ((ModuleCat.mono_iff_injective f).mp inferInstance)
  have : Module.Projective R X := Module.Projective.of_free
  exact ModuleCat.projective_of_categoryTheory_projective X

end ModuleCat
