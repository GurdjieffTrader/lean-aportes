/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.LocalRing.ProjectiveDimension` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/LocalRing/ProjectiveDimension.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* H. Matsumura, *Commutative Ring Theory*, Theorem 19.1 (the Auslander–Buchsbaum formula) and
  the proof of Theorem 19.2.
* [The Stacks Project, Lemma 10.110.3](https://stacks.math.columbia.edu/tag/00OA), the lower
  bound by the embedding dimension, via Koszul complexes and minimal resolutions.
 -/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import Mathlib.CategoryTheory.ObjectProperty.Opposite
import Mathlib.Algebra.Homology.CommSq
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.Retract
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.BigOperators.AlternatingSum
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.BigOperators.Fin
import LeanAportes.Erdos1208.Vendor.TauCeti.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Ring.Subgroup
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Data.Fintype.Perm
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Regular.ProjectiveDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe v u

open CategoryTheory IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Over a local ring whose maximal ideal is an associated prime, tensoring with the residue
field preserves injectivity of linear maps out of flat modules. -/
theorem LinearMap.lTensor_residueField_injective_of_maximalIdeal_mem_associatedPrimes
    (hm : maximalIdeal R ∈ associatedPrimes R R)
    {K F : Type*} [AddCommGroup K] [Module R K] [Module.Flat R K] [AddCommGroup F] [Module R F]
    {l : K →ₗ[R] F} (hl : Function.Injective l) :
    Function.Injective (l.lTensor (ResidueField R)) := by
  obtain ⟨-, ι, hι⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp hm
  -- `κ ⊗ K → κ ⊗ F → R ⊗ F` equals `κ ⊗ K → R ⊗ K → R ⊗ F`, injective as `K` is flat.
  have h := (Module.Flat.lTensor_preserves_injective_linearMap (M := R) l hl).comp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := K) ι hι)
  rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.coe_comp] at h
  exact h.of_comp

/-- **Finite projective dimension in depth zero.** Over a Noetherian local ring whose maximal
ideal is an associated prime, a finite module of finite projective dimension is free. -/
theorem Module.free_of_hasProjectiveDimensionLE_of_maximalIdeal_mem_associatedPrimes
    [Small.{v} R] (hm : maximalIdeal R ∈ associatedPrimes R R) (n : ℕ)
    (M : ModuleCat.{v} R) [Module.Finite R M] [HasProjectiveDimensionLE M n] :
    Module.Free R M := by
  induction n generalizing M with
  | zero =>
    have : CategoryTheory.Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr ‹_›
    have : Module.Projective R M := M.projective_of_module_projective
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    -- A presentation `0 → K → F → M → 0` with `F` finite free; `K` is free by induction.
    obtain ⟨F, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    have hS := LinearMap.shortExact_shortComplexKer hf
    have : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker f)) n :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) inferInstance ‹_›
    have := ih (ModuleCat.of R (LinearMap.ker f))
    exact Module.free_of_lTensor_residueField_injective _ f hf f.exact_subtype_ker_map
      (LinearMap.lTensor_residueField_injective_of_maximalIdeal_mem_associatedPrimes hm
        (LinearMap.ker f).injective_subtype)

namespace TauCeti.IsLocalRing

open Ideal Pointwise

/-- **Change of rings for the residue field.** If the residue field of a local ring `R` has
projective dimension at most `n + 1` and `x ∈ 𝔪 \ 𝔪²` is a nonzerodivisor, then the residue
field of `R ⧸ (x)` has projective dimension at most `n` over `R ⧸ (x)`. Indeed `𝔪` has projective
dimension at most `n`, hence so does `𝔪 ⧸ x 𝔪` over `R ⧸ (x)`, and the residue field of
`R ⧸ (x)` is a direct summand of `𝔪 ⧸ x 𝔪`. This is the induction step of Serre's theorem. -/
theorem hasProjectiveDimensionLE_residueField_quotient {R : Type u} [CommRing R]
    [IsLocalRing R] [Small.{v} R] {n : ℕ} {x : R} (hxm : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) (hx : x ∈ nonZeroDivisors R) [IsLocalRing (R ⧸ span {x})]
    [Small.{v} (R ⧸ span {x})]
    [HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (n + 1)] :
    HasProjectiveDimensionLE (ModuleCat.of (R ⧸ span {x})
      (Shrink.{v} ((R ⧸ span {x}) ⧸ maximalIdeal (R ⧸ span {x})))) n := by
  set I := span {x}
  set q := Ideal.Quotient.mk I
  -- The sequence `0 → 𝔪 → R → κ → 0` shows that `𝔪` has projective dimension at most `n`.
  have hS := ModuleCat.shortComplexOfConj_shortExact (Shrink.linearEquiv R (maximalIdeal R))
    (Shrink.linearEquiv R R) (Shrink.linearEquiv R (R ⧸ maximalIdeal R)) _ _
    (LinearMap.exact_subtype_mkQ (maximalIdeal R)) (maximalIdeal R).injective_subtype
    (maximalIdeal R).mkQ_surjective
  let M : ModuleCat.{v} R := ModuleCat.of R (Shrink.{v} (maximalIdeal R))
  have : HasProjectiveDimensionLE M n := hS.hasProjectiveDimensionLT_X₁ (n + 1) inferInstance ‹_›
  -- `x` is regular on `𝔪 ⊆ R`, so `𝔪 ⧸ x 𝔪` has projective dimension at most `n` over `R ⧸ (x)`.
  have hreg : IsSMulRegular M x :=
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) hx).of_injective
      ((maximalIdeal R).subtype ∘ₗ (Shrink.linearEquiv R (maximalIdeal R)).toLinearMap)
      ((maximalIdeal R).injective_subtype.comp (Shrink.linearEquiv R _).injective)
  have := ModuleCat.hasProjectiveDimensionLE_quotient_smul_top hx n M hreg
  -- The residue field of `R ⧸ (x)` is a retract of `𝔪 ⧸ x 𝔪`.
  obtain ⟨i, r, hri⟩ := exists_comp_eq_id_of_notMem_sq hxm hx2
  let e₁ : (M ⧸ I • (⊤ : Submodule R M)) ≃ₗ[R ⧸ I]
      (maximalIdeal R ⧸ I • (⊤ : Submodule R (maximalIdeal R))) :=
    (Submodule.Quotient.equiv _ _ (Shrink.linearEquiv R (maximalIdeal R)) (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])).extendScalarsOfSurjective
      (Ideal.Quotient.mk_surjective (I := I))
  let e₂ : Shrink.{v} ((R ⧸ I) ⧸ maximalIdeal (R ⧸ I)) ≃ₗ[R ⧸ I]
      (R ⧸ I) ⧸ (maximalIdeal R).map q :=
    (Shrink.linearEquiv (R ⧸ I) _).trans (Submodule.quotEquivOfEq _ _
      (map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective).symm)
  let ret : Retract (ModuleCat.of (R ⧸ I) (Shrink.{v} ((R ⧸ I) ⧸ maximalIdeal (R ⧸ I))))
      (ModuleCat.of (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) :=
    { i := ModuleCat.ofHom (e₁.symm.toLinearMap ∘ₗ i ∘ₗ e₂.toLinearMap)
      r := ModuleCat.ofHom (e₂.symm.toLinearMap ∘ₗ r ∘ₗ e₁.toLinearMap)
      retract := by
        ext y
        simpa using congr(e₂.symm ($hri (e₂ y))) }
  exact ret.hasProjectiveDimensionLT (n + 1)

end TauCeti.IsLocalRing
