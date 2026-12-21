/- Adapted for LeanAportes: the declarations of `PaperLib.AlgebraicGeometry.ParahoricFlag.CompleteIntersection` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/AlgebraicGeometry/ParahoricFlag/CompleteIntersection.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.IsTensorProduct
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.FilteredAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Topology.QuasiSeparated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Field
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.SerreCondition.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Regular.LinearMap
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.CohenMacaulay.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.Basic
public import Mathlib.Order.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Unramified.LocalRing
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Fiber
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.CohenMacaulay.Ring
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Regular
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Presentation
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option maxSynthPendingDepth 3

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Parahoric

universe u

section CompleteIntersection

variable {k : Type u} [Field k]

/-- Canonical `k`-algebra isomorphism `(k[X₀, …, X_M] ⧸ I)_{X_i} ≃ₐ[k] A_i[T, T⁻¹]`, where
`A_i = k[Y₀, …, Y_{M-1}] ⧸ I|_{X_i = 1}`. -/
noncomputable def coneAwayEquivLaurent {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) (i : Fin (M + 1)) :
    Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) ≃ₐ[k]
      Localization.Away (Polynomial.X :
        Polynomial (MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize i))) := by
  let S := MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal
  let Ai := MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize i)
  let L := Localization.Away (Polynomial.X : Polynomial Ai)
  let T : L := algebraMap (Polynomial Ai) L Polynomial.X
  have hT_unit : IsUnit T := IsLocalization.Away.algebraMap_isUnit Polynomial.X
  let cAi : Ai →ₐ[k] L :=
    (IsScalarTower.toAlgHom k (Polynomial Ai) L).comp (Polynomial.CAlgHom (R := k) (A := Ai))
  let v : Fin (M + 1) → L := i.insertNth 1 fun j => cAi (Ideal.Quotient.mk _ (X j))
  let φ₀ : MvPolynomial (Fin (M + 1)) k →ₐ[k] L :=
    aeval (i.insertNth T fun j => T * cAi (Ideal.Quotient.mk _ (X j)))
  have hφ₀_hom : ∀ (d : ℕ) (p : MvPolynomial (Fin (M + 1)) k), p.IsHomogeneous d →
      φ₀ p = T ^ d * cAi (Ideal.Quotient.mk _ (TauCeti.dehomogenize i p)) := fun d p hp => by
    have hvec : i.insertNth T (fun j => T * cAi (Ideal.Quotient.mk _ (X j))) =
        fun l => T * v l := by
      ext j
      refine Fin.succAboveCases i ?_ (fun l => ?_) j <;> simp [v]
    have hcomp : aeval v p = cAi (Ideal.Quotient.mk _ (TauCeti.dehomogenize i p)) := by
      dsimp only [v]
      rw [← TauCeti.aeval_dehomogenize]
      have heq : (aeval (fun j => cAi (Ideal.Quotient.mk _ (X j)))) =
          cAi.comp (Ideal.Quotient.mkₐ k _) := by
        ext j
        simp
        rfl
      exact AlgHom.congr_fun heq (TauCeti.dehomogenize i p)
    dsimp only [φ₀]
    rw [hvec, ← hcomp]
    simpa [aeval_def] using hp.eval₂_const_mul (algebraMap k L) v T
  have hφ₀_ker : ∀ p ∈ I.toIdeal, φ₀ p = 0 := fun p hp => by
    rw [← sum_homogeneousComponent p, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hpd : homogeneousComponent d p ∈ I.toIdeal :=
      homogeneousComponent_mem_of_mem I.isHomogeneous hp d
    rw [hφ₀_hom d _ (homogeneousComponent_isHomogeneous d p),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hpd), map_zero, mul_zero]
  let φS : S →ₐ[k] L := Ideal.Quotient.liftₐ I.toIdeal φ₀ hφ₀_ker
  have hφS_Xi : IsUnit (φS (Ideal.Quotient.mk I.toIdeal (X i))) := by
    change IsUnit (φ₀ (X i))
    simpa [φ₀] using hT_unit
  let fwd : Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I.toIdeal (X i)) hφS_Xi
  let toAwayS : Ai →ₐ[k] Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) :=
    (IsScalarTower.toAlgHom k (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)))
      (Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)))).comp
      (I.awayEquivDehomogenize i).symm.toAlgHom
  let ψP : Polynomial Ai →ₐ[k] Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) :=
    Polynomial.eval₂AlgHom toAwayS (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)))
      fun _ => Commute.all _ _
  have hψP_X : IsUnit (ψP Polynomial.X) := by
    simpa [ψP] using IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)))
      (Ideal.Quotient.mk I.toIdeal (X i))
  let bwd : L →ₐ[k] Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) :=
    IsLocalization.Away.liftAlgHom Polynomial.X hψP_X
  have hmul : ∀ j : Fin M,
      toAwayS (Ideal.Quotient.mk _ (X j)) *
        algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)) =
      algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X (i.succAbove j))) := fun j => by
    have hto : toAwayS (Ideal.Quotient.mk _ (X j)) =
        Localization.mk (Ideal.Quotient.mk I.toIdeal (X (i.succAbove j)))
          ⟨Ideal.Quotient.mk I.toIdeal (X i), Submonoid.mem_powers _⟩ := by
      simp [toAwayS, I.awayEquivDehomogenize_symm_mk_X,
        HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    rw [hto, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    dsimp only [Submonoid.coe_mul, Submonoid.coe_one]
    ring
  have hfwd_X : ∀ l : Fin (M + 1),
      fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X l))) = φ₀ (X l) := fun l => by
    change IsLocalization.Away.lift (Ideal.Quotient.mk I.toIdeal (X i)) hφS_Xi
      (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X l))) = φ₀ (X l)
    rw [IsLocalization.Away.lift_eq]
    rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (.powers (Polynomial.X : Polynomial Ai))
    apply Polynomial.algHom_ext'
    · apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro j
      change fwd (bwd (algebraMap (Polynomial Ai) L (Polynomial.C (Ideal.Quotient.mk _ (X j))))) =
        cAi (Ideal.Quotient.mk _ (X j))
      have hb : bwd (algebraMap (Polynomial Ai) L (Polynomial.C (Ideal.Quotient.mk _ (X j)))) =
          toAwayS (Ideal.Quotient.mk _ (X j)) := by
        simp [bwd, ψP]
      rw [hb]
      apply hT_unit.mul_right_cancel
      have hT_eq : fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i))) = T := by
        rw [hfwd_X]; simp [φ₀]
      calc fwd (toAwayS (Ideal.Quotient.mk _ (X j))) * T
          = fwd (toAwayS (Ideal.Quotient.mk _ (X j)) *
              algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i))) := by
            rw [map_mul, hT_eq]
        _ = fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X (i.succAbove j)))) := by
            rw [hmul j]
        _ = T * cAi (Ideal.Quotient.mk _ (X j)) := by
            rw [hfwd_X]; simp [φ₀]
        _ = cAi (Ideal.Quotient.mk _ (X j)) * T := mul_comm _ _
    · change fwd (bwd (algebraMap (Polynomial Ai) L Polynomial.X)) = T
      have hb : bwd (algebraMap (Polynomial Ai) L Polynomial.X) =
          algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)) := by
        simp [bwd, ψP]
      rw [hb, hfwd_X]
      simp [φ₀]
  · apply IsLocalization.algHom_ext (.powers (Ideal.Quotient.mk I.toIdeal (X i)))
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro j
    change bwd (fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X j)))) =
      algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X j))
    rw [hfwd_X]
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp [φ₀, T, bwd, ψP]
    · simp only [φ₀, aeval_X, Fin.insertNth_apply_succAbove, map_mul]
      have h1 : bwd T = algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)) := by
        simp [T, bwd, ψP]
      have h2 : bwd (cAi (Ideal.Quotient.mk _ (X l))) = toAwayS (Ideal.Quotient.mk _ (X l)) := by
        simp [cAi, bwd, ψP]
      rw [h1, h2, mul_comm, hmul l]

end CompleteIntersection

end AlgebraicGeometry.Parahoric
