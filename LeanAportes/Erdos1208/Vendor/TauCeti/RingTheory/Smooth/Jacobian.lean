/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Smooth.Jacobian` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Smooth/Jacobian.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Stacks Project, Tag 00T7.
* [Stacks Project, Tag 031I](https://stacks.math.columbia.edu/tag/031I): the conormal sequence of
  a formally smooth quotient is split exact on the left.
 -/
module

public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Etale.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Algebra.PreSubmersivePresentation

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Finite ι] [Finite σ]

/-- Inverting the selected Jacobian minor of a finite presentation gives a standard smooth
algebra of the dimension of that presentation. -/
theorem isStandardSmoothOfRelativeDimension_localizationAway
    (P : PreSubmersivePresentation R S ι σ) (T : Type*) [CommRing T]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsLocalization.Away P.jacobian T] :
    IsStandardSmoothOfRelativeDimension P.dimension R T := by
  let Q := PreSubmersivePresentation.localizationAway T P.jacobian
  let QP : SubmersivePresentation R T (Unit ⊕ ι) (Unit ⊕ σ) :=
    { Q.comp P with
      jacobian_isUnit := by
        rw [comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
          localizationAway_jacobian]
        exact (IsLocalization.Away.algebraMap_isUnit P.jacobian).mul
          (IsLocalization.Away.algebraMap_isUnit P.jacobian) }
  apply QP.isStandardSmoothOfRelativeDimension
  exact (Q.dimension_comp_eq_dimension_add_dimension P).trans (by
    simp [Presentation.dimension])

end Algebra.PreSubmersivePresentation

open IsLocalRing

namespace TauCeti

open KaehlerDifferential TensorProduct

variable {K Q τ ι : Type*} [CommRing K] [CommRing Q] [Algebra K Q] [Algebra.FormallySmooth K Q]
  [Finite τ] [Finite ι]

section LocalQuotient

open _root_.IsLocalRing

variable {P S : Type*} [CommRing P] [CommRing S] [Algebra K P] [Algebra P S] [Algebra K S]
  [IsScalarTower K P S]

end LocalQuotient

section Coordinates

variable {τ κ : Type*} [Fintype ι] [Fintype τ] [Fintype κ] [IsLocalRing Q]

end Coordinates

end TauCeti
