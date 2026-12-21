/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.GradedAlgebra.Quotient` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/GradedAlgebra/Quotient.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti.GradedAlgebra

variable {ι R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) (I : Ideal A) [I.IsTwoSided]

/-- The image of `𝒜 i` in the quotient by a two-sided ideal `I`. The family `𝒜` need not be
a grading. When it is a grading and `I` is homogeneous, these images grade the quotient. -/
noncomputable def quotientPiece (i : ι) : Submodule R (A ⧸ I) :=
  (𝒜 i).map (Ideal.Quotient.mkₐ R I).toLinearMap

/-- A quotient piece is the image of its original submodule under the quotient map. -/
theorem quotientPiece_def (i : ι) :
    quotientPiece 𝒜 I i = (𝒜 i).map (Ideal.Quotient.mkₐ R I).toLinearMap := (rfl)

/-- A quotient piece remains finite whenever the corresponding original piece is finite. -/
instance finite_quotientPiece (𝒜 : ι → Submodule R A) (I : Ideal A) [I.IsTwoSided] (n : ι)
    [Module.Finite R (𝒜 n)] : Module.Finite R (quotientPiece 𝒜 I n) := by
  rw [quotientPiece_def]
  infer_instance

/-- Membership in the descended piece is being the class of an element of the original piece. -/
@[simp]
theorem mem_quotientPiece_iff {i : ι} {x : A ⧸ I} :
    x ∈ quotientPiece 𝒜 I i ↔ ∃ y ∈ 𝒜 i, Ideal.Quotient.mk I y = x :=
  Submodule.mem_map

/-- An element of `𝒜 i` lands in the corresponding piece of the quotient. -/
theorem mk_mem_quotientPiece {i : ι} {y : A} (hy : y ∈ 𝒜 i) :
    Ideal.Quotient.mk I y ∈ quotientPiece 𝒜 I i :=
  Submodule.mem_map.2 ⟨y, hy, rfl⟩

/-- Multiplication adds degrees, as an inclusion of products of pieces. -/
theorem quotientPiece_mul_quotientPiece_le [Add ι] [SetLike.GradedMul 𝒜] (m n : ι) :
    quotientPiece 𝒜 I m * quotientPiece 𝒜 I n ≤ quotientPiece 𝒜 I (m + n) := by
  simp only [quotientPiece, ← Submodule.map_mul (𝒜 m) (𝒜 n) (Ideal.Quotient.mkₐ R I)]
  exact Submodule.map_mono (Submodule.mul_le.2 fun _ hx _ hy => SetLike.mul_mem_graded hx hy)

/-- **Multiplication adds degrees** in the quotient: the product of a degree-`m` class and a
degree-`n` class lies in degree `m + n`. -/
theorem mul_mem_quotientPiece [Add ι] [SetLike.GradedMul 𝒜] {m n : ι} {x y : A ⧸ I}
    (hx : x ∈ quotientPiece 𝒜 I m) (hy : y ∈ quotientPiece 𝒜 I n) :
    x * y ∈ quotientPiece 𝒜 I (m + n) :=
  quotientPiece_mul_quotientPiece_le 𝒜 I m n (Submodule.mul_mem_mul hx hy)

/-- The multiplicative structure of the descended pieces: the unit lies in degree `0` and
multiplication adds degrees. This supplies the instance data for downstream `GradedAlgebra`
constructions; neither independence of the pieces nor homogeneity of `I` is required. Since
`SetLike.GradedMonoid` is a `Prop`-valued class, this can be registered globally without
attaching data to unrelated quotients. -/
instance [AddMonoid ι] [SetLike.GradedMonoid 𝒜] : SetLike.GradedMonoid (quotientPiece 𝒜 I) where
  one_mem := mk_mem_quotientPiece 𝒜 I SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ hx hy := mul_mem_quotientPiece 𝒜 I hx hy

/-- If the original pieces span `A`, their images span the quotient. The pieces may overlap. -/
theorem iSup_quotientPiece_eq_top (h𝒜 : ⨆ i, 𝒜 i = ⊤) : ⨆ i, quotientPiece 𝒜 I i = ⊤ := by
  simp only [quotientPiece]
  rw [← Submodule.map_iSup, h𝒜, Submodule.map_top, LinearMap.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective R I

end TauCeti.GradedAlgebra

namespace TauCeti.GradedAlgebra

variable {ι k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- The third isomorphism theorem identifies successive quotient pieces with the piece
in the quotient by the sum of the two ideals. No homogeneity is needed. -/
theorem map_quotientPiece_quotientPiece (𝒜 : ι → Submodule k A) (I J : Ideal A) (n : ι) :
    (quotientPiece (quotientPiece 𝒜 I) (J.map (Ideal.Quotient.mkₐ k I)) n).map
        (DoubleQuot.quotQuotEquivQuotSupₐ k I J).toLinearMap =
      quotientPiece 𝒜 (I ⊔ J) n := by
  simp only [quotientPiece_def, ← Submodule.map_comp]
  apply congrArg (fun f : A →ₗ[k] A ⧸ (I ⊔ J) ↦ (𝒜 n).map f)
  ext x
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    DoubleQuot.coe_quotQuotEquivQuotSupₐ]
  exact DoubleQuot.quotQuotEquivQuotSup_quotQuotMk I J x

end TauCeti.GradedAlgebra
