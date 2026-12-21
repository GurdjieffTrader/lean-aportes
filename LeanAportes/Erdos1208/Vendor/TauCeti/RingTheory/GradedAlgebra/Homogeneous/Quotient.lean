/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/GradedAlgebra/Homogeneous/Quotient.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
Assem--Simson--Skowroński,
*Elements of the Representation Theory of Associative Algebras I*, Ch. II.
 -/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Pi
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.GradedAlgebra.Quotient

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open scoped DirectSum

namespace TauCeti.GradedAlgebra

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [Ring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (I : Ideal A) [I.IsTwoSided]

/-- The quotient by a homogeneous ideal is the internal direct sum of its descended pieces. -/
theorem isInternal_quotientPiece (hI : I.IsHomogeneous 𝒜) :
    DirectSum.IsInternal (quotientPiece 𝒜 I) := by
  -- Homogeneity lets each additive projection descend to the quotient.
  let p (i : ι) : A ⧸ I →+ A ⧸ I :=
    QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup (GradedRing.proj 𝒜 i)
      (fun x hx => hI.mem_iff.mp hx i)
  have hp_mk (i : ι) (a : A) :
      p i (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (GradedRing.proj 𝒜 i a) :=
    QuotientAddGroup.map_mk I.toAddSubgroup I.toAddSubgroup (GradedRing.proj 𝒜 i) _ a
  have hp (i j : ι) (x : quotientPiece 𝒜 I j) :
      p i x = if i = j then (x : A ⧸ I) else 0 := by
    obtain ⟨a, ha, hqa⟩ := (mem_quotientPiece_iff 𝒜 I).mp x.property
    rw [← hqa, hp_mk, GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 ha]
    split_ifs with hij
    · subst j
      simp
    · simp [DirectSum.of_eq_of_ne _ _ _ hij]
  -- These descended projections recover every coordinate of the direct sum.
  have hleft (x : ⨁ i, quotientPiece 𝒜 I i) (i : ι) :
      p i (DirectSum.coeAddMonoidHom (quotientPiece 𝒜 I) x) = (x i : A ⧸ I) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j x =>
      rw [DirectSum.coeAddMonoidHom_of, hp]
      split_ifs with hij
      · subst j
        simp
      · simp [DirectSum.of_eq_of_ne _ _ _ hij]
    | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  constructor
  · intro x y hxy
    ext i
    rw [← hleft x i, ← hleft y i, hxy]
  · exact (LinearMap.range_eq_top).mp (DirectSum.range_coeLinearMap.trans
      (iSup_quotientPiece_eq_top 𝒜 I (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top))

/-- The induced grading on the quotient by a homogeneous ideal. This is a definition rather than
an instance so that callers choose when to introduce the grading. -/
@[instance_reducible]
noncomputable def gradedAlgebraQuotientPiece (hI : I.IsHomogeneous 𝒜) :
    GradedAlgebra (quotientPiece 𝒜 I) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_quotientPiece 𝒜 I hI)

end TauCeti.GradedAlgebra

namespace HomogeneousIdeal

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [CommRing A] [Algebra R A]
  {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- The grading of the quotient `A ⧸ I` by a homogeneous ideal `I`: its degree-`i` piece is the
image of `𝒜 i` under the quotient map. -/
noncomputable abbrev quotientGrading (I : HomogeneousIdeal 𝒜) : ι → Submodule R (A ⧸ I.toIdeal) :=
  TauCeti.GradedAlgebra.quotientPiece 𝒜 I.toIdeal

/-- The quotient by a homogeneous ideal is graded by the images of the graded pieces. -/
noncomputable instance (I : HomogeneousIdeal 𝒜) : GradedAlgebra I.quotientGrading :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous

end HomogeneousIdeal
