/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Regular.RegularSequence` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Regular/RegularSequence.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Stacks Project, Lemma 31.5.11](https://stacks.math.columbia.edu/tag/0E9I).
* [The Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F)
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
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
import Mathlib.Algebra.Ring.Subgroup
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Regular.RegularSequence

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe u v

open IsLocalRing RingTheory.Sequence Module Pointwise

section OfList

variable {R : Type*} [Semiring R]

end OfList

section Subsingleton

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

end Subsingleton

section Cons

variable {R : Type u} [CommRing R]

/-- A sequence `x :: rs` is `R`-regular exactly when `x` is a non-zero-divisor and the images of
`rs` form a regular sequence on the ring `R ⧸ (x)`. -/
theorem TauCeti.isRegular_cons_iff_isRegular_quotient (x : R) (rs : List R) :
    IsRegular R (x :: rs) ↔ IsSMulRegular R x ∧
      IsRegular (R ⧸ Ideal.span {x}) (rs.map (Ideal.Quotient.mk (Ideal.span {x}))) := by
  -- `R ⧸ x R` and `R ⧸ (x)` agree as modules over `R ⧸ (x)`.
  let e : QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x} :=
    (Ideal.quotientEquivAlgOfEq R
      (by simp [← Submodule.ideal_span_singleton_smul])).toLinearEquiv
  rw [isRegular_cons_iff']
  exact and_congr_right'
    ((e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective).isRegular_congr _)

end Cons

section FractionRing

variable {R : Type u} [CommRing R] {K : Type v} [CommRing K] [Algebra R K] [IsFractionRing R K]

end FractionRing

section Relations

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

namespace RingTheory.Sequence.IsWeaklyRegular

end RingTheory.Sequence.IsWeaklyRegular

end Relations

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Finite R M]

namespace TauCeti

end TauCeti
