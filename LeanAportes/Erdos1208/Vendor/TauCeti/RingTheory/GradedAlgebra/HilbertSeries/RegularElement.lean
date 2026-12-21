/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularElement` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/GradedAlgebra/HilbertSeries/RegularElement.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* R. P. Stanley, *Invariants of finite groups and their applications to combinatorics*,
  Bull. Amer. Math. Soc. (N.S.) **1** (1979), §3.
 -/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.GradedAlgebra.Quotient
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import LeanAportes.Erdos1208.Vendor.TauCeti.LinearAlgebra.Exact

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti.GradedAlgebra

variable {k A : Type*} [CommRing A]

section Exact

variable [CommSemiring k] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  {f : A} {d : ℕ}

/-- The degree-`d + n` quotient map has kernel the multiples of `f` from degree `n`,
when `f` is homogeneous. -/
theorem exact_mulLeft_submoduleMap_span_singleton (hf : f ∈ 𝒜 d) (n : ℕ) :
    Function.Exact
      (((LinearMap.mulLeft k f).domRestrict (𝒜 n)).codRestrict (𝒜 (d + n))
        (fun x ↦ SetLike.mul_mem_graded hf x.2))
      ((Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.submoduleMap (𝒜 (d + n))) := by
  intro x
  constructor
  · intro hx
    have hxI : (x : A) ∈ Ideal.span {f} :=
      Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val hx)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hxI
    refine ⟨⟨DirectSum.decompose 𝒜 a n, SetLike.coe_mem _⟩, Subtype.ext ?_⟩
    have h := DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 hf (b := a) (n := d + n)
      (Nat.le_add_right d n)
    rw [Nat.add_sub_cancel_left, ← ha, DirectSum.decompose_of_mem_same 𝒜 x.2] at h
    exact h.symm
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨a, rfl⟩)

end Exact

section Field

variable [Field k] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  {f : A} {d : ℕ}

/-- Multiplication by a homogeneous non-zero-divisor identifies the kernel of the
quotient map in degree `d + n` with the original degree-`n` piece. Consequently the
dimensions of the quotient degree-`d + n` piece and the original degree-`n` piece sum
to the dimension of the original degree-`d + n` piece. -/
theorem finrank_quotientPiece_span_singleton_add (hf : f ∈ 𝒜 d)
    (hreg : IsLeftRegular f) (n : ℕ) [Module.Finite k (𝒜 (d + n))] :
    Module.finrank k (quotientPiece 𝒜 (Ideal.span {f}) (d + n)) +
      Module.finrank k (𝒜 n) = Module.finrank k (𝒜 (d + n)) := by
  rw [quotientPiece_def]
  let μ : 𝒜 n →ₗ[k] 𝒜 (d + n) :=
    ((LinearMap.mulLeft k f).domRestrict (𝒜 n)).codRestrict (𝒜 (d + n))
      (fun x ↦ SetLike.mul_mem_graded hf x.2)
  let q := (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.submoduleMap (𝒜 (d + n))
  have hμ : Function.Injective μ := fun x y h ↦
    Subtype.ext (hreg (congrArg Subtype.val h))
  have hq : Function.Surjective q := LinearMap.submoduleMap_surjective _ _
  have hex : Function.Exact μ q := exact_mulLeft_submoduleMap_span_singleton 𝒜 hf n
  simpa only [add_comm] using (hex.finrank_eq_add hμ hq).symm

end Field

section CommSemiring

variable [CommSemiring k] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  {f : A} {d : ℕ}

/-- The quotient map is an isomorphism on pieces below the degree of a homogeneous
relation. Regularity of the relation is not required. -/
theorem bijective_submoduleMap_span_singleton_of_lt (hf : f ∈ 𝒜 d) {n : ℕ} (hn : n < d) :
    Function.Bijective
      ((Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.submoduleMap (𝒜 n)) := by
  refine ⟨?_, LinearMap.submoduleMap_surjective _ _⟩
  intro x y hxy
  have hxyI : (x : A) - y ∈ Ideal.span {f} :=
    Ideal.Quotient.eq.1 (congrArg Subtype.val hxy)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hxyI
  apply Subtype.ext
  apply sub_eq_zero.1
  have hproj := DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 (b := a) hf
    (Nat.not_le_of_lt hn)
  rw [← GradedAlgebra.proj_apply, ← ha, map_sub] at hproj
  simpa only [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 x.2,
    DirectSum.decompose_of_mem_same 𝒜 y.2] using hproj

/-- Quotienting by a homogeneous element of degree `d` does not change the dimension
of any graded piece of degree less than `d`. Regularity is not needed here. -/
theorem finrank_quotientPiece_span_singleton_of_lt (hf : f ∈ 𝒜 d) {n : ℕ} (hn : n < d) :
    Module.finrank k (quotientPiece 𝒜 (Ideal.span {f}) n) = Module.finrank k (𝒜 n) := by
  rw [quotientPiece_def]
  exact (LinearEquiv.ofBijective _
    (bijective_submoduleMap_span_singleton_of_lt 𝒜 hf hn)).finrank_eq.symm

end CommSemiring

section Field

variable [Field k] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  {f : A} {d : ℕ}

end Field

end TauCeti.GradedAlgebra
