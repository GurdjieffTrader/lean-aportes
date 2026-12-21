/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.QuotSMulTop` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/QuotSMulTop.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Pointwise

namespace Ideal

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The `R ⧸ I`-linear map `M ⧸ I • M → N ⧸ I • N` induced by an `R`-linear map `M → N`. -/
noncomputable def mapQSMulTop (I : Ideal R) (f : M →ₗ[R] N) :
    M ⧸ I • (⊤ : Submodule R M) →ₗ[R ⧸ I] N ⧸ I • (⊤ : Submodule R N) :=
  LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f))

/-- Reduction modulo an ideal preserves surjectivity. -/
theorem mapQSMulTop_surjective (I : Ideal R) {g : N →ₗ[R] P} (hg : Surjective g) :
    Surjective (I.mapQSMulTop g) := by
  intro p
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ p
  obtain ⟨n, rfl⟩ := hg p
  exact ⟨Submodule.Quotient.mk n, rfl⟩

/-- Reduction modulo an ideal is right exact: it carries an exact sequence `M → N → P → 0` to an
exact sequence `M ⧸ I • M → N ⧸ I • N → P ⧸ I • P → 0`. -/
theorem mapQSMulTop_exact (I : Ideal R) {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Exact f g)
    (hg : Surjective g) : Exact (I.mapQSMulTop f) (I.mapQSMulTop g) :=
  (hfg.exact_mapQ_iff (Submodule.smul_top_le_comap_smul_top I f)
    (Submodule.smul_top_le_comap_smul_top I g)).mpr (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
      exact inf_le_right)

end Ideal

namespace QuotSMulTop

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The `R ⧸ (x)`-action on `M ⧸ x M` is induced by the `R`-action on `M`. -/
@[simp]
theorem mk_smul_mk {x : R} (r : R) (m : M) :
    Ideal.Quotient.mk (Ideal.span {x}) r • (Submodule.Quotient.mk m : QuotSMulTop x M) =
      Submodule.Quotient.mk (r • m) :=
  rfl

/-- `Ideal.mapQSMulTop (x) f` is Mathlib's `QuotSMulTop.map x f`, up to the identification of
`(x) • ⊤` with `x • ⊤`. -/
theorem map_comp_quotEquivOfEq (x : R) (f : M →ₗ[R] N) :
    QuotSMulTop.map x f ∘ₗ
        (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤)).toLinearMap =
      (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤)).toLinearMap ∘ₗ
        ((Ideal.span {x}).mapQSMulTop f).restrictScalars R :=
  Submodule.linearMap_qext _ rfl

end QuotSMulTop

namespace Ideal

variable {R : Type*} [CommRing R] {K N M : Type*} [AddCommGroup K] [Module R K]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]

/-- Reducing a short exact sequence `0 → K → N → M → 0` modulo an element `x` that is regular on
`M` keeps the first map injective: `K ⧸ x K → N ⧸ x N` is injective. -/
theorem mapQSMulTop_span_singleton_injective {x : R} {f : K →ₗ[R] N} {g : N →ₗ[R] M}
    (hfg : Exact f g) (hf : Injective f) (hM : IsSMulRegular M x) :
    Injective ((span {x}).mapQSMulTop f) := by
  -- Mathlib's four-term lemma, applied to `0 → K → N → M`.
  have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective PUnit.{1} f).mpr hf) hfg hM
  rw [map_zero, LinearMap.exact_zero_iff_injective] at this
  have h := congrArg DFunLike.coe (QuotSMulTop.map_comp_quotEquivOfEq x f)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at h
  exact (h ▸ this.comp (LinearEquiv.injective _)).of_comp

end Ideal

namespace LinearMap

variable {R : Type*} [CommSemiring R]
variable {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P} {r : R} {k : ℕ}

end LinearMap

namespace QuotSMulTop

variable {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]

end QuotSMulTop

namespace QuotSMulTop

variable {R : Type*} [CommRing R]

variable {A N : Type*} [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N] [Module R N]
  [IsScalarTower R A N]

end QuotSMulTop
