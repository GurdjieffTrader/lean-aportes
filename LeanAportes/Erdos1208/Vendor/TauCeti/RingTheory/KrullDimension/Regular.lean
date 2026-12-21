/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.KrullDimension.Regular` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/KrullDimension/Regular.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Flat.TorsionFree

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Ideal Pointwise _root_.IsLocalRing

/-- In a Noetherian ring, for `x` in the Jacobson radical outside every minimal prime,
`dim R ⧸ (x) + 1 = dim R`. -/
@[stacks 0B52 "the equality case"]
theorem
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
    {R : Type*} [CommRing R] [IsNoetherianRing R] {x : R}
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) (hx : x ∈ Ring.jacobson R) :
    ringKrullDim (R ⧸ span {x}) + 1 = ringKrullDim R := by
  have h : span {x} = x • (⊤ : Ideal R) := by simp [← Submodule.ideal_span_singleton_smul]
  have hann : Module.annihilator R R = ⊥ :=
    Module.annihilator_eq_bot.mpr ((faithfulSMul_iff_algebraMap_injective R R).mpr fun _ _ h ↦ h)
  rw [ringKrullDim_eq_of_ringEquiv (quotientEquivAlgOfEq R h).toRingEquiv,
    ← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
  exact Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_jacobson
    (by rwa [hann]) ((Module.annihilator R R).ringJacobson_le_jacobson hx)

end TauCeti

namespace Module

open Ideal Pointwise _root_.IsLocalRing

end Module

namespace RingTheory.Sequence

/-- Over any commutative ring, the length of an `M`-regular sequence on a finite module `M` is at
most the dimension of the support of `M`. -/
theorem IsRegular.length_le_supportDim {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {rs : List R} (reg : IsRegular M rs) :
    (rs.length : WithBot ℕ∞) ≤ Module.supportDim R M := by
  induction rs generalizing M with
  | nil =>
    have := reg.nontrivial
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 (Module.supportDim_ne_bot_of_nontrivial R M)
    rw [← he]
    simp
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isRegular_cons_iff M r rs).1 reg
    have h2 := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes (M := M)
      (fun _ ↦ hr.notMem_of_mem_minimalPrimes)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (by gcongr; exact ih hrs : (rs.length : WithBot ℕ∞) + 1 ≤ _ + 1).trans h2

end RingTheory.Sequence
