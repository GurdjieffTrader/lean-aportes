/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Ideal.Quotient.IsPrincipal` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Ideal/Quotient/IsPrincipal.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nakayama

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Ideal

variable {R : Type*} [CommRing R]

/-- Let `x` be an element of the Jacobson radical of `R` and `𝔮 ⊆ (x)` a finitely generated prime
ideal not containing `x`. Then `𝔮 = 0`. -/
theorem Ideal.IsPrime.eq_bot_of_le_span_singleton {q : Ideal R} (hq : q.IsPrime) (hfg : q.FG)
    {x : R} (hx : x ∈ (⊥ : Ideal R).jacobson) (hxq : x ∉ q) (hle : q ≤ span {x}) : q = ⊥ := by
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson (span {x}) q hfg (fun y hy ↦ ?_)
    ((span_singleton_le_iff_mem _).mpr (by simpa only [Ideal.jacobson_bot] using hx))
  obtain ⟨z, rfl⟩ := mem_span_singleton'.mp (hle hy)
  have hz : z ∈ q := (hq.mem_or_mem hy).resolve_right hxq
  rw [mul_comm, ← smul_eq_mul]
  exact Submodule.smul_mem_smul (mem_span_singleton_self x) hz
