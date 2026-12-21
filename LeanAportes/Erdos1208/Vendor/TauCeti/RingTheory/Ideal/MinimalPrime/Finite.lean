/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Ideal.MinimalPrime.Finite` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Ideal/MinimalPrime/Finite.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Operations

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Ideal

/-- Let `P` be a minimal prime over an ideal `I` with finitely many minimal primes. Then there is
an element `g ∉ P` such that every prime `q` over `I` with `g ∉ q` contains `P`. -/
theorem exists_notMem_forall_le_of_mem_minimalPrimes {A : Type*} [CommSemiring A] (I : Ideal A)
    (hfin : I.minimalPrimes.Finite) {P : Ideal A} (hP : P ∈ I.minimalPrimes) :
    ∃ g ∉ P, ∀ q : Ideal A, q.IsPrime → I ≤ q → g ∉ q → P ≤ q := by
  classical
  -- The intersection of the other minimal primes is not contained in `P`.
  obtain ⟨g, hg, hgP⟩ : ∃ g ∈ (hfin.toFinset.erase P).inf id, g ∉ P := by
    by_contra! hle
    obtain ⟨Q, hQ, hQP⟩ := hP.1.1.inf_le'.mp hle
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact hQ.1 (le_antisymm hQP (hP.2 hQ.2.1 hQP))
  refine ⟨g, hgP, fun q hq hIq hgq ↦ ?_⟩
  -- Every prime `q` contains a minimal prime `Q`, and `g ∉ q` forces `Q = P`.
  obtain ⟨Q, hQ, hQq⟩ := exists_minimalPrimes_le hIq
  obtain rfl | hQP := eq_or_ne Q P
  · exact hQq
  · have hQs : Q ∈ hfin.toFinset.erase P := by simpa using ⟨hQP, hQ⟩
    exact absurd (hQq (Finset.inf_le (f := id) hQs hg)) hgq

end Ideal
