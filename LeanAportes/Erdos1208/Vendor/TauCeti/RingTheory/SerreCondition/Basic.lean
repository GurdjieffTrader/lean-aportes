/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.SerreCondition.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/SerreCondition/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Stacks Project, Section 10.157](https://stacks.math.columbia.edu/tag/031O)
 -/
module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.CohenMacaulay.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.CohenMacaulay.Basic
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
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Module
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Localization.Module
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe u v

open IsLocalRing

namespace Module

variable (n : ℕ) (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` satisfies *Serre's condition* `(S_n)` if for every prime `p` of `R` the depth
of `M_p` over `R_p` is at least `min (n, dim Supp M_p)`. This is meant for finite modules over a
Noetherian ring. Since the zero module has depth `⊤`, primes outside the support impose nothing.
Stacks, Definition 10.157.1 (031P). -/
@[stacks 031P]
def SatisfiesSerreS : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    min (n : WithBot ℕ∞) (supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) ≤
      (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
        WithBot ℕ∞)

variable {n R M}

/-- Unfolds `Module.SatisfiesSerreS`. -/
theorem satisfiesSerreS_iff : SatisfiesSerreS n R M ↔ ∀ (p : Ideal R) [p.IsPrime],
    min (n : WithBot ℕ∞) (supportDim (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) ≤
      (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
        WithBot ℕ∞) :=
  Iff.rfl

/-- A finite module over a Noetherian ring satisfies `(S_n)` for every `n` if and only if its
localization at every prime is Cohen–Macaulay. -/
theorem forall_satisfiesSerreS_iff_forall_isCohenMacaulay [IsNoetherianRing R]
    [Module.Finite R M] :
    (∀ n, SatisfiesSerreS n R M) ↔ ∀ (p : Ideal R) [p.IsPrime],
      IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  refine ⟨fun h p _ ↦ ?_, fun h n p _ ↦ ?_⟩ <;>
    rcases subsingleton_or_nontrivial (LocalizedModule p.primeCompl M) with _ | _
  · exact isCohenMacaulay_of_subsingleton
  · -- The support of `M_p` has finite dimension, bounded by that of the Noetherian local `R_p`.
    obtain ⟨k, hk⟩ := exists_supportDim_eq_natCast (R := Localization.AtPrime p)
      (M := LocalizedModule p.primeCompl M)
    rw [isCohenMacaulay_iff_supportDim_le_depth, hk]
    simpa [hk] using h k p
  · rw [depth_eq_top_of_subsingleton]
    exact le_top
  · exact (min_le_right _ _).trans (h p).depth_eq.ge

end Module

namespace Ring

variable (n : ℕ) (R : Type u) [CommRing R]

variable {n R}

end Ring

namespace TauCeti

end TauCeti
