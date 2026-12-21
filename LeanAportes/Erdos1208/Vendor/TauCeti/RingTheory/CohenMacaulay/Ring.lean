/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.CohenMacaulay.Ring` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/CohenMacaulay/Ring.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Stacks Project, Definition 10.103.12 (Tag 0AAH).
* Stacks Project, Lemma 10.103.11 (Tag 0AAG).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.SerreCondition.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Localization.Module
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe u v

namespace TauCeti.Ring

/-- A commutative ring is *Cohen–Macaulay* if it is Noetherian and its localization at every
prime is Cohen–Macaulay over itself. Stacks, Definition 10.103.12 (0AAH). -/
@[stacks 0AAH]
class IsCohenMacaulay (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  isCohenMacaulay_localization (p : Ideal R) [p.IsPrime] :
    Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p)

variable {R : Type u} [CommRing R]

/-- Cohen–Macaulayness includes Noetherianity and the local condition at every prime. -/
theorem isCohenMacaulay_iff :
    IsCohenMacaulay R ↔ IsNoetherianRing R ∧ ∀ (p : Ideal R) [p.IsPrime],
      Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
  ⟨fun h ↦ ⟨inferInstance, h.isCohenMacaulay_localization⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- A Noetherian ring is Cohen–Macaulay exactly when all its prime localizations are. -/
theorem isCohenMacaulay_iff_forall_localization [IsNoetherianRing R] :
    IsCohenMacaulay R ↔ ∀ (p : Ideal R) [p.IsPrime],
      Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  rw [isCohenMacaulay_iff, and_iff_right (inferInstance : IsNoetherianRing R)]

/-- A Noetherian ring is Cohen–Macaulay exactly when it satisfies `(S_n)` for every `n`. -/
theorem isCohenMacaulay_iff_forall_satisfiesSerreS [IsNoetherianRing R] :
    IsCohenMacaulay R ↔ ∀ n, Module.SatisfiesSerreS n R R := by
  rw [isCohenMacaulay_iff_forall_localization]
  refine Iff.trans ?_
    (Module.forall_satisfiesSerreS_iff_forall_isCohenMacaulay (R := R) (M := R)).symm
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
  exact (LocalizedModule.equivLocalization p.primeCompl).isCohenMacaulay_iff.symm

/-- Every localization of a Cohen–Macaulay ring is Cohen–Macaulay. -/
theorem IsCohenMacaulay.of_isLocalization [IsCohenMacaulay R]
    (M : Submonoid R) (S : Type v) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsCohenMacaulay S := by
  have := IsLocalization.isNoetherianRing M S inferInstance
  exact isCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦
    (isCohenMacaulay_iff_forall_satisfiesSerreS.mp ‹IsCohenMacaulay R› n).localization M S
      (Algebra.linearMap R S)

/-- The canonical localization of a Cohen–Macaulay ring is Cohen–Macaulay. -/
instance IsCohenMacaulay.localization [IsCohenMacaulay R] (M : Submonoid R) :
    IsCohenMacaulay (Localization M) :=
  IsCohenMacaulay.of_isLocalization M _

/-- Regular rings are Cohen–Macaulay. -/
instance (priority := low) IsCohenMacaulay.of_isRegularRing [IsRegularRing R] :
    IsCohenMacaulay R where
  isCohenMacaulay_localization _ := TauCeti.IsRegularLocalRing.isCohenMacaulay

end TauCeti.Ring
