/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Ideal.Quotient.Operations` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Ideal/Quotient/Operations.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Module.SpanRank

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- If `I ≤ J` are ideals with `I` finitely generated, then `J.spanFinrank` is at most the sum
of the `spanFinrank`s of its image in `R ⧸ I` and `I`. For finitely generated `J`, this bounds
its number of generators; for non-finitely-generated `J`, `J.spanFinrank` is defined to be `0`.
This is the ideal form of `Submodule.spanFinrank_le_spanFinrank_map_mkQ_add_spanFinrank`. -/
theorem spanFinrank_le_spanFinrank_map_add_spanFinrank {I J : Ideal R} (hIJ : I ≤ J)
    (hI : I.FG) :
    J.spanFinrank ≤ (J.map (Quotient.mk I)).spanFinrank + I.spanFinrank := by
  have hmap : (J.map (Quotient.mk I)).restrictScalars R = Submodule.map I.mkQ J := by
    ext y
    simp [mem_map_iff_of_surjective _ Quotient.mk_surjective]
  have hrank : (Submodule.map I.mkQ J).spanFinrank = (J.map (Quotient.mk I)).spanFinrank := by
    rw [← hmap]
    exact Submodule.spanFinrank_restrictScalars_eq Quotient.mk_surjective _
  simpa [hrank] using
    Submodule.spanFinrank_le_spanFinrank_map_mkQ_add_spanFinrank hIJ hI

end Ideal

namespace MonoidHom

variable {H : Type*} [Monoid H] {A : Type*} [Ring A] (a : H →* RingAut A) (I : Ideal A)
  [I.IsTwoSided] (hI : ∀ h, I.map (a h : A →+* A) = I)

end MonoidHom

namespace TauCeti.Ideal.Quotient

end TauCeti.Ideal.Quotient
