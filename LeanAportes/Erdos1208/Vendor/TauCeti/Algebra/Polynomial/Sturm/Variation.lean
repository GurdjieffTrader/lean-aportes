/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.Sturm.Variation` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/Sturm/Variation.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Sturm.Signs

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti.Sturm

open _root_.Polynomial

variable {K : Type*} [Field K] [LinearOrder K]

/-- Evaluation of the first entry gives the recursion for Sturm variations. -/
private theorem signVariationsAt_sturmSeq_cons {p : K[X]} (hp : p ≠ 0) (q : K[X]) (x : K) :
    signVariationsAt (sturmSeq p q) x =
      (p.eval x :: (sturmSeq q (-p % q)).map (fun r => r.eval x)).signVariations := by
  simp only [signVariationsAt_def, sturmSeq_cons hp, List.map_cons]

/-- When the first two evaluations are nonzero, a Sturm variation step adds
one exactly when their signs differ. -/
theorem signVariationsAt_sturmSeq_eq_add_of_eval_ne_zero {p q : K[X]} {x : K}
    (hp : p.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    signVariationsAt (sturmSeq p q) x = signVariationsAt (sturmSeq q (-p % q)) x +
      (if SignType.sign (p.eval x) = SignType.sign (q.eval x) then 0 else 1) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  rw [signVariationsAt_sturmSeq_cons hp0, signVariationsAt_sturmSeq_cons hq0, sturmSeq_cons hq0,
    List.map_cons, List.signVariations_cons_cons_of_ne_zero _ hp hq]

end TauCeti.Sturm
