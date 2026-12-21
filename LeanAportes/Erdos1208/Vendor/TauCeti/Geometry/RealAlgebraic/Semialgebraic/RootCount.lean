/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.RootCount` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/RootCount.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapters 4 and 10 (root counting by signed subresultants and uniform sign
descriptions).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.RealClosed.RootsBelow
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.MvPolynomial.Rename
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Reductum
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Polynomial Set

namespace TauCeti

section CommRing

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- The parameters at which a polynomial family specializes to zero form a semialgebraic set. -/
theorem isSemialgebraic_setOf_map_eval_eq_zero (P : (MvPolynomial σ R)[X]) :
    IsSemialgebraic {x : σ → R | P.map (MvPolynomial.eval x) = 0} := by
  simpa [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff] using
    isSemialgebraic_setOf_forall_coeff_eq_zero P univ

/-- The parameters at which the specialization of a polynomial family has degree at most `d` form
a semialgebraic set. -/
theorem isSemialgebraic_setOf_natDegree_map_eval_le (P : (MvPolynomial σ R)[X]) (d : ℕ) :
    IsSemialgebraic {x : σ → R | (P.map (MvPolynomial.eval x)).natDegree ≤ d} := by
  simpa [natDegree_le_iff_coeff_eq_zero] using isSemialgebraic_setOf_forall_coeff_eq_zero P (Ioi d)

/-- The parameters at which the specialization of a polynomial family has degree exactly `d` form
a semialgebraic set. The zero specializations have degree `0`. -/
theorem isSemialgebraic_setOf_natDegree_map_eval_eq (P : (MvPolynomial σ R)[X]) (d : ℕ) :
    IsSemialgebraic {x : σ → R | (P.map (MvPolynomial.eval x)).natDegree = d} := by
  cases d with
  | zero => simpa using isSemialgebraic_setOf_natDegree_map_eval_le P 0
  | succ d =>
    convert (isSemialgebraic_setOf_natDegree_map_eval_le P (d + 1)).sdiff
      (isSemialgebraic_setOf_natDegree_map_eval_le P d) using 1
    ext x
    simp only [mem_ofPred_eq, mem_sdiff]
    omega

end CommRing

section RealClosed

variable {σ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Uniform root count.** The parameters at which the specialization of a polynomial family has
exactly `k` distinct roots form a semialgebraic set. A zero specialization has no roots in
`Polynomial.roots`, so it counts towards `k = 0`; the zero specializations themselves form the
semialgebraic set of `TauCeti.isSemialgebraic_setOf_map_eval_eq_zero`. -/
theorem isSemialgebraic_setOf_card_roots_map_eval (P : (MvPolynomial σ R)[X]) (k : ℕ) :
    IsSemialgebraic {x : σ → R | (P.map (MvPolynomial.eval x)).roots.toFinset.card = k} := by
  -- The signed principal subresultant coefficients of the reductum below `d + 1` and its
  -- derivative, at the formal degrees `d` and `d - 1`.
  set s : ℕ → ℕ → MvPolynomial σ R := fun d =>
    signedPsc (P.reductum (d + 1)) (derivative (P.reductum (d + 1))) d (d - 1)
  have hcount (x : σ → R) {d : ℕ} (hd : (P.map (MvPolynomial.eval x)).natDegree = d) :
      ((P.map (MvPolynomial.eval x)).roots.toFinset.card : ℤ) =
        (((List.range (d + 1)).reverse.map (s d)).map
          (MvPolynomial.eval x)).permanencesMinusVariations := by
    rw [card_roots_toFinset_eq_permanencesMinusVariations_signedPsc, natDegree_derivative, hd]
    have hP : P.map (MvPolynomial.eval x) = (P.reductum (d + 1)).map (MvPolynomial.eval x) := by
      rw [← hd, map_reductum_natDegree_map_add_one]
    have hs : signedPsc ((P.reductum (d + 1)).map (MvPolynomial.eval x))
        ((derivative (P.reductum (d + 1))).map (MvPolynomial.eval x)) d (d - 1) =
          fun j => MvPolynomial.eval x (s d j) :=
      funext fun j => signedPsc_map_map _ _ _ _ _ _
    rw [hP, derivative_map, hs, List.map_map, Function.comp_def]
  have : {x : σ → R | (P.map (MvPolynomial.eval x)).roots.toFinset.card = k} =
      ⋃ d ∈ Iic P.natDegree, {x | (P.map (MvPolynomial.eval x)).natDegree = d} ∩
        {x | (((List.range (d + 1)).reverse.map (s d)).map
          (MvPolynomial.eval x)).permanencesMinusVariations = k} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Iic, exists_prop]
    constructor
    · intro h
      refine ⟨_, natDegree_map_le, rfl, ?_⟩
      rw [← hcount x rfl, h]
    · rintro ⟨d, -, hd, h⟩
      exact_mod_cast (hcount x hd).trans h
  rw [this]
  exact .biUnion (finite_Iic _) fun d _ => (isSemialgebraic_setOf_natDegree_map_eval_eq P d).inter
    (isSemialgebraic_setOf_permanencesMinusVariations_eval _ _)

/-- **Uniform count of the roots below a point.** For polynomials `P` and `T`, the parameters `x`
at which the specialization of `P` has exactly `k` distinct roots below `T(x)` form a semialgebraic
set. A zero specialization has no roots in `Polynomial.roots`, so it counts towards `k = 0`. -/
theorem isSemialgebraic_setOf_card_roots_map_eval_lt (P : (MvPolynomial σ R)[X])
    (T : MvPolynomial σ R) (k : ℕ) :
    IsSemialgebraic
      {x : σ → R | {r ∈ (P.map (MvPolynomial.eval x)).roots.toFinset |
        r < MvPolynomial.eval x T}.card = k} := by
  classical
  -- The roots of the specialization below `T(x)` are counted by the roots of the specialization
  -- of `P.comp (C T - X ^ 2)` and by whether `T(x)` is itself a root.
  set Q := P.comp (C T - X ^ 2)
  have hQ (x : σ → R) : Q.map (MvPolynomial.eval x) =
      (P.map (MvPolynomial.eval x)).comp (C (MvPolynomial.eval x T) - X ^ 2) := by
    simp [Q, Polynomial.map_comp]
  -- Zero specializations count towards `k = 0` only; elsewhere the count is read off from the
  -- root count of the specialization of `Q` and whether `T(x)` is a root.
  have : {x : σ → R | {r ∈ (P.map (MvPolynomial.eval x)).roots.toFinset |
        r < MvPolynomial.eval x T}.card = k} =
      {x | P.map (MvPolynomial.eval x) = 0 ∧ k = 0} ∪
        {x | P.map (MvPolynomial.eval x) = 0}ᶜ ∩
          ({x | MvPolynomial.eval x (P.eval T) = 0} ∩
              {x | (Q.map (MvPolynomial.eval x)).roots.toFinset.card = 2 * k + 1} ∪
            {x | MvPolynomial.eval x (P.eval T) ≠ 0} ∩
              {x | (Q.map (MvPolynomial.eval x)).roots.toFinset.card = 2 * k}) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases h0 : P.map (MvPolynomial.eval x) = 0
    · simp [h0, eq_comm]
    have hroot : (P.map (MvPolynomial.eval x)).IsRoot (MvPolynomial.eval x T) ↔
        MvPolynomial.eval x (P.eval T) = 0 := by
      rw [IsRoot.def, eval_map_apply]
    rw [hQ, card_roots_toFinset_comp_C_sub_X_sq h0]
    by_cases hr : MvPolynomial.eval x (P.eval T) = 0
    · simp only [h0, hr, hroot.mpr hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq, not_true_eq_false, or_false]
      omega
    · simp only [h0, hr, mt hroot.mp hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq]
      omega
  have hZ := isSemialgebraic_setOf_map_eval_eq_zero P
  rw [this]
  refine .union ?_ (hZ.compl.inter
    (((isSemialgebraic_eval_eq_zero _).inter (isSemialgebraic_setOf_card_roots_map_eval Q _)).union
      ((isSemialgebraic_eval_ne_zero _).inter (isSemialgebraic_setOf_card_roots_map_eval Q _))))
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hZ
  · simp [hk]

variable {n : ℕ}

end RealClosed

end TauCeti
