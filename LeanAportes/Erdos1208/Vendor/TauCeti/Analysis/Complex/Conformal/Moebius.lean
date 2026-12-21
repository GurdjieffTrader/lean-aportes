/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Moebius` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Moebius.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Metric Set
open scoped ComplexConjugate

/-- The standard Moebius factor of the unit disc sending `a` to `0`. -/
noncomputable def unitDiscMoebius (a z : Complex.UnitDisc) : Complex.UnitDisc :=
  Complex.UnitDisc.mk
    (((z : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ)))
    (by
      have h := pseudoHyperbolicExpr_lt_one_unitDisc z a
      rw [pseudoHyperbolicExpr_def] at h
      simpa using h)

/-- The defining formula for the unit-disc Moebius factor. -/
@[simp, norm_cast]
lemma coe_unitDiscMoebius (a z : Complex.UnitDisc) :
    (unitDiscMoebius a z : ℂ) =
      ((z : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ)) :=
  by simp [unitDiscMoebius]

/-- The scalar unit-disc Moebius formula maps the open unit disc to itself. -/
lemma mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo
      (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, ← pseudoHyperbolicExpr_def]
  exact
    pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (by simpa only [mem_ball_zero_iff] using hz) ha

/-- The scalar Moebius formula with center of norm less than one is holomorphic on the unit disc. -/
lemma differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ
      (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) := by
  intro z hz
  have hden :
      1 - (starRingEnd ℂ) a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le ha
  have hnum :
      DifferentiableWithinAt ℂ (fun z : ℂ => z - a) (ball (0 : ℂ) 1) z :=
    differentiableWithinAt_id.sub (differentiableWithinAt_const (c := a))
  have hden_diff :
      DifferentiableWithinAt ℂ
        (fun z : ℂ => 1 - (starRingEnd ℂ) a * z) (ball (0 : ℂ) 1) z :=
    (differentiableWithinAt_const (c := (1 : ℂ))).sub
      ((differentiableWithinAt_const (c := (starRingEnd ℂ) a)).mul
        differentiableWithinAt_id)
  exact hnum.div hden_diff hden

private lemma unitDiscMoebius_neg_apply_unitDiscMoebius_apply_scalar {a z : ℂ}
    (hden : 1 - (starRingEnd ℂ) a * z ≠ 0)
    (hnorm : 1 - (starRingEnd ℂ) a * a ≠ 0) :
    (((z - a) / (1 - (starRingEnd ℂ) a * z) + a) /
        (1 + (starRingEnd ℂ) a * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) = z := by
  have hden₂_eq :
      1 + (starRingEnd ℂ) a * ((z - a) / (1 - (starRingEnd ℂ) a * z)) =
        (1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) := by
    field_simp [hden]
    ring
  have hden_comm : 1 - z * (starRingEnd ℂ) a ≠ 0 := by
    simpa [mul_comm] using hden
  have hnorm_comm : 1 - a * (starRingEnd ℂ) a ≠ 0 := by
    simpa [mul_comm] using hnorm
  rw [hden₂_eq]
  field_simp [hden_comm, hnorm_comm]
  ring_nf

private lemma unitDiscMoebius_neg_apply_unitDiscMoebius_apply (a z : Complex.UnitDisc) :
    unitDiscMoebius (-a) (unitDiscMoebius a z) = z := by
  ext
  have hden₁ :
      1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_unitDisc z a
  have hnorm :
      1 - (starRingEnd ℂ) (a : ℂ) * (a : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_unitDisc a a
  simp only [coe_unitDiscMoebius, Complex.UnitDisc.coe_neg, map_neg]
  simpa [sub_neg_eq_add] using
    unitDiscMoebius_neg_apply_unitDiscMoebius_apply_scalar hden₁ hnorm

/-- The inverse of the unit-disc Moebius factor centered at `a` is the factor centered at `-a`. -/
@[simp]
lemma unitDiscMoebius_neg_comp_unitDiscMoebius (a : Complex.UnitDisc) :
    unitDiscMoebius (-a) ∘ unitDiscMoebius a = id := by
  funext z
  exact unitDiscMoebius_neg_apply_unitDiscMoebius_apply a z

/-- The scalar unit-disc Moebius formula centered at `-a` is a left inverse for the scalar
formula centered at `a` on the open unit disc. -/
lemma leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    LeftInvOn
      (fun z : ℂ => (z - (-a)) / (1 - (starRingEnd ℂ) (-a) * z))
      (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) := by
  intro z hz
  have hz_norm : ‖z‖ < 1 := by
    simpa [mem_ball_zero_iff] using hz
  have h := congrArg (fun u : Complex.UnitDisc => (u : ℂ))
    (congr_fun (unitDiscMoebius_neg_comp_unitDiscMoebius (Complex.UnitDisc.mk a ha))
      (Complex.UnitDisc.mk z hz_norm))
  simpa [coe_unitDiscMoebius, Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_mk, map_neg,
    neg_mul, sub_neg_eq_add] using h

end TauCeti
