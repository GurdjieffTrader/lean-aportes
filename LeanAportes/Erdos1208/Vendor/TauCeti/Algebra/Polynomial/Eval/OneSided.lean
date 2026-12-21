/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.Eval.OneSided` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/Eval/OneSided.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Chapters 2 and 10.
 -/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.LinearFactor
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Thom.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Data.Nat.Factorial.NatCast
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Sign

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Polynomial SignType Set Topology

namespace Polynomial

section Definitions

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The right-hand sign, computed from the derivative at the root multiplicity.
For a nonzero polynomial over an ordered field this is its first nonzero derivative.
The zero polynomial has sign zero. -/
noncomputable def derivSignRight (p : R[X]) (a : R) : SignType :=
  p.derivativeSign a (p.rootMultiplicity a)

/-- The left-hand sign is the right-hand sign corrected by multiplicity parity. -/
noncomputable def derivSignLeft (p : R[X]) (a : R) : SignType :=
  (-1) ^ p.rootMultiplicity a * p.derivSignRight a

/-- The derivative formula for the right-hand sign. -/
theorem derivSignRight_def (p : R[X]) (a : R) :
    p.derivSignRight a = sign ((derivative^[p.rootMultiplicity a] p).eval a) :=
  derivativeSign_def p a _

/-- The parity formula for the left-hand sign. -/
theorem derivSignLeft_def (p : R[X]) (a : R) :
    p.derivSignLeft a = (-1) ^ p.rootMultiplicity a * p.derivSignRight a := (rfl)

@[simp]
theorem derivSignRight_zero (a : R) : (0 : R[X]).derivSignRight a = 0 := by
  simp [derivSignRight_def]

@[simp]
theorem derivSignLeft_zero (a : R) : (0 : R[X]).derivSignLeft a = 0 := by
  simp [derivSignLeft_def]

section One

variable [ZeroLEOneClass R] [NeZero (1 : R)]

end One

/-- Away from a root, the right-hand sign is the sign of the value itself. -/
theorem derivSignRight_eq_sign_eval (p : R[X]) {a : R} (ha : p.eval a ≠ 0) :
    p.derivSignRight a = sign (p.eval a) := by
  simp [derivSignRight_def, rootMultiplicity_eq_zero ha]

/-- Away from a root, the left-hand sign is also the sign of the value. -/
theorem derivSignLeft_eq_sign_eval (p : R[X]) {a : R} (ha : p.eval a ≠ 0) :
    p.derivSignLeft a = sign (p.eval a) := by
  simp [derivSignLeft_def, rootMultiplicity_eq_zero ha, derivSignRight_eq_sign_eval p ha]

/-- Adding a multiple of a higher power of `X - C a` leaves the right-hand sign at `a` of a
nonzero polynomial unchanged. -/
theorem derivSignRight_add_eq_left_of_dvd {p q : R[X]} {a : R} (hp : p ≠ 0)
    (hq : (X - C a) ^ (p.rootMultiplicity a + 1) ∣ q) :
    (p + q).derivSignRight a = p.derivSignRight a := by
  have hq0 : (derivative^[p.rootMultiplicity a] q).eval a = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity
      (Nat.lt_of_succ_le ((le_rootMultiplicity_iff hq0).mpr hq))
  rw [derivSignRight_def, derivSignRight_def, rootMultiplicity_add_eq_left_of_dvd hp hq,
    iterate_map_add derivative, eval_add, hq0, add_zero]

end Definitions

section Transport

variable {R : Type*} [CommRing R] [LinearOrder R]

end Transport

section Neg

variable {R : Type*} [CommRing R] [LinearOrder R] [AddLeftMono R]

/-- Negation reverses the right-hand sign. -/
@[simp]
theorem derivSignRight_neg (p : R[X]) (a : R) :
    (-p).derivSignRight a = -p.derivSignRight a := by
  simp only [derivSignRight_def, rootMultiplicity_eq_natTrailingDegree, neg_comp,
    natTrailingDegree_neg, iterate_derivative_neg, eval_neg, Left.sign_neg]

end Neg

section Derivative

variable {R : Type*} [CommRing R] [LinearOrder R] [NoZeroDivisors R]

omit [NoZeroDivisors R] in
/-- If the factorial of the root multiplicity of `q` at `a` vanishes in `R`, the right-hand sign
of `q` at `a` is zero: the derivative of that order evaluates at `a` to the factorial times the
value of the residual factor, hence to zero. -/
theorem derivSignRight_eq_zero_of_natCast_factorial_eq_zero {q : R[X]} {a : R}
    (h : ((q.rootMultiplicity a).factorial : R) = 0) : q.derivSignRight a = 0 := by
  rw [derivSignRight_def, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, h, zero_mul,
    sign_zero]

/-- At a root, the derivative has the right-hand sign of the polynomial. -/
theorem derivSignRight_derivative_of_isRoot {p : R[X]} {a : R} (ha : p.IsRoot a) :
    p.derivative.derivSignRight a = p.derivSignRight a := by
  by_cases hp : p = 0
  · simp [hp]
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  by_cases hmR : (p.rootMultiplicity a : R) = 0
  · -- The factorial of the multiplicity vanishes, and the derivative has at least this multiplicity
    -- unless it is zero, so both signs are zero.
    have hzero (q : R[X]) (hq : p.rootMultiplicity a ≤ q.rootMultiplicity a) :
        q.derivSignRight a = 0 :=
      derivSignRight_eq_zero_of_natCast_factorial_eq_zero
        (Nat.cast_factorial_eq_zero_of_le hm hmR hq)
    rw [hzero p le_rfl]
    by_cases hd : p.derivative = 0
    · rw [hd, derivSignRight_zero]
    refine hzero _ ((le_rootMultiplicity_iff hd).2 ?_)
    obtain ⟨g, hg⟩ := p.pow_rootMultiplicity_dvd a
    generalize p.rootMultiplicity a = m at hmR hg ⊢
    rw [hg, derivative_mul, derivative_X_sub_C_pow, hmR, map_zero]
    simp
  rw [derivSignRight, derivSignRight, derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors ha
      (mem_nonZeroDivisors_of_ne_zero hmR), derivativeSign_derivative, Nat.sub_add_cancel hm]

end Derivative

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Removing the full root factor gives the same sign as the first nonzero derivative. -/
theorem derivSignRight_eq_sign_eval_divByMonic (p : R[X]) (a : R) :
    p.derivSignRight a = sign ((p /ₘ (X - C a) ^ p.rootMultiplicity a).eval a) := by
  rw [derivSignRight_def, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, sign_mul,
    sign_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]

/-- A one-sided sign vanishes exactly when the polynomial is zero. -/
@[simp]
theorem derivSignRight_eq_zero_iff (p : R[X]) (a : R) : p.derivSignRight a = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    rw [derivSignRight_eq_sign_eval_divByMonic, sign_eq_zero_iff] at h
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hp h
  · rintro rfl
    simp

@[simp]
theorem derivSignLeft_eq_zero_iff (p : R[X]) (a : R) : p.derivSignLeft a = 0 ↔ p = 0 := by
  rw [derivSignLeft_def, mul_eq_zero]
  simp

/-- A nonzero polynomial does not vanish where it has its right-hand sign. -/
theorem eval_ne_zero_of_sign_eq_derivSignRight {p : R[X]} (hp : p ≠ 0) {a x : R}
    (h : sign (p.eval x) = p.derivSignRight a) : p.eval x ≠ 0 := fun h0 => by
  rw [h0, sign_zero, eq_comm, derivSignRight_eq_zero_iff] at h
  exact hp h

/-- A nonzero polynomial does not vanish where it has its left-hand sign. -/
theorem eval_ne_zero_of_sign_eq_derivSignLeft {p : R[X]} (hp : p ≠ 0) {a x : R}
    (h : sign (p.eval x) = p.derivSignLeft a) : p.eval x ≠ 0 := fun h0 => by
  rw [h0, sign_zero, eq_comm, derivSignLeft_eq_zero_iff] at h
  exact hp h

/-- Multiplication multiplies right-hand signs, including when a factor is zero. -/
@[simp]
theorem derivSignRight_mul (p q : R[X]) (a : R) :
    (p * q).derivSignRight a = p.derivSignRight a * q.derivSignRight a := by
  simp only [derivSignRight_eq_sign_eval_divByMonic, eval_divByMonic_eq_trailingCoeff_comp,
    mul_comp, trailingCoeff_mul, sign_mul]

/-- Multiplication multiplies left-hand signs, including when a factor is zero. -/
@[simp]
theorem derivSignLeft_mul (p q : R[X]) (a : R) :
    (p * q).derivSignLeft a = p.derivSignLeft a * q.derivSignLeft a := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  simp only [derivSignLeft_def, rootMultiplicity_mul (mul_ne_zero hp hq), pow_add,
    derivSignRight_mul]
  ac_rfl

end OrderedRing

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The algebraic one-sided signs are realized on intervals immediately to the
left and right, including at multiple roots and for the zero polynomial. -/
theorem exists_derivSignLeft_derivSignRight (p : R[X]) (a : R) :
    ∃ l u, l < a ∧ a < u ∧
      (∀ x ∈ Ioo l a, sign (p.eval x) = p.derivSignLeft a) ∧
      (∀ x ∈ Ioo a u, sign (p.eval x) = p.derivSignRight a) := by
  by_cases hp : p = 0
  · subst p
    exact ⟨a - 1, a + 1, by simp, by simp, by simp, by simp⟩
  -- Use the order topology only to choose a root-free interval for the cofactor.
  let : TopologicalSpace R := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  let q := p /ₘ (X - C a) ^ p.rootMultiplicity a
  have hq : q.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hp
  have hc : ContinuousAt (fun x : R => sign (q.eval x)) a :=
    (continuousAt_sign_of_ne_zero hq).comp (x := a) q.continuousAt
  have he : ∀ᶠ x in nhds a, sign (q.eval x) = sign (q.eval a) :=
    hc.eventually ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
  obtain ⟨l, u, ⟨hla, hau⟩, hlu⟩ := he.exists_Ioo_subset
  have hs : sign (q.eval a) = p.derivSignRight a :=
    (derivSignRight_eq_sign_eval_divByMonic p a).symm
  have hf (x : R) : sign (p.eval x) =
      sign (x - a) ^ p.rootMultiplicity a * sign (q.eval x) := by
    conv_lhs => rw [← p.pow_mul_divByMonic_rootMultiplicity_eq a]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sign_mul, sign_pow, q]
  refine ⟨l, u, hla, hau, ?_, ?_⟩
  · intro x hx
    rw [hf, sign_neg (sub_neg.mpr hx.2), hlu ⟨hx.1, hx.2.trans hau⟩, hs,
      derivSignLeft_def]
  · intro x hx
    rw [hf, sign_pos (sub_pos.mpr hx.1), one_pow, one_mul,
      hlu ⟨hla.trans hx.1, hx.2⟩, hs]

end OrderedField

end Polynomial

namespace List

open Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A uniform interval immediately to the right of `a` on which every polynomial of a list
has its right-hand sign at `a`. -/
theorem exists_signs_right (cs : List R[X]) (a : R) :
    ∃ u, a < u ∧ ∀ p ∈ cs, ∀ x ∈ Ioo a u, sign (p.eval x) = p.derivSignRight a := by
  -- Use the order topology only to combine the finitely many right-hand intervals.
  let : TopologicalSpace R := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  have he : ∀ᶠ x in 𝓝[>] a, ∀ p ∈ cs, sign (p.eval x) = p.derivSignRight a := by
    refine cs.finite_toSet.eventually_all.mpr fun p _ => ?_
    obtain ⟨-, u, -, hau, -, hu⟩ := p.exists_derivSignLeft_derivSignRight a
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT hau) hu
  obtain ⟨u, hau, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨u, hau, fun p hp x hx => hu hx p hp⟩

/-- A uniform interval immediately to the left of `a` on which every polynomial of a list
has its left-hand sign at `a`. -/
theorem exists_signs_left (cs : List R[X]) (a : R) :
    ∃ l, l < a ∧ ∀ p ∈ cs, ∀ x ∈ Ioo l a, sign (p.eval x) = p.derivSignLeft a := by
  -- Use the order topology only to combine the finitely many left-hand intervals.
  let : TopologicalSpace R := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  have he : ∀ᶠ x in 𝓝[<] a, ∀ p ∈ cs, sign (p.eval x) = p.derivSignLeft a := by
    refine cs.finite_toSet.eventually_all.mpr fun p _ => ?_
    obtain ⟨l, -, hla, -, hl, -⟩ := p.exists_derivSignLeft_derivSignRight a
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT hla) hl
  obtain ⟨l, hla, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  exact ⟨l, hla, fun p hp x hx => hl hx p hp⟩

end List
