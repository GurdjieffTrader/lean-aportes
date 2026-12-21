/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Projection.Collins` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Projection/Collins.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, Lecture Notes in Computer Science 33 (1975), 134–183.
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapters 5 and 11.
* D. Jovanović, *Solving Non-Linear Arithmetic*, dissertation, New York University, 2012,
  Definition 2.5 and Theorem 2.6.
 -/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.MvPolynomial.Equiv
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Reductum
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Subresultant.GCD
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Degree.Map
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Derivative
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Roots

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Polynomial

namespace Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Collins projection of a finite family of polynomials. With `T` the set of all reducta of
members of `F`, it consists of all coefficients of members of `T`, and the principal
subresultant coefficients of `(r, r.derivative)` and of `(r, s)` for `r, s ∈ T`, at the actual
degrees of these polynomials and at every index through the smaller degree. -/
noncomputable def collinsProjection (F : Finset R[X]) : Finset R := by
  classical
  let T := F.biUnion reducta
  exact (T.biUnion fun r ↦ (range (r.natDegree + 1)).image r.coeff) ∪
    (T.biUnion fun r ↦ (range (min r.natDegree r.derivative.natDegree + 1)).image
      (psc r r.derivative r.natDegree r.derivative.natDegree)) ∪
    T.biUnion fun r ↦ T.biUnion fun s ↦ (range (min r.natDegree s.natDegree + 1)).image
      (psc r s r.natDegree s.natDegree)

/-- The elements of the Collins projection: coefficients of reducta, principal subresultant
coefficients of a reductum and its derivative, and principal subresultant coefficients of two
reducta, all at actual degrees. -/
theorem mem_collinsProjection {F : Finset R[X]} {a : R} :
    a ∈ F.collinsProjection ↔
      (∃ p ∈ F, ∃ r ∈ p.reducta, ∃ i ≤ r.natDegree, r.coeff i = a) ∨
      (∃ p ∈ F, ∃ r ∈ p.reducta, ∃ j ≤ min r.natDegree r.derivative.natDegree,
        psc r r.derivative r.natDegree r.derivative.natDegree j = a) ∨
      ∃ p ∈ F, ∃ r ∈ p.reducta, ∃ q ∈ F, ∃ s ∈ q.reducta, ∃ j ≤ min r.natDegree s.natDegree,
        psc r s r.natDegree s.natDegree j = a := by
  classical
  simp only [collinsProjection, mem_union, mem_biUnion, mem_image, mem_range, Nat.lt_succ_iff,
    or_assoc]
  grind

/-- Every coefficient of a reductum of a member of the family, up to its degree, lies in the
Collins projection. -/
theorem coeff_mem_collinsProjection {F : Finset R[X]} {p r : R[X]} (hp : p ∈ F)
    (hr : r ∈ p.reducta) {i : ℕ} (hi : i ≤ r.natDegree) : r.coeff i ∈ F.collinsProjection :=
  mem_collinsProjection.2 <| Or.inl ⟨p, hp, r, hr, i, hi, rfl⟩

/-- The principal subresultant coefficients of a reductum of a member of the family and its
derivative, at their actual degrees, lie in the Collins projection. -/
theorem psc_derivative_mem_collinsProjection {F : Finset R[X]} {p r : R[X]} (hp : p ∈ F)
    (hr : r ∈ p.reducta) {j : ℕ} (hj : j ≤ min r.natDegree r.derivative.natDegree) :
    psc r r.derivative r.natDegree r.derivative.natDegree j ∈ F.collinsProjection :=
  mem_collinsProjection.2 <| Or.inr <| Or.inl ⟨p, hp, r, hr, j, hj, rfl⟩

/-- The principal subresultant coefficients of two reducta of members of the family, at their
actual degrees, lie in the Collins projection. -/
theorem psc_mem_collinsProjection {F : Finset R[X]} {p q r s : R[X]} (hp : p ∈ F)
    (hr : r ∈ p.reducta) (hq : q ∈ F) (hs : s ∈ q.reducta) {j : ℕ}
    (hj : j ≤ min r.natDegree s.natDegree) :
    psc r s r.natDegree s.natDegree j ∈ F.collinsProjection :=
  mem_collinsProjection.2 <| Or.inr <| Or.inr ⟨p, hp, r, hr, q, hq, s, hs, j, hj, rfl⟩

section MvPolynomial

variable {n : ℕ} [DecidableEq (MvPolynomial (Fin n) S)] [DecidableEq (MvPolynomial (Fin n) R)[X]]
  [DecidableEq (MvPolynomial (Fin n) S)[X]]

end MvPolynomial

section Invariance

section

variable {A B : Type*} [Semiring A] [Semiring B] {φ : R →+* A} {ψ : R →+* B} {F : Finset R[X]}
  {p q : R[X]}

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then a member of the
family is nullified by `φ` exactly when it is nullified by `ψ`. -/
theorem map_eq_zero_iff_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    p.map φ = 0 ↔ p.map ψ = 0 :=
  map_eq_zero_iff_of_map_coeff_eq_zero_iff fun _ hi ↦
    h _ (coeff_mem_collinsProjection hp p.self_mem_reducta hi)

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then every member of
the family has the same degree after either specialization. -/
theorem natDegree_map_eq_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    (p.map φ).natDegree = (p.map ψ).natDegree :=
  natDegree_map_eq_of_map_coeff_eq_zero_iff fun _ hi ↦
    h _ (coeff_mem_collinsProjection hp p.self_mem_reducta hi)

/-- A single reductum of a member of the family specializes to the member under both `φ` and `ψ`,
and its own degree is the specialized degree under each of them. -/
private theorem exists_mem_reducta_map_eq_and_map_eq
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    ∃ r ∈ p.reducta, r.natDegree = (p.map φ).natDegree ∧ r.natDegree = (p.map ψ).natDegree ∧
      r.map φ = p.map φ ∧ r.map ψ = p.map ψ := by
  have hdeg := natDegree_map_eq_of_collinsProjection h hp
  refine ⟨_, p.reductum_mem_reducta _, natDegree_reductum_natDegree_map_add_one φ p, ?_,
    map_reductum_natDegree_map_add_one φ p, ?_⟩ <;> rw [hdeg]
  exacts [natDegree_reductum_natDegree_map_add_one ψ p, map_reductum_natDegree_map_add_one ψ p]

end

variable {A B : Type*} [CommRing A] [CommRing B] {φ : R →+* A} {ψ : R →+* B} {F : Finset R[X]}
  {p q : R[X]}

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for two members
of the family the principal subresultant coefficients of their specializations, at the
specialized degrees, vanish at the same indices. -/
theorem psc_map_eq_zero_iff_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) (hq : q ∈ F) {j : ℕ}
    (hj : j ≤ min (p.map φ).natDegree (q.map φ).natDegree) :
    psc (p.map φ) (q.map φ) (p.map φ).natDegree (q.map φ).natDegree j = 0 ↔
      psc (p.map ψ) (q.map ψ) (p.map ψ).natDegree (q.map ψ).natDegree j = 0 := by
  obtain ⟨r, hrT, hrφd, hrψd, hrφ, hrψ⟩ := exists_mem_reducta_map_eq_and_map_eq h hp
  obtain ⟨s, hsT, hsφd, hsψd, hsφ, hsψ⟩ := exists_mem_reducta_map_eq_and_map_eq h hq
  have hc := psc_mem_collinsProjection hp hrT hq hsT (j := j) (by rwa [hrφd, hsφd])
  -- Both sides are the images under `φ` and `ψ` of the projection element `hc`, since `r` and
  -- `s` specialize to `p` and `q` with the same degrees.
  have eφ : φ (psc r s r.natDegree s.natDegree j) =
      psc (p.map φ) (q.map φ) (p.map φ).natDegree (q.map φ).natDegree j := by
    simp only [← psc_map_map, hrφ, hsφ, hrφd, hsφd]
  have eψ : ψ (psc r s r.natDegree s.natDegree j) =
      psc (p.map ψ) (q.map ψ) (p.map ψ).natDegree (q.map ψ).natDegree j := by
    simp only [← psc_map_map, hrψ, hsψ, hrψd, hsψd]
  rw [← eφ, ← eψ]
  exact h _ hc

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for a member of
the family the principal subresultant coefficients of its specialization and their derivative,
at the specialized degrees, vanish at the same indices. The targets are additively torsion-free,
so that the derivative of a specialization has the expected degree. -/
theorem psc_map_derivative_eq_zero_iff_of_collinsProjection [HasUniqueDiv A]
    [HasUniqueDiv B] (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F)
    {j : ℕ} (hj : j ≤ min (p.map φ).natDegree (p.map φ).derivative.natDegree) :
    psc (p.map φ) (p.map φ).derivative (p.map φ).natDegree (p.map φ).derivative.natDegree j = 0 ↔
      psc (p.map ψ) (p.map ψ).derivative (p.map ψ).natDegree
        (p.map ψ).derivative.natDegree j = 0 := by
  obtain ⟨r, hrT, hrφd, hrψd, hrφ, hrψ⟩ := exists_mem_reducta_map_eq_and_map_eq h hp
  -- Over torsion-free targets, `r` keeps its derivative degree under both specializations.
  have hrφd' : r.derivative.natDegree = (p.map φ).derivative.natDegree := by
    rw [← hrφ, derivative_map, natDegree_map_derivative_eq_of_natDegree_map_eq (hrφ ▸ hrφd.symm)]
  have hrψd' : r.derivative.natDegree = (p.map ψ).derivative.natDegree := by
    rw [← hrψ, derivative_map, natDegree_map_derivative_eq_of_natDegree_map_eq (hrψ ▸ hrψd.symm)]
  have hc := psc_derivative_mem_collinsProjection hp hrT (j := j) (by rwa [hrφd, hrφd'])
  -- Both sides are the images under `φ` and `ψ` of the projection element `hc`.
  have eφ : φ (psc r r.derivative r.natDegree r.derivative.natDegree j) =
      psc (p.map φ) (p.map φ).derivative (p.map φ).natDegree
        (p.map φ).derivative.natDegree j := by
    simp only [← psc_map_map, ← derivative_map, hrφ, hrφd, hrφd']
  have eψ : ψ (psc r r.derivative r.natDegree r.derivative.natDegree j) =
      psc (p.map ψ) (p.map ψ).derivative (p.map ψ).natDegree
        (p.map ψ).derivative.natDegree j := by
    simp only [← psc_map_map, ← derivative_map, hrψ, hrψd, hrψd']
  rw [← eφ, ← eψ]
  exact h _ hc

end Invariance

section Field

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] {φ : R →+* K}
  {ψ : R →+* L} {F : Finset R[X]} {p q : R[X]}

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for any two
members of the family the gcds of their specializations have the same degree. -/
theorem natDegree_gcd_map_eq_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) (hq : q ∈ F) :
    (EuclideanDomain.gcd (p.map φ) (q.map φ)).natDegree =
      (EuclideanDomain.gcd (p.map ψ) (q.map ψ)).natDegree := by
  rcases eq_or_ne (p.map ψ) 0 with hp0 | hp0
  · rw [hp0, (map_eq_zero_iff_of_collinsProjection h hp).2 hp0, EuclideanDomain.gcd_zero_left,
      EuclideanDomain.gcd_zero_left, natDegree_map_eq_of_collinsProjection h hq]
  rcases eq_or_ne (q.map ψ) 0 with hq0 | hq0
  · rw [hq0, (map_eq_zero_iff_of_collinsProjection h hq).2 hq0, EuclideanDomain.gcd_zero_right,
      EuclideanDomain.gcd_zero_right, natDegree_map_eq_of_collinsProjection h hp]
  refine natDegree_gcd_eq_of_psc_eq_zero_iff hp0 hq0 fun j hj => ?_
  refine psc_map_eq_zero_iff_of_collinsProjection h hp hq ?_
  rwa [natDegree_map_eq_of_collinsProjection h hp, natDegree_map_eq_of_collinsProjection h hq]

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for every member
of the family the gcd of its specialization with its derivative has the same degree under both
specializations. The targets are additively torsion-free. -/
theorem natDegree_gcd_map_derivative_eq_of_collinsProjection [HasUniqueDiv K]
    [HasUniqueDiv L]
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    (EuclideanDomain.gcd (p.map φ) (p.map φ).derivative).natDegree =
      (EuclideanDomain.gcd (p.map ψ) (p.map ψ).derivative).natDegree := by
  have hdeg := natDegree_map_eq_of_collinsProjection h hp
  rcases eq_or_ne (p.map ψ).derivative 0 with h0 | h0
  · have h0' : (p.map φ).derivative = 0 := by
      rw [derivative_eq_zero, hdeg, ← derivative_eq_zero, h0]
    rw [h0, h0', EuclideanDomain.gcd_zero_right, EuclideanDomain.gcd_zero_right, hdeg]
  have hp0 : p.map ψ ≠ 0 := fun hp0 => h0 (by rw [hp0, derivative_zero])
  refine natDegree_gcd_eq_of_psc_eq_zero_iff hp0 h0 fun j hj => ?_
  refine psc_map_derivative_eq_zero_iff_of_collinsProjection h hp ?_
  rwa [natDegree_derivative, hdeg, ← natDegree_derivative]

/-- If two specializations into characteristic-zero fields nullify the same elements of the
Collins projection and a member splits under both specializations, then it has the same number of
distinct roots after either specialization. The zero polynomial has an empty root multiset by
convention. -/
theorem card_roots_toFinset_map_eq_of_collinsProjection_of_splits [CharZero K] [CharZero L]
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F)
    (hφ : (p.map φ).Splits) (hψ : (p.map ψ).Splits) :
    (p.map φ).roots.toFinset.card = (p.map ψ).roots.toFinset.card := by
  rw [← natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits hψ,
    ← natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits hφ,
    natDegree_map_eq_of_collinsProjection h hp,
    natDegree_gcd_map_derivative_eq_of_collinsProjection h hp]

/-- If the same elements of the Collins projection vanish under specializations `φ` and `ψ` into
algebraically closed fields of characteristic zero, then every member of the family has the same
number of distinct roots after either specialization. A member nullified by one is nullified by
both, and `Polynomial.roots` of the zero polynomial is empty by convention, so both counts are
then zero. -/
theorem card_roots_toFinset_map_eq_of_collinsProjection [CharZero K] [CharZero L]
    [IsAlgClosed K] [IsAlgClosed L]
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    (p.map φ).roots.toFinset.card = (p.map ψ).roots.toFinset.card :=
  card_roots_toFinset_map_eq_of_collinsProjection_of_splits h hp
    (IsAlgClosed.splits _) (IsAlgClosed.splits _)

end Field

end Finset
