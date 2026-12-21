/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Polynomial.Roots` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Polynomial/Roots.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Polynomial

open Finset

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- The distinct roots in `E` of a finite product of polynomials are those of the factors together,
provided no factor vanishes after base change to `E`. -/
theorem aroots_prod_toFinset [DecidableEq E] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (hf : ∀ k ∈ s, (f k).map (algebraMap F E) ≠ 0) :
    ((∏ k ∈ s, f k).aroots E).toFinset = s.biUnion fun k ↦ ((f k).aroots E).toFinset := by
  ext z
  simp only [Multiset.mem_toFinset, Finset.mem_biUnion, mem_aroots', Polynomial.map_prod,
    Finset.prod_ne_zero_iff.2 hf, ne_eq, not_false_eq_true, true_and, map_prod,
    Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, hf k hk, h⟩, fun ⟨k, hk, _, h⟩ ↦ ⟨k, hk, h⟩⟩

/-- If every root of a nonzero polynomial `p` is some `θ i`, and the multiplicity of each `θ i`
as a root of `p` is `m i`, then the roots of `p` are the `θ i` with `0 < m i`. -/
theorem isRoot_iff_of_rootMultiplicity {ι : Type*} {p : F[X]} {θ : ι → F}
    {m : ι → ℕ} (hm : ∀ i, p.rootMultiplicity (θ i) = m i)
    (hθ : ∀ t, p.IsRoot t → ∃ i, θ i = t) (hp : p ≠ 0) (t : F) :
    p.IsRoot t ↔ ∃ i, θ i = t ∧ 0 < m i := by
  refine ⟨fun ht ↦ ?_, fun ⟨i, hi, hpos⟩ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hθ t ht
    exact ⟨i, rfl, hm i ▸ (rootMultiplicity_pos hp).2 ht⟩
  · rw [← hi, ← rootMultiplicity_pos hp, hm i]
    exact hpos

section Rel

variable [IsDomain F]

/-- The roots of the product of the linear factors of a finite family are the values of the
family, with multiplicity. -/
@[simp]
theorem roots_prod_X_sub_C_map {ι : Type*} (s : Finset ι) (x : ι → F) :
    (∏ i ∈ s, (X - C (x i))).roots = s.val.map x := by
  simp [roots_prod, X_sub_C_ne_zero, prod_ne_zero_iff]

/-- The roots of a nonzero constant times the product of the linear factors of a finite family are
the values of the family, with multiplicity. -/
theorem roots_C_mul_prod_X_sub_C {ι : Type*} (s : Finset ι) (x : ι → F) {c : F}
    (hc : c ≠ 0) : (C c * ∏ i ∈ s, (X - C (x i))).roots = s.val.map x := by
  rw [roots_C_mul _ hc, roots_prod_X_sub_C_map]

/-- The roots of a nonzero polynomial presented as its leading coefficient times the product of the
linear factors of a finite family are the values of the family, with multiplicity. -/
theorem roots_eq_map_of_eq_C_mul_prod_X_sub_C {ι : Type*} {s : Finset ι}
    {x : ι → F} {p : F[X]} (hp : p ≠ 0) (hpx : p = C p.leadingCoeff * ∏ i ∈ s, (X - C (x i))) :
    p.roots = s.val.map x := by
  rw [hpx]
  exact roots_C_mul_prod_X_sub_C s x (leadingCoeff_ne_zero.2 hp)

end Rel

section Inter

variable [IsDomain F] [DecidableEq F]

end Inter

section GCD

variable {K : Type*} [Field K] [DecidableEq K]

/-- The multiplicity of a root in the gcd of two nonzero polynomials is the minimum of its
multiplicities in the two polynomials. -/
theorem rootMultiplicity_gcd (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : K) :
    (EuclideanDomain.gcd p q).rootMultiplicity x =
      min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
  have hg : EuclideanDomain.gcd p q ≠ 0 := by
    intro h
    exact hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  apply le_antisymm
  · exact le_min
      (rootMultiplicity_le_rootMultiplicity_of_dvd hp (EuclideanDomain.gcd_dvd_left p q) x)
      (rootMultiplicity_le_rootMultiplicity_of_dvd hq (EuclideanDomain.gcd_dvd_right p q) x)
  · rw [le_rootMultiplicity_iff hg]
    apply EuclideanDomain.dvd_gcd
    · exact (le_rootMultiplicity_iff hp).mp (min_le_left _ _)
    · exact (le_rootMultiplicity_iff hq).mp (min_le_right _ _)

section CharZero

variable [CharZero K]

/-- In characteristic zero, the roots of a polynomial's derivative gcd, together with one copy
of each distinct root, recover all roots with multiplicity. -/
theorem roots_gcd_derivative_add_dedup (p : K[X]) :
    (EuclideanDomain.gcd p p.derivative).roots + p.roots.dedup = p.roots := by
  by_cases hdeg : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg, roots_C, Multiset.dedup_zero, add_zero]
    simp
  · have hp : p ≠ 0 := fun h ↦ hdeg (h ▸ natDegree_zero)
    have hd : p.derivative ≠ 0 := derivative_ne_zero.mpr hdeg
    ext x
    rw [Multiset.count_add, count_roots, rootMultiplicity_gcd p p.derivative hp hd,
      count_roots]
    by_cases hx : p.IsRoot x
    · rw [derivative_rootMultiplicity_of_root hx]
      have hm : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hx
      rw [Multiset.count_dedup, ite_eq_left ((mem_roots hp).mpr hx)]
      omega
    · have hm : p.rootMultiplicity x = 0 := rootMultiplicity_eq_zero hx
      have hmem : x ∉ p.roots := fun h => hx ((mem_roots hp).mp h)
      rw [hm, zero_min, Multiset.count_dedup, ite_eq_right hmem]

/-- For a split polynomial in characteristic zero, the number of distinct entries of `roots` is the
degree minus the degree of the gcd with the derivative. The zero polynomial has empty `roots` and
natural degree `0`, so the formula holds for it as well. -/
theorem natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits
    {p : K[X]} (hsplit : p.Splits) :
    p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree = p.roots.toFinset.card := by
  by_cases hdeg : p.natDegree = 0
  · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    rw [hdeg, hpC, roots_C]
    simp
  · have hp : p ≠ 0 := fun h ↦ hdeg (h ▸ natDegree_zero)
    have hsplitg : (EuclideanDomain.gcd p p.derivative).Splits :=
      hsplit.of_dvd hp (EuclideanDomain.gcd_dvd_left p p.derivative)
    have hcard := congrArg Multiset.card (roots_gcd_derivative_add_dedup p)
    rw [Multiset.card_add] at hcard
    rw [hsplit.natDegree_eq_card_roots, hsplitg.natDegree_eq_card_roots,
      Multiset.card_toFinset]
    omega

end CharZero

section IsAlgClosed

variable [IsAlgClosed K]

variable [CharZero K]

end IsAlgClosed

end GCD

end Polynomial
