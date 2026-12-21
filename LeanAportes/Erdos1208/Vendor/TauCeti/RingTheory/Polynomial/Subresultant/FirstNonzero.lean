/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Polynomial.Subresultant.FirstNonzero` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Polynomial/Subresultant/FirstNonzero.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Chapter 4, Proposition 4.25 and Corollary 4.26 (subresultants and the gcd).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Subresultant.Bezout
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Subresultant.GCD

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Polynomial

open TauCeti

section Domain

variable {R : Type*} [CommRing R]

/-- At the degree of a monic common divisor, a strict-index subresultant polynomial is exactly
that divisor scaled by the principal subresultant coefficient. The scalar is allowed to vanish.
No field hypothesis or actual-degree equality is required. -/
theorem subresultant_eq_C_mul_of_monic_commonDivisor
    {p q g : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hg : g.Monic) (hgp : g ∣ p) (hgq : g ∣ q) (hj : g.natDegree < min m n) :
    subresultant p q m n g.natDegree = C (psc p q m n g.natDegree) * g := by
  let s := subresultant p q m n g.natDegree
  have hs : s = C s.leadingCoeff * g :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hg
      (dvd_subresultant hm hn hgp hgq)
      (natDegree_le_of_degree_le (degree_subresultant_le p q m n g.natDegree))
  have hcoeff := congrArg (fun r : R[X] => r.coeff g.natDegree) hs
  have hlc : s.leadingCoeff = psc p q m n g.natDegree := by
    simpa only [s, coeff_subresultant, hj, le_refl, and_self, ↓reduceIte,
      subresultantCoeff_self, coeff_C_mul, coeff_natDegree, hg.leadingCoeff, mul_one]
      using hcoeff.symm
  exact hs.trans (by rw [hlc])

end Domain

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- At the gcd degree, a strict-index subresultant is the monic normalization of the Euclidean
gcd scaled by its principal coefficient. This formula also permits oversized formal bounds,
where that coefficient can vanish. -/
theorem subresultant_natDegree_gcd {p q : K[X]} {m n : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hj : (EuclideanDomain.gcd p q).natDegree < min m n) :
    subresultant p q m n (EuclideanDomain.gcd p q).natDegree =
      C (psc p q m n (EuclideanDomain.gcd p q).natDegree) *
        normalize (EuclideanDomain.gcd p q) := by
  by_cases hg : EuclideanDomain.gcd p q = 0
  · have hs := dvd_subresultant (j := (EuclideanDomain.gcd p q).natDegree) hm hn
      (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q)
    rw [hg, zero_dvd_iff] at hs
    simpa only [hg, normalize_zero, mul_zero] using hs
  simpa only [natDegree_normalize] using
    subresultant_eq_C_mul_of_monic_commonDivisor hm hn (monic_normalize hg)
      (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left p q))
      (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right p q))
      (by simpa only [natDegree_normalize] using hj)

end Field

end Polynomial
