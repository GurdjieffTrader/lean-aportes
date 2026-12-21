/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.RegularLocalRing.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/RegularLocalRing/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [The Stacks Project, Lemma 10.106.2](https://stacks.math.columbia.edu/tag/00NP),
  [Lemma 10.106.3](https://stacks.math.columbia.edu/tag/00NQ), and
  [Lemma 10.106.4](https://stacks.math.columbia.edu/tag/00NR).
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Lemma 11.23.
* `TauCeti.IsRegularRing.of_isLocalization` generalizes from localizations at primes to
  all localizations the lemma `Pcf.Stacks.isRegularRing_localization_atPrime` of T. Dupuy,
  T. Tucker and Z. Wang, [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at
  commit `a39c3781b9850b9f3d5cbc9920322a3b8e365ef2` (Apache-2.0),
  `lean/Pcf/Stacks/Common/RegularNormal.lean`.
 -/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Regular
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalProperties.Reduced
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Ideal.Quotient.IsPrincipal

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

universe u

open _root_.IsLocalRing Ideal Pointwise _root_.IsRegularLocalRing

variable {R : Type u} [CommRing R]

open TauCeti.IsLocalRing

namespace IsRegularLocalRing

variable [IsRegularLocalRing R]

/-- The induction step: for `x ∈ 𝔪 \ 𝔪²` outside every minimal prime, `R ⧸ (x)` is regular. -/
private lemma quotient_aux {x : R} (hxm : x ∈ maximalIdeal R) (hx : x ∉ maximalIdeal R ^ 2)
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    IsRegularLocalRing (R ⧸ span {x}) := by
  have : Nontrivial (R ⧸ span {x}) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ (span_singleton_le_iff_mem _).mpr hxm))
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (span {x})) Ideal.Quotient.mk_surjective
  apply of_spanFinrank_maximalIdeal_le
  have h₁ := spanFinrank_map_maximalIdeal_quotient_add_one_le
    (maximalIdeal R).fg_of_isNoetherianRing hxm hx
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h₁
  have h₂ :=
   ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
      hmin (by rwa [ringJacobson_eq_maximalIdeal R])
  rw [← spanFinrank_maximalIdeal (R := R)] at h₂
  obtain ⟨k, hk⟩ : ∃ k, (maximalIdeal R).spanFinrank = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk] at h₁ h₂
  rw [Nat.cast_succ, ENat.WithBot.add_one_cancel] at h₂
  rw [h₂]
  exact_mod_cast (by omega : (maximalIdeal (R ⧸ span {x})).spanFinrank ≤ k)

/-- A regular local ring of dimension `n` is a domain. -/
private theorem isDomain_of_ringKrullDim_eq (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R], ringKrullDim R = n → IsDomain R := by
  -- Induction on `n`: for `n > 0` pick `x ∈ 𝔪 \ 𝔪²` outside every minimal prime; then `R ⧸ (x)`
  -- is regular of dimension `n - 1`, hence a domain, so `(x)` is prime, and a minimal prime
  -- `P ⊆ (x)` satisfies `P = x P`, so `P = 0` by Nakayama's lemma.
  induction n with
  | zero =>
    intro R _ _ h
    have hm : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp
        (by exact_mod_cast (spanFinrank_maximalIdeal (R := R)).trans h)
    exact (isField_iff_maximalIdeal_eq.mpr hm).isDomain
  | succ n ih =>
    intro R _ _ h
    obtain ⟨x, hxm, hx, hmin⟩ :=
      exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := R)
        (by rw [h]; exact_mod_cast n.succ_pos)
    have := quotient_aux hxm hx hmin
    have hdim : ringKrullDim (R ⧸ span {x}) = n := by
      have := (
ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
        hmin (by rwa [ringJacobson_eq_maximalIdeal R]))
      rw [h, Nat.cast_succ, ENat.WithBot.add_one_cancel] at this
      exact this
    have hprime : (span {x}).IsPrime := (Quotient.isDomain_iff_prime (span {x})).mp (ih _ hdim)
    -- a minimal prime `P ⊆ (x)` satisfies `P = x P`, hence vanishes by Nakayama's lemma
    obtain ⟨P, hP, hPx⟩ := exists_minimalPrimes_le (bot_le : ⊥ ≤ span {x})
    have hPprime : P.IsPrime := IsMinimalPrime.isPrime hP
    have hP0 := hPprime.eq_bot_of_le_span_singleton P.fg_of_isNoetherianRing
      (by rwa [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) (hmin P hP) hPx
    have : (⊥ : Ideal R).IsPrime := hP0 ▸ hPprime
    exact IsDomain.of_bot_isPrime R

/-- **A regular local ring is an integral domain.** -/
@[stacks 00NP]
instance (priority := 100) isDomain : IsDomain R :=
  isDomain_of_ringKrullDim_eq _ R (spanFinrank_maximalIdeal (R := R)).symm

/-- If `R` is a regular local ring and `x ∈ 𝔪 \ 𝔪²`, then `R ⧸ (x)` is a regular local ring. -/
@[stacks 00NQ "second assertion, for one generator: the quotient is regular local"]
theorem quotient_span_singleton {x : R} (hxm : x ∈ maximalIdeal R)
    (hx : x ∉ maximalIdeal R ^ 2) : IsRegularLocalRing (R ⧸ span {x}) := by
  -- the only minimal prime of the domain `R` is `0`, and `x ≠ 0` as `x ∉ 𝔪²`
  refine quotient_aux hxm hx fun p hp hxp ↦ hx ?_
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp
  have hx0 : x = 0 := by simpa [hp] using hxp
  rw [hx0]
  exact zero_mem _

/-- If `R` is a regular local ring and `x ∈ 𝔪` is nonzero with `R ⧸ (x)` regular, then the
maximal ideal of `R ⧸ (x)` needs exactly one generator fewer than `𝔪`. -/
theorem spanFinrank_maximalIdeal_quotient_span_singleton_add_one {x : R}
    (hx0 : x ≠ 0) [IsRegularLocalRing (R ⧸ span {x})] :
    (maximalIdeal (R ⧸ span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  have hxm : x ∈ maximalIdeal R :=
    le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance) (mem_span_singleton_self x)
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx0) hxm
  rw [← spanFinrank_maximalIdeal (R := R ⧸ span {x}), ← spanFinrank_maximalIdeal (R := R)] at hdim
  exact_mod_cast hdim

end IsRegularLocalRing

namespace IsRegularRing

variable [IsRegularRing R] (M : Submonoid R)

/-- A localization of a regular ring is a regular ring. -/
theorem of_isLocalization (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsRegularRing S := by
  have := IsLocalization.isNoetherianRing M S inferInstance
  refine isRegularRing_iff.mpr fun q _ ↦ ?_
  -- `S_q` is the localization of `R` at the contraction of `q`
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime q) q
  exact .of_ringEquiv (IsLocalization.algEquiv (q.comap (algebraMap R S)).primeCompl
    (Localization.AtPrime (q.comap (algebraMap R S))) (Localization.AtPrime q)).toRingEquiv

/-- A localization of a regular ring is a regular ring: the instance form of `of_isLocalization`
for `Localization M`. -/
instance isRegularRing_localization : IsRegularRing (Localization M) :=
  of_isLocalization M _

/-- A regular ring is reduced: its localizations at maximal ideals are regular local rings, hence
domains. -/
instance (priority := 100) isReduced : IsReduced R :=
  isReduced_ofLocalizationMaximal _ fun _ _ ↦ inferInstance

end IsRegularRing

end TauCeti
