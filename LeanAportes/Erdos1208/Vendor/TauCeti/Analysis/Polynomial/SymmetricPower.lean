/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Polynomial.SymmetricPower` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Polynomial/SymmetricPower.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.SymmetricPower
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Algebra.Polynomial.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Data.Multiset.Filter
public import LeanAportes.Erdos1208.Vendor.TauCeti.Data.Sym.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Sym.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

-- `Polynomial` is opened outside `namespace TauCeti` so that it names Mathlib's namespace rather
-- than `TauCeti.Polynomial`, which the import above populates.
open Filter Polynomial Topology

namespace TauCeti

namespace Polynomial

section Analyticity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

end Analyticity

end Polynomial

end TauCeti

namespace Sym

section Analyticity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsAlgClosed 𝕜] {n : ℕ}

end Analyticity

section Chart

variable {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}

/-- The coefficient map `(Fin n → K) → (Fin n → K)`, the elementary symmetric chart read on ordered
tuples, is continuous. -/
@[continuity, fun_prop]
theorem continuous_coeffEquiv_comp_ofFn :
    Continuous fun f : Fin n → K => coeffEquiv K n (Sym.ofFn f) := by
  refine continuous_pi fun i => ?_
  simp only [coeffEquiv_ofFn_apply]
  exact TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ i

/-- **Cauchy's bound** on the symmetric power: the points of an unordered tuple are bounded by one
more than the sup-norm of its elementary symmetric chart, because each of them is a root of the
monic polynomial those coordinates present. -/
theorem norm_le_norm_coeffEquiv_ofFn_add_one (f : Fin n → K) :
    ‖f‖ ≤ ‖coeffEquiv K n (Sym.ofFn f)‖ + 1 := by
  have hnonneg : (0 : ℝ) ≤ ‖coeffEquiv K n (Sym.ofFn f)‖ + 1 := by positivity
  refine (pi_norm_le_iff_of_nonneg hnonneg).2 fun j => ?_
  have hmonic : (toMonic (Sym.ofFn f) : K[X]).Monic := monic_toMonic _
  have hroot : (toMonic (Sym.ofFn f) : K[X]).IsRoot (f j) :=
    mem_iff_isRoot.1 (Sym.mem_coe.2 (Sym.mem_ofFn.2 ⟨j, rfl⟩))
  have hcauchy := hroot.norm_lt_cauchyBound hmonic.ne_zero
  have hbound : cauchyBound (toMonic (Sym.ofFn f) : K[X]) ≤ ‖coeffEquiv K n (Sym.ofFn f)‖₊ + 1 := by
    have hsup : ((Finset.range n).sup fun i => ‖(toMonic (Sym.ofFn f) : K[X]).coeff i‖₊)
        ≤ ‖coeffEquiv K n (Sym.ofFn f)‖₊ := by
      refine Finset.sup_le fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hcoord := nnNorm_le_pi_nnNorm (coeffEquiv K n (Sym.ofFn f)) ⟨i, hi⟩
      rwa [coeffEquiv_apply_eq_coeff] at hcoord
    rw [cauchyBound, hmonic.leadingCoeff, nnNorm_one, div_one, natDegree_toMonic]
    exact add_le_add hsup le_rfl
  have : ‖f j‖₊ < ‖coeffEquiv K n (Sym.ofFn f)‖₊ + 1 := hcauchy.trans_le hbound
  simpa using (NNReal.coe_lt_coe.2 this).le

variable [ProperSpace K]

/-- The coefficient map is proper: bounded coefficients force bounded roots, by Cauchy's bound. -/
theorem isProperMap_coeffEquiv_comp_ofFn :
    IsProperMap fun f : Fin n → K => coeffEquiv K n (Sym.ofFn f) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨continuous_coeffEquiv_comp_ofFn, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun f => ?_)
    (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop)
  have := norm_le_norm_coeffEquiv_ofFn_add_one f
  linarith

/-- The elementary symmetric chart is a closed map. -/
theorem isClosedMap_coeffEquiv : IsClosedMap (coeffEquiv K n) := by
  intro C hC
  have himage : coeffEquiv K n '' C =
      (fun f : Fin n → K => coeffEquiv K n (Sym.ofFn f)) '' (Sym.ofFn ⁻¹' C) := by
    rw [← Set.image_image (coeffEquiv K n) Sym.ofFn (Sym.ofFn ⁻¹' C),
      Set.image_preimage_eq _ Sym.ofFn_surjective]
  rw [himage]
  exact isProperMap_coeffEquiv_comp_ofFn.isClosedMap _ (hC.preimage Sym.continuous_ofFn)

variable (K n)

/-- The **elementary symmetric chart** on the `n`-th symmetric power of a proper algebraically
closed normed field is a homeomorphism onto affine `n`-space: an unordered `n`-tuple is determined,
continuously and with continuous inverse, by the lower coefficients of its monic polynomial.

Continuity of the inverse is the classical continuity of the roots of a monic polynomial in its
coefficients; it comes from `Sym.isProperMap_coeffEquiv_comp_ofFn`, and hence from Cauchy's
bound. -/
noncomputable def coeffHomeomorph : Sym K n ≃ₜ (Fin n → K) :=
  (coeffEquiv K n).toHomeomorphOfContinuousClosed
    (Sym.continuous_iff_comp_ofFn.2 continuous_coeffEquiv_comp_ofFn) isClosedMap_coeffEquiv

/-- The chart homeomorphism is the chart equivalence. -/
@[simp]
theorem coeffHomeomorph_apply (s : Sym K n) : coeffHomeomorph K n s = coeffEquiv K n s := by
  simp [coeffHomeomorph]

/-- The inverse chart homeomorphism is the inverse chart equivalence. -/
@[simp]
theorem coeffHomeomorph_symm_apply (f : Fin n → K) :
    ((coeffHomeomorph K n).symm f : Sym K n) = (coeffEquiv K n).symm f := by
  simp [coeffHomeomorph]

variable {K n}

/-- **Continuity of roots on ordered tuples.** Every coefficient tuple close enough to that of the
ordered tuple `a` is the coefficient tuple of an ordered tuple `b` with each `b i` close to `a i`.

This is the continuity of `(coeffHomeomorph K n).symm`, read through the open quotient map
`Sym.ofFn`: it matches the roots with multiplicity, not merely each root to a nearby one. -/
theorem eventually_exists_ofFn_eq_coeffEquiv_symm (a : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 (coeffEquiv K n (Sym.ofFn a)),
      ∃ b : Fin n → K, Sym.ofFn b = (coeffEquiv K n).symm c ∧ ∀ i, ‖a i - b i‖ < ε := by
  have hnhds : Sym.ofFn '' Metric.ball a ε ∈
      𝓝 ((coeffHomeomorph K n).symm (coeffHomeomorph K n (Sym.ofFn a))) := by
    rw [Homeomorph.symm_apply_apply]
    exact Sym.isOpenMap_ofFn.image_mem_nhds (Metric.ball_mem_nhds a hε)
  rw [← coeffHomeomorph_apply]
  filter_upwards [(coeffHomeomorph K n).symm.continuous.continuousAt.preimage_mem_nhds hnhds]
    with c ⟨b, hb, hbc⟩
  refine ⟨b, by simpa using hbc, fun i => ?_⟩
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (dist_pi_lt_iff hε).1 hb i

end Chart

end Sym

namespace Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsAlgClosed 𝕜] {n : ℕ}

end Polynomial
