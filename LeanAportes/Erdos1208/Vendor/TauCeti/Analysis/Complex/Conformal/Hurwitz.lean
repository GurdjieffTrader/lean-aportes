/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Hurwitz` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Hurwitz.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Mathlib PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505), the preceding
  human-curated Riemann-mapping development and its local analytic prerequisites.
* L. Ahlfors, *Complex Analysis*, Ch. 5.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. VII.
 -/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Rouche
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.IsolatedZero
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Analytic.ZeroCount
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Complex Metric Filter Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {Ω : Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}

/-- **Hurwitz's theorem, counting form.** Let `g` and — for all sufficiently large `i` — the `F i`
be analytic on a closed disc `closedBall c r`, let `F i → g` uniformly on the
bounding circle `sphere c r`, and let `g` not vanish on that circle. Then for all sufficiently
large `i`, `F i` has exactly as many zeros in `ball c r` as `g` does, counted with multiplicity.

No ambient domain enters: a locally uniform limit on an open `Ω` supplies the uniform convergence
on any circle with `closedBall c r ⊆ Ω`, via
`tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact`. -/
theorem eventually_finsum_analyticOrderNatAt_ball_eq {c : ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hF : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (closedBall c r))
    (hconv : TendstoUniformlyOn F g l (sphere c r))
    (hne : ∀ z ∈ sphere c r, g z ≠ 0) :
    ∀ᶠ i in l, (∑ᶠ z ∈ ball c r, analyticOrderNatAt (F i) z)
      = ∑ᶠ z ∈ ball c r, analyticOrderNatAt g z := by
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_of_mem_sphere
    (hg.continuousOn.mono sphere_subset_closedBall) hne
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv _ hδ, hF] with i hi hFi
  exact (rouche hg hFi fun z hz =>
    lt_of_lt_of_le (by simpa [dist_eq_norm] using hi z hz) (hδle z hz)).symm

/-- **Hurwitz's theorem: zeros of the limit are limits of zeros.** If `g` is the locally uniform
limit on a connected open `Ω` of functions `F i` that are holomorphic for all sufficiently large
`i`, is not identically zero, and vanishes at `z₀ ∈ Ω`, then every ball about `z₀` contains a zero
of `F i` for all sufficiently large `i`.

The hypothesis that `g` is not identically zero cannot be dropped: for `ι = ℕ` and `l = atTop`,
the constant functions `F n z = 1 / (n + 1 : ℂ)` are holomorphic and nowhere zero and converge
locally uniformly to `g = 0`, which vanishes at every `z₀`, yet no `F n` has a zero anywhere.

Note that the ball is *not* assumed to lie in `Ω`; the zero produced is located in
`Ω ∩ ball z₀ ε`. -/
theorem hurwitz_eventually_exists_eq_zero (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) (hnc : ¬ ∀ z ∈ Ω, g z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = 0 := by
  rcases eq_or_neBot l with rfl | _
  · exact Filter.eventually_bot
  have hgA : AnalyticOnNhd ℂ g Ω :=
    (_root_.TendstoLocallyUniformlyOn.differentiableOn hconv hF hΩ).analyticOnNhd hΩ
  -- by the identity theorem, `z₀` is an isolated zero of `g`; pick a closed disc about `z₀`
  -- inside `Ω ∩ ball z₀ ε` on which `g` vanishes only at the centre
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := not_frequently.mp fun h => hnc fun z hz =>
    hgA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconn hz₀ h hz
  obtain ⟨r, hr, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
    (((hΩ.inter isOpen_ball).eventually_mem ⟨hz₀, mem_ball_self hε⟩).and
      (eventually_nhdsWithin_iff.mp hpunct))
  have hsub : closedBall z₀ r ⊆ Ω ∩ ball z₀ ε := fun z hz => (hzf hz).1
  have hball : closedBall z₀ r ⊆ Ω := hsub.trans Set.inter_subset_left
  have hsphne : ∀ z ∈ sphere z₀ r, g z ≠ 0 := fun z hz =>
    (hzf (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr.ne')
  have hFA : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (closedBall z₀ r) :=
    hF.mono fun i hi => (hi.analyticOnNhd hΩ).mono hball
  have hconvS : TendstoUniformlyOn F g l (sphere z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere z₀ r)).mp
      (hconv.mono (sphere_subset_closedBall.trans hball))
  -- `g` vanishes at the centre but not on the bounding circle, so its count is nonzero
  have hcount : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt g z) ≠ 0 := fun h =>
    ((hgA.mono hball).finsum_analyticOrderNatAt_ball_eq_zero_iff
        (exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hr.le hsphne)).mp h z₀
      (mem_ball_self hr) hgz₀
  filter_upwards [eventually_finsum_analyticOrderNatAt_ball_eq (hgA.mono hball) hFA hconvS
    hsphne] with i hi
  by_contra! hcon
  exact hcount (hi ▸ finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun z hz =>
    hcon z (hsub (ball_subset_closedBall hz)))

/-- **Hurwitz's theorem: values of the limit are limits of values.** If `g` is the locally uniform
limit on a connected open `Ω` of functions `F i` that are holomorphic for all sufficiently large
`i`, is not constantly `v`, and takes the value `v` at `z₀ ∈ Ω`, then every ball about `z₀`
contains a point where `F i` takes the value `v`, again for all sufficiently large `i`.

This is `TauCeti.hurwitz_eventually_exists_eq_zero` for the translated family `F i - v`, and the
form the injectivity corollary `TauCeti.hurwitz_injOn` consumes. -/
theorem hurwitz_eventually_exists_eq (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {v z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = v) (hnc : ¬ ∀ z ∈ Ω, g z = v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = v := by
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ι) (_ : ℂ) => v) (fun _ => v) l Ω :=
    (tendsto_const_nhds.tendstoUniformlyOn_const Ω).tendstoLocallyUniformlyOn
  have hzero := hurwitz_eventually_exists_eq_zero (F := fun i z => F i z - v)
    (g := fun z => g z - v) hΩ hconn (hF.mono fun i hi => hi.sub_const v) (hconv.sub hconst)
    hz₀ (by simp [hgz₀]) (fun h => hnc fun z hz => sub_eq_zero.mp (h z hz)) hε
  exact hzero.mono fun i ⟨z, hz, hz0⟩ => ⟨z, hz, sub_eq_zero.mp hz0⟩

/-- **Hurwitz's theorem for injectivity.** On a connected open set, a locally uniform limit of
functions that are holomorphic for all sufficiently large `i` and *injective* for infinitely many
`i` is either injective or constant.

This is the form the Riemann mapping theorem consumes: it is what keeps the extremal map injective
in the limit. Both alternatives genuinely occur — for `ι = ℕ` and `l = atTop`, the injective maps
`F n z = z / (n + 1 : ℂ)` converge locally uniformly to the constant `0`. -/
theorem hurwitz_injOn (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hinj : ∃ᶠ i in l, Set.InjOn (F i) Ω) :
    Set.InjOn g Ω ∨ ∃ v, ∀ z ∈ Ω, g z = v := by
  refine or_iff_not_imp_right.mpr fun hconst a ha b hb hab => ?_
  by_contra hne
  have hd : 0 < dist a b / 2 := half_pos (dist_pos.mpr hne)
  have hnc : ¬ ∀ z ∈ Ω, g z = g a := fun h => hconst ⟨g a, h⟩
  obtain ⟨i, ⟨⟨z₁, hz₁, hFz₁⟩, ⟨z₂, hz₂, hFz₂⟩⟩, hinji⟩ :=
    (((hurwitz_eventually_exists_eq hΩ hconn hF hconv ha rfl hnc hd).and
      (hurwitz_eventually_exists_eq hΩ hconn hF hconv hb hab.symm hnc hd)).and_frequently
        hinj).exists
  exact (ball_disjoint_ball (add_halves _).le).ne_of_mem hz₁.2 hz₂.2
    (hinji hz₁.1 hz₂.1 (hFz₁.trans hFz₂.symm))

end TauCeti
