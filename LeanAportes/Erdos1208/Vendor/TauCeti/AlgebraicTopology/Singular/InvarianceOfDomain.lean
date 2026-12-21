/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Singular/InvarianceOfDomain.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. Hatcher, *Algebraic Topology*, Section 2.B, Theorem 2B.3.
* L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen Gebiets*, Math. Ann. 71 (1912),
  305–313.
* M. Brown, *A proof of the generalized Schoenflies theorem*, Bull. Amer. Math. Soc. 66 (1960),
  74–76, Theorem 0.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.JordanBrouwer
public import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Connected.PathConnected

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Metric Module Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Invariance of domain, local form on the unit ball.** If `f` is continuous and injective on
the closed unit ball of a finite-dimensional real normed space, with values in a normed space of
the same dimension, then the image of the open unit ball is open. -/
private theorem isOpen_image_ball_zero_one (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1)) :
    IsOpen (f '' ball 0 1) := by
  set n := finrank ℝ F
  -- Embed `F` in the sphere `Sⁿ` as the complement of a point.
  let Φ : OnePoint F ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [n])
  let j : F → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := Φ ∘ (↑)
  have hj : IsOpenEmbedding j := Φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hcont {s : Set E} (hs : s ⊆ closedBall (0 : E) 1) : Continuous fun y : s ↦ j (f y) :=
    hj.continuous.comp (hf.comp_continuous continuous_subtype_val fun y ↦ hs y.2)
  have hinj' {s : Set E} (hs : s ⊆ closedBall (0 : E) 1) : Injective fun y : s ↦ j (f y) :=
    fun y z h ↦ Subtype.ext <| hinj (hs y.2) (hs z.2) (hj.injective h)
  have hjf : InjOn (j ∘ f) (closedBall 0 1) := hj.injective.injOn.comp hinj (mapsTo_univ _ _)
  have hAeq : ((j ∘ f) '' sphere 0 1)ᶜ = (range fun y : sphere (0 : E) 1 ↦ j (f y))ᶜ :=
    congrArg compl (image_eq_range _ _)
  have hCeq : ((j ∘ f) '' closedBall 0 1)ᶜ = (range fun y : closedBall (0 : E) 1 ↦ j (f y))ᶜ :=
    congrArg compl (image_eq_range _ _)
  -- `A` is the complement of the image of the unit sphere, `B` the image of the open ball and
  -- `C` the complement of the image of the closed ball.
  set A := ((j ∘ f) '' sphere 0 1)ᶜ
  set B := (j ∘ f) '' ball 0 1
  set C := ((j ∘ f) '' closedBall 0 1)ᶜ
  -- `B` and `C` are path connected, and `C` is nonempty: it contains the point at infinity.
  have hB : IsPathConnected B :=
    ((convex_ball (0 : E) 1).isPathConnected (nonempty_ball.2 one_pos)).image'
      (hj.continuous.comp_continuousOn (hf.mono ball_subset_closedBall))
  have hC : IsPathConnected C := by
    rw [hCeq]
    refine isPathConnected_sphere_compl_range_closedBall (hcont subset_rfl) (hinj' subset_rfl)
      ⟨Φ OnePoint.infty, ?_⟩
    rintro ⟨y, hy⟩
    exact OnePoint.coe_ne_infty _ (Φ.injective hy)
  -- By the Jordan–Brouwer separation theorem `A` is not path connected, so `B` is a path
  -- component of `A`.
  have hAB : A ⊆ B ∪ C := fun p hp ↦ by
    by_cases hpC : p ∈ (j ∘ f) '' closedBall 0 1
    · exact .inl <| (subset_image_sdiff _ _ _).trans
        (image_mono closedBall_sdiff_sphere.subset) ⟨hpC, hp⟩
    · exact .inr hpC
  have hcomp : pathComponentIn A (j (f 0)) = B :=
    hB.pathComponentIn_eq_of_not_isPathConnected hC
      (sphere_disjoint_ball.symm.image hjf ball_subset_closedBall
        sphere_subset_closedBall).subset_compl_right
      (compl_subset_compl.2 (image_mono sphere_subset_closedBall)) hAB
      ⟨0, mem_ball_self one_pos, rfl⟩ fun hA ↦
      not_isPreconnected_compl_range_sphere (by simp [hEF]) (hcont sphere_subset_closedBall)
        (hinj' sphere_subset_closedBall) (by rw [← hAeq]; exact hA.isConnected.isPreconnected)
  -- A path component of an open subset of a manifold is open.
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n))
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hA : IsOpen A := by
    rw [hAeq]
    exact (isCompact_range (hcont sphere_subset_closedBall)).isClosed.isOpen_compl
  rw [← preimage_image_eq (f '' ball 0 1) hj.injective, ← image_comp]
  exact (hcomp ▸ hA.pathComponentIn _ : IsOpen B).preimage hj.continuous

/-- **Invariance of domain, local form.** If `f` is continuous and injective on a closed ball of
positive radius in a finite-dimensional real normed space, with values in a normed space of the
same dimension, then the image of the open ball is open. -/
private theorem isOpen_image_ball (hEF : finrank ℝ E = finrank ℝ F) {f : E → F} {x : E} {r : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (closedBall x r)) (hinj : InjOn f (closedBall x r)) :
    IsOpen (f '' ball x r) := by
  -- Reparametrize the closed ball of radius `r` about `x` by the closed unit ball.
  let a : E → E := fun y ↦ x + r • y
  have ha_comp : a = (x +ᵥ ·) ∘ (r • ·) := rfl
  have ha_ball : a '' ball 0 1 = ball x r := by
    rw [ha_comp, image_comp, Set.image_smul, Set.image_vadd]
    exact affinity_unitBall hr x
  have ha_closedBall : a '' closedBall 0 1 = closedBall x r := by
    rw [ha_comp, image_comp, Set.image_smul, Set.image_vadd]
    exact affinity_unitClosedBall hr.le x
  have ha_maps : MapsTo a (closedBall 0 1) (closedBall x r) := ha_closedBall ▸ mapsTo_image _ _
  have ha_inj : Injective a := fun y z h ↦ smul_right_injective E hr.ne' (add_left_cancel h)
  have := isOpen_image_ball_zero_one hEF (f := f ∘ a) (hf.comp (by fun_prop) ha_maps)
    (hinj.comp ha_inj.injOn ha_maps)
  rwa [image_comp, ha_ball] at this

/-- **Invariance of domain for normed spaces.** If `f` is continuous and injective on an open set
`V` of a finite-dimensional real normed space, with values in a normed space of the same
dimension, then `f '' V` is open. -/
private theorem isOpen_image_of_continuousOn_of_injOn (hEF : finrank ℝ E = finrank ℝ F)
    {f : E → F} {V : Set E} (hV : IsOpen V) (hf : ContinuousOn f V) (hinj : InjOn f V) :
    IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x hx
  have hball : closedBall x (ε / 2) ⊆ V :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεV
  exact Filter.mem_of_superset
    ((isOpen_image_ball hEF (half_pos hε) (hf.mono hball) (hinj.mono hball)).mem_nhds
      ⟨x, mem_ball_self (half_pos hε), rfl⟩)
    (image_mono (ball_subset_closedBall.trans hball))

end TauCeti

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

omit [FiniteDimensional ℝ E] in
/-- **Invariance of domain.** Let `M` and `N` be topological manifolds without boundary, charted
on real normed spaces `E` and `F` with `F` finite dimensional and `finrank ℝ E = finrank ℝ F`. If
`f : M → N` is continuous and injective on an open set `U`, then `f '' U` is open. For `M` and `N`
normed spaces, this is Brouwer's theorem that a continuous injection from an open subset of `ℝⁿ`
to `ℝⁿ` has open image. (If `E` is infinite dimensional then `F` is trivial, `N` is discrete and
`U` is empty.) -/
theorem IsOpen.image_of_continuousOn_of_injOn {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hEF : finrank ℝ E = finrank ℝ F) :
    IsOpen (f '' U) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- `E` is infinite dimensional, so `finrank ℝ F = 0` and `N` is discrete: every subset of
    -- `N` is open.
    have hFs : Subsingleton F := Module.finrank_zero_iff.1 (hEF ▸ Module.finrank_of_not_finite hE)
    have := ChartedSpace.discreteTopology (H := F) (M := N)
    exact isOpen_discrete _
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  -- Read `f` in charts near `x` and `f x`, on an open set `W` around `x`.
  set φ := chartAt E x
  set ψ := chartAt F (f x)
  set W := φ.source ∩ (U ∩ f ⁻¹' ψ.source)
  have hW : IsOpen W := φ.open_source.inter (hf.isOpen_inter_preimage hU ψ.open_source)
  have hxW : x ∈ W := ⟨mem_chart_source E x, hx, mem_chart_source F (f x)⟩
  have hV : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source hW inter_subset_left
  have hVW {y : E} (hy : y ∈ (φ : M → E) '' W) : φ.symm y ∈ W := by
    obtain ⟨w, hw, rfl⟩ := hy
    rwa [φ.left_inv hw.1]
  have hVt : φ '' W ⊆ φ.target := φ.image_source_eq_target ▸ image_mono inter_subset_left
  let g : E → F := ψ ∘ f ∘ φ.symm
  have hg : ContinuousOn g (φ '' W) :=
    ψ.continuousOn.comp ((hf.mono fun w (hw : w ∈ W) ↦ hw.2.1).comp (φ.continuousOn_symm.mono hVt)
      fun _ hy ↦ hVW hy) fun _ hy ↦ (hVW hy).2.2
  have hginj : InjOn g (φ '' W) := fun y hy z hz hyz ↦
    φ.symm.injOn (φ.symm_source ▸ hVt hy) (φ.symm_source ▸ hVt hz) <|
      hinj (hVW hy).2.1 (hVW hz).2.1 (ψ.injOn (hVW hy).2.2 (hVW hz).2.2 hyz)
  have hO := TauCeti.isOpen_image_of_continuousOn_of_injOn hEF hV hg hginj
  have hOt : g '' (φ '' W) ⊆ ψ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_source (hVW hy).2.2
  refine Filter.mem_of_superset ((ψ.symm.isOpen_image_of_subset_source hO
    (ψ.symm_source ▸ hOt)).mem_nhds ⟨g (φ x), ⟨φ x, ⟨x, hxW, rfl⟩, rfl⟩, ?_⟩) ?_
  · simp [g, φ.left_inv (mem_chart_source E x), ψ.left_inv (mem_chart_source F (f x))]
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyW := hVW hy
    exact ⟨φ.symm y, hyW.2.1, (ψ.left_inv hyW.2.2).symm⟩

omit [FiniteDimensional ℝ E] in
/-- **Invariance of domain, global form.** A continuous injection between topological manifolds
without boundary, charted on real normed spaces of the same `finrank`, the second finite
dimensional, is an open embedding. -/
theorem Continuous.isOpenEmbedding_of_injective {f : M → N} (hf : Continuous f)
    (hinj : Injective f) (hEF : finrank ℝ E = finrank ℝ F) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hinj fun _ hU ↦
    hU.image_of_continuousOn_of_injOn hf.continuousOn hinj.injOn hEF

namespace Homeomorph

variable {A : Set M} {B : Set N}

omit [FiniteDimensional ℝ E] in
/-- A homeomorphism between subsets of manifolds of the same dimension maps interior points to
interior points. -/
private theorem coe_apply_mem_interior (e : A ≃ₜ B) (hEF : finrank ℝ E = finrank ℝ F) {x : A}
    (hx : (x : M) ∈ interior A) : (e x : N) ∈ interior B := by
  -- On the open submanifold `interior A`, `e` is a continuous injection into `N`.
  let U : TopologicalSpace.Opens M := ⟨interior A, isOpen_interior⟩
  let g : U → N := fun y ↦ e ⟨y, interior_subset y.2⟩
  have hg : Continuous g :=
    continuous_subtype_val.comp (e.continuous.comp (continuous_inclusion interior_subset))
  have hginj : Injective g := fun y z hyz ↦
    Subtype.ext (Subtype.mk.inj (e.injective (Subtype.ext hyz)))
  exact interior_maximal (by rintro _ ⟨y, rfl⟩; exact (e _).2)
    (hg.isOpenEmbedding_of_injective hginj hEF).isOpen_range ⟨⟨x, hx⟩, rfl⟩

/-- **Invariance of interior points.** Let `A` and `B` be homeomorphic subsets of topological
manifolds without boundary, charted on finite-dimensional real normed spaces of the same
dimension. Then a point of `A` lies in the interior of `A` exactly when its image lies in the
interior of `B`. -/
theorem coe_apply_mem_interior_iff (e : A ≃ₜ B) (hEF : finrank ℝ E = finrank ℝ F) (x : A) :
    (e x : N) ∈ interior B ↔ (x : M) ∈ interior A :=
  ⟨fun h ↦ e.symm_apply_apply x ▸ e.symm.coe_apply_mem_interior hEF.symm h,
    e.coe_apply_mem_interior hEF⟩

end Homeomorph

namespace Topology.IsOpenEmbedding

variable {X : Type*} [TopologicalSpace X]

omit [FiniteDimensional ℝ F] in
/-- **Invariance of dimension.** If a nonempty space has an open embedding into a real normed
space `F` and an embedding into a finite-dimensional real normed space `E`, then
`finrank ℝ F ≤ finrank ℝ E`. In particular a nonempty open subset of `ℝᵐ` is homeomorphic to no
subset of `ℝⁿ` for `n < m`. -/
theorem finrank_le_of_isEmbedding [Nonempty X] {g : X → F} (hg : IsOpenEmbedding g) {f : X → E}
    (hf : IsEmbedding f) : finrank ℝ F ≤ finrank ℝ E := by
  by_cases hF : FiniteDimensional ℝ F
  swap
  · rw [Module.finrank_of_not_finite hF]
    exact Nat.zero_le _
  by_contra! h
  -- Include `E` in `F` as a proper subspace `ι(E)`.
  obtain ⟨ι, hι⟩ := finrank_le_iff_exists_linearMap.1 h.le
  have hιf : IsEmbedding (ι ∘ f) :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hι)).isEmbedding.comp hf
  -- The open set `range g` is homeomorphic to `range (ι ∘ f) ⊆ ι(E)`, so by invariance of
  -- domain the proper subspace `ι(E)` has an interior point.
  let e : range g ≃ₜ range (ι ∘ f) := hg.isEmbedding.toHomeomorph.symm.trans hιf.toHomeomorph
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : ((⟨g x, mem_range_self x⟩ : range g) : F) ∈ interior (range g) := by
    rw [hg.isOpen_range.interior_eq]
    exact mem_range_self x
  have hint := (e.coe_apply_mem_interior_iff (E := F) (F := F) rfl _).2 hx
  have htop : LinearMap.range ι = ⊤ := Submodule.eq_top_of_nonempty_interior' _
    ⟨_, interior_mono (range_comp_subset_range f ι) hint⟩
  have hrank := LinearMap.finrank_range_of_inj hι
  rw [htop, finrank_top] at hrank
  exact h.ne hrank.symm

end Topology.IsOpenEmbedding

section InverseSet

open Filter

variable {f : E → F} {p : F}

namespace TauCeti

end TauCeti

end InverseSet
