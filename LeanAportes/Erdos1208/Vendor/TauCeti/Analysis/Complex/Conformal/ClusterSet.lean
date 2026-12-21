/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.ClusterSet` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/ClusterSet.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
* E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster Sets*, Ch. 1.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ClusterSet
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Subcontinuum
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ClusterSet
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Frontier

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Filter Metric Set Topology

variable {U : Set ℂ} {f F : ℂ → ℂ} {v w : ℂ}

/-- **A boundary cluster value of a conformal map is not attained.** If `f` is holomorphic and
injective on an open `U` and `w` is a boundary point of `U`, then no value approached by `f` near
`w` lies in `f '' U`.

This is `TauCeti.notMem_image_of_mem_frontier` with the continuous extension removed from the
hypotheses: there, the boundary value is `F w` for a given extension `F`; here it is an arbitrary
cluster value, and the same properness argument applies. A cluster value inside the *open* set
`f '' U` would be approached frequently inside a compact ball contained in `f '' U`, which
properness says `f` leaves eventually along `𝓝[U] w`. -/
theorem notMem_image_of_mem_clusterSetOn (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hw : w ∈ frontier U) (hv : v ∈ clusterSetOn f U w) : v ∉ f '' U := by
  intro hmem
  have hVo : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo _ hmem
  have hwU : w ∉ U := (hUo.frontier_eq.subset hw).2
  have hlim : Tendsto (fun z : ℂ => z) (𝓝[U] w) (𝓝 w) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hesc : ∀ᶠ z in 𝓝[U] w, f z ∉ closedBall v (δ / 2) :=
    eventually_notMem_of_tendsto_of_notMem hUo hfd hfi self_mem_nhdsWithin hlim hwU
      (isCompact_closedBall _ _) ((closedBall_subset_ball (by linarith)).trans hball)
  have hfreq : ∃ᶠ z in 𝓝[U] w, f z ∈ closedBall v (δ / 2) :=
    mem_clusterSetOn_iff_frequently.mp hv _ (closedBall_mem_nhds v (by linarith))
  obtain ⟨z, hz1, hz2⟩ := (hfreq.and_eventually hesc).exists
  exact hz2 hz1

/-- **The boundary cluster set of a conformal map lies on the frontier of the image.** Combining
`TauCeti.clusterSetOn_subset_closure_image` with `TauCeti.notMem_image_of_mem_clusterSetOn`:
cluster values are limits of image points, and the image is open, so its frontier is
`closure (f '' U) \ f '' U`. -/
theorem clusterSetOn_subset_frontier_image (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hw : w ∈ frontier U) :
    clusterSetOn f U w ⊆ frontier (f '' U) := by
  intro v hv
  rw [(isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi).frontier_eq]
  exact ⟨clusterSetOn_subset_closure_image hv, notMem_image_of_mem_clusterSetOn hUo hfd hfi hw hv⟩

/-- **An extension injective on the frontier is injective on the closure.** For a conformal `f` on
an open `U`, a continuous extension `F` to `closure U` that is injective on `frontier U` is
injective on all of `closure U`.

The two halves of `closure U = U ∪ frontier U` cannot interfere: on `U` the map is the injective
`f`, on `frontier U` it is injective by hypothesis, and a boundary value lies outside `f '' U` by
`TauCeti.notMem_image_of_mem_frontier`. This supplies the injectivity hypothesis of
`TauCeti.closureHomeomorph`, reducing it to a condition on the boundary alone. -/
theorem injOn_closure_of_injOn_frontier (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U)
    (hFfr : InjOn F (frontier U)) : InjOn F (closure U) := by
  have hsplit : ∀ z ∈ closure U, z ∈ U ∨ z ∈ frontier U := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr (by rw [hUo.frontier_eq]; exact ⟨hz, hzU⟩)
  have hout : ∀ z ∈ frontier U, F z ∉ f '' U := fun z hz =>
    notMem_image_of_mem_frontier hUo hfd hfi hFc hFf hz
  intro a ha b hb hab
  rcases hsplit a ha with haU | haF <;> rcases hsplit b hb with hbU | hbF
  · refine hfi haU hbU ?_
    rw [← hFf haU, ← hFf hbU]
    exact hab
  · refine absurd ?_ (hout b hbF)
    rw [← hab, hFf haU]
    exact ⟨a, haU, rfl⟩
  · refine absurd ?_ (hout a haF)
    rw [hab, hFf hbU]
    exact ⟨b, hbU, rfl⟩
  · exact hFfr haF hbF hab

end TauCeti
