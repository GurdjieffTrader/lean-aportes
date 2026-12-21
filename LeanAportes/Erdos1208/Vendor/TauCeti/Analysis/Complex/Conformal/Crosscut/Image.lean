/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Crosscut.Image` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Crosscut/Image.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, §2.2–2.3.
* P. L. Duren, *Univalent Functions*, Ch. 3.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Frontier
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ClusterSet
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.UniformlyLocallyConnected
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.ClusterSet
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Complex Filter Metric Set Topology

variable {f : ℂ → ℂ} {U K V : Set ℂ} {c ζ e : ℂ} {r ρ : ℝ}

/-- The frontier of the intersection of a set with a circle is contained in that intersection
together with the points of the frontier of the set lying on the circle. This is
`frontier_inter_subset` with the circle's own frontier and closure — both the circle itself —
filled in, and `closure U` split as `U ∪ frontier U`.

Kept private: it is the elementary topological step of
`TauCeti.closure_image_inter_sphere_eq_union_biUnion_clusterSetOn`, phrased for the one shape of
cut this file uses. -/
private lemma frontier_inter_sphere_subset (U : Set ℂ) (ζ : ℂ) (ρ : ℝ) :
    frontier (U ∩ sphere ζ ρ) ⊆ U ∩ sphere ζ ρ ∪ frontier U ∩ sphere ζ ρ := by
  refine (frontier_inter_subset U (sphere ζ ρ)).trans ?_
  rw [isClosed_sphere.closure_eq, frontier_sphere' ζ ρ, closure_eq_self_union_frontier,
    union_inter_distrib_right]
  exact union_subset subset_union_right subset_rfl

/-- **The closure of the image of `U ∩ sphere ζ ρ` is that image together with the cluster sets of
`f` at the points of `frontier U` on the circle.** The set `U ∩ sphere ζ ρ` has empty interior in
the plane, so its frontier is its whole closure, and closing it adds only points of `frontier U`
lying on the circle; a continuous `f` contributes nothing new over `U ∩ sphere ζ ρ` itself, so all
of `closure (f '' (U ∩ sphere ζ ρ))` beyond `f '' (U ∩ sphere ζ ρ)` is cluster values there. The
cluster-set content is `TauCeti.closure_image_eq_image_union_biUnion_clusterSetOn`, applied to
`U ∩ sphere ζ ρ`, whose closure is compact because the circle is.

Only continuity of `f` on `U ∩ sphere ζ ρ` is used; `f` need be neither holomorphic nor injective,
`U` need not be open, the image need not be bounded, and the radius is unrestricted. Points of the
index set not adherent to `U ∩ sphere ζ ρ` contribute an empty cluster set, so nothing is claimed
about how many of them are met. -/
theorem closure_image_inter_sphere_eq_union_biUnion_clusterSetOn
    (hfc : ContinuousOn f (U ∩ sphere ζ ρ)) :
    closure (f '' (U ∩ sphere ζ ρ)) =
      f '' (U ∩ sphere ζ ρ) ∪
        ⋃ e ∈ frontier U ∩ sphere ζ ρ, clusterSetOn f (U ∩ sphere ζ ρ) e := by
  have hcomp : IsCompact (closure (U ∩ sphere ζ ρ)) :=
    (isCompact_sphere ζ ρ).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_sphere)
  refine subset_antisymm ?_
    (union_subset subset_closure
      (iUnion₂_subset fun _ _ => clusterSetOn_subset_closure_image))
  rw [closure_image_eq_image_union_biUnion_clusterSetOn hcomp hfc]
  refine union_subset subset_union_left (iUnion₂_subset fun w hw => ?_)
  rcases frontier_inter_sphere_subset U ζ ρ hw with hwcut | hwend
  · rw [clusterSetOn_eq_singleton_of_continuousWithinAt hwcut (hfc w hwcut)]
    exact singleton_subset_iff.mpr (subset_union_left (mem_image_of_mem f hwcut))
  · exact subset_union_right.trans' (subset_biUnion_of_mem hwend)

/-- **A cluster set along `U ∩ sphere ζ ρ` lies in the middle piece.** For `f` holomorphic and
injective on an open `U` and a point `e` of `frontier U`, every value `f` clusters at along
`U ∩ sphere ζ ρ` as `e` is approached is a boundary value of the image adherent to
`f '' (U ∩ sphere ζ ρ)`.

Both halves are already available: the cluster set along `U ∩ sphere ζ ρ` is contained in the
cluster set along the whole domain, which `TauCeti.clusterSetOn_subset_frontier_image` — properness
of a conformal map — puts on `frontier (f '' U)`; and cluster values are adherent to the image of
the approach set by `TauCeti.clusterSetOn_subset_closure_image`. -/
theorem clusterSetOn_inter_sphere_subset_frontier_inter_closure_image (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (he : e ∈ frontier U) :
    clusterSetOn f (U ∩ sphere ζ ρ) e ⊆
      frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ)) :=
  subset_inter
    (fun _ hv => clusterSetOn_subset_frontier_image hUo hd hinj he
      (clusterSetOn_mono inter_subset_left hv))
    fun _ hv => clusterSetOn_subset_closure_image hv

/-- **Taking the closure of an image crosscut adds only boundary points of the image domain.** For
`f` holomorphic and injective on an open `U`, a point adherent to the image crosscut
`f '' (U ∩ sphere ζ ρ)` either lies on it or lies on `frontier (f '' U)`: the image crosscut is
relatively closed in the image domain.

The closure decomposition is
`TauCeti.closure_image_inter_sphere_eq_union_biUnion_clusterSetOn`, and
`TauCeti.clusterSetOn_inter_sphere_subset_frontier_inter_closure_image` puts every added cluster
value on `frontier (f '' U)`. -/
theorem closure_image_inter_sphere_subset_union_frontier_image (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) :
    closure (f '' (U ∩ sphere ζ ρ)) ⊆ f '' (U ∩ sphere ζ ρ) ∪ frontier (f '' U) := by
  rw [closure_image_inter_sphere_eq_union_biUnion_clusterSetOn
    (hd.continuousOn.mono inter_subset_left)]
  exact union_subset_union_right _ (iUnion₂_subset fun _ he =>
    (clusterSetOn_inter_sphere_subset_frontier_inter_closure_image hUo hd hinj he.1).trans
      inter_subset_left)

/-- **A subset of the domain missing the crosscut has image off the closed image crosscut and the
image boundary.** If `V ⊆ U` is disjoint from `U ∩ sphere ζ ρ`, then `f '' V` avoids every `K`
contained in the closed image crosscut and `frontier (f '' U)`. Injectivity separates it from the
crosscut, relative closedness handles the closure, and openness of `f '' U` handles the image
boundary. -/
theorem disjoint_image_of_subset_closure_image_inter_sphere_union_frontier_image
    (hUo : IsOpen U) (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hVU : V ⊆ U)
    (hV : Disjoint V (U ∩ sphere ζ ρ))
    (hK : K ⊆ closure (f '' (U ∩ sphere ζ ρ)) ∪ frontier (f '' U)) : Disjoint (f '' V) K := by
  have hΩo : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hd hinj
  have hfr : Disjoint (f '' V) (frontier (f '' U)) :=
    (disjoint_frontier_iff_isOpen.mpr hΩo).symm.mono_left (image_mono hVU)
  have hKsub : K ⊆ f '' (U ∩ sphere ζ ρ) ∪ frontier (f '' U) :=
    hK.trans (union_subset
      (closure_image_inter_sphere_subset_union_frontier_image hUo hd hinj) subset_union_right)
  exact ((hV.image hinj hVU inter_subset_left).union_right hfr).mono_right hKsub

end TauCeti
