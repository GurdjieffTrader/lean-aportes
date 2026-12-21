/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.Convex.ConvexSpace.Dist` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/Convex/ConvexSpace/Dist.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.Centroid
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.Convex.ConvexSpace.Topology

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Convexity.StdSimplex

variable {M N : Type*} [Finite M]

/-- The image under the affine map with vertices `v` of the barycenter of the face spanned by
`S` has as weight vector the centroid of the weight vectors of the vertices `v m`, `m ∈ S`. -/
lemma weights_affineMapMk_subBarycenter (v : M → StdSimplex ℝ N) (S : Finset M)
    (hS : S.Nonempty) :
    ⇑(affineMapMk (R := ℝ) v (subBarycenter S hS)).weights =
      S.centroid ℝ fun m ↦ ⇑(v m).weights := by
  classical
  have := Fintype.ofFinite M
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (S.sum_centroidWeights_eq_one_of_nonempty ℝ hS)]
  ext n
  simp [weights_affineMapMk_apply, weights_subBarycenter, Finsupp.single_apply,
    Finset.sum_apply, Finset.centroidWeights_apply]

/-- Every point of an affine simplex lies in each closed ball, for the sup metric on weight
vectors, that contains all of its vertices. -/
lemma dist_weights_affineMapMk_le [Fintype N] (v : M → StdSimplex ℝ N) {q : N → ℝ} {r : ℝ}
    (h : ∀ m, dist ⇑(v m).weights q ≤ r) (w : StdSimplex ℝ M) :
    dist ⇑(affineMapMk (R := ℝ) v w).weights q ≤ r := by
  have := Fintype.ofFinite M
  have hw : ⇑(affineMapMk (R := ℝ) v w).weights = ∑ m, w.weights m • ⇑(v m).weights := by
    ext n
    simp [weights_affineMapMk_apply, Finset.sum_apply]
  rw [hw, ← Metric.mem_closedBall]
  exact (convex_closedBall q r).sum_mem (fun m _ ↦ w.weights_nonneg m) w.total_of_fintype
    fun m _ ↦ h m

end Convexity.StdSimplex
