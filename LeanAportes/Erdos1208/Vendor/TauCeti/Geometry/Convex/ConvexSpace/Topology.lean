/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.Convex.ConvexSpace.Topology` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/Convex/ConvexSpace/Topology.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Convexity.StdSimplex

variable {R : Type*} [PartialOrder R] {M N : Type*}

section Semiring

variable [Semiring R] [IsStrictOrderedRing R]

/-- The weights of the affine map with vertices `v`, evaluated at a point with finitely many
vertices, are the corresponding convex combinations of the weights of the vertices. -/
@[simp]
lemma weights_affineMapMk_apply [Fintype M] (v : M → StdSimplex R N) (w : StdSimplex R M)
    (n : N) :
    (affineMapMk v w).weights n = ∑ m, w.weights m * (v m).weights n := by
  simp [affineMapMk_apply, iConvexComb, Finsupp.sum_mapDomain_index, add_smul,
    Finsupp.sum_fintype]

end Semiring

variable [Ring R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- An affine map between standard simplices is continuous. -/
lemma continuous_affineMapMk (v : M → StdSimplex R N) :
    Continuous (affineMapMk (R := R) v) := by
  classical
  rw [continuous_iff]
  intro ι _ g
  have := Fintype.ofFinite ι
  -- The finitely many vertices `v (g i)` are supported in a finite set `S` of vertices of the
  -- target, so the restricted map factors through the finite standard simplex on `S`.
  let S : Finset N := Finset.univ.biUnion fun i ↦ (v (g i)).weights.support
  have hS (i : ι) : v (g i) ∈ Set.range (map ((↑) : S → N)) := by
    refine (mem_range_map_iff _ _).2 fun n hn ↦ by_contra fun h ↦ hn ⟨⟨n, ?_⟩, rfl⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩
  choose u hu using hS
  have hcomp : ⇑(affineMapMk (R := R) v) ∘ map g = map (↑) ∘ affineMapMk u := by
    funext w
    simp [affineMapMk_apply, map_iConvexComb, hu]
  rw [hcomp]
  refine (continuous_map R _).comp ?_
  rw [(isEmbedding_toFun_comp_weights R S).continuous_iff, continuous_pi_iff]
  intro n
  simp only [Function.comp_def, weights_affineMapMk_apply]
  fun_prop

/-- The affine map with vertices `v` between standard simplices, as a continuous map. -/
noncomputable def continuousAffineMapMk (v : M → StdSimplex R N) :
    C(StdSimplex R M, StdSimplex R N) :=
  ⟨affineMapMk v, continuous_affineMapMk v⟩

@[simp]
lemma continuousAffineMapMk_apply (v : M → StdSimplex R N) (w : StdSimplex R M) :
    continuousAffineMapMk v w = affineMapMk v w := (rfl)

/-- A standard simplex over a Hausdorff ring is Hausdorff. -/
instance t2Space [T2Space R] : T2Space (StdSimplex R N) :=
  .of_injective_continuous (f := fun t : StdSimplex R N ↦ ⇑t.weights)
    (fun _ _ h ↦ ext (DFunLike.coe_injective h)) (continuous_pi (continuous_weights_apply R))

end Convexity.StdSimplex
