/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Sphere.Equator` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Sphere/Equator.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
This is the deformation retraction of `Sⁿ ∖ {±p}` onto the equator `Sⁿ⁻¹` used in Hatcher,
*Algebraic Topology*, Section 2.2, to compute the homology of spheres.
 -/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Quotient
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Disk
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homotopy.Path
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Sphere.Zero
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.Ball
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Ray

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open Metric Module NormedSpace
open scoped unitInterval ContinuousMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Subspace

variable (K : Submodule ℝ E) [K.HasOrthogonalProjection]

/-- Radial projection of the orthogonal projection onto `Kᗮ`, retracting the unit sphere minus
`K` onto the unit sphere of `Kᗮ`. -/
private def toSphereOrthogonal :
    C({x : sphere (0 : E) 1 | (x : E) ∉ K}, sphere (0 : Kᗮ) 1) :=
  normalizeToSphere (fun x => Kᗮ.orthogonalProjectionOnto ((x : sphere (0 : E) 1) : E))
    ((ContinuousLinearMap.continuous _).comp (continuous_subtype_val.comp continuous_subtype_val))
    (fun x => by simpa only [ne_eq, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      Submodule.orthogonal_orthogonal, Set.mem_ofPred_eq] using x.2)

private lemma coe_toSphereOrthogonal_apply (x : {x : sphere (0 : E) 1 | (x : E) ∉ K}) :
    ((toSphereOrthogonal K x : Kᗮ) : E) =
      normalize (Kᗮ.starProjection ((x : sphere (0 : E) 1) : E)) := by
  simp [toSphereOrthogonal, NormedSpace.normalize]

/-- The inclusion of the unit sphere of `Kᗮ` into the unit sphere minus `K`. -/
private def ofSphereOrthogonal :
    C(sphere (0 : Kᗮ) 1, {x : sphere (0 : E) 1 | (x : E) ∉ K}) where
  toFun y := ⟨⟨((y : Kᗮ) : E),
    mem_sphere_zero_iff_norm.2 ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere y))⟩,
    fun h => ne_zero_of_mem_unit_sphere y
      ((Submodule.mem_left_iff_eq_zero_of_disjoint K.orthogonal_disjoint).1 h)⟩
  continuous_toFun := by fun_prop

/-- Retracting the unit sphere of `Kᗮ` onto itself is the identity. -/
private lemma toSphereOrthogonal_comp_ofSphereOrthogonal :
    (toSphereOrthogonal K).comp (ofSphereOrthogonal K) = ContinuousMap.id _ := by
  ext y
  rw [ContinuousMap.comp_apply, coe_toSphereOrthogonal_apply]
  simp [ofSphereOrthogonal, normalize_eq_self_of_norm_eq_one
    ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere y))]

/-- The deformation of the unit sphere minus `K` onto the unit sphere of `Kᗮ`: at time `t` a point
`x` moves to the normalization of `x - t • π x`, where `π` is the orthogonal projection onto
`K`. -/
private def deformation :
    ContinuousMap.Homotopy (ContinuousMap.id _)
      ((ofSphereOrthogonal K).comp (toSphereOrthogonal K)) :=
  let g : I × {x : sphere (0 : E) 1 | (x : E) ∉ K} → E := fun z =>
    ((z.2 : sphere (0 : E) 1) : E) - (z.1 : ℝ) • K.starProjection (z.2 : sphere (0 : E) 1)
  have hg : Continuous g := by fun_prop
  have hgK : ∀ z, g z ∉ K := fun z =>
    (K.sub_mem_iff_left (K.smul_mem z.1 (K.starProjection_apply_mem _))).not.mpr z.2.2
  have hg0 : ∀ z, g z ≠ 0 := fun z h => hgK z
    ((congrArg (· ∈ K) h).mpr K.zero_mem)
  have hmem : ∀ z, normalizeToSphere g hg hg0 z ∈ {x : sphere (0 : E) 1 | (x : E) ∉ K} :=
    fun z h => by
      apply hgK z
      simpa using K.smul_mem ‖g z‖ h
  { toFun z := ⟨_, hmem z⟩
    continuous_toFun := (ContinuousMap.continuous _).subtype_mk hmem
    map_zero_left x := by
      refine Subtype.ext (Subtype.ext ?_)
      simp [g, normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.1 (x : sphere (0 : E) 1).2)]
    map_one_left x := by
      refine Subtype.ext (Subtype.ext ?_)
      simp only [coe_normalizeToSphere_apply, Set.Icc.coe_one, ContinuousMap.comp_apply, g]
      simp [ofSphereOrthogonal, coe_toSphereOrthogonal_apply,
        Submodule.starProjection_orthogonal_val] }

/-- **The unit sphere minus a subspace is homotopy equivalent to the unit sphere of its orthogonal
complement.** For a subspace `K` of a real inner product space `E` with an orthogonal projection,
the points of the unit sphere of `E` outside `K` form a space homotopy equivalent to the unit
sphere of `Kᗮ`: radial projection of the orthogonal projection onto `Kᗮ` is a homotopy inverse of
the inclusion. -/
def sphereDiffHomotopyEquiv :
    {x : sphere (0 : E) 1 | (x : E) ∉ K} ≃ₕ sphere (0 : Kᗮ) 1 where
  toFun := toSphereOrthogonal K
  invFun := ofSphereOrthogonal K
  left_inv := ⟨(deformation K).symm⟩
  right_inv := by
    rw [toSphereOrthogonal_comp_ofSphereOrthogonal]

end Subspace

variable (p : sphere (0 : E) 1)

/-- **The sphere minus two antipodal points is homotopy equivalent to the equator.** For a point
`p` of the unit sphere of a real inner product space `E`, the unit sphere minus `p` and `-p` is
homotopy equivalent to the unit sphere of the orthogonal complement `(ℝ ∙ p)ᗮ`: radial projection
of the orthogonal projection is a homotopy inverse of the inclusion. -/
def equatorHomotopyEquiv :
    ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)) ≃ₕ sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 :=
  (Homeomorph.setCongr (compl_singleton_inter_compl_singleton_neg_eq p)).toHomotopyEquiv.trans
    (sphereDiffHomotopyEquiv (ℝ ∙ (p : E)))

variable {p}

section sphereEquator

open scoped Topology.Homotopy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V} {k : ℕ}

end sphereEquator

end TauCeti
