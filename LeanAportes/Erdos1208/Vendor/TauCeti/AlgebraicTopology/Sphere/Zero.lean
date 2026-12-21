/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Sphere.Zero` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Sphere/Zero.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.FiniteDimension
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.PathComponent

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Metric Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sphere centered at zero in a one-dimensional real normed space consists of a point on it
and its antipode. For radius zero, the two points coincide. -/
theorem sphere_eq_pair_of_finrank_eq_one (h : finrank ℝ E = 1) {r : ℝ} {p : E}
    (hp : p ∈ sphere (0 : E) r) : sphere (0 : E) r = {p, -p} := by
  have hp' : ‖p‖ = r := by simpa using hp
  ext x
  simp only [mem_sphere_zero_iff_norm, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact eq_or_eq_neg_of_norm_eq_of_finrank_eq_one h (hx.trans hp'.symm)
  · rintro (rfl | rfl) <;> simpa using hp'

/-- Every sphere in a one-dimensional real normed space is finite. -/
theorem finite_sphere_of_finrank_eq_one (h : finrank ℝ E = 1) (x : E) (r : ℝ) :
    Finite (sphere x r) := by
  apply Set.finite_coe_iff.mpr
  have hs : (sphere (0 : E) r).Finite := by
    rcases (sphere (0 : E) r).eq_empty_or_nonempty with hs | ⟨p, hp⟩
    · rw [hs]
      exact Set.finite_empty
    · rw [sphere_eq_pair_of_finrank_eq_one h hp]
      simp
  have ht : ⇑(IsometryEquiv.addLeft x) '' sphere (0 : E) r = sphere x r := by simp
  rw [← ht]
  exact hs.image _

/-- If the unit sphere of a real normed space `E` injects into the unit sphere of a real normed
space of dimension `dim E + 1`, then `E` is finite-dimensional: otherwise the target has dimension
`1`, so its sphere is finite, while the sphere of an infinite-dimensional space is infinite. -/
theorem finiteDimensional_of_injective_sphere {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : sphere (0 : E) 1 → sphere (0 : F) 1}
    (hEF : finrank ℝ F = finrank ℝ E + 1) (hf : Function.Injective f) : FiniteDimensional ℝ E := by
  by_contra hE
  rw [Module.finrank_of_not_finite hE, zero_add] at hEF
  have := finite_sphere_of_finrank_eq_one hEF (0 : F) 1
  exact hE (finiteDimensional_of_finite_sphere (.of_injective f hf))

/-- Every sphere in a one-dimensional real normed space is discrete. -/
theorem discreteTopology_sphere_of_finrank_eq_one (h : finrank ℝ E = 1) (x : E) (r : ℝ) :
    DiscreteTopology (sphere x r) :=
  have := finite_sphere_of_finrank_eq_one h x r
  inferInstance

/-- On the unit sphere of a one-dimensional real normed space, a point and its antipode lie in
distinct path components. -/
theorem zerothHomotopy_mk_neg_ne (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    ZerothHomotopy.mk (-p) ≠ ZerothHomotopy.mk p :=
  have := discreteTopology_sphere_of_finrank_eq_one h 0 1
  fun hc ↦ ne_neg_of_mem_unit_sphere ℝ p
    (ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace hc).symm

/-- On the unit sphere of a one-dimensional real normed space, the path component of `-p` is the
unique path component other than that of `p`. -/
@[instance_reducible]
def zerothHomotopySphereUnique (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    Unique {c : ZerothHomotopy (sphere (0 : E) 1) // c ≠ ZerothHomotopy.mk p} :=
  haveI := discreteTopology_sphere_of_finrank_eq_one h 0 1
  { default := ⟨ZerothHomotopy.mk (-p), zerothHomotopy_mk_neg_ne h p⟩
    uniq := by
      rintro ⟨c, hc⟩
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
      have hx : (x : E) ∈ ({(p : E), -(p : E)} : Set E) :=
        sphere_eq_pair_of_finrank_eq_one h p.2 ▸ x.2
      rcases hx with hx | hx
      · exact absurd (congrArg ZerothHomotopy.mk (Subtype.ext hx)) hc
      · exact Subtype.ext (congrArg ZerothHomotopy.mk (Subtype.ext hx)) }

end TauCeti
