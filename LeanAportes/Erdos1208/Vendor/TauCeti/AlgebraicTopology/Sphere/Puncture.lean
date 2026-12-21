/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Sphere.Puncture` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Sphere/Puncture.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
The contraction of a punctured sphere onto the antipode of the puncture is the standard one,
as in Hatcher, *Algebraic Topology*, Section 1.1.
 -/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Order.Interval.Set.ProjIcc
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Topology.Homotopy.Affine

set_option autoImplicit true
set_option relaxedAutoImplicit true

-- Private: these supply the affine homotopy and the antipode inequality used in proofs below.

public section

noncomputable section

open Metric NormedSpace
open scoped unitInterval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smul_sub_smul_ne_zero_of_ne {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    (hxp : x ≠ p) (u : ℝ) : (1 - u) • x - u • p ≠ 0 := by
  intro h
  have h' : (1 - u) • x = u • p := by rwa [sub_eq_zero] at h
  have habs : |1 - u| = |u| := by
    simpa [norm_smul, hx, hp, Real.norm_eq_abs] using congrArg norm h'
  have hu : u = 1 / 2 := by
    have hsquare := congrArg (fun r : ℝ => r ^ 2) habs
    simp only [sq_abs] at hsquare
    nlinarith
  refine hxp ?_
  have h2 : (2 : ℝ) • ((1 - u) • x) = (2 : ℝ) • (u • p) := by rw [h']
  rw [smul_smul, smul_smul, hu] at h2
  norm_num at h2
  exact h2

/-- Radial projection of the straight-line homotopy from `f` to `g`, available whenever that
segment never meets the origin. -/
private noncomputable def normalizeSegmentToSphere {Y : Type*} [TopologicalSpace Y]
    (f g : Y → E) (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ z : I × Y, (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2 ≠ 0) :
    C(I × Y, sphere (0 : E) 1) :=
  let F : C(Y, E) := ⟨f, hf⟩
  let G : C(Y, E) := ⟨g, hg⟩
  normalizeToSphere (ContinuousMap.Homotopy.affine F G)
    (ContinuousMap.Homotopy.affine F G).continuous fun z => by
      have hline : (ContinuousMap.Homotopy.affine F G) z =
          (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2 := by
        rw [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module]
        rfl
      rw [hline]
      exact h0 z

section Segment

variable {Y : Type*} [TopologicalSpace Y] {f g : Y → E} {hf : Continuous f} {hg : Continuous g}
  {h0 : ∀ z : I × Y, (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2 ≠ 0}

/-- The underlying vector of the segment homotopy at `(u, y)` is the normalization of the point
of the segment from `f y` to `g y` at time `u`. -/
private theorem coe_normalizeSegmentToSphere_apply (u : I) (y : Y) :
    ((normalizeSegmentToSphere f g hf hg h0 (u, y) : sphere (0 : E) 1) : E) =
      normalize ((1 - (u : ℝ)) • f y + (u : ℝ) • g y) := by
  rw [normalizeSegmentToSphere, coe_normalizeToSphere_apply,
    ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module]
  rfl

/-- The segment homotopy starts at the radial projection of `f`. -/
private theorem coe_normalizeSegmentToSphere_zero_left (y : Y) :
    ((normalizeSegmentToSphere f g hf hg h0 (0, y) : sphere (0 : E) 1) : E) = normalize (f y) := by
  rw [coe_normalizeSegmentToSphere_apply]
  simp

/-- The segment homotopy ends at the radial projection of `g`. -/
private theorem coe_normalizeSegmentToSphere_one_left (y : Y) :
    ((normalizeSegmentToSphere f g hf hg h0 (1, y) : sphere (0 : E) 1) : E) = normalize (g y) := by
  rw [coe_normalizeSegmentToSphere_apply]
  simp

end Segment

private theorem normalize_smul_sub_smul_ne_of_ne {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    (hxp : x ≠ p) (u : I) : normalize ((1 - (u : ℝ)) • x - (u : ℝ) • p) ≠ p := by
  let v := (1 - (u : ℝ)) • x - (u : ℝ) • p
  have hv0 : v ≠ 0 := smul_sub_smul_ne_zero_of_ne hx hp hxp u
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  intro hvp
  have hscale : ‖v‖ • p = v := by
    rw [← hvp]
    exact norm_smul_normalize v
  have heq : (‖v‖ + (u : ℝ)) • p = (1 - (u : ℝ)) • x := by
    rw [add_smul, hscale]
    simp only [v]
    abel
  have hleft : 0 < ‖v‖ + (u : ℝ) := add_pos_of_pos_of_nonneg hvnorm u.2.1
  have hright : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.2.2
  have hcoeff : ‖v‖ + (u : ℝ) = 1 - (u : ℝ) := by
    simpa [norm_smul, hp, hx, Real.norm_eq_abs, abs_of_pos hleft, abs_of_nonneg hright] using
      congrArg norm heq
  have hright' : 0 < 1 - (u : ℝ) := hcoeff ▸ hleft
  rw [hcoeff] at heq
  have hinv := congrArg (fun y : E => (1 - (u : ℝ))⁻¹ • y) heq
  simp only [smul_smul, inv_mul_cancel₀ hright'.ne', one_smul] at hinv
  exact hxp hinv.symm

/-- **The unit sphere minus one point is contractible.** Radial projection of the segment towards
the antipode of the deleted point gives a contraction that stays inside the punctured sphere. -/
theorem contractibleSpace_sphere_compl_singleton (p : sphere (0 : E) 1) :
    ContractibleSpace ({p}ᶜ : Set (sphere (0 : E) 1)) := by
  refine (contractible_iff_id_nullhomotopic _).mpr ?_
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  let inclusion : ({p}ᶜ : Set (sphere (0 : E) 1)) → E := fun q =>
    ((q : sphere (0 : E) 1) : E)
  have hinclusion : Continuous inclusion := continuous_subtype_val.comp continuous_subtype_val
  have hsegment : ∀ z : I × ({p}ᶜ : Set (sphere (0 : E) 1)),
      (1 - (z.1 : ℝ)) • inclusion z.2 + (z.1 : ℝ) • (-(p : E)) ≠ 0 := by
    rintro ⟨u, q⟩
    simpa only [inclusion, smul_neg, sub_eq_add_neg] using smul_sub_smul_ne_zero_of_ne
      (mem_sphere_zero_iff_norm.mp (q : sphere (0 : E) 1).2) hp
      (fun hq => q.2 (Set.mem_singleton_iff.mpr (Subtype.ext hq))) u
  let G := normalizeSegmentToSphere inclusion (fun _ => -(p : E))
    hinclusion continuous_const hsegment
  have hGne : ∀ z, G z ≠ p := by
    rintro ⟨u, q⟩ hG
    refine normalize_smul_sub_smul_ne_of_ne
      (mem_sphere_zero_iff_norm.mp (q : sphere (0 : E) 1).2) hp
      (fun hq => q.2 (Set.mem_singleton_iff.mpr (Subtype.ext hq))) u ?_
    have hval := congrArg Subtype.val hG
    simpa only [G, coe_normalizeSegmentToSphere_apply, inclusion, smul_neg,
      ← sub_eq_add_neg] using hval
  have hneg : -p ≠ p := (ne_neg_of_mem_unit_sphere ℝ p).symm
  refine ⟨⟨-p, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff]⟩, ⟨?_⟩⟩
  exact
    { toFun := fun z => ⟨G z,
        by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hGne z⟩
      continuous_toFun := G.continuous.subtype_mk fun z => by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hGne z
      map_zero_left := fun q => by
        apply Subtype.ext ∘ Subtype.ext
        rw [coe_normalizeSegmentToSphere_zero_left]
        exact normalize_eq_self_of_norm_eq_one
          (mem_sphere_zero_iff_norm.mp (q : sphere (0 : E) 1).2)
      map_one_left := fun q => by
        apply Subtype.ext ∘ Subtype.ext
        rw [coe_normalizeSegmentToSphere_one_left]
        simp only [ContinuousMap.const_apply, Subtype.coe_mk, coe_neg_sphere, normalize_neg,
          normalize_eq_self_of_norm_eq_one hp] }

end TauCeti

end
