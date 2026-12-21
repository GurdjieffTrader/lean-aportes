/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Normed.Field.Inversion` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Normed/Field/Inversion.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Bornology.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Topology.MetricSpace.Bounded

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Filter Metric Set Topology

section DivisionRing

variable {𝕜 : Type*} [DivisionRing 𝕜] {q : 𝕜}

/-- The map `w ↦ q + w⁻¹` inverts the inversion `z ↦ (z - q)⁻¹`: it is a bijection from the
inverted image of any set `S` back onto `S`. -/
theorem bijOn_add_inv_image_inv_sub (S : Set 𝕜) :
    BijOn (fun w : 𝕜 => q + w⁻¹) ((fun z : 𝕜 => (z - q)⁻¹) '' S) S :=
  BijOn.symm ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    (inv_injective.comp (sub_left_injective (b := q))).injOn.bijOn_image

/-- The inversion `z ↦ (z - q)⁻¹` is a bijection of `𝕜` (sending `q` to `0⁻¹ = 0`) with inverse
`w ↦ q + w⁻¹`, so it maps any set onto the preimage of that set under `w ↦ q + w⁻¹`. -/
theorem image_inv_sub_eq_preimage_add_inv (S : Set 𝕜) :
    (fun z : 𝕜 => (z - q)⁻¹) '' S = (fun w : 𝕜 => q + w⁻¹) ⁻¹' S :=
  congrFun (image_eq_preimage_of_inverse (f := fun z : 𝕜 => (z - q)⁻¹)
    (g := fun w : 𝕜 => q + w⁻¹) (fun _ => by simp) fun _ => by simp) S

end DivisionRing

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] {K : Set 𝕜}

section UnitBall

/-- Inversion is a bijection from the closed exterior `(ball 0 1)ᶜ` of the unit ball onto the
punctured closed unit ball. -/
theorem bijOn_inv_compl_ball_one :
    BijOn (fun w : 𝕜 => w⁻¹) (ball 0 1)ᶜ (closedBall 0 1 \ {0}) :=
  (Equiv.inv 𝕜).bijOn fun w => Iff.symm <| by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [hw, inv_le_one₀ (norm_pos_iff.mpr hw)]

/-- Inversion is a bijection from the exterior `(closedBall 0 1)ᶜ` of the closed unit ball onto
the punctured open unit ball. -/
theorem bijOn_inv_compl_closedBall_one :
    BijOn (fun w : 𝕜 => w⁻¹) (closedBall 0 1)ᶜ (ball 0 1 \ {0}) :=
  (Equiv.inv 𝕜).bijOn fun w => Iff.symm <| by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [hw, inv_lt_one₀ (norm_pos_iff.mpr hw)]

/-- Inversion is a bijection of the unit sphere. -/
theorem bijOn_inv_sphere_one : BijOn (fun w : 𝕜 => w⁻¹) (sphere 0 1) (sphere 0 1) :=
  (Equiv.inv 𝕜).bijOn fun w => Iff.symm <| by simp

end UnitBall

section Completion

variable {q : 𝕜} {U : Set 𝕜}

/-- Inverting a set `U` about a point `q` outside its closure gives a bounded set. -/
theorem isBounded_image_inv_sub (hq : q ∉ closure U) :
    IsBounded ((fun z : 𝕜 => (z - q)⁻¹) '' U) := by
  -- a ball about `q` misses `U`, so the inversion is bounded by the inverse of its radius
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl q hq
  refine isBounded_iff_forall_norm_le.mpr ⟨r⁻¹, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hrz : r ≤ ‖z - q‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact not_lt.mp fun h => hrU (mem_ball'.mpr h) (subset_closure hz)
  rw [norm_inv]
  exact inv_anti₀ hr hrz

/-- Inverting an open set `U` with bounded complement about any point `q`, and adding `0`, the
image of infinity, gives an open set: `U` contains a neighbourhood of infinity, which the inversion
carries onto a punctured neighbourhood of `0`. -/
theorem isOpen_insert_zero_image_inv_sub (hUo : IsOpen U) (hUc : IsBounded Uᶜ) :
    IsOpen (insert 0 ((fun z : 𝕜 => (z - q)⁻¹) '' U)) := by
  obtain ⟨R, hR, hRU⟩ := hUc.subset_ball_lt 0 q
  rw [image_inv_sub_eq_preimage_add_inv, isOpen_iff_mem_nhds]
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · -- a point `w ≠ 0` with `‖w‖ < R⁻¹` is sent by `w ↦ q + w⁻¹` outside `ball q R`
    refine Filter.mem_of_superset (ball_mem_nhds 0 (inv_pos.mpr hR)) fun w hw => ?_
    rcases eq_or_ne w 0 with rfl | hw0
    · exact mem_insert _ _
    refine mem_insert_of_mem _ (mem_preimage.mpr (not_not.mp fun h => ?_))
    have hRw : R < ‖w‖⁻¹ :=
      (lt_inv_comm₀ hR (norm_pos_iff.mpr hw0)).mpr (by simpa using hw)
    have hin := hRU h
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_inv] at hin
    exact lt_asymm hin hRw
  · exact Filter.mem_of_superset
      ((continuousAt_const.add (continuousAt_inv₀ hw0)).preimage_mem_nhds
        (hUo.mem_nhds ((mem_insert_iff.mp hw).resolve_left hw0)))
      (subset_insert _ _)

/-- Inverting any set `U` about any point `q` and adding `0`, the image of infinity, commutes with
taking closures. -/
theorem closure_insert_zero_image_inv_sub :
    closure (insert 0 ((fun z : 𝕜 => (z - q)⁻¹) '' U)) =
      insert 0 ((fun z : 𝕜 => (z - q)⁻¹) '' closure U) := by
  rw [insert_eq, closure_union, closure_singleton, ← insert_eq]
  refine Subset.antisymm (insert_subset (mem_insert _ _) fun w hw => ?_)
    (insert_subset (mem_insert _ _) ?_)
  · -- away from `0`, the inverse map `w ↦ q + w⁻¹` is continuous
    rcases eq_or_ne w 0 with rfl | hw0
    · exact mem_insert _ _
    have hg : ContinuousAt (fun w : 𝕜 => q + w⁻¹) w :=
      continuousAt_const.add (continuousAt_inv₀ hw0)
    rw [image_inv_sub_eq_preimage_add_inv] at hw ⊢
    have hgw := mem_closure_image hg hw
    exact mem_insert_of_mem _ (closure_mono (image_preimage_subset _ _) hgw)
  · -- away from `q`, the inversion is continuous; it sends `q` itself to `0`
    rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_ne z q with rfl | hzq
    · simp
    exact mem_insert_of_mem _ (mem_closure_image
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hzq)) hz)

/-- Inverting an unbounded set `U` about any point `q`, the closure of the image is the image of the
closure together with `0`, the image of infinity. -/
theorem closure_image_inv_sub (hUb : ¬IsBounded U) :
    closure ((fun z : 𝕜 => (z - q)⁻¹) '' U) = insert 0 ((fun z : 𝕜 => (z - q)⁻¹) '' closure U) := by
  -- `U` reaches infinity, where the inversion tends to `0`
  have h0 : (0 : 𝕜) ∈ closure ((fun z : 𝕜 => (z - q)⁻¹) '' U) := by
    have : NeBot (cobounded 𝕜 ⊓ 𝓟 U) := by
      rw [neBot_iff, Ne, inf_principal_eq_bot, ← isBounded_def]
      exact hUb
    exact mem_closure_of_tendsto
      ((tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded q)).mono_left inf_le_left)
      (mem_inf_of_right (mem_principal.mpr fun z hz => mem_image_of_mem _ hz))
  rw [← closure_insert_zero_image_inv_sub, insert_eq, closure_union, closure_singleton,
    ← insert_eq, insert_eq_of_mem h0]

/-- Inverting an open set `U` with bounded complement about a point `q` outside its closure, and
adding `0`, the image of infinity, the frontier of the resulting open set is the inverted frontier
of `U`. -/
theorem frontier_insert_zero_image_inv_sub (hUo : IsOpen U) (hq : q ∉ closure U)
    (hUc : IsBounded Uᶜ) :
    frontier (insert 0 ((fun z : 𝕜 => (z - q)⁻¹) '' U)) =
      (fun z : 𝕜 => (z - q)⁻¹) '' frontier U := by
  have h0 : (0 : 𝕜) ∉ (fun z : 𝕜 => (z - q)⁻¹) '' closure U := by
    rintro ⟨z, hz, hz0⟩
    rw [inv_eq_zero, sub_eq_zero] at hz0
    exact hq (hz0 ▸ hz)
  rw [(isOpen_insert_zero_image_inv_sub hUo hUc).frontier_eq,
    closure_insert_zero_image_inv_sub, insert_sdiff_of_mem _ (mem_insert _ _),
    sdiff_insert_of_notMem h0,
    ← image_sdiff (f := fun z : 𝕜 => (z - q)⁻¹) (inv_injective.comp (sub_left_injective (b := q))),
    ← hUo.frontier_eq]

end Completion

end TauCeti
