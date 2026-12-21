/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Circle.Arc` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Circle/Arc.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Connected.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Real Set
open scoped Topology

/-- **Translating the angles by a full turn does not change a closed arc.** -/
theorem _root_.Circle.image_exp_Icc_add_two_pi (a b : ℝ) :
    Circle.exp '' Icc (a + 2 * π) (b + 2 * π) = Circle.exp '' Icc a b := by
  rw [← image_add_const_Icc, ← image_comp]
  exact image_congr fun x _ => Circle.exp_add_two_pi x

/-- **A nonempty closed preconnected proper subset of the circle is a closed arc.** The two angles
are less than a full turn apart, so `Circle.exp` is injective on the interval carrying them, and the
degenerate case `a = b` is a single point.

Closedness is what forces the arc to be closed: the set is compact, `Circle` being compact, and a
compact connected subset of the line is a closed interval. -/
theorem exists_eq_circleExp_image_Icc {T : Set Circle} (hT : IsClosed T) (hpre : IsPreconnected T)
    (hne : T.Nonempty) (hTuniv : T ≠ univ) :
    ∃ a b : ℝ, a ≤ b ∧ b - a < 2 * π ∧ T = Circle.exp '' Icc a b := by
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem T).mp hTuniv
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  set K : Set ℝ := Circle.exp ⁻¹' T ∩ Icc t (t + 2 * π)
  have hKcompact : IsCompact K := isCompact_Icc.inter_left (hT.preimage Circle.exp.continuous)
  have himg : Circle.exp '' K = T := by
    rw [image_preimage_inter, Circle.periodic_exp.image_Icc two_pi_pos,
      Circle.exp_surjective.range_eq, inter_univ]
  -- `K` avoids both endpoints of the period, since both are sent to the missing point `z`.
  have hKsub : K ⊆ Ioo t (t + 2 * π) := by
    rintro x ⟨hxT, hxI⟩
    refine ⟨hxI.1.lt_of_ne ?_, hxI.2.lt_of_ne ?_⟩ <;> rintro rfl
    · exact hz hxT
    · exact hz (by rwa [mem_preimage, Circle.exp_add_two_pi] at hxT)
  have hinj : InjOn Circle.exp K :=
    (Circle.exp_injOn_Ioc (by simp)).mono (hKsub.trans Ioo_subset_Ioc_self)
  have hKne : K.Nonempty := image_nonempty.mp (himg ▸ hne)
  have hKpre : IsPreconnected K := (hKcompact.isPreconnected_image_iff_of_injOn
    Circle.exp.continuous.continuousOn hinj).mp (himg ▸ hpre)
  have hKeq : K = Icc (sInf K) (sSup K) := eq_Icc_of_connected_compact ⟨hKne, hKpre⟩ hKcompact
  have hle : sInf K ≤ sSup K := nonempty_Icc.mp (hKeq ▸ hKne)
  have hIsub : Icc (sInf K) (sSup K) ⊆ Ioo t (t + 2 * π) := hKeq ▸ hKsub
  refine ⟨sInf K, sSup K, hle, ?_, by rw [← hKeq, himg]⟩
  linarith [(hIsub (left_mem_Icc.mpr hle)).1, (hIsub (right_mem_Icc.mpr hle)).2]

/-- **The complement of a closed arc of the circle is the complementary open arc.** The two arcs
share their endpoints' angles: `Circle.exp '' Set.Icc a b` is complemented by
`Circle.exp '' Set.Ioo b (a + 2 * π)`. No constraint on the angles is needed: when `b < a` the
closed arc is empty and the open arc spans more than a full turn, and when `2 * π ≤ b - a` the
closed arc is the whole circle and the open arc is empty. Read left to right this removes a
complement, so it is the normal form a consumer should reach for. -/
@[simp]
theorem compl_circleExp_image_Icc (a b : ℝ) :
    (Circle.exp '' Icc a b)ᶜ = Circle.exp '' Ioo b (a + 2 * π) := by
  rcases lt_or_ge b a with hba | hab
  · -- The closed arc is empty; the open arc contains a full period `Ioc b (b + 2 * π)`.
    rw [Icc_eq_empty_of_lt hba, image_empty, compl_empty, eq_comm, ← univ_subset_iff,
      ← Circle.exp_surjective.range_eq, ← Circle.periodic_exp.image_Ioc two_pi_pos b]
    exact image_mono (Ioc_subset_Ioo_right (by linarith))
  rcases le_or_gt (2 * π) (b - a) with hge | hlt
  · -- The closed arc contains a full period `Icc a (a + 2 * π)`; the open arc is empty.
    rw [Ioo_eq_empty_of_le (by linarith), image_empty, compl_empty_iff, ← univ_subset_iff,
      ← Circle.exp_surjective.range_eq, ← Circle.periodic_exp.image_Icc two_pi_pos a]
    exact image_mono (Icc_subset_Icc_right (by linarith))
  -- Otherwise read both arcs off the period `Ioc b (b + 2 * π)`, on which `Circle.exp` is
  -- injective, with the closed arc translated to `Icc (a + 2 * π) (b + 2 * π)`.
  have hbsub : Icc (a + 2 * π) (b + 2 * π) ⊆ Ioc b (b + 2 * π) := fun x hx =>
    ⟨by linarith [hx.1], hx.2⟩
  have hdiff : Ioc b (b + 2 * π) \ Icc (a + 2 * π) (b + 2 * π) = Ioo b (a + 2 * π) := by
    ext x
    simp only [mem_sdiff, mem_Ioc, mem_Icc, mem_Ioo]
    grind
  rw [← Circle.image_exp_Icc_add_two_pi a b, compl_eq_univ_sdiff,
    ← Circle.exp_surjective.range_eq, ← Circle.periodic_exp.image_Ioc two_pi_pos b,
    ← (Circle.exp_injOn_Ioc (by simp)).image_sdiff_subset hbsub, hdiff]

end TauCeti
