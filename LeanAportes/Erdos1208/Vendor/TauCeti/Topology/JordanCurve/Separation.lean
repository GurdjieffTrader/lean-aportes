/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.JordanCurve.Separation` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/JordanCurve/Separation.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Arc

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set Topology

variable {X : Type*} [TopologicalSpace X] {C : Set X} {p q : X} {r : ℝ}

/-- **A Jordan curve is the union of two closed arcs meeting in two given points.** For `p ≠ q` on
a Jordan curve `C` there are compact connected sets `A` and `B` with `A ∪ B = C` and
`A ∩ B = {p, q}`: the images of the closed arcs `Circle.path z w` and `Circle.path w z` of the
circle, where `z` and `w` correspond to `p` and `q`. For `p = q` take `A = C` and `B = {p}`. -/
theorem IsJordanCurve.exists_isCompact_isConnected_union_eq_inter_eq_pair (h : IsJordanCurve C)
    (hp : p ∈ C) (hq : q ∈ C) :
    ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ IsConnected A ∧ IsConnected B ∧
      A ∪ B = C ∧ A ∩ B = {p, q} := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨C, {p}, h.isCompact, isCompact_singleton, h.isConnected, isConnected_singleton,
      union_eq_self_of_subset_right (singleton_subset_iff.2 hp),
      by simpa using inter_eq_right.2 (singleton_subset_iff.2 hp)⟩
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  have hzw : e ⟨p, hp⟩ ≠ e ⟨q, hq⟩ := fun hh => hpq (congrArg Subtype.val (e.injective hh))
  set z := e ⟨p, hp⟩
  set w := e ⟨q, hq⟩
  have hg := continuous_jordanParam e
  refine ⟨jordanParam e '' range (Circle.path z w), jordanParam e '' range (Circle.path w z),
    (isCompact_range (Circle.path z w).continuous).image hg,
    (isCompact_range (Circle.path w z).continuous).image hg,
    (isConnected_range (Circle.path z w).continuous).image _ hg.continuousOn,
    (isConnected_range (Circle.path w z).continuous).image _ hg.continuousOn, ?_, ?_⟩
  · rw [← image_union, Circle.range_path_union_range_path hzw, image_univ, range_jordanParam]
  · rw [← image_inter (jordanParam_injective e), Circle.range_path_inter_range_path hzw,
      image_pair, jordanParam_apply_apply, jordanParam_apply_apply]

end TauCeti
