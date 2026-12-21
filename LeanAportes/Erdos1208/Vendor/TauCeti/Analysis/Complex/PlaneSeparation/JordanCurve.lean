/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/PlaneSeparation/JordanCurve.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* J. R. Munkres, *Topology*, §61–63.
* S. Janiszewski, *Sur les coupures du plan faites par les continus*, Prace Mat.-Fiz. **26**
  (1913).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.FilledHull
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Separation
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.SmallArc
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Subcontinuum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.ContinuousLog.Path
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ConnectedComponents

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set

/-- **A simple arc does not separate the plane.** The complement of the range of an injective
path in `ℂ` is connected. -/
theorem _root_.Path.isConnected_compl_range_of_injective {p q : ℂ} (γ : Path p q)
    (hγ : Function.Injective γ) : IsConnected (range γ)ᶜ := by
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  refine ⟨nonempty_compl.mpr fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hK.isBounded),
    isPreconnected_of_forall_pair fun a ha b hb => ?_⟩
  exact ⟨connectedComponentIn (range γ)ᶜ a, connectedComponentIn_subset _ _,
    mem_connectedComponentIn ha,
    mem_connectedComponentIn_of_hasContinuousLogOn hK.isClosed hK.isBounded
      (hasContinuousLogOn_sub_div_sub_range_of_injective_path γ hγ ha hb),
    isPreconnected_connectedComponentIn⟩

/-- **A proper subcontinuum of a Jordan curve does not separate the plane.** If `S` is a compact
preconnected subset of a Jordan curve `C ⊆ ℂ` with `S ≠ C`, then `Sᶜ` is connected. -/
theorem IsJordanCurve.isConnected_compl_of_ne {C S : Set ℂ} (h : IsJordanCurve C) (hSC : S ⊆ C)
    (hS : IsCompact S) (hpre : IsPreconnected S) (hSne : S ≠ C) : IsConnected Sᶜ := by
  -- such a subcontinuum is a point or a simple arc, and neither separates `ℂ`
  rcases h.subsingleton_or_exists_injective_path hSC hS hpre hSne with
    hsub | ⟨p, q, γ, hγ, rfl⟩
  · refine hsub.countable.isConnected_compl_of_one_lt_rank ?_
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  · exact γ.isConnected_compl_range_of_injective hγ

/-- **The Jordan separation theorem.** The complement of a Jordan curve in the plane is not
preconnected. -/
theorem IsJordanCurve.not_isPreconnected_compl {C : Set ℂ} (h : IsJordanCurve C) :
    ¬ IsPreconnected Cᶜ := by
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.mp h.not_subsingleton
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB, hApB⟩ :=
    h.exists_isCompact_isConnected_union_eq_inter_eq_pair hp hq
  rw [← hAB]
  refine not_isPreconnected_compl_union_of_not_isPreconnected_inter hA.isClosed hB.isClosed
    hAc.isPreconnected hBc.isPreconnected (hApB ▸ (toFinite _).isBounded) ?_
  rw [hApB, isPreconnected_iff_subset_of_disjoint_closed]
  intro hpre
  rcases hpre {p} {q} isClosed_singleton isClosed_singleton (by simp [pair_comm])
    (by simp [hpq.symm]) with hsub | hsub
  · exact hpq (hsub (mem_insert_of_mem p rfl)).symm
  · exact hpq (hsub (mem_insert p {q}))

/-- Every component of the complement of a Jordan curve misses some point of the complement. -/
private theorem IsJordanCurve.exists_notMem_connectedComponentIn {C : Set ℂ} (h : IsJordanCurve C)
    (x : ℂ) : ∃ y ∉ C, y ∉ connectedComponentIn Cᶜ x := by
  by_contra! hcon
  have hE : connectedComponentIn Cᶜ x = Cᶜ :=
    (connectedComponentIn_subset _ _).antisymm fun y hy => hcon y hy
  exact h.not_isPreconnected_compl (hE ▸ isPreconnected_connectedComponentIn)

/-- **A Jordan curve has an inside.** The filled hull of a Jordan curve `C ⊆ ℂ` minus `C` — the
union of the bounded components of the complement of `C` — is nonempty. -/
theorem IsJordanCurve.nonempty_filledHull_sdiff {C : Set ℂ} (h : IsJordanCurve C) :
    (filledHull C \ C).Nonempty := by
  obtain ⟨x, hx⟩ : Cᶜ.Nonempty := nonempty_iff_ne_empty.mpr fun hC =>
    h.not_isPreconnected_compl (hC ▸ isPreconnected_empty)
  obtain ⟨y, hy, hxy⟩ := h.exists_notMem_connectedComponentIn x
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  rcases mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn hrank
    h.isCompact.isBounded hxy with hxH | hyH
  · exact ⟨x, hxH, hx⟩
  · exact ⟨y, hyH, hy⟩

/-- **A Jordan curve lies in the closure of each of its complementary components.** Every point of
a Jordan curve `C ⊆ ℂ` is adherent to the component of `Cᶜ` containing any given `x ∉ C`. -/
theorem IsJordanCurve.subset_closure_connectedComponentIn {C : Set ℂ} (h : IsJordanCurve C)
    {x : ℂ} (hx : x ∉ C) : C ⊆ closure (connectedComponentIn Cᶜ x) := by
  obtain ⟨y, hy, hxy⟩ := h.exists_notMem_connectedComponentIn x
  intro q hq
  rw [Metric.mem_closure_iff]
  intro r hr
  -- cut out of `C` a closed arc `S` whose complement in the curve lies in `ball q r`
  obtain ⟨S, hSC, hS, hpre, hqS, hCS⟩ :=
    h.exists_isCompact_isPreconnected_notMem_sdiff_subset_ball hr
  have hxS : x ∈ Sᶜ := fun hxS => hx (hSC hxS)
  -- `S` does not separate `x` from `y`
  have hyD : y ∈ connectedComponentIn Sᶜ x :=
    (h.isConnected_compl_of_ne hSC hS hpre fun hSC' => hqS (hSC' ▸ hq)).isPreconnected
      |>.subset_connectedComponentIn hxS subset_rfl fun hyS => hy (hSC hyS)
  have hED : connectedComponentIn Cᶜ x ⊆ connectedComponentIn Sᶜ x :=
    connectedComponentIn_mono x (compl_subset_compl.mpr hSC)
  have hEo : IsOpen (connectedComponentIn Cᶜ x) :=
    h.isClosed.isOpen_compl.connectedComponentIn
  -- the component of `Sᶜ` through `x` is not contained in that of `Cᶜ`, so it meets its frontier
  obtain ⟨w, hwE, hwD, hwE'⟩ : ∃ w ∈ closure (connectedComponentIn Cᶜ x),
      w ∈ connectedComponentIn Sᶜ x ∧ w ∉ connectedComponentIn Cᶜ x := by
    by_contra! hcon
    exact hxy <| isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hEo
      ⟨x, hED (mem_connectedComponentIn hx), mem_connectedComponentIn hx⟩
      (fun w ⟨hw, hwD⟩ => hcon w hw hwD) hyD
  -- that frontier point lies on `C` but off `S`, hence in `ball q r`
  have hwC : w ∈ C := by
    have := frontier_connectedComponentIn_subset_compl h.isClosed.isOpen_compl x
      ⟨hwE, by rwa [hEo.interior_eq]⟩
    rwa [compl_compl] at this
  have hwq : w ∈ ball q r := hCS ⟨hwC, connectedComponentIn_subset _ _ hwD⟩
  obtain ⟨u, huq, huE⟩ := _root_.mem_closure_iff.mp hwE _ isOpen_ball hwq
  exact ⟨u, huE, by rw [dist_comm]; exact huq⟩

/-- **The frontier of a complementary component of a Jordan curve is the whole curve**: for
`x ∉ C`, the component of `Cᶜ` containing `x` has frontier `C`. -/
theorem IsJordanCurve.frontier_connectedComponentIn {C : Set ℂ} (h : IsJordanCurve C) {x : ℂ}
    (hx : x ∉ C) : frontier (connectedComponentIn Cᶜ x) = C := by
  have hEo : IsOpen (connectedComponentIn Cᶜ x) :=
    h.isClosed.isOpen_compl.connectedComponentIn
  refine subset_antisymm (fun w hw => ?_) fun q hq =>
    ⟨h.subset_closure_connectedComponentIn hx hq, ?_⟩
  · simpa using frontier_connectedComponentIn_subset_compl h.isClosed.isOpen_compl x hw
  · rw [hEo.interior_eq]
    exact fun hqE => connectedComponentIn_subset _ _ hqE hq

end TauCeti
