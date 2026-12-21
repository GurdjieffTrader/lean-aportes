/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.ConnectedComponents` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/ConnectedComponents.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Irreducible
public import Mathlib.SetTheory.Cardinal.Finite
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.PathComponent
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

namespace ConnectedComponents

variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- An action by continuous maps induces an action on connected components. -/
noncomputable instance instMulActionOfContinuousConstSMul :
    MulAction G (ConnectedComponents X) where
  smul g := (continuous_const_smul g : Continuous (fun x : X ↦ g • x)).connectedComponentsMap
  one_smul x := by
    obtain ⟨x, rfl⟩ := surjective_coe x
    exact congrArg ConnectedComponents.mk (one_smul G x)
  mul_smul g h x := by
    obtain ⟨x, rfl⟩ := surjective_coe x
    exact congrArg ConnectedComponents.mk (mul_smul g h x)

/-- Each fixed element still acts continuously on the quotient space of components. -/
instance : ContinuousConstSMul G (ConnectedComponents X) where
  continuous_const_smul g :=
    (continuous_const_smul g : Continuous (fun x : X ↦ g • x)).connectedComponentsMap_continuous

end ConnectedComponents

namespace ConnectedComponents

/-- Two points of a set `F` define the same connected component of the subspace `F` exactly when
they have the same connected component in `F`. -/
theorem coe_eq_coe_iff_connectedComponentIn_eq {F : Set X} {a b : X} (ha : a ∈ F) (hb : b ∈ F) :
    ((⟨a, ha⟩ : F) : ConnectedComponents F) = (⟨b, hb⟩ : F) ↔
      connectedComponentIn F a = connectedComponentIn F b := by
  rw [connectedComponentIn_eq_image ha, connectedComponentIn_eq_image hb,
    Subtype.val_injective.image_injective.eq_iff, coe_eq_coe]

section Carrier

variable {s : Set X}

end Carrier

section Opens

open TopologicalSpace

variable [LocallyConnectedSpace X]

end Opens

end ConnectedComponents

namespace Homeomorph

end Homeomorph

namespace TauCeti

/-- Restricting a connected component to a set covered by preconnected pieces selects exactly
those pieces contained in the component. The pieces need not be disjoint. -/
theorem connectedComponentIn_inter_eq_sUnion {s U : Set X} {𝒞 : Set (Set X)}
    (hc : ∀ t ∈ 𝒞, IsPreconnected t) (hcover : ⋃₀ 𝒞 = s ∩ U) (x : X) :
    connectedComponentIn s x ∩ U = ⋃₀ {t ∈ 𝒞 | t ⊆ connectedComponentIn s x} := by
  have hsub {t : Set X} (ht : t ∈ 𝒞) : t ⊆ s ∩ U :=
    hcover ▸ subset_sUnion_of_mem ht
  apply Subset.antisymm
  · intro y hy
    have hy' : y ∈ s ∩ U := ⟨connectedComponentIn_subset s x hy.1, hy.2⟩
    obtain ⟨t, ht, hyt⟩ := mem_sUnion.1 (hcover.symm ▸ hy')
    refine mem_sUnion.2 ⟨t, ⟨ht, ?_⟩, hyt⟩
    rw [connectedComponentIn_eq hy.1]
    exact (hc t ht).subset_connectedComponentIn hyt ((hsub ht).trans inter_subset_left)
  · rintro y ⟨t, ⟨ht, htc⟩, hyt⟩
    exact ⟨htc hyt, (hsub ht hyt).2⟩

/-- A finite cover by preconnected sets meets only finitely many components of any containing
set. No openness or disjointness of the covering sets is required. -/
theorem _root_.Set.Finite.image_connectedComponentIn_sUnion {s : Set X} {𝒞 : Set (Set X)}
    (h𝒞 : 𝒞.Finite) (hc : ∀ t ∈ 𝒞, IsPreconnected t) (hsub : ⋃₀ 𝒞 ⊆ s) :
    (connectedComponentIn s '' ⋃₀ 𝒞).Finite := by
  rw [sUnion_eq_biUnion, image_iUnion₂]
  refine h𝒞.biUnion fun t ht ↦ Set.Subsingleton.finite ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hts : t ⊆ s := (subset_sUnion_of_mem ht).trans hsub
  exact connectedComponentIn_eq ((hc t ht).subset_connectedComponentIn hx hts hy)

/-- **The frontier of a connected component of a set misses its interior.** In a locally connected
space, no frontier point of `connectedComponentIn F x` lies in `interior F`. -/
theorem frontier_connectedComponentIn_subset_compl_interior [LocallyConnectedSpace X] {F : Set X}
    (x : X) : frontier (connectedComponentIn F x) ⊆ (interior F)ᶜ := by
  intro y hy hyF
  obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVF⟩ :=
    (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp (isOpen_interior.mem_nhds hyF)
  obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hy.1 V hVo hyV
  have hVsub : V ⊆ connectedComponentIn F x := by
    rw [connectedComponentIn_eq hzC]
    exact hVc.isPreconnected.subset_connectedComponentIn hzV (hVF.trans interior_subset)
  exact hy.2 (hVo.subset_interior_iff.mpr hVsub hyV)

/-- **The frontier of a connected component of an open set misses the set.** Equivalently,
`frontier (connectedComponentIn F x) ∩ F = ∅`: the component is clopen in `F`. -/
theorem frontier_connectedComponentIn_subset_compl [LocallyConnectedSpace X] {F : Set X}
    (hF : IsOpen F) (x : X) : frontier (connectedComponentIn F x) ⊆ Fᶜ := by
  simpa only [hF.interior_eq] using frontier_connectedComponentIn_subset_compl_interior (F := F) x

/-- In a preconnected space, let `t` and `t'` be closed sets covering the complement of a set `U`
whose frontier is nonempty, and disjoint on `Uᶜ`. If `t'` misses the frontier of `U`, then it
misses `Uᶜ`. -/
private theorem compl_inter_eq_empty_of_frontier_inter_eq_empty [PreconnectedSpace X] {U : Set X}
    {p : X} (hp : p ∈ frontier U) {t t' : Set X} (ht : IsClosed t) (ht' : IsClosed t')
    (hcov : Uᶜ ⊆ t ∪ t') (hdisj : Uᶜ ∩ (t ∩ t') = ∅) (hft' : frontier U ∩ t' = ∅) :
    Uᶜ ∩ t' = ∅ := by
  -- a point of `t'` in the closure of `U` lies in its interior, as `t'` misses the frontier
  have hint {x : X} (hxt' : x ∈ t') (hxc : x ∈ closure U) : x ∈ interior U :=
    of_not_not fun hxi ↦ (eq_empty_iff_forall_notMem.1 hft') x
      ⟨(⟨hxc, hxi⟩ : x ∈ closure U \ interior U), hxt'⟩
  have hcl : Uᶜ ∩ t' = (interior U)ᶜ ∩ t' := by
    ext x
    exact ⟨fun hx ↦ ⟨fun hxi ↦ hx.1 (interior_subset hxi), hx.2⟩,
      fun hx ↦ ⟨fun hxU ↦ hx.1 (hint hx.2 (subset_closure hxU)), hx.2⟩⟩
  have hop : Uᶜ ∩ t' = (closure U)ᶜ ∩ tᶜ := by
    ext x
    refine ⟨fun hx ↦ ⟨fun hxc ↦ hx.1 (interior_subset (hint hx.2 hxc)), fun hxt ↦ ?_⟩,
      fun hx ↦ ?_⟩
    · exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hx.1, hxt, hx.2⟩
    · have hxU : x ∉ U := fun hxU ↦ hx.1 (subset_closure hxU)
      exact ⟨hxU, (hcov hxU).resolve_left hx.2⟩
  have hclo : IsClopen (Uᶜ ∩ t') :=
    ⟨hcl ▸ isOpen_interior.isClosed_compl.inter ht',
      hop ▸ isClosed_closure.isOpen_compl.inter ht.isOpen_compl⟩
  by_contra hne
  have huniv := hclo.eq_univ (nonempty_iff_ne_empty.2 hne)
  exact (eq_empty_iff_forall_notMem.1 hft') p ⟨hp, (huniv ▸ mem_univ p : p ∈ Uᶜ ∩ t').2⟩

/-- **An open set with preconnected frontier has preconnected complement**, in a preconnected
space.

Openness is needed: in `ℝ` the frontier of `{0}` is `{0}`, while `{0}ᶜ` is disconnected. -/
theorem isPreconnected_compl_of_isPreconnected_frontier [PreconnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hf : IsPreconnected (frontier U)) : IsPreconnected Uᶜ := by
  rcases (frontier U).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rcases frontier_eq_empty_iff.mp h with rfl | rfl
    · simpa using isPreconnected_univ
    · simpa using isPreconnected_empty
  have hfU : frontier U ⊆ Uᶜ := fun x hx ↦ by rw [hU.frontier_eq] at hx; exact hx.2
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨a, haU, hat⟩ ⟨b, hbU, hbt'⟩
  by_contra hne
  have hdisj : Uᶜ ∩ (t ∩ t') = ∅ := not_nonempty_iff_eq_empty.1 hne
  have hboth : ¬((frontier U ∩ t).Nonempty ∧ (frontier U ∩ t').Nonempty) := fun ⟨h1, h2⟩ ↦ by
    obtain ⟨x, hx⟩ := isPreconnected_closed_iff.1 hf t t' ht ht' (hfU.trans hcov) h1 h2
    exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hfU hx.1, hx.2⟩
  by_cases hft' : (frontier U ∩ t').Nonempty
  · have hft : frontier U ∩ t = ∅ := not_nonempty_iff_eq_empty.1 fun h ↦ hboth ⟨h, hft'⟩
    exact (eq_empty_iff_forall_notMem.1 (compl_inter_eq_empty_of_frontier_inter_eq_empty hp
      ht' ht (by rwa [union_comm]) (by rwa [inter_comm t' t]) hft)) a ⟨haU, hat⟩
  · exact (eq_empty_iff_forall_notMem.1 (compl_inter_eq_empty_of_frontier_inter_eq_empty hp
      ht ht' hcov hdisj (not_nonempty_iff_eq_empty.1 hft'))) b ⟨hbU, hbt'⟩

/-- The quotient of a topological space by its connected components is a T1 space. -/
instance instT1SpaceConnectedComponents : T1Space (ConnectedComponents X) :=
  ⟨fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage,
      connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent⟩

/-- If a subset has only finitely many connected components, each component is relatively
open in that subset. No local connectedness of the ambient space is required. -/
theorem _root_.Set.Finite.isOpen_preimage_connectedComponentIn {s : Set X}
    (hs : (connectedComponentIn s '' s).Finite) (x : X) :
    IsOpen ((Subtype.val : s → X) ⁻¹' connectedComponentIn s x) := by
  classical
  by_cases hx : x ∈ s
  · let j : ConnectedComponents s → Set X :=
      fun C ↦ connectedComponentIn s (Quotient.out C).val
    have hj : Injective j := by
      intro C D hCD
      have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Quotient.out C).property (Quotient.out D).property).2 hCD
      exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
    have hfin : (range j).Finite := hs.subset <| by
      rintro _ ⟨C, rfl⟩
      exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩
    have : Finite (ConnectedComponents s) := (finite_range_iff hj).1 hfin
    have hopen := ConnectedComponents.discreteTopology_iff.1
      (inferInstance : DiscreteTopology (ConnectedComponents s)) (⟨x, hx⟩ : s)
    simpa only [connectedComponentIn_eq_image hx,
      Subtype.val_injective.preimage_image] using hopen
  · simp [connectedComponentIn_eq_empty hx]

/-- A fibre of the quotient to connected components is path-connected when the ambient space is
locally path-connected. -/
instance instPathConnectedSpaceConnectedComponentsFiber [LocallyPathConnectedSpace X]
    (C : ConnectedComponents X) :
    PathConnectedSpace (ConnectedComponents.mk ⁻¹' {C} : Set X) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
  infer_instance

/-- A fibre of the quotient to connected components is locally path-connected when the ambient
space is locally path-connected. -/
instance instLocallyPathConnectedSpaceConnectedComponentsFiber [LocallyPathConnectedSpace X]
    (C : ConnectedComponents X) :
    LocallyPathConnectedSpace (ConnectedComponents.mk ⁻¹' {C} : Set X) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
  infer_instance

end TauCeti
