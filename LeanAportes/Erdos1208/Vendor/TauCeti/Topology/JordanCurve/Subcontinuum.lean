/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.JordanCurve.Subcontinuum` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/JordanCurve/Subcontinuum.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
 -/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Arc
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Real Set Topology

variable {X : Type*} [TopologicalSpace X] {C S : Set X}

/-- The transport of `TauCeti.exists_eq_circleExp_image_Icc` to a Jordan curve: a nonempty compact
preconnected proper subset of the curve is the image of a closed arc of angles under the
parametrization. -/
private lemma exists_eq_jordanParam_image (e : C ≃ₜ Circle) (hSC : S ⊆ C) (hS : IsCompact S)
    (hpre : IsPreconnected S) (hne : S.Nonempty) (hSne : S ≠ C) :
    ∃ a b : ℝ, a ≤ b ∧ b - a < 2 * π ∧ S = jordanParam e '' (Circle.exp '' Icc a b) := by
  set g : Circle → X := jordanParam e
  have hgrange : range g = C := range_jordanParam e
  set T : Set Circle := g ⁻¹' S
  have himg : g '' T = S := image_preimage_eq_of_subset (hgrange ▸ hSC)
  have hTcompact : IsCompact T := (isInducing_jordanParam e).isCompact_iff.mpr (himg ▸ hS)
  have hTpre : IsPreconnected T :=
    ((isInducing_jordanParam e).isPreconnected_image).mp (himg ▸ hpre)
  have hTne : T.Nonempty := by
    rw [← image_nonempty (f := g), himg]
    exact hne
  have hTuniv : T ≠ univ := fun hcon => hSne (by rw [← himg, hcon, image_univ, hgrange])
  obtain ⟨a, b, hab, hlt, hTeq⟩ :=
    exists_eq_circleExp_image_Icc hTcompact.isClosed hTpre hTne hTuniv
  exact ⟨a, b, hab, hlt, by rw [← himg, hTeq]⟩

/-- **A proper subcontinuum of a Jordan curve is a point or an arc.** A compact preconnected subset
of a Jordan curve other than the curve itself is either a subsingleton — the empty set or a single
point — or the range of an injective path, which is what it means for it to be an arc.

The path is the closed arc of angles produced by `TauCeti.exists_eq_circleExp_image_Icc`, carried to
the curve; it is injective because `Circle.exp` is injective on an interval shorter than a full turn
and the parametrization of the curve is injective outright. Its endpoints, `γ 0` and `γ 1`, are the
two endpoints of the arc. -/
theorem IsJordanCurve.subsingleton_or_exists_injective_path (h : IsJordanCurve C) (hSC : S ⊆ C)
    (hS : IsCompact S) (hpre : IsPreconnected S) (hSne : S ≠ C) :
    S.Subsingleton ∨ ∃ (p q : X) (γ : Path p q), Function.Injective γ ∧ range γ = S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl subsingleton_empty
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  obtain ⟨a, b, hab, hlt, hSeq⟩ := exists_eq_jordanParam_image e hSC hS hpre hne hSne
  rcases eq_or_lt_of_le hab with rfl | hab'
  · refine Or.inl ?_
    rw [hSeq, Icc_self, image_singleton, image_singleton]
    exact subsingleton_singleton
  refine Or.inr ⟨_, _,
    ((Path.segment a b).map Circle.exp.continuous).map (continuous_jordanParam e), ?_, ?_⟩
  · have hseg : range (Path.segment a b) = Icc a b := by
      rw [Path.range_segment, segment_eq_Icc hab]
    intro x y hxy
    rw [Path.map_coe, Path.map_coe] at hxy
    have h₁ : Circle.exp (Path.segment a b x) = Circle.exp (Path.segment a b y) :=
      jordanParam_injective e hxy
    have h₂ : (Path.segment a b) x = (Path.segment a b) y :=
      Circle.exp_injOn_Icc hlt (hseg ▸ mem_range_self x) (hseg ▸ mem_range_self y) h₁
    exact Path.segment_injective_of_ne hab'.ne h₂
  · rw [Path.map_coe, Path.map_coe, range_comp, range_comp, Path.range_segment,
      segment_eq_Icc hab, hSeq]

/-- The complement in the curve of the image of a closed arc of angles is the image of the
complementary open arc, by `TauCeti.compl_circleExp_image_Icc` and injectivity of the
parametrization. -/
private lemma sdiff_eq_jordanParam_image (e : C ≃ₜ Circle) {a b : ℝ}
    (hSeq : S = jordanParam e '' (Circle.exp '' Icc a b)) :
    C \ S = jordanParam e '' (Circle.exp '' Ioo b (a + 2 * π)) := by
  rw [← compl_circleExp_image_Icc, compl_eq_univ_sdiff, hSeq,
    (jordanParam_injective e).injOn.image_sdiff_subset (subset_univ _), image_univ,
    range_jordanParam]

/-- **A subcontinuum of a Jordan curve with more than one point is not nowhere dense in it**: one of
its points is not adherent to the rest of the curve.

The witness is the midpoint of the arc of angles carrying the subcontinuum. The complement of the
subcontinuum in the curve is the open arc of `TauCeti.compl_circleExp_image_Icc`, whose closure
(read on the circle, the parametrization being inducing) is contained in the compact — hence
closed — corresponding closed arc, and the midpoint misses that arc because `Circle.exp` is
injective on a period. The subcontinuum is not asked to be proper: for the whole curve the
complement is empty and any of its points will do. -/
theorem IsJordanCurve.exists_notMem_closure_sdiff (h : IsJordanCurve C) (hSC : S ⊆ C)
    (hS : IsCompact S) (hpre : IsPreconnected S) (hnsub : ¬ S.Subsingleton) :
    ∃ p ∈ S, p ∉ closure (C \ S) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.mp hnsub
  rcases eq_or_ne S C with rfl | hSne
  · exact ⟨x, hx, by simp⟩
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  obtain ⟨a, b, hab, hlt, hSeq⟩ := exists_eq_jordanParam_image e hSC hS hpre ⟨x, hx⟩ hSne
  have hab' : a < b := by
    rcases eq_or_lt_of_le hab with rfl | hab'
    · rw [hSeq, Icc_self, image_singleton, image_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · exact hab'
  have hLclosed : IsClosed (Circle.exp '' Icc b (a + 2 * π)) :=
    (isCompact_Icc.image Circle.exp.continuous).isClosed
  have hsub : Circle.exp '' Ioo b (a + 2 * π) ⊆ Circle.exp '' Icc b (a + 2 * π) :=
    image_mono Ioo_subset_Icc_self
  have hmmem : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hpS : jordanParam e (Circle.exp ((a + b) / 2)) ∈ S := by
    rw [hSeq]
    exact mem_image_of_mem _ (mem_image_of_mem _ hmmem)
  refine ⟨_, hpS, fun hcon => ?_⟩
  -- the closure in the ambient space of the image of the open arc is read on the circle, since the
  -- parametrization is inducing
  rw [sdiff_eq_jordanParam_image e hSeq, ← mem_preimage,
    ← (isInducing_jordanParam e).closure_eq_preimage_closure_image] at hcon
  obtain ⟨s, hs, hsu⟩ := closure_minimal hsub hLclosed hcon
  have hsm : s = (a + b) / 2 := by
    refine Circle.exp_injOn_Ioc (a := a) (b := a + 2 * π) (by linarith)
      ⟨by linarith [hs.1], hs.2⟩ ⟨by linarith, by linarith⟩ ?_
    exact hsu
  linarith [hs.1, hsm ▸ hs.1]

/-- **A nowhere dense subcontinuum of a Jordan curve is a subsingleton**, so a single point when it
is nonempty. If every point of a compact preconnected subset of a Jordan curve is adherent to the
complement of that subset in the curve, then the subset has at most one point.

This is the contrapositive of `TauCeti.IsJordanCurve.exists_notMem_closure_sdiff`. -/
theorem IsJordanCurve.subsingleton_of_subset_closure_sdiff (h : IsJordanCurve C)
    (hSC : S ⊆ C) (hS : IsCompact S) (hpre : IsPreconnected S) (hdense : S ⊆ closure (C \ S)) :
    S.Subsingleton := by
  by_contra hnsub
  obtain ⟨p, hp, hpn⟩ := h.exists_notMem_closure_sdiff hSC hS hpre hnsub
  exact hpn (hdense hp)

end TauCeti
