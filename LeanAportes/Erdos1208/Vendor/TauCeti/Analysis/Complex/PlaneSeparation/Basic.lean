/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.PlaneSeparation.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/PlaneSeparation/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* K. Borsuk, *Über Schnitte der euklidischen Räume*, Math. Ann. **106** (1932), 239–248.
* S. Janiszewski, *Sur les coupures du plan faites par les continus*, Prace Mat.-Fiz. **26** (1913).
* R. B. Burckel, *An Introduction to Classical Complex Analysis I*, §4.
* J. R. Munkres, *Topology*, §61–63.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.ContinuousLog.Circle
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ConnectedComponents
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Piecewise

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Complex Metric Set

open scoped Real

variable {K : Set ℂ} {a b : ℂ}

/-- The heart of `TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn`, in the case where the
component of the *first* point is bounded. The two points are then exchanged, and the Borsuk map
inverted, to cover the other case. -/
private theorem not_hasContinuousLogOn_of_isBounded_connectedComponentIn (hK : IsClosed K)
    (ha : a ∉ K) (hb : b ∉ K) (hab : b ∉ connectedComponentIn Kᶜ a)
    (hVb : IsBounded (connectedComponentIn Kᶜ a)) :
    ¬ HasContinuousLogOn (fun z => (z - a) / (z - b)) K := by
  classical
  rw [hasContinuousLogOn_iff]
  rintro ⟨h, hcont, heq⟩
  set V := connectedComponentIn Kᶜ a with hVdef
  have haV : a ∈ V := mem_connectedComponentIn ha
  have hfr : frontier V ⊆ K := by
    simpa [hVdef] using frontier_connectedComponentIn_subset_compl (X := ℂ) hK.isOpen_compl a
  have hbcl : b ∉ closure V := by
    rw [closure_eq_self_union_frontier]
    exact fun hmem => hmem.elim hab fun h => hb (hfr h)
  -- extend the logarithm to the whole plane and exponentiate it
  obtain ⟨H, hH⟩ :=
    ContinuousMap.exists_restrict_eq (Y := ℂ) hK ⟨K.domRestrict h, hcont.domRestrict⟩
  have hHK : ∀ z ∈ K, H z = h z := fun z hz => by
    simpa using DFunLike.congr_fun hH ⟨z, hz⟩
  set G : ℂ → ℂ := fun z => Complex.exp (H z)
  have hGK : ∀ z ∈ K, G z = (z - a) / (z - b) := fun z hz =>
    (congrArg Complex.exp (hHK z hz)).trans (heq z hz)
  -- the two sides of `closure V` glue into a zero-free continuous function
  set Φ : ℂ → ℂ := (closure V).piecewise (fun z => G z * (z - b)) (fun z => z - a) with hΦdef
  have hglue : ∀ z ∈ frontier (closure V), G z * (z - b) = z - a := fun z hz => by
    have hzK : z ∈ K := hfr (frontier_closure_subset hz)
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr fun hzeq => hb (hzeq ▸ hzK)
    rw [hGK z hzK, div_mul_cancel₀ _ hzb]
  have hΦc : Continuous Φ := by
    have h₁ : Continuous fun z : ℂ => G z * (z - b) := by
      have : Continuous G := Complex.continuous_exp.comp H.continuous
      fun_prop
    exact h₁.piecewise hglue (by fun_prop)
  have hΦ0 : ∀ z, Φ z ≠ 0 := by
    intro z
    by_cases hz : z ∈ closure V
    · rw [hΦdef, piecewise_eq_of_mem _ _ _ hz]
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (sub_ne_zero.mpr fun hzeq => hbcl (hzeq ▸ hz))
    · rw [hΦdef, piecewise_eq_of_notMem _ _ _ hz]
      exact sub_ne_zero.mpr fun hzeq => hz (hzeq ▸ subset_closure haV)
  -- a large circle about `a` misses `closure V`, and there `Φ` is the map to the centre
  obtain ⟨R, hR, hRsub⟩ := hVb.closure.subset_ball_lt 0 a
  have hsphere : EqOn Φ (fun z => z - a) (sphere a R) := by
    intro z hz
    have hzcl : z ∉ closure V := fun hmem => (mem_ball.mp (hRsub hmem)).ne (mem_sphere.mp hz)
    rw [hΦdef, piecewise_eq_of_notMem _ _ _ hzcl]
  have hUc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
    hΦc.continuousOn (by rintro ⟨z, _, hz⟩; exact hΦ0 z hz)
  have hΦlog : HasContinuousLogOn Φ univ :=
    hasContinuousLogOn_iff.mpr
      ⟨L, hLc, fun z hz ↦ by simpa only [Function.comp_apply] using hLeq hz⟩
  exact not_hasContinuousLogOn_sub_sphere hR.le a
    ((hΦlog.mono (subset_univ _)).congr hsphere)

/-- **Borsuk's separation theorem.** If the Borsuk map `z ↦ (z - a) / (z - b)` of two points
outside a bounded closed set `K ⊆ ℂ` has a continuous logarithm on `K`, then `K` does not separate
them: `b` lies in the connected component of `a` in `Kᶜ`.

That the two points lie outside `K` is not assumed: the Borsuk map vanishes at `a` and, by the
division convention, at `b` as well, so a logarithm on `K` already excludes both from `K`.

This is the converse of `TauCeti.hasContinuousLogOn_sub_div_sub`, and the direction that fails
without boundedness — the real axis separates `i` from `-i` while carrying a logarithm of their
Borsuk map. -/
theorem mem_connectedComponentIn_of_hasContinuousLogOn (hK : IsClosed K) (hKb : IsBounded K)
    (hlog : HasContinuousLogOn (fun z => (z - a) / (z - b)) K) :
    b ∈ connectedComponentIn Kᶜ a := by
  have ha : a ∉ K := fun hmem => hlog.ne_zero hmem (by simp)
  have hb : b ∉ K := fun hmem => hlog.ne_zero hmem (by simp)
  by_contra hab
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  rcases mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn hrank hKb hab with
    hA | hB
  · exact not_hasContinuousLogOn_of_isBounded_connectedComponentIn hK ha hb hab
      (mem_filledHull_iff.mp hA) hlog
  · have hba : a ∉ connectedComponentIn Kᶜ b := fun hmem =>
      hab (connectedComponentIn_eq hmem ▸ mem_connectedComponentIn hb)
    refine not_hasContinuousLogOn_of_isBounded_connectedComponentIn hK hb ha hba
      (mem_filledHull_iff.mp hB) ?_
    exact hlog.inv.congr fun z _ => inv_div _ _

/-- **Janiszewski's theorem.** If two bounded closed subsets `S`, `T` of the plane have preconnected
intersection and neither separates `a` from `b`, then their union does not separate them either. -/
theorem janiszewski {S T : Set ℂ} (hS : IsClosed S) (hT : IsClosed T) (hSb : IsBounded S)
    (hTb : IsBounded T) (hST : IsPreconnected (S ∩ T))
    (hSsep : b ∈ connectedComponentIn Sᶜ a) (hTsep : b ∈ connectedComponentIn Tᶜ a) :
    b ∈ connectedComponentIn (S ∪ T)ᶜ a :=
  mem_connectedComponentIn_of_hasContinuousLogOn (hS.union hT) (hSb.union hTb)
    ((hasContinuousLogOn_sub_div_sub hS hSsep).union hS hT hST
      (hasContinuousLogOn_sub_div_sub hT hTsep))

/-- **If two closed connected sets do not separate the plane, logarithms of the Borsuk map of two
common points exist off their intersection.** Let `S`, `T` be closed and preconnected, both
containing `a` and `b`, with `(S ∪ T)ᶜ` preconnected. Then `z ↦ (z - a) / (z - b)` has a continuous
logarithm on every compact `Z` disjoint from `S ∩ T`. -/
theorem hasContinuousLogOn_sub_div_sub_of_isPreconnected_compl_union {S T Z : Set ℂ}
    (hS : IsClosed S) (hT : IsClosed T) (hSc : IsPreconnected S) (hTc : IsPreconnected T)
    (ha : a ∈ S ∩ T) (hb : b ∈ S ∩ T) (hD : IsPreconnected (S ∪ T)ᶜ) (hZ : IsCompact Z)
    (hZST : Disjoint Z (S ∩ T)) : HasContinuousLogOn (fun z => (z - a) / (z - b)) Z := by
  -- cut `Z` into the closed part `ZS` nearer to `T`, which misses `S`, and the part `ZT` nearer
  -- to `S`, which misses `T`
  set ZS := Z ∩ {z | infDist z T ≤ infDist z S}
  set ZT := Z ∩ {z | infDist z S ≤ infDist z T}
  have hZS : IsClosed ZS :=
    hZ.isClosed.inter (isClosed_le (continuous_infDist_pt T) (continuous_infDist_pt S))
  have hZT : IsClosed ZT :=
    hZ.isClosed.inter (isClosed_le (continuous_infDist_pt S) (continuous_infDist_pt T))
  have hmiss : ∀ {U V : Set ℂ}, IsClosed U → IsClosed V → a ∈ U → a ∈ V → Disjoint Z (U ∩ V) →
      Disjoint (Z ∩ {z | infDist z V ≤ infDist z U}) U := by
    intro U V hU hV haU haV hZUV
    refine disjoint_left.mpr fun z ⟨hzZ, hz⟩ hzU => disjoint_left.mp hZUV hzZ ⟨hzU, ?_⟩
    have h0 : infDist z U = 0 := (hU.mem_iff_infDist_zero ⟨a, haU⟩).mp hzU
    exact (hV.mem_iff_infDist_zero ⟨a, haV⟩).mpr (le_antisymm (h0 ▸ hz) infDist_nonneg)
  have hZSS : Disjoint ZS S := hmiss hS hT ha.1 ha.2 hZST
  have hZTT : Disjoint ZT T := hmiss hT hS ha.2 ha.1 (inter_comm S T ▸ hZST)
  -- their overlap misses `S ∪ T`, so it lies in a compact connected set `L` off `S ∪ T`
  have hE : ZS ∩ ZT ⊆ (S ∪ T)ᶜ := fun z hz hzST =>
    hzST.elim (disjoint_left.mp hZSS hz.1) (disjoint_left.mp hZTT hz.2)
  obtain ⟨L, hLc, hLp, hEL, hLD⟩ := exists_isCompact_isPreconnected_between
    (hZ.of_isClosed_subset (hZS.inter hZT) (inter_subset_left.trans inter_subset_left))
    (hS.union hT).isOpen_compl hD hE
  -- on `ZS ∪ L`, which misses the connected set `S` through `a` and `b`, the Borsuk map has a
  -- logarithm, and likewise on `ZT ∪ L`
  have hlog : ∀ {U Y : Set ℂ}, IsPreconnected U → a ∈ U → b ∈ U → U ⊆ S ∪ T → IsClosed Y →
      Disjoint Y U → HasContinuousLogOn (fun z => (z - a) / (z - b)) (Y ∪ L) :=
    fun {U Y} hUc haU hbU hUST hY hYU => hasContinuousLogOn_sub_div_sub (hY.union hLc.isClosed)
      (hUc.subset_connectedComponentIn (F := (Y ∪ L)ᶜ) haU (fun z hzU (hz : z ∈ Y ∪ L) => hz.elim
        (fun h => disjoint_left.mp hYU h hzU) fun h => hLD h (hUST hzU)) hbU)
  have hinter : (ZS ∪ L) ∩ (ZT ∪ L) = L := by
    rw [← inter_union_distrib_right]
    exact union_eq_right.mpr (hEL.trans interior_subset)
  refine ((hlog hSc ha.1 hb.1 subset_union_left hZS hZSS).union (hZS.union hLc.isClosed)
    (hZT.union hLc.isClosed) (hinter.symm ▸ hLp)
    (hlog hTc ha.2 hb.2 subset_union_right hZT hZTT)).mono fun z hz => ?_
  rcases le_total (infDist z T) (infDist z S) with h | h
  · exact Or.inl (Or.inl ⟨hz, h⟩)
  · exact Or.inr (Or.inl ⟨hz, h⟩)

/-- **Janiszewski's second theorem.** If two closed preconnected subsets `S`, `T` of the plane have
a bounded intersection that is not preconnected, then their union separates the plane: the
complement of `S ∪ T` is not preconnected. -/
theorem not_isPreconnected_compl_union_of_not_isPreconnected_inter {S T : Set ℂ}
    (hS : IsClosed S) (hT : IsClosed T) (hSc : IsPreconnected S) (hTc : IsPreconnected T)
    (hSTb : IsBounded (S ∩ T)) (hST : ¬ IsPreconnected (S ∩ T)) : ¬ IsPreconnected (S ∪ T)ᶜ := by
  intro hD
  -- split `S ∩ T` into disjoint closed pieces `P ∋ a`, compact, and `Q ∋ b`
  simp only [isPreconnected_iff_subset_of_disjoint_closed, not_forall, not_or] at hST
  obtain ⟨u, v, hu, hv, hsub, hdisj, hnu, hnv⟩ := hST
  obtain ⟨a, haST, hav⟩ := not_subset.mp hnv
  obtain ⟨b, hbST, hbu⟩ := not_subset.mp hnu
  set P := S ∩ T ∩ u
  set Q := S ∩ T ∩ v
  have hP : IsCompact P :=
    isCompact_of_isClosed_isBounded ((hS.inter hT).inter hu) (hSTb.subset inter_subset_left)
  have hPQ : Disjoint P Q := disjoint_left.mpr fun z hzP hzQ =>
    (hdisj ▸ ⟨hzP.1, hzP.2, hzQ.2⟩ : z ∈ (∅ : Set ℂ))
  obtain ⟨δ, hδ, hthick⟩ := hPQ.exists_thickenings hP ((hS.inter hT).inter hv)
  -- the frontier `Z` of the open neighbourhood `W` of `P` misses `S ∩ T`
  set W := thickening δ P
  have hW : IsOpen W := isOpen_thickening
  have hWQ : Disjoint (closure W) (thickening δ Q) := hthick.closure_left isOpen_thickening
  have haW : a ∈ W := self_subset_thickening hδ P ⟨haST, (hsub haST).resolve_right hav⟩
  have hbW : b ∉ closure W := fun hbW => disjoint_left.mp hWQ hbW
    (self_subset_thickening hδ Q ⟨hbST, (hsub hbST).resolve_left hbu⟩)
  set Z := frontier W
  have hZW : Z = closure W \ W := hW.frontier_eq
  have hZ : IsCompact Z := isCompact_of_isClosed_isBounded isClosed_frontier
    (hP.isBounded.thickening.closure.subset frontier_subset_closure)
  have hZST : Disjoint Z (S ∩ T) := by
    refine disjoint_left.mpr fun z hzZ hz => ?_
    rw [hZW] at hzZ
    rcases hsub hz with hzu | hzv
    · exact hzZ.2 (self_subset_thickening hδ P ⟨hz, hzu⟩)
    · exact disjoint_left.mp hWQ hzZ.1 (self_subset_thickening hδ Q ⟨hz, hzv⟩)
  -- `Z` separates `a ∈ W` from `b ∉ closure W`, so it carries no logarithm of their Borsuk map
  have haZ : a ∉ Z := fun haZ => (hZW ▸ haZ).2 haW
  refine hbW (subset_closure (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW
    ⟨a, mem_connectedComponentIn haZ, haW⟩ (fun z ⟨hzW, hz⟩ => ?_)
    (mem_connectedComponentIn_of_hasContinuousLogOn hZ.isClosed hZ.isBounded
      (hasContinuousLogOn_sub_div_sub_of_isPreconnected_compl_union hS hT hSc hTc haST hbST hD hZ
        hZST))))
  by_contra hzW'
  exact connectedComponentIn_subset _ _ hz (hZW ▸ ⟨hzW, hzW'⟩)

end TauCeti
