/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Stack.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Stack/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1.
 -/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Connected.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Pi

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set Topology

namespace TauCeti

variable {X Y α : Type*} {k : ℕ}

section Order

/-- The `i`-th section of the stack defined by `θ`: the graph `Function.graph (θ i)` of `θ i`
in the cylinder `X × α`. -/
def sectionSet (θ : Fin k → X → α) (i : Fin k) : Set (X × α) :=
  (θ i).graph

@[simp]
theorem mem_sectionSet {θ : Fin k → X → α} {i : Fin k} {z : X × α} :
    z ∈ sectionSet θ i ↔ θ i z.1 = z.2 :=
  Iff.rfl

/-- A section is the range of the graph map of its function. -/
theorem sectionSet_eq_range (θ : Fin k → X → α) (i : Fin k) :
    sectionSet θ i = range fun x ↦ (x, θ i x) := by
  ext ⟨x, t⟩
  simp

/-- Each section lies over the whole base. -/
@[simp]
theorem fst_image_sectionSet (θ : Fin k → X → α) (i : Fin k) :
    Prod.fst '' sectionSet θ i = univ :=
  eq_univ_of_forall fun x ↦ ⟨(x, θ i x), rfl, rfl⟩

/-- Over a nonempty base, every section is nonempty. -/
@[simp]
theorem sectionSet_nonempty [Nonempty X] (θ : Fin k → X → α) (i : Fin k) :
    (sectionSet θ i).Nonempty := by
  rw [← image_nonempty (f := Prod.fst), fst_image_sectionSet]
  exact univ_nonempty

/-- Distinct sections of a stack whose functions are pointwise injective in the index are
disjoint. -/
theorem pairwise_disjoint_sectionSet {θ : Fin k → X → α}
    (hθ : ∀ x, Injective fun i ↦ θ i x) : Pairwise (Disjoint on sectionSet θ) := by
  refine fun i i' hii' ↦ disjoint_left.2 fun z hz hz' ↦ hii' (hθ z.1 ?_)
  simp only [mem_sectionSet] at hz hz'
  exact hz.trans hz'.symm

variable [LinearOrder α] {θ : Fin k → X → α}

/-- The `j`-th sector of the stack defined by `θ`, for `j ≤ k`: the points of `X × α` lying
strictly above the first `j` sections and strictly below the others. When there are no sections
the only sector is the whole cylinder. -/
def sectorSet (θ : Fin k → X → α) (j : Fin (k + 1)) : Set (X × α) :=
  {z | (∀ i : Fin k, i.castSucc < j → θ i z.1 < z.2) ∧
    ∀ i : Fin k, j ≤ i.castSucc → z.2 < θ i z.1}

@[simp]
theorem mem_sectorSet {j : Fin (k + 1)} {z : X × α} :
    z ∈ sectorSet θ j ↔ (∀ i : Fin k, i.castSucc < j → θ i z.1 < z.2) ∧
      ∀ i : Fin k, j ≤ i.castSucc → z.2 < θ i z.1 :=
  Iff.rfl

/-- A stack with no sections has the whole cylinder as its unique sector. -/
@[simp]
theorem sectorSet_fin_zero (θ : Fin 0 → X → α) (j : Fin 1) : sectorSet θ j = univ := by
  ext z
  simp

/-- Each fibre of a sector is order-connected: it is an open interval of `α`, possibly
unbounded. -/
theorem ordConnected_preimage_mk_sectorSet (θ : Fin k → X → α) (j : Fin (k + 1)) (x : X) :
    (Prod.mk x ⁻¹' sectorSet θ j).OrdConnected :=
  ⟨fun _ ha _ hb _ ht ↦ ⟨fun i hi ↦ (ha.1 i hi).trans_le ht.1,
    fun i hi ↦ ht.2.trans_lt (hb.2 i hi)⟩⟩

/-- For pointwise monotone `θ`, a point lies in sector `j` exactly when it is above section
`j - 1` (if `0 < j`) and below section `j` (if `j < k`). -/
theorem mem_sectorSet_iff_of_monotone (hθ : ∀ x, Monotone fun i ↦ θ i x) {j : Fin (k + 1)}
    {z : X × α} :
    z ∈ sectorSet θ j ↔ (∀ i : Fin k, i.succ = j → θ i z.1 < z.2) ∧
      ∀ i : Fin k, i.castSucc = j → z.2 < θ i z.1 := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ h.1 i (hi ▸ Fin.castSucc_lt_succ), fun i hi ↦ h.2 i hi.ge⟩,
    fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · -- The section just below sector `j` lies above section `i`.
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hi)
    exact (hθ z.1 (Fin.castSucc_lt_succ_iff.1 hi)).trans_lt (h.1 j' rfl)
  · -- The section just above sector `j` lies below section `i`.
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_lt (Fin.castSucc_lt_last i)).ne
    exact (h.2 j' rfl).trans_le (hθ z.1 (Fin.castSucc_le_castSucc_iff.1 hi))

/-- For pointwise monotone `θ`, the lowest sector lies below the lowest section. -/
theorem sectorSet_zero {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ 0 = {z | z.2 < θ 0 z.1} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone hθ]
  exact ⟨fun h ↦ h.2 0 rfl, fun h ↦ ⟨fun i hi ↦ absurd hi (Fin.succ_ne_zero i),
    fun i hi ↦ by rwa [Fin.castSucc_eq_zero_iff.1 hi]⟩⟩

/-- For pointwise monotone `θ`, the highest sector lies above the highest section. -/
theorem sectorSet_last {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ (Fin.last (k + 1)) = {z | θ (Fin.last k) z.1 < z.2} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone hθ]
  exact ⟨fun h ↦ h.1 _ (Fin.succ_last k), fun h ↦ ⟨fun i hi ↦ by rwa [Fin.succ_eq_last_succ.1 hi],
    fun i hi ↦ absurd hi (Fin.castSucc_ne_last i)⟩⟩

/-- For pointwise monotone `θ`, a bounded sector lies between two consecutive sections. -/
theorem sectorSet_castSucc_succ {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x)
    (i : Fin k) :
    sectorSet θ i.castSucc.succ = {z | θ i.castSucc z.1 < z.2 ∧ z.2 < θ i.succ z.1} := by
  ext z
  rw [mem_sectorSet_iff_of_monotone hθ]
  refine ⟨fun h ↦ ⟨h.1 _ rfl, h.2 _ (Fin.succ_castSucc i).symm⟩,
    fun h ↦ ⟨fun i' hi ↦ ?_, fun i' hi ↦ ?_⟩⟩
  · rw [Fin.succ_inj.1 hi]
    exact h.1
  · rw [Fin.castSucc_inj.1 (hi.trans (Fin.succ_castSucc i))]
    exact h.2

/-- Distinct sectors of a stack are disjoint. -/
theorem pairwise_disjoint_sectorSet (θ : Fin k → X → α) :
    Pairwise (Disjoint on sectorSet θ) := by
  -- The section with the index of the lower sector separates the two sectors.
  suffices ∀ j j' : Fin (k + 1), j < j' → Disjoint (sectorSet θ j) (sectorSet θ j') from
    fun j j' h ↦ h.lt_or_gt.elim (this j j') fun h' ↦ (this j' j h').symm
  refine fun j j' hjj' ↦ disjoint_left.2 fun z hz hz' ↦ ?_
  let i : Fin k := ⟨j, by omega⟩
  exact (hz.2 i le_rfl).not_gt (hz'.1 i hjj')

/-- A section and a sector of a stack are disjoint. -/
theorem disjoint_sectionSet_sectorSet (θ : Fin k → X → α) (i : Fin k) (j : Fin (k + 1)) :
    Disjoint (sectionSet θ i) (sectorSet θ j) := by
  refine disjoint_left.2 fun z hz hz' ↦ ?_
  rw [mem_sectionSet] at hz
  rcases lt_or_ge i.castSucc j with h | h
  · exact (hz'.1 i h).ne hz
  · exact (hz'.2 i h).ne' hz

/-- For pointwise monotone `θ`, the sections and sectors cover the cylinder. -/
theorem iUnion_sectionSet_union_iUnion_sectorSet (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    (⋃ i, sectionSet θ i) ∪ ⋃ j, sectorSet θ j = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hsec : ∃ i, θ i z.1 = z.2
  · obtain ⟨i, hi⟩ := hsec
    exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
  simp only [not_exists] at hsec
  refine Or.inr (mem_iUnion.2 ?_)
  by_cases habove : ∃ i, z.2 < θ i z.1
  · -- `z` lies in the sector just below the lowest section above it.
    have hne : (Finset.univ.filter fun i ↦ z.2 < θ i z.1).Nonempty := by
      obtain ⟨i, hi⟩ := habove
      exact ⟨i, by simpa using hi⟩
    let i₀ := (Finset.univ.filter fun i ↦ z.2 < θ i z.1).min' hne
    have hi₀ : z.2 < θ i₀ z.1 := by simpa using Finset.min'_mem _ hne
    refine ⟨i₀.castSucc, fun i hi ↦ ?_, fun i hi ↦ hi₀.trans_le (hθ z.1 (by simpa using hi))⟩
    refine lt_of_le_of_ne (not_lt.1 fun h ↦ ?_) (hsec i)
    exact (Fin.castSucc_lt_castSucc_iff.1 hi).not_ge
      (Finset.min'_le _ _ (by simpa using h))
  · -- `z` lies above every section.
    simp only [not_exists, not_lt] at habove
    exact ⟨Fin.last k, fun i _ ↦ lt_of_le_of_ne (habove i) (hsec i),
      fun i hi ↦ absurd hi (not_le.2 (Fin.castSucc_lt_last i))⟩

/-- For pointwise strictly monotone `θ` with values in a densely ordered type without endpoints,
each sector lies over the whole base. -/
theorem fst_image_sectorSet [Nonempty α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    Prod.fst '' sectorSet θ j = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  suffices ∃ t, (x, t) ∈ sectorSet θ j by
    obtain ⟨t, ht⟩ := this
    exact ⟨(x, t), ht, rfl⟩
  cases k with
  | zero => simp
  | succ k =>
    have hm : ∀ x, Monotone fun i ↦ θ i x := fun x ↦ (hθ x).monotone
    cases j using Fin.cases with
    | zero =>
      obtain ⟨t, ht⟩ := exists_lt (θ 0 x)
      exact ⟨t, by rw [sectorSet_zero hm]; exact ht⟩
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        obtain ⟨t, ht⟩ := exists_gt (θ (Fin.last k) x)
        exact ⟨t, by rw [Fin.succ_last, sectorSet_last hm]; exact ht⟩
      | cast i =>
        obtain ⟨t, ht⟩ := exists_between (hθ x i.castSucc_lt_succ)
        exact ⟨t, by rw [sectorSet_castSucc_succ hm]; exact ht⟩

/-- Over a nonempty base, every sector of a pointwise strictly monotone stack with values in a
densely ordered type without endpoints is nonempty. -/
theorem sectorSet_nonempty [Nonempty X] [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    (sectorSet θ j).Nonempty := by
  rw [← image_nonempty (f := Prod.fst), fst_image_sectorSet hθ j]
  exact univ_nonempty

end Order

section Topology

variable [TopologicalSpace X] {θ : Fin k → X → α}

/-- A sector bounded by finitely many continuous functions is open in the cylinder.
The functions need not be ordered. -/
theorem isOpen_sectorSet [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
    (hc : ∀ i, Continuous (θ i)) (j : Fin (k + 1)) : IsOpen (sectorSet θ j) := by
  simp only [sectorSet, ofPred_and, ofPred_forall]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_)
  · exact isOpen_lt ((hc i).comp continuous_fst) continuous_snd
  · exact isOpen_lt continuous_snd ((hc i).comp continuous_fst)

/-- The section of a continuous function is closed in the cylinder. -/
theorem isClosed_sectionSet [TopologicalSpace α] [T2Space α] {i : Fin k}
    (hθ : Continuous (θ i)) : IsClosed (sectionSet θ i) :=
  hθ.isClosed_graph

/-- Over a preconnected base, the section of a continuous function is preconnected. -/
theorem isPreconnected_sectionSet [TopologicalSpace α] [PreconnectedSpace X] {i : Fin k}
    (hθ : Continuous (θ i)) : IsPreconnected (sectionSet θ i) := by
  rw [sectionSet_eq_range]
  exact isPreconnected_range (by fun_prop)

/-- Over a connected base, the section of a continuous function is connected. -/
theorem isConnected_sectionSet [TopologicalSpace α] [ConnectedSpace X] {i : Fin k}
    (hθ : Continuous (θ i)) : IsConnected (sectionSet θ i) := by
  rw [sectionSet_eq_range]
  exact isConnected_range (by fun_prop)

/-- Every sector of a stack of continuous, pointwise strictly ordered functions with values in
an ordered semitopological field contains the graph of a continuous function. -/
theorem exists_continuous_forall_mem_sectorSet [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [TopologicalSpace α] [IsSemitopologicalRing α] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    ∃ σ : X → α, Continuous σ ∧ ∀ x, (x, σ x) ∈ sectorSet θ j := by
  cases k with
  | zero => exact ⟨fun _ ↦ 0, continuous_const, by simp⟩
  | succ k =>
    have hm : ∀ x, Monotone fun i ↦ θ i x := fun x ↦ (hθ x).monotone
    cases j using Fin.cases with
    | zero =>
      refine ⟨fun x ↦ θ 0 x - 1, by fun_prop, fun x ↦ ?_⟩
      simp [sectorSet_zero hm]
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        refine ⟨fun x ↦ θ (Fin.last k) x + 1, by fun_prop, fun x ↦ ?_⟩
        rw [Fin.succ_last, sectorSet_last hm]
        simp
      | cast i =>
        refine ⟨fun x ↦ (θ i.castSucc x + θ i.succ x) / 2, by fun_prop, fun x ↦ ?_⟩
        have h := hθ x i.castSucc_lt_succ
        rw [sectorSet_castSucc_succ hm, mem_ofPred_eq]
        constructor <;> linarith

variable {θ : Fin k → X → ℝ}

/-- Over a preconnected base, each sector of a stack of continuous, pointwise strictly ordered
real functions is preconnected. -/
theorem isPreconnected_sectorSet [PreconnectedSpace X] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    IsPreconnected (sectorSet θ j) := by
  obtain ⟨σ, hσ, hσj⟩ := exists_continuous_forall_mem_sectorSet hc hθ j
  exact isPreconnected_of_isPreconnected_preimage_prodMk_of_continuous hσ hσj fun x ↦
    (ordConnected_preimage_mk_sectorSet θ j x).isPreconnected

/-- Over a connected base, each sector of a stack of continuous, pointwise strictly ordered real
functions is connected. -/
theorem isConnected_sectorSet [ConnectedSpace X] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    IsConnected (sectorSet θ j) :=
  ⟨sectorSet_nonempty hθ j, isPreconnected_sectorSet hc hθ j⟩

end Topology

section Cylinder

variable {n : ℕ}

/-- The cylinder `S × α` over a set `S` of points of `α ^ n`, placed in `α ^ (n + 1)` with the
distinguished coordinate first. -/
def cylinder (S : Set (Fin n → α)) (z : S × α) : Fin (n + 1) → α :=
  Fin.cons z.2 z.1.val

variable {S : Set (Fin n → α)}

theorem cylinder_def (z : S × α) : cylinder S z = Fin.cons z.2 z.1.val :=
  (rfl)

@[simp]
theorem cylinder_apply_zero (z : S × α) : cylinder S z 0 = z.2 :=
  (rfl)

@[simp]
theorem tail_cylinder (z : S × α) : Fin.tail (cylinder S z) = z.1.val :=
  (rfl)

/-- Distinct points of the cylinder over `S` have distinct ambient images. -/
theorem cylinder_injective : Injective (cylinder S) := by
  intro z z' h
  have h₀ := congr_fun h 0
  have h₁ := congrArg Fin.tail h
  simp only [cylinder_apply_zero, tail_cylinder] at h₀ h₁
  exact Prod.ext (Subtype.ext h₁) h₀

/-- A point lies in the image of a subset `A` of the cylinder over `S` exactly when its last `n`
coordinates lie in `S` and, together with its distinguished coordinate, give a point of `A`. -/
theorem mem_image_cylinder {A : Set (S × α)} {y : Fin (n + 1) → α} :
    y ∈ cylinder S '' A ↔ ∃ h : Fin.tail y ∈ S, (⟨Fin.tail y, h⟩, y 0) ∈ A := by
  refine ⟨?_, fun ⟨h, hA⟩ ↦ ⟨_, hA, Fin.cons_self_tail y⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨z.1.2, hz⟩

/-- Forgetting the distinguished coordinate of the image of a subset `A` of the cylinder over `S`
gives the projection of `A` to `S`, as a subset of `α ^ n`. -/
theorem image_tail_image_cylinder (A : Set (S × α)) :
    Fin.tail '' (cylinder S '' A) = Subtype.val '' (Prod.fst '' A) := by
  simp only [image_image, tail_cylinder]

/-- The cylinder over `S` fills exactly the points whose last `n` coordinates lie in `S`. -/
theorem range_cylinder : range (cylinder S) = {y : Fin (n + 1) → α | Fin.tail y ∈ S} := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(⟨Fin.tail y, hy⟩, y 0), Fin.cons_self_tail y⟩⟩
  rintro ⟨z, rfl⟩
  simp

variable [TopologicalSpace α]

/-- The cylinder map is continuous. -/
@[fun_prop]
theorem continuous_cylinder : Continuous (cylinder S) := by
  unfold cylinder
  fun_prop

/-- The cylinder over `S` is a topological embedding into `α ^ (n + 1)`. -/
theorem isEmbedding_cylinder : IsEmbedding (cylinder S) := by
  refine .of_comp continuous_cylinder (g := fun y ↦ (Fin.tail y, y 0)) (by fun_prop) ?_
  exact IsEmbedding.subtypeVal.prodMap .id

/-- Forgetting the height identifies an ambient continuous section with its base by an
open embedding. -/
theorem isOpenEmbedding_tail_image_cylinder_sectionSet {θ : Fin k → S → α} (i : Fin k)
    (hc : Continuous (θ i)) :
    IsOpenEmbedding fun y : cylinder S '' sectionSet θ i ↦
      (⟨Fin.tail y.1, (mem_image_cylinder.mp y.2).1⟩ : S) := by
  let e : S ≃ₜ cylinder S '' sectionSet θ i :=
    (isEmbedding_graph hc).toHomeomorph.trans <|
      (Homeomorph.setCongr (sectionSet_eq_range _ _).symm).trans <|
        isEmbedding_cylinder.homeomorphImage _
  convert e.symm.isOpenEmbedding using 1
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  -- Here `rfl` unfolds the forward maps of `toHomeomorph` and `homeomorphImage`;
  -- `trans` composes them and `setCongr` changes only the membership proof.
  have hx : (e x : Fin (n + 1) → α) = cylinder S (x, θ i x) := rfl
  apply Subtype.ext
  simp [hx]

/-- An open embedding of the base extends over an ambient sector, retaining the height as the
first coordinate. -/
theorem isOpenEmbedding_cons_image_cylinder_sectorSet {S : Set (Fin n → ℝ)} {d : ℕ}
    {θ : Fin k → S → ℝ} {f : S → Fin d → ℝ} (hf : IsOpenEmbedding f)
    (hc : ∀ i, Continuous (θ i)) (j : Fin (k + 1)) :
    IsOpenEmbedding fun y : cylinder S '' sectorSet θ j ↦
      (Fin.cons (y.1 0) (f ⟨Fin.tail y.1, (mem_image_cylinder.mp y.2).1⟩) : Fin (d + 1) → ℝ) := by
  let e := isEmbedding_cylinder (S := S).homeomorphImage (sectorSet θ j)
  let g : S × ℝ → Fin (d + 1) → ℝ :=
    (Fin.consEquivL ℝ fun _ ↦ ℝ).toHomeomorph ∘ Prod.swap ∘ Prod.map f id
  have hg : IsOpenEmbedding g :=
    (Fin.consEquivL ℝ fun _ ↦ ℝ).toHomeomorph.isOpenEmbedding.comp <|
      (Homeomorph.prodComm _ _).isOpenEmbedding.comp (hf.prodMap .id)
  convert hg.comp ((isOpen_sectorSet hc j).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) using 1
  funext y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [comp_apply, Homeomorph.symm_apply_apply]
  -- Here `rfl` unfolds the forward map of `homeomorphImage`, whose `toHomeomorph`
  -- applies the cylinder map; its final `setCongr` changes only the membership proof.
  have hz : (e z : Fin (n + 1) → ℝ) = cylinder S z := rfl
  funext l
  cases l using Fin.cases <;> simp [hz, g]

end Cylinder

section Ambient

variable {n : ℕ}

section Order

variable [LinearOrder α] {C : Set (Fin n → α)} {θ : Fin k → C → α}

/-- The cells of the stack over `C ⊆ α ^ n` defined by `θ`, as subsets of `α ^ (n + 1)`: the
images under `TauCeti.cylinder` of its `k` sections and its `k + 1` sectors. -/
def stackCells (C : Set (Fin n → α)) (θ : Fin k → C → α) : Set (Set (Fin (n + 1) → α)) :=
  range (fun i ↦ cylinder C '' sectionSet θ i) ∪ range fun j ↦ cylinder C '' sectorSet θ j

@[simp]
theorem mem_stackCells {E : Set (Fin (n + 1) → α)} :
    E ∈ stackCells C θ ↔
      (∃ i, cylinder C '' sectionSet θ i = E) ∨ ∃ j, cylinder C '' sectorSet θ j = E :=
  Iff.rfl

theorem image_cylinder_sectionSet_mem_stackCells (i : Fin k) :
    cylinder C '' sectionSet θ i ∈ stackCells C θ :=
  Or.inl ⟨i, rfl⟩

theorem image_cylinder_sectorSet_mem_stackCells (j : Fin (k + 1)) :
    cylinder C '' sectorSet θ j ∈ stackCells C θ :=
  Or.inr ⟨j, rfl⟩

/-- A stack has finitely many cells. -/
theorem finite_stackCells (C : Set (Fin n → α)) (θ : Fin k → C → α) :
    (stackCells C θ).Finite :=
  (finite_range _).union (finite_range _)

section Map

variable {m : ℕ} (θ : Fin k → C → α) (f : (Fin m → α) → Fin n → α)

end Map

section Restrict

variable {D : Set (Fin n → α)} (h : D ⊆ C)

variable (θ : Fin k → C → α)

end Restrict

/-- For pointwise strictly monotone `θ` with values in a densely ordered type without endpoints,
every cell of the stack over `C` lies over the whole of `C`. -/
theorem image_tail_of_mem_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] (hθ : ∀ x, StrictMono fun i ↦ θ i x) {E : Set (Fin (n + 1) → α)}
    (hE : E ∈ stackCells C θ) : Fin.tail '' E = C := by
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rw [image_tail_image_cylinder]
  · rw [fst_image_sectionSet, Subtype.coe_image_univ]
  · rw [fst_image_sectorSet hθ, Subtype.coe_image_univ]

/-- If over each set in `𝒟` a pointwise strictly ordered stack is chosen, with values in a
densely ordered type without endpoints, then the projections of all the cells of these stacks are
exactly the sets in `𝒟`. -/
theorem image_image_tail_iUnion_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] {𝒟 : Set (Set (Fin n → α))} {k : Set (Fin n → α) → ℕ}
    {θ : ∀ C : Set (Fin n → α), Fin (k C) → C → α}
    (hθ : ∀ C ∈ 𝒟, ∀ x, StrictMono fun i ↦ θ C i x) :
    image Fin.tail '' ⋃ C ∈ 𝒟, stackCells C (θ C) = 𝒟 := by
  ext D
  simp only [mem_image, mem_iUnion₂]
  constructor
  · rintro ⟨E, ⟨C, hC, hE⟩, rfl⟩
    rwa [image_tail_of_mem_stackCells (hθ C hC) hE]
  · intro hD
    exact ⟨_, ⟨D, hD, image_cylinder_sectorSet_mem_stackCells 0⟩,
      image_tail_of_mem_stackCells (hθ D hD) (image_cylinder_sectorSet_mem_stackCells 0)⟩

/-- For pointwise monotone `θ`, the cells of the stack over `C` cover the cylinder over `C`. -/
theorem sUnion_stackCells (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    ⋃₀ stackCells C θ = Fin.tail ⁻¹' C := by
  ext y
  refine ⟨fun ⟨E, hE, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact (mem_image_cylinder.1 hy).1
  · -- The point of the cylinder over `C` above `y` lies in a section or a sector.
    have hz : ((⟨Fin.tail y, h⟩, y 0) : C × α) ∈ (⋃ i, sectionSet θ i) ∪ ⋃ j, sectorSet θ j := by
      rw [iUnion_sectionSet_union_iUnion_sectorSet hθ]
      exact mem_univ _
    rcases hz with hz | hz
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact ⟨_, image_cylinder_sectionSet_mem_stackCells i, mem_image_cylinder.2 ⟨h, hi⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact ⟨_, image_cylinder_sectorSet_mem_stackCells j, mem_image_cylinder.2 ⟨h, hj⟩⟩

/-- For pointwise injective `θ`, distinct cells of the stack over `C` are disjoint. -/
theorem pairwiseDisjoint_stackCells (hθ : ∀ x, Injective fun i ↦ θ i x) :
    (stackCells C θ).PairwiseDisjoint id := by
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) _ (⟨i', rfl⟩ | ⟨j', rfl⟩) hne <;>
    rw [onFun, id, id, disjoint_image_iff cylinder_injective]
  · exact pairwise_disjoint_sectionSet hθ fun h ↦ hne (h ▸ rfl)
  · exact disjoint_sectionSet_sectorSet θ i j'
  · exact (disjoint_sectionSet_sectorSet θ i' j).symm
  · exact pairwise_disjoint_sectorSet θ fun h ↦ hne (h ▸ rfl)

/-- Every cell of a stack meets each line parallel to the distinguished axis in an
order-connected set: a point or nothing for a section, an open interval for a sector. -/
theorem ordConnected_setOf_cons_mem_of_mem_stackCells {E : Set (Fin (n + 1) → α)}
    (hE : E ∈ stackCells C θ) (x : Fin n → α) : {t | Fin.cons t x ∈ E}.OrdConnected := by
  -- Over `x ∈ C` the slice of `cylinder C '' A` is the fibre of `A` over `x`, else it is empty.
  have key {A : Set (C × α)} (hA : ∀ x, (Prod.mk x ⁻¹' A).OrdConnected) :
      {t | Fin.cons t x ∈ cylinder C '' A}.OrdConnected := by
    by_cases hx : x ∈ C
    · convert hA ⟨x, hx⟩ using 1
      ext t
      simp only [mem_ofPred_eq, mem_preimage, mem_image_cylinder, Fin.tail_cons, Fin.cons_zero]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
    · convert ordConnected_empty (α := α) using 1
      ext t
      simp only [mem_ofPred_eq, mem_image_cylinder, Fin.tail_cons, mem_empty_iff_false,
        iff_false]
      exact fun ⟨h, _⟩ ↦ hx h
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine key fun x ↦ ?_
    convert ordConnected_singleton (a := θ i x) using 1
    ext t
    simp [mem_sectionSet, eq_comm]
  · exact key (ordConnected_preimage_mk_sectorSet θ j)

end Order

/-- For continuous, pointwise strictly monotone real `θ` over a connected base, every cell of the
stack is connected. -/
theorem isConnected_of_mem_stackCells {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hC : IsConnected C) (hc : ∀ i, Continuous (θ i)) (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C θ) : IsConnected E := by
  have := isConnected_iff_connectedSpace.1 hC
  rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (isConnected_sectionSet (hc i)).image _ continuous_cylinder.continuousOn
  · exact (isConnected_sectorSet hc hθ j).image _ continuous_cylinder.continuousOn

end Ambient

end TauCeti
