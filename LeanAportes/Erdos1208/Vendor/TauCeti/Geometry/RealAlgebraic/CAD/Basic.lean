/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.CAD.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/CAD/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 (cylindrical algebraic decomposition).
 -/
module

public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.LocallyClosed
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.SignInvariant
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Stack.Basic
import Mathlib.Topology.Separation.Connected

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set Topology MvPolynomial

namespace TauCeti

variable {n k : ℕ}

section Real

variable {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}

/-- A *semialgebraic stack* over `C ⊆ ℝ ^ n`: finitely many continuous functions
`θ₀ < θ₁ < … < θₖ₋₁` on `C` whose sections and sectors, placed in `ℝ ^ (n + 1)` by
`TauCeti.cylinder`, are semialgebraic. These are the stacks from which a cylindrical algebraic
decomposition is built. -/
structure IsSemialgebraicStack (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ) : Prop where
  /-- Each function of the stack is continuous. -/
  continuous : ∀ i, Continuous (θ i)
  /-- The functions of the stack are strictly ordered at each point. -/
  strictMono : ∀ x, StrictMono fun i ↦ θ i x
  /-- Each section of the stack is semialgebraic. -/
  isSemialgebraic_sectionSet : ∀ i, IsSemialgebraic (cylinder C '' sectionSet θ i)
  /-- Each sector of the stack is semialgebraic. -/
  isSemialgebraic_sectorSet : ∀ j, IsSemialgebraic (cylinder C '' sectorSet θ j)

/-- Every cell of a semialgebraic stack is semialgebraic. -/
theorem IsSemialgebraicStack.isSemialgebraic (hθ : IsSemialgebraicStack C θ)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C θ) : IsSemialgebraic E := by
  rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  exacts [hθ.isSemialgebraic_sectionSet i, hθ.isSemialgebraic_sectorSet j]

end Real

/-- `IsCAD n 𝒞` says that the set `𝒞` of subsets of `ℝ ^ n` is a *cylindrical algebraic
decomposition* of `ℝ ^ n`. The decomposition of `ℝ ^ 0` is the single cell `univ`. A decomposition
of `ℝ ^ (n + 1)` consists of all the cells of the stacks over the cells of a decomposition `𝒟` of
`ℝ ^ n`, where over each cell `C ∈ 𝒟` the stack `θ C` is a semialgebraic stack. The new coordinate
is coordinate `0`. -/
inductive IsCAD : (n : ℕ) → Set (Set (Fin n → ℝ)) → Prop
  /-- The decomposition of `ℝ ^ 0` into a single point. -/
  | zero : IsCAD 0 {univ}
  /-- Lift a decomposition `𝒟` of `ℝ ^ n` by a semialgebraic stack over each of its cells. -/
  | succ {n : ℕ} {𝒟 : Set (Set (Fin n → ℝ))} (k : Set (Fin n → ℝ) → ℕ)
      (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ) :
      IsCAD n 𝒟 → (∀ C ∈ 𝒟, IsSemialgebraicStack C (θ C)) →
        IsCAD (n + 1) (⋃ C ∈ 𝒟, stackCells C (θ C))

namespace IsCAD

variable {𝒞 : Set (Set (Fin n → ℝ))}

/-- Stacks over every cell of a CAD assemble into a CAD whose projections are exactly the
original cells. Any property shared by all stack cells holds on every cell of the new CAD. -/
theorem exists_succ_of_forall_exists_stack (h𝒞 : IsCAD n 𝒞)
    (P : Set (Fin (n + 1) → ℝ) → Prop)
    (h : ∀ C ∈ 𝒞, ∃ k, ∃ θ : Fin k → C → ℝ, IsSemialgebraicStack C θ ∧
      ∀ E ∈ stackCells C θ, P E) :
    ∃ 𝒟, IsCAD (n + 1) 𝒟 ∧ image Fin.tail '' 𝒟 = 𝒞 ∧ ∀ E ∈ 𝒟, P E := by
  classical
  have hstack (C : Set (Fin n → ℝ)) : ∃ k, ∃ θ : Fin k → C → ℝ, C ∈ 𝒞 →
      IsSemialgebraicStack C θ ∧ ∀ E ∈ stackCells C θ, P E := by
    by_cases hC : C ∈ 𝒞
    · obtain ⟨k, θ, hθ⟩ := h C hC
      exact ⟨k, θ, fun _ ↦ hθ⟩
    · exact ⟨0, Fin.elim0, fun h ↦ (hC h).elim⟩
  choose k θ hθ using hstack
  refine ⟨_, .succ k θ h𝒞 (fun C hC ↦ (hθ C hC).1), ?_, ?_⟩
  · exact image_image_tail_iUnion_stackCells fun C hC ↦ (hθ C hC).1.strictMono
  · intro E hE
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.mp hE
    exact (hθ C hC).2 E hE

/-- A cylindrical algebraic decomposition has finitely many cells. -/
theorem finite (h : IsCAD n 𝒞) : 𝒞.Finite := by
  induction h with
  | zero => exact finite_singleton _
  | succ k θ _ _ ih => exact ih.biUnion fun C _ ↦ finite_stackCells C (θ C)

/-- Every cell of a cylindrical algebraic decomposition is semialgebraic. -/
theorem isSemialgebraic (h : IsCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    IsSemialgebraic E := by
  induction h with
  | zero =>
    rw [mem_singleton_iff.1 hE]
    exact isSemialgebraic_univ
  | succ k θ _ hθ _ =>
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
    exact (hθ C hC).isSemialgebraic hE

/-- Every cell of a cylindrical algebraic decomposition is connected, and in particular
nonempty. -/
theorem isConnected (h : IsCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) : IsConnected E := by
  induction h with
  | zero =>
    rw [mem_singleton_iff.1 hE, univ_unique]
    exact isConnected_singleton
  | succ k θ _ hθ ih =>
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
    exact isConnected_of_mem_stackCells (ih hC) (hθ C hC).continuous (hθ C hC).strictMono hE

/-- Every cell of a cylindrical algebraic decomposition is locally closed. -/
theorem isLocallyClosed (h : IsCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) : IsLocallyClosed E := by
  induction h with
  | zero =>
    rw [mem_singleton_iff.1 hE]
    exact isClosed_univ.isLocallyClosed
  | @succ n 𝒟 k θ _ hθ ih =>
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
    -- The cylinder over the locally closed cell `C` is an embedding with locally closed range.
    have hrange : IsLocallyClosed (range (cylinder C)) := by
      rw [range_cylinder]
      exact (ih hC).preimage (continuous_pi fun i ↦ continuous_apply i.succ)
    have hcyl := isEmbedding_cylinder (S := C) |>.isInducing
    rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (isClosed_sectionSet ((hθ C hC).continuous i)).isLocallyClosed.image hcyl hrange
    · exact (isOpen_sectorSet (hθ C hC).continuous j).isLocallyClosed.image hcyl hrange

/-- Every cell `E` of a cylindrical algebraic decomposition of `ℝ ^ n` is mapped homeomorphically
onto an open subset of some `ℝ ^ d` by a coordinate projection `x ↦ x ∘ ι`, with `ι : Fin d → Fin n`
injective. A section of a stack is projected like its base cell, since it is the graph of a
continuous function on that cell; a sector is open in the cylinder over its base cell, and its
projection also keeps the new coordinate `0`. -/
theorem exists_injective_isOpenEmbedding_comp (h : IsCAD n 𝒞) {E : Set (Fin n → ℝ)}
    (hE : E ∈ 𝒞) :
    ∃ d, ∃ ι : Fin d → Fin n, Injective ι ∧ IsOpenEmbedding fun x : E ↦ x.1 ∘ ι := by
  induction h with
  | zero =>
    rw [mem_singleton_iff.1 hE]
    exact ⟨0, id, injective_id, isOpen_univ.isOpenEmbedding_subtypeVal⟩
  | @succ n 𝒟 k θ _ hθ ih =>
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
    obtain ⟨d, ι, hι, hf⟩ := ih hC
    rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨d, Fin.succ ∘ ι, (Fin.succ_injective _).comp hι, ?_⟩
      exact hf.comp (isOpenEmbedding_tail_image_cylinder_sectionSet i ((hθ C hC).continuous i))
    · refine ⟨d + 1, Fin.cons 0 (Fin.succ ∘ ι),
        Fin.cons_injective_iff.2 ⟨fun ⟨l, hl⟩ ↦ Fin.succ_ne_zero _ hl,
          (Fin.succ_injective _).comp hι⟩, ?_⟩
      convert isOpenEmbedding_cons_image_cylinder_sectorSet hf (hθ C hC).continuous j using 1
      funext y l
      cases l using Fin.cases <;> simp [Fin.tail]

/-- Every cell of a cylindrical algebraic decomposition of `ℝ ^ (n + 1)` contains the graph of a
continuous function on its projection `Fin.tail '' E`: a section is such a graph, and a sector
contains one. -/
theorem exists_continuous_cons_mem {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsCAD (n + 1) 𝒞)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ 𝒞) :
    ∃ g : Fin.tail '' E → ℝ, Continuous g ∧ ∀ x, Fin.cons (g x) x.1 ∈ E := by
  cases h with
  | succ k θ h𝒟 hθ =>
    obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
    rw [image_tail_of_mem_stackCells (hθ C hC).strictMono hE]
    rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨θ C i, (hθ C hC).continuous i, fun x ↦ ⟨(x, θ C i x), by simp [mem_sectionSet],
        cylinder_def _⟩⟩
    · obtain ⟨g, hg, hgj⟩ :=
        exists_continuous_forall_mem_sectorSet (hθ C hC).continuous (hθ C hC).strictMono j
      exact ⟨g, hg, fun x ↦ ⟨(x, g x), hgj x, cylinder_def _⟩⟩

/-- A cylindrical cell with finite vertical fibers has injective vertical projection. -/
theorem injOn_tail_of_finite {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    (h : IsCAD (n + 1) 𝒞) {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ 𝒞)
    (hfin : ∀ x, {t : ℝ | Fin.cons t x ∈ E}.Finite) : InjOn Fin.tail E := by
  have hconn (x : Fin n → ℝ) : {t : ℝ | Fin.cons t x ∈ E}.OrdConnected := by
    cases h with
    | succ k θ h𝒟 hθ =>
      obtain ⟨C, _, hEC⟩ := mem_iUnion₂.1 hE
      exact ordConnected_setOf_cons_mem_of_mem_stackCells hEC x
  have hsub (x : Fin n → ℝ) : {t : ℝ | Fin.cons t x ∈ E}.Subsingleton := by
    intro a ha b hb
    by_contra hab
    exact (hfin x).not_infinite
      ((hconn x).isPreconnected.infinite_of_nontrivial ⟨a, ha, b, hb, hab⟩)
  intro x hx y hy hxy
  have hzero : x 0 = y 0 := hsub (Fin.tail x)
    (by simpa using hx) (by simpa [hxy] using hy)
  exact Fin.cons_self_tail x ▸ Fin.cons_self_tail y ▸ congrArg₂ Fin.cons hzero hxy

/-- Projection is a topological embedding on a cylindrical cell whenever it is injective
there. The continuous section supplied by the stack is its inverse on the projected cell. -/
theorem isEmbedding_tail_of_injOn {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    (h : IsCAD (n + 1) 𝒞) {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ 𝒞)
    (hinj : InjOn Fin.tail E) : IsEmbedding fun x : E ↦ Fin.tail x.1 := by
  obtain ⟨g, hg, hgE⟩ := h.exists_continuous_cons_mem hE
  let p : E → Fin.tail '' E := fun x ↦ ⟨Fin.tail x.1, mem_image_of_mem _ x.2⟩
  let r : Fin.tail '' E → Fin (n + 1) → ℝ := fun x ↦ Fin.cons (g x) x.1
  have hp : Continuous p := by fun_prop
  have hr : Continuous r := by fun_prop
  have hrp : r ∘ p = Subtype.val := by
    funext x
    exact hinj (hgE (p x)) x.2 (by simp [p])
  exact IsEmbedding.subtypeVal.comp
    (IsEmbedding.of_comp hp hr (hrp ▸ IsEmbedding.subtypeVal))

/-- The cells of a cylindrical algebraic decomposition of `ℝ ^ n` partition `ℝ ^ n`. -/
theorem isPartition (h : IsCAD n 𝒞) : Setoid.IsPartition 𝒞 := by
  induction h with
  | zero => exact ⟨fun h ↦ empty_ne_univ (mem_singleton_iff.1 h), fun a ↦ ⟨univ, by simp, by simp⟩⟩
  | @succ n 𝒟 k θ h𝒟 hθ ih =>
    refine PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ (fun y ↦ ?_) fun h₀ ↦ ?_
    · -- Cells over distinct base cells have disjoint projections.
      simp only [PairwiseDisjoint, Set.Pairwise, mem_iUnion₂, onFun, id]
      rintro E ⟨C, hC, hE⟩ E' ⟨C', hC', hE'⟩ hne
      rcases eq_or_ne C C' with rfl | hCC'
      · exact pairwiseDisjoint_stackCells (fun x ↦ ((hθ C hC).strictMono x).injective) hE hE'
          hne
      · refine Disjoint.of_image (f := Fin.tail) ?_
        rw [image_tail_of_mem_stackCells (hθ C hC).strictMono hE,
          image_tail_of_mem_stackCells (hθ C' hC').strictMono hE']
        exact ih.pairwiseDisjoint hC hC' hCC'
    · -- A point lies in a cell of the stack over the base cell containing its projection.
      obtain ⟨C, ⟨hC, hyC⟩, -⟩ := ih.2 (Fin.tail y)
      have hy : y ∈ ⋃₀ stackCells C (θ C) := by
        rw [sUnion_stackCells fun x ↦ ((hθ C hC).strictMono x).monotone]
        exact hyC
      obtain ⟨E, hE, hyE⟩ := hy
      exact ⟨E, mem_iUnion₂.2 ⟨C, hC, hE⟩, hyE⟩
    · exact not_nonempty_empty ((IsCAD.succ k θ h𝒟 hθ).isConnected h₀).nonempty

/-- The projections of the cells of a cylindrical algebraic decomposition of `ℝ ^ (n + 1)`,
forgetting the distinguished coordinate `0`, form a cylindrical algebraic decomposition of
`ℝ ^ n`. -/
theorem image_tail {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsCAD (n + 1) 𝒞) :
    IsCAD n (image Fin.tail '' 𝒞) := by
  cases h with
  | succ k θ h𝒟 hθ => rwa [image_image_tail_iUnion_stackCells fun C hC ↦ (hθ C hC).strictMono]

/-- A set containing or missing each cell of a cylindrical algebraic decomposition is the union
of the cells it contains. -/
theorem sUnion_sep_subset (h : IsCAD n 𝒞) {s : Set (Fin n → ℝ)}
    (hs : ∀ E ∈ 𝒞, E ⊆ s ∨ Disjoint E s) : ⋃₀ {E ∈ 𝒞 | E ⊆ s} = s := by
  refine Subset.antisymm (sUnion_subset fun E hE ↦ hE.2) fun y hy ↦ ?_
  obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 (h.isPartition.sUnion_eq_univ ▸ mem_univ y)
  exact ⟨E, ⟨hE, (hs E hE).resolve_right fun hd ↦ disjoint_left.1 hd hyE hy⟩, hyE⟩

/-- **Projections of unions of cells.** If a set `s ⊆ ℝ ^ (n + 1)` contains or misses each cell of
a cylindrical algebraic decomposition, then its projection forgetting coordinate `0` is
semialgebraic: it is the union of the projections of the cells contained in `s`, which are cells
of the projected decomposition. -/
theorem isSemialgebraic_image_tail {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsCAD (n + 1) 𝒞)
    {s : Set (Fin (n + 1) → ℝ)} (hs : ∀ E ∈ 𝒞, E ⊆ s ∨ Disjoint E s) :
    IsSemialgebraic (Fin.tail '' s) := by
  rw [← h.sUnion_sep_subset hs, sUnion_eq_biUnion, image_iUnion₂]
  exact .biUnion (h.finite.subset (sep_subset _ _)) fun E hE ↦
    h.image_tail.isSemialgebraic (mem_image_of_mem _ hE.1)

end IsCAD

end TauCeti
