/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Stack.Fiber` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Stack/Fiber.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Stack.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set Topology

namespace TauCeti

variable {n k : ℕ}

-- Simplify fiber predicates before simp expands membership in the image.

/-- The fiber of a section over any ambient base point is finite, even outside the base. -/
@[simp↓] theorem finite_setOf_cons_mem_image_cylinder_sectionSet {α : Type*} {C : Set (Fin n → α)}
    (θ : Fin k → C → α) (i : Fin k) (x : Fin n → α) :
    {t : α | Fin.cons t x ∈ cylinder C '' sectionSet θ i}.Finite := by
  by_cases hx : x ∈ C
  · apply (finite_singleton (θ i ⟨x, hx⟩)).subset
    intro t ht
    obtain ⟨hx', ht'⟩ := (mem_image_cylinder (y := Fin.cons t x)).mp ht
    have ht'' := mem_sectionSet.mp ht'
    simpa only [Fin.tail_cons, Fin.cons_zero, mem_singleton_iff] using ht''.symm
  · have he : {t : α | Fin.cons t x ∈ cylinder C '' sectionSet θ i} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_image_cylinder, Fin.tail_cons, Fin.cons_zero, notMem_empty,
        iff_false, not_exists]
      exact fun h ↦ (hx h).elim
    rw [he]
    exact finite_empty

/-- A sector has an infinite fiber exactly over its base. This includes unbounded sectors. -/
@[simp↓] theorem infinite_setOf_cons_mem_image_cylinder_sectorSet_iff {α : Type*} [LinearOrder α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    {C : Set (Fin n → α)} {θ : Fin k → C → α}
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) (x : Fin n → α) :
    {t : α | Fin.cons t x ∈ cylinder C '' sectorSet θ j}.Infinite ↔ x ∈ C := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.nonempty
    obtain ⟨hx, _⟩ := (mem_image_cylinder (y := Fin.cons t x)).mp ht
    simpa only [Fin.tail_cons] using hx
  · intro hx
    have he : {t : α | Fin.cons t x ∈ cylinder C '' sectorSet θ j} =
        (fun t ↦ (⟨x, hx⟩, t)) ⁻¹' sectorSet θ j := by
      ext t
      simp only [mem_ofPred_eq, mem_image_cylinder, Fin.tail_cons, Fin.cons_zero, mem_preimage]
      exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨hx, ht⟩⟩
    rw [he]
    cases k with
    | zero =>
      simpa only [sectorSet_fin_zero, preimage_univ] using (infinite_univ : (univ : Set α).Infinite)
    | succ k =>
      have hm : ∀ x, Monotone fun i ↦ θ i x := fun x ↦ (hθ x).monotone
      cases j using Fin.cases with
      | zero =>
        simpa only [sectorSet_zero hm, preimage_ofPred_eq, Iio_def] using Iio_infinite (θ 0 ⟨x, hx⟩)
      | succ j =>
        cases j using Fin.lastCases with
        | last =>
          simpa only [Fin.succ_last, sectorSet_last hm, preimage_ofPred_eq, Ioi_def] using
            Ioi_infinite (θ (Fin.last k) ⟨x, hx⟩)
        | cast i =>
          simpa only [sectorSet_castSucc_succ hm, preimage_ofPred_eq, Ioo_def] using
            Ioo_infinite (hθ ⟨x, hx⟩ i.castSucc_lt_succ)

end TauCeti
