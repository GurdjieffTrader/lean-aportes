/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/Dimension/Fiber/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Section 2.8.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set Topology

namespace TauCeti

variable {m n : ℕ}

/-- Forgetting one coordinate preserves the dimension of a semialgebraic set if every
vertical fiber is finite. Empty sets and empty fibers are allowed. -/
theorem IsSemialgebraic.semialgebraicDim_image_tail_of_finite
    {s : Set (Fin (n + 1) → ℝ)} (hs : IsSemialgebraic s)
    (hfin : ∀ x, {t : ℝ | Fin.cons t x ∈ s}.Finite) :
    semialgebraicDim (Fin.tail '' s) = semialgebraicDim s := by
  obtain ⟨𝒞, h𝒞, hsub⟩ := hs.exists_isCAD_subset_or_disjoint
  refine le_antisymm hs.semialgebraicDim_image_tail_le ?_
  rw [h𝒞.semialgebraicDim_eq_iSup hsub]
  refine iSup₂_le fun E hE ↦ ?_
  exact semialgebraicDim_le_of_isEmbedding
    (h𝒞.isEmbedding_tail_of_injOn hE.1
      (h𝒞.injOn_tail_of_finite hE.1 fun x ↦ (hfin x).subset fun _ ht ↦ hE.2 ht))
    (by rintro _ ⟨x, rfl⟩; exact mem_image_of_mem _ (hE.2 x.2))

end TauCeti
