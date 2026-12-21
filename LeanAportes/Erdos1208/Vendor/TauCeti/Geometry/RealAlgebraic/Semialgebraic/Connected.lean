/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/Connected.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 (cylindrical decomposition).
 -/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Connected.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.CAD.Existence

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function MvPolynomial Set

namespace TauCeti

/-- A semialgebraic subset of `ℝ ^ n` is the union of the cells of a cylindrical algebraic
decomposition that it contains. -/
private theorem IsSemialgebraic.exists_finite_isConnected_partition_fin {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : IsSemialgebraic s) :
    ∃ 𝒞 : Set (Set (Fin n → ℝ)), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧
      (∀ t ∈ 𝒞, IsConnected t ∧ IsSemialgebraic t) ∧ ⋃₀ 𝒞 = s := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := hs.exists_isCAD_subset_or_disjoint
  exact ⟨{E ∈ 𝒟 | E ⊆ s}, h𝒟.finite.subset (sep_subset _ _),
    h𝒟.isPartition.pairwiseDisjoint.subset (sep_subset _ _),
    fun E hE ↦ ⟨h𝒟.isConnected hE.1, h𝒟.isSemialgebraic hE.1⟩, h𝒟.sUnion_sep_subset hsub⟩

/-- **Connected decomposition of semialgebraic sets.** A semialgebraic subset of `σ → ℝ`, for a
finite index type `σ`, is the union of finitely many pairwise disjoint connected semialgebraic
sets. -/
theorem IsSemialgebraic.exists_finite_isConnected_partition {σ : Type*} [Finite σ]
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    ∃ 𝒞 : Set (Set (σ → ℝ)), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧
      (∀ t ∈ 𝒞, IsConnected t ∧ IsSemialgebraic t) ∧ ⋃₀ 𝒞 = s := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  -- transport a decomposition of the set read in the coordinates `Fin n`
  let φ : (Fin n → ℝ) → σ → ℝ := fun y ↦ y ∘ e
  have hφψ : LeftInverse φ (fun x ↦ x ∘ e.symm) := fun x ↦ by ext; simp [φ]
  have hψφ : RightInverse φ (fun x ↦ x ∘ e.symm) := fun y ↦ by ext; simp [φ]
  have hφ : Continuous φ := continuous_pi fun i ↦ continuous_apply (e i)
  obtain ⟨𝒟, h𝒟, hd, hc, hu⟩ :=
    IsSemialgebraic.exists_finite_isConnected_partition_fin (hs.preimage_comp e)
  refine ⟨image φ '' 𝒟, h𝒟.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨E, hE, rfl⟩ _ ⟨E', hE', rfl⟩ hne
    exact (disjoint_image_iff hψφ.injective).2 (hd hE hE' fun h ↦ hne (h ▸ rfl))
  · rintro _ ⟨E, hE, rfl⟩
    refine ⟨(hc E hE).1.image φ hφ.continuousOn, ?_⟩
    rw [image_eq_preimage_of_inverse hψφ hφψ]
    exact (hc E hE).2.preimage_comp e.symm
  · rw [← image_sUnion, hu, image_preimage_eq s hφψ.surjective]

end TauCeti
