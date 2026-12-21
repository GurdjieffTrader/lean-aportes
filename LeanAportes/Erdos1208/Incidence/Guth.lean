/-
Copyright 2026 Gonzalo Olivares Velázquez.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import LeanAportes.Erdos1208.Incidence.ThreeFifths
public import LeanAportes.Erdos1208.Incidence.Isosceles
public import LeanAportes.Erdos1208.Vendor.PaperLib.Geometry.Discrete.PolynomialPartitionCore.VarietyPartitioning

@[expose] public section

/-! # Incidences between points and circles: `O(|P|^{3/5} |C|^{4/5} + |P| + |C|)`

The polynomial partition comes from Guth's variety partitioning theorem with the Milnor–Thom
component bound (`PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound`,
formal-papers), applied in dimension 2 to the points as zero-dimensional varieties. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset Real MvPolynomial

/-- A point of `ℝ^n` has dimension at most `0`. -/
theorem semialgebraicDim_singleton_le {n : ℕ} (x : Fin n → ℝ) :
    TauCeti.semialgebraicDim ({x} : Set (Fin n → ℝ)) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  rw [TauCeti.semialgebraicDim_le_iff]
  intro t ht hne d f hf
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; exact le_rfl
  exfalso
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨y, hy⟩ := hne
  have hrange : Set.range f = {f ⟨y, hy⟩} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      have : w = ⟨y, hy⟩ := Subtype.ext ((ht w.2).trans (ht hy).symm)
      rw [this]; rfl
    · rintro rfl; exact ⟨_, rfl⟩
  have hopen := hf.isOpen_range
  rw [hrange] at hopen
  exact not_isOpen_singleton _ hopen

/-- A point of the plane as the zero locus of two linear polynomials. -/
theorem singleton_eq_affineZeroLocus (x : Fin 2 → ℝ) :
    ({x} : Set (Fin 2 → ℝ)) = TauCeti.affineZeroLocus (fun i : Fin 2 => X i - C (x i)) := by
  ext y
  simp only [Set.mem_singleton_iff, TauCeti.mem_affineZeroLocus, map_sub, eval_X, eval_C,
    sub_eq_zero]
  exact funext_iff

theorem totalDegree_X_sub_C_le (i : Fin 2) (a : ℝ) :
    (X i - C a : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans ?_
  simp [totalDegree_X, totalDegree_C]

/-- The partition of a point set given by Guth's theorem. -/
theorem exists_partition : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (P : Finset Point) (D : ℕ), 1 ≤ D →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧
      ((cells P F).card : ℝ) ≤ 18 * (D : ℝ) ^ 2 ∧
      ∀ K ∈ cells P F, ((pCell P F K).card : ℝ) ≤ C₁ * P.card / (D : ℝ) ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hG⟩ :=
    PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound 2 2 1
  refine ⟨C₁, hC₁, fun P D hD => ?_⟩
  set Γ : Finset (Set (Fin 2 → ℝ)) := P.image fun p => ({toF2 p} : Set (Fin 2 → ℝ)) with hΓ
  have hsing : Function.Injective fun p : Point => ({toF2 p} : Set (Fin 2 → ℝ)) := by
    intro p q h
    exact toF2_injective (Set.singleton_injective h)
  have hΓcard : Γ.card = P.card := card_image_of_injective _ hsing
  obtain ⟨F, hF0, hFD, hfin, hcard, hbound⟩ := hG 0 (by norm_num) Γ (by
    intro V hV
    obtain ⟨p, -, rfl⟩ := mem_image.mp hV
    exact ⟨semialgebraicDim_singleton_le _, 2, _, le_rfl, fun i => totalDegree_X_sub_C_le i _,
      singleton_eq_affineZeroLocus _⟩) D hD
  set U : Set (Fin 2 → ℝ) := {y | eval y F ≠ 0} with hU
  have : Fintype (ConnectedComponents U) := Fintype.ofFinite _
  -- the set of a component
  let ψ : ConnectedComponents U → Set (Fin 2 → ℝ) := fun c =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' ({c} : Set (ConnectedComponents U)))
  have hψ : ∀ p (hp : eval (toF2 p) F ≠ 0),
      cellOf F p = ψ (ConnectedComponents.mk ⟨toF2 p, hp⟩) := by
    intro p hp
    simp only [ψ, cellOf]
    rw [connectedComponentIn_eq_image (show toF2 p ∈ U from hp)]
    congr 1
    exact connectedComponents_preimage_singleton.symm
  have hcomp : ∀ p q (hp : eval (toF2 p) F ≠ 0) (hq : eval (toF2 q) F ≠ 0),
      cellOf F p = cellOf F q →
      ConnectedComponents.mk (⟨toF2 p, hp⟩ : U) = ConnectedComponents.mk ⟨toF2 q, hq⟩ := by
    intro p q hp hq h
    have hmem : toF2 p ∈ cellOf F q := h ▸ mem_connectedComponentIn (show toF2 p ∈ U from hp)
    simp only [cellOf] at hmem
    rw [connectedComponentIn_eq_image (show toF2 q ∈ U from hq)] at hmem
    obtain ⟨w, hw, hwe⟩ := hmem
    have : w = ⟨toF2 p, hp⟩ := Subtype.ext hwe
    rw [this] at hw
    exact ConnectedComponents.coe_eq_coe'.mpr hw
  refine ⟨F, hF0, hFD, ?_, ?_⟩
  · -- the number of cells
    have hsub : cells P F ⊆ (Finset.univ : Finset (ConnectedComponents U)).image ψ := by
      intro K hK
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hK
      have hp' := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨_, mem_univ _, (hψ p hp').symm⟩
    have h1 : (cells P F).card ≤ Nat.card (ConnectedComponents U) := by
      rw [Nat.card_eq_fintype_card, ← card_univ]
      exact (card_le_card hsub).trans card_image_le
    have h2 : ((cells P F).card : ℝ) ≤ ((2 * 3 ^ 2 * D ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h1.trans hcard
    push_cast at h2
    linarith
  · -- the points of a cell
    intro K hK
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hK
    have hp₀' := (mem_filter.mp hp₀).2
    set c := ConnectedComponents.mk (⟨toF2 p₀, hp₀'⟩ : U)
    have hb := hbound c
    rw [Nat.sub_zero] at hb
    set S := {V ∈ (Γ : Set (Set (Fin 2 → ℝ))) | ∃ (y : Fin 2 → ℝ) (hy : eval y F ≠ 0),
      y ∈ V ∧ ConnectedComponents.mk (⟨y, hy⟩ : U) = c}
    have hsubS : (((pCell P F (cellOf F p₀)).image fun p => ({toF2 p} : Set (Fin 2 → ℝ))) :
        Set (Set (Fin 2 → ℝ))) ⊆ S := by
      intro V hV
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hV)
      obtain ⟨hpo, hpK⟩ := mem_filter.mp hp
      have hp' := (mem_filter.mp hpo).2
      refine ⟨Finset.mem_coe.mpr (mem_image_of_mem _ (mem_filter.mp hpo).1), toF2 p, hp',
        Set.mem_singleton _, hcomp p p₀ hp' hp₀' hpK⟩
    have hSfin : S.Finite := (Γ.finite_toSet).subset (fun V hV => hV.1)
    have hle := Set.ncard_le_ncard hsubS hSfin
    rw [Set.ncard_coe_finset, card_image_of_injective _ hsing] at hle
    rw [← hΓcard]
    calc ((pCell P F (cellOf F p₀)).card : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hle
      _ ≤ C₁ * Γ.card / (D : ℝ) ^ 2 := hb

/-- **(b0)** Incidences between points and circles in the plane. -/
theorem incidences_le_three_fifths :
    ∃ K : ℝ, ∀ (P : Finset Point) (C : Finset (Point × ℝ)), (∀ c ∈ C, 0 < c.2) →
      (incidences P C : ℝ) ≤
        K * ((P.card : ℝ) ^ (3 / 5 : ℝ) * (C.card : ℝ) ^ (4 / 5 : ℝ) + P.card + C.card) := by
  obtain ⟨C₁, hC₁, hpart⟩ := exists_partition
  exact ⟨30 + 7 * C₁, fun P C hC =>
    incidences_three_fifths_of_partition hC₁ P C hC (hpart P)⟩

/-- **(c3)** Isosceles triangles: `O(n^{9/4})`, below the exponent `7/3`. -/
theorem isosceles_le :
    ∃ K : ℝ, ∀ P : Finset Point,
      (((P ×ˢ P.offDiag).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
          dist t.1 t.2.1 = dist t.1 t.2.2).card : ℝ) ≤ K * (P.card : ℝ) ^ (9 / 4 : ℝ) :=
  isosceles_le_of_incidences incidences_le_three_fifths

end LeanAportes.Erdos1208.Incidence
