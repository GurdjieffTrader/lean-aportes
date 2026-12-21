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

public import LeanAportes.Furedi589.Linear

@[expose] public section

/-! # Points in the plane with no four on a line

For a finite set `S` of points in the plane with no four on a line, the collinear triples of `S` form a
linear triple system in which every point has degree at most `|S| / 2`. Its independent sets are the
subsets with no three points on a line, so Duke, Lefmann and Rödl (`linear_indep`) give such a subset
of size at least `c √(n log n)` (Füredi 1991). -/

namespace LeanAportes.Furedi589

open Finset Real LeanAportes.VerstraeteWilson

/-- The Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- A set containing two points `x ≠ y` and lying on the line through them is collinear. -/
theorem collinear_of_subset_line {s : Set Pt} {x y : Pt} (hx : x ∈ s) (hy : y ∈ s)
    (hs : s ⊆ (affineSpan ℝ ({x, y} : Set Pt) : Set Pt)) : Collinear ℝ s := by
  have h : affineSpan ℝ s = affineSpan ℝ ({x, y} : Set Pt) :=
    le_antisymm (affineSpan_le.2 hs)
      (affineSpan_mono ℝ (Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy⟩))
  rw [Collinear, ← direction_affineSpan, h, direction_affineSpan]
  exact collinear_pair ℝ x y

open scoped Classical in
/-- The collinear triples of `S`. -/
noncomputable def colSys [DecidableEq Pt] (S : Finset Pt) : USystem Pt 3 where
  verts := S
  edges := (S.powersetCard 3).filter fun e => Collinear ℝ (e : Set Pt)
  card_edge e he := (mem_powersetCard.mp (mem_filter.mp he).1).2
  edge_sub e he := (mem_powersetCard.mp (mem_filter.mp he).1).1

variable [DecidableEq Pt]

theorem mem_colSys_edges {S e : Finset Pt} :
    e ∈ (colSys S).edges ↔ (e ⊆ S ∧ e.card = 3) ∧ Collinear ℝ (e : Set Pt) := by
  unfold colSys
  simp only [mem_filter, mem_powersetCard]

/-- With no four points on a line, the collinear triples form a linear system. -/
theorem colSys_linear {S : Finset Pt}
    (hS : ∀ A : Set Pt, A ⊆ S → A.Finite → A.ncard = 4 → ¬ Collinear ℝ A) :
    (colSys S).IsLinear := by
  intro e he f hf hne
  rw [mem_colSys_edges] at he hf
  by_contra h
  push_neg at h
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h
  rw [mem_inter] at hx hy
  have hsub : ((e ∪ f : Finset Pt) : Set Pt) ⊆ (affineSpan ℝ ({x, y} : Set Pt) : Set Pt) := by
    intro z hz
    rw [coe_union, Set.mem_union] at hz
    rcases hz with hz | hz
    · exact he.2.mem_affineSpan_of_mem_of_ne (mem_coe.2 hx.1) (mem_coe.2 hy.1) hz hxy
    · exact hf.2.mem_affineSpan_of_mem_of_ne (mem_coe.2 hx.2) (mem_coe.2 hy.2) hz hxy
  have hcol := collinear_of_subset_line (mem_coe.2 (mem_union_left _ hx.1))
    (mem_coe.2 (mem_union_left _ hy.1)) hsub
  have hcard : (e ∪ f).card = 4 := by
    have h1 := card_union_add_card_inter e f
    have h2 : (e ∩ f).card ≤ 2 := by
      by_contra h3
      push_neg at h3
      have hee : e ∩ f = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      have hff : e ∩ f = f := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (hee.symm.trans hff)
    omega
  refine hS _ ?_ (Set.toFinite _) (by rw [Set.ncard_coe_finset, hcard]) hcol
  rw [coe_union]
  exact Set.union_subset (coe_subset.2 he.1.1) (coe_subset.2 hf.1.1)

/-- Every point lies on at most `|S| / 2` collinear triples. -/
theorem two_mul_degree_le {S : Finset Pt}
    (hS : ∀ A : Set Pt, A ⊆ S → A.Finite → A.ncard = 4 → ¬ Collinear ℝ A) (v : Pt) :
    2 * (colSys S).degree v ≤ S.card := by
  have hdisj := USystem.star_erase_disjoint (colSys_linear hS) v
  have hcard := card_biUnion hdisj
  have htwo : ∀ e ∈ USystem.star (colSys S) v, (e.erase v).card = 2 := by
    intro e he
    have he' := mem_filter.mp he
    rw [card_erase_of_mem he'.2, (colSys S).card_edge e he'.1]
  rw [sum_congr rfl htwo, sum_const, smul_eq_mul] at hcard
  have hsub : (USystem.star (colSys S) v).biUnion (fun e => e.erase v) ⊆ S := by
    intro z hz
    obtain ⟨e, he, hz⟩ := mem_biUnion.mp hz
    exact (colSys S).edge_sub e (mem_filter.mp he).1 (mem_of_mem_erase hz)
  have := card_le_card hsub
  rw [hcard] at this
  unfold USystem.degree
  unfold USystem.star at this
  omega

/-- Füredi: among `n` points with no four on a line there are `⌊c √(n log n)⌋₊` with no three on a
line, for all large `n`, with `c ≤ 1`. -/
theorem furedi_subset :
    ∃ c > (0 : ℝ), c ≤ 1 ∧ ∃ N : ℝ, ∀ n : ℕ, N ≤ n → ∀ S : Finset Pt, S.card = n →
      (∀ A : Set Pt, A ⊆ S → A.Finite → A.ncard = 4 → ¬ Collinear ℝ A) →
      ∃ T ⊆ S, T.card = ⌊c * sqrt (n * log n)⌋₊ ∧
        ∀ A : Set Pt, A ⊆ T → A.Finite → A.ncard = 3 → ¬ Collinear ℝ A := by
  obtain ⟨c, hc, D₀, hlin⟩ := linear_indep (V := Pt)
  refine ⟨min c 1, lt_min hc one_pos, min_le_right _ _, max D₀ 1, ?_⟩
  intro n hn S hSn hS
  have hD : D₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hdeg : ∀ v ∈ (colSys S).verts, ((colSys S).degree v : ℝ) ≤ n := by
    intro v _
    have := two_mul_degree_le hS v
    rw [hSn] at this
    have : ((colSys S).degree v : ℝ) * 2 ≤ n := by exact_mod_cast (by omega : (colSys S).degree v * 2 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) ((colSys S).degree v)]
  obtain ⟨I, hI, hIc⟩ := hlin (colSys S) n hD (colSys_linear hS) hdeg
  have hverts : ((colSys S).verts.card : ℝ) = n := by
    show ((S.card : ℕ) : ℝ) = n; rw [hSn]
  rw [hverts] at hIc
  have hsq : sqrt (log n / n) * n = sqrt (n * log n) := by
    rw [show (n : ℝ) * log n = log n / n * n ^ 2 by field_simp]
    rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hn0.le]
  have hlog0 : 0 ≤ log (n : ℝ) := Real.log_nonneg hn1
  have hm : (⌊min c 1 * sqrt (n * log n)⌋₊ : ℝ) ≤ I.card := by
    calc (⌊min c 1 * sqrt (n * log n)⌋₊ : ℝ) ≤ min c 1 * sqrt (n * log n) :=
          Nat.floor_le (by positivity)
      _ ≤ c * sqrt (n * log n) := mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)
      _ = c * sqrt (log n / n) * n := by rw [mul_assoc, hsq]
      _ ≤ I.card := hIc
  obtain ⟨T, hTI, hTc⟩ := exists_subset_card_eq (s := I) (n := ⌊min c 1 * sqrt (n * log n)⌋₊)
    (by exact_mod_cast hm)
  refine ⟨T, hTI.trans hI.1, hTc, ?_⟩
  intro A hA hfin hA3 hcol
  have hB : hfin.toFinset ∈ (colSys S).edges := by
    rw [mem_colSys_edges]
    refine ⟨⟨?_, ?_⟩, by rwa [Set.Finite.coe_toFinset]⟩
    · intro z hz
      exact hI.1 (hTI (mem_coe.1 (hA ((Set.Finite.mem_toFinset hfin).1 hz))))
    · rw [← Set.ncard_eq_toFinset_card A hfin, hA3]
  exact hI.2 _ hB fun z hz => hTI (mem_coe.1 (hA ((Set.Finite.mem_toFinset hfin).1 hz)))

end LeanAportes.Furedi589
