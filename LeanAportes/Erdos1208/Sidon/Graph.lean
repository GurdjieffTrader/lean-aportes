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

public import LeanAportes.Erdos1208.Sample
public import LeanAportes.Erdos1208.Problem
public import LeanAportes.Erdos1208.Incidence.Basic

@[expose] public section

/-! # The rank-4 system of distance coincidences

For a finite `P` in the plane and a threshold `t`, the system on `P` has
* a 4-edge `{x, y, z, w}` for two disjoint pairs at the same distance `ρ` with `r(ρ) ≤ t`,
* a 3-edge `{x, y, z}` for each isosceles triangle,
* a 2-edge `{x, y}` when the distance `|xy|` is repeated more than `t` times,

where `r(ρ)` counts the ordered pairs of `P` at distance `ρ`. An independent set has pairwise distinct
distances. This is the hypergraph of Clemen, Führer and Roche-Newton (arXiv:2606.05841, Section 3)
without the 2-edges of rich bisectors, which the random sample does not need. -/

namespace LeanAportes.Erdos1208.Sidon

open Finset Real

/-- Ordered pairs of distinct points of `P` at distance `ρ`. -/
noncomputable def rep (P : Finset Point) (ρ : ℝ) : ℕ :=
  (P.offDiag.filter fun x => dist x.1 x.2 = ρ).card

/-- Two disjoint pairs at the same distance, the distance repeated at most `t` times. -/
noncomputable def quads (P : Finset Point) (t : ℝ) : Finset ((Point × Point) × (Point × Point)) :=
  (P.offDiag ×ˢ P.offDiag).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2 ∧
    (rep P (dist z.1.1 z.1.2) : ℝ) ≤ t ∧
    z.1.1 ≠ z.2.1 ∧ z.1.1 ≠ z.2.2 ∧ z.1.2 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2

/-- Isosceles triangles, apex first. -/
noncomputable def isos (P : Finset Point) : Finset (Point × Point × Point) :=
  (P ×ˢ P.offDiag).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2

/-- Ordered pairs whose distance is repeated more than `t` times. -/
noncomputable def richPairs (P : Finset Point) (t : ℝ) : Finset (Point × Point) :=
  P.offDiag.filter fun x => t < rep P (dist x.1 x.2)

noncomputable def edges4 (P : Finset Point) (t : ℝ) : Finset (Finset Point) :=
  (quads P t).image fun z => {z.1.1, z.1.2, z.2.1, z.2.2}

noncomputable def edges3 (P : Finset Point) : Finset (Finset Point) :=
  (isos P).image fun t => {t.1, t.2.1, t.2.2}

noncomputable def edges2 (P : Finset Point) (t : ℝ) : Finset (Finset Point) :=
  (richPairs P t).image fun x => {x.1, x.2}

theorem card_four {x y z w : Point} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : ({x, y, z, w} : Finset Point).card = 4 := by
  rw [card_insert_of_notMem (by simp [hxy, hxz, hxw]), card_insert_of_notMem (by simp [hyz, hyw]),
    card_pair hzw]

theorem card_three {x y z : Point} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset Point).card = 3 := by
  rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]

theorem mem_edges4 {P : Finset Point} {t : ℝ} {e : Finset Point} (he : e ∈ edges4 P t) :
    e.card = 4 ∧ e ⊆ P := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp he
  simp only [quads, mem_filter, mem_product, mem_offDiag] at hz
  obtain ⟨⟨⟨h1, h2, h12⟩, ⟨h3, h4, h34⟩⟩, -, -, h13, h14, h23, h24⟩ := hz
  refine ⟨card_four h12 h13 h14 h23 h24 h34, ?_⟩
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

theorem mem_edges3 {P : Finset Point} {e : Finset Point} (he : e ∈ edges3 P) :
    e.card = 3 ∧ e ⊆ P := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp he
  simp only [isos, mem_filter, mem_product, mem_offDiag] at hz
  obtain ⟨⟨h1, h2, h3, h23⟩, h12, h13, -⟩ := hz
  refine ⟨card_three h12 h13 h23, ?_⟩
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

theorem mem_edges2 {P : Finset Point} {t : ℝ} {e : Finset Point} (he : e ∈ edges2 P t) :
    e.card = 2 ∧ e ⊆ P := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp he
  simp only [richPairs, mem_filter, mem_offDiag] at hz
  obtain ⟨⟨h1, h2, h12⟩, -⟩ := hz
  refine ⟨card_pair h12, ?_⟩
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl <;> assumption

/-- The rank-4 system of distance coincidences. -/
noncomputable def system (P : Finset Point) (t : ℝ) : R4System Point where
  verts := P
  edges := edges2 P t ∪ edges3 P ∪ edges4 P t
  card_edge := by
    intro e he
    simp only [mem_union] at he
    rcases he with (he | he) | he
    · have := (mem_edges2 he).1; omega
    · have := (mem_edges3 he).1; omega
    · have := (mem_edges4 he).1; omega
  edge_sub := by
    intro e he
    simp only [mem_union] at he
    rcases he with (he | he) | he
    · exact (mem_edges2 he).2
    · exact (mem_edges3 he).2
    · exact (mem_edges4 he).2

theorem isos_edge {P I : Finset Point} {t : ℝ} (hI : (system P t).IsIndep I) {x y z : Point}
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : dist x y = dist x z) : False := by
  have hIP : I ⊆ P := hI.1
  have he : ({x, y, z} : Finset Point) ∈ edges3 P :=
    mem_image.mpr ⟨(x, y, z), mem_filter.mpr ⟨mem_product.mpr ⟨hIP hx,
      mem_offDiag.mpr ⟨hIP hy, hIP hz, hyz⟩⟩, hxy, hxz, h⟩, rfl⟩
  refine hI.2 _ (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))) ?_
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

/-- An independent set of the system has pairwise distinct distances. -/
theorem hasDistinctDistances_of_indep {P I : Finset Point} {t : ℝ} (hI : (system P t).IsIndep I) :
    Erdos1208.HasDistinctDistances I := by
  have hIP : I ⊆ P := hI.1
  intro x hx y hy z hz w hw hxy hzw h
  simp only [mem_coe] at hx hy hz hw
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  by_cases hxz : x = z
  · subst hxz
    have hyw : y ≠ w := h1 rfl
    exact isos_edge hI hx hy hw hxy hzw hyw h
  by_cases hxw : x = w
  · subst hxw
    have hyz : y ≠ z := h2 rfl
    exact isos_edge hI hx hy hz hxy (Ne.symm hzw) hyz (h.trans (dist_comm _ _))
  by_cases hyz : y = z
  · subst hyz
    exact isos_edge hI hy hx hw (Ne.symm hxy) hzw hxw
      ((dist_comm _ _).trans h)
  by_cases hyw : y = w
  · subst hyw
    exact isos_edge hI hy hx hz (Ne.symm hxy) (Ne.symm hzw) hxz
      ((dist_comm _ _).trans (h.trans (dist_comm _ _)))
  have hsub : ({x, y, z, w} : Finset Point) ⊆ I := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  by_cases hr : (rep P (dist x y) : ℝ) ≤ t
  · have he : ({x, y, z, w} : Finset Point) ∈ edges4 P t :=
      mem_image.mpr ⟨((x, y), (z, w)), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_offDiag.mpr ⟨hIP hx, hIP hy, hxy⟩, mem_offDiag.mpr ⟨hIP hz, hIP hw, hzw⟩⟩,
        h, hr, hxz, hxw, hyz, hyw⟩, rfl⟩
    exact hI.2 _ (mem_union.mpr (Or.inr he)) hsub
  · have he : ({x, y} : Finset Point) ∈ edges2 P t :=
      mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hIP hx, hIP hy, hxy⟩,
        lt_of_not_ge hr⟩, rfl⟩
    refine hI.2 _ (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl he)))) ?_
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption

end LeanAportes.Erdos1208.Sidon
