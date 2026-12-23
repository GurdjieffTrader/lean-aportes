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

public import LeanAportes.QuadraticMatchings.Basic

@[expose] public section

/-! The splicing lemma (Lemma 3.3 of Dvořák and Fink): two spanning cycles of disjoint vertex sets
`A` and `B` are joined along a matching `N` of edges between them. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {V : Type*} [DecidableEq V]

lemma HamOn.drop {G : SimpleGraph V} {W : Finset V} {R F R' : Finset (Finset V)}
    (h : HamOn G W R F) (hR : R' ⊆ R)
    (hs : ∀ e ∈ R, e ∉ R' → ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y) : HamOn G W R' F where
  two_sets := h.two_sets
  sub_W := h.sub_W
  sub := hR.trans h.sub
  short e he heR' := by
    by_cases heR : e ∈ R
    · exact hs e heR heR'
    · exact h.short e he heR
  two := h.two
  conn := h.conn

lemma Ext.drop {G : SimpleGraph V} {W : Finset V} {R R' : Finset (Finset V)} (h : Ext G W R)
    (hR : R' ⊆ R) (hs : ∀ e ∈ R, e ∉ R' → ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y) : Ext G W R' :=
  let ⟨F, hF⟩ := h; ⟨F, hF.drop hR hs⟩

/-- After deleting a nonempty set `X` of edges of a spanning cycle, every vertex is linked to an
endpoint of a deleted edge. -/
lemma HamOn.linked_to_removed {G : SimpleGraph V} {W : Finset V} {R F : Finset (Finset V)}
    (hF : HamOn G W R F) {X : Finset (Finset V)} (hX : X ⊆ F) (hXne : X.Nonempty) {y : V}
    (hy : y ∈ W) : ∃ e ∈ X, ∃ z ∈ e, Linked (F \ X) y z := by
  classical
  by_contra hno
  push Not at hno
  have hsub : ∀ f ∈ F \ X, f ⊆ W := fun f hf => hF.sub_W f (mem_sdiff.mp hf).1
  set K := comp (F \ X) W y with hKdef
  have hK : Closed F K := by
    intro e he x hx hxK
    by_cases heX : e ∈ X
    · exact absurd (mem_filter.mp hxK).2 (hno e heX x hx)
    · exact closed_comp hsub y e (mem_sdiff.mpr ⟨he, heX⟩) x hx hxK
  obtain ⟨e, heX⟩ := hXne
  have hc := hF.two_sets e (hX heX)
  obtain ⟨z, hz⟩ : e.Nonempty := card_pos.mp (by omega)
  have hyK : y ∈ K := mem_filter.mpr ⟨hy, Linked.refl _ _⟩
  have hzK := hK.mem_of_linked hyK (hF.conn y hy z (hF.sub_W e (hX heX) hz))
  exact hno e heX z hz (mem_filter.mp hzK).2

/-- A finite set whose classes under an equivalence relation have even sizes has a perfect matching
inside the classes. -/
lemma exists_pairing (L : V → V → Prop) [DecidableRel L] (hrefl : ∀ x, L x x)
    (hsymm : ∀ x y, L x y → L y x) (htrans : ∀ x y z, L x y → L y z → L x z) :
    ∀ T : Finset V, (∀ t ∈ T, Even #(T.filter (L t))) →
      ∃ P : Finset (Finset V), IsMatching P ∧ verts P = T ∧ ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, L x y := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨∅, ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩,
        by simp [verts], fun _ h => absurd h (notMem_empty _)⟩
    have htC : t ∈ T.filter (L t) := mem_filter.mpr ⟨ht, hrefl t⟩
    have hC2 : 1 < #(T.filter (L t)) := by
      have h1 : 0 < #(T.filter (L t)) := card_pos.mpr ⟨t, htC⟩
      obtain ⟨k, hk⟩ := hT t ht
      omega
    obtain ⟨t', ht'C, ht't⟩ := Finset.exists_mem_ne hC2 t
    have ht'T : t' ∈ T := (mem_filter.mp ht'C).1
    have hLtt' : L t t' := (mem_filter.mp ht'C).2
    set T' := (T.erase t).erase t' with hT'
    have hT'T : T' ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => mem_of_mem_erase (mem_of_mem_erase hx), ?_⟩
      intro h; have : t ∈ T' := h ▸ ht; simp [hT'] at this
    have hT'even : ∀ s ∈ T', Even #(T'.filter (L s)) := by
      intro s hs
      have hsT : s ∈ T := mem_of_mem_erase (mem_of_mem_erase hs)
      have hst : s ≠ t := by intro h; simp [hT', h] at hs
      have hst' : s ≠ t' := by intro h; simp [hT', h] at hs
      rw [hT', filter_erase, filter_erase]
      by_cases hLst : L s t
      · have hLst' : L s t' := htrans _ _ _ hLst hLtt'
        rw [card_erase_of_mem, card_erase_of_mem]
        · obtain ⟨k, hk⟩ := hT s hsT
          have : 2 ≤ #(T.filter (L s)) := by
            have : ({t, t'} : Finset V) ⊆ T.filter (L s) := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨ht, hLst⟩
              · exact mem_filter.mpr ⟨ht'T, hLst'⟩
            have := card_le_card this; rw [card_pair (Ne.symm ht't)] at this; exact this
          exact ⟨k - 1, by omega⟩
        · exact mem_filter.mpr ⟨ht, hLst⟩
        · exact mem_erase.mpr ⟨ht't, mem_filter.mpr ⟨ht'T, hLst'⟩⟩
      · have hLst' : ¬ L s t' := fun h => hLst (htrans _ _ _ h (hsymm _ _ hLtt'))
        rw [erase_eq_of_notMem (fun h => hLst' (mem_filter.mp (mem_of_mem_erase h)).2),
          erase_eq_of_notMem (fun h => hLst (mem_filter.mp h).2)]
        exact hT s hsT
    obtain ⟨P', hP'm, hP'v, hP'L⟩ := ih T' hT'T hT'even
    have htT' : t ∉ T' := by simp [hT']
    have ht'T' : t' ∉ T' := by simp [hT']
    have hdisj : ∀ f ∈ P', Disjoint ({t, t'} : Finset V) f := by
      intro f hf
      rw [Finset.disjoint_left]
      intro x hx hxf
      have hxv : x ∈ verts P' := mem_verts.mpr ⟨f, hf, hxf⟩
      rw [hP'v] at hxv
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact htT' hxv
      · exact ht'T' hxv
    refine ⟨insert {t, t'} P', ⟨?_, ?_⟩, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact card_pair (Ne.symm ht't)
      · exact hP'm.1 e he
    · intro e he f hf hef
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
      · exact absurd rfl hef
      · exact hdisj f hf
      · exact (hdisj e he).symm
      · exact hP'm.2 e he f hf hef
    · ext x
      simp only [verts, biUnion_insert, id, mem_union]
      rw [show (P'.biUnion id) = verts P' from rfl, hP'v]
      constructor
      · rintro (hx | hx)
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · exact mem_of_mem_erase (mem_of_mem_erase hx)
      · intro hx
        by_cases hxt : x = t
        · left; simp [hxt]
        by_cases hxt' : x = t'
        · left; simp [hxt']
        right; simp [hT', hxt, hxt', hx]
    · intro e he x hx y hy
      rcases mem_insert.mp he with rfl | he
      · simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hrefl _
        · exact hLtt'
        · exact hsymm _ _ hLtt'
        · exact hrefl _
      · exact hP'L e he x hx y hy

end LeanAportes.QuadraticMatchings
