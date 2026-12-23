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

public import LeanAportes.QuadraticMatchings.P45

@[expose] public section

/-! Gluing extensions along any partition into two parts. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {V : Type*} [DecidableEq V]

/-- If a matching on `A ∪ B` has an edge between `A` and `B`, an even number of vertices in `B`,
and every matching on its vertex set in either part that keeps its edges there extends, then it
extends. -/
theorem ext_glue {G : SimpleGraph V} {A B : Finset V} (hAB : Disjoint A B)
    {M : Finset (Finset V)} (hM : IsMatching M) (hMW : verts M ⊆ A ∪ B)
    (hcross : ∃ e ∈ M, ¬ e ⊆ A ∧ ¬ e ⊆ B)
    (heven : Even #(verts M ∩ B))
    (h0 : ∀ M' : Finset (Finset V), IsMatching M' → verts M' = verts M ∩ A →
      M.filter (· ⊆ A) ⊆ M' → Ext G A M')
    (h1 : ∀ M' : Finset (Finset V), IsMatching M' → verts M' = verts M ∩ B →
      M.filter (· ⊆ B) ⊆ M' → Ext G B M') :
    Ext G (A ∪ B) M := by
  classical
  set RA := M.filter (· ⊆ A) with hRA
  set RB := M.filter (· ⊆ B) with hRB
  set N := M.filter (fun e => ¬ e ⊆ A ∧ ¬ e ⊆ B) with hNdef
  have hMeq : RA ∪ RB ∪ N = M := by
    ext e
    simp only [hRA, hRB, hNdef, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro he
      by_cases h1 : e ⊆ A
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      by_cases h2 : e ⊆ B
      · exact Or.inl (Or.inr ⟨he, h2⟩)
      exact Or.inr ⟨he, h1, h2⟩
  have heW : ∀ e ∈ M, e ⊆ A ∪ B := fun e he x hx => hMW (mem_verts.mpr ⟨e, he, hx⟩)
  have hsplit : ∀ e ∈ M, #(e ∩ A) + #(e ∩ B) = #e := by
    intro e he
    rw [← card_union_of_disjoint (hAB.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.mpr (heW e he)]
  have hNAB : ∀ e ∈ N, #(e ∩ A) = 1 ∧ #(e ∩ B) = 1 := by
    intro e he
    obtain ⟨heM, h1, h2⟩ := mem_filter.mp he
    have hc := hM.1 e heM
    have hpA : 0 < #(e ∩ B) := by
      rw [card_pos]
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      apply h1
      intro x hx
      rcases mem_union.mp (heW e heM hx) with h | h
      · exact h
      · exact absurd (mem_inter.mpr ⟨hx, h⟩) (by rw [hem]; exact notMem_empty x)
    have hpB : 0 < #(e ∩ A) := by
      rw [card_pos]
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      apply h2
      intro x hx
      rcases mem_union.mp (heW e heM hx) with h | h
      · exact absurd (mem_inter.mpr ⟨hx, h⟩) (by rw [hem]; exact notMem_empty x)
      · exact h
    have := hsplit e heM
    omega
  have hNm : IsMatching N := hM.subset (filter_subset _ _)
  have hRBm : IsMatching RB := hM.subset (filter_subset _ _)
  have hRAm : IsMatching RA := hM.subset (filter_subset _ _)
  have hdisjN : ∀ R : Finset (Finset V), R ⊆ M → Disjoint R N →
      Disjoint (verts R) (verts N) := by
    intro R hR hRN
    rw [Finset.disjoint_left]
    intro x hxR hxN
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hxR
    obtain ⟨f, hf, hxf⟩ := mem_verts.mp hxN
    have := hM.eq_of_mem (hR he) (filter_subset _ _ hf) hxe hxf
    subst this
    exact Finset.disjoint_left.mp hRN he hf
  have hRBN : Disjoint (verts RB) (verts N) := hdisjN RB (filter_subset _ _) (by
    rw [Finset.disjoint_left]; intro e he heN
    exact (mem_filter.mp heN).2.2 (mem_filter.mp he).2)
  have hRAN : Disjoint (verts RA) (verts N) := hdisjN RA (filter_subset _ _) (by
    rw [Finset.disjoint_left]; intro e he heN
    exact (mem_filter.mp heN).2.1 (mem_filter.mp he).2)
  have hvRB : verts RB ⊆ B := by
    intro x hx; obtain ⟨e, he, hxe⟩ := mem_verts.mp hx; exact (mem_filter.mp he).2 hxe
  have hvRA : verts RA ⊆ A := by
    intro x hx; obtain ⟨e, he, hxe⟩ := mem_verts.mp hx; exact (mem_filter.mp he).2 hxe
  have hvM : verts M = verts RA ∪ verts RB ∪ verts N := by
    rw [← hMeq, verts_union, verts_union]
  have hvMB : verts M ∩ B = verts RB ∪ (verts N ∩ B) := by
    rw [hvM, union_inter_distrib_right, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (hAB.mono_left hvRA), empty_union,
      inter_eq_left.mpr hvRB]
  have hvMA : verts M ∩ A = verts RA ∪ (verts N ∩ A) := by
    rw [hvM, union_inter_distrib_right, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hvRB), union_empty,
      inter_eq_left.mpr hvRA]
  have hevenNB : Even #(verts N ∩ B) := by
    have h1 := card_union_of_disjoint (hRBN.mono_right (inter_subset_left : verts N ∩ B ⊆ _))
    rw [← hvMB, card_verts hRBm] at h1
    obtain ⟨r, hr⟩ := heven
    exact ⟨r - #RB, by omega⟩
  obtain ⟨P', hP'm, hP'v, -⟩ := exists_pairing (fun _ _ : V => True)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (verts N ∩ B)
    (fun _ _ => by simpa using hevenNB)
  have hExtB : Ext G B (RB ∪ P') := by
    have hm : IsMatching (RB ∪ P') := hRBm.union_of_disjoint hP'm (by
      rw [hP'v]; exact hRBN.mono_right inter_subset_left)
    have hv : verts (RB ∪ P') = verts M ∩ B := by rw [verts_union, hP'v, hvMB]
    exact h1 _ hm hv subset_union_left
  have hExtA : ∀ P'' : Finset (Finset V), IsMatching P'' →
      verts P'' = verts N ∩ A → Ext G A (RA ∪ P'') := by
    intro P'' hP''m hP''v
    have hm : IsMatching (RA ∪ P'') := hRAm.union_of_disjoint hP''m (by
      rw [hP''v]; exact hRAN.mono_right inter_subset_left)
    have hv : verts (RA ∪ P'') = verts M ∩ A := by rw [verts_union, hP''v, hvMA]
    exact h0 _ hm hv subset_union_left
  have hRAU : ∀ e ∈ RA, ¬ e ⊆ verts N := by
    intro e he hsub
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.mp (by rw [hM.1 e (filter_subset _ _ he)]; omega)
    exact Finset.disjoint_left.mp hRAN (mem_verts.mpr ⟨e, he, hx⟩) (hsub hx)
  have hRBT : ∀ e ∈ RB, ¬ e ⊆ verts N := by
    intro e he hsub
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.mp (by rw [hM.1 e (filter_subset _ _ he)]; omega)
    exact Finset.disjoint_left.mp hRBN (mem_verts.mpr ⟨e, he, hx⟩) (hsub hx)
  have hNne : N.Nonempty := by
    obtain ⟨e, he, h1, h2⟩ := hcross
    exact ⟨e, mem_filter.mpr ⟨he, h1, h2⟩⟩
  have := splice hAB hNm (fun e he => (hNAB e he).1) (fun e he => (hNAB e he).2) hNne
    hRAU hRBT hP'm hP'v hExtB hExtA
  rwa [hMeq] at this

end LeanAportes.QuadraticMatchings
