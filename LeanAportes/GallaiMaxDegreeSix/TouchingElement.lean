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

public import LeanAportes.GallaiMaxDegreeSix.KFiveSubdivided

@[expose] public section

/-! # The element that meets: a path or a short cycle

`OkT k T`: `T` is a path (`k = false`) or a cycle of length 3 or 4 (`k = true`); `Ed k T`, its edges. `step1`:
`T` and a cycle `c` of length at least 5 that meets it decompose into two paths (Lemma 2.1 for a path, Lemma 2.2
for a short cycle). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

def Ed (k : Bool) (T : List V) : List (Sym2 V) := if k then cyc T else pedges T

def OkT (k : Bool) (T : List V) : Prop := if k then T.Nodup ∧ 3 ≤ T.length ∧ T.length ≤ 4 else IsP T

lemma OkT.nodup {k : Bool} {T : List V} (h : OkT k T) : T.Nodup := by
  cases k
  · exact h.1
  · exact h.1

lemma Ed_nodup {k : Bool} {T : List V} (h : OkT k T) : (Ed k T).Nodup := by
  cases k
  · exact pedges_nodup h.1
  · exact cyc_nodup h.1 h.2.1

lemma mem_of_mem_Ed {k : Bool} {T : List V} {e : Sym2 V} (he : e ∈ Ed k T) {x : V} (hx : x ∈ e) : x ∈ T := by
  cases k
  · exact mem_of_mem_pedges he hx
  · exact mem_of_mem_cyc he hx

lemma length_le_of_subset {l m : List V} (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl).symm
    _ ≤ m.toFinset.card := Finset.card_le_card fun x hx => by
        simp only [List.mem_toFinset] at hx ⊢; exact h x hx
    _ ≤ m.length := List.toFinset_card_le m

theorem step1 {k : Bool} {T c : List V} (hT : OkT k T) (hc : c.Nodup) (h5 : 5 ≤ c.length)
    (hE : (Ed k T ++ cyc c).Nodup) (hmeet : ∃ x ∈ T, x ∈ c)
    (hpath : k = false → (T.filter (· ∈ c)).length ≤ 5 ∧ ¬ Exc T c) :
    ∃ P₁ P₂, IsP P₁ ∧ IsP P₂ ∧ (pedges P₁ ++ pedges P₂).Perm (Ed k T ++ cyc c) := by
  cases k
  · obtain ⟨hf, hx⟩ := hpath rfl
    rcases lemma21 _ T c rfl hT.1 hc (by omega) hE hmeet hf with ⟨P₁, P₂, hD⟩ | h
    · exact ⟨P₁, P₂, hD.1 _ (by simp), hD.1 _ (by simp), perm_of_isDec2 hE hD⟩
    · exact absurd h hx
  · obtain ⟨hTn, hT3, hT4⟩ := hT
    obtain ⟨u, huc, huT⟩ : ∃ u ∈ c, u ∉ T := by
      by_contra hno; push_neg at hno
      have := length_le_of_subset hc hno; omega
    obtain ⟨R, hcy, hpe⟩ := exists_rotate huc
    have hR : (u :: R).Nodup := hpe.nodup_iff.mp hc
    have hRl : 2 ≤ R.length := by have := hpe.length_eq; simp at this; omega
    have hE' : (cyc (u :: R) ++ cyc T).Nodup := by
      have : (Ed true T ++ cyc c).Perm (cyc (u :: R) ++ cyc T) :=
        List.perm_append_comm.trans (hcy.append_right _)
      exact this.nodup_iff.mp hE
    obtain ⟨x, hxT, hxc⟩ := hmeet
    have hxR : x ∈ R := by
      have := hpe.mem_iff.mp hxc
      rcases List.mem_cons.mp this with h | h
      · exact absurd (h ▸ hxT) huT
      · exact h
    rcases lemma22 hR hRl hTn hT3 huT hE' ⟨x, hxR, hxT⟩
        (le_trans (length_filter_le (hR.of_cons)) (by omega)) with ⟨P₁, P₂, hD⟩ | ⟨h5', -⟩
    · refine ⟨P₁, P₂, hD.1 _ (by simp), hD.1 _ (by simp), ?_⟩
      refine (perm_of_isDec2 hE' hD).trans ?_
      exact (hcy.symm.append_right _).trans List.perm_append_comm
    · omega

end LeanAportes.GallaiTwoDegenerate
