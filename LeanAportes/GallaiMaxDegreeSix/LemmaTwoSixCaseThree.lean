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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoSixDetour

@[expose] public section

/-! # Lemma 2.6, Case 3: a K₅ with at most one auxiliary edge absorbs the element that meets it -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma split_S {L X : List V} (h : 1 ≤ (L.filter (· ∈ X)).length) :
    ∃ A z B, L = A ++ z :: B ∧ z ∈ X ∧ (∀ v ∈ A, v ∉ X) ∧
      (B.filter (· ∈ X)).length + 1 = (L.filter (· ∈ X)).length := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (by omega : 0 < (L.filter (· ∈ X)).length)
  obtain ⟨hvL, hvX⟩ := List.mem_filter.mp hv
  obtain ⟨A, z, B, rfl, hz, hA⟩ := wfirst_split (S := (· ∈ X)) ⟨v, hvL, by simpa using hvX⟩
  refine ⟨A, z, B, rfl, hz, hA, ?_⟩
  have h0 : A.filter (· ∈ X) = [] := List.filter_eq_nil_iff.mpr fun x hx => by simpa using hA x hx
  rw [List.filter_append, h0, List.filter_cons_of_pos (by simpa using hz)]; simp

lemma three_seg (a b : V) {L X : List V} (hL : L.Nodup) (h3 : 3 ≤ (L.filter (· ∈ X)).length) :
    ∃ A z M z' B, L = A ++ z :: M ++ z' :: B ∧ z ∈ X ∧ z' ∈ X ∧ (∀ v ∈ M, v ∉ X) ∧ s(z, z') ≠ s(a, b) := by
  obtain ⟨A0, s1, R1, rfl, hs1, -, hc1⟩ := split_S (by omega : 1 ≤ (L.filter (· ∈ X)).length)
  obtain ⟨M1, s2, R2, rfl, hs2, hM1, hc2⟩ := split_S (by omega : 1 ≤ (R1.filter (· ∈ X)).length)
  obtain ⟨M2, s3, R3, rfl, hs3, hM2, -⟩ := split_S (by omega : 1 ≤ (R2.filter (· ∈ X)).length)
  by_cases h12 : s(s1, s2) = s(a, b)
  · refine ⟨A0 ++ s1 :: M1, s2, M2, s3, R3, by simp, hs2, hs3, hM2, fun h23 => ?_⟩
    have e : s(s1, s2) = s(s2, s3) := h12.trans h23.symm
    rw [Sym2.eq_iff] at e
    rcases e with ⟨h, -⟩ | ⟨h, -⟩
    · subst h
      have : (A0 ++ s1 :: (M1 ++ s1 :: (M2 ++ s3 :: R3))).count s1 ≥ 2 := by simp [List.count_cons]; omega
      exact false_of_count hL this
    · subst h
      have : (A0 ++ s1 :: (M1 ++ s2 :: (M2 ++ s1 :: R3))).count s1 ≥ 2 := by simp [List.count_cons]; omega
      exact false_of_count hL this
  · exact ⟨A0, s1, M1, s2, M2 ++ s3 :: R3, by simp, hs1, hs2, hM1, h12⟩

lemma caseB_seg (a b : V) {T X : List V} {w : V} (hT : T.Nodup) (hX : X.Nodup) (h5 : 5 ≤ X.length)
    (hXT : ∀ x ∈ X, x ∈ T) (hwT : w ∈ T) (hwX : w ∉ X) :
    ∃ A z M z' B, T = A ++ z :: M ++ z' :: B ∧ z ∈ X ∧ z' ∈ X ∧ (∀ v ∈ M, v ∉ X) ∧ w ∉ M ∧
      s(z, z') ≠ s(a, b) := by
  obtain ⟨A0, B0, rfl⟩ := List.append_of_mem hwT
  have hf : 5 ≤ ((A0 ++ w :: B0).filter (· ∈ X)).length :=
    le_trans h5 (length_le_of_subset hX fun x hx => List.mem_filter.mpr ⟨hXT x hx, by simpa using hx⟩)
  rw [List.filter_append, List.filter_cons_of_neg (by simpa using hwX), List.length_append] at hf
  have hwA : w ∉ A0 := fun h => by
    have : (A0 ++ w :: B0).count w ≥ 2 := by
      simp [List.count_cons]; have := List.count_pos_iff.mpr h; omega
    exact false_of_count hT this
  have hwB : w ∉ B0 := fun h => by
    have : (A0 ++ w :: B0).count w ≥ 2 := by
      simp [List.count_cons]; have := List.count_pos_iff.mpr h; omega
    exact false_of_count hT this
  by_cases hA : 3 ≤ (A0.filter (· ∈ X)).length
  · obtain ⟨A, z, M, z', B, hAe, hz, hz', hM, hne⟩ := 
      three_seg a b ((List.sublist_append_left A0 (w :: B0)).nodup hT) hA
    refine ⟨A, z, M, z', B ++ w :: B0, by rw [hAe]; simp, hz, hz', hM, fun h => hwA (by rw [hAe]; simp [h]), hne⟩
  · have hB : 3 ≤ (B0.filter (· ∈ X)).length := by omega
    obtain ⟨A, z, M, z', B, hBe, hz, hz', hM, hne⟩ :=
      three_seg a b (((List.sublist_append_right A0 (w :: B0))).nodup hT |> List.nodup_cons.mp |>.2) hB
    refine ⟨A0 ++ w :: A, z, M, z', B, by rw [hBe]; simp, hz, hz', hM, fun h => hwB (by rw [hBe]; simp [h]), hne⟩

theorem k5_aux1 [Fintype V] {k : Bool} {a b c d e w : V} (h5 : D5 a b c d e) (hw : w ∉ [a, b, c, d, e])
    {T : List V} (hT : OkT k T) (ht : ∃ x ∈ T, x ∈ [a, w, b, c, d, e])
    (hdis : ∀ f ∈ Ed k T, f ∉ sub1 (k5 a b c d e) a b w) :
    ∃ Qs : List (List V), Qs.length = 3 ∧ (∀ q ∈ Qs, IsP q) ∧
      (Qs.flatMap pedges).Perm (Ed k T ++ (cyc [a, w, b, c, d, e] ++ cyc [a, c, e, b, d])) := by
  cases k
  · by_cases hall : ∀ z ∈ [a, w, b, c, d, e], z ∈ T
    · have hT' : IsP T := hT
      obtain ⟨A, z, M, z', B, rfl, hz, hz', hM, hwM, hne⟩ :=
        caseB_seg a b (X := [a, b, c, d, e]) hT'.1 h5.nodup (by simp)
          (fun x hx => hall x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto))
          (hall w (by simp)) hw
      have hzz : z ≠ z' := by
        rintro rfl
        have : (A ++ z :: M ++ z :: B).count z ≥ 2 := by simp [List.count_cons]; omega
        exact false_of_count hT'.1 this
      exact reroute h5 hw hT' hz hz' hzz hM hwM hne hdis
    · push_neg at hall
      exact k5_auxA h5 hw hT ht hdis fun _ => hall
  · exact k5_auxA h5 hw hT ht hdis fun h => by cases h

end LeanAportes.GallaiTwoDegenerate
