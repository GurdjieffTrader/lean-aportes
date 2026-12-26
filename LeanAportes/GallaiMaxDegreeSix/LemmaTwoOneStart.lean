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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoOnePieces

@[expose] public section

/-! # Lemma 2.1 of Chu, Fan and Liu, part 1: list tools and the setup -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma false_of_count {l : List V} (hl : l.Nodup) {x : V} (h : 2 ≤ l.count x) : False := by
  have := List.nodup_iff_count_le_one.mp hl x; omega

/-- The predecessor of an element in a list without repetitions is unique. -/
lemma pred_unique {l L1 R1 L2 R2 : List V} {x x' y : V} (hl : l.Nodup) (h1 : l = L1 ++ x :: y :: R1)
    (h2 : l = L2 ++ x' :: y :: R2) : x = x' := by
  have i1 : l[L1.length + 1]'(by subst h1; simp) = y := by
    subst h1; rw [List.getElem_append_right (by simp)]; simp
  have i2 : l[L2.length + 1]'(by subst h2; simp) = y := by
    subst h2; rw [List.getElem_append_right (by simp)]; simp
  have e := (hl.getElem_inj_iff).mp (i1.trans i2.symm)
  have j1 : l[L1.length]'(by subst h1; simp) = x := by subst h1; simp
  have j2 : l[L2.length]'(by subst h2; simp) = x' := by subst h2; simp
  have e2 : L1.length = L2.length := by omega
  have key : ∀ i j (hi : i < l.length) (hj : j < l.length), i = j → l[i] = l[j] := by
    intro i j hi hj h; subst h; rfl
  calc x = _ := j1.symm
    _ = _ := key _ _ _ _ e2
    _ = x' := j2

/-- Six distinct elements of the path that are in the cycle. -/
lemma six_le {P c : List V} {l : List V} (hl : l.Nodup) (hm : ∀ x ∈ l, x ∈ P ∧ x ∈ c) :
    l.length ≤ (P.filter (· ∈ c)).length :=
  (hl.subperm (fun x hx => List.mem_filter.mpr ⟨(hm x hx).1, by simpa using (hm x hx).2⟩)).length_le

/-- With at most five common vertices and five already known, every common vertex is one of them. -/
lemma among_five {P c : List V} (hB : (P.filter (· ∈ c)).length ≤ 5) {x1 x2 x3 x4 x5 : V}
    (hd : [x1, x2, x3, x4, x5].Nodup) (hm : ∀ x ∈ [x1, x2, x3, x4, x5], x ∈ P ∧ x ∈ c) {w : V}
    (hwP : w ∈ P) (hwc : w ∈ c) : w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4 ∨ w = x5 := by
  by_contra hw
  have h6 : (w :: [x1, x2, x3, x4, x5]).Nodup := List.nodup_cons.mpr ⟨by simpa using hw, hd⟩
  have := six_le h6 (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [⟨hwP, hwc⟩, hm x hx])
  simp at this; omega

/-- The setup: either there are two paths, or the first vertex `u1` of `P` in the cycle has both of its neighbors
`a` and `b` in the cycle further along `P`, both preceded by vertices of the cycle. -/
theorem core_split {P c : List V} (hP : P.Nodup) (hc : c.Nodup) (hc3 : 3 ≤ c.length)
    (hE : (pedges P ++ cyc c).Nodup) (hmeet : ∃ v ∈ P, v ∈ c) :
    Two2 P c ∨ ∃ (A R K L R' L2 R2 : List V) (u1 a b a' b' : V), P = A ++ u1 :: R ∧ (∀ x ∈ A, x ∉ c) ∧
      c.Perm (u1 :: b :: (K ++ [a])) ∧ (cyc c).Perm (cyc (u1 :: b :: (K ++ [a]))) ∧
      u1 :: R = L ++ a' :: a :: R' ∧ a' ∈ c ∧ u1 :: R = L2 ++ b' :: b :: R2 ∧ b' ∈ c := by
  obtain ⟨A, z₀, B, rfl, hz, hA⟩ := wfirst_split (S := fun v => v ∈ c) hmeet
  obtain ⟨R, hcyc, hperm⟩ := exists_rotate hz
  have hRlen : 2 ≤ R.length := by have := hperm.length_eq; simp at this; omega
  obtain ⟨y₁, R', rfl⟩ := List.exists_cons_of_ne_nil (show R ≠ [] by rintro rfl; simp at hRlen)
  have hR' : R' ≠ [] := by rintro rfl; simp at hRlen
  obtain ⟨Mid, yₗ, hMid⟩ : ∃ Mid yₗ, R' = Mid ++ [yₗ] := by
    rcases R'.eq_nil_or_concat with h | ⟨L, b, h⟩
    · exact absurd h hR'
    · exact ⟨L, b, by simpa using h⟩
  subst hMid
  have hmem : ∀ v, v ∈ c ↔ v ∈ z₀ :: y₁ :: Mid ++ [yₗ] := fun v => hperm.mem_iff
  have hQnd : (z₀ :: y₁ :: Mid ++ [yₗ]).Nodup := hperm.nodup_iff.mp hc
  have hF1 : (pedges (A ++ z₀ :: B) ++ s(yₗ, z₀) :: pedges (z₀ :: (y₁ :: Mid) ++ [yₗ])).Perm
      (pedges (A ++ z₀ :: B) ++ cyc c) := by
    refine List.Perm.append_left _ (List.Perm.trans ?_ hcyc.symm)
    rw [show z₀ :: y₁ :: (Mid ++ [yₗ]) = z₀ :: (y₁ :: Mid) ++ [yₗ] by simp, cyc_snoc]
    exact (List.perm_append_singleton _ _).symm
  have hA1 : ∀ v ∈ A, v ∉ z₀ :: (y₁ :: Mid) ++ [yₗ] := fun v hv h =>
    hA v hv ((hmem v).mpr (by simpa using h))
  have o1 := orient (M := y₁ :: Mid) (y := yₗ) hP (by simpa using hQnd) hA1 (hF1.nodup_iff.mpr hE)
  have hF2 : (pedges (A ++ z₀ :: B) ++ s(y₁, z₀) :: pedges (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])).Perm
      (pedges (A ++ z₀ :: B) ++ cyc c) := by
    refine List.Perm.append_left _ (List.Perm.trans ?_ hcyc.symm)
    have h3 : (s(y₁, z₀) :: pedges (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])).Perm
        (cyc (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])) := by
      rw [cyc_snoc]; exact (List.perm_append_singleton _ _).symm
    have h4 : (cyc (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])).Perm (cyc (z₀ :: y₁ :: (Mid ++ [yₗ]))) := by
      have h2 := cyc_reverse z₀ (y₁ :: (Mid ++ [yₗ]))
      rwa [show z₀ :: (y₁ :: (Mid ++ [yₗ])).reverse = z₀ :: (yₗ :: Mid.reverse) ++ [y₁] by simp] at h2
    exact h3.trans h4
  have hp2 : (z₀ :: (yₗ :: Mid.reverse) ++ [y₁]).Perm (z₀ :: y₁ :: Mid ++ [yₗ]) :=
    List.perm_iff_count.mpr fun x => by
      simp only [List.cons_append, List.count_cons, List.count_append, List.count_reverse, List.count_nil]
      omega
  have hQ2 : (z₀ :: (yₗ :: Mid.reverse) ++ [y₁]).Nodup := hp2.nodup_iff.mpr hQnd
  have hA2 : ∀ v ∈ A, v ∉ z₀ :: (yₗ :: Mid.reverse) ++ [y₁] := fun v hv h =>
    hA v hv ((hmem v).mpr (hp2.mem_iff.mp h))
  have o2 := orient (M := yₗ :: Mid.reverse) (y := y₁) hP hQ2 hA2 (hF2.nodup_iff.mpr hE)
  rcases o1 with ⟨P₁, P₂, h1, -⟩ | ⟨L, w, B₂, hL, hw⟩
  · left
    exact ⟨P₁, P₂, by rwa [← List.toFinset_eq_of_perm _ _ hF1]⟩
  rcases o2 with ⟨P₁, P₂, h2, -⟩ | ⟨L', w', B₂', hL', hw'⟩
  · left
    exact ⟨P₁, P₂, by rwa [← List.toFinset_eq_of_perm _ _ hF2]⟩
  right
  exact ⟨A, B, Mid, L, B₂, L', B₂', z₀, yₗ, y₁, w, w', rfl, hA, by simpa using hperm, by simpa using hcyc,
    hL, (hmem w).mpr (by simpa using hw), hL', (hmem w').mpr (hp2.mem_iff.mp hw')⟩

end LeanAportes.GallaiTwoDegenerate
