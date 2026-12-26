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

public import LeanAportes.GallaiMaxDegreeSix.CaseFour

@[expose] public section

/-! # Lemma 3.1 of Chu, Fan and Liu: there is no configuration -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

/-- With `|S| = |T| = 3`, the four cases according to `S ∩ T`. -/
theorem three_three (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {u1 v1 : V}
    (hu1 : u1 ∈ Su) (hv1 : v1 ∈ Tv) (h1 : deg (G1 F u v P) u1 ≤ 4) (h2 : deg (G1 F u v P) v1 ≤ 4) : False := by
  obtain ⟨a, b, d, hSu⟩ := perm_three hS3
  have hn := c.nSu
  rw [hSu] at hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hn
  obtain ⟨⟨hab, had⟩, hbd, -⟩ := hn
  have ha : a ∈ Su := by simp [hSu]
  have hb : b ∈ Su := by simp [hSu]
  have hd : d ∈ Su := by simp [hSu]
  have hmem : ∀ z ∈ Su, z = a ∨ z = b ∨ z = d := fun z hz => by simpa [hSu] using hz
  by_cases hta : a ∈ Tv <;> by_cases htb : b ∈ Tv <;> by_cases htd : d ∈ Tv
  · exact c.case4 hS3 hT3 fun z hz => by rcases hmem z hz with rfl | rfl | rfl <;> assumption
  · exact c.case3 hS3 hT3 ha hta hb htb hab fun z hz hzT => by
      rcases hmem z hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hzT htd
  · exact c.case3 hS3 hT3 ha hta hd htd had fun z hz hzT => by
      rcases hmem z hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hzT htb
      · exact Or.inr rfl
  · exact c.case2 hS3 hT3 ha hta fun z hz hzT => by
      rcases hmem z hz with rfl | rfl | rfl
      · rfl
      · exact absurd hzT htb
      · exact absurd hzT htd
  · exact c.case3 hS3 hT3 hb htb hd htd hbd fun z hz hzT => by
      rcases hmem z hz with rfl | rfl | rfl
      · exact absurd hzT hta
      · exact Or.inl rfl
      · exact Or.inr rfl
  · exact c.case2 hS3 hT3 hb htb fun z hz hzT => by
      rcases hmem z hz with rfl | rfl | rfl
      · exact absurd hzT hta
      · rfl
      · exact absurd hzT htd
  · exact c.case2 hS3 hT3 hd htd fun z hz hzT => by
      rcases hmem z hz with rfl | rfl | rfl
      · exact absurd hzT hta
      · exact absurd hzT htb
      · rfl
  · exact c.case1 hS3 hT3 (fun z hz hzT => by
      rcases hmem z hz with rfl | rfl | rfl
      exacts [hta hzT, htb hzT, htd hzT]) hu1 hv1 h1 h2

/-- With `|S| ≤ |T|` there is no configuration. -/
theorem lemma31_le (c : Cfg F u v P Su Tv) (hST : Su.length ≤ Tv.length) : False := by
  have hS3 : Su.length = 3 := by
    rcases c.lu with h | h
    · exact absurd (c.claim2 hST (Or.inl h)) id
    · exact h
  have hT3 : Tv.length = 3 := by rcases c.lv with h | h <;> omega
  obtain ⟨u1, hu1, h1⟩ : ∃ u1 ∈ Su, deg (G1 F u v P) u1 ≤ 4 := by
    by_contra hn
    push_neg at hn
    exact c.claim2 hST (Or.inr ⟨hS3, fun a ha => by have := c.deg_G1_le (c.Su_out a ha) ha; have := hn a ha; omega⟩)
  obtain ⟨v1, hv1, h2⟩ : ∃ v1 ∈ Tv, deg (G1 F u v P) v1 ≤ 4 := by
    by_contra hn
    push_neg at hn
    refine c.swap.claim2 (by omega) (Or.inr ⟨hT3, fun a ha => ?_⟩)
    rw [G1_swap]
    have := c.swap.deg_G1_le (c.swap.Su_out a ha) ha
    rw [G1_swap] at this
    have := hn a ha
    omega
  exact c.three_three hS3 hT3 hu1 hv1 h1 h2

/-- **Lemma 3.1** (Chu, Fan and Liu), in the configuration form: there is none. -/
theorem lemma31 (c : Cfg F u v P Su Tv) : False := by
  rcases le_total Su.length Tv.length with h | h
  · exact c.lemma31_le h
  · exact c.swap.lemma31_le h

end Cfg

end LeanAportes.GallaiTwoDegenerate
