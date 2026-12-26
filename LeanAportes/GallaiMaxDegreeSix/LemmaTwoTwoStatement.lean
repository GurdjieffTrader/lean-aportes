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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoTwoReturn

@[expose] public section

/-! # Lemma 2.2 of Chu, Fan and Liu, part 3: the statement -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

local notation "fs" => Sym2.map (some : V → Option V)

lemma ite_head {p : List (Option V)} {a : Option V} (h : p.head? = some a) (v : Option V) :
    (if p.head? = some v then 1 else 0) = if a = v then 1 else 0 := by
  rw [h]; simp

lemma ite_last {p : List (Option V)} {b : Option V} (h : p.getLast? = some b) (v : Option V) :
    (if p.getLast? = some v then 1 else 0) = if b = v then 1 else 0 := by
  rw [h]; simp

/-- The case where `P₁` carries the edge at `none`. -/
theorem split_core {u rk : V} {L : List (Sym2 V)} {P₁ P₂ : List (Option V)} (h1 : IsP P₁) (h2 : IsP P₂)
    (hperm : (pedges P₁ ++ pedges P₂).Perm (L.map fs ++ [s(some rk, none)]))
    (hD1 : dg (L.map fs ++ [s(some rk, none)]) (some u) = 1)
    (hev : ∀ v : V, v ≠ u → Even (dg (L.map fs ++ [s(some rk, none)]) (some v)))
    (hn1 : dg (pedges P₁) none = 1) :
    ∃ Q₁ Q₂ : List V, IsP Q₁ ∧ IsP Q₂ ∧ (pedges Q₁ ++ pedges Q₂).Perm (L ++ [s(rk, u)]) := by
  have hD : ∀ v, dg (pedges P₁) v + dg (pedges P₂) v = dg (L.map fs ++ [s(some rk, none)]) v := fun v => by
    rw [← dg_append]; exact dg_perm hperm v
  have hne1 : P₁ ≠ [] := by rintro rfl; simp [IsP] at h1
  have hne2 : P₂ ≠ [] := by rintro rfl; simp [IsP] at h2
  have pd1 := path_deg h1.1 hne1
  have pd2 := path_deg h2.1 hne2
  have hl1 := head_ne_last h1.1 h1.2
  have hl2 := head_ne_last h2.1 h2.2
  have hnone : dg (L.map fs ++ [s(some rk, none)]) none = 1 := by
    rw [dg_append, dg_map_none, dg_single (by simp)]; simp
  have hn2 : dg (pedges P₂) none = 0 := by have := hD none; omega
  have hm2n : none ∉ P₂ := by
    intro h; have := pd2 none; have := hl2 none; simp only [h, ite_true] at *; omega
  obtain ⟨a, ha⟩ : ∃ a, P₁.head? = some a := Option.ne_none_iff_exists'.mp (by simpa using hne1)
  obtain ⟨b, hb⟩ : ∃ b, P₁.getLast? = some b := Option.ne_none_iff_exists'.mp (by simpa using hne1)
  have hab : (if a = none then 1 else 0) + (if b = none then 1 else 0) = 1 := by
    have h3 := pd1 none; have h4 := hl1 none
    rw [ite_head ha, ite_last hb] at h3 h4
    by_cases hm : none ∈ P₁
    · simp only [hm, ite_true] at h3; omega
    · simp only [hm, ite_false] at h3; omega
  have hdu := hD (some u)
  rw [hD1] at hdu
  by_cases hu1 : dg (pedges P₁) (some u) = 0
  · have hsu : some u ∉ P₁ := by
      intro h; have := pd1 (some u); have := hl1 (some u); simp only [h, ite_true] at *; omega
    by_cases hbn : b = none
    · subst hbn
      exact finish_lift h1 h2 hperm hb hsu hm2n
    · have han : a = none := by
        by_contra h; simp [h, hbn] at hab
      subst han
      refine finish_lift (P₁ := P₁.reverse) ⟨List.nodup_reverse.mpr h1.1, by simpa using h1.2⟩ h2 ?_ (by rwa [List.getLast?_reverse]) (by simpa using hsu)
        hm2n
      refine List.Perm.trans ?_ hperm
      rw [pedges_reverse]
      exact List.Perm.append_right _ (List.reverse_perm _)
  · exfalso
    have hu2 : dg (pedges P₂) (some u) = 0 := by omega
    have hsu2 : some u ∉ P₂ := by
      intro h; have := pd2 (some u); have := hl2 (some u); simp only [h, ite_true] at *; omega
    have hab' : (if a = some u then 1 else 0) + (if b = some u then 1 else 0) = 1 := by
      have h3 := pd1 (some u); have h4 := hl1 (some u)
      rw [ite_head ha, ite_last hb] at h3 h4
      by_cases hm : some u ∈ P₁
      · simp only [hm, ite_true] at h3; omega
      · simp only [hm, ite_false] at h3; omega
    obtain ⟨x, X, hx⟩ := List.exists_cons_of_ne_nil hne2
    have hxP : x ∈ P₂ := by rw [hx]; simp
    obtain ⟨x0, rfl⟩ : ∃ x0, x = some x0 := by
      rcases x with _ | x0
      · exact absurd hxP hm2n
      · exact ⟨x0, rfl⟩
    have hx0 : x0 ≠ u := by rintro rfl; exact hsu2 hxP
    have hax : a ≠ some x0 := by
      intro h; subst h
      by_cases hbn : b = none
      · subst hbn; simp at hab'; exact hx0 hab'
      · simp [hbn] at hab
    have hbx : b ≠ some x0 := by
      intro h; subst h
      by_cases han : a = none
      · subst han; simp at hab'; exact hx0 hab'
      · simp [han] at hab
    have e1 := pd1 (some x0)
    rw [ite_head ha, ite_last hb, if_neg hax, if_neg hbx] at e1
    have e2 := pd2 (some x0)
    have e3 := hl2 (some x0)
    have hh : P₂.head? = some (some x0) := by rw [hx]; rfl
    rw [hh] at e2 e3
    simp only [ite_true, hxP] at e2 e3
    have e4 := hD (some x0)
    obtain ⟨k, hk⟩ := hev x0 hx0
    split_ifs at e1 <;> omega

/-- Returning from the split vertex. -/
theorem split_lift {u rk : V} {L : List (Sym2 V)} {P₁ P₂ : List (Option V)} (h1 : IsP P₁) (h2 : IsP P₂)
    (hperm : (pedges P₁ ++ pedges P₂).Perm (L.map fs ++ [s(some rk, none)]))
    (hD1 : dg (L.map fs ++ [s(some rk, none)]) (some u) = 1)
    (hev : ∀ v : V, v ≠ u → Even (dg (L.map fs ++ [s(some rk, none)]) (some v))) :
    ∃ Q₁ Q₂ : List V, IsP Q₁ ∧ IsP Q₂ ∧ (pedges Q₁ ++ pedges Q₂).Perm (L ++ [s(rk, u)]) := by
  have hD : dg (pedges P₁) none + dg (pedges P₂) none = 1 := by
    rw [← dg_append, dg_perm hperm, dg_append, dg_map_none, dg_single (by simp)]; simp
  by_cases h : dg (pedges P₁) none = 1
  · exact split_core h1 h2 hperm hD1 hev h
  · exact split_core h2 h1 (List.perm_append_comm.trans hperm) hD1 hev (by omega)

end LeanAportes.GallaiTwoDegenerate
