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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoOne

@[expose] public section

/-! # Lemma 2.2 of Chu, Fan and Liu, part 1: degrees in paths and cycles -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {α : Type*} [DecidableEq α]

/-- Number of edges of a list that touch `v`. -/
def dg (L : List (Sym2 α)) (v : α) : ℕ := L.countP fun e => decide (v ∈ e)

lemma dg_append (L M : List (Sym2 α)) (v : α) : dg (L ++ M) v = dg L v + dg M v := List.countP_append ..

lemma dg_perm {L M : List (Sym2 α)} (h : L.Perm M) (v : α) : dg L v = dg M v := h.countP_eq _

lemma dg_cons (e : Sym2 α) (L : List (Sym2 α)) (v : α) :
    dg (e :: L) v = dg L v + if v ∈ e then 1 else 0 := by
  unfold dg; rw [List.countP_cons]; simp

lemma dg_single {a b : α} (hab : a ≠ b) (v : α) :
    dg [s(a, b)] v = (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  unfold dg; simp only [List.countP_singleton, Sym2.mem_iff]
  by_cases h1 : v = a
  · subst h1; simp [hab]
  · by_cases h2 : v = b
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma dg_zero {L : List (Sym2 α)} {v : α} (h : ∀ e ∈ L, v ∉ e) : dg L v = 0 :=
  List.countP_eq_zero.mpr fun e he => by simpa using h e he

/-- Edges of a path at a vertex, plus its occurrences as an end. -/
theorem path_deg : ∀ {p : List α}, p.Nodup → p ≠ [] → ∀ v,
    dg (pedges p) v + (if p.head? = some v then 1 else 0) + (if p.getLast? = some v then 1 else 0) =
      if v ∈ p then 2 else 0
  | [a], _, _, v => by
      by_cases h : a = v
      · subst h; simp [dg]
      · simp [dg, h, Ne.symm h]
  | a :: b :: l, hp, _, v => by
      have ih := path_deg (p := b :: l) (List.nodup_cons.mp hp).2 (by simp) v
      have ha : a ∉ b :: l := (List.nodup_cons.mp hp).1
      have hab : a ≠ b := fun h => ha (by simp [h])
      rw [pedges_cons_cons, dg_cons]
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons, Sym2.mem_iff] at ih ⊢
      have hlast : (b :: l).getLast? = some a → False := fun h => ha (List.mem_of_getLast? h)
      by_cases h1 : v = a
      · subst h1
        have e1 : (if v ∈ b :: l then 2 else 0) = 0 := by simp [ha]
        have e2 : (if (b :: l).getLast? = some v then 1 else 0) = 0 := if_neg hlast
        have e3 : (if b = v then 1 else 0) = 0 := by simp [Ne.symm hab]
        rw [e1, e2, e3] at ih
        simp [e2]; omega
      · have e4 : (if a = v then 1 else 0) = 0 := by simp [Ne.symm h1]
        have e5 : (if v ∈ a :: b :: l then 2 else 0) = if v ∈ b :: l then 2 else 0 := by simp [h1]
        have e6 : (if v = a ∨ v = b then 1 else 0) = if b = v then 1 else 0 := by
          by_cases h2 : v = b
          · subst h2; simp
          · simp [h1, h2, Ne.symm h2]
        rw [e4, e5, e6]; omega

lemma head_ne_last {p : List α} (hp : p.Nodup) (h2 : 2 ≤ p.length) (v : α) :
    (if p.head? = some v then 1 else 0) + (if p.getLast? = some v then 1 else 0) ≤ 1 := by
  rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons]
    by_cases h1 : a = v
    · subst h1
      have : (b :: l).getLast? ≠ some a := fun h => (List.nodup_cons.mp hp).1 (List.mem_of_getLast? h)
      simp [this]
    · simp [h1]; split_ifs <;> omega

/-- Edges of a cycle at a vertex. -/
theorem cyc_deg {c : List α} (hc : c.Nodup) (h3 : 3 ≤ c.length) (v : α) :
    dg (cyc c) v = if v ∈ c then 2 else 0 := by
  obtain ⟨z, T, rfl⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by rintro rfl; simp at h3)
  obtain ⟨M, y, hT⟩ : ∃ M y, T = M ++ [y] := by
    rcases T.eq_nil_or_concat with h | ⟨L, b, h⟩
    · subst h; simp at h3
    · exact ⟨L, b, by simpa using h⟩
  subst hT
  have hzy : z ≠ y := fun h => by
    subst h; simp at hc
  rw [show z :: (M ++ [y]) = z :: M ++ [y] by simp, cyc_snoc, dg_append, dg_single (Ne.symm hzy)]
  have hp := path_deg (p := z :: M ++ [y]) (by simpa using hc) (by simp) v
  have eh : ((z :: M ++ [y]).head? = some v) ↔ z = v := by simp
  have el : ((z :: M ++ [y]).getLast? = some v) ↔ y = v := by
    rw [show z :: M ++ [y] = z :: (M ++ [y]) by simp, List.getLast?_cons, List.getLast?_append]; simp
  have hm : (v ∈ z :: M ++ [y]) ↔ v ∈ z :: (M ++ [y]) := by simp
  simp only [eh, el] at hp
  simp only [hm] at hp ⊢
  have a1 : (if z = v then 1 else 0) = (if v = z then 1 else 0) := by by_cases h : v = z <;> simp [h, eq_comm]
  have a2 : (if y = v then 1 else 0) = (if v = y then 1 else 0) := by by_cases h : v = y <;> simp [h, eq_comm]
  omega

end LeanAportes.GallaiTwoDegenerate
