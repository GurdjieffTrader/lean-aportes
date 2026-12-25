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

public import LeanAportes.GallaiTreewidthThree.PathCycle

@[expose] public section

/-! # Cycles as lists; one orientation of Claim 1; Lemma 2.3 (i) and cycles of length 3 and 4 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- The edges of the cycle that traverses the list and returns to its first vertex. -/
def cyc : List V → List (Sym2 V)
  | [] => []
  | a :: l => pedges (a :: l ++ [a])

lemma cyc_cons (a : V) (l : List V) : cyc (a :: l) = pedges (a :: l ++ [a]) := rfl

lemma cyc_snoc (z : V) (M : List V) (y : V) :
    cyc (z :: M ++ [y]) = pedges (z :: M ++ [y]) ++ [s(y, z)] := by
  rw [show z :: M ++ [y] = z :: (M ++ [y]) by simp, cyc_cons,
    show z :: (M ++ [y]) ++ [z] = (z :: M) ++ [y, z] by simp, pedges_snoc2]
  simp

lemma cyc_rotate (L₁ L₂ : List V) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    (cyc (L₁ ++ L₂)).Perm (cyc (L₂ ++ L₁)) := by
  obtain ⟨x, L₁', rfl⟩ := List.exists_cons_of_ne_nil h₁
  obtain ⟨y, L₂', rfl⟩ := List.exists_cons_of_ne_nil h₂
  have e1 : cyc (x :: L₁' ++ y :: L₂') = pedges (x :: L₁' ++ [y]) ++ pedges (y :: L₂' ++ [x]) := by
    rw [show x :: L₁' ++ y :: L₂' = x :: (L₁' ++ y :: L₂') by simp, cyc_cons,
      show x :: (L₁' ++ y :: L₂') ++ [x] = (x :: L₁') ++ y :: (L₂' ++ [x]) by simp, pedges_join]
    simp
  have e2 : cyc (y :: L₂' ++ x :: L₁') = pedges (y :: L₂' ++ [x]) ++ pedges (x :: L₁' ++ [y]) := by
    rw [show y :: L₂' ++ x :: L₁' = y :: (L₂' ++ x :: L₁') by simp, cyc_cons,
      show y :: (L₂' ++ x :: L₁') ++ [y] = (y :: L₂') ++ x :: (L₁' ++ [y]) by simp, pedges_join]
    simp
  rw [e1, e2]
  exact List.perm_append_comm

lemma cyc_reverse (z : V) (R : List V) : (cyc (z :: R.reverse)).Perm (cyc (z :: R)) := by
  rw [cyc_cons, cyc_cons, show z :: R.reverse ++ [z] = (z :: R ++ [z]).reverse by simp, pedges_reverse]
  exact List.reverse_perm _

/-- Rotate a cycle so that it starts at one of its vertices. -/
lemma exists_rotate {c : List V} {z : V} (hz : z ∈ c) :
    ∃ R, (cyc c).Perm (cyc (z :: R)) ∧ (c.Perm (z :: R)) := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hz
  rcases L₁.eq_nil_or_concat with rfl | ⟨L, w, rfl⟩
  · exact ⟨L₂, by simp, by simp⟩
  · refine ⟨L₂ ++ L ++ [w], ?_, ?_⟩
    · have := cyc_rotate (L ++ [w]) (z :: L₂) (by simp) (by simp)
      simpa [List.concat_eq_append] using this
    · rw [show z :: (L₂ ++ L ++ [w]) = (z :: L₂) ++ (L ++ [w]) by simp, List.concat_eq_append]
      exact List.perm_append_comm

/-- The first vertex of `P` that is in `c`. -/
lemma wfirst_split {P : List V} {S : V → Prop} [DecidablePred S] (h : ∃ v ∈ P, S v) :
    ∃ A z B, P = A ++ z :: B ∧ S z ∧ ∀ v ∈ A, ¬ S v := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    by_cases ha : S a
    · exact ⟨[], a, P, by simp, ha, by simp⟩
    · obtain ⟨v, hv, hSv⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact absurd hSv ha
      · obtain ⟨A, z, B, rfl, hz, hA⟩ := ih ⟨v, hv, hSv⟩
        refine ⟨a :: A, z, B, by simp, hz, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        exacts [ha, hA u hu]

/-- Success of an orientation: two paths, and the first uses only the edge `e` of the cycle. -/
def Two (F : Finset (Sym2 V)) (P : List V) (e : Sym2 V) : Prop :=
  ∃ P₁ P₂, IsDec F [P₁, P₂] ∧ e ∈ pedges P₁ ∧ ∀ f ∈ pedges P₁, f ∈ pedges P ∨ f = e

/-- One orientation of Claim 1: either there are two paths, or the vertex preceding `y` in `P` is on the cycle. -/
theorem orient {A B M : List V} {z₀ y : V}
    (hP : (A ++ z₀ :: B).Nodup) (hQ : (z₀ :: M ++ [y]).Nodup)
    (hA : ∀ v ∈ A, v ∉ z₀ :: M ++ [y])
    (hE : (pedges (A ++ z₀ :: B) ++ s(y, z₀) :: pedges (z₀ :: M ++ [y])).Nodup) :
    Two (pedges (A ++ z₀ :: B) ++ s(y, z₀) :: pedges (z₀ :: M ++ [y])).toFinset (A ++ z₀ :: B) s(y, z₀) ∨
      ∃ L w B₂, z₀ :: B = L ++ w :: y :: B₂ ∧ w ∈ z₀ :: M ++ [y] := by
  by_cases hy : y ∈ B
  · obtain ⟨B', B₂, rfl⟩ := List.append_of_mem hy
    rcases (z₀ :: B').eq_nil_or_concat with h | ⟨L, w, hL⟩
    · simp at h
    · by_cases hw : w ∈ z₀ :: M ++ [y]
      · right
        exact ⟨L, w, B₂, by rw [show z₀ :: (B' ++ y :: B₂) = (z₀ :: B') ++ y :: B₂ by simp, hL]; simp, hw⟩
      · left
        rcases L with _ | ⟨a, B₁⟩
        · simp only [List.concat_eq_append, List.nil_append, List.cons.injEq] at hL
          exact absurd (by rw [← hL.1]; simp) hw
        · simp only [List.concat_eq_append, List.cons_append, List.cons.injEq] at hL
          obtain ⟨rfl, rfl⟩ := hL
          have hB : B₁ ++ [w] ++ y :: B₂ = B₁ ++ w :: y :: B₂ := by simp
          rw [hB] at hP hE ⊢
          refine ⟨_, _, claim1_in hP hQ hA hw hE, ?_, fun f hf => ?_⟩
          · rw [show (z₀ :: B₁ ++ [w]).reverse ++ y :: B₂ = (w :: B₁.reverse) ++ z₀ :: y :: B₂ by simp,
              pedges_append_cons]
            simp [Sym2.eq_swap]
          · rw [show (z₀ :: B₁ ++ [w]).reverse ++ y :: B₂ = (w :: B₁.reverse) ++ z₀ :: y :: B₂ by simp,
              pedges_append_cons, show w :: B₁.reverse ++ [z₀] = (z₀ :: B₁ ++ [w]).reverse by simp,
              pedges_reverse] at hf
            rw [pedges_append_single, show z₀ :: (B₁ ++ w :: y :: B₂) = (z₀ :: B₁) ++ w :: y :: B₂ by simp,
              pedges_append_cons]
            simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hf ⊢
            rcases hf with hf | hf | hf
            · exact Or.inl (Or.inr (Or.inl (by simpa using hf)))
            · exact Or.inr (hf.trans Sym2.eq_swap)
            · exact Or.inl (Or.inr (Or.inr (Or.inr hf)))
  · left
    refine ⟨_, _, claim1_out hP hQ hA hy hE, by simp, fun f hf => ?_⟩
    simp only [pedges_cons_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact Or.inr rfl
    · left; rw [pedges_append_single]; exact List.mem_append_right _ hf

/-- In a list without repetitions, `a, b` and `b, a` do not both appear as neighbours. -/
lemma not_both_orders {l L L' R R' : List V} {a b : V} (hl : l.Nodup)
    (h₁ : l = L ++ a :: b :: R) (h₂ : l = L' ++ b :: a :: R') : False := by
  have i1 : l[L.length]'(by subst h₁; simp) = a := by subst h₁; simp
  have i2 : l[L.length + 1]'(by subst h₁; simp) = b := by
    subst h₁; rw [List.getElem_append_right (by simp)]; simp
  have j1 : l[L'.length]'(by subst h₂; simp) = b := by subst h₂; simp
  have j2 : l[L'.length + 1]'(by subst h₂; simp) = a := by
    subst h₂; rw [List.getElem_append_right (by simp)]; simp
  have e1 := (hl.getElem_inj_iff).mp (i1.trans j2.symm)
  have e2 := (hl.getElem_inj_iff).mp (i2.trans j1.symm)
  omega

end LeanAportes.GallaiTwoDegenerate
