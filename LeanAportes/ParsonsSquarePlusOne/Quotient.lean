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

public import LeanAportes.ParsonsSquarePlusOne.Spectral

@[expose] public section

/-! The far map is an automorphism (`P` commutes with `A`). Classes `{v, far v}`, adjacency in the
quotient, and the two common neighbours in the quotient of two classes. -/

open Finset Matrix SimpleGraph

namespace ParsonsSqSucc

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
variable (h : Hyp G q)
include h

theorem mul_P_apply (M : Matrix V V ℝ) (u z : V) : (M * h.P) u z = M u (h.far z) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (h.far z)]
  · simp [Hyp.P, h.far_far]
  · intro b _ hb
    have : z ≠ h.far b := fun e => hb (by rw [e, h.far_far])
    simp [Hyp.P, this]
  · simp

theorem P_mul_apply (M : Matrix V V ℝ) (u z : V) : (h.P * M) u z = M (h.far u) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (h.far u)]
  · simp [Hyp.P]
  · intro b _ hb; simp [Hyp.P, hb]
  · simp

/-- The far map is an automorphism. -/
theorem adj_far {x y : V} (hxy : G.Adj x y) : G.Adj (h.far x) (h.far y) := by
  set A := G.adjMatrix ℝ
  have hsq : A * A = (q : ℝ) • (1 : Matrix V V ℝ) + Jm V - h.P := h.sq_eq
  have hP : h.P = (q : ℝ) • (1 : Matrix V V ℝ) + Jm V - A * A := by rw [hsq]; abel
  have hcomm : A * h.P = h.P * A := by
    rw [hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, h.adj_mul_J, h.J_mul_adj, Matrix.mul_assoc]
  have e := congrFun (congrFun hcomm x) (h.far y)
  rw [h.mul_P_apply, h.P_mul_apply, h.far_far] at e
  simp only [A, adjMatrix_apply] at e
  by_contra hn
  simp [hxy, hn] at e

theorem adj_far_iff {x y : V} : G.Adj (h.far x) (h.far y) ↔ G.Adj x y :=
  ⟨fun hh => by simpa [h.far_far] using h.adj_far hh, h.adj_far⟩

theorem adj_far_left {x y : V} : G.Adj (h.far x) y ↔ G.Adj x (h.far y) := by
  rw [← h.adj_far_iff, h.far_far]

/-- Same class under the far map. -/
def Cl (x y : V) : Prop := y = x ∨ y = h.far x

/-- Adjacency in the quotient by the far map. -/
def HA (x y : V) : Prop := G.Adj x y ∨ G.Adj x (h.far y)

theorem HA.symm {x y : V} (hh : h.HA x y) : h.HA y x := by
  rcases hh with hh | hh
  · exact Or.inl hh.symm
  · right; rw [← h.adj_far_left]; exact hh.symm

theorem HA_far_right {x y : V} : h.HA x (h.far y) ↔ h.HA x y := by
  simp only [HA, h.far_far]; tauto

theorem HA_far_left {x y : V} : h.HA (h.far x) y ↔ h.HA x y := by
  constructor
  · intro hh; exact (h.HA_far_right.1 (HA.symm h hh)).symm h
  · intro hh; exact HA.symm h (h.HA_far_right.2 (HA.symm h hh))

theorem HA_of_cl {x y z : V} (hc : h.Cl y z) (hh : h.HA x y) : h.HA x z := by
  rcases hc with rfl | rfl
  · exact hh
  · exact h.HA_far_right.2 hh

theorem HA_of_cl_left {x y z : V} (hc : h.Cl x z) (hh : h.HA x y) : h.HA z y := by
  rcases hc with rfl | rfl
  · exact hh
  · exact h.HA_far_left.2 hh

theorem cl_refl (x : V) : h.Cl x x := Or.inl rfl

theorem cl_symm {x y : V} (hc : h.Cl x y) : h.Cl y x := by
  rcases hc with rfl | rfl
  · exact Or.inl rfl
  · right; rw [h.far_far]

theorem cl_trans {x y z : V} (h1 : h.Cl x y) (h2 : h.Cl y z) : h.Cl x z := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · left; rw [h.far_far]

theorem not_HA_self (hm : h.m₁ = 0) (x : V) : ¬ h.HA x x := by
  have hno : ∀ v, ¬ G.Adj v (h.far v) := by
    intro v hv
    rw [Hyp.m₁, card_eq_zero, filter_eq_empty_iff] at hm
    exact hm (mem_univ v) hv
  rintro (hh | hh)
  · exact G.irrefl hh
  · exact hno x hh

theorem ne_of_HA (hm : h.m₁ = 0) {x y : V} (hh : h.HA x y) : ¬ h.Cl x y := by
  intro hc
  exact h.not_HA_self hm x (h.HA_of_cl (h.cl_symm hc) hh)

open Classical in
/-- The common neighbour of two vertices in different classes. -/
noncomputable def cnb (x y : V) : V :=
  if hc : h.Cl x y then x else (h.exists_common (fun e => hc (Or.inl e))
    (fun e => hc (Or.inr e))).choose

theorem cnb_spec {x y : V} (hc : ¬ h.Cl x y) : G.Adj x (h.cnb x y) ∧ G.Adj y (h.cnb x y) := by
  simp only [cnb, hc, ↓reduceDIte]
  exact (h.exists_common (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e))).choose_spec

theorem not_cl_far {x y : V} (hc : ¬ h.Cl x y) : ¬ h.Cl x (h.far y) := by
  rintro (e | e)
  · exact hc (Or.inr (by rw [← e, h.far_far]))
  · exact hc (Or.inl (by rw [← h.far_far y, e, h.far_far]))

theorem cnb_HA {x y : V} (hc : ¬ h.Cl x y) :
    h.HA x (h.cnb x y) ∧ h.HA y (h.cnb x y) ∧ h.HA x (h.cnb x (h.far y)) ∧
      h.HA y (h.cnb x (h.far y)) := by
  obtain ⟨a1, a2⟩ := h.cnb_spec hc
  obtain ⟨b1, b2⟩ := h.cnb_spec (h.not_cl_far hc)
  refine ⟨Or.inl a1, Or.inl a2, Or.inl b1, ?_⟩
  rw [← h.HA_far_left]; exact Or.inl b2

/-- The two common neighbours lie in different classes. -/
theorem cnb_ne {x y : V} (hc : ¬ h.Cl x y) :
    ¬ h.Cl (h.cnb x y) (h.cnb x (h.far y)) := by
  obtain ⟨a1, a2⟩ := h.cnb_spec hc
  obtain ⟨b1, b2⟩ := h.cnb_spec (h.not_cl_far hc)
  rintro (e | e)
  · rw [e] at b2
    exact h.far_no y _ ⟨a2, b2⟩
  · rw [e] at b1
    exact h.far_no _ x ⟨a1.symm, b1.symm⟩

/-- Every common neighbour in the quotient is one of the two. -/
theorem cl_cnb {x y z : V} (hc : ¬ h.Cl x y) (hx : h.HA x z) (hy : h.HA y z) :
    h.Cl (h.cnb x y) z ∨ h.Cl (h.cnb x (h.far y)) z := by
  obtain ⟨a1, a2⟩ := h.cnb_spec hc
  obtain ⟨b1, b2⟩ := h.cnb_spec (h.not_cl_far hc)
  have hxy : x ≠ y := fun e => hc (Or.inl e.symm)
  have hxfy : x ≠ h.far y := fun e => hc (Or.inr (by rw [e, h.far_far]))
  -- the lift of `z` adjacent to `x`
  obtain ⟨z', hz', hcz⟩ : ∃ z', G.Adj x z' ∧ h.Cl z' z := by
    rcases hx with hx | hx
    · exact ⟨z, hx, Or.inl rfl⟩
    · exact ⟨h.far z, hx, Or.inr (h.far_far z).symm⟩
  have hy' : h.HA y z' := h.HA_of_cl (h.cl_symm hcz) hy
  rcases hy' with hy' | hy'
  · left
    have := h.ucn x y _ _ hxy a1 a2 hz' hy'
    rw [this]; exact hcz
  · right
    have hy'' : G.Adj (h.far y) z' := h.adj_far_left.2 hy'
    have := h.ucn x (h.far y) _ _ hxfy b1 b2 hz' hy''
    rw [this]; exact hcz

end Hyp

end ParsonsSqSucc
