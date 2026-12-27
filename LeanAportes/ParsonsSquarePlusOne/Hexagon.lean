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

public import LeanAportes.ParsonsSquarePlusOne.Parity

@[expose] public section

/-! The triangle partner and the cross partner of a neighbour `u` of `x`; for `q = 5` the link of
`x` in the quotient is a hexagon, by counting the six neighbours of `x`. -/

open Finset SimpleGraph

namespace ParsonsSqSucc

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
variable (h : Hyp G q)
include h

theorem no_far_adj (hm : h.m₁ = 0) (v : V) : ¬ G.Adj v (h.far v) :=
  fun hv => h.not_HA_self hm v (Or.inr hv)

theorem ncl_of_adj (hm : h.m₁ = 0) {x u : V} (hxu : G.Adj x u) : ¬ h.Cl x u :=
  h.ne_of_HA hm (Or.inl hxu)

theorem ncl_nbrs {x a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) : ¬ h.Cl a b := by
  rintro (e | e)
  · exact hab e.symm
  · exact h.far_no a x ⟨ha.symm, e ▸ hb.symm⟩

theorem ncl_far_of_adj (hm : h.m₁ = 0) {x u : V} (hxu : G.Adj x u) : ¬ h.Cl (h.far x) u := by
  rintro (e | e)
  · exact h.no_far_adj hm x (e ▸ hxu)
  · rw [h.far_far] at e; exact G.irrefl (e ▸ hxu)

/-- Third vertex of the triangle on `x u`. -/
noncomputable def tt (x u : V) : V := h.cnb x u

/-- The cross partner of `u` in the link of `x`. -/
noncomputable def cc (x u : V) : V := h.far (h.cnb (h.far x) u)

variable (hm : h.m₁ = 0) {x : V}
include hm

theorem tt_adj {u : V} (hu : G.Adj x u) : G.Adj x (h.tt x u) ∧ G.Adj u (h.tt x u) :=
  h.cnb_spec (h.ncl_of_adj hm hu)

theorem tt_unique {u w : V} (hu : G.Adj x u) (h1 : G.Adj x w) (h2 : G.Adj u w) : w = h.tt x u :=
  h.ucn x u w _ (G.ne_of_adj hu) h1 h2 (h.tt_adj hm hu).1 (h.tt_adj hm hu).2

theorem tt_tt {u : V} (hu : G.Adj x u) : h.tt x (h.tt x u) = u :=
  (h.tt_unique hm (h.tt_adj hm hu).1 hu (h.tt_adj hm hu).2.symm).symm

theorem tt_ne {u : V} (hu : G.Adj x u) : h.tt x u ≠ u :=
  fun e => G.irrefl (e ▸ (h.tt_adj hm hu).2)

theorem cc_adj {u : V} (hu : G.Adj x u) : G.Adj x (h.cc x u) ∧ G.Adj u (h.far (h.cc x u)) := by
  obtain ⟨a1, a2⟩ := h.cnb_spec (h.ncl_far_of_adj hm hu)
  refine ⟨h.adj_far_left.1 a1, ?_⟩
  simp only [cc, h.far_far]; exact a2

theorem cc_unique {u w : V} (hu : G.Adj x u) (h1 : G.Adj x w) (h2 : G.Adj u (h.far w)) :
    w = h.cc x u := by
  obtain ⟨a1, a2⟩ := h.cnb_spec (h.ncl_far_of_adj hm hu)
  have hne : h.far x ≠ u := fun e => h.no_far_adj hm x (e ▸ hu)
  have := h.ucn (h.far x) u (h.far w) _ hne (h.adj_far h1) h2 a1 a2
  simp only [cc, ← this, h.far_far]

theorem cc_cc {u : V} (hu : G.Adj x u) : h.cc x (h.cc x u) = u := by
  obtain ⟨a1, a2⟩ := h.cc_adj hm hu
  have : G.Adj (h.cc x u) (h.far u) := by
    have := h.adj_far a2; rw [h.far_far] at this; exact this.symm
  exact (h.cc_unique hm a1 hu this).symm

theorem cc_ne {u : V} (hu : G.Adj x u) : h.cc x u ≠ u :=
  fun e => by
    have a2 := (h.cc_adj hm hu).2
    rw [e] at a2
    exact h.no_far_adj hm u a2

theorem cc_ne_tt {u : V} (hu : G.Adj x u) : h.cc x u ≠ h.tt x u := by
  intro e
  have a1 := (h.tt_adj hm hu).2
  have a2 := (h.cc_adj hm hu).2
  rw [e] at a2
  exact h.far_no (h.tt x u) u ⟨a1.symm, a2.symm⟩

theorem link {u w : V} (hu : G.Adj x u) (hw : G.Adj x w) (hh : h.HA u w) :
    w = h.tt x u ∨ w = h.cc x u := by
  rcases hh with hh | hh
  · exact Or.inl (h.tt_unique hm hu hw hh)
  · exact Or.inr (h.cc_unique hm hu hw hh)

theorem tt_inj {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (e : h.tt x a = h.tt x b) : a = b := by
  rw [← h.tt_tt hm ha, e, h.tt_tt hm hb]

theorem cc_inj {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (e : h.cc x a = h.cc x b) : a = b := by
  rw [← h.cc_cc hm ha, e, h.cc_cc hm hb]

end Hyp

end ParsonsSqSucc

open Finset SimpleGraph

namespace ParsonsSqSucc

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
variable (h : Hyp G q) (hm : h.m₁ = 0) {x : V}
include h hm

/-- The link of a vertex in the quotient is a hexagon: no alternating word of length four
fixes a vertex. -/
theorem no4 (hq : q = 5) {u : V} (hu : G.Adj x u) :
    h.cc x (h.tt x (h.cc x (h.tt x u))) ≠ u := by
  intro e4
  generalize hb : h.tt x u = b at e4
  generalize hc : h.cc x b = c at e4
  generalize hd : h.tt x c = d at e4
  have ab : G.Adj x b := hb ▸ (h.tt_adj hm hu).1
  have ac : G.Adj x c := hc ▸ (h.cc_adj hm ab).1
  have ad : G.Adj x d := hd ▸ (h.tt_adj hm ac).1
  have tb : h.tt x b = u := by rw [← hb]; exact h.tt_tt hm hu
  have td : h.tt x d = c := by rw [← hd]; exact h.tt_tt hm ac
  have ccc : h.cc x c = b := by rw [← hc]; exact h.cc_cc hm ab
  have cu : h.cc x u = d := by rw [← e4]; exact h.cc_cc hm ad
  have n_ub : u ≠ b := fun e => h.tt_ne hm hu (by rw [hb]; exact e.symm)
  have n_uc : u ≠ c := fun e => h.cc_ne_tt hm ab (by rw [hc, tb]; exact e.symm)
  have n_ud : u ≠ d := fun e => h.cc_ne hm hu (by rw [cu]; exact e.symm)
  have n_bc : b ≠ c := fun e => h.cc_ne hm ab (by rw [hc]; exact e.symm)
  have n_bd : b ≠ d := fun e => n_uc (by rw [← tb, e, td])
  have n_cd : c ≠ d := fun e => h.tt_ne hm ac (by rw [hd]; exact e.symm)
  set O : Finset V := {u, b, c, d} with hO
  have hOs : O ⊆ G.neighborFinset x := by
    intro o ho
    simp only [hO, mem_insert, mem_singleton] at ho
    rw [mem_neighborFinset]
    rcases ho with e | e | e | e <;> rw [e] <;> assumption
  have hOc : #O = 4 := by
    rw [hO, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [n_cd]
    · simp [n_bc, n_bd]
    · simp [n_ub, n_uc, n_ud]
  have hN : #(G.neighborFinset x) = 6 := by rw [card_neighborFinset_eq_degree, h.degree, hq]
  have tO : ∀ o ∈ O, h.tt x o ∈ O := by
    intro o ho
    simp only [hO, mem_insert, mem_singleton] at ho ⊢
    rcases ho with e | e | e | e <;> rw [e] <;> simp [hb, tb, hd, td]
  have cO : ∀ o ∈ O, h.cc x o ∈ O := by
    intro o ho
    simp only [hO, mem_insert, mem_singleton] at ho ⊢
    rcases ho with e | e | e | e <;> rw [e] <;> simp [cu, hc, ccc, e4]
  obtain ⟨y, hy⟩ : (G.neighborFinset x \ O).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hOs]; omega
  rw [mem_sdiff, mem_neighborFinset] at hy
  obtain ⟨hy1, hy2⟩ := hy
  have ty : h.tt x y ∈ G.neighborFinset x \ O := by
    rw [mem_sdiff, mem_neighborFinset]
    exact ⟨(h.tt_adj hm hy1).1, fun hh => hy2 (by rw [← h.tt_tt hm hy1]; exact tO _ hh)⟩
  have cy : h.cc x y ∈ G.neighborFinset x \ O := by
    rw [mem_sdiff, mem_neighborFinset]
    exact ⟨(h.cc_adj hm hy1).1, fun hh => hy2 (by rw [← h.cc_cc hm hy1]; exact cO _ hh)⟩
  have hsub : ({y, h.tt x y, h.cc x y} : Finset V) ⊆ G.neighborFinset x \ O := by
    intro o ho
    simp only [mem_insert, mem_singleton] at ho
    rcases ho with e | e | e <;> rw [e]
    · rw [mem_sdiff, mem_neighborFinset]; exact ⟨hy1, hy2⟩
    · exact ty
    · exact cy
  have h3 : #({y, h.tt x y, h.cc x y} : Finset V) = 3 :=
    card_eq_three.2 ⟨_, _, _, (h.tt_ne hm hy1).symm, (h.cc_ne hm hy1).symm,
      (h.cc_ne_tt hm hy1).symm, rfl⟩
  have := card_le_card hsub
  rw [h3, card_sdiff_of_subset hOs, hN, hOc] at this
  omega

end Hyp

end ParsonsSqSucc
