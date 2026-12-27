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

public import LeanAportes.ParsonsSquarePlusOne.Hexagon

@[expose] public section

/-! The case `q = 5`: two induced quadrangles of the quotient through one class, built from opposite
vertices of its hexagon, share only that class; their antisymmetric vectors have dot product `2`,
which is not divisible by `4`. -/

open Finset SimpleGraph

namespace ParsonsSqSucc

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
variable (h : Hyp G q)
include h

/-- The antisymmetric vector of a vertex. -/
noncomputable def dv (s : V) (v : V) : ℤ := (if v = s then 1 else 0) - (if v = h.far s then 1 else 0)

theorem dv_anti (s v : V) : h.dv s (h.far v) = - h.dv s v := by
  have e1 : (h.far v = s) ↔ (v = h.far s) := ⟨fun e => by rw [← e, h.far_far],
    fun e => by rw [e, h.far_far]⟩
  have e2 : (h.far v = h.far s) ↔ (v = s) := h.far_inj
  simp only [dv, e1, e2]; ring

theorem act_dv (s v : V) : act G (h.dv s) v = ia G v s - ia G v (h.far s) := by
  simp only [act, dv, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true]

theorem sum_dv_mul (s : V) (g : V → ℤ) : ∑ v, h.dv s v * g v = g s - g (h.far s) := by
  simp only [dv, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true]

theorem dv_dot_self (s : V) : ∑ v, h.dv s v * h.dv s v = 2 := by
  rw [h.sum_dv_mul]
  have := h.far_ne s
  simp [dv, this, this.symm]

theorem dv_dot {s t : V} (hst : ¬ h.Cl s t) : ∑ v, h.dv s v * h.dv t v = 0 := by
  rw [h.sum_dv_mul]
  simp only [Cl, not_or] at hst
  obtain ⟨e1, e2⟩ := hst
  have e3 : s ≠ h.far t := fun e => e2 (by rw [e, h.far_far])
  have e4 : h.far s ≠ h.far t := fun e => e1 (h.far_inj.1 e).symm
  simp [dv, Ne.symm e1, Ne.symm e2, e3, e4]

theorem act_sum4 (a b c d : V) (v : V) :
    act G (fun v => h.dv a v + h.dv b v + h.dv c v + h.dv d v) v =
      (h.hi v a + h.hi v b + h.hi v c + h.hi v d)
        - 2 * (ia G v (h.far a) + ia G v (h.far b) + ia G v (h.far c) + ia G v (h.far d)) := by
  have : act G (fun v => h.dv a v + h.dv b v + h.dv c v + h.dv d v) v =
      act G (h.dv a) v + act G (h.dv b) v + act G (h.dv c) v + act G (h.dv d) v := by
    simp only [act, mul_add, sum_add_distrib]
  rw [this, h.act_dv, h.act_dv, h.act_dv, h.act_dv, h.hi_eq, h.hi_eq, h.hi_eq, h.hi_eq]; ring

/-- **The case `q = 5`.** -/
theorem false_of_five (hq : q = 5) (hm : h.m₁ = 0) : False := by
  have hcard : 0 < Fintype.card V := by rw [h.card]; positivity
  obtain ⟨x⟩ := Fintype.card_pos_iff.1 hcard
  obtain ⟨u, hu⟩ : (G.neighborFinset x).Nonempty := by
    rw [← card_pos, card_neighborFinset_eq_degree, h.degree]; omega
  rw [mem_neighborFinset] at hu
  set t1 := h.tt x u with ht1
  set c1 := h.cc x u with hc1
  set ct := h.cc x t1 with hct
  set tct := h.tt x ct with htct
  have a_t1 : G.Adj x t1 := (h.tt_adj hm hu).1
  have a_c1 : G.Adj x c1 := (h.cc_adj hm hu).1
  have a_ct : G.Adj x ct := (h.cc_adj hm a_t1).1
  have a_tct : G.Adj x tct := (h.tt_adj hm a_ct).1
  have tt1 : h.tt x t1 = u := h.tt_tt hm hu
  have cc1 : h.cc x c1 = u := h.cc_cc hm hu
  have ttct : h.tt x tct = ct := h.tt_tt hm a_ct
  have ccct : h.cc x ct = t1 := h.cc_cc hm a_t1
  have i3 : t1 ≠ ct := fun e => h.cc_ne hm a_t1 e.symm
  have i7 : tct ≠ u := fun e => i3 (h.tt_inj hm a_t1 a_ct (by rw [tt1]; exact e.symm))
  have i1 : tct ≠ t1 := fun e => h.cc_ne_tt hm a_t1 (by
    rw [tt1]; exact h.tt_inj hm a_ct hu e)
  have i2 : tct ≠ c1 := fun e => h.no4 hm hq hu (by
    show h.cc x tct = u; rw [e, cc1])
  have i4 : t1 ≠ h.cc x tct := fun e => h.tt_ne hm a_ct (by
    have := congrArg (h.cc x) e; rw [h.cc_cc hm a_tct] at this; exact this.symm)
  have i5 : c1 ≠ ct := fun e => (h.tt_ne hm hu) (h.cc_inj hm hu a_t1 e).symm
  have i6 : c1 ≠ h.cc x tct := fun e => i7 (h.cc_inj hm hu a_tct e).symm
  have i8 : c1 ≠ t1 := h.cc_ne_tt hm hu
  have i9 : tct ≠ h.tt x c1 := fun e => i5 (h.tt_inj hm a_ct a_c1 e).symm
  have i10 : t1 ≠ h.tt x c1 := fun e => h.cc_ne hm hu (h.tt_inj hm hu a_c1 e).symm
  have i11 : t1 ≠ u := h.tt_ne hm hu
  have i12 : u ≠ ct := fun e => h.cc_ne_tt hm a_t1 (by rw [tt1]; exact e.symm)
  have i13 : u ≠ c1 := fun e => h.cc_ne hm hu e.symm
  have i14 : tct ≠ ct := h.tt_ne hm a_ct
  -- the two induced quadrangles
  have nA : ¬ h.Cl u tct := h.ncl_nbrs hu a_tct i7.symm
  have nB : ¬ h.Cl ct c1 := h.ncl_nbrs a_ct a_c1 i5.symm
  set y0 := h.cnb u (h.far tct) with hy0
  set y1 := h.cnb ct (h.far c1) with hy1
  obtain ⟨b1, b2⟩ := h.cnb_spec (h.not_cl_far nA)
  obtain ⟨d1, d2⟩ := h.cnb_spec (h.not_cl_far nB)
  rw [← hy0] at b1 b2
  rw [← hy1] at d1 d2
  have HAuy : h.HA u y0 := Or.inl b1
  have HAty : h.HA tct y0 := Or.inr (h.adj_far_left.1 b2)
  have HAcy : h.HA ct y1 := Or.inl d1
  have HAc1y : h.HA c1 y1 := Or.inr (h.adj_far_left.1 d2)
  have nHAut : ¬ h.HA u tct := fun hh => by
    rcases h.link hm hu a_tct hh with e | e
    · exact i1 e
    · exact i2 e
  have nHAcc : ¬ h.HA ct c1 := fun hh => by
    rcases h.link hm a_ct a_c1 hh with e | e
    · exact i2 (by rw [e, htct])
    · exact i8 (by rw [e, ccct])
  have far_nbr : ∀ {y : V}, h.HA x y → ∃ w, G.Adj x w ∧ h.Cl y w := by
    intro y hh
    rcases hh with hh | hh
    · exact ⟨y, hh, Or.inl rfl⟩
    · exact ⟨h.far y, hh, Or.inr rfl⟩
  have nHAx0 : ¬ h.HA x y0 := fun hh => by
    obtain ⟨w, hw, hcw⟩ := far_nbr hh
    have l1 := h.link hm hu hw (h.HA_of_cl hcw HAuy)
    have l2 := h.link hm a_tct hw (h.HA_of_cl hcw HAty)
    rw [ttct] at l2
    rcases l1 with e | e <;> rcases l2 with e' | e'
    · exact i3 (e.symm.trans e')
    · exact i4 (e.symm.trans e')
    · exact i5 (e.symm.trans e')
    · exact i6 (e.symm.trans e')
  have nHAx1 : ¬ h.HA x y1 := fun hh => by
    obtain ⟨w, hw, hcw⟩ := far_nbr hh
    have l1 := h.link hm a_ct hw (h.HA_of_cl hcw HAcy)
    have l2 := h.link hm a_c1 hw (h.HA_of_cl hcw HAc1y)
    rw [ccct] at l1
    rw [cc1] at l2
    rcases l1 with e | e <;> rcases l2 with e' | e'
    · exact i9 (e.symm.trans e')
    · exact i7 (e.symm.trans e')
    · exact i10 (e.symm.trans e')
    · exact i11 (e.symm.trans e')
  have nclx0 : ¬ h.Cl x y0 := by
    rintro (e | e)
    · rw [e] at b2; exact h.far_no tct x ⟨a_tct.symm, b2⟩
    · rw [e] at b1; exact h.far_no x u ⟨hu, b1.symm⟩
  have nclx1 : ¬ h.Cl x y1 := by
    rintro (e | e)
    · rw [e] at d2; exact h.far_no c1 x ⟨a_c1.symm, d2⟩
    · rw [e] at d1; exact h.far_no x ct ⟨a_ct, d1.symm⟩
  have evA := h.even_count hq hm (Or.inl hu) HAuy HAty.symm (Or.inl a_tct.symm) nHAx0 nHAut
    nclx0 nA
  have evB := h.even_count hq hm (Or.inl a_ct) HAcy HAc1y.symm (Or.inl a_c1.symm) nHAx1 nHAcc
    nclx1 nB
  have n00 : ¬ h.Cl y0 y1 := by
    intro c
    have k1 := h.cl_cnb nclx0 (Or.inl hu) HAuy.symm
    have k2 := h.cl_cnb nclx0 (Or.inl a_tct) HAty.symm
    have k3 := h.cl_cnb nclx0 (Or.inl a_ct) (h.HA_of_cl (h.cl_symm c) HAcy).symm
    have n12 := nA
    have n13 := h.ncl_nbrs hu a_ct i12
    have n23 := h.ncl_nbrs a_tct a_ct i14
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases k3 with k3 | k3
    all_goals first
      | exact n12 (h.cl_trans (h.cl_symm k1) k2)
      | exact n13 (h.cl_trans (h.cl_symm k1) k3)
      | exact n23 (h.cl_trans (h.cl_symm k2) k3)
  have hdvd := h.four_dvd hq (z := fun v => h.dv x v + h.dv u v + h.dv y0 v + h.dv tct v)
    (w := fun v => h.dv x v + h.dv ct v + h.dv y1 v + h.dv c1 v)
    (fun v => by simp only [h.dv_anti]; ring) (fun v => by simp only [h.dv_anti]; ring)
    (fun v => by rw [h.act_sum4]; exact (evA v).sub (even_two_mul _))
    (fun v => by rw [h.act_sum4]; exact (evB v).sub (even_two_mul _))
  have hsum : ∑ v, (h.dv x v + h.dv u v + h.dv y0 v + h.dv tct v) *
      (h.dv x v + h.dv ct v + h.dv y1 v + h.dv c1 v) = 2 := by
    simp only [add_mul, mul_add, sum_add_distrib, h.dv_dot_self,
      h.dv_dot (h.ncl_of_adj hm a_ct), h.dv_dot nclx1, h.dv_dot (h.ncl_of_adj hm a_c1),
      h.dv_dot (h.ne_of_HA hm (Or.inl hu.symm)), h.dv_dot (h.ncl_nbrs hu a_ct i12),
      h.dv_dot (fun c => nHAx1 (h.HA_of_cl c (Or.inl hu))), h.dv_dot (h.ncl_nbrs hu a_c1 i13),
      h.dv_dot (fun c => nclx0 (h.cl_symm c)),
      h.dv_dot (fun c => nHAx0 (h.HA_of_cl (h.cl_symm c) (Or.inl a_ct))), h.dv_dot n00,
      h.dv_dot (fun c => nHAx0 (h.HA_of_cl (h.cl_symm c) (Or.inl a_c1))),
      h.dv_dot (h.ne_of_HA hm (Or.inl a_tct.symm)), h.dv_dot (h.ncl_nbrs a_tct a_ct i14),
      h.dv_dot (fun c => nHAx1 (h.HA_of_cl c (Or.inl a_tct))),
      h.dv_dot (h.ncl_nbrs a_tct a_c1 i2)]
    norm_num
  rw [hsum] at hdvd
  norm_num at hdvd

/-- **No graph satisfies the standing hypotheses.** -/
theorem false : False := by
  obtain ⟨hq, hm⟩ := h.q_eq_five
  exact h.false_of_five hq hm

end Hyp

end ParsonsSqSucc
