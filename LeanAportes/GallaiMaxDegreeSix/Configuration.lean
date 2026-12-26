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

public import LeanAportes.GallaiMaxDegreeSix.LiftDegrees

@[expose] public section

/-! # The configuration of Lemma 3.1 and Claim 1

`u` and `v` have degree 2 or 4, `P` is a shortest path from `u` to `v`, `Su` are the neighbors of `u` outside `P`
and `Tv` those of `v`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

structure Cfg (F : Finset (Sym2 V)) (u v : V) (P Su Tv : List V) : Prop where
  h : MinCE6 F
  hP : IsP P
  hd : P.head? = some u
  hl : P.getLast? = some v
  hPF : ∀ e ∈ pedges P, e ∈ F
  short : ∀ Q : List V, IsP Q → Q.head? = some u → Q.getLast? = some v → (∀ e ∈ pedges Q, e ∈ F) →
    P.length ≤ Q.length
  nSu : Su.Nodup
  nTv : Tv.Nodup
  eu : ∀ z, s(u, z) ∈ F ↔ s(u, z) ∈ pedges P ∨ z ∈ Su
  ev : ∀ z, s(v, z) ∈ F ↔ s(v, z) ∈ pedges P ∨ z ∈ Tv
  Su_out : ∀ z ∈ Su, z ∉ P
  Tv_out : ∀ z ∈ Tv, z ∉ P
  lu : Su.length = 1 ∨ Su.length = 3
  lv : Tv.length = 1 ∨ Tv.length = 3

lemma mem_pedges_wrap {P : List V} {u v a b : V} (hd : P.head? = some u) (hl : P.getLast? = some v)
    {e : Sym2 V} : e ∈ pedges (a :: (P ++ [b])) ↔ e = s(a, u) ∨ e ∈ pedges P ∨ e = s(v, b) := by
  have hd' : (P ++ [b]).head? = some u := by
    rcases P with _ | ⟨c, P⟩
    · simp at hd
    · simpa using hd
  rw [pedges_cons_head hd', List.mem_cons, mem_pedges_snoc hl]

lemma mem_cyc_wrap {P : List V} {u v a : V} (hd : P.head? = some u) (hl : P.getLast? = some v)
    {e : Sym2 V} : e ∈ cyc (a :: P) ↔ e = s(a, u) ∨ e ∈ pedges P ∨ e = s(v, a) := by
  rw [cyc_cons, List.cons_append, mem_pedges_wrap hd hl]

lemma eq_mk_of_mem {f : Sym2 V} {u : V} (h : u ∈ f) : ∃ z, f = s(u, z) := by
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp h
  exact ⟨z, hz⟩

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma huv (c : Cfg F u v P Su Tv) : u ≠ v := by
  intro e; subst e
  have hn := c.hP.1
  have hd := c.hd
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by rintro rfl; simp at hd)
  simp only [List.head?_cons, Option.some.injEq] at hd
  subst hd
  have : a ∈ l := by
    rcases l with _ | ⟨b, l⟩
    · have := c.hP.2; simp at this
    · have h' := c.hl
      rw [List.getLast?_cons_cons] at h'
      exact List.mem_of_getLast? h'
  exact (List.nodup_cons.mp hn).1 this

lemma u_mem (c : Cfg F u v P Su Tv) : u ∈ P := List.mem_of_head? c.hd
lemma v_mem (c : Cfg F u v P Su Tv) : v ∈ P := List.mem_of_getLast? c.hl

lemma edge_u (c : Cfg F u v P Su Tv) {f : Sym2 V} (hf : f ∈ F) (hu : u ∈ f) :
    f ∈ pedges P ∨ ∃ z ∈ Su, f = s(u, z) := by
  obtain ⟨z, rfl⟩ := eq_mk_of_mem hu
  rcases (c.eu z).mp hf with h' | h'
  exacts [Or.inl h', Or.inr ⟨z, h', rfl⟩]

lemma edge_v (c : Cfg F u v P Su Tv) {f : Sym2 V} (hf : f ∈ F) (hv : v ∈ f) :
    f ∈ pedges P ∨ ∃ z ∈ Tv, f = s(v, z) := by
  obtain ⟨z, rfl⟩ := eq_mk_of_mem hv
  rcases (c.ev z).mp hf with h' | h'
  exacts [Or.inl h', Or.inr ⟨z, h', rfl⟩]

lemma Su_F (c : Cfg F u v P Su Tv) {z : V} (hz : z ∈ Su) : s(u, z) ∈ F := (c.eu z).mpr (Or.inr hz)
lemma Tv_F (c : Cfg F u v P Su Tv) {z : V} (hz : z ∈ Tv) : s(v, z) ∈ F := (c.ev z).mpr (Or.inr hz)

lemma u_vs (c : Cfg F u v P Su Tv) : u ∈ vs F := by
  obtain ⟨e, he⟩ : ∃ e, e ∈ pedges P := by
    have hd := c.hd
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by rintro rfl; simp at hd)
    obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by rintro rfl; have := c.hP.2; simp at this)
    exact ⟨s(a, b), by simp [pedges]⟩
  have hd := c.hd
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by rintro rfl; simp at hd)
  simp only [List.head?_cons, Option.some.injEq] at hd
  subst hd
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by rintro rfl; have := c.hP.2; simp at this)
  exact mem_vs.mpr ⟨s(a, b), c.hPF _ (by simp [pedges]), Sym2.mem_mk_left _ _⟩

lemma swap (c : Cfg F u v P Su Tv) : Cfg F v u P.reverse Tv Su where
  h := c.h
  hP := c.hP.reverse
  hd := by rw [List.head?_reverse]; exact c.hl
  hl := by rw [List.getLast?_reverse]; exact c.hd
  hPF := fun e he => c.hPF e (by rw [pedges_reverse] at he; exact List.mem_reverse.mp he)
  short := fun Q hQ hd hl hQF => by
    have := c.short Q.reverse hQ.reverse (by rw [List.head?_reverse]; exact hl)
      (by rw [List.getLast?_reverse]; exact hd)
      (fun e he => hQF e (by rw [pedges_reverse] at he; exact List.mem_reverse.mp he))
    simpa using this
  nSu := c.nTv
  nTv := c.nSu
  eu := fun z => by rw [pedges_reverse, List.mem_reverse]; exact c.ev z
  ev := fun z => by rw [pedges_reverse, List.mem_reverse]; exact c.eu z
  Su_out := fun z hz => by rw [List.mem_reverse]; exact c.Tv_out z hz
  Tv_out := fun z hz => by rw [List.mem_reverse]; exact c.Su_out z hz
  lu := c.lv
  lv := c.lu

lemma v_vs (c : Cfg F u v P Su Tv) : v ∈ vs F := c.swap.u_vs

/-- A common neighbor of `u` and `v` outside `P` shortens `P` to two edges. -/
lemma meet (c : Cfg F u v P Su Tv) {z : V} (hzS : z ∈ Su) (hzT : z ∈ Tv) : P.length ≤ 3 := by
  have hzP := c.Su_out z hzS
  have := c.short [u, z, v] ⟨by
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨fun h' => by rcases h' with h' | h' <;> [exact hzP (h' ▸ c.u_mem); exact c.huv h'],
        fun h' => hzP (h' ▸ c.v_mem)⟩, by simp⟩ rfl rfl (fun e he => by
      simp only [pedges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact c.Su_F hzS
      · rw [Sym2.eq_swap]; exact c.Tv_F hzT)
  simpa using this

/-- El elemento `a u P v b`. -/
lemma okT_path (c : Cfg F u v P Su Tv) {a b : V} (ha : a ∈ Su) (hb : b ∈ Tv) (hab : a ≠ b) :
    OkT false (a :: (P ++ [b])) := by
  refine ⟨?_, by simp⟩
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨by simp [c.Su_out a ha, hab], c.hP.1, List.nodup_singleton _, fun x hx y hy => ?_⟩
  simp at hy; subst hy; rintro rfl; exact c.Tv_out x hb hx

lemma edT_path (c : Cfg F u v P Su Tv) {a b : V} (ha : a ∈ Su) (hb : b ∈ Tv) :
    ∀ f ∈ Ed false (a :: (P ++ [b])), f ∈ F := by
  intro f hf
  rw [Ed_false, mem_pedges_wrap c.hd c.hl] at hf
  rcases hf with rfl | hf | rfl
  · rw [Sym2.eq_swap]; exact c.Su_F ha
  · exact c.hPF f hf
  · exact c.Tv_F hb

lemma okT_cyc (c : Cfg F u v P Su Tv) {a : V} (ha : a ∈ Su) (hb : a ∈ Tv) : OkT true (a :: P) := by
  refine ⟨List.nodup_cons.mpr ⟨c.Su_out a ha, c.hP.1⟩, by simp; have := c.hP.2; omega, ?_⟩
  have := c.meet ha hb; simp; omega

lemma edT_cyc (c : Cfg F u v P Su Tv) {a : V} (ha : a ∈ Su) (hb : a ∈ Tv) :
    ∀ f ∈ Ed true (a :: P), f ∈ F := by
  intro f hf
  rw [Ed_true, mem_cyc_wrap c.hd c.hl] at hf
  rcases hf with rfl | hf | rfl
  · rw [Sym2.eq_swap]; exact c.Su_F ha
  · exact c.hPF f hf
  · exact c.Tv_F hb

/-- Claim 1: `u` and `v` do not both have degree 2. -/
theorem claim1 (c : Cfg F u v P Su Tv) (hS : Su.length = 1) (hT : Tv.length = 1) : False := by
  obtain ⟨u1, rfl⟩ : ∃ u1, Su = [u1] := List.length_eq_one_iff.mp hS
  obtain ⟨v1, rfl⟩ : ∃ v1, Tv = [v1] := List.length_eq_one_iff.mp hT
  have hu1 : u1 ∈ [u1] := List.mem_singleton_self _
  have hv1 : v1 ∈ [v1] := List.mem_singleton_self _
  by_cases h11 : u1 = v1
  · subst h11
    refine c.h.close0 (c.okT_cyc hu1 hv1) (c.edT_cyc hu1 hv1) c.huv c.u_vs c.v_vs (fun f hf hu => ?_)
      (fun f hf hv => ?_)
    · rw [Ed_true, mem_cyc_wrap c.hd c.hl]
      rcases c.edge_u hf hu with h' | ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inl h')
      · simp at hz; subst hz; exact Or.inl (Sym2.eq_swap)
    · rw [Ed_true, mem_cyc_wrap c.hd c.hl]
      rcases c.edge_v hf hv with h' | ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inl h')
      · simp at hz; subst hz; exact Or.inr (Or.inr rfl)
  · refine c.h.close0 (c.okT_path hu1 hv1 h11) (c.edT_path hu1 hv1) c.huv c.u_vs c.v_vs (fun f hf hu => ?_)
      (fun f hf hv => ?_)
    · rw [Ed_false, mem_pedges_wrap c.hd c.hl]
      rcases c.edge_u hf hu with h' | ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inl h')
      · simp at hz; subst hz; exact Or.inl (Sym2.eq_swap)
    · rw [Ed_false, mem_pedges_wrap c.hd c.hl]
      rcases c.edge_v hf hv with h' | ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inl h')
      · simp at hz; subst hz; exact Or.inr (Or.inr rfl)

end Cfg

end LeanAportes.GallaiTwoDegenerate
