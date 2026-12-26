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

public import LeanAportes.GallaiMaxDegreeSix.LemmaA

@[expose] public section

/-! # Lemma A: two non-adjacent common neighbors, one of degree at most 3 in `G1` -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Membership of edges in short explicit paths. -/
macro "pe" : tactic => `(tactic| (simp only [pedges, List.cons_append, List.nil_append, List.singleton_append,
  List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Sym2.eq_iff] <;> aesop))

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

theorem lemA (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {a b : V}
    (haS : a ∈ Su) (haT : a ∈ Tv) (hbS : b ∈ Su) (hbT : b ∈ Tv) (hab : a ≠ b) (hn : s(a, b) ∉ F)
    (ha3 : deg (G1 F u v P) a ≤ 3) : False := by
  obtain ⟨s3, hs3, hs3a, hs3b, hSu⟩ := third3 hS3 c.nSu haS hbS hab
  obtain ⟨t3, ht3, ht3a, ht3b, hTv⟩ := third3 hT3 c.nTv haT hbT hab
  have huv := c.huv
  have hau := c.su_ne_u haS; have hav := c.su_ne_v haS
  have hbu := c.su_ne_u hbS; have hbv := c.su_ne_v hbS
  have hs3u := c.su_ne_u hs3; have hs3v := c.su_ne_v hs3
  have ht3u := c.tv_ne_u ht3; have ht3v := c.tv_ne_v ht3
  have haP := c.Su_out a haS; have hbP := c.Su_out b hbS
  have hs3P := c.Su_out s3 hs3; have ht3P := c.Tv_out t3 ht3
  obtain ⟨P', hP'⟩ := c.P_cons
  have hPl := c.hP.2
  have hat3 : s(a, t3) ∈ F := by
    by_contra h
    exact c.claim3 hS3 hT3 haS hbS hab haT ht3 (Ne.symm ht3a) hn h (ne_of_right (Ne.symm hab) (Ne.symm ht3b))
      (Or.inl (by simp only [d2, eq_self_iff_true, true_or, if_true]; omega))
      (Or.inl (by simp only [d2, eq_self_iff_true, true_or, if_true]; omega))
  have has3 : s(a, s3) ∈ F := by
    by_contra h
    exact c.claim3 hS3 hT3 haS hs3 (Ne.symm hs3a) haT hbT hab h hn (ne_of_right hs3a hs3b)
      (Or.inl (by simp only [d2, eq_self_iff_true, true_or, if_true]; omega))
      (Or.inl (by simp only [d2, eq_self_iff_true, true_or, if_true]; omega))
  by_cases hst : s3 = t3
  · subst hst
    have hbs3 : s(b, s3) ∈ F := by
      by_contra h
      exact c.claim3 hS3 hT3 haS hbS hab hbT ht3 (Ne.symm ht3b) hn h (ne_of_left hab (Ne.symm hs3a))
        (Or.inl (by unfold d2; rw [if_pos (Or.inl rfl), if_neg (by rintro (h | h); exacts [hab h, hs3a h.symm])]; omega))
        (Or.inr (by unfold d2; rw [if_neg (by rintro (h | h); exacts [hs3a h, hs3b h]), if_pos (Or.inr rfl)]
                    have := c.deg_G1_both hs3 ht3; omega))
    have mT := fun e => mem_pedges_APC (e := e) c.swap.hd c.swap.hl [a] [s3, b]
    refine c.swap.liftAPC [a] [s3, b]
      (isP_APC c.swap.hP (List.nodup_singleton _) (by simp [hs3b]) (by simp [haP]) (by simp [hs3P, hbP])
        (by simp [Ne.symm hs3a, hab]))
      (fun e he => by simp [pedges] at he; rw [he, Sym2.eq_swap]; exact c.Tv_F haT)
      (fun e he => by
        simp only [pedges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact c.Su_F hs3
        · rw [Sym2.eq_swap]; exact hbs3)
      (x1 := b) (y1 := s3) (x2 := a) (y2 := b) hbT ht3 haS hbS (Ne.symm ht3b) hab
      (by pe) (by pe) (by pe) (by pe)
      (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun _ => (mT _).mpr (Or.inr (Or.inr (by pe)))) (fun h => absurd h hn) (fun e => hn (e ▸ hbs3))
      (Or.inl hbs3)
      (Or.inr (Or.inl (deg_sdiff_lt6 c.h.ok.2.1 (f := s(a, v)) (by rw [Sym2.eq_swap]; exact c.Tv_F haT)
        (List.mem_toFinset.mpr ((mT _).mpr (Or.inl (by pe)))) (Sym2.mem_mk_left _ _))))
      (fun _ _ _ _ hlen _ _ hcv => ?_)
    have := hcv hn a (by simp) [] P'.reverse [s3, b] (Or.inl (by rw [hP']; simp))
    rw [hP'] at hlen hPl
    simp at hlen hPl this
    omega
  · have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [t3, a, s3] [b]
    refine c.liftAPC [t3, a, s3] [b]
      (isP_APC c.hP (by simp [ht3a, Ne.symm hst, hs3a, Ne.symm hs3a]) (List.nodup_singleton _)
        (by simp [ht3P, haP, hs3P]) (by simp [hbP]) (by simp [ht3b, hab, hs3b]))
      (fun e he => by
        simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · rw [Sym2.eq_swap]; exact hat3
        · exact has3
        · rw [Sym2.eq_swap]; exact c.Su_F hs3)
      (fun e he => by simp [pedges] at he; rw [he]; exact c.Tv_F hbT)
      (x1 := a) (y1 := b) (x2 := a) (y2 := t3) haS hbS haT ht3 hab (Ne.symm ht3a)
      (by pe) (by pe) (by pe) (by pe)
      (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun h => absurd h hn) (fun _ => (mT _).mpr (Or.inl (by pe))) (fun e => hn (e ▸ hat3))
      (Or.inr (Or.inl (deg_sdiff_lt6 c.h.ok.2.1 (f := s(a, t3)) hat3
        (List.mem_toFinset.mpr ((mT _).mpr (Or.inl (by pe)))) (Sym2.mem_mk_left _ _))))
      (Or.inl hat3) (fun _ _ _ _ _ _ hcu _ => ?_)
    have := hcu hn t3 (by simp) [] [a, s3] (P' ++ [b]) (Or.inl (by rw [hP']; simp))
    simp at this

end Cfg

end LeanAportes.GallaiTwoDegenerate
