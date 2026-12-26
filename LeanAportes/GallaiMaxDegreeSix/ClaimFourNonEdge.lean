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

public import LeanAportes.GallaiMaxDegreeSix.LemmaACommon

@[expose] public section

/-! # Claim 4 of Chu, Fan and Liu: the cases where `v1 v2` is not an edge -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma apc_F (c : Cfg F u v P Su Tv) {A C : List V} (hAF : ∀ e ∈ pedges (A ++ [u]), e ∈ F)
    (hCF : ∀ e ∈ pedges (v :: C), e ∈ F) : ∀ e ∈ pedges (A ++ (P ++ C)), e ∈ F := fun e he => by
  rcases (mem_pedges_APC c.hd c.hl A C).mp he with h | h | h
  exacts [hAF e h, c.hPF e h, hCF e h]

lemma apc_len (c : Cfg F u v P Su Tv) (A C : List V) : 2 ≤ (A ++ (P ++ C)).length := by
  have := c.hP.2; simp; omega

/-- A vertex outside `P` loses degree when `T` is removed if it is in `T` or already had degree at most 5. -/
lemma deg_lt6_gen (c : Cfg F u v P Su Tv) {T : List V} (hT2 : 2 ≤ T.length) (hTF : ∀ e ∈ pedges T, e ∈ F)
    {z : V} (hzP : z ∉ P)
    (h : z ∈ T ∨ deg (G1 F u v P) z + (if z ∈ Su then 1 else 0) + (if z ∈ Tv then 1 else 0) ≤ 5) :
    deg (F \ (pedges T).toFinset) z < 6 := by
  rcases h with h | h
  · obtain ⟨e, he, hze⟩ := exists_edge_of_mem hT2 h
    exact deg_sdiff_lt6 c.h.ok.2.1 (hTF e he) (List.mem_toFinset.mpr he) hze
  · have := c.deg_G1 hzP
    have := deg_mono (Finset.sdiff_subset (s := F) (t := (pedges T).toFinset)) z
    omega

/-- Case I.a: `v1 = u3` is a common neighbor, `v2 = u1`. -/
theorem c4Ia (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {u1 u2 v1 v3 : V}
    (hu1 : u1 ∈ Su) (hu2 : u2 ∈ Su) (hv1S : v1 ∈ Su) (hu12 : u1 ≠ u2) (hv1u1 : v1 ≠ u1) (hv1u2 : v1 ≠ u2)
    (hu1T : u1 ∈ Tv) (hv1 : v1 ∈ Tv) (hv3 : v3 ∈ Tv) (hv31 : v3 ≠ v1) (hv3u1 : v3 ≠ u1)
    (hTv : ∀ t ∈ Tv, t = v1 ∨ t = u1 ∨ t = v3) (hSu : ∀ t ∈ Su, t = u1 ∨ t = u2 ∨ t = v1)
    (hu : s(u1, u2) ∉ F) (hn : s(v1, u1) ∉ F) (h1 : deg (G1 F u v P) u1 = 4) (h2 : deg (G1 F u v P) u2 = 5)
    (hu2T : u2 ∉ Tv) (hv1d : deg (G1 F u v P) v1 ≤ 4) : False := by
  have huv := c.huv
  have hu1u := c.su_ne_u hu1; have hu1v := c.su_ne_v hu1
  have hu2u := c.su_ne_u hu2; have hu2v := c.su_ne_v hu2
  have hv1u := c.su_ne_u hv1S; have hv1v := c.su_ne_v hv1S
  have hv3u := c.tv_ne_u hv3; have hv3v := c.tv_ne_v hv3
  have hu1P := c.Su_out u1 hu1; have hu2P := c.Su_out u2 hu2
  have hv1P := c.Su_out v1 hv1S; have hv3P := c.Tv_out v3 hv3
  have hv3u2 : v3 ≠ u2 := fun e => hu2T (e ▸ hv3)
  obtain ⟨P', hP'⟩ := c.P_cons
  have hPl := c.hP.2
  have hn' : s(u1, v1) ∉ F := by rw [Sym2.eq_swap]; exact hn
  by_cases h3 : deg (G1 F u v P) v1 ≤ 3
  · exact c.lemA hS3 hT3 hv1S hv1 hu1 hu1T hv1u1 hn h3
  have hv1d4 : deg (G1 F u v P) v1 = 4 := by omega
  have hv3d : deg (G1 F u v P) v3 ≤ 4 := by
    by_contra hc
    have := c.deg_G1_leT hv3
    refine c.claim4a hS3 hT3 hu1 hv1S hu2 (Ne.symm hv1u1) (Ne.symm hu12) (Ne.symm hv1u2)
      (fun t ht => by rcases hSu t ht with h | h | h <;> simp [h]) hn' (by omega) (fun a ha => ?_)
    rcases hTv a ha with rfl | rfl | rfl
    · rw [if_pos (Or.inr rfl)]; omega
    · rw [if_pos (Or.inl rfl)]; omega
    · rw [if_neg (by rintro (h | h); exacts [hv3u1 h, hv31 h])]; omega
  have hu1v3 : s(u1, v3) ∈ F := by
    by_contra h
    exact c.claim3 hS3 hT3 hu1 hv1S (Ne.symm hv1u1) hu1T hv3 (Ne.symm hv3u1) hn' h
      (ne_of_right hv1u1 (Ne.symm hv31))
      (Or.inr (by unfold d2; rw [if_pos (Or.inr rfl), if_neg (by rintro (h | h); exacts [hv1u1 h, hv31.symm h])]
                  omega))
      (Or.inr (by unfold d2; rw [if_neg (by rintro (h | h); exacts [hv3u1 h, hv31 h]), if_pos (Or.inr rfl)]
                  omega))
  have hv1v3 : s(v1, v3) ∈ F := by
    by_contra h
    exact c.claim3 hS3 hT3 hu1 hv1S (Ne.symm hv1u1) hv1 hv3 (Ne.symm hv31) hn' h
      (ne_of_left (Ne.symm hv1u1) (Ne.symm hv3u1))
      (Or.inl (by unfold d2; rw [if_pos (Or.inl rfl), if_neg (by rintro (h | h); exacts [hv1u1.symm h, hv3u1.symm h])]
                  omega))
      (Or.inr (by unfold d2; rw [if_neg (by rintro (h | h); exacts [hv3u1 h, hv31 h]), if_pos (Or.inr rfl)]
                  omega))
  have hAF : ∀ e ∈ pedges ([v1] ++ [u]), e ∈ F := fun e he => by
    simp [pedges] at he; rw [he, Sym2.eq_swap]; exact c.Su_F hv1S
  have hCF : ∀ e ∈ pedges (v :: [v3, u1]), e ∈ F := fun e he => by
    simp only [pedges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact c.Tv_F hv3
    · rw [Sym2.eq_swap]; exact hu1v3
  have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [v1] [v3, u1]
  refine c.liftAPC [v1] [v3, u1]
    (isP_APC c.hP (List.nodup_singleton _) (by simp [hv3u1]) (by simp [hv1P]) (by simp [hv3P, hu1P])
      (by simp [Ne.symm hv31, hv1u1])) hAF hCF
    (x1 := u1) (y1 := u2) (x2 := v1) (y2 := u1) hu1 hu2 hv1 hu1T hu12 hv1u1
    (by pe) (by pe) (by pe) (by pe)
    (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
    (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
    (fun h => absurd h hu) (fun h => absurd h hn) (ne_of_right (Ne.symm hv1u2) (Ne.symm hu12))
    (Or.inr (Or.inl (c.deg_lt6_gen (c.apc_len _ _) (c.apc_F hAF hCF) hu1P (Or.inl (by simp)))))
    (Or.inr (Or.inl (c.deg_lt6_gen (c.apc_len _ _) (c.apc_F hAF hCF) hv1P (Or.inl (by simp)))))
    (fun _ _ _ _ hlen _ hcu _ => ?_)
  have := hcu hu u1 (by simp) [v1] (P' ++ [v3]) [] (Or.inr (by rw [hP']; simp))
  rw [hP'] at hPl
  simp only [List.length_append, List.length_singleton, List.length_cons] at this hPl
  omega

/-- Case I.b: `v1` is not a neighbor of `u`, `v2 = u1`. -/
theorem c4Ib (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {u1 u2 u3 v1 v3 : V}
    (hu1 : u1 ∈ Su) (hu2 : u2 ∈ Su) (hu3 : u3 ∈ Su) (hu12 : u1 ≠ u2) (hu31 : u3 ≠ u1) (hu32 : u3 ≠ u2)
    (hSu : ∀ t ∈ Su, t = u1 ∨ t = u2 ∨ t = u3) (hv1 : v1 ∈ Tv) (hv1S : v1 ∉ Su) (hu1T : u1 ∈ Tv)
    (hv3 : v3 ∈ Tv) (hv31 : v3 ≠ v1) (hv3u1 : v3 ≠ u1) (hTv : ∀ t ∈ Tv, t = v1 ∨ t = u1 ∨ t = v3)
    (hu : s(u1, u2) ∉ F) (hn : s(v1, u1) ∉ F) (h1 : deg (G1 F u v P) u1 = 4) (h2 : deg (G1 F u v P) u2 = 5)
    (hu2T : u2 ∉ Tv) (hv1d : deg (G1 F u v P) v1 ≤ 4) : False := by
  have huv := c.huv
  have hu1u := c.su_ne_u hu1; have hu1v := c.su_ne_v hu1
  have hu2u := c.su_ne_u hu2; have hu2v := c.su_ne_v hu2
  have hu3u := c.su_ne_u hu3; have hu3v := c.su_ne_v hu3
  have hv1u := c.tv_ne_u hv1; have hv1v := c.tv_ne_v hv1
  have hv3u := c.tv_ne_u hv3; have hv3v := c.tv_ne_v hv3
  have hu1P := c.Su_out u1 hu1; have hu2P := c.Su_out u2 hu2; have hu3P := c.Su_out u3 hu3
  have hv1P := c.Tv_out v1 hv1; have hv3P := c.Tv_out v3 hv3
  have hv1u1 : v1 ≠ u1 := fun e => hv1S (e ▸ hu1)
  have hv1u2 : v1 ≠ u2 := fun e => hv1S (e ▸ hu2)
  have hv1u3 : v1 ≠ u3 := fun e => hv1S (e ▸ hu3)
  have hv3u2 : v3 ≠ u2 := fun e => hu2T (e ▸ hv3)
  obtain ⟨P', hP'⟩ := c.P_cons
  have hPl := c.hP.2
  have hn' : s(u1, v1) ∉ F := by rw [Sym2.eq_swap]; exact hn
  have hu3d : deg (G1 F u v P) u3 ≤ 4 := by
    by_contra hc
    have := c.deg_G1_le hu3P hu3
    have cs := c.swap
    refine cs.claim4a hT3 hS3 hv1 hu1T hv3 hv1u1 hv31 hv3u1 hTv hn (by rw [G1_swap]; exact hv1d)
      (fun a ha => ?_)
    rw [G1_swap]
    rcases hSu a ha with rfl | rfl | rfl
    · rw [if_pos (Or.inr rfl)]; omega
    · rw [if_neg (by rintro (h | h); exacts [hv1u2 h.symm, hu12 h.symm])]; omega
    · rw [if_neg (by rintro (h | h); exacts [hv1u3 h.symm, hu31 h])]; omega
  have hu1u3 : s(u1, u3) ∈ F := by
    by_contra h
    exact c.claim3 hS3 hT3 hu1 hu3 (Ne.symm hu31) hu1T hv1 (Ne.symm hv1u1) h hn'
      (ne_of_right hu31 (Ne.symm hv1u3))
      (Or.inr (by unfold d2; rw [if_pos (Or.inr rfl), if_neg (by rintro (h | h); exacts [hu31 h, hv1u3 h.symm])]
                  omega))
      (Or.inr (by unfold d2; rw [if_neg (by rintro (h | h); exacts [hv1u1 h, hv1u3 h]), if_pos (Or.inr rfl)]
                  omega))
  have hu2u3 : s(u2, u3) ∈ F := by
    by_contra h
    exact c.claim3 hS3 hT3 hu2 hu3 (Ne.symm hu32) hu1T hv1 (Ne.symm hv1u1) h hn'
      (ne_of_left (Ne.symm hu12) (Ne.symm hv1u2))
      (Or.inr (by unfold d2; rw [if_pos (Or.inr rfl), if_neg (by rintro (h | h); exacts [hu31 h, hv1u3 h.symm])]
                  omega))
      (Or.inr (by unfold d2; rw [if_neg (by rintro (h | h); exacts [hv1u2 h, hv1u3 h]), if_pos (Or.inr rfl)]
                  omega))
  have hv1v3 : s(v1, v3) ∈ F := by
    by_contra h
    exact c.claim3 hS3 hT3 hu1 hu2 hu12 hv1 hv3 (Ne.symm hv31) hu h
      (ne_of_left (Ne.symm hv1u1) (Ne.symm hv3u1))
      (Or.inl (by unfold d2; rw [if_pos (Or.inl rfl), if_neg (by rintro (h | h); exacts [hv1u1 h.symm, hv3u1 h.symm])]
                  omega))
      (Or.inl (by unfold d2; rw [if_neg (by rintro (h | h); exacts [hv1u1 h, hv1u2 h]), if_pos (Or.inl rfl)]
                  omega))
  by_cases h33 : v3 = u3
  · subst h33
    have hAF : ∀ e ∈ pedges ([v1, v3] ++ [u]), e ∈ F := fun e he => by
      simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hv1v3
      · rw [Sym2.eq_swap]; exact c.Su_F hu3
    have hCF : ∀ e ∈ pedges (v :: [u1]), e ∈ F := fun e he => by
      simp [pedges] at he; rw [he]; exact c.Tv_F hu1T
    have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [v1, v3] [u1]
    refine c.liftAPC [v1, v3] [u1]
      (isP_APC c.hP (by simp [Ne.symm hv31]) (List.nodup_singleton _) (by simp [hv1P, hv3P]) (by simp [hu1P])
        (by simp [hv1u1, hv3u1])) hAF hCF
      (x1 := u1) (y1 := u2) (x2 := v1) (y2 := v3) hu1 hu2 hv1 hv3 hu12 (Ne.symm hv31)
      (by pe) (by pe) (by pe) (by pe)
      (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun h => absurd h hu) (fun _ => (mT _).mpr (Or.inl (by pe))) (fun e => hu (e ▸ hv1v3))
      (Or.inr (Or.inl (c.deg_lt6_gen (c.apc_len _ _) (c.apc_F hAF hCF) hu1P (Or.inl (by simp)))))
      (Or.inl hv1v3) (fun _ _ _ _ hlen _ hcu _ => ?_)
    have := hcu hu u1 (by simp) [v1, v3] P' [] (Or.inr (by rw [hP']; simp))
    rw [hP'] at hPl hlen
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at this hPl hlen
    omega
  · have hAF : ∀ e ∈ pedges ([u2, u3] ++ [u]), e ∈ F := fun e he => by
      simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hu2u3
      · rw [Sym2.eq_swap]; exact c.Su_F hu3
    have hCF : ∀ e ∈ pedges (v :: [v3]), e ∈ F := fun e he => by
      simp [pedges] at he; rw [he]; exact c.Tv_F hv3
    refine c.liftAPC [u2, u3] [v3]
      (isP_APC c.hP (by simp [Ne.symm hu32]) (List.nodup_singleton _) (by simp [hu2P, hu3P]) (by simp [hv3P])
        (by simp [Ne.symm hv3u2, Ne.symm h33])) hAF hCF
      (x1 := u1) (y1 := u2) (x2 := v1) (y2 := u1) hu1 hu2 hv1 hu1T hu12 hv1u1
      (by pe) (by pe) (by pe) (by pe)
      (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun h => absurd h hu) (fun h => absurd h hn) (ne_of_right (Ne.symm hv1u2) (Ne.symm hu12))
      (Or.inr (Or.inr (c.deg_lt6_gen (c.apc_len _ _) (c.apc_F hAF hCF) hu2P (Or.inl (by simp)))))
      (Or.inr (Or.inl (c.deg_lt6_gen (c.apc_len _ _) (c.apc_F hAF hCF) hv1P (Or.inr (by
        rw [if_neg hv1S, if_pos hv1]; omega)))))
      (fun hx1T _ _ _ _ _ _ _ => ?_)
    simp [hu12, Ne.symm hu31, hu1P, Ne.symm hv3u1] at hx1T

end Cfg

end LeanAportes.GallaiTwoDegenerate
