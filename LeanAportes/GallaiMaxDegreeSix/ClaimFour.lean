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

public import LeanAportes.GallaiMaxDegreeSix.ClaimFourNonEdge

@[expose] public section

/-! # Claim 4 of Chu, Fan and Liu: case II and the full statement -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma two_others {L : List V} (hl : L.length = 3) (hn : L.Nodup) {a : V} (ha : a ∈ L) :
    ∃ b c, b ∈ L ∧ c ∈ L ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ ∀ t ∈ L, t = a ∨ t = b ∨ t = c := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, L = [x, y, z] := by
    rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩ <;> simp at hl
    exact ⟨x, y, z, rfl⟩
  simp at hn
  obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨y, z, by simp, by simp, Ne.symm hxy, Ne.symm hxz, hyz, fun t ht => by simpa using ht⟩
  · exact ⟨x, z, by simp, by simp, hxy, Ne.symm hyz, hxz, fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with h | h | h <;> simp [h]⟩
  · exact ⟨x, y, by simp, by simp, hxz, hyz, hxy, fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with h | h | h <;> simp [h]⟩

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

set_option maxHeartbeats 2000000 in
/-- Case II: `v1` is adjacent to the other two neighbors of `v`. -/
theorem c4II (c : Cfg F u v P Su Tv) {u1 u2 u3 v1 v2 v3 : V}
    (hu1 : u1 ∈ Su) (hu2 : u2 ∈ Su) (hu3 : u3 ∈ Su) (hu12 : u1 ≠ u2) (hu31 : u3 ≠ u1) (hu32 : u3 ≠ u2)
    (hSu : ∀ t ∈ Su, t = u1 ∨ t = u2 ∨ t = u3) (hv1 : v1 ∈ Tv) (hv2 : v2 ∈ Tv) (hv3 : v3 ∈ Tv)
    (hv12 : v1 ≠ v2) (hv31 : v3 ≠ v1) (hv32 : v3 ≠ v2) (hTv : ∀ t ∈ Tv, t = v1 ∨ t = v2 ∨ t = v3)
    (hu : s(u1, u2) ∉ F) (h1 : deg (G1 F u v P) u1 ≤ 4) (hf12 : s(v1, v2) ∈ F) (hf13 : s(v1, v3) ∈ F) :
    False := by
  have huv := c.huv
  have hu1u := c.su_ne_u hu1; have hu1v := c.su_ne_v hu1
  have hu2u := c.su_ne_u hu2; have hu2v := c.su_ne_v hu2
  have hu3u := c.su_ne_u hu3; have hu3v := c.su_ne_v hu3
  have hv1u := c.tv_ne_u hv1; have hv1v := c.tv_ne_v hv1
  have hv2u := c.tv_ne_u hv2; have hv2v := c.tv_ne_v hv2
  have hv3u := c.tv_ne_u hv3; have hv3v := c.tv_ne_v hv3
  have hu1P := c.Su_out u1 hu1; have hu2P := c.Su_out u2 hu2; have hu3P := c.Su_out u3 hu3
  have hv1P := c.Tv_out v1 hv1; have hv2P := c.Tv_out v2 hv2; have hv3P := c.Tv_out v3 hv3
  obtain ⟨P', hP'⟩ := c.P_cons
  have hPl := c.hP.2
  have hd1 : ∀ T : List V, 2 ≤ T.length → (∀ e ∈ pedges T, e ∈ F) → v1 ∈ T → v2 ∈ T → v3 ∈ T →
      deg (F \ (pedges T).toFinset) u1 < 6 := fun T h2 hTF h1T h2T h3T =>
    c.deg_lt6_gen h2 hTF hu1P (by
      by_cases h : u1 ∈ Tv
      · left; rcases hTv u1 h with e | e | e <;> rw [e] <;> assumption
      · right; rw [if_pos hu1, if_neg h]; omega)
  by_cases hu3T : u3 ∈ Tv
  · rcases hTv u3 hu3T with e | e | e
    · -- `u3 = v1`
      subst e
      have hAF : ∀ e ∈ pedges ([v3, u3] ++ [u]), e ∈ F := fun e he => by
        simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [Sym2.eq_swap]; exact hf13
        · rw [Sym2.eq_swap]; exact c.Su_F hu3
      have hCF : ∀ e ∈ pedges (v :: [v2]), e ∈ F := fun e he => by
        simp [pedges] at he; rw [he]; exact c.Tv_F hv2
      have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [v3, u3] [v2]
      refine c.liftAPC [v3, u3] [v2]
        (isP_APC c.hP (by simp [hv31]) (List.nodup_singleton _) (by simp [hv3P, hu3P]) (by simp [hv2P])
          (by simp [hv32, hv12])) hAF hCF
        (x1 := u1) (y1 := u2) (x2 := u3) (y2 := v3) hu1 hu2 hv1 hv3 hu12 (Ne.symm hv31)
        (by pe) (by pe) (by pe) (by pe)
        (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
        (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
        (fun h => absurd h hu) (fun _ => (mT _).mpr (Or.inl (by pe))) (fun e => hu (e ▸ hf13))
        (Or.inr (Or.inl (hd1 _ (c.apc_len _ _) (c.apc_F hAF hCF) (by simp) (by simp) (by simp))))
        (Or.inl hf13) (fun hx1T hy1T _ _ hlen _ hcu _ => ?_)
      have hv2L : v2 = u1 ∨ v2 = u2 := by
        by_contra hc
        simp only [not_or] at hc
        simp [Ne.symm hu31, hu1P, Ne.symm hc.1] at hx1T
        simp [Ne.symm hu32, hu2P, Ne.symm hc.2] at hy1T
        exact hu12 (hx1T.trans hy1T.symm)
      have := hcu hu v2 (by rcases hv2L with h | h <;> simp [h]) [v3, u3] P' [] (Or.inr (by rw [hP']; simp))
      rw [hP'] at hPl hlen
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at this hPl hlen
      omega
    · -- `u3 = v2`
      subst e
      have hAF : ∀ e ∈ pedges ([v1, u3] ++ [u]), e ∈ F := fun e he => by
        simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hf12
        · rw [Sym2.eq_swap]; exact c.Su_F hu3
      have hCF : ∀ e ∈ pedges (v :: [v3]), e ∈ F := fun e he => by
        simp [pedges] at he; rw [he]; exact c.Tv_F hv3
      have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [v1, u3] [v3]
      refine c.liftAPC [v1, u3] [v3]
        (isP_APC c.hP (by simp [hv12]) (List.nodup_singleton _) (by simp [hv1P, hu3P]) (by simp [hv3P])
          (by simp [Ne.symm hv31, Ne.symm hv32])) hAF hCF
        (x1 := u1) (y1 := u2) (x2 := v1) (y2 := u3) hu1 hu2 hv1 hv2 hu12 hv12
        (by pe) (by pe) (by pe) (by pe)
        (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
        (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
        (fun h => absurd h hu) (fun _ => (mT _).mpr (Or.inl (by pe))) (fun e => hu (e ▸ hf12))
        (Or.inr (Or.inl (hd1 _ (c.apc_len _ _) (c.apc_F hAF hCF) (by simp) (by simp) (by simp))))
        (Or.inl hf12) (fun hx1T hy1T _ _ hlen _ hcu _ => ?_)
      have hv3L : v3 = u1 ∨ v3 = u2 := by
        by_contra hc
        simp only [not_or] at hc
        simp [Ne.symm hu31, hu1P, Ne.symm hc.1] at hx1T
        simp [Ne.symm hu32, hu2P, Ne.symm hc.2] at hy1T
        exact hu12 (hx1T.trans hy1T.symm)
      have := hcu hu v3 (by rcases hv3L with h | h <;> simp [h]) [v1, u3] P' [] (Or.inr (by rw [hP']; simp))
      rw [hP'] at hPl hlen
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at this hPl hlen
      omega
    · -- `u3 = v3`
      subst e
      have hAF : ∀ e ∈ pedges ([v1, u3] ++ [u]), e ∈ F := fun e he => by
        simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hf13
        · rw [Sym2.eq_swap]; exact c.Su_F hu3
      have hCF : ∀ e ∈ pedges (v :: [v2]), e ∈ F := fun e he => by
        simp [pedges] at he; rw [he]; exact c.Tv_F hv2
      have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [v1, u3] [v2]
      refine c.liftAPC [v1, u3] [v2]
        (isP_APC c.hP (by simp [Ne.symm hv31]) (List.nodup_singleton _) (by simp [hv1P, hu3P]) (by simp [hv2P])
          (by simp [hv12, hv32])) hAF hCF
        (x1 := u1) (y1 := u2) (x2 := v1) (y2 := u3) hu1 hu2 hv1 hv3 hu12 (Ne.symm hv31)
        (by pe) (by pe) (by pe) (by pe)
        (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
        (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
        (fun h => absurd h hu) (fun _ => (mT _).mpr (Or.inl (by pe))) (fun e => hu (e ▸ hf13))
        (Or.inr (Or.inl (hd1 _ (c.apc_len _ _) (c.apc_F hAF hCF) (by simp) (by simp) (by simp))))
        (Or.inl hf13) (fun hx1T hy1T _ _ hlen _ hcu _ => ?_)
      have hv2L : v2 = u1 ∨ v2 = u2 := by
        by_contra hc
        simp only [not_or] at hc
        simp [Ne.symm hu31, hu1P, Ne.symm hc.1] at hx1T
        simp [Ne.symm hu32, hu2P, Ne.symm hc.2] at hy1T
        exact hu12 (hx1T.trans hy1T.symm)
      have := hcu hu v2 (by rcases hv2L with h | h <;> simp [h]) [v1, u3] P' [] (Or.inr (by rw [hP']; simp))
      rw [hP'] at hPl hlen
      simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at this hPl hlen
      omega
  · have hAF : ∀ e ∈ pedges ([u3] ++ [u]), e ∈ F := fun e he => by
      simp [pedges] at he; rw [he, Sym2.eq_swap]; exact c.Su_F hu3
    have hCF : ∀ e ∈ pedges (v :: [v2, v1, v3]), e ∈ F := fun e he => by
      simp only [pedges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact c.Tv_F hv2
      · rw [Sym2.eq_swap]; exact hf12
      · exact hf13
    have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [u3] [v2, v1, v3]
    have hu3v1 : u3 ≠ v1 := fun e => hu3T (e ▸ hv1)
    have hu3v2 : u3 ≠ v2 := fun e => hu3T (e ▸ hv2)
    have hu3v3 : u3 ≠ v3 := fun e => hu3T (e ▸ hv3)
    refine c.liftAPC [u3] [v2, v1, v3]
      (isP_APC c.hP (List.nodup_singleton _) (by simp [hv12, Ne.symm hv12, Ne.symm hv31, Ne.symm hv32]) (by simp [hu3P])
        (by simp [hv1P, hv2P, hv3P]) (by simp [hu3v1, hu3v2, hu3v3])) hAF hCF
      (x1 := u1) (y1 := u2) (x2 := v1) (y2 := v3) hu1 hu2 hv1 hv3 hu12 (Ne.symm hv31)
      (by pe) (by pe) (by pe) (by pe)
      (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun h => absurd h hu) (fun _ => (mT _).mpr (Or.inr (Or.inr (by pe)))) (fun e => hu (e ▸ hf13))
      (Or.inr (Or.inl (hd1 _ (c.apc_len _ _) (c.apc_F hAF hCF) (by simp) (by simp) (by simp))))
      (Or.inl hf13) (fun _ _ _ _ _ _ hcu _ => ?_)
    have := hcu hu v3 (by simp) [u3] (P' ++ [v2, v1]) [] (Or.inr (by rw [hP']; simp))
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

/-- Claim 4 of Chu, Fan and Liu: two non-adjacent neighbors of `u` outside `P` have degree 5 in `G1`. -/
theorem claim4 (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {u1 u2 : V}
    (hu1 : u1 ∈ Su) (hu2 : u2 ∈ Su) (hu12 : u1 ≠ u2) (hu : s(u1, u2) ∉ F) (h1 : deg (G1 F u v P) u1 ≤ 4) :
    False := by
  obtain ⟨u3, hu3, hu31, hu32, hSu⟩ := third3 hS3 c.nSu hu1 hu2 hu12
  by_cases hall : ∀ a ∈ Tv, deg (G1 F u v P) a + (if a = u1 ∨ a = u2 then 1 else 0) = 5
  · exact c.claim4a hS3 hT3 hu1 hu2 hu3 hu12 hu31 hu32 hSu hu h1 hall
  push_neg at hall
  obtain ⟨v1, hv1, hv1ne⟩ := hall
  have hv1d : deg (G1 F u v P) v1 + (if v1 = u1 ∨ v1 = u2 then 1 else 0) ≤ 4 := by
    have := c.deg_G1_ind hv1 hu1 hu2; omega
  by_cases hII : ∀ w ∈ Tv, w ≠ v1 → s(v1, w) ∈ F
  · obtain ⟨v2, v3, hv2, hv3, hv21, hv31, hv23, hTv⟩ := two_others hT3 c.nTv hv1
    exact c.c4II hu1 hu2 hu3 hu12 hu31 hu32 hSu hv1 hv2 hv3 (Ne.symm hv21) hv31 (Ne.symm hv23) hTv hu h1
      (hII v2 hv2 hv21) (hII v3 hv3 hv31)
  push_neg at hII
  obtain ⟨v2, hv2, hv21, hn12⟩ := hII
  obtain ⟨v3, hv3, hv31, hv32, hTv⟩ := third3 hT3 c.nTv hv1 hv2 (Ne.symm hv21)
  by_cases hEq : s(v1, v2) = s(u1, u2)
  · have hm1 : v1 = u1 ∨ v1 = u2 := Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_left v1 v2)
    have hm2 : v2 = u1 ∨ v2 = u2 := Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_right v1 v2)
    have hv1S : v1 ∈ Su := by rcases hm1 with e | e <;> rw [e] <;> assumption
    have hv2S : v2 ∈ Su := by rcases hm2 with e | e <;> rw [e] <;> assumption
    rw [if_pos hm1] at hv1d
    exact c.lemA hS3 hT3 hv1S hv1 hv2S hv2 (Ne.symm hv21) hn12 (by omega)
  have hdv : d2 (G1 F u v P) u1 u2 v1 v2 v1 < 6 ∨ d2 (G1 F u v P) u1 u2 v1 v2 v2 < 6 :=
    Or.inl (by unfold d2; rw [if_pos (Or.inl rfl : v1 = v1 ∨ v1 = v2)]; omega)
  have hdu : ¬ (d2 (G1 F u v P) u1 u2 v1 v2 u1 < 6 ∨ d2 (G1 F u v P) u1 u2 v1 v2 u2 < 6) := fun h =>
    c.claim3 hS3 hT3 hu1 hu2 hu12 hv1 hv2 (Ne.symm hv21) hu hn12 (fun e => hEq e.symm) h hdv
  push_neg at hdu
  obtain ⟨hA, hB⟩ := hdu
  unfold d2 at hA hB
  rw [if_pos (Or.inl rfl : u1 = u1 ∨ u1 = u2)] at hA
  rw [if_pos (Or.inr rfl : u2 = u1 ∨ u2 = u2)] at hB
  have hu1v1 : u1 ≠ v1 := fun e => by
    rw [if_pos (Or.inl e)] at hA
    rw [if_pos (Or.inl e.symm)] at hv1d
    rw [e] at hA; omega
  have hu1v2 : u1 = v2 := by
    by_contra hne
    rw [if_neg (by rintro (h | h); exacts [hu1v1 h, hne h])] at hA
    omega
  rw [if_pos (Or.inr hu1v2)] at hA
  have h1' : deg (G1 F u v P) u1 = 4 := by omega
  have hu2v1 : u2 ≠ v1 := fun e => by
    rw [if_pos (Or.inl e)] at hB
    rw [if_pos (Or.inr e.symm)] at hv1d
    rw [e] at hB; omega
  rw [if_neg (by rintro (h | h); exacts [hu2v1 h, hu12 (hu1v2.trans h.symm)])] at hB
  have h2' : deg (G1 F u v P) u2 = 5 := by have := c.deg_G1_le (c.Su_out u2 hu2) hu2; omega
  have hu2T : u2 ∉ Tv := fun h => by have := c.deg_G1_both hu2 h; omega
  rw [if_neg (by rintro (h | h); exacts [hu1v1 h.symm, hu2v1 h.symm])] at hv1d
  have hu1T : u1 ∈ Tv := by rw [hu1v2]; exact hv2
  have hv3u1 : v3 ≠ u1 := by rw [hu1v2]; exact hv32
  have hTv' : ∀ t ∈ Tv, t = v1 ∨ t = u1 ∨ t = v3 := fun t ht => by rw [hu1v2]; exact hTv t ht
  have hn' : s(v1, u1) ∉ F := by rw [hu1v2]; exact hn12
  by_cases hv1S : v1 ∈ Su
  · have hv1u3 : v1 = u3 := by
      rcases hSu v1 hv1S with e | e | e
      exacts [absurd e.symm hu1v1, absurd e.symm hu2v1, e]
    have hSu' : ∀ t ∈ Su, t = u1 ∨ t = u2 ∨ t = v1 := fun t ht => by rw [hv1u3]; exact hSu t ht
    exact c.c4Ia hS3 hT3 hu1 hu2 hv1S hu12 (Ne.symm hu1v1) (Ne.symm hu2v1) hu1T hv1 hv3 hv31 hv3u1 hTv' hSu'
      hu hn' h1' h2' hu2T (by omega)
  · exact c.c4Ib hS3 hT3 hu1 hu2 hu3 hu12 hu31 hu32 hSu hv1 hv1S hu1T hv3 hv31 hv3u1 hTv' hu hn' h1' h2' hu2T
      (by omega)

end Cfg

end LeanAportes.GallaiTwoDegenerate
