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

public import LeanAportes.GallaiMaxDegreeSix.ClaimFour

@[expose] public section

/-! # Lemma 3.1 of Chu, Fan and Liu: Cases 1 to 3 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma deg_ge4 {G : Finset (Sym2 V)} {w a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (ha : s(w, a) ∈ G) (hb : s(w, b) ∈ G) (hc : s(w, c) ∈ G) (hd : s(w, d) ∈ G) :
    4 ≤ deg G w := by
  have hsub : ({s(w, a), s(w, b), s(w, c), s(w, d)} : Finset (Sym2 V)) ⊆ G.filter (w ∈ ·) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hd]
  have hcard : ({s(w, a), s(w, b), s(w, c), s(w, d)} : Finset (Sym2 V)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro e; exact hcd (by rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h1, h2⟩; exacts [h, h2.trans h1])
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun e => hbc ?_, fun e => hbd ?_⟩ <;>
        rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h1, h2⟩ <;> first | exact h | exact h2.trans h1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun e => hab ?_, fun e => hac ?_, fun e => had ?_⟩ <;>
        rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h1, h2⟩ <;> first | exact h | exact h2.trans h1
  unfold deg
  have := Finset.card_le_card hsub
  omega

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma adjS (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {a b : V} (ha : a ∈ Su)
    (hb : b ∈ Su) (hab : a ≠ b) (hd : deg (G1 F u v P) a ≤ 4) : s(a, b) ∈ F := by
  by_contra h; exact c.claim4 hS3 hT3 ha hb hab h hd

lemma adjT (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {a b : V} (ha : a ∈ Tv)
    (hb : b ∈ Tv) (hab : a ≠ b) (hd : deg (G1 F u v P) a ≤ 4) : s(a, b) ∈ F := by
  by_contra h; exact c.swap.claim4 hT3 hS3 ha hb hab h (by rw [G1_swap]; exact hd)

lemma deg5S (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {a b : V} (ha : a ∈ Su)
    (hb : b ∈ Su) (hab : a ≠ b) (h : s(a, b) ∉ F) : deg (G1 F u v P) a = 5 := by
  have := c.deg_G1_le (c.Su_out a ha) ha
  by_contra hc
  exact c.claim4 hS3 hT3 ha hb hab h (by omega)

lemma P_snoc (c : Cfg F u v P Su Tv) : ∃ P'', P = P'' ++ [v] := by
  have hl := c.hl
  have hne : P ≠ [] := by rintro rfl; simp at hl
  have h := List.dropLast_append_getLast hne
  rw [List.getLast?_eq_getLast hne] at hl
  simp only [Option.some.injEq] at hl
  rw [hl] at h
  exact ⟨_, h.symm⟩

/-- Case 1: `S` and `T` disjoint. -/
theorem case1 (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) (hST : ∀ z ∈ Su, z ∉ Tv)
    {u1 v1 : V} (hu1 : u1 ∈ Su) (hv1 : v1 ∈ Tv) (h1 : deg (G1 F u v P) u1 ≤ 4) (h2 : deg (G1 F u v P) v1 ≤ 4) :
    False := by
  obtain ⟨u2, u3, hu2, hu3, hu21, hu31, hu23, hSu⟩ := two_others hS3 c.nSu hu1
  obtain ⟨v2, v3, hv2, hv3, hv21, hv31, hv23, hTv⟩ := two_others hT3 c.nTv hv1
  have huv := c.huv
  have hu1u := c.su_ne_u hu1; have hu1v := c.su_ne_v hu1
  have hu2u := c.su_ne_u hu2; have hu2v := c.su_ne_v hu2
  have hu3u := c.su_ne_u hu3; have hu3v := c.su_ne_v hu3
  have hv1u := c.tv_ne_u hv1; have hv1v := c.tv_ne_v hv1
  have hv2u := c.tv_ne_u hv2; have hv2v := c.tv_ne_v hv2
  have hv3u := c.tv_ne_u hv3; have hv3v := c.tv_ne_v hv3
  have hu1P := c.Su_out u1 hu1; have hu2P := c.Su_out u2 hu2; have hu3P := c.Su_out u3 hu3
  have hv1P := c.Tv_out v1 hv1; have hv2P := c.Tv_out v2 hv2; have hv3P := c.Tv_out v3 hv3
  have nST : ∀ a ∈ Su, ∀ b ∈ Tv, a ≠ b := fun a ha b hb e => hST a ha (e ▸ hb)
  have f12 := c.adjS hS3 hT3 hu1 hu2 (Ne.symm hu21) h1
  have f13 := c.adjS hS3 hT3 hu1 hu3 (Ne.symm hu31) h1
  have g12 := c.adjT hS3 hT3 hv1 hv2 (Ne.symm hv21) h2
  have g13 := c.adjT hS3 hT3 hv1 hv3 (Ne.symm hv31) h2
  have hAF : ∀ e ∈ pedges ([u2, u1, u3] ++ [u]), e ∈ F := fun e he => by
    simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [Sym2.eq_swap]; exact f12
    · exact f13
    · rw [Sym2.eq_swap]; exact c.Su_F hu3
  have hCF : ∀ e ∈ pedges (v :: [v3, v1, v2]), e ∈ F := fun e he => by
    simp only [pedges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact c.Tv_F hv3
    · rw [Sym2.eq_swap]; exact g13
    · exact g12
  have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [u2, u1, u3] [v3, v1, v2]
  have n11 := nST u1 hu1 v1 hv1; have n12 := nST u1 hu1 v2 hv2; have n13 := nST u1 hu1 v3 hv3
  have n21 := nST u2 hu2 v1 hv1; have n22 := nST u2 hu2 v2 hv2; have n23 := nST u2 hu2 v3 hv3
  have n31 := nST u3 hu3 v1 hv1; have n32 := nST u3 hu3 v2 hv2; have n33 := nST u3 hu3 v3 hv3
  obtain ⟨P', hP'⟩ := c.P_cons
  refine c.liftAPC [u2, u1, u3] [v3, v1, v2]
    (isP_APC c.hP (by simp [hu21, hu23, Ne.symm hu31]) (by simp [hv31, Ne.symm hv23, hv21, Ne.symm hv21])
      (by simp [hu1P, hu2P, hu3P]) (by simp [hv1P, hv2P, hv3P])
      (by simp [n11, n12, n13, n21, n22, n23, n31, n32, n33])) hAF hCF
    (x1 := u1) (y1 := u2) (x2 := v1) (y2 := v2) hu1 hu2 hv1 hv2 (Ne.symm hu21) (Ne.symm hv21)
    (by pe) (by pe) (by pe) (by pe)
    (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
    (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
    (fun _ => (mT _).mpr (Or.inl (by pe))) (fun _ => (mT _).mpr (Or.inr (Or.inr (by pe))))
    (ne_of_left n11 n12) (Or.inl f12) (Or.inl g12) (fun _ _ _ _ _ hsp _ _ => ?_)
  have := hsp u2 (by simp) v2 (by simp) [] ([u1, u3, u] ++ P' ++ [v3, v1]) [] (by
    rw [hP']; simp)
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  omega

set_option maxHeartbeats 2000000 in
/-- Case 2: `S` and `T` share exactly one vertex. -/
theorem case2 (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {w : V} (hwS : w ∈ Su)
    (hwT : w ∈ Tv) (hST : ∀ z ∈ Su, z ∈ Tv → z = w) : False := by
  obtain ⟨s2, s3, hs2, hs3, hs2w, hs3w, hs23, hSu⟩ := two_others hS3 c.nSu hwS
  obtain ⟨t2, t3, ht2, ht3, ht2w, ht3w, ht23, hTv⟩ := two_others hT3 c.nTv hwT
  have hs2T : s2 ∉ Tv := fun h => hs2w (hST s2 hs2 h)
  have hs3T : s3 ∉ Tv := fun h => hs3w (hST s3 hs3 h)
  have ht2S : t2 ∉ Su := fun h => ht2w (hST t2 h ht2)
  have ht3S : t3 ∉ Su := fun h => ht3w (hST t3 h ht3)
  have huv := c.huv
  have hwu := c.su_ne_u hwS; have hwv := c.su_ne_v hwS
  have hs2u := c.su_ne_u hs2; have hs2v := c.su_ne_v hs2
  have hs3u := c.su_ne_u hs3; have hs3v := c.su_ne_v hs3
  have ht2u := c.tv_ne_u ht2; have ht2v := c.tv_ne_v ht2
  have ht3u := c.tv_ne_u ht3; have ht3v := c.tv_ne_v ht3
  have hwP := c.Su_out w hwS; have hs2P := c.Su_out s2 hs2; have hs3P := c.Su_out s3 hs3
  have ht2P := c.Tv_out t2 ht2; have ht3P := c.Tv_out t3 ht3
  have n22 : s2 ≠ t2 := fun e => hs2T (e ▸ ht2)
  have n23 : s2 ≠ t3 := fun e => hs2T (e ▸ ht3)
  have n32 : s3 ≠ t2 := fun e => hs3T (e ▸ ht2)
  have n33 : s3 ≠ t3 := fun e => hs3T (e ▸ ht3)
  have hdw := c.deg_G1_both hwS hwT
  have fs2 := c.adjS hS3 hT3 hwS hs2 (Ne.symm hs2w) hdw
  have fs3 := c.adjS hS3 hT3 hwS hs3 (Ne.symm hs3w) hdw
  have ft2 := c.adjT hS3 hT3 hwT ht2 (Ne.symm ht2w) hdw
  have ft3 := c.adjT hS3 hT3 hwT ht3 (Ne.symm ht3w) hdw
  have inG1 : ∀ z, s(w, z) ∈ F → z ≠ u → z ≠ v → s(w, z) ∈ G1 F u v P := fun z hz hzu hzv =>
    mem_G1.mpr ⟨hz, c.not_pedges_of hwP, by simp [Sym2.mem_iff, Ne.symm hwu, Ne.symm hzu],
      by simp [Sym2.mem_iff, Ne.symm hwv, Ne.symm hzv]⟩
  have hdw6 : deg F w = 6 := by
    have h4 := deg_ge4 hs23 n22 n23 n32 n33 ht23 (inG1 s2 fs2 hs2u hs2v) (inG1 s3 fs3 hs3u hs3v)
      (inG1 t2 ft2 ht2u ht2v) (inG1 t3 ft3 ht3u ht3v)
    have := c.deg_G1 hwP; have := c.h.ok.2.1 w
    simp only [hwS, hwT, if_true] at *
    omega
  by_cases h23 : s(s2, s3) ∈ F
  · have hAF : ∀ e ∈ pedges ([t3, w, s2, s3] ++ [u]), e ∈ F := fun e he => by
      simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · rw [Sym2.eq_swap]; exact ft3
      · exact fs2
      · exact h23
      · rw [Sym2.eq_swap]; exact c.Su_F hs3
    have hCF : ∀ e ∈ pedges (v :: [t2]), e ∈ F := fun e he => by
      simp [pedges] at he; rw [he]; exact c.Tv_F ht2
    have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [t3, w, s2, s3] [t2]
    obtain ⟨P'', hP''⟩ := c.P_snoc
    have hPl := c.hP.2
    refine c.liftAPC [t3, w, s2, s3] [t2]
      (isP_APC c.hP (by simp [ht3w, Ne.symm n23, Ne.symm n33, Ne.symm hs2w, Ne.symm hs3w, hs23])
        (List.nodup_singleton _) (by simp [ht3P, hwP, hs2P, hs3P]) (by simp [ht2P])
        (by simp [ht23, Ne.symm ht23, Ne.symm ht2w, n22, n32])) hAF hCF
      (x1 := w) (y1 := s2) (x2 := w) (y2 := t3) hwS hs2 hwT ht3 (Ne.symm hs2w) (Ne.symm ht3w)
      (by pe) (by pe) (by pe) (by pe)
      (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
      (fun _ => (mT _).mpr (Or.inl (by pe))) (fun _ => (mT _).mpr (Or.inl (by pe)))
      (ne_of_right hs2w n23) (Or.inl fs2) (Or.inl ft3) (fun _ _ _ _ _ hsp _ _ => ?_)
    have := hsp t3 (by simp) v (by simp) [] ([w, s2, s3] ++ P'') [t2] (by rw [hP'']; simp)
    rw [hP''] at hPl
    simp only [List.length_append, List.length_cons, List.length_nil] at this hPl
    omega
  · have h5 := c.deg5S hS3 hT3 hs2 hs3 hs23 h23
    have := c.deg_G1 hs2P
    rw [if_pos hs2, if_neg hs2T] at this
    exact c.h.ok.2.2 w s2 fs2 hdw6 (by omega)

set_option maxHeartbeats 2000000 in
/-- Case 3: `S` and `T` share exactly two vertices. -/
theorem case3 (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {a b : V} (haS : a ∈ Su)
    (haT : a ∈ Tv) (hbS : b ∈ Su) (hbT : b ∈ Tv) (hab : a ≠ b) (hST : ∀ z ∈ Su, z ∈ Tv → z = a ∨ z = b) :
    False := by
  obtain ⟨s3, hs3, hs3a, hs3b, hSu⟩ := third3 hS3 c.nSu haS hbS hab
  obtain ⟨t3, ht3, ht3a, ht3b, hTv⟩ := third3 hT3 c.nTv haT hbT hab
  have hs3T : s3 ∉ Tv := fun h => by rcases hST s3 hs3 h with e | e; exacts [hs3a e, hs3b e]
  have ht3S : t3 ∉ Su := fun h => by rcases hST t3 h ht3 with e | e; exacts [ht3a e, ht3b e]
  have n33 : s3 ≠ t3 := fun e => hs3T (e ▸ ht3)
  have huv := c.huv
  have hau := c.su_ne_u haS; have hav := c.su_ne_v haS
  have hbu := c.su_ne_u hbS; have hbv := c.su_ne_v hbS
  have hs3u := c.su_ne_u hs3; have hs3v := c.su_ne_v hs3
  have ht3u := c.tv_ne_u ht3; have ht3v := c.tv_ne_v ht3
  have haP := c.Su_out a haS; have hbP := c.Su_out b hbS; have hs3P := c.Su_out s3 hs3
  have ht3P := c.Tv_out t3 ht3
  have da := c.deg_G1_both haS haT
  have db := c.deg_G1_both hbS hbT
  have fab := c.adjS hS3 hT3 haS hbS hab da
  have fbs3 := c.adjS hS3 hT3 hbS hs3 (Ne.symm hs3b) db
  have fbt3 := c.adjT hS3 hT3 hbT ht3 (Ne.symm ht3b) db
  have hAF : ∀ e ∈ pedges ([s3, b, a] ++ [u]), e ∈ F := fun e he => by
    simp only [pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [Sym2.eq_swap]; exact fbs3
    · rw [Sym2.eq_swap]; exact fab
    · rw [Sym2.eq_swap]; exact c.Su_F haS
  have hCF : ∀ e ∈ pedges (v :: [t3]), e ∈ F := fun e he => by
    simp [pedges] at he; rw [he]; exact c.Tv_F ht3
  have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl [s3, b, a] [t3]
  have hTP : IsP ([s3, b, a] ++ (P ++ [t3])) :=
    isP_APC c.hP (by simp [hs3b, hs3a, Ne.symm hab]) (List.nodup_singleton _) (by simp [hs3P, hbP, haP])
      (by simp [ht3P]) (by simp [n33, Ne.symm ht3b, Ne.symm ht3a])
  have hPm := c.meet haS haT
  have hPl := c.hP.2
  obtain ⟨P'', hP''⟩ := c.P_snoc
  refine c.liftAPCy [s3, b, a] [t3] hTP hAF hCF
    (x1 := b) (y1 := s3) (x2 := a) (y2 := b) hbS hs3 haT hbT (Ne.symm hs3b) hab
    (by pe) (by pe) (by pe) (by pe)
    (fun z hz => by rcases hSu z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
    (fun z hz => by rcases hTv z hz with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by pe)))
    (fun _ => (mT _).mpr (Or.inl (by pe))) (fun _ => (mT _).mpr (Or.inl (by pe)))
    (ne_of_right hs3a hs3b) (Or.inl fbs3) (Or.inl fab) (fun _ _ _ _ _ hsp _ _ hW => ?_)
  by_cases h3 : P.length = 3
  · have := hsp s3 (by simp) v (by simp) [] ([b, a] ++ P'') [t3] (by rw [hP'']; simp)
    rw [hP''] at h3
    simp only [List.length_append, List.length_cons, List.length_nil] at this h3
    omega
  · have hP2 : P'' = [u] := by
      have hd := c.hd
      have hl2 : P''.length = 1 := by rw [hP''] at hPl hPm h3; simp at hPl hPm h3; omega
      obtain ⟨x, rfl⟩ : ∃ x, P'' = [x] := by
        rcases P'' with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp at hl2; exact ⟨x, rfl⟩
      rw [hP''] at hd; simp at hd; rw [hd]
    rw [hP'', hP2] at hW
    obtain ⟨n, hwin, hcl⟩ := hW
    have hTn : ([s3, b, a] ++ ([u] ++ [v] ++ [t3])).Nodup := by rw [← hP2, ← hP'']; exact hTP.1
    obtain ⟨i1, i2⟩ := idx_split hTn (L := []) (a := s3) (M := [b, a, u, v]) (b := t3) (R := []) (by simp)
    have w1 := (hwin s3 (by simp)).1
    simp only [List.length_nil, List.length_cons] at i1 i2
    rcases hcl b (by simp) t3 fbt3 with h | h
    · revert h; pe
    · omega

end Cfg

end LeanAportes.GallaiTwoDegenerate
