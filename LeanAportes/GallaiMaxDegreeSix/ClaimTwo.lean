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

public import LeanAportes.GallaiMaxDegreeSix.PathsAPC

@[expose] public section

/-! # Claim 2 of Chu, Fan and Liu -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

/-- A vertex of `Tv` with degree at most 4 in `G1` and no edge to `u` outside `E` ends up with degree less than 6. -/
lemma deg_lt6 (c : Cfg F u v P Su Tv) {E : Finset (Sym2 V)} {y : V} (hy : y ∈ Tv)
    (hy4 : deg (G1 F u v P) y ≤ 4) (hu : s(u, y) ∈ F → s(u, y) ∈ E) : deg (F \ E) y < 6 := by
  have := c.deg_sdiff_le (c.Tv_out y hy) E
  have h1 : (if s(u, y) ∈ F ∧ s(u, y) ∉ E then 1 else 0) = 0 := if_neg fun ⟨a, b⟩ => b (hu a)
  have h2 : (if s(v, y) ∈ F ∧ s(v, y) ∉ E then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- Closing with an element `A ++ P ++ C` and `v` lifted between two neighbors in `Tv`. -/
theorem liftV (c : Cfg F u v P Su Tv) (A C : List V) (hT : IsP (A ++ (P ++ C)))
    (hAF : ∀ e ∈ pedges (A ++ [u]), e ∈ F) (hCF : ∀ e ∈ pedges (v :: C), e ∈ F) {x y : V} (hx : x ∈ Tv)
    (hy : y ∈ Tv) (hxy : x ≠ y) (hxC : s(x, v) ∉ pedges (v :: C)) (hyC : s(v, y) ∉ pedges (v :: C))
    (hxyF : s(x, y) ∈ F → s(x, y) ∈ pedges (A ++ (P ++ C))) (hEu : ∀ a ∈ Su, s(u, a) ∈ pedges (A ++ [u]))
    (hEv : ∀ b ∈ Tv, b ≠ x → b ≠ y → s(v, b) ∈ pedges (v :: C))
    (hdeg : s(x, y) ∈ F ∨ deg (F \ (pedges (A ++ (P ++ C))).toFinset) x < 6 ∨
      deg (F \ (pedges (A ++ (P ++ C))).toFinset) y < 6) : False := by
  have mT := fun e => mem_pedges_APC (e := e) c.hd c.hl A C
  have hvA : v ∉ A := fun h => (List.nodup_append.mp hT.1).2.2 v h v (List.mem_append_left _ c.v_mem) rfl
  have notAu : ∀ t, t ≠ u → t ∉ A → ∀ s', s(t, s') ∉ pedges (A ++ [u]) := fun t htu htA s' h => by
    rcases List.mem_append.mp (mem_of_mem_pedges h (Sym2.mem_mk_left _ _)) with h' | h'
    exacts [htA h', htu (List.mem_singleton.mp h')]
  refine c.close1c (k := false) (T := A ++ (P ++ C)) hT (fun f hf => ?_) (Or.inr rfl) (c.tv_ne_u hx)
    (c.tv_ne_v hx) (c.tv_ne_u hy) (c.tv_ne_v hy) (by rw [Sym2.eq_swap]; exact c.Tv_F hx) (c.Tv_F hy) ?_ ?_ hxy
    hxyF (by simp [c.v_mem]) (fun f hf hu => ?_) (fun f hf hv => ?_) hdeg
  · rcases (mT f).mp hf with h | h | h
    exacts [hAF f h, c.hPF f h, hCF f h]
  · rw [Ed_false, mT]
    rintro (h | h | h)
    · exact notAu v c.huv.symm hvA x (by rwa [Sym2.eq_swap])
    · exact c.not_pedges_of (c.Tv_out x hx) h
    · exact hxC h
  · rw [Ed_false, mT]
    rintro (h | h | h)
    · exact notAu v c.huv.symm hvA y h
    · exact c.not_pedges_of' (c.Tv_out y hy) h
    · exact hyC h
  · rcases c.edge_u hf hu with h | ⟨a, ha, rfl⟩
    · exact Or.inl (by rw [Ed_false]; exact (mT _).mpr (Or.inr (Or.inl h)))
    · exact Or.inl (by rw [Ed_false]; exact (mT _).mpr (Or.inl (hEu a ha)))
  · rcases c.edge_v hf hv with h | ⟨b, hb, rfl⟩
    · exact Or.inl (by rw [Ed_false]; exact (mT _).mpr (Or.inr (Or.inl h)))
    · by_cases hbx : b = x
      · subst hbx; exact Or.inr (Or.inl Sym2.eq_swap)
      by_cases hby : b = y
      · subst hby; exact Or.inr (Or.inr rfl)
      exact Or.inl (by rw [Ed_false]; exact (mT _).mpr (Or.inr (Or.inr (hEv b hb hbx hby))))

lemma su_not_tv (c : Cfg F u v P Su Tv) {a : V} (ha : a ∈ Su) (h5 : deg (G1 F u v P) a = 5) : a ∉ Tv := by
  intro haT
  have := c.deg_G1 (c.Su_out a ha); have := c.h.ok.2.1 a
  simp [ha, haT] at *; omega

/-- Claim 2, case where the edge `xy` between two neighbors of `v` is missing, with `y` of degree at most 4. -/
theorem claim2B1 (c : Cfg F u v P Su Tv) {x y z : V} (hx : x ∈ Tv) (hy : y ∈ Tv) (hz : z ∈ Tv) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hTv : ∀ t ∈ Tv, t = x ∨ t = y ∨ t = z) (hy4 : deg (G1 F u v P) y ≤ 4)
    (hxyF : s(x, y) ∉ F) (hS : Su.length = 1 ∨ (Su.length = 3 ∧ ∀ a ∈ Su, deg (G1 F u v P) a = 5)) : False := by
  have hxv := c.tv_ne_v hx; have hyv := c.tv_ne_v hy; have hzv := c.tv_ne_v hz
  have hxu := c.tv_ne_u hx; have hyu := c.tv_ne_u hy; have hzu := c.tv_ne_u hz
  have hxP := c.Tv_out x hx; have hyP := c.Tv_out y hy; have hzP := c.Tv_out z hz
  rcases hS with hS1 | ⟨hS3, hS5⟩
  · obtain ⟨u1, rfl⟩ : ∃ u1, Su = [u1] := List.length_eq_one_iff.mp hS1
    have hu1 : u1 ∈ [u1] := List.mem_singleton_self _
    have hu1P := c.Su_out u1 hu1
    have hu1v := c.su_ne_v hu1
    have huy : s(u, y) ∈ F → y = u1 := fun h => List.mem_singleton.mp (c.su_of_edge hyP h)
    by_cases hz1 : u1 = z
    · subst hz1
      have mT := fun e => mem_cyc_wrap (e := e) (a := u1) c.hd c.hl
      refine c.close1c (k := true) (T := u1 :: P) (c.okT_cyc hu1 hz) (c.edT_cyc hu1 hz) (Or.inr rfl) hxu hxv
        hyu hyv (by rw [Sym2.eq_swap]; exact c.Tv_F hx) (c.Tv_F hy) ?_ ?_ hxy (fun h => absurd h hxyF)
        (by simp [c.v_mem]) (fun f hf hu => ?_) (fun f hf hv => ?_) (Or.inr (Or.inr (c.deg_lt6 hy hy4 ?_)))
      · rw [Ed_true, mT]
        rintro (h | h | h)
        exacts [ne_of_right (Ne.symm hu1v) c.huv.symm h, c.not_pedges_of hxP h, ne_of_left hxv hxz h]
      · rw [Ed_true, mT]
        rintro (h | h | h)
        exacts [ne_of_left (Ne.symm hu1v) c.huv.symm h, c.not_pedges_of' hyP h, ne_of_right hyv hyz h]
      · rcases c.edge_u hf hu with h | ⟨a, ha, rfl⟩
        · exact Or.inl (by rw [Ed_true]; exact (mT _).mpr (Or.inr (Or.inl h)))
        · rw [List.mem_singleton.mp ha]
          exact Or.inl (by rw [Ed_true]; exact (mT _).mpr (Or.inl Sym2.eq_swap))
      · rcases c.edge_v hf hv with h | ⟨b, hb, rfl⟩
        · exact Or.inl (by rw [Ed_true]; exact (mT _).mpr (Or.inr (Or.inl h)))
        · rcases hTv b hb with rfl | rfl | rfl
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (by rw [Ed_true]; exact (mT _).mpr (Or.inr (Or.inr rfl)))
      · intro h; exact absurd (huy h) hyz
    · refine c.liftV [u1] [z] (c.okT_path hu1 hz hz1) (fun e he => ?_) (fun e he => ?_) hx hy hxy ?_ ?_
        (fun h => absurd h hxyF) (fun a ha => ?_) (fun b hb hbx hby => ?_) (Or.inr (Or.inr (c.deg_lt6 hy hy4 ?_)))
      · simp [pedges] at he; subst he; rw [Sym2.eq_swap]; exact c.Su_F hu1
      · simp [pedges] at he; subst he; exact c.Tv_F hz
      · simp only [pedges, List.mem_singleton]; exact ne_of_left hxv hxz
      · simp only [pedges, List.mem_singleton]; exact ne_of_right hyv hyz
      · rw [List.mem_singleton.mp ha]; simp [pedges, Sym2.eq_swap]
      · rcases hTv b hb with rfl | rfl | rfl
        exacts [absurd rfl hbx, absurd rfl hby, by simp [pedges]]
      · intro h; rw [← huy h]
        exact List.mem_toFinset.mpr ((mem_pedges_APC c.hd c.hl [y] [z]).mpr (Or.inl (by simp [pedges, Sym2.eq_swap])))
  · have hST : ∀ a ∈ Su, a ∉ Tv := fun a ha => c.su_not_tv ha (hS5 a ha)
    have mB : ∀ e, e ∈ pedges (P ++ [z]) ↔ _ := fun e => mem_pedges_APC (e := e) c.hd c.hl [] [z]
    refine c.closeUL hS3 (B := [z]) (x := x) (y := y) (fun a ha => c.okT_path ha hz fun e => hST a ha (e ▸ hz))
      (fun e he => ?_) (by rw [Sym2.eq_swap]; exact c.Tv_F hx) (c.Tv_F hy) hxy hxu hyu hxv hyv ?_ ?_
      (fun h => absurd h hxyF) (fun f hf hv => ?_) (fun a ha => ?_) (Or.inr (Or.inr (c.deg_lt6 hy hy4 ?_)))
      (fun a ha => ?_)
    · rcases (mB e).mp he with h | h | h
      · simp [pedges] at h
      · exact c.hPF e h
      · simp [pedges] at h; subst h; exact c.Tv_F hz
    · rw [mB]; rintro (h | h | h)
      · simp [pedges] at h
      · exact c.not_pedges_of hxP h
      · simp only [pedges, List.mem_singleton] at h; exact ne_of_left hxv hxz h
    · rw [mB]; rintro (h | h | h)
      · simp [pedges] at h
      · exact c.not_pedges_of' hyP h
      · simp only [pedges, List.mem_singleton] at h; exact ne_of_right hyv hyz h
    · rcases c.edge_v hf hv with h | ⟨b, hb, rfl⟩
      · exact Or.inl ((mB _).mpr (Or.inr (Or.inl h)))
      · rcases hTv b hb with rfl | rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ((mB _).mpr (Or.inr (Or.inr (by simp [pedges]))))
    · rw [mB]; rintro (h | h | h)
      · simp [pedges] at h
      · exact c.not_pedges_of' (c.Su_out a ha) h
      · simp only [pedges, List.mem_singleton] at h; exact ne_of_left c.huv (Ne.symm hzu) h
    · intro h; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, Sym2.mem_mk_left _ _⟩)
    · rw [c.deg_E0 (c.Su_out a ha) (hST a ha) (fun h => hST a ha (List.mem_singleton.mp h ▸ hz))]
      exact hS5 a ha

/-- Case `Su = [x]` with the edges `xy` and `zy` present. -/
theorem claim2B2x (c : Cfg F u v P Su Tv) {x y z : V} (hx : x ∈ Tv) (hy : y ∈ Tv) (hz : z ∈ Tv) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hTv : ∀ t ∈ Tv, t = x ∨ t = y ∨ t = z) (hxyF : s(x, y) ∈ F)
    (hS : Su = [x]) : False := by
  subst hS
  have hxv := c.tv_ne_v hx; have hyv := c.tv_ne_v hy
  have hxP := c.Tv_out x hx; have hyP := c.Tv_out y hy; have hzP := c.Tv_out z hz
  refine c.liftV [y, x] [z] (isP_APC c.hP (by simp [Ne.symm hxy]) (by simp) (by simp [hxP, hyP]) (by simp [hzP])
      (by simp [hxz, hyz])) (fun e he => ?_) (fun e he => ?_) hx hy hxy ?_ ?_ (fun _ => ?_) (fun a ha => ?_)
    (fun b hb hbx hby => ?_) (Or.inl hxyF)
  · simp only [List.cons_append, List.nil_append, pedges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [Sym2.eq_swap]; exact hxyF
    · rw [Sym2.eq_swap]; exact c.Su_F (List.mem_singleton_self _)
  · simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton] at he; subst he; exact c.Tv_F hz
  · simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton]; exact ne_of_left hxv hxz
  · simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton]; exact ne_of_right hyv hyz
  · exact (mem_pedges_APC c.hd c.hl [y, x] [z]).mpr (Or.inl (by simp only [List.cons_append, List.nil_append, pedges, List.mem_cons]; left; exact Sym2.eq_swap))
  · rw [List.mem_singleton.mp ha]; simp only [List.cons_append, List.nil_append, pedges, List.mem_cons]; right; left; exact Sym2.eq_swap
  · rcases hTv b hb with rfl | rfl | rfl
    exacts [absurd rfl hbx, absurd rfl hby, by simp [pedges]]

/-- Claim 2, case where `xy` and `zy` are in `F`, with `y` of degree at most 4. -/
theorem claim2B2 (c : Cfg F u v P Su Tv) {x y z : V} (hx : x ∈ Tv) (hy : y ∈ Tv) (hz : z ∈ Tv) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hTv : ∀ t ∈ Tv, t = x ∨ t = y ∨ t = z) (hxyF : s(x, y) ∈ F)
    (hzyF : s(z, y) ∈ F) (hS : Su.length = 1 ∨ (Su.length = 3 ∧ ∀ a ∈ Su, deg (G1 F u v P) a = 5)) : False := by
  have hxv := c.tv_ne_v hx; have hyv := c.tv_ne_v hy; have hzv := c.tv_ne_v hz
  have hxu := c.tv_ne_u hx; have hyu := c.tv_ne_u hy; have hzu := c.tv_ne_u hz
  have hxP := c.Tv_out x hx; have hyP := c.Tv_out y hy; have hzP := c.Tv_out z hz
  have hCF : ∀ e ∈ pedges (v :: [x, y, z]), e ∈ F := fun e he => by
    simp only [List.cons_append, List.nil_append, pedges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [c.Tv_F hx, hxyF, by rw [Sym2.eq_swap]; exact hzyF]
  have hzC : s(z, v) ∉ pedges (v :: [x, y, z]) := by
    simp only [List.cons_append, List.nil_append, pedges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    rintro (h | h | h)
    exacts [ne_of_left hzv (Ne.symm hxz) h, ne_of_left (Ne.symm hxz) (Ne.symm hyz) h, ne_of_right (Ne.symm hyv) (Ne.symm hzv) h]
  have hyC : s(v, y) ∉ pedges (v :: [x, y, z]) := by
    simp only [List.cons_append, List.nil_append, pedges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    rintro (h | h | h)
    exacts [ne_of_right hyv (Ne.symm hxy) h, ne_of_left (Ne.symm hxv) (Ne.symm hyv) h, ne_of_left (Ne.symm hyv) (Ne.symm hzv) h]
  have hzyC : s(z, y) ∈ pedges (v :: [x, y, z]) := by
    simp only [List.cons_append, List.nil_append, pedges, List.mem_cons]; right; right; left; exact Sym2.eq_swap
  have hxC : s(v, x) ∈ pedges (v :: [x, y, z]) := by simp [pedges]
  have hEv : ∀ b ∈ Tv, b ≠ z → b ≠ y → s(v, b) ∈ pedges (v :: [x, y, z]) := fun b hb hbz hby => by
    rcases hTv b hb with rfl | rfl | rfl
    exacts [hxC, absurd rfl hby, absurd rfl hbz]
  have hnd : [x, y, z].Nodup := by simp [hxy, hxz, hyz]
  have hCP : ∀ t ∈ [x, y, z], t ∉ P := by simp [hxP, hyP, hzP]
  rcases hS with hS1 | ⟨hS3, hS5⟩
  · obtain ⟨u1, rfl⟩ : ∃ u1, Su = [u1] := List.length_eq_one_iff.mp hS1
    have hu1 : u1 ∈ [u1] := List.mem_singleton_self _
    by_cases hu1T : u1 ∈ Tv
    · rcases hTv u1 hu1T with rfl | rfl | rfl
      · exact c.claim2B2x hx hy hz hxy hxz hyz hTv hxyF rfl
      · refine c.liftV [x, u1] [z] (isP_APC c.hP (by simp [hxy]) (by simp) (by simp [hxP, hyP]) (by simp [hzP])
            (by simp [hxz, hyz])) (fun e he => ?_) (fun e he => ?_) hx hy hxy ?_ ?_ (fun _ => ?_) (fun a ha => ?_)
          (fun b hb hbx hby => ?_) (Or.inl hxyF)
        · simp only [List.cons_append, List.nil_append, pedges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hxyF
          · rw [Sym2.eq_swap]; exact c.Su_F hu1
        · simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton] at he; subst he; exact c.Tv_F hz
        · simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton]; exact ne_of_left hxv hxz
        · simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton]; exact ne_of_right hyv hyz
        · exact (mem_pedges_APC c.hd c.hl [x, u1] [z]).mpr (Or.inl (by simp [pedges]))
        · rw [List.mem_singleton.mp ha]; simp only [List.cons_append, List.nil_append, pedges, List.mem_cons]; right; left; exact Sym2.eq_swap
        · rcases hTv b hb with rfl | rfl | rfl
          exacts [absurd rfl hbx, absurd rfl hby, by simp [pedges]]
      · exact c.claim2B2x hz hy hx (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) (fun t ht => by
          rcases hTv t ht with h | h | h
          exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl h]) hzyF rfl
    · have hu1P := c.Su_out u1 hu1
      refine c.liftV [u1] [x, y, z] (isP_APC c.hP (by simp) hnd (by simp [hu1P]) hCP
          (by intro t ht; simp at ht; subst ht; intro h; exact hu1T (by
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl <;> assumption)))
        (fun e he => ?_) hCF hz hy (Ne.symm hyz) hzC hyC
        (fun _ => (mem_pedges_APC c.hd c.hl [u1] [x, y, z]).mpr (Or.inr (Or.inr hzyC)))
        (fun a ha => ?_) hEv (Or.inl hzyF)
      · simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton] at he; subst he; rw [Sym2.eq_swap]; exact c.Su_F hu1
      · rw [List.mem_singleton.mp ha]; simp only [List.cons_append, List.nil_append, pedges, List.mem_singleton]; exact Sym2.eq_swap
  · have hST : ∀ a ∈ Su, a ∉ Tv := fun a ha => c.su_not_tv ha (hS5 a ha)
    have mB : ∀ e, e ∈ pedges (P ++ [x, y, z]) ↔ _ := fun e => mem_pedges_APC (e := e) c.hd c.hl [] [x, y, z]
    have haB : ∀ a ∈ Su, a ∉ [x, y, z] := fun a ha h => hST a ha (by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> assumption)
    refine c.closeUL hS3 (B := [x, y, z]) (x := z) (y := y)
      (fun a ha => isP_APC c.hP (A := [a]) (by simp) hnd (by simp [c.Su_out a ha]) hCP
        (by intro t ht; simp at ht; subst ht; exact haB t ha))
      (fun e he => ?_) (by rw [Sym2.eq_swap]; exact c.Tv_F hz) (c.Tv_F hy) (Ne.symm hyz) hzu hyu hzv hyv ?_ ?_
      (fun _ => (mB _).mpr (Or.inr (Or.inr hzyC))) (fun f hf hv => ?_) (fun a ha => ?_) (Or.inl hzyF)
      (fun a ha => ?_)
    · rcases (mB e).mp he with h | h | h
      · simp [pedges] at h
      · exact c.hPF e h
      · exact hCF e h
    · rw [mB]; rintro (h | h | h)
      · simp [pedges] at h
      · exact c.not_pedges_of hzP h
      · exact hzC h
    · rw [mB]; rintro (h | h | h)
      · simp [pedges] at h
      · exact c.not_pedges_of' hyP h
      · exact hyC h
    · rcases c.edge_v hf hv with h | ⟨b, hb, rfl⟩
      · exact Or.inl ((mB _).mpr (Or.inr (Or.inl h)))
      · by_cases hbz : b = z
        · subst hbz; exact Or.inr (Or.inl Sym2.eq_swap)
        by_cases hby : b = y
        · subst hby; exact Or.inr (Or.inr rfl)
        exact Or.inl ((mB _).mpr (Or.inr (Or.inr (hEv b hb hbz hby))))
    · rw [mB]; rintro (h | h | h)
      · simp [pedges] at h
      · exact c.not_pedges_of' (c.Su_out a ha) h
      · simp only [List.cons_append, List.nil_append, pedges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        exacts [ne_of_left c.huv (Ne.symm hxu) h, ne_of_left (Ne.symm hxu) (Ne.symm hyu) h,
          ne_of_left (Ne.symm hyu) (Ne.symm hzu) h]
    · rw [c.deg_E0 (c.Su_out a ha) (hST a ha) (haB a ha)]
      exact hS5 a ha

/-- Claim 2 when a neighbor of `v` outside `P` does not have degree 5 in `G1`. -/
theorem claim2B (c : Cfg F u v P Su Tv) (hT3 : Tv.length = 3) {y : V} (hy : y ∈ Tv)
    (hy5 : deg (G1 F u v P) y ≠ 5)
    (hS : Su.length = 1 ∨ (Su.length = 3 ∧ ∀ a ∈ Su, deg (G1 F u v P) a = 5)) : False := by
  have hy4 : deg (G1 F u v P) y ≤ 4 := by
    have := c.deg_G1 (c.Tv_out y hy); have := c.h.ok.2.1 y
    simp only [hy, if_true] at *; split_ifs at * <;> omega
  obtain ⟨t1, t2, t3, hT⟩ : ∃ t1 t2 t3, Tv = [t1, t2, t3] := by
    rcases Tv with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at hT3; exact ⟨a, b, d, rfl⟩
  have hn := c.nTv
  rw [hT] at hn hy
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨h12, h13⟩, h23, -⟩ := hn
  have m1 : t1 ∈ Tv := by rw [hT]; simp
  have m2 : t2 ∈ Tv := by rw [hT]; simp
  have m3 : t3 ∈ Tv := by rw [hT]; simp
  have hall : ∀ t ∈ Tv, t = t1 ∨ t = t2 ∨ t = t3 := fun t ht => by rw [hT] at ht; simpa using ht
  -- `x` and `z` are the other two
  have main : ∀ x z, x ∈ Tv → z ∈ Tv → x ≠ y → x ≠ z → y ≠ z → (∀ t ∈ Tv, t = x ∨ t = y ∨ t = z) → False := by
    intro x z hx hz hxy hxz hyz hTv
    have hy' : y ∈ Tv := by rw [hT]; simpa using hy
    by_cases hxyF : s(x, y) ∈ F
    · by_cases hzyF : s(z, y) ∈ F
      · exact c.claim2B2 hx hy' hz hxy hxz hyz hTv hxyF hzyF hS
      · exact c.claim2B1 hz hy' hx (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) (fun t ht => by
          rcases hTv t ht with h | h | h
          exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl h]) hy4 hzyF hS
    · exact c.claim2B1 hx hy' hz hxy hxz hyz hTv hy4 hxyF hS
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact main t2 t3 m2 m3 (Ne.symm h12) h23 h13 (fun t ht => by
      rcases hall t ht with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)])
  · exact main t1 t3 m1 m3 h12 h13 h23 hall
  · exact main t1 t2 m1 m2 h13 h12 (Ne.symm h23) (fun t ht => by
      rcases hall t ht with h | h | h
      exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)])

/-- Claim 2 of Chu, Fan and Liu: with `|Su| ≤ |Tv|`, it cannot be that `|Su| = 1`, nor that `|Su| = 3` with all
its vertices of degree 5 in `G1`. -/
theorem claim2 (c : Cfg F u v P Su Tv) (hST : Su.length ≤ Tv.length)
    (hS : Su.length = 1 ∨ (Su.length = 3 ∧ ∀ a ∈ Su, deg (G1 F u v P) a = 5)) : False := by
  rcases c.lv with hT1 | hT3
  · have hS1 : Su.length = 1 := by rcases c.lu with h | h <;> omega
    exact c.claim1 hS1 hT1
  · by_cases hT5 : ∀ z ∈ Tv, deg (G1 F u v P) z = 5
    · exact c.claim2A hT3 hT5 hS
    · push_neg at hT5
      obtain ⟨y, hy, hy5⟩ := hT5
      exact c.claim2B hT3 hy hy5 hS

end Cfg

end LeanAportes.GallaiTwoDegenerate
