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

public import LeanAportes.GallaiMaxDegreeSix.CaseFourTriangle

@[expose] public section

/-! # Lemma 3.1 of Chu, Fan and Liu, Case 4: `S = T` -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma mem_list_of_vs_k5 {p q r s t x : V} (h5 : D5 p q r s t) (hx : x ∈ vs (k5 p q r s t)) :
    x ∈ [p, q, r, s, t] := by
  obtain ⟨e, he, hxe⟩ := mem_vs.mp hx
  obtain ⟨x', hx', y', hy', -, rfl⟩ := (mem_k5_iff h5).mp he
  rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> assumption

lemma four_k5 {p q r s t x : V} (h5 : D5 p q r s t) (hx : x ∈ vs (k5 p q r s t)) :
    4 ≤ deg (k5 p q r s t) x := by
  have hxl := mem_list_of_vs_k5 h5 hx
  obtain ⟨y, hyl, hxy⟩ : ∃ y ∈ [p, q, r, s, t], x ≠ y := by
    by_cases h : x = p
    · exact ⟨q, by simp, h ▸ h5.uv⟩
    · exact ⟨p, by simp, h⟩
  obtain ⟨c₁, d₁, e₁, hperm⟩ := canon h5 hxl hyl hxy
  obtain ⟨h5', heq⟩ := k5_perm h5 hperm
  rw [heq]
  exact deg_ge4 h5'.vx h5'.vy h5'.vz h5'.xy h5'.xz h5'.yz (by simp [k5]) (by simp [k5]) (by simp [k5])
    (by simp [k5])

lemma four_k5m {p q x y z : V} (h5 : D5 p q x y z) : 4 ≤ deg (k5m p q x y z) x :=
  deg_ge4 h5.uv h5.uy h5.uz h5.vy h5.vz h5.yz (by simp [k5m, Sym2.eq_swap]) (by simp [k5m, Sym2.eq_swap])
    (by simp [k5m]) (by simp [k5m])

lemma four_k5m_mem {p q x y z t : V} (h5 : D5 p q x y z) (ht : t ∈ vs (k5m p q x y z)) (htp : t ≠ p)
    (htq : t ≠ q) : 4 ≤ deg (k5m p q x y z) t := by
  have := mem_vs_k5m ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl htp
  · exact four_k5m h5
  · rw [← k5m_swap_xy]
    exact four_k5m ⟨h5.uv, h5.uy, h5.ux, h5.uz, h5.vy, h5.vx, h5.vz, h5.xy.symm, h5.yz, h5.xz⟩
  · exact absurd rfl htq
  · rw [← k5m_swap_xz]
    exact four_k5m ⟨h5.uv, h5.uz, h5.uy, h5.ux, h5.vz, h5.vy, h5.vx, h5.yz.symm, h5.xz.symm, h5.xy.symm⟩

/-- In a K5 or a K5 minus an edge, among three pairwise adjacent vertices there are two of degree 4. -/
lemma two_four {K : Finset (Sym2 V)} (hK : IsK5m K ∨ IsK5 K) {a b d : V} (hab : s(a, b) ∈ K)
    (hbd : s(b, d) ∈ K) (hda : s(d, a) ∈ K) (hab' : a ≠ b) (hbd' : b ≠ d) (hda' : d ≠ a) :
    (4 ≤ deg K a ∧ 4 ≤ deg K b) ∨ (4 ≤ deg K b ∧ 4 ≤ deg K d) ∨ (4 ≤ deg K d ∧ 4 ≤ deg K a) := by
  have hva : a ∈ vs K := mem_vs.mpr ⟨_, hab, Sym2.mem_mk_left a b⟩
  have hvb : b ∈ vs K := mem_vs.mpr ⟨_, hab, Sym2.mem_mk_right a b⟩
  have hvd : d ∈ vs K := mem_vs.mpr ⟨_, hbd, Sym2.mem_mk_right b d⟩
  rcases hK with ⟨p, q, x, y, z, h5, rfl⟩ | ⟨p, q, r, s, t, h5, rfl⟩
  · have hpq : ∀ m n : V, (m = p ∨ m = q) → (n = p ∨ n = q) → m ≠ n → s(m, n) ∉ k5m p q x y z := by
      intro m n hm hn hmn hmnK
      have hpq' : s(m, n) = s(p, q) := by
        rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
        · exact absurd rfl hmn
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hmn
      rw [hpq'] at hmnK
      have := h5.uv; have := h5.ux; have := h5.uy; have := h5.uz; have := h5.vx; have := h5.vy; have := h5.vz
      have := h5.xy; have := h5.xz; have := h5.yz
      simp only [k5m, Finset.mem_insert, Finset.mem_singleton] at hmnK
      rcases hmnK with h | h | h | h | h | h | h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 ‹_› | exact absurd h2 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2.symm ‹_›
    have g := fun t ht (h : ¬ (t = p ∨ t = q)) => four_k5m_mem h5 ht (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    by_cases ha : a = p ∨ a = q
    · have hb : ¬ (b = p ∨ b = q) := fun hb => hpq a b ha hb hab' hab
      have hd : ¬ (d = p ∨ d = q) := fun hd => hpq d a hd ha hda' hda
      exact Or.inr (Or.inl ⟨g b hvb hb, g d hvd hd⟩)
    · by_cases hb : b = p ∨ b = q
      · have hd : ¬ (d = p ∨ d = q) := fun hd => hpq b d hb hd hbd' hbd
        exact Or.inr (Or.inr ⟨g d hvd hd, g a hva ha⟩)
      · exact Or.inl ⟨g a hva ha, g b hvb hb⟩
  · exact Or.inl ⟨four_k5 h5 hva, four_k5 h5 hvb⟩

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma tv_sub (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) (hST : ∀ z ∈ Su, z ∈ Tv) :
    ∀ z ∈ Tv, z ∈ Su := by
  intro z hz
  by_contra hzS
  have := length_le_of_subset (l := z :: Su) (List.nodup_cons.mpr ⟨hzS, c.nSu⟩) (m := Tv) (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [hz, hST x hx])
  simp only [List.length_cons] at this; omega

set_option maxHeartbeats 2000000 in
/-- Case 4 when the component of `a` in `G1` is not a triangle. -/
theorem case4_core (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {a b d : V}
    (hSu : Su = [a, b, d]) (hST : ∀ z ∈ Su, z ∈ Tv) (hP3 : P.length ≤ 3)
    (hPuv : ∀ e ∈ pedges P, u ∈ e ∨ v ∈ e) (hK3 : ¬ IsK3 (cc (G1 F u v P) a)) : False := by
  have hTS := c.tv_sub hS3 hT3 hST
  have ha : a ∈ Su := by simp [hSu]
  have hb : b ∈ Su := by simp [hSu]
  have hd : d ∈ Su := by simp [hSu]
  have hn := c.nSu
  rw [hSu] at hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hn
  obtain ⟨⟨hab', had'⟩, hbd', -⟩ := hn
  have hda' : d ≠ a := Ne.symm had'
  have huv := c.huv
  have hau := c.su_ne_u ha; have hav := c.su_ne_v ha
  have hbu := c.su_ne_u hb; have hbv := c.su_ne_v hb
  have hdu := c.su_ne_u hd; have hdv := c.su_ne_v hd
  have haP := c.Su_out a ha; have hbP := c.Su_out b hb; have hdP := c.Su_out d hd
  have fab := c.adjS hS3 hT3 ha hb hab' (c.deg_G1_both ha (hST a ha))
  have fbd := c.adjS hS3 hT3 hb hd hbd' (c.deg_G1_both hb (hST b hb))
  have fda := c.adjS hS3 hT3 hd ha hda' (c.deg_G1_both hd (hST d hd))
  have inG : ∀ x y, s(x, y) ∈ F → x ∉ P → x ≠ u → x ≠ v → y ≠ u → y ≠ v → s(x, y) ∈ G1 F u v P :=
    fun x y h hxP hxu hxv hyu hyv => mem_G1.mpr ⟨h, c.not_pedges_of hxP,
      fun h' => by rcases Sym2.mem_iff.mp h' with h' | h'; exacts [hxu h'.symm, hyu h'.symm],
      fun h' => by rcases Sym2.mem_iff.mp h' with h' | h'; exacts [hxv h'.symm, hyv h'.symm]⟩
  have gab := inG a b fab haP hau hav hbu hbv
  have gbd := inG b d fbd hbP hbu hbv hdu hdv
  have gda := inG d a fda hdP hdu hdv hau hav
  set G := G1 F u v P with hG
  set K := cc G a with hK
  have kab : s(a, b) ∈ K := edge_mem_comp gab (Sym2.mem_mk_left a b) (SimpleGraph.Reachable.refl a)
  have kbd : s(b, d) ∈ K := edge_mem_comp gbd (Sym2.mem_mk_left b d) (reach_of_edge gab)
  have kda : s(d, a) ∈ K := edge_mem_comp gda (Sym2.mem_mk_right d a) (SimpleGraph.Reachable.refl a)
  have six : ∀ t ∈ Su, 4 ≤ deg K t → deg F t = 6 := fun t ht h4 => by
    have h1 : deg F t = deg G t + (if t ∈ Su then 1 else 0) + (if t ∈ Tv then 1 else 0) :=
      c.deg_G1 (c.Su_out t ht)
    rw [if_pos ht, if_pos (hST t ht)] at h1
    have h2 : deg K t ≤ deg G t := deg_mono (comp_subset G a) t
    have h3 := c.h.ok.2.1 t
    omega
  by_cases hKg : Kg K
  · rcases hKg with h3 | hK5
    · exact hK3 h3
    · rcases two_four hK5 kab kbd kda hab' hbd' hda' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact c.h.ok.2.2 a b fab (six a ha h1) (six b hb h2)
      · exact c.h.ok.2.2 b d fbd (six b hb h1) (six d hd h2)
      · exact c.h.ok.2.2 d a fda (six d hd h1) (six a ha h2)
  -- `K` is not a K-graph: it is decomposed with the rest of its component
  obtain ⟨Y, D, hYG, hD, hl, hAY, hcl⟩ := c.h.comps_dec c.G1_ok c.G1_lt [a] fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact ⟨mem_vs.mpr ⟨_, gab, Sym2.mem_mk_left _ b⟩, hKg⟩
  have hKY : K ⊆ Y := hcl a (hAY a (by simp))
  have hu : u ∉ vs Y := fun h => c.u_nvs (vs_mono hYG h)
  have hv : v ∉ vs Y := fun h => c.v_nvs (vs_mono hYG h)
  obtain ⟨P', hP'⟩ := c.P_cons
  have hl' : (b :: d :: P).getLast? = some v := by
    have := c.hl; rw [hP'] at this ⊢; simp only [List.getLast?_cons_cons]; exact this
  have hcycC : ∀ e ∈ cyc (a :: b :: d :: P),
      e = s(a, b) ∨ e = s(b, d) ∨ e = s(d, u) ∨ e ∈ pedges P ∨ e = s(v, a) := by
    intro e he
    rw [mem_cyc_wrap (P := b :: d :: P) rfl hl'] at he
    rw [hP'] at he ⊢
    simp only [pedges_cons_cons, List.mem_cons] at he
    tauto
  have hPc : ∀ e ∈ pedges P, e ∈ cyc (a :: b :: d :: P) := fun e he => by
    rw [mem_cyc_wrap (P := b :: d :: P) rfl hl']
    refine Or.inr (Or.inl ?_)
    rw [hP'] at he ⊢
    simp only [pedges_cons_cons, List.mem_cons]
    exact Or.inr (Or.inr he)
  have hdu_c : s(d, u) ∈ cyc (a :: b :: d :: P) := by
    rw [mem_cyc_wrap (P := b :: d :: P) rfl hl']
    refine Or.inr (Or.inl ?_)
    rw [hP']; simp [pedges_cons_cons]
  have hva_c : s(v, a) ∈ cyc (a :: b :: d :: P) :=
    (mem_cyc_wrap (P := b :: d :: P) rfl hl').mpr (Or.inr (Or.inr rfl))
  have hC : (a :: b :: d :: P).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hab', had', haP⟩, ⟨hbd', hbP⟩, hdP, c.hP.1⟩
  have hnotY : ∀ e, (u ∈ e ∨ v ∈ e) → e ∉ Y := fun e he heY => by
    rcases he with he | he
    exacts [hu (mem_vs.mpr ⟨e, heY, he⟩), hv (mem_vs.mpr ⟨e, heY, he⟩)]
  obtain ⟨H, D', hH, hlen, hmemH⟩ := tri_absorb hD (hKY kab) (hKY kbd) (hKY kda) hu hv huv hC c.hd c.hl hP3
    (fun e he h1 h2 => by
      rcases hcycC e he with rfl | rfl | rfl | heP | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact ⟨hnotY _ (Or.inl (Sym2.mem_mk_right d u)), by sne, by sne, by sne, by sne⟩
      · refine ⟨hnotY _ (hPuv e heP), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h
        · exact haP (mem_of_mem_pedges heP (Sym2.mem_mk_left a u))
        · exact hbP (mem_of_mem_pedges heP (Sym2.mem_mk_right u b))
        · exact hbP (mem_of_mem_pedges heP (Sym2.mem_mk_left b v))
        · exact hdP (mem_of_mem_pedges heP (Sym2.mem_mk_right v d))
      · exact ⟨hnotY _ (Or.inr (Sym2.mem_mk_left v a)), by sne, by sne, by sne, by sne⟩)
  have hcycH : ∀ e ∈ cyc (a :: b :: d :: P), e ∈ H := fun e h =>
    (hmemH e).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  refine c.h.no_red_G (G := G) (Y := G \ Y) (H := H) (D := D') (fun e he => ?_) hH
    ⟨s(a, u), (hmemH _).mpr (Or.inr (Or.inl rfl))⟩ (fun e he => ?_) ?_ c.G1_iso
  · rcases (hmemH e).mp he with h | rfl | rfl | rfl | rfl | h
    · exact c.G1_sub (hYG h)
    · rw [Sym2.eq_swap]; exact c.Su_F ha
    · exact c.Su_F hb
    · rw [Sym2.eq_swap]; exact c.Tv_F (hST b hb)
    · exact c.Tv_F (hST d hd)
    · rcases hcycC e h with rfl | rfl | rfl | heP | rfl
      · exact fab
      · exact fbd
      · rw [Sym2.eq_swap]; exact c.Su_F hd
      · exact c.hPF e heP
      · exact c.Tv_F (hST a ha)
  · obtain ⟨heF, heH⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨mem_G1.mpr ⟨heF, fun hP => heH (hcycH _ (hPc _ hP)), fun hue => ?_,
      fun hve => ?_⟩, fun hY => heH ((hmemH e).mpr (Or.inl hY))⟩
    · rcases c.edge_u heF hue with hP | ⟨z, hz, rfl⟩
      · exact heH (hcycH _ (hPc _ hP))
      · rw [hSu] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact heH ((hmemH _).mpr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact heH ((hmemH _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        · exact heH (hcycH _ (by rw [Sym2.eq_swap]; exact hdu_c))
    · rcases c.edge_v heF hve with hP | ⟨z, hz, rfl⟩
      · exact heH (hcycH _ (hPc _ hP))
      · have hz' := hTS z hz
        rw [hSu] at hz'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
        rcases hz' with rfl | rfl | rfl
        · exact heH (hcycH _ hva_c)
        · exact heH ((hmemH _).mpr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))))
        · exact heH ((hmemH _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · have := (split_closed hYG hcl : (vs G).card = (vs Y).card + (vs (G \ Y)).card)
    omega

lemma mem_three_of_card {K : Finset (Sym2 V)} (h3 : (vs K).card ≤ 3) {a b d t : V} (ha : a ∈ vs K)
    (hb : b ∈ vs K) (hd : d ∈ vs K) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ht : t ∈ vs K) :
    t = a ∨ t = b ∨ t = d := by
  by_contra hn
  simp only [not_or] at hn
  have hsub : ({a, b, d, t} : Finset V) ⊆ vs K := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, d, t} : Finset V).card = 4 :=
    Finset.card_eq_four.mpr ⟨a, b, d, t, hab, had, Ne.symm hn.1, hbd, Ne.symm hn.2.1, Ne.symm hn.2.2, rfl⟩
  have := Finset.card_le_card hsub
  omega

set_option maxHeartbeats 2000000 in
/-- Case 4: `S = T`. -/
theorem case4 (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) (hST : ∀ z ∈ Su, z ∈ Tv) :
    False := by
  obtain ⟨a, b, d, rfl⟩ := perm_three hS3
  have hTS := c.tv_sub hS3 hT3 hST
  have ha : a ∈ [a, b, d] := by simp
  have hb : b ∈ [a, b, d] := by simp
  have hd : d ∈ [a, b, d] := by simp
  have hn := c.nSu
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hn
  obtain ⟨⟨hab', had'⟩, hbd', -⟩ := hn
  have hda' : d ≠ a := Ne.symm had'
  have huv := c.huv
  have hau := c.su_ne_u ha; have hav := c.su_ne_v ha
  have hbu := c.su_ne_u hb; have hbv := c.su_ne_v hb
  have hdu := c.su_ne_u hd; have hdv := c.su_ne_v hd
  have haP := c.Su_out a ha; have hbP := c.Su_out b hb; have hdP := c.Su_out d hd
  have fab := c.adjS hS3 hT3 ha hb hab' (c.deg_G1_both ha (hST a ha))
  have fbd := c.adjS hS3 hT3 hb hd hbd' (c.deg_G1_both hb (hST b hb))
  have fda := c.adjS hS3 hT3 hd ha hda' (c.deg_G1_both hd (hST d hd))
  -- `P` has at most three vertices
  have hP3 : P.length ≤ 3 := by
    have := c.short [u, a, v] ⟨by simp [hau.symm, huv, hav], by simp⟩ rfl rfl (fun e he => by
      simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact c.Su_F ha
      · rw [Sym2.eq_swap]; exact c.Tv_F (hST a ha))
    simpa using this
  obtain ⟨P', hP'⟩ := c.P_cons
  have hshape : P = [u, v] ∨ ∃ w, P = [u, w, v] := by
    have hl := c.hl; have h2 := c.hP.2
    rw [hP'] at hl h2 hP3 ⊢
    rcases P' with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · simp at h2
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
      exact Or.inl (by rw [hl])
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
      exact Or.inr ⟨x, by rw [hl]⟩
    · simp only [List.length_cons] at hP3; omega
  have hG : ∀ x y, s(x, y) ∈ F → x ∉ P → x ≠ u → x ≠ v → y ≠ u → y ≠ v → s(x, y) ∈ G1 F u v P :=
    fun x y h hxP hxu hxv hyu hyv => mem_G1.mpr ⟨h, c.not_pedges_of hxP,
      fun h' => by rcases Sym2.mem_iff.mp h' with h' | h'; exacts [hxu h'.symm, hyu h'.symm],
      fun h' => by rcases Sym2.mem_iff.mp h' with h' | h'; exacts [hxv h'.symm, hyv h'.symm]⟩
  have gab := hG a b fab haP hau hav hbu hbv
  have gda := hG d a fda hdP hdu hdv hau hav
  have kab : s(a, b) ∈ cc (G1 F u v P) a := edge_mem_comp gab (Sym2.mem_mk_left a b) (SimpleGraph.Reachable.refl a)
  have kda : s(d, a) ∈ cc (G1 F u v P) a := edge_mem_comp gda (Sym2.mem_mk_right d a) (SimpleGraph.Reachable.refl a)
  have hva : a ∈ vs (cc (G1 F u v P) a) := mem_vs.mpr ⟨_, kab, Sym2.mem_mk_left a b⟩
  have hvb : b ∈ vs (cc (G1 F u v P) a) := mem_vs.mpr ⟨_, kab, Sym2.mem_mk_right a b⟩
  have hvd : d ∈ vs (cc (G1 F u v P) a) := mem_vs.mpr ⟨_, kda, Sym2.mem_mk_left d a⟩
  refine c.case4_core hS3 hT3 rfl hST hP3 ?_ ?_
  · intro e he
    rcases hshape with h | ⟨w, h⟩ <;> rw [h] at he <;>
      simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at he
    · subst he; exact Or.inl (Sym2.mem_mk_left u v)
    · rcases he with rfl | rfl
      · exact Or.inl (Sym2.mem_mk_left u w)
      · exact Or.inr (Sym2.mem_mk_right w v)
  intro hK3
  have hcard := hK3.card_le
  rcases hshape with hPuv | ⟨w, hPw⟩
  · -- `P = uv`: `F` is K5
    have h5 : D5 u v a b d := ⟨huv, hau.symm, hbu.symm, hdu.symm, hav.symm, hbv.symm, hdv.symm, hab', had', hbd'⟩
    have hKF : k5 u v a b d ⊆ F := fun e he => by
      simp only [k5, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c.hPF _ (by rw [hPuv]; simp [pedges_cons_cons])
      · exact c.Su_F ha
      · exact c.Su_F hb
      · exact c.Su_F hd
      · exact c.Tv_F (hST a ha)
      · exact c.Tv_F (hST b hb)
      · exact c.Tv_F (hST d hd)
      · exact fab
      · rw [Sym2.eq_swap]; exact fda
      · exact fbd
    have hclos : ∀ x ∈ vs (k5 u v a b d), ∀ f ∈ F, x ∈ f → f ∈ k5 u v a b d := by
      intro x hx f hf hxf
      have hk : ∀ y z, y ∈ [u, v, a, b, d] → z ∈ [u, v, a, b, d] → y ≠ z → s(y, z) ∈ k5 u v a b d :=
        fun y z hy hz hyz => (mem_k5_iff h5).mpr ⟨y, hy, z, hz, hyz, rfl⟩
      induction f using Sym2.ind with
      | h p q =>
      have hpq : p ≠ q := fun e => c.h.ok.1 _ hf (by rw [e]; exact Sym2.mk_isDiag_iff.mpr rfl)
      by_cases hu' : u ∈ s(p, q)
      · rcases c.edge_u hf hu' with hP | ⟨z, hz, he⟩
        · rw [hPuv] at hP
          simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at hP
          rw [hP]; exact hk u v (by simp) (by simp) huv
        · rw [he]; exact hk u z (by simp) (by simp at hz ⊢; tauto) (fun e => by subst e; simp at hz; tauto)
      by_cases hv' : v ∈ s(p, q)
      · rcases c.edge_v hf hv' with hP | ⟨z, hz, he⟩
        · rw [hPuv] at hP
          simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at hP
          rw [hP]; exact hk u v (by simp) (by simp) huv
        · have hz' := hTS z hz
          rw [he]; exact hk v z (by simp) (by simp at hz' ⊢; tauto) (fun e => by subst e; simp at hz'; tauto)
      have hgf : s(p, q) ∈ G1 F u v P := mem_G1.mpr ⟨hf, fun h' => by
        rw [hPuv] at h'
        simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at h'
        rw [h'] at hu'; exact hu' (Sym2.mem_mk_left u v), hu', hv'⟩
      have hxl := mem_list_of_vs_k5 h5 hx
      have hreach : (gr (G1 F u v P)).Reachable a x := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxl
        rcases hxl with rfl | rfl | rfl | rfl | rfl
        · exact absurd hxf hu'
        · exact absurd hxf hv'
        · exact SimpleGraph.Reachable.refl _
        · exact reach_of_edge gab
        · exact (reach_of_edge gda).symm
      have hfK := edge_mem_comp hgf hxf hreach
      have hpK : p ∈ vs (cc (G1 F u v P) a) := mem_vs.mpr ⟨_, hfK, Sym2.mem_mk_left p q⟩
      have hqK : q ∈ vs (cc (G1 F u v P) a) := mem_vs.mpr ⟨_, hfK, Sym2.mem_mk_right p q⟩
      have hp3 := mem_three_of_card hcard hva hvb hvd hab' had' hbd' hpK
      have hq3 := mem_three_of_card hcard hva hvb hvd hab' had' hbd' hqK
      exact hk p q (by simp; tauto) (by simp; tauto) hpq
    have hsub : F ⊆ k5 u v a b d := by
      intro f hf
      by_contra hfK
      have htv : f.out.1 ∈ vs (F \ k5 u v a b d) :=
        mem_vs.mpr ⟨f, Finset.mem_sdiff.mpr ⟨hf, hfK⟩, Sym2.out_fst_mem f⟩
      obtain ⟨w, hw1, hw2⟩ := touch c.h.conn hKF ⟨s(u, v), by simp [k5]⟩ htv
      obtain ⟨g, hg, hwg⟩ := mem_vs.mp hw1
      obtain ⟨hgF, hgK⟩ := Finset.mem_sdiff.mp (comp_subset _ _ hg)
      exact hgK (hclos w hw2 g hgF hwg)
    exact c.h.nk (Or.inr (Or.inr ⟨u, v, a, b, d, h5, Finset.Subset.antisymm hsub hKF⟩))
  · -- `P = uwv`: `w` is a neighbor of `a`, and the component of `a` has four vertices
    subst hPw
    have hPn := c.hP.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hPn
    obtain ⟨⟨huw, -⟩, hwv⟩ := hPn
    have haw : a ≠ w := fun e => haP (by simp [e])
    have hbw : b ≠ w := fun e => hbP (by simp [e])
    have hdw : d ≠ w := fun e => hdP (by simp [e])
    have c' : Cfg F u v [u, b, v] [a, d, w] [a, d, w] :=
      { h := c.h
        hP := ⟨by simp [hbu.symm, huv, hbv], by simp⟩
        hd := rfl
        hl := rfl
        hPF := fun e he => by
          simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact c.Su_F hb
          · rw [Sym2.eq_swap]; exact c.Tv_F (hST b hb)
        short := fun Q hQ h1 h2 h3 => by have := c.short Q hQ h1 h2 h3; simpa using this
        nSu := by simp [had', haw, hdw]
        nTv := by simp [had', haw, hdw]
        eu := fun z => by
          rw [c.eu z]
          simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false,
            Sym2.eq_iff]
          constructor <;> intro h <;> aesop
        ev := fun z => by
          rw [c.ev z]
          have hTv : z ∈ Tv ↔ z = a ∨ z = b ∨ z = d := ⟨fun h => by simpa using hTS z h,
            fun h => hST z (by simpa using h)⟩
          rw [hTv]
          simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false,
            Sym2.eq_iff]
          constructor <;> intro h <;> aesop
        Su_out := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
          rcases hz with rfl | rfl | rfl <;> aesop
        Tv_out := fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
          rcases hz with rfl | rfl | rfl <;> aesop
        lu := Or.inr rfl
        lv := Or.inr rfl }
    have faw := c'.adjS rfl rfl (by simp : a ∈ [a, d, w]) (by simp : w ∈ [a, d, w]) haw
      (c'.deg_G1_both (by simp) (by simp))
    have gaw := hG a w faw haP hau hav (fun e => huw e.symm) hwv.1
    have kaw : s(a, w) ∈ cc (G1 F u v [u, w, v]) a :=
      edge_mem_comp gaw (Sym2.mem_mk_left a w) (SimpleGraph.Reachable.refl a)
    have hvw : w ∈ vs (cc (G1 F u v [u, w, v]) a) := mem_vs.mpr ⟨_, kaw, Sym2.mem_mk_right a w⟩
    rcases mem_three_of_card hcard hva hvb hvd hab' had' hbd' hvw with h | h | h
    exacts [haw h.symm, hbw h.symm, hdw h.symm]

end Cfg

end LeanAportes.GallaiTwoDegenerate
