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

public import LeanAportes.GallaiMaxDegreeSix.LemmaThreeOne

@[expose] public section

/-! # Theorem 3.2 of Chu, Fan and Liu, in edge-list form -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An end of a shortest path has no chords to the path. -/
lemma head_out {F : Finset (Sym2 V)} {P : List V} {u v z : V} (hP : IsP P) (hd : P.head? = some u)
    (hl : P.getLast? = some v)
    (short : ∀ Q : List V, IsP Q → Q.head? = some u → Q.getLast? = some v → (∀ e ∈ pedges Q, e ∈ F) →
      P.length ≤ Q.length)
    (hPF : ∀ e ∈ pedges P, e ∈ F) (hz : s(u, z) ∈ F) (hzP : s(u, z) ∉ pedges P) (hzu : z ≠ u) : z ∉ P := by
  intro hzin
  obtain ⟨P', rfl⟩ : ∃ P', P = u :: P' := by
    rcases P with _ | ⟨a, P'⟩
    · simp at hd
    · simp only [List.head?_cons, Option.some.injEq] at hd; exact ⟨P', by rw [hd]⟩
  have hz' : z ∈ P' := by
    rcases List.mem_cons.mp hzin with h | h
    exacts [absurd h hzu, h]
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hz'
  have hL : L ≠ [] := by
    rintro rfl; exact hzP (by simp)
  have hn := hP.1
  rw [List.nodup_cons] at hn
  have hQ : IsP (u :: z :: R) := by
    refine ⟨List.nodup_cons.mpr ⟨fun h => hn.1 (List.mem_append_right _ h), hn.2.sublist
      (List.sublist_append_right L (z :: R))⟩, by simp⟩
  have hQl : (u :: z :: R).getLast? = some v := by
    rw [show u :: (L ++ z :: R) = (u :: L) ++ (z :: R) from rfl,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
    rw [List.getLast?_cons_cons]; exact hl
  have hQF : ∀ e ∈ pedges (u :: z :: R), e ∈ F := fun e he => by
    rw [pedges_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hz
    · refine hPF e ?_
      rw [show u :: (L ++ z :: R) = (u :: L) ++ z :: R from rfl, pedges_append_single, List.mem_append]
      exact Or.inr he
  have := short _ hQ rfl hQl hQF
  have hL1 : 1 ≤ L.length := List.length_pos_iff.mpr hL
  simp only [List.length_cons, List.length_append] at this
  omega

lemma end_count {F : Finset (Sym2 V)} {P : List V} {u : V} (hP : IsP P) (hd : P.head? = some u)
    (hPF : ∀ e ∈ pedges P, e ∈ F) : ((nb F u).filter fun z => s(u, z) ∈ pedges P).card = 1 := by
  obtain ⟨x, R, rfl⟩ : ∃ x R, P = u :: x :: R := by
    rcases P with _ | ⟨a, _ | ⟨x, R⟩⟩
    · simp at hd
    · have := hP.2; simp at this
    · simp only [List.head?_cons, Option.some.injEq] at hd; exact ⟨x, R, by rw [hd]⟩
  have hn := hP.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  rw [Finset.card_eq_one]
  refine ⟨x, Finset.ext fun z => ?_⟩
  simp only [Finset.mem_filter, mem_nb, Finset.mem_singleton, pedges_cons_cons, List.mem_cons]
  constructor
  · rintro ⟨-, h | h⟩
    · rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h, absurd h hn.1.1]
    · exact absurd (mem_of_mem_pedges h (Sym2.mem_mk_left u z)) (by simp [hn.1.1, hn.1.2])
  · rintro rfl
    exact ⟨hPF _ (by simp), Or.inl rfl⟩

lemma mem_pedges_reverse {P : List V} {e : Sym2 V} : e ∈ pedges P.reverse ↔ e ∈ pedges P := by
  rw [pedges_reverse, List.mem_reverse]

/-- On the side of an end of degree 2 or 4 of a shortest path, 1 or 3 edges leave outside the path. -/
lemma side {F : Finset (Sym2 V)} {P : List V} {u v : V} (hloop : ∀ x, s(x, x) ∉ F) (hP : IsP P)
    (hd : P.head? = some u) (hl : P.getLast? = some v)
    (short : ∀ Q : List V, IsP Q → Q.head? = some u → Q.getLast? = some v → (∀ e ∈ pedges Q, e ∈ F) →
      P.length ≤ Q.length)
    (hPF : ∀ e ∈ pedges P, e ∈ F) (hdeg : deg F u = 2 ∨ deg F u = 4) :
    ∃ Su : List V, Su.Nodup ∧ (∀ z, s(u, z) ∈ F ↔ s(u, z) ∈ pedges P ∨ z ∈ Su) ∧ (∀ z ∈ Su, z ∉ P) ∧
      (Su.length = 1 ∨ Su.length = 3) := by
  refine ⟨((nb F u).filter fun z => s(u, z) ∉ pedges P).toList, Finset.nodup_toList _, fun z => ?_,
    fun z hz => ?_, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_filter, mem_nb]
    constructor
    · intro hz
      by_cases h : s(u, z) ∈ pedges P
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    · rintro (h | ⟨h, -⟩)
      exacts [hPF _ h, h]
  · rw [Finset.mem_toList, Finset.mem_filter, mem_nb] at hz
    refine head_out hP hd hl short hPF hz.1 hz.2 fun e => ?_
    subst e; exact hloop _ hz.1
  · rw [Finset.length_toList]
    have h1 := end_count (F := F) hP hd hPF
    have h2 := Finset.card_filter_add_card_filter_not (s := nb F u) (fun z => s(u, z) ∈ pedges P)
    rw [← deg_eq_card_nb] at h2
    omega

namespace MinCE6

variable {F : Finset (Sym2 V)}

lemma hloop (h : MinCE6 F) : ∀ x, s(x, x) ∉ F := fun _ hx => h.ok.1 _ hx (Sym2.mk_isDiag_iff.mpr rfl)

/-- Two distinct vertices of degree 2 or 4 give a configuration. -/
theorem cfg (h : MinCE6 F) {u v : V} (huv : u ≠ v) (hu : u ∈ vs F) (hv : v ∈ vs F)
    (hdu : deg F u = 2 ∨ deg F u = 4) (hdv : deg F v = 2 ∨ deg F v = 4) : ∃ P Su Tv, Cfg F u v P Su Tv := by
  obtain ⟨P, hPn, hd, hl, hPF, hlen⟩ := exists_shortest (h.conn u hu v hv)
  have hP : IsP P := by
    refine ⟨hPn, ?_⟩
    rcases P with _ | ⟨a, _ | ⟨b, R⟩⟩
    · simp at hd
    · simp at hd hl; exact absurd (hd.symm.trans hl) huv
    · simp
  have short : ∀ Q : List V, IsP Q → Q.head? = some u → Q.getLast? = some v → (∀ e ∈ pedges Q, e ∈ F) →
      P.length ≤ Q.length := by
    intro Q hQ h1 h2 h3
    obtain ⟨w, hw⟩ := exists_walk_of_list Q u v hQ.1 h1 h2 h3
    have := SimpleGraph.dist_le w
    omega
  obtain ⟨Su, hSn, heu, hSo, hSl⟩ := side h.hloop hP hd hl short hPF hdu
  have hdr : P.reverse.head? = some v := by rw [List.head?_reverse]; exact hl
  have hlr : P.reverse.getLast? = some u := by rw [List.getLast?_reverse]; exact hd
  have shortr : ∀ Q : List V, IsP Q → Q.head? = some v → Q.getLast? = some u → (∀ e ∈ pedges Q, e ∈ F) →
      P.reverse.length ≤ Q.length := by
    intro Q hQ h1 h2 h3
    have := short Q.reverse hQ.reverse (by rw [List.head?_reverse]; exact h2)
      (by rw [List.getLast?_reverse]; exact h1) (fun e he => h3 e (mem_pedges_reverse.mp he))
    simpa using this
  obtain ⟨Tv, hTn, hev, hTo, hTl⟩ := side h.hloop hP.reverse hdr hlr shortr
    (fun e he => hPF e (mem_pedges_reverse.mp he)) hdv
  exact ⟨P, Su, Tv,
    { h := h, hP := hP, hd := hd, hl := hl, hPF := hPF, short := short, nSu := hSn, nTv := hTn, eu := heu
      ev := fun z => by rw [hev z, mem_pedges_reverse]
      Su_out := hSo
      Tv_out := fun z hz hzP => hTo z hz (List.mem_reverse.mpr hzP)
      lu := hSl, lv := hTl }⟩

/-- With at most one vertex of degree 2 or 4, the vertices of even degree form a forest (a star). -/
lemma evenForest (h : MinCE6 F)
    (hno : ∀ x y, x ≠ y → x ∈ vs F → y ∈ vs F → (deg F x = 2 ∨ deg F x = 4) → (deg F y = 2 ∨ deg F y = 4) →
      False) : EvenForest F := by
  intro X hX hXe
  have hlow : ∀ w ∈ X, deg F w ≠ 6 → deg F w = 2 ∨ deg F w = 4 := fun w hw h6 => by
    have := (hXe w hw).2; have := deg_pos_iff.mpr (hXe w hw).1; have := h.ok.2.1 w; omega
  by_cases h6 : ∃ x ∈ X, deg F x = 6
  · obtain ⟨x, hx, hx6⟩ := h6
    refine ⟨x, hx, Finset.card_le_one.mpr fun a ha b hb => ?_⟩
    rw [Finset.mem_filter] at ha hb
    have la := hlow a ha.1 fun h' => h.ok.2.2 x a ha.2 hx6 h'
    have lb := hlow b hb.1 fun h' => h.ok.2.2 x b hb.2 hx6 h'
    by_contra hab
    exact hno a b hab (hXe a ha.1).1 (hXe b hb.1).1 la lb
  · push_neg at h6
    obtain ⟨x, hx⟩ := hX
    refine ⟨x, hx, Finset.card_le_one.mpr fun a ha b hb => ?_⟩
    rw [Finset.mem_filter] at ha hb
    by_contra hab
    exact hno a b hab (hXe a ha.1).1 (hXe b hb.1).1 (hlow a ha.1 (h6 a ha.1)) (hlow b hb.1 (h6 b hb.1))

theorem final (h : MinCE6 F) : False := by
  by_cases hex : ∃ x y, x ≠ y ∧ x ∈ vs F ∧ y ∈ vs F ∧ (deg F x = 2 ∨ deg F x = 4) ∧ (deg F y = 2 ∨ deg F y = 4)
  · obtain ⟨x, y, hxy, hx, hy, hdx, hdy⟩ := hex
    obtain ⟨P, Su, Tv, c⟩ := h.cfg hxy hx hy hdx hdy
    exact c.lemma31
  · obtain ⟨D, hD, hlen⟩ := pyber F h.hloop (h.evenForest fun x y hxy hx hy hdx hdy =>
      hex ⟨x, y, hxy, hx, hy, hdx, hdy⟩)
    exact h.bad ⟨D, hD, by rw [Nat.le_div_iff_mul_le (by norm_num)]; omega⟩

end MinCE6

/-- **Theorem 3.2** (Chu, Fan and Liu), for connected graphs: with maximum degree at most 6 and the vertices of
degree 6 independent, `⌊n/2⌋` paths suffice, except for K3, K5 minus an edge and K5. -/
theorem cfl_gallai : ∀ n : ℕ, ∀ F : Finset (Sym2 V), F.card = n → Ok6 F → Conn F → Good F ∨ Kg F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hok hc
  by_contra hno
  simp only [not_or] at hno
  exact MinCE6.final ⟨hok, hc, hno.1, hno.2, fun G hG hokG hcG => ih _ (hn ▸ hG) G rfl hokG hcG⟩

end LeanAportes.GallaiTwoDegenerate
