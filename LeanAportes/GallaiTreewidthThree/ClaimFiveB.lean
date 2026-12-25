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

public import LeanAportes.GallaiTreewidthThree.LiftAtVertex

@[expose] public section

/-! # Claim 5, second part: a terminal of degree 3 and a non-adjacent vertex of degree at most 2

With `N(u) = {a, b, c}` and the neighbours of `u` forming a clique in the 3-tree, there are three cases: two
neighbours of `u` non-adjacent in `F` (lift at `u` between them); `N(u)` a clique of `F` with at most one common
neighbour with `v`; two common neighbours. In each case a path and a lifting at `u` contradict Lemma 2.10. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma pedges_cons_head {u a : V} {q : List V} (hq : q.head? = some a) : pedges (u :: q) = s(u, a) :: pedges q := by
  cases q with
  | nil => simp at hq
  | cons c q => simp at hq; subst hq; rfl

/-- The core of a path from a set `S` to the neighbourhood of `v`, avoiding `u` and `v`. -/
lemma core_path' {F : Finset (Sym2 V)} {u v : V} {S : Finset V} (hSv : v ∉ S)
    (hreach : ∃ a ∈ S, (gr (F.filter (u ∉ ·))).Reachable a v) (hnv : ∀ w ∈ S, w ≠ u)
    (hcomS : ∀ w w', w ∈ S → w ∈ nb F v → w' ∈ S → w' ∈ nb F v → w = w') :
    ∃ p a x, p.Nodup ∧ (∀ e ∈ pedges p, e ∈ F) ∧ p.head? = some a ∧ p.getLast? = some x ∧
      a ∈ S ∧ x ∈ nb F v ∧ u ∉ p ∧ v ∉ p ∧ (∀ w ∈ S, w ∈ p → w = a) ∧
      (∀ w ∈ nb F v, w ∈ p → w = x) ∧ (∀ w ∈ S, w ∈ nb F v → w = x) := by
  by_cases hcm : ∃ c, c ∈ S ∧ c ∈ nb F v
  · obtain ⟨c, hcS, hcv⟩ := hcm
    have hcv' : c ≠ v := fun h' => hSv (h' ▸ hcS)
    refine ⟨[c], c, c, by simp, by simp [pedges], rfl, rfl, hcS, hcv, by simp [Ne.symm (hnv c hcS)],
      by simp [Ne.symm hcv'], fun w _ hw => by simpa using hw, fun w _ hw => by simpa using hw,
      fun w hw hw' => hcomS w c hw hw' hcS hcv⟩
  · push Not at hcm
    obtain ⟨a, haS, hr⟩ := hreach
    have hav : a ≠ v := fun h' => hSv (h' ▸ haS)
    obtain ⟨w, hwv, hrw⟩ := reach_to_nbr hr hav
    have hwN : w ∈ nb F v := by
      rw [mem_nb, Sym2.eq_swap]; exact (Finset.mem_filter.mp hwv).1
    obtain ⟨p, s₀, t₀, hst⟩ := st_path (R := (F.filter (u ∉ ·)).filter (v ∉ ·)) (S := S) (T := nb F v) haS hwN hrw
    have hnot : ∀ w, w = u ∨ w = v → w ∉ p := by
      intro w hw hwp
      by_cases hp2 : 2 ≤ p.length
      · obtain ⟨e, he, hwe⟩ := exists_edge_of_mem hp2 hwp
        have h1 := Finset.mem_filter.mp (hst.edges e he)
        have h2 := Finset.mem_filter.mp h1.1
        rcases hw with rfl | rfl
        · exact h2.2 hwe
        · exact h1.2 hwe
      · obtain ⟨c, rfl⟩ : ∃ c, p = [c] := by
          match p, hst.ne, hp2 with
          | [c], _, _ => exact ⟨c, rfl⟩
          | _ :: _ :: _, _, h' => simp at h'
        have h1 := hst.head; have h2 := hst.last
        simp at h1 h2; subst h1; subst h2
        exact hcm _ hst.hs hst.ht
    refine ⟨p, s₀, t₀, hst.nodup, fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp (hst.edges e he)).1).1,
      hst.head, hst.last, hst.hs, hst.ht, hnot u (Or.inl rfl), hnot v (Or.inr rfl),
      fun w hw hwp => hst.onlyS w hwp hw, fun w hw hwp => hst.onlyT w hwp hw,
      fun w hw hw' => absurd hw' (hcm w hw)⟩

/-- A path that starts in `S`, touches `S` only at its start and contains all the edges of `v`. -/
lemma vpath {F : Finset (Sym2 V)} (hll : Loopless F) {u v : V} {S : Finset V} (hdv : deg F v ≤ 2)
    (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hSv : v ∉ S) (hnv : ∀ w ∈ S, w ≠ u)
    (hreach : ∃ a ∈ S, (gr (F.filter (u ∉ ·))).Reachable a v)
    (hcomS : ∀ w w', w ∈ S → w ∈ nb F v → w' ∈ S → w' ∈ nb F v → w = w') :
    ∃ q a, a ∈ S ∧ q.Nodup ∧ q.head? = some a ∧ (∀ e ∈ pedges q, e ∈ F) ∧
      (∀ f ∈ F, v ∈ f → f ∈ pedges q) ∧ u ∉ q ∧ v ∈ q ∧ (∀ w ∈ q, w ∈ S → w = a) := by
  obtain ⟨p, a, x, hnd, hpF, hha, hlx, haS, hx, hup, hvp, honlyS, honlyT, hcx⟩ :=
    core_path' hSv hreach hnv hcomS
  obtain ⟨q, hqnd, hqE, -, hqv, hql, hqw, hvq⟩ :=
    ext_front (p := p.reverse) hll (List.nodup_reverse.mpr hnd) (by rw [List.head?_reverse, hlx])
      (by simpa using hvp) (mem_nb.mp hx) hdv (fun w hw hwp => honlyT w hw (List.mem_reverse.mp hwp))
  refine ⟨q.reverse, a, haS, List.nodup_reverse.mpr hqnd, ?_, ?_, ?_, ?_, List.mem_reverse.mpr hvq, ?_⟩
  · rw [List.head?_reverse, hql, List.getLast?_reverse, hha]
  · intro e he
    rw [pedges_reverse, List.mem_reverse] at he
    rcases hqE e he with h' | h'
    · exact h'
    · rw [pedges_reverse, List.mem_reverse] at h'; exact hpF e h'
  · intro f hf hvf
    rw [pedges_reverse, List.mem_reverse]; exact hqv f hf hvf
  · intro h'
    rcases hqw u (List.mem_reverse.mp h') with h'' | h'' | h''
    · exact hup (List.mem_reverse.mp h'')
    · exact huv h''
    · exact hnuv (by rw [Sym2.eq_swap]; exact mem_nb.mp h'')
  · intro w hw hwS
    rcases hqw w (List.mem_reverse.mp hw) with h'' | h'' | h''
    · exact honlyS w hwS (List.mem_reverse.mp h'')
    · exact absurd (h'' ▸ hwS) hSv
    · have := hcx w hwS h''
      -- `w` is the common neighbour, which is the last vertex of `p`; it is in `S`, so it is its start
      subst this
      exact honlyS _ hwS (List.mem_of_getLast? hlx)

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Case (α): two non-adjacent neighbours `b`, `c` of `u`. -/
theorem alpha (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c : V} (hN : ∀ w ∈ nb F u, w = a ∨ w = b ∨ w = c) (ha : a ∈ nb F u) (hb : b ∈ nb F u)
    (hc : c ∈ nb F u) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hbcF : s(b, c) ∉ F) (hcl : s(b, c) ∈ Te)
    (hv : v ∈ vs F) (hdv : deg F v ≤ 2) (huv : u ≠ v) (hnuv : s(u, v) ∉ F)
    (hreach : (gr (F.filter (u ∉ ·))).Reachable a v) : False := by
  have hll := h.loopless
  have hau : a ≠ u := fun h' => hll _ (mem_nb.mp ha) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hva : v ≠ a := fun h' => hnuv (h' ▸ mem_nb.mp ha)
  have hvb : v ≠ b := fun h' => hnuv (h' ▸ mem_nb.mp hb)
  have hvc : v ≠ c := fun h' => hnuv (h' ▸ mem_nb.mp hc)
  obtain ⟨q, a', ha', hqnd, hqh, hqF, hqv, huq, hvq, -⟩ := vpath (S := {a}) hll hdv huv hnuv
    (by simpa using hva) (by simpa using hau) ⟨a, by simp, hreach⟩
    (by simp only [Finset.mem_singleton]; rintro w w' rfl - rfl -; rfl)
  rw [Finset.mem_singleton] at ha'; rw [ha'] at hqh
  have hPe := pedges_cons_head (u := u) hqh
  have hP : IsP (u :: q) := isP_of_two (List.nodup_cons.mpr ⟨huq, hqnd⟩) List.mem_cons_self
    (List.mem_cons_of_mem _ hvq) huv
  have notP : ∀ w, w ≠ a → s(w, u) ∉ pedges (u :: q) := by
    intro w hw h'
    rw [hPe, List.mem_cons] at h'
    rcases h' with h' | h'
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hau h2.symm
      · exact hw h1
    · exact huq (mem_of_mem_pedges h' (Sym2.mem_mk_right _ _))
  refine h.lift_term hT hFT hP ?_ (x := b) (u := u) (y := c) (q := v) (by rw [Sym2.eq_swap]; exact mem_nb.mp hb)
    (mem_nb.mp hc) (notP b (Ne.symm hab)) (by rw [Sym2.eq_swap]; exact notP c (Ne.symm hac)) hbc hcl
    (fun h' => absurd h' hbcF) (Or.inr (Or.inl List.mem_cons_self)) ?_ hv (Ne.symm huv) hvb hvc ?_
  · intro e he
    rw [hPe, List.mem_cons] at he
    rcases he with rfl | he
    · exact mem_nb.mp ha
    · exact hqF e he
  · intro f hf huf
    obtain ⟨w, rfl, hw⟩ := edge_at hf huf
    rcases hN w hw with rfl | rfl | rfl
    · left; rw [hPe]; exact List.mem_cons_self
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr rfl)
  · intro f hf hvf
    rw [hPe]; exact List.mem_cons_of_mem _ (hqv f hf hvf)


/-- Case (β1): `N(u) = {a, b, c}` is a clique of `F`, and a path from `a` touches `N(u)` only at `a`. -/
theorem beta1 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c : V} (hN : ∀ w ∈ nb F u, w = a ∨ w = b ∨ w = c) (ha : a ∈ nb F u) (hb : b ∈ nb F u)
    (hc : c ∈ nb F u) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (habF : s(a, b) ∈ F) (hbcF : s(b, c) ∈ F)
    (hcl : s(a, b) ∈ Te) (hv : v ∈ vs F) (huv : u ≠ v) (hnuv : s(u, v) ∉ F) {q : List V} (hqnd : q.Nodup)
    (hqh : q.head? = some a) (hqF : ∀ e ∈ pedges q, e ∈ F) (hqv : ∀ f ∈ F, v ∈ f → f ∈ pedges q)
    (huq : u ∉ q) (hvq : v ∈ q) (honly : ∀ w ∈ q, w ∈ nb F u → w = a) : False := by
  have hll := h.loopless
  have hbu : b ≠ u := fun h' => hll _ (mem_nb.mp hb) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hcu : c ≠ u := fun h' => hll _ (mem_nb.mp hc) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hau : a ≠ u := fun h' => hll _ (mem_nb.mp ha) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hva : v ≠ a := fun h' => hnuv (h' ▸ mem_nb.mp ha)
  have hvb : v ≠ b := fun h' => hnuv (h' ▸ mem_nb.mp hb)
  have hbq : b ∉ q := fun h' => hab (honly b h' hb).symm
  have hcq : c ∉ q := fun h' => hac (honly c h' hc).symm
  have hPe : pedges (u :: c :: b :: q) = s(u, c) :: s(c, b) :: s(b, a) :: pedges q := by
    rw [pedges_cons_head (show (c :: b :: q).head? = some c from rfl),
      pedges_cons_head (show (b :: q).head? = some b from rfl), pedges_cons_head hqh]
  have hnd : (u :: c :: b :: q).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨Ne.symm hcu, Ne.symm hbu, huq⟩, ⟨Ne.symm hbc, hcq⟩, hbq, hqnd⟩
  have hP : IsP (u :: c :: b :: q) := isP_of_two hnd List.mem_cons_self (by simp [hvq]) huv
  have hnotP : ∀ w, w = a ∨ w = b → s(w, u) ∉ pedges (u :: c :: b :: q) := by
    intro w hw h'
    rw [hPe] at h'
    simp only [List.mem_cons] at h'
    rcases h' with h' | h' | h' | h'
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hcu h2.symm
      · rcases hw with rfl | rfl
        · exact hac h1
        · exact hbc h1
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hbu h2.symm
      · exact hcu h2.symm
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hau h2.symm
      · exact hbu h2.symm
    · exact huq (mem_of_mem_pedges h' (Sym2.mem_mk_right _ _))
  refine h.lift_term hT hFT hP ?_ (x := a) (u := u) (y := b) (q := v) (by rw [Sym2.eq_swap]; exact mem_nb.mp ha)
    (mem_nb.mp hb) (hnotP a (Or.inl rfl)) (by rw [Sym2.eq_swap]; exact hnotP b (Or.inr rfl)) hab hcl
    (fun _ => by rw [hPe, Sym2.eq_swap]; simp) (Or.inr (Or.inl List.mem_cons_self)) ?_ hv (Ne.symm huv)
    hva hvb ?_
  · intro e he
    rw [hPe] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | he
    · exact mem_nb.mp hc
    · rw [Sym2.eq_swap]; exact hbcF
    · rw [Sym2.eq_swap]; exact habF
    · exact hqF e he
  · intro f hf huf
    obtain ⟨w, rfl, hw⟩ := edge_at hf huf
    rcases hN w hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr rfl)
    · left; rw [hPe]; exact List.mem_cons_self
  · intro f hf hvf
    rw [hPe]; simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (hqv f hf hvf)))

/-- Case (β2): two common neighbours `a`, `c` of `u` and `v`. -/
theorem beta2 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c : V} (hN : ∀ w ∈ nb F u, w = a ∨ w = b ∨ w = c) (ha : a ∈ nb F u) (hb : b ∈ nb F u)
    (hc : c ∈ nb F u) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (habF : s(a, b) ∈ F) (hcl : s(a, b) ∈ Te)
    (hv : v ∈ vs F) (hdv : deg F v ≤ 2) (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hav : a ∈ nb F v)
    (hcv : c ∈ nb F v) : False := by
  have hll := h.loopless
  have hbu : b ≠ u := fun h' => hll _ (mem_nb.mp hb) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hcu : c ≠ u := fun h' => hll _ (mem_nb.mp hc) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hau : a ≠ u := fun h' => hll _ (mem_nb.mp ha) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hva : v ≠ a := fun h' => hnuv (h' ▸ mem_nb.mp ha)
  have hvb : v ≠ b := fun h' => hnuv (h' ▸ mem_nb.mp hb)
  have hvc : v ≠ c := fun h' => hnuv (h' ▸ mem_nb.mp hc)
  have hNv := nb_two hdv hav hcv hac
  have hPe : pedges [u, c, v, a, b] = [s(u, c), s(c, v), s(v, a), s(a, b)] := rfl
  have hnd : [u, c, v, a, b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨Ne.symm hcu, huv, Ne.symm hau, Ne.symm hbu⟩, ⟨Ne.symm hvc, hac.symm, Ne.symm hbc⟩, ⟨hva, hvb⟩, hab⟩
  have hP : IsP [u, c, v, a, b] := isP_of_two hnd List.mem_cons_self (by simp) huv
  have hnotP : ∀ w, w = a ∨ w = b → s(w, u) ∉ pedges [u, c, v, a, b] := by
    intro w hw h'
    rw [hPe] at h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with h' | h' | h' | h'
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hcu h2.symm
      · rcases hw with rfl | rfl
        · exact hac h1
        · exact hbc h1
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact huv h2
      · exact hcu h2.symm
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hau h2.symm
      · exact huv h2
    · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hbu h2.symm
      · exact hau h2.symm
  refine h.lift_term hT hFT hP ?_ (x := a) (u := u) (y := b) (q := v) (by rw [Sym2.eq_swap]; exact mem_nb.mp ha)
    (mem_nb.mp hb) (hnotP a (Or.inl rfl)) (by rw [Sym2.eq_swap]; exact hnotP b (Or.inr rfl)) hab hcl
    (fun _ => by rw [hPe]; simp) (Or.inr (Or.inl List.mem_cons_self)) ?_ hv (Ne.symm huv) hva hvb ?_
  · intro e he
    rw [hPe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_nb.mp hc
    · rw [Sym2.eq_swap]; exact mem_nb.mp hcv
    · exact mem_nb.mp hav
    · exact habF
  · intro f hf huf
    obtain ⟨w, rfl, hw⟩ := edge_at hf huf
    rcases hN w hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr rfl)
    · left; rw [hPe]; simp
  · intro f hf hvf
    obtain ⟨w, rfl, hw⟩ := edge_at hf hvf
    rw [hPe]
    rcases hNv w hw with rfl | rfl
    · simp
    · simp [Sym2.eq_swap]

end MinCE

end LeanAportes.GallaiTwoDegenerate
