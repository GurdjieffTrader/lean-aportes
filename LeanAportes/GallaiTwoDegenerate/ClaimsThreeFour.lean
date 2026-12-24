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

public import LeanAportes.GallaiTwoDegenerate.ClaimOne

@[expose] public section

/-! # The low vertex, its neighbour of degree 3, and Claims 3 and 4 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma mk_ne {u a b : V} (h : a ≠ b) : s(u, a) ≠ s(u, b) := fun h' => h (Sym2.congr_right.mp h')

lemma deg_one_of {F : Finset (Sym2 V)} {u a : V} (ha : s(u, a) ∈ F)
    (hall : ∀ e ∈ F, u ∈ e → e = s(u, a)) : deg F u = 1 := by
  unfold deg
  rw [Finset.card_eq_one]
  refine ⟨s(u, a), ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hue⟩; exact hall e he hue
  · rintro rfl; exact ⟨ha, Sym2.mem_mk_left _ _⟩

lemma edges_three {F : Finset (Sym2 V)} {u a b c : V} (hd : deg F u = 3) (ha : s(u, a) ∈ F)
    (hb : s(u, b) ∈ F) (hc : s(u, c) ∈ F) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∀ e ∈ F, u ∈ e → e = s(u, a) ∨ e = s(u, b) ∨ e = s(u, c) := by
  intro e he hue
  have hsub : ({s(u, a), s(u, b), s(u, c)} : Finset (Sym2 V)) ⊆ F.filter (fun e => u ∈ e) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact mem_filter_at.mpr ⟨ha, Sym2.mem_mk_left _ _⟩
    · exact mem_filter_at.mpr ⟨hb, Sym2.mem_mk_left _ _⟩
    · exact mem_filter_at.mpr ⟨hc, Sym2.mem_mk_left _ _⟩
  have h3 : ({s(u, a), s(u, b), s(u, c)} : Finset (Sym2 V)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, mk_ne hab, mk_ne hac, mk_ne hbc, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact hd.le)
  have : e ∈ F.filter (fun e => u ∈ e) := mem_filter_at.mpr ⟨he, hue⟩
  rw [← heq] at this
  simpa using this

/-! ## Decompositions: removing and restoring the first path -/

lemma IsDec.tail {G : Finset (Sym2 V)} {p : List V} {D : List (List V)} (h : IsDec G (p :: D)) :
    IsDec (G \ (pedges p).toFinset) D := by
  have hnd := h.2.1
  rw [List.flatMap_cons] at hnd
  refine ⟨fun r hr => h.1 r (List.mem_cons_of_mem _ hr), (List.nodup_append.mp hnd).2.1,
    fun e => ?_⟩
  rw [Finset.mem_sdiff, List.mem_toFinset, ← h.2.2 e, List.flatMap_cons, List.mem_append]
  constructor
  · intro he
    exact ⟨Or.inr he, fun hp => (List.nodup_append.mp hnd).2.2 e hp e he rfl⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1 h2
    · exact h1

lemma IsDec.cons_of_tail {G : Finset (Sym2 V)} {p : List V} {D D' : List (List V)}
    (h : IsDec G (p :: D)) (h' : IsDec (G \ (pedges p).toFinset) D') : IsDec G (p :: D') := by
  have hp := h.1 p List.mem_cons_self
  have hsub : (pedges p).toFinset ⊆ G := fun e he =>
    h.mem List.mem_cons_self (List.mem_toFinset.mp he)
  have := (IsDec.single hp).append h' Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hsub] at this
  exact this

/-- Two vertices of degree 1 that do not reach each other are ends of two distinct paths. -/
lemma IsDec.front2 {G : Finset (Sym2 V)} {D : List (List V)} (h : IsDec G D) {a b : V}
    (ha : deg G a = 1) (hb : deg G b = 1) (hab : ¬ (gr G).Reachable a b) :
    ∃ pa pb D', IsDec G ((pa ++ [a]) :: (pb ++ [b]) :: D') ∧ D'.length + 2 = D.length ∧
      (∀ t ∈ pa, (gr G).Reachable a t) ∧ ∀ t ∈ pb, (gr G).Reachable b t := by
  obtain ⟨pa, D1, h1, hl1, hra, -⟩ := h.front ha
  have hbnot : b ∉ pa ++ [a] := by
    intro hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact hab (hra b hb')
    · rw [List.mem_singleton] at hb'; rw [hb'] at hab; exact hab (SimpleGraph.Reachable.refl _)
  have hb1 : deg (G \ (pedges (pa ++ [a])).toFinset) b = 1 := by
    rw [deg_eq_of_forall Finset.sdiff_subset fun f hf hbf => Finset.mem_sdiff.mpr ⟨hf, fun hfp =>
      hbnot (mem_of_mem_pedges (List.mem_toFinset.mp hfp) hbf)⟩]
    exact hb
  obtain ⟨pb, D2, h2, hl2, hrb, -⟩ := h1.tail.front hb1
  refine ⟨pa, pb, D2, h1.cons_of_tail h2, by omega, hra, fun t ht => ?_⟩
  exact (hrb t ht).mono (gr_mono Finset.sdiff_subset)

/-! ## Triangle components after removing edges -/

/-- If no two of the vertices touched by `S` have degree 2 in `F \ S`, no triangle component
appears: a new one would have two vertices of degree 2 in `F`. -/
lemma noTri_sdiff {F S : Finset (Sym2 V)} (hc : Ctx F) (hS : S ⊆ F)
    (h : ∀ s t, s ≠ t → (∃ e ∈ S, s ∈ e) → (∃ e ∈ S, t ∈ e) → deg (F \ S) s = 2 →
      deg (F \ S) t = 2 → False) : NoTri (F \ S) := by
  intro a b c hT
  have hlow : ∀ t, (t = a ∨ t = b ∨ t = c) → ¬ (∃ e ∈ S, t ∈ e) → Low F t := by
    intro t ht hn
    push Not at hn
    have hd : deg (F \ S) t = deg F t := deg_eq_of_forall Finset.sdiff_subset fun f hf htf =>
      Finset.mem_sdiff.mpr ⟨hf, fun hfS => hn f hfS htf⟩
    exact ⟨vs_mono Finset.sdiff_subset (hT.mem_vs₁ ht), by rw [← hd, hT.vert_deg ht]⟩
  have key : ∀ s t, (s = a ∨ s = b ∨ s = c) → (t = a ∨ t = b ∨ t = c) → s ≠ t →
      ((∃ e ∈ S, s ∈ e) ↔ (∃ e ∈ S, t ∈ e)) → False := by
    intro s t hs ht hst hiff
    by_cases hs' : ∃ e ∈ S, s ∈ e
    · exact h s t hst hs' (hiff.mp hs') (hT.vert_deg hs) (hT.vert_deg ht)
    · exact claim1 hc hst (hlow s hs hs') (hlow t ht (fun h => hs' (hiff.mpr h)))
  have A : a = a ∨ a = b ∨ a = c := Or.inl rfl
  have B : b = a ∨ b = b ∨ b = c := Or.inr (Or.inl rfl)
  have C : c = a ∨ c = b ∨ c = c := Or.inr (Or.inr rfl)
  by_cases ha : ∃ e ∈ S, a ∈ e <;> by_cases hb : ∃ e ∈ S, b ∈ e <;>
    by_cases hc' : ∃ e ∈ S, c ∈ e
  · exact key a b A B hT.1 (iff_of_true ha hb)
  · exact key a b A B hT.1 (iff_of_true ha hb)
  · exact key a c A C hT.2.2.1 (iff_of_true ha hc')
  · exact key b c B C hT.2.1 (iff_of_false hb hc')
  · exact key b c B C hT.2.1 (iff_of_true hb hc')
  · exact key a c A C hT.2.2.1 (iff_of_false ha hc')
  · exact key a b A B hT.1 (iff_of_false ha hb)
  · exact key a b A B hT.1 (iff_of_false ha hb)

/-! ## The low vertex and its neighbour of degree 3 -/

lemma Ctx.nonempty {F : Finset (Sym2 V)} (hc : Ctx F) : F.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  exact hc.bad ⟨[], IsDec.empty, by simp⟩

lemma Ctx.exists_low {F : Finset (Sym2 V)} (hc : Ctx F) : ∃ v, Low F v := by
  obtain ⟨v, h1, h2⟩ := hc.td F (subset_refl _) hc.nonempty
  exact ⟨v, deg_pos_iff.mp h1, h2⟩

lemma Ctx.deg3 {F : Finset (Sym2 V)} (hc : Ctx F) {v : V} (hv : Low F v) {t : V}
    (ht : t ∈ vs F) (htv : t ≠ v) : 3 ≤ deg F t := by
  by_contra h
  exact claim1 hc htv ⟨ht, by omega⟩ hv

lemma card_filter_single {F : Finset (Sym2 V)} (x v : V) :
    (({v} : Finset V).filter fun w => s(x, w) ∈ F).card = if s(x, v) ∈ F then 1 else 0 := by
  rw [Finset.filter_singleton]
  split_ifs <;> simp

lemma Ctx.exists_x {F : Finset (Sym2 V)} (hc : Ctx F) {v : V} (hv : Low F v) :
    ∃ x, s(v, x) ∈ F ∧ deg F x = 3 := by
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv.1
  obtain ⟨x₀, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hx₀v : v ≠ x₀ := hc.ne_of_mem he
  have hx₀ : x₀ ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩
  have h3 := hc.deg3 hv hx₀ (Ne.symm hx₀v)
  have hdel := deg_delv (F := F) (W := {v}) (x := x₀) (by simpa using Ne.symm hx₀v)
  rw [card_filter_single] at hdel
  have hpos : 0 < deg (delv F {v}) x₀ := by split_ifs at hdel <;> omega
  obtain ⟨f, hf, -⟩ := mem_vs.mp (deg_pos_iff.mp hpos)
  obtain ⟨x, hx1, hx2⟩ := hc.td (delv F {v}) (delv_subset _ _) ⟨f, hf⟩
  have hxv : x ≠ v := by
    intro h; rw [h, deg_delv_of_mem (Finset.mem_singleton_self _)] at hx1; omega
  have hxF : x ∈ vs F := vs_mono (delv_subset _ _) (deg_pos_iff.mp hx1)
  have h3x := hc.deg3 hv hxF hxv
  have hdx := deg_delv (F := F) (W := {v}) (x := x) (by simpa using hxv)
  rw [card_filter_single] at hdx
  by_cases hxvF : s(x, v) ∈ F
  · rw [if_pos hxvF] at hdx
    exact ⟨x, by rw [Sym2.eq_swap]; exact hxvF, by omega⟩
  · rw [if_neg hxvF] at hdx
    omega

/-! ## Claim 3: the low vertex of degree 2 is not a cut vertex -/

theorem claim3 {F : Finset (Sym2 V)} (hc : Ctx F) {v x y : V} (hv : Low F v) (hvx : s(v, x) ∈ F)
    (hvy : s(v, y) ∈ F) (hxy : x ≠ y) : (gr (delv F {v})).Reachable x y := by
  by_contra hr
  have hvx' : v ≠ x := hc.ne_of_mem hvx
  have hvy' : v ≠ y := hc.ne_of_mem hvy
  have hdv : deg F v = 2 := le_antisymm hv.2 (two_le_deg hvx hvy hxy)
  have hS : ({s(v, y)} : Finset (Sym2 V)) ⊆ F := Finset.singleton_subset_iff.mpr hvy
  have hdv' : deg (F \ {s(v, y)}) v = 1 := by
    have h1 := deg_sdiff_add hS v
    have h2 : deg ({s(v, y)} : Finset (Sym2 V)) v = 1 :=
      deg_one_of (Finset.mem_singleton_self _) fun e he _ => Finset.mem_singleton.mp he
    omega
  have hNT : NoTri (F \ {s(v, y)}) := noTri_sdiff hc hS fun s t hst hs ht hds hdt => by
    obtain ⟨e, he, hse⟩ := hs
    obtain ⟨e', he', hte⟩ := ht
    rw [Finset.mem_singleton] at he he'
    rw [he] at hse; rw [he'] at hte
    rcases Sym2.mem_iff.mp hse with h1 | h1 <;> rcases Sym2.mem_iff.mp hte with h2 | h2
    · exact hst (h1.trans h2.symm)
    · rw [h1] at hds; omega
    · rw [h2] at hdt; omega
    · exact hst (h1.trans h2.symm)
  have hne : F \ {s(v, y)} ≠ F := by
    intro h
    have : s(v, y) ∈ F \ {s(v, y)} := h.symm ▸ hvy
    simp at this
  obtain ⟨D, hD, hl⟩ := hc.ih _ Finset.sdiff_subset hne hNT
  have hsep : ¬ (gr (F \ {s(v, y)})).Reachable v y := by
    intro hreach
    have hR := reach_closed (F := F \ {s(v, y)})
      (R := fun t => t = v ∨ (gr (delv F {v})).Reachable x t) (Or.inl rfl) ?_ hreach
    · rcases hR with h | h
      · exact hvy' h.symm
      · exact hr h
    · intro p q hpq _ hRp
      have hpqF := (Finset.mem_sdiff.mp hpq).1
      have hpqS : s(p, q) ≠ s(v, y) := fun h =>
        (Finset.mem_sdiff.mp hpq).2 (by rw [h]; exact Finset.mem_singleton_self _)
      rcases hRp with h | hRp
      · right
        rw [h] at hpqF hpqS
        rcases edges_two hdv hvx hvy hxy _ hpqF (Sym2.mem_mk_left _ _) with h1 | h1
        · rw [Sym2.congr_right.mp h1]
        · exact absurd h1 hpqS
      · by_cases hq : q = v
        · left; exact hq
        · right
          have hpv : p ≠ v := by
            intro h
            rw [h] at hRp
            exact not_reachable_of_not_mem_vs
              (by rw [← deg_eq_zero_iff]; exact deg_delv_of_mem (Finset.mem_singleton_self _))
              (Ne.symm hvx') hRp
          have hdel : s(p, q) ∈ delv F {v} := mem_delv.mpr ⟨hpqF, fun w hw => by
            rw [Finset.mem_singleton] at hw
            rw [hw]
            exact not_mem_mk (Ne.symm hpv) (Ne.symm hq)⟩
          exact hRp.trans (reachable_edge hdel)
  obtain ⟨D', hD', hlen⟩ := hD.extend hdv' [y] (by simp [hvy']) (by simpa using hsep)
    (by intro e he; simp at he; rw [he]; simp)
  have hFeq : F \ {s(v, y)} ∪ (pedges [v, y]).toFinset = F := by
    rw [show (pedges [v, y]).toFinset = {s(v, y)} by simp]
    exact Finset.sdiff_union_of_subset hS
  rw [hFeq] at hD'
  have := Finset.card_le_card (vs_mono (Finset.sdiff_subset (s := F) (t := {s(v, y)})))
  exact hc.bad ⟨D', hD', by omega⟩

/-! ## Claim 4: the neighbour of degree 3 is not a cut vertex -/

theorem claim4 {F : Finset (Sym2 V)} (hc : Ctx F) {v x w z : V} (hdv : deg F v = 2)
    (hvx : s(v, x) ∈ F) (hdx : deg F x = 3) (hxw : s(x, w) ∈ F) (hxz : s(x, z) ∈ F)
    (hwz : w ≠ z) (hwv : w ≠ v) (hzv : z ≠ v) (hrz : (gr (delv F {x})).Reachable z v) :
    (gr (delv F {x})).Reachable w v := by
  by_contra hr
  have hxv : x ≠ v := (hc.ne_of_mem hvx).symm
  have hxw' : x ≠ w := hc.ne_of_mem hxw
  have hxz' : x ≠ z := hc.ne_of_mem hxz
  have hx3 := edges_three hdx (by rwa [Sym2.eq_swap]) hxw hxz (Ne.symm hwv) hwz (Ne.symm hzv)
  set S : Finset (Sym2 V) := {s(x, z), s(x, v)} with hSdef
  have hS : S ⊆ F := by
    intro e he; simp only [hSdef, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hxz
    · rw [Sym2.eq_swap]; exact hvx
  have hxS : s(x, z) ∈ S := by simp [hSdef]
  have hvS : s(x, v) ∈ S := by simp [hSdef]
  have hdx' : deg (F \ S) x = 1 := by
    have h1 := deg_sdiff_add hS x
    have h2 : deg S x = 2 := deg_two_of hxS hvS hzv fun e he _ => by
      simpa [hSdef] using he
    omega
  have hdv' : deg (F \ S) v = 1 := by
    have h1 := deg_sdiff_add hS v
    have h2 : deg S v = 1 := deg_one_of (a := x) (by rw [Sym2.eq_swap]; exact hvS) fun e he hve => by
      simp only [hSdef, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact absurd hve (not_mem_mk (Ne.symm hxv) (Ne.symm hzv))
      · exact Sym2.eq_swap
    omega
  have htouch : ∀ s, (∃ e ∈ S, s ∈ e) → s = x ∨ s = z ∨ s = v := by
    rintro s ⟨e, he, hse⟩
    simp only [hSdef, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hse with h | h <;> simp [h]
  have hNT : NoTri (F \ S) := noTri_sdiff hc hS fun s t hst hs ht hds hdt => by
    rcases htouch s hs with h1 | h1 | h1 <;> rcases htouch t ht with h2 | h2 | h2
    all_goals first
      | (rw [h1] at hds; omega)
      | (rw [h2] at hdt; omega)
      | exact hst (h1.trans h2.symm)
  have hne : F \ S ≠ F := by
    intro h
    have : s(x, z) ∈ F \ S := h.symm ▸ hxz
    exact (Finset.mem_sdiff.mp this).2 hxS
  obtain ⟨D, hD, hl⟩ := hc.ih _ Finset.sdiff_subset hne hNT
  -- the component of `x` in `F \ S` is `x` plus what `w` reaches without passing through `x`
  have hclosed : ∀ t, (gr (F \ S)).Reachable x t → t = x ∨ (gr (delv F {x})).Reachable w t := by
    intro t ht
    refine reach_closed (F := F \ S) (R := fun t => t = x ∨ (gr (delv F {x})).Reachable w t)
      (Or.inl rfl) ?_ ht
    intro p q hpq _ hRp
    have hpqF := (Finset.mem_sdiff.mp hpq).1
    have hpqS := (Finset.mem_sdiff.mp hpq).2
    rcases hRp with h | hRp
    · rw [h] at hpqF hpqS
      rcases hx3 _ hpqF (Sym2.mem_mk_left _ _) with h1 | h1 | h1
      · exact absurd (h1 ▸ hvS) hpqS
      · right; rw [Sym2.congr_right.mp h1]
      · exact absurd (h1 ▸ hxS) hpqS
    · by_cases hq : q = x
      · left; exact hq
      · right
        have hpx : p ≠ x := by
          intro h
          rw [h] at hRp
          exact not_reachable_of_not_mem_vs
            (by rw [← deg_eq_zero_iff]; exact deg_delv_of_mem (Finset.mem_singleton_self _))
            (Ne.symm hxw') hRp
        have hdel : s(p, q) ∈ delv F {x} := mem_delv.mpr ⟨hpqF, fun t ht => by
          rw [Finset.mem_singleton] at ht
          rw [ht]
          exact not_mem_mk (Ne.symm hpx) (Ne.symm hq)⟩
        exact hRp.trans (reachable_edge hdel)
  have hsv : ¬ (gr (F \ S)).Reachable x v := by
    intro h
    rcases hclosed v h with h | h
    · exact hxv h.symm
    · exact hr h
  have hsz : ¬ (gr (F \ S)).Reachable x z := by
    intro h
    rcases hclosed z h with h | h
    · exact hxz' h.symm
    · exact hr (h.trans hrz)
  obtain ⟨px, pv, D2, h2, hl2, hrx, hrv⟩ := hD.front2 hdx' hdv' hsv
  have h3 := h2.extend_first [z] (by simp [hxz'])
    (by intro t ht htp; simp at ht; rw [ht] at htp; exact hsz (hrx z htp))
    (by intro e he he'; simp at he; rw [he] at he'; exact (Finset.mem_sdiff.mp he').2 hxS)
  have h4 := h3.perm (List.Perm.swap (pv ++ [v]) (px ++ x :: [z]) D2)
  have h5 := h4.extend_first [x] (by simp [hxv.symm])
    (by
      intro t ht htp; simp at ht; rw [ht] at htp
      exact hsv ((hrv x htp).symm))
    (by
      intro e he he'
      simp at he
      rw [he] at he'
      rcases Finset.mem_union.mp he' with h | h
      · exact (Finset.mem_sdiff.mp h).2 (by rw [Sym2.eq_swap]; exact hvS)
      · simp [Sym2.eq_iff, hxv, hzv, hxv.symm] at h; exact hzv h.symm)
  have hFeq : F \ S ∪ (pedges [x, z]).toFinset ∪ (pedges [v, x]).toFinset = F := by
    rw [Finset.union_assoc]
    have hAB : (pedges [x, z]).toFinset ∪ (pedges [v, x]).toFinset = S := by
      ext e
      simp only [hSdef, Finset.mem_union, List.mem_toFinset, pedges_cons_cons, pedges_single,
        List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_swap (a := v) (b := x)]
    rw [hAB]
    exact Finset.sdiff_union_of_subset hS
  rw [hFeq] at h5
  have := Finset.card_le_card (vs_mono (Finset.sdiff_subset (s := F) (t := S)))
  exact hc.bad ⟨_, h5, by simp only [List.length_cons]; omega⟩

end LeanAportes.GallaiTwoDegenerate

end
