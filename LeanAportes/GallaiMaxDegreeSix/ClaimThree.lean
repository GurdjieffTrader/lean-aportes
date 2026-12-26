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

public import LeanAportes.GallaiMaxDegreeSix.ClaimTwo

@[expose] public section

/-! # Claim 3 of Chu, Fan and Liu -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- In the exceptional configuration, each vertex of the cycle has two distinct neighbors in it, both on the path. -/
lemma exc_nbrs {Q c : List V} (hQ : Q.Nodup) (hx : Exc Q c) {x : V} (hxc : x ∈ c) :
    ∃ q r, q ≠ r ∧ q ∈ Q ∧ r ∈ Q ∧ s(x, q) ∈ cyc c ∧ s(x, r) ∈ cyc c := by
  obtain ⟨hl, A, B, p1, p2, p3, p4, p5, rfl, hcp⟩ := hx
  have hnd : [p1, p2, p3, p4, p5].Nodup := nodup_of_count_le hQ fun x => by cnt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, -⟩ := hnd
  have mc : ∀ a b, s(a, b) ∈ cyc [p1, p4, p2, p5, p3] → s(a, b) ∈ cyc c := fun a b h => hcp.symm.subset h
  obtain ⟨z, M, rfl⟩ : ∃ z M, c = z :: M := by
    rcases c with _ | ⟨z, M⟩
    · simp at hxc
    · exact ⟨z, M, rfl⟩
  obtain ⟨e, he, hxe⟩ := exists_edge_of_mem (p := z :: M ++ [z]) (by simp at hl ⊢)
    (List.mem_append_left _ hxc)
  have he' : e ∈ cyc [p1, p4, p2, p5, p3] := hcp.subset (by rw [cyc_cons]; exact he)
  have hxp := mem_of_mem_cyc he' hxe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
  have mQ : ∀ t, t = p1 ∨ t = p2 ∨ t = p3 ∨ t = p4 ∨ t = p5 → t ∈ A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B := by
    intro t ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp
  have hC : cyc [p1, p4, p2, p5, p3] = [s(p1, p4), s(p4, p2), s(p2, p5), s(p5, p3), s(p3, p1)] := rfl
  have d : ∀ a b, s(a, b) ∈ [s(p1, p4), s(p4, p2), s(p2, p5), s(p5, p3), s(p3, p1)] → s(a, b) ∈ cyc (z :: M) :=
    fun a b h => mc a b (by rw [hC]; exact h)
  have w : ∀ a b, s(b, a) ∈ [s(p1, p4), s(p4, p2), s(p2, p5), s(p5, p3), s(p3, p1)] → s(a, b) ∈ cyc (z :: M) :=
    fun a b h => d a b (by rw [Sym2.eq_swap (a := a)]; exact h)
  rcases hxp with h | h | h | h | h <;> rw [h]
  · exact ⟨p4, p3, Ne.symm h34, mQ _ (by simp), mQ _ (by simp), d _ _ (by simp), w _ _ (by simp)⟩
  · exact ⟨p1, p2, h12, mQ _ (by simp), mQ _ (by simp), w _ _ (by simp), d _ _ (by simp)⟩
  · exact ⟨p4, p5, h45, mQ _ (by simp), mQ _ (by simp), w _ _ (by simp), d _ _ (by simp)⟩
  · exact ⟨p2, p3, h23, mQ _ (by simp), mQ _ (by simp), w _ _ (by simp), d _ _ (by simp)⟩
  · exact ⟨p5, p1, Ne.symm h15, mQ _ (by simp), mQ _ (by simp), w _ _ (by simp), d _ _ (by simp)⟩

lemma third3 {L : List V} (hl : L.length = 3) (hn : L.Nodup) {a b : V} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    ∃ d ∈ L, d ≠ a ∧ d ≠ b ∧ ∀ t ∈ L, t = a ∨ t = b ∨ t = d := by
  obtain ⟨p, q, r, rfl⟩ : ∃ p q r, L = [p, q, r] := by
    rcases L with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at hl; exact ⟨p, q, r, rfl⟩
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hn ha hb
  obtain ⟨⟨hpq, hpr⟩, hqr, -⟩ := hn
  rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hab
  · exact ⟨r, by simp, by rw [h1]; exact Ne.symm hpr, by rw [h2]; exact Ne.symm hqr, fun t ht => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h <;> simp [h, h1, h2]⟩
  · exact ⟨q, by simp, by rw [h1]; exact Ne.symm hpq, by rw [h2]; exact hqr, fun t ht => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h <;> simp [h, h1, h2]⟩
  · exact ⟨r, by simp, by rw [h1]; exact Ne.symm hqr, by rw [h2]; exact Ne.symm hpr, fun t ht => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h <;> simp [h, h1, h2]⟩
  · exact absurd (h1.trans h2.symm) hab
  · exact ⟨p, by simp, by rw [h1]; exact hpq, by rw [h2]; exact hpr, fun t ht => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h <;> simp [h, h1, h2]⟩
  · exact ⟨q, by simp, by rw [h1]; exact hqr, by rw [h2]; exact Ne.symm hpq, fun t ht => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h <;> simp [h, h1, h2]⟩
  · exact ⟨p, by simp, by rw [h1]; exact hpr, by rw [h2]; exact hpq, fun t ht => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | h <;> simp [h, h1, h2]⟩
  · exact absurd (h1.trans h2.symm) hab

/-- Degree in `G1` plus the auxiliary edges `ab` and `cd`. -/
def d2 (G : Finset (Sym2 V)) (a b c d t : V) : ℕ :=
  deg G t + (if t = a ∨ t = b then 1 else 0) + (if t = c ∨ t = d then 1 else 0)

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma deg_lift2_le (c : Cfg F u v P Su Tv) {E : Finset (Sym2 V)} {x1 y1 x2 y2 t : V}
    (hE : ∀ f ∈ F, (u ∈ f ∨ v ∈ f) → f ∈ E ∨ f = s(x1, u) ∨ f = s(u, y1) ∨ f = s(x2, v) ∨ f = s(v, y2))
    (ht : t ∉ P) : deg (liftE (liftE F E x1 u y1) ∅ x2 v y2) t ≤ d2 (G1 F u v P) x1 y1 x2 y2 t := by
  have hsub : (liftE (liftE F E x1 u y1) ∅ x2 v y2).filter (fun e => t ∈ e) ⊆
      (G1 F u v P).filter (fun e => t ∈ e) ∪ ((if t = x1 ∨ t = y1 then {s(x1, y1)} else ∅) ∪
        (if t = x2 ∨ t = y2 then {s(x2, y2)} else ∅)) := by
    intro e he
    obtain ⟨he, hte⟩ := Finset.mem_filter.mp he
    rcases mem_liftE.mp he with rfl | ⟨h1, h2, he', -⟩
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by
        rw [if_pos (Sym2.mem_iff.mp hte)]; exact Finset.mem_singleton_self _))
    · rcases mem_liftE.mp he' with rfl | ⟨h3, h4, hF, hE'⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
          rw [if_pos (Sym2.mem_iff.mp hte)]; exact Finset.mem_singleton_self _))
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_G1.mpr ⟨hF, fun h' => ht (mem_of_mem_pedges h' hte),
          fun hu => ?_, fun hv => ?_⟩, hte⟩)
        · rcases hE e hF (Or.inl hu) with h | h | h | h | h
          exacts [hE' h, h4 h, h3 h, h2 h, h1 h]
        · rcases hE e hF (Or.inr hv) with h | h | h | h | h
          exacts [hE' h, h4 h, h3 h, h2 h, h1 h]
  have := Finset.card_le_card hsub
  refine this.trans ((Finset.card_union_le _ _).trans ?_)
  unfold d2 deg
  have := Finset.card_union_le (if t = x1 ∨ t = y1 then {s(x1, y1)} else (∅ : Finset (Sym2 V)))
    (if t = x2 ∨ t = y2 then {s(x2, y2)} else ∅)
  split_ifs at this ⊢ <;> simp at this ⊢ <;> omega

/-- Core of Claim 3, for an element `T` that covers the edges of `P`, `u u3` and `v v3`. -/
theorem claim3core (c : Cfg F u v P Su Tv) {u1 u2 u3 v1 v2 v3 : V} (hu1 : u1 ∈ Su) (hu2 : u2 ∈ Su)
    (hu3 : u3 ∈ Su) (hu12 : u1 ≠ u2) (hu31 : u3 ≠ u1) (hu32 : u3 ≠ u2)
    (hSu : ∀ t ∈ Su, t = u1 ∨ t = u2 ∨ t = u3) (hv1 : v1 ∈ Tv) (hv2 : v2 ∈ Tv) (hv3 : v3 ∈ Tv)
    (hv12 : v1 ≠ v2) (hv31 : v3 ≠ v1) (hv32 : v3 ≠ v2) (hTv : ∀ t ∈ Tv, t = v1 ∨ t = v2 ∨ t = v3)
    {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F) (huT : u ∈ T) (hvT : v ∈ T)
    (hEdT : ∀ f ∈ Ed k T, f ∈ pedges P ∨ f = s(u3, u) ∨ f = s(v, v3)) (hTu3 : s(u3, u) ∈ Ed k T)
    (hTv3 : s(v, v3) ∈ Ed k T) (hTP : ∀ e ∈ pedges P, e ∈ Ed k T) (hTmem : ∀ q ∈ T, q ∉ P → q = u3 ∨ q = v3)
    (hu : s(u1, u2) ∉ F) (hv : s(v1, v2) ∉ F) (hne : s(u1, u2) ≠ s(v1, v2))
    (hdu : d2 (G1 F u v P) u1 u2 v1 v2 u1 < 6 ∨ d2 (G1 F u v P) u1 u2 v1 v2 u2 < 6)
    (hdv : d2 (G1 F u v P) u1 u2 v1 v2 v1 < 6 ∨ d2 (G1 F u v P) u1 u2 v1 v2 v2 < 6) : False := by
  have hu1P := c.Su_out u1 hu1; have hu2P := c.Su_out u2 hu2
  have hv1P := c.Tv_out v1 hv1; have hv2P := c.Tv_out v2 hv2
  have hu1u := c.su_ne_u hu1; have hu2u := c.su_ne_u hu2; have hu3u := c.su_ne_u hu3
  have hu1v := c.su_ne_v hu1; have hu2v := c.su_ne_v hu2; have hu3v := c.su_ne_v hu3
  have hv1u := c.tv_ne_u hv1; have hv2u := c.tv_ne_u hv2; have hv3u := c.tv_ne_u hv3
  have hv1v := c.tv_ne_v hv1; have hv2v := c.tv_ne_v hv2; have hv3v := c.tv_ne_v hv3
  set E := (Ed k T).toFinset with hEdef
  have mE : ∀ f, f ∈ E ↔ f ∈ Ed k T := fun f => List.mem_toFinset
  have h1a : s(u1, u) ∈ F := by rw [Sym2.eq_swap]; exact c.Su_F hu1
  have h1b : s(u, u2) ∈ F := c.Su_F hu2
  have h2a : s(v1, v) ∈ F := by rw [Sym2.eq_swap]; exact c.Tv_F hv1
  have h2b : s(v, v2) ∈ F := c.Tv_F hv2
  have h1aT : s(u1, u) ∉ Ed k T := fun h => by
    rcases hEdT _ h with h' | h' | h'
    exacts [c.not_pedges_of hu1P h', ne_of_left (Ne.symm hu31) hu1u h', ne_of_right c.huv hv3u.symm h']
  have h1bT : s(u, u2) ∉ Ed k T := fun h => by
    rcases hEdT _ h with h' | h' | h'
    exacts [c.not_pedges_of' hu2P h', ne_of_right (Ne.symm hu32) hu2u h', ne_of_left c.huv hv3u.symm h']
  have h2aT : s(v1, v) ∉ Ed k T := fun h => by
    rcases hEdT _ h with h' | h' | h'
    exacts [c.not_pedges_of hv1P h', ne_of_right hu3v.symm c.huv.symm h', ne_of_left hv1v (Ne.symm hv31) h']
  have h2bT : s(v, v2) ∉ Ed k T := fun h => by
    rcases hEdT _ h with h' | h' | h'
    exacts [c.not_pedges_of' hv2P h', ne_of_left hu3v.symm c.huv.symm h', ne_of_right hv2v (Ne.symm hv32) h']
  set G' := liftE F E u1 u u2 with hG'
  have h1aE : s(u1, u) ∉ E := fun h => h1aT ((mE _).mp h)
  have h1bE : s(u, u2) ∉ E := fun h => h1bT ((mE _).mp h)
  have h2a' : s(v1, v) ∈ G' := mem_liftE.mpr (Or.inr ⟨ne_of_right (Ne.symm c.huv) hu2v.symm,
    ne_of_right hu1v.symm (Ne.symm c.huv), h2a, fun h => h2aT ((mE _).mp h)⟩)
  have h2b' : s(v, v2) ∈ G' := mem_liftE.mpr (Or.inr ⟨ne_of_left c.huv.symm hu2v.symm,
    ne_of_left hu1v.symm c.huv.symm, h2b, fun h => h2bT ((mE _).mp h)⟩)
  have hv12G : s(v1, v2) ∈ G' → s(v1, v2) ∈ (∅ : Finset (Sym2 V)) := fun h => by
    rcases mem_liftE.mp h with h' | ⟨-, -, h', -⟩
    exacts [absurd h'.symm hne, absurd h' hv]
  have hu12R : s(u1, u2) ∈ F → s(u1, u2) ∈ E := fun h => absurd h hu
  have hE : ∀ f ∈ F, (u ∈ f ∨ v ∈ f) → f ∈ E ∨ f = s(u1, u) ∨ f = s(u, u2) ∨ f = s(v1, v) ∨ f = s(v, v2) := by
    intro f hf huv
    rcases huv with hu' | hv'
    · rcases c.edge_u hf hu' with h | ⟨a, ha, rfl⟩
      · exact Or.inl ((mE _).mpr (hTP _ h))
      · rcases hSu a ha with rfl | rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl ((mE _).mpr (by rw [Sym2.eq_swap]; exact hTu3))
    · rcases c.edge_v hf hv' with h | ⟨b, hb, rfl⟩
      · exact Or.inl ((mE _).mpr (hTP _ h))
      · rcases hTv b hb with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inl ((mE _).mpr hTv3)
  have nov : ∀ t, t ≠ u1 → t ≠ u2 → t ≠ v1 → t ≠ v2 → (∀ f ∈ F, t ∈ f → f ∈ E ∨ f = s(u1, u) ∨
      f = s(u, u2) ∨ f = s(v1, v) ∨ f = s(v, v2)) → t ∉ vs (liftE G' ∅ v1 v v2) := by
    intro t t1 t2 t3 t4 htE h
    obtain ⟨f, hf, htf⟩ := mem_vs.mp h
    rcases mem_liftE.mp hf with rfl | ⟨h1, h2, hf', -⟩
    · rcases Sym2.mem_iff.mp htf with e | e; exacts [t3 e, t4 e]
    · rcases mem_liftE.mp hf' with rfl | ⟨h3, h4, hF, hE'⟩
      · rcases Sym2.mem_iff.mp htf with e | e; exacts [t1 e, t2 e]
      · rcases htE f hF htf with h | h | h | h | h
        exacts [hE' h, h4 h, h3 h, h2 h, h1 h]
  have hw1 := nov u hu1u.symm hu2u.symm hv1u.symm hv2u.symm (fun f hf hu' => hE f hf (Or.inl hu'))
  have hw2 := nov v hu1v.symm hu2v.symm hv1v.symm hv2v.symm (fun f hf hv' => hE f hf (Or.inr hv'))
  have hdG : ∀ t, t ∉ P → deg (liftE G' ∅ v1 v v2) t ≤ d2 (G1 F u v P) u1 u2 v1 v2 t :=
    fun t ht => c.deg_lift2_le hE ht
  refine c.h.close2 hT hTF h1a h1b h1aT h1bT hu12 (fun h => absurd h hu) huT h2a h2b h2aT h2bT hv12
    (fun h => absurd h hv) hvT c.huv hu1v.symm hu2v.symm hv1u.symm hv2u.symm hne hw1 hw2 ?_ ?_ ?_
  · refine ok6_of c.h.ok (loopless_liftE (loopless_liftE c.h.ok.1 hu12) hv12)
      (fun t => (deg_liftE_le h2a' h2b' (Finset.notMem_empty _) (Finset.notMem_empty _) hv12 hv12G t).trans
        (deg_liftE_le h1a h1b h1aE h1bE hu12 hu12R t)) fun a b hab habF => ?_
    rcases mem_liftE.mp hab with e | ⟨-, -, hab', -⟩
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hdv with h | h
        exacts [Or.inl ((hdG _ hv1P).trans_lt h), Or.inr ((hdG _ hv2P).trans_lt h)]
      · rcases hdv with h | h
        exacts [Or.inr ((hdG _ hv1P).trans_lt h), Or.inl ((hdG _ hv2P).trans_lt h)]
    · rcases mem_liftE.mp hab' with e | ⟨-, -, hF, -⟩
      · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hdu with h | h
          exacts [Or.inl ((hdG _ hu1P).trans_lt h), Or.inr ((hdG _ hu2P).trans_lt h)]
        · rcases hdu with h | h
          exacts [Or.inr ((hdG _ hu1P).trans_lt h), Or.inl ((hdG _ hu2P).trans_lt h)]
      · exact absurd hF habF
  · exact vs_sdiff_two_of c.huv c.u_vs c.v_vs ((vs_liftE_sub h2a' h2b').trans (vs_liftE_sub h1a h1b)) hw1 hw2
  · intro _ c' _ hc' hu' _ _ hX
    have key : ∀ q, s(u, q) ∈ cyc c' → q ∈ T → q = v3 := fun q hq hqT => by
      obtain ⟨hqF, hqE⟩ := hc' _ hq
      rcases c.edge_u hqF (Sym2.mem_mk_left _ _) with h | ⟨a, ha, e⟩
      · exact absurd (hTP _ h) hqE
      · have hqa : q = a := by
          rcases Sym2.eq_iff.mp e with ⟨-, h'⟩ | ⟨h', -⟩
          exacts [h', absurd h'.symm (c.su_ne_u ha)]
        subst hqa
        rcases hTmem q hqT (c.Su_out q ha) with h | h
        · subst h; exact absurd (by rw [Sym2.eq_swap]; exact hTu3) hqE
        · exact h
    obtain ⟨q, r, hqr, hqT, hrT, hq, hr⟩ := exc_nbrs hT.nodup hX hu'
    exact hqr ((key q hq hqT).trans (key r hr hrT).symm)

/-- Claim 3 of Chu, Fan and Liu: with `|Su| = |Tv| = 3`, if `u1 u2` and `v1 v2` are not edges and the pairs are
distinct, then on adding them to `G1` one of the two pairs ends up with both vertices of degree 6. -/
theorem claim3 (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {u1 u2 v1 v2 : V}
    (hu1 : u1 ∈ Su) (hu2 : u2 ∈ Su) (hu12 : u1 ≠ u2) (hv1 : v1 ∈ Tv) (hv2 : v2 ∈ Tv) (hv12 : v1 ≠ v2)
    (hu : s(u1, u2) ∉ F) (hv : s(v1, v2) ∉ F) (hne : s(u1, u2) ≠ s(v1, v2))
    (hdu : d2 (G1 F u v P) u1 u2 v1 v2 u1 < 6 ∨ d2 (G1 F u v P) u1 u2 v1 v2 u2 < 6)
    (hdv : d2 (G1 F u v P) u1 u2 v1 v2 v1 < 6 ∨ d2 (G1 F u v P) u1 u2 v1 v2 v2 < 6) : False := by
  obtain ⟨u3, hu3, hu31, hu32, hSu⟩ := third3 hS3 c.nSu hu1 hu2 hu12
  obtain ⟨v3, hv3, hv31, hv32, hTv⟩ := third3 hT3 c.nTv hv1 hv2 hv12
  by_cases h33 : u3 = v3
  · subst h33
    have mT := fun e => mem_cyc_wrap (e := e) (a := u3) c.hd c.hl
    refine c.claim3core hu1 hu2 hu3 hu12 hu31 hu32 hSu hv1 hv2 hv3 hv12 hv31 hv32 hTv (c.okT_cyc hu3 hv3)
      (c.edT_cyc hu3 hv3) (by simp [c.u_mem]) (by simp [c.v_mem]) (fun f hf => ?_) ?_ ?_ (fun e he => ?_)
      (fun q hq hqP => ?_) hu hv hne hdu hdv
    · rw [Ed_true, mT] at hf; rcases hf with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · rw [Ed_true, mT]; exact Or.inl rfl
    · rw [Ed_true, mT]; exact Or.inr (Or.inr rfl)
    · rw [Ed_true, mT]; exact Or.inr (Or.inl he)
    · rcases List.mem_cons.mp hq with h | h
      exacts [Or.inl h, absurd h hqP]
  · have mT := fun e => mem_pedges_wrap (e := e) (a := u3) (b := v3) c.hd c.hl
    refine c.claim3core hu1 hu2 hu3 hu12 hu31 hu32 hSu hv1 hv2 hv3 hv12 hv31 hv32 hTv (c.okT_path hu3 hv3 h33)
      (c.edT_path hu3 hv3) (by simp [c.u_mem]) (by simp [c.v_mem]) (fun f hf => ?_) ?_ ?_ (fun e he => ?_)
      (fun q hq hqP => ?_) hu hv hne hdu hdv
    · rw [Ed_false, mT] at hf; rcases hf with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · rw [Ed_false, mT]; exact Or.inl rfl
    · rw [Ed_false, mT]; exact Or.inr (Or.inr rfl)
    · rw [Ed_false, mT]; exact Or.inr (Or.inl he)
    · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h
      exacts [Or.inl h, absurd h hqP, Or.inr h]

end Cfg

end LeanAportes.GallaiTwoDegenerate
