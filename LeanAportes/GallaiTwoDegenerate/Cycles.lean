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

public import LeanAportes.GallaiTwoDegenerate.Tools

@[expose] public section

/-! # Claim 1: a minimal counterexample does not have two vertices of degree at most 2 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The hypotheses of a minimal counterexample. -/
structure Ctx (F : Finset (Sym2 V)) : Prop where
  ll : Loopless F
  td : TwoDeg F
  nt : NoTri F
  ih : IHyp F
  bad : ¬ Good F

lemma Ctx.conn {F : Finset (Sym2 V)} (hc : Ctx F) {a b : V} (ha : a ∈ vs F) (hb : b ∈ vs F) :
    (gr F).Reachable a b :=
  by_contra fun hr => hc.bad (good_of_not_reachable hc.ih hc.nt ha hb hr)

lemma Ctx.ne_of_mem {F : Finset (Sym2 V)} (hc : Ctx F) {a b : V} (h : s(a, b) ∈ F) : a ≠ b := by
  intro hab; subst hab; exact hc.ll _ h (Sym2.mk_isDiag_iff.mpr rfl)

/-! ## Edges at a vertex -/

lemma mem_filter_at {F : Finset (Sym2 V)} {u : V} {e : Sym2 V} :
    e ∈ F.filter (fun e => u ∈ e) ↔ e ∈ F ∧ u ∈ e := Finset.mem_filter

lemma edges_one {F : Finset (Sym2 V)} {u a : V} (hd : deg F u = 1) (ha : s(u, a) ∈ F) :
    ∀ e ∈ F, u ∈ e → e = s(u, a) := by
  intro e he hue
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hd
  have h1 : e ∈ F.filter (fun e => u ∈ e) := mem_filter_at.mpr ⟨he, hue⟩
  have h2 : s(u, a) ∈ F.filter (fun e => u ∈ e) := mem_filter_at.mpr ⟨ha, Sym2.mem_mk_left _ _⟩
  rw [he₀, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

lemma edges_two {F : Finset (Sym2 V)} {u a b : V} (hd : deg F u = 2) (ha : s(u, a) ∈ F)
    (hb : s(u, b) ∈ F) (hab : a ≠ b) : ∀ e ∈ F, u ∈ e → e = s(u, a) ∨ e = s(u, b) := by
  intro e he hue
  have hsub : ({s(u, a), s(u, b)} : Finset (Sym2 V)) ⊆ F.filter (fun e => u ∈ e) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact mem_filter_at.mpr ⟨ha, Sym2.mem_mk_left _ _⟩
    · exact mem_filter_at.mpr ⟨hb, Sym2.mem_mk_left _ _⟩
  have hne : s(u, a) ≠ s(u, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact hab h
    · exact hab (h2.trans h1)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hd.le)
  have : e ∈ F.filter (fun e => u ∈ e) := mem_filter_at.mpr ⟨he, hue⟩
  rw [← heq] at this
  simpa using this

lemma deg_two_of {F : Finset (Sym2 V)} {u a b : V} (ha : s(u, a) ∈ F) (hb : s(u, b) ∈ F)
    (hab : a ≠ b) (hall : ∀ e ∈ F, u ∈ e → e = s(u, a) ∨ e = s(u, b)) : deg F u = 2 := by
  have hne : s(u, a) ≠ s(u, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact hab h
    · exact hab (h2.trans h1)
  unfold deg
  rw [← Finset.card_pair hne]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hue⟩; exact hall e he hue
  · rintro (rfl | rfl)
    · exact ⟨ha, Sym2.mem_mk_left _ _⟩
    · exact ⟨hb, Sym2.mem_mk_left _ _⟩

lemma two_le_deg {F : Finset (Sym2 V)} {u a b : V} (ha : s(u, a) ∈ F) (hb : s(u, b) ∈ F)
    (hab : a ≠ b) : 2 ≤ deg F u := by
  have hne : s(u, a) ≠ s(u, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact hab h
    · exact hab (h2.trans h1)
  unfold deg
  rw [← Finset.card_pair hne]
  apply Finset.card_le_card
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact mem_filter_at.mpr ⟨ha, Sym2.mem_mk_left _ _⟩
  · exact mem_filter_at.mpr ⟨hb, Sym2.mem_mk_left _ _⟩

lemma other_nbr {F : Finset (Sym2 V)} {u a : V} (hd : deg F u = 2) (ha : s(u, a) ∈ F) :
    ∃ b, b ≠ a ∧ s(u, b) ∈ F := by
  have h1 : 1 < (F.filter fun e => u ∈ e).card := by unfold deg at hd; omega
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_ne h1 (s(u, a))
  obtain ⟨heF, hue⟩ := mem_filter_at.mp he
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hue
  exact ⟨b, fun h => hne (h ▸ rfl), heF⟩

lemma deg_le_of_subset_pair {S : Finset (Sym2 V)} {u : V} (e₁ e₂ : Sym2 V)
    (h : ∀ e ∈ S, u ∈ e → e = e₁ ∨ e = e₂) : deg S u ≤ 2 := by
  unfold deg
  calc (S.filter fun e => u ∈ e).card ≤ ({e₁, e₂} : Finset (Sym2 V)).card := by
        apply Finset.card_le_card
        intro e he
        obtain ⟨he, hue⟩ := mem_filter_at.mp he
        rcases h e he hue with rfl | rfl <;> simp
    _ ≤ 2 := Finset.card_le_two

/-! ## Vertices of the paths of a decomposition -/

lemma exists_edge_of_mem : ∀ {p : List V} {t : V}, 2 ≤ p.length → t ∈ p → ∃ e ∈ pedges p, t ∈ e
  | [], _, h, _ => by simp at h
  | [_], _, h, _ => by simp at h
  | a :: b :: l, t, _, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨s(t, b), by simp, Sym2.mem_mk_left _ _⟩
    · cases l with
      | nil =>
        simp at ht; subst ht
        exact ⟨s(a, t), by simp, Sym2.mem_mk_right _ _⟩
      | cons c l =>
        obtain ⟨e, he, hte⟩ := exists_edge_of_mem (p := b :: c :: l) (by simp) ht
        exact ⟨e, by rw [pedges_cons_cons]; exact List.mem_cons_of_mem _ he, hte⟩

lemma IsDec.vmem {G : Finset (Sym2 V)} {D : List (List V)} (h : IsDec G D) {W : List V}
    (hW : W ∈ D) {t : V} (ht : t ∈ W) : t ∈ vs G := by
  obtain ⟨e, he, hte⟩ := exists_edge_of_mem (h.1 W hW).2 ht
  exact LeanAportes.GallaiTwoDegenerate.mem_vs.mpr ⟨e, h.mem hW he, hte⟩

lemma IsDec.exists_path {G : Finset (Sym2 V)} {D : List (List V)} (h : IsDec G D) {t : V}
    (ht : t ∈ vs G) : ∃ W ∈ D, t ∈ W := by
  obtain ⟨e, he, hte⟩ := LeanAportes.GallaiTwoDegenerate.mem_vs.mp ht
  obtain ⟨W, hW, heW⟩ := List.mem_flatMap.mp ((h.2.2 e).mpr he)
  exact ⟨W, hW, mem_of_mem_pedges heW hte⟩

lemma first_split (p : V → Prop) [DecidablePred p] : ∀ (l : List V), (∃ t ∈ l, p t) →
    ∃ L₁ c L₂, l = L₁ ++ c :: L₂ ∧ p c ∧ ∀ t ∈ L₁, ¬ p t
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨t, ht, hpt⟩ := h
      have ht' : t ∈ l := by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact absurd hpt ha
        · exact ht
      obtain ⟨L₁, c, L₂, rfl, hc, hL⟩ := first_split p l ⟨t, ht', hpt⟩
      refine ⟨a :: L₁, c, L₂, rfl, hc, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ha
      · exact hL t ht

/-- Subclaim 1: a path `W` through a vertex `c` of a cycle absorbs the cycle with one more
path. The cycle is `c :: R ++ [r]` closed by the edge `r c`. -/
lemma IsDec.cycle_absorb {G : Finset (Sym2 V)} {W : List V} {D : List (List V)}
    (h : IsDec G (W :: D)) {L₁ L₂ R : List V} {c r : V} (hW : W = L₁ ++ c :: L₂)
    (hR : (c :: R ++ [r]).Nodup) (hRL : ∀ t ∈ R ++ [r], t ∉ L₁) (hrL : r ∉ L₂)
    (hNnd : (pedges (c :: R ++ [r]) ++ [s(r, c)]).Nodup)
    (hNG : ∀ e ∈ pedges (c :: R ++ [r]) ++ [s(r, c)], e ∉ G) :
    IsDec (G ∪ (pedges (c :: R ++ [r]) ++ [s(r, c)]).toFinset)
      ((L₁ ++ c :: R ++ [r]) :: (r :: c :: L₂) :: D) := by
  subst hW
  have hWP := h.1 _ List.mem_cons_self
  have hcr : c ≠ r := by
    intro hcr; subst hcr
    simp at hR
  have h1 : IsP (L₁ ++ c :: R ++ [r]) := by
    refine ⟨?_, by simp; omega⟩
    rw [List.append_assoc, List.nodup_append]
    refine ⟨(List.nodup_append.mp hWP.1).1, by simpa using hR, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_cons.mp (by simpa using hb : a ∈ c :: (R ++ [r])) with rfl | hb
    · exact (List.nodup_append.mp hWP.1).2.2 a ha a List.mem_cons_self rfl
    · exact hRL a hb ha
  have h2 : IsP (r :: c :: L₂) := by
    refine ⟨List.nodup_cons.mpr ⟨?_, (List.nodup_append.mp hWP.1).2.1⟩, by simp⟩
    simp only [List.mem_cons, not_or]
    exact ⟨Ne.symm hcr, hrL⟩
  refine h.replace h1 h2 (N := pedges (c :: R ++ [r]) ++ [s(r, c)]) ?_ hNnd hNG
  rw [show L₁ ++ c :: R ++ [r] = L₁ ++ c :: (R ++ [r]) by simp, pedges_join L₁ (R ++ [r]) c,
    pedges_join L₁ L₂ c, pedges_cons_cons, Sym2.eq_swap (a := r)]
  rw [show c :: (R ++ [r]) = c :: R ++ [r] by simp]
  perm_count


/-! ## Two explicit short cycles -/

set_option maxHeartbeats 1000000 in
lemma bowtie_dec {u v x p q : V} (huv : u ≠ v) (hux : u ≠ x) (hup : u ≠ p) (huq : u ≠ q)
    (hvx : v ≠ x) (hvp : v ≠ p) (hvq : v ≠ q) (hxp : x ≠ p) (hxq : x ≠ q) (hpq : p ≠ q) :
    IsDec (tri u v x ∪ tri x p q) [[u, v, x, p, q], [u, x, q]] := by
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by simp [huv, hux, hup, huq, hvx, hvp, hvq, hxp, hxq, hpq], by simp⟩
    · exact ⟨by simp [hux, huq, hxq], by simp⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pedges_cons_cons,
      pedges_single, List.cons_append, List.nil_append]
    simp [Sym2.eq_iff, huv, hux, hup, huq, hvx, hvp, hvq, hxp, hxq, hpq, Ne.symm huv,
      Ne.symm hux, Ne.symm hup, Ne.symm huq, Ne.symm hvx, Ne.symm hvp, Ne.symm hvq,
      Ne.symm hxp, Ne.symm hxq, Ne.symm hpq]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pedges_cons_cons,
      pedges_single, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_union, mem_tri]
    tauto

lemma cyc3_toFinset (a b c : V) : (pedges (a :: [b] ++ [c]) ++ [s(c, a)]).toFinset = tri c b a := by
  ext e
  simp only [List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
    List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_tri,
    Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a)]
  tauto

lemma cyc3_nodup {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (pedges (a :: [b] ++ [c]) ++ [s(c, a)]).Nodup := by
  simp only [List.cons_append, List.nil_append, pedges_cons_cons, pedges_single]
  simp [Sym2.eq_iff, hab, hbc, hac, Ne.symm hab, Ne.symm hbc, Ne.symm hac]

/-! ## Killing a counterexample -/

lemma not_mem_vs_sdiff {F S : Finset (Sym2 V)} {t : V} (h : ∀ e ∈ F, t ∈ e → e ∈ S) :
    t ∉ vs (F \ S) := by
  intro ht
  obtain ⟨e, he, hte⟩ := mem_vs.mp ht
  exact (Finset.mem_sdiff.mp he).2 (h e (Finset.mem_sdiff.mp he).1 hte)

lemma card_vs_add {F₁ F : Finset (Sym2 V)} (hsub : F₁ ⊆ F) (T : Finset V) (hT : T ⊆ vs F)
    (hT' : ∀ t ∈ T, t ∉ vs F₁) : (vs F₁).card + T.card ≤ (vs F).card := by
  have h1 : vs F₁ ⊆ vs F \ T := by
    intro t ht
    exact Finset.mem_sdiff.mpr ⟨vs_mono hsub ht, fun h => hT' t h ht⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_sdiff_of_subset hT] at h2
  have := Finset.card_le_card hT
  omega

lemma tri_touch {F S : Finset (Sym2 V)} (hNT : NoTri F) (hS : S ⊆ F) {a b c : V}
    (h : IsTri (F \ S) a b c) : ∃ e ∈ S, a ∈ e ∨ b ∈ e ∨ c ∈ e := by
  by_contra hcon
  push Not at hcon
  have hd : ∀ t, (t = a ∨ t = b ∨ t = c) → deg (F \ S) t = deg F t := by
    intro t ht
    refine deg_eq_of_forall Finset.sdiff_subset fun f hf htf => Finset.mem_sdiff.mpr ⟨hf, fun hfS => ?_⟩
    have := hcon f hfS
    rcases ht with rfl | rfl | rfl <;> tauto
  refine hNT a b c ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans Finset.sdiff_subset, ?_, ?_, ?_⟩
  · rw [← hd a (Or.inl rfl)]; exact h.2.2.2.2.1
  · rw [← hd b (Or.inr (Or.inl rfl))]; exact h.2.2.2.2.2.1
  · rw [← hd c (Or.inr (Or.inr rfl))]; exact h.2.2.2.2.2.2

lemma IsTri.mem_vs₁ {F : Finset (Sym2 V)} {a b c t : V} (h : IsTri F a b c)
    (ht : t = a ∨ t = b ∨ t = c) : t ∈ vs F := by
  rcases ht with rfl | rfl | rfl
  · exact mem_vs.mpr ⟨s(t, b), h.2.2.2.1 (by simp [tri]), Sym2.mem_mk_left _ _⟩
  · exact mem_vs.mpr ⟨s(a, t), h.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
  · exact mem_vs.mpr ⟨s(b, t), h.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩

lemma noTri_of_isolated {F S : Finset (Sym2 V)} (hNT : NoTri F) (hS : S ⊆ F)
    (h : ∀ e ∈ S, ∀ t ∈ e, t ∉ vs (F \ S)) : NoTri (F \ S) := by
  intro a b c habc
  obtain ⟨e, heS, hae⟩ := tri_touch hNT hS habc
  rcases hae with h1 | h1 | h1
  · exact h e heS a h1 (habc.mem_vs₁ (Or.inl rfl))
  · exact h e heS b h1 (habc.mem_vs₁ (Or.inr (Or.inl rfl)))
  · exact h e heS c h1 (habc.mem_vs₁ (Or.inr (Or.inr rfl)))

lemma IsTri.rot {F : Finset (Sym2 V)} {a b c t : V} (h : IsTri F a b c)
    (ht : t = a ∨ t = b ∨ t = c) : ∃ p q, IsTri F t p q ∧ tri t p q = tri a b c := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨b, c, h, rfl⟩
  · exact ⟨a, c, h.swap12, tri_swap12 _ _ _⟩
  · refine ⟨a, b, h.swap23.swap12, ?_⟩
    rw [tri_swap12, tri_swap23]

lemma IsTri.rot2 {F : Finset (Sym2 V)} {a b c s t : V} (h : IsTri F a b c)
    (hs : s = a ∨ s = b ∨ s = c) (ht : t = a ∨ t = b ∨ t = c) (hst : s ≠ t) :
    ∃ p, IsTri F s t p := by
  obtain ⟨p, q, hspq, heq⟩ := h.rot hs
  have ht' : t = s ∨ t = p ∨ t = q := by
    have : ∃ e ∈ tri a b c, t ∈ e := by
      rcases ht with rfl | rfl | rfl
      · exact ⟨s(t, b), by simp [tri], Sym2.mem_mk_left _ _⟩
      · exact ⟨s(a, t), by simp [tri], Sym2.mem_mk_right _ _⟩
      · exact ⟨s(b, t), by simp [tri], Sym2.mem_mk_right _ _⟩
    obtain ⟨e, he, hte⟩ := this
    rw [← heq] at he
    exact vert_of_mem_tri he hte
  rcases ht' with h1 | h1 | h1
  · exact absurd h1.symm hst
  · subst h1; exact ⟨q, hspq⟩
  · subst h1; exact ⟨p, hspq.swap23⟩

lemma kill_set {F : Finset (Sym2 V)} (hc : Ctx F) {S : Finset (Sym2 V)} (hS : S ⊆ F)
    (hne : S.Nonempty) {DS : List (List V)} (hDS : IsDec S DS) (hNT : NoTri (F \ S))
    (hcnt : (vs (F \ S)).card + 2 * DS.length ≤ (vs F).card) : False := by
  apply hc.bad
  have hne' : F \ S ≠ F := by
    obtain ⟨e, he⟩ := hne
    intro h
    have h2 : e ∈ F \ S := h.symm ▸ hS he
    exact (Finset.mem_sdiff.mp h2).2 he
  obtain ⟨DH, hDH, hl⟩ := hc.ih _ Finset.sdiff_subset hne' hNT
  have hD := hDH.append hDS Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hS] at hD
  exact ⟨_, hD, by rw [List.length_append]; omega⟩

lemma kill_two {F : Finset (Sym2 V)} (hc : Ctx F) {L : List V} (hL : IsP L)
    (hLF : ∀ e ∈ pedges L, e ∈ F) {u v : V} (huv : u ≠ v) (hu : u ∈ vs F) (hv : v ∈ vs F)
    (hcu : ∀ e ∈ F, u ∈ e → e ∈ pedges L) (hcv : ∀ e ∈ F, v ∈ e → e ∈ pedges L) : False := by
  apply hc.bad
  obtain ⟨w, rest, rfl⟩ : ∃ w rest, L = w :: rest := by
    cases L with
    | nil => simp [IsP] at hL
    | cons w rest => exact ⟨w, rest, rfl⟩
  refine template hc.ih hc.nt hL hLF w [] (by simp) (by simp) (by simp) ?_ ?_ (Or.inl rfl)
  · intro t ht htL
    simp only [List.mem_singleton] at ht
    exact absurd (ht ▸ List.mem_cons_self) htL
  · refine card_vs_add_two Finset.sdiff_subset huv hu hv ?_ ?_
    · exact not_mem_vs_sdiff fun e he hue =>
        Finset.mem_union_left _ (List.mem_toFinset.mpr (hcu e he hue))
    · exact not_mem_vs_sdiff fun e he hve =>
        Finset.mem_union_left _ (List.mem_toFinset.mpr (hcv e he hve))

/-! ## The two cases of the cycle -/

lemma good_absorb {F : Finset (Sym2 V)} (hc : Ctx F) {C : Finset (Sym2 V)} (hCF : C ⊆ F)
    (hne : C.Nonempty) (hNT : NoTri (F \ C)) {u v : V} (huv : u ≠ v) (hu : u ∈ vs F)
    (hv : v ∈ vs F) (hu' : u ∉ vs (F \ C)) (hv' : v ∉ vs (F \ C))
    (habs : ∀ D', IsDec (F \ C) D' → ∃ D'', IsDec F D'' ∧ D''.length ≤ D'.length + 1) : False := by
  have hne' : F \ C ≠ F := by
    obtain ⟨e, he⟩ := hne
    intro h
    have h2 : e ∈ F \ C := h.symm ▸ hCF he
    exact (Finset.mem_sdiff.mp h2).2 he
  obtain ⟨D', hD', hl⟩ := hc.ih _ Finset.sdiff_subset hne' hNT
  obtain ⟨D'', hD'', hl''⟩ := habs D' hD'
  have := card_vs_add_two Finset.sdiff_subset huv hu hv hu' hv'
  exact hc.bad ⟨D'', hD'', by omega⟩

lemma case_C3 {F : Finset (Sym2 V)} (hc : Ctx F) {u v x : V} (huv : u ≠ v) (hux : u ≠ x)
    (hvx : v ≠ x) (e1 : s(u, v) ∈ F) (e2 : s(v, x) ∈ F) (e3 : s(u, x) ∈ F)
    (hcu : ∀ e ∈ F, u ∈ e → e = s(u, v) ∨ e = s(u, x))
    (hcv : ∀ e ∈ F, v ∈ e → e = s(u, v) ∨ e = s(v, x)) : False := by
  have hCF : tri u v x ⊆ F := by
    intro e he; rcases mem_tri.mp he with rfl | rfl | rfl <;> assumption
  have hu' : u ∉ vs (F \ tri u v x) := not_mem_vs_sdiff fun e he hue => by
    rcases hcu e he hue with rfl | rfl <;> simp [tri]
  have hv' : v ∉ vs (F \ tri u v x) := not_mem_vs_sdiff fun e he hve => by
    rcases hcv e he hve with rfl | rfl <;> simp [tri]
  have huF : u ∈ vs F := mem_vs.mpr ⟨_, e1, Sym2.mem_mk_left _ _⟩
  have hvF : v ∈ vs F := mem_vs.mpr ⟨_, e1, Sym2.mem_mk_right _ _⟩
  have hdu : deg F u = 2 := deg_two_of e1 e3 hvx hcu
  have hdv : deg F v = 2 := by
    refine deg_two_of (a := u) (b := x) (by rwa [Sym2.eq_swap]) e2 hux fun e he hve => ?_
    rcases hcv e he hve with h | h
    · left; rw [h, Sym2.eq_swap]
    · right; exact h
  have hdx : 3 ≤ deg F x := by
    by_contra hlt
    have h2 := two_le_deg (u := x) (a := u) (b := v) (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
      huv
    exact hc.nt u v x ⟨huv, hvx, hux, hCF, hdu, hdv, by omega⟩
  have hxG : x ∈ vs (F \ tri u v x) := by
    have h1 := deg_sdiff_add hCF x
    have h2 : deg (tri u v x) x ≤ 2 := deg_le_of_subset_pair (s(v, x)) (s(u, x)) fun e he hxe => by
      rcases mem_tri.mp he with rfl | rfl | rfl
      · exfalso
        rcases Sym2.mem_iff.mp hxe with h | h
        · exact hux h.symm
        · exact hvx h.symm
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact deg_pos_iff.mp (by omega)
  by_cases hT : ∃ a b c, IsTri (F \ tri u v x) a b c
  · obtain ⟨a, b, c, habc⟩ := hT
    obtain ⟨e, heC, hae⟩ := tri_touch hc.nt hCF habc
    have hxin : x = a ∨ x = b ∨ x = c := by
      have key : ∀ t, (t = a ∨ t = b ∨ t = c) → t ∈ e → t = x := by
        intro t ht hte
        have htv := habc.mem_vs₁ ht
        rcases vert_of_mem_tri heC hte with h | h | h
        · exact absurd (h ▸ htv) hu'
        · exact absurd (h ▸ htv) hv'
        · exact h
      rcases hae with h | h | h
      · left; exact (key a (Or.inl rfl) h).symm
      · right; left; exact (key b (Or.inr (Or.inl rfl)) h).symm
      · right; right; exact (key c (Or.inr (Or.inr rfl)) h).symm
    obtain ⟨p, q, hxpq, -⟩ := habc.rot hxin
    have hpG := hxpq.mem_vs₁ (Or.inr (Or.inl rfl))
    have hqG := hxpq.mem_vs₁ (Or.inr (Or.inr rfl))
    have hxp := hxpq.1
    have hpq := hxpq.2.1
    have hxq := hxpq.2.2.1
    have hup : u ≠ p := fun h => hu' (h ▸ hpG)
    have huq : u ≠ q := fun h => hu' (h ▸ hqG)
    have hvp : v ≠ p := fun h => hv' (h ▸ hpG)
    have hvq : v ≠ q := fun h => hv' (h ▸ hqG)
    set S := tri u v x ∪ tri x p q with hSdef
    have hTF : tri x p q ⊆ F := hxpq.2.2.2.1.trans Finset.sdiff_subset
    have hSF : S ⊆ F := Finset.union_subset hCF hTF
    -- all the vertices touched by `S` become isolated
    have hiso : ∀ t, (t = u ∨ t = v ∨ t = x ∨ t = p ∨ t = q) → ∀ f ∈ F, t ∈ f → f ∈ S := by
      intro t ht f hf htf
      by_cases hfC : f ∈ tri u v x
      · exact Finset.mem_union_left _ hfC
      have hfG : f ∈ F \ tri u v x := Finset.mem_sdiff.mpr ⟨hf, hfC⟩
      rcases ht with rfl | rfl | ht
      · exact absurd (mem_vs.mpr ⟨f, hfG, htf⟩) hu'
      · exact absurd (mem_vs.mpr ⟨f, hfG, htf⟩) hv'
      · refine Finset.mem_union_right _ (hxpq.mem_tri_of_vert hfG ?_)
        rcases ht with rfl | rfl | rfl <;> simp [htf]
    have hNT : NoTri (F \ S) := noTri_of_isolated hc.nt hSF fun e he t hte => by
      apply not_mem_vs_sdiff
      intro f hf htf
      refine hiso t ?_ f hf htf
      rcases Finset.mem_union.mp he with he | he
      · rcases vert_of_mem_tri he hte with h | h | h <;> simp [h]
      · rcases vert_of_mem_tri he hte with h | h | h <;> simp [h]
    have hDS : IsDec S [[u, v, x, p, q], [u, x, q]] :=
      bowtie_dec huv hux hup huq hvx hvp hvq hxp hxq hpq
    refine kill_set hc hSF ⟨s(u, v), Finset.mem_union_left _ (by simp [tri])⟩ hDS hNT ?_
    have hT5 : ([u, v, x, p, q].toFinset).card = 5 := by
      rw [List.toFinset_card_of_nodup]
      · rfl
      · simp [huv, hux, hup, huq, hvx, hvp, hvq, hxp, hxq, hpq]
    have hcnt := card_vs_add (F₁ := F \ S) (F := F) Finset.sdiff_subset [u, v, x, p, q].toFinset (by
        intro t ht
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact huF
        · exact hvF
        · exact mem_vs.mpr ⟨_, e3, Sym2.mem_mk_right _ _⟩
        · exact vs_mono Finset.sdiff_subset hpG
        · exact vs_mono Finset.sdiff_subset hqG)
      (fun t ht => by
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ht
        exact not_mem_vs_sdiff fun f hf htf => hiso t ht f hf htf)
    rw [hT5] at hcnt
    simp only [List.length_cons, List.length_nil]
    omega
  · push Not at hT
    refine good_absorb hc hCF ⟨s(u, v), by simp [tri]⟩ hT huv huF hvF hu' hv' fun D' hD' => ?_
    obtain ⟨W, hWD, hxW⟩ := hD'.exists_path hxG
    obtain ⟨L₁, L₂, hW⟩ := List.append_of_mem hxW
    have hD'' := hD'.perm (List.perm_cons_erase hWD)
    have hnotW : ∀ t, t ∉ vs (F \ tri u v x) → t ∉ W := fun t ht htW => ht (hD'.vmem hWD htW)
    have hNnd : (pedges (x :: [v] ++ [u]) ++ [s(u, x)]).Nodup :=
      cyc3_nodup (Ne.symm hvx) (Ne.symm huv) (Ne.symm hux)
    have habs := hD''.cycle_absorb (R := [v]) (r := u) hW
      (by simp [Ne.symm hux, Ne.symm hvx, Ne.symm huv]) (by
        intro t ht htL
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hnotW t hv' (hW ▸ List.mem_append_left _ htL)
        · exact hnotW t hu' (hW ▸ List.mem_append_left _ htL))
      (fun h => hnotW u hu' (hW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))) hNnd
      (fun e he heG => (Finset.mem_sdiff.mp heG).2 (by
        rw [← cyc3_toFinset]; exact List.mem_toFinset.mpr he))
    have hset : F \ tri u v x ∪ (pedges (x :: [v] ++ [u]) ++ [s(u, x)]).toFinset = F := by
      rw [cyc3_toFinset]; exact Finset.sdiff_union_of_subset hCF
    rw [hset] at habs
    refine ⟨_, habs, ?_⟩
    simp only [List.length_cons]
    rw [List.length_erase_of_mem hWD]
    have := List.length_pos_of_mem hWD
    omega

end LeanAportes.GallaiTwoDegenerate

end
