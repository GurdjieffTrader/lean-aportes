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

public import LeanAportes.GallaiTwoDegenerate.Cycles

@[expose] public section

/-! # Claim 1: the case of the cycle of length 4 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

def cyc4 (u m v x : V) : Finset (Sym2 V) := {s(u, m), s(m, v), s(v, x), s(x, u)}

lemma mem_cyc4 {u m v x : V} {e : Sym2 V} :
    e ∈ cyc4 u m v x ↔ e = s(u, m) ∨ e = s(m, v) ∨ e = s(v, x) ∨ e = s(x, u) := by
  simp [cyc4]

lemma not_mem_mk {a b t : V} (ha : t ≠ a) (hb : t ≠ b) : t ∉ s(a, b) := fun h => by
  rcases Sym2.mem_iff.mp h with h | h
  exacts [ha h, hb h]

lemma vert_of_mem_cyc4 {u m v x t : V} {e : Sym2 V} (he : e ∈ cyc4 u m v x) (ht : t ∈ e) :
    t = u ∨ t = m ∨ t = v ∨ t = x := by
  rcases mem_cyc4.mp he with rfl | rfl | rfl | rfl <;>
    rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp

lemma cyc4_symm (u m v x : V) : cyc4 u m v x = cyc4 u x v m := by
  ext e
  simp only [mem_cyc4, Sym2.eq_swap (a := u) (b := m), Sym2.eq_swap (a := m) (b := v),
    Sym2.eq_swap (a := v) (b := x), Sym2.eq_swap (a := x) (b := u)]
  tauto

lemma cyc4_toFinset (u c v c' : V) :
    (pedges (c :: [v, c'] ++ [u]) ++ [s(u, c)]).toFinset = cyc4 u c v c' := by
  ext e
  simp only [List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
    List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_cyc4]
  tauto

set_option maxHeartbeats 1000000 in
lemma cyc4_nodup {u c v c' : V} (h1 : c ≠ v) (h2 : c ≠ c') (h3 : c ≠ u) (h4 : v ≠ c')
    (h5 : v ≠ u) (h6 : c' ≠ u) : (pedges (c :: [v, c'] ++ [u]) ++ [s(u, c)]).Nodup := by
  simp only [List.cons_append, List.nil_append, pedges_cons_cons, pedges_single]
  simp [Sym2.eq_iff, h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
    Ne.symm h5, Ne.symm h6]

set_option maxHeartbeats 1000000 in
lemma c4tri_dec {u m v x a : V} (hum : u ≠ m) (huv : u ≠ v) (hux : u ≠ x) (hua : u ≠ a)
    (hmv : m ≠ v) (hmx : m ≠ x) (hma : m ≠ a) (hvx : v ≠ x) (hva : v ≠ a) (hxa : x ≠ a) :
    IsDec (cyc4 u m v x ∪ tri m x a) [[v, m, a, x, u], [u, m, x, v]] := by
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by simp [hum, huv, hux, hua, hmv, hmx, hma, hvx, hva, hxa, Ne.symm hum,
        Ne.symm huv, Ne.symm hux, Ne.symm hua, Ne.symm hmv, Ne.symm hmx, Ne.symm hma,
        Ne.symm hvx, Ne.symm hva, Ne.symm hxa], by simp⟩
    · exact ⟨by simp [hum, huv, hux, hmv, hmx, hvx, Ne.symm hvx, Ne.symm hmx, Ne.symm hmv], by simp⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pedges_cons_cons,
      pedges_single, List.cons_append, List.nil_append]
    simp [Sym2.eq_iff, hum, huv, hux, hua, hmv, hmx, hma, hvx, hva, hxa, Ne.symm hum,
      Ne.symm huv, Ne.symm hux, Ne.symm hua, Ne.symm hmv, Ne.symm hmx, Ne.symm hma,
      Ne.symm hvx, Ne.symm hva, Ne.symm hxa]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pedges_cons_cons,
      pedges_single, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_union, mem_cyc4, mem_tri, Sym2.eq_swap (a := v) (b := m),
      Sym2.eq_swap (a := a) (b := x), Sym2.eq_swap (a := x) (b := v)]
    tauto

lemma pigeon {a b c m x : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hmx : m ≠ x)
    (h1 : (a = m ∨ a = x) ∨ (b = m ∨ b = x)) (h2 : (b = m ∨ b = x) ∨ (c = m ∨ c = x))
    (h3 : (a = m ∨ a = x) ∨ (c = m ∨ c = x)) :
    (m = a ∨ m = b ∨ m = c) ∧ (x = a ∨ x = b ∨ x = c) := by
  grind

/-- Claim 1, cycle `u m v x` of length 4 through the two low vertices `u` and `v`. -/
lemma case_C4 {F : Finset (Sym2 V)} (hc : Ctx F) {u m v x : V} (hum : u ≠ m) (huv : u ≠ v)
    (hux : u ≠ x) (hmv : m ≠ v) (hmx : m ≠ x) (hvx : v ≠ x) (e1 : s(u, m) ∈ F)
    (e2 : s(m, v) ∈ F) (e3 : s(v, x) ∈ F) (e4 : s(x, u) ∈ F)
    (hcu : ∀ e ∈ F, u ∈ e → e = s(u, m) ∨ e = s(x, u))
    (hcv : ∀ e ∈ F, v ∈ e → e = s(m, v) ∨ e = s(v, x))
    (hclose : ∀ a b, s(a, b) ∈ F → deg F a ≤ 2 → deg F b ≤ 2 → False) : False := by
  have hCF : cyc4 u m v x ⊆ F := by
    intro e he; rcases mem_cyc4.mp he with rfl | rfl | rfl | rfl <;> assumption
  have hu' : u ∉ vs (F \ cyc4 u m v x) := not_mem_vs_sdiff fun e he hue => by
    rcases hcu e he hue with rfl | rfl <;> simp [cyc4]
  have hv' : v ∉ vs (F \ cyc4 u m v x) := not_mem_vs_sdiff fun e he hve => by
    rcases hcv e he hve with rfl | rfl <;> simp [cyc4]
  have huF : u ∈ vs F := mem_vs.mpr ⟨_, e1, Sym2.mem_mk_left _ _⟩
  have hvF : v ∈ vs F := mem_vs.mpr ⟨_, e3, Sym2.mem_mk_left _ _⟩
  have hdu : deg F u ≤ 2 := deg_le_of_subset_pair _ _ hcu
  have hdm : 3 ≤ deg F m := by
    by_contra h; exact hclose u m e1 hdu (by omega)
  have hdx : 3 ≤ deg F x := by
    by_contra h; exact hclose x u e4 (by omega) hdu
  have hmG : m ∈ vs (F \ cyc4 u m v x) := by
    have h1 := deg_sdiff_add hCF m
    have h2 : deg (cyc4 u m v x) m ≤ 2 := deg_le_of_subset_pair (s(u, m)) (s(m, v)) fun e he hme => by
      rcases mem_cyc4.mp he with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hme (not_mem_mk hmv hmx)
      · exact absurd hme (not_mem_mk hmx (Ne.symm hum))
    exact deg_pos_iff.mp (by omega)
  have hout : ∀ y, y ≠ u → y ≠ m → y ≠ v → y ≠ x → deg (F \ cyc4 u m v x) y = deg F y :=
    fun y h1 h2 h3 h4 => deg_eq_of_forall Finset.sdiff_subset fun f hf hyf =>
      Finset.mem_sdiff.mpr ⟨hf, fun hfC => by
        rcases vert_of_mem_cyc4 hfC hyf with h | h | h | h
        exacts [h1 h, h2 h, h3 h, h4 h]⟩
  by_cases hT : ∃ a b c, IsTri (F \ cyc4 u m v x) a b c
  · obtain ⟨a, b, c, habc⟩ := hT
    have hlow : ∀ y, (y = a ∨ y = b ∨ y = c) → y ≠ m → y ≠ x → deg F y ≤ 2 := by
      intro y hy hym hyx
      have hyG := habc.mem_vs₁ hy
      rw [← hout y (fun h => hu' (h ▸ hyG)) hym (fun h => hv' (h ▸ hyG)) hyx,
        habc.vert_deg hy]
    have hpair : ∀ s t, (s = a ∨ s = b ∨ s = c) → (t = a ∨ t = b ∨ t = c) → s ≠ t →
        (s = m ∨ s = x) ∨ (t = m ∨ t = x) := by
      intro s t hs ht hst
      by_contra hcon
      push Not at hcon
      obtain ⟨p, hp⟩ := habc.rot2 hs ht hst
      exact hclose s t (Finset.sdiff_subset (hp.2.2.2.1 (by simp [tri])))
        (hlow s hs hcon.1.1 hcon.1.2) (hlow t ht hcon.2.1 hcon.2.2)
    obtain ⟨hmT, hxT⟩ := pigeon habc.1 habc.2.1 habc.2.2.1 hmx
      (hpair a b (Or.inl rfl) (Or.inr (Or.inl rfl)) habc.1)
      (hpair b c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) habc.2.1)
      (hpair a c (Or.inl rfl) (Or.inr (Or.inr rfl)) habc.2.2.1)
    obtain ⟨q, hq⟩ := habc.rot2 hmT hxT hmx
    have hqG := hq.mem_vs₁ (Or.inr (Or.inr rfl))
    have hmq : m ≠ q := hq.2.2.1
    have hxq : x ≠ q := hq.2.1
    have huq : u ≠ q := fun h => hu' (h ▸ hqG)
    have hvq : v ≠ q := fun h => hv' (h ▸ hqG)
    have hTF : tri m x q ⊆ F := hq.2.2.2.1.trans Finset.sdiff_subset
    have hSF : cyc4 u m v x ∪ tri m x q ⊆ F := Finset.union_subset hCF hTF
    have hiso : ∀ t, (t = u ∨ t = v ∨ t = m ∨ t = x ∨ t = q) → ∀ f ∈ F, t ∈ f →
        f ∈ cyc4 u m v x ∪ tri m x q := by
      intro t ht f hf htf
      by_cases hfC : f ∈ cyc4 u m v x
      · exact Finset.mem_union_left _ hfC
      have hfG : f ∈ F \ cyc4 u m v x := Finset.mem_sdiff.mpr ⟨hf, hfC⟩
      rcases ht with rfl | rfl | ht
      · exact absurd (mem_vs.mpr ⟨f, hfG, htf⟩) hu'
      · exact absurd (mem_vs.mpr ⟨f, hfG, htf⟩) hv'
      · refine Finset.mem_union_right _ (hq.mem_tri_of_vert hfG ?_)
        rcases ht with rfl | rfl | rfl <;> simp [htf]
    have hNT : NoTri (F \ (cyc4 u m v x ∪ tri m x q)) :=
      noTri_of_isolated hc.nt hSF fun e he t hte => by
        apply not_mem_vs_sdiff
        intro f hf htf
        refine hiso t ?_ f hf htf
        rcases Finset.mem_union.mp he with he | he
        · rcases vert_of_mem_cyc4 he hte with h | h | h | h <;> simp [h]
        · rcases vert_of_mem_tri he hte with h | h | h <;> simp [h]
    have hDS := c4tri_dec hum huv hux huq hmv hmx hmq hvx hvq hxq
    refine kill_set hc hSF ⟨s(u, m), Finset.mem_union_left _ (by simp [cyc4])⟩ hDS hNT ?_
    have hT5 : ([u, v, m, x, q].toFinset).card = 5 := by
      rw [List.toFinset_card_of_nodup]
      · rfl
      · simp [hum, huv, hux, huq, hmv, hmx, hmq, hvx, hvq, hxq, Ne.symm hum, Ne.symm huv,
          Ne.symm hux, Ne.symm huq, Ne.symm hmv, Ne.symm hmx, Ne.symm hmq, Ne.symm hvx,
          Ne.symm hvq, Ne.symm hxq]
    have hcnt := card_vs_add (F₁ := F \ (cyc4 u m v x ∪ tri m x q)) (F := F)
      Finset.sdiff_subset [u, v, m, x, q].toFinset (by
        intro t ht
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact huF
        · exact hvF
        · exact mem_vs.mpr ⟨_, e1, Sym2.mem_mk_right _ _⟩
        · exact mem_vs.mpr ⟨_, e4, Sym2.mem_mk_left _ _⟩
        · exact vs_mono Finset.sdiff_subset hqG)
      (fun t ht => by
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ht
        exact not_mem_vs_sdiff fun f hf htf => hiso t ht f hf htf)
    rw [hT5] at hcnt
    simp only [List.length_cons, List.length_nil]
    omega
  · push Not at hT
    refine good_absorb hc hCF ⟨s(u, m), by simp [cyc4]⟩ hT huv huF hvF hu' hv' fun D' hD' => ?_
    obtain ⟨W, hWD, hmW⟩ := hD'.exists_path hmG
    obtain ⟨L₁, c, L₂, hW, hc', hL₁⟩ := first_split (fun t => t = m ∨ t = x) W ⟨m, hmW, Or.inl rfl⟩
    have hD'' := hD'.perm (List.perm_cons_erase hWD)
    have hnotW : ∀ t, t ∉ vs (F \ cyc4 u m v x) → t ∉ W := fun t ht htW => ht (hD'.vmem hWD htW)
    have key : ∀ c c', (c = m ∧ c' = x ∨ c = x ∧ c' = m) → W = L₁ ++ c :: L₂ → c' ∉ L₁ →
        ∃ D'', IsDec F D'' ∧ D''.length ≤ D'.length + 1 := by
      intro c c' hcc hW hc'L
      have hcyc : (pedges (c :: [v, c'] ++ [u]) ++ [s(u, c)]).toFinset = cyc4 u m v x := by
        rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact cyc4_toFinset u c v c'
        · rw [cyc4_toFinset, cyc4_symm]
      have hd : c ≠ v ∧ c ≠ c' ∧ c ≠ u ∧ v ≠ c' ∧ v ≠ u ∧ c' ≠ u := by
        rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hmv, hmx, Ne.symm hum, hvx, Ne.symm huv, Ne.symm hux⟩
        · exact ⟨Ne.symm hvx, Ne.symm hmx, Ne.symm hux, Ne.symm hmv, Ne.symm huv, Ne.symm hum⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
      have hR : (c :: [v, c'] ++ [u]).Nodup := by
        simp [h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
          Ne.symm h5, Ne.symm h6]
      have habs := hD''.cycle_absorb (R := [v, c']) (r := u) hW hR (by
          intro t ht htL
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with (h | h) | h
          · exact hnotW v hv' (hW ▸ List.mem_append_left _ (h ▸ htL))
          · exact hc'L (h ▸ htL)
          · exact hnotW u hu' (hW ▸ List.mem_append_left _ (h ▸ htL)))
        (fun h => hnotW u hu' (hW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)))
        (cyc4_nodup h1 h2 h3 h4 h5 h6)
        (fun e he heG => (Finset.mem_sdiff.mp heG).2 (by
          rw [← hcyc]; exact List.mem_toFinset.mpr he))
      rw [hcyc, Finset.sdiff_union_of_subset hCF] at habs
      refine ⟨_, habs, ?_⟩
      simp only [List.length_cons]
      rw [List.length_erase_of_mem hWD]
      have := List.length_pos_of_mem hWD
      omega
    rcases hc' with h | h
    · exact key c x (Or.inl ⟨h, rfl⟩) hW (fun hx => hL₁ x hx (Or.inr rfl))
    · exact key c m (Or.inr ⟨h, rfl⟩) hW (fun hm => hL₁ m hm (Or.inl rfl))

end LeanAportes.GallaiTwoDegenerate

end
