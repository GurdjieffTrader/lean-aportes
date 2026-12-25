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

public import LeanAportes.GallaiTreewidthThree.SetPaths

@[expose] public section

/-! # Claim 5, first part: two non-adjacent vertices of degree at most 2

If they share at most one neighbour, a shortest path between their neighbourhoods, extended by their edges, leaves
both isolated: it is a reducing path. If they share two neighbours `a`, `b`, removing them leaves a connected graph
with `n − 2` vertices, and the 4-cycle `uavb` (or, if what remains is K5−, a subdivision plus a triangle) gives
`⌊n/2⌋` paths. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma chain_reach {R : Finset (Sym2 V)} : ∀ {a : V} {l : List V}, List.IsChain (gr R).Adj (a :: l) →
    (gr R).Reachable a ((a :: l).getLast (List.cons_ne_nil a l))
  | _, [], _ => SimpleGraph.Reachable.rfl
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons_cons]
    exact h.1.reachable.trans (chain_reach h.2)

lemma nb_two {F : Finset (Sym2 V)} {u a b : V} (hdeg : deg F u ≤ 2) (ha : a ∈ nb F u) (hb : b ∈ nb F u)
    (hab : a ≠ b) : ∀ w ∈ nb F u, w = a ∨ w = b := by
  intro w hw
  by_contra hc
  push Not at hc
  have hsub : ({a, b, w} : Finset V) ⊆ nb F u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_eq_three.mpr ⟨a, b, w, hab, Ne.symm hc.1, Ne.symm hc.2, rfl⟩, ← deg_eq_card_nb] at this
  omega

lemma edge_at {F : Finset (Sym2 V)} {u : V} {f : Sym2 V} (hf : f ∈ F) (hu : u ∈ f) :
    ∃ w, f = s(u, w) ∧ w ∈ nb F u := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
  exact ⟨w, rfl, mem_nb.mpr hf⟩

/-- Extend a path at its start with all the edges of a vertex `u` of degree at most 2. -/
lemma ext_front {F : Finset (Sym2 V)} (hll : Loopless F) {p : List V} {a u : V} (hp : p.Nodup)
    (hhead : p.head? = some a) (hu : u ∉ p) (hua : s(u, a) ∈ F) (hdeg : deg F u ≤ 2)
    (honly : ∀ w ∈ nb F u, w ∈ p → w = a) :
    ∃ q : List V, q.Nodup ∧ (∀ e ∈ pedges q, e ∈ F ∨ e ∈ pedges p) ∧ (∀ e ∈ pedges p, e ∈ pedges q) ∧
      (∀ f ∈ F, u ∈ f → f ∈ pedges q) ∧ q.getLast? = p.getLast? ∧
      (∀ w ∈ q, w ∈ p ∨ w = u ∨ w ∈ nb F u) ∧ u ∈ q := by
  obtain ⟨p', rfl⟩ : ∃ p', p = a :: p' := by
    cases p with
    | nil => simp at hhead
    | cons c p' => simp at hhead; exact ⟨p', by rw [hhead]⟩
  have ha : a ∈ nb F u := mem_nb.mpr hua
  by_cases hb : ∃ b ∈ nb F u, b ≠ a
  · obtain ⟨b, hbN, hba⟩ := hb
    have hN := nb_two hdeg ha hbN (Ne.symm hba)
    have hbu : b ≠ u := fun h' => hll _ (mem_nb.mp hbN) (Sym2.mk_isDiag_iff.mpr h'.symm)
    have hbp : b ∉ a :: p' := fun h' => hba (honly b hbN h')
    refine ⟨b :: u :: a :: p', ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hp hu hbp ⊢
      exact ⟨⟨hbu, hbp⟩, hu, hp⟩
    · intro e he
      simp only [pedges, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · left; rw [Sym2.eq_swap]; exact mem_nb.mp hbN
      · exact Or.inl hua
      · exact Or.inr he
    · intro e he; simp only [pedges, List.mem_cons]; exact Or.inr (Or.inr he)
    · intro f hf huf
      obtain ⟨w, rfl, hw⟩ := edge_at hf huf
      simp only [pedges, List.mem_cons]
      rcases hN w hw with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
    · simp [List.getLast?_cons_cons]
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact Or.inr (Or.inr hbN)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by simpa using hw)
  · push Not at hb
    refine ⟨u :: a :: p', ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · exact List.nodup_cons.mpr ⟨hu, hp⟩
    · intro e he
      simp only [pedges, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl hua
      · exact Or.inr he
    · intro e he; simp only [pedges, List.mem_cons]; exact Or.inr he
    · intro f hf huf
      obtain ⟨w, rfl, hw⟩ := edge_at hf huf
      rw [hb w hw]; simp [pedges]
    · simp [List.getLast?_cons_cons]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by simpa using hw)

lemma isP_of_two {q : List V} (hq : q.Nodup) {u v : V} (hu : u ∈ q) (hv : v ∈ q) (huv : u ≠ v) : IsP q := by
  refine ⟨hq, ?_⟩
  match q, hu, hv with
  | [], hu, _ => simp at hu
  | [c], hu, hv => simp at hu hv; exact absurd (hu.trans hv.symm) huv
  | _ :: _ :: _, _, _ => simp

/-- The core of a path between the neighbourhoods of `u` and `v`. -/
lemma core_path {F : Finset (Sym2 V)} (hc : Conn F) {u v : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F)
    (hu : u ∈ vs F) (hv : v ∈ vs F)
    (hcom : ∀ w w', w ∈ nb F u → w ∈ nb F v → w' ∈ nb F u → w' ∈ nb F v → w = w') :
    ∃ p a x, p.Nodup ∧ (∀ e ∈ pedges p, e ∈ F) ∧ p.head? = some a ∧ p.getLast? = some x ∧
      a ∈ nb F u ∧ x ∈ nb F v ∧ u ∉ p ∧ v ∉ p ∧ (∀ w ∈ nb F u, w ∈ p → w = a) ∧
      (∀ w ∈ nb F v, w ∈ p → w = x) ∧ (∀ w ∈ nb F u, w ∈ nb F v → w = x) := by
  by_cases hcm : ∃ c, c ∈ nb F u ∧ c ∈ nb F v
  · obtain ⟨c, hcu, hcv⟩ := hcm
    have hcu' : c ≠ u := by
      intro h'; subst h'; exact absurd (mem_nb.mp hcv) (by rw [Sym2.eq_swap]; exact hnuv)
    have hcv' : c ≠ v := by intro h'; subst h'; exact hnuv (mem_nb.mp hcu)
    refine ⟨[c], c, c, by simp, by simp [pedges], rfl, rfl, hcu, hcv, by simp [Ne.symm hcu'],
      by simp [Ne.symm hcv'], fun w _ hw => by simpa using hw, fun w _ hw => by simpa using hw,
      fun w hw hw' => hcom w c hw hw' hcu hcv⟩
  · push Not at hcm
    have hr := hc u hu v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    obtain ⟨l, hnd, hch, hlast⟩ := exists_nodup_chain hr
    have hl : l ≠ [] := by rintro rfl; simp at hlast; exact huv hlast
    have hlv : l.getLast hl = v := by rw [← hlast, List.getLast_cons hl]
    obtain ⟨M, hM⟩ : ∃ M, l = M ++ [v] := ⟨l.dropLast, by rw [← hlv, List.dropLast_append_getLast hl]⟩
    subst hM
    have hMne : M ≠ [] := by
      rintro rfl
      simp only [List.nil_append, List.isChain_cons_cons] at hch
      exact hnuv (gr_adj.mp hch.1).1
    obtain ⟨b, M', hbM⟩ := List.exists_cons_of_ne_nil hMne
    obtain ⟨M'', x, hxM⟩ := (List.eq_nil_or_concat M).resolve_left hMne
    rw [List.concat_eq_append] at hxM
    have hub : (gr F).Adj u b := by
      rw [hbM, List.cons_append, List.isChain_cons_cons] at hch; exact hch.1
    have hxv : (gr F).Adj x v := by
      have hinf : [x, v] <:+: u :: (M ++ [v]) := ⟨u :: M'', [], by simp [hxM]⟩
      have := hch.infix hinf
      simpa using this
    have hchM : List.IsChain (gr F).Adj M := hch.infix ⟨[u], [v], by simp⟩
    have hndM : M.Nodup := (List.nodup_cons.mp hnd).2.sublist (List.sublist_append_left _ _)
    have huM : u ∉ M := fun h' => (List.nodup_cons.mp hnd).1 (List.mem_append_left _ h')
    have hvM : v ∉ M := by
      have := (List.nodup_cons.mp hnd).2
      rw [List.nodup_append] at this
      exact fun h' => this.2.2 v h' v (by simp) rfl
    have hRe : ∀ e ∈ pedges M, e ∈ F.filter (fun e => u ∉ e ∧ v ∉ e) := by
      intro e he
      refine Finset.mem_filter.mpr ⟨pedges_sub_of_chain hchM e he, fun h' => huM ?_, fun h' => hvM ?_⟩
      · exact mem_of_mem_pedges he h'
      · exact mem_of_mem_pedges he h'
    have hreach : (gr (F.filter (fun e => u ∉ e ∧ v ∉ e))).Reachable b x := by
      have hc' := chain_of_pedges hndM hRe
      rw [hbM] at hc'
      have := chain_reach hc'
      have hx' : (b :: M').getLast (List.cons_ne_nil b M') = x := by
        have e : b :: M' = M'' ++ [x] := hbM.symm.trans hxM
        simp [e]
      rwa [hx'] at this
    obtain ⟨p, s₀, t₀, hst⟩ := st_path (R := F.filter (fun e => u ∉ e ∧ v ∉ e)) (S := nb F u) (T := nb F v)
      (mem_nb.mpr (gr_adj.mp hub).1) (mem_nb.mpr (by rw [Sym2.eq_swap]; exact (gr_adj.mp hxv).1)) hreach
    have hnot : ∀ w, w = u ∨ w = v → w ∉ p := by
      intro w hw hwp
      by_cases hp2 : 2 ≤ p.length
      · obtain ⟨e, he, hwe⟩ := exists_edge_of_mem hp2 hwp
        have := (Finset.mem_filter.mp (hst.edges e he)).2
        rcases hw with rfl | rfl
        · exact this.1 hwe
        · exact this.2 hwe
      · obtain ⟨c, rfl⟩ : ∃ c, p = [c] := by
          match p, hst.ne, hp2 with
          | [c], _, _ => exact ⟨c, rfl⟩
          | _ :: _ :: _, _, h' => simp at h'
        have h1 := hst.head; have h2 := hst.last
        simp at h1 h2; subst h1; subst h2
        exact hcm _ hst.hs hst.ht
    refine ⟨p, s₀, t₀, hst.nodup, fun e he => (Finset.mem_filter.mp (hst.edges e he)).1, hst.head, hst.last,
      hst.hs, hst.ht, hnot u (Or.inl rfl), hnot v (Or.inr rfl), fun w hw hwp => hst.onlyS w hwp hw,
      fun w hw hwp => hst.onlyT w hwp hw,
      fun w hw hw' => absurd hw' (hcm w hw)⟩

/-- A path containing all the edges of two non-adjacent vertices of degree at most 2 with at most one common
neighbour. -/
lemma path_two {F : Finset (Sym2 V)} (hll : Loopless F) (hc : Conn F) {u v : V} (huv : u ≠ v)
    (hnuv : s(u, v) ∉ F) (hu : u ∈ vs F) (hv : v ∈ vs F) (hdu : deg F u ≤ 2) (hdv : deg F v ≤ 2)
    (hcom : ∀ w w', w ∈ nb F u → w ∈ nb F v → w' ∈ nb F u → w' ∈ nb F v → w = w') :
    ∃ P, IsP P ∧ (∀ e ∈ pedges P, e ∈ F) ∧ ∀ f ∈ F, u ∈ f ∨ v ∈ f → f ∈ pedges P := by
  obtain ⟨p, a, x, hnd, hpF, hha, hlx, ha, hx, hup, hvp, honlyS, honlyT, hcx⟩ :=
    core_path hc huv hnuv hu hv hcom
  obtain ⟨q, hqnd, hqE, hpq, hqu, hql, hqv, huq⟩ :=
    ext_front hll hnd hha hup (mem_nb.mp ha) hdu honlyS
  have hvq : v ∉ q := by
    intro h'
    rcases hqv v h' with h' | h' | h'
    · exact hvp h'
    · exact huv h'.symm
    · exact hnuv (mem_nb.mp h')
  obtain ⟨r, hrnd, hrE, hqr, hrv, -, -, hvr⟩ :=
    ext_front (p := q.reverse) hll (List.nodup_reverse.mpr hqnd)
      (by rw [List.head?_reverse, hql, hlx]) (by simpa using hvq)
      (mem_nb.mp hx) hdv (by
        intro w hw hwq
        rw [List.mem_reverse] at hwq
        rcases hqv w hwq with h' | h' | h'
        · exact honlyT w hw h'
        · subst h'; exact absurd (mem_nb.mp hw) (by rw [Sym2.eq_swap]; exact hnuv)
        · exact hcx w h' hw)
  have hur : u ∈ r := by
    have : u ∈ q.reverse := List.mem_reverse.mpr huq
    obtain ⟨e, he, hue⟩ : ∃ e ∈ pedges q.reverse, u ∈ e := by
      obtain ⟨w, hw⟩ : ∃ w, w ∈ nb F u := ⟨a, ha⟩
      refine ⟨s(u, w), ?_, Sym2.mem_mk_left _ _⟩
      rw [pedges_reverse, List.mem_reverse]
      exact hqu _ (mem_nb.mp hw) (Sym2.mem_mk_left _ _)
    exact mem_of_mem_pedges (hqr e he) hue
  refine ⟨r, isP_of_two hrnd hur hvr huv, ?_, ?_⟩
  · intro e he
    rcases hrE e he with h' | h'
    · exact h'
    · rw [pedges_reverse, List.mem_reverse] at h'
      rcases hqE e h' with h'' | h''
      · exact h''
      · exact hpF e h''
  · intro f hf hfuv
    rcases hfuv with hf' | hf'
    · apply hqr
      rw [pedges_reverse, List.mem_reverse]
      exact hqu f hf hf'
    · exact hrv f hf hf'

namespace MinCE

variable {F : Finset (Sym2 V)}

lemma cyc4_eq {u a v b : V} : (cyc [u, a, v, b]).toFinset = {s(u, a), s(a, v), s(v, b), s(b, u)} := by
  ext e; simp [cyc_cons, pedges]

/-- Claim 5, low-degree cases: there are no two non-adjacent vertices of degree at most 2. -/
theorem low_pair (h : MinCE F) {u v : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hu : u ∈ vs F) (hv : v ∈ vs F)
    (hdu : deg F u ≤ 2) (hdv : deg F v ≤ 2) : False := by
  have hll := h.loopless
  by_cases hcom : ∀ w w', w ∈ nb F u → w ∈ nb F v → w' ∈ nb F u → w' ∈ nb F v → w = w'
  · obtain ⟨P, hP, hPF, hall⟩ := path_two hll h.conn huv hnuv hu hv hdu hdv hcom
    exact h.red_path hP hPF huv hu hv hall
  push Not at hcom
  obtain ⟨a, b, hau, hav, hbu, hbv, hab⟩ := hcom
  have hNu := nb_two hdu hau hbu hab
  have hNv := nb_two hdv hav hbv hab
  have hua : s(u, a) ∈ F := mem_nb.mp hau
  have hub : s(u, b) ∈ F := mem_nb.mp hbu
  have hva : s(v, a) ∈ F := mem_nb.mp hav
  have hvb : s(v, b) ∈ F := mem_nb.mp hbv
  have hne : ∀ {p q : V}, s(p, q) ∈ F → p ≠ q := fun hpq h' => hll _ hpq (Sym2.mk_isDiag_iff.mpr h')
  have hau' := hne hua; have hbu' := hne hub; have hav' := hne hva; have hbv' := hne hvb
  have hdu2 : deg F u = 2 := by
    have := Finset.card_le_card (show ({a, b} : Finset V) ⊆ nb F u by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
    rw [Finset.card_pair hab, ← deg_eq_card_nb] at this; omega
  have habF : s(a, b) ∈ F := h.claim3 hdu2 hua hub hab
  -- the rest without `u` and `v`
  have hedge_u : ∀ f ∈ F, u ∈ f → f = s(u, a) ∨ f = s(u, b) := by
    intro f hf hf'
    obtain ⟨w, rfl, hw⟩ := edge_at hf hf'
    rcases hNu w hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hedge_v : ∀ f ∈ F, v ∈ f → f = s(v, a) ∨ f = s(v, b) := by
    intro f hf hf'
    obtain ⟨w, rfl, hw⟩ := edge_at hf hf'
    rcases hNv w hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hFeq : F = F.filter (fun e => u ∉ e ∧ v ∉ e) ∪ (cyc [u, a, v, b]).toFinset := by
    rw [cyc4_eq]
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf
      by_cases hfu : u ∈ f
      · rcases hedge_u f hf hfu with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · by_cases hfv : v ∈ f
        · rcases hedge_v f hf hfv with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl ⟨hf, hfu, hfv⟩
    · rintro (⟨hf, -⟩ | rfl | rfl | rfl | rfl)
      · exact hf
      · exact hua
      · rw [Sym2.eq_swap]; exact hva
      · exact hvb
      · rw [Sym2.eq_swap]; exact hub
  have hGu : ∀ w ∈ vs (F.filter (fun e => u ∉ e ∧ v ∉ e)), w ≠ u ∧ w ≠ v := by
    intro w hw
    obtain ⟨f, hf, hwf⟩ := mem_vs.mp hw
    obtain ⟨-, hfu, hfv⟩ := Finset.mem_filter.mp hf
    exact ⟨fun h' => hfu (h' ▸ hwf), fun h' => hfv (h' ▸ hwf)⟩
  have habG : s(a, b) ∈ F.filter (fun e => u ∉ e ∧ v ∉ e) := by
    refine Finset.mem_filter.mpr ⟨habF, ?_, ?_⟩ <;> intro h' <;> rcases Sym2.mem_iff.mp h' with h' | h'
    · exact hau' h'
    · exact hbu' h'
    · exact hav' h'
    · exact hbv' h'
  have hvsG : vs (F.filter (fun e => u ∉ e ∧ v ∉ e)) = ((vs F).erase u).erase v := by
    ext w
    simp only [Finset.mem_erase]
    constructor
    · intro hw
      exact ⟨(hGu w hw).2, (hGu w hw).1, vs_mono (Finset.filter_subset _ _) hw⟩
    · rintro ⟨hwv, hwu, hw⟩
      obtain ⟨f, hf, hwf⟩ := mem_vs.mp hw
      by_cases hfu : u ∈ f
      · rcases hedge_u f hf hfu with rfl | rfl
        · rcases Sym2.mem_iff.mp hwf with rfl | rfl
          · exact absurd rfl hwu
          · exact mem_vs.mpr ⟨_, habG, Sym2.mem_mk_left _ _⟩
        · rcases Sym2.mem_iff.mp hwf with rfl | rfl
          · exact absurd rfl hwu
          · exact mem_vs.mpr ⟨_, habG, Sym2.mem_mk_right _ _⟩
      · by_cases hfv : v ∈ f
        · rcases hedge_v f hf hfv with rfl | rfl
          · rcases Sym2.mem_iff.mp hwf with rfl | rfl
            · exact absurd rfl hwv
            · exact mem_vs.mpr ⟨_, habG, Sym2.mem_mk_left _ _⟩
          · rcases Sym2.mem_iff.mp hwf with rfl | rfl
            · exact absurd rfl hwv
            · exact mem_vs.mpr ⟨_, habG, Sym2.mem_mk_right _ _⟩
        · exact mem_vs.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hfu, hfv⟩, hwf⟩
  have hcardG : (vs (F.filter (fun e => u ∉ e ∧ v ∉ e))).card + 2 = (vs F).card := by
    rw [hvsG]
    have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
    have h2 := Finset.card_erase_add_one hu
    omega
  -- what remains is connected
  have hconnG : Conn (F.filter (fun e => u ∉ e ∧ v ∉ e)) := by
    apply conn_of_root (r := a)
    have key : ∀ t, (gr F).Reachable a t → t = u ∨ t = v ∨
        (gr (F.filter (fun e => u ∉ e ∧ v ∉ e))).Reachable a t := by
      intro t ht
      rw [SimpleGraph.reachable_iff_reflTransGen] at ht
      induction ht with
      | refl => exact Or.inr (Or.inr SimpleGraph.Reachable.rfl)
      | @tail s t _ hst ih =>
        obtain ⟨hF, hst'⟩ := gr_adj.mp hst
        by_cases htu : t = u
        · exact Or.inl htu
        by_cases htv : t = v
        · exact Or.inr (Or.inl htv)
        right; right
        have hb : (gr (F.filter (fun e => u ∉ e ∧ v ∉ e))).Reachable a b :=
          (gr_adj.mpr ⟨habG, hab⟩).reachable
        by_cases hsu : s = u
        · subst hsu
          rcases hedge_u _ hF (Sym2.mem_mk_left _ _) with h' | h' <;>
            rcases Sym2.eq_iff.mp h' with ⟨-, rfl⟩ | ⟨h'', -⟩
          · exact SimpleGraph.Reachable.rfl
          · exact absurd h'' hau'
          · exact hb
          · exact absurd h'' hbu'
        by_cases hsv : s = v
        · subst hsv
          rcases hedge_v _ hF (Sym2.mem_mk_left _ _) with h' | h' <;>
            rcases Sym2.eq_iff.mp h' with ⟨-, rfl⟩ | ⟨h'', -⟩
          · exact SimpleGraph.Reachable.rfl
          · exact absurd h'' hav'
          · exact hb
          · exact absurd h'' hbv'
        rcases ih with h' | h' | ih
        · exact absurd h' hsu
        · exact absurd h' hsv
        have hG : s(s, t) ∈ F.filter (fun e => u ∉ e ∧ v ∉ e) := by
          refine Finset.mem_filter.mpr ⟨hF, ?_, ?_⟩ <;> intro h' <;> rcases Sym2.mem_iff.mp h' with h' | h'
          · exact hsu h'.symm
          · exact htu h'.symm
          · exact hsv h'.symm
          · exact htv h'.symm
        exact ih.trans (gr_adj.mpr ⟨hG, hst'⟩).reachable
    intro w hw
    have haF : a ∈ vs F := mem_vs.mpr ⟨_, hua, Sym2.mem_mk_right _ _⟩
    rcases key w (h.conn a haF w (vs_mono (Finset.filter_subset _ _) hw)) with h' | h' | h'
    · exact absurd h' (hGu w hw).1
    · exact absurd h' (hGu w hw).2
    · exact h'
  have h6 := h.six
  have huG : u ∉ vs (F.filter (fun e => u ∉ e ∧ v ∉ e)) := fun h' => (hGu u h').1 rfl
  have haG : a ∈ vs (F.filter (fun e => u ∉ e ∧ v ∉ e)) := mem_vs.mpr ⟨_, habG, Sym2.mem_mk_left _ _⟩
  have hcycF : ∀ f ∈ cyc [u, a, v, b], f ∉ F.filter (fun e => u ∉ e ∧ v ∉ e) := by
    intro f hf hfG
    obtain ⟨-, hfu, hfv⟩ := Finset.mem_filter.mp hfG
    simp [cyc_cons, pedges] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hfu (Sym2.mem_mk_left _ _)
    · exact hfv (Sym2.mem_mk_right _ _)
    · exact hfv (Sym2.mem_mk_left _ _)
    · exact hfu (Sym2.mem_mk_right _ _)
  have hnd4 : [u, a, v, b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hau', huv, hbu'⟩, ⟨Ne.symm hav', hab⟩, hbv'⟩
  rcases h.ih _ (by omega) (pkt_mono h.pkt (Finset.filter_subset _ _)) hconnG with ⟨D, hD, hl⟩ | hk | hk
  · obtain ⟨D', hD', hl'⟩ := add_short_cycle hD hnd4 (by simp) (by simp) hcycF ⟨a, by simp, haG⟩
    rw [← hFeq] at hD'
    exact h.bad ⟨D', hD', by omega⟩
  · have := hk.card_le; omega
  · obtain ⟨u', v', x', y', z', h5, hk5⟩ := hk
    have hc5 : (vs (F.filter (fun e => u ∉ e ∧ v ∉ e))).card = 5 := by
      have h1 := card_vs_k5m h5
      have h2 : vs (k5m u' v' x' y' z') ⊆ [u', x', y', v', z'].toFinset := fun w hw =>
        List.mem_toFinset.mpr (mem_vs_k5m hw)
      have h3 := (Finset.card_le_card h2).trans (List.toFinset_card_le _)
      rw [hk5]; simp at h3; omega
    have hw : u ∉ ({u', v', x', y', z'} : Finset V) := fun h' => huG (hk5 ▸ k5m_sub_vs h')
    obtain ⟨D, hD, hl⟩ := k5m_sub1 h5 hw (hk5 ▸ habG)
    rw [← hk5] at hD
    have hnd3 : [v, a, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
        not_false_eq_true]
      exact ⟨⟨hav', hbv'⟩, hab⟩
    have hnv : ∀ g ∈ sub1 (F.filter (fun e => u ∉ e ∧ v ∉ e)) a b u, v ∉ g := by
      intro g hg hvg
      simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with ⟨-, hG⟩ | rfl | rfl
      · exact (Finset.mem_filter.mp hG).2.2 hvg
      · rcases Sym2.mem_iff.mp hvg with h' | h'
        · exact hav' h'
        · exact huv h'.symm
      · rcases Sym2.mem_iff.mp hvg with h' | h'
        · exact huv h'.symm
        · exact hbv' h'
    obtain ⟨D', hD', hl'⟩ := add_short_cycle hD hnd3 (by simp) (by simp) (by
      intro f hf hfS
      simp only [cyc_cons, pedges, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact hnv _ hfS (Sym2.mem_mk_left _ _)
      · simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hfS
        rcases hfS with ⟨hne', -⟩ | h' | h'
        · exact hne' rfl
        · rcases Sym2.eq_iff.mp h' with ⟨-, h''⟩ | ⟨h'', -⟩
          · exact hbu' h''.symm
          · exact hau' h''.symm
        · rcases Sym2.eq_iff.mp h' with ⟨h'', -⟩ | ⟨h'', -⟩
          · exact hau' h''.symm
          · exact hab h''
      · exact hnv _ hfS (Sym2.mem_mk_right _ _)) ⟨a, by simp, by
        refine mem_vs.mpr ⟨s(a, u), ?_, Sym2.mem_mk_left _ _⟩
        simp [sub1]⟩
    have hFeq' : sub1 (F.filter (fun e => u ∉ e ∧ v ∉ e)) a b u ∪ (cyc [v, a, b]).toFinset = F := by
      ext f
      simp only [sub1, cyc_cons, pedges, List.cons_append, List.nil_append, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (((⟨-, hf, -⟩ | rfl | rfl)) | rfl | rfl | rfl)
        · exact hf
        · rw [Sym2.eq_swap]; exact hua
        · exact hub
        · exact hva
        · exact habF
        · rw [Sym2.eq_swap]; exact hvb
      · intro hf
        by_cases hfu : u ∈ f
        · rcases hedge_u f hf hfu with rfl | rfl
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr rfl))
        by_cases hfv : v ∈ f
        · rcases hedge_v f hf hfv with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        by_cases hfab : f = s(a, b)
        · exact Or.inr (Or.inr (Or.inl hfab))
        · exact Or.inl (Or.inl ⟨hfab, hf, hfu, hfv⟩)
    rw [hFeq'] at hD'
    exact h.bad ⟨D', hD', by omega⟩

end MinCE

end LeanAportes.GallaiTwoDegenerate
