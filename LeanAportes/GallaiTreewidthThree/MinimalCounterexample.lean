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

public import LeanAportes.GallaiTreewidthThree.SmallCases

@[expose] public section

/-! # The minimal counterexample and Claim 1

`MinCE F` gathers what is known about a minimal counterexample to Theorem 3.2: a connected partial 3-tree that is
not Gallai, nor K3, nor K5−, and every graph with fewer vertices satisfies the theorem. Claim 1 says that it has no
reducing subgraph. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma reach_cc {R : Finset (Sym2 V)} {v a : V} (h : (gr R).Reachable v a) : (gr (cc R v)).Reachable v a := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail s t hvs hst ih =>
    obtain ⟨hF, hne⟩ := gr_adj.mp hst
    have hrs : (gr R).Reachable v s := (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hvs
    exact ih.trans (gr_adj.mpr ⟨edge_mem_comp hF (Sym2.mem_mk_left _ _) hrs, hne⟩).reachable

lemma conn_cc (R : Finset (Sym2 V)) (v : V) : Conn (cc R v) := by
  intro a ha b hb
  obtain ⟨e, he, hae⟩ := mem_vs.mp ha
  obtain ⟨e', he', hbe⟩ := mem_vs.mp hb
  exact (reach_cc ((mem_cc.mp he).2 a hae)).symm.trans (reach_cc ((mem_cc.mp he').2 b hbe))

/-- In a connected graph, each component of `F − E(H)` touches `H`. -/
lemma touch {F H : Finset (Sym2 V)} (hc : Conn F) (hHF : H ⊆ F) (hne : H.Nonempty) {v : V}
    (hv : v ∈ vs (F \ H)) : ∃ w ∈ vs (cc (F \ H) v), w ∈ vs H := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨e, he⟩ := hne
  obtain ⟨b, hb⟩ : ∃ b, b ∈ e := by
    induction e using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have hbF : b ∈ vs F := mem_vs.mpr ⟨e, hHF he, hb⟩
  have hvF : v ∈ vs F := vs_mono Finset.sdiff_subset hv
  have key : ∀ t, (gr F).Reachable v t → t ∈ vs (cc (F \ H) v) := by
    intro t ht
    rw [SimpleGraph.reachable_iff_reflTransGen] at ht
    induction ht with
    | refl => exact self_mem_vs_comp hv
    | @tail s t _ hst ih =>
      obtain ⟨hF, -⟩ := gr_adj.mp hst
      have hsH : s ∉ vs H := hno s ih
      have hnot : s(s, t) ∉ H := fun h => hsH (mem_vs.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
      have hR : s(s, t) ∈ F \ H := Finset.mem_sdiff.mpr ⟨hF, hnot⟩
      obtain ⟨e', he', hse'⟩ := mem_vs.mp ih
      have hrs := (mem_cc.mp he').2 s hse'
      exact mem_vs.mpr ⟨_, edge_mem_comp hR (Sym2.mem_mk_left _ _) hrs, Sym2.mem_mk_right _ _⟩
  exact hno b (key b (hc v hvF b hbF)) (mem_vs.mpr ⟨e, he, hb⟩)

lemma three_le_deg {F : Finset (Sym2 V)} {w p q r : V} (hp : s(w, p) ∈ F) (hq : s(w, q) ∈ F)
    (hr : s(w, r) ∈ F) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : 3 ≤ deg F w := by
  rw [deg_eq_card_nb]
  have : ({p, q, r} : Finset V) ⊆ nb F w := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_nb.mpr hp
    · exact mem_nb.mpr hq
    · exact mem_nb.mpr hr
  have := Finset.card_le_card this
  rwa [Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩] at this

lemma IsK3.two_le {G : Finset (Sym2 V)} (h : IsK3 G) {w : V} (hw : w ∈ vs G) : 2 ≤ deg G w := by
  obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := h
  have hm := mem_vs_tri hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact two_le_deg (by simp [tri]) (by simp [tri]) hbc
  · exact two_le_deg (b := c) (by simp [tri, Sym2.eq_swap]) (by simp [tri]) hac
  · exact two_le_deg (a := a) (b := b) (by simp [tri, Sym2.eq_swap]) (by simp [tri, Sym2.eq_swap]) hab

lemma IsK5m.three_le {G : Finset (Sym2 V)} (h : IsK5m G) {w : V} (hw : w ∈ vs G) : 3 ≤ deg G w := by
  obtain ⟨u, v, x, y, z, h5, rfl⟩ := h
  have hm := mem_vs_k5m hw
  obtain ⟨h1, h2, h3, h4, h5', h6, h7, h8, h9, h10⟩ := h5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact three_le_deg (p := x) (q := y) (r := z) (by simp [k5m]) (by simp [k5m]) (by simp [k5m]) h8 h9 h10
  · exact three_le_deg (p := u) (q := v) (r := y) (by simp [k5m, Sym2.eq_swap]) (by simp [k5m, Sym2.eq_swap])
      (by simp [k5m]) h1 h3 h6
  · exact three_le_deg (p := u) (q := v) (r := x) (by simp [k5m, Sym2.eq_swap]) (by simp [k5m, Sym2.eq_swap])
      (by simp [k5m, Sym2.eq_swap]) h1 h2 h5'
  · exact three_le_deg (p := x) (q := y) (r := z) (by simp [k5m]) (by simp [k5m]) (by simp [k5m]) h8 h9 h10
  · exact three_le_deg (p := u) (q := v) (r := x) (by simp [k5m, Sym2.eq_swap]) (by simp [k5m, Sym2.eq_swap])
      (by simp [k5m, Sym2.eq_swap]) h1 h2 h5'

/-- A vertex of degree 1 rules out K3 and K5−. -/
lemma not_exc_of_deg1 {G : Finset (Sym2 V)} {w : V} (hw : deg G w = 1) : ¬ IsK3 G ∧ ¬ IsK5m G := by
  have hwv : w ∈ vs G := deg_pos_iff.mp (by omega)
  exact ⟨fun h => by have := h.two_le hwv; omega, fun h => by have := h.three_le hwv; omega⟩

/-- Minimal counterexample to Theorem 3.2. -/
structure MinCE (F : Finset (Sym2 V)) : Prop where
  pkt : PKT 3 F
  conn : Conn F
  bad : ¬ Good F
  nk3 : ¬ IsK3 F
  nk5 : ¬ IsK5m F
  ih : ∀ G : Finset (Sym2 V), (vs G).card < (vs F).card → PKT 3 G → Conn G → Good G ∨ IsK3 G ∨ IsK5m G

namespace MinCE

variable {F : Finset (Sym2 V)}

lemma six (h : MinCE F) : 6 ≤ (vs F).card := by
  by_contra h6
  exact h.bad (small h.pkt h.conn (by omega) h.nk3 h.nk5)

lemma loopless (h : MinCE F) : Loopless F := pkt_loopless h.pkt

/-- Claim 1: the minimal counterexample has no reducing subgraph. -/
theorem no_red (h : MinCE F) {H : Finset (Sym2 V)} {D : List (List V)} (hHF : H ⊆ F) (hD : IsDec H D)
    (hne : D ≠ []) (hiso : 2 * D.length + (vs (F \ H)).card ≤ (vs F).card) : False := by
  apply h.bad
  have hHne : H.Nonempty := by
    obtain ⟨p, D', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨hnd, hlen⟩ := hD.1 p List.mem_cons_self
    obtain ⟨a, b, R, rfl⟩ : ∃ a b R, p = a :: b :: R := by
      match p, hlen with
      | a :: b :: R, _ => exact ⟨a, b, R, rfl⟩
    exact ⟨s(a, b), hD.mem List.mem_cons_self (by simp)⟩
  have hlen : 1 ≤ D.length := List.length_pos_of_ne_nil hne
  refine reducing hHF hD hiso fun v hv => ?_
  have hsub : cc (F \ H) v ⊆ F := (comp_subset _ _).trans Finset.sdiff_subset
  have hlt : (vs (cc (F \ H) v)).card < (vs F).card := by
    have := Finset.card_le_card (vs_mono (comp_subset (F \ H) v)); omega
  rcases h.ih _ hlt (pkt_mono h.pkt hsub) (conn_cc _ _) with hg | hk | hk
  · exact Or.inl hg
  · exact Or.inr ⟨Or.inl hk, touch h.conn hHF hHne hv⟩
  · exact Or.inr ⟨Or.inr hk, touch h.conn hHF hHne hv⟩

end MinCE

end LeanAportes.GallaiTwoDegenerate
