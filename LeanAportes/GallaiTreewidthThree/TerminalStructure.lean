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

public import LeanAportes.GallaiTreewidthThree.PropertyTwo

@[expose] public section

/-! # Structure of a 3-tree from its terminals

Two lemmas on 3-trees, by induction removing terminals. `cover`: if the neighbours of every terminal outside a
4-clique `X` are in `X`, every vertex is in `X` or is a terminal. `dc_forest`: if every terminal is adjacent to two
adjacent vertices `a` and `b`, every nonempty set of vertices without `a` or `b` has one with at most one neighbour
in the set (this is the part of Proposition 3.1 of Botler, Sambinelli, Coelho and Lee that is used; the adjacency
of `a` and `b` is the hypothesis that its induction needs and its statement does not require). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma deg_filter_out (T : Finset (Sym2 V)) {w t : V} (hwt : w ≠ t) :
    deg (T.filter (t ∉ ·)) w = deg (T.erase s(w, t)) w := by
  unfold deg
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨heT, hte⟩, hwe⟩
    exact ⟨⟨fun h' => hte (h' ▸ Sym2.mem_mk_right _ _), heT⟩, hwe⟩
  · rintro ⟨⟨hne, heT⟩, hwe⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hwe
    refine ⟨⟨heT, fun h' => ?_⟩, hwe⟩
    rcases Sym2.mem_iff.mp h' with h' | h'
    · exact hwt h'.symm
    · exact hne (by rw [h'])

lemma deg_filter_out_of {T : Finset (Sym2 V)} {w t : V} (hwt : w ≠ t) (hn : s(w, t) ∉ T) :
    deg (T.filter (t ∉ ·)) w = deg T w := by
  rw [deg_filter_out T hwt, Finset.erase_eq_of_notMem hn]

lemma deg_eq_card_nbr {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag) (u : V) : deg T u = (nbr T u).card := by
  unfold deg
  have : T.filter (fun e => u ∈ e) = (nbr T u).image (fun w => s(u, w)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, mem_nbr]
    constructor
    · rintro ⟨heT, hue⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
      refine ⟨w, ⟨fun h' => hT _ heT (by rw [h']; exact Sym2.mk_isDiag_iff.mpr rfl), heT⟩, rfl⟩
    · rintro ⟨w, ⟨-, hw⟩, rfl⟩
      exact ⟨hw, Sym2.mem_mk_left _ _⟩
  rw [this, Finset.card_image_of_injective _ (fun x y h' => by
    rcases Sym2.eq_iff.mp h' with ⟨-, h''⟩ | ⟨h1, h2⟩
    · exact h''
    · rw [← h1, h2])]

namespace KTree

theorem cover_aux : ∀ (n : ℕ) {W : Finset V} {T : Finset (Sym2 V)}, W.card = n → KTree 3 W T →
    ∀ {X : Finset V}, X ⊆ W → X.card = 4 → IsClq T X → (∀ u ∈ W, deg T u = 3 → u ∉ X → nbr T u ⊆ X) →
    ∀ w ∈ W, w ∈ X ∨ deg T w = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W T hn h X hXW hX4 hXc hP w hw
  by_cases hW5 : W.card ≤ 4
  · have : X = W := Finset.eq_of_subset_of_card_le hXW (by omega)
    exact Or.inl (this ▸ hw)
  obtain ⟨u, huW, v, hvW, huv, hdu, hdv⟩ := h.two_terms (by omega)
  have hnuv := h.nonadj (by omega) huW hdu hdv huv
  obtain ⟨t, htW, hdt, htX⟩ : ∃ t ∈ W, deg T t = 3 ∧ t ∉ X := by
    by_cases hu : u ∈ X
    · by_cases hv : v ∈ X
      · exact absurd (hXc u hu v hv huv) hnuv
      · exact ⟨v, hvW, hdv, hv⟩
    · exact ⟨u, huW, hdu, hu⟩
  obtain ⟨hR, -⟩ := h.remove (by omega) htW hdt
  have hnt : ∀ y, y ∉ X → y ≠ t → s(y, t) ∉ T := by
    intro y hy hyt h'
    exact hy (hP t htW hdt htX (mem_nbr.mpr ⟨hyt, by rw [Sym2.eq_swap]; exact h'⟩))
  have hXne : ∀ x ∈ X, x ≠ t := fun x hx h' => htX (h' ▸ hx)
  have IH := ih (W.erase t).card (by rw [Finset.card_erase_of_mem htW]; omega) rfl hR
    (X := X) (fun x hx => Finset.mem_erase.mpr ⟨hXne x hx, hXW hx⟩) hX4
    (fun x hx y hy hxy => Finset.mem_filter.mpr ⟨hXc x hx y hy hxy, by
      rw [Sym2.mem_iff, not_or]; exact ⟨(hXne x hx).symm, (hXne y hy).symm⟩⟩)
    (fun y hy hdy hyX => by
      have hyt : y ≠ t := (Finset.mem_erase.mp hy).1
      rw [deg_filter_out_of hyt (hnt y hyX hyt)] at hdy
      intro z hz
      obtain ⟨hzy, hz'⟩ := mem_nbr.mp hz
      exact hP y (Finset.mem_erase.mp hy).2 hdy hyX (mem_nbr.mpr ⟨hzy, (Finset.mem_filter.mp hz').1⟩))
  by_cases hwt : w = t
  · exact Or.inr (hwt ▸ hdt)
  rcases IH w (Finset.mem_erase.mpr ⟨hwt, hw⟩) with h' | h'
  · exact Or.inl h'
  · by_cases hwX : w ∈ X
    · exact Or.inl hwX
    · rw [deg_filter_out_of hwt (hnt w hwX hwt)] at h'
      exact Or.inr h'

theorem cover {W : Finset V} {T : Finset (Sym2 V)} (h : KTree 3 W T) {X : Finset V} (hXW : X ⊆ W)
    (hX4 : X.card = 4) (hXc : IsClq T X) (hP : ∀ u ∈ W, deg T u = 3 → u ∉ X → nbr T u ⊆ X) :
    ∀ w ∈ W, w ∈ X ∨ deg T w = 3 :=
  cover_aux _ rfl h hXW hX4 hXc hP

theorem dc_aux : ∀ (n : ℕ) {W : Finset V} {T : Finset (Sym2 V)}, W.card = n → KTree 3 W T →
    ∀ {a b : V}, a ∈ W → b ∈ W → s(a, b) ∈ T →
    (∀ u ∈ W, deg T u = 3 → u ≠ a → u ≠ b → s(u, a) ∈ T ∧ s(u, b) ∈ T) →
    ∀ X ⊆ W, X.Nonempty → a ∉ X → b ∉ X → ∃ v ∈ X, (X.filter fun w => s(v, w) ∈ T).card ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W T hn h a b haW hbW hab hP X hXW hXne haX hbX
  have hdiag : ∀ e ∈ T, ¬ e.IsDiag := fun e he => (h.edge e he).2
  have hloop : ∀ y, s(y, y) ∉ T := fun y h' => hdiag _ h' (Sym2.mk_isDiag_iff.mpr rfl)
  have hab' : a ≠ b := h.ne_of_mem hab
  have hself : ∀ v, v ∈ X → (X.filter fun w => s(v, w) ∈ T) ⊆ X.erase v := by
    intro v _ y hy
    obtain ⟨hyX, hy'⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨fun h' => hloop v (h' ▸ hy'), hyX⟩
  by_cases hW5 : W.card ≤ 4
  · obtain ⟨v, hv⟩ := hXne
    refine ⟨v, hv, ?_⟩
    have h1 : X ⊆ (W.erase a).erase b := fun y hy =>
      Finset.mem_erase.mpr ⟨fun h' => hbX (h' ▸ hy), Finset.mem_erase.mpr ⟨fun h' => haX (h' ▸ hy), hXW hy⟩⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab'.symm, hbW⟩), Finset.card_erase_of_mem haW] at h2
    have h3 := Finset.card_le_card (hself v hv)
    rw [Finset.card_erase_of_mem hv] at h3
    omega
  obtain ⟨u, huW, v, hvW, huv, hdu, hdv⟩ := h.two_terms (by omega)
  have hnuv := h.nonadj (by omega) huW hdu hdv huv
  obtain ⟨t, htW, hdt, hta, htb⟩ : ∃ t ∈ W, deg T t = 3 ∧ t ≠ a ∧ t ≠ b := by
    by_cases hua : u = a
    · by_cases hvb : v = b
      · rw [hua, hvb] at hnuv; exact absurd hab hnuv
      · exact ⟨v, hvW, hdv, fun h' => huv (hua.trans h'.symm), hvb⟩
    by_cases hub : u = b
    · by_cases hva : v = a
      · rw [hub, hva, Sym2.eq_swap] at hnuv; exact absurd hab hnuv
      · exact ⟨v, hvW, hdv, hva, fun h' => huv (hub.trans h'.symm)⟩
    exact ⟨u, huW, hdu, hua, hub⟩
  obtain ⟨hR, hclq⟩ := h.remove (by omega) htW hdt
  obtain ⟨hta', htb'⟩ := hP t htW hdt hta htb
  have haN : a ∈ nbr T t := mem_nbr.mpr ⟨hta.symm, hta'⟩
  have hbN : b ∈ nbr T t := mem_nbr.mpr ⟨htb.symm, htb'⟩
  by_cases htX : t ∈ X
  · refine ⟨t, htX, ?_⟩
    have hsub : (X.filter fun w => s(t, w) ∈ T) ⊆ ((nbr T t).erase a).erase b := by
      intro y hy
      obtain ⟨hyX, hy'⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_erase.mpr ⟨fun h' => hbX (h' ▸ hyX), Finset.mem_erase.mpr ⟨fun h' => haX (h' ▸ hyX), ?_⟩⟩
      exact mem_nbr.mpr ⟨fun h' => hloop t (h' ▸ hy'), hy'⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab'.symm, hbN⟩), Finset.card_erase_of_mem haN,
      ← deg_eq_card_nbr hdiag, hdt] at hc
    omega
  have hXt : ∀ x ∈ X, x ≠ t := fun x hx h' => htX (h' ▸ hx)
  obtain ⟨v0, hv0, hc⟩ := ih (W.erase t).card (by rw [Finset.card_erase_of_mem htW]; omega) rfl hR
    (a := a) (b := b) (Finset.mem_erase.mpr ⟨hta.symm, haW⟩) (Finset.mem_erase.mpr ⟨htb.symm, hbW⟩)
    (Finset.mem_filter.mpr ⟨hab, by rw [Sym2.mem_iff, not_or]; exact ⟨hta, htb⟩⟩)
    (fun y hy hdy hya hyb => by
      have hyt : y ≠ t := (Finset.mem_erase.mp hy).1
      have hin : ∀ z, z ≠ t → s(y, z) ∈ T → s(y, z) ∈ T.filter (t ∉ ·) := fun z hzt hz =>
        Finset.mem_filter.mpr ⟨hz, by rw [Sym2.mem_iff, not_or]; exact ⟨hyt.symm, hzt.symm⟩⟩
      by_cases hyT : s(y, t) ∈ T
      · have hyN : y ∈ nbr T t := mem_nbr.mpr ⟨hyt, by rw [Sym2.eq_swap]; exact hyT⟩
        exact ⟨hin a hta.symm (hclq y hyN a haN hya), hin b htb.symm (hclq y hyN b hbN hyb)⟩
      · rw [deg_filter_out_of hyt hyT] at hdy
        obtain ⟨h1, h2⟩ := hP y (Finset.mem_erase.mp hy).2 hdy hya hyb
        exact ⟨hin a hta.symm h1, hin b htb.symm h2⟩)
    X (fun x hx => Finset.mem_erase.mpr ⟨hXt x hx, hXW hx⟩) ⟨_, hXne.choose_spec⟩ haX hbX
  refine ⟨v0, hv0, le_trans (Finset.card_le_card ?_) hc⟩
  intro y hy
  obtain ⟨hyX, hy'⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyX, Finset.mem_filter.mpr ⟨hy', by
    rw [Sym2.mem_iff, not_or]; exact ⟨(hXt v0 hv0).symm, (hXt y hyX).symm⟩⟩⟩

theorem dc_forest {W : Finset V} {T : Finset (Sym2 V)} (h : KTree 3 W T) {a b : V} (haW : a ∈ W) (hbW : b ∈ W)
    (hab : s(a, b) ∈ T) (hP : ∀ u ∈ W, deg T u = 3 → u ≠ a → u ≠ b → s(u, a) ∈ T ∧ s(u, b) ∈ T)
    {X : Finset V} (hXW : X ⊆ W) (hXne : X.Nonempty) (haX : a ∉ X) (hbX : b ∉ X) :
    ∃ v ∈ X, (X.filter fun w => s(v, w) ∈ T).card ≤ 1 :=
  dc_aux _ rfl h haW hbW hab hP X hXW hXne haX hbX

end KTree

end LeanAportes.GallaiTwoDegenerate
