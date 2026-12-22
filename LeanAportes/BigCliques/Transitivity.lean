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

public import Mathlib
public import LeanAportes.BigCliques.Parts

/-!
# Joined triangles

Lemma 8 of Cranston and Rabern for four parts: if the active `K₄` is joined to two isolated triangles
in different parts, the two triangles are joined to each other.
-/

@[expose] public section

open Finset

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma 8: two isolated triangles of different parts, both joined to the active `K₄`, are joined. -/
lemma joined_trans (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p : V → Fin 4}
    {j r s : Fin 4} (hrj : r ≠ j) (hsj : s ≠ j) (hrs : r ≠ s) {A R W : Finset V}
    (hA : Full G p j A 4) (hR : Full G p r R 3) (hW : Full G p s W 3)
    (hst : ∀ u ∈ A, IsState G p u) (hAR : ∀ a ∈ A, ∀ b ∈ R, G.Adj a b)
    (hAW : ∀ a ∈ A, ∀ b ∈ W, G.Adj a b) : ∀ y ∈ R, ∀ w ∈ W, G.Adj y w := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, w, hw, hyw⟩ := h
  obtain ⟨u, z, a, b, huz, hua, hub, hza, hzb, hab, hAe⟩ := card_eq_four.1 hA.card
  have huA : u ∈ A := by simp [hAe]
  have hzA : z ∈ A := by simp [hAe]
  have haA : a ∈ A := by simp [hAe]
  have hbA : b ∈ A := by simp [hAe]
  have hpu : p u ≠ s := by rw [hA.part u huA]; exact hsj.symm
  have hpz : p z ≠ r := by rw [hA.part z hzA]; exact hrj.symm
  have hpy : p y = r := hR.part y hy
  have hpw : p w = s := hW.part w hw
  have hout : ∀ (t : Fin 4) (T : Finset V) (e x : V), t ≠ j → Full G p t T 3 → e ∈ A → x ∈ T →
      (∀ a ∈ A, ∀ b ∈ T, G.Adj a b) → #(nb G p x j \ A) ≤ 1 := by
    intro t T e x htj hT he hx hAT
    have hpe : p e ≠ t := by rw [hA.part e he]; exact htj.symm
    have hq := swap_state hG hd (hst e he) hT hpe (hAT e he) hx
    have hle := outer_le hG hd hq (hA.erase he htj)
      (fun c hc => (hAT c (mem_of_mem_erase hc) x hx).symm)
    refine (card_le_card fun c hc => ?_).trans hle
    obtain ⟨hc1, hc2⟩ := mem_sdiff.1 hc
    obtain ⟨hc3, hc4⟩ := mem_nb.1 hc1
    have hce : c ≠ e := fun h => hc2 (h ▸ he)
    refine mem_sdiff.2 ⟨mem_nb.2 ⟨hc3, ?_⟩, fun h => hc2 (mem_of_mem_erase h)⟩
    rw [Function.update_of_ne hce]; exact hc4
  have hOw := hout s W u w hsj hW huA hw hAW
  have hOy := hout r R z y hrj hR hzA hy hAR
  obtain ⟨cs, ks, hcs, hks⟩ := recolor (hst u huA) hW hpu hw
    ((outer_le hG hd (hst u huA) hW (hAW u huA)).trans (by norm_num))
  obtain ⟨cr, kr, hcr, hkr⟩ := recolor (hst z hzA) hR hpz hy
    ((outer_le hG hd (hst z hzA) hR (hAR z hzA)).trans (by norm_num))
  obtain ⟨c0, hc0⟩ := hst u huA j
  obtain ⟨k, hk⟩ := exists_color (c := c0) (S := (nb G p w j \ A) ∪ (nb G p y j \ A))
    ((card_union_le _ _).trans (by omega))
  have hkw : ∀ x, p x = j → x ∉ A → G.Adj w x → c0 x ≠ k := fun x h1 h2 h3 =>
    hk x (mem_union_left _ (mem_sdiff.2 ⟨mem_nb.2 ⟨h3, h1⟩, h2⟩))
  have hky : ∀ x, p x = j → x ∉ A → G.Adj y x → c0 x ≠ k := fun x h1 h2 h3 =>
    hk x (mem_union_right _ (mem_sdiff.2 ⟨mem_nb.2 ⟨h3, h1⟩, h2⟩))
  have hwu : w ≠ u := fun h => hpu (h ▸ hpw)
  have hyz : y ≠ z := fun h => hpz (h ▸ hpy)
  have hwA : w ∉ A := fun h => hsj (hpw.symm.trans (hA.part w h))
  have hyA : y ∉ A := fun h => hrj (hpy.symm.trans (hA.part y h))
  have hyw' : y ≠ w := fun h => hrs (by rw [← hpy, ← hpw, h])
  have hyu : y ≠ u := fun h => hyA (h ▸ huA)
  have hwz : w ≠ z := fun h => hwA (h ▸ hzA)
  let q : V → Fin 4 := fun x => if x = u then s else if x = z then r else
    if x = w ∨ x = y then j else p x
  have qu : q u = s := by simp [q]
  have qz : q z = r := by simp [q, huz.symm]
  have qw : q w = j := by simp [q, hwu, hwz]
  have qy : q y = j := by simp [q, hyu, hyz]
  have qo : ∀ x, x ≠ u → x ≠ z → x ≠ w → x ≠ y → q x = p x := by
    intro x h1 h2 h3 h4; simp [q, h1, h2, h3, h4]
  apply hG
  apply glue q
  intro i
  have key : ∀ x, q x = i → (x = u ∧ i = s) ∨ (x = z ∧ i = r) ∨ ((x = w ∨ x = y) ∧ i = j) ∨
      (x ≠ u ∧ x ≠ z ∧ x ≠ w ∧ x ≠ y ∧ p x = i) := by
    intro x hx
    by_cases h1 : x = u
    · subst h1; exact Or.inl ⟨rfl, hx.symm.trans qu⟩
    by_cases h2 : x = z
    · subst h2; exact Or.inr (Or.inl ⟨rfl, hx.symm.trans qz⟩)
    by_cases h3 : x = w
    · subst h3; exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hx.symm.trans qw⟩))
    by_cases h4 : x = y
    · subst h4; exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hx.symm.trans qy⟩))
    exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, (qo x h1 h2 h3 h4).symm.trans hx⟩))
  by_cases hij : i = j
  · subst hij
    have mem : ∀ x, q x = i → (x = w ∨ x = y) ∨ x = a ∨ x = b ∨ (p x = i ∧ x ∉ A ∧ x ≠ u) := by
      intro x hx
      rcases key x hx with h | h | h | ⟨h1, h2, h3, h4, h5⟩
      · exact absurd h.2.symm hsj
      · exact absurd h.2.symm hrj
      · exact Or.inl h.1
      · by_cases hxA : x ∈ A
        · rw [hAe] at hxA; simp only [mem_insert, mem_singleton] at hxA; tauto
        · exact Or.inr (Or.inr (Or.inr ⟨h5, hxA, h1⟩))
    have haw : a ≠ w := fun h => hwA (h ▸ haA)
    have hay : a ≠ y := fun h => hyA (h ▸ haA)
    have hbw : b ≠ w := fun h => hwA (h ▸ hbA)
    have hby : b ≠ y := fun h => hyA (h ▸ hbA)
    let C : V → Fin 3 := fun x => if x = w ∨ x = y then k else if x = a then k + 1 else
      if x = b then k + 2 else c0 x
    have Cw : ∀ x, x = w ∨ x = y → C x = k := fun x h => by simp [C, h]
    have Ca : C a = k + 1 := by simp [C, haw, hay]
    have Cb : C b = k + 2 := by simp [C, hbw, hby, hab.symm]
    have Co : ∀ x, x ∉ A → ¬ (x = w ∨ x = y) → C x = c0 x := by
      intro x hx hx'
      have h1 : x ≠ a := fun h => hx (h ▸ haA)
      have h2 : x ≠ b := fun h => hx (h ▸ hbA)
      simp only [C, hx', h1, h2, ite_false]
    have k1 : k ≠ k + 1 := (by decide : ∀ k : Fin 3, k ≠ k + 1) k
    have k2 : k ≠ k + 2 := (by decide : ∀ k : Fin 3, k ≠ k + 2) k
    have k3 : k + 1 ≠ k + 2 := (by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) k
    have wo : ∀ x x', (x = w ∨ x = y) → p x' = i → x' ∉ A → G.Adj x x' → C x ≠ C x' := by
      intro x x' hx h1 h2 h3
      have hx' : ¬ (x' = w ∨ x' = y) := by
        rintro (rfl | rfl)
        · exact hsj (hpw.symm.trans h1)
        · exact hrj (hpy.symm.trans h1)
      rw [Cw x hx, Co x' h2 hx']
      rcases hx with rfl | rfl
      · exact (hkw x' h1 h2 h3).symm
      · exact (hky x' h1 h2 h3).symm
    refine ⟨C, fun x x' hx hx' hadj => ?_⟩
    have clo : ∀ e x, e ∈ A → p x = i → x ∉ A → ¬ G.Adj e x := fun e x he h1 h2 h3 =>
      h2 (hA.closed e he x h1 h3)
    rcases mem x hx with h | rfl | rfl | h <;> rcases mem x' hx' with h' | rfl | rfl | h'
    · exfalso
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      · exact hadj.ne rfl
      · exact hyw hadj.symm
      · exact hyw hadj
      · exact hadj.ne rfl
    · rw [Cw x h, Ca]; exact k1
    · rw [Cw x h, Cb]; exact k2
    · exact wo x x' h h'.1 h'.2.1 hadj
    · rw [Cw x' h', Ca]; exact k1.symm
    · exact absurd rfl hadj.ne
    · rw [Ca, Cb]; exact k3
    · exact absurd hadj (clo _ _ haA h'.1 h'.2.1)
    · rw [Cw x' h', Cb]; exact k2.symm
    · rw [Ca, Cb]; exact k3.symm
    · exact absurd rfl hadj.ne
    · exact absurd hadj (clo _ _ hbA h'.1 h'.2.1)
    · exact (wo x' x h' h.1 h.2.1 hadj.symm).symm
    · exact absurd hadj.symm (clo _ _ haA h.1 h.2.1)
    · exact absurd hadj.symm (clo _ _ hbA h.1 h.2.1)
    · have hx1 : ¬ (x = w ∨ x = y) := by
        rintro (rfl | rfl)
        · exact hsj (hpw.symm.trans h.1)
        · exact hrj (hpy.symm.trans h.1)
      have hx2 : ¬ (x' = w ∨ x' = y) := by
        rintro (rfl | rfl)
        · exact hsj (hpw.symm.trans h'.1)
        · exact hrj (hpy.symm.trans h'.1)
      rw [Co x h.2.1 hx1, Co x' h'.2.1 hx2]
      exact hc0 x x' h.1 h'.1 h.2.2 h'.2.2 hadj
  -- the other parts: one vertex enters and another leaves
  have other : ∀ (e o : V) (c : V → Fin 3) (l : Fin 3), p e ≠ i → Proper G p e i c →
      (∀ b, p b = i → G.Adj e b → b ≠ o → c b ≠ l) →
      (∀ x, q x = i → x = e ∨ (x ≠ e ∧ x ≠ o ∧ p x = i)) →
      ∃ c : V → Fin 3, ∀ a b, q a = i → q b = i → G.Adj a b → c a ≠ c b := by
    intro e o c l _ hc hl hm
    refine ⟨Function.update c e l, fun x x' hx hx' hadj => ?_⟩
    rcases hm x hx with rfl | ⟨h1, h2, h3⟩ <;> rcases hm x' hx' with rfl | ⟨h1', h2', h3'⟩
    · exact absurd rfl hadj.ne
    · rw [Function.update_self, Function.update_of_ne h1']; exact (hl x' h3' hadj h2').symm
    · rw [Function.update_self, Function.update_of_ne h1]; exact hl x h3 hadj.symm h2
    · rw [Function.update_of_ne h1, Function.update_of_ne h1']; exact hc x x' h3 h3' h1 h1' hadj
  by_cases his : i = s
  · subst his
    refine other u w cs ks hpu hcs hks fun x hx => ?_
    rcases key x hx with h | h | h | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl h.1
    · exact absurd h.2.symm hrs
    · exact absurd h.2 hij
    · exact Or.inr ⟨h1, h3, h5⟩
  by_cases hir : i = r
  · subst hir
    refine other z y cr kr hpz hcr hkr fun x hx => ?_
    rcases key x hx with h | h | h | ⟨h1, h2, h3, h4, h5⟩
    · exact absurd h.2 his
    · exact Or.inl h.1
    · exact absurd h.2 hij
    · exact Or.inr ⟨h2, h4, h5⟩
  · obtain ⟨c, hc⟩ := hst u huA i
    refine ⟨c, fun x x' hx hx' hadj => ?_⟩
    rcases key x hx with h | h | h | ⟨h1, -, -, -, h5⟩
    · exact absurd h.2 his
    · exact absurd h.2 hir
    · exact absurd h.2 hij
    rcases key x' hx' with h | h | h | ⟨h1', -, -, -, h5'⟩
    · exact absurd h.2 his
    · exact absurd h.2 hir
    · exact absurd h.2 hij
    exact hc x x' h5 h5' h1 h1' hadj

end BigCliques

end
