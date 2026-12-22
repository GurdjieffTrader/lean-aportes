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
public import LeanAportes.BigCliques.Transversals

/-!
# Cliques of 10 vertices in a graph of maximum degree 14

King's theorem needs `2 (Δ + 1) < 3 ω`. For `Δ ≥ 14` and `ω = Δ - 4` that fails only at `Δ = 14`. There,
three 10-cliques `A`, `B`, `C` such that `B` meets the other two have a common vertex (`limit_triple`).
Otherwise `B` is the disjoint union of `Y = A ∩ B` and `Z = B ∩ C`, both of size 5, no vertex of `A \ B`
is adjacent to a vertex of `Z`, and a colouring of the rest of the graph with 13 colours extends to `G`:
two vertices of `A \ B` take the same colours as two vertices of `Z`, and that leaves five colours for
`Y`. This argument replaces Lemmas 11, 12 and 14 of Cranston and Rabern, which go through list
colourings.
-/

@[expose] public section

open Finset SimpleGraph

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
/-- Greedy choice: with lists of at least `#S` colours, the vertices of `S` can get distinct colours. -/
lemma greedy {C : Type*} [DecidableEq C] [Inhabited C] (S : Finset V) (A : V → Finset C)
    (h : ∀ s ∈ S, #S ≤ #(A s)) :
    ∃ g : V → C, (∀ s ∈ S, g s ∈ A s) ∧ ∀ s ∈ S, ∀ t ∈ S, s ≠ t → g s ≠ g t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => default, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨g, hg, hi⟩ := ih fun s hs => by
      have := h s (mem_insert_of_mem hs)
      rw [card_insert_of_notMem ha] at this; omega
    have h1 := h a (mem_insert_self _ _)
    rw [card_insert_of_notMem ha] at h1
    obtain ⟨c, hc, hcn⟩ := exists_mem_notMem_of_card_lt_card (s := S.image g) (t := A a)
      (card_image_le.trans_lt (by omega))
    have hne : ∀ s ∈ S, s ≠ a := fun s hs e => ha (e ▸ hs)
    refine ⟨Function.update g a c, fun s hs => ?_, fun s hs t ht hst => ?_⟩
    · rcases mem_insert.1 hs with rfl | hs
      · rw [Function.update_self]; exact hc
      · rw [Function.update_of_ne (hne s hs)]; exact hg s hs
    · rcases mem_insert.1 hs with rfl | hs' <;> rcases mem_insert.1 ht with rfl | ht'
      · exact absurd rfl hst
      · rw [Function.update_self, Function.update_of_ne (hne t ht')]
        exact fun e => hcn (mem_image.2 ⟨t, ht', e.symm⟩)
      · rw [Function.update_self, Function.update_of_ne (hne s hs')]
        exact fun e => hcn (mem_image.2 ⟨s, hs', e⟩)
      · rw [Function.update_of_ne (hne s hs'), Function.update_of_ne (hne t ht')]
        exact hi s hs' t ht' hst

/-- Two 10-cliques that meet have at least 5 common vertices. -/
lemma five_le_inter (hd : ∀ v, G.degree v ≤ 14) {K₁ K₂ : Finset V} (h₁ : G.IsNClique 10 K₁)
    (h₂ : G.IsNClique 10 K₂) (hne : (K₁ ∩ K₂).Nonempty) : 5 ≤ #(K₁ ∩ K₂) := by
  have := (King.card_union_le_and_two_mul_le_of_inter_nonempty h₁ h₂ hne).2
  have := G.maxDegree_le_of_forall_degree_le 14 hd
  omega

/-- If they have exactly 5, all neighbours of a common vertex are in their union. -/
lemma mem_union_of_adj (hd : ∀ v, G.degree v ≤ 14) {K₁ K₂ : Finset V} (h₁ : G.IsNClique 10 K₁)
    (h₂ : G.IsNClique 10 K₂) (hc : #(K₁ ∩ K₂) = 5) {y v : V} (hy : y ∈ K₁ ∩ K₂)
    (hv : G.Adj y v) : v ∈ K₁ ∪ K₂ := by
  obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
  have hsub : (K₁ ∪ K₂).erase y ⊆ G.neighborFinset y := by
    intro w hw
    obtain ⟨hwy, hwu⟩ := mem_erase.1 hw
    rw [mem_neighborFinset]
    exact (mem_union.1 hwu).elim (fun h => h₁.isClique hy1 h hwy.symm)
      (fun h => h₂.isClique hy2 h hwy.symm)
  have hcard : #(G.neighborFinset y) ≤ #((K₁ ∪ K₂).erase y) := by
    rw [card_erase_of_mem (mem_union_left _ hy1), card_neighborFinset_eq_degree]
    have := card_union_add_card_inter K₁ K₂
    rw [h₁.card_eq, h₂.card_eq] at this
    have := hd y
    omega
  have := eq_of_subset_of_card_le hsub hcard
  exact mem_of_mem_erase (this ▸ (mem_neighborFinset _ _ _).2 hv)

/-- Three 10-cliques, the second of which meets the other two, have a common vertex. -/
lemma limit_triple (hd : ∀ v, G.degree v ≤ 14) (hcl : ∀ K : Finset V, ¬ G.IsNClique 11 K)
    (hcrit : ∀ v w, G.Adj v w →
      ∃ f : V → Fin 13, ∀ a b, a ≠ v → b ≠ v → G.Adj a b → f a ≠ f b)
    (hncol : ¬ ∃ f : V → Fin 13, ∀ a b, G.Adj a b → f a ≠ f b) {A B C : Finset V}
    (hA : G.IsNClique 10 A) (hB : G.IsNClique 10 B) (hC : G.IsNClique 10 C)
    (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty) : ((A ∩ B) ∩ (B ∩ C)).Nonempty := by
  by_contra hne
  have hdis : Disjoint (A ∩ B) (B ∩ C) := by
    rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 hne
  have y5 := five_le_inter hd hA hB hAB
  have z5 := five_le_inter hd hB hC hBC
  have hsub : (A ∩ B) ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis, hB.card_eq] at hle
  have hBe : (A ∩ B) ∪ (B ∩ C) = B := eq_of_subset_of_card_le hsub (by
    rw [card_union_of_disjoint hdis, hB.card_eq]; omega)
  have hY : #(A ∩ B) = 5 := by omega
  have hZ : #(B ∩ C) = 5 := by omega
  have hX : #(A \ B) = 5 := by
    have := card_sdiff_add_card_inter A B; rw [hA.card_eq] at this; omega
  have hW : #(C \ B) = 5 := by
    have := card_sdiff_add_card_inter C B; rw [hC.card_eq, inter_comm] at this; omega
  have hNy : ∀ y ∈ A ∩ B, ∀ v, G.Adj y v → v ∈ A ∪ B := fun y hy v hv =>
    mem_union_of_adj hd hA hB hY hy hv
  have hNz : ∀ z ∈ B ∩ C, ∀ v, G.Adj z v → v ∈ B ∪ C := fun z hz v hv =>
    mem_union_of_adj hd hB hC hZ hz hv
  have hBcase : ∀ b ∈ B, b ∈ A ∩ B ∨ b ∈ B ∩ C := fun b hb => by
    rw [← hBe] at hb; exact mem_union.1 hb
  have hXC : ∀ x ∈ A \ B, x ∉ C := by
    intro x hx hxC
    obtain ⟨hxA, hxB⟩ := mem_sdiff.1 hx
    refine hcl (insert x B) (hB.insert fun b hb => ?_)
    have hxb : x ≠ b := fun e => hxB (e ▸ hb)
    rcases hBcase b hb with h | h
    · exact hA.isClique hxA (mem_inter.1 h).1 hxb
    · exact hC.isClique hxC (mem_inter.1 h).2 hxb
  have hXZ : ∀ x ∈ A \ B, ∀ z ∈ B ∩ C, ¬ G.Adj x z := by
    intro x hx z hz hxz
    rcases mem_union.1 (hNz z hz x hxz.symm) with h | h
    · exact (mem_sdiff.1 hx).2 h
    · exact hXC x hx h
  -- a colouring of the graph outside `A ∪ B`
  obtain ⟨y₀, hy₀⟩ := hAB
  obtain ⟨w₀, hw₀, hwy₀⟩ := exists_mem_ne (by rw [hA.card_eq]; norm_num : 1 < #A) y₀
  obtain ⟨f, hf⟩ := hcrit y₀ w₀ (hA.isClique (mem_inter.1 hy₀).1 hw₀ hwy₀.symm)
  have hf' : ∀ a b, a ∉ A ∪ B → b ∉ A ∪ B → G.Adj a b → f a ≠ f b := fun a b ha hb =>
    hf a b (fun e => ha (e ▸ mem_union_left _ (mem_inter.1 hy₀).1))
      (fun e => hb (e ▸ mem_union_left _ (mem_inter.1 hy₀).1))
  -- lists of free colours
  let M : Finset (Fin 13) := univ \ (C \ B).image f
  let Q : V → Finset (Fin 13) := fun x => univ \ ((G.neighborFinset x) \ (A ∪ B)).image f
  have hM : 8 ≤ #M := by
    have h1 := card_image_le (s := C \ B) (f := f)
    have h2 := card_sdiff_add_card_inter (univ : Finset (Fin 13)) ((C \ B).image f)
    rw [univ_inter, card_univ, Fintype.card_fin] at h2
    show 8 ≤ #(univ \ (C \ B).image f); omega
  have hQ : ∀ x ∈ A \ B, 8 ≤ #(Q x) := by
    intro x hx
    have hxA := (mem_sdiff.1 hx).1
    have h0 : A.erase x ⊆ G.neighborFinset x := fun w hw => by
      rw [mem_neighborFinset]
      exact hA.isClique hxA (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm
    have h1 : #((G.neighborFinset x) \ (A ∪ B)) ≤ 5 := by
      have h2 : (G.neighborFinset x) \ (A ∪ B) ⊆ (G.neighborFinset x) \ A.erase x :=
        sdiff_subset_sdiff le_rfl ((erase_subset _ _).trans subset_union_left)
      have h3 := card_le_card h2
      rw [card_sdiff_of_subset h0, card_erase_of_mem hxA, hA.card_eq,
        card_neighborFinset_eq_degree] at h3
      have := hd x
      omega
    have h4 := card_image_le (s := (G.neighborFinset x) \ (A ∪ B)) (f := f)
    have h5 := card_sdiff_add_card_inter (univ : Finset (Fin 13))
      (((G.neighborFinset x) \ (A ∪ B)).image f)
    rw [univ_inter, card_univ, Fintype.card_fin] at h5
    show 8 ≤ #(univ \ ((G.neighborFinset x) \ (A ∪ B)).image f); omega
  have hQM : ∀ x ∈ A \ B, 3 ≤ #(Q x ∩ M) := by
    intro x hx
    have h1 := card_union_add_card_inter (Q x) M
    have h2 := card_le_univ (Q x ∪ M)
    rw [Fintype.card_fin] at h2
    have := hQ x hx
    omega
  -- two vertices of `A \ B` with different colours that are also free for `B ∩ C`
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := one_lt_card.1 (by omega : 1 < #(A \ B))
  obtain ⟨m₁, hm₁⟩ : (Q x₁ ∩ M).Nonempty := card_pos.1 (by have := hQM x₁ hx₁; omega)
  obtain ⟨m₂, hm₂, hm12⟩ := exists_mem_ne (by have := hQM x₂ hx₂; omega : 1 < #(Q x₂ ∩ M)) m₁
  obtain ⟨gR, hgR, hgRi⟩ := greedy (((A \ B).erase x₁).erase x₂)
    (fun x => ((Q x).erase m₁).erase m₂) (fun x hx => by
      have hxX := mem_of_mem_erase (mem_of_mem_erase hx)
      have h1 := hQ x hxX
      have h2 := pred_card_le_card_erase (s := Q x) (a := m₁)
      have h3 := pred_card_le_card_erase (s := (Q x).erase m₁) (a := m₂)
      rw [card_erase_of_mem (mem_erase.2 ⟨h12.symm, hx₂⟩), card_erase_of_mem hx₁, hX]
      omega)
  let gX : V → Fin 13 := fun x => if x = x₁ then m₁ else if x = x₂ then m₂ else gR x
  have gX1 : gX x₁ = m₁ := by simp [gX]
  have gX2 : gX x₂ = m₂ := by simp [gX, h12.symm]
  have gXo : ∀ x, x ≠ x₁ → x ≠ x₂ → gX x = gR x := fun x h1 h2 => by simp [gX, h1, h2]
  have hR : ∀ x ∈ A \ B, x ≠ x₁ → x ≠ x₂ → gR x ≠ m₁ ∧ gR x ≠ m₂ ∧ gR x ∈ Q x := by
    intro x hx h1 h2
    have := hgR x (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hx⟩⟩)
    simp only [mem_erase] at this
    exact ⟨this.2.1, this.1, this.2.2⟩
  have gXQ : ∀ x ∈ A \ B, gX x ∈ Q x := by
    intro x hx
    by_cases h1 : x = x₁
    · rw [h1, gX1]; exact (mem_inter.1 hm₁).1
    by_cases h2 : x = x₂
    · rw [h2, gX2]; exact (mem_inter.1 hm₂).1
    rw [gXo x h1 h2]; exact (hR x hx h1 h2).2.2
  have gXi : ∀ x ∈ A \ B, ∀ x' ∈ A \ B, x ≠ x' → gX x ≠ gX x' := by
    intro x hx x' hx' hxx
    by_cases h1 : x = x₁
    · subst h1
      by_cases h2 : x' = x₂
      · subst h2; rw [gX1, gX2]; exact hm12.symm
      · rw [gX1, gXo x' hxx.symm h2]; exact (hR x' hx' hxx.symm h2).1.symm
    by_cases h2 : x = x₂
    · subst h2
      by_cases h3 : x' = x₁
      · subst h3; rw [gX1, gX2]; exact hm12
      · rw [gX2, gXo x' h3 hxx.symm]; exact (hR x' hx' h3 hxx.symm).2.1.symm
    rw [gXo x h1 h2]
    by_cases h3 : x' = x₁
    · subst h3; rw [gX1]; exact (hR x hx h1 h2).1
    by_cases h4 : x' = x₂
    · subst h4; rw [gX2]; exact (hR x hx h1 h2).2.1
    rw [gXo x' h3 h4]
    exact hgRi x (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hx⟩⟩) x'
      (mem_erase.2 ⟨h4, mem_erase.2 ⟨h3, hx'⟩⟩) hxx
  -- colours for `B ∩ C`
  have hpair : ({m₁, m₂} : Finset (Fin 13)) ⊆ M := by
    intro m hm
    rcases mem_insert.1 hm with rfl | hm
    · exact (mem_inter.1 hm₁).2
    · rw [mem_singleton.1 hm]; exact (mem_inter.1 hm₂).2
  have hpc : #({m₁, m₂} : Finset (Fin 13)) = 2 := card_pair hm12.symm
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_subsuperset_card_eq hpair
    (by omega : #({m₁, m₂} : Finset (Fin 13)) ≤ 5) (by omega : 5 ≤ #M)
  obtain ⟨gZ, hgZ, hgZi⟩ := greedy (B ∩ C) (fun _ => T) (fun _ _ => by omega)
  -- colours for `A ∩ B`
  have hU : #((A \ B).image gX ∪ T) ≤ 8 := by
    have h1 := card_union_add_card_inter ((A \ B).image gX) T
    have h2 := card_image_le (s := A \ B) (f := gX)
    have h3 : ({m₁, m₂} : Finset (Fin 13)) ⊆ (A \ B).image gX ∩ T := by
      intro m hm
      refine mem_inter.2 ⟨?_, hT1 hm⟩
      rcases mem_insert.1 hm with rfl | hm
      · exact mem_image.2 ⟨x₁, hx₁, gX1⟩
      · rw [mem_singleton.1 hm]; exact mem_image.2 ⟨x₂, hx₂, gX2⟩
    have h4 := card_le_card h3
    omega
  obtain ⟨gY, hgY, hgYi⟩ := greedy (A ∩ B) (fun _ => univ \ ((A \ B).image gX ∪ T))
    (fun _ _ => by
      have h5 := card_sdiff_add_card_inter (univ : Finset (Fin 13)) ((A \ B).image gX ∪ T)
      rw [univ_inter, card_univ, Fintype.card_fin] at h5
      omega)
  apply hncol
  let g : V → Fin 13 := fun v => if v ∈ A \ B then gX v else if v ∈ B ∩ C then gZ v else
    if v ∈ A ∩ B then gY v else f v
  have ex : ∀ v, v ∈ A \ B → g v = gX v := fun v h => ite_eq_left h
  have ez : ∀ v, v ∈ B ∩ C → g v = gZ v := fun v h => by
    have h1 : v ∉ A \ B := fun h' => (mem_sdiff.1 h').2 (mem_inter.1 h).1
    show (if v ∈ A \ B then gX v else _) = _
    rw [ite_eq_right h1, ite_eq_left h]
  have ey : ∀ v, v ∈ A ∩ B → g v = gY v := fun v h => by
    have h1 : v ∉ A \ B := fun h' => (mem_sdiff.1 h').2 (mem_inter.1 h).2
    have h2 : v ∉ B ∩ C := fun h' => disjoint_left.1 hdis h h'
    show (if v ∈ A \ B then gX v else _) = _
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h]
  have eo : ∀ v, v ∉ A ∪ B → g v = f v := fun v h => by
    have h1 : v ∉ A \ B := fun h' => h (mem_union_left _ (mem_sdiff.1 h').1)
    have h2 : v ∉ B ∩ C := fun h' => h (mem_union_right _ (mem_inter.1 h').1)
    have h3 : v ∉ A ∩ B := fun h' => h (mem_union_left _ (mem_inter.1 h').1)
    show (if v ∈ A \ B then gX v else _) = _
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have cases4 : ∀ v, v ∈ A \ B ∨ v ∈ B ∩ C ∨ v ∈ A ∩ B ∨ v ∉ A ∪ B := by
    intro v
    by_cases hvB : v ∈ B
    · rcases hBcase v hvB with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · by_cases hvA : v ∈ A
      · exact Or.inl (mem_sdiff.2 ⟨hvA, hvB⟩)
      · exact Or.inr (Or.inr (Or.inr fun h => (mem_union.1 h).elim hvA hvB))
  have xo : ∀ x v, x ∈ A \ B → v ∉ A ∪ B → G.Adj x v → gX x ≠ f v := by
    intro x v hx hv hxv e
    have h1 := gXQ x hx
    simp only [Q, mem_sdiff, mem_univ, true_and] at h1
    exact h1 (mem_image.2 ⟨v, mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 hxv, hv⟩, e.symm⟩)
  have zo : ∀ z v, z ∈ B ∩ C → v ∉ A ∪ B → G.Adj z v → gZ z ≠ f v := by
    intro z v hz hv hzv e
    have h1 := hT2 (hgZ z hz)
    simp only [M, mem_sdiff (s := univ), mem_univ, true_and] at h1
    have hvB : v ∉ B := fun h => hv (mem_union_right _ h)
    have hvC : v ∈ C := (mem_union.1 (hNz z hz v hzv)).resolve_left hvB
    exact h1 (mem_image.2 ⟨v, mem_sdiff.2 ⟨hvC, hvB⟩, e.symm⟩)
  have yx : ∀ y x, y ∈ A ∩ B → x ∈ A \ B → gY y ≠ gX x := by
    intro y x hy hx e
    have h1 := (mem_sdiff.1 (hgY y hy)).2
    exact h1 (mem_union_left _ (mem_image.2 ⟨x, hx, e.symm⟩))
  have yz : ∀ y z, y ∈ A ∩ B → z ∈ B ∩ C → gY y ≠ gZ z := by
    intro y z hy hz e
    have h1 := (mem_sdiff.1 (hgY y hy)).2
    exact h1 (mem_union_right _ (e ▸ hgZ z hz))
  refine ⟨g, fun a b hab => ?_⟩
  rcases cases4 a with ha | ha | ha | ha <;> rcases cases4 b with hb | hb | hb | hb
  · rw [ex a ha, ex b hb]; exact gXi a ha b hb hab.ne
  · exact absurd hab (hXZ a ha b hb)
  · rw [ex a ha, ey b hb]; exact (yx b a hb ha).symm
  · rw [ex a ha, eo b hb]; exact xo a b ha hb hab
  · exact absurd hab.symm (hXZ b hb a ha)
  · rw [ez a ha, ez b hb]; exact hgZi a ha b hb hab.ne
  · rw [ez a ha, ey b hb]; exact (yz b a hb ha).symm
  · rw [ez a ha, eo b hb]; exact zo a b ha hb hab
  · rw [ey a ha, ex b hb]; exact yx a b ha hb
  · rw [ey a ha, ez b hb]; exact yz a b ha hb
  · rw [ey a ha, ey b hb]; exact hgYi a ha b hb hab.ne
  · exact absurd (hNy a ha b hab) hb
  · rw [eo a ha, ex b hb]; exact (xo b a hb ha hab.symm).symm
  · rw [eo a ha, ez b hb]; exact (zo b a hb ha hab.symm).symm
  · exact absurd (hNy b hb a hab.symm) ha
  · rw [eo a ha, eo b hb]; exact hf' a b ha hb hab

/-- A family of 10-cliques that meet pairwise has a common vertex. -/
lemma limit_inf (hω : G.cliqueNum = 10) (hd : ∀ v, G.degree v ≤ 14)
    {ℱ : Finset (Finset V)} (hℱ : ℱ.Nonempty) (hcl : ∀ K ∈ ℱ, G.IsNClique G.cliqueNum K)
    (hinter : ∀ K₁ ∈ ℱ, ∀ K₂ ∈ ℱ, (K₁ ∩ K₂).Nonempty) : (ℱ.inf' hℱ id).Nonempty := by
  have hmax := G.maxDegree_le_of_forall_degree_le 14 hd
  induction ℱ using Finset.cons_induction with
  | empty => exact (not_nonempty_empty hℱ).elim
  | cons K₀ ℱ hK ih =>
    have hK₀ : G.IsNClique 10 K₀ := hω ▸ hcl K₀ (mem_cons_self K₀ ℱ)
    rcases ℱ.eq_empty_or_nonempty with rfl | hne
    · simpa using card_pos.1 (by rw [hK₀.card_eq]; norm_num : 0 < #K₀)
    have hcl' : ∀ Q ∈ ℱ, G.IsNClique G.cliqueNum Q := fun Q hQ =>
      hcl Q (mem_cons.2 (Or.inr hQ))
    have hinf := ih hne hcl' fun Q₁ h₁ Q₂ h₂ =>
      hinter Q₁ (mem_cons.2 (Or.inr h₁)) Q₂ (mem_cons.2 (Or.inr h₂))
    have hbi := (King.card_biUnion_le_of_inf hne hcl' hinf).2
    have hhaj := King.two_mul_cliqueNum_le_card_inf_add_card_biUnion hne hcl'
    rw [hω] at hhaj
    rw [inf'_cons hne]
    set J := ℱ.inf' hne id with hJ
    set U := ℱ.biUnion id with hU
    change (K₀ ∩ J).Nonempty
    by_contra hemp
    have hdis : ∀ v ∈ J, v ∉ K₀ := fun v hv hv' => hemp ⟨v, mem_inter.2 ⟨hv', hv⟩⟩
    have hJQ : ∀ Q ∈ ℱ, J ⊆ Q := fun Q hQ => inf'_le id hQ
    have hcover : ∀ Q ∈ ℱ, J ∪ (Q ∩ K₀) = Q ∧ #J ≤ 5 := by
      intro Q hQ
      have hQ10 : G.IsNClique 10 Q := hω ▸ hcl' Q hQ
      have h5 := five_le_inter hd hQ10 hK₀
        (hinter Q (mem_cons.2 (Or.inr hQ)) K₀ (mem_cons_self K₀ ℱ))
      have hd' : Disjoint J (Q ∩ K₀) := disjoint_left.2 fun v hv hv' =>
        hdis v hv (mem_inter.1 hv').2
      have hs : J ∪ (Q ∩ K₀) ⊆ Q := union_subset (hJQ Q hQ) inter_subset_left
      have hc := card_le_card hs
      rw [card_union_of_disjoint hd', hQ10.card_eq] at hc
      refine ⟨eq_of_subset_of_card_le hs ?_, by omega⟩
      rw [card_union_of_disjoint hd', hQ10.card_eq]; omega
    obtain ⟨Q₀, hQ₀⟩ := hne
    have hJ5 := (hcover Q₀ hQ₀).2
    have hUs : U ⊆ J ∪ K₀ := by
      intro v hv
      obtain ⟨Q, hQ, hvQ⟩ := mem_biUnion.1 hv
      have hvQ' : v ∈ J ∪ (Q ∩ K₀) := by rw [(hcover Q hQ).1]; exact hvQ
      rcases mem_union.1 hvQ' with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.1 h).2
    have hUe : U = J ∪ K₀ := by
      refine eq_of_subset_of_card_le hUs ?_
      have := card_union_le J K₀
      rw [hK₀.card_eq] at this
      omega
    obtain ⟨v, hv⟩ := hinf
    have hcl11 : G.IsNClique 11 (insert v K₀) := by
      refine hK₀.insert fun b hb => ?_
      have hbU : b ∈ U := by rw [hUe]; exact mem_union_right _ hb
      obtain ⟨Q, hQ, hbQ⟩ := mem_biUnion.1 hbU
      exact (hcl' Q hQ).isClique (hJQ Q hQ hv) hbQ fun e => hdis v hv (e ▸ hb)
    have := hcl11.isClique.card_le_cliqueNum
    rw [hcl11.card_eq, hω] at this
    omega

end BigCliques

end
