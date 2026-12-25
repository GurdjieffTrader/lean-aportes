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

public import LeanAportes.GallaiTreewidthThree.Absorb

@[expose] public section

/-! # k-trees

A k-tree is K_k, or a k-tree plus a new vertex adjacent to one of its k-cliques. A partial k-tree is a subgraph of
a k-tree. Here: minimum degree, removing a vertex of degree k (the terminals), Facts 1 to 4 of Botler, Sambinelli,
Coelho and Lee, and that contracting an edge leaves a partial k-tree. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- All the edges between distinct vertices of `S`. -/
def kclq (S : Finset V) : Finset (Sym2 V) := S.sym2.filter fun e => ¬ e.IsDiag

/-- The edges from `v` to each vertex of `S`. -/
def kstar (v : V) (S : Finset V) : Finset (Sym2 V) := S.image fun s => s(v, s)

/-- `S` is a clique of `T`. -/
def IsClq (T : Finset (Sym2 V)) (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a, b) ∈ T

/-- k-tree with vertices `W` and edges `T`. -/
inductive KTree (k : ℕ) : Finset V → Finset (Sym2 V) → Prop
  | base {W : Finset V} : W.card = k → KTree k W (kclq W)
  | add {W : Finset V} {T : Finset (Sym2 V)} (v : V) (S : Finset V) : KTree k W T → v ∉ W → S ⊆ W →
      S.card = k → IsClq T S → KTree k (insert v W) (T ∪ kstar v S)

/-- Partial k-tree: subgraph of a k-tree. -/
def PKT (k : ℕ) (F : Finset (Sym2 V)) : Prop := ∃ W T, KTree k W T ∧ F ⊆ T

/-- The neighbours of `u` in `T`. -/
def nbr (T : Finset (Sym2 V)) (u : V) : Finset V := univ.filter fun w => w ≠ u ∧ s(u, w) ∈ T

lemma mk_mem_kclq {S : Finset V} {a b : V} : s(a, b) ∈ kclq S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  simp [kclq, and_assoc]

lemma mem_kstar {v : V} {S : Finset V} {e : Sym2 V} : e ∈ kstar v S ↔ ∃ s ∈ S, s(v, s) = e := by
  simp [kstar]

lemma mem_nbr {T : Finset (Sym2 V)} {u w : V} : w ∈ nbr T u ↔ w ≠ u ∧ s(u, w) ∈ T := by
  simp [nbr]

lemma kclq_insert {v : V} {S : Finset V} (hv : v ∉ S) : kclq (insert v S) = kclq S ∪ kstar v S := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Finset.mem_union, mk_mem_kclq, Finset.mem_insert, mem_kstar, Sym2.eq_iff]
    constructor
    · rintro ⟨ha, hb, hab⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact Or.inr ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨a, ha, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨ha, hb, hab⟩
    · rintro (⟨ha, hb, hab⟩ | ⟨s, hs, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
      · exact ⟨Or.inr ha, Or.inr hb, hab⟩
      · subst h1 h2; exact ⟨Or.inl rfl, Or.inr hs, fun h => hv (by simpa [h] using hs)⟩
      · subst h1 h2; exact ⟨Or.inr hs, Or.inl rfl, fun h => hv (by simpa [h] using hs)⟩

lemma kclq_filter (S : Finset V) (u : V) : (kclq S).filter (u ∉ ·) = kclq (S.erase u) := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Finset.mem_filter, mk_mem_kclq, Finset.mem_erase, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, hua, hub⟩; exact ⟨⟨Ne.symm hua, ha⟩, ⟨Ne.symm hub, hb⟩, hab⟩
    · rintro ⟨⟨hua, ha⟩, ⟨hub, hb⟩, hab⟩; exact ⟨⟨ha, hb, hab⟩, Ne.symm hua, Ne.symm hub⟩

lemma deg_zero_of_not_mem {T : Finset (Sym2 V)} {u : V} (h : ∀ e ∈ T, u ∉ e) : deg T u = 0 := by
  unfold deg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h

lemma deg_kclq {W : Finset V} {w : V} (hw : w ∈ W) : deg (kclq W) w + 1 = W.card := by
  have hnot : w ∉ W.erase w := Finset.notMem_erase w W
  have hc := Finset.card_erase_add_one hw
  have hd : Disjoint (kclq (W.erase w)) (kstar w (W.erase w)) := by
    rw [Finset.disjoint_left]; intro e he hs
    obtain ⟨s, -, rfl⟩ := mem_kstar.mp hs
    exact hnot (mk_mem_kclq.mp he).1
  have h0 : deg (kclq (W.erase w)) w = 0 := deg_zero_of_not_mem fun e he hwe =>
    hnot ((Finset.mem_sym2_iff.mp (Finset.mem_filter.mp he).1) w hwe)
  conv_lhs => rw [← Finset.insert_erase hw]
  rw [kclq_insert hnot, deg_union hd, kstar, deg_star w _ hnot, h0, if_pos rfl]
  omega

namespace KTree

variable {k : ℕ} {W : Finset V} {T : Finset (Sym2 V)}

theorem edge (h : KTree k W T) : ∀ e ∈ T, (∀ a ∈ e, a ∈ W) ∧ ¬ e.IsDiag := by
  induction h with
  | base hW =>
    intro e he
    simp only [kclq, Finset.mem_filter, Finset.mem_sym2_iff] at he
    exact he
  | add v S hT hv hS hcard hclq ih =>
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨h1, h2⟩ := ih e he
      exact ⟨fun a ha => Finset.mem_insert_of_mem (h1 a ha), h2⟩
    · obtain ⟨s, hs, rfl⟩ := mem_kstar.mp he
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hS hs)
      · rw [Sym2.mk_isDiag_iff]; rintro rfl; exact hv (hS hs)

lemma not_mem (h : KTree k W T) {v : V} (hv : v ∉ W) : ∀ e ∈ T, v ∉ e :=
  fun e he hve => hv ((h.edge e he).1 v hve)

lemma ne_of_mem (h : KTree k W T) {a b : V} (he : s(a, b) ∈ T) : a ≠ b := by
  have := (h.edge _ he).2; rwa [Sym2.mk_isDiag_iff] at this

lemma card_ge (h : KTree k W T) : k ≤ W.card := by
  induction h with
  | base hW => omega
  | add v S hT hv hS hcard hclq ih => rw [Finset.card_insert_of_notMem hv]; omega

lemma eq_of_card (h : KTree k W T) (hc : W.card = k) : T = kclq W := by
  cases h with
  | base hW => rfl
  | add v S hT hv hS hcard hclq =>
    have := hT.card_ge; rw [Finset.card_insert_of_notMem hv] at hc; omega

lemma eq_of_card_succ (h : KTree k W T) (hc : W.card = k + 1) : T = kclq W := by
  cases h with
  | base hW => omega
  | @add W' T' v S hT hv hS hcard hclq =>
    rw [Finset.card_insert_of_notMem hv] at hc
    have hTe := hT.eq_of_card (by omega)
    have hSW : S = W' := Finset.eq_of_subset_of_card_le hS (by omega)
    rw [hTe, hSW, kclq_insert hv]

lemma disj_star (h : KTree k W T) {v : V} (hv : v ∉ W) (S : Finset V) : Disjoint T (kstar v S) := by
  rw [Finset.disjoint_left]
  intro e he hs
  obtain ⟨s, -, rfl⟩ := mem_kstar.mp hs
  exact h.not_mem hv _ he (Sym2.mem_mk_left _ _)

lemma deg_add (h : KTree k W T) {v : V} (hv : v ∉ W) {S : Finset V} (hS : S ⊆ W) (w : V) :
    deg (T ∪ kstar v S) w = deg T w + (if w = v then S.card else if w ∈ S then 1 else 0) := by
  rw [deg_union (h.disj_star hv S), kstar, deg_star v S (fun h' => hv (hS h'))]

/-- Minimum degree: in a k-tree with more than k vertices every vertex has degree at least k. -/
theorem min_deg (h : KTree k W T) (hW : k + 1 ≤ W.card) : ∀ w ∈ W, k ≤ deg T w := by
  induction h with
  | base hc => omega
  | @add W' T' v S hT hv hS hcard hclq ih =>
    intro w hw
    rw [hT.deg_add hv hS]
    rcases Finset.mem_insert.mp hw with hwv | hw
    · rw [if_pos hwv, hcard]; omega
    · have hwv : w ≠ v := fun h => hv (h ▸ hw)
      rw [if_neg hwv]
      rw [Finset.card_insert_of_notMem hv] at hW
      by_cases hW' : k + 1 ≤ W'.card
      · have := ih hW' w hw; split_ifs <;> omega
      · have hc : W'.card = k := by have := hT.card_ge; omega
        have hTe := hT.eq_of_card hc
        have hSW : S = W' := Finset.eq_of_subset_of_card_le hS (by omega)
        rw [hTe, hSW, if_pos hw]
        have := deg_kclq hw; omega

/-- Removing a terminal (a vertex of degree k) leaves a k-tree, and its neighbours form a clique. -/
theorem remove (h : KTree k W T) (hW : k + 1 ≤ W.card) {u : V} (hu : u ∈ W) (hd : deg T u = k) :
    KTree k (W.erase u) (T.filter (u ∉ ·)) ∧ IsClq T (nbr T u) := by
  induction h generalizing u with
  | base hc => omega
  | @add W' T' v S hT hv hS hcard hclq ih =>
    have hdeg := hT.deg_add hv hS u
    rcases Finset.mem_insert.mp hu with huv | hu'
    · rw [huv]
      have h1 : (T' ∪ kstar v S).filter (v ∉ ·) = T' := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨he | he, hue⟩
          · exact he
          · obtain ⟨s, -, rfl⟩ := mem_kstar.mp he; exact absurd (Sym2.mem_mk_left _ _) hue
        · intro he; exact ⟨Or.inl he, hT.not_mem hv e he⟩
      have h2 : nbr (T' ∪ kstar v S) v = S := by
        ext w; rw [mem_nbr, Finset.mem_union, mem_kstar]
        constructor
        · rintro ⟨hwu, he | ⟨s, hs, hse⟩⟩
          · exact absurd ((hT.edge _ he).1 v (Sym2.mem_mk_left _ _)) hv
          · rw [Sym2.eq_iff] at hse
            rcases hse with ⟨-, h⟩ | ⟨h1, h2⟩
            · rw [← h]; exact hs
            · exact absurd h1.symm hwu
        · intro hw; exact ⟨fun h => hv (h ▸ hS hw), Or.inr ⟨w, hw, rfl⟩⟩
      rw [h1, h2, Finset.erase_insert hv]
      exact ⟨hT, fun a ha b hb hab => Finset.mem_union_left _ (hclq a ha b hb hab)⟩
    · have huv : u ≠ v := fun h => hv (h ▸ hu')
      rw [if_neg huv] at hdeg
      rw [Finset.card_insert_of_notMem hv] at hW
      by_cases hW' : k + 1 ≤ W'.card
      · have hmin := hT.min_deg hW' u hu'
        have huS : u ∉ S := by intro huS; rw [if_pos huS] at hdeg; omega
        rw [if_neg huS] at hdeg
        obtain ⟨ih1, ih2⟩ := ih hW' hu' (by omega)
        have hf : (T' ∪ kstar v S).filter (u ∉ ·) = T'.filter (u ∉ ·) ∪ kstar v S := by
          rw [Finset.filter_union]
          congr 1
          rw [Finset.filter_true_of_mem]
          intro e he
          obtain ⟨s, hs, rfl⟩ := mem_kstar.mp he
          intro hue
          rcases Sym2.mem_iff.mp hue with h | h
          · exact huv h
          · exact huS (h ▸ hs)
        have hn : nbr (T' ∪ kstar v S) u = nbr T' u := by
          ext w; rw [mem_nbr, mem_nbr, Finset.mem_union, mem_kstar]
          constructor
          · rintro ⟨hwu, he | ⟨s, hs, hse⟩⟩
            · exact ⟨hwu, he⟩
            · rw [Sym2.eq_iff] at hse
              rcases hse with ⟨h, -⟩ | ⟨-, h⟩
              · exact absurd h.symm huv
              · exact absurd (h ▸ hs) huS
          · rintro ⟨hwu, he⟩; exact ⟨hwu, Or.inl he⟩
        rw [hf, hn, Finset.erase_insert_of_ne (Ne.symm huv)]
        refine ⟨KTree.add v S ih1 (fun h => hv (Finset.mem_of_mem_erase h)) ?_ hcard ?_,
          fun a ha b hb hab => Finset.mem_union_left _ (ih2 a ha b hb hab)⟩
        · intro s hs; exact Finset.mem_erase.mpr ⟨fun h => huS (h ▸ hs), hS hs⟩
        · intro a ha b hb hab
          refine Finset.mem_filter.mpr ⟨hclq a ha b hb hab, ?_⟩
          intro hue; rcases Sym2.mem_iff.mp hue with h | h
          · exact huS (h ▸ ha)
          · exact huS (h ▸ hb)
      · have hc : W'.card = k := by have := hT.card_ge; omega
        have hTe := hT.eq_of_card hc
        have hSW : S = W' := Finset.eq_of_subset_of_card_le hS (by omega)
        have hT2 : T' ∪ kstar v S = kclq (insert v W') := by rw [hTe, hSW, kclq_insert hv]
        rw [hT2, kclq_filter]
        refine ⟨KTree.base ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem hv]; omega
        · intro a ha b hb hab
          rw [mem_nbr, mk_mem_kclq] at ha hb
          exact mk_mem_kclq.mpr ⟨ha.2.2.1, hb.2.2.1, hab⟩

/-- Fact 1: in a k-tree with at least k + 2 vertices, two terminals are not adjacent. -/
theorem nonadj (h : KTree k W T) (hW : k + 2 ≤ W.card) {u v : V} (hu : u ∈ W) (hdu : deg T u = k)
    (hdv : deg T v = k) (huv : u ≠ v) : s(u, v) ∉ T := by
  intro he
  have hvW : v ∈ W := (h.edge _ he).1 v (Sym2.mem_mk_right _ _)
  obtain ⟨h1, -⟩ := h.remove (by omega) hu hdu
  have hmin := h1.min_deg (by rw [Finset.card_erase_of_mem hu]; omega) v
    (Finset.mem_erase.mpr ⟨Ne.symm huv, hvW⟩)
  have hlt : deg (T.filter (u ∉ ·)) v < deg T v := by
    unfold deg
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro e he'; simp only [Finset.mem_filter] at he' ⊢; exact ⟨he'.1.1, he'.2⟩
    · intro hsub
      have := hsub (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right _ _⟩)
      simp only [Finset.mem_filter] at this
      exact this.1.2 (Sym2.mem_mk_left _ _)
  omega

/-- Fact 2: a k-tree with at least k + 2 vertices has two terminals. -/
theorem two_terms (h : KTree k W T) (hW : k + 2 ≤ W.card) :
    ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ deg T u = k ∧ deg T v = k := by
  induction h with
  | base hc => omega
  | @add W' T' v S hT hv hS hcard hclq ih =>
    have hdv : deg (T' ∪ kstar v S) v = k := by rw [hT.deg_add hv hS, if_pos rfl, hcard, deg_zero_of_not_mem (hT.not_mem hv)]; simp
    rw [Finset.card_insert_of_notMem hv] at hW
    have hkeep : ∀ t ∈ W', t ∉ S → deg T' t = k →
        ∃ u ∈ insert v W', ∃ v' ∈ insert v W', u ≠ v' ∧ deg (T' ∪ kstar v S) u = k ∧
          deg (T' ∪ kstar v S) v' = k := by
      intro t ht htS hdt
      have htv : t ≠ v := fun h : t = v => hv (h ▸ ht)
      refine ⟨t, Finset.mem_insert_of_mem ht, v, Finset.mem_insert_self _ _, htv, ?_, hdv⟩
      rw [hT.deg_add hv hS, if_neg htv, if_neg htS, hdt]; rfl
    by_cases hW' : k + 2 ≤ W'.card
    · obtain ⟨t1, ht1, t2, ht2, h12, hd1, hd2⟩ := ih hW'
      have hna := hT.nonadj hW' ht1 hd1 hd2 h12
      by_cases h1 : t1 ∈ S
      · by_cases h2 : t2 ∈ S
        · exact absurd (hclq _ h1 _ h2 h12) hna
        · exact hkeep t2 ht2 h2 hd2
      · exact hkeep t1 ht1 h1 hd1
    · have hc : W'.card = k + 1 := by omega
      have hTe := hT.eq_of_card_succ hc
      obtain ⟨t, htW, htS⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : S.card < W'.card)
      refine hkeep t htW htS ?_
      rw [hTe]; have := deg_kclq htW; omega

/-- Enlarge a clique of size at most k to a k-clique. -/
theorem extend (h : KTree k W T) {C : Finset V} (hCW : C ⊆ W) (hCk : C.card ≤ k) (hC : IsClq T C) :
    ∃ S, C ⊆ S ∧ S ⊆ W ∧ S.card = k ∧ IsClq T S := by
  induction h generalizing C with
  | @base W hc => exact ⟨W, hCW, subset_rfl, hc, fun a ha b hb hab => mk_mem_kclq.mpr ⟨ha, hb, hab⟩⟩
  | @add W' T' v S0 hT hv hS hcard hclq ih =>
    by_cases hvC : v ∈ C
    · have hsub : C.erase v ⊆ S0 := by
        intro c hc
        obtain ⟨hcv, hcC⟩ := Finset.mem_erase.mp hc
        have he := hC v hvC c hcC (Ne.symm hcv)
        rcases Finset.mem_union.mp he with he | he
        · exact absurd ((hT.edge _ he).1 v (Sym2.mem_mk_left _ _)) hv
        · obtain ⟨s, hs, hse⟩ := mem_kstar.mp he
          rw [Sym2.eq_iff] at hse
          rcases hse with ⟨-, h⟩ | ⟨h1, h2⟩
          · rw [← h]; exact hs
          · exact absurd h1.symm hcv
      have hk : 1 ≤ k := by have := Finset.card_pos.mpr ⟨v, hvC⟩; omega
      have hce : (C.erase v).card ≤ k - 1 := by rw [Finset.card_erase_of_mem hvC]; omega
      obtain ⟨S1, hS1a, hS1b, hS1c⟩ := Finset.exists_subsuperset_card_eq hsub hce (by omega)
      have hvS1 : v ∉ S1 := fun h => hv (hS (hS1b h))
      refine ⟨insert v S1, ?_, ?_, ?_, ?_⟩
      · intro c hc
        by_cases hcv : c = v
        · rw [hcv]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hS1a (Finset.mem_erase.mpr ⟨hcv, hc⟩))
      · exact Finset.insert_subset_insert v (hS1b.trans hS)
      · rw [Finset.card_insert_of_notMem hvS1, hS1c]; omega
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha]; exact Finset.mem_union_right _ (mem_kstar.mpr ⟨b, hS1b hb, rfl⟩)
        · rw [hb]; exact Finset.mem_union_right _ (mem_kstar.mpr ⟨a, hS1b ha, Sym2.eq_swap⟩)
        · exact Finset.mem_union_left _ (hclq a (hS1b ha) b (hS1b hb) hab)
    · have hCW' : C ⊆ W' := fun c hc => by
        rcases Finset.mem_insert.mp (hCW hc) with h | h
        · exact absurd (h ▸ hc) hvC
        · exact h
      have hC' : IsClq T' C := by
        intro a ha b hb hab
        rcases Finset.mem_union.mp (hC a ha b hb hab) with h | h
        · exact h
        obtain ⟨s, -, hse⟩ := mem_kstar.mp h
        rw [Sym2.eq_iff] at hse
        rcases hse with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd (h ▸ ha) hvC
        · exact absurd (h ▸ hb) hvC
      obtain ⟨S, h1, h2, h3, h4⟩ := ih hCW' hCk hC'
      exact ⟨S, h1, h2.trans (Finset.subset_insert _ _), h3,
        fun a ha b hb hab => Finset.mem_union_left _ (h4 a ha b hb hab)⟩

/-- Rename with a function that is injective on the vertices. -/
theorem map (h : KTree k W T) {f : V → V} (hf : Set.InjOn f W) :
    KTree k (W.image f) (T.image (Sym2.map f)) := by
  induction h with
  | @base W hc =>
    have : (kclq W).image (Sym2.map f) = kclq (W.image f) := by
      ext e
      induction e using Sym2.ind with
      | h c d =>
        constructor
        · intro hm
          obtain ⟨e', he', hee⟩ := Finset.mem_image.mp hm
          induction e' using Sym2.ind with
          | h a b =>
            rw [mk_mem_kclq] at he'
            obtain ⟨ha, hb, hab⟩ := he'
            change s(f a, f b) = s(c, d) at hee
            rw [← hee, mk_mem_kclq]
            exact ⟨Finset.mem_image_of_mem f ha, Finset.mem_image_of_mem f hb, fun h => hab (hf ha hb h)⟩
        · intro hm
          rw [mk_mem_kclq] at hm
          obtain ⟨hc, hd, hcd⟩ := hm
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
          exact Finset.mem_image.mpr ⟨s(a, b), mk_mem_kclq.mpr ⟨ha, hb, fun h => hcd (congrArg f h)⟩, rfl⟩
    rw [this]; exact KTree.base (by rw [Finset.card_image_of_injOn hf]; exact hc)
  | @add W' T' v S hT hv hS hcard hclq ih =>
    have hf' : Set.InjOn f W' := hf.mono (Finset.coe_subset.mpr (Finset.subset_insert v W'))
    rw [Finset.image_insert, Finset.image_union]
    have hst : (kstar v S).image (Sym2.map f) = kstar (f v) (S.image f) := by
      simp only [kstar, Finset.image_image]; rfl
    rw [hst]
    refine KTree.add (f v) (S.image f) (ih hf') ?_ (Finset.image_subset_image hS) ?_ ?_
    · intro hmem
      obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hmem
      have := hf (Finset.mem_insert_of_mem hw) (Finset.mem_insert_self _ _) hfw
      exact hv (this ▸ hw)
    · rw [Finset.card_image_of_injOn (hf'.mono (Finset.coe_subset.mpr hS))]; exact hcard
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨s(a', b'), hclq a' ha' b' hb' (fun h => hab (congrArg f h)), rfl⟩

end KTree

/-- Fact 3: there is an underlying k-tree whose terminals are all vertices of the graph. -/
theorem pkt_min {k : ℕ} {F : Finset (Sym2 V)} (h : PKT k F) :
    ∃ W T, KTree k W T ∧ F ⊆ T ∧ ∀ u ∈ W, k + 1 ≤ W.card → deg T u = k → u ∈ vs F := by
  classical
  have hP : ∃ n, ∃ W T, KTree k W T ∧ F ⊆ T ∧ W.card = n := by
    obtain ⟨W, T, h1, h2⟩ := h; exact ⟨_, W, T, h1, h2, rfl⟩
  obtain ⟨W, T, h1, h2, h3⟩ := Nat.find_spec hP
  refine ⟨W, T, h1, h2, fun u hu hW hd => ?_⟩
  by_contra hF
  obtain ⟨hr, -⟩ := h1.remove hW hu hd
  have hsub : F ⊆ T.filter (u ∉ ·) := by
    intro e he; exact Finset.mem_filter.mpr ⟨h2 he, fun hue => hF (mem_vs.mpr ⟨e, he, hue⟩)⟩
  have := Nat.find_min' hP ⟨_, _, hr, hsub, rfl⟩
  rw [Finset.card_erase_of_mem hu] at this
  omega

lemma pkt_mono {k : ℕ} {F G : Finset (Sym2 V)} (h : PKT k F) (hGF : G ⊆ F) : PKT k G := by
  obtain ⟨W, T, h1, h2⟩ := h; exact ⟨W, T, h1, hGF.trans h2⟩

/-! ## Contraction of an edge -/

/-- Sends `v` to `x` and leaves the others fixed. -/
def ctr (v x : V) (w : V) : V := if w = v then x else w

/-- Contract `v` into `x`: the image of the edges, without loops. -/
def contr (F : Finset (Sym2 V)) (v x : V) : Finset (Sym2 V) :=
  (F.image (Sym2.map (ctr v x))).filter fun e => ¬ e.IsDiag

lemma ctr_self (v x : V) : ctr v x v = x := by simp [ctr]

lemma ctr_of_ne {v x a : V} (h : a ≠ v) : ctr v x a = a := by simp [ctr, h]

lemma mem_contr {F : Finset (Sym2 V)} {v x : V} {e : Sym2 V} :
    e ∈ contr F v x ↔ (∃ e' ∈ F, Sym2.map (ctr v x) e' = e) ∧ ¬ e.IsDiag := by
  simp [contr]

lemma contr_mono {F G : Finset (Sym2 V)} (h : F ⊆ G) (v x : V) : contr F v x ⊆ contr G v x := by
  intro e he
  obtain ⟨⟨e', he', hee⟩, hd⟩ := mem_contr.mp he
  exact mem_contr.mpr ⟨⟨e', h he', hee⟩, hd⟩

lemma map_ctr_of_not_mem {v x : V} {e : Sym2 V} (h : v ∉ e) : Sym2.map (ctr v x) e = e := by
  induction e using Sym2.ind with
  | h a b =>
    change s(ctr v x a, ctr v x b) = s(a, b)
    rw [ctr_of_ne (fun h' : a = v => h (by rw [← h']; exact Sym2.mem_mk_left _ _)),
      ctr_of_ne (fun h' : b = v => h (by rw [← h']; exact Sym2.mem_mk_right _ _))]

theorem KTree.contr' {k : ℕ} {W : Finset V} {T : Finset (Sym2 V)} (h : KTree k W T) {v x : V}
    (he : s(v, x) ∈ T) :
    ∃ W' T', KTree k W' T' ∧ contr T v x ⊆ T' ∧ W' ⊆ W ∧ W.image (ctr v x) ⊆ W' := by
  induction h with
  | @base W hc =>
    have hx : x ∈ W := (mk_mem_kclq.mp he).2.1
    have hcm : ∀ a ∈ W, ctr v x a ∈ W := fun a ha => by unfold ctr; split_ifs <;> assumption
    refine ⟨W, kclq W, KTree.base hc, ?_, subset_rfl, Finset.image_subset_iff.mpr hcm⟩
    intro e hm
    obtain ⟨⟨e', he', rfl⟩, hd⟩ := mem_contr.mp hm
    induction e' using Sym2.ind with
    | h a b =>
      rw [mk_mem_kclq] at he'
      change ¬ s(ctr v x a, ctr v x b).IsDiag at hd
      rw [Sym2.mk_isDiag_iff] at hd
      exact mk_mem_kclq.mpr ⟨hcm a he'.1, hcm b he'.2.1, hd⟩
  | @add W' T' w S hT hw hS hcard hclq ih =>
    by_cases hwv : w = v
    · subst hwv
      -- `x` is a neighbour of `w`
      have hxS : x ∈ S := by
        rcases Finset.mem_union.mp he with he | he
        · exact absurd ((hT.edge _ he).1 w (Sym2.mem_mk_left _ _)) hw
        · obtain ⟨s, hs, hse⟩ := mem_kstar.mp he
          rw [Sym2.eq_iff] at hse
          rcases hse with ⟨-, h⟩ | ⟨h1, h2⟩
          · rw [← h]; exact hs
          · exact absurd (h2 ▸ hS hs) hw
      refine ⟨W', T', hT, ?_, Finset.subset_insert _ _, ?_⟩
      · intro e hm
        obtain ⟨⟨e', he', rfl⟩, hd⟩ := mem_contr.mp hm
        rcases Finset.mem_union.mp he' with he' | he'
        · rwa [map_ctr_of_not_mem (hT.not_mem hw e' he')]
        · obtain ⟨s, hs, rfl⟩ := mem_kstar.mp he'
          change ¬ s(ctr w x w, ctr w x s).IsDiag at hd
          change s(ctr w x w, ctr w x s) ∈ T'
          have hsw : s ≠ w := fun h : s = w => hw (h ▸ hS hs)
          rw [ctr_self, ctr_of_ne hsw] at hd ⊢
          rw [Sym2.mk_isDiag_iff] at hd
          exact hclq x hxS s hs hd
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [ctr_self]; exact hS hxS
        · rw [ctr_of_ne (fun h : b = w => hw (h ▸ hb))]; exact hb
    by_cases hwx : w = x
    · subst hwx
      have hvS : v ∈ S := by
        rcases Finset.mem_union.mp he with he | he
        · exact absurd ((hT.edge _ he).1 w (Sym2.mem_mk_right _ _)) hw
        · obtain ⟨s, hs, hse⟩ := mem_kstar.mp he
          rw [Sym2.eq_iff] at hse
          rcases hse with ⟨h1, -⟩ | ⟨-, h⟩
          · exact absurd h1 hwv
          · rw [← h]; exact hs
      have hinj : Set.InjOn (ctr v w) W' := by
        intro a ha b hb hab
        have haw : a ≠ w := fun h => hw (h ▸ ha)
        have hbw : b ≠ w := fun h => hw (h ▸ hb)
        unfold ctr at hab
        split_ifs at hab with h1 h2 h2
        · rw [h1, h2]
        · exact absurd hab.symm hbw
        · exact absurd hab haw
        · exact hab
      refine ⟨W'.image (ctr v w), T'.image (Sym2.map (ctr v w)), hT.map hinj, ?_, ?_, ?_⟩
      · intro e hm
        obtain ⟨⟨e', he', rfl⟩, hd⟩ := mem_contr.mp hm
        rcases Finset.mem_union.mp he' with he' | he'
        · exact Finset.mem_image_of_mem _ he'
        · obtain ⟨s, hs, rfl⟩ := mem_kstar.mp he'
          change ¬ s(ctr v w w, ctr v w s).IsDiag at hd
          change s(ctr v w w, ctr v w s) ∈ _
          rw [ctr_of_ne hwv] at hd ⊢
          by_cases hsv : s = v
          · rw [hsv, ctr_self, Sym2.mk_isDiag_iff] at hd; exact absurd rfl hd
          · rw [ctr_of_ne hsv] at hd ⊢
            refine Finset.mem_image.mpr ⟨s(v, s), hclq v hvS s hs (Ne.symm hsv), ?_⟩
            change s(ctr v w v, ctr v w s) = _
            rw [ctr_self, ctr_of_ne hsv]
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        unfold ctr; split_ifs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hb
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [ctr_of_ne hwv]
          exact Finset.mem_image.mpr ⟨v, hS hvS, ctr_self v b⟩
        · exact Finset.mem_image_of_mem _ hb
    -- `w` is neither `v` nor `x`
    have he' : s(v, x) ∈ T' := by
      rcases Finset.mem_union.mp he with he | he
      · exact he
      · obtain ⟨s, -, hse⟩ := mem_kstar.mp he
        rw [Sym2.eq_iff] at hse
        rcases hse with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hwv
        · exact absurd h hwx
    obtain ⟨WR, R, hR, hsub, hWR, himg⟩ := ih he'
    have hCW : S.image (ctr v x) ⊆ WR := (Finset.image_subset_image hS).trans himg
    have hCk : (S.image (ctr v x)).card ≤ k := hcard ▸ Finset.card_image_le
    have hCq : IsClq R (S.image (ctr v x)) := by
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      have hab' : a' ≠ b' := fun h => hab (h ▸ rfl)
      refine hsub (mem_contr.mpr ⟨⟨s(a', b'), hclq a' ha' b' hb' hab', rfl⟩, ?_⟩)
      change ¬ s(ctr v x a', ctr v x b').IsDiag
      rw [Sym2.mk_isDiag_iff]; exact hab
    obtain ⟨S', hCS, hSW, hSc, hSq⟩ := hR.extend hCW hCk hCq
    have hwR : w ∉ WR := fun h => hw (hWR h)
    refine ⟨insert w WR, R ∪ kstar w S', KTree.add w S' hR hwR hSW hSc hSq, ?_,
      Finset.insert_subset_insert w hWR, ?_⟩
    · intro e hm
      obtain ⟨⟨e', he'', rfl⟩, hd⟩ := mem_contr.mp hm
      rcases Finset.mem_union.mp he'' with he'' | he''
      · exact Finset.mem_union_left _ (hsub (mem_contr.mpr ⟨⟨e', he'', rfl⟩, hd⟩))
      · obtain ⟨s, hs, rfl⟩ := mem_kstar.mp he''
        refine Finset.mem_union_right _ (mem_kstar.mpr ⟨ctr v x s, hCS (Finset.mem_image_of_mem _ hs), ?_⟩)
        change s(w, ctr v x s) = s(ctr v x w, ctr v x s)
        rw [ctr_of_ne hwv]
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [ctr_of_ne hwv]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (himg (Finset.mem_image_of_mem _ hb))

/-- Contracting an edge of a partial k-tree leaves a partial k-tree. -/
theorem pkt_contr {k : ℕ} {F : Finset (Sym2 V)} (h : PKT k F) {v x : V} (he : s(v, x) ∈ F) :
    PKT k (contr F v x) := by
  obtain ⟨W, T, h1, h2⟩ := h
  obtain ⟨W', T', h3, h4, -, -⟩ := h1.contr' (h2 he)
  exact ⟨W', T', h3, (contr_mono h2 v x).trans h4⟩

end LeanAportes.GallaiTwoDegenerate
