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

public import LeanAportes.GallaiTwoDegenerate.Extend

@[expose] public section

/-! # Triangle components and Lemma 1 of Anto and Basavaraju -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The edges of the triangle `a b c`. -/
def tri (a b c : V) : Finset (Sym2 V) := {s(a, b), s(b, c), s(a, c)}

/-- `a b c` is a triangle of `F` that is a component of `F`: its vertices have degree 2. -/
def IsTri (F : Finset (Sym2 V)) (a b c : V) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ tri a b c ⊆ F ∧ deg F a = 2 ∧ deg F b = 2 ∧ deg F c = 2

lemma tri_swap12 (a b c : V) : tri b a c = tri a b c := by
  ext e; simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := a) (b := c)]; tauto

lemma tri_swap23 (a b c : V) : tri a c b = tri a b c := by
  ext e; simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := c) (b := b)]; tauto

lemma IsTri.swap12 {F : Finset (Sym2 V)} {a b c : V} (h : IsTri F a b c) : IsTri F b a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨Ne.symm h1, h3, h2, by rw [tri_swap12]; exact h4, h6, h5, h7⟩

lemma IsTri.swap23 {F : Finset (Sym2 V)} {a b c : V} (h : IsTri F a b c) : IsTri F a c b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h3, Ne.symm h2, h1, by rw [tri_swap23]; exact h4, h5, h7, h6⟩

lemma mem_tri {a b c : V} {e : Sym2 V} : e ∈ tri a b c ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(a, c) := by
  simp [tri]

lemma vert_of_mem_tri {a b c v : V} {e : Sym2 V} (he : e ∈ tri a b c) (hv : v ∈ e) :
    v = a ∨ v = b ∨ v = c := by
  rcases mem_tri.mp he with rfl | rfl | rfl <;> simp at hv <;> tauto

/-- The edges of `F` at a vertex of a triangle component are the two of the triangle. -/
lemma IsTri.edge_at {F : Finset (Sym2 V)} {a b c : V} (h : IsTri F a b c) {e : Sym2 V}
    (he : e ∈ F) (ha : a ∈ e) : e = s(a, b) ∨ e = s(a, c) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := h
  have hsub : ({s(a, b), s(a, c)} : Finset (Sym2 V)) ⊆ F.filter (fun e => a ∈ e) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h4 (by simp [tri]), Sym2.mem_mk_left _ _⟩
    · exact Finset.mem_filter.mpr ⟨h4 (by simp [tri]), Sym2.mem_mk_left _ _⟩
  have hcard : (F.filter (fun e => a ∈ e)).card ≤ ({s(a, b), s(a, c)} : Finset (Sym2 V)).card := by
    rw [Finset.card_pair]
    · exact h5.le
    · intro hh; rcases Sym2.eq_iff.mp hh with ⟨_, hbc⟩ | ⟨hac, _⟩
      · exact h2 hbc
      · exact h3 hac
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : e ∈ F.filter (fun e => a ∈ e) := Finset.mem_filter.mpr ⟨he, ha⟩
  rw [← heq] at this
  simpa using this

lemma IsTri.edge_at_mem {F : Finset (Sym2 V)} {a b c : V} (h : IsTri F a b c) {e : Sym2 V}
    (he : e ∈ F) (ha : a ∈ e) : e ∈ tri a b c := by
  rcases h.edge_at he ha with rfl | rfl <;> simp [tri]

/-- Two triangle components that share a vertex are the same. -/
lemma IsTri.eq_of_mem {F : Finset (Sym2 V)} {a b c x y z : V} (h : IsTri F a b c)
    (h' : IsTri F x y z) (ha : a = x ∨ a = y ∨ a = z) : tri a b c = tri x y z := by
  -- we reduce to `a = x`
  have key : ∀ {x y z : V}, IsTri F x y z → a = x → tri a b c = tri x y z := by
    intro x y z h' hax
    subst hax
    have hb := h'.edge_at (h.2.2.2.1 (by simp [tri])) (Sym2.mem_mk_left a b)
    have hc := h'.edge_at (h.2.2.2.1 (by simp [tri])) (Sym2.mem_mk_left a c)
    have hb' : b = y ∨ b = z := by
      rcases hb with hb | hb
      · left; rcases Sym2.eq_iff.mp hb with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h'.1
      · right; rcases Sym2.eq_iff.mp hb with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h'.2.2.1
    have hc' : c = y ∨ c = z := by
      rcases hc with hc | hc
      · left; rcases Sym2.eq_iff.mp hc with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h'.1
      · right; rcases Sym2.eq_iff.mp hc with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h'.2.2.1
    rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact absurd rfl h.2.1
    · rfl
    · exact tri_swap23 _ _ _
    · exact absurd rfl h.2.1
  rcases ha with ha | ha | ha
  · exact key h' ha
  · rw [key h'.swap12 ha, tri_swap12]
  · have h'' : IsTri F z x y := h'.swap23.swap12
    rw [key h'' ha]
    rw [← tri_swap12, tri_swap23]

/-- A set of edges that is a union of triangle components. -/
def AllTri (T : Finset (Sym2 V)) : Prop := ∀ e ∈ T, ∃ a b c, IsTri T a b c ∧ e ∈ tri a b c

lemma AllTri.exists_tri {T : Finset (Sym2 V)} (hT : AllTri T) {x : V} (hx : x ∈ vs T) :
    ∃ y z, IsTri T x y z := by
  obtain ⟨e, he, hxe⟩ := mem_vs.mp hx
  obtain ⟨a, b, c, ht, het⟩ := hT e he
  rcases vert_of_mem_tri het hxe with rfl | rfl | rfl
  · exact ⟨b, c, ht⟩
  · exact ⟨a, c, ht.swap12⟩
  · exact ⟨a, b, ht.swap23.swap12⟩

lemma IsTri.mem_tri_of_vert {F : Finset (Sym2 V)} {x y z : V} (h : IsTri F x y z) {e : Sym2 V}
    (he : e ∈ F) (hv : x ∈ e ∨ y ∈ e ∨ z ∈ e) : e ∈ tri x y z := by
  rcases hv with hv | hv | hv
  · exact h.edge_at_mem he hv
  · rw [← tri_swap12]; exact h.swap12.edge_at_mem he hv
  · have := h.swap23.swap12.edge_at_mem he hv
    rwa [tri_swap12, tri_swap23] at this

/-- Removing a triangle component. -/
lemma AllTri.erase {T : Finset (Sym2 V)} (hT : AllTri T) {x y z : V} (hxyz : IsTri T x y z) :
    AllTri (T \ tri x y z) ∧
    (∀ a b c, IsTri (T \ tri x y z) a b c → IsTri T a b c ∧ tri a b c ≠ tri x y z) ∧
    (vs (T \ tri x y z)).card + 3 = (vs T).card ∧
    (T \ tri x y z).card < T.card ∧
    (∀ v, v ∈ vs (T \ tri x y z) → v ≠ x ∧ v ≠ y ∧ v ≠ z) := by
  have hXT : tri x y z ⊆ T := hxyz.2.2.2.1
  -- a vertex outside the triangle keeps all its edges
  have L1 : ∀ v, ¬ (v = x ∨ v = y ∨ v = z) → ∀ f ∈ T, v ∈ f → f ∈ T \ tri x y z := by
    intro v hv f hf hvf
    refine Finset.mem_sdiff.mpr ⟨hf, fun hfX => hv (vert_of_mem_tri hfX hvf)⟩
  have L2 : ∀ v, ¬ (v = x ∨ v = y ∨ v = z) → deg (T \ tri x y z) v = deg T v := by
    intro v hv
    unfold deg; congr 1
    ext f; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hvf⟩; exact ⟨(Finset.mem_sdiff.mp hf).1, hvf⟩
    · rintro ⟨hf, hvf⟩; exact ⟨L1 v hv f hf hvf, hvf⟩
  -- a vertex of the triangle loses all its edges
  have L3 : ∀ v, (v = x ∨ v = y ∨ v = z) → ∀ f ∈ T \ tri x y z, v ∉ f := by
    intro v hv f hf hvf
    have hf' := Finset.mem_sdiff.mp hf
    apply hf'.2
    rcases hv with rfl | rfl | rfl
    exacts [hxyz.mem_tri_of_vert hf'.1 (Or.inl hvf), hxyz.mem_tri_of_vert hf'.1 (Or.inr (Or.inl hvf)),
      hxyz.mem_tri_of_vert hf'.1 (Or.inr (Or.inr hvf))]
  have hvs : ∀ v, v ∈ vs (T \ tri x y z) ↔ v ∈ vs T ∧ ¬ (v = x ∨ v = y ∨ v = z) := by
    intro v
    constructor
    · intro hv
      obtain ⟨f, hf, hvf⟩ := mem_vs.mp hv
      exact ⟨mem_vs.mpr ⟨f, (Finset.mem_sdiff.mp hf).1, hvf⟩, fun h => L3 v h f hf hvf⟩
    · rintro ⟨hv, hn⟩
      obtain ⟨f, hf, hvf⟩ := mem_vs.mp hv
      exact mem_vs.mpr ⟨f, L1 v hn f hf hvf, hvf⟩
  -- the vertices of a triangle of `T` other than the removed one lie outside the latter
  have L4 : ∀ a b c, IsTri T a b c → tri a b c ≠ tri x y z → ¬ (a = x ∨ a = y ∨ a = z) ∧
      ¬ (b = x ∨ b = y ∨ b = z) ∧ ¬ (c = x ∨ c = y ∨ c = z) := by
    intro a b c habc hne
    refine ⟨fun h => hne (habc.eq_of_mem hxyz h), fun h => hne ?_, fun h => hne ?_⟩
    · rw [← tri_swap12]; exact habc.swap12.eq_of_mem hxyz h
    · have := habc.swap23.swap12.eq_of_mem hxyz h
      rwa [tri_swap12, tri_swap23] at this
  have L5 : ∀ a b c, IsTri T a b c → ¬ (a = x ∨ a = y ∨ a = z) → ¬ (b = x ∨ b = y ∨ b = z) →
      ¬ (c = x ∨ c = y ∨ c = z) → IsTri (T \ tri x y z) a b c := by
    intro a b c habc ha hb hc
    refine ⟨habc.1, habc.2.1, habc.2.2.1, fun f hf => ?_, by rw [L2 a ha]; exact habc.2.2.2.2.1,
      by rw [L2 b hb]; exact habc.2.2.2.2.2.1, by rw [L2 c hc]; exact habc.2.2.2.2.2.2⟩
    rcases mem_tri.mp hf with rfl | rfl | rfl
    · exact L1 a ha _ (habc.2.2.2.1 hf) (Sym2.mem_mk_left _ _)
    · exact L1 b hb _ (habc.2.2.2.1 hf) (Sym2.mem_mk_left _ _)
    · exact L1 a ha _ (habc.2.2.2.1 hf) (Sym2.mem_mk_left _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' := Finset.mem_sdiff.mp he
    obtain ⟨a, b, c, habc, hea⟩ := hT e he'.1
    have hne : tri a b c ≠ tri x y z := fun h => he'.2 (h ▸ hea)
    obtain ⟨ha, hb, hc⟩ := L4 a b c habc hne
    exact ⟨a, b, c, L5 a b c habc ha hb hc, hea⟩
  · intro a b c habc
    have hout : ∀ v, 0 < deg (T \ tri x y z) v → ¬ (v = x ∨ v = y ∨ v = z) := by
      intro v hv h
      obtain ⟨f, hf, hvf⟩ := mem_vs.mp (deg_pos_iff.mp hv)
      exact L3 v h f hf hvf
    have ha := hout a (by rw [habc.2.2.2.2.1]; norm_num)
    have hb := hout b (by rw [habc.2.2.2.2.2.1]; norm_num)
    have hc := hout c (by rw [habc.2.2.2.2.2.2]; norm_num)
    refine ⟨⟨habc.1, habc.2.1, habc.2.2.1, fun f hf => (Finset.mem_sdiff.mp (habc.2.2.2.1 hf)).1,
      by rw [← L2 a ha]; exact habc.2.2.2.2.1, by rw [← L2 b hb]; exact habc.2.2.2.2.2.1,
      by rw [← L2 c hc]; exact habc.2.2.2.2.2.2⟩, fun h => ?_⟩
    have : s(a, b) ∈ T \ tri x y z := habc.2.2.2.1 (by simp [tri])
    exact (Finset.mem_sdiff.mp this).2 (h ▸ (by simp [tri] : s(a, b) ∈ tri a b c))
  · have hsub : ({x, y, z} : Finset V) ⊆ vs T := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact mem_vs.mpr ⟨s(v, y), hxyz.2.2.2.1 (by simp [tri]), Sym2.mem_mk_left _ _⟩
      · exact mem_vs.mpr ⟨s(x, v), hxyz.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
      · exact mem_vs.mpr ⟨s(x, v), hxyz.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
    have heq : vs (T \ tri x y z) = vs T \ {x, y, z} := by
      ext v; rw [hvs]; simp
    have h3 : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxyz.2.1]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxyz.1, hxyz.2.2.1⟩
    rw [heq, Finset.card_sdiff_of_subset hsub, h3]
    have := Finset.card_le_card hsub
    omega
  · apply Finset.card_lt_card
    exact Finset.sdiff_ssubset hXT ⟨s(x, y), by simp [tri]⟩
  · intro v hv
    have := ((hvs v).mp hv).2
    tauto

end LeanAportes.GallaiTwoDegenerate

end
