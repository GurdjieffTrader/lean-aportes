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

@[expose] public section

/-! Definitions for the entropy compression algorithm of Esperet and Parreau: partial edge
colourings, the forbidden colours of an edge, the choice of a colour from the input, conflicts
(bichromatic cycles through the edge just coloured), and the encoding of a cycle as a word of
neighbour indices. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A partial edge colouring with `K` colours. -/
abbrev PCol (K : ℕ) (V : Type) := Sym2 V → Option (Fin K)

/-- The uncoloured edges. -/
def unc {K : ℕ} (Φ : PCol K V) : Finset (Sym2 V) := G.edgeFinset.filter (fun e => Φ e = none)

/-- Only edges of `G` are coloured. -/
def OnEdges {K : ℕ} (Φ : PCol K V) : Prop := ∀ e, Φ e ≠ none → e ∈ G.edgeSet

/-- Two different edges at a vertex have different colours. -/
def Proper {K : ℕ} (Φ : PCol K V) : Prop :=
  ∀ (x y z : V) (γ : Fin K), y ≠ z → Φ s(x, y) = some γ → Φ s(x, z) = some γ → False

/-- The edges of `G` coloured `a` or `b`. -/
def biGraph {K : ℕ} (Φ : PCol K V) (a b : Fin K) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (Φ s(x, y) = some a ∨ Φ s(x, y) = some b)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- The invariant of the algorithm: a proper partial colouring without bichromatic cycles. -/
def Good {K : ℕ} (Φ : PCol K V) : Prop :=
  OnEdges G Φ ∧ Proper Φ ∧ ∀ a b, (biGraph G Φ a b).IsAcyclic

/-- The colours forbidden for the edge `uv`: those of the other edges at `u` or `v`, and the colour
of `xy` whenever `ux` and `vy` have the same colour (this prevents bichromatic 4-cycles). -/
noncomputable def forb {K : ℕ} (Φ : PCol K V) (u v : V) : Finset (Fin K) := by
  classical
  exact univ.filter fun c => (∃ x, x ≠ v ∧ Φ s(u, x) = some c) ∨ (∃ y, y ≠ u ∧ Φ s(v, y) = some c) ∨
    (∃ x y γ, Φ s(u, x) = some γ ∧ Φ s(v, y) = some γ ∧ Φ s(x, y) = some c)

/-- The colours allowed for `uv`. -/
noncomputable def allowed {K : ℕ} (Φ : PCol K V) (u v : V) : Finset (Fin K) := univ \ forb Φ u v

/-- The `f`-th allowed colour. -/
noncomputable def pickCol {K R : ℕ} (A : Finset (Fin K)) (f : Fin R) : Option (Fin K) :=
  if h : f.1 < A.card then some (A.orderEmbOfFin rfl ⟨f.1, h⟩) else none

lemma pickCol_spec {K R : ℕ} (A : Finset (Fin K)) (f : Fin R) (h : R ≤ A.card) :
    ∃ c ∈ A, pickCol A f = some c :=
  ⟨_, A.orderEmbOfFin_mem rfl ⟨f.1, by omega⟩, by simp [pickCol, show f.1 < A.card by omega]⟩

lemma pickCol_inj {K R : ℕ} (A : Finset (Fin K)) (f f' : Fin R) (c : Fin K)
    (h : pickCol A f = some c) (h' : pickCol A f' = some c) : f = f' := by
  unfold pickCol at h h'
  split_ifs at h h' with h1 h2
  simp only [Option.some.injEq] at h h'
  have := (A.orderEmbOfFin rfl).injective (h.trans h'.symm)
  ext; simpa using this

/-- The colours at `u` on edges other than `uv`. -/
lemma card_forb_le {K : ℕ} (hK : 0 < K) (Φ : PCol K V) (hon : OnEdges G Φ) (hpr : Proper Φ)
    (u v : V) (huv : G.Adj u v) (he : Φ s(u, v) = none) :
    (forb Φ u v).card ≤ (G.degree u - 1) + (G.degree v - 1) := by
  classical
  let c0 : Fin K := ⟨0, hK⟩
  let A : Finset (Fin K) := univ.filter fun c => ∃ x, x ≠ v ∧ Φ s(u, x) = some c
  let B : Finset (Fin K) := univ.filter fun c => ∃ y, y ≠ u ∧ Φ s(v, y) = some c
  let D : Finset (Fin K) :=
    univ.filter fun c => ∃ x y γ, Φ s(u, x) = some γ ∧ Φ s(v, y) = some γ ∧ Φ s(x, y) = some c
  have hsub : forb Φ u v ⊆ (A ∪ B) ∪ D := by
    intro c hc
    simp only [forb, mem_filter, mem_univ, true_and] at hc
    simp only [A, B, D, mem_union, mem_filter, mem_univ, true_and]
    rcases hc with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  -- colours at a vertex come from its other neighbours
  have hA : A.card ≤ G.degree u - 1 := by
    have : A ⊆ ((G.neighborFinset u).erase v).image (fun x => (Φ s(u, x)).getD c0) := by
      intro c hc
      simp only [A, mem_filter, mem_univ, true_and] at hc
      obtain ⟨x, hxv, hx⟩ := hc
      have hadj : G.Adj u x := by
        have := hon _ (by rw [hx]; simp); simpa using this
      exact mem_image.2 ⟨x, by simp [hxv, hadj], by simp [hx]⟩
    calc A.card ≤ _ := card_le_card this
      _ ≤ ((G.neighborFinset u).erase v).card := card_image_le
      _ = G.degree u - 1 := by
        rw [card_erase_of_mem (by simpa using huv)]; rfl
  have hB : B.card ≤ G.degree v - 1 := by
    have : B ⊆ ((G.neighborFinset v).erase u).image (fun y => (Φ s(v, y)).getD c0) := by
      intro c hc
      simp only [B, mem_filter, mem_univ, true_and] at hc
      obtain ⟨y, hyu, hy⟩ := hc
      have hadj : G.Adj v y := by
        have := hon _ (by rw [hy]; simp); simpa using this
      exact mem_image.2 ⟨y, by simp [hyu, hadj], by simp [hy]⟩
    calc B.card ≤ _ := card_le_card this
      _ ≤ ((G.neighborFinset v).erase u).card := card_image_le
      _ = G.degree v - 1 := by
        rw [card_erase_of_mem (by simpa using huv.symm)]; rfl
  -- a colour of type (2) is determined by a colour common to `u` and `v`
  have hD : D.card ≤ (A ∩ B).card := by
    let φ : Fin K → Fin K := fun γ =>
      if h : ∃ p : V × V, Φ s(u, p.1) = some γ ∧ Φ s(v, p.2) = some γ then
        (Φ s(h.choose.1, h.choose.2)).getD c0 else c0
    have : D ⊆ (A ∩ B).image φ := by
      intro c hc
      simp only [D, mem_filter, mem_univ, true_and] at hc
      obtain ⟨x, y, γ, hx, hy, hxy⟩ := hc
      have hxv : x ≠ v := by rintro rfl; rw [he] at hx; simp at hx
      have hyu : y ≠ u := by rintro rfl; rw [Sym2.eq_swap, he] at hy; simp at hy
      refine mem_image.2 ⟨γ, ?_, ?_⟩
      · simp only [A, B, mem_inter, mem_filter, mem_univ, true_and]
        exact ⟨⟨x, hxv, hx⟩, ⟨y, hyu, hy⟩⟩
      · have h : ∃ p : V × V, Φ s(u, p.1) = some γ ∧ Φ s(v, p.2) = some γ := ⟨(x, y), hx, hy⟩
        have h1 := h.choose_spec
        have ex : h.choose.1 = x := by
          by_contra hne; exact hpr u _ _ γ hne h1.1 hx
        have ey : h.choose.2 = y := by
          by_contra hne; exact hpr v _ _ γ hne h1.2 hy
        have hc : h.choose = (x, y) := Prod.ext ex ey
        simp only [φ, dif_pos h, hc, hxy]
        rfl
    exact (card_le_card this).trans card_image_le
  calc (forb Φ u v).card ≤ ((A ∪ B) ∪ D).card := card_le_card hsub
    _ ≤ (A ∪ B).card + D.card := card_union_le _ _
    _ ≤ (A ∪ B).card + (A ∩ B).card := by omega
    _ = A.card + B.card := card_union_add_card_inter A B
    _ ≤ _ := by omega

lemma card_allowed {K : ℕ} (hK : 0 < K) (Φ : PCol K V) (hon : OnEdges G Φ) (hpr : Proper Φ)
    (u v : V) (huv : G.Adj u v) (he : Φ s(u, v) = none) :
    K - 2 * (G.maxDegree - 1) ≤ (allowed Φ u v).card := by
  have h := card_forb_le G hK Φ hon hpr u v huv he
  have hu := G.degree_le_maxDegree u
  have hv := G.degree_le_maxDegree v
  have : (allowed Φ u v).card = K - (forb Φ u v).card := by
    rw [allowed, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-! ### Encoding cycles by neighbour indices -/

/-- The index of `x` among the neighbours of `w`. -/
noncomputable def idx (w x : V) : ℕ :=
  if h : x ∈ G.neighborFinset w then ((G.neighborFinset w).equivFin ⟨x, h⟩ : ℕ) else 0

/-- The neighbour of `w` with index `i`. -/
noncomputable def dec (w : V) (i : ℕ) : V :=
  if h : i < (G.neighborFinset w).card then ((G.neighborFinset w).equivFin.symm ⟨i, h⟩ : V) else w

lemma idx_lt {w x : V} (h : G.Adj w x) : idx G w x < G.maxDegree := by
  have hx : x ∈ G.neighborFinset w := by simpa using h
  simp only [idx, dif_pos hx]
  exact lt_of_lt_of_le (Fin.is_lt _) (G.degree_le_maxDegree w)

lemma dec_idx {w x : V} (h : G.Adj w x) : dec G w (idx G w x) = x := by
  have hx : x ∈ G.neighborFinset w := by simpa using h
  have hlt : idx G w x < (G.neighborFinset w).card := by
    unfold idx; rw [dif_pos hx]; exact Fin.is_lt _
  unfold dec; rw [dif_pos hlt]
  have hi : idx G w x = ((G.neighborFinset w).equivFin ⟨x, hx⟩ : ℕ) := by
    unfold idx; rw [dif_pos hx]
  have : (⟨idx G w x, hlt⟩ : Fin _) = (G.neighborFinset w).equivFin ⟨x, hx⟩ := Fin.ext hi
  rw [this, Equiv.symm_apply_apply]

/-- Encode a list of vertices, each adjacent to the previous one, starting after `w`. -/
noncomputable def encL : V → List V → List ℕ
  | _, [] => []
  | w, x :: xs => idx G w x :: encL x xs

/-- Decode. -/
noncomputable def decL : V → List ℕ → List V
  | _, [] => []
  | w, i :: is => dec G w i :: decL (dec G w i) is

lemma decL_encL : ∀ (w : V) (L : List V), List.IsChain G.Adj (w :: L) → decL G w (encL G w L) = L
  | _, [], _ => rfl
  | w, x :: xs, h => by
    rw [List.isChain_cons_cons] at h
    simp only [encL, decL, dec_idx G h.1]
    rw [decL_encL x xs h.2]

lemma length_encL : ∀ (w : V) (L : List V), (encL G w L).length = L.length
  | _, [] => rfl
  | w, x :: xs => by simp [encL, length_encL x xs]

lemma encL_lt : ∀ (w : V) (L : List V), List.IsChain G.Adj (w :: L) → ∀ i ∈ encL G w L, i < G.maxDegree
  | _, [], _ => by simp [encL]
  | w, x :: xs, h => by
    rw [List.isChain_cons_cons] at h
    intro i hi
    simp only [encL, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact idx_lt G h.1
    · exact encL_lt x xs h.2 i hi

/-- The edges of a list of vertices, consecutive pairs. -/
def edgesOf : List V → List (Sym2 V)
  | x :: y :: l => s(x, y) :: edgesOf (y :: l)
  | _ => []

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma edges_eq_edgesOf {u v : V} : ∀ (q : G.Walk u v), q.edges = edgesOf q.support
  | .nil => rfl
  | .cons h p => by
    cases p with
    | nil => simp [edgesOf]
    | cons h' p' =>
      rw [Walk.edges_cons, edges_eq_edgesOf (.cons h' p')]
      simp [edgesOf]

/-! ### Conflicts -/

/-- A conflict at the edge `uv`: a path from `v` back to `u` avoiding `uv` such that the cycle it
closes with `uv` uses two colours only. -/
def Conflict {K : ℕ} (Φ : PCol K V) (u v : V) (q : G.Walk v u) : Prop :=
  q.IsPath ∧ s(u, v) ∉ q.edges ∧ ∃ a b, ∀ e ∈ s(u, v) :: q.edges, Φ e = some a ∨ Φ e = some b

end AcyclicIndex
