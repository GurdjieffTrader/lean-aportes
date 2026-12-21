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

public import LeanAportes.VerstraeteWilson.Main

@[expose] public section

/-! # Counting edges and triangles in a linear triple system

For a linear triple system `H` with degrees at most `d`: three times the number of edges is the sum of
the degrees, there are at most `9 n d²` triangles, and the vertex set of a triangle has at least six
elements. The subsystem `H.restrict S` keeps the edges inside `S`. -/

namespace LeanAportes.Furedi589

open Finset LeanAportes.VerstraeteWilson

variable {V : Type*} [DecidableEq V]

namespace Triples

/-- The edges of `H` inside `S`, on the vertex set `S`. -/
def restrict (H : USystem V 3) (S : Finset V) : USystem V 3 where
  verts := S
  edges := H.edges.filter (· ⊆ S)
  card_edge e he := H.card_edge e (mem_filter.1 he).1
  edge_sub e he := (mem_filter.1 he).2

variable (H : USystem V 3)

theorem restrict_linear (hlin : H.IsLinear) (S : Finset V) : (restrict H S).IsLinear :=
  fun e he f hf hne => hlin e (mem_filter.1 he).1 f (mem_filter.1 hf).1 hne

theorem indep_of_restrict {S I : Finset V} (hS : S ⊆ H.verts) (hI : (restrict H S).IsIndep I) :
    H.IsIndep I :=
  ⟨hI.1.trans hS, fun e he hsub => hI.2 e (mem_filter.2 ⟨he, hsub.trans hI.1⟩) hsub⟩

theorem restrict_degree_mono {S S' : Finset V} (h : S' ⊆ S) (v : V) :
    (restrict H S').degree v ≤ (restrict H S).degree v := by
  unfold USystem.degree restrict
  apply card_le_card
  intro e he
  simp only [mem_filter] at he ⊢
  exact ⟨⟨he.1.1, he.1.2.trans h⟩, he.2⟩

/-- Three times the number of edges is the sum of the degrees. -/
theorem three_mul_card_edges : 3 * H.edges.card = ∑ u ∈ H.verts, H.degree u := by
  rw [← USystem.sum_card_inter (H := H) H.verts]
  rw [sum_congr rfl fun e he => by rw [inter_eq_left.mpr (H.edge_sub e he), H.card_edge e he]]
  rw [sum_const, smul_eq_mul, mul_comm]

open scoped Classical in
/-- The triangles of `H`, as ordered triples of edges. -/
noncomputable def tri : Finset (Finset V × Finset V × Finset V) :=
  (H.edges ×ˢ H.edges ×ˢ H.edges).filter fun q => q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
    ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x ∈ q.1 ∧ x ∈ q.2.1 ∧ y ∈ q.2.1 ∧ y ∈ q.2.2 ∧
      z ∈ q.2.2 ∧ z ∈ q.1

/-- The vertex sets of the triangles of `H`. -/
noncomputable def triSets : Finset (Finset V) := (tri H).image fun q => q.1 ∪ q.2.1 ∪ q.2.2

theorem mem_tri {e f g : Finset V} : (e, f, g) ∈ tri H ↔ e ∈ H.edges ∧ f ∈ H.edges ∧ g ∈ H.edges ∧
    e ≠ f ∧ f ≠ g ∧ e ≠ g ∧ ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x ∈ e ∧ x ∈ f ∧ y ∈ f ∧ y ∈ g ∧
      z ∈ g ∧ z ∈ e := by
  unfold tri
  simp only [mem_filter, mem_product]
  tauto

theorem triSets_sub {t : Finset V} (ht : t ∈ triSets H) : t ⊆ H.verts := by
  obtain ⟨⟨e, f, g⟩, hq, rfl⟩ := mem_image.mp ht
  rw [mem_tri] at hq
  exact union_subset (union_subset (H.edge_sub e hq.1) (H.edge_sub f hq.2.1)) (H.edge_sub g hq.2.2.1)

/-- The vertex set of a triangle has at least six elements. -/
theorem six_le_card (hlin : H.IsLinear) {t : Finset V} (ht : t ∈ triSets H) : 6 ≤ t.card := by
  obtain ⟨⟨e, f, g⟩, hq, rfl⟩ := mem_image.mp ht
  show 6 ≤ (e ∪ f ∪ g).card
  rw [mem_tri] at hq
  obtain ⟨he, hf, hg, hef, hfg, heg, -⟩ := hq
  have h1 := card_union_add_card_inter e f
  have h2 := card_union_add_card_inter (e ∪ f) g
  have h3 : ((e ∪ f) ∩ g).card ≤ (e ∩ g).card + (f ∩ g).card := by
    rw [union_inter_distrib_right]; exact card_union_le _ _
  have := hlin e he f hf hef
  have := hlin e he g hg heg
  have := hlin f hf g hg hfg
  rw [H.card_edge e he, H.card_edge f hf] at h1
  rw [H.card_edge g hg] at h2
  omega

/-- A triangle of a restriction gives a triangle of `H` inside `S`. -/
theorem triSets_of_restrict {S : Finset V} (h : (restrict H S).HasTriangle) :
    ∃ t ∈ triSets H, t ⊆ S := by
  obtain ⟨e, he, f, hf, g, hg, hef, hfg, heg, x, y, z, hxy, hyz, hxz, h1, h2, h3, h4, h5, h6⟩ := h
  simp only [restrict, mem_filter] at he hf hg
  refine ⟨e ∪ f ∪ g, mem_image.mpr ⟨(e, f, g), ?_, rfl⟩,
    union_subset (union_subset he.2 hf.2) hg.2⟩
  rw [mem_tri]
  exact ⟨he.1, hf.1, hg.1, hef, hfg, heg, x, y, z, hxy, hyz, hxz, h1, h2, h3, h4, h5, h6⟩

/-- Pairs of edges through a common vertex. -/
noncomputable def meet : Finset (Finset V × Finset V) :=
  (H.edges ×ˢ H.edges).filter fun q => (q.1 ∩ q.2).Nonempty

theorem card_meet_le : (meet H).card ≤ ∑ x ∈ H.verts, H.degree x ^ 2 := by
  have hsub : meet H ⊆ H.verts.biUnion fun x =>
      H.edges.filter (x ∈ ·) ×ˢ H.edges.filter (x ∈ ·) := by
    intro q hq
    simp only [meet, mem_filter, mem_product] at hq
    obtain ⟨⟨he, hf⟩, x, hx⟩ := hq
    rw [mem_inter] at hx
    simp only [mem_biUnion, mem_product, mem_filter]
    exact ⟨x, H.edge_sub _ he hx.1, ⟨he, hx.1⟩, hf, hx.2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  refine sum_congr rfl fun x _ => ?_
  rw [card_product, sq]
  rfl

theorem card_tri_le (hlin : H.IsLinear) : (tri H).card ≤ 9 * (meet H).card := by
  refine card_le_mul_card_image_of_maps_to (f := fun q => (q.1, q.2.1)) ?_ 9 ?_
  · rintro ⟨e, f, g⟩ hq
    rw [mem_tri] at hq
    obtain ⟨he, hf, -, -, -, -, x, -, -, -, -, -, hx1, hx2, -⟩ := hq
    simp only [meet, mem_filter, mem_product]
    exact ⟨⟨he, hf⟩, x, mem_inter.mpr ⟨hx1, hx2⟩⟩
  · rintro ⟨e, f⟩ hb
    simp only [meet, mem_filter, mem_product] at hb
    let G : Finset (Finset V) := (f ×ˢ e).biUnion fun yz =>
      H.edges.filter fun g => yz.1 ≠ yz.2 ∧ yz.1 ∈ g ∧ yz.2 ∈ g
    have hfib : (tri H).filter (fun q => (q.1, q.2.1) = (e, f)) ⊆ G.image fun g => (e, f, g) := by
      rintro ⟨e', f', g⟩ hq
      rw [mem_filter, mem_tri] at hq
      obtain ⟨⟨-, -, hg, -, -, -, x, y, z, -, hyz, -, -, -, hy1, hy2, hz1, hz2⟩, hq⟩ := hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      refine mem_image.mpr ⟨g, ?_, rfl⟩
      simp only [G, mem_biUnion, mem_product, mem_filter]
      exact ⟨(y, z), ⟨hy1, hz2⟩, hg, hyz, hy2, hz1⟩
    refine (card_le_card hfib).trans (card_image_le.trans (card_biUnion_le.trans ?_))
    have hone : ∀ yz ∈ f ×ˢ e,
        (H.edges.filter fun g => yz.1 ≠ yz.2 ∧ yz.1 ∈ g ∧ yz.2 ∈ g).card ≤ 1 := by
      intro yz _
      rw [card_le_one]
      intro g1 hg1 g2 hg2
      simp only [mem_filter] at hg1 hg2
      by_contra hne
      exact USystem.pair_sub_card_le hlin hg1.1 hg2.1 hne hg1.2.1 hg1.2.2.1 hg2.2.2.1
        hg1.2.2.2 hg2.2.2.2
    refine (sum_le_sum hone).trans ?_
    rw [sum_const, smul_eq_mul, mul_one, card_product, H.card_edge e hb.1.1, H.card_edge f hb.1.2]

/-- At most `9 n d²` triangles. -/
theorem card_triSets_le (hlin : H.IsLinear) {d : ℝ} (hdeg : ∀ v ∈ H.verts, (H.degree v : ℝ) ≤ d) :
    ((triSets H).card : ℝ) ≤ 9 * H.verts.card * d ^ 2 := by
  have h1 : (triSets H).card ≤ 9 * ∑ x ∈ H.verts, H.degree x ^ 2 :=
    card_image_le.trans ((card_tri_le H hlin).trans (Nat.mul_le_mul_left 9 (card_meet_le H)))
  have h2 : ∑ x ∈ H.verts, (H.degree x : ℝ) ^ 2 ≤ ∑ _x ∈ H.verts, d ^ 2 :=
    sum_le_sum fun x hx => pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg x hx) 2
  rw [sum_const, nsmul_eq_mul] at h2
  calc ((triSets H).card : ℝ) ≤ 9 * ∑ x ∈ H.verts, (H.degree x : ℝ) ^ 2 := by exact_mod_cast h1
    _ ≤ 9 * (H.verts.card * d ^ 2) := by linarith
    _ = 9 * H.verts.card * d ^ 2 := by ring

/-- At most `n d / 3` edges. -/
theorem card_edges_le {d : ℝ} (hdeg : ∀ v ∈ H.verts, (H.degree v : ℝ) ≤ d) :
    (H.edges.card : ℝ) ≤ H.verts.card * d / 3 := by
  have h1 : (3 : ℝ) * H.edges.card = ∑ u ∈ H.verts, (H.degree u : ℝ) := by
    exact_mod_cast three_mul_card_edges H
  have h2 : ∑ u ∈ H.verts, (H.degree u : ℝ) ≤ ∑ _u ∈ H.verts, d := sum_le_sum hdeg
  rw [sum_const, nsmul_eq_mul] at h2
  linarith

/-- Vertices of degree more than `K` inside `S`: at most `3 |E(S)| / K` of them. -/
theorem card_high_le (S : Finset V) {K : ℝ} (hK : 0 < K) :
    ((S.filter fun v => K < ((restrict H S).degree v : ℝ)).card : ℝ) ≤
      3 * ((H.edges.filter (· ⊆ S)).card : ℝ) / K := by
  rw [le_div_iff₀ hK]
  have h3 : 3 * (H.edges.filter (· ⊆ S)).card = ∑ u ∈ S, (restrict H S).degree u :=
    three_mul_card_edges (restrict H S)
  have h3' : (3 : ℝ) * (H.edges.filter (· ⊆ S)).card = ∑ u ∈ S, ((restrict H S).degree u : ℝ) := by
    exact_mod_cast h3
  have h4 : ∑ u ∈ S.filter (fun v => K < ((restrict H S).degree v : ℝ)), K ≤
      ∑ u ∈ S.filter (fun v => K < ((restrict H S).degree v : ℝ)), ((restrict H S).degree u : ℝ) :=
    sum_le_sum fun u hu => (mem_filter.mp hu).2.le
  have h5 : ∑ u ∈ S.filter (fun v => K < ((restrict H S).degree v : ℝ)),
      ((restrict H S).degree u : ℝ) ≤ ∑ u ∈ S, ((restrict H S).degree u : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  rw [sum_const, nsmul_eq_mul] at h4
  linarith

/-- A hitting set: one vertex from each member of a family of nonempty sets. -/
theorem exists_hitting (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.Nonempty) :
    ∃ R : Finset V, R.card ≤ T.card ∧ ∀ t ∈ T, ∃ x ∈ t, x ∈ R := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert t T ht ih =>
    obtain ⟨R, hR, hhit⟩ := ih fun s hs => hT s (mem_insert_of_mem hs)
    obtain ⟨x, hx⟩ := hT t (mem_insert_self t T)
    refine ⟨insert x R, ?_, ?_⟩
    · rw [card_insert_of_notMem ht]
      exact (card_insert_le x R).trans (by omega)
    · intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact ⟨x, hx, mem_insert_self x R⟩
      · obtain ⟨y, hy, hyR⟩ := hhit s hs
        exact ⟨y, hy, mem_insert_of_mem hyR⟩

end Triples

end LeanAportes.Furedi589
