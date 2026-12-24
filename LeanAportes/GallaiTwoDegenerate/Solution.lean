/-
Copyright 2026 The Formal Conjectures Authors.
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

public import LeanAportes.GallaiTwoDegenerate.Induction

@[expose] public section

/-! # Gallai's path decomposition for 2-degenerate graphs

The definitions `SimpleGraph.IsDecomposition`, `SimpleGraph.neighborsWithin`,
`SimpleGraph.IsDegenerate` and `Erdos583.IsPathSubgraph` are copied verbatim from
google-deepmind/formal-conjectures (commit 6537f5643), as in `Challenge.lean`. The decomposition of
an edge set into paths (`good_of_twoDeg`, in `Induction.lean`) is transferred to `SimpleGraph`,
each path becoming a walk with no repeated vertices, which gives Theorem 1 and Corollary 1 of

* Anto, Nevil and Basavaraju, Manu, *Gallai's path decomposition for 2-degenerate graphs*.
  Discrete Math. Theor. Comput. Sci. 25:1 (2023). arXiv:2211.07159.
-/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SimpleGraph

/--
`D` is a decomposition of `G` into edge-disjoint subgraphs: the edge sets of the members of `D`
are pairwise disjoint and their union is the edge set of `G`.
-/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

end SimpleGraph

namespace Erdos583

/--
A subgraph `H` of `G` is a path subgraph if it is the subgraph traced out by a path in `G`,
i.e. a walk with no repeated vertices.
-/
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

end Erdos583

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma pw_ne {α : Type*} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha']; exact h.1 b hb'
    · rw [hb']; exact hs _ _ (h.1 a ha')
    · exact ih h.2 a ha' b hb' hab

lemma pedges_support_G {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    pedges w.support = w.edges := by
  induction w with
  | nil => simp
  | @cons a b c hadj w ih =>
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, ← ih]
    cases w with
    | nil => simp
    | cons h w' => simp

lemma walk_of_list {G : SimpleGraph V} : ∀ (p : List V) (u : V), p.head? = some u →
    (∀ e ∈ pedges p, e ∈ G.edgeSet) → ∃ v, ∃ w : G.Walk u v, w.support = p
  | [], _, h, _ => by simp at h
  | [a], u, hu, _ => by
    obtain rfl : a = u := by simpa using hu
    exact ⟨a, .nil, rfl⟩
  | a :: b :: l, u, hu, hF => by
    obtain rfl : a = u := by simpa using hu
    have hab : G.Adj a b := by
      have := hF s(a, b) (by simp)
      simpa using this
    obtain ⟨v, w, hw⟩ := walk_of_list (b :: l) b rfl fun e he =>
      hF e (by rw [pedges_cons_cons]; exact List.mem_cons_of_mem _ he)
    exact ⟨v, .cons hab w, by simp [hw]⟩

/-- A decomposition into lists gives a decomposition into path subgraphs. -/
lemma bridge (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet)
    {D : List (List V)} (hD : IsDec F D) :
    ∃ D' : Finset G.Subgraph, (∀ H ∈ D', Erdos583.IsPathSubgraph H) ∧ G.IsDecomposition D' ∧
      D'.card ≤ D.length := by
  classical
  have hS : ∀ p ∈ D, ∃ H : G.Subgraph, Erdos583.IsPathSubgraph H ∧
      ∀ e, e ∈ H.edgeSet ↔ e ∈ pedges p := by
    intro p hp
    obtain ⟨hnd, h2⟩ := hD.1 p hp
    obtain ⟨u, hu⟩ : ∃ u, p.head? = some u := by
      rcases p with _ | ⟨u, _⟩
      · simp at h2
      · exact ⟨u, rfl⟩
    obtain ⟨v, w, hw⟩ := walk_of_list p u hu fun e he => (hF e).mp (hD.mem hp he)
    refine ⟨w.toSubgraph, ⟨u, v, w, (SimpleGraph.Walk.isPath_def w).mpr (hw ▸ hnd), rfl⟩,
      fun e => ?_⟩
    rw [SimpleGraph.Walk.mem_edges_toSubgraph, ← pedges_support_G w, hw]
  choose! Hf hHpath hHe using hS
  obtain ⟨-, hnd, hall⟩ := hD
  have hpw := (List.nodup_flatMap.mp hnd).2
  refine ⟨D.toFinset.image Hf, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    exact hHpath p (List.mem_toFinset.mp hp)
  · intro H1 h1 H2 h2 hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    have hp' := List.mem_toFinset.mp hp
    have hq' := List.mem_toFinset.mp hq
    have hpq : p ≠ q := fun e => hne (by rw [e])
    have hdis := pw_ne (fun a b h => List.Disjoint.symm h) hpw p hp' q hq' hpq
    show Disjoint (Hf p).edgeSet (Hf q).edgeSet
    rw [Set.disjoint_left]
    intro e he1 he2
    exact hdis ((hHe p hp' e).mp he1) ((hHe q hq' e).mp he2)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, hH, he⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
      have hp' := List.mem_toFinset.mp hp
      exact (hF e).mp ((hall e).mp (List.mem_flatMap.mpr ⟨p, hp', (hHe p hp' e).mp he⟩))
    · intro he
      obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp ((hall e).mpr ((hF e).mpr he))
      exact ⟨Hf p, Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩,
        (hHe p hp e).mpr hep⟩
  · exact Finset.card_image_le.trans (List.toFinset_card_le D)

lemma ncard_nbr (F : Finset (Sym2 V)) (v : V) : {w | s(v, w) ∈ F}.ncard = deg F v := by
  have hs : {w | s(v, w) ∈ F} = ↑(Finset.univ.filter fun w => s(v, w) ∈ F) := by ext; simp
  have hinj : Function.Injective (fun w => s(v, w)) := by
    intro a b h; exact Sym2.congr_right.mp h
  rw [hs, Set.ncard_coe_finset]
  unfold deg
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨hw, Sym2.mem_mk_left _ _⟩
  · rintro ⟨he, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨w, he, rfl⟩

section graph

variable (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet)
include hF

lemma gr_eq : gr F = G := by
  ext a b
  rw [gr_adj, hF, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩

lemma deg_eq_ncard (v : V) : deg F v = (G.neighborSet v).ncard := by
  rw [← ncard_nbr]
  congr 1
  ext w
  simp [hF]

lemma loopless_of : Loopless F := fun e he => G.not_isDiag_of_mem_edgeSet ((hF e).mp he)

lemma twoDeg_of (h2 : G.IsDegenerate 2) : TwoDeg F := by
  classical
  intro F' hF' hne
  obtain ⟨e, he⟩ := hne
  obtain ⟨p, q⟩ := e
  obtain ⟨t, ht, hdeg⟩ := h2 (vs F') ⟨p, mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩⟩
  refine ⟨t, deg_pos_iff.mpr ht, le_trans ?_ hdeg⟩
  rw [← ncard_nbr, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  rw [Finset.mem_coe]
  unfold SimpleGraph.neighborsWithin
  rw [Finset.mem_filter]
  refine ⟨mem_vs.mpr ⟨_, hw, Sym2.mem_mk_right _ _⟩, ?_⟩
  have := (hF _).mp (hF' hw)
  simpa using this

lemma noTri_of (hT : ∀ C : G.ConnectedComponent,
    ¬ (C.supp.ncard = 3 ∧ ∀ u ∈ C.supp, ∀ w ∈ C.supp, u ≠ w → G.Adj u w)) : NoTri F := by
  intro a b c habc
  obtain ⟨hab, hbc, hac, hsub, hda, hdb, hdc⟩ := habc
  have hmem : ∀ x y, s(x, y) ∈ tri a b c → G.Adj x y := fun x y h => by
    have := (hF _).mp (hsub h)
    simpa using this
  have e1 : s(a, b) ∈ F := hsub (by simp [tri])
  have e2 : s(b, c) ∈ F := hsub (by simp [tri])
  have e3 : s(a, c) ∈ F := hsub (by simp [tri])
  -- the vertices reachable from `a` are `a`, `b` and `c`
  have hcl : ∀ t, G.Reachable a t → t = a ∨ t = b ∨ t = c := by
    intro t ht
    rw [← gr_eq G hF] at ht
    refine reach_closed (F := F) (R := fun t => t = a ∨ t = b ∨ t = c) (Or.inl rfl) ?_ ht
    intro p q hpq _ hp
    change p = a ∨ p = b ∨ p = c at hp
    show q = a ∨ q = b ∨ q = c
    rcases hp with rfl | rfl | rfl
    · rcases edges_two hda e1 e3 hbc _ hpq (Sym2.mem_mk_left _ _) with h | h <;>
        rw [Sym2.congr_right.mp h] <;> simp
    · rcases edges_two hdb (by rw [Sym2.eq_swap]; exact e1) e2 hac _ hpq (Sym2.mem_mk_left _ _)
        with h | h <;> rw [Sym2.congr_right.mp h] <;> simp
    · rcases edges_two hdc (by rw [Sym2.eq_swap]; exact e3) (by rw [Sym2.eq_swap]; exact e2)
        hab _ hpq (Sym2.mem_mk_left _ _) with h | h <;> rw [Sym2.congr_right.mp h] <;> simp
  have hsupp : (G.connectedComponentMk a).supp = {a, b, c} := by
    ext t
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h; exact hcl t h.symm
    · rintro (rfl | rfl | rfl)
      · exact SimpleGraph.Reachable.refl _
      · exact (hmem _ _ (by simp [tri])).reachable.symm
      · exact (hmem _ _ (by simp [tri])).reachable.symm
  apply hT (G.connectedComponentMk a)
  rw [hsupp]
  refine ⟨?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) huw
    all_goals first
      | exact absurd rfl huw
      | exact hmem _ _ (by simp [tri])
      | exact (hmem _ _ (by simp [tri])).symm

end graph

end LeanAportes.GallaiTwoDegenerate

namespace Erdos583

open SimpleGraph

/-- **Corollary 1** of Anto and Basavaraju: a 2-degenerate graph on `n` vertices none of whose
components is a triangle has a decomposition into at most `⌊n/2⌋` paths. -/
theorem erdos_583.variants.two_degenerate_no_triangle_component {V : Type*} [Fintype V] (G : SimpleGraph V) (h2 : G.IsDegenerate 2)
    (hT : ∀ C : G.ConnectedComponent,
      ¬ (C.supp.ncard = 3 ∧ ∀ u ∈ C.supp, ∀ w ∈ C.supp, u ≠ w → G.Adj u w)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  set F : Finset (Sym2 V) := Finset.univ.filter fun e => e ∈ G.edgeSet with hFdef
  have hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet := fun e => by simp [hFdef]
  obtain ⟨D, hD, hlen⟩ := LeanAportes.GallaiTwoDegenerate.good_of_twoDeg (LeanAportes.GallaiTwoDegenerate.loopless_of G hF) (LeanAportes.GallaiTwoDegenerate.twoDeg_of G hF h2)
    (LeanAportes.GallaiTwoDegenerate.noTri_of G hF hT)
  obtain ⟨D', h1, h2', h3⟩ := LeanAportes.GallaiTwoDegenerate.bridge G hF hD
  refine ⟨D', h1, h2', ?_⟩
  have := Finset.card_le_univ (LeanAportes.GallaiTwoDegenerate.vs F)
  omega

lemma supp_univ {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (C : G.ConnectedComponent) :
    C.supp = Set.univ := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h c =>
    ext t
    simp only [Set.mem_univ, iff_true]
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact hG.preconnected t c

lemma no_triangle_comp {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hT : ¬ (Fintype.card V = 3 ∧ G = ⊤)) (C : G.ConnectedComponent) :
    ¬ (C.supp.ncard = 3 ∧ ∀ u ∈ C.supp, ∀ w ∈ C.supp, u ≠ w → G.Adj u w) := by
  rintro ⟨h3, hadj⟩
  rw [supp_univ hG C] at h3 hadj
  refine hT ⟨by rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h3, ?_⟩
  ext u w
  simp only [SimpleGraph.top_adj]
  exact ⟨G.ne_of_adj, fun h => hadj u trivial w trivial h⟩

/-- **Theorem 1** of Anto and Basavaraju: a connected 2-degenerate graph on `n` vertices that is
not a triangle has a decomposition into at most `⌊n/2⌋` paths. -/
theorem erdos_583.variants.two_degenerate_floor {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (h2 : G.IsDegenerate 2) (hT : ¬ (Fintype.card V = 3 ∧ G = ⊤)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 :=
  erdos_583.variants.two_degenerate_no_triangle_component G h2 (no_triangle_comp hG hT)

/-- Gallai's conjecture (Erdős Problem 583) for connected 2-degenerate graphs. -/
theorem erdos_583.variants.two_degenerate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (h2 : G.IsDegenerate 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  by_cases hT : Fintype.card V = 3 ∧ G = ⊤
  · -- the triangle: two paths
    obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ := Finset.card_eq_three.mp
      (show (Finset.univ : Finset V).card = 3 by rw [Finset.card_univ]; exact hT.1)
    have hmem : ∀ t : V, t = a ∨ t = b ∨ t = c := fun t => by
      have := Finset.mem_univ t
      rw [huniv] at this
      simpa using this
    set F : Finset (Sym2 V) := (LeanAportes.GallaiTwoDegenerate.pedges [a, b, c]).toFinset ∪ (LeanAportes.GallaiTwoDegenerate.pedges [a, c]).toFinset
      with hFdef
    have hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet := by
      intro e
      induction e using Sym2.ind with
      | _ p q =>
        rw [SimpleGraph.mem_edgeSet, hT.2, SimpleGraph.top_adj, hFdef]
        rcases hmem p with rfl | rfl | rfl <;> rcases hmem q with rfl | rfl | rfl <;>
          simp [LeanAportes.GallaiTwoDegenerate.pedges_cons_cons, LeanAportes.GallaiTwoDegenerate.pedges_single, Sym2.eq_iff, hab, hac, hbc, hab.symm,
            hac.symm, hbc.symm]
    have hP1 : LeanAportes.GallaiTwoDegenerate.IsP [a, b, c] := ⟨by simp [hab, hac, hbc], by simp⟩
    have hP2 : LeanAportes.GallaiTwoDegenerate.IsP [a, c] := ⟨by simp [hac], by simp⟩
    have hdis : Disjoint (LeanAportes.GallaiTwoDegenerate.pedges [a, b, c]).toFinset (LeanAportes.GallaiTwoDegenerate.pedges [a, c]).toFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [LeanAportes.GallaiTwoDegenerate.pedges_cons_cons, LeanAportes.GallaiTwoDegenerate.pedges_single, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at h1 h2
      rw [h2] at h1
      rcases h1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
    have hD := (LeanAportes.GallaiTwoDegenerate.IsDec.single hP1).append (LeanAportes.GallaiTwoDegenerate.IsDec.single hP2) hdis
    obtain ⟨D', h1, h2', h3⟩ := LeanAportes.GallaiTwoDegenerate.bridge G hF hD
    refine ⟨D', h1, h2', ?_⟩
    have h4 : 1 < ⌈(Fintype.card V : ℚ) / 2⌉₊ := Nat.lt_ceil.mpr (by rw [hT.1]; norm_num)
    simp only [List.length_append, List.length_singleton] at h3
    omega
  · obtain ⟨D, h1, h2', h3⟩ := erdos_583.variants.two_degenerate_floor G hG h2 hT
    refine ⟨D, h1, h2', h3.trans ?_⟩
    have : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (⌈(Fintype.card V : ℚ) / 2⌉₊ : ℚ) :=
      (Nat.cast_div_le).trans (Nat.le_ceil _)
    exact_mod_cast this

end Erdos583

end
