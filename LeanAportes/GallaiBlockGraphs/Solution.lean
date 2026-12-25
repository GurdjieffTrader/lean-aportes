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

public import LeanAportes.GallaiBlockGraphs.Induction

@[expose] public section

/-! # Gallai's path decomposition for block graphs

The definitions `SimpleGraph.IsDecomposition` and `Erdos583.IsPathSubgraph` are copied verbatim
from google-deepmind/formal-conjectures (commit 6537f5643), as in `Challenge.lean`, where
`Erdos583.IsBlockGraph` is also defined. The decomposition of the edge set into paths
(`block_state`, in `Induction.lean`) is transferred to `SimpleGraph`, each path becoming a walk
with no repeated vertices, which gives Theorem 2.4 of

* Chen, Xiaohong and Wu, Baoyindureng, *Gallai's path decomposition conjecture for block graphs*.
  AIMS Mathematics 10(1) (2025), 1438–1447. doi:10.3934/math.2025066.

and, for every connected block graph, the bound of Gallai's conjecture (Erdős Problem 583).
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

end SimpleGraph

open SimpleGraph

namespace Erdos583

/--
A subgraph `H` of `G` is a path subgraph if it is the subgraph traced out by a path in `G`,
i.e. a walk with no repeated vertices.
-/
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

/-- Any two vertices of a cycle of `G` are adjacent. For a connected graph this says that `G` is a
block graph, every block (maximal 2-connected subgraph) being a clique: a cycle lies inside one
block, and by Whitney's theorem any two vertices of a block with at least three vertices lie on a
common cycle. -/
def IsBlockGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∀ v ∈ c.support, ∀ w ∈ c.support, v ≠ w → G.Adj v w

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

section graph

variable (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet)
include hF

lemma gr_eq : gr F = G := by
  ext a b
  rw [gr_adj, hF, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩

lemma loopless_G : ∀ e ∈ F, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet ((hF e).mp he)

lemma EU_univ : EU F Finset.univ = F := by
  ext e; simp [EU]

lemma conn_univ (hG : G.Connected) : Conn F Finset.univ := by
  intro a _ b _
  rw [EU_univ G hF, gr_eq G hF]
  exact hG.preconnected a b

/-- The cycle condition gives the list form used in the proof. -/
lemma blkL_of (hB : Erdos583.IsBlockGraph G) : BlkL F := by
  intro y P a b hnd ha hb hya hyb hP hlen u hu v hv huv
  obtain ⟨b', w, hw⟩ := walk_of_list (G := G) P a ha (fun e he => (hF e).mp (hP e he))
  have hb' : b' = b := by
    have h1 : w.support.getLast? = some b' := by
      rw [List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]
    rw [hw, hb] at h1
    exact (Option.some.inj h1).symm
  subst hb'
  have hya' : G.Adj y a := by simpa using (hF _).mp hya
  have hby' : G.Adj b' y := by
    have := (hF _).mp hyb
    rw [Sym2.eq_swap] at this
    simpa using this
  have hyP : y ∉ P := (List.nodup_cons.mp hnd).1
  have hPnd : P.Nodup := (List.nodup_cons.mp hnd).2
  have hab : a ≠ b' := head_ne_last ⟨hPnd, hlen⟩ ha hb
  let p' : G.Walk y b' := SimpleGraph.Walk.cons hya' w
  have hp' : p'.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨(SimpleGraph.Walk.isPath_def w).mpr (hw ▸ hPnd), by rw [hw]; exact hyP⟩
  have he : s(b', y) ∉ p'.edges := by
    simp only [p', SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hyP (h1 ▸ List.mem_of_getLast? hb)
      · exact hab h1.symm
    · exact hyP (hw ▸ w.snd_mem_support_of_mem_edges h)
  have hc := (SimpleGraph.Walk.cons_isCycle_iff p' hby').mpr ⟨hp', he⟩
  have hsupp : ∀ t ∈ y :: P, t ∈ (SimpleGraph.Walk.cons hby' p').support := by
    intro t ht
    simp only [p', SimpleGraph.Walk.support_cons, hw]
    exact List.mem_cons_of_mem _ ht
  exact (hF _).mpr (hB b' _ hc u (hsupp u hu) v (hsupp v hv) huv)

lemma isClq_univ (h : IsClq F Finset.univ) : G = ⊤ := by
  ext a b
  simp only [SimpleGraph.top_adj]
  refine ⟨G.ne_of_adj, fun hab => ?_⟩
  have := (hF _).mp (h a (Finset.mem_univ _) b (Finset.mem_univ _) hab)
  simpa using this

end graph

end LeanAportes.GallaiTwoDegenerate

namespace Erdos583

/-- Gallai's conjecture (Erdős Problem 583) for block graphs: a connected block graph on `n`
vertices has a decomposition into at most `⌈n/2⌉` paths. -/
theorem erdos_583.variants.block_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hB : IsBlockGraph G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  set F : Finset (Sym2 V) := Finset.univ.filter fun e => e ∈ G.edgeSet with hFdef
  have hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet := fun e => by simp [hFdef]
  obtain ⟨y⟩ := hG.nonempty
  obtain ⟨D, hD, hs⟩ := LeanAportes.GallaiTwoDegenerate.block_state (LeanAportes.GallaiTwoDegenerate.blkL_of G hF hB) (LeanAportes.GallaiTwoDegenerate.loopless_G G hF) _ Finset.univ rfl y
    (Finset.mem_univ _) (LeanAportes.GallaiTwoDegenerate.conn_univ G hF hG)
  rw [LeanAportes.GallaiTwoDegenerate.EU_univ G hF] at hD
  obtain ⟨D', h1, h2, h3⟩ := LeanAportes.GallaiTwoDegenerate.bridge G hF hD
  refine ⟨D', h1, h2, ?_⟩
  rw [Finset.card_univ] at hs
  have hle : 2 * D'.card ≤ Fintype.card V + 1 := by omega
  rcases Nat.eq_zero_or_pos D'.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨k, hk⟩ : ∃ k, D'.card = k + 1 := ⟨D'.card - 1, by omega⟩
    rw [hk, Nat.add_one_le_iff, Nat.lt_ceil]
    have : 2 * k < Fintype.card V := by omega
    have : (2 * k : ℚ) < Fintype.card V := by exact_mod_cast this
    linarith

/-- **Theorem 2.4** of Chen and Wu: a non-complete block graph on `n` vertices has a decomposition
into at most `⌊n/2⌋` paths. -/
theorem erdos_583.variants.block_graph_noncomplete {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hB : IsBlockGraph G) (hK : G ≠ ⊤) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  set F : Finset (Sym2 V) := Finset.univ.filter fun e => e ∈ G.edgeSet with hFdef
  have hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet := fun e => by simp [hFdef]
  obtain ⟨y⟩ := hG.nonempty
  obtain ⟨D, hD, hs⟩ := LeanAportes.GallaiTwoDegenerate.block_state (LeanAportes.GallaiTwoDegenerate.blkL_of G hF hB) (LeanAportes.GallaiTwoDegenerate.loopless_G G hF) _ Finset.univ rfl y
    (Finset.mem_univ _) (LeanAportes.GallaiTwoDegenerate.conn_univ G hF hG)
  rw [LeanAportes.GallaiTwoDegenerate.EU_univ G hF] at hD
  obtain ⟨D', h1, h2, h3⟩ := LeanAportes.GallaiTwoDegenerate.bridge G hF hD
  refine ⟨D', h1, h2, ?_⟩
  rw [Finset.card_univ] at hs
  rcases hs with hs | hs | ⟨-, -, hc⟩
  · omega
  · omega
  · exact absurd (LeanAportes.GallaiTwoDegenerate.isClq_univ G hF hc) hK

end Erdos583

end
