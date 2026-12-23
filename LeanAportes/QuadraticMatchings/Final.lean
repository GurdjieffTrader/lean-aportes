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

public import LeanAportes.QuadraticMatchings.Large

@[expose] public section

/-! From finite edge sets to the statement with subgraphs and walks. -/

open Finset SimpleGraph

namespace LeanAportes.QuadraticMatchings

variable {n : ℕ}

lemma matching_unique {M : (hypercube n).Subgraph} (hM : M.IsMatching) {a b c : Fin n → Bool}
    (hab : M.Adj a b) (hac : M.Adj a c) : b = c :=
  (hM (M.edge_vert hab)).unique hab hac

lemma pair_of_mem {e : Finset (Fin n → Bool)} (he : #e = 2) {x : Fin n → Bool} (hx : x ∈ e) :
    ∃ y, y ≠ x ∧ e = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨b, hab.symm, rfl⟩
  · rw [mem_singleton.mp hx]; exact ⟨a, hab, pair_comm _ _⟩

lemma eq_pair_of_mem {e : Finset (Fin n → Bool)} (he : #e = 2) {x y : Fin n → Bool} (hx : x ∈ e)
    (hy : y ∈ e) (hxy : x ≠ y) : e = {x, y} := by
  obtain ⟨z, hzx, rfl⟩ := pair_of_mem he hx
  rcases mem_insert.mp hy with h | h
  · exact absurd h.symm hxy
  · rw [mem_singleton.mp h]

theorem main (hn : 2 ≤ n) (M : (hypercube n).Subgraph) (hM : M.IsMatching)
    (hcard : 16 * M.edgeSet.ncard ≤ n ^ 2 + 4 * n) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  classical
  set Mf : Finset (Finset (Fin n → Bool)) := M.edgeSet.toFinset.image Sym2.toFinset with hMf
  have hmemMf : ∀ e, e ∈ Mf ↔ ∃ x y, M.Adj x y ∧ e = {x, y} := by
    intro e
    simp only [hMf, mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Sym2.ind with
      | _ x y => exact ⟨x, y, hz, Sym2.toFinset_mk_eq⟩
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨s(x, y), hxy, Sym2.toFinset_mk_eq⟩
  have hMs : ∀ e ∈ Mf, ∃ x y, e = {x, y} ∧ (hypercube n).Adj x y := by
    intro e he
    obtain ⟨x, y, hxy, rfl⟩ := (hmemMf e).mp he
    exact ⟨x, y, rfl, M.adj_sub hxy⟩
  have hMfm : IsMatching Mf := by
    refine ⟨fun e he => ?_, fun e he f hf hef => ?_⟩
    · obtain ⟨x, y, rfl, hxy⟩ := hMs e he
      exact card_pair hxy.ne
    · rw [Finset.disjoint_left]
      intro v hve hvf
      apply hef
      have key : ∀ g ∈ Mf, v ∈ g → ∃ u, M.Adj v u ∧ g = {v, u} := by
        intro g hg hvg
        obtain ⟨x, y, hxy, rfl⟩ := (hmemMf g).mp hg
        rcases mem_insert.mp hvg with rfl | h
        · exact ⟨y, hxy, rfl⟩
        · rw [mem_singleton.mp h]; exact ⟨x, hxy.symm, pair_comm _ _⟩
      obtain ⟨u, hu, rfl⟩ := key e he hve
      obtain ⟨u', hu', rfl⟩ := key f hf hvf
      rw [matching_unique hM hu hu']
  have hc : 16 * #Mf ≤ n ^ 2 + 4 * n := by
    have : #Mf ≤ M.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']; exact card_image_le
    omega
  obtain ⟨F, hF⟩ := ext_all n hn Mf hMfm hMs hc
  have hFadj : ∀ e ∈ F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → (hypercube n).Adj x y := by
    intro e he x hx y hy hxy
    by_cases heM : e ∈ Mf
    · obtain ⟨a, b, rfl, hab⟩ := hMs e heM
      have hx' : x = a ∨ x = b := by simpa using hx
      have hy' : y = a ∨ y = b := by simpa using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hab.symm
      · exact absurd rfl hxy
    · exact hF.short e he heM x hx y hy hxy
  let H : SimpleGraph (Fin n → Bool) :=
    { Adj := fun x y => x ≠ y ∧ ({x, y} : Finset _) ∈ F
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hHle : H ≤ hypercube n := fun x y h =>
    hFadj _ h.2 x (mem_insert_self _ _) y (mem_insert_of_mem (mem_singleton_self _)) h.1
  have hnb : ∀ v, (H.neighborSet v).ncard = 2 := by
    intro v
    have himg : (fun y => ({v, y} : Finset (Fin n → Bool))) '' H.neighborSet v =
        ↑(F.filter (v ∈ ·)) := by
      ext e
      simp only [Set.mem_image, mem_neighborSet, coe_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy.2, mem_insert_self _ _⟩
      · rintro ⟨he, hve⟩
        obtain ⟨y, hyv, rfl⟩ := pair_of_mem (hF.two_sets e he) hve
        exact ⟨y, ⟨hyv.symm, he⟩, rfl⟩
    have hinj : Set.InjOn (fun y => ({v, y} : Finset (Fin n → Bool))) (H.neighborSet v) := by
      intro y hy y' hy' h
      have : y ∈ ({v, y'} : Finset _) := by
        have h0 : y ∈ ({v, y} : Finset (Fin n → Bool)) := mem_insert_of_mem (mem_singleton_self y)
        simp only at h
        rwa [h] at h0
      rcases mem_insert.mp this with h1 | h1
      · exact absurd h1.symm (mem_neighborSet _ _ _ |>.mp hy).1
      · exact mem_singleton.mp h1
    rw [← hinj.ncard_image, himg, Set.ncard_coe_finset]
    exact hF.two v (mem_univ v)
  have hcyc : H.IsCycles := fun v _ => hnb v
  have hreach : ∀ x y, H.Reachable x y := by
    intro x y
    have hl := hF.conn x (mem_univ x) y (mem_univ y)
    induction hl with
    | refl => exact Reachable.refl _
    | @tail b c _ hst ih =>
      refine ih.trans ?_
      obtain ⟨e, he, hb, hc⟩ := hst
      by_cases hbc : b = c
      · rw [hbc]
      · have : e = {b, c} := eq_pair_of_mem (hF.two_sets e he) hb hc hbc
        exact Adj.reachable ⟨hbc, this ▸ he⟩
  set a : Fin n → Bool := fun _ => false
  have hne : (H.neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hnb a]; norm_num)
  obtain ⟨p, hp, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk a) (ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl) hne
  have hsupp : ∀ v, v ∈ p.support := by
    intro v
    rw [← Walk.mem_verts_toSubgraph, hpv, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact hreach v a
  have hedge : ∀ x y, H.Adj x y → s(x, y) ∈ p.edges := by
    intro x y hxy
    have hsub : p.toSubgraph.neighborSet x ⊆ H.neighborSet x := p.toSubgraph.neighborSet_subset x
    have heq : p.toSubgraph.neighborSet x = H.neighborSet x :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [hnb x, hp.ncard_neighborSet_toSubgraph_eq_two (hsupp x)]) (Set.toFinite _)
    have : y ∈ p.toSubgraph.neighborSet x := by rw [heq]; exact hxy
    exact Walk.adj_toSubgraph_iff_mem_edges.mp this
  refine ⟨a, p.mapLe hHle, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hp.mapLe hHle, fun v => ?_⟩
    rw [Walk.support_mapLe_eq_support]; exact hsupp v
  · intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      have hxy : M.Adj x y := hz
      have hmem : ({x, y} : Finset _) ∈ F := hF.sub ((hmemMf _).mpr ⟨x, y, hxy, rfl⟩)
      show s(x, y) ∈ (p.mapLe hHle).edges
      rw [Walk.edges_mapLe_eq_edges]
      exact hedge x y ⟨(M.adj_sub hxy).ne, hmem⟩

end LeanAportes.QuadraticMatchings
