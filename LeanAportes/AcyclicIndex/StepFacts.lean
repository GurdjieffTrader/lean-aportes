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

public import LeanAportes.AcyclicIndex.Step

@[expose] public section

/-! Facts about one step: it keeps the invariant, the record determines the new set of uncoloured
edges, and the record is short. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
lemma good_mono {K : ℕ} {Φ Ψ : PCol K V} (hΦ : Good G Φ) (h : ∀ e, Ψ e = none ∨ Ψ e = Φ e) :
    Good G Ψ := by
  obtain ⟨hon, hpr, hac⟩ := hΦ
  have key : ∀ e γ, Ψ e = some γ → Φ e = some γ := by
    intro e γ h1
    rcases h e with h' | h'
    · rw [h'] at h1; exact absurd h1 (by simp)
    · rwa [← h']
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases h e with h' | h'
    · exact absurd h' he
    · exact hon e (h' ▸ he)
  · intro x y z γ hyz h1 h2
    exact hpr x y z γ hyz (key _ _ h1) (key _ _ h2)
  · intro a b
    apply (hac a b).anti
    intro x y hxy
    refine ⟨hxy.1, ?_⟩
    rcases hxy.2 with h2 | h2
    · exact Or.inl (key _ _ h2)
    · exact Or.inr (key _ _ h2)

omit [DecidableRel G.Adj] in
/-- Without a conflict, the new colouring has no bichromatic cycle. -/
lemma acyclic_update {K : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) {u v : V} {c : Fin K}
    (hno : ¬ ∃ q : G.Walk v u, Conflict G (Function.update Φ s(u, v) (some c)) u v q)
    (a b : Fin K) : (biGraph G (Function.update Φ s(u, v) (some c)) a b).IsAcyclic := by
  classical
  set Φ' := Function.update Φ s(u, v) (some c)
  set H := biGraph G Φ' a b
  intro w p hp
  by_cases hin : s(u, v) ∈ p.edges
  · obtain ⟨hadj, hreach⟩ :=
      (adj_and_reachable_delete_edges_iff_exists_cycle (G := H)).2 ⟨w, p, hp, hin⟩
    obtain ⟨q0, hq0⟩ := (reachable_deleteEdges_iff_exists_walk).1 hreach.symm
    have hq1 : q0.bypass.IsPath := q0.bypass_isPath
    apply hno ⟨q0.bypass.mapLe (biGraph_le G Φ' a b), hq1.mapLe _, ?_, a, b, ?_⟩
    · rw [Walk.edges_mapLe_eq_edges]
      exact fun h => hq0 (q0.edges_bypass_subset h)
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hadj.2
      · rw [Walk.edges_mapLe_eq_edges] at he
        exact (mem_biGraph_edgeSet G).1 (q0.bypass.edges_subset_edgeSet he) |>.2
  · have hsub : ∀ e ∈ p.edges, e ∈ (biGraph G Φ a b).edgeSet := by
      intro e he
      have h1 := (mem_biGraph_edgeSet G).1 (p.edges_subset_edgeSet he)
      have hne : e ≠ s(u, v) := by rintro rfl; exact hin he
      rw [mem_biGraph_edgeSet]
      simpa [Φ', Function.update_of_ne hne] using h1
    exact hΦ.2.2 a b (p.transfer _ hsub) (hp.transfer hsub)

/-- What is known when the step picks the edge `e`. -/
lemma step_setup {K R : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) (hK : 0 < K)
    (hR : R + 2 * (G.maxDegree - 1) ≤ K) {e : Sym2 V} (h : pick (unc G Φ) = some e) (f : Fin R) :
    G.Adj (ends e).1 (ends e).2 ∧ s((ends e).1, (ends e).2) = e ∧ Φ e = none ∧
      ∃ c ∈ allowed Φ (ends e).1 (ends e).2,
        coloured Φ e f = Function.update Φ s((ends e).1, (ends e).2) (some c) ∧
        pickCol (allowed Φ (ends e).1 (ends e).2) f = some c := by
  have hmem := pick_mem h
  simp only [unc, mem_filter, mem_edgeFinset] at hmem
  have hev := mk_ends e
  have huv : G.Adj (ends e).1 (ends e).2 := by rw [← mem_edgeSet, hev]; exact hmem.1
  have hnone : Φ s((ends e).1, (ends e).2) = none := by rw [hev]; exact hmem.2
  obtain ⟨c, hc, hpc⟩ := pickCol_spec (allowed Φ (ends e).1 (ends e).2) f
    (le_trans (by omega) (card_allowed G hK Φ hΦ.1 hΦ.2.1 _ _ huv hnone))
  exact ⟨huv, hev, hmem.2, c, hc, by rw [coloured, hpc, hev], hpc⟩

lemma step_none {K R : ℕ} {Φ : PCol K V} (h : pick (unc G Φ) = none) (f : Fin R) :
    step G Φ f = (Φ, none) := by
  unfold step; rw [h]

lemma step_some {K R : ℕ} {Φ : PCol K V} {e : Sym2 V} (h : pick (unc G Φ) = some e) (f : Fin R) :
    step G Φ f = stepAt G Φ e f := by
  unfold step; rw [h]

/-- A step keeps the invariant. -/
theorem good_step {K R : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) (hK : 0 < K)
    (hR : R + 2 * (G.maxDegree - 1) ≤ K) (f : Fin R) : Good G (step G Φ f).1 := by
  classical
  rcases hp : pick (unc G Φ) with _ | e
  · rw [step_none hp]; exact hΦ
  obtain ⟨huv, hev, hne, c, hc, hcol, -⟩ := step_setup hΦ hK hR hp f
  rw [step_some hp, stepAt]
  by_cases hq : ∃ q : G.Walk (ends e).2 (ends e).1, Conflict G (coloured Φ e f) (ends e).1 (ends e).2 q
  · rw [dif_pos hq]
    apply good_mono hΦ
    intro e'
    simp only [uncolour]
    split_ifs with hin
    · left; rfl
    · right
      have : e' ≠ s((ends e).1, (ends e).2) := by
        rw [hev]; intro h; subst h; exact hin List.mem_cons_self
      rw [hcol, Function.update_of_ne this]
  · rw [dif_neg hq]
    rw [hcol] at hq ⊢
    refine ⟨?_, proper_update hΦ.2.1 (by simpa [allowed] using hc), ?_⟩
    · intro e' he'
      simp only at he'
      by_cases h' : e' = s((ends e).1, (ends e).2)
      · rw [h', mem_edgeSet]; exact huv
      · rw [Function.update_of_ne h'] at he'; exact hΦ.1 e' he'
    · exact acyclic_update hΦ hq

end AcyclicIndex
