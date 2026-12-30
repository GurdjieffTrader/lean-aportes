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

public import LeanAportes.AcyclicIndex.StepFacts

@[expose] public section

/-! The record of a step determines the new set of uncoloured edges, its length accounts for the
edges uncoloured, and the record and the new colouring determine the old colouring and the input. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma support_split {u v : V} (q : G.Walk v u) (hq : q.length ≠ 0) :
    q.support = v :: q.support.tail.dropLast ++ [u] := by
  have h1 : q.support = v :: q.support.tail := by cases q <;> rfl
  have hne : q.support.tail ≠ [] := by
    cases q with
    | nil => simp at hq
    | cons h p => simp
  have hlast : q.support.tail.getLast hne = u := by
    rw [List.getLast_tail]; exact q.getLast_support
  conv_lhs => rw [h1, ← List.dropLast_append_getLast hne, hlast]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma chain_tail {u v : V} (q : G.Walk v u) (hq : q.length ≠ 0) :
    List.IsChain G.Adj (v :: q.support.tail.dropLast) := by
  have h := q.isChain_adj_support
  rw [support_split q hq] at h
  exact h.left_of_append

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma nodup_tail {u v : V} (q : G.Walk v u) (hp : q.IsPath) (hq : q.length ≠ 0) :
    (v :: q.support.tail.dropLast).Nodup := by
  have h := hp.support_nodup
  rw [support_split q hq] at h
  exact h.sublist (List.sublist_append_left _ _)

lemma decode_record {u v : V} (q : G.Walk v u) (hq : q.length ≠ 0) :
    edgesOf (v :: decL G v (encL G v q.support.tail.dropLast) ++ [u]) = q.edges := by
  rw [decL_encL G v _ (chain_tail q hq), edges_eq_edgesOf G q, ← support_split q hq]

lemma length_record {u v : V} (q : G.Walk v u) :
    (encL G v q.support.tail.dropLast).length = q.length - 1 := by
  rw [length_encL]; simp [Walk.length_support]

/-- The record determines the new set of uncoloured edges. -/
theorem unc_step {K R : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) (hK : 0 < K)
    (hR : R + 2 * (G.maxDegree - 1) ≤ K) (f : Fin R) :
    unc G (step G Φ f).1 = nextX G (unc G Φ) (step G Φ f).2 := by
  classical
  rcases hp : pick (unc G Φ) with _ | e
  · rw [step_none hp]; simp [nextX, hp]
  obtain ⟨huv, hev, hne, c, hc, hcol, -⟩ := step_setup hΦ hK hR hp f
  have hemem := pick_mem hp
  rw [step_some hp, stepAt]
  by_cases hq : ∃ q : G.Walk (ends e).2 (ends e).1, Conflict G (coloured Φ e f) (ends e).1 (ends e).2 q
  · rw [dif_pos hq]
    have hqc := hq.choose_spec
    obtain ⟨q, hqdef⟩ : ∃ q, hq.choose = q := ⟨_, rfl⟩
    rw [hqdef] at hqc ⊢
    rw [hcol] at hqc
    have F := conflict_facts hΦ huv (by rw [hev]; exact hne) hc _ hqc
    have hlen0 : q.length ≠ 0 := by have := F.five_le; omega
    simp only [nextX, hp]
    rw [decode_record _ hlen0]
    refine Finset.ext fun e' => ?_
    rw [Finset.mem_union, unc, unc, Finset.mem_filter, Finset.mem_filter, List.mem_toFinset,
      SimpleGraph.mem_edgeFinset]
    simp only [uncolour]
    constructor
    · rintro ⟨hE, h⟩
      split_ifs at h with hin
      · exact Or.inr hin
      · have hne' : e' ≠ s((ends e).1, (ends e).2) := by
          rw [hev]; intro h'; subst h'; exact hin List.mem_cons_self
        rw [hcol, Function.update_of_ne hne'] at h
        exact Or.inl ⟨hE, h⟩
    · rintro (⟨hE, h⟩ | hin)
      · refine ⟨hE, ?_⟩
        split_ifs with hin
        · rfl
        · have hne' : e' ≠ s((ends e).1, (ends e).2) := by
            rw [hev]; intro h'; subst h'; exact hin List.mem_cons_self
          rw [hcol, Function.update_of_ne hne']; exact h
      · refine ⟨?_, by simp [hin]⟩
        rcases List.mem_cons.1 hin with rfl | hin
        · exact (by simpa [unc] using hemem : _ ∧ _).1
        · exact q.edges_subset_edgeSet (List.mem_of_mem_drop hin)
  · rw [dif_neg hq]
    simp only [nextX, hp]
    refine Finset.ext fun e' => ?_
    rw [Finset.mem_erase, unc, unc, Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    by_cases h' : e' = e
    · subst h'
      have hce : coloured Φ e' f e' = some c := by rw [hcol, hev, Function.update_self]
      simp [hce]
    · have hne' : e' ≠ s((ends e).1, (ends e).2) := by rw [hev]; exact h'
      simp [hcol, Function.update_of_ne hne', h']

end AcyclicIndex
