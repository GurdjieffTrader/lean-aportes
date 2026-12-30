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

public import LeanAportes.AcyclicIndex.Reverse

@[expose] public section

/-! The records are short, and the number of uncoloured edges grows at most as the records allow. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A record has even length at least `4`, at most the number of vertices, with entries below the
maximum degree. -/
theorem record_ok {K R : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) (hK : 0 < K)
    (hR : R + 2 * (G.maxDegree - 1) ≤ K) (f : Fin R) {l : List ℕ} (h : (step G Φ f).2 = some l) :
    Even l.length ∧ 4 ≤ l.length ∧ l.length ≤ Fintype.card V ∧ ∀ i ∈ l, i < G.maxDegree := by
  classical
  rcases hp : pick (unc G Φ) with _ | e
  · rw [step_none hp] at h; exact absurd h (by simp)
  obtain ⟨huv, hev, hn, c, hc, hcol, -⟩ := step_setup hΦ hK hR hp f
  rw [step_some hp, stepAt] at h
  by_cases hq : ∃ q : G.Walk (ends e).2 (ends e).1, Conflict G (coloured Φ e f) (ends e).1 (ends e).2 q
  · rw [dif_pos hq] at h
    have hqc := hq.choose_spec
    obtain ⟨q, hqd⟩ : ∃ q, hq.choose = q := ⟨_, rfl⟩
    rw [hqd] at hqc h
    rw [hcol] at hqc
    have F := conflict_facts hΦ huv (by rw [hev]; exact hn) hc _ hqc
    simp only [Option.some.injEq] at h
    subst h
    have h5 := F.five_le
    have hcard : q.support.length ≤ Fintype.card V := hqc.1.support_nodup.length_le_card
    rw [Walk.length_support] at hcard
    rw [length_record]
    refine ⟨?_, by omega, by omega, encL_lt G _ _ (chain_tail q (by omega))⟩
    obtain ⟨k, hk⟩ := F.odd
    exact ⟨k, by omega⟩
  · rw [dif_neg hq] at h; exact absurd h (by simp)

/-- The number of uncoloured edges grows at most by the length of the record, less one. -/
theorem card_step {K R : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) (hK : 0 < K)
    (hR : R + 2 * (G.maxDegree - 1) ≤ K) (f : Fin R) :
    rlen (step G Φ f).2 + (unc G Φ).card ≤ (unc G (step G Φ f).1).card + 1 := by
  classical
  rw [unc_step hΦ hK hR f]
  rcases hp : pick (unc G Φ) with _ | e
  · rw [step_none hp]; simp [nextX, hp, rlen]
  obtain ⟨huv, hev, hn, c, hc, hcol, -⟩ := step_setup hΦ hK hR hp f
  have hemem := pick_mem hp
  rw [step_some hp, stepAt]
  by_cases hq : ∃ q : G.Walk (ends e).2 (ends e).1, Conflict G (coloured Φ e f) (ends e).1 (ends e).2 q
  · rw [dif_pos hq]
    have hqc := hq.choose_spec
    obtain ⟨q, hqd⟩ : ∃ q, hq.choose = q := ⟨_, rfl⟩
    rw [hqd] at hqc ⊢
    rw [hcol] at hqc
    have F := conflict_facts hΦ huv (by rw [hev]; exact hn) hc _ hqc
    have h5 := F.five_le
    simp only [nextX, hp, rlen]
    rw [decode_record q (by omega), length_record]
    set S := (q.edges.drop 2).toFinset
    have hdis : Disjoint (unc G Φ) S := by
      rw [Finset.disjoint_left]
      intro x hx hxS
      have hxq : x ∈ q.edges := List.mem_of_mem_drop (List.mem_toFinset.1 hxS)
      have h1 := F.agree x hxq
      obtain ⟨-, -, a, b, hab⟩ := hqc
      have h2 := hab x (List.mem_cons_of_mem _ hxq)
      rw [unc, Finset.mem_filter] at hx
      rw [h1, hx.2] at h2
      simp at h2
    have hS : S.card = q.length - 2 := by
      rw [List.toFinset_card_of_nodup (hqc.1.isTrail.edges_nodup.sublist (List.drop_sublist _ _))]
      simp
    have hsub : unc G Φ ∪ S ⊆ unc G Φ ∪ (e :: q.edges.drop 2).toFinset := by
      intro x hx
      rw [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · right; rw [List.mem_toFinset] at hx ⊢; exact List.mem_cons_of_mem _ hx
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hS] at this
    omega
  · rw [dif_neg hq]
    simp only [nextX, hp, rlen]
    have := Finset.card_erase_of_mem hemem
    have hpos := Finset.card_pos.2 ⟨e, hemem⟩
    omega

/-- When no edge is uncoloured the step does nothing. -/
theorem step_idle {K R : ℕ} {Φ : PCol K V} (h : unc G Φ = ∅) (f : Fin R) : step G Φ f = (Φ, none) :=
  step_none (pick_eq_none.2 h) f

end AcyclicIndex
