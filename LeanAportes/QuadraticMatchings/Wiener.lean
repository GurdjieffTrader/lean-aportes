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

public import LeanAportes.QuadraticMatchings.Comp

@[expose] public section

/-! Five coordinates whose fibers hold at most six points of a set of at most
`2 ⌊(n² + 4n)/16⌋` vertices of `Q_n`, `n ≥ 11`. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {n : ℕ}

lemma ind_le_mem {G : Finset (Fin n → Bool)} (hG : DownClosed G) {t : Finset (Fin n)}
    {y : Fin n → Bool} (hy : y ∈ G) (ht : ∀ j ∈ t, y j = true) : ind t ∈ G :=
  hG.mem_of_le hy (fun j hj => ht j (by simpa [ind] using hj))

lemma fib_le_six {G : Finset (Fin n → Bool)} (hG : DownClosed G) {D : Finset (Fin n)}
    (hD : #D = 5) (hind : ∀ t : Finset (Fin n), #t = 2 → t ⊆ D → ind t ∉ G) (x : Fin n → Bool) :
    #(fib G D x) ≤ 6 := by
  calc #(fib G D x) ≤ #(insert ∅ (D.image (fun i => ({i} : Finset (Fin n))))) := by
        apply card_le_card_of_injOn (fun y => D.filter (fun j => y j = true))
        · intro y hy
          obtain ⟨hyG, -⟩ := mem_filter.mp hy
          have hle : #(D.filter (fun j => y j = true)) ≤ 1 := by
            by_contra h2
            push Not at h2
            obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h2
            apply hind {i, j} (card_pair hij) _ (ind_le_mem hG hyG _)
            · intro a ha
              rcases mem_insert.mp ha with rfl | ha
              · exact (mem_filter.mp hi).1
              · rw [mem_singleton.mp ha]; exact (mem_filter.mp hj).1
            · intro a ha
              rcases mem_insert.mp ha with rfl | ha
              · exact (mem_filter.mp hi).2
              · rw [mem_singleton.mp ha]; exact (mem_filter.mp hj).2
          have hmem : D.filter (fun j => y j = true) ∈
              insert ∅ (D.image (fun i => ({i} : Finset (Fin n)))) := by
            rcases Nat.lt_or_ge #(D.filter (fun j => y j = true)) 1 with h0 | h1
            · have : D.filter (fun j => y j = true) = ∅ := card_eq_zero.mp (by omega)
              rw [this]; exact mem_insert_self _ _
            · obtain ⟨i, hi⟩ := card_eq_one.mp (by omega : #(D.filter (fun j => y j = true)) = 1)
              have hiD : i ∈ D := (mem_filter.mp (by rw [hi]; exact mem_singleton_self i)).1
              rw [hi]
              exact mem_insert_of_mem (mem_image_of_mem _ hiD)
          exact mem_coe.mpr hmem
        · intro y hy y' hy' h
          obtain ⟨-, hyx⟩ := mem_filter.mp hy
          obtain ⟨-, hy'x⟩ := mem_filter.mp hy'
          funext j
          by_cases hj : j ∈ D
          · have := congrArg (j ∈ ·) h
            simp only [mem_filter, hj, true_and] at this
            cases hyj : y j <;> cases hy'j : y' j <;> simp_all
          · rw [hyx j hj, hy'x j hj]
    _ ≤ #(D.image (fun i => ({i} : Finset (Fin n)))) + 1 := card_insert_le _ _
    _ ≤ #D + 1 := by gcongr; exact card_image_le
    _ = 6 := by rw [hD]

theorem wiener (hn : 11 ≤ n) (S : Finset (Fin n → Bool))
    (hS : #S ≤ 2 * ((n ^ 2 + 4 * n) / 16)) :
    ∃ D : Finset (Fin n), #D = 5 ∧ ∀ x, #(fib S D x) ≤ 6 := by
  obtain ⟨G, hGc, hGd, hGdc⟩ := exists_downClosed S
  suffices h : ∃ D : Finset (Fin n), #D = 5 ∧ ∀ t : Finset (Fin n), #t = 2 → t ⊆ D → ind t ∉ G by
    obtain ⟨D, hD, hind⟩ := h
    refine ⟨D, hD, fun x => ?_⟩
    obtain ⟨x', hx'⟩ := hGd D x
    exact hx'.trans (fib_le_six hGdc hD hind x')
  rcases G.eq_empty_or_nonempty with hG0 | ⟨g, hg⟩
  · obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 5)
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨D, hD, fun t _ _ => by rw [hG0]; exact notMem_empty _⟩
  set U := (univ : Finset (Fin n)).filter (fun i => ind {i} ∈ G) with hU
  set E := (univ.powersetCard 2 : Finset (Finset (Fin n))).filter (fun t => ind t ∈ G) with hE
  have hEp : ∀ e ∈ E, e ⊆ U ∧ #e = 2 := by
    intro e he
    obtain ⟨hp, heG⟩ := mem_filter.mp he
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, ind_le_mem hGdc heG (fun j hj => ?_)⟩,
      (mem_powersetCard.mp hp).2⟩
    rw [mem_singleton.mp hj]; simpa [ind] using hi
  have hcount : 1 + #U + #E ≤ #G := by
    set Fam := insert (∅ : Finset (Fin n)) (U.image (fun i => ({i} : Finset (Fin n))) ∪ E)
    have hsub : Fam.image ind ⊆ G := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      rcases mem_insert.mp ht with rfl | ht
      · exact hGdc.mem_of_le hg (fun j hj => by simp [ind] at hj)
      · rcases mem_union.mp ht with ht | ht
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht; exact (mem_filter.mp hi).2
        · exact (mem_filter.mp ht).2
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ ind_injective] at h1
    have hdisj : Disjoint (U.image (fun i => ({i} : Finset (Fin n)))) E := by
      rw [Finset.disjoint_left]
      intro t ht htE
      obtain ⟨i, -, rfl⟩ := mem_image.mp ht
      have := (hEp _ htE).2; simp at this
    have h0 : (∅ : Finset (Fin n)) ∉ U.image (fun i => ({i} : Finset (Fin n))) ∪ E := by
      intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨i, -, hi⟩ := mem_image.mp h; exact singleton_ne_empty i hi
      · have := (hEp _ h).2; simp at this
    rw [card_insert_of_notMem h0, card_union_of_disjoint hdisj,
      card_image_of_injective _ singleton_injective] at h1
    omega
  have hUn : #U ≤ n := by
    have := card_le_univ U; rwa [Fintype.card_fin] at this
  have hcU : #((univ : Finset (Fin n)) \ U) = n - #U := by
    rw [card_univ_sdiff, Fintype.card_fin]
  rcases Nat.lt_or_ge (#U + 4) n with hA | hB
  · obtain ⟨D, hDs, hD⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)) \ U) (n := 5)
      (by omega)
    refine ⟨D, hD, fun t ht htD htG => ?_⟩
    have htE : t ∈ E := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ht⟩, htG⟩
    obtain ⟨i, hi⟩ : t.Nonempty := card_pos.mp (by omega)
    exact (mem_sdiff.mp (hDs (htD hi))).2 ((hEp t htE).1 hi)
  · obtain ⟨I, hIU, hIk, hI⟩ := indep_greedy (5 - (n - #U)) U E hEp
      (Or.inr (numeric hn #U #E hUn hB (by omega)))
    have hdisj : Disjoint I ((univ : Finset (Fin n)) \ U) :=
      Finset.disjoint_of_subset_left hIU disjoint_sdiff
    obtain ⟨D, hDs, hD⟩ := exists_subset_card_eq (s := I ∪ ((univ : Finset (Fin n)) \ U)) (n := 5)
      (by rw [card_union_of_disjoint hdisj, hcU]; omega)
    refine ⟨D, hD, fun t ht htD htG => ?_⟩
    have htE : t ∈ E := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ht⟩, htG⟩
    apply hI t htE
    intro i hi
    rcases mem_union.mp (hDs (htD hi)) with h | h
    · exact h
    · exact absurd ((hEp t htE).1 hi) (mem_sdiff.mp h).2

end LeanAportes.QuadraticMatchings
