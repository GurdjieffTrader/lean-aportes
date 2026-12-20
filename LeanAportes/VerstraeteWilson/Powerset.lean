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

/-! # Sums over the subsets of a disjoint union -/

namespace LeanAportes.VerstraeteWilson

open Finset

variable {α ι β : Type*} [DecidableEq α] [DecidableEq ι]

theorem sum_powerset_union [AddCommMonoid β] {A B : Finset α} (h : Disjoint A B)
    (F : Finset α → β) :
    ∑ I ∈ (A ∪ B).powerset, F I = ∑ J ∈ A.powerset, ∑ K ∈ B.powerset, F (J ∪ K) := by
  rw [← Finset.sum_product' (f := fun J K => F (J ∪ K))]
  refine Finset.sum_nbij' (fun I => (I ∩ A, I ∩ B)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    simp only [mem_powerset]
    exact union_subset_union hp.1 hp.2
  · intro I hI
    simp only [mem_powerset] at hI
    simp only
    rw [← inter_union_distrib_left, inter_eq_left.mpr hI]
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    obtain ⟨hJ, hK⟩ := hp
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxA⟩
        · exact hx
        · exact absurd (hK hx) (disjoint_left.mp h hxA)
      · intro hx; exact ⟨Or.inl hx, hJ hx⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (disjoint_left.mp h (hJ hx))
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hK hx⟩
  · intro I hI
    simp only [mem_powerset] at hI
    simp only
    rw [← inter_union_distrib_left, inter_eq_left.mpr hI]

/-- A sum over the subsets of a disjoint union of products of local factors factorizes. -/
theorem sum_powerset_biUnion_prod [CommSemiring β] (E : Finset ι) (A : ι → Finset α)
    (hA : (E : Set ι).PairwiseDisjoint A) (F : ι → Finset α → β) :
    ∑ T ∈ (E.biUnion A).powerset, ∏ e ∈ E, F e (T ∩ A e) =
      ∏ e ∈ E, ∑ S ∈ (A e).powerset, F e S := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert a E ha ih =>
    have hA' : (E : Set ι).PairwiseDisjoint A :=
      hA.subset (by simp [Set.subset_insert])
    have hdis : Disjoint (A a) (E.biUnion A) := by
      rw [disjoint_biUnion_right]
      intro e he
      exact hA (by simp) (by simp [he]) (by rintro rfl; exact ha he)
    rw [biUnion_insert, sum_powerset_union hdis, prod_insert ha, ← ih hA', sum_mul_sum]
    refine sum_congr rfl fun J hJ => sum_congr rfl fun K hK => ?_
    rw [mem_powerset] at hJ hK
    rw [prod_insert ha]
    congr 1
    · congr 1
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxa⟩
        · exact hx
        · exact absurd (hK hx) (disjoint_left.mp hdis hxa)
      · intro hx; exact ⟨Or.inl hx, hJ hx⟩
    · refine prod_congr rfl fun e he => ?_
      congr 1
      have hde : Disjoint (A a) (A e) := hA (by simp) (by simp [he]) (by rintro rfl; exact ha he)
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxe⟩
        · exact absurd hxe (disjoint_left.mp hde (hJ hx))
        · exact ⟨hx, hxe⟩
      · rintro ⟨hx, hxe⟩; exact ⟨Or.inr hx, hxe⟩

/-- Same factorization with one extra additive local statistic. -/
theorem sum_powerset_biUnion_prod_mul_sum [CommSemiring β] (E : Finset ι) (A : ι → Finset α)
    (hA : (E : Set ι).PairwiseDisjoint A) (F G : ι → Finset α → β) :
    ∑ T ∈ (E.biUnion A).powerset, (∏ e ∈ E, F e (T ∩ A e)) * ∑ e ∈ E, G e (T ∩ A e) =
      ∑ e ∈ E, (∑ S ∈ (A e).powerset, F e S * G e S) *
        ∏ e' ∈ E.erase e, ∑ S ∈ (A e').powerset, F e' S := by
  classical
  have key : ∀ e ∈ E, ∀ T : Finset α,
      (∏ e' ∈ E, F e' (T ∩ A e')) * G e (T ∩ A e) =
        ∏ e' ∈ E, (if e' = e then F e' (T ∩ A e') * G e' (T ∩ A e') else F e' (T ∩ A e')) := by
    intro e he T
    rw [← mul_prod_erase E (fun e' => F e' (T ∩ A e')) he,
      ← mul_prod_erase E (fun e' => if e' = e then F e' (T ∩ A e') * G e' (T ∩ A e')
        else F e' (T ∩ A e')) he]
    simp only [eq_self_iff_true, ite_true]
    have : ∏ e' ∈ E.erase e,
        (if e' = e then F e' (T ∩ A e') * G e' (T ∩ A e') else F e' (T ∩ A e')) =
        ∏ e' ∈ E.erase e, F e' (T ∩ A e') :=
      prod_congr rfl fun e' he' => if_neg (ne_of_mem_erase he')
    rw [this]; ring
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_congr rfl fun T _ => key e he T]
  rw [sum_powerset_biUnion_prod E A hA
    (fun e' S => if e' = e then F e' S * G e' S else F e' S)]
  rw [← mul_prod_erase E (fun e' => ∑ S ∈ (A e').powerset,
    if e' = e then F e' S * G e' S else F e' S) he]
  simp only [eq_self_iff_true, ite_true]
  congr 1
  exact prod_congr rfl fun e' he' => by simp only [if_neg (ne_of_mem_erase he')]

end LeanAportes.VerstraeteWilson
