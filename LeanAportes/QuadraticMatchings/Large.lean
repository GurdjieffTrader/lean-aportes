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

public import LeanAportes.QuadraticMatchings.Wiener

@[expose] public section

/-! Theorem 3.2 of Dvořák and Fink for finite edge sets: a matching of `Q_n`, `n ≥ 2`, with at
most `(n² + 4n)/16` edges extends to a Hamilton cycle. -/

open Finset SimpleGraph

namespace LeanAportes.QuadraticMatchings

lemma balanced_verts {k : ℕ} (M : Finset (Finset (Fin k → Bool))) (hM : IsMatching M)
    (hMs : ∀ e ∈ M, ∃ x y, e = {x, y} ∧ (hypercube k).Adj x y) : Balanced (verts M) := by
  rw [Balanced, verts, sum_biUnion]
  · apply sum_eq_zero
    intro e he
    obtain ⟨x, y, rfl, hxy⟩ := hMs e he
    rw [id, sum_pair hxy.ne, sgn_of_adj hxy]; ring
  · intro e he f hf hef
    exact hM.2 e he f hf hef

/-- A permutation of the coordinates sending the last five onto `D`. -/
lemma exists_perm_last (m : ℕ) (D : Finset (Fin (m + 5))) (hD : #D = 5) :
    ∃ σ : Equiv.Perm (Fin (m + 5)), ∀ a : Fin 5, σ (Fin.natAdd m a) ∈ D := by
  have e : Fin 5 ≃ {x // x ∈ D} := (Fintype.equivFinOfCardEq (by simp [hD])).symm
  have e' : Fin m ≃ {x // ¬ x ∈ D} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hD]; omega)).symm
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr e' e).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ D)))), fun a => ?_⟩
  simp

theorem ext_large (m : ℕ) (hm : 6 ≤ m) (M : Finset (Finset (Fin (m + 5) → Bool)))
    (hM : IsMatching M) (hMs : ∀ e ∈ M, ∃ x y, e = {x, y} ∧ (hypercube (m + 5)).Adj x y)
    (hc : 16 * #M ≤ (m + 5) ^ 2 + 4 * (m + 5)) : Ext (hypercube (m + 5)) univ M := by
  have hS : #(verts M) ≤ 2 * (((m + 5) ^ 2 + 4 * (m + 5)) / 16) := by
    rw [card_verts hM]
    have : #M ≤ ((m + 5) ^ 2 + 4 * (m + 5)) / 16 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
      linarith)
    omega
  obtain ⟨D, hD, hfib⟩ := wiener (by omega) (verts M) hS
  obtain ⟨σ, hσ⟩ := exists_perm_last m D hD
  apply ext_of_perm σ
  have hinj : Function.Injective (fun x : Fin (m + 5) → Bool => x ∘ σ) := perm_injective σ
  apply ext_of_fibers
  · exact hM.map hinj
  · intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨x, y, rfl, hxy⟩ := hMs f hf
    exact ⟨x ∘ σ, y ∘ σ, by simp [image_insert], (adj_perm_iff σ x y).mpr hxy⟩
  · intro q
    rw [verts_map]
    rcases (((verts M).image (fun x => x ∘ σ)) ∩ sub q).eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
    · rw [h0]; simp
    have hcol : ∀ i, i ∉ D → ∃ k : Fin m, σ (Fin.castAdd 5 k) = i := by
      intro i hi
      refine Fin.addCases (motive := fun j => σ j = i → ∃ k : Fin m, σ (Fin.castAdd 5 k) = i)
        (fun k hk => ⟨k, hk⟩) (fun a ha => absurd (ha ▸ hσ a) hi) (σ.symm i) (by simp)
    calc #(((verts M).image (fun x => x ∘ σ)) ∩ sub q)
        ≤ #(fib (verts M) D (z0 ∘ σ.symm)) := by
          apply card_le_card_of_injOn (fun z => z ∘ σ.symm)
          · intro z hz
            obtain ⟨hzM, hzq⟩ := mem_inter.mp (mem_coe.mp hz)
            obtain ⟨y, hy, rfl⟩ := mem_image.mp hzM
            obtain ⟨hz0M, hz0q⟩ := mem_inter.mp hz0
            refine mem_coe.mpr (mem_filter.mpr ⟨by simpa [Function.comp_assoc] using hy, ?_⟩)
            intro i hi
            obtain ⟨k, rfl⟩ := hcol i hi
            have h1 := congrFun (mem_sub.mp hzq) k
            have h2 := congrFun (mem_sub.mp hz0q) k
            simp only [lft] at h1 h2
            simp only [Function.comp_apply, Equiv.symm_apply_apply]
            exact h1.trans h2.symm
          · intro z _ z' _ h
            funext i
            have := congrFun h (σ i)
            simpa using this
      _ ≤ 6 := hfib _

theorem ext_all (n : ℕ) (hn : 2 ≤ n) (M : Finset (Finset (Fin n → Bool))) (hM : IsMatching M)
    (hMs : ∀ e ∈ M, ∃ x y, e = {x, y} ∧ (hypercube n).Adj x y)
    (hc : 16 * #M ≤ n ^ 2 + 4 * n) : Ext (hypercube n) univ M := by
  rcases Nat.lt_or_ge n 11 with h11 | h11
  · rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 2 := by omega
      have : M = ∅ := card_eq_zero.mp (by omega)
      subst this
      exact CertOK.ext (l := [v2 false false, v2 false true, v2 true true, v2 true false])
        (by decide)
    · have hsq : n ^ 2 ≤ 10 * n := by nlinarith
      exact p45 n h3 M hM (balanced_verts M hM hMs) (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact ext_large m (by omega) M hM hMs hc

end LeanAportes.QuadraticMatchings
