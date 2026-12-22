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

public import Mathlib
public import LeanAportes.BigCliques.Boundary
public import LeanAportes.BigCliques.Brooks
public import LeanAportes.BigCliques.DegreeThirteen

@[expose] public section

/-! The statement `borodin_kostochka_conjecture.variants.big_cliques` is copied verbatim from
google-deepmind/formal-conjectures (commit e67fd72ee), FormalConjectures/Other/BorodinKostochkaConjecture.lean,
without the `@[category]` attribute.

* [CR15] D. W. Cranston and L. Rabern, *Graphs with $\chi = \Delta$ have big cliques*, SIAM J. Discrete
  Math. 29 (2015), pp. 1792--1814. [arXiv:1305.3526](https://arxiv.org/abs/1305.3526) -/

open Finset SimpleGraph

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An independent set is contained in a maximal one. -/
lemma exists_maximal_indep (G : SimpleGraph V) {I₀ : Finset V}
    (h : ∀ a ∈ I₀, ∀ b ∈ I₀, ¬ G.Adj a b) : ∃ I : Finset V, I₀ ⊆ I ∧
      (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ ∀ v, v ∉ I → ∃ w ∈ I, G.Adj v w := by
  classical
  obtain ⟨I, hI, hmax⟩ := exists_max_image
    ((univ : Finset (Finset V)).filter fun I => I₀ ⊆ I ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    (fun I => #I) ⟨I₀, by simpa using h⟩
  simp only [mem_filter, mem_univ, true_and] at hI hmax
  refine ⟨I, hI.1, hI.2, fun v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  have := hmax (insert v I) ⟨hI.1.trans (subset_insert _ _), fun a ha b hb => ?_⟩
  · rw [card_insert_of_notMem hv] at this; omega
  · rcases mem_insert.1 ha with h1 | h1 <;> rcases mem_insert.1 hb with h2 | h2
    · rw [h1, h2]; exact fun h => h.ne rfl
    · rw [h1]; exact hcon b h2
    · rw [h2]; exact fun hab => hcon a h1 hab.symm
    · exact hI.2 a h1 b h2

/-- The subgraph of the edges with both ends outside `I`. -/
def del (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ I ∧ b ∉ I
  symm := ⟨fun _ _ hab => ⟨hab.1.symm, hab.2.2, hab.2.1⟩⟩
  loopless := ⟨fun _ ha => ha.1.ne rfl⟩

/-- An independent set that meets every maximum clique, in a vertex-critical graph. -/
lemma exists_hitting_crit {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hD : 13 ≤ D)
    (hd : ∀ v, G.degree v ≤ D + 1) (hω : G.cliqueNum = D - 3)
    (hcrit : ∀ v w, G.Adj v w →
      ∃ f : V → Fin D, ∀ a b, a ≠ v → b ≠ v → G.Adj a b → f a ≠ f b)
    (hncol : ¬ ∃ f : V → Fin D, ∀ a b, G.Adj a b → f a ≠ f b) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∀ K : Finset V, G.IsNClique G.cliqueNum K → (I ∩ K).Nonempty := by
  have hmax := G.maxDegree_le_of_forall_degree_le (D + 1) hd
  by_cases hs : 2 * (G.maxDegree + 1) < 3 * G.cliqueNum
  · exact King.exists_hitting hs.le
      (fun _ _ _ h₁ h₂ h₃ => King.inter_nonempty_trans_of_two_mul_lt hs h₁ h₂ h₃)
      (fun hℱ hcl hi =>
        (King.inf_nonempty_and_card_biUnion_le_of_pairwise_inter hs hℱ hcl hi).1)
  · obtain rfl : D = 13 := by omega
    have hω' : G.cliqueNum = 10 := by omega
    have hcl : ∀ K : Finset V, ¬ G.IsNClique 11 K := fun K hK => by
      have := hK.isClique.card_le_cliqueNum
      rw [hK.card_eq, hω'] at this; omega
    refine King.exists_hitting (by omega) (fun K₁ K₂ K₃ h₁ h₂ h₃ h12 h23 => ?_)
      (fun hℱ hc hi => limit_inf hω' hd hℱ hc hi)
    rw [hω'] at h₁ h₂ h₃
    obtain ⟨v, hv⟩ := limit_triple hd hcl hcrit hncol h₁ h₂ h₃ h12 h23
    exact ⟨v, mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hv).1).1,
      (mem_inter.1 (mem_inter.1 hv).2).2⟩⟩

/-- A graph with all degrees at most `D`, where `13 ≤ D`, and no colouring with `D - 1` colours has a
clique of `D - 3` vertices. By induction on `D`: removing a maximal independent set that meets every
clique of `D - 4` vertices lowers `D` by one. -/
theorem big_clique (D : ℕ) (hD : 13 ≤ D) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ D) → ¬ G.Colorable (D - 1) →
    ∃ K : Finset V, #K = D - 3 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := by
  classical
  induction D, hD using Nat.le_induction with
  | base => exact fun G _ hd hG => base (fun H h1 h2 => brooks3 H h1 h2) hG hd
  | succ D hD ih =>
    intro G _ hd hG
    rw [Nat.add_sub_cancel] at hG
    -- a minimal set of vertices with no colouring with `D` colours
    let P : Finset V → Prop := fun S => ∃ f : V → Fin D, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b
    have hall : ¬ P univ := by
      rintro ⟨f, hf⟩
      exact hG ⟨SimpleGraph.Coloring.mk f
        (fun {a b} hab => hf a (mem_univ _) b (mem_univ _) hab)⟩
    obtain ⟨S, hS, hmin⟩ := exists_min_image ((univ : Finset (Finset V)).filter fun S => ¬ P S)
      (fun S => #S) ⟨univ, by simpa using hall⟩
    simp only [mem_filter, mem_univ, true_and] at hS hmin
    let H : SimpleGraph V := del G (univ \ S)
    have hHadj : ∀ a b, H.Adj a b ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := fun a b => by
      simp [H, del]
    have hHG : H ≤ G := fun a b hab => ((hHadj a b).1 hab).1
    have hncol : ¬ ∃ f : V → Fin D, ∀ a b, H.Adj a b → f a ≠ f b := by
      rintro ⟨f, hf⟩
      exact hS ⟨f, fun a ha b hb hab => hf a b ((hHadj a b).2 ⟨hab, ha, hb⟩)⟩
    have hcrit : ∀ v w, H.Adj v w →
        ∃ f : V → Fin D, ∀ a b, a ≠ v → b ≠ v → H.Adj a b → f a ≠ f b := by
      intro v w hvw
      have hv := ((hHadj v w).1 hvw).2.1
      have hSv : P (S.erase v) := by
        by_contra hcon
        have := hmin _ hcon
        have := card_erase_lt_of_mem hv
        omega
      obtain ⟨f, hf⟩ := hSv
      refine ⟨f, fun a b ha hb hab => ?_⟩
      obtain ⟨h1, h2, h3⟩ := (hHadj a b).1 hab
      exact hf a (mem_erase.2 ⟨ha, h2⟩) b (mem_erase.2 ⟨hb, h3⟩) h1
    have hHd : ∀ v, H.degree v ≤ D + 1 := fun v =>
      (SimpleGraph.degree_le_of_le hHG).trans (hd v)
    by_contra hK
    have hKH : ∀ K : Finset V, #K = D - 2 → ¬ H.IsClique (K : Set V) := fun K h1 h2 =>
      hK ⟨K, by omega, fun a ha b hb hab => hHG (h2 ha hb hab)⟩
    have hcn : H.cliqueNum ≤ D - 3 := by
      by_contra hcon
      obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
      obtain ⟨K, hKs, hK4⟩ := exists_subset_card_eq (s := s) (n := D - 2)
        (by rw [hs.card_eq]; omega)
      exact hKH K hK4 (hs.isClique.subset (coe_subset.2 hKs))
    -- an independent set that meets every clique of `D - 3` vertices
    obtain ⟨I₀, hI₀, hhit⟩ : ∃ I₀ : Finset V, (∀ a ∈ I₀, ∀ b ∈ I₀, ¬ H.Adj a b) ∧
        ∀ K : Finset V, H.IsNClique (D - 3) K → (I₀ ∩ K).Nonempty := by
      by_cases hω : H.cliqueNum = D - 3
      · obtain ⟨I, h1, h2⟩ := exists_hitting_crit hD hHd hω hcrit hncol
        refine ⟨I, fun a ha b hb hab => h1 (mem_coe.2 ha) (mem_coe.2 hb) hab.ne hab, ?_⟩
        rw [← hω]; exact h2
      · refine ⟨∅, by simp, fun K hK' => ?_⟩
        have := hK'.isClique.card_le_cliqueNum
        rw [hK'.card_eq] at this
        omega
    obtain ⟨I, hI1, hI2, hI3⟩ := exists_maximal_indep H hI₀
    have hdH : ∀ v, (del H I).degree v ≤ D := by
      intro v
      by_cases hv : v ∈ I
      · have : (del H I).neighborFinset v = ∅ := eq_empty_iff_forall_notMem.2 fun b hb =>
          ((mem_neighborFinset _ _ _).1 hb).2.1 hv
        rw [← card_neighborFinset_eq_degree, this]; simp
      · obtain ⟨w, hw, hvw⟩ := hI3 v hv
        have hsub : (del H I).neighborFinset v ⊆ (H.neighborFinset v).erase w := by
          intro b hb
          rw [mem_neighborFinset] at hb
          exact mem_erase.2 ⟨fun e => hb.2.2 (e ▸ hw), (mem_neighborFinset _ _ _).2 hb.1⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hvw), card_neighborFinset_eq_degree,
          card_neighborFinset_eq_degree] at h1
        have := hHd v
        omega
    have hcolH : ¬ (del H I).Colorable (D - 1) := by
      rintro ⟨f⟩
      apply hncol
      have hDs : D - 1 + 1 = D := by omega
      refine ⟨fun v => Fin.cast hDs (if v ∈ I then Fin.last _ else (f v).castSucc),
        fun a b hab he => ?_⟩
      have he' := Fin.cast_injective hDs he
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
      · exact hI2 a ha b hb hab
      · simp only [ha, hb, ite_true, ite_false] at he'
        exact (Fin.castSucc_lt_last (f b)).ne he'.symm
      · simp only [ha, hb, ite_true, ite_false] at he'
        exact (Fin.castSucc_lt_last (f a)).ne he'
      · simp only [ha, hb, ite_false] at he'
        exact f.valid (⟨hab, ha, hb⟩ : (del H I).Adj a b) (Fin.castSucc_injective _ he')
    obtain ⟨K, hK1, hK2⟩ := ih (del H I) hdH hcolH
    have hKcl : H.IsNClique (D - 3) K :=
      ⟨fun a ha b hb hab => (hK2 a (mem_coe.1 ha) b (mem_coe.1 hb) hab).1, hK1⟩
    obtain ⟨v, hv⟩ := hhit K hKcl
    obtain ⟨hvI, hvK⟩ := mem_inter.1 hv
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < #K) v
    exact (hK2 v hvK w hw hwv.symm).2.1 (hI1 hvI)

end BigCliques

open SimpleGraph

namespace BorodinKostochkaConjecture

/-- If $\Delta(G) \ge 13$ and $\omega(G) \le \Delta(G) - 4$, then $\chi(G) \le \Delta(G) - 1$
[CR15]. -/
theorem borodin_kostochka_conjecture.variants.big_cliques :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      13 ≤ G.maxDegree → G.cliqueNum + 4 ≤ G.maxDegree →
      G.chromaticNumber ≤ (G.maxDegree - 1 : ℕ) := by
  intro V _ G _ h13 hω
  classical
  by_contra hcon
  have hG : ¬ G.Colorable (G.maxDegree - 1) := fun h => hcon h.chromaticNumber_le
  obtain ⟨K, hK1, hK2⟩ := BigCliques.big_clique G.maxDegree h13 G
    (fun v => G.degree_le_maxDegree v) hG
  have hcl : G.IsClique (K : Set V) := fun a ha b hb hab =>
    hK2 a (mem_coe.1 ha) b (mem_coe.1 hb) hab
  have := hcl.card_le_cliqueNum
  omega

end BorodinKostochkaConjecture

end
