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

public import LeanAportes.AcyclicIndex.Defs

@[expose] public section

/-! A conflict created by colouring the edge `uv`: the cycle closed by the path alternates between
the colour of `uv` and the colour of the first edge of the path, it has even length, and the
forbidden colours exclude length 4. So the path has odd length at least 5. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Among three values from a two-element set, if the first and the third both differ from the
second, they are equal. -/
lemma two_vals {α : Type*} {A B x y z : α} (hx : x = A ∨ x = B) (hy : y = A ∨ y = B)
    (hz : z = A ∨ z = B) (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

/-- Colouring `uv` with a colour that is not forbidden keeps the colouring proper. -/
lemma proper_update {K : ℕ} {Φ : PCol K V} (hpr : Proper Φ) {u v : V} {c : Fin K}
    (hcf : c ∉ forb Φ u v) : Proper (Function.update Φ s(u, v) (some c)) := by
  classical
  set Φ' := Function.update Φ s(u, v) (some c) with hΦ'
  have hΦ'uv : Φ' s(u, v) = some c := by simp [Φ']
  intro x y z γ hyz h1 h2
  by_cases e1 : s(x, y) = s(u, v)
  · by_cases e2 : s(x, z) = s(u, v)
    · rw [Sym2.eq_iff] at e1 e2
      rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;> simp_all
    · rw [e1, hΦ'uv] at h1
      simp only [Φ', Function.update_of_ne e2] at h2
      cases h1
      apply hcf
      simp only [forb, mem_filter, mem_univ, true_and]
      rw [Sym2.eq_iff] at e1
      rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨z, hyz.symm, h2⟩
      · exact Or.inr (Or.inl ⟨z, hyz.symm, h2⟩)
  · by_cases e2 : s(x, z) = s(u, v)
    · rw [e2, hΦ'uv] at h2
      simp only [Φ', Function.update_of_ne e1] at h1
      cases h2
      apply hcf
      simp only [forb, mem_filter, mem_univ, true_and]
      rw [Sym2.eq_iff] at e2
      rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨y, hyz, h1⟩
      · exact Or.inr (Or.inl ⟨y, hyz, h1⟩)
    · simp only [Φ', Function.update_of_ne e1, Function.update_of_ne e2] at h1 h2
      exact hpr x y z γ hyz h1 h2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_biGraph_edgeSet {K : ℕ} {Φ : PCol K V} {a b : Fin K} {e : Sym2 V} :
    e ∈ (biGraph G Φ a b).edgeSet ↔ e ∈ G.edgeSet ∧ (Φ e = some a ∨ Φ e = some b) := by
  induction e using Sym2.ind with
  | h x y => rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma biGraph_le {K : ℕ} (Φ : PCol K V) (a b : Fin K) : biGraph G Φ a b ≤ G := fun _ _ h => h.1

variable {G}

/-- The facts about a conflict used by the algorithm. -/
structure ConflictFacts {K : ℕ} (Φ Φ' : PCol K V) (u v : V) (c : Fin K) (q : G.Walk v u) : Prop where
  five_le : 5 ≤ q.length
  odd : Odd q.length
  alt : ∀ j (hj : j < q.edges.length),
    Φ' q.edges[j] = if Even j then Φ' (q.edges[0]'(by have := five_le; simp; omega))
      else Φ' (q.edges[1]'(by have := five_le; simp; omega))
  colour : Φ' (q.edges[1]'(by have := five_le; simp; omega)) = some c
  agree : ∀ e ∈ q.edges, Φ' e = Φ e

omit [DecidableRel G.Adj] in
lemma conflict_facts {K : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) {u v : V} (huv : G.Adj u v)
    (he : Φ s(u, v) = none) {c : Fin K} (hc : c ∈ allowed Φ u v) (q : G.Walk v u)
    (hq : Conflict G (Function.update Φ s(u, v) (some c)) u v q) :
    ConflictFacts Φ (Function.update Φ s(u, v) (some c)) u v c q := by
  classical
  set Φ' := Function.update Φ s(u, v) (some c) with hΦ'
  obtain ⟨hp, hnot, a, b, hab⟩ := hq
  obtain ⟨hon, hpr, -⟩ := hΦ
  have hcf : c ∉ forb Φ u v := by simpa [allowed] using hc
  set n := q.length with hn
  set g := q.getVert with hg
  have hlen : q.edges.length = n := q.length_edges
  have g0 : g 0 = v := q.getVert_zero
  have gn : g n = u := q.getVert_length
  have inj : ∀ i j, i ≤ n → j ≤ n → g i = g j → i = j := fun i j hi hj h =>
    hp.getVert_injOn (by simpa using hi) (by simpa using hj) h
  have hE : ∀ j (hj : j < q.edges.length), q.edges[j] = s(g j, g (j + 1)) :=
    fun j hj => Walk.getElem_edges hj
  have agree : ∀ e ∈ q.edges, Φ' e = Φ e := by
    intro e he'
    have : e ≠ s(u, v) := by rintro rfl; exact hnot he'
    simp [Φ', Function.update_of_ne this]
  have hΦ'uv : Φ' s(u, v) = some c := by simp [Φ']
  have colE : ∀ j (hj : j < q.edges.length), Φ' q.edges[j] = some a ∨ Φ' q.edges[j] = some b :=
    fun j hj => hab _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
  have coluv : Φ' s(u, v) = some a ∨ Φ' s(u, v) = some b := hab _ (List.mem_cons_self)
  have hpr' : Proper Φ' := proper_update hpr hcf
  -- two edges at a vertex with both colours defined have different colours
  have diff : ∀ x y z, y ≠ z → (Φ' s(x, y) = some a ∨ Φ' s(x, y) = some b) →
      Φ' s(x, y) ≠ Φ' s(x, z) := by
    intro x y z hyz h1 h2
    rcases h1 with h1 | h1 <;> exact hpr' x y z _ hyz h1 (h2 ▸ h1)
  have huv' : u ≠ v := huv.ne
  have n_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd (by rw [← g0, ← gn, h]) huv'.symm
    · exact h
  have n2 : 2 ≤ n := by
    by_contra h
    have h1 : n = 1 := by omega
    have : q.edges[0]'(by omega) = s(u, v) := by
      rw [hE 0 (by omega), g0, show (0 + 1 : ℕ) = n by omega, gn, Sym2.eq_swap]
    exact hnot (this ▸ List.getElem_mem _)
  -- consecutive edges of the path
  have dcons : ∀ j (hj : j + 1 < q.edges.length),
      Φ' (q.edges[j]'(by omega)) ≠ Φ' q.edges[j + 1] := by
    intro j hj
    rw [hE j (by omega), hE (j + 1) hj, Sym2.eq_swap]
    apply diff
    · intro h; have := inj j (j + 2) (by omega) (by omega) h; omega
    · have := colE j (by omega); rwa [hE j (by omega), Sym2.eq_swap] at this
  have dfirst : Φ' (q.edges[0]'(by omega)) ≠ Φ' s(u, v) := by
    rw [hE 0 (by omega), g0, @Sym2.eq_swap _ u v]
    apply diff
    · intro h; have := inj 1 n (by omega) le_rfl (h.trans gn.symm); omega
    · have := colE 0 (by omega); rwa [hE 0 (by omega), g0] at this
  have dlast : Φ' (q.edges[n - 1]'(by omega)) ≠ Φ' s(u, v) := by
    rw [hE (n - 1) (by omega), show n - 1 + 1 = n by omega, gn, Sym2.eq_swap]
    apply diff
    · intro h; have := inj (n - 1) 0 (by omega) (by omega) (h.trans g0.symm); omega
    · have := colE (n - 1) (by omega)
      rwa [hE (n - 1) (by omega), show n - 1 + 1 = n by omega, gn, Sym2.eq_swap] at this
  -- alternation
  have alt0 : ∀ j (hj : j < q.edges.length),
      Φ' q.edges[j] = if Even j then Φ' (q.edges[0]'(by omega)) else Φ' s(u, v) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      match j, ih, hj with
      | 0, _, _ => simp
      | 1, _, hj =>
        simp only [Nat.not_even_one, if_false]
        exact two_vals (colE 1 hj) (colE 0 (by omega)) coluv (dcons 0 hj).symm dfirst.symm
      | j + 2, ih, hj =>
        have key := two_vals (colE (j + 2) hj) (colE (j + 1) (by omega)) (colE j (by omega))
          (dcons (j + 1) hj).symm (dcons j (by omega))
        rw [key, ih j (by omega) (by omega)]
        simp [Nat.even_add]
  have h1uv : Φ' (q.edges[1]'(by omega)) = Φ' s(u, v) := by
    have := alt0 1 (by omega); simpa using this
  have hodd : Odd n := by
    by_contra h
    have hev : ¬ Even (n - 1) := by
      intro h'; apply h; rcases h' with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have := alt0 (n - 1) (by omega)
    rw [if_neg hev] at this
    exact dlast this
  have n5 : 5 ≤ n := by
    by_contra h5
    have n3 : n = 3 := by rcases hodd with ⟨k, hk⟩; omega
    -- the 4-cycle u, v, g 1, g 2
    have e0 := alt0 2 (by omega)
    simp only [show Even 2 from even_two, if_true] at e0
    apply hcf
    simp only [forb, mem_filter, mem_univ, true_and]
    right; right
    obtain ⟨γ, hγ⟩ : ∃ γ, Φ' (q.edges[0]'(by omega)) = some γ := by
      rcases colE 0 (by omega) with h | h <;> exact ⟨_, h⟩
    have hE2 : q.edges[2]'(by omega) = s(u, g 2) := by
      rw [hE 2 (by omega), show (2 + 1 : ℕ) = n by omega, gn, Sym2.eq_swap]
    have hE0 : q.edges[0]'(by omega) = s(v, g 1) := by rw [hE 0 (by omega), g0]
    have hE1 : q.edges[1]'(by omega) = s(g 1, g 2) := hE 1 (by omega)
    refine ⟨g 2, g 1, γ, ?_, ?_, ?_⟩
    · rw [← hE2, ← agree _ (List.getElem_mem _), e0, hγ]
    · rw [← hE0, ← agree _ (List.getElem_mem _), hγ]
    · rw [Sym2.eq_swap, ← hE1, ← agree _ (List.getElem_mem _), h1uv, hΦ'uv]
  exact
    { five_le := n5
      odd := hodd
      alt := by
        intro j hj
        rw [alt0 j hj, h1uv]
      colour := h1uv.trans hΦ'uv
      agree := agree }

end AcyclicIndex
