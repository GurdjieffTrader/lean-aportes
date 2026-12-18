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

@[expose] public section

/-! The definitions `IsIndep`, `IsTransTournament`, `ErdosRadoProperty` and `dirRamsey` and the
statement are copied verbatim from google-deepmind/formal-conjectures (commit 30829e0ab),
FormalConjectures/ErdosProblems/112.lean, without the `@[category]` attribute. -/

namespace Erdos112

variable {V : Type*}

/-- `s` is independent in the underlying simple graph that records an edge whenever
either orientation is present in `G`. -/
def IsIndep (G : Digraph V) (s : Finset V) : Prop :=
  G.toSimpleGraphInclusive.IsIndepSet (s : Set V)

/-- The list `l` spans a transitive tournament in `G`: its vertices are distinct and every
earlier vertex has an arc to every later vertex. The tournament need not be induced. -/
def IsTransTournament (G : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.Pairwise G.Adj

/-- Every directed graph on `N` vertices contains an independent set of size `n` or a
transitive tournament of size `m`. -/
def ErdosRadoProperty (n m N : ℕ) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧ IsIndep G s) ∨
    (∃ l : List (Fin N), l.length = m ∧ IsTransTournament G l)

/-- $k(n,m)$: the least $N$ such that every directed graph on $N$ vertices contains an
independent set of size $n$ or a transitive tournament of size $m$. -/
noncomputable def dirRamsey (n m : ℕ) : ℕ := sInf {N | ErdosRadoProperty n m N}

end Erdos112

set_option linter.unusedSectionVars false

open Erdos112

namespace Aportes.ErdosRado112

variable {V : Type*} [DecidableEq V] (G : Digraph V)

open Classical in
/-- Vecinos (en cualquier sentido) de `v` dentro de `S`. -/
noncomputable def vec (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => w ≠ v ∧ (G.Adj v w ∨ G.Adj w v)

lemma indep_insert {s : Finset V} {v : V} (hs : IsIndep G s)
    (hv : ∀ w ∈ s, w ≠ v → ¬ (G.Adj v w ∨ G.Adj w v)) : IsIndep G (insert v s) := by
  unfold IsIndep SimpleGraph.IsIndepSet at *
  rw [Finset.coe_insert, Set.pairwise_insert]
  refine ⟨hs, fun w hw hvw => ?_⟩
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, not_and, not_or]
  have := hv w hw (Ne.symm hvw)
  push Not at this
  exact ⟨fun _ => this, fun _ => ⟨this.2, this.1⟩⟩

open Classical in
/-- Voraz: con grado a lo más `D` dentro de `S` y `(D + 1)(t - 1) < |S|` hay un independiente
de `t` vértices en `S`. -/
lemma voraz (D : ℕ) : ∀ t : ℕ, ∀ S : Finset V, (∀ v ∈ S, (vec G S v).card ≤ D) →
    (D + 1) * (t - 1) < S.card ∨ t = 0 → ∃ s ⊆ S, s.card = t ∧ IsIndep G s := by
  intro t
  induction t with
  | zero =>
    intro S _ _
    exact ⟨∅, Finset.empty_subset _, rfl, by simp [IsIndep, SimpleGraph.IsIndepSet]⟩
  | succ t ih =>
    intro S hD hS
    have hS' : (D + 1) * t < S.card := by simpa using hS.resolve_right (Nat.succ_ne_zero t)
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    set R := (S.erase v) \ vec G S v
    have hRS : R ⊆ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
    have hRc : S.card - 1 - D ≤ R.card := by
      have h1 : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
      have h2 : (S.erase v).card ≤ R.card + (vec G S v).card := Finset.card_le_card_sdiff_add_card
      have := hD v hv
      omega
    have hDR : ∀ w ∈ R, (vec G R w).card ≤ D := fun w hw =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hRS)) (hD w (hRS hw))
    obtain ⟨s, hsR, hsc, hsi⟩ := ih R hDR (by
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · left
        have : (D + 1) * (t - 1) + (D + 1) = (D + 1) * t := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega)
    have hvs : v ∉ s := fun h => by
      have := hsR h
      simp [R] at this
    refine ⟨insert v s, Finset.insert_subset hv (hsR.trans hRS), by
      rw [Finset.card_insert_of_notMem hvs, hsc], indep_insert G hsi fun w hw hwv hadj => ?_⟩
    have hwR := hsR hw
    simp only [R, Finset.mem_sdiff, Finset.mem_erase] at hwR
    exact hwR.2 (Finset.mem_filter.mpr ⟨hwR.1.2, hwv, hadj⟩)

/-- La sucesión de la cota. -/
def F (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => 2 * (n - 1) * (F n (m + 1) - 1) + n

lemma F_pos (n : ℕ) (hn : 1 ≤ n) : ∀ m, 1 ≤ m → 1 ≤ F n m
  | 0, h => absurd h (by norm_num)
  | 1, _ => le_refl _
  | m + 2, _ => by simp only [F]; omega

open Classical in
/-- Todo conjunto `S` de al menos `F n m` vértices tiene un independiente de `n` o un torneo
transitivo de `m` dentro. -/
lemma principal (n : ℕ) (hn : 2 ≤ n) : ∀ m, 1 ≤ m → ∀ S : Finset V, F n m ≤ S.card →
    (∃ s ⊆ S, s.card = n ∧ IsIndep G s) ∨
    (∃ l : List V, l.length = m ∧ (∀ x ∈ l, x ∈ S) ∧ IsTransTournament G l) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hS
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by simpa [F] using hS)
    exact Or.inr ⟨[v], rfl, by simpa using hv, List.nodup_singleton v, List.pairwise_singleton _ _⟩
  | succ m hm ih =>
    intro S hS
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    set K := F n (k + 1)
    have hK : 1 ≤ K := F_pos n (by omega) (k + 1) (by omega)
    have hSc : 2 * (n - 1) * (K - 1) + n ≤ S.card := by simpa [F, K] using hS
    by_cases hO : ∃ v ∈ S, K ≤ (S.filter fun w => w ≠ v ∧ G.Adj v w).card
    · obtain ⟨v, hv, hc⟩ := hO
      rcases ih _ hc with ⟨s, hs, hsc, hsi⟩ | ⟨l, hl, hlS, hlnd, hlp⟩
      · exact Or.inl ⟨s, hs.trans (Finset.filter_subset _ _), hsc, hsi⟩
      · refine Or.inr ⟨v :: l, by simp [hl], ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv
          · exact (Finset.mem_filter.mp (hlS x hx)).1
        · refine List.nodup_cons.mpr ⟨fun hvl => ?_, hlnd⟩
          exact (Finset.mem_filter.mp (hlS v hvl)).2.1 rfl
        · exact List.pairwise_cons.mpr ⟨fun a ha => (Finset.mem_filter.mp (hlS a ha)).2.2, hlp⟩
    by_cases hI : ∃ v ∈ S, K ≤ (S.filter fun w => w ≠ v ∧ G.Adj w v).card
    · obtain ⟨v, hv, hc⟩ := hI
      rcases ih _ hc with ⟨s, hs, hsc, hsi⟩ | ⟨l, hl, hlS, hlnd, hlp⟩
      · exact Or.inl ⟨s, hs.trans (Finset.filter_subset _ _), hsc, hsi⟩
      · refine Or.inr ⟨l ++ [v], by simp [hl], ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact (Finset.mem_filter.mp (hlS x hx)).1
          · rw [List.mem_singleton.mp hx]; exact hv
        · refine List.nodup_append.mpr ⟨hlnd, List.nodup_singleton v, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton.mp hb] at hab
          exact (Finset.mem_filter.mp (hlS a ha)).2.1 hab
        · refine List.pairwise_append.mpr ⟨hlp, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton.mp hb]
          exact (Finset.mem_filter.mp (hlS a ha)).2.2
    push Not at hO hI
    have hD : ∀ v ∈ S, (vec G S v).card ≤ 2 * (K - 1) := by
      intro v hv
      have h1 := hO v hv
      have h2 := hI v hv
      have hsub : vec G S v ⊆ (S.filter fun w => w ≠ v ∧ G.Adj v w) ∪
          (S.filter fun w => w ≠ v ∧ G.Adj w v) := by
        intro w hw
        simp only [vec, Finset.mem_filter] at hw
        rcases hw.2.2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw.1, hw.2.1, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw.1, hw.2.1, h⟩)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    left
    apply voraz G (2 * (K - 1)) n S hD
    left
    have : (2 * (K - 1) + 1) * (n - 1) = 2 * (n - 1) * (K - 1) + (n - 1) := by ring
    omega

lemma F_real (n : ℕ) (hn : 2 ≤ n) : ∀ m, 1 ≤ m →
    (2 * (n : ℝ) - 3) * F n m = 2 ^ (m - 1) * ((n : ℝ) - 1) ^ m + n - 2 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [F]; ring
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hK : 1 ≤ F n (k + 1) := F_pos n (by omega) (k + 1) (by omega)
    have e : F n (k + 1 + 1) = 2 * (n - 1) * (F n (k + 1) - 1) + n := rfl
    rw [e]
    push_cast [Nat.cast_sub hK, Nat.cast_sub (show 1 ≤ n by omega)]
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ 2 k, pow_succ ((n : ℝ) - 1) (k + 1)]
    linear_combination (2 * ((n : ℝ) - 1)) * ih

end Aportes.ErdosRado112

namespace Erdos112

open Aportes.ErdosRado112 in
/--
Erdős and Rado [ErRa67] proved
$$k(n,m) \leq \frac{2^{m-1}(n-1)^m+n-2}{2n-3}.$$
-/
theorem erdos_112.variants.erdos_rado (n m : ℕ) (hn : 2 ≤ n) :
    (dirRamsey n m : ℝ) ≤ (2 ^ (m - 1) * ((n : ℝ) - 1) ^ m + n - 2) / (2 * n - 3) := by
  revert n m hn
  intro n m hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * n - 3 := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : dirRamsey n 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      intro G
      exact Or.inr ⟨[], rfl, List.nodup_nil, List.Pairwise.nil⟩
    rw [h0, Nat.cast_zero]
    apply div_nonneg _ hden.le
    simp only [pow_zero, Nat.zero_sub, one_mul]
    linarith
  · have hle : dirRamsey n m ≤ F n m := by
      apply Nat.sInf_le
      intro G
      rcases principal G n hn m hm Finset.univ (by simp) with ⟨s, -, hs, hi⟩ | ⟨l, hl, -, ht⟩
      · exact Or.inl ⟨s, hs, hi⟩
      · exact Or.inr ⟨l, hl, ht⟩
    rw [le_div_iff₀ hden, ← F_real n hn m hm]
    have : (dirRamsey n m : ℝ) ≤ F n m := by exact_mod_cast hle
    nlinarith

end Erdos112

end
