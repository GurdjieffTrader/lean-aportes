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

/-! The definitions of `Erdos223` up to `extremal`, the lemmas proved there up to
`extremal_eq_iff` and the statement `Erdos223.erdos_223.variants.planar` are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/ErdosProblems/223.lean,
without the `@[category]` attribute. -/

namespace Erdos223

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Two-element subsets at distance 1; each unordered pair is counted once. -/
noncomputable def unitPairs {d : ℕ} (A : Finset (Space d)) : Finset (Finset (Space d)) := by
  classical
  exact (A.powersetCard 2).filter fun B => Metric.diam (B : Set (Space d)) = 1

noncomputable def pairCount {d : ℕ} (A : Finset (Space d)) : ℕ := (unitPairs A).card

/-- The original admissible sets: exactly n points, with diameter exactly 1. -/
def Configuration (d n : ℕ) (A : Finset (Space d)) : Prop :=
  A.card = n ∧ Metric.diam (A : Set (Space d)) = 1

/-- Attainable numbers of diameter pairs. -/
def attainable (d n : ℕ) : Set ℕ :=
  {m | ∃ A : Finset (Space d), Configuration d n A ∧ pairCount A = m}

/-- Maximum number of diameter pairs; attainment is proved below for d >= 1, n >= 2. -/
noncomputable def extremal (d n : ℕ) : ℕ := sSup (attainable d n)

/-- The pair representation has the intended metric interpretation. -/
theorem pair_mem_iff {d : ℕ} {A : Finset (Space d)} {x y : Space d} (hxy : x ≠ y) :
    {x, y} ∈ unitPairs A ↔ x ∈ A ∧ y ∈ A ∧ dist x y = 1 := by
  classical
  simp [unitPairs, Finset.mem_powersetCard, hxy, Metric.diam_pair, Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]

/-- The elementary upper bound, independently of any diameter hypothesis. -/
theorem pairCount_le_choose {d : ℕ} (A : Finset (Space d)) :
    pairCount A ≤ A.card.choose 2 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 2 A)

theorem attainable_bddAbove (d n : ℕ) : BddAbove (attainable d n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨A, hA, rfl⟩
  simpa [hA.1] using pairCount_le_choose A

theorem attainable_finite (d n : ℕ) : (attainable d n).Finite :=
  (attainable_bddAbove d n).finite

/-- Every configuration gives a genuine lower bound on the extremal function. -/
theorem pairCount_le_extremal {d n : ℕ} {A : Finset (Space d)}
    (hA : Configuration d n A) : pairCount A ≤ extremal d n :=
  le_csSup (attainable_bddAbove d n) ⟨A, hA, rfl⟩

theorem extremal_le_choose (d n : ℕ) : extremal d n ≤ n.choose 2 := by
  apply csSup_le'
  rintro m ⟨A, hA, rfl⟩
  simpa [hA.1] using pairCount_le_choose A

/-- Embed the real line isometrically as the first coordinate axis. -/
noncomputable def axis {d : ℕ} (hd : 0 < d) (t : ℝ) : Space d :=
  PiLp.single 2 ⟨0, hd⟩ t

@[simp]
theorem dist_axis {d : ℕ} (hd : 0 < d) (s t : ℝ) :
    dist (axis hd s) (axis hd t) = dist s t := by
  simp [axis]

theorem axis_injective {d : ℕ} (hd : 0 < d) : Function.Injective (axis hd) := by
  intro s t h
  apply dist_eq_zero.mp
  rw [← dist_axis hd, h, dist_self]

/-- Equally spaced points provide a configuration for every valid d and n. -/
theorem configuration_exists {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ A : Finset (Space d), Configuration d n A := by
  classical
  let q : ℕ → ℝ := fun i => (i : ℝ) / (n - 1 : ℕ)
  let p : ℕ → Space d := fun i => axis hd (q i)
  let A := (Finset.range n).image p
  have hnpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hpinj : Function.Injective p := by
    intro i j hij
    have heq := axis_injective hd hij
    have hcast : (i : ℝ) = (j : ℝ) := (div_left_inj' hnpos.ne').mp heq
    exact_mod_cast hcast
  have hq (i : ℕ) (hi : i < n) : 0 ≤ q i ∧ q i ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hnpos.le
    · apply (div_le_one hnpos).mpr
      exact_mod_cast (show i ≤ n - 1 by omega)
  have hbound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1 := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hi' := hq i (Finset.mem_range.mp hi)
    have hj' := hq j (Finset.mem_range.mp hj)
    change dist (axis hd (q i)) (axis hd (q j)) ≤ 1
    rw [dist_axis, Real.dist_eq, abs_le]
    constructor <;> linarith
  have hzero : p 0 ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hlast : p (n - 1) ∈ A :=
    Finset.mem_image.mpr ⟨n - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hdist : dist (p 0) (p (n - 1)) = 1 := by
    simp [p, q, hnpos.ne', Real.dist_eq]
  refine ⟨A, ?_, le_antisymm ?_ ?_⟩
  · simp [A, Finset.card_image_of_injective _ hpinj]
  · exact Metric.diam_le_of_forall_dist_le (by norm_num) hbound
  · rw [← hdist]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hzero hlast

theorem attainable_nonempty {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    (attainable d n).Nonempty := by
  obtain ⟨A, hA⟩ := configuration_exists hd hn
  exact ⟨pairCount A, A, hA, rfl⟩

/-- The supremum is an attained maximum, not a formal default value. -/
theorem extremal_attained {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ A : Finset (Space d), Configuration d n A ∧ pairCount A = extremal d n :=
  (attainable_nonempty hd hn).csSup_mem (attainable_finite d n)

/-- Exact universal-property characterization of the maximum. -/
theorem extremal_eq_iff {d n m : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    extremal d n = m ↔
      (∃ A : Finset (Space d), Configuration d n A ∧ pairCount A = m) ∧
      (∀ A : Finset (Space d), Configuration d n A → pairCount A ≤ m) := by
  constructor
  · intro h
    constructor
    · simpa [h] using extremal_attained hd hn
    · intro A hA
      simpa [h] using pairCount_le_extremal hA
  · rintro ⟨⟨A, hA, hm⟩, hub⟩
    apply le_antisymm
    · obtain ⟨B, hB, hmax⟩ := extremal_attained hd hn
      rw [← hmax]
      exact hub B hB
    · rw [← hm]
      exact pairCount_le_extremal hA

/--
For $n \geq 3$, the maximum number of diameter pairs among $n$ points in the plane
is $n$. This result is attributed to Erdős in [Sw07, §1.2]. The restriction excludes
$n = 2$, where there is only one pair.
-/
theorem erdos_223.variants.planar :
    ∀ n : ℕ, 3 ≤ n → extremal 2 n = n := by
  sorry

end Erdos223

end
