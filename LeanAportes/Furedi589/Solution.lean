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

public import LeanAportes.Furedi589.Geometry

@[expose] public section

/-! # Füredi's lower bound for Erdős problem 589

The statement `erdos_589.variants.furedi_lower_bound` of `Challenge.lean`, over the same definitions,
proved from `LeanAportes.Furedi589.furedi_subset`.

The notation `ℝ²`, the definition `NonCollinearFor` (FormalConjecturesForMathlib/Geometry/2d.lean),
the definition `g` and the statement `erdos_589.variants.furedi_lower_bound`
(FormalConjectures/ErdosProblems/589.lean) are copied verbatim from google-deepmind/formal-conjectures
(commit e93ae72c2), without the `@[category]` attribute.

* [Fu91b] Z. Füredi, *Maximal independent subsets in Steiner systems and in planar sets*. SIAM J.
  Discrete Math. 4 (1991), 196--199.
* [erdosproblems.com/589](https://www.erdosproblems.com/589) -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- We say a subset `S` of points is non-collinear for $n$ points
if it contains no $n$ points that lie on the same line. -/
def NonCollinearFor (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

end EuclideanGeometry

open EuclideanGeometry Filter Asymptotics

namespace Erdos589

/-- The largest $m \leq n$ such that every set of $n$ points in $\mathbb{R}^2$ with no
four points on a line contains a subset of $m$ points with no three points on a line. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ ∀ S : Finset ℝ², S.card = n → NonCollinearFor 4 (S : Set ℝ²) →
    ∃ T ⊆ S, T.card = m ∧ NonCollinearFor 3 (T : Set ℝ²)}

/-- Füredi [Fu91b] proved $\sqrt{n\log n}\ll g(n)$. -/
theorem erdos_589.variants.furedi_lower_bound :
    (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) =O[atTop]
      (fun n => (g n : ℝ)) := by
  classical
  obtain ⟨c, hc, hc1, N, hsub⟩ := LeanAportes.Furedi589.furedi_subset
  -- `⌊c √(n log n)⌋₊` is one of the admissible sizes, so it is at most `g n`
  have hkey : ∀ n : ℕ, N ≤ n → ⌊c * Real.sqrt (n * Real.log n)⌋₊ ≤ g n := by
    intro n hn
    refine le_csSup ⟨n, fun m hm => hm.1⟩ ⟨?_, ?_⟩
    · apply Nat.floor_le_of_le
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
      have hlog : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn0]
      have hsq : Real.sqrt (n * Real.log n) ≤ n := by
        calc Real.sqrt (n * Real.log n) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = n := Real.sqrt_sq hn0.le
      calc c * Real.sqrt (n * Real.log n) ≤ 1 * Real.sqrt (n * Real.log n) :=
            mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg _)
        _ ≤ n := by linarith
    · intro S hS h4
      obtain ⟨T, hTS, hTc, hT3⟩ := hsub n hn S hS fun A hA hf h => h4 A hA hf h
      exact ⟨T, hTS, hTc, fun A hA hf h => hT3 A hA hf h⟩
  refine Asymptotics.IsBigO.of_bound (2 / c) ?_
  rw [Filter.eventually_atTop]
  refine ⟨⌈max (max N 3) (1 / c ^ 2)⌉₊, fun n hn => ?_⟩
  have hn' : max (max N 3) (1 / c ^ 2) ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have hN : N ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn')
  have h3 : (3 : ℝ) ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn')
  have hc2 : 1 / c ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans hn'
  have hg := hkey n hN
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hlog1 : 1 ≤ Real.log n := by
    have he : Real.exp 1 ≤ n := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hx1 : 1 ≤ c * Real.sqrt (n * Real.log n) := by
    have h1 : Real.sqrt (1 / c ^ 2) = 1 / c := by
      rw [show (1 : ℝ) / c ^ 2 = (1 / c) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2 : 1 / c ≤ Real.sqrt (n * Real.log n) := by
      rw [← h1]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_iff₀ hc] at h2
    linarith
  have hfl1 : (1 : ℝ) ≤ ⌊c * Real.sqrt (n * Real.log n)⌋₊ := by
    exact_mod_cast (Nat.one_le_floor_iff _).mpr hx1
  have hfl := Nat.lt_floor_add_one (c * Real.sqrt (n * Real.log n))
  have hgR : (⌊c * Real.sqrt (n * Real.log n)⌋₊ : ℝ) ≤ g n := by exact_mod_cast hg
  have hmain : c * Real.sqrt (n * Real.log n) ≤ 2 * g n := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end Erdos589
