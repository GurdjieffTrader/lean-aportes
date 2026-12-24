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

public import LeanAportes.SignPermanentZero.Valuation
public import LeanAportes.SignPermanentZero.Construction

@[expose] public section

/-! The characterization, in the form of the formal-conjectures statement. -/
open Finset Equiv
open scoped NNRat

namespace LeanAportes.SignPermanentZero

/-- The integer permanent of a square sign matrix, with true representing $+1$. -/
def signPermanent {n : ℕ} (a : Fin n → Fin n → Bool) : ℤ :=
  (Matrix.of fun i j ↦ if a i j then (1 : ℤ) else -1).permanent

/-- The exact probability of permanent $x$ under independent uniform signs in every entry. -/
def permanentProbability (n : ℕ) (x : ℤ) : ℚ≥0 :=
  (Finset.univ.filter fun a : Fin n → Fin n → Bool ↦ signPermanent a = x).dens

theorem signPermanent_eq {n : ℕ} (a : Fin n → Fin n → Bool) :
    signPermanent a = ∑ σ : Perm (Fin n), ∏ i, (1 + (-2) * (if a (σ i) i then 0 else 1)) := by
  unfold signPermanent Matrix.permanent
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

/-- **Teichert's characterization.** For `n > 0`, every sign matrix of order `n` has nonzero
permanent exactly when `n + 1` is a power of 2. -/
theorem main {n : ℕ} (hn : 0 < n) :
    permanentProbability n 0 = 0 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  unfold permanentProbability
  rw [Finset.dens_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    by_contra hp
    obtain ⟨m, hm⟩ := exists_zero n hn hp
    apply h (Finset.mem_univ (fun r c : Fin n => decide (T m c r = 1)))
    unfold signPermanent Matrix.permanent
    rw [← hm]
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.of_apply, decide_eq_true_eq]
    unfold T
    split_ifs <;> simp_all
  · rintro ⟨k, hk⟩ a _
    rw [signPermanent_eq]
    exact per_ne_zero n k (by omega) (fun r c => if a r c then 0 else 1)

end LeanAportes.SignPermanentZero
