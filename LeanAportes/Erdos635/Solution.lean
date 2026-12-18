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

/-! The definition `IsAdmissible` and the statement are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/ErdosProblems/635.lean,
without the `@[category]` attribute. -/

namespace Erdos635

open Finset

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

end Erdos635

set_option linter.unusedSectionVars false

open Erdos635

namespace Aportes.Log635

/-- Un divisor propio es a lo más la mitad. -/
lemma dos_mul_le {d b : ℕ} (hb : 0 < b) (hdb : d < b) (h : d ∣ b) : 2 * d ≤ b := by
  obtain ⟨e, rfl⟩ := h
  rcases e with _ | _ | e
  · simp at hb
  · simp at hdb
  · nlinarith

/-- Un divisor de una potencia de 2 que no es 1 es par. -/
lemma par_de_dvd {d n : ℕ} (h : d ∣ 2 ^ n) (h2 : 2 ≤ d) : 2 ∣ d := by
  obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  rcases e with _ | e
  · simp at h2
  · exact Dvd.intro _ (pow_succ' 2 e).symm

lemma pot_par (n : ℕ) : 2 ∣ 2 ^ (n + 1) := Dvd.intro _ (pow_succ' 2 n).symm

/-- El conjunto de Erdős. -/
def conj (N : ℕ) : Finset ℕ :=
  (Finset.range ((N + 1) / 2)).image (fun k => 2 * k + 1) ∪
    (Finset.range ((Nat.log 2 N + 1) / 2)).image (fun i => 2 ^ (2 * i + 1))

lemma admisible (N : ℕ) : IsAdmissible 2 (conj N) := by
  intro a ha b hb hd hdiv
  simp only [conj, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha hb
  rcases ha with ⟨k, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rcases hb with ⟨l, -, rfl⟩ | ⟨j, -, rfl⟩
  · -- dos impares
    rw [show 2 * l + 1 - (2 * k + 1) = 2 * (l - k) by omega] at hdiv
    have := (dvd_mul_right 2 (l - k)).trans hdiv
    omega
  · -- impar y potencia
    have h2 := par_de_dvd hdiv hd
    have hb2 := pot_par (2 * j)
    omega
  · -- potencia e impar: la diferencia divide también a la potencia
    have hle : 2 ^ (2 * i + 1) ≤ 2 * l + 1 := by
      by_contra h
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (not_le.mp h))] at hd
      omega
    have h3 := Nat.dvd_sub hdiv (dvd_refl (2 * l + 1 - 2 ^ (2 * i + 1)))
    rw [Nat.sub_sub_self hle] at h3
    have h2 := par_de_dvd h3 hd
    have ha2 := pot_par (2 * i)
    generalize 2 ^ (2 * i + 1) = X at h2 ha2 hle
    omega
  · -- dos potencias
    have hlt : 2 ^ (2 * i + 1) < 2 ^ (2 * j + 1) := by omega
    have hij : i < j := by
      by_contra h
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * j + 1 ≤ 2 * i + 1 by omega)
      omega
    have h4 : 2 ^ (2 * i + 1) * 4 ≤ 2 ^ (2 * j + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (2 * i + 1) := by positivity
    have := dos_mul_le (by omega) (by omega) hdiv
    omega

lemma card_conj (N : ℕ) :
    (conj N).card = (N + 1) / 2 + (Nat.log 2 N + 1) / 2 := by
  rw [conj, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_range, Finset.card_range]
  · intro x y h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  · intro x y h
    simp only at h
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image, Finset.mem_range] at hx hy
    obtain ⟨k, -, rfl⟩ := hx
    obtain ⟨i, -, hi⟩ := hy
    have := pot_par (2 * i)
    omega

lemma conj_sub (N : ℕ) (hN : 1 ≤ N) : conj N ⊆ Finset.Icc 1 N := by
  intro x hx
  simp only [conj, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
  rw [Finset.mem_Icc]
  rcases hx with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
  · omega
  · refine ⟨Nat.one_le_two_pow, ?_⟩
    calc 2 ^ (2 * i + 1) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)

end Aportes.Log635

namespace Erdos635

open Aportes.Log635 in
/--
Erdős observes that when $t=2$ there exists such an $A$ with
$\lvert A\rvert \geq \frac{N}{2}+c\log N$ for some constant $c>0$: take $A$ to be the union
of all odd numbers together with numbers of the shape $2^k$ with $k$ odd.
-/
theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  refine ⟨1 / 4, by norm_num, 2, fun N hN => ⟨conj N, conj_sub N (by omega), admisible N, ?_⟩⟩
  rw [card_conj]
  set L := Nat.log 2 N with hL
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlt : (N : ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have hlog : Real.log N ≤ (L + 1) * Real.log 2 := by
    have := Real.log_le_log hNpos hlt.le
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have h2 := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : L ≤ 2 * ((L + 1) / 2) := by omega
  have hm1 : 1 ≤ (L + 1) / 2 := by omega
  have hO : N ≤ 2 * ((N + 1) / 2) := by omega
  have hm' : (L : ℝ) ≤ 2 * (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hm
  have hm1' : (1 : ℝ) ≤ (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hO' : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hO
  push_cast
  nlinarith

end Erdos635

end
