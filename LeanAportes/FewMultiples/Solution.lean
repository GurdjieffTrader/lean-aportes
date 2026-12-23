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

/-! The definitions `Erdos1143.multiples`, `Erdos1143.F` and `Erdos1143.extremal` and the statement
`erdos_1143.variants.ruzsa` are copied verbatim from google-deepmind/formal-conjectures (commit
74ceaac19), FormalConjectures/ErdosProblems/1143.lean, without the `@[category]` attribute.

* [Er78] P. Erdős, *Problems and results in combinatorial analysis and combinatorial number
  theory*, Congressus Numerantium XXI (1978), 29-40.
* [Ru95] I. Z. Ruzsa, *Few multiples of many primes*, Studia Sci. Math. Hungar. 30 (1995), 123-125.

The proof follows the plan of [Ru95] with an explicit set in place of a random one. Let `A` be the
set of the `x ≤ N` with a zero among their first `r` digits in base `M`, where `M` is about
`(N / 2 r) ^ (1 / r)` (`zeroDigit`). It has `O(N ^ (1 - 1 / r))` elements (`card_zeroDigit_le`). For
every `p` there is a progression `a, a + p, …, a + (r - 1) p` in `A`, because the digits of `a` can
be chosen one at a time (`exists_digits`). If `p` is a little larger than `N / (r + 1)` and at most
`N / r`, these are all the numbers in `{1, …, N}` congruent to `a` modulo `p`. The Chinese remainder
theorem then gives an interval of length `N` in which the multiples of all these primes lie in a
translate of `A` (`F_le_card`). There are enough primes by the prime number theorem, which is in
Mathlib (`card_primesIn`). -/

open Asymptotics Filter

namespace Erdos1143

/-- The distinct multiples of members of `P` among `a + 1, …, a + k`. -/
def multiples (P : Finset ℕ) (a k : ℕ) : Finset ℕ :=
  (Finset.Ioc a (a + k)).filter fun x ↦ ∃ p ∈ P, p ∣ x

/-- The minimum number of distinct multiples over all intervals of `k` positive integers. -/
noncomputable def F (P : Finset ℕ) (k : ℕ) : ℕ :=
  sInf (Set.range fun a ↦ (multiples P a k).card)

/-- The smallest value of `F` over all nonempty sets of `u` primes, for an interval of length
$\lfloor\alpha\max P\rfloor$. Its value is zero at `u = 0`. -/
noncomputable def extremal (α : ℝ) (u : ℕ) : ℕ :=
  sInf {r | ∃ (P : Finset ℕ) (hP : P.Nonempty),
    P.card = u ∧ (∀ p ∈ P, p.Prime) ∧ F P ⌊α * P.max' hP⌋₊ = r}

end Erdos1143

open Finset Erdos1143

namespace FewMultiples

/-- The numbers in `{1, …, N}` with a zero among their first `r` digits in base `M`. -/
def zeroDigit (r M N : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter fun x => ∃ j < r, x / M ^ j % M = 0

lemma card_zeroDigit_le {r M N : ℕ} (hM : 1 ≤ M) (hMN : M ^ r ≤ N) :
    (zeroDigit r M N).card * M ≤ 2 * r * N := by
  have hsub : zeroDigit r M N ⊆ (range r).biUnion fun j =>
      (range (N / M ^ (j + 1) + 1) ×ˢ range (M ^ j)).image fun y => y.1 * M ^ (j + 1) + y.2 := by
    intro x hx
    obtain ⟨h1, j, hj, h2⟩ := mem_filter.1 hx
    refine mem_biUnion.2 ⟨j, mem_range.2 hj, mem_image.2 ⟨(x / M ^ (j + 1), x % M ^ j), ?_, ?_⟩⟩
    · exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.1 h1).2)),
        mem_range.2 (Nat.mod_lt _ (by positivity))⟩
    · have e1 := Nat.div_add_mod x (M ^ j)
      have e2 := Nat.div_add_mod (x / M ^ j) M
      rw [h2, add_zero, Nat.div_div_eq_div_mul, ← pow_succ] at e2
      change x / M ^ (j + 1) * M ^ (j + 1) + x % M ^ j = x
      calc _ = M ^ j * (M * (x / M ^ (j + 1))) + x % M ^ j := by rw [pow_succ]; ring
        _ = x := by rw [e2, e1]
  have h1 : (zeroDigit r M N).card ≤ ∑ j ∈ range r, (N / M ^ (j + 1) + 1) * M ^ j := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
    refine card_image_le.trans_eq ?_
    rw [card_product, card_range, card_range]
  have h2 : ∀ j ∈ range r, (N / M ^ (j + 1) + 1) * M ^ j * M ≤ 2 * N := by
    intro j hj
    have h3 : N / M ^ (j + 1) * M ^ (j + 1) ≤ N := Nat.div_mul_le_self _ _
    have h4 : M ^ (j + 1) ≤ N := (Nat.pow_le_pow_right hM (mem_range.1 hj)).trans hMN
    calc _ = N / M ^ (j + 1) * M ^ (j + 1) + M ^ (j + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * N := by omega
  calc _ ≤ (∑ j ∈ range r, (N / M ^ (j + 1) + 1) * M ^ j) * M := Nat.mul_le_mul_right _ h1
    _ = ∑ j ∈ range r, (N / M ^ (j + 1) + 1) * M ^ j * M := sum_mul _ _ _
    _ ≤ ∑ _j ∈ range r, 2 * N := sum_le_sum h2
    _ = 2 * r * N := by rw [sum_const, card_range, smul_eq_mul]; ring

/-- For every difference `p` some progression `a, a + p, …, a + (r - 1) p` has a zero in the digit
`j` of its term `a + j p`: the digits of `a` are chosen one at a time. -/
lemma exists_digits {M : ℕ} (hM : 1 ≤ M) (p r : ℕ) :
    ∃ a, ∀ j < r, (a + j * p) / M ^ j % M = 0 := by
  induction r with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ r ih =>
    obtain ⟨a, ha⟩ := ih
    have hpos : ∀ j, 0 < M ^ j := fun j => by positivity
    refine ⟨a + M ^ r * ((M - 1) * ((a + r * p) / M ^ r)), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · obtain ⟨t, rfl⟩ : ∃ t, r = j + 1 + t := ⟨r - (j + 1), by omega⟩
      have e : a + M ^ (j + 1 + t) * ((M - 1) * ((a + (j + 1 + t) * p) / M ^ (j + 1 + t))) + j * p =
          (a + j * p) + M ^ j * (M * (M ^ t * ((M - 1) * ((a + (j + 1 + t) * p) /
            M ^ (j + 1 + t))))) := by ring
      rw [e, Nat.add_mul_div_left _ _ (hpos j), Nat.add_mul_mod_self_left]
      exact ha j h
    · have e : a + M ^ j * ((M - 1) * ((a + j * p) / M ^ j)) + j * p =
          (a + j * p) + M ^ j * ((M - 1) * ((a + j * p) / M ^ j)) := by ring
      rw [e, Nat.add_mul_div_left _ _ (hpos j)]
      have e2 : (a + j * p) / M ^ j + (M - 1) * ((a + j * p) / M ^ j) =
          M * ((a + j * p) / M ^ j) := by
        obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      rw [e2, Nat.mul_mod_right]

/-- The progression of `exists_digits` can start anywhere in an interval of length `M ^ r`. -/
lemma exists_start {M : ℕ} (hM : 1 ≤ M) (p r L : ℕ) :
    ∃ a, L < a ∧ a ≤ L + M ^ r ∧ ∀ j < r, (a + j * p) / M ^ j % M = 0 := by
  obtain ⟨a, ha⟩ := exists_digits hM p r
  have hpos : 0 < M ^ r := by positivity
  obtain ⟨m, hm⟩ : ∃ m, M ^ r = m + 1 := ⟨M ^ r - 1, by omega⟩
  refine ⟨L + 1 + (a + (L + 1) * m) % M ^ r,
    Nat.lt_of_lt_of_le (Nat.lt_succ_self L) (Nat.le_add_right _ _), ?_, fun j hj => ?_⟩
  · have := Nat.mod_lt (a + (L + 1) * m) hpos
    omega
  · have hdvd : M ^ (j + 1) ∣ M ^ r := pow_dvd_pow M hj
    have key : (L + 1 + (a + (L + 1) * m) % M ^ r + j * p) % M ^ (j + 1) =
        (a + j * p) % M ^ (j + 1) := by
      have h1 : L + 1 + (a + (L + 1) * m) % M ^ r ≡ a [MOD M ^ r] := by
        calc L + 1 + (a + (L + 1) * m) % M ^ r ≡ L + 1 + (a + (L + 1) * m) [MOD M ^ r] :=
              Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
          _ = a + M ^ r * (L + 1) := by rw [hm]; ring
          _ ≡ a [MOD M ^ r] := by simp [Nat.ModEq]
      exact (h1.of_dvd hdvd).add_right _
    have hd : ∀ x, x / M ^ j % M = x % M ^ (j + 1) / M ^ j := fun x => by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [hd, key, ← hd]
    exact ha j hj

/-- If every prime of `P` lies between `(N + M ^ r) / (r + 1)` and `N / r`, some interval of length
`N` has all its multiples of members of `P` in a translate of `zeroDigit r M N`. -/
theorem F_le_card {r M N K : ℕ} (hM : 1 ≤ M) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hK : K ≤ N)
    (hlow : ∀ p ∈ P, r * p ≤ N) (hup : ∀ p ∈ P, N + M ^ r ≤ (r + 1) * p) :
    F P K ≤ (zeroDigit r M N).card := by
  choose a ha1 ha2 ha3 using fun p => exists_start hM p r (N - r * p)
  have hap : ∀ p ∈ P, a p ≤ p := by
    intro p hp
    have h1 := hlow p hp
    have h2 := hup p hp
    have h3 := ha2 p
    rw [Nat.succ_mul] at h2
    omega
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset (fun p => p - a p) id P
    (fun p hp => (hP p hp).ne_zero)
    (fun p hp q hq h => (Nat.coprime_primes (hP p hp) (hP q hq)).2 h)
  have hF : F P K ≤ (multiples P s K).card :=
    Nat.sInf_le (s := Set.range fun a => (multiples P a K).card) ⟨s, rfl⟩
  refine hF.trans (card_le_card_of_injOn (fun x => x - s) ?_ ?_)
  · intro x hx
    obtain ⟨h1, p, hp, c, hc⟩ := mem_filter.1 hx
    rw [mem_Ioc] at h1
    have hle := hap p hp
    obtain ⟨d, hd⟩ : p ∣ s + a p := by
      have h2 := (hs p hp).add_right (a p)
      rw [Nat.sub_add_cancel hle] at h2
      exact (Nat.modEq_zero_iff_dvd).1 (h2.trans (by simp [Nat.ModEq]))
    have hdc : d ≤ c := by
      by_contra h
      have h3 : p * (c + 1) ≤ p * d := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_succ] at h3
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hdc
    have hxs : x - s = a p + j * p := by
      have h3 : x = p * d + j * p := by rw [hc]; ring
      omega
    have h4 := ha1 p
    have hj : j < r := by
      by_contra h
      have h3 : r * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
      omega
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, j, hj, ?_⟩
    · show 0 < x - s
      omega
    · show x - s ≤ N
      omega
    · show (x - s) / M ^ j % M = 0
      rw [hxs]
      exact ha3 p j hj
  · intro x hx y hy hxy
    have h1 := (mem_Ioc.1 (mem_filter.1 hx).1).1
    have h2 := (mem_Ioc.1 (mem_filter.1 hy).1).1
    simp only at hxy
    omega

/-- The primes in `(α N, β N]`. -/
noncomputable def primesIn (α β : ℝ) (N : ℕ) : Finset ℕ :=
  (Ioc ⌊α * N⌋₊ ⌊β * N⌋₊).filter Nat.Prime

/-- By the prime number theorem, `(α N, β N]` has at least `(β - α) / 2 * N / log N` primes. -/
lemma card_primesIn {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1) :
    ∀ᶠ N : ℕ in atTop, (β - α) / 2 * (N / Real.log N) ≤ (primesIn α β N).card := by
  have ht : ∀ c : ℝ, 0 < c →
      Tendsto (fun N : ℕ => Chebyshev.theta (c * N) / N) atTop (nhds c) := by
    intro c hc
    have h1 : Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    have h2 := (Chebyshev.tendsto_theta_div_atTop.comp h1).mul_const c
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    field_simp
  have hβ0 : 0 < β := hα.trans hαβ
  have hd := (ht β hβ0).sub (ht α hα)
  filter_upwards [hd.eventually_const_lt (show (β - α) / 2 < β - α by linarith),
    eventually_ge_atTop 3] with N h1 h2
  have hN : (0 : ℝ) < N := by positivity
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [← sub_div, lt_div_iff₀ hN] at h1
  have hfl : ⌊α * N⌋₊ ≤ ⌊β * N⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hsum : Chebyshev.theta (β * N) - Chebyshev.theta (α * N) =
      ∑ p ∈ primesIn α β N, Real.log p := by
    rw [Chebyshev.theta, Chebyshev.theta, primesIn, sum_filter, sum_filter, sum_filter,
      sub_eq_iff_eq_add', sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  have hle : ∑ p ∈ primesIn α β N, Real.log p ≤ (primesIn α β N).card * Real.log N := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 hp
    refine Real.log_le_log (by exact_mod_cast h4.pos) ?_
    refine (Nat.cast_le.2 (mem_Ioc.1 h3).2).trans ((Nat.floor_le (by positivity)).trans ?_)
    nlinarith
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  linarith

/-- The bound for one scale `N`. -/
lemma extremal_le {r u N : ℕ} (hr : 1 ≤ r) (hu : 1 ≤ u) (hN : 2 * r ≤ N)
    (hcard : u ≤ (primesIn ((2 * r + 1) / (2 * r * (r + 1))) (1 / r) N).card) :
    (extremal r u : ℝ) ≤ 4 * r * (2 * r : ℝ) ^ (r : ℝ)⁻¹ * (N : ℝ) ^ (1 - (r : ℝ)⁻¹) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨P, hPs, hPc⟩ := exists_subset_card_eq hcard
  have hne : P.Nonempty := card_pos.1 (by omega)
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 (hPs hp)).2
  have hlow : ∀ p ∈ P, r * p ≤ N := by
    intro p hp
    have h1 := (mem_Ioc.1 (mem_filter.1 (hPs hp)).1).2
    have h2 : (p : ℝ) ≤ 1 / r * N := (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
    have h3 : (r : ℝ) * p ≤ N := by
      calc (r : ℝ) * p ≤ r * (1 / r * N) := by gcongr
        _ = N := by field_simp
    exact_mod_cast h3
  set y : ℝ := ((N : ℝ) / (2 * r)) ^ (r : ℝ)⁻¹ with hy
  have hq : (1 : ℝ) ≤ N / (2 * r) := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hN
  have hy1 : 1 ≤ y := Real.one_le_rpow hq (by positivity)
  have hyr : y ^ r = N / (2 * r) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr0.ne',
      Real.rpow_one]
  have hM : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy1)
  have hMr : ((⌊y⌋₊ : ℝ)) ^ r ≤ N / (2 * r) := by
    rw [← hyr]; gcongr; exact Nat.floor_le (by linarith)
  have hup : ∀ p ∈ P, N + ⌊y⌋₊ ^ r ≤ (r + 1) * p := by
    intro p hp
    have h1 := (mem_Ioc.1 (mem_filter.1 (hPs hp)).1).1
    have h2 := (Nat.floor_lt (by positivity)).1 h1
    have h3 : (N : ℝ) + (⌊y⌋₊ : ℝ) ^ r ≤ (r + 1) * p := by
      calc (N : ℝ) + (⌊y⌋₊ : ℝ) ^ r ≤ N + N / (2 * r) := by gcongr
        _ = (r + 1) * ((2 * r + 1) / (2 * r * (r + 1)) * N) := by field_simp
        _ ≤ (r + 1) * p := by gcongr
    exact_mod_cast h3
  have hMN : ⌊y⌋₊ ^ r ≤ N := by
    have h1 : ((⌊y⌋₊ : ℝ)) ^ r ≤ N := by
      refine hMr.trans (div_le_self hN0.le ?_)
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    exact_mod_cast h1
  have hfl : ⌊(r : ℝ) * (P.max' hne : ℕ)⌋₊ = r * P.max' hne := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  have h1 : extremal r u ≤ (zeroDigit r ⌊y⌋₊ N).card := by
    have h0 : extremal r u ≤ F P ⌊(r : ℝ) * (P.max' hne : ℕ)⌋₊ :=
      Nat.sInf_le (s := {t | ∃ (P : Finset ℕ) (hP : P.Nonempty),
        P.card = u ∧ (∀ p ∈ P, p.Prime) ∧ F P ⌊(r : ℝ) * P.max' hP⌋₊ = t})
        ⟨P, hne, hPc, hprime, rfl⟩
    refine h0.trans ?_
    rw [hfl]
    exact F_le_card hM hprime (hlow _ (P.max'_mem hne)) hlow hup
  have h2 : ((zeroDigit r ⌊y⌋₊ N).card : ℝ) * ⌊y⌋₊ ≤ 2 * r * N := by
    exact_mod_cast card_zeroDigit_le hM hMN
  have h3 : y / 2 ≤ ⌊y⌋₊ := by
    have h4 := Nat.lt_floor_add_one y
    have h5 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hM
    linarith
  have h4 : (extremal r u : ℝ) * (y / 2) ≤ 2 * r * N :=
    (mul_le_mul (Nat.cast_le.2 h1) h3 (by positivity) (Nat.cast_nonneg _)).trans h2
  have h5 : 4 * r * (2 * r : ℝ) ^ (r : ℝ)⁻¹ * (N : ℝ) ^ (1 - (r : ℝ)⁻¹) = 4 * r * N / y := by
    rw [hy, Real.div_rpow hN0.le (by positivity), Real.rpow_sub hN0, Real.rpow_one]
    field_simp
  rw [h5, le_div_iff₀ (by linarith)]
  linarith

/-- Ruzsa's theorem: `u` primes are found in `(α N, N / r]` with `N` of order `u log u`. -/
theorem ruzsa (r : ℕ) (hr : 3 ≤ r) :
    (fun u ↦ (extremal r u : ℝ)) =O[atTop]
      fun u ↦ ((u : ℝ) * Real.log u) ^ (1 - (r : ℝ)⁻¹) := by
  have hr0 : (0 : ℝ) < r := by positivity
  set α : ℝ := (2 * r + 1) / (2 * r * (r + 1)) with hα
  set β : ℝ := 1 / r with hβ
  have hαβ : α < β := by
    rw [hα, hβ, div_lt_div_iff₀ (by positivity) hr0]
    nlinarith
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one hr0]; exact_mod_cast (by omega : 1 ≤ r)
  set c : ℝ := (β - α) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set K : ℝ := 2 / c with hK
  have hK0 : 0 < K := by positivity
  have hcK : c * K = 2 := by rw [hK, mul_comm, div_mul_cancel₀ _ hc0.ne']
  have hx : Tendsto (fun u : ℕ => K * ((u : ℝ) * Real.log u)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hK0
  have hN : Tendsto (fun u : ℕ => ⌈K * ((u : ℝ) * Real.log u)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp hx
  have hlogo : ∀ᶠ u : ℕ in atTop, 2 * K * Real.log u ≤ u := by
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / (2 * K) by positivity)
    filter_upwards [h1, eventually_ge_atTop 1] with u h2 h3
    have h4 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
    simp only [Function.comp, id, Real.norm_of_nonneg h4,
      Real.norm_of_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u)] at h2
    calc 2 * K * Real.log u ≤ 2 * K * (1 / (2 * K) * u) := by gcongr
      _ = u := by field_simp
  refine Asymptotics.IsBigO.of_bound
    (4 * r * (2 * r : ℝ) ^ (r : ℝ)⁻¹ * (2 * K) ^ (1 - (r : ℝ)⁻¹)) ?_
  filter_upwards [hN.eventually (card_primesIn (by positivity) hαβ hβ1),
    hN.eventually (eventually_ge_atTop (2 * r)), hx.eventually (eventually_ge_atTop 1), hlogo,
    eventually_ge_atTop 3] with u h1 h2 h3 h4 h5
  set N := ⌈K * ((u : ℝ) * Real.log u)⌉₊ with hNdef
  have hu0 : (0 : ℝ) < u := by positivity
  have hlog : 0 < Real.log u := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hNl : K * ((u : ℝ) * Real.log u) ≤ N := Nat.le_ceil _
  have hNu : (N : ℝ) ≤ 2 * K * ((u : ℝ) * Real.log u) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K * ((u : ℝ) * Real.log u) by positivity)
    rw [← hNdef] at this
    linarith
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN : Real.log N ≤ 2 * Real.log u := by
    have h6 : (N : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith
    calc Real.log N ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log (by linarith) h6
      _ = 2 * Real.log u := by rw [Real.log_pow]; norm_num
  have hcard : u ≤ (primesIn α β N).card := by
    have h6 : (u : ℝ) ≤ c * (N / Real.log N) := by
      have h7 : 0 < Real.log N := Real.log_pos hN1
      rw [← mul_div_assoc, le_div_iff₀ h7]
      calc (u : ℝ) * Real.log N ≤ u * (2 * Real.log u) := by gcongr
        _ = c * (K * (u * Real.log u)) := by linear_combination (-(u * Real.log u)) * hcK
        _ ≤ c * N := by gcongr
    exact_mod_cast h6.trans h1
  have h6 := extremal_le (by omega) (by omega) h2 hcard
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hexp : 0 ≤ 1 - (r : ℝ)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ r))
  calc (extremal r u : ℝ) ≤ _ := h6
    _ ≤ 4 * r * (2 * r : ℝ) ^ (r : ℝ)⁻¹ * (2 * K * ((u : ℝ) * Real.log u)) ^ (1 - (r : ℝ)⁻¹) := by
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (x := 2 * K) (y := (u : ℝ) * Real.log u) (by positivity) (by positivity)]
        ring

end FewMultiples

namespace Erdos1143

/--
Ruzsa [Ru95] gives an upper bound of order $(u\log u)^{1-1/r}$ for the minimum over all sets
of `u` primes at any fixed integer ratio $r\ge 3$. This bound is $o(u)$, which answers Erdős's
question about sparse blocks of arbitrarily large fixed ratio [Er78, p. 36].
-/
theorem erdos_1143.variants.ruzsa (r : ℕ) (hr : 3 ≤ r) :
    (fun u ↦ (extremal r u : ℝ)) =O[atTop]
      fun u ↦ ((u : ℝ) * Real.log u) ^ (1 - (r : ℝ)⁻¹) := by
  exact FewMultiples.ruzsa r hr

end Erdos1143

end
