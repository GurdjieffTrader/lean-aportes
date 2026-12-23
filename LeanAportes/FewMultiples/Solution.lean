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

/-! The definitions `Erdos1143.multiples`, `Erdos1143.F` and `Erdos1143.extremal` and the statements
`erdos_1143.variants.short` and `erdos_1143.variants.ruzsa` are copied verbatim from
google-deepmind/formal-conjectures (commit 74ceaac19), FormalConjectures/ErdosProblems/1143.lean,
without the `@[category]` attributes.

* [Er78] P. Erdős, *Problems and results in combinatorial analysis and combinatorial number
  theory*, Congressus Numerantium XXI (1978), 29-40.
* [Ru95] I. Z. Ruzsa, *Few multiples of many primes*, Studia Sci. Math. Hungar. 30 (1995), 123-125.
* [Pl26] Plasma AI, *The prime-multiple block extremum between two and three*,
  https://erdosproblems.ai/wiki/theory/number_theory/L37_prime_multiple_block_extremum.
* [GrTa08] B. Green and T. Tao, *The primes contain arbitrarily long arithmetic progressions*,
  Ann. of Math. 167 (2008), 481-547.

Both upper bounds use the Chinese remainder theorem in the same way (`F_le_of_class`): one chooses a
residue class for each prime, and some interval has its multiples at the places of these classes.

For ratios in `[2, 3)`, one takes primes `D m + x` with `m` in a set of size `b` and `x` in a set of
size `a` (`exists_prime_grid`). They exist by the prime number theorem and a pigeonhole argument
over blocks of length `D` (`exists_grid`). Each of the `a b` primes has two multiples in the
interval, at the places `B - x` and `B + D m`, so there are at most `a + b` in all (`F_le_grid`).

For ratios `r ≥ 3` the proof follows the plan of [Ru95] with an explicit set in place of a random
one. Let `A` be the set of the `x ≤ N` with a zero among their first `r` digits in base `M`, where
`M` is about `(N / 2 r) ^ (1 / r)` (`zeroDigit`). It has `O(N ^ (1 - 1 / r))` elements
(`card_zeroDigit_le`). For every `p` there is a progression `a, a + p, …, a + (r - 1) p` in `A`,
because the digits of `a` can be chosen one at a time (`exists_digits`). If `p` is a little larger
than `N / (r + 1)` and at most `N / r`, these are all the numbers in `{1, …, N}` congruent to `a`
modulo `p` (`F_le_card`). -/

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

/-- Residue classes and multiples: if for every `p ∈ P` the numbers of `{1, …, K}` in the class of
`a p` modulo `p` all lie in `A`, then some interval of length `K` has at most `|A|` multiples. -/
theorem F_le_of_class {P A : Finset ℕ} {K : ℕ} {a : ℕ → ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, 0 < a p ∧ a p ≤ p) (hA : ∀ p ∈ P, ∀ j, a p + j * p ≤ K → a p + j * p ∈ A) :
    F P K ≤ A.card := by
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset (fun p => p - a p) id P
    (fun p hp => (hP p hp).ne_zero)
    (fun p hp q hq h => (Nat.coprime_primes (hP p hp) (hP q hq)).2 h)
  have hF : F P K ≤ (multiples P s K).card :=
    Nat.sInf_le (s := Set.range fun a => (multiples P a K).card) ⟨s, rfl⟩
  refine hF.trans (card_le_card_of_injOn (fun x => x - s) ?_ ?_)
  · intro x hx
    obtain ⟨h1, p, hp, c, hc⟩ := mem_filter.1 hx
    rw [mem_Ioc] at h1
    have hle := ha p hp
    obtain ⟨d, hd⟩ : p ∣ s + a p := by
      have h2 := (hs p hp).add_right (a p)
      rw [Nat.sub_add_cancel hle.2] at h2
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
    show x - s ∈ A
    rw [hxs]
    exact hA p hp j (by omega)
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

/-- Two multiples per prime. The primes are `D m + x` with `m ∈ Y`, `x ∈ X`, and the two multiples
of such a prime sit at the places `B - x` and `B + D m` of the interval. -/
lemma F_le_grid {P X Y : Finset ℕ} {D B K : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hX : ∀ p ∈ P, p % D ∈ X) (hY : ∀ p ∈ P, p / D ∈ Y) (hD : 0 < D) (hDB : D ≤ B)
    (hB : ∀ p ∈ P, B ≤ p) (hK : ∀ p ∈ P, K + D < B + 2 * p) :
    F P K ≤ X.card + Y.card := by
  have h := F_le_of_class (P := P) (K := K) (a := fun p => B - p % D)
    (A := X.image (fun x => B - x) ∪ Y.image (fun m => B + D * m)) hP
    (fun p hp => by
      have h1 := Nat.mod_lt p hD
      have h2 := hB p hp
      constructor <;> omega)
    (fun p hp j hj => by
      have h1 := Nat.mod_lt p hD
      have h2 := hK p hp
      have h3 := Nat.div_add_mod p D
      match j with
      | 0 => exact mem_union_left _ (mem_image.2 ⟨_, hX p hp, by simp⟩)
      | 1 => exact mem_union_right _ (mem_image.2 ⟨_, hY p hp, by
          rw [one_mul]
          omega⟩)
      | j + 2 =>
        have h4 : (j + 2) * p = j * p + 2 * p := by ring
        rw [h4] at hj
        omega)
  exact h.trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

/-- Pigeonhole over blocks of length `D`: a set with more than `a (N / D + 1) + b D ^ (a + 1)`
elements in `{0, …, N}` contains `D m + x` for all `x` in a set of size `a` and all `m` in a set of
size `b`. -/
lemma exists_grid {S : Finset ℕ} {N D a b : ℕ} (hD : 0 < D) (hS : ∀ p ∈ S, p ≤ N)
    (hc : a * (N / D + 1) + b * D ^ (a + 1) < S.card) :
    ∃ X Y : Finset ℕ, X.card = a ∧ Y.card = b ∧ (∀ x ∈ X, x < D) ∧
      ∀ m ∈ Y, ∀ x ∈ X, D * m + x ∈ S := by
  by_contra hno
  set Q : ℕ → Finset ℕ := fun m => (range D).filter fun x => D * m + x ∈ S with hQ
  set G := (range (N / D + 1)).filter fun m => a ≤ (Q m).card with hG
  have h1 : S.card ≤ ∑ m ∈ range (N / D + 1), (Q m).card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => ⟨p / D, p % D⟩) ?_ ?_
    · intro p hp
      refine mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hS p hp))),
        mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hD), ?_⟩⟩
      show D * (p / D) + p % D ∈ S
      rw [Nat.div_add_mod]
      exact hp
    · intro p _ q _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      rw [← Nat.div_add_mod p D, ← Nat.div_add_mod q D, h.1, h.2]
  have h2 : ∀ m ∈ range (N / D + 1), (Q m).card ≤ a + if m ∈ G then D else 0 := by
    intro m hm
    by_cases h : a ≤ (Q m).card
    · have h3 : (Q m).card ≤ D := (card_filter_le _ _).trans_eq (card_range D)
      rw [ite_eq_left (mem_filter.2 ⟨hm, h⟩)]
      omega
    · omega
  have h3 : S.card ≤ a * (N / D + 1) + G.card * D := by
    refine (h1.trans (sum_le_sum h2)).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_filter,
      filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _), sum_const, smul_eq_mul, mul_comm a]
  have h4 : G.card ≤ b * D ^ a := by
    have h5 : ∀ m ∈ G, ∃ X ⊆ Q m, X.card = a := fun m hm =>
      exists_subset_card_eq (mem_filter.1 hm).2
    choose! f hf1 hf2 using h5
    have h6 : G.card ≤ b * (powersetCard a (range D)).card := by
      refine card_le_mul_card_image_of_maps_to (f := f) (fun m hm => mem_powersetCard.2
        ⟨(hf1 m hm).trans (filter_subset _ _), hf2 m hm⟩) b fun X hX => ?_
      by_contra h7
      obtain ⟨Y, hY1, hY2⟩ := exists_subset_card_eq (not_le.1 h7).le
      refine hno ⟨X, Y, (mem_powersetCard.1 hX).2, hY2,
        fun x hx => mem_range.1 ((mem_powersetCard.1 hX).1 hx), fun m hm x hx => ?_⟩
      obtain ⟨h8, h9⟩ := mem_filter.1 (hY1 hm)
      rw [← h9] at hx
      exact (mem_filter.1 (hf1 m h8 hx)).2
    refine h6.trans (Nat.mul_le_mul_left b ?_)
    rw [card_powersetCard, card_range]
    exact Nat.choose_le_pow _ _
  have h5 : G.card * D ≤ b * D ^ (a + 1) := by
    calc G.card * D ≤ b * D ^ a * D := Nat.mul_le_mul_right D h4
      _ = b * D ^ (a + 1) := by rw [pow_succ, mul_assoc]
  omega

/-- The primes contain grids `{D m + x}` of any size `b × a` with `D` small and all entries close to
`N`: the blocks have length `D` and `N` is about `exp (ε D)`. -/
lemma exists_prime_grid {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ N D : ℕ, 0 < D ∧ (D : ℝ) ≤ δ * N ∧ ∃ X Y : Finset ℕ, X.card = a ∧ Y.card = b ∧
      (∀ x ∈ X, x < D) ∧ ∀ m ∈ Y, ∀ x ∈ X, D * m + x ∈ primesIn (1 - δ) 1 N := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set ε : ℝ := δ / (4 * a) with hε
  have hε0 : 0 < ε := by positivity
  set C : ℝ := a + b + 1 / δ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hN : Tendsto (fun D : ℕ => ⌊Real.exp (ε * D)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε0))
  have hexp : ∀ᶠ D : ℕ in atTop, C * (D : ℝ) ^ (a + 2) ≤ Real.exp (ε * D) := by
    have h1 := ((isLittleO_pow_exp_pos_mul_atTop (k := a + 2) hε0).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / C by positivity)
    filter_upwards [h1] with D h2
    simp only [Function.comp, Real.norm_eq_abs, Real.abs_exp, abs_pow, Nat.abs_cast] at h2
    calc C * (D : ℝ) ^ (a + 2) ≤ C * (1 / C * Real.exp (ε * D)) := by gcongr
      _ = Real.exp (ε * D) := by field_simp
  obtain ⟨D, h1, h2, h3⟩ := ((hN.eventually (card_primesIn (α := 1 - δ) (β := 1) (by linarith)
    (by linarith) le_rfl)).and (hexp.and (eventually_ge_atTop 1))).exists
  set N := ⌊Real.exp (ε * D)⌋₊ with hNdef
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast h3
  have hD0 : (0 : ℝ) < D := by linarith
  have hpow : (D : ℝ) ≤ (D : ℝ) ^ (a + 2) := le_self_pow₀ hD1 (by omega)
  have hNgt : (a + b + 1 / δ) * (D : ℝ) ^ (a + 2) < N := by
    have h4 := Nat.lt_floor_add_one (Real.exp (ε * D))
    rw [← hNdef] at h4
    have h5 : C * (D : ℝ) ^ (a + 2) = (a + b + 1 / δ) * (D : ℝ) ^ (a + 2) + (D : ℝ) ^ (a + 2) := by
      rw [hC]; ring
    linarith
  have hδi : 0 < 1 / δ := by positivity
  have hp0 : 0 < (D : ℝ) ^ (a + 2) := by positivity
  have hN1 : (1 : ℝ) < N := by nlinarith
  have hDN : (D : ℝ) ≤ δ * N := by
    have h4 : 1 / δ * D ≤ N := by nlinarith
    calc (D : ℝ) = δ * (1 / δ * D) := by field_simp
      _ ≤ δ * N := by gcongr
  have hlogN : Real.log N ≤ ε * D := by
    calc Real.log N ≤ Real.log (Real.exp (ε * D)) :=
          Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
      _ = ε * D := Real.log_exp _
  have hlog0 : 0 < Real.log N := Real.log_pos hN1
  have hcard : 2 * a * (N / D : ℝ) ≤ (primesIn (1 - δ) 1 N).card := by
    refine le_trans ?_ h1
    calc 2 * a * (N / D : ℝ) = (1 - (1 - δ)) / 2 * (N / (ε * D)) := by rw [hε]; field_simp; ring
      _ ≤ (1 - (1 - δ)) / 2 * (N / Real.log N) := by
        have : 0 ≤ (1 - (1 - δ)) / 2 := by linarith
        gcongr
  have hc : a * (N / D + 1) + b * D ^ (a + 1) < (primesIn (1 - δ) 1 N).card := by
    have h4 : ((N / D : ℕ) : ℝ) ≤ N / D := Nat.cast_div_le
    have h5 : (a : ℝ) + b * (D : ℝ) ^ (a + 1) < a * (N / D : ℝ) := by
      rw [← mul_div_assoc, lt_div_iff₀ hD0]
      have h6 : (a + b * (D : ℝ) ^ (a + 1)) * D = a * D + b * (D : ℝ) ^ (a + 2) := by ring
      rw [h6]
      nlinarith [mul_pos hδi hp0]
    have h6 : (a : ℝ) * ((N / D : ℕ) + 1) + b * (D : ℝ) ^ (a + 1) <
        ((primesIn (1 - δ) 1 N).card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h4 ha0.le]
    exact_mod_cast h6
  refine ⟨N, D, h3, hDN, exists_grid h3 (fun p hp => ?_) hc⟩
  have h4 := (mem_Ioc.1 (mem_filter.1 hp).1).2
  rwa [one_mul, Nat.floor_natCast] at h4

/-- The upper bound of Erdős and Selfridge: `a b` primes in a grid have `a + b` multiples. -/
lemma exists_few {α : ℝ} (hα : 2 ≤ α) (hα' : α < 3) {u a b : ℕ} (hu : 0 < u) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : u ≤ b * a) :
    ∃ (P : Finset ℕ) (hP : P.Nonempty), P.card = u ∧ (∀ p ∈ P, p.Prime) ∧
      F P ⌊α * P.max' hP⌋₊ ≤ a + b := by
  set δ : ℝ := (3 - α) / 8 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 / 8 := by rw [hδ]; linarith
  obtain ⟨N, D, hD, hDN, X, Y, hX, hY, hXD, hXY⟩ :=
    exists_prime_grid ha hb hδ0 (by linarith)
  have hinj : Set.InjOn (fun y : ℕ × ℕ => D * y.1 + y.2) (Y ×ˢ X : Finset (ℕ × ℕ)) := by
    rintro ⟨m, x⟩ h1 ⟨n, y⟩ h2 h
    have h3 := hXD x (mem_product.1 h1).2
    have h4 := hXD y (mem_product.1 h2).2
    simp only at h
    have h5 : (D * m + x) / D = (D * n + y) / D := by rw [h]
    have h6 : (D * m + x) % D = (D * n + y) % D := by rw [h]
    rw [Nat.mul_add_div hD, Nat.mul_add_div hD, Nat.div_eq_of_lt h3, Nat.div_eq_of_lt h4] at h5
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h6
    exact Prod.ext h5 h6
  obtain ⟨P, hPs, hPc⟩ := exists_subset_card_eq (s := (Y ×ˢ X).image fun y => D * y.1 + y.2)
    (n := u) (by rw [card_image_of_injOn hinj, card_product, hX, hY]; exact hab)
  have hne : P.Nonempty := card_pos.1 (by omega)
  have hmem : ∀ p ∈ P, p % D ∈ X ∧ p / D ∈ Y ∧ p ∈ primesIn (1 - δ) 1 N := by
    intro p hp
    obtain ⟨⟨m, x⟩, h1, rfl⟩ := mem_image.1 (hPs hp)
    obtain ⟨h2, h3⟩ := mem_product.1 h1
    have h4 := hXD x h3
    refine ⟨?_, ?_, hXY m h2 x h3⟩
    · show (D * m + x) % D ∈ X
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h4]
      exact h3
    · show (D * m + x) / D ∈ Y
      rw [Nat.mul_add_div hD, Nat.div_eq_of_lt h4, add_zero]
      exact h2
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 (hmem p hp).2.2).2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hnn : (0 : ℝ) ≤ (1 - δ) * N := mul_nonneg (by linarith) hN0
  have hle : ∀ p ∈ P, p ≤ N := by
    intro p hp
    have h4 := (mem_Ioc.1 (mem_filter.1 (hmem p hp).2.2).1).2
    rwa [one_mul, Nat.floor_natCast] at h4
  refine ⟨P, hne, hPc, hprime, ?_⟩
  rw [← hX, ← hY]
  refine F_le_grid (D := D) (B := ⌊(1 - δ) * N⌋₊) hprime (fun p hp => (hmem p hp).1)
    (fun p hp => (hmem p hp).2.1) hD ?_
    (fun p hp => (mem_Ioc.1 (mem_filter.1 (hmem p hp).2.2).1).1.le) ?_
  · refine Nat.le_floor (hDN.trans ?_)
    gcongr
    linarith
  · intro p hp
    have h1 := (Nat.floor_lt hnn).1 (mem_Ioc.1 (mem_filter.1 (hmem p hp).2.2).1).1
    have h2 := Nat.lt_floor_add_one ((1 - δ) * (N : ℝ))
    have h3 : ((⌊α * (P.max' hne : ℕ)⌋₊ : ℕ) : ℝ) ≤ α * N := by
      refine (Nat.floor_le (by positivity)).trans ?_
      have h4 : ((P.max' hne : ℕ) : ℝ) ≤ N := by exact_mod_cast hle _ (P.max'_mem hne)
      gcongr
    have h4 : α * N = 3 * N - 8 * (δ * N) := by rw [hδ]; ring
    have h5 : ((⌊α * (P.max' hne : ℕ)⌋₊ : ℕ) : ℝ) + D < ⌊(1 - δ) * (N : ℝ)⌋₊ + 2 * p := by
      nlinarith
    exact_mod_cast h5

/-- The lower bound of Erdős and Selfridge. The proof is the one of `erdos_1143.variants.lower` in
formal-conjectures: each modulus is the difference of a multiple in the left part of the interval
and the next one. -/
lemma four_mul_card_le {P : Finset ℕ} {k M : ℕ} (hP : ∀ p ∈ P, 0 < p ∧ p ≤ M) (hk : 2 * M ≤ k) :
    4 * P.card ≤ F P k ^ 2 := by
  obtain ⟨a, ha⟩ := Nat.sInf_mem (s := Set.range fun a ↦ (multiples P a k).card)
    (Set.range_nonempty _)
  change (multiples P a k).card = F P k at ha
  rw [← ha]
  set S := multiples P a k
  have h1 : P.card ≤ ((S.filter (· ≤ a + M)) ×ˢ (S.filter (¬ · ≤ a + M))).card := by
    refine card_le_card_of_injOn
      (fun p ↦ (a + M - (a + M) % p, a + M - (a + M) % p + p)) ?_ ?_
    · intro p hp
      obtain ⟨hpos, hle⟩ := hP p hp
      have hmod := Nat.mod_lt (a + M) hpos
      have hdiv : p ∣ a + M - (a + M) % p := Nat.dvd_sub_mod _
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, p, hp, hdiv⟩, ?_⟩,
        mem_filter.2 ⟨mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, p, hp, hdiv.add (dvd_refl p)⟩, ?_⟩⟩ <;>
      dsimp only <;> omega
    · intro p _ q _ h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      dsimp only at hx hy
      omega
  have h2 : (S.filter (· ≤ a + M)).card + (S.filter (¬ · ≤ a + M)).card = S.card :=
    card_filter_add_card_filter_not (· ≤ a + M)
  rw [card_product] at h1
  rw [← h2]
  nlinarith [sq_nonneg (((S.filter (· ≤ a + M)).card : ℤ) - (S.filter (¬ · ≤ a + M)).card),
    four_mul_le_sq_add (S.filter (· ≤ a + M)).card (S.filter (¬ · ≤ a + M)).card]

/-- The theorem of Erdős and Selfridge for ratios in `[2, 3)`. -/
theorem short (α : ℝ) (hα : 2 ≤ α) (hα' : α < 3) (u : ℕ) (hu : 0 < u) :
    extremal α u = ⌈2 * Real.sqrt u⌉₊ := by
  set s := ⌈2 * Real.sqrt u⌉₊ with hs
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hsq : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu1
  have h1 : 2 * Real.sqrt u ≤ s := Nat.le_ceil _
  have h2 : 4 * u ≤ s * s := by
    have h3 : (4 : ℝ) * u ≤ s * s := by
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
    exact_mod_cast h3
  have h3 : 2 ≤ s := by
    have : (2 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  obtain ⟨a, b, ha, hb, hsum, hab⟩ : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = s ∧ u ≤ b * a := by
    rcases Nat.even_or_odd' s with ⟨c, hc | hc⟩
    · exact ⟨c, c, by omega, by omega, by omega, by rw [hc] at h2; nlinarith⟩
    · refine ⟨c, c + 1, by omega, by omega, by omega, ?_⟩
      rw [hc] at h2
      have h4 : (2 * c + 1) * (2 * c + 1) = 4 * ((c + 1) * c) + 1 := by ring
      omega
  obtain ⟨P, hne, hPc, hprime, hF⟩ := exists_few hα hα' hu ha hb hab
  refine le_antisymm ?_ ?_
  · refine le_trans (Nat.sInf_le (s := {t | ∃ (P : Finset ℕ) (hP : P.Nonempty),
      P.card = u ∧ (∀ p ∈ P, p.Prime) ∧ F P ⌊α * P.max' hP⌋₊ = t}) ⟨P, hne, hPc, hprime, rfl⟩) ?_
    rw [← hsum]
    exact hF
  · obtain ⟨Q, hQ, hQc, hQp, hQF⟩ := Nat.sInf_mem (s := {t | ∃ (P : Finset ℕ) (hP : P.Nonempty),
      P.card = u ∧ (∀ p ∈ P, p.Prime) ∧ F P ⌊α * P.max' hP⌋₊ = t}) ⟨_, P, hne, hPc, hprime, rfl⟩
    change F Q ⌊α * (Q.max' hQ : ℕ)⌋₊ = extremal α u at hQF
    have h4 := four_mul_card_le (P := Q) (k := ⌊α * (Q.max' hQ : ℕ)⌋₊) (M := Q.max' hQ)
      (fun p hp => ⟨(hQp p hp).pos, Q.le_max' p hp⟩)
      (Nat.le_floor (by push_cast; gcongr))
    rw [hQc, hQF] at h4
    have h5 : (4 : ℝ) * u ≤ (extremal α u : ℝ) ^ 2 := by exact_mod_cast h4
    refine Nat.ceil_le.2 ?_
    have h6 : Real.sqrt u ≤ (extremal α u : ℝ) / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rw [div_pow]; linarith⟩
    linarith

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
  refine F_le_of_class hP (a := a) (fun p hp => ⟨(Nat.zero_le _).trans_lt (ha1 p), ?_⟩)
    (fun p hp j hj => ?_)
  · have h1 := hlow p hp
    have h2 := hup p hp
    have h3 := ha2 p
    rw [Nat.succ_mul] at h2
    omega
  · have h1 := hlow p hp
    have h4 := ha1 p
    have hjr : j < r := by
      by_contra h
      have h3 : r * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
      omega
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, j, hjr, ha3 p j hjr⟩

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
For $2\leq\alpha<3$, the minimum over all sets of $u$ primes is $\lceil 2\sqrt{u}\rceil$.
Erdős and Selfridge proved the square case in [Er78, Theorem 1]. The same construction uses a
rectangular array of primes for general $u$ [Pl26]. The array can also be obtained from an
arithmetic progression of primes [GrTa08].
-/
theorem erdos_1143.variants.short (α : ℝ) (hα : 2 ≤ α) (hα' : α < 3)
    (u : ℕ) (hu : 0 < u) : extremal α u = ⌈2 * Real.sqrt u⌉₊ := by
  exact FewMultiples.short α hα hα' u hu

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
