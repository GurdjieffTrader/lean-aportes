/-
Copyright 2025 The Formal Conjectures Authors.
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

public import LeanAportes.ErdosHall.Scales

@[expose] public section

/-! # The theorem of Erdős and Hall for Erdős problem 144

The statement `erdos_144.variants.erdos_hall` of `Challenge.lean`, over the same definitions: for
`β > log 3 - 1` the integers `n` with two divisors `d₁ < d₂ < d₁ (1 + (log n)^(-β))` have density
`0`. The integers `n ≤ √N` are few; an integer `√N < n < N` of the set is a multiple of `a b` with
`a < b ≤ a + ηa`, `η = (log N / 2)^(-β)` (`hasPair_of_mem`), and these are counted by
`card_hasPair_le` of `Scales.lean` with `J > 2/γ` scales and `c = γ / log 3`,
`γ = (β - log 3 + 1)/3`.

The definitions `Set.partialDensity` and `Set.HasDensity`
(FormalConjecturesForMathlib/Data/Set/Density.lean), the definition `veryCloseDivisorSet` and the
statement `erdos_144.variants.erdos_hall` (FormalConjectures/ErdosProblems/144.lean) are copied
verbatim from google-deepmind/formal-conjectures (commit 2a9167609), without the `@[category]`
attribute.

* [ErHa79] P. Erdős and R. R. Hall, *The propinquity of divisors*. Bull. London Math. Soc. 11
  (1979), 304--307.
* [erdosproblems.com/144](https://www.erdosproblems.com/144) -/

open Filter

open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos144

/-- The set of integers `n` having two divisors `d₁ < d₂ < d₁ (1 + (log n)^(-β))`. -/
def veryCloseDivisorSet (β : ℝ) : Set ℕ :=
  {n | ∃ d₁ d₂ : ℕ, d₁ ∣ n ∧ d₂ ∣ n ∧ d₁ < d₂ ∧
    (d₂ : ℝ) < d₁ * (1 + Real.log n ^ (-β))}

end Erdos144

namespace LeanAportes.ErdosHall

open Finset

/-- An integer `n > √N` of the set is a multiple of `a b` with `a < b ≤ a + ηa`,
`η = (log N / 2)^(-β)`: take `a = d₁/g`, `b = d₂/g` with `g = gcd(d₁, d₂)`. -/
lemma hasPair_of_mem {β : ℝ} (hβ : 0 < β) {N n : ℕ} (hn : n ∈ Erdos144.veryCloseDivisorSet β)
    (hnN : n < N) (hsq : Nat.sqrt N < n) :
    n ∈ (Ioc 0 N).filter (HasPair 0 N ((Real.log N / 2) ^ (-β))) := by
  obtain ⟨d₁, d₂, h1, h2, hlt, hclose⟩ := hn
  have hn0 : 0 < n := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsq' : N < n * n :=
    (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul (Nat.succ_le_of_lt hsq) (Nat.succ_le_of_lt hsq))
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hlogn : Real.log N / 2 ≤ Real.log n := by
    have h : (N : ℝ) ≤ n * n := by exact_mod_cast hsq'.le
    have := Real.log_le_log hNpos h
    rw [Real.log_mul hn0' hn0'] at this
    linarith
  have hη : Real.log n ^ (-β) ≤ (Real.log N / 2) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hlogn (by linarith)
  have hd1 : 0 < d₁ := Nat.pos_of_dvd_of_pos h1 hn0
  obtain ⟨g, a, b, hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left d₂ hd1)
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hd1)
  have hab : a < b := Nat.lt_of_mul_lt_mul_right hlt
  have hab_dvd : a * b ∣ n := by
    have hl : Nat.lcm (a * g) (b * g) ∣ n := Nat.lcm_dvd h1 h2
    rw [Nat.lcm_mul_right, hcop.lcm_eq_mul] at hl
    exact (Dvd.intro g rfl).trans hl
  have hclose' : (b : ℝ) < a * (1 + (Real.log N / 2) ^ (-β)) := by
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    push_cast at hclose
    have : (b : ℝ) * g < a * (1 + (Real.log N / 2) ^ (-β)) * g :=
      calc (b : ℝ) * g < a * g * (1 + Real.log n ^ (-β)) := hclose
        _ ≤ a * g * (1 + (Real.log N / 2) ^ (-β)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = a * (1 + (Real.log N / 2) ^ (-β)) * g := by ring
    exact lt_of_mul_lt_mul_right this hg'.le
  refine mem_filter.2 ⟨mem_Ioc.2 ⟨hn0, hnN.le⟩, a, mem_Ioc.2 ⟨ha, ?_⟩, b,
    mem_Ioc.2 ⟨hab, ?_⟩, hab_dvd⟩
  · have := Nat.le_of_dvd hn0 ((Nat.dvd_mul_right a b).trans hab_dvd)
    omega
  · have : b - a ≤ ⌊(Real.log N / 2) ^ (-β) * a⌋₊ := Nat.le_floor (by
      rw [Nat.cast_sub hab.le]; linarith)
    omega

/-- The count below `N`. -/
lemma ncard_le {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {J : ℕ} (hJ : 1 ≤ J) {s : ℝ}
    (hs : 2 ≤ s) {N : ℕ} (hN1 : 1 ≤ N) (hN : s ^ J = Real.log N)
    (hH : (20 + β) * (J * Real.log s) + 20 * mertensC + 20 ≤ s) :
    ((Erdos144.veryCloseDivisorSet β ∩ Set.Iio N).ncard : ℝ) ≤
      2 * √(N : ℝ) + N * bound β c J (Real.log N) := by
  classical
  have hsub : Erdos144.veryCloseDivisorSet β ∩ Set.Iio N ⊆
      ((range (Nat.sqrt N + 1) ∪ (Ioc 0 N).filter (HasPair 0 N ((Real.log N / 2) ^ (-β))) :
        Finset ℕ) : Set ℕ) := by
    rintro n ⟨hS, hlt⟩
    rw [Set.mem_Iio] at hlt
    rw [coe_union, Set.mem_union, mem_coe, mem_coe]
    by_cases h : n ≤ Nat.sqrt N
    · exact Or.inl (mem_range.2 (by omega))
    · exact Or.inr (hasPair_of_mem hβ hS hlt (by omega))
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at h1
  have h2 := h1.trans (card_union_le _ _)
  rw [card_range] at h2
  have h3 := card_hasPair_le hβ hc hJ hs hN1 hN hH
  have h4 : (Nat.sqrt N : ℝ) + 1 ≤ 2 * √(N : ℝ) := by
    have hs1 : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast Nat.sqrt_le' N)
    have hs2 : (1 : ℝ) ≤ √(N : ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).2 (by norm_num; exact_mod_cast hN1)
    linarith
  calc ((Erdos144.veryCloseDivisorSet β ∩ Set.Iio N).ncard : ℝ)
      ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) +
          (((Ioc 0 N).filter (HasPair 0 N ((Real.log N / 2) ^ (-β)))).card : ℝ) := by
        exact_mod_cast h2
    _ ≤ _ := by push_cast; linarith

lemma partialDensity_eq (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
  have hIio : (Set.Iio N).ncard = N := by
    rw [show Set.Iio N = ((range N : Finset ℕ) : Set ℕ) by ext; simp, Set.ncard_coe_finset,
      card_range]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hIio]

/-- The bound tends to `0` when `1/J < β` and `log 3 - 1 + 2/J + c log 3 < β`. -/
lemma tendsto_bound {β c : ℝ} (hc : 0 < c) {J : ℕ} (hJβ : (J : ℝ)⁻¹ < β)
    (hA : Real.log 3 - 1 + 2 / J + Real.log 3 * c < β) :
    Tendsto (bound β c J) atTop (𝓝 0) := by
  set A := Real.log 3 - 1 + 2 / J + Real.log 3 * c with hAdef
  have hβ : 0 < β := lt_of_le_of_lt (by positivity) hJβ
  have hL := tendsto_rpow_neg_atTop hβ
  have hL2 := tendsto_rpow_neg_atTop (by linarith : 0 < β - (J : ℝ)⁻¹)
  have hL3 := tendsto_rpow_neg_atTop (by linarith : 0 < β - A)
  have hl : Tendsto (fun L : ℝ ↦ (Real.log L)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim := (tendsto_const_nhds (x := (2 : ℝ) ^ β)).mul (hL.add hL2) |>.add
    ((tendsto_const_nhds (x := ((J - 1 : ℕ) : ℝ))).mul
      ((((tendsto_const_nhds (x := 32 * (2 : ℝ) ^ β * Real.exp (mertensC + 3))).mul hL3).add
        ((tendsto_const_nhds (x := 12 / c ^ 2)).mul
          (hl.add ((tendsto_const_nhds (x := mertensC)).mul (hl.pow 2))))).add
        ((tendsto_const_nhds (x := 2 / c)).mul hl)))
  simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL1
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hc' := hc.ne'
  have hlogL' := hlogL.ne'
  have e1 : (L / 2) ^ (-β) = 2 ^ β * L ^ (-β) := by
    rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have e2 : L ^ (-(β - (J : ℝ)⁻¹)) = L ^ (-β) * L ^ ((J : ℝ)⁻¹) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have e3 : Real.exp (A * Real.log L + mertensC + 3) = Real.exp (mertensC + 3) * L ^ A := by
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_add]; congr 1; ring
  have e4 : L ^ (-(β - A)) = L ^ (-β) * L ^ A := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  simp only [bound, ← hAdef]
  rw [e1, e2, e3, e4]
  field_simp

end LeanAportes.ErdosHall

namespace Erdos144

open LeanAportes.ErdosHall

/--
Erdős–Hall [ErHa79]: if $\beta > \log 3 - 1$, the set of $n$ with divisors
$d_1 < d_2 < d_1 (1 + (\log n)^{-\beta})$ has density $0$.
-/
theorem erdos_144.variants.erdos_hall (β : ℝ) (hβ : Real.log 3 - 1 < β) :
    (veryCloseDivisorSet β).HasDensity 0 := by
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  have hβ0 : 0 < β := by linarith
  set γ := (β - (Real.log 3 - 1)) / 3 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  set J := ⌈2 / γ⌉₊ + 1 with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJγ : 2 / (J : ℝ) < γ := by
    have h1 : 2 / γ ≤ (⌈2 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (J : ℝ) = ⌈2 / γ⌉₊ + 1 := by rw [hJdef]; push_cast; ring
    rw [div_lt_iff₀ hJpos]
    rw [div_le_iff₀ hγ] at h1
    nlinarith
  set c := γ / Real.log 3 with hcdef
  have hc : 0 < c := div_pos hγ (by linarith)
  have hc3 : Real.log 3 * c = γ := by rw [hcdef]; field_simp
  have hJβ : (J : ℝ)⁻¹ < β := by
    have : (J : ℝ)⁻¹ = 2 / J / 2 := by field_simp
    rw [this]; linarith
  have hA : Real.log 3 - 1 + 2 / J + Real.log 3 * c < β := by rw [hc3]; linarith
  -- the parameter `s = (log N)^(1/J)` is eventually large
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsN : Tendsto (fun N : ℕ ↦ Real.log N ^ ((J : ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 hJpos)).comp hlogN
  set A' := (20 + β) * J with hA'
  set B' := 20 * mertensC + 20 with hB'
  have hA'0 : 0 ≤ A' := by positivity
  have hB'0 : 0 ≤ B' := by have := mertensC_pos; rw [hB']; positivity
  have key : ∀ᶠ N : ℕ in atTop, (veryCloseDivisorSet β).partialDensity Set.univ N ≤
      2 / √(N : ℝ) + bound β c J (Real.log N) := by
    filter_upwards [hsN.eventually_ge_atTop (max 2 ((2 * A' + B') ^ 2)), eventually_ge_atTop 1]
      with N hsN' hN1
    set s := Real.log N ^ ((J : ℝ)⁻¹) with hsdef
    have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hsN'
    have hs0 : 0 ≤ s := by linarith
    have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have hN : s ^ J = Real.log N := Real.rpow_inv_natCast_pow hlog0 (by omega)
    have hsq : 2 * A' + B' ≤ √s :=
      (Real.le_sqrt (by positivity) hs0).2 (le_trans (le_max_right _ _) hsN')
    have hsq1 : 1 ≤ √s := (Real.le_sqrt (by norm_num) hs0).2 (by norm_num; linarith)
    have hlogs : Real.log s ≤ 2 * √s := by
      have := Real.log_le_rpow_div hs0 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at this
      linarith
    have hss : √s * √s = s := Real.mul_self_sqrt hs0
    have hH : (20 + β) * (J * Real.log s) + 20 * mertensC + 20 ≤ s := by
      have e : (20 + β) * (J * Real.log s) = A' * Real.log s := by rw [hA']; ring
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left hlogs hA'0
      have h2 := mul_le_mul_of_nonneg_left hsq1 hB'0
      have h3 := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ √s)
      linarith
    have hcount := ncard_le hβ0 hc hJ1 hs2 hN1 hN hH
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsqN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
    have hsqN2 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNpos.le
    rw [partialDensity_eq, div_le_iff₀ hNpos]
    have e : (2 / √(N : ℝ) + bound β c J (Real.log N)) * N =
        2 * √(N : ℝ) + N * bound β c J (Real.log N) := by
      field_simp
      linarith
    linarith
  have hup : Tendsto (fun N : ℕ ↦ 2 / √(N : ℝ) + bound β c J (Real.log N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 / √(N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_bound hc hJβ hA).comp hlogN
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) key

end Erdos144
