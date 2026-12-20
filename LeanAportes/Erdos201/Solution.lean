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

public import Mathlib

@[expose] public section

/-! The definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`,
`Erdos201.R` and `Erdos201.G` and the statement `Erdos201.erdos_201.variants.comparison` are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean and
FormalConjectures/ErdosProblems/201.lean, without the `@[category]` attribute.

* [KSS75] Komlós, J., Sulyok, M. and Szemerédi, E., *Linear problems in combinatorial number theory*.
  Acta Math. Acad. Sci. Hungar. 26 (1975), 113-121. -/

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- We say that a set `s` is free of arithmetic progressions of length `l` if `s` contains no
non-trivial arithmetic progressions of length `l`. Written as `Set.IsAPOfLengthFree s l`. --/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

/--
Define the largest possible size of a subset of a finset `s` that does not contain
any non-trivial `k`-term arithmetic progression.
-/
noncomputable def Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ :=
  open scoped Classical in
  (s.powerset.filter fun t : Finset α ↦ (t : Set α).IsAPOfLengthFree k).sup Finset.card

namespace Erdos201

open Filter
open scoped Topology

/-- $R_k(N)$ is the largest size of a progression-free subset of $\{1,\ldots,N\}$. -/
noncomputable def R (k N : ℕ) : ℕ :=
  (Finset.Icc (1 : ℤ) N).maxAPFreeCard k

/-- $G_k(N)$ is the sharp progression-free subset-size guarantee for arbitrary
sets of $N$ integers. -/
noncomputable def G (k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m}

end Erdos201

/-! Let `A` be a set of `N` integers and `S ⊆ {1, …, N}` without a `k`-term progression. For a large prime `p` and
`t, s` in `ZMod p`, send `x` to `t x + s`, cut `[0, p)` into blocks of length `4 w`, and keep the `x ∈ A` that fall in
the first quarter of a block whose index lies in `S` and are alone in their block. On the kept elements the block index
maps progressions to progressions, and on average at least `#S / 64` elements are kept. -/

namespace Erdos201KSS

open Finset

/-- The index of the block of length `4 * w` that contains the representative of `v`. -/
def blk {p : ℕ} (w : ℕ) (v : ZMod p) : ℕ := v.val / (4 * w)

/-- `v` lies in the first quarter of a block whose index is in `S`. -/
def Good {p : ℕ} (S : Finset ℤ) (w : ℕ) (v : ZMod p) : Prop :=
  ((blk w v : ℕ) : ℤ) ∈ S ∧ v.val % (4 * w) < w

/-- A sequence with zero second differences is an arithmetic progression. -/
lemma linear_of_second_diff {k : ℕ} (f : ℕ → ℤ)
    (h : ∀ n, n + 2 < k → f n - 2 * f (n + 1) + f (n + 2) = 0) :
    ∀ n, n < k → f n = f 0 + n * (f 1 - f 0) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro _; simp
  | one => intro _; push_cast; ring
  | more n h0 h1 =>
    intro hn
    have e0 := h0 (by omega)
    have e1 := h1 (by omega)
    have e2 := h n hn
    push_cast at e0 e1 e2 ⊢
    linear_combination e2 + 2 * e1 - e0

section

variable {p : ℕ} [hp : Fact p.Prime] {N w : ℕ} {S : Finset ℤ}

omit hp in
lemma good_val (hS : S ⊆ Icc 1 (N : ℤ)) (hw : 0 < w) (hwp : 16 * N * w ≤ p) {v : ZMod p}
    (hv : Good S w v) : 2 * v.val < p := by
  have h1 := mem_Icc.1 (hS hv.1)
  have h2 : blk w v ≤ N := by exact_mod_cast h1.2
  have h3 : 1 ≤ N := by have : (1 : ℤ) ≤ N := h1.1.trans h1.2; exact_mod_cast this
  have h4 := Nat.div_add_mod v.val (4 * w)
  have h5 := hv.2
  change blk w v ≤ N at h2
  unfold blk at h2
  have h6 : 4 * w * (v.val / (4 * w)) ≤ 4 * w * N := Nat.mul_le_mul_left _ h2
  nlinarith

/-- On good values the block index respects the equation `a + c = 2 b`. -/
lemma blk_second_diff (hS : S ⊆ Icc 1 (N : ℤ)) (hw : 0 < w) (hwp : 16 * N * w ≤ p)
    {a b c : ZMod p} (ha : Good S w a) (hb : Good S w b) (hc : Good S w c)
    (h : a - 2 * b + c = 0) : (blk w a : ℤ) - 2 * blk w b + blk w c = 0 := by
  have a1 := good_val hS hw hwp ha
  have b1 := good_val hS hw hwp hb
  have c1 := good_val hS hw hwp hc
  have hz : ((a.val : ℤ) - 2 * b.val + c.val) = 0 := by
    have hd : (p : ℤ) ∣ (a.val : ℤ) - 2 * b.val + c.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa using h
    exact Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  have a2 := Nat.div_add_mod a.val (4 * w)
  have b2 := Nat.div_add_mod b.val (4 * w)
  have c2 := Nat.div_add_mod c.val (4 * w)
  have a3 := ha.2
  have b3 := hb.2
  have c3 := hc.2
  change 4 * w * blk w a + _ = _ at a2
  change 4 * w * blk w b + _ = _ at b2
  change 4 * w * blk w c + _ = _ at c2
  zify at a2 b2 c2 a3 b3 c3 hw
  have a4 : (0 : ℤ) ≤ (a.val : ℤ) % (4 * w) := Int.emod_nonneg _ (by omega)
  have b4 : (0 : ℤ) ≤ (b.val : ℤ) % (4 * w) := Int.emod_nonneg _ (by omega)
  have c4 : (0 : ℤ) ≤ (c.val : ℤ) % (4 * w) := Int.emod_nonneg _ (by omega)
  set e : ℤ := (blk w a : ℤ) - 2 * blk w b + blk w c with he
  have key : 4 * (w : ℤ) * e = -((a.val : ℤ) % (4 * w) - 2 * ((b.val : ℤ) % (4 * w))
      + (c.val : ℤ) % (4 * w)) := by
    rw [he]; linear_combination hz + a2 - 2 * b2 + c2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · nlinarith
  · nlinarith

open Classical in
lemma card_good (hS : S ⊆ Icc 1 (N : ℤ)) (hwp : 16 * N * w ≤ p) :
    #S * w ≤ #{v : ZMod p | Good S w v} := by
  have e : #(S ×ˢ range w) = #S * w := by rw [card_product, card_range]
  rw [← e]
  refine card_le_card_of_injOn (fun z => ((4 * w * z.1.toNat + z.2 : ℕ) : ZMod p)) ?_ ?_
  · rintro ⟨m, r⟩ hz
    obtain ⟨hm, hr⟩ := mem_product.1 (mem_coe.1 hz)
    simp only at hm hr
    have hr := mem_range.1 hr
    have h1 := mem_Icc.1 (hS hm)
    have hN : m.toNat ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    have h3 : 4 * w * m.toNat ≤ 4 * w * N := Nat.mul_le_mul_left _ hN
    have hv : ((4 * w * m.toNat + r : ℕ) : ZMod p).val = 4 * w * m.toNat + r :=
      ZMod.val_cast_of_lt (by nlinarith)
    have hd : (4 * w * m.toNat + r) / (4 * w) = m.toNat := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (4 * w * m.toNat + r) % (4 * w) = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, And.intro ?_ ?_⟩)
    · simp only [blk, hv, hd]
      rwa [Int.toNat_of_nonneg (by omega)]
    · simp only [hv, hmod]
      exact hr
  · rintro ⟨m, r⟩ hz ⟨m', r'⟩ hz' h
    obtain ⟨hm, hr⟩ := mem_product.1 (mem_coe.1 hz)
    obtain ⟨hm', hr'⟩ := mem_product.1 (mem_coe.1 hz')
    simp only at hm hr hm' hr' h
    have hr := mem_range.1 hr
    have hr' := mem_range.1 hr'
    have h1 := mem_Icc.1 (hS hm)
    have h1' := mem_Icc.1 (hS hm')
    have h3 : 4 * w * m.toNat ≤ 4 * w * N := Nat.mul_le_mul_left _ (by omega)
    have h3' : 4 * w * m'.toNat ≤ 4 * w * N := Nat.mul_le_mul_left _ (by omega)
    have hN1 : 1 ≤ N := by omega
    have hv := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt (by nlinarith), ZMod.val_cast_of_lt (by nlinarith)] at hv
    have hd := congrArg (· / (4 * w)) hv
    have hmod := congrArg (· % (4 * w)) hv
    simp only [Nat.mul_add_div (show 4 * w > 0 by omega), Nat.mul_add_mod,
      Nat.div_eq_of_lt (show r < 4 * w by omega), Nat.div_eq_of_lt (show r' < 4 * w by omega),
      Nat.mod_eq_of_lt (show r < 4 * w by omega), Nat.mod_eq_of_lt (show r' < 4 * w by omega)]
      at hd hmod
    exact Prod.ext (by simp only; omega) hmod

open Classical in
lemma card_pairs : #{z : ZMod p × ZMod p | Good S w z.1 ∧ Good S w z.2 ∧ blk w z.1 = blk w z.2}
    ≤ #S * w * w := by
  have e : #((S ×ˢ range w) ×ˢ range w) = #S * w * w := by simp only [card_product, card_range]
  rw [← e]
  refine card_le_card_of_injOn
    (fun z => (((blk w z.1 : ℤ), z.1.val % (4 * w)), z.2.val % (4 * w))) ?_ ?_
  · rintro ⟨u, v⟩ hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
    exact ⟨⟨hz.1.1, hz.1.2⟩, hz.2.1.2⟩
  · rintro ⟨u, v⟩ hz ⟨u', v'⟩ hz' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hz'
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 : blk w v = blk w v' := by rw [← hz.2.2, h1, hz'.2.2]
    refine Prod.ext (ZMod.val_injective p ?_) (ZMod.val_injective p ?_)
    · rw [← Nat.div_add_mod u.val (4 * w), ← Nat.div_add_mod u'.val (4 * w), h2]
      change 4 * w * blk w u + _ = 4 * w * blk w u' + _
      rw [h1]
    · rw [← Nat.div_add_mod v.val (4 * w), ← Nat.div_add_mod v'.val (4 * w), h3]
      change 4 * w * blk w v + _ = 4 * w * blk w v' + _
      rw [h4]

/-- The affine map `x ↦ t x + s` modulo `p`. -/
def aff (z : ZMod p × ZMod p) (x : ℤ) : ZMod p := z.1 * x + z.2

open Classical in
lemma count_one (x : ℤ) :
    #{z : ZMod p × ZMod p | Good S w (aff z x)} = p * #{v : ZMod p | Good S w v} := by
  have : #(univ ×ˢ ({v : ZMod p | Good S w v} : Finset (ZMod p)) : Finset (ZMod p × ZMod p))
      = p * #{v : ZMod p | Good S w v} := by
    rw [card_product, card_univ, ZMod.card]
  rw [← this]
  refine card_nbij' (fun z => (z.1, aff z x)) (fun z => (z.1, z.2 - z.1 * x)) ?_ ?_ ?_ ?_
  · intro z hz; simpa using hz
  · intro z hz
    have h : Good S w z.2 := by simpa using hz
    have h' : aff (z.1, z.2 - z.1 * x) x = z.2 := by simp [aff]
    simpa [h'] using h
  · intro z _; simp [aff]
  · intro z _; simp [aff]

open Classical in
lemma count_two {x y : ℤ} (hxy : ((x - y : ℤ) : ZMod p) ≠ 0) :
    #{z : ZMod p × ZMod p | Good S w (aff z x) ∧ Good S w (aff z y) ∧
      blk w (aff z x) = blk w (aff z y)} ≤ #S * w * w := by
  refine le_trans ?_ (card_pairs (p := p))
  refine card_le_card_of_injOn (fun z => (aff z x, aff z y)) ?_ ?_
  · intro z hz; simpa using hz
  · rintro ⟨t, s⟩ _ ⟨t', s'⟩ _ h
    simp only [aff, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    push_cast at hxy
    have h3 : (t - t') * ((x : ZMod p) - y) = 0 := by linear_combination h1 - h2
    have h4 : t = t' := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hxy)
    subst h4
    exact Prod.ext rfl (add_left_cancel h1)

end

/-- Every set of `N` integers contains a progression-free set at least `1 / 64` times as large as any
progression-free subset of `{1, …, N}`. -/
lemma extract {k N : ℕ} (hN : 1 ≤ N) {A S : Finset ℤ} (hA : #A = N) (hS : S ⊆ Icc 1 (N : ℤ))
    (hfree : (S : Set ℤ).IsAPOfLengthFree k) :
    ∃ B ⊆ A, (B : Set ℤ).IsAPOfLengthFree k ∧ #S ≤ 64 * #B := by
  classical
  obtain ⟨p, hpge, hprime⟩ := Nat.exists_infinite_primes (32 * N + 2 * ∑ x ∈ A, x.natAbs + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨w, hw⟩ : ∃ w, w = p / (16 * N) := ⟨_, rfl⟩
  have hw1 : 16 * N * w ≤ p := hw ▸ Nat.mul_div_le p (16 * N)
  have hw2 : p < 16 * N * (w + 1) := by
    rw [hw]; exact Nat.lt_mul_div_succ p (by omega)
  have hw0 : 2 ≤ w := by
    by_contra hlt
    have : 16 * N * (w + 1) ≤ 16 * N * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ((x - y : ℤ) : ZMod p) ≠ 0 := by
    intro x hx y hy hxy h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hx' := single_le_sum (f := fun x : ℤ => x.natAbs) (fun _ _ => Nat.zero_le _) hx
    have hy' := single_le_sum (f := fun x : ℤ => x.natAbs) (fun _ _ => Nat.zero_le _) hy
    have := Int.eq_zero_of_abs_lt_dvd h0 (by rw [abs_lt]; constructor <;> omega)
    omega
  let g : ZMod p × ZMod p → Finset ℤ := fun z => {x ∈ A | Good S w (aff z x)}
  let c : ZMod p × ZMod p → Finset (ℤ × ℤ) := fun z => {q ∈ A.offDiag |
    Good S w (aff z q.1) ∧ Good S w (aff z q.2) ∧ blk w (aff z q.1) = blk w (aff z q.2)}
  have hg : N * (p * (#S * w)) ≤ ∑ z, #(g z) := by
    have : ∑ z, #(g z) = ∑ x ∈ A, #{z : ZMod p × ZMod p | Good S w (aff z x)} := by
      simp only [g, card_filter]; exact sum_comm
    rw [this, ← hA, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => by
      rw [count_one]; exact Nat.mul_le_mul_left _ (card_good (hA ▸ hS) (hA ▸ hw1))
  have hc : ∑ z, #(c z) ≤ N * N * (#S * w * w) := by
    have : ∑ z, #(c z) = ∑ q ∈ A.offDiag, #{z : ZMod p × ZMod p | Good S w (aff z q.1) ∧
        Good S w (aff z q.2) ∧ blk w (aff z q.1) = blk w (aff z q.2)} := by
      simp only [c, card_filter]; exact sum_comm
    rw [this]
    calc _ ≤ ∑ _q ∈ A.offDiag, #S * w * w := sum_le_sum fun q hq => by
          obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hq
          exact count_two (hdist _ h1 _ h2 h3)
      _ = #A.offDiag * (#S * w * w) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [offDiag_card, hA]; exact Nat.sub_le _ _)
  obtain ⟨z, -, hz⟩ : ∃ z ∈ (univ : Finset (ZMod p × ZMod p)),
      (#S : ℝ) / 64 ≤ (#(g z) : ℝ) - #(c z) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    have hg' : (N : ℝ) * (p * (#S * w)) ≤ ∑ z, (#(g z) : ℝ) := by exact_mod_cast hg
    have hc' : ∑ z, (#(c z) : ℝ) ≤ N * N * (#S * w * w) := by exact_mod_cast hc
    have e1 : 16 * ((N : ℝ) * w) ≤ p := by
      have : ((16 * N * w : ℕ) : ℝ) ≤ p := by exact_mod_cast hw1
      push_cast at this; linarith
    have e2 : (p : ℝ) ≤ 32 * ((N : ℝ) * w) := by
      have h1 : p ≤ 32 * (N * w) := by
        have : 16 * N * (w + 1) ≤ 16 * N * (2 * w) := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      exact_mod_cast h1
    set a : ℝ := (N : ℝ) * w with ha
    have hs : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have key : (p : ℝ) * p / 64 ≤ a * p - a * a := by nlinarith
    push_cast
    calc (p : ℝ) * p * (#S / 64) = #S * (p * p / 64) := by ring
      _ ≤ #S * (a * p - a * a) := mul_le_mul_of_nonneg_left key hs
      _ = (N : ℝ) * (p * (#S * w)) - N * N * (#S * w * w) := by rw [ha]; ring
      _ ≤ _ := by linarith
  let B : Finset ℤ := {x ∈ g z | ∀ y ∈ g z, blk w (aff z x) = blk w (aff z y) → x = y}
  have hBg : B ⊆ g z := filter_subset _ _
  refine ⟨B, hBg.trans (filter_subset _ _), ?_, ?_⟩
  · intro T hT hAP
    by_contra hk
    have hk2 : 2 ≤ k := by
      have : ¬ k ≤ 1 := fun h => hk (by exact_mod_cast h)
      omega
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hmem : ∀ n, n < k → a + n • d ∈ B := fun n hn =>
      mem_coe.1 (hT (by rw [heq]; exact ⟨n, by exact_mod_cast hn, rfl⟩))
    have hgood : ∀ n, n < k → Good S w (aff z (a + n • d)) := fun n hn =>
      (mem_filter.1 (hBg (hmem n hn))).2
    let f : ℕ → ℤ := fun n => (blk w (aff z (a + n • d)) : ℤ)
    have hlin := linear_of_second_diff (k := k) f (fun n hn =>
      blk_second_diff hS (by omega) hw1 (hgood n (by omega)) (hgood (n + 1) (by omega))
        (hgood (n + 2) hn) (by simp only [aff, nsmul_eq_mul]; push_cast; ring))
    have hinj : Set.InjOn (fun x => (blk w (aff z x) : ℤ)) T := by
      intro x hx y hy hxy
      exact (mem_filter.1 (mem_coe.1 (hT hx))).2 y (hBg (mem_coe.1 (hT hy)))
        (Nat.cast_injective (R := ℤ) hxy)
    refine hk (hfree ((fun x => (blk w (aff z x) : ℤ)) '' T) ?_ ⟨f 0, f 1 - f 0, ?_, ?_⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact (mem_filter.1 (hBg (mem_coe.1 (hT hx)))).2.1
    · rw [← hcard]; exact hinj.encard_image
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [heq] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        refine ⟨n, hn, ?_⟩
        rw [nsmul_eq_mul]
        exact (hlin n (by exact_mod_cast hn)).symm
      · rintro ⟨n, hn, rfl⟩
        refine ⟨a + n • d, by rw [heq]; exact ⟨n, hn, rfl⟩, ?_⟩
        rw [nsmul_eq_mul]
        exact hlin n (by exact_mod_cast hn)
  · have h1 : #(g z) ≤ #B + #(c z) := by
      have h2 : #(g z \ B) ≤ #(c z) := by
        have hex : ∀ x ∈ g z \ B, ∃ y ∈ g z, blk w (aff z x) = blk w (aff z y) ∧ x ≠ y := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          by_contra hno
          push Not at hno
          exact hx2 (mem_filter.2 ⟨hx1, hno⟩)
        choose! y hy using hex
        refine card_le_card_of_injOn (fun x => (x, y x)) ?_ (fun x _ x' _ h => (Prod.ext_iff.1 h).1)
        intro x hx
        have hx := mem_coe.1 hx
        obtain ⟨h3, h4, h5⟩ := hy x hx
        obtain ⟨h6, h7⟩ := mem_filter.1 (mem_sdiff.1 hx).1
        obtain ⟨h8, h9⟩ := mem_filter.1 h3
        exact mem_coe.2 (mem_filter.2 ⟨mem_offDiag.2 ⟨h6, h8, h5⟩, h7, h9, h4⟩)
      have := card_sdiff_add_card_eq_card hBg
      omega
    have h1' : (#(g z) : ℝ) ≤ #B + #(c z) := by exact_mod_cast h1
    have : (#S : ℝ) ≤ 64 * #B := by linarith
    exact_mod_cast this

lemma exists_max (k : ℕ) (s : Finset ℤ) :
    ∃ t ⊆ s, (t : Set ℤ).IsAPOfLengthFree k ∧ #t = s.maxAPFreeCard k := by
  classical
  have hne : (s.powerset.filter fun t : Finset ℤ ↦ (t : Set ℤ).IsAPOfLengthFree k).Nonempty := by
    refine ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun t ht hAP => ?_⟩⟩
    have h0 : t = ∅ := Set.subset_empty_iff.1 (by simpa using ht)
    obtain ⟨a, d, hcard, -⟩ := hAP
    have h0 : (k : ℕ∞) = 0 := by rw [← hcard, h0]; simp
    rw [h0]; simp
  obtain ⟨t, ht, h⟩ := exists_mem_eq_sup _ hne Finset.card
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  refine ⟨t, mem_powerset.1 h1, h2, ?_⟩
  rw [← h, Finset.maxAPFreeCard]

/-- The comparison of Komlós, Sulyok and Szemerédi with a constant that does not depend on `k`. -/
theorem R_le_G (k N : ℕ) (hN : 1 ≤ N) : Erdos201.R k N ≤ 64 * Erdos201.G k N := by
  classical
  obtain ⟨A, hA, hG⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m})
    ⟨_, Icc 1 (N : ℤ), by simp, rfl⟩
  obtain ⟨S, hS, hfree, hR⟩ := exists_max k (Icc 1 (N : ℤ))
  obtain ⟨B, hBA, hB, hle⟩ := extract hN hA hS hfree
  have h1 : #B ≤ A.maxAPFreeCard k := by
    unfold Finset.maxAPFreeCard
    exact le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 hBA, hB⟩)
  have h2 : Erdos201.G k N = A.maxAPFreeCard k := hG.symm
  have h3 : Erdos201.R k N = #S := hR.symm
  rw [h2, h3]
  omega

theorem comparison : ∀ k : ℕ, 2 ≤ k →
    (fun N : ℕ => (Erdos201.R k N : ℝ)) =O[Filter.atTop] (fun N : ℕ => (Erdos201.G k N : ℝ)) := by
  intro k _
  refine Asymptotics.IsBigO.of_bound 64 ((Filter.eventually_ge_atTop 1).mono fun N hN => ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast R_le_G k N hN

end Erdos201KSS

namespace Erdos201

open Filter

/-- Komlós, Sulyok, and Szemerédi have shown that $R_k(N)\ll_k G_k(N)$.
-/
theorem erdos_201.variants.comparison :
    ∀ k : ℕ, 2 ≤ k →
      (fun N : ℕ => (R k N : ℝ)) =O[atTop] (fun N : ℕ => (G k N : ℝ)) := by
  exact Erdos201KSS.comparison

end Erdos201

end
