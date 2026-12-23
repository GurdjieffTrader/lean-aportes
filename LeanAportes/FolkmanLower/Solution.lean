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

/-! The definitions `Erdos531.SubsetSumsMonochromatic`, `Erdos531.Forces` and `Erdos531.F` and the
statement `erdos_531.variants.bentw` are copied verbatim from google-deepmind/formal-conjectures
(commit 74ceaac19), FormalConjectures/ErdosProblems/531.lean, without the `@[category]` attribute.

* [BENTW17] J. Balogh, S. Eberhard, B. Narayanan, A. Treglown and A. Z. Wagner, *An improved lower
  bound for Folkman's theorem*, Bull. Lond. Math. Soc. 49 (2017), 745-747, arXiv:1703.02473.

The proof is theirs. Colour the odd numbers arbitrarily and give `2 n` the colour opposite to that
of `n`. If the subset sums of `A` have one colour, they are distinct (`sum_inj`), because two
disjoint subsets with sum `n` give the sum `2 n`. Half of them have the least possible power of
`2`, so they have `2 ^ (k - 1)` distinct odd parts, all with the same colour (`exists_odd_parts`).
Counting the colourings (`card_le`) gives `2 ^ 2 ^ (k - 1) ≤ N ^ k` whenever every colouring of
`{1, …, N}` has a monochromatic set of size `k` (`pow_le_of_forces`).

The number `F k` is an infimum over the `N` with that property, and it would be `0` if there were
none. That some `N` exists is Folkman's theorem (`exists_forces`), deduced here from Hindman's
theorem in Mathlib by compactness. -/

namespace Erdos531

/-- All nonempty subset sums of `A` receive the same colour under `χ`. -/
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

/-- Every two-colouring of $\{1, \ldots, N\}$ has a set $A$ of $k$ positive integers whose nonempty
subset sums all lie in $\{1, \ldots, N\}$ and have the same colour. A colouring of
$\{1, \ldots, N\}$ is given by any `χ : ℕ → Bool`, since only the colours of $1, \ldots, N$ are
used. -/
def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

/-- The two-colour Folkman number $F(k)$, the least $N$ such that `Forces k N` holds. It is well
defined by Folkman's theorem, `erdos_531.variants.folkman`. -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N | Forces k N}

end Erdos531

open Finset Filter Erdos531

namespace FolkmanLower

/-- Whether the exponent of `2` in `n` is even. -/
def par (n : ℕ) : Bool := decide (Even (n.factorization 2))

/-- The colouring given by a set `D` of odd numbers: the colour of `2 ^ s * m`, with `m` odd,
depends on whether `m ∈ D`, and is flipped when `s` is even. -/
def col (D : Finset ℕ) (n : ℕ) : Bool := xor (decide (n / 2 ^ n.factorization 2 ∈ D)) (par n)

lemma factorization_two {s m : ℕ} (hm : Odd m) : (2 ^ s * m).factorization 2 = s := by
  rw [Nat.factorization_mul (by positivity) hm.pos.ne', Nat.Prime.factorization_pow Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]

lemma col_apply (D : Finset ℕ) {s m : ℕ} (hm : Odd m) :
    col D (2 ^ s * m) = xor (decide (m ∈ D)) (decide (Even s)) := by
  rw [col, par, factorization_two hm, Nat.mul_div_cancel_left m (by positivity)]

lemma par_two_mul {n : ℕ} (hn : n ≠ 0) : par (2 * n) ≠ par n := by
  obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [← mul_assoc, ← pow_succ', par, par, factorization_two hm, factorization_two hm]
  by_cases h : Even s <;> simp [Nat.even_add_one, h]

lemma col_two_mul (D : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : col D (2 * n) ≠ col D n := by
  obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [← mul_assoc, ← pow_succ', col_apply D hm, col_apply D hm]
  by_cases h : Even s <;> by_cases h' : m ∈ D <;> simp [Nat.even_add_one, h, h']

/-- If `χ (2 n) ≠ χ n` for all `n > 0`, then the subset sums of a set with monochromatic subset sums
are distinct: two disjoint sets with sum `n` would give the sum `2 n`. -/
lemma sum_inj {χ : ℕ → Bool} (hχ : ∀ n ≠ 0, χ (2 * n) ≠ χ n) {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (h : SubsetSumsMonochromatic χ A) {B C : Finset ℕ} (hB : B ⊆ A) (hC : C ⊆ A)
    (hs : ∑ a ∈ B, a = ∑ a ∈ C, a) : B = C := by
  have hB' : B \ C ⊆ A := sdiff_subset.trans hB
  have hC' : C \ B ⊆ A := sdiff_subset.trans hC
  have e : ∑ a ∈ B \ C, a = ∑ a ∈ C \ B, a := by
    have h1 := sum_inter_add_sum_sdiff B C (fun a => a)
    have h2 := sum_inter_add_sum_sdiff C B (fun a => a)
    rw [inter_comm] at h2
    omega
  have z : ∀ D ⊆ A, ∑ a ∈ D, a = 0 → D = ∅ := by
    intro D hD h0
    by_contra hne
    exact (sum_pos (fun a ha => hA a (hD ha)) (nonempty_iff_ne_empty.2 hne)).ne' h0
  by_cases h0 : ∑ a ∈ B \ C, a = 0
  · exact (sdiff_eq_empty_iff_subset.1 (z _ hB' h0)).antisymm
      (sdiff_eq_empty_iff_subset.1 (z _ hC' (e ▸ h0)))
  · have n1 : (B \ C).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h'
      rw [h', sum_empty] at h0
      exact h0 rfl
    have := h (B \ C ∪ C \ B) (union_subset hB' hC') (B \ C) hB' (n1.mono subset_union_left) n1
    rw [sum_union disjoint_sdiff_sdiff, ← e, ← two_mul] at this
    exact absurd this (hχ _ h0)

/-- Half of the subsets of `A` have a sum with the least possible power of `2`. Their odd parts are
`2 ^ (k - 1)` numbers, and a colouring `col D` that makes `A` monochromatic is constant on them. -/
lemma exists_odd_parts {N k : ℕ} (hk : 1 ≤ k) {A D₀ : Finset ℕ} (hcard : A.card = k)
    (hA : ∀ a ∈ A, 0 < a) (hN : ∑ a ∈ A, a ≤ N) (h₀ : SubsetSumsMonochromatic (col D₀) A) :
    ∃ O ⊆ range (N + 1), O.card = 2 ^ (k - 1) ∧
      ∀ D, SubsetSumsMonochromatic (col D) A → O ⊆ D ∨ Disjoint O D := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image A (fun x => x.factorization 2)
    (card_pos.1 (by omega))
  obtain ⟨s, a', ha', hsa⟩ := Nat.exists_eq_two_pow_mul_odd (hA a ha).ne'
  have hs : a.factorization 2 = s := by rw [hsa, factorization_two ha']
  have hdvd : ∀ x ∈ A, 2 ^ s ∣ x := fun x hx =>
    (pow_dvd_pow 2 (hs ▸ hmin x hx)).trans (Nat.ordProj_dvd x 2)
  have h2 : 0 < 2 ^ s := by positivity
  let G : Finset ℕ → Finset ℕ := fun B => if Odd ((∑ x ∈ B, x) / 2 ^ s) then B else insert a B
  let m : Finset ℕ → ℕ := fun B => (∑ x ∈ G B, x) / 2 ^ s
  have hG : ∀ B ⊆ A.erase a, G B ⊆ A ∧ (G B).erase a = B ∧ ∑ x ∈ G B, x = 2 ^ s * m B ∧
      Odd (m B) := by
    intro B hB
    have haB : a ∉ B := fun h => (mem_erase.1 (hB h)).1 rfl
    have hBA : B ⊆ A := hB.trans (erase_subset _ _)
    have hGA : G B ⊆ A := by
      simp only [G]; split
      · exact hBA
      · exact insert_subset ha hBA
    refine ⟨hGA, ?_, (Nat.mul_div_cancel' (dvd_sum fun x hx => hdvd x (hGA hx))).symm, ?_⟩
    · simp only [G]; split
      · exact erase_eq_of_notMem haB
      · exact erase_insert haB
    · by_cases ho : Odd ((∑ x ∈ B, x) / 2 ^ s)
      · simpa only [m, G, ite_eq_left ho] using ho
      · have he := Nat.not_odd_iff_even.1 ho
        simp only [m, G, ite_eq_right ho, sum_insert haB]
        rw [hsa, Nat.mul_add_div h2]
        exact ha'.add_even he
  have hinj : Set.InjOn m (A.erase a).powerset := by
    intro B hB C hC hBC
    obtain ⟨b1, b2, b3, -⟩ := hG B (mem_powerset.1 hB)
    obtain ⟨c1, c2, c3, -⟩ := hG C (mem_powerset.1 hC)
    have hGG : G B = G C :=
      sum_inj (fun n hn => col_two_mul D₀ hn) hA h₀ b1 c1 (by rw [b3, c3, hBC])
    rw [← b2, ← c2, hGG]
  refine ⟨(A.erase a).powerset.image m, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hx
    obtain ⟨b1, -, -, -⟩ := hG B (mem_powerset.1 hB)
    exact mem_range.2 (Nat.lt_succ_of_le
      ((Nat.div_le_self _ _).trans ((sum_le_sum_of_subset b1).trans hN)))
  · rw [card_image_of_injOn hinj, card_powerset, card_erase_of_mem ha, hcard]
  · intro D hD
    have hc : ∀ B ⊆ A.erase a, ∀ C ⊆ A.erase a, m B ∈ D → m C ∈ D := by
      intro B hB C hC hBD
      obtain ⟨b1, -, b3, b4⟩ := hG B hB
      obtain ⟨c1, -, c3, c4⟩ := hG C hC
      have hne : ∀ E, ∑ x ∈ G E, x = 2 ^ s * m E → Odd (m E) → (G E).Nonempty := by
        intro E e3 e4
        rw [nonempty_iff_ne_empty]
        intro h'
        rw [h', sum_empty] at e3
        exact (Nat.mul_pos h2 e4.pos).ne e3
      have := hD _ b1 _ c1 (hne B b3 b4) (hne C c3 c4)
      rw [b3, c3, col_apply D b4, col_apply D c4] at this
      by_contra hCD
      simp [hBD, hCD] at this
    by_cases h : m ∅ ∈ D
    · left
      intro x hx
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hx
      exact hc ∅ (empty_subset _) B (mem_powerset.1 hB) h
    · right
      rw [disjoint_left]
      intro x hx hxD
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hx
      exact h (hc B (mem_powerset.1 hB) ∅ (empty_subset _) hxD)

open Classical in
/-- At most `2 * 2 ^ (N + 1 - 2 ^ (k - 1))` of the colourings `col D` make `A` monochromatic. -/
lemma card_le {N k : ℕ} (hk : 1 ≤ k) {A : Finset ℕ} (hcard : A.card = k) (hA : ∀ a ∈ A, 0 < a)
    (hN : ∑ a ∈ A, a ≤ N) :
    ((range (N + 1)).powerset.filter fun D => SubsetSumsMonochromatic (col D) A).card *
      2 ^ 2 ^ (k - 1) ≤ 2 * 2 ^ (N + 1) := by
  rcases ((range (N + 1)).powerset.filter fun D =>
    SubsetSumsMonochromatic (col D) A).eq_empty_or_nonempty with h | ⟨D₀, hD₀⟩
  · rw [h, card_empty, zero_mul]; positivity
  obtain ⟨O, hO, hOc, hOD⟩ := exists_odd_parts hk hcard hA hN (mem_filter.1 hD₀).2
  have hle : 2 ^ (k - 1) ≤ N + 1 := by
    rw [← hOc, ← card_range (N + 1)]; exact card_le_card hO
  have hsub : (range (N + 1)).powerset.filter (fun D => SubsetSumsMonochromatic (col D) A) ⊆
      Icc O (range (N + 1)) ∪ (range (N + 1) \ O).powerset := by
    intro D hD
    obtain ⟨h1, h2⟩ := mem_filter.1 hD
    rcases hOD D h2 with h | h
    · exact mem_union_left _ (mem_Icc.2 ⟨h, mem_powerset.1 h1⟩)
    · exact mem_union_right _ (mem_powerset.2 fun x hx =>
        mem_sdiff.2 ⟨mem_powerset.1 h1 hx, fun h' => disjoint_left.1 h h' hx⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_Icc_finset hO, card_powerset, card_sdiff_of_subset hO, card_range, hOc, ← two_mul] at hc
  calc _ ≤ 2 * 2 ^ (N + 1 - 2 ^ (k - 1)) * 2 ^ 2 ^ (k - 1) := Nat.mul_le_mul_right _ hc
    _ = 2 * 2 ^ (N + 1) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

/-- If every colouring of `{1, …, N}` has a monochromatic set of size `k`, then
`2 ^ 2 ^ (k - 1) ≤ N ^ k`. -/
theorem pow_le_of_forces {k N : ℕ} (hk : 2 ≤ k) (h : Forces k N) : 2 ^ 2 ^ (k - 1) ≤ N ^ k := by
  classical
  let good : Finset ℕ → Finset (Finset ℕ) := fun A =>
    if (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N then
      (range (N + 1)).powerset.filter fun D => SubsetSumsMonochromatic (col D) A else ∅
  have hcov : (range (N + 1)).powerset ⊆ (powersetCard k (Icc 1 N)).biUnion good := by
    intro D hD
    obtain ⟨A, h1, h2, h3, h4⟩ := h (col D)
    refine mem_biUnion.2 ⟨A, mem_powersetCard.2 ⟨fun a ha => mem_Icc.2 ⟨h2 a ha, ?_⟩, h1⟩, ?_⟩
    · exact (single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) ha).trans h3
    · simp only [good, ite_eq_left (And.intro h2 h3)]
      exact mem_filter.2 ⟨hD, h4⟩
  have h1 := (card_le_card hcov).trans card_biUnion_le
  rw [card_powerset, card_range] at h1
  have h2 : (∑ A ∈ powersetCard k (Icc 1 N), (good A).card) * 2 ^ 2 ^ (k - 1) ≤
      N.choose k * (2 * 2 ^ (N + 1)) := by
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ (2 * 2 ^ (N + 1)) fun A hA => ?_).trans_eq ?_
    · simp only [good]; split
      · rename_i h'
        exact card_le (by omega) (mem_powersetCard.1 hA).2 h'.1 h'.2
      · rw [card_empty, zero_mul]; positivity
    · rw [card_powersetCard, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have h3 : 2 ^ (N + 1) * 2 ^ 2 ^ (k - 1) ≤ 2 ^ (N + 1) * (2 * N.choose k) := by
    calc _ ≤ _ := Nat.mul_le_mul_right _ h1
      _ ≤ _ := h2
      _ = _ := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
  have h5 : 2 ≤ k.factorial := by simpa using Nat.factorial_le hk
  calc _ ≤ 2 * N.choose k := h4
    _ ≤ k.factorial * N.choose k := Nat.mul_le_mul_right _ h5
    _ = N.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose N k).symm
    _ ≤ N ^ k := Nat.descFactorial_le_pow N k

/-- A sum of a stream of natural numbers that come from positive ones. -/
lemma fs_of_map {a : Stream' ℕ} {x : ℕ} (h : Hindman.FS a x) (b : Stream' ℕ+)
    (hb : ∀ i, a.get i = b.get i) : ∃ m : ℕ+, Hindman.FS b m ∧ (m : ℕ) = x := by
  induction h generalizing b with
  | head a => exact ⟨b.head, .head b, (hb 0).symm⟩
  | of_tail a x _ ih =>
    obtain ⟨m, h1, h2⟩ := ih b.tail fun i => hb (i + 1)
    exact ⟨m, .of_tail b m h1, h2⟩
  | cons a x _ ih =>
    obtain ⟨m, h1, h2⟩ := ih b.tail fun i => hb (i + 1)
    refine ⟨b.head + m, .cons b m h1, ?_⟩
    rw [PNat.add_coe, h2]
    exact congrArg (· + x) (hb 0).symm

/-- Every colouring of the positive integers has a set of size `k` with monochromatic subset sums.
This is Hindman's theorem for the colouring refined by `par`, which makes the terms distinct. -/
lemma exists_mono (χ : ℕ → Bool) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ SubsetSumsMonochromatic χ A := by
  let cl : Bool × Bool → Set ℕ+ := fun c => {n | (χ n, par n) = c}
  obtain ⟨-, ⟨c, rfl⟩, b, hb⟩ := Hindman.exists_FS_of_finite_cover (Set.range cl)
    (Set.finite_range cl) (fun n _ => Set.mem_sUnion.2 ⟨cl (χ n, par n), ⟨_, rfl⟩, rfl⟩)
  let a : ℕ → ℕ := fun i => b.get i
  have hsum : ∀ s : Finset ℕ, s.Nonempty → (χ (∑ i ∈ s, a i), par (∑ i ∈ s, a i)) = c := by
    intro s hs
    have h0 : Hindman.FS (show Stream' ℕ from a) (∑ i ∈ s, a i) := Hindman.FS.finsetSum _ s hs
    obtain ⟨m, h1, h2⟩ := fs_of_map h0 b fun i => rfl
    have h3 : (χ m, par m) = c := hb _ h1
    rw [h2] at h3
    exact h3
  have hpos : ∀ i, 0 < a i := fun i => (b.get i).pos
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have h1 := hsum {i, j} (insert_nonempty _ _)
    have h2 := hsum {i} (singleton_nonempty _)
    rw [sum_pair hne, ← hij, ← two_mul] at h1
    rw [sum_singleton] at h2
    exact par_two_mul (hpos i).ne' (congrArg Prod.snd (h1.trans h2.symm))
  refine ⟨(range k).image a, by rw [card_image_of_injective _ hinj, card_range], ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hpos i
  · have key : ∀ S ⊆ (range k).image a, S.Nonempty → χ (∑ x ∈ S, x) = c.1 := by
      intro S hS hne
      obtain ⟨T, -, rfl⟩ := subset_image_iff.1 hS
      rw [sum_image fun x _ y _ h => hinj h]
      exact congrArg Prod.fst (hsum T (image_nonempty.1 hne))
    intro S hS T hT h1 h2
    rw [key S hS h1, key T hT h2]

/-- Folkman's theorem, by compactness: a limit of bad colourings along an ultrafilter is bad. -/
theorem exists_forces (k : ℕ) : ∃ N, Forces k N := by
  by_contra! hcon
  unfold Forces at hcon
  push Not at hcon
  choose χ hχ using hcon
  have hlim : ∀ n, ∃ c, ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), χ N n = c := by
    intro n
    rcases (hyperfilter ℕ).em fun N => χ N n = true with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h.mono fun N hN => by simpa using hN⟩
  choose c hc using hlim
  obtain ⟨A, h1, h2, h3⟩ := exists_mono c k
  have hev : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ S ∈ A.powerset,
      χ N (∑ x ∈ S, x) = c (∑ x ∈ S, x) :=
    (Finset.eventually_all _).2 fun S _ => hc _
  have hge : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∑ x ∈ A, x ≤ N :=
    (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨N, hN1, hN2⟩ := (hev.and hge).exists
  refine hχ N A h1 h2 hN2 fun S hS T hT hS' hT' => ?_
  rw [hN1 S (mem_powerset.2 hS), hN1 T (mem_powerset.2 hT)]
  exact h3 S hS T hT hS' hT'

end FolkmanLower

namespace Erdos531

/--
Balogh, Eberhard, Narayanan, Treglown and Wagner [BENTW17] proved $F(k) \ge 2^{2^{k-1}/k}$.
They state the bound for all $k \in \mathbb{N}$. With $A \subseteq \{1, \ldots, N\}$ as here,
$F(1) = 1$ (`F_one`), so we require $k \ge 2$.
-/
theorem erdos_531.variants.bentw (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) - 1) / k) ≤ F k := by
  have hF : Forces k (F k) := Nat.sInf_mem (s := {N | Forces k N}) (FolkmanLower.exists_forces k)
  have h := FolkmanLower.pow_le_of_forces hk hF
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have e : (2 : ℝ) ^ ((k : ℝ) - 1) = ((2 ^ (k - 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_pred (by omega : 0 < k), Real.rpow_natCast]
    push_cast
    rfl
  rw [← pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (by omega : k ≠ 0),
    ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hk0, e, Real.rpow_natCast]
  exact_mod_cast h

end Erdos531

end
