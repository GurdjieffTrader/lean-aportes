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

/-! The definitions `Finset.ContainsSubgraph`, `Hypergraph.extremalNumber` and
`Hypergraph.configurationExtremalNumber` and the statement `Erdos1157.erdos_1157.lower_bound` are copied verbatim from
google-deepmind/formal-conjectures (commit c92e9b90b), files
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean and FormalConjectures/ErdosProblems/1157.lean, without
the `@[category]` attribute. The statement `Erdos1157.integer_exponent` is added here.

* [BES73] W. G. Brown, P. Erdős and V. T. Sós, *Some extremal problems on $r$-graphs*, New Directions in the Theory of
  Graphs (1973), pp. 53--63.
-/

open Filter Asymptotics

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Some `m` vertices span at least `k` edges. -/
def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding `e` edges on `v` vertices (not necessarily induced). -/
noncomputable def configurationExtremalNumber (n r v e : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsSubgraph v e

end Hypergraph

namespace BrownErdosSos

open Finset Hypergraph

/-- The functions into `Fin q` that vanish on a set `X` are a fraction `1 / q ^ #X` of all functions. -/
theorem card_vanish {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) [NeZero q] (X : Finset A) :
    (#{f : A → Fin q | ∀ a ∈ X, f a = 0} : ℝ) = (q : ℝ) ^ Fintype.card A / (q : ℝ) ^ #X := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h : ({f : A → Fin q | ∀ a ∈ X, f a = 0} : Finset (A → Fin q)) =
      Fintype.piFinset fun a => if a ∈ X then {0} else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun a => ?_
    by_cases ha : a ∈ X <;> simp [ha]
  have h1 : #(Fintype.piFinset fun a => if a ∈ X then ({0} : Finset (Fin q)) else univ) * q ^ #X =
      q ^ Fintype.card A := by
    rw [Fintype.card_piFinset]
    have h2 : ∀ a, #(if a ∈ X then ({0} : Finset (Fin q)) else univ) = if a ∈ X then 1 else q := by
      intro a; split_ifs <;> simp
    simp only [h2]
    rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_add]
    congr 1
    have h3 := card_compl X
    have h4 : (univ.filter fun a => a ∉ X) = Xᶜ := by ext; simp
    have h5 := card_le_univ X
    rw [h4]; omega
  rw [h, eq_div_iff (pow_ne_zero _ hq)]
  exact_mod_cast h1

/-- Deletion: `E` has a subset of size at least `#E / q - #B / q ^ s` that contains no member of the family `B` of
sets of size `s`. -/
theorem exists_free {A : Type*} [Fintype A] [DecidableEq A] (E : Finset A) (B : Finset (Finset A)) {s q : ℕ}
    (hs : 0 < s) (hq : 0 < q) (hB : ∀ X ∈ B, #X = s) :
    ∃ H ⊆ E, (∀ X ∈ B, ¬ X ⊆ H) ∧ (#E : ℝ) / q - #B / (q : ℝ) ^ s ≤ #H := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let Q : ℝ := (q : ℝ) ^ Fintype.card A
  have hcard : (#(univ : Finset (A → Fin q)) : ℝ) = Q := by simp [Q]
  have hE : ∑ f : A → Fin q, (#{e ∈ E | f e = 0} : ℝ) = Q * (#E / q) := by
    have h1 : ∑ f : A → Fin q, #{e ∈ E | f e = 0} =
        ∑ e ∈ E, #{f : A → Fin q | ∀ a ∈ ({e} : Finset A), f a = 0} := by
      simp only [card_filter, mem_singleton, forall_eq]
      exact sum_comm
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
    push_cast at h2
    rw [h2]
    simp_rw [card_vanish, card_singleton, pow_one, sum_const, nsmul_eq_mul]
    simp only [Q]; ring
  have hBs : ∑ f : A → Fin q, (#{X ∈ B | ∀ a ∈ X, f a = 0} : ℝ) = Q * (#B / (q : ℝ) ^ s) := by
    have h1 : ∑ f : A → Fin q, #{X ∈ B | ∀ a ∈ X, f a = 0} =
        ∑ X ∈ B, #{f : A → Fin q | ∀ a ∈ X, f a = 0} := by
      simp only [card_filter]
      exact sum_comm
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
    push_cast at h2
    rw [h2, sum_congr rfl fun X hX => (card_vanish q X).trans (by rw [hB X hX]), sum_const, nsmul_eq_mul]
    simp only [Q]; ring
  obtain ⟨f, -, hf⟩ : ∃ f ∈ (univ : Finset (A → Fin q)), (#E : ℝ) / q - #B / (q : ℝ) ^ s ≤
      #{e ∈ E | f e = 0} - #{X ∈ B | ∀ a ∈ X, f a = 0} := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [sum_const, nsmul_eq_mul, hcard, sum_sub_distrib, hE, hBs]
    exact le_of_eq (by ring)
  have hne : ∀ X : {X // X ∈ B}, ∃ a, a ∈ X.1 := fun X => card_pos.1 (by rw [hB X.1 X.2]; exact hs)
  choose g hg using hne
  let D : Finset A := ({X ∈ B.attach | ∀ a ∈ X.1, f a = 0}).image g
  refine ⟨{e ∈ E | f e = 0} \ D, sdiff_subset.trans (filter_subset _ _), fun X hX hXH => ?_, hf.trans ?_⟩
  · have h1 := hXH (hg ⟨X, hX⟩)
    refine (mem_sdiff.1 h1).2 (mem_image_of_mem g (mem_filter.2 ⟨mem_attach _ _, fun a ha => ?_⟩))
    have h2 := (mem_sdiff.1 (hXH ha)).1
    exact (mem_filter.1 h2).2
  · have h1 : #D ≤ #{X ∈ B | ∀ a ∈ X, f a = 0} := by
      refine card_image_le.trans (le_of_eq ?_)
      refine card_bij (fun X _ => X.1) ?_ ?_ ?_
      · intro X hX; exact mem_filter.2 ⟨X.2, (mem_filter.1 hX).2⟩
      · intro X _ Y _ h; exact Subtype.ext h
      · intro X hX
        exact ⟨⟨X, (mem_filter.1 hX).1⟩, mem_filter.2 ⟨mem_attach _ _, (mem_filter.1 hX).2⟩, rfl⟩
    have h2 := le_card_sdiff D {e ∈ E | f e = 0}
    have h3 : #{e ∈ E | f e = 0} ≤ #({e ∈ E | f e = 0} \ D) + #{X ∈ B | ∀ a ∈ X, f a = 0} := by omega
    have h4 : (#{e ∈ E | f e = 0} : ℝ) ≤ #({e ∈ E | f e = 0} \ D) + #{X ∈ B | ∀ a ∈ X, f a = 0} := by
      exact_mod_cast h3
    linarith

/-- An admissible family bounds the extremal number from below. -/
theorem le_ex {n r k s : ℕ} {H : Finset (Finset (Fin n))} (hH : H ⊆ univ.powersetCard r)
    (h : ¬ H.ContainsSubgraph k s) : #H ≤ configurationExtremalNumber n r k s := by
  unfold configurationExtremalNumber extremalNumber
  refine le_sup (f := Finset.card) ?_
  simp only [mem_filter]
  exact ⟨mem_powerset.2 hH, h⟩

/-- The finite form of the lower bound. -/
theorem finite_bound (n r k : ℕ) {s q : ℕ} (hs : 0 < s) (hq : 0 < q) :
    (n.choose r : ℝ) / q - ((k.choose r).choose s * n ^ k : ℕ) / (q : ℝ) ^ s ≤
      configurationExtremalNumber n r k s := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let B : Finset (Finset (Finset (Fin n))) :=
    (univ.powersetCard k).biUnion fun S => (S.powersetCard r).powersetCard s
  have hB : ∀ X ∈ B, #X = s := by
    intro X hX
    obtain ⟨S, -, h⟩ := mem_biUnion.1 hX
    exact (mem_powersetCard.1 h).2
  have hBc : #B ≤ (k.choose r).choose s * n ^ k := by
    refine (card_biUnion_le_card_mul _ _ ((k.choose r).choose s) fun S hS => ?_).trans ?_
    · rw [card_powersetCard, card_powersetCard, (mem_powersetCard.1 hS).2]
    · rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow n k)
  obtain ⟨H, hHE, hHB, hH⟩ := exists_free (univ.powersetCard r) B hs hq hB
  have h1 : ¬ H.ContainsSubgraph k s := by
    rintro ⟨S, hS, hc⟩
    obtain ⟨X, hX, hXs⟩ := exists_subset_card_eq hc
    refine hHB X (mem_biUnion.2
      ⟨S, mem_powersetCard.2 ⟨subset_univ _, hS⟩, mem_powersetCard.2 ⟨fun e he => ?_, hXs⟩⟩)
      (hX.trans (filter_subset _ _))
    have h2 := mem_filter.1 (hX he)
    exact mem_powersetCard.2 ⟨h2.2, (mem_powersetCard.1 (hHE h2.1)).2⟩
  have h2 : (#H : ℝ) ≤ configurationExtremalNumber n r k s := by exact_mod_cast le_ex hHE h1
  have h3 : (#B : ℝ) / (q : ℝ) ^ s ≤ ((k.choose r).choose s * n ^ k : ℕ) / (q : ℝ) ^ s := by
    gcongr
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hH
  linarith

/-- The upper bound when the exponent is an integer `t`. -/
theorem upper {n r t s : ℕ} (ht : t < r) (hn : s * (r - t) + t ≤ n) :
    configurationExtremalNumber n r (s * (r - t) + t) s ≤ s * n ^ t := by
  unfold configurationExtremalNumber extremalNumber
  refine Finset.sup_le fun H hH => ?_
  simp only [mem_filter] at hH
  obtain ⟨hH1, hH2⟩ := hH
  rw [mem_powerset] at hH1
  by_contra hlt
  push Not at hlt
  have hex : ∀ e : Finset (Fin n), ∃ T : Finset (Fin n), e ∈ H → T ⊆ e ∧ #T = t := by
    intro e
    by_cases he : e ∈ H
    · obtain ⟨T, hT⟩ := exists_subset_card_eq (s := e) (n := t)
        (by rw [(mem_powersetCard.1 (hH1 he)).2]; exact ht.le)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h he⟩
  choose T hT using hex
  have hmaps : ∀ e ∈ H, T e ∈ (univ : Finset (Fin n)).powersetCard t :=
    fun e he => mem_powersetCard.2 ⟨subset_univ _, (hT e he).2⟩
  have hc : #((univ : Finset (Fin n)).powersetCard t) * s < #H := by
    refine lt_of_le_of_lt ?_ hlt
    rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow n t)
  obtain ⟨U, hU, hUs⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hc
  obtain ⟨X, hX, hXs⟩ := exists_subset_card_eq hUs.le
  have hXH : ∀ e ∈ X, e ∈ H ∧ T e = U := fun e he => mem_filter.1 (hX he)
  let W : Finset (Fin n) := U ∪ X.biUnion fun e => e \ U
  have hW : #W ≤ s * (r - t) + t := by
    have h1 : #(X.biUnion fun e => e \ U) ≤ #X * (r - t) := by
      refine card_biUnion_le_card_mul _ _ _ fun e he => ?_
      obtain ⟨h2, h3⟩ := hXH e he
      have h4 := hT e h2
      rw [h3] at h4
      rw [card_sdiff_of_subset h4.1, h4.2, (mem_powersetCard.1 (hH1 h2)).2]
    have h2 := card_union_le U (X.biUnion fun e => e \ U)
    rw [(mem_powersetCard.1 hU).2] at h2
    rw [hXs] at h1
    simp only [W]; omega
  obtain ⟨S, hWS, hS⟩ := exists_superset_card_eq hW (by rw [Fintype.card_fin]; exact hn)
  refine hH2 ⟨S, hS, ?_⟩
  rw [← hXs]
  refine card_le_card fun e he => mem_filter.2 ⟨(hXH e he).1, fun v hv => hWS ?_⟩
  by_cases hvU : v ∈ U
  · exact mem_union_left _ hvU
  · exact mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_sdiff.2 ⟨hv, hvU⟩⟩)

/-- The lower bound of Brown, Erdős and Sós. -/
theorem lower (r k s : ℕ) (hk : r < k) (hs : 1 < s) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (((r : ℝ) * s - k) / (s - 1 : ℝ)) ≤ (configurationExtremalNumber n r k s : ℝ) := by
  let K : ℝ := ((k.choose r).choose s : ℕ)
  let a : ℝ := 1 / (2 ^ r * r.factorial)
  have ha : 0 < a := by positivity
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let M : ℝ := 1 + 2 * K / a
  have hM : 1 ≤ M := by have : 0 ≤ 2 * K / a := by positivity
                        simp only [M]; linarith
  have hM0 : 0 < M := by linarith
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (1 : ℝ) < s := by exact_mod_cast hs
    linarith
  let γ : ℝ := ((k : ℝ) - r) / (s - 1)
  have hγ : 0 < γ := div_pos (by have : (r : ℝ) < k := by exact_mod_cast hk
                                 linarith) hs1
  refine ⟨a / (4 * M), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * r + 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnγ : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn1 hγ.le
  have hnγ0 : (0 : ℝ) < (n : ℝ) ^ γ := by linarith
  have hN : a * (n : ℝ) ^ r ≤ n.choose r := by
    have h1 : ((n + 1 - r : ℕ) ^ r : ℝ) ≤ r.factorial * n.choose r := by
      exact_mod_cast (Nat.pow_sub_le_descFactorial n r).trans_eq (Nat.descFactorial_eq_factorial_mul_choose n r)
    have h2 : (n : ℝ) / 2 ≤ (n + 1 - r : ℕ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : n ≤ (n + 1 - r) * 2)
    have h3 : ((n : ℝ) / 2) ^ r ≤ r.factorial * n.choose r := (pow_le_pow_left₀ (by positivity) h2 r).trans h1
    rw [div_pow] at h3
    simp only [a]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  let q : ℕ := ⌈M * (n : ℝ) ^ γ⌉₊
  have hq1 : M * (n : ℝ) ^ γ ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) ≤ 2 * M * (n : ℝ) ^ γ := by
    have h1 : (q : ℝ) < M * (n : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ M * (n : ℝ) ^ γ := one_le_mul_of_one_le_of_one_le hM hnγ
    linarith
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  have hq : 0 < q := by exact_mod_cast hq0
  have hqs : M * (n : ℝ) ^ (k - r) ≤ (q : ℝ) ^ (s - 1) := by
    have h1 : (M * (n : ℝ) ^ γ) ^ (s - 1) ≤ (q : ℝ) ^ (s - 1) := pow_le_pow_left₀ (by positivity) hq1 _
    have h2 : ((n : ℝ) ^ γ) ^ (s - 1) = (n : ℝ) ^ (k - r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub hs.le, Nat.cast_sub hk.le, Nat.cast_one]
      exact div_mul_cancel₀ _ hs1.ne'
    rw [mul_pow, h2] at h1
    refine le_trans ?_ h1
    gcongr
    exact le_self_pow₀ hM (by omega)
  have hmain := finite_bound n r k (s := s) (by omega) hq
  have hbad : (((k.choose r).choose s * n ^ k : ℕ) : ℝ) / (q : ℝ) ^ s ≤ a * (n : ℝ) ^ r / (2 * q) := by
    have h1 : (q : ℝ) ^ s = q ^ (s - 1) * q := by rw [← pow_succ]; congr 1; omega
    have h2 : (n : ℝ) ^ k = (n : ℝ) ^ r * (n : ℝ) ^ (k - r) := by rw [← pow_add]; congr 1; omega
    have h3 : 2 * K ≤ a * M := by
      simp only [M]
      rw [mul_add, mul_div_cancel₀ _ ha.ne']
      linarith
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity), h1, h2]
    have h4 : 2 * K * (n : ℝ) ^ (k - r) ≤ a * (q : ℝ) ^ (s - 1) :=
      calc 2 * K * (n : ℝ) ^ (k - r) ≤ a * M * (n : ℝ) ^ (k - r) := by gcongr
        _ = a * (M * (n : ℝ) ^ (k - r)) := by ring
        _ ≤ _ := by gcongr
    calc K * ((n : ℝ) ^ r * (n : ℝ) ^ (k - r)) * (2 * q)
        = (n : ℝ) ^ r * q * (2 * K * (n : ℝ) ^ (k - r)) := by ring
      _ ≤ (n : ℝ) ^ r * q * (a * (q : ℝ) ^ (s - 1)) := by gcongr
      _ = _ := by ring
  have h5 : a * (n : ℝ) ^ r / q ≤ (n.choose r : ℝ) / q := by gcongr
  have h6 : a * (n : ℝ) ^ r / (2 * q) ≤ configurationExtremalNumber n r k s := by
    have : a * (n : ℝ) ^ r / (2 * q) = a * (n : ℝ) ^ r / q - a * (n : ℝ) ^ r / (2 * q) := by field_simp; ring
    linarith
  refine le_trans ?_ h6
  have h7 : (n : ℝ) ^ (((r : ℝ) * s - k) / (s - 1 : ℝ)) = (n : ℝ) ^ r / (n : ℝ) ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hn0]
    congr 1
    simp only [γ]
    field_simp
    ring
  rw [h7]
  calc a / (4 * M) * ((n : ℝ) ^ r / (n : ℝ) ^ γ)
      = a * (n : ℝ) ^ r / (2 * (2 * M * (n : ℝ) ^ γ)) := by field_simp; ring
    _ ≤ _ := by gcongr

end BrownErdosSos

namespace Erdos1157

/--
Brown, Erdős and Sós [BES73] proved that for $k>r\geq 2$ and $s>1$,
$$\mathrm{ex}_r(n,\mathcal{F})\gg_{k,s} n^{(rs-k)/(s-1)}.$$
-/
theorem erdos_1157.lower_bound (r k s : ℕ) (hr : 2 ≤ r) (hk : r < k) (hs : 1 < s) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (((r : ℝ) * s - k) / (s - 1 : ℝ)) ≤
        (Hypergraph.configurationExtremalNumber n r k s : ℝ) := by
  have _ := hr
  exact BrownErdosSos.lower r k s hk hs

/--
The case of a nonnegative integer exponent: if $t < r$, $s > 1$ and $k = s(r-t)+t$, then $(rs-k)/(s-1) = t$ and the
maximum number of edges of an $r$-uniform hypergraph on $n$ vertices in which no $k$ vertices span $s$ or more edges has
order exactly $n^t$. For $k > r$ and $s > 1$, this is the case where $rs-k \ge 0$ and $s-1$ divides $rs-k$. Brown, Erdős
and Sós [BES73, Section 4] remark, without proof, that their bound is best possible there.
-/
theorem integer_exponent (r t s : ℕ) (ht : t < r) (hs : 1 < s) :
    (fun n : ℕ ↦ (Hypergraph.configurationExtremalNumber n r (s * (r - t) + t) s : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ t := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (1 : ℝ) < s := by exact_mod_cast hs
    linarith
  have hk : r < s * (r - t) + t := by
    have : 2 * (r - t) ≤ s * (r - t) := Nat.mul_le_mul_right _ hs
    omega
  constructor
  · refine IsBigO.of_bound s ?_
    filter_upwards [eventually_ge_atTop (s * (r - t) + t)] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast BrownErdosSos.upper ht hn
  · obtain ⟨c, hc, h⟩ := BrownErdosSos.lower r (s * (r - t) + t) s hk hs
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [h] with n hn
    have he : ((r : ℝ) * s - (s * (r - t) + t : ℕ)) / (s - 1 : ℝ) = t := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht.le, div_eq_iff hs1.ne']
      ring
    rw [he, Real.rpow_natCast] at hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hc]
    linarith

end Erdos1157
