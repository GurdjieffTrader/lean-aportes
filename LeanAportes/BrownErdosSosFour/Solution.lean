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

/-! # The case k = 4 of Erdős Problem 1076

The definitions `Finset.ContainsSubgraph`, `Hypergraph.extremalNumber`,
`Hypergraph.configurationExtremalNumber` and `Erdos1076.ex` and the statement
`Erdos1076.erdos_1076.variants.four` are copied verbatim from google-deepmind/formal-conjectures (commit
2413e93db), files FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean and
FormalConjectures/ErdosProblems/1076.lean, without the `@[category]` attribute.

* [BES73] W. G. Brown, P. Erdős and V. T. Sós, *Some extremal problems on r-graphs*, in New Directions
  in the Theory of Graphs (Proc. Third Ann Arbor Conf., 1971), Academic Press, New York, 1973,
  pp. 53--63.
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

namespace Erdos1076

/--
$\mathrm{ex}_3(n,\mathcal{F}_k)$, where $\mathcal{F}_k$ is the family of all $3$-uniform
hypergraphs with $k$ vertices and $k-2$ edges: the maximum number of edges of a $3$-uniform
hypergraph on $n$ vertices in which no $k$ vertices span at least $k-2$ edges.
-/
noncomputable abbrev ex (n k : ℕ) : ℕ :=
  Hypergraph.configurationExtremalNumber n 3 k (k - 2)

end Erdos1076

namespace BES4

open Finset Erdos1076

/-! ### Linear triple systems -/

section

variable {V : Type*} [DecidableEq V]

/-- Two distinct triples share at most one point. -/
def Linear (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1

lemma codeg_le_one {H : Finset (Finset V)} (hl : Linear H) {P : Finset V} (hP : P.card = 2) :
    #{e ∈ H | P ⊆ e} ≤ 1 := by
  rw [card_le_one]
  intro e he f hf
  simp only [mem_filter] at he hf
  by_contra hef
  have h1 := hl e he.1 f hf.1 hef
  have h2 := card_le_card (subset_inter he.2 hf.2)
  omega

/-- Double counting of the pairs inside the triples. -/
lemma three_mul_card [Fintype V] {H : Finset (Finset V)} (hu : ∀ e ∈ H, e.card = 3) :
    3 * H.card = ∑ P ∈ (univ : Finset V).powersetCard 2, #{e ∈ H | P ⊆ e} := by
  calc 3 * H.card = ∑ e ∈ H, ∑ _P ∈ e.powersetCard 2, 1 := by
        rw [sum_congr rfl (g := fun _ => 3) (fun e he => by
          rw [sum_const, card_powersetCard, hu e he]; rfl), sum_const, smul_eq_mul, mul_comm]
    _ = ∑ P ∈ (univ : Finset V).powersetCard 2, ∑ _e ∈ H with P ⊆ _e, 1 := by
        refine sum_comm' fun e P => ?_
        simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
        tauto
    _ = _ := by
        refine sum_congr rfl fun P _ => ?_
        rw [sum_const, smul_eq_mul, mul_one]

/-- `3 |H| ≤ (n choose 2)` for a linear triple system. -/
theorem upper [Fintype V] {H : Finset (Finset V)} (hu : ∀ e ∈ H, e.card = 3) (hl : Linear H) :
    3 * H.card ≤ (Fintype.card V).choose 2 := by
  rw [three_mul_card hu]
  calc ∑ P ∈ (univ : Finset V).powersetCard 2, #{e ∈ H | P ⊆ e}
      ≤ ∑ _P ∈ (univ : Finset V).powersetCard 2, 1 :=
        sum_le_sum fun P hP => codeg_le_one hl (mem_powersetCard.1 hP).2
    _ = (Fintype.card V).choose 2 := by
        rw [sum_const, card_powersetCard, smul_eq_mul, mul_one, card_univ]

end

/-! ### The triples with sum zero in a finite abelian group -/

section

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The 3-subsets of `A` whose elements add up to `0`. -/
def zs (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A] : Finset (Finset A) :=
  ((univ : Finset A).powersetCard 3).filter fun T => ∑ x ∈ T, x = 0

lemma mem_zs {T : Finset A} : T ∈ zs A ↔ T.card = 3 ∧ ∑ x ∈ T, x = 0 := by
  simp [zs, mem_powersetCard]

/-- Two points of a triple with sum zero determine the third. -/
lemma eq_of_mem_zs {T : Finset A} (hT : T ∈ zs A) {x y : A} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) : T = {x, y, -(x + y)} := by
  obtain ⟨hT3, hs⟩ := mem_zs.1 hT
  have hy' : y ∈ T.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  have h1 : ((T.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, hT3]
  obtain ⟨w, hw⟩ := card_eq_one.1 h1
  have hwm : w ∈ (T.erase x).erase y := by rw [hw]; exact mem_singleton_self w
  simp only [mem_erase] at hwm
  obtain ⟨hwy, hwx, hwT⟩ := hwm
  have hT' : T = {x, y, w} := by
    ext z
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      by_cases hzy : z = y
      · exact Or.inr (Or.inl hzy)
      have : z ∈ (T.erase x).erase y := mem_erase.2 ⟨hzy, mem_erase.2 ⟨hzx, hz⟩⟩
      rw [hw, mem_singleton] at this
      exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl) <;> assumption
  have hsum : x + y + w = 0 := by
    rw [hT', sum_insert (by simp [hxy, hwx.symm]), sum_insert (by simp [hwy.symm]),
      sum_singleton] at hs
    rw [← hs]; abel
  have hw' : w = -(x + y) := by
    rw [eq_neg_iff_add_eq_zero, ← hsum]; abel
  rw [hT', hw']

lemma linear_zs : Linear (zs A) := by
  intro e he f hf hef
  by_contra h
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (not_le.1 h)
  rw [mem_inter] at hx hy
  exact hef ((eq_of_mem_zs he hx.1 hy.1 hxy).trans (eq_of_mem_zs hf hx.2 hy.2 hxy).symm)

/-- The pairs `P` for which `-(∑ P)` is one of the two points of `P`. -/
lemma card_bad_le :
    #{P ∈ (univ : Finset A).powersetCard 2 | -(∑ x ∈ P, x) ∈ P} ≤ Fintype.card A := by
  calc #{P ∈ (univ : Finset A).powersetCard 2 | -(∑ x ∈ P, x) ∈ P}
      ≤ ((univ : Finset A).image fun x => ({x, -(x + x)} : Finset A)).card := by
        refine card_le_card fun P hP => ?_
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hP
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hP.1
        rw [sum_pair hxy] at hP
        simp only [mem_image, mem_univ, true_and]
        rcases mem_insert.1 hP.2 with h | h
        · refine ⟨x, ?_⟩
          have : y = -(x + x) := by
            rw [eq_neg_iff_add_eq_zero]
            rw [eq_comm, eq_neg_iff_add_eq_zero] at h
            rw [← h]; abel
          rw [this]
        · rw [mem_singleton] at h
          refine ⟨y, ?_⟩
          have : x = -(y + y) := by
            rw [eq_neg_iff_add_eq_zero]
            rw [eq_comm, eq_neg_iff_add_eq_zero] at h
            rw [← h]; abel
          rw [this, pair_comm]
    _ ≤ Fintype.card A := card_image_le.trans (le_of_eq card_univ)

/-- `(n choose 2) ≤ 3 |zs| + n`. -/
theorem card_zs : (Fintype.card A).choose 2 ≤ 3 * (zs A).card + Fintype.card A := by
  have hu : ∀ e ∈ zs A, e.card = 3 := fun e he => (mem_zs.1 he).1
  rw [three_mul_card hu]
  set S := (univ : Finset A).powersetCard 2
  set q : Finset A → Prop := fun P => -(∑ x ∈ P, x) ∈ P
  have h1 := card_filter_add_card_filter_not (s := S) q
  have h2 : #{P ∈ S | ¬ q P} ≤ ∑ P ∈ S, #{e ∈ zs A | P ⊆ e} := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun P hP => ?_
    split_ifs with hq
    · exact Nat.zero_le _
    · refine one_le_card.2 ⟨insert (-(∑ x ∈ P, x)) P, mem_filter.2 ⟨?_, subset_insert _ _⟩⟩
      have hP2 := (mem_powersetCard.1 hP).2
      refine mem_zs.2 ⟨by rw [card_insert_of_notMem hq, hP2], ?_⟩
      rw [sum_insert hq, neg_add_cancel]
  have h3 := card_bad_le (A := A)
  rw [card_powersetCard, card_univ] at h1
  simp only [q, S] at h1 h2 h3 ⊢
  omega

end

/-! ### The extremal number -/

section

lemma linear_iff {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (hu : ∀ e ∈ H, e.card = 3) :
    ¬ H.ContainsSubgraph 4 2 ↔ Linear H := by
  constructor
  · intro h e he f hf hef
    by_contra hc
    have hi : (e ∩ f).card ≤ 2 := by
      by_contra h3
      have h4 : e ∩ f = e := eq_of_subset_of_card_le inter_subset_left (by rw [hu e he]; omega)
      have h5 : e ∩ f = f := eq_of_subset_of_card_le inter_subset_right (by rw [hu f hf]; omega)
      exact hef (h4.symm.trans h5)
    have h6 := card_union_add_card_inter e f
    rw [hu e he, hu f hf] at h6
    refine h ⟨e ∪ f, by omega, ?_⟩
    have : 1 < #{g ∈ H | g ⊆ e ∪ f} :=
      one_lt_card.2 ⟨e, mem_filter.2 ⟨he, subset_union_left⟩, f,
        mem_filter.2 ⟨hf, subset_union_right⟩, hef⟩
    omega
  · rintro hl ⟨S, hS4, hS⟩
    obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.1 (by omega : 1 < #{g ∈ H | g ⊆ S})
    rw [mem_filter] at he hf
    have h1 := hl e he.1 f hf.1 hef
    have h2 := card_le_card (union_subset he.2 hf.2)
    have h6 := card_union_add_card_inter e f
    rw [hu e he.1, hu f hf.1] at h6
    omega

lemma card_le_ex {n : ℕ} {H : Finset (Finset (Fin n))} (hu : ∀ e ∈ H, e.card = 3)
    (hl : Linear H) : H.card ≤ ex n 4 := by
  unfold ex Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  refine le_sup (f := Finset.card) ?_
  simp only [mem_filter, mem_powerset]
  refine ⟨fun e he => ?_, ?_⟩
  · exact mem_powersetCard.2 ⟨subset_univ _, hu e he⟩
  · exact (linear_iff H hu).2 hl

/-- `3 ex(n, 4) ≤ (n choose 2)`. -/
theorem ex_le (n : ℕ) : 3 * ex n 4 ≤ n.choose 2 := by
  have h : ex n 4 ≤ n.choose 2 / 3 := by
    unfold ex Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    refine Finset.sup_le fun H hH => ?_
    simp only [mem_filter, mem_powerset] at hH
    have hu : ∀ e ∈ H, e.card = 3 := fun e he => (mem_powersetCard.1 (hH.1 he)).2
    have := upper hu ((linear_iff H hu).1 hH.2)
    rw [Fintype.card_fin] at this
    omega
  omega

/-- `(n choose 2) ≤ 3 ex(n, 4) + n`, from the triples with sum zero in `ZMod n`. -/
theorem le_ex {n : ℕ} (hn : 0 < n) : n.choose 2 ≤ 3 * ex n 4 + n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hc : Fintype.card (ZMod n) = Fintype.card (Fin n) := by simp [ZMod.card]
  have h := card_zs (A := ZMod n)
  rw [ZMod.card] at h
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hc.le
  set H := (zs (ZMod n)).map (mapEmbedding φ).toEmbedding
  have hu : ∀ e ∈ H, e.card = 3 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    simpa using (mem_zs.1 he').1
  have hl : Linear H := by
    intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    obtain ⟨f', hf', rfl⟩ := mem_map.1 hf
    have := linear_zs e' he' f' hf' (fun h => hef (by rw [h]))
    simpa [← map_inter] using this
  have h2 : H.card = (zs (ZMod n)).card := card_map _
  have h3 := card_le_ex hu hl
  omega

/-- The extremal number is `n ^ 2 / 6` up to an error of at most `n`. -/
theorem abs_ex_sub_le {n : ℕ} (hn : 0 < n) : |(ex n 4 : ℝ) - (n : ℝ) ^ 2 / 6| ≤ (n : ℝ) := by
  have h1 := ex_le n
  have h2 := le_ex hn
  have h3 : 2 * n.choose 2 + n = n * n := by
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have h1' : (6 * ex n 4 : ℝ) + n ≤ n * n := by
    have : 6 * ex n 4 + n ≤ n * n := by omega
    exact_mod_cast this
  have h2' : (n * n : ℝ) ≤ 6 * ex n 4 + 3 * n := by
    have : n * n ≤ 6 * ex n 4 + 3 * n := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [abs_le, pow_two]
  constructor <;> linarith

theorem main :
    (fun n : ℕ ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6 := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈6 / c⌉₊] with n h1 h2
  have h3 : 6 / c ≤ n := Nat.ceil_le.1 h2
  rw [div_le_iff₀ hc] at h3
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 6)]
  refine (abs_ex_sub_le h1).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h3 h0]

end

end BES4

namespace Erdos1076

/--
Brown, Erdős, and Sós [BES73] proved that $\mathrm{ex}_3(n,\mathcal{F}_4)\sim \frac{n^2}{6}$.
-/
theorem erdos_1076.variants.four :
    (fun n : ℕ ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6 :=
  BES4.main

end Erdos1076

end
