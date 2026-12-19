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

/-! `IsSidon`, the definitions of `Erdos530` up to `ell` and the statement `Erdos530.erdos_530.parts.i`
are copied verbatim from google-deepmind/formal-conjectures (commit 30829e0ab),
FormalConjecturesForMathlib/Combinatorics/Basic.lean and FormalConjectures/ErdosProblems/530.lean,
without the `@[category]` attribute. -/

variable {α : Type*} [AddCommMonoid α]

/-- A Sidon set is a set, such that such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos530

open Filter Asymptotics

/-- `A` contains a Sidon subset of cardinality exactly `k`. -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- Every $N$-element finite set of reals contains a Sidon subset of cardinality $k$. -/
def UniformSidonSubsetSize (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- The largest $k$ such that every $N$-element finite set of reals contains a Sidon subset of
cardinality $k$. -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

local notation "ℓ" => ell

open Finset

/-- The parabola is a Sidon set. -/
lemma parabola {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c d : ZMod p}
    (h1 : a + b = c + d) (h2 : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have hb : b = c + d - a := by linear_combination h1
  have : 2 * ((a - c) * (a - d)) = 0 := by subst hb; linear_combination h2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h20) with h | h
  · left; have := sub_eq_zero.1 h; exact ⟨this, by rw [hb, this]; ring⟩
  · right; have := sub_eq_zero.1 h; exact ⟨this, by rw [hb, this]; ring⟩

/-- Some `t` makes all the values `t • a` and their differences nonzero: a finite set of reals has
an additive map to `ZMod q`, `q` a large prime, injective on it. -/
lemma exists_hom (A : Finset ℝ) (m : ℕ) :
    ∃ q : ℕ, q.Prime ∧ m < q ∧ ∃ k : ℕ, ∃ f : Submodule.span ℤ (A : Set ℝ) →+ (Fin k → ZMod q),
      ∀ a b : Submodule.span ℤ (A : Set ℝ), (a : ℝ) ∈ A → (b : ℝ) ∈ A → f a = f b → a = b := by
  classical
  let G := Submodule.span ℤ (A : Set ℝ)
  have : Module.Finite ℤ G := Module.Finite.span_finset ℤ A
  have : Module.Free ℤ G := inferInstance
  let k := Module.finrank ℤ G
  let B := Module.finBasis ℤ G
  let D : Finset ℤ := (A.attach ×ˢ A.attach ×ˢ (univ : Finset (Fin k))).image fun x =>
    B.repr ⟨x.1, Submodule.subset_span x.1.2⟩ x.2.2
      - B.repr ⟨x.2.1, Submodule.subset_span x.2.1.2⟩ x.2.2
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (m + 1 + ∑ z ∈ D, z.natAbs)
  refine ⟨q, hqp, by omega, k,
    { toFun := fun g i => ((B.repr g i : ℤ) : ZMod q)
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }, ?_⟩
  intro a b ha hb hab
  apply B.repr.injective
  ext i
  have h := congrFun hab i
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have h' : (((B.repr a i - B.repr b i : ℤ)) : ZMod q) = 0 := by push_cast; rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have hD : B.repr a i - B.repr b i ∈ D :=
    mem_image.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩, i), by simp, rfl⟩
  have hle : (B.repr a i - B.repr b i).natAbs ≤ ∑ z ∈ D, z.natAbs :=
    single_le_sum (f := fun z : ℤ => z.natAbs) (fun _ _ => Nat.zero_le _) hD
  have : B.repr a i - B.repr b i = 0 :=
    Int.eq_zero_of_abs_lt_dvd h' (by rw [Int.abs_eq_natAbs]; omega)
  omega

open scoped Matrix in
/-- For `v ≠ 0` the values `t ⬝ᵥ v` are equidistributed. -/
lemma fiber {q k : ℕ} [Fact q.Prime] {v : Fin k → ZMod q} (hv : v ≠ 0) (C : Finset (ZMod q)) :
    #{t : Fin k → ZMod q | t ⬝ᵥ v ∈ C} * q = #C * Fintype.card (Fin k → ZMod q) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  let u : Fin k → ZMod q := Pi.single i (v i)⁻¹
  have hu : u ⬝ᵥ v = 1 := by simp [u, single_dotProduct, inv_mul_cancel₀ hi]
  have h0 : ∀ c : ZMod q, #{t : Fin k → ZMod q | t ⬝ᵥ v = c} = #{t : Fin k → ZMod q | t ⬝ᵥ v = 0} := by
    intro c
    refine card_nbij' (fun t => t - c • u) (fun t => t + c • u) ?_ ?_ ?_ ?_
    · intro t ht; simp at ht ⊢; simp_all [sub_dotProduct]
    · intro t ht; simp at ht ⊢; simp_all [add_dotProduct]
    · intro t _; simp
    · intro t _; simp
  have h1 : ∀ C : Finset (ZMod q), #{t : Fin k → ZMod q | t ⬝ᵥ v ∈ C}
      = #C * #{t : Fin k → ZMod q | t ⬝ᵥ v = 0} := by
    intro C
    rw [card_eq_sum_card_fiberwise (f := fun t => t ⬝ᵥ v) (t := C) (by intro t ht; simpa using ht)]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun c hc => ?_
    rw [← h0 c, filter_filter]
    congr 1; ext t; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  have h2 := h1 univ
  simp only [mem_univ, filter_true, card_univ, ZMod.card] at h2
  rw [h1 C, h2]; ring

/-- Deletion: a set on which `g` is injective, losing at most one point per collision. -/
lemma deletion {ι β : Type*} [DecidableEq ι] [DecidableEq β] (L : Finset ι) (g : ι → β) :
    ∃ R ⊆ L, Set.InjOn g R ∧ #L ≤ #R + #{x ∈ L ×ˢ L | x.1 ≠ x.2 ∧ g x.1 = g x.2} := by
  classical
  let s : β → ι → ι := fun y a => if h : ∃ b ∈ L, g b = y then h.choose else a
  have s1 : ∀ a ∈ L, s (g a) a ∈ L ∧ g (s (g a) a) = g a := by
    intro a ha
    have h : ∃ b ∈ L, g b = g a := ⟨a, ha, rfl⟩
    simp only [s, dif_pos h]; exact h.choose_spec
  have s2 : ∀ a ∈ L, ∀ b ∈ L, g a = g b → s (g a) a = s (g b) b := by
    intro a ha b hb hab
    have h : ∃ c ∈ L, g c = g b := ⟨b, hb, rfl⟩
    rw [hab]; simp only [s, dif_pos h]
  refine ⟨{a ∈ L | s (g a) a = a}, filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    rw [← ha.2, ← hb.2]; exact s2 a ha.1 b hb.1 hab
  · rw [← card_filter_add_card_filter_not (s := L) (fun a => s (g a) a = a)]
    gcongr
    refine card_le_card_of_injOn (fun a => (a, s (g a) a)) ?_ ?_
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at ha ⊢
      exact ⟨⟨ha.1, (s1 a ha.1).1⟩, fun h => ha.2 h.symm, (s1 a ha.1).2.symm⟩
    · intro a _ b _ h; exact (Prod.ext_iff.1 h).1

/-- Half of the residues have a representative below `q / 2`. -/
lemma low_card {q : ℕ} [NeZero q] : q ≤ 2 * #{c : ZMod q | 2 * c.val < q} := by
  have : #(range ((q + 1) / 2)) ≤ #{c : ZMod q | 2 * c.val < q} := by
    refine card_le_card_of_injOn (fun n => (n : ZMod q)) ?_ ?_
    · intro n hn
      have hn : n < (q + 1) / 2 := by simpa using hn
      have : n < q := by omega
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ZMod.val_natCast_of_lt this]
      omega
    · intro a ha b hb h
      have ha : a < (q + 1) / 2 := by simpa using ha
      have hb : b < (q + 1) / 2 := by simpa using hb
      have h := congrArg ZMod.val h
      simp only at h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  rw [card_range] at this; omega

/-- The residues of the multiples of `p` in `(-q, q)`. -/
def mult (q p : ℕ) : Finset (ZMod q) :=
  (Icc (-((q / p : ℕ) : ℤ)) (q / p : ℕ)).image fun j => ((p * j : ℤ) : ZMod q)

lemma mult_card {q p : ℕ} (hpq : p < q) : #(mult q p) * p ≤ 3 * q := by
  have h1 : #(mult q p) ≤ 2 * (q / p) + 1 := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]; omega
  have h2 : q / p * p ≤ q := Nat.div_mul_le_self q p
  nlinarith

lemma mem_mult {q p : ℕ} [NeZero q] (hp : 0 < p) {x y : ZMod q}
    (h : ((x.val : ℕ) : ZMod p) = (y.val : ℕ)) : x - y ∈ mult q p := by
  have hx := x.val_lt; have hy := y.val_lt
  have h' : ((x.val - y.val : ℤ) : ZMod p) = 0 := by push_cast; rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  obtain ⟨j, hj⟩ := h'
  refine mem_image.2 ⟨j, ?_, ?_⟩
  · have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    rw [mem_Icc]; push_cast
    constructor
    · rw [neg_le, Int.le_ediv_iff_mul_le hp']; nlinarith
    · rw [Int.le_ediv_iff_mul_le hp']; nlinarith
  · rw [← hj]; push_cast; simp

section core
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q p k : ℕ} [Fact q.Prime] [Fact p.Prime]

/-- The points whose two scalar products have a representative below `q / 2`. -/
def low (F : ι → Fin k → ZMod q) (w : (Fin k → ZMod q) × (Fin k → ZMod q)) : Finset ι :=
  {a | 2 * (w.1 ⬝ᵥ F a).val < q ∧ 2 * (w.2 ⬝ᵥ F a).val < q}

/-- The two scalar products, read in `[0, q)` and reduced modulo `p`. -/
def red (p : ℕ) (F : ι → Fin k → ZMod q) (w : (Fin k → ZMod q) × (Fin k → ZMod q)) (a : ι) :
    ZMod p × ZMod p := (((w.1 ⬝ᵥ F a).val : ZMod p), ((w.2 ⬝ᵥ F a).val : ZMod p))

lemma sum_low (F : ι → Fin k → ZMod q) :
    Fintype.card ι * Fintype.card (Fin k → ZMod q) ^ 2 ≤ 4 * ∑ w, #(low F w) := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have h1 : ∀ a, Fintype.card (Fin k → ZMod q)
      ≤ 2 * #{t : Fin k → ZMod q | 2 * (t ⬝ᵥ F a).val < q} := by
    intro a
    by_cases h : F a = 0
    · simp only [h, dotProduct_zero, ZMod.val_zero, mul_zero, hq, filter_true, card_univ]; omega
    · have h2 := fiber h {c : ZMod q | 2 * c.val < q}
      simp only [mem_filter, mem_univ, true_and] at h2
      have h3 := low_card (q := q)
      refine Nat.le_of_mul_le_mul_right ?_ hq
      calc _ ≤ Fintype.card (Fin k → ZMod q) * (2 * #{c : ZMod q | 2 * c.val < q}) := by gcongr
        _ = _ := by rw [mul_assoc 2, h2]; ring
  have h2 : ∑ w, #(low F w) = ∑ a : ι, #{t : Fin k → ZMod q | 2 * (t ⬝ᵥ F a).val < q} ^ 2 := by
    simp_rw [low, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter, ← card_filter, sq, ← card_product, ← univ_product_univ]
    exact congrArg card (filter_product (s := univ) (t := univ)
      (fun t : Fin k → ZMod q => 2 * (t ⬝ᵥ F a).val < q) (fun t => 2 * (t ⬝ᵥ F a).val < q))
  rw [h2, mul_sum, ← smul_eq_mul, ← card_univ (α := ι), ← sum_const]
  refine sum_le_sum fun a _ => ?_
  nlinarith [Nat.pow_le_pow_left (h1 a) 2]

lemma sum_coll (hpq : p < q) (F : ι → Fin k → ZMod q) (hF : Function.Injective F) :
    p ^ 2 * ∑ w, #{x ∈ low F w ×ˢ low F w | x.1 ≠ x.2 ∧ red p F w x.1 = red p F w x.2}
      ≤ 9 * Fintype.card ι ^ 2 * Fintype.card (Fin k → ZMod q) ^ 2 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < q := (Fact.out : q.Prime).pos
  set T : ι × ι → Finset (Fin k → ZMod q) := fun x =>
    {t | x.1 ≠ x.2 ∧ (((t ⬝ᵥ F x.1).val : ℕ) : ZMod p) = ((t ⬝ᵥ F x.2).val : ℕ)} with hT
  have h1 : ∀ x, p * #(T x) ≤ 3 * Fintype.card (Fin k → ZMod q) := by
    intro x
    by_cases h : x.1 = x.2
    · simp [hT, h]
    · have hv : F x.1 - F x.2 ≠ 0 := sub_ne_zero.2 fun e => h (hF e)
      have h2 := fiber hv (mult q p)
      have h3 := mult_card (q := q) hpq
      have h4 : #(T x) ≤ #{t : Fin k → ZMod q | t ⬝ᵥ (F x.1 - F x.2) ∈ mult q p} := by
        refine card_le_card fun t ht => ?_
        simp only [hT, mem_filter, mem_univ, true_and] at ht ⊢
        rw [dotProduct_sub]; exact mem_mult hp ht.2
      refine Nat.le_of_mul_le_mul_right ?_ hq
      calc p * #(T x) * q ≤ p * (#{t : Fin k → ZMod q | t ⬝ᵥ (F x.1 - F x.2) ∈ mult q p} * q) := by
            rw [mul_assoc]; gcongr
        _ = (#(mult q p) * p) * Fintype.card (Fin k → ZMod q) := by rw [h2]; ring
        _ ≤ (3 * q) * Fintype.card (Fin k → ZMod q) := by gcongr
        _ = _ := by ring
  have h2 : ∑ w, #{x ∈ low F w ×ˢ low F w | x.1 ≠ x.2 ∧ red p F w x.1 = red p F w x.2}
      ≤ ∑ x : ι × ι, #(T x) ^ 2 := by
    calc _ ≤ ∑ w : (Fin k → ZMod q) × (Fin k → ZMod q),
          #{x : ι × ι | w.1 ∈ T x ∧ w.2 ∈ T x} := by
          refine sum_le_sum fun w _ => card_le_card fun x hx => ?_
          simp only [mem_filter, red, Prod.mk.injEq, hT, mem_univ, true_and] at hx ⊢
          exact ⟨⟨hx.2.1, hx.2.2.1⟩, hx.2.1, hx.2.2.2⟩
      _ = _ := by
          simp_rw [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [← card_filter, sq, ← card_product, ← univ_product_univ]
          refine (congrArg card (filter_product (s := univ) (t := univ)
            (fun t : Fin k → ZMod q => t ∈ T x) (fun t => t ∈ T x))).trans ?_
          simp only [filter_univ_mem]
  calc _ ≤ p ^ 2 * ∑ x : ι × ι, #(T x) ^ 2 := by gcongr
    _ = ∑ x : ι × ι, (p * #(T x)) ^ 2 := by rw [mul_sum]; simp_rw [mul_pow]
    _ ≤ ∑ _x : ι × ι, (3 * Fintype.card (Fin k → ZMod q)) ^ 2 :=
        sum_le_sum fun x _ => Nat.pow_le_pow_left (h1 x) 2
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul]; ring

/-- The additive core: `N` points of `(ZMod q) ^ k` contain at least `N / (8 p)` points that form a
Sidon set, if `p` is a prime with `p ^ 2 ≥ 72 N`. -/
lemma core (hp2 : p ≠ 2) (hpq : p < q) (F : ι → Fin k → ZMod q) (hF : Function.Injective F)
    (hN : 72 * Fintype.card ι ≤ p ^ 2) :
    ∃ S : Finset ι, Fintype.card ι ≤ 8 * p * #S ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      F a + F b = F c + F d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set N := Fintype.card ι
  obtain ⟨w, hw⟩ : ∃ w, N + 8 * #{x ∈ low F w ×ˢ low F w | x.1 ≠ x.2 ∧ red p F w x.1 = red p F w x.2}
      ≤ 8 * #(low F w) := by
    by_contra! h
    have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := (Fin k → ZMod q) × (Fin k → ZMod q)))
      fun w _ => h w
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_prod,
      smul_eq_mul] at h1
    have h2 := sum_low F
    have h3 := sum_coll hpq F hF
    set M := Fintype.card (Fin k → ZMod q)
    set X := ∑ w, #{x ∈ low F w ×ˢ low F w | x.1 ≠ x.2 ∧ red p F w x.1 = red p F w x.2}
    have h4 : 8 * X ≤ N * M ^ 2 := by
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp 2)
      calc p ^ 2 * (8 * X) = 8 * (p ^ 2 * X) := by ring
        _ ≤ 8 * (9 * N ^ 2 * M ^ 2) := by gcongr
        _ = (72 * N) * (N * M ^ 2) := by ring
        _ ≤ p ^ 2 * (N * M ^ 2) := by gcongr
    change N * M ^ 2 ≤ _ at h2
    nlinarith
  obtain ⟨R, hRL, hinj, hR⟩ := deletion (low F w) (red p F w)
  have hNR : N ≤ 8 * #R := by omega
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset (ZMod p)),
      #R ≤ p * #{a ∈ R | (red p F w a).2 - (red p F w a).1 ^ 2 = c} := by
    by_contra! h
    have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := ZMod p)) h
    rw [← mul_sum, ← card_eq_sum_card_fiberwise (by intro a _; simp), sum_const, card_univ,
      ZMod.card, smul_eq_mul] at h1
    exact lt_irrefl _ h1
  refine ⟨{a ∈ R | (red p F w a).2 - (red p F w a).1 ^ 2 = c}, by nlinarith, ?_⟩
  have key : ∀ t : Fin k → ZMod q, ∀ a b c d : ι, 2 * (t ⬝ᵥ F a).val < q → 2 * (t ⬝ᵥ F b).val < q →
      2 * (t ⬝ᵥ F c).val < q → 2 * (t ⬝ᵥ F d).val < q → F a + F b = F c + F d →
      (((t ⬝ᵥ F a).val : ℕ) : ZMod p) + ((t ⬝ᵥ F b).val : ℕ)
        = ((t ⬝ᵥ F c).val : ℕ) + ((t ⬝ᵥ F d).val : ℕ) := by
    intro t a b c d ha hb hc hd h
    have h1 := congrArg (fun v => (t ⬝ᵥ v).val) h
    simp only [dotProduct_add] at h1
    rw [ZMod.val_add_of_lt (by omega), ZMod.val_add_of_lt (by omega)] at h1
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) h1
  intro a ha b hb c' hc' d hd h
  simp only [mem_filter] at ha hb hc' hd
  have la := hRL ha.1; have lb := hRL hb.1; have lc := hRL hc'.1; have ld := hRL hd.1
  simp only [low, mem_filter, mem_univ, true_and] at la lb lc ld
  have e1 : (red p F w a).1 + (red p F w b).1 = (red p F w c').1 + (red p F w d).1 :=
    key w.1 a b c' d la.1 lb.1 lc.1 ld.1 h
  have e2 : (red p F w a).2 + (red p F w b).2 = (red p F w c').2 + (red p F w d).2 :=
    key w.2 a b c' d la.2 lb.2 lc.2 ld.2 h
  have e3 : (red p F w a).1 ^ 2 + (red p F w b).1 ^ 2
      = (red p F w c').1 ^ 2 + (red p F w d).1 ^ 2 := by
    linear_combination e2 - ha.2 - hb.2 + hc'.2 + hd.2
  have eq : ∀ x ∈ R, ∀ y ∈ R, (red p F w x).2 - (red p F w x).1 ^ 2 = c →
      (red p F w y).2 - (red p F w y).1 ^ 2 = c → (red p F w x).1 = (red p F w y).1 → x = y := by
    intro x hx y hy h1 h2 h3
    refine hinj hx hy (Prod.ext h3 ?_)
    rw [h3] at h1; linear_combination h1 - h2
  rcases parabola hp2 e1 e3 with ⟨u, v⟩ | ⟨u, v⟩
  · exact .inl ⟨eq a ha.1 c' hc'.1 ha.2 hc'.2 u, eq b hb.1 d hd.1 hb.2 hd.2 v⟩
  · exact .inr ⟨eq a ha.1 d hd.1 ha.2 hd.2 u, eq b hb.1 c' hc'.1 hb.2 hc'.2 v⟩

end core

/-- Every finite set of reals with `72 |A| ≤ p ^ 2` has a Sidon subset with `|A| ≤ 8 p |S|`. -/
lemma exists_sidon (A : Finset ℝ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hN : 72 * #A ≤ p ^ 2) :
    ∃ S ⊆ A, IsSidon (S : Set ℝ) ∧ #A ≤ 8 * p * #S := by
  classical
  obtain ⟨q, hq, hpq, k, f, hf⟩ := exists_hom A p
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  let e : A → Submodule.span ℤ (A : Set ℝ) := fun a => ⟨a, Submodule.subset_span a.2⟩
  obtain ⟨S, hS, hs⟩ := core (p := p) hp2 hpq (fun a : A => f (e a))
    (fun a b h => Subtype.ext
      (congrArg (fun x : Submodule.span ℤ (A : Set ℝ) => (x : ℝ)) (hf (e a) (e b) a.2 b.2 h)))
    (by rwa [Fintype.card_coe])
  refine ⟨S.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.1 hx
    exact a.2
  · intro a ha b hb c hc d hd h
    simp only [coe_map, Function.Embedding.subtype_apply, Set.mem_image, mem_coe] at ha hb hc hd
    obtain ⟨a, ha, rfl⟩ := ha; obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨c, hc, rfl⟩ := hc; obtain ⟨d, hd, rfl⟩ := hd
    have he : e a + e c = e b + e d := Subtype.ext h
    rcases hs a ha c hc b hb d hd (by simp only [← map_add, he]) with ⟨u, v⟩ | ⟨u, v⟩
    · exact .inl ⟨by rw [u], by rw [v]⟩
    · exact .inr ⟨by rw [u], by rw [v]⟩
  · rwa [card_map, ← Fintype.card_coe A]

/-- A Sidon subset of `{0, …, N - 1}` has at most `2 √N` elements. -/
lemma sidon_le {N : ℕ} {S : Finset ℝ} (hS : IsSidon (S : Set ℝ))
    (hN : S ⊆ (range N).image (Nat.cast : ℕ → ℝ)) : #S ^ 2 ≤ 4 * N := by
  classical
  have h1 : #(S ×ˢ S) ≤ 2 * #((S ×ˢ S).image fun x => x.1 + x.2) := by
    refine card_le_mul_card_image _ 2 fun s hs => ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hs
    rw [mem_product] at hab
    refine (card_le_card (t := {(a, b), (b, a)}) ?_).trans card_le_two
    rintro ⟨c, d⟩ h
    simp only [mem_filter, mem_product] at h
    rcases hS c h.1.1 a hab.1 d h.1.2 b hab.2 h.2 with ⟨u, v⟩ | ⟨u, v⟩ <;> simp [u, v]
  have h2 : #((S ×ˢ S).image fun x => x.1 + x.2) ≤ 2 * N := by
    refine (card_le_card (t := (range (2 * N)).image (Nat.cast : ℕ → ℝ)) ?_).trans
      (card_image_le.trans (card_range _).le)
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hs
    rw [mem_product] at hab
    obtain ⟨i, hi, hi'⟩ := mem_image.1 (hN hab.1)
    obtain ⟨j, hj, hj'⟩ := mem_image.1 (hN hab.2)
    rw [mem_range] at hi hj
    exact mem_image.2 ⟨i + j, mem_range.2 (by omega), by push_cast; rw [hi', hj']⟩
  rw [card_product] at h1; nlinarith

lemma ell_spec (N : ℕ) : UniformSidonSubsetSize N (ell N) := by
  classical
  unfold ell
  refine Nat.findGreatest_spec (P := UniformSidonSubsetSize N) (Nat.zero_le N) ?_
  exact fun A _ => ⟨∅, empty_subset _, by intro a ha; simp at ha, card_empty⟩

lemma ell_upper (N : ℕ) : ell N ^ 2 ≤ 4 * N := by
  classical
  obtain ⟨S, hSA, hS, hc⟩ := ell_spec N ((range N).image (Nat.cast : ℕ → ℝ))
    (by rw [card_image_of_injective _ Nat.cast_injective, card_range])
  rw [← hc]; exact sidon_le hS hSA

lemma ell_lower {N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hN : 72 * N ≤ p ^ 2) :
    N ≤ 8 * p * ell N := by
  classical
  have hp0 : 0 < 8 * p := by have := hp.pos; omega
  have h0 : N ≤ 8 * p * (N ⌈/⌉ (8 * p)) := by
    have := (ceilDiv_le_iff_le_smul hp0 (b := N) (c := N ⌈/⌉ (8 * p))).1 le_rfl
    simpa using this
  refine h0.trans (Nat.mul_le_mul_left _ ?_)
  unfold ell
  refine Nat.le_findGreatest ?_ ?_
  · rw [ceilDiv_le_iff_le_smul hp0, smul_eq_mul]; nlinarith
  · rintro A rfl
    obtain ⟨S, hSA, hS, hc⟩ := exists_sidon A hp hp2 hN
    obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq
      ((ceilDiv_le_iff_le_smul hp0 (b := #A) (c := #S)).2 (by simpa using hc))
    exact ⟨T, hTS.trans hSA, fun a ha b hb c hc d hd =>
      hS a (hTS ha) b (hTS hb) c (hTS hc) d (hTS hd), hT⟩

/-- Let $\ell(N)$ be maximal such that every $N$-element finite set of reals contains a Sidon
subset of cardinality $\ell(N)$. Komlós, Sulyok, and Szemerédi proved that
$\ell(N) = \Theta(\sqrt N)$. -/
theorem erdos_530.parts.i :
    (fun N : ℕ => (ℓ N : ℝ)) =Θ[atTop] (fun N : ℕ => (N : ℝ).sqrt) := by
  constructor
  · refine .of_bound 2 (.of_forall fun N => ?_)
    have h : ((ell N : ℝ)) ^ 2 ≤ 4 * N := by exact_mod_cast ell_upper N
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  · refine .of_bound 288 ((eventually_ge_atTop 1).mono fun N hN => ?_)
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (9 * (Nat.sqrt N + 1)) (by omega)
    have h3 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have h4 := ell_lower hp (by omega) (N := N) (by nlinarith)
    have hs : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.2 hN
    have h5 : N ≤ 288 * Nat.sqrt N * ell N := h4.trans (Nat.mul_le_mul_right _ (by omega))
    have h6 : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h7 : (N : ℝ) ≤ 288 * Nat.sqrt N * ell N := by exact_mod_cast h5
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hpos : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
    refine le_of_mul_le_mul_right ?_ hpos
    rw [Real.mul_self_sqrt (by positivity)]
    calc (N : ℝ) ≤ 288 * Nat.sqrt N * ell N := h7
      _ ≤ 288 * √(N : ℝ) * ell N := by gcongr
      _ = _ := by ring

end Erdos530

end
