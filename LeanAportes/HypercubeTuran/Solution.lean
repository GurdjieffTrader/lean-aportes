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

/-! `SimpleGraph.hypercube` is copied from google-deepmind/formal-conjectures (commit e67fd72ee),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean. Only the proof that adjacency
is symmetric is different: the original one, `by simp [eq_comm]`, leaves an auxiliary lemma with the
name of the module, which Comparator would read as a difference. The statement
`erdos_576.variants.janzer_sudakov` is copied verbatim from FormalConjectures/ErdosProblems/576.lean
at the same commit, without the `@[category]` attribute.

* [JaSu22] O. Janzer and B. Sudakov, *On the Turán number of the hypercube*, Forum Math. Sigma 12
  (2024), e38, arXiv:2211.02015.
* H. Hatami, *Graph norms and Sidorenko's conjecture*, Israel J. Math. 175 (2010), pp. 125--150.
-/

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h
  loopless.irrefl _ := by simp

end SimpleGraph

open Finset SimpleGraph Filter Asymptotics

namespace CubeTuran

section Hom
variable {W V : Type} [Fintype W] [Fintype V]

open Classical in
/-- Homomorphisms from `H` to `G` that are constant on `R`. -/
noncomputable def homs (H : SimpleGraph W) (G : SimpleGraph V) (R : Set W) : Finset (W → V) :=
  univ.filter fun f ↦ (∀ x y, H.Adj x y → G.Adj (f x) (f y)) ∧ ∀ x ∈ R, ∀ y ∈ R, f x = f y

theorem mem_homs {H : SimpleGraph W} {G : SimpleGraph V} {R : Set W} {f : W → V} :
    f ∈ homs H G R ↔ (∀ x y, H.Adj x y → G.Adj (f x) (f y)) ∧ ∀ x ∈ R, ∀ y ∈ R, f x = f y := by
  simp [homs]

theorem homs_mono {H : SimpleGraph W} {G : SimpleGraph V} {R S : Set W} (h : R ⊆ S) :
    homs H G S ⊆ homs H G R := fun f hf ↦ by
  rw [mem_homs] at hf ⊢
  exact ⟨hf.1, fun x hx y hy ↦ hf.2 x (h hx) y (h hy)⟩

/-- A reflection of `H`: an involutive automorphism `φ` whose moved points split into `B` and
`φ(B)`, with no edge between them. -/
structure Reflection (H : SimpleGraph W) where
  φ : W → W
  B : Set W
  invol : ∀ x, φ (φ x) = x
  adj : ∀ x y, H.Adj x y → H.Adj (φ x) (φ y)
  swap : ∀ x, φ x ≠ x → (φ x ∈ B ↔ x ∉ B)
  fix : ∀ x ∈ B, φ x ≠ x
  sep : ∀ x y, x ∈ B → φ y ∈ B → ¬ H.Adj x y

variable {H : SimpleGraph W} (r : Reflection H) (G : SimpleGraph V)

/-- The points of `R` seen from the side opposite to `B`. -/
def Reflection.fold (R : Set W) : Set W := {x | (x ∉ r.B ∧ x ∈ R) ∨ (x ∈ r.B ∧ r.φ x ∈ R)}

/-- The reflection with the two sides exchanged. -/
def Reflection.flip : Reflection H where
  φ := r.φ
  B := {x | r.φ x ∈ r.B}
  invol := r.invol
  adj := r.adj
  swap x hx := by
    have h1 := r.swap x hx
    simp only [Set.mem_ofPred_eq, r.invol]
    tauto
  fix x hx h := by
    have : r.φ x ∈ r.B := hx
    exact r.fix _ this (by rw [r.invol, h])
  sep x y hx hy h := by
    have hy' : y ∈ r.B := by simpa [r.invol] using hy
    exact r.sep y x hy' hx h.symm

open Classical in
/-- The half homomorphisms with values `κ` on the mirror and constant value `v` on `P`. -/
noncomputable def half (P : Set W) (q : (W → Option V) × V) : Finset (W → V) :=
  univ.filter fun g ↦ (∀ x y, H.Adj x y → G.Adj (g x) (g y)) ∧ (∀ x, g (r.φ x) = g x) ∧
    (∀ x, q.1 x = if r.φ x = x then some (g x) else none) ∧ ∀ x ∈ P, g x = q.2

open Classical in
theorem mem_half {P : Set W} {q : (W → Option V) × V} {g : W → V} :
    g ∈ half r G P q ↔ (∀ x y, H.Adj x y → G.Adj (g x) (g y)) ∧ (∀ x, g (r.φ x) = g x) ∧
    (∀ x, q.1 x = if r.φ x = x then some (g x) else none) ∧ ∀ x ∈ P, g x = q.2 := by
  simp only [half, mem_filter, mem_univ, true_and]

theorem half_agree {P P' : Set W} {q : (W → Option V) × V} {g g' : W → V}
    (hg : g ∈ half r G P q) (hg' : g' ∈ half r G P' q) {x : W} (hx : r.φ x = x) : g x = g' x := by
  have h1 := ((mem_half r G).1 hg).2.2.1 x
  have h2 := ((mem_half r G).1 hg').2.2.1 x
  rw [ite_eq_left hx] at h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

open Classical in
theorem sum_sq_half_le (P : Set W) (hP : P.Nonempty) :
    ∑ q, (half r G P q).card ^ 2 ≤ (homs H G P).card := by
  classical
  obtain ⟨p, hp⟩ := hP
  have hcard : ∑ q, (half r G P q).card ^ 2 =
      ((univ : Finset ((W → Option V) × V)).sigma fun q ↦ half r G P q ×ˢ half r G P q).card := by
    rw [card_sigma]
    exact sum_congr rfl fun q _ ↦ by rw [card_product, sq]
  rw [hcard]
  let glue : (Σ _ : (W → Option V) × V, (W → V) × (W → V)) → W → V :=
    fun s x ↦ if x ∈ r.B then s.2.2 x else s.2.1 x
  refine card_le_card_of_injOn glue ?_ ?_
  · rintro ⟨q, g, g'⟩ hs
    simp only [coe_sigma, Set.mem_sigma_iff, coe_product, Set.mem_prod, mem_coe] at hs
    obtain ⟨-, hg, hg'⟩ := hs
    have key : ∀ x, r.φ x = x → g x = g' x := fun x hx ↦ half_agree r G hg hg' hx
    obtain ⟨a1, a2, a3, a4⟩ := (mem_half r G).1 hg
    obtain ⟨b1, b2, b3, b4⟩ := (mem_half r G).1 hg'
    rw [mem_coe, mem_homs]
    have hval : ∀ x ∈ P, glue ⟨q, g, g'⟩ x = q.2 := fun x hx ↦ by
      by_cases h : x ∈ r.B
      · simpa [glue, h] using b4 x hx
      · simpa [glue, h] using a4 x hx
    refine ⟨fun x y hxy ↦ ?_, fun x hx y hy ↦ (hval x hx).trans (hval y hy).symm⟩
    by_cases hx : x ∈ r.B <;> by_cases hy : y ∈ r.B
    · simpa [glue, hx, hy] using b1 x y hxy
    · have hy' : r.φ y = y := by
        by_contra hne
        exact r.sep x y hx ((r.swap y hne).2 hy) hxy
      simpa [glue, hx, hy, key y hy'] using b1 x y hxy
    · have hx' : r.φ x = x := by
        by_contra hne
        exact r.sep y x hy ((r.swap x hne).2 hx) hxy.symm
      simpa [glue, hx, hy, key x hx'] using b1 x y hxy
    · simpa [glue, hx, hy] using a1 x y hxy
  · rintro ⟨q, g, g'⟩ hs ⟨q', k, k'⟩ hs' heq
    simp only [coe_sigma, Set.mem_sigma_iff, coe_product, Set.mem_prod, mem_coe] at hs hs'
    obtain ⟨-, hg, hg'⟩ := hs
    obtain ⟨-, hk, hk'⟩ := hs'
    obtain ⟨a1, a2, a3, a4⟩ := (mem_half r G).1 hg
    obtain ⟨b1, b2, b3, b4⟩ := (mem_half r G).1 hg'
    obtain ⟨c1, c2, c3, c4⟩ := (mem_half r G).1 hk
    obtain ⟨d1, d2, d3, d4⟩ := (mem_half r G).1 hk'
    have hB : ∀ x ∈ r.B, g' x = k' x := fun x hx ↦ by
      simpa [glue, hx] using congrFun heq x
    have hA : ∀ x, x ∉ r.B → g x = k x := fun x hx ↦ by
      simpa [glue, hx] using congrFun heq x
    have e1 : g = k := by
      funext x
      by_cases hx : x ∈ r.B
      · have h1 := r.swap x (r.fix x hx)
        rw [← a2 x, ← c2 x]
        exact hA _ (by tauto)
      · exact hA x hx
    subst e1
    have e3 : q = q' := by
      refine Prod.ext (funext fun x ↦ by rw [a3 x, c3 x]) ?_
      rw [← a4 p hp, ← c4 p hp]
    subst e3
    have e2 : g' = k' := by
      funext x
      by_cases hx : x ∈ r.B
      · exact hB x hx
      · by_cases hf : r.φ x = x
        · rw [← half_agree r G hg hg' hf, ← half_agree r G hg hk' hf]
        · rw [← b2 x, ← d2 x]
          exact hB _ ((r.swap x hf).2 hx)
    subst e2
    rfl

open Classical in
theorem card_homs_le_sum (R : Set W) (hR : R.Nonempty) :
    (homs H G R).card ≤
      ∑ q, (half r G (r.fold R) q).card * (half r G (r.flip.fold R) q).card := by
  classical
  obtain ⟨p, hp⟩ := hR
  have hcard : ∑ q, (half r G (r.fold R) q).card * (half r G (r.flip.fold R) q).card =
      ((univ : Finset ((W → Option V) × V)).sigma
        fun q ↦ half r G (r.fold R) q ×ˢ half r G (r.flip.fold R) q).card := by
    rw [card_sigma]
    exact sum_congr rfl fun q _ ↦ by rw [card_product]
  rw [hcard]
  let fA : (W → V) → W → V := fun f x ↦ if x ∈ r.B then f (r.φ x) else f x
  let fB : (W → V) → W → V := fun f x ↦ if r.φ x ∈ r.B then f (r.φ x) else f x
  have notboth : ∀ x, x ∈ r.B → r.φ x ∉ r.B := fun x hx ↦ by
    have h1 := r.swap x (r.fix x hx)
    tauto
  refine card_le_card_of_injOn
    (fun f ↦ ⟨(fun x ↦ if r.φ x = x then some (f x) else none, f p), fA f, fB f⟩) ?_ ?_
  · intro f hf
    rw [mem_coe, mem_homs] at hf
    obtain ⟨h1, h2⟩ := hf
    simp only [coe_sigma, Set.mem_sigma_iff, coe_product, Set.mem_prod, mem_coe,
      true_and, coe_univ, Set.mem_univ]
    constructor
    · refine (mem_half r G).2 ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hx : x ∈ r.B <;> by_cases hy : y ∈ r.B
        · simpa [fA, hx, hy] using h1 _ _ (r.adj x y hxy)
        · have hy' : r.φ y = y := by
            by_contra hne
            exact r.sep x y hx ((r.swap y hne).2 hy) hxy
          simpa [fA, hx, hy, hy'] using h1 _ _ (r.adj x y hxy)
        · have hx' : r.φ x = x := by
            by_contra hne
            exact r.sep y x hy ((r.swap x hne).2 hx) hxy.symm
          simpa [fA, hx, hy, hx'] using h1 _ _ (r.adj x y hxy)
        · simpa [fA, hx, hy] using h1 _ _ hxy
      · by_cases hx : x ∈ r.B
        · simp [fA, hx, notboth x hx]
        · by_cases hf : r.φ x = x
          · rw [hf]
          · simp [fA, hx, (r.swap x hf).2 hx, r.invol]
      · by_cases hf : r.φ x = x
        · have : x ∉ r.B := fun h ↦ r.fix x h hf
          simp [hf, fA, this]
        · simp [hf]
      · rcases hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
        · simpa [fA, hx] using h2 x hx' p hp
        · simpa [fA, hx] using h2 _ hx' p hp
    · refine (mem_half r G).2 ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hx : r.φ x ∈ r.B <;> by_cases hy : r.φ y ∈ r.B
        · simpa [fB, hx, hy] using h1 _ _ (r.adj x y hxy)
        · have hy' : r.φ y = y := by
            by_contra hne
            have h3 := r.swap y hne
            exact r.sep y x (by tauto) hx hxy.symm
          have hyB : y ∉ r.B := by rwa [hy'] at hy
          simpa [fB, hx, hyB, hy'] using h1 _ _ (r.adj x y hxy)
        · have hx' : r.φ x = x := by
            by_contra hne
            have h3 := r.swap x hne
            exact r.sep x y (by tauto) hy hxy
          have hxB : x ∉ r.B := by rwa [hx'] at hx
          simpa [fB, hy, hxB, hx'] using h1 _ _ (r.adj x y hxy)
        · simpa [fB, hx, hy] using h1 _ _ hxy
      · by_cases hx : r.φ x ∈ r.B
        · have := notboth _ hx
          rw [r.invol] at this
          simp [fB, hx, this, r.invol]
        · by_cases hf : r.φ x = x
          · rw [hf]
          · have h3 := r.swap x hf
            have : x ∈ r.B := by tauto
            simp [fB, hx, this, r.invol]
      · by_cases hf : r.φ x = x
        · simp [hf, fB]
        · simp [hf]
      · rcases hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
        · have hx : r.φ x ∉ r.B := hx
          simpa [fB, hx] using h2 x hx' p hp
        · have hx : r.φ x ∈ r.B := hx
          have hx' : r.φ x ∈ R := hx'
          simpa [fB, hx] using h2 _ hx' p hp
  · intro f _ f' _ heq
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨-, hA, hB⟩ := heq
    funext x
    by_cases hx : x ∈ r.B
    · simpa [fB, notboth x hx] using congrFun hB x
    · simpa [fA, hx] using congrFun hA x

/-- The reflection inequality (Lemma 2.11 of Janzer and Sudakov). -/
theorem sq_card_homs_le (R : Set W) (h1 : ∃ x ∈ R, x ∉ r.B) (h2 : ∃ x ∈ R, r.φ x ∉ r.B) :
    (homs H G R).card ^ 2 ≤ (homs H G (r.fold R)).card * (homs H G ∅).card := by
  classical
  obtain ⟨x, hx, hxB⟩ := h1
  obtain ⟨y, hy, hyB⟩ := h2
  calc (homs H G R).card ^ 2
      ≤ (∑ q, (half r G (r.fold R) q).card * (half r G (r.flip.fold R) q).card) ^ 2 :=
        Nat.pow_le_pow_left (card_homs_le_sum r G R ⟨x, hx⟩) 2
    _ ≤ (∑ q, (half r G (r.fold R) q).card ^ 2) * ∑ q, (half r G (r.flip.fold R) q).card ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (homs H G (r.fold R)).card * (homs H G ∅).card := by
        refine Nat.mul_le_mul (sum_sq_half_le r G _ ⟨x, Or.inl ⟨hxB, hx⟩⟩) ?_
        exact (sum_sq_half_le r G _ ⟨y, Or.inl ⟨hyB, hy⟩⟩).trans
          (card_le_card (homs_mono (Set.empty_subset _)))

end Hom

section Darts
variable {V : Type} [Fintype V]

open Classical in
/-- Ordered pairs of adjacent vertices. -/
noncomputable def darts (G : SimpleGraph V) : Finset (V × V) := univ.filter fun p ↦ G.Adj p.1 p.2

theorem mem_darts {G : SimpleGraph V} {p : V × V} : p ∈ darts G ↔ G.Adj p.1 p.2 := by
  simp [darts]

/-- The graph on the ordered edges of `G` whose edges are the squares of `G`. -/
def ladder (G : SimpleGraph V) : SimpleGraph {p : V × V // G.Adj p.1 p.2} where
  Adj p q := G.Adj p.1.1 q.1.1 ∧ G.Adj p.1.2 q.1.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G.irrefl h.1

open Classical in
theorem sum_nbr (G : SimpleGraph V) :
    ∑ b, (univ.filter fun a ↦ G.Adj b a).card = (darts G).card := by
  rw [darts, card_filter, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun b _ ↦ by rw [card_filter]

open Classical in
/-- Counting closed walks of length four, by Cauchy's inequality used twice. -/
theorem darts_pow_four_le (G : SimpleGraph V) :
    (darts G).card ^ 4 ≤ Fintype.card V ^ 4 * (darts (ladder G)).card := by
  set n := Fintype.card V
  let c : V × V → ℕ := fun p ↦ (univ.filter fun b ↦ G.Adj b p.1 ∧ G.Adj b p.2).card
  have h1 : (darts G).card ^ 2 ≤ n * ∑ p : V × V, c p := by
    have : ∑ p : V × V, c p = ∑ b, (univ.filter fun a ↦ G.Adj b a).card ^ 2 := by
      simp only [c, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [sq, sum_mul_sum, ← univ_product_univ, sum_product]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      by_cases hx : G.Adj b x <;> by_cases hy : G.Adj b y <;> simp [hx, hy]
    rw [this, ← sum_nbr G]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : (∑ p : V × V, c p) ^ 2 ≤ n ^ 2 * ∑ p : V × V, c p ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V))) (f := c)
    rwa [card_univ, Fintype.card_prod, ← sq] at this
  have h3 : ∑ p : V × V, c p ^ 2 ≤ (darts (ladder G)).card := by
    have : ∑ p : V × V, c p ^ 2 = ((univ : Finset (V × V)).sigma fun p ↦
        (univ.filter fun b ↦ G.Adj b p.1 ∧ G.Adj b p.2) ×ˢ
          (univ.filter fun b ↦ G.Adj b p.1 ∧ G.Adj b p.2)).card := by
      rw [card_sigma]
      exact sum_congr rfl fun p _ ↦ by rw [card_product, sq]
    rw [this]
    refine card_le_card_of_forall_subsingleton
      (fun s q ↦ q.1.1.1 = s.1.1 ∧ q.1.1.2 = s.2.1 ∧ q.2.1.1 = s.2.2 ∧ q.2.1.2 = s.1.2) ?_ ?_
    · rintro ⟨⟨a, e⟩, b, d⟩ hs
      simp only [mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hs
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
      exact ⟨(⟨(a, b), h1.symm⟩, ⟨(d, e), h4⟩), mem_darts.2 ⟨h3.symm, h2⟩, rfl, rfl, rfl, rfl⟩
    · rintro q - ⟨⟨a, e⟩, b, d⟩ ⟨-, h1, h2, h3, h4⟩ ⟨⟨a', e'⟩, b', d'⟩ ⟨-, h1', h2', h3', h4'⟩
      simp only at h1 h2 h3 h4 h1' h2' h3' h4'
      subst h1 h2 h3 h4 h1' h2' h3' h4'
      rfl
  calc (darts G).card ^ 4 = ((darts G).card ^ 2) ^ 2 := by ring
    _ ≤ (n * ∑ p : V × V, c p) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = n ^ 2 * (∑ p : V × V, c p) ^ 2 := by ring
    _ ≤ n ^ 2 * (n ^ 2 * ∑ p : V × V, c p ^ 2) := Nat.mul_le_mul_left _ h2
    _ = n ^ 4 * ∑ p : V × V, c p ^ 2 := by ring
    _ ≤ n ^ 4 * (darts (ladder G)).card := Nat.mul_le_mul_left _ h3

end Darts

theorem hypercube_cons_adj {k : ℕ} (a b : Bool) (x y : Fin k → Bool) :
    (hypercube (k + 1)).Adj (Fin.cons a x : Fin (k + 1) → Bool) (Fin.cons b y) ↔
      (a ≠ b ∧ x = y) ∨ (a = b ∧ (hypercube k).Adj x y) := by
  change #{i | (Fin.cons a x : Fin (k + 1) → Bool) i ≠ (Fin.cons b y : Fin (k + 1) → Bool) i} = 1 ↔
    (a ≠ b ∧ x = y) ∨ (a = b ∧ #{i | x i ≠ y i} = 1)
  rw [card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← card_filter]
  by_cases hab : a = b
  · simp [hab]
  · simp only [ne_eq, hab, not_false_eq_true, ite_true, true_and, false_and, or_false]
    constructor
    · intro h
      have h0 : #{i | ¬ x i = y i} = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact funext fun i ↦ not_not.1 (h0 (mem_univ i))
    · rintro rfl
      simp

open Classical in
theorem card_homs_ladder_le {V : Type} [Fintype V] (k : ℕ) (G : SimpleGraph V) :
    (homs (hypercube k) (ladder G) ∅).card ≤ (homs (hypercube (k + 1)) G ∅).card := by
  refine card_le_card_of_injOn
    (fun f z ↦ if z 0 then (f (Fin.tail z)).1.1 else (f (Fin.tail z)).1.2) ?_ ?_
  · intro f hf
    rw [mem_coe, mem_homs] at hf ⊢
    refine ⟨fun z w hzw ↦ ?_, by simp⟩
    beta_reduce
    rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail w, hypercube_cons_adj] at hzw
    rcases hzw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      have := (f (Fin.tail w)).2
      cases hz : z 0 <;> cases hw : w 0 <;> simp_all [this.symm]
    · have := hf.1 _ _ h2
      cases hw : w 0 <;> simp [h1, hw, this.1, this.2]
  · intro f _ g _ h
    funext x
    have h1 := congrFun h (Fin.cons true x)
    have h2 := congrFun h (Fin.cons false x)
    simp only [Fin.cons_zero, Fin.tail_cons, ite_true] at h1 h2
    exact Subtype.ext (Prod.ext h1 (by simpa using h2))

theorem card_ladder {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype {p : V × V // G.Adj p.1 p.2}] :
    Fintype.card {p : V × V // G.Adj p.1 p.2} = (darts G).card := by
  classical
  rw [Fintype.card_subtype, darts]

/-- Hypercubes satisfy Sidorenko's inequality (Hatami). The proof is by induction on the
dimension: homomorphisms from `Q_{k+1}` to `G` are homomorphisms from `Q_k` to `ladder G`. -/
theorem sidorenko (k : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    0 < Fintype.card V →
    (Fintype.card V : ℝ) ^ 2 ^ (k + 1) *
        (((darts G).card : ℝ) / (Fintype.card V : ℝ) ^ 2) ^ ((k + 1) * 2 ^ k) ≤
      ((homs (hypercube (k + 1)) G ∅).card : ℝ) := by
  classical
  have base : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ((darts G).card : ℝ) ≤ ((homs (hypercube 1) G ∅).card : ℝ) := fun V _ G ↦ by
    refine le_trans ?_ (Nat.cast_le.2 (card_homs_ladder_le 0 G))
    rw [← card_ladder G]
    have : homs (hypercube 0) (ladder G) ∅ = univ := by
      ext f
      simp only [mem_homs, mem_univ, iff_true]
      refine ⟨fun x y h ↦ ?_, by simp⟩
      rw [Subsingleton.elim x y] at h
      exact absurd h ((hypercube 0).irrefl)
    rw [this, card_univ]
    simp
  induction k with
  | zero =>
    intro V _ G hV
    have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
    refine le_trans (le_of_eq ?_) (base V G)
    simp only [zero_add, pow_one, pow_zero, mul_one]
    field_simp
  | succ k ih =>
    intro V _ G hV
    set n : ℝ := (Fintype.card V : ℝ) with hn
    set D : ℝ := ((darts G).card : ℝ) with hD
    have hn0 : 0 < n := by rw [hn]; exact_mod_cast hV
    have hD0 : 0 ≤ D := by positivity
    rcases hD0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_div, zero_pow (by positivity), mul_zero]
      positivity
    have hcard : (Fintype.card {p : V × V // G.Adj p.1 p.2} : ℝ) = D := by
      rw [card_ladder G]
    have hD' : 0 < Fintype.card {p : V × V // G.Adj p.1 p.2} := by
      rw [← hcard] at hpos
      exact_mod_cast hpos
    refine le_trans ?_ (Nat.cast_le.2 (card_homs_ladder_le (k + 1) G))
    refine le_trans ?_ (ih _ (ladder G) hD')
    rw [hcard]
    have h4 : D ^ 4 ≤ n ^ 4 * ((darts (ladder G)).card : ℝ) := by
      rw [hD, hn]
      exact_mod_cast darts_pow_four_le G
    have hp : (D / n ^ 2) ^ 2 ≤ ((darts (ladder G)).card : ℝ) / D ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc D ^ 2 * D ^ 2 = D ^ 4 := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    calc n ^ 2 ^ (k + 1 + 1) * (D / n ^ 2) ^ ((k + 1 + 1) * 2 ^ (k + 1))
        = D ^ 2 ^ (k + 1) * ((D / n ^ 2) ^ 2) ^ ((k + 1) * 2 ^ k) := by
          have e1 : n ^ 2 ^ (k + 1 + 1) = (n ^ 2) ^ 2 ^ (k + 1) := by
            rw [← pow_mul]; congr 1; ring
          have e2 : ((D / n ^ 2) ^ 2) ^ ((k + 1) * 2 ^ k) = (D / n ^ 2) ^ ((k + 1) * 2 ^ (k + 1)) := by
            rw [← pow_mul]; congr 1; ring
          have e3 : (k + 1 + 1) * 2 ^ (k + 1) = 2 ^ (k + 1) + (k + 1) * 2 ^ (k + 1) := by ring
          rw [e1, e2, e3, pow_add (D / n ^ 2) (2 ^ (k + 1)), ← mul_assoc, ← mul_pow]
          congr 2
          field_simp
      _ ≤ _ := by gcongr

section Count
variable {V : Type} [Fintype V]

open Classical in
/-- Degree of a vertex. -/
noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := (univ.filter fun a ↦ G.Adj v a).card

end Count

section Regularize
variable {V : Type} [Fintype V]

/-- Ordered edges from `S` to `T`. -/
noncomputable def btw (G : SimpleGraph V) (S T : Finset V) : Finset (V × V) :=
  @Finset.filter _ (fun p ↦ p.1 ∈ S ∧ p.2 ∈ T) (Classical.decPred _) (darts G)

theorem mem_btw {G : SimpleGraph V} {S T : Finset V} {p : V × V} :
    p ∈ btw G S T ↔ G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ T := by
  rw [btw, @Finset.mem_filter _ _ (Classical.decPred _), mem_darts]

/-- Cutting `T` into pieces of size `s`. -/
theorem btw_le (G : SimpleGraph V) (S : Finset V) {s : ℕ} (hs : 0 < s) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ T : Finset V, T.card ≤ s → ((btw G S T).card : ℝ) ≤ M) :
    ∀ (n : ℕ) (T : Finset V), T.card = n →
      ((btw G S T).card : ℝ) ≤ (((n / s : ℕ) : ℝ) + 1) * M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT
    rcases le_or_gt n s with hn | hn
    · refine (h T (by omega)).trans ?_
      have : (0 : ℝ) ≤ ((n / s : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨T₀, hT₀, hc⟩ := exists_subset_card_eq (s := T) (n := s) (by omega)
      have h1 := ih (n - s) (by omega) (T \ T₀) (by rw [card_sdiff_of_subset hT₀, hT, hc])
      have h2 := h T₀ hc.le
      have h3 : (btw G S T).card ≤ (btw G S T₀).card + (btw G S (T \ T₀)).card := by
        refine (card_le_card fun p hp ↦ ?_).trans (card_union_le _ _)
        rw [mem_btw] at hp
        rw [mem_union, mem_btw, mem_btw]
        by_cases hp0 : p.2 ∈ T₀
        · exact Or.inl ⟨hp.1, hp.2.1, hp0⟩
        · exact Or.inr ⟨hp.1, hp.2.1, Finset.mem_sdiff.2 ⟨hp.2.2, hp0⟩⟩
      have h4 : n / s = (n - s) / s + 1 := Nat.div_eq_sub_div hs hn.le
      have h3' : ((btw G S T).card : ℝ) ≤ (btw G S T₀).card + (btw G S (T \ T₀)).card := by
        exact_mod_cast h3
      rw [h4]
      push_cast
      linarith

theorem card_btw_univ (G : SimpleGraph V) (S : Finset V) :
    (btw G S univ).card = ∑ v ∈ S, deg G v := by
  classical
  have : btw G S univ = (S.sigma fun v ↦ univ.filter fun a ↦ G.Adj v a).map
      ⟨fun p ↦ (p.1, p.2), fun p q h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Sigma.ext h1 (heq_of_eq h2)⟩ := by
    ext p
    simp only [mem_btw, mem_univ, and_true, Finset.mem_map, mem_sigma, mem_filter, true_and]
    constructor
    · exact fun h ↦ ⟨⟨p.1, p.2⟩, ⟨h.2, h.1⟩, rfl⟩
    · rintro ⟨q, h, rfl⟩
      exact ⟨h.2, h.1⟩
  rw [this, card_map, card_sigma]
  refine sum_congr rfl fun v _ ↦ ?_
  unfold deg
  congr!

theorem sum_deg (G : SimpleGraph V) : ∑ v, deg G v = (darts G).card := sum_nbr G

omit [Fintype V] in
theorem free_of_map {W V' : Type} {H : SimpleGraph W} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f) (h : ∀ x y, G'.Adj x y → G.Adj (f x) (f y))
    (hG : H.Free G) : H.Free G' := by
  rintro ⟨g⟩
  exact hG ⟨⟨⟨fun x ↦ f (g x), fun {a b} hab ↦ h _ _ (g.toHom.map_adj hab)⟩,
    hf.comp g.injective⟩⟩

/-- Edges between two small sets, in terms of the bound for small graphs. -/
theorem btw_small {W : Type} {H : SimpleGraph W} {n : ℕ} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (ih : ∀ m < n, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = m → H.Free G →
      ((darts G).card : ℝ) ≤ C * (m : ℝ) ^ a)
    (G : SimpleGraph V) (hG : H.Free G) {s : ℕ} (hs : 2 * s < n) (S T : Finset V)
    (hS : S.card ≤ s) (hT : T.card ≤ s) :
    ((btw G S T).card : ℝ) ≤ C * (2 * (s : ℝ)) ^ a := by
  classical
  have hU : (S ∪ T).card ≤ 2 * s := (card_union_le _ _).trans (by omega)
  have h1 := ih (S ∪ T).card (by omega) {x // x ∈ S ∪ T} (G.comap Subtype.val)
    (Fintype.card_coe _) (free_of_map Subtype.val Subtype.val_injective (fun _ _ h ↦ h) hG)
  have h2 : (btw G S T).card ≤ (darts (G.comap (Subtype.val : {x // x ∈ S ∪ T} → V))).card := by
    refine (card_le_card (t := (darts (G.comap (Subtype.val : {x // x ∈ S ∪ T} → V))).image
      fun p ↦ (p.1.1, p.2.1)) fun p hp ↦ ?_).trans card_image_le
    rw [mem_btw] at hp
    exact mem_image.2 ⟨(⟨p.1, mem_union_left _ hp.2.1⟩, ⟨p.2, mem_union_right _ hp.2.2⟩),
      mem_darts.2 hp.1, rfl⟩
  calc ((btw G S T).card : ℝ) ≤ _ := Nat.cast_le.2 h2
    _ ≤ _ := h1
    _ ≤ C * (2 * (s : ℝ)) ^ a := by
        gcongr
        exact_mod_cast hU

/-- The graph without the edges that meet `S`. -/
def cut (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ S ∧ y ∉ S
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := G.irrefl h.1

theorem darts_le_cut (G : SimpleGraph V) (S : Finset V) :
    (darts G).card ≤ (darts (cut G S)).card + 2 * (btw G S univ).card := by
  classical
  have h1 : darts G ⊆ (darts (cut G S) ∪ btw G S univ) ∪ (btw G S univ).image Prod.swap := by
    intro p hp
    rw [mem_darts] at hp
    rw [mem_union, mem_union, mem_darts, mem_btw, mem_image]
    by_cases h1 : p.1 ∈ S
    · exact Or.inl (Or.inr ⟨hp, h1, mem_univ _⟩)
    · by_cases h2 : p.2 ∈ S
      · exact Or.inr ⟨p.swap, mem_btw.2 ⟨hp.symm, h2, mem_univ _⟩, Prod.swap_swap p⟩
      · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
  have h2 := card_le_card h1
  have h3 := card_union_le (darts (cut G S) ∪ btw G S univ) ((btw G S univ).image Prod.swap)
  have h4 := card_union_le (darts (cut G S)) (btw G S univ)
  have h5 : ((btw G S univ).image Prod.swap).card ≤ (btw G S univ).card := card_image_le
  omega

theorem deg_cut_le (G : SimpleGraph V) (S : Finset V) (v : V) : deg (cut G S) v ≤ deg G v := by
  classical
  unfold deg
  exact card_le_card fun a ha ↦ by
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩

theorem deg_cut_mem (G : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S) :
    deg (cut G S) v = 0 := by
  classical
  unfold deg
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun a _ h ↦ h.2.1 hv

theorem darts_le_sq (G : SimpleGraph V) : (darts G).card ≤ Fintype.card V ^ 2 := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_prod, sq]

/-- A bound for almost regular graphs gives a bound for all graphs, for exponents that are at
least `3/2`. This replaces the regularization lemmas of Erdős and Simonovits and of Jiang and
Yepremyan: the vertices of large degree are few, and by induction they meet few edges. -/
theorem regularize {W : Type} {H : SimpleGraph W} {a C₂ : ℝ} (ha : 3 / 2 ≤ a) (hC₂ : 0 < C₂)
    (hreg : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < Fintype.card V → H.Free G →
      (∀ v, (deg G v : ℝ) ≤ 4096 * (darts G).card / Fintype.card V) →
      ((darts G).card : ℝ) ≤ C₂ * (Fintype.card V : ℝ) ^ a) :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n → H.Free G →
      ((darts G).card : ℝ) ≤ (2 * C₂ + 4096 ^ 2) * (n : ℝ) ^ a := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hV hG
    set C : ℝ := 2 * C₂ + 4096 ^ 2 with hC
    have hC0 : 0 < C := by positivity
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · have := darts_le_sq G
      rw [hV, h0] at this
      have h1 : (darts G).card = 0 := by omega
      rw [h1]
      push_cast
      positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    rcases le_or_gt n 4096 with hsmall | hbig
    · have h1 : ((darts G).card : ℝ) ≤ (n : ℝ) ^ 2 := by
        have := darts_le_sq G
        rw [hV] at this
        exact_mod_cast this
      have h2 : (n : ℝ) ^ 2 ≤ 4096 ^ 2 := by
        have : (n : ℝ) ≤ 4096 := by exact_mod_cast hsmall
        gcongr
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow hn1 (by linarith)
      calc ((darts G).card : ℝ) ≤ 4096 ^ 2 := h1.trans h2
        _ ≤ C * 1 := by rw [hC]; linarith
        _ ≤ C * (n : ℝ) ^ a := by gcongr
    by_contra hcon
    push Not at hcon
    set D : ℝ := ((darts G).card : ℝ) with hD
    have hD0 : 0 < D := lt_trans (by positivity) hcon
    set s : ℕ := n / 2048 with hs
    have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hsn : (s : ℝ) ≤ n / 2048 := by
      rw [hs]; exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := n) (n := 2048))
    let S : Finset V := univ.filter fun v ↦ 2048 * D / n < deg G v
    have hsum : ((btw G S univ).card : ℝ) = ∑ v ∈ S, (deg G v : ℝ) := by
      rw [card_btw_univ]; push_cast; rfl
    have hSs : S.card ≤ s := by
      rw [hs, Nat.le_div_iff_mul_le (by norm_num)]
      have h1 : (S.card : ℝ) * (2048 * D / n) ≤ D := by
        calc (S.card : ℝ) * (2048 * D / n) = ∑ _v ∈ S, 2048 * D / n := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ S, (deg G v : ℝ) := sum_le_sum fun v hv ↦ (mem_filter.1 hv).2.le
          _ ≤ ∑ v, (deg G v : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
          _ = D := by rw [hD, ← sum_deg G]; push_cast; rfl
      rw [mul_div_assoc', div_le_iff₀ hn0] at h1
      have h2 : (S.card : ℝ) * 2048 ≤ n := by
        refine le_of_mul_le_mul_left ?_ hD0
        linarith
      exact_mod_cast h2
    have hM : 0 ≤ C * (2 * (s : ℝ)) ^ a := by positivity
    have h2s : 2 * s < n := by omega
    have hbtw := btw_le G S hs1 hM
      (fun T hT ↦ btw_small hC0.le (by linarith) ih G hG h2s S T hSs hT) n univ
      (by rw [card_univ, hV])
    have hfew : 4 * ((btw G S univ).card : ℝ) ≤ C * (n : ℝ) ^ a := by
      have h1 : ((n / s : ℕ) : ℝ) + 1 ≤ 2 * n / s := by
        have h2 : ((n / s : ℕ) : ℝ) ≤ n / s := Nat.cast_div_le
        have h3 : (1 : ℝ) ≤ n / s := by
          rw [le_div_iff₀ hs0]; linarith
        calc ((n / s : ℕ) : ℝ) + 1 ≤ n / s + n / s := by linarith
          _ = 2 * n / s := by ring
      have h4 : (2 * (s : ℝ)) ^ a = 2 * s * (2 * (s : ℝ)) ^ (a - 1) := by
        rw [Real.rpow_sub_one (by positivity)]; field_simp
      have h5 : (2 * (s : ℝ)) ^ (a - 1) ≤ (n : ℝ) ^ (a - 1) / 32 := by
        calc (2 * (s : ℝ)) ^ (a - 1) ≤ ((n : ℝ) / 1024) ^ (a - 1) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
              linarith
          _ = (n : ℝ) ^ (a - 1) / 1024 ^ (a - 1) := Real.div_rpow hn0.le (by norm_num) _
          _ ≤ (n : ℝ) ^ (a - 1) / 32 := by
              refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
              calc (32 : ℝ) = 1024 ^ (1 / 2 : ℝ) := by
                    rw [show (1024 : ℝ) = 32 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                    norm_num
                _ ≤ 1024 ^ (a - 1) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (n : ℝ) ^ a = n * (n : ℝ) ^ (a - 1) := by
        rw [Real.rpow_sub_one hn0.ne']; field_simp
      calc 4 * ((btw G S univ).card : ℝ)
          ≤ 4 * ((((n / s : ℕ) : ℝ) + 1) * (C * (2 * (s : ℝ)) ^ a)) := by linarith
        _ ≤ 4 * ((2 * n / s) * (C * (2 * s * ((n : ℝ) ^ (a - 1) / 32)))) := by
            rw [h4]; gcongr
        _ = C * (n * (n : ℝ) ^ (a - 1)) / 2 := by field_simp; ring
        _ ≤ C * (n : ℝ) ^ a := by
            rw [← h6]
            have : 0 ≤ C * (n : ℝ) ^ a := by positivity
            linarith
    set D' : ℝ := ((darts (cut G S)).card : ℝ) with hD'
    have hcut : D ≤ 2 * D' := by
      have h1 : D ≤ D' + 2 * ((btw G S univ).card : ℝ) := by
        rw [hD, hD']; exact_mod_cast darts_le_cut G S
      linarith
    have hfin := hreg V (cut G S) (by omega)
      (free_of_map id Function.injective_id (fun _ _ h ↦ h.1) hG) (fun v ↦ by
        rw [hV, ← hD']
        by_cases hv : v ∈ S
        · rw [deg_cut_mem G S hv]
          push_cast
          positivity
        · have h1 : (deg G v : ℝ) ≤ 2048 * D / n := by
            by_contra hc
            push Not at hc
            exact hv (mem_filter.2 ⟨mem_univ _, hc⟩)
          calc (deg (cut G S) v : ℝ) ≤ deg G v := Nat.cast_le.2 (deg_cut_le G S v)
            _ ≤ 2048 * D / n := h1
            _ ≤ 4096 * D' / n := by gcongr ?_ / _; linarith)
    rw [hV, ← hD'] at hfin
    have hp : 0 < (n : ℝ) ^ a := by positivity
    have : D ≤ C * (n : ℝ) ^ a := by
      calc D ≤ 2 * (C₂ * (n : ℝ) ^ a) := by linarith
        _ ≤ C * (n : ℝ) ^ a := by rw [hC]; nlinarith
    linarith

end Regularize

section Cube
variable {k : ℕ}

/-- Coordinates in which `x` differs from `u`. -/
def diff (u x : Fin k → Bool) : Finset (Fin k) := univ.filter fun i ↦ x i ≠ u i

theorem mem_diff {u x : Fin k → Bool} {i : Fin k} : i ∈ diff u x ↔ x i ≠ u i := by simp [diff]

theorem diff_inj {u x y : Fin k → Bool} (h : diff u x = diff u y) : x = y := by
  funext i
  have := Finset.ext_iff.1 h i
  rw [mem_diff, mem_diff] at this
  revert this
  cases x i <;> cases y i <;> cases u i <;> simp

/-- Change the coordinate `i`. -/
def flip1 (i : Fin k) (x : Fin k → Bool) : Fin k → Bool := Function.update x i (!x i)

theorem diff_flip1_of_mem {u x : Fin k → Bool} {i : Fin k} (h : i ∈ diff u x) :
    diff u (flip1 i x) = (diff u x).erase i := by
  ext j
  rw [mem_erase, mem_diff, mem_diff]
  rw [mem_diff] at h
  by_cases hj : j = i
  · subst hj
    simp only [flip1, Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false,
      not_not]
    revert h
    cases x j <;> cases u j <;> simp
  · simp [flip1, hj]

theorem diff_flip1_of_notMem {u x : Fin k → Bool} {i : Fin k} (h : i ∉ diff u x) :
    diff u (flip1 i x) = insert i (diff u x) := by
  ext j
  rw [mem_insert, mem_diff, mem_diff]
  rw [mem_diff] at h
  by_cases hj : j = i
  · subst hj
    simp only [flip1, Function.update_self, ne_eq, true_or, iff_true]
    revert h
    cases x j <;> cases u j <;> simp
  · simp [flip1, hj]

theorem even_diff_flip1 (u x : Fin k → Bool) (i : Fin k) :
    Even (diff u (flip1 i x)).card ↔ ¬ Even (diff u x).card := by
  by_cases h : i ∈ diff u x
  · rw [diff_flip1_of_mem h, ← card_erase_add_one h, Nat.even_add_one, not_not]
  · rw [diff_flip1_of_notMem h, card_insert_of_notMem h, Nat.even_add_one]

theorem flip1_flip1 (i : Fin k) (x : Fin k → Bool) : flip1 i (flip1 i x) = x := by
  simp [flip1]

/-- Reflection of the cube that changes the coordinates `i` and `j` of the points in which the
truth value of `x i ≠ x j` is `c`. -/
def rmap (i j : Fin k) (c : Bool) (x : Fin k → Bool) : Fin k → Bool :=
  if xor (x i) (x j) = c then flip1 i (flip1 j x) else x

theorem flip2_apply {i j : Fin k} (hij : i ≠ j) (x : Fin k → Bool) (l : Fin k) :
    flip1 i (flip1 j x) l = if l = i ∨ l = j then !x l else x l := by
  by_cases h1 : l = i
  · subst h1; simp [flip1, hij]
  · by_cases h2 : l = j
    · subst h2; simp [flip1, h1]
    · simp [flip1, h1, h2]

theorem rmap_apply {i j : Fin k} (hij : i ≠ j) (c : Bool) (x : Fin k → Bool) (l : Fin k) :
    rmap i j c x l = if xor (x i) (x j) = c ∧ (l = i ∨ l = j) then !x l else x l := by
  by_cases h : xor (x i) (x j) = c
  · simp only [rmap, h, ite_true, true_and, flip2_apply hij]
  · simp only [rmap, h, ite_false, false_and]

theorem rmap_ne {i j : Fin k} (hij : i ≠ j) {c : Bool} {x : Fin k → Bool} :
    rmap i j c x ≠ x ↔ xor (x i) (x j) = c := by
  constructor
  · intro h
    by_contra hc
    exact h (by simp [rmap, hc])
  · intro h he
    have := congrFun he i
    rw [rmap_apply hij] at this
    simp [h] at this

theorem even_diff_rmap (u x : Fin k → Bool) (i j : Fin k) (c : Bool) :
    Even (diff u (rmap i j c x)).card ↔ Even (diff u x).card := by
  rw [rmap]
  split_ifs
  · rw [even_diff_flip1, even_diff_flip1, not_not]
  · rfl

theorem card_ne_eq_one_iff {x y : Fin k → Bool} :
    (hypercube k).Adj x y ↔ ∃ l, y = flip1 l x := by
  change #{i | x i ≠ y i} = 1 ↔ _
  rw [card_eq_one]
  refine exists_congr fun l ↦ ?_
  constructor
  · intro h
    funext m
    have := Finset.ext_iff.1 h m
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at this
    by_cases hm : m = l
    · subst hm
      simp only [flip1, Function.update_self]
      revert this
      cases x m <;> cases y m <;> simp
    · simp only [flip1, ne_eq, hm, not_false_eq_true, Function.update_of_ne]
      exact (not_not.1 (this.not.2 hm)).symm
  · rintro rfl
    ext m
    rw [mem_filter, mem_singleton]
    by_cases hm : m = l
    · subst hm; simp [flip1]
    · simp [flip1, hm]

/-- The reflection `rmap i j c` as a reflection of the hypercube; the side `B` is given by the
value `!a` of the coordinate `i`. -/
def cubeRefl {i j : Fin k} (hij : i ≠ j) (c a : Bool) : Reflection (hypercube k) where
  φ := rmap i j c
  B := {x | xor (x i) (x j) = c ∧ x i = !a}
  invol x := by
    funext l
    rw [rmap_apply hij, rmap_apply hij, rmap_apply hij, rmap_apply hij]
    by_cases h : xor (x i) (x j) = c <;> by_cases hl : l = i ∨ l = j <;> simp [h, hl]
  adj x y h := by
    rw [card_ne_eq_one_iff] at h
    obtain ⟨l, rfl⟩ := h
    have hx : ∀ m, flip1 l x m = if m = l then !x m else x m := fun m ↦ by
      by_cases hm : m = l
      · subst hm; simp [flip1]
      · simp [flip1, hm]
    rw [card_ne_eq_one_iff]
    have key : ∀ l' : Fin k, (∀ m, rmap i j c (flip1 l x) m =
        if m = l' then !(rmap i j c x m) else rmap i j c x m) →
        ∃ l', rmap i j c (flip1 l x) = flip1 l' (rmap i j c x) := fun l' h ↦ ⟨l', by
      funext m
      rw [h m]
      by_cases hm : m = l'
      · subst hm; simp [flip1]
      · simp [flip1, hm]⟩
    by_cases hl : l = i ∨ l = j
    · by_cases hc : xor (x i) (x j) = c
      · refine key (if l = i then j else i) fun m ↦ ?_
        rw [rmap_apply hij, rmap_apply hij, hx, hx, hx]
        rcases hl with rfl | rfl
        · subst hc
          by_cases h1 : m = l
          · subst h1; simp [hij, hij.symm]
          · by_cases h2 : m = j
            · subst h2; simp [hij.symm]
            · simp [h1, h2, hij.symm]
        · subst hc
          by_cases h1 : m = i
          · subst h1; simp [hij, hij.symm]
          · by_cases h2 : m = l
            · subst h2; simp [hij, hij.symm]
            · simp [h1, h2, hij, hij.symm]
      · refine key (if l = i then j else i) fun m ↦ ?_
        rw [rmap_apply hij, rmap_apply hij, hx, hx, hx]
        have hc' : c = !(xor (x i) (x j)) := by
          revert hc; cases c <;> cases x i <;> cases x j <;> simp
        rcases hl with rfl | rfl
        · subst hc'
          by_cases h1 : m = l
          · subst h1; simp [hij, hij.symm]
          · by_cases h2 : m = j
            · subst h2; simp [hij.symm]
            · simp [h1, h2, hij.symm]
        · subst hc'
          by_cases h1 : m = i
          · subst h1; simp [hij, hij.symm]
          · by_cases h2 : m = l
            · subst h2; simp [hij, hij.symm]
            · simp [h1, h2, hij, hij.symm]
    · push Not at hl
      refine key l fun m ↦ ?_
      rw [rmap_apply hij, rmap_apply hij, hx, hx, hx]
      simp only [hl.1.symm, hl.2.symm, ite_false]
      by_cases hc : xor (x i) (x j) = c <;> by_cases h1 : m = l <;>
        by_cases h2 : m = i ∨ m = j <;> simp [hc, h1, h2, hl.1, hl.2]
  swap x hx := by
    rw [rmap_ne hij] at hx
    simp only [Set.mem_ofPred_eq, rmap_apply hij, hx, true_and, true_or, or_true, ite_true]
    rw [← hx]
    cases x i <;> cases x j <;> cases a <;> simp
  fix x hx := (rmap_ne hij).2 hx.1
  sep x y hx hy h := by
    simp only [Set.mem_ofPred_eq, rmap_apply hij] at hx hy
    rw [card_ne_eq_one_iff] at h
    obtain ⟨l, rfl⟩ := h
    have hx' : ∀ m, flip1 l x m = if m = l then !x m else x m := fun m ↦ by
      by_cases hm : m = l
      · subst hm; simp [flip1]
      · simp [flip1, hm]
    obtain ⟨h1, h2⟩ := hx
    subst h1
    rw [hx', hx'] at hy
    by_cases e1 : i = l
    · subst e1
      revert hy
      simp only [ite_true, hij.symm, ite_false]
      cases x i <;> cases x j <;> simp
    · by_cases e2 : j = l
      · subst e2
        revert hy
        simp only [ite_true, hij, ite_false]
        cases x i <;> cases x j <;> simp
      · revert hy h2
        simp only [e1, e2, ite_false]
        cases x i <;> cases x j <;> cases a <;> simp

end Cube

section Chain
variable {k : ℕ}

/-- `R` forces concentration: if a positive proportion of the homomorphisms are constant on `R`,
then a positive proportion are constant on a whole side of the bipartition. The number `T` bounds
the homomorphisms constant on a side. -/
def Forces (R : Set (Fin k → Bool)) : Prop :=
  ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : ℝ),
    (∀ u, ((homs (hypercube k) G {x | Even (diff u x).card}).card : ℝ) ≤ T) →
    (((homs (hypercube k) G R).card : ℝ) / ((homs (hypercube k) G ∅).card : ℝ)) ^ 2 ^ m ≤
      T / ((homs (hypercube k) G ∅).card : ℝ)

theorem Forces.mono {R S : Set (Fin k → Bool)} (h : R ⊆ S) (hR : Forces R) : Forces S := by
  obtain ⟨m, hm⟩ := hR
  refine ⟨m, fun V _ G T hT ↦ le_trans ?_ (hm V G T hT)⟩
  have := card_le_card (homs_mono (H := hypercube k) (G := G) h)
  gcongr

theorem Forces.side (u : Fin k → Bool) : Forces {x | Even (diff u x).card} := by
  refine ⟨0, fun V _ G T hT ↦ ?_⟩
  rw [pow_zero, pow_one]
  have := hT u
  gcongr

theorem Forces.step (r : Reflection (hypercube k)) {R : Set (Fin k → Bool)}
    (h1 : ∃ x ∈ R, x ∉ r.B) (h2 : ∃ x ∈ R, r.φ x ∉ r.B) (h : Forces (r.fold R)) : Forces R := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m + 1, fun V _ G T hT ↦ le_trans ?_ (hm V G T hT)⟩
  rw [pow_succ', pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h3 : ((homs (hypercube k) G R).card : ℝ) ^ 2 ≤
      ((homs (hypercube k) G (r.fold R)).card : ℝ) * ((homs (hypercube k) G ∅).card : ℝ) := by
    exact_mod_cast sq_card_homs_le r G R h1 h2
  rcases (Nat.cast_nonneg (α := ℝ) (homs (hypercube k) G ∅).card).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [div_pow, div_le_div_iff₀ (by positivity) hpos]
    nlinarith

/-- Even points of the subcube through `u` in the directions of `S`. -/
def sub (u : Fin k → Bool) (S : Finset (Fin k)) : Set (Fin k → Bool) :=
  {x | Even (diff u x).card ∧ diff u x ⊆ S}

theorem rmap_eq {i j : Fin k} {c : Bool} {x : Fin k → Bool} (h : xor (x i) (x j) = c) :
    rmap i j c x = flip1 i (flip1 j x) := by simp [rmap, h]

/-- One round of the chain of Janzer and Sudakov: from the subcube in the directions of `S` to the
one in the directions of `insert j S`, with two reflections. -/
theorem forces_sub_insert (u : Fin k → Bool) (S : Finset (Fin k)) {i i' j : Fin k} (hi : i ∈ S)
    (hi' : i' ∈ S) (hii : i ≠ i') (hj : j ∉ S) (h : Forces (sub u (insert j S))) :
    Forces (sub u S) := by
  have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
  have hi'j : i' ≠ j := fun e ↦ hj (e ▸ hi')
  have hu0 : diff u u = ∅ := by ext l; simp [mem_diff]
  have huS : u ∈ sub u S := by simp [sub, hu0]
  -- the truth value for which `u` is moved by the second reflection
  set c := xor (u i) (u j) with hc
  have hrel : ∀ x : Fin k → Bool, xor (x i) (x j) = c ↔ (i ∈ diff u x ↔ j ∈ diff u x) := fun x ↦ by
    rw [mem_diff, mem_diff, hc]
    cases x i <;> cases x j <;> cases u i <;> cases u j <;> simp
  have hrel' : ∀ x : Fin k → Bool, xor (x i) (x j) = !c ↔ ¬(i ∈ diff u x ↔ j ∈ diff u x) :=
    fun x ↦ by
      rw [← hrel x]
      cases xor (x i) (x j) <;> cases c <;> simp
  have hdiff2 : ∀ x : Fin k → Bool, ∀ l, l ∈ diff u (flip1 i (flip1 j x)) ↔
      if l = i ∨ l = j then l ∉ diff u x else l ∈ diff u x := fun x l ↦ by
    rw [mem_diff, flip2_apply hij, mem_diff]
    split_ifs
    · cases x l <;> cases u l <;> simp
    · rfl
  -- first reflection: fixes `u`; the side `B` is where coordinate `i` agrees with `u`
  refine Forces.step (cubeRefl hij (!c) (!(u i))) ⟨u, huS, ?_⟩ ⟨u, huS, ?_⟩ ?_
  · rintro ⟨h1, -⟩
    revert h1
    rw [← hc]; cases c <;> simp
  · have : (cubeRefl hij (!c) (!(u i))).φ u = u := by
      by_contra hne
      have h1 := (rmap_ne hij).1 hne
      revert h1
      rw [← hc]; cases c <;> simp
    rw [this]
    rintro ⟨h1, -⟩
    revert h1
    rw [← hc]; cases c <;> simp
  -- the set after the first reflection contains every even point of the larger subcube
  -- except those that differ from `u` in both `i` and `j`
  have hT : ∀ x, Even (diff u x).card → diff u x ⊆ insert j S → ¬(i ∈ diff u x ∧ j ∈ diff u x) →
      x ∈ (cubeRefl hij (!c) (!(u i))).fold (sub u S) := by
    intro x he hs hn
    by_cases hjx : j ∈ diff u x
    · have hix : i ∉ diff u x := fun h ↦ hn ⟨h, hjx⟩
      have hx1 : xor (x i) (x j) = !c := (hrel' x).2 (by tauto)
      refine Or.inr ⟨⟨hx1, ?_⟩, ?_⟩
      · rw [Bool.not_not]
        by_contra hne
        exact hix (mem_diff.2 hne)
      · change rmap i j (!c) x ∈ sub u S
        refine ⟨(even_diff_rmap u x i j (!c)).2 he, fun l hl ↦ ?_⟩
        rw [rmap_eq hx1, hdiff2] at hl
        split_ifs at hl with hlij
        · rcases hlij with rfl | rfl
          · exact hi
          · exact absurd hjx hl
        · have := hs hl
          rw [mem_insert] at this
          tauto
    · refine Or.inl ⟨?_, he, fun l hl ↦ ?_⟩
      · rintro ⟨h1, h2⟩
        rw [Bool.not_not] at h2
        have hix : i ∉ diff u x := fun h ↦ mem_diff.1 h h2
        exact (hrel' x).1 h1 (by tauto)
      · have := hs hl
        rw [mem_insert] at this
        rcases this with rfl | h
        · exact absurd hl hjx
        · exact h
  -- second reflection: moves `u`; the side `B` is where coordinate `i` differs from `u`
  have huT := hT u (by simp [hu0]) (by simp [hu0]) (by simp [hu0])
  set w := flip1 i (flip1 i' u) with hw
  have hdw : ∀ l, l ∈ diff u w ↔ l = i ∨ l = i' := fun l ↦ by
    rw [mem_diff, hw, flip2_apply hii]
    split_ifs with h
    · simp [h]
    · simp [h]
  have hwE : Even (diff u w).card := by
    rw [hw, even_diff_flip1, even_diff_flip1, not_not]
    simp [hu0]
  have hwT := hT w hwE (fun l hl ↦ by
    rcases (hdw l).1 hl with rfl | rfl
    · exact mem_insert_of_mem hi
    · exact mem_insert_of_mem hi') (fun h ↦ by
    rcases (hdw j).1 h.2 with h | h
    · exact hij h.symm
    · exact hi'j h.symm)
  have hwF : ¬ xor (w i) (w j) = c := by
    rw [hrel w, hdw, hdw]
    simp [hij.symm, hi'j.symm]
  refine Forces.step (cubeRefl hij c (u i)) ⟨w, hwT, fun h ↦ hwF h.1⟩ ⟨w, hwT, ?_⟩ ?_
  · have : (cubeRefl hij c (u i)).φ w = w := by
      by_contra hne
      exact hwF ((rmap_ne hij).1 hne)
    rw [this]
    exact fun h ↦ hwF h.1
  refine h.mono fun x hx ↦ ?_
  obtain ⟨he, hs⟩ := hx
  by_cases hb : i ∈ diff u x ∧ j ∈ diff u x
  · have hx1 : xor (x i) (x j) = c := (hrel x).2 (by tauto)
    refine Or.inr ⟨⟨hx1, ?_⟩, ?_⟩
    · have := mem_diff.1 hb.1
      revert this
      cases x i <;> cases u i <;> simp
    · change rmap i j c x ∈ _
      refine hT _ ((even_diff_rmap u x i j c).2 he) (fun l hl ↦ ?_) fun h ↦ ?_
      · rw [rmap_eq hx1, hdiff2] at hl
        split_ifs at hl with hlij
        · rcases hlij with rfl | rfl
          · exact absurd hb.1 hl
          · exact absurd hb.2 hl
        · exact hs hl
      · have h1 := h.1
        rw [rmap_eq hx1, hdiff2] at h1
        simp only [true_or, ite_true] at h1
        exact h1 hb.1
  · refine Or.inl ⟨?_, hT x he hs hb⟩
    rintro ⟨h1, h2⟩
    have hix : i ∈ diff u x := mem_diff.2 (by rw [h2]; cases u i <;> simp)
    exact hb ⟨hix, ((hrel x).1 h1).1 hix⟩

theorem forces_sub (u : Fin k → Bool) (S : Finset (Fin k)) (hS : 2 ≤ S.card) :
    Forces (sub u S) := by
  induction hn : (univ \ S).card generalizing S with
  | zero =>
    have : S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
      exact univ_subset_iff.1 hn
    subst this
    refine (Forces.side u).mono fun x hx ↦ ⟨hx, subset_univ _⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ : (univ \ S).Nonempty := card_pos.1 (by omega)
    have hjS : j ∉ S := (Finset.mem_sdiff.1 hj).2
    obtain ⟨i, hi, i', hi', hii⟩ := one_lt_card.1 hS
    refine forces_sub_insert u S hi hi' hii hjS (ih _ ?_ ?_)
    · rw [card_insert_of_notMem hjS]; omega
    · have : univ \ insert j S = (univ \ S).erase j := by
        ext l; simp only [Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]; tauto
      rw [this, card_erase_of_mem hj]; omega

/-- Two points at distance two. -/
theorem forces_near (u : Fin k → Bool) {i j : Fin k} (hij : i ≠ j) :
    Forces ({u, flip1 i (flip1 j u)} : Set (Fin k → Bool)) := by
  refine (forces_sub u {i, j} (by rw [card_pair hij])).mono fun x hx ↦ ?_
  obtain ⟨he, hs⟩ := hx
  have hu0 : diff u u = ∅ := by ext l; simp [mem_diff]
  have hd : diff u (flip1 i (flip1 j u)) = {i, j} := by
    ext l
    rw [mem_diff, flip2_apply hij]
    split_ifs with h
    · simpa using h
    · simpa using h
  rcases (diff u x).eq_empty_or_nonempty with h0 | h0
  · exact Or.inl (diff_inj (h0.trans hu0.symm))
  · refine Or.inr (diff_inj (u := u) ?_)
    rw [hd]
    refine eq_of_subset_of_card_le hs ?_
    rw [card_pair hij]
    have := h0.card_pos
    obtain ⟨m, hm⟩ := he
    omega

/-- Every pair of distinct points forces concentration (Lemma 2.18 of Janzer and Sudakov). The
points need not lie on the same side. -/
theorem forces_pair (hk : 2 ≤ k) {u v : Fin k → Bool} (huv : u ≠ v) :
    Forces ({u, v} : Set (Fin k → Bool)) := by
  by_cases hex : ∃ i j, i ∈ diff u v ∧ j ∉ diff u v
  · obtain ⟨i, j, hi, hj⟩ := hex
    have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
    rw [mem_diff] at hi hj
    have hv : xor (v i) (v j) = !(xor (u i) (u j)) := by
      revert hi hj
      cases u i <;> cases u j <;> cases v i <;> cases v j <;> simp
    have hu : ¬ xor (u i) (u j) = !(xor (u i) (u j)) := by
      cases xor (u i) (u j) <;> simp
    -- `u` is fixed and `v` is on the side opposite to `B`
    have hfix : (cubeRefl hij (!(xor (u i) (u j))) (v i)).φ u = u := by
      by_contra hne
      exact hu ((rmap_ne hij).1 hne)
    refine Forces.step (cubeRefl hij (!(xor (u i) (u j))) (v i)) ⟨u, Or.inl rfl, fun h ↦ hu h.1⟩
      ⟨u, Or.inl rfl, by rw [hfix]; exact fun h ↦ hu h.1⟩ ?_
    refine (forces_near v hij).mono ?_
    rintro x (rfl | rfl)
    · refine Or.inl ⟨fun h ↦ ?_, Or.inr rfl⟩
      have := h.2
      revert this
      cases x i <;> simp
    · refine Or.inr ⟨⟨?_, ?_⟩, Or.inr ?_⟩
      · rw [flip2_apply hij, flip2_apply hij, ← hv]
        cases v i <;> cases v j <;> simp
      · rw [flip2_apply hij]; simp
      · change rmap i j _ _ = v
        rw [← rmap_eq hv]
        exact (cubeRefl hij _ (v i)).invol v
  · push Not at hex
    obtain ⟨l, hl⟩ : ∃ l, u l ≠ v l := by
      by_contra h
      push Not at h
      exact huv (funext h)
    have hall : ∀ j, j ∈ diff u v := fun j ↦ hex l j (mem_diff.2 hl.symm)
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have h1 := mem_diff.1 (hall i)
    have h2 := mem_diff.1 (hall j)
    have hv : xor (v i) (v j) = xor (u i) (u j) := by
      revert h1 h2
      cases u i <;> cases u j <;> cases v i <;> cases v j <;> simp
    -- `u` is on the side opposite to `B` and `v` is in `B`
    refine Forces.step (cubeRefl hij (xor (u i) (u j)) (u i)) ⟨u, Or.inl rfl, fun h ↦ ?_⟩
      ⟨v, Or.inr rfl, fun h ↦ ?_⟩ ?_
    · have := h.2
      revert this
      cases u i <;> simp
    · have h3 : rmap i j (xor (u i) (u j)) v i = !u i := h.2
      rw [rmap_eq hv, flip2_apply hij] at h3
      revert h3 h1
      simp only [true_or, ite_true]
      cases u i <;> cases v i <;> simp
    refine (forces_near u hij).mono ?_
    rintro x (rfl | rfl)
    · refine Or.inl ⟨fun h ↦ ?_, Or.inl rfl⟩
      have := h.2
      revert this
      cases x i <;> simp
    · refine Or.inr ⟨⟨?_, ?_⟩, Or.inl ?_⟩
      · rw [flip2_apply hij, flip2_apply hij]
        cases u i <;> cases u j <;> simp
      · rw [flip2_apply hij]; simp
      · change rmap i j _ _ = u
        rw [← rmap_eq (c := xor (u i) (u j)) rfl]
        exact (cubeRefl hij _ (u i)).invol u

end Chain

section Count
variable {V : Type} [Fintype V]

theorem card_odd_side (k : ℕ) (u : Fin (k + 1) → Bool) :
    (univ.filter fun x ↦ ¬ Even (diff u x).card).card = 2 ^ k := by
  have h1 : (univ.filter fun x ↦ Even (diff u x).card).card =
      (univ.filter fun x ↦ ¬ Even (diff u x).card).card := by
    refine card_nbij' (flip1 0) (flip1 0) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [even_diff_flip1]; exact not_not.2 hx
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [even_diff_flip1]; exact hx
    · exact fun x _ ↦ flip1_flip1 0 x
    · exact fun x _ ↦ flip1_flip1 0 x
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k + 1) → Bool)))
    (fun x ↦ Even (diff u x).card)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ] at h2
  omega

/-- Homomorphisms that send a whole side of the cube to one vertex are stars. -/
theorem side_le (k : ℕ) (G : SimpleGraph V) (u : Fin (k + 1) → Bool) {Δ : ℝ}
    (h : ∀ v, (deg G v : ℝ) ≤ Δ) :
    ((homs (hypercube (k + 1)) G {x | Even (diff u x).card}).card : ℝ) ≤
      Fintype.card V * Δ ^ 2 ^ k := by
  classical
  have h1 : homs (hypercube (k + 1)) G {x | Even (diff u x).card} ⊆
      univ.biUnion fun v ↦ Fintype.piFinset fun x ↦
        if Even (diff u x).card then {v} else univ.filter fun a ↦ G.Adj v a := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_homs.1 hf
    have hu : Even (diff u u).card := by
      have : diff u u = ∅ := by ext l; simp [mem_diff]
      simp [this]
    rw [mem_biUnion]
    refine ⟨f u, mem_univ _, Fintype.mem_piFinset.2 fun x ↦ ?_⟩
    split_ifs with hx
    · exact mem_singleton.2 (hf2 x hx u hu)
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h2 : Even (diff u (flip1 0 x)).card := (even_diff_flip1 u x 0).2 hx
      rw [← hf2 _ h2 u hu]
      exact (hf1 _ _ (card_ne_eq_one_iff.2 ⟨0, rfl⟩)).symm
  have h2 : ∀ v : V, (Fintype.piFinset fun x : Fin (k + 1) → Bool ↦
      if Even (diff u x).card then {v} else univ.filter fun a ↦ G.Adj v a).card =
        deg G v ^ 2 ^ k := fun v ↦ by
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_singleton]
    rw [prod_ite, prod_const_one, one_mul, prod_const, card_odd_side]
    unfold deg
    congr!
  calc ((homs (hypercube (k + 1)) G {x | Even (diff u x).card}).card : ℝ)
      ≤ ((∑ v : V, deg G v ^ 2 ^ k : ℕ) : ℝ) := by
        refine Nat.cast_le.2 ((card_le_card h1).trans (card_biUnion_le.trans (le_of_eq ?_)))
        exact sum_congr rfl fun v _ ↦ h2 v
    _ = ∑ v : V, (deg G v : ℝ) ^ 2 ^ k := by push_cast; rfl
    _ ≤ ∑ _v : V, Δ ^ 2 ^ k := sum_le_sum fun v _ ↦ by gcongr; exact h v
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Count

/-- In a graph without `Q_k` every homomorphism identifies two points, so the homomorphisms that
are constant on a side are a positive proportion. -/
theorem exists_const {k : ℕ} (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V) (T : ℝ), (hypercube k).Free G →
    (∀ u, ((homs (hypercube k) G {x | Even (diff u x).card}).card : ℝ) ≤ T) →
    ((homs (hypercube k) G ∅).card : ℝ) ≤ C * T := by
  classical
  choose m hm using fun p : {p : (Fin k → Bool) × (Fin k → Bool) // p.1 ≠ p.2} ↦
    forces_pair hk p.2
  let P : Finset {p : (Fin k → Bool) × (Fin k → Bool) // p.1 ≠ p.2} := univ
  let N : ℝ := P.card + 1
  have hN : 1 ≤ N := by simp [N]
  refine ⟨N ^ 2 ^ P.sup m, by positivity, fun V _ G T hfree hT ↦ ?_⟩
  have hT0 : 0 ≤ T := (Nat.cast_nonneg _).trans (hT fun _ ↦ false)
  set h : ℝ := ((homs (hypercube k) G ∅).card : ℝ) with hh
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  rcases hh0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hsum : h ≤ ∑ p ∈ P, ((homs (hypercube k) G {p.1.1, p.1.2}).card : ℝ) := by
    rw [hh]
    have : homs (hypercube k) G ∅ ⊆ P.biUnion fun p ↦ homs (hypercube k) G {p.1.1, p.1.2} := by
      intro f hf
      obtain ⟨hf1, -⟩ := mem_homs.1 hf
      have hni : ¬ Function.Injective f := fun hi ↦
        hfree ⟨⟨⟨f, fun {a b} hab ↦ hf1 a b hab⟩, hi⟩⟩
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨x, y, hxy, hne⟩ := hni
      refine mem_biUnion.2 ⟨⟨(x, y), hne⟩, mem_univ _, mem_homs.2 ⟨hf1, ?_⟩⟩
      rintro a (rfl | rfl) b (rfl | rfl)
      · rfl
      · exact hxy
      · exact hxy.symm
      · rfl
    exact_mod_cast (card_le_card this).trans card_biUnion_le
  obtain ⟨p, hp⟩ : ∃ p : {p : (Fin k → Bool) × (Fin k → Bool) // p.1 ≠ p.2},
      h / N ≤ ((homs (hypercube k) G {p.1.1, p.1.2}).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ p ∈ P, ((homs (hypercube k) G {p.1.1, p.1.2}).card : ℝ) ≤ P.card * (h / N) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p _ ↦ (hcon p).le
    have h2 : (P.card : ℝ) * (h / N) < h := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      simp only [N]
      nlinarith
    linarith
  have h1 := hm p V G T hT
  rw [← hh] at h1
  have h2 : (1 / N) ^ 2 ^ m p ≤ T / h := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h1
    rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
    rwa [div_le_iff₀ (by positivity)] at hp
  rw [le_div_iff₀ hpos, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by positivity)] at h2
  calc h ≤ T * N ^ 2 ^ m p := h2
    _ ≤ T * N ^ 2 ^ P.sup m := by
        gcongr
        · exact le_sup (f := m) (mem_univ p)
    _ = _ := mul_comm _ _

/-- The exponent of Janzer and Sudakov for `Q_{k+1}`. -/
noncomputable def expo (k : ℕ) : ℝ := 2 - 1 / (k : ℝ) + 1 / ((k : ℝ) * 2 ^ k)

/-- The bound for graphs whose maximum degree is at most a constant times the average. -/
theorem regular {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < Fintype.card V →
    (hypercube (k + 1)).Free G →
    (∀ v, (deg G v : ℝ) ≤ L * (darts G).card / Fintype.card V) →
    ((darts G).card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ expo k := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_const (k := k + 1) (by omega)
  set t := 2 ^ k with ht
  have ht0 : 0 < t := by positivity
  refine ⟨(C₁ * L ^ t) ^ (((k * t : ℕ) : ℝ)⁻¹), by positivity, fun V _ G hV hfree hdeg ↦ ?_⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set D : ℝ := ((darts G).card : ℝ) with hD
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hV
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have h2 := h1 V G _ hfree fun u ↦ side_le k G u hdeg
  have h3 := (sidorenko k V G hV).trans h2
  rw [← hn, ← hD, ← ht] at h3
  have hkt : t ≤ 2 * k * t := by nlinarith
  obtain ⟨e, he⟩ : ∃ e, 1 + 2 * k * t = t + e := ⟨1 + 2 * k * t - t, by omega⟩
  have h4 : D ^ (k * t) ≤ C₁ * L ^ t * n ^ e := by
    have e1 : n ^ 2 ^ (k + 1) = n ^ (2 * t) := by rw [ht]; ring_nf
    rw [e1, div_pow, ← pow_mul, mul_div_assoc', div_le_iff₀ (by positivity), div_pow, mul_pow]
      at h3
    have h5 : (n ^ (2 * t) * n ^ t * D ^ t) * D ^ (k * t) ≤
        (n ^ (2 * t) * n ^ t * D ^ t) * (C₁ * L ^ t * n ^ e) := by
      calc (n ^ (2 * t) * n ^ t * D ^ t) * D ^ (k * t)
          = n ^ t * (n ^ (2 * t) * D ^ ((k + 1) * t)) := by ring
        _ ≤ n ^ t * (C₁ * (n * (L ^ t * D ^ t / n ^ t)) * n ^ (2 * ((k + 1) * t))) := by gcongr
        _ = C₁ * L ^ t * D ^ t * (n * n ^ (2 * ((k + 1) * t))) := by
            field_simp
        _ = C₁ * L ^ t * D ^ t * n ^ (2 * t + (1 + 2 * k * t)) := by
            rw [← pow_succ']; congr 2; ring
        _ = _ := by rw [he]; ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hkt0 : (k * t : ℕ) ≠ 0 := by positivity
  calc D = (D ^ (k * t)) ^ (((k * t : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hD0 hkt0).symm
    _ ≤ (C₁ * L ^ t * n ^ e) ^ (((k * t : ℕ) : ℝ)⁻¹) := by gcongr
    _ = (C₁ * L ^ t) ^ (((k * t : ℕ) : ℝ)⁻¹) * n ^ expo k := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast n e,
          ← Real.rpow_mul hn0.le]
        congr 2
        have he' : (e : ℝ) = 1 + 2 * k * t - t := by
          have : (1 + 2 * k * t : ℝ) = t + e := by exact_mod_cast he
          linarith
        have hk' : (k : ℝ) ≠ 0 := by positivity
        have ht' : (t : ℝ) = 2 ^ k := by rw [ht]; push_cast; rfl
        rw [he', expo, ← ht']
        have : (t : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
        ring

theorem expo_ge {k : ℕ} (hk : 2 ≤ k) : 3 / 2 ≤ expo k := by
  have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
  have h3 : 0 ≤ 1 / ((k : ℝ) * 2 ^ k) := by positivity
  rw [expo]
  linarith

theorem darts_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (darts G).card = 2 * G.edgeFinset.card := by
  classical
  rw [← sum_deg G, ← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  unfold deg
  congr 1
  ext a
  simp

/-- The bound for ordered edges, for every graph without the hypercube. -/
theorem darts_hypercube_le {k : ℕ} (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      (hypercube (k + 1)).Free G → ((darts G).card : ℝ) ≤ C * (n : ℝ) ^ expo k := by
  obtain ⟨C₂, hC₂, h⟩ := regular (k := k) (by omega) (L := 4096) (by norm_num)
  exact ⟨2 * C₂ + 4096 ^ 2, by positivity, regularize (expo_ge hk) hC₂ h⟩

/-- The extremal number of the hypercube, for every number of vertices. -/
theorem extremalNumber_hypercube_le {k : ℕ} (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (extremalNumber n (hypercube (k + 1)) : ℝ) ≤ C * (n : ℝ) ^ expo k := by
  obtain ⟨C, hC, h⟩ := darts_hypercube_le hk
  refine ⟨C, hC, fun n ↦ ?_⟩
  have h0 : 0 ≤ C * (n : ℝ) ^ expo k := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have key : (extremalNumber (Fintype.card (Fin n)) (hypercube (k + 1)) : ℝ) ≤
      C * (n : ℝ) ^ expo k := by
    rw [extremalNumber_le_iff_of_nonneg _ h0]
    intro G _ hG
    have h1 := h n (Fin n) G (Fintype.card_fin n) hG
    rw [darts_eq G, Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  rwa [Fintype.card_fin] at key

end CubeTuran

open Asymptotics Filter SimpleGraph

namespace Erdos576

/--
Janzer and Sudakov [JaSu22] proved that
$\mathrm{ex}(n;Q_k)\ll_k n^{2-1/(k-1)+1/((k-1)2^{k-1})}$ for $k\geq 3$.
-/
theorem erdos_576.variants.janzer_sudakov (k : ℕ) (hk : 3 ≤ k) :
    (fun n : ℕ => (extremalNumber n (hypercube k) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^
        (2 - 1 / ((k : ℝ) - 1) + 1 / (((k : ℝ) - 1) * (2 : ℝ) ^ (k - 1)))) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C, -, hC⟩ := CubeTuran.extremalNumber_hypercube_le (k := k) (by omega)
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  have he : (2 - 1 / (((k + 1 : ℕ) : ℝ) - 1) +
      1 / ((((k + 1 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (k + 1 - 1))) = CubeTuran.expo k := by
    rw [CubeTuran.expo, Nat.add_sub_cancel]
    push_cast
    rw [add_sub_cancel_right]
  rw [he, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hC n

end Erdos576
