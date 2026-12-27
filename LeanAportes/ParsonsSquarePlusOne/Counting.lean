/-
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

/-! Counting in a graph with no two vertices sharing two neighbours, on `q² + q + 2` vertices
with minimum degree `q + 1`, `q ≥ 2`: the graph is `(q + 1)`-regular, and every vertex `v` has
exactly one vertex `far v ≠ v` with no common neighbour; `far` is an involution, every other pair
of distinct vertices has exactly one common neighbour, and `q + 1` minus the indicator of
`v ~ far v` is even. -/

open Finset SimpleGraph

namespace ParsonsSqSucc

/-- Two distinct vertices have at most one common neighbour. -/
def UCN {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y w w', x ≠ y → G.Adj x w → G.Adj y w → G.Adj x w' → G.Adj y w' → w = w'

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices other than `v` with a common neighbour with `v`. -/
def reach2 (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).biUnion fun u => (G.neighborFinset u).erase v

theorem mem_reach2 {v x : V} : x ∈ reach2 G v ↔ x ≠ v ∧ ∃ u, G.Adj v u ∧ G.Adj x u := by
  simp only [reach2, mem_biUnion, mem_erase, mem_neighborFinset]
  constructor
  · rintro ⟨u, hu, hxv, hux⟩; exact ⟨hxv, u, hu, hux.symm⟩
  · rintro ⟨hxv, u, hu, hxu⟩; exact ⟨u, hu, hxv, hxu.symm⟩

theorem card_reach2 (h : UCN G) (v : V) :
    #(reach2 G v) = ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
  rw [reach2, card_biUnion]
  · refine sum_congr rfl fun u hu => ?_
    rw [card_erase_of_mem, card_neighborFinset_eq_degree]
    rw [mem_neighborFinset] at hu ⊢; exact hu.symm
  · intro u hu u' hu' huu'
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_erase, mem_neighborFinset] at hw hw'
    rw [mem_coe, mem_neighborFinset] at hu hu'
    exact hw.1 (h u u' w v huu' hw.2 hw'.2 hu.symm hu'.symm)

theorem reach2_subset (v : V) : reach2 G v ⊆ univ.erase v := by
  intro x hx; rw [mem_reach2] at hx; simp [hx.1]

variable {q : ℕ}

/-- Under the standing hypotheses the graph is `(q + 1)`-regular. -/
theorem degree_eq (h : UCN G) (hq : 2 ≤ q) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hdeg : ∀ v, q + 1 ≤ G.degree v) (v : V) : G.degree v = q + 1 := by
  have h1 := card_le_card (reach2_subset (G := G) v)
  rw [card_reach2 h, card_erase_of_mem (mem_univ _), card_univ, hcard] at h1
  have h2 : ∑ u ∈ G.neighborFinset v, q ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) :=
    sum_le_sum fun u _ => by have := hdeg u; omega
  rw [sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at h2
  have := hdeg v
  by_contra hne
  have h3 : q + 2 ≤ G.degree v := by omega
  have : (q + 2) * q ≤ G.degree v * q := Nat.mul_le_mul_right _ h3
  have e : q ^ 2 + q + 2 - 1 = q ^ 2 + q + 1 := by omega
  rw [e] at h1
  nlinarith

theorem card_reach2_eq (h : UCN G) (hq : 2 ≤ q) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hdeg : ∀ v, q + 1 ≤ G.degree v) (v : V) : #(reach2 G v) = q ^ 2 + q := by
  rw [card_reach2 h, sum_congr rfl fun u _ => by rw [degree_eq h hq hcard hdeg u],
    sum_const, card_neighborFinset_eq_degree, degree_eq h hq hcard hdeg v, smul_eq_mul,
    Nat.add_sub_cancel]
  ring

/-- Each vertex has exactly one other vertex with no common neighbour. -/
theorem exists_unique_far (h : UCN G) (hq : 2 ≤ q) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hdeg : ∀ v, q + 1 ≤ G.degree v) (v : V) :
    ∃! x, x ≠ v ∧ ∀ u, ¬ (G.Adj v u ∧ G.Adj x u) := by
  have hc : #((univ.erase v) \ reach2 G v) = 1 := by
    rw [card_sdiff_of_subset (reach2_subset v), card_erase_of_mem (mem_univ _), card_univ, hcard,
      card_reach2_eq h hq hcard hdeg]
    omega
  obtain ⟨x, hx⟩ := card_eq_one.1 hc
  have key : ∀ y, y ∈ (univ.erase v) \ reach2 G v ↔ (y ≠ v ∧ ∀ u, ¬ (G.Adj v u ∧ G.Adj y u)) := by
    intro y
    rw [mem_sdiff, mem_erase, mem_reach2]
    constructor
    · rintro ⟨⟨hy, -⟩, h'⟩; exact ⟨hy, fun u hu => h' ⟨hy, u, hu⟩⟩
    · rintro ⟨hy, h'⟩; exact ⟨⟨hy, mem_univ _⟩, fun ⟨_, u, hu⟩ => h' u hu⟩
  refine ⟨x, (key x).1 (by rw [hx]; exact mem_singleton_self _), fun y hy => ?_⟩
  have := (key y).2 hy
  rw [hx] at this
  exact mem_singleton.1 this

end ParsonsSqSucc

open Finset SimpleGraph Matrix

namespace ParsonsSqSucc

/-- A finite set with a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ (n : ℕ) (T : Finset α), #T = n → (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f x ≠ x) →
      (∀ x ∈ T, f (f x) = x) → Even #T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hT hne hinv
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    set T' := (T.erase x).erase (f x) with hT'
    have hfx : f x ∈ T.erase x := mem_erase.2 ⟨hne x hx, hT x hx⟩
    have hc : #T' + 2 = #T := by
      rw [hT', card_erase_of_mem hfx, card_erase_of_mem hx]
      have : 2 ≤ #T := by
        have := card_le_card (show {x, f x} ⊆ T by
          intro y hy; rcases mem_insert.1 hy with rfl | hy
          · exact hx
          · rw [mem_singleton.1 hy]; exact hT x hx)
        rwa [card_pair (hne x hx).symm] at this
      omega
    have hmem : ∀ y ∈ T', y ∈ T ∧ y ≠ x ∧ y ≠ f x := by
      intro y hy
      simp only [hT', mem_erase] at hy
      exact ⟨hy.2.2, hy.2.1, hy.1⟩
    have hE : Even #T' := by
      refine ih #T' (by omega) T' rfl ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyT, hyx, hyfx⟩ := hmem y hy
        simp only [hT', mem_erase]
        refine ⟨fun h => hyx ?_, fun h => hyfx ?_, hT y hyT⟩
        · rw [← hinv y hyT, h, hinv x hx]
        · rw [← hinv y hyT, h]
      · intro y hy; exact hne y (hmem y hy).1
      · intro y hy; exact hinv y (hmem y hy).1
    rw [← hc]; exact hE.add (by norm_num)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- The standing hypotheses of the upper bound. -/
structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Prop where
  ucn : UCN G
  two_le : 2 ≤ q
  card : Fintype.card V = q ^ 2 + q + 2
  deg : ∀ v, q + 1 ≤ G.degree v

namespace Hyp

variable (h : Hyp G q)
include h

/-- The far vertex of `v`: the other vertex with no common neighbour. -/
noncomputable def far (v : V) : V :=
  (exists_unique_far h.ucn h.two_le h.card h.deg v).exists.choose

theorem far_ne (v : V) : h.far v ≠ v :=
  (exists_unique_far h.ucn h.two_le h.card h.deg v).exists.choose_spec.1

theorem far_no (v u : V) : ¬ (G.Adj v u ∧ G.Adj (h.far v) u) :=
  (exists_unique_far h.ucn h.two_le h.card h.deg v).exists.choose_spec.2 u

theorem eq_far {v x : V} (hx : x ≠ v) (hno : ∀ u, ¬ (G.Adj v u ∧ G.Adj x u)) : x = h.far v :=
  (exists_unique_far h.ucn h.two_le h.card h.deg v).unique ⟨hx, hno⟩
    ⟨h.far_ne v, h.far_no v⟩

theorem far_far (v : V) : h.far (h.far v) = v :=
  (h.eq_far (h.far_ne v).symm fun u hu => h.far_no v u ⟨hu.2, hu.1⟩).symm

theorem exists_common {v x : V} (hx : x ≠ v) (hxf : x ≠ h.far v) :
    ∃ u, G.Adj v u ∧ G.Adj x u := by
  by_contra hc; push Not at hc
  exact hxf (h.eq_far hx fun u hu => hc u hu.1 hu.2)

theorem degree (v : V) : G.degree v = q + 1 := degree_eq h.ucn h.two_le h.card h.deg v

/-- The number of common neighbours. -/
theorem card_common (v x : V) :
    #((G.neighborFinset v).filter fun u => G.Adj u x) =
      if x = v then q + 1 else if x = h.far v then 0 else 1 := by
  split_ifs with h1 h2
  · subst h1
    rw [filter_true_of_mem fun u hu => ((G.mem_neighborFinset x u).1 hu).symm,
      card_neighborFinset_eq_degree, h.degree]
  · subst h2
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu hux
    exact h.far_no v u ⟨(G.mem_neighborFinset v u).1 hu, hux.symm⟩
  · obtain ⟨u, hvu, hxu⟩ := h.exists_common h1 h2
    rw [card_eq_one]
    refine ⟨u, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨(G.mem_neighborFinset v u).2 hvu,
      hxu.symm⟩, fun w hw => ?_⟩⟩
    rw [mem_filter, mem_neighborFinset] at hw
    exact h.ucn v x w u (Ne.symm h1) hw.1 hw.2.symm hvu hxu

/-- **Parity**: the neighbours of `v` other than its far vertex pair up into triangles. -/
theorem even_degree_sub (v : V) :
    Even ((q + 1) - if G.Adj v (h.far v) then 1 else 0) := by
  set T := (G.neighborFinset v).erase (h.far v) with hT
  have hTc : #T = (q + 1) - if G.Adj v (h.far v) then 1 else 0 := by
    split_ifs with ha
    · rw [hT, card_erase_of_mem ((G.mem_neighborFinset v _).2 ha), card_neighborFinset_eq_degree,
        h.degree]
    · rw [hT, erase_eq_of_notMem (by rwa [mem_neighborFinset]), card_neighborFinset_eq_degree,
        h.degree]; rfl
  have hmemT : ∀ u, u ∈ T ↔ G.Adj v u ∧ u ≠ h.far v := by
    intro u; rw [hT, mem_erase, mem_neighborFinset]; tauto
  have hex : ∀ u ∈ T, ∃ w, G.Adj v w ∧ G.Adj u w := by
    intro u hu
    rw [hmemT] at hu
    exact h.exists_common hu.1.ne.symm hu.2
  classical
  let c : V → V := fun u => if hu : u ∈ T then (hex u hu).choose else u
  have hc : ∀ u ∈ T, G.Adj v (c u) ∧ G.Adj u (c u) := by
    intro u hu; simp only [c, hu, ↓reduceDIte]; exact (hex u hu).choose_spec
  have hcT : ∀ u ∈ T, c u ∈ T := by
    intro u hu
    rw [hmemT]
    refine ⟨(hc u hu).1, fun he => ?_⟩
    rw [hmemT] at hu
    exact h.far_no v u ⟨hu.1, he ▸ (hc u (by rw [hmemT]; exact hu)).2.symm⟩
  refine hTc ▸ even_card_of_involution c #T T rfl hcT (fun u hu => (hc u hu).2.ne.symm) ?_
  intro u hu
  have h1 := hc (c u) (hcT u hu)
  have h2 := hc u hu
  have hne : c u ≠ v := h2.1.ne.symm
  have hvu : G.Adj v u := ((hmemT u).1 hu).1
  exact h.ucn (c u) v (c (c u)) u hne h1.2 h1.1 h2.2.symm hvu

end Hyp

end ParsonsSqSucc
