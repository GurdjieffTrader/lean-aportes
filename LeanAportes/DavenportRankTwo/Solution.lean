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

public import LeanAportes.DavenportRankTwo.UpperBound

@[expose] public section

/-! # Olson's theorem in rank two

The statement `davenport_constant_rank_three.variants.rank_two` of `Challenge.lean`, over the same
definitions, copied below: for `n₁ ∣ n₂`, the Davenport constant of `ℤ/n₁ × ℤ/n₂` is `n₁ + n₂ - 1`.
The upper bound is `LeanAportes.DavenportRankTwo.upper_bound` (`UpperBound.lean`); the lower bound is
the sequence of `n₁ - 1` copies of `(1, 0)` and `n₂ - 1` copies of `(0, 1)`.

* J. E. Olson, *A combinatorial problem on finite Abelian groups, II*, J. Number Theory 1 (1969),
  195--199.
-/

open Finset

namespace DavenportConstantRankThree

/-- A sequence `s : List G` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G] (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ t.sum = 0

/-- The Davenport constant $\mathsf{D}(G)$ of an additive abelian group $G$: the least natural
number $d$ such that every list over $G$ of length at least $d$ has a nonempty zero-sum sublist. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {d : ℕ | ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s}

/-- A nonempty zero-sum set of positions gives a nonempty zero-sum sublist. -/
theorem hasNonemptyZeroSumSublist_of_finset {G : Type*} [AddCommGroup G] (s : List G)
    (T : Finset (Fin s.length)) (hT : T.Nonempty) (h0 : ∑ i ∈ T, s.get i = 0) :
    HasNonemptyZeroSumSublist s := by
  classical
  let m : Multiset G := T.val.map s.get
  have hm : m ≤ (s : Multiset G) := by
    calc m ≤ (univ : Finset (Fin s.length)).val.map s.get :=
          Multiset.map_le_map (Finset.val_le_iff.2 (subset_univ T))
      _ = (s : Multiset G) := by rw [Fin.univ_val_map, List.ofFn_get]
  rw [← Multiset.coe_toList m, Multiset.coe_le] at hm
  obtain ⟨l, hl, hls⟩ := hm
  refine ⟨l, hls, ?_, ?_⟩
  · intro hnil
    have h1 : l.length = #T := by
      rw [hl.length_eq, Multiset.length_toList]
      simp [m]
    rw [hnil] at h1
    exact (card_pos.2 hT).ne' (by simpa using h1.symm)
  · rw [hl.sum_eq, Multiset.sum_toList]
    exact h0

/--
**Olson's theorem for rank-two finite abelian groups** (Olson 1969).

For all positive integers $n_1, n_2 \ge 1$ with $n_1 \mid n_2$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1.
$$
-/
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  classical
  have hup : ∀ s : List (ZMod n₁ × ZMod n₂), n₁ + n₂ - 1 ≤ s.length →
      HasNonemptyZeroSumSublist s := by
    intro s hs
    obtain ⟨T, -, hT, h0⟩ := LeanAportes.DavenportRankTwo.upper_bound n₁ hn₁ n₂ h12 hn₂
      (fun i : Fin s.length => s.get i) univ (by simpa using hs)
    exact hasNonemptyZeroSumSublist_of_finset s T hT h0
  refine le_antisymm (Nat.sInf_le hup) (le_csInf ⟨_, hup⟩ fun d hd => ?_)
  by_contra hlt
  rw [not_le] at hlt
  let x : ZMod n₁ × ZMod n₂ := (1, 0)
  let y : ZMod n₁ × ZMod n₂ := (0, 1)
  obtain ⟨t, hsub, hne, hsum⟩ :=
    hd (List.replicate (n₁ - 1) x ++ List.replicate (n₂ - 1) y) (by simp; omega)
  rw [List.sublist_append_iff] at hsub
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hsub
  rw [List.sublist_replicate_iff] at h₁ h₂
  obtain ⟨c₁, hc₁, rfl⟩ := h₁
  obtain ⟨c₂, hc₂, rfl⟩ := h₂
  have hs1 := congrArg Prod.fst hsum
  have hs2 := congrArg Prod.snd hsum
  simp [x, y, List.sum_replicate] at hs1 hs2
  rw [ZMod.natCast_eq_zero_iff] at hs1 hs2
  have e1 : c₁ = 0 := Nat.eq_zero_of_dvd_of_lt hs1 (by omega)
  have e2 : c₂ = 0 := Nat.eq_zero_of_dvd_of_lt hs2 (by omega)
  subst e1 e2
  simp at hne

end DavenportConstantRankThree
