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

/-! The definitions `WoodallConjecture.IsDicutShore`, `WoodallConjecture.outArcs` and
`WoodallConjecture.IsDijoin` and the statements `woodall_conjecture.variants.two` and
`woodall_conjecture.variants.dijoin_and_sub_one` are copied verbatim from
google-deepmind/formal-conjectures (commit 74ceaac19),
FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [ACZ23] A. Abdi, G. Cornuéjols and M. Zlatin, *On packing dijoins in digraphs and weighted
  digraphs*, SIAM J. Discrete Math. 37 (2023), 2417-2461, arXiv:2202.00392.
* [ACZ24] A. Abdi, G. Cornuéjols and G. Zambelli, *Arc connectivity and submodular flows in
  digraphs*, Combinatorica 44 (2024), 1069-1090, arXiv:2310.19472.
* [CLR25] G. Cornuéjols, S. Liu and R. Ravi, *Approximately packing dijoins via nowhere-zero flows*,
  Combinatorica 45 (2025), article 32, arXiv:2311.04337.

The proof does not follow [ACZ23], which reduces to a bipartite digraph and quotes theorems on
crossing submodular functions and matroid base polytopes. It has the outline of [ACZ24], where the
theorem is the case `k = 1` of Theorem 2 (its `τ` is the `k` used here), with a direct proof of
integrality in place of the quoted theorem on the intersection of two base systems. Let `r v` be the
outdegree minus the indegree of `v`, so that `r(X)` is the size of the dicut of a shore `X`. The
vector `r / k` lies in the polytope of the zero-sum vectors `z` with `1 ≤ z(X) ≤ r(X) - (k - 1)` for
every shore `X`. An extreme point of it is integral: the shores where one of the two inequalities is
tight cut `V` into blocks with integer sums (`atom_int`), and a dimension count (`exists_dir`) moves
any fractional point in two opposite directions. An integral `z` is the net outflow of a nonnegative
integer flow (`exists_flow`), whose support is the dijoin. -/

open Function

namespace WoodallConjecture

variable {V : Type*}

/-- `X` is the shore of a directed cut of `G`: a nonempty proper vertex set that no arc enters.
The dicut itself is `outArcs G X`. -/
def IsDicutShore (G : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ X → u ∈ X

/-- The arcs of `G` leaving `X`. -/
def outArcs (G : Digraph V) (X : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X}

/-- A dijoin of `G`: a set of arcs of `G` meeting every directed cut. -/
def IsDijoin (G : Digraph V) (J : Set (V × V)) : Prop :=
  (∀ e ∈ J, G.Adj e.1 e.2) ∧ ∀ X, IsDicutShore G X → (J ∩ outArcs G X).Nonempty

end WoodallConjecture

open Finset Classical

namespace DijoinComplement

variable {V : Type*} [Fintype V]

/-- No arc of `A` enters `X`. -/
def NoIn (A : V → V → Prop) (X : Finset V) : Prop := ∀ u v, A u v → v ∈ X → u ∈ X

/-- The net outflow of `x` at `v`. -/
noncomputable def net (x : V → V → ℕ) (v : V) : ℤ := ∑ u, (x v u : ℤ) - ∑ u, (x u v : ℤ)

lemma net_add (x y : V → V → ℕ) (v : V) :
    net (fun a b => x a b + y a b) v = net x v + net y v := by
  simp only [net, Nat.cast_add, sum_add_distrib]; ring

lemma net_single (b c w : V) :
    net (fun a a' => if a = b ∧ a' = c then 1 else 0) w =
      (if w = b then 1 else 0) - (if w = c then 1 else 0) := by
  unfold net
  congr 1
  · by_cases h : w = b <;> simp [h]
  · by_cases h : w = c <;> simp [h]

lemma exists_path_flow (A : V → V → Prop) {v u : V} (h : Relation.ReflTransGen A v u) :
    ∃ x : V → V → ℕ, (∀ a b, x a b ≠ 0 → A a b) ∧
      ∀ w, net x w = (if w = v then 1 else 0) - (if w = u then 1 else 0) := by
  induction h with
  | refl => exact ⟨fun _ _ => 0, by simp, fun w => by simp [net]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨x, hx, hn⟩ := ih
    refine ⟨fun a a' => x a a' + if a = b ∧ a' = c then 1 else 0, ?_, ?_⟩
    · intro a a' h
      by_cases hab : a = b ∧ a' = c
      · obtain ⟨rfl, rfl⟩ := hab; exact hbc
      · simp only [hab, ite_false, add_zero] at h; exact hx a a' h
    · intro w
      rw [net_add, hn, net_single]; ring

omit [Fintype V] in
lemma sum_shift (X : Finset V) (z : V → ℤ) (v u : V) :
    ∑ w ∈ X, (z w - (if w = v then 1 else 0) + (if w = u then 1 else 0)) =
      ∑ w ∈ X, z w - (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0) := by
  rw [sum_add_distrib, sum_sub_distrib]; simp

/-- Lemma 1: a zero-sum integer vector that is nonnegative on the sets no arc enters is the net
outflow of a nonnegative integer flow. -/
lemma exists_flow (A : V → V → Prop) (n : ℕ) : ∀ z : V → ℤ, ∑ v, z v = 0 →
    (∀ X, NoIn A X → 0 ≤ ∑ v ∈ X, z v) → ∑ v, (z v).natAbs ≤ n →
    ∃ x : V → V → ℕ, (∀ a b, x a b ≠ 0 → A a b) ∧ ∀ v, net x v = z v := by
  induction n with
  | zero =>
    intro z _ _ h
    have h0 : ∀ v, z v = 0 := by
      intro v
      have := (sum_eq_zero_iff.mp (Nat.le_zero.mp h)) v (mem_univ v)
      omega
    exact ⟨fun _ _ => 0, by simp, fun v => by simp [net, h0]⟩
  | succ n ih =>
    intro z hz0 hz hn
    by_cases h0 : ∀ v, z v = 0
    · exact ⟨fun _ _ => 0, by simp, fun v => by simp [net, h0]⟩
    push Not at h0
    obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, 0 < z v :=
      exists_pos_of_sum_zero_of_exists_nonzero z hz0 (by obtain ⟨v, hv⟩ := h0; exact ⟨v, mem_univ v, hv⟩)
    let p : Finset V → Prop := fun X => NoIn A X ∧ v ∈ X ∧ ∑ w ∈ X, z w = 0
    let X₀ : Finset V := (univ.filter p).inf id
    have hX₀ : p X₀ := by
      refine Finset.inf_induction ?_ ?_ ?_
      · exact ⟨fun _ _ _ _ => mem_univ _, mem_univ _, hz0⟩
      · rintro X ⟨hX, hvX, hsX⟩ Y ⟨hY, hvY, hsY⟩
        have hi : NoIn A (X ∩ Y) := fun a b hab hb =>
          mem_inter.2 ⟨hX a b hab (mem_inter.1 hb).1, hY a b hab (mem_inter.1 hb).2⟩
        have hu : NoIn A (X ∪ Y) := fun a b hab hb =>
          mem_union.2 ((mem_union.1 hb).imp (hX a b hab) (hY a b hab))
        refine ⟨hi, mem_inter.2 ⟨hvX, hvY⟩, ?_⟩
        have := sum_union_inter (s₁ := X) (s₂ := Y) (f := z)
        have h1 := hz _ hi
        have h2 := hz _ hu
        change ∑ w ∈ X ∩ Y, z w = 0
        omega
      · intro X hX; exact (mem_filter.1 hX).2
    have hmin : ∀ X, p X → X₀ ⊆ X := fun X hX => Finset.inf_le (f := id) (mem_filter.2 ⟨mem_univ _, hX⟩)
    let R : Finset V := univ.filter (Relation.ReflTransGen A v)
    have hd : NoIn A (X₀ \ R) := by
      intro a b hab hb
      rw [mem_sdiff] at hb ⊢
      refine ⟨hX₀.1 a b hab hb.1, fun ha => hb.2 ?_⟩
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.tail hab⟩
    have hsum : ∑ w ∈ X₀ ∩ R, z w ≤ 0 := by
      have h1 := hz _ hd
      have h2 := sum_inter_add_sum_sdiff X₀ R z
      have h3 := hX₀.2.2
      omega
    obtain ⟨u, huR, hu⟩ : ∃ u ∈ X₀ ∩ R, z u < 0 := by
      by_contra hcon
      push Not at hcon
      have hvm : v ∈ X₀ ∩ R := mem_inter.2 ⟨hX₀.2.1, mem_filter.2 ⟨mem_univ _, .refl⟩⟩
      have := single_le_sum hcon hvm
      omega
    rw [mem_inter] at huR
    have huv : u ≠ v := by rintro rfl; omega
    obtain ⟨x, hx, hxn⟩ := ih (fun w => z w - (if w = v then 1 else 0) + (if w = u then 1 else 0))
      (by rw [sum_shift]; simp [hz0])
      (by
        intro X hX
        rw [sum_shift]
        have h1 := hz X hX
        by_cases hvX : v ∈ X <;> by_cases huX : u ∈ X <;> simp only [hvX, huX, ite_true, ite_false]
        · omega
        · have : ∑ w ∈ X, z w ≠ 0 := fun h => huX (hmin X ⟨hX, hvX, h⟩ huR.1)
          omega
        · omega
        · omega)
      (by
        have : ∑ w, (z w - (if w = v then 1 else 0) + (if w = u then 1 else 0)).natAbs <
            ∑ w, (z w).natAbs := by
          refine sum_lt_sum (fun w _ => ?_) ⟨v, mem_univ v, ?_⟩
          · by_cases h1 : w = v
            · subst h1; simp only [ite_true, ite_eq_right huv.symm]; omega
            · by_cases h2 : w = u
              · subst h2; simp only [ite_true, ite_eq_right h1]; omega
              · simp [h1, h2]
          · simp only [ite_true, ite_eq_right huv.symm]; omega
        omega)
    obtain ⟨y, hy, hyn⟩ := exists_path_flow A (mem_filter.1 huR.2).2
    refine ⟨fun a b => x a b + y a b, fun a b h => ?_, fun w => ?_⟩
    · by_cases hxa : x a b = 0
      · exact hy a b (by simpa [hxa] using h)
      · exact hx a b hxa
    · rw [net_add, hxn, hyn]; ring

omit [Fintype V] in
/-- In a family closed under unions of intersecting members, a function with integer sums on the
members has an integer sum on the union of the family. -/
lemma int_sum_biUnion (𝒢 : Finset (Finset V))
    (h𝒢 : ∀ G₁ ∈ 𝒢, ∀ G₂ ∈ 𝒢, Disjoint G₁ G₂ ∨ G₁ ∪ G₂ ∈ 𝒢) (g : V → ℝ)
    (hg : ∀ G ∈ 𝒢, ∃ m : ℤ, ∑ v ∈ G, g v = m) :
    ∃ m : ℤ, ∑ v ∈ 𝒢.biUnion id, g v = m := by
  let ℳ : Finset (Finset V) := 𝒢.filter (Maximal (· ∈ 𝒢))
  have hU : 𝒢.biUnion id = ℳ.biUnion id := by
    ext v
    simp only [mem_biUnion, id]
    constructor
    · rintro ⟨G, hG, hv⟩
      obtain ⟨M, hGM, hM⟩ := 𝒢.exists_le_maximal hG
      exact ⟨M, mem_filter.2 ⟨hM.1, hM⟩, hGM hv⟩
    · rintro ⟨G, hG, hv⟩
      exact ⟨G, (mem_filter.1 hG).1, hv⟩
  have hdis : Set.PairwiseDisjoint (ℳ : Set (Finset V)) id := by
    intro G₁ h₁ G₂ h₂ hne
    have h₁' := (mem_filter.1 (mem_coe.1 h₁)).2
    have h₂' := (mem_filter.1 (mem_coe.1 h₂)).2
    rcases h𝒢 G₁ h₁'.1 G₂ h₂'.1 with h | h
    · exact h
    · have e₁ : G₁ = G₁ ∪ G₂ := le_antisymm subset_union_left (h₁'.2 h subset_union_left)
      have e₂ : G₂ = G₁ ∪ G₂ := le_antisymm subset_union_right (h₂'.2 h subset_union_right)
      exact absurd (e₁.trans e₂.symm) hne
  rw [hU, sum_biUnion hdis]
  have h : ∀ G : Finset V, ∃ m : ℤ, G ∈ 𝒢 → ∑ v ∈ G, g v = m := by
    intro G
    by_cases hG : G ∈ 𝒢
    · obtain ⟨m, hm⟩ := hg G hG; exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hG⟩
  choose m hm using h
  refine ⟨∑ G ∈ ℳ, m G, ?_⟩
  push_cast
  exact sum_congr rfl fun G hG => hm G (mem_filter.1 hG).1

/-- The block of `v` in the partition of `V` given by the values of `a`. -/
noncomputable def fib {Q : Type*} (a : V → Q) (v : V) : Finset V := univ.filter (a · = a v)

/-- The members of `T` that contain `w`. -/
noncomputable def star (T : Finset (Finset V)) (w : V) : Finset (Finset V) := T.filter (w ∈ ·)

/-- Lemma 3: the atoms of the family of tight sets have integer sums. -/
lemma atom_int (L : Finset V → Prop) (hLi : ∀ X Y, L X → L Y → L (X ∩ Y))
    (hLu : ∀ X Y, L X → L Y → L (X ∪ Y)) (f : V → ℝ) (hf0 : ∑ v, f v = 0) (c : ℤ)
    (hc : ∀ X, L X → X.Nonempty → X ≠ univ → (c : ℝ) ≤ ∑ v ∈ X, f v)
    (T : Finset (Finset V))
    (hT : ∀ X, X ∈ T ↔ L X ∧ X.Nonempty ∧ X ≠ univ ∧ ∑ v ∈ X, f v = c) (v : V) :
    ∃ m : ℤ, ∑ w ∈ fib (star T) v, f w = m := by
  have hTT : ∀ X ∈ T, ∀ Y ∈ T, (X ∩ Y).Nonempty → X ∪ Y ≠ univ → X ∩ Y ∈ T ∧ X ∪ Y ∈ T := by
    intro X hX Y hY hne hun
    obtain ⟨hX1, hX2, hX3, hX4⟩ := (hT X).1 hX
    obtain ⟨hY1, hY2, hY3, hY4⟩ := (hT Y).1 hY
    have hi : X ∩ Y ≠ univ := fun h => hX3 (univ_subset_iff.1 (h ▸ inter_subset_left))
    have hu : (X ∪ Y).Nonempty := hX2.mono subset_union_left
    have h1 := hc _ (hLi X Y hX1 hY1) hne hi
    have h2 := hc _ (hLu X Y hX1 hY1) hu hun
    have h3 := sum_union_inter (s₁ := X) (s₂ := Y) (f := f)
    exact ⟨(hT _).2 ⟨hLi X Y hX1 hY1, hne, hi, by linarith⟩,
      (hT _).2 ⟨hLu X Y hX1 hY1, hu, hun, by linarith⟩⟩
  have hint : ∀ X ∈ T, ∀ Y ∈ T, ∃ m : ℤ, ∑ w ∈ X ∩ Y, f w = m := by
    intro X hX Y hY
    have hX4 := ((hT X).1 hX).2.2.2
    have hY4 := ((hT Y).1 hY).2.2.2
    by_cases hne : (X ∩ Y).Nonempty
    · by_cases hun : X ∪ Y = univ
      · have h3 := sum_union_inter (s₁ := X) (s₂ := Y) (f := f)
        rw [hun, hf0] at h3
        exact ⟨2 * c, by push_cast; linarith⟩
      · exact ⟨c, ((hT _).1 (hTT X hX Y hY hne hun).1).2.2.2⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, by simp [hne]⟩
  let 𝒜 : Finset (Finset V) := (T.filter (v ∈ ·)).image compl
  let ℬ : Finset (Finset V) := T.filter (v ∉ ·)
  have h𝒜 : ∀ G₁ ∈ 𝒜, ∀ G₂ ∈ 𝒜, Disjoint G₁ G₂ ∨ G₁ ∪ G₂ ∈ 𝒜 := by
    intro G₁ h₁ G₂ h₂
    obtain ⟨X, hX, rfl⟩ := mem_image.1 h₁
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 h₂
    rw [mem_filter] at hX hY
    by_cases hun : X ∪ Y = univ
    · left
      rw [disjoint_iff_inter_eq_empty, ← compl_union, hun, compl_univ]
    · right
      refine mem_image.2 ⟨X ∩ Y, mem_filter.2 ⟨(hTT X hX.1 Y hY.1 ⟨v, mem_inter.2 ⟨hX.2, hY.2⟩⟩ hun).1,
        mem_inter.2 ⟨hX.2, hY.2⟩⟩, compl_inter X Y⟩
  have hℬ : ∀ G₁ ∈ ℬ, ∀ G₂ ∈ ℬ, Disjoint G₁ G₂ ∨ G₁ ∪ G₂ ∈ ℬ := by
    intro X hX Y hY
    rw [mem_filter] at hX hY
    have hvu : v ∉ X ∪ Y := by simp [hX.2, hY.2]
    by_cases hne : (X ∩ Y).Nonempty
    · right
      exact mem_filter.2 ⟨(hTT X hX.1 Y hY.1 hne (fun h => hvu (h ▸ mem_univ v))).2, hvu⟩
    · left
      rw [not_nonempty_iff_eq_empty] at hne
      exact disjoint_iff_inter_eq_empty.2 hne
  have hcompl : ∀ S : Finset V, ∑ w ∈ Sᶜ, f w = - ∑ w ∈ S, f w := by
    intro S
    have := sum_add_sum_compl S f
    linarith
  obtain ⟨a, ha⟩ := int_sum_biUnion 𝒜 h𝒜 f (by
    intro G hG
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hG
    exact ⟨-c, by rw [hcompl, ((hT X).1 (mem_filter.1 hX).1).2.2.2]; push_cast; ring⟩)
  obtain ⟨b, hb⟩ := int_sum_biUnion ℬ hℬ f (by
    intro Y hY
    exact ⟨c, ((hT Y).1 (mem_filter.1 hY).1).2.2.2⟩)
  obtain ⟨e, he⟩ := int_sum_biUnion 𝒜 h𝒜 (fun w => if w ∈ ℬ.biUnion id then f w else 0) (by
    intro G hG
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hG
    have hX' := (mem_filter.1 hX).1
    obtain ⟨m, hm⟩ := int_sum_biUnion ℬ hℬ (fun w => if w ∈ Xᶜ then f w else 0) (by
      intro Y hY
      have hY' := (mem_filter.1 hY).1
      obtain ⟨m, hm⟩ := hint Y hY' X hX'
      refine ⟨c - m, ?_⟩
      rw [sum_ite_mem, ← sdiff_eq_inter_compl]
      have h1 := sum_inter_add_sum_sdiff Y X f
      have h2 := ((hT Y).1 hY').2.2.2
      push_cast; linarith)
    refine ⟨m, ?_⟩
    rw [sum_ite_mem] at hm ⊢
    rw [inter_comm]; exact hm)
  have hmem : ∀ w, w ∈ fib (star T) v ↔ star T w = star T v := fun w => by simp [fib]
  have hset : fib (star T) v = (𝒜.biUnion id ∪ ℬ.biUnion id)ᶜ := by
    ext w
    rw [hmem, mem_compl, mem_union, not_or, mem_biUnion, mem_biUnion]
    constructor
    · intro h
      constructor
      · rintro ⟨G, hG, hw⟩
        obtain ⟨X, hX, rfl⟩ := mem_image.1 hG
        have : X ∈ star T w := h ▸ hX
        exact (mem_compl.1 hw) (mem_filter.1 this).2
      · rintro ⟨Y, hY, hw⟩
        have hY' := mem_filter.1 hY
        have : Y ∈ star T v := h ▸ mem_filter.2 ⟨hY'.1, hw⟩
        exact hY'.2 (mem_filter.1 this).2
    · rintro ⟨h1, h2⟩
      refine filter_congr fun X hX => ⟨fun hw => ?_, fun hv => ?_⟩
      · by_contra hv
        exact h2 ⟨X, mem_filter.2 ⟨hX, hv⟩, hw⟩
      · by_contra hw
        exact h1 ⟨Xᶜ, mem_image.2 ⟨X, mem_filter.2 ⟨hX, hv⟩, rfl⟩, mem_compl.2 hw⟩
  rw [hset, hcompl]
  rw [sum_ite_mem] at he
  have h3 := sum_union_inter (s₁ := 𝒜.biUnion id) (s₂ := ℬ.biUnion id) (f := f)
  exact ⟨e - a - b, by push_cast; linarith⟩

lemma two_le_card_fiber {Q : Type*} (a : V → Q) (z : V → ℝ)
    (h : ∀ v, ∃ m : ℤ, ∑ w ∈ univ.filter (a · = a v), z w = m)
    (F : Finset V) (hF : ∀ v, v ∉ F ↔ ∃ m : ℤ, z v = m) :
    2 * #(F.image a) ≤ #F := by
  refine mul_card_image_le_card_of_maps_to (fun v hv => mem_image_of_mem a hv) 2 ?_
  intro q hq
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
  by_contra hcon
  have hone : F.filter (a · = a v) = {v} := by
    have hvm : v ∈ F.filter (a · = a v) := mem_filter.2 ⟨hv, rfl⟩
    refine (eq_singleton_iff_unique_mem.2 ⟨hvm, fun w hw => ?_⟩)
    exact card_le_one.1 (by omega) w hw v hvm
  refine absurd hv ((hF v).2 ?_)
  obtain ⟨m, hm⟩ := h v
  have hint : ∀ w, ∃ n : ℤ, w ∉ F → z w = n := by
    intro w
    by_cases hw : w ∈ F
    · exact ⟨0, fun h => absurd hw h⟩
    · obtain ⟨n, hn⟩ := (hF w).1 hw; exact ⟨n, fun _ => hn⟩
  choose n hn using hint
  have hsplit := sum_filter_add_sum_filter_not (univ.filter (a · = a v)) (· ∈ F) z
  have h1 : (univ.filter (a · = a v)).filter (· ∈ F) = {v} := by
    rw [← hone]; ext w; simp [and_comm]
  rw [h1, sum_singleton, hm] at hsplit
  have h2 : ∑ w ∈ (univ.filter (a · = a v)).filter (· ∉ F), z w =
      ((∑ w ∈ (univ.filter (a · = a v)).filter (· ∉ F), n w : ℤ) : ℝ) := by
    push_cast
    exact sum_congr rfl fun w hw => hn w (mem_filter.1 hw).2
  rw [h2] at hsplit
  exact ⟨m - ∑ w ∈ (univ.filter (a · = a v)).filter (· ∉ F), n w, by push_cast at hsplit ⊢; linarith⟩

lemma sum_eq_sum_fibers {Q : Type*} (a : V → Q) (d : V → ℝ) :
    ∑ v, d v = ∑ q ∈ univ.image a, ∑ w ∈ univ.filter (a · = q), d w :=
  (sum_fiberwise_of_maps_to (fun v _ => mem_image_of_mem a (mem_univ v)) d).symm

/-- Lemma 4: if `z` has integer sums on the blocks of two partitions and is not integral, some
nonzero vector supported on the fractional coordinates of `z` sums to zero on every block. -/
lemma exists_dir {Q₁ Q₂ : Type*} (a₁ : V → Q₁) (a₂ : V → Q₂) (z : V → ℝ)
    (h₁ : ∀ v, ∃ m : ℤ, ∑ w ∈ fib a₁ v, z w = m)
    (h₂ : ∀ v, ∃ m : ℤ, ∑ w ∈ fib a₂ v, z w = m)
    (hz : ∃ v, ¬ ∃ m : ℤ, z v = m) :
    ∃ d : V → ℝ, d ≠ 0 ∧ (∀ v, (∃ m : ℤ, z v = m) → d v = 0) ∧
      (∀ v, ∑ w ∈ fib a₁ v, d w = 0) ∧
      (∀ v, ∑ w ∈ fib a₂ v, d w = 0) := by
  simp only [fib] at h₁ h₂ ⊢
  obtain ⟨v₀, hv₀⟩ := hz
  let F : Finset V := univ.filter (fun v => ¬ ∃ m : ℤ, z v = m)
  have hF : ∀ v, v ∉ F ↔ ∃ m : ℤ, z v = m := by intro v; simp [F]
  have hv₀F : v₀ ∈ F := mem_filter.2 ⟨mem_univ _, hv₀⟩
  have c1 := two_le_card_fiber a₁ z h₁ F hF
  have c2 := two_le_card_fiber a₂ z h₂ F hF
  have hq₀ : a₂ v₀ ∈ F.image a₂ := mem_image_of_mem _ hv₀F
  let S₁ : Finset Q₁ := F.image a₁
  let S₂ : Finset Q₂ := (F.image a₂).erase (a₂ v₀)
  let Φ : (V → ℝ) →ₗ[ℝ] ((Fᶜ : Finset V) → ℝ) × (S₁ → ℝ) × (S₂ → ℝ) :=
    { toFun := fun d => (fun v => d v, fun q => ∑ w ∈ univ.filter (a₁ · = (q : Q₁)), d w,
        fun q => ∑ w ∈ univ.filter (a₂ · = (q : Q₂)), d w)
      map_add' := by
        intro d e
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext q <;> simp [sum_add_distrib]
      map_smul' := by
        intro t d
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext q <;> simp [mul_sum] }
  have hrank : Module.finrank ℝ (((Fᶜ : Finset V) → ℝ) × (S₁ → ℝ) × (S₂ → ℝ)) <
      Module.finrank ℝ (V → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have e1 : #S₂ + 1 = #(F.image a₂) := card_erase_add_one hq₀
    have e2 : #Fᶜ + #F = Fintype.card V := card_compl_add_card F
    change #Fᶜ + (#(F.image a₁) + #S₂) < _
    have : 0 < #(F.image a₂) := card_pos.2 ⟨_, hq₀⟩
    omega
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hrank)
  have hΦ : Φ d = 0 := hd
  have k0 : ∀ v, v ∉ F → d v = 0 := by
    intro v hv
    exact congrFun (congrArg Prod.fst hΦ) ⟨v, mem_compl.2 hv⟩
  have k1 : ∀ q ∈ S₁, ∑ w ∈ univ.filter (a₁ · = q), d w = 0 := by
    intro q hq
    exact congrFun (congrArg (fun p => p.2.1) hΦ) ⟨q, hq⟩
  have k2 : ∀ q ∈ S₂, ∑ w ∈ univ.filter (a₂ · = q), d w = 0 := by
    intro q hq
    exact congrFun (congrArg (fun p => p.2.2) hΦ) ⟨q, hq⟩
  have l1 : ∀ q, ∑ w ∈ univ.filter (a₁ · = q), d w = 0 := by
    intro q
    by_cases hq : q ∈ S₁
    · exact k1 q hq
    · refine sum_eq_zero fun w hw => k0 w fun hwF => hq ?_
      exact mem_image.2 ⟨w, hwF, (mem_filter.1 hw).2⟩
  have l2 : ∀ q, q ≠ a₂ v₀ → ∑ w ∈ univ.filter (a₂ · = q), d w = 0 := by
    intro q hq0
    by_cases hq : q ∈ S₂
    · exact k2 q hq
    · refine sum_eq_zero fun w hw => k0 w fun hwF => hq ?_
      exact mem_erase.2 ⟨hq0, mem_image.2 ⟨w, hwF, (mem_filter.1 hw).2⟩⟩
  have htot : ∑ v, d v = 0 := by
    rw [sum_eq_sum_fibers a₁ d]; exact sum_eq_zero fun q _ => l1 q
  have l3 : ∑ w ∈ univ.filter (a₂ · = a₂ v₀), d w = 0 := by
    rw [sum_eq_sum_fibers a₂ d, sum_eq_single_of_mem (a₂ v₀) (mem_image_of_mem _ (mem_univ _))
      (fun q _ hq => l2 q hq)] at htot
    exact htot
  refine ⟨d, hd0, fun v hv => k0 v ((hF v).2 hv), fun v => l1 _, fun v => ?_⟩
  by_cases h : a₂ v = a₂ v₀
  · rw [h]; exact l3
  · exact l2 _ h

/-- A vector that sums to zero on the blocks of `T` sums to zero on every member of `T`. -/
lemma sum_tight_eq_zero (T : Finset (Finset V)) (d : V → ℝ)
    (hd : ∀ v, ∑ w ∈ fib (star T) v, d w = 0) (X : Finset V) (hX : X ∈ T) : ∑ v ∈ X, d v = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := star T) (fun v hv => mem_image_of_mem (star T) hv) d]
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
  rw [← hd v]
  refine sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [fib, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  have : X ∈ star T w := h ▸ mem_filter.2 ⟨hX, hv⟩
  exact (mem_filter.1 this).2

lemma sum_univ_eq_zero {Q : Type*} (a : V → Q) (d : V → ℝ) (hd : ∀ v, ∑ w ∈ fib a v, d w = 0) :
    ∑ v, d v = 0 := by
  rw [sum_eq_sum_fibers a d]
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨v, -, rfl⟩ := mem_image.1 hq
  exact hd v

/-- The polytope of step 2: `z` has zero sum, `1 ≤ z(X) ≤ r(X) - c` for the proper members of `L`,
and entries of absolute value at most `M`. -/
def poly (L : Finset V → Prop) (r : V → ℝ) (c M : ℝ) : Set (V → ℝ) :=
  {z | ∑ v, z v = 0 ∧ (∀ X, L X → X.Nonempty → X ≠ univ →
    1 ≤ ∑ v ∈ X, z v ∧ ∑ v ∈ X, z v ≤ ∑ v ∈ X, r v - c) ∧ ∀ v, |z v| ≤ M}

lemma isCompact_poly (L : Finset V → Prop) (r : V → ℝ) (c M : ℝ) : IsCompact (poly L r c M) := by
  refine (isCompact_Icc (a := fun _ : V => -M) (b := fun _ : V => M)).of_isClosed_subset ?_ ?_
  · have hcont : ∀ X : Finset V, Continuous fun z : V → ℝ => ∑ v ∈ X, z v :=
      fun X => continuous_finsetSum X fun v _ => continuous_apply v
    unfold poly
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (hcont univ) continuous_const).inter (IsClosed.inter ?_ ?_)
    · refine isClosed_iInter fun X => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => ?_
      exact (isClosed_le continuous_const (hcont X)).inter (isClosed_le (hcont X) continuous_const)
    · exact isClosed_iInter fun v => isClosed_le (continuous_apply v).abs continuous_const
  · rintro z ⟨-, -, hz⟩
    exact ⟨fun v => (abs_le.1 (hz v)).1, fun v => (abs_le.1 (hz v)).2⟩

/-- A small move from a point of the polytope, along a vector that sums to zero on the tight sets and
vanishes at the integral coordinates, stays in the polytope. -/
lemma eventually_mem_poly (L : Finset V → Prop) (r : V → ℝ) (c : ℝ) (M : ℤ) (z d : V → ℝ)
    (hz : z ∈ poly L r c M) (hd0 : ∑ v, d v = 0) (hdint : ∀ v, (∃ m : ℤ, z v = m) → d v = 0)
    (h₁ : ∀ X, L X → X.Nonempty → X ≠ univ → 1 = ∑ v ∈ X, z v → ∑ v ∈ X, d v = 0)
    (h₂ : ∀ X, L X → X.Nonempty → X ≠ univ → ∑ v ∈ X, z v = ∑ v ∈ X, r v - c → ∑ v ∈ X, d v = 0) :
    ∀ᶠ ε in nhds (0 : ℝ), (fun v => z v + ε * d v) ∈ poly L r c M := by
  obtain ⟨hz0, hzX, hzM⟩ := hz
  have hsum : ∀ (X : Finset V) (ε : ℝ), ∑ v ∈ X, (z v + ε * d v) = ∑ v ∈ X, z v + ε * ∑ v ∈ X, d v :=
    fun X ε => by rw [sum_add_distrib, mul_sum]
  have hcts : ∀ a b : ℝ, Filter.Tendsto (fun ε : ℝ => a + ε * b) (nhds 0) (nhds a) := by
    intro a b
    have : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    simpa using this.tendsto 0
  have e1 : ∀ᶠ ε in nhds (0 : ℝ), ∀ X : Finset V, L X → X.Nonempty → X ≠ univ →
      1 ≤ ∑ v ∈ X, (z v + ε * d v) ∧ ∑ v ∈ X, (z v + ε * d v) ≤ ∑ v ∈ X, r v - c := by
    rw [Filter.eventually_all]
    intro X
    by_cases k1 : L X; swap
    · exact .of_forall fun _ h => absurd h k1
    by_cases k2 : X.Nonempty; swap
    · exact .of_forall fun _ _ h => absurd h k2
    by_cases k3 : X ≠ univ; swap
    · exact .of_forall fun _ _ _ h => absurd h k3
    obtain ⟨lo, hi⟩ := hzX X k1 k2 k3
    have E1 : ∀ᶠ ε in nhds (0 : ℝ), 1 ≤ ∑ v ∈ X, (z v + ε * d v) := by
      rcases lo.eq_or_lt with h | h
      · refine .of_forall fun ε => ?_
        rw [hsum, h₁ X k1 k2 k3 h, mul_zero, add_zero]; exact lo
      · filter_upwards [(hcts (∑ v ∈ X, z v) (∑ v ∈ X, d v)).eventually_const_lt h] with ε hε
        rw [hsum]; exact hε.le
    have E2 : ∀ᶠ ε in nhds (0 : ℝ), ∑ v ∈ X, (z v + ε * d v) ≤ ∑ v ∈ X, r v - c := by
      rcases hi.eq_or_lt with h | h
      · refine .of_forall fun ε => ?_
        rw [hsum, h₂ X k1 k2 k3 h, mul_zero, add_zero]; exact hi
      · filter_upwards [(hcts (∑ v ∈ X, z v) (∑ v ∈ X, d v)).eventually_lt_const h] with ε hε
        rw [hsum]; exact hε.le
    filter_upwards [E1, E2] with ε h4 h5 _ _ _ using ⟨h4, h5⟩
  have e2 : ∀ᶠ ε in nhds (0 : ℝ), ∀ v, |z v + ε * d v| ≤ (M : ℝ) := by
    rw [Filter.eventually_all]
    intro v
    rcases (hzM v).eq_or_lt with h | h
    · have hv : ∃ m : ℤ, z v = m := by
        rcases abs_choice (z v) with h' | h'
        · exact ⟨M, by rw [← h, h']⟩
        · exact ⟨-M, by push_cast; linarith⟩
      refine .of_forall fun ε => ?_
      rw [hdint v hv, mul_zero, add_zero]; exact hzM v
    · filter_upwards [((hcts (z v) (d v)).abs).eventually_lt_const h] with ε hε using hε.le
  filter_upwards [e1, e2] with ε k1 k2
  refine ⟨?_, k1, k2⟩
  rw [hsum, hz0, hd0]; ring

/-- An extreme point of the polytope is integral. -/
lemma extreme_int (L : Finset V → Prop) (hLi : ∀ X Y, L X → L Y → L (X ∩ Y))
    (hLu : ∀ X Y, L X → L Y → L (X ∪ Y)) (r : V → ℤ) (hr0 : ∑ v, r v = 0) (c M : ℤ) (z : V → ℝ)
    (hz : z ∈ (poly L (fun v => (r v : ℝ)) c M).extremePoints ℝ) (v : V) : ∃ m : ℤ, z v = m := by
  have hR0 : ∑ v, (r v : ℝ) = 0 := by exact_mod_cast hr0
  obtain ⟨hz0, hzX, hzM⟩ := hz.1
  let T₁ : Finset (Finset V) :=
    univ.filter fun X => L X ∧ X.Nonempty ∧ X ≠ univ ∧ ∑ v ∈ X, z v = ((1 : ℤ) : ℝ)
  let T₂ : Finset (Finset V) :=
    univ.filter fun X => L X ∧ X.Nonempty ∧ X ≠ univ ∧ ∑ v ∈ X, ((r v : ℝ) - z v) = (c : ℝ)
  by_contra hcon
  have A₁ := atom_int L hLi hLu z hz0 1
    (fun X h1 h2 h3 => by rw [Int.cast_one]; exact (hzX X h1 h2 h3).1) T₁
    (fun X => by simp only [T₁, mem_filter, mem_univ, true_and])
  have A₂ := atom_int L hLi hLu (fun v => (r v : ℝ) - z v)
    (by rw [sum_sub_distrib, hR0, hz0, sub_zero]) c
    (fun X h1 h2 h3 => by
      rw [sum_sub_distrib]
      have := (hzX X h1 h2 h3).2
      linarith) T₂ (fun X => by simp only [T₂, mem_filter, mem_univ, true_and])
  have A₃ : ∀ v, ∃ m : ℤ, ∑ w ∈ fib (star T₂) v, z w = m := by
    intro v
    obtain ⟨m, hm⟩ := A₂ v
    rw [sum_sub_distrib] at hm
    refine ⟨∑ w ∈ fib (star T₂) v, r w - m, ?_⟩
    push_cast
    linarith
  obtain ⟨d, hd0, hdint, hd₁, hd₂⟩ := exists_dir (star T₁) (star T₂) z A₁ A₃ ⟨v, hcon⟩
  have hev := eventually_mem_poly L (fun v => (r v : ℝ)) c M z d hz.1 (sum_univ_eq_zero _ d hd₁) hdint
    (fun X h1 h2 h3 h4 => sum_tight_eq_zero T₁ d hd₁ X
      (mem_filter.2 ⟨mem_univ _, h1, h2, h3, by rw [← h4, Int.cast_one]⟩))
    (fun X h1 h2 h3 h4 => sum_tight_eq_zero T₂ d hd₂ X
      (mem_filter.2 ⟨mem_univ _, h1, h2, h3, by rw [sum_sub_distrib, h4]; ring⟩))
  have hneg : ∀ᶠ ε in nhds (0 : ℝ), (fun v => z v + (-ε) * d v) ∈ poly L (fun v => (r v : ℝ)) c M := by
    have : Filter.Tendsto (fun ε : ℝ => -ε) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact this.eventually hev
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((hev.and hneg).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hε' : (0 : ℝ) < ε := hε
  have hseg : z ∈ openSegment ℝ (fun v => z v + ε * d v) (fun v => z v + (-ε) * d v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 := (mem_extremePoints_iff_left.1 hz).2 _ h1 _ h2 hseg
  refine hd0 (funext fun v => ?_)
  have h4 := congrFun h3 v
  simp only [add_eq_left, mul_eq_zero] at h4
  exact h4.resolve_left hε'.ne'

/-- Steps 2 to 5: if `r` has zero sum and `r(X) ≥ k` on the proper members of a ring family `L`, some
integer vector `z` of zero sum has `1 ≤ z(X) ≤ r(X) - (k - 1)` on all of them. -/
lemma exists_int_point (L : Finset V → Prop) (hLi : ∀ X Y, L X → L Y → L (X ∩ Y))
    (hLu : ∀ X Y, L X → L Y → L (X ∪ Y)) (r : V → ℤ) (hr0 : ∑ v, r v = 0) (k : ℕ) (hk : 1 ≤ k)
    (hr : ∀ X, L X → X.Nonempty → X ≠ univ → (k : ℤ) ≤ ∑ v ∈ X, r v) :
    ∃ z : V → ℤ, ∑ v, z v = 0 ∧ ∀ X, L X → X.Nonempty → X ≠ univ →
      1 ≤ ∑ v ∈ X, z v ∧ ∑ v ∈ X, z v ≤ ∑ v ∈ X, r v - (k - 1) := by
  let M : ℤ := ∑ v, |r v|
  have hR0 : ∑ v, (r v : ℝ) = 0 := by exact_mod_cast hr0
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hKn : (poly L (fun v => (r v : ℝ)) ((k - 1 : ℤ) : ℝ) M).Nonempty := by
    refine ⟨fun v => r v / k, ?_, ?_, ?_⟩
    · rw [← sum_div, hR0, zero_div]
    · intro X h1 h2 h3
      have h : (k : ℝ) ≤ ∑ v ∈ X, (r v : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 (hr X h1 h2 h3)
        push_cast at this
        exact this
      rw [← sum_div]
      constructor
      · rwa [le_div_iff₀ hk0, one_mul]
      · rw [div_le_iff₀ hk0]
        push_cast
        nlinarith
    · intro v
      rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
      have h1 : |r v| ≤ M := single_le_sum (f := fun v => |r v|) (fun _ _ => abs_nonneg _) (mem_univ v)
      have h2 : |(r v : ℝ)| ≤ M := by exact_mod_cast h1
      have h3 : (0 : ℝ) ≤ M := (abs_nonneg _).trans h2
      nlinarith
  obtain ⟨z, hz⟩ := (isCompact_poly L (fun v => (r v : ℝ)) ((k - 1 : ℤ) : ℝ) M).extremePoints_nonempty hKn
  choose y hy using extreme_int L hLi hLu r hr0 (k - 1) M z hz
  have hs : ∀ X : Finset V, ∑ v ∈ X, z v = ((∑ v ∈ X, y v : ℤ) : ℝ) := by
    intro X; push_cast; exact sum_congr rfl fun v _ => hy v
  obtain ⟨hz0, hzX, -⟩ := hz.1
  refine ⟨y, ?_, fun X h1 h2 h3 => ?_⟩
  · rw [hs] at hz0; exact_mod_cast hz0
  · obtain ⟨lo, hi⟩ := hzX X h1 h2 h3
    rw [hs] at lo hi
    have hi' : ((∑ v ∈ X, y v : ℤ) : ℝ) ≤ ((∑ v ∈ X, r v - (k - 1) : ℤ) : ℝ) := by
      push_cast at hi ⊢; exact hi
    exact ⟨by exact_mod_cast lo, Int.cast_le.1 hi'⟩

/-- On a set that no arc enters, the net outflow is the flow on the leaving arcs. -/
lemma sum_net (A : V → V → Prop) (x : V → V → ℕ) (hx : ∀ a b, x a b ≠ 0 → A a b) (X : Finset V)
    (hX : NoIn A X) :
    ∑ v ∈ X, net x v = ((∑ e ∈ univ.filter (fun e : V × V => e.1 ∈ X ∧ e.2 ∉ X), x e.1 e.2 : ℕ) : ℤ) := by
  have h1 : univ.filter (fun e : V × V => e.1 ∈ X ∧ e.2 ∉ X) = X ×ˢ Xᶜ := by
    ext e; simp
  have h2 : ∑ v ∈ X, ∑ u, (x v u : ℤ) = ∑ v ∈ X, ∑ u ∈ X, (x v u : ℤ) + ∑ v ∈ X, ∑ u ∈ Xᶜ, (x v u : ℤ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (sum_add_sum_compl X _).symm
  have h3 : ∑ v ∈ X, ∑ u, (x u v : ℤ) = ∑ v ∈ X, ∑ u ∈ X, (x u v : ℤ) := by
    refine sum_congr rfl fun v hv => (sum_subset (subset_univ X) fun u _ hu => ?_).symm
    by_contra h
    exact hu (hX u v (hx u v (by exact_mod_cast h)) hv)
  have h4 : ∑ v ∈ X, ∑ u ∈ X, (x u v : ℤ) = ∑ v ∈ X, ∑ u ∈ X, (x v u : ℤ) := sum_comm
  simp only [net, sum_sub_distrib]
  rw [h2, h3, h4, h1, sum_product]
  push_cast
  ring

lemma sum_net_univ (x : V → V → ℕ) : ∑ v, net x v = 0 := by
  simp only [net, sum_sub_distrib]
  rw [sum_comm, sub_self]

open WoodallConjecture in
/-- The theorem of Abdi, Cornuéjols and Zlatin. -/
theorem main (G : Digraph V) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J₁ J₂ : Set (V × V), Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧ (∀ e ∈ J₂, G.Adj e.1 e.2) ∧
      ∀ X, IsDicutShore G X → k - 1 ≤ (J₂ ∩ outArcs G X).ncard := by
  let χ : V → V → ℕ := fun a b => if G.Adj a b then 1 else 0
  have hχ : ∀ a b, χ a b ≠ 0 → G.Adj a b := by
    intro a b hab; by_contra hn; exact hab (by simp [χ, hn])
  let O : Finset V → Finset (V × V) := fun X => univ.filter (fun e => e.1 ∈ X ∧ e.2 ∉ X)
  let D : Finset V → Finset (V × V) := fun X => (O X).filter (fun e => G.Adj e.1 e.2)
  have hD : ∀ X : Finset V, outArcs G (X : Set V) = (D X : Set (V × V)) := by
    intro X; ext e; simp [outArcs, D, O]; tauto
  have hr : ∀ X, NoIn G.Adj X → ∑ v ∈ X, net χ v = (#(D X) : ℤ) := by
    intro X hX
    rw [sum_net G.Adj χ hχ X hX]
    congr 1
    exact (card_filter _ _).symm
  have hshore : ∀ X : Finset V, NoIn G.Adj X → X.Nonempty → X ≠ univ → IsDicutShore G (X : Set V) := by
    intro X h1 h2 h3
    refine ⟨by exact_mod_cast h2, ?_, fun u v huv hv => by exact_mod_cast h1 u v huv (by exact_mod_cast hv)⟩
    obtain ⟨v, hv⟩ := not_forall.1 (fun hall => h3 (eq_univ_iff_forall.2 hall))
    exact ⟨v, by simpa using hv⟩
  obtain ⟨z, hz0, hz⟩ := exists_int_point (NoIn G.Adj)
    (fun X Y hX hY a b hab hb =>
      mem_inter.2 ⟨hX a b hab (mem_inter.1 hb).1, hY a b hab (mem_inter.1 hb).2⟩)
    (fun X Y hX hY a b hab hb => mem_union.2 ((mem_union.1 hb).imp (hX a b hab) (hY a b hab)))
    (net χ) (sum_net_univ χ) k hk (by
      intro X h1 h2 h3
      rw [hr X h1]
      have := h _ (hshore X h1 h2 h3)
      rw [hD, Set.ncard_coe_finset] at this
      exact_mod_cast this)
  obtain ⟨x, hxA, hxn⟩ := exists_flow G.Adj _ z hz0 (by
    intro X hX
    by_cases h2 : X.Nonempty
    · by_cases h3 : X = univ
      · rw [h3, hz0]
      · have := (hz X hX h2 h3).1; omega
    · rw [not_nonempty_iff_eq_empty.1 h2, sum_empty]) le_rfl
  have hfin : ∀ X : Set V, IsDicutShore G X → ∃ Y : Finset V, X = (Y : Set V) ∧ NoIn G.Adj Y ∧
      1 ≤ ∑ e ∈ O Y, x e.1 e.2 ∧ ∑ e ∈ O Y, x e.1 e.2 + (k - 1) ≤ #(D Y) := by
    intro X hX
    obtain ⟨hne, hcne, hin⟩ := hX
    refine ⟨X.toFinset, by simp, ?_, ?_⟩
    · intro u v huv hv; simp only [Set.mem_toFinset] at hv ⊢; exact hin u v huv hv
    have hY : NoIn G.Adj X.toFinset := by
      intro u v huv hv; simp only [Set.mem_toFinset] at hv ⊢; exact hin u v huv hv
    have hzY := hz X.toFinset hY (by simpa using hne) (by
      intro hu
      obtain ⟨v, hv⟩ := hcne
      have : v ∈ X.toFinset := hu ▸ mem_univ v
      exact hv (by simpa using this))
    have hs : ∑ v ∈ X.toFinset, z v = ((∑ e ∈ O X.toFinset, x e.1 e.2 : ℕ) : ℤ) := by
      rw [← sum_net G.Adj x hxA _ hY]; exact sum_congr rfl fun v _ => (hxn v).symm
    rw [hs, hr _ hY] at hzY
    omega
  refine ⟨{e | x e.1 e.2 ≠ 0}, {e | G.Adj e.1 e.2 ∧ x e.1 e.2 = 0}, ?_, ⟨fun e he => hxA _ _ he, ?_⟩,
    fun e he => he.1, ?_⟩
  · rw [Set.disjoint_left]; exact fun e h1 h2 => h1 h2.2
  · intro X hX
    obtain ⟨Y, rfl, -, h1, -⟩ := hfin X hX
    obtain ⟨e, he, hxe⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ e ∈ O Y, x e.1 e.2 ≠ 0)
    refine ⟨e, hxe, hxA _ _ hxe, ?_⟩
    simpa [O] using he
  · intro X hX
    obtain ⟨Y, rfl, -, -, h2⟩ := hfin X hX
    have h3 : {e : V × V | G.Adj e.1 e.2 ∧ x e.1 e.2 = 0} ∩ outArcs G (Y : Set V) =
        ((D Y).filter (fun e => x e.1 e.2 = 0) : Set (V × V)) := by
      rw [hD]; ext e
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_coe, mem_filter, D]
      tauto
    rw [h3, Set.ncard_coe_finset]
    have h4 := card_filter_add_card_filter_not (s := D Y) (fun e => x e.1 e.2 = 0)
    have h5 : #((D Y).filter (fun e => ¬ x e.1 e.2 = 0)) ≤ ∑ e ∈ O Y, x e.1 e.2 := by
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun e he => Nat.one_le_iff_ne_zero.2 (mem_filter.1 he).2).trans ?_
      exact sum_le_sum_of_subset ((filter_subset _ _).trans (filter_subset _ _))
    omega

end DijoinComplement

namespace WoodallConjecture

/-- If every directed cut has at least $k \ge 1$ arcs, the arcs contain a dijoin and a disjoint
set of arcs meeting every directed cut in at least $k - 1$ arcs [ACZ23]. -/
theorem woodall_conjecture.variants.dijoin_and_sub_one {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (hk : 1 ≤ k) (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J₁ J₂ : Set (V × V), Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧ (∀ e ∈ J₂, G.Adj e.1 e.2) ∧
      ∀ X, IsDicutShore G X → k - 1 ≤ (J₂ ∩ outArcs G X).ncard := by
  exact DijoinComplement.main G k hk h

/-- The case $k = 2$: if every directed cut has at least two arcs, there are two disjoint
dijoins [CLR25, Corollary 2]. -/
theorem woodall_conjecture.variants.two {V : Type} [Fintype V] (G : Digraph V)
    (h : ∀ X, IsDicutShore G X → 2 ≤ (outArcs G X).ncard) :
    ∃ J₁ J₂ : Set (V × V), IsDijoin G J₁ ∧ IsDijoin G J₂ ∧ Disjoint J₁ J₂ := by
  obtain ⟨J₁, J₂, h1, h2, h3, h4⟩ := DijoinComplement.main G 2 (by norm_num) h
  exact ⟨J₁, J₂, h2, ⟨h3, fun X hX => (Set.ncard_pos (Set.toFinite _)).1 (h4 X hX)⟩, h1⟩

end WoodallConjecture

end
