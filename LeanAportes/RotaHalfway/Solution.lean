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

/-! The statement `RotaBasisConjecture.rota_basis_conjecture.variants.halfway` is copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/Wikipedia/RotaBasisConjecture.lean,
without the `@[category]` attribute.

* [BKPS20] Bucić, M., Kwan, M., Pokrovskiy, A. and Sudakov, B., *Halfway to Rota's basis conjecture*.
  Int. Math. Res. Not. IMRN (2020). [arXiv:1810.07462](https://arxiv.org/abs/1810.07462) -/

/-! Take `f` disjoint rainbow independent sets of maximal total size. An element is freed by a set `I` of indices
if the family can be changed only in `I`, with the same total size, so that the element can then be added to a member
in `I`. Adding an index to `I` makes the set of freed elements grow, and all of them are already in use, which is a
contradiction once the growth starts with enough elements. To start it, among the families of maximal size one takes
a family that maximises `∑ W ^ (number of missing colours)`. -/

namespace HalfwayRota

open Finset Function
open scoped Classical

noncomputable section

section Matroids

variable {α : Type*} {M : Matroid α}

/-- At least `#X - #I` elements of an independent set `X` extend an independent set `I`. -/
lemma card_augment {I X : Finset α} (hI : M.Indep (I : Set α)) (hX : M.Indep (X : Set α)) :
    #X ≤ #I + #{y ∈ X | y ∉ I ∧ M.Indep (insert y (I : Set α))} := by
  set Y := {y ∈ X | y ∉ I ∧ M.Indep (insert y (I : Set α))} with hY
  by_contra! h
  have hs : #(X \ Y) + #Y = #X := card_sdiff_add_card_eq_card (filter_subset _ _)
  obtain ⟨e, he, heI, hi⟩ := hI.augment_finset (J := X \ Y)
    (hX.subset (by exact_mod_cast sdiff_subset)) (by omega)
  rw [mem_sdiff] at he
  exact he.2 (mem_filter.2 ⟨he.1, heI, hi⟩)

/-- If `y` depends on `S`, then it already depends on the elements that it can replace. -/
lemma not_indep_of_swaps {S T : Finset α} {y : α} (hS : M.Indep (S : Set α)) (hyE : y ∈ M.E)
    (hy : y ∉ S) (hd : ¬ M.Indep (insert y (S : Set α)))
    (hT : ∀ x ∈ S, M.Indep (insert y ((S.erase x : Finset α) : Set α)) → x ∈ T) :
    ¬ M.Indep (insert y (T : Set α)) := by
  have hy' : y ∉ (S : Set α) := by simpa using hy
  have hcl : y ∈ M.closure S := by
    by_contra h
    exact hd ((hS.insert_indep_iff_of_notMem hy').2 ⟨hyE, h⟩)
  have hc := hS.fundCircuit_isCircuit hcl hy'
  intro hi
  refine hc.not_indep (hi.subset fun x hx => ?_)
  rcases M.fundCircuit_subset_insert y S hx with rfl | h1
  · exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ (hT x h1 ?_)
    have h2 := (hS.mem_fundCircuit_iff hcl hy').1 hx
    have hxy : y ≠ x := by
      rintro rfl
      exact hy h1
    convert h2 using 1
    ext z
    by_cases hz : z = y
    · subst hz
      simp [hxy]
    · simp [hz, and_comm]

/-- After replacing `x` by `y`, every element independent of `S` can still be added. -/
lemma indep_swap_add {S : Finset α} {x y z : α} (hS : M.Indep (S : Set α)) (hyE : y ∈ M.E)
    (hy : y ∉ S) (hd : ¬ M.Indep (insert y (S : Set α)))
    (hx : M.Indep (insert y ((S.erase x : Finset α) : Set α))) (hz : z ∉ S)
    (hzi : M.Indep (insert z (S : Set α))) :
    M.Indep (insert z (insert y ((S.erase x : Finset α) : Set α))) := by
  have hzy : z ≠ y := by
    rintro rfl
    exact hd hzi
  have h1 := (hS.insert_indep_iff_of_notMem (by simpa using hz)).1 hzi
  have hcl : y ∈ M.closure S := by
    by_contra h
    exact hd ((hS.insert_indep_iff_of_notMem (by simpa using hy)).2 ⟨hyE, h⟩)
  refine (hx.insert_indep_iff_of_notMem (by simp [hzy, hz])).2 ⟨h1.1, fun h => h1.2 ?_⟩
  refine M.closure_subset_closure_of_subset_closure ?_ h
  refine Set.insert_subset hcl ?_
  refine Set.Subset.trans ?_ (M.subset_closure S hS.subset_ground)
  exact_mod_cast erase_subset _ _

/-- If no element of `X` extends `S`, then at least `#X` elements of `S` can be replaced. -/
lemma card_swaps {S X : Finset α} (hS : M.Indep (S : Set α)) (hX : M.Indep (X : Set α))
    (hXS : ∀ y ∈ X, y ∉ S) (hno : ∀ y ∈ X, ¬ M.Indep (insert y (S : Set α))) :
    #X ≤ #{x ∈ S | ∃ y ∈ X, M.Indep (insert y ((S.erase x : Finset α) : Set α))} := by
  by_contra! h
  obtain ⟨y, hy, -, hi⟩ := Matroid.Indep.augment_finset (M := M)
    (hS.subset (by exact_mod_cast filter_subset _ _)) hX h
  refine not_indep_of_swaps hS (hX.subset_ground (by exact_mod_cast hy)) (hXS y hy) (hno y hy) ?_ hi
  exact fun x hx hx' => mem_filter.2 ⟨hx, y, hy, hx'⟩

/-- Injective replacements of the elements of `S` by elements of `X`. -/
lemma exists_matching {S X : Finset α} (hS : M.Indep (S : Set α)) (hX : M.Indep (X : Set α))
    (hc : #S ≤ #X) :
    ∃ φ : α → α, (∀ x ∈ S, φ x ∈ X ∧ φ x ∉ S.erase x ∧
      M.Indep (insert (φ x) ((S.erase x : Finset α) : Set α))) ∧ Set.InjOn φ S := by
  let t : S → Finset α := fun x => {y ∈ X | y ∉ S.erase x ∧
    M.Indep (insert y ((S.erase (x : α) : Finset α) : Set α))}
  have hall : ∀ s : Finset S, #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    set W : Finset α := s.map ⟨Subtype.val, Subtype.val_injective⟩ with hW
    have hWS : W ⊆ S := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      exact a.2
    have hWc : #W = #s := card_map _
    have hmem : ∀ x (hx : x ∈ S), x ∈ W → (⟨x, hx⟩ : S) ∈ s := by
      intro x hx hxW
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hxW
      exact ha
    have hI : M.Indep ((S \ W : Finset α) : Set α) :=
      hS.subset (by exact_mod_cast sdiff_subset)
    have h1 := card_augment hI hX
    have h2 : #(S \ W) + #W = #S := card_sdiff_add_card_eq_card hWS
    refine (show #s ≤ #{y ∈ X | y ∉ S \ W ∧ M.Indep (insert y ((S \ W : Finset α) : Set α))} by
      omega).trans (card_le_card fun y hy => ?_)
    obtain ⟨hyX, hyW, hyi⟩ := mem_filter.1 hy
    rw [mem_biUnion]
    by_cases hyS : y ∈ S
    · have hyW' : y ∈ W := by
        by_contra h
        exact hyW (mem_sdiff.2 ⟨hyS, h⟩)
      refine ⟨⟨y, hyS⟩, hmem y hyS hyW', mem_filter.2 ⟨hyX, by simp, ?_⟩⟩
      have : insert y ((S.erase y : Finset α) : Set α) = S := by
        exact_mod_cast insert_erase hyS
      simpa only [this] using hS
    by_cases hi : M.Indep (insert y (S : Set α))
    · refine ⟨x₀, hx₀, mem_filter.2 ⟨hyX, fun h => hyS (mem_of_mem_erase h), hi.subset ?_⟩⟩
      exact Set.insert_subset_insert (by exact_mod_cast erase_subset _ _)
    · by_contra hcon
      refine not_indep_of_swaps hS (hX.subset_ground (by exact_mod_cast hyX)) hyS hi ?_ hyi
      intro x hx hx'
      refine mem_sdiff.2 ⟨hx, fun hxW => hcon ⟨⟨x, hx⟩, hmem x hx hxW, mem_filter.2 ⟨hyX, ?_, hx'⟩⟩⟩
      exact fun h => hyS (mem_of_mem_erase h)
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun x => if h : x ∈ S then g ⟨x, h⟩ else x, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have := mem_filter.1 (hgt ⟨x, hx⟩)
    simpa only [dite_eq_left hx] using this
  · have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    simp only [dite_eq_left hx', dite_eq_left hy'] at hxy
    exact congrArg Subtype.val (hg hxy)

end Matroids

/-- Distinct representatives when every set has at least as many elements as there are sets. -/
lemma distinct_reps {ι α : Type*} (L : Finset ι) (hL : L.Nonempty) (t : ι → Finset α)
    (h : ∀ l ∈ L, #L ≤ #(t l)) : ∃ z : ι → α, Set.InjOn z L ∧ ∀ l ∈ L, z l ∈ t l := by
  obtain ⟨l₀, hl₀⟩ := hL
  have hall : ∀ s : Finset L, #s ≤ #(s.biUnion fun l => t l) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    calc #s ≤ #L := by simpa using card_le_univ s
      _ ≤ #(t l) := h l l.2
      _ ≤ _ := card_le_card (subset_biUnion_of_mem (fun l : L => t l) hl)
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨fun l => if h : l ∈ L then g ⟨l, h⟩ else g ⟨l₀, hl₀⟩, fun x hx y hy hxy => ?_,
    fun l hl => ?_⟩
  · have hx' : x ∈ L := hx
    have hy' : y ∈ L := hy
    simp only [dite_eq_left hx', dite_eq_left hy'] at hxy
    exact congrArg Subtype.val (hg hxy)
  · simpa only [dite_eq_left hl] using hgt ⟨l, hl⟩

/-- A bounded natural-valued function attains its maximum on a nonempty predicate. -/
lemma exists_max {β : Type*} (P : β → Prop) (g : β → ℕ) (N : ℕ) (hex : ∃ x, P x)
    (hb : ∀ x, P x → g x ≤ N) : ∃ x, P x ∧ ∀ y, P y → g y ≤ g x := by
  obtain ⟨x, hx, hmin⟩ := (measure fun x => N - g x).wf.has_min {x | P x} hex
  refine ⟨x, hx, fun y hy => ?_⟩
  have h1 : ¬ N - g y < N - g x := hmin y hy
  have h2 := hb x hx
  have h3 := hb y hy
  omega

variable {α ι : Type*} [Fintype ι] {n : ℕ}

/-- `B` is a family of `n` bases of size `n`, and `col` gives the index of each element. -/
structure Setup (M : Matroid α) (B : Fin n → Finset α) (col : α → Fin n) : Prop where
  base : ∀ c, M.IsBase (B c : Set α)
  card : ∀ c, #(B c) = n
  col : ∀ c, ∀ x ∈ B c, col x = c

/-- Rainbow independent sets. -/
structure RIS (M : Matroid α) (B : Fin n → Finset α) (col : α → Fin n) (S : Finset α) : Prop where
  indep : M.Indep (S : Set α)
  mem : ∀ x ∈ S, x ∈ B (col x)
  inj : Set.InjOn col S

/-- The elements used by a family. -/
def used (S : ι → Finset α) : Finset α := univ.biUnion S

/-- The total size of a family. -/
def vol (S : ι → Finset α) : ℕ := ∑ i, #(S i)

/-- Families of disjoint rainbow independent sets. -/
structure Valid (M : Matroid α) (B : Fin n → Finset α) (col : α → Fin n) (S : ι → Finset α) :
    Prop where
  ris : ∀ i, RIS M B col (S i)
  disj : ∀ i j, i ≠ j → Disjoint (S i) (S j)

/-- Families of maximal volume. -/
structure Best (M : Matroid α) (B : Fin n → Finset α) (col : α → Fin n) (S : ι → Finset α) :
    Prop where
  valid : Valid M B col S
  max : ∀ S' : ι → Finset α, Valid M B col S' → vol S' ≤ vol S

variable {M : Matroid α} {B : Fin n → Finset α} {col : α → Fin n} {S : ι → Finset α}

lemma mem_used {x : α} : x ∈ used S ↔ ∃ i, x ∈ S i := by simp [used]

lemma RIS.subset {T T' : Finset α} (h : RIS M B col T) (hT : T' ⊆ T) : RIS M B col T' :=
  ⟨h.indep.subset (by exact_mod_cast hT), fun x hx => h.mem x (hT hx),
    h.inj.mono (by exact_mod_cast hT)⟩

lemma RIS.card_le {T : Finset α} (h : RIS M B col T) : #T ≤ n := by
  simpa using card_le_card_of_injOn (t := (univ : Finset (Fin n))) col (fun _ _ => by simp) h.inj

lemma RIS.insert (H : Setup M B col) {T : Finset α} (h : RIS M B col T) {c : Fin n} {y : α}
    (hy : y ∈ B c) (hc : ∀ x ∈ T, col x ≠ c) (hi : M.Indep (insert y (T : Set α))) :
    RIS M B col (insert y T) := by
  have hyc := H.col c y hy
  refine ⟨by simpa using hi, fun x hx => ?_, ?_⟩
  · rcases mem_insert.1 hx with rfl | hx
    · rwa [hyc]
    · exact h.mem x hx
  · intro x hx x' hx' he
    rcases mem_insert.1 (mem_coe.1 hx) with h1 | h1 <;>
      rcases mem_insert.1 (mem_coe.1 hx') with h2 | h2
    · rw [h1, h2]
    · exact absurd (he.symm.trans (h1 ▸ hyc)) (hc _ h2)
    · exact absurd (he.trans (h2 ▸ hyc)) (hc _ h1)
    · exact h.inj h1 h2 he

lemma vol_update (i : ι) (T : Finset α) : vol (update S i T) + #(S i) = vol S + #T := by
  unfold vol
  rw [← add_sum_erase univ (fun j => #(update S i T j)) (mem_univ i),
    ← add_sum_erase univ (fun j => #(S j)) (mem_univ i)]
  have : ∑ x ∈ univ.erase i, #(update S i T x) = ∑ x ∈ univ.erase i, #(S x) :=
    sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  simp only [this, update_self]
  ring

lemma Valid.update (h : Valid M B col S) (i : ι) {T : Finset α} (hT : RIS M B col T)
    (hd : ∀ x ∈ T, x ∈ S i ∨ x ∉ used S) : Valid M B col (update S i T) := by
  have key : ∀ j, j ≠ i → Disjoint T (S j) := by
    intro j hj
    rw [disjoint_left]
    intro x hx hxj
    rcases hd x hx with h1 | h1
    · exact disjoint_left.1 (h.disj j i hj) hxj h1
    · exact h1 (mem_used.2 ⟨j, hxj⟩)
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · by_cases hj : j = i
    · subst hj
      simpa using hT
    · simpa [update_of_ne hj] using h.ris j
  · by_cases hj : j = i
    · subst hj
      simpa [update_of_ne hjk.symm] using key k hjk.symm
    · by_cases hk : k = i
      · subst hk
        simpa [update_of_ne hj] using (key j hj).symm
      · simpa [update_of_ne hj, update_of_ne hk] using h.disj j k hjk

lemma Best.of_vol (h : Best M B col S) {S' : ι → Finset α} (hv : Valid M B col S')
    (he : vol S' = vol S) : Best M B col S' :=
  ⟨hv, fun S'' h'' => he ▸ h.max S'' h''⟩

lemma Best.no_aug (h : Best M B col S) {i : ι} {y : α} (hy : y ∉ used S) :
    ¬ RIS M B col (insert y (S i)) := by
  intro hr
  have hyi : y ∉ S i := fun hyi => hy (mem_used.2 ⟨i, hyi⟩)
  have h1 := h.max _ (h.valid.update i hr fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inr hy
    · exact Or.inl hx)
  have h2 := vol_update (S := S) i (insert y (S i))
  rw [card_insert_of_notMem hyi] at h2
  omega

/-- Each colour is used at most once by each member of the family. -/
lemma Valid.card_free (h : Valid M B col S) (H : Setup M B col) (c : Fin n) :
    n ≤ Fintype.card ι + #(B c \ used S) := by
  have h1 : #(B c ∩ used S) ≤ Fintype.card ι := by
    calc #(B c ∩ used S) ≤ #(univ.biUnion fun i => {x ∈ S i | col x = c}) := by
          refine card_le_card fun x hx => ?_
          obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
          obtain ⟨i, hi⟩ := mem_used.1 hx2
          exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hi, H.col c x hx1⟩⟩
      _ ≤ ∑ i : ι, #{x ∈ S i | col x = c} := card_biUnion_le
      _ ≤ ∑ _i : ι, 1 := by
          refine sum_le_sum fun i _ => card_le_one.2 fun x hx y hy => ?_
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          exact (h.ris i).inj hx1 hy1 (hx2.trans hy2.symm)
      _ = Fintype.card ι := by simp
  have h2 := card_sdiff_add_card_inter (B c) (used S)
  rw [H.card c] at h2
  omega

/-- The elements of `S m` that can be replaced by an unused element of colour `c`. -/
def swapSet (M : Matroid α) (B : Fin n → Finset α) (S : ι → Finset α) (m : ι) (c : Fin n) :
    Finset α :=
  {x ∈ S m | ∃ y ∈ B c \ used S, M.Indep (insert y (((S m).erase x : Finset α) : Set α))}

lemma Best.dep (h : Best M B col S) (H : Setup M B col) {m : ι} {c : Fin n}
    (hc : ∀ x ∈ S m, col x ≠ c) {y : α} (hy : y ∈ B c \ used S) :
    ¬ M.Indep (insert y (S m : Set α)) := fun hi =>
  h.no_aug (mem_sdiff.1 hy).2 ((h.valid.ris m).insert H (mem_sdiff.1 hy).1 hc hi)

lemma Best.card_swapSet (h : Best M B col S) (H : Setup M B col) {m : ι} {c : Fin n}
    (hc : ∀ x ∈ S m, col x ≠ c) : n ≤ Fintype.card ι + #(swapSet M B S m c) := by
  have h1 := h.valid.card_free H c
  have h2 := card_swaps (X := B c \ used S) (h.valid.ris m).indep
    ((H.base c).indep.subset (by exact_mod_cast sdiff_subset))
    (fun y hy hyS => hc y hyS (H.col c y (mem_sdiff.1 hy).1)) (fun y hy => h.dep H hc hy)
  unfold swapSet
  omega

lemma Best.swap (h : Best M B col S) (H : Setup M B col) {m : ι} {c : Fin n}
    (hc : ∀ x ∈ S m, col x ≠ c) {x : α} (hx : x ∈ swapSet M B S m c) :
    ∃ y ∈ B c, y ∉ used S ∧ RIS M B col (insert y ((S m).erase x)) ∧
      ∀ z ∈ B (col x), z ∉ S m → M.Indep (insert z (S m : Set α)) →
        z ∉ insert y ((S m).erase x) ∧ RIS M B col (insert z (insert y ((S m).erase x))) := by
  obtain ⟨hxS, y, hy, hi⟩ := mem_filter.1 hx
  obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
  have hR : RIS M B col (insert y ((S m).erase x)) :=
    ((h.valid.ris m).subset (erase_subset _ _)).insert H hy1
      (fun w hw => hc w (mem_of_mem_erase hw)) hi
  refine ⟨y, hy1, hy2, hR, fun z hz hzS hzi => ?_⟩
  have hyS : y ∉ S m := fun hyS => hy2 (mem_used.2 ⟨m, hyS⟩)
  have hzc := H.col _ z hz
  have hyc := H.col _ y hy1
  refine ⟨fun hzm => ?_, hR.insert H hz (fun w hw => ?_) ?_⟩
  · rcases mem_insert.1 hzm with rfl | hzm
    · exact hc x hxS (hzc.symm.trans hyc)
    · exact hzS (mem_of_mem_erase hzm)
  · rcases mem_insert.1 hw with rfl | hw
    · rw [hyc]
      exact (hc x hxS).symm
    · intro he
      exact ne_of_mem_erase hw ((h.valid.ris m).inj (mem_of_mem_erase hw) hxS he)
  · have := indep_swap_add (h.valid.ris m).indep ((H.base c).subset_ground (by exact_mod_cast hy1))
      hyS (h.dep H hc hy) hi hzS hzi
    simpa using this

/-- Replacing an element by an unused one keeps the volume. -/
lemma Best.update_swap (h : Best M B col S) {m : ι} {x y : α} (hx : x ∈ S m) (hy : y ∉ used S)
    (hR : RIS M B col (insert y ((S m).erase x))) :
    Best M B col (update S m (insert y ((S m).erase x))) := by
  refine h.of_vol (h.valid.update m hR fun w hw => ?_) ?_
  · rcases mem_insert.1 hw with rfl | hw
    · exact Or.inr hy
    · exact Or.inl (mem_of_mem_erase hw)
  · have h1 := vol_update (S := S) m (insert y ((S m).erase x))
    have hyS : y ∉ (S m).erase x := fun hyS => hy (mem_used.2 ⟨m, mem_of_mem_erase hyS⟩)
    rw [card_insert_of_notMem hyS, card_erase_add_one hx] at h1
    omega

lemma used_update {m : ι} {T : Finset α} {w : α} (hw : w ∈ used (update S m T)) :
    w ∈ T ∨ ∃ j, j ≠ m ∧ w ∈ S j := by
  obtain ⟨j, hj⟩ := mem_used.1 hw
  by_cases hjm : j = m
  · subst hjm
    left
    simpa using hj
  · right
    exact ⟨j, hjm, by simpa [update_of_ne hjm] using hj⟩

/-- The elements that can be added to `S m` after a swap with an unused element of colour `c`. -/
def addSet (M : Matroid α) (B : Fin n → Finset α) (col : α → Fin n) (S : ι → Finset α) (m : ι)
    (c : Fin n) : Finset α :=
  {z ∈ univ.biUnion B | z ∉ S m ∧ M.Indep (insert z (S m : Set α)) ∧
    ∃ x ∈ swapSet M B S m c, col x = col z}

lemma Best.card_addSet (h : Best M B col S) (H : Setup M B col) {m : ι} {c : Fin n}
    (hc : ∀ x ∈ S m, col x ≠ c) :
    (n - Fintype.card ι) * (n - #(S m)) ≤ #(addSet M B col S m c) := by
  have h1 := h.card_swapSet H hc
  let G : α → Finset α := fun x => {z ∈ B (col x) | z ∉ S m ∧ M.Indep (insert z (S m : Set α))}
  have hG : ∀ x, n - #(S m) ≤ #(G x) := by
    intro x
    have := card_augment (h.valid.ris m).indep (H.base (col x)).indep
    rw [H.card] at this
    simp only [G]
    omega
  have hsub : (swapSet M B S m c).biUnion G ⊆ addSet M B col S m c := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_biUnion.1 hz
    obtain ⟨hz1, hz2, hz3⟩ := mem_filter.1 hzx
    exact mem_filter.2 ⟨mem_biUnion.2 ⟨_, mem_univ _, hz1⟩, hz2, hz3, x, hx, (H.col _ z hz1).symm⟩
  calc (n - Fintype.card ι) * (n - #(S m)) ≤ #(swapSet M B S m c) * (n - #(S m)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _x ∈ swapSet M B S m c, (n - #(S m)) := by simp
    _ ≤ ∑ x ∈ swapSet M B S m c, #(G x) := sum_le_sum fun x _ => hG x
    _ = #((swapSet M B S m c).biUnion G) := by
        refine (card_biUnion fun x hx y hy hxy => disjoint_left.2 fun z hz hz' => hxy ?_).symm
        refine (h.valid.ris m).inj (mem_filter.1 hx).1 (mem_filter.1 hy).1 ?_
        exact (H.col _ z (mem_filter.1 hz).1).symm.trans (H.col _ z (mem_filter.1 hz').1)
    _ ≤ _ := card_le_card hsub

lemma Best.addSet_spec (h : Best M B col S) (H : Setup M B col) {m : ι} {c : Fin n}
    (hc : ∀ x ∈ S m, col x ≠ c) {z : α} (hz : z ∈ addSet M B col S m c) :
    ∃ x ∈ S m, ∃ y ∈ B c, y ∉ used S ∧ col x = col z ∧ RIS M B col (insert y ((S m).erase x)) ∧
      z ∉ insert y ((S m).erase x) ∧ RIS M B col (insert z (insert y ((S m).erase x))) := by
  obtain ⟨hz1, hz2, hz3, x, hx, hxz⟩ := mem_filter.1 hz
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := h.swap H hc hx
  obtain ⟨d, -, hd⟩ := mem_biUnion.1 hz1
  have hzB : z ∈ B (col x) := by
    rw [hxz, H.col d z hd]
    exact hd
  exact ⟨x, (mem_filter.1 hx).1, y, hy1, hy2, hxz, hy3, hy4 z hzB hz2 hz3⟩

/-- `z` is freed by the indices `I` and the colours `C`: after changing the family only in `I`, with
new elements only of colours in `C`, the element `z` can be added to some member in `I`. -/
def Freed (M : Matroid α) (B : Fin n → Finset α) (col : α → Fin n) (S : ι → Finset α)
    (I : Finset ι) (C : Finset (Fin n)) (z : α) : Prop :=
  ∃ S' : ι → Finset α, Best M B col S' ∧ (∀ j, j ∉ I → S' j = S j) ∧
    (∀ w ∈ used S', w ∈ used S ∨ col w ∈ C) ∧ col z ∉ C ∧
    ∃ i ∈ I, z ∉ S' i ∧ RIS M B col (insert z (S' i))

lemma Freed.mem_used {I : Finset ι} {C : Finset (Fin n)} {z : α} (h : Freed M B col S I C z) :
    z ∈ used S := by
  obtain ⟨S', hS', -, h2, h3, i, -, -, h6⟩ := h
  by_contra hz
  exact hS'.no_aug (fun hz' => (h2 z hz').elim hz h3) h6

lemma Best.freed_of_addSet (h : Best M B col S) (H : Setup M B col) {m : ι} {c : Fin n}
    (hc : ∀ x ∈ S m, col x ≠ c) {z : α} (hz : z ∈ addSet M B col S m c) :
    Freed M B col S {m} {c} z := by
  obtain ⟨x, hx, y, hy1, hy2, hxz, hy3, hy4, hy5⟩ := h.addSet_spec H hc hz
  refine ⟨_, h.update_swap hx hy2 hy3, fun j hj => ?_, fun w hw => ?_, ?_, m, by simp, ?_, ?_⟩
  · exact update_of_ne (by simpa using hj) _ _
  · rcases used_update hw with hw | ⟨j, -, hw⟩
    · rcases mem_insert.1 hw with rfl | hw
      · right
        simp [H.col c w hy1]
      · left
        exact HalfwayRota.mem_used.2 ⟨m, mem_of_mem_erase hw⟩
    · left
      exact HalfwayRota.mem_used.2 ⟨j, hw⟩
  · rw [← hxz]
    simpa using hc x hx
  · simpa using hy4
  · simpa using hy5

/-- A freed element of `S m` can be moved into a member with index in `I`. -/
lemma Freed.transfer {I : Finset ι} {C : Finset (Fin n)} {x : α} {m : ι}
    (h : Freed M B col S I C x) (hm : m ∉ I) (hx : x ∈ S m) :
    ∃ S' : ι → Finset α, Best M B col S' ∧ S' m = (S m).erase x ∧
      (∀ j, j ∉ insert m I → S' j = S j) ∧ ∀ w ∈ used S', w ∈ used S ∨ col w ∈ C := by
  obtain ⟨S', hS', h1, h2, -, i, hi, h5, h6⟩ := h
  have him : i ≠ m := by
    rintro rfl
    exact hm hi
  have hSm := h1 m hm
  have hxm : x ∈ S' m := by rwa [hSm]
  set S₁ := update S' m ((S' m).erase x) with hS₁
  have hv₁ : Valid M B col S₁ := hS'.valid.update m ((hS'.valid.ris m).subset (erase_subset _ _))
    fun w hw => Or.inl (mem_of_mem_erase hw)
  have hi₁ : S₁ i = S' i := update_of_ne him _ _
  have hx₁ : x ∉ used S₁ := by
    intro hx₁
    rcases used_update hx₁ with h | ⟨j, hj, h⟩
    · simp at h
    · exact disjoint_left.1 (hS'.valid.disj j m hj) h hxm
  have hv₂ : Valid M B col (update S₁ i (insert x (S₁ i))) := by
    refine hv₁.update i (by rwa [hi₁]) fun w hw => ?_
    rcases mem_insert.1 hw with rfl | hw
    · exact Or.inr hx₁
    · exact Or.inl hw
  have e₁ := vol_update (S := S') m ((S' m).erase x)
  have e₂ := vol_update (S := S₁) i (insert x (S₁ i))
  rw [← card_erase_add_one hxm] at e₁
  rw [card_insert_of_notMem (by rwa [hi₁])] at e₂
  refine ⟨_, hS'.of_vol hv₂ (by rw [← hS₁] at e₁; omega), ?_, fun j hj => ?_, fun w hw => ?_⟩
  · rw [update_of_ne him.symm, hS₁, update_self, hSm]
  · rw [mem_insert, not_or] at hj
    rw [update_of_ne (fun h : j = i => hj.2 (by rw [h]; exact hi)), hS₁, update_of_ne hj.1, h1 j hj.2]
  · have : w ∈ used S' := by
      rcases used_update hw with hw | ⟨j, -, hw⟩
      · rcases mem_insert.1 hw with rfl | hw
        · exact HalfwayRota.mem_used.2 ⟨m, hxm⟩
        · exact HalfwayRota.mem_used.2 ⟨i, by rwa [hi₁] at hw⟩
      · have hw' : w ∈ used S₁ := HalfwayRota.mem_used.2 ⟨j, hw⟩
        rcases used_update hw' with hw | ⟨j, -, hw⟩
        · exact HalfwayRota.mem_used.2 ⟨m, mem_of_mem_erase hw⟩
        · exact HalfwayRota.mem_used.2 ⟨j, hw⟩
    exact h2 w this

/-- The elements outside the members in `I` that are freed by `I` and at most `k` colours. -/
def freedSet (M : Matroid α) (B : Fin n → Finset α) (col : α → Fin n) (S : ι → Finset α)
    (I : Finset ι) (k : ℕ) : Finset α :=
  {z ∈ used S | z ∉ I.biUnion S ∧ ∃ C : Finset (Fin n), #C ≤ k ∧ Freed M B col S I C z}

/-- Each freed element of `S m` frees about `n - #ι` further elements. -/
lemma Best.step (h : Best M B col S) (H : Setup M B col) {I : Finset ι} {m : ι} (hm : m ∉ I)
    {A : Finset α} (hA : A ⊆ S m) {k : ℕ}
    (hF : ∀ x ∈ A, ∃ C : Finset (Fin n), #C ≤ k ∧ Freed M B col S I C x) :
    #A * (n - Fintype.card ι - k) ≤
      #(freedSet M B col S (insert m I) (k + 1)) + #(insert m I) * n := by
  have hmatch : ∀ d : Fin n, ∃ φ : α → α, (∀ x ∈ S m, φ x ∈ B d ∧ φ x ∉ (S m).erase x ∧
      M.Indep (insert (φ x) (((S m).erase x : Finset α) : Set α))) ∧ Set.InjOn φ (S m) :=
    fun d => exists_matching (h.valid.ris m).indep (H.base d).indep
      ((h.valid.ris m).card_le.trans (H.card d).ge)
  choose φ hφ hφi using hmatch
  have key : ∀ x ∈ A, ∃ D : Finset (Fin n), n - Fintype.card ι - k ≤ #D ∧
      ∀ d ∈ D, ∃ C : Finset (Fin n), #C ≤ k + 1 ∧ Freed M B col S (insert m I) C (φ d x) := by
    intro x hx
    obtain ⟨C, hC, hf⟩ := hF x hx
    obtain ⟨S', hS', hm', hj', hu'⟩ := hf.transfer hm (hA hx)
    have hc : ∀ w ∈ S' m, col w ≠ col x := by
      intro w hw he
      rw [hm'] at hw
      exact ne_of_mem_erase hw ((h.valid.ris m).inj (mem_of_mem_erase hw) (hA hx) he)
    have h1 := hS'.card_swapSet H hc
    refine ⟨(swapSet M B S' m (col x)).image col \ C, ?_, fun d hd => ?_⟩
    · have h2 : #((swapSet M B S' m (col x)).image col) = #(swapSet M B S' m (col x)) :=
        card_image_of_injOn ((hS'.valid.ris m).inj.mono (by
          exact_mod_cast filter_subset _ _))
      have h3 := le_card_sdiff C ((swapSet M B S' m (col x)).image col)
      omega
    · obtain ⟨hd1, hdC⟩ := mem_sdiff.1 hd
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hd1
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hS'.swap H hc hx'
      obtain ⟨p1, p2, p3⟩ := hφ (col x') x (hA hx)
      obtain ⟨q1, q2⟩ := hy4 _ p1 (by rwa [hm']) (by rwa [hm'])
      have hxS' : x' ∈ S' m := (mem_filter.1 hx').1
      refine ⟨insert (col x) C, (card_insert_le _ _).trans (by omega), _,
        hS'.update_swap hxS' hy2 hy3, fun j hj => ?_, fun w hw => ?_, ?_, m, by simp, ?_, ?_⟩
      · rw [update_of_ne (fun hjm => hj (by simp [hjm])), hj' j hj]
      · have hcase : w = y ∨ w ∈ used S' := by
          rcases used_update hw with hw | ⟨j, -, hw⟩
          · rcases mem_insert.1 hw with rfl | hw
            · exact Or.inl rfl
            · exact Or.inr (HalfwayRota.mem_used.2 ⟨m, mem_of_mem_erase hw⟩)
          · exact Or.inr (HalfwayRota.mem_used.2 ⟨j, hw⟩)
        rcases hcase with rfl | hw
        · right
          simp [H.col _ w hy1]
        · exact (hu' w hw).imp id fun h => mem_insert_of_mem h
      · rw [H.col _ _ p1, mem_insert, not_or]
        exact ⟨hc x' hxS', hdC⟩
      · simpa using q1
      · simpa using q2
  choose! D hD1 hD2 using key
  let g : (Σ _ : α, Fin n) → α := fun p => φ p.2 p.1
  calc #A * (n - Fintype.card ι - k) = ∑ _x ∈ A, (n - Fintype.card ι - k) := by simp
    _ ≤ ∑ x ∈ A, #(D x) := sum_le_sum hD1
    _ = #(A.sigma D) := (card_sigma _ _).symm
    _ ≤ #(freedSet M B col S (insert m I) (k + 1) ∪ (insert m I).biUnion S) := by
        refine card_le_card_of_injOn g (fun p hp => ?_) (fun p hp q hq hpq => ?_)
        · obtain ⟨hp1, hp2⟩ := mem_sigma.1 (mem_coe.1 hp)
          obtain ⟨C, hC, hf⟩ := hD2 _ hp1 _ hp2
          by_cases hb : g p ∈ (insert m I).biUnion S
          · exact mem_coe.2 (mem_union_right _ hb)
          · exact mem_coe.2 (mem_union_left _ (mem_filter.2 ⟨hf.mem_used, hb, C, hC, hf⟩))
        · obtain ⟨hp1, hp2⟩ := mem_sigma.1 (mem_coe.1 hp)
          obtain ⟨hq1, hq2⟩ := mem_sigma.1 (mem_coe.1 hq)
          obtain ⟨x, d⟩ := p
          obtain ⟨x', d'⟩ := q
          simp only [g] at hpq hp1 hq1
          have e1 := H.col _ _ (hφ d x (hA hp1)).1
          have e2 := H.col _ _ (hφ d' x' (hA hq1)).1
          have hdd : d = d' := by rw [← e1, hpq, e2]
          subst hdd
          have := hφi d (hA hp1) (hA hq1) hpq
          subst this
          rfl
    _ ≤ _ := by
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        exact card_biUnion_le_card_mul _ _ _ fun i _ => (h.valid.ris i).card_le

lemma Valid.card_used_le (h : Valid M B col S) : #(used S) ≤ Fintype.card ι * n := by
  simpa [used] using card_biUnion_le_card_mul univ S n fun i _ => (h.ris i).card_le

/-- The freed elements cannot keep growing, so no member contains many addable elements. -/
lemma Best.few_addable (h : Best M B col S) (H : Setup M B col) {g t : ℕ}
    (hn : 2 * Fintype.card ι + 2 * g ≤ n) (hft : Fintype.card ι ≤ t * g) (hg : 2 ≤ g)
    {i m : ι} (him : i ≠ m) {c : Fin n} (hc : ∀ x ∈ S i, col x ≠ c) :
    #(addSet M B col S i c ∩ S m) < 8 + 16 * t * (1 + t) := by
  set f := Fintype.card ι with hf
  have hf0 : 0 < f := Fintype.card_pos_iff.2 ⟨i⟩
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · omega
    · exact h0
  by_contra! hbig
  have claim : ∀ k, 2 ≤ k → k ≤ g →
      ∃ I : Finset ι, #I = k ∧ 2 * t * (k + 2 * t) * n ≤ #(freedSet M B col S I k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have hm : m ∉ ({i} : Finset ι) := by simpa using him.symm
      have hst := h.step H hm (A := addSet M B col S i c ∩ S m) inter_subset_right (k := 1)
        fun x hx => ⟨{c}, by simp, h.freed_of_addSet H hc (mem_inter.1 hx).1⟩
      have hcard : #(insert m ({i} : Finset ι)) = 2 := by
        rw [card_insert_of_notMem hm, card_singleton]
      rw [hcard, ← hf] at hst
      refine ⟨_, hcard, ?_⟩
      have h4 : n ≤ 4 * (n - f - 1) := by omega
      have h5 := Nat.mul_le_mul hbig h4
      have h6 : #(addSet M B col S i c ∩ S m) * (4 * (n - f - 1)) =
        4 * (#(addSet M B col S i c ∩ S m) * (n - f - 1)) := by ring
      rw [h6] at h5
      nlinarith
    | succ k hk ih =>
      intro hkg
      obtain ⟨I, hI, hQ⟩ := ih (by omega)
      set Q := freedSet M B col S I k with hQdef
      have hQpos : 0 < #Q := lt_of_lt_of_le (by
        have : 0 < n := by omega
        positivity) hQ
      have hQsub : ∀ z ∈ Q, ∃ j ∈ univ \ I, z ∈ S j := by
        intro z hz
        obtain ⟨hz1, hz2, -⟩ := mem_filter.1 hz
        obtain ⟨j, hj⟩ := HalfwayRota.mem_used.1 hz1
        exact ⟨j, by simpa using fun hjI => hz2 (mem_biUnion.2 ⟨j, hjI, hj⟩), hj⟩
      obtain ⟨z₀, hz₀⟩ := card_pos.1 hQpos
      obtain ⟨j₀, hj₀, -⟩ := hQsub z₀ hz₀
      obtain ⟨m', hm', hmax⟩ := exists_max_image (univ \ I) (fun j => #(Q ∩ S j)) ⟨j₀, hj₀⟩
      have hm'I : m' ∉ I := (mem_sdiff.1 hm').2
      have hQle : #Q ≤ f * #(Q ∩ S m') := by
        calc #Q ≤ #((univ \ I).biUnion fun j => Q ∩ S j) := card_le_card fun z hz => by
              obtain ⟨j, hj, hzj⟩ := hQsub z hz
              exact mem_biUnion.2 ⟨j, hj, mem_inter.2 ⟨hz, hzj⟩⟩
          _ ≤ #(univ \ I) * #(Q ∩ S m') := card_biUnion_le_card_mul _ _ _ hmax
          _ ≤ f * #(Q ∩ S m') := Nat.mul_le_mul_right _ (card_le_univ _)
      have hst := h.step H hm'I (A := Q ∩ S m') inter_subset_right (k := k)
        fun x hx => (mem_filter.1 (mem_inter.1 hx).1).2.2
      have hcard : #(insert m' I) = k + 1 := by rw [card_insert_of_notMem hm'I, hI]
      rw [hcard, ← hf] at hst
      refine ⟨_, hcard, ?_⟩
      set a := #(Q ∩ S m') with ha
      set q := #(freedSet M B col S (insert m' I) (k + 1)) with hq
      have e1 : a * (f + g) ≤ q + (k + 1) * n :=
        (Nat.mul_le_mul_left _ (by omega)).trans hst
      have e2 : 2 * t * (k + 2 * t) * n ≤ f * a := hQ.trans hQle
      have e3 : 2 * (k + 2 * t) * n ≤ a * g := by
        refine Nat.le_of_mul_le_mul_left (c := t) ?_ ht0
        calc t * (2 * (k + 2 * t) * n) = 2 * t * (k + 2 * t) * n := by ring
          _ ≤ f * a := e2
          _ ≤ t * g * a := Nat.mul_le_mul_right _ hft
          _ = t * (a * g) := by ring
      have e4 : n ≤ t * n := Nat.le_mul_of_pos_left _ ht0
      nlinarith
  obtain ⟨I, -, hQ⟩ := claim g hg le_rfl
  have h1 : #(freedSet M B col S I g) ≤ f * n :=
    (card_le_card (filter_subset _ _)).trans h.valid.card_used_le
  have h2 : f * n ≤ t * g * n := Nat.mul_le_mul_right _ hft
  have h3 : 0 < f * n := Nat.mul_pos hf0 (by omega)
  nlinarith [Nat.zero_le (t * t * n)]

lemma exists_missing {T : Finset α} (hT : #T < n) : ∃ c : Fin n, ∀ x ∈ T, col x ≠ c := by
  have h1 : #(T.image col) < #(univ : Finset (Fin n)) := by
    simpa using card_image_le.trans_lt hT
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card h1
  exact ⟨c, fun x hx he => hc (mem_image.2 ⟨x, hx, he⟩)⟩

/-- Swaps make the missing colours distinct without changing the sizes. -/
lemma Best.distinct_missing (h : Best M B col S) (H : Setup M B col)
    (hn : 2 * Fintype.card ι ≤ n) (hι : 0 < Fintype.card ι) :
    ∃ S' : ι → Finset α, Best M B col S' ∧ (∀ i, #(S' i) = #(S i)) ∧
      ∃ b : ι → Fin n, Injective b ∧ ∀ i, #(S' i) < n → ∀ x ∈ S' i, col x ≠ b i := by
  have hn0 : 0 < n := by omega
  have key : ∀ J : Finset ι, ∃ S' : ι → Finset α, Best M B col S' ∧ (∀ i, #(S' i) = #(S i)) ∧
      ∃ b : ι → Fin n, Set.InjOn b J ∧ ∀ i ∈ J, #(S' i) < n → ∀ x ∈ S' i, col x ≠ b i := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨S, h, fun _ => rfl, fun _ => ⟨0, hn0⟩, by simp, by simp⟩
    | insert i J hi ih =>
      obtain ⟨S', hS', hsz, b, hb, hbm⟩ := ih
      have hJ : #J < Fintype.card ι := by
        have := card_le_univ (insert i J)
        rw [card_insert_of_notMem hi] at this
        omega
      have hinj : ∀ d, d ∉ J.image b → Set.InjOn (update b i d) (insert i J : Finset ι) := by
        intro d hd x hx y hy hxy
        have hne : ∀ w ∈ J, w ≠ i := fun w hw hwi => hi (hwi ▸ hw)
        rcases mem_insert.1 (mem_coe.1 hx) with h1 | h1 <;>
          rcases mem_insert.1 (mem_coe.1 hy) with h2 | h2
        · rw [h1, h2]
        · rw [h1, update_self, update_of_ne (hne y h2)] at hxy
          exact absurd (mem_image.2 ⟨y, h2, hxy.symm⟩) hd
        · rw [h2, update_self, update_of_ne (hne x h1)] at hxy
          exact absurd (mem_image.2 ⟨x, h1, hxy⟩) hd
        · rw [update_of_ne (hne x h1), update_of_ne (hne y h2)] at hxy
          exact hb h1 h2 hxy
      by_cases hfull : #(S' i) < n
      · obtain ⟨c, hc⟩ := exists_missing (col := col) hfull
        have h1 := hS'.card_swapSet H hc
        have h2 : #((swapSet M B S' i c).image col) = #(swapSet M B S' i c) :=
          card_image_of_injOn ((hS'.valid.ris i).inj.mono (by exact_mod_cast filter_subset _ _))
        obtain ⟨d, hd, hdJ⟩ := exists_mem_notMem_of_card_lt_card
          (s := J.image b) (t := (swapSet M B S' i c).image col) (by
            have := card_image_le (s := J) (f := b)
            omega)
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
        obtain ⟨y, hy1, hy2, hy3, -⟩ := hS'.swap H hc hx
        have hxS : x ∈ S' i := (mem_filter.1 hx).1
        have hcard : #(insert y ((S' i).erase x)) = #(S' i) := by
          rw [card_insert_of_notMem fun hy => hy2 (HalfwayRota.mem_used.2 ⟨i, mem_of_mem_erase hy⟩),
            card_erase_add_one hxS]
        refine ⟨_, hS'.update_swap hxS hy2 hy3, fun j => ?_, _, hinj _ hdJ, fun j hj hjn w hw => ?_⟩
        · by_cases hji : j = i
          · subst hji
            rw [update_self, hcard, hsz]
          · rw [update_of_ne hji, hsz]
        · by_cases hji : j = i
          · subst hji
            rw [update_self] at hw ⊢
            rcases mem_insert.1 hw with rfl | hw
            · rw [H.col c w hy1]
              exact (hc x hxS).symm
            · exact fun he => ne_of_mem_erase hw
                ((hS'.valid.ris j).inj (mem_of_mem_erase hw) hxS he)
          · rw [update_of_ne hji] at hw hjn ⊢
            exact hbm j ((mem_insert.1 hj).resolve_left hji) hjn w hw
      · obtain ⟨d, -, hdJ⟩ := exists_mem_notMem_of_card_lt_card
          (s := J.image b) (t := (univ : Finset (Fin n))) (by
            have := card_image_le (s := J) (f := b)
            rw [card_univ, Fintype.card_fin]
            omega)
        refine ⟨S', hS', hsz, _, hinj d hdJ, fun j hj hjn w hw => ?_⟩
        have hji : j ≠ i := by
          rintro rfl
          exact hfull hjn
        rw [update_of_ne hji]
        exact hbm j ((mem_insert.1 hj).resolve_left hji) hjn w hw
  obtain ⟨S', h1, h2, b, h3, h4⟩ := key univ
  exact ⟨S', h1, h2, b, fun x y hxy => h3 (by simp) (by simp) hxy, fun i => h4 i (mem_univ i)⟩

/-- The potential: members that miss many colours weigh much more. -/
def pot (W n : ℕ) (S : ι → Finset α) : ℕ := ∑ i, W ^ (n - #(S i))

lemma pot_ineq (W e μ : ℕ) (hW : e + 3 ≤ W) :
    W ^ μ + (e + 2) * W ^ (e + 1) < W ^ (μ + (e + 2)) + (e + 2) * W ^ e := by
  have hW0 : 0 < W := by omega
  have h1 : 0 < W ^ μ := pow_pos hW0 _
  have h2 : 0 < W ^ (e + 1) := pow_pos hW0 _
  have h3 : 0 < W ^ e := pow_pos hW0 _
  have h4 : W ^ (μ + (e + 2)) = W ^ μ * W ^ (e + 1) * W := by ring
  rw [h4]
  have h5 : W ^ μ * W ^ (e + 1) * (e + 3) ≤ W ^ μ * W ^ (e + 1) * W := Nat.mul_le_mul_left _ hW
  have h6 : W ^ (e + 1) ≤ W ^ μ * W ^ (e + 1) := Nat.le_mul_of_pos_left _ h1
  have h7 : W ^ μ ≤ W ^ μ * W ^ (e + 1) := Nat.le_mul_of_pos_right _ h2
  have h8 : 0 < (e + 2) * W ^ e := by positivity
  nlinarith [Nat.mul_le_mul_left (e + 2) h6]

/-- Moving `e + 2` elements from `S m` to members missing `e + 1` colours raises the potential. -/
lemma Best.star (h : Best M B col S) (H : Setup M B col) {b : ι → Fin n} (hb : Injective b)
    (hbm : ∀ i, #(S i) < n → ∀ x ∈ S i, col x ≠ b i) {m : ι} {L : Finset ι} (hm : m ∉ L)
    {e : ℕ} (hL : ∀ l ∈ L, #(S l) + (e + 1) = n) (hcard : #L = e + 2)
    (hadd : ∀ l ∈ L, e + 2 ≤ #(addSet M B col S l (b l) ∩ S m)) {W : ℕ} (hW : e + 3 ≤ W) :
    ∃ S' : ι → Finset α, Best M B col S' ∧ pot W n S < pot W n S' := by
  obtain ⟨z, hzi, hz⟩ := distinct_reps L (card_pos.1 (by omega)) (fun l => addSet M B col S l (b l) ∩ S m)
    (fun l hl => hcard.le.trans (hadd l hl))
  have hspec : ∀ l ∈ L, ∃ x ∈ S l, ∃ y ∈ B (b l), y ∉ used S ∧
      z l ∉ insert y ((S l).erase x) ∧ RIS M B col (insert (z l) (insert y ((S l).erase x))) := by
    intro l hl
    obtain ⟨x, hx, y, hy1, hy2, -, -, hy4, hy5⟩ := h.addSet_spec H
      (hbm l (by have := hL l hl; omega)) (mem_inter.1 (hz l hl)).1
    exact ⟨x, hx, y, hy1, hy2, hy4, hy5⟩
  obtain ⟨l₀, -⟩ := card_pos.1 (show 0 < #L by omega)
  have : Nonempty α := ⟨z l₀⟩
  choose! x hx y hyB hyu hzn hR using hspec
  have hzm : ∀ l ∈ L, z l ∈ S m := fun l hl => (mem_inter.1 (hz l hl)).2
  let S' : ι → Finset α := fun j => if j = m then S m \ L.image z else
    if j ∈ L then insert (z j) (insert (y j) ((S j).erase (x j))) else S j
  have em : S' m = S m \ L.image z := by simp [S']
  have eL : ∀ l ∈ L, S' l = insert (z l) (insert (y l) ((S l).erase (x l))) := by
    intro l hl
    have : l ≠ m := fun h => hm (h ▸ hl)
    simp [S', this, hl]
  have eo : ∀ j, j ≠ m → j ∉ L → S' j = S j := by
    intro j h1 h2
    simp [S', h1, h2]
  have hcls : ∀ j w, w ∈ S' j →
      (w ∈ S j ∧ w ∉ L.image z) ∨ (j ∈ L ∧ w = z j) ∨ (j ∈ L ∧ w = y j) := by
    intro j w hw
    have hout : j ≠ m → w ∈ S j → w ∉ L.image z := by
      intro hjm hwj hwz
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hwz
      exact disjoint_left.1 (h.valid.disj j m hjm) hwj (hzm l hl)
    by_cases hjm : j = m
    · subst hjm
      rw [em] at hw
      exact Or.inl (mem_sdiff.1 hw)
    by_cases hjL : j ∈ L
    · rw [eL j hjL] at hw
      rcases mem_insert.1 hw with rfl | hw
      · exact Or.inr (Or.inl ⟨hjL, rfl⟩)
      rcases mem_insert.1 hw with rfl | hw
      · exact Or.inr (Or.inr ⟨hjL, rfl⟩)
      · exact Or.inl ⟨mem_of_mem_erase hw, hout hjm (mem_of_mem_erase hw)⟩
    · rw [eo j hjm hjL] at hw
      exact Or.inl ⟨hw, hout hjm hw⟩
  have hv : Valid M B col S' := by
    refine ⟨fun j => ?_, fun i j hij => disjoint_left.2 fun w hwi hwj => ?_⟩
    · by_cases hjm : j = m
      · subst hjm
        rw [em]
        exact (h.valid.ris _).subset sdiff_subset
      by_cases hjL : j ∈ L
      · rw [eL j hjL]
        exact hR j hjL
      · rw [eo j hjm hjL]
        exact h.valid.ris j
    · rcases hcls i w hwi with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases hcls j w hwj with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact disjoint_left.1 (h.valid.disj i j hij) a1 b1
      · exact a2 (mem_image.2 ⟨j, b1, b2.symm⟩)
      · exact hyu j b1 (HalfwayRota.mem_used.2 ⟨i, b2 ▸ a1⟩)
      · exact b2 (mem_image.2 ⟨i, a1, a2.symm⟩)
      · exact hij (hzi a1 b1 (a2.symm.trans b2))
      · exact hyu j b1 (HalfwayRota.mem_used.2 ⟨m, b2 ▸ a2 ▸ hzm i a1⟩)
      · exact hyu i a1 (HalfwayRota.mem_used.2 ⟨j, a2 ▸ b1⟩)
      · exact hyu i a1 (HalfwayRota.mem_used.2 ⟨m, a2 ▸ b2 ▸ hzm j b1⟩)
      · exact hij (hb (by rw [← H.col _ _ (hyB i a1), ← H.col _ _ (hyB j b1), ← a2, ← b2]))
  have cm : #(S' m) + (e + 2) = #(S m) := by
    have h1 : #(L.image z) = e + 2 := by rw [card_image_of_injOn hzi, hcard]
    have h2 : #(S m \ L.image z) + #(L.image z) = #(S m) := card_sdiff_add_card_eq_card (by
      intro w hw
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hw
      exact hzm l hl)
    rw [em]
    omega
  have cL : ∀ l ∈ L, #(S' l) = #(S l) + 1 := by
    intro l hl
    rw [eL l hl, card_insert_of_notMem (hzn l hl), card_insert_of_notMem fun hy =>
      hyu l hl (HalfwayRota.mem_used.2 ⟨l, mem_of_mem_erase hy⟩), card_erase_add_one (hx l hl)]
  have split : ∀ g : ι → ℕ, ∑ i, g i = g m + ∑ l ∈ L, g l + ∑ j ∈ univ \ insert m L, g j := by
    intro g
    rw [← sum_insert hm, add_comm, sum_sdiff (subset_univ _)]
  have rest : ∀ j ∈ univ \ insert m L, S' j = S j := by
    intro j hj
    have := (mem_sdiff.1 hj).2
    rw [mem_insert, not_or] at this
    exact eo j this.1 this.2
  have hvol : vol S' = vol S := by
    have r0 : ∑ j ∈ univ \ insert m L, #(S' j) = ∑ j ∈ univ \ insert m L, #(S j) :=
      sum_congr rfl fun j hj => by rw [rest j hj]
    have r1 : ∑ l ∈ L, #(S' l) = ∑ l ∈ L, #(S l) + (e + 2) := by
      rw [sum_congr rfl cL, sum_add_distrib, sum_const, hcard, smul_eq_mul, mul_one]
    unfold vol
    rw [split, split fun i => #(S i), r0, r1]
    omega
  refine ⟨S', h.of_vol hv hvol, ?_⟩
  unfold pot
  have r1 : ∑ j ∈ univ \ insert m L, W ^ (n - #(S' j)) = ∑ j ∈ univ \ insert m L, W ^ (n - #(S j)) :=
    sum_congr rfl fun j hj => by rw [rest j hj]
  have r2 : ∑ l ∈ L, W ^ (n - #(S' l)) = (e + 2) * W ^ e := by
    rw [sum_congr rfl fun l hl => by
      rw [cL l hl, show n - (#(S l) + 1) = e by have := hL l hl; omega], sum_const, hcard,
      smul_eq_mul]
  have r3 : ∑ l ∈ L, W ^ (n - #(S l)) = (e + 2) * W ^ (e + 1) := by
    rw [sum_congr rfl fun l hl => by
      rw [show n - #(S l) = e + 1 by have := hL l hl; omega], sum_const, hcard, smul_eq_mul]
  have r4 : n - #(S' m) = n - #(S m) + (e + 2) := by
    have := (h.valid.ris m).card_le
    omega
  rw [split, split fun i => W ^ (n - #(S' i)), r1, r2, r3, r4]
  have := pot_ineq W e (n - #(S m)) hW
  omega

lemma card_le_sum_inter {A : Finset α} (hA : A ⊆ used S) : #A ≤ ∑ m, #(A ∩ S m) := by
  refine (card_le_card fun z hz => ?_).trans card_biUnion_le
  obtain ⟨j, hj⟩ := mem_used.1 (hA hz)
  exact mem_biUnion.2 ⟨j, mem_univ _, mem_inter.2 ⟨hz, hj⟩⟩

/-- The finite statement: all but `g` of the `#ι` members can be made transversal bases. -/
theorem exists_many_full (ι : Type*) [Fintype ι] (H : Setup M B col) {g t : ℕ}
    (hn : 2 * Fintype.card ι + 2 * g ≤ n) (hft : Fintype.card ι ≤ t * g) (hg : 2 ≤ g)
    (hlarge : t * (8 + 16 * t * (1 + t)) ^ 3 < 2 * g) :
    ∃ S : ι → Finset α, Valid M B col S ∧ #{i | #(S i) < n} < g := by
  set D := 8 + 16 * t * (1 + t) with hD
  set f := Fintype.card ι with hf
  by_contra! hcon
  have hempty : Valid M B col (fun _ : ι => (∅ : Finset α)) :=
    ⟨fun _ => ⟨by simp, by simp, by simp⟩, by simp⟩
  have hf0 : 0 < f := by
    rw [hf, Fintype.card_pos_iff]
    have := hcon _ hempty
    obtain ⟨i, -⟩ := card_pos.1 (show 0 < #{i : ι | #(∅ : Finset α) < n} by omega)
    exact ⟨i⟩
  obtain ⟨S₀, hS₀, hmax₀⟩ := exists_max (fun S : ι → Finset α => Valid M B col S) vol (f * n)
    ⟨_, hempty⟩ fun S hS => by
      unfold vol
      refine (sum_le_sum fun i _ => (hS.ris i).card_le).trans ?_
      simp [hf]
  set W := D + 2 with hW
  obtain ⟨S₁, hS₁, hmax₁⟩ := exists_max (fun S : ι → Finset α => Best M B col S) (pot W n)
    (f * W ^ n) ⟨S₀, hS₀, hmax₀⟩ fun S _ => by
      unfold pot
      refine (sum_le_sum fun i _ => Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)).trans ?_
      simp [hf]
  obtain ⟨S, hS, hsz, b, hb, hbm⟩ := hS₁.distinct_missing H (by omega) hf0
  have hpot : pot W n S = pot W n S₁ := by
    unfold pot
    simp only [hsz]
  have hmax : ∀ S' : ι → Finset α, Best M B col S' → pot W n S' ≤ pot W n S :=
    fun S' hS' => hpot ▸ hmax₁ S' hS'
  let A : ι → Finset α := fun i => addSet M B col S i (b i)
  have hAused : ∀ i, #(S i) < n → A i ⊆ used S := fun i hi z hz =>
    (hS.freed_of_addSet H (hbm i hi) hz).mem_used
  have hself : ∀ i, #(A i ∩ S i) = 0 := by
    intro i
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_left]
    exact fun z hz => (mem_filter.1 hz).2.1
  have hlt : ∀ i m, #(S i) < n → #(A i ∩ S m) < D := by
    intro i m hi
    by_cases him : i = m
    · subst him
      rw [hself]
      omega
    · exact hS.few_addable H hn hft hg him (hbm i hi)
  have hAcard : ∀ i, #(S i) < n → (n - f) * (n - #(S i)) ≤ ∑ m, #(A i ∩ S m) := fun i hi =>
    (hS.card_addSet H (hbm i hi)).trans (card_le_sum_inter (hAused i hi))
  have hmiss : ∀ i, #(S i) < n → n - #(S i) < D := by
    intro i hi
    by_contra! hDi
    have h1 := hAcard i hi
    have h2 : ∑ m, #(A i ∩ S m) ≤ ∑ _m : ι, (D - 1) :=
      sum_le_sum fun m _ => Nat.le_sub_one_of_lt (hlt i m hi)
    rw [sum_const, card_univ, ← hf, smul_eq_mul] at h2
    have h3 : f * D ≤ (n - f) * (n - #(S i)) := Nat.mul_le_mul (by omega) hDi
    have h4 : f * (D - 1) < f * D := Nat.mul_lt_mul_of_pos_left (by omega) hf0
    omega
  let NF : Finset ι := {i | #(S i) < n}
  have hNF : g ≤ #NF := hcon S hS.valid
  let F : ℕ → Finset ι := fun E => {i ∈ NF | n - #(S i) = E}
  have hfib : #NF = ∑ E ∈ range D, #(F E) :=
    card_eq_sum_card_fiberwise fun i hi => by
      simpa using hmiss i (mem_filter.1 hi).2
  obtain ⟨E, hED, hEg⟩ : ∃ E ∈ range D, g ≤ D * #(F E) := by
    by_contra! hno
    have h1 : ∑ E ∈ range D, D * #(F E) < ∑ _E ∈ range D, g :=
      sum_lt_sum_of_nonempty ⟨0, by simp [hD]⟩ hno
    rw [← mul_sum, ← hfib, sum_const, card_range, smul_eq_mul] at h1
    have := Nat.mul_le_mul_left D hNF
    omega
  rw [mem_range] at hED
  have hFE : ∀ i ∈ F E, #(S i) < n ∧ n - #(S i) = E := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    exact ⟨(mem_filter.1 h1).2, h2⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (show 0 < #(F E) by
    rcases Nat.eq_zero_or_pos #(F E) with h0 | h0
    · rw [h0] at hEg
      omega
    · exact h0)
  have hE1 : 1 ≤ E := by
    have := hFE i₀ hi₀
    omega
  let R : ι → ι → Prop := fun i m => E + 1 ≤ #(A i ∩ S m)
  have hdeg : ∀ i ∈ F E, 2 * g ≤ #{m | R i m} * D := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := hFE i hi
    have h1 := hAcard i hi1
    rw [hi2] at h1
    have h2 : ∑ m, #(A i ∩ S m) ≤ ∑ m, (E + if R i m then D else 0) := by
      refine sum_le_sum fun m _ => ?_
      by_cases hR : R i m
      · rw [ite_eq_left hR]
        exact (hlt i m hi1).le.trans (Nat.le_add_left _ _)
      · rw [ite_eq_right hR]
        have : ¬ E + 1 ≤ #(A i ∩ S m) := hR
        omega
    rw [sum_add_distrib, sum_const, card_univ, ← hf, smul_eq_mul, ← sum_filter, sum_const,
      smul_eq_mul] at h2
    have h3 : (f + 2 * g) * E ≤ (n - f) * E := Nat.mul_le_mul_right _ (by omega)
    have h4 : 2 * g ≤ 2 * g * E := Nat.le_mul_of_pos_right _ hE1
    nlinarith
  have hdc : ∑ i ∈ F E, #{m | R i m} = ∑ m, #{i ∈ F E | R i m} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  obtain ⟨m, hm⟩ : ∃ m, E + 1 ≤ #{i ∈ F E | R i m} := by
    by_contra! hno
    have h1 : ∑ m, #{i ∈ F E | R i m} ≤ ∑ _m : ι, D :=
      sum_le_sum fun m _ => by have := hno m; omega
    rw [sum_const, card_univ, ← hf, smul_eq_mul, ← hdc] at h1
    have h2 : ∑ _i ∈ F E, 2 * g ≤ ∑ i ∈ F E, #{m | R i m} * D := sum_le_sum hdeg
    rw [sum_const, smul_eq_mul, ← sum_mul] at h2
    have h3 : 2 * g * g ≤ t * D ^ 3 * g := by
      calc 2 * g * g ≤ 2 * g * (D * #(F E)) := Nat.mul_le_mul_left _ hEg
        _ = D * (#(F E) * (2 * g)) := by ring
        _ ≤ D * ((∑ i ∈ F E, #{m | R i m}) * D) := Nat.mul_le_mul_left _ h2
        _ ≤ D * (f * D * D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
        _ ≤ D * (t * g * D * D) := Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hft))
        _ = t * D ^ 3 * g := by ring
    have h4 := Nat.le_of_mul_le_mul_right h3 (by omega)
    omega
  obtain ⟨L, hLsub, hLcard⟩ := exists_subset_card_eq hm
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
  have hmL : m ∉ L := by
    intro hmL
    have : e + 1 + 1 ≤ #(A m ∩ S m) := (mem_filter.1 (hLsub hmL)).2
    rw [hself] at this
    omega
  obtain ⟨S', hS', hlt'⟩ := hS.star H hb hbm hmL (e := e) (W := W)
    (fun l hl => by
      have := hFE l (mem_filter.1 (hLsub hl)).1
      omega) hLcard
    (fun l hl => (mem_filter.1 (hLsub hl)).2) (by omega)
  exact absurd (hmax S' hS') (by omega)

/-- **Halfway to Rota's basis conjecture** (Bucić, Kwan, Pokrovskiy and Sudakov). -/
theorem halfway (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {α : Type} (M : Matroid α), M.eRank = n →
      ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) → Pairwise (Disjoint on B) →
        ∃ k : ℕ, (1 / 2 - ε) * n ≤ k ∧ ∃ C : Fin k → Set α, (∀ i, M.IsBase (C i)) ∧
          Pairwise (Disjoint on C) ∧ ∀ i j, (C i ∩ B j).ncard = 1 := by
  set δ : ℝ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨t, ht⟩ := exists_nat_ge (4 / δ)
  obtain ⟨N, hN⟩ := exists_nat_ge ((8 + 4 * ((t * (8 + 16 * t * (1 + t)) ^ 3 : ℕ) : ℝ) + 16) / δ)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn α M hrank B hB hdisj
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hfin : ∀ c, (B c).Finite := fun c => by
    rw [← Set.encard_ne_top_iff, (hB c).encard_eq_eRank, hrank]
    exact ENat.natCast_ne_top n
  let B' : Fin n → Finset α := fun c => (hfin c).toFinset
  have hB' : ∀ c x, x ∈ B' c ↔ x ∈ B c := fun c x => (hfin c).mem_toFinset
  let col : α → Fin n := fun x => if h : ∃ c, x ∈ B c then h.choose else ⟨0, hn1⟩
  have H : Setup M B' col := by
    refine ⟨fun c => by simpa [B'] using hB c, fun c => ?_, fun c x hx => ?_⟩
    · have h1 := (hB c).encard_eq_eRank
      rw [hrank, (hfin c).encard_eq_coe_toFinset_card] at h1
      exact_mod_cast h1
    · have hx' := (hB' c x).1 hx
      have hex : ∃ c, x ∈ B c := ⟨c, hx'⟩
      simp only [col, dite_eq_left hex]
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) hex.choose_spec hx'
  set P := t * (8 + 16 * t * (1 + t)) ^ 3 with hP
  set g := ⌊δ * n / 4⌋₊ with hg
  set f := n / 2 - g with hf
  have hnR : (8 + 4 * (P : ℝ) + 16) ≤ δ * n := by
    have h1 : (8 + 4 * (P : ℝ) + 16) / δ ≤ n := hN.trans (by exact_mod_cast hnN)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hg1 : (g : ℝ) ≤ δ * n / 4 := Nat.floor_le (by positivity)
  have hg2 : δ * n / 4 < g + 1 := Nat.lt_floor_add_one _
  have hgn : 8 * g ≤ n := by
    have : (8 : ℝ) * g ≤ n := by nlinarith
    exact_mod_cast this
  have hgP : P + 2 ≤ g := by
    have : ((P + 1 : ℕ) : ℝ) < g := by
      push_cast
      linarith
    have := Nat.cast_lt.1 this
    omega
  have hft : f ≤ t * g := by
    have h1 : 4 ≤ t * δ := by rwa [div_le_iff₀ hδ0] at ht
    have h2 : (n : ℝ) ≤ 2 * (t * g) := by
      have h3 : δ * n / 8 ≤ g := by
        have : (0 : ℝ) ≤ P := Nat.cast_nonneg P
        linarith
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith [mul_le_mul_of_nonneg_left h3 ht0, mul_le_mul_of_nonneg_right h1 hn0]
    have h4 : n ≤ 2 * (t * g) := by exact_mod_cast h2
    omega
  obtain ⟨S, hS, hfew⟩ := exists_many_full (Fin f) H (g := g) (t := t)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hft) (by omega) (by omega)
  let Φ : Finset (Fin f) := {i | ¬ #(S i) < n}
  have hΦ : f < #Φ + g := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin f))) (fun i => #(S i) < n)
    rw [card_univ, Fintype.card_fin] at this
    simp only [Φ]
    omega
  have hfull : ∀ i ∈ Φ, #(S i) = n := fun i hi =>
    le_antisymm (hS.ris i).card_le (not_lt.1 (mem_filter.1 hi).2)
  let o := Φ.orderEmbOfFin rfl
  have ho : ∀ j, o j ∈ Φ := fun j => Φ.orderEmbOfFin_mem rfl j
  refine ⟨#Φ, ?_, fun j => (S (o j) : Set α), fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · have h1 : n ≤ 2 * #Φ + 4 * g := by omega
    have h2 : (n : ℝ) ≤ 2 * #Φ + 4 * g := by exact_mod_cast h1
    have h3 : δ * n ≤ ε * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
    linarith
  · refine (hS.ris (o j)).indep.isBase_of_eRk_ge (finite_toSet _) ?_
    rw [(hS.ris (o j)).indep.eRk_eq_encard, hrank, Set.encard_coe_eq_coe_finsetCard,
      hfull _ (ho j)]
  · have := hS.disj (o i) (o j) fun h => hij (o.injective h)
    simpa [onFun] using this
  · have himg : (S (o i)).image col = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_image_of_injOn (hS.ris (o i)).inj, hfull _ (ho i), Fintype.card_fin]
    obtain ⟨x, hx, hxj⟩ := mem_image.1 (himg ▸ mem_univ j)
    rw [Set.ncard_eq_one]
    refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hx, ?_⟩, fun w hw => ?_⟩⟩
    · have := (hS.ris (o i)).mem x hx
      rw [hxj] at this
      exact (hB' j x).1 this
    · refine (hS.ris (o i)).inj hw.1 hx ?_
      rw [hxj, H.col j w ((hB' j w).2 hw.2)]

end

end HalfwayRota

namespace RotaBasisConjecture

open Function

/--
For every $\varepsilon > 0$ and every large enough $n$, a matroid of rank $n$ with $n$ disjoint
bases $B_1, \dots, B_n$ has at least $(1/2 - \varepsilon) n$ pairwise disjoint bases that each
meet every $B_j$ in exactly one element [BKPS20]. See also [McG24, Section 1].
-/
theorem rota_basis_conjecture.variants.halfway (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {α : Type} (M : Matroid α), M.eRank = n →
      ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) → Pairwise (Disjoint on B) →
        ∃ k : ℕ, (1 / 2 - ε) * n ≤ k ∧ ∃ C : Fin k → Set α, (∀ i, M.IsBase (C i)) ∧
          Pairwise (Disjoint on C) ∧ ∀ i j, (C i ∩ B j).ncard = 1 := by
  exact HalfwayRota.halfway ε hε

end RotaBasisConjecture

end
