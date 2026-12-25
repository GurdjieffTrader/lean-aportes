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

public import LeanAportes.GallaiTreewidthThree.CycleLists

@[expose] public section

/-! # Lemma 2.3: a path plus a cycle touching it decompose into two paths

With at most one chord of the cycle in the path (part (i)), and for cycles of length 3 or 4 with no condition on
the chords (the case used by Corollary 2.4). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma Two.congr {F F' : Finset (Sym2 V)} {P : List V} {e : Sym2 V} (h : Two F P e) (hF : F = F') :
    Two F' P e := hF ▸ h

lemma pedges_sub_of_suffix {l P : List V} (h : l <:+ P) {e : Sym2 V} (he : e ∈ pedges l) :
    e ∈ pedges P := by
  obtain ⟨T, rfl⟩ := h
  rcases l with _ | ⟨a, l⟩
  · simp at he
  · rw [pedges_append_single]; exact List.mem_append_right _ he

/-- The core of Lemma 2.3: either one of the two orientations gives two paths, or both fail, and then the two
neighbours of the first contact vertex are preceded in `P` by vertices of the cycle. -/
theorem lemma23_core {P c : List V} (hP : P.Nodup) (hc : c.Nodup) (hc3 : 3 ≤ c.length)
    (hE : (pedges P ++ cyc c).Nodup) (hmeet : ∃ v ∈ P, v ∈ c) :
    (∃ e ∈ cyc c, Two (pedges P ++ cyc c).toFinset P e) ∨
    ∃ (z₀ y₁ yₗ w w' : V) (B Mid L L' B₂ B₂' : List V), c.Perm (z₀ :: y₁ :: Mid ++ [yₗ]) ∧
      (cyc c).Perm (cyc (z₀ :: y₁ :: Mid ++ [yₗ])) ∧
      (z₀ :: B) <:+ P ∧ z₀ :: B = L ++ w :: yₗ :: B₂ ∧ z₀ :: B = L' ++ w' :: y₁ :: B₂' ∧
      w ∈ c ∧ w' ∈ c := by
  obtain ⟨A, z₀, B, rfl, hz, hA⟩ := wfirst_split (S := fun v => v ∈ c) hmeet
  obtain ⟨R, hcyc, hperm⟩ := exists_rotate hz
  have hRlen : 2 ≤ R.length := by have := hperm.length_eq; simp at this; omega
  obtain ⟨y₁, R', rfl⟩ := List.exists_cons_of_ne_nil (show R ≠ [] by rintro rfl; simp at hRlen)
  have hR' : R' ≠ [] := by rintro rfl; simp at hRlen
  obtain ⟨Mid, yₗ, hMid⟩ : ∃ Mid yₗ, R' = Mid ++ [yₗ] := by
    rcases R'.eq_nil_or_concat with h | ⟨L, b, h⟩
    · exact absurd h hR'
    · exact ⟨L, b, by simpa using h⟩
  subst hMid
  have hmem : ∀ v, v ∈ c ↔ v ∈ z₀ :: y₁ :: Mid ++ [yₗ] := fun v => hperm.mem_iff
  have hQnd : (z₀ :: y₁ :: Mid ++ [yₗ]).Nodup := hperm.nodup_iff.mp hc
  -- First orientation: `Q = z₀ :: (y₁ :: Mid) ++ [yₗ]`, closing edge `s(yₗ, z₀)`.
  have hF1 : (pedges (A ++ z₀ :: B) ++ s(yₗ, z₀) :: pedges (z₀ :: (y₁ :: Mid) ++ [yₗ])).Perm
      (pedges (A ++ z₀ :: B) ++ cyc c) := by
    refine List.Perm.append_left _ (List.Perm.trans ?_ hcyc.symm)
    rw [show z₀ :: y₁ :: (Mid ++ [yₗ]) = z₀ :: (y₁ :: Mid) ++ [yₗ] by simp, cyc_snoc]
    exact (List.perm_append_singleton _ _).symm
  have hA1 : ∀ v ∈ A, v ∉ z₀ :: (y₁ :: Mid) ++ [yₗ] := fun v hv h =>
    hA v hv ((hmem v).mpr (by simpa using h))
  have o1 := orient (M := y₁ :: Mid) (y := yₗ) hP (by simpa using hQnd) hA1 (hF1.nodup_iff.mpr hE)
  -- Second orientation: `Q = z₀ :: (yₗ :: Mid.reverse) ++ [y₁]`.
  have hF2 : (pedges (A ++ z₀ :: B) ++ s(y₁, z₀) :: pedges (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])).Perm
      (pedges (A ++ z₀ :: B) ++ cyc c) := by
    refine List.Perm.append_left _ (List.Perm.trans ?_ hcyc.symm)
    have h3 : (s(y₁, z₀) :: pedges (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])).Perm
        (cyc (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])) := by
      rw [cyc_snoc]; exact (List.perm_append_singleton _ _).symm
    have h4 : (cyc (z₀ :: (yₗ :: Mid.reverse) ++ [y₁])).Perm (cyc (z₀ :: y₁ :: (Mid ++ [yₗ]))) := by
      have h2 := cyc_reverse z₀ (y₁ :: (Mid ++ [yₗ]))
      rwa [show z₀ :: (y₁ :: (Mid ++ [yₗ])).reverse = z₀ :: (yₗ :: Mid.reverse) ++ [y₁] by simp] at h2
    exact h3.trans h4
  have hp2 : (z₀ :: (yₗ :: Mid.reverse) ++ [y₁]).Perm (z₀ :: y₁ :: Mid ++ [yₗ]) :=
    List.perm_iff_count.mpr fun x => by
      simp only [List.cons_append, List.count_cons, List.count_append, List.count_reverse, List.count_nil]
      omega
  have hQ2 : (z₀ :: (yₗ :: Mid.reverse) ++ [y₁]).Nodup := hp2.nodup_iff.mpr hQnd
  have hA2 : ∀ v ∈ A, v ∉ z₀ :: (yₗ :: Mid.reverse) ++ [y₁] := fun v hv h =>
    hA v hv ((hmem v).mpr (hp2.mem_iff.mp h))
  have o2 := orient (M := yₗ :: Mid.reverse) (y := y₁) hP hQ2 hA2 (hF2.nodup_iff.mpr hE)
  rcases o1 with h1 | ⟨L, w, B₂, hL, hw⟩
  · left
    refine ⟨s(yₗ, z₀), ?_, h1.congr (by rw [List.toFinset_eq_of_perm _ _ hF1])⟩
    rw [hcyc.mem_iff, show z₀ :: y₁ :: (Mid ++ [yₗ]) = z₀ :: (y₁ :: Mid) ++ [yₗ] by simp, cyc_snoc]
    simp
  rcases o2 with h2 | ⟨L', w', B₂', hL', hw'⟩
  · left
    refine ⟨s(y₁, z₀), ?_, h2.congr (by rw [List.toFinset_eq_of_perm _ _ hF2])⟩
    rw [hcyc.mem_iff, cyc_cons]; simp
  right
  exact ⟨z₀, y₁, yₗ, w, w', B, Mid, L, L', B₂, B₂', by simpa using hperm, by simpa using hcyc,
    List.suffix_append _ _, hL, hL',
    (hmem w).mpr (by simpa using hw), (hmem w').mpr (hp2.mem_iff.mp hw')⟩

lemma mem_pedges_mid (L : List V) (a b : V) (R : List V) : s(a, b) ∈ pedges (L ++ a :: b :: R) := by
  rw [pedges_append_cons]; simp

lemma ne_of_mid {l L R : List V} {a b : V} (hl : l.Nodup) (h : l = L ++ a :: b :: R) : a ≠ b := by
  subst h; intro hab; subst hab
  have := (List.nodup_append.mp hl).2.1
  simp at this

/-- Lemma 2.3 (i): with at most one chord of the cycle in the path. -/
theorem lemma23_i {P c : List V} (hP : P.Nodup) (hc : c.Nodup) (hc3 : 3 ≤ c.length)
    (hE : (pedges P ++ cyc c).Nodup) (hmeet : ∃ v ∈ P, v ∈ c)
    (hch : ∀ a b a' b', s(a, b) ∈ pedges P → a ∈ c → b ∈ c → s(a', b') ∈ pedges P → a' ∈ c → b' ∈ c →
      s(a, b) = s(a', b')) :
    ∃ e ∈ cyc c, Two (pedges P ++ cyc c).toFinset P e := by
  rcases lemma23_core hP hc hc3 hE hmeet with h | ⟨z₀, y₁, yₗ, w, w', B, Mid, L, L', B₂, B₂', hperm, -,
    hsuf, hL, hL', hw, hw'⟩
  · exact h
  exfalso
  have hnd : (z₀ :: B).Nodup := hP.sublist hsuf.sublist
  have hQ : (z₀ :: y₁ :: Mid ++ [yₗ]).Nodup := hperm.nodup_iff.mp hc
  have hy₁ : y₁ ∈ c := hperm.mem_iff.mpr (by simp)
  have hyₗ : yₗ ∈ c := hperm.mem_iff.mpr (by simp)
  have hne : y₁ ≠ yₗ := by
    intro h; subst h
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, List.mem_singleton] at hQ
    tauto
  have e1 : s(w, yₗ) ∈ pedges P := pedges_sub_of_suffix hsuf (by rw [hL]; exact mem_pedges_mid _ _ _ _)
  have e2 : s(w', y₁) ∈ pedges P := pedges_sub_of_suffix hsuf (by rw [hL']; exact mem_pedges_mid _ _ _ _)
  rcases Sym2.eq_iff.mp (hch _ _ _ _ e1 hw hyₗ e2 hw' hy₁) with ⟨-, h⟩ | ⟨rfl, rfl⟩
  · exact hne h.symm
  · exact not_both_orders hnd hL hL'

/-- Lemma 2.3 for cycles of length 3 or 4: there is no need to count chords. -/
theorem lemma23_short {P c : List V} (hP : P.Nodup) (hc : c.Nodup) (hc3 : 3 ≤ c.length)
    (hc4 : c.length ≤ 4) (hE : (pedges P ++ cyc c).Nodup) (hmeet : ∃ v ∈ P, v ∈ c) :
    ∃ e ∈ cyc c, Two (pedges P ++ cyc c).toFinset P e := by
  rcases lemma23_core hP hc hc3 hE hmeet with h | ⟨z₀, y₁, yₗ, w, w', B, Mid, L, L', B₂, B₂', hperm, hcyc,
    hsuf, hL, hL', hw, hw'⟩
  · exact h
  exfalso
  have hnd : (z₀ :: B).Nodup := hP.sublist hsuf.sublist
  have hout : ∀ e ∈ pedges P, e ∉ cyc (z₀ :: y₁ :: Mid ++ [yₗ]) := fun e he hc' =>
    (List.nodup_append.mp hE).2.2 e he e (hcyc.mem_iff.mpr hc') rfl
  have e1 : s(w, yₗ) ∈ pedges P := pedges_sub_of_suffix hsuf (by rw [hL]; exact mem_pedges_mid _ _ _ _)
  have e2 : s(w', y₁) ∈ pedges P := pedges_sub_of_suffix hsuf (by rw [hL']; exact mem_pedges_mid _ _ _ _)
  have hwy := ne_of_mid hnd hL
  have hwy' := ne_of_mid hnd hL'
  have hw2 := hperm.mem_iff.mp hw
  have hw2' := hperm.mem_iff.mp hw'
  have hlen := hperm.length_eq
  simp only [List.length_cons, List.length_append, List.length_singleton] at hlen
  rcases Mid with _ | ⟨m, _ | ⟨m', Mid⟩⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hw2
    rcases hw2 with rfl | rfl | rfl
    · exact hout _ e1 (by simp [cyc_cons, Sym2.eq_swap])
    · exact hout _ e1 (by simp [cyc_cons])
    · exact hwy rfl
  · simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at hw2 hw2'
    rcases hw2 with rfl | rfl | rfl | rfl
    · exact hout _ e1 (by simp [cyc_cons, Sym2.eq_swap])
    · rcases hw2' with rfl | rfl | rfl | rfl
      · exact hout _ e2 (by simp [cyc_cons])
      · exact hwy' rfl
      · exact hout _ e2 (by simp [cyc_cons, Sym2.eq_swap])
      · exact not_both_orders hnd hL hL'
    · exact hout _ e1 (by simp [cyc_cons])
    · exact hwy rfl
  · simp at hlen; omega

end LeanAportes.GallaiTwoDegenerate
