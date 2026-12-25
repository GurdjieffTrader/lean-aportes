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

public import LeanAportes.GallaiTreewidthThree.LemmaTwoThree

@[expose] public section

/-! # Corollary 2.4: absorbing a cycle of length 3 or 4 costs one path -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma cyc_nodup {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length) : (cyc c).Nodup := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by rintro rfl; simp at h3)
  obtain ⟨M, y, rfl⟩ : ∃ M y, l = M ++ [y] := by
    rcases l.eq_nil_or_concat with h | ⟨L, b, h⟩
    · subst h; simp at h3
    · exact ⟨L, b, by simpa using h⟩
  rw [show a :: (M ++ [y]) = a :: M ++ [y] by simp, cyc_snoc, List.nodup_append]
  refine ⟨pedges_nodup (by simpa using hc), by simp, fun e he f hf hef => ?_⟩
  simp only [List.mem_singleton] at hf
  subst hf; subst hef
  -- `s(y, a)` is not an edge of the path `a :: M ++ [y]`: `a` and `y` would be neighbours only if `M = []`.
  rcases M with _ | ⟨m, M⟩
  · simp at h3
  · have hnd : (a :: m :: M ++ [y]).Nodup := by simpa using hc
    rw [show a :: m :: M ++ [y] = a :: (m :: M ++ [y]) by simp, pedges_cons_of_ne_nil _ (by simp)] at he
    simp only [List.cons_append, List.head_cons, List.mem_cons] at he
    rcases he with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hnd
    · have : a ∈ m :: M ++ [y] := mem_of_mem_pedges h (Sym2.mem_mk_right y a)
      simp only [List.cons_append, List.nodup_cons] at hnd
      exact hnd.1 (by simpa using this)

lemma IsDec.exists_mem {F : Finset (Sym2 V)} {D : List (List V)} [Fintype V] (h : IsDec F D) {v : V}
    (hv : v ∈ vs F) : ∃ p ∈ D, v ∈ p := by
  obtain ⟨e, heF, hve⟩ := mem_vs.mp hv
  obtain ⟨p, hpD, hep⟩ := List.mem_flatMap.mp ((h.2.2 e).mpr heF)
  exact ⟨p, hpD, mem_of_mem_pedges hep hve⟩

/-- Replace a path `p` of a decomposition by the two paths of `Two`, which share out the edges of `p` and the new
edges `N`. -/
lemma Two.replace [Fintype V] {F : Finset (Sym2 V)} {p : List V} {D : List (List V)} {N : List (Sym2 V)} {e : Sym2 V}
    (h : IsDec F (p :: D)) (hT : Two (pedges p ++ N).toFinset p e) (hN : N.Nodup) (hNF : ∀ f ∈ N, f ∉ F) :
    ∃ P₁ P₂, IsDec (F ∪ N.toFinset) (P₁ :: P₂ :: D) ∧ e ∈ pedges P₁ ∧
      ∀ f ∈ pedges P₁, f ∈ pedges p ∨ f = e := by
  obtain ⟨P₁, P₂, hdec, he, hsub⟩ := hT
  have hpF : ∀ f ∈ pedges p, f ∈ F := fun f hf => h.mem (List.mem_cons_self) hf
  have hnd : (pedges p ++ N).Nodup := by
    rw [List.nodup_append]
    refine ⟨pedges_nodup (h.1 p List.mem_cons_self).1, hN, fun a ha b hb hab => ?_⟩
    subst hab; exact hNF a hb (hpF a ha)
  have hperm : (pedges P₁ ++ pedges P₂).Perm (pedges p ++ N) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · simpa using hdec.2.1
    · exact hnd
    · ext f; have := hdec.2.2 f; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
      rw [List.mem_toFinset, this]
  exact ⟨P₁, P₂, h.replace (hdec.1 P₁ (by simp)) (hdec.1 P₂ (by simp)) hperm hN hNF, he, hsub⟩

/-- Corollary 2.4, one step: a cycle of length 3 or 4, edge-disjoint from `F` and touching a vertex of `F`, is
absorbed with one more path. -/
theorem add_short_cycle [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} {c : List V} (h : IsDec F D)
    (hc : c.Nodup) (h3 : 3 ≤ c.length) (h4 : c.length ≤ 4) (hcF : ∀ f ∈ cyc c, f ∉ F)
    (hmeet : ∃ v ∈ c, v ∈ vs F) :
    ∃ D', IsDec (F ∪ (cyc c).toFinset) D' ∧ D'.length = D.length + 1 := by
  obtain ⟨v, hvc, hvF⟩ := hmeet
  obtain ⟨p, hpD, hvp⟩ := h.exists_mem hvF
  have h1 : IsDec F (p :: D.erase p) := h.perm (List.perm_cons_erase hpD)
  have hpF : ∀ f ∈ pedges p, f ∈ F := fun f hf => h1.mem (List.mem_cons_self) hf
  have hN := cyc_nodup hc h3
  have hE : (pedges p ++ cyc c).Nodup := by
    rw [List.nodup_append]
    refine ⟨pedges_nodup (h1.1 p List.mem_cons_self).1, hN, fun a ha b hb hab => ?_⟩
    subst hab; exact hcF a hb (hpF a ha)
  obtain ⟨e, -, hT⟩ := lemma23_short (h1.1 p List.mem_cons_self).1 hc h3 h4 hE ⟨v, hvp, hvc⟩
  obtain ⟨P₁, P₂, hdec, -, -⟩ := Two.replace h1 hT hN hcF
  refine ⟨_, hdec, ?_⟩
  have := List.length_erase_of_mem hpD
  have hpos : 0 < D.length := List.length_pos_of_mem hpD
  simp only [List.length_cons]; omega

end LeanAportes.GallaiTwoDegenerate
