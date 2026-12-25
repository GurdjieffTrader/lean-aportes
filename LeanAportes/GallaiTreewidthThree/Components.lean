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

public import LeanAportes.GallaiTreewidthThree.Pyber

@[expose] public section

/-! # Components of a set of edges

`cc F v` is the set of edges of `F` whose ends are reachable from `v`. Removing a component does not change the
others, and its vertices are disjoint from those of the rest. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The component of `v` in `F`. -/
noncomputable def cc (F : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) := by
  classical exact F.filter fun e => ∀ w ∈ e, (gr F).Reachable v w

lemma mem_cc {F : Finset (Sym2 V)} {v : V} {e : Sym2 V} :
    e ∈ cc F v ↔ e ∈ F ∧ ∀ w ∈ e, (gr F).Reachable v w := by
  unfold cc; exact Finset.mem_filter

lemma comp_subset (F : Finset (Sym2 V)) (v : V) : cc F v ⊆ F := fun _ he => (mem_cc.mp he).1

lemma reach_of_edge {F : Finset (Sym2 V)} {a b : V} (h : s(a, b) ∈ F) : (gr F).Reachable a b := by
  by_cases hab : a = b
  · rw [hab]
  · exact (gr_adj.mpr ⟨h, hab⟩).reachable

lemma edge_mem_comp {F : Finset (Sym2 V)} {v w : V} {e : Sym2 V} (he : e ∈ F) (hw : w ∈ e)
    (hr : (gr F).Reachable v w) : e ∈ cc F v := by
  refine mem_cc.mpr ⟨he, fun t ht => ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rcases Sym2.mem_iff.mp ht with rfl | rfl
    · exact hr
    · exact hr.trans (reach_of_edge he)
    · exact hr.trans (reach_of_edge (by rwa [Sym2.eq_swap] at he))
    · exact hr

lemma self_mem_vs_comp {F : Finset (Sym2 V)} {v : V} (hv : v ∈ vs F) : v ∈ vs (cc F v) := by
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv
  exact mem_vs.mpr ⟨e, edge_mem_comp he hve SimpleGraph.Reachable.rfl, hve⟩

lemma not_reach_of_mem_vs_sdiff {F : Finset (Sym2 V)} {v w : V} (hw : w ∈ vs (F \ cc F v)) :
    ¬ (gr F).Reachable v w := by
  intro hr
  obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
  exact (Finset.mem_sdiff.mp he).2 (edge_mem_comp (Finset.mem_sdiff.mp he).1 hwe hr)

lemma vs_comp_disjoint (F : Finset (Sym2 V)) (v : V) :
    Disjoint (vs (cc F v)) (vs (F \ cc F v)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨e, he, hwe⟩ := mem_vs.mp hw1
  exact not_reach_of_mem_vs_sdiff hw2 ((mem_cc.mp he).2 w hwe)

lemma comp_union_sdiff (F : Finset (Sym2 V)) (v : V) : cc F v ∪ (F \ cc F v) = F :=
  Finset.union_sdiff_of_subset (comp_subset F v)

lemma vs_split (F : Finset (Sym2 V)) (v : V) :
    (vs F).card = (vs (cc F v)).card + (vs (F \ cc F v)).card := by
  conv_lhs => rw [← comp_union_sdiff F v]
  rw [vs_union, Finset.card_union_of_disjoint (vs_comp_disjoint F v)]

/-- Whatever is reachable from `w`, outside the component of `v`, is reachable without the edges of that
component. -/
lemma reach_restrict {F : Finset (Sym2 V)} {v w : V} (hvw : ¬ (gr F).Reachable v w) {t : V}
    (ht : (gr F).Reachable w t) : (gr (F \ cc F v)).Reachable w t := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at ht
  induction ht with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail s t hws hst ih =>
    obtain ⟨hF, hne⟩ := gr_adj.mp hst
    have hnc : s(s, t) ∉ cc F v := by
      intro hc
      have hvs := (mem_cc.mp hc).2 s (Sym2.mem_mk_left _ _)
      exact hvw (hvs.trans ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hws).symm)
    exact ih.trans (gr_adj.mpr ⟨Finset.mem_sdiff.mpr ⟨hF, hnc⟩, hne⟩).reachable

/-- Removing the component of `v` does not change the component of a vertex of the rest. -/
lemma comp_sdiff {F : Finset (Sym2 V)} {v w : V} (hw : w ∈ vs (F \ cc F v)) :
    cc (F \ cc F v) w = cc F w := by
  have hvw := not_reach_of_mem_vs_sdiff hw
  ext e
  constructor
  · intro he
    obtain ⟨he1, he2⟩ := mem_cc.mp he
    exact mem_cc.mpr ⟨(Finset.mem_sdiff.mp he1).1, fun t ht =>
      (he2 t ht).mono (gr_mono Finset.sdiff_subset)⟩
  · intro he
    obtain ⟨he1, he2⟩ := mem_cc.mp he
    have hnc : e ∉ cc F v := by
      intro hc
      induction e using Sym2.ind with
      | h a b =>
        exact hvw (((mem_cc.mp hc).2 a (Sym2.mem_mk_left _ _)).trans (he2 a (Sym2.mem_mk_left _ _)).symm)
    exact mem_cc.mpr ⟨Finset.mem_sdiff.mpr ⟨he1, hnc⟩, fun t ht => reach_restrict hvw (he2 t ht)⟩

lemma comp_nonempty {F : Finset (Sym2 V)} {v : V} (hv : v ∈ vs F) : (cc F v).Nonempty := by
  obtain ⟨e, he, -⟩ := mem_vs.mp (self_mem_vs_comp hv)
  exact ⟨e, he⟩

end LeanAportes.GallaiTwoDegenerate
