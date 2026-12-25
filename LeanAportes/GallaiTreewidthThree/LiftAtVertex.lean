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

public import LeanAportes.GallaiTreewidthThree.ClaimFiveA

@[expose] public section

/-! # Lifting at a vertex and reaching without it

`lift_term` is Lemma 2.10 when the lifting `xuy` is made at a vertex `u` whose edges are all in the path or lifted,
and another vertex `q` has all its edges in the path. `reach_minus`: if the three neighbours of a vertex `u` of
degree 3 have degree at least 2, removing `u` does not disconnect (otherwise an edge of `u` would be a useful cut
edge, contradicting Claim 2). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- From the walk from `a` to `v` one reaches, without passing through `v`, a neighbour of `v`. -/
lemma reach_to_nbr {R : Finset (Sym2 V)} {a v : V} (hr : (gr R).Reachable a v) (hav : a ≠ v) :
    ∃ w, s(w, v) ∈ R ∧ (gr (R.filter (v ∉ ·))).Reachable a w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  obtain ⟨l, hnd, hch, hlast⟩ := exists_nodup_chain hr
  have hl : l ≠ [] := by rintro rfl; simp at hlast; exact hav hlast
  have hlv : l.getLast hl = v := by rw [← hlast, List.getLast_cons hl]
  obtain ⟨M, hM⟩ : ∃ M, l = M ++ [v] := ⟨l.dropLast, by rw [← hlv, List.dropLast_append_getLast hl]⟩
  subst hM
  have hvM : v ∉ a :: M := by
    rw [← List.cons_append, List.nodup_append] at hnd
    exact fun h' => hnd.2.2 v h' v (by simp) rfl
  have hchM : List.IsChain (gr R).Adj (a :: M) := hch.infix ⟨[], [v], by simp⟩
  have hndM : (a :: M).Nodup := hnd.sublist (by rw [← List.cons_append]; exact List.sublist_append_left _ _)
  obtain ⟨M', w, hw⟩ : ∃ M' w, a :: M = M' ++ [w] :=
    ⟨(a :: M).dropLast, (a :: M).getLast (List.cons_ne_nil _ _), (List.dropLast_append_getLast _).symm⟩
  have hwv : (gr R).Adj w v := by
    have hinf : [w, v] <:+: a :: (M ++ [v]) := ⟨M', [], by rw [← List.cons_append, hw]; simp⟩
    simpa using hch.infix hinf
  have hRe : ∀ e ∈ pedges (a :: M), e ∈ R.filter (v ∉ ·) :=
    fun e he => Finset.mem_filter.mpr ⟨pedges_sub_of_chain hchM e he, fun h' => hvM (mem_of_mem_pedges he h')⟩
  have hreach := chain_reach (chain_of_pedges hndM hRe)
  have hlw : (a :: M).getLast (List.cons_ne_nil _ _) = w := by simp [hw]
  rw [hlw] at hreach
  exact ⟨w, (gr_adj.mp hwv).1, hreach⟩

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Lemma 2.10 with the lifting at `u`: all the edges of `u` are in `P` or are `xu`, `uy`; all those of `q` are
in `P`. -/
theorem lift_term (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {P : List V} (hP : IsP P) (hPF : ∀ e ∈ pedges P, e ∈ F) {x u y q : V} (hxu : s(x, u) ∈ F)
    (huy : s(u, y) ∈ F) (hxuP : s(x, u) ∉ pedges P) (huyP : s(u, y) ∉ pedges P) (hxy : x ≠ y)
    (hcl : s(x, y) ∈ Te) (hxyF : s(x, y) ∈ F → s(x, y) ∈ pedges P) (hmeet : x ∈ P ∨ u ∈ P ∨ y ∈ P)
    (hu_all : ∀ f ∈ F, u ∈ f → f ∈ pedges P ∨ f = s(x, u) ∨ f = s(u, y))
    (hq : q ∈ vs F) (hqu : q ≠ u) (hqx : q ≠ x) (hqy : q ≠ y) (hq_all : ∀ f ∈ F, q ∈ f → f ∈ pedges P) :
    False := by
  have hll := h.loopless
  have hux : u ≠ x := fun h' => hll _ hxu (Sym2.mk_isDiag_iff.mpr h'.symm)
  have huy' : u ≠ y := fun h' => hll _ huy (Sym2.mk_isDiag_iff.mpr h')
  refine h.lift_one hT hP hPF hxu huy hxuP huyP hxy hxyF ?_ hmeet ?_ hq hqu ?_
  · intro f hf
    rcases mem_lift1.mp hf with rfl | ⟨-, -, hfF, -⟩
    · exact hcl
    · exact hFT hfF
  · intro hv
    obtain ⟨f, hf, huf⟩ := mem_vs.mp hv
    rcases mem_lift1.mp hf with rfl | ⟨h1, h2, hfF, hfP⟩
    · rcases Sym2.mem_iff.mp huf with h' | h'
      · exact hux h'
      · exact huy' h'
    · rcases hu_all f hfF huf with h' | h' | h'
      · exact hfP h'
      · exact h2 h'
      · exact h1 h'
  · intro hv
    obtain ⟨f, hf, hqf⟩ := mem_vs.mp hv
    rcases mem_lift1.mp hf with rfl | ⟨-, -, hfF, hfP⟩
    · rcases Sym2.mem_iff.mp hqf with h' | h'
      · exact hqx h'
      · exact hqy h'
    · exact hfP (hq_all f hfF hqf)

/-- If the neighbour `w` of `u` only reaches, without `u`, neighbours of `u` equal to itself, `uw` is a useful cut
edge. -/
lemma alone (h : MinCE F) {u w : V} (hw : w ∈ nb F u) (hdu : 2 ≤ deg F u) (hdw : 2 ≤ deg F w)
    (hiso : ∀ w' ∈ nb F u, w' ≠ w → ¬ (gr (F.filter (u ∉ ·))).Reachable w w') : False := by
  have hll := h.loopless
  have hwu : w ≠ u := fun h' => hll _ (mem_nb.mp hw) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hwuF : s(w, u) ∈ F := by rw [Sym2.eq_swap]; exact mem_nb.mp hw
  apply h.claim2 hwuF ?_ hdw hdu
  have key : ∀ t, (gr (F.erase s(w, u))).Reachable w t → t ≠ u ∧ (gr (F.filter (u ∉ ·))).Reachable w t := by
    intro t ht
    rw [SimpleGraph.reachable_iff_reflTransGen] at ht
    induction ht with
    | refl => exact ⟨hwu, SimpleGraph.Reachable.rfl⟩
    | @tail s t _ hst ih =>
      obtain ⟨hF, hne⟩ := gr_adj.mp hst
      obtain ⟨hsne, hsF⟩ := Finset.mem_erase.mp hF
      obtain ⟨hsu, hrs⟩ := ih
      by_cases htu : t = u
      · subst htu
        have hsN : s ∈ nb F t := by rw [mem_nb, Sym2.eq_swap]; exact hsF
        have hsw : s ≠ w := by rintro rfl; exact hsne rfl
        exact absurd hrs (hiso s hsN hsw)
      · refine ⟨htu, hrs.trans (gr_adj.mpr ⟨Finset.mem_filter.mpr ⟨hsF, ?_⟩, hne⟩).reachable⟩
        intro h'; rcases Sym2.mem_iff.mp h' with h' | h'
        · exact hsu h'.symm
        · exact htu h'.symm
  exact fun hr => (key u hr).1 rfl

/-- Removing a vertex of degree 3 whose neighbours have degree at least 2 does not disconnect. -/
theorem reach_minus (h : MinCE F) {u a b c : V} (hN : ∀ w ∈ nb F u, w = a ∨ w = b ∨ w = c)
    (ha : a ∈ nb F u) (hb : b ∈ nb F u) (hc : c ∈ nb F u) (hdu : 2 ≤ deg F u) (hda : 2 ≤ deg F a)
    (hdb : 2 ≤ deg F b) (hdc : 2 ≤ deg F c) :
    ∀ t ∈ vs F, t ≠ u → (gr (F.filter (u ∉ ·))).Reachable a t := by
  -- each neighbour reaches another neighbour without passing through `u`
  have hpair : ∀ w ∈ nb F u, 2 ≤ deg F w → ∃ w' ∈ nb F u, w' ≠ w ∧ (gr (F.filter (u ∉ ·))).Reachable w w' := by
    intro w hw hdw
    by_contra hno
    push Not at hno
    exact h.alone hw hdu hdw hno
  have hK : (gr (F.filter (u ∉ ·))).Reachable a b ∧ (gr (F.filter (u ∉ ·))).Reachable a c := by
    obtain ⟨w₁, hw₁, hne₁, hr₁⟩ := hpair a ha hda
    obtain ⟨w₂, hw₂, hne₂, hr₂⟩ := hpair b hb hdb
    obtain ⟨w₃, hw₃, hne₃, hr₃⟩ := hpair c hc hdc
    rcases hN w₁ hw₁ with rfl | rfl | rfl
    · exact absurd rfl hne₁
    · refine ⟨hr₁, ?_⟩
      rcases hN w₃ hw₃ with rfl | rfl | rfl
      · exact hr₃.symm
      · exact hr₁.trans hr₃.symm
      · exact absurd rfl hne₃
    · refine ⟨?_, hr₁⟩
      rcases hN w₂ hw₂ with rfl | rfl | rfl
      · exact hr₂.symm
      · exact absurd rfl hne₂
      · exact hr₁.trans hr₂.symm
  intro t ht htu
  have haF : a ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp ha, Sym2.mem_mk_right _ _⟩
  have key : ∀ t, (gr F).Reachable a t → t = u ∨ (gr (F.filter (u ∉ ·))).Reachable a t := by
    intro t ht
    rw [SimpleGraph.reachable_iff_reflTransGen] at ht
    induction ht with
    | refl => exact Or.inr SimpleGraph.Reachable.rfl
    | @tail s t _ hst ih =>
      obtain ⟨hF, hne⟩ := gr_adj.mp hst
      by_cases htu : t = u
      · exact Or.inl htu
      right
      rcases ih with rfl | ih
      · rcases hN t (mem_nb.mpr hF) with rfl | rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact hK.1
        · exact hK.2
      · by_cases hsu : s = u
        · subst hsu
          rcases hN t (mem_nb.mpr hF) with rfl | rfl | rfl
          · exact SimpleGraph.Reachable.rfl
          · exact hK.1
          · exact hK.2
        refine ih.trans (gr_adj.mpr ⟨Finset.mem_filter.mpr ⟨hF, ?_⟩, hne⟩).reachable
        intro h'; rcases Sym2.mem_iff.mp h' with h' | h'
        · exact hsu h'.symm
        · exact htu h'.symm
  rcases key t (h.conn a haF t ht) with h' | h'
  · exact absurd h' htu
  · exact h'

end MinCE

end LeanAportes.GallaiTwoDegenerate
