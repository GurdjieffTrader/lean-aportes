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

public import LeanAportes.GallaiMaxDegreeSix.ClaimThree

@[expose] public section

/-! # Closing with two lifted vertices, and the exceptional configuration closed off -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma reach_closedP {F : Finset (Sym2 V)} {X : V → Prop} (hX : ∀ x y, X x → s(x, y) ∈ F → X y) {a b : V}
    (h : (gr F).Reachable a b) (ha : X a) : X b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | @tail s t _ hst ih => exact hX s t ih (gr_adj.mp hst).1

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- If the path has exactly the five vertices of the exceptional configuration and every edge on them belongs to
the cycle or the path, the graph is `K5 − e`. -/
theorem no_exc_closed (h : MinCE6 F) {T c : List V} (hTn : T.Nodup) (hx : Exc T c) (hT5 : T.length = 5)
    (hTF : ∀ f ∈ pedges T, f ∈ F) (hcF : ∀ f ∈ cyc c, f ∈ F)
    (hcl : ∀ t ∈ T, ∀ f ∈ F, t ∈ f → f ∈ cyc c ∨ f ∈ pedges T) : False := by
  obtain ⟨-, A, B, p1, p2, p3, p4, p5, hTe, hcp⟩ := hx
  have hAB : A = [] ∧ B = [] := by
    have := congrArg List.length hTe; simp at this
    constructor <;> apply List.eq_nil_of_length_eq_zero <;> omega
  obtain ⟨rfl, rfl⟩ := hAB
  simp only [List.nil_append] at hTe
  subst hTe
  have hnd := hTn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, -⟩ := hnd
  have hC : ∀ e, e ∈ cyc c ↔ e ∈ [s(p1, p4), s(p4, p2), s(p2, p5), s(p5, p3), s(p3, p1)] := fun e =>
    hcp.mem_iff
  have hP : ∀ e, e ∈ pedges [p1, p2, p3, p4, p5] ↔ e ∈ [s(p1, p2), s(p2, p3), s(p3, p4), s(p4, p5)] :=
    fun e => Iff.rfl
  set X : V → Prop := fun t => t ∈ [p1, p2, p3, p4, p5] with hXdef
  have vX : ∀ f, (f ∈ cyc c ∨ f ∈ pedges [p1, p2, p3, p4, p5]) → ∀ y ∈ f, X y := by
    intro f hf y hy
    rcases hf with hf | hf
    · rw [hC] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [hXdef]
    · rw [hP] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [hXdef]
  have hXcl : ∀ x y, X x → s(x, y) ∈ F → X y := fun x y hx hxy =>
    vX _ (hcl x hx _ hxy (Sym2.mem_mk_left _ _)) y (Sym2.mem_mk_right _ _)
  have hp1F : p1 ∈ vs F := mem_vs.mpr ⟨_, hTF s(p1, p2) (by simp [pedges]), Sym2.mem_mk_left _ _⟩
  have hall : ∀ f ∈ F, f ∈ cyc c ∨ f ∈ pedges [p1, p2, p3, p4, p5] := by
    intro f hf
    obtain ⟨y, hy⟩ : ∃ y, y ∈ f := ⟨f.out.1, Sym2.out_fst_mem f⟩
    have hyX : X y := reach_closedP hXcl (h.conn p1 hp1F y (mem_vs.mpr ⟨f, hf, hy⟩)) (by simp [hXdef])
    exact hcl y hyX f hf hy
  apply h.nk
  refine Or.inr (Or.inl ⟨p1, p5, p2, p3, p4, ⟨h15, h12, h13, h14, Ne.symm h25, Ne.symm h35, Ne.symm h45, h23,
    h24, h34⟩, ?_⟩)
  ext e
  constructor
  · intro he
    rcases hall e he with h' | h'
    · rw [hC] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl <;> simp [k5m, Sym2.eq_swap]
    · rw [hP] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl <;> simp [k5m, Sym2.eq_swap]
  · intro he
    simp only [k5m, Finset.mem_insert, Finset.mem_singleton] at he
    have c1 : ∀ a b, s(a, b) ∈ [s(p1, p4), s(p4, p2), s(p2, p5), s(p5, p3), s(p3, p1)] → s(a, b) ∈ F :=
      fun a b hm => hcF _ ((hC _).mpr hm)
    have c2 : ∀ a b, s(a, b) ∈ [s(p1, p2), s(p2, p3), s(p3, p4), s(p4, p5)] → s(a, b) ∈ F :=
      fun a b hm => hTF _ ((hP _).mpr hm)
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c2 _ _ (by simp)
    · exact c1 _ _ (by rw [Sym2.eq_swap]; simp)
    · exact c1 _ _ (by simp)
    · exact c1 _ _ (by rw [Sym2.eq_swap]; simp)
    · exact c1 _ _ (by simp)
    · exact c2 _ _ (by rw [Sym2.eq_swap]; simp)
    · exact c2 _ _ (by simp)
    · exact c1 _ _ (by rw [Sym2.eq_swap]; simp)
    · exact c2 _ _ (by simp)

end MinCE6

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

/-- Lemma 2.6 with an element `T` and the two ends `u`, `v` lifted: `u` between `x1` and `y1`, `v` between `x2` and
`y2`. -/
theorem lift2 (c : Cfg F u v P Su Tv) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F)
    {x1 y1 x2 y2 : V} (hx1u : x1 ≠ u) (hy1u : y1 ≠ u) (hx1v : x1 ≠ v) (hy1v : y1 ≠ v) (hx2u : x2 ≠ u)
    (hy2u : y2 ≠ u) (hx2v : x2 ≠ v) (hy2v : y2 ≠ v)
    (h1a : s(x1, u) ∈ F) (h1b : s(u, y1) ∈ F) (h2a : s(x2, v) ∈ F) (h2b : s(v, y2) ∈ F)
    (h1aT : s(x1, u) ∉ Ed k T) (h1bT : s(u, y1) ∉ Ed k T) (h2aT : s(x2, v) ∉ Ed k T) (h2bT : s(v, y2) ∉ Ed k T)
    (hxy1 : x1 ≠ y1) (hxy2 : x2 ≠ y2) (h1F : s(x1, y1) ∈ F → s(x1, y1) ∈ Ed k T)
    (h2F : s(x2, y2) ∈ F → s(x2, y2) ∈ Ed k T) (huT : u ∈ T) (hvT : v ∈ T) (hne : s(x1, y1) ≠ s(x2, y2))
    (hEu : ∀ f ∈ F, u ∈ f → f ∈ Ed k T ∨ f = s(x1, u) ∨ f = s(u, y1))
    (hEv : ∀ f ∈ F, v ∈ f → f ∈ Ed k T ∨ f = s(x2, v) ∨ f = s(v, y2))
    (hd1 : s(x1, y1) ∈ F ∨ deg (F \ (Ed k T).toFinset) x1 < 6 ∨ deg (F \ (Ed k T).toFinset) y1 < 6)
    (hd2 : s(x2, y2) ∈ F ∨ deg (F \ (Ed k T).toFinset) x2 < 6 ∨ deg (F \ (Ed k T).toFinset) y2 < 6)
    (hnexc : k = false → ∀ c : List V, c.length = 5 → (∀ f ∈ cyc c, f ∈ F ∧ f ∉ Ed k T) →
      u ∈ c → v ∈ c → (∀ t ∈ c, t ≠ u → t ≠ v → ∀ f ∈ F, t ∈ f → f ∈ cyc c ∨ f ∈ Ed k T) →
      ¬ Exc T c) : False := by
  set E := (Ed k T).toFinset with hEdef
  have mE : ∀ f, f ∈ E ↔ f ∈ Ed k T := fun f => List.mem_toFinset
  have h1aE : s(x1, u) ∉ E := fun h => h1aT ((mE _).mp h)
  have h1bE : s(u, y1) ∉ E := fun h => h1bT ((mE _).mp h)
  have h1R : s(x1, y1) ∈ F → s(x1, y1) ∈ E := fun h => (mE _).mpr (h1F h)
  set G' := liftE F E x1 u y1 with hG'
  have h2a' : s(x2, v) ∈ G' := mem_liftE.mpr (Or.inr ⟨ne_of_right (Ne.symm c.huv) hy1v.symm,
    ne_of_right hx1v.symm (Ne.symm c.huv), h2a, fun h => h2aT ((mE _).mp h)⟩)
  have h2b' : s(v, y2) ∈ G' := mem_liftE.mpr (Or.inr ⟨ne_of_left (Ne.symm c.huv) hy1v.symm,
    ne_of_left hx1v.symm (Ne.symm c.huv), h2b, fun h => h2bT ((mE _).mp h)⟩)
  have h2R : s(x2, y2) ∈ G' → s(x2, y2) ∈ (∅ : Finset (Sym2 V)) := fun h => by
    rcases mem_liftE.mp h with h' | ⟨-, -, h', hE'⟩
    exacts [absurd h'.symm hne, absurd ((mE _).mpr (h2F h')) hE']
  have e0 : (∅ : Finset (Sym2 V)) = ∅ := rfl
  have hdeg : ∀ t, t ≠ u → t ≠ v → deg (liftE G' ∅ x2 v y2) t = deg (F \ E) t := fun t htu htv => by
    rw [deg_liftE_of_ne h2a' h2b' (Finset.notMem_empty _) (Finset.notMem_empty _) hxy2 h2R htv,
      Finset.sdiff_empty, deg_liftE_of_ne h1a h1b h1aE h1bE hxy1 h1R htu]
  have nov : ∀ t, t ≠ x1 → t ≠ y1 → t ≠ x2 → t ≠ y2 → (∀ f ∈ F, t ∈ f → f ∈ Ed k T ∨ f = s(x1, u) ∨
      f = s(u, y1) ∨ f = s(x2, v) ∨ f = s(v, y2)) → t ∉ vs (liftE G' ∅ x2 v y2) := by
    intro t t1 t2 t3 t4 htE h
    obtain ⟨f, hf, htf⟩ := mem_vs.mp h
    rcases mem_liftE.mp hf with rfl | ⟨h1, h2, hf', -⟩
    · rcases Sym2.mem_iff.mp htf with e | e; exacts [t3 e, t4 e]
    · rcases mem_liftE.mp hf' with rfl | ⟨h3, h4, hF, hE'⟩
      · rcases Sym2.mem_iff.mp htf with e | e; exacts [t1 e, t2 e]
      · rcases htE f hF htf with h | h | h | h | h
        exacts [hE' ((mE _).mpr h), h4 h, h3 h, h2 h, h1 h]
  have hw1 := nov u hx1u.symm hy1u.symm hx2u.symm hy2u.symm (fun f hf hu' => by
    rcases hEu f hf hu' with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))])
  have hw2 := nov v hx1v.symm hy1v.symm hx2v.symm hy2v.symm (fun f hf hv' => by
    rcases hEv f hf hv' with h | h | h
    exacts [Or.inl h, Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))])
  refine c.h.close2 hT hTF h1a h1b h1aT h1bT hxy1 h1F huT h2a h2b h2aT h2bT hxy2 h2F hvT c.huv hx1v.symm
    hy1v.symm hx2u.symm hy2u.symm hne hw1 hw2 ?_ ?_ hnexc
  · refine ok6_of c.h.ok (loopless_liftE (loopless_liftE c.h.ok.1 hxy1) hxy2)
      (fun t => (deg_liftE_le h2a' h2b' (Finset.notMem_empty _) (Finset.notMem_empty _) hxy2 h2R t).trans
        (deg_liftE_le h1a h1b h1aE h1bE hxy1 h1R t)) fun a b hab habF => ?_
    have pick : ∀ {x y : V}, x ≠ u → x ≠ v → y ≠ u → y ≠ v → s(a, b) = s(x, y) →
        (s(x, y) ∈ F ∨ deg (F \ E) x < 6 ∨ deg (F \ E) y < 6) →
        deg (liftE G' ∅ x2 v y2) a < 6 ∨ deg (liftE G' ∅ x2 v y2) b < 6 := by
      intro x y hxu hxv hyu hyv e hd
      rcases hd with hd | hd | hd
      · exact absurd (e ▸ hd) habF
      · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [hdeg _ hxu hxv]; exact hd
        · right; rw [hdeg _ hxu hxv]; exact hd
      · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [hdeg _ hyu hyv]; exact hd
        · left; rw [hdeg _ hyu hyv]; exact hd
    rcases mem_liftE.mp hab with e | ⟨-, -, hab', -⟩
    · exact pick hx2u hx2v hy2u hy2v e hd2
    · rcases mem_liftE.mp hab' with e | ⟨-, -, hF, -⟩
      · exact pick hx1u hx1v hy1u hy1v e hd1
      · exact absurd hF habF
  · exact vs_sdiff_two_of c.huv c.u_vs c.v_vs ((vs_liftE_sub h2a' h2b').trans (vs_liftE_sub h1a h1b)) hw1 hw2

end Cfg

end LeanAportes.GallaiTwoDegenerate
