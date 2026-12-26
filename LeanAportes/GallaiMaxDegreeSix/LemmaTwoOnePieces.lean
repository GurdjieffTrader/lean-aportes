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

public import LeanAportes.GallaiTreewidthThree.TheoremThreeTwo

@[expose] public section

/-! # Lemma 2.1 of Chu, Fan and Liu: pieces

A path `P` and a cycle `c` (cyclic list) with no common edges. `Two2 P c`: the edges of both decompose into
two paths. `Exc P c`: the exceptional configuration (a 5-cycle and a path that goes through its five vertices with
four chords). Here go the explicit constructions and the exchange of a stretch of the path for an edge of the
cycle; the proof of the lemma is in `L2.lean`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- Two paths that decompose the edges of a path plus a cycle. -/
def Two2 (P c : List V) : Prop := ∃ P₁ P₂, IsDec (pedges P ++ cyc c).toFinset [P₁, P₂]

/-- The exceptional configuration: `c` is the 5-cycle `p1 p4 p2 p5 p3` and `P` contains the stretch
`p1 p2 p3 p4 p5`. -/
def Exc (P c : List V) : Prop :=
  c.length = 5 ∧ ∃ (A B : List V) (p1 p2 p3 p4 p5 : V), P = A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B ∧
    (cyc c).Perm (cyc [p1, p4, p2, p5, p3])

lemma pedges_cons_join (x : V) (p : List V) (a b : V) (q : List V) :
    pedges (x :: (p ++ a :: b :: q)) = pedges (x :: (p ++ [a])) ++ s(a, b) :: pedges (b :: q) := by
  have := pedges_append_cons (x :: p) a b q
  simpa using this

lemma pedges_cons_join2 (x : V) (p : List V) (a : V) (q : List V) (b : V) (r : List V) :
    pedges (x :: (p ++ a :: (q ++ b :: r))) = pedges (x :: (p ++ [a])) ++ pedges (a :: (q ++ b :: r)) := by
  have := pedges_join (x :: p) (q ++ b :: r) a
  simpa using this

/-- Cut at `a` with an arbitrary tail: used by instantiating `q`, so that `simp` does not loop. -/
lemma pedges_cons_join3 (x : V) (p : List V) (a : V) (q : List V) :
    pedges (x :: (p ++ a :: q)) = pedges (x :: (p ++ [a])) ++ pedges (a :: q) := by
  have := pedges_join (x :: p) q a
  simpa using this

lemma pedges_app_join2 (p : List V) (a : V) (q : List V) (b : V) (r : List V) :
    pedges (p ++ a :: (q ++ b :: r)) = pedges (p ++ [a]) ++ pedges (a :: (q ++ b :: r)) :=
  pedges_join _ _ _

lemma pedges_rev_seg (a b : V) (L : List V) :
    pedges (b :: (L.reverse ++ [a])) = (pedges (a :: (L ++ [b]))).reverse := by
  rw [← pedges_reverse]; simp

lemma pedges_rev_head (a : V) (L : List V) : pedges (a :: L.reverse) = (pedges (L ++ [a])).reverse := by
  rw [← pedges_reverse]; simp

lemma pedges_rev_tail (a : V) (L : List V) : pedges (L.reverse ++ [a]) = (pedges (a :: L)).reverse := by
  rw [← pedges_reverse]; simp

lemma isDec2_of_perm {P₁ P₂ : List V} {L : List (Sym2 V)} (hL : L.Nodup) (h1 : IsP P₁) (h2 : IsP P₂)
    (hperm : (pedges P₁ ++ pedges P₂).Perm L) : IsDec L.toFinset [P₁, P₂] := by
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
  · simpa using hperm.nodup_iff.mpr hL
  · simpa using hperm.mem_iff

lemma nodup_of_count_le {l U : List V} (hU : U.Nodup) (h : ∀ x, l.count x ≤ U.count x) : l.Nodup := by
  obtain ⟨l', hp, hs⟩ := List.subperm_ext_iff.mpr (fun x (_ : x ∈ l) => h x)
  exact hp.nodup_iff.mp (hs.nodup hU)

lemma nodup_app_of {P W : List V} (hP : P.Nodup) (hW : W.Nodup) (hd : ∀ x ∈ W, x ∉ P) : (P ++ W).Nodup :=
  List.nodup_append.mpr ⟨hP, hW, fun a ha b hb hab => by subst hab; exact hd a hb ha⟩

lemma two2_of_perm {P c P' c' : List V} (h : (pedges P ++ cyc c).Perm (pedges P' ++ cyc c'))
    (h2 : Two2 P' c') : Two2 P c := by
  obtain ⟨P₁, P₂, hD⟩ := h2
  exact ⟨P₁, P₂, by rwa [List.toFinset_eq_of_perm _ _ h]⟩

/-- Exchange: if the stretch `x M y` of the path has its interior outside the cycle and `xy` is an edge of the
cycle, the stretch is swapped for the edge and the edge for the stretch; the total set of edges does not change. -/
lemma swap_perm (X M K Y : List V) (x y w : V) :
    (pedges (X ++ x :: (M ++ y :: w :: Y)) ++ cyc (x :: (K ++ [y]))).Perm
      (pedges (X ++ x :: y :: w :: Y) ++ cyc (x :: (K ++ y :: M.reverse))) := by
  rw [List.perm_iff_count]; intro e
  rw [cyc_cons, cyc_cons]
  simp only [List.cons_append, List.append_assoc, List.singleton_append]
  simp only [pedges_append_cons, pedges_app_join2, pedges_cons_join, pedges_cons_join2, pedges_cons_cons,
    pedges_single, List.nil_append, pedges_rev_seg, show s(x, y) = s(y, x) from Sym2.eq_swap,
    List.count_append, List.count_cons, List.count_reverse, List.count_nil]
  omega

/-- Construction when the neighbor `u6` of `u4` in the cycle is not on the path. -/
theorem con_e1 {A L Q Q' B : List V} {u1 u2 u4 u6 : V}
    (hP : (A ++ u1 :: (L ++ u4 :: u2 :: B)).Nodup)
    (hc : (u1 :: (Q ++ u4 :: u6 :: (Q' ++ [u2]))).Nodup)
    (hA : ∀ x ∈ A, x ∉ u1 :: (Q ++ u4 :: u6 :: (Q' ++ [u2])))
    (h6 : u6 ∉ A ++ u1 :: (L ++ u4 :: u2 :: B))
    (hE : (pedges (A ++ u1 :: (L ++ u4 :: u2 :: B)) ++ cyc (u1 :: (Q ++ u4 :: u6 :: (Q' ++ [u2])))).Nodup) :
    Two2 (A ++ u1 :: (L ++ u4 :: u2 :: B)) (u1 :: (Q ++ u4 :: u6 :: (Q' ++ [u2]))) := by
  refine ⟨A ++ u1 :: (Q ++ u4 :: u2 :: (Q'.reverse ++ [u6])), u6 :: u4 :: (L.reverse ++ u1 :: u2 :: B),
    isDec2_of_perm hE ⟨?_, by simp; omega⟩ ⟨?_, by simp⟩ ?_⟩
  · have hpm : (A ++ u1 :: (Q ++ u4 :: u2 :: (Q'.reverse ++ [u6]))).Perm
        (A ++ u1 :: (Q ++ u4 :: u6 :: (Q' ++ [u2]))) := by
      rw [List.perm_iff_count]; intro x
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
    refine hpm.nodup_iff.mpr (List.nodup_append.mpr ⟨(List.nodup_append.mp hP).1, hc, ?_⟩)
    intro a ha b hb hab; subst hab; exact hA a ha hb
  · have hpm : (u6 :: u4 :: (L.reverse ++ u1 :: u2 :: B)).Perm (u6 :: u1 :: (L ++ u4 :: u2 :: B)) := by
      rw [List.perm_iff_count]; intro x
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
    refine hpm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => h6 (List.mem_append_right _ h), ?_⟩)
    exact (List.nodup_append.mp hP).2.1
  · rw [List.perm_iff_count]; intro e
    rw [cyc_cons]
    simp only [List.cons_append, List.append_assoc, List.singleton_append]
    simp only [pedges_append_cons, pedges_app_join2, pedges_cons_join, pedges_cons_join2, pedges_cons_cons,
      pedges_single, List.nil_append, pedges_rev_seg, show s(u6, u4) = s(u4, u6) from Sym2.eq_swap,
      show s(u1, u2) = s(u2, u1) from Sym2.eq_swap, List.count_append, List.count_cons, List.count_reverse,
      List.count_nil]
    omega

/-- Case A: order `u1, u4, u2, u5, u3` on the path, cycle `u1 u3 Q0 u4 u5 z Q'' u2`. -/
theorem con_ea {A M1 M2 M3 Q0 Q'' : List V} {u1 u2 u3 u4 u5 z : V}
    (hP : (A ++ u1 :: (M1 ++ u4 :: u2 :: (M2 ++ u5 :: u3 :: M3))).Nodup)
    (hc : (u1 :: u3 :: (Q0 ++ u4 :: u5 :: z :: (Q'' ++ [u2]))).Nodup)
    (hW : ∀ x ∈ Q0 ++ z :: Q'', x ∉ A ++ u1 :: (M1 ++ u4 :: u2 :: (M2 ++ u5 :: u3 :: M3)))
    (hE : (pedges (A ++ u1 :: (M1 ++ u4 :: u2 :: (M2 ++ u5 :: u3 :: M3))) ++
      cyc (u1 :: u3 :: (Q0 ++ u4 :: u5 :: z :: (Q'' ++ [u2])))).Nodup) :
    Two2 (A ++ u1 :: (M1 ++ u4 :: u2 :: (M2 ++ u5 :: u3 :: M3)))
      (u1 :: u3 :: (Q0 ++ u4 :: u5 :: z :: (Q'' ++ [u2]))) := by
  have hWn : (Q0 ++ z :: Q'').Nodup := nodup_of_count_le hc (fun x => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega)
  have hU := nodup_app_of hP hWn hW
  refine ⟨A ++ u1 :: (M1 ++ u4 :: (Q0.reverse ++ u3 :: u5 :: (M2.reverse ++ u2 :: (Q''.reverse ++ [z])))),
    z :: u5 :: u4 :: u2 :: u1 :: u3 :: M3,
    isDec2_of_perm hE ⟨nodup_of_count_le hU fun x => ?_, by simp; omega⟩
      ⟨nodup_of_count_le hU fun x => ?_, by simp⟩ ?_⟩
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · rw [List.perm_iff_count]; intro e
    rw [cyc_cons]
    simp only [List.cons_append, List.append_assoc, List.singleton_append]
    simp only [pedges_append_cons, pedges_app_join2, pedges_cons_join, pedges_cons_join2, pedges_cons_cons,
      pedges_single, List.nil_append, pedges_rev_seg, show s(u3, u5) = s(u5, u3) from Sym2.eq_swap,
      show s(z, u5) = s(u5, z) from Sym2.eq_swap, show s(u5, u4) = s(u4, u5) from Sym2.eq_swap,
      List.count_append, List.count_cons, List.count_reverse, List.count_nil]
    omega

/-- Case B with an interior vertex `z` on the arc `u3 … u4` of the cycle. -/
theorem con_eb1 {A M1 M2 M3 Z2 : List V} {u1 u2 u3 u4 u6 z : V}
    (hP : (A ++ u1 :: (M1 ++ u4 :: u2 :: u3 :: (M2 ++ u6 :: M3))).Nodup)
    (hc : (u1 :: u3 :: z :: (Z2 ++ [u4, u6, u2])).Nodup)
    (hW : ∀ x ∈ z :: Z2, x ∉ A ++ u1 :: (M1 ++ u4 :: u2 :: u3 :: (M2 ++ u6 :: M3)))
    (hE : (pedges (A ++ u1 :: (M1 ++ u4 :: u2 :: u3 :: (M2 ++ u6 :: M3))) ++
      cyc (u1 :: u3 :: z :: (Z2 ++ [u4, u6, u2]))).Nodup) :
    Two2 (A ++ u1 :: (M1 ++ u4 :: u2 :: u3 :: (M2 ++ u6 :: M3))) (u1 :: u3 :: z :: (Z2 ++ [u4, u6, u2])) := by
  have hWn : (z :: Z2).Nodup := nodup_of_count_le hc (fun x => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega)
  have hU := nodup_app_of hP hWn hW
  refine ⟨A ++ u1 :: u2 :: u3 :: (M2 ++ u6 :: u4 :: (Z2.reverse ++ [z])),
    z :: u3 :: u1 :: (M1 ++ u4 :: u2 :: u6 :: M3),
    isDec2_of_perm hE ⟨nodup_of_count_le hU fun x => ?_, by simp; omega⟩
      ⟨nodup_of_count_le hU fun x => ?_, by simp⟩ ?_⟩
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · rw [List.perm_iff_count]; intro e
    rw [cyc_cons]
    simp only [List.cons_append, List.append_assoc, List.singleton_append]
    simp only [pedges_append_cons, pedges_app_join2, pedges_cons_join, pedges_cons_join2, pedges_cons_cons,
      pedges_single, List.nil_append, pedges_rev_seg, pedges_cons_join3 (q := M3), show s(u6, u4) = s(u4, u6) from Sym2.eq_swap,
      show s(u1, u2) = s(u2, u1) from Sym2.eq_swap, show s(z, u3) = s(u3, z) from Sym2.eq_swap,
      show s(u3, u1) = s(u1, u3) from Sym2.eq_swap, show s(u2, u6) = s(u6, u2) from Sym2.eq_swap,
      List.count_append, List.count_cons, List.count_reverse, List.count_nil]
    omega

/-- Case B, cycle `u1 u3 u4 u6 u2`, with an interior vertex `z` on the stretch `u1 … u4` of the path. -/
theorem con_eb2 {A M1 M2 M3 : List V} {u1 u2 u3 u4 u6 z : V}
    (hP : (A ++ u1 :: z :: (M1 ++ u4 :: u2 :: u3 :: (M2 ++ u6 :: M3))).Nodup)
    (hE : (pedges (A ++ u1 :: z :: (M1 ++ u4 :: u2 :: u3 :: (M2 ++ u6 :: M3))) ++
      cyc [u1, u3, u4, u6, u2]).Nodup) :
    Two2 (A ++ u1 :: z :: (M1 ++ u4 :: u2 :: u3 :: (M2 ++ u6 :: M3))) [u1, u3, u4, u6, u2] := by
  refine ⟨A ++ u1 :: u2 :: u3 :: (M2 ++ u6 :: u4 :: (M1.reverse ++ [z])),
    z :: u1 :: u3 :: u4 :: u2 :: u6 :: M3,
    isDec2_of_perm hE ⟨nodup_of_count_le hP fun x => ?_, by simp; omega⟩
      ⟨nodup_of_count_le hP fun x => ?_, by simp⟩ ?_⟩
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · rw [List.perm_iff_count]; intro e
    simp only [cyc_cons, List.cons_append, List.append_assoc, List.singleton_append]
    simp only [pedges_append_cons, pedges_app_join2, pedges_cons_join, pedges_cons_join2, pedges_cons_cons,
      pedges_single, List.nil_append, pedges_rev_seg, pedges_cons_join3 (q := M3), show s(u6, u4) = s(u4, u6) from Sym2.eq_swap,
      show s(u1, u2) = s(u2, u1) from Sym2.eq_swap, show s(z, u1) = s(u1, z) from Sym2.eq_swap,
      show s(u4, u2) = s(u2, u4) from Sym2.eq_swap, show s(u2, u6) = s(u6, u2) from Sym2.eq_swap,
      List.count_append, List.count_cons, List.count_reverse, List.count_nil]
    omega

/-- Case B, cycle `u1 u3 u4 u6 u2`, with an interior vertex `z` on the stretch `u3 … u6` of the path. -/
theorem con_eb3 {A M2 M3 : List V} {u1 u2 u3 u4 u6 z : V}
    (hP : (A ++ u1 :: u4 :: u2 :: u3 :: (M2 ++ z :: u6 :: M3)).Nodup)
    (hE : (pedges (A ++ u1 :: u4 :: u2 :: u3 :: (M2 ++ z :: u6 :: M3)) ++ cyc [u1, u3, u4, u6, u2]).Nodup) :
    Two2 (A ++ u1 :: u4 :: u2 :: u3 :: (M2 ++ z :: u6 :: M3)) [u1, u3, u4, u6, u2] := by
  refine ⟨M3.reverse ++ u6 :: u2 :: u4 :: u1 :: u3 :: (M2 ++ [z]),
    z :: u6 :: u4 :: u3 :: u2 :: u1 :: A.reverse,
    isDec2_of_perm hE ⟨nodup_of_count_le hP fun x => ?_, by simp; omega⟩
      ⟨nodup_of_count_le hP fun x => ?_, by simp⟩ ?_⟩
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · rw [List.perm_iff_count]; intro e
    simp only [cyc_cons, List.cons_append, List.append_assoc, List.singleton_append]
    simp only [pedges_append_cons, pedges_app_join2, pedges_cons_join, pedges_cons_join2, pedges_cons_cons,
      pedges_single, List.nil_append, pedges_rev_seg, pedges_rev_head, pedges_rev_tail,
      show s(u2, u4) = s(u4, u2) from Sym2.eq_swap, show s(u4, u1) = s(u1, u4) from Sym2.eq_swap,
      show s(u6, u4) = s(u4, u6) from Sym2.eq_swap, show s(u3, u2) = s(u2, u3) from Sym2.eq_swap,
      show s(z, u6) = s(u6, z) from Sym2.eq_swap, show s(u2, u1) = s(u1, u2) from Sym2.eq_swap,
      show s(u4, u3) = s(u3, u4) from Sym2.eq_swap,
      List.count_append, List.count_cons, List.count_reverse, List.count_nil]
    omega

end LeanAportes.GallaiTwoDegenerate
