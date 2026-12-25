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

public import LeanAportes.GallaiTreewidthThree.LemmaTwoEleven

@[expose] public section

/-! # Property 1: tools

The edges of a path at an end, reachability along a path and the use of Lemma 2.11 with two terminals `u`, `v` of
degree 3. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma head_edge {p : List V} {u w : V} (hp : p.Nodup) (hh : p.head? = some u) (he : s(u, w) ∈ pedges p) :
    p.tail.head? = some w := by
  rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hh
  · simp [pedges] at he
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [pedges, List.mem_cons] at he
    simp only [List.tail_cons, List.head?_cons, Option.some.injEq]
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact h2.symm
      · subst h1; subst h2; simp at hp
    · exact absurd (mem_of_mem_pedges he (Sym2.mem_mk_left _ _)) (List.nodup_cons.mp hp).1

lemma head_edge_uniq {p : List V} {u w w' : V} (hp : p.Nodup) (hh : p.head? = some u) (he : s(u, w) ∈ pedges p)
    (he' : s(u, w') ∈ pedges p) : w = w' := by
  have h1 := head_edge hp hh he
  rw [head_edge hp hh he'] at h1
  exact (Option.some.inj h1).symm

lemma last_edge_uniq {p : List V} {v w w' : V} (hp : p.Nodup) (hl : p.getLast? = some v) (he : s(w, v) ∈ pedges p)
    (he' : s(w', v) ∈ pedges p) : w = w' := by
  have hr : p.reverse.head? = some v := by rw [List.head?_reverse]; exact hl
  refine head_edge_uniq (List.nodup_reverse.mpr hp) hr ?_ ?_
  · rw [pedges_reverse, List.mem_reverse, Sym2.eq_swap]; exact he
  · rw [pedges_reverse, List.mem_reverse, Sym2.eq_swap]; exact he'

lemma reach_of_path {R : Finset (Sym2 V)} : ∀ {p : List V} {s : V}, (∀ e ∈ pedges p, e ∈ R) → p.head? = some s →
    ∀ t ∈ p, (gr R).Reachable s t
  | [], _, _, hh, _, _ => by simp at hh
  | [a], s, _, hh, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    rw [List.mem_singleton] at ht; subst hh; subst ht; exact SimpleGraph.Reachable.rfl
  | a :: b :: l, s, hR, hh, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hab : s(a, b) ∈ R := hR _ (by simp [pedges])
    have ih := reach_of_path (p := b :: l) (s := b) (fun e he => hR e (by simp [pedges, he])) rfl
    rcases List.mem_cons.mp ht with rfl | ht
    · exact SimpleGraph.Reachable.rfl
    · exact (reach_of_edge hab).trans (ih t ht)

lemma reach_in_path {R : Finset (Sym2 V)} {p : List V} (hR : ∀ e ∈ pedges p, e ∈ R) {s t : V} (hs : s ∈ p)
    (ht : t ∈ p) : (gr R).Reachable s t := by
  obtain ⟨a, l, rfl⟩ : ∃ a l, p = a :: l := by
    rcases p with _ | ⟨a, l⟩
    · simp at hs
    · exact ⟨a, l, rfl⟩
  exact (reach_of_path hR rfl s hs).symm.trans (reach_of_path hR rfl t ht)

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Use Lemma 2.11 with two terminals `u`, `v` of degree 3 and a path `P` from `u` to `v` that leaves through `uc`
and enters through `zv`. -/
theorem lift_use (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {P : List V} (hP : IsP P) (hPF : ∀ e ∈ pedges P, e ∈ F) {u v a b c x y z : V}
    (hPu : P.head? = some u) (hPv : P.getLast? = some v) (huv : u ≠ v) (hnuv : s(u, v) ∉ F)
    (hNu : nb F u = {a, b, c}) (hNv : nb F v = {x, y, z}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hcu : s(u, c) ∈ pedges P) (hzv : s(z, v) ∈ pedges P)
    (hxyF : s(x, y) ∈ F → s(x, y) ∈ pedges P) (habF : s(a, b) ∈ F → s(a, b) ∈ pedges P)
    (hNab : ¬ (s(v, a) ∈ F ∧ s(v, b) ∈ F)) (hcu' : IsClq Te (nb F u)) (hcv' : IsClq Te (nb F v)) : False := by
  have hll := h.loopless
  have hu_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b ∨ w = c := by
    intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = x ∨ w = y ∨ w = z := by
    intro w; rw [hNv]; simp
  have hxN : x ∈ nb F v := (hv_ x).mpr (Or.inl rfl)
  have hyN : y ∈ nb F v := (hv_ y).mpr (Or.inr (Or.inl rfl))
  have haN : a ∈ nb F u := (hu_ a).mpr (Or.inl rfl)
  have hbN : b ∈ nb F u := (hu_ b).mpr (Or.inr (Or.inl rfl))
  have hxv : s(x, v) ∈ F := by rw [Sym2.eq_swap]; exact mem_nb.mp hxN
  have hvy : s(v, y) ∈ F := mem_nb.mp hyN
  have hau : s(a, u) ∈ F := by rw [Sym2.eq_swap]; exact mem_nb.mp haN
  have hub : s(u, b) ∈ F := mem_nb.mp hbN
  have hxvP : s(x, v) ∉ pedges P := fun h' => hxz (last_edge_uniq hP.1 hPv h' hzv)
  have hvyP : s(v, y) ∉ pedges P := by
    rw [Sym2.eq_swap]; exact fun h' => hyz (last_edge_uniq hP.1 hPv h' hzv)
  have hauP : s(a, u) ∉ pedges P := by
    rw [Sym2.eq_swap]; exact fun h' => hac (head_edge_uniq hP.1 hPu h' hcu)
  have hubP : s(u, b) ∉ pedges P := fun h' => hbc (head_edge_uniq hP.1 hPu h' hcu)
  have hdiag : ∀ w, s(w, w) ∉ F := fun w hw => hll _ hw (Sym2.mk_isDiag_iff.mpr rfl)
  have hne : s(a, b) ≠ s(x, y) := by
    intro h'; apply hNab
    rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨by rw [Sym2.eq_swap]; exact hxv, hvy⟩
    · rw [h1, h2]; exact ⟨hvy, by rw [Sym2.eq_swap]; exact hxv⟩
  refine h.lift_two hT hP hPF hPu hPv hxv hvy hau hub hxvP hvyP hauP hubP hxy hab hxyF habF (Or.inl hNab) hne
    ?_ ?_ ?_ huv
  · intro f hf
    rcases mem_lift2.mp hf with rfl | rfl | ⟨-, -, -, -, hfF, -⟩
    · exact hcv' x hxN y hyN hxy
    · exact hcu' a haN b hbN hab
    · exact hFT hfF
  · intro hvG
    obtain ⟨f, hf, hvf⟩ := mem_vs.mp hvG
    rcases mem_lift2.mp hf with rfl | rfl | ⟨h1, h2, -, -, hfF, hfP⟩
    · rcases Sym2.mem_iff.mp hvf with rfl | rfl
      · exact hdiag _ (mem_nb.mp hxN)
      · exact hdiag _ (mem_nb.mp hyN)
    · rcases Sym2.mem_iff.mp hvf with rfl | rfl
      · exact hnuv (mem_nb.mp haN)
      · exact hnuv (mem_nb.mp hbN)
    · obtain ⟨w, rfl, hw⟩ := edge_at hfF hvf
      rcases (hv_ w).mp hw with rfl | rfl | rfl
      · exact h1 (Sym2.eq_swap)
      · exact h2 rfl
      · exact hfP (by rw [Sym2.eq_swap]; exact hzv)
  · intro huG
    obtain ⟨f, hf, huf⟩ := mem_vs.mp huG
    rcases mem_lift2.mp hf with rfl | rfl | ⟨-, -, h3, h4, hfF, hfP⟩
    · rcases Sym2.mem_iff.mp huf with rfl | rfl
      · exact hnuv (by rw [Sym2.eq_swap]; exact mem_nb.mp hxN)
      · exact hnuv (by rw [Sym2.eq_swap]; exact mem_nb.mp hyN)
    · rcases Sym2.mem_iff.mp huf with rfl | rfl
      · exact hdiag _ (mem_nb.mp haN)
      · exact hdiag _ (mem_nb.mp hbN)
    · obtain ⟨w, rfl, hw⟩ := edge_at hfF huf
      rcases (hu_ w).mp hw with rfl | rfl | rfl
      · exact h3 (Sym2.eq_swap)
      · exact h4 rfl
      · exact hfP hcu

end MinCE

end LeanAportes.GallaiTwoDegenerate
