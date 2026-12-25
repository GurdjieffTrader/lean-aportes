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

public import LeanAportes.GallaiTreewidthThree.FanDonors

@[expose] public section

/-! # Parity of ends and Fan's Lemma 3.5

A vertex is an end of a number of paths with the parity of its degree. Fan's Lemma 3.5: if all the vertices of a
set `S` of non-neighbours of `u` are ends of some path, one can add towards `u` edges from `u` to a subset
`A ⊆ S` with `|S| ≤ 2|A| + p`, where `p` is the number of passing neighbours of `u`, without changing the number of
paths. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- Passing neighbours of `u`: neighbours that are not an end of any path. -/
def pass [Fintype V] (F : Finset (Sym2 V)) (D : List (List V)) (u : V) : ℕ :=
  ((vs F).filter fun w => s(u, w) ∈ F ∧ ends D w = 0).card

lemma deg_toFinset {L : List (Sym2 V)} (hL : L.Nodup) (v : V) :
    deg L.toFinset v = L.countP (fun e => decide (v ∈ e)) := by
  unfold deg
  rw [show L.toFinset.filter (fun e => v ∈ e) = (L.filter (fun e => decide (v ∈ e))).toFinset by ext; simp,
    List.toFinset_card_of_nodup (hL.filter _), List.countP_eq_length_filter]

lemma count_toList_eq_zero {o : Option V} {v : V} (h : ∀ c ∈ o, c ≠ v) : o.toList.count v = 0 := by
  rcases o with _ | c
  · simp
  · have := h c rfl
    simp [List.count_cons, this]

lemma head?_ne_of {l L R : List V} {v : V} (hl : l.Nodup) (h : l = L ++ v :: R) (hL : L ≠ []) :
    ∀ c ∈ l.head?, c ≠ v := by
  obtain ⟨d, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  subst h
  intro c hc he
  simp at hc; subst hc; subst he
  exact (List.nodup_cons.mp hl).1 (by simp)

lemma getLast?_ne_of {l L R : List V} {v : V} (hl : l.Nodup) (h : l = L ++ v :: R) (hR : R ≠ []) :
    ∀ c ∈ l.getLast?, c ≠ v := by
  subst h
  obtain ⟨e, R', rfl⟩ := List.exists_cons_of_ne_nil hR
  intro c hc he
  subst he
  rw [getLast?_append_cons, List.getLast?_cons_cons] at hc
  exact (List.nodup_cons.mp (List.nodup_append.mp hl).2.1).1 (List.mem_of_mem_getLast? hc)

lemma path_parity [Fintype V] {p : List V} (hp : IsP p) (v : V) :
    Even ((endsL p).count v + (pedges p).countP (fun e => decide (v ∈ e))) := by
  rw [← deg_toFinset (pedges_nodup hp.1)]
  change Even ((endsL p).count v + pdeg p v)
  unfold endsL
  rw [List.count_append]
  by_cases hv : v ∈ p
  · obtain ⟨L, R, hLR⟩ := List.append_of_mem hv
    rcases eq_or_ne L [] with rfl | hL <;> rcases eq_or_ne R [] with rfl | hR
    · have := hp.2; rw [hLR] at this; simp at this
    · obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hR
      rw [List.nil_append] at hLR
      have hl := getLast?_ne_of hp.1 (L := []) hLR (List.cons_ne_nil b l)
      subst hLR
      rw [pdeg_head hp.1, count_toList_eq_zero hl]
      exact ⟨1, by simp⟩
    · obtain ⟨A, a, rfl⟩ : ∃ A a, L = A ++ [a] := by
        rcases List.eq_nil_or_concat L with h | ⟨A, a, h⟩
        · exact absurd h hL
        · exact ⟨A, a, by rw [h, List.concat_eq_append]⟩
      have hh := head?_ne_of hp.1 hLR hL
      have e1 : p = A ++ [a, v] := by rw [hLR]; simp
      subst e1
      rw [pdeg_last hp.1, count_toList_eq_zero hh]
      have hl : (A ++ [a, v]).getLast? = some v := by simp
      exact ⟨1, by simp [hl]⟩
    · obtain ⟨A, a, rfl⟩ : ∃ A a, L = A ++ [a] := by
        rcases List.eq_nil_or_concat L with h | ⟨A, a, h⟩
        · exact absurd h hL
        · exact ⟨A, a, by rw [h, List.concat_eq_append]⟩
      obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hR
      have hh := head?_ne_of hp.1 hLR hL
      have hl := getLast?_ne_of hp.1 hLR (List.cons_ne_nil b B)
      have e1 : p = A ++ a :: v :: b :: B := by rw [hLR]; simp
      subst e1
      rw [pdeg_mid hp.1, count_toList_eq_zero hh, count_toList_eq_zero hl]
      exact ⟨1, rfl⟩
  · rw [pdeg_not_mem hv, count_toList_eq_zero, count_toList_eq_zero]
    · exact ⟨0, rfl⟩
    · intro c hc he; subst he; exact hv (List.mem_of_mem_getLast? hc)
    · intro c hc he; subst he; exact hv (List.mem_of_mem_head? hc)

/-- A vertex is an end of a number of paths with the parity of its degree. -/
theorem IsDec.ends_parity [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) (v : V) :
    ends D v % 2 = deg F v % 2 := by
  have hF : F = (D.flatMap pedges).toFinset := by ext e; rw [List.mem_toFinset, h.2.2 e]
  have hdeg : deg F v = (D.flatMap pedges).countP (fun e => decide (v ∈ e)) := by
    rw [hF, deg_toFinset h.2.1]
  have key : ∀ D : List (List V), (∀ p ∈ D, IsP p) →
      Even ((D.flatMap endsL).count v + (D.flatMap pedges).countP (fun e => decide (v ∈ e))) := by
    intro D hD
    induction D with
    | nil => simp
    | cons p D ih =>
      simp only [List.flatMap_cons, List.count_append, List.countP_append]
      have h1 := path_parity (hD p List.mem_cons_self) v
      have h2 := ih (fun q hq => hD q (List.mem_cons_of_mem _ hq))
      rw [show (endsL p).count v + (D.flatMap endsL).count v +
          ((pedges p).countP (fun e => decide (v ∈ e)) + (D.flatMap pedges).countP (fun e => decide (v ∈ e))) =
          ((endsL p).count v + (pedges p).countP (fun e => decide (v ∈ e))) +
          ((D.flatMap endsL).count v + (D.flatMap pedges).countP (fun e => decide (v ∈ e))) by ring]
      exact h1.add h2
  have := key D h.1
  rw [hdeg]; unfold ends
  obtain ⟨k, hk⟩ := this
  omega

/-- Adding an edge `s(u, b)` creates at most one new passing neighbour of `u`: `b`. -/
lemma pass_insert_le [Fintype V] {u b : V} {F : Finset (Sym2 V)} {D D' : List (List V)} (h' : IsDec (insert s(u, b) F) D')
    (hub : u ≠ b) (hend : ∀ v, v ≠ b → v ≠ u → ends D' v = ends D v) :
    pass (insert s(u, b) F) D' u ≤ pass F D u + 1 := by
  unfold pass
  refine (Finset.card_le_card (t := insert b ((vs F).filter fun w => s(u, w) ∈ F ∧ ends D w = 0)) ?_).trans
    (Finset.card_insert_le _ _)
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_insert] at hw ⊢
  by_cases hwb : w = b
  · exact Or.inl hwb
  · right
    have hwu : w ≠ u := by
      intro e; subst e; exact h'.not_diag w (Finset.mem_insert.mpr hw.2.1)
    have hF : s(u, w) ∈ F := by
      rcases hw.2.1 with he | he
      · rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h hwb
        · exact absurd h hub
      · exact he
    exact ⟨mem_vs.mpr ⟨_, hF, Sym2.mem_mk_right _ _⟩, hF, by rw [← hend w hwb hwu]; exact hw.2.2⟩

/-- Fan's Lemma 3.5. -/
theorem inward_star [Fintype V] (u : V) : ∀ (S : Finset V) {F : Finset (Sym2 V)} {D : List (List V)},
    IsDec F D → u ∉ S → (∀ b ∈ S, s(u, b) ∉ F) → (∀ b ∈ S, 0 < ends D b) →
    ∃ A ⊆ S, S.card ≤ 2 * A.card + pass F D u ∧ ∃ D', IsDec (F ∪ A.image fun b => s(u, b)) D' ∧
      D'.length = D.length ∧ ∀ v, ends D' v + (if v ∈ A then 1 else 0) = ends D v + (if v = u then A.card else 0) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro F D h hSu hSF hpos
    by_cases hsmall : S.card ≤ pass F D u
    · refine ⟨∅, Finset.empty_subset _, by simpa using hsmall, D, by simpa using h, rfl, fun v => by simp⟩
    · have hsum : S.card ≤ ∑ b ∈ S, ends D b := by
        rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b hb
      obtain ⟨b, hb, D₁, h₁, hl₁, he₁⟩ := multi_donor h u S hSu hSF (by unfold pass at hsmall; omega)
      have hub : u ≠ b := fun e => hSu (e ▸ hb)
      have hend : ∀ v, v ≠ b → v ≠ u → ends D₁ v = ends D v := by
        intro v hvb hvu; have := he₁ v; simp [hvb, hvu] at this; exact this
      obtain ⟨A, hAS, hcard, D₂, h₂, hl₂, he₂⟩ := ih (S.erase b) (Finset.erase_ssubset hb) h₁
        (fun hm => hSu (Finset.mem_of_mem_erase hm))
        (fun c hc => by
          obtain ⟨hcb, hcS⟩ := Finset.mem_erase.mp hc
          simp only [Finset.mem_insert, not_or]
          refine ⟨fun e => ?_, hSF c hcS⟩
          rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h, -⟩
          · exact hcb h
          · exact hSu (h ▸ hb))
        (fun c hc => by
          obtain ⟨hcb, hcS⟩ := Finset.mem_erase.mp hc
          rw [hend c hcb (fun e => hSu (e ▸ hcS))]; exact hpos c hcS)
      have hbA : b ∉ A := fun hm => (Finset.mem_erase.mp (hAS hm)).1 rfl
      have hp := pass_insert_le h₁ hub hend
      have hce := Finset.card_erase_add_one hb
      refine ⟨insert b A, Finset.insert_subset hb (fun c hc => Finset.mem_of_mem_erase (hAS hc)), ?_, D₂, ?_,
        hl₂.trans hl₁, fun v => ?_⟩
      · rw [Finset.card_insert_of_notMem hbA]; omega
      · convert h₂ using 1
        ext e
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.image_insert]
        tauto
      · have k1 := he₂ v
        have k2 := he₁ v
        rw [Finset.card_insert_of_notMem hbA]
        by_cases hvb : v = b
        · subst hvb
          simp only [Finset.mem_insert_self, if_true, hbA, if_false, Ne.symm hub] at k1 k2 ⊢
          omega
        · simp only [Finset.mem_insert, hvb, false_or] at k1 k2 ⊢
          by_cases hvu : v = u <;> by_cases hvA : v ∈ A <;> simp only [hvu, hvA, if_true, if_false] at k1 k2 ⊢ <;>
            omega

end LeanAportes.GallaiTwoDegenerate
