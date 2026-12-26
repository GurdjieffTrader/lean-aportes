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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoTwo

@[expose] public section

/-! # K₅: two Hamiltonian cycles, and a path does not contain a cycle

Pieces for absorbing a K₅ (Case 3 of Lemma 2.6 of Chu, Fan and Liu). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma isDec_of_perm {D : List (List V)} {L : List (Sym2 V)} (hL : L.Nodup) (hP : ∀ p ∈ D, IsP p)
    (hperm : (D.flatMap pedges).Perm L) : IsDec L.toFinset D :=
  ⟨hP, hperm.nodup_iff.mpr hL, fun e => by simpa using hperm.mem_iff⟩

lemma mem_of_mem_cyc {c : List V} {e : Sym2 V} (he : e ∈ cyc c) {x : V} (hx : x ∈ e) : x ∈ c := by
  rcases c with _ | ⟨z, M⟩
  · simp [cyc] at he
  · rw [cyc_cons] at he
    have := mem_of_mem_pedges he hx
    simp only [List.mem_append, List.mem_cons, List.mem_singleton] at this ⊢
    tauto

lemma length_filter_le {l c : List V} (hl : l.Nodup) : (l.filter (· ∈ c)).length ≤ c.length := by
  have h1 : (l.filter (· ∈ c)).Nodup := hl.filter _
  calc (l.filter (· ∈ c)).length = (l.filter (· ∈ c)).toFinset.card := (List.toFinset_card_of_nodup h1).symm
    _ ≤ c.toFinset.card := Finset.card_le_card fun x hx => by
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢; exact hx.2
    _ ≤ c.length := List.toFinset_card_le c

lemma four_le_of_nodup {l M : List (Sym2 V)} (hl : l.Nodup) (hs : ∀ e ∈ l, e ∈ M) : l.length ≤ M.length := by
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl).symm
    _ ≤ M.toFinset.card := Finset.card_le_card fun x hx => by
        simp only [List.mem_toFinset] at hx ⊢; exact hs x hx
    _ ≤ M.length := List.toFinset_card_le M

/-- A path does not contain all the edges of a cycle. -/
theorem cycle_not_in_path {Q c : List V} (hQ : Q.Nodup) (hc : c.Nodup) (h3 : 3 ≤ c.length)
    (hsub : ∀ e ∈ cyc c, e ∈ pedges Q) : False := by
  obtain ⟨z, hz⟩ : ∃ z, z ∈ c := List.exists_mem_of_length_pos (by omega)
  have hzQ : ∃ x ∈ Q, x ∈ c := by
    obtain ⟨e, he, hze⟩ : ∃ e ∈ cyc c, z ∈ e := by
      have := cyc_deg hc h3 z
      rw [if_pos hz] at this
      by_contra hno; push_neg at hno
      rw [dg_zero hno] at this; omega
    exact ⟨z, mem_of_mem_pedges (hsub e he) hze, hz⟩
  obtain ⟨L, x, R, hQe, hxc, hL⟩ := wfirst_split hzQ
  have hsp : (cyc c).Subperm (pedges Q) := List.subperm_of_subset (cyc_nodup hc h3) hsub
  have hd2 : dg (cyc c) x = 2 := by rw [cyc_deg hc h3, if_pos hxc]
  have hQne : Q ≠ [] := by rw [hQe]; simp
  have hpd := path_deg hQ hQne x
  have hxQ : x ∈ Q := by rw [hQe]; simp
  rw [if_pos hxQ] at hpd
  have hle : dg (cyc c) x ≤ dg (pedges Q) x := hsp.countP_le _
  rcases L.eq_nil_or_concat with hL0 | ⟨L', y, hLy⟩
  · subst hL0
    have : Q.head? = some x := by rw [hQe]; rfl
    rw [this] at hpd; simp at hpd; omega
  · have hLy' : L = L' ++ [y] := by simpa using hLy
    subst hLy'
    have hyx : s(y, x) ∈ pedges Q := by
      rw [hQe, show L' ++ [y] ++ x :: R = L' ++ y :: x :: R by simp]; exact mem_pedges_mid _ _ _ _
    -- the edges of `Q` at `x` are those of the cycle
    have hfp : ((cyc c).filter (fun e => decide (x ∈ e))).Subperm ((pedges Q).filter (fun e => decide (x ∈ e))) :=
      hsp.filter _
    have hl1 : ((cyc c).filter (fun e => decide (x ∈ e))).length = 2 := by
      rw [← List.countP_eq_length_filter]; exact hd2
    have hl2 : ((pedges Q).filter (fun e => decide (x ∈ e))).length ≤ 2 := by
      rw [← List.countP_eq_length_filter]; unfold dg at hpd; omega
    have hperm := hfp.perm_of_length_le (by omega)
    have hm : s(y, x) ∈ (cyc c).filter (fun e => decide (x ∈ e)) :=
      hperm.symm.subset (List.mem_filter.mpr ⟨hyx, by simp⟩)
    have hyc : y ∈ c := mem_of_mem_cyc (List.mem_filter.mp hm).1 (Sym2.mem_mk_left _ _)
    exact hL y (by simp) hyc

/-- In the exceptional configuration, the path carries four pairs of vertices of the cycle that are not edges of
the cycle. -/
theorem exc_four {Q c : List V} {M : List (Sym2 V)} (hQ : Q.Nodup) (hx : Exc Q c)
    (hpair : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → s(x, y) ∈ M ∨ s(x, y) ∈ cyc c)
    (hdis : ∀ e ∈ pedges Q, e ∉ cyc c) : 4 ≤ ((pedges Q).filter (· ∈ M)).length := by
  obtain ⟨-, A, B, p1, p2, p3, p4, p5, rfl, hcp⟩ := hx
  have hnd : [p1, p2, p3, p4, p5].Nodup := nodup_of_count_le hQ fun x => by cnt
  have hin : ∀ x ∈ [p1, p2, p3, p4, p5], x ∈ c := by
    intro x hx
    have h2 : dg (cyc [p1, p4, p2, p5, p3]) x = 2 := by
      rw [cyc_deg (nodup_of_count_le hnd fun y => by cnt) (by simp), if_pos (by simp at hx ⊢; tauto)]
    rw [← dg_perm hcp] at h2
    by_contra hn
    have hc : c.Nodup ∨ ¬ c.Nodup := em _
    obtain ⟨e, he, hxe⟩ : ∃ e ∈ cyc c, x ∈ e := by
      by_contra hno; push_neg at hno; rw [dg_zero hno] at h2; omega
    exact hn (mem_of_mem_cyc he hxe)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, -⟩ := hnd
  have hm : ∀ a b, a ∈ [p1, p2, p3, p4, p5] → b ∈ [p1, p2, p3, p4, p5] → a ≠ b →
      s(a, b) ∈ pedges (A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B) → s(a, b) ∈ M := by
    intro a b ha hb hab he
    rcases hpair a (hin a ha) b (hin b hb) hab with h | h
    · exact h
    · exact absurd h (hdis _ he)
  have e1 : s(p1, p2) ∈ pedges (A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B) := mem_pedges_mid _ _ _ _
  have e2 : s(p2, p3) ∈ pedges (A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B) := by
    rw [show A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B = (A ++ [p1]) ++ p2 :: p3 :: p4 :: p5 :: B by simp]
    exact mem_pedges_mid _ _ _ _
  have e3 : s(p3, p4) ∈ pedges (A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B) := by
    rw [show A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B = (A ++ [p1, p2]) ++ p3 :: p4 :: p5 :: B by simp]
    exact mem_pedges_mid _ _ _ _
  have e4 : s(p4, p5) ∈ pedges (A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B) := by
    rw [show A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B = (A ++ [p1, p2, p3]) ++ p4 :: p5 :: B by simp]
    exact mem_pedges_mid _ _ _ _
  have hl : [s(p1, p2), s(p2, p3), s(p3, p4), s(p4, p5)].Nodup := by
    have := Ne.symm h12; have := Ne.symm h13; have := Ne.symm h14; have := Ne.symm h15; have := Ne.symm h23
    have := Ne.symm h24; have := Ne.symm h25; have := Ne.symm h34; have := Ne.symm h35; have := Ne.symm h45
    simp [Sym2.eq_iff, *]
  have := four_le_of_nodup hl (M := (pedges (A ++ p1 :: p2 :: p3 :: p4 :: p5 :: B)).filter (· ∈ M)) (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact List.mem_filter.mpr ⟨e1, by simpa using hm _ _ (by simp) (by simp) h12 e1⟩
    · exact List.mem_filter.mpr ⟨e2, by simpa using hm _ _ (by simp) (by simp) h23 e2⟩
    · exact List.mem_filter.mpr ⟨e3, by simpa using hm _ _ (by simp) (by simp) h34 e3⟩
    · exact List.mem_filter.mpr ⟨e4, by simpa using hm _ _ (by simp) (by simp) h45 e4⟩)
  simpa using this

end LeanAportes.GallaiTwoDegenerate
