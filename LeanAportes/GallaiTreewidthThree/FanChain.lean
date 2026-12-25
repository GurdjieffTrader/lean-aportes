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

public import LeanAportes.GallaiTreewidthThree.FanEnds

@[expose] public section

/-! # A chain of changes adds the edge `s(u, x)` without changing the number of paths

`Run D u x w`: `x` is an end of a path of `D` that passes through `u`, and `w` is the neighbour of `u` in that path
on the side of `x`. `Free D u x`: some path of `D` avoiding `u` ends at `x`. A chain `x = x₀, x₁, …, xₖ` of runs
without repetitions that finishes at a free vertex allows adding the edge `s(u, x)`: the segments are reversed one
by one, and the last path, which avoids `u`, is extended to `u`. The end that `x` loses is gained by `u`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- `x` is an end of a path of `D` that passes through `u`, and `w` is the neighbour of `u` on the side of `x`. -/
def Run (D : List (List V)) (u x w : V) : Prop :=
  ∃ P ∈ D, ∃ A B : List V, P = x :: A ++ w :: u :: B ∨ P = (x :: A ++ w :: u :: B).reverse

/-- Some path of `D` avoiding `u` ends at `x`. -/
def Free (D : List (List V)) (u x : V) : Prop := ∃ Q ∈ D, u ∉ Q ∧ x ∈ endsL Q

lemma append_cons_cancel : ∀ {L₁ L₂ R₁ R₂ : List V} {u : V}, L₁ ++ u :: R₁ = L₂ ++ u :: R₂ → u ∉ L₁ → u ∉ L₂ →
    L₁ = L₂ ∧ R₁ = R₂
  | [], [], _, _, _, h, _, _ => by simpa using h
  | [], b :: L₂, _, _, _, h, _, h₂ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h₂
  | a :: L₁, [], _, _, _, h, h₁, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h₁
  | a :: L₁, b :: L₂, _, _, _, h, h₁, h₂ => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e1, e2⟩ := append_cons_cancel h.2 (fun hm => h₁ (List.mem_cons_of_mem _ hm))
      (fun hm => h₂ (List.mem_cons_of_mem _ hm))
    exact ⟨by rw [h.1, e1], e2⟩

lemma not_mem_left_of_nodup {L R : List V} {u : V} (h : (L ++ u :: R).Nodup) : u ∉ L := fun hm =>
  (List.nodup_append.mp h).2.2 u hm u List.mem_cons_self rfl

lemma chain_mono {R S : V → V → Prop} : ∀ {a : V} {l : List V}, (∀ y ∈ a :: l, ∀ z, R y z → S y z) →
    List.IsChain R (a :: l) → List.IsChain S (a :: l)
  | a, [], _, _ => List.IsChain.singleton a
  | a, b :: l, hRS, h => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨hRS a List.mem_cons_self b h.1,
      chain_mono (fun y hy z hyz => hRS y (List.mem_cons_of_mem _ hy) z hyz) h.2⟩

/-- Bring to the front a path `P = X` or `P = X.reverse`, oriented as `X`. -/
lemma IsDec.front_orient [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {P X : List V}
    (hP : P ∈ D) (hX : P = X ∨ P = X.reverse) :
    IsDec F (X :: D.erase P) ∧ ∀ v, ends (X :: D.erase P) v = ends D v := by
  have h0 := h.toFront hP
  have he : ∀ v, ends (P :: D.erase P) v = ends D v := fun v => (ends_perm (List.perm_cons_erase hP) v).symm
  rcases hX with rfl | rfl
  · exact ⟨h0, he⟩
  · refine ⟨by simpa using h0.reverse_head, fun v => ?_⟩
    rw [← he v, ends_cons, ends_cons, ← count_endsL_reverse X.reverse, List.reverse_reverse]

lemma Run.mem_edge {D : List (List V)} {F : Finset (Sym2 V)} (h : IsDec F D) {u x w : V} (hr : Run D u x w) :
    s(u, w) ∈ F := by
  obtain ⟨P, hP, A, B, hX⟩ := hr
  have hm : s(w, u) ∈ pedges (x :: A ++ w :: u :: B) := by
    rw [show x :: A ++ w :: u :: B = (x :: A) ++ w :: u :: B from rfl]; exact mem_pedges_mid _ _ _ _
  rw [Sym2.eq_swap]
  rcases hX with rfl | rfl
  · exact h.mem hP hm
  · exact h.mem hP (by rw [pedges_reverse, List.mem_reverse]; exact hm)

/-- The runs that do not start from `x` survive the change of the path `x :: A ++ w :: u :: B`. -/
lemma run_persist {D D₀ : List (List V)} {P : List V} {x w u : V} {A B : List V}
    (hX : P = x :: A ++ w :: u :: B ∨ P = (x :: A ++ w :: u :: B).reverse) (hnd : P.Nodup)
    (hD : ∀ Q ∈ D, Q = P ∨ Q ∈ D₀) {y z : V} (hy : y ≠ x) (h : Run D u y z) :
    Run ((w :: A.reverse ++ x :: u :: B) :: D₀) u y z := by
  obtain ⟨Q, hQ, A', B', hY⟩ := h
  rcases hD Q hQ with rfl | hQ0
  · -- the same path: the run is the one from the other side
    have hXnd : (x :: A ++ w :: u :: B).Nodup := by
      rcases hX with h | h
      · rw [← h]; exact hnd
      · rw [← List.nodup_reverse, ← h]; exact hnd
    have key : y :: A' ++ z :: u :: B' = (x :: A ++ w :: u :: B).reverse := by
      rcases hX with h1 | h1 <;> rcases hY with h2 | h2
      · exact absurd (List.head_eq_of_cons_eq (h2.symm.trans h1)) hy
      · rw [← List.reverse_reverse (y :: A' ++ z :: u :: B'), ← h2, h1]
      · rw [← h2, h1]
      · exact absurd (List.head_eq_of_cons_eq (List.reverse_injective (h2.symm.trans h1))) hy
    have hYnd : (y :: A' ++ z :: u :: B').Nodup := by rw [key]; exact List.nodup_reverse.mpr hXnd
    have e1 : y :: A' ++ z :: u :: B' = (y :: A' ++ [z]) ++ u :: B' := by simp
    have e2 : (x :: A ++ w :: u :: B).reverse = B.reverse ++ u :: (w :: A.reverse ++ [x]) := by simp
    rw [e1, e2] at key
    have hu1 : u ∉ y :: A' ++ [z] := not_mem_left_of_nodup (e1 ▸ hYnd)
    have hu2 : u ∉ B.reverse := by
      have : u ∉ B := (List.nodup_cons.mp (List.nodup_append.mp
        (show ((x :: A ++ [w]) ++ u :: B).Nodup by simpa using hXnd)).2.1).1
      simpa using this
    obtain ⟨k1, k2⟩ := append_cons_cancel key hu1 hu2
    refine ⟨_, List.mem_cons_self, A', x :: A ++ [w], Or.inr ?_⟩
    have : B = (y :: A' ++ [z]).reverse := by rw [k1, List.reverse_reverse]
    rw [this]; simp
  · exact ⟨Q, List.mem_cons_of_mem _ hQ0, A', B', hY⟩

/-- The base step: a free path ending at `x` is extended with the edge `s(x, u)`. -/
theorem free_add [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} {u x : V} (h : IsDec F D)
    (hF : s(u, x) ∉ F) (hfree : Free D u x) :
    ∃ D', IsDec (insert s(u, x) F) D' ∧ D'.length = D.length ∧
      ∀ v, ends D' v + (if v = x then 1 else 0) = ends D v + (if v = u then 1 else 0) := by
  obtain ⟨Q, hQ, huQ, hxQ⟩ := hfree
  have hQP := h.1 Q hQ
  -- orient `Q` so that it ends at `x`
  obtain ⟨q, Q₁, hX⟩ : ∃ q Q₁, Q = q :: Q₁ ++ [x] ∨ Q = (q :: Q₁ ++ [x]).reverse := by
    unfold endsL at hxQ
    rcases List.mem_append.mp hxQ with hh | hl
    · obtain ⟨R, rfl⟩ : ∃ R, Q = x :: R := by
        cases Q with
        | nil => simp at hh
        | cons a R => simp at hh; exact ⟨R, by rw [hh]⟩
      obtain ⟨q, Q₁, hR⟩ : ∃ q Q₁, R.reverse = q :: Q₁ := by
        cases hr : R.reverse with
        | nil => simp at hr; subst hr; have := hQP.2; simp at this
        | cons q Q₁ => exact ⟨q, Q₁, rfl⟩
      refine ⟨q, Q₁, Or.inr ?_⟩
      rw [← hR]; simp
    · obtain ⟨Q₀, rfl⟩ : ∃ Q₀, Q = Q₀ ++ [x] := by
        have : Q.getLast? = some x := by simpa using hl
        exact List.getLast?_eq_some_iff.mp this
      cases Q₀ with
      | nil => have := hQP.2; simp at this
      | cons q Q₁ => exact ⟨q, Q₁, Or.inl rfl⟩
  obtain ⟨h1, he⟩ := h.front_orient hQ hX
  have hu : u ∉ q :: Q₁ ++ [x] := by
    rcases hX with rfl | rfl
    · exact huQ
    · rwa [List.mem_reverse] at huQ
  refine ⟨_, h1.snoc hu hF, ?_, fun v => ?_⟩
  · rw [List.length_cons, List.length_erase_of_mem hQ]; have := List.length_pos_of_mem hQ; omega
  · rw [ends_snoc, he v]

/-- A chain of runs without repetitions that finishes at a free vertex adds the edge `s(u, x)`. -/
theorem chain_add [Fintype V] {u : V} : ∀ (l : List V) {F : Finset (Sym2 V)} {D : List (List V)} {x : V},
    IsDec F D → (x :: l).Nodup → u ∉ x :: l → s(u, x) ∉ F → List.IsChain (Run D u) (x :: l) →
    Free D u ((x :: l).getLast (List.cons_ne_nil x l)) →
    ∃ D', IsDec (insert s(u, x) F) D' ∧ D'.length = D.length ∧
      ∀ v, ends D' v + (if v = x then 1 else 0) = ends D v + (if v = u then 1 else 0)
  | [], F, D, x, h, _, _, hF, _, hfree => free_add h hF (by simpa using hfree)
  | w :: l, F, D, x, h, hnd, hu, hF, hch, hfree => by
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hr, hch⟩ := hch
    have hwF := hr.mem_edge h
    obtain ⟨P, hP, A, B, hX⟩ := hr
    obtain ⟨h1, he1⟩ := h.front_orient hP hX
    have h2 := h1.switch hF
    have hxw : x ≠ w := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self)
    have hD : ∀ Q ∈ D, Q = P ∨ Q ∈ D.erase P := fun Q hQ =>
      List.mem_cons.mp ((List.perm_cons_erase hP).mem_iff.mp hQ)
    have huP : u ∈ P := by rcases hX with rfl | rfl <;> simp
    have hch' : List.IsChain (Run ((w :: A.reverse ++ x :: u :: B) :: D.erase P) u) (w :: l) :=
      chain_mono (fun y hy z hyz => run_persist hX (h.1 P hP).1 hD
        (fun e => (List.nodup_cons.mp hnd).1 (e ▸ hy)) hyz) hch
    have hfree' : Free ((w :: A.reverse ++ x :: u :: B) :: D.erase P) u
        ((w :: l).getLast (List.cons_ne_nil w l)) := by
      obtain ⟨Q, hQ, huQ, hQe⟩ := hfree
      rcases hD Q hQ with rfl | hQ0
      · exact absurd huP huQ
      · exact ⟨Q, List.mem_cons_of_mem _ hQ0, huQ, by simpa using hQe⟩
    have hwF' : s(u, w) ∉ insert s(u, x) (F.erase s(u, w)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
      intro e
      rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h, -⟩
      · exact hxw h.symm
      · exact hu (by rw [h]; exact List.mem_cons_self)
    obtain ⟨D₃, h3, hl3, he3⟩ := chain_add l h2 (List.nodup_cons.mp hnd).2
      (fun hm => hu (List.mem_cons_of_mem _ hm)) hwF' hch' hfree'
    have hFeq : insert s(u, w) (insert s(u, x) (F.erase s(u, w))) = insert s(u, x) F := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨-, he⟩)
        · exact Or.inr hwF
        · exact Or.inl rfl
        · exact Or.inr he
      · rintro (rfl | he)
        · exact Or.inr (Or.inl rfl)
        · by_cases hew : e = s(u, w)
          · exact Or.inl hew
          · exact Or.inr (Or.inr ⟨hew, he⟩)
    refine ⟨D₃, hFeq ▸ h3, ?_, fun v => ?_⟩
    · rw [hl3, List.length_cons, List.length_erase_of_mem hP]; have := List.length_pos_of_mem hP; omega
    · have k1 := he3 v
      have k2 := ends_switch (D.erase P) x w u A B v
      have k3 := he1 v
      omega

end LeanAportes.GallaiTwoDegenerate
