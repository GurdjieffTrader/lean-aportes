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

public import LeanAportes.GallaiMaxDegreeSix.ExceptionalClosed

@[expose] public section

/-! # The exceptional configuration: window, distances and lifted neighbors -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The vertices of the exceptional cycle are the five in the window of the path. -/
lemma exc_window {T c : List V} (hx : Exc T c) : ∃ (A B : List V) (p1 p2 p3 p4 p5 : V),
    T = A ++ ([p1, p2, p3, p4, p5] ++ B) ∧ (cyc c).Perm (cyc [p1, p4, p2, p5, p3]) ∧
    ∀ x ∈ c, x ∈ [p1, p2, p3, p4, p5] := by
  obtain ⟨hl, A, B, p1, p2, p3, p4, p5, hT, hcp⟩ := hx
  refine ⟨A, B, p1, p2, p3, p4, p5, by rw [hT]; simp, hcp, fun x hxc => ?_⟩
  obtain ⟨z, M, rfl⟩ : ∃ z M, c = z :: M := by
    rcases c with _ | ⟨z, M⟩
    · simp at hxc
    · exact ⟨z, M, rfl⟩
  obtain ⟨e, he, hxe⟩ := exists_edge_of_mem (p := z :: M ++ [z]) (by simp at hl ⊢) (List.mem_append_left _ hxc)
  have he' : e ∈ cyc [p1, p4, p2, p5, p3] := hcp.subset (by rw [cyc_cons]; exact he)
  have := mem_of_mem_cyc he' hxe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  rcases this with h | h | h | h | h <;> simp [h]

lemma exc_sub {T c : List V} (hx : Exc T c) {x : V} (hxc : x ∈ c) : x ∈ T := by
  obtain ⟨A, B, p1, p2, p3, p4, p5, hT, -, hv⟩ := exc_window hx
  rw [hT]; exact List.mem_append_right _ (List.mem_append_left _ (hv x hxc))

/-- Two vertices of the exceptional cycle are at distance at most 4 on the path. -/
lemma exc_span {T c : List V} (hTn : T.Nodup) (hx : Exc T c) {a b : V} (ha : a ∈ c) (hb : b ∈ c)
    {L M R : List V} (hT : T = L ++ a :: (M ++ b :: R)) : M.length ≤ 3 := by
  obtain ⟨A, B, p1, p2, p3, p4, p5, hTw, -, hv⟩ := exc_window hx
  set ps := [p1, p2, p3, p4, p5] with hps
  have hn := hTn
  rw [hTw, List.nodup_append] at hn
  have idxW : ∀ x ∈ c, A.length ≤ T.idxOf x ∧ T.idxOf x < A.length + 5 := fun x hxc => by
    have hxp := hv x hxc
    have hxA : x ∉ A := fun h => hn.2.2 x h x (List.mem_append_left _ hxp) rfl
    rw [hTw, List.idxOf_append_of_notMem hxA, List.idxOf_append_of_mem hxp]
    have := List.idxOf_lt_length_of_mem hxp
    simp only [hps, List.length_cons, List.length_nil] at this ⊢
    omega
  have hn2 := hTn
  rw [hT, List.nodup_append] at hn2
  have haL : a ∉ L := fun h => hn2.2.2 a h a (List.mem_cons_self) rfl
  have hbL : b ∉ L := fun h => hn2.2.2 b h b (by simp) rfl
  have hn3 := hn2.2.1
  rw [List.nodup_cons] at hn3
  have hbM : b ∉ M := fun h => (List.nodup_append.mp hn3.2).2.2 b h b (List.mem_cons_self) rfl
  have hab : b ≠ a := fun e => hn3.1 (by rw [← e]; simp)
  have ia : T.idxOf a = L.length := by
    rw [hT, List.idxOf_append_of_notMem haL, List.idxOf_cons_self]; simp
  have ib : T.idxOf b = L.length + 1 + M.length := by
    rw [hT, List.idxOf_append_of_notMem hbL, List.idxOf_cons_ne _ (Ne.symm hab),
      List.idxOf_append_of_notMem hbM, List.idxOf_cons_self]
    omega
  have h1 := idxW a ha; have h2 := idxW b hb
  omega

/-- In the exceptional configuration, a vertex of the cycle whose neighbors outside the path can only be `x` or `y`
has `x` and `y` as neighbors in the cycle, and both are on the path. -/
lemma exc_lifted {T c : List V} (hTn : T.Nodup) (hx : Exc T c) {w x y : V} (hw : w ∈ c)
    (hE : ∀ q, s(w, q) ∈ cyc c → q = x ∨ q = y) :
    x ≠ y ∧ x ∈ c ∧ y ∈ c ∧ x ∈ T ∧ y ∈ T ∧ s(w, x) ∈ cyc c ∧ s(w, y) ∈ cyc c := by
  obtain ⟨q, r, hqr, hqT, hrT, hq, hr⟩ := exc_nbrs hTn hx hw
  have hqc := mem_of_mem_cyc hq (Sym2.mem_mk_right _ _)
  have hrc := mem_of_mem_cyc hr (Sym2.mem_mk_right _ _)
  rcases hE q hq with rfl | rfl <;> rcases hE r hr with rfl | rfl
  · exact absurd rfl hqr
  · exact ⟨hqr, hqc, hrc, hqT, hrT, hq, hr⟩
  · exact ⟨Ne.symm hqr, hrc, hqc, hrT, hqT, hr, hq⟩
  · exact absurd rfl hqr

/-- With a path of five vertices, the exceptional cycle is determined. -/
lemma exc5 {c : List V} {t0 t1 t2 t3 t4 : V} (hx : Exc [t0, t1, t2, t3, t4] c) :
    (cyc c).Perm (cyc [t0, t3, t1, t4, t2]) := by
  obtain ⟨-, A, B, p1, p2, p3, p4, p5, hT, hcp⟩ := hx
  have hl := congrArg List.length hT
  simp at hl
  obtain ⟨rfl, rfl⟩ : A = [] ∧ B = [] := by
    constructor <;> apply List.eq_nil_of_length_eq_zero <;> omega
  simp only [List.nil_append, List.cons.injEq, and_true] at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hT
  exact hcp

/-- With a path of five vertices, each vertex of the path is in the exceptional cycle. -/
lemma exc5_mem {c : List V} {T : List V} (hT5 : T.length = 5) (hx : Exc T c) {t : V} (ht : t ∈ T) : t ∈ c := by
  obtain ⟨t0, t1, t2, t3, t4, rfl⟩ : ∃ t0 t1 t2 t3 t4, T = [t0, t1, t2, t3, t4] := by
    rcases T with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, l⟩⟩⟩⟩⟩⟩ <;> simp at hT5
    exact ⟨a, b, d, e, f, rfl⟩
  have hp := exc5 hx
  have key : ∀ e ∈ cyc [t0, t3, t1, t4, t2], t ∈ e → t ∈ c := fun e he hte =>
    mem_of_mem_cyc (hp.symm.subset he) hte
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact key s(t, t3) (by simp [cyc, pedges]) (Sym2.mem_mk_left _ _)
  · exact key s(t3, t) (by simp [cyc, pedges]) (Sym2.mem_mk_right _ _)
  · exact key s(t4, t) (by simp [cyc, pedges]) (Sym2.mem_mk_right _ _)
  · exact key s(t0, t) (by simp [cyc, pedges]) (Sym2.mem_mk_right _ _)
  · exact key s(t1, t) (by simp [cyc, pedges]) (Sym2.mem_mk_right _ _)

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- `no_exc_closed` with the closing condition only on the vertices of the cycle. -/
theorem no_exc_closed' (h : MinCE6 F) {T c : List V} (hTn : T.Nodup) (hx : Exc T c) (hT5 : T.length = 5)
    (hTF : ∀ f ∈ pedges T, f ∈ F) (hcF : ∀ f ∈ cyc c, f ∈ F)
    (hcl : ∀ t ∈ c, ∀ f ∈ F, t ∈ f → f ∈ cyc c ∨ f ∈ pedges T) : False :=
  h.no_exc_closed hTn hx hT5 hTF hcF fun t ht => hcl t (exc5_mem hT5 hx ht)

end MinCE6

end LeanAportes.GallaiTwoDegenerate
