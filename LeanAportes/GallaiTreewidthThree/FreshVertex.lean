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

public import LeanAportes.GallaiTreewidthThree.EndParity

@[expose] public section

/-! # A new vertex: from `V` to `Option V` and back

The step of Lovász's Lemma with all degrees odd exchanges the edge `xy` for `zy`, with `z = none` a new vertex of
degree one. Here a decomposition is carried from `V` to `Option V`, and a decomposition of `G + none·y` is brought
back to one of `G` in which `y` gains or loses an end and the other vertices do not change. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma pedges_map_some (p : List V) : pedges (p.map some) = (pedges p).map (Sym2.map some) := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons, pedges_cons_cons] at ih ⊢
      rw [ih]; rfl

lemma flatMap_pedges_map_some (D : List (List V)) :
    (D.map (List.map some)).flatMap pedges = (D.flatMap pedges).map (Sym2.map some) := by
  induction D with
  | nil => rfl
  | cons p D ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, pedges_map_some, ih]

lemma sym2_map_some_inj : Function.Injective (Sym2.map (some : V → Option V)) :=
  Sym2.map.injective (Option.some_injective V)

lemma none_not_mem_map_some (e : Sym2 V) : (none : Option V) ∉ Sym2.map some e := by
  intro h
  obtain ⟨a, -, ha⟩ := Sym2.mem_map.mp h
  exact Option.some_ne_none a ha

lemma isDec_map_some_iff {F : Finset (Sym2 V)} {D : List (List V)} :
    IsDec (F.image (Sym2.map some)) (D.map (List.map some)) ↔ IsDec F D := by
  unfold IsDec
  rw [flatMap_pedges_map_some, List.nodup_map_iff sym2_map_some_inj]
  have hP : ∀ p : List V, IsP (p.map some) ↔ IsP p := fun p => by
    unfold IsP; rw [List.nodup_map_iff (Option.some_injective V), List.length_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp => (hP p).mp (h1 _ (List.mem_map_of_mem hp)), h2, fun e => ?_⟩
    have := h3 (Sym2.map some e)
    simp only [List.mem_map, Finset.mem_image, sym2_map_some_inj.eq_iff, exists_eq_right] at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun q hq => ?_, h2, fun e' => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hP p).mpr (h1 p hp)
    · simp only [List.mem_map, Finset.mem_image, h3]

lemma endsL_map_some (p : List V) : endsL (p.map some) = (endsL p).map some := by
  unfold endsL
  rw [List.head?_map, List.getLast?_map, List.map_append]
  cases p.head? <;> cases p.getLast? <;> rfl

lemma count_map_inj {W : Type*} [DecidableEq W] {f : V → W} (hf : Function.Injective f) (l : List V) (v : V) :
    (l.map f).count (f v) = l.count v := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, hf.eq_iff]

lemma ends_map_some (D : List (List V)) (v : V) : ends (D.map (List.map some)) (some v) = ends D v := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    rw [List.map_cons, ends_cons, ends_cons, ih, endsL_map_some, count_map_inj (Option.some_injective V)]

lemma eq_map_some_of_not_mem {l : List (Option V)} (h : none ∉ l) : l = l.reduceOption.map some := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp at h
    | some a =>
      simp only [List.mem_cons, not_or] at h
      rw [List.reduceOption_cons_of_some, List.map_cons, ← ih h.2]

lemma wexists_edge_of_mem {q : List V} (hq : IsP q) {v : V} (hv : v ∈ q) : ∃ e ∈ pedges q, v ∈ e := by
  obtain ⟨L, M, rfl⟩ := List.append_of_mem hv
  cases M with
  | cons b M => exact ⟨s(v, b), mem_pedges_mid L v b M, Sym2.mem_mk_left _ _⟩
  | nil =>
    rcases List.eq_nil_or_concat L with rfl | ⟨L', a, rfl⟩
    · have := hq.2; simp at this
    · refine ⟨s(a, v), ?_, Sym2.mem_mk_right _ _⟩
      rw [show L'.concat a ++ [v] = L' ++ a :: v :: [] by simp]
      exact mem_pedges_mid L' a v []

lemma IsDec.drop_head {F : Finset (Sym2 V)} {a b : V} {R : List V} {D : List (List V)}
    (h : IsDec F ((a :: b :: R) :: D)) (hR : R ≠ []) : IsDec (F.erase s(a, b)) ((b :: R) :: D) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [List.flatMap_cons, pedges_cons_cons, List.cons_append] at h2 h3
  refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · have := h1 _ List.mem_cons_self
      refine ⟨(List.nodup_cons.mp this.1).2, ?_⟩
      obtain ⟨c, R', rfl⟩ := List.exists_cons_of_ne_nil hR
      simp
    · exact h1 p (List.mem_cons_of_mem _ hp)
  · simp only [List.flatMap_cons]; exact (List.nodup_cons.mp h2).2
  · simp only [List.flatMap_cons, Finset.mem_erase]
    rw [← h3 e, List.mem_cons]
    constructor
    · intro he; exact ⟨fun hee => (List.nodup_cons.mp h2).1 (hee ▸ he), Or.inr he⟩
    · rintro ⟨hne, hee | hee⟩
      · exact absurd hee hne
      · exact hee

lemma IsDec.drop_single {F : Finset (Sym2 V)} {a b : V} {D : List (List V)}
    (h : IsDec F ([a, b] :: D)) : IsDec (F.erase s(a, b)) D := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [List.flatMap_cons, pedges_cons_cons, pedges_single, List.cons_append, List.nil_append] at h2 h3
  refine ⟨fun p hp => h1 p (List.mem_cons_of_mem _ hp), (List.nodup_cons.mp h2).2, fun e => ?_⟩
  rw [Finset.mem_erase, ← h3 e, List.mem_cons]
  constructor
  · intro he; exact ⟨fun hee => (List.nodup_cons.mp h2).1 (hee ▸ he), Or.inr he⟩
  · rintro ⟨hne, hee | hee⟩
    · exact absurd hee hne
    · exact hee

/-- Add a path consisting of one new edge. -/
lemma IsDec.cons_edge {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {x y : V} (hxy : x ≠ y)
    (hF : s(x, y) ∉ F) : IsDec (insert s(x, y) F) ([x, y] :: D) := by
  have hs : IsP [x, y] := ⟨by simp [hxy], by simp⟩
  have := (IsDec.single hs).append h (by simpa using hF)
  rw [show (pedges [x, y]).toFinset = {s(x, y)} by simp, ← Finset.insert_eq] at this
  exact this

lemma ends_drop_head (a b : V) (R : List V) (D : List (List V)) (v : V) :
    ends ((a :: b :: R) :: D) v + (if v = b then 1 else 0) = ends ((b :: R) :: D) v + (if v = a then 1 else 0) := by
  have k1 : endsL (a :: b :: R) = a :: (b :: R).getLast?.toList := by
    simp only [endsL, List.head?_cons, List.getLast?_cons_cons]; rfl
  have k2 : endsL (b :: R) = b :: (b :: R).getLast?.toList := by
    simp only [endsL, List.head?_cons]; rfl
  rw [ends_cons, ends_cons, k1, k2]
  simp only [List.count_cons, beq_iff_eq, eq_comm (a := a) (b := v), eq_comm (a := b) (b := v)]
  split_ifs <;> omega

lemma ends_single (a b : V) (D : List (List V)) (v : V) :
    ends ([a, b] :: D) v = ends D v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  have k : endsL [a, b] = [a, b] := rfl
  rw [ends_cons, k]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, eq_comm (a := a) (b := v), eq_comm (a := b) (b := v)]
  split_ifs <;> omega

lemma length_endsL {p : List V} (hp : p ≠ []) : (endsL p).length = 2 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hp
  simp [endsL, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]

/-- The sum of the ends is twice the number of paths. -/
lemma sum_ends [Fintype V] {D : List (List V)} (hD : ∀ p ∈ D, IsP p) : ∑ v, ends D v = 2 * D.length := by
  unfold ends
  rw [sum_count_eq_countP Finset.univ, List.countP_eq_length_filter]
  simp only [Finset.mem_univ, decide_true, List.filter_true]
  induction D with
  | nil => rfl
  | cons p D ih =>
    rw [List.flatMap_cons, List.length_append, ih (fun q hq => hD q (List.mem_cons_of_mem _ hq)),
      length_endsL (fun h => by have := (hD p List.mem_cons_self).2; rw [h] at this; simp at this),
      List.length_cons]
    ring

/-- Return from `Option V`: a decomposition of `G + none·y` gives one of `G` with the same ends away from `y`,
and at `y` one more or one fewer. -/
theorem lift_fresh [Fintype V] {G : Finset (Sym2 V)} {y : V} {D'' : List (List (Option V))}
    (h : IsDec (insert s(none, some y) (G.image (Sym2.map some))) D'') :
    ∃ D, IsDec G D ∧ (∀ v, v ≠ y → ends D v = ends D'' (some v)) ∧
      (ends D y = ends D'' (some y) + 1 ∨ ends D y + 1 = ends D'' (some y)) := by
  classical
  set F'' := insert s(none, some y) (G.image (Sym2.map some)) with hF''
  have hnI : s(none, some y) ∉ G.image (Sym2.map some) := by
    intro hm
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp hm
    exact none_not_mem_map_some e (he ▸ Sym2.mem_mk_left _ _)
  have hone : ∀ e ∈ F'', (none : Option V) ∈ e → e = s(none, some y) := by
    intro e he hn
    rcases Finset.mem_insert.mp he with rfl | he
    · rfl
    · exfalso
      obtain ⟨e0, -, rfl⟩ := Finset.mem_image.mp he
      exact none_not_mem_map_some e0 hn
  have hedge : ∀ b : Option V, s(none, b) ∈ F'' → b = some y := by
    intro b hb
    have := hone _ hb (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (by simp)
  obtain ⟨P, hPD, hPe⟩ := List.mem_flatMap.mp ((h.2.2 _).mpr (Finset.mem_insert_self _ _))
  have hPP := h.1 P hPD
  have hnP : (none : Option V) ∈ P := mem_of_mem_pedges hPe (Sym2.mem_mk_left _ _)
  obtain ⟨R, hX⟩ : ∃ R, P = none :: some y :: R ∨ P = (none :: some y :: R).reverse := by
    obtain ⟨L, M, hLM⟩ := List.append_of_mem hnP
    have hnd := hPP.1
    rcases List.eq_nil_or_concat L with rfl | ⟨L', a, rfl⟩
    · cases M with
      | nil => have := hPP.2; rw [hLM] at this; simp at this
      | cons b M' =>
        have hb : b = some y := hedge b (h.mem hPD (by rw [hLM]; exact mem_pedges_mid [] none b M'))
        exact ⟨M', Or.inl (by rw [hLM, hb]; rfl)⟩
    · have ha : a = some y := by
        have hm : s(a, none) ∈ pedges P := by
          rw [hLM, show L'.concat a ++ none :: M = L' ++ a :: none :: M by simp]
          exact mem_pedges_mid _ _ _ _
        have := h.mem hPD hm
        rw [Sym2.eq_swap] at this
        exact hedge a this
      cases M with
      | nil => exact ⟨L'.reverse, Or.inr (by rw [hLM, ha]; simp)⟩
      | cons b M' =>
        exfalso
        have hb : b = some y := hedge b (h.mem hPD (by
          rw [hLM, show L'.concat a ++ none :: b :: M' = (L' ++ [a]) ++ none :: b :: M' by simp]
          exact mem_pedges_mid _ _ _ _))
        rw [hLM, ha, hb] at hnd
        exact (List.nodup_append.mp hnd).2.2 (some y) (by simp) (some y) (by simp) rfl
  set X : List (Option V) := none :: some y :: R with hXdef
  obtain ⟨E, hD1, hends1⟩ : ∃ E, IsDec F'' (X :: E) ∧ ∀ v, ends (X :: E) v = ends D'' v :=
    ⟨_, h.front_orient hPD hX⟩
  have hXP : IsP X := hD1.1 X List.mem_cons_self
  have hnR : (none : Option V) ∉ R := fun hm => (List.nodup_cons.mp hXP.1).1 (List.mem_cons_of_mem _ hm)
  have hnE : ∀ q ∈ E, (none : Option V) ∉ q := by
    intro q hq hm
    obtain ⟨e, he, hne⟩ := wexists_edge_of_mem (hD1.1 q (List.mem_cons_of_mem _ hq)) hm
    have h1 := hone e (hD1.mem (List.mem_cons_of_mem _ hq) he) hne
    subst h1
    have hnd := hD1.2.1
    rw [List.flatMap_cons] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ (by simp [hXdef]) _ (List.mem_flatMap.mpr ⟨q, hq, he⟩) rfl
  set Q := E.map List.reduceOption with hQ
  have hEQ : Q.map (List.map some) = E := by
    rw [hQ, List.map_map]
    conv_rhs => rw [← List.map_id E]
    exact List.map_congr_left fun q hq => (eq_map_some_of_not_mem (hnE q hq)).symm
  have hRR : R.reduceOption.map some = R := (eq_map_some_of_not_mem hnR).symm
  have hEr : F''.erase s(none, some y) = G.image (Sym2.map some) := Finset.erase_insert hnI
  have hvE : ∀ v, ends Q v = ends E (some v) := by intro v; rw [← hEQ, ends_map_some]
  rcases eq_or_ne R [] with hR0 | hR0
  · have hD2 : IsDec (F''.erase s(none, some y)) E := by
      have := hD1; rw [hXdef, hR0] at this; exact this.drop_single
    rw [hEr, ← hEQ, isDec_map_some_iff] at hD2
    refine ⟨Q, hD2, fun v hv => ?_, Or.inr ?_⟩
    · rw [hvE, ← hends1 (some v), hXdef, hR0, ends_single]; simp [hv]
    · rw [hvE, ← hends1 (some y), hXdef, hR0, ends_single]; simp
  · have hD2 : IsDec (F''.erase s(none, some y)) ((some y :: R) :: E) := hD1.drop_head hR0
    rw [hEr, ← hEQ, ← hRR,
      show (some y :: R.reduceOption.map some) :: Q.map (List.map some) =
        ((y :: R.reduceOption) :: Q).map (List.map some) by simp, isDec_map_some_iff] at hD2
    have key : ∀ v, ends ((y :: R.reduceOption) :: Q) v = ends ((some y :: R) :: E) (some v) := by
      intro v
      rw [← ends_map_some ((y :: R.reduceOption) :: Q) v]
      congr 1
      simp only [List.map_cons, hRR, hEQ]
    refine ⟨(y :: R.reduceOption) :: Q, hD2, fun v hv => ?_, Or.inl ?_⟩
    · rw [key, ← hends1 (some v), hXdef]
      have := ends_drop_head (none : Option V) (some y) R E (some v)
      simp only [Option.some.injEq, hv, reduceCtorEq, ↓reduceIte, add_zero] at this
      omega
    · rw [key, ← hends1 (some y), hXdef]
      have := ends_drop_head (none : Option V) (some y) R E (some y)
      simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, add_zero] at this
      omega

end LeanAportes.GallaiTwoDegenerate
