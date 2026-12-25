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

public import LeanAportes.GallaiBlockGraphs.OddCliqueEnds

@[expose] public section

/-! # Gluing decompositions at a vertex

Two decompositions whose vertex sets meet only in `x` combine by concatenation; each pair of paths
ending at `x`, one from each side, can be merged into one path. A path through `x` with no end
there can be cut in two at `x`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma exists_edge_of_mem {p : List V} (hp : 2 ≤ p.length) {v : V} (hv : v ∈ p) :
    ∃ e ∈ pedges p, v ∈ e := by
  induction p with
  | nil => simp at hv
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b l =>
      rw [pedges_cons_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨s(v, b), List.mem_cons_self, Sym2.mem_mk_left _ _⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨s(a, v), List.mem_cons_self, Sym2.mem_mk_right _ _⟩
        · obtain ⟨e, he, hve⟩ := ih (by have := List.length_pos_of_mem hv; simp; omega)
            (List.mem_cons_of_mem _ hv)
          exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

variable [Fintype V]

lemma IsDec.vmem {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {p : List V}
    (hp : p ∈ D) {v : V} (hv : v ∈ p) : v ∈ vs F := by
  obtain ⟨e, he, hve⟩ := exists_edge_of_mem (h.1 p hp).2 hv
  exact mem_vs.mpr ⟨e, h.mem hp he, hve⟩

lemma IsDec.loopless {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {e : Sym2 V}
    (he : e ∈ F) : ¬ e.IsDiag := by
  obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp ((h.2.2 e).mpr he)
  exact not_isDiag_of_mem_pedges (h.1 p hp).1 hep

lemma IsDec.uncons {F : Finset (Sym2 V)} {p : List V} {D : List (List V)} (h : IsDec (F) (p :: D)) :
    IsDec (F \ (pedges p).toFinset) D := by
  refine ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), ?_, fun e => ?_⟩
  · have := h.2.1; rw [List.flatMap_cons, List.nodup_append] at this; exact this.2.1
  · have hn := h.2.1; rw [List.flatMap_cons, List.nodup_append] at hn
    have hm := h.2.2 e; rw [List.flatMap_cons, List.mem_append] at hm
    rw [Finset.mem_sdiff, List.mem_toFinset, ← hm]
    constructor
    · intro he; exact ⟨Or.inr he, fun hp => hn.2.2 e hp e he rfl⟩
    · rintro ⟨he | he, hne⟩
      · exact absurd he hne
      · exact he

lemma IsDec.cons_path {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {r : List V}
    (hr : IsP r) (hdisj : ∀ e ∈ pedges r, e ∉ F) : IsDec ((pedges r).toFinset ∪ F) (r :: D) := by
  have := (IsDec.single hr).append h (Finset.disjoint_left.mpr fun e he => hdisj e (by simpa using he))
  simpa using this

/-- Orient a path ending at `x` to the front. -/
lemma IsDec.front_end {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {x : V}
    (hx : 1 ≤ ends D x) : ∃ p D', IsDec F (p :: D') ∧ p.getLast? = some x ∧ D'.length + 1 = D.length ∧
      ∀ v, ends (p :: D') v = ends D v := by
  obtain ⟨p, hpD, hend⟩ := ends_pos (by omega : 0 < ends D x)
  have hperm := List.perm_cons_erase hpD
  have h1 : IsDec F (p :: D.erase p) := h.perm hperm
  have hlen : (D.erase p).length + 1 = D.length := by
    rw [List.length_erase_of_mem hpD]; have := List.length_pos_of_mem hpD; omega
  rcases hend with hh | hl
  · refine ⟨p.reverse, D.erase p, h1.reverse_head, by rw [List.getLast?_reverse]; exact hh, hlen,
      fun v => ?_⟩
    rw [ends_reverse_cons, ends_perm hperm.symm]
  · exact ⟨p, D.erase p, h1, hl, hlen, fun v => ends_perm hperm.symm v⟩

lemma head_ne_last {p : List V} (hp : IsP p) {a b : V} (ha : p.head? = some a)
    (hb : p.getLast? = some b) : a ≠ b := by
  obtain ⟨hnd, hlen⟩ := hp
  match p, hlen with
  | c :: d :: l, _ =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.getLast?_cons_cons] at hb
    have hmem : b ∈ d :: l := List.mem_of_getLast? hb
    rintro rfl
    exact (List.nodup_cons.mp hnd).1 hmem

/-- Merging two paths that end at `x` and share only `x`. -/
lemma merge_paths {p q : List V} {x : V} (hp : IsP p) (hq : IsP q) (hpx : p.getLast? = some x)
    (hqx : q.getLast? = some x) (hdisj : ∀ v ∈ p, v ∈ q → v = x) :
    ∃ r, IsP r ∧ (pedges r).Perm (pedges p ++ pedges q) ∧ r.head? = p.head? ∧
      r.getLast? = q.head? := by
  have ep := List.dropLast_append_getLast? x hpx
  have eq := List.dropLast_append_getLast? x hqx
  set A := p.dropLast
  set B := q.dropLast
  have hA : A ≠ [] := by
    intro h0; have := hp.2; rw [← ep, h0] at this; simp at this
  have hB : B ≠ [] := by
    intro h0; have := hq.2; rw [← eq, h0] at this; simp at this
  have hndp := hp.1; rw [← ep, List.nodup_append] at hndp
  have hndq := hq.1; rw [← eq, List.nodup_append] at hndq
  have hxA : x ∉ A := fun h => hndp.2.2 x h x (List.mem_singleton_self _) rfl
  have hxB : x ∉ B := fun h => hndq.2.2 x h x (List.mem_singleton_self _) rfl
  refine ⟨A ++ x :: B.reverse, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.nodup_append, List.nodup_cons]
    refine ⟨hndp.1, ⟨by simpa using hxB, List.nodup_reverse.mpr hndq.1⟩, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hxA ha
    · have hap : a ∈ p := by rw [← ep]; exact List.mem_append_left _ ha
      have haq : a ∈ q := by rw [← eq]; exact List.mem_append_left _ (List.mem_reverse.mp hb)
      exact hxA (hdisj a hap haq ▸ ha)
  · have := List.length_pos_of_ne_nil hA; simp; omega
  · rw [pedges_join, ep, show x :: B.reverse = (B ++ [x]).reverse by simp, eq, pedges_reverse]
    exact List.Perm.append_left _ (List.reverse_perm _)
  · rw [← ep, List.head?_append_of_ne_nil _ hA, List.head?_append_of_ne_nil _ hA]
  · rw [← eq, List.head?_append_of_ne_nil _ hB, List.getLast?_append, List.getLast?_cons,
      List.getLast?_reverse]
    cases hBh : B.head? with
    | none => exact absurd (List.head?_eq_none_iff.mp hBh) hB
    | some b => simp

/-- **Gluing at `x`**: merging `m` pairs of paths that end at `x`, one of each pair from each side. -/
theorem glue (m : ℕ) : ∀ {F₁ F₂ : Finset (Sym2 V)} {D₁ D₂ : List (List V)} {x : V},
    IsDec F₁ D₁ → IsDec F₂ D₂ → (∀ v, v ∈ vs F₁ → v ∈ vs F₂ → v = x) →
    m ≤ ends D₁ x → m ≤ ends D₂ x →
    ∃ D, IsDec (F₁ ∪ F₂) D ∧ D.length + m = D₁.length + D₂.length ∧
      ends D x + 2 * m = ends D₁ x + ends D₂ x ∧ ∀ v, v ≠ x → ends D v = ends D₁ v + ends D₂ v := by
  induction m with
  | zero =>
    intro F₁ F₂ D₁ D₂ x h₁ h₂ hsep _ _
    have hd : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hnd := h₁.loopless he1
      induction e using Sym2.ind with
      | _ a b =>
        have ha := hsep a (mem_vs.mpr ⟨_, he1, Sym2.mem_mk_left _ _⟩)
          (mem_vs.mpr ⟨_, he2, Sym2.mem_mk_left _ _⟩)
        have hb := hsep b (mem_vs.mpr ⟨_, he1, Sym2.mem_mk_right _ _⟩)
          (mem_vs.mpr ⟨_, he2, Sym2.mem_mk_right _ _⟩)
        exact hnd (by rw [ha, hb]; exact Sym2.mk_isDiag_iff.mpr rfl)
    exact ⟨D₁ ++ D₂, h₁.append h₂ hd, by simp, by rw [ends_append]; omega,
      fun v _ => ends_append _ _ v⟩
  | succ m ih =>
    intro F₁ F₂ D₁ D₂ x h₁ h₂ hsep hm₁ hm₂
    obtain ⟨p, D₁', hp, hpx, hl₁, he₁⟩ := h₁.front_end (x := x) (by omega)
    obtain ⟨q, D₂', hq, hqx, hl₂, he₂⟩ := h₂.front_end (x := x) (by omega)
    have hPp := hp.1 p List.mem_cons_self
    have hPq := hq.1 q List.mem_cons_self
    -- the heads are not `x`
    have hph : ∀ v, p.head? = some v → v ≠ x := fun v hv => head_ne_last hPp hv hpx
    have hqh : ∀ v, q.head? = some v → v ≠ x := fun v hv => head_ne_last hPq hv hqx
    have hcount : ∀ (r : List V) (D : List (List V)), (∀ v, r.head? = some v → v ≠ x) →
        r.getLast? = some x → ends (r :: D) x = ends D x + 1 := by
      intro r D hr hrx
      rw [ends_cons, if_pos hrx]
      have : ¬ r.head? = some x := fun h => hr x h rfl
      rw [if_neg this]; omega
    have hc₁ := hcount p D₁' hph hpx
    have hc₂ := hcount q D₂' hqh hqx
    rw [he₁] at hc₁
    rw [he₂] at hc₂
    have hu₁ := hp.uncons
    have hu₂ := hq.uncons
    have hsep' : ∀ v, v ∈ vs (F₁ \ (pedges p).toFinset) → v ∈ vs (F₂ \ (pedges q).toFinset) → v = x :=
      fun v h1 h2 => hsep v (vs_mono Finset.sdiff_subset h1) (vs_mono Finset.sdiff_subset h2)
    obtain ⟨D', hD', hlen, hex, hev⟩ := ih hu₁ hu₂ hsep' (by omega) (by omega)
    have hdisj : ∀ v ∈ p, v ∈ q → v = x := fun v hv1 hv2 =>
      hsep v (hp.vmem List.mem_cons_self hv1) (hq.vmem List.mem_cons_self hv2)
    obtain ⟨r, hr, hperm, hrh, hrl⟩ := merge_paths hPp hPq hpx hqx hdisj
    have hpF : ∀ e ∈ pedges p, e ∈ F₁ := fun e he => hp.mem List.mem_cons_self he
    have hqF : ∀ e ∈ pedges q, e ∈ F₂ := fun e he => hq.mem List.mem_cons_self he
    have hF12 : ∀ e, e ∈ F₁ → e ∉ F₂ := by
      intro e he1 he2
      have hnd := h₁.loopless he1
      induction e using Sym2.ind with
      | _ a b =>
        have ha := hsep a (mem_vs.mpr ⟨_, he1, Sym2.mem_mk_left _ _⟩)
          (mem_vs.mpr ⟨_, he2, Sym2.mem_mk_left _ _⟩)
        have hb := hsep b (mem_vs.mpr ⟨_, he1, Sym2.mem_mk_right _ _⟩)
          (mem_vs.mpr ⟨_, he2, Sym2.mem_mk_right _ _⟩)
        exact hnd (by rw [ha, hb]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hrdisj : ∀ e ∈ pedges r, e ∉ (F₁ \ (pedges p).toFinset) ∪ (F₂ \ (pedges q).toFinset) := by
      intro e he
      rcases List.mem_append.mp (hperm.mem_iff.mp he) with he | he
      · simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, not_or, not_and, not_not]
        exact ⟨fun _ => he, fun h2 => absurd h2 (hF12 e (hpF e he))⟩
      · simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, not_or, not_and, not_not]
        exact ⟨fun h1 => absurd (hqF e he) (hF12 e h1), fun _ => he⟩
    have hD := hD'.cons_path hr hrdisj
    have hset : (pedges r).toFinset ∪ ((F₁ \ (pedges p).toFinset) ∪ (F₂ \ (pedges q).toFinset)) =
        F₁ ∪ F₂ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, hperm.mem_iff,
        List.mem_append]
      constructor
      · rintro ((h | h) | ⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inl (hpF e h)
        · exact Or.inr (hqF e h)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · by_cases hh : e ∈ pedges p
          · exact Or.inl (Or.inl hh)
          · exact Or.inr (Or.inl ⟨h, hh⟩)
        · by_cases hh : e ∈ pedges q
          · exact Or.inl (Or.inr hh)
          · exact Or.inr (Or.inr ⟨h, hh⟩)
    rw [hset] at hD
    have hrx : ends (r :: D') x = ends D' x := by
      rw [ends_cons, hrh, hrl]
      have h1 : ¬ p.head? = some x := fun h => hph x h rfl
      have h2 : ¬ q.head? = some x := fun h => hqh x h rfl
      rw [if_neg h1, if_neg h2]; omega
    refine ⟨r :: D', hD, by simp; omega, by rw [hrx]; omega, fun v hv => ?_⟩
    have hpv : ends (p :: D₁') v = (if p.head? = some v then 1 else 0) + ends D₁' v := by
      rw [ends_cons, hpx, if_neg (show ¬ (some x = some v) from fun h => hv (Option.some.inj h).symm)]
      omega
    have hqv : ends (q :: D₂') v = (if q.head? = some v then 1 else 0) + ends D₂' v := by
      rw [ends_cons, hqx, if_neg (show ¬ (some x = some v) from fun h => hv (Option.some.inj h).symm)]
      omega
    rw [he₁] at hpv
    rw [he₂] at hqv
    rw [ends_cons, hrh, hrl, hev v hv, hpv, hqv]
    omega

/-- **Cutting** a path at an interior vertex `x` with no ends. -/
theorem split_at {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {x : V}
    (hx : x ∈ vs F) (h0 : ends D x = 0) :
    ∃ D', IsDec F D' ∧ D'.length = D.length + 1 ∧ ends D' x = 2 ∧ ∀ v, v ≠ x → ends D' v = ends D v := by
  obtain ⟨e, heF, hxe⟩ := mem_vs.mp hx
  obtain ⟨p, hpD, hep⟩ := List.mem_flatMap.mp ((h.2.2 e).mpr heF)
  have hxp : x ∈ p := mem_of_mem_pedges hep hxe
  have hperm := List.perm_cons_erase hpD
  have h1 : IsDec F (p :: D.erase p) := h.perm hperm
  have hPp := h.1 p hpD
  have hends : ends (p :: D.erase p) x = 0 := by rw [ends_perm hperm.symm]; exact h0
  rw [ends_cons] at hends
  have hh : ¬ p.head? = some x := fun h => by rw [if_pos h] at hends; omega
  have hl : ¬ p.getLast? = some x := fun h => by rw [if_pos h] at hends; omega
  have hrest : ends (D.erase p) x = 0 := by omega
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hxp
  have hA : A ≠ [] := by rintro rfl; exact hh (by simp)
  have hB : B ≠ [] := by rintro rfl; exact hl (by simp)
  have hnd := hPp.1
  have hP1 : IsP (A ++ [x]) := by
    refine ⟨hnd.sublist (by simp), ?_⟩
    have := List.length_pos_of_ne_nil hA; simp; omega
  have hP2 : IsP (x :: B) := by
    refine ⟨hnd.sublist (List.sublist_append_right _ _), ?_⟩
    have := List.length_pos_of_ne_nil hB; simp; omega
  have hD := h1.replace hP1 hP2 (N := []) (by rw [List.append_nil, ← pedges_join]) List.nodup_nil
    (by simp)
  simp only [List.toFinset_nil, Finset.union_empty] at hD
  refine ⟨_, hD, by
    simp only [List.length_cons]; rw [List.length_erase_of_mem hpD]
    have := List.length_pos_of_mem hpD; omega,
    ?_, fun v hv => ?_⟩
  · rw [ends_cons, ends_cons, hrest]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.head?_cons,
      if_true]
    rw [if_neg (by rw [List.head?_append_of_ne_nil _ hA]; simpa [List.head?_append_of_ne_nil _ hA]
      using hh)]
    rw [if_neg (by simpa [List.getLast?_append, List.getLast?_cons] using hl)]
  · have e1 : (A ++ [x]).head? = (A ++ x :: B).head? := by
      rw [List.head?_append_of_ne_nil _ hA, List.head?_append_of_ne_nil _ hA]
    have e2 : (x :: B).getLast? = (A ++ x :: B).getLast? := by
      rw [List.getLast?_append]; cases hB' : (x :: B).getLast? <;> simp_all
    have l1 : (A ++ [x]).getLast? = some x := by simp
    have h2 : (x :: B).head? = some x := rfl
    have hne : ¬ some x = some v := fun h => hv (Option.some.inj h).symm
    rw [ends_perm hperm, ends_cons, ends_cons, ends_cons, e1, e2, l1, h2, if_neg hne]
    omega

end LeanAportes.GallaiTwoDegenerate

end
