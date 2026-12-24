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

public import LeanAportes.GallaiTwoDegenerate.FourCycles

@[expose] public section

/-! # Claim 1: a minimal counterexample does not have two vertices of degree at most 2 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma pedges_prefix : ∀ (l m : List V) {e : Sym2 V}, e ∈ pedges l → e ∈ pedges (l ++ m)
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: l, m, e, h => by
    rw [pedges_cons_cons] at h
    rw [List.cons_append, List.cons_append, pedges_cons_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · have := pedges_prefix (b :: l) m h
      rw [List.cons_append] at this
      exact List.mem_cons_of_mem _ this

lemma nodup_le_one {l : List V} (h : l.length ≤ 1) : l.Nodup := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp
  · simp
  · simp at h

lemma eq_single_of_mem {l : List V} {a : V} (h : l.length ≤ 1) (ha : a ∈ l) : l = [a] := by
  rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
  · simp at ha
  · simp at ha; rw [ha]
  · simp at h

lemma two_le_length {l : List V} {u v : V} (hu : l.head? = some u) (hv : l.getLast? = some v)
    (huv : u ≠ v) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hu
  · simp at hu hv; exact absurd (hu.symm.trans hv) huv
  · simp

lemma list_two {l : List V} {u v : V} (h : l.length = 2) (hu : l.head? = some u)
    (hv : l.getLast? = some v) : l = [u, v] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at h
  · simp at h
  · simp at hu hv; rw [hu, hv]
  · simp at h

lemma list_three {l : List V} {u v : V} (h : l.length = 3) (hu : l.head? = some u)
    (hv : l.getLast? = some v) : ∃ m, l = [u, m, v] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at hu hv; exact ⟨b, by rw [hu, hv]⟩
  · simp at h

lemma front_edges {F : Finset (Sym2 V)} {fu l : List V} {h : V} (hl : l.head? = some h)
    (h1 : fu.length ≤ 1) (h2 : ∀ t ∈ fu, s(t, h) ∈ F) (hF : ∀ e ∈ pedges l, e ∈ F) :
    ∀ e ∈ pedges (fu ++ l), e ∈ F := by
  rcases fu with _ | ⟨t, _ | ⟨t', _⟩⟩
  · simpa using hF
  · obtain ⟨l', rfl⟩ : ∃ l', l = h :: l' := by
      rcases l with _ | ⟨a, l'⟩
      · simp at hl
      · simp at hl; exact ⟨l', by rw [hl]⟩
    intro e he
    rw [List.singleton_append, pedges_cons_cons] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact h2 _ List.mem_cons_self
    · exact hF e he
  · simp at h1

/-- Extension of a shortest path by the other edge at its first vertex. -/
lemma front_ext {F : Finset (Sym2 V)} (hc : Ctx F) {u v : V} {p : List V} (hnd : p.Nodup)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hF : ∀ e ∈ pedges p, e ∈ F)
    (hlen : p.length = (gr F).dist u v + 1) (huv : u ≠ v) (hlow : deg F u ≤ 2) :
    ∃ fu : List V, fu.length ≤ 1 ∧ (∀ t ∈ fu, t ∉ p ∧ s(t, u) ∈ F) ∧
      ∀ e ∈ F, u ∈ e → e ∈ pedges (fu ++ p) := by
  obtain ⟨b, r, rfl⟩ : ∃ b r, p = u :: b :: r := by
    rcases p with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hu
    · simp at hu hv; exact absurd (hu.symm.trans hv) huv
    · simp at hu; exact ⟨b, r, by rw [hu]⟩
  have hub : s(u, b) ∈ F := hF _ (by simp)
  have hpos : 0 < deg F u := deg_pos_iff.mpr (mem_vs.mpr ⟨_, hub, Sym2.mem_mk_left _ _⟩)
  rcases (by omega : deg F u = 1 ∨ deg F u = 2) with h1 | h2
  · refine ⟨[], by simp, by simp, fun e he hue => ?_⟩
    rw [edges_one h1 hub e he hue]; simp
  · obtain ⟨w, hwb, huw⟩ := other_nbr h2 hub
    refine ⟨[w], by simp, fun t ht => ?_, fun e he hue => ?_⟩
    · rw [List.mem_singleton] at ht
      rw [ht]
      refine ⟨fun hw => ?_, by rwa [Sym2.eq_swap]⟩
      rcases List.mem_cons.mp hw with h | hw
      · exact hc.ne_of_mem huw h.symm
      rcases List.mem_cons.mp hw with h | hw
      · exact hwb h
      obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hw
      have heq : u :: b :: (r₁ ++ w :: r₂) = (u :: b :: r₁) ++ w :: r₂ := by simp
      rw [heq] at hnd hu hv hF hlen
      exact no_shortcut hnd hu hv hF hlen (by simp) huw
    · rcases edges_two h2 hub huw (Ne.symm hwb) e he hue with rfl | rfl
      · rw [List.singleton_append, pedges_cons_cons]
        exact List.mem_cons_of_mem _ (by simp)
      · rw [List.singleton_append, pedges_cons_cons]
        exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)

lemma claim1_pair {F : Finset (Sym2 V)} (hc : Ctx F) {u v : V} (huv : u ≠ v) (hu : Low F u)
    (hv : Low F v)
    (hmin : ∀ a b, a ≠ b → Low F a → Low F b → (gr F).dist u v ≤ (gr F).dist a b) : False := by
  obtain ⟨p, hnd, hpu, hpv, hpF, hlen⟩ := exists_shortest (hc.conn hu.1 hv.1)
  obtain ⟨fu, hfu1, hfu2, hfu3⟩ := front_ext hc hnd hpu hpv hpF hlen huv hu.2
  obtain ⟨fv, hfv1, hfv2, hfv3⟩ := front_ext hc (List.nodup_reverse.mpr hnd)
    (by rw [List.head?_reverse]; exact hpv) (by rw [List.getLast?_reverse]; exact hpu)
    (fun e he => hpF e (by rw [pedges_reverse] at he; exact List.mem_reverse.mp he))
    (by rw [List.length_reverse, hlen, SimpleGraph.dist_comm]) (Ne.symm huv) hv.2
  have hp2 := two_le_length hpu hpv huv
  have hup : u ∈ p := List.mem_of_mem_head? hpu
  have hvp : v ∈ p := List.mem_of_mem_getLast? hpv
  by_cases hcyc : ∃ w, fu = [w] ∧ fv = [w]
  · obtain ⟨w, rfl, rfl⟩ := hcyc
    obtain ⟨hwp, hwu⟩ := hfu2 w List.mem_cons_self
    obtain ⟨-, hwv⟩ := hfv2 w List.mem_cons_self
    have hwu' : w ≠ u := fun h => hwp (h ▸ hup)
    have hwv' : w ≠ v := fun h => hwp (h ▸ hvp)
    have hd2 := dist_le_of_list (F := F) (p := [u, w, v]) (u := u) (v := v)
      (by simp [huv, Ne.symm hwu', hwv']) rfl rfl (by
        intro e he
        simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with rfl | rfl
        · rwa [Sym2.eq_swap]
        · exact hwv)
    simp only [List.length_cons, List.length_nil] at hd2
    rcases (by omega : p.length = 2 ∨ p.length = 3) with h2 | h3
    · obtain rfl := list_two h2 hpu hpv
      refine case_C3 hc huv (Ne.symm hwu') (Ne.symm hwv') (hpF _ (by simp))
        (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) (fun e he hue => ?_) (fun e he hve => ?_)
      · have := hfu3 e he hue
        simp only [List.singleton_append, pedges_cons_cons, pedges_single, List.mem_cons,
          List.not_mem_nil, or_false] at this
        rcases this with h | h
        · right; rw [h, Sym2.eq_swap]
        · left; exact h
      · have := hfv3 e he hve
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.singleton_append, pedges_cons_cons, pedges_single, List.mem_cons,
          List.not_mem_nil, or_false] at this
        rcases this with h | h
        · right; rw [h, Sym2.eq_swap]
        · left; rw [h, Sym2.eq_swap]
    · obtain ⟨m, rfl⟩ := list_three h3 hpu hpv
      obtain ⟨⟨hum, -⟩, hmv⟩ : (u ≠ m ∧ u ≠ v) ∧ m ≠ v := by simpa using hnd
      obtain ⟨-, hwm, -⟩ : w ≠ u ∧ w ≠ m ∧ w ≠ v := by simpa using hwp
      refine case_C4 hc hum huv (Ne.symm hwu') hmv (Ne.symm hwm) (Ne.symm hwv')
        (hpF _ (by simp)) (hpF _ (by simp)) (by rwa [Sym2.eq_swap]) hwu
        (fun e he hue => ?_) (fun e he hve => ?_) (fun a b hab ha hb => ?_)
      · have := hfu3 e he hue
        simp only [List.singleton_append, pedges_cons_cons, pedges_single, List.mem_cons,
          List.not_mem_nil, or_false] at this
        rcases this with h | h | h
        · right; exact h
        · left; exact h
        · exact absurd (h ▸ hue) (not_mem_mk hum huv)
      · have := hfv3 e he hve
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.singleton_append, pedges_cons_cons, pedges_single, List.mem_cons,
          List.not_mem_nil, or_false] at this
        rcases this with h | h | h
        · right; rw [h, Sym2.eq_swap]
        · left; rw [h, Sym2.eq_swap]
        · exact absurd (h ▸ hve) (not_mem_mk (Ne.symm hmv) (Ne.symm huv))
      · have hne := hc.ne_of_mem hab
        have h1 := hmin a b hne ⟨mem_vs.mpr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩
          ⟨mem_vs.mpr ⟨_, hab, Sym2.mem_mk_right _ _⟩, hb⟩
        have h2 := dist_le_of_list (F := F) (p := [a, b]) (u := a) (v := b) (by simp [hne]) rfl rfl (by
          intro e he
          simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil,
            or_false] at he
          rw [he]; exact hab)
        simp only [List.length_cons, List.length_nil] at h2 hlen
        omega
  · push Not at hcyc
    have hLnd : (fu ++ p ++ fv.reverse).Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨nodup_le_one hfu1, hnd, fun a ha b hb hab => (hfu2 a ha).1 (hab ▸ hb)⟩,
        List.nodup_reverse.mpr (nodup_le_one hfv1), fun a ha b hb hab => ?_⟩
      rw [List.mem_reverse] at hb
      rw [← hab] at hb
      rcases List.mem_append.mp ha with ha | ha
      · exact hcyc a (eq_single_of_mem hfu1 ha) (eq_single_of_mem hfv1 hb)
      · exact (hfv2 a hb).1 (List.mem_reverse.mpr ha)
    have hLF : ∀ e ∈ pedges (fu ++ p ++ fv.reverse), e ∈ F := by
      intro e he
      have hrev : fu ++ p ++ fv.reverse = (fv ++ (fu ++ p).reverse).reverse := by simp
      rw [hrev, pedges_reverse, List.mem_reverse] at he
      refine front_edges (l := (fu ++ p).reverse) (h := v)
        (by simp [List.head?_reverse, List.getLast?_append, hpv]) hfv1
        (fun t ht => (hfv2 t ht).2) (fun e he => ?_) e he
      rw [pedges_reverse, List.mem_reverse] at he
      exact front_edges hpu hfu1 (fun t ht => (hfu2 t ht).2) hpF e he
    refine kill_two hc ⟨hLnd, by simp only [List.length_append, List.length_reverse]; omega⟩
      hLF huv hu.1 hv.1 (fun e he hue => pedges_prefix _ _ (hfu3 e he hue)) (fun e he hve => ?_)
    have := pedges_prefix _ fu.reverse (hfv3 e he hve)
    have hrev : fv ++ p.reverse ++ fu.reverse = (fu ++ p ++ fv.reverse).reverse := by simp
    rw [hrev, pedges_reverse, List.mem_reverse] at this
    exact this

/-- **Claim 1.** A minimal counterexample does not have two distinct vertices of degree at most
2. -/
theorem claim1 {F : Finset (Sym2 V)} (hc : Ctx F) {a b : V} (hab : a ≠ b) (ha : Low F a)
    (hb : Low F b) : False := by
  classical
  have hex : ∃ d, ∃ u v, u ≠ v ∧ Low F u ∧ Low F v ∧ (gr F).dist u v = d :=
    ⟨_, a, b, hab, ha, hb, rfl⟩
  obtain ⟨u, v, huv, hu, hv, hd⟩ := Nat.find_spec hex
  refine claim1_pair hc huv hu hv fun x y hxy hx hy => ?_
  rw [hd]
  exact Nat.find_min' hex ⟨x, y, hxy, hx, hy, rfl⟩

end LeanAportes.GallaiTwoDegenerate

end
