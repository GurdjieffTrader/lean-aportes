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

public import Mathlib
public import LeanAportes.BigCliques.Parts

/-!
# States with the fewest edges inside the parts

In a state with the fewest edges inside the parts, the uncoloured vertex has exactly three neighbours in
its own part, and by Brooks' theorem its component there is a `K₄`, called active. Any of the four
vertices can play the part of the uncoloured vertex. Moving one of them to another part where it has
three neighbours gives another such state.
-/

@[expose] public section

open Finset

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of ordered pairs of neighbours in the same part, without `v`. -/
def sig (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Fin 4) (v : V) : ℕ :=
  #((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2 ∧ e.1 ≠ v ∧ e.2 ≠ v)

/-- Number of ordered pairs of neighbours in the same part. -/
def tot (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Fin 4) : ℕ :=
  #((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2)

/-- A state with the fewest edges inside the parts, in which `v` has degree 3 in its own part. -/
structure Good (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Fin 4) (v : V) : Prop where
  state : IsState G p v
  min : ∀ p' v', IsState G p' v' → sig G p v ≤ sig G p' v'
  three : #(nb G p v (p v)) = 3

lemma tot_eq (p : V → Fin 4) (v : V) : tot G p = sig G p v + 2 * #(nb G p v (p v)) := by
  have h1 : #((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2 ∧ e.1 = v)
      = #(nb G p v (p v)) := by
    refine card_bij (fun e _ => e.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨g1, g2, rfl⟩ := h
      exact mem_nb.2 ⟨g1, g2.symm⟩
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' hb
      simp only [mem_filter, mem_univ, true_and] at h h'
      simp only at hb
      rw [h.2.2, h'.2.2, hb]
    · intro b hb
      obtain ⟨g1, g2⟩ := mem_nb.1 hb
      exact ⟨(v, b), by simp [g1, g2], rfl⟩
  have h2 : #((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2 ∧ e.2 = v)
      = #(nb G p v (p v)) := by
    refine card_bij (fun e _ => e.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨g1, g2, rfl⟩ := h
      exact mem_nb.2 ⟨g1.symm, g2⟩
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' hb
      simp only [mem_filter, mem_univ, true_and] at h h'
      simp only at hb
      rw [h.2.2, h'.2.2, hb]
    · intro b hb
      obtain ⟨g1, g2⟩ := mem_nb.1 hb
      exact ⟨(b, v), by simp [g1.symm, g2], rfl⟩
  have hsplit : ((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2)
      = ((univ : Finset (V × V)).filter
          fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2 ∧ e.1 ≠ v ∧ e.2 ≠ v)
        ∪ (((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2 ∧ e.1 = v)
        ∪ ((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2 ∧ p e.1 = p e.2 ∧ e.2 = v)) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  unfold tot
  rw [hsplit, card_union_of_disjoint, card_union_of_disjoint, h1, h2]
  · unfold sig; ring
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h h'
    simp only [mem_filter, mem_univ, true_and] at h h'
    exact h.1.ne (h.2.2.trans h'.2.2.symm)
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h h'
    simp only [mem_filter, mem_univ, true_and, mem_union] at h h'
    rcases h' with h' | h'
    · exact h.2.2.1 h'.2.2
    · exact h.2.2.2 h'.2.2

lemma sig_congr {p p' : V → Fin 4} {v : V} (h : ∀ a, a ≠ v → p' a = p a) :
    sig G p' v = sig G p v := by
  unfold sig
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; rw [h a h3, h b h4] at h2; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, ?_, h3, h4⟩; rw [h a h3, h b h4]; exact h2

omit [Fintype V] [DecidableRel G.Adj] in
lemma IsState.update {p : V → Fin 4} {v : V} (hs : IsState G p v) (i : Fin 4) :
    IsState G (Function.update p v i) v := by
  intro j
  obtain ⟨c, hc⟩ := hs j
  refine ⟨c, fun a b ha hb hav hbv hab => ?_⟩
  rw [Function.update_of_ne hav] at ha
  rw [Function.update_of_ne hbv] at hb
  exact hc a b ha hb hav hbv hab

lemma nb_update (p : V → Fin 4) (v : V) (i j : Fin 4) :
    nb G (Function.update p v i) v j = nb G p v j := by
  ext a
  simp only [mem_nb]
  refine and_congr_right fun h => ?_
  rw [Function.update_of_ne h.ne']

/-- Moving the uncoloured vertex to a part where it has three neighbours gives another minimal state. -/
lemma Good.move {p : V → Fin 4} {v : V} (h : Good G p v) {i : Fin 4} (hi : #(nb G p v i) = 3) :
    Good G (Function.update p v i) v where
  state := h.state.update i
  min p' v' h' := by
    rw [sig_congr (p := p) (fun a ha => Function.update_of_ne ha _ _)]; exact h.min p' v' h'
  three := by rw [Function.update_self, nb_update]; exact hi

/-- A neighbour in the same part can take the place of the uncoloured vertex. -/
lemma Good.shift (hG : ¬ G.Colorable 12) {p : V → Fin 4} {v w : V} (h : Good G p v)
    (hvw : G.Adj v w) (hp : p w = p v) : Good G p w := by
  obtain ⟨c, hc⟩ := h.state (p v)
  have hwn : w ∈ nb G p v (p v) := mem_nb.2 ⟨hvw, hp⟩
  -- no other neighbour of `v` has the colour of `w`
  have huniq : ∀ b, p b = p v → G.Adj v b → b ≠ w → c b ≠ c w := by
    intro b hb hvb hbw heq
    have hS : #((nb G p v (p v)).erase w) ≤ 2 := by rw [card_erase_of_mem hwn, h.three]
    obtain ⟨k, hk⟩ := exists_color (c := c) hS
    refine not_free hG h.state hc k fun x hx => ?_
    by_cases hxw : x = w
    · subst hxw; rw [← heq]; exact hk b (mem_erase.2 ⟨hbw, mem_nb.2 ⟨hvb, hb⟩⟩)
    · exact hk x (mem_erase.2 ⟨hxw, hx⟩)
  have hst : IsState G p w := by
    intro j
    by_cases hj : j = p v
    · subst hj
      refine ⟨Function.update c v (c w), fun a b ha hb haw hbw hab => ?_⟩
      by_cases hav : a = v
      · subst hav
        rw [Function.update_self, Function.update_of_ne hab.ne']
        exact (huniq b hb hab hbw).symm
      · by_cases hbv : b = v
        · subst hbv
          rw [Function.update_self, Function.update_of_ne hav]
          exact huniq a ha hab.symm haw
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hc a b ha hb hav hbv hab
    · obtain ⟨c', hc'⟩ := h.state j
      exact ⟨c', fun a b ha hb _ _ hab => hc' a b ha hb (fun e => hj (by rw [← ha, e]))
        (fun e => hj (by rw [← hb, e])) hab⟩
  have h1 := tot_eq (G := G) p v
  have h2 := tot_eq (G := G) p w
  have h3 := h.min p w hst
  have h4 := three_le hG hst (p w)
  have h5 := h.three
  refine ⟨hst, fun p' v' h' => ?_, by omega⟩
  have := h.min p' v' h'
  omega

/-- If there is a state, there is a minimal one. -/
lemma exists_good (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p₀ : V → Fin 4} {v₀ : V}
    (h₀ : IsState G p₀ v₀) : ∃ p v, Good G p v := by
  classical
  obtain ⟨⟨p, v⟩, hpv, hmin⟩ := exists_min_image
    ((univ : Finset ((V → Fin 4) × V)).filter fun x => IsState G x.1 x.2)
    (fun x => sig G x.1 x.2) ⟨(p₀, v₀), by simpa using h₀⟩
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hpv hmin
  have h0 := three_le hG hpv 0
  have h1 := three_le hG hpv 1
  have h2 := three_le hG hpv 2
  have h3 := three_le hG hpv 3
  have hs := sum_nb (G := G) p v
  have hv := hd v
  obtain ⟨i, hi⟩ : ∃ i, #(nb G p v i) = 3 := by
    by_cases a0 : #(nb G p v 0) = 3
    · exact ⟨0, a0⟩
    by_cases a1 : #(nb G p v 1) = 3
    · exact ⟨1, a1⟩
    exact ⟨2, by omega⟩
  refine ⟨Function.update p v i, v, hpv.update i, fun p' v' h' => ?_, ?_⟩
  · rw [sig_congr (p := p) (fun a ha => Function.update_of_ne ha _ _)]; exact hmin p' v' h'
  · rw [Function.update_self, nb_update]; exact hi

/-- Brooks' theorem for degree 3. -/
def Brooks3 (V : Type*) [Fintype V] : Prop :=
  ∀ H : SimpleGraph V, (∀ v, (H.neighborSet v).ncard ≤ 3) → ¬ H.Colorable 3 →
    ∃ K : Finset V, #K = 4 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b

/-- The component of the uncoloured vertex in its part is a `K₄`, the active one. -/
lemma Good.active (hB : Brooks3 V) (hG : ¬ G.Colorable 12) {p : V → Fin 4} {v : V}
    (h : Good G p v) : ∃ A, v ∈ A ∧ Full G p (p v) A 4 ∧ ∀ a ∈ A, Good G p a := by
  classical
  let R : V → V → Prop := fun a b => G.Adj a b ∧ p b = p v
  let C : Set V := {a | Relation.ReflTransGen R v a}
  have hC : ∀ a ∈ C, Good G p a ∧ p a = p v := by
    intro a ha
    induction ha with
    | refl => exact ⟨h, rfl⟩
    | tail _ hbc ih => exact ⟨ih.1.shift hG hbc.1 (hbc.2.trans ih.2.symm), hbc.2⟩
  have hCc : ∀ a ∈ C, ∀ b, p b = p v → G.Adj a b → b ∈ C := fun a ha b hb hab =>
    Relation.ReflTransGen.tail ha ⟨hab, hb⟩
  let H : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ∈ C ∧ b ∈ C
      symm := ⟨fun a b hab => ⟨hab.1.symm, hab.2.2, hab.2.1⟩⟩
      loopless := ⟨fun a ha => ha.1.ne rfl⟩ }
  have hdeg : ∀ a, (H.neighborSet a).ncard ≤ 3 := by
    intro a
    by_cases ha : a ∈ C
    · have hsub : H.neighborSet a ⊆ (nb G p a (p a) : Set V) := by
        intro b hb
        have hb' : G.Adj a b ∧ a ∈ C ∧ b ∈ C := hb
        exact mem_coe.2 (mem_nb.2 ⟨hb'.1, (hC b hb'.2.2).2.trans (hC a ha).2.symm⟩)
      refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset, (hC a ha).1.three]
    · have : H.neighborSet a = ∅ := by
        ext b; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        exact fun hb => ha hb.2.1
      rw [this]; simp
  have hncol : ¬ H.Colorable 3 := by
    rintro ⟨f⟩
    apply hG
    apply glue p
    intro i
    obtain ⟨c, hc⟩ := h.state i
    refine ⟨fun a => if a ∈ C then f a else c a, fun a b ha hb hab => ?_⟩
    by_cases haC : a ∈ C
    · have hbC := hCc a haC b (hb.trans (ha.symm.trans (hC a haC).2)) hab
      simp only [haC, hbC, ite_true]
      exact f.valid ⟨hab, haC, hbC⟩
    · have hbC : b ∉ C := fun hbC =>
        haC (hCc b hbC a (ha.trans (hb.symm.trans (hC b hbC).2)) hab.symm)
      simp only [haC, hbC, ite_false]
      have hvC : v ∈ C := Relation.ReflTransGen.refl
      exact hc a b ha hb (fun e => haC (e ▸ hvC)) (fun e => hbC (e ▸ hvC)) hab
  obtain ⟨K, hK, hKc⟩ := hB H hdeg hncol
  have hKC : ∀ a ∈ K, a ∈ C := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < #K) a
    exact (hKc a ha b hb hba.symm).2.1
  have hKn : ∀ a ∈ K, nb G p a (p a) = K.erase a := by
    intro a ha
    refine (eq_of_subset_of_card_le (fun b hb => ?_) ?_).symm
    · have hb' := hKc a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
      exact mem_nb.2 ⟨hb'.1, (hC b hb'.2.2).2.trans (hC a hb'.2.1).2.symm⟩
    · rw [(hC a (hKC a ha)).1.three, card_erase_of_mem ha, hK]
  have hclosed : ∀ a ∈ K, ∀ b, p b = p v → G.Adj a b → b ∈ K := by
    intro a ha b hb hab
    have : b ∈ nb G p a (p a) := mem_nb.2 ⟨hab, hb.trans (hC a (hKC a ha)).2.symm⟩
    rw [hKn a ha] at this
    exact mem_of_mem_erase this
  have hvK : v ∈ K := by
    obtain ⟨a, ha⟩ : K.Nonempty := card_pos.1 (by omega)
    have key : ∀ x, Relation.ReflTransGen R v x → x ∈ K → v ∈ K := by
      intro x hx
      induction hx with
      | refl => exact id
      | @tail b c hb hbc ih => exact fun hcK => ih (hclosed c hcK b (hC b hb).2 hbc.1.symm)
    exact key a (hKC a ha) ha
  exact ⟨K, hvK, ⟨hK, fun a ha b hb hab => (hKc a ha b hb hab).1,
    fun a ha => (hC a (hKC a ha)).2, hclosed⟩, fun a ha => (hC a (hKC a ha)).1⟩

/-- Target of a move: the three neighbours of `u` in part `i` form an isolated triangle, which becomes
active when `u` enters. -/
lemma Good.target (hB : Brooks3 V) (hG : ¬ G.Colorable 12) {p : V → Fin 4} {u : V}
    (h : Good G p u) {i : Fin 4} (hi : p u ≠ i) (h3 : #(nb G p u i) = 3) :
    Full G p i (nb G p u i) 3 ∧ Full G (Function.update p u i) i (insert u (nb G p u i)) 4 ∧
      ∀ a ∈ insert u (nb G p u i), Good G (Function.update p u i) a := by
  obtain ⟨A, huA, hA, hAg⟩ := (h.move h3).active hB hG
  rw [Function.update_self] at hA
  have hAe : A.erase u = nb G p u i := by
    refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · have hbu := ne_of_mem_erase hb
      have hb' := mem_of_mem_erase hb
      have := hA.part b hb'
      rw [Function.update_of_ne hbu] at this
      exact mem_nb.2 ⟨hA.clique u huA b hb' hbu.symm, this⟩
    · rw [h3, card_erase_of_mem huA, hA.card]
  have hAi : insert u (nb G p u i) = A := by rw [← hAe, insert_erase huA]
  rw [hAi]
  refine ⟨⟨h3, ?_, fun a ha => (mem_nb.1 ha).2, ?_⟩, hA, hAg⟩
  · intro a ha b hb hab
    rw [← hAe] at ha hb
    exact hA.clique a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
  · intro a ha b hb hab
    rw [← hAe] at ha ⊢
    have hbu : b ≠ u := fun e => hi (e ▸ hb)
    exact mem_erase.2 ⟨hbu, hA.closed a (mem_of_mem_erase ha) b
      (by rw [Function.update_of_ne hbu]; exact hb) hab⟩

end BigCliques

end
