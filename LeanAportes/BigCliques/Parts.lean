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

/-!
# Four parts with three colours each

`G` has maximum degree at most 13 and no colouring with 12 colours. A state is a map `p : V → Fin 4` and
a vertex `v` such that every part, without `v`, has a proper colouring with three colours. This is a
Mozhan partition as in Section 2 of Cranston and Rabern, with `v` the uncoloured vertex. A set is
`Full` if it is a clique and a connected component of its part.
-/

@[expose] public section

open Finset

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `c` is a proper colouring of part `i` of `p` without the vertex `v`. -/
def Proper (G : SimpleGraph V) (p : V → Fin 4) (v : V) (i : Fin 4) (c : V → Fin 3) : Prop :=
  ∀ a b, p a = i → p b = i → a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b

/-- Every part of `p`, without `v`, has a proper colouring with three colours. -/
def IsState (G : SimpleGraph V) (p : V → Fin 4) (v : V) : Prop :=
  ∀ i, ∃ c, Proper G p v i c

/-- Neighbours of `v` in part `i`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Fin 4) (v : V) (i : Fin 4) : Finset V :=
  (G.neighborFinset v).filter (fun a => p a = i)

omit [DecidableEq V] in
lemma mem_nb {p : V → Fin 4} {v a : V} {i : Fin 4} :
    a ∈ nb G p v i ↔ G.Adj v a ∧ p a = i := by
  simp [nb]

/-- `T` is a clique of `n` vertices and has no neighbours in the rest of part `i`. -/
structure Full (G : SimpleGraph V) (p : V → Fin 4) (i : Fin 4) (T : Finset V) (n : ℕ) : Prop where
  card : #T = n
  clique : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b
  part : ∀ a ∈ T, p a = i
  closed : ∀ a ∈ T, ∀ b, p b = i → G.Adj a b → b ∈ T

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma glue (p : V → Fin 4)
    (h : ∀ i, ∃ c : V → Fin 3, ∀ a b, p a = i → p b = i → G.Adj a b → c a ≠ c b) :
    G.Colorable 12 := by
  choose c hc using h
  have C : G.Coloring (Fin 4 × Fin 3) :=
    SimpleGraph.Coloring.mk (fun a => (p a, c (p a) a)) (by
      intro a b hab he
      have h1 : p a = p b := congrArg Prod.fst he
      have h2 : c (p a) a = c (p b) b := congrArg Prod.snd he
      rw [← h1] at h2
      exact hc (p a) a b rfl h1.symm hab h2)
  simpa using C.colorable

lemma not_free (hG : ¬ G.Colorable 12) {p : V → Fin 4} {v : V} (hs : IsState G p v) {i : Fin 4}
    {c : V → Fin 3} (hc : Proper G p v i c) (k : Fin 3) (hk : ∀ b ∈ nb G p v i, c b ≠ k) :
    False := by
  apply hG
  apply glue (Function.update p v i)
  intro j
  by_cases hj : j = i
  · subst hj
    refine ⟨Function.update c v k, fun a b ha hb hab => ?_⟩
    by_cases hav : a = v
    · subst hav
      have hba : b ≠ a := hab.ne'
      rw [Function.update_of_ne hba] at hb
      rw [Function.update_self, Function.update_of_ne hba]
      exact (hk b (mem_nb.2 ⟨hab, hb⟩)).symm
    · rw [Function.update_of_ne hav] at ha
      by_cases hbv : b = v
      · subst hbv
        rw [Function.update_self, Function.update_of_ne hav]
        exact hk a (mem_nb.2 ⟨hab.symm, ha⟩)
      · rw [Function.update_of_ne hbv] at hb
        rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hc a b ha hb hav hbv hab
  · obtain ⟨c', hc'⟩ := hs j
    refine ⟨c', fun a b ha hb hab => ?_⟩
    have hav : a ≠ v := by
      rintro rfl; rw [Function.update_self] at ha; exact hj ha.symm
    have hbv : b ≠ v := by
      rintro rfl; rw [Function.update_self] at hb; exact hj hb.symm
    rw [Function.update_of_ne hav] at ha
    rw [Function.update_of_ne hbv] at hb
    exact hc' a b ha hb hav hbv hab

omit [Fintype V] [DecidableEq V] in
lemma exists_color {c : V → Fin 3} {S : Finset V} (hS : #S ≤ 2) : ∃ k, ∀ b ∈ S, c b ≠ k := by
  classical
  have h : #(S.image c) < #(univ : Finset (Fin 3)) := by
    have := card_image_le (s := S) (f := c)
    simp only [card_univ, Fintype.card_fin]; omega
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨k, fun b hb he => hk (mem_image.2 ⟨b, hb, he⟩)⟩

lemma three_le (hG : ¬ G.Colorable 12) {p : V → Fin 4} {v : V} (hs : IsState G p v) (i : Fin 4) :
    3 ≤ #(nb G p v i) := by
  by_contra h
  obtain ⟨c, hc⟩ := hs i
  obtain ⟨k, hk⟩ := exists_color (c := c) (S := nb G p v i) (by omega)
  exact not_free hG hs hc k hk

omit [DecidableEq V] in
lemma sum_nb (p : V → Fin 4) (v : V) :
    #(nb G p v 0) + #(nb G p v 1) + #(nb G p v 2) + #(nb G p v 3) = G.degree v := by
  have := card_eq_sum_card_fiberwise (f := p) (s := G.neighborFinset v) (t := univ)
    (fun _ _ => by simp)
  rw [Fin.sum_univ_four] at this
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this]; rfl

lemma le_four (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p : V → Fin 4} {v : V}
    (hs : IsState G p v) (i : Fin 4) : #(nb G p v i) ≤ 4 := by
  have h0 := three_le hG hs 0
  have h1 := three_le hG hs 1
  have h2 := three_le hG hs 2
  have h3 := three_le hG hs 3
  have := sum_nb (G := G) p v
  have := hd v
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- The colours of an isolated triangle can be permuted so that the colour of `z` becomes free. -/
lemma recolor {p : V → Fin 4} {v : V} (hs : IsState G p v) {i : Fin 4} {T : Finset V}
    (hT : Full G p i T 3) (hvi : p v ≠ i) {z : V} (hz : z ∈ T) (hO : #(nb G p v i \ T) ≤ 2) :
    ∃ c : V → Fin 3, ∃ k, Proper G p v i c ∧ ∀ b, p b = i → G.Adj v b → b ≠ z → c b ≠ k := by
  obtain ⟨c, hc⟩ := hs i
  obtain ⟨k, hk⟩ := exists_color (c := c) hO
  have hv : ∀ a ∈ T, a ≠ v := fun a ha h => hvi (h ▸ hT.part a ha)
  refine ⟨fun a => if a ∈ T then Equiv.swap (c z) k (c a) else c a, k, ?_, ?_⟩
  · intro a b ha hb hav hbv hab
    by_cases haT : a ∈ T
    · have hbT := hT.closed a haT b hb hab
      simp only [haT, hbT, ite_true]
      exact fun h => hc a b ha hb hav hbv hab ((Equiv.swap (c z) k).injective h)
    · have hbT : b ∉ T := fun h => haT (hT.closed b h a ha hab.symm)
      simp only [haT, hbT, ite_false]
      exact hc a b ha hb hav hbv hab
  · intro b hb hvb hbz
    by_cases hbT : b ∈ T
    · simp only [hbT, ite_true]
      intro h
      have h' : Equiv.swap (c z) k (c b) = Equiv.swap (c z) k (c z) := by
        rw [h, Equiv.swap_apply_left]
      exact hc b z hb (hT.part z hz) (hv b hbT) (hv z hz) (hT.clique b hbT z hz hbz)
        ((Equiv.swap (c z) k).injective h')
    · simp only [hbT, ite_false]
      exact hk b (mem_sdiff.2 ⟨mem_nb.2 ⟨hvb, hb⟩, hbT⟩)

/-- Lemma 6 (a) of Cranston and Rabern: an uncoloured vertex with two neighbours in an isolated
triangle of another part is adjacent to all of it. -/
lemma triangle (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p : V → Fin 4} {v : V}
    (hs : IsState G p v) {i : Fin 4} {T : Finset V} (hT : Full G p i T 3) (hvi : p v ≠ i)
    (h2 : 2 ≤ #(T.filter (G.Adj v))) : ∀ a ∈ T, G.Adj v a := by
  by_contra h
  push Not at h
  obtain ⟨z, hz, hvz⟩ := h
  have hle := le_four hG hd hs i
  have hsub : T.filter (G.Adj v) ⊆ nb G p v i := fun a ha =>
    mem_nb.2 ⟨(mem_filter.1 ha).2, hT.part a (mem_filter.1 ha).1⟩
  have hO : #(nb G p v i \ T) ≤ 2 := by
    have h1 : nb G p v i \ T ⊆ nb G p v i \ T.filter (G.Adj v) :=
      sdiff_subset_sdiff le_rfl (filter_subset _ _)
    have := card_le_card h1
    rw [card_sdiff_of_subset hsub] at this
    omega
  obtain ⟨c, k, hc, hk⟩ := recolor hs hT hvi hz hO
  exact not_free hG hs hc k fun b hb =>
    hk b (mem_nb.1 hb).2 (mem_nb.1 hb).1 (fun h => hvz (h ▸ (mem_nb.1 hb).1))

lemma outer_le (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p : V → Fin 4} {v : V}
    (hs : IsState G p v) {i : Fin 4} {T : Finset V} (hT : Full G p i T 3)
    (hadj : ∀ a ∈ T, G.Adj v a) : #(nb G p v i \ T) ≤ 1 := by
  have hle := le_four hG hd hs i
  have hsub : T ⊆ nb G p v i := fun a ha => mem_nb.2 ⟨hadj a ha, hT.part a ha⟩
  rw [card_sdiff_of_subset hsub, hT.card]
  omega

/-- Swap: `v` enters the part of the triangle and `w` leaves it. -/
lemma swap_state (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p : V → Fin 4} {v : V}
    (hs : IsState G p v) {i : Fin 4} {T : Finset V} (hT : Full G p i T 3) (hvi : p v ≠ i)
    (hadj : ∀ a ∈ T, G.Adj v a) {w : V} (hw : w ∈ T) :
    IsState G (Function.update p v i) w := by
  intro j
  by_cases hj : j = i
  · subst hj
    obtain ⟨c, k, hc, hk⟩ := recolor hs hT hvi hw
      ((outer_le hG hd hs hT hadj).trans (by norm_num))
    refine ⟨Function.update c v k, fun a b ha hb haw hbw hab => ?_⟩
    by_cases hav : a = v
    · subst hav
      have hba : b ≠ a := hab.ne'
      rw [Function.update_of_ne hba] at hb
      rw [Function.update_self, Function.update_of_ne hba]
      exact (hk b hb hab hbw).symm
    · rw [Function.update_of_ne hav] at ha
      by_cases hbv : b = v
      · subst hbv
        rw [Function.update_self, Function.update_of_ne hav]
        exact hk a ha hab.symm haw
      · rw [Function.update_of_ne hbv] at hb
        rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hc a b ha hb hav hbv hab
  · obtain ⟨c', hc'⟩ := hs j
    refine ⟨c', fun a b ha hb _ _ hab => ?_⟩
    have hav : a ≠ v := by
      rintro rfl; rw [Function.update_self] at ha; exact hj ha.symm
    have hbv : b ≠ v := by
      rintro rfl; rw [Function.update_self] at hb; exact hj hb.symm
    rw [Function.update_of_ne hav] at ha
    rw [Function.update_of_ne hbv] at hb
    exact hc' a b ha hb hav hbv hab

omit [Fintype V] [DecidableRel G.Adj] in
/-- Taking `u` out of the active `K₄` leaves an isolated triangle. -/
lemma Full.erase {p : V → Fin 4} {j i : Fin 4} {A : Finset V} (hA : Full G p j A 4) {u : V}
    (hu : u ∈ A) (hij : i ≠ j) : Full G (Function.update p u i) j (A.erase u) 3 where
  card := by rw [card_erase_of_mem hu, hA.card]
  clique a ha b hb hab := hA.clique a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
  part a ha := by
    rw [Function.update_of_ne (ne_of_mem_erase ha)]; exact hA.part a (mem_of_mem_erase ha)
  closed a ha b hb hab := by
    have hbu : b ≠ u := by
      rintro rfl; rw [Function.update_self] at hb; exact hij hb
    rw [Function.update_of_ne hbu] at hb
    exact mem_erase.2 ⟨hbu, hA.closed a (mem_of_mem_erase ha) b hb hab⟩

/-- Lemma 6 (b) of Cranston and Rabern. -/
lemma joined_of_two (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p : V → Fin 4}
    {i j : Fin 4} (hij : i ≠ j) {A T : Finset V} (hA : Full G p j A 4) (hT : Full G p i T 3)
    {u w : V} (hu : u ∈ A) (hs : IsState G p u) (hw : w ∈ T)
    (h1 : 2 ≤ #(T.filter (G.Adj u))) (h2 : 2 ≤ #((A.erase u).filter (G.Adj w))) :
    ∀ a ∈ A, G.Adj w a := by
  have hui : p u ≠ i := by rw [hA.part u hu]; exact hij.symm
  have hadj := triangle hG hd hs hT hui h1
  have hq := swap_state hG hd hs hT hui hadj hw
  have hwu : w ≠ u := fun h => hui (h ▸ hT.part w hw)
  have hqw : Function.update p u i w ≠ j := by
    rw [Function.update_of_ne hwu, hT.part w hw]; exact hij
  have h3 := triangle hG hd hq (hA.erase hu hij) hqw h2
  intro a ha
  by_cases hau : a = u
  · subst hau; exact (hadj w hw).symm
  · exact h3 a (mem_erase.2 ⟨hau, ha⟩)

end BigCliques

end
