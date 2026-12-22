/-
Copyright 2026 The Formal Conjectures Authors.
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

@[expose] public section

/-! `Digraph.IsTournament` is copied verbatim from google-deepmind/formal-conjectures (commit
d0b02dda0), FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean. The definitions
`MonoReachable` and `HasRainbowTriangle` and the statement `sands_sauer_woodrow.variants.shen` are
copied verbatim from FormalConjectures/Other/SandsSauerWoodrow.lean at the same commit, without the
`@[category]` attribute.

* [Sh88] Shen Minggang, *On monochromatic paths in m-coloured tournaments*, J. Combin. Theory
  Ser. B 45 (1988), pp. 108--111. -/

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def Digraph.IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- A rainbow directed triangle: a directed $3$-cycle whose arcs have three distinct colours. -/
def HasRainbowTriangle (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    c x y ≠ c y z ∧ c y z ≠ c z x ∧ c z x ≠ c x y

/-- The step that uses the triangles. Suppose `u` does not reach `v`, `v` does not reach `p` and some
path of colour `d` goes from `u` to `p`. No arc between `v` and that path has colour `d`, so, as no
triangle is rainbow, all of them have the same colour. In particular `v → u` and `p → v` do. -/
lemma colour_const (G : Digraph V) (c : V → V → C) (hG : G.IsTournament)
    (hcyc : ¬ HasRainbowTriangle G c)
    (htrans : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ c x y ≠ c y z ∧ c y z ≠ c x z ∧
      c x z ≠ c x y) {u v p : V} (huv : ¬ MonoReachable G c u v) (hvp : ¬ MonoReachable G c v p)
    (hup : MonoReachable G c u p) : G.Adj v u ∧ G.Adj p v ∧ c v u = c p v := by
  classical
  obtain ⟨d, hd⟩ := hup
  have irr := hG.1
  have tot : ∀ x, x ≠ v → (G.Adj v x ∧ ¬ G.Adj x v) ∨ (¬ G.Adj v x ∧ G.Adj x v) :=
    fun x hx => by have := hG.2 v x hx.symm; tauto
  have hne : ∀ x, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = d) u x → x ≠ v := by
    rintro x hx rfl
    exact huv ⟨d, hx⟩
  set e : V → C := fun x => if G.Adj v x then c v x else c x v with he
  have hed : ∀ x, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = d) u x →
      Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = d) x p → e x ≠ d := by
    intro x hux hxp hx
    rcases tot x (hne x hux) with h | h
    · exact hvp ⟨d, hxp.head ⟨h.1, by simpa [he, h.1] using hx⟩⟩
    · exact huv ⟨d, hux.tail ⟨h.2, by simpa [he, h.1] using hx⟩⟩
  have key : ∀ x, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = d) u x →
      Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = d) x p → e x = e u := by
    intro x hux
    induction hux with
    | refl => exact fun _ => rfl
    | @tail y x huy hyx ih =>
      intro hxp
      have hyp : Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = d) y p :=
        Relation.ReflTransGen.head (r := fun a b ↦ G.Adj a b ∧ c a b = d) hyx hxp
      rw [← ih hyp]
      by_contra hne'
      have h1 := hed y huy hyp
      have h2 := hed x (huy.tail hyx) hxp
      have hyv := hne y huy
      have hxv := hne x (huy.tail hyx)
      have hxy : y ≠ x := fun h => irr x (h ▸ hyx.1)
      obtain ⟨hyx, hc⟩ := hyx
      rcases tot y hyv with hy | hy <;> rcases tot x hxv with hx | hx <;>
        simp only [he, hy.1, hx.1, ite_true, ite_false] at hne' h1 h2
      · exact htrans ⟨v, y, x, hy.1, hyx, hx.1, by rwa [hc], by rw [hc]; exact h2.symm, hne'⟩
      · exact hcyc ⟨v, y, x, hyv.symm, hxy, hxv, hy.1, hyx, hx.2, by rwa [hc],
          by rw [hc]; exact h2.symm, hne'⟩
      · exact htrans ⟨y, v, x, hy.2, hx.1, hyx, fun h => hne' h.symm, by rwa [hc],
          by rw [hc]; exact h1.symm⟩
      · exact htrans ⟨y, x, v, hyx, hx.2, hy.2, by rw [hc]; exact h2.symm, hne', by rwa [hc]⟩
  have hvu : G.Adj v u := by
    rcases tot u (hne u .refl) with h | h
    · exact h.1
    · exact absurd ⟨c u v, .single ⟨h.2, rfl⟩⟩ huv
  have hpv : ¬ G.Adj v p ∧ G.Adj p v := by
    rcases tot p (hne p hd) with h | h
    · exact absurd ⟨c v p, .single ⟨h.1, rfl⟩⟩ hvp
    · exact h
  refine ⟨hvu, hpv.2, ?_⟩
  have := key p hd .refl
  simpa [he, hvu, hpv.1] using this.symm

/-- **Shen's theorem.** For any number of colours, if a finite tournament has neither a rainbow
directed triangle nor a rainbow transitive triangle, some vertex reaches every other vertex by a
monochromatic directed path [Sh88]. -/
theorem sands_sauer_woodrow.variants.shen {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (c : V → V → C) (hG : G.IsTournament) (hcyc : ¬ HasRainbowTriangle G c)
    (htrans : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ c x y ≠ c y z ∧ c y z ≠ c x z ∧
      c x z ≠ c x y) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  classical
  -- Every nonempty `s` has a vertex reaching all of `s`; paths may leave `s`.
  suffices H : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, ∀ w ∈ s, MonoReachable G c v w by
    obtain ⟨v, -, hv⟩ := H Finset.univ Finset.univ_nonempty
    exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hs
  by_contra hcon
  push Not at hcon
  -- In a minimal counterexample some `f v` reaches everything in `s` except `v`.
  have hf : ∀ v : s, ∃ u : s, ¬ MonoReachable G c u v ∧
      ∀ w : s, w ≠ v → MonoReachable G c u w := by
    rintro ⟨v, hv⟩
    have hne : (s.erase v).Nonempty := by
      obtain ⟨w, hw, hvw⟩ := hcon v hv
      refine ⟨w, Finset.mem_erase.2 ⟨?_, hw⟩⟩
      rintro rfl
      exact hvw ⟨c w w, .refl⟩
    obtain ⟨u, hu, hur⟩ := ih _ (Finset.erase_ssubset hv) hne
    have hus := Finset.mem_of_mem_erase hu
    have hall : ∀ w : s, w ≠ ⟨v, hv⟩ → MonoReachable G c u w := fun w hw =>
      hur w (Finset.mem_erase.2 ⟨fun h => hw (Subtype.ext h), w.2⟩)
    obtain ⟨w, hw, huw⟩ := hcon u hus
    refine ⟨⟨u, hus⟩, fun h => huw ?_, hall⟩
    by_cases hwv : w = v
    · exact hwv ▸ h
    · exact hall ⟨w, hw⟩ (fun h => hwv (congrArg Subtype.val h))
  choose f hf1 hf2 using hf
  have hinj : Function.Injective f := by
    intro v w hvw
    by_contra hne
    exact hf1 w (hvw ▸ hf2 v w (Ne.symm hne))
  have hfne : ∀ v, f v ≠ v := fun v h => hf1 v (by rw [h]; exact ⟨c v v, .refl⟩)
  -- `f` is a permutation, and the arcs `p → f p` and `f p → f (f p)` have the same colour.
  have hstep : ∀ p : s, G.Adj (f p) (f (f p)) ∧ G.Adj p (f p) ∧
      c (f p) (f (f p)) = c p (f p) := fun p =>
    colour_const G c hG hcyc htrans (hf1 (f p)) (hf1 p) (hf2 (f p) p (hfne p).symm)
  obtain ⟨v⟩ : Nonempty s := hs.to_subtype
  have hcol : ∀ n, c (f^[n] v) (f (f^[n] v)) = c v (f v) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn => rw [Function.iterate_succ_apply', (hstep _).2.2, ihn]
  have hreach : ∀ n, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = c v (f v))
      (f v : V) (f^[n] (f v) : s) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ihn =>
      refine ihn.tail ?_
      rw [Function.iterate_succ_apply', ← Function.iterate_succ_apply]
      exact ⟨(hstep _).2.1, hcol _⟩
  -- Going round the cycle of `f`, the vertex `f v` reaches `v` after all.
  obtain ⟨n, hn, hper⟩ := hinj.mem_periodicPts v
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine hf1 v ⟨c v (f v), ?_⟩
  have := hreach m
  rwa [← Function.iterate_succ_apply, hper.eq] at this

end SandsSauerWoodrow

end
