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
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.InducedTreeNeighborhood
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated

@[expose] public section

/-! WOWII 326 es verdadera porque su hipótesis sólo la cumple el triángulo. Sea `M` un emparejamiento
máximo y `H` el conjunto de aristas con ambos extremos de grado 2. Toda arista de `G` toca a `M`, así
que a cada arista de `H` se le asigna una arista de `M` que toca (`g`). Las aristas de `H` que tocan
`s(u, v)` son a lo más 3, así que `|H| ≤ 3 |M|`, y con la hipótesis cada fibra de `g` tiene
exactamente 3. Entonces `u` y `v` tienen grado 2, con otros vecinos `u'` y `v'` de grado 2, que no
están emparejados (la arista `u u'` caería en dos fibras). Si `u' ≠ v'`, cambiar `u v` por `u u'` y
`v v'` agranda `M`; luego `u' = v'`, el triángulo es cerrado bajo adyacencia y, por conexidad, es todo
`G`. En el triángulo todo conjunto dominante total mínimo tiene 2 vértices. -/

namespace Aportes.WOWII326

set_option linter.unusedSectionVars false

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/- Emparejamientos como conjuntos de aristas y el número de emparejamiento -/

/-- El subgrafo de un emparejamiento dado como conjunto de aristas. -/
def subgrafo (M : Finset (Sym2 α)) (hM : G.IsEdgeMatching M) : G.Subgraph where
  verts := {v | ∃ e ∈ M, v ∈ e}
  Adj a b := s(a, b) ∈ M
  adj_sub := by intro a b h; exact (G.mem_edgeSet).1 (hM.1 _ h)
  edge_vert := by intro a b h; exact ⟨_, h, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun a b h => by rwa [Sym2.eq_swap]⟩

theorem subgrafo_isMatching (M : Finset (Sym2 α)) (hM : G.IsEdgeMatching M) :
    (subgrafo G M hM).IsMatching := by
  intro v hv
  obtain ⟨e, he, hve⟩ := hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  refine ⟨w, he, fun w' hw' => ?_⟩
  rcases hM.2 _ hw' _ he with h | h
  · exact Sym2.congr_right.mp h
  · exact absurd ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ (h v)

theorem subgrafo_edgeSet (M : Finset (Sym2 α)) (hM : G.IsEdgeMatching M) :
    (subgrafo G M hM).edgeSet = ↑M := by
  ext e
  induction e using Sym2.ind with
  | h a b => exact Subgraph.mem_edgeSet.trans Finset.mem_coe.symm

theorem card_toFinset {s : Set (Sym2 α)} {_ : Fintype s} (M : Finset (Sym2 α)) (h : s = ↑M) :
    s.toFinset.card = M.card := by
  subst h
  simp

theorem isEdgeMatching_of {N : G.Subgraph} (hN : N.IsMatching) {_ : Fintype N.edgeSet} :
    G.IsEdgeMatching N.edgeSet.toFinset := by
  refine ⟨fun e he => N.edgeSet_subset (Set.mem_toFinset.mp he), fun e₁ h₁ e₂ h₂ => ?_⟩
  rw [Set.mem_toFinset] at h₁ h₂
  by_cases h : ∃ v, v ∈ e₁ ∧ v ∈ e₂
  · left
    obtain ⟨v, hv₁, hv₂⟩ := h
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    rw [Subgraph.mem_edgeSet] at h₁ h₂
    rw [hN.eq_of_adj_left h₁ h₂]
  · right
    intro v hv
    exact h ⟨v, hv⟩

theorem card_le_mu (M : Finset (Sym2 α)) (hM : G.IsEdgeMatching M) :
    (M.card : ℝ) ≤ G.matchingNumber := by
  unfold SimpleGraph.matchingNumber
  refine le_csSup ⟨Fintype.card (Sym2 α), ?_⟩ ⟨subgrafo G M hM, subgrafo_isMatching G M hM, ?_⟩
  · rintro _ ⟨N, -, rfl⟩
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · exact congrArg Nat.cast (card_toFinset M (subgrafo_edgeSet G M hM))

theorem cierre (f : G.Subgraph → ℝ)
    (hg : ∀ N : G.Subgraph, N.IsMatching → ∃ M : Finset (Sym2 α), G.IsEdgeMatching M ∧ (M.card : ℝ) = f N) :
    ∃ M : Finset (Sym2 α), G.IsEdgeMatching M ∧ (M.card : ℝ) = sSup (f '' {M | M.IsMatching}) := by
  have hfin : (f '' {M | M.IsMatching}).Finite := by
    refine (Set.finite_range (fun n : Fin (Fintype.card (Sym2 α) + 1) => ((n : ℕ) : ℝ))).subset ?_
    rintro _ ⟨N, hN, rfl⟩
    obtain ⟨M, -, hc⟩ := hg N hN
    exact ⟨⟨M.card, Nat.lt_succ_of_le (Finset.card_le_univ M)⟩, hc⟩
  have hbot : (⊥ : G.Subgraph).IsMatching := by
    intro v hv
    simp at hv
  have hne : (f '' {M | M.IsMatching}).Nonempty := ⟨f ⊥, ⊥, hbot, rfl⟩
  obtain ⟨N, hN, h⟩ := hne.csSup_mem hfin
  obtain ⟨M, hM, hc⟩ := hg N hN
  exact ⟨M, hM, hc.trans h⟩

theorem existe_max : ∃ M : Finset (Sym2 α), G.IsEdgeMatching M ∧ (M.card : ℝ) = G.matchingNumber := by
  unfold SimpleGraph.matchingNumber
  exact cierre G _ fun N hN => ⟨_, isEdgeMatching_of G hN, rfl⟩

/-- Agregar a un emparejamiento una arista que no toca ninguna de las suyas. -/
theorem inserta {M : Finset (Sym2 α)} (hM : G.IsEdgeMatching M) {e : Sym2 α} (he : e ∈ G.edgeSet)
    (hd : ∀ m ∈ M, ∀ x, ¬ (x ∈ e ∧ x ∈ m)) : G.IsEdgeMatching (insert e M) := by
  refine ⟨fun e' h => ?_, fun e₁ h₁ e₂ h₂ => ?_⟩
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact he
    · exact hM.1 _ h
  rcases Finset.mem_insert.mp h₁ with k₁ | k₁ <;> rcases Finset.mem_insert.mp h₂ with k₂ | k₂
  · exact Or.inl (k₁.trans k₂.symm)
  · subst k₁; exact Or.inr fun x hx => hd _ k₂ x hx
  · subst k₂; exact Or.inr fun x hx => hd _ k₁ x ⟨hx.2, hx.1⟩
  · exact hM.2 _ k₁ _ k₂

theorem mono {M M' : Finset (Sym2 α)} (hM : G.IsEdgeMatching M) (h : M' ⊆ M) : G.IsEdgeMatching M' :=
  ⟨fun e he => hM.1 e (h he), fun e₁ h₁ e₂ h₂ => hM.2 e₁ (h h₁) e₂ (h h₂)⟩

/-- En un emparejamiento máximo, toda arista toca alguna arista del emparejamiento. -/
theorem toca {M : Finset (Sym2 α)} (hM : G.IsEdgeMatching M)
    (hmax : ∀ M' : Finset (Sym2 α), G.IsEdgeMatching M' → M'.card ≤ M.card) :
    ∀ e ∈ G.edgeSet, ∃ m ∈ M, ∃ x, x ∈ e ∧ x ∈ m := by
  intro e he
  by_contra hno
  push Not at hno
  have hd : ∀ m ∈ M, ∀ x, ¬ (x ∈ e ∧ x ∈ m) := fun m hm x hx => hno m hm x hx.1 hx.2
  have hnot : e ∉ M := by
    intro h
    induction e using Sym2.ind with
    | h a b => exact hd _ h a ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have := hmax _ (inserta G hM he hd)
  rw [Finset.card_insert_of_notMem hnot] at this
  omega

/- Las aristas entre vértices de grado 2 -/

/-- Los vértices de grado 2. -/
def S : Finset α := Finset.univ.filter fun v => G.degree v = 2

/-- Las aristas con ambos extremos de grado 2. -/
def EH : Finset (Sym2 α) := internalEdges G (S G)

theorem mem_EH {e : Sym2 α} : e ∈ EH G ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, G.degree x = 2 := by
  simp [EH, internalEdges, S, Finset.subset_iff, Sym2.mem_toFinset]

/-- Las aristas de `H` en un vértice. -/
def nb2 (x : α) : Finset (Sym2 α) := (EH G).filter (x ∈ ·)

theorem nb2_card (x : α) : (nb2 G x).card ≤ 2 := by
  rcases (nb2 G x).eq_empty_or_nonempty with h | ⟨e, he⟩
  · rw [h]; simp
  · have he' := Finset.mem_filter.mp he
    have hx : G.degree x = 2 := ((mem_EH G).mp he'.1).2 x he'.2
    rw [← hx, ← card_incidenceFinset_eq_degree]
    refine Finset.card_le_card fun e' h' => ?_
    have h'' := Finset.mem_filter.mp h'
    exact mem_incidenceFinset.mpr ⟨((mem_EH G).mp h''.1).1, h''.2⟩

theorem nb2_vacio {x : α} (hx : G.degree x ≠ 2) : nb2 G x = ∅ := by
  ext e
  simp only [nb2, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro he hxe
  exact hx (((mem_EH G).mp he).2 x hxe)

/-- Las aristas de `H` que tocan `m`. -/
def F (m : Sym2 α) : Finset (Sym2 α) := (EH G).filter fun e => ∃ x, x ∈ e ∧ x ∈ m

theorem F_mk (u v : α) : F G s(u, v) = nb2 G u ∪ nb2 G v := by
  ext e
  simp only [F, nb2, Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]
  constructor
  · rintro ⟨he, x, hx, rfl | rfl⟩
    · exact Or.inl ⟨he, hx⟩
    · exact Or.inr ⟨he, hx⟩
  · rintro (⟨he, hx⟩ | ⟨he, hx⟩)
    · exact ⟨he, u, hx, Or.inl rfl⟩
    · exact ⟨he, v, hx, Or.inr rfl⟩

theorem F_card (u v : α) (hadj : G.Adj u v) :
    (F G s(u, v)).card ≤ 3 ∧ ((F G s(u, v)).card = 3 →
      s(u, v) ∈ EH G ∧ (nb2 G u).card = 2 ∧ (nb2 G v).card = 2) := by
  rw [F_mk]
  have hu := nb2_card G u
  have hv := nb2_card G v
  have hui := Finset.card_union_add_card_inter (nb2 G u) (nb2 G v)
  by_cases hin : s(u, v) ∈ EH G
  · have h1 : 1 ≤ (nb2 G u ∩ nb2 G v).card := Finset.card_pos.mpr
      ⟨s(u, v), Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hin, Sym2.mem_mk_left _ _⟩,
        Finset.mem_filter.mpr ⟨hin, Sym2.mem_mk_right _ _⟩⟩⟩
    exact ⟨by omega, fun h => ⟨hin, by omega, by omega⟩⟩
  · have : G.degree u ≠ 2 ∨ G.degree v ≠ 2 := by
      by_contra hc
      push Not at hc
      exact hin ((mem_EH G).mpr ⟨(G.mem_edgeSet).mpr hadj, fun x hx => by
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hc.1
        · exact hc.2⟩)
    have hle : (nb2 G u ∪ nb2 G v).card ≤ 2 := by
      rcases this with h | h
      · rw [nb2_vacio G h, Finset.empty_union]; exact hv
      · rw [nb2_vacio G h, Finset.union_empty]; exact hu
    exact ⟨by omega, fun h => by omega⟩

/-- Con tres aristas de `H` tocando `s(u, v)`, `u` tiene otro vecino `u'` y `u u'` está en `H`. -/
theorem otro (u v : α) (hin : s(u, v) ∈ EH G) (h2 : (nb2 G u).card = 2) :
    ∃ u', G.Adj u u' ∧ u' ≠ v ∧ s(u, u') ∈ EH G := by
  have hmem : s(u, v) ∈ nb2 G u := Finset.mem_filter.mpr ⟨hin, Sym2.mem_mk_left _ _⟩
  have h1 : (Finset.erase (nb2 G u) s(u, v)).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, h2]
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
  have he' : e ∈ Finset.erase (nb2 G u) s(u, v) := by rw [he]; exact Finset.mem_singleton_self e
  obtain ⟨hne, hnb⟩ := Finset.mem_erase.mp he'
  obtain ⟨hEH, hue⟩ := Finset.mem_filter.mp hnb
  obtain ⟨u', rfl⟩ := Sym2.mem_iff_exists.mp hue
  refine ⟨u', (G.mem_edgeSet).mp ((mem_EH G).mp hEH).1, fun h => hne (h ▸ rfl), hEH⟩

/- El conteo -/

theorem triangulo (hc : G.Connected) (hn : 1 < Fintype.card α)
    {M : Finset (Sym2 α)} (hM : G.IsEdgeMatching M)
    (hmax : ∀ M' : Finset (Sym2 α), G.IsEdgeMatching M' → M'.card ≤ M.card)
    (h3 : 3 * M.card ≤ (EH G).card) :
    ∃ u v w : α, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧ ∀ x, x = u ∨ x = v ∨ x = w := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have htoca := toca G hM hmax
  choose! g hgM hgx using htoca
  have hEdge : ∀ e ∈ EH G, e ∈ G.edgeSet := fun e he => ((mem_EH G).mp he).1
  -- fibras
  have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := EH G) (t := M)
    (fun e he => hgM e (hEdge e he))
  have hsub : ∀ m, (EH G).filter (fun e => g e = m) ⊆ F G m := by
    intro m e he
    obtain ⟨heH, rfl⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heH, hgx e (hEdge e heH)⟩
  have hF3 : ∀ m ∈ M, (F G m).card ≤ 3 := by
    intro m hm
    revert hm
    refine Sym2.ind (fun u v hm => ?_) m
    exact (F_card G u v ((G.mem_edgeSet).mp (hM.1 _ hm))).1
  have hle : ∀ m ∈ M, ((EH G).filter (fun e => g e = m)).card ≤ 3 :=
    fun m hm => (Finset.card_le_card (hsub m)).trans (hF3 m hm)
  have hS : ∑ m ∈ M, ((EH G).filter (fun e => g e = m)).card = ∑ m ∈ M, 3 := by
    apply le_antisymm (Finset.sum_le_sum hle)
    rw [Finset.sum_const, smul_eq_mul, ← hsum]
    omega
  have hfib : ∀ m ∈ M, ((EH G).filter (fun e => g e = m)).card = 3 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hS
  have hFeq : ∀ m ∈ M, (EH G).filter (fun e => g e = m) = F G m := fun m hm =>
    Finset.eq_of_subset_of_card_le (hsub m) ((hF3 m hm).trans (hfib m hm).ge)
  have hF3eq : ∀ m ∈ M, (F G m).card = 3 := fun m hm => (hFeq m hm) ▸ hfib m hm
  -- una arista de `H` que toca dos aristas de `M` las iguala
  have huna : ∀ e ∈ EH G, ∀ m ∈ M, ∀ m' ∈ M, (∃ x, x ∈ e ∧ x ∈ m) → (∃ x, x ∈ e ∧ x ∈ m') → m = m' := by
    intro e he m hm m' hm' h h'
    have h1 : e ∈ (EH G).filter (fun e => g e = m) := by rw [hFeq m hm]; exact Finset.mem_filter.mpr ⟨he, h⟩
    have h2 : e ∈ (EH G).filter (fun e => g e = m') := by rw [hFeq m' hm']; exact Finset.mem_filter.mpr ⟨he, h'⟩
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  -- una arista de `M`
  obtain ⟨a, b, hab⟩ : ∃ a b : α, G.Adj a b := by
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card hn a
    obtain ⟨p⟩ := hc.preconnected a b
    cases p with
    | nil => exact absurd rfl hb
    | cons h _ => exact ⟨_, _, h⟩
  have hm := hgM _ ((G.mem_edgeSet).mpr hab)
  generalize g s(a, b) = m at hm
  revert hm
  refine Sym2.ind (fun u v hm => ?_) m
  have huv : G.Adj u v := (G.mem_edgeSet).mp (hM.1 _ hm)
  obtain ⟨hin, hu2, hv2⟩ := (F_card G u v huv).2 (hF3eq _ hm)
  have hin' : s(v, u) ∈ EH G := by rwa [Sym2.eq_swap]
  have hm' : s(v, u) ∈ M := by rwa [Sym2.eq_swap]
  obtain ⟨u', huu', hu'v, hEu⟩ := otro G u v hin hu2
  obtain ⟨v', hvv', hv'u, hEv⟩ := otro G v u hin' hv2
  -- `u'` y `v'` no están emparejados
  have libre : ∀ x y z, s(x, y) ∈ M → G.Adj x z → z ≠ y → s(x, z) ∈ EH G → ∀ m' ∈ M, z ∉ m' := by
    intro x y z hxy hxz hzy hE m' hm'' hz
    have := huna _ hE _ hxy _ hm'' ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      ⟨z, Sym2.mem_mk_right _ _, hz⟩
    subst this
    rcases Sym2.mem_iff.mp hz with h | h
    · exact hxz.ne h.symm
    · exact hzy h
  have lu := libre u v u' hm huu' hu'v hEu
  have lv := libre v u v' hm' hvv' hv'u hEv
  -- si `u' ≠ v'` el emparejamiento crece
  have hw : u' = v' := by
    by_contra hne
    -- `u` y `v` sólo están en `s(u, v)`
    have solo : ∀ x, x = u ∨ x = v → ∀ m' ∈ M.erase s(u, v), x ∉ m' := by
      intro x hx m' hm'' hxm
      obtain ⟨hne', hm'M⟩ := Finset.mem_erase.mp hm''
      have hxuv : x ∈ s(u, v) := by rcases hx with rfl | rfl <;> simp
      rcases hM.2 _ hm'M _ hm with h | h
      · exact hne' h
      · exact h x ⟨hxm, hxuv⟩
    have hM0 := mono G hM (Finset.erase_subset s(u, v) M)
    have hM1 : G.IsEdgeMatching (insert s(v, v') (M.erase s(u, v))) := by
      refine inserta G hM0 ((G.mem_edgeSet).mpr hvv') fun m' hm'' x ⟨hx1, hx2⟩ => ?_
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl
      · exact solo x (Or.inr rfl) m' hm'' hx2
      · exact lv m' (Finset.mem_of_mem_erase hm'') hx2
    have hM2 : G.IsEdgeMatching (insert s(u, u') (insert s(v, v') (M.erase s(u, v)))) := by
      refine inserta G hM1 ((G.mem_edgeSet).mpr huu') fun m' hm'' x ⟨hx1, hx2⟩ => ?_
      rcases Finset.mem_insert.mp hm'' with rfl | hm''
      · rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h
        · exact huv.ne h
        · exact hv'u h.symm
        · exact hu'v h
        · exact hne h
      · rcases Sym2.mem_iff.mp hx1 with rfl | rfl
        · exact solo x (Or.inl rfl) m' hm'' hx2
        · exact lu m' (Finset.mem_of_mem_erase hm'') hx2
    have n1 : s(v, v') ∉ M.erase s(u, v) := fun h =>
      lv _ (Finset.mem_of_mem_erase h) (Sym2.mem_mk_right _ _)
    have n2 : s(u, u') ∉ insert s(v, v') (M.erase s(u, v)) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u u' : u ∈ s(v, v')) with h' | h'
        · exact huv.ne h'
        · exact hv'u h'.symm
      · exact lu _ (Finset.mem_of_mem_erase h) (Sym2.mem_mk_right _ _)
    have := hmax _ hM2
    rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1,
      Finset.card_erase_of_mem hm] at this
    have : 0 < M.card := Finset.card_pos.mpr ⟨_, hm⟩
    omega
  subst hw
  -- el triángulo `u v u'` es cerrado bajo adyacencia
  have deg2 : ∀ x y z, G.degree x = 2 → G.Adj x y → G.Adj x z → y ≠ z → ∀ t, G.Adj x t → t = y ∨ t = z := by
    intro x y z hx hy hz hyz t ht
    have hsub : ({y, z} : Finset α) ⊆ G.neighborFinset x := by
      intro t' h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact (G.mem_neighborFinset _ _).mpr hy
      · rw [Finset.mem_singleton.mp h]; exact (G.mem_neighborFinset _ _).mpr hz
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hx, Finset.card_pair hyz])
    have : t ∈ ({y, z} : Finset α) := heq ▸ (G.mem_neighborFinset _ _).mpr ht
    simpa using this
  have du : G.degree u = 2 := ((mem_EH G).mp hin).2 u (Sym2.mem_mk_left _ _)
  have dv : G.degree v = 2 := ((mem_EH G).mp hin).2 v (Sym2.mem_mk_right _ _)
  have dw : G.degree u' = 2 := ((mem_EH G).mp hEu).2 u' (Sym2.mem_mk_right _ _)
  have hcl : ∀ x ∈ ({u, v, u'} : Finset α), ∀ y, G.Adj x y → y ∈ ({u, v, u'} : Finset α) := by
    intro x hx y hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · rcases deg2 _ _ _ du huv huu' hu'v.symm y hxy with h | h <;> simp [h]
    · rcases deg2 _ _ _ dv huv.symm hvv' hv'u.symm y hxy with h | h <;> simp [h]
    · rcases deg2 _ _ _ dw huu'.symm hvv'.symm huv.ne y hxy with h | h <;> simp [h]
  refine ⟨u, v, u', huv, hvv', huu', fun x => ?_⟩
  obtain ⟨p⟩ := hc.preconnected u x
  have key : ∀ {a b : α} (p : G.Walk a b), a ∈ ({u, v, u'} : Finset α) → b ∈ ({u, v, u'} : Finset α) := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hcl _ ha _ h)
  simpa using key p (by simp)

/- El triángulo está bien dominado totalmente -/

theorem bien_dominado {u v w : α} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hall : ∀ x, x = u ∨ x = v ∨ x = w) : IsWellTotallyDominated G := by
  have hdos : ∀ X : Finset α, IsTotalDominatingSet G X → 2 ≤ X.card := by
    intro X hX
    obtain ⟨y, hy, -⟩ := hX u
    obtain ⟨z, hz, hyz⟩ := hX y
    exact Finset.one_lt_card.mpr ⟨y, hy, z, hz, hyz.ne⟩
  have htres : ∀ X : Finset α, X ⊆ {u, v, w} := fun X x _ => by
    rcases hall x with rfl | rfl | rfl <;> simp
  have hmin : ∀ X : Finset α, IsMinimalTotalDominatingSet G X → X.card = 2 := by
    intro X ⟨hX, hXm⟩
    refine le_antisymm ?_ (hdos X hX)
    by_contra hgt
    push Not at hgt
    have hc3 : ({u, v, w} : Finset α).card ≤ X.card :=
      (Finset.card_le_three).trans (by omega)
    have heq := Finset.eq_of_subset_of_card_le (htres X) hc3
    have huX : u ∈ X := heq ▸ by simp
    refine hXm (X.erase u) (Finset.erase_ssubset huX) fun y => ?_
    have hvX : v ∈ X.erase u := Finset.mem_erase.mpr ⟨huv.ne.symm, heq ▸ by simp⟩
    have hwX : w ∈ X.erase u := Finset.mem_erase.mpr ⟨huw.ne.symm, heq ▸ by simp⟩
    rcases hall y with rfl | rfl | rfl
    · exact ⟨_, hvX, huv⟩
    · exact ⟨_, hwX, hvw⟩
    · exact ⟨_, hvX, hvw.symm⟩
  intro X Y hX hY
  rw [hmin X hX, hmin Y hY]

end Aportes.WOWII326

namespace WrittenOnTheWallII.GraphConjecture326

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 326](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices, and let $S$ be the set of vertices of
degree 2. If
$$3 \mu(G) \le |E(G[S])|,$$
then $G$ is well totally dominated. Here $\mu(G)$ is the matching number, and $G$ is well totally
dominated if all its minimal total dominating sets have the same size.

The hypothesis holds only for the triangle $K_3$. Every component $K$ of $H = G[S]$ is a path
or a cycle, so $|E(K)| \le 3\mu(K)$, with equality only for isolated vertices and triangles.
Hence $|E(H)| \le 3\mu(H) \le 3\mu(G)$, and the hypothesis forces equality. As $\mu(G) \ge 1$,
$H$ contains a triangle whose vertices have degree $2$ in $G$, so $G = K_3$. All minimal total
dominating sets of $K_3$ have size $2$.
-/
theorem conjecture326 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : 3 * G.matchingNumber ≤
      ((internalEdges G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)) :
    IsWellTotallyDominated G := open Aportes.WOWII326 SimpleGraph in by
  revert α
  intro α _ _ G _ hc hn hG
  obtain ⟨M, hM, hμ⟩ := existe_max G
  have hmax : ∀ M' : Finset (Sym2 α), G.IsEdgeMatching M' → M'.card ≤ M.card := fun M' hM' => by
    have := card_le_mu G M' hM'
    rw [← hμ] at this
    exact_mod_cast this
  have h3 : 3 * M.card ≤ (EH G).card := by
    rw [← hμ] at hG
    exact_mod_cast hG
  obtain ⟨u, v, w, huv, hvw, huw, hall⟩ := triangulo G hc hn hM hmax h3
  exact bien_dominado G huv hvw huw hall

end WrittenOnTheWallII.GraphConjecture326
