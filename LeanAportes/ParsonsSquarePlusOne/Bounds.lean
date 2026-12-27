/-
Copyright 2026 Tuna Ovul.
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

public import LeanAportes.ParsonsSquarePlusOne.FiveCase

@[expose] public section

/-! The bridge to Ramsey numbers and the lower bound. The lemmas `c4_adj_cases`,
`c4_free_of_ucn`, `ucn_of_c4_free`, `star_le_degree`, `star_of_le_degree`, `polRel`, `polGraph`,
`adj_ll`, `adj_lr`, `adj_rl`, `adj_rr`, `pol_ucn` and `exists_of_graph` are adapted from
tunaovul/erdos552-parsons-palomar (commit 076eaa8, Apache-2.0); `c4_adj_cases` is proved here
without `decide`. The absolute point `(0:0:1)` is added back as `none` (`extGraph`), giving the
polarity graph on `q² + q + 1` vertices with minimum degree at least `q`. The case `q = 1` of the
upper bound is checked by hand on four vertices. -/

open Finset SimpleGraph

namespace ParsonsSqSucc

lemma c4_adj_cases : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
  intro a b hab
  rw [cycleGraph_adj] at hab
  have e2 : ((-2 : Fin 4) : ℕ) = 2 := rfl
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> revert hab <;> norm_num [Fin.ext_iff, e2]

lemma c4_free_of_ucn {V : Type*} {G : SimpleGraph V} (h : UCN G) :
    ¬ (cycleGraph 4).IsContained G := by
  rintro ⟨f⟩
  have h01 : G.Adj (f.toHom 0) (f.toHom 1) := f.toHom.map_adj (cycleGraph_adj.2 (Or.inr rfl))
  have h21 : G.Adj (f.toHom 2) (f.toHom 1) := f.toHom.map_adj (cycleGraph_adj.2 (Or.inl rfl))
  have h03 : G.Adj (f.toHom 0) (f.toHom 3) := f.toHom.map_adj (cycleGraph_adj.2 (Or.inl rfl))
  have h23 : G.Adj (f.toHom 2) (f.toHom 3) := f.toHom.map_adj (cycleGraph_adj.2 (Or.inr rfl))
  have h02 : f.toHom 0 ≠ f.toHom 2 := fun e => absurd (f.injective e) (by simp)
  exact absurd (f.injective (h _ _ _ _ h02 h01 h21 h03 h23)) (by simp)

lemma ucn_of_c4_free {V : Type*} {G : SimpleGraph V} (h : ¬ (cycleGraph 4).IsContained G) :
    UCN G := by
  intro x y w w' hxy hxw hyw hxw' hyw'
  by_contra hww
  apply h
  refine ⟨⟨⟨![x, w, y, w'], ?_⟩, ?_⟩⟩
  · intro a b hab
    rcases c4_adj_cases a b hab with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
    · exact hxw
    · exact hxw.symm
    · exact hyw.symm
    · exact hyw
    · exact hyw'
    · exact hyw'.symm
    · exact hxw'.symm
    · exact hxw'
  · have e1 := hxw.ne
    have e2 := hxw'.ne
    have e3 := hyw.ne
    have e4 := hyw'.ne
    intro a b
    fin_cases a <;> fin_cases b <;> simp <;> tauto

lemma star_le_degree {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ}
    (h : (completeBipartiteGraph (Fin 1) (Fin n)).IsContained H) : ∃ v, n ≤ H.degree v := by
  obtain ⟨f⟩ := h
  refine ⟨f.toHom (Sum.inl 0), ?_⟩
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin n)))
    (t := H.neighborFinset (f.toHom (Sum.inl 0))) (fun i => f.toHom (Sum.inr i))
    (by
      intro i _
      simp only [coe_neighborFinset, mem_neighborSet]
      exact f.toHom.map_adj (by simp [completeBipartiteGraph]))
    (by
      intro i _ j _ hij
      exact Sum.inr_injective (f.injective hij))
  simpa using this

lemma star_of_le_degree {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ}
    (v : V) (h : n ≤ H.degree v) : (completeBipartiteGraph (Fin 1) (Fin n)).IsContained H := by
  have hc : Fintype.card (Fin n) ≤ Fintype.card (H.neighborSet v) := by
    rw [Fintype.card_fin, card_neighborSet_eq_degree]; exact h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  have hg : ∀ i, H.Adj v (g i) := fun i => (g i).2
  refine ⟨⟨⟨Sum.elim (fun _ => v) (fun i => (g i : V)), ?_⟩, ?_⟩⟩
  · rintro (a | a) (b | b) hab <;> simp [completeBipartiteGraph] at hab ⊢
    · exact hg b
    · exact (hg a).symm
  · rintro (a | a) (b | b) hab
    · rw [Subsingleton.elim a b]
    · exact absurd hab (hg b).ne
    · exact absurd hab (hg a).ne.symm
    · rw [g.injective (Subtype.ext hab)]

/-- The case `q = 1`: four vertices of degree at least two always span a quadrangle. -/
theorem false_of_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hucn : UCN G) (hcard : Fintype.card V = 4)
    (hdeg : ∀ v, 2 ≤ G.degree v) : False := by
  have amo : ∀ v u1 u2 : V, u1 ≠ v → u2 ≠ v → u1 ≠ u2 → ¬ G.Adj v u1 → ¬ G.Adj v u2 → False := by
    intro v u1 u2 h1 h2 h12 n1 n2
    have hs : G.neighborFinset v ⊆ univ \ {v, u1, u2} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      exact ⟨hw.ne.symm, fun e => n1 (e ▸ hw), fun e => n2 (e ▸ hw)⟩
    have := card_le_card hs
    rw [card_neighborFinset_eq_degree, card_sdiff_of_subset (subset_univ _), card_univ, hcard,
      card_eq_three.2 ⟨v, u1, u2, h1.symm, h2.symm, h12, rfl⟩] at this
    have := hdeg v
    omega
  have key : ∀ x a : V, x ≠ a → (¬ G.Adj x a ∨ ∀ u w : V, u ≠ w → G.Adj u w) → False := by
    intro x a hxa hcase
    have hc2 : #(univ \ {x, a}) = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, card_pair hxa]
    obtain ⟨y, b, hyb, hyb'⟩ := card_eq_two.1 hc2
    have my : y ∈ univ \ {x, a} := by rw [hyb']; simp
    have mb : b ∈ univ \ {x, a} := by rw [hyb']; simp
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at my mb
    have adj : ∀ s t : V, (s = x ∧ t = a ∨ s = a ∧ t = x) → ∀ z : V, z ≠ x → z ≠ a →
        G.Adj s z := by
      intro s t hst z hzx hza
      by_contra hn
      rcases hcase with hn' | hall
      · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact amo s t z hxa.symm hzx hza.symm hn' hn
        · exact amo s t z hxa hza (Ne.symm hzx) (fun e => hn' e.symm) hn
      · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn (hall _ _ (Ne.symm hzx))
        · exact hn (hall _ _ (Ne.symm hza))
    have hxy := adj x a (Or.inl ⟨rfl, rfl⟩) y my.1 my.2
    have hxb := adj x a (Or.inl ⟨rfl, rfl⟩) b mb.1 mb.2
    have hay := adj a x (Or.inr ⟨rfl, rfl⟩) y my.1 my.2
    have hab := adj a x (Or.inr ⟨rfl, rfl⟩) b mb.1 mb.2
    exact hyb (hucn x a y b hxa hxy hay hxb hab)
  have h2 : 1 < Fintype.card V := by rw [hcard]; norm_num
  obtain ⟨x, a, hxa⟩ := Fintype.exists_pair_of_one_lt_card h2
  by_cases hall : ∀ u w : V, u ≠ w → G.Adj u w
  · exact key x a hxa (Or.inr hall)
  · push Not at hall
    obtain ⟨u, w, huw, hn⟩ := hall
    exact key u w huw (Or.inl hn)

end ParsonsSqSucc

open Finset SimpleGraph

namespace ParsonsSqSucc

section Lower

variable {F : Type*} [Field F]

/-- Orthogonality for `x₀y₂ + x₁y₁ + x₂y₀` on the points `(1:a:b)` (`inl (a, b)`) and
`(0:1:-c)` (`inr c`). -/
def polRel : (F × F) ⊕ F → (F × F) ⊕ F → Prop
  | .inl (a, b), .inl (c, d) => b + d + a * c = 0
  | .inl (a, _), .inr c => a = c
  | .inr c, .inl (a, _) => a = c
  | .inr _, .inr _ => False

variable (F) in
/-- The polarity graph minus one absolute point. -/
def polGraph : SimpleGraph ((F × F) ⊕ F) := SimpleGraph.fromRel polRel

lemma adj_ll (a b c d : F) : (polGraph F).Adj (.inl (a, b)) (.inl (c, d)) ↔
    (a, b) ≠ (c, d) ∧ b + d + a * c = 0 := by
  have : d + b + c * a = b + d + a * c := by ring
  simp [polGraph, polRel, this]

lemma adj_lr (a b c : F) : (polGraph F).Adj (.inl (a, b)) (.inr c) ↔ a = c := by
  simp [polGraph, polRel]

lemma adj_rl (a b c : F) : (polGraph F).Adj (.inr c) (.inl (a, b)) ↔ a = c := by
  simp [polGraph, polRel]

lemma adj_rr (c c' : F) : ¬ (polGraph F).Adj (.inr c) (.inr c') := by
  simp [polGraph, polRel]

lemma pol_ucn : UCN (polGraph F) := by
  intro x y w w' hxy h1 h2 h3 h4
  rcases x with ⟨a, b⟩ | c <;> rcases y with ⟨a', b'⟩ | c' <;> rcases w with ⟨e, f⟩ | g <;>
    rcases w' with ⟨e', f'⟩ | g' <;>
    simp only [adj_ll, adj_lr, adj_rl, adj_rr] at h1 h2 h3 h4
  · have key : (a - a') * (e - e') = 0 := by linear_combination h1.2 - h2.2 - h3.2 + h4.2
    rcases mul_eq_zero.1 key with h | h
    · have haa : a = a' := sub_eq_zero.1 h
      subst haa
      exact absurd (by rw [show b = b' by linear_combination h1.2 - h2.2]) hxy
    · have hee : e = e' := sub_eq_zero.1 h
      subst hee
      rw [show f = f' by linear_combination h1.2 - h3.2]
  · obtain rfl := h3
    obtain rfl := h4
    exact absurd (by rw [show b = b' by linear_combination h1.2 - h2.2]) hxy
  · obtain rfl := h1
    obtain rfl := h2
    exact absurd (by rw [show b = b' by linear_combination h3.2 - h4.2]) hxy
  · rw [← h1, h3]
  · obtain rfl := h2
    obtain rfl := h4
    rw [show f = f' by linear_combination h1.2 - h3.2]
  · obtain rfl := h1
    obtain rfl := h3
    rw [show f = f' by linear_combination h2.2 - h4.2]
  · exact absurd (by rw [← h1, h2]) hxy

/-- The whole polarity graph: the absolute point `(0:0:1)` is `none`, orthogonal exactly to the
points `(0:1:-c)`. -/
def extRel : Option ((F × F) ⊕ F) → Option ((F × F) ⊕ F) → Prop
  | some v, some w => polRel v w
  | none, some (.inr _) => True
  | _, _ => False

variable (F) in
/-- The polarity graph of the projective plane over `F`. -/
def extGraph : SimpleGraph (Option ((F × F) ⊕ F)) := SimpleGraph.fromRel extRel

lemma ext_ss (v w : (F × F) ⊕ F) : (extGraph F).Adj (some v) (some w) ↔ (polGraph F).Adj v w := by
  simp [extGraph, polGraph, extRel]

lemma ext_nr (c : F) : (extGraph F).Adj none (some (.inr c)) := by
  simp [extGraph, extRel]

lemma ext_nl (a b : F) : ¬ (extGraph F).Adj none (some (.inl (a, b))) := by
  simp [extGraph, extRel]

lemma ext_nn : ¬ (extGraph F).Adj (none : Option ((F × F) ⊕ F)) none := by
  simp [extGraph]

lemma ext_none_iff (v : Option ((F × F) ⊕ F)) :
    (extGraph F).Adj none v ↔ ∃ c, v = some (.inr c) := by
  rcases v with _ | ⟨a, b⟩ | c
  · simp
  · simp [ext_nl]
  · simp [ext_nr]

lemma ext_ucn : UCN (extGraph F) := by
  intro x y w w' hxy h1 h2 h3 h4
  rcases x with _ | x <;> rcases y with _ | y
  · exact absurd rfl hxy
  · obtain ⟨c, rfl⟩ := (ext_none_iff w).1 h1
    obtain ⟨c', rfl⟩ := (ext_none_iff w').1 h3
    rcases y with ⟨a, b⟩ | d
    · rw [ext_ss, adj_lr] at h2 h4; rw [← h2, h4]
    · rw [ext_ss] at h2; exact absurd h2 (adj_rr _ _)
  · obtain ⟨c, rfl⟩ := (ext_none_iff w).1 h2
    obtain ⟨c', rfl⟩ := (ext_none_iff w').1 h4
    rcases x with ⟨a, b⟩ | d
    · rw [ext_ss, adj_lr] at h1 h3; rw [← h1, h3]
    · rw [ext_ss] at h1; exact absurd h1 (adj_rr _ _)
  · have hxy' : x ≠ y := fun e => hxy (by rw [e])
    rcases w with _ | w <;> rcases w' with _ | w'
    · rfl
    · obtain ⟨c, hc⟩ := (ext_none_iff _).1 h1.symm
      obtain ⟨c', hc'⟩ := (ext_none_iff _).1 h2.symm
      cases hc; cases hc'
      rw [ext_ss] at h3 h4
      rcases w' with ⟨a, b⟩ | d
      · rw [adj_rl] at h3 h4; exact absurd (by rw [← h3, h4]) hxy
      · exact absurd h3 (adj_rr _ _)
    · obtain ⟨c, hc⟩ := (ext_none_iff _).1 h3.symm
      obtain ⟨c', hc'⟩ := (ext_none_iff _).1 h4.symm
      cases hc; cases hc'
      rw [ext_ss] at h1 h2
      rcases w with ⟨a, b⟩ | d
      · rw [adj_rl] at h1 h2; exact absurd (by rw [← h1, h2]) hxy
      · exact absurd h1 (adj_rr _ _)
    · rw [ext_ss] at h1 h2 h3 h4
      rw [pol_ucn x y w w' hxy' h1 h2 h3 h4]

lemma ext_degree [Fintype F] [DecidableEq F] [DecidableRel (extGraph F).Adj]
    (v : Option ((F × F) ⊕ F)) : Fintype.card F ≤ (extGraph F).degree v := by
  rw [← Finset.card_univ (α := F), ← card_neighborFinset_eq_degree]
  rcases v with _ | ⟨a, b⟩ | c
  · apply Finset.card_le_card_of_injOn (fun c => (some (Sum.inr c) : Option ((F × F) ⊕ F)))
    · intro c _
      simp only [coe_neighborFinset, mem_neighborSet]
      exact ext_nr c
    · intro c _ c' _ h
      exact Sum.inr_injective (Option.some_injective _ h)
  · apply Finset.card_le_card_of_injOn
      (fun c => if c = a then (some (Sum.inr a) : Option ((F × F) ⊕ F))
        else some (Sum.inl (c, -b - a * c)))
    · intro c _
      simp only [coe_neighborFinset, mem_neighborSet]
      split_ifs with h
      · rw [ext_ss, adj_lr]
      · rw [ext_ss, adj_ll]
        exact ⟨fun h' => h (congrArg Prod.fst h').symm, by ring⟩
    · intro c _ c' _ h
      dsimp only at h
      split_ifs at h with h1 h2 h2 <;> first
        | (rw [h1, h2])
        | exact congrArg Prod.fst (Sum.inl.inj (Option.some_injective _ h))
        | simp at h
  · apply Finset.card_le_card_of_injOn (fun b => (some (Sum.inl (c, b)) : Option ((F × F) ⊕ F)))
    · intro b _
      simp only [coe_neighborFinset, mem_neighborSet]
      rw [ext_ss, adj_rl]
    · intro b _ b' _ h
      exact congrArg Prod.snd (Sum.inl.inj (Option.some_injective _ h))

end Lower

/-- Restricting a good graph to `N` of its vertices. -/
lemma exists_of_graph {V : Type*} [Fintype V] (G : SimpleGraph V) (n N : ℕ)
    (hN : N ≤ Fintype.card V) (h4 : UCN G)
    (hstar : ¬ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ) :
    ∃ C : SimpleGraph (Fin N), ¬ (cycleGraph 4).IsContained C ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ := by
  obtain ⟨e⟩ : Nonempty (Fin N ↪ V) := Function.Embedding.nonempty_of_card_le (by simpa using hN)
  refine ⟨G.comap e, ?_, ?_⟩
  · apply c4_free_of_ucn
    intro x y w w' hxy h1 h2 h3 h4'
    exact e.injective (h4 _ _ _ _ (e.injective.ne hxy) h1 h2 h3 h4')
  · intro hc
    apply hstar
    refine hc.trans ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro a b hab
    simp only [compl_adj, comap_adj] at hab ⊢
    exact ⟨e.injective.ne hab.1, hab.2⟩

theorem lower (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) (N : ℕ) (hN : N ≤ q ^ 2 + q + 1) :
    ∃ C : SimpleGraph (Fin N), ¬ (cycleGraph 4).IsContained C ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))).IsContained Cᶜ := by
  classical
  rcases hq with rfl | hq
  · refine ⟨⊤, ?_, ?_⟩
    · rintro ⟨f⟩
      have := Fintype.card_le_of_injective _ f.injective
      simp only [Fintype.card_fin] at this
      omega
    · intro hc
      rw [compl_top] at hc
      obtain ⟨f⟩ := hc
      have e : (completeBipartiteGraph (Fin 1) (Fin (1 ^ 2 + 1))).Adj (Sum.inl 0) (Sum.inr 0) := by
        simp [completeBipartiteGraph]
      exact absurd (f.toHom.map_adj e) (by simp)
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcardF : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  have hcardV : Fintype.card (Option ((GaloisField p k × GaloisField p k) ⊕ GaloisField p k))
      = (p ^ k) ^ 2 + p ^ k + 1 := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, hcardF, sq]
  refine exists_of_graph (extGraph (GaloisField p k)) _ N (by rw [hcardV]; exact hN) ext_ucn ?_
  intro hc
  obtain ⟨v, hv⟩ := star_le_degree hc
  have hd := ext_degree (F := GaloisField p k) v
  rw [degree_compl, hcardV] at hv
  rw [hcardF] at hd
  omega

/-- The upper bound `R(C₄, K_{1,q²+1}) ≤ q² + q + 2` for every `q ≥ 1`. -/
theorem upper (q : ℕ) (hq : 1 ≤ q) :
    q ^ 2 + q + 2 ∈ {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (cycleGraph 4).IsContained C ∨
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))).IsContained Cᶜ} := by
  classical
  intro C
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h4, hstar⟩ := hcon
  have hucn := ucn_of_c4_free h4
  have hdeg : ∀ v, q + 1 ≤ C.degree v := by
    intro v
    by_contra hlt
    apply hstar
    apply star_of_le_degree v
    rw [degree_compl, Fintype.card_fin]
    omega
  rcases Nat.lt_or_ge q 2 with h1 | h2
  · obtain rfl : q = 1 := by omega
    exact false_of_one hucn (by simp) hdeg
  · exact Hyp.false ⟨hucn, h2, Fintype.card_fin _, hdeg⟩

end ParsonsSqSucc
