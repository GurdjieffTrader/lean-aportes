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

/-! The definitions `SimpleGraph.IsRainbow` (from
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean), `Erdos811.IsBalanced`
and `Erdos811.HasRainbowProperty` and the two statements are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/ErdosProblems/811.lean,
without the `@[category]` attribute. -/

open Filter SimpleGraph

namespace SimpleGraph

/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

end SimpleGraph

namespace Erdos811

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. For $m \ge 2$ and $n \equiv 1 \pmod m$ this is
$\lfloor n/m \rfloor$, as on the problem page. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`. -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

end Erdos811

set_option linter.unusedSectionVars false

open Erdos811

namespace Aportes.Rainbow811

/-- La matriz de la figura 1a de Clemen y Wagner: colores 1 a 6, diagonal 0. -/
def tabla : List (List ℕ) :=
  [[0, 2, 5, 4, 1, 3, 3, 6, 4, 2, 6, 5, 1],
    [2, 0, 3, 6, 5, 6, 4, 1, 3, 1, 4, 5, 2],
    [5, 3, 0, 5, 4, 2, 6, 3, 1, 6, 2, 1, 4],
    [4, 6, 5, 0, 2, 4, 5, 2, 1, 3, 3, 1, 6],
    [1, 5, 4, 2, 0, 3, 1, 6, 2, 5, 4, 6, 3],
    [3, 6, 2, 4, 3, 0, 1, 4, 5, 6, 5, 2, 1],
    [3, 4, 6, 5, 1, 1, 0, 2, 5, 4, 2, 6, 3],
    [6, 1, 3, 2, 6, 4, 2, 0, 3, 5, 1, 4, 5],
    [4, 3, 1, 1, 2, 5, 5, 3, 0, 4, 6, 2, 6],
    [2, 1, 6, 3, 5, 6, 4, 5, 4, 0, 1, 3, 2],
    [6, 4, 2, 3, 4, 5, 2, 1, 6, 1, 0, 3, 5],
    [5, 5, 1, 1, 6, 2, 6, 4, 2, 3, 3, 0, 4],
    [1, 2, 4, 6, 3, 1, 3, 5, 6, 2, 5, 4, 0]]

/-- La entrada `(a, b)` de la tabla. -/
def tn (a b : ℕ) : ℕ := (tabla.getD a []).getD b 0

/-- Lleva el color `1..6` de la tabla a `Fin 6`. -/
def g (x : ℕ) : Fin 6 := ⟨(x + 5) % 6, Nat.mod_lt _ (by norm_num)⟩

/-- El color de la arista `{a, b}` de `K₁₃`, de 0 a 5. -/
def base (a b : Fin 13) : Fin 6 := g (tn a.1 b.1)

lemma base_symm : ∀ a b : Fin 13, base a b = base b a := by decide +kernel

lemma base_bal : ∀ (a : Fin 13) (i : Fin 6),
    (Finset.univ.filter fun b => b ≠ a ∧ base a b = i).card = 2 := by decide +kernel

/-- Ningún `K₄` es arcoíris: entre sus seis aristas se repite un color. -/
def Libre {V : Type*} (col : V → V → Fin 6) : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ [col a b, col a c, col a d, col b c, col b d, col c d].Nodup

/-- Cada vértice ve `(|V| - 1)/6` aristas de cada color. -/
def Bal {V : Type*} [Fintype V] [DecidableEq V] (col : V → V → Fin 6) : Prop :=
  ∀ (i : Fin 6) (v : V),
    (Finset.univ.filter fun w => w ≠ v ∧ col v w = i).card = (Fintype.card V - 1) / 6

/-- Seis colores distintos dos a dos, con `Nat.beq`. -/
def dist6 (x₁ x₂ x₃ x₄ x₅ x₆ : ℕ) : Bool :=
  x₁ != x₂ && x₁ != x₃ && x₁ != x₄ && x₁ != x₅ && x₁ != x₆ && x₂ != x₃ && x₂ != x₄ &&
    x₂ != x₅ && x₂ != x₆ && x₃ != x₄ && x₃ != x₅ && x₃ != x₆ && x₄ != x₅ && x₄ != x₆ && x₅ != x₆

lemma dist6_of_nodup {x₁ x₂ x₃ x₄ x₅ x₆ : ℕ} (h : [x₁, x₂, x₃, x₄, x₅, x₆].Nodup) :
    dist6 x₁ x₂ x₃ x₄ x₅ x₆ = true := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [dist6, Bool.and_eq_true, bne_iff_ne, ne_eq]
  tauto

/-- Las cuaternas con primer vértice `a`, recorridas en `ℕ`; se parte en 13 para que el
núcleo no acumule la memoria de las 13⁴ a la vez. -/
def chk (a : ℕ) : Bool :=
  (List.range 13).all fun b => (List.range 13).all fun c => (List.range 13).all fun d =>
    a == b || a == c || a == d || b == c || b == d || c == d ||
      !dist6 (tn a b) (tn a c) (tn a d) (tn b c) (tn b d) (tn c d)

lemma chk_0 : chk 0 = true := by decide +kernel
lemma chk_1 : chk 1 = true := by decide +kernel
lemma chk_2 : chk 2 = true := by decide +kernel
lemma chk_3 : chk 3 = true := by decide +kernel
lemma chk_4 : chk 4 = true := by decide +kernel
lemma chk_5 : chk 5 = true := by decide +kernel
lemma chk_6 : chk 6 = true := by decide +kernel
lemma chk_7 : chk 7 = true := by decide +kernel
lemma chk_8 : chk 8 = true := by decide +kernel
lemma chk_9 : chk 9 = true := by decide +kernel
lemma chk_10 : chk 10 = true := by decide +kernel
lemma chk_11 : chk 11 = true := by decide +kernel
lemma chk_12 : chk 12 = true := by decide +kernel

lemma chk_ok : ∀ a < 13, chk a = true := by
  intro a ha
  interval_cases a
  exacts [chk_0, chk_1, chk_2, chk_3, chk_4, chk_5, chk_6, chk_7, chk_8, chk_9, chk_10, chk_11,
    chk_12]

lemma base_libre : Libre base := by
  intro a b c d h1 h2 h3 h4 h5 h6 hN
  have h := chk_ok a.1 a.2
  simp only [chk, List.all_eq_true, List.mem_range] at h
  have h' := h b.1 b.2 c.1 c.2 d.1 d.2
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2, Fin.val_ne_of_ne h3, Fin.val_ne_of_ne h4,
    Fin.val_ne_of_ne h5, Fin.val_ne_of_ne h6, false_or] at h'
  have hN' : ([tn a.1 b.1, tn a.1 c.1, tn a.1 d.1, tn b.1 c.1, tn b.1 d.1, tn c.1 d.1].map
      g).Nodup := hN
  rw [dist6_of_nodup (hN'.of_map g)] at h'
  exact Bool.noConfusion h'

/-- La coloración de `Fin 13 × V`. -/
def lift {V : Type*} [DecidableEq V] (col : V → V → Fin 6) (p q : Fin 13 × V) : Fin 6 :=
  if p.1 = q.1 then col p.2 q.2 else base p.1 q.1

lemma lift_symm {V : Type*} [DecidableEq V] (col : V → V → Fin 6)
    (hs : ∀ x y, col x y = col y x) (p q : Fin 13 × V) : lift col p q = lift col q p := by
  unfold lift
  by_cases h : p.1 = q.1
  · simp [h, hs]
  · simp [h, Ne.symm h, base_symm]

lemma lift_libre {V : Type*} [DecidableEq V] (col : V → V → Fin 6) (hV : Libre col) : Libre (lift col) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩ ⟨d, x⟩ hpq hpr hps hqr hqs hrs
  simp only [ne_eq, Prod.mk.injEq, not_and] at hpq hpr hps hqr hqs hrs
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = c
    · subst h2
      by_cases h3 : a = d
      · subst h3
        simpa [lift] using hV u v w x (hpq rfl) (hpr rfl) (hps rfl) (hqr rfl) (hqs rfl) (hrs rfl)
      · simp [lift, h3]
    · simp [lift, h2]
  · by_cases h2 : a = c
    · subst h2
      simp [lift, h1, Ne.symm h1, base_symm b a]
    · by_cases h3 : a = d
      · subst h3
        simp [lift, h1, Ne.symm h1, base_symm b a]
      · by_cases h4 : b = c
        · subst h4
          simp [lift, h1]
        · by_cases h5 : b = d
          · subst h5
            simp [lift, h1]
          · by_cases h6 : c = d
            · subst h6
              simp [lift, h2]
            · simpa [lift, h1, h2, h3, h4, h5, h6] using base_libre a b c d h1 h2 h3 h4 h5 h6

lemma lift_bal {V : Type*} [Fintype V] [DecidableEq V] (col : V → V → Fin 6)
    (hV : Bal col) (hmod : Fintype.card V % 6 = 1) : Bal (lift col) := by
  rintro i ⟨a, u⟩
  have hsplit : (Finset.univ.filter fun w : Fin 13 × V => w ≠ (a, u) ∧ lift col (a, u) w = i) =
      (Finset.univ.filter fun b => b ≠ a ∧ base a b = i) ×ˢ (Finset.univ : Finset V) ∪
      (Finset.univ.filter fun y => y ≠ u ∧ col u y = i).map
        (Function.Embedding.sectR a V) := by
    ext ⟨b, y⟩
    by_cases h : a = b
    · subst h
      simp [lift]
    · simp [lift, h, Ne.symm h]
  have hdisj : Disjoint
      ((Finset.univ.filter fun b => b ≠ a ∧ base a b = i) ×ˢ (Finset.univ : Finset V))
      ((Finset.univ.filter fun y => y ≠ u ∧ col u y = i).map (Function.Embedding.sectR a V)) := by
    rw [Finset.disjoint_left]
    rintro ⟨b, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.sectR_apply, Prod.mk.injEq] at h2
    obtain ⟨_, _, rfl, _⟩ := h2
    exact h1.1.1 rfl
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_map, hV,
    base_bal, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  omega

lemma transporta {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (col : V → V → Fin 6) (hs : ∀ x y, col x y = col y x) (hb : Bal col)
    (hl : Libre col) :
    (∀ x y, col (e x) (e y) = col (e y) (e x)) ∧ Bal (fun x y => col (e x) (e y)) ∧
      Libre (fun x y => col (e x) (e y)) := by
  refine ⟨fun x y => hs _ _, ?_, ?_⟩
  · intro i v
    rw [Fintype.card_congr e, ← hb i (e v)]
    apply Finset.card_equiv e
    intro w
    simp
  · intro a b c d h1 h2 h3 h4 h5 h6
    exact hl _ _ _ _ (e.injective.ne h1) (e.injective.ne h2) (e.injective.ne h3)
      (e.injective.ne h4) (e.injective.ne h5) (e.injective.ne h6)

lemma existe (k : ℕ) : ∃ col : Fin (13 ^ k) → Fin (13 ^ k) → Fin 6,
    (∀ x y, col x y = col y x) ∧ Bal col ∧ Libre col := by
  have uno : ∀ x y : Fin (13 ^ 0), x = y := by
    intro x y
    ext
    have hx : x.1 < 1 := by simp
    have hy : y.1 < 1 := by simp
    omega
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => rfl, ?_, ?_⟩
    · intro i v
      rw [Fintype.card_fin, show (13 ^ 0 - 1) / 6 = 0 from rfl, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro w _ h
      exact h.1 (uno w v)
    · intro a b _ _ _ _ _ _ _ _
      exact absurd (uno a b) ‹_›
  | succ k ih =>
    obtain ⟨col, hs, hb, hl⟩ := ih
    have hmod : Fintype.card (Fin (13 ^ k)) % 6 = 1 := by
      rw [Fintype.card_fin, Nat.pow_mod]; norm_num
    let e : Fin (13 ^ (k + 1)) ≃ Fin 13 × Fin (13 ^ k) :=
      (finCongr (pow_succ' 13 k)).trans finProdFinEquiv.symm
    exact ⟨_, transporta e (lift col) (lift_symm col hs) (lift_bal col hb hmod)
      (lift_libre col hl)⟩

/-- La arista `{i, j}` de `K₄`. -/
def arista (i j : Fin 4) (h : i ≠ j) : (⊤ : SimpleGraph (Fin 4)).edgeSet :=
  ⟨s(i, j), by simpa using h⟩

theorem cw (k : ℕ) : ∃ C : TopEdgeLabeling (Fin (13 ^ k)) (Fin 6), IsBalanced C ∧
    ∀ f : (⊤ : SimpleGraph (Fin 4)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  obtain ⟨col, hs, hb, hl⟩ := existe k
  refine ⟨EdgeLabeling.mk (fun x y _ => col x y) (fun x y _ => hs y x), ?_, ?_⟩
  · intro i v
    have hset : ((EdgeLabeling.mk (G := ⊤) (fun x y _ => col x y) (fun x y _ => hs y x)).labelGraph
        i).neighborSet v = ↑(Finset.univ.filter fun w => w ≠ v ∧ col v w = i) := by
      ext w
      simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, Finset.coe_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨H, h⟩
        exact ⟨(by simpa using H : v ≠ w).symm, h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa using Ne.symm h1, h2⟩
    rw [hset, Set.ncard_coe_finset, hb, Fintype.card_fin]
  · intro f hinj
    have hE : [arista 0 1 (by decide), arista 0 2 (by decide), arista 0 3 (by decide),
        arista 1 2 (by decide), arista 1 3 (by decide), arista 2 3 (by decide)].Nodup := by
      decide
    have hN := hE.map hinj
    have hf : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j h => f.injective.ne h
    exact hl (f 0) (f 1) (f 2) (f 3) (hf 0 1 (by decide)) (hf 0 2 (by decide))
      (hf 0 3 (by decide)) (hf 1 2 (by decide)) (hf 1 3 (by decide)) (hf 2 3 (by decide)) hN

end Aportes.Rainbow811

namespace Erdos811

open Aportes.Rainbow811

/--
Clemen and Wagner [ClWa23]: for every $k \ge 1$ there is a balanced $6$-colouring of $K_{13^k}$
with no rainbow $K_4$.
-/
theorem erdos_811.variants.clemen_wagner (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (13 ^ k)) (Fin 6), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin 4)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  exact cw k

/-- Erdős suggested that every graph might have the rainbow property. This is false: by
[ClWa23], $K_4$ does not have it. -/
theorem erdos_811.variants.k4 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) := by
  have h6 : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    rfl
  intro h
  unfold HasRainbowProperty at h
  rw [h6] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨C, hb, hr⟩ := cw (N + 1)
  have hle : N < 13 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self (by norm_num))
  have hmod : 13 ^ (N + 1) ≡ 1 [MOD 6] := by
    show 13 ^ (N + 1) % 6 = 1 % 6
    rw [Nat.pow_mod]; norm_num
  obtain ⟨f, hf⟩ := hN _ hle.le hmod C hb
  exact hr f hf

end Erdos811

end
