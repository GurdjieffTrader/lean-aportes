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

/-! The definitions `Finset.ContainsSubgraph`, `Hypergraph.extremalNumber`,
`Hypergraph.configurationExtremalNumber` and `Erdos1076.ex` and the statement
`Erdos1076.erdos_1076.variants.five` are copied verbatim from google-deepmind/formal-conjectures (commit
a5c40c8cb), files FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean and
FormalConjectures/ErdosProblems/1076.lean, without the `@[category]` attribute.

* [Gl19] S. Glock, *Triple systems with no three triples spanning at most five points*, Bull. Lond. Math.
  Soc. 51 (2019), pp. 230--236.
-/

open Filter Asymptotics

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Some `m` vertices span at least `k` edges. -/
def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding `e` edges on `v` vertices (not necessarily induced). -/
noncomputable def configurationExtremalNumber (n r v e : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsSubgraph v e

end Hypergraph

namespace Erdos1076

/--
$\mathrm{ex}_3(n,\mathcal{F}_k)$, where $\mathcal{F}_k$ is the family of all $3$-uniform
hypergraphs with $k$ vertices and $k-2$ edges: the maximum number of edges of a $3$-uniform
hypergraph on $n$ vertices in which no $k$ vertices span at least $k-2$ edges.
-/
noncomputable abbrev ex (n k : ℕ) : ℕ :=
  Hypergraph.configurationExtremalNumber n 3 k (k - 2)

end Erdos1076

namespace Glock

open Finset Erdos1076

/-! ### The differences of the diamonds -/

section

/-- The first difference used by the offsets of the diamonds of residue `r`. -/
def start (N r : ℕ) : ℕ :=
  if r = 0 then 4 * N + 8 else if r = 1 then 8 * N + 10 else if r = 2 then 12 * N + 13 else
    if r = 3 then 16 * N + 17 else 20 * N + 22

/-- The smaller offset of the diamond `(r, k)`. -/
def lo (N r k : ℕ) : ℕ := start N r + 2 * (N - 1 - k) + 1

/-- The larger offset of the diamond `(r, k)`. -/
def hi (N r k : ℕ) : ℕ := lo N r k + 4 * k + 4 + r

/-- The five pairs of offsets joined by the diamond `(r, k)`. -/
def Role (N r k s t : ℕ) : Prop :=
  (s = 0 ∧ t = lo N r k) ∨ (s = 0 ∧ t = hi N r k) ∨ (s = lo N r k ∧ t = hi N r k) ∨
    (s = 1 ∧ t = lo N r k) ∨ (s = 1 ∧ t = hi N r k)

lemma start_facts (N r : ℕ) (hr : r < 4) :
    4 * N + 8 ≤ start N r ∧ start N r + 4 * N + r + 2 = start N (r + 1) ∧
      start N (r + 1) ≤ 20 * N + 22 := by
  unfold start
  interval_cases r <;> simp <;> omega

lemma start_mono {N r r' : ℕ} (h : r < r') (hr' : r' < 4) : start N (r + 1) ≤ start N r' := by
  unfold start
  interval_cases r' <;> interval_cases r <;> simp <;> omega

lemma Role.bounds {N r k s t : ℕ} (hr : r < 4) (hk : k < N) (h : Role N r k s t) :
    s + 4 ≤ t ∧ t ≤ 20 * N + 21 := by
  have := start_facts N r hr
  unfold Role hi lo at h
  omega

lemma lo_bounds {N r k : ℕ} (hr : r < 4) (hk : k < N) :
    4 ≤ lo N r k ∧ lo N r k + 4 ≤ hi N r k ∧ hi N r k ≤ 20 * N + 21 := by
  have := start_facts N r hr
  unfold hi lo
  omega

/-- The difference of a pair is either short, or it lies in the block of `r`. -/
lemma Role.block {N r k s t : ℕ} (hr : r < 4) (hk : k < N) (h : Role N r k s t) :
    (t = s + (4 * k + 4 + r) ∧ s = lo N r k ∧ t < s + 4 * N + 8) ∨
      (s + start N r ≤ t ∧ t < s + start N (r + 1)) := by
  have := start_facts N r hr
  unfold Role hi lo at h
  unfold lo
  omega

/-- The differences of all the diamonds are distinct. -/
lemma role_unique {N r k s t r' k' s' t' : ℕ} (hr : r < 4) (hk : k < N) (hr' : r' < 4) (hk' : k' < N)
    (h : Role N r k s t) (h' : Role N r' k' s' t') (e : t + s' = t' + s) :
    r = r' ∧ k = k' ∧ s = s' ∧ t = t' := by
  have f := start_facts N r hr
  have f' := start_facts N r' hr'
  have hrr : r = r' := by
    have b := h.block hr hk
    have b' := h'.block hr' hk'
    rcases lt_trichotomy r r' with hl | hl | hl
    · have := start_mono (N := N) hl hr'
      omega
    · exact hl
    · have := start_mono (N := N) hl hr
      omega
  subst hrr
  unfold Role hi lo at h h'
  generalize start N r = q at *
  rcases h with h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' <;> omega

end

/-! ### The upper bound -/

section

/-- Any three distinct triples span at least six points. -/
def Sparse {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, e ≠ f → e ≠ g → f ≠ g → 5 < (e ∪ f ∪ g).card

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

lemma card_union_le_of_pair {P f : Finset V} (S : Finset V) (hf : f.card = 3) (hP : P.card = 2)
    (hPf : P ⊆ f) (hPS : P ⊆ S) : (S ∪ f).card ≤ S.card + 1 := by
  have h1 := card_union_add_card_inter S f
  have h2 : 2 ≤ (S ∩ f).card := hP ▸ card_le_card (subset_inter hPS hPf)
  omega

lemma codeg_le (hu : ∀ e ∈ H, e.card = 3) (hs : Sparse H) {P : Finset V} (hP : P.card = 2) :
    #{e ∈ H | P ⊆ e} ≤ 2 := by
  by_contra h
  obtain ⟨e, f, g, he, hf, hg, h1, h2, h3⟩ := two_lt_card_iff.1 (not_le.1 h)
  simp only [mem_filter] at he hf hg
  have h4 := hs e he.1 f hf.1 g hg.1 h1 h2 h3
  have h5 := card_union_le_of_pair e (hu f hf.1) hP hf.2 he.2
  have h6 := card_union_le_of_pair (e ∪ f) (hu g hg.1) hP hg.2 (he.2.trans subset_union_left)
  have := hu e he.1
  omega

lemma shared_le (hu : ∀ e ∈ H, e.card = 3) (hs : Sparse H) {e : Finset V} (he : e ∈ H) :
    #{P ∈ e.powersetCard 2 | 1 < #{f ∈ H | P ⊆ f}} ≤ 1 := by
  rw [card_le_one]
  intro P hP Q hQ
  simp only [mem_filter, mem_powersetCard] at hP hQ
  by_contra hPQ
  obtain ⟨f, hf, hfe⟩ := exists_mem_ne hP.2 e
  obtain ⟨g, hg, hge⟩ := exists_mem_ne hQ.2 e
  simp only [mem_filter] at hf hg
  have hec := hu e he
  by_cases hfg : f = g
  · subst hfg
    have h1 : P ⊂ P ∪ Q := by
      refine subset_union_left.ssubset_of_ne fun h => hPQ ?_
      exact (eq_of_subset_of_card_le (h ▸ subset_union_right) (by omega)).symm
    have h2 := card_lt_card h1
    have h3 : P ∪ Q = e := eq_of_subset_of_card_le (union_subset hP.1.1 hQ.1.1) (by omega)
    have h4 : P ∪ Q = f := eq_of_subset_of_card_le (union_subset hf.2 hg.2) (by rw [hu f hf.1]; omega)
    exact hfe (h4.symm.trans h3)
  · have h4 := hs e he f hf.1 g hg.1 hfe.symm hge.symm hfg
    have h5 := card_union_le_of_pair e (hu f hf.1) hP.1.2 hf.2 hP.1.1
    have h6 := card_union_le_of_pair (e ∪ f) (hu g hg.1) hQ.1.2 hg.2 (hQ.1.1.trans subset_union_left)
    omega

/-- `5 |H| ≤ 2 * (n choose 2)`. -/
theorem upper [Fintype V] (hu : ∀ e ∈ H, e.card = 3) (hs : Sparse H) :
    5 * H.card ≤ 2 * (Fintype.card V).choose 2 := by
  let w : Finset V → ℕ := fun P => if 1 < #{f ∈ H | P ⊆ f} then 1 else 2
  have h1 : ∀ e ∈ H, 5 ≤ ∑ P ∈ e.powersetCard 2, w P := by
    intro e he
    have h2 := shared_le hu hs he
    have h3 : ∑ P ∈ e.powersetCard 2, w P + #{P ∈ e.powersetCard 2 | 1 < #{f ∈ H | P ⊆ f}} = 6 := by
      rw [card_filter, ← sum_add_distrib]
      rw [sum_congr rfl (g := fun _ => 2) (by intro P _; simp only [w]; split_ifs <;> rfl)]
      rw [sum_const, card_powersetCard, hu e he]; rfl
    omega
  calc 5 * H.card = ∑ _e ∈ H, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ H, ∑ P ∈ e.powersetCard 2, w P := sum_le_sum h1
    _ = ∑ P ∈ (univ : Finset V).powersetCard 2, ∑ _e ∈ H with P ⊆ _e, w P := by
        refine sum_comm' fun e P => ?_
        simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
        tauto
    _ ≤ ∑ _P ∈ (univ : Finset V).powersetCard 2, 2 := by
        refine sum_le_sum fun P hP => ?_
        have h2 := codeg_le hu hs (mem_powersetCard.1 hP).2
        rw [sum_const, smul_eq_mul]
        simp only [w]; split_ifs <;> omega
    _ = 2 * (Fintype.card V).choose 2 := by
        rw [sum_const, card_powersetCard, smul_eq_mul, mul_comm, card_univ]

end

/-! ### The cyclic system -/

section

variable {N : ℕ}

instance : NeZero (40 * N + 43) := ⟨by omega⟩

lemma cast_inj' {a b : ℕ} (ha : a < 40 * N + 43) (hb : b < 40 * N + 43)
    (h : (a : ZMod (40 * N + 43)) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b _).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The triple `{x + j, x + lo, x + hi}`, for `j = 0, 1`. -/
def tri (N r k : ℕ) (x : ZMod (40 * N + 43)) (j : ℕ) : Finset (ZMod (40 * N + 43)) :=
  {x + (j : ℕ), x + (lo N r k : ℕ), x + (hi N r k : ℕ)}

lemma mem_tri {r k j : ℕ} {x u : ZMod (40 * N + 43)} :
    u ∈ tri N r k x j ↔ ∃ c : ℕ, (c = j ∨ c = lo N r k ∨ c = hi N r k) ∧ u = x + (c : ℕ) := by
  simp [tri]

/-- Two points of a diamond and of a triple determine the diamond. -/
lemma key {r k r' k' j c d : ℕ} {x y u v : ZMod (40 * N + 43)} (hr : r < 4) (hk : k < N)
    (hr' : r' < 4) (hk' : k' < N) (hj : j < 2)
    (hc : c = 0 ∨ c = 1 ∨ c = lo N r k ∨ c = hi N r k)
    (hd : d = 0 ∨ d = 1 ∨ d = lo N r k ∨ d = hi N r k)
    (hu : u = x + (c : ℕ)) (hv : v = x + (d : ℕ)) (huv : u ≠ v)
    (hu' : u ∈ tri N r' k' y j) (hv' : v ∈ tri N r' k' y j) : r = r' ∧ k = k' ∧ x = y := by
  obtain ⟨c', hc', e1⟩ := mem_tri.1 hu'
  obtain ⟨d', hd', e2⟩ := mem_tri.1 hv'
  have hne : c' ≠ d' := by rintro rfl; exact huv (e1.trans e2.symm)
  have b := lo_bounds hr hk
  have b' := lo_bounds hr' hk'
  wlog hlt : c' < d' generalizing c d c' d' u v
  · exact this hd hc hv hu huv.symm hv' hu' d' hd' e2 c' hc' e1 hne.symm (by omega)
  have h' : Role N r' k' c' d' := by unfold Role; omega
  have h3 : ((d + c' : ℕ) : ZMod (40 * N + 43)) = ((d' + c : ℕ) : ZMod (40 * N + 43)) := by
    push_cast
    linear_combination (hu.symm.trans e1) * (-1) + hv.symm.trans e2
  have h4 := cast_inj' (by omega) (by omega) h3
  have h5 := h'.bounds hr' hk'
  have h : Role N r k c d := by unfold Role; omega
  obtain ⟨h6, h7, h8, -⟩ := role_unique hr hk hr' hk' h h' h4
  refine ⟨h6, h7, ?_⟩
  subst h8
  exact add_right_cancel (hu.symm.trans e1)

lemma card_tri {r k j : ℕ} (hr : r < 4) (hk : k < N) (hj : j < 2) (x : ZMod (40 * N + 43)) :
    (tri N r k x j).card = 3 := by
  have b := lo_bounds hr hk
  have aux : ∀ a b : ℕ, a < b → b ≤ 20 * N + 21 → x + (a : ℕ) ≠ x + (b : ℕ) := by
    intro a b h1 h2 h
    have := cast_inj' (by omega) (by omega) (add_left_cancel h)
    omega
  exact card_eq_three.2 ⟨_, _, _, aux _ _ (by omega) (by omega), aux _ _ (by omega) (by omega),
    aux _ _ (by omega) (by omega), rfl⟩

lemma tri_dia {r k j : ℕ} (hj : j < 2) {x u : ZMod (40 * N + 43)} (hu : u ∈ tri N r k x j) :
    ∃ c : ℕ, (c = 0 ∨ c = 1 ∨ c = lo N r k ∨ c = hi N r k) ∧ u = x + (c : ℕ) := by
  obtain ⟨c, hc, h⟩ := mem_tri.1 hu
  exact ⟨c, by omega, h⟩

lemma tri_inj {r k r' k' j j' : ℕ} {x y : ZMod (40 * N + 43)} (hr : r < 4) (hk : k < N)
    (hr' : r' < 4) (hk' : k' < N) (hj : j < 2) (hj' : j' < 2)
    (h : tri N r k x j = tri N r' k' y j') : r = r' ∧ k = k' ∧ x = y ∧ j = j' := by
  have h1 : 1 < (tri N r k x j).card := by rw [card_tri hr hk hj]; norm_num
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h1
  obtain ⟨c, hc, e1⟩ := tri_dia hj hu
  obtain ⟨d, hd, e2⟩ := tri_dia hj hv
  obtain ⟨rfl, rfl, rfl⟩ := key hr hk hr' hk' hj' hc hd e1 e2 huv (h ▸ hu) (h ▸ hv)
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨c, hc, e⟩ := mem_tri.1 (h ▸ mem_tri.2 ⟨j, Or.inl rfl, rfl⟩ : x + (j : ℕ) ∈ tri N r k x j')
  have b := lo_bounds hr hk
  have := cast_inj' (by omega) (by omega) (add_left_cancel e)
  omega

/-- The cyclic triple system. -/
def cyc (N : ℕ) : Finset (Finset (ZMod (40 * N + 43))) :=
  (((range 4 ×ˢ range N) ×ˢ univ) ×ˢ range 2).image fun p => tri N p.1.1.1 p.1.1.2 p.1.2 p.2

lemma mem_cyc {e : Finset (ZMod (40 * N + 43))} :
    e ∈ cyc N ↔ ∃ r < 4, ∃ k < N, ∃ x, ∃ j < 2, tri N r k x j = e := by
  simp only [cyc, mem_image, mem_product, mem_range, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨r, k, x, j, ⟨⟨h1, h2⟩, h3⟩, h⟩; exact ⟨r, h1, k, h2, x, j, h3, h⟩
  · rintro ⟨r, h1, k, h2, x, j, h3, h⟩; exact ⟨r, k, x, j, ⟨⟨h1, h2⟩, h3⟩, h⟩

lemma card_cyc : (cyc N).card = 8 * N * (40 * N + 43) := by
  rw [cyc, card_image_of_injOn]
  · simp only [card_product, card_range, card_univ, ZMod.card]; ring
  · rintro ⟨⟨⟨r, k⟩, x⟩, j⟩ hp ⟨⟨⟨r', k'⟩, x'⟩, j'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_univ, and_true] at hp hp'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tri_inj hp.1.1 hp.1.2 hp'.1.1 hp'.1.2 hp.2 hp'.2 h
    rfl

lemma uniform_cyc : ∀ e ∈ cyc N, e.card = 3 := by
  intro e he
  obtain ⟨r, hr, k, hk, x, j, hj, rfl⟩ := mem_cyc.1 he
  exact card_tri hr hk hj x

/-- If two triples share two points, no third triple lies within one more point. -/
lemma no_third {e f g : Finset (ZMod (40 * N + 43))} (he : e ∈ cyc N) (hf : f ∈ cyc N)
    (hg : g ∈ cyc N) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (h2 : 1 < (e ∩ f).card) :
    5 < (e ∪ f ∪ g).card := by
  by_contra h
  have ce := uniform_cyc e he
  have cf := uniform_cyc f hf
  have cg := uniform_cyc g hg
  have h4 : 3 < (e ∪ f).card := by
    rw [← ce]
    refine card_lt_card (subset_union_left.ssubset_of_ne fun h => hef ?_)
    exact (eq_of_subset_of_card_le (h ▸ subset_union_right) (by omega)).symm
  have h5 := card_union_add_card_inter (e ∪ f) g
  obtain ⟨r, hr, k, hk, x, j, hj, rfl⟩ := mem_cyc.1 he
  obtain ⟨r', hr', k', hk', x', j', hj', rfl⟩ := mem_cyc.1 hf
  obtain ⟨r'', hr'', k'', hk'', x'', j'', hj'', rfl⟩ := mem_cyc.1 hg
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h2
  rw [mem_inter] at hu hv
  obtain ⟨c, hc, e1⟩ := tri_dia hj hu.1
  obtain ⟨d, hd, e2⟩ := tri_dia hj hv.1
  obtain ⟨rfl, rfl, rfl⟩ := key hr hk hr' hk' hj' hc hd e1 e2 huv hu.2 hv.2
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < ((tri N r k x j ∪ tri N r k x j') ∩
    tri N r'' k'' x'' j'').card by omega)
  rw [mem_inter, mem_union] at hu hv
  obtain ⟨c, hc, e1⟩ := hu.1.elim (tri_dia hj) (tri_dia hj')
  obtain ⟨d, hd, e2⟩ := hv.1.elim (tri_dia hj) (tri_dia hj')
  obtain ⟨rfl, rfl, rfl⟩ := key hr hk hr'' hk'' hj'' hc hd e1 e2 huv hu.2 hv.2
  have h6 : j ≠ j' := fun h => hef (by rw [h])
  have h7 : j ≠ j'' := fun h => heg (by rw [h])
  have h8 : j' ≠ j'' := fun h => hfg (by rw [h])
  omega

lemma sparse_cyc : Sparse (cyc N) := by
  intro e he f hf g hg hef heg hfg
  by_cases h1 : 1 < (e ∩ f).card
  · exact no_third he hf hg hef heg hfg h1
  by_cases h2 : 1 < (e ∩ g).card
  · have := no_third he hg hf heg hef hfg.symm h2
    rwa [union_right_comm] at this
  by_cases h3 : 1 < (f ∩ g).card
  · have := no_third hf hg he hfg hef.symm heg.symm h3
    rwa [union_comm, ← union_assoc] at this
  have ce := uniform_cyc e he
  have cf := uniform_cyc f hf
  have cg := uniform_cyc g hg
  have h4 := card_union_add_card_inter e f
  have h5 := card_union_add_card_inter (e ∪ f) g
  have h6 : ((e ∪ f) ∩ g).card ≤ (e ∩ g).card + (f ∩ g).card := by
    rw [union_inter_distrib_right]; exact card_union_le _ _
  omega

/-- For `40 * N + 43 ≤ n` there is a sparse system of `8 * N * (40 * N + 43)` triples on `n` points. -/
theorem lower {n : ℕ} (h : 40 * N + 43 ≤ n) : ∃ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) ∧ Sparse H ∧ H.card = 8 * N * (40 * N + 43) := by
  have hc : Fintype.card (ZMod (40 * N + 43)) ≤ Fintype.card (Fin n) := by simpa [ZMod.card] using h
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨(cyc N).map (mapEmbedding φ).toEmbedding, ?_, ?_, by rw [card_map, card_cyc]⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    simpa using uniform_cyc e' he'
  · intro e he f hf g hg hef heg hfg
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    obtain ⟨f', hf', rfl⟩ := mem_map.1 hf
    obtain ⟨g', hg', rfl⟩ := mem_map.1 hg
    have := sparse_cyc e' he' f' hf' g' hg' (fun h => hef (by rw [h])) (fun h => heg (by rw [h]))
      (fun h => hfg (by rw [h]))
    simpa [← map_union] using this

end

/-! ### The extremal number -/

section

open Finset Erdos1076

lemma sparse_iff {V : Type*} [DecidableEq V] [Fintype V] (h5 : 5 ≤ Fintype.card V)
    (H : Finset (Finset V)) : ¬ H.ContainsSubgraph 5 3 ↔ Sparse H := by
  constructor
  · intro h e he f hf g hg hef heg hfg
    by_contra hc
    obtain ⟨S, hS, hS5⟩ := exists_superset_card_eq (not_lt.1 hc) h5
    refine h ⟨S, hS5, ?_⟩
    rw [union_subset_iff, union_subset_iff] at hS
    exact two_lt_card.2 ⟨e, mem_filter.2 ⟨he, hS.1.1⟩, f, mem_filter.2 ⟨hf, hS.1.2⟩, g,
      mem_filter.2 ⟨hg, hS.2⟩, hef, heg, hfg⟩
  · rintro h ⟨S, hS5, hS⟩
    obtain ⟨e, he, f, hf, g, hg, hef, heg, hfg⟩ := two_lt_card.1 hS
    rw [mem_filter] at he hf hg
    have h1 := h e he.1 f hf.1 g hg.1 hef heg hfg
    have h2 := card_le_card (union_subset (union_subset he.2 hf.2) hg.2)
    omega

lemma card_le_ex {n : ℕ} (hn : 5 ≤ n) {H : Finset (Finset (Fin n))} (hu : ∀ e ∈ H, e.card = 3)
    (hs : Sparse H) : H.card ≤ ex n 5 := by
  unfold ex Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  refine le_sup (f := Finset.card) ?_
  simp only [mem_filter, mem_powerset]
  refine ⟨fun e he => ?_, ?_⟩
  · exact mem_powersetCard.2 ⟨subset_univ _, hu e he⟩
  · exact (sparse_iff (by simpa using hn) H).2 hs

/-- `5 * ex n 5 ≤ n * (n - 1)`. -/
theorem ex_le {n : ℕ} (hn : 5 ≤ n) : 5 * ex n 5 ≤ n * (n - 1) := by
  have h : ex n 5 ≤ n * (n - 1) / 5 := by
    unfold ex Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    refine Finset.sup_le fun H hH => ?_
    simp only [mem_filter, mem_powerset] at hH
    have hs := (sparse_iff (by simpa using hn) H).1 hH.2
    have := upper (fun e he => (mem_powersetCard.1 (hH.1 he)).2) hs
    rw [Fintype.card_fin, Nat.choose_two_right] at this
    have h2 := Nat.div_mul_le_self (n * (n - 1)) 2
    omega
  omega

/-- The extremal number is `n ^ 2 / 5` up to an error of at most `25 * n`. -/
theorem abs_ex_sub_le {n : ℕ} (hn : 83 ≤ n) :
    |(ex n 5 : ℝ) - (n : ℝ) ^ 2 / 5| ≤ (25 * n : ℝ) := by
  obtain ⟨N, hN1, hN2⟩ : ∃ N, 40 * N + 43 ≤ n ∧ n ≤ 40 * N + 82 := ⟨(n - 43) / 40, by omega, by omega⟩
  obtain ⟨H, hu, hs, hc⟩ := lower hN1
  have h1 := hc ▸ card_le_ex (by omega) hu hs
  have h2 := ex_le (n := n) (by omega)
  have h3 : 5 * ex n 5 ≤ n * n := h2.trans (Nat.mul_le_mul_left _ (by omega))
  have h1' : (8 * N * (40 * N + 43) : ℝ) ≤ ex n 5 := by exact_mod_cast h1
  have h3' : (5 * ex n 5 : ℝ) ≤ n * n := by exact_mod_cast h3
  have h4 : (n : ℝ) ≤ 40 * N + 82 := by exact_mod_cast hN2
  have h5 : (83 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5)]
  · nlinarith

theorem main :
    (fun n : ℕ ↦ (ex n 5 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 5 := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [eventually_ge_atTop 83, eventually_ge_atTop ⌈125 / c⌉₊] with n h1 h2
  have h3 : 125 / c ≤ n := Nat.ceil_le.1 h2
  rw [div_le_iff₀ hc] at h3
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 5)]
  refine (abs_ex_sub_le h1).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h3 h0]

end

end Glock

namespace Erdos1076

/--
Glock [Gl19] proved that the maximum number of edges of a $3$-uniform hypergraph on $n$ vertices
in which no three edges span at most five vertices is $(1+o(1))\frac{n^2}{5}$.
-/
theorem erdos_1076.variants.five :
    (fun n : ℕ ↦ (ex n 5 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 5 :=
  Glock.main

end Erdos1076
