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

/-! The definition `SimpleGraph.IsKConnected` and the statement
`thomassen_line_graph_conjecture.variants.seven_connected` are copied verbatim from
google-deepmind/formal-conjectures (commit eba4bb653),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean and
FormalConjectures/Other/ThomassenLineGraphConjecture.lean, without the `@[category]` attribute.

* [Zh91] S. Zhan, *On hamiltonian line graphs and connectivity*, Discrete Math. 89 (1991),
  pp. 89--95. -/

namespace SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices.

Mathlib has `SimpleGraph.IsEdgeConnected`, but it has no vertex connectivity. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

end SimpleGraph

/-!
# Every 7-connected line graph is Hamiltonian

Zhan (Discrete Math. 89, 1991): if the line graph of a finite simple graph `G` is `7`-connected,
then it is Hamiltonian. This is a solved case of Thomassen's conjecture, which asks for `4`.

Let `W` be the set of vertices of degree at least `4`. Every edge has an end in `W`, and a vertex
outside `W` has all its neighbours in `W`.

* `exists_pack` and `exists_even_connected`: a packing theorem for a family of finite subsets of `W`.
  If every partition of `W` into `m ≥ 2` parts is crossed by at least `2 m` members, then one can
  choose some members and a pair of points in each of them so that the pairs form a connected graph
  on `W` with even degrees. It is a hypergraph version of the theorem of Nash-Williams and Tutte on
  disjoint spanning trees, proved by exchanges of vectors over `ZMod 2`.
* `cross_ge`: the hypothesis holds for the edges inside `W` and the neighbourhoods of the vertices
  outside `W`, by counting the edges of the cuts of `G`.
* `exists_closed_trail` turns the chosen pairs into a closed trail of `G` through all of `W`.
* `hamiltonian_of_trail`: a closed trail that meets every edge gives a Hamiltonian cycle in the line
  graph (the easy half of the theorem of Harary and Nash-Williams, 1965).
-/

namespace ZhanLineGraph

open Finset SimpleGraph

/- ### Packing by exchanges -/

section Packing

variable {K M E ι : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype E] [DecidableEq E]
  [Fintype ι] [DecidableEq ι]

variable (K) in
/-- The classes `F i` are disjoint, every member `e` of a class carries an allowed vector `v e`, and
the vectors of each class are linearly independent. -/
structure IsPack (A : E → Set M) (F : ι → Finset E) (v : E → M) : Prop where
  disj : ∀ i j e, e ∈ F i → e ∈ F j → i = j
  mem : ∀ i, ∀ e ∈ F i, v e ∈ A e
  indep : ∀ i, LinearIndepOn K v (F i : Set E)

omit [Fintype E] [Fintype ι] in
lemma IsPack.replace {A : E → Set M} {F : ι → Finset E} {v : E → M} (h : IsPack K A F v)
    {e : E} (he : ∀ i, e ∉ F i) {w : M} (hw : w ∈ A e) {i : ι} {B : Finset E} (hB : B ⊆ F i)
    (hs : w ∉ Submodule.span K (v '' (B : Set E))) :
    IsPack K A (Function.update F i (insert e B)) (Function.update v e w) := by
  have key : ∀ j f, f ∈ Function.update F i (insert e B) j →
      (f = e ∧ j = i) ∨ (f ≠ e ∧ f ∈ F j) := by
    intro j f hf
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨fun h' => he j (h' ▸ hB hf), hB hf⟩
    · rw [Function.update_of_ne hj] at hf
      exact Or.inr ⟨fun h' => he j (h' ▸ hf), hf⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j k f hj hk
    rcases key j f hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key k f hk with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h2, h4]
    · exact absurd h1 h3
    · exact absurd h3 h1
    · exact h.disj j k f h2 h4
  · intro j f hf
    rcases key j f hf with ⟨rfl, -⟩ | ⟨h1, h2⟩
    · simpa using hw
    · rw [Function.update_of_ne h1]
      exact h.mem j f h2
  · intro j
    by_cases hj : j = i
    · subst hj
      have heB : e ∉ (B : Set E) := fun h' => he j (hB h')
      have hc : Set.EqOn v (Function.update v e w) (B : Set E) := fun f hf => by
        rw [Function.update_of_ne]
        rintro rfl
        exact heB hf
      rw [Function.update_self, Finset.coe_insert, linearIndepOn_insert heB]
      refine ⟨((h.indep j).mono (Finset.coe_subset.2 hB)).congr hc, ?_⟩
      rw [Function.update_self, ← hc.image_eq]
      exact hs
    · rw [Function.update_of_ne hj]
      refine (h.indep j).congr fun f hf => ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact he j hf

omit [Fintype E] [DecidableEq E] in
lemma size_update (F : ι → Finset E) (i : ι) (C : Finset E) :
    ∑ j, (Function.update F i C j).card + (F i).card = ∑ j, (F j).card + C.card := by
  rw [← add_sum_erase univ (fun j => (Function.update F i C j).card) (mem_univ i),
    ← add_sum_erase univ (fun j => (F j).card) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (Function.update F i C j).card = ∑ j ∈ univ.erase i, (F j).card :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self]
  omega

omit [Fintype E] in
/-- A vector of the span is in the span of the members that it can replace. -/
lemma mem_span_replaceable {F : Finset E} {v : E → M} (h : LinearIndepOn K v (F : Set E)) {w : M}
    (hw : w ∈ Submodule.span K (v '' (F : Set E))) :
    w ∈ Submodule.span K
      (v '' {f | f ∈ F ∧ w ∉ Submodule.span K (v '' ((F.erase f : Finset E) : Set E))}) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := K)).1 hw
  have key : ∀ f ∈ F, c f ≠ 0 → w ∉ Submodule.span K (v '' ((F.erase f : Finset E) : Set E)) := by
    intro f hf hcf hw'
    have h1 : c f • v f = w - ∑ g ∈ F.erase f, c g • v g := by
      rw [← hc, ← add_sum_erase F _ hf, add_sub_cancel_right]
    have h2 : c f • v f ∈ Submodule.span K (v '' ((F.erase f : Finset E) : Set E)) := by
      rw [h1]
      refine Submodule.sub_mem _ hw' (Submodule.sum_mem _ fun g hg => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    have h3 := (Submodule.smul_mem_iff _ hcf).1 h2
    rw [coe_erase] at h3
    exact linearIndepOn_iff_notMem_span.1 h f hf h3
  rw [← hc]
  refine Submodule.sum_mem _ fun f hf => ?_
  by_cases hcf : c f = 0
  · rw [hcf, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, ⟨hf, ?_⟩, rfl⟩)
    rw [hc]
    exact key f hf hcf

variable (K) in
/-- An exchange: an unused member `e`, with the allowed vector `w`, takes the place of `f`. -/
def Step (A : E → Set M) (s t : (ι → Finset E) × (E → M)) : Prop :=
  ∃ i e f w, (∀ j, e ∉ s.1 j) ∧ w ∈ A e ∧ f ∈ s.1 i ∧
    w ∉ Submodule.span K (s.2 '' (((s.1 i).erase f : Finset E) : Set E)) ∧
    t = (Function.update s.1 i (insert e ((s.1 i).erase f)), Function.update s.2 e w)

variable (K) in
theorem exists_pack (A : E → Set M) :
    ∃ (F : ι → Finset E) (v : E → M) (D : Set E), IsPack K A F v ∧
      (∀ e, (∀ i, e ∉ F i) → e ∈ D) ∧
      ∀ i, Submodule.span K (⋃ e ∈ D, A e) ≤ Submodule.span K (v '' {e | e ∈ F i ∧ e ∈ D}) := by
  classical
  let P : ℕ → Prop := fun n => ∃ (F : ι → Finset E) (v : E → M), IsPack K A F v ∧
    ∑ j, (F j).card = n
  have hP0 : P 0 := ⟨fun _ => ∅, fun _ => 0, ⟨by simp, by simp, by simp⟩, by simp⟩
  have hPb : ∀ n, P n → n ≤ Fintype.card ι * Fintype.card E := by
    rintro n ⟨F, v, -, rfl⟩
    calc ∑ j, (F j).card ≤ ∑ _j : ι, Fintype.card E := sum_le_sum fun j _ => card_le_univ _
      _ = _ := by simp
  obtain ⟨F₀, v₀, h₀, hsz⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hmax : ∀ (F : ι → Finset E) (v : E → M), IsPack K A F v →
      ∑ j, (F j).card ≤ ∑ j, (F₀ j).card := by
    intro F v h
    rw [hsz]
    exact Nat.le_findGreatest (hPb _ ⟨F, v, h, rfl⟩) ⟨F, v, h, rfl⟩
  let R := Relation.ReflTransGen (Step (ι := ι) K A) (F₀, v₀)
  let D : Set E := {e | ∃ s, R s ∧ ∀ i, e ∉ s.1 i}
  -- every state that can be reached is a packing of maximum size
  have hstep : ∀ s t, IsPack K A s.1 s.2 → Step (ι := ι) K A s t →
      IsPack K A t.1 t.2 ∧ ∑ j, (t.1 j).card = ∑ j, (s.1 j).card := by
    rintro s t hs ⟨i, e, f, w, he, hw, hf, hwf, rfl⟩
    refine ⟨hs.replace he hw (erase_subset _ _) hwf, ?_⟩
    have h1 := size_update s.1 i (insert e ((s.1 i).erase f))
    have h2 : (insert e ((s.1 i).erase f)).card = (s.1 i).card := by
      rw [card_insert_of_notMem fun h => he i (mem_of_mem_erase h), card_erase_add_one hf]
    simp only
    omega
  have hreach : ∀ s, R s → IsPack K A s.1 s.2 ∧ ∑ j, (s.1 j).card = ∑ j, (F₀ j).card := by
    intro s hs
    induction hs with
    | refl => exact ⟨h₀, rfl⟩
    | tail _ hst ih =>
      have := hstep _ _ ih.1 hst
      exact ⟨this.1, this.2.trans ih.2⟩
  -- an allowed vector of an unused member is spanned by the members of `D`
  have hspan : ∀ s, R s → ∀ e, (∀ i, e ∉ s.1 i) → ∀ w ∈ A e, ∀ i,
      w ∈ Submodule.span K (s.2 '' {f | f ∈ s.1 i ∧ f ∈ D}) := by
    intro s hs e he w hw i
    obtain ⟨hp, hcard⟩ := hreach s hs
    have hin : w ∈ Submodule.span K (s.2 '' (s.1 i : Set E)) := by
      by_contra hw'
      have h1 := hmax _ _ (hp.replace he hw (Subset.refl _) hw')
      have h2 := size_update s.1 i (insert e (s.1 i))
      rw [card_insert_of_notMem (he i)] at h2
      omega
    refine Submodule.span_mono (Set.image_mono ?_) (mem_span_replaceable (hp.indep i) hin)
    rintro f ⟨hf, hwf⟩
    refine ⟨hf, _, Relation.ReflTransGen.tail hs ⟨i, e, f, w, he, hw, hf, hwf, rfl⟩, ?_⟩
    intro j hj
    have hef : f ≠ e := fun h => he i (h ▸ hf)
    by_cases hji : j = i
    · subst hji
      simp [hef] at hj
    · simp only [Function.update_of_ne hji] at hj
      exact hji (hp.disj _ _ _ hj hf)
  have hdown : ∀ s, R s → ∀ i, Submodule.span K (s.2 '' {f | f ∈ s.1 i ∧ f ∈ D}) ≤
      Submodule.span K (v₀ '' {f | f ∈ F₀ i ∧ f ∈ D}) := by
    intro s hs
    induction hs with
    | refl => exact fun i => le_rfl
    | @tail s t hs hst ih =>
      intro i
      refine le_trans ?_ (ih i)
      obtain ⟨j, e, f, w, he, hw, hf, hwf, rfl⟩ := hst
      rw [Submodule.span_le]
      rintro _ ⟨g, ⟨hg, hgD⟩, rfl⟩
      by_cases hge : g = e
      · subst hge
        simp only [Function.update_self]
        exact hspan s hs g he w hw i
      · simp only [Function.update_of_ne hge]
        refine Submodule.subset_span ⟨g, ⟨?_, hgD⟩, rfl⟩
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, mem_insert, hge, false_or] at hg
          exact mem_of_mem_erase hg
        · simpa only [Function.update_of_ne hij] using hg
  refine ⟨F₀, v₀, D, h₀, fun e he => ⟨_, Relation.ReflTransGen.refl, he⟩, fun i => ?_⟩
  rw [Submodule.span_le]
  intro w hw
  obtain ⟨e, ⟨s, hs, he⟩, hw⟩ := Set.mem_iUnion₂.1 hw
  exact hdown s hs i (hspan s hs e he w hw i)

end Packing

/- ### Partitions -/

section Partition

variable {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- The vector over `ZMod 2` of a pair of points. -/
def pv (a b : W) : W → ZMod 2 := Pi.single a 1 + Pi.single b 1

omit [Fintype W] in
lemma pv_self (a : W) : pv a a = 0 := by
  funext w
  simp only [pv, Pi.add_apply, Pi.zero_apply]
  generalize (Pi.single a 1 : W → ZMod 2) w = x
  revert x
  decide

omit [Fintype W] in
lemma pv_comm (a b : W) : pv a b = pv b a := add_comm _ _

omit [Fintype W] in
lemma pv_add (a b c : W) : pv a b + pv b c = pv a c := by
  funext w
  simp only [pv, Pi.add_apply]
  generalize (Pi.single a 1 : W → ZMod 2) w = x
  generalize (Pi.single b 1 : W → ZMod 2) w = y
  generalize (Pi.single c 1 : W → ZMod 2) w = z
  revert x y z
  decide

omit [Fintype W] in
lemma single_eq (a b : W) : (Pi.single a 1 : W → ZMod 2) = pv a b + Pi.single b 1 := by
  funext w
  simp only [pv, Pi.add_apply]
  generalize (Pi.single a 1 : W → ZMod 2) w = x
  generalize (Pi.single b 1 : W → ZMod 2) w = y
  revert x y
  decide

open Classical in
/-- The number, modulo two, of points of `g` in a vector. -/
noncomputable def func (g : W → Prop) : (W → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ w ∈ univ.filter g, LinearMap.proj w

open Classical in
lemma func_pv (g : W → Prop) (a b : W) :
    func g (pv a b) = (if g a then 1 else 0) + (if g b then 1 else 0) := by
  rw [func, LinearMap.sum_apply]
  simp only [LinearMap.proj_apply, pv, Pi.add_apply, sum_add_distrib]
  simp [Pi.single_apply]

omit [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] in
lemma finrank_span_indep {v : E → W → ZMod 2} {F : Finset E}
    (h : LinearIndepOn (ZMod 2) v (F : Set E)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (F : Set E))) = F.card := by
  have h1 : LinearIndependent (ZMod 2) (fun x : F => v x) := h
  have h2 := finrank_span_eq_card h1
  rw [Fintype.card_coe] at h2
  rw [← h2, Set.image_eq_range]
  rfl

theorem exists_even_connected [Nonempty W] (N : E → Finset W)
    (hN : ∀ c : W → W, 2 ≤ (univ.image c).card → ∀ C : Finset E,
      (∀ e, ∀ a ∈ N e, ∀ b ∈ N e, c a ≠ c b → e ∈ C) → 2 * (univ.image c).card ≤ C.card) :
    ∃ (X : Finset E) (p q : E → W),
      (∀ e ∈ X, p e ∈ N e ∧ q e ∈ N e ∧ p e ≠ q e) ∧ ∑ e ∈ X, pv (p e) (q e) = 0 ∧
      ∀ g : W → Prop, (∀ e ∈ X, (g (p e) ↔ g (q e))) → ∀ a b, g a → g b := by
  classical
  let A : E → Set (W → ZMod 2) := fun e =>
    {x | ∃ a b, a ∈ N e ∧ b ∈ N e ∧ a ≠ b ∧ x = pv a b}
  obtain ⟨F, v, D, hP, hD, hspan⟩ := exists_pack (ι := Fin 2) (ZMod 2) A
  set U := Submodule.span (ZMod 2) (⋃ e ∈ D, A e) with hU
  have hUeq : ∀ i, Submodule.span (ZMod 2) (v '' (((F i).filter (· ∈ D) : Finset E) : Set E)) = U := by
    intro i
    rw [coe_filter]
    refine le_antisymm ?_ (hspan i)
    rw [Submodule.span_le]
    rintro _ ⟨e, ⟨he, hd⟩, rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨e, hd, hP.mem i e he⟩)
  -- the partition of `W` given by `U`
  let r : Setoid W := ⟨fun a b => pv a b ∈ U, fun a => by rw [pv_self]; exact U.zero_mem,
    fun {a b} h => by rw [pv_comm]; exact h,
    fun {a b c} h h' => by rw [← pv_add a b c]; exact U.add_mem h h'⟩
  let c : W → W := fun a => (Quotient.mk r a).out
  have hc : ∀ a, pv a (c a) ∈ U := fun a => by
    rw [pv_comm]
    exact Quotient.mk_out (s := r) a
  have hc' : ∀ a b, pv a b ∈ U → c a = c b := fun a b h =>
    congrArg Quotient.out (Quotient.sound (s := r) h)
  have hdim : Fintype.card W ≤ Module.finrank (ZMod 2) U + (univ.image c).card := by
    let T : Finset (W → ZMod 2) := (univ.image c).image fun t => Pi.single t 1
    have htop : (⊤ : Submodule (ZMod 2) (W → ZMod 2)) ≤ U ⊔ Submodule.span (ZMod 2) (T : Set _) := by
      rw [← (Pi.basisFun (ZMod 2) W).span_eq, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [Pi.basisFun_apply, single_eq w (c w)]
      refine Submodule.add_mem_sup (hc w) (Submodule.subset_span ?_)
      exact mem_coe.2 (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ w)))
    have h1 : Module.finrank (ZMod 2) (W → ZMod 2) ≤
        Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) (T : Set (W → ZMod 2))) := by
      rw [← finrank_top (ZMod 2) (W → ZMod 2)]
      exact Submodule.finrank_mono htop
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 := Submodule.finrank_add_le_finrank_add_finrank U
      (Submodule.span (ZMod 2) (T : Set (W → ZMod 2)))
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (T : Set (W → ZMod 2))) ≤ T.card :=
      finrank_span_finset_le_card T
    have h4 : T.card ≤ (univ.image c).card := card_image_le
    omega
  have hF : ∀ i, (F i).card + 1 ≤ Fintype.card W := by
    intro i
    rw [← finrank_span_indep (hP.indep i), ← Module.finrank_fintype_fun_eq_card (ZMod 2) (η := W)]
    refine Submodule.finrank_lt fun htop => ?_
    obtain ⟨a⟩ := ‹Nonempty W›
    have h1 : Submodule.span (ZMod 2) (v '' (F i : Set E)) ≤ LinearMap.ker (func fun _ : W => True) := by
      rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨x, y, -, -, -, hxy⟩ := hP.mem i e he
      rw [hxy, SetLike.mem_coe, LinearMap.mem_ker, func_pv]
      simp only [ite_true]
      decide
    have h2 : (Pi.single a 1 : W → ZMod 2) ∈ LinearMap.ker (func fun _ : W => True) :=
      h1 (htop ▸ Submodule.mem_top)
    rw [LinearMap.mem_ker] at h2
    simp [func, LinearMap.sum_apply] at h2
  have hFD : ∀ i, ((F i).filter (· ∉ D)).card + 1 ≤ (univ.image c).card := by
    intro i
    have h1 := finrank_span_indep ((hP.indep i).mono (coe_subset.2 (filter_subset (· ∈ D) (F i))))
    rw [hUeq i] at h1
    have h2 := card_filter_add_card_filter_not (s := F i) (· ∈ D)
    have h3 := hF i
    omega
  have hone : (univ.image c).card ≤ 1 := by
    by_contra hlt
    have h1 := hN c (by omega) ((F 0).filter (· ∉ D) ∪ (F 1).filter (· ∉ D)) (by
      intro e a ha b hb hab
      have heD : e ∉ D := fun he => hab (hc' a b (Submodule.subset_span
        (Set.mem_iUnion₂.2 ⟨e, he, a, b, ha, hb, fun h => hab (by rw [h]), rfl⟩)))
      have : ∃ i, e ∈ F i := by
        by_contra hno
        exact heD (hD e fun i hi => hno ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := this
      fin_cases i
      · exact mem_union_left _ (mem_filter.2 ⟨hi, heD⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hi, heD⟩))
    have h2 := card_union_le ((F 0).filter (· ∉ D)) ((F 1).filter (· ∉ D))
    have h3 := hFD 0
    have h4 := hFD 1
    omega
  have hall : ∀ i a b, pv a b ∈ Submodule.span (ZMod 2) (v '' (F i : Set E)) := by
    intro i a b
    have h1 : c a = c b := card_le_one.1 hone _ (mem_image_of_mem _ (mem_univ a)) _
      (mem_image_of_mem _ (mem_univ b))
    have h2 : pv a b ∈ U := by
      rw [← pv_add a (c a) b]
      refine U.add_mem (hc a) ?_
      rw [h1, pv_comm]
      exact hc b
    rw [← hUeq i] at h2
    exact Submodule.span_mono (Set.image_mono (coe_subset.2 (filter_subset _ _))) h2
  -- the sum of the first class is a sum of members of the second one
  have hs : ∑ e ∈ F 0, v e ∈ Submodule.span (ZMod 2) (v '' (F 1 : Set E)) := by
    refine Submodule.sum_mem _ fun e he => ?_
    obtain ⟨x, y, -, -, -, hxy⟩ := hP.mem 0 e he
    rw [hxy]
    exact hall 1 x y
  obtain ⟨k, hk⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := ZMod 2)).1 hs
  have hk' : ∑ f ∈ (F 1).filter (fun f => k f = 1), v f = ∑ e ∈ F 0, v e := by
    rw [← hk, sum_filter]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with h
    · rw [h, one_smul]
    · have : k f = 0 := by
        revert h
        generalize k f = x
        revert x
        decide
      rw [this, zero_smul]
  have hdisj : Disjoint (F 0) ((F 1).filter fun f => k f = 1) := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    exact absurd (hP.disj _ _ e h0 (mem_filter.1 h1).1) (by decide)
  let X := F 0 ∪ (F 1).filter fun f => k f = 1
  have hX : ∀ e ∈ X, v e ∈ A e := by
    intro e he
    rcases mem_union.1 he with h | h
    · exact hP.mem 0 e h
    · exact hP.mem 1 e (mem_filter.1 h).1
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hch : ∀ e, ∃ a b, e ∈ X → a ∈ N e ∧ b ∈ N e ∧ a ≠ b ∧ v e = pv a b := by
    intro e
    by_cases he : e ∈ X
    · obtain ⟨a, b, h⟩ := hX e he
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨w₀, w₀, fun h => absurd h he⟩
  choose p q hpq using hch
  refine ⟨X, p, q, fun e he => ⟨(hpq e he).1, (hpq e he).2.1, (hpq e he).2.2.1⟩, ?_, ?_⟩
  · have h1 : ∑ e ∈ X, pv (p e) (q e) = ∑ e ∈ X, v e :=
      sum_congr rfl fun e he => ((hpq e he).2.2.2).symm
    rw [h1, sum_union hdisj, hk']
    funext w
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · intro g hg a b ha
    by_contra hb
    have h1 : Submodule.span (ZMod 2) (v '' (F 0 : Set E)) ≤ LinearMap.ker (func g) := by
      rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      have heX : e ∈ X := mem_union_left _ he
      rw [(hpq e heX).2.2.2, SetLike.mem_coe, LinearMap.mem_ker, func_pv]
      simp only [hg e heX]
      split_ifs <;> decide
    have h2 := h1 (hall 0 a b)
    rw [LinearMap.mem_ker, func_pv, ite_eq_left ha, ite_eq_right hb] at h2
    exact absurd h2 (by decide)

end Partition

/- ### Cuts of a graph whose line graph is `7`-connected -/

section Cuts

lemma reach_inv {α : Type*} {Γ : SimpleGraph α} (Q : α → Prop) (h : ∀ a b, Γ.Adj a b → Q a → Q b)
    {a b : α} (hr : Γ.Reachable a b) : Q a → Q b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact id
  | cons hadj _ ih => exact fun ha => ih (h _ _ hadj ha)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma cut_ge (hL : IsKConnected G.lineGraph 7) (A : V → Prop) [DecidablePred A] {a b x y : V}
    (hab : G.Adj a b) (ha : A a) (hb : A b) (hxy : G.Adj x y) (hx : ¬ A x) (hy : ¬ A y) :
    7 ≤ (univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ A p.1 ∧ ¬ A p.2).card := by
  classical
  by_contra hlt
  set D := univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ A p.1 ∧ ¬ A p.2 with hDdef
  let S : Finset G.edgeSet :=
    univ.filter fun e => ∃ u v, A u ∧ ¬ A v ∧ (e : Sym2 V) = s(u, v)
  have hS : S.card ≤ D.card := by
    calc S.card = (S.map (Function.Embedding.subtype _)).card := (card_map _).symm
      _ ≤ (D.image fun p => s(p.1, p.2)).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨⟨e', he'⟩, hm, rfl⟩ := mem_map.1 he
        obtain ⟨u, v, hu, hv, huv⟩ := (mem_filter.1 hm).2
        have huv' : e' = s(u, v) := huv
        subst huv'
        exact mem_image.2 ⟨(u, v), mem_filter.2 ⟨mem_univ _, he', hu, hv⟩, rfl⟩
      _ ≤ D.card := card_image_le
  have hc := (hL.2 S (by omega)).preconnected
  have h1 : (⟨s(a, b), hab⟩ : G.edgeSet) ∈ ((S : Set G.edgeSet)ᶜ) := by
    intro h
    obtain ⟨u, v, hu, hv, huv⟩ := (mem_filter.1 (mem_coe.1 h)).2
    rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv hb
    · exact hv ha
  have h2 : (⟨s(x, y), hxy⟩ : G.edgeSet) ∈ ((S : Set G.edgeSet)ᶜ) := by
    intro h
    obtain ⟨u, v, hu, hv, huv⟩ := (mem_filter.1 (mem_coe.1 h)).2
    rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx hu
    · exact hy hu
  have h3 := reach_inv (fun e : ↥((S : Set G.edgeSet)ᶜ) => ∀ v ∈ ((e : G.edgeSet) : Sym2 V), A v)
    (by
      intro e f hef he z hz
      obtain ⟨-, v, hv1, hv2⟩ := lineGraph_adj_iff_exists.1 (induce_adj.1 hef)
      by_contra hzA
      have hvz : v ≠ z := fun h => hzA (h ▸ he v hv1)
      refine f.2 (mem_coe.2 (mem_filter.2 ⟨mem_univ _, v, z, he v hv1, hzA, ?_⟩))
      exact (Sym2.mem_and_mem_iff hvz).1 ⟨hv2, hz⟩)
    (hc ⟨_, h1⟩ ⟨_, h2⟩) (by
      intro v hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact ha
      · exact hb)
  exact hx (h3 x (Sym2.mem_mk_left x y))

lemma degree_add_ge (hL : IsKConnected G.lineGraph 7) {u v : V} (huv : G.Adj u v) :
    9 ≤ G.degree u + G.degree v := by
  classical
  by_cases h : ∃ x y, G.Adj x y ∧ ¬ (x = u ∨ x = v) ∧ ¬ (y = u ∨ y = v)
  · obtain ⟨x, y, hxy, hx, hy⟩ := h
    have h1 := cut_ge hL (fun z => z = u ∨ z = v) huv (Or.inl rfl) (Or.inr rfl) hxy hx hy
    have h2 : (univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ (p.1 = u ∨ p.1 = v) ∧
        ¬ (p.2 = u ∨ p.2 = v)) ⊆
        ((G.neighborFinset u).erase v).image (fun z => (u, z)) ∪
          ((G.neighborFinset v).erase u).image (fun z => (v, z)) := by
      rintro ⟨p, q⟩ hp
      obtain ⟨h3, h4, h5⟩ := (mem_filter.1 hp).2
      simp only [not_or] at h3 h4 h5
      rcases h4 with rfl | rfl
      · exact mem_union_left _ (mem_image.2 ⟨q, mem_erase.2 ⟨h5.2, by simpa using h3⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.2 ⟨q, mem_erase.2 ⟨h5.1, by simpa using h3⟩, rfl⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : (((G.neighborFinset u).erase v).image fun z => (u, z)).card ≤ G.degree u - 1 := by
      refine card_image_le.trans ?_
      rw [card_erase_of_mem (by simpa using huv), card_neighborFinset_eq_degree]
    have h5 : (((G.neighborFinset v).erase u).image fun z => (v, z)).card ≤ G.degree v - 1 := by
      refine card_image_le.trans ?_
      rw [card_erase_of_mem (by simpa using huv.symm), card_neighborFinset_eq_degree]
    have h6 : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨v, huv⟩
    have h7 : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).2 ⟨u, huv.symm⟩
    omega
  · push Not at h
    have h1 : 7 < G.edgeFinset.card := by
      have := hL.1
      rwa [← Set.toFinset_card] at this
    have h2 : G.edgeFinset ⊆ G.incidenceFinset u ∪ G.incidenceFinset v := by
      intro e he
      induction e with
      | h x y =>
        have hxy : G.Adj x y := by simpa using he
        have h3 := h x y hxy
        rw [mem_union, mem_incidenceFinset, mem_incidenceFinset]
        by_cases hx : x = u ∨ x = v
        · rcases hx with rfl | rfl
          · exact Or.inl ⟨hxy, Sym2.mem_mk_left _ _⟩
          · exact Or.inr ⟨hxy, Sym2.mem_mk_left _ _⟩
        · by_cases hy : y = u ∨ y = v
          · rcases hy with rfl | rfl
            · exact Or.inl ⟨hxy, Sym2.mem_mk_right _ _⟩
            · exact Or.inr ⟨hxy, Sym2.mem_mk_right _ _⟩
          · exact absurd (h3 (by tauto)) (by tauto)
    have h3 := card_le_card h2
    have h4 := card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    rw [card_incidenceFinset_eq_degree, card_incidenceFinset_eq_degree] at h4
    have h5 : 0 < (G.incidenceFinset u ∩ G.incidenceFinset v).card := by
      refine card_pos.2 ⟨s(u, v), mem_inter.2 ⟨?_, ?_⟩⟩
      · exact mem_incidenceFinset.2 ⟨huv, Sym2.mem_mk_left _ _⟩
      · exact mem_incidenceFinset.2 ⟨huv, Sym2.mem_mk_right _ _⟩
    omega

/-- `v` is outside the part `t`: either it has another colour, or it has none and some neighbour is
outside. -/
def Out (G : SimpleGraph V) {β : Type*} (k : V → Option β) (t : β) (v : V) : Prop :=
  (k v ≠ none ∧ k v ≠ some t) ∨ (k v = none ∧ ∃ w, G.Adj v w ∧ k w ≠ some t)

/-- The weight of an edge that ends in `v`. -/
def wt (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ := if G.degree v = 3 then 2 else 3

omit [DecidableEq V] in
lemma two_le_wt (v : V) : 2 ≤ wt G v := by
  unfold wt
  split_ifs <;> omega

open Classical in
/-- The edges that leave a part have weight at least `12`. -/
lemma part_ge (hL : IsKConnected G.lineGraph 7) {β : Type*} [DecidableEq β] (k : V → Option β)
    (hk : ∀ v, k v = none ↔ G.degree v ≤ 3) (t : β) {u w : V} (hu : k u = some t)
    (hw : k w ≠ none) (hwt : k w ≠ some t) :
    12 ≤ ∑ p ∈ univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ k p.1 = some t ∧ Out G k t p.2),
      wt G p.2 := by
  set T := univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ k p.1 = some t ∧ Out G k t p.2) with hT
  have hdeg : ∀ z, k z ≠ none → 4 ≤ G.degree z := fun z hz => by
    by_contra h
    exact hz ((hk z).2 (by omega))
  have hlow : ∀ z z', G.Adj z z' → k z = none → k z' ≠ none := fun z z' h hz hz' => by
    have h1 := degree_add_ge hL h
    have h2 := (hk z).1 hz
    have h3 := (hk z').1 hz'
    omega
  -- a neighbour inside of a coloured vertex outside has colour `t`
  have hin : ∀ z z', G.Adj z z' → ¬ Out G k t z → Out G k t z' → k z = some t := by
    intro z z' hzz hz hz'
    by_cases hz0 : k z = none
    · have h1 : k z' = some t := by
        by_contra h
        exact hz (Or.inr ⟨hz0, z', hzz, h⟩)
      rcases hz' with h | h
      · exact absurd h1 h.2
      · rw [h1] at h
        exact absurd h.1 (by simp)
    · by_contra h
      exact hz (Or.inl ⟨hz0, h⟩)
  have huin : ¬ Out G k t u := by
    rintro (h | h)
    · exact h.2 hu
    · rw [hu] at h
      exact absurd h.1 (by simp)
  have hwout : Out G k t w := Or.inl ⟨hw, hwt⟩
  by_cases h1 : ∃ a b, G.Adj a b ∧ ¬ Out G k t a ∧ ¬ Out G k t b
  · by_cases h2 : ∃ x y, G.Adj x y ∧ Out G k t x ∧ Out G k t y
    · obtain ⟨a, b, hab, ha, hb⟩ := h1
      obtain ⟨x, y, hxy, hx, hy⟩ := h2
      have h3 := cut_ge hL (fun z => ¬ Out G k t z) hab ha hb hxy (not_not.2 hx) (not_not.2 hy)
      have h4 : (univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ ¬ Out G k t p.1 ∧
          ¬ ¬ Out G k t p.2) ⊆ T := by
        intro p hp
        obtain ⟨h5, h6, h7⟩ := (mem_filter.1 hp).2
        exact mem_filter.2 ⟨mem_univ _, h5, hin _ _ h5 h6 (not_not.1 h7), not_not.1 h7⟩
      have h5 : T.card * 2 ≤ ∑ p ∈ T, wt G p.2 := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum T _ 2 fun p _ => two_le_wt p.2
      have h6 := card_le_card h4
      omega
    · -- every neighbour of `w` is inside
      have h3 : (G.neighborFinset w).image (fun z => (z, w)) ⊆ T := by
        intro p hp
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
        have hz' : G.Adj z w := ((mem_neighborFinset _ _ _).1 hz).symm
        have hzin : ¬ Out G k t z := fun h => h2 ⟨z, w, hz', h, hwout⟩
        exact mem_filter.2 ⟨mem_univ _, hz', hin _ _ hz' hzin hwout, hwout⟩
      refine le_trans ?_ (sum_le_sum_of_subset h3)
      rw [sum_image (by intro a _ b _ h; exact (Prod.ext_iff.1 h).1)]
      have h4 := hdeg w hw
      have h5 : wt G w = 3 := by
        unfold wt
        rw [ite_eq_right (by omega)]
      simp only [h5, sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      omega
  · -- every neighbour of `u` is outside
    have h3 : (G.neighborFinset u).image (fun z => (u, z)) ⊆ T := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
      have hz' : G.Adj u z := (mem_neighborFinset _ _ _).1 hz
      refine mem_filter.2 ⟨mem_univ _, hz', hu, ?_⟩
      by_contra h
      exact h1 ⟨u, z, hz', huin, h⟩
    refine le_trans ?_ (sum_le_sum_of_subset h3)
    rw [sum_image (by intro a _ b _ h; exact (Prod.ext_iff.1 h).2)]
    by_cases h4 : ∃ z ∈ G.neighborFinset u, G.degree z = 3
    · obtain ⟨z, hz, hz3⟩ := h4
      have h5 := degree_add_ge hL ((mem_neighborFinset _ _ _).1 hz)
      have h6 : (G.neighborFinset u).card * 2 ≤ ∑ z ∈ G.neighborFinset u, wt G z := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ 2 fun p _ => two_le_wt p
      rw [card_neighborFinset_eq_degree] at h6
      exact le_trans (by omega) h6
    · push Not at h4
      have h5 : ∑ z ∈ G.neighborFinset u, wt G z = ∑ _z ∈ G.neighborFinset u, 3 :=
        sum_congr rfl fun z hz => by
          unfold wt
          rw [ite_eq_right (h4 z hz)]
      have h6 := hdeg u (by rw [hu]; simp)
      refine le_trans ?_ h5.ge
      rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      omega

/-- The vertices of degree at least `4`. -/
abbrev Big (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ := {v : V // 4 ≤ G.degree v}

/-- The members of the family: an edge with both ends in `W`, or the neighbourhood of a vertex
outside `W`. -/
def mem (G : SimpleGraph V) [DecidableRel G.Adj] : Sym2 V ⊕ V → Finset (Big G)
  | .inl e => univ.filter fun w => (w : V) ∈ e ∧ e ∈ G.edgeSet ∧ ∀ v ∈ e, 4 ≤ G.degree v
  | .inr x => univ.filter fun w => G.Adj x w ∧ G.degree x ≤ 3

theorem cross_ge (hL : IsKConnected G.lineGraph 7) (c : Big G → Big G)
    (h2 : 2 ≤ (univ.image c).card) (C : Finset (Sym2 V ⊕ V))
    (hC : ∀ e, ∀ a ∈ mem G e, ∀ b ∈ mem G e, c a ≠ c b → e ∈ C) :
    2 * (univ.image c).card ≤ C.card := by
  classical
  let k : V → Option (Big G) := fun v => if h : 4 ≤ G.degree v then some (c ⟨v, h⟩) else none
  have hk : ∀ v, k v = none ↔ G.degree v ≤ 3 := by
    intro v
    simp only [k]
    split_ifs with h
    · simp
      omega
    · simp
      omega
  have hk1 : ∀ w : Big G, k w = some (c w) := fun w => by
    simp only [k]
    rw [dite_eq_left w.2]
  have hk2 : ∀ v t, k v = some t → ∃ h : 4 ≤ G.degree v, c ⟨v, h⟩ = t := by
    intro v t h
    by_cases hv : 4 ≤ G.degree v
    · refine ⟨hv, ?_⟩
      have := hk1 ⟨v, hv⟩
      rw [h] at this
      exact (Option.some.inj this).symm
    · simp only [k, dite_eq_right hv] at h
      exact absurd h (by simp)
  -- darts from a coloured vertex to a vertex outside its part
  let T : Finset (V × V) := univ.filter fun p =>
    G.Adj p.1 p.2 ∧ ∃ t, k p.1 = some t ∧ Out G k t p.2
  let col : V × V → Option (Big G) := fun p => k p.1
  have hlow : 12 * (univ.image c).card ≤ ∑ p ∈ T, wt G p.2 := by
    have h3 : ∀ p ∈ T, col p ∈ (univ.image c).image some := by
      intro p hp
      obtain ⟨-, t, ht, -⟩ := (mem_filter.1 hp).2
      obtain ⟨h, hh⟩ := hk2 _ _ ht
      exact mem_image.2 ⟨t, mem_image.2 ⟨_, mem_univ _, hh⟩, ht.symm⟩
    rw [← sum_fiberwise_of_maps_to h3, sum_image (by intro a _ b _ h; exact Option.some.inj h),
      mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ 12 fun t ht => ?_
    obtain ⟨u, -, hu⟩ := mem_image.1 ht
    obtain ⟨s, hs, hst⟩ := exists_mem_ne (by omega : 1 < (univ.image c).card) t
    obtain ⟨w, -, hw⟩ := mem_image.1 hs
    have h4 := part_ge hL k hk t (u := u) (w := w) (by rw [hk1, hu]) (by rw [hk1]; simp)
      (by rw [hk1, hw]; exact fun h => hst (Option.some.inj h))
    refine h4.trans (sum_le_sum_of_subset fun p hp => ?_)
    obtain ⟨h5, h6, h7⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h5, t, h6, h7⟩, h6⟩
  let φ : V × V → Sym2 V ⊕ V := fun p =>
    if 4 ≤ G.degree p.2 then .inl s(p.1, p.2) else .inr p.2
  have hup : ∑ p ∈ T, wt G p.2 ≤ C.card * 6 := by
    have h3 : ∀ p ∈ T, φ p ∈ C := by
      rintro ⟨a, b⟩ hp
      obtain ⟨hab, t, ht, hout⟩ := (mem_filter.1 hp).2
      simp only at hab ht hout
      obtain ⟨ha, hat⟩ := hk2 _ _ ht
      by_cases hb : 4 ≤ G.degree b
      · simp only [φ, ite_eq_left hb]
        have hmem : ∀ z (hz : z ∈ s(a, b)) (h4 : 4 ≤ G.degree z), (⟨z, h4⟩ : Big G) ∈
            mem G (.inl s(a, b)) := by
          intro z hz h4
          refine mem_filter.2 ⟨mem_univ _, hz, hab, ?_⟩
          intro v hv
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact ha
          · exact hb
        refine hC _ _ (hmem a (Sym2.mem_mk_left _ _) ha) _ (hmem b (Sym2.mem_mk_right _ _) hb) ?_
        rw [hat]
        intro h
        have h5 := hk1 ⟨b, hb⟩
        simp only at h5
        rcases hout with h6 | h6
        · exact h6.2 (by rw [h5, ← h])
        · rw [h5] at h6
          exact absurd h6.1 (by simp)
      · simp only [φ, ite_eq_right hb]
        have hb0 : k b = none := (hk b).2 (by omega)
        rcases hout with h6 | ⟨-, w, hbw, hw⟩
        · exact absurd hb0 h6.1
        · have h7 := degree_add_ge hL hbw
          have hw4 : 4 ≤ G.degree w := by omega
          refine hC _ ⟨a, ha⟩ (mem_filter.2 ⟨mem_univ _, hab.symm, by omega⟩) ⟨w, hw4⟩
            (mem_filter.2 ⟨mem_univ _, hbw, by omega⟩) ?_
          rw [hat]
          intro h
          have h5 := hk1 ⟨w, hw4⟩
          exact hw (by rw [h]; exact h5)
    rw [← sum_fiberwise_of_maps_to h3, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ 6 fun e _ => ?_
    rcases e with e | x
    · -- an edge inside `W` has two ends
      induction e with
      | h a b =>
        have h4 : (T.filter fun p => φ p = .inl s(a, b)) ⊆ {(a, b), (b, a)} := by
          rintro ⟨y, z⟩ hp
          have h5 := (mem_filter.1 hp).2
          simp only [φ] at h5
          split_ifs at h5 with h6
          rcases Sym2.eq_iff.1 (Sum.inl.inj h5) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have h5 : ∀ p ∈ T.filter (fun p => φ p = .inl s(a, b)), wt G p.2 ≤ 3 := by
          intro p _
          unfold wt
          split_ifs <;> omega
        have h6 := sum_le_card_nsmul _ _ 3 h5
        have h7 := (card_le_card h4).trans card_le_two
        rw [smul_eq_mul] at h6
        omega
    · have h4 : (T.filter fun p => φ p = .inr x) ⊆ (G.neighborFinset x).image fun z => (z, x) := by
        rintro ⟨y, z⟩ hp
        have h5 := (mem_filter.1 hp).2
        have h6 := (mem_filter.1 (mem_filter.1 hp).1).2.1
        simp only [φ] at h5
        split_ifs at h5 with h7
        obtain rfl : z = x := Sum.inr.inj h5
        exact mem_image.2 ⟨y, (mem_neighborFinset _ _ _).2 h6.symm, rfl⟩
      by_cases hx : 4 ≤ G.degree x
      · rw [filter_eq_empty_iff.2, sum_empty]
        · omega
        · rintro ⟨y, z⟩ _ h5
          simp only [φ] at h5
          split_ifs at h5 with h7
          exact h7 (Sum.inr.inj h5 ▸ hx)
      · refine (sum_le_sum_of_subset h4).trans ?_
        rw [sum_image (by intro a _ b _ h; exact (Prod.ext_iff.1 h).1)]
        simp only [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
        unfold wt
        split_ifs with h3 <;> omega
  omega

end Cuts

/- ### Closed trails -/

section Trails

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma exists_max {P : ℕ → Prop} {n B : ℕ} (hn : P n) (hB : ∀ m, P m → m ≤ B) :
    ∃ m, P m ∧ ∀ l, P l → l ≤ m := by
  classical
  exact ⟨Nat.findGreatest P B, Nat.findGreatest_spec (hB n hn) hn,
    fun l hl => Nat.le_findGreatest (hB l hl) hl⟩

omit [Fintype V] in
lemma length_le {T : Finset (Sym2 V)} {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (hT : ∀ e ∈ p.edges, e ∈ T) : p.length ≤ T.card := by
  rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hp.edges_nodup]
  exact card_le_card fun e he => hT e (List.mem_toFinset.1 he)

omit [Fintype V] in
lemma card_filter_edges {u v : V} {p : G.Walk u v} (hp : p.IsTrail) (x : V) :
    (p.edges.toFinset.filter (x ∈ ·)).card = p.edges.countP fun e => x ∈ e := by
  have h : p.edges.toFinset.filter (x ∈ ·) = (p.edges.filter fun e => x ∈ e).toFinset := by
    ext e
    simp
  rw [h, List.toFinset_card_of_nodup (hp.edges_nodup.filter _), List.countP_eq_length_filter]

omit [Fintype V] in
/-- In a set of edges with even degrees, every edge at `u` extends to a closed trail at `u`. -/
lemma exists_closed {T : Finset (Sym2 V)} (hTG : ∀ e ∈ T, e ∈ G.edgeSet)
    (heven : ∀ x, Even (T.filter (x ∈ ·)).card) {u : V} {e₀ : Sym2 V} (he₀ : e₀ ∈ T)
    (hu : u ∈ e₀) : ∃ p : G.Walk u u, p.IsTrail ∧ (∀ e ∈ p.edges, e ∈ T) ∧ 0 < p.length := by
  let P : ℕ → Prop := fun n => ∃ (y : V) (q : G.Walk u y), q.IsTrail ∧ (∀ e ∈ q.edges, e ∈ T) ∧
    q.length = n
  have h1 : P 1 := by
    obtain ⟨y, rfl⟩ := hu
    have hadj : G.Adj u y := hTG _ he₀
    exact ⟨y, hadj.toWalk, by simp, by simpa using he₀, by simp⟩
  obtain ⟨m, ⟨y, q, hq, hqT, rfl⟩, hmax⟩ := exists_max h1 (B := T.card) (by
    rintro n ⟨y, q, hq, hqT, rfl⟩
    exact length_le hq hqT)
  by_cases hy : u = y
  · subst hy
    exact ⟨q, hq, hqT, hmax 1 h1⟩
  · exfalso
    have hodd : ¬ Even (q.edges.countP fun e => y ∈ e) := by
      rw [hq.even_countP_edges_iff]
      exact fun h => (h hy).2 rfl
    have hsub : q.edges.toFinset.filter (y ∈ ·) ⊆ T.filter (y ∈ ·) :=
      filter_subset_filter _ fun e he => hqT e (List.mem_toFinset.1 he)
    have hne : ∃ e ∈ T.filter (y ∈ ·), e ∉ q.edges.toFinset.filter (y ∈ ·) := by
      by_contra hno
      push Not at hno
      have h3 := Subset.antisymm hsub hno
      rw [← card_filter_edges hq, h3] at hodd
      exact hodd (heven y)
    obtain ⟨e, he, he'⟩ := hne
    obtain ⟨heT, hye⟩ := mem_filter.1 he
    have heq : e ∉ q.edges := fun h => he' (mem_filter.2 ⟨List.mem_toFinset.2 h, hye⟩)
    obtain ⟨z, rfl⟩ := hye
    have hadj : G.Adj y z := hTG _ heT
    have h4 := hmax (q.length + 1) ⟨z, q.concat hadj, hq.concat hadj heq, by
      intro f hf
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hf
      rcases hf with h | rfl
      · exact hqT f h
      · exact heT, by simp⟩
    omega

omit [Fintype V] in
/-- A longest closed trail at `u₀` contains all the edges of `T` at its vertices. -/
lemma exists_closed_trail {T : Finset (Sym2 V)} (hTG : ∀ e ∈ T, e ∈ G.edgeSet)
    (heven : ∀ x, Even (T.filter (x ∈ ·)).card) (u₀ : V) :
    ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧ u₀ ∈ p.support ∧
      ∀ x ∈ p.support, ∀ y, s(x, y) ∈ T → y ∈ p.support := by
  let P : ℕ → Prop := fun n => ∃ (u : V) (q : G.Walk u u), q.IsTrail ∧ (∀ e ∈ q.edges, e ∈ T) ∧
    u₀ ∈ q.support ∧ q.length = n
  have h0 : P 0 := ⟨u₀, .nil, by simp, by simp, by simp, rfl⟩
  obtain ⟨m, ⟨u, p, hp, hpT, hu₀, rfl⟩, hmax⟩ := exists_max h0 (B := T.card) (by
    rintro n ⟨u, q, hq, hqT, -, rfl⟩
    exact length_le hq hqT)
  refine ⟨u, p, hp, hu₀, fun x hx y hxy => ?_⟩
  by_cases hmem : s(x, y) ∈ p.edges
  · exact p.snd_mem_support_of_mem_edges hmem
  · exfalso
    have hsub : p.edges.toFinset ⊆ T := fun e he => hpT e (List.mem_toFinset.1 he)
    have heven' : ∀ z, Even ((T \ p.edges.toFinset).filter (z ∈ ·)).card := by
      intro z
      have h1 : (T \ p.edges.toFinset).filter (z ∈ ·) =
          T.filter (z ∈ ·) \ p.edges.toFinset.filter (z ∈ ·) := by
        ext e
        simp only [mem_filter, mem_sdiff]
        tauto
      rw [h1, card_sdiff_of_subset (filter_subset_filter _ hsub)]
      refine Even.tsub (heven z) ?_
      rw [card_filter_edges hp, hp.even_countP_edges_iff]
      exact fun h => absurd rfl h
    obtain ⟨q, hq, hqT, hq0⟩ := exists_closed (G := G) (fun e he => hTG e (mem_sdiff.1 he).1) heven'
      (e₀ := s(x, y)) (u := x) (mem_sdiff.2 ⟨hxy, fun h => hmem (List.mem_toFinset.1 h)⟩)
      (Sym2.mem_mk_left _ _)
    have hrot : ∀ e, e ∈ (p.rotate x hx).edges ↔ e ∈ p.edges := fun e =>
      (p.rotate_edges x hx).perm.mem_iff
    have h2 := hmax ((p.rotate x hx).length + q.length) ⟨x, (p.rotate x hx).append q, by
        rw [Walk.isTrail_append]
        refine ⟨hp.rotate hx, hq, fun e he he' => ?_⟩
        exact (mem_sdiff.1 (hqT e he')).2 (List.mem_toFinset.2 ((hrot e).1 he)), by
        intro e he
        rw [Walk.edges_append] at he
        rcases List.mem_append.1 he with h | h
        · exact hpT e ((hrot e).1 h)
        · exact (mem_sdiff.1 (hqT e h)).1, by
        rw [Walk.mem_support_append_iff]
        exact Or.inl ((p.mem_support_rotate_iff x hx).2 hu₀), by
        rw [Walk.length_append]⟩
    rw [Walk.length_rotate] at h2
    omega

/-- The relation between consecutive edges of a Hamiltonian cycle of the line graph. -/
def Share (e f : Sym2 V) : Prop := e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f

omit [Fintype V] [DecidableEq V] in
lemma isChain_of_common {v : V} {l : List (Sym2 V)} (hl : l.Nodup) (hv : ∀ e ∈ l, v ∈ e) :
    l.IsChain Share := by
  refine List.Pairwise.isChain (List.Pairwise.imp_of_mem ?_ hl)
  exact fun {a b} ha hb hab => ⟨hab, v, hv a ha, hv b hb⟩

omit [Fintype V] in
/-- List the edges of a trail, and insert the other edges of `S` at the first of their vertices that
the trail visits. -/
lemma trail_list {a b : V} (p : G.Walk a b) : p.IsTrail → ∀ S : Finset (Sym2 V),
    (∀ e ∈ S, e ∉ p.edges) → (∀ e ∈ S, ∃ v ∈ p.support, v ∈ e) →
    ∃ L : List (Sym2 V), L.Nodup ∧ (∀ e, e ∈ L ↔ e ∈ S ∨ e ∈ p.edges) ∧ L.IsChain Share ∧
      (∀ e ∈ L.head?, a ∈ e) ∧ (∀ e ∈ L.getLast?, b ∈ e) ∧ (L = [] → a = b) := by
  induction p with
  | @nil a =>
    intro _ S _ hS
    have hS' : ∀ e ∈ S.toList, a ∈ e := by
      intro e he
      obtain ⟨v, hv, hve⟩ := hS e (mem_toList.1 he)
      rw [Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ hve
    exact ⟨S.toList, S.nodup_toList, by simp, isChain_of_common S.nodup_toList hS',
      fun e he => hS' e (List.mem_of_mem_head? he), fun e he => hS' e (List.mem_of_mem_getLast? he),
      fun _ => rfl⟩
  | @cons a c b hadj p ih =>
    intro ht S hS1 hS2
    rw [Walk.isTrail_cons] at ht
    obtain ⟨L, hnd, hmem, hch, hhd, hlst, hnil⟩ := ih ht.1 (S.filter (a ∉ ·))
      (fun e he h => hS1 e (mem_filter.1 he).1 (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ h))
      (fun e he => by
        obtain ⟨v, hv, hve⟩ := hS2 e (mem_filter.1 he).1
        rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact absurd hve (mem_filter.1 he).2
        · exact ⟨v, hv, hve⟩)
    let L₁ := (S.filter (a ∈ ·)).toList
    have hL₁ : ∀ e ∈ L₁, e ∈ S ∧ a ∈ e := fun e he => mem_filter.1 (mem_toList.1 he)
    have hcons : s(a, c) ∉ L := by
      rw [hmem]
      rintro (h | h)
      · exact (mem_filter.1 h).2 (Sym2.mem_mk_left _ _)
      · exact ht.2 h
    have hdisj : ∀ e ∈ L₁, e ∉ s(a, c) :: L := by
      intro e he h
      obtain ⟨heS, hae⟩ := hL₁ e he
      rcases List.mem_cons.1 h with rfl | h
      · exact hS1 _ heS (by rw [Walk.edges_cons]; exact List.mem_cons_self)
      · rcases (hmem e).1 h with h | h
        · exact (mem_filter.1 h).2 hae
        · exact hS1 _ heS (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ h)
    refine ⟨L₁ ++ s(a, c) :: L, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.Nodup.append (nodup_toList _) (List.nodup_cons.2 ⟨hcons, hnd⟩)
        fun e he he' => hdisj e he he'
    · intro e
      rw [List.mem_append, List.mem_cons, hmem, Walk.edges_cons, List.mem_cons, mem_toList,
        mem_filter, mem_filter]
      tauto
    · rw [List.isChain_append, List.isChain_cons]
      refine ⟨isChain_of_common (nodup_toList _) fun e he => (hL₁ e he).2, ⟨?_, hch⟩, ?_⟩
      · intro f hf
        exact ⟨fun h => hcons (h ▸ List.mem_of_mem_head? hf), c, Sym2.mem_mk_right _ _, hhd f hf⟩
      · intro e he f hf
        have he' := List.mem_of_mem_getLast? he
        obtain rfl : s(a, c) = f := by simpa using hf
        exact ⟨fun h => hdisj e he' (h ▸ List.mem_cons_self), a, (hL₁ e he').2, Sym2.mem_mk_left _ _⟩
    · intro e he
      rcases hl : L₁ with _ | ⟨f, l⟩
      · rw [hl] at he
        obtain rfl : s(a, c) = e := by simpa using he
        exact Sym2.mem_mk_left _ _
      · rw [hl] at he
        obtain rfl : f = e := by simpa using he
        exact (hL₁ f (by rw [hl]; exact List.mem_cons_self)).2
    · intro e he
      rw [List.getLast?_append_cons] at he
      rcases L with _ | ⟨f, l⟩
      · obtain rfl : s(a, c) = e := by simpa using he
        exact hnil rfl ▸ Sym2.mem_mk_right _ _
      · rw [List.getLast?_cons_cons] at he
        exact hlst e he
    · simp

/-- A cyclic list of all the vertices with consecutive ones adjacent is a Hamiltonian cycle. -/
lemma hamiltonian_of_list {α : Type*} [Fintype α] [DecidableEq α] {Γ : SimpleGraph α} {L : List α}
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ L) (hch : L.IsChain Γ.Adj) (h3 : 3 ≤ L.length)
    (hne : L ≠ []) (hclose : Γ.Adj (L.getLast hne) (L.head hne)) : Γ.IsHamiltonian := by
  intro _
  let q := Walk.ofSupport L hne hch
  have hq : q.support = L := Walk.support_ofSupport hne hch
  have hpath : q.IsPath := Walk.IsPath.mk' (by rw [hq]; exact hnd)
  have hlen : q.length = L.length - 1 := Walk.length_ofSupport hne hch
  refine ⟨_, Walk.cons hclose q, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one, Walk.cons_isCycle_iff]
  refine ⟨⟨hpath, fun h => ?_⟩, fun v => ?_⟩
  · rw [Sym2.eq_swap] at h
    have := hpath.length_eq_one_of_mem_edges h
    omega
  · rw [Walk.support_cons, List.tail_cons, hq]
    exact List.count_eq_one_of_mem hnd (hmem v)

theorem hamiltonian_of_trail [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card G.edgeSet) {u : V}
    (p : G.Walk u u) (hp : p.IsTrail) (hdom : ∀ e ∈ G.edgeSet, ∃ v ∈ p.support, v ∈ e) :
    G.lineGraph.IsHamiltonian := by
  classical
  obtain ⟨L, hnd, hmem, hch, hhd, hlst, -⟩ := trail_list p hp
    (G.edgeFinset \ p.edges.toFinset) (fun e he h => (mem_sdiff.1 he).2 (List.mem_toFinset.2 h))
    (fun e he => hdom e (mem_edgeFinset.1 (mem_sdiff.1 he).1))
  have hall : ∀ e, e ∈ L ↔ e ∈ G.edgeSet := by
    intro e
    rw [hmem, mem_sdiff, mem_edgeFinset, List.mem_toFinset]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact p.edges_subset_edgeSet h
    · intro h
      tauto
  let L' : List G.edgeSet := L.attachWith (· ∈ G.edgeSet) fun e he => (hall e).1 he
  have hL' : L'.map Subtype.val = L := List.attachWith_map_subtype_val _
  have hnd' : L'.Nodup := List.Nodup.of_map _ (by rw [hL']; exact hnd)
  have hmem' : ∀ x, x ∈ L' := by
    intro x
    have : (x : Sym2 V) ∈ L'.map Subtype.val := by
      rw [hL']
      exact (hall _).2 x.2
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 this
    exact Subtype.ext hyx ▸ hy
  have hlen : 3 ≤ L'.length := by
    rw [← List.toFinset_card_of_nodup hnd', eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hmem' x),
      card_univ]
    exact h3
  have hne : L' ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  have hadj : ∀ x y : G.edgeSet, Share (x : Sym2 V) y → G.lineGraph.Adj x y := by
    rintro x y ⟨h1, h2⟩
    exact lineGraph_adj_iff_exists.2 ⟨fun h => h1 (by rw [h]), h2⟩
  have hch' : L'.IsChain G.lineGraph.Adj := by
    rw [← hL', List.isChain_map] at hch
    exact hch.imp hadj
  refine hamiltonian_of_list hnd' hmem' hch' hlen hne (hadj _ _ ⟨?_, u, ?_, ?_⟩)
  · intro h
    have h1 := Subtype.ext h
    rcases hl : L' with _ | ⟨x, l⟩
    · exact hne hl
    · rcases l with _ | ⟨y, l⟩
      · rw [hl] at hlen
        simp at hlen
      · rw [hl] at hnd'
        simp only [hl, List.head_cons, List.getLast_cons_cons] at h1
        exact (List.nodup_cons.1 hnd').1 (h1 ▸ List.getLast_mem _)
  · refine hlst _ ?_
    rw [← hL', List.getLast?_map, List.getLast?_eq_some_getLast hne]
    rfl
  · refine hhd _ ?_
    rw [← hL', List.head?_map, List.head?_eq_some_head hne]
    rfl

end Trails

/- ### The theorem -/

section Main

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `G` used by a chosen pair. -/
def part (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Sym2 V ⊕ V → Big G) :
    Sym2 V ⊕ V → Finset (Sym2 V)
  | .inl e => {e}
  | .inr x => {s(x, (p (.inr x) : V)), s(x, (q (.inr x) : V))}

theorem zhan (G : SimpleGraph V) [DecidableRel G.Adj] (hL : IsKConnected G.lineGraph 7) :
    G.lineGraph.IsHamiltonian := by
  classical
  have hbig : ∀ x y, G.Adj x y → 4 ≤ G.degree x ∨ 4 ≤ G.degree y := by
    intro x y h
    have := degree_add_ge hL h
    omega
  have hcard := hL.1
  obtain ⟨⟨e₀, he₀⟩⟩ : Nonempty G.edgeSet := Fintype.card_pos_iff.1 (by omega)
  have hW : Nonempty (Big G) := by
    induction e₀ with
    | h x y =>
      rcases hbig x y he₀ with h | h
      · exact ⟨⟨x, h⟩⟩
      · exact ⟨⟨y, h⟩⟩
  obtain ⟨X, p, q, hX, hsum, hconn⟩ := exists_even_connected (mem G)
    fun c h2 C hC => cross_ge hL c h2 C hC
  -- what a member of the family looks like
  have hinl : ∀ e, .inl e ∈ X → e = s((p (.inl e) : V), (q (.inl e) : V)) ∧ e ∈ G.edgeSet ∧
      ∀ v ∈ e, 4 ≤ G.degree v := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hX _ he
    obtain ⟨-, h4, h5, h6⟩ := mem_filter.1 h1
    obtain ⟨-, h7, -, -⟩ := mem_filter.1 h2
    exact ⟨(Sym2.mem_and_mem_iff fun h => h3 (Subtype.ext h)).1 ⟨h4, h7⟩, h5, h6⟩
  have hinr : ∀ x, .inr x ∈ X → G.Adj x (p (.inr x)) ∧ G.Adj x (q (.inr x)) ∧ G.degree x ≤ 3 ∧
      (p (.inr x) : V) ≠ q (.inr x) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hX _ hx
    obtain ⟨-, h4, h5⟩ := mem_filter.1 h1
    obtain ⟨-, h6, -⟩ := mem_filter.1 h2
    exact ⟨h4, h6, h5, fun h => h3 (Subtype.ext h)⟩
  let T : Finset (Sym2 V) := X.biUnion (part G p q)
  have hTG : ∀ e ∈ T, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he
    rcases i with f | x
    · obtain rfl : e = f := mem_singleton.1 hei
      exact (hinl _ hi).2.1
    · rcases mem_insert.1 hei with rfl | h
      · exact (hinr x hi).1
      · rw [mem_singleton.1 h]
        exact (hinr x hi).2.1
  have hdisj : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (part G p q i) (part G p q j) := by
    have key : ∀ x, .inr x ∈ X → ∀ e ∈ part G p q (.inr x), x ∈ e ∧ ∃ w : Big G, e = s(x, (w : V)) := by
      intro x _ e he
      rcases mem_insert.1 he with rfl | h
      · exact ⟨Sym2.mem_mk_left _ _, _, rfl⟩
      · rw [mem_singleton.1 h]
        exact ⟨Sym2.mem_mk_left _ _, _, rfl⟩
    have key2 : ∀ f x, .inl f ∈ X → .inr x ∈ X →
        Disjoint (part G p q (.inl f)) (part G p q (.inr x)) := by
      intro f x hf hx
      rw [Finset.disjoint_left]
      intro e he he'
      obtain rfl : e = f := mem_singleton.1 he
      have h1 := (hinl _ hf).2.2 x (key x hx e he').1
      have h2 := (hinr x hx).2.2.1
      omega
    rintro (f | x) hi (f' | y) hj hij
    · rw [Finset.disjoint_left]
      intro e he he'
      exact hij (by rw [← mem_singleton.1 he, ← mem_singleton.1 he'])
    · exact key2 _ _ hi hj
    · exact (key2 _ _ hj hi).symm
    · rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨w, hw⟩ := (key y hj e he').2
      have h1 := (key x hi e he).1
      rw [hw] at h1
      have h2 := (hinr x hi).2.2.1
      rcases Sym2.mem_iff.1 h1 with h | h
      · exact hij (by rw [h])
      · rw [h] at h2
        have := w.2
        omega
  have heven : ∀ v, Even (T.filter (v ∈ ·)).card := by
    intro v
    have h1 : ((T.filter (v ∈ ·)).card : ZMod 2) = 0 := by
      rw [filter_biUnion, card_biUnion fun i hi j hj hij =>
        disjoint_filter_filter (hdisj i hi j hj hij), Nat.cast_sum]
      have h2 : ∀ i ∈ X, (((part G p q i).filter (v ∈ ·)).card : ZMod 2) =
          (if (p i : V) = v then 1 else 0) + (if (q i : V) = v then 1 else 0) := by
        rintro (f | x) hi
        · obtain ⟨h3, -, -⟩ := hinl f hi
          have h4 : (p (.inl f) : V) ≠ q (.inl f) := fun h => (hX _ hi).2.2 (Subtype.ext h)
          have h5 : v ∈ f ↔ v = p (.inl f) ∨ v = q (.inl f) := by
            conv_lhs => rw [h3]
            exact Sym2.mem_iff
          simp only [part, filter_singleton, h5]
          by_cases h6 : (p (.inl f) : V) = v
          · have h7 : (q (.inl f) : V) ≠ v := fun h => h4 (h6.trans h.symm)
            simp [h6, h7]
          · by_cases h7 : (q (.inl f) : V) = v
            · simp [h6, h7]
            · simp [h6, h7, Ne.symm h6, Ne.symm h7]
        · obtain ⟨h3, h4, -, h5⟩ := hinr x hi
          have h6 : s(x, (p (.inr x) : V)) ≠ s(x, (q (.inr x) : V)) := fun h =>
            h5 (Sym2.congr_right.1 h)
          simp only [part, filter_insert, filter_singleton, Sym2.mem_iff]
          by_cases hv : v = x
          · subst hv
            simp [h3.ne', h4.ne', card_pair h6]
            decide
          · by_cases h7 : (p (.inr x) : V) = v
            · have h8 : (q (.inr x) : V) ≠ v := fun h => h5 (h7.trans h.symm)
              simp [hv, h7, h8, Ne.symm h8]
            · by_cases h8 : (q (.inr x) : V) = v
              · simp [hv, h7, h8, Ne.symm h7]
              · simp [hv, h7, h8, Ne.symm h7, Ne.symm h8]
      rw [sum_congr rfl h2]
      by_cases hv : 4 ≤ G.degree v
      · have h3 := congrFun hsum ⟨v, hv⟩
        rw [Finset.sum_apply, Pi.zero_apply] at h3
        refine Eq.trans (sum_congr rfl fun i _ => ?_) h3
        simp [pv, Pi.single_apply, Subtype.ext_iff, eq_comm]
      · refine sum_eq_zero fun i _ => ?_
        have h3 : (p i : V) ≠ v := fun h => hv (by rw [← h]; exact (p i).2)
        have h4 : (q i : V) ≠ v := fun h => hv (by rw [← h]; exact (q i).2)
        rw [ite_eq_right h3, ite_eq_right h4, add_zero]
    exact (ZMod.natCast_eq_zero_iff_even).1 h1
  obtain ⟨w₀⟩ := hW
  obtain ⟨u, t, ht, hw₀, hcl⟩ := exists_closed_trail hTG heven (w₀ : V)
  have hcover : ∀ w : Big G, (w : V) ∈ t.support := by
    intro w
    refine hconn (fun w => (w : V) ∈ t.support) ?_ w₀ w hw₀
    have key : ∀ i ∈ X, ∀ e ∈ part G p q i, ∀ a b, e = s(a, b) → (a ∈ t.support ↔ b ∈ t.support) := by
      intro i hi e he a b hab
      have heT : e ∈ T := mem_biUnion.2 ⟨i, hi, he⟩
      exact ⟨fun h => hcl a h b (hab ▸ heT), fun h => hcl b h a (by rw [Sym2.eq_swap]; exact hab ▸ heT)⟩
    rintro (f | x) hi
    · exact key _ hi f (mem_singleton_self f) _ _ (hinl f hi).1
    · rw [← key _ hi _ (mem_insert_self _ _) _ _ rfl]
      exact key _ hi _ (mem_insert_of_mem (mem_singleton_self _)) _ _ rfl
  refine hamiltonian_of_trail (by omega) t ht fun e he => ?_
  induction e with
  | h x y =>
    rcases hbig x y he with h | h
    · exact ⟨x, hcover ⟨x, h⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨y, hcover ⟨y, h⟩, Sym2.mem_mk_right _ _⟩

end Main

end ZhanLineGraph

open SimpleGraph

namespace ThomassenLineGraphConjecture

/-- Every $7$-connected line graph is Hamiltonian [Zh91]. -/
theorem thomassen_line_graph_conjecture.variants.seven_connected :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKConnected G.lineGraph 7 → G.lineGraph.IsHamiltonian := by
  exact fun G _ h => ZhanLineGraph.zhan G h

end ThomassenLineGraphConjecture

end
