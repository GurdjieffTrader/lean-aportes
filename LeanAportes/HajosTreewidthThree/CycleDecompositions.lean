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

public import LeanAportes.HajosTreewidthThree.Whitney

@[expose] public section

/-! # Cycle decompositions, Hajós graphs and splitting at a cut vertex

* `IsCDec F D`: `D` is a list of cycles partitioning `F`; `HGood F`: `F` is empty or partitions into `k` cycles with
  `2k + 1 ≤ |V(F)|` (a Hajós graph).
* The union of two edge-disjoint Hajós graphs sharing at most one vertex is a Hajós graph; if every component is a
  Hajós graph, so is the graph.
* A cycle gives degree 2 to its vertices; the degrees add up to twice the number of edges.
* If `w` separates `x` from `y`, the graph splits into two connected sides with even degrees sharing only `w`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `D` is a decomposition of `F` into cycles. -/
def IsCDec (F : Finset (Sym2 V)) (D : List (List V)) : Prop :=
  (∀ c ∈ D, c.Nodup ∧ 3 ≤ c.length) ∧ (D.flatMap cyc).Nodup ∧ ∀ e, e ∈ D.flatMap cyc ↔ e ∈ F

/-- `F` is a Hajós graph: empty, or partitioned into `k` cycles with `2k + 1 ≤ |V(F)|`. -/
def HGood (F : Finset (Sym2 V)) : Prop := F = ∅ ∨ ∃ D, IsCDec F D ∧ 2 * D.length + 1 ≤ (vs F).card

/-- All degrees are even. -/
def EvenDeg (F : Finset (Sym2 V)) : Prop := ∀ v, deg F v % 2 = 0

lemma IsCDec.append {F₁ F₂ : Finset (Sym2 V)} {D₁ D₂ : List (List V)} (h₁ : IsCDec F₁ D₁)
    (h₂ : IsCDec F₂ D₂) (hd : Disjoint F₁ F₂) : IsCDec (F₁ ∪ F₂) (D₁ ++ D₂) := by
  refine ⟨fun c hc => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    exacts [h₁.1 c hc, h₂.1 c hc]
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨h₁.2.1, h₂.2.1, fun a ha b hb hab => ?_⟩
    subst hab
    exact Finset.disjoint_left.mp hd ((h₁.2.2 a).mp ha) ((h₂.2.2 a).mp hb)
  · rw [List.flatMap_append, List.mem_append, Finset.mem_union, h₁.2.2, h₂.2.2]

lemma IsCDec.single {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length) : IsCDec (cyc c).toFinset [c] := by
  refine ⟨fun c' hc' => ?_, ?_, fun e => ?_⟩
  · rw [List.mem_singleton] at hc'; subst hc'; exact ⟨hc, h3⟩
  · simpa using cyc_nodup hc h3
  · simp

lemma IsCDec.empty : IsCDec (∅ : Finset (Sym2 V)) [] := ⟨by simp, by simp, by simp⟩

lemma eq_empty_of_vs {F : Finset (Sym2 V)} (h : vs F = ∅) : F = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have : a ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩
    rw [h] at this; simp at this

/-- The union of two edge-disjoint Hajós graphs sharing at most one vertex. -/
lemma hgood_union {A B : Finset (Sym2 V)} (hA : HGood A) (hB : HGood B) (hd : Disjoint A B)
    (hi : (vs A ∩ vs B).card ≤ 1) : HGood (A ∪ B) := by
  rcases hA with rfl | ⟨D₁, hD₁, h₁⟩
  · rw [Finset.empty_union]; exact hB
  rcases hB with rfl | ⟨D₂, hD₂, h₂⟩
  · rw [Finset.union_empty]; exact Or.inr ⟨D₁, hD₁, h₁⟩
  refine Or.inr ⟨D₁ ++ D₂, hD₁.append hD₂ hd, ?_⟩
  have := Finset.card_union_add_card_inter (vs A) (vs B)
  rw [vs_union, List.length_append]
  omega

/-- If every component is a Hajós graph, the graph is a Hajós graph. -/
theorem hgood_of_comps : ∀ (n : ℕ) (F : Finset (Sym2 V)), F.card = n → (∀ v ∈ vs F, HGood (cc F v)) → HGood F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hcc
  by_cases hF : F = ∅
  · exact Or.inl hF
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have hvF : v ∈ vs F := mem_vs.mpr ⟨e, he, hv⟩
  have hlt : (F \ cc F v).card < n := by
    rw [← hn]
    exact Finset.card_lt_card (Finset.sdiff_ssubset (comp_subset F v) (comp_nonempty hvF))
  have hR : HGood (F \ cc F v) := ih _ hlt _ rfl fun w hw => by
    rw [comp_sdiff hw]; exact hcc w (vs_mono Finset.sdiff_subset hw)
  have hU := hgood_union (hcc v hvF) hR Finset.disjoint_sdiff (by
    rw [Finset.disjoint_iff_inter_eq_empty.mp (vs_comp_disjoint F v)]; simp)
  rwa [comp_union_sdiff] at hU

/-! ## Degrees -/

/-- The degrees add up to twice the number of edges. -/
lemma sum_deg (A : Finset (Sym2 V)) (hll : Loopless A) : ∑ t, deg A t = 2 * A.card := by
  have h1 : ∀ t, deg A t = ∑ e ∈ A, if t ∈ e then 1 else 0 := fun t => by
    unfold deg; rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hll _ he (Sym2.mk_isDiag_iff.mpr h)
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun t => t ∈ s(a, b)) = {a, b} := by ext t; simp [Sym2.mem_iff]
    rw [this, Finset.card_pair hab]; rfl

/-- A cycle gives degree 2 to its vertices and 0 to the others. -/
lemma deg_cyc {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length) (t : V) :
    deg (cyc c).toFinset t = if t ∈ c then 2 else 0 := by
  split_ifs with ht
  · obtain ⟨R, hRc, hRp⟩ := exists_rotate ht
    have hnd : (t :: R).Nodup := hRp.nodup_iff.mp hc
    have hlen : 2 ≤ R.length := by have := hRp.length_eq; simp at this; omega
    obtain ⟨a, M, b, rfl⟩ : ∃ a M b, R = a :: M ++ [b] := by
      obtain ⟨a, R', rfl⟩ := List.exists_cons_of_ne_nil (show R ≠ [] by rintro rfl; simp at hlen)
      have hR' : R' ≠ [] := by rintro rfl; simp at hlen
      exact ⟨a, R'.dropLast, R'.getLast hR', by simp [List.dropLast_append_getLast hR']⟩
    rw [List.toFinset_eq_of_perm _ _ hRc]
    have htR : t ∉ a :: M ++ [b] := (List.nodup_cons.mp hnd).1
    have hab : a ≠ b := by
      intro h; subst h
      have := (List.nodup_cons.mp hnd).2
      rw [show a :: M ++ [a] = [a] ++ (M ++ [a]) by simp, List.nodup_append] at this
      exact this.2.2 a (by simp) a (by simp) rfl
    have hcyc : cyc (t :: (a :: M ++ [b])) = s(t, a) :: pedges (a :: M ++ [b]) ++ [s(b, t)] := by
      rw [show t :: (a :: M ++ [b]) = t :: (a :: M) ++ [b] by simp, cyc_snoc]; simp
    refine deg_two_of (a := a) (b := b) (by rw [hcyc]; simp) (by rw [hcyc, Sym2.eq_swap]; simp) hab ?_
    intro e he hte
    rw [List.mem_toFinset, hcyc] at he
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at he
    rcases he with h | h | h
    · exact Or.inl h
    · exact absurd (mem_of_mem_pedges h hte) htR
    · right; rw [h, Sym2.eq_swap]
  · refine deg_zero_of_not_mem fun e he hte => ht ?_
    rw [List.mem_toFinset] at he
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by rintro rfl; simp at h3)
    have := mem_of_mem_pedges (by rw [← cyc_cons]; exact he) hte
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at this
    rcases this with h | h | h
    · rw [h]; simp
    · simp [h]
    · rw [h]; simp

/-! ## Splitting at a cut vertex -/

section cut

variable {F : Finset (Sym2 V)} {w x y : V}

/-- The vertices on the side of `x`: different from `w` and reachable from `x` avoiding `w`. -/
def side (F : Finset (Sym2 V)) (w x : V) (t : V) : Prop := t ≠ w ∧ (gr (delv F {w})).Reachable x t

open Classical in
/-- The edges with an end on the side of `x`. -/
noncomputable def sideA (F : Finset (Sym2 V)) (w x : V) : Finset (Sym2 V) := F.filter fun e => ∃ t ∈ e, side F w x t

lemma mem_sideA {e : Sym2 V} : e ∈ sideA F w x ↔ e ∈ F ∧ ∃ t ∈ e, side F w x t := by
  classical
  unfold sideA; rw [Finset.mem_filter]

lemma sideA_subset : sideA F w x ⊆ F := fun _ he => (mem_sideA.mp he).1

lemma side_step {p q : V} (hpq : s(p, q) ∈ F) (hll : Loopless F) (hp : side F w x p) (hq : q ≠ w) :
    side F w x q := by
  refine ⟨hq, hp.2.trans (gr_adj.mpr ⟨mem_delv.mpr ⟨hpq, fun t ht hte => ?_⟩, ?_⟩).reachable⟩
  · rw [Finset.mem_singleton] at ht; subst ht
    rcases Sym2.mem_iff.mp hte with h | h
    · exact hp.1 h.symm
    · exact hq h.symm
  · intro h; subst h; exact hll _ hpq (Sym2.mk_isDiag_iff.mpr rfl)

/-- Both ends of an edge on the side of `x` are on that side or equal to `w`. -/
lemma sideA_ends (hll : Loopless F) {p q : V} (he : s(p, q) ∈ sideA F w x) :
    (p = w ∨ side F w x p) ∧ (q = w ∨ side F w x q) := by
  obtain ⟨hF, t, ht, hst⟩ := mem_sideA.mp he
  rcases Sym2.mem_iff.mp ht with rfl | rfl
  · exact ⟨Or.inr hst, by by_cases hq : q = w; exacts [Or.inl hq, Or.inr (side_step hF hll hst hq)]⟩
  · refine ⟨?_, Or.inr hst⟩
    by_cases hp : p = w
    · exact Or.inl hp
    · rw [Sym2.eq_swap] at hF; exact Or.inr (side_step hF hll hst hp)

lemma mem_vs_sideA (hll : Loopless F) {t : V} (ht : t ∈ vs (sideA F w x)) : t = w ∨ side F w x t := by
  obtain ⟨e, he, hte⟩ := mem_vs.mp ht
  induction e using Sym2.ind with
  | _ p q =>
    have := sideA_ends hll he
    rcases Sym2.mem_iff.mp hte with rfl | rfl
    exacts [this.1, this.2]

lemma not_mem_vs_sdiff_of_side {t : V} (ht : side F w x t) : t ∉ vs (F \ sideA F w x) := by
  intro h
  obtain ⟨e, he, hte⟩ := mem_vs.mp h
  rw [Finset.mem_sdiff] at he
  exact he.2 (mem_sideA.mpr ⟨he.1, t, hte, ht⟩)

lemma deg_sideA_of_side {t : V} (ht : side F w x t) : deg (sideA F w x) t = deg F t := by
  unfold deg
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_sideA]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, t, h.2, ht⟩, h.2⟩⟩

lemma deg_sideA_of_not (hll : Loopless F) {t : V} (htw : t ≠ w) (ht : ¬ side F w x t) :
    deg (sideA F w x) t = 0 := by
  rw [deg_eq_zero_iff]
  intro h
  rcases mem_vs_sideA hll h with h | h
  exacts [htw h, ht h]

lemma even_sideA (hll : Loopless F) (hev : EvenDeg F) : EvenDeg (sideA F w x) := by
  classical
  have hll' : Loopless (sideA F w x) := fun e he => hll e (mem_sideA.mp he).1
  have hother : ∀ t, t ≠ w → deg (sideA F w x) t % 2 = 0 := fun t htw => by
    by_cases ht : side F w x t
    · rw [deg_sideA_of_side ht]; exact hev t
    · rw [deg_sideA_of_not hll htw ht]
  intro t
  by_cases htw : t = w
  · subst htw
    have hs := sum_deg _ hll'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hs
    have hE : Even (∑ s ∈ Finset.univ.erase t, deg (sideA F t x) s) :=
      Finset.even_sum _ fun s hs => Nat.even_iff.mpr (hother s (Finset.ne_of_mem_erase hs))
    obtain ⟨k, hk⟩ := hE
    omega
  · exact hother t htw

lemma even_sdiff_sideA (hll : Loopless F) (hev : EvenDeg F) : EvenDeg (F \ sideA F w x) := by
  intro t
  have h1 := deg_sdiff_add (sideA_subset : sideA F w x ⊆ F) t
  have h2 := even_sideA (w := w) (x := x) hll hev t
  have h3 := hev t
  omega

lemma reach_sideA (_hll : Loopless F) {t : V} (ht : side F w x t) : (gr (sideA F w x)).Reachable x t := by
  have h := ht.2
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail s r hxs hsr ih =>
    obtain ⟨hF, hne⟩ := gr_adj.mp hsr
    have hxs' : (gr (delv F {w})).Reachable x s := (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hxs
    have hsw : s ≠ w := fun h => (mem_delv.mp hF).2 w (by simp) (h ▸ Sym2.mem_mk_left _ _)
    exact (ih ⟨hsw, hxs'⟩).trans (gr_adj.mpr ⟨mem_sideA.mpr ⟨(mem_delv.mp hF).1, s, Sym2.mem_mk_left _ _,
      hsw, hxs'⟩, hne⟩).reachable

lemma conn_sideA (hll : Loopless F) (hxw : x ≠ w) : Conn (sideA F w x) := by
  refine conn_of_root (r := x) fun t ht => ?_
  rcases mem_vs_sideA hll ht with rfl | hs
  · obtain ⟨e, he, hte⟩ := mem_vs.mp ht
    induction e using Sym2.ind with
    | _ p q =>
      obtain ⟨hF, s, hse, hss⟩ := mem_sideA.mp he
      have hsp : ∃ r, s(s, r) = s(p, q) := by
        rcases Sym2.mem_iff.mp hse with rfl | rfl
        exacts [⟨q, rfl⟩, ⟨p, Sym2.eq_swap⟩]
      obtain ⟨r, hr⟩ := hsp
      have hrt : r = t := by
        have : t ∈ s(s, r) := hr ▸ hte
        rcases Sym2.mem_iff.mp this with h | h
        · exact absurd h.symm hss.1
        · exact h.symm
      subst hrt
      exact (reach_sideA hll hss).trans (gr_adj.mpr ⟨hr ▸ he, hss.1⟩).reachable
  · exact reach_sideA hll hs

/-- On the side `B = F − A`, every vertex reaches `w`. -/
lemma reach_sdiff (hll : Loopless F) (hxs : side F w x x) :
    ∀ {t s : V}, (gr F).Walk t s → s = x → t ≠ w → ¬ side F w x t → (gr (F \ sideA F w x)).Reachable t w := by
  intro t s p
  induction p with
  | nil => intro h _ ht; subst h; exact absurd hxs ht
  | @cons a b c hadj p ih =>
    intro hc haw ha
    obtain ⟨hF, hne⟩ := gr_adj.mp hadj
    have hnA : s(a, b) ∉ sideA F w x := by
      intro h
      rcases (sideA_ends hll h).1 with h1 | h1
      exacts [haw h1, ha h1]
    have hstep : (gr (F \ sideA F w x)).Reachable a b :=
      (gr_adj.mpr ⟨Finset.mem_sdiff.mpr ⟨hF, hnA⟩, hne⟩).reachable
    by_cases hbw : b = w
    · subst hbw; exact hstep
    · have hb : ¬ side F w x b := by
        intro hb
        rw [Sym2.eq_swap] at hF
        exact ha (side_step hF hll hb haw)
      exact hstep.trans (ih hc hbw hb)

lemma conn_sdiff_sideA (hll : Loopless F) (hc : Conn F) (hxF : x ∈ vs F) (hxw : x ≠ w) :
    Conn (F \ sideA F w x) := by
  have hxs : side F w x x := ⟨hxw, SimpleGraph.Reachable.rfl⟩
  have hw : ∀ t ∈ vs (F \ sideA F w x), t = w ∨ (gr (F \ sideA F w x)).Reachable t w := by
    intro t ht
    by_cases htw : t = w
    · exact Or.inl htw
    · have htF : t ∈ vs F := vs_mono Finset.sdiff_subset ht
      have hts : ¬ side F w x t := fun h => not_mem_vs_sdiff_of_side h ht
      obtain ⟨p⟩ := hc t htF x hxF
      exact Or.inr (reach_sdiff hll hxs p rfl htw hts)
  intro a ha b hb
  rcases hw a ha with rfl | ha' <;> rcases hw b hb with rfl | hb'
  · rfl
  · exact hb'.symm
  · exact ha'
  · exact ha'.trans hb'.symm

end cut

end LeanAportes.GallaiTwoDegenerate
