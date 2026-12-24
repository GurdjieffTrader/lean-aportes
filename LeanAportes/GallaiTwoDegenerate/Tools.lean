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

public import LeanAportes.GallaiTwoDegenerate.Template

@[expose] public section

/-! # Tools: degrees in paths, removing vertices, reachability, shortest paths -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

def Loopless (F : Finset (Sym2 V)) : Prop := ∀ e ∈ F, ¬ e.IsDiag

/-- Every nonempty subset of edges has a vertex of degree 1 or 2. -/
def TwoDeg (F : Finset (Sym2 V)) : Prop :=
  ∀ F' ⊆ F, F'.Nonempty → ∃ v, 0 < deg F' v ∧ deg F' v ≤ 2

/-- A non-isolated vertex of degree at most 2. -/
def Low (F : Finset (Sym2 V)) (v : V) : Prop := v ∈ vs F ∧ deg F v ≤ 2

/-! ## Degrees -/

lemma deg_union {A B : Finset (Sym2 V)} (h : Disjoint A B) (v : V) :
    deg (A ∪ B) v = deg A v + deg B v := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

lemma deg_sdiff_add {F S : Finset (Sym2 V)} (h : S ⊆ F) (v : V) :
    deg (F \ S) v + deg S v = deg F v := by
  rw [← deg_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

/-- Degree of `t` in the path `p`. -/
abbrev pdeg (p : List V) (t : V) : ℕ := deg (pedges p).toFinset t

lemma pdeg_not_mem {p : List V} {t : V} (ht : t ∉ p) : pdeg p t = 0 := by
  rw [deg_eq_zero_iff]
  intro h
  obtain ⟨e, he, hte⟩ := mem_vs.mp h
  exact ht (mem_of_mem_pedges (List.mem_toFinset.mp he) hte)

lemma pdeg_head {t b : V} {l : List V} (hnd : (t :: b :: l).Nodup) : pdeg (t :: b :: l) t = 1 := by
  unfold pdeg deg
  rw [Finset.card_eq_one]
  refine ⟨s(t, b), ?_⟩
  ext e
  simp only [Finset.mem_filter, List.mem_toFinset, pedges_cons_cons, List.mem_cons,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h | h, hte⟩
    · exact h
    · exact absurd (mem_of_mem_pedges h hte) (List.nodup_cons.mp hnd).1
  · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩

lemma toFinset_pedges_reverse (p : List V) :
    (pedges p.reverse).toFinset = (pedges p).toFinset := by
  rw [pedges_reverse, List.toFinset_reverse]

lemma pdeg_reverse (p : List V) (t : V) : pdeg p.reverse t = pdeg p t := by
  unfold pdeg; rw [toFinset_pedges_reverse]

lemma pdeg_last {A : List V} {b t : V} (hnd : (A ++ [b, t]).Nodup) : pdeg (A ++ [b, t]) t = 1 := by
  rw [← pdeg_reverse]
  have : (A ++ [b, t]).reverse = t :: b :: A.reverse := by simp
  rw [this]
  apply pdeg_head
  rw [← this]; exact List.nodup_reverse.mpr hnd

lemma pdeg_mid {A B : List V} {a t b : V} (hnd : (A ++ a :: t :: b :: B).Nodup) :
    pdeg (A ++ a :: t :: b :: B) t = 2 := by
  have hab : a ≠ b := by
    intro h; subst h
    have := (List.nodup_append.mp hnd).2.1
    simp at this
  have htA : t ∉ A ++ [a] := by
    intro h
    have h1 := List.nodup_append.mp hnd
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact h1.2.2 t h t (by simp) rfl
    · simp at h1
  have htB : t ∉ b :: B := by
    have := (List.nodup_append.mp hnd).2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at this
    simp only [List.mem_cons, not_or]
    exact ⟨this.2.1.1, this.2.1.2⟩
  unfold pdeg deg
  have : (pedges (A ++ a :: t :: b :: B)).toFinset.filter (fun e => t ∈ e) = {s(a, t), s(t, b)} := by
    ext e
    rw [pedges_join, pedges_cons_cons, pedges_cons_cons]
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_cons,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h | h, hte⟩
      · exact absurd (mem_of_mem_pedges h hte) htA
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (mem_of_mem_pedges h hte) htB
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_left _ _⟩
  rw [this, Finset.card_pair]
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact hab (h1.trans h2)
  · exact hab h1

lemma mem_vs_of_deg {F : Finset (Sym2 V)} {v : V} (h : 0 < deg F v) : v ∈ vs F := deg_pos_iff.mp h

lemma card_vs_add_two {F₁ F : Finset (Sym2 V)} (hsub : F₁ ⊆ F) {u v : V} (huv : u ≠ v)
    (hu : u ∈ vs F) (hv : v ∈ vs F) (hu' : u ∉ vs F₁) (hv' : v ∉ vs F₁) :
    (vs F₁).card + 2 ≤ (vs F).card := by
  have h1 : vs F₁ ⊆ ((vs F).erase u).erase v := by
    intro t ht
    simp only [Finset.mem_erase]
    exact ⟨fun h => hv' (h ▸ ht), fun h => hu' (h ▸ ht), vs_mono hsub ht⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩),
    Finset.card_erase_of_mem hu] at h2
  have : 2 ≤ (vs F).card := by
    have : ({u, v} : Finset V) ⊆ vs F := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair huv] at this
  omega

/-! ## Removing vertices -/

/-- The edges of `F` that do not touch `W`. -/
def delv (F : Finset (Sym2 V)) (W : Finset V) : Finset (Sym2 V) :=
  F.filter fun e => ∀ w ∈ W, w ∉ e

lemma delv_subset (F : Finset (Sym2 V)) (W : Finset V) : delv F W ⊆ F := Finset.filter_subset _ _

lemma mem_delv {F : Finset (Sym2 V)} {W : Finset V} {e : Sym2 V} :
    e ∈ delv F W ↔ e ∈ F ∧ ∀ w ∈ W, w ∉ e := Finset.mem_filter

lemma deg_delv_of_mem {F : Finset (Sym2 V)} {W : Finset V} {x : V} (hx : x ∈ W) :
    deg (delv F W) x = 0 := by
  rw [deg_eq_zero_iff]
  intro h
  obtain ⟨e, he, hxe⟩ := mem_vs.mp h
  exact (mem_delv.mp he).2 x hx hxe

lemma deg_delv {F : Finset (Sym2 V)} {W : Finset V} {x : V} (hx : x ∉ W) :
    deg F x = deg (delv F W) x + (W.filter fun w => s(x, w) ∈ F).card := by
  have hsplit : F.filter (fun e => x ∈ e) = (delv F W).filter (fun e => x ∈ e) ∪
      (W.filter fun w => s(x, w) ∈ F).image (fun w => s(x, w)) := by
    ext e
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_filter, mem_delv]
    constructor
    · rintro ⟨he, hxe⟩
      by_cases h : ∀ w ∈ W, w ∉ e
      · exact Or.inl ⟨⟨he, h⟩, hxe⟩
      · push Not at h
        obtain ⟨w, hw, hwe⟩ := h
        have hew : e = s(x, w) := by
          rw [Sym2.mem_iff_exists] at hxe
          obtain ⟨y, rfl⟩ := hxe
          rcases Sym2.mem_iff.mp hwe with h | h
          · exact absurd (h ▸ hw) hx
          · rw [h]
        exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, hew ▸ he⟩, hew.symm⟩
    · intro h
      rcases h with h | h
      · exact ⟨h.1.1, h.2⟩
      · obtain ⟨w, hw, hwe⟩ := h
        rw [← hwe]
        exact ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left _ _⟩
  have hdisj : Disjoint ((delv F W).filter (fun e => x ∈ e))
      ((W.filter fun w => s(x, w) ∈ F).image (fun w => s(x, w))) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he'
    exact (mem_delv.mp (Finset.mem_filter.mp he).1).2 w (Finset.mem_filter.mp hw).1
      (Sym2.mem_mk_right _ _)
  unfold deg
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective]
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

lemma delv_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) (W : Finset V) : delv F₁ W ⊆ delv F₂ W := by
  intro e he; rw [mem_delv] at he ⊢; exact ⟨h he.1, he.2⟩

/-! ## Reachability -/

/-- A set of vertices closed under the edges of `F` contains everything reachable. -/
lemma reach_closed {F : Finset (Sym2 V)} {R : V → Prop} {a y : V} (ha : R a)
    (hcl : ∀ p q, s(p, q) ∈ F → p ≠ q → R p → R q) (h : (gr F).Reachable a y) : R y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ha
  | @cons u v t hadj w ih =>
    rw [gr_adj] at hadj
    exact ih (hcl u v hadj.1 hadj.2 ha)

lemma reachable_edge {F : Finset (Sym2 V)} {a b : V} (h : s(a, b) ∈ F) : (gr F).Reachable a b := by
  by_cases hab : a = b
  · subst hab; rfl
  · exact (gr_adj.mpr ⟨h, hab⟩).reachable

lemma not_reachable_of_not_mem_vs {F : Finset (Sym2 V)} {a y : V} (hy : y ∉ vs F) (hay : a ≠ y) :
    ¬ (gr F).Reachable a y := fun h => hy (mem_vs_of_reachable h hay)

lemma pedges_support {F : Finset (Sym2 V)} {u v : V} (w : (gr F).Walk u v) :
    pedges w.support = w.edges := by
  induction w with
  | nil => simp
  | @cons a b c hadj w ih =>
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, ← ih]
    cases w with
    | nil => simp
    | cons h w' => simp

lemma edges_mem_of_walk {F : Finset (Sym2 V)} {u v : V} (w : (gr F).Walk u v) :
    ∀ e ∈ pedges w.support, e ∈ F := by
  intro e he
  rw [pedges_support] at he
  have := w.edges_subset_edgeSet he
  simp only [gr, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at this
  exact this.1

/-- A shortest path from `u` to `v`, as a list. -/
lemma exists_shortest {F : Finset (Sym2 V)} {u v : V} (h : (gr F).Reachable u v) :
    ∃ p : List V, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧ (∀ e ∈ pedges p, e ∈ F) ∧
      p.length = (gr F).dist u v + 1 := by
  obtain ⟨w, hw, hlen⟩ := h.exists_path_of_dist
  refine ⟨w.support, (SimpleGraph.Walk.isPath_def w).mp hw, ?_, ?_, edges_mem_of_walk w, ?_⟩
  · cases w <;> simp
  · rw [List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]
  · rw [SimpleGraph.Walk.length_support, hlen]

lemma exists_walk_of_list {F : Finset (Sym2 V)} : ∀ (p : List V) (u v : V), p.Nodup →
    p.head? = some u → p.getLast? = some v → (∀ e ∈ pedges p, e ∈ F) →
    ∃ w : (gr F).Walk u v, w.length + 1 = p.length
  | [], _, _, _, h, _, _ => by simp at h
  | [a], u, v, _, hu, hv, _ => by
    simp at hu hv; subst hu; subst hv; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: l, u, v, hnd, hu, hv, hF => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    obtain ⟨w, hw⟩ := exists_walk_of_list (b :: l) b v hnd.of_cons rfl
      (by rw [List.getLast?_cons_cons] at hv; exact hv) (fun e he => hF e (by simp [he]))
    have hadj : (gr F).Adj a b := by
      rw [gr_adj]
      exact ⟨hF _ (by simp), fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)⟩
    exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩

lemma reachable_of_list {F : Finset (Sym2 V)} {p : List V} {u v : V} (hnd : p.Nodup)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hF : ∀ e ∈ pedges p, e ∈ F) :
    (gr F).Reachable u v := by
  obtain ⟨w, -⟩ := exists_walk_of_list p u v hnd hu hv hF
  exact ⟨w⟩

lemma dist_le_of_list {F : Finset (Sym2 V)} {p : List V} {u v : V} (hnd : p.Nodup)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hF : ∀ e ∈ pedges p, e ∈ F) :
    (gr F).dist u v + 1 ≤ p.length := by
  obtain ⟨w, hw⟩ := exists_walk_of_list p u v hnd hu hv hF
  have := SimpleGraph.dist_le w
  omega

/-- In a shortest path there are no shortcuts from the first vertex. -/
lemma no_shortcut {F : Finset (Sym2 V)} {u v c : V} {A B : List V}
    (hnd : (A ++ c :: B).Nodup) (hu : (A ++ c :: B).head? = some u)
    (hv : (A ++ c :: B).getLast? = some v) (hF : ∀ e ∈ pedges (A ++ c :: B), e ∈ F)
    (hlen : (A ++ c :: B).length = (gr F).dist u v + 1) (hA : 2 ≤ A.length) (huc : s(u, c) ∈ F) :
    False := by
  obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
    cases A with
    | nil => simp at hA
    | cons a A' => exact ⟨a, A', rfl⟩
  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hu
  subst hu
  have hsuf : ∀ e ∈ pedges (c :: B), e ∈ F := by
    intro e he
    apply hF
    rw [List.cons_append, ← List.cons_append, pedges_join]
    exact List.mem_append_right _ he
  have hnd' : (a :: c :: B).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (List.nodup_append.mp hnd).2.1⟩
    intro h
    have h1 := List.nodup_cons.mp hnd
    exact h1.1 (List.mem_append_right _ h)
  have hlast : (a :: c :: B).getLast? = some v := by
    have e1 : (a :: c :: B).getLast? = (c :: B).getLast? := by simp [List.getLast?_cons]
    have e2 : (a :: A' ++ c :: B).getLast? = (c :: B).getLast? := by
      rw [List.getLast?_append]; simp [List.getLast?_cons]
    rw [e1, ← e2]; exact hv
  have := dist_le_of_list hnd' rfl hlast (by
    intro e he
    rw [pedges_cons_cons] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact huc
    · exact hsuf e he)
  simp only [List.length_cons, List.cons_append, List.length_append] at this hlen hA
  omega

/-! ## Disconnected graphs -/

open Classical in
/-- If two non-isolated vertices do not reach each other, `F` splits into two smaller pieces. -/
theorem good_of_not_reachable {F : Finset (Sym2 V)} (hIH : IHyp F) (hNT : NoTri F) {x y : V}
    (hx : x ∈ vs F) (hy : y ∈ vs F) (hxy : ¬ (gr F).Reachable x y) : Good F := by
  set R : V → Prop := fun v => (gr F).Reachable x v
  set FA := F.filter fun e => ∃ v ∈ e, R v with hFA
  set FB := F \ FA with hFB
  have hall : ∀ e ∈ F, ∀ a ∈ e, ∀ b ∈ e, R a → R b := by
    intro e he a ha b hb hRa
    obtain ⟨p, q⟩ := e
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact hRa
    · exact hRa.trans (reachable_edge he)
    · exact hRa.trans (reachable_edge (Sym2.eq_swap ▸ he))
    · exact hRa
  have hA : ∀ e, e ∈ FA ↔ e ∈ F ∧ ∃ v ∈ e, R v := fun e => Finset.mem_filter
  have hvA : ∀ v, v ∈ vs FA → R v := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_vs.mp hv
    obtain ⟨he, u, hue, hRu⟩ := (hA e).mp he
    exact hall e he u hue v hve hRu
  have hvB : ∀ v, v ∈ vs FB → ¬ R v := by
    intro v hv hRv
    obtain ⟨e, he, hve⟩ := mem_vs.mp hv
    exact (Finset.mem_sdiff.mp he).2 ((hA e).mpr ⟨(Finset.mem_sdiff.mp he).1, v, hve, hRv⟩)
  have hdegA : ∀ v, R v → deg FA v = deg F v := fun v hRv =>
    deg_eq_of_forall (Finset.filter_subset _ _) fun e he hve => (hA e).mpr ⟨he, v, hve, hRv⟩
  have hdegB : ∀ v, ¬ R v → deg FB v = deg F v := fun v hRv =>
    deg_eq_of_forall Finset.sdiff_subset fun e he hve => Finset.mem_sdiff.mpr ⟨he, fun h =>
      hRv (hall e he _ ((hA e).mp h).2.choose_spec.1 v hve ((hA e).mp h).2.choose_spec.2)⟩
  have hntA : NoTri FA := by
    intro a b c habc
    have hRa := hvA a (mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_left _ _⟩)
    have hRb := hvA b (mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩)
    have hRc := hvA c (mem_vs.mpr ⟨s(b, c), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩)
    refine hNT a b c ⟨habc.1, habc.2.1, habc.2.2.1,
      habc.2.2.2.1.trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
    · rw [← hdegA a hRa]; exact habc.2.2.2.2.1
    · rw [← hdegA b hRb]; exact habc.2.2.2.2.2.1
    · rw [← hdegA c hRc]; exact habc.2.2.2.2.2.2
  have hntB : NoTri FB := by
    intro a b c habc
    have hRa := hvB a (mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_left _ _⟩)
    have hRb := hvB b (mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩)
    have hRc := hvB c (mem_vs.mpr ⟨s(b, c), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩)
    refine hNT a b c ⟨habc.1, habc.2.1, habc.2.2.1, habc.2.2.2.1.trans Finset.sdiff_subset,
      ?_, ?_, ?_⟩
    · rw [← hdegB a hRa]; exact habc.2.2.2.2.1
    · rw [← hdegB b hRb]; exact habc.2.2.2.2.2.1
    · rw [← hdegB c hRc]; exact habc.2.2.2.2.2.2
  obtain ⟨ey, hey, hyey⟩ := mem_vs.mp hy
  obtain ⟨ex, hex, hxex⟩ := mem_vs.mp hx
  have hAne : FA ≠ F := by
    intro h
    rw [← h] at hey
    exact hxy (hvA y (mem_vs.mpr ⟨ey, hey, hyey⟩))
  have hBne : FB ≠ F := by
    intro h
    rw [← h] at hex
    exact hvB x (mem_vs.mpr ⟨ex, hex, hxex⟩) (SimpleGraph.Reachable.refl x)
  obtain ⟨DA, hDA, hlA⟩ := hIH FA (Finset.filter_subset _ _) hAne hntA
  obtain ⟨DB, hDB, hlB⟩ := hIH FB Finset.sdiff_subset hBne hntB
  have hD := hDA.append hDB Finset.disjoint_sdiff
  rw [show FA ∪ FB = F from Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] at hD
  refine ⟨_, hD, ?_⟩
  have hvs : vs F = vs FA ∪ vs FB := by
    rw [← vs_union, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hdv : Disjoint (vs FA) (vs FB) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact hvB v h2 (hvA v h1)
  rw [hvs, Finset.card_union_of_disjoint hdv, List.length_append]
  omega

/-! ## Replacing or extending paths of a decomposition -/

/-- Replace a path `p` by two paths that cover its edges and new edges `N`. -/
lemma IsDec.replace {F : Finset (Sym2 V)} {p : List V} {D : List (List V)} (h : IsDec F (p :: D))
    {p₁ p₂ : List V} (h₁ : IsP p₁) (h₂ : IsP p₂) {N : List (Sym2 V)}
    (hperm : (pedges p₁ ++ pedges p₂).Perm (pedges p ++ N)) (hN : N.Nodup)
    (hNF : ∀ e ∈ N, e ∉ F) : IsDec (F ∪ N.toFinset) (p₁ :: p₂ :: D) := by
  have hold : ∀ e, e ∈ pedges p ++ D.flatMap pedges ↔ e ∈ F := by
    intro e; have := h.2.2 e; simpa [List.flatMap_cons] using this
  have hperm' : (List.flatMap pedges (p₁ :: p₂ :: D)).Perm ((pedges p ++ D.flatMap pedges) ++ N) := by
    simp only [List.flatMap_cons, ← List.append_assoc]
    refine (hperm.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact (List.perm_append_comm.append_left _)
  refine ⟨fun r hr => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact h₁
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h₂
    · exact h.1 r (List.mem_cons_of_mem _ hr)
  · rw [hperm'.nodup_iff, List.nodup_append]
    refine ⟨by simpa [List.flatMap_cons] using h.2.1, hN, fun a ha b hb hab => ?_⟩
    subst hab
    exact hNF a hb ((hold a).mp ha)
  · rw [hperm'.mem_iff, List.mem_append, hold, Finset.mem_union, List.mem_toFinset]

/-- Extend the first path, which ends at `w`, by `w :: q`, if `q` avoids that path. -/
lemma IsDec.extend_first {F : Finset (Sym2 V)} {p₀ : List V} {D : List (List V)} {w : V}
    (h : IsDec F ((p₀ ++ [w]) :: D)) (q : List V) (hq : (w :: q).Nodup)
    (hnot : ∀ y ∈ q, y ∉ p₀) (hdisj : ∀ e ∈ pedges (w :: q), e ∉ F) :
    IsDec (F ∪ (pedges (w :: q)).toFinset) ((p₀ ++ w :: q) :: D) := by
  have hp := h.1 _ List.mem_cons_self
  have hj : pedges (p₀ ++ w :: q) = pedges (p₀ ++ [w]) ++ pedges (w :: q) := pedges_join _ _ _
  have hperm : (pedges (p₀ ++ w :: q) ++ []).Perm (pedges (p₀ ++ [w]) ++ pedges (w :: q)) := by
    rw [List.append_nil, hj]
  have hP : IsP (p₀ ++ w :: q) := by
    refine ⟨?_, by have := hp.2; simp at this ⊢; omega⟩
    rw [List.nodup_append]
    refine ⟨(List.nodup_append.mp hp.1).1, hq, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (List.nodup_append.mp hp.1).2.2 a ha a (List.mem_singleton_self a) rfl
    · exact hnot a hb ha
  -- using `replace` would need a second path with no edges: we avoid that and do it directly
  have hold : ∀ e, e ∈ pedges (p₀ ++ [w]) ++ D.flatMap pedges ↔ e ∈ F := by
    intro e; have := h.2.2 e; simpa [List.flatMap_cons] using this
  refine ⟨fun r hr => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hP
    · exact h.1 r (List.mem_cons_of_mem _ hr)
  · simp only [List.flatMap_cons, hj, List.append_assoc]
    have h0 : (pedges (p₀ ++ [w]) ++ D.flatMap pedges).Nodup := by
      simpa [List.flatMap_cons] using h.2.1
    rw [List.nodup_append] at h0 ⊢
    refine ⟨h0.1, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨pedges_nodup hq, h0.2.1, fun a ha b hb hab => ?_⟩
      subst hab
      exact hdisj a ha ((hold a).mp (List.mem_append_right _ hb))
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.mp hb with hb | hb
      · exact hdisj a hb ((hold a).mp (List.mem_append_left _ ha))
      · exact h0.2.2 a ha a hb rfl
  · simp only [List.flatMap_cons, hj, List.mem_append, Finset.mem_union, List.mem_toFinset]
    have := hold e
    simp only [List.mem_append] at this
    tauto

/-- Move to the front, oriented to end at `w`, the path that ends at a vertex `w` of
degree 1. The vertices of that path are reachable from `w`. -/
lemma IsDec.front {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {w : V}
    (hw : deg F w = 1) : ∃ p₀ D', IsDec F ((p₀ ++ [w]) :: D') ∧ D'.length + 1 = D.length ∧
      (∀ t ∈ p₀, (gr F).Reachable w t) ∧ ∀ r ∈ D', r ∈ D := by
  obtain ⟨p, hpD, hend⟩ := h.exists_end hw
  have h1 : IsDec F (p :: D.erase p) := h.perm (List.perm_cons_erase hpD)
  have hlen : (D.erase p).length + 1 = D.length := by
    rw [List.length_erase_of_mem hpD]
    have := List.length_pos_of_mem hpD; omega
  obtain ⟨p', h2, hlast⟩ : ∃ p', IsDec F (p' :: D.erase p) ∧ p'.getLast? = some w := by
    rcases hend with hh | hl
    · refine ⟨p.reverse, h1.reverse_head, ?_⟩
      rw [List.getLast?_reverse]; exact hh
    · exact ⟨p, h1, hl⟩
  obtain ⟨p₀, rfl⟩ : ∃ p₀, p' = p₀ ++ [w] := by
    have hne : p' ≠ [] := by rintro rfl; simp at hlast
    refine ⟨p'.dropLast, ?_⟩
    have := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_some_getLast hne] at hlast
    simp at hlast
    rw [← hlast]; exact this.symm
  refine ⟨p₀, D.erase p, h2, hlen, fun t ht => ?_, fun r hr => List.mem_of_mem_erase hr⟩
  exact h2.reachable List.mem_cons_self (by simp) (by simp [ht])

end LeanAportes.GallaiTwoDegenerate

end
