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

public import LeanAportes.GallaiTreewidthThree.ClaimFive

@[expose] public section

/-! # Claim 4: a two-edge cut induces a cycle

Tools: contracting a path whose interior vertices do not touch `H` leaves `H + bd` as a minor of the partial
3-tree, and subdividing an edge of a decomposition with the interior vertices of a path does not change the number
of paths. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma chain_all_reach {R : Finset (Sym2 V)} : ∀ {a : V} {l : List V}, List.IsChain (gr R).Adj (a :: l) →
    ∀ t ∈ a :: l, (gr R).Reachable a t
  | _, [], _, t, ht => by
    rw [List.mem_singleton] at ht; subst ht; exact SimpleGraph.Reachable.rfl
  | a, b :: l, h, t, ht => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact SimpleGraph.Reachable.rfl
    · exact h.1.reachable.trans (chain_all_reach h.2 t ht)

lemma mem_vs_insert {e : Sym2 V} {H : Finset (Sym2 V)} {w : V} : w ∈ vs (insert e H) ↔ w ∈ e ∨ w ∈ vs H := by
  simp only [mem_vs, Finset.mem_insert]
  constructor
  · rintro ⟨f, rfl | hf, hw⟩
    · exact Or.inl hw
    · exact Or.inr ⟨f, hf, hw⟩
  · rintro (hw | ⟨f, hf, hw⟩)
    · exact ⟨e, Or.inl rfl, hw⟩
    · exact ⟨f, Or.inr hf, hw⟩

/-- Contract the interior vertices of a path from `b` to `d` that do not touch `H`: `H + bd` is a partial
`k`-tree. -/
theorem pkt_path {k : ℕ} {H : Finset (Sym2 V)} : ∀ (l : List V) (F : Finset (Sym2 V)) (b d : V), PKT k F →
    H ⊆ F → (b :: l).Nodup → l.getLast? = some d → (∀ e ∈ pedges (b :: l), e ∈ F) →
    (∀ w ∈ l, w ≠ d → w ∉ vs H) → PKT k (insert s(b, d) H)
  | [], _, _, _, _, _, _, hl, _, _ => by simp at hl
  | [w], F, b, d, hp, hHF, _, hl, hE, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact pkt_mono hp (Finset.insert_subset (hE _ (by simp)) hHF)
  | w :: r :: rest, F, b, d, hp, hHF, hnd, hl, hE, hint => by
    have hll := pkt_loopless hp
    have hdl : d ∈ r :: rest := by
      have := List.mem_of_getLast? hl
      rw [List.getLast?_cons_cons] at hl
      exact List.mem_of_getLast? hl
    have hnd' : (w :: r :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hwd : w ≠ d := fun h' => (List.nodup_cons.mp hnd').1 (h' ▸ hdl)
    have hwH : w ∉ vs H := hint w List.mem_cons_self hwd
    have hbw : s(w, b) ∈ F := by rw [Sym2.eq_swap]; exact hE _ (by simp)
    have hbr : b ≠ r := fun h' => (List.nodup_cons.mp hnd).1 (by simp [h'])
    have hwr : w ≠ r := fun h' => (List.nodup_cons.mp hnd').1 (by simp [h'])
    refine pkt_path (r :: rest) (contr F w b) b d (pkt_contr hp hbw) ?_ ?_ ?_ ?_ ?_
    · intro e he
      have hwe : w ∉ e := fun h' => hwH (mem_vs.mpr ⟨e, he, h'⟩)
      exact mem_contr.mpr ⟨⟨e, hHF he, map_ctr_of_not_mem hwe⟩, hll e (hHF he)⟩
    · have := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun h' => this.1 (List.mem_cons_of_mem _ h'), (List.nodup_cons.mp hnd').2⟩
    · rw [List.getLast?_cons_cons] at hl; exact hl
    · intro e he
      rw [pedges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · refine mem_contr.mpr ⟨⟨s(w, r), hE _ (by simp), ?_⟩, ?_⟩
        · change s(ctr w b w, ctr w b r) = s(b, r)
          rw [ctr_self, ctr_of_ne (Ne.symm hwr)]
        · exact fun h' => hbr (Sym2.mk_isDiag_iff.mp h')
      · have heF : e ∈ F := hE e (by
          rw [pedges_cons_cons, pedges_cons_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
        have hwe : w ∉ e := fun h' => (List.nodup_cons.mp hnd').1 (mem_of_mem_pedges he h')
        exact mem_contr.mpr ⟨⟨e, heF, map_ctr_of_not_mem hwe⟩, hll e heF⟩
    · intro t ht htd
      exact hint t (List.mem_cons_of_mem _ ht) htd

/-- Subdivide the edge `xd` of a decomposition with the interior vertices of a path. -/
theorem IsDec.subdivide_path : ∀ (l : List V) {G : Finset (Sym2 V)} {D : List (List V)} (x d : V), IsDec G D →
    (x :: l).Nodup → l.getLast? = some d → s(x, d) ∈ G → (∀ w ∈ l, w ≠ d → w ∉ vs G) →
    ∃ D', IsDec ((G.erase s(x, d)) ∪ (pedges (x :: l)).toFinset) D' ∧ D'.length = D.length
  | [], _, _, _, _, _, _, hl, _, _ => by simp at hl
  | [w], G, D, x, d, h, _, hl, hxd, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    refine ⟨D, ?_, rfl⟩
    have : (G.erase s(x, w)) ∪ (pedges [x, w]).toFinset = G := by
      ext e
      simp only [Finset.mem_union, Finset.mem_erase, pedges_cons_cons, pedges_single, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
      constructor
      · rintro (⟨-, he⟩ | rfl)
        · exact he
        · exact hxd
      · intro he
        by_cases h' : e = s(x, w)
        · exact Or.inr h'
        · exact Or.inl ⟨h', he⟩
    rw [this]; exact h
  | w :: r :: rest, G, D, x, d, h, hnd, hl, hxd, hint => by
    have hdl : d ∈ r :: rest := by
      rw [List.getLast?_cons_cons] at hl
      exact List.mem_of_getLast? hl
    have hnd' : (w :: r :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hwd : w ≠ d := fun h' => (List.nodup_cons.mp hnd').1 (h' ▸ hdl)
    have hxd' : x ≠ d := fun h' => (List.nodup_cons.mp hnd).1 (by rw [h']; exact List.mem_cons_of_mem _ hdl)
    have hxw : x ≠ w := fun h' => (List.nodup_cons.mp hnd).1 (by simp [h'])
    have hwG : w ∉ vs G := hint w List.mem_cons_self hwd
    obtain ⟨D₁, h₁, hl₁⟩ := h.subdivide hxd hxd' hwG
    have hint' : ∀ t ∈ r :: rest, t ≠ d → t ∉ vs ((G.erase s(x, d)) ∪ {s(x, w), s(w, d)}) := by
      intro t ht htd htG
      have htx : t ≠ x := fun h' => (List.nodup_cons.mp hnd).1 (by rw [← h']; exact List.mem_cons_of_mem _ ht)
      have htw : t ≠ w := fun h' => (List.nodup_cons.mp hnd').1 (by rw [← h']; exact ht)
      obtain ⟨e, he, hte⟩ := mem_vs.mp htG
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with ⟨-, he⟩ | rfl | rfl
      · exact hint t (List.mem_cons_of_mem _ ht) htd (mem_vs.mpr ⟨e, he, hte⟩)
      · rcases Sym2.mem_iff.mp hte with h' | h'
        · exact htx h'
        · exact htw h'
      · rcases Sym2.mem_iff.mp hte with h' | h'
        · exact htw h'
        · exact htd h'
    obtain ⟨D₂, h₂, hl₂⟩ := IsDec.subdivide_path (r :: rest) w d h₁ hnd' (by
      rw [List.getLast?_cons_cons] at hl; exact hl) (by simp) hint'
    refine ⟨D₂, ?_, by rw [hl₂, hl₁]⟩
    have hwdG : s(w, d) ∉ G := fun h' => hwG (mem_vs.mpr ⟨_, h', Sym2.mem_mk_left _ _⟩)
    have hsets : (((G.erase s(x, d)) ∪ {s(x, w), s(w, d)}).erase s(w, d)) ∪ (pedges (w :: r :: rest)).toFinset =
        (G.erase s(x, d)) ∪ (pedges (x :: w :: r :: rest)).toFinset := by
      ext e
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        pedges_cons_cons, List.mem_cons]
      constructor
      · rintro (⟨hne, (⟨h1, h2⟩ | rfl | rfl)⟩ | he)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · rcases he with rfl | he
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr he))
      · rintro (⟨h1, h2⟩ | rfl | rfl | he)
        · exact Or.inl ⟨fun h' => hwdG (h' ▸ h2), Or.inl ⟨h1, h2⟩⟩
        · refine Or.inl ⟨fun h' => ?_, Or.inr (Or.inl rfl)⟩
          rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hxw h1
          · exact hxd' h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr he)
    rw [← hsets]; exact h₂

lemma tri_mem_of {p q r x y : V} (hx : x ∈ [p, q, r]) (hy : y ∈ [p, q, r]) (hxy : x ≠ y) :
    s(x, y) ∈ tri p q r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | simp [tri, Sym2.eq_swap]

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Claim 4. If removing `ab` and `cd` leaves `a` joined to `c`, `b` joined to `d` and `b` separated from `a`,
then `b = d` or `bd ∈ F`. -/
theorem claim4 (h : MinCE F) {a b c d : V} {R : Finset (Sym2 V)} (hR : R = (F.erase s(a, b)).erase s(c, d))
    (hab : s(a, b) ∈ F) (hcd : s(c, d) ∈ F) (hac : (gr R).Reachable a c) (hbd : (gr R).Reachable b d)
    (hba : ¬ (gr R).Reachable b a) (hne : b ≠ d) (hnF : s(b, d) ∉ F) : False := by
  have hll := h.loopless
  have hRF : R ⊆ F := by rw [hR]; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hmR : ∀ f ∈ F, f ≠ s(a, b) → f ≠ s(c, d) → f ∈ R := by
    intro f hf h1 h2; rw [hR]; exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hf⟩⟩
  have hCF : cc R b ⊆ F := (comp_subset R b).trans hRF
  have hnotC : ∀ t, (gr R).Reachable a t → t ∉ vs (cc R b) := by
    intro t ht htC
    obtain ⟨e, he, hte⟩ := mem_vs.mp htC
    exact hba (((mem_cc.mp he).2 t hte).trans ht.symm)
  have hinC : ∀ t, (gr R).Reachable b t → t ∈ vs R → t ∈ vs (cc R b) := by
    intro t ht htR
    obtain ⟨e, he, hte⟩ := mem_vs.mp htR
    exact mem_vs.mpr ⟨e, edge_mem_comp he hte ht, hte⟩
  have hbR : b ∈ vs R := by
    obtain ⟨w, hw, -⟩ := reach_to_nbr hbd.symm (Ne.symm hne)
    exact mem_vs.mpr ⟨_, hw, Sym2.mem_mk_right _ _⟩
  have hdR : d ∈ vs R := by
    obtain ⟨w, hw, -⟩ := reach_to_nbr hbd hne
    exact mem_vs.mpr ⟨_, hw, Sym2.mem_mk_right _ _⟩
  have hbC : b ∈ vs (cc R b) := hinC b SimpleGraph.Reachable.rfl hbR
  have hdC : d ∈ vs (cc R b) := hinC d hbd hdR
  have haC : a ∉ vs (cc R b) := hnotC a SimpleGraph.Reachable.rfl
  have haF : a ∈ vs F := mem_vs.mpr ⟨_, hab, Sym2.mem_mk_left _ _⟩
  -- every edge of `F` touching the component of `b` is in it or is `ab` or `cd`
  have htouch : ∀ f ∈ F, ∀ t ∈ f, t ∈ vs (cc R b) → f ∈ cc R b ∨ f = s(a, b) ∨ f = s(c, d) := by
    intro f hf t htf htC
    by_cases h1 : f = s(a, b)
    · exact Or.inr (Or.inl h1)
    by_cases h2 : f = s(c, d)
    · exact Or.inr (Or.inr h2)
    obtain ⟨e, he, hte⟩ := mem_vs.mp htC
    exact Or.inl (edge_mem_comp (hmR f hf h1 h2) htf ((mem_cc.mp he).2 t hte))
  -- the graph `G₂ = C + bd`
  have hvsG : vs (insert s(b, d) (cc R b)) = vs (cc R b) := by
    ext t; rw [mem_vs_insert]
    constructor
    · rintro (ht | ht)
      · rcases Sym2.mem_iff.mp ht with rfl | rfl
        · exact hbC
        · exact hdC
      · exact ht
    · exact Or.inr
  have hcard : (vs (insert s(b, d) (cc R b))).card < (vs F).card := by
    rw [hvsG]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (vs_mono hCF)).mpr ⟨a, haF, haC⟩)
  -- a path from `a` to `c` in `R`
  obtain ⟨l, hlnd, hlch, hllast⟩ := exists_nodup_chain ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hac)
  have hMR : ∀ e ∈ pedges (a :: l), e ∈ R := pedges_sub_of_chain hlch
  have hMC : ∀ t ∈ a :: l, t ∉ vs (cc R b) := fun t ht => hnotC t (chain_all_reach hlch t ht)
  have hbM : b ∉ a :: l := fun h' => hMC b h' hbC
  have hdM : d ∉ a :: l := fun h' => hMC d h' hdC
  have hsplit : a :: l = (a :: l).dropLast ++ [c] := by
    rw [← hllast]; exact (List.dropLast_append_getLast _).symm
  have hpL : pedges (a :: (l ++ [d])) = pedges (a :: l) ++ [s(c, d)] := by
    rw [← List.cons_append, hsplit, List.append_assoc, List.singleton_append, pedges_snoc2]
  have hpQ : pedges (b :: a :: (l ++ [d])) = s(b, a) :: (pedges (a :: l) ++ [s(c, d)]) := by
    rw [pedges_cons_cons, ← hpL]
  have hndL : (a :: (l ++ [d])).Nodup := by
    rw [← List.cons_append, List.nodup_append]
    exact ⟨hlnd, List.nodup_singleton d, fun x hx y hy hxy => by
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hdM hx⟩
  have hndQ : (b :: a :: (l ++ [d])).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h' => ?_, hndL⟩
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | h'
    · exact hbM h'
    · exact hne h'
  have hlastL : (a :: (l ++ [d])).getLast? = some d := by
    rw [← List.cons_append]; first | exact List.getLast?_concat .. | simp [List.getLast?_append]
  have hEQ : ∀ e ∈ pedges (b :: a :: (l ++ [d])), e ∈ F := by
    intro e he
    rw [hpQ, List.mem_cons, List.mem_append, List.mem_singleton] at he
    rcases he with rfl | he | rfl
    · rw [Sym2.eq_swap]; exact hab
    · exact hRF (hMR e he)
    · exact hcd
  have hintQ : ∀ w ∈ a :: (l ++ [d]), w ≠ d → w ∉ vs (cc R b) := by
    intro w hw hwd
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | hw
    · exact hMC w hw
    · exact absurd hw hwd
  have hpkt : PKT 3 (insert s(b, d) (cc R b)) :=
    pkt_path _ F b d h.pkt hCF hndQ hlastL hEQ hintQ
  have hconn : Conn (insert s(b, d) (cc R b)) := by
    intro x hx y hy
    rw [hvsG] at hx hy
    exact SimpleGraph.Reachable.mono (gr_mono (Finset.subset_insert _ _)) (conn_cc R b x hx y hy)
  -- close with a reducing subgraph
  have finish : ∀ (H : Finset (Sym2 V)) (D : List (List V)), IsDec H D → 2 * D.length ≤ (vs (cc R b)).card →
      H ⊆ F → (∀ f ∈ F, f ∈ cc R b ∨ f = s(a, b) ∨ f = s(c, d) → f ∈ H) → False := by
    intro H D hD hlen hHF hcov
    have habH : s(a, b) ∈ H := hcov _ hab (Or.inr (Or.inl rfl))
    have hDne : D ≠ [] := by
      rintro rfl
      have := (hD.2.2 _).mpr habH
      simp at this
    refine h.no_red hHF hD hDne ?_
    have := iso_bound (H := H) (vs_mono hCF) (fun f hf w hwf hwC => (Finset.mem_sdiff.mp hf).2
      (hcov f (Finset.mem_sdiff.mp hf).1 (htouch f (Finset.mem_sdiff.mp hf).1 w hwf hwC)))
    omega
  rcases h.ih _ hcard hpkt hconn with hgood | hk3 | hk5
  · -- `G₂` is good: subdivide `bd` with the path
    obtain ⟨D, hD, hDl⟩ := hgood
    obtain ⟨D', hD', hl'⟩ := IsDec.subdivide_path (a :: (l ++ [d])) b d hD hndQ hlastL
      (Finset.mem_insert_self _ _) (by rw [hvsG]; exact hintQ)
    refine finish _ D' hD' (by rw [hl']; rw [hvsG] at hDl; omega) ?_ ?_
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_insert.mp (Finset.mem_erase.mp he).2 with rfl | he
        · exact absurd rfl (Finset.mem_erase.mp he).1
        · exact hCF he
      · exact hEQ e (List.mem_toFinset.mp he)
    · intro f hf hcase
      rcases hcase with hfC | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h' => hnF (h' ▸ hf),
          Finset.mem_insert_of_mem hfC⟩)
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        rw [hpQ, Sym2.eq_swap]; exact List.mem_cons_self
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        rw [hpQ]; simp
  · -- `G₂` is a triangle: the third vertex has degree 2 and non-adjacent neighbours
    have hle3 := hk3.card_le
    obtain ⟨p, q, r, hpq, hqr, hpr, hG⟩ := hk3
    have hge3 := card_vs_tri hpq hqr hpr
    rw [← hG, hvsG] at hge3
    rw [hvsG] at hle3
    obtain ⟨x, hxC, hxn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {b, d}) (t := vs (cc R b))
      (by rw [Finset.card_pair hne]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxn
    obtain ⟨hxb, hxd⟩ := hxn
    have heq : ({x, b, d} : Finset V) = vs (cc R b) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_eq_three.mpr ⟨x, b, d, hxb, hxd, hne, rfl⟩]; exact hle3
    have hinT : ∀ t ∈ vs (cc R b), t ∈ [p, q, r] := by
      intro t ht; rw [← hvsG, hG] at ht; exact mem_vs_tri ht
    have hxbG : s(x, b) ∈ cc R b := by
      have h1 := tri_mem_of (hinT x hxC) (hinT b hbC) hxb
      rw [← hG] at h1
      rcases Finset.mem_insert.mp h1 with h' | h'
      · rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact absurd h2 hxb
        · exact absurd h2 hxd
      · exact h'
    have hxdG : s(x, d) ∈ cc R b := by
      have h1 := tri_mem_of (hinT x hxC) (hinT d hdC) hxd
      rw [← hG] at h1
      rcases Finset.mem_insert.mp h1 with h' | h'
      · rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact absurd h2 hxb
        · exact absurd h2 hxd
      · exact h'
    have hnb : nb F x = {b, d} := by
      ext w
      rw [mem_nb, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        rcases htouch _ hw x (Sym2.mem_mk_left _ _) hxC with hwC | h' | h'
        · have hwv : w ∈ vs (cc R b) := mem_vs.mpr ⟨_, hwC, Sym2.mem_mk_right _ _⟩
          rw [← heq] at hwv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwv
          rcases hwv with rfl | h2 | h2
          · exact absurd (Sym2.mk_isDiag_iff.mpr rfl) (hll _ hw)
          · exact Or.inl h2
          · exact Or.inr h2
        · rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
          · exact absurd (h2 ▸ hxC) haC
          · exact absurd h2 hxb
        · rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
          · exact absurd (h2 ▸ hxC) (hnotC c hac)
          · exact absurd h2 hxd
      · rintro (rfl | rfl)
        · exact hCF hxbG
        · exact hCF hxdG
    have hdeg : deg F x = 2 := by rw [deg_eq_card_nb, hnb, Finset.card_pair hne]
    exact hnF (h.claim3 hdeg (hCF hxbG) (hCF hxdG) hne)
  · -- `G₂` is a K5−: subdivide `bd` with `a` and then with the rest of the path
    obtain ⟨u, v, x, y, z, h5, hG⟩ := hk5
    have hge5 := card_vs_k5m h5
    rw [← hG, hvsG] at hge5
    have haK : a ∉ ({u, v, x, y, z} : Finset V) := by
      intro h'; apply haC; rw [← hvsG, hG]; exact k5m_sub_vs h'
    obtain ⟨D, hD, hDl⟩ := k5m_sub1 h5 haK (by rw [← hG]; exact Finset.mem_insert_self _ _)
    rw [← hG] at hD
    have had : s(a, d) ∈ sub1 (insert s(b, d) (cc R b)) b d a := by simp [sub1]
    have hint2 : ∀ w ∈ l ++ [d], w ≠ d → w ∉ vs (sub1 (insert s(b, d) (cc R b)) b d a) := by
      intro w hw hwd hwv
      have hwl : w ∈ l := by
        rcases List.mem_append.mp hw with hw | hw
        · exact hw
        · exact absurd (List.mem_singleton.mp hw) hwd
      have hwa : w ≠ a := fun h' => (List.nodup_cons.mp hlnd).1 (h' ▸ hwl)
      have hwb : w ≠ b := fun h' => hbM (h' ▸ List.mem_cons_of_mem _ hwl)
      obtain ⟨e, he, hwe⟩ := mem_vs.mp hwv
      simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with ⟨-, rfl | he⟩ | rfl | rfl
      · rcases Sym2.mem_iff.mp hwe with h' | h'
        · exact hwb h'
        · exact hwd h'
      · exact hMC w (List.mem_cons_of_mem _ hwl) (mem_vs.mpr ⟨e, he, hwe⟩)
      · rcases Sym2.mem_iff.mp hwe with h' | h'
        · exact hwb h'
        · exact hwa h'
      · rcases Sym2.mem_iff.mp hwe with h' | h'
        · exact hwa h'
        · exact hwd h'
    obtain ⟨D', hD', hl'⟩ := IsDec.subdivide_path (l ++ [d]) a d hD hndL (by simp) had hint2
    refine finish _ D' hD' (by rw [hl', hDl]; omega) ?_ ?_
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · have he' := (Finset.mem_erase.mp he).2
        simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with ⟨hne', rfl | he'⟩ | rfl | rfl
        · exact absurd rfl hne'
        · exact hCF he'
        · rw [Sym2.eq_swap]; exact hab
        · exact absurd rfl (Finset.mem_erase.mp he).1
      · exact hEQ e (by rw [pedges_cons_cons]; exact List.mem_cons_of_mem _ (List.mem_toFinset.mp he))
    · intro f hf hcase
      rcases hcase with hfC | rfl | rfl
      · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h' => ?_, ?_⟩)
        · subst h'; exact haC (mem_vs.mpr ⟨_, hfC, Sym2.mem_mk_left _ _⟩)
        · simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          exact Or.inl ⟨fun h' => hnF (h' ▸ hf), Or.inr hfC⟩
      · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h' => ?_, by simp [sub1, Sym2.eq_swap]⟩)
        rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h3⟩
        · exact hne h2
        · exact hll _ hab (Sym2.mk_isDiag_iff.mpr h3.symm)
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        rw [hpL]; simp

end MinCE

end LeanAportes.GallaiTwoDegenerate
