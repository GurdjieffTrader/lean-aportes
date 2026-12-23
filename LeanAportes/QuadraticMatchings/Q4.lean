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

public import LeanAportes.QuadraticMatchings.Q3

@[expose] public section

/-! Lemma 4.3 of Dvořák and Fink: every balanced matching of `K(Q₄)` extends. -/

open Finset

namespace LeanAportes.QuadraticMatchings

section aux

variable {k : ℕ}

lemma adj_cs_flip (x : Fin k → Bool) : (hypercube (k + 1)).Adj (cs false x) (cs true x) := by
  change #{i | _} = 1
  rw [card_filter, Fin.sum_univ_succ]
  simp [cs]

lemma cs_false_ne_true (x y : Fin k → Bool) : cs false x ≠ cs true y := by
  intro h; have := congrFun h 0; simp [cs] at this

lemma cs_mem_half (b : Bool) (x : Fin k → Bool) : cs b x ∈ half b := by
  rw [mem_half]; rfl

lemma cs_not_mem_half (b : Bool) (x : Fin k → Bool) : cs b x ∉ half (!b) := by
  rw [mem_half]; cases b <;> simp [cs]

/-- The vertices of `univ \ S` in a half, seen in `Q_k`. -/
lemma image_tail_compl (b : Bool) {S : Finset (Fin (k + 1) → Bool)} {T : Finset (Fin k → Bool)}
    (h : S ∩ half b = T.image (cs b)) : ((univ \ S) ∩ half b).image Fin.tail = univ \ T := by
  ext x
  simp only [mem_image, mem_inter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨hvS, hvb⟩, rfl⟩ hxT
    apply hvS
    have : cs b (Fin.tail v) ∈ S ∩ half b := by rw [h]; exact mem_image_of_mem _ hxT
    rw [cs_tail hvb] at this
    exact (mem_inter.mp this).1
  · intro hxT
    refine ⟨cs b x, ⟨?_, cs_mem_half b x⟩, tail_cs b x⟩
    intro hS
    have : cs b x ∈ S ∩ half b := mem_inter.mpr ⟨hS, cs_mem_half b x⟩
    rw [h] at this
    obtain ⟨y, hy, hyx⟩ := mem_image.mp this
    rw [cs_injective b hyx] at hy
    exact hxT hy

lemma card_image_tail (b : Bool) (S : Finset (Fin (k + 1) → Bool)) :
    #((S ∩ half b).image Fin.tail) = #(S ∩ half b) :=
  card_image_of_injOn ((tail_injOn b).mono (by exact_mod_cast inter_subset_right))

lemma verts_compl {M : Finset (Finset (Fin k → Bool))} :
    verts M = univ \ (univ \ verts M) := (Finset.sdiff_sdiff_eq_self (subset_univ _)).symm

end aux

lemma balanced_compl_T {T : Finset (Fin 3 → Bool)} (hT : T = ∅ ∨ ∃ b, T = {b, cmp b}) :
    Balanced (univ \ T) := by
  rcases hT with rfl | ⟨b, rfl⟩
  · rw [sdiff_empty]; exact balanced_univ (by norm_num)
  · exact balanced_compl (by norm_num) (balanced_pair_cmp b)

lemma even_card_compl_T {T : Finset (Fin 3 → Bool)} (hT : T = ∅ ∨ ∃ b, T = {b, cmp b}) :
    Even #(univ \ T) := by
  rcases hT with rfl | ⟨b, rfl⟩
  · decide
  · rw [card_univ_sdiff]
    have : #({b, cmp b} : Finset (Fin 3 → Bool)) = 2 := by
      apply card_pair; intro h; have := congrFun h 0; simp [cmp] at this
    rw [this]; decide

lemma compl_pair_eq (a : Fin 3 → Bool) :
    univ \ ({a, cmp a} : Finset (Fin 3 → Bool)) = (univ.erase a).erase (cmp a) := by
  ext v; simp [and_comm]

/-- Gluing along the first coordinate when the free vertices are a diametrical pair of the first
half and either nothing or a diametrical pair of the second half (cases B and C of Lemma 4.3). -/
theorem q4_glue (M : Finset (Finset (Fin 4 → Bool))) (hM : IsMatching M) (a : Fin 3 → Bool)
    (T : Finset (Fin 3 → Bool)) (hT : T = ∅ ∨ ∃ b, T = {b, cmp b}) (haT : a ∉ T)
    (hS : univ \ verts M = {cs false a, cs false (cmp a)} ∪ T.image (cs true)) :
    Ext (hypercube 4) univ M := by
  classical
  set S := univ \ verts M with hSdef
  have hSA : S ∩ half false = ({a, cmp a} : Finset _).image (cs false) := by
    rw [hS, union_inter_distrib_right]
    have h1 : ({cs false a, cs false (cmp a)} : Finset (Fin 4 → Bool)) ∩ half false =
        {cs false a, cs false (cmp a)} :=
      inter_eq_left.mpr (by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact cs_mem_half _ _)
    have h2 : T.image (cs true) ∩ half false = ∅ := by
      ext v; simp only [mem_inter, mem_image, notMem_empty, iff_false, not_and]
      rintro ⟨x, _, rfl⟩; exact cs_not_mem_half true x
    rw [h1, h2, union_empty, image_insert, image_singleton]
  have hSB : S ∩ half true = T.image (cs true) := by
    rw [hS, union_inter_distrib_right]
    have h1 : ({cs false a, cs false (cmp a)} : Finset (Fin 4 → Bool)) ∩ half true = ∅ := by
      ext v; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> exact cs_not_mem_half false _
    have h2 : T.image (cs true) ∩ half true = T.image (cs true) :=
      inter_eq_left.mpr (by intro v hv; obtain ⟨x, _, rfl⟩ := mem_image.mp hv; exact cs_mem_half _ _)
    rw [h1, h2, empty_union]
  have hvA : (verts M ∩ half false).image Fin.tail = (univ.erase a).erase (cmp a) := by
    rw [verts_compl, ← hSdef, image_tail_compl false hSA, compl_pair_eq]
  have hvB : (verts M ∩ half true).image Fin.tail = univ \ T := by
    rw [verts_compl, ← hSdef, image_tail_compl true hSB]
  have hbalA : Balanced ((univ.erase a).erase (cmp a)) := by
    rw [← compl_pair_eq]; exact balanced_compl (by norm_num) (balanced_pair_cmp a)
  by_cases hc : ∃ e ∈ M, ¬ e ⊆ half false ∧ ¬ e ⊆ half true
  · apply ext_split hM hc
    · rw [← card_image_tail, hvB]; exact even_card_compl_T hT
    · intro M' hM' hv; rw [hvA] at hv
      exact q3_ext M' hM' (by rw [hv]; exact hbalA)
    · intro M' hM' hv; rw [hvB] at hv
      exact q3_ext M' hM' (by rw [hv]; exact balanced_compl_T hT)
  · push Not at hc
    set A := half (k := 3) false with hAdef
    set B := half (k := 3) true with hBdef
    set M0 := M.filter (· ⊆ A) with hM0
    set M1 := M.filter (· ⊆ B) with hM1
    have hMeq : M0 ∪ M1 = M := by
      ext e; simp only [hM0, hM1, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he
        by_cases h1 : e ⊆ A
        · exact Or.inl ⟨he, h1⟩
        · exact Or.inr ⟨he, hc e he h1⟩
    have hM0m : IsMatching M0 := hM.subset (filter_subset _ _)
    have hM1m : IsMatching M1 := hM.subset (filter_subset _ _)
    have hv0 : verts M0 ⊆ A := by
      intro x hx; obtain ⟨e, he, hxe⟩ := mem_verts.mp hx; exact (mem_filter.mp he).2 hxe
    have hv1 : verts M1 ⊆ B := by
      intro x hx; obtain ⟨e, he, hxe⟩ := mem_verts.mp hx; exact (mem_filter.mp he).2 hxe
    have hvM : verts M = verts M0 ∪ verts M1 := by rw [← hMeq, verts_union]
    have hvM1 : verts M ∩ B = verts M1 := by
      rw [hvM, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (half_disjoint.mono_left hv0), empty_union,
        inter_eq_left.mpr hv1]
    have hvM0 : verts M ∩ A = verts M0 := by
      rw [hvM, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (half_disjoint.symm.mono_left hv1), union_empty,
        inter_eq_left.mpr hv0]
    -- the second half
    set M1' := M1.image (image Fin.tail) with hM1'
    have hM1'm : IsMatching M1' := hM1m.map_injOn ((tail_injOn true).mono (by exact_mod_cast hv1))
    have hM1'v : verts M1' = univ \ T := by rw [hM1', verts_map, ← hvM1, hvB]
    obtain ⟨F1, hF1⟩ := q3_ext M1' hM1'm (by rw [hM1'v]; exact balanced_compl_T hT)
    have haM1' : a ∈ verts M1' := by rw [hM1'v]; exact mem_sdiff.mpr ⟨mem_univ a, haT⟩
    obtain ⟨f, hfF, haf, hfM⟩ : ∃ f ∈ F1, a ∈ f ∧ f ∉ M1' := by
      by_contra hno
      push Not at hno
      have hsub : F1.filter (a ∈ ·) ⊆ M1'.filter (a ∈ ·) := by
        intro f hf
        obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨hno f hf1 hf2, hf2⟩
      have h1 := card_le_card hsub
      have h2 := hF1.two a (mem_univ a)
      have h3 := deg_matching hM1'm a
      rw [ite_eq_left haM1'] at h3
      unfold deg at h2 h3
      omega
    obtain ⟨z, hza, rfl⟩ : ∃ z, z ≠ a ∧ f = {a, z} := by
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (hF1.two_sets f hfF)
      rcases mem_insert.mp haf with rfl | h
      · exact ⟨y, hxy.symm, rfl⟩
      · rw [mem_singleton] at h; subst h; exact ⟨x, hxy, pair_comm _ _⟩
    have haz : (hypercube 3).Adj a z :=
      hF1.short _ hfF hfM a (mem_insert_self _ _) z (by simp) hza.symm
    -- the first half
    set M0' := M0.image (image Fin.tail) with hM0'
    have hM0'm : IsMatching M0' :=
      hM0m.map_injOn ((tail_injOn false).mono (by exact_mod_cast hv0))
    have hM0'v : verts M0' = (univ.erase a).erase (cmp a) := by
      rw [hM0', verts_map, ← hvM0, hvA]
    have hE0 := q3_diam a M0' hM0'm hM0'v z haz
    -- splice along `N`
    set N : Finset (Finset (Fin 4 → Bool)) :=
      {{cs false a, cs true a}, {cs false z, cs true z}} with hNdef
    have hzne : cs false z ≠ cs false a := fun h => hza (cs_injective false h)
    have hzne' : cs true z ≠ cs true a := fun h => hza (cs_injective true h)
    have hNm : IsMatching N := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [hNdef, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> exact card_pair (cs_false_ne_true _ _)
      · intro e he f hf hef
        simp only [hNdef, mem_insert, mem_singleton] at he hf
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact absurd rfl hef
        · simp [hzne, hzne', cs_false_ne_true, (cs_false_ne_true _ _).symm]
        · simp [Ne.symm hzne, Ne.symm hzne', cs_false_ne_true, (cs_false_ne_true _ _).symm]
        · exact absurd rfl hef
    have hcard1 : ∀ x : Fin 3 → Bool, ∀ b : Bool,
        #(({cs false x, cs true x} : Finset (Fin 4 → Bool)) ∩ half b) = 1 := by
      intro x b
      rw [card_eq_one]
      refine ⟨cs b x, ?_⟩
      ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hv⟩
        · rw [mem_half] at hv; subst hv; rfl
        · rw [mem_half] at hv; subst hv; rfl
      · rintro rfl
        refine ⟨?_, cs_mem_half b x⟩
        cases b <;> simp
    have hNA : ∀ e ∈ N, #(e ∩ A) = 1 := by
      intro e he; simp only [hNdef, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> exact hcard1 _ false
    have hNB : ∀ e ∈ N, #(e ∩ B) = 1 := by
      intro e he; simp only [hNdef, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> exact hcard1 _ true
    have hvN : verts N = {cs false a, cs true a, cs false z, cs true z} := by
      rw [hNdef, verts_insert, show verts ({{cs false z, cs true z}} : Finset (Finset (Fin 4 → Bool)))
        = {cs false z, cs true z} from by simp [verts], insert_union, singleton_union]
    have hvNA : verts N ∩ A = {cs false a, cs false z} := by
      rw [hvN]; ext v
      simp only [mem_inter, mem_insert, mem_singleton, hAdef]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
        · exact Or.inl rfl
        · exact absurd hv (cs_not_mem_half true a)
        · exact Or.inr rfl
        · exact absurd hv (cs_not_mem_half true z)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, cs_mem_half _ _⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), cs_mem_half _ _⟩
    have hvNB : verts N ∩ B = {cs true a, cs true z} := by
      rw [hvN]; ext v
      simp only [mem_inter, mem_insert, mem_singleton, hBdef]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
        · exact absurd hv (cs_not_mem_half false a)
        · exact Or.inl rfl
        · exact absurd hv (cs_not_mem_half false z)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), cs_mem_half _ _⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), cs_mem_half _ _⟩
    have hfree_a : cs false a ∉ verts M := by
      have : cs false a ∈ S := by rw [hS]; simp
      exact (mem_sdiff.mp this).2
    have hRAU : ∀ e ∈ M0, ¬ e ⊆ verts N := by
      intro e he hsub
      have heA : e ⊆ A := (mem_filter.mp he).2
      have hsub' : e ⊆ {cs false a, cs false z} := by rw [← hvNA]; exact subset_inter hsub heA
      have heq : e = {cs false a, cs false z} :=
        eq_of_subset_of_card_le hsub' (by rw [hM0m.1 e he, card_pair hzne.symm])
      apply hfree_a
      exact mem_verts.mpr ⟨e, (mem_filter.mp he).1, by rw [heq]; exact mem_insert_self _ _⟩
    have hRBT : ∀ e ∈ M1, ¬ e ⊆ verts N := by
      intro e he hsub
      have heB : e ⊆ B := (mem_filter.mp he).2
      have hsub' : e ⊆ {cs true a, cs true z} := by rw [← hvNB]; exact subset_inter hsub heB
      have heq : e = {cs true a, cs true z} :=
        eq_of_subset_of_card_le hsub' (by rw [hM1m.1 e he, card_pair hzne'.symm])
      apply hfM
      have : e.image Fin.tail ∈ M1' := mem_image_of_mem _ he
      rwa [heq, image_insert, image_singleton, tail_cs, tail_cs] at this
    have hP'm : IsMatching ({{cs true a, cs true z}} : Finset (Finset (Fin 4 → Bool))) :=
      ⟨fun e he => by rw [mem_singleton.mp he, card_pair hzne'.symm],
        fun e he f hf hef => absurd ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm) hef⟩
    have hP'v : verts ({{cs true a, cs true z}} : Finset (Finset (Fin 4 → Bool))) =
        verts N ∩ B := by rw [hvNB]; simp [verts]
    have hExtB : Ext (hypercube 4) B (M1 ∪ {{cs true a, cs true z}}) := by
      have hsubB : verts (M1 ∪ {{cs true a, cs true z}}) ⊆ B := by
        rw [verts_union]
        apply union_subset hv1
        intro v hv
        simp only [verts, singleton_biUnion, id, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact cs_mem_half _ _
      apply ext_half hsubB
      rw [image_union, image_singleton, image_insert, image_singleton, tail_cs, tail_cs, ← hM1']
      refine ⟨F1, hF1.two_sets, hF1.sub_W, union_subset hF1.sub (singleton_subset_iff.mpr hfF),
        ?_, hF1.two, hF1.conn⟩
      intro e he heR
      exact hF1.short e he (fun h => heR (mem_union_left _ h))
    have hExtA : ∀ P'' : Finset (Finset (Fin 4 → Bool)), IsMatching P'' →
        verts P'' = verts N ∩ A → Ext (hypercube 4) A (M0 ∪ P'') := by
      intro P'' hP''m hP''v
      rw [hvNA] at hP''v
      rw [hP''m.eq_of_verts_pair hzne.symm hP''v]
      have hsubA : verts (M0 ∪ {{cs false a, cs false z}}) ⊆ A := by
        rw [verts_union]
        apply union_subset hv0
        intro v hv
        simp only [verts, singleton_biUnion, id, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact cs_mem_half _ _
      apply ext_half hsubA
      rw [image_union, image_singleton, image_insert, image_singleton, tail_cs, tail_cs, ← hM0',
        union_comm, ← insert_eq]
      exact hE0
    have hNne : N.Nonempty := ⟨_, mem_insert_self _ _⟩
    have hsp := splice half_disjoint hNm hNA hNB hNne hRAU hRBT hP'm hP'v hExtB hExtA
    rw [half_union, hMeq] at hsp
    apply hsp.drop subset_union_left
    intro e he heM x hx y hy hxy
    have heN : e ∈ N := by
      rcases mem_union.mp he with h | h
      · exact absurd h heM
      · exact h
    simp only [hNdef, mem_insert, mem_singleton] at heN
    rcases heN with rfl | rfl <;>
    · simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact adj_cs_flip _
      · exact (adj_cs_flip _).symm
      · exact absurd rfl hxy

/-- The coordinate where `p` and `q` agree, if it is among the first three, else the last one. -/
def agree (p q : Fin 4 → Bool) : Fin 4 :=
  if p 0 = q 0 then 0 else if p 1 = q 1 then 1 else if p 2 = q 2 then 2 else 3

/-- The vertex `000` of `Q₃`. -/
def z3 : Fin 3 → Bool := fun _ => false

/-- The vertex of the second half in case C. -/
def bq (p1 p2 q1 : Fin 4 → Bool) : Fin 3 → Bool :=
  Fin.tail ((tr p1 p2) ∘ Equiv.swap 0 (agree p1 q1))

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma q4_factD : ∀ a b c : Fin 4 → Bool, sgn a = 1 → sgn b = 1 → sgn c = 1 → a ≠ b → a ≠ c →
    b ≠ c → #(univ.filter (fun o => ¬ sgn o = 1 ∧ ¬ (hypercube 4).Adj a o ∧
      ¬ (hypercube 4).Adj b o ∧ ¬ (hypercube 4).Adj c o)) ≤ 2 := by decide

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma q4_factB : ∀ p q : Fin 4 → Bool, sgn p = 1 → ¬ sgn q = 1 → ¬ (hypercube 4).Adj p q →
    (({p, q} : Finset _).image (tr p)).image (fun v => v ∘ Equiv.swap 0 (agree p q)) =
      {cs false z3, cs false (cmp z3)} := by decide

/-- The statement checked in case C. -/
def PC (p1 p2 q1 q2 : Fin 4 → Bool) : Prop :=
  sgn p1 = 1 → sgn p2 = 1 → p1 ≠ p2 →
    ¬ sgn q1 = 1 → ¬ sgn q2 = 1 → q1 ≠ q2 → ¬ (hypercube 4).Adj p1 q1 →
    ¬ (hypercube 4).Adj p1 q2 → ¬ (hypercube 4).Adj p2 q1 → ¬ (hypercube 4).Adj p2 q2 →
    (({p1, p2, q1, q2} : Finset _).image (tr p1)).image
        (fun v => v ∘ Equiv.swap 0 (agree p1 q1)) =
      {cs false z3, cs false (cmp z3)} ∪
        ({bq p1 p2 q1, cmp (bq p1 p2 q1)} : Finset _).image (cs true) ∧
      z3 ∉ ({bq p1 p2 q1, cmp (bq p1 p2 q1)} : Finset _)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 800000 in
instance (p1 p2 q1 q2 : Fin 4 → Bool) : Decidable (PC p1 p2 q1 q2) := by
  unfold PC; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4_factC : ∀ p1 p2 q1 q2 : Fin 4 → Bool, PC p1 p2 q1 q2 := by decide +kernel

lemma image_compl_of_injective {k : ℕ} {f : (Fin k → Bool) → (Fin k → Bool)}
    (hf : Function.Injective f) (X : Finset (Fin k → Bool)) :
    (univ \ X).image f = univ \ X.image f := by
  rw [image_sdiff_of_injOn (hf.injOn) (subset_univ X),
    image_univ_of_surjective (Finite.surjective_of_injective hf)]

/-- Translating and permuting coordinates. -/
lemma ext_of_transform {k : ℕ} (c : Fin k → Bool) (σ : Equiv.Perm (Fin k))
    {M : Finset (Finset (Fin k → Bool))} (hM : IsMatching M)
    (h : ∀ M' : Finset (Finset (Fin k → Bool)), IsMatching M' →
      univ \ verts M' = ((univ \ verts M).image (tr c)).image (fun v => v ∘ σ) →
      Ext (hypercube k) univ M') : Ext (hypercube k) univ M := by
  apply ext_of_tr c
  apply ext_of_perm σ
  apply h _ ((hM.map (tr_injective c)).map (perm_injective σ))
  rw [verts_map, verts_map, image_compl_of_injective (tr_injective c),
    image_compl_of_injective (perm_injective σ)]

/-- Lemma 4.3 of Dvořák and Fink. -/
theorem q4_ext : ∀ M : Finset (Finset (Fin 4 → Bool)), IsMatching M → Balanced (verts M) →
    Ext (hypercube 4) univ M := by
  suffices h : ∀ m, ∀ M : Finset (Finset (Fin 4 → Bool)), #(univ \ verts M) = m → IsMatching M →
      Balanced (verts M) → Ext (hypercube 4) univ M from fun M hM hb => h _ M rfl hM hb
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro M hm hM hb
  by_cases hadj : ∃ x ∈ univ \ verts M, ∃ y ∈ univ \ verts M, (hypercube 4).Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hadj
    have hx' : x ∉ verts M := (mem_sdiff.mp hx).2
    have hy' : y ∉ verts M := (mem_sdiff.mp hy).2
    have hne : x ≠ y := (hypercube 4).ne_of_adj hxy
    have hM' := hM.insert_free hx' hy' hne
    have hnot : ({x, y} : Finset _) ∉ M := fun h => hx' (mem_verts.mpr ⟨_, h, mem_insert_self _ _⟩)
    apply ext_of_insert_short hxy
    refine ih _ ?_ _ rfl hM' ?_
    · rw [← hm, card_univ_sdiff, card_univ_sdiff, card_verts hM', card_verts hM,
        card_insert_of_notMem hnot]
      have h2 := card_verts hM
      have : #(verts M) < Fintype.card (Fin 4 → Bool) := card_lt_univ_of_notMem hx'
      omega
    · rw [verts_insert]
      have := balanced_insert_adj hb hx' hy' hxy
      convert this using 2
      ext z; simp
  · push Not at hadj
    set S := univ \ verts M with hSdef
    have hSb : Balanced S := balanced_compl (by norm_num) hb
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · apply fink 4 (by norm_num) M hM
      rw [hSdef, sdiff_eq_empty_iff_subset] at hS0
      exact eq_univ_of_forall (fun v => hS0 (mem_univ v))
    have hc := balanced_iff_card.mp hSb
    set P := S.filter (sgn · = 1) with hP
    set Q := S.filter (fun v => ¬ sgn v = 1) with hQ
    have hPQ : #P + #Q = #S := card_filter_add_card_filter_not _
    have hSPQ : S = P ∪ Q := (filter_union_filter_not_eq (p := (sgn · = 1)) S).symm
    have hSpos : 0 < #S := card_pos.mpr hSne
    have hP3 : #P ≤ 2 := by
      by_contra h3
      obtain ⟨a, ha, b, hb', c, hc', hab, hac, hbc⟩ := two_lt_card.mp (by omega : 2 < #P)
      have hsub : Q ⊆ univ.filter (fun o => ¬ sgn o = 1 ∧ ¬ (hypercube 4).Adj a o ∧
          ¬ (hypercube 4).Adj b o ∧ ¬ (hypercube 4).Adj c o) := by
        intro o ho
        obtain ⟨hoS, hos⟩ := mem_filter.mp ho
        exact mem_filter.mpr ⟨mem_univ o, hos, hadj a (mem_filter.mp ha).1 o hoS,
          hadj b (mem_filter.mp hb').1 o hoS, hadj c (mem_filter.mp hc').1 o hoS⟩
      have := (card_le_card hsub).trans (q4_factD a b c (mem_filter.mp ha).2 (mem_filter.mp hb').2
        (mem_filter.mp hc').2 hab hac hbc)
      omega
    have hS' : S = univ \ verts M := rfl
    by_cases hP1 : #P = 1
    · obtain ⟨p, hp⟩ := card_eq_one.mp hP1
      obtain ⟨q, hq⟩ := card_eq_one.mp (show #Q = 1 by omega)
      have hpP : p ∈ P := by rw [hp]; exact mem_singleton_self p
      have hqQ : q ∈ Q := by rw [hq]; exact mem_singleton_self q
      have hSpq : S = {p, q} := by rw [hSPQ, hp, hq]; rfl
      apply ext_of_transform p (Equiv.swap 0 (agree p q)) hM
      intro M' hM' hv'
      rw [← hS', hSpq, q4_factB p q (mem_filter.mp hpP).2 (mem_filter.mp hqQ).2
        (hadj p (mem_filter.mp hpP).1 q (mem_filter.mp hqQ).1)] at hv'
      exact q4_glue M' hM' z3 ∅ (Or.inl rfl) (notMem_empty _) (by rw [hv', image_empty, union_empty])
    · have hP2 : #P = 2 := by
        rcases Nat.lt_or_ge #P 1 with h | h
        · omega
        · omega
      obtain ⟨p1, p2, hp12, hp⟩ := card_eq_two.mp hP2
      obtain ⟨q1, q2, hq12, hq⟩ := card_eq_two.mp (show #Q = 2 by omega)
      have hp1 : p1 ∈ P := by rw [hp]; simp
      have hp2 : p2 ∈ P := by rw [hp]; simp
      have hq1 : q1 ∈ Q := by rw [hq]; simp
      have hq2 : q2 ∈ Q := by rw [hq]; simp
      have hSpq : S = {p1, p2, q1, q2} := by
        rw [hSPQ, hp, hq, insert_union, singleton_union]
      have hfc := q4_factC p1 p2 q1 q2 (mem_filter.mp hp1).2 (mem_filter.mp hp2).2 hp12
        (mem_filter.mp hq1).2 (mem_filter.mp hq2).2 hq12
        (hadj p1 (mem_filter.mp hp1).1 q1 (mem_filter.mp hq1).1)
        (hadj p1 (mem_filter.mp hp1).1 q2 (mem_filter.mp hq2).1)
        (hadj p2 (mem_filter.mp hp2).1 q1 (mem_filter.mp hq1).1)
        (hadj p2 (mem_filter.mp hp2).1 q2 (mem_filter.mp hq2).1)
      apply ext_of_transform p1 (Equiv.swap 0 (agree p1 q1)) hM
      intro M' hM' hv'
      rw [← hS', hSpq, hfc.1] at hv'
      exact q4_glue M' hM' z3 _ (Or.inr ⟨_, rfl⟩) hfc.2 hv'

end LeanAportes.QuadraticMatchings
