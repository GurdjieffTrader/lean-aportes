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

public import LeanAportes.GallaiTwoDegenerate.Triangles

@[expose] public section

/-! # Lemma 1 of Anto and Basavaraju: a path and triangles touching it give `j + 1` paths -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

macro "perm_count" : tactic => `(tactic| (
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse,
    List.append_assoc, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_append,
    List.reverse_nil]
  omega))

lemma exists_last_split (p : V → Prop) [DecidablePred p] : ∀ (l : List V), (∃ t ∈ l, p t) →
    ∃ L₁ x L₂, l = L₁ ++ x :: L₂ ∧ p x ∧ ∀ t ∈ L₂, ¬ p t
  | [], h => by simp at h
  | a :: l, h => by
    by_cases h' : ∃ t ∈ l, p t
    · obtain ⟨L₁, x, L₂, rfl, hx, hL₂⟩ := exists_last_split p l h'
      exact ⟨a :: L₁, x, L₂, rfl, hx, hL₂⟩
    · push Not at h'
      obtain ⟨t, ht, hpt⟩ := h
      have : p a := by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hpt
        · exact absurd hpt (h' t ht)
      exact ⟨[], a, l, rfl, this, h'⟩

/-- One step of Lemma 1: the path `P` and the triangle `x y z` are split into two paths `q` and
`r`, and `q` passes through all the vertices of `L₁`. -/
def StepOK (P L₁ : List V) (x y z : V) : Prop :=
  ∃ q r : List V, IsP q ∧ IsP r ∧
    (pedges q ++ pedges r).Perm (pedges P ++ [s(x, y), s(y, z), s(x, z)]) ∧ ∀ t ∈ L₁, t ∈ q

lemma step_A (L₁ L₂ : List V) (x y z : V) (hP : (L₁ ++ x :: L₂).Nodup) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) (hy1 : y ∉ L₁) (hz1 : z ∉ L₁) (hy2 : y ∉ L₂) (hz2 : z ∉ L₂) :
    StepOK (L₁ ++ x :: L₂) L₁ x y z := by
  have hyP : y ∉ L₁ ++ x :: L₂ := by simp [hy1, hy2, Ne.symm hxy]
  have hzP : z ∉ L₁ ++ x :: L₂ := by simp [hz1, hz2, Ne.symm hxz]
  refine ⟨L₁ ++ [x, y, z], z :: x :: L₂, ⟨?_, by simp⟩, ⟨?_, by simp⟩, ?_, fun t ht => by simp [ht]⟩
  · have hn : (y :: z :: (L₁ ++ x :: L₂)).Nodup :=
      List.nodup_cons.mpr ⟨by simp only [List.mem_cons, not_or]; exact ⟨hyz, hyP⟩,
        List.nodup_cons.mpr ⟨hzP, hP⟩⟩
    exact List.Nodup.of_append_left (l₂ := L₂)
      ((show (L₁ ++ [x, y, z] ++ L₂).Perm _ by perm_count).nodup_iff.mpr hn)
  · exact List.Nodup.of_append_left (l₂ := L₁)
      ((show (z :: x :: L₂ ++ L₁).Perm (z :: (L₁ ++ x :: L₂)) by perm_count).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hzP, hP⟩))
  · have e1 : pedges (L₁ ++ [x, y, z]) = pedges (L₁ ++ [x]) ++ [s(x, y), s(y, z)] := by
      rw [pedges_join L₁ [y, z] x]; simp
    have e2 : pedges (z :: x :: L₂) = s(x, z) :: pedges (x :: L₂) := by
      rw [pedges_cons_cons, Sym2.eq_swap]
    rw [e1, e2, pedges_join L₁ L₂ x]
    perm_count

lemma step_B (M₁ M L₂ : List V) (x y z c : V) (hP : (M₁ ++ y :: c :: M ++ x :: L₂).Nodup)
    (hzP : z ∉ M₁ ++ y :: c :: M ++ x :: L₂) :
    StepOK (M₁ ++ y :: c :: M ++ x :: L₂) (M₁ ++ y :: c :: M) x y z := by
  refine ⟨M₁ ++ y :: z :: x :: (c :: M).reverse, c :: y :: x :: L₂, ⟨?_, by simp; omega⟩,
    ⟨?_, by simp⟩,
    ?_, fun t ht => ?_⟩
  · exact List.Nodup.of_append_left (l₂ := L₂)
      ((show (M₁ ++ y :: z :: x :: (c :: M).reverse ++ L₂).Perm
        (z :: (M₁ ++ y :: c :: M ++ x :: L₂)) by perm_count).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hzP, hP⟩))
  · exact List.Nodup.of_append_left (l₂ := M₁ ++ M)
      ((show (c :: y :: x :: L₂ ++ (M₁ ++ M)).Perm (M₁ ++ y :: c :: M ++ x :: L₂) by
        perm_count).nodup_iff.mpr hP)
  · have eP : pedges (M₁ ++ y :: c :: M ++ x :: L₂) =
        pedges (M₁ ++ [y]) ++ s(y, c) :: (pedges (c :: M ++ [x]) ++ pedges (x :: L₂)) := by
      rw [show M₁ ++ y :: c :: M ++ x :: L₂ = M₁ ++ y :: ((c :: M) ++ x :: L₂) by simp,
        pedges_join M₁ _ y, List.cons_append, pedges_cons_cons, ← @List.cons_append _ c M,
        pedges_join (c :: M) L₂ x]
    have eq : pedges (M₁ ++ y :: z :: x :: (c :: M).reverse) =
        pedges (M₁ ++ [y]) ++ s(y, z) :: s(x, z) :: (pedges (c :: M ++ [x])).reverse := by
      rw [pedges_join M₁ _ y, pedges_cons_cons, pedges_cons_cons, Sym2.eq_swap (a := z),
        ← pedges_reverse]
      simp
    have er : pedges (c :: y :: x :: L₂) = s(y, c) :: s(x, y) :: pedges (x :: L₂) := by
      rw [pedges_cons_cons, pedges_cons_cons, Sym2.eq_swap (a := c) (b := y),
        Sym2.eq_swap (a := y) (b := x)]
    rw [eP, eq, er]
    perm_count
  · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at ht ⊢
    tauto

lemma step_D (M₁ M M₃ L₂ : List V) (x y z c : V)
    (hP : (M₁ ++ y :: (c :: M ++ z :: M₃) ++ x :: L₂).Nodup) :
    StepOK (M₁ ++ y :: (c :: M ++ z :: M₃) ++ x :: L₂) (M₁ ++ y :: (c :: M ++ z :: M₃)) x y z := by
  refine ⟨M₁ ++ y :: x :: (M₃.reverse ++ z :: (c :: M).reverse), c :: y :: z :: x :: L₂,
    ⟨?_, by simp; omega⟩, ⟨?_, by simp⟩, ?_, fun t ht => ?_⟩
  · exact List.Nodup.of_append_left (l₂ := L₂)
      ((show (M₁ ++ y :: x :: (M₃.reverse ++ z :: (c :: M).reverse) ++ L₂).Perm
        (M₁ ++ y :: (c :: M ++ z :: M₃) ++ x :: L₂) by perm_count).nodup_iff.mpr hP)
  · exact List.Nodup.of_append_left (l₂ := M₁ ++ M ++ M₃)
      ((show (c :: y :: z :: x :: L₂ ++ (M₁ ++ M ++ M₃)).Perm
        (M₁ ++ y :: (c :: M ++ z :: M₃) ++ x :: L₂) by perm_count).nodup_iff.mpr hP)
  · have eP : pedges (M₁ ++ y :: (c :: M ++ z :: M₃) ++ x :: L₂) =
        pedges (M₁ ++ [y]) ++ s(y, c) :: (pedges (c :: M ++ [z]) ++
          (pedges (z :: M₃ ++ [x]) ++ pedges (x :: L₂))) := by
      rw [show M₁ ++ y :: (c :: M ++ z :: M₃) ++ x :: L₂ =
          M₁ ++ y :: ((c :: M) ++ z :: ((z :: M₃).tail ++ x :: L₂)) by simp,
        pedges_join M₁ _ y, List.cons_append, pedges_cons_cons, ← @List.cons_append _ c M,
        pedges_join (c :: M) _ z, List.tail_cons, ← @List.cons_append _ z M₃,
        pedges_join (z :: M₃) L₂ x]
    have eq : pedges (M₁ ++ y :: x :: (M₃.reverse ++ z :: (c :: M).reverse)) =
        pedges (M₁ ++ [y]) ++ s(x, y) :: ((pedges (z :: M₃ ++ [x])).reverse ++
          (pedges (c :: M ++ [z])).reverse) := by
      rw [pedges_join M₁ _ y, pedges_cons_cons, Sym2.eq_swap (a := y) (b := x),
        ← @List.cons_append _ x M₃.reverse,
        pedges_join (x :: M₃.reverse) _ z, ← pedges_reverse, ← pedges_reverse]
      simp
    have er : pedges (c :: y :: z :: x :: L₂) =
        s(y, c) :: s(y, z) :: s(x, z) :: pedges (x :: L₂) := by
      rw [pedges_cons_cons, pedges_cons_cons, pedges_cons_cons, Sym2.eq_swap (a := c) (b := y),
        Sym2.eq_swap (a := z) (b := x)]
    rw [eP, eq, er]
    perm_count
  · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at ht ⊢
    tauto

lemma StepOK.swap {P L₁ : List V} {x y z : V} (h : StepOK P L₁ x z y) : StepOK P L₁ x y z := by
  obtain ⟨q, r, hq, hr, hperm, hsub⟩ := h
  refine ⟨q, r, hq, hr, hperm.trans ?_, hsub⟩
  rw [Sym2.eq_swap (a := z) (b := y)]
  perm_count

lemma step (L₁ L₂ : List V) (x y z : V) (hP : (L₁ ++ x :: L₂).Nodup) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) (hy2 : y ∉ L₂) (hz2 : z ∉ L₂)
    (hT1 : s(x, y) ∉ pedges (L₁ ++ x :: L₂)) (hT2 : s(y, z) ∉ pedges (L₁ ++ x :: L₂))
    (hT3 : s(x, z) ∉ pedges (L₁ ++ x :: L₂)) : StepOK (L₁ ++ x :: L₂) L₁ x y z := by
  -- general case B: `u ∈ L₁` and the other vertex `v` outside `P`
  have caseB : ∀ u v : V, u ≠ v → x ≠ u → x ≠ v → u ∈ L₁ → v ∉ L₁ → v ∉ L₂ →
      s(x, u) ∉ pedges (L₁ ++ x :: L₂) → StepOK (L₁ ++ x :: L₂) L₁ x u v := by
    intro u v huv hxu hxv hu1 hv1 hv2 hT
    obtain ⟨M₁, N, rfl⟩ := List.append_of_mem hu1
    cases N with
    | nil =>
      exfalso; apply hT
      rw [show M₁ ++ [u] ++ x :: L₂ = M₁ ++ u :: x :: L₂ by simp, pedges_append_cons,
        Sym2.eq_swap]
      simp
    | cons c M =>
      have hvP : v ∉ M₁ ++ u :: c :: M ++ x :: L₂ := by
        have : v ∉ M₁ ++ u :: c :: M := hv1
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
      exact step_B M₁ M L₂ x u v c hP hvP
  -- general case D: `u` before `v`, both in `L₁`
  have caseD : ∀ u v : V, ∀ M₁ R : List V, L₁ = M₁ ++ u :: R → v ∈ R →
      s(u, v) ∉ pedges (L₁ ++ x :: L₂) → StepOK (L₁ ++ x :: L₂) L₁ x u v := by
    intro u v M₁ R hL hv hT
    obtain ⟨N, M₃, rfl⟩ := List.append_of_mem hv
    subst hL
    cases N with
    | nil =>
      exfalso; apply hT
      rw [show M₁ ++ u :: ([] ++ v :: M₃) ++ x :: L₂ = M₁ ++ u :: v :: (M₃ ++ x :: L₂) by simp,
        pedges_append_cons]
      simp
    | cons c M => exact step_D M₁ M M₃ L₂ x u v c hP
  by_cases hy1 : y ∈ L₁ <;> by_cases hz1 : z ∈ L₁
  · obtain ⟨M₁, R, hL⟩ := List.append_of_mem hy1
    have hz' : z ∈ M₁ ∨ z ∈ R := by
      rw [hL] at hz1; simp only [List.mem_append, List.mem_cons] at hz1
      rcases hz1 with h | h | h
      · exact Or.inl h
      · exact absurd h.symm hyz
      · exact Or.inr h
    rcases hz' with hz' | hz'
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hz'
      refine (caseD z y A (B ++ y :: R) (by rw [hL]; simp) (by simp) ?_).swap
      rwa [Sym2.eq_swap]
    · exact caseD y z M₁ R hL hz' hT2
  · exact caseB y z hyz hxy hxz hy1 hz1 hz2 hT1
  · exact (caseB z y (Ne.symm hyz) hxz hxy hz1 hy1 hy2 hT3).swap
  · exact step_A L₁ L₂ x y z hP hxy hyz hxz hy1 hz1 hy2 hz2

variable [Fintype V]

/-- **Lemma 1.** A path `P` and a union `T` of triangle components, with no edges in common with
`P` and each with a vertex in `P`, decompose into `j + 1` paths, where `3 j = |V(T)|`. -/
theorem lemma1 : ∀ (n : ℕ) (T : Finset (Sym2 V)) (P : List V), T.card = n → AllTri T → IsP P →
    (∀ e ∈ T, e ∉ pedges P) → (∀ a b c, IsTri T a b c → a ∈ P ∨ b ∈ P ∨ c ∈ P) →
    ∃ D, IsDec ((pedges P).toFinset ∪ T) D ∧ 3 * D.length = (vs T).card + 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T P hn hT hP hdisj hmeet
  rcases T.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · refine ⟨[P], by simpa using IsDec.single hP, ?_⟩
    simp [vs]
  · -- some vertex of `T` is in `P`
    have hex : ∃ t ∈ P, t ∈ vs T := by
      obtain ⟨a, b, c, habc, hea⟩ := hT e he
      have ha : a ∈ vs T :=
        mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_left _ _⟩
      have hb : b ∈ vs T :=
        mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
      have hc : c ∈ vs T :=
        mem_vs.mpr ⟨s(b, c), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
      rcases hmeet a b c habc with h | h | h
      exacts [⟨a, h, ha⟩, ⟨b, h, hb⟩, ⟨c, h, hc⟩]
    obtain ⟨L₁, x, L₂, rfl, hx, hL₂⟩ := exists_last_split (· ∈ vs T) P hex
    obtain ⟨y, z, hxyz⟩ := hT.exists_tri hx
    have hy : y ∈ vs T :=
      mem_vs.mpr ⟨s(x, y), hxyz.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
    have hz : z ∈ vs T :=
      mem_vs.mpr ⟨s(y, z), hxyz.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
    obtain ⟨q, r, hq, hr, hperm, hsub⟩ := step L₁ L₂ x y z hP.1 hxyz.1 hxyz.2.1 hxyz.2.2.1
      (fun h => hL₂ y h hy) (fun h => hL₂ z h hz)
      (hdisj _ (hxyz.2.2.2.1 (by simp [tri]))) (hdisj _ (hxyz.2.2.2.1 (by simp [tri])))
      (hdisj _ (hxyz.2.2.2.1 (by simp [tri])))
    obtain ⟨hT', htri', hvs', hcard', hne'⟩ := hT.erase hxyz
    have hmem : ∀ f, f ∈ pedges q ∨ f ∈ pedges r ↔ f ∈ pedges (L₁ ++ x :: L₂) ∨ f ∈ tri x y z := by
      intro f
      have := hperm.mem_iff (a := f)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
      rw [this, mem_tri]
    have hnd := hperm.nodup_iff.mpr (by
      rw [List.nodup_append]
      refine ⟨pedges_nodup hP.1, ?_, ?_⟩
      · have h1 := hxyz.1; have h2 := hxyz.2.1; have h3 := hxyz.2.2.1
        simp [Sym2.eq_iff, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
      · intro a ha b hb hab
        subst hab
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
        exact hdisj a (hxyz.2.2.2.1 (by rcases hb with rfl | rfl | rfl <;> simp [tri])) ha)
    rw [List.nodup_append] at hnd
    have hq' : ∀ f ∈ T \ tri x y z, f ∉ pedges q := by
      intro f hf hfq
      rcases (hmem f).mp (Or.inl hfq) with h | h
      · exact hdisj f (Finset.mem_sdiff.mp hf).1 h
      · exact (Finset.mem_sdiff.mp hf).2 h
    have hmeet' : ∀ a b c, IsTri (T \ tri x y z) a b c → a ∈ q ∨ b ∈ q ∨ c ∈ q := by
      intro a b c habc
      obtain ⟨habcT, -⟩ := htri' a b c habc
      have key : ∀ t, t ∈ vs (T \ tri x y z) → t ∈ L₁ ++ x :: L₂ → t ∈ q := by
        intro t ht htP
        obtain ⟨htx, -, -⟩ := hne' t ht
        have htT : t ∈ vs T := vs_mono Finset.sdiff_subset ht
        simp only [List.mem_append, List.mem_cons] at htP
        rcases htP with h | h | h
        · exact hsub t h
        · exact absurd h htx
        · exact absurd htT (hL₂ t h)
      have ha : a ∈ vs (T \ tri x y z) :=
        mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_left _ _⟩
      have hb : b ∈ vs (T \ tri x y z) :=
        mem_vs.mpr ⟨s(a, b), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
      have hc : c ∈ vs (T \ tri x y z) :=
        mem_vs.mpr ⟨s(b, c), habc.2.2.2.1 (by simp [tri]), Sym2.mem_mk_right _ _⟩
      rcases hmeet a b c habcT with h | h | h
      exacts [Or.inl (key a ha h), Or.inr (Or.inl (key b hb h)), Or.inr (Or.inr (key c hc h))]
    obtain ⟨D', hD', hlen'⟩ := ih _ (hn ▸ hcard') (T \ tri x y z) q rfl hT' hq hq' hmeet'
    have hdisjr : Disjoint (pedges r).toFinset ((pedges q).toFinset ∪ (T \ tri x y z)) := by
      rw [Finset.disjoint_left]
      intro f hfr hf
      rw [List.mem_toFinset] at hfr
      rcases Finset.mem_union.mp hf with hf | hf
      · exact hnd.2.2 f (List.mem_toFinset.mp hf) f hfr rfl
      · rcases (hmem f).mp (Or.inr hfr) with h | h
        · exact hdisj f (Finset.mem_sdiff.mp hf).1 h
        · exact (Finset.mem_sdiff.mp hf).2 h
    have hD := (IsDec.single hr).append hD' hdisjr
    have hset : (pedges r).toFinset ∪ ((pedges q).toFinset ∪ (T \ tri x y z)) =
        (pedges (L₁ ++ x :: L₂)).toFinset ∪ T := by
      ext f
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff]
      have h1 := hmem f
      have h2 : f ∈ tri x y z → f ∈ T := fun h => hxyz.2.2.2.1 h
      by_cases hft : f ∈ tri x y z <;> simp only [hft, or_true, true_iff, or_false] at h1 <;> tauto
    rw [hset] at hD
    refine ⟨_, hD, ?_⟩
    simp only [List.singleton_append, List.length_cons]
    omega

end LeanAportes.GallaiTwoDegenerate

end
