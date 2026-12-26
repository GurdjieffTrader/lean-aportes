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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoSixKFive

@[expose] public section

/-! # Lemma 2.6, Case 3, case B: rerouting the path through an edge of the K₅

If a stretch `z M z'` of the path has its interior outside `V(H̄)` and `zz'` is not the auxiliary edge, the path
takes the edge `zz'` and the K₅ takes the stretch: what remains is a K₅ with two subdivided edges (two paths) and
the path. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma two_le_dg {L : List (Sym2 V)} (hL : L.Nodup) {e₁ e₂ : Sym2 V} (h1 : e₁ ∈ L) (h2 : e₂ ∈ L) (hne : e₁ ≠ e₂)
    {z : V} (hz1 : z ∈ e₁) (hz2 : z ∈ e₂) : 2 ≤ dg L z := by
  have hs : [e₁, e₂].Subperm L := List.subperm_of_subset (by simp [hne]) (by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption)
  have := hs.countP_le (fun e => decide (z ∈ e))
  unfold dg; simpa [hz1, hz2] using this

lemma chord_not_mem {z z' m : V} {M : List V} (hn : (z :: m :: M ++ [z']).Nodup) :
    s(z, z') ∉ pedges (z :: m :: M ++ [z']) := by
  intro h
  have hpd := path_deg hn (by simp) z
  have h1 : s(z, m) ∈ pedges (z :: m :: M ++ [z']) := by
    rw [show z :: m :: M ++ [z'] = [] ++ z :: m :: (M ++ [z']) by simp]; exact mem_pedges_mid _ _ _ _
  have hmz : m ≠ z' := by
    intro h'; subst h'; simp at hn
  have hne : s(z, m) ≠ s(z, z') := by
    intro h'; rw [Sym2.eq_iff] at h'; rcases h' with ⟨-, h'⟩ | ⟨h', -⟩
    · exact hmz h'
    · subst h'; simp at hn
  have := two_le_dg (pedges_nodup hn) h1 h hne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have hl : (z :: m :: M ++ [z']).getLast? = some z' := by
    rw [show z :: m :: M ++ [z'] = (z :: m :: M) ++ [z'] by simp, List.getLast?_append]; simp
  have hzz : z ≠ z' := by intro h'; subst h'; simp at hn
  rw [hl] at hpd
  have e1 : (if some z' = some z then 1 else 0) = 0 := if_neg (by simpa using Ne.symm hzz)
  have e2 : (if (z :: m :: M ++ [z']).head? = some z then 1 else 0) = 1 := if_pos rfl
  have e3 : (if z ∈ z :: m :: M ++ [z'] then 2 else 0) = 2 := if_pos (by simp)
  rw [e1, e2, e3] at hpd; omega

lemma vs_sub1_sub [Fintype V] {C : Finset (Sym2 V)} {x y v : V} {S : Finset V} (hC : vs C ⊆ S) (hx : x ∈ S) (hy : y ∈ S)
    (hv : v ∈ S) : vs (sub1 C x y v) ⊆ S := by
  intro t ht
  rcases mem_vs_sub1 ht with h | rfl | rfl | rfl
  · exact hC h
  · exact hx
  · exact hv
  · exact hy

lemma vs_k5_sub [Fintype V] {a b c d e : V} : vs (k5 a b c d e) ⊆ ({a, b, c, d, e} : Finset V) := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := mem_vs.mp ht
  simp only [k5, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases Sym2.mem_iff.mp htf with rfl | rfl <;> simp

theorem reroute [Fintype V] {a b c d e w z z' : V} (h5 : D5 a b c d e) (hw : w ∉ [a, b, c, d, e])
    {A M B : List V} (hT : IsP (A ++ z :: M ++ z' :: B)) (hz : z ∈ [a, b, c, d, e]) (hz' : z' ∈ [a, b, c, d, e])
    (hzz : z ≠ z') (hM : ∀ m ∈ M, m ∉ [a, b, c, d, e]) (hwM : w ∉ M) (hne : s(z, z') ≠ s(a, b))
    (hdis : ∀ f ∈ pedges (A ++ z :: M ++ z' :: B), f ∉ sub1 (k5 a b c d e) a b w) :
    ∃ Qs : List (List V), Qs.length = 3 ∧ (∀ q ∈ Qs, IsP q) ∧
      (Qs.flatMap pedges).Perm (pedges (A ++ z :: M ++ z' :: B) ++
        (cyc [a, w, b, c, d, e] ++ cyc [a, c, e, b, d])) := by
  set H := sub1 (k5 a b c d e) a b w with hH
  obtain ⟨hNn, hNe⟩ := k5a_split h5 hw
  have hmemH : ∀ f, f ∈ H ↔ f ∈ cyc [a, w, b, c, d, e] ++ cyc [a, c, e, b, d] := fun f => by
    rw [hH, ← hNe, List.mem_toFinset]
  have hzzH : s(z, z') ∈ H := by
    rw [hH]; unfold sub1
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, k5_pairs hz hz' hzz⟩)
  have hTn := hT.1
  rcases M with _ | ⟨m, M'⟩
  · exact absurd hzzH (hdis _ (by simpa using mem_pedges_mid A z z' B))
  have hmX : m ∉ [a, b, c, d, e] := hM m (by simp)
  have hmw : w ≠ m := fun h => hwM (by simp [h])
  have hab : a ≠ b := h5.uv
  obtain ⟨Q₁, Q₂, hQ⟩ := k5_sub2 h5 (x := a) (y := b) (by simp) (by simp) hab hz hz' hzz (Ne.symm hne) hw hmX hmw
  -- pieces of the list
  have hTe : A ++ z :: (m :: M') ++ z' :: B = A ++ z :: ((m :: M') ++ z' :: B) := by simp
  have hmid : (z :: m :: M' ++ [z']).Nodup := by
    rw [hTe] at hTn
    have := (List.nodup_append.mp hTn).2.1
    exact nodup_of_count_le this fun x => by cnt
  have hnd1 : (m :: (M' ++ [z'])).Nodup := by simpa using (List.nodup_cons.mp hmid).2
  have hsubv : vs (sub1 (sub1 (k5 a b c d e) a b w) z z' m) ⊆ ({a, b, c, d, e, w, m} : Finset V) := by
    have h0 : ({a, b, c, d, e} : Finset V) ⊆ ({a, b, c, d, e, w, m} : Finset V) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h | h <;> simp [h]
    have hz1 : z ∈ ({a, b, c, d, e, w, m} : Finset V) := h0 (by simpa using hz)
    have hz2 : z' ∈ ({a, b, c, d, e, w, m} : Finset V) := h0 (by simpa using hz')
    exact vs_sub1_sub (vs_sub1_sub (vs_k5_sub.trans h0) (by simp) (by simp) (by simp)) hz1 hz2 (by simp)
  obtain ⟨D', hD', hlen⟩ := IsDec.subdivide_path (M' ++ [z']) m z' hQ hnd1 (by simp)
    (Finset.mem_union_right _ (by simp)) (fun v hv hvz hvG => by
      have h1 := hsubv hvG
      have hvM : v ∈ M' := by
        rcases List.mem_append.mp hv with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) hvz
      have hvX := hM v (List.mem_cons_of_mem _ hvM)
      have hvw : v ≠ w := fun h => hwM (h ▸ List.mem_cons_of_mem _ hvM)
      have hvm : v ≠ m := fun h => by
        rw [h] at hvM; exact (List.nodup_cons.mp hnd1).1 (List.mem_append_left _ hvM)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hvX
      rcases h1 with h | h | h | h | h | h | h
      · exact hvX.1 h
      · exact hvX.2.1 h
      · exact hvX.2.2.1 h
      · exact hvX.2.2.2.1 h
      · exact hvX.2.2.2.2 h
      · exact hvw h
      · exact hvm h)
  have eT : pedges (A ++ z :: (m :: M') ++ z' :: B) = (pedges (A ++ [z])) ++ (s(z, m) :: (pedges (m :: (M' ++ [z'])))) ++ (pedges (z' :: B)) := by
    rw [hTe, pedges_join, show m :: M' ++ z' :: B = (m :: M') ++ z' :: B from rfl,
      show z :: ((m :: M') ++ z' :: B) = [z] ++ (m :: M') ++ z' :: B by simp,
      show [z] ++ (m :: M') ++ z' :: B = [z] ++ (m :: (M' ++ z' :: B)) by simp]
    have j1 : pedges (m :: (M' ++ z' :: B)) = pedges (m :: (M' ++ [z'])) ++ pedges (z' :: B) := by
      have := pedges_join (m :: M') B z'; simpa using this
    simp only [List.singleton_append, List.nil_append, pedges_cons_cons, j1, List.append_assoc, List.cons_append]
  have eT' : pedges (A ++ z :: z' :: B) = (pedges (A ++ [z])) ++ s(z, z') :: (pedges (z' :: B)) := pedges_append_cons _ _ _ _
  have hTnd : ((pedges (A ++ [z])) ++ (s(z, m) :: (pedges (m :: (M' ++ [z'])))) ++ (pedges (z' :: B))).Nodup := by rw [← eT]; exact pedges_nodup hTn
  have dAM : ∀ f ∈ (pedges (A ++ [z])), f ∉ s(z, m) :: (pedges (m :: (M' ++ [z']))) := fun f h1 h2 =>
    (List.nodup_append.mp (List.nodup_append.mp hTnd).1).2.2 f h1 f h2 rfl
  have dAB : ∀ f ∈ (pedges (A ++ [z])), f ∉ (pedges (z' :: B)) := fun f h1 h2 =>
    (List.nodup_append.mp hTnd).2.2 f (List.mem_append_left _ h1) f h2 rfl
  have dMB : ∀ f ∈ s(z, m) :: (pedges (m :: (M' ++ [z']))), f ∉ (pedges (z' :: B)) := fun f h1 h2 =>
    (List.nodup_append.mp hTnd).2.2 f (List.mem_append_right _ h1) f h2 rfl
  have hdisT : ∀ f, f ∈ (pedges (A ++ [z])) ∨ f ∈ s(z, m) :: (pedges (m :: (M' ++ [z']))) ∨ f ∈ (pedges (z' :: B)) →
      f ∉ H := fun f hf => hdis f (by
    rw [eT, List.mem_append, List.mem_append]
    rcases hf with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h)
  have hvsH : vs H ⊆ ({a, b, c, d, e, w} : Finset V) := by
    have h0 : ({a, b, c, d, e} : Finset V) ⊆ ({a, b, c, d, e, w} : Finset V) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h | h <;> simp [h]
    exact vs_sub1_sub (vs_k5_sub.trans h0) (by simp) (by simp) (by simp)
  have hmz'H : s(m, z') ∉ H := fun h => by
    have := hvsH (mem_vs.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmX
    rcases this with h | h | h | h | h | h
    · exact hmX.1 h
    · exact hmX.2.1 h
    · exact hmX.2.2.1 h
    · exact hmX.2.2.2.1 h
    · exact hmX.2.2.2.2 h
    · exact hmw h.symm
  have hzX : z ≠ m := fun h => hmX (h ▸ hz)
  have hz'm : z' ≠ m := fun h => hmX (h ▸ hz')
  have hzm_ne : s(z, m) ≠ s(m, z') := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hzX h
    · exact hzz h
  have hzz_zm : s(z, z') ≠ s(z, m) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hz'm h
    · exact hzX h
  have hzzPM : s(z, z') ∉ (pedges (m :: (M' ++ [z']))) := fun h => by
    have hzin := mem_of_mem_pedges h (Sym2.mem_mk_left _ _)
    exact (List.nodup_cons.mp hmid).1 (by simpa using hzin)
  have hE' : ∀ f, f ∈ D'.flatMap pedges ↔
      (f ≠ s(m, z') ∧ ((f ≠ s(z, z') ∧ f ∈ H) ∨ f = s(z, m) ∨ f = s(m, z'))) ∨ f ∈ (pedges (m :: (M' ++ [z']))) := fun f => by
    rw [hD'.2.2 f]; simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, hH]
  have hT'n : (A ++ z :: z' :: B).Nodup := by
    have h := hTn; rw [hTe] at h
    exact (List.Sublist.append_left (List.Sublist.cons₂ z (List.sublist_append_right (m :: M') (z' :: B))) A).nodup h
  refine ⟨(A ++ z :: z' :: B) :: D', by simp [hlen], ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hT'n, by simp; omega⟩
    · exact hD'.1 q hq
  have hLn : ((A ++ z :: z' :: B) :: D').flatMap pedges |>.Nodup := by
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨pedges_nodup hT'n, hD'.2.1, fun f hf g hg hfg => ?_⟩
    subst hfg
    rw [eT'] at hf
    simp only [List.mem_append, List.mem_cons] at hf
    rcases (hE' f).mp hg with ⟨hne1, (⟨hne2, hH'⟩ | hzm | hmz)⟩ | hPM
    · rcases hf with hf | hf | hf
      · exact hdisT f (Or.inl hf) hH'
      · exact hne2 hf
      · exact hdisT f (Or.inr (Or.inr hf)) hH'
    · rcases hf with hf | hf | hf
      · exact dAM f hf (hzm ▸ List.mem_cons_self)
      · exact hzz_zm (hf.symm.trans hzm)
      · exact dMB f (hzm ▸ List.mem_cons_self) hf
    · exact hne1 hmz
    · rcases hf with hf | hf | hf
      · exact dAM f hf (List.mem_cons_of_mem _ hPM)
      · exact hzzPM (hf ▸ hPM)
      · exact dMB f (List.mem_cons_of_mem _ hPM) hf
  have hRn : (pedges (A ++ z :: (m :: M') ++ z' :: B) ++ (cyc [a, w, b, c, d, e] ++ cyc [a, c, e, b, d])).Nodup :=
    List.nodup_append.mpr ⟨pedges_nodup hTn, hNn, fun f hf g hg hfg => by
      subst hfg; exact hdis f hf ((hmemH f).mpr hg)⟩
  refine (List.perm_ext_iff_of_nodup hLn hRn).mpr fun f => ?_
  rw [List.flatMap_cons, List.mem_append, List.mem_append, ← hmemH, hE', eT', eT]
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro ((hf | hf | hf) | (⟨hne1, (⟨-, hH'⟩ | hzm | hmz)⟩ | hPM))
    · exact Or.inl (Or.inl (Or.inl hf))
    · exact Or.inr (hf ▸ hzzH)
    · exact Or.inl (Or.inr hf)
    · exact Or.inr hH'
    · exact Or.inl (Or.inl (Or.inr (Or.inl hzm)))
    · exact absurd hmz hne1
    · exact Or.inl (Or.inl (Or.inr (Or.inr hPM)))
  · rintro (((hf | hf | hf) | hf) | hH')
    · exact Or.inl (Or.inl hf)
    · exact Or.inr (Or.inl ⟨hf ▸ hzm_ne, Or.inr (Or.inl hf)⟩)
    · exact Or.inr (Or.inr hf)
    · exact Or.inl (Or.inr (Or.inr hf))
    · by_cases hzz' : f = s(z, z')
      · exact Or.inl (Or.inr (Or.inl hzz'))
      · exact Or.inr (Or.inl ⟨fun h => hmz'H (h ▸ hH'), Or.inl ⟨hzz', hH'⟩⟩)

end LeanAportes.GallaiTwoDegenerate
