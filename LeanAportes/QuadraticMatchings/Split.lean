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

public import LeanAportes.QuadraticMatchings.Cube

@[expose] public section

/-! Splitting a hypercube along the first coordinate, and the splicing lemma in that setting. -/

open Finset

namespace LeanAportes.QuadraticMatchings

section gen

variable {V V' : Type*} [DecidableEq V] [DecidableEq V']

lemma verts_union (S T : Finset (Finset V)) : verts (S ∪ T) = verts S ∪ verts T :=
  union_biUnion

lemma card_verts {M : Finset (Finset V)} (hM : IsMatching M) : #(verts M) = 2 * #M := by
  rw [verts, card_biUnion (t := id) (fun e he f hf hef => hM.2 e he f hf hef)]
  simp only [id]
  rw [sum_congr rfl hM.1, sum_const, smul_eq_mul, mul_comm]

lemma IsMatching.union_of_disjoint {S T : Finset (Finset V)} (hS : IsMatching S)
    (hT : IsMatching T) (hd : Disjoint (verts S) (verts T)) : IsMatching (S ∪ T) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · exact hS.1 e he
    · exact hT.1 e he
  · intro e he f hf hef
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hS.2 e he f hf hef
    · exact hd.mono (subset_verts he) (subset_verts hf)
    · exact (hd.mono (subset_verts hf) (subset_verts he)).symm
    · exact hT.2 e he f hf hef

omit [DecidableEq V] in
lemma IsMatching.subset {S T : Finset (Finset V)} (hT : IsMatching T) (h : S ⊆ T) :
    IsMatching S :=
  ⟨fun e he => hT.1 e (h he), fun e he f hf hef => hT.2 e (h he) f (h hf) hef⟩

lemma IsMatching.eq_of_mem {M : Finset (Finset V)} (hM : IsMatching M) {e f : Finset V}
    (he : e ∈ M) (hf : f ∈ M) {x : V} (hxe : x ∈ e) (hxf : x ∈ f) : e = f := by
  by_contra hne
  exact disjoint_left.mp (hM.2 e he f hf hne) hxe hxf

lemma IsMatching.map_injOn {M : Finset (Finset V)} (hM : IsMatching M) {φ : V → V'}
    (hφ : Set.InjOn φ (verts M)) : IsMatching (M.image (image φ)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    rw [card_image_of_injOn (hφ.mono (by exact_mod_cast subset_verts hf))]
    exact hM.1 f hf
  · intro e he e' he' hee
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := mem_image.mp he'
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, hba⟩ := mem_image.mp hx'
    have hab : b = a := hφ (mem_verts.mpr ⟨f', hf', hb⟩) (mem_verts.mpr ⟨f, hf, ha⟩) hba
    subst hab
    exact hee (by rw [hM.eq_of_mem hf hf' ha hb])

end gen

variable {k : ℕ}

/-- The two halves of `Q_{k+1}` along the first coordinate. -/
def half (b : Bool) : Finset (Fin (k + 1) → Bool) := univ.filter (fun v => v 0 = b)

lemma mem_half {b : Bool} {v : Fin (k + 1) → Bool} : v ∈ half b ↔ v 0 = b := by simp [half]

lemma cs_tail {b : Bool} {v : Fin (k + 1) → Bool} (h : v ∈ half b) : cs b (Fin.tail v) = v := by
  rw [mem_half] at h; subst h; exact Fin.cons_self_tail v

lemma tail_cs (b : Bool) (x : Fin k → Bool) : Fin.tail (cs b x) = x := Fin.tail_cons _ _

lemma image_cs_univ (b : Bool) : (univ : Finset (Fin k → Bool)).image (cs b) = half b := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_half]
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro h; exact ⟨Fin.tail v, cs_tail (mem_half.mpr h)⟩

lemma half_union : half (k := k) false ∪ half true = univ := by
  ext v; simp only [mem_union, mem_half, mem_univ, iff_true]; cases v 0 <;> simp

lemma half_disjoint : Disjoint (half (k := k) false) (half true) := by
  rw [disjoint_left]; intro v h1 h2
  rw [mem_half] at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)

lemma tail_injOn (b : Bool) : Set.InjOn (Fin.tail : (Fin (k + 1) → Bool) → _) (↑(half (k := k) b) : Set _) := by
  intro x hx y hy hxy
  rw [← cs_tail (b := b) hx, ← cs_tail (b := b) hy]
  exact congrArg (cs b) hxy

/-- Extension in a half, from extension in `Q_k`. -/
lemma ext_half {b : Bool} {R : Finset (Finset (Fin (k + 1) → Bool))} (hR : verts R ⊆ half b)
    (h : Ext (hypercube k) univ (R.image (image Fin.tail))) :
    Ext (hypercube (k + 1)) (half b) R := by
  have := h.map (cs b) (cs_injective b) (fun x y hxy => (adj_cons_iff b x y).mpr hxy)
  rwa [image_cs_univ, image_image_leftInv _ _ (fun v hv => cs_tail (hR hv))] at this

/-- The splicing lemma for the halves of `Q_{k+1}`: if `M` has an edge across the halves, an even
number of vertices in the second half, and every matching of `K(Q_k)` on the vertex set of `M` in
either half extends, then `M` extends. -/
theorem ext_split {M : Finset (Finset (Fin (k + 1) → Bool))} (hM : IsMatching M)
    (hcross : ∃ e ∈ M, ¬ e ⊆ half false ∧ ¬ e ⊆ half true)
    (heven : Even #(verts M ∩ half true))
    (h0 : ∀ M' : Finset (Finset (Fin k → Bool)), IsMatching M' →
      verts M' = (verts M ∩ half false).image Fin.tail → Ext (hypercube k) univ M')
    (h1 : ∀ M' : Finset (Finset (Fin k → Bool)), IsMatching M' →
      verts M' = (verts M ∩ half true).image Fin.tail → Ext (hypercube k) univ M') :
    Ext (hypercube (k + 1)) univ M := by
  classical
  set A := half (k := k) false with hA
  set B := half (k := k) true with hB
  set RA := M.filter (· ⊆ A) with hRA
  set RB := M.filter (· ⊆ B) with hRB
  set N := M.filter (fun e => ¬ e ⊆ A ∧ ¬ e ⊆ B) with hNdef
  have hMeq : RA ∪ RB ∪ N = M := by
    ext e
    simp only [hRA, hRB, hNdef, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro he
      by_cases h1 : e ⊆ A
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      by_cases h2 : e ⊆ B
      · exact Or.inl (Or.inr ⟨he, h2⟩)
      exact Or.inr ⟨he, h1, h2⟩
  have hsplit : ∀ e : Finset (Fin (k + 1) → Bool), #(e ∩ A) + #(e ∩ B) = #e := by
    intro e
    rw [← card_union_of_disjoint (half_disjoint.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, half_union, inter_univ]
  have hNAB : ∀ e ∈ N, #(e ∩ A) = 1 ∧ #(e ∩ B) = 1 := by
    intro e he
    obtain ⟨heM, h1, h2⟩ := mem_filter.mp he
    have hc := hM.1 e heM
    have hpA : 0 < #(e ∩ B) := by
      rw [card_pos]
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      apply h1
      intro x hx
      have : x ∈ A ∪ B := by rw [half_union]; exact mem_univ x
      rcases mem_union.mp this with h | h
      · exact h
      · exact absurd (mem_inter.mpr ⟨hx, h⟩) (by rw [hem]; exact notMem_empty x)
    have hpB : 0 < #(e ∩ A) := by
      rw [card_pos]
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      apply h2
      intro x hx
      have : x ∈ A ∪ B := by rw [half_union]; exact mem_univ x
      rcases mem_union.mp this with h | h
      · exact absurd (mem_inter.mpr ⟨hx, h⟩) (by rw [hem]; exact notMem_empty x)
      · exact h
    have := hsplit e
    omega
  have hNm : IsMatching N := hM.subset (filter_subset _ _)
  have hRBm : IsMatching RB := hM.subset (filter_subset _ _)
  have hRAm : IsMatching RA := hM.subset (filter_subset _ _)
  have hdisjN : ∀ R : Finset (Finset (Fin (k + 1) → Bool)), R ⊆ M → Disjoint R N →
      Disjoint (verts R) (verts N) := by
    intro R hR hRN
    rw [disjoint_left]
    intro x hxR hxN
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hxR
    obtain ⟨f, hf, hxf⟩ := mem_verts.mp hxN
    have := hM.eq_of_mem (hR he) (filter_subset _ _ hf) hxe hxf
    subst this
    exact disjoint_left.mp hRN he hf
  have hRBN : Disjoint (verts RB) (verts N) := hdisjN RB (filter_subset _ _) (by
    rw [disjoint_left]; intro e he heN
    exact (mem_filter.mp heN).2.2 (mem_filter.mp he).2)
  have hRAN : Disjoint (verts RA) (verts N) := hdisjN RA (filter_subset _ _) (by
    rw [disjoint_left]; intro e he heN
    exact (mem_filter.mp heN).2.1 (mem_filter.mp he).2)
  have hvRB : verts RB ⊆ B := by
    intro x hx; obtain ⟨e, he, hxe⟩ := mem_verts.mp hx; exact (mem_filter.mp he).2 hxe
  have hvRA : verts RA ⊆ A := by
    intro x hx; obtain ⟨e, he, hxe⟩ := mem_verts.mp hx; exact (mem_filter.mp he).2 hxe
  have hvM : verts M = verts RA ∪ verts RB ∪ verts N := by
    rw [← hMeq, verts_union, verts_union]
  have hvMB : verts M ∩ B = verts RB ∪ (verts N ∩ B) := by
    rw [hvM, union_inter_distrib_right, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (half_disjoint.mono_left hvRA), empty_union,
      inter_eq_left.mpr hvRB]
  have hvMA : verts M ∩ A = verts RA ∪ (verts N ∩ A) := by
    rw [hvM, union_inter_distrib_right, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (half_disjoint.symm.mono_left hvRB), union_empty,
      inter_eq_left.mpr hvRA]
  have hevenNB : Even #(verts N ∩ B) := by
    have h1 := card_union_of_disjoint (hRBN.mono_right (inter_subset_left : verts N ∩ B ⊆ _))
    rw [← hvMB, card_verts hRBm] at h1
    obtain ⟨r, hr⟩ := heven
    exact ⟨r - #RB, by omega⟩
  obtain ⟨P', hP'm, hP'v, -⟩ := exists_pairing (fun _ _ : Fin (k + 1) → Bool => True)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (verts N ∩ B)
    (fun _ _ => by simpa using hevenNB)
  -- the half `B`
  have hExtB : Ext (hypercube (k + 1)) B (RB ∪ P') := by
    have hm : IsMatching (RB ∪ P') := hRBm.union_of_disjoint hP'm (by
      rw [hP'v]; exact hRBN.mono_right inter_subset_left)
    have hv : verts (RB ∪ P') = verts M ∩ B := by rw [verts_union, hP'v, hvMB]
    have hvB : verts (RB ∪ P') ⊆ B := by rw [hv]; exact inter_subset_right
    apply ext_half hvB
    apply h1 _ (hm.map_injOn ((tail_injOn true).mono (by exact_mod_cast hvB)))
    rw [verts_map, hv]
  have hExtA : ∀ P'' : Finset (Finset (Fin (k + 1) → Bool)), IsMatching P'' →
      verts P'' = verts N ∩ A → Ext (hypercube (k + 1)) A (RA ∪ P'') := by
    intro P'' hP''m hP''v
    have hm : IsMatching (RA ∪ P'') := hRAm.union_of_disjoint hP''m (by
      rw [hP''v]; exact hRAN.mono_right inter_subset_left)
    have hv : verts (RA ∪ P'') = verts M ∩ A := by rw [verts_union, hP''v, hvMA]
    have hvA : verts (RA ∪ P'') ⊆ A := by rw [hv]; exact inter_subset_right
    apply ext_half hvA
    apply h0 _ (hm.map_injOn ((tail_injOn false).mono (by exact_mod_cast hvA)))
    rw [verts_map, hv]
  have hRAU : ∀ e ∈ RA, ¬ e ⊆ verts N := by
    intro e he hsub
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.mp (by rw [hM.1 e (filter_subset _ _ he)]; omega)
    exact disjoint_left.mp hRAN (mem_verts.mpr ⟨e, he, hx⟩) (hsub hx)
  have hRBT : ∀ e ∈ RB, ¬ e ⊆ verts N := by
    intro e he hsub
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.mp (by rw [hM.1 e (filter_subset _ _ he)]; omega)
    exact disjoint_left.mp hRBN (mem_verts.mpr ⟨e, he, hx⟩) (hsub hx)
  have hNne : N.Nonempty := by
    obtain ⟨e, he, h1, h2⟩ := hcross
    exact ⟨e, mem_filter.mpr ⟨he, h1, h2⟩⟩
  have := splice half_disjoint hNm (fun e he => (hNAB e he).1) (fun e he => (hNAB e he).2) hNne
    hRAU hRBT hP'm hP'v hExtB hExtA
  rwa [half_union, hMeq] at this

/-- Extension is invariant under permuting coordinates. -/
lemma ext_of_perm (σ : Equiv.Perm (Fin k)) {M : Finset (Finset (Fin k → Bool))}
    (h : Ext (hypercube k) univ (M.image (image (fun x => x ∘ σ)))) :
    Ext (hypercube k) univ M := by
  have := h.map (fun x => x ∘ σ.symm) (perm_injective σ.symm)
    (fun x y hxy => (adj_perm_iff σ.symm x y).mpr hxy)
  rwa [image_univ_of_surjective (fun x => ⟨x ∘ σ, by funext i; simp⟩),
    image_image_leftInv _ _ (fun v _ => by funext i; simp)] at this

/-- Extension is invariant under translations. -/
lemma ext_of_tr (c : Fin k → Bool) {M : Finset (Finset (Fin k → Bool))}
    (h : Ext (hypercube k) univ (M.image (image (tr c)))) :
    Ext (hypercube k) univ M := by
  have := h.map (tr c) (tr_injective c) (fun x y hxy => (adj_tr_iff c x y).mpr hxy)
  rwa [image_univ_of_surjective (fun x => ⟨tr c x, tr_tr c x⟩),
    image_image_leftInv _ _ (fun v _ => tr_tr c v)] at this

end LeanAportes.QuadraticMatchings
