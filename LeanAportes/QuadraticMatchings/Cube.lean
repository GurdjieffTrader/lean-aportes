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

public import LeanAportes.QuadraticMatchings.Splice2

@[expose] public section

/-! Hypercubes: transport of spanning cycles along injective adjacency-preserving maps, the maps
`Fin.cons b`, precomposition with a permutation and translation by `xor`, and parity signs. -/

open Finset

namespace LeanAportes.QuadraticMatchings

/-- The hypercube graph `Qₙ`: the vertices are the `n`-bit vectors, and two vertices are adjacent
when they differ in exactly one coordinate. The same definition as `SimpleGraph.hypercube` of
`Challenge.lean`, under another name, so that `Solution.lean` can hold the copy of that definition
itself, as in a single-file solution. The two are definitionally equal. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h
  loopless.irrefl _ := by simp

section map

variable {V V' : Type*} [DecidableEq V] [DecidableEq V']

omit [DecidableEq V] in
lemma Linked.map {F : Finset (Finset V)} (φ : V → V') {x y : V} (h : Linked F x y) :
    Linked (F.image (image φ)) (φ x) (φ y) := by
  induction h with
  | refl => exact Linked.refl _ _
  | tail _ hs ih =>
    obtain ⟨e, he, h1, h2⟩ := hs
    exact ih.trans (Linked.of_mem (mem_image_of_mem _ he) (mem_image_of_mem φ h1)
      (mem_image_of_mem φ h2))

lemma deg_map {F : Finset (Finset V)} {φ : V → V'} (hφ : Function.Injective φ) (v : V) :
    deg (F.image (image φ)) (φ v) = deg F v := by
  rw [deg, deg, filter_image, card_image_of_injective _ (image_injective hφ)]
  congr 1
  apply filter_congr
  intro e _
  exact hφ.mem_finset_image

lemma HamOn.map {G : SimpleGraph V} {G' : SimpleGraph V'} {W : Finset V} {R F : Finset (Finset V)}
    (h : HamOn G W R F) (φ : V → V') (hφ : Function.Injective φ)
    (hadj : ∀ x y, G.Adj x y → G'.Adj (φ x) (φ y)) :
    HamOn G' (W.image φ) (R.image (image φ)) (F.image (image φ)) where
  two_sets e he := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    rw [card_image_of_injective _ hφ]; exact h.two_sets f hf
  sub_W e he := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    exact image_subset_image (h.sub_W f hf)
  sub := image_subset_image h.sub
  short e he heR x hx y hy hxy := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hfR : f ∉ R := fun hfR => heR (mem_image_of_mem _ hfR)
    exact hadj a b (h.short f hf hfR a ha b hb (fun hab => hxy (congrArg φ hab)))
  two v hv := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    rw [deg_map hφ]; exact h.two a ha
  conn x hx y hy := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact (h.conn a ha b hb).map φ

lemma Ext.map {G : SimpleGraph V} {G' : SimpleGraph V'} {W : Finset V} {R : Finset (Finset V)}
    (h : Ext G W R) (φ : V → V') (hφ : Function.Injective φ)
    (hadj : ∀ x y, G.Adj x y → G'.Adj (φ x) (φ y)) :
    Ext G' (W.image φ) (R.image (image φ)) :=
  let ⟨_F, hF⟩ := h; ⟨_, hF.map φ hφ hadj⟩

lemma image_image_leftInv {M : Finset (Finset V')} (φ : V → V') (ψ : V' → V)
    (h : ∀ v ∈ verts M, φ (ψ v) = v) : (M.image (image ψ)).image (image φ) = M := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := M)]
  apply image_congr
  intro e he
  simp only [Function.comp, id]
  rw [image_image]
  conv_rhs => rw [← image_id (s := e)]
  apply image_congr
  intro v hv
  exact h v (mem_verts.mpr ⟨e, he, hv⟩)

omit [DecidableEq V] in
lemma IsMatching.map {M : Finset (Finset V)} (hM : IsMatching M) {φ : V → V'}
    (hφ : Function.Injective φ) : IsMatching (M.image (image φ)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    rw [card_image_of_injective _ hφ]; exact hM.1 f hf
  · intro e he e' he' hee
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := mem_image.mp he'
    have hff : f ≠ f' := fun h => hee (h ▸ rfl)
    exact disjoint_image hφ |>.mpr (hM.2 f hf f' hf' hff)

lemma verts_map (M : Finset (Finset V)) (φ : V → V') :
    verts (M.image (image φ)) = (verts M).image φ := by
  ext x
  simp only [mem_verts, mem_image]
  constructor
  · rintro ⟨e, ⟨f, hf, rfl⟩, hx⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact ⟨a, ⟨f, hf, ha⟩, rfl⟩
  · rintro ⟨a, ⟨f, hf, ha⟩, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, mem_image_of_mem φ ha⟩

end map

/-! ### Coordinates -/

section cube

variable {k : ℕ}

/-- Sign of a vertex: `(-1)` to the number of `true` coordinates. -/
def sgn (v : Fin k → Bool) : ℤ := ∏ i, (if v i then -1 else 1)

/-- A balanced set: as many vertices of each parity. -/
def Balanced (S : Finset (Fin k → Bool)) : Prop := ∑ v ∈ S, sgn v = 0

lemma sgn_sq (v : Fin k → Bool) : sgn v * sgn v = 1 := by
  rw [sgn, ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  cases v i <;> rfl

/-- `Fin.cons` with a fixed first coordinate. -/
def cs (b : Bool) (x : Fin k → Bool) : Fin (k + 1) → Bool := Fin.cons b x

lemma card_diff_cons (b : Bool) (x y : Fin k → Bool) :
    #{i | cs b x i ≠ cs b y i} = #{i | x i ≠ y i} := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp [cs]

lemma adj_cons_iff (b : Bool) (x y : Fin k → Bool) :
    (hypercube (k + 1)).Adj (cs b x) (cs b y) ↔ (hypercube k).Adj x y := by
  change #{i | _} = 1 ↔ #{i | _} = 1
  rw [card_diff_cons]

lemma sgn_cons (b : Bool) (x : Fin k → Bool) :
    sgn (cs b x) = (if b then -1 else 1) * sgn x := by
  rw [sgn, Fin.prod_univ_succ]; rfl

lemma cs_injective (b : Bool) : Function.Injective (cs (k := k) b) := by
  intro x y h; funext i; have := congrFun h i.succ; simpa [cs] using this

lemma card_diff_perm (σ : Equiv.Perm (Fin k)) (x y : Fin k → Bool) :
    #{i | x (σ i) ≠ y (σ i)} = #{i | x i ≠ y i} :=
  card_equiv σ (by simp)

lemma adj_perm_iff (σ : Equiv.Perm (Fin k)) (x y : Fin k → Bool) :
    (hypercube k).Adj (x ∘ σ) (y ∘ σ) ↔ (hypercube k).Adj x y := by
  change #{i | _} = 1 ↔ #{i | _} = 1
  simp only [Function.comp]
  rw [card_diff_perm]

lemma sgn_perm (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) : sgn (x ∘ σ) = sgn x :=
  Equiv.prod_comp σ (fun i => if x i then (-1 : ℤ) else 1)

lemma perm_injective (σ : Equiv.Perm (Fin k)) :
    Function.Injective (fun x : Fin k → Bool => x ∘ σ) := by
  intro x y h
  funext i
  have := congrFun h (σ.symm i)
  simpa using this

/-- Translation by `c`. -/
def tr (c x : Fin k → Bool) : Fin k → Bool := fun i => xor (x i) (c i)

lemma tr_tr (c x : Fin k → Bool) : tr c (tr c x) = x := by
  funext i; simp [tr]

lemma tr_injective (c : Fin k → Bool) : Function.Injective (tr c) := by
  intro x y h
  rw [← tr_tr c x, h, tr_tr]

lemma adj_tr_iff (c x y : Fin k → Bool) :
    (hypercube k).Adj (tr c x) (tr c y) ↔ (hypercube k).Adj x y := by
  change #{i | _} = 1 ↔ #{i | _} = 1
  simp [tr]

lemma sgn_tr (c x : Fin k → Bool) : sgn (tr c x) = sgn c * sgn x := by
  rw [sgn, sgn, sgn, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [tr]
  have key : ∀ a b : Bool,
      (if (a ^^ b) = true then (-1 : ℤ) else 1) = (if b then -1 else 1) * (if a then -1 else 1) := by
    decide
  exact key _ _

lemma balanced_image_iff {k' : ℕ} {S : Finset (Fin k → Bool)} {φ : (Fin k → Bool) → (Fin k' → Bool)}
    (hφ : Function.Injective φ) (ε : ℤ) (hε : ε * ε = 1) (h : ∀ v, sgn (φ v) = ε * sgn v) :
    Balanced (S.image φ) ↔ Balanced S := by
  rw [Balanced, Balanced, sum_image (fun x _ y _ hxy => hφ hxy)]
  simp_rw [h, ← mul_sum]
  constructor
  · intro h0
    have := congrArg (ε * ·) h0
    simp only [← mul_assoc, hε, one_mul, mul_zero] at this
    exact this
  · intro h0; rw [h0, mul_zero]

/-- Adjacent vertices have opposite signs. -/
lemma sgn_of_adj {x y : Fin k → Bool} (h : (hypercube k).Adj x y) : sgn y = - sgn x := by
  obtain ⟨i, hi⟩ := card_eq_one.mp (show #{j | x j ≠ y j} = 1 from h)
  have hxi : x i ≠ y i := by
    have : i ∈ ({i} : Finset (Fin k)) := mem_singleton_self i
    rw [← hi] at this; exact (mem_filter.mp this).2
  have hj : ∀ j, j ≠ i → x j = y j := by
    intro j hji
    by_contra hne
    have : j ∈ (univ.filter fun j => x j ≠ y j) := mem_filter.mpr ⟨mem_univ _, hne⟩
    rw [hi] at this; exact hji (mem_singleton.mp this)
  rw [sgn, sgn, ← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, (if y j then (-1 : ℤ) else 1) =
      ∏ j ∈ univ.erase i, (if x j then (-1 : ℤ) else 1) := by
    apply prod_congr rfl
    intro j hj'
    rw [hj j (ne_of_mem_erase hj')]
  rw [hrest]
  revert hxi
  cases x i <;> cases y i <;> simp

end cube

end LeanAportes.QuadraticMatchings
