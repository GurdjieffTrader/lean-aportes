/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/Image.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Chapter 2.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 36, Springer (1998), Section 2.2.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open MvPolynomial Set

namespace TauCeti

variable {σ τ υ R : Type*} [CommRing R] [LinearOrder R] [HasSemialgebraicProjections R]

/-- Given projection closure, the projection of a semialgebraic subset of `σ ⊕ τ → R` that forgets
the finitely many coordinates `σ` is semialgebraic. -/
theorem IsSemialgebraic.image_comp_inr [Finite σ] {s : Set (σ ⊕ τ → R)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraic ((fun z : σ ⊕ τ → R => z ∘ Sum.inr) '' s) := by
  revert τ
  refine Finite.induction_empty_option
    (P := fun σ => ∀ {τ : Type _} {s : Set (σ ⊕ τ → R)}, IsSemialgebraic s →
      IsSemialgebraic ((fun z : σ ⊕ τ → R => z ∘ Sum.inr) '' s))
    (fun {α β} e ih {τ} {s} hs => ?_) (fun {τ} {s} hs => ?_)
    (fun {α} _ ih {τ} {s} hs => ?_) σ
  · -- Transport along `e : α ≃ β` in the coordinates to be forgotten.
    convert ih (hs.preimage_comp (Equiv.sumCongr e.symm (Equiv.refl τ))) using 1
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ Equiv.sumCongr e (Equiv.refl τ), ?_, rfl⟩
      convert hz using 1
      ext (b | c) <;> simp
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, rfl⟩
  · -- With no coordinates to forget, the projection is the bijection `Sum.inr`.
    convert hs.preimage_comp (Equiv.emptySum PEmpty τ) using 1
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      convert hz using 1
      ext (b | c)
      · exact b.elim
      · rfl
    · intro hy
      exact ⟨_, hy, rfl⟩
  · -- Forget the coordinate `none` with `IsSemialgebraic.image_comp_some`, then the coordinates
    -- `α` by induction.
    let k : Option α ⊕ τ → Option (α ⊕ τ) :=
      Sum.elim (Option.elim · none (some ∘ Sum.inl)) (some ∘ Sum.inr)
    convert ih (hs.preimage_comp k).image_comp_some using 1
    ext y
    simp only [mem_image, mem_preimage, exists_exists_and_eq_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(Option.elim · (z (.inl none)) (z ∘ Sum.elim (Sum.inl ∘ some) Sum.inr)), ?_, rfl⟩
      convert hz using 1
      ext ((_ | a) | c) <;> rfl
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw, rfl⟩

/-- Given projection closure, the projection of a semialgebraic subset of `σ ⊕ τ → R` that forgets
the finitely many coordinates `τ` is semialgebraic. -/
theorem IsSemialgebraic.image_comp_inl [Finite τ] {s : Set (σ ⊕ τ → R)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraic ((fun z : σ ⊕ τ → R => z ∘ Sum.inl) '' s) := by
  convert (hs.preimage_comp (Equiv.sumComm σ τ)).image_comp_inr using 1
  ext y
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Equiv.sumComm τ σ, ?_, rfl⟩
    convert hz using 1
    ext (a | b) <;> rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩

/-- Existential quantification over finitely many coordinates preserves semialgebraicity. -/
theorem IsSemialgebraic.setOf_exists_sumElim [Finite τ] {s : Set (σ ⊕ τ → R)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraic {x : σ → R | ∃ y : τ → R, Sum.elim x y ∈ s} := by
  convert hs.image_comp_inl using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Sum.elim x y, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ∘ Sum.inr, by simpa using hz⟩

/-- Universal quantification over finitely many coordinates preserves semialgebraicity. -/
theorem IsSemialgebraic.setOf_forall_sumElim [Finite τ] {s : Set (σ ⊕ τ → R)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraic {x : σ → R | ∀ y : τ → R, Sum.elim x y ∈ s} := by
  simpa only [compl_ofPred, mem_compl_iff, not_exists, not_not] using
    hs.compl.setOf_exists_sumElim.compl

/-- Given projection closure, the image of the domain of a semialgebraic function with finitely
many input coordinates is semialgebraic. -/
theorem IsSemialgebraicOn.isSemialgebraic_image [Finite σ] {f : (σ → R) → (τ → R)}
    {s : Set (σ → R)} (hf : IsSemialgebraicOn f s) : IsSemialgebraic (f '' s) := by
  convert hf.graph.image_comp_inr using 1
  ext y
  simp only [mem_image, mem_preimage_sumArrowEquivProdArrow_graphOn]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Sum.elim x (f x), ⟨hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hfz⟩, rfl⟩
    exact ⟨_, hz, hfz⟩

/-- Given projection closure, the image of a semialgebraic set under a polynomial map with finitely
many input coordinates and finitely many output coordinates is semialgebraic. -/
theorem IsSemialgebraic.image_eval [Finite σ] [Finite τ] {s : Set (σ → R)}
    (hs : IsSemialgebraic s) (p : τ → MvPolynomial σ R) :
    IsSemialgebraic ((fun x i => eval x (p i)) '' s) :=
  (isSemialgebraicOn_eval p hs).isSemialgebraic_image

/-- Given projection closure, the image of a semialgebraic set under a change of coordinates
`x ↦ x ∘ f`, such as a coordinate projection, is semialgebraic. -/
theorem IsSemialgebraic.image_comp [Finite σ] [Finite τ] {s : Set (σ → R)}
    (hs : IsSemialgebraic s) (f : τ → σ) :
    IsSemialgebraic ((fun x : σ → R => x ∘ f) '' s) := by
  simpa [Function.comp_def] using hs.image_eval fun i => X (f i)

/-- Given projection closure, the points of the domain of a semialgebraic function with finitely
many output coordinates at which it takes values in a semialgebraic set form a semialgebraic
set. -/
theorem IsSemialgebraicOn.isSemialgebraic_inter_preimage [Finite τ] {f : (σ → R) → (τ → R)}
    {s : Set (σ → R)} (hf : IsSemialgebraicOn f s) {t : Set (τ → R)} (ht : IsSemialgebraic t) :
    IsSemialgebraic (s ∩ f ⁻¹' t) := by
  convert (hf.graph.inter (ht.preimage_comp Sum.inr)).image_comp_inl using 1
  ext x
  simp only [mem_inter_iff, mem_image, mem_preimage_sumArrowEquivProdArrow_graphOn]
  constructor
  · rintro ⟨hx, hfx⟩
    exact ⟨Sum.elim x (f x), ⟨⟨hx, rfl⟩, hfx⟩, rfl⟩
  · rintro ⟨z, ⟨⟨hz, hfz⟩, hzt⟩, rfl⟩
    exact ⟨hz, by rw [mem_preimage, hfz]; exact hzt⟩

section Operations

variable {τ' : Type*} {f : (σ → R) → (τ → R)} {s : Set (σ → R)}

variable [Finite τ] {g : (σ → R) → (τ → R)}

end Operations

end TauCeti
