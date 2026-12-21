/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/Function.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapter 2.

`TauCeti.isSemialgebraicOn_of_forall_eq_iff` is adapted from its complex-coordinate counterpart
`TauCeti.isSemialgebraicOn_complexToRealPi_of_forall_eq_iff` in
`TauCeti.Geometry.RealAlgebraic.Semialgebraic.Complex`.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open MvPolynomial Set

namespace TauCeti

variable {σ τ R : Type*} [CommRing R] [LinearOrder R]

/-- A function `f : (σ → R) → (τ → R)` is semialgebraic on `s` if `s` is semialgebraic and the
graph of `f` over `s`, encoded in the coordinate space `σ ⊕ τ → R`, is semialgebraic. -/
def IsSemialgebraicOn (f : (σ → R) → (τ → R)) (s : Set (σ → R)) : Prop :=
  IsSemialgebraic s ∧
    IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f)

/-- Characterization of a function being semialgebraic on a specified domain. -/
theorem isSemialgebraicOn_def {f : (σ → R) → (τ → R)} {s : Set (σ → R)} :
    IsSemialgebraicOn f s ↔ IsSemialgebraic s ∧
      IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f) :=
  Iff.rfl

omit [CommRing R] [LinearOrder R] in
/-- A point of `σ ⊕ τ → R` lies on the encoded graph of `f` over `s` exactly when its input
coordinates lie in `s` and `f` sends them to its output coordinates. -/
theorem mem_preimage_sumArrowEquivProdArrow_graphOn {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    {z : σ ⊕ τ → R} :
    z ∈ Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f ↔
      z ∘ Sum.inl ∈ s ∧ f (z ∘ Sum.inl) = z ∘ Sum.inr := by
  rw [mem_preimage, mem_graphOn]
  -- `Equiv.sumArrowEquivProdArrow σ τ R z` is `(z ∘ Sum.inl, z ∘ Sum.inr)` by definition.
  rfl

/-- The graph of a function semialgebraic on a set is semialgebraic. -/
theorem IsSemialgebraicOn.graph {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) :
    IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f) :=
  hf.2

section PolynomialMap

/-- A function is semialgebraic on a semialgebraic domain `s` when its graph over `s` is cut out
by finitely many polynomial equations in the input and output coordinates: for `x ∈ s`, `f x = y`
exactly when every `p k` vanishes at `Sum.elim x y`. -/
theorem isSemialgebraicOn_of_forall_eq_iff {ι : Type*} [Finite ι] {f : (σ → R) → (τ → R)}
    {s : Set (σ → R)} (hs : IsSemialgebraic s) (p : ι → MvPolynomial (σ ⊕ τ) R)
    (hp : ∀ x ∈ s, ∀ y, f x = y ↔ ∀ k, eval (Sum.elim x y) (p k) = 0) :
    IsSemialgebraicOn f s := by
  refine isSemialgebraicOn_def.2 ⟨hs, ?_⟩
  convert (hs.preimage_comp Sum.inl).inter
    (IsSemialgebraic.iInter fun k ↦ isSemialgebraic_eval_eq_zero (p k)) using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
  refine and_congr_right fun hz ↦ ?_
  rw [hp _ hz, Sum.elim_comp_inl_inr]

/-- A map whose output coordinates are polynomials in the input coordinates is semialgebraic on
every semialgebraic domain. -/
theorem isSemialgebraicOn_eval [Finite τ] (p : τ → MvPolynomial σ R)
    {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraicOn (fun x i => eval x (p i)) s :=
  isSemialgebraicOn_of_forall_eq_iff hs (fun i => X (Sum.inr i) - rename Sum.inl (p i))
    fun x _ y => by simp [funext_iff, sub_eq_zero, eval_rename, eq_comm (a := y _)]

end PolynomialMap

section Operations

variable {σ' τ' : Type*}

end Operations

end TauCeti
