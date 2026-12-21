/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/QuantifierElimination.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Sections 2.3 and 2.4: Tarski–Seidenberg and quantifier elimination.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer (2002),
  Section 3.3.
 -/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Definability
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.ModelTheory.Algebra.Ring.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open FirstOrder FirstOrder.Language MvPolynomial Set TauCeti

section Projection

variable {R : Type*} [CommRing R] [LinearOrder R] [HasSemialgebraicProjections R]

namespace TauCeti

/-- **Projection in arbitrary dimension.** If semialgebraic subsets of `R ^ (n + 1)` have
semialgebraic projections to `R ^ n`, then for every index type `σ` the projection of a
semialgebraic subset of `Option σ → R`, forgetting the coordinate `none`, is semialgebraic. -/
theorem IsSemialgebraic.image_comp_some
    {σ : Type*} {s : Set (Option σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic ((fun x : Option σ → R => x ∘ some) '' s) := by
  classical
  -- `s` only depends on the coordinate `none` and the coordinates in a finite set `F`.
  obtain ⟨G, hG⟩ := hs.exists_finset_mem_iff_of_eqOn
  set F := G.eraseNone
  set e := F.equivFin
  -- Read off a point of `Option σ → R` from its coordinates `none` and `F`, listed in
  -- `Fin (F.card + 1)`; the other coordinates are set to zero.
  let g : Option σ → MvPolynomial (Fin (F.card + 1)) R := fun o =>
    o.elim (X 0) fun i => if h : i ∈ F then X (e ⟨i, h⟩).succ else 0
  set t := (fun y i => eval y (g i)) ⁻¹' s
  have hg (x : Option σ → R) (y : Fin (F.card + 1) → R) (h0 : y 0 = x none)
      (hF : ∀ i : F, y (e i).succ = x (some i)) : (fun i => eval y (g i)) ∈ s ↔ x ∈ s := by
    refine hG _ _ fun o ho => ?_
    cases o with
    | none => simpa [g] using h0
    | some i =>
      have hi : i ∈ F := Finset.mem_eraseNone.2 ho
      simpa [g, hi] using hF ⟨i, hi⟩
  convert (HasSemialgebraicProjections.isSemialgebraic_image_tail
    (hs.preimage_eval g)).preimage_comp fun j => (e.symm j : σ) using 1
  ext x
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Fin.cons (z none) (z ∘ some ∘ fun j => (e.symm j : σ)),
      (hg z _ rfl fun i => by simp).2 hz, Fin.tail_cons _ _⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨fun o => o.elim (y 0) x, (hg _ y rfl fun i => ?_).1 hy, rfl⟩
    simpa [Fin.tail] using congrFun hyx (e i)

end TauCeti

end Projection

variable {R : Type*} [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]
  [LinearOrder R] [IsOrderedAddMonoid R] [(Language.ring.sum Language.order).OrderedStructure R]
  [HasSemialgebraicProjections R]

namespace FirstOrder.Language.BoundedFormula

end FirstOrder.Language.BoundedFormula

namespace TauCeti

end TauCeti
