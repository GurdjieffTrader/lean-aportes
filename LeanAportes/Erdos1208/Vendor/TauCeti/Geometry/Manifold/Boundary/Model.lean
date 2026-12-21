/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.Manifold.Boundary.Model` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/Manifold/Boundary/Model.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set

open scoped Manifold

namespace TauCeti

/-- Identify `EuclideanSpace ℝ (Fin n) × ℝ` with `EuclideanSpace ℝ (Fin (n + 1))` by
placing the real factor in the zeroth coordinate.  The first factor parametrizes the boundary
hyperplane and the second is its normal coordinate. -/
noncomputable def euclideanHalfSpaceBoundaryNormalEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin n)) ℝ).trans <|
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans <|
      (Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)).trans
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm

/-- The boundary-normal equivalence places the normal coordinate in coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_apply_zero (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    euclideanHalfSpaceBoundaryNormalEquiv n (x, r) 0 = r := by
  simp [euclideanHalfSpaceBoundaryNormalEquiv]

/-- The boundary-normal equivalence places the boundary coordinates after coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_apply_succ (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    euclideanHalfSpaceBoundaryNormalEquiv n (x, r) i.succ = x i := by
  simp [euclideanHalfSpaceBoundaryNormalEquiv]

/-- Delete the zeroth coordinate of a point in `(n + 1)`-dimensional Euclidean space. -/
noncomputable def euclideanHalfSpaceBoundaryProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
    (euclideanHalfSpaceBoundaryNormalEquiv n).symm.toContinuousLinearMap

@[simp]
theorem euclideanHalfSpaceBoundaryProj_apply {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    euclideanHalfSpaceBoundaryProj n x i = x i.succ :=
  by
    rw [euclideanHalfSpaceBoundaryProj, ContinuousLinearMap.comp_apply]
    -- `comp_apply` leaves the bundled first projection; expose its product application.
    change ((euclideanHalfSpaceBoundaryNormalEquiv n).symm x).1 i = x i.succ
    rw [← euclideanHalfSpaceBoundaryNormalEquiv_apply_succ n
      ((euclideanHalfSpaceBoundaryNormalEquiv n).symm x).1
      ((euclideanHalfSpaceBoundaryNormalEquiv n).symm x).2 i]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.succ)
      ((euclideanHalfSpaceBoundaryNormalEquiv n).apply_symm_apply x)

/-- The boundary component of the inverse boundary-normal equivalence deletes coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_fst (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).1 =
      euclideanHalfSpaceBoundaryProj n y := by
  ext i
  rw [euclideanHalfSpaceBoundaryProj_apply]
  symm
  calc
    y i.succ = euclideanHalfSpaceBoundaryNormalEquiv n
        ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y) i.succ :=
      congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.succ)
        ((euclideanHalfSpaceBoundaryNormalEquiv n).apply_symm_apply y).symm
    _ = ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).1 i :=
      euclideanHalfSpaceBoundaryNormalEquiv_apply_succ ..

/-- The normal component of the inverse boundary-normal equivalence is coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).2 = y 0 := by
  symm
  calc
    y 0 = euclideanHalfSpaceBoundaryNormalEquiv n
        ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y) 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0)
        ((euclideanHalfSpaceBoundaryNormalEquiv n).apply_symm_apply y).symm
    _ = ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).2 :=
      euclideanHalfSpaceBoundaryNormalEquiv_apply_zero ..

namespace EuclideanHalfSpace

variable {n : ℕ}

end EuclideanHalfSpace

end TauCeti

namespace ContinuousLinearMap

end ContinuousLinearMap
