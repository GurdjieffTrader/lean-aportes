/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.Manifold.Boundary.Collar.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/Manifold/Boundary/Collar/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.Manifold.Boundary.Model

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti.EuclideanHalfSpace

/-- The ambient linear equivalence `ℝⁿ × ℝ¹ ≃ ℝⁿ⁺¹` underlying the collar identification: the
boundary coordinates go to the positive-index coordinates and the normal coordinate to coordinate
zero. -/
def collarAmbientEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
  ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans
        (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ)))).trans
    (euclideanHalfSpaceBoundaryNormalEquiv n)

/-- The ambient collar equivalence sends the normal coordinate to coordinate zero. -/
@[simp]
theorem collarAmbientEquiv_apply_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin 1)) : collarAmbientEquiv n (x, t) 0 = t 0 := by
  simp [collarAmbientEquiv]

/-- The inverse ambient collar equivalence recovers coordinate zero as the normal coordinate. -/
@[simp]
theorem collarAmbientEquiv_symm_apply_snd_apply_zero (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((collarAmbientEquiv n).symm y).2 0 = y 0 := by
  simp [collarAmbientEquiv]

/-- On the half-space, the normal coordinate recovered by the inverse ambient collar equivalence
is nonnegative. -/
theorem collarAmbientEquiv_symm_apply_snd_apply_zero_nonneg (n : ℕ)
    (y : EuclideanHalfSpace (n + 1)) :
    0 ≤ ((collarAmbientEquiv n).symm y.1).2 0 := by
  rw [collarAmbientEquiv_symm_apply_snd_apply_zero]
  exact y.2

private def collarEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) ≃ EuclideanHalfSpace (n + 1) where
  toFun p := ⟨collarAmbientEquiv n (p.1, p.2.1), by simpa using p.2.2⟩
  invFun y :=
    ((collarAmbientEquiv n).symm y.1 |>.1,
      ⟨(collarAmbientEquiv n).symm y.1 |>.2,
        collarAmbientEquiv_symm_apply_snd_apply_zero_nonneg n y⟩)
  left_inv p := by
    -- The anonymous proof that the recovered normal coordinate is nonnegative prevents `Prod.ext`
    -- from reducing the inverse application until the two subtype-valued components are exposed.
    change
      (((collarAmbientEquiv n).symm (collarAmbientEquiv n (p.1, p.2.1))).1,
        ⟨((collarAmbientEquiv n).symm (collarAmbientEquiv n (p.1, p.2.1))).2, _⟩) = p
    have h := (collarAmbientEquiv n).symm_apply_apply (p.1, p.2.1)
    have hfst : ((collarAmbientEquiv n).symm
        (collarAmbientEquiv n (p.1, p.2.1))).1 = p.1 :=
      congrArg (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦ q.1) h
    have hsnd : ((collarAmbientEquiv n).symm
        (collarAmbientEquiv n (p.1, p.2.1))).2 = p.2.1 :=
      congrArg (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦ q.2) h
    exact Prod.ext hfst (Subtype.ext hsnd)
  right_inv y := by
    apply Subtype.ext
    exact (collarAmbientEquiv n).apply_symm_apply y.1

/-- The product collar identification is smooth in both directions for Mathlib's standard models
with corners, at every finite or infinite regularity. -/
def collarDiffeomorph (n : ℕ) {k : WithTop ℕ∞} :
    Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1))
      (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) (EuclideanHalfSpace (n + 1)) k where
  toEquiv := collarEquiv n
  contMDiff_toFun := by
    rw [chartedSpaceSelf_prod]
    let I := (𝓡 n).prod (𝓡∂ 1)
    let J := 𝓡∂ (n + 1)
    have hcoord : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k
        (collarAmbientEquiv n ∘ I) :=
      (collarAmbientEquiv n).contDiff.contMDiff.comp I.contMDiff
    have hrange : ∀ p, collarAmbientEquiv n (I p) ∈ range J := by
      intro p
      rw [range_modelWithCornersEuclideanHalfSpace]
      dsimp [I]
      rw [collarAmbientEquiv_apply_zero]
      simpa using p.2.2
    refine (J.contMDiffOn_symm.comp_contMDiff hcoord hrange).congr ?_
    intro p
    apply Subtype.ext
    -- Expand the model inverse explicitly so its half-space coercion can be rewritten by its API.
    change collarAmbientEquiv n (p.1, p.2.1) =
      ((𝓡∂ (n + 1)).symm (collarAmbientEquiv n (p.1, p.2.1))).1
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le]
    simpa only [collarAmbientEquiv_apply_zero] using p.2.2
  contMDiff_invFun := by
    rw [chartedSpaceSelf_prod]
    let I := (𝓡 n).prod (𝓡∂ 1)
    let J := 𝓡∂ (n + 1)
    have hcoord : ContMDiff J 𝓘(ℝ,
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) k
        ((collarAmbientEquiv n).symm ∘ J) :=
      (collarAmbientEquiv n).symm.contDiff.contMDiff.comp J.contMDiff
    have hrange : ∀ y, (collarAmbientEquiv n).symm (J y) ∈ range I := by
      intro y
      rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
      refine ⟨mem_range_self _, ?_⟩
      dsimp [J]
      exact collarAmbientEquiv_symm_apply_snd_apply_zero_nonneg n y
    refine (I.contMDiffOn_symm.comp_contMDiff hcoord hrange).congr ?_
    intro y
    apply I.injective
    simp only [Function.comp_apply]
    rw [I.right_inv (hrange y)]
    rw [modelWithCorners_prod_coe]
    rw [modelWithCornersEuclideanHalfSpace_apply]
    rfl

/-- The collar diffeomorphism sends the inward normal coordinate to coordinate zero. -/
@[simp]
theorem collarDiffeomorph_apply_zero (n : ℕ) {k : WithTop ℕ∞}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
    (collarDiffeomorph (k := k) n p).1 0 = p.2.1 0 := by
  exact collarAmbientEquiv_apply_zero n p.1 p.2.1

/-- The inverse collar diffeomorphism recovers the inward normal coordinate at zero. -/
@[simp]
theorem collarDiffeomorph_symm_apply_snd_apply_zero (n : ℕ) {k : WithTop ℕ∞}
    (y : EuclideanHalfSpace (n + 1)) :
    ((collarDiffeomorph (k := k) n).symm y).2.1 0 = y.1 0 := by
  exact collarAmbientEquiv_symm_apply_snd_apply_zero n y.1

end TauCeti.EuclideanHalfSpace
