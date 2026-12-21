/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.Manifold.Boundary.Collar.Local` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/Manifold/Boundary/Collar/Local.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Theorem 6.1 (the collar
  neighbourhood theorem, whose local half is proved here).
* J. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.25.
 -/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.Manifold.Boundary.Model
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.Manifold.Boundary.Collar.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open Function Set Topology WithLp

open scoped Manifold ContDiff

namespace TauCeti

namespace EuclideanHalfSpace

/-- The inward normal ray of the one-dimensional half-space model: the point of
`EuclideanHalfSpace 1` at normal distance `r` from the boundary, for `r ≤ 0` the origin.

Truncating at `0` is what makes the ray a globally defined continuous map on `ℝ`; it is used
only for `0 ≤ r`, where `normalRay_normalCoord` inverts it. -/
def normalRay (r : ℝ) : EuclideanHalfSpace 1 := ⟨toLp 2 fun _ ↦ max r 0, le_max_right r 0⟩

/-- The normal coordinate of a point of the normal ray. -/
@[simp]
theorem normalRay_coe_apply (r : ℝ) : (normalRay r).1 0 = max r 0 := (rfl)

/-- The origin of the one-dimensional half-space model has vanishing normal coordinate. -/
@[simp]
theorem val_zero_apply : (0 : EuclideanHalfSpace 1).1 0 = 0 := (rfl)

/-- The normal ray starts at the origin. -/
@[simp]
theorem normalRay_zero : normalRay 0 = 0 := by
  refine EuclideanHalfSpace.ext _ _ ?_
  ext i
  rw [Subsingleton.elim i 0]
  simp [normalRay]

/-- The normal ray parametrizes the one-dimensional half-space model by its normal coordinate. -/
@[simp]
theorem normalRay_normalCoord (t : EuclideanHalfSpace 1) : normalRay (t.1 0) = t := by
  refine EuclideanHalfSpace.ext _ _ ?_
  ext i
  rw [Subsingleton.elim i 0]
  simp [normalRay, max_eq_left t.2]

/-- The normal ray is continuous. -/
theorem continuous_normalRay : Continuous normalRay := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- A point of the one-dimensional half-space model vanishes exactly when its normal coordinate
does. -/
@[simp]
theorem eq_zero_iff {t : EuclideanHalfSpace 1} : t = 0 ↔ t.1 0 = 0 := by
  refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ?_⟩
  rw [← normalRay_normalCoord t, h, normalRay_zero]

/-- The initial segment `[0, ε)` of the one-dimensional half-space model: the points whose normal
coordinate is smaller than `ε`. It is empty for `ε ≤ 0`, and is the model factor of the collar
boxes below. -/
def normalIio (ε : ℝ) : Set (EuclideanHalfSpace 1) := {t | t.1 0 < ε}

/-- Membership in the initial segment is one inequality on the normal coordinate. -/
@[simp]
theorem mem_normalIio {ε : ℝ} {t : EuclideanHalfSpace 1} : t ∈ normalIio ε ↔ t.1 0 < ε := (Iff.rfl)

/-- The initial segments are open, being sublevel sets of the continuous normal coordinate. -/
theorem isOpen_normalIio (ε : ℝ) : IsOpen (normalIio ε) := by
  have : Continuous fun t : EuclideanHalfSpace 1 ↦ t.1 0 := by fun_prop
  exact isOpen_Iio.preimage this

/-- **The initial segment `[0, ε)` of the one-dimensional half-space model is the real interval
`[0, ε)`**, by the normal coordinate. It is the identification through which a local collar reads
as a product with a half-open interval. -/
def homeomorphNormalIio (ε : ℝ) : ↥(normalIio ε) ≃ₜ ↥(Set.Ico (0 : ℝ) ε) where
  toEquiv :=
    { toFun := fun t ↦ ⟨t.1.1 0, t.1.2, mem_normalIio.1 t.2⟩
      invFun := fun r ↦ ⟨normalRay r.1, by
        rw [mem_normalIio, normalRay_coe_apply, max_eq_left r.2.1]
        exact r.2.2⟩
      left_inv := fun t ↦ Subtype.ext (normalRay_normalCoord t.1)
      right_inv := fun r ↦ Subtype.ext (by
        have hr : (normalRay r.1).1 0 = r.1 := by
          rw [normalRay_coe_apply, max_eq_left r.2.1]
        exact hr) }
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_normalRay.comp continuous_subtype_val).subtype_mk _

/-- The interval identification is the normal coordinate. -/
@[simp]
theorem coe_homeomorphNormalIio {ε : ℝ} (t : ↥(normalIio ε)) :
    (homeomorphNormalIio ε t : ℝ) = t.1.1 0 := (rfl)

/-- The open embedding `t ↦ eᵗ` of the real line onto the open part `(0, ∞)` of the
one-dimensional half-space. -/
private def expRay (t : ℝ) : EuclideanHalfSpace 1 := normalRay (Real.exp t)

private theorem expRay_coe_apply (t : ℝ) : (expRay t).1 0 = Real.exp t := by
  simp [expRay, (Real.exp_pos t).le]

private theorem range_expRay : range expRay = {s | 0 < s.1 0} := by
  ext s
  refine ⟨?_, fun hs => ⟨Real.log (s.1 0), ?_⟩⟩
  · rintro ⟨t, rfl⟩
    simpa [expRay_coe_apply] using Real.exp_pos t
  · rw [expRay, Real.exp_log hs, normalRay_normalCoord]

private theorem isOpenEmbedding_expRay : IsOpenEmbedding expRay := by
  have hcoord : Continuous fun s : EuclideanHalfSpace 1 => s.1 0 := by fun_prop
  have hcomp : (fun s : EuclideanHalfSpace 1 => s.1 0) ∘ expRay = Real.exp :=
    funext expRay_coe_apply
  refine ⟨IsEmbedding.of_comp (continuous_normalRay.comp Real.continuous_exp) hcoord
    (hcomp ▸ Real.isOpenEmbedding_exp.isEmbedding), ?_⟩
  rw [range_expRay]
  exact isOpen_lt continuous_const hcoord

/-- A homeomorphism of `ℝⁿ⁺¹` onto the open half-space `{x | 0 < x 0}`, exponentiating the zeroth
coordinate and keeping the others. Composing the charts of a boundaryless manifold with it gives
charts in the half-space model whose points are all interior points. -/
def interiorEmbedding (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanHalfSpace (n + 1) :=
  collarDiffeomorph (k := ⊤) n
    (Prod.map id expRay ((euclideanHalfSpaceBoundaryNormalEquiv n).symm v))

/-- The zeroth coordinate of `interiorEmbedding` is the exponential of the zeroth coordinate. -/
@[simp]
theorem interiorEmbedding_coe_apply_zero (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (interiorEmbedding n v).1 0 = Real.exp (v 0) := by
  rw [interiorEmbedding, collarDiffeomorph_apply_zero, Prod.map_snd, expRay_coe_apply,
    euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd]

/-- `interiorEmbedding` is an open embedding, with image the open half-space
(`TauCeti.EuclideanHalfSpace.range_interiorEmbedding`). -/
theorem isOpenEmbedding_interiorEmbedding (n : ℕ) :
    IsOpenEmbedding (interiorEmbedding n) :=
  (collarDiffeomorph (k := ⊤) n).toHomeomorph.isOpenEmbedding.comp <|
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_expRay).comp
      (euclideanHalfSpaceBoundaryNormalEquiv n).symm.toHomeomorph.isOpenEmbedding

/-- The image of `interiorEmbedding` is the open half-space, the interior of the model. -/
theorem range_interiorEmbedding (n : ℕ) :
    range (interiorEmbedding n) = {y | 0 < y.1 0} := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨v, rfl⟩
    rw [mem_ofPred_eq, interiorEmbedding_coe_apply_zero]
    exact Real.exp_pos _
  · refine ⟨euclideanHalfSpaceBoundaryNormalEquiv n
      (((collarDiffeomorph (k := ⊤) n).symm y).1, Real.log (y.1 0)), ?_⟩
    rw [interiorEmbedding, ContinuousLinearEquiv.symm_apply_apply, Prod.map_apply, id_eq]
    conv_rhs => rw [← (collarDiffeomorph (k := ⊤) n).apply_symm_apply y]
    refine congrArg _ (Prod.ext rfl ?_)
    rw [expRay, Real.exp_log hy, ← collarDiffeomorph_symm_apply_snd_apply_zero (k := ⊤),
      normalRay_normalCoord]

end EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

namespace IsProductCollarChart

variable {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1)}
  {V : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}

end IsProductCollarChart

variable [IsManifold (𝓡∂ (n + 1)) k M]

end TauCeti
