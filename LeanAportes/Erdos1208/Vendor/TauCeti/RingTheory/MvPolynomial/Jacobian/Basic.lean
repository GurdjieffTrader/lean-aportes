/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.MvPolynomial.Jacobian.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/MvPolynomial/Jacobian/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* W. Fulton, *Algebraic Curves*, Chapter 5, Section 1, for the single-equation chart criterion
  that the chart comparison here extends to families.
* J. Harris, *Algebraic Geometry: A First Course*, Lecture 14, for the projective Jacobian
  criterion.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open MvPolynomial Matrix

variable {R σ ι : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The Jacobian matrix of a family of polynomials `p` at a point `v`: its `(i, j)` entry is the
partial derivative of `p i` in the variable `X_j`, evaluated at `v`. For homogeneous `p` and
`v ≠ 0` this is the cone Jacobian of the projective zero locus of `p`. -/
noncomputable def jacobiMatrixAt (p : ι → MvPolynomial σ R) (v : σ → R) : Matrix ι σ R :=
  Matrix.of fun i j ↦ eval v (pderiv j (p i))

@[simp]
theorem jacobiMatrixAt_apply (p : ι → MvPolynomial σ R) (v : σ → R) (i : ι) (j : σ) :
    jacobiMatrixAt p v i j = eval v (pderiv j (p i)) := (rfl)

end CommSemiring

section CommRing

variable [CommRing R]

end CommRing

section Field

variable {K : Type*} [Field K]

end Field

end TauCeti
