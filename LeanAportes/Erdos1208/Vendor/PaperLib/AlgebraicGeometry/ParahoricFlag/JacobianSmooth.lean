/- Adapted for LeanAportes: the declarations of `PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/AlgebraicGeometry/ParahoricFlag/JacobianSmooth.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Smooth.Jacobian
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Unramified.LocalRing
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Fiber
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.CotangentBaseChange
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

set_option maxSynthPendingDepth 3

public section

namespace AlgebraicGeometry.Parahoric

open MvPolynomial

universe u

variable {k : Type u} [Field k]

section JacobianMinor

/-- The `c × c` Jacobian determinant of `fs : Fin c → k[Y₀, …, Y_{M-1}]` with respect to the
columns indexed by `col : Fin c ↪ Fin M`. -/
noncomputable def jacobianMinor {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) : MvPolynomial (Fin M) k :=
  (Matrix.of fun i j => pderiv (col i) (fs j)).det

theorem jacobianMinor_def {M c : ℕ} (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) :
    jacobianMinor fs col = (Matrix.of fun i j => pderiv (col i) (fs j)).det :=
  (rfl)

/-- Partial differentiation does not increase total degree. -/
theorem totalDegree_pderiv_le {M : ℕ} (j : Fin M) (f : MvPolynomial (Fin M) k) :
    (pderiv j f).totalDegree ≤ f.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hne : (pderiv j f).coeff s ≠ 0 := mem_support_iff.mp hs
  rw [coeff_pderiv] at hne
  have hsupp : s + Finsupp.single j 1 ∈ f.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, zero_mul] at hne
    exact hne rfl
  have hle := le_totalDegree hsupp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

end JacobianMinor

section DehomogAndCharP

end DehomogAndCharP

section CountingLemmas

end CountingLemmas

section LocalizationCounting

end LocalizationCounting

end AlgebraicGeometry.Parahoric
