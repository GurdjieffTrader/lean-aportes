/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.GlobalDimension` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/GlobalDimension.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Stacks Project, Section 10.109](https://stacks.math.columbia.edu/tag/00O6), Projective
  dimension: Definition 10.109.10 (00O6) and Lemmas 10.109.12 (065T) and 10.109.13 (00O8).
* M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math. J.
  9 (1955), 67–77, Theorem 1.
 -/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Regular.ProjectiveDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe v v' u

open CategoryTheory

namespace TauCeti

section Ring

variable (R : Type u) [Ring R]

/-- The **global dimension** of a ring `R`: the supremum of the projective dimensions of all
`R`-modules in `ModuleCat.{v} R`. Stacks, Definition 10.109.10 (00O6). -/
@[stacks 00O6]
noncomputable def globalDimension : WithBot ℕ∞ :=
  ⨆ M : ModuleCat.{v} R, projectiveDimension M

variable {R} in
/-- The projective dimension of every module is at most the global dimension of the ring. -/
theorem _root_.ModuleCat.projectiveDimension_le_globalDimension (M : ModuleCat.{v} R) :
    projectiveDimension M ≤ globalDimension.{v} R :=
  le_iSup (fun M : ModuleCat.{v} R ↦ projectiveDimension M) M

/-- The global dimension is at most `n` iff every module has projective dimension at most `n`. -/
theorem globalDimension_le_iff_hasProjectiveDimensionLE (n : ℕ) :
    globalDimension.{v} R ≤ n ↔ ∀ M : ModuleCat.{v} R, HasProjectiveDimensionLE M n := by
  simp [globalDimension, projectiveDimension_le_iff]

end Ring

section CommRing

variable {R : Type u} [CommRing R]

/-- **Localization does not increase the global dimension.** For a submonoid `S` of `R`, the
global dimension of `S⁻¹R` is at most that of `R`. Stacks, Lemma 10.109.13 (00O8). -/
@[stacks 00O8]
theorem _root_.Submonoid.globalDimension_localization_le [Small.{v} R] (S : Submonoid R) :
    globalDimension.{v} (Localization S) ≤ globalDimension.{v} R := by
  refine iSup_le fun N ↦ ?_
  let : Module R N := Module.compHom N (algebraMap R (Localization S))
  have : IsScalarTower R (Localization S) N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := isLocalizedModule_id S N (Localization S)
  let M : ModuleCat.{v} R := ModuleCat.of R N
  let e : M.localizedModule S ≅ N := LinearEquiv.toModuleIso
    ((IsLocalizedModule.linearEquiv S (M.localizedModuleMkLinearMap S)
      (LinearMap.id : N →ₗ[R] N)).extendScalarsOfIsLocalization S (Localization S))
  rw [← projectiveDimension_eq_of_iso e]
  exact (ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule S M).trans
    (ModuleCat.projectiveDimension_le_globalDimension M)

end CommRing

end TauCeti
