/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Jordan/Schoenflies.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. Schoenflies, *Beiträge zur Theorie der Punktmengen. III*, Math. Ann. 62 (1906), 286–328.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Chapter 2, for
  Carathéodory's theorem, from which the Schoenflies theorem follows.
* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer GTM 47 (1977), for the
  Schoenflies theorem in the plane.
 -/
module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Sphere.Puncture
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import Mathlib.Topology.Compactification.OnePoint.Sphere
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import LeanAportes.Erdos1208.Vendor.TauCeti.Logic.Equiv.Set
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Homeomorph.Piecewise

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Metric Set

namespace TauCeti

variable {C : Set ℂ} {p : ℂ}

/-- **The Schoenflies theorem, centred at a point of the inside.** For a Jordan curve `C ⊆ ℂ` and a
point `p` of its inside `filledHull C \ C`, there is a homeomorphism `e` of `ℂ` with `e 0 = p`
carrying the unit circle onto `C`, the open unit disc onto the inside of `C`, and the closed unit
disc onto `filledHull C`. -/
theorem IsJordanCurve.exists_homeomorph_image_sphere_of_mem (hC : IsJordanCurve C)
    (hp : p ∈ filledHull C \ C) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = p ∧ e '' sphere 0 1 = C ∧ e '' ball 0 1 = filledHull C \ C ∧
      e '' closedBall 0 1 = filledHull C := by
  obtain ⟨g, hgc, -, hgb, hgs, hg0, e₁, he₁⟩ := hC.exists_homeomorph_closedBall_filledHull hp
  obtain ⟨h, hhc, -, hhb, hhs, hht, -⟩ := hC.exists_homeomorph_compl_ball_compl_filledHull_sdiff
  have hg : BijOn g (closedBall 0 1) (filledHull C) := Equiv.bijOn_of_coe_eq e₁.toEquiv he₁
  have hsph : sphere (0 : ℂ) 1 ⊆ (ball 0 1)ᶜ := fun z hz => by
    simp [mem_sphere_zero_iff_norm.1 hz]
  /- The circle homeomorphism `σ = h⁻¹ ∘ g` comparing the two parametrizations of `C`. -/
  let Φg : sphere (0 : ℂ) 1 ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := hgs.equiv g)
    ((hgc.mono sphere_subset_closedBall).mapsToRestrict hgs.mapsTo)
  let Φh : sphere (0 : ℂ) 1 ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := hhs.equiv h)
    ((hhc.mono hsph).mapsToRestrict hhs.mapsTo)
  let σ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := Φg.trans Φh.symm
  have hσ (u : sphere (0 : ℂ) 1) : h (σ u) = g u := by
    have : Φh (σ u) = Φg u := Φh.apply_symm_apply (Φg u)
    exact congrArg Subtype.val this
  /- Its cone `R` is a norm-preserving homeomorphism of `ℂ`, which on the circle is `σ`. -/
  let R : ℂ ≃ₜ ℂ := σ.sphereCone
  have hagree : EqOn g (h ∘ R) (sphere 0 1) := fun z hz => by
    have : R z = σ ⟨z, hz⟩ := σ.sphereCone_apply_coe ⟨z, hz⟩
    rw [comp_apply, this, hσ]
  /- Gluing `g` on the closed disc with `h ∘ R` on the closed exterior. -/
  have hRc : MapsTo R (ball 0 1)ᶜ (ball 0 1)ᶜ := fun z hz => by simpa [R] using hz
  obtain ⟨e, heg, -⟩ := exists_homeomorph_of_bijOn_closedBall_compl hgc hg
    (hhc.comp R.continuous.continuousOn hRc)
    (hhb.comp ((σ.bijOn_sphereCone_closedBall 1).compl R.bijective)) hagree
    (hht.comp σ.tendsto_sphereCone_cobounded)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [heg (mem_closedBall_self zero_le_one), hg0]
  · rw [(heg.mono sphere_subset_closedBall).image_eq, hgs.image_eq]
  · rw [(heg.mono ball_subset_closedBall).image_eq, hgb.image_eq]
  · rw [heg.image_eq, hg.image_eq]

/-- **The Schoenflies theorem.** For every Jordan curve `C ⊆ ℂ` there is a homeomorphism of `ℂ`
carrying the unit circle onto `C`, the open unit disc onto the inside `filledHull C \ C` of `C`, and
the closed unit disc onto `filledHull C`. -/
theorem IsJordanCurve.exists_homeomorph_image_sphere (hC : IsJordanCurve C) :
    ∃ e : ℂ ≃ₜ ℂ, e '' sphere 0 1 = C ∧ e '' ball 0 1 = filledHull C \ C ∧
      e '' closedBall 0 1 = filledHull C := by
  obtain ⟨p, hp⟩ := hC.nonempty_filledHull_sdiff
  obtain ⟨e, -, he⟩ := hC.exists_homeomorph_image_sphere_of_mem hp
  exact ⟨e, he⟩

section Sphere

open scoped InnerProductSpace

open Module OnePoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 3)]

end Sphere

end TauCeti
