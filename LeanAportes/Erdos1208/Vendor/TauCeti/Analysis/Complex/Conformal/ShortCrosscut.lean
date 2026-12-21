/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.ShortCrosscut` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/ShortCrosscut.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, §2.2 (the length–area method, Wolff's
  lemma and crosscuts).
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Crosscut.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.LengthArea
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Metric

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Complex MeasureTheory Metric Set
open scoped ENNReal Real

variable {f : ℂ → ℂ} {c ζ : ℂ} {r ρ : ℝ}

/-- **The chord bound on `ball c r ∩ sphere ζ ρ`.** For `f` holomorphic on `ball c r` and an
arbitrary centre `ζ`, any two points of `ball c r ∩ sphere ζ ρ` have images at distance at most
`TauCeti.circleImageLength f (ball c r) ζ ρ`.

The two points are `circleMap ζ ρ (α + t₁)` and `circleMap ζ ρ (α + t₂)` for angles
`t₁, t₂ ∈ [-π, π]` off the direction `α = arg (c - ζ)` of the centre of the disc; the arc of angles
between them stays in the disc by `TauCeti.circleMap_mem_ball_of_mem_Icc`, so
`TauCeti.ofReal_dist_le_circleImageLength` applies to it with `s = U = ball c r`.

The centre `ζ` of the cutting circle is unrestricted: `ball c r ∩ sphere ζ ρ` is an arc of angles
wherever `ζ` lies, so the bound is not confined to the circular crosscuts at a boundary point
`ζ ∈ sphere c r` that the Carathéodory correspondence cuts with. The radius `ρ` is unrestricted
too, the hypotheses forcing `0 ≤ ρ`: a negative radius leaves `sphere ζ ρ` empty, and `ρ = 0`
leaves it the single point `ζ`, so in both degenerate cases `z = w` and the chord is `0`. -/
theorem ofReal_dist_le_circleImageLength_of_mem_ball_inter_sphere
    (hf : DifferentiableOn ℂ f (ball c r)) {z w : ℂ} (hz : z ∈ ball c r ∩ sphere ζ ρ)
    (hw : w ∈ ball c r ∩ sphere ζ ρ) :
    ENNReal.ofReal (dist (f z) (f w)) ≤ circleImageLength f (ball c r) ζ ρ := by
  rcases (nonneg_of_mem_sphere hz.2).eq_or_lt with hρ | hρ
  · -- a circle of radius zero: both points are its centre
    have hzζ : z = ζ := by simpa [← hρ] using hz.2
    have hwζ : w = ζ := by simpa [← hρ] using hw.2
    simp [hzζ, hwζ]
  -- it suffices to treat a pair of angles in increasing order
  suffices h : ∀ z' w' : ℂ, z' ∈ ball c r ∩ sphere ζ ρ → w' ∈ ball c r ∩ sphere ζ ρ →
      ∀ t₁ ∈ Icc (-π) π, ∀ t₂ ∈ Icc (-π) π, t₁ ≤ t₂ →
      circleMap ζ ρ ((c - ζ).arg + t₁) = z' → circleMap ζ ρ ((c - ζ).arg + t₂) = w' →
      ENNReal.ofReal (dist (f z') (f w')) ≤ circleImageLength f (ball c r) ζ ρ by
    obtain ⟨t₁, ht₁, hz'⟩ := exists_mem_Icc_circleMap_eq (c - ζ).arg hz.2
    obtain ⟨t₂, ht₂, hw'⟩ := exists_mem_Icc_circleMap_eq (c - ζ).arg hw.2
    rcases le_total t₁ t₂ with hle | hle
    · exact h z w hz hw t₁ ht₁ t₂ ht₂ hle hz' hw'
    · rw [dist_comm]
      exact h w z hw hz t₂ ht₂ t₁ ht₁ hle hw' hz'
  rintro z' w' hz' hw' t₁ ht₁ t₂ ht₂ hle rfl rfl
  have harc : ∀ θ ∈ Icc ((c - ζ).arg + t₁) ((c - ζ).arg + t₂), circleMap ζ ρ θ ∈ ball c r :=
    fun θ hθ =>
      circleMap_mem_ball_of_mem_Icc hρ.le (by rw [add_sub_cancel_left]; exact ht₁.1)
        (by rw [add_sub_cancel_left]; exact ht₂.2) hθ hz'.1 hw'.1
  exact ofReal_dist_le_circleImageLength isOpen_ball hf ζ hρ (by linarith) harc harc

/-- **The image of `ball c r ∩ sphere ζ ρ` is no wider than its length.** A bound `ε` on
`TauCeti.circleImageLength f (ball c r) ζ ρ` bounds the diameter of the image of
`ball c r ∩ sphere ζ ρ`, by the chord bound
`TauCeti.ofReal_dist_le_circleImageLength_of_mem_ball_inter_sphere`, from which it inherits its
indifference to the centre and the radius of the cutting circle. -/
theorem diam_image_ball_inter_sphere_le
    (hf : DifferentiableOn ℂ f (ball c r)) {ε : ℝ} (hε : 0 ≤ ε)
    (hlen : circleImageLength f (ball c r) ζ ρ ≤ ENNReal.ofReal ε) :
    diam (f '' (ball c r ∩ sphere ζ ρ)) ≤ ε := by
  refine diam_le_of_forall_dist_le hε ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp
    ((ofReal_dist_le_circleImageLength_of_mem_ball_inter_sphere hf hz hw).trans hlen)

/-- **An image of finite length is bounded.** The chord bound
`TauCeti.ofReal_dist_le_circleImageLength_of_mem_ball_inter_sphere` keeps every pair of points of
`f '' (ball c r ∩ sphere ζ ρ)` within the finite number
`(TauCeti.circleImageLength f (ball c r) ζ ρ).toReal` of each other.

This is what makes `Metric.diam (f '' (ball c r ∩ sphere ζ ρ))` a bound on the distances inside
that image rather than the junk value `0` that an unbounded set carries; it is the disc counterpart
of `TauCeti.isBounded_image_circleMap_image_Ioo_of_lintegral_ne_top`, stated against the
intersection rather than against an arc of angles. -/
theorem isBounded_image_ball_inter_sphere_of_circleImageLength_ne_top
    (hf : DifferentiableOn ℂ f (ball c r))
    (hfin : circleImageLength f (ball c r) ζ ρ ≠ ⊤) :
    IsBounded (f '' (ball c r ∩ sphere ζ ρ)) := by
  rw [isBounded_iff]
  refine ⟨(circleImageLength f (ball c r) ζ ρ).toReal, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (ofReal_dist_le_circleImageLength_of_mem_ball_inter_sphere hf hz hw)

/-- **A holomorphic map of finite Dirichlet integral has short images of small circle
intersections, together with the length witness that produced the bound.** For `f` holomorphic on
`ball c r` with finite Dirichlet integral and an arbitrary `ζ`, every tolerance `ε > 0` and every
bound `R > 0` admit a radius `ρ < R` at which `circleImageLength f (ball c r) ζ ρ` is finite, the
image of `ball c r ∩ sphere ζ ρ` has diameter at most `ε`, and that image is bounded.

`TauCeti.exists_diam_image_ball_inter_sphere_le_of_lintegral_ne_top` is the diameter conjunct
alone. Callers that go on to talk about the crosscut itself need the finite length as well --
the endpoint-limit and Jordan-closing theorems both take it -- and boundedness follows from it,
so all three are returned here rather than reconstructed at each call site. A caller wanting a
genuine circular crosscut applies this at `dist ζ c = r` with `R := min R (2 * r)`. -/
theorem exists_diam_image_ball_inter_sphere_le_and_circleImageLength_ne_top
    (hf : DifferentiableOn ℂ f (ball c r))
    (hfin : ∫⁻ z in ball c r, ‖deriv f z‖ₑ ^ 2 ≠ ⊤) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 < R) :
    ∃ ρ ∈ Ioo 0 R, circleImageLength f (ball c r) ζ ρ ≠ ⊤ ∧
      diam (f '' (ball c r ∩ sphere ζ ρ)) ≤ ε ∧
      IsBounded (f '' (ball c r ∩ sphere ζ ρ)) := by
  obtain ⟨ρ, hρmem, hlen⟩ :=
    exists_circleImageLength_lt_of_lintegral_ne_top (s := ball c r) f ζ hfin
      (ENNReal.ofReal_pos.mpr hε).ne' hR
  have hfin' : circleImageLength f (ball c r) ζ ρ ≠ ⊤ := (hlen.trans ENNReal.ofReal_lt_top).ne
  exact ⟨ρ, hρmem, hfin', diam_image_ball_inter_sphere_le hf hε.le hlen.le,
    isBounded_image_ball_inter_sphere_of_circleImageLength_ne_top hf hfin'⟩

end TauCeti
