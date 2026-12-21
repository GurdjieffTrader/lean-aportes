/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.MonotoneExtension` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/MonotoneExtension.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.ArcConstancy
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.ClusterSet
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Monotone

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set Topology

variable {c : ℂ} {r : ℝ} {F : ℂ → ℂ}

/-- **A conformal disc map with a monotone boundary restriction is injective on the circle.**
Suppose `F` is continuous on `closedBall c r`, holomorphic and injective on `ball c r`, and every
point fibre of its restriction to `sphere c r` is preconnected. Then the restriction is injective.

The fibre-interior hypothesis of
`TauCeti.IsJordanCurve.injective_of_isPreconnected_fiber_of_interior_fiber_eq_empty` is exactly
`TauCeti.interior_setOf_eq_eq_empty_of_injOn`, the boundary uniqueness theorem for a conformal map.
-/
theorem injOn_sphere_of_isPreconnected_boundary_fiber (hr : 0 < r)
    (hcont : ContinuousOn F (closedBall c r)) (hdiff : DifferentiableOn ℂ F (ball c r))
    (hinj : InjOn F (ball c r))
    (hpre : ∀ a, IsPreconnected {z : sphere c r | F z = a}) : InjOn F (sphere c r) := by
  have hcontinuous : Continuous (fun z : sphere c r ↦ F z) :=
    hcont.mono sphere_subset_closedBall |>.domRestrict
  have hrestricted : Function.Injective (fun z : sphere c r ↦ F z) :=
    (isJordanCurve_sphere c hr).injective_of_isPreconnected_fiber_of_interior_fiber_eq_empty
      hcontinuous hpre fun a ↦ interior_setOf_eq_eq_empty_of_injOn hr hcont hdiff hinj a
  intro x hx y hy hxy
  have hxy' : (fun z : sphere c r ↦ F z) ⟨x, hx⟩ = (fun z : sphere c r ↦ F z) ⟨y, hy⟩ :=
    hxy
  exact congrArg Subtype.val (hrestricted hxy')

/-- **A conformal disc map with a monotone boundary restriction is injective on the closed
disc.** Boundary injectivity comes from
`TauCeti.injOn_sphere_of_isPreconnected_boundary_fiber`; the interior and boundary images are
disjoint by conformal properness, so `TauCeti.injOn_closure_of_injOn_frontier` gives injectivity on
the closure. -/
theorem injOn_closedBall_of_isPreconnected_boundary_fiber (hr : 0 < r)
    (hcont : ContinuousOn F (closedBall c r)) (hdiff : DifferentiableOn ℂ F (ball c r))
    (hinj : InjOn F (ball c r))
    (hpre : ∀ a, IsPreconnected {z : sphere c r | F z = a}) : InjOn F (closedBall c r) := by
  have hclosure : closure (ball c r) = closedBall c r := closure_ball c hr.ne'
  have hfrontier : frontier (ball c r) = sphere c r := frontier_ball c hr.ne'
  rw [← hclosure]
  refine injOn_closure_of_injOn_frontier isOpen_ball hdiff hinj ?_ (fun _ _ ↦ rfl) ?_
  · simpa only [hclosure] using hcont
  · simpa only [hfrontier] using
      injOn_sphere_of_isPreconnected_boundary_fiber hr hcont hdiff hinj hpre

end TauCeti
