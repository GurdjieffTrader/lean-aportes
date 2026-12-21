/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/Topology.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 36, Springer (1998), Proposition 2.2.2.
* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 3.1.
 -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.LocallyClosed

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open MvPolynomial Set

namespace TauCeti

variable {σ τ : Type*}

/-- The locus where the sup distance between two polynomial maps is less than the value of a
polynomial is semialgebraic. -/
theorem isSemialgebraic_setOf_dist_eval_lt [Fintype σ] (p q : σ → MvPolynomial τ ℝ)
    (r : MvPolynomial τ ℝ) :
    IsSemialgebraic
      {z : τ → ℝ | dist (fun i => eval z (p i)) (fun i => eval z (q i)) < eval z r} := by
  convert (isSemialgebraic_eval_pos r).inter (IsSemialgebraic.iInter fun i =>
    (isSemialgebraic_eval_lt (-r) (p i - q i)).inter
      (isSemialgebraic_eval_lt (p i - q i) r)) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, map_neg, map_sub]
  refine ⟨fun h => ?_, fun ⟨hr, h⟩ => ?_⟩
  · have hr : 0 < eval z r := dist_nonneg.trans_lt h
    exact ⟨hr, fun i => abs_lt.1 (by simpa [Real.dist_eq] using (dist_pi_lt_iff hr).1 h i)⟩
  · exact (dist_pi_lt_iff hr).2 fun i => by simpa [Real.dist_eq] using abs_lt.2 (h i)

/-- Taking the interior separately in each fiber of a semialgebraic family preserves
semialgebraicity. The parameters need not have finitely many coordinates. -/
theorem IsSemialgebraic.setOf_mem_interior_fiber [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (hs : IsSemialgebraic s) :
    IsSemialgebraic {z : σ ⊕ τ → ℝ |
      z ∘ Sum.inr ∈ _root_.interior {y : τ → ℝ | Sum.elim (z ∘ Sum.inl) y ∈ s}} := by
  cases nonempty_fintype τ
  -- Encode a parameter, a center, a radius and a test point, in that order.
  let p : σ ⊕ τ → ((σ ⊕ τ) ⊕ Unit) ⊕ τ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  let B : Set (((σ ⊕ τ) ⊕ Unit) ⊕ τ → ℝ) :=
    {z | dist (fun i ↦ eval z (X (.inr i)))
      (fun i ↦ eval z (X (.inl (.inl (.inr i))))) < eval z (X (.inl (.inr ())))}
  have hB : IsSemialgebraic B := isSemialgebraic_setOf_dist_eval_lt _ _ _
  have h := ((isSemialgebraic_eval_pos (X (.inr ()))).inter
    (hB.compl.union (hs.preimage_comp p)).setOf_forall_sumElim).setOf_exists_sumElim
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff,
    subset_def, Metric.mem_ball, mem_inter_iff, mem_compl_iff, mem_union, mem_preimage,
    B, p, eval_X, Sum.comp_elim, Sum.elim_comp_inr, ← imp_iff_not_or]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨fun _ ↦ r, hr, h⟩, fun ⟨r, hr, h⟩ ↦ ⟨r (), hr, h⟩⟩

/-- The parameters whose fiber has nonempty interior form a semialgebraic set. -/
theorem IsSemialgebraic.setOf_fiber_interior_nonempty [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (hs : IsSemialgebraic s) :
    IsSemialgebraic {x : σ → ℝ | (_root_.interior {y : τ → ℝ | Sum.elim x y ∈ s}).Nonempty} := by
  simpa only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, ← nonempty_def] using
    hs.setOf_mem_interior_fiber.setOf_exists_sumElim

end TauCeti
