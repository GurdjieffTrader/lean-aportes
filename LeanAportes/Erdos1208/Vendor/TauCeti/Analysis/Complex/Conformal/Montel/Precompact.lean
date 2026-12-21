/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Montel.Precompact` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Montel/Precompact.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* L. Ahlfors, *Complex Analysis*, Ch. 5 §5.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. VII §2.
* The Montel equicontinuity result in the Riemann mapping development
  [mathlib4#33505](https://github.com/leanprover-community/mathlib4/pull/33505).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.NormalFamilies
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ContinuousMap.Ascoli

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Complex Metric Filter Topology Set

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set ℂ} {F : ι → ℂ → E}
  {f : ι → C(Ω, E)}

/-- **Montel's theorem, relative-compactness form.** A locally bounded family of holomorphic
maps of an open set `Ω ⊆ ℂ` into a proper complex normed space `E` restricts to a relatively
compact family in the space `C(↥Ω, E)` of continuous maps with the compact-open topology.

The sequential selection theorem `TauCeti.montel` follows from this compactness result.
Properness of `E` is essential: a bounded family of constant maps can fail to be relatively
compact in an infinite-dimensional target. -/
theorem isCompact_closure_range_of_isLocallyBoundedOn [ProperSpace E] (hΩ : IsOpen Ω)
    (hF : ∀ i, DifferentiableOn ℂ (F i) Ω) (hb : IsLocallyBoundedOn F Ω)
    (hf : ∀ i, ⇑(f i) = Ω.domRestrict (F i)) :
    IsCompact (closure (Set.range f)) := by
  have heq : Equicontinuous fun i => (f i : Ω → E) := by
    rw [funext hf]
    exact (equicontinuous_restrict_iff F).mpr (hb.equicontinuousOn hΩ hF)
  -- Arzelà–Ascoli in the compact-open topology: equicontinuity comes from Cauchy's estimate and
  -- pointwise relative compactness from local boundedness.
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun x => ?_
  obtain ⟨C, hC⟩ := hb.exists_forall_norm_le x.2
  refine ⟨closedBall 0 C, isCompact_closedBall _ _, fun i => ?_⟩
  simpa [hf i, mem_closedBall, dist_zero_right] using hC i

end TauCeti
