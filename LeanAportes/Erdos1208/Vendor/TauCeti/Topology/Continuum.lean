/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Continuum` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Continuum.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster Sets*, Ch. 1.
* K. Kuratowski, *Topology II*, §47.
 -/
module

public import Mathlib.Topology.Connected.Clopen

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {t : ι → Set X}

/-- **A directed intersection of compact preconnected sets is preconnected.** The family `t` is
indexed by a nonempty type and directed downwards: any two members contain a third.

Both hypotheses on the family are needed; see the module docstring for the two counterexamples. -/
theorem isPreconnected_iInter_of_directed [T2Space X] [Nonempty ι] (htd : Directed (· ⊇ ·) t)
    (htc : ∀ i, IsCompact (t i)) (htp : ∀ i, IsPreconnected (t i)) :
    IsPreconnected (⋂ i, t i) := by
  have hCcl : IsClosed (⋂ i, t i) := isClosed_iInter fun i => (htc i).isClosed
  have hCco : IsCompact (⋂ i, t i) :=
    (htc (Classical.arbitrary ι)).of_isClosed_subset hCcl (iInter_subset _ _)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hCcl]
  intro u v hu hv hCuv huv
  -- Separate the two compact halves `C ∩ u` and `C ∩ v` by disjoint open sets `U` and `V`.
  obtain ⟨U, V, hU, hV, hCU, hCV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hCco.inter_right hu) (hCco.inter_right hv)
      (huv.mono inter_subset_right inter_subset_right)
  have hCUV : (⋂ i, t i) ⊆ U ∪ V := fun x hx =>
    (hCuv hx).imp (fun hxu => hCU ⟨hx, hxu⟩) fun hxv => hCV ⟨hx, hxv⟩
  -- One member `t i` is already covered by `U ∪ V`; being preconnected, it lies in `U` or in `V`,
  -- and then so does the intersection, which therefore misses `v` or `u` respectively.
  obtain ⟨i, hi⟩ :=
    exists_subset_nhds_of_isCompact htd htc ((hU.union hV).mem_nhdsSet.mpr hCUV)
  rcases (htp i).subset_or_subset hU hV hUV hi with h | h
  · exact .inl fun x hx => (hCuv hx).resolve_right fun hxv =>
      disjoint_left.mp hUV (h (iInter_subset t i hx)) (hCV ⟨hx, hxv⟩)
  · exact .inr fun x hx => (hCuv hx).resolve_left fun hxu =>
      disjoint_left.mp hUV (hCU ⟨hx, hxu⟩) (h (iInter_subset t i hx))

end TauCeti
