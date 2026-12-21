/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/ImageSimplyConnected.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* L. Ahlfors, *Complex Analysis*, Ch. 4 §3.4 (the open mapping theorem).
 -/
module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Set Filter Topology

variable {Ω : Set ℂ} {g : ℂ → ℂ}

/-- **The image of an open set under an injective holomorphic map is open.** No connectivity
hypothesis on `Ω` is needed. -/
theorem isOpen_image_of_differentiableOn_of_injOn (hΩo : IsOpen Ω)
    (hgd : DifferentiableOn ℂ g Ω) (hgi : InjOn g Ω) : IsOpen (g '' Ω) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have hΩz : Ω ∈ 𝓝 z := hΩo.mem_nhds hz
  rcases (hgd.analyticAt hΩz).eventually_constant_or_nhds_le_map_nhds with hconst | hle
  · -- `g` cannot be constant near `z`: injectivity would make `z` an isolated point of `ℂ`.
    obtain ⟨w, ⟨hgw, hw⟩, hwz⟩ := ((hconst.and hΩz).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := {z}ᶜ)) |>.exists
    exact absurd (hgi hw hz hgw) hwz
  · exact hle (image_mem_map hΩz)

/-- Restricted to its open domain, an injective holomorphic map is an open embedding into `ℂ`. -/
theorem isOpenEmbedding_domRestrict_of_differentiableOn_of_injOn (hΩo : IsOpen Ω)
    (hgd : DifferentiableOn ℂ g Ω) (hgi : InjOn g Ω) : IsOpenEmbedding (Ω.domRestrict g) := by
  refine .of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp hgd.continuousOn) (injOn_iff_injective.mp hgi) ?_
  intro V hV
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  rw [image_domRestrict]
  exact isOpen_image_of_differentiableOn_of_injOn (hW.inter hΩo) (hgd.mono inter_subset_right)
    (hgi.mono inter_subset_right)

end TauCeti
