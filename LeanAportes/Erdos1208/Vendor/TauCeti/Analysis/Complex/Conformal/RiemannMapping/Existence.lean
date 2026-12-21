/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/RiemannMapping/Existence.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* B. Riemann, *Grundlagen für eine allgemeine Theorie der Functionen einer veränderlichen complexen
  Grösse* (1851).
* L. Ahlfors, *Complex Analysis*, Ch. 6 §1.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., Theorems 14.8 and 13.11.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Koebe
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.Connected
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Biholomorph
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Inverse.Function

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Set Metric

/-- **The Riemann mapping theorem for domains with holomorphic square roots.** A connected open
proper subset `Ω` of `ℂ` on which every nowhere-zero holomorphic function has a holomorphic square
root admits a holomorphic bijection onto the open unit disc, with nonvanishing derivative
throughout `Ω`.

The square roots are all that the Koebe argument needs of `Ω`; simply connected open sets have them
(`IsSimplyConnected.hasHolomorphicSquareRoots`), which gives `TauCeti.riemannMapping`. -/
theorem riemannMapping_of_hasHolomorphicSquareRoots {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩs : HasHolomorphicSquareRoots Ω) (hΩ : Ω ≠ univ) :
    ∃ f : ℂ → ℂ, BijOn f Ω (ball 0 1) ∧ DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, deriv f z ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
  obtain ⟨g, hg, hmax⟩ :=
    exists_isMaxOn_norm_deriv_of_hasHolomorphicSquareRoots hΩs hΩo hΩc.isPreconnected hΩ hz₀
  exact ⟨g, ⟨hg.mapsTo, hg.injOn, surjOn_ball_of_isMaxOn hΩo hΩs hz₀ hg hmax⟩,
    hg.differentiableOn, fun z hz => hg.deriv_ne_zero hΩo hz⟩

/-- **A domain with holomorphic square roots is simply connected.** If `Ω ⊆ ℂ` is open and
connected, and every nowhere-zero holomorphic function on `Ω` has a holomorphic square root, then
`Ω` is simply connected.

Either `Ω = ℂ`, which is convex, or `Ω` is homeomorphic to the unit disc by
`TauCeti.riemannMapping_of_hasHolomorphicSquareRoots`. -/
theorem HasHolomorphicSquareRoots.isSimplyConnected {Ω : Set ℂ} (hΩs : HasHolomorphicSquareRoots Ω)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) : IsSimplyConnected Ω := by
  by_cases hΩ : Ω = univ
  · subst hΩ
    exact (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨f, hbij, hfd, -⟩ := riemannMapping_of_hasHolomorphicSquareRoots hΩo hΩc hΩs hΩ
  have : ContractibleSpace (ball (0 : ℂ) 1) := contractibleSpace_ball one_pos
  exact (hfd.toHomeomorphOfBijOn hΩo hbij).toHomotopyEquiv.simplyConnectedSpace

end TauCeti
