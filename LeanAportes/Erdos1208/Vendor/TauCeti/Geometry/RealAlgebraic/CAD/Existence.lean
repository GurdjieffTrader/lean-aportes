/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.CAD.Existence` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/CAD/Existence.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 and Chapter 11 (cylindrical decomposition).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Projection.Delineability
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set MvPolynomial
open scoped Polynomial

namespace TauCeti

variable {n : ℕ}

/-- **Existence of adapted cylindrical algebraic decompositions.** For every finite set `F` of
real polynomials in `n` variables there is a cylindrical algebraic decomposition of `ℝ ^ n` on
each cell of which every member of `F` is sign-invariant. -/
theorem exists_isCAD_signInvariant (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞, IsCAD n 𝒞 ∧ ∀ f ∈ F, ∀ E ∈ 𝒞, SignInvariant (fun x ↦ eval x f) E := by
  induction n with
  | zero =>
    exact ⟨{univ}, .zero, fun f _ E hE ↦ by
      rw [mem_singleton_iff.1 hE]
      exact subsingleton_of_subsingleton.signInvariant⟩
  | succ n ih =>
    classical
    let G := F.image (finSuccEquiv ℝ n)
    have hFG {f} (hf : f ∈ F) : finSuccEquiv ℝ n f ∈ G :=
      Finset.mem_image_of_mem _ hf
    obtain ⟨𝒟, h𝒟, hproj⟩ := ih G.collinsProjection
    -- over each base cell, the stack of a delineation of the fibers of `G`
    obtain ⟨𝒞, h𝒞, -, hsign⟩ := h𝒟.exists_succ_of_forall_exists_stack
      (fun E ↦ ∀ f ∈ F, SignInvariant (fun y ↦ eval y f) E) fun C hC ↦ by
        obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection
          (φ := RingHom.id ℝ) (h𝒟.isConnected hC).isPreconnected fun q hq ↦ by
            simpa only [eval₂_id] using hproj q hq C hC
        refine ⟨D.count, D.root, D.isSemialgebraicStack (h𝒟.isSemialgebraic hC),
          fun E hE f hf ↦ ?_⟩
        simpa only [eval₂_id] using D.signInvariant_eval₂_of_mem_stackCells (hFG hf) hE
    exact ⟨𝒞, h𝒞, fun f hf E hE ↦ hsign E hE f hf⟩

/-- **Decompositions adapted to a semialgebraic set.** For a semialgebraic subset `s` of `ℝ ^ n`
there is a cylindrical algebraic decomposition of `ℝ ^ n` each cell of which lies in `s` or misses
it, so that `s` is the union of the cells it contains (`TauCeti.IsCAD.sUnion_sep_subset`). -/
theorem IsSemialgebraic.exists_isCAD_subset_or_disjoint {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : ∃ 𝒞, IsCAD n 𝒞 ∧ ∀ E ∈ 𝒞, E ⊆ s ∨ Disjoint E s := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  obtain ⟨𝒞, h𝒞, hp⟩ := exists_isCAD_signInvariant (Finset.univ.image p)
  exact ⟨𝒞, h𝒞, fun E hE ↦ subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p i))
    (fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) E hE) Φ⟩

/-- **The Tarski–Seidenberg theorem.** The projection of a semialgebraic subset of `ℝ ^ (n + 1)`
forgetting the coordinate `0` is semialgebraic. So quantifier elimination, the identification of
semialgebraic sets with definable sets, and the image and composition laws of semialgebraic
functions, which assume `HasSemialgebraicProjections`, hold over `ℝ` unconditionally. -/
instance : HasSemialgebraicProjections ℝ where
  isSemialgebraic_image_tail {_ _} hs := by
    obtain ⟨𝒞, h𝒞, h⟩ := hs.exists_isCAD_subset_or_disjoint
    exact h𝒞.isSemialgebraic_image_tail h

end TauCeti
