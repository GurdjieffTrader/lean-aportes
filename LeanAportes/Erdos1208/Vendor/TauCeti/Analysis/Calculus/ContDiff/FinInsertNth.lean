/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Calculus.ContDiff.FinInsertNth` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Calculus/ContDiff/FinInsertNth.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : ℕ} {r : ℕ∞ω}

/-- Inserting a coordinate into a tuple preserves smoothness: if `f` and `g` are `C^r`, then so
is `x ↦ Fin.insertNth i (f x) (g x)`. -/
theorem ContDiff.finInsertNth {F : Fin (n + 1) → Type*} [∀ j, NormedAddCommGroup (F j)]
    [∀ j, NormedSpace 𝕜 (F j)] (i : Fin (n + 1)) {f : E → F i}
    {g : E → ∀ j : Fin n, F (i.succAbove j)} (hf : ContDiff 𝕜 r f) (hg : ContDiff 𝕜 r g) :
    ContDiff 𝕜 r fun x ↦ i.insertNth (f x) (g x) := by
  refine contDiff_pi.2 fun j ↦ ?_
  induction j using i.succAboveCases with
  | x => simpa using hf
  | p j => simpa using contDiff_pi.1 hg j

namespace Fin

end Fin
