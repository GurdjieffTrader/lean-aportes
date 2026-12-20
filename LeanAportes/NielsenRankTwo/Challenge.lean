/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Gonzalo Olivares Velázquez.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-! The definition `NormalSubgroupsWithQuotient` and the statement
`kourovka_21_81.variants.rank_two` are copied verbatim from google-deepmind/formal-conjectures
(commit eba4bb653), FormalConjectures/Kourovka/21_81.lean, without the `@[category]` attribute.

* [NN51] B. H. Neumann and H. Neumann, *Zwei Klassen charakteristischer Untergruppen und ihre
  Faktorgruppen*, Math. Nachr. 4 (1951), pp. 106--125.
* [CLT23] W. Y. Chen, A. Lubotzky and Pham Huu Tiep, *Finite simple characteristic quotients of
  the free group of rank 2*, arXiv:2308.14302. -/

namespace Kourovka.«21.81»

/--
The set $\mathcal{N}_n(\Gamma)$ of normal subgroups $N$ of the free group $F_n$ of rank $n$
such that $F_n / N$ is isomorphic to $\Gamma$.

A subgroup is the kernel of a surjective homomorphism to $\Gamma$ exactly when it is normal
and its quotient is isomorphic to $\Gamma$.
-/
def NormalSubgroupsWithQuotient (n : ℕ) (Γ : Type*) [Group Γ] :
    Set (Subgroup (FreeGroup (Fin n))) :=
  {N | ∃ f : FreeGroup (Fin n) →* Γ, Function.Surjective f ∧ f.ker = N}

end Kourovka.«21.81»

namespace Kourovka.«21.81»

/--
The conjecture fails for $n = 2$ [NN51]. For $\Gamma = A_5$, the group
$\mathrm{Aut}(F_2)$ acts on $\mathcal{N}_2(A_5)$ with two orbits, as recalled in [CLT23].
-/
theorem kourovka_21_81.variants.rank_two :
    ∃ N₁ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
      ∃ N₂ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
        ∀ φ : MulAut (FreeGroup (Fin 2)), N₁.map φ.toMonoidHom ≠ N₂ := by
  sorry

end Kourovka.«21.81»

namespace Kourovka

open «21.81» in
/-- The statement of `kourovka_21_81.variants.rank_two` under a name without quoted components, which
is the one that the comparator configuration lists. -/
theorem kourovka_21_81_variants_rank_two :
    ∃ N₁ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
      ∃ N₂ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
        ∀ φ : MulAut (FreeGroup (Fin 2)), N₁.map φ.toMonoidHom ≠ N₂ := by
  sorry

end Kourovka

end
