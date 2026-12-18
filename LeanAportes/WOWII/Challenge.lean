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

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
open Finset List

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of $|V| - 1$.
Graphs with at most one vertex have vertex connectivity zero. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
section BFS
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {m n : ℕ} {s t : Finset V} {u v w : V}
end BFS
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Average distance of `G`. -/
noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: The number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- `distEven G v` counts the vertices at even distance from `v` in `G`. This is
DeLaVina's `dist_even(v)` invariant appearing in several WOWII conjectures.
Distance zero is even, so `v` itself is always counted. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Eccentricity.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Induced.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- A vertex set is 2-independent when its induced graph has maximum degree
at most one. -/
def IsTwoIndependent (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 1

/-- Maximum cardinality of a 2-independent vertex set. -/
noncomputable def alphaTwo (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  by
    classical
    exact (Finset.univ.powerset.filter fun S => IsTwoIndependent G S).sup card
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/AnnihilationNumber.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The annihilation number of a graph. This is the largest number of degrees that can be added
together without going over the total number of edges of that graph. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Calculate the limit: The number of edges (Sum of degrees / 2)
  letI limit := G.edgeFinset.card
  -- The set of all multisets of degrees that sum to less than or equal to `limit`
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
open Finset List

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Residue.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/--
Helper function: Performs one step of the Havel-Hakimi reduction on a degree sequence.
Assumes the input list `s` is sorted descending.
Removes the first element `d`, decrements the next `d` elements by 1, and re-sorts the list descending.

Note: when `s` is the list of vertices arising from a simple graph, if the first index is `s` then
the degree list always has length at least `s+1` so this makes sense.
-/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    -- Split the rest into the part to decrement (first d elements) and the remaining part.
    let (to_decrement, remaining) := rest.splitAt d
    -- Decrement the elements
    let decremented := to_decrement.map (· - 1)
    -- Combine and re-sort descending.
    (decremented ++ remaining).mergeSort (· ≥ ·)

/--
`havelHakimiStep` drops the list length by exactly one on a nonempty list:
`(havelHakimiStep (d :: rest)).length = rest.length`. `splitAt` partitions `rest`,
and `map`, `++`, and `mergeSort` all preserve the total length while the head `d`
is dropped. This is the termination measure for the well-founded `residueAux` below.
-/
theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  grind [havelHakimiStep, List.length_mergeSort]

/--
Auxiliary function to calculate the residue recursively.
Applies Havel-Hakimi steps until the sequence consists only of zeros or is empty.
Defined by well-founded recursion on the list length (via `havelHakimiStep_length_cons`),
so that it admits equational and inductive reasoning.
-/
def residueAux : List ℕ → ℕ
  | [] => 0        -- Empty sequence, residue is 0.
  | 0 :: s => 1 + s.length -- If the largest degree is 0 (and the list is sorted), all are 0.
  | d :: rest => residueAux (havelHakimiStep (d :: rest)) -- Apply one reduction step and recurse.
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

/--
Computes the residue of a graph `G`, i.e. the number of zeros remaining after iteratively
applying the Havel-Hakimi algorithm to the degree sequence until all remaining degrees are zero.
Starts with the descending degree sequence and applies the Havel-Hakimi process.
-/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Get the degree sequence sorted in descending order and apply `residueAux`.
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))
end SimpleGraph

end

/-! From FormalConjecturesForMathlib/Combinatorics/SimpleGraph/WellTotallyDominated.lean in google-deepmind/formal-conjectures: the declarations the statements use, copied verbatim with their context. -/
@[expose] public section
namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `S` is a total dominating set of `G` if every vertex has a neighbor in `S`. -/
def IsTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v : α, ∃ w ∈ S, G.Adj v w

/-- A total dominating set `S` is minimal if no proper subset of `S` is also a
total dominating set. -/
def IsMinimalTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  IsTotalDominatingSet G S ∧
  ∀ T : Finset α, T ⊂ S → ¬IsTotalDominatingSet G T

/-- A graph `G` is well totally dominated if every minimal total dominating set
has the same cardinality. -/
def IsWellTotallyDominated (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  ∀ S T : Finset α,
    IsMinimalTotalDominatingSet G S →
    IsMinimalTotalDominatingSet G T →
    S.card = T.card
end SimpleGraph

end

@[expose] public section

/-! WrittenOnTheWallII statements copied verbatim from google-deepmind/formal-conjectures (commit 30829e0ab), without the `@[category]` attribute. -/

namespace WrittenOnTheWallII.GraphConjecture104

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 104](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \mathrm{rad}(G) + \lambda_{\max}(G) + |N_{\overline{G}}(S) \setminus S| - 1,$$
where $\alpha(G)$ is the independence number, $\mathrm{rad}(G)$ is the radius, $\lambda_{\max}(G)$
is the largest $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced
by the neighbours of $v$, $S$ is the set of vertices of minimum degree in the complement
$\overline{G}$, and $N_{\overline{G}}(S)$ is the set of vertices adjacent in $\overline{G}$ to a
vertex of $S$. The statement assumes two vertices, since $K_1$ gives $1 \le -1$.

The claim is false. Take the vertices $0, \dots, 17$ and the edges $0\text{-}1$, $0\text{-}2$,
$0\text{-}3$, $1\text{-}4$, $1\text{-}5$, $2\text{-}6$, $2\text{-}7$, $3\text{-}8$, $3\text{-}9$,
$4\text{-}10$, $4\text{-}15$, $5\text{-}10$, $5\text{-}15$, $6\text{-}11$, $6\text{-}12$,
$7\text{-}11$, $7\text{-}12$, $8\text{-}13$, $8\text{-}14$, $9\text{-}13$, $9\text{-}14$,
$10\text{-}16$, $11\text{-}16$, $12\text{-}17$, $13\text{-}17$, $14\text{-}16$ and $15\text{-}17$.
This graph is cubic, so $S$ is the whole vertex set and $N_{\overline{G}}(S) \setminus S$ is empty.
Here $\alpha = 9$, $\mathrm{rad} = 4$ and $\lambda_{\max} = 3$, so the right side is $6$.
-/
theorem conjecture104 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.minDegree
      let NS := Finset.univ.filter fun v => ∃ u ∈ S, Gᶜ.Adj u v
      (G.indepNum : ℤ) ≤
        G.radius.toNat + Finset.univ.sup (fun v => indepNeighborsCard G v) + (NS \ S).card - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture104

namespace WrittenOnTheWallII.GraphConjecture105

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 105](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \mathrm{tree}(G) \sqrt{\gamma(G)} - 1,$$
where $\alpha(G)$ is the independence number, $\mathrm{tree}(G)$ is the order of a largest induced
tree, and $\gamma(G)$ is the domination number. The statement assumes two vertices, since $K_1$
gives $1 \le 0$.

The claim is false. Take the vertices $0, \dots, 17$ and the edges $0\text{-}1$, $0\text{-}2$,
$0\text{-}3$, $0\text{-}4$, $0\text{-}5$, $0\text{-}6$, $0\text{-}12$, $0\text{-}13$, $0\text{-}14$,
$0\text{-}15$, $0\text{-}16$, $0\text{-}17$, $1\text{-}7$, $1\text{-}8$, $1\text{-}9$,
$1\text{-}10$, $1\text{-}11$, $1\text{-}12$, $1\text{-}13$, $1\text{-}14$, $1\text{-}15$,
$1\text{-}16$ and $1\text{-}17$. This is two adjacent vertices $0, 1$ with five leaves each and six
common neighbours. Here $\alpha = 16$, $\mathrm{tree} = 12$ and $\gamma = 2$, so the right side is
$12 \sqrt{2} - 1 < 16$.
-/
theorem conjecture105 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℝ) ≤ G.largestInducedTreeSize * Real.sqrt G.dominationNumber - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture105

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 107](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \max_v \mathrm{dist}_{\mathrm{even}}(v) \cdot
\left\lceil \tfrac{1}{2} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $\alpha(G)$ is the independence number, $\mathrm{dist}_{\mathrm{even}}(v)$ is the number of
vertices at even distance from $v$ (including $v$), $B$ is the periphery (the vertices of largest
eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances
$d(b, v)$ over ordered pairs with $b \in B$. The statement assumes two vertices, since $K_1$ gives
$1 \le 0$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}6$, $1\text{-}6$,
$2\text{-}7$, $2\text{-}8$, $2\text{-}9$, $3\text{-}7$, $3\text{-}8$, $3\text{-}9$, $4\text{-}7$,
$4\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}7$, $6\text{-}8$ and $6\text{-}9$. Here
$\alpha = 6$, $\max_v \mathrm{dist}_{\mathrm{even}}(v) = 5$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 2$, so the right side is $5$.
-/
theorem conjecture107 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) ≤ Finset.univ.sup (fun v => G.distEven v) * ⌈avgB / 2⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture107

namespace WrittenOnTheWallII.GraphConjecture110

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 110](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \lfloor (\mathrm{residue}(G) + 1) \, \lambda_{\mathrm{avg}}(G) - 1 \rfloor,$$
where $\alpha(G)$ is the independence number, $\mathrm{residue}(G)$ is the Havel--Hakimi residue,
and $\lambda_{\mathrm{avg}}(G)$ is the average of $\lambda(v)$, where $\lambda(v)$ is the
independence number of the subgraph induced by the neighbours of $v$. The statement assumes two
vertices, since $K_1$ gives $1 \le -1$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}6$,
$0\text{-}9$, $1\text{-}4$, $1\text{-}7$, $1\text{-}8$, $2\text{-}5$, $2\text{-}6$, $2\text{-}8$,
$3\text{-}5$, $3\text{-}7$, $3\text{-}9$, $4\text{-}6$, $4\text{-}7$, $4\text{-}8$, $4\text{-}9$,
$5\text{-}6$, $5\text{-}7$, $5\text{-}8$, $5\text{-}9$, $6\text{-}8$, $6\text{-}9$, $7\text{-}8$ and
$7\text{-}9$. Here $\alpha = 4$, $\mathrm{residue} = 2$ and $\lambda_{\mathrm{avg}} = 8/5$, so the
right side is $\lfloor 19/5 \rfloor = 3$.
-/
theorem conjecture110 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) ≤ ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture110

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

/--
WOWII [Conjecture 128](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a connected bipartite graph $G$ with sides $X$ and $Y$, $|X| \le |Y|$,
$$\mu(G) \ge \min\{\mathrm{freq}(\delta(G)), \mathrm{freq}(\sigma(G)), \Delta(Y)\},$$
where $\mu(G)$ is the matching number, $\mathrm{freq}(k)$ is the number of vertices of degree $k$,
$\delta(G)$ and $\sigma(G)$ are the smallest and second smallest entries of the degree sequence,
and $\Delta(Y)$ is the largest degree of a vertex of $Y$.

The claim is false. Take the double star with two adjacent centres and two leaves at each centre
($6$ vertices). Both sides have $3$ vertices and contain a centre, so $\Delta(Y) = 3$ for either
choice of $X$. Here $\mu = 2$, while four vertices have degree $1 = \delta = \sigma$, so the right
side is $3$.
-/
theorem conjecture128 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture128

namespace WrittenOnTheWallII.GraphConjecture132

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 132](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{path}(G) \ge \frac{2 \, \mathrm{rad}(G)}{|N(A)|},$$
where $\mathrm{path}(G)$ is the order of a largest induced path, $\mathrm{rad}(G)$ is the radius,
$A$ is the set of vertices of minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex
of $A$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}1$, $0\text{-}2$,
$1\text{-}2$, $2\text{-}3$, $2\text{-}4$, $2\text{-}5$, $2\text{-}6$, $3\text{-}7$, $3\text{-}8$,
$4\text{-}7$, $4\text{-}8$, $5\text{-}7$, $5\text{-}9$, $6\text{-}7$, $6\text{-}9$ and
$7\text{-}10$. Here $\mathrm{path} = 5$, $\mathrm{rad} = 3$, $A = \{10\}$ and $N(A) = \{7\}$, so the
right side is $6$.
-/
theorem conjecture132 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (2 * G.radius.toNat : ℝ) / NA.card ≤ G.path := by
  sorry

end WrittenOnTheWallII.GraphConjecture132

namespace WrittenOnTheWallII.GraphConjecture193

open SimpleGraph

/--
WOWII [Conjecture 193](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$1 + \Sigma(\overline{G}) \le |\{v : \lambda(v) = \lambda_{\max}(G)\}|,$$
where $\Sigma(\overline{G})$ is the second largest entry of the degree sequence of the complement,
$\lambda(v)$ is the independence number of the subgraph induced by the neighbours of $v$, and
$\lambda_{\max}(G)$ is its largest value.

The claim is false. Take two copies of the $8$-cycle $u_0 \dots u_7$ with the chords $u_1 u_7$ and
$u_3 u_5$. Join the two copies of $u_0$ by a path of length $2$, and do the same for the two copies
of $u_4$ ($18$ vertices). This graph has no Hamiltonian path. Every vertex has $\lambda(v) = 2$, so
the right side is $18$, and $\Sigma(\overline{G}) = 15$.
-/
theorem conjecture193 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      1 + (degreeSequence Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture193

namespace WrittenOnTheWallII.GraphConjecture202

open SimpleGraph

/--
WOWII [Conjecture 202](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$\lambda_{\max}(G) \le \kappa(G)$, where $\lambda(v)$ is the independence number of the subgraph
induced by the neighbours of $v$, and $\lambda_{\max}(G)$ is its largest value, and $\kappa(G)$ is
the vertex connectivity.

The claim is false. Take two copies of the $8$-cycle $u_0 \dots u_7$ with the chords $u_1 u_7$ and
$u_3 u_5$. Join the two copies of $u_0$ by a path of length $2$, and do the same for the two copies
of $u_4$ ($18$ vertices). This graph has no Hamiltonian path. Here $\lambda_{\max} = 2 = \kappa$.
-/
theorem conjecture202 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ G.vertexConnectivity →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture202

namespace WrittenOnTheWallII.GraphConjecture204

open SimpleGraph

/--
WOWII [Conjecture 204](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$\mathrm{circ}_{\mathrm{ind}}(G) \ge 2 + \mathrm{median}(\overline{G}),$$
where $\mathrm{circ}_{\mathrm{ind}}(G)$ is the number of vertices of a largest induced cycle and
$\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement.

The claim is false. Take the bipartite graph with parts $\{a, b, c\}$ and $\{x_1, \dots, x_5\}$,
where $x_1$ and $x_2$ are adjacent to $a$, $b$ and $c$, and $x_3$, $x_4$, $x_5$ are adjacent to
$\{a, b\}$, $\{a, c\}$, $\{b, c\}$ ($8$ vertices). The parts differ in size by $2$, so there is no
Hamiltonian path. The cycle $a x_3 b x_5 c x_4$ is induced, and the median degree of the complement
is $4$.
-/
theorem conjecture204 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture204

namespace WrittenOnTheWallII.GraphConjecture21

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 21](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $B$ is the periphery (the
vertices of largest eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the
positive distances $d(b, v)$ over ordered pairs with $b \in B$. The register writes the bound as
$b(G) \ge b(G) \ge \lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \rceil$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}7$,
$0\text{-}9$, $1\text{-}5$, $1\text{-}8$, $2\text{-}6$, $2\text{-}8$, $3\text{-}7$, $4\text{-}7$,
$4\text{-}9$, $5\text{-}8$, $6\text{-}9$ and $7\text{-}9$. Here $b = 7$, $B = \{1, 3, 5\}$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 95/27$, so the right side is $8$.
-/
theorem conjecture21 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * avgB⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture21

namespace WrittenOnTheWallII.GraphConjecture210

open SimpleGraph

/--
WOWII [Conjecture 210](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$\tfrac{2}{3} \, \text{lower median}(\overline{G}) \le \lambda_{\min}(\overline{G}),$$
where the lower median is the entry $d_{\lceil n/2 \rceil}$ of the degree sequence
$d_1 \le \dots \le d_n$ of the complement $\overline{G}$, and $\lambda_{\min}(\overline{G})$ is the
smallest independence number of the subgraph of $\overline{G}$ induced by the neighbours of a
vertex. The statement writes the condition as a bound for every vertex.

The claim is false. Take $K_6$ and a new vertex $c$ adjacent to four of its vertices, and attach to
$c$ a leaf and a path with two new vertices ($10$ vertices). Three branches meet at $c$, so there is
no Hamiltonian path. The lower median degree of the complement is $3$ and
$\lambda_{\min}(\overline{G}) = 2$.
-/
theorem conjecture210 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      (∀ v, (2 / 3 : ℝ) * (degreeSequence Gᶜ).getD ((Fintype.card α - 1) / 2) 0 ≤
          indepNeighborsCard Gᶜ v) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture210

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

/--
WOWII [Conjecture 212](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$2 \bigl(\mathrm{median}(\overline{G}) - 1\bigr) \le |N(A) \setminus A|,$$
where $\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement
$\overline{G}$ (the mean of the two middle entries when $n$ is even), $A$ is the set of vertices of
minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}5$, $0\text{-}6$,
$0\text{-}7$, $0\text{-}8$, $0\text{-}9$, $0\text{-}10$, $1\text{-}6$, $1\text{-}7$, $2\text{-}9$,
$2\text{-}10$, $3\text{-}9$, $3\text{-}10$, $4\text{-}9$, $4\text{-}10$, $5\text{-}8$, $6\text{-}7$,
$6\text{-}8$, $6\text{-}9$, $6\text{-}10$, $7\text{-}8$, $7\text{-}9$, $7\text{-}10$, $8\text{-}9$,
$8\text{-}10$. Removing $9$ and $10$ leaves four components, three of them the single vertices $2$,
$3$ and $4$, so there is no Hamiltonian path. The complement has median degree $4$, and
$A = \{1, \dots, 5\}$ with $N(A) \setminus A = \{0, 6, 7, 8, 9, 10\}$, so the condition reads
$6 \le 6$.
-/
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture212

namespace WrittenOnTheWallII.GraphConjecture214

open SimpleGraph

/--
WOWII [Conjecture 214](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if $3
\gamma_2(\overline{G}) \le |M|$, where $\gamma_2(\overline{G})$ is the $2$-domination number of the
complement, $M = \{v : \lambda(v) = \lambda_{\max}(G)\}$, $\lambda(v)$ is the independence number of
the subgraph induced by the neighbours of $v$, and $\lambda_{\max}(G)$ is its largest value.

The claim is false. Take a triangle and attach a path with three new vertices at each of its
vertices ($12$ vertices). Every Hamiltonian path would have to contain all three attached paths,
which is impossible. Here $\lambda_{\max} = 2$ is attained by $9$ vertices, and
$\gamma_2(\overline{G}) = 3$.
-/
theorem conjecture214 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      3 * Gᶜ.kDominationNumber 2 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture214

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 22](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil \ge
\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(V) \right\rceil,$$
where $B$ is the periphery (the vertices of largest eccentricity) and
$\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances $d(b, v)$ over ordered
pairs with $b \in B$, and $\mathrm{dist}_{\mathrm{avg}}(V)$ is the average distance between two
distinct vertices. The register writes the first term as $\mathrm{dist}(B, V)$ and links it to the
definition of $\mathrm{dist}_{\mathrm{avg}}(B, V)$.

The claim is false. Take the vertices $0, \dots, 41$. The vertices $2, \dots, 6$ form a clique, $0$
is adjacent to $2, \dots, 6$, and $1$ is adjacent to $7, \dots, 11$. For $0 \le j \le 29$ and
$i = j \bmod 5$, the vertex $12 + j$ is adjacent to $2 + i$ and $7 + i$. Here $B = \{0, 1\}$,
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 84/41$ and $\mathrm{dist}_{\mathrm{avg}}(V) = 718/287$, so the
left side is $5$ and the right side is $6$. If the pair $\{0, 1\}$ counts once, the average from $B$
is $164/81$ and the left side is still $5$.
-/
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture22

namespace WrittenOnTheWallII.GraphConjecture26

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 26](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 1 + \mathrm{dd}(G)^{1/4} \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph and $\mathrm{dd}(G)$ is the number
of distinct vertex degrees. The statement assumes two vertices, since $K_1$ gives $1 \ge 2$.

The claim is false. Take two cliques, on $A = \{0, \dots, 81\}$ and on $\{82, \dots, 162\}$, and
join $i \in A$ to $82 + j$ exactly when $j < i$. The vertex $i \in A$ has degree $81 + i$ and the
vertex $82 + j$ has degree $161 - j$, so $\mathrm{dd} = 82$ and the right side is
$\lceil 1 + 82^{1/4} \rceil = 5$. An induced bipartite subgraph has at most two vertices in each
clique, so $b = 4$.
-/
theorem conjecture26 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌈1 + ((Finset.univ.image fun v => G.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ ≤
        (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture26

namespace WrittenOnTheWallII.GraphConjecture28

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 28](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \mathrm{dist}_{\min}(A) + \mathrm{dist}_{\min}(M)^{1/4},$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $A$ and $M$ are the sets of
vertices of minimum and maximum degree, and $\mathrm{dist}_{\min}(X)$ is the smallest distance
between two distinct vertices of $X$ ($0$ if $X$ has fewer than two vertices).

The claim is false. Take the vertices $0, \dots, 7$ and the edges $02, 04, 06, 07, 13, 15, 16, 17,
24, 26, 27, 35, 36, 37, 46, 57$. Here $b = 4$, $A = \{4, 5\}$ at distance $3$ and $M = \{6, 7\}$ at
distance $2$, so the right side is $3 + 2^{1/4} > 4$.
-/
theorem conjecture28 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ G.b := by
  sorry

end WrittenOnTheWallII.GraphConjecture28

namespace WrittenOnTheWallII.GraphConjecture326

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 326](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices, and let $S$ be the set of vertices of
degree 2. If
$$3 \mu(G) \le |E(G[S])|,$$
then $G$ is well totally dominated. Here $\mu(G)$ is the matching number, and $G$ is well totally
dominated if all its minimal total dominating sets have the same size.

The hypothesis holds only for the triangle $K_3$. Every component $K$ of $H = G[S]$ is a path
or a cycle, so $|E(K)| \le 3\mu(K)$, with equality only for isolated vertices and triangles.
Hence $|E(H)| \le 3\mu(H) \le 3\mu(G)$, and the hypothesis forces equality. As $\mu(G) \ge 1$,
$H$ contains a triangle whose vertices have degree $2$ in $G$, so $G = K_3$. All minimal total
dominating sets of $K_3$ have size $2$.
-/
theorem conjecture326 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : 3 * G.matchingNumber ≤
      ((internalEdges G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)) :
    IsWellTotallyDominated G := by
  sorry

end WrittenOnTheWallII.GraphConjecture326

namespace WrittenOnTheWallII.GraphConjecture447b

open SimpleGraph

/--
WOWII [Conjecture 447b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a connected graph $G$ on $n > 3$ vertices,
$$\alpha_2(G) \le A(G) + \left\lfloor \tfrac{1}{2} \mathrm{res}(G) \right\rfloor,$$
where $\alpha_2(G)$ is the $2$-independence number (the order of a largest set inducing maximum
degree at most $1$), $A(G)$ is the annihilation number, and $\mathrm{res}(G)$ is the residue.

The claim is false. Take a vertex with three pendant paths of length $2$ ($7$ vertices). Here
$\alpha_2 = 6$, while $A = 4$ and the residue is $3$, so the right side is $5$.
-/
theorem conjecture447b :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      G.alphaTwo ≤ G.annihilationNumber + G.residue / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture447b

namespace WrittenOnTheWallII.GraphConjecture60

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 60](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \gamma(G) + \left\lfloor \tfrac{1}{2} \, \mathrm{tree}(G) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\gamma(G)$ is the domination number, and
$\mathrm{tree}(G)$ is the order of a largest induced tree.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}7$,
$0\text{-}8$, $0\text{-}9$, $1\text{-}5$, $1\text{-}6$, $1\text{-}9$, $2\text{-}5$, $2\text{-}6$,
$2\text{-}9$, $3\text{-}7$, $3\text{-}8$, $4\text{-}7$, $4\text{-}8$ and $5\text{-}9$. Here $f = 6$,
$\gamma = 4$ and $\mathrm{tree} = 6$, so the right side is $7$.
-/
theorem conjecture60 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.dominationNumber + G.largestInducedTreeSize / 2 ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture60

namespace WrittenOnTheWallII.GraphConjecture62

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 62](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \gamma(G) + \lambda_{\max}(G) - 1,$$
where $f(G)$ is the order of a largest induced forest, $\gamma(G)$ is the domination number, and
$\lambda_{\max}(G)$ is the largest $\lambda(v)$, where $\lambda(v)$ is the independence number of
the subgraph induced by the neighbours of $v$.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $03, 04, 06, 07, 15, 16, 17, 18,
25, 26, 27, 28, 34, 36, 38, 47, 48$. Here $f = 5$, $\gamma = 3$ and $\lambda_{\max} = 4$, so the
right side is $6$.
-/
theorem conjecture62 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) : ℤ) - 1 ≤
        G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture62

namespace WrittenOnTheWallII.GraphConjecture87

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 87](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \le 1 + \lambda_{\min}(G) + \Delta(\overline{G}),$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $\lambda_{\min}(G)$ is the
smallest $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced by the
neighbours of $v$, and $\Delta(\overline{G})$ is the maximum degree of the complement. Equivalently,
every vertex $v$ satisfies the bound with $\lambda(v)$ in place of $\lambda_{\min}(G)$.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $04, 05, 06, 07, 08, 14, 15, 16,
18, 25, 26, 27, 28, 35, 36, 37, 38, 47, 48$. Here $b = 8$, $\lambda_{\min} = 2$ and
$\Delta(\overline{G}) = 4$, so the right side is $7$ at vertex $4$, where $\lambda(4) = 2$.
-/
theorem conjecture87 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, G.b ≤ 1 + indepNeighborsCard G v + Gᶜ.maxDegree := by
  sorry

end WrittenOnTheWallII.GraphConjecture87

namespace WrittenOnTheWallII.GraphConjecture88

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 88](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$b(G) \le 1 + \lambda_{\mathrm{avg}}(G) + \deg_{\mathrm{avg}}(\overline{G}),$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $\lambda_{\mathrm{avg}}(G)$ is
the average of $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced
by the neighbours of $v$, and $\deg_{\mathrm{avg}}(\overline{G})$ is the average degree of the
complement.

The claim is false already for the butterfly (two triangles sharing a vertex, $5$ vertices): $b =
4$, while $\lambda_{\mathrm{avg}} = 6/5$ and $\deg_{\mathrm{avg}}(\overline{G}) = 8/5$, so the right
side is $19/5$.
-/
theorem conjecture88 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.b ≤ 1 + (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α +
        (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α := by
  sorry

end WrittenOnTheWallII.GraphConjecture88

namespace WrittenOnTheWallII.GraphConjecture90

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 90](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$b(G) \le \tfrac{1}{2} f(G) \left\lfloor 2^{\lambda_{\mathrm{avg}}(G)} \right\rfloor,$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $f(G)$ is the order of a largest
induced forest, and $\lambda_{\mathrm{avg}}(G)$ is the average of $\lambda(v)$, where $\lambda(v)$
is the independence number of the subgraph induced by the neighbours of $v$. The statement
assumes $n \ge 2$, since for $K_1$ the right side is $1/2$.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $03, 04, 07, 08, 15, 16, 18, 25,
26, 34, 37, 38, 47, 48, 58, 78$. Here $b = 6$ and $f = 5$, while $\lambda_{\mathrm{avg}} = 14/9$, so
$\lfloor 2^{14/9} \rfloor = 2$ and the right side is $5$.
-/
theorem conjecture90 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      G.b ≤ G.largestInducedForestSize * ⌊(2 : ℝ) ^ lamAvg⌋ / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture90

namespace WrittenOnTheWallII.GraphConjecture95

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 95](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \left\lceil f(G) - \ln \mathrm{path}(G) \right\rceil,$$
where $\alpha(G)$ is the independence number, $f(G)$ is the order of a largest induced forest, and
$\mathrm{path}(G)$ is the order of a largest induced path.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}6$, $0\text{-}7$,
$1\text{-}6$, $1\text{-}7$, $1\text{-}8$, $1\text{-}9$, $2\text{-}7$, $2\text{-}8$, $3\text{-}8$,
$3\text{-}9$, $4\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}10$, $7\text{-}10$, $8\text{-}10$
and $9\text{-}10$. Here $\alpha = 7$, $f = 8$ and $\mathrm{path} = 8$, so the right side is
$\lceil 8 - \ln 8 \rceil = 6$.
-/
theorem conjecture95 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture95
