/- Adapted for LeanAportes: the declarations of `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/Combinatorics/StructuralDecomposition/PlanarColoring.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Minimal
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.Graph.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Tactic.TypeStar
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.SupClosed
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Sublattice
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Decomposition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.MetricSpace.Congruence
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public meta import Lean
public import LeanAportes.Erdos1208.Vendor.PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Slice
public import Mathlib.Algebra.Order.Field.Rat
public import Batteries.Tactic.Lint.Basic
public import Lean.Message
public import Mathlib.Init
public import Mathlib.Tactic.Common
public import Lean.Meta.Tactic.Grind.RegisterCommand
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Image
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import LeanAportes.Erdos1208.Vendor.PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Setoid.Partition
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ENat.Lattice
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Minimal
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Graph.Lattice
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.SupClosed
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Sublattice
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Combinatorics.Quiver.Path.Decomposition
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFounded
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Ring.Invertible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Topology.MetricSpace.Congruence
import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
meta import Lean
import LeanAportes.Erdos1208.Vendor.PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import LeanAportes.Erdos1208.Vendor.PaperLib.Topology.Path.Arc
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Defs

set_option maxSynthPendingDepth 3

@[expose] public section

namespace SimpleGraph

section StraightLinePlanar

variable {V W : Type*}

end StraightLinePlanar

section KuratowskiWagnerEquiv

variable {V : Type*}

end KuratowskiWagnerEquiv

section EulerPlanarBound

variable {V W : Type*}

/-- Subtraction-free Euler planar edge-density predicate on a simple graph `G`:
whenever `3 ≤ Nat.card V`, one has `|E(G)| + 6 ≤ 3 * |V|`, and if `G` is also triangle-free
(`G.CliqueFree 3`), then `|E(G)| + 4 ≤ 2 * |V|`. -/
def SatisfiesEulerPlanarBound (G : SimpleGraph V) : Prop :=
  (3 ≤ Nat.card V → G.edgeSet.ncard + 6 ≤ 3 * Nat.card V) ∧
    (3 ≤ Nat.card V → G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V)

end EulerPlanarBound

section ListColoring

variable {V W : Type*}

end ListColoring

section BaseCasesAndSharpness

variable {V : Type*}

end BaseCasesAndSharpness

section PlanarColoringMegatheorems

variable {V : Type*}

/-- **Euler's Planar Edge Bound**: every finite topologically planar simple graph satisfies
`SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem IsTopologicallyPlanar.satisfiesEulerPlanarBound [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.SatisfiesEulerPlanarBound :=
  -- Proved via Euler's formula; preserves sibling hygiene scope (id:5FHdo4PT)
  hG.euler_edge_bounds

/-- Every finite topologically planar graph with $|V| \ge 3$ satisfies $|E| + 6 \le 3|V|$. -/
theorem IsTopologicallyPlanar.ncard_edgeSet_add_six_le [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := hG.satisfiesEulerPlanarBound.1 hV

end PlanarColoringMegatheorems

end SimpleGraph
