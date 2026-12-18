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

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

open Finset List

/--
Two walks are internally disjoint if they share no vertices other than their endpoints.
-/
def InternallyDisjoint {u v x y : V} (p : G.Walk u v) (q : G.Walk x y) : Prop :=
  Disjoint p.support.tail.dropLast q.support.tail.dropLast

/--
We say a graph is infinitely connected if any two vertices are connected by infinitely many
pairwise disjoint paths. Note that graphs with at most one vertex are not classed as
infinitely connected.
-/
def InfinitelyConnected (G : SimpleGraph V) : Prop := Nontrivial V ∧
  Pairwise fun u v ↦ ∃ P : Set (G.Walk u v),
    P.Infinite ∧ (∀ p ∈ P, p.IsPath) ∧ P.Pairwise InternallyDisjoint

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices.

Mathlib has `SimpleGraph.IsEdgeConnected`, but it has no vertex connectivity. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- A graph on at most `k` vertices is not `k`-connected. -/
theorem not_isKConnected_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : Fintype.card V ≤ k) : ¬ IsKConnected G k :=
  fun hG => absurd hG.1 (not_lt.mpr h)

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of $|V| - 1$.
Graphs with at most one vertex have vertex connectivity zero. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

/-- Graphs with at most one vertex have vertex connectivity zero. -/
@[simp]
theorem vertexConnectivity_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : G.vertexConnectivity = 0 := by
  simp [vertexConnectivity, Fintype.card_le_one_iff_subsingleton.mpr inferInstance]

/-- A disconnected graph has vertex connectivity zero. -/
theorem vertexConnectivity_eq_zero_of_not_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ¬G.Connected) : G.vertexConnectivity = 0 := by
  classical
  unfold vertexConnectivity
  split_ifs
  · rfl
  · apply Nat.eq_zero_of_le_zero
    refine csInf_le' ⟨(∅ : Finset V), rfl, Or.inl ?_⟩
    rw [Finset.coe_empty, Set.compl_empty]
    exact mt G.induceUnivIso.connected_iff.mp hG

/-!
### Deciding reachability by breadth-first search

This section provides efficient decidability instances for reachability and (pre)connectedness of
finite graphs through a breadth-first search (BFS) algorithm.

The algorithm is as follows: we maintain a finset of visited vertices which we grow with all its
neighbors at each round of breadth-first search at, stopping as soon as a round adds no new vertex:
a search costs `O((diam G + 1) * (card V) ^ 2)` adjacency tests.

Vertices `u` and `v` are then reachable if `v` lies in the BFS-constructed finset of vertices
reachable from `u`, and a graph is (pre)connected iff it's non-empty and (/empty or) every vertex is
lies in the reachability finset of an arbitrarily-chosen vertex.
-/

section BFS
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {m n : ℕ} {s t : Finset V} {u v w : V}

variable (G s) in
/-- One round of breadth-first search: `G.bfsStep s` consists of the vertices of `s` together with
their neighbours. -/
def bfsStep : Finset V := {w | w ∈ s ∨ ∃ v ∈ s, G.Adj v w}

@[simp, grind =]
lemma mem_bfsStep : w ∈ G.bfsStep s ↔ w ∈ s ∨ ∃ v ∈ s, G.Adj v w := by simp [bfsStep]

lemma subset_bfsStep : s ⊆ G.bfsStep s := fun _ hw ↦ G.mem_bfsStep.2 <| .inl hw

@[gcongr] lemma bfsStep_mono (hst : s ⊆ t) : G.bfsStep s ⊆ G.bfsStep t := by grind

@[gcongr]
lemma iterate_bfsStep_mono (hst : s ⊆ t) : G.bfsStep^[n] s ⊆ G.bfsStep^[n] t := by
  induction n generalizing s t with
  | zero => exact hst
  | succ n ih => simpa only [Function.iterate_succ_apply] using ih (G.bfsStep_mono hst)

lemma subset_iterate_bfsStep : s ⊆ G.bfsStep^[n] s := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => grw [Function.iterate_succ_apply', ← ih, ← G.subset_bfsStep]

lemma iterate_bfsStep_subset_of_le (hmn : m ≤ n) : G.bfsStep^[m] s ⊆ G.bfsStep^[n] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Function.iterate_add_apply]
  exact G.iterate_bfsStep_mono G.subset_iterate_bfsStep

lemma mem_iterate_bfsStep_of_walk (p : G.Walk u v) : v ∈ G.bfsStep^[p.length] {u} := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons, Function.iterate_succ_apply]
    exact G.iterate_bfsStep_mono (by simp [h]) ih

lemma reachable_of_mem_iterate_bfsStep (hv : v ∈ G.bfsStep^[n] {u}) : G.Reachable u v := by
  induction n generalizing v with
  | zero =>
    rw [Function.iterate_zero_apply, Finset.mem_singleton] at hv
    exact hv ▸ Reachable.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_bfsStep] at hv
    obtain hv | ⟨w, hw, hwv⟩ := hv
    · exact ih hv
    · exact (ih hw).trans hwv.reachable

/-- Iterate `G.bfsStep` at most `n` times, stopping as soon as no new vertex shows up. -/
def bfsIterate : ℕ → Finset V → Finset V
  | 0, s => s
  | n + 1, s => if (G.bfsStep s).card ≤ s.card then s else bfsIterate n (G.bfsStep s)

lemma bfsIterate_eq_iterate_bfsStep (n : ℕ) (s : Finset V) :
    G.bfsIterate n s = G.bfsStep^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [bfsIterate]
    split_ifs with h
    · have hs : G.bfsStep s = s := (Finset.eq_of_subset_of_card_le G.subset_bfsStep h).symm
      exact (Function.iterate_fixed hs _).symm
    · rw [ih, ← Function.iterate_succ_apply]

/-- The finset of vertices reachable from `u`, computed by breadth-first search. -/
def reachableFinset (u : V) : Finset V := G.bfsIterate (Fintype.card V) {u}

@[simp]
lemma mem_reachableFinset : v ∈ G.reachableFinset u ↔ G.Reachable u v := by
  rw [reachableFinset, bfsIterate_eq_iterate_bfsStep]
  refine ⟨G.reachable_of_mem_iterate_bfsStep, fun h ↦ h.elim_path fun p ↦ ?_⟩
  exact G.iterate_bfsStep_subset_of_le p.2.length_lt.le (G.mem_iterate_bfsStep_of_walk p.1)

/-- Decides reachability of vertices `u` and `v` by performing a breadth-first search from `u`. -/
instance decidableReachable : DecidableRel G.Reachable :=
  fun _ _ ↦ decidable_of_iff _ G.mem_reachableFinset

lemma preconnected_iff_forall_mem_reachableFinset (u : V) :
    G.Preconnected ↔ ∀ v, v ∈ G.reachableFinset u := by
  simp only [mem_reachableFinset]
  exact ⟨fun h v ↦ h u v, fun h x y ↦ (h x).symm.trans (h y)⟩

/-- Decides preconnectedness of `G` by checking whether the vertex set is empty and, if not,
by performing a breadth-first search from an arbitrarily chosen vertex. -/
instance decidablePreconnected : Decidable G.Preconnected :=
  if h : Fintype.card V = 0 then
    isTrue (by rw [Fintype.card_eq_zero_iff] at h; exact .of_subsingleton)
  else
    (truncOfCardPos <| by lia).lift
      (fun u ↦ decidable_of_iff _ (G.preconnected_iff_forall_mem_reachableFinset u).symm)
      fun _ _ ↦ Subsingleton.elim _ _

lemma connected_iff_forall_mem_reachableFinset (u : V) :
    G.Connected ↔ ∀ v, v ∈ G.reachableFinset u := by
  rw [connected_iff, G.preconnected_iff_forall_mem_reachableFinset u, and_iff_left ⟨u⟩]

/-- Decides preconnectedness of `G` by checking whether the vertex set is empty and, if not,
by performing a breadth-first search from an arbitrarily chosen vertex. -/
instance decidableConnected : Decidable G.Connected :=
  if h : Fintype.card V = 0 then
    isFalse fun hG ↦ (Fintype.card_eq_zero_iff.1 h).false hG.nonempty.some
  else
    (truncOfCardPos <| by lia).lift
      (fun u ↦ decidable_of_iff _ (G.connected_iff_forall_mem_reachableFinset u).symm)
      fun _ _ ↦ Subsingleton.elim ..

end BFS
end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Distance from a vertex to a finite set. -/
noncomputable def distToSet (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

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

/-- An explicit induced path witnesses a lower bound for `path`. -/
theorem length_le_path_of_isInducedPath (G : SimpleGraph α) (l : List α)
    (hl : G.isInducedPath l) : l.length ≤ path G := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α ↦
    ∃ vertices : List α, vertices.toFinset = s ∧ G.isInducedPath vertices)
  have hmem : l.toFinset ∈ inducedPaths := by
    simp [inducedPaths]
    exact ⟨l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => simp [hmaximum] at hle
  | coe maximum =>
      rw [hmaximum] at hle
      have hleNat : l.toFinset.card ≤ maximum := WithBot.coe_le_coe.mp hle
      simpa [hmaximum, Option.getD] using hleNat

/-- A uniform upper bound on the lengths of induced paths bounds `path`. -/
theorem path_le_of_isInducedPath_length_le (G : SimpleGraph α) (k : ℕ)
    (h : ∀ l : List α, G.isInducedPath l → l.length ≤ k) : path G ≤ k := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α ↦
    ∃ vertices : List α, vertices.toFinset = s ∧ G.isInducedPath vertices)
  change (inducedPaths.image Finset.card).max.getD 0 ≤ k
  have hmax : (inducedPaths.image Finset.card).max ≤ (k : WithBot ℕ) := by
    apply Finset.max_le
    intro cardinality hcardinality
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hcardinality
    obtain ⟨_, vertices, rfl, hvertices⟩ := Finset.mem_filter.mp hs
    rw [List.toFinset_card_of_nodup hvertices.1]
    exact WithBot.coe_le_coe.mpr (h vertices hvertices)
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => exact Nat.zero_le k
  | coe maximum =>
      have : maximum ≤ k := by
        rw [hmaximum] at hmax
        exact WithBot.coe_le_coe.mp hmax
      simpa [hmaximum, Option.getD] using this

/-- If `G` has no induced path on `k + 1` vertices, then `path G ≤ k`. -/
theorem path_le_of_not_exists_inducedPath_succ (G : SimpleGraph α) (k : ℕ)
    (h : ¬ ∃ e : Fin (k + 1) → α, Function.Injective e ∧
      ∀ i j : Fin (k + 1), G.Adj (e i) (e j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) : path G ≤ k := by
  classical
  apply path_le_of_isInducedPath_length_le G k
  intro l hl
  by_contra hlength
  have hprefix : k + 1 ≤ l.length := by omega
  apply h
  let e : Fin (k + 1) → α := fun i ↦ l.get ⟨i.val, lt_of_lt_of_le i.isLt hprefix⟩
  refine ⟨e, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact congrArg (fun n : Fin l.length ↦ n.val) (hl.1.injective_get hij)
  · intro i j
    simpa only [e] using
      hl.2 ⟨i.val, lt_of_lt_of_le i.isLt hprefix⟩ ⟨j.val, lt_of_lt_of_le j.isLt hprefix⟩

/-- Auxiliary quantity `ecc` used in conjecture 34. -/
noncomputable def ecc (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let s_comp := Finset.univ.filter (fun v => v ∉ S)
  if h : s_comp.Nonempty then
    (s_comp.image (fun v => distToSet G v S)).max' (Finset.Nonempty.image h _)
  else 0

/-- The minimum distance between distinct vertices of $S$:
$\min \{\operatorname{dist}_G(u, v) \mid u, v \in S, u \ne v\}$. Returns `0` when $S$
contains fewer than two vertices. -/
noncomputable def distMin (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if h : pairs.Nonempty then
    (pairs.image (fun p => G.dist p.1 p.2)).min' (Finset.Nonempty.image h _)
  else 0

/-- The **eccentricity of a set** `S`: the maximum, over all vertices `v` of `G`, of the
minimum distance from `v` to any vertex in `S`. (This includes vertices in `S` itself,
which contribute distance `0`.) Returns `0` when `S` is empty.

Unlike `ecc`, which restricts the outer maximum to vertices `v ∉ S`, `eccSet` does
not exclude any vertex; it is the conventional definition of "set eccentricity"
used in DeLaVina's WOWII conjectures 142, 145 and 146.
-/
noncomputable def eccSet (G : SimpleGraph α) (S : Set α) : ℕ :=
  let dists := Finset.univ.image (fun v => distToSet G v S)
  if h : dists.Nonempty then dists.max' h else 0

/-- The maximum distance between two vertices of a set `S`:
$\operatorname{dist}_{\max}(S) = \max\{\operatorname{dist}_G(u,v) \mid u, v \in S\}$.
Returns `0` when `S` is empty or a singleton.

This is DeLaVina's `dist_max(S)` invariant ("distance between maximum degree
vertices" when `S = M`), used in WOWII conjecture 18. It is distinct from
`eccSet`, which measures distances from arbitrary vertices *to* the set. -/
noncomputable def distMaxSet (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let members := Finset.univ.filter (fun v : α => v ∈ S)
  (members ×ˢ members).sup (fun p => G.dist p.1 p.2)

/-- The average distance between distinct vertices of a set `S`:
$\operatorname{dist}_{\operatorname{avg}}(S)$ is the mean of $\operatorname{dist}_G(u, v)$ over
all ordered pairs $(u, v)$ of distinct vertices of $S$. Returns `0` when $S$ contains fewer than
two vertices.

This is DeLaVina's `dist_avg(S)` invariant ("average distance between maximum degree
vertices" when `S = M`), used in WOWII conjecture 23. It is distinct from `distavg`,
which averages the distances from *all* vertices of `G` to the set. -/
noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

/-- The mean of the positive distances from vertices in `S` to vertices in `G`.
Each ordered pair with its first vertex in `S` and positive distance contributes once.
Returns zero if there are no such pairs. -/
noncomputable def distAvgFromSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ Finset.univ).filter (fun p => 0 < G.dist p.1 p.2)
  (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / pairs.card

/-- The minimum, over vertices, of the sum of distances from that vertex to all vertices.
Returns zero on an empty vertex type. -/
noncomputable def minTotalDistance (G : SimpleGraph α) : ℕ :=
  sInf (Set.range fun v : α => ∑ w : α, G.dist v w)

/-- Average distance from all vertices to a given set. -/
noncomputable def distavg (G : SimpleGraph α) (S : Set α) : ℝ :=
  if Fintype.card α > 0 then
    (∑ v ∈ Finset.univ, (distToSet G v S : ℝ)) / (Fintype.card α : ℝ)
  else
    0

/-- The **square** of a graph `G`, denoted `G²`: two distinct vertices are adjacent
iff their distance in `G` is at most 2.

The bound uses the extended distance `SimpleGraph.edist`, which is `⊤` for unreachable
vertices. The natural-valued `SimpleGraph.dist` is `0` there, so it would make distinct
vertices in different components adjacent: the square of the edgeless graph on two vertices
would be the complete graph. -/
def graphSquare (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm.symm _ _ := fun ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩
  loopless.irrefl v := by simp

/-- Check whether four distinct vertices form an induced 4-cycle in `G`.
We test all three perfect-matching pairings of the four vertices to find
a cyclic ordering and verify that the induced subgraph has exactly those 4 edges. -/
noncomputable def isInducedC4 (G : SimpleGraph α) [DecidableRel G.Adj]
    (a b c d : α) : Bool :=
  -- Cyclic orderings up to symmetry: (a-b-c-d), (a-b-d-c), (a-c-b-d)
  let check (p q r s : α) : Bool :=
    G.Adj p q && G.Adj q r && G.Adj r s && G.Adj s p &&
    !G.Adj p r && !G.Adj q s
  check a b c d || check a b d c || check a c b d

/-- Count of induced C₄ subgraphs of `G`. We count ordered 4-tuples `(a,b,c,d)`
of distinct vertices for which `isInducedC4 G a b c d = true`, then divide by
`24 = 4!`.

**Why 24 (and not 8)?** `isInducedC4` tests *all three* perfect-matching
pairings of the four vertices, so any of the `4! = 24` orderings of a fixed
unordered induced 4-cycle satisfies the predicate. Dividing by `8` (the size
of the dihedral group `D₄`) would overcount each induced 4-cycle by a factor
of `3` — once for each of the three cyclic structures `isInducedC4` accepts.
-/
noncomputable def countInducedC4 (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
       isInducedC4 G a b c d = true then 1 else 0) / 24

def bfs_dist_aux (G : SimpleGraph α) [DecidableRel G.Adj] (target : α) : ℕ → ℕ → Finset α → ℕ
  | 0, _, _ => 0
  | fuel + 1, depth, reached =>
    if target ∈ reached then depth
    else bfs_dist_aux G target fuel (depth + 1) (G.bfsStep reached)

/-- Computable graph distance via BFS.
Returns 0 if u = v or if v is unreachable from u. -/
def computable_dist (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) : ℕ :=
  if u = v then 0
  else bfs_dist_aux G v (Fintype.card α) 1 (G.bfsStep {u})

/-- A computable version of `distMin` for a `Finset` of vertices. -/
def computableDistMin (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : ℕ :=
  let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  if h : pairs.Nonempty then
    (pairs.image (fun p => computable_dist G p.1 p.2)).min' (Finset.Nonempty.image h _)
  else 0

/-- Computable average distance as a rational. -/
def computable_avg_dist (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (computable_dist G u v : ℚ)) /
      ((Fintype.card α : ℚ) * ((Fintype.card α : ℚ) - 1))
  else 0


private lemma mem_iterate_bfsStep_dist_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (u w : α) (n : ℕ) (hw : w ∈ G.bfsStep^[n] {u}) : G.dist u w ≤ n := by
  induction n generalizing w with
  | zero => simp at hw; subst hw; simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp] at hw
    simp only [mem_bfsStep] at hw
    rcases hw with hw | ⟨a, ha_mem, hadj⟩
    · exact Nat.le_succ_of_le (ih w hw)
    · by_cases ha : a = u
      · subst ha
        exact le_trans (dist_le (.cons hadj .nil))
          (by simp [Walk.length_cons])
      · by_cases hd : G.dist u a = 0
        · rw [dist_eq_zero_iff_eq_or_not_reachable] at hd
          rcases hd with rfl | hd
          · exact absurd rfl ha
          · have : ¬G.Reachable u w := fun hr =>
              hd (hr.elim (fun p => (p.append (.cons hadj.symm .nil)).reachable))
            rw [dist_eq_zero_of_not_reachable this]; omega
        · obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero hd
          have ha_dist := ih a ha_mem
          exact le_trans (dist_le (p.append (.cons hadj .nil)))
            (by simp [Walk.length_append, Walk.length_cons, Walk.length_nil, hp]; omega)

private lemma dist_le_mem_iterate_bfsStep (G : SimpleGraph α) [DecidableRel G.Adj]
    (u w : α) (n : ℕ) (hdist : G.dist u w ≤ n) (hreach : w = u ∨ G.Reachable u w) :
    w ∈ G.bfsStep^[n] {u} := by
  induction n generalizing w with
  | zero =>
    rcases hreach with rfl | hr
    · exact Finset.mem_singleton_self _
    · have h0 := Nat.le_zero.mp hdist
      rw [dist_eq_zero_iff_eq_or_not_reachable] at h0
      rcases h0 with h0 | h0
      · subst h0; exact Finset.mem_singleton_self _
      · exact absurd hr h0
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp]
    simp only [mem_bfsStep]
    by_cases hle : G.dist u w ≤ n
    · left; exact ih w hle hreach
    · right
      have hdist_eq : G.dist u w = n + 1 := by omega
      obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G.dist u w ≠ 0)
      have hlen : p.length = n + 1 := by omega
      refine ⟨p.getVert n, ?_, ?_⟩
      · exact ih _ (le_trans (dist_le (p.take n))
          (by rw [Walk.take_length]; omega)) (Or.inr (p.take n).reachable)
      · have := p.adj_getVert_succ (show n < p.length from by omega)
        rwa [show n + 1 = p.length from by omega, p.getVert_length] at this

theorem dist_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) :
    G.dist u v = computable_dist G u v := by
  unfold computable_dist
  split_ifs with h
  · subst h; simp [dist_self]
  · symm
    suffices hsuff : ∀ (fuel depth : ℕ) (reached : Finset α),
        (∀ w, w ∈ reached ↔ w ∈ G.bfsStep^[depth] {u}) →
        (∀ d, d < depth → v ∉ G.bfsStep^[d] {u}) →
        fuel + depth ≥ Fintype.card α + 1 →
        G.bfs_dist_aux v fuel depth reached = G.dist u v by
      exact hsuff (Fintype.card α) 1 (G.bfsStep {u})
        (fun w => by simp)
        (fun d hd => by
          have := Nat.lt_of_lt_of_le hd (Nat.le_refl 1)
          interval_cases d; simp [Finset.mem_singleton]; exact Ne.symm h)
        (by omega)
    intro fuel
    induction fuel with
    | zero =>
      intro depth reached h_inv h_not_found h_fuel
      simp [bfs_dist_aux]
      symm; rw [dist_eq_zero_iff_eq_or_not_reachable]
      right; intro hr
      have hpos := hr.pos_dist_of_ne h
      obtain ⟨p, hp_path, hp_len⟩ := hr.exists_path_of_dist
      have : G.dist u v < depth := by
        calc G.dist u v = p.length := hp_len.symm
          _ < Fintype.card α := hp_path.length_lt
          _ < depth := by omega
      exact h_not_found (G.dist u v) this
        (dist_le_mem_iterate_bfsStep G u v _ (le_refl _) (Or.inr hr))
    | succ fuel ih =>
      intro depth reached h_inv h_not_found h_fuel
      simp only [bfs_dist_aux]
      split_ifs with hv
      · -- v ∈ reached = iterate^depth {u}. Show depth = dist u v.
        have hle := mem_iterate_bfsStep_dist_le G u v depth ((h_inv v).mp hv)
        -- dist u v ≥ depth: if dist < depth, v ∈ iterate^(dist u v), contradicts h_not_found
        by_contra hne
        have hlt : G.dist u v < depth := by omega
        have hreach : G.Reachable u v := G.reachable_of_mem_iterate_bfsStep ((h_inv v).mp hv)
        exact h_not_found (G.dist u v) hlt
          (dist_le_mem_iterate_bfsStep G u v _ le_rfl (Or.inr hreach))
      · -- v ∉ reached. Recurse.
        have h_inv' : ∀ w, w ∈ G.bfsStep reached ↔
            w ∈ G.bfsStep^[depth + 1] {u} := by
          intro w
          have heq : G.bfsStep reached = G.bfsStep (G.bfsStep^[depth] {u}) := by
            ext x; simp only [mem_bfsStep, h_inv]
          rw [heq, Function.iterate_succ', Function.comp]
        exact ih (depth + 1) (G.bfsStep reached) h_inv'
          (fun d hd => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
            · exact h_not_found d (by omega)
            · subst hd; rwa [h_inv] at hv)
          (by omega)

/-- `computableDistMin` agrees with `distMin` on a finite vertex set. -/
theorem distMin_eq_computableDistMin (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) : distMin G (S : Set α) = computableDistMin G S := by
  unfold distMin computableDistMin
  simp only [Finset.toFinset_coe]
  split_ifs
  · congr 1
    ext n
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (dist_eq_computable G p.1 p.2).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, dist_eq_computable G p.1 p.2⟩
  · rfl

theorem avg_dist_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] :
    averageDistance G = (computable_avg_dist G : ℝ) := by
  unfold averageDistance computable_avg_dist
  split_ifs with h
  · -- numerator equality
    have hnum : (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) =
        ↑(∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (computable_dist G u v : ℚ)) := by
      push_cast
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      simp [dist_eq_computable]
    rw [hnum]
    push_cast
    ring
  · simp


/-- `distEven G v` counts the vertices at even distance from `v` in `G`. This is
DeLaVina's `dist_even(v)` invariant appearing in several WOWII conjectures.
Distance zero is even, so `v` itself is always counted. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-- The set of pairs of distinct vertices with even distance > 0. -/
noncomputable def evenDistancePairs (G : SimpleGraph α) : Finset (α × α) :=
  Finset.univ.filter (fun p => G.dist p.1 p.2 % 2 = 0 ∧ G.dist p.1 p.2 > 0)

/-- Minimum even distance between distinct vertices in `G`.
    Only positive even distances are considered. Returns 0 if no such distance exists. -/
noncomputable def minEvenDistance (G : SimpleGraph α) : ℕ :=
  letI pairs := G.evenDistancePairs
  if h : pairs.Nonempty then
    letI dists := pairs.image (fun p => G.dist p.1 p.2)
    (dists.min' (Finset.Nonempty.image h _))
  else 0

/-- Maximum even distance between distinct vertices in `G`.
    Only positive even distances are considered. Returns 0 if no such distance exists. -/
noncomputable def maxEvenDistance (G : SimpleGraph α) : ℕ :=
  letI pairs := G.evenDistancePairs
  if h : pairs.Nonempty then
    letI dists := pairs.image (fun p => G.dist p.1 p.2)
    (dists.max' (Finset.Nonempty.image h _))
  else 0

/-- Average even distance between distinct vertices in `G`.
    Only positive even distances are considered. Returns 0 if no such distance exists. -/
noncomputable def averageEvenDistance (G : SimpleGraph α) : ℚ :=
  letI pairs := G.evenDistancePairs
  if pairs.card > 0 then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℚ)) / (pairs.card : ℚ)
  else 0

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Eccentricity.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- The average eccentricity of a graph `G`: the mean of `G.eccent v` over all vertices,
converted to a real number. Returns 0 if the graph has no vertices. -/
noncomputable def averageEccentricity (G : SimpleGraph α) : ℝ :=
  (∑ v : α, (G.eccent v).toNat) / (Fintype.card α : ℝ)

/-- The diameter of a finite graph as a computable natural number: the maximum BFS distance
(`computable_dist`) over all ordered pairs of vertices. -/
def computable_ediam (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun p : α × α => computable_dist G p.1 p.2

/-- For a connected finite graph, the extended diameter `ediam` equals the computable diameter. -/
theorem ediam_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) : G.ediam = (computable_ediam G : ℕ∞) := by
  apply le_antisymm
  · rw [ediam_le_iff]; intro u v
    rw [← (hc.preconnected u v).coe_dist_eq_edist, dist_eq_computable]
    exact_mod_cast Finset.le_sup (f := fun p : α × α => computable_dist G p.1 p.2) (Finset.mem_univ (u, v))
  · obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (α × α)) Finset.univ_nonempty
      (fun p : α × α => computable_dist G p.1 p.2)
    have hp' : computable_ediam G = computable_dist G p.1 p.2 := hp
    rw [hp', ← dist_eq_computable, (hc.preconnected p.1 p.2).coe_dist_eq_edist]
    exact edist_le_ediam

/-- The eccentricity of a vertex `u` in a finite graph as a computable natural number:
the maximum BFS distance (`computable_dist`) from `u` to any vertex. -/
def computable_eccent (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) : ℕ :=
  Finset.univ.sup fun v => computable_dist G u v

/-- The radius of a finite graph as a computable natural number: the minimum, over all vertices,
of the computable eccentricity. -/
def computable_radius (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (computable_eccent G)

/-- For a connected finite graph, the eccentricity `eccent u` equals the computable eccentricity. -/
theorem eccent_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) (u : α) : G.eccent u = (computable_eccent G u : ℕ∞) := by
  apply le_antisymm
  · rw [eccent_le_iff]; intro v
    rw [← (hc.preconnected u v).coe_dist_eq_edist, dist_eq_computable]
    exact_mod_cast Finset.le_sup (f := fun v => computable_dist G u v) (Finset.mem_univ v)
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
      (fun v => computable_dist G u v)
    have hv' : computable_eccent G u = computable_dist G u v := hv
    rw [hv', ← dist_eq_computable, (hc.preconnected u v).coe_dist_eq_edist]
    exact edist_le_eccent

/-- For a connected finite graph, the radius `radius` equals the computable radius. -/
theorem radius_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) : G.radius = (computable_radius G : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨u0, -, hu0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty) (computable_eccent G)
    have h0 : computable_radius G = computable_eccent G u0 := hu0
    rw [h0, ← eccent_eq_computable G hc u0]
    exact radius_le_eccent
  · obtain ⟨u1, hu1⟩ := G.exists_eccent_eq_radius
    rw [← hu1, eccent_eq_computable G hc u1]
    exact_mod_cast Finset.inf'_le (computable_eccent G) (Finset.mem_univ u1)

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Induced.lean from google-deepmind/formal-conjectures, without its header and imports. -/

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

omit [Fintype α] in
/-- An induced subgraph is bipartite exactly when its vertices admit a two-coloring. -/
theorem induce_isBipartite_iff_exists_coloring (G : SimpleGraph α) (s : Finset α) :
    (G.induce s).IsBipartite ↔
      ∃ c : α → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => if hv : v ∈ s then c ⟨v, hv⟩ else 0, ?_⟩
    intro u hu v hv huv
    simp only [dite_eq_left hu, dite_eq_left hv]
    exact c.valid huv
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun v => c v) fun {u v} huv => hc u u.prop v v.prop huv⟩

/-- Computable largest induced bipartite subgraph size via powerset enumeration. -/
def computableLargestInducedBipartiteSubgraphSize (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter fun s : Finset α =>
    ∃ c : α → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v).sup Finset.card

/-- The computable largest induced bipartite subgraph size agrees with the `sSup` definition. -/
theorem largestInducedBipartiteSubgraphSize_eq_computable
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.largestInducedBipartiteSubgraphSize = G.computableLargestInducedBipartiteSubgraphSize := by
  unfold largestInducedBipartiteSubgraphSize computableLargestInducedBipartiteSubgraphSize
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      rw [induce_isBipartite_iff_exists_coloring]
      exact ⟨fun _ => 0, by simp⟩
    · rintro n ⟨s, hs, rfl⟩
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ s),
        (induce_isBipartite_iff_exists_coloring G s).mp hs⟩
  · apply Finset.sup_le
    intro s hs
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · exact ⟨s, (induce_isBipartite_iff_exists_coloring G s).mpr
        (Finset.mem_filter.mp hs).2, rfl⟩

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

/-!
# Largest induced tree

This file defines `largestInducedTreeSize`, the number of vertices in a largest
induced subtree of a graph.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

omit [DecidableEq α] in
/-- The order of any induced tree is bounded by `largestInducedTreeSize`. -/
lemma card_le_largestInducedTreeSize {G : SimpleGraph α} {s : Finset α}
    (hs : (G.induce (s : Set α)).IsTree) :
    s.card ≤ largestInducedTreeSize G := by
  unfold largestInducedTreeSize
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    intro n hn
    obtain ⟨t, rfl, _⟩ := hn
    exact Finset.card_le_univ t
  · exact ⟨s, rfl, hs⟩

omit [DecidableEq α] in
/-- Every finite graph with a vertex has a nonempty induced tree. -/
lemma one_le_largestInducedTreeSize (G : SimpleGraph α) [Nonempty α] :
    1 ≤ largestInducedTreeSize G := by
  classical
  let x : α := Classical.choice (inferInstance : Nonempty α)
  let s : Finset α := {x}
  have hs : (s : Set α) = {x} := by
    simp [s]
  have hT : (G.induce (s : Set α)).IsTree := by
    rw [hs]
    let : Nonempty ↥({x} : Set α) := ⟨⟨x, by simp⟩⟩
    let : Subsingleton ↥({x} : Set α) := ⟨fun a b => by
      apply Subtype.ext
      have ha : (a : α) = x := Set.mem_singleton_iff.mp a.property
      have hb : (b : α) = x := Set.mem_singleton_iff.mp b.property
      exact ha.trans hb.symm⟩
    exact IsTree.of_subsingleton
  have hle := card_le_largestInducedTreeSize hT
  simpa [s] using hle
omit [Fintype α] in
/-- Attaching a new vertex along its unique neighbor in an induced tree gives a larger
induced tree. -/
lemma IsTree.induce_insert_of_unique_adj {G : SimpleGraph α} {s : Finset α} {z a : α}
    (hT : (G.induce (s : Set α)).IsTree)
    (_hz : z ∉ s) (ha : a ∈ s) (hza : G.Adj z a)
    (huniq : ∀ ⦃b : α⦄, b ∈ s → G.Adj z b → b = a) :
    (G.induce ((insert z s : Finset α) : Set α)).IsTree := by
  classical
  constructor
  · have hsconn : (G.induce (s : Set α)).Preconnected := hT.connected.preconnected
    have hzconn : (G.induce ({z} : Set α)).Preconnected := .of_subsingleton
    have hconn := connected_induce_union (v := z) (w := a) (s := ({z} : Set α))
      (t := (s : Set α)) hzconn hsconn (by simp) (by simpa using ha) hza
    rw [Finset.coe_insert]
    simpa only [Set.singleton_union] using hconn
  · intro v c hc
    let e : G.induce ((insert z s : Finset α) : Set α) ↪g G :=
      SimpleGraph.Embedding.induce _
    let q : G.Walk (e v) (e v) := c.map e.toHom
    have hq : q.IsCycle := by
      dsimp [q]
      exact (Walk.isCycle_map_iff_of_injective e.injective).2 hc
    have hq_mem (w : α) (hw : w ∈ q.support) : w ∈ insert z s := by
      dsimp [q] at hw
      rw [Walk.support_map] at hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      change (w' : α) ∈ insert z s
      exact w'.property
    by_cases hzq : z ∈ q.support
    · let r : G.Walk z z := q.rotate z hzq
      have hr : r.IsCycle := by
        dsimp [r]
        exact hq.rotate hzq
      have hrsnd : r.snd ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support 1
      have hrpenultimate : r.penultimate ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support (r.length - 1)
      have hadj_snd : G.Adj z r.snd := r.adj_snd hr.not_nil
      have hadj_penultimate : G.Adj z r.penultimate :=
        (r.adj_penultimate hr.not_nil).symm
      have hsnd : r.snd ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrsnd) with heq | hmem
        · exact (hadj_snd.ne heq.symm).elim
        · exact hmem
      have hpenultimate : r.penultimate ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrpenultimate) with heq | hmem
        · exact (hadj_penultimate.ne heq.symm).elim
        · exact hmem
      exact hr.snd_ne_penultimate <|
        (huniq hsnd hadj_snd).trans (huniq hpenultimate hadj_penultimate).symm
    · have hqs : ∀ w ∈ q.support, w ∈ (s : Set α) := by
        intro w hw
        rcases Finset.mem_insert.mp (hq_mem w hw) with heq | hmem
        · subst w
          exact (hzq hw).elim
        · simpa using hmem
      let qi := q.induce (s : Set α) hqs
      have hqi : qi.IsCycle := by
        apply (Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom)
          (SimpleGraph.Embedding.induce (G := G) (s : Set α)).injective).mp
        rw [show qi.map (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom = q by
          dsimp [qi]
          exact Walk.map_induce q hqs]
        exact hq
      exact hT.isAcyclic qi hqi


omit [Fintype α] in
/-- A shortest walk induces a tree on its support. -/
lemma Walk.induce_support_isTree_of_length_eq_dist {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) :
    (G.induce (p.support.toFinset : Set α)).IsTree := by
  induction p with
  | @nil u =>
      have hset : (↑(Walk.nil : G.Walk u u).support.toFinset : Set α) = {u} := by
        ext
        simp
      have hsingle : (G.induce ({u} : Set α)).IsTree := by
        let : Nonempty ↥({u} : Set α) := ⟨⟨u, by simp⟩⟩
        let : Subsingleton ↥({u} : Set α) := ⟨fun a b => by
          apply Subtype.ext
          have ha : (a : α) = u := by
            simpa only [Set.mem_singleton_iff] using a.property
          have hb : (b : α) = u := by
            simpa only [Set.mem_singleton_iff] using b.property
          exact ha.trans hb.symm⟩
        exact IsTree.of_subsingleton
      rw [hset]
      exact hsingle
  | @cons u v w huv p ih =>
      have hptail : p.length = G.dist v w :=
        length_eq_dist_of_subwalk hp (Walk.isSubwalk_cons p huv)
      have hT := ih hptail
      have hpath : (p.cons huv).IsPath :=
        (p.cons huv).isPath_of_length_eq_dist hp
      have hu_not : u ∉ p.support.toFinset := by
        simpa using (List.nodup_cons.mp hpath.support_nodup).1
      have huniq : ∀ ⦃b : α⦄, b ∈ p.support.toFinset → G.Adj u b → b = v := by
        intro b hb hub
        have hbmem : b ∈ p.support := by simpa using hb
        obtain ⟨i, hi, hib⟩ := List.mem_iff_getElem.mp hbmem
        have hget : p.getVert i = b := by
          rw [← p.support_getElem_eq_getVert hi, hib]
        have hi_le : i ≤ p.length := by
          have hlen := p.length_support
          omega
        have hub' : G.Adj u (p.getVert i) := by simpa [hget] using hub
        let r : G.Walk u w := (p.drop i).cons hub'
        have hdistle : G.dist u w ≤ r.length := G.dist_le r
        have hlen : (p.cons huv).length ≤ r.length := by simpa [hp] using hdistle
        have hi0 : i = 0 := by
          simp only [Walk.length_cons, r, Walk.drop_length] at hlen
          omega
        subst i
        simpa using hget.symm
      have hsupp : (Walk.cons huv p).support.toFinset = insert u p.support.toFinset := by
        simp
      rw [hsupp]
      exact hT.induce_insert_of_unique_adj hu_not (by simp) huv huniq

/-- Removing one vertex from a shortest cycle gives an induced tree. -/
theorem girth_sub_one_le_largestInducedTreeSize (G : SimpleGraph α)
    (hcyc : ¬ G.IsAcyclic) :
    G.girth - 1 ≤ largestInducedTreeSize G := by
  classical
  obtain ⟨v, c, hc, hc_length⟩ := G.exists_girth_eq_length.mpr hcyc
  let p := c.tail.dropLast
  let s : Finset α := p.support.toFinset
  have hthree : 3 ≤ G.girth := hc.three_le_length.trans_eq hc_length.symm
  have hc_tail_path : c.tail.IsPath := by
    rw [Walk.isPath_def, c.support_tail_of_not_nil hc.not_nil]
    exact hc.support_nodup
  have hp_path : p.IsPath := by
    exact Walk.isPath_of_isSubwalk
      (Walk.isSubwalk_take c.tail (c.tail.length - 1)) hc_tail_path
  have hp_length : p.length = G.girth - 2 := by
    dsimp [p, Walk.dropLast]
    rw [Walk.take_length, Nat.min_eq_left (Nat.sub_le _ _)]
    have hlen := c.length_tail_add_one hc.not_nil
    rw [← hc_length] at hlen
    omega
  have hs_card : s.card = G.girth - 1 := by
    dsimp [s]
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_length]
    omega
  have hp_tree : (G.induce (s : Set α)).IsTree := by
    constructor
    · have hs_set : (s : Set α) = {y : α | y ∈ p.support} := by
        ext y
        simp [s]
      rw [hs_set]
      exact p.connected_induce_support
    · intro x d hd
      let e : G.induce (s : Set α) ↪g G := SimpleGraph.Embedding.induce _
      let q : G.Walk (e x) (e x) := d.map e.toHom
      have hq : q.IsCycle := by
        dsimp [q]
        exact (Walk.isCycle_map_iff_of_injective e.injective).2 hd
      have hd_tail_path : d.tail.IsPath := by
        rw [Walk.isPath_def, d.support_tail_of_not_nil hd.not_nil]
        exact hd.support_nodup
      have hd_length_le : d.length ≤ Fintype.card (s : Set α) := by
        have hlt := hd_tail_path.length_lt
        have hlen := d.length_tail_add_one hd.not_nil
        omega
      have hq_length : q.length = d.length := by
        simp [q]
      have hg_le : G.girth ≤ q.length := hq.girth_le_length
      have hs_type_card : Fintype.card (s : Set α) = s.card := by
        simp
      rw [hq_length] at hg_le
      rw [hs_type_card, hs_card] at hd_length_le
      omega
  have hbound := card_le_largestInducedTreeSize hp_tree
  omega

omit [Fintype α] in
/-- Every pair of vertices in a connected graph lies in an induced tree. -/
lemma Connected.exists_induced_tree_containing_pair {G : SimpleGraph α}
    (hG : G.Connected) (x y : α) :
    ∃ s : Finset α, x ∈ s ∧ y ∈ s ∧ (G.induce (s : Set α)).IsTree := by
  obtain ⟨p, _, hp⟩ := hG.exists_path_of_dist x y
  refine ⟨p.support.toFinset, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact Walk.induce_support_isTree_of_length_eq_dist p hp

omit [DecidableEq α] in
/-- A nonempty family of induced trees with prescribed vertices has a largest member. -/
lemma exists_maximum_induced_tree_containing (G : SimpleGraph α) (r : Finset α)
    (hr : ∃ s : Finset α, r ⊆ s ∧ (G.induce (s : Set α)).IsTree) :
    ∃ s : Finset α,
      r ⊆ s ∧
      (G.induce (s : Set α)).IsTree ∧
      ∀ t : Finset α, r ⊆ t →
        (G.induce (t : Set α)).IsTree → t.card ≤ s.card := by
  let A : Set (Finset α) :=
    {s | r ⊆ s ∧ (G.induce (s : Set α)).IsTree}
  have hAfin : A.Finite := Set.toFinite A
  have hAne : A.Nonempty := by
    obtain ⟨s, hrs, hT⟩ := hr
    exact ⟨s, hrs, hT⟩
  obtain ⟨s, hsA, hmax⟩ := Set.exists_max_image A Finset.card hAfin hAne
  dsimp [A] at hsA hmax
  refine ⟨s, hsA.1, hsA.2, ?_⟩
  intro t hrt hT
  exact hmax t ⟨hrt, hT⟩

/-- A nonempty proper vertex set in a connected graph has an edge across its boundary. -/
lemma Connected.exists_adj_finset_compl {G : SimpleGraph α}
    (hG : G.Connected) {s : Finset α} (hs : s.Nonempty) (hsu : s ≠ Finset.univ) :
    ∃ z ∉ s, ∃ a ∈ s, G.Adj z a := by
  obtain ⟨u, hu⟩ := hs
  have hzex : ∃ z : α, z ∉ s := by
    by_contra hn
    push Not at hn
    apply hsu
    exact Finset.eq_univ_of_forall hn
  obtain ⟨z, hz⟩ := hzex
  obtain ⟨p⟩ := hG u z
  obtain ⟨d, _, hd_in, hd_out⟩ :=
    p.exists_boundary_dart (s : Set α) (by simpa) (by simpa)
  exact ⟨d.snd, by simpa using hd_out, d.fst, by simpa using hd_in, d.adj.symm⟩

/-- A boundary vertex of a largest prescribed induced tree has two neighbors in the tree. -/
lemma exists_two_adj_of_maximum_induced_tree_containing
    {G : SimpleGraph α} {r s : Finset α}
    (hG : G.Connected) (hrs : r ⊆ s) (hs : s.Nonempty)
    (hT : (G.induce (s : Set α)).IsTree)
    (hmax : ∀ t : Finset α, r ⊆ t →
      (G.induce (t : Set α)).IsTree → t.card ≤ s.card)
    (hsu : s ≠ Finset.univ) :
    ∃ z ∉ s, ∃ a ∈ s, ∃ b ∈ s,
      a ≠ b ∧ G.Adj z a ∧ G.Adj z b := by
  obtain ⟨z, hz, a, ha, hza⟩ := hG.exists_adj_finset_compl hs hsu
  by_cases hex : ∃ b ∈ s, b ≠ a ∧ G.Adj z b
  · obtain ⟨b, hb, hba, hzb⟩ := hex
    exact ⟨z, hz, a, ha, b, hb, hba.symm, hza, hzb⟩
  · have huniq : ∀ ⦃b : α⦄, b ∈ s → G.Adj z b → b = a := by
      intro b hb hzb
      by_contra hba
      exact hex ⟨b, hb, hba, hzb⟩
    have hT' := hT.induce_insert_of_unique_adj hz ha hza huniq
    have hrs' : r ⊆ insert z s := by
      intro v hv
      exact Finset.mem_insert_of_mem (hrs hv)
    have hle := hmax (insert z s) hrs' hT'
    have hcard := Finset.card_insert_of_notMem hz
    omega

/-- Two leaves outside the boundary cycle force an extra two vertices in the induced tree. -/
lemma IsTree.girth_add_one_le_card_of_two_leaves_of_two_adj
    {G : SimpleGraph α} [DecidableRel G.Adj] {s : Finset α}
    (hT : (G.induce (s : Set α)).IsTree)
    {x y z a b : α}
    (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y)
    (hx : G.degree x = 1) (hy : G.degree y = 1)
    (hz : z ∉ s) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hza : G.Adj z a) (hzb : G.Adj z b) :
    G.girth + 1 ≤ s.card := by
  let e : G.induce (s : Set α) ↪g G := SimpleGraph.Embedding.induce _
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path ⟨a, by simpa⟩ ⟨b, by simpa⟩
  let q : G.Walk a b := p.map e.toHom
  have hq : q.IsPath := by
    dsimp [q]
    exact (Walk.isPath_map_iff_of_injective e.injective).2 hp
  have hq_s : ∀ w ∈ q.support, w ∈ s := by
    intro w hw
    change w ∈ (p.map e.toHom).support at hw
    rw [Walk.support_map] at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    exact w'.property
  have hzq : z ∉ q.support := fun hzmem => hz (hq_s z hzmem)
  let r : G.Walk a z := q.concat hzb.symm
  have hr : r.IsPath := hq.concat hzq hzb.symm
  have hclose : s(z, a) ∉ r.edges := by
    intro he
    dsimp [r] at he
    simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact hzq (q.fst_mem_support_of_mem_edges he)
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
      rcases he with ⟨hzb', haz⟩ | ⟨_, hab'⟩
      · exact hza.ne haz.symm
      · exact hab hab'
  let c : G.Walk z z := r.cons hza
  have hc : c.IsCycle := by
    dsimp [c]
    exact (Walk.cons_isCycle_iff r hza).2 ⟨hr, hclose⟩
  have hsubx : (G.neighborSet x).Subsingleton := by
    obtain ⟨nx, hnx, huniqx⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    intro u hu v hv
    exact (huniqx u hu).trans (huniqx v hv).symm
  have hsuby : (G.neighborSet y).Subsingleton := by
    obtain ⟨ny, hny, huniqy⟩ := degree_eq_one_iff_existsUnique_adj.mp hy
    intro u hu v hv
    exact (huniqy u hu).trans (huniqy v hv).symm
  have hxz : x ≠ z := fun hxz => hz (hxz ▸ hxs)
  have hyz : y ≠ z := fun hyz => hz (hyz ▸ hys)
  have hxnot : x ∉ c.support :=
    hc.isTrail.not_mem_support_of_subsingleton_neighborSet hxz hxz hsubx
  have hynot : y ∉ c.support :=
    hc.isTrail.not_mem_support_of_subsingleton_neighborSet hyz hyz hsuby
  have hqC : ∀ ⦃w : α⦄, w ∈ q.support → w ∈ c.support := by
    intro w hw
    have hwr : w ∈ r.support := by
      dsimp [r]
      exact q.support_subset_support_concat hzb.symm hw
    dsimp [c]
    exact r.support_subset_support_cons hza hwr
  have hqsub : q.support.toFinset ⊆ (s.erase x).erase y := by
    intro w hw
    have hwq : w ∈ q.support := by simpa using hw
    have hws : w ∈ s := hq_s w hwq
    have hwx : w ≠ x := by
      intro hwx
      subst w
      exact hxnot (hqC hwq)
    have hwy : w ≠ y := by
      intro hwy
      subst w
      exact hynot (hqC hwq)
    simp [hws, hwx, hwy]
  have hqcard : q.support.toFinset.card = q.length + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, q.length_support]
  have hy_erase : y ∈ s.erase x := by simp [hys, hxy.symm]
  have hcard := Finset.card_le_card hqsub
  rw [hqcard, Finset.card_erase_of_mem hy_erase,
    Finset.card_erase_of_mem hxs] at hcard
  have hclen : c.length = q.length + 2 := by simp [c, r]
  have hg := hc.girth_le_length
  omega

/-- Two distinct leaves in a connected cyclic graph yield an induced tree of order at least girth plus one. -/
lemma girth_add_one_le_largestInducedTreeSize_of_two_leaves
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hcyc : ¬ G.IsAcyclic)
    {x y : α} (hxy : x ≠ y)
    (hx : G.degree x = 1) (hy : G.degree y = 1) :
    G.girth + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨t, hxt, hyt, hTt⟩ :=
    Connected.exists_induced_tree_containing_pair hG x y
  have hr : ∃ u : Finset α,
      ({x, y} : Finset α) ⊆ u ∧ (G.induce (u : Set α)).IsTree := by
    refine ⟨t, ?_, hTt⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hxt
    · have hvy : v = y := Finset.mem_singleton.mp hv
      subst v
      exact hyt
  obtain ⟨s, hrs, hT, hmax⟩ :=
    exists_maximum_induced_tree_containing G {x, y} hr
  have hxs : x ∈ s := hrs (by simp)
  have hys : y ∈ s := hrs (by simp)
  have hs : s.Nonempty := ⟨x, hxs⟩
  have hsu : s ≠ Finset.univ := by
    intro hsu
    subst s
    have hset : (↑(Finset.univ : Finset α) : Set α) = Set.univ := by
      ext v
      simp
    rw [hset] at hT
    have hTuniv : (G.induce Set.univ).IsTree := hT
    have hGtree : G.IsTree := (induceUnivIso G).isTree_iff.mp hTuniv
    exact hcyc hGtree.isAcyclic
  obtain ⟨z, hz, a, ha, b, hb, hab, hza, hzb⟩ :=
    exists_two_adj_of_maximum_induced_tree_containing
      hG hrs hs hT hmax hsu
  have hbound : G.girth + 1 ≤ s.card :=
    IsTree.girth_add_one_le_card_of_two_leaves_of_two_adj
      hT hxs hys hxy hx hy hz ha hb hab hza hzb
  exact hbound.trans (card_le_largestInducedTreeSize hT)
end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

namespace SimpleGraph
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The maximum cardinality among all independent sets `s`
    that maximize the quantity `|s| - |N(s)|`, where `N(s)`
    is the neighborhood of the set `s`. -/
noncomputable def aprime (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  letI indep_sets : Finset (Finset α) := univ.powerset.filter (fun s => G.IsIndepSet (s : Set α))
  letI diff (s : Finset α) : ℤ := (s.card : ℤ) - (⋃ v ∈ (s : Set α), G.neighborSet v).toFinset.card
  letI max_diff := (indep_sets.image diff).max
  letI critical_sets := indep_sets.filter (fun s ↦ diff s = max_diff.getD 0)
  letI max_card := (critical_sets.image Finset.card).max
  (max_card.getD 0 : ℝ)

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods.
-/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

/-- The same quantity under a different name, used in some conjectures.
-/
noncomputable abbrev l_avg (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

/-- Computable independence number via powerset enumeration. -/
def computable_indep_num (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun s : Finset α =>
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬G.Adj u v)).sup Finset.card

/-- Equivalence between computable and noncomputable independence number. -/
theorem indep_num_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.indepNum = computable_indep_num G := by
  unfold SimpleGraph.indepNum SimpleGraph.computable_indep_num
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      simp [SimpleGraph.IsIndepSet]
    · rintro n ⟨s, hs⟩
      calc n = s.card := hs.card_eq.symm
        _ ≤ _ := Finset.le_sup ?_
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, fun u hu v hv huv =>
        hs.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv⟩
  · apply Finset.sup_le
    intro s hs
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    · simp only [Set.mem_ofPred_eq]
      exact ⟨s, ⟨fun x hx y hy hne =>
        (Finset.mem_filter.mp hs).2 x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne,
        rfl⟩⟩

/-- Maximum local independence number over all vertices.
    For each vertex, we compute the independence number of the subgraph
    induced by its neighbors, and take the maximum over all vertices. -/
noncomputable def maxLocalIndependence (G : SimpleGraph α) : ℕ :=
  let locals := Finset.univ.image (fun v => (G.induce (G.neighborSet v)).indepNum)
  (locals.max).getD 0

/-- Minimum local independence number over all vertices.
    For each vertex, we compute the independence number of the subgraph
    induced by its neighbors, and take the minimum over all vertices. -/
noncomputable def minLocalIndependence (G : SimpleGraph α) : ℕ :=
  let locals := Finset.univ.image (fun v => (G.induce (G.neighborSet v)).indepNum)
  (locals.min).getD 0

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- A vertex set is 2-independent when its induced graph has maximum degree
at most one. -/
def IsTwoIndependent (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 1

/-- Maximum cardinality of an independent subset contained in `B`. -/
noncomputable def indepNumOn (G : SimpleGraph α) [DecidableRel G.Adj]
    (B : Finset α) : ℕ :=
  by
    classical
    exact (B.powerset.filter fun (A : Finset α) => G.IsIndepSet (A : Set α)).sup card

/-- Maximum cardinality of a 2-independent vertex set. -/
noncomputable def alphaTwo (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  by
    classical
    exact (Finset.univ.powerset.filter fun S => IsTwoIndependent G S).sup card

/-- The set of vertices of degree at most two. -/
def lowDegreeLayer (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter fun v => G.degree v ≤ 2

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The vertices of degree exactly `d`. -/
def verticesOfDegree (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℕ) : Set α :=
  {v | G.degree v = d}

/-- The average degree of `G`. -/
noncomputable def averageDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ  :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/--
The maximum number of occurrences of any term of the degree sequence of `G`.
-/
noncomputable def degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI degs := degreeSequence G
  (List.max? (degs.map (fun d => degs.count d))).getD 0

/-- Infinite graphs: definitions for max degree and clique number so that the maximum
degree of a graph with unbounded degree is
`∞` rather than 0.
-/
noncomputable
def edegree {V : Type*} (G : SimpleGraph V) (v : V) : ℕ∞ := (G.neighborSet v).encard

noncomputable
def emaxDegree {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨆ v, G.edegree v

/-- Cardinality of the union of the neighbourhoods of the ends of the non-edge `e`. -/
def non_edge_neighborhood_card (G : SimpleGraph α) [DecidableRel G.Adj] (e : Sym2 α) : ℕ :=
  Sym2.lift ⟨fun u v => (G.neighborFinset u ∪ G.neighborFinset v).card,
    fun u v => by simp [Finset.union_comm]⟩ e

/-- Minimum size of the neighbourhood of a non-edge of `G`. -/
noncomputable def NG (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let non_edges := (compl G).edgeFinset
  if h : non_edges.Nonempty then
    let neighbor_sizes := non_edges.image (non_edge_neighborhood_card G)
    (neighbor_sizes.min' (Finset.Nonempty.image h _))
  else
    (Fintype.card α : ℝ)

noncomputable def S (G : SimpleGraph α) : ℝ :=
  open scoped Classical in
  let card := Fintype.card α
  if card < 2 then 0 else
    let degrees := Multiset.ofList (List.map (fun v => G.degree v) Finset.univ.toList)
    let sorted_degrees := degrees.sort (· ≤ ·)
    ↑((sorted_degrees[card - 2]?).getD 0)

/-- The **second-smallest degree** of `G`'s degree sequence — DeLaVina's `σ(G)`
per the WOWII definitions popup (defEntry 65): "order the degree sequence in
nondecreasing order `d₁ ≤ d₂ ≤ … ≤ dₙ`, the second smallest degree of the
sequence is the 2nd entry". For graphs with `n ≤ 1` we conventionally
return `0`. -/
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

omit [DecidableEq α] in
/-- In a nontrivial preconnected finite graph, second-smallest degree one forces two leaves. -/
lemma exists_distinct_degree_one_of_secondSmallestDegree_eq_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Preconnected)
    (hσ : secondSmallestDegree G = 1) :
    ∃ x y : α, x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  obtain ⟨a, b, tail, hds⟩ : ∃ a b tail, ds = a :: b :: tail := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a rest =>
        cases hrest : rest with
        | nil => simp [h, hrest] at hlen
        | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hb : b = 1 := by
    simpa [secondSmallestDegree, ds, hds] using hσ
  have hsorted : ds.Pairwise (· ≤ ·) := by
    simp [ds, degreeSequence]
  have hab : a ≤ b := by
    simpa [hds] using hsorted.rel_get_of_lt (a := ⟨0, by simp [hds]⟩)
      (b := ⟨1, by simp [hds]⟩) (by simp)
  have ha_mem : a ∈ ds := by
    simp [hds]
  have ha_pos : 0 < a := by
    have ha_map : a ∈ Finset.univ.val.map (fun v : α => G.degree v) := by
      simpa [ds, degreeSequence] using ha_mem
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha_map
    exact hG.degree_pos_of_nontrivial v
  have ha : a = 1 := by
    omega
  have hcount : 2 ≤ ds.count 1 := by
    simp [hds, ha, hb]
  have hcoeds : (↑ds : Multiset ℕ) =
      Finset.univ.val.map (fun v : α => G.degree v) := by
    simp [ds, degreeSequence]
  have hcountm :
      2 ≤ (Finset.univ.val.map (fun v : α => G.degree v)).count 1 := by
    rw [← hcoeds, Multiset.coe_count]
    exact hcount
  have hleaves : 2 ≤ (Finset.univ.filter fun v : α => G.degree v = 1).card := by
    rw [Multiset.count_map] at hcountm
    simpa only [← Finset.filter_val, Finset.card_val, eq_comm] using hcountm
  have htwo : 1 < (Finset.univ.filter fun v : α => G.degree v = 1).card := by
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
  exact ⟨x, y, hxy, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
/-- The number of triangles (3-cliques) of `G` incident to vertex `v`:
the number of 3-element cliques containing `v`. -/
noncomputable def numTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

/-- The length of a graph: the square root of the sum of the squares of degrees. -/
noncomputable def degreeL2Norm (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt (∑ v, (G.degree v : ℝ) ^ 2)

/-- The number of vertices of degree k in `G`. -/
def countDegreeK (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => G.degree v = k)).card

/-- The Szekeres–Wilf number of `G`: the largest minimum degree of a nonempty induced subgraph.
Taking all subgraphs instead of induced ones gives the same value. It is `0` when `G` has no
vertices. -/
def szekeresWilfNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.powerset.sup fun S =>
    if h : S.Nonempty then S.inf' h fun v => (S.filter (G.Adj v)).card else 0

example : (⊤ : SimpleGraph (Fin 4)).szekeresWilfNumber = 3 := by decide +kernel

example : (⊥ : SimpleGraph (Fin 4)).szekeresWilfNumber = 0 := by decide +kernel

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/AnnihilationNumber.lean from google-deepmind/formal-conjectures, without its header and imports. -/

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

/--
Computes the annihilation number of a graph G.

It calculates the degree sequence, sorts it ascendingly, and finds the largest prefix length 'k'
(where `0 ≤ k ≤ |V(G)|`) such that the sum of the prefix is less than or equal to the sum of the corresponding suffix.
-/
noncomputable def annihilationNumber' (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- 1. Get the degree sequence sorted in ascending order.
  -- G.degree_list returns the list of degrees.
  letI degrees := (Finset.univ.val.map fun v => G.degree v).sort (· ≤ ·)

  -- 2. Define the condition for the annihilation number.
  -- k represents the number of smallest degrees considered (the length of the prefix).
  letI condition (k : ℕ) : Bool := (degrees.take k).sum ≤ (degrees.drop k).sum

  -- 3. Find the maximum k in {0, ..., n} satisfying the condition.
  -- List.range (n + 1) generates the list [0, 1, ..., n].
  letI candidates := (List.range (Fintype.card α + 1)).filter condition

  -- 4. Return the maximum candidate.
  -- The list of candidates is guaranteed to be non-empty because k=0 always satisfies
  -- the condition (0 ≤ sum of all degrees).
  candidates.getLast!

set_option linter.unusedSectionVars false in
-- TODO(Paul-Lez): debug the issue with the unused variable linter...
proof_wanted annihilationNumberEq (G : SimpleGraph α) [DecidableRel G.Adj] :
    annihilationNumber G = annihilationNumber' G

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

/-!
Dominating sets and domination numbers

This file introduces dominating sets and related invariants.

Main definitions

* `SimpleGraph.IsDominating`   : A set of vertices that dominates all vertices.
* `SimpleGraph.IsNDominatingSet` : A dominating set with `n` vertices.
* `SimpleGraph.dominationNumber` : The domination number of a graph.
* `SimpleGraph.IsTotalDominating` : A total dominating set.
* `SimpleGraph.IsTotalNDominatingSet` : A total dominating set with `n` vertices.
* `SimpleGraph.totalDominationNumber` : The total domination number.
* `SimpleGraph.IsKDominating` : A set such that every vertex outside it has `k` neighbours in it.
* `SimpleGraph.kDominationNumber` : The `k`-domination number.

Future work should extend this file with connected, independent, and power
variants as well as domination-related lemmas.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-! ### Dominating sets -/

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-! ### Domination number -/

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

/-- Computable domination number via powerset enumeration. -/
def computable_dom_num (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun D : Finset α =>
    ∀ v : α, v ∈ D ∨ ∃ w ∈ D, G.Adj v w)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
       fun v => Or.inl (Finset.mem_univ v)⟩⟩
    Finset.card

/-! ### Total domination -/

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-! ### Connected domination -/

/-- A set is a connected dominating set if it is dominating and induces a
connected subgraph. -/
def IsConnectedDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsDominating D ∧ (G.induce D).Connected

/-- The connected domination number of `G`. -/
noncomputable def connectedDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsConnectedDominating (D : Set α) ∧ D.card = n}

/-! ### Independent domination -/

def IsIndepDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsIndepSet D ∧ G.IsDominating D

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-! ### `k`-domination -/

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

omit [Fintype α] [DecidableEq α] in
/-- A `k`-dominating set bounds the `k`-domination number. -/
lemma kDominationNumber_le_of_isKDominating (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    {D : Finset α} (hD : G.IsKDominating k D) : G.kDominationNumber k ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

omit [DecidableEq α] in
/-- The vertex set is `k`-dominating, so the `k`-domination number is at most the order. -/
lemma kDominationNumber_le_card (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    G.kDominationNumber k ≤ Fintype.card α :=
  kDominationNumber_le_of_isKDominating G (D := Finset.univ) (by simp [IsKDominating])

example : (⊤ : SimpleGraph (Fin 3)).IsKDominating 2 {0, 1} := by decide

example : ¬ (⊤ : SimpleGraph (Fin 3)).IsKDominating 2 {0} := by decide

/-! ### Vertex and edge covers -/

/-- A set of edges is an edge cover if every vertex is incident to some edge in it. -/
def IsEdgeCover (G : SimpleGraph α) (M : Set (Sym2 α)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ v, ∃ e ∈ M, v ∈ e

/-- The minimum edge cover number of `G`. -/
noncomputable def edgeCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsEdgeCover (M : Set (Sym2 α)) ∧ M.card = n}

/-! ### Edge domination -/

def edgesAdjacent (e e' : Sym2 α) : Prop := ∃ v, v ∈ e ∧ v ∈ e'

def IsEdgeDominating (G : SimpleGraph α) (M : Set (Sym2 α)) : Prop :=
  ∀ ⦃e⦄, e ∈ G.edgeSet → e ∈ M ∨ ∃ e' ∈ M, edgesAdjacent e e'

@[mk_iff]
structure IsNEdgeDominatingSet (n : ℕ) (M : Finset (Sym2 α)) : Prop where
  isDominating : G.IsEdgeDominating (M : Set (Sym2 α))
  card_eq : M.card = n

noncomputable def edgeDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsNEdgeDominatingSet n M}

/-! ### Domination equivalence -/

theorem dom_num_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] :
    dominationNumber G = computable_dom_num G := by
  unfold SimpleGraph.dominationNumber SimpleGraph.computable_dom_num
  apply le_antisymm
  · apply csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩
    simp only [Set.mem_ofPred_eq]
    obtain ⟨D, hD_mem, hD_card⟩ := Finset.exists_mem_eq_inf' _ Finset.card
    exact ⟨D, hD_card ▸ ⟨(Finset.mem_filter.mp hD_mem).2, rfl⟩⟩
  · apply le_csInf
    · exact ⟨Fintype.card α, Finset.univ,
        ⟨fun v => Or.inl (Finset.mem_univ v), Finset.card_univ⟩⟩
    · intro b hb
      obtain ⟨D, hD⟩ := hb
      rw [← hD.card_eq]
      exact Finset.inf'_le _
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          hD.isDominating⟩)

/-! ### Domination number of Cartesian products -/

omit [DecidableEq α] in
/-- The set `Finset.univ` is a dominating set of any graph, so the set of sizes of dominating
sets is nonempty and `dominationNumber` is attained by some dominating set. -/
lemma exists_isNDominatingSet_dominationNumber
    (G : SimpleGraph α) :
    ∃ D : Finset α, G.IsNDominatingSet G.dominationNumber D := by
  have hne : {n | ∃ D : Finset α, G.IsNDominatingSet n D}.Nonempty :=
    ⟨_, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), rfl⟩⟩
  exact Nat.sInf_mem hne

omit [Fintype α] [DecidableEq α] in
/-- If `D` is a dominating set of `G` with `n` elements then `γ(G) ≤ n`. -/
lemma dominationNumber_le_of_isDominating
    (G : SimpleGraph α) (D : Finset α) (hD : G.IsDominating D) :
    G.dominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/--
**Projection bound: `γ(G) ≤ γ(G □ H)` whenever `H` has a vertex.**

Projecting a dominating set of `G □ H` onto the first coordinate yields a dominating set of
`G` of no larger size: a vertex `(v, b)` is dominated by some `(w, c)` with either `v = w`
(so `v` lies in the projection) or `G.Adj v w` (so `v` is dominated by `w` in the projection).
-/
theorem dominationNumber_le_dominationNumber_boxProd
    {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  refine le_trans (dominationNumber_le_of_isDominating G (D.image Prod.fst) ?_) ?_
  · intro v
    obtain ⟨b⟩ := ‹Nonempty β›
    rcases hD (v, b) with h | ⟨⟨w, c⟩, hw, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp h)))
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hvw, -⟩ | ⟨-, hvw⟩
      · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)),
          hvw⟩
      · obtain rfl : v = w := hvw
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)))
  · exact hcard ▸ Finset.card_image_le

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

open Finset List

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

/-- A finite set of edges `M` is a *matching* of `G` if every element of `M` is
an edge of `G` and any two edges of `M` are equal or share no vertex (no vertex
is covered twice). -/
def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

instance (G : SimpleGraph α) [DecidableRel G.Adj] (M : Finset (Sym2 α)) :
    Decidable (G.IsEdgeMatching M) := by
  unfold IsEdgeMatching; infer_instance

/-- A matching `M` of `G` is *maximal* if no further edge of `G` can be added to
`M` while keeping the matching property. -/
def IsMaximalEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  G.IsEdgeMatching M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ G.IsEdgeMatching (insert e M)

instance (G : SimpleGraph α) [DecidableRel G.Adj] (M : Finset (Sym2 α)) :
    Decidable (G.IsMaximalEdgeMatching M) := by
  unfold IsMaximalEdgeMatching; infer_instance

/-- In a finite graph, twice the number of edges of any matching is at most the number of
vertices: each edge contributes two distinct vertices, and a matching's edges are vertex-disjoint. -/
theorem matching_card_bound (G : SimpleGraph α) (M : Subgraph G) [Fintype ↥M.edgeSet]
    (h : M.IsMatching) : 2 * M.edgeSet.toFinset.card ≤ Fintype.card α := by
  have hdisj : ∀ e ∈ M.edgeSet.toFinset, ∀ f ∈ M.edgeSet.toFinset, e ≠ f →
      Disjoint e.toFinset f.toFinset := by
    intro e he f hf hef
    rw [Set.mem_toFinset] at he hf
    rw [Finset.disjoint_left]; intro x hxe hxf
    rw [Sym2.mem_toFinset] at hxe hxf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    rw [Subgraph.mem_edgeSet] at he hf
    apply hef; rw [h.eq_of_adj_left he hf]
  have hcard2 : ∀ e ∈ M.edgeSet.toFinset, e.toFinset.card = 2 := by
    intro e he; rw [Set.mem_toFinset] at he
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset he))
  calc 2 * M.edgeSet.toFinset.card
      = ∑ e ∈ M.edgeSet.toFinset, e.toFinset.card := by
        rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]; omega
    _ = (M.edgeSet.toFinset.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card α := by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)

end SimpleGraph

end

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Residue.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-!
## Residue
The residue of a graph is the number of zeros remaining after iteratively applying the Havel-Hakimi
algorithm to the degree sequence until all remaining degrees are zero.
-/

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

/-! Verbatim copy of FormalConjecturesForMathlib/Combinatorics/SimpleGraph/WellTotallyDominated.lean from google-deepmind/formal-conjectures, without its header and imports. -/

@[expose] public section

/-!
# Well totally dominated graphs

A *total dominating set* of `G` is a set `S` of vertices such that every vertex of `G`
(including vertices in `S`) has a neighbor in `S`. A total dominating set `S` is
*minimal* if no proper subset of `S` is also a total dominating set.

A graph `G` is *well totally dominated* if every minimal total dominating set has the
same cardinality; equivalently, the total domination number equals the maximum
cardinality of a minimal total dominating set.

The *pendant vertices* (also called *leaves*) of `G` are the vertices of degree 1.
-/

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

/-- The set of pendant vertices (leaves) of `G`: vertices of degree 1. -/
noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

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
