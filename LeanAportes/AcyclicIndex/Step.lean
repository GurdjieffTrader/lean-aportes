/-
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

public import LeanAportes.AcyclicIndex.Conflict

@[expose] public section

/-! One step of the algorithm. The uncoloured edge picked first is coloured with the colour chosen by
the input among the allowed ones. If this closes a bichromatic cycle, the edge and all the edges of
the cycle except the two after it are uncoloured, and the cycle is recorded. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ends of an edge, in a fixed order. -/
noncomputable def ends (e : Sym2 V) : V × V := Quot.out e

omit [Fintype V] [DecidableEq V] in
lemma mk_ends (e : Sym2 V) : s((ends e).1, (ends e).2) = e := Quot.out_eq e

omit [Fintype V] in
/-- The edge picked first. -/
noncomputable def pick (X : Finset (Sym2 V)) : Option (Sym2 V) := X.toList.head?

omit [Fintype V] in
lemma pick_mem {X : Finset (Sym2 V)} {e : Sym2 V} (h : pick X = some e) : e ∈ X := by
  have := List.mem_of_mem_head? h
  simpa using this

omit [Fintype V] in
lemma pick_eq_none {X : Finset (Sym2 V)} : pick X = none ↔ X = ∅ := by
  simp [pick, Finset.toList_eq_nil]

/-- Uncolour the edges of a list. -/
def uncolour {K : ℕ} (Φ : PCol K V) (S : List (Sym2 V)) : PCol K V :=
  fun e => if e ∈ S then none else Φ e

/-- The colouring after colouring `e` with the colour chosen by `f`. -/
noncomputable def coloured {K R : ℕ} (Φ : PCol K V) (e : Sym2 V) (f : Fin R) : PCol K V :=
  Function.update Φ e (pickCol (allowed Φ (ends e).1 (ends e).2) f)

open Classical in
/-- One step of the algorithm at the edge `e`. -/
noncomputable def stepAt {K R : ℕ} (Φ : PCol K V) (e : Sym2 V) (f : Fin R) :
    PCol K V × Option (List ℕ) :=
  if h : ∃ q : G.Walk (ends e).2 (ends e).1, Conflict G (coloured Φ e f) (ends e).1 (ends e).2 q then
    (uncolour (coloured Φ e f) (e :: h.choose.edges.drop 2),
      some (encL G (ends e).2 h.choose.support.tail.dropLast))
  else (coloured Φ e f, none)

/-- One step of the algorithm. -/
noncomputable def step {K R : ℕ} (Φ : PCol K V) (f : Fin R) : PCol K V × Option (List ℕ) :=
  match pick (unc G Φ) with
  | none => (Φ, none)
  | some e => stepAt G Φ e f

/-- The uncoloured edges after a step, computed from the record. -/
noncomputable def nextX (X : Finset (Sym2 V)) (r : Option (List ℕ)) : Finset (Sym2 V) :=
  match pick X with
  | none => X
  | some e =>
    match r with
    | none => X.erase e
    | some l => X ∪ (e :: (edgesOf ((ends e).2 :: decL G (ends e).2 l ++ [(ends e).1])).drop 2).toFinset

/-- The length of a record. -/
def rlen : Option (List ℕ) → ℕ
  | none => 0
  | some l => l.length

end AcyclicIndex
