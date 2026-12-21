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

public import LeanAportes.Erdos1208.Sidon.Final
public import LeanAportes.Erdos1208.Incidence.Guth
public import LeanAportes.Erdos1208.Distances

@[expose] public section

/-! # `Erdos1208.erdos_1208.lower_bound_plane`

Clemen, Führer and Roche-Newton prove `F₂(n) ≫ n^{1/3}`. Their Lemma 1 on rich distances is replaced
here by the rich sum, from the cutting of circles into pseudo-segments of Sharir and Zahl; the other
inputs are (b0) `incidences_le_three_fifths` and (c1) `distance_energy`. -/

namespace LeanAportes.Erdos1208

open Finset Real Filter

theorem lower_bound_plane :
    (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop] fun n => (Erdos1208.F 2 n : ℝ) :=
  Sidon.lower_bound_plane_of Incidence.incidences_le_three_fifths distance_energy

end LeanAportes.Erdos1208
