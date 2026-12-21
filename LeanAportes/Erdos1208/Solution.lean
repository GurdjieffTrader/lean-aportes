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

public import LeanAportes.Erdos1208.Plane

@[expose] public section

/-! # Erdős problem 1208 in the plane

The statement `erdos_1208.lower_bound_plane` of `Challenge.lean`, over the same definitions
(`Problem.lean`), proved in `Plane.lean`.

* [CFR26] F. C. Clemen, J. Führer and O. Roche-Newton, *Geometric Sidon problems*. arXiv:2606.05841.
* [erdosproblems.com/1208](https://www.erdosproblems.com/1208) -/

open Filter
open scoped Asymptotics

namespace Erdos1208

/--
Clemen, Führer and Roche-Newton [CFR26, Theorem 1] proved $F_2(n) \gg n^{1/3}$.
-/
theorem erdos_1208.lower_bound_plane :
    (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop] fun n => (F 2 n : ℝ) :=
  LeanAportes.Erdos1208.lower_bound_plane

end Erdos1208
