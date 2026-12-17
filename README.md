# lean-aportes

Lean 4 proofs of statements from Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) that are recorded as
solved but have no formal proof yet.

## Ramsey numbers: R(3,3) = 6, R(3,4) = 9, R(3,5) = 14 and R(4,4) = 18

`LeanAportes/Ramsey/` proves `RamseyNumbers.ramsey_number_three_three`, `_three_four`,
`_three_five` and `_four_four` from `FormalConjectures/Wikipedia/RamseyNumbers.lean`.

- `Challenge.lean`: the definitions of `SimpleGraph.graphRamsey` and
  `SimpleGraph.classicalRamsey` and the four statements, copied verbatim from formal-conjectures
  at commit `6537f564` (Apache-2.0), importing only Mathlib.
- `Solution.lean`: the proofs.
  - R(3,3) > 5 and R(3,4) > 8: the 5-cycle and the Wagner graph (circulant on 8 vertices, steps
    1 and 4) have no triangle and no independent set of size 3, respectively 4 (`decide`).
  - R(3,3) ≤ 6: a vertex of a 6-vertex graph has 3 neighbours or 3 non-neighbours; two adjacent
    ones among them close a triangle, otherwise the three are independent.
  - R(3,4) ≤ 9: in a 9-vertex graph with no triangle and no independent 4-set, each
    neighbourhood is independent (at most 3 vertices) and each non-neighbourhood has at most 5
    vertices (else the R(3,3) argument gives a triangle or, with the vertex itself, an
    independent 4-set). So every degree is 3 and the degree sum, 27, would be odd.
- Upper bounds: the Erdős–Szekeres step R(k+1, l+1) ≤ R(k, l+1) + R(k+1, l), proved inside an
  arbitrary vertex set, gives R(3,5) ≤ R(2,5) + R(3,4) = 14 and R(4,4) ≤ 2·R(3,4) = 18, with
  R(3,4) ≤ 9 proved as above.
- Lower bounds: the circulant graph on ℤ/13 with differences ±1, ±5 has no triangle and no
  independent 5-set; the Paley graph of order 17 has no 4-clique and no independent 4-set. Both
  are checked with `decide` by a Boolean search over lists of natural numbers. (The same check
  with `decide +kernel` over `Finset.powersetCard` needed about 20 GB of memory per graph; the
  list search runs in seconds with ordinary memory.)
- `comparator.json`, `formalization.yaml`: Palomar submission metadata.

Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used; no `native_decide`.

Mathematical source: R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic
graphs*, Canadian Journal of Mathematics 7 (1955), 1-7.

### Authorship and AI involvement

The Lean proofs were written by Claude Opus 5.5 (Anthropic) in Claude Code, directed by
Gonzalo Olivares Velázquez, who chose the targets and is responsible for the repository. There
was no separate human review of the proofs; their correctness rests on the Lean kernel and on
Comparator.

### Earlier formalizations

These four values already had Lean proofs linked in formal-conjectures pull requests 6953
(anatoliiohorodnyk/lean-fc-proofs, all four), 7660 (danielpuri1901/erdos-lean-formalization, all
four) and 7574 (R(3,3)), none registered in Palomar. This repository was written independently,
without knowledge of them, and claims no novelty.

## Build

```bash
lake exe cache get && lake build
```

Lean 4.36.0, Mathlib v4.36.0. Licence: Apache-2.0 (the copied definitions and statements are
© The Formal Conjectures Authors, Apache-2.0).
