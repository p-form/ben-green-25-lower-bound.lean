# A Lower Bound for Monochromatic Sums in Green’s Problem 25

John Xie and Daniel Huang

- [Preprint PDF](green-25-lower.pdf)
- [Lean 4 Challenge](Green25/Challenge.lean) and [proof](Green25/Solution.lean)
- [Palomar verification (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000005&version=1)
- [Archived preprint and Lean file](https://doi.org/10.5281/zenodo.24703480)

For a partition of $[N]$ into $k$ classes, the union of the restricted sumsets contains at least
$N-k r_3(N)$ even integers, where $r_3(N)$ is the Roth number. Kelley and Meka’s quantitative
Roth bound then gives $L(N)=\log N$ as a witness for the improved lower bound in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/25.lean)
(issue #8859, pull request #8860 in google-deepmind/formal-conjectures).

## Lean development

The package `Green25` builds with Lean `v4.35.0` and Mathlib `ccbef15e` (`lake build`).
[`Green25/Challenge.lean`](Green25/Challenge.lean) states three theorems and
[`Green25/Solution.lean`](Green25/Solution.lean) proves them, using only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

- `Green25.even_sums_add_roth_ge` (Theorem 1) is unconditional.
- `Green25.stretched_exponential_range` (Corollary 2) and
  `Green25.green_25_lower_of_kelleyMeka` (the Formal Conjectures statement `green_25.lower` with
  answer $\log N$) assume the quantitative Roth bound
  $r_3(N) \le C N \exp(-c(\log N)^{\beta})$, with $C, c, \beta > 0$, as the explicit hypothesis
  `Green25.KelleyMeka C c β`. Kelley and Meka prove it with $\beta = 1/12$; it is not proved here.

`Property25`, `bestLower` and `restrictedSumset` are copied from Formal Conjectures. The exact
threshold asked for in Problem 25 remains open.

[`Green25/comparator.json`](Green25/comparator.json) and
[`Green25/formalization.yaml`](Green25/formalization.yaml) describe the package for the
[Palomar registry](https://palomar-registry.org). The workflow
`.github/workflows/palomar-preflight.yml` runs Palomar's mechanical checks.

The earlier Lean 4.19 version cited in the preprint is kept as
[`archive/Green25-lean-4.19.lean.txt`](archive/Green25-lean-4.19.lean.txt). It is not part of the Lake
build; check it with `lake env lean` from a Mathlib `v4.19.0` checkout.

## Licence

The Lean files and the preprint are available under the Creative Commons Attribution 4.0
International licence ([CC BY 4.0](LICENSE)).
