# A Lower Bound for Monochromatic Sums in Green’s Problem 25

John Xie and Daniel Huang

- [Preprint PDF](green-25-lower.pdf)
- [Lean 4 proof](Green25.lean)
- [Archived preprint and Lean file](https://doi.org/10.5281/zenodo.24703480)

For a partition of $[N]$ into $k$ classes, the union of the restricted sumsets contains at least
$N-k r_3(N)$ even integers, where $r_3(N)$ is the Roth number. Kelley and Meka’s quantitative
Roth bound then gives $L(N)=\log N$ as a witness for the improved lower bound in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/25.lean).

`Green25.even_sums_add_roth_ge` proves the finite inequality. The asymptotic results take the
published quantitative Roth bound as an explicit hypothesis. To check the file, run
`lake env lean /path/to/Green25.lean` from a Mathlib `v4.19.0` checkout with its build cache installed.

The Lean file and preprint are available under the [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/).
