/-
Copyright 2026 John Xie and Daniel Huang.
Released under the Creative Commons Attribution 4.0 International licence (CC BY 4.0).
-/
module

public import Mathlib

/-!
# Challenge: a lower bound for monochromatic sums in Green's Problem 25

Problem 25 of Ben Green's *100 open problems* asks for which `k` every partition
`[N] = A₁ ∪ ⋯ ∪ A_k` satisfies `|⋃ᵢ (Aᵢ +̂ Aᵢ)| ≥ N / 10`, where `A +̂ A = {a + b : a, b ∈ A, a ≠ b}`
is the restricted sumset. Erdős, Sárközy and Sós showed this for `k` up to a multiple of
`log log N`, and the declaration `Green25.green_25.lower` of Formal Conjectures asks for a
function `L` with `log log N = o(L(N))` such that the property holds whenever `k = O(L(N))`.

This file states the three results of John Xie and Daniel Huang,
*A lower bound for monochromatic sums in Green's Problem 25* (2026,
doi:10.5281/zenodo.24703480).

* `Green25.even_sums_add_roth_ge` (Theorem 1, unconditional): for every partition of `[N]`
  into `k` classes, the union of the restricted sumsets of the classes contains at least
  `N - k · r₃(N)` even integers, where `r₃(N)` is the Roth number (`rothNumberNat N`).
* `Green25.stretched_exponential_range` (Corollary 2): if `r₃(N) ≤ C N exp(-c (log N)^β)` for
  all large `N`, then every partition into `k(N) ≤ exp(c (log N)^β) / (2C)` classes gives at
  least `N / 2` even sums, for all large `N`.
* `Green25.green_25_lower_of_kelleyMeka`: under the same hypothesis, `L(N) = log N` satisfies
  every clause of the Formal Conjectures statement `Green25.green_25.lower`.

The last two results take the quantitative Roth bound as an explicit hypothesis
(`Green25.KelleyMeka C c β` with `C, c, β > 0`). It is not proved here. Kelley and Meka
(*Strong bounds for 3-progressions*, FOCS 2023, Theorem 1.2) prove it with `β = 1/12`; it is
not in Mathlib.
-/

@[expose] public section

namespace Green25

open Finset Filter Asymptotics

/-- The restricted sumset `S +̂ S = {a + b : a, b ∈ S, a ≠ b}`. The body is copied from
`Finset.restrictedSumset` in Formal Conjectures
(`FormalConjecturesForMathlib/Combinatorics/Additive/RestrictedSumset.lean`). -/
def restrictedSumset {α : Type*} [DecidableEq α] [Add α] (S : Finset α) : Finset α :=
  S.offDiag.image (fun p => p.1 + p.2)

/-- The property of Green's Problem 25 for `k` classes and the interval `[N] = {1, …, N}`:
`1 ≤ k ≤ N`, and every partition of `[N]` into exactly `k` parts has
`|⋃ᵢ (Aᵢ +̂ Aᵢ)| ≥ N / 10`. Copied from `Green25.Property25` in Formal Conjectures
(`FormalConjectures/GreensOpenProblems/25.lean`), with the local `restrictedSumset`. -/
def Property25 (k N : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ N ∧
  ∀ P : Finpartition (Icc 1 N), #P.parts = k →
  10 * #(P.parts.biUnion restrictedSumset) ≥ N

/-- The classical lower-bound scale `log log N` of Erdős, Sárközy and Sós. Copied from
`Green25.bestLower` in Formal Conjectures. -/
noncomputable def bestLower (N : ℕ) : ℝ := Real.log (Real.log N)

/-- The quantitative Roth bound with constants `C, c, β`: for all sufficiently large `N`,
`r₃(N) ≤ C · N · exp(-c (log N)^β)`. Here `rothNumberNat N` is Mathlib's Roth number, the
largest size of a subset of `{0, …, N - 1}` with no nontrivial three-term arithmetic
progression; by translation it is also the Roth number of `{1, …, N}`. Kelley and Meka prove
this for some `C, c > 0` and `β = 1/12`. -/
def KelleyMeka (C c β : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, (rothNumberNat N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ β)

/-- **Theorem 1 (unconditional).** For every partition `P` of `[N]`, the union of the restricted
sumsets of the parts contains at least `N - #P.parts · r₃(N)` even integers. -/
theorem even_sums_add_roth_ge {N : ℕ} (P : Finpartition (Icc 1 N)) :
    N ≤ #((P.parts.biUnion restrictedSumset).filter Even) + #P.parts * rothNumberNat N := by
  sorry

/-- **Corollary 2 (conditional on the quantitative Roth bound).** If `KelleyMeka C c β` holds
with `C > 0` and `k(N) ≤ exp(c (log N)^β) / (2C)` for all large `N`, then for all large `N`
every partition of `[N]` into `k(N)` parts gives at least `N / 2` even integers in the union of
the restricted sumsets of the parts. -/
theorem stretched_exponential_range {C c β : ℝ} (hC : 0 < C) (hRoth : KelleyMeka C c β)
    (k : ℕ → ℕ)
    (hsmall : ∀ᶠ N : ℕ in atTop, (k N : ℝ) ≤ Real.exp (c * (Real.log N) ^ β) / (2 * C)) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finpartition (Icc 1 N), #P.parts = k N →
      N ≤ 2 * #((P.parts.biUnion restrictedSumset).filter Even) := by
  sorry

/-- **`L(N) = log N` answers the Formal Conjectures lower-bound question, conditional on the
quantitative Roth bound.** This is `Green25.green_25.lower` from Formal Conjectures with
`green_25.lower.answer` replaced by `fun N => Real.log N` and `g ≪ f` written out as
`g =O[atTop] f`, under the extra hypothesis `KelleyMeka C c β` with `C, c, β > 0`. -/
theorem green_25_lower_of_kelleyMeka {C c β : ℝ} (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β)
    (hRoth : KelleyMeka C c β) :
    (bestLower =o[atTop] fun N : ℕ => Real.log N) ∧
    (∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N ∧ Real.log N ≤ N) ∧
    ∀ k : ℕ → ℕ,
      (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧
      ((fun N => (k N : ℝ)) =O[atTop] fun N : ℕ => Real.log N) →
      ∀ᶠ N in atTop, Property25 (k N) N := by
  sorry

end Green25
