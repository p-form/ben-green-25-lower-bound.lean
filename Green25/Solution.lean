/-
Copyright 2026 John Xie and Daniel Huang.
Released under the Creative Commons Attribution 4.0 International licence (CC BY 4.0).
-/
module

public import Mathlib

/-!
# Solution: a lower bound for monochromatic sums in Green's Problem 25

Problem 25 of Ben Green's *100 open problems* asks for which `k` every partition
`[N] = A₁ ∪ ⋯ ∪ A_k` satisfies `|⋃ᵢ (Aᵢ +̂ Aᵢ)| ≥ N / 10`, where `A +̂ A = {a + b : a, b ∈ A, a ≠ b}`
is the restricted sumset. Erdős, Sárközy and Sós showed this for `k` up to a multiple of
`log log N`, and the declaration `Green25.green_25.lower` of Formal Conjectures asks for a
function `L` with `log log N = o(L(N))` such that the property holds whenever `k = O(L(N))`.

This file proves the three results of John Xie and Daniel Huang,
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
  classical
  let I := Icc 1 N
  let S := P.parts.biUnion restrictedSumset
  let M := I.filter fun a => 2 * a ∈ S
  let T := I \ M
  have hpartition : N = #T + #M := by
    rw [card_sdiff_add_card_eq_card (show M ⊆ I from filter_subset _ _)]
    simp [I]
  have hM : #M ≤ #(S.filter Even) := by
    apply card_le_card_of_injOn (fun a : ℕ => 2 * a)
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2, even_two_mul a⟩
    · intro a _ b _ hab
      dsimp at hab
      omega
  have hInterval : addRothNumber I = rothNumberNat N := by
    have hI : I = Ico 1 (N + 1) := by
      ext a
      simp only [I, mem_Icc, mem_Ico]
      omega
    rw [hI, addRothNumber_Ico, Nat.add_sub_cancel]
  have hT : #T ≤ #P.parts * rothNumberNat N := by
    have maps : (↑T : Set ℕ).MapsTo P.part (↑P.parts : Set (Finset ℕ)) := by
      intro a ha
      exact P.part_mem.mpr (mem_sdiff.mp ha).1
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ A ∈ P.parts, rothNumberNat N := by
        apply sum_le_sum
        intro A hA
        let B := T.filter fun a => P.part a = A
        change #B ≤ rothNumberNat N
        have hB : B ⊆ I := (filter_subset _ _).trans sdiff_subset
        have hfree : ThreeAPFree (B : Set ℕ) := by
          apply threeAPFree_iff_eq_right.mpr
          intro a ha b hb c hc hsum
          by_cases he : a = c
          · exact he
          exfalso
          have haA := (P.part_eq_iff_mem hA).mp (mem_filter.mp ha).2
          have hcA := (P.part_eq_iff_mem hA).mp (mem_filter.mp hc).2
          have hbT := (mem_filter.mp hb).1
          apply (mem_sdiff.mp hbT).2
          apply mem_filter.mpr
          refine ⟨hB hb, ?_⟩
          apply mem_biUnion.mpr
          refine ⟨A, hA, mem_image.mpr ⟨(a, c), ?_, by dsimp; omega⟩⟩
          exact mem_offDiag.mpr ⟨haA, hcA, he⟩
        rw [← hInterval]
        exact hfree.le_addRothNumber hB
      _ = _ := by simp
  change N ≤ #(S.filter Even) + #P.parts * rothNumberNat N
  omega

/-- **Corollary 2 (conditional on the quantitative Roth bound).** If `KelleyMeka C c β` holds
with `C > 0` and `k(N) ≤ exp(c (log N)^β) / (2C)` for all large `N`, then for all large `N`
every partition of `[N]` into `k(N)` parts gives at least `N / 2` even integers in the union of
the restricted sumsets of the parts. -/
theorem stretched_exponential_range {C c β : ℝ} (hC : 0 < C) (hRoth : KelleyMeka C c β)
    (k : ℕ → ℕ)
    (hsmall : ∀ᶠ N : ℕ in atTop, (k N : ℝ) ≤ Real.exp (c * (Real.log N) ^ β) / (2 * C)) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finpartition (Icc 1 N), #P.parts = k N →
      N ≤ 2 * #((P.parts.biUnion restrictedSumset).filter Even) := by
  filter_upwards [hRoth, hsmall] with N hroth hsmall P hP
  let t := c * (Real.log N) ^ β
  have hsmall' : (k N : ℝ) * (2 * C) ≤ Real.exp t :=
    (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hsmall
  have hprod : (k N : ℝ) * rothNumberNat N ≤ (N : ℝ) / 2 := calc
    _ ≤ (k N : ℝ) * (C * N * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_left (by simpa only [t, neg_mul] using hroth) (by positivity)
    _ = ((k N : ℝ) * (2 * C)) * ((N : ℝ) / 2 * Real.exp (-t)) := by ring
    _ ≤ Real.exp t * ((N : ℝ) / 2 * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_right hsmall' (by positivity)
    _ = (N : ℝ) / 2 := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hproduct : 2 * (k N * rothNumberNat N) ≤ N := by
    exact_mod_cast (show (2 : ℝ) * ((k N : ℝ) * rothNumberNat N) ≤ N by linarith)
  have hfinite := even_sums_add_roth_ge P
  rw [hP] at hfinite
  omega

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
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hexp : Tendsto (fun N : ℕ => (Real.log N) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp hlog
  have hfast : (fun N : ℕ => Real.log N) =o[atTop]
      (fun N : ℕ => Real.exp (c * (Real.log N) ^ β)) := by
    have h := (isLittleO_rpow_exp_pos_mul_atTop (1 / β) hc).comp_tendsto hexp
    apply h.congr' _ (EventuallyEq.rfl)
    filter_upwards [hlog.eventually_ge_atTop 0] with N hn
    change ((Real.log N) ^ β) ^ (1 / β) = Real.log N
    rw [← Real.rpow_mul hn, mul_one_div_cancel hβ.ne', Real.rpow_one]
  refine ⟨Real.isLittleO_log_id_atTop.comp_tendsto hlog, ?_, ?_⟩
  · filter_upwards [hlog.eventually_ge_atTop 1, hcast.eventually_ge_atTop 1] with N hlo hN
    exact ⟨hlo, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  · rintro k ⟨hk, hBig⟩
    have hkfast := hBig.trans_isLittleO hfast
    have hbound := hkfast.bound (show 0 < 1 / (2 * C) by positivity)
    have hsmall : ∀ᶠ N : ℕ in atTop,
        (k N : ℝ) ≤ Real.exp (c * (Real.log N) ^ β) / (2 * C) := by
      filter_upwards [hbound] with N hN
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ k N by positivity),
        abs_of_nonneg (Real.exp_pos _).le, one_div_mul_eq_div] using hN
    filter_upwards [hk, stretched_exponential_range hC hRoth k hsmall] with N hvalid hN
    refine ⟨hvalid.1, hvalid.2, ?_⟩
    intro P hP
    have heven := hN P hP
    have hsubset := card_le_card (filter_subset Even (P.parts.biUnion restrictedSumset))
    omega

end Green25
