import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

/-!
# The lower-bound conjecture associated with Ben Green's Problem 25

`even_sums_add_roth_ge` is the unconditional finite inequality for a partition
of `[1,N]`. The two quantitative corollaries take the published quantitative
Roth bound (Kelley–Meka) as their only external mathematical input.
-/

namespace Green25

open Finset Filter Asymptotics
open scoped Topology

/-- Sums of two distinct elements of a part. -/
def restrictedSums (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2

/-- The union of the restricted sumsets of the parts. -/
def sums {N : ℕ} (P : Finpartition (Icc 1 N)) : Finset ℕ :=
  P.parts.biUnion restrictedSums

/-- The finite property in Problem 25. -/
def Property (k N : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ N ∧ ∀ P : Finpartition (Icc 1 N), P.parts.card = k →
    N ≤ 10 * (sums P).card

/-- The number of even monochromatic sums is at least `N - k * r₃(N)`. -/
theorem even_sums_add_roth_ge {N : ℕ} (P : Finpartition (Icc 1 N)) :
    N ≤ ((sums P).filter Even).card + P.parts.card * rothNumberNat N := by
  classical
  let I := Icc 1 N
  let S := sums P
  let M := I.filter fun a => 2 * a ∈ S
  let T := I \ M
  have hpartition : N = T.card + M.card := by
    rw [card_sdiff_add_card_eq_card (show M ⊆ I from filter_subset _ _)]
    simp [I]
  have hM : M.card ≤ (S.filter Even).card := by
    apply card_le_card_of_injOn (fun a : ℕ => 2 * a)
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2, ⟨a, by omega⟩⟩
    · intro a _ b _ hab
      dsimp at hab
      omega
  have hInterval : addRothNumber I = rothNumberNat N := by
    have hI : I = Ico 1 (N + 1) := by
      ext a
      simp only [I, mem_Icc, mem_Ico]
      omega
    rw [hI, addRothNumber_Ico, Nat.add_sub_cancel]
  have hT : T.card ≤ P.parts.card * rothNumberNat N := by
    have maps : (↑T : Set ℕ).MapsTo P.part (↑P.parts : Set (Finset ℕ)) := by
      intro a ha
      exact P.part_mem.mpr (mem_sdiff.mp ha).1
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ A ∈ P.parts, rothNumberNat N := by
        apply sum_le_sum
        intro A hA
        let B := T.filter fun a => P.part a = A
        change B.card ≤ rothNumberNat N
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
          exact mem_filter.mpr ⟨mem_product.mpr ⟨haA, hcA⟩, he⟩
        rw [← hInterval]
        exact hfree.le_addRothNumber hB
      _ = _ := by simp
  change N ≤ (S.filter Even).card + P.parts.card * rothNumberNat N
  omega

/-- A quantitative form of the published Kelley–Meka bound for the Roth number. -/
def KelleyMeka (C c β : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, (rothNumberNat N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ β)

/-- With the constants in the quantitative Roth bound, the indicated
stretched-exponential range of colors gives at least `N/2` even sums. -/
theorem stretched_exponential_range {C c β : ℝ} (hC : 0 < C) (hRoth : KelleyMeka C c β)
    (k : ℕ → ℕ)
    (hsmall : ∀ᶠ N : ℕ in atTop, (k N : ℝ) ≤ Real.exp (c * (Real.log N) ^ β) / (2 * C)) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finpartition (Icc 1 N), P.parts.card = k N →
      N ≤ 2 * ((sums P).filter Even).card := by
  filter_upwards [hRoth, hsmall] with N hroth hsmall P hP
  let t := c * (Real.log N) ^ β
  have hsmall' : (k N : ℝ) * (2 * C) ≤ Real.exp t :=
    (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hsmall
  have hprod : (k N : ℝ) * rothNumberNat N ≤ (N : ℝ) / 2 := calc
    _ ≤ (k N : ℝ) * (C * N * Real.exp (-t)) := mul_le_mul_of_nonneg_left (by simpa only [t, neg_mul] using hroth) (by positivity)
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

/-- The witness for the separately stated lower-bound conjecture can be `log N`. -/
theorem lower_bound_conjecture {C c β : ℝ} (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β)
    (hRoth : KelleyMeka C c β) :
    let L : ℕ → ℝ := fun N => Real.log N
    (fun N : ℕ => Real.log (Real.log N)) =o[atTop] L ∧
    (∀ᶠ N : ℕ in atTop, 1 ≤ L N ∧ L N ≤ N) ∧
    ∀ k : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, 1 ≤ k N ∧ k N ≤ N) →
      ((fun N => (k N : ℝ)) =O[atTop] L) → ∀ᶠ N : ℕ in atTop, Property (k N) N := by
  dsimp only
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
  · intro k hk hBig
    have hkfast := hBig.trans_isLittleO hfast
    have hbound := hkfast.bound (show 0 < 1 / (2 * C) by positivity)
    have hsmall : ∀ᶠ N : ℕ in atTop, (k N : ℝ) ≤ Real.exp (c * (Real.log N) ^ β) / (2 * C) := by
      filter_upwards [hbound] with N hN
      simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ k N by positivity),
        abs_of_nonneg (Real.exp_pos _).le, one_div_mul_eq_div] using hN
    filter_upwards [hk, stretched_exponential_range hC hRoth k hsmall] with N hvalid hN
    refine ⟨hvalid.1, hvalid.2, ?_⟩
    intro P hP
    have heven := hN P hP
    have hsubset := card_le_card (filter_subset Even (sums P))
    omega

#print axioms even_sums_add_roth_ge
#print axioms stretched_exponential_range
#print axioms lower_bound_conjecture

end Green25
