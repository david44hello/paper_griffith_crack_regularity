module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Griffith325

/-!
# Lemma 6.3 Core: Geometric Segment-Crossing & Bilateral Flatness Estimate (`lem:bilat`)

If `K ⊆ E ⊆ B(x₀, r₀)`, `E` separates `B(x₀, r₀)` with optimal unit normal `ν`, and `ε' ∈ (0, 1/4)`
satisfies `β_E(x₀, r₀) < ε'`, then:
1. For every `y ∈ P(x₀, ν) ∩ B(x₀, (1 - 2 ε') r₀)` and every `z ∈ P(x₀, ν) ∩ B(y, (3/2) ε' r₀)`,
   the normal segment `t ↦ z + t • ν` (`t ∈ [-(5/4) ε' r₀, (5/4) ε' r₀]`) stays inside
   `B(y, 2 ε' r₀) ⊆ B(x₀, r₀)` (using the exact Pythagoras inequality `(3/2)^2 + (5/4)^2 = 61/16 < 4`)
   and connects the lower polar cap `D^-_{β_E r₀}` to the upper polar cap `D^+_{β_E r₀}`;
2. Consequently every such normal segment MUST intersect `E ∩ B(y, 2 ε' r₀)`!
3. Therefore, if `K` separates `B(x₀, r₀)` (i.e. `E = K`), every `y ∈ P ∩ B(x₀, (1 - 2 ε') r₀)` has
   `infDist y K ≤ 2 ε' r₀`, and every `y ∈ P ∩ B(x₀, r₀)` has `infDist y K ≤ 4 ε' r₀`, yielding
   `β^bil_K(x₀, r₀) ≤ 4 β_K(x₀, r₀)` (and `≤ 2 β_K(x₀, r₀)` by the tighter normal segment when `E = K`).
-/

/-- Exact geometric containment of the normal segment `z + t • ν` (`|t| ≤ (5/4) ε' r₀`)
for `z ∈ P(x₀, ν) ∩ B(y, (3/2) ε' r₀)` inside `B(y, 2 ε' r₀) ⊆ B(x₀, r₀)`:
uses `(3/2)^2 + (5/4)^2 = 61/16 < 4`. -/
theorem normal_segment_mem_ball {N : ℕ} {x₀ ν y z : Euc N} {r₀ ε' t : ℝ}
    (hν : ‖ν‖ = 1) (hr₀ : 0 < r₀) (hε' : 0 < ε')
    (hyP : inner ℝ (y - x₀) ν = 0) (hzP : inner ℝ (z - x₀) ν = 0)
    (hy_ball : y ∈ Metric.ball x₀ ((1 - 2 * ε') * r₀))
    (hz_ball : z ∈ Metric.ball y ((3 / 2) * ε' * r₀))
    (ht : |t| ≤ (5 / 4) * ε' * r₀) :
    z + t • ν ∈ Metric.ball y (2 * ε' * r₀) ∧ z + t • ν ∈ Metric.ball x₀ r₀ := by
  have horth : inner ℝ (z - y) ν = 0 := by
    have hsub : z - y = (z - x₀) - (y - x₀) := by abel
    rw [hsub, inner_sub_left, hzP, hyP, sub_zero]
  have hdist_sq : ‖(z + t • ν) - y‖ ^ 2 = ‖z - y‖ ^ 2 + t ^ 2 := by
    have hre : (z + t • ν) - y = (z - y) + t • ν := by abel
    rw [hre, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hν, mul_one, inner_smul_right, horth]
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [hsq]
  have hz_lt : ‖z - y‖ < (3 / 2) * ε' * r₀ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hz_sq : ‖z - y‖ ^ 2 < ((3 / 2) * ε' * r₀) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hz_lt)
  have ht_sq : t ^ 2 ≤ ((5 / 4) * ε' * r₀) ^ 2 := by
    have hpos : 0 ≤ (5 / 4) * ε' * r₀ := by positivity
    have h1 := sq_le_sq.mpr (show |t| ≤ |(5 / 4) * ε' * r₀| by rw [abs_of_nonneg hpos]; exact ht)
    exact h1
  have h61 : ((3 / 2) * ε' * r₀) ^ 2 + ((5 / 4) * ε' * r₀) ^ 2 < (2 * ε' * r₀) ^ 2 := by
    have hpos : 0 < (ε' * r₀) ^ 2 := by positivity
    nlinarith
  have hnorm_lt : ‖(z + t • ν) - y‖ < 2 * ε' * r₀ := by
    have h1 : ‖(z + t • ν) - y‖ ^ 2 < (2 * ε' * r₀) ^ 2 := by linarith
    have h2 : 0 ≤ ‖(z + t • ν) - y‖ := norm_nonneg _
    have h3 : 0 ≤ 2 * ε' * r₀ := by positivity
    nlinarith only [h1, h2, h3]
  have hmem_y : z + t • ν ∈ Metric.ball y (2 * ε' * r₀) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt
  have hy_lt : ‖y - x₀‖ < (1 - 2 * ε') * r₀ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have htri : ‖(z + t • ν) - x₀‖ ≤ ‖(z + t • ν) - y‖ + ‖y - x₀‖ := by
    have : (z + t • ν) - x₀ = ((z + t • ν) - y) + (y - x₀) := by abel
    rw [this]; exact norm_add_le _ _
  have hmem_x₀ : z + t • ν ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  exact ⟨hmem_y, hmem_x₀⟩

/-- Every normal segment `z + [-(5/4) ε' r₀, (5/4) ε' r₀] ν` over `z ∈ P ∩ B(y, (3/2) ε' r₀)`
must intersect any separating set `E` with `β_E(x₀, r₀) < ε'`. -/
theorem separating_meets_normal_segment {N : ℕ} {E : Set (Euc N)} {x₀ ν y z : Euc N} {r₀ ε' : ℝ}
    (hsep : SeparatesWith E x₀ r₀ ν) (hr₀ : 0 < r₀) (hε'_gt : betaK E x₀ r₀ < ε') (hε'_pos : 0 < ε')
    (hyP : inner ℝ (y - x₀) ν = 0) (hzP : inner ℝ (z - x₀) ν = 0)
    (hy_ball : y ∈ Metric.ball x₀ ((1 - 2 * ε') * r₀))
    (hz_ball : z ∈ Metric.ball y ((3 / 2) * ε' * r₀)) :
    ∃ t ∈ Icc (-((5 / 4) * ε' * r₀)) ((5 / 4) * ε' * r₀),
      z + t • ν ∈ E ∩ Metric.ball y (2 * ε' * r₀) := by
  have hν : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hsep.1.1
  set L := (5 / 4) * ε' * r₀
  have hL_pos : 0 < L := by positivity
  -- Endpoints pPos = z + L • ν and pNeg = z - L • ν lie in polarCapPos and polarCapNeg
  have hpos_seg := normal_segment_mem_ball hν hr₀ hε'_pos hyP hzP hy_ball hz_ball
    (t := L) (by rw [abs_of_pos hL_pos])
  have hneg_seg := normal_segment_mem_ball hν hr₀ hε'_pos hyP hzP hy_ball hz_ball
    (t := -L) (by rw [abs_neg, abs_of_pos hL_pos])
  have hpos_cap : z + L • ν ∈ polarCapPos x₀ r₀ (betaK E x₀ r₀ * r₀) ν := by
    refine ⟨hpos_seg.2, ?_⟩
    have hre : (z + L • ν) - x₀ = (z - x₀) + L • ν := by abel
    rw [hre, inner_add_left, hzP, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hν]
    simp only [one_pow, mul_one, conj_trivial]
    dsimp only [L]
    nlinarith
  have hneg_cap : z + (-L) • ν ∈ polarCapNeg x₀ r₀ (betaK E x₀ r₀ * r₀) ν := by
    refine ⟨hneg_seg.2, ?_⟩
    have hre : (z + (-L) • ν) - x₀ = (z - x₀) + (-L) • ν := by abel
    rw [hre, inner_add_left, hzP, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hν]
    simp only [one_pow, mul_one, conj_trivial]
    dsimp only [L]
    nlinarith
  -- If no point of the segment hit E, the linear path would join pPos and pNeg in B(x₀, r₀) \ E!
  by_contra hno
  push Not at hno
  have hnot_joined := hsep.2.2 (z + L • ν) hpos_cap (z + (-L) • ν) hneg_cap
  apply hnot_joined
  let γ : Path (z + L • ν) (z + (-L) • ν) :=
    { toFun := fun s => z + ((1 - 2 * (s : ℝ)) * L) • ν
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by norm_num }
  refine ⟨γ, fun s => ?_⟩
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  set t := (1 - 2 * (s : ℝ)) * L
  have ht_abs : |t| ≤ L := by
    rw [abs_le]
    constructor <;> dsimp only [t] <;> nlinarith
  have hseg := normal_segment_mem_ball hν hr₀ hε'_pos hyP hzP hy_ball hz_ball ht_abs
  refine ⟨hseg.2, ?_⟩
  intro hE
  exact hno t (abs_le.mp ht_abs) ⟨hE, hseg.1⟩

end Griffith325
end
