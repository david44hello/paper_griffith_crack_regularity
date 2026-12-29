module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Metric
open scoped RealInnerProductSpace

namespace Griffith325

/-!
# Lemma 4.3: Choice of Good Direction Cone `W^{(0)}` (`lem:good-cone`)

Under hypothesis (2) of Theorem 4.1 (`|a^+(0)| ≥ c₀ > 0` and
`|a^+(x) - a^+(0)| ≤ c₀ / 200` for all `x ∈ B_1`), with `ρ₀ = 1/100` and `c₁ = c₀ / 50`,
there exists `w_* ∈ ℝ^{N-1}` with `‖w_*‖ ≤ 19/100` such that for all `w ∈ B^{N-1}(w_*, 1/100)`
and all `x ∈ B_1`:
- `‖w‖ < 1/4`,
- `|⟨a^+(x)', w⟩ + a^+(x)_N| ≥ c₀ / 50`, and
- `|⟨a^+(x)', -w⟩ + a^+(x)_N| ≥ c₀ / 50`.
-/

/-- **Lemma 4.3 (`lem:good-cone`)**: Existence of the good direction cone `W^{(0)} = B(w_*, 1/100)`.
Here `a_prime x ∈ ℝ^{N-1}` and `a_last x ∈ ℝ` denote the horizontal and vertical components of
`a^+(x) ∈ ℝ^{N-1} × ℝ` with `‖a^+(x)‖^2 = ‖a_prime x‖^2 + (a_last x)^2`. -/
theorem lemma_4_3_good_direction_cone {m : ℕ} {X : Type*}
    (B₁ : Set X) (x₀ : X)
    (a_prime : X → EuclideanSpace ℝ (Fin m)) (a_last : X → ℝ)
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (h0 : c₀ ^ 2 ≤ ‖a_prime x₀‖ ^ 2 + (a_last x₀) ^ 2)
    (hosc : ∀ x ∈ B₁,
      ‖a_prime x - a_prime x₀‖ ^ 2 + (a_last x - a_last x₀) ^ 2 ≤ (c₀ / 200) ^ 2) :
    ∃ w_star : EuclideanSpace ℝ (Fin m),
      ‖w_star‖ ≤ 19 / 100 ∧
      ∀ w ∈ Metric.ball w_star (1 / 100 : ℝ),
        ‖w‖ < 1 / 4 ∧
        ∀ x ∈ B₁,
          c₀ / 50 ≤ |inner ℝ (a_prime x) w + a_last x| ∧
          c₀ / 50 ≤ |inner ℝ (a_prime x) (-w) + a_last x| := by
  set a' := a_prime x₀
  set aN := a_last x₀
  set A0 := Real.sqrt (‖a'‖ ^ 2 + aN ^ 2)
  have hA0_sq : A0 ^ 2 = ‖a'‖ ^ 2 + aN ^ 2 := Real.sq_sqrt (by positivity)
  have hA0_ge : c₀ ≤ A0 := by
    have h1 : Real.sqrt (c₀ ^ 2) ≤ A0 := Real.sqrt_le_sqrt h0
    rwa [Real.sqrt_sq (le_of_lt hc₀)] at h1
  have hA0_pos : 0 < A0 := lt_of_lt_of_le hc₀ hA0_ge
  have ha'_le : ‖a'‖ ≤ A0 := by
    have : ‖a'‖ ^ 2 ≤ A0 ^ 2 := by linarith [sq_nonneg aN]
    nlinarith [norm_nonneg a']
  -- Helper: Cauchy-Schwarz for oscillation perturbation `⟨Δa', ±w⟩ + ΔaN`
  have hpert : ∀ (w : EuclideanSpace ℝ (Fin m)), ‖w‖ ≤ 1 / 5 →
      ∀ x ∈ B₁, ∀ s : ℝ, |s| = 1 →
        |inner ℝ (a_prime x - a') (s • w) + (a_last x - aN)| ≤ (104 / 100) * (c₀ / 200) := by
    intro w hw x hx s hs
    have hosc_x := hosc x hx
    set dp := ‖a_prime x - a'‖
    set dN := |a_last x - aN|
    have hsw : ‖s • w‖ = ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    have htri : |inner ℝ (a_prime x - a') (s • w) + (a_last x - aN)| ≤ dp * ‖w‖ + dN := by
      calc |inner ℝ (a_prime x - a') (s • w) + (a_last x - aN)|
          ≤ |inner ℝ (a_prime x - a') (s • w)| + |a_last x - aN| := abs_add_le _ _
        _ ≤ dp * ‖s • w‖ + dN := add_le_add (abs_real_inner_le_norm _ _) (le_refl _)
        _ = dp * ‖w‖ + dN := by rw [hsw]
    have hsq : (dp * ‖w‖ + dN) ^ 2 ≤ (dp ^ 2 + dN ^ 2) * (‖w‖ ^ 2 + 1) := by
      nlinarith [sq_nonneg (dp - dN * ‖w‖)]
    have hdN_sq : dN ^ 2 = (a_last x - aN) ^ 2 := sq_abs _
    have hsum_le : dp ^ 2 + dN ^ 2 ≤ (c₀ / 200) ^ 2 := by rw [hdN_sq]; exact hosc_x
    have hw_sq : ‖w‖ ^ 2 + 1 ≤ (104 / 100 : ℝ) ^ 2 := by nlinarith [norm_nonneg w]
    have hprod : (dp * ‖w‖ + dN) ^ 2 ≤ ((104 / 100) * (c₀ / 200)) ^ 2 := by
      calc (dp * ‖w‖ + dN) ^ 2
          ≤ (dp ^ 2 + dN ^ 2) * (‖w‖ ^ 2 + 1) := hsq
        _ ≤ (c₀ / 200) ^ 2 * (104 / 100) ^ 2 :=
            mul_le_mul hsum_le hw_sq (by positivity) (by positivity)
        _ = ((104 / 100) * (c₀ / 200)) ^ 2 := by ring
    have hnn : 0 ≤ dp * ‖w‖ + dN := by positivity
    have hbound : dp * ‖w‖ + dN ≤ (104 / 100) * (c₀ / 200) := by nlinarith
    exact le_trans htri hbound
  -- Split into vertical-dominant and horizontal-dominant cases
  by_cases hcase : (1 / 20 : ℝ) * A0 ≤ |aN|
  · -- Case 1: `|a_N| ≥ (1/20) |a^+(0)|`, choose `w_* = 0`
    refine ⟨0, by simp; norm_num, ?_⟩
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_le : ‖w‖ ≤ 1 / 5 := by linarith
    refine ⟨by linarith, ?_⟩
    intro x hx
    have hstep : ∀ s : ℝ, |s| = 1 → c₀ / 50 ≤ |inner ℝ (a_prime x) (s • w) + a_last x| := by
      intro s hs
      have hsw : ‖s • w‖ = ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
      have h1 : |inner ℝ a' (s • w)| ≤ (1 / 100) * A0 := by
        calc |inner ℝ a' (s • w)| ≤ ‖a'‖ * ‖s • w‖ := abs_real_inner_le_norm _ _
          _ = ‖a'‖ * ‖w‖ := by rw [hsw]
          _ ≤ A0 * (1 / 100) := mul_le_mul ha'_le (le_of_lt hw) (norm_nonneg w) (le_of_lt hA0_pos)
          _ = (1 / 100) * A0 := by ring
      have h2 := hpert w hw_le x hx s hs
      have hdecomp : inner ℝ (a_prime x) (s • w) + a_last x =
          aN + (inner ℝ a' (s • w) + (inner ℝ (a_prime x - a') (s • w) + (a_last x - aN))) := by
        rw [inner_sub_left]; ring
      have htri1 : |aN| - |inner ℝ a' (s • w) + (inner ℝ (a_prime x - a') (s • w) + (a_last x - aN))| ≤
          |inner ℝ (a_prime x) (s • w) + a_last x| := by
        rw [hdecomp]
        exact abs_sub_abs_le_abs_add _ _
      have htri2 : |inner ℝ a' (s • w) + (inner ℝ (a_prime x - a') (s • w) + (a_last x - aN))| ≤
          |inner ℝ a' (s • w)| + |inner ℝ (a_prime x - a') (s • w) + (a_last x - aN)| := abs_add_le _ _
      linarith
    refine ⟨?_, ?_⟩
    · simpa using hstep 1 (by norm_num)
    · simpa using hstep (-1) (by norm_num)
  · -- Case 2: `|a_N| < (1/20) |a^+(0)|`, so `‖a'‖ > (1/2) |a^+(0)|`, choose `w_* = (19/100) (a' / ‖a'‖)`
    push Not at hcase
    have ha'_ge : (1 / 2 : ℝ) * A0 ≤ ‖a'‖ := by
      have hcase' := abs_lt.mp hcase
      have haN_sq : aN ^ 2 < ((1 / 20) * A0) ^ 2 := by nlinarith
      have : ((1 / 2 : ℝ) * A0) ^ 2 ≤ ‖a'‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg a']
    have ha'_pos : 0 < ‖a'‖ := lt_of_lt_of_le (by positivity) ha'_ge
    let w_star : EuclideanSpace ℝ (Fin m) := ((19 / 100 : ℝ) / ‖a'‖) • a'
    have hw_star_norm : ‖w_star‖ = 19 / 100 := by
      simp only [w_star, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ha'_pos]
      norm_num
      field_simp [ne_of_gt ha'_pos]
    refine ⟨w_star, le_of_eq hw_star_norm, ?_⟩
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm_le : ‖w‖ ≤ 1 / 5 := by
      have htri : ‖w‖ ≤ ‖w - w_star‖ + ‖w_star‖ := by
        simpa using norm_add_le (w - w_star) w_star
      linarith
    refine ⟨by linarith, ?_⟩
    intro x hx
    have hinner_star : inner ℝ a' w_star = (19 / 100 : ℝ) * ‖a'‖ := by
      simp only [w_star, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt ha'_pos]
    have hinner_w : (18 / 100 : ℝ) * ‖a'‖ ≤ |inner ℝ a' w| := by
      have hdiff : |inner ℝ a' (w - w_star)| ≤ (1 / 100 : ℝ) * ‖a'‖ := by
        calc |inner ℝ a' (w - w_star)| ≤ ‖a'‖ * ‖w - w_star‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖a'‖ * (1 / 100) := mul_le_mul_of_nonneg_left (le_of_lt hw) (le_of_lt ha'_pos)
          _ = (1 / 100) * ‖a'‖ := by ring
      have heq : inner ℝ a' w = inner ℝ a' w_star + inner ℝ a' (w - w_star) := by
        rw [inner_sub_right]; ring
      have hge1 : inner ℝ a' w_star - |inner ℝ a' (w - w_star)| ≤ inner ℝ a' w := by
        have := neg_abs_le (inner ℝ a' (w - w_star))
        linarith
      have hpos : (18 / 100 : ℝ) * ‖a'‖ ≤ inner ℝ a' w := by linarith
      exact le_trans hpos (le_abs_self _)
    have hstep : ∀ s : ℝ, |s| = 1 → c₀ / 50 ≤ |inner ℝ (a_prime x) (s • w) + a_last x| := by
      intro s hs
      have hsw_abs : |inner ℝ a' (s • w)| = |inner ℝ a' w| := by
        rw [inner_smul_right, abs_mul, hs, one_mul]
      have h2 := hpert w hw_norm_le x hx s hs
      have hdecomp : inner ℝ (a_prime x) (s • w) + a_last x =
          inner ℝ a' (s • w) + (aN + (inner ℝ (a_prime x - a') (s • w) + (a_last x - aN))) := by
        rw [inner_sub_left]; ring
      have htri1 : |inner ℝ a' (s • w)| - |aN + (inner ℝ (a_prime x - a') (s • w) + (a_last x - aN))| ≤
          |inner ℝ (a_prime x) (s • w) + a_last x| := by
        rw [hdecomp]
        exact abs_sub_abs_le_abs_add _ _
      have htri2 : |aN + (inner ℝ (a_prime x - a') (s • w) + (a_last x - aN))| ≤
          |aN| + |inner ℝ (a_prime x - a') (s • w) + (a_last x - aN)| := abs_add_le _ _
      have hmain : (18 / 200 : ℝ) * A0 ≤ |inner ℝ a' (s • w)| := by
        rw [hsw_abs]; linarith
      linarith
    refine ⟨?_, ?_⟩
    · simpa using hstep 1 (by norm_num)
    · simpa using hstep (-1) (by norm_num)

end Griffith325
