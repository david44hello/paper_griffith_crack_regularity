module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Griffith325

/-!
# Giaquinta's Iteration Lemma (`[Gia83, Ch. III, Lemma 2.1]`)

Pure Mathlib proof of Giaquinta's fundamental decay iteration lemma, used twice in Step 3 of
Theorem 1.1 (first to obtain Morrey growth and `C^{0, γ/2}` gradient bounds on straightened
half-balls, and second to upgrade the `α = 1` perimeter almost-minimizer graph to `C^{1, 1/2}`),
as well as in Step 1 (`ω_u` power decay `(9.4)`) and Step 2 (tilt-excess power decay).
-/

/-- **Giaquinta's Iteration Lemma (`[Gia83, Ch. III, Lemma 2.1]`)**:
Let `φ : ℝ → ℝ` be nonnegative and nondecreasing on `(0, R₀]`. Let `A > 0`, `B ≥ 0`, and
`0 < β < α`. Then there exist `ε₀ = ε₀(A, α, β) > 0` and `C = C(A, α, β) > 0` such that if
for all `0 < ρ ≤ R ≤ R₀`:
`φ(ρ) ≤ A * ((ρ / R) ^ α + ε₀) * φ(R) + B * R ^ β`,
then for all `0 < ρ ≤ R ≤ R₀`:
`φ(ρ) ≤ C * ((ρ / R) ^ β * φ(R) + B * ρ ^ β)`. -/
theorem giaquinta_iteration {A α β : ℝ} (hA : 0 < A) (hβ : 0 < β) (hβα : β < α) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ∀ (R₀ B : ℝ) (φ : ℝ → ℝ), 0 < R₀ → 0 ≤ B →
        (∀ r, 0 < r → r ≤ R₀ → 0 ≤ φ r) →
        (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ R₀ → φ r₁ ≤ φ r₂) →
        (∀ ρ R, 0 < ρ → ρ ≤ R → R ≤ R₀ →
          φ ρ ≤ A * ((ρ / R) ^ α + ε₀) * φ R + B * R ^ β) →
        ∀ ρ R, 0 < ρ → ρ ≤ R → R ≤ R₀ →
          φ ρ ≤ C * ((ρ / R) ^ β * φ R + B * ρ ^ β) := by
  -- Choose γ := (α + β) / 2 so β < γ < α, and fix τ ∈ (0, 1) with 2 * A * τ^(α - γ) ≤ 1
  set γ := (α + β) / 2
  have hβγ : β < γ := by dsimp only [γ]; linarith
  have hγα : γ < α := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hαγ_pos : 0 < α - γ := by linarith
  -- Choose τ = min (1 / 2) ((2 * A)⁻¹ ^ (1 / (α - γ)))
  obtain ⟨τ, hτ_def⟩ : ∃ x : ℝ, x = min (1 / 2) ((2 * A)⁻¹ ^ ((α - γ)⁻¹)) := ⟨_, rfl⟩
  have hτ_pos : 0 < τ := by
    rw [hτ_def]
    exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hτ_lt1 : τ < 1 := by
    have : τ ≤ 1 / 2 := by rw [hτ_def]; exact min_le_left _ _
    linarith
  have hτ_rpow_le : τ ^ (α - γ) ≤ (2 * A)⁻¹ := by
    have hle : τ ≤ (2 * A)⁻¹ ^ ((α - γ)⁻¹) := by rw [hτ_def]; exact min_le_right _ _
    calc τ ^ (α - γ)
        ≤ ((2 * A)⁻¹ ^ ((α - γ)⁻¹)) ^ (α - γ) :=
          Real.rpow_le_rpow (le_of_lt hτ_pos) hle (le_of_lt hαγ_pos)
      _ = (2 * A)⁻¹ ^ ((α - γ)⁻¹ * (α - γ)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (2 * A)⁻¹ := by rw [inv_mul_cancel₀ (ne_of_gt hαγ_pos), Real.rpow_one]
  have h2A_le : 2 * A * τ ^ α ≤ τ ^ γ := by
    have hmul : τ ^ α = τ ^ γ * τ ^ (α - γ) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; ring
    rw [hmul]
    calc 2 * A * (τ ^ γ * τ ^ (α - γ))
        = τ ^ γ * (2 * A * τ ^ (α - γ)) := by ring
      _ ≤ τ ^ γ * (2 * A * (2 * A)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_rpow_le (by positivity))
            (Real.rpow_nonneg (le_of_lt hτ_pos) _)
      _ = τ ^ γ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
  -- Set ε₀ := τ ^ α, so A * (τ ^ α + ε₀) = 2 * A * τ ^ α ≤ τ ^ γ
  set ε₀ := τ ^ α
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos hτ_pos α
  have hτ_gap_pos : 0 < τ ^ β - τ ^ γ := by
    have : τ ^ γ < τ ^ β := Real.rpow_lt_rpow_of_exponent_gt hτ_pos hτ_lt1 hβγ
    linarith
  -- Geometric series constant: C₁ = (τ^γ - τ^β)^{-1} ... wait: τ^β > τ^γ so denom is τ^β - τ^γ
  -- Exact step: φ(τ^{k+1} R) ≤ τ^γ φ(τ^k R) + B (τ^k R)^β
  -- By induction: φ(τ^k R) ≤ τ^{k γ} φ(R) + B R^β * τ^{(k-1) β} / (1 - τ^{γ - β})
  --   Wait: τ^{k γ} ≤ τ^{k β}, and ∑_{j=0}^{k-1} τ^{j γ} τ^{(k-1-j) β}
  --   = τ^{(k-1) β} ∑_{j=0}^{k-1} (τ^{γ - β})^j ≤ τ^{(k-1) β} / (1 - τ^{γ - β})
  --   = (τ^k)^β / (τ^β - τ^γ)!
  set D := τ ^ β - τ ^ γ
  have hD_pos : 0 < D := hτ_gap_pos
  have hD_inv_pos : 0 < D⁻¹ := inv_pos.mpr hD_pos
  set C := max (τ ^ (-β)) (τ ^ (-β) * D⁻¹)
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos hτ_pos (-β)) (le_max_left _ _)
  refine ⟨ε₀, C, hε₀_pos, hC_pos, fun R₀ B φ hR₀ hB hφ_nn hφ_mono hdec ρ R hρ hρR hRR₀ => ?_⟩
  -- Step 1: One-step contraction at ratio τ
  have hstep : ∀ r, 0 < r → r ≤ R₀ → φ (τ * r) ≤ τ ^ γ * φ r + B * r ^ β := by
    intro r hr hrR₀
    have hτr_pos : 0 < τ * r := mul_pos hτ_pos hr
    have hτr_le : τ * r ≤ r := by nlinarith [hτ_lt1, hr]
    have h1 := hdec (τ * r) r hτr_pos hτr_le hrR₀
    rw [mul_div_cancel_right₀ τ (ne_of_gt hr)] at h1
    have h2 : A * (τ ^ α + ε₀) = 2 * A * τ ^ α := by dsimp only [ε₀]; ring
    rw [h2] at h1
    have h3 : 2 * A * τ ^ α * φ r ≤ τ ^ γ * φ r :=
      mul_le_mul_of_nonneg_right h2A_le (hφ_nn r hr hrR₀)
    linarith only [h1, h3]
  -- Step 2: Induction on k : ℕ for φ(τ^k * R)
  have hind : ∀ k : ℕ,
      φ (τ ^ k * R) ≤ τ ^ (k * β) * φ R + B * (τ ^ k * R) ^ β * D⁻¹ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, Real.rpow_zero]
      have hterm_nn : 0 ≤ B * R ^ β * D⁻¹ := mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (by linarith) _)) (le_of_lt hD_inv_pos)
      linarith
    | succ k ih =>
      have hR_pos : 0 < R := lt_of_lt_of_le hρ hρR
      have hτk_pos : 0 < τ ^ k := pow_pos hτ_pos k
      have hτk_le1 : τ ^ k ≤ 1 := pow_le_one₀ (le_of_lt hτ_pos) (le_of_lt hτ_lt1)
      have hτkR_pos : 0 < τ ^ k * R := mul_pos hτk_pos hR_pos
      have hτkR_le : τ ^ k * R ≤ R₀ := le_trans (by nlinarith) hRR₀
      have hpow_eq : τ ^ (k + 1) * R = τ * (τ ^ k * R) := by ring
      rw [hpow_eq]
      have h1 := hstep (τ ^ k * R) hτkR_pos hτkR_le
      have h2 : τ ^ γ * φ (τ ^ k * R) ≤ τ ^ γ * (τ ^ ((k : ℝ) * β) * φ R + B * (τ ^ k * R) ^ β * D⁻¹) :=
        mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (le_of_lt hτ_pos) _)
      have hterm1 : τ ^ γ * (τ ^ ((k : ℝ) * β) * φ R) ≤ τ ^ (((k + 1 : ℕ) : ℝ) * β) * φ R := by
        have hτγ_le : τ ^ γ ≤ τ ^ β := le_of_lt (Real.rpow_lt_rpow_of_exponent_gt hτ_pos hτ_lt1 hβγ)
        have hmul_rpow : τ ^ β * τ ^ ((k : ℝ) * β) = τ ^ (((k + 1 : ℕ) : ℝ) * β) := by
          rw [← Real.rpow_add hτ_pos]; congr 1; push_cast; ring
        have hnn : 0 ≤ τ ^ ((k : ℝ) * β) * φ R :=
          mul_nonneg (Real.rpow_nonneg (le_of_lt hτ_pos) _) (hφ_nn R hR_pos hRR₀)
        calc τ ^ γ * (τ ^ ((k : ℝ) * β) * φ R)
            ≤ τ ^ β * (τ ^ ((k : ℝ) * β) * φ R) := mul_le_mul_of_nonneg_right hτγ_le hnn
          _ = (τ ^ β * τ ^ ((k : ℝ) * β)) * φ R := by ring
          _ = τ ^ (((k + 1 : ℕ) : ℝ) * β) * φ R := by rw [hmul_rpow]
      have hterm2 : τ ^ γ * (B * (τ ^ k * R) ^ β * D⁻¹) + B * (τ ^ k * R) ^ β =
          B * (τ * (τ ^ k * R)) ^ β * D⁻¹ := by
        rw [Real.mul_rpow (le_of_lt hτ_pos) (le_of_lt hτkR_pos)]
        have hD_eq : τ ^ γ * D⁻¹ + 1 = τ ^ β * D⁻¹ := by
          have hD_ne : D ≠ 0 := ne_of_gt hD_pos
          field_simp [hD_ne]
          dsimp only [D]
          ring
        calc τ ^ γ * (B * (τ ^ k * R) ^ β * D⁻¹) + B * (τ ^ k * R) ^ β
            = B * (τ ^ k * R) ^ β * (τ ^ γ * D⁻¹ + 1) := by ring
          _ = B * (τ ^ k * R) ^ β * (τ ^ β * D⁻¹) := by rw [hD_eq]
          _ = B * (τ ^ β * (τ ^ k * R) ^ β) * D⁻¹ := by ring
      linarith only [h1, h2, hterm1, hterm2]
  -- Step 3: Pick k : ℕ with τ^{k+1} * R < ρ ≤ τ^k * R
  have hR_pos : 0 < R := lt_of_lt_of_le hρ hρR
  have hratio_pos : 0 < ρ / R := div_pos hρ hR_pos
  have hratio_le1 : ρ / R ≤ 1 := (div_le_one hR_pos).mpr hρR
  -- Since τ ∈ (0, 1), ∃ k : ℕ such that τ^(k+1) < ρ/R ≤ τ^k
  have hexk : ∃ k : ℕ, τ ^ (k + 1) < ρ / R ∧ ρ / R ≤ τ ^ k := by
    have htend : Filter.Tendsto (fun n : ℕ => τ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hτ_pos) hτ_lt1
    have hev : ∃ n : ℕ, τ ^ n < ρ / R := by
      have h := (Metric.tendsto_atTop.mp htend) (ρ / R) hratio_pos
      obtain ⟨N, hN⟩ := h
      refine ⟨N, ?_⟩
      have hdist := hN N (le_refl N)
      rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hτ_pos N)] at hdist
      exact hdist
    let n₀ := Nat.find hev
    have hn₀_lt : τ ^ n₀ < ρ / R := Nat.find_spec hev
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have : n₀ = 0 := by omega
      rw [this, pow_zero] at hn₀_lt
      linarith
    refine ⟨n₀ - 1, ?_, ?_⟩
    · have : n₀ - 1 + 1 = n₀ := by omega
      rw [this]; exact hn₀_lt
    · have hlt : n₀ - 1 < n₀ := by omega
      have hnot := Nat.find_min hev hlt
      push Not at hnot
      exact hnot
  obtain ⟨k, hk_lt, hk_le⟩ := hexk
  have hρ_le_τkR : ρ ≤ τ ^ k * R := (div_le_iff₀ hR_pos).mp hk_le
  have hτkR_le_ρτ : τ ^ k * R ≤ τ⁻¹ * ρ := by
    have h1 : τ ^ (k + 1) * R < ρ := (lt_div_iff₀ hR_pos).mp hk_lt
    have h2 : τ * (τ ^ k * R) < ρ := by linarith [show τ ^ (k + 1) * R = τ * (τ ^ k * R) by ring]
    have h3 := mul_le_mul_of_nonneg_left (le_of_lt h2) (inv_nonneg.mpr (le_of_lt hτ_pos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hτ_pos), one_mul] at h3
  have hτkR_le_R₀ : τ ^ k * R ≤ R₀ := by
    have hτk_le1 : τ ^ k ≤ 1 := pow_le_one₀ (le_of_lt hτ_pos) (le_of_lt hτ_lt1)
    nlinarith
  have hφ_le := le_trans (hφ_mono ρ (τ ^ k * R) hρ hρ_le_τkR hτkR_le_R₀) (hind k)
  -- Bound τ^(k * β) = (τ^k)^β ≤ (τ⁻¹ * (ρ / R))^β = τ^(-β) * (ρ / R)^β
  have hτk_rpow_eq : τ ^ ((k : ℝ) * β) = (τ ^ k) ^ β := by
    rw [← Real.rpow_natCast τ k, ← Real.rpow_mul (le_of_lt hτ_pos)]
  have hτk_le_ratio : τ ^ k ≤ τ⁻¹ * (ρ / R) := by
    rw [mul_div_assoc', le_div_iff₀ hR_pos]
    linarith
  have hbound1 : τ ^ ((k : ℝ) * β) ≤ τ ^ (-β) * (ρ / R) ^ β := by
    rw [hτk_rpow_eq]
    calc (τ ^ k) ^ β
        ≤ (τ⁻¹ * (ρ / R)) ^ β := Real.rpow_le_rpow (pow_nonneg (le_of_lt hτ_pos) k) hτk_le_ratio (le_of_lt hβ)
      _ = (τ⁻¹) ^ β * (ρ / R) ^ β := Real.mul_rpow (inv_nonneg.mpr (le_of_lt hτ_pos)) (le_of_lt hratio_pos)
      _ = τ ^ (-β) * (ρ / R) ^ β := by rw [Real.inv_rpow (le_of_lt hτ_pos), Real.rpow_neg (le_of_lt hτ_pos)]
  have hbound2 : (τ ^ k * R) ^ β ≤ τ ^ (-β) * ρ ^ β := by
    calc (τ ^ k * R) ^ β
        ≤ (τ⁻¹ * ρ) ^ β := Real.rpow_le_rpow (by positivity) hτkR_le_ρτ (le_of_lt hβ)
      _ = (τ⁻¹) ^ β * ρ ^ β := Real.mul_rpow (inv_nonneg.mpr (le_of_lt hτ_pos)) (le_of_lt hρ)
      _ = τ ^ (-β) * ρ ^ β := by rw [Real.inv_rpow (le_of_lt hτ_pos), Real.rpow_neg (le_of_lt hτ_pos)]
  have hC1 : τ ^ (-β) ≤ C := le_max_left _ _
  have hC2 : τ ^ (-β) * D⁻¹ ≤ C := le_max_right _ _
  have hpart1 : τ ^ ((k : ℝ) * β) * φ R ≤ C * ((ρ / R) ^ β * φ R) := by
    calc τ ^ ((k : ℝ) * β) * φ R
        ≤ (τ ^ (-β) * (ρ / R) ^ β) * φ R := mul_le_mul_of_nonneg_right hbound1 (hφ_nn R hR_pos hRR₀)
      _ = τ ^ (-β) * ((ρ / R) ^ β * φ R) := by ring
      _ ≤ C * ((ρ / R) ^ β * φ R) :=
          mul_le_mul_of_nonneg_right hC1 (mul_nonneg (Real.rpow_nonneg (le_of_lt hratio_pos) _) (hφ_nn R hR_pos hRR₀))
  have hpart2 : B * (τ ^ k * R) ^ β * D⁻¹ ≤ C * (B * ρ ^ β) := by
    calc B * (τ ^ k * R) ^ β * D⁻¹
        ≤ B * (τ ^ (-β) * ρ ^ β) * D⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound2 hB) (le_of_lt hD_inv_pos)
      _ = (τ ^ (-β) * D⁻¹) * (B * ρ ^ β) := by ring
      _ ≤ C * (B * ρ ^ β) := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hB (Real.rpow_nonneg (le_of_lt hρ) _))
  linarith only [hφ_le, hpart1, hpart2]

end Griffith325
