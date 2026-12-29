module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Griffith325

/-!
# Lemma 9.1 Core: 9-Node Acyclic Constant-Hierarchy DAG (`lem:joint-small`)

Pure real-arithmetic formalization of the strict acyclic constant construction
`b → ε^* → δ₁ → λ_LL → δ₂ → δ₃ → δ₄ → κ_hole → δ₅`
in Lemma 9.1 of the paper, proving that the five scale-invariant inequalities
`β_k ≤ δ₁`, `m_k ≤ δ₂`, `ω_k ≤ δ₃`, `η_k ≤ δ₄`, `j_k + h_k ≤ δ₅`
are strictly preserved from scale `b^k r₀` to `b^{k+1} r₀` for all `k : ℕ`,
and yield `β_k + ω_k + m_k + η_k + j_k + h_k ≤ ε₁` across all scales `k : ℕ`.
-/

/-- Input constants for the 9-node acyclic constant hierarchy of Lemma 9.1. -/
structure JointSmallParams (N : ℕ) where
  hN : 2 ≤ N
  C_star : ℝ
  C_el : ℝ
  C_mass : ℝ
  C_def : ℝ
  C_flat : ℝ
  κ₀ : ℝ
  eps_star : ℝ
  eps_flat : ℝ
  eps_Ahlf : ℝ
  hC_star : 1 ≤ C_star
  hC_el : 1 ≤ C_el
  hC_mass : 1 ≤ C_mass
  hC_def : 1 ≤ C_def
  hC_flat : 2 ≤ C_flat
  hκ₀ : 0 < κ₀ ∧ κ₀ ≤ 10 ^ (-6 : ℤ)
  heps_star : 0 < eps_star ∧ eps_star < 1
  heps_flat : 0 < eps_flat
  heps_Ahlf : 0 < eps_Ahlf
  /-- Scale-dependent constants & thresholds. -/
  eps_el : ℝ → ℝ
  eps_hole : ℝ → ℝ
  eps_mass : ℝ → ℝ
  eps_jump_lam1 : ℝ
  eps_jump_gam : ℝ → ℝ
  C_el_b : ℝ → ℝ
  heps_el : ∀ b, 0 < b → 0 < eps_el b
  heps_hole : ∀ b, 0 < b → 0 < eps_hole b
  heps_mass : ∀ b, 0 < b → 0 < eps_mass b
  heps_jump_lam1 : 0 < eps_jump_lam1
  heps_jump_gam : ∀ b, 0 < b → 0 < eps_jump_gam b
  hC_el_b : ∀ b, 0 < b → 1 ≤ C_el_b b
  /-- Allard–Labourie threshold `λ_LL(δ₁, b) > 0`. -/
  lam_LL : ℝ → ℝ → ℝ
  hlam_LL : ∀ δ₁ b, 0 < δ₁ → 0 < b → 0 < lam_LL δ₁ b
  /-- Hole-filling jump/gauge threshold `δ_hole(κ) > 0`. -/
  delta_hole : ℝ → ℝ
  hdelta_hole : ∀ κ, 0 < κ → 0 < delta_hole κ

/-- Output tuple `(b, ε^*, δ₁, λ_LL, δ₂, δ₃, δ₄, κ_hole, δ₅)` of the acyclic DAG. -/
structure JointSmallHierarchy (N : ℕ) (P : JointSmallParams N) (ε₁ : ℝ) where
  b : ℝ
  eps_s : ℝ
  δ₁ : ℝ
  lam_LL_val : ℝ
  δ₂ : ℝ
  δ₃ : ℝ
  δ₄ : ℝ
  κ_hole : ℝ
  δ₅ : ℝ
  hb_pos : 0 < b
  hb_le_half_κ₀ : b ≤ P.κ₀ / 2
  hb_flat : 8 * P.C_star * P.κ₀ ^ (-(3 / 2 : ℝ)) * Real.sqrt b ≤ 1
  hb_el : P.C_el * b ≤ 1 / 4
  hb_jump : 2 * Real.sqrt b ≤ 1
  heps_s_pos : 0 < eps_s
  hδ₁_pos : 0 < δ₁
  hδ₁_le_eps : δ₁ ≤ eps_s
  hδ₁_le_target : 5 * δ₁ ≤ ε₁
  hlam_eq : lam_LL_val = P.lam_LL δ₁ b
  hδ₂_pos : 0 < δ₂
  hδ₂_le : δ₂ ≤ δ₁
  hδ₃_pos : 0 < δ₃
  hδ₃_eq : δ₃ = δ₂ * b ^ (N - 1) / (4 * P.C_mass ^ 2)
  hδ₃_le : δ₃ ≤ δ₂
  hδ₄_pos : 0 < δ₄
  hδ₄_le : δ₄ ≤ δ₃
  hκ_hole_pos : 0 < κ_hole
  hκ_hole_eq : κ_hole = b ^ (N - 1) * δ₄ / (2 * P.C_flat)
  hδ₅_pos : 0 < δ₅
  hδ₅_le_δ₄ : δ₅ ≤ δ₄
  hδ₅_le_hole : δ₅ ≤ P.delta_hole κ_hole
  /-- Threshold bounds needed to invoke Propositions 5.3, 6.6, 8.1, 8.3, 8.4 and `[LL23 Lem 4.1]`. -/
  hδ₁_el : δ₁ ≤ P.eps_el b
  hδ₁_hole : δ₁ ≤ P.eps_hole b
  hδ₁_mass : δ₁ + δ₄ ≤ P.eps_mass b
  hδ₁_jump_lam : δ₃ ≤ P.eps_jump_lam1
  hδ₁_jump_gam : δ₁ ≤ P.eps_jump_gam b
  hδ₁_flat_thresh : δ₁ ≤ P.eps_flat
  hδ₅_Ahlf : δ₅ ≤ P.eps_Ahlf
  hδ₁_allard : 2 * P.κ₀⁻¹ * δ₁ ≤ P.eps_star
  /-- The four key step-closure algebraic inequalities of Lemma 9.1. -/
  hstep_mass : P.C_mass ^ 2 * b ^ (1 - (N : ℤ)) * (δ₃ + δ₁ * δ₂ + 2 * δ₄ + δ₅) ≤ δ₂
  hstep_energy : P.C_el * b * δ₃ + P.C_el_b b * (δ₁ * δ₂ + δ₄ + δ₅) ≤ δ₃
  hstep_defect : P.C_def * (δ₃ + δ₁ * δ₂ + δ₄ + δ₅) ≤ lam_LL_val * P.κ₀ ^ (N - 1)
  hstep_hole : P.C_flat * b ^ (1 - (N : ℤ)) * κ_hole ≤ δ₄ / 2

/-- **Lemma 9.1, Acyclic DAG Construction**: For every `ε₁ > 0` and valid parameter bundle `P`,
the 9-node acyclic constant hierarchy exists and satisfies all threshold and step-closure bounds. -/
theorem lemma_9_1_constant_hierarchy {N : ℕ} (P : JointSmallParams N) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    Nonempty (JointSmallHierarchy N P ε₁) := by
  have hκ₀_pos : 0 < P.κ₀ := P.hκ₀.1
  have hCstar_pos : 0 < P.C_star := by linarith [P.hC_star]
  have hCel_pos : 0 < P.C_el := by linarith [P.hC_el]
  have hCmass_pos : 0 < P.C_mass := by linarith [P.hC_mass]
  have hCdef_pos : 0 < P.C_def := by linarith [P.hC_def]
  have hCflat_pos : 0 < P.C_flat := by linarith [P.hC_flat]
  -- (1) Fix b > 0 (using opaque existential bindings so `min` trees never unfold in `isDefEq`)
  obtain ⟨A_flat, hA_flat_def⟩ : ∃ x : ℝ, x = 8 * P.C_star * P.κ₀ ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hA_flat_pos : 0 < A_flat := by
    rw [hA_flat_def]
    have : 0 < P.κ₀ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hκ₀_pos _
    positivity
  obtain ⟨b, hb_def⟩ : ∃ x : ℝ,
      x = min (min (P.κ₀ / 2) (1 / (4 * P.C_el))) (min (1 / 4) (1 / A_flat ^ 2)) := ⟨_, rfl⟩
  have hb_pos : 0 < b := by
    rw [hb_def]
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hb_le_κ₀ : b ≤ P.κ₀ / 2 := by rw [hb_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hb_le_el : b ≤ 1 / (4 * P.C_el) := by rw [hb_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hb_le_quarter : b ≤ 1 / 4 := by rw [hb_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hb_le_A : b ≤ 1 / A_flat ^ 2 := by rw [hb_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hb_el : P.C_el * b ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hb_le_el (le_of_lt hCel_pos)
    calc P.C_el * b ≤ P.C_el * (1 / (4 * P.C_el)) := this
      _ = 1 / 4 := by field_simp [ne_of_gt hCel_pos]
  have hb_jump : 2 * Real.sqrt b ≤ 1 := by
    have h1 : Real.sqrt b ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hb_le_quarter
    have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hb_flat : 8 * P.C_star * P.κ₀ ^ (-(3 / 2 : ℝ)) * Real.sqrt b ≤ 1 := by
    rw [← hA_flat_def]
    have h1 : Real.sqrt b ≤ Real.sqrt (1 / A_flat ^ 2) := Real.sqrt_le_sqrt hb_le_A
    have h2 : Real.sqrt (1 / A_flat ^ 2) = 1 / A_flat := by
      rw [show (1 / A_flat ^ 2 : ℝ) = (1 / A_flat) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h3 : Real.sqrt b ≤ 1 / A_flat := by linarith
    have := mul_le_mul_of_nonneg_left h3 (le_of_lt hA_flat_pos)
    calc A_flat * Real.sqrt b ≤ A_flat * (1 / A_flat) := this
      _ = 1 := by field_simp [ne_of_gt hA_flat_pos]
  -- (2) Fix ε^* > 0
  have hCelb_pos : 0 < P.C_el_b b := by linarith [P.hC_el_b b hb_pos]
  have hbN_pos : 0 < b ^ (N - 1) := pow_pos hb_pos (N - 1)
  obtain ⟨eps_s, heps_s_def⟩ : ∃ x : ℝ,
      x = min (min (min (P.eps_el b) (P.eps_hole b))
                   (min (P.eps_mass b / 2) (P.eps_jump_lam1 / 2)))
              (min (min (P.eps_jump_gam b / 2) (min P.eps_flat P.eps_Ahlf))
                   (min (P.κ₀ * P.eps_star / 2)
                        (min (b ^ (N - 1) / (4 * P.C_mass ^ 2))
                             (b ^ (N - 1) / (16 * P.C_mass ^ 2 * P.C_el_b b))))) := ⟨_, rfl⟩
  have heps_s_pos : 0 < eps_s := by
    rw [heps_s_def]
    have h1 := P.heps_el b hb_pos
    have h2 := P.heps_hole b hb_pos
    have h3 := P.heps_mass b hb_pos
    have h4 := P.heps_jump_lam1
    have h5 := P.heps_jump_gam b hb_pos
    have h6 := P.heps_flat
    have h7 := P.heps_Ahlf
    have h8 := P.heps_star.1
    refine lt_min (lt_min (lt_min h1 h2) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (lt_min h6 h7))
              (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  -- (3) Fix δ₁ ∈ (0, eps_s] with 5 * δ₁ ≤ ε₁, and λ_LL
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ x : ℝ, x = min eps_s (ε₁ / 5) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_def]; exact lt_min heps_s_pos (by positivity)
  have hδ₁_le_eps : δ₁ ≤ eps_s := by rw [hδ₁_def]; exact min_le_left _ _
  have hδ₁_le_target : 5 * δ₁ ≤ ε₁ := by
    have : δ₁ ≤ ε₁ / 5 := by rw [hδ₁_def]; exact min_le_right _ _
    linarith
  obtain ⟨lam_LL_val, hlam_def⟩ : ∃ x : ℝ, x = P.lam_LL δ₁ b := ⟨_, rfl⟩
  have hlam_pos : 0 < lam_LL_val := by rw [hlam_def]; exact P.hlam_LL δ₁ b hδ₁_pos hb_pos
  -- (4) Choose δ₂ ∈ (0, δ₁]
  have hκN_pos : 0 < P.κ₀ ^ (N - 1) := pow_pos hκ₀_pos (N - 1)
  obtain ⟨δ₂, hδ₂_def⟩ : ∃ x : ℝ,
      x = min δ₁
        (min (lam_LL_val * P.κ₀ ^ (N - 1) / (4 * P.C_def * δ₁))
             (lam_LL_val * P.κ₀ ^ (N - 1) * P.C_mass ^ 2 / (P.C_def * b ^ (N - 1)))) := ⟨_, rfl⟩
  have hδ₂_pos : 0 < δ₂ := by
    rw [hδ₂_def]; exact lt_min hδ₁_pos (lt_min (by positivity) (by positivity))
  have hδ₂_le : δ₂ ≤ δ₁ := by rw [hδ₂_def]; exact min_le_left _ _
  -- (5) Set δ₃ := δ₂ * b^(N-1) / (4 * C_mass^2)
  obtain ⟨δ₃, hδ₃_def⟩ : ∃ x : ℝ, x = δ₂ * b ^ (N - 1) / (4 * P.C_mass ^ 2) := ⟨_, rfl⟩
  have hδ₃_pos : 0 < δ₃ := by rw [hδ₃_def]; positivity
  have hb_le_1 : b ≤ 1 := by linarith
  have hbN_le_1 : b ^ (N - 1) ≤ 1 := pow_le_one₀ (le_of_lt hb_pos) hb_le_1
  have h4Cm_ge_1 : 1 ≤ 4 * P.C_mass ^ 2 := by
    have h1 : (1 : ℝ) ≤ P.C_mass ^ 2 := by nlinarith only [P.hC_mass]
    linarith only [h1]
  have hδ₃_le : δ₃ ≤ δ₂ := by
    rw [hδ₃_def, div_le_iff₀ (by positivity)]
    calc δ₂ * b ^ (N - 1)
        ≤ δ₂ * 1 := mul_le_mul_of_nonneg_left hbN_le_1 (le_of_lt hδ₂_pos)
      _ ≤ δ₂ * (4 * P.C_mass ^ 2) := mul_le_mul_of_nonneg_left h4Cm_ge_1 (le_of_lt hδ₂_pos)
  -- (6) Choose δ₄ ∈ (0, δ₃]
  obtain ⟨δ₄, hδ₄_def⟩ : ∃ x : ℝ,
      x = min δ₃
        (min (δ₂ * b ^ (N - 1) / (8 * P.C_mass ^ 2))
             (min (δ₃ / (4 * P.C_el_b b)) (lam_LL_val * P.κ₀ ^ (N - 1) / (4 * P.C_def)))) := ⟨_, rfl⟩
  have hδ₄_pos : 0 < δ₄ := by
    rw [hδ₄_def]; exact lt_min hδ₃_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ₄_le : δ₄ ≤ δ₃ := by rw [hδ₄_def]; exact min_le_left _ _
  -- (7) Set κ_hole and δ₅
  obtain ⟨κ_hole, hκ_hole_def⟩ : ∃ x : ℝ, x = b ^ (N - 1) * δ₄ / (2 * P.C_flat) := ⟨_, rfl⟩
  have hκ_hole_pos : 0 < κ_hole := by rw [hκ_hole_def]; positivity
  obtain ⟨δ₅, hδ₅_def⟩ : ∃ x : ℝ, x = min δ₄ (P.delta_hole κ_hole) := ⟨_, rfl⟩
  have hδ₅_pos : 0 < δ₅ := by rw [hδ₅_def]; exact lt_min hδ₄_pos (P.hdelta_hole κ_hole hκ_hole_pos)
  have hδ₅_le_δ₄ : δ₅ ≤ δ₄ := by rw [hδ₅_def]; exact min_le_left _ _
  have hδ₅_le_hole : δ₅ ≤ P.delta_hole κ_hole := by rw [hδ₅_def]; exact min_le_right _ _
  -- Extract eps_s component bounds
  have hδ₁_el : δ₁ ≤ P.eps_el b :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hδ₁_hole : δ₁ ≤ P.eps_hole b :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hδ₁_mass_half : δ₁ ≤ P.eps_mass b / 2 :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ₁_jump_lam_half : δ₁ ≤ P.eps_jump_lam1 / 2 :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hδ₁_jump_gam_half : δ₁ ≤ P.eps_jump_gam b / 2 :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hδ₁_flat_thresh : δ₁ ≤ P.eps_flat :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hδ₁_Ahlf : δ₁ ≤ P.eps_Ahlf :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hδ₁_allard_raw : δ₁ ≤ P.κ₀ * P.eps_star / 2 :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ₁_mass_fac : δ₁ ≤ b ^ (N - 1) / (4 * P.C_mass ^ 2) :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hδ₁_el_fac : δ₁ ≤ b ^ (N - 1) / (16 * P.C_mass ^ 2 * P.C_el_b b) :=
    le_trans hδ₁_le_eps (by rw [heps_s_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  -- Key zpow identity: b^(1 - N) = (b^(N - 1))⁻¹
  have hb_zpow : b ^ (1 - (N : ℤ)) = (b ^ (N - 1))⁻¹ := by
    have hN2 := P.hN
    have hN1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
    rw [hN1, zpow_neg, zpow_natCast]
  -- Verify the four step-closure inequalities
  have hstep_mass : P.C_mass ^ 2 * b ^ (1 - (N : ℤ)) * (δ₃ + δ₁ * δ₂ + 2 * δ₄ + δ₅) ≤ δ₂ := by
    rw [hb_zpow]
    have hA1 : P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₃ = δ₂ / 4 := by
      rw [hδ₃_def]; field_simp [ne_of_gt hbN_pos, ne_of_gt hCmass_pos]
    have hA2 : P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * (δ₁ * δ₂) ≤ δ₂ / 4 := by
      have h1 : P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₁ ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hδ₁_mass_fac (by positivity : 0 ≤ P.C_mass ^ 2 * (b ^ (N - 1))⁻¹)
        calc P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₁
            ≤ P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * (b ^ (N - 1) / (4 * P.C_mass ^ 2)) := this
          _ = 1 / 4 := by field_simp [ne_of_gt hbN_pos, ne_of_gt hCmass_pos]
      calc P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * (δ₁ * δ₂)
          = (P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₁) * δ₂ := by ring
        _ ≤ (1 / 4) * δ₂ := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ₂_pos)
        _ = δ₂ / 4 := by ring
    have hδ₄_mass : δ₄ ≤ δ₂ * b ^ (N - 1) / (8 * P.C_mass ^ 2) := by
      rw [hδ₄_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hA3 : P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₄ ≤ δ₂ / 8 := by
      have := mul_le_mul_of_nonneg_left hδ₄_mass (by positivity : 0 ≤ P.C_mass ^ 2 * (b ^ (N - 1))⁻¹)
      calc P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₄
          ≤ P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * (δ₂ * b ^ (N - 1) / (8 * P.C_mass ^ 2)) := this
        _ = δ₂ / 8 := by field_simp [ne_of_gt hbN_pos, ne_of_gt hCmass_pos]
    have hA4 : P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₅ ≤ δ₂ / 8 :=
      le_trans (mul_le_mul_of_nonneg_left hδ₅_le_δ₄ (by positivity)) hA3
    have hdist : P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * (δ₃ + δ₁ * δ₂ + 2 * δ₄ + δ₅) =
        P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₃ +
        P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * (δ₁ * δ₂) +
        2 * (P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₄) +
        P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₅ := by ring
    linarith only [hdist, hA1, hA2, hA3, hA4, hδ₂_pos]
  have hstep_energy : P.C_el * b * δ₃ + P.C_el_b b * (δ₁ * δ₂ + δ₄ + δ₅) ≤ δ₃ := by
    have hE1 : P.C_el * b * δ₃ ≤ δ₃ / 4 := by
      calc P.C_el * b * δ₃ ≤ (1 / 4) * δ₃ := mul_le_mul_of_nonneg_right hb_el (le_of_lt hδ₃_pos)
        _ = δ₃ / 4 := by ring
    have hδ₂_eq : δ₂ = 4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₃ := by
      rw [hδ₃_def]; field_simp [ne_of_gt hbN_pos, ne_of_gt hCmass_pos]
    have hE2 : P.C_el_b b * (δ₁ * δ₂) ≤ δ₃ / 4 := by
      rw [hδ₂_eq]
      have hfac : P.C_el_b b * (δ₁ * (4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹)) ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hδ₁_el_fac
          (by positivity : 0 ≤ P.C_el_b b * (4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹))
        calc P.C_el_b b * (δ₁ * (4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹))
            = P.C_el_b b * (4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹) * δ₁ := by ring
          _ ≤ P.C_el_b b * (4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹) *
                (b ^ (N - 1) / (16 * P.C_mass ^ 2 * P.C_el_b b)) := this
          _ = 1 / 4 := by field_simp [ne_of_gt hbN_pos, ne_of_gt hCmass_pos, ne_of_gt hCelb_pos]; ring
      calc P.C_el_b b * (δ₁ * (4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹ * δ₃))
          = (P.C_el_b b * (δ₁ * (4 * P.C_mass ^ 2 * (b ^ (N - 1))⁻¹))) * δ₃ := by ring
        _ ≤ (1 / 4) * δ₃ := mul_le_mul_of_nonneg_right hfac (le_of_lt hδ₃_pos)
        _ = δ₃ / 4 := by ring
    have hδ₄_el : δ₄ ≤ δ₃ / (4 * P.C_el_b b) := by
      rw [hδ₄_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hE3 : P.C_el_b b * δ₄ ≤ δ₃ / 4 := by
      have := mul_le_mul_of_nonneg_left hδ₄_el (le_of_lt hCelb_pos)
      calc P.C_el_b b * δ₄ ≤ P.C_el_b b * (δ₃ / (4 * P.C_el_b b)) := this
        _ = δ₃ / 4 := by field_simp [ne_of_gt hCelb_pos]
    have hE4 : P.C_el_b b * δ₅ ≤ δ₃ / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hδ₅_le_δ₄ (le_of_lt hCelb_pos)) hE3
    have hdist : P.C_el_b b * (δ₁ * δ₂ + δ₄ + δ₅) =
        P.C_el_b b * (δ₁ * δ₂) + P.C_el_b b * δ₄ + P.C_el_b b * δ₅ := by ring
    linarith only [hdist, hE1, hE2, hE3, hE4]
  have hstep_defect : P.C_def * (δ₃ + δ₁ * δ₂ + δ₄ + δ₅) ≤ lam_LL_val * P.κ₀ ^ (N - 1) := by
    have hδ₂_def1 : δ₂ ≤ lam_LL_val * P.κ₀ ^ (N - 1) / (4 * P.C_def * δ₁) := by
      rw [hδ₂_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ₂_def2 : δ₂ ≤ lam_LL_val * P.κ₀ ^ (N - 1) * P.C_mass ^ 2 / (P.C_def * b ^ (N - 1)) := by
      rw [hδ₂_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hδ₄_def_b : δ₄ ≤ lam_LL_val * P.κ₀ ^ (N - 1) / (4 * P.C_def) := by
      rw [hδ₄_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hD1 : P.C_def * δ₃ ≤ lam_LL_val * P.κ₀ ^ (N - 1) / 4 := by
      rw [hδ₃_def]
      have := mul_le_mul_of_nonneg_left hδ₂_def2 (by positivity : 0 ≤ P.C_def * b ^ (N - 1) / (4 * P.C_mass ^ 2))
      calc P.C_def * (δ₂ * b ^ (N - 1) / (4 * P.C_mass ^ 2))
          = P.C_def * b ^ (N - 1) / (4 * P.C_mass ^ 2) * δ₂ := by ring
        _ ≤ P.C_def * b ^ (N - 1) / (4 * P.C_mass ^ 2) *
              (lam_LL_val * P.κ₀ ^ (N - 1) * P.C_mass ^ 2 / (P.C_def * b ^ (N - 1))) := this
        _ = lam_LL_val * P.κ₀ ^ (N - 1) / 4 := by
            field_simp [ne_of_gt hbN_pos, ne_of_gt hCmass_pos, ne_of_gt hCdef_pos]
    have hD2 : P.C_def * (δ₁ * δ₂) ≤ lam_LL_val * P.κ₀ ^ (N - 1) / 4 := by
      have := mul_le_mul_of_nonneg_left hδ₂_def1 (by positivity : 0 ≤ P.C_def * δ₁)
      calc P.C_def * (δ₁ * δ₂) = P.C_def * δ₁ * δ₂ := by ring
        _ ≤ P.C_def * δ₁ * (lam_LL_val * P.κ₀ ^ (N - 1) / (4 * P.C_def * δ₁)) := this
        _ = lam_LL_val * P.κ₀ ^ (N - 1) / 4 := by field_simp [ne_of_gt hCdef_pos, ne_of_gt hδ₁_pos]
    have hD3 : P.C_def * δ₄ ≤ lam_LL_val * P.κ₀ ^ (N - 1) / 4 := by
      have := mul_le_mul_of_nonneg_left hδ₄_def_b (le_of_lt hCdef_pos)
      calc P.C_def * δ₄ ≤ P.C_def * (lam_LL_val * P.κ₀ ^ (N - 1) / (4 * P.C_def)) := this
        _ = lam_LL_val * P.κ₀ ^ (N - 1) / 4 := by field_simp [ne_of_gt hCdef_pos]
    have hD4 : P.C_def * δ₅ ≤ lam_LL_val * P.κ₀ ^ (N - 1) / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hδ₅_le_δ₄ (le_of_lt hCdef_pos)) hD3
    have hdist : P.C_def * (δ₃ + δ₁ * δ₂ + δ₄ + δ₅) =
        P.C_def * δ₃ + P.C_def * (δ₁ * δ₂) + P.C_def * δ₄ + P.C_def * δ₅ := by ring
    linarith only [hdist, hD1, hD2, hD3, hD4]
  have hstep_hole : P.C_flat * b ^ (1 - (N : ℤ)) * κ_hole ≤ δ₄ / 2 := by
    rw [hb_zpow, hκ_hole_def]
    have : P.C_flat * (b ^ (N - 1))⁻¹ * (b ^ (N - 1) * δ₄ / (2 * P.C_flat)) = δ₄ / 2 := by
      field_simp [ne_of_gt hbN_pos, ne_of_gt hCflat_pos]
    linarith
  exact ⟨{
    b := b
    eps_s := eps_s
    δ₁ := δ₁
    lam_LL_val := lam_LL_val
    δ₂ := δ₂
    δ₃ := δ₃
    δ₄ := δ₄
    κ_hole := κ_hole
    δ₅ := δ₅
    hb_pos := hb_pos
    hb_le_half_κ₀ := hb_le_κ₀
    hb_flat := hb_flat
    hb_el := hb_el
    hb_jump := hb_jump
    heps_s_pos := heps_s_pos
    hδ₁_pos := hδ₁_pos
    hδ₁_le_eps := hδ₁_le_eps
    hδ₁_le_target := hδ₁_le_target
    hlam_eq := hlam_def
    hδ₂_pos := hδ₂_pos
    hδ₂_le := hδ₂_le
    hδ₃_pos := hδ₃_pos
    hδ₃_eq := hδ₃_def
    hδ₃_le := hδ₃_le
    hδ₄_pos := hδ₄_pos
    hδ₄_le := hδ₄_le
    hκ_hole_pos := hκ_hole_pos
    hκ_hole_eq := hκ_hole_def
    hδ₅_pos := hδ₅_pos
    hδ₅_le_δ₄ := hδ₅_le_δ₄
    hδ₅_le_hole := hδ₅_le_hole
    hδ₁_el := hδ₁_el
    hδ₁_hole := hδ₁_hole
    hδ₁_mass := by linarith [hδ₄_le, hδ₃_le, hδ₂_le]
    hδ₁_jump_lam := by linarith [hδ₃_le, hδ₂_le, P.heps_jump_lam1]
    hδ₁_jump_gam := by linarith [P.heps_jump_gam b hb_pos]
    hδ₁_flat_thresh := hδ₁_flat_thresh
    hδ₅_Ahlf := by linarith [hδ₅_le_δ₄, hδ₄_le, hδ₃_le, hδ₂_le]
    hδ₁_allard := by
      have := mul_le_mul_of_nonneg_left hδ₁_allard_raw (by positivity : 0 ≤ 2 * P.κ₀⁻¹)
      calc 2 * P.κ₀⁻¹ * δ₁ ≤ 2 * P.κ₀⁻¹ * (P.κ₀ * P.eps_star / 2) := this
        _ = P.eps_star := by field_simp [ne_of_gt hκ₀_pos]
    hstep_mass := hstep_mass
    hstep_energy := hstep_energy
    hstep_defect := hstep_defect
    hstep_hole := hstep_hole
  }⟩

/-- **Inductive Scale Persistence (Lemma 9.1 iteration)**:
If the six scale-invariant sequences `(β_k, m_k, ω_k, η_k, j_k, h_k)` satisfy the five one-step
estimates at every scale `k` where the hierarchy holds, then starting from
`β_0 + ω_0 + m_0 + η_0 + j_0 + h_0 ≤ δ₅` preserves all five bounds at every scale `k : ℕ`
and keeps their sum `≤ ε₁`. -/
theorem lemma_9_1_inductive_persistence {N : ℕ} {P : JointSmallParams N} {ε₁ : ℝ}
    (H : JointSmallHierarchy N P ε₁)
    (β m ω η j h : ℕ → ℝ)
    (hnn : ∀ k, 0 ≤ β k ∧ 0 ≤ m k ∧ 0 ≤ ω k ∧ 0 ≤ η k ∧ 0 ≤ j k ∧ 0 ≤ h k)
    (hinit : β 0 + ω 0 + m 0 + η 0 + j 0 + h 0 ≤ H.δ₅)
    (hstep : ∀ k,
      β k ≤ H.δ₁ → m k ≤ H.δ₂ → ω k ≤ H.δ₃ → η k ≤ H.δ₄ → j k + h k ≤ H.δ₅ →
      m (k + 1) ≤ P.C_mass ^ 2 * H.b ^ (1 - (N : ℤ)) * (ω k + β k * m k + 2 * η k + (j k + h k)) ∧
      ω (k + 1) ≤ P.C_el * H.b * ω k + P.C_el_b H.b * (β k * m k + η k + (j k + h k)) ∧
      β (k + 1) ≤ 8 * P.C_star * P.κ₀ ^ (-(3 / 2 : ℝ)) * Real.sqrt H.b * H.δ₁ ∧
      η (k + 1) ≤ P.C_flat * H.b ^ (1 - (N : ℤ)) * H.κ_hole ∧
      j (k + 1) + h (k + 1) ≤ 2 * Real.sqrt H.b * j k + h k) :
    ∀ k : ℕ,
      β k ≤ H.δ₁ ∧ m k ≤ H.δ₂ ∧ ω k ≤ H.δ₃ ∧ η k ≤ H.δ₄ ∧ j k + h k ≤ H.δ₅ ∧
      β k + ω k + m k + η k + j k + h k ≤ ε₁ := by
  have hmain : ∀ k : ℕ,
      β k ≤ H.δ₁ ∧ m k ≤ H.δ₂ ∧ ω k ≤ H.δ₃ ∧ η k ≤ H.δ₄ ∧ j k + h k ≤ H.δ₅ := by
    intro k
    induction k with
    | zero =>
      obtain ⟨hβ0, hm0, hω0, hη0, hj0, hh0⟩ := hnn 0
      refine ⟨by linarith [H.hδ₅_le_δ₄, H.hδ₄_le, H.hδ₃_le, H.hδ₂_le],
              by linarith [H.hδ₅_le_δ₄, H.hδ₄_le, H.hδ₃_le],
              by linarith [H.hδ₅_le_δ₄, H.hδ₄_le],
              by linarith [H.hδ₅_le_δ₄],
              by linarith⟩
    | succ k ih =>
      obtain ⟨hβk, hmk, hωk, hηk, hjhk⟩ := ih
      obtain ⟨hβn, hmn, hωn, hηn, hjn, hhn⟩ := hnn k
      obtain ⟨hm1, hω1, hβ1, hη1, hjh1⟩ := hstep k hβk hmk hωk hηk hjhk
      have hprod : β k * m k ≤ H.δ₁ * H.δ₂ := mul_le_mul hβk hmk hmn (le_of_lt H.hδ₁_pos)
      have hCelb_nn : 0 ≤ P.C_el_b H.b := by linarith [P.hC_el_b H.b H.hb_pos]
      have hCmass_fac_nn : 0 ≤ P.C_mass ^ 2 * H.b ^ (1 - (N : ℤ)) :=
        mul_nonneg (sq_nonneg _) (zpow_nonneg (le_of_lt H.hb_pos) _)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · calc β (k + 1)
            ≤ 8 * P.C_star * P.κ₀ ^ (-(3 / 2 : ℝ)) * Real.sqrt H.b * H.δ₁ := hβ1
          _ ≤ 1 * H.δ₁ := mul_le_mul_of_nonneg_right H.hb_flat (le_of_lt H.hδ₁_pos)
          _ = H.δ₁ := one_mul _
      · calc m (k + 1)
            ≤ P.C_mass ^ 2 * H.b ^ (1 - (N : ℤ)) * (ω k + β k * m k + 2 * η k + (j k + h k)) := hm1
          _ ≤ P.C_mass ^ 2 * H.b ^ (1 - (N : ℤ)) * (H.δ₃ + H.δ₁ * H.δ₂ + 2 * H.δ₄ + H.δ₅) :=
              mul_le_mul_of_nonneg_left (by linarith) hCmass_fac_nn
          _ ≤ H.δ₂ := H.hstep_mass
      · calc ω (k + 1)
            ≤ P.C_el * H.b * ω k + P.C_el_b H.b * (β k * m k + η k + (j k + h k)) := hω1
          _ ≤ P.C_el * H.b * H.δ₃ + P.C_el_b H.b * (H.δ₁ * H.δ₂ + H.δ₄ + H.δ₅) :=
              add_le_add (mul_le_mul_of_nonneg_left hωk (mul_nonneg (by linarith [P.hC_el]) (le_of_lt H.hb_pos)))
                (mul_le_mul_of_nonneg_left (by linarith) hCelb_nn)
          _ ≤ H.δ₃ := H.hstep_energy
      · linarith [hη1, H.hstep_hole, H.hδ₄_pos]
      · have hj_le : 2 * Real.sqrt H.b * j k ≤ j k := by
          calc 2 * Real.sqrt H.b * j k ≤ 1 * j k := mul_le_mul_of_nonneg_right H.hb_jump hjn
            _ = j k := one_mul _
        linarith
  intro k
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain k
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  linarith [H.hδ₅_le_δ₄, H.hδ₄_le, H.hδ₃_le, H.hδ₂_le, H.hδ₁_le_target]

end Griffith325
