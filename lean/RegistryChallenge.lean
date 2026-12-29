module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Paper.Statements

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace

namespace Griffith325

/-!
# Challenge Statements

Exact theorem statements checked against `RegistrySolution` by `comparator`.
All mathematical definitions live in `Griffith325.Defs` and `Griffith325.Paper.Statements`.
-/

theorem theorem_1_1_main {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (_ext : PublishedExternalInputs N hN CE)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Theorem_1_1_Statement N hN CE α hα0 hα1 := by
  sorry

theorem corollary_1_2_partial_reg {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (_ext : PublishedExternalInputs N hN CE) :
    Corollary_1_2_Statement N hN CE := by
  sorry

theorem theorem_1_1_c1_alpha_half {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (_ext : PublishedExternalInputs N hN CE)
    (α : ℝ) (hα0 : 0 < α) (_hα1 : α < 1) :
    ∃ (ε₀ c : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < c ∧ c < 1 ∧
      ∀ (Ω : Set (Euc N)) (h₁ : ℝ) (hh₁ : 0 ≤ h₁)
        (M : GriffithAlmostMinimizer Ω CE (powerGauge h₁ α hh₁ hα0))
        (x₀ : Euc N) (r₀ : ℝ),
        x₀ ∈ M.K → 0 < r₀ → Metric.ball x₀ r₀ ⊆ Ω →
        ∀ ν : Euc N, IsOptimalNormal M.K x₀ r₀ ν →
          0 < jumpNormWith M.u M.K Ω x₀ r₀ ν →
          betaK M.K x₀ r₀ + (jumpNormWith M.u M.K Ω x₀ r₀ ν)⁻¹ +
            (powerGauge h₁ α hh₁ hα0).val r₀ ≤ ε₀ →
          IsC1AlphaGraph hN M.K x₀ (c * r₀) ⟨α / 2, by positivity⟩ ∧
          IsEmbeddedC1AlphaHypersurface hN M.K (Metric.ball x₀ (c * r₀)) ⟨α / 2, by positivity⟩ := by
  sorry

theorem theorem_1_1_c1_half {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (_ext : PublishedExternalInputs N hN CE) :
    ∃ (ε₀ c : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < c ∧ c < 1 ∧
      ∀ (Ω : Set (Euc N))
        (M : GriffithAlmostMinimizer Ω CE zeroGauge)
        (x₀ : Euc N) (r₀ : ℝ),
        x₀ ∈ M.K → 0 < r₀ → Metric.ball x₀ r₀ ⊆ Ω →
        ∀ ν : Euc N, IsOptimalNormal M.K x₀ r₀ ν →
          0 < jumpNormWith M.u M.K Ω x₀ r₀ ν →
          betaK M.K x₀ r₀ + (jumpNormWith M.u M.K Ω x₀ r₀ ν)⁻¹ ≤ ε₀ →
          IsEmbeddedC1AlphaHypersurface hN M.K (Metric.ball x₀ (c * r₀)) ⟨1 / 2, by norm_num⟩ := by
  sorry

theorem corollary_1_2_partial_regularity {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (_ext : PublishedExternalInputs N hN CE) :
    Corollary_1_2_Statement N hN CE := by
  sorry

theorem lemma_4_3_good_direction_cone {m : ℕ} {X : Type*}
    (B₁ : Set X) (x₀ : X)
    (a_prime : X → EuclideanSpace ℝ (Fin m)) (a_last : X → ℝ)
    (c₀ : ℝ) (_hc₀ : 0 < c₀)
    (_h0 : c₀ ^ 2 ≤ ‖a_prime x₀‖ ^ 2 + (a_last x₀) ^ 2)
    (_hosc : ∀ x ∈ B₁,
      ‖a_prime x - a_prime x₀‖ ^ 2 + (a_last x - a_last x₀) ^ 2 ≤ (c₀ / 200) ^ 2) :
    ∃ w_star : EuclideanSpace ℝ (Fin m),
      ‖w_star‖ ≤ 19 / 100 ∧
      ∀ w ∈ Metric.ball w_star (1 / 100 : ℝ),
        ‖w‖ < 1 / 4 ∧
        ∀ x ∈ B₁,
          c₀ / 50 ≤ |inner ℝ (a_prime x) w + a_last x| ∧
          c₀ / 50 ≤ |inner ℝ (a_prime x) (-w) + a_last x| := by
  sorry

theorem lemma_4_4_antipodal_jacobian {m : ℕ}
    (ν' : EuclideanSpace ℝ (Fin m)) (ν_N : ℝ) (_hunit : ‖ν'‖ ^ 2 + ν_N ^ 2 = 1)
    (w : EuclideanSpace ℝ (Fin m)) (_hw : ‖w‖ < 1 / 4) :
    ((1 / 2 : ℝ) * (|inner ℝ ν' w + ν_N| + |inner ℝ ν' (-w) + ν_N|) =
        max |ν_N| |inner ℝ ν' w|) ∧
    (max |ν_N| |inner ℝ ν' w| ≤ 1 - (1 / 2 : ℝ) * (if |ν_N| < 1 / 2 then 1 else 0)) ∧
    (1 / 2 ≤ |ν_N| → 1 / 4 < |inner ℝ ν' w + ν_N|) := by
  sorry

theorem lemma_5_1_nitsche_reflection {N : ℕ} (_hN : 2 ≤ N)
    (D : Set (Euc (N - 1))) (_hD : MeasurableSet D) (a h : ℝ) (_hh : 0 < h)
    (G : Euc (N - 1) × ℝ → Mat N)
    (_h_int_slice : ∀ᵐ x' ∂(volume.restrict D),
      IntegrableOn (fun z => frobNormSq (symPart (G (x', a + z)))) (Ioo 0 (2 * h)) volume)
    (_h_int_lhs_slice : ∀ᵐ x' ∂(volume.restrict D),
      IntegrableOn (fun y => frobNormSq (symPart (Matrix.of fun i j : Fin N =>
        if i.val = N - 1 then
          if j.val = N - 1 then 3 * G (x', a + y) i j - 8 * G (x', a + 2 * y) i j
          else -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
        else
          if j.val = N - 1 then -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
          else 3 * G (x', a + y) i j - 2 * G (x', a + 2 * y) i j))) (Ioo 0 h) volume)
    (_h_int_D_lhs : IntegrableOn
      (fun x' => ∫ y in Ioo 0 h, frobNormSq (symPart (Matrix.of fun i j : Fin N =>
        if i.val = N - 1 then
          if j.val = N - 1 then 3 * G (x', a + y) i j - 8 * G (x', a + 2 * y) i j
          else -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
        else
          if j.val = N - 1 then -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
          else 3 * G (x', a + y) i j - 2 * G (x', a + 2 * y) i j))) D volume)
    (_h_int_D_rhs : IntegrableOn
      (fun x' => ∫ z in Ioo 0 (2 * h), frobNormSq (symPart (G (x', a + z)))) D volume) :
    (∫ x' in D, ∫ y in Ioo 0 h, frobNormSq (symPart (Matrix.of fun i j : Fin N =>
      if i.val = N - 1 then
        if j.val = N - 1 then 3 * G (x', a + y) i j - 8 * G (x', a + 2 * y) i j
        else -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
      else
        if j.val = N - 1 then -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
        else 3 * G (x', a + y) i j - 2 * G (x', a + 2 * y) i j))) ≤
    82 * ∫ x' in D, ∫ z in Ioo 0 (2 * h), frobNormSq (symPart (G (x', a + z))) := by
  sorry

namespace Registry

theorem lemma_4_2_affine_anticoncentration {N : ℕ} (_hN : 2 ≤ N)
    {wStar α : Euc (N - 1)} {ρ₀ β M₀ : ℝ}
    (_hρ₀ : 0 < ρ₀) (_hM₀ : 0 ≤ M₀)
    {A : Set (Euc (N - 1))}
    (_hA_sub : A ⊆ Metric.ball wStar ρ₀)
    (_hA_meas : MeasurableSet A)
    (_hA_vol : (volume (Metric.ball wStar ρ₀)).toReal / 4 ≤ (volume A).toReal)
    (_hL_bound : ∀ w ∈ A, |inner ℝ α w + β| ≤ M₀) :
    ‖α‖ ≤ ((8 * unitBallVol (N - 2) / unitBallVol (N - 1)) / ρ₀) * M₀ ∧
    ∀ w ∈ Metric.ball wStar ρ₀,
      |inner ℝ α w + β| ≤ (1 + 2 * (8 * unitBallVol (N - 2) / unitBallVol (N - 1))) * M₀ := by
  sorry

theorem prop_5_3_svd_hyperplane_bound {N : ℕ} (_hN : 2 ≤ N)
    (a : AffineMapN N) (_hskew : a.IsRigid)
    (ω_N : ℝ) (_hω : 0 < ω_N)
    (_hnorm : 1 ≤ Real.sqrt ω_N * (frobNorm a.A + ‖a.b‖)) :
    (frobNorm a.A ≤ 1 / (4 * Real.sqrt ω_N) ∧
      ∀ y : Euc (N - 1), ‖y‖ ≤ 1 / 2 →
        1 / (2 * Real.sqrt ω_N) ≤
          ‖a.eval (WithLp.toLp 2 (fun i : Fin N => if h : i.val < N - 1 then y ⟨i.val, h⟩ else 0))‖) ∨
    (1 / (4 * Real.sqrt ω_N) < frobNorm a.A ∧
      ∃ (e : Euc (N - 1)) (u : Euc N) (σ₁ : ℝ),
        ‖e‖ = 1 ∧ ‖u‖ = 1 ∧
        1 / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * ω_N)) < σ₁ ∧
        ∀ y : Euc (N - 1),
          σ₁ * |inner ℝ y e + inner ℝ a.b u / σ₁| ≤
            ‖a.eval (WithLp.toLp 2 (fun i : Fin N => if h : i.val < N - 1 then y ⟨i.val, h⟩ else 0))‖) := by
  sorry

theorem lemma_9_1_constant_hierarchy {N : ℕ} (_hN : 2 ≤ N)
    (C_star C_el C_mass C_def C_flat κ₀ eps_star eps_flat eps_Ahlf : ℝ)
    (_hC_star : 1 ≤ C_star) (_hC_el : 1 ≤ C_el) (_hC_mass : 1 ≤ C_mass)
    (_hC_def : 1 ≤ C_def) (_hC_flat : 2 ≤ C_flat)
    (_hκ₀ : 0 < κ₀ ∧ κ₀ ≤ 10 ^ (-6 : ℤ))
    (_heps_star : 0 < eps_star ∧ eps_star < 1)
    (_heps_flat : 0 < eps_flat) (_heps_Ahlf : 0 < eps_Ahlf)
    (eps_el eps_hole eps_mass : ℝ → ℝ) (eps_jump_lam1 : ℝ) (eps_jump_gam C_el_b : ℝ → ℝ)
    (_heps_el : ∀ b, 0 < b → 0 < eps_el b)
    (_heps_hole : ∀ b, 0 < b → 0 < eps_hole b)
    (_heps_mass : ∀ b, 0 < b → 0 < eps_mass b)
    (_heps_jump_lam1 : 0 < eps_jump_lam1)
    (_heps_jump_gam : ∀ b, 0 < b → 0 < eps_jump_gam b)
    (_hC_el_b : ∀ b, 0 < b → 1 ≤ C_el_b b)
    (lam_LL : ℝ → ℝ → ℝ) (_hlam_LL : ∀ δ₁ b, 0 < δ₁ → 0 < b → 0 < lam_LL δ₁ b)
    (delta_hole : ℝ → ℝ) (_hdelta_hole : ∀ κ, 0 < κ → 0 < delta_hole κ)
    (ε₁ : ℝ) (_hε₁ : 0 < ε₁) :
    ∃ (b δ₁ δ₂ δ₃ δ₄ κ_hole δ₅ : ℝ),
      0 < b ∧ b ≤ κ₀ / 2 ∧ 8 * C_star * κ₀ ^ (-(3 / 2 : ℝ)) * Real.sqrt b ≤ 1 ∧
      C_el * b ≤ 1 / 4 ∧ 2 * Real.sqrt b ≤ 1 ∧
      0 < δ₅ ∧ δ₅ ≤ δ₄ ∧ δ₄ ≤ δ₃ ∧ δ₃ ≤ δ₂ ∧ δ₂ ≤ δ₁ ∧ 5 * δ₁ ≤ ε₁ ∧
      0 < κ_hole ∧ δ₅ ≤ delta_hole κ_hole ∧
      δ₁ ≤ eps_el b ∧ δ₁ ≤ eps_hole b ∧ δ₁ + δ₄ ≤ eps_mass b ∧
      δ₃ ≤ eps_jump_lam1 ∧ δ₁ ≤ eps_jump_gam b ∧ δ₁ ≤ eps_flat ∧ δ₅ ≤ eps_Ahlf ∧
      2 * κ₀⁻¹ * δ₁ ≤ eps_star ∧
      C_mass ^ 2 * b ^ (1 - (N : ℤ)) * (δ₃ + δ₁ * δ₂ + 2 * δ₄ + δ₅) ≤ δ₂ ∧
      C_el * b * δ₃ + C_el_b b * (δ₁ * δ₂ + δ₄ + δ₅) ≤ δ₃ ∧
      C_def * (δ₃ + δ₁ * δ₂ + δ₄ + δ₅) ≤ lam_LL δ₁ b * κ₀ ^ (N - 1) ∧
      C_flat * b ^ (1 - (N : ℤ)) * κ_hole ≤ δ₄ / 2 := by
  sorry

end Registry

end Griffith325
