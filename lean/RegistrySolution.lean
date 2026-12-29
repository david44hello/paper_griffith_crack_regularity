module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace

namespace Griffith325

/-!
# Solution Entrypoints

Proves every theorem listed in `comparator.json` and `RegistryChallenge.lean` from `Griffith325`.
-/

theorem theorem_1_1_c1_alpha_half {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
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
  obtain ⟨ε₀, c, hε₀, hε₀_le, hc0, hc1, hmain⟩ := theorem_1_1_main hN ext α hα0 hα1
  refine ⟨ε₀, c, hε₀, hε₀_le, hc0, hc1, fun Ω h₁ hh₁ M x₀ r₀ hx₀ hr₀ hB ν hν hj hsmall => ?_⟩
  have hres := hmain Ω h₁ hh₁ M x₀ r₀ hx₀ hr₀ hB ν hν hj hsmall
  exact ⟨hres.1, hres.2.1⟩

theorem theorem_1_1_c1_half {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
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
  obtain ⟨ε₀, c, hε₀, hε₀_le, hc0, hc1, hmain⟩ :=
    theorem_1_1_main hN ext (1 / 2) (by norm_num) (by norm_num)
  refine ⟨ε₀, c, hε₀, hε₀_le, hc0, hc1, fun Ω M x₀ r₀ hx₀ hr₀ hB ν hν hj hsmall => ?_⟩
  let M' := M.toZeroPowerGauge (1 / 2) (by norm_num)
  have hsmall' : betaK M'.K x₀ r₀ + (jumpNormWith M'.u M'.K Ω x₀ r₀ ν)⁻¹ +
      (powerGauge 0 (1 / 2) (le_refl 0) (by norm_num)).val r₀ ≤ ε₀ := by
    simpa [M', GriffithAlmostMinimizer.toZeroPowerGauge, powerGauge] using hsmall
  exact (hmain Ω 0 (le_refl 0) M' x₀ r₀ hx₀ hr₀ hB ν hν hj hsmall').2.2 rfl

theorem corollary_1_2_partial_regularity {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    Corollary_1_2_Statement N hN CE :=
  corollary_1_2_partial_reg hN ext

theorem lemma_5_1_nitsche_reflection {N : ℕ} (hN : 2 ≤ N)
    (D : Set (Euc (N - 1))) (hD : MeasurableSet D) (a h : ℝ) (hh : 0 < h)
    (G : Euc (N - 1) × ℝ → Mat N)
    (h_int_slice : ∀ᵐ x' ∂(volume.restrict D),
      IntegrableOn (fun z => frobNormSq (symPart (G (x', a + z)))) (Ioo 0 (2 * h)) volume)
    (h_int_lhs_slice : ∀ᵐ x' ∂(volume.restrict D),
      IntegrableOn (fun y => frobNormSq (symPart (Matrix.of fun i j : Fin N =>
        if i.val = N - 1 then
          if j.val = N - 1 then 3 * G (x', a + y) i j - 8 * G (x', a + 2 * y) i j
          else -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
        else
          if j.val = N - 1 then -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
          else 3 * G (x', a + y) i j - 2 * G (x', a + 2 * y) i j))) (Ioo 0 h) volume)
    (h_int_D_lhs : IntegrableOn
      (fun x' => ∫ y in Ioo 0 h, frobNormSq (symPart (Matrix.of fun i j : Fin N =>
        if i.val = N - 1 then
          if j.val = N - 1 then 3 * G (x', a + y) i j - 8 * G (x', a + 2 * y) i j
          else -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
        else
          if j.val = N - 1 then -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
          else 3 * G (x', a + y) i j - 2 * G (x', a + 2 * y) i j))) D volume)
    (h_int_D_rhs : IntegrableOn
      (fun x' => ∫ z in Ioo 0 (2 * h), frobNormSq (symPart (G (x', a + z)))) D volume) :
    (∫ x' in D, ∫ y in Ioo 0 h, frobNormSq (symPart (Matrix.of fun i j : Fin N =>
      if i.val = N - 1 then
        if j.val = N - 1 then 3 * G (x', a + y) i j - 8 * G (x', a + 2 * y) i j
        else -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
      else
        if j.val = N - 1 then -3 * G (x', a + y) i j + 4 * G (x', a + 2 * y) i j
        else 3 * G (x', a + y) i j - 2 * G (x', a + 2 * y) i j))) ≤
    82 * ∫ x' in D, ∫ z in Ioo 0 (2 * h), frobNormSq (symPart (G (x', a + z))) :=
  lemma_5_1_nitsche_reflection_kernel hN D hD a h hh G
    h_int_slice h_int_lhs_slice h_int_D_lhs h_int_D_rhs

namespace Registry

theorem lemma_4_2_affine_anticoncentration {N : ℕ} (hN : 2 ≤ N)
    {wStar α : Euc (N - 1)} {ρ₀ β M₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hM₀ : 0 ≤ M₀)
    {A : Set (Euc (N - 1))}
    (hA_sub : A ⊆ Metric.ball wStar ρ₀)
    (hA_meas : MeasurableSet A)
    (hA_vol : (volume (Metric.ball wStar ρ₀)).toReal / 4 ≤ (volume A).toReal)
    (hL_bound : ∀ w ∈ A, |inner ℝ α w + β| ≤ M₀) :
    ‖α‖ ≤ ((8 * unitBallVol (N - 2) / unitBallVol (N - 1)) / ρ₀) * M₀ ∧
    ∀ w ∈ Metric.ball wStar ρ₀,
      |inner ℝ α w + β| ≤ (1 + 2 * (8 * unitBallVol (N - 2) / unitBallVol (N - 1))) * M₀ :=
  Griffith325.lemma_4_2_affine_anticoncentration hN hρ₀ hM₀ hA_sub hA_meas hA_vol hL_bound

theorem prop_5_3_svd_hyperplane_bound {N : ℕ} (hN : 2 ≤ N)
    (a : AffineMapN N) (hskew : a.IsRigid)
    (ω_N : ℝ) (hω : 0 < ω_N)
    (hnorm : 1 ≤ Real.sqrt ω_N * (frobNorm a.A + ‖a.b‖)) :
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
            ‖a.eval (WithLp.toLp 2 (fun i : Fin N => if h : i.val < N - 1 then y ⟨i.val, h⟩ else 0))‖) :=
  Griffith325.prop_5_3_svd_hyperplane_bound hN a hskew ω_N hω hnorm

theorem lemma_9_1_constant_hierarchy {N : ℕ} (hN : 2 ≤ N)
    (C_star C_el C_mass C_def C_flat κ₀ eps_star eps_flat eps_Ahlf : ℝ)
    (hC_star : 1 ≤ C_star) (hC_el : 1 ≤ C_el) (hC_mass : 1 ≤ C_mass)
    (hC_def : 1 ≤ C_def) (hC_flat : 2 ≤ C_flat)
    (hκ₀ : 0 < κ₀ ∧ κ₀ ≤ 10 ^ (-6 : ℤ))
    (heps_star : 0 < eps_star ∧ eps_star < 1)
    (heps_flat : 0 < eps_flat) (heps_Ahlf : 0 < eps_Ahlf)
    (eps_el eps_hole eps_mass : ℝ → ℝ) (eps_jump_lam1 : ℝ) (eps_jump_gam C_el_b : ℝ → ℝ)
    (heps_el : ∀ b, 0 < b → 0 < eps_el b)
    (heps_hole : ∀ b, 0 < b → 0 < eps_hole b)
    (heps_mass : ∀ b, 0 < b → 0 < eps_mass b)
    (heps_jump_lam1 : 0 < eps_jump_lam1)
    (heps_jump_gam : ∀ b, 0 < b → 0 < eps_jump_gam b)
    (hC_el_b : ∀ b, 0 < b → 1 ≤ C_el_b b)
    (lam_LL : ℝ → ℝ → ℝ) (hlam_LL : ∀ δ₁ b, 0 < δ₁ → 0 < b → 0 < lam_LL δ₁ b)
    (delta_hole : ℝ → ℝ) (hdelta_hole : ∀ κ, 0 < κ → 0 < delta_hole κ)
    (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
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
  let P : JointSmallParams N :=
    { hN := hN, C_star := C_star, C_el := C_el, C_mass := C_mass, C_def := C_def,
      C_flat := C_flat, κ₀ := κ₀, eps_star := eps_star, eps_flat := eps_flat,
      eps_Ahlf := eps_Ahlf, hC_star := hC_star, hC_el := hC_el, hC_mass := hC_mass,
      hC_def := hC_def, hC_flat := hC_flat, hκ₀ := hκ₀, heps_star := heps_star,
      heps_flat := heps_flat, heps_Ahlf := heps_Ahlf, eps_el := eps_el, eps_hole := eps_hole,
      eps_mass := eps_mass, eps_jump_lam1 := eps_jump_lam1, eps_jump_gam := eps_jump_gam,
      C_el_b := C_el_b, heps_el := heps_el, heps_hole := heps_hole, heps_mass := heps_mass,
      heps_jump_lam1 := heps_jump_lam1, heps_jump_gam := heps_jump_gam, hC_el_b := hC_el_b,
      lam_LL := lam_LL, hlam_LL := hlam_LL, delta_hole := delta_hole, hdelta_hole := hdelta_hole }
  obtain ⟨H⟩ := Griffith325.lemma_9_1_constant_hierarchy P ε₁ hε₁
  exact ⟨H.b, H.δ₁, H.δ₂, H.δ₃, H.δ₄, H.κ_hole, H.δ₅,
    H.hb_pos, H.hb_le_half_κ₀, H.hb_flat, H.hb_el, H.hb_jump,
    H.hδ₅_pos, H.hδ₅_le_δ₄, H.hδ₄_le, H.hδ₃_le, H.hδ₂_le, H.hδ₁_le_target,
    H.hκ_hole_pos, H.hδ₅_le_hole,
    H.hδ₁_el, H.hδ₁_hole, H.hδ₁_mass, H.hδ₁_jump_lam, H.hδ₁_jump_gam, H.hδ₁_flat_thresh,
    H.hδ₅_Ahlf, H.hδ₁_allard,
    H.hstep_mass, H.hstep_energy, (by simpa only [H.hlam_eq] using H.hstep_defect), H.hstep_hole⟩

end Registry

end Griffith325
