module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Kernels.Lemma52_AffineNorm
public import Griffith325.Proofs.Sec6_Scaling
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 6 (Part 2): Rigid-Motion Stability Across Scales and Jump Scaling/Shifting

This module formalizes:
- **Lemma 6.5 (`lem:jump-stab`)**: Uniform rigid-motion stability across scales `r ∈ [γ r₀, r₀]`
  and shifted centers `x ∈ K ∩ B(x₀, r₀/4)` with exponent `ϑ = 1 / (4 * (N - 1))`, proved via
  `korn_poincare_cap`, `lemma_5_2_affine_norm_equiv`, and geometric-series summation with
  interpolation between trivial energy scaling and the Ahlfors upper bound `ω_u ≤ Cbar_Ahlf`.
- **Proposition 6.6 (`prop:jump-scale`)**: Jump scaling `J_u(x₀, b r₀) ≥ (1/2) b^{-1/2} J_u(x₀, r₀)`
  and jump shifting `J_u(x, r₀/2) ≥ 2^{-1/2} J_u(x₀, r₀)`.
- **Bridge `jumpNorm_ge_half_jumpNormWith`**: Compares `J_u(x₀, r₀)` (infimum over optimal normals)
  with `J_u(x₀, r₀; ν₀)` for any single optimal normal `ν₀`.
-/

/-- Local helper: `IntegrableOn |e(M.u)|^2 (B(x₀, r) \ M.K)` whenever `B(x₀, r) ⊆ Ω` and
`h.val r ≤ ext.eps_Ahlf`. -/
private lemma jump_ahlfors_integrable_ball {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x₀ : Euc N} {r : ℝ} (hr : 0 < r) (hB : Metric.ball x₀ r ⊆ Ω)
    (hh : h.val r ≤ ext.eps_Ahlf) :
    IntegrableOn (fun x => frobNormSq (symGrad M.u (Ω \ M.K) x)) (Metric.ball x₀ r \ M.K) volume := by
  let f : Euc N → ℝ := fun x => frobNormSq (symGrad M.u (Ω \ M.K) x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by
    dsimp only [f]; unfold frobNormSq frobInner
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  let rseq : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * r
  have hrseq_pos : ∀ n, 0 < rseq n := fun n => by
    dsimp only [rseq]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact mul_pos (by linarith) hr
  have hrseq_lt : ∀ n, rseq n < r := fun n => by
    dsimp only [rseq]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hrseq_mono : Monotone rseq := fun m n hmn => by
    dsimp only [rseq]
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hle
    nlinarith
  let S : ℕ → Set (Euc N) := fun n => Metric.ball x₀ (rseq n) \ M.K
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n => by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    have heq : S n = Metric.ball x₀ (rseq n) \ F := by
      ext x; simp only [S, Set.mem_sdiff, hKF, mem_inter_iff]
      exact ⟨fun ⟨hxB, hxnot⟩ => ⟨hxB, fun hxF => hxnot ⟨hxF, hB (Metric.ball_subset_ball (le_of_lt (hrseq_lt n)) hxB)⟩⟩,
        fun ⟨hxB, hxnot⟩ => ⟨hxB, fun hx => hxnot hx.1⟩⟩
    rw [heq]; exact measurableSet_ball.diff hF_cl.measurableSet
  have hunion : Metric.ball x₀ r \ M.K = ⋃ n : ℕ, S n := by
    ext x; simp only [S, Set.mem_sdiff, mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨hxB, hxK⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hxB) hr)
      refine ⟨n, ?_, hxK⟩
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) < (r - dist x x₀) / r :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
      have h2 := (lt_div_iff₀ hr).mp h1
      dsimp only [rseq]; linarith
    · rintro ⟨n, hxB, hxK⟩; exact ⟨lt_trans hxB (hrseq_lt n), hxK⟩
  have hsub_int : ∀ n, IntegrableOn f (S n) volume := fun n => by
    have hcb : closure (Metric.ball x₀ (rseq n)) ⊆ Ω :=
      (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (hrseq_lt n))).trans hB
    have hcpct : IsCompact (closure (Metric.ball x₀ (rseq n))) :=
      (isCompact_closedBall x₀ (rseq n)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    exact (M.hloc_fin (Metric.ball x₀ (rseq n)) isOpen_ball hcb hcpct).1
  have hmeas : AEStronglyMeasurable f (volume.restrict (Metric.ball x₀ r \ M.K)) := by
    rw [hunion]
    refine AEStronglyMeasurable.mono_measure ?_ (Measure.restrict_iUnion_le)
    exact aestronglyMeasurable_sum_measure_iff.mpr fun n => (hsub_int n).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  let f' : Euc N → ℝ := hmeas.mk f
  have hf'_sm : StronglyMeasurable f' := hmeas.stronglyMeasurable_mk
  have hf'_ae : f =ᵐ[volume.restrict (Metric.ball x₀ r \ M.K)] f' := hmeas.ae_eq_mk
  have hlint_eq : ∫⁻ x in Metric.ball x₀ r \ M.K, ‖f x‖ₑ = ∫⁻ x in Metric.ball x₀ r \ M.K, ‖f' x‖ₑ :=
    lintegral_congr_ae (hf'_ae.mono fun x hx => by dsimp only; rw [hx])
  have hBK_meas : MeasurableSet (Metric.ball x₀ r \ M.K) := by
    rw [hunion]; exact MeasurableSet.iUnion hS_meas
  have hind_eq : (fun x => (Metric.ball x₀ r \ M.K).indicator (fun y => ‖f' y‖ₑ) x) =
      fun x => ⨆ n : ℕ, (S n).indicator (fun y => ‖f' y‖ₑ) x := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ r \ M.K
    · rw [Set.indicator_of_mem hx]; rw [hunion] at hx
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ x)
      exact le_trans (le_of_eq (Set.indicator_of_mem hn₀ (fun y => ‖f' y‖ₑ)).symm)
        (le_iSup (fun n => (S n).indicator (fun y => ‖f' y‖ₑ) x) n₀)
    · rw [Set.indicator_of_notMem hx]; symm
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      rw [Set.indicator_of_notMem (fun hn => hx (hunion ▸ mem_iUnion.mpr ⟨n, hn⟩))]
  have hind_mono : Monotone (fun n : ℕ => (S n).indicator (fun y => ‖f' y‖ₑ)) := fun m n hmn x => by
    dsimp only
    by_cases hx : x ∈ S m
    · have hxn : x ∈ S n := ⟨Metric.ball_subset_ball (hrseq_mono hmn) hx.1, hx.2⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxn]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hind_meas : ∀ n, Measurable ((S n).indicator (fun y => ‖f' y‖ₑ)) := fun n =>
    hf'_sm.eNorm.indicator (hS_meas n)
  have hsup_eq : ∫⁻ x in Metric.ball x₀ r \ M.K, ‖f' x‖ₑ = ⨆ n : ℕ, ∫⁻ x in S n, ‖f' x‖ₑ := by
    rw [← lintegral_indicator hBK_meas, hind_eq, lintegral_iSup hind_meas hind_mono]
    congr 1; ext n; rw [lintegral_indicator (hS_meas n)]
  have hbound : ∀ n : ℕ, ∫⁻ x in S n, ‖f' x‖ₑ ≤ ENNReal.ofReal (r ^ (N - 1) * ext.Cbar_Ahlf) := by
    intro n
    have hSn_sub : S n ⊆ Metric.ball x₀ r \ M.K := fun x hx => hunion ▸ mem_iUnion.mpr ⟨n, hx⟩
    have hae_n : f =ᵐ[volume.restrict (S n)] f' := ae_restrict_of_ae_restrict_of_subset hSn_sub hf'_ae
    have hcongr : ∫⁻ x in S n, ‖f x‖ₑ = ∫⁻ x in S n, ‖f' x‖ₑ :=
      lintegral_congr_ae (hae_n.mono fun x hx => by dsimp only; rw [hx])
    rw [← hcongr]
    have h1 : ∫⁻ x in S n, ‖f x‖ₑ = ENNReal.ofReal (∫ x in S n, f x) := by
      have hof : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x => Real.eNorm_eq_ofReal (hf_nn x)
      simp_rw [hof]
      exact (ofReal_integral_eq_lintegral_ofReal (hsub_int n) (ae_of_all _ hf_nn)).symm
    rw [h1]
    have hahlf := (ext.ahlfors_regularity M x₀ (rseq n) (hrseq_pos n)
      ((Metric.ball_subset_ball (le_of_lt (hrseq_lt n))).trans hB)
      (le_trans (h.mono (rseq n) r (hrseq_pos n) (le_of_lt (hrseq_lt n))) hh)).1
    have hint_le : ∫ x in S n, f x ≤ r ^ (N - 1) * ext.Cbar_Ahlf := by
      unfold omegaU at hahlf
      have hpow : (rseq n) ^ (1 - (N : ℤ)) = ((rseq n) ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      rw [hpow] at hahlf
      have hmul := mul_le_mul_of_nonneg_left hahlf (pow_nonneg (le_of_lt (hrseq_pos n)) (N - 1))
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (pow_pos (hrseq_pos n) (N - 1))), one_mul] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (le_of_lt (hrseq_pos n)) (le_of_lt (hrseq_lt n)) _) (by linarith [ext.hCbar_Ahlf]))
    exact ENNReal.ofReal_le_ofReal hint_le
  rw [HasFiniteIntegral, hlint_eq, hsup_eq]
  exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top

/-- Helper: single-step rigid-motion comparison between two overlapping polar caps `D₁ ⊆ B(x₁, r₁)`
and `D₂ ⊆ B(x₂, r₂)` containing a common ball `B(z, r₂ / 8)`. -/
private lemma rigid_motion_overlap_bound {N : ℕ} (hN : 2 ≤ N)
    {c_aff C_KP : ℝ} (hc_aff : 0 < c_aff) (hC_KP : 0 < C_KP)
    (haff : ∀ (a : AffineMapN N) (x₀ : Euc N) (r : ℝ) (U : Set (Euc N)),
      0 < r → MeasurableSet U → U ⊆ Metric.ball x₀ r →
      (1 / (8 : ℝ) ^ N) * (volume (Metric.ball x₀ r)).toReal ≤ (volume U).toReal →
      (∀ x ∈ Metric.ball x₀ r, ‖a.eval x‖ ≤ c_aff * r ^ (-(N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2)) ∧
      frobNorm a.A ≤ c_aff * r ^ (-1 - (N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2))
    {Ω : Set (Euc N)} (u : Euc N → Euc N) (K : Set (Euc N))
    {x₁ x₂ z : Euc N} {r₁ r₂ : ℝ} {D₁ D₂ : Set (Euc N)} {a₁ a₂ : AffineMapN N}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₂_ge : r₁ / 2 ≤ r₂) (hr₂_le : r₂ ≤ r₁)
    (hBov_sub2 : Metric.ball z (r₂ / 8) ⊆ Metric.ball x₂ r₂)
    (hBov_D1 : Metric.ball z (r₂ / 8) ⊆ D₁)
    (hBov_D2 : Metric.ball z (r₂ / 8) ⊆ D₂)
    (hD1_sub : D₁ ⊆ Metric.ball x₁ r₁ \ K)
    (hD2_sub : D₂ ⊆ Metric.ball x₁ r₁ \ K)
    (hint_e : IntegrableOn (fun y => frobNormSq (symGrad u (Ω \ K) y)) (Metric.ball x₁ r₁ \ K) volume)
    (hI1 : IntegrableOn (fun y => ‖u y - a₁.eval y‖ ^ 2) D₁ volume)
    (hI2 : IntegrableOn (fun y => ‖u y - a₂.eval y‖ ^ 2) D₂ volume)
    (hKP1 : (∫ y in D₁, ‖u y - a₁.eval y‖ ^ 2) ≤ C_KP * r₁ ^ 2 * ∫ y in D₁, frobNormSq (symGrad u (Ω \ K) y))
    (hKP2 : (∫ y in D₂, ‖u y - a₂.eval y‖ ^ 2) ≤ C_KP * r₂ ^ 2 * ∫ y in D₂, frobNormSq (symGrad u (Ω \ K) y)) :
    ∀ y ∈ Metric.ball x₂ r₂,
      ‖a₁.eval y - a₂.eval y‖ ≤
        (2 * c_aff * (2 : ℝ) ^ ((N : ℝ) / 2) * Real.sqrt C_KP) *
          Real.sqrt r₁ * Real.sqrt (omegaU u K Ω x₁ r₁) := by
  let a : AffineMapN N := ⟨a₁.A - a₂.A, a₁.b - a₂.b⟩
  have ha_eval : ∀ y, a.eval y = a₁.eval y - a₂.eval y := fun y => by
    ext i
    change (a₁.A - a₂.A).mulVec y.ofLp i + (a₁.b - a₂.b) i =
      (a₁.A.mulVec y.ofLp i + a₁.b i) - (a₂.A.mulVec y.ofLp i + a₂.b i)
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    simp only [PiLp.sub_apply]
    ring
  let U := Metric.ball z (r₂ / 8)
  have hU_vol : (1 / (8 : ℝ) ^ N) * (volume (Metric.ball x₂ r₂)).toReal ≤ (volume U).toReal := by
    dsimp only [U]
    rw [Measure.addHaar_ball_of_pos volume z (by positivity : 0 < r₂ / 8),
        Measure.addHaar_ball_of_pos volume x₂ hr₂, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        show r₂ / 8 = (1 / 8) * r₂ by ring, mul_pow, one_div_pow]
    linarith
  have haff_res := (haff a x₂ r₂ U hr₂ measurableSet_ball hBov_sub2 hU_vol).1
  -- Bound ∫_U ‖a.eval y‖^2 ≤ 2 ∫_{D₁} ‖u - a₁‖^2 + 2 ∫_{D₂} ‖u - a₂‖^2
  have ha_cont : Continuous a.eval := by
    have hlin : Continuous (matMulEuc a.A) := by
      have : matMulEuc a.A = fun y => (EuclideanSpace.equiv (Fin N) ℝ).symm
          (a.A.mulVec (EuclideanSpace.equiv (Fin N) ℝ y)) := rfl
      rw [this]
      exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
        ((Matrix.mulVecLin a.A).continuous_of_finiteDimensional.comp
          (EuclideanSpace.equiv (Fin N) ℝ).continuous)
    exact hlin.add continuous_const
  have ha_int : IntegrableOn (fun y => ‖a.eval y‖ ^ 2) U volume :=
    (ha_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z (r₂ / 8)) |>.mono_set
      Metric.ball_subset_closedBall
  have hpt : ∀ y, ‖a.eval y‖ ^ 2 ≤ 2 * ‖u y - a₁.eval y‖ ^ 2 + 2 * ‖u y - a₂.eval y‖ ^ 2 := fun y => by
    rw [ha_eval y]
    have htri : ‖a₁.eval y - a₂.eval y‖ ≤ ‖u y - a₁.eval y‖ + ‖u y - a₂.eval y‖ := by
      have : a₁.eval y - a₂.eval y = -(u y - a₁.eval y) + (u y - a₂.eval y) := by abel
      rw [this]; calc ‖-(u y - a₁.eval y) + (u y - a₂.eval y)‖
          ≤ ‖-(u y - a₁.eval y)‖ + ‖u y - a₂.eval y‖ := norm_add_le _ _
        _ = _ := by rw [norm_neg]
    have hsq : ‖a₁.eval y - a₂.eval y‖ ^ 2 ≤ (‖u y - a₁.eval y‖ + ‖u y - a₂.eval y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u y - a₁.eval y‖ - ‖u y - a₂.eval y‖)]
  have hU_int_le : (∫ y in U, ‖a.eval y‖ ^ 2) ≤
      4 * C_KP * r₁ ^ (N + 1) * omegaU u K Ω x₁ r₁ := by
    have h1 : (∫ y in U, ‖a.eval y‖ ^ 2) ≤
        2 * (∫ y in U, ‖u y - a₁.eval y‖ ^ 2) + 2 * (∫ y in U, ‖u y - a₂.eval y‖ ^ 2) := by
      have hI1U := hI1.mono_set hBov_D1
      have hI2U := hI2.mono_set hBov_D2
      have hmono : (∫ y in U, ‖a.eval y‖ ^ 2) ≤
          ∫ y in U, (2 * ‖u y - a₁.eval y‖ ^ 2 + 2 * ‖u y - a₂.eval y‖ ^ 2) :=
        setIntegral_mono_on ha_int ((hI1U.const_mul 2).add (hI2U.const_mul 2))
          measurableSet_ball fun y _ => hpt y
      have hadd : (∫ y in U, (2 * ‖u y - a₁.eval y‖ ^ 2 + 2 * ‖u y - a₂.eval y‖ ^ 2)) =
          (∫ y in U, 2 * ‖u y - a₁.eval y‖ ^ 2) + (∫ y in U, 2 * ‖u y - a₂.eval y‖ ^ 2) :=
        integral_add (hI1U.const_mul 2) (hI2U.const_mul 2)
      rw [hadd, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hf_nn : ∀ y, 0 ≤ frobNormSq (symGrad u (Ω \ K) y) := fun y => by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hD1_int : (∫ y in U, ‖u y - a₁.eval y‖ ^ 2) ≤
        C_KP * r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y) :=
      le_trans (setIntegral_mono_set hI1 (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hBov_D1))
        (le_trans hKP1 (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint_e (ae_of_all _ hf_nn) (Eventually.of_forall hD1_sub)) (by positivity)))
    have hD2_int : (∫ y in U, ‖u y - a₂.eval y‖ ^ 2) ≤
        C_KP * r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y) := by
      have hr2_sq : r₂ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (le_of_lt hr₂) hr₂_le 2
      have he_nn : 0 ≤ ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y) :=
        setIntegral_nonneg_of_ae (ae_of_all _ hf_nn)
      have hstep := le_trans (setIntegral_mono_set hI2 (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hBov_D2))
        (le_trans hKP2 (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint_e (ae_of_all _ hf_nn) (Eventually.of_forall hD2_sub)) (by positivity)))
      exact le_trans hstep (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2_sq (le_of_lt hC_KP)) he_nn)
    have hω_eq : r₁ ^ 2 * (∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y)) =
        r₁ ^ (N + 1) * omegaU u K Ω x₁ r₁ := by
      unfold omegaU
      have h1' : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [h1', zpow_neg, zpow_natCast]
      have hpow : r₁ ^ (N + 1) * (r₁ ^ (N - 1))⁻¹ = r₁ ^ 2 := by
        have hN2 : (N + 1 : ℕ) = (N - 1) + 2 := by omega
        rw [hN2, pow_add, mul_comm (r₁ ^ (N - 1)), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hr₁)), mul_one]
      calc r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y)
          = (r₁ ^ (N + 1) * (r₁ ^ (N - 1))⁻¹) * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y) := by rw [hpow]
        _ = r₁ ^ (N + 1) * ((r₁ ^ (N - 1))⁻¹ * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y)) := by ring
    have hcomb : 2 * (C_KP * r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y)) +
        2 * (C_KP * r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y)) =
        4 * C_KP * r₁ ^ (N + 1) * omegaU u K Ω x₁ r₁ := by
      calc 2 * (C_KP * r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y)) +
          2 * (C_KP * r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y))
          = 4 * C_KP * (r₁ ^ 2 * ∫ y in Metric.ball x₁ r₁ \ K, frobNormSq (symGrad u (Ω \ K) y)) := by ring
        _ = 4 * C_KP * (r₁ ^ (N + 1) * omegaU u K Ω x₁ r₁) := by rw [hω_eq]
        _ = 4 * C_KP * r₁ ^ (N + 1) * omegaU u K Ω x₁ r₁ := by ring
    linarith
  intro y hy
  rw [← ha_eval y]
  have h1 := haff_res y hy
  have hr2_rpow : r₂ ^ (-(N : ℝ) / 2) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * r₁ ^ (-(N : ℝ) / 2) := by
    have hneg : -(N : ℝ) / 2 = -((N : ℝ) / 2) := by ring
    rw [hneg, Real.rpow_neg (le_of_lt hr₂), Real.rpow_neg (le_of_lt hr₁)]
    have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ r₁ / 2) hr₂_ge (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow
    rw [Real.div_rpow (le_of_lt hr₁) (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv] at hinv
    exact hinv
  have hsqrt_le : Real.sqrt (∫ z in U, ‖a.eval z‖ ^ 2) ≤
      2 * Real.sqrt C_KP * r₁ ^ (((N : ℝ) + 1) / 2) * Real.sqrt (omegaU u K Ω x₁ r₁) := by
    have hω_nn := omegaU_nonneg (u := u) (K := K) (Ω := Ω) (x₀ := x₁) hr₁
    have hr1_pow : Real.sqrt (r₁ ^ (N + 1)) = r₁ ^ (((N : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr₁)]
      push_cast; ring_nf
    calc Real.sqrt (∫ z in U, ‖a.eval z‖ ^ 2)
        ≤ Real.sqrt (4 * C_KP * r₁ ^ (N + 1) * omegaU u K Ω x₁ r₁) := Real.sqrt_le_sqrt hU_int_le
      _ = Real.sqrt 4 * Real.sqrt C_KP * Real.sqrt (r₁ ^ (N + 1)) * Real.sqrt (omegaU u K Ω x₁ r₁) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 2 * Real.sqrt C_KP * r₁ ^ (((N : ℝ) + 1) / 2) * Real.sqrt (omegaU u K Ω x₁ r₁) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), hr1_pow]
  have hpow_comb : r₁ ^ (-(N : ℝ) / 2) * r₁ ^ (((N : ℝ) + 1) / 2) = Real.sqrt r₁ := by
    rw [← Real.rpow_add hr₁, show -(N : ℝ) / 2 + ((N : ℝ) + 1) / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
  calc ‖a.eval y‖ ≤ c_aff * r₂ ^ (-(N : ℝ) / 2) * Real.sqrt (∫ z in U, ‖a.eval z‖ ^ 2) := h1
    _ ≤ c_aff * ((2 : ℝ) ^ ((N : ℝ) / 2) * r₁ ^ (-(N : ℝ) / 2)) *
          (2 * Real.sqrt C_KP * r₁ ^ (((N : ℝ) + 1) / 2) * Real.sqrt (omegaU u K Ω x₁ r₁)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hr2_rpow (le_of_lt hc_aff)) hsqrt_le
          (Real.sqrt_nonneg _) (by positivity)
    _ = (2 * c_aff * (2 : ℝ) ^ ((N : ℝ) / 2) * Real.sqrt C_KP) *
          (r₁ ^ (-(N : ℝ) / 2) * r₁ ^ (((N : ℝ) + 1) / 2)) * Real.sqrt (omegaU u K Ω x₁ r₁) := by ring
    _ = (2 * c_aff * (2 : ℝ) ^ ((N : ℝ) / 2) * Real.sqrt C_KP) *
          Real.sqrt r₁ * Real.sqrt (omegaU u K Ω x₁ r₁) := by rw [hpow_comb]

/-- Helper: single-step interpolation `√(r_k) * √(ω_k) ≤ √r₀ * Cbar^{(1-θ)/2} * ω₀^{1/(4(N-1))} * 2^{-k/4}`
when `r_k = 2^{-k} r₀`, `ω_k ≤ 2^{k(N-1)} ω₀`, and `ω_k ≤ Cbar`. -/
private lemma dyadic_omega_interp {N : ℕ} (hN : 2 ≤ N) {r₀ ω₀ ωk Cbar : ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (hω₀ : 0 ≤ ω₀) (hωk : 0 ≤ ωk) (hCbar : 1 ≤ Cbar)
    (hscale : ωk ≤ ((2 : ℝ) ^ k) ^ (N - 1) * ω₀) (hahlf : ωk ≤ Cbar) :
    Real.sqrt (r₀ / (2 : ℝ) ^ k) * Real.sqrt ωk ≤
      Real.sqrt Cbar * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k * Real.sqrt r₀ *
        ω₀ ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by
  let θ : ℝ := 1 / (2 * ((N : ℝ) - 1))
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one (by positivity)]
    linarith
  have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le1
  have hωk_interp : ωk ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * ω₀ ^ θ * Cbar := by
    have h1 : ωk ^ θ ≤ (((2 : ℝ) ^ k) ^ (N - 1) * ω₀) ^ θ :=
      Real.rpow_le_rpow hωk hscale (le_of_lt hθ_pos)
    have h2 : ωk ^ (1 - θ) ≤ Cbar ^ (1 - θ) := Real.rpow_le_rpow hωk hahlf h1θ_nn
    have hprod : ωk = ωk ^ θ * ωk ^ (1 - θ) := by
      by_cases h0 : ωk = 0
      · subst h0; rw [Real.zero_rpow (ne_of_gt hθ_pos), zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne hωk (Ne.symm h0)), add_sub_cancel, Real.rpow_one]
    have hCbar_le : Cbar ^ (1 - θ) ≤ Cbar := by
      calc Cbar ^ (1 - θ) ≤ Cbar ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCbar (by linarith)
        _ = Cbar := Real.rpow_one Cbar
    have h2pow : (((2 : ℝ) ^ k) ^ (N - 1)) ^ θ = (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; dsimp only [θ]
      push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
      field_simp [ne_of_gt hN1_pos]
    calc ωk = ωk ^ θ * ωk ^ (1 - θ) := hprod
      _ ≤ (((2 : ℝ) ^ k) ^ (N - 1) * ω₀) ^ θ * Cbar :=
          mul_le_mul h1 (le_trans h2 hCbar_le) (Real.rpow_nonneg hωk _) (Real.rpow_nonneg (by positivity) _)
      _ = (((2 : ℝ) ^ k) ^ (N - 1)) ^ θ * ω₀ ^ θ * Cbar := by
          rw [Real.mul_rpow (by positivity) hω₀]
      _ = (2 : ℝ) ^ ((k : ℝ) / 2) * ω₀ ^ θ * Cbar := by rw [h2pow]
  have hsqrt_ωk : Real.sqrt ωk ≤ (2 : ℝ) ^ ((k : ℝ) / 4) * ω₀ ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) * Real.sqrt Cbar := by
    have h1 := Real.sqrt_le_sqrt hωk_interp
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
    have hs1 : Real.sqrt ((2 : ℝ) ^ ((k : ℝ) / 2)) = (2 : ℝ) ^ ((k : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hs2 : Real.sqrt (ω₀ ^ θ) = ω₀ ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hω₀]; congr 1; dsimp only [θ]
      field_simp [ne_of_gt hN1_pos]; norm_num
    rwa [hs1, hs2] at h1
  have hsqrt_rk : Real.sqrt (r₀ / (2 : ℝ) ^ k) = (2 : ℝ) ^ (-(k : ℝ) / 2) * Real.sqrt r₀ := by
    rw [Real.sqrt_div (le_of_lt hr₀), Real.sqrt_eq_rpow ((2 : ℝ) ^ k), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_inv_mul, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  have h2comb : (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 4) = ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  calc Real.sqrt (r₀ / (2 : ℝ) ^ k) * Real.sqrt ωk
      ≤ ((2 : ℝ) ^ (-(k : ℝ) / 2) * Real.sqrt r₀) *
          ((2 : ℝ) ^ ((k : ℝ) / 4) * ω₀ ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) * Real.sqrt Cbar) := by
        rw [hsqrt_rk]; exact mul_le_mul_of_nonneg_left hsqrt_ωk (by positivity)
    _ = Real.sqrt Cbar * ((2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 4)) * Real.sqrt r₀ *
          ω₀ ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by ring
    _ = Real.sqrt Cbar * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k * Real.sqrt r₀ *
          ω₀ ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by rw [h2comb]

set_option maxHeartbeats 800000 in
/-- **Lemma 6.5 (`lem:jump-stab`)**: Rigid-motion stability across scales (`(6.3)`) and shifted
centers (`(6.4)`) in `ℝ^N` with exponent `1 / (4 * (N - 1))`. -/
theorem lemma_6_5_jump_stab {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ (C C'_star : ℝ), 1 ≤ C ∧ 1 ≤ C'_star ∧
      -- (1) Scale stability across [γ r₀, r₀]
      (∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ γ r : ℝ),
        0 < r₀ → 0 < γ → γ ≤ 1 → γ * r₀ ≤ r → r ≤ r₀ →
        x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω → h.val r₀ ≤ ext.eps_Ahlf →
        (∀ t : ℝ, γ * r₀ ≤ t → t ≤ r₀ → betaK M.K x₀ t ≤ 1 / 8) →
        ∀ ν₀ νr : Euc N, IsOptimalNormal M.K x₀ r₀ ν₀ → IsOptimalNormal M.K x₀ r νr →
        ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
          let t₀ := betaK M.K x₀ r₀ * r₀
          let tr := betaK M.K x₀ r * r
          let aPos₀ := meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ t₀ ν₀)
          let aNeg₀ := meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ t₀ ν₀)
          let aPosr := meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r tr (sgn • νr))
          let aNegr := meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r tr (sgn • νr))
          ∀ y ∈ Metric.ball x₀ r,
            ‖aPos₀.eval y - aPosr.eval y‖ ≤
              C * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ∧
            ‖aNeg₀.eval y - aNegr.eval y‖ ≤
              C * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) ∧
      -- (2) Shift stability to x ∈ K ∩ B(x₀, r₀/4) at radius r₀/2
      (∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ x : Euc N) (r₀ : ℝ),
        0 < r₀ → x₀ ∈ M.K → x ∈ M.K ∩ Metric.ball x₀ (r₀ / 4) →
        Metric.ball x₀ r₀ ⊆ Ω → h.val r₀ ≤ ext.eps_Ahlf →
        betaK M.K x₀ r₀ ≤ 1 / 64 →
        ∀ ν₀ νx : Euc N, IsOptimalNormal M.K x₀ r₀ ν₀ → IsOptimalNormal M.K x (r₀ / 2) νx →
        0 ≤ inner ℝ νx ν₀ →
        let t₀ := betaK M.K x₀ r₀ * r₀
        let tx := betaK M.K x (r₀ / 2) * (r₀ / 2)
        let aPos₀ := meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ t₀ ν₀)
        let aNeg₀ := meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ t₀ ν₀)
        let aPosx := meanRigidMotion M.u (Ω \ M.K) (polarCapPos x (r₀ / 2) tx νx)
        let aNegx := meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x (r₀ / 2) tx νx)
        ∀ y ∈ Metric.ball x (r₀ / 2),
          ‖aPos₀.eval y - aPosx.eval y‖ ≤
            C'_star * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ∧
          ‖aNeg₀.eval y - aNegx.eval y‖ ≤
            C'_star * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) := by
  obtain ⟨C_KP, hC_KP, hKP⟩ := ext.korn_poincare_cap
  obtain ⟨c_aff, hc_aff, haff⟩ := lemma_5_2_affine_norm_equiv hN (ϑ := 1 / (8 : ℝ) ^ N) (by positivity)
  let C_step := 2 * c_aff * (2 : ℝ) ^ ((N : ℝ) / 2) * Real.sqrt C_KP
  have hC_step_pos : 0 < C_step := by dsimp only [C_step]; positivity
  let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let C_geom := (1 - q)⁻¹
  have hC_geom_pos : 0 < C_geom := inv_pos.mpr (sub_pos.mpr hq_lt1)
  have hCbar_pos : 0 < ext.Cbar_Ahlf := by linarith [ext.hCbar_Ahlf]
  let C : ℝ := max 1 (2 * C_step * Real.sqrt ext.Cbar_Ahlf * C_geom)
  let C'_star : ℝ := max 1 (C_step * Real.sqrt ext.Cbar_Ahlf)
  refine ⟨C, C'_star, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · -- Part (1): Scale stability across [γ r₀, r₀]
    intro Ω h M x₀ r₀ γ r hr₀ hγ hγ1 hr_ge hr_le hx₀ hB hh hβ_all ν₀ νr hν₀ hνr
    -- Helper: one concentric step from r1 to r2 with r1/2 ≤ r2 ≤ r1 and 0 ≤ ⟪ν1, ν2⟫
    have hcon_step : ∀ (r1 r2 : ℝ) (ν1 ν2 : Euc N),
        γ * r₀ ≤ r2 → r2 ≤ r1 → r1 ≤ r₀ → r1 / 2 ≤ r2 →
        IsOptimalNormal M.K x₀ r1 ν1 → IsOptimalNormal M.K x₀ r2 ν2 →
        0 ≤ inner ℝ ν1 ν2 →
        let aP1 := meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r1 (betaK M.K x₀ r1 * r1) ν1)
        let aN1 := meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r1 (betaK M.K x₀ r1 * r1) ν1)
        let aP2 := meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r2 (betaK M.K x₀ r2 * r2) ν2)
        let aN2 := meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r2 (betaK M.K x₀ r2 * r2) ν2)
        ∀ y ∈ Metric.ball x₀ r2,
          ‖aP1.eval y - aP2.eval y‖ ≤ C_step * Real.sqrt r1 * Real.sqrt (omegaU M.u M.K Ω x₀ r1) ∧
          ‖aN1.eval y - aN2.eval y‖ ≤ C_step * Real.sqrt r1 * Real.sqrt (omegaU M.u M.K Ω x₀ r1) := by
      intro r1 r2 ν1 ν2 hr2_ge hr2_le hr1_le hr2_half hν1 hν2 hdot
      have hr2_pos : 0 < r2 := lt_of_lt_of_le (mul_pos hγ hr₀) hr2_ge
      have hr1_pos : 0 < r1 := lt_of_lt_of_le hr2_pos hr2_le
      have hB1 : Metric.ball x₀ r1 ⊆ Ω := (Metric.ball_subset_ball hr1_le).trans hB
      have hB2 : Metric.ball x₀ r2 ⊆ Ω := (Metric.ball_subset_ball (le_trans hr2_le hr1_le)).trans hB
      have hν1_norm : ‖ν1‖ = 1 := by simpa [Metric.mem_sphere] using hν1.1
      have hν2_norm : ‖ν2‖ = 1 := by simpa [Metric.mem_sphere] using hν2.1
      have hβ1_nn := betaK_nonneg hN hr1_pos hx₀
      have hβ2_nn := betaK_nonneg hN hr2_pos hx₀
      have hβ1_18 := hβ_all r1 (le_trans hr2_ge hr2_le) hr1_le
      have hβ2_18 := hβ_all r2 hr2_ge (le_trans hr2_le hr1_le)
      have hslab1 : ∀ z ∈ M.K ∩ Metric.ball x₀ r1, |inner ℝ (z - x₀) ν1| ≤ betaK M.K x₀ r1 * r1 := by
        intro z hz; have heq := hν1.2; unfold betaKDir at heq
        have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x₀) ν1|) '' (M.K ∩ Metric.ball x₀ r1)) := by
          refine ⟨r1, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
          calc |inner ℝ (q - x₀) ν1| ≤ ‖q - x₀‖ * ‖ν1‖ := abs_real_inner_le_norm _ _
            _ ≤ r1 := by rw [hν1_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq)
        have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x₀) ν1|) '' (M.K ∩ Metric.ball x₀ r1)) = betaK M.K x₀ r1 * r1 := by
          rw [← heq]; field_simp [ne_of_gt hr1_pos]
        linarith [le_csSup hbdd ⟨z, hz, rfl⟩]
      have hslab2 : ∀ z ∈ M.K ∩ Metric.ball x₀ r2, |inner ℝ (z - x₀) ν2| ≤ betaK M.K x₀ r2 * r2 := by
        intro z hz; have heq := hν2.2; unfold betaKDir at heq
        have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x₀) ν2|) '' (M.K ∩ Metric.ball x₀ r2)) := by
          refine ⟨r2, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
          calc |inner ℝ (q - x₀) ν2| ≤ ‖q - x₀‖ * ‖ν2‖ := abs_real_inner_le_norm _ _
            _ ≤ r2 := by rw [hν2_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq)
        have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x₀) ν2|) '' (M.K ∩ Metric.ball x₀ r2)) = betaK M.K x₀ r2 * r2 := by
          rw [← heq]; field_simp [ne_of_gt hr2_pos]
        linarith [le_csSup hbdd ⟨z, hz, rfl⟩]
      have hint1 := jump_ahlfors_integrable_ball hN ext M hr1_pos hB1 (le_trans (h.mono r1 r₀ hr1_pos hr1_le) hh)
      have hint2 := jump_ahlfors_integrable_ball hN ext M hr2_pos hB2 (le_trans (h.mono r2 r₀ hr2_pos (le_trans hr2_le hr1_le)) hh)
      have hKP1 := hKP M.u M.K x₀ ν1 r1 (betaK M.K x₀ r1) hr1_pos hβ1_nn (by linarith) hB1 hν1.1 M.hu_w12 hslab1 hint1
      have hKP2 := hKP M.u M.K x₀ ν2 r2 (betaK M.K x₀ r2) hr2_pos hβ2_nn (by linarith) hB2 hν2.1 M.hu_w12 hslab2 hint2
      -- Overlap direction w := (ν1 + ν2) / ‖ν1 + ν2‖ gives ⟪w, ν1⟫ = ⟪w, ν2⟫ ≥ 1/√2 > 5/8
      have hsum_sq : (2 : ℝ) ≤ ‖ν1 + ν2‖ ^ 2 := by rw [norm_add_sq_real, hν1_norm, hν2_norm]; linarith
      have hsum_pos : 0 < ‖ν1 + ν2‖ := by nlinarith [norm_nonneg (ν1 + ν2)]
      let w : Euc N := ‖ν1 + ν2‖⁻¹ • (ν1 + ν2)
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum_pos), inv_mul_cancel₀ (ne_of_gt hsum_pos)]
      have hw_dot_gt : (5 / 8 : ℝ) < inner ℝ w ν1 ∧ (5 / 8 : ℝ) < inner ℝ w ν2 := by
        have hrt : (5 / 4 : ℝ) < ‖ν1 + ν2‖ := by nlinarith [norm_nonneg (ν1 + ν2)]
        have h2eq : ‖ν1 + ν2‖ ^ 2 = 2 * (1 + inner ℝ ν1 ν2) := by rw [norm_add_sq_real, hν1_norm, hν2_norm]; ring
        have hd1 : inner ℝ w ν1 = ‖ν1 + ν2‖ / 2 := by
          dsimp only [w]; rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hν1_norm,
            real_inner_comm ν1 ν2]
          have : (1 : ℝ) ^ 2 + inner ℝ ν1 ν2 = ‖ν1 + ν2‖ ^ 2 / 2 := by linarith
          rw [this]; field_simp [ne_of_gt hsum_pos]
        have hd2 : inner ℝ w ν2 = ‖ν1 + ν2‖ / 2 := by
          dsimp only [w]; rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hν2_norm]
          have : inner ℝ ν1 ν2 + (1 : ℝ) ^ 2 = ‖ν1 + ν2‖ ^ 2 / 2 := by linarith
          rw [this]; field_simp [ne_of_gt hsum_pos]
        exact ⟨by linarith, by linarith⟩
      have hDp1_sub : polarCapPos x₀ r1 (betaK M.K x₀ r1 * r1) ν1 ⊆ Metric.ball x₀ r1 \ M.K := fun z ⟨hzB, hzgt⟩ =>
        ⟨hzB, fun hzK => by linarith [(abs_le.mp (hslab1 z ⟨hzK, hzB⟩)).2]⟩
      have hDp2_sub : polarCapPos x₀ r2 (betaK M.K x₀ r2 * r2) ν2 ⊆ Metric.ball x₀ r1 \ M.K := fun z ⟨hzB, hzgt⟩ =>
        ⟨Metric.ball_subset_ball hr2_le hzB, fun hzK => by linarith [(abs_le.mp (hslab2 z ⟨hzK, hzB⟩)).2]⟩
      have hDm1_sub : polarCapNeg x₀ r1 (betaK M.K x₀ r1 * r1) ν1 ⊆ Metric.ball x₀ r1 \ M.K := fun z ⟨hzB, hzlt⟩ =>
        ⟨hzB, fun hzK => by linarith [(abs_le.mp (hslab1 z ⟨hzK, hzB⟩)).1]⟩
      have hDm2_sub : polarCapNeg x₀ r2 (betaK M.K x₀ r2 * r2) ν2 ⊆ Metric.ball x₀ r1 \ M.K := fun z ⟨hzB, hzlt⟩ =>
        ⟨Metric.ball_subset_ball hr2_le hzB, fun hzK => by linarith [(abs_le.mp (hslab2 z ⟨hzK, hzB⟩)).1]⟩
      have hβ1r1_le : betaK M.K x₀ r1 * r1 ≤ r1 / 8 := by nlinarith
      have hβ2r2_le : betaK M.K x₀ r2 * r2 ≤ r2 / 8 := by nlinarith
      have hBpos_in : ∀ z ∈ Metric.ball (x₀ + (3 * r2 / 4) • w) (r2 / 8),
          z ∈ Metric.ball x₀ r2 ∧
          z ∈ polarCapPos x₀ r1 (betaK M.K x₀ r1 * r1) ν1 ∧
          z ∈ polarCapPos x₀ r2 (betaK M.K x₀ r2 * r2) ν2 := by
        intro z hz
        have hz_lt : ‖z - (x₀ + (3 * r2 / 4) • w)‖ < r2 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hz_r2 : z ∈ Metric.ball x₀ r2 := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hre : z - x₀ = (z - (x₀ + (3 * r2 / 4) • w)) + (3 * r2 / 4) • w := by abel
          calc ‖z - x₀‖ ≤ ‖z - (x₀ + (3 * r2 / 4) • w)‖ + ‖(3 * r2 / 4) • w‖ := by rw [hre]; exact norm_add_le _ _
            _ < r2 / 8 + 3 * r2 / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith
            _ < r2 := by linarith
        have hdot_u : ∀ u : Euc N, ‖u‖ = 1 → (5 / 8 : ℝ) < inner ℝ w u → 11 * r2 / 32 < inner ℝ (z - x₀) u := by
          intro u hu hw_u
          have hre : z - x₀ = (z - (x₀ + (3 * r2 / 4) • w)) + (3 * r2 / 4) • w := by abel
          rw [hre, inner_add_left, real_inner_smul_left]
          have hcs : |inner ℝ (z - (x₀ + (3 * r2 / 4) • w)) u| < r2 / 8 := by
            calc |inner ℝ (z - (x₀ + (3 * r2 / 4) • w)) u| ≤ ‖z - (x₀ + (3 * r2 / 4) • w)‖ * ‖u‖ := abs_real_inner_le_norm _ _
              _ < r2 / 8 := by rw [hu, mul_one]; exact hz_lt
          nlinarith [(abs_lt.mp hcs).1]
        exact ⟨hz_r2, ⟨Metric.ball_subset_ball hr2_le hz_r2, by linarith [hdot_u ν1 hν1_norm hw_dot_gt.1]⟩,
          ⟨hz_r2, by linarith [hdot_u ν2 hν2_norm hw_dot_gt.2]⟩⟩
      have hBneg_in : ∀ z ∈ Metric.ball (x₀ - (3 * r2 / 4) • w) (r2 / 8),
          z ∈ Metric.ball x₀ r2 ∧
          z ∈ polarCapNeg x₀ r1 (betaK M.K x₀ r1 * r1) ν1 ∧
          z ∈ polarCapNeg x₀ r2 (betaK M.K x₀ r2 * r2) ν2 := by
        intro z hz
        have hz_lt : ‖z - (x₀ - (3 * r2 / 4) • w)‖ < r2 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hz_r2 : z ∈ Metric.ball x₀ r2 := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hre : z - x₀ = (z - (x₀ - (3 * r2 / 4) • w)) - (3 * r2 / 4) • w := by abel
          calc ‖z - x₀‖ ≤ ‖z - (x₀ - (3 * r2 / 4) • w)‖ + ‖(3 * r2 / 4) • w‖ := by rw [hre]; exact norm_sub_le _ _
            _ < r2 / 8 + 3 * r2 / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith
            _ < r2 := by linarith
        have hdot_u : ∀ u : Euc N, ‖u‖ = 1 → (5 / 8 : ℝ) < inner ℝ w u → inner ℝ (z - x₀) u < -(11 * r2 / 32) := by
          intro u hu hw_u
          have hre : z - x₀ = (z - (x₀ - (3 * r2 / 4) • w)) - (3 * r2 / 4) • w := by abel
          rw [hre, inner_sub_left, real_inner_smul_left]
          have hcs : |inner ℝ (z - (x₀ - (3 * r2 / 4) • w)) u| < r2 / 8 := by
            calc |inner ℝ (z - (x₀ - (3 * r2 / 4) • w)) u| ≤ ‖z - (x₀ - (3 * r2 / 4) • w)‖ * ‖u‖ := abs_real_inner_le_norm _ _
              _ < r2 / 8 := by rw [hu, mul_one]; exact hz_lt
          nlinarith [(abs_lt.mp hcs).2]
        exact ⟨hz_r2, ⟨Metric.ball_subset_ball hr2_le hz_r2, by linarith [hdot_u ν1 hν1_norm hw_dot_gt.1]⟩,
          ⟨hz_r2, by linarith [hdot_u ν2 hν2_norm hw_dot_gt.2]⟩⟩
      dsimp only
      intro y hy
      exact ⟨rigid_motion_overlap_bound hN hc_aff hC_KP haff M.u M.K hr1_pos hr2_pos hr2_half hr2_le
          (fun z hz => (hBpos_in z hz).1) (fun z hz => (hBpos_in z hz).2.1) (fun z hz => (hBpos_in z hz).2.2)
          hDp1_sub hDp2_sub hint1 hKP1.1 hKP2.1 hKP1.2.2.1 hKP2.2.2.1 y hy,
        rigid_motion_overlap_bound hN hc_aff hC_KP haff M.u M.K hr1_pos hr2_pos hr2_half hr2_le
          (fun z hz => (hBneg_in z hz).1) (fun z hz => (hBneg_in z hz).2.1) (fun z hz => (hBneg_in z hz).2.2)
          hDm1_sub hDm2_sub hint1 hKP1.2.1 hKP2.2.1 hKP1.2.2.2 hKP2.2.2.2 y hy⟩
    -- Build dyadic chain r_k = r₀ / 2^k with oriented optimal normals ν_k (0 ≤ ⟪ν_k, ν_{k+1}⟫)
    have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hγ hr₀) hr_ge
    have hex_m : ∃ m : ℕ, r₀ / (2 : ℝ) ^ (m + 1) < r := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hr_pos hr₀) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨m, ?_⟩
      have h1 : (1 / 2 : ℝ) ^ (m + 1) < (1 / 2 : ℝ) ^ m := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
      have h2 : (1 / 2 : ℝ) ^ (m + 1) < r / r₀ := lt_trans h1 hm
      rw [one_div_pow] at h2
      rw [div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1))]
      have h3 := mul_lt_mul_of_pos_right h2 (pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1))
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))] at h3
      have h4 := mul_lt_mul_of_pos_left h3 hr₀
      have h5 : r₀ * (r / r₀ * (2 : ℝ) ^ (m + 1)) = r * (2 : ℝ) ^ (m + 1) := by field_simp [ne_of_gt hr₀]
      linarith
    let m := Nat.find hex_m
    have hm_lt : r₀ / (2 : ℝ) ^ (m + 1) < r := Nat.find_spec hex_m
    have hm_ge : ∀ k ≤ m, r ≤ r₀ / (2 : ℝ) ^ k := by
      intro k hk
      by_cases hkz : k = 0
      · subst hkz; simpa using hr_le
      · have hnot := Nat.find_min hex_m (show k - 1 < m by omega)
        push Not at hnot
        have : k - 1 + 1 = k := by omega
        rwa [this] at hnot
    -- Recursively choose oriented optimal normal ν_seq k at radius r_k := r₀ / 2^k (for k ≤ m)
    let raw_ν : ℕ → Euc N := fun k =>
      Classical.choose (exists_optimal_normal_betaK hN M.K x₀ (r₀ / (2 : ℝ) ^ k) (by positivity) hx₀)
    have hraw_opt : ∀ k, IsOptimalNormal M.K x₀ (r₀ / (2 : ℝ) ^ k) (raw_ν k) := fun k =>
      Classical.choose_spec (exists_optimal_normal_betaK hN M.K x₀ (r₀ / (2 : ℝ) ^ k) (by positivity) hx₀)
    let νseq : ℕ → Euc N := Nat.rec ν₀ fun k prev =>
      if 0 ≤ inner ℝ prev (raw_ν (k + 1)) then raw_ν (k + 1) else -(raw_ν (k + 1))
    have hνseq_opt : ∀ k, IsOptimalNormal M.K x₀ (r₀ / (2 : ℝ) ^ k) (νseq k) := by
      intro k; induction k with
      | zero => simpa [νseq] using hν₀
      | succ k _ =>
        change IsOptimalNormal M.K x₀ (r₀ / (2 : ℝ) ^ (k + 1))
          (if 0 ≤ inner ℝ (νseq k) (raw_ν (k + 1)) then raw_ν (k + 1) else -(raw_ν (k + 1)))
        split_ifs
        · exact hraw_opt (k + 1)
        · refine ⟨by simpa [Metric.mem_sphere] using (hraw_opt (k + 1)).1, ?_⟩
          have : betaKDir M.K x₀ (r₀ / (2 : ℝ) ^ (k + 1)) (-(raw_ν (k + 1))) =
              betaKDir M.K x₀ (r₀ / (2 : ℝ) ^ (k + 1)) (raw_ν (k + 1)) := by
            unfold betaKDir; congr 1; congr 1; ext y; simp only [inner_neg_right, abs_neg]
          rw [this]; exact (hraw_opt (k + 1)).2
    have hνseq_dot : ∀ k, 0 ≤ inner ℝ (νseq k) (νseq (k + 1)) := fun k => by
      change 0 ≤ inner ℝ (νseq k) (if 0 ≤ inner ℝ (νseq k) (raw_ν (k + 1)) then raw_ν (k + 1) else -(raw_ν (k + 1)))
      split_ifs with h; exact h; rw [inner_neg_right]; linarith
    -- Orient final normal νr against νseq m
    let sgn : ℝ := if 0 ≤ inner ℝ (νseq m) νr then 1 else -1
    have hsgn_or : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs; exact Or.inl rfl; exact Or.inr rfl
    have hνr_sgn_opt : IsOptimalNormal M.K x₀ r (sgn • νr) := by
      rcases hsgn_or with h1 | h1 <;> rw [h1]
      · simpa using hνr
      · refine ⟨by simpa [Metric.mem_sphere] using hνr.1, ?_⟩
        have : betaKDir M.K x₀ r ((-1 : ℝ) • νr) = betaKDir M.K x₀ r νr := by
          unfold betaKDir; congr 1; congr 1; ext y; simp only [neg_one_smul, inner_neg_right, abs_neg]
        rw [this]; exact hνr.2
    have hdot_final : 0 ≤ inner ℝ (νseq m) (sgn • νr) := by
      dsimp only [sgn]; split_ifs with h
      · simpa using h
      · rw [neg_one_smul, inner_neg_right]; linarith
    refine ⟨sgn, hsgn_or, ?_⟩
    -- Telescope from k = 0 to m, then final step from r₀ / 2^m to r!
    have hint₀ := jump_ahlfors_integrable_ball hN ext M hr₀ hB hh
    have hω_rk : ∀ k ≤ m,
        Real.sqrt (r₀ / (2 : ℝ) ^ k) * Real.sqrt (omegaU M.u M.K Ω x₀ (r₀ / (2 : ℝ) ^ k)) ≤
          Real.sqrt ext.Cbar_Ahlf * q ^ k * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by
      intro k hk
      have hrk_pos : 0 < r₀ / (2 : ℝ) ^ k := by positivity
      have hrk_le : r₀ / (2 : ℝ) ^ k ≤ r₀ := div_le_self (le_of_lt hr₀) (one_le_pow₀ (by norm_num))
      have hsc := omegaU_scale_le hN hrk_pos hrk_le hint₀
      have hrat : r₀ / (r₀ / (2 : ℝ) ^ k) = (2 : ℝ) ^ k := by field_simp [ne_of_gt hr₀]
      rw [hrat] at hsc
      have hahlf := (ext.ahlfors_regularity M x₀ (r₀ / (2 : ℝ) ^ k) hrk_pos
        ((Metric.ball_subset_ball hrk_le).trans hB) (le_trans (h.mono _ r₀ hrk_pos hrk_le) hh)).1
      exact dyadic_omega_interp hN hr₀ (omegaU_nonneg hr₀) (omegaU_nonneg hrk_pos) ext.hCbar_Ahlf hsc hahlf
    -- Induction on k ≤ m: bound ‖a₀ - a_k‖ on B(x₀, r)
    have htelesc : ∀ k ≤ m, ∀ y ∈ Metric.ball x₀ r,
        ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
         (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (r₀ / (2 : ℝ) ^ k)
           (betaK M.K x₀ (r₀ / (2 : ℝ) ^ k) * (r₀ / (2 : ℝ) ^ k)) (νseq k))).eval y‖ ≤
          (∑ j ∈ Finset.range k, C_step * Real.sqrt ext.Cbar_Ahlf * q ^ j * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) ∧
        ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
         (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (r₀ / (2 : ℝ) ^ k)
           (betaK M.K x₀ (r₀ / (2 : ℝ) ^ k) * (r₀ / (2 : ℝ) ^ k)) (νseq k))).eval y‖ ≤
          (∑ j ∈ Finset.range k, C_step * Real.sqrt ext.Cbar_Ahlf * q ^ j * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) := by
      intro k hk y hy
      induction k with
      | zero => simp [νseq]
      | succ k ih =>
        have hk_le : k ≤ m := Nat.le_of_succ_le hk
        have ih' := ih hk_le
        have hy_k1 : y ∈ Metric.ball x₀ (r₀ / (2 : ℝ) ^ (k + 1)) := Metric.ball_subset_ball (hm_ge (k + 1) hk) hy
        have hstep := hcon_step (r₀ / (2 : ℝ) ^ k) (r₀ / (2 : ℝ) ^ (k + 1)) (νseq k) (νseq (k + 1))
          (le_trans hr_ge (hm_ge (k + 1) hk))
          (div_le_div_of_nonneg_left (le_of_lt hr₀) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
          (div_le_self (le_of_lt hr₀) (one_le_pow₀ (by norm_num)))
          (by rw [pow_succ]; linarith [show r₀ / ((2 : ℝ) ^ k * 2) = r₀ / (2 : ℝ) ^ k / 2 by ring])
          (hνseq_opt k) (hνseq_opt (k + 1)) (hνseq_dot k) y hy_k1
        have hω := hω_rk k hk_le
        have hstep_bd : C_step * Real.sqrt (r₀ / (2 : ℝ) ^ k) * Real.sqrt (omegaU M.u M.K Ω x₀ (r₀ / (2 : ℝ) ^ k)) ≤
            C_step * Real.sqrt ext.Cbar_Ahlf * q ^ k * Real.sqrt r₀ *
              (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by
          have := mul_le_mul_of_nonneg_left hω (le_of_lt hC_step_pos); linarith
        rw [Finset.sum_range_succ]
        constructor
        · calc ‖_ - _‖ ≤ ‖_ - (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (r₀ / (2 : ℝ) ^ k)
                  (betaK M.K x₀ (r₀ / (2 : ℝ) ^ k) * (r₀ / (2 : ℝ) ^ k)) (νseq k))).eval y‖ +
                ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (r₀ / (2 : ℝ) ^ k)
                  (betaK M.K x₀ (r₀ / (2 : ℝ) ^ k) * (r₀ / (2 : ℝ) ^ k)) (νseq k))).eval y - _‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ _ := by linarith [ih'.1, hstep.1, hstep_bd]
        · calc ‖_ - _‖ ≤ ‖_ - (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (r₀ / (2 : ℝ) ^ k)
                  (betaK M.K x₀ (r₀ / (2 : ℝ) ^ k) * (r₀ / (2 : ℝ) ^ k)) (νseq k))).eval y‖ +
                ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (r₀ / (2 : ℝ) ^ k)
                  (betaK M.K x₀ (r₀ / (2 : ℝ) ^ k) * (r₀ / (2 : ℝ) ^ k)) (νseq k))).eval y - _‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ _ := by linarith [ih'.2, hstep.2, hstep_bd]
    -- Final step from r₀ / 2^m to r
    dsimp only
    intro y hy
    have htel := htelesc m le_rfl y hy
    have hfin_step := hcon_step (r₀ / (2 : ℝ) ^ m) r (νseq m) (sgn • νr)
      hr_ge (hm_ge m le_rfl) (div_le_self (le_of_lt hr₀) (one_le_pow₀ (by norm_num)))
      (by have : r₀ / (2 : ℝ) ^ m / 2 = r₀ / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
          linarith)
      (hνseq_opt m) hνr_sgn_opt hdot_final y hy
    have hω_m := hω_rk m le_rfl
    have hfin_bd : C_step * Real.sqrt (r₀ / (2 : ℝ) ^ m) * Real.sqrt (omegaU M.u M.K Ω x₀ (r₀ / (2 : ℝ) ^ m)) ≤
        C_step * Real.sqrt ext.Cbar_Ahlf * q ^ m * Real.sqrt r₀ *
          (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by
      have := mul_le_mul_of_nonneg_left hω_m (le_of_lt hC_step_pos); linarith
    have hgeom_sum : (∑ j ∈ Finset.range (m + 1), q ^ j) ≤ C_geom := by
      rw [geom_sum_eq (ne_of_lt hq_lt1)]
      have hnum : 1 - q ^ (m + 1) ≤ 1 := by linarith [pow_nonneg (le_of_lt hq_pos) (m + 1)]
      have hdiv : (q ^ (m + 1) - 1) / (q - 1) = (1 - q ^ (m + 1)) / (1 - q) := by
        field_simp [sub_ne_zero.mpr (ne_of_lt hq_lt1), sub_ne_zero.mpr (ne_of_gt hq_lt1)]; ring
      rw [hdiv, div_le_iff₀ (sub_pos.mpr hq_lt1)]
      dsimp only [C_geom]; rw [inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hq_lt1))]; exact hnum
    have hsum_bd : (∑ j ∈ Finset.range m, C_step * Real.sqrt ext.Cbar_Ahlf * q ^ j * Real.sqrt r₀ *
          (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) +
        C_step * Real.sqrt ext.Cbar_Ahlf * q ^ m * Real.sqrt r₀ *
          (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤
        C * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by
      have hfac : ∀ j, C_step * Real.sqrt ext.Cbar_Ahlf * q ^ j * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) =
          (C_step * Real.sqrt ext.Cbar_Ahlf * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) * q ^ j := fun j => by ring
      rw [← Finset.sum_range_succ]
      simp_rw [hfac]
      rw [← Finset.mul_sum]
      have hC_ge : C_step * Real.sqrt ext.Cbar_Ahlf * C_geom ≤ C := by
        have h1 : 2 * C_step * Real.sqrt ext.Cbar_Ahlf * C_geom ≤ C := le_max_right _ _
        have h2 : 0 ≤ C_step * Real.sqrt ext.Cbar_Ahlf * C_geom := by positivity
        linarith
      have hω_rpow_nn : 0 ≤ (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) :=
        Real.rpow_nonneg (omegaU_nonneg hr₀) _
      calc (C_step * Real.sqrt ext.Cbar_Ahlf * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) * ∑ j ∈ Finset.range (m + 1), q ^ j
          ≤ (C_step * Real.sqrt ext.Cbar_Ahlf * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) * C_geom :=
            mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
        _ = (C_step * Real.sqrt ext.Cbar_Ahlf * C_geom) * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by ring
        _ ≤ C * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)) hω_rpow_nn
    constructor
    · calc ‖_ - _‖ ≤ ‖_ - (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (r₀ / (2 : ℝ) ^ m)
              (betaK M.K x₀ (r₀ / (2 : ℝ) ^ m) * (r₀ / (2 : ℝ) ^ m)) (νseq m))).eval y‖ +
            ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (r₀ / (2 : ℝ) ^ m)
              (betaK M.K x₀ (r₀ / (2 : ℝ) ^ m) * (r₀ / (2 : ℝ) ^ m)) (νseq m))).eval y - _‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by linarith [htel.1, hfin_step.1, hfin_bd, hsum_bd]
    · calc ‖_ - _‖ ≤ ‖_ - (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (r₀ / (2 : ℝ) ^ m)
              (betaK M.K x₀ (r₀ / (2 : ℝ) ^ m) * (r₀ / (2 : ℝ) ^ m)) (νseq m))).eval y‖ +
            ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (r₀ / (2 : ℝ) ^ m)
              (betaK M.K x₀ (r₀ / (2 : ℝ) ^ m) * (r₀ / (2 : ℝ) ^ m)) (νseq m))).eval y - _‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by linarith [htel.2, hfin_step.2, hfin_bd, hsum_bd]
  · -- Part (2): Shift stability to x ∈ M.K ∩ B(x₀, r₀/4) at radius r₀/2
    intro Ω h M x₀ x r₀ hr₀ hx₀ hx hB hh hβ0 ν₀ νx hν₀ hνx hdot
    have hν₀_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere] using hν₀.1
    have hνx_norm : ‖νx‖ = 1 := by simpa [Metric.mem_sphere] using hνx.1
    have hBx_sub : Metric.ball x (r₀ / 2) ⊆ Metric.ball x₀ r₀ := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢; have hxB : dist x x₀ < r₀ / 4 := hx.2
      linarith [dist_triangle z x x₀]
    have hslab₀ : ∀ z ∈ M.K ∩ Metric.ball x₀ r₀, |inner ℝ (z - x₀) ν₀| ≤ betaK M.K x₀ r₀ * r₀ := by
      intro z hz; have heq := hν₀.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x₀) ν₀|) '' (M.K ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
        calc |inner ℝ (q - x₀) ν₀| ≤ ‖q - x₀‖ * ‖ν₀‖ := abs_real_inner_le_norm _ _
          _ ≤ r₀ := by rw [hν₀_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq)
      have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x₀) ν₀|) '' (M.K ∩ Metric.ball x₀ r₀)) = betaK M.K x₀ r₀ * r₀ := by
        rw [← heq]; field_simp [ne_of_gt hr₀]
      linarith [le_csSup hbdd ⟨z, hz, rfl⟩]
    have hβx_le : betaK M.K x (r₀ / 2) ≤ 1 / 16 := by
      have hdir : betaKDir M.K x (r₀ / 2) ν₀ ≤ 1 / 16 := by
        unfold betaKDir; rw [inv_mul_le_iff₀ (by positivity : 0 < r₀ / 2)]
        refine csSup_le ⟨|inner ℝ (x - x) ν₀|, x, ⟨hx.1, Metric.mem_ball_self (by positivity)⟩, rfl⟩ ?_
        rintro _ ⟨z, ⟨hzK, hzB⟩, rfl⟩
        have hz0 := hslab₀ z ⟨hzK, hBx_sub hzB⟩
        have hx0 := hslab₀ x ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩
        have htri : |inner ℝ (z - x) ν₀| ≤ |inner ℝ (z - x₀) ν₀| + |inner ℝ (x - x₀) ν₀| := by
          have : inner ℝ (z - x) ν₀ = inner ℝ (z - x₀) ν₀ - inner ℝ (x - x₀) ν₀ := by rw [← inner_sub_left]; congr 1; abel
          rw [this]; exact abs_sub _ _
        have hβ0_r0 : betaK M.K x₀ r₀ * r₀ ≤ r₀ / 64 := by nlinarith
        linarith
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν₀, hν₀.1, rfl⟩) hdir
      rintro _ ⟨u, _, rfl⟩; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
      have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x) u|) '' (M.K ∩ Metric.ball x (r₀ / 2))) := by
        refine ⟨(r₀ / 2) * ‖u‖, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq)) (norm_nonneg u))
      exact le_trans (abs_nonneg (inner ℝ (x - x) u)) (le_csSup hbdd ⟨x, ⟨hx.1, Metric.mem_ball_self (by positivity)⟩, rfl⟩)
    have hslabx : ∀ z ∈ M.K ∩ Metric.ball x (r₀ / 2), |inner ℝ (z - x) νx| ≤ betaK M.K x (r₀ / 2) * (r₀ / 2) := by
      intro z hz; have heq := hνx.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x) νx|) '' (M.K ∩ Metric.ball x (r₀ / 2))) := by
        refine ⟨r₀ / 2, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
        calc |inner ℝ (q - x) νx| ≤ ‖q - x‖ * ‖νx‖ := abs_real_inner_le_norm _ _
          _ ≤ r₀ / 2 := by rw [hνx_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq)
      have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x) νx|) '' (M.K ∩ Metric.ball x (r₀ / 2))) =
          betaK M.K x (r₀ / 2) * (r₀ / 2) := by rw [← heq]; field_simp [ne_of_gt (by positivity : 0 < r₀ / 2)]
      linarith [le_csSup hbdd ⟨z, hz, rfl⟩]
    have hint0 := jump_ahlfors_integrable_ball hN ext M hr₀ hB hh
    have hintx := jump_ahlfors_integrable_ball hN ext M (by positivity : 0 < r₀ / 2) (hBx_sub.trans hB)
      (le_trans (h.mono (r₀ / 2) r₀ (by positivity) (by linarith)) hh)
    have hKP0 := hKP M.u M.K x₀ ν₀ r₀ (betaK M.K x₀ r₀) hr₀ (betaK_nonneg hN hr₀ hx₀) (by linarith) hB hν₀.1 M.hu_w12 hslab₀ hint0
    have hKPx := hKP M.u M.K x νx (r₀ / 2) (betaK M.K x (r₀ / 2)) (by positivity) (betaK_nonneg hN (by positivity) hx.1)
      (by linarith) (hBx_sub.trans hB) hνx.1 M.hu_w12 hslabx hintx
    have hsum_sq : (2 : ℝ) ≤ ‖ν₀ + νx‖ ^ 2 := by rw [norm_add_sq_real, hν₀_norm, hνx_norm, real_inner_comm νx ν₀]; linarith
    have hsum_pos : 0 < ‖ν₀ + νx‖ := by nlinarith [norm_nonneg (ν₀ + νx)]
    let w : Euc N := ‖ν₀ + νx‖⁻¹ • (ν₀ + νx)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum_pos), inv_mul_cancel₀ (ne_of_gt hsum_pos)]
    have hw_dot_gt : (5 / 8 : ℝ) < inner ℝ w ν₀ ∧ (5 / 8 : ℝ) < inner ℝ w νx := by
      have hrt : (5 / 4 : ℝ) < ‖ν₀ + νx‖ := by nlinarith [norm_nonneg (ν₀ + νx)]
      have h2eq : ‖ν₀ + νx‖ ^ 2 = 2 * (1 + inner ℝ νx ν₀) := by rw [norm_add_sq_real, hν₀_norm, hνx_norm, real_inner_comm νx ν₀]; ring
      have hd1 : inner ℝ w ν₀ = ‖ν₀ + νx‖ / 2 := by
        dsimp only [w]; rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hν₀_norm]
        have : (1 : ℝ) ^ 2 + inner ℝ νx ν₀ = ‖ν₀ + νx‖ ^ 2 / 2 := by linarith
        rw [this]; field_simp [ne_of_gt hsum_pos]
      have hd2 : inner ℝ w νx = ‖ν₀ + νx‖ / 2 := by
        dsimp only [w]; rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hνx_norm, real_inner_comm νx ν₀]
        have : inner ℝ νx ν₀ + (1 : ℝ) ^ 2 = ‖ν₀ + νx‖ ^ 2 / 2 := by linarith
        rw [this]; field_simp [ne_of_gt hsum_pos]
      exact ⟨by linarith, by linarith⟩
    have hx_slab0 : |inner ℝ (x - x₀) ν₀| ≤ r₀ / 64 := by
      have := hslab₀ x ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩; nlinarith
    have hβ0r0_le : betaK M.K x₀ r₀ * r₀ ≤ r₀ / 64 := by nlinarith
    have hβxr_le : betaK M.K x (r₀ / 2) * (r₀ / 2) ≤ r₀ / 32 := by nlinarith
    have hBpos_in : ∀ z ∈ Metric.ball (x + (3 * (r₀ / 2) / 4) • w) ((r₀ / 2) / 8),
        z ∈ Metric.ball x (r₀ / 2) ∧
        z ∈ polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀ ∧
        z ∈ polarCapPos x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx := by
      intro z hz
      have hz_lt : ‖z - (x + (3 * (r₀ / 2) / 4) • w)‖ < r₀ / 16 := by
        have : (r₀ / 2) / 8 = r₀ / 16 := by ring
        simpa [Metric.mem_ball, dist_eq_norm, this] using hz
      have hz_x : z ∈ Metric.ball x (r₀ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : z - x = (z - (x + (3 * (r₀ / 2) / 4) • w)) + (3 * (r₀ / 2) / 4) • w := by abel
        calc ‖z - x‖ ≤ ‖z - (x + (3 * (r₀ / 2) / 4) • w)‖ + ‖(3 * (r₀ / 2) / 4) • w‖ := by rw [hre]; exact norm_add_le _ _
          _ < r₀ / 16 + 3 * (r₀ / 2) / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith
          _ < r₀ / 2 := by linarith
      have hdot_u : ∀ u : Euc N, ‖u‖ = 1 → (5 / 8 : ℝ) < inner ℝ w u → 11 * r₀ / 64 < inner ℝ (z - x) u := by
        intro u hu hw_u
        have hre : z - x = (z - (x + (3 * (r₀ / 2) / 4) • w)) + (3 * (r₀ / 2) / 4) • w := by abel
        rw [hre, inner_add_left, real_inner_smul_left]
        have hcs : |inner ℝ (z - (x + (3 * (r₀ / 2) / 4) • w)) u| < r₀ / 16 := by
          calc |inner ℝ (z - (x + (3 * (r₀ / 2) / 4) • w)) u| ≤ ‖z - (x + (3 * (r₀ / 2) / 4) • w)‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ < r₀ / 16 := by rw [hu, mul_one]; exact hz_lt
        nlinarith [(abs_lt.mp hcs).1]
      have hdot0 : inner ℝ (z - x₀) ν₀ = inner ℝ (z - x) ν₀ + inner ℝ (x - x₀) ν₀ := by rw [← inner_add_left]; congr 1; abel
      exact ⟨hz_x, ⟨hBx_sub hz_x, by linarith [hdot0, hdot_u ν₀ hν₀_norm hw_dot_gt.1, (abs_le.mp hx_slab0).1]⟩,
        ⟨hz_x, by linarith [hdot_u νx hνx_norm hw_dot_gt.2]⟩⟩
    have hBneg_in : ∀ z ∈ Metric.ball (x - (3 * (r₀ / 2) / 4) • w) ((r₀ / 2) / 8),
        z ∈ Metric.ball x (r₀ / 2) ∧
        z ∈ polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀ ∧
        z ∈ polarCapNeg x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx := by
      intro z hz
      have hz_lt : ‖z - (x - (3 * (r₀ / 2) / 4) • w)‖ < r₀ / 16 := by
        have : (r₀ / 2) / 8 = r₀ / 16 := by ring
        simpa [Metric.mem_ball, dist_eq_norm, this] using hz
      have hz_x : z ∈ Metric.ball x (r₀ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : z - x = (z - (x - (3 * (r₀ / 2) / 4) • w)) - (3 * (r₀ / 2) / 4) • w := by abel
        calc ‖z - x‖ ≤ ‖z - (x - (3 * (r₀ / 2) / 4) • w)‖ + ‖(3 * (r₀ / 2) / 4) • w‖ := by rw [hre]; exact norm_sub_le _ _
          _ < r₀ / 16 + 3 * (r₀ / 2) / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith
          _ < r₀ / 2 := by linarith
      have hdot_u : ∀ u : Euc N, ‖u‖ = 1 → (5 / 8 : ℝ) < inner ℝ w u → inner ℝ (z - x) u < -(11 * r₀ / 64) := by
        intro u hu hw_u
        have hre : z - x = (z - (x - (3 * (r₀ / 2) / 4) • w)) - (3 * (r₀ / 2) / 4) • w := by abel
        rw [hre, inner_sub_left, real_inner_smul_left]
        have hcs : |inner ℝ (z - (x - (3 * (r₀ / 2) / 4) • w)) u| < r₀ / 16 := by
          calc |inner ℝ (z - (x - (3 * (r₀ / 2) / 4) • w)) u| ≤ ‖z - (x - (3 * (r₀ / 2) / 4) • w)‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ < r₀ / 16 := by rw [hu, mul_one]; exact hz_lt
        nlinarith [(abs_lt.mp hcs).2]
      have hdot0 : inner ℝ (z - x₀) ν₀ = inner ℝ (z - x) ν₀ + inner ℝ (x - x₀) ν₀ := by rw [← inner_add_left]; congr 1; abel
      exact ⟨hz_x, ⟨hBx_sub hz_x, by linarith [hdot0, hdot_u ν₀ hν₀_norm hw_dot_gt.1, (abs_le.mp hx_slab0).2]⟩,
        ⟨hz_x, by linarith [hdot_u νx hνx_norm hw_dot_gt.2]⟩⟩
    have hDp0_sub : polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀ ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzgt⟩ =>
      ⟨hzB, fun hzK => by linarith [(abs_le.mp (hslab₀ z ⟨hzK, hzB⟩)).2]⟩
    have hDpx_sub : polarCapPos x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzgt⟩ =>
      ⟨hBx_sub hzB, fun hzK => by linarith [(abs_le.mp (hslabx z ⟨hzK, hzB⟩)).2]⟩
    have hDm0_sub : polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀ ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzlt⟩ =>
      ⟨hzB, fun hzK => by linarith [(abs_le.mp (hslab₀ z ⟨hzK, hzB⟩)).1]⟩
    have hDmx_sub : polarCapNeg x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzlt⟩ =>
      ⟨hBx_sub hzB, fun hzK => by linarith [(abs_le.mp (hslabx z ⟨hzK, hzB⟩)).1]⟩
    have hω_interp := dyadic_omega_interp hN (k := 0) (ω₀ := omegaU M.u M.K Ω x₀ r₀)
      (ωk := omegaU M.u M.K Ω x₀ r₀) hr₀ (omegaU_nonneg hr₀) (omegaU_nonneg hr₀)
      ext.hCbar_Ahlf (by simp) (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).1
    simp only [pow_zero, div_one, mul_one] at hω_interp
    have hC'_ge : C_step * Real.sqrt ext.Cbar_Ahlf ≤ C'_star := le_max_right _ _
    have hbd_rhs : C_step * Real.sqrt r₀ * Real.sqrt (omegaU M.u M.K Ω x₀ r₀) ≤
        C'_star * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by
      have h1 := mul_le_mul_of_nonneg_left hω_interp (le_of_lt hC_step_pos)
      have hω_rpow_nn : 0 ≤ (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) :=
        Real.rpow_nonneg (omegaU_nonneg hr₀) _
      calc C_step * Real.sqrt r₀ * Real.sqrt (omegaU M.u M.K Ω x₀ r₀)
          = C_step * (Real.sqrt r₀ * Real.sqrt (omegaU M.u M.K Ω x₀ r₀)) := by ring
        _ ≤ C_step * (Real.sqrt ext.Cbar_Ahlf * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1)))) := h1
        _ = (C_step * Real.sqrt ext.Cbar_Ahlf) * Real.sqrt r₀ *
            (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) := by ring
        _ ≤ C'_star * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'_ge (Real.sqrt_nonneg _)) hω_rpow_nn
    dsimp only
    intro y hy
    exact ⟨le_trans (rigid_motion_overlap_bound hN hc_aff hC_KP haff M.u M.K hr₀ (by positivity) le_rfl (by linarith)
        (fun z hz => (hBpos_in z hz).1) (fun z hz => (hBpos_in z hz).2.1) (fun z hz => (hBpos_in z hz).2.2)
        hDp0_sub hDpx_sub hint0 hKP0.1 hKPx.1 hKP0.2.2.1 hKPx.2.2.1 y hy) hbd_rhs,
      le_trans (rigid_motion_overlap_bound hN hc_aff hC_KP haff M.u M.K hr₀ (by positivity) le_rfl (by linarith)
        (fun z hz => (hBneg_in z hz).1) (fun z hz => (hBneg_in z hz).2.1) (fun z hz => (hBneg_in z hz).2.2)
        hDm0_sub hDmx_sub hint0 hKP0.2.1 hKPx.2.1 hKP0.2.2.2 hKPx.2.2.2 y hy) hbd_rhs⟩

/-- Helper: flipping the sign of `ν` leaves `jumpNormWith` invariant. -/
private lemma jumpNormWith_neg {N : ℕ} (u : Euc N → Euc N) (K Ω : Set (Euc N))
    (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) :
    jumpNormWith u K Ω x₀ r₀ (-ν) = jumpNormWith u K Ω x₀ r₀ ν := by
  have hpos_neg : polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) (-ν) = polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) ν := by
    ext y; simp only [polarCapPos, polarCapNeg, mem_ofPred_eq, inner_neg_right]
  have hneg_pos : polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) (-ν) = polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν := by
    ext y; simp only [polarCapPos, polarCapNeg, mem_ofPred_eq, inner_neg_right, neg_neg]
  unfold jumpNormWith
  dsimp only
  rw [hpos_neg, hneg_pos]
  congr 1; congr 1; ext v; simp only [mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, by rw [← h, norm_sub_rev]⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, by rw [← h, norm_sub_rev]⟩⟩

/-- **Proposition 6.6 (`prop:jump-scale`)**: Jump scaling `(1)` and shifting `(2)`. -/
theorem prop_6_6_jump_scale {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ C_jump : ℝ, 1 ≤ C_jump ∧
      ∀ (lam γ : ℝ), 0 < lam → 0 < γ → γ ≤ 1 →
        let eps_gamma : ℝ := min (γ / 16) (1 / 64)
        let eps_lam : ℝ := (lam / (4 * C_jump)) ^ (4 * (N - 1))
        ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
          (x₀ : Euc N) (r₀ : ℝ),
          0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω → h.val r₀ ≤ ext.eps_Ahlf →
          lam ≤ jumpNorm M.u M.K Ω x₀ r₀ →
          betaK M.K x₀ r₀ ≤ eps_gamma →
          omegaU M.u M.K Ω x₀ r₀ ≤ eps_lam →
          -- (1) Scaling on [γ, 1]
          (∀ b : ℝ, γ ≤ b → b ≤ 1 →
            (1 / 2) * (Real.sqrt b)⁻¹ * jumpNorm M.u M.K Ω x₀ r₀ ≤
              jumpNorm M.u M.K Ω x₀ (b * r₀)) ∧
          -- (2) Shifting when lam = 1 and γ = 1/2
          (lam = 1 → γ = 1 / 2 →
            ∀ x ∈ M.K ∩ Metric.ball x₀ (r₀ / 4),
              (Real.sqrt 2)⁻¹ * jumpNorm M.u M.K Ω x₀ r₀ ≤
                jumpNorm M.u M.K Ω x (r₀ / 2)) := by
  obtain ⟨C, C'_star, hC, hC', hstab1, hstab2⟩ := lemma_6_5_jump_stab hN ext
  let C_jump := max C C'_star
  have hC_jump_ge1 : 1 ≤ C_jump := le_trans hC (le_max_left _ _)
  refine ⟨C_jump, hC_jump_ge1, ?_⟩
  intro lam γ hlam hγ hγ1 eps_gamma eps_lam Ω h M x₀ r₀ hr₀ hx₀ hB hh hj_ge hβ_le hω_le
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hω_rpow : C_jump * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤ lam / 4 := by
    have h1 := Real.rpow_le_rpow (omegaU_nonneg hr₀) hω_le (by positivity : (0 : ℝ) ≤ 1 / (4 * ((N : ℝ) - 1)))
    have hrhs : eps_lam ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) = lam / (4 * C_jump) := by
      dsimp only [eps_lam]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : ((4 * (N - 1) : ℕ) : ℝ) * (1 / (4 * ((N : ℝ) - 1))) = 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; field_simp [ne_of_gt hN1_pos]
      rw [hexp, Real.rpow_one]
    rw [hrhs] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith [hC_jump_ge1] : 0 ≤ C_jump)
    have hrhs2 : C_jump * (lam / (4 * C_jump)) = lam / 4 := by field_simp [show C_jump ≠ 0 by linarith]
    linarith
  obtain ⟨ν₀, hν₀⟩ := exists_optimal_normal_betaK hN M.K x₀ r₀ hr₀ hx₀
  have hj₀_ge : jumpNorm M.u M.K Ω x₀ r₀ ≤ jumpNormWith M.u M.K Ω x₀ r₀ ν₀ := by
    unfold jumpNorm
    refine csInf_le ⟨0, ?_⟩ ⟨ν₀, hν₀, rfl⟩
    rintro _ ⟨u, _, rfl⟩; unfold jumpNormWith
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg r₀)) ?_
    exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _
  constructor
  · -- (1) Scaling on [γ, 1]
    intro b hb hb1
    have hb_pos : 0 < b := lt_of_lt_of_le hγ hb
    have hbr_pos : 0 < b * r₀ := mul_pos hb_pos hr₀
    have hβ_all : ∀ t : ℝ, γ * r₀ ≤ t → t ≤ r₀ → betaK M.K x₀ t ≤ 1 / 8 := by
      intro t ht1 ht2
      have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hγ hr₀) ht1
      have hsc := betaK_scale_le hN ht_pos ht2 hx₀
      have hrat : r₀ / t ≤ γ⁻¹ := by
        rw [div_le_iff₀ ht_pos]; calc r₀ = γ⁻¹ * (γ * r₀) := by field_simp [ne_of_gt hγ]
          _ ≤ γ⁻¹ * t := mul_le_mul_of_nonneg_left ht1 (inv_nonneg.mpr (le_of_lt hγ))
      have hβ_gam : betaK M.K x₀ r₀ ≤ γ / 16 := le_trans hβ_le (min_le_left _ _)
      calc betaK M.K x₀ t ≤ (r₀ / t) * betaK M.K x₀ r₀ := hsc
        _ ≤ γ⁻¹ * (γ / 16) := mul_le_mul hrat hβ_gam (betaK_nonneg hN hr₀ hx₀) (inv_nonneg.mpr (le_of_lt hγ))
        _ = 1 / 16 := by field_simp [ne_of_gt hγ]
        _ ≤ 1 / 8 := by norm_num
    obtain ⟨νb_ex, hνb_ex⟩ := exists_optimal_normal_betaK hN M.K x₀ (b * r₀) hbr_pos hx₀
    unfold jumpNorm
    refine le_csInf ⟨jumpNormWith M.u M.K Ω x₀ (b * r₀) νb_ex, νb_ex, hνb_ex, rfl⟩ ?_
    rintro _ ⟨νb, hνb, rfl⟩
    dsimp only
    have hνb' : IsOptimalNormal M.K x₀ (b * r₀) νb := hνb
    obtain ⟨sgn, hsgn, hst⟩ := hstab1 M x₀ r₀ γ (b * r₀) hr₀ hγ hγ1 (by nlinarith) (by nlinarith)
      hx₀ hB hh hβ_all ν₀ νb hν₀ hνb'
    have hsign_eq : jumpNormWith M.u M.K Ω x₀ (b * r₀) (sgn • νb) = jumpNormWith M.u M.K Ω x₀ (b * r₀) νb := by
      rcases hsgn with h1 | h1 <;> rw [h1]
      · simp
      · rw [neg_one_smul]; exact jumpNormWith_neg _ _ _ _ _ _
    rw [← hsign_eq]
    unfold jumpNormWith
    dsimp only
    have hinf_ge : (1 / 2) * Real.sqrt r₀ * jumpNorm M.u M.K Ω x₀ r₀ ≤
        sInf ((fun y : Euc N => ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y -
          (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y‖) ''
          (M.K ∩ Metric.ball x₀ (b * r₀))) := by
      refine le_csInf ⟨_, x₀, ⟨hx₀, Metric.mem_ball_self hbr_pos⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
      have hy_r₀ : y ∈ M.K ∩ Metric.ball x₀ r₀ := ⟨hyK, Metric.ball_subset_ball (by nlinarith) hyB⟩
      have h0_ge : Real.sqrt r₀ * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ ≤
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
           (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y‖ := by
        unfold jumpNormWith
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hr₀)), one_mul]
        exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _⟩ ⟨y, hy_r₀, rfl⟩
      have hst_y := hst y hyB
      have hC_le : C * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤
          (lam / 4) * Real.sqrt r₀ := by
        have h1 : C ≤ C_jump := le_max_left _ _
        have hω_nn : 0 ≤ (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) :=
          Real.rpow_nonneg (omegaU_nonneg hr₀) _
        have h2 : C * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤ lam / 4 :=
          le_trans (mul_le_mul_of_nonneg_right h1 hω_nn) hω_rpow
        nlinarith [Real.sqrt_nonneg r₀]
      have htri : ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y‖ ≤
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y‖ +
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y‖ +
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y‖ := by
        set p0 := (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y
        set n0 := (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y
        set pb := (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y
        set nb := (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ (b * r₀) (betaK M.K x₀ (b * r₀) * (b * r₀)) (sgn • νb))).eval y
        have hre : p0 - n0 = (p0 - pb) + (pb - nb) - (n0 - nb) := by abel
        rw [hre]
        calc ‖(p0 - pb) + (pb - nb) - (n0 - nb)‖ ≤ ‖(p0 - pb) + (pb - nb)‖ + ‖n0 - nb‖ := norm_sub_le _ _
          _ ≤ ‖p0 - pb‖ + ‖pb - nb‖ + ‖n0 - nb‖ := add_le_add (norm_add_le _ _) le_rfl
      nlinarith [Real.sqrt_nonneg r₀]
    have hmul := mul_le_mul_of_nonneg_left hinf_ge (inv_nonneg.mpr (Real.sqrt_nonneg (b * r₀)))
    have hlhs : (Real.sqrt (b * r₀))⁻¹ * ((1 / 2) * Real.sqrt r₀ * jumpNorm M.u M.K Ω x₀ r₀) =
        (1 / 2) * (Real.sqrt b)⁻¹ * jumpNorm M.u M.K Ω x₀ r₀ := by
      rw [Real.sqrt_mul (le_of_lt hb_pos), mul_inv]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hb_pos), ne_of_gt (Real.sqrt_pos.mpr hr₀)]
    rw [hlhs] at hmul
    exact hmul
  · -- (2) Shifting when lam = 1 and γ = 1/2
    intro hlam1 hγhalf x hx
    subst hlam1; subst hγhalf
    have hβ_64 : betaK M.K x₀ r₀ ≤ 1 / 64 := le_trans hβ_le (min_le_right _ _)
    obtain ⟨νx_ex, hνx_ex⟩ := exists_optimal_normal_betaK hN M.K x (r₀ / 2) (by positivity) hx.1
    unfold jumpNorm
    refine le_csInf ⟨jumpNormWith M.u M.K Ω x (r₀ / 2) νx_ex, νx_ex, hνx_ex, rfl⟩ ?_
    rintro _ ⟨νx_raw, hνx_raw, rfl⟩
    dsimp only
    have hνx_raw' : IsOptimalNormal M.K x (r₀ / 2) νx_raw := hνx_raw
    let νx : Euc N := if 0 ≤ inner ℝ νx_raw ν₀ then νx_raw else -νx_raw
    have hνx : IsOptimalNormal M.K x (r₀ / 2) νx := by
      dsimp only [νx]; split_ifs
      · exact hνx_raw'
      · refine ⟨by simpa [Metric.mem_sphere] using hνx_raw'.1, ?_⟩
        have : betaKDir M.K x (r₀ / 2) (-νx_raw) = betaKDir M.K x (r₀ / 2) νx_raw := by
          unfold betaKDir; congr 1; congr 1; ext y; simp only [inner_neg_right, abs_neg]
        rw [this]; exact hνx_raw'.2
    have hdot : 0 ≤ inner ℝ νx ν₀ := by dsimp only [νx]; split_ifs with h; exact h; rw [inner_neg_left]; linarith
    have heq_j : jumpNormWith M.u M.K Ω x (r₀ / 2) νx = jumpNormWith M.u M.K Ω x (r₀ / 2) νx_raw := by
      dsimp only [νx]; split_ifs; rfl; exact jumpNormWith_neg _ _ _ _ _ _
    rw [← heq_j]
    have hst := hstab2 M x₀ x r₀ hr₀ hx₀ hx hB hh hβ_64 ν₀ νx hν₀ hνx hdot
    unfold jumpNormWith
    dsimp only
    have hinf_ge : (1 / 2) * Real.sqrt r₀ * jumpNorm M.u M.K Ω x₀ r₀ ≤
        sInf ((fun y : Euc N => ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y -
          (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y‖) ''
          (M.K ∩ Metric.ball x (r₀ / 2))) := by
      refine le_csInf ⟨_, x, ⟨hx.1, Metric.mem_ball_self (by positivity)⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
      have hy_r₀ : y ∈ M.K ∩ Metric.ball x₀ r₀ := ⟨hyK, by
        rw [Metric.mem_ball] at hyB ⊢; have hxB : dist x x₀ < r₀ / 4 := hx.2; linarith [dist_triangle y x x₀]⟩
      have h0_ge : Real.sqrt r₀ * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ ≤
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
           (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y‖ := by
        unfold jumpNormWith
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hr₀)), one_mul]
        exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _⟩ ⟨y, hy_r₀, rfl⟩
      have hst_y := hst y hyB
      have hC'_le : C'_star * Real.sqrt r₀ * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤
          (1 / 4) * Real.sqrt r₀ := by
        have h1 : C'_star ≤ C_jump := le_max_right _ _
        have hω_nn : 0 ≤ (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) :=
          Real.rpow_nonneg (omegaU_nonneg hr₀) _
        have h2 : C'_star * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤ 1 / 4 :=
          le_trans (mul_le_mul_of_nonneg_right h1 hω_nn) hω_rpow
        nlinarith [Real.sqrt_nonneg r₀]
      have htri : ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y‖ ≤
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y‖ +
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y‖ +
          ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
            (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y‖ := by
        set p0 := (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y
        set n0 := (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y
        set px := (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y
        set nx := (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x (r₀ / 2) (betaK M.K x (r₀ / 2) * (r₀ / 2)) νx)).eval y
        have hre : p0 - n0 = (p0 - px) + (px - nx) - (n0 - nx) := by abel
        rw [hre]
        calc ‖(p0 - px) + (px - nx) - (n0 - nx)‖ ≤ ‖(p0 - px) + (px - nx)‖ + ‖n0 - nx‖ := norm_sub_le _ _
          _ ≤ ‖p0 - px‖ + ‖px - nx‖ + ‖n0 - nx‖ := add_le_add (norm_add_le _ _) le_rfl
      nlinarith [Real.sqrt_nonneg r₀]
    have hmul := mul_le_mul_of_nonneg_left hinf_ge (inv_nonneg.mpr (Real.sqrt_nonneg (r₀ / 2)))
    have hlhs : (Real.sqrt (r₀ / 2))⁻¹ * ((1 / 2) * Real.sqrt r₀ * jumpNorm M.u M.K Ω x₀ r₀) =
        (Real.sqrt 2)⁻¹ * jumpNorm M.u M.K Ω x₀ r₀ := by
      rw [Real.sqrt_div (le_of_lt hr₀), inv_div]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hr₀), ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      linarith
    rw [hlhs] at hmul
    exact hmul

/-- **Bridge for Theorem 1.1**: For any optimal normal `ν₀` of `M.K` on `B(x₀, r₀)`, if
`betaK M.K x₀ r₀ ≤ 1 / 8` and `jumpNormWith M.u M.K Ω x₀ r₀ ν₀` is sufficiently large, then
`(1 / 2) * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ ≤ jumpNorm M.u M.K Ω x₀ r₀`. -/
theorem jumpNorm_ge_half_jumpNormWith {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ M_bridge : ℝ, 1 ≤ M_bridge ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ ν₀ : Euc N) (r₀ : ℝ),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω → h.val r₀ ≤ ext.eps_Ahlf →
        betaK M.K x₀ r₀ ≤ 1 / 8 → IsOptimalNormal M.K x₀ r₀ ν₀ →
        M_bridge ≤ jumpNormWith M.u M.K Ω x₀ r₀ ν₀ →
        (1 / 2) * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ ≤ jumpNorm M.u M.K Ω x₀ r₀ := by
  obtain ⟨C, _, hC, _, hstab1, _⟩ := lemma_6_5_jump_stab hN ext
  let M_bridge : ℝ := max 1 (4 * C * ext.Cbar_Ahlf ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))))
  refine ⟨M_bridge, le_max_left _ _, ?_⟩
  intro Ω h M x₀ ν₀ r₀ hr₀ hx₀ hB hh hβ hν₀ hj_ge
  have hω_le : omegaU M.u M.K Ω x₀ r₀ ≤ ext.Cbar_Ahlf := (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).1
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hCω_le : 2 * C * (omegaU M.u M.K Ω x₀ r₀) ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤
      (1 / 2) * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ := by
    have h1 := Real.rpow_le_rpow (omegaU_nonneg hr₀) hω_le (by positivity : (0 : ℝ) ≤ 1 / (4 * ((N : ℝ) - 1)))
    have h2 : 4 * C * ext.Cbar_Ahlf ^ ((1 : ℝ) / (4 * ((N : ℝ) - 1))) ≤ M_bridge := le_max_right _ _
    nlinarith
  unfold jumpNorm
  refine le_csInf ⟨jumpNormWith M.u M.K Ω x₀ r₀ ν₀, ν₀, hν₀, rfl⟩ ?_
  rintro _ ⟨ν₁, hν₁, rfl⟩
  dsimp only
  have hν₁' : IsOptimalNormal M.K x₀ r₀ ν₁ := hν₁
  obtain ⟨sgn, hsgn, hst⟩ := hstab1 M x₀ r₀ 1 r₀ hr₀ zero_lt_one le_rfl (by linarith) le_rfl
    hx₀ hB hh (fun t ht1 ht2 => by
      have : t = r₀ := by linarith
      rwa [this]) ν₀ ν₁ hν₀ hν₁'
  have hsign_eq : jumpNormWith M.u M.K Ω x₀ r₀ (sgn • ν₁) = jumpNormWith M.u M.K Ω x₀ r₀ ν₁ := by
    rcases hsgn with h1 | h1 <;> rw [h1]
    · simp
    · rw [neg_one_smul]; exact jumpNormWith_neg _ _ _ _ _ _
  rw [← hsign_eq]
  change (1 / 2) * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ ≤
    (Real.sqrt r₀)⁻¹ * sInf ((fun y : Euc N => ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) (sgn • ν₁))).eval y -
      (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) (sgn • ν₁))).eval y‖) ''
      (M.K ∩ Metric.ball x₀ r₀))
  have hinf_ge : (1 / 2) * Real.sqrt r₀ * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ ≤
      sInf ((fun y : Euc N => ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) (sgn • ν₁))).eval y -
        (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) (sgn • ν₁))).eval y‖) ''
        (M.K ∩ Metric.ball x₀ r₀)) := by
    refine le_csInf ⟨_, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
    have h0_ge : Real.sqrt r₀ * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ ≤
        ‖(meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y -
         (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y‖ := by
      unfold jumpNormWith
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hr₀)), one_mul]
      exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _⟩ ⟨y, ⟨hyK, hyB⟩, rfl⟩
    have hst_y := hst y hyB
    set p0 := (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y
    set n0 := (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν₀)).eval y
    set p1 := (meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) (sgn • ν₁))).eval y
    set n1 := (meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) (sgn • ν₁))).eval y
    have htri : ‖p0 - n0‖ ≤ ‖p0 - p1‖ + ‖p1 - n1‖ + ‖n0 - n1‖ := by
      have hre : p0 - n0 = (p0 - p1) + (p1 - n1) - (n0 - n1) := by abel
      rw [hre]
      calc ‖(p0 - p1) + (p1 - n1) - (n0 - n1)‖ ≤ ‖(p0 - p1) + (p1 - n1)‖ + ‖n0 - n1‖ := norm_sub_le _ _
        _ ≤ ‖p0 - p1‖ + ‖p1 - n1‖ + ‖n0 - n1‖ := add_le_add (norm_add_le _ _) le_rfl
    nlinarith [Real.sqrt_nonneg r₀]
  have hmul := mul_le_mul_of_nonneg_left hinf_ge (inv_nonneg.mpr (Real.sqrt_nonneg r₀))
  have hlhs : (Real.sqrt r₀)⁻¹ * ((1 / 2) * Real.sqrt r₀ * jumpNormWith M.u M.K Ω x₀ r₀ ν₀) =
      (1 / 2) * jumpNormWith M.u M.K Ω x₀ r₀ ν₀ := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hr₀)]
  linarith

end Griffith325
end