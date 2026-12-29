module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Paper.Statements
public import Griffith325.Kernels.GiaquintaIter
public import Griffith325.Kernels.Lemma52_AffineNorm
public import Griffith325.Proofs.Sec6_Scaling
public import Griffith325.Proofs.Sec6_EtaScale
public import Griffith325.Proofs.Sec6_Jump
public import Griffith325.Proofs.Sec7_Stopping
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 9 (Step 3): Perimeter Almost-Minimality and `C^{1, 1/2}` Upgrade (`theorem_1_1_step3_upgrade`)
-/


private lemma euc_equiv_symm_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    ((EuclideanSpace.equiv (Fin d) ℝ).symm f).ofLp i = f i := rfl

private lemma integrableOn_shift_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x₀ : Euc N) (f : Euc N → E) (S : Set (Euc N)) :
    IntegrableOn (fun z => f (x₀ + z)) S volume ↔
    IntegrableOn f ((fun z => x₀ + z) '' S) volume := by
  have hmp := (measurePreserving_add_left volume x₀).integrableOn_comp_preimage
    (Homeomorph.addLeft x₀).measurableEmbedding (s := (fun z => x₀ + z) '' S) (f := f)
  rw [Set.preimage_image_eq _ (add_right_injective x₀)] at hmp
  exact hmp

private lemma frobInner_comm {N : ℕ} (A B : Mat N) : frobInner A B = frobInner B A := by
  unfold frobInner; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma setIntegral_eq_of_ae_sdiff_zero {N : ℕ} {s t : Set (Euc N)} {f : Euc N → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s)
    (h0 : ∀ᵐ y ∂(volume.restrict (s \ t)), f y = 0) :
    ∫ y in s, f y = ∫ y in t, f y := by
  have hae : ∀ᵐ y ∂(volume.restrict s), f y = t.indicator f y := by
    rw [ae_restrict_iff' hs]
    rw [ae_restrict_iff' (hs.diff ht)] at h0
    filter_upwards [h0] with y hy hys
    by_cases hyt : y ∈ t
    · simp [hyt]
    · simp [hyt, hy ⟨hys, hyt⟩]
  rw [integral_congr_ae hae, setIntegral_indicator ht, Set.inter_eq_right.mpr hts]

private lemma symPart_symPart {N : ℕ} (A : Mat N) : symPart (symPart A) = symPart A := by
  ext i j; simp [symPart]; ring

private lemma frobNormSq_nonneg {N : ℕ} (A : Mat N) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma elasticDensity_nonneg {N : ℕ} (CE : ElasticityTensor N)
    (u : Euc N → Euc N) (U : Set (Euc N)) (y : Euc N) :
    0 ≤ elasticDensity CE u U y := by
  unfold elasticDensity
  have h1 := CE.coercive (symGrad u U y)
  have h2 := frobNormSq_nonneg (symPart (symGrad u U y))
  nlinarith [CE.hc₀]

private lemma elasticDensity_le {N : ℕ} (CE : ElasticityTensor N)
    (u : Euc N → Euc N) (U : Set (Euc N)) (y : Euc N) :
    elasticDensity CE u U y ≤ CE.C₀ * frobNormSq (symGrad u U y) := by
  unfold elasticDensity
  have h1 := CE.bounded (symGrad u U y)
  rwa [symGrad, symPart_symPart] at h1

private lemma ce_toLinearMap_expand {N : ℕ} (CE : ElasticityTensor N) (A : Mat N) (i1 i2 : Fin N) :
    CE.toLinearMap A i1 i2 =
      ∑ a : Fin N, ∑ b : Fin N, A a b * CE.toLinearMap (Matrix.single a b 1) i1 i2 := by
  have hA : A = ∑ a : Fin N, ∑ b : Fin N, A a b • Matrix.single a b (1 : ℝ) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hbq; simp [hbq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro a _ hap
      exact Finset.sum_eq_zero fun b _ => by simp [hap]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  conv_lhs => rw [hA]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Orthogonal reflection across `{x_N = 0}`: negates the last coordinate, fixes the first `N - 1`. -/
private noncomputable def reflectLastCoord {N : ℕ} (_hN : 2 ≤ N) : Euc N ≃ₗᵢ[ℝ] Euc N :=
  LinearIsometryEquiv.mk
    { toFun := fun x => (EuclideanSpace.equiv (Fin N) ℝ).symm fun i =>
        if i.val = N - 1 then -x i else x i
      map_add' := fun x y => by
        ext i; simp only [euc_equiv_symm_apply, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; simp only [euc_equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      invFun := fun x => (EuclideanSpace.equiv (Fin N) ℝ).symm fun i =>
        if i.val = N - 1 then -x i else x i
      left_inv := fun x => by
        ext i; simp only [euc_equiv_symm_apply]
        split_ifs <;> ring
      right_inv := fun x => by
        ext i; simp only [euc_equiv_symm_apply]
        split_ifs <;> ring }
    (fun x => by
      change ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i =>
        if i.val = N - 1 then -x i else x i)‖ = ‖x‖
      have hsq : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i =>
          if i.val = N - 1 then -x i else x i)‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, euc_equiv_symm_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [sq_abs]
      nlinarith [norm_nonneg x, norm_nonneg ((EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i => if i.val = N - 1 then -x i else x i))])

private lemma projHoriz_reflectLastCoord {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    projHoriz hN (reflectLastCoord hN x) = projHoriz hN x := by
  ext i
  have hne : i.val ≠ N - 1 := by omega
  simp [projHoriz, reflectLastCoord, hne]

private lemma lastCoord_reflectLastCoord {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    lastCoord hN (reflectLastCoord hN x) = -lastCoord hN x := by
  simp [lastCoord, reflectLastCoord]

/-- Riesz representation identity for `gradVec L`: `⟪gradVec L, v⟫ = L v`. -/
private lemma gradVec_inner_eq {d : ℕ} (L : Euc d →L[ℝ] ℝ) (v : Euc d) :
    inner ℝ (gradVec L) v = L v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradVec]

/-- `gradVec` is isometric: `‖gradVec L‖ = ‖L‖`. -/
private lemma gradVec_norm_eq {d : ℕ} (L : Euc d →L[ℝ] ℝ) : ‖gradVec L‖ = ‖L‖ := by
  apply le_antisymm
  · by_cases h0 : gradVec L = 0
    · rw [h0, norm_zero]; exact norm_nonneg L
    · have hpos : 0 < ‖gradVec L‖ := norm_pos_iff.mpr h0
      have h1 : ‖gradVec L‖ ^ 2 = L (gradVec L) := by
        rw [← real_inner_self_eq_norm_sq, gradVec_inner_eq]
      have h2 : L (gradVec L) ≤ ‖L‖ * ‖gradVec L‖ :=
        le_trans (le_abs_self _) (L.le_opNorm (gradVec L))
      nlinarith
  · exact ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun v => by
      rw [Real.norm_eq_abs, ← gradVec_inner_eq]
      exact abs_real_inner_le_norm _ _

/-- `gradVec` as a continuous linear map `(Euc d →L[ℝ] ℝ) →L[ℝ] Euc d`. -/
private noncomputable def gradVecCLM (d : ℕ) : (Euc d →L[ℝ] ℝ) →L[ℝ] Euc d :=
  LinearMap.mkContinuous
    { toFun := gradVec
      map_add' := fun L₁ L₂ => by ext i; simp [gradVec]
      map_smul' := fun c L => by ext i; simp [gradVec] }
    1 (fun L => by simp [gradVec_norm_eq])

/-- Coercivity of the Hessian of `p ↦ √(1 + ‖p‖²)` at `v₀`:
`s₀⁻¹ ‖d‖² - s₀⁻³ ⟪v₀, d⟫² ≥ s₀⁻³ ‖d‖²`. -/
private lemma area_quad_lower {d : ℕ} (v₀ w : Euc d) :
    let s₀ := Real.sqrt (1 + ‖v₀‖ ^ 2)
    (s₀ ^ 3)⁻¹ * ‖w‖ ^ 2 ≤ s₀⁻¹ * ‖w‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ w) ^ 2 := by
  dsimp only
  set s₀ := Real.sqrt (1 + ‖v₀‖ ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hs₀_sq : s₀ ^ 2 = 1 + ‖v₀‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : (inner ℝ v₀ w) ^ 2 ≤ ‖v₀‖ ^ 2 * ‖w‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm v₀ w
    have h2 : |inner ℝ v₀ w| ^ 2 ≤ (‖v₀‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2; exact h2
  have hzpow : s₀ ^ (-3 : ℤ) = (s₀ ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [hzpow]
  have hrew : s₀⁻¹ * ‖w‖ ^ 2 = (s₀ ^ 3)⁻¹ * (s₀ ^ 2 * ‖w‖ ^ 2) := by
    field_simp [ne_of_gt hs₀_pos]
  rw [hrew, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg (le_of_lt hs₀_pos) 3))
  rw [hs₀_sq]; nlinarith

/-- Pure-algebra 3rd-order Taylor remainder for `v ↦ √(1 + ‖v‖²)` around `v₀`
when `‖v₀‖ ≤ 1 / 4` and `‖v‖ ≤ 1`. -/
private lemma area_taylor_remainder {d : ℕ} (v₀ v : Euc d)
    (hv₀ : ‖v₀‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1) :
    let s₀ := Real.sqrt (1 + ‖v₀‖ ^ 2)
    let s := Real.sqrt (1 + ‖v‖ ^ 2)
    let w := v - v₀
    |(s - s₀) - s₀⁻¹ * inner ℝ v₀ w -
      (1 / 2) * (s₀⁻¹ * ‖w‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ w) ^ 2)| ≤ 4 * ‖w‖ ^ 3 := by
  dsimp only
  set s₀ := Real.sqrt (1 + ‖v₀‖ ^ 2)
  set s := Real.sqrt (1 + ‖v‖ ^ 2)
  set w := v - v₀
  set q := s ^ 2 - s₀ ^ 2
  have hs₀_ge1 : 1 ≤ s₀ := by
    have : Real.sqrt 1 ≤ s₀ := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v₀])
    simpa using this
  have hs_ge1 : 1 ≤ s := by
    have : Real.sqrt 1 ≤ s := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v])
    simpa using this
  have hs₀_le2 : s₀ ≤ 2 := by
    have : s₀ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v₀])
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hs_le2 : s ≤ 2 := by
    have : s ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v])
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hs₀_pos : 0 < s₀ := by linarith
  have hs_pos : 0 < s := by linarith
  have hsum_pos : 0 < s + s₀ := by linarith
  have hq_eq : q = 2 * inner ℝ v₀ w + ‖w‖ ^ 2 := by
    have hv_eq : v = v₀ + w := by dsimp only [w]; abel
    have hsq1 : s ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq0 : s₀ ^ 2 = 1 + ‖v₀‖ ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [q]; rw [hsq1, hsq0, hv_eq, norm_add_sq_real]; ring
  have hs_diff : s - s₀ = q / (s + s₀) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]; dsimp only [q]; ring
  have hzpow : s₀ ^ (-3 : ℤ) = (s₀ ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  have hid1 : s - s₀ - q / (2 * s₀) + q ^ 2 / (8 * s₀ ^ 3) =
      q ^ 3 * (s + 3 * s₀) / (8 * s₀ ^ 3 * (s + s₀) ^ 3) := by
    have hq' : q = (s - s₀) * (s + s₀) := by dsimp only [q]; ring
    rw [hs_diff]; field_simp [ne_of_gt hs₀_pos, ne_of_gt hsum_pos]
    rw [hq']; ring
  have hid2 : q / (2 * s₀) - q ^ 2 / (8 * s₀ ^ 3) -
      (s₀⁻¹ * inner ℝ v₀ w + (1 / 2) * (s₀⁻¹ * ‖w‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ w) ^ 2)) =
      -(4 * inner ℝ v₀ w * ‖w‖ ^ 2 + ‖w‖ ^ 4) / (8 * s₀ ^ 3) := by
    rw [hzpow, hq_eq]; field_simp [ne_of_gt hs₀_pos]; ring
  have hsplit : (s - s₀) - s₀⁻¹ * inner ℝ v₀ w -
      (1 / 2) * (s₀⁻¹ * ‖w‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ w) ^ 2) =
      q ^ 3 * (s + 3 * s₀) / (8 * s₀ ^ 3 * (s + s₀) ^ 3) +
      (-(4 * inner ℝ v₀ w * ‖w‖ ^ 2 + ‖w‖ ^ 4) / (8 * s₀ ^ 3)) := by
    linarith [hid1, hid2]
  have hw_le : ‖w‖ ≤ 5 / 4 := by
    calc ‖w‖ = ‖v - v₀‖ := rfl
      _ ≤ ‖v‖ + ‖v₀‖ := norm_sub_le v v₀
      _ ≤ 5 / 4 := by linarith
  have hdot_le : |inner ℝ v₀ w| ≤ (1 / 4) * ‖w‖ :=
    le_trans (abs_real_inner_le_norm v₀ w) (mul_le_mul_of_nonneg_right hv₀ (norm_nonneg w))
  have hq_le : |q| ≤ 2 * ‖w‖ := by
    rw [hq_eq]
    calc |2 * inner ℝ v₀ w + ‖w‖ ^ 2| ≤ |2 * inner ℝ v₀ w| + |‖w‖ ^ 2| := abs_add_le _ _
      _ = 2 * |inner ℝ v₀ w| + ‖w‖ ^ 2 := by rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg ‖w‖)]
      _ ≤ 2 * ((1 / 4) * ‖w‖) + (5 / 4) * ‖w‖ := by nlinarith [norm_nonneg w]
      _ ≤ 2 * ‖w‖ := by linarith [norm_nonneg w]
  have hterm1 : |q ^ 3 * (s + 3 * s₀) / (8 * s₀ ^ 3 * (s + s₀) ^ 3)| ≤ ‖w‖ ^ 3 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < s + 3 * s₀),
      abs_of_pos (by positivity : 0 < 8 * s₀ ^ 3 * (s + s₀) ^ 3),
      div_le_iff₀ (by positivity)]
    have hq3 : |q| ^ 3 ≤ (2 * ‖w‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg q) hq_le 3
    have hs03 : (1 : ℝ) ≤ s₀ ^ 3 := one_le_pow₀ hs₀_ge1
    have hss3 : (8 : ℝ) ≤ (s + s₀) ^ 3 := by
      have hss2 : (4 : ℝ) ≤ (s + s₀) ^ 2 := by nlinarith
      nlinarith
    have hden : (64 : ℝ) ≤ 8 * s₀ ^ 3 * (s + s₀) ^ 3 := by nlinarith
    nlinarith [pow_nonneg (norm_nonneg w) 3]
  have hterm2 : |-(4 * inner ℝ v₀ w * ‖w‖ ^ 2 + ‖w‖ ^ 4) / (8 * s₀ ^ 3)| ≤ ‖w‖ ^ 3 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 8 * s₀ ^ 3), div_le_iff₀ (by positivity)]
    have hnum : |4 * inner ℝ v₀ w * ‖w‖ ^ 2 + ‖w‖ ^ 4| ≤ 3 * ‖w‖ ^ 3 := by
      calc |4 * inner ℝ v₀ w * ‖w‖ ^ 2 + ‖w‖ ^ 4|
          ≤ |4 * inner ℝ v₀ w * ‖w‖ ^ 2| + |‖w‖ ^ 4| := abs_add_le _ _
        _ = 4 * |inner ℝ v₀ w| * ‖w‖ ^ 2 + ‖w‖ ^ 4 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg ‖w‖),
              abs_of_nonneg (pow_nonneg (norm_nonneg w) 4)]
        _ ≤ 4 * ((1 / 4) * ‖w‖) * ‖w‖ ^ 2 + (5 / 4) * ‖w‖ ^ 3 := by
            have h4 : ‖w‖ ^ 4 = ‖w‖ * ‖w‖ ^ 3 := by ring
            rw [h4]
            nlinarith [sq_nonneg ‖w‖, pow_nonneg (norm_nonneg w) 3]
        _ ≤ 3 * ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg w) 3]
    have hden : (8 : ℝ) ≤ 8 * s₀ ^ 3 := by nlinarith [pow_nonneg (le_of_lt hs₀_pos) 2]
    nlinarith [pow_nonneg (norm_nonneg w) 3]
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (by linarith [pow_nonneg (norm_nonneg w) 3])

/-- `L^2` mean-minimality for continuous maps `F : Euc d → (Euc d →L[ℝ] ℝ)` on Euclidean balls. -/
private lemma l2_mean_min_osc {d : ℕ} (F : Euc d → (Euc d →L[ℝ] ℝ)) (x' : Euc d) (r : ℝ)
    (hr : 0 < r) (hF : ContinuousOn F (Metric.closedBall x' r)) (c : Euc d →L[ℝ] ℝ) :
    let avg : Euc d →L[ℝ] ℝ := (volume (Metric.ball x' r)).toReal⁻¹ • ∫ y' in Metric.ball x' r, F y'
    (∫ y' in Metric.ball x' r, ‖F y' - avg‖ ^ 2) ≤ ∫ y' in Metric.ball x' r, ‖F y' - c‖ ^ 2 := by
  dsimp only
  set B := Metric.ball x' r
  set volB := (volume B).toReal
  set avg : Euc d →L[ℝ] ℝ := volB⁻¹ • ∫ y' in B, F y'
  have hvol_pos : 0 < volB :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x' hr)) (ne_of_lt measure_ball_lt_top)
  have hF_int : IntegrableOn F B volume :=
    (hF.integrableOn_compact (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
  have h1_int : IntegrableOn (fun y' => ‖F y' - avg‖ ^ 2) B volume :=
    (((hF.sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
  have h2_int : IntegrableOn (fun y' => ‖F y' - c‖ ^ 2) B volume :=
    (((hF.sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
  have h3_int : IntegrableOn (fun y' =>
      2 * inner ℝ (gradVec (F y') - gradVec avg) (gradVec avg - gradVec c)) B volume := by
    have hcont : ContinuousOn (fun y' =>
        2 * inner ℝ (gradVecCLM d (F y') - gradVec avg) (gradVec avg - gradVec c)) (Metric.closedBall x' r) :=
      continuousOn_const.mul ((((gradVecCLM d).continuous.comp_continuousOn hF).sub continuousOn_const).inner
        continuousOn_const)
    exact (hcont.integrableOn_compact (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
  have h4_int : IntegrableOn (fun _ : Euc d => ‖gradVec avg - gradVec c‖ ^ 2) B volume :=
    integrableOn_const (ne_of_lt measure_ball_lt_top)
  have hpt : ∀ y' : Euc d, ‖F y' - c‖ ^ 2 =
      ‖F y' - avg‖ ^ 2 + 2 * inner ℝ (gradVec (F y') - gradVec avg) (gradVec avg - gradVec c) +
      ‖gradVec avg - gradVec c‖ ^ 2 := fun y' => by
    have hfc : ‖F y' - c‖ = ‖gradVec (F y') - gradVec c‖ := by
      rw [← gradVec_norm_eq]; exact congrArg norm (by ext i; simp [gradVec])
    have hfa : ‖F y' - avg‖ = ‖gradVec (F y') - gradVec avg‖ := by
      rw [← gradVec_norm_eq]; exact congrArg norm (by ext i; simp [gradVec])
    have hre : gradVec (F y') - gradVec c = (gradVec (F y') - gradVec avg) + (gradVec avg - gradVec c) := by abel
    rw [hfc, hfa, hre, norm_add_sq_real]
  have hcross0 : (∫ y' in B, 2 * inner ℝ (gradVec (F y') - gradVec avg) (gradVec avg - gradVec c)) = 0 := by
    have hpull : (∫ y' in B, inner ℝ (gradVec (F y') - gradVec avg) (gradVec avg - gradVec c)) =
        inner ℝ (∫ y' in B, (gradVec (F y') - gradVec avg)) (gradVec avg - gradVec c) := by
      have hint_g : IntegrableOn (fun y' => gradVec (F y') - gradVec avg) B volume :=
        ((((gradVecCLM d).continuous.comp_continuousOn hF).sub continuousOn_const).integrableOn_compact
          (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (gradVec avg - gradVec c)).integral_comp_comm hint_g
    have hzero_vec : (∫ y' in B, (gradVec (F y') - gradVec avg)) = 0 := by
      have hint_g1 : IntegrableOn (fun y' => gradVec (F y')) B volume :=
        ((gradVecCLM d).continuous.comp_continuousOn hF |>.integrableOn_compact
          (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
      have hint_g2 : IntegrableOn (fun _ : Euc d => gradVec avg) B volume :=
        integrableOn_const (ne_of_lt measure_ball_lt_top)
      have hcomm : (∫ y' in B, gradVec (F y')) = gradVec (∫ y' in B, F y') :=
        (gradVecCLM d).integral_comp_comm hF_int
      rw [integral_sub hint_g1 hint_g2, hcomm,
        setIntegral_const, Measure.real_def]
      change gradVec (∫ y' in B, F y') - volB • gradVec (volB⁻¹ • ∫ y' in B, F y') = 0
      have hsm : gradVec (volB⁻¹ • ∫ y' in B, F y') = volB⁻¹ • gradVec (∫ y' in B, F y') :=
        (gradVecCLM d).map_smul _ _
      rw [hsm, smul_smul, mul_inv_cancel₀ (ne_of_gt hvol_pos), one_smul, sub_self]
    rw [integral_const_mul, hpull, hzero_vec, inner_zero_left, mul_zero]
  have hnonneg : 0 ≤ ∫ _ in B, ‖gradVec avg - gradVec c‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have heq : (∫ y' in B, ‖F y' - c‖ ^ 2) =
      (∫ y' in B, ‖F y' - avg‖ ^ 2) +
      (∫ y' in B, 2 * inner ℝ (gradVec (F y') - gradVec avg) (gradVec avg - gradVec c)) +
      (∫ _ in B, ‖gradVec avg - gradVec c‖ ^ 2) := by
    have h13_int : IntegrableOn (fun y' => ‖F y' - avg‖ ^ 2 +
        2 * inner ℝ (gradVec (F y') - gradVec avg) (gradVec avg - gradVec c)) B volume := h1_int.add h3_int
    simp_rw [hpt]
    rw [integral_add h13_int h4_int, integral_add h1_int h3_int]
  linarith

/-- Disjoint open-union gluing for `InW12Loc` + `symGrad`:
if `U₁, U₂` are disjoint open sets, `InW12Loc w₁ U₁`, `InW12Loc w₂ U₂`,
and `v = w₁` on `U₁` and `v = w₂` on `U₂`, then `InW12Loc v (U₁ ∪ U₂)` and `symGrad v (U₁ ∪ U₂)`
agrees a.e. with `symGrad w₁ U₁` on `U₁` and `symGrad w₂ U₂` on `U₂`. -/
private lemma inW12Loc_disjoint_union {N : ℕ} {U₁ U₂ : Set (Euc N)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint U₁ U₂)
    (v w₁ w₂ : Euc N → Euc N)
    (hw₁ : InW12Loc w₁ U₁) (hw₂ : InW12Loc w₂ U₂)
    (hv₁ : ∀ x ∈ U₁, v x = w₁ x) (hv₂ : ∀ x ∈ U₂, v x = w₂ x) :
    InW12Loc v (U₁ ∪ U₂) ∧
    (∀ᵐ x ∂(volume.restrict U₁), symGrad v (U₁ ∪ U₂) x = symGrad w₁ U₁ x) ∧
    (∀ᵐ x ∂(volume.restrict U₂), symGrad v (U₁ ∪ U₂) x = symGrad w₂ U₂ x) := by
  classical
  have ⟨G₁, hG₁, hG₁_L2⟩ := hw₁
  have ⟨G₂, hG₂, hG₂_L2⟩ := hw₂
  let G : Euc N → Mat N := fun x => if x ∈ U₁ then G₁ x else G₂ x
  have hv_in : InW12Loc v (U₁ ∪ U₂) := by
    refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      rcases hx with hx1 | hx2
      · obtain ⟨s, hs, hint⟩ := hG₁.1 x hx1
        rw [hU₁.nhdsWithin_eq hx1] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hU₁.mem_nhds hx1))
        refine ⟨Metric.ball x ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε), ?_⟩
        exact ((hint.mono_set (hB.trans inter_subset_left)).congr_fun
          (fun y hy => (hv₁ y (hB hy).2).symm) measurableSet_ball)
      · obtain ⟨s, hs, hint⟩ := hG₂.1 x hx2
        rw [hU₂.nhdsWithin_eq hx2] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hU₂.mem_nhds hx2))
        refine ⟨Metric.ball x ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε), ?_⟩
        exact ((hint.mono_set (hB.trans inter_subset_left)).congr_fun
          (fun y hy => (hv₂ y (hB hy).2).symm) measurableSet_ball)
    · intro i j x hx
      rcases hx with hx1 | hx2
      · obtain ⟨s, hs, hint⟩ := hG₁.2.1 i j x hx1
        rw [hU₁.nhdsWithin_eq hx1] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hU₁.mem_nhds hx1))
        refine ⟨Metric.ball x ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε), ?_⟩
        exact ((hint.mono_set (hB.trans inter_subset_left)).congr_fun
          (fun y hy => by dsimp only [G]; simp [(hB hy).2]) measurableSet_ball)
      · obtain ⟨s, hs, hint⟩ := hG₂.2.1 i j x hx2
        rw [hU₂.nhdsWithin_eq hx2] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hU₂.mem_nhds hx2))
        refine ⟨Metric.ball x ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε), ?_⟩
        exact ((hint.mono_set (hB.trans inter_subset_left)).congr_fun
          (fun y hy => by
            dsimp only [G]
            have hnot1 : y ∉ U₁ := Set.disjoint_right.mp hdisj (hB hy).2
            simp [hnot1]) measurableSet_ball)
    · intro φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j
      let φ₁ : Euc N → ℝ := fun x => if x ∈ U₁ then φ x else 0
      let φ₂ : Euc N → ℝ := fun x => if x ∈ U₂ then φ x else 0
      have hφ_eq_zero_compl : ∀ x ∉ U₁ ∪ U₂, φ x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)
      have hφ1_cd : ContDiff ℝ ∞ φ₁ := by
        refine contDiff_iff_contDiffAt.mpr fun x => ?_
        by_cases hx1 : x ∈ U₁
        · exact (hφ_cd.contDiffAt).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU₁.mem_nhds hx1) fun y hy => by simp [φ₁, hy])
        · by_cases hx2 : x ∈ U₂
          · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hU₂.mem_nhds hx2) fun y hy => by
                have : y ∉ U₁ := Set.disjoint_right.mp hdisj hy
                simp [φ₁, this])
          · have hnot : x ∉ tsupport φ := fun h => by
              rcases hφ_sub h with h1 | h2
              · exact hx1 h1
              · exact hx2 h2
            exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy => by
                dsimp only [φ₁]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hy])
      have hφ2_cd : ContDiff ℝ ∞ φ₂ := by
        refine contDiff_iff_contDiffAt.mpr fun x => ?_
        by_cases hx2 : x ∈ U₂
        · exact (hφ_cd.contDiffAt).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU₂.mem_nhds hx2) fun y hy => by simp [φ₂, hy])
        · by_cases hx1 : x ∈ U₁
          · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hU₁.mem_nhds hx1) fun y hy => by
                have : y ∉ U₂ := Set.disjoint_left.mp hdisj hy
                simp [φ₂, this])
          · have hnot : x ∉ tsupport φ := fun h => by
              rcases hφ_sub h with h1 | h2
              · exact hx1 h1
              · exact hx2 h2
            exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy => by
                dsimp only [φ₂]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hy])
      have hts1_sub : tsupport φ₁ ⊆ tsupport φ \ U₂ := by
        have hcl : IsClosed (tsupport φ \ U₂) := (isClosed_tsupport φ).sdiff hU₂
        refine closure_minimal ?_ hcl
        intro x hx
        have h1 : x ∈ U₁ := by
          by_contra hnot; exact hx (by simp [φ₁, hnot])
        exact ⟨subset_closure (by simpa [φ₁, h1] using hx), Set.disjoint_left.mp hdisj h1⟩
      have hts2_sub : tsupport φ₂ ⊆ tsupport φ \ U₁ := by
        have hcl : IsClosed (tsupport φ \ U₁) := (isClosed_tsupport φ).sdiff hU₁
        refine closure_minimal ?_ hcl
        intro x hx
        have h2 : x ∈ U₂ := by
          by_contra hnot; exact hx (by simp [φ₂, hnot])
        exact ⟨subset_closure (by simpa [φ₂, h2] using hx), Set.disjoint_right.mp hdisj h2⟩
      have hφ1_cs : HasCompactSupport φ₁ := hφ_cs.of_isClosed_subset isClosed_closure
        (hts1_sub.trans Set.sdiff_subset)
      have hφ2_cs : HasCompactSupport φ₂ := hφ_cs.of_isClosed_subset isClosed_closure
        (hts2_sub.trans Set.sdiff_subset)
      have hφ1_sub : tsupport φ₁ ⊆ U₁ := fun x hx =>
        (hφ_sub (hts1_sub hx).1).resolve_right (hts1_sub hx).2
      have hφ2_sub : tsupport φ₂ ⊆ U₂ := fun x hx =>
        (hφ_sub (hts2_sub hx).1).resolve_left (hts2_sub hx).2
      have htest1 : IsSmoothTestFun U₁ φ₁ := ⟨hφ1_cd, hφ1_cs, hφ1_sub⟩
      have htest2 : IsSmoothTestFun U₂ φ₂ := ⟨hφ2_cd, hφ2_cs, hφ2_sub⟩
      have hfd1_eq : ∀ x ∈ U₁, fderiv ℝ φ x = fderiv ℝ φ₁ x := fun x hx1 =>
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU₁.mem_nhds hx1)
          fun y hy => by simp [φ₁, hy]))
      have hfd2_eq : ∀ x ∈ U₂, fderiv ℝ φ x = fderiv ℝ φ₂ x := fun x hx2 =>
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU₂.mem_nhds hx2)
          fun y hy => by simp [φ₂, hy]))
      have hw1_int : IntegrableOn (fun x => v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) U₁ volume := by
        have h1 : IntegrableOn (fun x => w₁ x i) (tsupport φ₁) volume :=
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).integrable_comp
            (hG₁.1.integrableOn_compact_subset hφ1_sub hφ1_cs)
        have hcont : ContinuousOn (fun x => fderiv ℝ φ₁ x (EuclideanSpace.single j 1)) (tsupport φ₁) :=
          ((hφ1_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        have h2 : IntegrableOn (fun x => w₁ x i * fderiv ℝ φ₁ x (EuclideanSpace.single j 1)) (tsupport φ₁) volume := by
          simpa only [smul_eq_mul] using h1.smul_continuousOn hcont hφ1_cs
        have h3 : Integrable (fun x => w₁ x i * fderiv ℝ φ₁ x (EuclideanSpace.single j 1)) volume :=
          (integrableOn_iff_integrable_of_support_subset (fun x hx => by
            by_contra hnot
            have h0 : fderiv ℝ φ₁ x = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ₁).isOpen_compl.mem_nhds hnot)
                fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
            exact hx (by simp [h0]))).mp h2
        exact h3.integrableOn.congr_fun (fun x hx1 => by rw [hv₁ x hx1, hfd1_eq x hx1]) hU₁.measurableSet
      have hw2_int : IntegrableOn (fun x => v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) U₂ volume := by
        have h1 : IntegrableOn (fun x => w₂ x i) (tsupport φ₂) volume :=
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).integrable_comp
            (hG₂.1.integrableOn_compact_subset hφ2_sub hφ2_cs)
        have hcont : ContinuousOn (fun x => fderiv ℝ φ₂ x (EuclideanSpace.single j 1)) (tsupport φ₂) :=
          ((hφ2_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        have h2 : IntegrableOn (fun x => w₂ x i * fderiv ℝ φ₂ x (EuclideanSpace.single j 1)) (tsupport φ₂) volume := by
          simpa only [smul_eq_mul] using h1.smul_continuousOn hcont hφ2_cs
        have h3 : Integrable (fun x => w₂ x i * fderiv ℝ φ₂ x (EuclideanSpace.single j 1)) volume :=
          (integrableOn_iff_integrable_of_support_subset (fun x hx => by
            by_contra hnot
            have h0 : fderiv ℝ φ₂ x = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ₂).isOpen_compl.mem_nhds hnot)
                fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
            exact hx (by simp [h0]))).mp h2
        exact h3.integrableOn.congr_fun (fun x hx2 => by rw [hv₂ x hx2, hfd2_eq x hx2]) hU₂.measurableSet
      have hG1_int : IntegrableOn (fun x => G x i j * φ x) U₁ volume := by
        have h1 : IntegrableOn (fun x => G₁ x i j * φ₁ x) (tsupport φ₁) volume := by
          simpa only [smul_eq_mul] using ((hG₁.2.1 i j).integrableOn_compact_subset hφ1_sub hφ1_cs).smul_continuousOn
            hφ1_cd.continuous.continuousOn hφ1_cs
        have h2 : Integrable (fun x => G₁ x i j * φ₁ x) volume :=
          (integrableOn_iff_integrable_of_support_subset (fun x hx => by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp h1
        exact h2.integrableOn.congr_fun (fun x hx1 => by simp [G, φ₁, hx1]) hU₁.measurableSet
      have hG2_int : IntegrableOn (fun x => G x i j * φ x) U₂ volume := by
        have h1 : IntegrableOn (fun x => G₂ x i j * φ₂ x) (tsupport φ₂) volume := by
          simpa only [smul_eq_mul] using ((hG₂.2.1 i j).integrableOn_compact_subset hφ2_sub hφ2_cs).smul_continuousOn
            hφ2_cd.continuous.continuousOn hφ2_cs
        have h2 : Integrable (fun x => G₂ x i j * φ₂ x) volume :=
          (integrableOn_iff_integrable_of_support_subset (fun x hx => by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp h1
        exact h2.integrableOn.congr_fun (fun x hx2 => by
          have hnot1 : x ∉ U₁ := Set.disjoint_right.mp hdisj hx2
          simp [G, φ₂, hnot1, hx2]) hU₂.measurableSet
      rw [setIntegral_union hdisj hU₂.measurableSet hw1_int hw2_int,
        setIntegral_union hdisj hU₂.measurableSet hG1_int hG2_int]
      have heq1 : (∫ x in U₁, v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          -(∫ x in U₁, G x i j * φ x) := by
        have hL : (∫ x in U₁, v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
            ∫ x in U₁, w₁ x i * fderiv ℝ φ₁ x (EuclideanSpace.single j 1) :=
          setIntegral_congr_fun hU₁.measurableSet fun x hx1 => by rw [hv₁ x hx1, hfd1_eq x hx1]
        have hR : (∫ x in U₁, G x i j * φ x) = ∫ x in U₁, G₁ x i j * φ₁ x :=
          setIntegral_congr_fun hU₁.measurableSet fun x hx1 => by simp [G, φ₁, hx1]
        rw [hL, hR]; exact hG₁.2.2 φ₁ htest1 i j
      have heq2 : (∫ x in U₂, v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          -(∫ x in U₂, G x i j * φ x) := by
        have hL : (∫ x in U₂, v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
            ∫ x in U₂, w₂ x i * fderiv ℝ φ₂ x (EuclideanSpace.single j 1) :=
          setIntegral_congr_fun hU₂.measurableSet fun x hx2 => by rw [hv₂ x hx2, hfd2_eq x hx2]
        have hR : (∫ x in U₂, G x i j * φ x) = ∫ x in U₂, G₂ x i j * φ₂ x :=
          setIntegral_congr_fun hU₂.measurableSet fun x hx2 => by
            have hnot1 : x ∉ U₁ := Set.disjoint_right.mp hdisj hx2
            simp [G, φ₂, hnot1, hx2]
        rw [hL, hR]; exact hG₂.2.2 φ₂ htest2 i j
      linarith
    · intro K hK hKsub
      have hK1_eq : K ∩ U₁ = K \ U₂ := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hxK, hx1⟩ => ⟨hxK, Set.disjoint_left.mp hdisj hx1⟩,
          fun ⟨hxK, hxn2⟩ => ⟨hxK, (hKsub hxK).resolve_right hxn2⟩⟩
      have hK2_eq : K ∩ U₂ = K \ U₁ := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hxK, hx2⟩ => ⟨hxK, Set.disjoint_right.mp hdisj hx2⟩,
          fun ⟨hxK, hxn1⟩ => ⟨hxK, (hKsub hxK).resolve_left hxn1⟩⟩
      have hK1_comp : IsCompact (K ∩ U₁) := hK1_eq ▸ hK.diff hU₂
      have hK2_comp : IsCompact (K ∩ U₂) := hK2_eq ▸ hK.diff hU₁
      have hK_un : K = (K ∩ U₁) ∪ (K ∩ U₂) := by
        ext x; simp only [mem_union, mem_inter_iff]
        exact ⟨fun hx => (hKsub hx).elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h2 => Or.inr ⟨hx, h2⟩),
          fun h => h.elim And.left And.left⟩
      have h1 := hG₁_L2 (K ∩ U₁) hK1_comp inter_subset_right
      have h2 := hG₂_L2 (K ∩ U₂) hK2_comp inter_subset_right
      rw [hK_un]
      refine ⟨(h1.1.congr_fun (fun x hx => by rw [hv₁ x hx.2]) hK1_comp.isClosed.measurableSet).union
          (h2.1.congr_fun (fun x hx => by rw [hv₂ x hx.2]) hK2_comp.isClosed.measurableSet),
        (h1.2.congr_fun (fun x hx => by simp [G, hx.2]) hK1_comp.isClosed.measurableSet).union
          (h2.2.congr_fun (fun x hx => by simp [G, Set.disjoint_right.mp hdisj hx.2])
            hK2_comp.isClosed.measurableSet)⟩
  refine ⟨hv_in, ?_, ?_⟩
  · have hwg := weakGrad_eq_ae_on_open hU₁ subset_union_left subset_rfl
      hv_in hw₁ (by
        rw [ae_restrict_iff' hU₁.measurableSet]
        exact ae_of_all _ fun x hx => hv₁ x hx)
    filter_upwards [hwg] with x hx; simp [symGrad, hx]
  · have hwg := weakGrad_eq_ae_on_open hU₂ subset_union_right subset_rfl
      hv_in hw₂ (by
        rw [ae_restrict_iff' hU₂.measurableSet]
        exact ae_of_all _ fun x hx => hv₂ x hx)
    filter_upwards [hwg] with x hx; simp [symGrad, hx]

set_option maxHeartbeats 3200000 in
/-- Reusable smooth phase comparison (`[LL23 Lem 3.1]` + `[Mag12 Thm 13.8]` + Lemma 7.4):
Given an energy bound `ω_u(x, R) ≤ A_el * R^α_p` on `B(x_base, r_dom)` and a two-phase split
`B(x_base, r_dom) \ M.K = (Ωp ∪ Ωm) ∩ B(x_base, r_dom)` with `P(Ωp; V) = H^{N-1}(M.K ∩ V)`,
any measurable competitor `F` with `closure (symmDiff F Ωp) ⊆ B(z, r)`
(`B(z, r) ⊆ B(x_base, r_dom / (200 * 100000))`) satisfies perimeter almost-minimality. -/
theorem perim_almost_min_from_omega_bound {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x_base : Euc N} {r_dom A_el α_p : ℝ} {Ωp Ωm : Set (Euc N)}
    (hr_dom : 0 < r_dom) (hA_nn : 0 ≤ A_el) (hα_nn : 0 ≤ α_p)
    (hB_dom : Metric.ball x_base r_dom ⊆ Ω)
    (hΩp_open : IsOpen Ωp) (hΩm_open : IsOpen Ωm) (hΩ_disj : Disjoint Ωp Ωm)
    (hΩ_cov : Metric.ball x_base r_dom \ M.K = (Ωp ∪ Ωm) ∩ Metric.ball x_base r_dom)
    (hperim_eq : ∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball x_base r_dom →
      perimeter Ωp V = hausdorffEuc (N - 1) (M.K ∩ V))
    (hbil : ∀ x ∈ M.K ∩ Metric.ball x_base r_dom, ∀ R : ℝ, 0 < R → Metric.ball x R ⊆ Metric.ball x_base r_dom →
      Separates M.K x R ∧ 32 * betaK M.K x R ≤ 10 ^ (-8 : ℤ))
    (hω_bd : ∀ x ∈ M.K ∩ Metric.ball x_base (r_dom / 2), ∀ R : ℝ, 0 < R → R ≤ r_dom / 2 →
      omegaU M.u M.K Ω x R ≤ A_el * R ^ α_p)
    (hK_fin_dom : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x_base r_dom) < ⊤)
    (hΩ_dense : ∀ x ∈ M.K ∩ Metric.ball x_base (r_dom / 2), ∀ s : ℝ, 0 < s →
      (Ωp ∩ Metric.ball x s).Nonempty ∧ (Ωm ∩ Metric.ball x s).Nonempty)
    {z : Euc N} {r : ℝ} (hr : 0 < r)
    (hBz : Metric.ball z r ⊆ Metric.ball x_base (r_dom / (200 * 100000)))
    (F : Set (Euc N)) (hF_meas : MeasurableSet F)
    (hsymm_cl : closure (symmDiff F Ωp) ⊆ Metric.ball z r) :
    perimeter Ωp (Metric.ball z r) ≤
      perimeter F (Metric.ball z r) +
        ENNReal.ofReal ((CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) *
            A_el * (48 * 100000 * r) ^ α_p +
          h.val (32 * 100000 * r) * (32 * 100000 : ℝ) ^ (N - 1)) * r ^ (N - 1)) := by
  classical
  let _ := hα_nn
  have hBz_dom : Metric.ball z r ⊆ Metric.ball x_base r_dom :=
    hBz.trans (Metric.ball_subset_ball (by nlinarith))
  by_cases hK_empty : (M.K ∩ Metric.ball z r) = ∅
  · rw [hperim_eq (Metric.ball z r) Metric.isOpen_ball hBz_dom, hK_empty, measure_empty]
    exact zero_le
  by_cases hF_top : perimeter F (Metric.ball z r) = ⊤
  · rw [hF_top, top_add]; exact le_top
  have hF_fin_r : perimeter F (Metric.ball z r) < ⊤ := lt_top_iff_ne_top.mpr hF_top
  obtain ⟨x, hxK, hxz⟩ := Set.ne_empty_iff_nonempty.mp hK_empty
  -- Radius bound: r ≤ r_dom / (200 * 100000)
  have hr_le : r ≤ r_dom / (200 * 100000) := by
    by_contra hgt; push Not at hgt
    let ε := (r - r_dom / (200 * 100000)) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hre_pos : 0 < r - ε := by dsimp only [ε]; linarith
    let e0 : Euc N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hp1 : z + (r - ε) • e0 ∈ Metric.ball x_base (r_dom / (200 * 100000)) := hBz (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hre_pos, he0, mul_one]; linarith)
    have hp2 : z - (r - ε) • e0 ∈ Metric.ball x_base (r_dom / (200 * 100000)) := hBz (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hre_pos, he0, mul_one]; linarith)
    have hd1 : dist (z + (r - ε) • e0) x_base < r_dom / (200 * 100000) := Metric.mem_ball.mp hp1
    have hd2 : dist (z - (r - ε) • e0) x_base < r_dom / (200 * 100000) := Metric.mem_ball.mp hp2
    have hd12 : dist (z + (r - ε) • e0) (z - (r - ε) • e0) = 2 * (r - ε) := by
      rw [dist_eq_norm]
      have hre : (z + (r - ε) • e0) - (z - (r - ε) • e0) = (2 * (r - ε)) • e0 := by module
      rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0, mul_one]
    have htri := dist_triangle (z + (r - ε) • e0) x_base (z - (r - ε) • e0)
    rw [dist_comm x_base, hd12] at htri
    dsimp only [ε] at htri hd1 hd2; linarith
  set R : ℝ := 48 * 100000 * r
  set ρ_ext : ℝ := 32 * 100000 * r
  have hR_pos : 0 < R := by positivity
  have hρ_pos : 0 < ρ_ext := by positivity
  have hR_le : R ≤ r_dom / 4 := by dsimp only [R]; linarith
  have hx_dist : dist x x_base < r_dom / (200 * 100000) := Metric.mem_ball.mp (hBz hxz)
  have hx_half : x ∈ Metric.ball x_base (r_dom / 2) := by
    rw [Metric.mem_ball]; linarith
  have hBxR_half : Metric.ball x R ⊆ Metric.ball x_base (r_dom / 2) := fun y hy => by
    rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y x x_base]
  have hBxR_dom : Metric.ball x R ⊆ Metric.ball x_base r_dom :=
    hBxR_half.trans (Metric.ball_subset_ball (by linarith))
  have hBxρ_sub_R : Metric.ball x ρ_ext ⊆ Metric.ball x R := Metric.ball_subset_ball (by dsimp only [ρ_ext, R]; linarith)
  have hBxρ_dom : Metric.ball x ρ_ext ⊆ Metric.ball x_base r_dom := hBxρ_sub_R.trans hBxR_dom
  have hBz2_sub_Bx4 : Metric.ball z (2 * r) ⊆ Metric.ball x (4 * r) := fun y hy => by
    rw [Metric.mem_ball] at hy ⊢
    have : dist x z < r := Metric.mem_ball.mp hxz
    linarith [dist_triangle y z x, dist_comm x z]
  have hBz2_sub_ρ : Metric.ball z (2 * r) ⊆ Metric.ball x (9 * ρ_ext / 10) :=
    hBz2_sub_Bx4.trans (Metric.ball_subset_ball (by dsimp only [ρ_ext]; linarith))
  have hBz2_dom : Metric.ball z (2 * r) ⊆ Metric.ball x_base r_dom :=
    (hBz2_sub_ρ.trans (Metric.ball_subset_ball (by linarith))).trans hBxρ_dom
  -- Show perimeter F (B(z, 2r)) < ⊤ via afp00_perim_glue_open
  have hΩp_fin_2r : perimeter Ωp (Metric.ball z (2 * r)) < ⊤ := by
    rw [hperim_eq _ Metric.isOpen_ball hBz2_dom]
    exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBz2_dom)) hK_fin_dom
  have hF_eq_glue : (Ωp \ Metric.ball z r) ∪ (F ∩ Metric.ball z r) = F := by
    ext y; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    by_cases hy : y ∈ Metric.ball z r
    · simp [hy]
    · have hnot : y ∉ symmDiff F Ωp := fun h => hy (hsymm_cl (subset_closure h))
      simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hnot
      simp only [hy, not_false_eq_true, and_true, and_false, or_false]
      exact ⟨fun h => hnot.2 h, fun h => hnot.1 h⟩
  have hF_fin_2r : perimeter F (Metric.ball z (2 * r)) < ⊤ := by
    have hglue := ext.afp00_perim_glue_open Ωp F (Metric.ball z (2 * r)) (Metric.ball z r) ∅
      Metric.isOpen_ball Metric.isOpen_ball hΩp_open.measurableSet hF_meas hΩp_fin_2r
      (by rwa [inter_eq_right.mpr (Metric.ball_subset_ball (by linarith))]) (fun y ⟨⟨hyfr, _⟩, _⟩ => by
        have hy_not_cl : y ∉ closure (symmDiff F Ωp) := fun h => by
          have : y ∈ Metric.ball z r := hsymm_cl h
          rw [frontier_ball z (ne_of_gt hr)] at hyfr
          linarith [Metric.mem_ball.mp this, Metric.mem_sphere.mp hyfr]
        obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_not_cl
        refine ⟨δ, hδ, ?_⟩
        ext w; simp only [mem_inter_iff]
        constructor <;> rintro ⟨hw1, hw2⟩
        · refine ⟨?_, hw2⟩
          by_contra hnot
          exact hBδ hw2 (subset_closure (Or.inr ⟨hw1, hnot⟩))
        · refine ⟨?_, hw2⟩
          by_contra hnot
          exact hBδ hw2 (subset_closure (Or.inl ⟨hw1, hnot⟩)))
    rw [hF_eq_glue, empty_inter, empty_inter, measure_empty, add_zero,
      inter_eq_right.mpr (Metric.ball_subset_ball (by linarith))] at hglue
    have h1 : perimeter Ωp (Metric.ball z (2 * r) \ closure (Metric.ball z r)) < ⊤ := by
      rw [closure_ball z (ne_of_gt hr),
        hperim_eq _ (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall) (Set.sdiff_subset.trans hBz2_dom)]
      exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K (Set.sdiff_subset.trans hBz2_dom))) hK_fin_dom
    have h2 : hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ frontier (Metric.ball z r) ∩ Metric.ball z (2 * r)) < ⊤ := by
      have hsub : reducedBoundary Ωp ∩ frontier (Metric.ball z r) ∩ Metric.ball z (2 * r) ⊆
          reducedBoundary Ωp ∩ Metric.ball z (2 * r) := fun y hy => ⟨hy.1.1, hy.2⟩
      calc hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ frontier (Metric.ball z r) ∩ Metric.ball z (2 * r))
          ≤ hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ Metric.ball z (2 * r)) := measure_mono hsub
        _ = perimeter Ωp (Metric.ball z (2 * r)) :=
            (ext.afp00_degiorgi_perim Ωp _ Metric.isOpen_ball hΩp_open.measurableSet hΩp_fin_2r).symm
        _ < ⊤ := hΩp_fin_2r
    exact lt_of_le_of_lt hglue (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1, hF_fin_r⟩, h2⟩)
  -- Smooth approximation via mag12_smooth_approx
  have hK_fin_2r : hausdorffEuc (N - 1) (M.K ∩ Metric.ball z (2 * r)) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBz2_dom)) hK_fin_dom
  obtain ⟨s, F_j, hrs, hs2r, hK_sph0, hFj_spec, hFj_perim_lim, hFj_symm_lim⟩ :=
    ext.mag12_smooth_approx Ωp F M.K z r hr hΩp_open.measurableSet hF_meas
      (subset_closure.trans hsymm_cl) hF_fin_2r hK_fin_2r
  have hs_pos : 0 < s := lt_trans hr hrs
  have hBzs_sub_2r : Metric.ball z s ⊆ Metric.ball z (2 * r) := Metric.ball_subset_ball (le_of_lt hs2r)
  have hBzs_dom : Metric.ball z s ⊆ Metric.ball x_base r_dom := hBzs_sub_2r.trans hBz2_dom
  -- Equality of reduced boundaries on the annulus B(z, s) \ B(z, r)
  have hred_ann : reducedBoundary F ∩ (Metric.ball z s \ Metric.ball z r) =
      reducedBoundary Ωp ∩ (Metric.ball z s \ Metric.ball z r) := by
    ext y; simp only [mem_inter_iff, Set.mem_sdiff]
    constructor <;> rintro ⟨⟨ν, hν1, hν2⟩, hys, hyr⟩
    · refine ⟨⟨ν, hν1, ?_⟩, hys, hyr⟩
      have hy_not_cl : y ∉ closure (symmDiff F Ωp) := fun h => hyr (hsymm_cl h)
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_not_cl
      refine hν2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => ?_)
      have hset : symmDiff F { w : Euc N | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y t =
          symmDiff Ωp { w : Euc N | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y t := by
        ext w; simp only [mem_inter_iff, Set.mem_symmDiff]
        have hagree : w ∈ Metric.ball y t → (w ∈ F ↔ w ∈ Ωp) := fun hw => by
          have hwB : w ∈ Metric.ball y δ := Metric.ball_subset_ball (le_of_lt htδ) hw
          constructor <;> intro hmem <;> by_contra hnot
          · exact hBδ hwB (subset_closure (Or.inl ⟨hmem, hnot⟩))
          · exact hBδ hwB (subset_closure (Or.inr ⟨hmem, hnot⟩))
        by_cases hw : w ∈ Metric.ball y t <;> simp [hw, hagree]
      rw [hset]
    · refine ⟨⟨ν, hν1, ?_⟩, hys, hyr⟩
      have hy_not_cl : y ∉ closure (symmDiff F Ωp) := fun h => hyr (hsymm_cl h)
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_not_cl
      refine hν2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => ?_)
      have hset : symmDiff Ωp { w : Euc N | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y t =
          symmDiff F { w : Euc N | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y t := by
        ext w; simp only [mem_inter_iff, Set.mem_symmDiff]
        have hagree : w ∈ Metric.ball y t → (w ∈ F ↔ w ∈ Ωp) := fun hw => by
          have hwB : w ∈ Metric.ball y δ := Metric.ball_subset_ball (le_of_lt htδ) hw
          constructor <;> intro hmem <;> by_contra hnot
          · exact hBδ hwB (subset_closure (Or.inl ⟨hmem, hnot⟩))
          · exact hBδ hwB (subset_closure (Or.inr ⟨hmem, hnot⟩))
        by_cases hw : w ∈ Metric.ball y t <;> simp [hw, hagree]
      rw [hset]
  have hperim_mono : ∀ Q U₁ U₂ : Set (Euc N), MeasurableSet Q → IsOpen U₁ → IsOpen U₂ → U₁ ⊆ U₂ →
      perimeter Q U₁ ≤ perimeter Q U₂ := fun Q U₁ U₂ hQm hU₁ hU₂ hsub => by
    unfold perimeter
    refine iSup_le fun φ => iSup_le fun hφ => ?_
    have hφ' : IsUnitDivTest U₂ φ := ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hsub, hφ.2.2.2⟩
    have hdiv0 : ∀ y ∉ U₁, divVec φ y = 0 := fun y hy => by
      have hnot : y ∉ tsupport φ := fun h => hy (hφ.2.2.1 h)
      have hf0 : fderiv ℝ φ y = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc N) y).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
          fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
      simp [divVec, hf0]
    have heq : (∫ y in Q ∩ U₁, divVec φ y) = ∫ y in Q ∩ U₂, divVec φ y := by
      rw [← integral_indicator (hQm.inter hU₁.measurableSet), ← integral_indicator (hQm.inter hU₂.measurableSet)]
      congr 1; ext y
      simp only [Set.indicator, mem_inter_iff]
      by_cases hy1 : y ∈ U₁
      · simp [hy1, hsub hy1]
      · simp [hy1, hdiv0 y hy1]
    rw [heq]; exact le_iSup₂_of_le φ hφ' le_rfl
  have hF_fin_s : perimeter F (Metric.ball z s) < ⊤ :=
    lt_of_le_of_lt (hperim_mono F _ _ hF_meas Metric.isOpen_ball Metric.isOpen_ball hBzs_sub_2r) hF_fin_2r
  have hΩp_fin_s : perimeter Ωp (Metric.ball z s) < ⊤ :=
    lt_of_le_of_lt (hperim_mono Ωp _ _ hΩp_open.measurableSet Metric.isOpen_ball Metric.isOpen_ball hBzs_sub_2r) hΩp_fin_2r
  have hΩp_fin_r : perimeter Ωp (Metric.ball z r) < ⊤ :=
    lt_of_le_of_lt (hperim_mono Ωp _ _ hΩp_open.measurableSet Metric.isOpen_ball Metric.isOpen_ball (Metric.ball_subset_ball (le_of_lt hrs))) hΩp_fin_s
  have hperim_split : ∀ Q : Set (Euc N), MeasurableSet Q → perimeter Q (Metric.ball z s) < ⊤ →
      perimeter Q (Metric.ball z s) =
        perimeter Q (Metric.ball z r) + hausdorffEuc (N - 1) (reducedBoundary Q ∩ (Metric.ball z s \ Metric.ball z r)) := by
    intro Q hQm hQfin
    have hQfin_r : perimeter Q (Metric.ball z r) < ⊤ :=
      lt_of_le_of_lt (hperim_mono Q _ _ hQm Metric.isOpen_ball Metric.isOpen_ball (Metric.ball_subset_ball (le_of_lt hrs))) hQfin
    rw [ext.afp00_degiorgi_perim Q _ Metric.isOpen_ball hQm hQfin,
      ext.afp00_degiorgi_perim Q _ Metric.isOpen_ball hQm hQfin_r]
    have hsplit2 := (measure_inter_add_sdiff (μ := hausdorffEuc (N - 1))
      (reducedBoundary Q ∩ Metric.ball z s) (measurableSet_ball (x := z) (ε := r))).symm
    have hlhs : (reducedBoundary Q ∩ Metric.ball z s) ∩ Metric.ball z r = reducedBoundary Q ∩ Metric.ball z r := by
      rw [inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball (le_of_lt hrs))]
    have hrhs : (reducedBoundary Q ∩ Metric.ball z s) \ Metric.ball z r =
        reducedBoundary Q ∩ (Metric.ball z s \ Metric.ball z r) := by
      ext y; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
    rw [hlhs, hrhs] at hsplit2
    exact hsplit2
  -- Build LL23 extensions v_pos, v_neg on B(x, R) with ρ_ext and δ₁(w) = max (8 U r - ‖w - x‖) 0
  have hbil_R := hbil x ⟨hxK, Metric.ball_subset_ball (by linarith) hx_half⟩ R hR_pos hBxR_dom
  obtain ⟨ν_x, hsep_x⟩ := hbil_R.1
  have hK_cl_R : IsRelClosedIn (M.K ∩ Metric.ball x R) (Metric.ball x R) := by
    obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
    refine ⟨inter_subset_right, FK, hFK, ?_⟩
    rw [hKF, inter_assoc, inter_eq_right.mpr (hBxR_dom.trans hB_dom)]
  -- Apply lemma_6_3_bilat to E_R := M.K ∩ B(x, R) on any ball B(w, t) ⊆ B(x, R)
  set E_R := M.K ∩ Metric.ball x R
  have hβK_eq_sub : ∀ w t, Metric.ball w t ⊆ Metric.ball x R → betaK E_R w t = betaK M.K w t := by
    intro w t hsub
    have hdir : ∀ u, betaKDir E_R w t u = betaKDir M.K w t u := fun u => by
      unfold betaKDir; dsimp only [E_R]
      rw [inter_assoc, inter_eq_right.mpr hsub]
    unfold betaK; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
  have hsep_eq_sub : ∀ w t, Metric.ball w t ⊆ Metric.ball x R → (Separates E_R w t ↔ Separates M.K w t) := by
    intro w t hsub
    have hdir : ∀ u, betaKDir E_R w t u = betaKDir M.K w t u := fun u => by
      unfold betaKDir; dsimp only [E_R]; rw [inter_assoc, inter_eq_right.mpr hsub]
    have hbeta := hβK_eq_sub w t hsub
    have hsdiff : Metric.ball w t \ E_R = Metric.ball w t \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_R, mem_inter_iff]
      constructor
      · rintro ⟨hy, hnot⟩; exact ⟨hy, fun hyK => hnot ⟨hyK, hsub hy⟩⟩
      · rintro ⟨hy, hnot⟩; exact ⟨hy, fun h => hnot h.1⟩
    constructor <;> (rintro ⟨u, ⟨h1, h2⟩, h3, h4⟩; exact ⟨u, ⟨h1, by simpa [hdir, hbeta] using h2⟩,
      by simpa [hbeta] using h3, by simpa [hbeta, hsdiff] using h4⟩)
  have hK_sep_inter : SeparatesWith E_R x R ν_x := by
    have hdir : ∀ u, betaKDir E_R x R u = betaKDir M.K x R u := fun u => by
      unfold betaKDir; dsimp only [E_R]; rw [inter_assoc, inter_self]
    have hbeta : betaK E_R x R = betaK M.K x R := hβK_eq_sub x R subset_rfl
    have hsdiff : Metric.ball x R \ E_R = Metric.ball x R \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_R, mem_inter_iff]; tauto
    exact ⟨⟨hsep_x.1.1, by rw [hdir, hbeta]; exact hsep_x.1.2⟩,
      by rw [hbeta]; exact hsep_x.2.1, by rw [hbeta, hsdiff]; exact hsep_x.2.2⟩
  have hβbil_le : ∀ w ∈ E_R, ∀ t : ℝ, 0 < t → Metric.ball w t ⊆ Metric.ball x R →
      betaBil E_R w t ≤ 4 * betaK M.K w t := fun w hw t ht hsub => by
    have hbil_wt := hbil w ⟨hw.1, hBxR_dom hw.2⟩ t ht (hsub.trans hBxR_dom)
    have hsep_wt : Separates E_R w t := (hsep_eq_sub w t hsub).mpr hbil_wt.1
    have h1 := lemma_6_3_bilat_sep hN ht hw hsep_wt
    have hβ_nn : 0 ≤ betaK M.K w t := betaK_nonneg hN ht hw.1
    rw [hβK_eq_sub w t hsub] at h1
    linarith
  -- Apply ll23_extension_lemma on B(x, R) with ρ_ext and δ ≡ 0 (for 2-component exhaustion)
  -- and with δ₁(w) = max (8 * 100000 * r - ‖w - x‖) 0 (for vp, vm extensions!)
  have hu_ld : InLD M.u (Metric.ball x R \ E_R) := by
    have hsub_open : Metric.ball x R \ E_R ⊆ Ω \ M.K := fun y ⟨hyB, hyE⟩ =>
      ⟨hB_dom (hBxR_dom hyB), fun hyK => hyE ⟨hyK, hyB⟩⟩
    have hopen_ER : IsOpen (Metric.ball x R \ E_R) := by
      obtain ⟨_, FE, hFE, hEF⟩ := hK_cl_R
      have : Metric.ball x R \ E_R = Metric.ball x R \ FE := by rw [hEF]; ext y; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
      rw [this]; exact Metric.isOpen_ball.sdiff hFE
    have hw12 : InW12Loc M.u (Metric.ball x R \ E_R) := by
      obtain ⟨G, hG, hG_L2⟩ := M.hu_w12
      refine ⟨G, ⟨hG.1.mono_set hsub_open, fun i j => (hG.2.1 i j).mono_set hsub_open,
        fun φ hφ i j => ?_⟩, fun K hK hKsub => hG_L2 K hK (hKsub.trans hsub_open)⟩
      have htest : IsSmoothTestFun (Ω \ M.K) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub_open⟩
      have hdiv0 : ∀ y ∉ Metric.ball x R \ E_R, fderiv ℝ φ y = 0 := fun y hy =>
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hy (hφ.2.2 h)))
            fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
      have hφ0 : ∀ y ∉ Metric.ball x R \ E_R, φ y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hy (hφ.2.2 h)
      have hL : (∫ y in Metric.ball x R \ E_R, M.u y i * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
          ∫ y in Ω \ M.K, M.u y i * fderiv ℝ φ y (EuclideanSpace.single j 1) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x R \ E_R) (fun y hy => by simp [hdiv0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K) (fun y hy => by simp [hdiv0 y (fun h => hy (hsub_open h))])]
      have hR : (∫ y in Metric.ball x R \ E_R, G y i j * φ y) = ∫ y in Ω \ M.K, G y i j * φ y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x R \ E_R) (fun y hy => by simp [hφ0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K) (fun y hy => by simp [hφ0 y (fun h => hy (hsub_open h))])]
      rw [hL, hR]; exact hG.2.2 φ htest i j
    have hint_R : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y)) (Metric.ball x R \ M.K) volume := by
      have hcl_sub : closure (Metric.ball x R) ⊆ Ω := fun y hy => hB_dom (by
        rw [Metric.mem_ball]
        have h1 : dist y x ≤ R := Metric.mem_closedBall.mp (closure_ball_subset_closedBall hy)
        linarith [dist_triangle y x x_base])
      exact (M.hloc_fin (Metric.ball x R) Metric.isOpen_ball hcl_sub
        (isCompact_closedBall x R |>.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)).1
    have hwg := weakGrad_eq_ae_on_open hopen_ER subset_rfl hsub_open hw12 M.hu_w12
      (ae_of_all _ fun _ => rfl)
    have hsdiff_eq : Metric.ball x R \ E_R = Metric.ball x R \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_R, mem_inter_iff]; tauto
    refine ⟨hw12, ?_⟩
    rw [hsdiff_eq]
    refine hint_R.congr_fun_ae ?_
    rw [← hsdiff_eq]
    filter_upwards [hwg] with y hy
    simp [symGrad, hy]
  have h8bil_R : 8 * betaBil E_R x R ≤ 10 ^ (-8 : ℤ) := by
    have h1 := hβbil_le x ⟨hxK, Metric.mem_ball_self hR_pos⟩ R hR_pos subset_rfl
    linarith [hbil_R.2]
  have hgeom0 : IsGeometricFunction E_R x R ρ_ext (10 ^ (-8 : ℤ)) (fun _ => 0) := by
    refine ⟨(LipschitzWith.const 0).weaken zero_le_one, fun w _ => ⟨le_rfl, by positivity⟩, fun w hw t ht0 ht4 => ?_⟩
    have hBwt : Metric.ball w t ⊆ Metric.ball x R := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢
      have hwρ : dist w x ≤ ρ_ext := Metric.mem_closedBall.mp hw.2
      dsimp only [ρ_ext, R] at hwρ ht4 ⊢; linarith [dist_triangle y w x]
    have h1 := hβbil_le w hw.1 t ht0 hBwt
    have h2 := (hbil w ⟨hw.1.1, hBxR_dom hw.1.2⟩ t ht0 (hBwt.trans hBxR_dom)).2
    have h10 : (0 : ℝ) ≤ 10 ^ (-8 : ℤ) := by positivity
    linarith
  have hll0 := (ext.ll23_extension_lemma E_R x ν_x R ρ_ext (10 ^ (-8 : ℤ)) (fun _ => 0) M.u
    hR_pos (by dsimp only [ρ_ext, R]; linarith) (by dsimp only [ρ_ext, R]; linarith)
    (by positivity) le_rfl hK_cl_R ⟨hxK, Metric.mem_ball_self hR_pos⟩ hK_sep_inter h8bil_R hgeom0 hu_ld).1
  set Ωpx := polarCompPos E_R x R ν_x
  set Ωmx := polarCompNeg E_R x R ν_x
  have hρ_exhaust : Metric.ball x ρ_ext \ M.K = (Ωpx ∪ Ωmx) ∩ Metric.ball x ρ_ext := by
    ext y; simp only [Set.mem_sdiff, mem_inter_iff, mem_union]
    constructor
    · rintro ⟨hyρ, hyK⟩
      have hy_not_in : y ∉ (⋃ w ∈ E_R ∩ closedBall x ρ_ext, Metric.ball w (2 * (0 : ℝ))) := by
        simp [Metric.ball_zero]
      have hy_not_sdiff : y ∉ Metric.ball x ρ_ext \ (E_R ∪ Ωpx ∪ Ωmx) := fun h => hy_not_in (hll0 h)
      have hy_in : y ∈ E_R ∪ Ωpx ∪ Ωmx := by
        by_contra hnot; exact hy_not_sdiff ⟨hyρ, hnot⟩
      rcases hy_in with (hyE | hyp) | hym
      · exact absurd hyE.1 hyK
      · exact ⟨Or.inl hyp, hyρ⟩
      · exact ⟨Or.inr hym, hyρ⟩
    · rintro ⟨hyp | hym, hyρ⟩
      · exact ⟨hyρ, fun hyK => (connectedComponentIn_subset _ _ hyp).2 ⟨hyK, hBxρ_sub_R hyρ⟩⟩
      · exact ⟨hyρ, fun hyK => (connectedComponentIn_subset _ _ hym).2 ⟨hyK, hBxρ_sub_R hyρ⟩⟩
  -- Identify (Ωpx, Ωmx) with (Ωp, Ωm) on B(x, ρ_ext)
  have hopen_ER : IsOpen (Metric.ball x R \ E_R) := by
    obtain ⟨_, FE, hFE, hEF⟩ := hK_cl_R
    have : Metric.ball x R \ E_R = Metric.ball x R \ FE := by rw [hEF]; ext y; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [this]; exact Metric.isOpen_ball.sdiff hFE
  have hΩpx_open : IsOpen Ωpx := hopen_ER.connectedComponentIn
  have hΩmx_open : IsOpen Ωmx := hopen_ER.connectedComponentIn
  have hΩpx_sub_dom : Ωpx ⊆ Ωp ∪ Ωm := fun y hy => by
    have h1 := connectedComponentIn_subset _ _ hy
    have h2 : y ∈ Metric.ball x_base r_dom \ M.K := ⟨hBxR_dom h1.1, fun h => h1.2 ⟨h, h1.1⟩⟩
    rw [hΩ_cov] at h2; exact h2.1
  have hΩmx_sub_dom : Ωmx ⊆ Ωp ∪ Ωm := fun y hy => by
    have h1 := connectedComponentIn_subset _ _ hy
    have h2 : y ∈ Metric.ball x_base r_dom \ M.K := ⟨hBxR_dom h1.1, fun h => h1.2 ⟨h, h1.1⟩⟩
    rw [hΩ_cov] at h2; exact h2.1
  have hΩpx_conn : IsConnected Ωpx := by
    have hβR : betaK E_R x R ≤ 1 / 2 := hK_sep_inter.2.1
    have hpt_in : x + (((1 + betaK E_R x R) / 2) * R) • ν_x ∈ Metric.ball x R \ E_R := by
      have hν_norm : ‖ν_x‖ = 1 := by simpa [Metric.mem_sphere] using hK_sep_inter.1.1
      have hβ_nn : 0 ≤ betaK E_R x R := betaK_nonneg hN hR_pos ⟨hxK, Metric.mem_ball_self hR_pos⟩
      have hB : x + (((1 + betaK E_R x R) / 2) * R) • ν_x ∈ Metric.ball x R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), hν_norm, mul_one]; nlinarith
      refine ⟨hB, fun hE => ?_⟩
      have hdot : inner ℝ ((x + (((1 + betaK E_R x R) / 2) * R) • ν_x) - x) ν_x = ((1 + betaK E_R x R) / 2) * R := by
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]; ring
      have heq := hK_sep_inter.1.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x) ν_x|) '' (E_R ∩ Metric.ball x R)) := by
        refine ⟨R, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        calc |inner ℝ (y - x) ν_x| ≤ ‖y - x‖ * ‖ν_x‖ := abs_real_inner_le_norm _ _
          _ ≤ R := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      have hle := le_csSup hbdd ⟨_, ⟨hE, hB⟩, rfl⟩
      dsimp only at hle; rw [hdot, abs_of_pos (by positivity)] at hle
      have hsup : sSup ((fun y : Euc N => |inner ℝ (y - x) ν_x|) '' (E_R ∩ Metric.ball x R)) = betaK E_R x R * R := by
        rw [← heq]; field_simp [ne_of_gt hR_pos]
      nlinarith
    exact ⟨⟨_, mem_connectedComponentIn hpt_in⟩, isPreconnected_connectedComponentIn⟩
  have hΩmx_conn : IsConnected Ωmx := by
    have hβR : betaK E_R x R ≤ 1 / 2 := hK_sep_inter.2.1
    have hpt_in : x - (((1 + betaK E_R x R) / 2) * R) • ν_x ∈ Metric.ball x R \ E_R := by
      have hν_norm : ‖ν_x‖ = 1 := by simpa [Metric.mem_sphere] using hK_sep_inter.1.1
      have hβ_nn : 0 ≤ betaK E_R x R := betaK_nonneg hN hR_pos ⟨hxK, Metric.mem_ball_self hR_pos⟩
      have hB : x - (((1 + betaK E_R x R) / 2) * R) • ν_x ∈ Metric.ball x R := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), hν_norm, mul_one]; nlinarith
      refine ⟨hB, fun hE => ?_⟩
      have hdot : inner ℝ ((x - (((1 + betaK E_R x R) / 2) * R) • ν_x) - x) ν_x = -(((1 + betaK E_R x R) / 2) * R) := by
        rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]; ring
      have heq := hK_sep_inter.1.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x) ν_x|) '' (E_R ∩ Metric.ball x R)) := by
        refine ⟨R, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        calc |inner ℝ (y - x) ν_x| ≤ ‖y - x‖ * ‖ν_x‖ := abs_real_inner_le_norm _ _
          _ ≤ R := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      have hle := le_csSup hbdd ⟨_, ⟨hE, hB⟩, rfl⟩
      dsimp only at hle; rw [hdot, abs_neg, abs_of_pos (by positivity)] at hle
      have hsup : sSup ((fun y : Euc N => |inner ℝ (y - x) ν_x|) '' (E_R ∩ Metric.ball x R)) = betaK E_R x R * R := by
        rw [← heq]; field_simp [ne_of_gt hR_pos]
      nlinarith
    exact ⟨⟨_, mem_connectedComponentIn hpt_in⟩, isPreconnected_connectedComponentIn⟩
  have hpx_side : Ωpx ⊆ Ωp ∨ Ωpx ⊆ Ωm := by
    by_contra h; push Not at h
    obtain ⟨y₁, hy1_px, hy1_np⟩ := Set.not_subset.mp h.1
    obtain ⟨y₂, hy2_px, hy2_nm⟩ := Set.not_subset.mp h.2
    have hy1_m : y₁ ∈ Ωm := (hΩpx_sub_dom hy1_px).resolve_left hy1_np
    have hy2_p : y₂ ∈ Ωp := (hΩpx_sub_dom hy2_px).resolve_right hy2_nm
    obtain ⟨w, _, hwp, hwm⟩ := hΩpx_conn.2 Ωp Ωm hΩp_open hΩm_open hΩpx_sub_dom ⟨y₂, hy2_px, hy2_p⟩ ⟨y₁, hy1_px, hy1_m⟩
    exact Set.disjoint_left.mp hΩ_disj hwp hwm
  have hmx_side : Ωmx ⊆ Ωp ∨ Ωmx ⊆ Ωm := by
    by_contra h; push Not at h
    obtain ⟨y₁, hy1_mx, hy1_np⟩ := Set.not_subset.mp h.1
    obtain ⟨y₂, hy2_mx, hy2_nm⟩ := Set.not_subset.mp h.2
    have hy1_m : y₁ ∈ Ωm := (hΩmx_sub_dom hy1_mx).resolve_left hy1_np
    have hy2_p : y₂ ∈ Ωp := (hΩmx_sub_dom hy2_mx).resolve_right hy2_nm
    obtain ⟨w, _, hwp, hwm⟩ := hΩmx_conn.2 Ωp Ωm hΩp_open hΩm_open hΩmx_sub_dom ⟨y₂, hy2_mx, hy2_p⟩ ⟨y₁, hy1_mx, hy1_m⟩
    exact Set.disjoint_left.mp hΩ_disj hwp hwm
  have hne_same : ¬ (Ωpx ⊆ Ωp ∧ Ωmx ⊆ Ωp) ∧ ¬ (Ωpx ⊆ Ωm ∧ Ωmx ⊆ Ωm) := by
    have hd := hΩ_dense x ⟨hxK, hx_half⟩ ρ_ext hρ_pos
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · obtain ⟨y, hyΩm, hyρ⟩ := hd.2
      have hy_sdiff : y ∈ Metric.ball x ρ_ext \ M.K := by
        refine ⟨hyρ, fun hyK => ?_⟩
        have hmem : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x_base r_dom := ⟨Or.inr hyΩm, hBxρ_dom hyρ⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hyK
      rw [hρ_exhaust] at hy_sdiff
      have hyΩp : y ∈ Ωp := hy_sdiff.1.elim (fun h => h1 h) (fun h => h2 h)
      exact Set.disjoint_left.mp hΩ_disj hyΩp hyΩm
    · obtain ⟨y, hyΩp, hyρ⟩ := hd.1
      have hy_sdiff : y ∈ Metric.ball x ρ_ext \ M.K := by
        refine ⟨hyρ, fun hyK => ?_⟩
        have hmem : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x_base r_dom := ⟨Or.inl hyΩp, hBxρ_dom hyρ⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hyK
      rw [hρ_exhaust] at hy_sdiff
      have hyΩm : y ∈ Ωm := hy_sdiff.1.elim (fun h => h1 h) (fun h => h2 h)
      exact Set.disjoint_left.mp hΩ_disj hyΩp hyΩm
  -- Apply ll23_extension_lemma with δ₁(w) = max (8 * 100000 * r - ‖w - x‖) 0
  let δ₁ : Euc N → ℝ := fun w => max (8 * 100000 * r - dist w x) 0
  have hδ₁_lip : LipschitzWith 1 δ₁ := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have h1 : |max (8 * 100000 * r - dist w₁ x) 0 - max (8 * 100000 * r - dist w₂ x) 0| ≤
        |(8 * 100000 * r - dist w₁ x) - (8 * 100000 * r - dist w₂ x)| := abs_max_sub_max_le_abs _ _ 0
    have h2 : |(8 * 100000 * r - dist w₁ x) - (8 * 100000 * r - dist w₂ x)| = |dist w₂ x - dist w₁ x| := by
      congr 1; ring
    rw [h2] at h1
    exact le_trans h1 (by rw [dist_comm w₁ w₂]; exact abs_dist_sub_le w₂ w₁ x)
  have hgeom1 : IsGeometricFunction E_R x R ρ_ext (10 ^ (-8 : ℤ)) δ₁ := by
    refine ⟨hδ₁_lip, fun w _ => ⟨le_max_right _ _, max_le (by dsimp only [R]; linarith [dist_nonneg (x := w) (y := x)]) (by positivity)⟩,
      fun w hw t htδ ht4 => ?_⟩
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) htδ
    have hBwt : Metric.ball w t ⊆ Metric.ball x R := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢
      have hwρ : dist w x ≤ ρ_ext := Metric.mem_closedBall.mp hw.2
      dsimp only [ρ_ext, R] at hwρ ht4 ⊢; linarith [dist_triangle y w x]
    have h1 := hβbil_le w hw.1 t ht0 hBwt
    have h2 := (hbil w ⟨hw.1.1, hBxR_dom hw.1.2⟩ t ht0 (hBwt.trans hBxR_dom)).2
    have h10 : (0 : ℝ) ≤ 10 ^ (-8 : ℤ) := by positivity
    linarith
  have hll1 := (ext.ll23_extension_lemma E_R x ν_x R ρ_ext (10 ^ (-8 : ℤ)) δ₁ M.u
    hR_pos (by dsimp only [ρ_ext, R]; linarith) (by dsimp only [ρ_ext, R]; linarith)
    (by positivity) le_rfl hK_cl_R ⟨hxK, Metric.mem_ball_self hR_pos⟩ hK_sep_inter h8bil_R hgeom1 hu_ld).2
  set W := geomTube E_R x ρ_ext δ₁
  set W10 := geomTube10 E_R x ρ_ext δ₁
  set Z := geomWall E_R x ρ_ext δ₁
  have hZ_empty : Z = ∅ := by
    ext y; simp only [Z, geomWall, mem_iUnion, mem_empty_iff_false, iff_false]
    rintro ⟨w, ⟨_, hwρ⟩, ⟨q, hqB, hqS⟩, _⟩
    have hδ_le : δ₁ w ≤ 8 * 100000 * r := max_le (by linarith [dist_nonneg (x := w) (y := x)]) (by positivity)
    have hq_dist : dist q x = ρ_ext := Metric.mem_sphere.mp hqS
    have hqw : dist q w < 50 * (δ₁ w / 100000) := Metric.mem_ball.mp hqB
    have hwx : 8 * 100000 * r < dist w x := by
      have := dist_triangle q w x; dsimp only [ρ_ext] at hq_dist; linarith
    have hδ0 : δ₁ w = 0 := max_eq_right (by linarith)
    rw [hδ0] at hqw; linarith [dist_nonneg (x := q) (y := w)]
  have hBz2_sub_W : Metric.ball z (2 * r) ⊆ W := fun y hy => by
    refine mem_iUnion₂.mpr ⟨x, ⟨⟨hxK, Metric.mem_ball_self hR_pos⟩, Metric.mem_closedBall_self (le_of_lt hρ_pos)⟩, ?_⟩
    have hδx : δ₁ x = 8 * 100000 * r := by simp [δ₁, le_of_lt hr]
    rw [hδx, Metric.mem_ball]
    have h1 : dist y x < 4 * r := Metric.mem_ball.mp (hBz2_sub_Bx4 hy)
    linarith
  have hW10_sub : W10 ⊆ Metric.ball x (9 * ρ_ext / 10) := fun y hy => by
    obtain ⟨w, _, hyB⟩ := mem_iUnion₂.mp hy
    have hδ_le : δ₁ w ≤ 8 * 100000 * r := max_le (by linarith [dist_nonneg (x := w) (y := x)]) (by positivity)
    have hpos : 0 < δ₁ w := by
      by_contra hle; push Not at hle
      have : dist y w < 10 * (δ₁ w / 100000) := Metric.mem_ball.mp hyB
      linarith [dist_nonneg (x := y) (y := w)]
    have hwx : dist w x < 8 * 100000 * r := by
      by_contra hge; push Not at hge
      have : δ₁ w = 0 := max_eq_right (by linarith); linarith
    rw [Metric.mem_ball] at hyB ⊢
    dsimp only [ρ_ext]; linarith [dist_triangle y w x]
  obtain ⟨vp_raw, vm_raw, hvp_w12, hvm_w12, hvp_eq, hvm_eq, hvp_int, hvm_int, hvpvm_bd, _⟩ := hll1
  simp only [hZ_empty, union_empty, Set.sdiff_empty] at hvp_eq hvm_eq hvp_int hvm_int hvpvm_bd
  -- Orient (v_pos, v_neg) to match (Ωp, Ωm)
  have hpair_orient : (Ωpx ⊆ Ωp ∧ Ωmx ⊆ Ωm) ∨ (Ωpx ⊆ Ωm ∧ Ωmx ⊆ Ωp) := by
    rcases hpx_side with hp1 | hp2 <;> rcases hmx_side with hm1 | hm2
    · exact absurd ⟨hp1, hm1⟩ hne_same.1
    · exact Or.inl ⟨hp1, hm2⟩
    · exact Or.inr ⟨hp2, hm1⟩
    · exact absurd ⟨hp2, hm2⟩ hne_same.2
  -- Extract oriented (v_pos, v_neg) and (Ωp_x, Ωm_x) matching Ωp and Ωm!
  have horient : ∃ (Ωp_x Ωm_x : Set (Euc N)) (v_pos v_neg : Euc N → Euc N),
      IsOpen Ωp_x ∧ IsOpen Ωm_x ∧
      Ωp_x ⊆ Ωp ∧ Ωm_x ⊆ Ωm ∧
      Metric.ball x ρ_ext \ M.K = (Ωp_x ∪ Ωm_x) ∩ Metric.ball x ρ_ext ∧
      InW12Loc v_pos (Ωp_x ∪ W) ∧ InW12Loc v_neg (Ωm_x ∪ W) ∧
      (∀ᵐ y ∂(volume.restrict (Ωp_x \ W10)), v_pos y = M.u y) ∧
      (∀ᵐ y ∂(volume.restrict (Ωm_x \ W10)), v_neg y = M.u y) ∧
      IntegrableOn (fun y => frobNormSq (symGrad v_pos (Ωp_x ∪ W) y)) (Ωp_x ∪ W) volume ∧
      IntegrableOn (fun y => frobNormSq (symGrad v_neg (Ωm_x ∪ W) y)) (Ωm_x ∪ W) volume ∧
      (∫ y in Ωp_x ∪ W, frobNormSq (symGrad v_pos (Ωp_x ∪ W) y)) +
      (∫ y in Ωm_x ∪ W, frobNormSq (symGrad v_neg (Ωm_x ∪ W) y)) ≤
        ext.C_LL_ext * ∫ y in Metric.ball x R \ E_R, frobNormSq (symGrad M.u (Metric.ball x R \ E_R) y) := by
    rcases hpair_orient with ⟨hp, hm⟩ | ⟨hp, hm⟩
    · exact ⟨Ωpx, Ωmx, vp_raw, vm_raw, hΩpx_open, hΩmx_open, hp, hm, hρ_exhaust, hvp_w12, hvm_w12, hvp_eq, hvm_eq, hvp_int, hvm_int, hvpvm_bd⟩
    · exact ⟨Ωmx, Ωpx, vm_raw, vp_raw, hΩmx_open, hΩpx_open, hm, hp, by rwa [union_comm], hvm_w12, hvp_w12, hvm_eq, hvp_eq, hvm_int, hvp_int,
        by linarith [hvpvm_bd]⟩
  obtain ⟨Ωp_x, Ωm_x, v_pos, v_neg, hΩpx_open2, hΩmx_open2, hΩpx_p, hΩmx_m, hρ_ex2, hvpos_w12, hvneg_w12,
    hvpos_eq, hvneg_eq, hvpos_int, hvneg_int, hv_en_bd⟩ := horient
  have hΩpx_eq : Ωp_x ∩ Metric.ball x ρ_ext = Ωp ∩ Metric.ball x ρ_ext := by
    ext y; simp only [mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hΩpx_p h1, h2⟩
    · rintro ⟨hyΩp, hyρ⟩
      have hy_sdiff : y ∈ Metric.ball x ρ_ext \ M.K := by
        refine ⟨hyρ, fun hyK => ?_⟩
        have hmem : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x_base r_dom := ⟨Or.inl hyΩp, hBxρ_dom hyρ⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hyK
      rw [hρ_ex2] at hy_sdiff
      exact ⟨hy_sdiff.1.resolve_right (fun h => Set.disjoint_left.mp hΩ_disj hyΩp (hΩmx_m h)), hyρ⟩
  have hΩmx_eq : Ωm_x ∩ Metric.ball x ρ_ext = Ωm ∩ Metric.ball x ρ_ext := by
    ext y; simp only [mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hΩmx_m h1, h2⟩
    · rintro ⟨hyΩm, hyρ⟩
      have hy_sdiff : y ∈ Metric.ball x ρ_ext \ M.K := by
        refine ⟨hyρ, fun hyK => ?_⟩
        have hmem : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x_base r_dom := ⟨Or.inr hyΩm, hBxρ_dom hyρ⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hyK
      rw [hρ_ex2] at hy_sdiff
      exact ⟨hy_sdiff.1.resolve_left (fun h => Set.disjoint_left.mp hΩ_disj (hΩpx_p h) hyΩm), hyρ⟩
  -- Energy upper bound in terms of A_el
  have hE_loc_sym : (∫ y in Metric.ball x R \ E_R, frobNormSq (symGrad M.u (Metric.ball x R \ E_R) y)) =
      omegaU M.u M.K Ω x R * R ^ (N - 1) := by
    have hsub_open : Metric.ball x R \ E_R ⊆ Ω \ M.K := fun y ⟨hyB, hyE⟩ =>
      ⟨hB_dom (hBxR_dom hyB), fun hyK => hyE ⟨hyK, hyB⟩⟩
    have hwg := weakGrad_eq_ae_on_open hopen_ER subset_rfl hsub_open hu_ld.1 M.hu_w12
      (ae_of_all _ fun _ => rfl)
    have hsdiff_eq : Metric.ball x R \ E_R = Metric.ball x R \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_R, mem_inter_iff]; tauto
    have hint_eq : (∫ y in Metric.ball x R \ E_R, frobNormSq (symGrad M.u (Metric.ball x R \ E_R) y)) =
        ∫ y in Metric.ball x R \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
      rw [← hsdiff_eq]
      refine integral_congr_ae ?_
      filter_upwards [hwg] with y hy; simp [symGrad, hy]
    rw [hint_eq]; unfold omegaU
    have hpow : R ^ (1 - (N : ℤ)) = (R ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow]; field_simp [ne_of_gt (pow_pos hR_pos (N - 1))]
  have hωR_le : omegaU M.u M.K Ω x R ≤ A_el * R ^ α_p :=
    hω_bd x ⟨hxK, hx_half⟩ R hR_pos (by linarith)
  have hE_en_le : ext.C_LL_ext * ∫ y in Metric.ball x R \ E_R, frobNormSq (symGrad M.u (Metric.ball x R \ E_R) y) ≤
      ext.C_LL_ext * (A_el * R ^ α_p * R ^ (N - 1)) := by
    rw [hE_loc_sym]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hωR_le (pow_nonneg (le_of_lt hR_pos) _))
      (by linarith [ext.hC_LL_ext])
  -- Establish E_ρ := M.K ∩ B(x, ρ_ext) is a minimal separating extension of M.K in B(x, ρ_ext) with η = 0
  set E_ρ := M.K ∩ Metric.ball x ρ_ext
  have hbil_ρ := hbil x ⟨hxK, hBxR_dom (Metric.mem_ball_self hR_pos)⟩ ρ_ext hρ_pos hBxρ_dom
  have hβρ_half : betaK M.K x ρ_ext ≤ 1 / 2 := by
    have h10 : (10 : ℝ) ^ (-8 : ℤ) ≤ 1 := by norm_num
    linarith [hbil_ρ.2]
  have hEρ_min : IsMinSepExt M.K E_ρ x ρ_ext := by
    obtain ⟨ν_ρ, hsep_ρ⟩ := hbil_ρ.1
    have hEρ_cl : IsRelClosedIn E_ρ (Metric.ball x ρ_ext) := by
      obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
      refine ⟨inter_subset_right, FK, hFK, ?_⟩
      dsimp only [E_ρ]
      rw [hKF, inter_assoc, inter_eq_right.mpr (hBxρ_dom.trans hB_dom)]
    have hEρ_coral : IsCoral E_ρ := fun y ⟨hyK, hyB⟩ t ht => by
      obtain ⟨ε, hε, hBε⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
      have hsub : M.K ∩ Metric.ball y (min t ε) ⊆ E_ρ ∩ Metric.ball y t := fun w ⟨hwK, hwB⟩ =>
        ⟨⟨hwK, hBε (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩, Metric.ball_subset_ball (min_le_left _ _) hwB⟩
      exact lt_of_lt_of_le (M.hK_coral y hyK (min t ε) (lt_min ht hε)) (measure_mono hsub)
    have hEρ_diff : E_ρ \ M.K = ∅ := Set.sdiff_eq_empty.mpr inter_subset_left
    have hdir_eq : ∀ u, betaKDir E_ρ x ρ_ext u = betaKDir M.K x ρ_ext u := fun u => by
      unfold betaKDir; dsimp only [E_ρ]; rw [inter_assoc, inter_self]
    have hbeta_eq : betaK E_ρ x ρ_ext = betaK M.K x ρ_ext := by
      unfold betaK; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir_eq]⟩)
    have hsdiff_eq : Metric.ball x ρ_ext \ E_ρ = Metric.ball x ρ_ext \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_ρ, mem_inter_iff]; tauto
    have hEρ_in : E_ρ ∈ Csep M.K x ρ_ext := by
      refine ⟨ν_ρ, hsep_ρ.1, hEρ_cl, hEρ_coral, subset_rfl, fun y hy => ?_,
        ⟨⟨hsep_ρ.1.1, by rw [hdir_eq, hbeta_eq]; exact hsep_ρ.1.2⟩, by rw [hbeta_eq]; exact hsep_ρ.2.1,
         by rw [hbeta_eq, hsdiff_eq]; exact hsep_ρ.2.2⟩, by rw [hEρ_diff, measure_empty]; exact ENNReal.zero_lt_top⟩
      have heq := hsep_ρ.1.2; unfold betaKDir at heq
      have hν_norm : ‖ν_ρ‖ = 1 := by simpa [Metric.mem_sphere] using hsep_ρ.1.1
      have hbdd : BddAbove ((fun w : Euc N => |inner ℝ (w - x) ν_ρ|) '' (M.K ∩ Metric.ball x ρ_ext)) := by
        refine ⟨ρ_ext, ?_⟩; rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
        calc |inner ℝ (w - x) ν_ρ| ≤ ‖w - x‖ * ‖ν_ρ‖ := abs_real_inner_le_norm _ _
          _ ≤ ρ_ext := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      have hle := le_csSup hbdd ⟨y, hy, rfl⟩
      have hsup : sSup ((fun w : Euc N => |inner ℝ (w - x) ν_ρ|) '' (M.K ∩ Metric.ball x ρ_ext)) = betaK M.K x ρ_ext * ρ_ext := by
        rw [← heq]; field_simp [ne_of_gt hρ_pos]
      linarith
    have hη0 : etaK M.K x ρ_ext = 0 := by
      refine le_antisymm ?_ (etaK_nonneg hρ_pos)
      unfold etaK
      have hinf_le : sInf ((fun S : Set (Euc N) => (hausdorffEuc (N - 1) (S \ M.K)).toReal) '' Csep M.K x ρ_ext) ≤ 0 := by
        refine le_trans (csInf_le ⟨0, ?_⟩ ⟨E_ρ, hEρ_in, rfl⟩) (by dsimp only; rw [hEρ_diff, measure_empty, ENNReal.toReal_zero])
        rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg
      exact mul_nonpos_of_nonneg_of_nonpos (zpow_nonneg (le_of_lt hρ_pos) _) hinf_le
    exact ⟨hEρ_in, by rw [hEρ_diff, measure_empty, ENNReal.toReal_zero, mul_zero, hη0]⟩
  have hηρ_zero : etaK M.K x ρ_ext = 0 := by
    have := hEρ_min.2; rw [Set.sdiff_eq_empty.mpr inter_subset_left, measure_empty, ENNReal.toReal_zero, mul_zero] at this
    exact this.symm
  -- For each j, compare (M.u, E_ρ) with (v_j, G_j) on B(x, ρ_ext) via lemma_7_4_comp_transfer!
  have hK_fin_ρ : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x ρ_ext) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBxρ_dom)) hK_fin_dom
  have hBzs_cl_sub_ρ : Metric.closedBall z s ⊆ Metric.ball x (9 * ρ_ext / 10) :=
    (Metric.closedBall_subset_ball hs2r).trans hBz2_sub_ρ
  have hstep_j : ∀ j : ℕ, perimeter (F_j j) (Metric.ball z s) < ⊤ →
      (hausdorffEuc (N - 1) (M.K ∩ Metric.ball z s)).toReal ≤
        (perimeter (F_j j) (Metric.ball z s)).toReal +
        (hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp)).toReal +
        (CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * A_el * (48 * 100000 * r) ^ α_p +
          h.val (32 * 100000 * r) * (32 * 100000 : ℝ) ^ (N - 1)) * r ^ (N - 1) := by
    intro j hFj_lt_top
    obtain ⟨hFj_open, hFj_sph0, hFj_perim_eq⟩ := hFj_spec j
    have hFj_fin : hausdorffEuc (N - 1) (frontier (F_j j) ∩ Metric.ball z s) < ⊤ := by
      rwa [← hFj_perim_eq]
    let M_j : Set (Euc N) := closure ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp)
    have hMj_sub_sph : M_j ⊆ Metric.sphere z s :=
      closure_minimal (inter_subset_left.trans Set.sdiff_subset) isClosed_sphere
    have hMj_cov : M_j ⊆ ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) ∪
        (M.K ∩ Metric.sphere z s) ∪ (frontier (F_j j) ∩ Metric.sphere z s) := by
      intro y hy
      have hy_sph : y ∈ Metric.sphere z s := hMj_sub_sph hy
      by_cases hyK : y ∈ M.K
      · exact Or.inl (Or.inr ⟨hyK, hy_sph⟩)
      by_cases hyfr : y ∈ frontier (F_j j)
      · exact Or.inr ⟨hyfr, hy_sph⟩
      refine Or.inl (Or.inl ⟨⟨hy_sph, hyK⟩, ?_⟩)
      have hy_in_ρ : y ∈ Metric.ball x ρ_ext := (Metric.sphere_subset_closedBall.trans hBzs_cl_sub_ρ)
        |>.trans (Metric.ball_subset_ball (by linarith)) hy_sph
      have hy_dom : y ∈ Metric.ball x_base r_dom \ M.K := ⟨hBxρ_dom hy_in_ρ, hyK⟩
      rw [hΩ_cov] at hy_dom
      -- Open neighborhood of y on which membership in F_j j and Ωp are both constant!
      have hy_Fj_or : y ∈ F_j j ∨ y ∈ (closure (F_j j))ᶜ := by
        by_cases h1 : y ∈ F_j j
        · exact Or.inl h1
        · refine Or.inr fun hcl => hyfr ⟨hcl, ?_⟩
          rwa [hFj_open.interior_eq]
      have hV_ex : ∃ V : Set (Euc N), IsOpen V ∧ y ∈ V ∧
          (∀ w ∈ V, (w ∈ F_j j ↔ y ∈ F_j j) ∧ (w ∈ Ωp ↔ y ∈ Ωp)) := by
        rcases hy_Fj_or with hF1 | hF2 <;> rcases hy_dom.1 with hΩ1 | hΩ2
        · exact ⟨F_j j ∩ Ωp, hFj_open.inter hΩp_open, ⟨hF1, hΩ1⟩, fun w hw => ⟨by simp [hF1, hw.1], by simp [hΩ1, hw.2]⟩⟩
        · exact ⟨F_j j ∩ Ωm, hFj_open.inter hΩm_open, ⟨hF1, hΩ2⟩, fun w hw =>
            ⟨by simp [hF1, hw.1], by simp [Set.disjoint_right.mp hΩ_disj hΩ2, Set.disjoint_right.mp hΩ_disj hw.2]⟩⟩
        · exact ⟨(closure (F_j j))ᶜ ∩ Ωp, isClosed_closure.isOpen_compl.inter hΩp_open, ⟨hF2, hΩ1⟩, fun w hw => by
            have hny : y ∉ F_j j := fun h => hF2 (subset_closure h)
            have hnw : w ∉ F_j j := fun h => hw.1 (subset_closure h)
            exact ⟨by simp [hny, hnw], by simp [hΩ1, hw.2]⟩⟩
        · exact ⟨(closure (F_j j))ᶜ ∩ Ωm, isClosed_closure.isOpen_compl.inter hΩm_open, ⟨hF2, hΩ2⟩, fun w hw => by
            have hny : y ∉ F_j j := fun h => hF2 (subset_closure h)
            have hnw : w ∉ F_j j := fun h => hw.1 (subset_closure h)
            exact ⟨by simp [hny, hnw],
              by simp [Set.disjoint_right.mp hΩ_disj hΩ2, Set.disjoint_right.mp hΩ_disj hw.2]⟩⟩
      obtain ⟨V, hV_open, hyV, hV_const⟩ := hV_ex
      obtain ⟨w, hwV, _, hw_symm⟩ := mem_closure_iff.mp hy V hV_open hyV
      rcases hV_const w hwV with ⟨hF_iff, hΩ_iff⟩
      simpa only [Set.mem_symmDiff, hF_iff, hΩ_iff] using hw_symm
    have hMj_meas : hausdorffEuc (N - 1) M_j ≤
        hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) := by
      calc hausdorffEuc (N - 1) M_j
          ≤ hausdorffEuc (N - 1) (((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) ∪
              (M.K ∩ Metric.sphere z s) ∪ (frontier (F_j j) ∩ Metric.sphere z s)) := measure_mono hMj_cov
        _ ≤ hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) +
            hausdorffEuc (N - 1) (M.K ∩ Metric.sphere z s) +
            hausdorffEuc (N - 1) (frontier (F_j j) ∩ Metric.sphere z s) :=
            le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
        _ = hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) := by
            rw [hK_sph0, hFj_sph0, add_zero, add_zero]
    let G_j : Set (Euc N) := (E_ρ \ Metric.ball z s) ∪ (frontier (F_j j) ∩ Metric.closedBall z s) ∪ M_j
    have hGj_cl : IsRelClosedIn G_j (Metric.ball x ρ_ext) := by
      obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
      have hG_sub : G_j ⊆ Metric.ball x ρ_ext := by
        refine union_subset (union_subset (Set.sdiff_subset.trans inter_subset_right) ?_) ?_
        · exact inter_subset_right.trans (hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith)))
        · exact hMj_sub_sph.trans (Metric.sphere_subset_closedBall.trans
            (hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith))))
      refine ⟨hG_sub, (FK \ Metric.ball z s) ∪ (frontier (F_j j) ∩ Metric.closedBall z s) ∪ M_j,
        ((hFK.sdiff Metric.isOpen_ball).union (isClosed_frontier.inter Metric.isClosed_closedBall)).union isClosed_closure, ?_⟩
      ext y; simp only [G_j, E_ρ, mem_union, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ((⟨⟨hyK, hyρ⟩, hnot⟩ | ⟨hyfr, hycb⟩) | hyM)
        · exact ⟨Or.inl (Or.inl ⟨(hKF ▸ hyK).1, hnot⟩), hyρ⟩
        · exact ⟨Or.inl (Or.inr ⟨hyfr, hycb⟩), hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith)) hycb⟩
        · exact ⟨Or.inr hyM, (hMj_sub_sph.trans (Metric.sphere_subset_closedBall.trans
            (hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith))))) hyM⟩
      · rintro ⟨((⟨hyF, hnot⟩ | ⟨hyfr, hycb⟩) | hyM), hyρ⟩
        · exact Or.inl (Or.inl ⟨⟨hKF.symm ▸ ⟨hyF, hB_dom (hBxρ_dom hyρ)⟩, hyρ⟩, hnot⟩)
        · exact Or.inl (Or.inr ⟨hyfr, hycb⟩)
        · exact Or.inr hyM
    have hGj_eq_out : G_j \ Metric.ball x (9 * ρ_ext / 10) = E_ρ \ Metric.ball x (9 * ρ_ext / 10) := by
      ext y; simp only [G_j, Set.mem_sdiff, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨((⟨hyE, _⟩ | ⟨_, hycb⟩) | hyM), hnot9⟩
        · exact ⟨hyE, hnot9⟩
        · exact absurd (hBzs_cl_sub_ρ hycb) hnot9
        · exact absurd (hBzs_cl_sub_ρ (Metric.sphere_subset_closedBall (hMj_sub_sph hyM))) hnot9
      · rintro ⟨hyE, hnot9⟩
        exact ⟨Or.inl (Or.inl ⟨hyE, fun h => hnot9 (hBzs_cl_sub_ρ (Metric.ball_subset_closedBall h))⟩), hnot9⟩
    -- Two-phase open decomposition of B(x, ρ_ext) \ G_j
    let U_pos : Set (Euc N) :=
      ((F_j j ∩ Metric.ball z s) ∪ (Ωp ∩ (Metric.ball x ρ_ext \ Metric.closedBall z s)) ∪
        (F_j j ∩ Ωp ∩ Metric.ball x ρ_ext)) \ G_j
    let U_neg : Set (Euc N) :=
      ((Metric.ball z s \ closure (F_j j)) ∪ (Ωm ∩ (Metric.ball x ρ_ext \ Metric.closedBall z s)) ∪
        ((closure (F_j j))ᶜ ∩ Ωm ∩ Metric.ball x ρ_ext)) \ G_j
    have hGj_open_compl : IsOpen (Metric.ball x ρ_ext \ G_j) := by
      obtain ⟨_, FG, hFG, hGF⟩ := hGj_cl
      have : Metric.ball x ρ_ext \ G_j = Metric.ball x ρ_ext \ FG := by
        rw [hGF]; ext y; simp only [Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hF => h2 ⟨hF, h1⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩⟩
      rw [this]; exact Metric.isOpen_ball.sdiff hFG
    have hUpos_open : IsOpen U_pos := by
      have h1 : IsOpen ((F_j j ∩ Metric.ball z s) ∪ (Ωp ∩ (Metric.ball x ρ_ext \ Metric.closedBall z s)) ∪
          (F_j j ∩ Ωp ∩ Metric.ball x ρ_ext)) :=
        ((hFj_open.inter Metric.isOpen_ball).union
          (hΩp_open.inter (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall))).union
          ((hFj_open.inter hΩp_open).inter Metric.isOpen_ball)
      have heq : U_pos = ((F_j j ∩ Metric.ball z s) ∪ (Ωp ∩ (Metric.ball x ρ_ext \ Metric.closedBall z s)) ∪
          (F_j j ∩ Ωp ∩ Metric.ball x ρ_ext)) ∩ (Metric.ball x ρ_ext \ G_j) := by
        ext y; simp only [U_pos, Set.mem_sdiff, mem_inter_iff, mem_union]
        constructor
        · rintro ⟨h, hnotG⟩
          refine ⟨h, ?_, hnotG⟩
          rcases h with (⟨_, hys⟩ | ⟨_, hyρ, _⟩) | ⟨_, hyρ⟩
          · exact hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith)) (Metric.ball_subset_closedBall hys)
          · exact hyρ
          · exact hyρ
        · rintro ⟨h, _, hnotG⟩; exact ⟨h, hnotG⟩
      rw [heq]; exact h1.inter hGj_open_compl
    have hUneg_open : IsOpen U_neg := by
      have h1 : IsOpen ((Metric.ball z s \ closure (F_j j)) ∪ (Ωm ∩ (Metric.ball x ρ_ext \ Metric.closedBall z s)) ∪
          ((closure (F_j j))ᶜ ∩ Ωm ∩ Metric.ball x ρ_ext)) :=
        ((Metric.isOpen_ball.sdiff isClosed_closure).union
          (hΩm_open.inter (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall))).union
          ((isClosed_closure.isOpen_compl.inter hΩm_open).inter Metric.isOpen_ball)
      have heq : U_neg = ((Metric.ball z s \ closure (F_j j)) ∪ (Ωm ∩ (Metric.ball x ρ_ext \ Metric.closedBall z s)) ∪
          ((closure (F_j j))ᶜ ∩ Ωm ∩ Metric.ball x ρ_ext)) ∩ (Metric.ball x ρ_ext \ G_j) := by
        ext y; simp only [U_neg, Set.mem_sdiff, mem_inter_iff, mem_union]
        constructor
        · rintro ⟨h, hnotG⟩
          refine ⟨h, ?_, hnotG⟩
          rcases h with (⟨hys, _⟩ | ⟨_, hyρ, _⟩) | ⟨_, hyρ⟩
          · exact hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith)) (Metric.ball_subset_closedBall hys)
          · exact hyρ
          · exact hyρ
        · rintro ⟨h, _, hnotG⟩; exact ⟨h, hnotG⟩
      rw [heq]; exact h1.inter hGj_open_compl
    have hU_disj : Disjoint U_pos U_neg := by
      rw [Set.disjoint_left]
      intro y ⟨hp, _⟩ ⟨hn, _⟩
      rcases hp with (⟨hpF, hps⟩ | ⟨hpΩ, _, hpncb⟩) | ⟨⟨hpF, hpΩ⟩, _⟩ <;>
        rcases hn with (⟨hns, hnnF⟩ | ⟨hnΩ, _, hnncb⟩) | ⟨⟨hnnF, hnΩ⟩, _⟩
      · exact hnnF (subset_closure hpF)
      · exact hnncb (Metric.ball_subset_closedBall hps)
      · exact hnnF (subset_closure hpF)
      · exact hpncb (Metric.ball_subset_closedBall hns)
      · exact Set.disjoint_left.mp hΩ_disj hpΩ hnΩ
      · exact Set.disjoint_left.mp hΩ_disj hpΩ hnΩ
      · exact hnnF (subset_closure hpF)
      · exact Set.disjoint_left.mp hΩ_disj hpΩ hnΩ
      · exact hnnF (subset_closure hpF)
    have hU_union : U_pos ∪ U_neg = Metric.ball x ρ_ext \ G_j := by
      ext y; simp only [mem_union, Set.mem_sdiff]
      constructor
      · rintro (⟨hp, hnotG⟩ | ⟨hn, hnotG⟩)
        · refine ⟨?_, hnotG⟩
          rcases hp with (⟨_, hys⟩ | ⟨_, hyρ, _⟩) | ⟨_, hyρ⟩
          · exact hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith)) (Metric.ball_subset_closedBall hys)
          · exact hyρ
          · exact hyρ
        · refine ⟨?_, hnotG⟩
          rcases hn with (⟨hys, _⟩ | ⟨_, hyρ, _⟩) | ⟨_, hyρ⟩
          · exact hBzs_cl_sub_ρ.trans (Metric.ball_subset_ball (by linarith)) (Metric.ball_subset_closedBall hys)
          · exact hyρ
          · exact hyρ
      · rintro ⟨hyρ, hnotG⟩
        by_cases hys : y ∈ Metric.ball z s
        · by_cases hyF : y ∈ F_j j
          · exact Or.inl ⟨Or.inl (Or.inl ⟨hyF, hys⟩), hnotG⟩
          · have hnotcl : y ∉ closure (F_j j) := fun hcl =>
              hnotG (Or.inl (Or.inr ⟨⟨hcl, by rwa [hFj_open.interior_eq]⟩, Metric.ball_subset_closedBall hys⟩))
            exact Or.inr ⟨Or.inl (Or.inl ⟨hys, hnotcl⟩), hnotG⟩
        · by_cases hycb : y ∈ Metric.closedBall z s
          · have hysph : y ∈ Metric.sphere z s := le_antisymm (Metric.mem_closedBall.mp hycb) (not_lt.mp hys)
            have hyNotK : y ∉ M.K := fun hyK => hnotG (Or.inl (Or.inl ⟨⟨hyK, hyρ⟩, hys⟩))
            have hy_dom : y ∈ Metric.ball x_base r_dom \ M.K := ⟨hBxρ_dom hyρ, hyNotK⟩
            rw [hΩ_cov] at hy_dom
            have hnotSymm : y ∉ symmDiff (F_j j) Ωp := fun hs =>
              hnotG (Or.inr (subset_closure ⟨⟨hysph, hyNotK⟩, hs⟩))
            rcases hy_dom.1 with hyΩp | hyΩm
            · have hyF : y ∈ F_j j := by
                by_contra hnotF; exact hnotSymm (Or.inr ⟨hyΩp, hnotF⟩)
              exact Or.inl ⟨Or.inr ⟨⟨hyF, hyΩp⟩, hyρ⟩, hnotG⟩
            · have hnotF : y ∉ F_j j := fun hyF =>
                hnotSymm (Or.inl ⟨hyF, Set.disjoint_right.mp hΩ_disj hyΩm⟩)
              have hnotcl : y ∉ closure (F_j j) := fun hcl =>
                hnotG (Or.inl (Or.inr ⟨⟨hcl, by rwa [hFj_open.interior_eq]⟩, hycb⟩))
              exact Or.inr ⟨Or.inr ⟨⟨hnotcl, hyΩm⟩, hyρ⟩, hnotG⟩
          · have hyNotK : y ∉ M.K := fun hyK => hnotG (Or.inl (Or.inl ⟨⟨hyK, hyρ⟩, hys⟩))
            have hy_dom : y ∈ Metric.ball x_base r_dom \ M.K := ⟨hBxρ_dom hyρ, hyNotK⟩
            rw [hΩ_cov] at hy_dom
            rcases hy_dom.1 with hyΩp | hyΩm
            · exact Or.inl ⟨Or.inl (Or.inr ⟨hyΩp, hyρ, hycb⟩), hnotG⟩
            · exact Or.inr ⟨Or.inl (Or.inr ⟨hyΩm, hyρ, hycb⟩), hnotG⟩
    have hUpos_sub : U_pos ⊆ Ωp_x ∪ W := fun y ⟨hp, _⟩ => by
      rcases hp with (⟨_, hys⟩ | ⟨hyΩp, hyρ, _⟩) | ⟨⟨_, hyΩp⟩, hyρ⟩
      · exact Or.inr (hBz2_sub_W (hBzs_sub_2r hys))
      · have hmem : y ∈ Ωp ∩ Metric.ball x ρ_ext := ⟨hyΩp, hyρ⟩
        rw [← hΩpx_eq] at hmem; exact Or.inl hmem.1
      · have hmem : y ∈ Ωp ∩ Metric.ball x ρ_ext := ⟨hyΩp, hyρ⟩
        rw [← hΩpx_eq] at hmem; exact Or.inl hmem.1
    have hUneg_sub : U_neg ⊆ Ωm_x ∪ W := fun y ⟨hn, _⟩ => by
      rcases hn with (⟨hys, _⟩ | ⟨hyΩm, hyρ, _⟩) | ⟨⟨_, hyΩm⟩, hyρ⟩
      · exact Or.inr (hBz2_sub_W (hBzs_sub_2r hys))
      · have hmem : y ∈ Ωm ∩ Metric.ball x ρ_ext := ⟨hyΩm, hyρ⟩
        rw [← hΩmx_eq] at hmem; exact Or.inl hmem.1
      · have hmem : y ∈ Ωm ∩ Metric.ball x ρ_ext := ⟨hyΩm, hyρ⟩
        rw [← hΩmx_eq] at hmem; exact Or.inl hmem.1
    let v_j : Euc N → Euc N := fun y => if y ∈ U_pos then v_pos y else v_neg y
    have hvpos_U : InW12Loc v_pos U_pos := by
      obtain ⟨G, hG, hG_L2⟩ := hvpos_w12
      refine ⟨G, ⟨hG.1.mono_set hUpos_sub, fun i1 i2 => (hG.2.1 i1 i2).mono_set hUpos_sub, fun φ hφ i1 i2 => ?_⟩,
        fun K hK hKsub => hG_L2 K hK (hKsub.trans hUpos_sub)⟩
      have htest : IsSmoothTestFun (Ωp_x ∪ W) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUpos_sub⟩
      have hdiv0 : ∀ y ∉ U_pos, fderiv ℝ φ y = 0 := fun y hy =>
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hy (hφ.2.2 h)))
            fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
      have hφ0 : ∀ y ∉ U_pos, φ y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hy (hφ.2.2 h)
      have hL : (∫ y in U_pos, v_pos y i1 * fderiv ℝ φ y (EuclideanSpace.single i2 1)) =
          ∫ y in Ωp_x ∪ W, v_pos y i1 * fderiv ℝ φ y (EuclideanSpace.single i2 1) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U_pos) (fun y hy => by simp [hdiv0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ωp_x ∪ W) (fun y hy => by simp [hdiv0 y (fun h => hy (hUpos_sub h))])]
      have hR : (∫ y in U_pos, G y i1 i2 * φ y) = ∫ y in Ωp_x ∪ W, G y i1 i2 * φ y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U_pos) (fun y hy => by simp [hφ0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ωp_x ∪ W) (fun y hy => by simp [hφ0 y (fun h => hy (hUpos_sub h))])]
      rw [hL, hR]; exact hG.2.2 φ htest i1 i2
    have hvneg_U : InW12Loc v_neg U_neg := by
      obtain ⟨G, hG, hG_L2⟩ := hvneg_w12
      refine ⟨G, ⟨hG.1.mono_set hUneg_sub, fun i1 i2 => (hG.2.1 i1 i2).mono_set hUneg_sub, fun φ hφ i1 i2 => ?_⟩,
        fun K hK hKsub => hG_L2 K hK (hKsub.trans hUneg_sub)⟩
      have htest : IsSmoothTestFun (Ωm_x ∪ W) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUneg_sub⟩
      have hdiv0 : ∀ y ∉ U_neg, fderiv ℝ φ y = 0 := fun y hy =>
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hy (hφ.2.2 h)))
            fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
      have hφ0 : ∀ y ∉ U_neg, φ y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hy (hφ.2.2 h)
      have hL : (∫ y in U_neg, v_neg y i1 * fderiv ℝ φ y (EuclideanSpace.single i2 1)) =
          ∫ y in Ωm_x ∪ W, v_neg y i1 * fderiv ℝ φ y (EuclideanSpace.single i2 1) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U_neg) (fun y hy => by simp [hdiv0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ωm_x ∪ W) (fun y hy => by simp [hdiv0 y (fun h => hy (hUneg_sub h))])]
      have hR : (∫ y in U_neg, G y i1 i2 * φ y) = ∫ y in Ωm_x ∪ W, G y i1 i2 * φ y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U_neg) (fun y hy => by simp [hφ0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ωm_x ∪ W) (fun y hy => by simp [hφ0 y (fun h => hy (hUneg_sub h))])]
      rw [hL, hR]; exact hG.2.2 φ htest i1 i2
    obtain ⟨hvj_w12', hvj_sym1', hvj_sym2'⟩ := inW12Loc_disjoint_union hUpos_open hUneg_open hU_disj
      v_j v_pos v_neg hvpos_U hvneg_U (fun y hy => by simp [v_j, hy])
      (fun y hy => by simp [v_j, Set.disjoint_right.mp hU_disj hy])
    rw [hU_union] at hvj_w12' hvj_sym1' hvj_sym2'
    -- Identify symGrad v_pos U_pos = symGrad v_pos (Ωp_x ∪ W) a.e. on U_pos (and similarly for v_neg)
    have hwg_pos := weakGrad_eq_ae_on_open hUpos_open subset_rfl hUpos_sub
      hvpos_U hvpos_w12 (ae_of_all _ fun _ => rfl)
    have hwg_neg := weakGrad_eq_ae_on_open hUneg_open subset_rfl hUneg_sub
      hvneg_U hvneg_w12 (ae_of_all _ fun _ => rfl)
    have hvj_sym_pos : ∀ᵐ y ∂(volume.restrict U_pos),
        symGrad v_j (Metric.ball x ρ_ext \ G_j) y = symGrad v_pos (Ωp_x ∪ W) y := by
      filter_upwards [hvj_sym1', hwg_pos] with y h1 h2; rw [h1]; simp [symGrad, h2]
    have hvj_sym_neg : ∀ᵐ y ∂(volume.restrict U_neg),
        symGrad v_j (Metric.ball x ρ_ext \ G_j) y = symGrad v_neg (Ωm_x ∪ W) y := by
      filter_upwards [hvj_sym2', hwg_neg] with y h1 h2; rw [h1]; simp [symGrad, h2]
    have hvj_int_pos : IntegrableOn (fun y => frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y)) U_pos volume :=
      (hvpos_int.mono_set hUpos_sub).congr_fun_ae (Filter.Eventually.mono hvj_sym_pos fun y hy => by dsimp only; rw [hy])
    have hvj_int_neg : IntegrableOn (fun y => frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y)) U_neg volume :=
      (hvneg_int.mono_set hUneg_sub).congr_fun_ae (Filter.Eventually.mono hvj_sym_neg fun y hy => by dsimp only; rw [hy])
    have hvj_int : IntegrableOn (fun y => frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y))
        (Metric.ball x ρ_ext \ G_j) volume := by
      have hu := hvj_int_pos.union hvj_int_neg
      rwa [hU_union] at hu
    have hGj_fin : hausdorffEuc (N - 1) (G_j ∩ Metric.ball x ρ_ext) < ⊤ := by
      have hcov : G_j ∩ Metric.ball x ρ_ext ⊆
          (M.K ∩ Metric.ball x ρ_ext) ∪ (frontier (F_j j) ∩ Metric.ball z s) ∪
          (frontier (F_j j) ∩ Metric.sphere z s) ∪ M_j := by
        intro y ⟨hyG, _⟩
        rcases hyG with (⟨hyE, _⟩ | ⟨hyfr, hycb⟩) | hyM
        · exact Or.inl (Or.inl (Or.inl hyE))
        · by_cases hys : y ∈ Metric.ball z s
          · exact Or.inl (Or.inl (Or.inr ⟨hyfr, hys⟩))
          · exact Or.inl (Or.inr ⟨hyfr, le_antisymm (Metric.mem_closedBall.mp hycb) (not_lt.mp hys)⟩)
        · exact Or.inr hyM
      have hM_fin : hausdorffEuc (N - 1) M_j < ⊤ := by
        have hsph_fin : hausdorffEuc (N - 1) (Metric.sphere z s) < ⊤ := by
          have h1 := (ext.afp00_hausdorff_disk_sphere z ν_x s hs_pos hsep_x.1.1).2
          rw [h1]; exact ENNReal.ofReal_lt_top
        exact lt_of_le_of_lt (measure_mono hMj_sub_sph) hsph_fin
      refine lt_of_le_of_lt (measure_mono hcov)
        (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, hM_fin⟩))
      refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, by rw [hFj_sph0]; exact ENNReal.zero_lt_top⟩)
      exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hK_fin_ρ, hFj_fin⟩)
    -- v_j = M.u a.e. on B(x, ρ_ext) \ (E_ρ ∪ B(x, 9 ρ_ext / 10))
    have hvj_ae_out : ∀ᵐ y ∂(volume.restrict (Metric.ball x ρ_ext \ (E_ρ ∪ Metric.ball x (9 * ρ_ext / 10)))),
        v_j y = M.u y := by
      have hsub1 : Metric.ball x ρ_ext \ (E_ρ ∪ Metric.ball x (9 * ρ_ext / 10)) ⊆
          (Ωp_x \ W10) ∪ (Ωm_x \ W10) := by
        intro y ⟨hyρ, hnot⟩
        rw [mem_union, not_or] at hnot
        have hyNotK : y ∉ M.K := fun hyK => hnot.1 ⟨hyK, hyρ⟩
        have hy_ex : y ∈ (Ωp_x ∪ Ωm_x) ∩ Metric.ball x ρ_ext := hρ_ex2 ▸ ⟨hyρ, hyNotK⟩
        have hyNotW10 : y ∉ W10 := fun hw => hnot.2 (hW10_sub hw)
        rcases hy_ex.1 with hp | hm
        · exact Or.inl ⟨hp, hyNotW10⟩
        · exact Or.inr ⟨hm, hyNotW10⟩
      rw [ae_restrict_iff' (measurableSet_ball.diff (by
        obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
        have : E_ρ = FK ∩ Metric.ball x ρ_ext := by
          dsimp only [E_ρ]; rw [hKF, inter_assoc, inter_eq_right.mpr (hBxρ_dom.trans hB_dom)]
        exact (this ▸ hFK.measurableSet.inter measurableSet_ball).union measurableSet_ball))]
      have hp_ae := (ae_restrict_iff' (hΩpx_open2.measurableSet.diff
        (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet)).mp hvpos_eq
      have hm_ae := (ae_restrict_iff' (hΩmx_open2.measurableSet.diff
        (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet)).mp hvneg_eq
      filter_upwards [hp_ae, hm_ae] with y hpy hmy ⟨hyρ, hnot⟩
      rw [mem_union, not_or] at hnot
      have hyNotG : y ∉ G_j := fun hyG => by
        have h1 : y ∈ G_j \ Metric.ball x (9 * ρ_ext / 10) := ⟨hyG, hnot.2⟩
        rw [hGj_eq_out] at h1; exact hnot.1 h1.1
      have hyNotCB : y ∉ Metric.closedBall z s := fun h => hnot.2 (hBzs_cl_sub_ρ h)
      rcases hsub1 ⟨hyρ, fun h => by rcases h with h1 | h2; exact hnot.1 h1; exact hnot.2 h2⟩ with hp | hm
      · have hyUpos : y ∈ U_pos := ⟨Or.inl (Or.inr ⟨hΩpx_p hp.1, hyρ, hyNotCB⟩), hyNotG⟩
        simp only [v_j, hyUpos, ↓reduceIte]; exact hpy hp
      · have hyUneg : y ∈ U_neg := ⟨Or.inl (Or.inr ⟨hΩmx_m hm.1, hyρ, hyNotCB⟩), hyNotG⟩
        have hyNotUpos : y ∉ U_pos := Set.disjoint_right.mp hU_disj hyUneg
        simp only [v_j, hyNotUpos, ↓reduceIte]; exact hmy hm
    have htr := lemma_7_4_comp_transfer hN ext M hρ_pos hxK (hBxρ_dom.trans hB_dom)
      hβρ_half hK_fin_ρ hEρ_min v_j G_j hGj_cl hvj_w12' hvj_ae_out hGj_eq_out hvj_int hGj_fin
    -- Bound elastic energy of v_j
    have hel_nn : 0 ≤ ∫ y in Metric.ball x ρ_ext \ E_ρ, elasticDensity CE M.u (Ω \ M.K) y :=
      setIntegral_nonneg (measurableSet_ball.diff (by
        obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
        have : E_ρ = FK ∩ Metric.ball x ρ_ext := by
          dsimp only [E_ρ]; rw [hKF, inter_assoc, inter_eq_right.mpr (hBxρ_dom.trans hB_dom)]
        exact this ▸ hFK.measurableSet.inter measurableSet_ball)) fun y _ => elasticDensity_nonneg CE M.u (Ω \ M.K) y
    have hel_vj_le : (∫ y in Metric.ball x ρ_ext \ G_j, elasticDensity CE v_j (Metric.ball x ρ_ext \ G_j) y) ≤
        CE.C₀ * ext.C_LL_ext * (A_el * R ^ α_p * R ^ (N - 1)) := by
      have hbd1 : (∫ y in Metric.ball x ρ_ext \ G_j, elasticDensity CE v_j (Metric.ball x ρ_ext \ G_j) y) ≤
          CE.C₀ * ∫ y in Metric.ball x ρ_ext \ G_j, frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ?_ (hvj_int.const_mul CE.C₀) hGj_open_compl.measurableSet
          fun y _ => elasticDensity_le CE v_j (Metric.ball x ρ_ext \ G_j) y
        · -- elasticDensity is integrable on B(x, ρ_ext) \ G_j since 0 ≤ elasticDensity ≤ C₀ * frobNormSq
          have hint_C0 := hvj_int.const_mul CE.C₀
          have hmeas_sym : AEStronglyMeasurable (fun y => elasticDensity CE v_j (Metric.ball x ρ_ext \ G_j) y)
              (volume.restrict (Metric.ball x ρ_ext \ G_j)) := by
            -- Pull from symGrad measurability via InW12Loc
            have hG := (Classical.choose_spec hvj_w12').1.2.1
            have hsym_m : ∀ i1 i2, AEStronglyMeasurable (fun y => symGrad v_j (Metric.ball x ρ_ext \ G_j) y i1 i2)
                (volume.restrict (Metric.ball x ρ_ext \ G_j)) := fun i1 i2 => by
              have h1 := (hG i1 i2).aestronglyMeasurable
              have h2 := (hG i2 i1).aestronglyMeasurable
              simpa [symGrad, symPart, weakGrad, hvj_w12'] using (h1.add h2).const_mul (1 / 2 : ℝ)
            unfold elasticDensity frobInner
            refine Finset.aestronglyMeasurable_fun_sum _ fun i1 _ =>
              Finset.aestronglyMeasurable_fun_sum _ fun i2 _ => ?_
            have hlin : AEStronglyMeasurable
                (fun y => CE.toLinearMap (symGrad v_j (Metric.ball x ρ_ext \ G_j) y) i1 i2)
                (volume.restrict (Metric.ball x ρ_ext \ G_j)) := by
              have hfun : (fun y => CE.toLinearMap (symGrad v_j (Metric.ball x ρ_ext \ G_j) y) i1 i2) =
                  fun y => ∑ a : Fin N, ∑ b : Fin N,
                    symGrad v_j (Metric.ball x ρ_ext \ G_j) y a b * CE.toLinearMap (Matrix.single a b 1) i1 i2 :=
                funext fun y => ce_toLinearMap_expand CE _ i1 i2
              rw [hfun]
              exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
                Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hsym_m a b).mul_const _
            exact hlin.mul (hsym_m i1 i2)
          refine hint_C0.mono' hmeas_sym (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (elasticDensity_nonneg CE v_j (Metric.ball x ρ_ext \ G_j) y)]
          exact elasticDensity_le CE v_j (Metric.ball x ρ_ext \ G_j) y
      have hbd2 : (∫ y in Metric.ball x ρ_ext \ G_j, frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y)) ≤
          (∫ y in Ωp_x ∪ W, frobNormSq (symGrad v_pos (Ωp_x ∪ W) y)) +
          (∫ y in Ωm_x ∪ W, frobNormSq (symGrad v_neg (Ωm_x ∪ W) y)) := by
        have hsu := setIntegral_union hU_disj hUneg_open.measurableSet hvj_int_pos hvj_int_neg
        rw [hU_union] at hsu
        rw [hsu]
        have hp_le : (∫ y in U_pos, frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y)) ≤
            ∫ y in Ωp_x ∪ W, frobNormSq (symGrad v_pos (Ωp_x ∪ W) y) := by
          have heq : (∫ y in U_pos, frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y)) =
              ∫ y in U_pos, frobNormSq (symGrad v_pos (Ωp_x ∪ W) y) :=
            integral_congr_ae (Filter.Eventually.mono hvj_sym_pos fun y hy => by dsimp only; rw [hy])
          rw [heq]
          exact setIntegral_mono_set hvpos_int (ae_of_all _ fun y => by
            unfold frobNormSq frobInner
            exact Finset.sum_nonneg fun i1 _ => Finset.sum_nonneg fun i2 _ => mul_self_nonneg _)
            (Eventually.of_forall hUpos_sub)
        have hm_le : (∫ y in U_neg, frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y)) ≤
            ∫ y in Ωm_x ∪ W, frobNormSq (symGrad v_neg (Ωm_x ∪ W) y) := by
          have heq : (∫ y in U_neg, frobNormSq (symGrad v_j (Metric.ball x ρ_ext \ G_j) y)) =
              ∫ y in U_neg, frobNormSq (symGrad v_neg (Ωm_x ∪ W) y) :=
            integral_congr_ae (Filter.Eventually.mono hvj_sym_neg fun y hy => by dsimp only; rw [hy])
          rw [heq]
          exact setIntegral_mono_set hvneg_int (ae_of_all _ fun y => by
            unfold frobNormSq frobInner
            exact Finset.sum_nonneg fun i1 _ => Finset.sum_nonneg fun i2 _ => mul_self_nonneg _)
            (Eventually.of_forall hUneg_sub)
        linarith
      have hC0_pos : 0 ≤ CE.C₀ := le_trans (le_of_lt CE.hc₀) CE.hC₀
      calc (∫ y in Metric.ball x ρ_ext \ G_j, elasticDensity CE v_j (Metric.ball x ρ_ext \ G_j) y)
          ≤ CE.C₀ * ((∫ y in Ωp_x ∪ W, frobNormSq (symGrad v_pos (Ωp_x ∪ W) y)) +
              (∫ y in Ωm_x ∪ W, frobNormSq (symGrad v_neg (Ωm_x ∪ W) y))) :=
            le_trans hbd1 (mul_le_mul_of_nonneg_left hbd2 hC0_pos)
        _ ≤ CE.C₀ * (ext.C_LL_ext * (A_el * R ^ α_p * R ^ (N - 1))) :=
            mul_le_mul_of_nonneg_left (le_trans hv_en_bd hE_en_le) hC0_pos
        _ = CE.C₀ * ext.C_LL_ext * (A_el * R ^ α_p * R ^ (N - 1)) := by ring
    -- Split H^{N-1}(E_ρ) = H^{N-1}(M.K ∩ B(z, s)) + H^{N-1}(E_ρ \ B(z, s)) and bound H^{N-1}(G_j)
    have hE_split : (hausdorffEuc (N - 1) (E_ρ ∩ Metric.ball x ρ_ext)).toReal =
        (hausdorffEuc (N - 1) (M.K ∩ Metric.ball z s)).toReal +
        (hausdorffEuc (N - 1) (E_ρ \ Metric.ball z s)).toReal := by
      have h1 : E_ρ ∩ Metric.ball x ρ_ext = E_ρ := inter_eq_left.mpr inter_subset_right
      rw [h1]
      have hsp := (measure_inter_add_sdiff (μ := hausdorffEuc (N - 1)) E_ρ (measurableSet_ball (x := z) (ε := s))).symm
      have hEs : E_ρ ∩ Metric.ball z s = M.K ∩ Metric.ball z s := by
        dsimp only [E_ρ]; rw [inter_assoc, inter_eq_right.mpr
          (hBzs_sub_2r.trans (hBz2_sub_ρ.trans (Metric.ball_subset_ball (by linarith))))]
      rw [hEs] at hsp
      have hf1 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball z s) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBzs_dom)) hK_fin_dom)
      have hf2 : hausdorffEuc (N - 1) (E_ρ \ Metric.ball z s) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hK_fin_ρ)
      rw [hsp, ENNReal.toReal_add hf1 hf2]
    have hG_split : (hausdorffEuc (N - 1) (G_j ∩ Metric.ball x ρ_ext)).toReal ≤
        (hausdorffEuc (N - 1) (E_ρ \ Metric.ball z s)).toReal +
        (perimeter (F_j j) (Metric.ball z s)).toReal +
        (hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp)).toReal := by
      have hcov : G_j ∩ Metric.ball x ρ_ext ⊆
          (E_ρ \ Metric.ball z s) ∪ (frontier (F_j j) ∩ Metric.ball z s) ∪
          (frontier (F_j j) ∩ Metric.sphere z s) ∪ M_j := by
        intro y ⟨hyG, _⟩
        rcases hyG with (⟨hyE, hnot⟩ | ⟨hyfr, hycb⟩) | hyM
        · exact Or.inl (Or.inl (Or.inl ⟨hyE, hnot⟩))
        · by_cases hys : y ∈ Metric.ball z s
          · exact Or.inl (Or.inl (Or.inr ⟨hyfr, hys⟩))
          · exact Or.inl (Or.inr ⟨hyfr, le_antisymm (Metric.mem_closedBall.mp hycb) (not_lt.mp hys)⟩)
        · exact Or.inr hyM
      have h1 : hausdorffEuc (N - 1) (G_j ∩ Metric.ball x ρ_ext) ≤
          hausdorffEuc (N - 1) (E_ρ \ Metric.ball z s) +
          perimeter (F_j j) (Metric.ball z s) +
          hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) := by
        calc hausdorffEuc (N - 1) (G_j ∩ Metric.ball x ρ_ext)
            ≤ hausdorffEuc (N - 1) ((E_ρ \ Metric.ball z s) ∪ (frontier (F_j j) ∩ Metric.ball z s) ∪
                (frontier (F_j j) ∩ Metric.sphere z s) ∪ M_j) := measure_mono hcov
          _ ≤ hausdorffEuc (N - 1) (E_ρ \ Metric.ball z s) +
              hausdorffEuc (N - 1) (frontier (F_j j) ∩ Metric.ball z s) +
              hausdorffEuc (N - 1) (frontier (F_j j) ∩ Metric.sphere z s) +
              hausdorffEuc (N - 1) M_j :=
              le_trans (measure_union_le _ _) (add_le_add
                (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
          _ ≤ hausdorffEuc (N - 1) (E_ρ \ Metric.ball z s) +
              perimeter (F_j j) (Metric.ball z s) +
              hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) := by
              rw [← hFj_perim_eq, hFj_sph0, add_zero]
              exact add_le_add le_rfl hMj_meas
      have hf1 : hausdorffEuc (N - 1) (E_ρ \ Metric.ball z s) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hK_fin_ρ)
      have hf2 : perimeter (F_j j) (Metric.ball z s) ≠ ⊤ := ne_of_lt hFj_lt_top
      have hf3 : hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp) ≠ ⊤ := by
        have hsph_fin : hausdorffEuc (N - 1) (Metric.sphere z s) < ⊤ := by
          rw [(ext.afp00_hausdorff_disk_sphere z ν_x s hs_pos hsep_x.1.1).2]; exact ENNReal.ofReal_lt_top
        exact ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_left.trans Set.sdiff_subset)) hsph_fin)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩, hf3⟩) h1
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hf3, ENNReal.toReal_add hf1 hf2] at h2
    have hpow_R : R ^ (N - 1) = (48 * 100000 : ℝ) ^ (N - 1) * r ^ (N - 1) := by
      dsimp only [R]; rw [mul_pow]
    have hpow_ρ : ρ_ext ^ (N - 1) = (32 * 100000 : ℝ) ^ (N - 1) * r ^ (N - 1) := by
      dsimp only [ρ_ext]; rw [mul_pow]
    rw [hηρ_zero, zero_mul, add_zero] at htr
    rw [hpow_R] at hel_vj_le
    rw [hpow_ρ] at htr
    linarith [htr, hel_nn, hel_vj_le, hE_split, hG_split]
  -- Pass to j → ∞ and cancel the annulus perimeter!
  have hEv_fin : ∀ᶠ j in atTop, perimeter (F_j j) (Metric.ball z s) < ⊤ :=
    hFj_perim_lim.eventually (gt_mem_nhds hF_fin_s)
  have hlim_real_Fj : Tendsto (fun j => (perimeter (F_j j) (Metric.ball z s)).toReal) atTop
      (𝓝 (perimeter F (Metric.ball z s)).toReal) :=
    (ENNReal.tendsto_toReal (ne_of_lt hF_fin_s)).comp hFj_perim_lim
  have hlim_real_symm : Tendsto (fun j => (hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp)).toReal)
      atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hFj_symm_lim
    rw [ENNReal.toReal_zero] at h1
    exact h1
  set Err : ℝ := (CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * A_el * (48 * 100000 * r) ^ α_p +
    h.val (32 * 100000 * r) * (32 * 100000 : ℝ) ^ (N - 1)) * r ^ (N - 1)
  have hErr_nn : 0 ≤ Err := by
    dsimp only [Err]
    have hC0_nn : 0 ≤ CE.C₀ := le_trans (le_of_lt CE.hc₀) CE.hC₀
    have hCL_nn : 0 ≤ ext.C_LL_ext := by linarith [ext.hC_LL_ext]
    have hh_nn : 0 ≤ h.val (32 * 100000 * r) := h.nonneg _ (by positivity)
    positivity
  have hlim_rhs : Tendsto (fun j => (perimeter (F_j j) (Metric.ball z s)).toReal +
      (hausdorffEuc (N - 1) ((Metric.sphere z s \ M.K) ∩ symmDiff (F_j j) Ωp)).toReal + Err)
      atTop (𝓝 ((perimeter F (Metric.ball z s)).toReal + Err)) := by
    have h1 := (hlim_real_Fj.add hlim_real_symm).add_const Err
    simpa [add_zero] using h1
  have hs_real_le : (perimeter Ωp (Metric.ball z s)).toReal ≤ (perimeter F (Metric.ball z s)).toReal + Err := by
    rw [hperim_eq _ Metric.isOpen_ball hBzs_dom]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (hEv_fin.mono fun j hj => hstep_j j hj)
  have hs_enn_le : perimeter Ωp (Metric.ball z s) ≤ perimeter F (Metric.ball z s) + ENNReal.ofReal Err := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt hΩp_fin_s), ← ENNReal.ofReal_toReal (ne_of_lt hF_fin_s),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hErr_nn]
    exact ENNReal.ofReal_le_ofReal hs_real_le
  have hsp1 := hperim_split Ωp hΩp_open.measurableSet hΩp_fin_s
  have hsp2 := hperim_split F hF_meas hF_fin_s
  rw [hred_ann] at hsp2
  have hann_fin : hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball z s \ Metric.ball z r)) ≠ ⊤ := by
    have hsub : reducedBoundary Ωp ∩ (Metric.ball z s \ Metric.ball z r) ⊆ reducedBoundary Ωp ∩ Metric.ball z s :=
      inter_subset_inter_right _ Set.sdiff_subset
    have hlt : hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ Metric.ball z s) < ⊤ := by
      rwa [← ext.afp00_degiorgi_perim Ωp _ Metric.isOpen_ball hΩp_open.measurableSet hΩp_fin_s]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hlt)
  rw [hsp1, hsp2, add_right_comm] at hs_enn_le
  exact (ENNReal.add_le_add_iff_right hann_fin).mp hs_enn_le

private lemma symGrad_shift_eq_ae_open {N : ℕ} {U W : Set (Euc N)}
    (hU : IsOpen U) (hW : IsOpen W) (x₀ : Euc N) (u : Euc N → Euc N)
    (hsub : (fun z => x₀ + z) '' U ⊆ W)
    (hu_U : InW12Loc (fun z => u (x₀ + z)) U) (hu_W : InW12Loc u W) :
    ∀ᵐ z ∂(volume.restrict U), symGrad (fun z => u (x₀ + z)) U z = symGrad u W (x₀ + z) := by
  have hG : HasWeakDerivOn (fun z => u (x₀ + z)) (weakGrad (fun z => u (x₀ + z)) U) U := by
    simp only [weakGrad, hu_U, ↓reduceDIte]; exact (Classical.choose_spec hu_U).1
  have hGu : HasWeakDerivOn u (weakGrad u W) W := by
    simp only [weakGrad, hu_W, ↓reduceDIte]; exact (Classical.choose_spec hu_W).1
  have hmp : MeasurePreserving (fun z : Euc N => x₀ + z) volume volume := measurePreserving_add_left volume x₀
  have hentry : ∀ i j : Fin N, ∀ᵐ z ∂volume, z ∈ U →
      weakGrad (fun z => u (x₀ + z)) U z i j - weakGrad u W (x₀ + z) i j = 0 := fun i j => by
    have hloc_g : LocallyIntegrableOn (fun z => weakGrad u W (x₀ + z) i j) U volume := by
      intro z hz
      obtain ⟨s, hs, hint⟩ := hGu.2.1 i j (x₀ + z) (hsub ⟨z, hz, rfl⟩)
      rw [hW.nhdsWithin_eq (hsub ⟨z, hz, rfl⟩)] at hs
      obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hs
      refine ⟨Metric.ball z ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε), ?_⟩
      have him : (fun t => x₀ + t) '' Metric.ball z ε = Metric.ball (x₀ + z) ε := by
        ext y; simp only [mem_image, Metric.mem_ball, dist_eq_norm]
        exact ⟨by rintro ⟨t, ht, rfl⟩; simpa [add_sub_add_left_eq_sub] using ht,
          fun hy => ⟨y - x₀, by rwa [sub_sub], by abel⟩⟩
      exact (integrableOn_shift_iff x₀ (fun y => weakGrad u W y i j) (Metric.ball z ε)).mpr
        (him ▸ hint.mono_set hB)
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hG.2.1 i j).sub hloc_g)
      fun ψ hψ_cd hψ_cs hψ_sub => ?_
    let ψx : Euc N → ℝ := fun y => ψ (y - x₀)
    have hψx_cd : ContDiff ℝ ∞ ψx := hψ_cd.comp (contDiff_id.sub contDiff_const)
    have hts_eq : tsupport ψx = (fun z => x₀ + z) '' tsupport ψ := by
      have hsupp : Function.support ψx = (fun z => x₀ + z) '' Function.support ψ := by
        ext y; simp only [Function.mem_support, ψx, mem_image]
        exact ⟨fun h => ⟨y - x₀, h, by abel⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
      rw [tsupport, hsupp]; exact ((Homeomorph.addLeft x₀).image_closure (Function.support ψ)).symm
    have hψx_cs : HasCompactSupport ψx := by
      rw [HasCompactSupport, hts_eq]; exact hψ_cs.image (continuous_const.add continuous_id)
    have hψx_sub : tsupport ψx ⊆ W := by rw [hts_eq]; exact (Set.image_mono hψ_sub).trans hsub
    have hfd : ∀ z, fderiv ℝ ψx (x₀ + z) = fderiv ℝ ψ z := fun z => by
      have h1 : HasFDerivAt ψx ((fderiv ℝ ψ ((x₀ + z) - x₀)).comp (ContinuousLinearMap.id ℝ (Euc N))) (x₀ + z) :=
        (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp (x₀ + z)
          ((hasFDerivAt_id (x₀ + z)).sub (hasFDerivAt_const x₀ (x₀ + z)) |>.congr_fderiv (by simp))
      simpa [add_sub_cancel_left] using h1.fderiv
    have hi1 : Integrable (fun z => ψ z • weakGrad (fun z => u (x₀ + z)) U z i j) volume :=
      (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun z hz => by
        by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp
        (by simpa only [smul_eq_mul, mul_comm] using
          ((hG.2.1 i j).integrableOn_compact_subset hψ_sub hψ_cs).smul_continuousOn hψ_cd.continuous.continuousOn hψ_cs)
    have hi2 : Integrable (fun z => ψ z • weakGrad u W (x₀ + z) i j) volume :=
      (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun z hz => by
        by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp
        (by simpa only [smul_eq_mul, mul_comm] using
          (hloc_g.integrableOn_compact_subset hψ_sub hψ_cs).smul_continuousOn hψ_cd.continuous.continuousOn hψ_cs)
    simp_rw [smul_sub]; rw [integral_sub hi1 hi2]
    have he1 : (∫ z, ψ z • weakGrad (fun z => u (x₀ + z)) U z i j) =
        ∫ z in U, weakGrad (fun z => u (x₀ + z)) U z i j * ψ z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hψ_sub h))])]
      exact integral_congr_ae (ae_of_all _ fun z => by simp [smul_eq_mul, mul_comm])
    have he2 : (∫ z, ψ z • weakGrad u W (x₀ + z) i j) =
        ∫ y in W, weakGrad u W y i j * ψx y := by
      have ha : (∫ z, ψ z • weakGrad u W (x₀ + z) i j) =
          ∫ z in U, weakGrad u W (x₀ + z) i j * ψ z := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
          (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hψ_sub h))])]
        exact integral_congr_ae (ae_of_all _ fun z => by simp [smul_eq_mul, mul_comm])
      rw [ha, ← setIntegral_congr_fun hU.measurableSet (fun z _ => by simp [ψx] :
          ∀ z ∈ U, weakGrad u W (x₀ + z) i j * ψx (x₀ + z) =
            weakGrad u W (x₀ + z) i j * ψ z),
        ← hmp.setIntegral_image_emb (Homeomorph.addLeft x₀).measurableEmbedding
          (g := fun y => weakGrad u W y i j * ψx y),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := (fun z => x₀ + z) '' U)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (fun h => hy (by rw [hts_eq] at h; exact Set.image_mono hψ_sub h))]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hψx_sub h))])]
    have he3 : (∫ z in U, u (x₀ + z) i * fderiv ℝ ψ z (EuclideanSpace.single j 1)) =
        ∫ y in W, u y i * fderiv ℝ ψx y (EuclideanSpace.single j 1) := by
      rw [← setIntegral_congr_fun hU.measurableSet (fun z _ => by rw [hfd z] :
          ∀ z ∈ U, u (x₀ + z) i * fderiv ℝ ψx (x₀ + z) (EuclideanSpace.single j 1) =
            u (x₀ + z) i * fderiv ℝ ψ z (EuclideanSpace.single j 1)),
        ← hmp.setIntegral_image_emb (Homeomorph.addLeft x₀).measurableEmbedding
          (g := fun y => u y i * fderiv ℝ ψx y (EuclideanSpace.single j 1)),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := (fun z => x₀ + z) '' U)
          (fun y hy => by
            have hnot : y ∉ tsupport ψx := fun h => hy (by rw [hts_eq] at h; exact Set.image_mono hψ_sub h)
            have h0 : fderiv ℝ ψx y = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport ψx).isOpen_compl.mem_nhds hnot)
                fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
            simp [h0]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
          (fun y hy => by
            have hnot : y ∉ tsupport ψx := fun h => hy (hψx_sub h)
            have h0 : fderiv ℝ ψx y = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport ψx).isOpen_compl.mem_nhds hnot)
                fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
            simp [h0])]
    rw [he1, he2]; linarith [hG.2.2 ψ ⟨hψ_cd, hψ_cs, hψ_sub⟩ i j, hGu.2.2 ψx ⟨hψx_cd, hψx_cs, hψx_sub⟩ i j, he3]
  rw [ae_restrict_iff' hU.measurableSet]
  have hall := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
  filter_upwards [hall] with z hz hzU
  unfold symGrad; congr 1; ext i j; linarith [hz i j hzU]

/-- Weak Euler–Lagrange equation for a zero-gauge Griffith minimizer `M` on one open graph side
`U_side = { z ∈ B(0, ρ₀) : g_s((Q_s z)') < (Q_s z)_N }` shifted to `x_*`, whenever `B(x_*, ρ₀) \ M.K`
splits into `x_* + U_side` and an open complement `V_other` disjoint from `x_* + U_side`. -/
private lemma weak_EL_on_graph_side {N : ℕ} (_hN : 2 ≤ N) {CE : ElasticityTensor N}
    {Ω : Set (Euc N)} (M : GriffithAlmostMinimizer Ω CE zeroGauge)
    {x_star : Euc N} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hCB_sub : Metric.closedBall x_star ρ₀ ⊆ Ω)
    {U_side V_other : Set (Euc N)}
    (hU_open : IsOpen U_side) (hV_open : IsOpen V_other)
    (_hU_sub : U_side ⊆ Metric.ball (0 : Euc N) ρ₀)
    (hsplit : Metric.ball x_star ρ₀ \ M.K = ((fun z => x_star + z) '' U_side) ∪ V_other)
    (hdisj : Disjoint ((fun z => x_star + z) '' U_side) V_other) :
    let u_star : Euc N → Euc N := fun z => M.u (x_star + z)
    InLD u_star U_side ∧
    (∀ φ : Euc N → Euc N, InW12Loc φ U_side →
      (∀ z, z ∉ Metric.ball (0 : Euc N) (3 * ρ₀ / 4) → φ z = 0) →
      IntegrableOn (fun z => frobNormSq (symGrad φ U_side z)) U_side volume →
      (∫ z in U_side, frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z)) = 0) := by
  classical
  have hB_sub : Metric.ball x_star ρ₀ ⊆ Ω := Metric.ball_subset_closedBall.trans hCB_sub
  set u_star : Euc N → Euc N := fun z => M.u (x_star + z)
  set V₁ : Set (Euc N) := (fun z => x_star + z) '' U_side
  have hV₁_open : IsOpen V₁ := by
    have : V₁ = (fun y => y - x_star) ⁻¹' U_side := by
      ext y; simp only [V₁, mem_image, mem_preimage]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy => ⟨y - x_star, hy, by abel⟩⟩
    rw [this]; exact hU_open.preimage (continuous_id.sub continuous_const)
  have hV₁_sub_ΩK : V₁ ⊆ Ω \ M.K := fun y hy => by
    have h1 : y ∈ Metric.ball x_star ρ₀ \ M.K := hsplit.symm ▸ Or.inl hy
    exact ⟨hB_sub h1.1, h1.2⟩
  have hΩK_open : IsOpen (Ω \ M.K) := by
    obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
    have : Ω \ M.K = Ω \ FK := by rw [hKF]; ext y; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [this]; exact M.hΩ_open.sdiff hFK
  -- Helper: translating a W^{1,2}_{loc} function by x_star preserves weakGrad
  have hshift_w12 : ∀ (w : Euc N → Euc N) (W : Set (Euc N)), IsOpen W → InW12Loc w ((fun z => x_star + z) '' W) →
      InW12Loc (fun z => w (x_star + z)) W ∧
      (∀ᵐ z ∂(volume.restrict W), weakGrad (fun z => w (x_star + z)) W z =
        weakGrad w ((fun z => x_star + z) '' W) (x_star + z)) := by
    intro w W hW hw
    set Wx := (fun z => x_star + z) '' W
    have hWx_eq : Wx = (fun y => y - x_star) ⁻¹' W := by
      ext y; simp only [Wx, mem_image, mem_preimage]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy => ⟨y - x_star, hy, by abel⟩⟩
    have hWx_open : IsOpen Wx := hWx_eq ▸ hW.preimage (continuous_id.sub continuous_const)
    have hGw := Classical.choose_spec hw
    let G0 := weakGrad w Wx
    have hG0_spec : HasWeakDerivOn w G0 Wx := by
      dsimp only [G0, weakGrad]; simp only [hw, ↓reduceDIte]; exact hGw.1
    have hG0_L2 : ∀ K : Set (Euc N), IsCompact K → K ⊆ Wx →
        IntegrableOn (fun x => ‖w x‖ ^ 2) K volume ∧ IntegrableOn (fun x => frobNormSq (G0 x)) K volume := by
      dsimp only [G0, weakGrad]; simp only [hw, ↓reduceDIte]; exact hGw.2
    have hmp : MeasurePreserving (fun z : Euc N => x_star + z) volume volume := measurePreserving_add_left volume x_star
    have hhas : HasWeakDerivOn (fun z => w (x_star + z)) (fun z => G0 (x_star + z)) W := by
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨s, hs, hint⟩ := hG0_spec.1 (x_star + z) ⟨z, hz, rfl⟩
        rw [hWx_open.nhdsWithin_eq ⟨z, hz, rfl⟩] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hs
        refine ⟨Metric.ball z ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε), ?_⟩
        have him : (fun t => x_star + t) '' Metric.ball z ε = Metric.ball (x_star + z) ε := by
          ext y; simp only [mem_image, Metric.mem_ball, dist_eq_norm]
          exact ⟨by rintro ⟨t, ht, rfl⟩; simpa [add_sub_add_left_eq_sub] using ht,
            fun hy => ⟨y - x_star, by rwa [sub_sub], by abel⟩⟩
        have h1 : IntegrableOn w (Metric.ball (x_star + z) ε) volume := hint.mono_set hB
        rw [← him] at h1
        exact (integrableOn_shift_iff x_star w (Metric.ball z ε)).mpr h1
      · intro i j z hz
        obtain ⟨s, hs, hint⟩ := hG0_spec.2.1 i j (x_star + z) ⟨z, hz, rfl⟩
        rw [hWx_open.nhdsWithin_eq ⟨z, hz, rfl⟩] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hs
        refine ⟨Metric.ball z ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε), ?_⟩
        have him : (fun t => x_star + t) '' Metric.ball z ε = Metric.ball (x_star + z) ε := by
          ext y; simp only [mem_image, Metric.mem_ball, dist_eq_norm]
          exact ⟨by rintro ⟨t, ht, rfl⟩; simpa [add_sub_add_left_eq_sub] using ht,
            fun hy => ⟨y - x_star, by rwa [sub_sub], by abel⟩⟩
        have h1 : IntegrableOn (fun y => G0 y i j) (Metric.ball (x_star + z) ε) volume := hint.mono_set hB
        rw [← him] at h1
        exact (integrableOn_shift_iff x_star (fun y => G0 y i j) (Metric.ball z ε)).mpr h1
      · intro ψ ⟨hψ_cd, hψ_cs, hψ_sub⟩ i j
        let ψx : Euc N → ℝ := fun y => ψ (y - x_star)
        have hψx_cd : ContDiff ℝ ∞ ψx := hψ_cd.comp (contDiff_id.sub contDiff_const)
        have hts_eq : tsupport ψx = (fun z => x_star + z) '' tsupport ψ := by
          have hsupp : Function.support ψx = (fun z => x_star + z) '' Function.support ψ := by
            ext y; simp only [Function.mem_support, ψx, mem_image]
            exact ⟨fun h => ⟨y - x_star, h, by abel⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
          rw [tsupport, hsupp]
          exact ((Homeomorph.addLeft x_star).image_closure (Function.support ψ)).symm
        have hψx_cs : HasCompactSupport ψx := by
          rw [HasCompactSupport, hts_eq]; exact hψ_cs.image (continuous_const.add continuous_id)
        have hψx_sub : tsupport ψx ⊆ Wx := by rw [hts_eq]; exact Set.image_mono hψ_sub
        have hfd : ∀ z, fderiv ℝ ψx (x_star + z) = fderiv ℝ ψ z := fun z => by
          have h1 : HasFDerivAt ψx ((fderiv ℝ ψ ((x_star + z) - x_star)).comp (ContinuousLinearMap.id ℝ (Euc N))) (x_star + z) :=
            (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp (x_star + z)
              ((hasFDerivAt_id (x_star + z)).sub (hasFDerivAt_const x_star (x_star + z)) |>.congr_fderiv (by simp))
          simpa [add_sub_cancel_left] using h1.fderiv
        have hL : (∫ z in W, w (x_star + z) i * fderiv ℝ ψ z (EuclideanSpace.single j 1)) =
            ∫ y in Wx, w y i * fderiv ℝ ψx y (EuclideanSpace.single j 1) := by
          have heq := hmp.setIntegral_image_emb (Homeomorph.addLeft x_star).measurableEmbedding
            (fun y => w y i * fderiv ℝ ψx y (EuclideanSpace.single j 1)) W
          rw [show (fun z => x_star + z) '' W = Wx from rfl] at heq
          rw [heq]
          exact setIntegral_congr_fun hW.measurableSet fun z _ => by rw [hfd z]
        have hR : (∫ z in W, G0 (x_star + z) i j * ψ z) = ∫ y in Wx, G0 y i j * ψx y := by
          have heq := hmp.setIntegral_image_emb (Homeomorph.addLeft x_star).measurableEmbedding
            (fun y => G0 y i j * ψx y) W
          rw [show (fun z => x_star + z) '' W = Wx from rfl] at heq
          rw [heq]
          exact setIntegral_congr_fun hW.measurableSet fun z _ => by simp [ψx]
        rw [hL, hR]; exact hG0_spec.2.2 ψx ⟨hψx_cd, hψx_cs, hψx_sub⟩ i j
    have hw_shift : InW12Loc (fun z => w (x_star + z)) W := by
      refine ⟨fun z => G0 (x_star + z), hhas, fun K hK hKsub => ?_⟩
      have hK' := hG0_L2 ((fun z => x_star + z) '' K) (hK.image (continuous_const.add continuous_id)) (Set.image_mono hKsub)
      exact ⟨(integrableOn_shift_iff x_star (fun x => ‖w x‖ ^ 2) K).mpr hK'.1,
        (integrableOn_shift_iff x_star (fun x => frobNormSq (G0 x)) K).mpr hK'.2⟩
    refine ⟨hw_shift, ?_⟩
    have hG_cur : HasWeakDerivOn (fun z => w (x_star + z)) (weakGrad (fun z => w (x_star + z)) W) W := by
      simp only [weakGrad, hw_shift, ↓reduceDIte]; exact (Classical.choose_spec hw_shift).1
    have hentry : ∀ i j : Fin N, ∀ᵐ z ∂volume, z ∈ W → weakGrad (fun z => w (x_star + z)) W z i j - G0 (x_star + z) i j = 0 := by
      intro i j
      refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hG_cur.2.1 i j).sub (hhas.2.1 i j)) fun ψ hψ_cd hψ_cs hψ_sub => ?_
      have htest : IsSmoothTestFun W ψ := ⟨hψ_cd, hψ_cs, hψ_sub⟩
      have h1 : Integrable (fun z => ψ z • weakGrad (fun z => w (x_star + z)) W z i j) volume :=
        (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun z hz => by
          by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp
          (by simpa only [smul_eq_mul, mul_comm] using
            ((hG_cur.2.1 i j).integrableOn_compact_subset hψ_sub hψ_cs).smul_continuousOn hψ_cd.continuous.continuousOn hψ_cs)
      have h2 : Integrable (fun z => ψ z • G0 (x_star + z) i j) volume :=
        (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun z hz => by
          by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp
          (by simpa only [smul_eq_mul, mul_comm] using
            ((hhas.2.1 i j).integrableOn_compact_subset hψ_sub hψ_cs).smul_continuousOn hψ_cd.continuous.continuousOn hψ_cs)
      simp_rw [smul_sub]
      rw [integral_sub h1 h2]
      have he1 : (∫ z, ψ z • weakGrad (fun z => w (x_star + z)) W z i j) =
          ∫ z in W, weakGrad (fun z => w (x_star + z)) W z i j * ψ z := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
          (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hψ_sub h))])]
        exact integral_congr_ae (ae_of_all _ fun z => by simp [smul_eq_mul, mul_comm])
      have he2 : (∫ z, ψ z • G0 (x_star + z) i j) = ∫ z in W, G0 (x_star + z) i j * ψ z := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
          (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hψ_sub h))])]
        exact integral_congr_ae (ae_of_all _ fun z => by simp [smul_eq_mul, mul_comm])
      rw [he1, he2]; linarith [hG_cur.2.2 ψ htest i j, hhas.2.2 ψ htest i j]
    rw [ae_restrict_iff' hW.measurableSet]
    have hall := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
    filter_upwards [hall] with z hz hzW
    ext i j; linarith [hz i j hzW]
  -- Restrict M.u to V₁ ⊆ Ω \ M.K, then shift to U_side
  have hu_V₁ : InW12Loc M.u V₁ := by
    obtain ⟨G, hG, hG_L2⟩ := M.hu_w12
    refine ⟨G, ⟨hG.1.mono_set hV₁_sub_ΩK, fun i j => (hG.2.1 i j).mono_set hV₁_sub_ΩK, fun φ hφ i j => ?_⟩,
      fun K hK hKsub => hG_L2 K hK (hKsub.trans hV₁_sub_ΩK)⟩
    have htest : IsSmoothTestFun (Ω \ M.K) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hV₁_sub_ΩK⟩
    have hdiv0 : ∀ y ∉ V₁, fderiv ℝ φ y = 0 := fun y hy =>
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hy (hφ.2.2 h)))
          fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
    have hφ0 : ∀ y ∉ V₁, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hφ.2.2 h)
    have hL : (∫ y in V₁, M.u y i * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
        ∫ y in Ω \ M.K, M.u y i * fderiv ℝ φ y (EuclideanSpace.single j 1) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := V₁) (fun y hy => by simp [hdiv0 y hy]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K) (fun y hy => by simp [hdiv0 y (fun h => hy (hV₁_sub_ΩK h))])]
    have hR : (∫ y in V₁, G y i j * φ y) = ∫ y in Ω \ M.K, G y i j * φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := V₁) (fun y hy => by simp [hφ0 y hy]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K) (fun y hy => by simp [hφ0 y (fun h => hy (hV₁_sub_ΩK h))])]
    rw [hL, hR]; exact hG.2.2 φ htest i j
  obtain ⟨hu_star_w12, hu_star_wg⟩ := hshift_w12 M.u U_side hU_open hu_V₁
  have hwg_V₁_ΩK := weakGrad_eq_ae_on_open hV₁_open subset_rfl hV₁_sub_ΩK
    hu_V₁ M.hu_w12 (ae_of_all _ fun _ => rfl)
  have hu_star_sym_ae : ∀ᵐ z ∂(volume.restrict U_side),
      symGrad u_star U_side z = symGrad M.u (Ω \ M.K) (x_star + z) := by
    have hmp : MeasurePreserving (fun z : Euc N => x_star + z) volume volume := measurePreserving_add_left volume x_star
    have hwg_pull : ∀ᵐ z ∂(volume.restrict U_side),
        weakGrad M.u V₁ (x_star + z) = weakGrad M.u (Ω \ M.K) (x_star + z) := by
      have h1 := (ae_restrict_iff' hV₁_open.measurableSet).mp hwg_V₁_ΩK
      rw [ae_restrict_iff' hU_open.measurableSet]
      have h2 := hmp.quasiMeasurePreserving.ae h1
      filter_upwards [h2] with z hz hzU
      exact hz ⟨z, hzU, rfl⟩
    filter_upwards [hu_star_wg, hwg_pull] with z h1 h2
    simp only [symGrad, u_star]
    rw [h1]; exact congrArg symPart h2
  have hmp : MeasurePreserving (fun z : Euc N => x_star + z) volume volume := measurePreserving_add_left volume x_star
  have hBρ_fin := M.hloc_fin (Metric.ball x_star ρ₀) Metric.isOpen_ball
    (closure_ball_subset_closedBall.trans hCB_sub)
    ((isCompact_closedBall x_star ρ₀).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
  have hu_V₁_int : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y)) V₁ volume :=
    hBρ_fin.1.mono_set (fun y hy => hsplit.symm ▸ Or.inl hy)
  have hu_star_int : IntegrableOn (fun z => frobNormSq (symGrad u_star U_side z)) U_side volume := by
    have h1 : IntegrableOn (fun z => frobNormSq (symGrad M.u (Ω \ M.K) (x_star + z))) U_side volume :=
      (integrableOn_shift_iff x_star (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y)) U_side).mpr hu_V₁_int
    exact h1.congr_fun_ae (Filter.Eventually.mono hu_star_sym_ae fun z hz => by dsimp only; rw [hz])
  refine ⟨⟨hu_star_w12, hu_star_int⟩, ?_⟩
  intro φ hφ_w12 hφ_supp hφ_int
  set Gφ := weakGrad φ U_side
  have hGφ_spec : HasWeakDerivOn φ Gφ U_side := by
    simp only [Gφ, weakGrad, hφ_w12, ↓reduceDIte]; exact (Classical.choose_spec hφ_w12).1
  have hGφ_L2 : ∀ K : Set (Euc N), IsCompact K → K ⊆ U_side →
      IntegrableOn (fun x => ‖φ x‖ ^ 2) K volume ∧ IntegrableOn (fun x => frobNormSq (Gφ x)) K volume := by
    simp only [Gφ, weakGrad, hφ_w12, ↓reduceDIte]; exact (Classical.choose_spec hφ_w12).2
  -- Gφ = 0 a.e. on U_side \ closedBall 0 (3 * ρ₀ / 4)
  have hGφ_zero_out : ∀ᵐ z ∂(volume.restrict (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4))), Gφ z = 0 := by
    have hopen_out : IsOpen (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)) := hU_open.sdiff Metric.isClosed_closedBall
    have h0_w12 : InW12Loc (0 : Euc N → Euc N) (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)) :=
      ⟨0, ⟨locallyIntegrableOn_const 0, fun _ _ => locallyIntegrableOn_const 0, fun ψ _ _ _ => by simp⟩,
        fun K _ _ => ⟨by simp, by simp [frobNormSq, frobInner]⟩⟩
    have hwg := weakGrad_eq_ae_on_open hopen_out Set.sdiff_subset subset_rfl hφ_w12 h0_w12
      (by
        rw [ae_restrict_iff' hopen_out.measurableSet]
        exact ae_of_all _ fun z ⟨_, hznot⟩ => hφ_supp z fun h => hznot (Metric.ball_subset_closedBall h))
    have hwg0 : ∀ᵐ z ∂(volume.restrict (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4))),
        weakGrad (0 : Euc N → Euc N) (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)) z = 0 := by
      have hG0 : HasWeakDerivOn (0 : Euc N → Euc N)
          (weakGrad (0 : Euc N → Euc N) (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)))
          (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)) := by
        simp only [weakGrad, h0_w12, ↓reduceDIte]; exact (Classical.choose_spec h0_w12).1
      have hentry : ∀ i j : Fin N, ∀ᵐ z ∂volume, z ∈ U_side \ Metric.closedBall 0 (3 * ρ₀ / 4) →
          weakGrad (0 : Euc N → Euc N) (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)) z i j = 0 := fun i j =>
        hopen_out.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG0.2.1 i j) fun ψ hψ_cd hψ_cs hψ_sub => by
          have heq : (∫ z, ψ z • weakGrad (0 : Euc N → Euc N) (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)) z i j) =
              ∫ z in U_side \ Metric.closedBall 0 (3 * ρ₀ / 4),
                weakGrad (0 : Euc N → Euc N) (U_side \ Metric.closedBall 0 (3 * ρ₀ / 4)) z i j * ψ z := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U_side \ Metric.closedBall 0 (3 * ρ₀ / 4))
              (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hψ_sub h))])]
            exact integral_congr_ae (ae_of_all _ fun z => by simp [smul_eq_mul, mul_comm])
          rw [heq]; have h := hG0.2.2 ψ ⟨hψ_cd, hψ_cs, hψ_sub⟩ i j; simp at h; linarith
      rw [ae_restrict_iff' hopen_out.measurableSet]
      have hall := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
      filter_upwards [hall] with z hz hzin; ext i j; exact hz i j hzin
    filter_upwards [hwg, hwg0] with z h1 h2; exact h1.trans h2
  -- Extend φ and Gφ by 0 outside V₁ to Ω \ M.K
  let φ_ext : Euc N → Euc N := fun y => if y ∈ V₁ then φ (y - x_star) else 0
  let G_ext : Euc N → Mat N := fun y => if y ∈ V₁ then Gφ (y - x_star) else 0
  have hV₁_eq : V₁ = (fun y => y - x_star) ⁻¹' U_side := by
    ext y; simp only [V₁, mem_image, mem_preimage]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy => ⟨y - x_star, hy, by abel⟩⟩
  have hV₁_mem : ∀ y, y ∈ V₁ → y - x_star ∈ U_side := fun y hy => by
    rcases hy with ⟨z, hz, rfl⟩; simpa using hz
  have hsplit_mem : ∀ y, y ∈ Metric.ball x_star ρ₀ → y ∉ M.K → y ∈ V₁ ∨ y ∈ V_other := fun y h1 h2 => by
    have h : y ∈ Metric.ball x_star ρ₀ \ M.K := ⟨h1, h2⟩
    rwa [hsplit] at h
  have hφ_ext_zero_out : ∀ y, y ∉ Metric.ball x_star (3 * ρ₀ / 4) → φ_ext y = 0 := fun y hy => by
    dsimp only [φ_ext]; split_ifs with h1
    · apply hφ_supp; intro hB; apply hy
      rw [Metric.mem_ball, dist_eq_norm]; simpa [Metric.mem_ball, dist_zero_right] using hB
    · rfl
  have hG_ext_zero_out : ∀ᵐ y ∂(volume.restrict ((Ω \ M.K) \ Metric.closedBall x_star (3 * ρ₀ / 4))), G_ext y = 0 := by
    have h1 := (ae_restrict_iff' (hU_open.sdiff Metric.isClosed_closedBall).measurableSet).mp hGφ_zero_out
    have hmp_sub : MeasurePreserving (fun y : Euc N => y - x_star) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-x_star)
    rw [ae_restrict_iff' (hΩK_open.sdiff Metric.isClosed_closedBall).measurableSet]
    filter_upwards [hmp_sub.quasiMeasurePreserving.ae h1] with y hy ⟨_, hynot⟩
    dsimp only [G_ext]; split_ifs with hy1
    · apply hy; refine ⟨hV₁_mem y hy1, fun hcb => hynot ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]; simpa [Metric.mem_closedBall, dist_zero_right] using hcb
    · rfl
  have hφ_ext_has : HasWeakDerivOn φ_ext G_ext (Ω \ M.K) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      by_cases hy1 : y ∈ V₁
      · obtain ⟨s, hs, hint⟩ := hGφ_spec.1 (y - x_star) (hV₁_mem y hy1)
        rw [hU_open.nhdsWithin_eq (hV₁_mem y hy1)] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hU_open.mem_nhds (hV₁_mem y hy1)))
        refine ⟨Metric.ball y ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hε), ?_⟩
        have him : (fun z => x_star + z) '' Metric.ball (y - x_star) ε = Metric.ball y ε := by
          ext w; simp only [mem_image, Metric.mem_ball, dist_eq_norm]
          exact ⟨by rintro ⟨z, hz, rfl⟩; simpa [sub_sub_eq_add_sub, add_comm] using hz,
            fun hw => ⟨w - x_star, by simpa [sub_sub_sub_cancel_right] using hw, by abel⟩⟩
        have hsubV : Metric.ball y ε ⊆ V₁ := by
          rw [← him]; rintro _ ⟨z, hz, rfl⟩; exact ⟨z, (hB hz).2, rfl⟩
        have h_im : IntegrableOn (fun w => φ (w - x_star)) (Metric.ball y ε) volume := by
          rw [← him, ← integrableOn_shift_iff x_star]
          simpa [add_sub_cancel_left] using hint.mono_set (hB.trans inter_subset_left)
        exact h_im.congr_fun (fun w hw => by simp [φ_ext, hsubV hw]) measurableSet_ball
      · by_cases hyB : y ∈ Metric.ball x_star ρ₀
        · have hyV2 : y ∈ V_other := (hsplit_mem y hyB hy.2).resolve_left hy1
          obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hV_open y hyV2
          refine ⟨Metric.ball y ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hε),
            (integrableOn_zero (μ := volume) (s := Metric.ball y ε)).congr_fun
              (fun w hw => by simp [φ_ext, Set.disjoint_right.mp hdisj (hB hw)]) measurableSet_ball⟩
        · have hy_ge : ρ₀ ≤ dist y x_star := not_lt.mp hyB
          refine ⟨Metric.ball y (ρ₀ / 8), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (by positivity)),
            (integrableOn_zero (μ := volume) (s := Metric.ball y (ρ₀ / 8))).congr_fun (fun w hw => by
              have hnot : w ∉ Metric.ball x_star (3 * ρ₀ / 4) := fun h => by
                rw [Metric.mem_ball] at hw h
                have htri := dist_triangle y w x_star
                rw [dist_comm y w] at htri; linarith
              exact (hφ_ext_zero_out w hnot).symm) measurableSet_ball⟩
    · intro i j y hy
      by_cases hy1 : y ∈ V₁
      · obtain ⟨s, hs, hint⟩ := hGφ_spec.2.1 i j (y - x_star) (hV₁_mem y hy1)
        rw [hU_open.nhdsWithin_eq (hV₁_mem y hy1)] at hs
        obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hU_open.mem_nhds (hV₁_mem y hy1)))
        refine ⟨Metric.ball y ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hε), ?_⟩
        have him : (fun z => x_star + z) '' Metric.ball (y - x_star) ε = Metric.ball y ε := by
          ext w; simp only [mem_image, Metric.mem_ball, dist_eq_norm]
          exact ⟨by rintro ⟨z, hz, rfl⟩; simpa [sub_sub_eq_add_sub, add_comm] using hz,
            fun hw => ⟨w - x_star, by simpa [sub_sub_sub_cancel_right] using hw, by abel⟩⟩
        have hsubV : Metric.ball y ε ⊆ V₁ := by
          rw [← him]; rintro _ ⟨z, hz, rfl⟩; exact ⟨z, (hB hz).2, rfl⟩
        have h_im : IntegrableOn (fun w => Gφ (w - x_star) i j) (Metric.ball y ε) volume := by
          rw [← him, ← integrableOn_shift_iff x_star]
          simpa [add_sub_cancel_left] using hint.mono_set (hB.trans inter_subset_left)
        exact h_im.congr_fun (fun w hw => by simp [G_ext, hsubV hw]) measurableSet_ball
      · by_cases hyB : y ∈ Metric.ball x_star ρ₀
        · have hyV2 : y ∈ V_other := (hsplit_mem y hyB hy.2).resolve_left hy1
          obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hV_open y hyV2
          refine ⟨Metric.ball y ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hε),
            (integrableOn_zero (μ := volume) (s := Metric.ball y ε)).congr_fun
              (fun w hw => by simp [G_ext, Set.disjoint_right.mp hdisj (hB hw)]) measurableSet_ball⟩
        · have hy_ge : ρ₀ ≤ dist y x_star := not_lt.mp hyB
          refine ⟨Metric.ball y (ρ₀ / 8) ∩ (Ω \ M.K),
            mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Metric.ball_mem_nhds y (by positivity)) (hΩK_open.mem_nhds hy)), ?_⟩
          have hsub_out : Metric.ball y (ρ₀ / 8) ∩ (Ω \ M.K) ⊆ (Ω \ M.K) \ Metric.closedBall x_star (3 * ρ₀ / 4) :=
            fun w ⟨hwB, hwΩ⟩ => ⟨hwΩ, fun hcb => by
              rw [Metric.mem_ball] at hwB; rw [Metric.mem_closedBall] at hcb
              have htri := dist_triangle y w x_star
              rw [dist_comm y w] at htri; linarith⟩
          refine (integrableOn_zero (μ := volume) (s := Metric.ball y (ρ₀ / 8) ∩ (Ω \ M.K))).congr_fun_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_out hG_ext_zero_out] with w hw
          simp [hw]
    · intro ψ ⟨hψ_cd, hψ_cs, hψ_sub⟩ i j
      -- Bump split ψ = ψ₁ + ψ₂ with b = 1 on closedBall x_star (3 ρ₀ / 4) and tsupport b = closedBall x_star (7 ρ₀ / 8)
      let b : ContDiffBump x_star := ⟨3 * ρ₀ / 4, 7 * ρ₀ / 8, by positivity, by linarith⟩
      let ψ₁ : Euc N → ℝ := fun y => b y * ψ y
      let ψ₂ : Euc N → ℝ := fun y => (1 - b y) * ψ y
      have hψ1_cd : ContDiff ℝ ∞ ψ₁ := b.contDiff.mul hψ_cd
      have hψ2_cd : ContDiff ℝ ∞ ψ₂ := (contDiff_const.sub b.contDiff).mul hψ_cd
      have hψ1_ts_sub : tsupport ψ₁ ⊆ Metric.closedBall x_star (7 * ρ₀ / 8) ∩ (Ω \ M.K) := by
        intro y hy
        have h1 : y ∈ tsupport b := tsupport_mul_subset_left hy
        rw [b.tsupport_eq] at h1
        exact ⟨h1, hψ_sub (tsupport_mul_subset_right hy)⟩
      -- Restrict ψ₁ to U_side via ψ₁_side(z) = if z ∈ U_side then ψ₁(x_star + z) else 0
      let ψ₁_s : Euc N → ℝ := fun z => if z ∈ U_side then ψ₁ (x_star + z) else 0
      have hψ1_s_cd : ContDiff ℝ ∞ ψ₁_s := by
        refine contDiff_iff_contDiffAt.mpr fun z => ?_
        by_cases hz : z ∈ U_side
        · exact (hψ1_cd.comp ((contDiff_const (c := x_star)).add contDiff_id)).contDiffAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw => by simp [ψ₁_s, hw])
        · by_cases hxV2 : x_star + z ∈ V_other
          · have hopen_p : IsOpen ((fun w => x_star + w) ⁻¹' V_other) := hV_open.preimage (continuous_const.add continuous_id)
            exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hopen_p.mem_nhds hxV2) fun w hw => by
                have hnot : w ∉ U_side := fun h => Set.disjoint_left.mp hdisj ⟨w, h, rfl⟩ hw
                simp [ψ₁_s, hnot])
          · have hnot_ts : x_star + z ∉ tsupport ψ₁ := fun h => by
              obtain ⟨hcb, hΩ⟩ := hψ1_ts_sub h
              have hB : x_star + z ∈ Metric.ball x_star ρ₀ :=
                Metric.closedBall_subset_ball (by linarith) hcb
              rcases hsplit_mem _ hB hΩ.2 with h1 | h2
              · rcases h1 with ⟨w, hw, heq⟩; exact hz (by have : w = z := add_left_cancel heq; rwa [← this])
              · exact hxV2 h2
            have hopen_p : IsOpen ((fun w => x_star + w) ⁻¹' (tsupport ψ₁)ᶜ) :=
              (isClosed_tsupport ψ₁).isOpen_compl.preimage (continuous_const.add continuous_id)
            exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hopen_p.mem_nhds hnot_ts) fun w hw => by
                dsimp only [ψ₁_s]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hw])
      have hψ1_s_ts : tsupport ψ₁_s ⊆ (fun w => x_star + w) ⁻¹' (tsupport ψ₁ \ V_other) := by
        have hcl : IsClosed ((fun w => x_star + w) ⁻¹' (tsupport ψ₁ \ V_other)) :=
          ((isClosed_tsupport ψ₁).sdiff hV_open).preimage (continuous_const.add continuous_id)
        refine closure_minimal (fun z hz => ?_) hcl
        have hzU : z ∈ U_side := by by_contra hnot; exact hz (by simp [ψ₁_s, hnot])
        exact ⟨subset_closure (by simpa [ψ₁_s, hzU] using hz), Set.disjoint_left.mp hdisj ⟨z, hzU, rfl⟩⟩
      have hψ1_cs : HasCompactSupport ψ₁ := hψ_cs.mul_left
      have hψ1_s_cs : HasCompactSupport ψ₁_s := by
        have hcmp : IsCompact ((fun w => x_star + w) ⁻¹' tsupport ψ₁) := by
          have : (fun w => x_star + w) ⁻¹' tsupport ψ₁ = (fun y => y - x_star) '' tsupport ψ₁ := by
            ext z; simp only [mem_preimage, mem_image]
            exact ⟨fun h => ⟨x_star + z, h, by abel⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
          rw [this]; exact hψ1_cs.image (continuous_id.sub continuous_const)
        exact hcmp.of_isClosed_subset isClosed_closure (hψ1_s_ts.trans (preimage_mono Set.sdiff_subset))
      have hψ1_s_sub : tsupport ψ₁_s ⊆ U_side := fun z hz => by
        obtain ⟨hts, hnotV⟩ := hψ1_s_ts hz
        obtain ⟨hcb, hΩ⟩ := hψ1_ts_sub hts
        have hB : x_star + z ∈ Metric.ball x_star ρ₀ := Metric.closedBall_subset_ball (by linarith) hcb
        rcases (hsplit_mem _ hB hΩ.2).resolve_right hnotV with ⟨w, hw, heq⟩
        have : w = z := add_left_cancel heq; rwa [← this]
      -- On V₁ ∩ B(x_star, 3 ρ₀ / 4), ψ = ψ₁ and fderiv ψ = fderiv ψ₁!
      have hψ_eq_ψ1_on : ∀ y ∈ Metric.ball x_star (3 * ρ₀ / 4),
          ψ y = ψ₁ y ∧ fderiv ℝ ψ y = fderiv ℝ ψ₁ y := fun y hy => by
        have hev : ψ =ᶠ[𝓝 y] ψ₁ := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun w hw => by
          dsimp only [ψ₁]; rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_mul]
        exact ⟨hev.eq_of_nhds, hev.fderiv_eq⟩
      have hfd_s : ∀ z ∈ U_side, fderiv ℝ ψ₁_s z = fderiv ℝ ψ₁ (x_star + z) := fun z hz => by
        have hev : ψ₁_s =ᶠ[𝓝 z] (fun w => ψ₁ (x_star + w)) :=
          Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw => by simp [ψ₁_s, hw]
        rw [hev.fderiv_eq]
        have h1 : HasFDerivAt (fun w => ψ₁ (x_star + w))
            ((fderiv ℝ ψ₁ (x_star + z)).comp (ContinuousLinearMap.id ℝ (Euc N))) z :=
          (hψ1_cd.differentiable (by simp) _).hasFDerivAt.comp z
            ((hasFDerivAt_const x_star z).add (hasFDerivAt_id z) |>.congr_fderiv (by simp))
        simpa using h1.fderiv
      -- Reduce both integrals over Ω \ M.K to integrals over U_side via V₁ ∩ B(x_star, 3 ρ₀ / 4)!
      have hL_eq : (∫ y in Ω \ M.K, φ_ext y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) =
          ∫ z in U_side, φ z i * fderiv ℝ ψ₁_s z (EuclideanSpace.single j 1) := by
        have h1 : (∫ y in Ω \ M.K, φ_ext y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) =
            ∫ y in V₁, φ_ext y i * fderiv ℝ ψ y (EuclideanSpace.single j 1) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
                (fun y hy => by have hnot : y ∉ V₁ := fun h => hy (hV₁_sub_ΩK h); simp [φ_ext, hnot]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := V₁)
                (fun y hy => by simp [φ_ext, hy])]
        rw [h1]
        have heq := hmp.setIntegral_image_emb (Homeomorph.addLeft x_star).measurableEmbedding
          (fun y => φ_ext y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) U_side
        rw [show (fun z => x_star + z) '' U_side = V₁ from rfl] at heq
        rw [heq]
        refine setIntegral_congr_fun hU_open.measurableSet fun z hz => ?_
        have hx1 : x_star + z ∈ V₁ := ⟨z, hz, rfl⟩
        simp only [φ_ext, hx1, ↓reduceIte, add_sub_cancel_left]
        by_cases hzB : z ∈ Metric.ball (0 : Euc N) (3 * ρ₀ / 4)
        · have hxB : x_star + z ∈ Metric.ball x_star (3 * ρ₀ / 4) := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            simpa [Metric.mem_ball, dist_zero_right] using hzB
          rw [(hψ_eq_ψ1_on _ hxB).2, hfd_s z hz]
        · rw [hφ_supp z hzB]; simp
      have hR_eq : (∫ y in Ω \ M.K, G_ext y i j * ψ y) = ∫ z in U_side, Gφ z i j * ψ₁_s z := by
        have h1 : (∫ y in Ω \ M.K, G_ext y i j * ψ y) = ∫ y in V₁, G_ext y i j * ψ y := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
                (fun y hy => by have hnot : y ∉ V₁ := fun h => hy (hV₁_sub_ΩK h); simp [G_ext, hnot]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := V₁)
                (fun y hy => by simp [G_ext, hy])]
        rw [h1]
        have heq := hmp.setIntegral_image_emb (Homeomorph.addLeft x_star).measurableEmbedding
          (fun y => G_ext y i j * ψ y) U_side
        rw [show (fun z => x_star + z) '' U_side = V₁ from rfl] at heq
        rw [heq]
        refine setIntegral_congr_ae hU_open.measurableSet ?_
        have hzero_ae := (ae_restrict_iff' (hU_open.sdiff Metric.isClosed_closedBall).measurableSet).mp hGφ_zero_out
        -- Also sphere 0 (3 ρ₀ / 4) has volume 0
        have : Nontrivial (Euc N) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h => by
          have := congrArg (fun v : Euc N => v.ofLp ⟨0, by omega⟩) h
          simp [EuclideanSpace.single] at this⟩⟩
        have hsph0 : volume (Metric.sphere (0 : Euc N) (3 * ρ₀ / 4)) = 0 :=
          Measure.addHaar_sphere volume 0 (3 * ρ₀ / 4)
        have hnot_sph : ∀ᵐ z ∂volume, z ∉ Metric.sphere (0 : Euc N) (3 * ρ₀ / 4) := by
          rw [ae_iff]; simp only [Classical.not_not]; exact hsph0
        filter_upwards [hzero_ae, hnot_sph] with z hz0 hzsph hzU
        have hx1 : x_star + z ∈ V₁ := ⟨z, hzU, rfl⟩
        simp only [G_ext, hx1, ↓reduceIte, add_sub_cancel_left]
        by_cases hzB : z ∈ Metric.ball (0 : Euc N) (3 * ρ₀ / 4)
        · have hxB : x_star + z ∈ Metric.ball x_star (3 * ρ₀ / 4) := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            simpa [Metric.mem_ball, dist_zero_right] using hzB
          rw [(hψ_eq_ψ1_on _ hxB).1]; simp [ψ₁_s, hzU]
        · have hznotcb : z ∉ Metric.closedBall (0 : Euc N) (3 * ρ₀ / 4) := fun hcb =>
            hzsph (le_antisymm (Metric.mem_closedBall.mp hcb) (not_lt.mp hzB))
          rw [hz0 ⟨hzU, hznotcb⟩]; simp
      rw [hL_eq, hR_eq]
      exact hGφ_spec.2.2 ψ₁_s ⟨hψ1_s_cd, hψ1_s_cs, hψ1_s_sub⟩ i j
  have hφ_ext_L2 : ∀ K : Set (Euc N), IsCompact K → K ⊆ Ω \ M.K →
      IntegrableOn (fun y => ‖φ_ext y‖ ^ 2) K volume ∧ IntegrableOn (fun y => frobNormSq (G_ext y)) K volume := by
    intro K hK hKsub
    let K_in : Set (Euc N) := (K ∩ Metric.closedBall x_star (3 * ρ₀ / 4)) \ V_other
    have hKin_comp : IsCompact K_in := (hK.inter_right Metric.isClosed_closedBall).diff hV_open
    have hKin_sub_V1 : K_in ⊆ V₁ := fun y ⟨⟨hyK, hycb⟩, hynotV⟩ =>
      (hsplit_mem y (Metric.closedBall_subset_ball (by linarith) hycb) (hKsub hyK).2).resolve_right hynotV
    have hKin_shift_comp : IsCompact ((fun y => y - x_star) '' K_in) :=
      hKin_comp.image (continuous_id.sub continuous_const)
    have hKin_shift_sub : (fun y => y - x_star) '' K_in ⊆ U_side := by
      rintro _ ⟨y, hy, rfl⟩; exact hV₁_mem y (hKin_sub_V1 hy)
    have hKin_im : (fun z => x_star + z) '' ((fun y => y - x_star) '' K_in) = K_in := by
      ext y; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
        fun hy => ⟨y - x_star, ⟨y, hy, rfl⟩, by abel⟩⟩
    have hL2_in := hGφ_L2 _ hKin_shift_comp hKin_shift_sub
    have hφ_in : IntegrableOn (fun y => ‖φ_ext y‖ ^ 2) K_in volume := by
      have h1 : IntegrableOn (fun y => ‖φ (y - x_star)‖ ^ 2) K_in volume := by
        rw [← hKin_im, ← integrableOn_shift_iff x_star]; simpa [add_sub_cancel_left] using hL2_in.1
      exact h1.congr_fun (fun y hy => by simp [φ_ext, hKin_sub_V1 hy]) hKin_comp.isClosed.measurableSet
    have hG_in : IntegrableOn (fun y => frobNormSq (G_ext y)) K_in volume := by
      have h1 : IntegrableOn (fun y => frobNormSq (Gφ (y - x_star))) K_in volume := by
        rw [← hKin_im, ← integrableOn_shift_iff x_star]; simpa [add_sub_cancel_left] using hL2_in.2
      exact h1.congr_fun (fun y hy => by simp [G_ext, hKin_sub_V1 hy]) hKin_comp.isClosed.measurableSet
    have hK_un : K = K_in ∪ (K \ K_in) := (Set.union_sdiff_cancel (Set.sdiff_subset.trans inter_subset_left)).symm
    have hφ_out : IntegrableOn (fun y => ‖φ_ext y‖ ^ 2) (K \ K_in) volume := by
      refine (integrableOn_zero (μ := volume) (s := K \ K_in)).congr_fun (fun y ⟨hyK, hynin⟩ => ?_)
        (hK.isClosed.measurableSet.diff hKin_comp.isClosed.measurableSet)
      by_cases hyB : y ∈ Metric.ball x_star (3 * ρ₀ / 4)
      · have hyV : y ∈ V_other := by
          by_contra hnotV; exact hynin ⟨⟨hyK, Metric.ball_subset_closedBall hyB⟩, hnotV⟩
        simp [φ_ext, Set.disjoint_right.mp hdisj hyV]
      · simp [hφ_ext_zero_out y hyB]
    have hG_out : IntegrableOn (fun y => frobNormSq (G_ext y)) (K \ K_in) volume := by
      refine (integrableOn_zero (μ := volume) (s := K \ K_in)).congr_fun_ae ?_
      have h1 := (ae_restrict_iff' (hΩK_open.sdiff Metric.isClosed_closedBall).measurableSet).mp hG_ext_zero_out
      change ∀ᵐ y ∂(volume.restrict (K \ K_in)), (0 : ℝ) = frobNormSq (G_ext y)
      rw [ae_restrict_iff' (hK.isClosed.measurableSet.diff hKin_comp.isClosed.measurableSet)]
      filter_upwards [h1] with y hy ⟨hyK, hynin⟩
      by_cases hycb : y ∈ Metric.closedBall x_star (3 * ρ₀ / 4)
      · have hyV : y ∈ V_other := by
          by_contra hnotV; exact hynin ⟨⟨hyK, hycb⟩, hnotV⟩
        simp [G_ext, Set.disjoint_right.mp hdisj hyV, frobNormSq, frobInner]
      · simp [hy ⟨hKsub hyK, hycb⟩, frobNormSq, frobInner]
    rw [hK_un]; exact ⟨hφ_in.union hφ_out, hG_in.union hG_out⟩
  have hφ_ext_w12 : InW12Loc φ_ext (Ω \ M.K) := ⟨G_ext, hφ_ext_has, hφ_ext_L2⟩
  -- For any t : ℝ, compare M with (M.u + t • φ_ext, M.K) on B(x_star, 7 ρ₀ / 8)
  have hG_u : HasWeakDerivOn M.u (weakGrad M.u (Ω \ M.K)) (Ω \ M.K) := by
    simp only [weakGrad, M.hu_w12, ↓reduceDIte]; exact (Classical.choose_spec M.hu_w12).1
  have hG_u_L2 : ∀ K : Set (Euc N), IsCompact K → K ⊆ Ω \ M.K →
      IntegrableOn (fun x => ‖M.u x‖ ^ 2) K volume ∧
      IntegrableOn (fun x => frobNormSq (weakGrad M.u (Ω \ M.K) x)) K volume := by
    simp only [weakGrad, M.hu_w12, ↓reduceDIte]; exact (Classical.choose_spec M.hu_w12).2
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * (∫ z in U_side, frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z)) +
        t ^ 2 * (∫ z in U_side, elasticDensity CE φ U_side z) := by
    intro t
    let ut : Euc N → Euc N := fun y => M.u y + t • φ_ext y
    let Gt : Euc N → Mat N := fun y => weakGrad M.u (Ω \ M.K) y + t • G_ext y
    have hut_has : HasWeakDerivOn ut Gt (Ω \ M.K) := by
      refine ⟨hG_u.1.add (hφ_ext_has.1.smul t), fun i j => (hG_u.2.1 i j).add ((hφ_ext_has.2.1 i j).smul t),
        fun ψ hψ i j => ?_⟩
      have hiu1 : IntegrableOn (fun y => M.u y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) (Ω \ M.K) volume := by
        have h1 : IntegrableOn (fun y => M.u y i) (tsupport ψ) volume :=
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).integrable_comp
            (hG_u.1.integrableOn_compact_subset hψ.2.2 hψ.2.1)
        have hcont : ContinuousOn (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) (tsupport ψ) :=
          ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        have h2 : IntegrableOn (fun y => M.u y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) (tsupport ψ) volume := by
          simpa only [smul_eq_mul] using h1.smul_continuousOn hcont hψ.2.1
        exact (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun y hy => by
          by_contra hnot
          have h0 : fderiv ℝ ψ y = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
              fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
          exact hy (by simp [h0]))).mp h2 |>.integrableOn
      have hiu2 : IntegrableOn (fun y => (t * φ_ext y i) * fderiv ℝ ψ y (EuclideanSpace.single j 1)) (Ω \ M.K) volume := by
        have h1 : IntegrableOn (fun y => φ_ext y i) (tsupport ψ) volume :=
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).integrable_comp
            (hφ_ext_has.1.integrableOn_compact_subset hψ.2.2 hψ.2.1)
        have hcont : ContinuousOn (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) (tsupport ψ) :=
          ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        have h2 : IntegrableOn (fun y => φ_ext y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) (tsupport ψ) volume := by
          simpa only [smul_eq_mul] using h1.smul_continuousOn hcont hψ.2.1
        have h3 : Integrable (fun y => φ_ext y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) volume :=
          (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun y hy => by
            by_contra hnot
            have h0 : fderiv ℝ ψ y = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
                fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
            exact hy (by simp [h0]))).mp h2
        simpa [mul_assoc] using (h3.const_mul t).integrableOn
      have hiG1 : IntegrableOn (fun y => weakGrad M.u (Ω \ M.K) y i j * ψ y) (Ω \ M.K) volume := by
        have h1 : IntegrableOn (fun y => weakGrad M.u (Ω \ M.K) y i j * ψ y) (tsupport ψ) volume := by
          simpa only [smul_eq_mul] using ((hG_u.2.1 i j).integrableOn_compact_subset hψ.2.2 hψ.2.1).smul_continuousOn
            hψ.1.continuous.continuousOn hψ.2.1
        exact (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun y hy => by
          by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp h1 |>.integrableOn
      have hiG2 : IntegrableOn (fun y => (t * G_ext y i j) * ψ y) (Ω \ M.K) volume := by
        have h1 : IntegrableOn (fun y => G_ext y i j * ψ y) (tsupport ψ) volume := by
          simpa only [smul_eq_mul] using ((hφ_ext_has.2.1 i j).integrableOn_compact_subset hψ.2.2 hψ.2.1).smul_continuousOn
            hψ.1.continuous.continuousOn hψ.2.1
        have h2 : Integrable (fun y => G_ext y i j * ψ y) volume :=
          (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun y hy => by
            by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp h1
        simpa [mul_assoc] using (h2.const_mul t).integrableOn
      have hL : (∫ y in Ω \ M.K, ut y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) =
          (∫ y in Ω \ M.K, M.u y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) +
          t * (∫ y in Ω \ M.K, φ_ext y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) := by
        have hpt : ∀ y, ut y i * fderiv ℝ ψ y (EuclideanSpace.single j 1) =
            M.u y i * fderiv ℝ ψ y (EuclideanSpace.single j 1) +
            (t * φ_ext y i) * fderiv ℝ ψ y (EuclideanSpace.single j 1) := fun y => by
          simp only [ut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        simp_rw [hpt, integral_add hiu1 hiu2, mul_assoc, integral_const_mul]
      have hR : (∫ y in Ω \ M.K, Gt y i j * ψ y) =
          (∫ y in Ω \ M.K, weakGrad M.u (Ω \ M.K) y i j * ψ y) +
          t * (∫ y in Ω \ M.K, G_ext y i j * ψ y) := by
        have hpt : ∀ y, Gt y i j * ψ y = weakGrad M.u (Ω \ M.K) y i j * ψ y + (t * G_ext y i j) * ψ y := fun y => by
          simp only [Gt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        simp_rw [hpt, integral_add hiG1 hiG2, mul_assoc, integral_const_mul]
      rw [hL, hR, hG_u.2.2 ψ hψ i j, hφ_ext_has.2.2 ψ hψ i j]; ring
    have hut_w12 : InW12Loc ut (Ω \ M.K) := by
      refine ⟨Gt, hut_has, fun K hK hKsub => ?_⟩
      have huK := hG_u_L2 K hK hKsub
      have hφK := hφ_ext_L2 K hK hKsub
      refine ⟨((huK.1.const_mul 2).add (hφK.1.const_mul (2 * t ^ 2))).mono'
          ((hut_has.1.integrableOn_compact_subset hKsub hK).aestronglyMeasurable.norm.pow 2)
          (ae_of_all _ fun y => ?_),
        ((huK.2.const_mul 2).add (hφK.2.const_mul (2 * t ^ 2))).mono'
          (by
            unfold frobNormSq frobInner
            exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
              Finset.aestronglyMeasurable_fun_sum _ fun b _ =>
                ((hut_has.2.1 a b).integrableOn_compact_subset hKsub hK).aestronglyMeasurable.mul
                  ((hut_has.2.1 a b).integrableOn_compact_subset hKsub hK).aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)⟩
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        have htri : ‖ut y‖ ≤ ‖M.u y‖ + |t| * ‖φ_ext y‖ := by
          dsimp only [ut]; calc ‖M.u y + t • φ_ext y‖ ≤ ‖M.u y‖ + ‖t • φ_ext y‖ := norm_add_le _ _
            _ = ‖M.u y‖ + |t| * ‖φ_ext y‖ := by rw [norm_smul, Real.norm_eq_abs]
        have habs : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [norm_nonneg (ut y), norm_nonneg (M.u y), norm_nonneg (φ_ext y), abs_nonneg t,
          sq_nonneg (‖M.u y‖ - |t| * ‖φ_ext y‖)]
      · rw [Real.norm_eq_abs, abs_of_nonneg (frobNormSq_nonneg _)]
        dsimp only [Pi.add_apply]
        unfold frobNormSq frobInner
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        simp only [Gt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg (weakGrad M.u (Ω \ M.K) y a b - t * G_ext y a b)]
    -- Identify weakGrad ut (Ω \ M.K) = Gt a.e. on Ω \ M.K
    have hut_wg_ae : ∀ᵐ y ∂(volume.restrict (Ω \ M.K)), weakGrad ut (Ω \ M.K) y = Gt y := by
      have hG_cur : HasWeakDerivOn ut (weakGrad ut (Ω \ M.K)) (Ω \ M.K) := by
        simp only [weakGrad, hut_w12, ↓reduceDIte]; exact (Classical.choose_spec hut_w12).1
      have hentry : ∀ i j : Fin N, ∀ᵐ y ∂volume, y ∈ Ω \ M.K → weakGrad ut (Ω \ M.K) y i j - Gt y i j = 0 := fun i j =>
        hΩK_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hG_cur.2.1 i j).sub (hut_has.2.1 i j)) fun ψ hψ_cd hψ_cs hψ_sub => by
          have htest : IsSmoothTestFun (Ω \ M.K) ψ := ⟨hψ_cd, hψ_cs, hψ_sub⟩
          have h1 : Integrable (fun y => ψ y • weakGrad ut (Ω \ M.K) y i j) volume :=
            (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun y hy => by
              by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp
              (by simpa only [smul_eq_mul, mul_comm] using
                ((hG_cur.2.1 i j).integrableOn_compact_subset hψ_sub hψ_cs).smul_continuousOn hψ_cd.continuous.continuousOn hψ_cs)
          have h2 : Integrable (fun y => ψ y • Gt y i j) volume :=
            (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) (fun y hy => by
              by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp
              (by simpa only [smul_eq_mul, mul_comm] using
                ((hut_has.2.1 i j).integrableOn_compact_subset hψ_sub hψ_cs).smul_continuousOn hψ_cd.continuous.continuousOn hψ_cs)
          simp_rw [smul_sub]; rw [integral_sub h1 h2]
          have he1 : (∫ y, ψ y • weakGrad ut (Ω \ M.K) y i j) = ∫ y in Ω \ M.K, weakGrad ut (Ω \ M.K) y i j * ψ y := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
              (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ_sub h))])]
            exact integral_congr_ae (ae_of_all _ fun y => by simp [smul_eq_mul, mul_comm])
          have he2 : (∫ y, ψ y • Gt y i j) = ∫ y in Ω \ M.K, Gt y i j * ψ y := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
              (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ_sub h))])]
            exact integral_congr_ae (ae_of_all _ fun y => by simp [smul_eq_mul, mul_comm])
          rw [he1, he2]; linarith [hG_cur.2.2 ψ htest i j, hut_has.2.2 ψ htest i j]
      rw [ae_restrict_iff' hΩK_open.measurableSet]
      have hall := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
      filter_upwards [hall] with y hy hyΩ; ext i j; linarith [hy i j hyΩ]
    have hB78_sub : Metric.ball x_star (7 * ρ₀ / 8) \ M.K ⊆ Ω \ M.K :=
      fun y ⟨hyB, hyK⟩ => ⟨hB_sub (Metric.ball_subset_ball (by linarith) hyB), hyK⟩
    have hsym_ext_int : IntegrableOn (fun y => frobNormSq (symPart (G_ext y))) (Metric.ball x_star (7 * ρ₀ / 8) \ M.K) volume := by
      have h1 : IntegrableOn (fun y => frobNormSq (symGrad φ U_side (y - x_star))) V₁ volume := by
        rw [← integrableOn_shift_iff x_star]
        simpa [add_sub_cancel_left] using hφ_int
      have h2 : IntegrableOn (fun y => frobNormSq (symPart (G_ext y))) V₁ volume :=
        h1.congr_fun (fun y hy => by simp [G_ext, hy, symGrad, Gφ]) hV₁_open.measurableSet
      have h3 : Integrable (fun y => frobNormSq (symPart (G_ext y))) volume :=
        (integrableOn_iff_integrable_of_support_subset (s := V₁) (fun y hy => by
          by_contra hnot; exact hy (by simp [G_ext, hnot, symPart, frobNormSq, frobInner]))).mp h2
      exact h3.integrableOn
    have hsym_ut_int : IntegrableOn (fun y => frobNormSq (symGrad ut (Ω \ M.K) y)) (Metric.ball x_star (7 * ρ₀ / 8) \ M.K) volume := by
      have hu_int78 : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y))
          (Metric.ball x_star (7 * ρ₀ / 8) \ M.K) volume :=
        hBρ_fin.1.mono_set (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith)))
      have hdom := (hu_int78.const_mul 2).add (hsym_ext_int.const_mul (2 * t ^ 2))
      have hmeas_ut : AEStronglyMeasurable (fun y => frobNormSq (symGrad ut (Ω \ M.K) y))
          (volume.restrict (Metric.ball x_star (7 * ρ₀ / 8) \ M.K)) := by
        have hG := (Classical.choose_spec hut_w12).1.2.1
        have hsub_m : ∀ i1 i2, AEStronglyMeasurable (fun y => symGrad ut (Ω \ M.K) y i1 i2)
            (volume.restrict (Metric.ball x_star (7 * ρ₀ / 8) \ M.K)) := fun i1 i2 => by
          have h1 := ((hG i1 i2).mono_set hB78_sub).aestronglyMeasurable
          have h2 := ((hG i2 i1).mono_set hB78_sub).aestronglyMeasurable
          simpa [symGrad, symPart, weakGrad, hut_w12] using (h1.add h2).const_mul (1 / 2 : ℝ)
        unfold frobNormSq frobInner
        exact Finset.aestronglyMeasurable_fun_sum _ fun i1 _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun i2 _ => (hsub_m i1 i2).mul (hsub_m i1 i2)
      refine hdom.mono' hmeas_ut ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB78_sub hut_wg_ae] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (frobNormSq_nonneg _)]
      dsimp only [Pi.add_apply]
      have hsym_eq : symGrad ut (Ω \ M.K) y = symGrad M.u (Ω \ M.K) y + t • symPart (G_ext y) := by
        unfold symGrad; rw [hy]; dsimp only [Gt]
        ext a b; simp only [symPart, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
          Matrix.transpose_add, Matrix.transpose_smul, smul_eq_mul]; ring
      rw [hsym_eq]; unfold frobNormSq frobInner
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (symGrad M.u (Ω \ M.K) y a b - t * symPart (G_ext y) a b)]
    let comp : AdmissiblePair Ω := ⟨ut, M.K, M.hK_closed, hut_w12⟩
    have hmin := M.halmost_min x_star (7 * ρ₀ / 8) (by positivity)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hCB_sub) comp rfl
      (by
        have heq_sdiff : Ω \ (M.K ∪ Metric.ball x_star (7 * ρ₀ / 8)) = (Ω \ M.K) \ Metric.ball x_star (7 * ρ₀ / 8) := by
          ext y; simp only [Set.mem_sdiff, mem_union]; tauto
        rw [heq_sdiff, ae_restrict_iff' (hΩK_open.measurableSet.diff measurableSet_ball)]
        exact ae_of_all _ fun y ⟨_, hnotB⟩ => by
          have hnot34 : y ∉ Metric.ball x_star (3 * ρ₀ / 4) := fun h => hnotB (Metric.ball_subset_ball (by linarith) h)
          simp [comp, ut, hφ_ext_zero_out y hnot34])
      hsym_ut_int (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K (Metric.ball_subset_ball (by linarith)))) hBρ_fin.2)
    simp only [zeroGauge, zero_mul, add_zero, comp] at hmin
    have hdiff_en : 0 ≤ (∫ y in Metric.ball x_star (7 * ρ₀ / 8) \ M.K, elasticDensity CE ut (Ω \ M.K) y) -
        (∫ y in Metric.ball x_star (7 * ρ₀ / 8) \ M.K, elasticDensity CE M.u (Ω \ M.K) y) := by linarith
    -- Expand elasticDensity CE ut - elasticDensity CE M.u = 2 t frobInner (CE e(u)) e(φ_ext) + t^2 elasticDensity CE φ_ext
    have hmeas_lin : ∀ (w : Euc N → Euc N) (hw : InW12Loc w (Ω \ M.K)),
        AEStronglyMeasurable (fun y => elasticDensity CE w (Ω \ M.K) y)
          (volume.restrict (Metric.ball x_star (7 * ρ₀ / 8) \ M.K)) := fun w hw => by
      have hG := (Classical.choose_spec hw).1.2.1
      have hsym_m : ∀ i1 i2, AEStronglyMeasurable (fun y => symGrad w (Ω \ M.K) y i1 i2)
          (volume.restrict (Metric.ball x_star (7 * ρ₀ / 8) \ M.K)) := fun i1 i2 => by
        have h1 := ((hG i1 i2).mono_set hB78_sub).aestronglyMeasurable
        have h2 := ((hG i2 i1).mono_set hB78_sub).aestronglyMeasurable
        simpa [symGrad, symPart, weakGrad, hw] using (h1.add h2).const_mul (1 / 2 : ℝ)
      unfold elasticDensity frobInner
      refine Finset.aestronglyMeasurable_fun_sum _ fun i1 _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun i2 _ => ?_
      have hlin : AEStronglyMeasurable (fun y => CE.toLinearMap (symGrad w (Ω \ M.K) y) i1 i2)
          (volume.restrict (Metric.ball x_star (7 * ρ₀ / 8) \ M.K)) := by
        have hfun : (fun y => CE.toLinearMap (symGrad w (Ω \ M.K) y) i1 i2) =
            fun y => ∑ a : Fin N, ∑ b : Fin N,
              symGrad w (Ω \ M.K) y a b * CE.toLinearMap (Matrix.single a b 1) i1 i2 :=
          funext fun y => ce_toLinearMap_expand CE _ i1 i2
        rw [hfun]
        exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hsym_m a b).mul_const _
      exact hlin.mul (hsym_m i1 i2)
    have hint_el_u : IntegrableOn (fun y => elasticDensity CE M.u (Ω \ M.K) y)
        (Metric.ball x_star (7 * ρ₀ / 8) \ M.K) volume := by
      have hu_int78 : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y))
          (Metric.ball x_star (7 * ρ₀ / 8) \ M.K) volume :=
        hBρ_fin.1.mono_set (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith)))
      refine (hu_int78.const_mul CE.C₀).mono' (hmeas_lin M.u M.hu_w12) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (elasticDensity_nonneg CE M.u (Ω \ M.K) y)]
      exact elasticDensity_le CE M.u (Ω \ M.K) y
    have hint_el_ut : IntegrableOn (fun y => elasticDensity CE ut (Ω \ M.K) y)
        (Metric.ball x_star (7 * ρ₀ / 8) \ M.K) volume := by
      refine (hsym_ut_int.const_mul CE.C₀).mono' (hmeas_lin ut hut_w12) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (elasticDensity_nonneg CE ut (Ω \ M.K) y)]
      exact elasticDensity_le CE ut (Ω \ M.K) y
    have hint_el_φ : IntegrableOn (fun z => elasticDensity CE φ U_side z) U_side volume := by
      have hmeas_φ : AEStronglyMeasurable (fun z => elasticDensity CE φ U_side z) (volume.restrict U_side) := by
        have hsym_m : ∀ i1 i2, AEStronglyMeasurable (fun z => symGrad φ U_side z i1 i2) (volume.restrict U_side) := fun i1 i2 => by
          simpa [symGrad, symPart, weakGrad, Gφ, hφ_w12] using
            ((hGφ_spec.2.1 i1 i2).aestronglyMeasurable.add (hGφ_spec.2.1 i2 i1).aestronglyMeasurable).const_mul (1 / 2 : ℝ)
        unfold elasticDensity frobInner
        refine Finset.aestronglyMeasurable_fun_sum _ fun i1 _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun i2 _ => ?_
        have hlin : AEStronglyMeasurable (fun z => CE.toLinearMap (symGrad φ U_side z) i1 i2) (volume.restrict U_side) := by
          have hfun : (fun z => CE.toLinearMap (symGrad φ U_side z) i1 i2) =
              fun z => ∑ a : Fin N, ∑ b : Fin N,
                symGrad φ U_side z a b * CE.toLinearMap (Matrix.single a b 1) i1 i2 :=
            funext fun z => ce_toLinearMap_expand CE _ i1 i2
          rw [hfun]
          exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
            Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hsym_m a b).mul_const _
        exact hlin.mul (hsym_m i1 i2)
      refine (hφ_int.const_mul CE.C₀).mono' hmeas_φ (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (elasticDensity_nonneg CE φ U_side z)]
      exact elasticDensity_le CE φ U_side z
    have hint_cross : IntegrableOn (fun z =>
        frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z)) U_side volume := by
      have hmeas_c : AEStronglyMeasurable (fun z =>
          frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z)) (volume.restrict U_side) := by
        have hGu_s := (Classical.choose_spec hu_star_w12).1
        have hsu : ∀ i1 i2, AEStronglyMeasurable (fun z => symGrad u_star U_side z i1 i2) (volume.restrict U_side) := fun i1 i2 => by
          simpa [symGrad, symPart, weakGrad, u_star, hu_star_w12] using
            ((hGu_s.2.1 i1 i2).aestronglyMeasurable.add (hGu_s.2.1 i2 i1).aestronglyMeasurable).const_mul (1 / 2 : ℝ)
        have hsφ : ∀ i1 i2, AEStronglyMeasurable (fun z => symGrad φ U_side z i1 i2) (volume.restrict U_side) := fun i1 i2 => by
          simpa [symGrad, symPart, weakGrad, Gφ, hφ_w12] using
            ((hGφ_spec.2.1 i1 i2).aestronglyMeasurable.add (hGφ_spec.2.1 i2 i1).aestronglyMeasurable).const_mul (1 / 2 : ℝ)
        unfold frobInner
        refine Finset.aestronglyMeasurable_fun_sum _ fun i1 _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun i2 _ => ?_
        have hlin : AEStronglyMeasurable (fun z => CE.toLinearMap (symGrad u_star U_side z) i1 i2) (volume.restrict U_side) := by
          have hfun : (fun z => CE.toLinearMap (symGrad u_star U_side z) i1 i2) =
              fun z => ∑ a : Fin N, ∑ b : Fin N,
                symGrad u_star U_side z a b * CE.toLinearMap (Matrix.single a b 1) i1 i2 :=
            funext fun z => ce_toLinearMap_expand CE _ i1 i2
          rw [hfun]
          exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
            Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hsu a b).mul_const _
        exact hlin.mul (hsφ i1 i2)
      -- |CE(A) : B| ≤ (CE(A):A + CE(B):B)/2 ≤ C₀ (|A|² + |B|²) by Cauchy-Schwarz for positive-definite symmetric CE!
      refine ((hu_star_int.add hφ_int).const_mul CE.C₀).mono' hmeas_c (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [Pi.add_apply]
      have hpos_add : 0 ≤ frobInner (CE.toLinearMap (symGrad u_star U_side z + symGrad φ U_side z))
          (symGrad u_star U_side z + symGrad φ U_side z) := by
        have := CE.coercive (symGrad u_star U_side z + symGrad φ U_side z)
        have hfn := frobNormSq_nonneg (symPart (symGrad u_star U_side z + symGrad φ U_side z))
        nlinarith [CE.hc₀]
      have hpos_sub : 0 ≤ frobInner (CE.toLinearMap (symGrad u_star U_side z - symGrad φ U_side z))
          (symGrad u_star U_side z - symGrad φ U_side z) := by
        have := CE.coercive (symGrad u_star U_side z - symGrad φ U_side z)
        have hfn := frobNormSq_nonneg (symPart (symGrad u_star U_side z - symGrad φ U_side z))
        nlinarith [CE.hc₀]
      have hexp_add : frobInner (CE.toLinearMap (symGrad u_star U_side z + symGrad φ U_side z))
            (symGrad u_star U_side z + symGrad φ U_side z) =
          frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad u_star U_side z) +
          2 * frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z) +
          frobInner (CE.toLinearMap (symGrad φ U_side z)) (symGrad φ U_side z) := by
        have hm := CE.major_sym (symGrad φ U_side z) (symGrad u_star U_side z)
        have hfr_add : ∀ A B C : Mat N, frobInner (A + B) C = frobInner A C + frobInner B C := fun A B C => by
          unfold frobInner; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        have hfr_add2 : ∀ A B C : Mat N, frobInner A (B + C) = frobInner A B + frobInner A C := fun A B C => by
          unfold frobInner; simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        rw [map_add, hfr_add, hfr_add2, hfr_add2, hm, frobInner_comm (symGrad φ U_side z)]; ring
      have hexp_sub : frobInner (CE.toLinearMap (symGrad u_star U_side z - symGrad φ U_side z))
            (symGrad u_star U_side z - symGrad φ U_side z) =
          frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad u_star U_side z) -
          2 * frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z) +
          frobInner (CE.toLinearMap (symGrad φ U_side z)) (symGrad φ U_side z) := by
        have hm := CE.major_sym (symGrad φ U_side z) (symGrad u_star U_side z)
        have hfr_sub : ∀ A B C : Mat N, frobInner (A - B) C = frobInner A C - frobInner B C := fun A B C => by
          unfold frobInner; simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
        have hfr_sub2 : ∀ A B C : Mat N, frobInner A (B - C) = frobInner A B - frobInner A C := fun A B C => by
          unfold frobInner; simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [map_sub, hfr_sub, hfr_sub2, hfr_sub2, hm, frobInner_comm (symGrad φ U_side z)]; ring
      have hb1 : frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad u_star U_side z) ≤
          CE.C₀ * frobNormSq (symGrad u_star U_side z) := elasticDensity_le CE u_star U_side z
      have hb2 : frobInner (CE.toLinearMap (symGrad φ U_side z)) (symGrad φ U_side z) ≤
          CE.C₀ * frobNormSq (symGrad φ U_side z) := elasticDensity_le CE φ U_side z
      have hfn1 := frobNormSq_nonneg (symGrad u_star U_side z)
      have hfn2 := frobNormSq_nonneg (symGrad φ U_side z)
      constructor <;> nlinarith [CE.hc₀, CE.hC₀]
    have hdiff_eq : (∫ y in Metric.ball x_star (7 * ρ₀ / 8) \ M.K, elasticDensity CE ut (Ω \ M.K) y) -
        (∫ y in Metric.ball x_star (7 * ρ₀ / 8) \ M.K, elasticDensity CE M.u (Ω \ M.K) y) =
        2 * t * (∫ z in U_side, frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z)) +
        t ^ 2 * (∫ z in U_side, elasticDensity CE φ U_side z) := by
      rw [← integral_sub hint_el_ut hint_el_u]
      -- Expand pointwise a.e. on B(x_star, 7 ρ₀ / 8) \ M.K: zero outside V₁ ∩ B(x_star, 7 ρ₀ / 8)!
      have hpt_ae : ∀ᵐ y ∂(volume.restrict (Metric.ball x_star (7 * ρ₀ / 8) \ M.K)),
          elasticDensity CE ut (Ω \ M.K) y - elasticDensity CE M.u (Ω \ M.K) y =
          2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
          t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hB78_sub hut_wg_ae] with y hy
        unfold elasticDensity
        have hsym_eq : symGrad ut (Ω \ M.K) y = symGrad M.u (Ω \ M.K) y + t • symPart (G_ext y) := by
          unfold symGrad; rw [hy]; dsimp only [Gt]
          ext a b; simp only [symPart, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
            Matrix.transpose_add, Matrix.transpose_smul, smul_eq_mul]; ring
        rw [hsym_eq, map_add, map_smul]
        have hfr_add : ∀ A B C : Mat N, frobInner (A + B) C = frobInner A C + frobInner B C := fun A B C => by
          unfold frobInner; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        have hfr_add2 : ∀ A B C : Mat N, frobInner A (B + C) = frobInner A B + frobInner A C := fun A B C => by
          unfold frobInner; simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        have hfr_smul1 : ∀ (c : ℝ) (A B : Mat N), frobInner (c • A) B = c * frobInner A B := fun c A B => by
          unfold frobInner; simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
        have hfr_smul2 : ∀ (c : ℝ) (A B : Mat N), frobInner A (c • B) = c * frobInner A B := fun c A B => by
          unfold frobInner; simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
        rw [hfr_add, hfr_add2, hfr_add2, hfr_smul1, hfr_smul2, hfr_smul2, hfr_smul1,
          CE.major_sym (symPart (G_ext y)) (symGrad M.u (Ω \ M.K) y),
          frobInner_comm (symPart (G_ext y))]
        ring
      rw [integral_congr_ae hpt_ae]
      -- Both sides vanish outside V₁ ∩ B(x_star, 7 ρ₀ / 8) and G_ext = 0 a.e. on V₁ \ B(x_star, 7 ρ₀ / 8)!
      have h1 : (∫ y in Metric.ball x_star (7 * ρ₀ / 8) \ M.K,
            (2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
             t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y)))) =
          ∫ y in V₁,
            (2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
             t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y))) := by
        have hsub1 : V₁ ∩ Metric.ball x_star (7 * ρ₀ / 8) ⊆ Metric.ball x_star (7 * ρ₀ / 8) \ M.K :=
          fun y ⟨hy1, hyB⟩ => ⟨hyB, (hV₁_sub_ΩK hy1).2⟩
        have hB78K_meas : MeasurableSet (Metric.ball x_star (7 * ρ₀ / 8) \ M.K) := by
          have heq : Metric.ball x_star (7 * ρ₀ / 8) \ M.K = Metric.ball x_star (7 * ρ₀ / 8) ∩ (Ω \ M.K) := by
            ext y; simp only [Set.mem_sdiff, mem_inter_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hB_sub (Metric.ball_subset_ball (by linarith) h1), h2⟩,
              fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
          rw [heq]; exact measurableSet_ball.inter hΩK_open.measurableSet
        have heq_a : (∫ y in Metric.ball x_star (7 * ρ₀ / 8) \ M.K,
              (2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
               t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y)))) =
            ∫ y in V₁ ∩ Metric.ball x_star (7 * ρ₀ / 8),
              (2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
               t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y))) := by
          refine setIntegral_eq_of_ae_sdiff_zero hB78K_meas (hV₁_open.inter Metric.isOpen_ball).measurableSet hsub1 ?_
          refine ae_restrict_of_forall_mem (hB78K_meas.diff (hV₁_open.inter Metric.isOpen_ball).measurableSet)
            fun y ⟨⟨hyB, _⟩, hyNot⟩ => ?_
          have hnot1 : y ∉ V₁ := fun h => hyNot ⟨h, hyB⟩
          simp [G_ext, hnot1, symPart, frobInner]
        have heq_b : (∫ y in V₁,
              (2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
               t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y)))) =
            ∫ y in V₁ ∩ Metric.ball x_star (7 * ρ₀ / 8),
              (2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
               t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y))) := by
          have hzero_V1 : ∀ᵐ y ∂(volume.restrict (V₁ \ (V₁ ∩ Metric.ball x_star (7 * ρ₀ / 8)))), G_ext y = 0 := by
            have hsub_out : V₁ \ (V₁ ∩ Metric.ball x_star (7 * ρ₀ / 8)) ⊆ (Ω \ M.K) \ Metric.closedBall x_star (3 * ρ₀ / 4) :=
              fun y ⟨hy1, hnot⟩ => ⟨hV₁_sub_ΩK hy1, fun hcb => hnot ⟨hy1, Metric.closedBall_subset_ball (by linarith) hcb⟩⟩
            have h1 := (ae_restrict_iff' (hU_open.sdiff Metric.isClosed_closedBall).measurableSet).mp hGφ_zero_out
            have hmp_sub : MeasurePreserving (fun y : Euc N => y - x_star) volume volume := by
              simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-x_star)
            rw [ae_restrict_iff' (hV₁_open.measurableSet.diff (hV₁_open.inter Metric.isOpen_ball).measurableSet)]
            filter_upwards [hmp_sub.quasiMeasurePreserving.ae h1] with y hy hy_s
            have hy1 : y ∈ V₁ := hy_s.1
            have hnot34 : y ∉ Metric.closedBall x_star (3 * ρ₀ / 4) := (hsub_out hy_s).2
            simp only [G_ext, hy1, ↓reduceIte]
            apply hy
            refine ⟨by rcases hy1 with ⟨z, hz, heq⟩; simpa [← heq] using hz, fun hcb => hnot34 ?_⟩
            rw [Metric.mem_closedBall, dist_eq_norm]; simpa [Metric.mem_closedBall, dist_zero_right] using hcb
          refine setIntegral_eq_of_ae_sdiff_zero hV₁_open.measurableSet
            (hV₁_open.inter Metric.isOpen_ball).measurableSet inter_subset_left ?_
          filter_upwards [hzero_V1] with y hy
          simp [hy, symPart, frobInner]
        rw [heq_a, heq_b]
      rw [h1]
      have heq_im := hmp.setIntegral_image_emb (Homeomorph.addLeft x_star).measurableEmbedding
        (fun y => 2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) y)) (symPart (G_ext y)) +
          t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext y))) (symPart (G_ext y))) U_side
      rw [show (fun z => x_star + z) '' U_side = V₁ from rfl] at heq_im
      rw [heq_im]
      have hcongr : (∫ z in U_side,
            (2 * t * frobInner (CE.toLinearMap (symGrad M.u (Ω \ M.K) (x_star + z))) (symPart (G_ext (x_star + z))) +
             t ^ 2 * frobInner (CE.toLinearMap (symPart (G_ext (x_star + z)))) (symPart (G_ext (x_star + z))))) =
          ∫ z in U_side,
            (2 * t * frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z) +
             t ^ 2 * elasticDensity CE φ U_side z) := by
        refine setIntegral_congr_ae hU_open.measurableSet ?_
        have h1 := (ae_restrict_iff' hU_open.measurableSet).mp hu_star_sym_ae
        filter_upwards [h1] with z hz hzU
        have hx1 : x_star + z ∈ V₁ := ⟨z, hzU, rfl⟩
        rw [← hz hzU]
        simp only [G_ext, hx1, ↓reduceIte, add_sub_cancel_left, elasticDensity, symGrad, Gφ]
      rw [hcongr, integral_add (hint_cross.const_mul (2 * t)) (hint_el_φ.const_mul (t ^ 2)),
        integral_const_mul, integral_const_mul]
    linarith
  set I₁ := ∫ z in U_side, frobInner (CE.toLinearMap (symGrad u_star U_side z)) (symGrad φ U_side z)
  set I₂ := ∫ z in U_side, elasticDensity CE φ U_side z
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg hU_open.measurableSet fun z _ => elasticDensity_nonneg CE φ U_side z
  by_contra hne
  have h1 := hquad (-(I₁ / (I₂ + 1)))
  have hden : 0 < I₂ + 1 := by linarith
  have hneg : 2 * -(I₁ / (I₂ + 1)) * I₁ + (-(I₁ / (I₂ + 1))) ^ 2 * I₂ =
      -(I₁ ^ 2 * (I₂ + 2) / (I₂ + 1) ^ 2) := by field_simp [ne_of_gt hden]; ring
  rw [hneg] at h1
  have hpos : 0 < I₁ ^ 2 * (I₂ + 2) / (I₂ + 1) ^ 2 := by positivity
  linarith

set_option maxHeartbeats 3200000 in
/-- **Theorem 1.1, Step 3 (`C^{1, 1/2}` point-local upgrade for `h₁ = 0`)**:
If `M` is a zero-gauge Griffith local minimizer, `K ∩ B(x₀, c_rad)` is a `C^{1, γ}` graph
(`0 < γ < 1/2`, slope `≤ 1/4`) whose upper/lower epigraphs `Ω^±` split `B(x₀, r_star) \ K` with
`P(Ω^+; V) = H^{N-1}(K ∩ V)` and `32 β_K ≤ 10^{-8}` on sub-balls of `B(x₀, r_star)`,
then `K ∩ B(x₀, c_rad)` is an embedded `C^{1, 1/2}` hypersurface. -/
theorem theorem_1_1_step3_upgrade {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} (M : GriffithAlmostMinimizer Ω CE zeroGauge)
    {x₀ : Euc N} {r_star c_rad : ℝ} {γ : ℝ≥0}
    {Q₀ : Euc N ≃ₗᵢ[ℝ] Euc N} {g₀ : Euc (N - 1) → ℝ} {C_g₀ : ℝ≥0}
    {Ωp Ωm : Set (Euc N)}
    (hr_star : 0 < r_star) (hc_pos : 0 < c_rad) (hc_lt : c_rad < r_star / 2)
    (hB_sub : Metric.ball x₀ r_star ⊆ Ω)
    (hγ0 : 0 < γ) (hγ1 : (γ : ℝ) < 1 / 2)
    (hg₀_cd : ContDiff ℝ 1 g₀)
    (hg₀_hold : HolderOnWith C_g₀ γ (fderiv ℝ g₀) (Metric.ball (0 : Euc (N - 1)) c_rad))
    (hg₀_zero : g₀ 0 = 0)
    (hg₀_slope : ∀ y' ∈ Metric.ball (0 : Euc (N - 1)) c_rad, ‖fderiv ℝ g₀ y'‖ ≤ 1 / 4)
    (hK_graph : M.K ∩ Metric.ball x₀ c_rad =
      { x | x ∈ Metric.ball x₀ c_rad ∧ lastCoord hN (Q₀ (x - x₀)) = g₀ (projHoriz hN (Q₀ (x - x₀))) })
    (hΩp_open : IsOpen Ωp) (hΩm_open : IsOpen Ωm) (hΩ_disj : Disjoint Ωp Ωm)
    (hΩ_cov : Metric.ball x₀ r_star \ M.K = (Ωp ∪ Ωm) ∩ Metric.ball x₀ r_star)
    (hΩp_graph : Ωp ∩ Metric.ball x₀ c_rad =
      { x | x ∈ Metric.ball x₀ c_rad ∧ g₀ (projHoriz hN (Q₀ (x - x₀))) < lastCoord hN (Q₀ (x - x₀)) })
    (hΩm_graph : Ωm ∩ Metric.ball x₀ c_rad =
      { x | x ∈ Metric.ball x₀ c_rad ∧ lastCoord hN (Q₀ (x - x₀)) < g₀ (projHoriz hN (Q₀ (x - x₀))) })
    (hperim_eq : ∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball x₀ r_star →
      perimeter Ωp V = hausdorffEuc (N - 1) (M.K ∩ V))
    (hbil : ∀ x ∈ M.K ∩ Metric.ball x₀ r_star, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball x₀ r_star →
      Separates M.K x r ∧ 32 * betaK M.K x r ≤ 10 ^ (-8 : ℤ))
    (hK_fin : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r_star) < ⊤)
    (hΩ_dense : ∀ x ∈ M.K ∩ Metric.ball x₀ (r_star / 2), ∀ s : ℝ, 0 < s →
      (Ωp ∩ Metric.ball x s).Nonempty ∧ (Ωm ∩ Metric.ball x s).Nonempty) :
    IsEmbeddedC1AlphaHypersurface hN M.K (Metric.ball x₀ c_rad) ⟨1 / 2, by norm_num⟩ := by
  classical
  let _ := hr_star
  let _ := hg₀_zero
  intro x_star ⟨hxK, hxB⟩
  have hx_dist : dist x_star x₀ < c_rad := Metric.mem_ball.mp hxB
  let ρ₀ : ℝ := (c_rad - dist x_star x₀) / 2
  have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
  have hBρ₀_sub_c : Metric.closedBall x_star ρ₀ ⊆ Metric.ball x₀ c_rad := fun y hy => by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
    dsimp only [ρ₀] at hy; linarith [dist_triangle y x_star x₀]
  have hBρ₀_sub_Ω : Metric.closedBall x_star ρ₀ ⊆ Ω :=
    hBρ₀_sub_c.trans ((Metric.ball_subset_ball (by linarith)).trans hB_sub)
  -- Local shifted graph g_* at x_star
  let y_star : Euc N := Q₀ (x_star - x₀)
  let x'_star : Euc (N - 1) := projHoriz hN y_star
  have hy_star_norm : ‖y_star‖ = dist x_star x₀ := by
    dsimp only [y_star]; rw [Q₀.norm_map, dist_eq_norm]
  have hx'_norm : ‖x'_star‖ ≤ dist x_star x₀ := by
    have hproj_le : ∀ v : Euc N, ‖projHoriz hN v‖ ≤ ‖v‖ := fun v => by
      have hsq : ‖projHoriz hN v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, projHoriz, euc_equiv_symm_apply]
        have h1 : (∑ i : Fin (N - 1), ‖v ⟨i.val, by omega⟩‖ ^ 2) =
            ∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1), ‖v i‖ ^ 2 := by
          refine Finset.sum_nbij (fun i : Fin (N - 1) => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro i _; simp [i.isLt]
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
          · intro _ _; rfl
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      nlinarith [norm_nonneg (projHoriz hN v), norm_nonneg v]
    exact le_trans (hproj_le y_star) (le_of_eq hy_star_norm)
  have hx_star_eq : lastCoord hN y_star = g₀ x'_star := by
    have h1 : x_star ∈ M.K ∩ Metric.ball x₀ c_rad := ⟨hxK, hxB⟩
    rw [hK_graph] at h1; exact h1.2
  let g_s : Euc (N - 1) → ℝ := fun z' => g₀ (x'_star + z') - g₀ x'_star
  have hg_s_zero : g_s 0 = 0 := by simp [g_s]
  have hg_s_cd : ContDiff ℝ 1 g_s := (hg₀_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hg_s_fderiv : ∀ z', fderiv ℝ g_s z' = fderiv ℝ g₀ (x'_star + z') := fun z' => by
    have h1 : HasFDerivAt g_s ((fderiv ℝ g₀ (x'_star + z')).comp (ContinuousLinearMap.id ℝ (Euc (N - 1))) - 0) z' :=
      ((hg₀_cd.differentiable (by simp) _).hasFDerivAt.comp z'
        ((hasFDerivAt_const x'_star z').add (hasFDerivAt_id z') |>.congr_fderiv (by simp))).sub
        (hasFDerivAt_const (g₀ x'_star) z')
    simpa using h1.fderiv
  have hshift_ball : ∀ z' ∈ Metric.ball (0 : Euc (N - 1)) ρ₀, x'_star + z' ∈ Metric.ball (0 : Euc (N - 1)) c_rad :=
    fun z' hz' => by
      rw [Metric.mem_ball, dist_zero_right] at hz' ⊢
      calc ‖x'_star + z'‖ ≤ ‖x'_star‖ + ‖z'‖ := norm_add_le _ _
        _ < dist x_star x₀ + ρ₀ := by linarith
        _ < c_rad := by dsimp only [ρ₀]; linarith
  have hg_s_hold : HolderOnWith C_g₀ γ (fderiv ℝ g_s) (Metric.ball (0 : Euc (N - 1)) ρ₀) := by
    intro z₁ hz₁ z₂ hz₂
    rw [hg_s_fderiv z₁, hg_s_fderiv z₂]
    have h1 := hg₀_hold (x'_star + z₁) (hshift_ball z₁ hz₁) (x'_star + z₂) (hshift_ball z₂ hz₂)
    simpa [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub] using h1
  have hg_s_slope : ∀ z' ∈ Metric.ball (0 : Euc (N - 1)) ρ₀, ‖fderiv ℝ g_s z'‖ ≤ 1 / 4 := fun z' hz' => by
    rw [hg_s_fderiv z']; exact hg₀_slope _ (hshift_ball z' hz')
  have hproj_add : ∀ a b : Euc N, projHoriz hN (a + b) = projHoriz hN a + projHoriz hN b := fun a b => by
    ext i; simp [projHoriz]
  have hlast_add : ∀ a b : Euc N, lastCoord hN (a + b) = lastCoord hN a + lastCoord hN b := fun a b => by
    simp [lastCoord]
  have hcoord_shift : ∀ z : Euc N,
      projHoriz hN (Q₀ ((x_star + z) - x₀)) = x'_star + projHoriz hN (Q₀ z) ∧
      lastCoord hN (Q₀ ((x_star + z) - x₀)) = g₀ x'_star + lastCoord hN (Q₀ z) := fun z => by
    have hre : (x_star + z) - x₀ = (x_star - x₀) + z := by abel
    rw [hre, map_add, hproj_add, hlast_add, hx_star_eq]; exact ⟨rfl, rfl⟩
  -- Local graph identities on B(x_star, ρ₀)
  have hK_loc : M.K ∩ Metric.ball x_star ρ₀ =
      { x | x ∈ Metric.ball x_star ρ₀ ∧ lastCoord hN (Q₀ (x - x_star)) = g_s (projHoriz hN (Q₀ (x - x_star))) } := by
    ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxK', hxB'⟩
      have h1 : x ∈ M.K ∩ Metric.ball x₀ c_rad := ⟨hxK', hBρ₀_sub_c (Metric.ball_subset_closedBall hxB')⟩
      rw [hK_graph] at h1
      have hre : x = x_star + (x - x_star) := by abel
      have hc := hcoord_shift (x - x_star)
      rw [← hre] at hc
      have h12 := h1.2
      rw [hc.1, hc.2] at h12
      refine ⟨hxB', ?_⟩
      dsimp only [g_s]; linarith
    · rintro ⟨hxB', heq⟩
      have hre : x = x_star + (x - x_star) := by abel
      have hc := hcoord_shift (x - x_star)
      rw [← hre] at hc
      have h1 : x ∈ { y | y ∈ Metric.ball x₀ c_rad ∧ lastCoord hN (Q₀ (y - x₀)) = g₀ (projHoriz hN (Q₀ (y - x₀))) } := by
        refine ⟨hBρ₀_sub_c (Metric.ball_subset_closedBall hxB'), ?_⟩
        rw [hc.1, hc.2]; dsimp only [g_s] at heq; linarith
      rw [← hK_graph] at h1; exact ⟨h1.1, hxB'⟩
  -- Apply weak_EL_on_graph_side + gm12_c1gamma_elastic_boundary_grad_bound on BOTH sides!
  let U_plus : Set (Euc N) := { z : Euc N | z ∈ Metric.ball (0 : Euc N) ρ₀ ∧
    g_s (projHoriz hN (Q₀ z)) < lastCoord hN (Q₀ z) }
  let U_minus : Set (Euc N) := { z : Euc N | z ∈ Metric.ball (0 : Euc N) ρ₀ ∧
    lastCoord hN (Q₀ z) < g_s (projHoriz hN (Q₀ z)) }
  have hproj_cont : Continuous (fun z : Euc N => projHoriz hN (Q₀ z)) := by
    have hp : Continuous (projHoriz hN) := by
      refine (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      exact (EuclideanSpace.proj (⟨i.val, by omega⟩ : Fin N)).continuous
    exact hp.comp Q₀.continuous
  have hlast_cont : Continuous (fun z : Euc N => lastCoord hN (Q₀ z)) :=
    (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous.comp Q₀.continuous
  have hUplus_open : IsOpen U_plus :=
    Metric.isOpen_ball.inter (isOpen_lt (hg_s_cd.continuous.comp hproj_cont) hlast_cont)
  have hUminus_open : IsOpen U_minus :=
    Metric.isOpen_ball.inter (isOpen_lt hlast_cont (hg_s_cd.continuous.comp hproj_cont))
  have hUp_im : (fun z => x_star + z) '' U_plus = Ωp ∩ Metric.ball x_star ρ₀ := by
    ext y; simp only [mem_image, U_plus, Set.mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨z, ⟨hzB, hglt⟩, rfl⟩
      have hyB : x_star + z ∈ Metric.ball x_star ρ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa [Metric.mem_ball, dist_zero_right] using hzB
      have hc := hcoord_shift z
      have h1 : x_star + z ∈ { x | x ∈ Metric.ball x₀ c_rad ∧ g₀ (projHoriz hN (Q₀ (x - x₀))) < lastCoord hN (Q₀ (x - x₀)) } :=
        ⟨hBρ₀_sub_c (Metric.ball_subset_closedBall hyB), by rw [hc.1, hc.2]; dsimp only [g_s] at hglt; linarith⟩
      rw [← hΩp_graph] at h1; exact ⟨h1.1, hyB⟩
    · rintro ⟨hyΩp, hyB⟩
      have h1 : y ∈ Ωp ∩ Metric.ball x₀ c_rad := ⟨hyΩp, hBρ₀_sub_c (Metric.ball_subset_closedBall hyB)⟩
      rw [hΩp_graph] at h1
      refine ⟨y - x_star, ⟨by rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact Metric.mem_ball.mp hyB, ?_⟩, by abel⟩
      have hre : y = x_star + (y - x_star) := by abel
      have hc := hcoord_shift (y - x_star); rw [← hre] at hc
      have h12 := h1.2
      rw [hc.1, hc.2] at h12
      dsimp only [g_s]; linarith
  have hUm_im : (fun z => x_star + z) '' U_minus = Ωm ∩ Metric.ball x_star ρ₀ := by
    ext y; simp only [mem_image, U_minus, Set.mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨z, ⟨hzB, hltg⟩, rfl⟩
      have hyB : x_star + z ∈ Metric.ball x_star ρ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa [Metric.mem_ball, dist_zero_right] using hzB
      have hc := hcoord_shift z
      have h1 : x_star + z ∈ { x | x ∈ Metric.ball x₀ c_rad ∧ lastCoord hN (Q₀ (x - x₀)) < g₀ (projHoriz hN (Q₀ (x - x₀))) } :=
        ⟨hBρ₀_sub_c (Metric.ball_subset_closedBall hyB), by rw [hc.1, hc.2]; dsimp only [g_s] at hltg; linarith⟩
      rw [← hΩm_graph] at h1; exact ⟨h1.1, hyB⟩
    · rintro ⟨hyΩm, hyB⟩
      have h1 : y ∈ Ωm ∩ Metric.ball x₀ c_rad := ⟨hyΩm, hBρ₀_sub_c (Metric.ball_subset_closedBall hyB)⟩
      rw [hΩm_graph] at h1
      refine ⟨y - x_star, ⟨by rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact Metric.mem_ball.mp hyB, ?_⟩, by abel⟩
      have hre : y = x_star + (y - x_star) := by abel
      have hc := hcoord_shift (y - x_star); rw [← hre] at hc
      have h12 := h1.2
      rw [hc.1, hc.2] at h12
      dsimp only [g_s]; linarith
  have hsplit_ρ₀ : Metric.ball x_star ρ₀ \ M.K =
      ((fun z => x_star + z) '' U_plus) ∪ ((fun z => x_star + z) '' U_minus) := by
    rw [hUp_im, hUm_im]
    ext y; simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
    have hsub_r : Metric.ball x_star ρ₀ ⊆ Metric.ball x₀ r_star :=
      (Metric.ball_subset_closedBall.trans hBρ₀_sub_c).trans (Metric.ball_subset_ball (by linarith))
    constructor
    · rintro ⟨hyB, hyK⟩
      have h1 : y ∈ Metric.ball x₀ r_star \ M.K := ⟨hsub_r hyB, hyK⟩
      rw [hΩ_cov] at h1
      rcases h1.1 with hp | hm
      · exact Or.inl ⟨hp, hyB⟩
      · exact Or.inr ⟨hm, hyB⟩
    · rintro (⟨hp, hyB⟩ | ⟨hm, hyB⟩)
      · have h1 : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x₀ r_star := ⟨Or.inl hp, hsub_r hyB⟩
        rw [← hΩ_cov] at h1; exact ⟨hyB, h1.2⟩
      · have h1 : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x₀ r_star := ⟨Or.inr hm, hsub_r hyB⟩
        rw [← hΩ_cov] at h1; exact ⟨hyB, h1.2⟩
  have hdisj_pm : Disjoint ((fun z => x_star + z) '' U_plus) ((fun z => x_star + z) '' U_minus) := by
    rw [hUp_im, hUm_im]; exact hΩ_disj.mono inter_subset_left inter_subset_left
  have hEL_plus := weak_EL_on_graph_side hN M hρ₀_pos hBρ₀_sub_Ω hUplus_open (hΩm_open.inter Metric.isOpen_ball)
    (fun _ h => h.1) (by rwa [hUm_im] at hsplit_ρ₀) (by rwa [hUm_im] at hdisj_pm)
  have hEL_minus := weak_EL_on_graph_side hN M hρ₀_pos hBρ₀_sub_Ω hUminus_open (hΩp_open.inter Metric.isOpen_ball)
    (fun _ h => h.1) (by rw [union_comm, hUp_im] at hsplit_ρ₀; exact hsplit_ρ₀)
    (by rw [hUp_im] at hdisj_pm; exact hdisj_pm.symm)
  -- Apply gm12_c1gamma_elastic_boundary_grad_bound to U_plus and U_minus
  obtain ⟨ρ₁p, M₁p, hρ₁p_pos, hρ₁p_le, hM₁p_nn, hgrad_p⟩ :=
    ext.gm12_c1gamma_elastic_boundary_grad_bound Q₀ g_s ρ₀ γ C_g₀ (fun z => M.u (x_star + z))
      hρ₀_pos hγ0 hγ1 hg_s_cd hg_s_zero hg_s_hold hg_s_slope hEL_plus.1 hEL_plus.2
  let Q₀_neg : Euc N ≃ₗᵢ[ℝ] Euc N := Q₀.trans (reflectLastCoord hN)
  have hUminus_eq_neg : { x : Euc N | x ∈ Metric.ball (0 : Euc N) ρ₀ ∧
      (-g_s) (projHoriz hN (Q₀_neg x)) < lastCoord hN (Q₀_neg x) } = U_minus := by
    ext x; simp only [U_minus, Set.mem_ofPred_eq, Q₀_neg, LinearIsometryEquiv.trans_apply,
      projHoriz_reflectLastCoord, lastCoord_reflectLastCoord, Pi.neg_apply, neg_lt_neg_iff]
  have hneg_hold : HolderOnWith C_g₀ γ (fderiv ℝ (-g_s)) (Metric.ball (0 : Euc (N - 1)) ρ₀) := by
    intro z₁ hz₁ z₂ hz₂
    have h1 : fderiv ℝ (-g_s) z₁ = -(fderiv ℝ g_s z₁) := fderiv_neg
    have h2 : fderiv ℝ (-g_s) z₂ = -(fderiv ℝ g_s z₂) := fderiv_neg
    rw [h1, h2, edist_neg_neg]; exact hg_s_hold z₁ hz₁ z₂ hz₂
  have hneg_slope : ∀ z' ∈ Metric.ball (0 : Euc (N - 1)) ρ₀, ‖fderiv ℝ (-g_s) z'‖ ≤ 1 / 4 := fun z' hz' => by
    rw [fderiv_neg, norm_neg]; exact hg_s_slope z' hz'
  obtain ⟨ρ₁m, M₁m, hρ₁m_pos, hρ₁m_le, hM₁m_nn, hgrad_m⟩ :=
    ext.gm12_c1gamma_elastic_boundary_grad_bound Q₀_neg (-g_s) ρ₀ γ C_g₀ (fun z => M.u (x_star + z))
      hρ₀_pos hγ0 hγ1 hg_s_cd.neg (by simp [hg_s_zero]) hneg_hold hneg_slope
      (by rw [hUminus_eq_neg]; exact hEL_minus.1) (by rw [hUminus_eq_neg]; exact hEL_minus.2)
  rw [hUminus_eq_neg] at hgrad_m
  -- Combine into uniform linear decay ω_u(x, R) ≤ C_star_loc * R on B(x_star, ρ₁ / 2)
  set ρ₁ : ℝ := min ρ₁p ρ₁m
  set M_grad : ℝ := max M₁p M₁m
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ₁p_pos hρ₁m_pos
  have hρ₁_le : ρ₁ ≤ ρ₀ / 4 := le_trans (min_le_left _ _) hρ₁p_le
  have hM_nn : 0 ≤ M_grad := le_trans hM₁p_nn (le_max_left _ _)
  have hgrad_both : ∀ᵐ y ∂(volume.restrict (Metric.ball x_star ρ₁ \ M.K)),
      frobNormSq (symGrad M.u (Ω \ M.K) y) ≤ M_grad := by
    have hmp_sub : MeasurePreserving (fun y : Euc N => y - x_star) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-x_star)
    have hΩK_open : IsOpen (Ω \ M.K) := by
      obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
      have : Ω \ M.K = Ω \ FK := by rw [hKF]; ext y; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
      rw [this]; exact M.hΩ_open.sdiff hFK
    have hsym_eq_p : ∀ᵐ z ∂(volume.restrict U_plus),
        symGrad (fun z => M.u (x_star + z)) U_plus z = symGrad M.u (Ω \ M.K) (x_star + z) := by
      have hV₁_sub : (fun z => x_star + z) '' U_plus ⊆ Ω \ M.K := by
        rw [hUp_im]; intro y ⟨hyΩp, hyB⟩
        have h1 : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x₀ r_star :=
          ⟨Or.inl hyΩp, (hBρ₀_sub_c (Metric.ball_subset_closedBall hyB) |> Metric.ball_subset_ball (by linarith))⟩
        rw [← hΩ_cov] at h1; exact ⟨hB_sub h1.1, h1.2⟩
      exact symGrad_shift_eq_ae_open hUplus_open hΩK_open x_star M.u hV₁_sub hEL_plus.1.1 M.hu_w12
    have hsym_eq_m : ∀ᵐ z ∂(volume.restrict U_minus),
        symGrad (fun z => M.u (x_star + z)) U_minus z = symGrad M.u (Ω \ M.K) (x_star + z) := by
      have hV₁_sub : (fun z => x_star + z) '' U_minus ⊆ Ω \ M.K := by
        rw [hUm_im]; intro y ⟨hyΩm, hyB⟩
        have h1 : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x₀ r_star :=
          ⟨Or.inr hyΩm, (hBρ₀_sub_c (Metric.ball_subset_closedBall hyB) |> Metric.ball_subset_ball (by linarith))⟩
        rw [← hΩ_cov] at h1; exact ⟨hB_sub h1.1, h1.2⟩
      exact symGrad_shift_eq_ae_open hUminus_open hΩK_open x_star M.u hV₁_sub hEL_minus.1.1 M.hu_w12
    have hp_ae := (ae_restrict_iff' (hUplus_open.inter Metric.isOpen_ball).measurableSet).mp hgrad_p
    have hm_ae := (ae_restrict_iff' (hUminus_open.inter Metric.isOpen_ball).measurableSet).mp hgrad_m
    have hsp_ae := (ae_restrict_iff' hUplus_open.measurableSet).mp hsym_eq_p
    have hsm_ae := (ae_restrict_iff' hUminus_open.measurableSet).mp hsym_eq_m
    have hB1K_meas : MeasurableSet (Metric.ball x_star ρ₁ \ M.K) := by
      obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
      have : Metric.ball x_star ρ₁ \ M.K = Metric.ball x_star ρ₁ \ FK := by
        rw [hKF]; ext y; simp only [Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hF => h2 ⟨hF, hBρ₀_sub_Ω (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) h1))⟩⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩⟩
      rw [this]; exact measurableSet_ball.diff hFK.measurableSet
    rw [ae_restrict_iff' hB1K_meas]
    filter_upwards [hmp_sub.quasiMeasurePreserving.ae hp_ae, hmp_sub.quasiMeasurePreserving.ae hm_ae,
      hmp_sub.quasiMeasurePreserving.ae hsp_ae, hmp_sub.quasiMeasurePreserving.ae hsm_ae]
      with y hpy hmy hspy hsmy ⟨hyB1, hyNotK⟩
    have hyB0 : y ∈ Metric.ball x_star ρ₀ := Metric.ball_subset_ball (by linarith) hyB1
    have hy_split : y ∈ ((fun z => x_star + z) '' U_plus) ∪ ((fun z => x_star + z) '' U_minus) :=
      hsplit_ρ₀ ▸ ⟨hyB0, hyNotK⟩
    have hy_sub_B1 : y - x_star ∈ Metric.ball (0 : Euc N) ρ₁ := by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact Metric.mem_ball.mp hyB1
    rcases hy_split with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩
    · have hz_eq : y - x_star = z := by dsimp only at heq; rw [← heq, add_sub_cancel_left]
      have hz_mem : y - x_star ∈ U_plus := hz_eq.symm ▸ hz
      have h1 := hpy ⟨hz_mem, Metric.ball_subset_ball (min_le_left _ _) hy_sub_B1⟩
      have h2 := hspy hz_mem
      rw [add_sub_cancel] at h2
      rw [← h2]; exact le_trans h1 (le_max_left _ _)
    · have hz_eq : y - x_star = z := by dsimp only at heq; rw [← heq, add_sub_cancel_left]
      have hz_mem : y - x_star ∈ U_minus := hz_eq.symm ▸ hz
      have h1 := hmy ⟨hz_mem, Metric.ball_subset_ball (min_le_right _ _) hy_sub_B1⟩
      have h2 := hsmy hz_mem
      rw [add_sub_cancel] at h2
      rw [← h2]; exact le_trans h1 (le_max_right _ _)
  -- Linear energy decay ω_u(x, R) ≤ (M_grad * unitBallVol N) * R on B(x_star, ρ₁ / 2)
  set C_el_loc : ℝ := M_grad * unitBallVol N
  have hC_el_nn : 0 ≤ C_el_loc := by
    dsimp only [C_el_loc]; exact mul_nonneg hM_nn (by unfold unitBallVol; split_ifs; norm_num; exact ENNReal.toReal_nonneg)
  have hω_lin : ∀ x ∈ M.K ∩ Metric.ball x_star (ρ₁ / 2), ∀ R : ℝ, 0 < R → R ≤ ρ₁ / 2 →
      omegaU M.u M.K Ω x R ≤ C_el_loc * R ^ (1 : ℝ) := by
    intro x ⟨_, hxB⟩ R hR hR_le
    rw [Real.rpow_one]
    have hBxR_sub : Metric.ball x R \ M.K ⊆ Metric.ball x_star ρ₁ \ M.K :=
      Set.sdiff_subset_sdiff_left fun y hy => by
        rw [Metric.mem_ball] at hy hxB ⊢; linarith [dist_triangle y x x_star]
    have hint_BxR : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y)) (Metric.ball x R \ M.K) volume := by
      have h1 := (M.hloc_fin (Metric.ball x_star ρ₀) Metric.isOpen_ball
        (closure_ball_subset_closedBall.trans hBρ₀_sub_Ω)
        ((isCompact_closedBall x_star ρ₀).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)).1
      exact h1.mono_set (hBxR_sub.trans (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))))
    have hle_int : (∫ y in Metric.ball x R \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y)) ≤
        M_grad * (volume (Metric.ball x R)).toReal := by
      have h1 : (∫ y in Metric.ball x R \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y)) ≤
          ∫ _ in Metric.ball x R \ M.K, M_grad :=
        integral_mono_ae hint_BxR (integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)))
          (ae_restrict_of_ae_restrict_of_subset hBxR_sub hgrad_both)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
      have hvol_le : (volume (Metric.ball x R \ M.K)).toReal ≤ (volume (Metric.ball x R)).toReal :=
        ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top) (measure_mono Set.sdiff_subset)
      nlinarith
    have hvol_ball : (volume (Metric.ball x R)).toReal = unitBallVol N * R ^ N := by
      rw [Measure.addHaar_ball_of_pos volume x hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        finrank_euclideanSpace_fin]
      have hN0 : N ≠ 0 := by omega
      unfold unitBallVol; simp only [hN0, ↓reduceIte]; ring
    unfold omegaU
    have hN_pow : R ^ N = R ^ (N - 1) * R := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ]
    have hpow : R ^ (1 - (N : ℤ)) * (R ^ N) = R := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast, hN_pow]
      field_simp [ne_of_gt (pow_pos hR (N - 1))]
    calc R ^ (1 - (N : ℤ)) * ∫ y in Metric.ball x R \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y)
        ≤ R ^ (1 - (N : ℤ)) * (M_grad * (unitBallVol N * R ^ N)) := by
          rw [← hvol_ball]; exact mul_le_mul_of_nonneg_left hle_int (zpow_nonneg (le_of_lt hR) _)
      _ = M_grad * unitBallVol N * (R ^ (1 - (N : ℤ)) * R ^ N) := by ring
      _ = C_el_loc * R := by dsimp only [C_el_loc]; rw [hpow]
  -- α = 1 perimeter almost-minimality on B(x_star, ρ₁ / (200 * 100000)) via perim_almost_min_from_omega_bound
  set Λ₁ : ℝ := CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ N * C_el_loc
  have hΛ₁_nn : 0 ≤ Λ₁ := by
    dsimp only [Λ₁]; have := le_trans (le_of_lt CE.hc₀) CE.hC₀; have := ext.hC_LL_ext; positivity
  have hBρ₁_sub_rstar : Metric.ball x_star ρ₁ ⊆ Metric.ball x₀ r_star :=
    ((Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hBρ₀_sub_c)).trans
      (Metric.ball_subset_ball (by linarith))
  have hBρ₁_half_sub : Metric.ball x_star (ρ₁ / 2) ⊆ Metric.ball x₀ (r_star / 2) :=
    ((Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hBρ₀_sub_c)).trans
      (Metric.ball_subset_ball (le_of_lt hc_lt))
  have hperim_am1 : ∀ (z : Euc N) (r : ℝ), 0 < r →
      Metric.ball z r ⊆ Metric.ball x_star (ρ₁ / (200 * 100000)) →
      ∀ F : Set (Euc N), MeasurableSet F → closure (symmDiff F Ωp) ⊆ Metric.ball z r →
      perimeter Ωp (Metric.ball z r) ≤ perimeter F (Metric.ball z r) + ENNReal.ofReal (Λ₁ * r ^ N) := by
    intro z r hr hBz F hF_meas hsymm_cl
    have h1 := perim_almost_min_from_omega_bound hN ext M hρ₁_pos hC_el_nn zero_le_one
      (hBρ₁_sub_rstar.trans hB_sub) hΩp_open hΩm_open hΩ_disj
      (by
        ext y; simp only [Set.mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨hy1, hyK⟩
          have hmem : y ∈ Metric.ball x₀ r_star \ M.K := ⟨hBρ₁_sub_rstar hy1, hyK⟩
          rw [hΩ_cov] at hmem; exact ⟨hmem.1, hy1⟩
        · rintro ⟨hyu, hy1⟩
          have hmem : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x₀ r_star := ⟨hyu, hBρ₁_sub_rstar hy1⟩
          rw [← hΩ_cov] at hmem; exact ⟨hy1, hmem.2⟩)
      (fun V hV hVsub => hperim_eq V hV (hVsub.trans hBρ₁_sub_rstar))
      (fun x hx R hR hRsub => hbil x ⟨hx.1, hBρ₁_sub_rstar hx.2⟩ R hR (hRsub.trans hBρ₁_sub_rstar))
      hω_lin (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBρ₁_sub_rstar)) hK_fin)
      (fun x hx s hs => hΩ_dense x ⟨hx.1, hBρ₁_half_sub hx.2⟩ s hs) hr hBz F hF_meas hsymm_cl
    simp only [zeroGauge, zero_mul, add_zero, Real.rpow_one] at h1
    have heq_Λ : CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * C_el_loc * (48 * 100000 * r) * r ^ (N - 1) =
        Λ₁ * r ^ N := by
      have hN_pow : (48 * 100000 : ℝ) ^ N = (48 * 100000 : ℝ) ^ (N - 1) * (48 * 100000) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [pow_succ]
      have hr_pow : r ^ N = r ^ (N - 1) * r := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [pow_succ]
      dsimp only [Λ₁]; rw [hN_pow, hr_pow]; ring
    rwa [heq_Λ] at h1
  -- Frozen-area Dirichlet comparison + Campanato iteration + Giaquinta -> C^{1, 1/2}!
  obtain ⟨C_s, hC_s_ge1, hdirichlet⟩ :=
    ext.gt01_frozen_area_dirichlet g_s ρ₀ γ C_g₀ hρ₀_pos hγ0 hγ1 hg_s_cd hg_s_zero hg_s_hold hg_s_slope
  -- Constants for Giaquinta iteration: α = N + 1, β = N
  set C_g0_r : ℝ := (C_g₀ : ℝ)
  set A_it : ℝ := 4 * ext.C_camp_area * C_s + 1
  have hA_it_pos : 0 < A_it := by dsimp only [A_it]; have := ext.hC_camp_area; positivity
  obtain ⟨ε_gia, C_gia, hε_gia_pos, hC_gia_pos, hgia⟩ :=
    giaquinta_iteration (A := A_it) (α := (N + 1 : ℕ)) (β := (N : ℕ)) hA_it_pos
      (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast Nat.lt_succ_self N)
  set K_err : ℝ := 128 * (2 * C_g0_r + C_s ^ 2 + 1)
  have hK_err_pos : 0 < K_err := by dsimp only [K_err]; positivity
  -- Choose small radius r_camp so all geometric + Hölder + Giaquinta smallness bounds hold simultaneously
  let r_camp : ℝ := min (ρ₁ / (1600 * 100000))
    (min ((1 / (4 * C_s)) ^ ((γ : ℝ)⁻¹))
      (min ((ε_gia / K_err) ^ ((γ : ℝ)⁻¹)) (ρ₀ / 8)))
  have hr_camp_pos : 0 < r_camp := by
    dsimp only [r_camp]
    exact lt_min (by positivity) (lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity)))
  have hCs_rpow : ∀ r : ℝ, 0 < r → r ≤ r_camp → C_s * r ^ (γ : ℝ) ≤ 1 / 4 := fun r hr hle => by
    have h1 : r ≤ (1 / (4 * C_s)) ^ ((γ : ℝ)⁻¹) := le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : r ^ (γ : ℝ) ≤ 1 / (4 * C_s) := by
      calc r ^ (γ : ℝ) ≤ ((1 / (4 * C_s)) ^ ((γ : ℝ)⁻¹)) ^ (γ : ℝ) :=
            Real.rpow_le_rpow (le_of_lt hr) h1 (le_of_lt (by exact_mod_cast hγ0))
        _ = 1 / (4 * C_s) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (ne_of_gt (by exact_mod_cast hγ0 : (0 : ℝ) < (γ : ℝ))),
              Real.rpow_one]
    calc C_s * r ^ (γ : ℝ) ≤ C_s * (1 / (4 * C_s)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 1 / 4 := by field_simp [ne_of_gt (by linarith : 0 < C_s)]
  have hKerr_rpow : ∀ r : ℝ, 0 < r → r ≤ r_camp → K_err * r ^ (γ : ℝ) ≤ ε_gia := fun r hr hle => by
    have h1 : r ≤ (ε_gia / K_err) ^ ((γ : ℝ)⁻¹) :=
      le_trans hle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 : r ^ (γ : ℝ) ≤ ε_gia / K_err := by
      calc r ^ (γ : ℝ) ≤ ((ε_gia / K_err) ^ ((γ : ℝ)⁻¹)) ^ (γ : ℝ) :=
            Real.rpow_le_rpow (le_of_lt hr) h1 (le_of_lt (by exact_mod_cast hγ0))
        _ = ε_gia / K_err := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (ne_of_gt (by exact_mod_cast hγ0 : (0 : ℝ) < (γ : ℝ))),
              Real.rpow_one]
    calc K_err * r ^ (γ : ℝ) ≤ K_err * (ε_gia / K_err) := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_err_pos)
      _ = ε_gia := mul_div_cancel₀ _ (ne_of_gt hK_err_pos)
  -- Key Campanato inequality on every disk B(x', r) with x' ∈ B(0, r_camp) and 0 < r ≤ r_camp!
  have hcamp_step : ∀ (x' : Euc (N - 1)) (s r : ℝ),
      x' ∈ Metric.ball (0 : Euc (N - 1)) r_camp → 0 < s → s ≤ r → r ≤ r_camp →
      let avg_s := (volume (Metric.ball x' s)).toReal⁻¹ • ∫ y' in Metric.ball x' s, fderiv ℝ g_s y'
      let avg_r := (volume (Metric.ball x' r)).toReal⁻¹ • ∫ y' in Metric.ball x' r, fderiv ℝ g_s y'
      (∫ y' in Metric.ball x' s, ‖fderiv ℝ g_s y' - avg_s‖ ^ 2) ≤
        A_it * ((s / r) ^ ((N + 1 : ℕ) : ℝ) + ε_gia) *
          (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - avg_r‖ ^ 2) +
        (32 * Λ₁ * 3 ^ N) * r ^ ((N : ℕ) : ℝ) := by
    intro x' s r hx' hs hsr hr_le
    dsimp only
    have hr : 0 < r := lt_of_lt_of_le hs hsr
    have hx'_norm_lt : ‖x'‖ < r_camp := by simpa [Metric.mem_ball, dist_zero_right] using hx'
    have hBx2r_sub : Metric.ball x' (2 * r) ⊆ Metric.ball (0 : Euc (N - 1)) ρ₀ := fun y' hy' => by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : dist y' x' < 2 * r := Metric.mem_ball.mp hy'
      have h2 : r_camp ≤ ρ₀ / 8 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have htri := dist_triangle y' x' 0
      rw [dist_zero_right, dist_zero_right] at htri; linarith
    obtain ⟨h₀, hh₀_cont, hh₀_cd, hh₀_out, hh₀_bd, horth1, horth2, hdir_min, hcamp_h0⟩ :=
      hdirichlet x' r hr hBx2r_sub
    set pStar : Euc (N - 1) →L[ℝ] ℝ := (volume (Metric.ball x' r)).toReal⁻¹ • ∫ y' in Metric.ball x' r, fderiv ℝ g_s y'
    set avg_s : Euc (N - 1) →L[ℝ] ℝ := (volume (Metric.ball x' s)).toReal⁻¹ • ∫ y' in Metric.ball x' s, fderiv ℝ g_s y'
    set avg_h0_s : Euc (N - 1) →L[ℝ] ℝ := (volume (Metric.ball x' s)).toReal⁻¹ • ∫ y' in Metric.ball x' s, fderiv ℝ h₀ y'
    set avg_h0_r : Euc (N - 1) →L[ℝ] ℝ := (volume (Metric.ball x' r)).toReal⁻¹ • ∫ y' in Metric.ball x' r, fderiv ℝ h₀ y'
    -- Bound ‖pStar‖ ≤ 1/4
    have hpStar_norm : ‖pStar‖ ≤ 1 / 4 := by
      have hvol_pos : 0 < (volume (Metric.ball x' r)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x' hr)) (ne_of_lt measure_ball_lt_top)
      dsimp only [pStar]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvol_pos)]
      have h1 : ‖∫ y' in Metric.ball x' r, fderiv ℝ g_s y'‖ ≤ ∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y'‖ :=
        norm_integral_le_integral_norm _
      have h2 : (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y'‖) ≤ ∫ _ in Metric.ball x' r, (1 / 4 : ℝ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (ne_of_lt measure_ball_lt_top)) measurableSet_ball
          fun y' hy' => hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith) hy'))
        exact ((hg_s_cd.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
          (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h2
      calc (volume (Metric.ball x' r)).toReal⁻¹ * ‖∫ y' in Metric.ball x' r, fderiv ℝ g_s y'‖
          ≤ (volume (Metric.ball x' r)).toReal⁻¹ * ((volume (Metric.ball x' r)).toReal * (1 / 4)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (inv_nonneg.mpr (le_of_lt hvol_pos))
        _ = 1 / 4 := by field_simp [ne_of_gt hvol_pos]
    -- Apply mag12_epigraph_area_diff + α = 1 perimeter almost-minimality via Q₀⁻¹ + x_star
    have hg_lip_B : ∀ y' ∈ Metric.ball x' r, |g_s y' - g_s x'| ≤ (1 / 4) * r := fun y' hy' => by
      have hconv : Convex ℝ (Metric.ball (0 : Euc (N - 1)) ρ₀) := convex_ball _ _
      have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le (f := g_s) (C := 1 / 4)
        (fun z' _ => hg_s_cd.differentiable (by simp) z')
        (fun z' hz' => hg_s_slope z' hz')
        (hBx2r_sub (Metric.mem_ball_self (by positivity)))
        (hBx2r_sub (Metric.ball_subset_ball (by linarith) hy'))
      rw [Real.norm_eq_abs] at hmv
      have hd : ‖y' - x'‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy'
      linarith
    have hmag := ext.mag12_epigraph_area_diff g_s h₀ x' r hr hg_s_cd hh₀_cont hh₀_cd hh₀_out fun y' hy' => by
      have h1 := hg_lip_B y' hy'
      have h2 := (hh₀_bd y' hy').1
      have h3 := (hh₀_bd y' hy').2
      have hCsr : C_s * r ^ (γ : ℝ) ≤ 1 / 4 := hCs_rpow r hr hr_le
      have hpow1 : r ^ (1 + (γ : ℝ)) = r * r ^ (γ : ℝ) := by rw [Real.rpow_add hr, Real.rpow_one]
      have hdiff_h0 : |h₀ y' - g_s y'| ≤ r / 4 := by
        rw [hpow1] at h2; nlinarith [Real.rpow_nonneg (le_of_lt hr) (γ : ℝ)]
      have hslope_g : ‖fderiv ℝ g_s y'‖ ≤ 1 / 4 := hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith) hy'))
      have hslope_h0 : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
        have htri : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
          have : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
          (conv_lhs => rw [this]); exact norm_add_le _ _
        linarith
      refine ⟨by linarith, by linarith [abs_sub_le (h₀ y') (g_s y') (g_s x')], by linarith, by linarith⟩
    set x_g : Euc N := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
      if h : i.val < N - 1 then x' ⟨i.val, h⟩ else g_s x'
    set Eg : Set (Euc N) := { y : Euc N | g_s (projHoriz hN y) < lastCoord hN y }
    set Eh : Set (Euc N) := { y : Euc N | h₀ (projHoriz hN y) < lastCoord hN y }
    obtain ⟨hEh_symm, hEg_fin, hEh_fin, harea_eq⟩ := hmag
    -- Transport Eg, Eh to physical coordinates via T(y) = x_star + Q₀.symm y
    let z_phys : Euc N := x_star + Q₀.symm x_g
    have hxg_norm : ‖x_g‖ ≤ 2 * r_camp := by
      have hg_x' : |g_s x'| ≤ (1 / 4) * r_camp := by
        have hconv : Convex ℝ (Metric.ball (0 : Euc (N - 1)) ρ₀) := convex_ball _ _
        have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le (f := g_s) (C := 1 / 4)
          (fun z' _ => hg_s_cd.differentiable (by simp) z')
          (fun z' hz' => hg_s_slope z' hz')
          (Metric.mem_ball_self hρ₀_pos) (hBx2r_sub (Metric.mem_ball_self (by positivity)))
        rw [hg_s_zero, sub_zero, sub_zero, Real.norm_eq_abs] at hmv; linarith
      have hsq : ‖x_g‖ ^ 2 = ‖x'‖ ^ 2 + (g_s x') ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, x_g, euc_equiv_symm_apply]
        have hsplit : (∑ i : Fin N, ‖if h : i.val < N - 1 then x' ⟨i.val, h⟩ else g_s x'‖ ^ 2) =
            (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1),
              ‖if h : i.val < N - 1 then x' ⟨i.val, h⟩ else g_s x'‖ ^ 2) +
            (∑ i ∈ Finset.univ.filter (fun j : Fin N => ¬ j.val < N - 1),
              ‖if h : i.val < N - 1 then x' ⟨i.val, h⟩ else g_s x'‖ ^ 2) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        have h1 : (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1),
            ‖if h : i.val < N - 1 then x' ⟨i.val, h⟩ else g_s x'‖ ^ 2) = ∑ i : Fin (N - 1), ‖x' i‖ ^ 2 := by
          refine (Finset.sum_nbij (fun i : Fin (N - 1) => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_).symm
          · intro i _; simp [i.isLt]
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
          · intro i _; simp [i.isLt]
        have h2 : Finset.univ.filter (fun j : Fin N => ¬ j.val < N - 1) = {⟨N - 1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [h1, h2, Finset.sum_singleton]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x_g, norm_nonneg x', abs_le.mp hg_x']
    have hBz3r_sub : Metric.ball z_phys (3 * r) ⊆ Metric.ball x_star (ρ₁ / (200 * 100000)) := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢
      have hz_d : dist z_phys x_star = ‖x_g‖ := by
        dsimp only [z_phys]; rw [dist_eq_norm, add_sub_cancel_left, Q₀.symm.norm_map]
      have hrc1 : r_camp ≤ ρ₁ / (1600 * 100000) := min_le_left _ _
      linarith [dist_triangle y z_phys x_star]
    have hBz3r_sub_ρ₀ : Metric.ball z_phys (3 * r) ⊆ Metric.ball x_star ρ₀ :=
      hBz3r_sub.trans (Metric.ball_subset_ball (by linarith))
    let T_iso : Euc N → Euc N := fun y => x_star + Q₀.symm y
    have hT_ball : T_iso '' Metric.ball x_g (3 * r) = Metric.ball z_phys (3 * r) := by
      ext y; simp only [mem_image, T_iso, z_phys, Metric.mem_ball, dist_eq_norm]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hre : (x_star + Q₀.symm w) - (x_star + Q₀.symm x_g) = Q₀.symm (w - x_g) := by
          rw [map_sub]; abel
        rwa [hre, Q₀.symm.norm_map]
      · intro hy
        refine ⟨Q₀ (y - x_star), ?_, by simp⟩
        have hre : Q₀ (y - x_star) - x_g = Q₀ (y - (x_star + Q₀.symm x_g)) := by
          rw [map_sub, map_sub, map_add, LinearIsometryEquiv.apply_symm_apply]; abel
        rwa [hre, Q₀.norm_map]
    -- Compare perimeter of T_iso '' Eg with Ωp on B(z_phys, 3 r)
    have hTEg_eq_Ωp : (T_iso '' Eg) ∩ Metric.ball z_phys (3 * r) = Ωp ∩ Metric.ball z_phys (3 * r) := by
      ext y; simp only [mem_inter_iff, mem_image, T_iso, Eg, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hyB⟩
        have hw_Bρ₀ : x_star + Q₀.symm w ∈ Metric.ball x_star ρ₀ := hBz3r_sub_ρ₀ hyB
        have hw_U : Q₀.symm w ∈ U_plus := by
          refine ⟨by rw [Metric.mem_ball, dist_zero_right]; simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hw_Bρ₀, ?_⟩
          simpa using hw
        have hmem : x_star + Q₀.symm w ∈ Ωp ∩ Metric.ball x_star ρ₀ := hUp_im ▸ ⟨Q₀.symm w, hw_U, rfl⟩
        exact ⟨hmem.1, hyB⟩
      · rintro ⟨hyΩp, hyB⟩
        have hmem : y ∈ (fun z => x_star + z) '' U_plus := hUp_im.symm ▸ ⟨hyΩp, hBz3r_sub_ρ₀ hyB⟩
        rcases hmem with ⟨z, ⟨_, hzgt⟩, rfl⟩
        exact ⟨⟨Q₀ z, by simpa using hzgt, by simp⟩, hyB⟩
    let F_comp : Set (Euc N) := (Ωp \ Metric.ball z_phys (3 * r)) ∪ ((T_iso '' Eh) ∩ Metric.ball z_phys (3 * r))
    have hEh_open : IsOpen Eh := isOpen_lt (hh₀_cont.comp (by
      refine (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      exact (EuclideanSpace.proj (⟨i.val, by omega⟩ : Fin N)).continuous))
      (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous
    have hF_meas : MeasurableSet F_comp :=
      (hΩp_open.measurableSet.diff measurableSet_ball).union
        ((Q₀.symm.toHomeomorph.trans (Homeomorph.addLeft x_star)).isOpenMap _ hEh_open |>.measurableSet.inter measurableSet_ball)
    have hF_symm_cl : closure (symmDiff F_comp Ωp) ⊆ Metric.ball z_phys (3 * r) := by
      have hsymm_eq : symmDiff F_comp Ωp = T_iso '' (symmDiff Eh Eg) := by
        have hsub_in : symmDiff Eh Eg ⊆ Metric.ball x_g (3 * r) := subset_closure.trans hEh_symm
        ext y; simp only [Set.mem_symmDiff, F_comp, mem_union, Set.mem_sdiff, mem_inter_iff]
        by_cases hyB : y ∈ Metric.ball z_phys (3 * r)
        · have hyEg : y ∈ T_iso '' Eg ↔ y ∈ Ωp := by
            have := Set.ext_iff.mp hTEg_eq_Ωp y; simpa [hyB] using this
          simp only [hyB, not_true_eq_false, and_false, false_or, and_true, ← hyEg]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rcases h1 with ⟨w, hw, rfl⟩
              exact ⟨w, Or.inl ⟨hw, fun hg => h2 ⟨w, hg, rfl⟩⟩, rfl⟩
            · rcases h1 with ⟨w, hw, rfl⟩
              exact ⟨w, Or.inr ⟨hw, fun hh => h2 ⟨w, hh, rfl⟩⟩, rfl⟩
          · rintro ⟨w, (⟨hh, hng⟩ | ⟨hg, hnh⟩), rfl⟩
            · exact Or.inl ⟨⟨w, hh, rfl⟩, fun ⟨w', hg', heq⟩ => hng (by
                have : w' = w := Q₀.symm.injective (add_left_cancel heq); rwa [← this])⟩
            · exact Or.inr ⟨⟨w, hg, rfl⟩, fun ⟨w', hh', heq⟩ => hnh (by
                have : w' = w := Q₀.symm.injective (add_left_cancel heq); rwa [← this])⟩
        · simp only [hyB, not_false_eq_true, and_true, and_false, or_false]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact absurd h1 h2
          · rintro ⟨w, hw, rfl⟩
            exact absurd (hT_ball ▸ ⟨w, hsub_in hw, rfl⟩) hyB
      rw [hsymm_eq]
      let hhomeo : Homeomorph (Euc N) (Euc N) := Q₀.symm.toHomeomorph.trans (Homeomorph.addLeft x_star)
      have hT_coe : (hhomeo : Euc N → Euc N) = T_iso := funext fun y => by simp [hhomeo, T_iso]
      have hcl : closure (T_iso '' symmDiff Eh Eg) = T_iso '' closure (symmDiff Eh Eg) := by
        rw [← hT_coe]; exact (hhomeo.image_closure _).symm
      rw [hcl, ← hT_ball]; exact Set.image_mono hEh_symm
    have hEg_open : IsOpen Eg := isOpen_lt (hg_s_cd.continuous.comp (by
      refine (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      exact (EuclideanSpace.proj (⟨i.val, by omega⟩ : Fin N)).continuous))
      (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous
    have hperim_Eg_eq : perimeter Ωp (Metric.ball z_phys (3 * r)) = perimeter Eg (Metric.ball x_g (3 * r)) := by
      have h1 : perimeter Ωp (Metric.ball z_phys (3 * r)) = perimeter (T_iso '' Eg) (Metric.ball z_phys (3 * r)) := by
        unfold perimeter; congr 1; ext φ; congr 1; ext _
        rw [hTEg_eq_Ωp]
      rw [h1, ← hT_ball]
      have hsim := perimeter_image_affine_sim hN Q₀ x_star zero_lt_one hEg_open.measurableSet
        (measurableSet_ball (x := x_g) (ε := 3 * r))
      dsimp only at hsim
      have hT_eq : (fun y : Euc N => x_star + (1 : ℝ) • Q₀.symm y) = T_iso := funext fun y => by
        simp [T_iso]
      rw [hT_eq, one_pow, ENNReal.ofReal_one, one_mul] at hsim
      exact hsim
    have hperim_Eh_eq : perimeter F_comp (Metric.ball z_phys (3 * r)) = perimeter Eh (Metric.ball x_g (3 * r)) := by
      have hF_eq : F_comp ∩ Metric.ball z_phys (3 * r) = (T_iso '' Eh) ∩ Metric.ball z_phys (3 * r) := by
        ext y; simp only [F_comp, mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
      have h1 : perimeter F_comp (Metric.ball z_phys (3 * r)) = perimeter (T_iso '' Eh) (Metric.ball z_phys (3 * r)) := by
        unfold perimeter; congr 1; ext φ; congr 1; ext _
        rw [hF_eq]
      rw [h1, ← hT_ball]
      have hsim := perimeter_image_affine_sim hN Q₀ x_star zero_lt_one hEh_open.measurableSet
        (measurableSet_ball (x := x_g) (ε := 3 * r))
      dsimp only at hsim
      have hT_eq : (fun y : Euc N => x_star + (1 : ℝ) • Q₀.symm y) = T_iso := funext fun y => by
        simp [T_iso]
      rw [hT_eq, one_pow, ENNReal.ofReal_one, one_mul] at hsim
      exact hsim
    have ham := hperim_am1 z_phys (3 * r) (by positivity) hBz3r_sub F_comp hF_meas hF_symm_cl
    rw [hperim_Eg_eq, hperim_Eh_eq] at ham
    -- Area-integral inequality: ∫ (√(1+|∇g_s|²) - √(1+|∇h₀|²)) ≤ Λ₁ (3r)^N
    have harea_diff : (∫ y' in Metric.ball x' r, Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2)) -
        (∫ y' in Metric.ball x' r, Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) ≤ Λ₁ * (3 * r) ^ N := by
      have hle_enn : ENNReal.ofReal (∫ y' in Metric.ball x' r, Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2)) ≤
          ENNReal.ofReal (∫ y' in Metric.ball x' r, Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) +
          ENNReal.ofReal (Λ₁ * (3 * r) ^ N) := by
        have hadd := add_le_add_right ham (ENNReal.ofReal (∫ y' in Metric.ball x' r, Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)))
        rw [add_comm (ENNReal.ofReal _) (perimeter Eg _), harea_eq,
          add_left_comm (ENNReal.ofReal _) (perimeter Eh _)] at hadd
        exact (ENNReal.add_le_add_iff_left (ne_of_lt hEh_fin)).mp hadd
      rw [← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_ball fun _ _ => Real.sqrt_nonneg _) (by positivity)] at hle_enn
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun _ _ => Real.sqrt_nonneg _),
        ENNReal.toReal_ofReal (add_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => Real.sqrt_nonneg _) (by positivity))] at h1
      linarith
    -- 2nd-order Taylor comparison via area_taylor_remainder + area_quad_lower + horth1 + horth2!
    set v₀ := gradVec pStar
    set s₀ := Real.sqrt (1 + ‖v₀‖ ^ 2)
    have hv₀_le : ‖v₀‖ ≤ 1 / 4 := by rw [gradVec_norm_eq]; exact hpStar_norm
    have hs₀_ge1 : 1 ≤ s₀ := by
      have : Real.sqrt 1 ≤ s₀ := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v₀]); simpa using this
    have hs₀_le2 : s₀ ≤ 2 := by
      have : s₀ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v₀])
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hg_osc_bd : ∀ y' ∈ Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ≤ 2 * C_g0_r * r ^ (γ : ℝ) := by
      intro y' hy'
      have hvol_pos : 0 < (volume (Metric.ball x' r)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x' hr)) (ne_of_lt measure_ball_lt_top)
      have hre : fderiv ℝ g_s y' - pStar =
          (volume (Metric.ball x' r)).toReal⁻¹ • ∫ z' in Metric.ball x' r, (fderiv ℝ g_s y' - fderiv ℝ g_s z') := by
        have hint_g : IntegrableOn (fderiv ℝ g_s) (Metric.ball x' r) volume :=
          ((hg_s_cd.continuous_fderiv (by simp)).continuousOn.integrableOn_compact
            (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
        rw [integral_sub (integrableOn_const (ne_of_lt measure_ball_lt_top)) hint_g,
          setIntegral_const, Measure.real_def, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hvol_pos), one_smul]
      rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvol_pos)]
      have h1 : ‖∫ z' in Metric.ball x' r, (fderiv ℝ g_s y' - fderiv ℝ g_s z')‖ ≤
          ∫ z' in Metric.ball x' r, ‖fderiv ℝ g_s y' - fderiv ℝ g_s z'‖ := norm_integral_le_integral_norm _
      have h2 : (∫ z' in Metric.ball x' r, ‖fderiv ℝ g_s y' - fderiv ℝ g_s z'‖) ≤
          ∫ _ in Metric.ball x' r, C_g0_r * (2 * r) ^ (γ : ℝ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (ne_of_lt measure_ball_lt_top)) measurableSet_ball fun z' hz' => ?_
        · exact (((continuousOn_const.sub (hg_s_cd.continuous_fderiv (by simp)).continuousOn).norm).integrableOn_compact
            (isCompact_closedBall x' r)).mono_set Metric.ball_subset_closedBall
        · have hhd := hg_s_hold.dist_le (hBx2r_sub (Metric.ball_subset_ball (by linarith) hy'))
            (hBx2r_sub (Metric.ball_subset_ball (by linarith) hz'))
          rw [dist_eq_norm] at hhd
          have hd_le : dist y' z' ≤ 2 * r := by
            have := dist_triangle y' x' z'
            rw [dist_comm x' z'] at this
            linarith [Metric.mem_ball.mp hy', Metric.mem_ball.mp hz']
          exact le_trans hhd (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hd_le (le_of_lt (by exact_mod_cast hγ0))) (NNReal.coe_nonneg _))
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h2
      have h2r : (2 * r) ^ (γ : ℝ) ≤ 2 * r ^ (γ : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hr)]
        have h2g : (2 : ℝ) ^ (γ : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (γ : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        exact mul_le_mul_of_nonneg_right h2g (Real.rpow_nonneg (le_of_lt hr) _)
      calc (volume (Metric.ball x' r)).toReal⁻¹ * ‖∫ z' in Metric.ball x' r, (fderiv ℝ g_s y' - fderiv ℝ g_s z')‖
          ≤ (volume (Metric.ball x' r)).toReal⁻¹ * ((volume (Metric.ball x' r)).toReal * (C_g0_r * (2 * r) ^ (γ : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (inv_nonneg.mpr (le_of_lt hvol_pos))
        _ = C_g0_r * (2 * r) ^ (γ : ℝ) := by field_simp [ne_of_gt hvol_pos]
        _ ≤ 2 * C_g0_r * r ^ (γ : ℝ) := by nlinarith [NNReal.coe_nonneg C_g₀]
    -- Pointwise lower bound on √(1+|∇g_s|²) - √(1+|∇h₀|²) minus the zero-integral orthogonal terms!
    let Q_bil : Euc (N - 1) → Euc (N - 1) → ℝ := fun a b =>
      s₀⁻¹ * inner ℝ a b - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ a) * (inner ℝ v₀ b)
    have hpt_taylor : ∀ y' ∈ Metric.ball x' r,
        (1 / 16 : ℝ) * ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2 ≤
          (Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) -
          s₀⁻¹ * inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) -
          Q_bil (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) +
          4 * (2 * C_g0_r * r ^ (γ : ℝ)) * ‖fderiv ℝ g_s y' - pStar‖ ^ 2 +
          4 * (C_s * r ^ (γ : ℝ)) * ‖fderiv ℝ h₀ y' - pStar‖ ^ 2 := by
      intro y' hy'
      set vg := gradVec (fderiv ℝ g_s y')
      set vh := gradVec (fderiv ℝ h₀ y')
      have hvg_norm : ‖vg‖ = ‖fderiv ℝ g_s y'‖ := gradVec_norm_eq _
      have hvh_norm : ‖vh‖ = ‖fderiv ℝ h₀ y'‖ := gradVec_norm_eq _
      have hvg_le : ‖vg‖ ≤ 1 := by
        rw [hvg_norm]; linarith [hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith) hy'))]
      have hvh_le : ‖vh‖ ≤ 1 := by
        rw [hvh_norm]
        have htri : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
          have : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
          (conv_lhs => rw [this]); exact norm_add_le _ _
        linarith [(hh₀_bd y' hy').2, hCs_rpow r hr hr_le]
      have htg := area_taylor_remainder v₀ vg hv₀_le hvg_le
      have hth := area_taylor_remainder v₀ vh hv₀_le hvh_le
      have hdiff_v : vg - v₀ = (vh - v₀) + (vg - vh) := by abel
      have hgv_sub : gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y') = vg - vh := by
        ext i; simp [gradVec, vg, vh]
      have hhv_sub : gradVec (fderiv ℝ h₀ y' - pStar) = vh - v₀ := by
        ext i; simp [gradVec, vh, v₀]
      have hgv_n : ‖vg - v₀‖ = ‖fderiv ℝ g_s y' - pStar‖ := by
        rw [← gradVec_norm_eq]; exact congrArg norm (by ext i; simp [gradVec, vg, v₀])
      have hhv_n : ‖vh - v₀‖ = ‖fderiv ℝ h₀ y' - pStar‖ := by
        rw [← gradVec_norm_eq]; exact congrArg norm (by ext i; simp [gradVec, vh, v₀])
      have hgh_n : ‖vg - vh‖ = ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ := by
        rw [← gradVec_norm_eq]; exact congrArg norm (by ext i; simp [gradVec, vg, vh])
      have hquad_exp : (1 / 2) * (s₀⁻¹ * ‖vg - v₀‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ (vg - v₀)) ^ 2) -
          (1 / 2) * (s₀⁻¹ * ‖vh - v₀‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ (vh - v₀)) ^ 2) =
          Q_bil (vh - v₀) (vg - vh) +
          (1 / 2) * (s₀⁻¹ * ‖vg - vh‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ (vg - vh)) ^ 2) := by
        dsimp only [Q_bil]
        rw [hdiff_v, norm_add_sq_real, inner_add_right]; ring
      have hcoerc : (1 / 16 : ℝ) * ‖vg - vh‖ ^ 2 ≤
          (1 / 2) * (s₀⁻¹ * ‖vg - vh‖ ^ 2 - s₀ ^ (-3 : ℤ) * (inner ℝ v₀ (vg - vh)) ^ 2) := by
        have h1 := area_quad_lower v₀ (vg - vh)
        dsimp only at h1
        have h2 : (1 / 8 : ℝ) ≤ (s₀ ^ 3)⁻¹ := by
          rw [one_div, inv_le_inv₀ (by norm_num) (pow_pos (by linarith only [hs₀_ge1]) 3)]
          have hs2 : s₀ ^ 2 ≤ 4 := by nlinarith only [hs₀_ge1, hs₀_le2]
          nlinarith only [hs₀_ge1, hs₀_le2, hs2]
        have hnn : 0 ≤ ‖vg - vh‖ ^ 2 := sq_nonneg _
        dsimp only [s₀] at h2 ⊢
        nlinarith only [h1, h2, hnn]
      have hinner_diff : inner ℝ v₀ (vg - v₀) - inner ℝ v₀ (vh - v₀) = inner ℝ v₀ (vg - vh) := by
        rw [← inner_sub_right]; congr 1; abel
      have hlin_diff : s₀⁻¹ * inner ℝ v₀ (vg - v₀) - s₀⁻¹ * inner ℝ v₀ (vh - v₀) =
          s₀⁻¹ * inner ℝ v₀ (vg - vh) := by
        rw [← mul_sub, hinner_diff]
      have hcub_g : ‖vg - v₀‖ ^ 3 ≤ (2 * C_g0_r * r ^ (γ : ℝ)) * ‖fderiv ℝ g_s y' - pStar‖ ^ 2 := by
        rw [hgv_n, show ‖fderiv ℝ g_s y' - pStar‖ ^ 3 = ‖fderiv ℝ g_s y' - pStar‖ * ‖fderiv ℝ g_s y' - pStar‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (hg_osc_bd y' hy') (sq_nonneg _)
      have hcub_h : ‖vh - v₀‖ ^ 3 ≤ (C_s * r ^ (γ : ℝ)) * ‖fderiv ℝ h₀ y' - pStar‖ ^ 2 := by
        rw [hhv_n, show ‖fderiv ℝ h₀ y' - pStar‖ ^ 3 = ‖fderiv ℝ h₀ y' - pStar‖ * ‖fderiv ℝ h₀ y' - pStar‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (hh₀_bd y' hy').2 (sq_nonneg _)
      rw [← hvg_norm, ← hvh_norm, ← hgh_n, hgv_sub, hhv_sub]
      have htg' := (abs_le.mp htg).1
      have hth' := (abs_le.mp hth).2
      dsimp only [s₀] at hquad_exp hcoerc hlin_diff ⊢
      linarith only [htg', hth', hquad_exp, hcoerc, hlin_diff, hcub_g, hcub_h]
    -- Integrate hpt_taylor over B(x', r)!
    have hint_diff_gh : (1 / 16 : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) ≤
        Λ₁ * (3 * r) ^ N +
        4 * (2 * C_g0_r + C_s ^ 2) * r ^ (γ : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by
      -- Every integrand in hpt_taylor is bounded & continuous on B(x', r), hence integrable on B(x', r)!
      have hcont_h0 : ContinuousOn (fderiv ℝ h₀) (Metric.ball x' r) := hh₀_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      have hcont_g : ContinuousOn (fderiv ℝ g_s) (Metric.ball x' r) := (hg_s_cd.continuous_fderiv (by simp)).continuousOn
      have hbd_int : ∀ (f : Euc (N - 1) → ℝ) (B_bd : ℝ), ContinuousOn f (Metric.ball x' r) →
          (∀ y' ∈ Metric.ball x' r, ‖f y'‖ ≤ B_bd) → IntegrableOn f (Metric.ball x' r) volume := fun f B_bd hfc hfb =>
        (integrableOn_const (ne_of_lt measure_ball_lt_top) (C := B_bd)).mono'
          (hfc.aestronglyMeasurable measurableSet_ball)
          ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hfb))
      have hint_lhs : IntegrableOn (fun y' => (1 / 16 : ℝ) * ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) (Metric.ball x' r) volume :=
        hbd_int _ 1 (continuousOn_const.mul ((hcont_g.sub hcont_h0).norm.pow 2)) fun y' hy' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 : ‖fderiv ℝ g_s y'‖ ≤ 1 / 4 := hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith only [hr]) hy'))
          have h2 : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
            have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
              have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
              (conv_lhs => rw [hre]); exact norm_add_le _ _
            linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
          have h3 : ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ≤ 1 := le_trans (norm_sub_le _ _) (by linarith only [h1, h2])
          have hnn := norm_nonneg (fderiv ℝ g_s y' - fderiv ℝ h₀ y')
          nlinarith only [h3, hnn]
      have hint_ag : IntegrableOn (fun y' => Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2)) (Metric.ball x' r) volume :=
        hbd_int _ 2 ((continuousOn_const.add (hcont_g.norm.pow 2)).sqrt) fun y' hy' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : ‖fderiv ℝ g_s y'‖ ≤ 1 / 4 := hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith only [hr]) hy'))
          have hnn := norm_nonneg (fderiv ℝ g_s y')
          calc Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith only [h1, hnn])
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hint_ah : IntegrableOn (fun y' => Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) (Metric.ball x' r) volume :=
        hbd_int _ 2 ((continuousOn_const.add (hcont_h0.norm.pow 2)).sqrt) fun y' hy' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have h2 : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
            have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
              have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
              (conv_lhs => rw [hre]); exact norm_add_le _ _
            linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
          have hnn := norm_nonneg (fderiv ℝ h₀ y')
          calc Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith only [h2, hnn])
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hint_o1 : IntegrableOn (fun y' => s₀⁻¹ * inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))) (Metric.ball x' r) volume :=
        hbd_int _ 2 (continuousOn_const.mul (continuousOn_const.inner ((gradVecCLM (N - 1)).continuous.comp_continuousOn (hcont_g.sub hcont_h0))))
          fun y' hy' => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith only [hs₀_ge1]))]
            have h1 := abs_real_inner_le_norm v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))
            rw [gradVec_norm_eq (fderiv ℝ g_s y' - fderiv ℝ h₀ y')] at h1
            have h2 : ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ≤ 1 := by
              have ha : ‖fderiv ℝ g_s y'‖ ≤ 1 / 4 := hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith only [hr]) hy'))
              have hb : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
                have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
                  have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
                  (conv_lhs => rw [hre]); exact norm_add_le _ _
                linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
              exact le_trans (norm_sub_le _ _) (by linarith only [ha, hb])
            have hs1 : s₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs₀_ge1
            have hs1_nn : 0 ≤ s₀⁻¹ := inv_nonneg.mpr (by linarith only [hs₀_ge1])
            have hdot : |inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| ≤ 1 := by
              have hnv := norm_nonneg v₀
              have hnd := norm_nonneg (fderiv ℝ g_s y' - fderiv ℝ h₀ y')
              nlinarith only [h1, hv₀_le, h2, hnv, hnd]
            have habs := abs_nonneg (inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')))
            nlinarith only [hs1, hs1_nn, hdot, habs]
      have hint_o2 : IntegrableOn (fun y' =>
          Q_bil (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))) (Metric.ball x' r) volume :=
        hbd_int _ 4
          ((continuousOn_const.mul (((gradVecCLM (N - 1)).continuous.comp_continuousOn (hcont_h0.sub continuousOn_const)).inner
              ((gradVecCLM (N - 1)).continuous.comp_continuousOn (hcont_g.sub hcont_h0)))).sub
            ((continuousOn_const.mul (continuousOn_const.inner ((gradVecCLM (N - 1)).continuous.comp_continuousOn (hcont_h0.sub continuousOn_const)))).mul
              (continuousOn_const.inner ((gradVecCLM (N - 1)).continuous.comp_continuousOn (hcont_g.sub hcont_h0)))))
          fun y' hy' => by
            dsimp only [Q_bil]; rw [Real.norm_eq_abs]
            have h1 : ‖gradVec (fderiv ℝ h₀ y' - pStar)‖ ≤ 1 := by
              rw [gradVec_norm_eq]; linarith only [(hh₀_bd y' hy').2, hCs_rpow r hr hr_le]
            have h2 : ‖gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')‖ ≤ 1 := by
              rw [gradVec_norm_eq]
              have ha : ‖fderiv ℝ g_s y'‖ ≤ 1 / 4 := hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith only [hr]) hy'))
              have hb : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
                have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
                  have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
                  (conv_lhs => rw [hre]); exact norm_add_le _ _
                linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
              exact le_trans (norm_sub_le _ _) (by linarith only [ha, hb])
            have hi_ab := abs_real_inner_le_norm (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))
            have hi_va := abs_real_inner_le_norm v₀ (gradVec (fderiv ℝ h₀ y' - pStar))
            have hi_vb := abs_real_inner_le_norm v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))
            have hs1 : s₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs₀_ge1
            have hs1_nn : 0 ≤ s₀⁻¹ := inv_nonneg.mpr (by linarith only [hs₀_ge1])
            have hs3 : s₀ ^ (-3 : ℤ) ≤ 1 := by
              rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ hs₀_ge1)
            have hs3_nn : 0 ≤ s₀ ^ (-3 : ℤ) := zpow_nonneg (by linarith only [hs₀_ge1]) _
            have hn1 := norm_nonneg (gradVec (fderiv ℝ h₀ y' - pStar))
            have hn2 := norm_nonneg (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))
            have hnv := norm_nonneg v₀
            have hbi1 : |inner ℝ (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| ≤ 1 := by
              nlinarith only [hi_ab, h1, h2, hn1, hn2]
            have hbi2 : |inner ℝ v₀ (gradVec (fderiv ℝ h₀ y' - pStar))| ≤ 1 := by
              nlinarith only [hi_va, hv₀_le, h1, hnv, hn1]
            have hbi3 : |inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| ≤ 1 := by
              nlinarith only [hi_vb, hv₀_le, h2, hnv, hn2]
            calc |s₀⁻¹ * inner ℝ (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) -
                    s₀ ^ (-3 : ℤ) * inner ℝ v₀ (gradVec (fderiv ℝ h₀ y' - pStar)) *
                      inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))|
                ≤ |s₀⁻¹ * inner ℝ (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| +
                  |s₀ ^ (-3 : ℤ) * inner ℝ v₀ (gradVec (fderiv ℝ h₀ y' - pStar)) *
                    inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| := abs_sub _ _
              _ ≤ 1 + 1 := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by linarith only [hs₀_ge1])), abs_of_nonneg hs3_nn]
                  have ha1 := abs_nonneg (inner ℝ (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')))
                  have ha2 := abs_nonneg (inner ℝ v₀ (gradVec (fderiv ℝ h₀ y' - pStar)))
                  have ha3 := abs_nonneg (inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')))
                  have ht1 : s₀⁻¹ * |inner ℝ (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| ≤ 1 := by
                    nlinarith only [hs1, hs1_nn, hbi1, ha1]
                  have ht2a : |inner ℝ v₀ (gradVec (fderiv ℝ h₀ y' - pStar))| * |inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| ≤ 1 := by
                    nlinarith only [hbi2, hbi3, ha2, ha3]
                  have ht2 : s₀ ^ (-3 : ℤ) * |inner ℝ v₀ (gradVec (fderiv ℝ h₀ y' - pStar))| *
                      |inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))| ≤ 1 := by
                    rw [mul_assoc]
                    have hmulnn := mul_nonneg ha2 ha3
                    nlinarith only [hs3, hs3_nn, ht2a, hmulnn]
                  linarith only [ht1, ht2]
              _ ≤ 4 := by norm_num
      have hint_gp : IntegrableOn (fun y' => ‖fderiv ℝ g_s y' - pStar‖ ^ 2) (Metric.ball x' r) volume :=
        hbd_int _ 1 ((hcont_g.sub continuousOn_const).norm.pow 2) fun y' hy' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : ‖fderiv ℝ g_s y' - pStar‖ ≤ 1 := le_trans (norm_sub_le _ _)
            (by linarith only [hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith only [hr]) hy')), hpStar_norm])
          have hnn := norm_nonneg (fderiv ℝ g_s y' - pStar)
          nlinarith only [h1, hnn]
      have hint_hp : IntegrableOn (fun y' => ‖fderiv ℝ h₀ y' - pStar‖ ^ 2) (Metric.ball x' r) volume :=
        hbd_int _ 1 ((hcont_h0.sub continuousOn_const).norm.pow 2) fun y' hy' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : ‖fderiv ℝ h₀ y' - pStar‖ ≤ 1 := by linarith only [(hh₀_bd y' hy').2, hCs_rpow r hr hr_le]
          have hnn := norm_nonneg (fderiv ℝ h₀ y' - pStar)
          nlinarith only [h1, hnn]
      have hi1 : IntegrableOn (fun y' => Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) (Metric.ball x' r) volume :=
        hint_ag.sub hint_ah
      have hi2 : IntegrableOn (fun y' => (Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) -
          s₀⁻¹ * inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))) (Metric.ball x' r) volume :=
        hi1.sub hint_o1
      have hi3 : IntegrableOn (fun y' => (Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) -
          s₀⁻¹ * inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) -
          Q_bil (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))) (Metric.ball x' r) volume :=
        hi2.sub hint_o2
      have hi4 : IntegrableOn (fun y' => (Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) -
          s₀⁻¹ * inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) -
          Q_bil (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) +
          4 * (2 * C_g0_r * r ^ (γ : ℝ)) * ‖fderiv ℝ g_s y' - pStar‖ ^ 2) (Metric.ball x' r) volume :=
        hi3.add (hint_gp.const_mul (4 * (2 * C_g0_r * r ^ (γ : ℝ))))
      have hi5 : IntegrableOn (fun y' => (Real.sqrt (1 + ‖fderiv ℝ g_s y'‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) -
          s₀⁻¹ * inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) -
          Q_bil (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y')) +
          4 * (2 * C_g0_r * r ^ (γ : ℝ)) * ‖fderiv ℝ g_s y' - pStar‖ ^ 2 +
          4 * (C_s * r ^ (γ : ℝ)) * ‖fderiv ℝ h₀ y' - pStar‖ ^ 2) (Metric.ball x' r) volume :=
        hi4.add (hint_hp.const_mul (4 * (C_s * r ^ (γ : ℝ))))
      have hint_mono := setIntegral_mono_on hint_lhs hi5 measurableSet_ball hpt_taylor
      have ho1_0 : (∫ y' in Metric.ball x' r, s₀⁻¹ * inner ℝ v₀ (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))) = 0 := horth1
      have ho2_0 : (∫ y' in Metric.ball x' r,
          Q_bil (gradVec (fderiv ℝ h₀ y' - pStar)) (gradVec (fderiv ℝ g_s y' - fderiv ℝ h₀ y'))) = 0 := horth2
      rw [integral_const_mul, integral_add hi4 (hint_hp.const_mul _),
        integral_add hi3 (hint_gp.const_mul _),
        integral_sub hi2 hint_o2, integral_sub hi1 hint_o1, integral_sub hint_ag hint_ah,
        ho1_0, ho2_0, sub_zero, sub_zero,
        integral_const_mul, integral_const_mul] at hint_mono
      have hdir_mul : 4 * (C_s * r ^ (γ : ℝ)) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - pStar‖ ^ 2) ≤
          4 * C_s ^ 2 * r ^ (γ : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hdir_min (by positivity : 0 ≤ 4 * (C_s * r ^ (γ : ℝ)))
        linarith only [this]
      have hlin_alg : 4 * (2 * C_g0_r * r ^ (γ : ℝ)) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) +
          4 * C_s ^ 2 * r ^ (γ : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) =
          4 * (2 * C_g0_r + C_s ^ 2) * r ^ (γ : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by ring
      linarith only [hint_mono, harea_diff, hdir_mul, hlin_alg]
    -- Combine Campanato decay of h₀ with L^2 mean-minimality (l2_mean_min_osc)
    have hosc_s_le : (∫ y' in Metric.ball x' s, ‖fderiv ℝ g_s y' - avg_s‖ ^ 2) ≤
        2 * (∫ y' in Metric.ball x' s, ‖fderiv ℝ h₀ y' - avg_h0_s‖ ^ 2) +
        2 * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) := by
      have h1 := l2_mean_min_osc (fderiv ℝ g_s) x' s hs (hg_s_cd.continuous_fderiv (by simp)).continuousOn avg_h0_s
      have hcont_h0 : ContinuousOn (fderiv ℝ h₀) (Metric.ball x' r) := hh₀_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      have hcont_g : ContinuousOn (fderiv ℝ g_s) (Metric.ball x' r) := (hg_s_cd.continuous_fderiv (by simp)).continuousOn
      have hbd_int : ∀ (f : Euc (N - 1) → ℝ) (B_bd : ℝ), ContinuousOn f (Metric.ball x' r) →
          (∀ y' ∈ Metric.ball x' r, ‖f y'‖ ≤ B_bd) → IntegrableOn f (Metric.ball x' r) volume := fun f B_bd hfc hfb =>
        (integrableOn_const (ne_of_lt measure_ball_lt_top) (C := B_bd)).mono'
          (hfc.aestronglyMeasurable measurableSet_ball)
          ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hfb))
      have hint_gs : IntegrableOn (fun y' => ‖fderiv ℝ g_s y' - avg_h0_s‖ ^ 2) (Metric.ball x' s) volume :=
        (((hg_s_cd.continuous_fderiv (by simp)).continuousOn.sub continuousOn_const).norm.pow 2
          |>.integrableOn_compact (isCompact_closedBall x' s)).mono_set Metric.ball_subset_closedBall
      have hint_h0s : IntegrableOn (fun y' => ‖fderiv ℝ h₀ y' - avg_h0_s‖ ^ 2) (Metric.ball x' s) volume := by
        refine (hbd_int (fun y' => ‖fderiv ℝ h₀ y' - avg_h0_s‖ ^ 2) ((1 + ‖avg_h0_s‖) ^ 2)
          ((hcont_h0.sub continuousOn_const).norm.pow 2) fun y' hy' => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hb : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
              have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
                have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
                (conv_lhs => rw [hre]); exact norm_add_le _ _
              linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
            have h3 : ‖fderiv ℝ h₀ y' - avg_h0_s‖ ≤ 1 + ‖avg_h0_s‖ := le_trans (norm_sub_le _ _) (by linarith only [hb])
            exact pow_le_pow_left₀ (norm_nonneg _) h3 2).mono_set (Metric.ball_subset_ball hsr)
      have hint_gh : IntegrableOn (fun y' => ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) (Metric.ball x' r) volume :=
        hbd_int _ 1 ((hcont_g.sub hcont_h0).norm.pow 2) fun y' hy' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have ha : ‖fderiv ℝ g_s y'‖ ≤ 1 / 4 := hg_s_slope y' (hBx2r_sub (Metric.ball_subset_ball (by linarith only [hr]) hy'))
          have hb : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
            have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
              have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
              (conv_lhs => rw [hre]); exact norm_add_le _ _
            linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
          have h3 : ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ≤ 1 := le_trans (norm_sub_le _ _) (by linarith only [ha, hb])
          have hnn := norm_nonneg (fderiv ℝ g_s y' - fderiv ℝ h₀ y')
          nlinarith only [h3, hnn]
      have h2 : (∫ y' in Metric.ball x' s, ‖fderiv ℝ g_s y' - avg_h0_s‖ ^ 2) ≤
          2 * (∫ y' in Metric.ball x' s, ‖fderiv ℝ h₀ y' - avg_h0_s‖ ^ 2) +
          2 * (∫ y' in Metric.ball x' s, ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint_h0s.const_mul 2)
          ((hint_gh.mono_set (Metric.ball_subset_ball hsr)).const_mul 2)]
        refine setIntegral_mono_on hint_gs ((hint_h0s.const_mul 2).add
          ((hint_gh.mono_set (Metric.ball_subset_ball hsr)).const_mul 2)) measurableSet_ball fun y' _ => ?_
        have htri : ‖fderiv ℝ g_s y' - avg_h0_s‖ ≤ ‖fderiv ℝ h₀ y' - avg_h0_s‖ + ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ := by
          have hre : fderiv ℝ g_s y' - avg_h0_s = (fderiv ℝ h₀ y' - avg_h0_s) + (fderiv ℝ g_s y' - fderiv ℝ h₀ y') := by abel
          (conv_lhs => rw [hre]); exact norm_add_le _ _
        have hn1 := norm_nonneg (fderiv ℝ g_s y' - avg_h0_s)
        have hn2 := norm_nonneg (fderiv ℝ h₀ y' - avg_h0_s)
        have hn3 := norm_nonneg (fderiv ℝ g_s y' - fderiv ℝ h₀ y')
        have hsq := sq_nonneg (‖fderiv ℝ h₀ y' - avg_h0_s‖ - ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖)
        nlinarith only [htri, hn1, hn2, hn3, hsq]
      have h3 : (∫ y' in Metric.ball x' s, ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) ≤
          ∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2 :=
        setIntegral_mono_set hint_gh (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall (Metric.ball_subset_ball hsr))
      linarith only [h1, h2, h3]
    have hosc_h0_r : (∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - avg_h0_r‖ ^ 2) ≤
        2 * C_s * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by
      have hcont_h0 : ContinuousOn (fderiv ℝ h₀) (Metric.ball x' r) := hh₀_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      have hbd_int : ∀ (f : Euc (N - 1) → ℝ) (B_bd : ℝ), ContinuousOn f (Metric.ball x' r) →
          (∀ y' ∈ Metric.ball x' r, ‖f y'‖ ≤ B_bd) → IntegrableOn f (Metric.ball x' r) volume := fun f B_bd hfc hfb =>
        (integrableOn_const (ne_of_lt measure_ball_lt_top) (C := B_bd)).mono'
          (hfc.aestronglyMeasurable measurableSet_ball)
          ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hfb))
      have hvol_pos : 0 < (volume (Metric.ball x' r)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x' hr)) (ne_of_lt measure_ball_lt_top)
      have hint_hp : IntegrableOn (fun y' => ‖fderiv ℝ h₀ y' - pStar‖ ^ 2) (Metric.ball x' r) volume :=
        hbd_int _ 1 ((hcont_h0.sub continuousOn_const).norm.pow 2) fun y' hy' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : ‖fderiv ℝ h₀ y' - pStar‖ ≤ 1 := by linarith only [(hh₀_bd y' hy').2, hCs_rpow r hr hr_le]
          have hnn := norm_nonneg (fderiv ℝ h₀ y' - pStar)
          nlinarith only [h1, hnn]
      have hint_h0_clm : IntegrableOn (fderiv ℝ h₀) (Metric.ball x' r) volume :=
        (integrableOn_const (ne_of_lt measure_ball_lt_top) (C := (1 : ℝ))).mono'
          (hcont_h0.aestronglyMeasurable measurableSet_ball)
          ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun y' hy' => by
            have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
              have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
              (conv_lhs => rw [hre]); exact norm_add_le _ _
            linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]))
      have hvol_fin : volume (Metric.ball x' r) ≠ ⊤ := ne_of_lt measure_ball_lt_top
      have hexact : (∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - avg_h0_r‖ ^ 2) ≤
          ∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - pStar‖ ^ 2 := by
        have hint_hr : IntegrableOn (fun y' => ‖fderiv ℝ h₀ y' - avg_h0_r‖ ^ 2) (Metric.ball x' r) volume :=
          hbd_int _ ((1 + ‖avg_h0_r‖) ^ 2) ((hcont_h0.sub continuousOn_const).norm.pow 2) fun y' hy' => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hb : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
              have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
                have hre : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
                (conv_lhs => rw [hre]); exact norm_add_le _ _
              linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
            have h3 : ‖fderiv ℝ h₀ y' - avg_h0_r‖ ≤ 1 + ‖avg_h0_r‖ := le_trans (norm_sub_le _ _) (by linarith only [hb])
            exact pow_le_pow_left₀ (norm_nonneg _) h3 2
        have hint_cross : IntegrableOn (fun y' =>
            2 * inner ℝ (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar))
            (Metric.ball x' r) volume :=
          hbd_int _ (2 * (1 + ‖avg_h0_r‖) * (‖avg_h0_r‖ + 1))
            (continuousOn_const.mul ((((gradVecCLM (N - 1)).continuous.comp_continuousOn hcont_h0).sub continuousOn_const).inner
              continuousOn_const)) fun y' hy' => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
            have h1 := abs_real_inner_le_norm (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar)
            have ha : ‖gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r‖ ≤ 1 + ‖avg_h0_r‖ := by
              have hre : gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r = gradVec (fderiv ℝ h₀ y' - avg_h0_r) := by
                ext i; simp [gradVec]
              rw [hre, gradVec_norm_eq]
              have hb : ‖fderiv ℝ h₀ y'‖ ≤ 1 / 2 := by
                have htr : ‖fderiv ℝ h₀ y'‖ ≤ ‖fderiv ℝ h₀ y' - pStar‖ + ‖pStar‖ := by
                  have hre2 : fderiv ℝ h₀ y' = (fderiv ℝ h₀ y' - pStar) + pStar := by abel
                  (conv_lhs => rw [hre2]); exact norm_add_le _ _
                linarith only [htr, (hh₀_bd y' hy').2, hCs_rpow r hr hr_le, hpStar_norm]
              exact le_trans (norm_sub_le _ _) (by linarith only [hb])
            have hb : ‖gradVec avg_h0_r - gradVec pStar‖ ≤ ‖avg_h0_r‖ + 1 := by
              have hre : gradVec avg_h0_r - gradVec pStar = gradVec (avg_h0_r - pStar) := by ext i; simp [gradVec]
              rw [hre, gradVec_norm_eq]; exact le_trans (norm_sub_le _ _) (by linarith only [hpStar_norm])
            have hn1 := norm_nonneg (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r)
            have hn2 := norm_nonneg (gradVec avg_h0_r - gradVec pStar)
            nlinarith only [h1, ha, hb, hn1, hn2]
        have hpt : ∀ y' : Euc (N - 1), ‖fderiv ℝ h₀ y' - pStar‖ ^ 2 =
            ‖fderiv ℝ h₀ y' - avg_h0_r‖ ^ 2 +
            2 * inner ℝ (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar) +
            ‖gradVec avg_h0_r - gradVec pStar‖ ^ 2 := fun y' => by
          have h1 : ‖fderiv ℝ h₀ y' - pStar‖ = ‖gradVec (fderiv ℝ h₀ y') - gradVec pStar‖ := by
            rw [← gradVec_norm_eq]; exact congrArg norm (by ext i; simp [gradVec])
          have h2 : ‖fderiv ℝ h₀ y' - avg_h0_r‖ = ‖gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r‖ := by
            rw [← gradVec_norm_eq]; exact congrArg norm (by ext i; simp [gradVec])
          have hre : gradVec (fderiv ℝ h₀ y') - gradVec pStar =
              (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) + (gradVec avg_h0_r - gradVec pStar) := by abel
          rw [h1, h2, hre, norm_add_sq_real]
        have hcross0 : (∫ y' in Metric.ball x' r,
            2 * inner ℝ (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar)) = 0 := by
          have hint_g1 : IntegrableOn (fun y' => gradVec (fderiv ℝ h₀ y')) (Metric.ball x' r) volume :=
            (gradVecCLM (N - 1)).integrable_comp hint_h0_clm
          have hint_g : IntegrableOn (fun y' => gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r)
              (Metric.ball x' r) volume :=
            hint_g1.sub (integrableOn_const hvol_fin)
          have hpull : (∫ y' in Metric.ball x' r,
              inner ℝ (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar)) =
              inner ℝ (∫ y' in Metric.ball x' r, (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r))
                (gradVec avg_h0_r - gradVec pStar) := by
            calc (∫ y' in Metric.ball x' r,
                    inner ℝ (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar))
                = ∫ y' in Metric.ball x' r,
                    inner ℝ (gradVec avg_h0_r - gradVec pStar) (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) :=
                  setIntegral_congr_fun measurableSet_ball fun y' _ => real_inner_comm _ _
              _ = inner ℝ (gradVec avg_h0_r - gradVec pStar)
                    (∫ y' in Metric.ball x' r, (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r)) :=
                  (innerSL ℝ (gradVec avg_h0_r - gradVec pStar)).integral_comp_comm hint_g
              _ = inner ℝ (∫ y' in Metric.ball x' r, (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r))
                    (gradVec avg_h0_r - gradVec pStar) :=
                  real_inner_comm _ _
          have hzero_vec : (∫ y' in Metric.ball x' r, (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r)) = 0 := by
            have hcomm : (∫ y' in Metric.ball x' r, gradVec (fderiv ℝ h₀ y')) =
                gradVec (∫ y' in Metric.ball x' r, fderiv ℝ h₀ y') :=
              (gradVecCLM (N - 1)).integral_comp_comm hint_h0_clm
            have hsm : gradVec ((volume (Metric.ball x' r)).toReal⁻¹ • ∫ y' in Metric.ball x' r, fderiv ℝ h₀ y') =
                (volume (Metric.ball x' r)).toReal⁻¹ • gradVec (∫ y' in Metric.ball x' r, fderiv ℝ h₀ y') :=
              (gradVecCLM (N - 1)).map_smul _ _
            rw [integral_sub hint_g1 (integrableOn_const hvol_fin), hcomm, setIntegral_const, Measure.real_def]
            change gradVec (∫ y' in Metric.ball x' r, fderiv ℝ h₀ y') -
              (volume (Metric.ball x' r)).toReal • gradVec ((volume (Metric.ball x' r)).toReal⁻¹ •
                ∫ y' in Metric.ball x' r, fderiv ℝ h₀ y') = 0
            rw [hsm, smul_smul, mul_inv_cancel₀ (ne_of_gt hvol_pos), one_smul, sub_self]
          rw [integral_const_mul, hpull, hzero_vec, inner_zero_left, mul_zero]
        have heq : (∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - pStar‖ ^ 2) =
            (∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - avg_h0_r‖ ^ 2) +
            (∫ y' in Metric.ball x' r,
              2 * inner ℝ (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar)) +
            (∫ _ in Metric.ball x' r, ‖gradVec avg_h0_r - gradVec pStar‖ ^ 2) := by
          have hint_hr_cross : IntegrableOn (fun y' => ‖fderiv ℝ h₀ y' - avg_h0_r‖ ^ 2 +
              2 * inner ℝ (gradVec (fderiv ℝ h₀ y') - gradVec avg_h0_r) (gradVec avg_h0_r - gradVec pStar))
              (Metric.ball x' r) volume := hint_hr.add hint_cross
          simp_rw [hpt]
          rw [integral_add hint_hr_cross (integrableOn_const hvol_fin), integral_add hint_hr hint_cross]
        have hnn : 0 ≤ ∫ _ in Metric.ball x' r, ‖gradVec avg_h0_r - gradVec pStar‖ ^ 2 :=
          setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
        linarith only [heq, hcross0, hnn]
      have hnn_g : 0 ≤ ∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      have h2Cs : C_s * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) ≤
          2 * C_s * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC_s_ge1]) hnn_g
      exact le_trans hexact (le_trans hdir_min h2Cs)
    -- Put everything together into the Giaquinta inequality!
    have hcamp_s := hcamp_h0 s hs hsr
    have hpow_sr : (s / r) ^ (N + 1) = (s / r) ^ ((N + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    have hpow_rN : (3 * r) ^ N = 3 ^ N * r ^ ((N : ℕ) : ℝ) := by rw [mul_pow, Real.rpow_natCast]
    have hKerr_le : 128 * (2 * C_g0_r + C_s ^ 2) * r ^ (γ : ℝ) ≤ ε_gia := by
      have h1 := hKerr_rpow r hr hr_le
      dsimp only [K_err] at h1
      have hrp : 0 ≤ r ^ (γ : ℝ) := Real.rpow_nonneg (le_of_lt hr) (γ : ℝ)
      linarith only [h1, hrp]
    have hA_ge : 4 * ext.C_camp_area * C_s ≤ A_it := by dsimp only [A_it]; linarith
    have hnn_g : 0 ≤ ∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    rw [hpow_sr] at hcamp_s; rw [hpow_rN] at hint_diff_gh
    have hterm1 : 2 * (∫ y' in Metric.ball x' s, ‖fderiv ℝ h₀ y' - avg_h0_s‖ ^ 2) ≤
        A_it * (s / r) ^ ((N + 1 : ℕ) : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by
      calc 2 * (∫ y' in Metric.ball x' s, ‖fderiv ℝ h₀ y' - avg_h0_s‖ ^ 2)
          ≤ 2 * (ext.C_camp_area * (s / r) ^ ((N + 1 : ℕ) : ℝ) *
              (∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - avg_h0_r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcamp_s (by norm_num)
        _ ≤ 2 * (ext.C_camp_area * (s / r) ^ ((N + 1 : ℕ) : ℝ) *
              (2 * C_s * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc_h0_r
              (mul_nonneg (by linarith [ext.hC_camp_area]) (Real.rpow_nonneg (div_nonneg (le_of_lt hs) (le_of_lt hr)) _)))
              (by norm_num)
        _ = (4 * ext.C_camp_area * C_s) * (s / r) ^ ((N + 1 : ℕ) : ℝ) *
              (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by ring
        _ ≤ A_it * (s / r) ^ ((N + 1 : ℕ) : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_ge
              (Real.rpow_nonneg (div_nonneg (le_of_lt hs) (le_of_lt hr)) _)) hnn_g
    have hA1 : (1 : ℝ) ≤ A_it := by
      dsimp only [A_it]
      have hca : 0 ≤ ext.C_camp_area := by linarith only [ext.hC_camp_area]
      have hcs : 0 ≤ C_s := by linarith only [hC_s_ge1]
      have hnn : 0 ≤ 4 * ext.C_camp_area * C_s := by positivity
      linarith only [hnn]
    have hterm2 : 2 * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) ≤
        A_it * ε_gia * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) +
        (32 * Λ₁ * 3 ^ N) * r ^ ((N : ℕ) : ℝ) := by
      have h32 : 2 * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - fderiv ℝ h₀ y'‖ ^ 2) ≤
          32 * Λ₁ * 3 ^ N * r ^ ((N : ℕ) : ℝ) +
          128 * (2 * C_g0_r + C_s ^ 2) * r ^ (γ : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by
        linarith only [hint_diff_gh]
      have hmul1 : 128 * (2 * C_g0_r + C_s ^ 2) * r ^ (γ : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) ≤
          ε_gia * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hKerr_le hnn_g
      have hmul2 : ε_gia * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) ≤
          A_it * ε_gia * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (le_of_lt hε_gia_pos) hA1) hnn_g
      linarith only [h32, hmul1, hmul2]
    have hcomb : A_it * (s / r) ^ ((N + 1 : ℕ) : ℝ) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) +
        A_it * ε_gia * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) =
        A_it * ((s / r) ^ ((N + 1 : ℕ) : ℝ) + ε_gia) * (∫ y' in Metric.ball x' r, ‖fderiv ℝ g_s y' - pStar‖ ^ 2) := by ring
    linarith only [hosc_s_le, hterm1, hterm2, hcomb]
  -- Run Giaquinta iteration at every x' ∈ B(0, r_camp / 2) and apply gia83_campanato_holder!
  have hcamp_unif : ∃ M_camp : ℝ, 0 ≤ M_camp ∧
      ∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (r_camp / 2), ∀ s : ℝ, 0 < s → s ≤ r_camp / 4 →
        let avg := (volume (Metric.ball y' s)).toReal⁻¹ • ∫ z' in Metric.ball y' s, fderiv ℝ g_s z'
        (∫ z' in Metric.ball y' s, ‖fderiv ℝ g_s z' - avg‖ ^ 2) ≤
          M_camp * s ^ (((N - 1 : ℕ) : ℝ) + 2 * ((⟨1 / 2, by norm_num⟩ : ℝ≥0) : ℝ)) := by
    let M_ball : ℝ := (volume (Metric.ball (0 : Euc (N - 1)) (r_camp / 4))).toReal
    let M_camp : ℝ := C_gia * ((r_camp / 4) ^ (-(N : ℤ)) * M_ball + 32 * Λ₁ * 3 ^ N)
    refine ⟨M_camp, by dsimp only [M_camp, M_ball]; positivity, ?_⟩
    intro y' hy' s hs hs_le
    have hy'_in : y' ∈ Metric.ball (0 : Euc (N - 1)) r_camp := Metric.ball_subset_ball (by linarith) hy'
    let φ : ℝ → ℝ := fun t =>
      let avg_t := (volume (Metric.ball y' t)).toReal⁻¹ • ∫ z' in Metric.ball y' t, fderiv ℝ g_s z'
      ∫ z' in Metric.ball y' t, ‖fderiv ℝ g_s z' - avg_t‖ ^ 2
    have hφ_nn : ∀ t, 0 < t → t ≤ r_camp / 4 → 0 ≤ φ t := fun t _ _ =>
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    have hφ_mono : ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ r_camp / 4 → φ t₁ ≤ φ t₂ := fun t₁ t₂ ht₁ h12 _ => by
      dsimp only [φ]
      set avg₂ := (volume (Metric.ball y' t₂)).toReal⁻¹ • ∫ z' in Metric.ball y' t₂, fderiv ℝ g_s z'
      have h1 := l2_mean_min_osc (fderiv ℝ g_s) y' t₁ ht₁ (hg_s_cd.continuous_fderiv (by simp)).continuousOn avg₂
      have h2 : (∫ z' in Metric.ball y' t₁, ‖fderiv ℝ g_s z' - avg₂‖ ^ 2) ≤
          ∫ z' in Metric.ball y' t₂, ‖fderiv ℝ g_s z' - avg₂‖ ^ 2 :=
        setIntegral_mono_set
          ((((hg_s_cd.continuous_fderiv (by simp)).continuousOn.sub continuousOn_const).norm.pow 2).integrableOn_compact
            (isCompact_closedBall y' t₂) |>.mono_set Metric.ball_subset_closedBall)
          (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall (Metric.ball_subset_ball h12))
      exact le_trans h1 h2
    have hres := hgia (r_camp / 4) (32 * Λ₁ * 3 ^ N) φ (by positivity) (by positivity) hφ_nn hφ_mono
      (fun ρ R hρ hρR hR => hcamp_step y' ρ R hy'_in hρ hρR (by linarith)) s (r_camp / 4) hs hs_le le_rfl
    have hφ_R : φ (r_camp / 4) ≤ M_ball := by
      dsimp only [φ]
      have h1 := l2_mean_min_osc (fderiv ℝ g_s) y' (r_camp / 4) (by positivity)
        (hg_s_cd.continuous_fderiv (by simp)).continuousOn 0
      have h2 : (∫ z' in Metric.ball y' (r_camp / 4), ‖fderiv ℝ g_s z' - 0‖ ^ 2) ≤
          ∫ _ in Metric.ball y' (r_camp / 4), (1 : ℝ) := by
        refine setIntegral_mono_on
          ((((hg_s_cd.continuous_fderiv (by simp)).continuousOn.sub continuousOn_const).norm.pow 2).integrableOn_compact
            (isCompact_closedBall y' (r_camp / 4)) |>.mono_set Metric.ball_subset_closedBall)
          (integrableOn_const (ne_of_lt measure_ball_lt_top)) measurableSet_ball fun z' hz' => ?_
        have hz_ρ₀ : z' ∈ Metric.ball (0 : Euc (N - 1)) ρ₀ := by
          rw [Metric.mem_ball, dist_zero_right]
          have hrc8 : r_camp ≤ ρ₀ / 8 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          have htri := dist_triangle z' y' 0
          rw [dist_zero_right, dist_zero_right] at htri
          have hy_norm : ‖y'‖ < r_camp / 2 := by simpa [dist_zero_right] using Metric.mem_ball.mp hy'
          have hz_dist : dist z' y' < r_camp / 4 := Metric.mem_ball.mp hz'
          linarith only [htri, hy_norm, hz_dist, hrc8, hρ₀_pos]
        rw [sub_zero]
        have h1 := hg_s_slope z' hz_ρ₀
        have hnn := norm_nonneg (fderiv ℝ g_s z')
        nlinarith only [h1, hnn]
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.addHaar_ball_center] at h2
      exact le_trans h1 h2
    have hexp_eq : ((N - 1 : ℕ) : ℝ) + 2 * ((⟨1 / 2, by norm_num⟩ : ℝ≥0) : ℝ) = ((N : ℕ) : ℝ) := by
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (show (N - 1) + 1 = N by omega)
      change ((N - 1 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) = (N : ℝ)
      linarith only [hN1]
    rw [hexp_eq]
    have hdiv_pow : (s / (r_camp / 4)) ^ ((N : ℕ) : ℝ) = (r_camp / 4) ^ (-(N : ℤ)) * s ^ ((N : ℕ) : ℝ) := by
      rw [Real.div_rpow (le_of_lt hs) (by positivity), Real.rpow_natCast, Real.rpow_natCast, zpow_neg, zpow_natCast]
      ring
    calc φ s ≤ C_gia * ((s / (r_camp / 4)) ^ ((N : ℕ) : ℝ) * φ (r_camp / 4) +
            (32 * Λ₁ * 3 ^ N) * s ^ ((N : ℕ) : ℝ)) := hres
      _ ≤ C_gia * ((s / (r_camp / 4)) ^ ((N : ℕ) : ℝ) * M_ball + (32 * Λ₁ * 3 ^ N) * s ^ ((N : ℕ) : ℝ)) := by
          have hpow_nn : 0 ≤ (s / (r_camp / 4)) ^ ((N : ℕ) : ℝ) :=
            Real.rpow_nonneg (div_nonneg (le_of_lt hs) (by linarith only [hr_camp_pos])) _
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hφ_R hpow_nn) le_rfl) (le_of_lt hC_gia_pos)
      _ = M_camp * s ^ ((N : ℕ) : ℝ) := by dsimp only [M_camp]; rw [hdiv_pow]; ring
  obtain ⟨M_camp, hM_camp_nn, hcamp_all⟩ := hcamp_unif
  obtain ⟨C_H, hCH⟩ := ext.gia83_campanato_holder (fderiv ℝ g_s) r_camp M_camp ⟨1 / 2, by norm_num⟩
    hr_camp_pos hM_camp_nn (by show (0 : ℝ) < 1 / 2; norm_num) (by show (1 / 2 : ℝ) < 1; norm_num)
    (hg_s_cd.continuous_fderiv (by simp)).continuousOn hcamp_all
  -- Conclude IsC1AlphaGraph at x_star with radius r_camp / 4!
  have hrc4_le_ρ₀ : r_camp / 4 ≤ ρ₀ := by
    have : r_camp ≤ ρ₀ / 8 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  refine ⟨r_camp / 4, by positivity,
    (Metric.ball_subset_ball hrc4_le_ρ₀).trans (Metric.ball_subset_closedBall.trans hBρ₀_sub_c),
    Q₀, g_s, C_H, hg_s_cd, hCH, hg_s_zero, ?_⟩
  ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxK', hxB'⟩
    have h1 : x ∈ M.K ∩ Metric.ball x_star ρ₀ := ⟨hxK', Metric.ball_subset_ball hrc4_le_ρ₀ hxB'⟩
    rw [hK_loc] at h1; exact ⟨hxB', h1.2⟩
  · rintro ⟨hxB', heq⟩
    have h1 : x ∈ { y | y ∈ Metric.ball x_star ρ₀ ∧ lastCoord hN (Q₀ (y - x_star)) = g_s (projHoriz hN (Q₀ (y - x_star))) } :=
      ⟨Metric.ball_subset_ball hrc4_le_ρ₀ hxB', heq⟩
    rw [← hK_loc] at h1; exact ⟨h1.1, hxB'⟩


end Griffith325
