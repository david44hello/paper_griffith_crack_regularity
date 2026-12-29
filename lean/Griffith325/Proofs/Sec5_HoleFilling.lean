module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Kernels.Lemma51_Nitsche
public import Griffith325.Kernels.Lemma52_AffineNorm
public import Griffith325.Kernels.Prop53_SVDBound
public import Griffith325.Proofs.Sec2_RadialFlat
public import Griffith325.Proofs.Sec3_Equiv
public import Griffith325.Proofs.Sec4_LocalSep
public import Griffith325.Proofs.Sec6_EtaScale
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace Classical Matrix

noncomputable section

namespace Griffith325

/-! ### Section A: Geometric & Measure Helpers -/

private lemma s5_unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  split_ifs with h
  · exact zero_lt_one
  · exact ENNReal.toReal_pos
      (ne_of_gt (Metric.measure_ball_pos volume (0 : Euc d) zero_lt_one))
      (ne_of_lt measure_ball_lt_top)

private lemma s5_eN_norm {N : ℕ} (hN : 2 ≤ N) :
    ‖(EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) : Euc N)‖ = 1 := by
  simp

private lemma s5_inner_eN {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    inner ℝ x (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) = lastCoord hN x := by
  simp [lastCoord, EuclideanSpace.inner_single_right]

private lemma s5_mkPair_proj {N : ℕ} (hN : 2 ≤ N) (y : Euc (N - 1)) (z : ℝ) :
    projHoriz hN (mkPairEuc hN y z) = y := by
  ext i
  change (if h : i.val < N - 1 then y ⟨i.val, h⟩ else z) = y i
  simp [i.isLt]

private lemma s5_mkPair_last {N : ℕ} (hN : 2 ≤ N) (y : Euc (N - 1)) (z : ℝ) :
    lastCoord hN (mkPairEuc hN y z) = z := by
  change (if h : N - 1 < N - 1 then y ⟨N - 1, h⟩ else z) = z
  simp

private lemma s5_mkPair_eta {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    mkPairEuc hN (projHoriz hN x) (lastCoord hN x) = x := by
  ext i
  change (if h : i.val < N - 1 then projHoriz hN x ⟨i.val, h⟩ else lastCoord hN x) = x i
  split_ifs with h
  · rfl
  · have hi : (⟨N - 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    exact congrArg (fun j : Fin N => x j) hi

private lemma s5_norm_sq_split {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    ‖x‖ ^ 2 = ‖projHoriz hN x‖ ^ 2 + (lastCoord hN x) ^ 2 := by
  cases N with
  | zero => omega
  | succ n =>
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl

private lemma s5_hausdorffEuc_affine_sim {N : ℕ} (hN : 2 ≤ N)
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) {r : ℝ} (hr : 0 < r) (S : Set (Euc N)) :
    let T : Euc N → Euc N := fun y => x₀ + r • R.symm y
    hausdorffEuc (N - 1) (T '' S) = ENNReal.ofReal (r ^ (N - 1)) * hausdorffEuc (N - 1) S := by
  intro T
  have hd_ne : N - 1 ≠ 0 := by omega
  have hd_nn : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold hausdorffEuc
  simp only [hd_ne, ↓reduceIte, smul_apply, smul_eq_mul]
  have hT_eq : T '' S = (fun z : Euc N => x₀ + z) '' ((fun w : Euc N => r • w) '' (R.symm '' S)) := by
    ext z; simp only [T, mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨r • R.symm y, ⟨R.symm y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [hT_eq]
  have h1 : μH[((N - 1 : ℕ) : ℝ)] ((fun z : Euc N => x₀ + z) ''
      ((fun w : Euc N => r • w) '' (R.symm '' S))) =
      μH[((N - 1 : ℕ) : ℝ)] ((fun w : Euc N => r • w) '' (R.symm '' S)) :=
    (isometry_add_left x₀).hausdorffMeasure_image (Or.inl hd_nn) _
  have h2 : μH[((N - 1 : ℕ) : ℝ)] ((fun w : Euc N => r • w) '' (R.symm '' S)) =
      ENNReal.ofReal (r ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] (R.symm '' S) := by
    have hlip_f : LipschitzWith ⟨r, le_of_lt hr⟩ (fun w : Euc N => r • w) :=
      LipschitzWith.of_dist_le_mul fun u v => by
        simp [dist_eq_norm, ← smul_sub, norm_smul, abs_of_pos hr]
        rfl
    have hlip_inv : LipschitzWith ⟨r⁻¹, inv_nonneg.mpr (le_of_lt hr)⟩ (fun w : Euc N => r⁻¹ • w) :=
      LipschitzWith.of_dist_le_mul fun u v => by
        simp [dist_eq_norm, ← smul_sub, norm_smul, abs_of_pos hr]
        rfl
    have hle1 := hlip_f.hausdorffMeasure_image_le (d := ((N - 1 : ℕ) : ℝ)) hd_nn (R.symm '' S)
    have hle2 := hlip_inv.hausdorffMeasure_image_le (d := ((N - 1 : ℕ) : ℝ)) hd_nn ((fun w : Euc N => r • w) '' (R.symm '' S))
    have hback : (fun w : Euc N => r⁻¹ • w) '' ((fun w : Euc N => r • w) '' (R.symm '' S)) = R.symm '' S := by
      ext z; simp only [mem_image]; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
      · intro hz; exact ⟨r • z, ⟨z, hz, rfl⟩, by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]⟩
    rw [hback] at hle2
    have hpow_f : (ENNReal.ofNNReal ⟨r, le_of_lt hr⟩) ^ ((N - 1 : ℕ) : ℝ) = ENNReal.ofReal (r ^ (N - 1)) := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (le_of_lt hr)]
      congr 1; exact (ENNReal.ofReal_eq_coe_nnreal (le_of_lt hr)).symm
    have hpow_inv : (ENNReal.ofNNReal ⟨r⁻¹, inv_nonneg.mpr (le_of_lt hr)⟩) ^ ((N - 1 : ℕ) : ℝ) =
        ENNReal.ofReal ((r ^ (N - 1))⁻¹) := by
      rw [ENNReal.rpow_natCast, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt hr))]
      congr 1; exact (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (le_of_lt hr))).symm
    rw [hpow_f] at hle1; rw [hpow_inv] at hle2
    refine le_antisymm hle1 ?_
    have hmul := mul_le_mul_of_nonneg_left hle2 (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (N - 1)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _),
        mul_inv_cancel₀ (ne_of_gt (pow_pos hr _)), ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have h3 : μH[((N - 1 : ℕ) : ℝ)] (R.symm '' S) = μH[((N - 1 : ℕ) : ℝ)] S :=
    R.symm.isometry.hausdorffMeasure_image (Or.inl hd_nn) S
  rw [h1, h2, h3]
  ring

/-- Upper bound on `μH[d]` of a coordinate box `∏ i, Icc (a i) (b i)` in `Euc d` (`d ≥ 1`). -/
private lemma s5_hausdorffMeasure_box_le {d : ℕ} (_hd : 0 < d) (a b : Fin d → ℝ)
    (hab : ∀ i, a i ≤ b i) :
    μH[(d : ℝ)] { y : Euc d | ∀ i : Fin d, a i ≤ y i ∧ y i ≤ b i } ≤
      ENNReal.ofReal ((Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i)) := by
  let S : Set (Euc d) := { y : Euc d | ∀ i : Fin d, a i ≤ y i ∧ y i ≤ b i }
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n => by dsimp only [step]; positivity
  let m : ℕ → Fin d → ℕ := fun n i => Nat.floor ((b i - a i) / step n) + 1
  have hm_pos : ∀ n i, 0 < m n i := fun n i => Nat.succ_pos _
  let box : ∀ n : ℕ, (∀ i : Fin d, Fin (m n i)) → Set (Euc d) := fun n idx =>
    { y : Euc d | ∀ i : Fin d,
      a i + ((idx i : ℕ) : ℝ) * step n ≤ y i ∧ y i ≤ a i + (((idx i : ℕ) : ℝ) + 1) * step n }
  let r_n : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt (d : ℝ) * step n)
  have hr_tend : Tendsto r_n atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Real.sqrt (d : ℝ) * step n) atTop (𝓝 (Real.sqrt (d : ℝ) * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _
    rw [mul_zero] at h0
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  have hdiam : ∀ n (idx : ∀ i : Fin d, Fin (m n i)), ediam (box n idx) ≤ r_n n := by
    intro n idx
    refine ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : dist x y ^ 2 ≤ (Real.sqrt (d : ℝ) * step n) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
          ≤ ∑ _i : Fin d, (step n) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have h1 := (hx i).1; have h2 := (hx i).2
            have h3 := (hy i).1; have h4 := (hy i).2
            have habs : |x i - y i| ≤ step n := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith [sq_abs (x i - y i), abs_nonneg (x i - y i), hstep_pos n]
        _ = (d : ℝ) * (step n) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ Real.sqrt (d : ℝ) * step n := mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (hstep_pos n))
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hcov : ∀ n : ℕ, S ⊆ ⋃ idx : (∀ i : Fin d, Fin (m n i)), box n idx := by
    intro n y hy
    have hidx : ∀ i : Fin d, ∃ k : Fin (m n i),
        a i + ((k : ℕ) : ℝ) * step n ≤ y i ∧ y i ≤ a i + (((k : ℕ) : ℝ) + 1) * step n := by
      intro i
      have h1 : 0 ≤ (y i - a i) / step n := div_nonneg (sub_nonneg.mpr (hy i).1) (le_of_lt (hstep_pos n))
      have h2 : (y i - a i) / step n ≤ (b i - a i) / step n :=
        div_le_div_of_nonneg_right (sub_le_sub_right (hy i).2 _) (le_of_lt (hstep_pos n))
      let k := Nat.floor ((y i - a i) / step n)
      have hk_lt : k < m n i := Nat.lt_succ_of_le (Nat.floor_mono h2)
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · have hle : (k : ℝ) ≤ (y i - a i) / step n := Nat.floor_le h1
        have := (le_div_iff₀ (hstep_pos n)).mp hle
        linarith
      · have hlt : (y i - a i) / step n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have := (div_lt_iff₀ (hstep_pos n)).mp hlt
        linarith
    choose idx hidx_spec using hidx
    exact Set.mem_iUnion.mpr ⟨idx, hidx_spec⟩
  have hH := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun n => ∀ i : Fin d, Fin (m n i))
    (d : ℝ) S r_n hr_tend box (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  have hsum_le : ∀ n : ℕ,
      (∑' idx : (∀ i : Fin d, Fin (m n i)), (ediam (box n idx)) ^ (d : ℝ)) ≤
        ENNReal.ofReal ((Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i + step n)) := by
    intro n
    calc (∑' idx : (∀ i : Fin d, Fin (m n i)), (ediam (box n idx)) ^ (d : ℝ))
        ≤ ∑' _idx : (∀ i : Fin d, Fin (m n i)), (r_n n) ^ (d : ℝ) :=
          tsum_le_tsum fun idx => ENNReal.rpow_le_rpow (hdiam n idx) (Nat.cast_nonneg d)
      _ = (Fintype.card (∀ i : Fin d, Fin (m n i)) : ℝ≥0∞) * (r_n n) ^ d := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.rpow_natCast]
      _ = ENNReal.ofReal (((∏ i : Fin d, (m n i : ℝ)) * (step n) ^ d) * (Real.sqrt (d : ℝ)) ^ d) := by
          rw [Fintype.card_pi]
          simp only [Fintype.card_fin]
          rw [← ENNReal.ofReal_natCast, Nat.cast_prod]
          rw [show (∏ i : Fin d, (m n i : ℝ)) * (step n) ^ d * (Real.sqrt (d : ℝ)) ^ d =
              (∏ i : Fin d, (m n i : ℝ)) * (Real.sqrt (d : ℝ) * step n) ^ d by rw [mul_pow]; ring]
          rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _),
              ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (hstep_pos n)))]
      _ ≤ ENNReal.ofReal ((Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i + step n)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm _ ((Real.sqrt (d : ℝ)) ^ d)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) d)
          have hpow : (step n) ^ d = ∏ _i : Fin d, step n := by simp
          rw [hpow, ← Finset.prod_mul_distrib]
          have hprod_mono : ∀ s : Finset (Fin d),
              (∏ i ∈ s, (m n i : ℝ) * step n) ≤ ∏ i ∈ s, (b i - a i + step n) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert i s his ih =>
              rw [Finset.prod_insert his, Finset.prod_insert his]
              refine mul_le_mul ?_ ih (Finset.prod_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hstep_pos n)))
                (by linarith [hab i, hstep_pos n])
              dsimp only [m]
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              have hfl : (Nat.floor ((b i - a i) / step n) : ℝ) * step n ≤ b i - a i := by
                have h1 : (Nat.floor ((b i - a i) / step n) : ℝ) ≤ (b i - a i) / step n :=
                  Nat.floor_le (div_nonneg (sub_nonneg.mpr (hab i)) (le_of_lt (hstep_pos n)))
                exact (le_div_iff₀ (hstep_pos n)).mp h1
              linarith
          exact hprod_mono Finset.univ
  have htend_rhs : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i + step n))) atTop
      (𝓝 (ENNReal.ofReal ((Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hcont : Continuous (fun t : ℝ => (Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i + t)) := by
      fun_prop
    have h0 := (hcont.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Function.comp_def, add_zero, step] using h0
  calc μH[(d : ℝ)] S
      ≤ liminf (fun n => ∑' idx : (∀ i : Fin d, Fin (m n i)), (ediam (box n idx)) ^ (d : ℝ)) atTop := hH
    _ ≤ liminf (fun n => ENNReal.ofReal ((Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i + step n))) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum_le)
    _ = ENNReal.ofReal ((Real.sqrt (d : ℝ)) ^ d * ∏ i : Fin d, (b i - a i)) := htend_rhs.liminf_eq

private def s5_cBox (N : ℕ) : ℝ :=
  (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) * (Real.sqrt ((N - 1 : ℕ) : ℝ)) ^ (N - 1)

private lemma s5_cBox_pos {N : ℕ} (hN : 2 ≤ N) : 0 < s5_cBox N := by
  unfold s5_cBox
  have h1 : 0 < unitBallVol (N - 1) := s5_unitBallVol_pos (N - 1)
  have h2 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  positivity

private lemma s5_hausdorffEuc_box_le {N : ℕ} (hN : 2 ≤ N) (a b : Fin (N - 1) → ℝ)
    (hab : ∀ i, a i ≤ b i) :
    hausdorffEuc (N - 1) { y : Euc (N - 1) | ∀ i : Fin (N - 1), a i ≤ y i ∧ y i ≤ b i } ≤
      ENNReal.ofReal (s5_cBox N * ∏ i : Fin (N - 1), (b i - a i)) := by
  have hd_ne : N - 1 ≠ 0 := by omega
  unfold hausdorffEuc s5_cBox
  simp only [hd_ne, ↓reduceIte, smul_apply, smul_eq_mul]
  have h := s5_hausdorffMeasure_box_le (by omega : 0 < N - 1) a b hab
  have hnn1 : 0 ≤ unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1) :=
    div_nonneg (le_of_lt (s5_unitBallVol_pos (N - 1))) (by positivity)
  calc ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
        μH[((N - 1 : ℕ) : ℝ)] { y : Euc (N - 1) | ∀ i : Fin (N - 1), a i ≤ y i ∧ y i ≤ b i }
      ≤ ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
        ENNReal.ofReal ((Real.sqrt ((N - 1 : ℕ) : ℝ)) ^ (N - 1) * ∏ i : Fin (N - 1), (b i - a i)) :=
        mul_le_mul_of_nonneg_left h bot_le
    _ = ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1) *
          (Real.sqrt ((N - 1 : ℕ) : ℝ)) ^ (N - 1) * ∏ i : Fin (N - 1), (b i - a i)) := by
        rw [← ENNReal.ofReal_mul hnn1, mul_assoc]

private lemma s5_hausdorffEuc_lip_image_le {N : ℕ} (hN : 2 ≤ N)
    {L : ℝ≥0} {f : Euc (N - 1) → Euc N} (hf : LipschitzWith L f) (S : Set (Euc (N - 1))) :
    hausdorffEuc (N - 1) (f '' S) ≤ ENNReal.ofReal ((L : ℝ) ^ (N - 1)) * hausdorffEuc (N - 1) S := by
  have hd_ne : N - 1 ≠ 0 := by omega
  unfold hausdorffEuc
  simp only [hd_ne, ↓reduceIte, smul_apply, smul_eq_mul]
  have hlip := hf.hausdorffMeasure_image_le (d := ((N - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) S
  have hpow : (L : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) = ENNReal.ofReal ((L : ℝ) ^ (N - 1)) := by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (NNReal.coe_nonneg L), ENNReal.ofReal_coe_nnreal]
  rw [hpow] at hlip
  calc ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] (f '' S)
      ≤ ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
        (ENNReal.ofReal ((L : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] S) :=
        mul_le_mul_of_nonneg_left hlip bot_le
    _ = ENNReal.ofReal ((L : ℝ) ^ (N - 1)) *
        (ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] S) := by
        ring

/-- For any nonzero rigid motion `a(x) = A x + b` (`Aᵀ = -A`, `a ≠ 0`), its zero set has
`H^{N-1}`-measure `0` (empty if `A = 0`, codimension `≥ 2` affine subspace if `A ≠ 0`). -/
private lemma s5_hausdorffEuc_skew_zero_set_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (a : AffineMapN N) (hskew : a.IsRigid) (hne : a.A ≠ 0 ∨ a.b ≠ 0) :
    hausdorffEuc (N - 1) { y : Euc N | a.eval y = 0 } = 0 := by
  by_cases hA0 : a.A = 0
  · have hb_ne : a.b ≠ 0 := hne.resolve_left (not_not.mpr hA0)
    have hempty : { y : Euc N | a.eval y = 0 } = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; apply hb_ne
      have h0 : matMulEuc a.A y = 0 := by ext i; simp [matMulEuc_apply, hA0]
      simpa [AffineMapN.eval, h0] using h
    rw [hempty, measure_empty]
  · -- Pick i ≠ j with a.A i j ≠ 0 (since diagonal entries of skew-symmetric matrix vanish)
    have hdiag : ∀ k : Fin N, a.A k k = 0 := fun k => by
      have h := congr_fun (congr_fun hskew k) k
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
    have hsym : ∀ p q : Fin N, a.A q p = -a.A p q := fun p q => by
      have h := congr_fun (congr_fun hskew p) q
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
    have hex : ∃ i j : Fin N, i ≠ j ∧ a.A i j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hA0; ext p q
      by_cases hpq : p = q
      · rw [hpq, hdiag q]; rfl
      · exact hall p q hpq
    obtain ⟨i, j, hij, hAij⟩ := hex
    -- Parametrize Z by coordinates k ∉ {i, j}: inject into Euc (N - 1) with one coordinate pinned to 0!
    -- Specifically, pick a bijection e : Fin (N - 1) ≃ { k : Fin N // k ≠ i } (since card = N - 1)
    have hcard : Fintype.card { k : Fin N // k ≠ i } = N - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card { k : Fin N // k = i } = 1 := by simp
      rw [h1]
    let e : Fin (N - 1) ≃ { k : Fin N // k ≠ i } :=
      (Fintype.equivFinOfCardEq hcard).symm
    let j0 : Fin (N - 1) := e.symm ⟨j, hij.symm⟩
    -- Define affine map F : Euc (N - 1) → Euc N where coordinate j0 is ignored (determined by row i)
    -- and coordinate i is determined by row j!
    let valJ : Euc (N - 1) → ℝ := fun u =>
      (a.A i j)⁻¹ * (-(a.b i) - ∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * u p)
    let valI : Euc (N - 1) → ℝ := fun u =>
      (-a.A i j)⁻¹ * (-(a.b j) - ∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * u p)
    let F : Euc (N - 1) → Euc N := fun u =>
      (EuclideanSpace.equiv (Fin N) ℝ).symm fun k =>
        if hk : k = i then valI u
        else if e.symm ⟨k, hk⟩ = j0 then valJ u
        else u (e.symm ⟨k, hk⟩)
    -- F is affine hence Lipschitz!
    have hF_lip : ∃ L : ℝ≥0, LipschitzWith L F := by
      let F_lin : Euc (N - 1) →ₗ[ℝ] Euc N :=
        { toFun := fun u => (EuclideanSpace.equiv (Fin N) ℝ).symm fun k =>
            if hk : k = i then
              (-a.A i j)⁻¹ * (-(∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * u p))
            else if e.symm ⟨k, hk⟩ = j0 then
              (a.A i j)⁻¹ * (-(∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * u p))
            else u (e.symm ⟨k, hk⟩)
          map_add' := fun u v => by
            ext k
            change (if hk : k = i then (-a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * (u + v) p)
              else if e.symm ⟨k, hk⟩ = j0 then (a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * (u + v) p)
              else (u + v) (e.symm ⟨k, hk⟩)) =
              (if hk : k = i then (-a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * u p)
              else if e.symm ⟨k, hk⟩ = j0 then (a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * u p)
              else u (e.symm ⟨k, hk⟩)) +
              (if hk : k = i then (-a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * v p)
              else if e.symm ⟨k, hk⟩ = j0 then (a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * v p)
              else v (e.symm ⟨k, hk⟩))
            split_ifs
            · rw [← mul_add, ← neg_add, ← Finset.sum_add_distrib]
              congr 2; refine Finset.sum_congr rfl fun p _ => by split_ifs; simp; simp [PiLp.add_apply]; ring
            · rw [← mul_add, ← neg_add, ← Finset.sum_add_distrib]
              congr 2; refine Finset.sum_congr rfl fun p _ => by split_ifs; simp; simp [PiLp.add_apply]; ring
            · rfl
          map_smul' := fun c u => by
            ext k
            change (if hk : k = i then (-a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * (c • u) p)
              else if e.symm ⟨k, hk⟩ = j0 then (a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * (c • u) p)
              else (c • u) (e.symm ⟨k, hk⟩)) =
              c * (if hk : k = i then (-a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * u p)
              else if e.symm ⟨k, hk⟩ = j0 then (a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * u p)
              else u (e.symm ⟨k, hk⟩))
            split_ifs
            · have : (∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * (c • u) p) =
                  c * ∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * u p := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs; simp; simp [PiLp.smul_apply]; ring
              rw [this]; ring
            · have : (∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * (c • u) p) =
                  c * ∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * u p := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs; simp; simp [PiLp.smul_apply]; ring
              rw [this]; ring
            · rfl }
      let F_clm := F_lin.toContinuousLinearMap
      refine ⟨‖F_clm‖₊, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
      have hdiff : F u - F v = F_clm (u - v) := by
        ext k
        change (if hk : k = i then valI u else if e.symm ⟨k, hk⟩ = j0 then valJ u else u (e.symm ⟨k, hk⟩)) -
          (if hk : k = i then valI v else if e.symm ⟨k, hk⟩ = j0 then valJ v else v (e.symm ⟨k, hk⟩)) =
          (if hk : k = i then (-a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * (u - v) p)
          else if e.symm ⟨k, hk⟩ = j0 then (a.A i j)⁻¹ * -(∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * (u - v) p)
          else (u - v) (e.symm ⟨k, hk⟩))
        split_ifs
        · dsimp only [valI]
          have : (∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * (u - v) p) =
              (∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * u p) -
              (∑ p : Fin (N - 1), if p = j0 then 0 else a.A j (e p).1 * v p) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by split_ifs; simp; simp [PiLp.sub_apply]; ring
          rw [this]; ring
        · dsimp only [valJ]
          have : (∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * (u - v) p) =
              (∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * u p) -
              (∑ p : Fin (N - 1), if p = j0 then 0 else a.A i (e p).1 * v p) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by split_ifs; simp; simp [PiLp.sub_apply]; ring
          rw [this]; ring
        · rfl
      rw [dist_eq_norm, hdiff, dist_eq_norm]
      exact F_clm.le_opNorm (u - v)
    obtain ⟨L, hL⟩ := hF_lip
    -- Every y ∈ Z is F u for some u with u j0 = 0!
    have hZ_sub : { y : Euc N | a.eval y = 0 } ⊆
        ⋃ n : ℕ, F '' { u : Euc (N - 1) | ∀ p : Fin (N - 1),
          (if p = j0 then (0 : ℝ) else -(n : ℝ)) ≤ u p ∧ u p ≤ (if p = j0 then (0 : ℝ) else (n : ℝ)) } := by
      intro y hy
      have hy0 : ∀ row : Fin N, (∑ k : Fin N, a.A row k * y k) + a.b row = 0 := fun row => by
        have hy' : a.eval y = 0 := hy
        have h := congr_arg (fun v : Euc N => v row) hy'
        simpa [AffineMapN.eval, matMulEuc_apply] using h
      let u : Euc (N - 1) := (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun p =>
        if p = j0 then 0 else y (e p).1
      obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
      refine Set.mem_iUnion.mpr ⟨n, u, ?_, ?_⟩
      · intro p
        change (if p = j0 then (0 : ℝ) else -(n : ℝ)) ≤ (if p = j0 then 0 else y (e p).1) ∧
          (if p = j0 then 0 else y (e p).1) ≤ (if p = j0 then (0 : ℝ) else (n : ℝ))
        split_ifs
        · exact ⟨le_rfl, le_rfl⟩
        · have habs : |y (e p).1| ≤ ‖y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (e p).1
          exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      · -- Show F u = y
        have hsum_row : ∀ row : Fin N,
            (∑ k : Fin N, a.A row k * y k) =
              a.A row i * y i + a.A row j * y j +
              ∑ p : Fin (N - 1), if p = j0 then 0 else a.A row (e p).1 * u p := by
          intro row
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hj_mem, ← add_assoc]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_bij (fun k hk => e.symm ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1⟩)
            ?_ ?_ ?_ ?_
          · intro k hk
            refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
            have h1 := congrArg e heq
            simp only [j0, Equiv.apply_symm_apply] at h1
            exact (Finset.mem_erase.mp hk).1 (congrArg Subtype.val h1)
          · intro k₁ hk₁ k₂ hk₂ heq
            exact congrArg Subtype.val (e.symm.injective heq)
          · intro p hp
            have hpne : p ≠ j0 := (Finset.mem_erase.mp hp).1
            have hep_j : (e p).1 ≠ j := fun h => hpne (by
              have h1 : e p = ⟨j, hij.symm⟩ := Subtype.ext h
              dsimp only [j0]; rw [← h1, e.symm_apply_apply])
            refine ⟨(e p).1, Finset.mem_erase.mpr ⟨hep_j, Finset.mem_erase.mpr ⟨(e p).2, Finset.mem_univ _⟩⟩, ?_⟩
            exact e.symm_apply_apply p
          · intro k hk
            have hk_ne_j : k ≠ j := (Finset.mem_erase.mp hk).1
            have hk_ne_i : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hne_j0 : e.symm ⟨k, hk_ne_i⟩ ≠ j0 := fun h => hk_ne_j (by
              have h1 := congrArg e h; simp only [j0, Equiv.apply_symm_apply] at h1
              exact congrArg Subtype.val h1)
            simp only [hne_j0, ↓reduceIte, Equiv.apply_symm_apply, u]
            change a.A row k * y k = a.A row k * (if e.symm ⟨k, hk_ne_i⟩ = j0 then 0 else y (e (e.symm ⟨k, hk_ne_i⟩)).1)
            simp [hne_j0]
        have hvalJ : valJ u = y j := by
          have hi0 := hy0 i
          rw [hsum_row i, hdiag i, zero_mul, zero_add] at hi0
          dsimp only [valJ]
          field_simp [hAij]
          linarith
        have hvalI : valI u = y i := by
          have hj0' := hy0 j
          rw [hsum_row j, hdiag j, zero_mul, add_zero, hsym i j] at hj0'
          dsimp only [valI]
          have hneg : -a.A i j ≠ 0 := neg_ne_zero.mpr hAij
          field_simp [hneg]
          linarith
        ext k
        change (if hk : k = i then valI u else if e.symm ⟨k, hk⟩ = j0 then valJ u else u (e.symm ⟨k, hk⟩)) = y k
        split_ifs with hk1 hk2
        · rw [hk1, hvalI]
        · have hkj : k = j := by
            have h1 := congrArg e hk2; simp only [j0, Equiv.apply_symm_apply] at h1
            exact congrArg Subtype.val h1
          rw [hkj, hvalJ]
        · change (if e.symm ⟨k, hk1⟩ = j0 then 0 else y (e (e.symm ⟨k, hk1⟩)).1) = y k
          simp [hk2]
    -- Each piece in the countable union has H^{N-1}-measure 0!
    refine measure_mono_null hZ_sub (measure_iUnion_null fun n => ?_)
    have hbox := s5_hausdorffEuc_box_le hN
      (fun p => if p = j0 then (0 : ℝ) else -(n : ℝ))
      (fun p => if p = j0 then (0 : ℝ) else (n : ℝ))
      (fun p => by split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) n])
    have hprod0 : (∏ p : Fin (N - 1),
        ((if p = j0 then (0 : ℝ) else (n : ℝ)) - (if p = j0 then (0 : ℝ) else -(n : ℝ)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j0) (by simp)
    rw [hprod0, mul_zero, ENNReal.ofReal_zero] at hbox
    have hlip_le := s5_hausdorffEuc_lip_image_le hN hL
      { u : Euc (N - 1) | ∀ p : Fin (N - 1),
        (if p = j0 then (0 : ℝ) else -(n : ℝ)) ≤ u p ∧ u p ≤ (if p = j0 then (0 : ℝ) else (n : ℝ)) }
    exact le_antisymm (le_trans hlip_le (by rw [le_antisymm hbox zero_le, mul_zero])) zero_le

/-- `H^{N-1}` bound for an equatorial belt on a cylinder wall `S^{N-2}(0, r) × [-δ, δ]`. -/
private def s5_cWall (N : ℕ) : ℝ :=
  2 * ((N - 1 : ℕ) : ℝ) * (2 * (N : ℝ)) ^ (N - 1) * s5_cBox N * (2 : ℝ) ^ (N - 1)

private lemma s5_cWall_pos {N : ℕ} (hN : 2 ≤ N) : 0 < s5_cWall N := by
  unfold s5_cWall
  have h1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have h2 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h3 : 0 < s5_cBox N := s5_cBox_pos hN
  positivity

private lemma s5_hausdorffEuc_cyl_wall_le {N : ℕ} (hN : 2 ≤ N) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) :
    hausdorffEuc (N - 1) { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ } ≤
      ENNReal.ofReal (s5_cWall N * δ * r ^ (N - 2)) := by
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  let clamp : ℝ → ℝ := fun t => max (-r) (min r t)
  have hclamp_lip : ∀ t₁ t₂ : ℝ, |clamp t₁ - clamp t₂| ≤ |t₁ - t₂| := fun t₁ t₂ => by
    dsimp only [clamp]
    have hmin : |min r t₁ - min r t₂| ≤ |t₁ - t₂| := by
      have hneg : ∀ x y : ℝ, min x y = -max (-x) (-y) := fun x y => by
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
        · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
      have h1 : min r t₁ - min r t₂ = -(max (-t₁) (-r) - max (-t₂) (-r)) := by
        rw [hneg r t₁, hneg r t₂, max_comm (-r) (-t₁), max_comm (-r) (-t₂)]; ring
      rw [h1, abs_neg]
      have h2 := abs_max_sub_max_le_abs (-t₁) (-t₂) (-r)
      simpa only [neg_sub_neg, abs_sub_comm] using h2
    rw [max_comm (-r) (min r t₁), max_comm (-r) (min r t₂)]
    exact le_trans (abs_max_sub_max_le_abs (min r t₁) (min r t₂) (-r)) hmin
  have hclamp_eq : ∀ t : ℝ, -r ≤ t → t ≤ r → clamp t = t := fun t h1 h2 => by
    dsimp only [clamp]; rw [min_eq_right h2, max_eq_right h1]
  have hclamp_abs : ∀ t : ℝ, |clamp t| ≤ r := fun t => by
    dsimp only [clamp]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let patchLip : Fin (N - 1) → ℝ → Euc (N - 1) → Euc N := fun i0 sgn u =>
    mkPairEuc hN
      ((EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j =>
        if j = i0 then
          sgn * Real.sqrt (max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)))
            (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2))
        else u j)
      (u i0)
  let box : Fin (N - 1) → Set (Euc (N - 1)) := fun i0 =>
    { u : Euc (N - 1) | ∀ j : Fin (N - 1),
      (if j = i0 then -δ else -r) ≤ u j ∧ u j ≤ (if j = i0 then δ else r) }
  have hcov : { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ } ⊆
      ⋃ i0 : Fin (N - 1), (patchLip i0 1 '' box i0 ∪ patchLip i0 (-1) '' box i0) := by
    intro x ⟨hnorm, hlast⟩
    have hsum : ∑ j : Fin (N - 1), (projHoriz hN x j) ^ 2 = r ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (projHoriz hN x)
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [← h, hnorm]
    have hex_i0 : ∃ i0 : Fin (N - 1), r ^ 2 / ((N - 1 : ℕ) : ℝ) ≤ (projHoriz hN x i0) ^ 2 := by
      by_contra hno; push Not at hno
      have hlt : ∑ j : Fin (N - 1), (projHoriz hN x j) ^ 2 < ∑ _j : Fin (N - 1), (r ^ 2 / ((N - 1 : ℕ) : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ => hno j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      rw [mul_div_cancel₀ _ (ne_of_gt hNm1_pos)] at hlt
      linarith
    obtain ⟨i0, hi0⟩ := hex_i0
    let u : Euc (N - 1) := (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j =>
      if j = i0 then lastCoord hN x else projHoriz hN x j
    have hu_box : u ∈ box i0 := by
      intro j
      change (if j = i0 then -δ else -r) ≤ (if j = i0 then lastCoord hN x else projHoriz hN x j) ∧
        (if j = i0 then lastCoord hN x else projHoriz hN x j) ≤ (if j = i0 then δ else r)
      split_ifs
      · exact abs_le.mp hlast
      · have habs : |projHoriz hN x j| ≤ r := by
          rw [← hnorm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (projHoriz hN x) j
        exact abs_le.mp habs
    have hrem : r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2 = (projHoriz hN x i0) ^ 2 := by
      have h1 : ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2 =
          ∑ k ∈ Finset.univ.erase i0, (projHoriz hN x k) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkne : k ≠ i0 := (Finset.mem_erase.mp hk).1
        have hk_b := hu_box k; simp only [hkne, ↓reduceIte] at hk_b
        rw [hclamp_eq (u k) hk_b.1 hk_b.2]
        change (if k = i0 then lastCoord hN x else projHoriz hN x k) ^ 2 = _
        simp [hkne]
      rw [h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
      linarith
    have hmax_eq : max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)))
        (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2) = (projHoriz hN x i0) ^ 2 := by
      rw [hrem, max_eq_right]
      have : r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)) ≤ r ^ 2 / ((N - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hNm1_pos]; nlinarith [sq_nonneg r]
      linarith
    refine Set.mem_iUnion.mpr ⟨i0, ?_⟩
    by_cases hpos : 0 ≤ projHoriz hN x i0
    · left; refine ⟨u, hu_box, ?_⟩
      rw [← s5_mkPair_eta hN x]; dsimp only [patchLip]; congr 1
      · ext j
        change (if j = i0 then 1 * Real.sqrt (max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)))
          (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2)) else u j) = projHoriz hN x j
        split_ifs with hj
        · rw [hj, hmax_eq, one_mul, Real.sqrt_sq hpos]
        · change (if j = i0 then lastCoord hN x else projHoriz hN x j) = projHoriz hN x j; simp [hj]
      · change (if i0 = i0 then lastCoord hN x else projHoriz hN x i0) = lastCoord hN x; simp
    · right; push Not at hpos; refine ⟨u, hu_box, ?_⟩
      rw [← s5_mkPair_eta hN x]; dsimp only [patchLip]; congr 1
      · ext j
        change (if j = i0 then (-1) * Real.sqrt (max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)))
          (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2)) else u j) = projHoriz hN x j
        split_ifs with hj
        · rw [hj, hmax_eq, Real.sqrt_sq_eq_abs, abs_of_neg hpos]; ring
        · change (if j = i0 then lastCoord hN x else projHoriz hN x j) = projHoriz hN x j; simp [hj]
      · change (if i0 = i0 then lastCoord hN x else projHoriz hN x i0) = lastCoord hN x; simp
  have hlip : ∀ (i0 : Fin (N - 1)) (sgn : ℝ), |sgn| = 1 →
      LipschitzWith ⟨2 * (N : ℝ), by positivity⟩ (patchLip i0 sgn) := by
    intro i0 sgn hsgn
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change dist (patchLip i0 sgn u) (patchLip i0 sgn v) ≤ 2 * (N : ℝ) * dist u v
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖patchLip i0 sgn u - patchLip i0 sgn v‖ ^ 2 ≤ (2 * (N : ℝ)) ^ 2 * ‖u - v‖ ^ 2 := by
      rw [s5_norm_sq_split hN]
      have hlast_diff : lastCoord hN (patchLip i0 sgn u - patchLip i0 sgn v) = u i0 - v i0 := by
        change lastCoord hN (patchLip i0 sgn u) - lastCoord hN (patchLip i0 sgn v) = u i0 - v i0
        simp [patchLip, s5_mkPair_last]
      have hhoriz_sq : ‖projHoriz hN (patchLip i0 sgn u - patchLip i0 sgn v)‖ ^ 2 =
          (Real.sqrt (max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ))) (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2)) -
           Real.sqrt (max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ))) (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (v k)) ^ 2))) ^ 2 +
          ∑ j ∈ Finset.univ.erase i0, (u j - v j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        congr 1
        · change |projHoriz hN (patchLip i0 sgn u) i0 - projHoriz hN (patchLip i0 sgn v) i0| ^ 2 = _
          have hpu : projHoriz hN (patchLip i0 sgn u) i0 = sgn * Real.sqrt (max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)))
              (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2)) := by
            dsimp only [patchLip]; rw [s5_mkPair_proj]; simp
          have hpv : projHoriz hN (patchLip i0 sgn v) i0 = sgn * Real.sqrt (max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)))
              (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (v k)) ^ 2)) := by
            dsimp only [patchLip]; rw [s5_mkPair_proj]; simp
          rw [hpu, hpv, sq_abs, ← mul_sub, mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ i0 := (Finset.mem_erase.mp hj).1
          change |projHoriz hN (patchLip i0 sgn u) j - projHoriz hN (patchLip i0 sgn v) j| ^ 2 = _
          have hpu : projHoriz hN (patchLip i0 sgn u) j = u j := by
            dsimp only [patchLip]; rw [s5_mkPair_proj]; simp [hjne]
          have hpv : projHoriz hN (patchLip i0 sgn v) j = v j := by
            dsimp only [patchLip]; rw [s5_mkPair_proj]; simp [hjne]
          rw [hpu, hpv, sq_abs]
      rw [hhoriz_sq, hlast_diff]
      set A := max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ))) (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2)
      set B := max (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ))) (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (v k)) ^ 2)
      have hA_ge : r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)) ≤ A := le_max_left _ _
      have hB_ge : r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)) ≤ B := le_max_left _ _
      have hbase_pos : 0 < r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)) := by positivity
      have hdiff_AB : |A - B| ≤ 2 * r * ∑ k ∈ Finset.univ.erase i0, |u k - v k| := by
        have h1 : |A - B| ≤ |(r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2) -
            (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (v k)) ^ 2)| := by
          dsimp only [A, B]
          rw [max_comm (r ^ 2 / _), max_comm (r ^ 2 / _)]
          exact abs_max_sub_max_le_abs _ _ _
        have h2 : (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (u k)) ^ 2) -
            (r ^ 2 - ∑ k ∈ Finset.univ.erase i0, (clamp (v k)) ^ 2) =
            ∑ k ∈ Finset.univ.erase i0, ((clamp (v k)) ^ 2 - (clamp (u k)) ^ 2) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [h2] at h1
        calc |A - B|
            ≤ ∑ k ∈ Finset.univ.erase i0, |(clamp (v k)) ^ 2 - (clamp (u k)) ^ 2| :=
              le_trans h1 (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ k ∈ Finset.univ.erase i0, (2 * r * |u k - v k|) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [sq_sub_sq, abs_mul]
              have hadd : |clamp (v k) + clamp (u k)| ≤ 2 * r :=
                le_trans (abs_add_le _ _) (by linarith [hclamp_abs (v k), hclamp_abs (u k)])
              have hsub : |clamp (v k) - clamp (u k)| ≤ |u k - v k| := by
                rw [abs_sub_comm (u k)]; exact hclamp_lip (v k) (u k)
              exact mul_le_mul hadd hsub (abs_nonneg _) (by positivity)
          _ = 2 * r * ∑ k ∈ Finset.univ.erase i0, |u k - v k| := (Finset.mul_sum _ _ _).symm
      have hsqrt_sq : (Real.sqrt A - Real.sqrt B) ^ 2 ≤
          2 * ((N - 1 : ℕ) : ℝ) * (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 := by
        have hident : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by
          nlinarith [Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hbase_pos hA_ge)),
            Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hbase_pos hB_ge))]
        have hden_ge : 2 * Real.sqrt (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ))) ≤ Real.sqrt A + Real.sqrt B := by
          linarith [Real.sqrt_le_sqrt hA_ge, Real.sqrt_le_sqrt hB_ge]
        have hden_sq : 4 * (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ))) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
          have hpow := pow_le_pow_left₀ (by positivity) hden_ge 2
          rw [mul_pow, Real.sq_sqrt (le_of_lt hbase_pos)] at hpow
          linarith
        have hsq_id : (Real.sqrt A - Real.sqrt B) ^ 2 * (Real.sqrt A + Real.sqrt B) ^ 2 = (A - B) ^ 2 := by
          rw [← mul_pow, hident]
        have hAB_sq : (A - B) ^ 2 ≤ (2 * r * ∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 := by
          rw [← sq_abs (A - B)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff_AB 2
        have hstep : (Real.sqrt A - Real.sqrt B) ^ 2 * (2 * r ^ 2 / ((N - 1 : ℕ) : ℝ)) ≤
            4 * r ^ 2 * (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 := by
          have heq1 : 4 * (r ^ 2 / (2 * ((N - 1 : ℕ) : ℝ))) = 2 * r ^ 2 / ((N - 1 : ℕ) : ℝ) := by ring
          have h0 : (Real.sqrt A - Real.sqrt B) ^ 2 * (2 * r ^ 2 / ((N - 1 : ℕ) : ℝ)) ≤
              (Real.sqrt A - Real.sqrt B) ^ 2 * (Real.sqrt A + Real.sqrt B) ^ 2 := by
            rw [← heq1]; exact mul_le_mul_of_nonneg_left hden_sq (sq_nonneg _)
          linarith [hsq_id, hAB_sq, show (2 * r * ∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 =
            4 * r ^ 2 * (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 by ring]
        have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt (div_pos hNm1_pos (by positivity : 0 < 2 * r ^ 2)))
        have hlhs : (Real.sqrt A - Real.sqrt B) ^ 2 * (2 * r ^ 2 / ((N - 1 : ℕ) : ℝ)) *
            (((N - 1 : ℕ) : ℝ) / (2 * r ^ 2)) = (Real.sqrt A - Real.sqrt B) ^ 2 := by
          field_simp [ne_of_gt hr, ne_of_gt hNm1_pos]
        have hrhs : 4 * r ^ 2 * (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 *
            (((N - 1 : ℕ) : ℝ) / (2 * r ^ 2)) =
            2 * ((N - 1 : ℕ) : ℝ) * (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 := by
          field_simp [ne_of_gt hr]; ring
        linarith
      have hcs : (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 ≤
          ((N - 1 : ℕ) : ℝ) * ‖u - v‖ ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0)
          (fun _ => (1 : ℝ)) (fun k => |u k - v k|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (by simp)
        have hsum_le : ∑ k ∈ Finset.univ.erase i0, |u k - v k| ^ 2 ≤ ‖u - v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => sq_nonneg _)).trans_eq (Finset.sum_congr rfl fun k _ => by
              simp [PiLp.sub_apply, Real.norm_eq_abs])
        calc (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2
            ≤ ((Finset.univ.erase i0).card : ℝ) * ∑ k ∈ Finset.univ.erase i0, |u k - v k| ^ 2 := h1
          _ ≤ ((N - 1 : ℕ) : ℝ) * ‖u - v‖ ^ 2 :=
              mul_le_mul hcard hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hNm1_pos)
      have hrest : (∑ j ∈ Finset.univ.erase i0, (u j - v j) ^ 2) + (u i0 - v i0) ^ 2 = ‖u - v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), add_comm]
        congr 1
        · change (u i0 - v i0) ^ 2 = ‖(u - v) i0‖ ^ 2
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        · refine Finset.sum_congr rfl fun j _ => by
            change (u j - v j) ^ 2 = ‖(u - v) j‖ ^ 2
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hcoeff : 2 * ((N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ 2 := by
        have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hNm1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [hNm1_eq]; nlinarith
      have h1_le : (Real.sqrt A - Real.sqrt B) ^ 2 ≤
          2 * ((N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖u - v‖ ^ 2 := by
        calc (Real.sqrt A - Real.sqrt B) ^ 2
            ≤ 2 * ((N - 1 : ℕ) : ℝ) * (∑ k ∈ Finset.univ.erase i0, |u k - v k|) ^ 2 := hsqrt_sq
          _ ≤ 2 * ((N - 1 : ℕ) : ℝ) * (((N - 1 : ℕ) : ℝ) * ‖u - v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = 2 * ((N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖u - v‖ ^ 2 := by ring
      nlinarith [h1_le, hrest, hcoeff, sq_nonneg ‖u - v‖]
    have hnn : 0 ≤ 2 * (N : ℝ) * ‖u - v‖ := by positivity
    have hsq2 : (2 * (N : ℝ) * ‖u - v‖) ^ 2 = (2 * (N : ℝ)) ^ 2 * ‖u - v‖ ^ 2 := mul_pow _ _ 2
    nlinarith [norm_nonneg (patchLip i0 sgn u - patchLip i0 sgn v)]
  have hbox_le : ∀ i0 : Fin (N - 1), hausdorffEuc (N - 1) (box i0) ≤
      ENNReal.ofReal (s5_cBox N * ((2 : ℝ) ^ (N - 1) * δ * r ^ (N - 2))) := by
    intro i0
    have hb := s5_hausdorffEuc_box_le hN
      (fun j => if j = i0 then -δ else -r) (fun j => if j = i0 then δ else r)
      (fun j => by split_ifs <;> linarith)
    have hprod : (∏ j : Fin (N - 1), ((if j = i0 then δ else r) - (if j = i0 then -δ else -r))) =
        (2 : ℝ) ^ (N - 1) * δ * r ^ (N - 2) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte, sub_neg_eq_add]
      have hrest : (∏ j ∈ Finset.univ.erase i0, ((if j = i0 then δ else r) - (if j = i0 then -δ else -r))) =
          (2 * r) ^ (N - 2) := by
        have h1 : ∀ j ∈ Finset.univ.erase i0, ((if j = i0 then δ else r) - (if j = i0 then -δ else -r)) = 2 * r := by
          intro j hj; have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1; simp [hne]; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
        have : N - 1 - 1 = N - 2 := by omega
        rw [this]
      rw [hrest, mul_pow]
      have hpow : (2 : ℝ) ^ (N - 1) = 2 * (2 : ℝ) ^ (N - 2) := by
        conv_lhs => rw [show N - 1 = (N - 2) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]; ring
    rwa [hprod] at hb
  calc hausdorffEuc (N - 1) { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ }
      ≤ ∑ i0 : Fin (N - 1), (hausdorffEuc (N - 1) (patchLip i0 1 '' box i0) +
          hausdorffEuc (N - 1) (patchLip i0 (-1) '' box i0)) := by
        refine le_trans (measure_mono hcov) (le_trans (measure_iUnion_fintype_le _ _) ?_)
        exact Finset.sum_le_sum fun i0 _ => measure_union_le _ _
    _ ≤ ∑ i0 : Fin (N - 1),
          (ENNReal.ofReal ((2 * (N : ℝ)) ^ (N - 1)) * ENNReal.ofReal (s5_cBox N * ((2 : ℝ) ^ (N - 1) * δ * r ^ (N - 2))) +
           ENNReal.ofReal ((2 * (N : ℝ)) ^ (N - 1)) * ENNReal.ofReal (s5_cBox N * ((2 : ℝ) ^ (N - 1) * δ * r ^ (N - 2)))) := by
        refine Finset.sum_le_sum fun i0 _ => add_le_add ?_ ?_
        · exact le_trans (s5_hausdorffEuc_lip_image_le hN (hlip i0 1 (by norm_num)) (box i0))
            (mul_le_mul_of_nonneg_left (hbox_le i0) bot_le)
        · exact le_trans (s5_hausdorffEuc_lip_image_le hN (hlip i0 (-1) (by norm_num)) (box i0))
            (mul_le_mul_of_nonneg_left (hbox_le i0) bot_le)
    _ = ENNReal.ofReal (s5_cWall N * δ * r ^ (N - 2)) := by
        have hnn1 : 0 ≤ (2 * (N : ℝ)) ^ (N - 1) := by positivity
        have hnn2 : 0 ≤ s5_cBox N * ((2 : ℝ) ^ (N - 1) * δ * r ^ (N - 2)) :=
          mul_nonneg (le_of_lt (s5_cBox_pos hN)) (by positivity)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_add (mul_nonneg hnn1 hnn2) (mul_nonneg hnn1 hnn2),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (N - 1))]
        congr 1; unfold s5_cWall; ring

/-- `H^{N-1}` bound for an equatorial belt on a sphere `{x ∈ sphere x₀ r | |⟪x - x₀, ν⟫| ≤ δ}`
for `0 ≤ δ ≤ r / 2`. -/
private def s5_cBelt (N : ℕ) : ℝ := (4 : ℝ) ^ (N - 1) * s5_cWall N

private lemma s5_cBelt_pos {N : ℕ} (hN : 2 ≤ N) : 0 < s5_cBelt N := by
  unfold s5_cBelt; have := s5_cWall_pos hN; positivity

private lemma s5_hausdorffEuc_sphere_belt_le {N : ℕ} (hN : 2 ≤ N)
    (x₀ ν : Euc N) (hν : ‖ν‖ = 1) {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ r / 2) :
    hausdorffEuc (N - 1) { x ∈ Metric.sphere x₀ r | |inner ℝ (x - x₀) ν| ≤ δ } ≤
      ENNReal.ofReal (s5_cBelt N * δ * r ^ (N - 2)) := by
  obtain ⟨R, hR⟩ := exists_rot_to_eN hN ν hν
  let T : Euc N → Euc N := fun y => x₀ + (1 : ℝ) • R.symm y
  have hT_eq : { x ∈ Metric.sphere x₀ r | |inner ℝ (x - x₀) ν| ≤ δ } =
      T '' { y ∈ Metric.sphere (0 : Euc N) r | |lastCoord hN y| ≤ δ } := by
    ext x; simp only [T, one_smul, mem_image, mem_ofPred_eq, Metric.mem_sphere, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨hdist, hdot⟩
      refine ⟨R (x - x₀), ⟨?_, ?_⟩, by simp⟩
      · rw [R.norm_map]; exact hdist
      · rw [← s5_inner_eN hN, ← hR, R.inner_map_map]; exact hdot
    · rintro ⟨y, ⟨hy_norm, hy_last⟩, rfl⟩
      refine ⟨by simpa [R.symm.norm_map] using hy_norm, ?_⟩
      rw [add_sub_cancel_left, ← R.inner_map_map, R.apply_symm_apply, hR, s5_inner_eN hN]
      exact hy_last
  rw [hT_eq, s5_hausdorffEuc_affine_sim hN R x₀ zero_lt_one, one_pow, ENNReal.ofReal_one, one_mul]
  -- Map cylinder wall {‖projHoriz y‖ = r ∧ |lastCoord y| ≤ δ} onto sphere belt by a 4-Lipschitz map!
  let clampZ : ℝ → ℝ := fun z => max (-(r / 2)) (min (r / 2) z)
  have hcz_lip : ∀ z₁ z₂ : ℝ, |clampZ z₁ - clampZ z₂| ≤ |z₁ - z₂| := fun z₁ z₂ => by
    dsimp only [clampZ]
    have hmin : |min (r / 2) z₁ - min (r / 2) z₂| ≤ |z₁ - z₂| := by
      have hneg : ∀ x y : ℝ, min x y = -max (-x) (-y) := fun x y => by
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
        · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
      have h1 : min (r / 2) z₁ - min (r / 2) z₂ = -(max (-z₁) (-(r / 2)) - max (-z₂) (-(r / 2))) := by
        rw [hneg (r / 2) z₁, hneg (r / 2) z₂, max_comm (-(r / 2)) (-z₁), max_comm (-(r / 2)) (-z₂)]; ring
      rw [h1, abs_neg]
      have h2 := abs_max_sub_max_le_abs (-z₁) (-z₂) (-(r / 2))
      simpa only [neg_sub_neg, abs_sub_comm] using h2
    rw [max_comm (-(r / 2)) (min (r / 2) z₁), max_comm (-(r / 2)) (min (r / 2) z₂)]
    exact le_trans (abs_max_sub_max_le_abs (min (r / 2) z₁) (min (r / 2) z₂) (-(r / 2))) hmin
  have hcz_abs : ∀ z : ℝ, |clampZ z| ≤ r / 2 := fun z =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcz_eq : ∀ z : ℝ, |z| ≤ r / 2 → clampZ z = z := fun z hz => by
    dsimp only [clampZ]; rw [min_eq_right (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
  let projB : Euc (N - 1) → Euc (N - 1) := fun w => if ‖w‖ ≤ r then w else (r / ‖w‖) • w
  have hprojB_norm : ∀ w : Euc (N - 1), ‖projB w‖ ≤ r := fun w => by
    dsimp only [projB]; split_ifs with h
    · exact h
    · push Not at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (lt_trans hr h)),
        div_mul_cancel₀ r (ne_of_gt (lt_trans hr h))]
  have hprojB_lip : ∀ w₁ w₂ : Euc (N - 1), ‖projB w₁ - projB w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    dsimp only [projB]
    by_cases h1 : ‖w₁‖ ≤ r <;> by_cases h2 : ‖w₂‖ ≤ r <;> simp only [h1, h2, ↓reduceIte]
    · linarith [norm_nonneg (w₁ - w₂)]
    · push Not at h2
      have hw2_pos : 0 < ‖w₂‖ := lt_trans hr h2
      have hdiff : w₁ - (r / ‖w₂‖) • w₂ = (w₁ - w₂) + (1 - r / ‖w₂‖) • w₂ := by
        rw [sub_smul, one_smul]; abel
      have h1_ge : 0 ≤ 1 - r / ‖w₂‖ := sub_nonneg.mpr ((div_le_one hw2_pos).mpr (le_of_lt h2))
      have hterm : ‖(1 - r / ‖w₂‖) • w₂‖ = ‖w₂‖ - r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_ge, sub_mul, one_mul,
          div_mul_cancel₀ r (ne_of_gt hw2_pos)]
      have hle : ‖w₂‖ - r ≤ ‖w₁ - w₂‖ := by
        have := norm_sub_norm_le w₂ w₁; rw [norm_sub_rev] at this; linarith
      calc ‖w₁ - (r / ‖w₂‖) • w₂‖
          ≤ ‖w₁ - w₂‖ + ‖(1 - r / ‖w₂‖) • w₂‖ := by rw [hdiff]; exact norm_add_le _ _
        _ ≤ 2 * ‖w₁ - w₂‖ := by linarith [hterm, hle]
    · push Not at h1
      have hw1_pos : 0 < ‖w₁‖ := lt_trans hr h1
      have hdiff : (r / ‖w₁‖) • w₁ - w₂ = (w₁ - w₂) - (1 - r / ‖w₁‖) • w₁ := by
        rw [sub_smul, one_smul]; abel
      have h1_ge : 0 ≤ 1 - r / ‖w₁‖ := sub_nonneg.mpr ((div_le_one hw1_pos).mpr (le_of_lt h1))
      have hterm : ‖(1 - r / ‖w₁‖) • w₁‖ = ‖w₁‖ - r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_ge, sub_mul, one_mul,
          div_mul_cancel₀ r (ne_of_gt hw1_pos)]
      have hle : ‖w₁‖ - r ≤ ‖w₁ - w₂‖ := by linarith [norm_sub_norm_le w₁ w₂]
      calc ‖(r / ‖w₁‖) • w₁ - w₂‖
          ≤ ‖w₁ - w₂‖ + ‖(1 - r / ‖w₁‖) • w₁‖ := by rw [hdiff]; exact norm_sub_le _ _
        _ ≤ 2 * ‖w₁ - w₂‖ := by linarith [hterm, hle]
    · push Not at h1 h2
      have hw1_pos : 0 < ‖w₁‖ := lt_trans hr h1
      have hw2_pos : 0 < ‖w₂‖ := lt_trans hr h2
      have hdiff : (r / ‖w₁‖) • w₁ - (r / ‖w₂‖) • w₂ =
          (r / ‖w₁‖) • (w₁ - w₂) + (r / ‖w₁‖ - r / ‖w₂‖) • w₂ := by
        rw [smul_sub, sub_smul]; abel
      have hcoef : |r / ‖w₁‖ - r / ‖w₂‖| * ‖w₂‖ = (r / ‖w₁‖) * |‖w₂‖ - ‖w₁‖| := by
        have heq : r / ‖w₁‖ - r / ‖w₂‖ = (r / ‖w₁‖) * (‖w₂‖ - ‖w₁‖) / ‖w₂‖ := by
          field_simp [ne_of_gt hw1_pos, ne_of_gt hw2_pos]
        rw [heq, abs_div, abs_mul, abs_of_pos (div_pos hr hw1_pos), abs_of_pos hw2_pos,
          div_mul_cancel₀ _ (ne_of_gt hw2_pos)]
      have hratio : r / ‖w₁‖ ≤ 1 := (div_le_one hw1_pos).mpr (le_of_lt h1)
      calc ‖(r / ‖w₁‖) • w₁ - (r / ‖w₂‖) • w₂‖
          ≤ ‖(r / ‖w₁‖) • (w₁ - w₂)‖ + ‖(r / ‖w₁‖ - r / ‖w₂‖) • w₂‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ = (r / ‖w₁‖) * ‖w₁ - w₂‖ + (r / ‖w₁‖) * |‖w₂‖ - ‖w₁‖| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (div_pos hr hw1_pos), hcoef]
        _ ≤ 1 * ‖w₁ - w₂‖ + 1 * ‖w₁ - w₂‖ := by
            have habs : |‖w₂‖ - ‖w₁‖| ≤ ‖w₁ - w₂‖ := by
              rw [abs_sub_comm]; exact abs_norm_sub_norm_le w₁ w₂
            exact add_le_add
              (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
              (mul_le_mul hratio habs (abs_nonneg _) zero_le_one)
        _ = 2 * ‖w₁ - w₂‖ := by ring
  let scale : ℝ → ℝ := fun z => Real.sqrt (r ^ 2 - (clampZ z) ^ 2) / r
  have hscale_bound : ∀ z : ℝ, 0 ≤ scale z ∧ scale z ≤ 1 := fun z => by
    dsimp only [scale]
    have hcz2 : (clampZ z) ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs (clampZ z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcz_abs z) 2
    constructor
    · positivity
    · rw [div_le_one hr]
      have : r ^ 2 - (clampZ z) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (clampZ z)]
      exact le_trans (Real.sqrt_le_sqrt this) (by rw [Real.sqrt_sq (le_of_lt hr)])
  have hscale_lip : ∀ z₁ z₂ : ℝ, |scale z₁ - scale z₂| * r ≤ |z₁ - z₂| := fun z₁ z₂ => by
    dsimp only [scale]
    rw [← sub_div, abs_div, abs_of_pos hr, div_mul_cancel₀ _ (ne_of_gt hr)]
    set A := r ^ 2 - (clampZ z₁) ^ 2
    set B := r ^ 2 - (clampZ z₂) ^ 2
    have hA : (r / 2) ^ 2 ≤ A := by
      have h1 : (clampZ z₁) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs (clampZ z₁)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcz_abs z₁) 2
      dsimp only [A]; nlinarith
    have hB : (r / 2) ^ 2 ≤ B := by
      have h1 : (clampZ z₂) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs (clampZ z₂)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcz_abs z₂) 2
      dsimp only [B]; nlinarith
    have hden : r ≤ Real.sqrt A + Real.sqrt B := by
      have h1 : r / 2 ≤ Real.sqrt A := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ r / 2)]; exact Real.sqrt_le_sqrt hA
      have h2 : r / 2 ≤ Real.sqrt B := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ r / 2)]; exact Real.sqrt_le_sqrt hB
      linarith
    have hid : |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) = |A - B| := by
      rw [← abs_of_pos (lt_of_lt_of_le hr hden), ← abs_mul]
      congr 1
      nlinarith [Real.sq_sqrt (le_trans (sq_nonneg _) hA), Real.sq_sqrt (le_trans (sq_nonneg _) hB)]
    have hAB : |A - B| ≤ r * |z₁ - z₂| := by
      have heq : A - B = (clampZ z₂ - clampZ z₁) * (clampZ z₂ + clampZ z₁) := by dsimp only [A, B]; ring
      rw [heq, abs_mul]
      have h1 : |clampZ z₂ - clampZ z₁| ≤ |z₁ - z₂| := by rw [abs_sub_comm z₁]; exact hcz_lip z₂ z₁
      have h2 : |clampZ z₂ + clampZ z₁| ≤ r :=
        le_trans (abs_add_le _ _) (by linarith [hcz_abs z₁, hcz_abs z₂])
      calc |clampZ z₂ - clampZ z₁| * |clampZ z₂ + clampZ z₁|
          ≤ |z₁ - z₂| * r := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
        _ = r * |z₁ - z₂| := mul_comm _ _
    have hmul : |Real.sqrt A - Real.sqrt B| * r ≤ r * |z₁ - z₂| := by
      calc |Real.sqrt A - Real.sqrt B| * r
          ≤ |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) :=
            mul_le_mul_of_nonneg_left hden (abs_nonneg _)
        _ = |A - B| := hid
        _ ≤ r * |z₁ - z₂| := hAB
    nlinarith [hr]
  let Ψ : Euc N → Euc N := fun x =>
    mkPairEuc hN (scale (lastCoord hN x) • projB (projHoriz hN x)) (lastCoord hN x)
  have hΨ_lip : LipschitzWith 4 Ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_ofNat, dist_eq_norm]
    have hhoriz : ‖projHoriz hN (Ψ x - Ψ y)‖ ≤ 3 * ‖x - y‖ := by
      have heq : projHoriz hN (Ψ x - Ψ y) =
          scale (lastCoord hN x) • (projB (projHoriz hN x) - projB (projHoriz hN y)) +
          (scale (lastCoord hN x) - scale (lastCoord hN y)) • projB (projHoriz hN y) := by
        change projHoriz hN (Ψ x) - projHoriz hN (Ψ y) = _
        simp only [Ψ, s5_mkPair_proj, smul_sub, sub_smul]; abel
      rw [heq]
      have h1 : ‖scale (lastCoord hN x) • (projB (projHoriz hN x) - projB (projHoriz hN y))‖ ≤
          2 * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hscale_bound _).1]
        have hproj_le : ‖projHoriz hN x - projHoriz hN y‖ ≤ ‖x - y‖ := by
          have := s5_norm_sq_split hN (x - y)
          have hsub : projHoriz hN (x - y) = projHoriz hN x - projHoriz hN y := by ext i; rfl
          rw [hsub] at this
          nlinarith [norm_nonneg (projHoriz hN x - projHoriz hN y), norm_nonneg (x - y),
            sq_nonneg (lastCoord hN (x - y))]
        calc scale (lastCoord hN x) * ‖projB (projHoriz hN x) - projB (projHoriz hN y)‖
            ≤ 1 * (2 * ‖projHoriz hN x - projHoriz hN y‖) :=
              mul_le_mul (hscale_bound _).2 (hprojB_lip _ _) (norm_nonneg _) zero_le_one
          _ ≤ 2 * ‖x - y‖ := by linarith
      have h2 : ‖(scale (lastCoord hN x) - scale (lastCoord hN y)) • projB (projHoriz hN y)‖ ≤
          ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hz_le : |lastCoord hN x - lastCoord hN y| ≤ ‖x - y‖ := by
          have := s5_norm_sq_split hN (x - y)
          have hsub : lastCoord hN (x - y) = lastCoord hN x - lastCoord hN y := rfl
          rw [hsub] at this
          nlinarith [abs_nonneg (lastCoord hN x - lastCoord hN y), sq_abs (lastCoord hN x - lastCoord hN y),
            norm_nonneg (x - y), sq_nonneg ‖projHoriz hN (x - y)‖]
        calc |scale (lastCoord hN x) - scale (lastCoord hN y)| * ‖projB (projHoriz hN y)‖
            ≤ |scale (lastCoord hN x) - scale (lastCoord hN y)| * r :=
              mul_le_mul_of_nonneg_left (hprojB_norm _) (abs_nonneg _)
          _ ≤ |lastCoord hN x - lastCoord hN y| := hscale_lip _ _
          _ ≤ ‖x - y‖ := hz_le
      exact le_trans (norm_add_le _ _) (by linarith)
    have hlast : |lastCoord hN (Ψ x - Ψ y)| ≤ ‖x - y‖ := by
      have heq : lastCoord hN (Ψ x - Ψ y) = lastCoord hN x - lastCoord hN y := by
        change lastCoord hN (Ψ x) - lastCoord hN (Ψ y) = _; simp [Ψ, s5_mkPair_last]
      rw [heq]
      have := s5_norm_sq_split hN (x - y)
      have hsub : lastCoord hN (x - y) = lastCoord hN x - lastCoord hN y := rfl
      rw [hsub] at this
      nlinarith [abs_nonneg (lastCoord hN x - lastCoord hN y), sq_abs (lastCoord hN x - lastCoord hN y),
        norm_nonneg (x - y), sq_nonneg ‖projHoriz hN (x - y)‖]
    have hsq := s5_norm_sq_split hN (Ψ x - Ψ y)
    have h1 : ‖projHoriz hN (Ψ x - Ψ y)‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hhoriz 2
    have h2 : (lastCoord hN (Ψ x - Ψ y)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlast 2
    nlinarith [norm_nonneg (Ψ x - Ψ y), norm_nonneg (x - y)]
  have hsurj : { y ∈ Metric.sphere (0 : Euc N) r | |lastCoord hN y| ≤ δ } ⊆
      Ψ '' { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ } := by
    intro y ⟨hy_sph, hy_last⟩
    have hy_norm : ‖y‖ = r := by simpa [Metric.mem_sphere] using hy_sph
    have hsq := s5_norm_sq_split hN y
    rw [hy_norm] at hsq
    have hz_half : |lastCoord hN y| ≤ r / 2 := le_trans hy_last hδ1
    have hcz_y : clampZ (lastCoord hN y) = lastCoord hN y := hcz_eq _ hz_half
    have hpy_sq : ‖projHoriz hN y‖ ^ 2 = r ^ 2 - (lastCoord hN y) ^ 2 := by linarith
    have hpy_pos : 0 < ‖projHoriz hN y‖ := by
      have hz2 : (lastCoord hN y) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz_half 2
      have : 0 < ‖projHoriz hN y‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (projHoriz hN y)]
    let w : Euc (N - 1) := (r / ‖projHoriz hN y‖) • projHoriz hN y
    have hw_norm : ‖w‖ = r := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hpy_pos), div_mul_cancel₀ r (ne_of_gt hpy_pos)]
    refine ⟨mkPairEuc hN w (lastCoord hN y), ⟨by rw [s5_mkPair_proj]; exact hw_norm, by rw [s5_mkPair_last]; exact hy_last⟩, ?_⟩
    rw [← s5_mkPair_eta hN y]
    dsimp only [Ψ]
    rw [s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last]
    congr 1
    have hpw : projB w = w := by dsimp only [projB]; rw [ite_eq_left_iff]; intro h; exact absurd (le_of_eq hw_norm) h
    rw [hpw]
    dsimp only [scale, w]
    rw [hcz_y, ← hpy_sq, Real.sqrt_sq (norm_nonneg _), smul_smul]
    have hcancel : (‖projHoriz hN y‖ / r) * (r / ‖projHoriz hN y‖) = 1 := by
      field_simp [ne_of_gt hr, ne_of_gt hpy_pos]
    rw [hcancel, one_smul]
  have hd_ne : N - 1 ≠ 0 := by omega
  have hΨ_img : hausdorffEuc (N - 1) (Ψ '' { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ }) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (N - 1)) *
        hausdorffEuc (N - 1) { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ } := by
    unfold hausdorffEuc
    simp only [hd_ne, ↓reduceIte, smul_apply, smul_eq_mul]
    have hlip := hΨ_lip.hausdorffMeasure_image_le (d := ((N - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
      { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ }
    have hpow : ((4 : ℝ≥0) : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) = ENNReal.ofReal ((4 : ℝ) ^ (N - 1)) := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; simp
    rw [hpow] at hlip
    calc ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] (Ψ '' _)
        ≤ ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
          (ENNReal.ofReal ((4 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] _) :=
          mul_le_mul_of_nonneg_left hlip bot_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ (N - 1)) *
          (ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] _) := by ring
  calc hausdorffEuc (N - 1) { y ∈ Metric.sphere (0 : Euc N) r | |lastCoord hN y| ≤ δ }
      ≤ hausdorffEuc (N - 1) (Ψ '' { x : Euc N | ‖projHoriz hN x‖ = r ∧ |lastCoord hN x| ≤ δ }) :=
        measure_mono hsurj
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (N - 1)) * ENNReal.ofReal (s5_cWall N * δ * r ^ (N - 2)) :=
        le_trans hΨ_img (mul_le_mul_of_nonneg_left (s5_hausdorffEuc_cyl_wall_le hN hr hδ0) bot_le)
    _ = ENNReal.ofReal (s5_cBelt N * δ * r ^ (N - 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; unfold s5_cBelt; ring

/-- Standard open cubic grid cell in `ℝ^{N-1}` of side length `s > 0` indexed by `z : Fin (N - 1) → ℤ`. -/
private def s5_gridCube {N : ℕ} (s : ℝ) (z : Fin (N - 1) → ℤ) : Set (Euc (N - 1)) :=
  { y : Euc (N - 1) | ∀ j : Fin (N - 1), (z j : ℝ) * s < y j ∧ y j < ((z j : ℝ) + 1) * s }

/-- `H^{N-1}` bound on the vertical wall `frontier (s5_gridCube s z) × [-δ, δ]`. -/
private def s5_cCubeWall (N : ℕ) : ℝ := 4 * ((N - 1 : ℕ) : ℝ) * s5_cBox N

private lemma s5_cCubeWall_pos {N : ℕ} (hN : 2 ≤ N) : 0 < s5_cCubeWall N := by
  unfold s5_cCubeWall
  have h1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have h2 := s5_cBox_pos hN
  positivity

private lemma s5_hausdorffEuc_cube_wall_le {N : ℕ} (hN : 2 ≤ N)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (z : Fin (N - 1) → ℤ) :
    hausdorffEuc (N - 1) { x : Euc N | projHoriz hN x ∈ frontier (s5_gridCube (N := N) s z) ∧ |lastCoord hN x| ≤ δ } ≤
      ENNReal.ofReal (s5_cCubeWall N * δ * s ^ (N - 2)) := by
  -- Every point of frontier (gridCube s z) lies in closure (gridCube s z) and has some coordinate
  -- equal to (z i0)*s or ((z i0)+1)*s!
  have hcl_sub : closure (s5_gridCube (N := N) s z) ⊆
      { y : Euc (N - 1) | ∀ j : Fin (N - 1), (z j : ℝ) * s ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * s } := by
    refine closure_minimal (fun y hy j => ⟨le_of_lt (hy j).1, le_of_lt (hy j).2⟩) ?_
    have heq : { y : Euc (N - 1) | ∀ j : Fin (N - 1), (z j : ℝ) * s ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * s } =
        ⋂ j : Fin (N - 1), ({ y : Euc (N - 1) | (z j : ℝ) * s ≤ y j } ∩
          { y : Euc (N - 1) | y j ≤ ((z j : ℝ) + 1) * s }) := by
      ext y; simp
    rw [heq]
    exact isClosed_iInter fun j =>
      (isClosed_le continuous_const (EuclideanSpace.proj j).continuous).inter
      (isClosed_le (EuclideanSpace.proj j).continuous continuous_const)
  have hopen : IsOpen (s5_gridCube (N := N) s z) := by
    have heq : s5_gridCube (N := N) s z =
        ⋂ j : Fin (N - 1), ({ y : Euc (N - 1) | (z j : ℝ) * s < y j } ∩
          { y : Euc (N - 1) | y j < ((z j : ℝ) + 1) * s }) := by
      ext y; simp [s5_gridCube]
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).inter
      (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const)
  -- For each i0 ∈ Fin (N - 1) and face value c ∈ {(z i0)*s, ((z i0)+1)*s}, isometric map from box to face × [-δ, δ]
  let faceMap : Fin (N - 1) → ℝ → Euc (N - 1) → Euc N := fun i0 c u =>
    mkPairEuc hN ((EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j => if j = i0 then c else u j) (u i0)
  have hface_iso : ∀ i0 c, LipschitzWith 1 (faceMap i0 c) := fun i0 c =>
    LipschitzWith.of_dist_le_mul fun u v => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsq : ‖faceMap i0 c u - faceMap i0 c v‖ ^ 2 = ‖u - v‖ ^ 2 := by
        rw [s5_norm_sq_split hN, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hlast : lastCoord hN (faceMap i0 c u - faceMap i0 c v) = u i0 - v i0 := by
          change lastCoord hN (faceMap i0 c u) - lastCoord hN (faceMap i0 c v) = _; simp [faceMap, s5_mkPair_last]
        rw [hlast, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have h0 : ‖projHoriz hN (faceMap i0 c u - faceMap i0 c v) i0‖ ^ 2 = 0 := by
          change |projHoriz hN (faceMap i0 c u) i0 - projHoriz hN (faceMap i0 c v) i0| ^ 2 = 0
          simp [faceMap, s5_mkPair_proj]
        rw [h0, zero_add, add_comm]
        congr 1
        · change (u i0 - v i0) ^ 2 = ‖(u - v) i0‖ ^ 2
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ i0 := (Finset.mem_erase.mp hj).1
          change ‖(projHoriz hN (faceMap i0 c u - faceMap i0 c v)) j‖ ^ 2 = ‖(u - v) j‖ ^ 2
          have hpu : projHoriz hN (faceMap i0 c u) j = u j := by dsimp only [faceMap]; rw [s5_mkPair_proj]; simp [hjne]
          have hpv : projHoriz hN (faceMap i0 c v) j = v j := by dsimp only [faceMap]; rw [s5_mkPair_proj]; simp [hjne]
          have hsub : projHoriz hN (faceMap i0 c u - faceMap i0 c v) j = u j - v j := by
            change projHoriz hN (faceMap i0 c u) j - projHoriz hN (faceMap i0 c v) j = _; rw [hpu, hpv]
          rw [hsub, PiLp.sub_apply]
      nlinarith [norm_nonneg (faceMap i0 c u - faceMap i0 c v), norm_nonneg (u - v)]
  let fbox : Fin (N - 1) → Set (Euc (N - 1)) := fun i0 =>
    { u : Euc (N - 1) | ∀ j : Fin (N - 1),
      (if j = i0 then -δ else (z j : ℝ) * s) ≤ u j ∧ u j ≤ (if j = i0 then δ else ((z j : ℝ) + 1) * s) }
  have hcov : { x : Euc N | projHoriz hN x ∈ frontier (s5_gridCube (N := N) s z) ∧ |lastCoord hN x| ≤ δ } ⊆
      ⋃ i0 : Fin (N - 1), (faceMap i0 ((z i0 : ℝ) * s) '' fbox i0 ∪
        faceMap i0 (((z i0 : ℝ) + 1) * s) '' fbox i0) := by
    intro x ⟨⟨hx_cl, hx_notint⟩, hx_last⟩
    rw [hopen.interior_eq] at hx_notint
    have hx_le := hcl_sub hx_cl
    have hex : ∃ i0 : Fin (N - 1), projHoriz hN x i0 = (z i0 : ℝ) * s ∨
        projHoriz hN x i0 = ((z i0 : ℝ) + 1) * s := by
      by_contra hall; push Not at hall
      apply hx_notint
      intro j
      exact ⟨lt_of_le_of_ne (hx_le j).1 (Ne.symm (hall j).1), lt_of_le_of_ne (hx_le j).2 (hall j).2⟩
    obtain ⟨i0, hi0⟩ := hex
    let u : Euc (N - 1) := (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j =>
      if j = i0 then lastCoord hN x else projHoriz hN x j
    have hu_box : u ∈ fbox i0 := by
      intro j
      change (if j = i0 then -δ else (z j : ℝ) * s) ≤ (if j = i0 then lastCoord hN x else projHoriz hN x j) ∧
        (if j = i0 then lastCoord hN x else projHoriz hN x j) ≤ (if j = i0 then δ else ((z j : ℝ) + 1) * s)
      split_ifs
      · exact abs_le.mp hx_last
      · exact hx_le j
    refine Set.mem_iUnion.mpr ⟨i0, ?_⟩
    rcases hi0 with hlo | hhi
    · left; refine ⟨u, hu_box, ?_⟩
      rw [← s5_mkPair_eta hN x]; dsimp only [faceMap]; congr 1
      · ext j; change (if j = i0 then (z i0 : ℝ) * s else u j) = projHoriz hN x j
        split_ifs with hj
        · rw [hj, hlo]
        · change (if j = i0 then lastCoord hN x else projHoriz hN x j) = projHoriz hN x j; simp [hj]
      · change (if i0 = i0 then lastCoord hN x else projHoriz hN x i0) = lastCoord hN x; simp
    · right; refine ⟨u, hu_box, ?_⟩
      rw [← s5_mkPair_eta hN x]; dsimp only [faceMap]; congr 1
      · ext j; change (if j = i0 then ((z i0 : ℝ) + 1) * s else u j) = projHoriz hN x j
        split_ifs with hj
        · rw [hj, hhi]
        · change (if j = i0 then lastCoord hN x else projHoriz hN x j) = projHoriz hN x j; simp [hj]
      · change (if i0 = i0 then lastCoord hN x else projHoriz hN x i0) = lastCoord hN x; simp
  have hfbox_le : ∀ i0 : Fin (N - 1), hausdorffEuc (N - 1) (fbox i0) ≤
      ENNReal.ofReal (s5_cBox N * (2 * δ * s ^ (N - 2))) := by
    intro i0
    have hb := s5_hausdorffEuc_box_le hN
      (fun j => if j = i0 then -δ else (z j : ℝ) * s)
      (fun j => if j = i0 then δ else ((z j : ℝ) + 1) * s)
      (fun j => by split_ifs <;> linarith)
    have hprod : (∏ j : Fin (N - 1),
        ((if j = i0 then δ else ((z j : ℝ) + 1) * s) - (if j = i0 then -δ else (z j : ℝ) * s))) =
        2 * δ * s ^ (N - 2) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte, sub_neg_eq_add]
      have hrest : (∏ j ∈ Finset.univ.erase i0,
          ((if j = i0 then δ else ((z j : ℝ) + 1) * s) - (if j = i0 then -δ else (z j : ℝ) * s))) =
          s ^ (N - 2) := by
        have h1 : ∀ j ∈ Finset.univ.erase i0,
            ((if j = i0 then δ else ((z j : ℝ) + 1) * s) - (if j = i0 then -δ else (z j : ℝ) * s)) = s := by
          intro j hj; have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1; simp [hne]; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
        have : N - 1 - 1 = N - 2 := by omega
        rw [this]
      rw [hrest]; ring
    rwa [hprod] at hb
  calc hausdorffEuc (N - 1) { x : Euc N | projHoriz hN x ∈ frontier (s5_gridCube (N := N) s z) ∧ |lastCoord hN x| ≤ δ }
      ≤ ∑ i0 : Fin (N - 1),
          (hausdorffEuc (N - 1) (faceMap i0 ((z i0 : ℝ) * s) '' fbox i0) +
           hausdorffEuc (N - 1) (faceMap i0 (((z i0 : ℝ) + 1) * s) '' fbox i0)) := by
        refine le_trans (measure_mono hcov) (le_trans (measure_iUnion_fintype_le _ _) ?_)
        exact Finset.sum_le_sum fun i0 _ => measure_union_le _ _
    _ ≤ ∑ _i0 : Fin (N - 1),
          (ENNReal.ofReal (s5_cBox N * (2 * δ * s ^ (N - 2))) +
           ENNReal.ofReal (s5_cBox N * (2 * δ * s ^ (N - 2)))) := by
        refine Finset.sum_le_sum fun i0 _ => add_le_add ?_ ?_
        · have h1 := s5_hausdorffEuc_lip_image_le hN (hface_iso i0 ((z i0 : ℝ) * s)) (fbox i0)
          simp only [NNReal.coe_one, one_pow, ENNReal.ofReal_one, one_mul] at h1
          exact le_trans h1 (hfbox_le i0)
        · have h1 := s5_hausdorffEuc_lip_image_le hN (hface_iso i0 (((z i0 : ℝ) + 1) * s)) (fbox i0)
          simp only [NNReal.coe_one, one_pow, ENNReal.ofReal_one, one_mul] at h1
          exact le_trans h1 (hfbox_le i0)
    _ = ENNReal.ofReal (s5_cCubeWall N * δ * s ^ (N - 2)) := by
        have hnn : 0 ≤ s5_cBox N * (2 * δ * s ^ (N - 2)) := mul_nonneg (le_of_lt (s5_cBox_pos hN)) (by positivity)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (N - 1))]
        congr 1; unfold s5_cCubeWall; ring

/-- `H^{N-1}` bound on a horizontal slab slice `{x | ‖projHoriz x‖ < r ∧ |⟪projHoriz x, e⟫ + c₀| < δ ∧ lastCoord x = 0}`. -/
private def s5_cSlab (N : ℕ) : ℝ := s5_cBox N * (2 : ℝ) ^ (N - 1)

private lemma s5_cSlab_pos {N : ℕ} (hN : 2 ≤ N) : 0 < s5_cSlab N := by
  unfold s5_cSlab; have := s5_cBox_pos hN; positivity

private lemma s5_hausdorffEuc_slab_disk_le {N : ℕ} (hN : 2 ≤ N)
    (e : Euc (N - 1)) (he : ‖e‖ = 1) (c₀ : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) :
    hausdorffEuc (N - 1) { x : Euc N | ‖projHoriz hN x‖ < r ∧
      |inner ℝ (projHoriz hN x) e + c₀| < δ ∧ lastCoord hN x = 0 } ≤
      ENNReal.ofReal (s5_cSlab N * r ^ (N - 2) * δ) := by
  -- Rotate e to e_{N-2} in Euc (N - 1) (Householder reflection in Euc (N - 1)!)
  let e0 : Euc (N - 1) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hex_R : ∃ R : Euc (N - 1) ≃ₗᵢ[ℝ] Euc (N - 1), R e = e0 := by
    by_cases hEq : e = e0
    · exact ⟨LinearIsometryEquiv.refl ℝ (Euc (N - 1)), by simp [hEq]⟩
    · let d : Euc (N - 1) := e - e0
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      let u : Euc (N - 1) := ‖d‖⁻¹ • d
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ (ne_of_gt hd_pos)]
      let f : Euc (N - 1) →ₗ[ℝ] Euc (N - 1) :=
        { toFun := fun x => x - (2 * inner ℝ x u) • u
          map_add' := fun x y => by rw [inner_add_left, mul_add, add_smul]; abel
          map_smul' := fun c x => by simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]; ring_nf }
      have hf_inv : ∀ x, f (f x) = x := fun x => by
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
        have : (2 * (inner ℝ x u - 2 * inner ℝ x u)) • u = -((2 * inner ℝ x u) • u) := by
          rw [← neg_smul]; congr 1; ring
        rw [this, sub_neg_eq_add, sub_add_cancel]
      have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        have hsq : ‖x - (2 * inner ℝ x u) • u‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, real_inner_smul_right, sq_abs]; ring
        nlinarith [norm_nonneg (x - (2 * inner ℝ x u) • u), norm_nonneg x]
      refine ⟨⟨⟨f, f, hf_inv, hf_inv⟩, hf_norm⟩, ?_⟩
      change e - (2 * inner ℝ e u) • u = e0
      have hdot : 2 * inner ℝ e d = ‖d‖ ^ 2 := by
        dsimp only [d]; rw [inner_sub_right, real_inner_self_eq_norm_sq, he, norm_sub_sq_real, he, he0_norm]; ring
      have hcoeff : (2 * inner ℝ e u) • u = d := by
        dsimp only [u]; rw [real_inner_smul_right, smul_smul]
        have h1 : 2 * (‖d‖⁻¹ * inner ℝ e d) * ‖d‖⁻¹ = 1 := by field_simp [ne_of_gt hd_pos]; linarith
        rw [h1, one_smul]
      rw [hcoeff]; dsimp only [d]; abel
  obtain ⟨R, hR⟩ := hex_R
  let emb : Euc (N - 1) → Euc N := fun w => mkPairEuc hN (R.symm w) 0
  have hemb_lip : LipschitzWith 1 emb := LipschitzWith.of_dist_le_mul fun u v => by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq : ‖emb u - emb v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [s5_norm_sq_split hN]
      have h1 : projHoriz hN (emb u - emb v) = R.symm (u - v) := by
        change projHoriz hN (emb u) - projHoriz hN (emb v) = _; simp [emb, s5_mkPair_proj, map_sub]
      have h2 : lastCoord hN (emb u - emb v) = 0 := by
        change lastCoord hN (emb u) - lastCoord hN (emb v) = 0; simp [emb, s5_mkPair_last]
      rw [h1, h2, R.symm.norm_map]; ring
    nlinarith [norm_nonneg (emb u - emb v), norm_nonneg (u - v)]
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  let sbox : Set (Euc (N - 1)) :=
    { w : Euc (N - 1) | ∀ j : Fin (N - 1),
      (if j = i0 then -c₀ - δ else -r) ≤ w j ∧ w j ≤ (if j = i0 then -c₀ + δ else r) }
  have hcov : { x : Euc N | ‖projHoriz hN x‖ < r ∧ |inner ℝ (projHoriz hN x) e + c₀| < δ ∧ lastCoord hN x = 0 } ⊆
      emb '' sbox := by
    intro x ⟨hnorm, hdot, hlast⟩
    refine ⟨R (projHoriz hN x), ?_, ?_⟩
    · intro j
      split_ifs with hj
      · rw [hj]
        have hinner : R (projHoriz hN x) i0 = inner ℝ (projHoriz hN x) e := by
          have h1 : inner ℝ (R (projHoriz hN x)) e0 = R (projHoriz hN x) i0 := by
            simp [e0, i0, EuclideanSpace.inner_single_right]
          rw [← h1, ← hR, R.inner_map_map]
        rw [hinner]
        have habs := abs_le.mp (le_of_lt hdot)
        exact ⟨by linarith, by linarith⟩
      · have habs : |R (projHoriz hN x) j| ≤ r := by
          have h1 : |R (projHoriz hN x) j| ≤ ‖R (projHoriz hN x)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R (projHoriz hN x)) j
          rw [R.norm_map] at h1; exact le_trans h1 (le_of_lt hnorm)
        exact abs_le.mp habs
    · dsimp only [emb]; rw [R.symm_apply_apply, ← hlast, s5_mkPair_eta hN x]
  have hsbox_le := s5_hausdorffEuc_box_le hN
    (fun j => if j = i0 then -c₀ - δ else -r) (fun j => if j = i0 then -c₀ + δ else r)
    (fun j => by split_ifs <;> linarith)
  have hprod : (∏ j : Fin (N - 1),
      ((if j = i0 then -c₀ + δ else r) - (if j = i0 then -c₀ - δ else -r))) =
      (2 : ℝ) ^ (N - 1) * r ^ (N - 2) * δ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i0,
        ((if j = i0 then -c₀ + δ else r) - (if j = i0 then -c₀ - δ else -r))) = (2 * r) ^ (N - 2) := by
      have h1 : ∀ j ∈ Finset.univ.erase i0,
          ((if j = i0 then -c₀ + δ else r) - (if j = i0 then -c₀ - δ else -r)) = 2 * r := by
        intro j hj; have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1; simp [hne]; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
      have : N - 1 - 1 = N - 2 := by omega
      rw [this]
    rw [hrest, mul_pow]
    have hpow : (2 : ℝ) ^ (N - 1) = 2 * (2 : ℝ) ^ (N - 2) := by
      conv_lhs => rw [show N - 1 = (N - 2) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]; ring
  rw [hprod] at hsbox_le
  have hlip := s5_hausdorffEuc_lip_image_le hN hemb_lip sbox
  simp only [NNReal.coe_one, one_pow, ENNReal.ofReal_one, one_mul] at hlip
  calc hausdorffEuc (N - 1) { x : Euc N | ‖projHoriz hN x‖ < r ∧
        |inner ℝ (projHoriz hN x) e + c₀| < δ ∧ lastCoord hN x = 0 }
      ≤ hausdorffEuc (N - 1) (emb '' sbox) := measure_mono hcov
    _ ≤ ENNReal.ofReal (s5_cBox N * ((2 : ℝ) ^ (N - 1) * r ^ (N - 2) * δ)) := le_trans hlip hsbox_le
    _ = ENNReal.ofReal (s5_cSlab N * r ^ (N - 2) * δ) := by congr 1; unfold s5_cSlab; ring

/-- Measurability of `reducedBoundary Q` for any measurable set `Q ⊆ ℝ^N`. -/
private lemma s5_measurableSet_reducedBoundary {N : ℕ} (hN : 2 ≤ N) {Q : Set (Euc N)}
    (hQ : MeasurableSet Q) : MeasurableSet (reducedBoundary Q) := by
  let H : Euc N → Euc N → Set (Euc N) := fun x ν => { y : Euc N | 0 < inner ℝ (y - x) ν }
  -- Volume of symmDiff of two half-balls is Lipschitz in ν ∈ S^{N-1} uniformly in x and r!
  have hhalf_lip : ∃ C_hb : ℝ, 0 < C_hb ∧ ∀ (x ν₁ ν₂ : Euc N) (r : ℝ),
      0 < r → ‖ν₁‖ = 1 → ‖ν₂‖ = 1 →
      (volume (symmDiff (H x ν₁) (H x ν₂) ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal ≤
        C_hb * ‖ν₁ - ν₂‖ := by
    let C_hb : ℝ := (2 : ℝ) ^ N / unitBallVol N
    refine ⟨C_hb, div_pos (by positivity) (s5_unitBallVol_pos N), fun x ν₁ ν₂ r hr hν₁ hν₂ => ?_⟩
    obtain ⟨R, hR⟩ := exists_rot_to_eN hN ν₁ hν₁
    let T : Euc N → Euc N := fun y => x + R.symm y
    have hT_mp : MeasurePreserving T volume volume :=
      (measurePreserving_add_left volume x).comp R.symm.measurePreserving
    let box : Set (Euc N) :=
      { y : Euc N | ∀ i : Fin N,
        (if i.val = N - 1 then -(r * ‖ν₁ - ν₂‖) else -r) ≤ y i ∧
        y i ≤ (if i.val = N - 1 then r * ‖ν₁ - ν₂‖ else r) }
    have hsub : symmDiff (H x ν₁) (H x ν₂) ∩ Metric.ball x r ⊆ T '' box := by
      intro y ⟨hsd, hyB⟩
      have hy_lt : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
      have hdot_le : |inner ℝ (y - x) ν₁| ≤ r * ‖ν₁ - ν₂‖ := by
        have hcs : |inner ℝ (y - x) (ν₁ - ν₂)| ≤ r * ‖ν₁ - ν₂‖ :=
          le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg _))
        have hlin : inner ℝ (y - x) ν₁ - inner ℝ (y - x) ν₂ = inner ℝ (y - x) (ν₁ - ν₂) :=
          (inner_sub_right _ _ _).symm
        rcases hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : 0 < inner ℝ (y - x) ν₁ := h1
          have h2' : inner ℝ (y - x) ν₂ ≤ 0 := not_lt.mp h2
          rw [abs_of_pos h1']; linarith [le_abs_self (inner ℝ (y - x) (ν₁ - ν₂))]
        · have h1' : 0 < inner ℝ (y - x) ν₂ := h1
          have h2' : inner ℝ (y - x) ν₁ ≤ 0 := not_lt.mp h2
          rw [abs_of_nonpos h2']; linarith [neg_le_abs (inner ℝ (y - x) (ν₁ - ν₂))]
      refine ⟨R (y - x), ?_, by simp [T]⟩
      intro i
      split_ifs with hi
      · have hcoord : R (y - x) i = inner ℝ (y - x) ν₁ := by
          have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext hi
          rw [hi_eq]
          have h1 : inner ℝ (R (y - x)) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) = R (y - x) ⟨N - 1, by omega⟩ := by
            simp [EuclideanSpace.inner_single_right]
          rw [← h1, ← hR, R.inner_map_map]
        rw [hcoord]; exact abs_le.mp hdot_le
      · have habs : |R (y - x) i| ≤ r := by
          have h1 : |R (y - x) i| ≤ ‖R (y - x)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R (y - x)) i
          rw [R.norm_map] at h1; exact le_trans h1 (le_of_lt hy_lt)
        exact abs_le.mp habs
    have hvol_box : volume box = ENNReal.ofReal ((2 : ℝ) ^ N * r ^ N * ‖ν₁ - ν₂‖) := by
      have hmp := PiLp.volume_preserving_ofLp (Fin N)
      let piBox : Set (Fin N → ℝ) := Set.univ.pi fun i =>
        Icc (if i.val = N - 1 then -(r * ‖ν₁ - ν₂‖) else -r)
            (if i.val = N - 1 then r * ‖ν₁ - ν₂‖ else r)
      have hpre : box = (WithLp.ofLp (p := 2)) ⁻¹' piBox := by
        ext y; simp only [box, piBox, mem_ofPred_eq, mem_preimage, Set.mem_univ_pi, mem_Icc]
      rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
        MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Icc]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by
        split_ifs <;> linarith [mul_nonneg (le_of_lt hr) (norm_nonneg (ν₁ - ν₂))]]
      congr 1
      let last : Fin N := ⟨N - 1, by omega⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last)]
      simp only [last, ↓reduceIte, sub_neg_eq_add]
      have hrest : (∏ i ∈ Finset.univ.erase last,
          ((if i.val = N - 1 then r * ‖ν₁ - ν₂‖ else r) - (if i.val = N - 1 then -(r * ‖ν₁ - ν₂‖) else -r))) =
          (2 * r) ^ (N - 1) := by
        have h1 : ∀ i ∈ Finset.univ.erase last,
            ((if i.val = N - 1 then r * ‖ν₁ - ν₂‖ else r) - (if i.val = N - 1 then -(r * ‖ν₁ - ν₂‖) else -r)) = 2 * r := by
          intro i hi
          have hne : i.val ≠ N - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [hne]; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ last),
          Finset.card_univ, Fintype.card_fin]
      rw [hrest, mul_pow]
      have h2N : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
      have hrN : r ^ N = r * r ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h2N, hrN]; ring
    have hvol_T : volume (T '' box) = volume box := by
      have hbox_meas : MeasurableSet box := by
        have heq : box = ⋂ i : Fin N, ({ y : Euc N | (if i.val = N - 1 then -(r * ‖ν₁ - ν₂‖) else -r) ≤ y i } ∩
            { y : Euc N | y i ≤ (if i.val = N - 1 then r * ‖ν₁ - ν₂‖ else r) }) := by ext y; simp [box]
        rw [heq]
        exact MeasurableSet.iInter fun i =>
          (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).measurableSet.inter
          (isClosed_le (EuclideanSpace.proj i).continuous continuous_const).measurableSet
      let Tinv : Euc N → Euc N := fun z => R (z - x)
      have hTinv_mp : MeasurePreserving Tinv volume volume :=
        R.measurePreserving.comp (measurePreserving_sub_right volume x)
      have himg_pre : T '' box = Tinv ⁻¹' box := by
        ext z; simp only [T, Tinv, mem_image, mem_preimage]; constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro hz; exact ⟨R (z - x), hz, by simp⟩
      rw [himg_pre, hTinv_mp.measure_preimage hbox_meas.nullMeasurableSet]
    have hball_vol : (volume (Metric.ball x r)).toReal = r ^ N * unitBallVol N := by
      rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hN0 : N ≠ 0 := by omega
      unfold unitBallVol; simp [hN0]
    have hball_pos : 0 < (volume (Metric.ball x r)).toReal := by
      rw [hball_vol]; exact mul_pos (pow_pos hr N) (s5_unitBallVol_pos N)
    have hle : (volume (symmDiff (H x ν₁) (H x ν₂) ∩ Metric.ball x r)).toReal ≤
        (2 : ℝ) ^ N * r ^ N * ‖ν₁ - ν₂‖ := by
      have hm := measure_mono (μ := volume) hsub
      rw [hvol_T, hvol_box] at hm
      exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm)
        (by rw [ENNReal.toReal_ofReal (by positivity)])
    rw [div_le_iff₀ hball_pos, hball_vol]
    dsimp only [C_hb]
    have hω_ne : unitBallVol N ≠ 0 := ne_of_gt (s5_unitBallVol_pos N)
    calc (volume (symmDiff (H x ν₁) (H x ν₂) ∩ Metric.ball x r)).toReal
        ≤ (2 : ℝ) ^ N * r ^ N * ‖ν₁ - ν₂‖ := hle
      _ = (2 : ℝ) ^ N / unitBallVol N * ‖ν₁ - ν₂‖ * (r ^ N * unitBallVol N) := by
          field_simp [hω_ne]
  obtain ⟨C_hb, hC_hb_pos, hhalf_le⟩ := hhalf_lip
  -- Pick a countable dense subset D of S^{N-1}
  have : TopologicalSpace.SeparableSpace (Metric.sphere (0 : Euc N) 1) := inferInstance
  obtain ⟨D_sub, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Metric.sphere (0 : Euc N) 1)
  let D : Set (Euc N) := Subtype.val '' D_sub
  have hD_c : D.Countable := hD_count.image _
  have hD_sph : ∀ ν ∈ D, ν ∈ Metric.sphere (0 : Euc N) 1 := by rintro _ ⟨⟨ν, hν⟩, _, rfl⟩; exact hν
  have hD_approx : ∀ ν ∈ Metric.sphere (0 : Euc N) 1, ∀ ε > 0, ∃ ν' ∈ D, ‖ν' - ν‖ < ε := by
    intro ν hν ε hε
    have hopen : IsOpen { u : Metric.sphere (0 : Euc N) 1 | dist u ⟨ν, hν⟩ < ε } :=
      isOpen_lt (continuous_id.dist continuous_const) continuous_const
    have hne : ({ u : Metric.sphere (0 : Euc N) 1 | dist u ⟨ν, hν⟩ < ε }).Nonempty :=
      ⟨⟨ν, hν⟩, by simpa using hε⟩
    obtain ⟨u, hu_lt, hu_D⟩ := hD_dense.inter_open_nonempty _ hopen hne
    exact ⟨u.1, ⟨u, hu_D, rfl⟩, by simpa [Subtype.dist_eq, dist_eq_norm] using hu_lt⟩
  let rseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < rseq n := fun n => by dsimp only [rseq]; positivity
  let dens : Euc N → ℝ → Euc N → ℝ := fun ν r x =>
    (volume (symmDiff Q (H x ν) ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal
  -- Measurability of x ↦ dens ν r x for fixed ν, r > 0
  have hmeas_dens : ∀ (ν : Euc N) (r : ℝ), 0 < r → Measurable (dens ν r) := by
    intro ν r hr
    have hvol_const : ∀ x : Euc N, (volume (Metric.ball x r)).toReal = (volume (Metric.ball (0 : Euc N) r)).toReal :=
      fun x => by rw [Measure.addHaar_ball_of_pos volume x hr, Measure.addHaar_ball_of_pos volume 0 hr]
    unfold dens; simp_rw [hvol_const]
    refine Measurable.div_const (ENNReal.measurable_toReal.comp ?_) _
    let S_prod : Set (Euc N × Euc N) :=
      { p : Euc N × Euc N | ((p.2 ∈ Q ∧ ¬ (0 < inner ℝ (p.2 - p.1) ν)) ∨
        (0 < inner ℝ (p.2 - p.1) ν ∧ p.2 ∉ Q)) ∧ dist p.2 p.1 < r }
    have hH_open : IsOpen { p : Euc N × Euc N | 0 < inner ℝ (p.2 - p.1) ν } :=
      isOpen_lt continuous_const ((continuous_snd.sub continuous_fst).inner continuous_const)
    have hprod_meas : MeasurableSet S_prod :=
      (((hQ.preimage measurable_snd).inter hH_open.measurableSet.compl).union
        (hH_open.measurableSet.inter (hQ.preimage measurable_snd).compl)).inter
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    have hfn : (fun x : Euc N => volume (symmDiff Q (H x ν) ∩ Metric.ball x r)) =
        fun x : Euc N => ∫⁻ y : Euc N, S_prod.indicator 1 (x, y) := by
      ext x
      have hsec : (fun y : Euc N => S_prod.indicator (1 : Euc N × Euc N → ℝ≥0∞) (x, y)) =
          (symmDiff Q (H x ν) ∩ Metric.ball x r).indicator 1 := by
        ext y
        have hiff : (x, y) ∈ S_prod ↔ y ∈ symmDiff Q (H x ν) ∩ Metric.ball x r := by
          simp [S_prod, H, symmDiff, Metric.mem_ball]
        by_cases h : y ∈ symmDiff Q (H x ν) ∩ Metric.ball x r
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mpr h)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mp h)]
      have hmeas_sec : MeasurableSet (symmDiff Q (H x ν) ∩ Metric.ball x r) := by
        have hHx : MeasurableSet (H x ν) :=
          (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
        exact (hQ.symmDiff hHx).inter measurableSet_ball
      rw [hsec, lintegral_indicator_one hmeas_sec]
    rw [hfn]
    exact (measurable_const.indicator hprod_meas).lintegral_prod_right'
  -- Triangle inequality for dens
  have htri_dens : ∀ (x ν₁ ν₂ : Euc N) (r : ℝ), 0 < r → ‖ν₁‖ = 1 → ‖ν₂‖ = 1 →
      dens ν₁ r x ≤ dens ν₂ r x + C_hb * ‖ν₁ - ν₂‖ := by
    intro x ν₁ ν₂ r hr hν₁ hν₂
    have hsub : symmDiff Q (H x ν₁) ∩ Metric.ball x r ⊆
        (symmDiff Q (H x ν₂) ∩ Metric.ball x r) ∪ (symmDiff (H x ν₁) (H x ν₂) ∩ Metric.ball x r) := by
      intro y ⟨hsd, hyB⟩
      by_cases h2 : y ∈ symmDiff Q (H x ν₂)
      · exact Or.inl ⟨h2, hyB⟩
      · right; refine ⟨?_, hyB⟩
        simp only [symmDiff, mem_union, Set.mem_sdiff] at hsd h2 ⊢; tauto
    have hvol_pos : 0 < (volume (Metric.ball x r)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr)) (ne_of_lt measure_ball_lt_top)
    have hf1 : volume (symmDiff Q (H x ν₂) ∩ Metric.ball x r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have hf2 : volume (symmDiff (H x ν₁) (H x ν₂) ∩ Metric.ball x r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩)
      (le_trans (measure_mono hsub) (measure_union_le _ _))
    rw [ENNReal.toReal_add hf1 hf2] at hm
    have hdiv := div_le_div_of_nonneg_right hm (le_of_lt hvol_pos)
    rw [add_div] at hdiv
    exact le_trans hdiv (add_le_add_right (hhalf_le x ν₁ ν₂ r hr hν₁ hν₂) _)
  -- Characterize reducedBoundary Q as a countable Borel expression!
  have heq : reducedBoundary Q =
      ⋂ k : ℕ, ⋃ ν ∈ D, ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n),
        { x : Euc N | dens ν (rseq n) x < 1 / ((k : ℝ) + 1) } := by
    ext x
    simp only [reducedBoundary, HasInnerUnitNormal, mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨ν, hν_sph, hdens⟩ k
      have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
      obtain ⟨ν', hν'_D, hdist⟩ := hD_approx ν hν_sph (1 / (2 * C_hb * ((k : ℝ) + 1))) (by positivity)
      have hν'_norm : ‖ν'‖ = 1 := by simpa [Metric.mem_sphere] using hD_sph ν' hν'_D
      obtain ⟨s, hs_mem, hs_prop⟩ := Filter.eventually_iff_exists_mem.mp
        ((Metric.tendsto_nhds.mp hdens) (1 / (2 * ((k : ℝ) + 1))) (by positivity))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hs_mem
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨ν', hν'_D, m, fun n hmn => ?_⟩
      have hrn_lt : rseq n < δ :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) hm
      have hlt := hs_prop (rseq n) (hδ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)]; exact hrn_lt, hr_pos n⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hlt
      have htri := htri_dens x ν' ν (rseq n) (hr_pos n) hν'_norm hν_norm
      have hC_lt : C_hb * ‖ν' - ν‖ < 1 / (2 * ((k : ℝ) + 1)) := by
        have h1 := mul_lt_mul_of_pos_left hdist hC_hb_pos
        have heq1 : C_hb * (1 / (2 * C_hb * ((k : ℝ) + 1))) = 1 / (2 * ((k : ℝ) + 1)) := by
          field_simp [ne_of_gt hC_hb_pos]
        linarith
      have hhalf_sum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      change dens ν' (rseq n) x < 1 / ((k : ℝ) + 1)
      have hlt' : dens ν (rseq n) x < 1 / (2 * ((k : ℝ) + 1)) := hlt
      linarith
    · intro hseq
      choose νk hνk_D mk hmk using hseq
      -- Compactness of S^{N-1} gives a convergent subsequence νk (φ j) → ν ∈ S^{N-1}
      have hcpct : IsCompact (Metric.sphere (0 : Euc N) 1) := isCompact_sphere 0 1
      obtain ⟨ν, hν_sph, φ, hφ_mono, hφ_tend⟩ := hcpct.tendsto_subseq (fun k => hD_sph (νk k) (hνk_D k))
      have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
      refine ⟨ν, hν_sph, ?_⟩
      unfold HasDensityZero
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let ε' := ε / (2 : ℝ) ^ N
      have hε'_pos : 0 < ε' := div_pos hε (by positivity)
      -- Pick j large enough so 1/(φ j + 1) < ε'/2 and C_hb * ‖ν - νk (φ j)‖ < ε'/2
      obtain ⟨j1, hj1⟩ := exists_nat_one_div_lt (show 0 < ε' / 2 by positivity)
      obtain ⟨j2, hj2⟩ := (Metric.tendsto_atTop.mp hφ_tend) (ε' / (2 * C_hb)) (by positivity)
      let j := max j1 j2
      have hk_ge : j1 ≤ φ j := le_trans (le_max_left _ _) (hφ_mono.id_le j)
      have h1_lt : 1 / ((φ j : ℝ) + 1) < ε' / 2 :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_ge 1)) hj1
      have h2_lt : C_hb * ‖ν - νk (φ j)‖ < ε' / 2 := by
        have hd : ‖ν - νk (φ j)‖ < ε' / (2 * C_hb) := by
          have h := hj2 j (le_max_right _ _)
          simpa only [Function.comp_apply, dist_eq_norm, norm_sub_rev] using h
        have hmul := mul_lt_mul_of_pos_left hd hC_hb_pos
        have heq1 : C_hb * (ε' / (2 * C_hb)) = ε' / 2 := by field_simp [ne_of_gt hC_hb_pos]
        linarith
      let m := mk (φ j)
      refine ⟨rseq (m + 1), hr_pos (m + 1), fun r hr_pos_r hr_dist => ?_⟩
      have hr_lt : r < rseq (m + 1) := by
        have : |r| < rseq (m + 1) := by simpa [Real.dist_eq] using hr_dist
        rwa [abs_of_pos hr_pos_r] at this
      -- Pick n ≥ m with rseq (n + 1) ≤ r ≤ rseq n
      have hex : ∃ n : ℕ, m ≤ n ∧ rseq (n + 1) ≤ r ∧ r ≤ rseq n := by
        have hnat : ∃ l : ℕ, rseq (l + 1) ≤ r := by
          obtain ⟨l, hl⟩ := exists_nat_one_div_lt hr_pos_r
          refine ⟨l, le_of_lt (lt_of_le_of_lt ?_ hl)⟩
          dsimp only [rseq]; exact one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
        let l0 := Nat.find hnat
        have hl0 : rseq (l0 + 1) ≤ r := Nat.find_spec hnat
        have hl0_ge : m ≤ l0 := by
          by_contra hlt; push Not at hlt
          have h1 : rseq (m + 1) ≤ rseq (l0 + 1) := by
            dsimp only [rseq]; exact one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
          linarith
        refine ⟨l0, hl0_ge, hl0, ?_⟩
        by_cases h0 : l0 = 0
        · rw [h0]; exact le_of_lt (lt_of_lt_of_le hr_lt (one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)))
        · have hprev := Nat.find_min hnat (show l0 - 1 < l0 by omega)
          push Not at hprev
          have hsucc : l0 - 1 + 1 = l0 := by omega
          rw [hsucc] at hprev; exact le_of_lt hprev
      obtain ⟨n, hmn, hr_lo, hr_hi⟩ := hex
      have hνj_norm : ‖νk (φ j)‖ = 1 := by simpa [Metric.mem_sphere] using hD_sph (νk (φ j)) (hνk_D (φ j))
      have hdens_n : dens ν (rseq n) x < ε' := by
        have htri := htri_dens x ν (νk (φ j)) (rseq n) (hr_pos n) hν_norm hνj_norm
        have hmk_lt : dens (νk (φ j)) (rseq n) x < 1 / ((φ j : ℝ) + 1) := hmk (φ j) n hmn
        linarith
      -- Compare dens ν r x ≤ (rseq n / r)^N * dens ν (rseq n) x ≤ 2^N * dens ν (rseq n) x < ε!
      have hratio : rseq n / r ≤ 2 := by
        rw [div_le_iff₀ hr_pos_r]
        have h1 : rseq n ≤ 2 * rseq (n + 1) := by
          dsimp only [rseq]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; linarith
        linarith
      have hvol_comp : (volume (Metric.ball x (rseq n))).toReal ≤ (2 : ℝ) ^ N * (volume (Metric.ball x r)).toReal := by
        rw [Measure.addHaar_ball_of_pos volume x (hr_pos n), Measure.addHaar_ball_of_pos volume x hr_pos_r,
          finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (le_of_lt (hr_pos n)) N),
          ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr_pos_r) N)]
        have hpow : (rseq n) ^ N ≤ (2 : ℝ) ^ N * r ^ N := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (le_of_lt (hr_pos n)) ((div_le_iff₀ hr_pos_r).mp hratio) N
        nlinarith [ENNReal.toReal_nonneg (a := volume (Metric.ball (0 : Euc N) 1))]
      have hnum_le : (volume (symmDiff Q (H x ν) ∩ Metric.ball x r)).toReal ≤
          (volume (symmDiff Q (H x ν) ∩ Metric.ball x (rseq n))).toReal :=
        ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
          (measure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hr_hi)))
      have hvol_r_pos : 0 < (volume (Metric.ball x r)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr_pos_r)) (ne_of_lt measure_ball_lt_top)
      have hvol_n_pos : 0 < (volume (Metric.ball x (rseq n))).toReal :=
        ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x (hr_pos n))) (ne_of_lt measure_ball_lt_top)
      have hdens_r_le : dens ν r x ≤ (2 : ℝ) ^ N * dens ν (rseq n) x := by
        unfold dens
        rw [div_le_iff₀ hvol_r_pos, mul_div_assoc', mul_div_right_comm]
        have hstep : (volume (symmDiff Q (H x ν) ∩ Metric.ball x r)).toReal * (volume (Metric.ball x (rseq n))).toReal ≤
            (2 : ℝ) ^ N * (volume (symmDiff Q (H x ν) ∩ Metric.ball x (rseq n))).toReal *
              (volume (Metric.ball x r)).toReal := by
          calc (volume (symmDiff Q (H x ν) ∩ Metric.ball x r)).toReal * (volume (Metric.ball x (rseq n))).toReal
              ≤ (volume (symmDiff Q (H x ν) ∩ Metric.ball x (rseq n))).toReal *
                ((2 : ℝ) ^ N * (volume (Metric.ball x r)).toReal) :=
                mul_le_mul hnum_le hvol_comp ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            _ = (2 : ℝ) ^ N * (volume (symmDiff Q (H x ν) ∩ Metric.ball x (rseq n))).toReal *
                (volume (Metric.ball x r)).toReal := by ring
        rw [show (2 : ℝ) ^ N / (volume (Metric.ball x (rseq n))).toReal *
              (volume (symmDiff Q (H x ν) ∩ Metric.ball x (rseq n))).toReal *
              (volume (Metric.ball x r)).toReal =
            ((2 : ℝ) ^ N * (volume (symmDiff Q (H x ν) ∩ Metric.ball x (rseq n))).toReal *
              (volume (Metric.ball x r)).toReal) / (volume (Metric.ball x (rseq n))).toReal by ring]
        exact (le_div_iff₀ hvol_n_pos).mpr hstep
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have h2Nε : (2 : ℝ) ^ N * ε' = ε := by dsimp only [ε']; field_simp
      have hlt : dens ν r x < ε := by
        calc dens ν r x ≤ (2 : ℝ) ^ N * dens ν (rseq n) x := hdens_r_le
          _ < (2 : ℝ) ^ N * ε' := mul_lt_mul_of_pos_left hdens_n (by positivity)
          _ = ε := h2Nε
      exact hlt
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.biUnion hD_c fun ν _ =>
    MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hmeas_dens ν (rseq n) (hr_pos n)) measurable_const

/-- Finite `H^{N-1}` measure from a finite measure `ν` with uniform `(N-1)`-lower density on `K ⊆ B_1`. -/
private lemma s5_hausdorffEuc_finite_of_lower_dens {N : ℕ} (hN : 2 ≤ N)
    {K : Set (Euc N)} {ν : Measure (Euc N)} {c : ℝ} (hc : 0 < c)
    (hK_sub : K ⊆ Metric.ball (0 : Euc N) 1) (hν_fin : ν (Metric.ball (0 : Euc N) 1) < ⊤)
    (hlow : ∀ x ∈ K, ∀ r : ℝ, 0 < r → Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
      ENNReal.ofReal (c * r ^ (N - 1)) ≤ ν (Metric.ball x r)) :
    hausdorffEuc (N - 1) K < ⊤ := by
  -- Show for every n : ℕ, μH[N-1] (K ∩ closedBall 0 (1 - 1/(n+2))) ≤ C * ν B_1
  have hsub_bound : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      μH[((N - 1 : ℕ) : ℝ)] (K ∩ Metric.closedBall (0 : Euc N) ρ) ≤
        ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball (0 : Euc N) 1) := by
    intro ρ hρ0 hρ1
    let A := K ∩ Metric.closedBall (0 : Euc N) ρ
    let δ : ℕ → ℝ := fun m => (1 - ρ) / (10 * ((m : ℝ) + 1))
    have hδ_pos : ∀ m, 0 < δ m := fun m => by
      dsimp only [δ]
      have h1 : 0 < 1 - ρ := by linarith
      positivity
    have hδ_small : ∀ m, ∀ x ∈ A, Metric.ball x (2 * δ m) ⊆ Metric.ball (0 : Euc N) 1 := by
      intro m x ⟨_, hx⟩ y hy
      rw [Metric.mem_ball, dist_zero_right]
      have hx_le : ‖x‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hx
      have hyx : ‖y - x‖ < 2 * δ m := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h2δ : 2 * δ m < 1 - ρ := by
        dsimp only [δ]
        have h1 : (2 : ℝ) < 10 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hpos : 0 < 1 - ρ := by linarith
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < 2 * δ m + ρ := by linarith
        _ < 1 := by linarith
    -- For each m, apply Vitali 5r covering to A with constant radius δ m
    have hstep : ∀ m : ℕ, ∃ (t : Set (Euc N)), t ⊆ A ∧ t.Countable ∧
        A ⊆ ⋃ x ∈ t, Metric.closedBall x (5 * δ m) ∧
        (∑' x : t, (ENNReal.ofReal (10 * δ m)) ^ ((N - 1 : ℕ) : ℝ)) ≤
          ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball (0 : Euc N) 1) := by
      intro m
      obtain ⟨t, htA, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        A id (fun _ => δ m) (δ m) (fun _ _ => le_rfl) (5 : ℝ) (by norm_num)
      have hcount : t.Countable := by
        exact hdisj.countable_of_nonempty_interior fun x _ =>
          ⟨x, by dsimp only [id]; rw [interior_closedBall x (ne_of_gt (hδ_pos m))]; exact Metric.mem_ball_self (hδ_pos m)⟩
      have hdisj_ball : Pairwise fun (x y : t) => Disjoint (Metric.ball x.1 (δ m)) (Metric.ball y.1 (δ m)) := by
        intro x y hxy
        exact (hdisj x.2 y.2 (fun h => hxy (Subtype.ext h))).mono
          Metric.ball_subset_closedBall Metric.ball_subset_closedBall
      let _ : Countable t := hcount.to_subtype
      have hsum_ν : (∑' x : t, ν (Metric.ball x.1 (δ m))) ≤ ν (Metric.ball (0 : Euc N) 1) := by
        rw [← measure_iUnion hdisj_ball (fun _ => measurableSet_ball)]
        exact measure_mono (Set.iUnion_subset fun x =>
          (Metric.ball_subset_ball (by linarith [hδ_pos m])).trans (hδ_small m x.1 (htA x.2)))
      have hterm : ∀ x : t, (ENNReal.ofReal (10 * δ m)) ^ ((N - 1 : ℕ) : ℝ) ≤
          ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball x.1 (δ m)) := by
        intro x
        rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity), mul_pow]
        have hlow_x := hlow x.1 (htA x.2).1 (δ m) (hδ_pos m) (hδ_small m x.1 (htA x.2))
        calc ENNReal.ofReal ((10 : ℝ) ^ (N - 1) * (δ m) ^ (N - 1))
            = ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ENNReal.ofReal (c * (δ m) ^ (N - 1)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [ne_of_gt hc]
          _ ≤ ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball x.1 (δ m)) :=
              mul_le_mul_of_nonneg_left hlow_x bot_le
      refine ⟨t, htA, hcount, ?_, ?_⟩
      · intro y hy
        obtain ⟨x, hx, hyx⟩ := hcov y hy
        exact Set.mem_biUnion hx (hyx (Metric.mem_closedBall_self (le_of_lt (hδ_pos m))))
      · calc ∑' x : t, (ENNReal.ofReal (10 * δ m)) ^ ((N - 1 : ℕ) : ℝ)
            ≤ ∑' x : t, ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball x.1 (δ m)) :=
              tsum_le_tsum hterm
          _ = ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ∑' x : t, ν (Metric.ball x.1 (δ m)) :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball (0 : Euc N) 1) :=
              mul_le_mul_of_nonneg_left hsum_ν bot_le
    choose t htA hcount hcov hsum using hstep
    let _ : ∀ m : ℕ, Countable (t m) := fun m => (hcount m).to_subtype
    have hr_tend : Tendsto (fun m : ℕ => ENNReal.ofReal (10 * δ m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => 10 * δ m) atTop (𝓝 ((1 - ρ) * 0)) := by
        have heq : (fun m : ℕ => 10 * δ m) = fun m : ℕ => (1 - ρ) * (1 / ((m : ℝ) + 1)) := by
          ext m; dsimp only [δ]; field_simp
        rw [heq]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - ρ)
      rw [mul_zero] at h1
      have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      rw [ENNReal.ofReal_zero] at h2; exact h2
    have hdiam : ∀ m (x : t m), ediam (Metric.closedBall x.1 (5 * δ m)) ≤ ENNReal.ofReal (10 * δ m) := by
      intro m x
      refine ediam_le fun y hy z hz => ?_
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      have h1 : dist y x.1 ≤ 5 * δ m := hy
      have h2 : dist z x.1 ≤ 5 * δ m := hz
      have htri := dist_triangle y x.1 z; rw [dist_comm x.1 z] at htri; linarith
    have hH := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun m => t m)
      ((N - 1 : ℕ) : ℝ) A (fun m => ENNReal.ofReal (10 * δ m)) hr_tend
      (fun m x => Metric.closedBall x.1 (5 * δ m)) (Eventually.of_forall hdiam)
      (Eventually.of_forall fun m => by
        intro y hy
        obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hcov m hy)
        exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hyx⟩)
    calc μH[((N - 1 : ℕ) : ℝ)] A
        ≤ liminf (fun m => ∑' x : t m, (ediam (Metric.closedBall x.1 (5 * δ m))) ^ ((N - 1 : ℕ) : ℝ)) atTop := hH
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball (0 : Euc N) 1)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun m => ?_)
          exact le_trans (tsum_le_tsum fun x => ENNReal.rpow_le_rpow (hdiam m x) (Nat.cast_nonneg _)) (hsum m)
      _ = ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ν (Metric.ball (0 : Euc N) 1) := liminf_const _
  let ρn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hmono : Monotone (fun n : ℕ => K ∩ Metric.closedBall (0 : Euc N) (ρn n)) := fun m n hmn =>
    inter_subset_inter_right K (Metric.closedBall_subset_closedBall (by
      dsimp only [ρn]
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_le (α := ℝ).mpr hmn]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hle]))
  have hunion : K = ⋃ n : ℕ, K ∩ Metric.closedBall (0 : Euc N) (ρn n) := by
    ext x; simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hK_sub hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx1)
      refine ⟨n, hx, ?_⟩
      dsimp only [ρn]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · rintro ⟨_, hx, _⟩; exact hx
  have hμH_lt : μH[((N - 1 : ℕ) : ℝ)] K < ⊤ := by
    rw [hunion, hmono.measure_iUnion]
    refine lt_of_le_of_lt (iSup_le fun n => hsub_bound (ρn n) ?_ ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_fin)
    · dsimp only [ρn]
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    · dsimp only [ρn]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  have hd_ne : N - 1 ≠ 0 := by omega
  unfold hausdorffEuc; simp only [hd_ne, ↓reduceIte, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμH_lt

/-! ### Section B: Orthogonal Matrices, Weak Derivatives, and Affine Similarity -/

/-- Orthogonal matrix `Q ∈ O(N)` representing a linear isometry `R : Euc N ≃ₗᵢ[ℝ] Euc N`. -/
private def s5_matOfIso {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) : Mat N :=
  Matrix.of fun i j => R (EuclideanSpace.single j (1 : ℝ)) i

private lemma s5_matMulEuc_matOfIso {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x : Euc N) :
    matMulEuc (s5_matOfIso R) x = R x := by
  have hx : x = ∑ j : Fin N, (x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext i
  simp [matMulEuc_apply, s5_matOfIso, Finset.sum_apply, map_smul, mul_comm]

private lemma s5_matOfIso_transpose_apply {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (i j : Fin N) :
    (s5_matOfIso R)ᵀ i j = R.symm (EuclideanSpace.single j (1 : ℝ)) i := by
  simp only [Matrix.transpose_apply, s5_matOfIso, Matrix.of_apply]
  have h1 : R (EuclideanSpace.single i (1 : ℝ)) j =
      inner ℝ (R (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)) := by
    simp [EuclideanSpace.inner_single_right]
  have h2 : R.symm (EuclideanSpace.single j (1 : ℝ)) i =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (R.symm (EuclideanSpace.single j (1 : ℝ))) := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, h2]
  have h3 := R.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (R.symm (EuclideanSpace.single j (1 : ℝ)))
  rw [R.apply_symm_apply] at h3
  exact h3

private lemma s5_matMulEuc_matOfIso_transpose {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x : Euc N) :
    matMulEuc (s5_matOfIso R)ᵀ x = R.symm x := by
  have heq : (s5_matOfIso R)ᵀ = s5_matOfIso R.symm := by
    ext i j; exact s5_matOfIso_transpose_apply R i j
  rw [heq, s5_matMulEuc_matOfIso]

private lemma s5_matOfIso_transpose_mul {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) :
    (s5_matOfIso R)ᵀ * s5_matOfIso R = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, s5_matOfIso, Matrix.of_apply, Matrix.one_apply]
  have hinner : ∑ k : Fin N, R (EuclideanSpace.single i (1 : ℝ)) k * R (EuclideanSpace.single j (1 : ℝ)) k =
      inner ℝ (R (EuclideanSpace.single i (1 : ℝ))) (R (EuclideanSpace.single j (1 : ℝ))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  rw [hinner, R.inner_map_map, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]

private lemma s5_matOfIso_mul_transpose {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) :
    s5_matOfIso R * (s5_matOfIso R)ᵀ = 1 := by
  have heq : (s5_matOfIso R)ᵀ = s5_matOfIso R.symm := by
    ext i j; exact s5_matOfIso_transpose_apply R i j
  have h1 := s5_matOfIso_transpose_mul R.symm
  rwa [← heq, Matrix.transpose_transpose] at h1

private lemma s5_symPart_conj {N : ℕ} (Q M : Mat N) :
    symPart (Q * M * Qᵀ) = Q * symPart M * Qᵀ := by
  unfold symPart
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]

private lemma s5_frobInner_eq_trace {N : ℕ} (A B : Mat N) :
    frobInner A B = Matrix.trace (Aᵀ * B) := by
  unfold frobInner Matrix.trace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma s5_frobInner_conj {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (A B : Mat N) :
    let Q := s5_matOfIso R
    frobInner (Q * A * Qᵀ) (Q * B * Qᵀ) = frobInner A B := by
  intro Q
  rw [s5_frobInner_eq_trace, s5_frobInner_eq_trace]
  have h1 : (Q * A * Qᵀ)ᵀ * (Q * B * Qᵀ) = Q * (Aᵀ * B) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hQQ : Qᵀ * (Q * (B * Qᵀ)) = B * Qᵀ := by
      rw [← Matrix.mul_assoc Qᵀ Q, s5_matOfIso_transpose_mul R, Matrix.one_mul]
    rw [hQQ]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, s5_matOfIso_transpose_mul R, Matrix.one_mul]

private lemma s5_frobNormSq_conj {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (A : Mat N) :
    let Q := s5_matOfIso R
    frobNormSq (Q * A * Qᵀ) = frobNormSq A :=
  s5_frobInner_conj R A A

private lemma s5_frobNormSq_smul {N : ℕ} (c : ℝ) (A : Mat N) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq frobInner
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma s5_frobNormSq_nonneg {N : ℕ} (A : Mat N) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- Rotated elasticity tensor `CE'(ξ) = Q * CE(Qᵀ * ξ * Q) * Qᵀ` preserving `c₀` and `C₀`. -/
private def s5_rotElasticityTensor {N : ℕ} (CE : ElasticityTensor N) (R : Euc N ≃ₗᵢ[ℝ] Euc N) :
    ElasticityTensor N where
  toLinearMap :=
    let Q := s5_matOfIso R
    { toFun := fun ξ => Q * CE.toLinearMap (Qᵀ * ξ * Q) * Qᵀ
      map_add' := fun ξ η => by
        simp only [Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c ξ => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply] }
  c₀ := CE.c₀
  C₀ := CE.C₀
  hc₀ := CE.hc₀
  hC₀ := CE.hC₀
  sym_out := fun ξ => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, CE.sym_out]
  minor_sym := fun ξ => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    set Q := s5_matOfIso R
    have h1 : Qᵀ * (ξ - ξᵀ) * Q = (Qᵀ * ξ * Q) - (Qᵀ * ξ * Q)ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, CE.minor_sym, Matrix.mul_zero, Matrix.zero_mul]
  major_sym := fun ξ η => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    set Q := s5_matOfIso R
    have hconj : ∀ M : Mat N, Q * (Qᵀ * M * Q) * Qᵀ = M := fun M => by
      calc Q * (Qᵀ * M * Q) * Qᵀ
          = (Q * Qᵀ) * M * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * M * 1 := by rw [s5_matOfIso_mul_transpose R]
        _ = M := by simp
    conv_lhs => rw [← hconj η]
    conv_rhs => rw [← hconj ξ]
    rw [s5_frobInner_conj R, s5_frobInner_conj R, CE.major_sym]
  coercive := fun ξ => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    set Q := s5_matOfIso R
    have hconj : Q * (Qᵀ * ξ * Q) * Qᵀ = ξ := by
      calc Q * (Qᵀ * ξ * Q) * Qᵀ
          = (Q * Qᵀ) * ξ * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * ξ * 1 := by rw [s5_matOfIso_mul_transpose R]
        _ = ξ := by simp
    have hsym : frobNormSq (symPart ξ) = frobNormSq (symPart (Qᵀ * ξ * Q)) := by
      conv_lhs => rw [← hconj]
      rw [s5_symPart_conj, s5_frobNormSq_conj R]
    rw [hsym]
    have hfi : frobInner (Q * CE.toLinearMap (Qᵀ * ξ * Q) * Qᵀ) ξ =
        frobInner (CE.toLinearMap (Qᵀ * ξ * Q)) (Qᵀ * ξ * Q) := by
      conv_lhs => arg 2; rw [← hconj]
      exact s5_frobInner_conj R _ _
    rw [hfi]
    exact CE.coercive (Qᵀ * ξ * Q)
  bounded := fun ξ => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    set Q := s5_matOfIso R
    have hconj : Q * (Qᵀ * ξ * Q) * Qᵀ = ξ := by
      calc Q * (Qᵀ * ξ * Q) * Qᵀ
          = (Q * Qᵀ) * ξ * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * ξ * 1 := by rw [s5_matOfIso_mul_transpose R]
        _ = ξ := by simp
    have hsym : frobNormSq (symPart ξ) = frobNormSq (symPart (Qᵀ * ξ * Q)) := by
      conv_lhs => rw [← hconj]
      rw [s5_symPart_conj, s5_frobNormSq_conj R]
    rw [hsym]
    have hfi : frobInner (Q * CE.toLinearMap (Qᵀ * ξ * Q) * Qᵀ) ξ =
        frobInner (CE.toLinearMap (Qᵀ * ξ * Q)) (Qᵀ * ξ * Q) := by
      conv_lhs => arg 2; rw [← hconj]
      exact s5_frobInner_conj R _ _
    rw [hfi]
    exact CE.bounded (Qᵀ * ξ * Q)

/-- Uniqueness a.e. of weak gradients on an open set `U`. -/
private lemma s5_hasWeakDerivOn_unique_ae {N : ℕ} {U : Set (Euc N)} (hU : IsOpen U)
    {u : Euc N → Euc N} {G₁ G₂ : Euc N → Mat N}
    (h1 : HasWeakDerivOn u G₁ U) (h2 : HasWeakDerivOn u G₂ U) :
    ∀ᵐ x ∂(volume.restrict U), G₁ x = G₂ x := by
  have hentry : ∀ i j : Fin N, ∀ᵐ x ∂volume, x ∈ U → G₁ x i j - G₂ x i j = 0 := by
    intro i j
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => G₁ x i j - G₂ x i j) ((h1.2.1 i j).sub (h2.2.1 i j)) ?_
    intro φ hφ_cd hφ_cs hφ_sub
    have htest : IsSmoothTestFun U φ := ⟨hφ_cd, hφ_cs, hφ_sub⟩
    have heq : (∫ x in U, G₁ x i j * φ x) = ∫ x in U, G₂ x i j * φ x := by
      have ha := h1.2.2 φ htest i j
      have hb := h2.2.2 φ htest i j
      linarith
    have hint1 : IntegrableOn (fun x => G₁ x i j * φ x) U volume := by
      have hloc := (h1.2.1 i j).integrableOn_compact_subset hφ_sub hφ_cs
      have hmul : IntegrableOn (fun x => G₁ x i j * φ x) (tsupport φ) volume :=
        hloc.smul_continuousOn hφ_cd.continuous.continuousOn hφ_cs
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp hmul).integrableOn
    have hint2 : IntegrableOn (fun x => G₂ x i j * φ x) U volume := by
      have hloc := (h2.2.1 i j).integrableOn_compact_subset hφ_sub hφ_cs
      have hmul : IntegrableOn (fun x => G₂ x i j * φ x) (tsupport φ) volume :=
        hloc.smul_continuousOn hφ_cd.continuous.continuousOn hφ_cs
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp hmul).integrableOn
    have hzero_U : (∫ x in U, φ x • (G₁ x i j - G₂ x i j)) = 0 := by
      have hfun : (fun x => φ x • (G₁ x i j - G₂ x i j)) = fun x => G₁ x i j * φ x - G₂ x i j * φ x := by
        ext x; simp [smul_eq_mul]; ring
      rw [hfun, integral_sub hint1 hint2, heq, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)]]
    exact hzero_U
  have hall : ∀ᵐ x ∂volume, ∀ i j : Fin N, x ∈ U → G₁ x i j - G₂ x i j = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hentry i j
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hall] with x hx hxU
  ext i j
  linarith [hx i j hxU]

private lemma s5_weakGrad_eq_ae {N : ℕ} {U : Set (Euc N)} (hU : IsOpen U)
    {u : Euc N → Euc N} {G : Euc N → Mat N} (hu : InW12Loc u U) (hG : HasWeakDerivOn u G U) :
    ∀ᵐ x ∂(volume.restrict U), weakGrad u U x = G x := by
  have hspec : HasWeakDerivOn u (weakGrad u U) U := by
    unfold weakGrad; simp only [hu, ↓reduceDIte]; exact (Classical.choose_spec hu).1
  exact s5_hasWeakDerivOn_unique_ae hU hspec hG

private lemma s5_inW12Loc_mono_open {N : ℕ} {U V : Set (Euc N)} (_hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {u : Euc N → Euc N} (hu : InW12Loc u U) :
    InW12Loc u V ∧ ∀ᵐ x ∂(volume.restrict V), weakGrad u V x = weakGrad u U x := by
  have hspec := Classical.choose_spec hu
  have hG_U : HasWeakDerivOn u (weakGrad u U) U := by
    unfold weakGrad; simp only [hu, ↓reduceDIte]; exact hspec.1
  have hG_V : HasWeakDerivOn u (weakGrad u U) V := by
    refine ⟨hG_U.1.mono_set hVU, fun i j => (hG_U.2.1 i j).mono_set hVU, fun φ hφ i j => ?_⟩
    have hφU : IsSmoothTestFun U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
    have h1 : (∫ x in V, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in U, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
      have hV_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := V)
        (f := fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) fun x hx => by
          have hxnot : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
          have hd0 : fderiv ℝ φ x = 0 :=
            ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot) fun y hy =>
                image_eq_zero_of_notMem_tsupport hy)).fderiv
          simp [hd0]
      have hU_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)
        (f := fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) fun x hx => by
          have hxnot : x ∉ tsupport φ := fun h => hx (hVU (hφ.2.2 h))
          have hd0 : fderiv ℝ φ x = 0 :=
            ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot) fun y hy =>
                image_eq_zero_of_notMem_tsupport hy)).fderiv
          simp [hd0]
      rw [hV_eq, hU_eq]
    have h2 : (∫ x in V, weakGrad u U x i j * φ x) = ∫ x in U, weakGrad u U x i j * φ x := by
      have hV_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := V)
        (f := fun x => weakGrad u U x i j * φ x) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)]
      have hU_eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)
        (f := fun x => weakGrad u U x i j * φ x) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun h => hx (hVU (hφ.2.2 h))]
      rw [hV_eq, hU_eq]
    rw [h1, h2]
    exact hG_U.2.2 φ hφU i j
  have huV : InW12Loc u V :=
    ⟨weakGrad u U, hG_V, fun K hK hKV => by
      have h := hspec.2 K hK (hKV.trans hVU)
      unfold weakGrad; simp only [hu, ↓reduceDIte]; exact h⟩
  exact ⟨huV, s5_weakGrad_eq_ae hV huV hG_V⟩

/-- Change of variables for affine similarities `T(y) = x₀ + r • R.symm y` (`r > 0`). -/
private lemma s5_setIntegral_affine_sim {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) {r : ℝ} (hr : 0 < r)
    {S : Set (Euc N)} (hS : MeasurableSet S) (f : Euc N → E) :
    let T : Euc N → Euc N := fun y => x₀ + r • R.symm y
    (∫ x in T '' S, f x) = (r ^ N) • ∫ y in S, f (T y) := by
  intro T
  let S1 := R.symm '' S
  have hS1 : MeasurableSet S1 :=
    R.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hS
  let S2 := (fun w : Euc N => r • w) '' S1
  have hT_img : T '' S = (fun w : Euc N => x₀ + w) '' S2 := by
    ext z; simp only [T, S2, S1, mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨r • R.symm y, ⟨R.symm y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [hT_img]
  have hstep1 : (∫ z in (fun w : Euc N => x₀ + w) '' S2, f z) = ∫ w in S2, f (x₀ + w) :=
    (measurePreserving_add_left volume x₀).setIntegral_image_emb
      (Homeomorph.addLeft x₀).measurableEmbedding f S2
  have hstep2 : (∫ w in S2, f (x₀ + w)) = (r ^ N) • ∫ u in S1, f (x₀ + r • u) := by
    let L : Euc N →L[ℝ] Euc N := r • ContinuousLinearMap.id ℝ (Euc N)
    have hdet : |L.det| = r ^ N := by
      change |LinearMap.det (r • (LinearMap.id : Euc N →ₗ[ℝ] Euc N))| = _
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, abs_of_pos (pow_pos hr N)]
    have hS2_eq : S2 = L '' S1 := rfl
    rw [hS2_eq, integral_image_eq_integral_abs_det_fderiv_smul volume hS1
      (fun u _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun u _ v _ huv => smul_right_injective (Euc N) (ne_of_gt hr) huv)]
    simp only [hdet, integral_smul]; rfl
  have hstep3 : (∫ u in S1, f (x₀ + r • u)) = ∫ y in S, f (T y) :=
    R.symm.measurePreserving.setIntegral_image_emb
      R.symm.toHomeomorph.measurableEmbedding (fun u => f (x₀ + r • u)) S
  rw [hstep1, hstep2, hstep3]

private lemma s5_volume_affine_sim {N : ℕ}
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) {r : ℝ} (hr : 0 < r)
    {S : Set (Euc N)} (hS : MeasurableSet S) :
    let T : Euc N → Euc N := fun y => x₀ + r • R.symm y
    volume (T '' S) = ENNReal.ofReal (r ^ N) * volume S := by
  intro T
  let S1 := R.symm '' S
  have hS1 : MeasurableSet S1 :=
    R.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hS
  have hT_img : T '' S = (fun w : Euc N => x₀ + w) '' ((fun w : Euc N => r • w) '' S1) := by
    ext z; simp only [T, S1, mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨r • R.symm y, ⟨R.symm y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [hT_img]
  let hsmul_homeo : Euc N ≃ₜ Euc N :=
    ⟨⟨fun w => r • w, fun w => r⁻¹ • w,
      fun w => by dsimp only; rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul],
      fun w => by dsimp only; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]⟩,
      by fun_prop, by fun_prop⟩
  have hS2 : MeasurableSet ((fun w : Euc N => r • w) '' S1) :=
    hsmul_homeo.measurableEmbedding.measurableSet_image.mpr hS1
  have hadd : volume ((fun w : Euc N => x₀ + w) '' ((fun w : Euc N => r • w) '' S1)) =
      volume ((fun w : Euc N => r • w) '' S1) := by
    have hpre : (fun w : Euc N => x₀ + w) '' ((fun w : Euc N => r • w) '' S1) =
        (fun z : Euc N => z - x₀) ⁻¹' ((fun w : Euc N => r • w) '' S1) := by
      ext z; simp only [mem_image, mem_preimage]; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨z - x₀, hz, by abel⟩
    rw [hpre, (measurePreserving_sub_right volume x₀).measure_preimage hS2.nullMeasurableSet]
  rw [hadd]
  have hsmul : volume ((fun w : Euc N => r • w) '' S1) = ENNReal.ofReal (r ^ N) * volume S1 := by
    have h := Measure.addHaar_smul volume r S1
    simp only [finrank_euclideanSpace_fin, abs_pow, abs_of_pos hr] at h
    exact h
  have hrot : volume S1 = volume S := by
    have hpre : S1 = R ⁻¹' S := by
      ext z; simp only [S1, mem_image, mem_preimage]; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨R z, hz, R.symm_apply_apply z⟩
    rw [hpre, R.measurePreserving.measure_preimage hS.nullMeasurableSet]
  rw [hsmul, hrot]

private lemma s5_integrableOn_affine_sim {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) {r : ℝ} (hr : 0 < r)
    {S : Set (Euc N)} (hS : MeasurableSet S) {f : Euc N → E} :
    let T : Euc N → Euc N := fun y => x₀ + r • R.symm y
    IntegrableOn f (T '' S) volume ↔ IntegrableOn (fun y => f (T y)) S volume := by
  intro T
  let Tinv : Euc N → Euc N := fun z => r⁻¹ • R (z - x₀)
  have hT_inv : ∀ y, Tinv (T y) = y := fun y => by
    dsimp only [T, Tinv]
    rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
  have hinv_T : ∀ z, T (Tinv z) = z := fun z => by
    dsimp only [T, Tinv]
    rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]
  have hT_me : MeasurableEmbedding T :=
    (Homeomorph.mk ⟨T, Tinv, hT_inv, hinv_T⟩ (by dsimp only [T]; fun_prop) (by dsimp only [Tinv]; fun_prop)).measurableEmbedding
  have hmap_S : Measure.map T (volume.restrict S) = ENNReal.ofReal (r ^ N)⁻¹ • volume.restrict (T '' S) := by
    ext A hA
    rw [Measure.map_apply hT_me.measurable hA, Measure.restrict_apply (hT_me.measurable hA),
        smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    have hvol : volume (T '' (T ⁻¹' A ∩ S)) = ENNReal.ofReal (r ^ N) * volume (T ⁻¹' A ∩ S) :=
      s5_volume_affine_sim R x₀ hr ((hT_me.measurable hA).inter hS)
    have himg : T '' (T ⁻¹' A ∩ S) = A ∩ T '' S := by
      rw [Set.image_inter (Function.LeftInverse.injective hT_inv),
          Set.image_preimage_eq A (Function.RightInverse.surjective hinv_T)]
    rw [himg] at hvol
    rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt (pow_pos hr N)),
        ENNReal.ofReal_one, one_mul]
  have hc_ne0 : ENNReal.ofReal (r ^ N)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_netop : ENNReal.ofReal (r ^ N)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold IntegrableOn
  constructor
  · intro hf
    have h1 : Integrable f (Measure.map T (volume.restrict S)) := by
      rw [hmap_S]; exact (integrable_smul_measure hc_ne0 hc_netop).mpr hf
    exact (hT_me.integrable_map_iff.mp h1)
  · intro hf
    have h1 : Integrable f (Measure.map T (volume.restrict S)) := hT_me.integrable_map_iff.mpr hf
    rw [hmap_S] at h1
    exact (integrable_smul_measure hc_ne0 hc_netop).mp h1

private lemma s5_integrable_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hfun : (fun x => ∑ k ∈ insert i s, f k x) = fun x => f i x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert his
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma s5_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hfun : (fun x => ∑ k ∈ insert i s, f k x) = fun x => f i x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert his
    rw [hfun, integral_add (hf i (Finset.mem_insert_self i s))
      (s5_integrable_finset_sum s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk), Finset.sum_insert his]

/-- Transformation of `InW12Loc` and `weakGrad` under an affine similarity `T(y) = x₀ + r • R.symm y`
and vector scaling/rotation `u'(y) = c • R (u (T y))`. -/
private lemma s5_inW12Loc_affine_sim {N : ℕ}
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) {r : ℝ} (hr : 0 < r) (c : ℝ)
    {U : Set (Euc N)} (hU : IsOpen U) {u : Euc N → Euc N} (hu : InW12Loc u U) :
    let T : Euc N → Euc N := fun y => x₀ + r • R.symm y
    let u' : Euc N → Euc N := fun y => c • R (u (T y))
    let Q := s5_matOfIso R
    InW12Loc u' (T ⁻¹' U) ∧
    ∀ᵐ y ∂(volume.restrict (T ⁻¹' U)),
      weakGrad u' (T ⁻¹' U) y = (c * r) • (Q * weakGrad u U (T y) * Qᵀ) := by
  intro T u' Q
  let Tinv : Euc N → Euc N := fun z => r⁻¹ • R (z - x₀)
  have hT_inv : ∀ y, Tinv (T y) = y := fun y => by
    dsimp only [T, Tinv]
    rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
  have hinv_T : ∀ z, T (Tinv z) = z := fun z => by
    dsimp only [T, Tinv]
    rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]
  have hT_cont : Continuous T := by dsimp only [T]; fun_prop
  have hTinv_cont : Continuous Tinv := by dsimp only [Tinv]; fun_prop
  let hT_homeo : Euc N ≃ₜ Euc N := ⟨⟨T, Tinv, hT_inv, hinv_T⟩, hT_cont, hTinv_cont⟩
  have hU'_open : IsOpen (T ⁻¹' U) := hU.preimage hT_cont
  have hT_img_U' : T '' (T ⁻¹' U) = U := Set.image_preimage_eq U (Function.RightInverse.surjective hinv_T)
  have hG_spec := Classical.choose_spec hu
  have hG_U : HasWeakDerivOn u (weakGrad u U) U := by
    unfold weakGrad; simp only [hu, ↓reduceDIte]; exact hG_spec.1
  let G' : Euc N → Mat N := fun y => (c * r) • (Q * weakGrad u U (T y) * Qᵀ)
  have hG'_loc : ∀ i j : Fin N, LocallyIntegrableOn (fun y => G' y i j) (T ⁻¹' U) volume := by
    intro i j
    rw [locallyIntegrableOn_iff hU'_open.isLocallyClosed]
    intro K hKU' hK
    have hTK_cpct : IsCompact (T '' K) := hK.image hT_cont
    have hTK_sub : T '' K ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact hKU' hy
    have hG_int : ∀ l m : Fin N, IntegrableOn (fun y => weakGrad u U (T y) l m) K volume := fun l m =>
      (s5_integrableOn_affine_sim R x₀ hr hK.measurableSet).mp
        ((hG_U.2.1 l m).integrableOn_compact_subset hTK_sub hTK_cpct)
    have hexpr : (fun y => G' y i j) = fun y => ∑ l : Fin N, ∑ m : Fin N,
        ((c * r) * Q i l * Q j m) * weakGrad u U (T y) l m := by
      ext y
      simp only [G', Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    rw [hexpr]
    exact s5_integrable_finset_sum _ fun l _ => s5_integrable_finset_sum _ fun m _ =>
      (hG_int l m).const_mul _
  have hu'_loc : LocallyIntegrableOn u' (T ⁻¹' U) volume := by
    rw [locallyIntegrableOn_iff hU'_open.isLocallyClosed]
    intro K hKU' hK
    have hTK_cpct : IsCompact (T '' K) := hK.image hT_cont
    have hTK_sub : T '' K ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact hKU' hy
    have hu_int : IntegrableOn (fun y => u (T y)) K volume :=
      (s5_integrableOn_affine_sim R x₀ hr hK.measurableSet).mp
        (hG_U.1.integrableOn_compact_subset hTK_sub hTK_cpct)
    exact (R.toContinuousLinearMap.integrable_comp hu_int).smul c
  have hweak : HasWeakDerivOn u' G' (T ⁻¹' U) := by
    refine ⟨hu'_loc, hG'_loc, fun ψ ⟨hψ_cd, hψ_cs, hψ_sub⟩ i j => ?_⟩
    let φ : Euc N → ℝ := fun z => ψ (Tinv z)
    have hTinv_cd : ContDiff ℝ ∞ Tinv := by dsimp only [Tinv]; fun_prop
    have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.comp hTinv_cd
    have hφ_tsupp : tsupport φ = hT_homeo.symm ⁻¹' tsupport ψ := by
      have hsupp : Function.support φ = hT_homeo.symm ⁻¹' Function.support ψ := by
        ext z; simp [Function.mem_support, φ, hT_homeo]
      unfold tsupport; rw [hsupp, ← hT_homeo.symm.preimage_closure]
    have hφ_cs : HasCompactSupport φ := by
      rw [HasCompactSupport, hφ_tsupp]
      exact hT_homeo.symm.isClosedEmbedding.isCompact_preimage hψ_cs
    have hφ_sub : tsupport φ ⊆ U := by
      rw [hφ_tsupp]; intro z hz
      have h1 : T (Tinv z) ∈ U := hψ_sub hz
      rwa [hinv_T] at h1
    have hφ_test : IsSmoothTestFun U φ := ⟨hφ_cd, hφ_cs, hφ_sub⟩
    -- Derivative relation: fderiv ℝ ψ y e_j = r * ∑ m, Q j m * fderiv ℝ φ (T y) e_m
    have hdψ : ∀ y : Euc N, fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ)) =
        r * ∑ m : Fin N, Q j m * fderiv ℝ φ (T y) (EuclideanSpace.single m (1 : ℝ)) := by
      intro y
      have hT_der : HasFDerivAt T (r • R.symm.toContinuousLinearMap) y :=
        ((R.symm.toContinuousLinearMap.hasFDerivAt).const_smul r).const_add x₀
      have hφ_der : HasFDerivAt φ (fderiv ℝ φ (T y)) (T y) :=
        (hφ_cd.differentiable (by simp) (T y)).hasFDerivAt
      have hcomp : HasFDerivAt (fun w => φ (T w))
          ((fderiv ℝ φ (T y)).comp (r • R.symm.toContinuousLinearMap)) y :=
        hφ_der.comp y hT_der
      have hfun : (fun w => φ (T w)) = ψ := funext fun w => by simp [φ, hT_inv]
      rw [hfun] at hcomp
      rw [hcomp.fderiv]
      change (fderiv ℝ φ (T y)) (r • R.symm (EuclideanSpace.single j (1 : ℝ))) = _
      rw [map_smul, smul_eq_mul]
      congr 1
      have hRe : R.symm (EuclideanSpace.single j (1 : ℝ)) =
          ∑ m : Fin N, Q j m • EuclideanSpace.single m (1 : ℝ) := by
        ext m
        have hsum_apply : (∑ k : Fin N, Q j k • EuclideanSpace.single k (1 : ℝ)) m =
            ∑ k : Fin N, Q j k * (EuclideanSpace.single k (1 : ℝ) : Euc N) m := by
          have h1 : ∀ s : Finset (Fin N), (∑ k ∈ s, Q j k • EuclideanSpace.single k (1 : ℝ)) m =
              ∑ k ∈ s, Q j k * (EuclideanSpace.single k (1 : ℝ) : Euc N) m := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks, PiLp.add_apply, ih]; rfl
          exact h1 Finset.univ
        rw [hsum_apply]
        have hsingle : ∀ k : Fin N, (EuclideanSpace.single k (1 : ℝ) : Euc N) m = if k = m then 1 else 0 := fun k => by
          simp [EuclideanSpace.single, eq_comm]
        have hsum : (∑ k : Fin N, Q j k * (EuclideanSpace.single k (1 : ℝ) : Euc N) m) = Q j m := by
          rw [Finset.sum_eq_single m]
          · rw [hsingle m]; simp
          · intro k _ hkm; rw [hsingle k, ite_eq_right_iff.mpr (fun h => absurd h hkm), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [hsum]
        have htr := s5_matOfIso_transpose_apply R m j
        simpa [Matrix.transpose_apply, Q] using htr.symm
      rw [hRe, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul]
    have hu'_i : ∀ y : Euc N, u' y i = c * ∑ l : Fin N, Q i l * u (T y) l := fun y => by
      dsimp only [u', Q]; rw [← s5_matMulEuc_matOfIso R (u (T y))]; simp [matMulEuc_apply]
    -- Integrability of each (l, m) term on U (supported in compact tsupport φ ⊆ U)
    have hint_u_dφ : ∀ l m : Fin N, IntegrableOn (fun x => u x l * fderiv ℝ φ x (EuclideanSpace.single m 1)) U volume := by
      intro l m
      have hloc : IntegrableOn (fun x => u x l) (tsupport φ) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) l).integrable_comp (hG_U.1.integrableOn_compact_subset hφ_sub hφ_cs)
      have hd_cont : ContinuousOn (fun x => fderiv ℝ φ x (EuclideanSpace.single m 1)) (tsupport φ) :=
        ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          (by norm_num)).clm_apply continuous_const |>.continuousOn
      have hmul : IntegrableOn (fun x => u x l * fderiv ℝ φ x (EuclideanSpace.single m 1)) (tsupport φ) volume :=
        hloc.smul_continuousOn hd_cont hφ_cs
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot
        have hd0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy =>
              image_eq_zero_of_notMem_tsupport hy)).fderiv
        exact hx (by simp [hd0])).mp hmul).integrableOn
    have hint_G_φ : ∀ l m : Fin N, IntegrableOn (fun x => weakGrad u U x l m * φ x) U volume := by
      intro l m
      have hloc := (hG_U.2.1 l m).integrableOn_compact_subset hφ_sub hφ_cs
      have hmul : IntegrableOn (fun x => weakGrad u U x l m * φ x) (tsupport φ) volume :=
        hloc.smul_continuousOn hφ_cd.continuous.continuousOn hφ_cs
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp hmul).integrableOn
    -- Compute LHS via change of variables
    have hlhs : (∫ y in T ⁻¹' U, u' y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) =
        (r ^ N)⁻¹ * ∑ l : Fin N, ∑ m : Fin N,
          ((c * r) * Q i l * Q j m) * ∫ x in U, u x l * fderiv ℝ φ x (EuclideanSpace.single m 1) := by
      have hfun : (fun y => u' y i * fderiv ℝ ψ y (EuclideanSpace.single j 1)) =
          fun y => ∑ l : Fin N, ∑ m : Fin N,
            ((c * r) * Q i l * Q j m) * (u (T y) l * fderiv ℝ φ (T y) (EuclideanSpace.single m 1)) := by
        ext y; rw [hu'_i y, hdψ y, Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      have hint_lm : ∀ l m : Fin N, Integrable
          (fun y => ((c * r) * Q i l * Q j m) * (u (T y) l * fderiv ℝ φ (T y) (EuclideanSpace.single m 1)))
          (volume.restrict (T ⁻¹' U)) := fun l m => by
        have h1 : IntegrableOn (fun y => u (T y) l * fderiv ℝ φ (T y) (EuclideanSpace.single m 1)) (T ⁻¹' U) volume :=
          (s5_integrableOn_affine_sim R x₀ hr hU'_open.measurableSet).mp (by rw [hT_img_U']; exact hint_u_dφ l m)
        exact h1.const_mul _
      rw [hfun, s5_integral_finset_sum Finset.univ fun l _ => s5_integrable_finset_sum Finset.univ fun m _ => hint_lm l m]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [s5_integral_finset_sum Finset.univ fun m _ => hint_lm l m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul]
      have hcv : (∫ x in T '' (T ⁻¹' U), u x l * fderiv ℝ φ x (EuclideanSpace.single m 1)) =
          (r ^ N) • ∫ y in T ⁻¹' U, u (T y) l * fderiv ℝ φ (T y) (EuclideanSpace.single m 1) :=
        s5_setIntegral_affine_sim R x₀ hr hU'_open.measurableSet
          (fun x => u x l * fderiv ℝ φ x (EuclideanSpace.single m 1))
      rw [hT_img_U', smul_eq_mul] at hcv
      have hrN_ne : r ^ N ≠ 0 := ne_of_gt (pow_pos hr N)
      rw [hcv]; field_simp [hrN_ne]
    -- Compute RHS via change of variables
    have hrhs : (∫ y in T ⁻¹' U, G' y i j * ψ y) =
        (r ^ N)⁻¹ * ∑ l : Fin N, ∑ m : Fin N,
          ((c * r) * Q i l * Q j m) * ∫ x in U, weakGrad u U x l m * φ x := by
      have hfun : (fun y => G' y i j * ψ y) =
          fun y => ∑ l : Fin N, ∑ m : Fin N,
            ((c * r) * Q i l * Q j m) * (weakGrad u U (T y) l m * φ (T y)) := by
        ext y
        have hψφ : ψ y = φ (T y) := by simp [φ, hT_inv]
        rw [hψφ]
        simp only [G', Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
      have hint_lm : ∀ l m : Fin N, Integrable
          (fun y => ((c * r) * Q i l * Q j m) * (weakGrad u U (T y) l m * φ (T y)))
          (volume.restrict (T ⁻¹' U)) := fun l m => by
        have h1 : IntegrableOn (fun y => weakGrad u U (T y) l m * φ (T y)) (T ⁻¹' U) volume :=
          (s5_integrableOn_affine_sim R x₀ hr hU'_open.measurableSet).mp (by rw [hT_img_U']; exact hint_G_φ l m)
        exact h1.const_mul _
      rw [hfun, s5_integral_finset_sum Finset.univ fun l _ => s5_integrable_finset_sum Finset.univ fun m _ => hint_lm l m]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [s5_integral_finset_sum Finset.univ fun m _ => hint_lm l m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul]
      have hcv : (∫ x in T '' (T ⁻¹' U), weakGrad u U x l m * φ x) =
          (r ^ N) • ∫ y in T ⁻¹' U, weakGrad u U (T y) l m * φ (T y) :=
        s5_setIntegral_affine_sim R x₀ hr hU'_open.measurableSet
          (fun x => weakGrad u U x l m * φ x)
      rw [hT_img_U', smul_eq_mul] at hcv
      have hrN_ne : r ^ N ≠ 0 := ne_of_gt (pow_pos hr N)
      rw [hcv]; field_simp [hrN_ne]
    rw [hlhs, hrhs]
    simp_rw [hG_U.2.2 φ hφ_test]
    simp only [mul_neg, Finset.sum_neg_distrib, mul_neg]
  have hu'_w12 : InW12Loc u' (T ⁻¹' U) := by
    refine ⟨G', hweak, fun K hK hKU' => ?_⟩
    have hTK_cpct : IsCompact (T '' K) := hK.image hT_cont
    have hTK_sub : T '' K ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact hKU' hy
    have hU_K := hG_spec.2 (T '' K) hTK_cpct hTK_sub
    constructor
    · have h1 : IntegrableOn (fun y => ‖u (T y)‖ ^ 2) K volume :=
        (s5_integrableOn_affine_sim R x₀ hr hK.measurableSet).mp hU_K.1
      have hfun : (fun y => ‖u' y‖ ^ 2) = fun y => c ^ 2 * ‖u (T y)‖ ^ 2 := by
        ext y; simp [u', norm_smul, R.norm_map, mul_pow]
      rw [hfun]; exact h1.const_mul (c ^ 2)
    · have h1 : IntegrableOn (fun y => frobNormSq (weakGrad u U (T y))) K volume := by
        have h2 : IntegrableOn (fun x => frobNormSq (weakGrad u U x)) (T '' K) volume := by
          unfold weakGrad; simp only [hu, ↓reduceDIte]; exact hU_K.2
        exact (s5_integrableOn_affine_sim R x₀ hr hK.measurableSet).mp h2
      have hfun : (fun y => frobNormSq (G' y)) = fun y => (c * r) ^ 2 * frobNormSq (weakGrad u U (T y)) := by
        ext y; dsimp only [G']; rw [s5_frobNormSq_smul, s5_frobNormSq_conj R]
      rw [hfun]; exact h1.const_mul ((c * r) ^ 2)
  exact ⟨hu'_w12, s5_weakGrad_eq_ae hU'_open hu'_w12 hweak⟩

/-- Every affine map `a(x) = A x + b` has constant weak gradient `A` on any open set `U`. -/
private lemma s5_integral_fderiv_single_eq_zero {N : ℕ}
    {g : Euc N → ℝ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) (j : Fin N) :
    (∫ x : Euc N, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ))) = 0 := by
  -- Use PiLp.volume_preserving_toLp + Fubini in coordinate j + 1D FTC
  let e : (Fin N → ℝ) → Euc N := WithLp.toLp 2
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin N)
  let F : (Fin N → ℝ) → ℝ := fun v => fderiv ℝ g (e v) (EuclideanSpace.single j (1 : ℝ))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    exact (h1.comp (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous).clm_apply continuous_const
  have hF_cs : HasCompactSupport F := by
    have hsupp : Function.support F ⊆ e ⁻¹' tsupport g := by
      intro v hv
      by_contra hnot
      have hd0 : fderiv ℝ g (e v) = 0 :=
        ((hasFDerivAt_const (0 : ℝ) (e v)).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot) fun y hy =>
            image_eq_zero_of_notMem_tsupport hy)).fderiv
      exact hv (by simp [F, hd0])
    have hcpct : IsCompact (e ⁻¹' tsupport g) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph.isClosedEmbedding.isCompact_preimage hcs
    exact hcpct.of_isClosed_subset (isClosed_tsupport F) (closure_minimal hsupp hcpct.isClosed)
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_cs
  rw [← hmp.integral_comp (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph.measurableEmbedding
    (fun x => fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)))]
  -- Split Fin N → ℝ into ℝ × (Fin (N-1) → ℝ) via volume_preserving_piFinSuccAbove (cases N = n + 1)
  cases N with
  | zero => exact j.elim0
  | succ n =>
    have hmp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    let Φ : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    rw [← hmp2.symm.integral_comp' (g := F)]
    have hprod_int : Integrable (fun z : ℝ × (Fin n → ℝ) => F (Φ.symm z)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp2.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hF_int
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hprod_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
    obtain ⟨M, hM⟩ := hcs.isBounded.subset_closedBall (0 : Euc (n + 1))
    let h1d : ℝ → ℝ := fun t => g (e (Φ.symm (t, w)))
    have hline : ∀ t : ℝ, e (Φ.symm (t, w)) =
        e (Φ.symm (0, w)) + t • EuclideanSpace.single j (1 : ℝ) := by
      intro t; ext i
      change (j.insertNth (α := fun _ => ℝ) t w) i =
        (j.insertNth (α := fun _ => ℝ) (0 : ℝ) w) i + t * (EuclideanSpace.single j (1 : ℝ)) i
      revert i
      refine j.succAboveCases ?_ ?_
      · simp [EuclideanSpace.single]
      · intro k
        have hne : j.succAbove k ≠ j := Fin.succAbove_ne j k
        simp [EuclideanSpace.single, hne]
    have hderiv : ∀ t : ℝ, HasDerivAt h1d (F (Φ.symm (t, w))) t := by
      intro t
      have hγ : HasDerivAt (fun s : ℝ => e (Φ.symm (s, w))) (EuclideanSpace.single j (1 : ℝ)) t := by
        have heq : (fun s : ℝ => e (Φ.symm (s, w))) =
            fun s => e (Φ.symm (0, w)) + s • EuclideanSpace.single j (1 : ℝ) := funext hline
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add (e (Φ.symm (0, w)))
      have hg_der : HasFDerivAt g (fderiv ℝ g (e (Φ.symm (t, w)))) (e (Φ.symm (t, w))) :=
        (hg.differentiable (by norm_num) _).hasFDerivAt
      exact hg_der.comp_hasDerivAt t hγ
    have hzero_out : ∀ t : ℝ, max M 1 + 1 ≤ |t| → h1d t = 0 := by
      intro t ht
      by_contra hnz
      have hmem : e (Φ.symm (t, w)) ∈ Metric.closedBall (0 : Euc (n + 1)) M := hM (subset_tsupport g hnz)
      have hnorm : ‖e (Φ.symm (t, w))‖ ≤ M := by simpa [Metric.mem_closedBall] using hmem
      have hcoord : |t| ≤ ‖e (Φ.symm (t, w))‖ := by
        have h1 := PiLp.norm_apply_le (e (Φ.symm (t, w))) j
        have hj_eq : (e (Φ.symm (t, w))) j = t := by
          change (j.insertNth (α := fun _ => ℝ) t w) j = t; simp
        rwa [hj_eq, Real.norm_eq_abs] at h1
      linarith [le_max_left M 1]
    let R := max M 1 + 2
    have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right M 1]
    have hsupp_R : ∀ t : ℝ, t ∉ Icc (-R) R → F (Φ.symm (t, w)) = 0 := by
      intro t ht
      have hgt : max M 1 + 1 < |t| := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; dsimp only [R] at h; linarith
        · rw [abs_of_pos (by linarith)]; dsimp only [R] at h; linarith
      have hev : h1d =ᶠ[𝓝 t] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
          fun s hs => hzero_out s (le_of_lt hs)
      have hd0 : HasDerivAt h1d 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      exact (hderiv t).unique hd0
    have hEq_int' : (∫ t : ℝ, F (Φ.symm (t, w))) = ∫ t in (-R)..R, F (Φ.symm (t, w)) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_R).symm
    change (∫ t : ℝ, F (Φ.symm (t, w))) = 0
    rw [hEq_int']
    have hcont_1d : Continuous (fun t : ℝ => F (Φ.symm (t, w))) := by
      have harg : Continuous (fun t : ℝ => e (Φ.symm (t, w))) := by
        have heq : (fun t : ℝ => e (Φ.symm (t, w))) =
            fun t => e (Φ.symm (0, w)) + t • EuclideanSpace.single j (1 : ℝ) := funext hline
        rw [heq]; fun_prop
      exact ((hg.continuous_fderiv (by norm_num)).comp harg).clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont_1d.intervalIntegrable (-R) R)]
    rw [hzero_out R (by rw [abs_of_pos hR_pos]; dsimp only [R]; linarith),
        hzero_out (-R) (by rw [abs_neg, abs_of_pos hR_pos]; dsimp only [R]; linarith), sub_self]

private lemma s5_hasWeakDerivOn_affine {N : ℕ} (a : AffineMapN N) (U : Set (Euc N)) :
    HasWeakDerivOn a.eval (fun _ => a.A) U := by
  have ha_cont : Continuous a.eval := by
    have : a.eval = fun x => (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => (∑ j : Fin N, a.A i j * x j) + a.b i) := by
      ext x i; simp [AffineMapN.eval, matMulEuc_apply]
    rw [this]
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have hsum : Continuous (fun x : Euc N => ∑ j : Fin N, a.A i j * x j) := by fun_prop
    exact hsum.add continuous_const
  refine ⟨ha_cont.locallyIntegrable.locallyIntegrableOn U,
    fun i j => continuous_const.locallyIntegrable.locallyIntegrableOn U,
    fun φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j => ?_⟩
  let g : Euc N → ℝ := fun x => a.eval x i * φ x
  have hai_cd : ContDiff ℝ 1 (fun x : Euc N => a.eval x i) := by
    have heq : (fun x : Euc N => a.eval x i) = fun x => (∑ j : Fin N, a.A i j * (EuclideanSpace.proj (𝕜 := ℝ) j x)) + a.b i := by
      ext x; simp [AffineMapN.eval, matMulEuc_apply]
    rw [heq]
    exact (ContDiff.sum fun k _ => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).add contDiff_const
  have hg_cd : ContDiff ℝ 1 g := hai_cd.mul (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top))
  have hg_cs : HasCompactSupport g := hφ_cs.mul_left
  have hzero := s5_integral_fderiv_single_eq_zero hg_cd hg_cs j
  have hai_der : ∀ x : Euc N, fderiv ℝ (fun y => a.eval y i) x (EuclideanSpace.single j (1 : ℝ)) = a.A i j := by
    intro x
    let L : Euc N →L[ℝ] ℝ := ∑ k : Fin N, a.A i k • EuclideanSpace.proj (𝕜 := ℝ) k
    have heq : (fun y : Euc N => a.eval y i) = fun y => L y + a.b i := by
      ext y; simp [L, AffineMapN.eval, matMulEuc_apply]
    have hd : HasFDerivAt (fun y : Euc N => a.eval y i) L x := by
      rw [heq]; exact L.hasFDerivAt.add_const (a.b i)
    rw [hd.fderiv]
    simp [L, EuclideanSpace.single]
  have hdg : ∀ x : Euc N, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) =
      a.A i j * φ x + a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
    intro x
    have h1 := (hai_cd.differentiable (by norm_num) x).hasFDerivAt
    have h2 := (hφ_cd.differentiable (by simp) x).hasFDerivAt
    have hprod := h1.mul h2
    have hgeq : g = (fun y => a.eval y i) * φ := rfl
    rw [hgeq, hprod.fderiv]
    change a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1) +
      φ x * fderiv ℝ (fun y => a.eval y i) x (EuclideanSpace.single j 1) = _
    rw [hai_der x]; ring
  simp_rw [hdg] at hzero
  have hint1 : Integrable (fun x => a.A i j * φ x) volume :=
    (continuous_const.mul hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
  have hint2 : Integrable (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) volume := by
    have hc : Continuous (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ha_cont).mul
        (((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          (by norm_num)).clm_apply continuous_const)
    have hcs : HasCompactSupport (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
      refine hφ_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => ?_) (isClosed_tsupport _))
      by_contra hnot
      have hd0 : fderiv ℝ φ x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy =>
            image_eq_zero_of_notMem_tsupport hy)).fderiv
      exact hx (by simp [hd0])
    exact hc.integrable_of_hasCompactSupport hcs
  rw [integral_add hint1 hint2] at hzero
  have hU1 : (∫ x in U, a.A i j * φ x) = ∫ x, a.A i j * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)]
  have hU2 : (∫ x in U, a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
      ∫ x, a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hxnot : x ∉ tsupport φ := fun h => hx (hφ_sub h)
      have hd0 : fderiv ℝ φ x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot) fun y hy =>
            image_eq_zero_of_notMem_tsupport hy)).fderiv
      simp [hd0]
  rw [hU1, hU2]; linarith

private lemma s5_inW12Loc_sub_rigid_smul {N : ℕ} {U : Set (Euc N)} (hU : IsOpen U)
    {u : Euc N → Euc N} (hu : InW12Loc u U) (a : AffineMapN N) (hrigid : a.IsRigid) (c : ℝ) :
    let v : Euc N → Euc N := fun y => c • (u y - a.eval y)
    InW12Loc v U ∧ ∀ᵐ y ∂(volume.restrict U), symGrad v U y = c • symGrad u U y := by
  intro v
  have hspec := Classical.choose_spec hu
  have hGu : HasWeakDerivOn u (weakGrad u U) U := by
    unfold weakGrad; simp only [hu, ↓reduceDIte]; exact hspec.1
  have hGa := s5_hasWeakDerivOn_affine a U
  let Gv : Euc N → Mat N := fun y => c • (weakGrad u U y - a.A)
  have hGv : HasWeakDerivOn v Gv U := by
    refine ⟨(hGu.1.sub hGa.1).smul c, fun i j => ((hGu.2.1 i j).sub (hGa.2.1 i j)).smul c, fun φ hφ i j => ?_⟩
    have hu_int : IntegrableOn (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) U volume := by
      have hloc : IntegrableOn (fun x => u x i) (tsupport φ) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hGu.1.integrableOn_compact_subset hφ.2.2 hφ.2.1)
      have hd_cont : ContinuousOn (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) :=
        ((hφ.1.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          (by norm_num)).clm_apply continuous_const |>.continuousOn
      have hmul : IntegrableOn (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) volume :=
        hloc.smul_continuousOn hd_cont hφ.2.1
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot
        have hd0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy =>
              image_eq_zero_of_notMem_tsupport hy)).fderiv
        exact hx (by simp [hd0])).mp hmul).integrableOn
    have ha_int : IntegrableOn (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) U volume := by
      have hloc : IntegrableOn (fun x => a.eval x i) (tsupport φ) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hGa.1.integrableOn_compact_subset hφ.2.2 hφ.2.1)
      have hd_cont : ContinuousOn (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) :=
        ((hφ.1.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          (by norm_num)).clm_apply continuous_const |>.continuousOn
      have hmul : IntegrableOn (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) volume :=
        hloc.smul_continuousOn hd_cont hφ.2.1
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot
        have hd0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy =>
              image_eq_zero_of_notMem_tsupport hy)).fderiv
        exact hx (by simp [hd0])).mp hmul).integrableOn
    have hGu_int : IntegrableOn (fun x => weakGrad u U x i j * φ x) U volume := by
      have hloc := (hGu.2.1 i j).integrableOn_compact_subset hφ.2.2 hφ.2.1
      have hmul : IntegrableOn (fun x => weakGrad u U x i j * φ x) (tsupport φ) volume :=
        hloc.smul_continuousOn hφ.1.continuous.continuousOn hφ.2.1
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp hmul).integrableOn
    have hGa_int : IntegrableOn (fun x => a.A i j * φ x) U volume := by
      have hloc := (hGa.2.1 i j).integrableOn_compact_subset hφ.2.2 hφ.2.1
      have hmul : IntegrableOn (fun x => a.A i j * φ x) (tsupport φ) volume :=
        hloc.smul_continuousOn hφ.1.continuous.continuousOn hφ.2.1
      exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp hmul).integrableOn
    have hlhs : (∫ x in U, v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        c * ((∫ x in U, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) -
             (∫ x in U, a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1))) := by
      have hfun : (fun x => v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          fun x => c * (u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) -
                        a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
        ext x; simp only [v, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [hfun, integral_const_mul, integral_sub hu_int ha_int]
    have hrhs : (∫ x in U, Gv x i j * φ x) =
        c * ((∫ x in U, weakGrad u U x i j * φ x) - (∫ x in U, a.A i j * φ x)) := by
      have hfun : (fun x => Gv x i j * φ x) =
          fun x => c * (weakGrad u U x i j * φ x - a.A i j * φ x) := by
        ext x; simp only [Gv, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
      rw [hfun, integral_const_mul, integral_sub hGu_int hGa_int]
    rw [hlhs, hrhs, hGu.2.2 φ hφ i j, hGa.2.2 φ hφ i j]; ring
  have hv_w12 : InW12Loc v U := by
    refine ⟨Gv, hGv, fun K hK hKU => ?_⟩
    have hK_u := hspec.2 K hK hKU
    have ha_cont : Continuous a.eval := by
      have : a.eval = fun x => (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => (∑ j : Fin N, a.A i j * x j) + a.b i) := by
        ext x i; simp [AffineMapN.eval, matMulEuc_apply]
      rw [this]
      refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      have hsum : Continuous (fun x : Euc N => ∑ j : Fin N, a.A i j * x j) := by fun_prop
      exact hsum.add continuous_const
    have hK_a : IntegrableOn (fun x => ‖a.eval x‖ ^ 2) K volume :=
      (ha_cont.norm.pow 2).continuousOn.integrableOn_compact hK
    constructor
    · have hmeas : AEStronglyMeasurable (fun x => ‖v x‖ ^ 2) (volume.restrict K) :=
        (((hGu.1.integrableOn_compact_subset hKU hK).aestronglyMeasurable.sub
          ha_cont.aestronglyMeasurable).const_smul c).norm.pow 2
      refine ((hK_u.1.add hK_a).const_mul (2 * c ^ 2)).mono' hmeas (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change ‖v x‖ ^ 2 ≤ 2 * c ^ 2 * (‖u x‖ ^ 2 + ‖a.eval x‖ ^ 2)
      have h1 : ‖v x‖ ^ 2 = c ^ 2 * ‖u x - a.eval x‖ ^ 2 := by simp [v, norm_smul, mul_pow]
      have h2 : ‖u x - a.eval x‖ ^ 2 ≤ 2 * (‖u x‖ ^ 2 + ‖a.eval x‖ ^ 2) := by
        have ht := norm_sub_le (u x) (a.eval x)
        nlinarith [sq_nonneg (‖u x‖ - ‖a.eval x‖), norm_nonneg (u x - a.eval x), norm_nonneg (u x), norm_nonneg (a.eval x)]
      nlinarith [sq_nonneg c]
    · have hG_int : IntegrableOn (fun x => frobNormSq (weakGrad u U x)) K volume := by
        unfold weakGrad; simp only [hu, ↓reduceDIte]; exact hK_u.2
      have hmeas : AEStronglyMeasurable (fun x => frobNormSq (Gv x)) (volume.restrict K) := by
        have heq : (fun x => frobNormSq (Gv x)) = ∑ i : Fin N, ∑ j : Fin N, fun x => Gv x i j * Gv x i j := by
          ext x; simp [frobNormSq, frobInner, Finset.sum_apply]
        rw [heq]
        refine Finset.aestronglyMeasurable_sum _ fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ => ?_
        have h1 : AEStronglyMeasurable (fun x => Gv x i j) (volume.restrict K) :=
          ((hGv.2.1 i j).integrableOn_compact_subset hKU hK).aestronglyMeasurable
        exact h1.mul h1
      refine ((hG_int.add (integrableOn_const (C := frobNormSq a.A) hK.measure_lt_top.ne)).const_mul (2 * c ^ 2)).mono' hmeas
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (s5_frobNormSq_nonneg _)]
      change frobNormSq (Gv x) ≤ 2 * c ^ 2 * (frobNormSq (weakGrad u U x) + frobNormSq a.A)
      dsimp only [Gv]; rw [s5_frobNormSq_smul]
      have htri : frobNormSq (weakGrad u U x - a.A) ≤ 2 * (frobNormSq (weakGrad u U x) + frobNormSq a.A) := by
        unfold frobNormSq frobInner
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.sub_apply]
        nlinarith [sq_nonneg (weakGrad u U x i j + a.A i j)]
      nlinarith [sq_nonneg c]
  refine ⟨hv_w12, ?_⟩
  filter_upwards [s5_weakGrad_eq_ae hU hv_w12 hGv] with y hy
  unfold symGrad; rw [hy]; dsimp only [Gv]
  unfold symPart
  ext i j
  have hskew_ij : a.A i j + a.A j i = 0 := by
    have h := congr_fun (congr_fun hrigid j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  have hcalc : (1 / 2 : ℝ) * (c * (weakGrad u U y i j - a.A i j) + c * (weakGrad u U y j i - a.A j i)) =
      c * ((1 / 2 : ℝ) * (weakGrad u U y i j + weakGrad u U y j i)) - (1 / 2 : ℝ) * c * (a.A i j + a.A j i) := by ring
  rw [hcalc, hskew_ij, mul_zero, sub_zero]

private lemma s5_meanRigidMotion_isRigid {N : ℕ} (u : Euc N → Euc N) (U D : Set (Euc N)) :
    (meanRigidMotion u U D).IsRigid := by
  unfold AffineMapN.IsRigid meanRigidMotion meanSkew
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hfun : (fun x => skewPart (weakGrad u U x) j i) = fun x => -(skewPart (weakGrad u U x) i j) := by
    ext x; unfold skewPart; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]; ring
  rw [hfun, integral_neg]; ring

/-- Affine similarity conjugation of a Griffith almost-minimizer `M` by `T(y) = x₀ + r • R.symm y`. -/
private def s5_affine_sim_griffith {N : ℕ} (hN : 2 ≤ N) {Ω : Set (Euc N)} {CE : ElasticityTensor N}
    {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) {r : ℝ} (hr : 0 < r) :
    let T : Euc N → Euc N := fun y => x₀ + r • R.symm y
    let h' : Gauge :=
      { val := fun ρ => h.val (r * ρ)
        nonneg := fun ρ hρ => h.nonneg (r * ρ) (mul_pos hr hρ)
        mono := fun s t hs hst => h.mono (r * s) (r * t) (mul_pos hr hs) (mul_le_mul_of_nonneg_left hst (le_of_lt hr))
        tendsto_zero := h.tendsto_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Continuous (fun ρ : ℝ => r * ρ) := continuous_const.mul continuous_id
            simpa [mul_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ρ hρ => mul_pos hr hρ)) }
    GriffithAlmostMinimizer (T ⁻¹' Ω) (s5_rotElasticityTensor CE R) h' := by
  intro T h'
  let Tinv : Euc N → Euc N := fun z => r⁻¹ • R (z - x₀)
  have hT_inv : ∀ y, Tinv (T y) = y := fun y => by
    dsimp only [T, Tinv]
    rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
  have hinv_T : ∀ z, T (Tinv z) = z := fun z => by
    dsimp only [T, Tinv]
    rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]
  have hT_cont : Continuous T := by dsimp only [T]; fun_prop
  have hTinv_cont : Continuous Tinv := by dsimp only [Tinv]; fun_prop
  have hT_inj : Function.Injective T := Function.LeftInverse.injective hT_inv
  have hT_surj : Function.Surjective T := Function.RightInverse.surjective hinv_T
  let hT_homeo : Euc N ≃ₜ Euc N := ⟨⟨T, Tinv, hT_inv, hinv_T⟩, hT_cont, hTinv_cont⟩
  have hT_ball : ∀ (y : Euc N) (ρ : ℝ), T '' Metric.ball y ρ = Metric.ball (T y) (r * ρ) := by
    intro y ρ; ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hdiff : T w - T y = r • R.symm (w - y) := by dsimp only [T]; rw [map_sub, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]
      exact mul_lt_mul_of_pos_left hw hr
    · intro hz
      refine ⟨Tinv z, ?_, hinv_T z⟩
      have hdiff : Tinv z - y = r⁻¹ • R (z - T y) := by
        conv_lhs => rw [← hT_inv y]
        dsimp only [Tinv]; rw [← smul_sub, ← map_sub]
        have hsub : z - x₀ - (T y - x₀) = z - T y := by abel
        rw [hsub]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), R.norm_map, inv_mul_lt_iff₀ hr]
      exact hz
  have hT_cball : ∀ (y : Euc N) (ρ : ℝ), T '' Metric.closedBall y ρ = Metric.closedBall (T y) (r * ρ) := by
    intro y ρ; ext z; simp only [mem_image, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hdiff : T w - T y = r • R.symm (w - y) := by dsimp only [T]; rw [map_sub, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]
      exact mul_le_mul_of_nonneg_left hw (le_of_lt hr)
    · intro hz
      refine ⟨Tinv z, ?_, hinv_T z⟩
      have hdiff : Tinv z - y = r⁻¹ • R (z - T y) := by
        conv_lhs => rw [← hT_inv y]
        dsimp only [Tinv]; rw [← smul_sub, ← map_sub]
        have hsub : z - x₀ - (T y - x₀) = z - T y := by abel
        rw [hsub]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), R.norm_map, inv_mul_le_iff₀ hr]
      exact hz
  have hΩK_open : IsOpen (Ω \ M.K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    have heq : Ω \ M.K = Ω \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact M.hΩ_open.sdiff hF_cl
  have hpre_diff : T ⁻¹' Ω \ T ⁻¹' M.K = T ⁻¹' (Ω \ M.K) := rfl
  have hw12 := s5_inW12Loc_affine_sim R x₀ hr (Real.sqrt r)⁻¹ hΩK_open M.hu_w12
  refine
    { u := fun y => (Real.sqrt r)⁻¹ • R (M.u (T y))
      K := T ⁻¹' M.K
      hK_closed := by
        obtain ⟨hKΩ, F, hF_cl, hKF⟩ := M.hK_closed
        exact ⟨preimage_mono hKΩ, T ⁻¹' F, hF_cl.preimage hT_cont, by rw [hKF, preimage_inter]⟩
      hu_w12 := hw12.1
      hΩ_open := M.hΩ_open.preimage hT_cont
      hK_coral := fun y hy ρ hρ => by
        have himg : T '' (T ⁻¹' M.K ∩ Metric.ball y ρ) = M.K ∩ Metric.ball (T y) (r * ρ) := by
          rw [Set.image_inter hT_inj, Set.image_preimage_eq M.K hT_surj, hT_ball]
        have hH : hausdorffEuc (N - 1) (T '' (T ⁻¹' M.K ∩ Metric.ball y ρ)) =
            ENNReal.ofReal (r ^ (N - 1)) * hausdorffEuc (N - 1) (T ⁻¹' M.K ∩ Metric.ball y ρ) :=
          s5_hausdorffEuc_affine_sim hN R x₀ hr (T ⁻¹' M.K ∩ Metric.ball y ρ)
        rw [himg] at hH
        have hpos := M.hK_coral (T y) hy (r * ρ) (mul_pos hr hρ)
        rw [hH] at hpos
        by_contra h0; push Not at h0
        have hzero : hausdorffEuc (N - 1) (T ⁻¹' M.K ∩ Metric.ball y ρ) = 0 := le_antisymm h0 bot_le
        rw [hzero, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      hloc_fin := fun U hU hclU hcpctU => by
        have hTU_open : IsOpen (T '' U) := hT_homeo.isOpenMap U hU
        have hTU_cl : closure (T '' U) = T '' closure U := (hT_homeo.image_closure U).symm
        have hTU_sub : closure (T '' U) ⊆ Ω := by
          rw [hTU_cl]; rintro _ ⟨y, hy, rfl⟩; exact hclU hy
        have hTU_cpct : IsCompact (closure (T '' U)) := by rw [hTU_cl]; exact hcpctU.image hT_cont
        have hloc := M.hloc_fin (T '' U) hTU_open hTU_sub hTU_cpct
        have hMK_meas : MeasurableSet M.K := by
          obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
          rw [hKF]; exact hF_cl.measurableSet.inter M.hΩ_open.measurableSet
        have hUK_meas : MeasurableSet (U \ T ⁻¹' M.K) :=
          hU.measurableSet.diff (hMK_meas.preimage hT_cont.measurable)
        have himg_diff : T '' (U \ T ⁻¹' M.K) = T '' U \ M.K := by
          ext z; simp only [mem_image, Set.mem_sdiff, mem_preimage]
          constructor
          · rintro ⟨y, ⟨hyU, hyK⟩, rfl⟩; exact ⟨⟨y, hyU, rfl⟩, hyK⟩
          · rintro ⟨⟨y, hyU, rfl⟩, hyK⟩; exact ⟨y, ⟨hyU, hyK⟩, rfl⟩
        have himg_inter : T '' (T ⁻¹' M.K ∩ U) = M.K ∩ T '' U := by
          rw [Set.image_inter hT_inj, Set.image_preimage_eq M.K hT_surj]
        constructor
        · have hpull : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) (T y))) (U \ T ⁻¹' M.K) volume :=
            (s5_integrableOn_affine_sim R x₀ hr hUK_meas).mp (by rw [himg_diff]; exact hloc.1)
          have hae : ∀ᵐ y ∂(volume.restrict (U \ T ⁻¹' M.K)),
              frobNormSq (symGrad (fun y => (Real.sqrt r)⁻¹ • R (M.u (T y))) (T ⁻¹' Ω \ T ⁻¹' M.K) y) =
              r * frobNormSq (symGrad M.u (Ω \ M.K) (T y)) := by
            have hsub_dom : U \ T ⁻¹' M.K ⊆ T ⁻¹' (Ω \ M.K) := fun y ⟨hyU, hyK⟩ =>
              ⟨hclU (subset_closure hyU), hyK⟩
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_dom hw12.2] with y hy
            unfold symGrad
            have hy' : weakGrad (fun y => (Real.sqrt r)⁻¹ • R (M.u (T y))) (T ⁻¹' Ω \ T ⁻¹' M.K) y =
                ((Real.sqrt r)⁻¹ * r) • (s5_matOfIso R * weakGrad M.u (Ω \ M.K) (T y) * (s5_matOfIso R)ᵀ) := hy
            rw [hy']
            have hsym_smul : ∀ (a : ℝ) (A : Mat N), symPart (a • A) = a • symPart A := fun a A => by
              ext p q; simp [symPart]; ring
            rw [hsym_smul, s5_symPart_conj, s5_frobNormSq_smul, s5_frobNormSq_conj R]
            have hcoeff : ((Real.sqrt r)⁻¹ * r) ^ 2 = r := by
              rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hr)]; field_simp [ne_of_gt hr]
            rw [hcoeff]
          exact (hpull.const_mul r).congr (by filter_upwards [hae] with y hy; exact hy.symm)
        · have hH : hausdorffEuc (N - 1) (T '' (T ⁻¹' M.K ∩ U)) =
              ENNReal.ofReal (r ^ (N - 1)) * hausdorffEuc (N - 1) (T ⁻¹' M.K ∩ U) :=
            s5_hausdorffEuc_affine_sim hN R x₀ hr (T ⁻¹' M.K ∩ U)
          rw [himg_inter] at hH
          have hfin := hloc.2; rw [hH] at hfin
          by_contra htop
          have htop' : hausdorffEuc (N - 1) (T ⁻¹' M.K ∩ U) = ⊤ := top_le_iff.mp (not_lt.mp htop)
          rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'] at hfin
          exact lt_irrefl ⊤ hfin
      halmost_min := fun y ρ hρ hcb comp hcomp_K hcomp_u hcomp_int hcomp_H => by
        -- Push competitor comp forward to Ω via Tinv!
        let L : Set (Euc N) := T '' comp.K
        let v : Euc N → Euc N := fun z => (Real.sqrt r) • R.symm (comp.u (Tinv z))
        have hcomp_dom_open : IsOpen (T ⁻¹' Ω \ comp.K) := by
          obtain ⟨_, F, hF_cl, hKF⟩ := comp.hK_closed
          have heq : T ⁻¹' Ω \ comp.K = T ⁻¹' Ω \ F := by ext w; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
          rw [heq]; exact (M.hΩ_open.preimage hT_cont).sdiff hF_cl
        have hL_closed : IsRelClosedIn L Ω := by
          obtain ⟨hKsub, F, hF_cl, hKF⟩ := comp.hK_closed
          refine ⟨by rintro _ ⟨w, hw, rfl⟩; exact hKsub hw, T '' F, hT_homeo.isClosedMap F hF_cl, ?_⟩
          dsimp only [L]; rw [hKF, Set.image_inter hT_inj, Set.image_preimage_eq Ω hT_surj]
        have hTinv_dom : (fun z => Tinv z) ⁻¹' (T ⁻¹' Ω \ comp.K) = Ω \ L := by
          ext z; simp only [mem_preimage, Set.mem_sdiff, L, mem_image]
          constructor
          · rintro ⟨hzΩ, hzK⟩
            refine ⟨by rwa [hinv_T] at hzΩ, ?_⟩
            rintro ⟨w, hw, rfl⟩; rw [hT_inv] at hzK; exact hzK hw
          · rintro ⟨hzΩ, hzL⟩
            refine ⟨by rwa [hinv_T], fun hw => hzL ⟨Tinv z, hw, hinv_T z⟩⟩
        have hv_w12_raw := s5_inW12Loc_affine_sim R.symm (-(r⁻¹ • R x₀)) (inv_pos.mpr hr)
          (Real.sqrt r) hcomp_dom_open comp.hu_w12
        have hTinv_eq : (fun z => -(r⁻¹ • R x₀) + r⁻¹ • R.symm.symm z) = Tinv := funext fun z => by
          dsimp only [Tinv]; rw [LinearIsometryEquiv.symm_symm, map_sub, smul_sub]; abel
        have hv_fun_eq : (fun z => Real.sqrt r • R.symm (comp.u (-(r⁻¹ • R x₀) + r⁻¹ • R.symm.symm z))) = v := by
          ext z i; dsimp only [v]; rw [congr_fun hTinv_eq z]
        have hv_w12 : InW12Loc v (Ω \ L) := by
          have h1 := hv_w12_raw.1
          dsimp only at h1
          rw [hv_fun_eq, hTinv_eq, hTinv_dom] at h1
          exact h1
        let compM : AdmissiblePair Ω := ⟨v, L, hL_closed, hv_w12⟩
        have hK_out : L \ Metric.ball (T y) (r * ρ) = M.K \ Metric.ball (T y) (r * ρ) := by
          rw [← hT_ball, ← Set.image_sdiff hT_inj, hcomp_K, Set.image_sdiff hT_inj,
              Set.image_preimage_eq M.K hT_surj]
        have hMK_meas : MeasurableSet M.K := by
          obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
          rw [hKF]; exact hF_cl.measurableSet.inter M.hΩ_open.measurableSet
        have hcompK_meas : MeasurableSet comp.K := by
          obtain ⟨_, F, hF_cl, hKF⟩ := comp.hK_closed
          rw [hKF]; exact hF_cl.measurableSet.inter (M.hΩ_open.preimage hT_cont).measurableSet
        have hu_out : ∀ᵐ z ∂(volume.restrict (Ω \ (M.K ∪ Metric.ball (T y) (r * ρ)))), v z = M.u z := by
          have hS_meas : MeasurableSet (T ⁻¹' Ω \ (T ⁻¹' M.K ∪ Metric.ball y ρ)) :=
            (M.hΩ_open.preimage hT_cont).measurableSet.diff
              ((hMK_meas.preimage hT_cont.measurable).union measurableSet_ball)
          have himg_out : T '' (T ⁻¹' Ω \ (T ⁻¹' M.K ∪ Metric.ball y ρ)) =
              Ω \ (M.K ∪ Metric.ball (T y) (r * ρ)) := by
            rw [Set.image_sdiff hT_inj, Set.image_union, Set.image_preimage_eq Ω hT_surj,
                Set.image_preimage_eq M.K hT_surj, hT_ball]
          have hT_me : MeasurableEmbedding T := hT_homeo.measurableEmbedding
          have hnull_map : ∀ {A : Set (Euc N)}, volume A = 0 → volume (T '' A) = 0 := fun {A} hA => by
            have htm := measure_toMeasurable (μ := volume) A
            rw [hA] at htm
            have hvol : volume (T '' toMeasurable volume A) =
                ENNReal.ofReal (r ^ N) * volume (toMeasurable volume A) :=
              s5_volume_affine_sim R x₀ hr (measurableSet_toMeasurable volume A)
            rw [htm, mul_zero] at hvol
            exact measure_mono_null (Set.image_mono (subset_toMeasurable volume A)) hvol
          rw [ae_iff] at hcomp_u ⊢
          have hsub : { z | z ∉ Ω \ (M.K ∪ Metric.ball (T y) (r * ρ)) ∨ v z = M.u z }ᶜ ⊆
              T '' { w | w ∉ T ⁻¹' Ω \ (T ⁻¹' M.K ∪ Metric.ball y ρ) ∨
                comp.u w = (Real.sqrt r)⁻¹ • R (M.u (T w)) }ᶜ := by
            intro z hz
            simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hz
            refine ⟨Tinv z, ?_, hinv_T z⟩
            simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_not]
            refine ⟨?_, fun heq => hz.2 ?_⟩
            · rw [← himg_out] at hz
              obtain ⟨w, hw, hwz⟩ := hz.1
              rw [← hwz, hT_inv]; exact hw
            · dsimp only [v]
              rw [heq, map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hr)),
                  one_smul, hinv_T]
          have h0 : volume { w | w ∉ T ⁻¹' Ω \ (T ⁻¹' M.K ∪ Metric.ball y ρ) ∨
              comp.u w = (Real.sqrt r)⁻¹ • R (M.u (T w)) }ᶜ = 0 := by
            rw [Measure.restrict_apply' hS_meas] at hcomp_u
            have h1 : { w | ¬ comp.u w = (Real.sqrt r)⁻¹ • R (M.u (T w)) } ∩
                (T ⁻¹' Ω \ (T ⁻¹' M.K ∪ Metric.ball y ρ)) =
                { w | w ∉ T ⁻¹' Ω \ (T ⁻¹' M.K ∪ Metric.ball y ρ) ∨
                  comp.u w = (Real.sqrt r)⁻¹ • R (M.u (T w)) }ᶜ := by ext w; simp; tauto
            rwa [h1] at hcomp_u
          rw [Measure.restrict_apply' (by rw [← himg_out]; exact hT_me.measurableSet_image.mpr hS_meas)]
          have h2 : { z | ¬ v z = M.u z } ∩ (Ω \ (M.K ∪ Metric.ball (T y) (r * ρ))) =
              { z | z ∉ Ω \ (M.K ∪ Metric.ball (T y) (r * ρ)) ∨ v z = M.u z }ᶜ := by ext z; simp; tauto
          rw [h2]; exact measure_mono_null hsub (hnull_map h0)
        -- Relation between elastic densities on B(T y, r*ρ) \ L and B(y, ρ) \ comp.K
        have hBL_meas : MeasurableSet (Metric.ball y ρ \ comp.K) :=
          measurableSet_ball.diff hcompK_meas
        have hBK_meas : MeasurableSet (Metric.ball y ρ \ T ⁻¹' M.K) :=
          measurableSet_ball.diff (hMK_meas.preimage hT_cont.measurable)
        have himg_BL : T '' (Metric.ball y ρ \ comp.K) = Metric.ball (T y) (r * ρ) \ L := by
          rw [Set.image_sdiff hT_inj, hT_ball]
        have himg_BK : T '' (Metric.ball y ρ \ T ⁻¹' M.K) = Metric.ball (T y) (r * ρ) \ M.K := by
          rw [Set.image_sdiff hT_inj, hT_ball, Set.image_preimage_eq M.K hT_surj]
        have hcomp_grad_ae : ∀ᵐ w ∂(volume.restrict (Metric.ball y ρ \ comp.K)),
            symGrad v (Ω \ L) (T w) =
              ((Real.sqrt r) * r⁻¹) • ((s5_matOfIso R)ᵀ * symGrad comp.u (T ⁻¹' Ω \ comp.K) w * (s5_matOfIso R)) := by
          have hsub_dom : Metric.ball (T y) (r * ρ) \ L ⊆ Ω \ L :=
            Set.sdiff_subset_sdiff_left (by
              rw [← hT_ball]; rintro _ ⟨w, hw, rfl⟩; exact hcb (Metric.ball_subset_closedBall hw))
          have hae_raw : ∀ᵐ z ∂(volume.restrict (Ω \ L)),
              weakGrad v (Ω \ L) z =
                (Real.sqrt r * r⁻¹) • (s5_matOfIso R.symm * weakGrad comp.u (T ⁻¹' Ω \ comp.K) (Tinv z) * (s5_matOfIso R.symm)ᵀ) := by
            have h2 := hv_w12_raw.2
            dsimp only at h2
            rw [hv_fun_eq, hTinv_eq, hTinv_dom] at h2
            filter_upwards [h2] with z hz
            rwa [congr_fun hTinv_eq z] at hz
          have hae_z := ae_restrict_of_ae_restrict_of_subset hsub_dom hae_raw
          rw [ae_restrict_iff' (by rw [← himg_BL]; exact hT_homeo.measurableEmbedding.measurableSet_image.mpr hBL_meas)] at hae_z
          rw [ae_restrict_iff' hBL_meas]
          have hpre_null : ∀ {A : Set (Euc N)}, volume A = 0 → volume (T ⁻¹' A) = 0 := fun {A} hA => by
            have htm := measure_toMeasurable (μ := volume) A; rw [hA] at htm
            have hvol : volume (T '' (T ⁻¹' toMeasurable volume A)) =
                ENNReal.ofReal (r ^ N) * volume (T ⁻¹' toMeasurable volume A) :=
              s5_volume_affine_sim R x₀ hr ((measurableSet_toMeasurable volume A).preimage hT_cont.measurable)
            rw [Set.image_preimage_eq _ hT_surj, htm] at hvol
            have h0 : volume (T ⁻¹' toMeasurable volume A) = 0 := by
              by_contra hnz
              have hpos : 0 < ENNReal.ofReal (r ^ N) * volume (T ⁻¹' toMeasurable volume A) :=
                ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr N)).ne' hnz
              rw [← hvol] at hpos; exact lt_irrefl 0 hpos
            exact measure_mono_null (preimage_mono (subset_toMeasurable volume A)) h0
          have hbad : volume { z | ¬ (z ∈ Metric.ball (T y) (r * ρ) \ L →
              weakGrad v (Ω \ L) z =
                (Real.sqrt r * r⁻¹) • (s5_matOfIso R.symm * weakGrad comp.u (T ⁻¹' Ω \ comp.K) (Tinv z) * (s5_matOfIso R.symm)ᵀ)) } = 0 := by
            simpa only [ae_iff] using hae_z
          have hbad_w := hpre_null hbad
          rw [ae_iff]
          refine measure_mono_null (fun w hw => ?_) hbad_w
          simp only [mem_preimage, mem_ofPred_eq]
          intro hgood
          apply hw; intro hwS
          have hgood' := hgood (by rw [← himg_BL]; exact ⟨w, hwS, rfl⟩)
          rw [hT_inv] at hgood'
          unfold symGrad; rw [hgood']
          have hsym_smul : ∀ (a : ℝ) (A : Mat N), symPart (a • A) = a • symPart A := fun a A => by
            ext p q; simp [symPart]; ring
          rw [hsym_smul, s5_symPart_conj]
          have heqQ : s5_matOfIso R.symm = (s5_matOfIso R)ᵀ := by
            ext p q; exact (s5_matOfIso_transpose_apply R p q).symm
          rw [heqQ, Matrix.transpose_transpose]
        have hcompM_int : IntegrableOn (fun z => frobNormSq (symGrad v (Ω \ L) z)) (Metric.ball (T y) (r * ρ) \ L) volume := by
          rw [← himg_BL]
          refine (s5_integrableOn_affine_sim R x₀ hr hBL_meas).mpr ?_
          have hae : ∀ᵐ w ∂(volume.restrict (Metric.ball y ρ \ comp.K)),
              frobNormSq (symGrad v (Ω \ L) (T w)) =
                r⁻¹ * frobNormSq (symGrad comp.u (T ⁻¹' Ω \ comp.K) w) := by
            filter_upwards [hcomp_grad_ae] with w hw
            rw [hw, s5_frobNormSq_smul]
            have heqQ : (s5_matOfIso R)ᵀ * symGrad comp.u (T ⁻¹' Ω \ comp.K) w * s5_matOfIso R =
                s5_matOfIso R.symm * symGrad comp.u (T ⁻¹' Ω \ comp.K) w * (s5_matOfIso R.symm)ᵀ := by
              have hQ : s5_matOfIso R.symm = (s5_matOfIso R)ᵀ := by
                ext p q; exact (s5_matOfIso_transpose_apply R p q).symm
              rw [hQ, Matrix.transpose_transpose]
            rw [heqQ, s5_frobNormSq_conj R.symm]
            have hcoeff : (Real.sqrt r * r⁻¹) ^ 2 = r⁻¹ := by
              rw [mul_pow, Real.sq_sqrt (le_of_lt hr)]; field_simp [ne_of_gt hr]
            rw [hcoeff]
          exact (hcomp_int.const_mul r⁻¹).congr (by filter_upwards [hae] with w hw; exact hw.symm)
        have hcompM_H : hausdorffEuc (N - 1) (L ∩ Metric.ball (T y) (r * ρ)) < ⊤ := by
          have himg : T '' (comp.K ∩ Metric.ball y ρ) = L ∩ Metric.ball (T y) (r * ρ) := by
            rw [Set.image_inter hT_inj, hT_ball]
          rw [← himg, s5_hausdorffEuc_affine_sim hN R x₀ hr]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcomp_H
        have hcb_M : Metric.closedBall (T y) (r * ρ) ⊆ Ω := by
          rw [← hT_cball]; rintro _ ⟨w, hw, rfl⟩; exact hcb hw
        have hmin := M.halmost_min (T y) (r * ρ) (mul_pos hr hρ) hcb_M compM hK_out hu_out hcompM_int hcompM_H
        -- Express both sides of hmin as r^(N-1) times the rescaled quantities!
        have hlhs_el : (∫ z in Metric.ball (T y) (r * ρ) \ M.K, elasticDensity CE M.u (Ω \ M.K) z) =
            r ^ (N - 1) * ∫ w in Metric.ball y ρ \ T ⁻¹' M.K,
              elasticDensity (s5_rotElasticityTensor CE R) (fun w => (Real.sqrt r)⁻¹ • R (M.u (T w)))
                (T ⁻¹' Ω \ T ⁻¹' M.K) w := by
          rw [← himg_BK, s5_setIntegral_affine_sim R x₀ hr hBK_meas, smul_eq_mul]
          have hsub_dom : Metric.ball y ρ \ T ⁻¹' M.K ⊆ T ⁻¹' (Ω \ M.K) := fun w ⟨hwB, hwK⟩ =>
            ⟨hcb (Metric.ball_subset_closedBall hwB), hwK⟩
          have hae : ∀ᵐ w ∂(volume.restrict (Metric.ball y ρ \ T ⁻¹' M.K)),
              elasticDensity (s5_rotElasticityTensor CE R) (fun w => (Real.sqrt r)⁻¹ • R (M.u (T w)))
                (T ⁻¹' Ω \ T ⁻¹' M.K) w = r * elasticDensity CE M.u (Ω \ M.K) (T w) := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_dom hw12.2] with w hw
            unfold elasticDensity symGrad
            have hw' : weakGrad (fun w => (Real.sqrt r)⁻¹ • R (M.u (T w))) (T ⁻¹' Ω \ T ⁻¹' M.K) w =
                ((Real.sqrt r)⁻¹ * r) • (s5_matOfIso R * weakGrad M.u (Ω \ M.K) (T w) * (s5_matOfIso R)ᵀ) := hw
            rw [hw']
            have hsym_smul : ∀ (a : ℝ) (A : Mat N), symPart (a • A) = a • symPart A := fun a A => by
              ext p q; simp [symPart]; ring
            rw [hsym_smul, s5_symPart_conj]
            set Q := s5_matOfIso R
            set S := symPart (weakGrad M.u (Ω \ M.K) (T w))
            set α := (Real.sqrt r)⁻¹ * r
            have hQSQ : Qᵀ * (α • (Q * S * Qᵀ)) * Q = α • S := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
              congr 1
              calc Qᵀ * (Q * S * Qᵀ) * Q = (Qᵀ * Q) * S * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
                _ = 1 * S * 1 := by rw [s5_matOfIso_transpose_mul R]
                _ = S := by simp
            change frobInner (Q * CE.toLinearMap (Qᵀ * (α • (Q * S * Qᵀ)) * Q) * Qᵀ) (α • (Q * S * Qᵀ)) =
              r * frobInner (CE.toLinearMap S) S
            rw [hQSQ, map_smul, Matrix.mul_smul, Matrix.smul_mul]
            have hsmul_frob : ∀ (c : ℝ) (A B : Mat N), frobInner (c • A) (c • B) = c ^ 2 * frobInner A B := by
              intro c A B; unfold frobInner; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            rw [hsmul_frob, s5_frobInner_conj R]
            have hα2 : α ^ 2 = r := by
              dsimp only [α]; rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hr)]; field_simp [ne_of_gt hr]
            rw [hα2]
          rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc]
          have hpow : r ^ (N - 1) * r = r ^ N := by
            conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
          rw [hpow]
        have hrhs_el : (∫ z in Metric.ball (T y) (r * ρ) \ L, elasticDensity CE v (Ω \ L) z) =
            r ^ (N - 1) * ∫ w in Metric.ball y ρ \ comp.K,
              elasticDensity (s5_rotElasticityTensor CE R) comp.u (T ⁻¹' Ω \ comp.K) w := by
          rw [← himg_BL, s5_setIntegral_affine_sim R x₀ hr hBL_meas, smul_eq_mul]
          have hae : ∀ᵐ w ∂(volume.restrict (Metric.ball y ρ \ comp.K)),
              elasticDensity CE v (Ω \ L) (T w) =
                r⁻¹ * elasticDensity (s5_rotElasticityTensor CE R) comp.u (T ⁻¹' Ω \ comp.K) w := by
            filter_upwards [hcomp_grad_ae] with w hw
            unfold elasticDensity
            rw [hw]
            set Q := s5_matOfIso R
            set S := symGrad comp.u (T ⁻¹' Ω \ comp.K) w
            set β := Real.sqrt r * r⁻¹
            change frobInner (CE.toLinearMap (β • (Qᵀ * S * Q))) (β • (Qᵀ * S * Q)) =
              r⁻¹ * frobInner (Q * CE.toLinearMap (Qᵀ * S * Q) * Qᵀ) S
            rw [map_smul]
            have hsmul_frob : ∀ (c : ℝ) (A B : Mat N), frobInner (c • A) (c • B) = c ^ 2 * frobInner A B := by
              intro c A B; unfold frobInner; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            rw [hsmul_frob]
            have hβ2 : β ^ 2 = r⁻¹ := by
              dsimp only [β]; rw [mul_pow, Real.sq_sqrt (le_of_lt hr)]; field_simp [ne_of_gt hr]
            have hS : Q * (Qᵀ * S * Q) * Qᵀ = S := by
              calc Q * (Qᵀ * S * Q) * Qᵀ = (Q * Qᵀ) * S * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
                _ = 1 * S * 1 := by rw [s5_matOfIso_mul_transpose R]
                _ = S := by simp
            have hfi : frobInner (Q * CE.toLinearMap (Qᵀ * S * Q) * Qᵀ) S =
                frobInner (CE.toLinearMap (Qᵀ * S * Q)) (Qᵀ * S * Q) := by
              conv_lhs => arg 2; rw [← hS]
              exact s5_frobInner_conj R _ _
            rw [hfi, hβ2]
          rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc]
          have hpow : r ^ N * r⁻¹ = r ^ (N - 1) := by
            conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
            field_simp [ne_of_gt hr]
          rw [hpow]
        have hlhs_H : (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (T y) (r * ρ))).toReal =
            r ^ (N - 1) * (hausdorffEuc (N - 1) (T ⁻¹' M.K ∩ Metric.ball y ρ)).toReal := by
          have himg : T '' (T ⁻¹' M.K ∩ Metric.ball y ρ) = M.K ∩ Metric.ball (T y) (r * ρ) := by
            rw [Set.image_inter hT_inj, Set.image_preimage_eq M.K hT_surj, hT_ball]
          rw [← himg, s5_hausdorffEuc_affine_sim hN R x₀ hr, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]
        have hrhs_H : (hausdorffEuc (N - 1) (L ∩ Metric.ball (T y) (r * ρ))).toReal =
            r ^ (N - 1) * (hausdorffEuc (N - 1) (comp.K ∩ Metric.ball y ρ)).toReal := by
          have himg : T '' (comp.K ∩ Metric.ball y ρ) = L ∩ Metric.ball (T y) (r * ρ) := by
            rw [Set.image_inter hT_inj, hT_ball]
          rw [← himg, s5_hausdorffEuc_affine_sim hN R x₀ hr, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]
        have hgauge : h.val (r * ρ) * (r * ρ) ^ (N - 1) = r ^ (N - 1) * (h'.val ρ * ρ ^ (N - 1)) := by
          dsimp only [h']; rw [mul_pow]; ring
        rw [hlhs_el, hrhs_el, hlhs_H, hrhs_H, hgauge] at hmin
        have hpow_pos : 0 < r ^ (N - 1) := pow_pos hr _
        nlinarith }

/-- Opaque existential wrapper around `s5_affine_sim_griffith` to prevent `whnf` from unfolding
the large proof fields inside `GriffithAlmostMinimizer`. -/
private lemma s5_exists_affine_sim_griffith {N : ℕ} (hN : 2 ≤ N)
    {Ω : Set (Euc N)} {CE : ElasticityTensor N} {h : Gauge}
    (M : GriffithAlmostMinimizer Ω CE h)
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) {r : ℝ} (hr : 0 < r) :
    let T : Euc N → Euc N := fun y => x₀ + r • R.symm y
    let h' : Gauge :=
      { val := fun ρ => h.val (r * ρ)
        nonneg := fun ρ hρ => h.nonneg (r * ρ) (mul_pos hr hρ)
        mono := fun s t hs hst => h.mono (r * s) (r * t) (mul_pos hr hs) (mul_le_mul_of_nonneg_left hst (le_of_lt hr))
        tendsto_zero := h.tendsto_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Continuous (fun ρ : ℝ => r * ρ) := continuous_const.mul continuous_id
            simpa [mul_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ρ hρ => mul_pos hr hρ)) }
    ∃ M' : GriffithAlmostMinimizer (T ⁻¹' Ω) (s5_rotElasticityTensor CE R) h',
      M'.K = T ⁻¹' M.K ∧ M'.u = fun y => (Real.sqrt r)⁻¹ • R (M.u (T y)) :=
  ⟨s5_affine_sim_griffith hN M R x₀ hr, rfl, rfl⟩

/-! ### Section C: Open-Cover Gluing, Nitsche Reflection in `W^{1,2}_{loc}`, and Step 2 Competitor -/

/-- Gluing `InW12Loc` across two open sets `U₁, U₂ ⊆ ℝ^N`. -/
private lemma s5_inW12Loc_union_open {N : ℕ} {U₁ U₂ : Set (Euc N)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u : Euc N → Euc N} (hu₁ : InW12Loc u U₁) (hu₂ : InW12Loc u U₂) :
    InW12Loc u (U₁ ∪ U₂) ∧
    (∀ᵐ x ∂(volume.restrict U₁), weakGrad u (U₁ ∪ U₂) x = weakGrad u U₁ x) ∧
    (∀ᵐ x ∂(volume.restrict U₂), weakGrad u (U₁ ∪ U₂) x = weakGrad u U₂ x) := by
  have hspec₁ := Classical.choose_spec hu₁
  have hspec₂ := Classical.choose_spec hu₂
  have hG₁ : HasWeakDerivOn u (weakGrad u U₁) U₁ := by
    unfold weakGrad; simp only [hu₁, ↓reduceDIte]; exact hspec₁.1
  have hG₂ : HasWeakDerivOn u (weakGrad u U₂) U₂ := by
    unfold weakGrad; simp only [hu₂, ↓reduceDIte]; exact hspec₂.1
  let G : Euc N → Mat N := fun x => if x ∈ U₁ then weakGrad u U₁ x else weakGrad u U₂ x
  -- On U₁ ∩ U₂, weakGrad u U₁ =ᵐ weakGrad u U₂
  have hagree : ∀ᵐ x ∂(volume.restrict (U₁ ∩ U₂)), weakGrad u U₁ x = weakGrad u U₂ x := by
    have h1 := (s5_inW12Loc_mono_open hU₁ (hU₁.inter hU₂) inter_subset_left hu₁).2
    have h2 := (s5_inW12Loc_mono_open hU₂ (hU₁.inter hU₂) inter_subset_right hu₂).2
    filter_upwards [h1, h2] with x hx1 hx2; rw [← hx1, hx2]
  have hG_eq_U₂ : ∀ᵐ x ∂(volume.restrict U₂), G x = weakGrad u U₂ x := by
    rw [ae_restrict_iff' hU₂.measurableSet]
    rw [ae_restrict_iff' (hU₁.inter hU₂).measurableSet] at hagree
    filter_upwards [hagree] with x hx hxU₂
    dsimp only [G]
    by_cases hxU₁ : x ∈ U₁
    · simp only [hxU₁, ↓reduceIte]; exact hx ⟨hxU₁, hxU₂⟩
    · simp only [hxU₁, ↓reduceIte]
  have hG_U₁ : HasWeakDerivOn u G U₁ := by
    refine ⟨hG₁.1, fun i j => ?_, fun φ hφ i j => ?_⟩
    · exact (hG₁.2.1 i j).congr
        (ae_restrict_of_forall_mem hU₁.measurableSet fun x hx => by dsimp only [G]; simp only [hx, ↓reduceIte])
    · have heq : (∫ x in U₁, G x i j * φ x) = ∫ x in U₁, weakGrad u U₁ x i j * φ x :=
        setIntegral_congr_fun hU₁.measurableSet fun x hx => by dsimp only [G]; simp only [hx, ↓reduceIte]
      rw [heq]; exact hG₁.2.2 φ hφ i j
  have hG_U₂ : HasWeakDerivOn u G U₂ := by
    refine ⟨hG₂.1, fun i j => ?_, fun φ hφ i j => ?_⟩
    · exact (hG₂.2.1 i j).congr (by filter_upwards [hG_eq_U₂] with x hx; rw [hx])
    · have heq : (∫ x in U₂, G x i j * φ x) = ∫ x in U₂, weakGrad u U₂ x i j * φ x :=
        integral_congr_ae (by filter_upwards [hG_eq_U₂] with x hx; rw [hx])
      rw [heq]; exact hG₂.2.2 φ hφ i j
  -- Helper: any compact K ⊆ U₁ ∪ U₂ splits as K ⊆ K₁ ∪ K₂ with K₁ ⊆ U₁, K₂ ⊆ U₂ compact!
  have hcpct_split : ∀ K : Set (Euc N), IsCompact K → K ⊆ U₁ ∪ U₂ →
      ∃ K₁ K₂ : Set (Euc N), IsCompact K₁ ∧ K₁ ⊆ U₁ ∧ IsCompact K₂ ∧ K₂ ⊆ U₂ ∧ K ⊆ K₁ ∪ K₂ := by
    intro K hK hKU
    have hball : ∀ x ∈ K, ∃ r > 0, Metric.closedBall x r ⊆ U₁ ∨ Metric.closedBall x r ⊆ U₂ := by
      intro x hx
      rcases hKU hx with hx1 | hx2
      · obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hU₁ x hx1
        exact ⟨r / 2, by positivity, Or.inl ((Metric.closedBall_subset_ball (by linarith)).trans hBr)⟩
      · obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hU₂ x hx2
        exact ⟨r / 2, by positivity, Or.inr ((Metric.closedBall_subset_ball (by linarith)).trans hBr)⟩
    choose rad hrad_pos hrad_sub using hball
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (rad x.1 x.2))
      (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩)
    let K₁ := ⋃ x ∈ t.filter (fun x => Metric.closedBall x.1 (rad x.1 x.2) ⊆ U₁), Metric.closedBall x.1 (rad x.1 x.2)
    let K₂ := ⋃ x ∈ t.filter (fun x => ¬ Metric.closedBall x.1 (rad x.1 x.2) ⊆ U₁), Metric.closedBall x.1 (rad x.1 x.2)
    refine ⟨K₁, K₂, t.filter _ |>.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall _ _,
      Set.iUnion₂_subset fun x hx => (Finset.mem_filter.mp hx).2,
      t.filter _ |>.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall _ _,
      Set.iUnion₂_subset fun x hx => (hrad_sub x.1 x.2).resolve_left (Finset.mem_filter.mp hx).2,
      fun y hy => ?_⟩
    obtain ⟨x, hx_t, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    by_cases h1 : Metric.closedBall x.1 (rad x.1 x.2) ⊆ U₁
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hx_t, h1⟩) (Metric.ball_subset_closedBall hy_ball))
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hx_t, h1⟩) (Metric.ball_subset_closedBall hy_ball))
  have hG_union : HasWeakDerivOn u G (U₁ ∪ U₂) := by
    refine ⟨?_, fun i j => ?_, fun φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j => ?_⟩
    · rw [locallyIntegrableOn_iff (hU₁.union hU₂).isLocallyClosed]
      intro K hKU hK
      obtain ⟨K₁, K₂, hK₁, hK₁U, hK₂, hK₂U, hcov⟩ := hcpct_split K hK hKU
      exact ((hG_U₁.1.integrableOn_compact_subset hK₁U hK₁).union
        (hG_U₂.1.integrableOn_compact_subset hK₂U hK₂)).mono_set hcov
    · rw [locallyIntegrableOn_iff (hU₁.union hU₂).isLocallyClosed]
      intro K hKU hK
      obtain ⟨K₁, K₂, hK₁, hK₁U, hK₂, hK₂U, hcov⟩ := hcpct_split K hK hKU
      exact (((hG_U₁.2.1 i j).integrableOn_compact_subset hK₁U hK₁).union
        ((hG_U₂.2.1 i j).integrableOn_compact_subset hK₂U hK₂)).mono_set hcov
    · -- Partition φ = φ₁ + φ₂ with tsupport φ₁ ⊆ U₁ and tsupport φ₂ ⊆ U₂ via finite ContDiffBump product
      let K₁ := tsupport φ \ U₂
      have hK₁_cpct : IsCompact K₁ := hφ_cs.diff hU₂
      have hK₁_sub : K₁ ⊆ U₁ := fun x ⟨hxK, hx2⟩ => (hφ_sub hxK).resolve_right hx2
      have hball : ∀ x ∈ K₁, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ U₁ := fun x hx => by
        obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hU₁ x (hK₁_sub hx)
        exact ⟨r / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hBr⟩
      choose rad hrad_pos hrad_sub using hball
      obtain ⟨t, ht_cov⟩ := hK₁_cpct.elim_finite_subcover (fun x : K₁ => Metric.ball x.1 (rad x.1 x.2))
        (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩)
      let bump : K₁ → ContDiffBump (0 : Euc N) → Prop := fun _ _ => True
      let b : K₁ → ContDiffBump (0 : Euc N) := fun _ => ⟨1, 2, zero_lt_one, by norm_num⟩
      -- Use ContDiffBump centered at x.1 with rIn = rad x, rOut = 2 * rad x!
      let bm : K₁ → Euc N → ℝ := fun x =>
        (ContDiffBump.mk (c := x.1) (rIn := rad x.1 x.2) (rOut := 2 * rad x.1 x.2)
          (hrad_pos x.1 x.2) (by linarith [hrad_pos x.1 x.2]))
      let ψ : Euc N → ℝ := fun y => 1 - ∏ x ∈ t, (1 - bm x y)
      have hbm_cd : ∀ x : K₁, ContDiff ℝ ∞ (bm x) := fun x => ContDiffBump.contDiff _
      have hprod_cd : ∀ s : Finset K₁, ContDiff ℝ ∞ (fun y => ∏ x ∈ s, (1 - bm x y)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiff_const
        | insert a s has ih =>
          have heq : (fun y => ∏ x ∈ insert a s, (1 - bm x y)) = fun y => (1 - bm a y) * ∏ x ∈ s, (1 - bm x y) := by
            ext y; exact Finset.prod_insert has
          rw [heq]; exact (contDiff_const.sub (hbm_cd a)).mul ih
      have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.sub (hprod_cd t)
      let φ₁ : Euc N → ℝ := fun y => ψ y * φ y
      let φ₂ : Euc N → ℝ := fun y => (1 - ψ y) * φ y
      have hφ₁_cd : ContDiff ℝ ∞ φ₁ := hψ_cd.mul hφ_cd
      have hφ₂_cd : ContDiff ℝ ∞ φ₂ := (contDiff_const.sub hψ_cd).mul hφ_cd
      have hφ₁_cs : HasCompactSupport φ₁ := hφ_cs.mul_left
      have hφ₂_cs : HasCompactSupport φ₂ := hφ_cs.mul_left
      have hφ₁_sub : tsupport φ₁ ⊆ U₁ := by
        -- If y ∉ ⋃ x ∈ t, closedBall x.1 (2 * rad x), then bm x = 0 on a neighborhood, so ψ = 0 on a neighborhood!
        let C_supp := ⋃ x ∈ t, Metric.closedBall x.1 (2 * rad x.1 x.2)
        have hC_cl : IsClosed C_supp := t.finite_toSet.isClosed_biUnion fun x _ => isClosed_closedBall
        have hC_sub : C_supp ⊆ U₁ := Set.iUnion₂_subset fun x _ => hrad_sub x.1 x.2
        have hsupp_sub : Function.support φ₁ ⊆ C_supp := by
          intro y hy
          by_contra hnot
          apply hy
          have hprod1 : ∏ x ∈ t, (1 - bm x y) = 1 := by
            refine Finset.prod_eq_one fun x hx => ?_
            have hnotx : y ∉ Metric.closedBall x.1 (2 * rad x.1 x.2) := fun h => hnot (Set.mem_biUnion hx h)
            have hzero : bm x y = 0 := by
              have hnot_ball : y ∉ Metric.ball x.1 (2 * rad x.1 x.2) := fun h => hnotx (Metric.ball_subset_closedBall h)
              exact ContDiffBump.zero_of_le_dist _ (not_lt.mp hnot_ball)
            rw [hzero, sub_zero]
          simp [φ₁, ψ, hprod1]
        exact (closure_minimal hsupp_sub hC_cl).trans hC_sub
      have hφ₂_sub : tsupport φ₂ ⊆ U₂ := by
        let W := ⋃ x ∈ t, Metric.ball x.1 (rad x.1 x.2)
        have hW_open : IsOpen W := isOpen_biUnion fun x _ => Metric.isOpen_ball
        have hdisj : Disjoint W (Function.support φ₂) := Set.disjoint_left.mpr fun y hyW hy2 => by
          obtain ⟨x, hx_t, hy_ball⟩ := Set.mem_iUnion₂.mp hyW
          have h1 : bm x y = 1 := ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hy_ball)
          have hprod0 : ∏ z ∈ t, (1 - bm z y) = 0 := Finset.prod_eq_zero hx_t (by rw [h1, sub_self])
          exact hy2 (by simp [φ₂, ψ, hprod0])
        intro y hy
        have hyK : y ∈ tsupport φ := tsupport_mul_subset_right hy
        have hynotW : y ∉ W := fun hyW => Set.disjoint_left.mp (hdisj.closure_right hW_open) hyW hy
        by_contra hynot2
        exact hynotW (ht_cov ⟨hyK, hynot2⟩)
      have hφ_sum : φ = φ₁ + φ₂ := by
        ext y; change φ y = ψ y * φ y + (1 - ψ y) * φ y; ring
      have hd_sum : ∀ y : Euc N, fderiv ℝ φ y (EuclideanSpace.single j 1) =
          fderiv ℝ φ₁ y (EuclideanSpace.single j 1) + fderiv ℝ φ₂ y (EuclideanSpace.single j 1) := by
        intro y
        have h1 := (hφ₁_cd.differentiable (by simp) y).hasFDerivAt
        have h2 := (hφ₂_cd.differentiable (by simp) y).hasFDerivAt
        rw [hφ_sum, (h1.add h2).fderiv]; rfl
      have htest1 : IsSmoothTestFun U₁ φ₁ := ⟨hφ₁_cd, hφ₁_cs, hφ₁_sub⟩
      have htest2 : IsSmoothTestFun U₂ φ₂ := ⟨hφ₂_cd, hφ₂_cs, hφ₂_sub⟩
      -- Integrability helpers for splitting integrals on U₁ ∪ U₂
      have hint_ud : ∀ (ψ' : Euc N → ℝ) (U' : Set (Euc N)), U' ⊆ U₁ ∪ U₂ → IsSmoothTestFun U' ψ' →
          (∀ K : Set (Euc N), IsCompact K → K ⊆ U' → IntegrableOn u K volume) →
          IntegrableOn (fun x => u x i * fderiv ℝ ψ' x (EuclideanSpace.single j 1)) (U₁ ∪ U₂) volume ∧
          (∫ x in U₁ ∪ U₂, u x i * fderiv ℝ ψ' x (EuclideanSpace.single j 1)) =
            ∫ x in U', u x i * fderiv ℝ ψ' x (EuclideanSpace.single j 1) := by
        intro ψ' U' hU'sub hψ' hloc_u
        have hloc : IntegrableOn (fun x => u x i) (tsupport ψ') volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hloc_u _ hψ'.2.1 hψ'.2.2)
        have hd_cont : ContinuousOn (fun x => fderiv ℝ ψ' x (EuclideanSpace.single j 1)) (tsupport ψ') :=
          ((hψ'.1.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
            (by norm_num)).clm_apply continuous_const |>.continuousOn
        have hint_all : Integrable (fun x => u x i * fderiv ℝ ψ' x (EuclideanSpace.single j 1)) volume :=
          (integrableOn_iff_integrable_of_support_subset fun x hx => by
            by_contra hnot
            have hd0 : fderiv ℝ ψ' x = 0 :=
              ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
                (Filter.eventually_of_mem ((isClosed_tsupport ψ').isOpen_compl.mem_nhds hnot) fun y hy =>
                  image_eq_zero_of_notMem_tsupport hy)).fderiv
            exact hx (by simp [hd0])).mp (hloc.smul_continuousOn hd_cont hψ'.2.1)
        refine ⟨hint_all.integrableOn, ?_⟩
        have hzero : ∀ x ∉ tsupport ψ', u x i * fderiv ℝ ψ' x (EuclideanSpace.single j 1) = 0 := fun x hx => by
          have hd0 : fderiv ℝ ψ' x = 0 :=
            ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport ψ').isOpen_compl.mem_nhds hx) fun y hy =>
                image_eq_zero_of_notMem_tsupport hy)).fderiv
          simp [hd0]
        have h1 : (∫ x in U', u x i * fderiv ℝ ψ' x (EuclideanSpace.single j 1)) =
            ∫ x, u x i * fderiv ℝ ψ' x (EuclideanSpace.single j 1) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x fun h => hx (hψ'.2.2 h)
        rw [h1]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x fun h => hx (hU'sub (hψ'.2.2 h))
      have hint_G : ∀ (ψ' : Euc N → ℝ) (U' : Set (Euc N)), U' ⊆ U₁ ∪ U₂ → IsSmoothTestFun U' ψ' →
          (∀ K : Set (Euc N), IsCompact K → K ⊆ U' → IntegrableOn (fun x => G x i j) K volume) →
          IntegrableOn (fun x => G x i j * ψ' x) (U₁ ∪ U₂) volume ∧
          (∫ x in U₁ ∪ U₂, G x i j * ψ' x) = ∫ x in U', G x i j * ψ' x := by
        intro ψ' U' hU'sub hψ' hloc_G
        have hloc := hloc_G _ hψ'.2.1 hψ'.2.2
        have hint_all : Integrable (fun x => G x i j * ψ' x) volume :=
          (integrableOn_iff_integrable_of_support_subset fun x hx => by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp
            (hloc.smul_continuousOn hψ'.1.continuous.continuousOn hψ'.2.1)
        refine ⟨hint_all.integrableOn, ?_⟩
        have h1 : (∫ x in U', G x i j * ψ' x) = ∫ x, G x i j * ψ' x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport fun h => hx (hψ'.2.2 h)]
        rw [h1]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun h => hx (hU'sub (hψ'.2.2 h))]
      have hud1 := hint_ud φ₁ U₁ subset_union_left htest1 fun K hK hKU => hG_U₁.1.integrableOn_compact_subset hKU hK
      have hud2 := hint_ud φ₂ U₂ subset_union_right htest2 fun K hK hKU => hG_U₂.1.integrableOn_compact_subset hKU hK
      have hG1' := hint_G φ₁ U₁ subset_union_left htest1 fun K hK hKU => (hG_U₁.2.1 i j).integrableOn_compact_subset hKU hK
      have hG2' := hint_G φ₂ U₂ subset_union_right htest2 fun K hK hKU => (hG_U₂.2.1 i j).integrableOn_compact_subset hKU hK
      have hlhs : (∫ x in U₁ ∪ U₂, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          (∫ x in U₁, u x i * fderiv ℝ φ₁ x (EuclideanSpace.single j 1)) +
          (∫ x in U₂, u x i * fderiv ℝ φ₂ x (EuclideanSpace.single j 1)) := by
        have hfun : (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
            fun x => u x i * fderiv ℝ φ₁ x (EuclideanSpace.single j 1) +
                     u x i * fderiv ℝ φ₂ x (EuclideanSpace.single j 1) := by
          ext x; rw [hd_sum x, mul_add]
        rw [hfun, integral_add hud1.1 hud2.1, hud1.2, hud2.2]
      have hrhs : (∫ x in U₁ ∪ U₂, G x i j * φ x) =
          (∫ x in U₁, G x i j * φ₁ x) + (∫ x in U₂, G x i j * φ₂ x) := by
        have hfun : (fun x => G x i j * φ x) = fun x => G x i j * φ₁ x + G x i j * φ₂ x := by
          ext x; rw [hφ_sum]; simp only [Pi.add_apply]; ring
        rw [hfun, integral_add hG1'.1 hG2'.1, hG1'.2, hG2'.2]
      rw [hlhs, hrhs, hG_U₁.2.2 φ₁ htest1 i j, hG_U₂.2.2 φ₂ htest2 i j]; ring
  have hu_w12 : InW12Loc u (U₁ ∪ U₂) := by
    refine ⟨G, hG_union, fun K hK hKU => ?_⟩
    obtain ⟨K₁, K₂, hK₁, hK₁U, hK₂, hK₂U, hcov⟩ := hcpct_split K hK hKU
    constructor
    · exact ((hspec₁.2 K₁ hK₁ hK₁U).1.union (hspec₂.2 K₂ hK₂ hK₂U).1).mono_set hcov
    · have h1 : IntegrableOn (fun x => frobNormSq (G x)) K₁ volume := by
        have h0 : IntegrableOn (fun x => frobNormSq (weakGrad u U₁ x)) K₁ volume := by
          unfold weakGrad; simp only [hu₁, ↓reduceDIte]; exact (hspec₁.2 K₁ hK₁ hK₁U).2
        exact h0.congr_fun (fun x hx => by dsimp only [G]; simp only [hK₁U hx, ↓reduceIte]) hK₁.measurableSet
      have h2 : IntegrableOn (fun x => frobNormSq (G x)) K₂ volume := by
        have h0 : IntegrableOn (fun x => frobNormSq (weakGrad u U₂ x)) K₂ volume := by
          unfold weakGrad; simp only [hu₂, ↓reduceDIte]; exact (hspec₂.2 K₂ hK₂ hK₂U).2
        have hae2 := ae_restrict_of_ae_restrict_of_subset hK₂U hG_eq_U₂
        exact h0.congr (by filter_upwards [hae2] with x hx; rw [hx])
      exact (h1.union h2).mono_set hcov
  refine ⟨hu_w12, ?_, ?_⟩
  · have h1 := s5_weakGrad_eq_ae (hU₁.union hU₂) hu_w12 hG_union
    filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_union_left h1,
      ae_restrict_mem hU₁.measurableSet] with x hx hxU₁
    rw [hx]; dsimp only [G]; simp only [hxU₁, ↓reduceIte]
  · have h1 := s5_weakGrad_eq_ae (hU₁.union hU₂) hu_w12 hG_union
    filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_union_right h1, hG_eq_U₂] with x hx hx2
    rw [hx, hx2]

/-- Vertical scaling CLM `v ↦ (projHoriz v, c₁ * lastCoord v)`. -/
private def s5_zScaleCLM {N : ℕ} (hN : 2 ≤ N) (c₁ : ℝ) : Euc N →L[ℝ] Euc N :=
  ({ toFun := fun v => mkPairEuc hN (projHoriz hN v) (c₁ * lastCoord hN v)
     map_add' := fun u v => by
       ext i; change (if h : i.val < N - 1 then (u + v) ⟨i.val, by omega⟩ else c₁ * (u + v) ⟨N - 1, by omega⟩) =
         (if h : i.val < N - 1 then u ⟨i.val, by omega⟩ else c₁ * u ⟨N - 1, by omega⟩) +
         (if h : i.val < N - 1 then v ⟨i.val, by omega⟩ else c₁ * v ⟨N - 1, by omega⟩)
       split_ifs
       · simp [PiLp.add_apply]
       · simp [PiLp.add_apply]; ring
     map_smul' := fun r v => by
       ext i; change (if h : i.val < N - 1 then (r • v) ⟨i.val, by omega⟩ else c₁ * (r • v) ⟨N - 1, by omega⟩) =
         r * (if h : i.val < N - 1 then v ⟨i.val, by omega⟩ else c₁ * v ⟨N - 1, by omega⟩)
       split_ifs
       · simp [PiLp.smul_apply]
       · simp [PiLp.smul_apply]; ring } : Euc N →ₗ[ℝ] Euc N).toContinuousLinearMap

/-- Vertical affine change of variables `F(x', z) = (x', c₀ + c₁ * z)` (`c₁ ≠ 0`). -/
private def s5_zAffine {N : ℕ} (hN : 2 ≤ N) (c₀ c₁ : ℝ) (x : Euc N) : Euc N :=
  mkPairEuc hN (projHoriz hN x) (c₀ + c₁ * lastCoord hN x)

private lemma s5_zAffine_eq_clm {N : ℕ} (hN : 2 ≤ N) (c₀ c₁ : ℝ) :
    s5_zAffine hN c₀ c₁ = fun x => s5_zScaleCLM hN c₁ x + mkPairEuc hN 0 c₀ := by
  ext x i
  change (if h : i.val < N - 1 then x ⟨i.val, by omega⟩ else c₀ + c₁ * x ⟨N - 1, by omega⟩) =
    (if h : i.val < N - 1 then x ⟨i.val, by omega⟩ else c₁ * x ⟨N - 1, by omega⟩) +
    (if h : i.val < N - 1 then (0 : Euc (N - 1)) ⟨i.val, h⟩ else c₀)
  split_ifs
  · simp
  · ring

private lemma s5_zAffine_contDiff {N : ℕ} (hN : 2 ≤ N) (c₀ c₁ : ℝ) :
    ContDiff ℝ ∞ (s5_zAffine hN c₀ c₁) := by
  rw [s5_zAffine_eq_clm]; exact (s5_zScaleCLM hN c₁).contDiff.add contDiff_const

private lemma s5_zAffine_hasFDerivAt {N : ℕ} (hN : 2 ≤ N) (c₀ c₁ : ℝ) (x : Euc N) :
    HasFDerivAt (s5_zAffine hN c₀ c₁) (s5_zScaleCLM hN c₁) x := by
  rw [s5_zAffine_eq_clm]; exact (s5_zScaleCLM hN c₁).hasFDerivAt.add_const _

private lemma s5_zAffine_det {N : ℕ} (hN : 2 ≤ N) (c₁ : ℝ) :
    (s5_zScaleCLM hN c₁).det = c₁ := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  change LinearMap.det (s5_zScaleCLM hN c₁).toLinearMap = c₁
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (s5_zScaleCLM hN c₁).toLinearMap =
      Matrix.diagonal (fun i : Fin N => if i.val < N - 1 then (1 : ℝ) else c₁) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, Matrix.diagonal_apply]
    change (if h : i.val < N - 1 then (EuclideanSpace.single j (1 : ℝ) : Euc N) ⟨i.val, by omega⟩
      else c₁ * (EuclideanSpace.single j (1 : ℝ) : Euc N) ⟨N - 1, by omega⟩) = _
    by_cases hi : i.val < N - 1
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      have heq : (⟨i.val, by omega⟩ : Fin N) = i := Fin.ext rfl
      rw [heq]
      by_cases hij : i = j
      · subst hij; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hij]
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      have hi_val : i.val = N - 1 := by have := i.isLt; omega
      have hi_last : i = ⟨N - 1, by omega⟩ := Fin.ext hi_val
      by_cases hij : i = j
      · subst hij
        have hj_eq : (⟨N - 1, by omega⟩ : Fin N) = i := hi_last.symm
        rw [hj_eq]; simp [EuclideanSpace.single]
      · have hjne : (⟨N - 1, by omega⟩ : Fin N) ≠ j := by rwa [← hi_last]
        simp [EuclideanSpace.single, hjne, hij]
  rw [hmat, Matrix.det_diagonal]
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last)]
  have hlast : (if last.val < N - 1 then (1 : ℝ) else c₁) = c₁ := by simp [last]
  have hrest : (∏ i ∈ Finset.univ.erase last, (if i.val < N - 1 then (1 : ℝ) else c₁)) = 1 :=
    Finset.prod_eq_one fun i hi => by
      have hne : i ≠ last := (Finset.mem_erase.mp hi).1
      have hlt : i.val < N - 1 := by have := i.isLt; have : i.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
      simp [hlt]
  rw [hlast, hrest, mul_one]

private lemma s5_zAffine_integral {N : ℕ} (hN : 2 ≤ N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₀ c₁ : ℝ) (hc₁ : c₁ ≠ 0) {S : Set (Euc N)} (hS : MeasurableSet S) (f : Euc N → E) :
    (∫ y in s5_zAffine hN c₀ c₁ '' S, f y) = |c₁| • ∫ x in S, f (s5_zAffine hN c₀ c₁ x) := by
  have hF_inj : Function.Injective (s5_zAffine hN c₀ c₁) := by
    intro x y hxy
    have hp : projHoriz hN x = projHoriz hN y := by
      have := congrArg (projHoriz hN) hxy; simpa [s5_zAffine, s5_mkPair_proj] using this
    have hl : lastCoord hN x = lastCoord hN y := by
      have := congrArg (lastCoord hN) hxy
      simp only [s5_zAffine, s5_mkPair_last] at this
      exact mul_left_cancel₀ hc₁ (by linarith)
    rw [← s5_mkPair_eta hN x, ← s5_mkPair_eta hN y, hp, hl]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => (s5_zAffine_hasFDerivAt hN c₀ c₁ x).hasFDerivWithinAt) hF_inj.injOn]
  have hdet : |(s5_zScaleCLM hN c₁).det| = |c₁| := by rw [s5_zAffine_det hN c₁]
  simp only [hdet, integral_smul]

private lemma s5_zAffine_volume {N : ℕ} (hN : 2 ≤ N)
    (c₀ c₁ : ℝ) (hc₁ : c₁ ≠ 0) {S : Set (Euc N)} (hS : MeasurableSet S) :
    volume (s5_zAffine hN c₀ c₁ '' S) = ENNReal.ofReal |c₁| * volume S := by
  let v0 := mkPairEuc hN 0 c₀
  have himg : s5_zAffine hN c₀ c₁ '' S = (fun w : Euc N => w + v0) '' ((s5_zScaleCLM hN c₁).toLinearMap '' S) := by
    ext z; simp only [mem_image, s5_zAffine_eq_clm]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨s5_zScaleCLM hN c₁ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [himg]
  have hL_meas : MeasurableSet ((s5_zScaleCLM hN c₁).toLinearMap '' S) := by
    let Linv := s5_zScaleCLM hN c₁⁻¹
    have hpre : (s5_zScaleCLM hN c₁).toLinearMap '' S = Linv ⁻¹' S := by
      ext z; simp only [mem_image, mem_preimage, ContinuousLinearMap.coe_coe]; constructor
      · rintro ⟨x, hx, rfl⟩
        have hinv : Linv (s5_zScaleCLM hN c₁ x) = x := by
          rw [← s5_mkPair_eta hN x]; dsimp only [Linv, s5_zScaleCLM]
          change mkPairEuc hN (projHoriz hN (mkPairEuc hN _ _)) (c₁⁻¹ * lastCoord hN (mkPairEuc hN _ _)) = _
          rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last, ← mul_assoc, inv_mul_cancel₀ hc₁, one_mul]
        rwa [hinv]
      · intro hz
        refine ⟨Linv z, hz, ?_⟩
        rw [← s5_mkPair_eta hN z]; dsimp only [Linv, s5_zScaleCLM]
        change mkPairEuc hN (projHoriz hN (mkPairEuc hN _ _)) (c₁ * lastCoord hN (mkPairEuc hN _ _)) = _
        rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last, ← mul_assoc, mul_inv_cancel₀ hc₁, one_mul]
    rw [hpre]; exact Linv.continuous.measurable hS
  have hadd : volume ((fun w : Euc N => w + v0) '' ((s5_zScaleCLM hN c₁).toLinearMap '' S)) =
      volume ((s5_zScaleCLM hN c₁).toLinearMap '' S) := by
    have hpre : (fun w : Euc N => w + v0) '' ((s5_zScaleCLM hN c₁).toLinearMap '' S) =
        (fun z : Euc N => z - v0) ⁻¹' ((s5_zScaleCLM hN c₁).toLinearMap '' S) := by
      ext z; simp only [mem_image, mem_preimage]; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨z - v0, hz, by abel⟩
    rw [hpre, (measurePreserving_sub_right volume v0).measure_preimage hL_meas.nullMeasurableSet]
  rw [hadd, Measure.addHaar_image_linearMap volume (s5_zScaleCLM hN c₁).toLinearMap S]
  have hdet : LinearMap.det (s5_zScaleCLM hN c₁).toLinearMap = c₁ := s5_zAffine_det hN c₁
  rw [hdet]

private lemma s5_zAffine_integrableOn {N : ℕ} (hN : 2 ≤ N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₀ c₁ : ℝ) (hc₁ : c₁ ≠ 0) {S : Set (Euc N)} (hS : MeasurableSet S) {f : Euc N → E} :
    IntegrableOn f (s5_zAffine hN c₀ c₁ '' S) volume ↔
      IntegrableOn (fun x => f (s5_zAffine hN c₀ c₁ x)) S volume := by
  let F := s5_zAffine hN c₀ c₁
  let Finv := s5_zAffine hN (-c₀ / c₁) c₁⁻¹
  have hleft : ∀ x, Finv (F x) = x := fun x => by
    rw [← s5_mkPair_eta hN x]; dsimp only [F, Finv, s5_zAffine]
    rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last]
    congr 1; field_simp [hc₁]; ring
  have hright : ∀ y, F (Finv y) = y := fun y => by
    rw [← s5_mkPair_eta hN y]; dsimp only [F, Finv, s5_zAffine]
    rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last]
    congr 1; field_simp [hc₁]; ring
  have hF_cont : Continuous F := by
    have h1 : Continuous (projHoriz hN) :=
      (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, by omega⟩ : Fin N)).continuous)
    have h2 : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    dsimp only [F, s5_zAffine, mkPairEuc]
    by_cases hi : i.val < N - 1
    · simp only [hi, ↓reduceDIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, hi⟩ : Fin (N - 1))).continuous.comp h1
    · simp only [hi, ↓reduceDIte]; exact continuous_const.add (continuous_const.mul h2)
  have hFinv_cont : Continuous Finv := by
    have h1 : Continuous (projHoriz hN) :=
      (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
        (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, by omega⟩ : Fin N)).continuous)
    have h2 : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    dsimp only [Finv, s5_zAffine, mkPairEuc]
    by_cases hi : i.val < N - 1
    · simp only [hi, ↓reduceDIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, hi⟩ : Fin (N - 1))).continuous.comp h1
    · simp only [hi, ↓reduceDIte]; exact continuous_const.add (continuous_const.mul h2)
  have hF_me : MeasurableEmbedding F := (Homeomorph.mk ⟨F, Finv, hleft, hright⟩ hF_cont hFinv_cont).measurableEmbedding
  have hmap_S : Measure.map F (volume.restrict S) = ENNReal.ofReal |c₁|⁻¹ • volume.restrict (F '' S) := by
    ext A hA
    rw [Measure.map_apply hF_me.measurable hA, Measure.restrict_apply (hF_me.measurable hA),
        smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    have hvol := s5_zAffine_volume hN c₀ c₁ hc₁ ((hF_me.measurable hA).inter hS)
    have himg : F '' (F ⁻¹' A ∩ S) = A ∩ F '' S := by
      rw [Set.image_inter (Function.LeftInverse.injective hleft),
          Set.image_preimage_eq A (Function.RightInverse.surjective hright)]
    rw [himg] at hvol
    rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (abs_ne_zero.mpr hc₁),
        ENNReal.ofReal_one, one_mul]
  have hc_ne0 : ENNReal.ofReal |c₁|⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hc₁))).ne'
  have hc_netop : ENNReal.ofReal |c₁|⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold IntegrableOn
  constructor
  · intro hf
    have h1 : Integrable f (Measure.map F (volume.restrict S)) := by
      rw [hmap_S]; exact (integrable_smul_measure hc_ne0 hc_netop).mpr hf
    exact hF_me.integrable_map_iff.mp h1
  · intro hf
    have h1 : Integrable f (Measure.map F (volume.restrict S)) := hF_me.integrable_map_iff.mpr hf
    rw [hmap_S] at h1
    exact (integrable_smul_measure hc_ne0 hc_netop).mp h1

private lemma s5_volume_hyperplane_zero {N : ℕ} (hN : 2 ≤ N) (a : ℝ) :
    volume { x : Euc N | lastCoord hN x = a } = 0 := by
  cases N with
  | zero => omega
  | succ n =>
    let last : Fin (n + 1) := ⟨n, by omega⟩
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) last).comp
      (PiLp.volume_preserving_ofLp (Fin (n + 1)))
    have hpre : { x : Euc (n + 1) | lastCoord hN x = a } =
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) last) ∘ WithLp.ofLp) ⁻¹'
          ({a} ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, Set.mem_prod, mem_singleton_iff,
        mem_univ, and_true, lastCoord, last]
      rfl
    rw [hpre, hmp.measure_preimage ((measurableSet_singleton a).prod MeasurableSet.univ).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma s5_weakGrad_spec {N : ℕ} {u : Euc N → Euc N} {U : Set (Euc N)} (hu : InW12Loc u U) :
    HasWeakDerivOn u (weakGrad u U) U ∧
    ∀ K : Set (Euc N), IsCompact K → K ⊆ U →
      IntegrableOn (fun x => ‖u x‖ ^ 2) K volume ∧
      IntegrableOn (fun x => frobNormSq (weakGrad u U x)) K volume := by
  have h := Classical.choose_spec hu
  unfold weakGrad
  simp only [hu, ↓reduceDIte]
  exact h

/-- Smooth 1D cutoff + Dominated Convergence IBP on `S_pos = B(0, r') × (a, 3a)` for any smooth `Ψ`
whose support in `{z ≥ a}` lies in compact `K_all ⊆ U_src`, and which vanishes on `{z = a}` when `j = N - 1`. -/
private lemma s5_nitsche_cutoff_ibp {N : ℕ} (hN : 2 ≤ N)
    {r' a : ℝ} (_ha : 0 < a) {u : Euc N → Euc N} {G : Euc N → Mat N}
    (hG : HasWeakDerivOn u G { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a })
    {Ψ : Euc N → ℝ} (hΨ_cd : ContDiff ℝ ∞ Ψ)
    {K_all : Set (Euc N)} (hK_cpct : IsCompact K_all)
    (hK_sub : K_all ⊆ { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a })
    (hΨ_off : ∀ y : Euc N, a ≤ lastCoord hN y → y ∉ K_all → Ψ y = 0 ∧ fderiv ℝ Ψ y = 0)
    (i j : Fin N)
    (hΨ_zero_a : j.val = N - 1 → ∀ y : Euc N, lastCoord hN y = a → Ψ y = 0) :
    let S_pos := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a < lastCoord hN x ∧ lastCoord hN x < 3 * a }
    (∫ y in S_pos, u y i * fderiv ℝ Ψ y (EuclideanSpace.single j 1)) =
      -(∫ y in S_pos, G y i j * Ψ y) := by
  intro S_pos
  let U_src := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a }
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  have hS_open : IsOpen S_pos :=
    (isOpen_lt hproj_cont.norm continuous_const).inter
      ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  let b0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ : ℕ → ℝ → ℝ := fun n z => if z ≤ a then 0 else 1 - b0 (((n : ℝ) + 1) * (z - a))
  have hχ_cd : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) := by
    intro n; rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z < a + 1 / (2 * ((n : ℝ) + 1))
    · have hev : χ n =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_id continuous_const).mem_nhds hz) fun w hw => by
          dsimp only [χ]; by_cases hle : w ≤ a
          · simp only [hle, ↓reduceIte]; rfl
          · push Not at hle; simp only [not_le.mpr hle, ↓reduceIte]
            have hw' : w < a + 1 / (2 * ((n : ℝ) + 1)) := hw
            have hmem : ((n : ℝ) + 1) * (w - a) ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by positivity) (sub_pos.mpr hle))]
              have h1 : w - a < 1 / (2 * ((n : ℝ) + 1)) := by linarith
              have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (n : ℝ) + 1)
              have hc : ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) = 1 / 2 := by field_simp
              linarith
            rw [b0.one_of_mem_closedBall hmem, sub_self]; rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hz
      have hz_gt : a < z := by
        have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        linarith
      have hev : χ n =ᶠ[𝓝 z] (fun w => 1 - b0 (((n : ℝ) + 1) * (w - a))) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hz_gt) fun w hw => by
          have hw' : a < w := hw; dsimp only [χ]; simp only [not_le.mpr hw', ↓reduceIte]
      exact (contDiff_const.sub (b0.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffAt.congr_of_eventuallyEq hev
  let testFun : ℕ → Euc N → ℝ := fun n y => χ n (lastCoord hN y) * Ψ y
  have htest_valid : ∀ n : ℕ, IsSmoothTestFun U_src (testFun n) := by
    intro n
    have hcd : ContDiff ℝ ∞ (testFun n) :=
      ((hχ_cd n).comp (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).contDiff).mul hΨ_cd
    have hsupp : Function.support (testFun n) ⊆ K_all := by
      intro y hy; by_contra hnot; apply hy; dsimp only [testFun]
      by_cases hle : lastCoord hN y ≤ a
      · simp [χ, hle]
      · push Not at hle; simp [(hΨ_off y (le_of_lt hle) hnot).1]
    exact ⟨hcd, hK_cpct.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsupp hK_cpct.isClosed),
      (closure_minimal hsupp hK_cpct.isClosed).trans hK_sub⟩
  have hd_test : ∀ n : ℕ, ∀ y : Euc N,
      fderiv ℝ (testFun n) y (EuclideanSpace.single j (1 : ℝ)) =
        (if j.val = N - 1 then deriv (χ n) (lastCoord hN y) * Ψ y else 0) +
        χ n (lastCoord hN y) * fderiv ℝ Ψ y (EuclideanSpace.single j (1 : ℝ)) := by
    intro n y
    have h1 : HasFDerivAt (fun w : Euc N => χ n (lastCoord hN w))
        ((deriv (χ n) (lastCoord hN y)) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N))) y :=
      (((hχ_cd n).differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).hasFDerivAt
    have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ y) y := (hΨ_cd.differentiable (by simp) y).hasFDerivAt
    have heq : (fun w => χ n (lastCoord hN w)) * Ψ = testFun n := rfl
    rw [← heq, (h1.mul h2).fderiv]
    change χ n (lastCoord hN y) * fderiv ℝ Ψ y (EuclideanSpace.single j (1 : ℝ)) +
      Ψ y * (deriv (χ n) (lastCoord hN y) * (EuclideanSpace.single j (1 : ℝ) : Euc N) ⟨N - 1, by omega⟩) = _
    by_cases hj : j.val = N - 1
    · have hj_eq : j = (⟨N - 1, by omega⟩ : Fin N) := Fin.ext hj
      simp only [↓reduceIte, hj_eq]
      have h1 : (EuclideanSpace.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℝ) : Euc N) ⟨N - 1, by omega⟩ = 1 := by
        simp [EuclideanSpace.single]
      rw [h1]; ring
    · have hj_ne : (⟨N - 1, by omega⟩ : Fin N) ≠ j := fun h => hj (congrArg Fin.val h).symm
      simp only [hj, ↓reduceIte]
      have h0 : (EuclideanSpace.single j (1 : ℝ) : Euc N) ⟨N - 1, by omega⟩ = 0 := by
        simp [EuclideanSpace.single, hj_ne]
      rw [h0]; ring
  -- Uniform bounds M_b, M_Ψ, M_Ψ0, M_dΨ
  obtain ⟨M_b, hMb_nn, hMb⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv b0 t| ≤ M := by
    have hcont : Continuous (fun t : ℝ => |deriv b0 t|) :=
      ((b0.contDiff.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_deriv (by norm_num)).abs
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 2
    · have := hM t ht; rw [Real.norm_eq_abs, abs_abs] at this; exact le_trans this (le_max_left _ _)
    · have hnot : t ∉ tsupport b0 := fun h => by
        rw [b0.tsupport_eq] at h; exact ht (Metric.closedBall_subset_closedBall (by norm_num) h)
      have hd0 : deriv b0 t = 0 :=
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport b0).isOpen_compl.mem_nhds hnot) fun s hs =>
            image_eq_zero_of_notMem_tsupport hs)).deriv
      rw [hd0, abs_zero]; exact le_max_right _ _
  let K_strip := (fun p : Euc N × ℝ => mkPairEuc hN (projHoriz hN p.1) p.2) '' (K_all ×ˢ Icc a (a + 1))
  have hK_strip_cpct : IsCompact K_strip := by
    have hcont_p : Continuous (fun p : Euc N × ℝ => mkPairEuc hN (projHoriz hN p.1) p.2) := by
      refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
      dsimp only [mkPairEuc]
      by_cases hk : k.val < N - 1
      · simp only [hk, ↓reduceDIte]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, hk⟩ : Fin (N - 1))).continuous.comp hproj_cont).comp continuous_fst
      · simp only [hk, ↓reduceDIte]; exact continuous_snd
    exact (hK_cpct.prod isCompact_Icc).image hcont_p
  obtain ⟨M_Ψ, hMΨ_nn, hMΨ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K_strip, ‖fderiv ℝ Ψ y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK_strip_cpct.exists_bound_of_continuousOn (hΨ_cd.continuous_fderiv (by simp)).norm.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun y hy => by
      have := hM y hy; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this; exact le_trans this (le_max_left _ _)⟩
  obtain ⟨M_Ψ0, hMΨ0_nn, hMΨ0⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K_all, |Ψ y| ≤ M := by
    obtain ⟨M, hM⟩ := hK_cpct.exists_bound_of_continuousOn hΨ_cd.continuous.abs.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun y hy => by
      have := hM y hy; rw [Real.norm_eq_abs, abs_abs] at this; exact le_trans this (le_max_left _ _)⟩
  obtain ⟨M_dΨ, hMdΨ_nn, hMdΨ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K_all, |fderiv ℝ Ψ y (EuclideanSpace.single j 1)| ≤ M := by
    have hcont : Continuous (fun y : Euc N => |fderiv ℝ Ψ y (EuclideanSpace.single j 1)|) :=
      ((hΨ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).abs
    obtain ⟨M, hM⟩ := hK_cpct.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun y hy => by
      have := hM y hy; rw [Real.norm_eq_abs, abs_abs] at this; exact le_trans this (le_max_left _ _)⟩
  have hχ_one_of_gt : ∀ (n : ℕ) (w : ℝ), a + 1 / ((n : ℝ) + 1) < w → χ n w = 1 := fun n w hw => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hwa : a < w := by linarith
    dsimp only [χ]; simp only [not_le.mpr hwa, ↓reduceIte]
    have hdist : 1 ≤ dist (((n : ℝ) + 1) * (w - a)) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by positivity) (sub_pos.mpr hwa))]
      have h1 : 1 / ((n : ℝ) + 1) < w - a := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      rw [mul_one_div_cancel (by positivity)] at h2; exact le_of_lt h2
    rw [b0.zero_of_le_dist hdist, sub_zero]
  have hbdry_bound : ∀ n : ℕ, ∀ y ∈ K_all, a < lastCoord hN y →
      |(if j.val = N - 1 then deriv (χ n) (lastCoord hN y) * Ψ y else 0)| ≤ M_b * M_Ψ := by
    intro n y hyK hya
    by_cases hj : j.val = N - 1
    · simp only [hj, ↓reduceIte]
      by_cases hgt : a + 1 / ((n : ℝ) + 1) < lastCoord hN y
      · have hev : χ n =ᶠ[𝓝 (lastCoord hN y)] 1 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hgt) fun w hw => hχ_one_of_gt n w hw
        rw [((hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq hev).deriv, zero_mul, abs_zero]
        exact mul_nonneg hMb_nn hMΨ_nn
      · push Not at hgt
        have hdχ : deriv (χ n) (lastCoord hN y) = -(((n : ℝ) + 1) * deriv b0 (((n : ℝ) + 1) * (lastCoord hN y - a))) := by
          have hev : χ n =ᶠ[𝓝 (lastCoord hN y)] (fun w => 1 - b0 (((n : ℝ) + 1) * (w - a))) :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hya) fun w hw => by
              have hw' : a < w := hw; dsimp only [χ]; simp only [not_le.mpr hw', ↓reduceIte]
          have hlin : HasDerivAt (fun w : ℝ => ((n : ℝ) + 1) * (w - a)) ((n : ℝ) + 1) (lastCoord hN y) := by
            simpa using ((hasDerivAt_id (lastCoord hN y)).sub_const a).const_mul ((n : ℝ) + 1)
          have hb_d : HasDerivAt b0 (deriv b0 (((n : ℝ) + 1) * (lastCoord hN y - a))) (((n : ℝ) + 1) * (lastCoord hN y - a)) :=
            ((b0.contDiff.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).differentiable (by norm_num) _).hasDerivAt
          have hc := (hasDerivAt_const (lastCoord hN y) (1 : ℝ)).sub (hb_d.comp (lastCoord hN y) hlin)
          have hc' : HasDerivAt (fun w : ℝ => 1 - b0 (((n : ℝ) + 1) * (w - a)))
              (-(((n : ℝ) + 1) * deriv b0 (((n : ℝ) + 1) * (lastCoord hN y - a)))) (lastCoord hN y) := by
            have hfun : ((fun _ : ℝ => (1 : ℝ)) - b0 ∘ fun w : ℝ => ((n : ℝ) + 1) * (w - a)) =
                fun w : ℝ => 1 - b0 (((n : ℝ) + 1) * (w - a)) := rfl
            have hval : (0 : ℝ) - deriv b0 (((n : ℝ) + 1) * (lastCoord hN y - a)) * ((n : ℝ) + 1) =
                -(((n : ℝ) + 1) * deriv b0 (((n : ℝ) + 1) * (lastCoord hN y - a))) := by ring
            rwa [hfun, hval] at hc
          exact (hc'.congr_of_eventuallyEq hev).deriv
        let γ : ℝ → Euc N := fun t => mkPairEuc hN (projHoriz hN y) t
        have hγ_eq : γ = fun s => mkPairEuc hN (projHoriz hN y) 0 + s • EuclideanSpace.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℝ) := by
          ext s k; dsimp only [γ, mkPairEuc]
          change (if h : k.val < N - 1 then projHoriz hN y ⟨k.val, h⟩ else s) =
            (if h : k.val < N - 1 then projHoriz hN y ⟨k.val, h⟩ else 0) +
            s * (EuclideanSpace.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℝ) : Euc N) k
          by_cases hk : k.val < N - 1
          · simp only [hk, ↓reduceDIte]
            have hne : k ≠ (⟨N - 1, by omega⟩ : Fin N) := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [EuclideanSpace.single, hne]
          · simp only [hk, ↓reduceDIte]
            have hk_val : k.val = N - 1 := by have := k.isLt; omega
            have heq : k = (⟨N - 1, by omega⟩ : Fin N) := Fin.ext hk_val
            rw [heq]; simp [EuclideanSpace.single]
        have hΨy_le : |Ψ y| ≤ M_Ψ * (lastCoord hN y - a) := by
          have hγ_d : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℝ)) t := fun t => by
            rw [hγ_eq]
            simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℝ))).const_add
              (mkPairEuc hN (projHoriz hN y) 0)
          have hγ_a : Ψ (γ a) = 0 := hΨ_zero_a hj (γ a) (by simp [γ, s5_mkPair_last])
          have hγ_y : γ (lastCoord hN y) = y := s5_mkPair_eta hN y
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Ψ ∘ γ)
            (fun t _ => (((hΨ_cd.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_d t)).differentiableAt)
            (fun t ht => by
              have hcomp := ((hΨ_cd.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_d t)
              rw [hcomp.deriv]
              have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ Ψ (γ t)) (EuclideanSpace.single (⟨N - 1, by omega⟩ : Fin N) (1 : ℝ))
              rw [s5_eN_norm hN, mul_one] at h1
              have hmem : γ t ∈ K_strip := ⟨(y, t), ⟨hyK, ht.1, le_trans ht.2 (by
                have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
                linarith)⟩, rfl⟩
              exact le_trans h1 (hMΨ (γ t) hmem))
            (convex_Icc a (lastCoord hN y))
            (left_mem_Icc.mpr (le_of_lt hya)) (right_mem_Icc.mpr (le_of_lt hya))
          simp only [Function.comp_apply, hγ_y, hγ_a, sub_zero, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hya)] at hmvt
          exact hmvt
        rw [abs_mul, hdχ, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        calc ((n : ℝ) + 1) * |deriv b0 (((n : ℝ) + 1) * (lastCoord hN y - a))| * |Ψ y|
            ≤ ((n : ℝ) + 1) * M_b * (M_Ψ * (lastCoord hN y - a)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMb _) (by positivity)) hΨy_le (abs_nonneg _) (by positivity)
          _ = M_b * M_Ψ * (((n : ℝ) + 1) * (lastCoord hN y - a)) := by ring
          _ ≤ M_b * M_Ψ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMb_nn hMΨ_nn)
              have h1 : lastCoord hN y - a ≤ 1 / ((n : ℝ) + 1) := by linarith
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
              rwa [mul_one_div_cancel (by positivity)] at h2
          _ = M_b * M_Ψ := mul_one _
    · simp only [hj, ↓reduceIte, abs_zero]; exact mul_nonneg hMb_nn hMΨ_nn
  have hweak_n : ∀ n : ℕ,
      (∫ y in S_pos, u y i * fderiv ℝ (testFun n) y (EuclideanSpace.single j 1)) =
      -(∫ y in S_pos, G y i j * testFun n y) := by
    intro n
    have hU := hG.2.2 (testFun n) (htest_valid n) i j
    have hzero_le : ∀ y ∈ U_src \ S_pos, testFun n y = 0 ∧ fderiv ℝ (testFun n) y (EuclideanSpace.single j 1) = 0 := by
      intro y ⟨hyU, hynotS⟩
      have hyle : lastCoord hN y ≤ a := by by_contra hgt; push Not at hgt; exact hynotS ⟨hyU.1, hgt, hyU.2.2⟩
      have hlt : lastCoord hN y < a + 1 / (2 * ((n : ℝ) + 1)) := by
        have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        linarith
      have hev : testFun n =ᶠ[𝓝 y] 0 :=
        Filter.eventually_of_mem ((isOpen_lt hlast_cont continuous_const).mem_nhds hlt) fun w hw => by
          have hw' : lastCoord hN w < a + 1 / (2 * ((n : ℝ) + 1)) := hw
          dsimp only [testFun, χ]; by_cases hwle : lastCoord hN w ≤ a
          · simp only [hwle, ↓reduceIte, zero_mul]; rfl
          · push Not at hwle; simp only [not_le.mpr hwle, ↓reduceIte]
            have hmem : ((n : ℝ) + 1) * (lastCoord hN w - a) ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by positivity) (sub_pos.mpr hwle))]
              have h1 : lastCoord hN w - a < 1 / (2 * ((n : ℝ) + 1)) := by linarith
              have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (n : ℝ) + 1)
              have hc : ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) = 1 / 2 := by field_simp
              linarith
            rw [b0.one_of_mem_closedBall hmem, sub_self, zero_mul]; rfl
      exact ⟨hev.eq_of_nhds, by rw [((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev).fderiv]; simp⟩
    have heq1 : (∫ y in S_pos, u y i * fderiv ℝ (testFun n) y (EuclideanSpace.single j 1)) =
        ∫ y in U_src, u y i * fderiv ℝ (testFun n) y (EuclideanSpace.single j 1) := by
      have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := S_pos)
        (f := fun y => u y i * fderiv ℝ (testFun n) y (EuclideanSpace.single j 1)) fun y hy => by
          by_cases hyU : y ∈ U_src
          · rw [(hzero_le y ⟨hyU, hy⟩).2, mul_zero]
          · have hnot : y ∉ tsupport (testFun n) := fun h => hyU ((htest_valid n).2.2 h)
            have hd0 : fderiv ℝ (testFun n) y = 0 :=
              ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
                (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun w hw =>
                  image_eq_zero_of_notMem_tsupport hw)).fderiv
            simp [hd0]
      have h2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U_src)
        (f := fun y => u y i * fderiv ℝ (testFun n) y (EuclideanSpace.single j 1)) fun y hy => by
          have hnot : y ∉ tsupport (testFun n) := fun h => hy ((htest_valid n).2.2 h)
          have hd0 : fderiv ℝ (testFun n) y = 0 :=
            ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun w hw =>
                image_eq_zero_of_notMem_tsupport hw)).fderiv
          simp [hd0]
      rw [h1, h2]
    have heq2 : (∫ y in S_pos, G y i j * testFun n y) = ∫ y in U_src, G y i j * testFun n y := by
      have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := S_pos)
        (f := fun y => G y i j * testFun n y) fun y hy => by
          by_cases hyU : y ∈ U_src
          · rw [(hzero_le y ⟨hyU, hy⟩).1, mul_zero]
          · simp [image_eq_zero_of_notMem_tsupport fun h => hyU ((htest_valid n).2.2 h)]
      have h2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U_src)
        (f := fun y => G y i j * testFun n y) fun y hy => by
          simp [image_eq_zero_of_notMem_tsupport fun h => hy ((htest_valid n).2.2 h)]
      rw [h1, h2]
    rw [heq1, heq2]; exact hU
  have hχ_bound : ∀ n : ℕ, ∀ z : ℝ, |χ n z| ≤ 1 := fun n z => by
    dsimp only [χ]; split_ifs
    · simp
    · have h0 : 0 ≤ b0 (((n : ℝ) + 1) * (z - a)) := b0.nonneg
      have h1 : b0 (((n : ℝ) + 1) * (z - a)) ≤ 1 := b0.le_one
      rw [abs_of_nonneg (by linarith)]; linarith
  have hχ_tend : ∀ z : ℝ, a < z → Tendsto (fun n : ℕ => χ n z) atTop (𝓝 1) := by
    intro z hz
    obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N0, fun n hn => (hχ_one_of_gt n z ?_).symm⟩)
    have h1 : 1 / ((n : ℝ) + 1) < z - a :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN0
    linarith
  have hdχ_tend : ∀ z : ℝ, a < z → Tendsto (fun n : ℕ => deriv (χ n) z) atTop (𝓝 0) := by
    intro z hz
    obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩)
    have hgt : a + 1 / ((n : ℝ) + 1) < z := by
      have h1 : 1 / ((n : ℝ) + 1) < z - a :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN0
      linarith
    have hev : χ n =ᶠ[𝓝 z] 1 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hgt) fun w hw => hχ_one_of_gt n w hw
    exact (((hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq hev).deriv).symm
  have hu_K_int : IntegrableOn (fun y => ‖u y i‖) (K_all ∩ S_pos) volume := by
    have h0 : IntegrableOn (fun y => ‖u y i‖) K_all volume :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hG.1.integrableOn_compact_subset hK_sub hK_cpct)).norm
    exact h0.mono_set inter_subset_left
  have hG_K_int : IntegrableOn (fun y => ‖G y i j‖) (K_all ∩ S_pos) volume := by
    have h0 : IntegrableOn (fun y => ‖G y i j‖) K_all volume :=
      ((hG.2.1 i j).integrableOn_compact_subset hK_sub hK_cpct).norm
    exact h0.mono_set inter_subset_left
  have hS_split : S_pos = (K_all ∩ S_pos) ∪ (S_pos \ K_all) := by ext y; simp; tauto
  have htend_lhs : Tendsto (fun n : ℕ => ∫ y in S_pos, u y i * fderiv ℝ (testFun n) y (EuclideanSpace.single j 1))
      atTop (𝓝 (∫ y in S_pos, u y i * fderiv ℝ Ψ y (EuclideanSpace.single j 1))) := by
    let bound_L : Euc N → ℝ := K_all.indicator (fun y => (M_b * M_Ψ + M_dΨ) * ‖u y i‖)
    have hbound_L_int : IntegrableOn bound_L S_pos volume := by
      rw [hS_split]
      have h1 : IntegrableOn (fun y => (M_b * M_Ψ + M_dΨ) * ‖u y i‖) (K_all ∩ S_pos) volume := hu_K_int.const_mul _
      refine (h1.congr_fun (fun y ⟨hyK, _⟩ => by simp [bound_L, Set.indicator_of_mem hyK])
        (hK_cpct.measurableSet.inter hS_open.measurableSet)).union ?_
      exact (integrableOn_zero (s := S_pos \ K_all) (μ := volume)).congr_fun
        (fun y ⟨_, hyK⟩ => by simp [bound_L, Set.indicator_of_notMem hyK]) (hS_open.measurableSet.diff hK_cpct.measurableSet)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound_L ?_ hbound_L_int ?_ ?_
    · intro n
      have hu_loc : IntegrableOn (fun y => u y i) K_all volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hG.1.integrableOn_compact_subset hK_sub hK_cpct)
      have hd_cont : Continuous (fun y => fderiv ℝ (testFun n) y (EuclideanSpace.single j 1)) :=
        (((htest_valid n).1.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          (by norm_num)).clm_apply continuous_const
      have hint_n : IntegrableOn (fun y => u y i * fderiv ℝ (testFun n) y (EuclideanSpace.single j 1)) S_pos volume := by
        rw [hS_split]
        refine ((hu_loc.smul_continuousOn hd_cont.continuousOn hK_cpct).mono_set inter_subset_left).union ?_
        exact (integrableOn_zero (s := S_pos \ K_all) (μ := volume)).congr_fun
          (fun y ⟨hyS, hyK⟩ => by
            have h0 := hΨ_off y (le_of_lt hyS.2.1) hyK
            rw [hd_test n y, h0.1, h0.2]; simp)
          (hS_open.measurableSet.diff hK_cpct.measurableSet)
      exact hint_n.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem hS_open.measurableSet] with y hyS
      rw [hd_test n y, Real.norm_eq_abs, abs_mul]
      dsimp only [bound_L]
      by_cases hyK : y ∈ K_all
      · rw [Set.indicator_of_mem hyK]
        have h1 := hbdry_bound n y hyK hyS.2.1
        have h2 : |χ n (lastCoord hN y) * fderiv ℝ Ψ y (EuclideanSpace.single j 1)| ≤ M_dΨ := by
          rw [abs_mul]; exact le_trans (mul_le_mul (hχ_bound n _) (hMdΨ y hyK) (abs_nonneg _) zero_le_one) (le_of_eq (one_mul _))
        rw [mul_comm (M_b * M_Ψ + M_dΨ), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add h1 h2)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hyK]
        have h0 := hΨ_off y (le_of_lt hyS.2.1) hyK
        rw [h0.1, h0.2]; simp
    · filter_upwards [ae_restrict_mem hS_open.measurableSet] with y hyS
      simp_rw [hd_test _ y]
      have h1 : Tendsto (fun n : ℕ => if j.val = N - 1 then deriv (χ n) (lastCoord hN y) * Ψ y else 0) atTop (𝓝 0) := by
        by_cases hj : j.val = N - 1
        · simp only [hj, ↓reduceIte]; simpa using (hdχ_tend (lastCoord hN y) hyS.2.1).mul_const (Ψ y)
        · simp only [hj, ↓reduceIte]; exact tendsto_const_nhds
      have h2 := (hχ_tend (lastCoord hN y) hyS.2.1).mul_const (fderiv ℝ Ψ y (EuclideanSpace.single j 1))
      simpa using (h1.add h2).const_mul (u y i)
  have htend_rhs : Tendsto (fun n : ℕ => -(∫ y in S_pos, G y i j * testFun n y))
      atTop (𝓝 (-(∫ y in S_pos, G y i j * Ψ y))) := by
    refine Tendsto.neg ?_
    let bound_R : Euc N → ℝ := K_all.indicator (fun y => M_Ψ0 * ‖G y i j‖)
    have hbound_R_int : IntegrableOn bound_R S_pos volume := by
      rw [hS_split]
      have h1 : IntegrableOn (fun y => M_Ψ0 * ‖G y i j‖) (K_all ∩ S_pos) volume := hG_K_int.const_mul M_Ψ0
      refine (h1.congr_fun (fun y ⟨hyK, _⟩ => by simp [bound_R, Set.indicator_of_mem hyK])
        (hK_cpct.measurableSet.inter hS_open.measurableSet)).union ?_
      exact (integrableOn_zero (s := S_pos \ K_all) (μ := volume)).congr_fun
        (fun y ⟨_, hyK⟩ => by simp [bound_R, Set.indicator_of_notMem hyK]) (hS_open.measurableSet.diff hK_cpct.measurableSet)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound_R ?_ hbound_R_int ?_ ?_
    · intro n
      have hG_loc := (hG.2.1 i j).integrableOn_compact_subset hK_sub hK_cpct
      have hint_n : IntegrableOn (fun y => G y i j * testFun n y) S_pos volume := by
        rw [hS_split]
        refine ((hG_loc.smul_continuousOn (htest_valid n).1.continuous.continuousOn hK_cpct).mono_set inter_subset_left).union ?_
        exact (integrableOn_zero (s := S_pos \ K_all) (μ := volume)).congr_fun
          (fun y ⟨hyS, hyK⟩ => by simp [testFun, (hΨ_off y (le_of_lt hyS.2.1) hyK).1])
          (hS_open.measurableSet.diff hK_cpct.measurableSet)
      exact hint_n.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem hS_open.measurableSet] with y hyS
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [bound_R]
      by_cases hyK : y ∈ K_all
      · rw [Set.indicator_of_mem hyK]; dsimp only [testFun]; rw [abs_mul, mul_comm M_Ψ0, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul (hχ_bound n _) (hMΨ0 y hyK) (abs_nonneg _) zero_le_one) (le_of_eq (one_mul _))) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hyK]; simp [testFun, (hΨ_off y (le_of_lt hyS.2.1) hyK).1]
    · filter_upwards [ae_restrict_mem hS_open.measurableSet] with y hyS
      dsimp only [testFun]
      simpa using ((hχ_tend (lastCoord hN y) hyS.2.1).mul_const (Ψ y)).const_mul (G y i j)
  exact tendsto_nhds_unique (htend_lhs.congr hweak_n) htend_rhs

/-- Local `L^2` and `L^1` integrability of the Nitsche-reflected field `utilde` and candidate
gradient `Gtilde` on compact subsets of `B(0, r') × (0, 3a)`. -/
private lemma s5_nitsche_loc_L2 {N : ℕ} (hN : 2 ≤ N)
    {r' a : ℝ} (ha : 0 < a) {u : Euc N → Euc N}
    (hu : InW12Loc u { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a })
    {K : Set (Euc N)} (hK : IsCompact K)
    (hKU : K ⊆ { x : Euc N | ‖projHoriz hN x‖ < r' ∧ 0 < lastCoord hN x ∧ lastCoord hN x < 3 * a }) :
    let U_src := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a }
    let F₁ := s5_zAffine hN (2 * a) (-1)
    let F₂ := s5_zAffine hN (3 * a) (-2)
    let utilde : Euc N → Euc N := fun x =>
      if lastCoord hN x < a then
        nitscheReflect hN a (fun p => u (mkPairEuc hN p.1 p.2)) (projHoriz hN x) (a - lastCoord hN x)
      else u x
    let Gtilde : Euc N → Mat N := fun x =>
      if lastCoord hN x < a then
        nitscheReflectGrad (weakGrad u U_src (F₁ x)) (weakGrad u U_src (F₂ x))
      else weakGrad u U_src x
    IntegrableOn (fun x => ‖utilde x‖ ^ 2) K volume ∧
    IntegrableOn (fun x => frobNormSq (Gtilde x)) K volume ∧
    IntegrableOn utilde K volume ∧
    (∀ i j : Fin N, IntegrableOn (fun x => Gtilde x i j) K volume) := by
  intro U_src F₁ F₂ utilde Gtilde
  have hspec := s5_weakGrad_spec hu
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  let K_bot := K ∩ { x : Euc N | lastCoord hN x ≤ a }
  let K_top := K ∩ { x : Euc N | a ≤ lastCoord hN x }
  have hK_bot_cpct : IsCompact K_bot := hK.inter_right (isClosed_le hlast_cont continuous_const)
  have hK_top_cpct : IsCompact K_top := hK.inter_right (isClosed_le continuous_const hlast_cont)
  have hK_bot_meas : MeasurableSet K_bot := hK_bot_cpct.measurableSet
  have hK_top_meas : MeasurableSet K_top := hK_top_cpct.measurableSet
  have hK1_c : IsCompact (F₁ '' K_bot) := hK_bot_cpct.image (s5_zAffine_contDiff hN (2 * a) (-1)).continuous
  have hK2_c : IsCompact (F₂ '' K_bot) := hK_bot_cpct.image (s5_zAffine_contDiff hN (3 * a) (-2)).continuous
  have hK1_s : F₁ '' K_bot ⊆ U_src := by
    rintro _ ⟨x, ⟨hxK, hxz⟩, rfl⟩
    have hxU := hKU hxK; have hxz' : lastCoord hN x ≤ a := hxz
    simp only [U_src, F₁, s5_zAffine, s5_mkPair_proj, s5_mkPair_last, mem_ofPred_eq]
    exact ⟨hxU.1, by linarith [hxU.2.1], by linarith [hxU.2.1]⟩
  have hK2_s : F₂ '' K_bot ⊆ U_src := by
    rintro _ ⟨x, ⟨hxK, hxz⟩, rfl⟩
    have hxU := hKU hxK; have hxz' : lastCoord hN x ≤ a := hxz
    simp only [U_src, F₂, s5_zAffine, s5_mkPair_proj, s5_mkPair_last, mem_ofPred_eq]
    exact ⟨hxU.1, by linarith [hxU.2.1], by linarith [hxU.2.1]⟩
  have hKt_s : K_top ⊆ U_src := fun x ⟨hxK, hxz⟩ => by
    have hxU := hKU hxK; have hxz' : a ≤ lastCoord hN x := hxz
    exact ⟨hxU.1, by linarith, hxU.2.2⟩
  have hK_cov : K ⊆ K_bot ∪ K_top := fun x hx =>
    (le_total (lastCoord hN x) a).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hbot_lt_ae : ∀ᵐ x ∂(volume.restrict K_bot), lastCoord hN x < a := by
    rw [ae_restrict_iff' hK_bot_meas, ae_iff]
    refine measure_mono_null (fun x hx => ?_) (s5_volume_hyperplane_zero hN a)
    simp only [mem_ofPred_eq, not_imp, not_lt] at hx
    exact le_antisymm hx.1.2 hx.2
  have htop_ge_ae : ∀ᵐ x ∂(volume.restrict K_top), ¬ (lastCoord hN x < a) :=
    ae_restrict_of_forall_mem hK_top_meas fun x hx => not_lt.mpr hx.2
  have hutilde_apply : ∀ x : Euc N, lastCoord hN x < a → ∀ i : Fin N,
      utilde x i = if i.val = N - 1 then -3 * u (F₁ x) i + 4 * u (F₂ x) i
        else 3 * u (F₁ x) i - 2 * u (F₂ x) i := fun x hx i => by
    dsimp only [utilde]; simp only [hx, ↓reduceIte, nitscheReflect_apply]
    have h1 : mkPairEuc hN (projHoriz hN x) (a + (a - lastCoord hN x)) = F₁ x := by dsimp only [F₁, s5_zAffine]; congr 1; ring
    have h2 : mkPairEuc hN (projHoriz hN x) (a + 2 * (a - lastCoord hN x)) = F₂ x := by dsimp only [F₂, s5_zAffine]; congr 1; ring
    rw [h1, h2]
  have hu1_sq : IntegrableOn (fun x => ‖u (F₁ x)‖ ^ 2) K_bot volume :=
    (s5_zAffine_integrableOn hN (2 * a) (-1) (by norm_num) hK_bot_meas).mp (hspec.2 _ hK1_c hK1_s).1
  have hu2_sq : IntegrableOn (fun x => ‖u (F₂ x)‖ ^ 2) K_bot volume :=
    (s5_zAffine_integrableOn hN (3 * a) (-2) (by norm_num) hK_bot_meas).mp (hspec.2 _ hK2_c hK2_s).1
  have hu1 : IntegrableOn (fun x => u (F₁ x)) K_bot volume :=
    (s5_zAffine_integrableOn hN (2 * a) (-1) (by norm_num) hK_bot_meas).mp (hspec.1.1.integrableOn_compact_subset hK1_s hK1_c)
  have hu2 : IntegrableOn (fun x => u (F₂ x)) K_bot volume :=
    (s5_zAffine_integrableOn hN (3 * a) (-2) (by norm_num) hK_bot_meas).mp (hspec.1.1.integrableOn_compact_subset hK2_s hK2_c)
  have hG1_sq : IntegrableOn (fun x => frobNormSq (weakGrad u U_src (F₁ x))) K_bot volume :=
    (s5_zAffine_integrableOn hN (2 * a) (-1) (by norm_num) hK_bot_meas).mp (hspec.2 _ hK1_c hK1_s).2
  have hG2_sq : IntegrableOn (fun x => frobNormSq (weakGrad u U_src (F₂ x))) K_bot volume :=
    (s5_zAffine_integrableOn hN (3 * a) (-2) (by norm_num) hK_bot_meas).mp (hspec.2 _ hK2_c hK2_s).2
  have hG1_ij : ∀ i j, IntegrableOn (fun x => weakGrad u U_src (F₁ x) i j) K_bot volume := fun i j =>
    (s5_zAffine_integrableOn hN (2 * a) (-1) (by norm_num) hK_bot_meas).mp ((hspec.1.2.1 i j).integrableOn_compact_subset hK1_s hK1_c)
  have hG2_ij : ∀ i j, IntegrableOn (fun x => weakGrad u U_src (F₂ x) i j) K_bot volume := fun i j =>
    (s5_zAffine_integrableOn hN (3 * a) (-2) (by norm_num) hK_bot_meas).mp ((hspec.1.2.1 i j).integrableOn_compact_subset hK2_s hK2_c)
  have hutilde_bot_int : IntegrableOn utilde K_bot volume := by
    let f_bot : Euc N → Euc N := fun x =>
      ∑ i : Fin N, (if i.val = N - 1 then -3 * u (F₁ x) i + 4 * u (F₂ x) i
        else 3 * u (F₁ x) i - 2 * u (F₂ x) i) • EuclideanSpace.single i (1 : ℝ)
    have hf_eq : ∀ᵐ x ∂(volume.restrict K_bot), f_bot x = utilde x := by
      filter_upwards [hbot_lt_ae] with x hx
      ext k; rw [hutilde_apply x hx k]
      have hsum_k : ∀ s : Finset (Fin N),
          (∑ i ∈ s, (if i.val = N - 1 then -3 * u (F₁ x) i + 4 * u (F₂ x) i
            else 3 * u (F₁ x) i - 2 * u (F₂ x) i) • EuclideanSpace.single i (1 : ℝ)) k =
          ∑ i ∈ s, (if i.val = N - 1 then -3 * u (F₁ x) i + 4 * u (F₂ x) i
            else 3 * u (F₁ x) i - 2 * u (F₂ x) i) * (EuclideanSpace.single i (1 : ℝ) : Euc N) k := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, PiLp.add_apply, ih]; rfl
      dsimp only [f_bot]; rw [hsum_k Finset.univ, Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro i _ hik; simp [EuclideanSpace.single, hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hf_int : IntegrableOn f_bot K_bot volume := by
      refine s5_integrable_finset_sum Finset.univ fun i _ => ?_
      have hi1 : IntegrableOn (fun x => u (F₁ x) i) K_bot volume := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu1
      have hi2 : IntegrableOn (fun x => u (F₂ x) i) K_bot volume := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu2
      by_cases hi : i.val = N - 1
      · simp only [hi, ↓reduceIte]; exact ((hi1.const_mul (-3)).add (hi2.const_mul 4)).smul_const _
      · simp only [hi, ↓reduceIte]; exact ((hi1.const_mul 3).sub (hi2.const_mul 2)).smul_const _
    exact hf_int.congr hf_eq
  have hutilde_sq_bot : IntegrableOn (fun x => ‖utilde x‖ ^ 2) K_bot volume := by
    refine ((hu1_sq.const_mul 18).add (hu2_sq.const_mul 32)).mono' (hutilde_bot_int.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hbot_lt_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖utilde x‖ ^ 2 ≤ 18 * ‖u (F₁ x)‖ ^ 2 + 32 * ‖u (F₂ x)‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, hutilde_apply x hx i]
    split_ifs
    · nlinarith [sq_nonneg (3 * u (F₁ x) i + 4 * u (F₂ x) i)]
    · nlinarith [sq_nonneg (3 * u (F₁ x) i + 2 * u (F₂ x) i), sq_nonneg (u (F₂ x) i)]
  have hGtilde_ij_bot : ∀ i j, IntegrableOn (fun x => Gtilde x i j) K_bot volume := fun i j => by
    have hae : ∀ᵐ x ∂(volume.restrict K_bot),
        Gtilde x i j =
          if i.val = N - 1 then
            if j.val = N - 1 then 3 * weakGrad u U_src (F₁ x) i j - 8 * weakGrad u U_src (F₂ x) i j
            else -3 * weakGrad u U_src (F₁ x) i j + 4 * weakGrad u U_src (F₂ x) i j
          else
            if j.val = N - 1 then -3 * weakGrad u U_src (F₁ x) i j + 4 * weakGrad u U_src (F₂ x) i j
            else 3 * weakGrad u U_src (F₁ x) i j - 2 * weakGrad u U_src (F₂ x) i j := by
      filter_upwards [hbot_lt_ae] with x hx
      dsimp only [Gtilde]; simp only [hx, ↓reduceIte, nitscheReflectGrad, Matrix.of_apply]
    refine Integrable.congr ?_ (by filter_upwards [hae] with x hx; exact hx.symm)
    by_cases hi : i.val = N - 1 <;> by_cases hj : j.val = N - 1 <;> simp only [hi, hj, ↓reduceIte]
    · exact ((hG1_ij i j).const_mul 3).sub ((hG2_ij i j).const_mul 8)
    · exact ((hG1_ij i j).const_mul (-3)).add ((hG2_ij i j).const_mul 4)
    · exact ((hG1_ij i j).const_mul (-3)).add ((hG2_ij i j).const_mul 4)
    · exact ((hG1_ij i j).const_mul 3).sub ((hG2_ij i j).const_mul 2)
  have hGtilde_sq_bot : IntegrableOn (fun x => frobNormSq (Gtilde x)) K_bot volume := by
    have hmeas : AEStronglyMeasurable (fun x => frobNormSq (Gtilde x)) (volume.restrict K_bot) := by
      have heq : (fun x => frobNormSq (Gtilde x)) = ∑ i : Fin N, ∑ j : Fin N, fun x => Gtilde x i j * Gtilde x i j := by
        ext x; simp [frobNormSq, frobInner, Finset.sum_apply]
      rw [heq]
      exact Finset.aestronglyMeasurable_sum _ fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ =>
        (hGtilde_ij_bot i j).aestronglyMeasurable.mul (hGtilde_ij_bot i j).aestronglyMeasurable
    refine ((hG1_sq.const_mul 18).add (hG2_sq.const_mul 128)).mono' hmeas ?_
    filter_upwards [hbot_lt_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (s5_frobNormSq_nonneg _)]
    change frobNormSq (Gtilde x) ≤ 18 * frobNormSq (weakGrad u U_src (F₁ x)) + 128 * frobNormSq (weakGrad u U_src (F₂ x))
    dsimp only [Gtilde]; simp only [hx, ↓reduceIte]
    simp only [frobNormSq, frobInner, nitscheReflectGrad, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    set g1 := weakGrad u U_src (F₁ x) i j; set g2 := weakGrad u U_src (F₂ x) i j
    by_cases hi : i.val = N - 1 <;> by_cases hj : j.val = N - 1 <;> simp only [hi, hj, ↓reduceIte]
    · nlinarith [sq_nonneg (3 * g1 + 8 * g2)]
    · nlinarith [sq_nonneg (3 * g1 + 4 * g2), sq_nonneg g2]
    · nlinarith [sq_nonneg (3 * g1 + 4 * g2), sq_nonneg g2]
    · nlinarith [sq_nonneg (3 * g1 + 2 * g2), sq_nonneg g2]
  have hutilde_top_int : IntegrableOn utilde K_top volume :=
    (hspec.1.1.integrableOn_compact_subset hKt_s hK_top_cpct).congr
      (by filter_upwards [htop_ge_ae] with x hx; dsimp only [utilde]; simp only [hx, ↓reduceIte])
  have hutilde_sq_top : IntegrableOn (fun x => ‖utilde x‖ ^ 2) K_top volume :=
    (hspec.2 _ hK_top_cpct hKt_s).1.congr
      (by filter_upwards [htop_ge_ae] with x hx; dsimp only [utilde]; simp only [hx, ↓reduceIte])
  have hGtilde_ij_top : ∀ i j, IntegrableOn (fun x => Gtilde x i j) K_top volume := fun i j =>
    ((hspec.1.2.1 i j).integrableOn_compact_subset hKt_s hK_top_cpct).congr
      (by filter_upwards [htop_ge_ae] with x hx; dsimp only [Gtilde]; simp only [hx, ↓reduceIte]; rfl)
  have hGtilde_sq_top : IntegrableOn (fun x => frobNormSq (Gtilde x)) K_top volume :=
    (hspec.2 _ hK_top_cpct hKt_s).2.congr
      (by filter_upwards [htop_ge_ae] with x hx; dsimp only [Gtilde]; simp only [hx, ↓reduceIte]; rfl)
  exact ⟨(hutilde_sq_bot.union hutilde_sq_top).mono_set hK_cov,
    (hGtilde_sq_bot.union hGtilde_sq_top).mono_set hK_cov,
    (hutilde_bot_int.union hutilde_top_int).mono_set hK_cov,
    fun i j => ((hGtilde_ij_bot i j).union (hGtilde_ij_top i j)).mono_set hK_cov⟩

/-- **Nitsche two-term reflection in `W^{1,2}_{loc}` across `x_N = a`**:
reflects `u ∈ W^{1,2}_{loc}(B(0, r') × (a/2, 3a))` to `ũ ∈ W^{1,2}_{loc}(B(0, r') × (0, 3a))`
matching `u` on `z ≥ a`, with exact symmetric-gradient `82` integral bound. -/
private lemma s5_nitsche_inW12Loc_pos {N : ℕ} (hN : 2 ≤ N)
    {r' a : ℝ} (hr' : 0 < r') (ha : 0 < a) {u : Euc N → Euc N}
    (hu : InW12Loc u { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a })
    (hint_S : IntegrableOn
      (fun x => frobNormSq (symGrad u
        { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a } x))
      { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a < lastCoord hN x ∧ lastCoord hN x < 3 * a } volume) :
    let U_src := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a }
    let U_ref := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ 0 < lastCoord hN x ∧ lastCoord hN x < 3 * a }
    let Q_pos := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ 0 < lastCoord hN x ∧ lastCoord hN x < a }
    let S_pos := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a < lastCoord hN x ∧ lastCoord hN x < 3 * a }
    let utilde : Euc N → Euc N := fun x =>
      if lastCoord hN x < a then
        nitscheReflect hN a (fun p => u (mkPairEuc hN p.1 p.2)) (projHoriz hN x) (a - lastCoord hN x)
      else u x
    InW12Loc utilde U_ref ∧
    (∀ᵐ x ∂(volume.restrict S_pos), weakGrad utilde U_ref x = weakGrad u U_src x) ∧
    IntegrableOn (fun x => frobNormSq (symGrad utilde U_ref x)) Q_pos volume ∧
    (∫ x in Q_pos, frobNormSq (symGrad utilde U_ref x)) ≤
      82 * ∫ x in S_pos, frobNormSq (symGrad u U_src x) := by
  intro U_src U_ref Q_pos S_pos utilde
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  have hU_ref_open : IsOpen U_ref :=
    (isOpen_lt hproj_cont.norm continuous_const).inter
      ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hQ_open : IsOpen Q_pos :=
    (isOpen_lt hproj_cont.norm continuous_const).inter
      ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hS_open : IsOpen S_pos :=
    (isOpen_lt hproj_cont.norm continuous_const).inter
      ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hspec := s5_weakGrad_spec hu
  let F₁ := s5_zAffine hN (2 * a) (-1)
  let F₂ := s5_zAffine hN (3 * a) (-2)
  let F₂inv := s5_zAffine hN (3 * a / 2) (-(1 / 2))
  have hF₁_inv : ∀ x, F₁ (F₁ x) = x := fun x => by
    rw [← s5_mkPair_eta hN x]; dsimp only [F₁, s5_zAffine]; rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last]; congr 1; ring
  have hF₂_inv : ∀ x, F₂inv (F₂ x) = x := fun x => by
    rw [← s5_mkPair_eta hN x]; dsimp only [F₂, F₂inv, s5_zAffine]; rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last]; congr 1; ring
  have hF₂_rinv : ∀ y, F₂ (F₂inv y) = y := fun y => by
    rw [← s5_mkPair_eta hN y]; dsimp only [F₂, F₂inv, s5_zAffine]; rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last]; congr 1; ring
  let S_mid := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a < lastCoord hN x ∧ lastCoord hN x < 2 * a }
  have hS_mid_sub : S_mid ⊆ S_pos := fun x ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩
  have hF₁_Q : F₁ '' Q_pos = S_mid := by
    ext y; simp only [mem_image, Q_pos, S_mid, mem_ofPred_eq]; constructor
    · rintro ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩
      simp only [F₁, s5_zAffine, s5_mkPair_proj, s5_mkPair_last]; exact ⟨hx1, by linarith, by linarith⟩
    · rintro ⟨hy1, hy2, hy3⟩
      refine ⟨F₁ y, ⟨?_, ?_, ?_⟩, hF₁_inv y⟩ <;> simp only [F₁, s5_zAffine, s5_mkPair_proj, s5_mkPair_last]
      · exact hy1
      · linarith
      · linarith
  have hF₂_Q : F₂ '' Q_pos = S_pos := by
    ext y; simp only [mem_image, Q_pos, S_pos, mem_ofPred_eq]; constructor
    · rintro ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩
      simp only [F₂, s5_zAffine, s5_mkPair_proj, s5_mkPair_last]; exact ⟨hx1, by linarith, by linarith⟩
    · rintro ⟨hy1, hy2, hy3⟩
      refine ⟨F₂inv y, ⟨?_, ?_, ?_⟩, hF₂_rinv y⟩ <;> simp only [F₂inv, s5_zAffine, s5_mkPair_proj, s5_mkPair_last]
      · exact hy1
      · linarith
      · linarith
  let Gtilde : Euc N → Mat N := fun x =>
    if lastCoord hN x < a then nitscheReflectGrad (weakGrad u U_src (F₁ x)) (weakGrad u U_src (F₂ x))
    else weakGrad u U_src x
  have hutilde_apply : ∀ x : Euc N, lastCoord hN x < a → ∀ i : Fin N,
      utilde x i = if i.val = N - 1 then -3 * u (F₁ x) i + 4 * u (F₂ x) i
        else 3 * u (F₁ x) i - 2 * u (F₂ x) i := fun x hx i => by
    dsimp only [utilde]; simp only [hx, ↓reduceIte, nitscheReflect_apply]
    have h1 : mkPairEuc hN (projHoriz hN x) (a + (a - lastCoord hN x)) = F₁ x := by dsimp only [F₁, s5_zAffine]; congr 1; ring
    have h2 : mkPairEuc hN (projHoriz hN x) (a + 2 * (a - lastCoord hN x)) = F₂ x := by dsimp only [F₂, s5_zAffine]; congr 1; ring
    rw [h1, h2]
  have hU_ref_ae : (U_ref : Set (Euc N)) =ᵐ[volume] (Q_pos ∪ S_pos : Set (Euc N)) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun x ⟨hxU, hxnot⟩ => ?_) (s5_volume_hyperplane_zero hN a),
      measure_mono_null (fun x ⟨hx, hxnot⟩ => ?_) measure_empty⟩
    · change lastCoord hN x = a
      rcases lt_trichotomy (lastCoord hN x) a with h | h | h
      · exact absurd (Or.inl ⟨hxU.1, hxU.2.1, h⟩) hxnot
      · exact h
      · exact absurd (Or.inr ⟨hxU.1, h, hxU.2.2⟩) hxnot
    · rcases hx with hx | hx
      · exact absurd ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩ hxnot
      · exact absurd ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩ hxnot
  have hdisj_QS : Disjoint Q_pos S_pos := Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.2, h2.2.1]
  have hweak : HasWeakDerivOn utilde Gtilde U_ref := by
    refine ⟨(locallyIntegrableOn_iff hU_ref_open.isLocallyClosed).mpr fun K hKU hK => (s5_nitsche_loc_L2 hN ha hu hK hKU).2.2.1,
      fun i j => (locallyIntegrableOn_iff hU_ref_open.isLocallyClosed).mpr fun K hKU hK => (s5_nitsche_loc_L2 hN ha hu hK hKU).2.2.2 i j,
      fun φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j => ?_⟩
    let φ₁ : Euc N → ℝ := fun y => φ (F₁ y)
    let φ₂ : Euc N → ℝ := fun y => φ (F₂inv y)
    have hφ₁_cd : ContDiff ℝ ∞ φ₁ := hφ_cd.comp (s5_zAffine_contDiff hN (2 * a) (-1))
    have hφ₂_cd : ContDiff ℝ ∞ φ₂ := hφ_cd.comp (s5_zAffine_contDiff hN (3 * a / 2) (-(1 / 2)))
    have hdφ_zAffine : ∀ (c₀ c₁ : ℝ) (y : Euc N),
        fderiv ℝ (fun z => φ (s5_zAffine hN c₀ c₁ z)) y (EuclideanSpace.single j (1 : ℝ)) =
          (if j.val = N - 1 then c₁ else 1) * fderiv ℝ φ (s5_zAffine hN c₀ c₁ y) (EuclideanSpace.single j (1 : ℝ)) := by
      intro c₀ c₁ y
      have hcomp := ((hφ_cd.differentiable (by simp) (s5_zAffine hN c₀ c₁ y)).hasFDerivAt).comp y
        (s5_zAffine_hasFDerivAt hN c₀ c₁ y)
      change fderiv ℝ (φ ∘ s5_zAffine hN c₀ c₁) y (EuclideanSpace.single j (1 : ℝ)) = _
      rw [hcomp.fderiv]
      change fderiv ℝ φ (s5_zAffine hN c₀ c₁ y) (mkPairEuc hN (projHoriz hN (EuclideanSpace.single j (1 : ℝ)))
        (c₁ * lastCoord hN (EuclideanSpace.single j (1 : ℝ)))) = _
      have hev : mkPairEuc hN (projHoriz hN (EuclideanSpace.single j (1 : ℝ)))
          (c₁ * lastCoord hN (EuclideanSpace.single j (1 : ℝ))) =
          (if j.val = N - 1 then c₁ else 1) • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        change (if h : k.val < N - 1 then (EuclideanSpace.single j (1 : ℝ) : Euc N) ⟨k.val, by omega⟩
          else c₁ * (EuclideanSpace.single j (1 : ℝ) : Euc N) ⟨N - 1, by omega⟩) =
          (if j.val = N - 1 then c₁ else 1) * (EuclideanSpace.single j (1 : ℝ) : Euc N) k
        by_cases hk : k.val < N - 1
        · simp only [hk, ↓reduceDIte]
          have h1 : (⟨k.val, by omega⟩ : Fin N) = k := Fin.ext rfl
          rw [h1]
          by_cases hkj : k = j
          · subst hkj
            have hne : ¬ k.val = N - 1 := by omega
            simp [hne, EuclideanSpace.single]
          · simp [EuclideanSpace.single, hkj]
        · simp only [hk, ↓reduceDIte]
          have hk_val : k.val = N - 1 := by have := k.isLt; omega
          have hklast : k = ⟨N - 1, by omega⟩ := Fin.ext hk_val
          by_cases hkj : k = j
          · subst hkj; have hj_eq : (⟨N - 1, by omega⟩ : Fin N) = k := hklast.symm
            rw [hj_eq]; simp [hk_val, EuclideanSpace.single]
          · have hjne : (⟨N - 1, by omega⟩ : Fin N) ≠ j := by rwa [← hklast]
            simp [EuclideanSpace.single, hjne, hkj]
      rw [hev, map_smul, smul_eq_mul]
    have hdφ₁ := hdφ_zAffine (2 * a) (-1)
    have hdφ₂ := hdφ_zAffine (3 * a / 2) (-(1 / 2))
    let c₁ : ℝ := if j.val = N - 1 then (if i.val = N - 1 then 3 else -3) else (if i.val = N - 1 then -3 else 3)
    let c₂ : ℝ := if j.val = N - 1 then (if i.val = N - 1 then -4 else 2) else (if i.val = N - 1 then 2 else -1)
    let Ψ : Euc N → ℝ := fun y => φ y + c₁ * φ₁ y + c₂ * φ₂ y
    have hΨ_cd : ContDiff ℝ ∞ Ψ := (hφ_cd.add (contDiff_const.mul hφ₁_cd)).add (contDiff_const.mul hφ₂_cd)
    let K_all := (tsupport φ ∩ { x : Euc N | a ≤ lastCoord hN x }) ∪
      (F₁ '' (tsupport φ ∩ { x : Euc N | lastCoord hN x ≤ a })) ∪
      (F₂ '' (tsupport φ ∩ { x : Euc N | lastCoord hN x ≤ a }))
    have hK_all_cpct : IsCompact K_all :=
      ((hφ_cs.inter_right (isClosed_le continuous_const hlast_cont)).union
        ((hφ_cs.inter_right (isClosed_le hlast_cont continuous_const)).image (s5_zAffine_contDiff hN (2 * a) (-1)).continuous)).union
        ((hφ_cs.inter_right (isClosed_le hlast_cont continuous_const)).image (s5_zAffine_contDiff hN (3 * a) (-2)).continuous)
    have hK_all_sub : K_all ⊆ U_src := by
      rintro y ((⟨hy, hz⟩ | ⟨x, ⟨hx, hz⟩, rfl⟩) | ⟨x, ⟨hx, hz⟩, rfl⟩)
      · have hU := hφ_sub hy; have hz' : a ≤ lastCoord hN y := hz; exact ⟨hU.1, by linarith, hU.2.2⟩
      · have hU := hφ_sub hx; have hz' : lastCoord hN x ≤ a := hz
        simp only [U_src, F₁, s5_zAffine, s5_mkPair_proj, s5_mkPair_last, mem_ofPred_eq]
        exact ⟨hU.1, by linarith [hU.2.1], by linarith [hU.2.1]⟩
      · have hU := hφ_sub hx; have hz' : lastCoord hN x ≤ a := hz
        simp only [U_src, F₂, s5_zAffine, s5_mkPair_proj, s5_mkPair_last, mem_ofPred_eq]
        exact ⟨hU.1, by linarith [hU.2.1], by linarith [hU.2.1]⟩
    have hΨ_zero_off : ∀ y : Euc N, a ≤ lastCoord hN y → y ∉ K_all →
        φ y = 0 ∧ φ₁ y = 0 ∧ φ₂ y = 0 ∧ fderiv ℝ φ y = 0 ∧ fderiv ℝ φ₁ y = 0 ∧ fderiv ℝ φ₂ y = 0 := by
      intro y hy_ge hynot
      have h0 : y ∉ tsupport φ := fun h => hynot (Or.inl (Or.inl ⟨h, hy_ge⟩))
      have h1 : F₁ y ∉ tsupport φ := fun h => by
        apply hynot; left; right
        exact ⟨F₁ y, ⟨h, by change lastCoord hN (F₁ y) ≤ a; simp only [F₁, s5_zAffine, s5_mkPair_last]; linarith⟩, hF₁_inv y⟩
      have h2 : F₂inv y ∉ tsupport φ := fun h => by
        apply hynot; right
        exact ⟨F₂inv y, ⟨h, by change lastCoord hN (F₂inv y) ≤ a; simp only [F₂inv, s5_zAffine, s5_mkPair_last]; linarith⟩, hF₂_rinv y⟩
      have hd0 : fderiv ℝ φ y = 0 :=
        ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds h0) fun w hw =>
            image_eq_zero_of_notMem_tsupport hw)).fderiv
      have hd1 : fderiv ℝ φ₁ y = 0 :=
        ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (((isClosed_tsupport φ).isOpen_compl.preimage (s5_zAffine_contDiff hN (2 * a) (-1)).continuous).mem_nhds h1)
            fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
      have hd2 : fderiv ℝ φ₂ y = 0 :=
        ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (((isClosed_tsupport φ).isOpen_compl.preimage (s5_zAffine_contDiff hN (3 * a / 2) (-(1 / 2))).continuous).mem_nhds h2)
            fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
      exact ⟨image_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport (f := φ) h1,
        image_eq_zero_of_notMem_tsupport (f := φ) h2, hd0, hd1, hd2⟩
    have hdΨ : ∀ y : Euc N, fderiv ℝ Ψ y = fderiv ℝ φ y + c₁ • fderiv ℝ φ₁ y + c₂ • fderiv ℝ φ₂ y := fun y =>
      (((hφ_cd.differentiable (by simp) y).hasFDerivAt.add
        (((hφ₁_cd.differentiable (by simp) y).hasFDerivAt).const_mul c₁)).add
        (((hφ₂_cd.differentiable (by simp) y).hasFDerivAt).const_mul c₂)).fderiv
    have hibp := s5_nitsche_cutoff_ibp hN ha hspec.1 hΨ_cd hK_all_cpct hK_all_sub
      (fun y hy hyK => by
        have h0 := hΨ_zero_off y hy hyK
        refine ⟨by simp [Ψ, h0.1, h0.2.1, h0.2.2.1], ?_⟩
        rw [hdΨ y, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2]; simp)
      i j (fun hj y hya => by
        have hF1 : F₁ y = y := by rw [← s5_mkPair_eta hN y]; dsimp only [F₁, s5_zAffine]; rw [s5_mkPair_proj, s5_mkPair_last, hya]; congr 1; ring
        have hF2 : F₂inv y = y := by rw [← s5_mkPair_eta hN y]; dsimp only [F₂inv, s5_zAffine]; rw [s5_mkPair_proj, s5_mkPair_last, hya]; congr 1; ring
        dsimp only [Ψ, φ₁, φ₂]; rw [hF1, hF2]; dsimp only [c₁, c₂]
        by_cases hi : i.val = N - 1 <;> simp [hi, hj] <;> ring)
    -- Relate LHS and RHS to S_pos integrals via F₁, F₂
    have hS_split : S_pos = (K_all ∩ S_pos) ∪ (S_pos \ K_all) := by ext y; simp; tauto
    have hS_mid_meas : MeasurableSet S_mid :=
      (isOpen_lt hproj_cont.norm continuous_const).measurableSet.inter
        ((isOpen_lt continuous_const hlast_cont).measurableSet.inter (isOpen_lt hlast_cont continuous_const).measurableSet)
    have hF1_zero_out : ∀ y ∈ S_pos \ S_mid, φ₁ y = 0 ∧ fderiv ℝ φ₁ y = 0 := fun y ⟨hyS, hynot⟩ => by
      have hy_ge2 : 2 * a ≤ lastCoord hN y := by by_contra hlt; push Not at hlt; exact hynot ⟨hyS.1, hyS.2.1, hlt⟩
      have hF1_not : F₁ y ∉ tsupport φ := fun h => by
        have hU := hφ_sub h; have : lastCoord hN (F₁ y) ≤ 0 := by simp only [F₁, s5_zAffine, s5_mkPair_last]; linarith
        linarith [hU.2.1]
      exact ⟨image_eq_zero_of_notMem_tsupport (f := φ) hF1_not,
        ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (((isClosed_tsupport φ).isOpen_compl.preimage (s5_zAffine_contDiff hN (2 * a) (-1)).continuous).mem_nhds hF1_not)
            fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv⟩
    have hlhs_eq : (∫ x in U_ref, utilde x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ y in S_pos, u y i * fderiv ℝ Ψ y (EuclideanSpace.single j 1) := by
      have hint_Uref : IntegrableOn (fun x => utilde x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) U_ref volume := by
        have hloc : IntegrableOn (fun x => utilde x i) (tsupport φ) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (s5_nitsche_loc_L2 hN ha hu hφ_cs hφ_sub).2.2.1
        have hd_cont : ContinuousOn (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) :=
          ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
            (by norm_num)).clm_apply continuous_const |>.continuousOn
        exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
          by_contra hnot
          have hd0 : fderiv ℝ φ x = 0 :=
            ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy =>
                image_eq_zero_of_notMem_tsupport hy)).fderiv
          exact hx (by simp [hd0])).mp (hloc.smul_continuousOn hd_cont hφ_cs)).integrableOn
      have hQ_sub_U : Q_pos ⊆ U_ref := fun x ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩
      have hS_sub_U : S_pos ⊆ U_ref := fun x ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩
      rw [setIntegral_congr_set hU_ref_ae, setIntegral_union hdisj_QS hS_open.measurableSet
        (hint_Uref.mono_set hQ_sub_U) (hint_Uref.mono_set hS_sub_U)]
      have htop_term : (∫ x in S_pos, utilde x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          ∫ y in S_pos, u y i * fderiv ℝ φ y (EuclideanSpace.single j 1) :=
        setIntegral_congr_fun hS_open.measurableSet fun x hx => by
          dsimp only [utilde]; simp only [not_lt.mpr (le_of_lt hx.2.1), ↓reduceIte]
      have hint_u_f : ∀ (g : Euc N → ℝ), ContDiff ℝ ∞ g →
          (∀ y ∈ S_pos \ K_all, fderiv ℝ g y = 0) →
          IntegrableOn (fun y => u y i * fderiv ℝ g y (EuclideanSpace.single j 1)) S_pos volume := fun g hg hg0 => by
        have hloc : IntegrableOn (fun y => u y i) K_all volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hspec.1.1.integrableOn_compact_subset hK_all_sub hK_all_cpct)
        have hd_cont : ContinuousOn (fun y => fderiv ℝ g y (EuclideanSpace.single j 1)) K_all :=
          ((hg.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
            (by norm_num)).clm_apply continuous_const |>.continuousOn
        rw [hS_split]
        refine ((hloc.smul_continuousOn hd_cont hK_all_cpct).mono_set inter_subset_left).union ?_
        exact (integrableOn_zero (s := S_pos \ K_all) (μ := volume)).congr_fun
          (fun y hy => by simp [hg0 y hy]) (hS_open.measurableSet.diff hK_all_cpct.measurableSet)
      have hint_u0 := hint_u_f φ hφ_cd fun y ⟨hyS, hyK⟩ => (hΨ_zero_off y (le_of_lt hyS.2.1) hyK).2.2.2.1
      have hint_u1 := hint_u_f φ₁ hφ₁_cd fun y ⟨hyS, hyK⟩ => (hΨ_zero_off y (le_of_lt hyS.2.1) hyK).2.2.2.2.1
      have hint_u2 := hint_u_f φ₂ hφ₂_cd fun y ⟨hyS, hyK⟩ => (hΨ_zero_off y (le_of_lt hyS.2.1) hyK).2.2.2.2.2
      have hterm1 : (∫ x in Q_pos, u (F₁ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          (if j.val = N - 1 then (-1 : ℝ) else 1) * ∫ y in S_pos, u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1) := by
        have hS_mid_eq : (∫ y in S_pos, u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1)) =
            ∫ y in S_mid, u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1) := by
          conv_lhs => rw [← Set.union_sdiff_cancel hS_mid_sub]
          rw [setIntegral_union disjoint_sdiff_self_right (hS_open.measurableSet.diff hS_mid_meas)
            (hint_u1.mono_set hS_mid_sub) (hint_u1.mono_set Set.sdiff_subset)]
          have h0 : (∫ y in S_pos \ S_mid, u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1)) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun y hy => by simp [(hF1_zero_out y hy).2]
          rw [h0, add_zero]
        rw [hS_mid_eq, ← hF₁_Q, s5_zAffine_integral hN (2 * a) (-1) (by norm_num) hQ_open.measurableSet]
        simp only [abs_neg, abs_one, one_smul, ← integral_const_mul]
        refine setIntegral_congr_fun hQ_open.measurableSet fun x _ => ?_
        have hd : fderiv ℝ φ₁ (F₁ x) (EuclideanSpace.single j (1 : ℝ)) =
            (if j.val = N - 1 then (-1 : ℝ) else 1) * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
          have h := hdφ₁ (F₁ x); change fderiv ℝ φ₁ (F₁ x) _ = (if j.val = N - 1 then (-1 : ℝ) else 1) * fderiv ℝ φ (F₁ (F₁ x)) _ at h
          rwa [hF₁_inv x] at h
        change u (F₁ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1) =
          (if j.val = N - 1 then (-1 : ℝ) else 1) * (u (F₁ x) i * fderiv ℝ φ₁ (F₁ x) (EuclideanSpace.single j 1))
        rw [hd]; by_cases hj : j.val = N - 1 <;> simp only [hj, ↓reduceIte] <;> ring
      have hterm2 : (∫ x in Q_pos, u (F₂ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          (if j.val = N - 1 then (-1 : ℝ) else (1 / 2 : ℝ)) *
            ∫ y in S_pos, u y i * fderiv ℝ φ₂ y (EuclideanSpace.single j 1) := by
        rw [← hF₂_Q, s5_zAffine_integral hN (3 * a) (-2) (by norm_num) hQ_open.measurableSet]
        simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul, ← mul_assoc, ← integral_const_mul]
        refine setIntegral_congr_fun hQ_open.measurableSet fun x _ => ?_
        have hd : fderiv ℝ φ₂ (F₂ x) (EuclideanSpace.single j (1 : ℝ)) =
            (if j.val = N - 1 then (-(1 / 2) : ℝ) else 1) * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
          have h := hdφ₂ (F₂ x); change fderiv ℝ φ₂ (F₂ x) _ = (if j.val = N - 1 then (-(1 / 2) : ℝ) else 1) * fderiv ℝ φ (F₂inv (F₂ x)) _ at h
          rwa [hF₂_inv x] at h
        dsimp only [F₂] at hd ⊢
        rw [hd]; by_cases hj : j.val = N - 1 <;> simp only [hj, ↓reduceIte] <;> ring
      have hQ_int1 : IntegrableOn (fun x => u (F₁ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) Q_pos volume := by
        have h1 : IntegrableOn (fun x => u (F₁ x) i * fderiv ℝ φ₁ (F₁ x) (EuclideanSpace.single j 1)) Q_pos volume :=
          (s5_zAffine_integrableOn hN (2 * a) (-1) (by norm_num) hQ_open.measurableSet).mp (by rw [hF₁_Q]; exact hint_u1.mono_set hS_mid_sub)
        have h1' : IntegrableOn (fun x => (if j.val = N - 1 then (-1 : ℝ) else 1) *
            (u (F₁ x) i * fderiv ℝ φ₁ (F₁ x) (EuclideanSpace.single j 1))) Q_pos volume := h1.const_mul _
        refine h1'.congr_fun (fun x _ => ?_) hQ_open.measurableSet
        have hd : fderiv ℝ φ₁ (F₁ x) (EuclideanSpace.single j (1 : ℝ)) =
            (if j.val = N - 1 then (-1 : ℝ) else 1) * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
          have h := hdφ₁ (F₁ x); change fderiv ℝ φ₁ (F₁ x) _ = (if j.val = N - 1 then (-1 : ℝ) else 1) * fderiv ℝ φ (F₁ (F₁ x)) _ at h
          rwa [hF₁_inv x] at h
        dsimp only; rw [hd]; by_cases hj : j.val = N - 1
        · simp only [hj, ↓reduceIte]; ring
        · simp only [hj, ↓reduceIte]; ring
      have hQ_int2 : IntegrableOn (fun x => u (F₂ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) Q_pos volume := by
        have h1 : IntegrableOn (fun x => u (F₂ x) i * fderiv ℝ φ₂ (F₂ x) (EuclideanSpace.single j 1)) Q_pos volume :=
          (s5_zAffine_integrableOn hN (3 * a) (-2) (by norm_num) hQ_open.measurableSet).mp (by rw [hF₂_Q]; exact hint_u2)
        have h1' : IntegrableOn (fun x => (if j.val = N - 1 then (-2 : ℝ) else 1) *
            (u (F₂ x) i * fderiv ℝ φ₂ (F₂ x) (EuclideanSpace.single j 1))) Q_pos volume := h1.const_mul _
        refine h1'.congr_fun (fun x _ => ?_) hQ_open.measurableSet
        have hd : fderiv ℝ φ₂ (F₂ x) (EuclideanSpace.single j (1 : ℝ)) =
            (if j.val = N - 1 then (-(1 / 2) : ℝ) else 1) * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
          have h := hdφ₂ (F₂ x); change fderiv ℝ φ₂ (F₂ x) _ = (if j.val = N - 1 then (-(1 / 2) : ℝ) else 1) * fderiv ℝ φ (F₂inv (F₂ x)) _ at h
          rwa [hF₂_inv x] at h
        dsimp only; rw [hd]; by_cases hj : j.val = N - 1
        · simp only [hj, ↓reduceIte]; ring
        · simp only [hj, ↓reduceIte]; ring
      have hbot_term : (∫ x in Q_pos, utilde x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          c₁ * (∫ y in S_pos, u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1)) +
          c₂ * (∫ y in S_pos, u y i * fderiv ℝ φ₂ y (EuclideanSpace.single j 1)) := by
        by_cases hi : i.val = N - 1
        · have hcongr : (∫ x in Q_pos, utilde x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
              ∫ x in Q_pos, ((-3) * (u (F₁ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
                4 * (u (F₂ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1))) :=
            setIntegral_congr_fun hQ_open.measurableSet fun x hx => by
              rw [hutilde_apply x hx.2.2 i]; simp only [hi, ↓reduceIte]; ring
          rw [hcongr, integral_add (hQ_int1.const_mul _) (hQ_int2.const_mul _),
              integral_const_mul, integral_const_mul, hterm1, hterm2]
          dsimp only [c₁, c₂]; by_cases hj : j.val = N - 1
          · simp [hi, hj]
          · simp [hi, hj]; ring
        · have hcongr : (∫ x in Q_pos, utilde x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
              ∫ x in Q_pos, (3 * (u (F₁ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
                (-2) * (u (F₂ x) i * fderiv ℝ φ x (EuclideanSpace.single j 1))) :=
            setIntegral_congr_fun hQ_open.measurableSet fun x hx => by
              rw [hutilde_apply x hx.2.2 i]; simp only [hi, ↓reduceIte]; ring
          rw [hcongr, integral_add (hQ_int1.const_mul _) (hQ_int2.const_mul _),
              integral_const_mul, integral_const_mul, hterm1, hterm2]
          dsimp only [c₁, c₂]; by_cases hj : j.val = N - 1
          · simp [hi, hj]
          · simp [hi, hj]
      have hrhs_split : (∫ y in S_pos, u y i * fderiv ℝ Ψ y (EuclideanSpace.single j 1)) =
          (∫ y in S_pos, u y i * fderiv ℝ φ y (EuclideanSpace.single j 1)) +
          c₁ * (∫ y in S_pos, u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1)) +
          c₂ * (∫ y in S_pos, u y i * fderiv ℝ φ₂ y (EuclideanSpace.single j 1)) := by
        have hfun : (fun y => u y i * fderiv ℝ Ψ y (EuclideanSpace.single j 1)) =
            fun y => (u y i * fderiv ℝ φ y (EuclideanSpace.single j 1) +
              c₁ * (u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1))) +
              c₂ * (u y i * fderiv ℝ φ₂ y (EuclideanSpace.single j 1)) := by
          ext y; rw [hdΨ y]; change u y i * (fderiv ℝ φ y _ + c₁ * fderiv ℝ φ₁ y _ + c₂ * fderiv ℝ φ₂ y _) = _; ring
        have h01 : IntegrableOn (fun y => u y i * fderiv ℝ φ y (EuclideanSpace.single j 1) +
            c₁ * (u y i * fderiv ℝ φ₁ y (EuclideanSpace.single j 1))) S_pos volume :=
          hint_u0.add (hint_u1.const_mul c₁)
        rw [hfun, integral_add h01 (hint_u2.const_mul c₂),
            integral_add hint_u0 (hint_u1.const_mul c₁), integral_const_mul, integral_const_mul]
      rw [hbot_term, htop_term, hrhs_split]; ring
    have hrhs_eq : (∫ x in U_ref, Gtilde x i j * φ x) = ∫ y in S_pos, weakGrad u U_src y i j * Ψ y := by
      have hint_Uref : IntegrableOn (fun x => Gtilde x i j * φ x) U_ref volume := by
        have hloc := (s5_nitsche_loc_L2 hN ha hu hφ_cs hφ_sub).2.2.2 i j
        exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp
            (hloc.smul_continuousOn hφ_cd.continuous.continuousOn hφ_cs)).integrableOn
      have hQ_sub_U : Q_pos ⊆ U_ref := fun x ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩
      have hS_sub_U : S_pos ⊆ U_ref := fun x ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩
      rw [setIntegral_congr_set hU_ref_ae, setIntegral_union hdisj_QS hS_open.measurableSet
        (hint_Uref.mono_set hQ_sub_U) (hint_Uref.mono_set hS_sub_U)]
      have htop_term : (∫ x in S_pos, Gtilde x i j * φ x) = ∫ y in S_pos, weakGrad u U_src y i j * φ y :=
        setIntegral_congr_fun hS_open.measurableSet fun x hx => by
          dsimp only [Gtilde]; simp only [not_lt.mpr (le_of_lt hx.2.1), ↓reduceIte]
      have hint_G_f : ∀ (g : Euc N → ℝ), Continuous g → (∀ y ∈ S_pos \ K_all, g y = 0) →
          IntegrableOn (fun y => weakGrad u U_src y i j * g y) S_pos volume := fun g hg hg0 => by
        have hloc := (hspec.1.2.1 i j).integrableOn_compact_subset hK_all_sub hK_all_cpct
        rw [hS_split]
        refine ((hloc.smul_continuousOn hg.continuousOn hK_all_cpct).mono_set inter_subset_left).union ?_
        exact (integrableOn_zero (s := S_pos \ K_all) (μ := volume)).congr_fun
          (fun y hy => by simp [hg0 y hy]) (hS_open.measurableSet.diff hK_all_cpct.measurableSet)
      have hint_G0 := hint_G_f φ hφ_cd.continuous fun y ⟨hyS, hyK⟩ => (hΨ_zero_off y (le_of_lt hyS.2.1) hyK).1
      have hint_G1 := hint_G_f φ₁ hφ₁_cd.continuous fun y ⟨hyS, hyK⟩ => (hΨ_zero_off y (le_of_lt hyS.2.1) hyK).2.1
      have hint_G2 := hint_G_f φ₂ hφ₂_cd.continuous fun y ⟨hyS, hyK⟩ => (hΨ_zero_off y (le_of_lt hyS.2.1) hyK).2.2.1
      have hterm1 : (∫ x in Q_pos, weakGrad u U_src (F₁ x) i j * φ x) =
          ∫ y in S_pos, weakGrad u U_src y i j * φ₁ y := by
        have hS_mid_eq : (∫ y in S_pos, weakGrad u U_src y i j * φ₁ y) =
            ∫ y in S_mid, weakGrad u U_src y i j * φ₁ y := by
          conv_lhs => rw [← Set.union_sdiff_cancel hS_mid_sub]
          rw [setIntegral_union disjoint_sdiff_self_right (hS_open.measurableSet.diff hS_mid_meas)
            (hint_G1.mono_set hS_mid_sub) (hint_G1.mono_set Set.sdiff_subset)]
          have h0 : (∫ y in S_pos \ S_mid, weakGrad u U_src y i j * φ₁ y) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun y hy => by simp [(hF1_zero_out y hy).1]
          rw [h0, add_zero]
        rw [hS_mid_eq, ← hF₁_Q, s5_zAffine_integral hN (2 * a) (-1) (by norm_num) hQ_open.measurableSet]
        simp only [abs_neg, abs_one, one_smul]
        exact setIntegral_congr_fun hQ_open.measurableSet fun x _ => by dsimp only [φ₁]; rw [hF₁_inv x]
      have hterm2 : (∫ x in Q_pos, weakGrad u U_src (F₂ x) i j * φ x) =
          (1 / 2 : ℝ) * ∫ y in S_pos, weakGrad u U_src y i j * φ₂ y := by
        rw [← hF₂_Q, s5_zAffine_integral hN (3 * a) (-2) (by norm_num) hQ_open.measurableSet]
        simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul, ← mul_assoc]
        have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
        rw [hhalf, one_mul]
        exact setIntegral_congr_fun hQ_open.measurableSet fun x _ => by dsimp only [φ₂]; rw [hF₂_inv x]
      have hQ_G1 : IntegrableOn (fun x => weakGrad u U_src (F₁ x) i j * φ x) Q_pos volume := by
        have h1 : IntegrableOn (fun x => weakGrad u U_src (F₁ x) i j * φ₁ (F₁ x)) Q_pos volume :=
          (s5_zAffine_integrableOn hN (2 * a) (-1) (by norm_num) hQ_open.measurableSet).mp (by rw [hF₁_Q]; exact hint_G1.mono_set hS_mid_sub)
        exact h1.congr_fun (fun x _ => by dsimp only [φ₁]; rw [hF₁_inv x]) hQ_open.measurableSet
      have hQ_G2 : IntegrableOn (fun x => weakGrad u U_src (F₂ x) i j * φ x) Q_pos volume := by
        have h1 : IntegrableOn (fun x => weakGrad u U_src (F₂ x) i j * φ₂ (F₂ x)) Q_pos volume :=
          (s5_zAffine_integrableOn hN (3 * a) (-2) (by norm_num) hQ_open.measurableSet).mp (by rw [hF₂_Q]; exact hint_G2)
        exact h1.congr_fun (fun x _ => by dsimp only [φ₂]; rw [hF₂_inv x]) hQ_open.measurableSet
      have hbot_term : (∫ x in Q_pos, Gtilde x i j * φ x) =
          c₁ * (∫ y in S_pos, weakGrad u U_src y i j * φ₁ y) +
          c₂ * (∫ y in S_pos, weakGrad u U_src y i j * φ₂ y) := by
        have hcongr : ∀ α β : ℝ,
            (∀ x ∈ Q_pos, Gtilde x i j = α * weakGrad u U_src (F₁ x) i j + β * weakGrad u U_src (F₂ x) i j) →
            (∫ x in Q_pos, Gtilde x i j * φ x) =
              α * (∫ y in S_pos, weakGrad u U_src y i j * φ₁ y) +
              (β / 2) * (∫ y in S_pos, weakGrad u U_src y i j * φ₂ y) := by
          intro α β hαβ
          have h1 : (∫ x in Q_pos, Gtilde x i j * φ x) =
              ∫ x in Q_pos, (α * (weakGrad u U_src (F₁ x) i j * φ x) +
                β * (weakGrad u U_src (F₂ x) i j * φ x)) :=
            setIntegral_congr_fun hQ_open.measurableSet fun x hx => by rw [hαβ x hx]; ring
          rw [h1, integral_add (hQ_G1.const_mul α) (hQ_G2.const_mul β),
              integral_const_mul, integral_const_mul, hterm1, hterm2]; ring
        by_cases hi : i.val = N - 1 <;> by_cases hj : j.val = N - 1
        · rw [hcongr 3 (-8) fun x hx => by dsimp only [Gtilde]; simp only [hx.2.2, ↓reduceIte, nitscheReflectGrad, Matrix.of_apply, hi, hj]; ring]
          dsimp only [c₁, c₂]; simp only [hi, hj, ↓reduceIte]; ring
        · rw [hcongr (-3) 4 fun x hx => by dsimp only [Gtilde]; simp only [hx.2.2, ↓reduceIte, nitscheReflectGrad, Matrix.of_apply, hi, hj]]
          dsimp only [c₁, c₂]; simp only [hi, hj, ↓reduceIte]; ring
        · rw [hcongr (-3) 4 fun x hx => by dsimp only [Gtilde]; simp only [hx.2.2, ↓reduceIte, nitscheReflectGrad, Matrix.of_apply, hi, hj]]
          dsimp only [c₁, c₂]; simp only [hi, hj, ↓reduceIte]; ring
        · rw [hcongr 3 (-2) fun x hx => by dsimp only [Gtilde]; simp only [hx.2.2, ↓reduceIte, nitscheReflectGrad, Matrix.of_apply, hi, hj]; ring]
          dsimp only [c₁, c₂]; simp only [hi, hj, ↓reduceIte]; ring
      have hΨ_split : (∫ y in S_pos, weakGrad u U_src y i j * Ψ y) =
          (∫ y in S_pos, weakGrad u U_src y i j * φ y) +
          c₁ * (∫ y in S_pos, weakGrad u U_src y i j * φ₁ y) +
          c₂ * (∫ y in S_pos, weakGrad u U_src y i j * φ₂ y) := by
        have hfun : (fun y => weakGrad u U_src y i j * Ψ y) =
            fun y => (weakGrad u U_src y i j * φ y + c₁ * (weakGrad u U_src y i j * φ₁ y)) +
              c₂ * (weakGrad u U_src y i j * φ₂ y) := by ext y; dsimp only [Ψ]; ring
        have h01 : IntegrableOn (fun y => weakGrad u U_src y i j * φ y +
            c₁ * (weakGrad u U_src y i j * φ₁ y)) S_pos volume :=
          hint_G0.add (hint_G1.const_mul c₁)
        rw [hfun, integral_add h01 (hint_G2.const_mul c₂),
            integral_add hint_G0 (hint_G1.const_mul c₁), integral_const_mul, integral_const_mul]
      rw [hbot_term, htop_term, hΨ_split]; ring
    rw [hlhs_eq, hrhs_eq]; exact hibp
  have hutilde_w12 : InW12Loc utilde U_ref :=
    ⟨Gtilde, hweak, fun K hK hKU => ⟨(s5_nitsche_loc_L2 hN ha hu hK hKU).1, (s5_nitsche_loc_L2 hN ha hu hK hKU).2.1⟩⟩
  have hwg_eq := s5_weakGrad_eq_ae hU_ref_open hutilde_w12 hweak
  have hS_sub_Uref : S_pos ⊆ U_ref := fun x ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩
  have hQ_sub_Uref : Q_pos ⊆ U_ref := fun x ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩
  have hwg_S : ∀ᵐ x ∂(volume.restrict S_pos), weakGrad utilde U_ref x = weakGrad u U_src x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub_Uref hwg_eq,
      ae_restrict_mem hS_open.measurableSet] with x hx hxS
    rw [hx]; dsimp only [Gtilde]; simp only [not_lt.mpr (le_of_lt hxS.2.1), ↓reduceIte]
  have hwg_Q : ∀ᵐ x ∂(volume.restrict Q_pos),
      symGrad utilde U_ref x = symPart (nitscheReflectGrad (weakGrad u U_src (F₁ x)) (weakGrad u U_src (F₂ x))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ_sub_Uref hwg_eq,
      ae_restrict_mem hQ_open.measurableSet] with x hx hxQ
    unfold symGrad; rw [hx]; dsimp only [Gtilde]; simp only [hxQ.2.2, ↓reduceIte]
  have hint_Q1 : IntegrableOn (fun x => frobNormSq (symGrad u U_src (F₁ x))) Q_pos volume :=
    (s5_zAffine_integrableOn hN (2 * a) (-1) (by norm_num) hQ_open.measurableSet).mp
      (by rw [hF₁_Q]; exact hint_S.mono_set hS_mid_sub)
  have hint_Q2 : IntegrableOn (fun x => frobNormSq (symGrad u U_src (F₂ x))) Q_pos volume :=
    (s5_zAffine_integrableOn hN (3 * a) (-2) (by norm_num) hQ_open.measurableSet).mp
      (by rw [hF₂_Q]; exact hint_S)
  have hmeas_sym : AEStronglyMeasurable (fun x => frobNormSq (symGrad utilde U_ref x)) (volume.restrict Q_pos) := by
    let Kn : ℕ → Set (Euc N) := fun n =>
      { x : Euc N | ‖projHoriz hN x‖ ≤ r' * (1 - 1 / ((n : ℝ) + 2)) ∧ a / ((n : ℝ) + 2) ≤ lastCoord hN x ∧ lastCoord hN x ≤ a }
    have hKn : ∀ n, IsCompact (Kn n) ∧ Kn n ⊆ U_ref := fun n => ⟨
      (isCompact_closedBall (0 : Euc N) (r' + a)).of_isClosed_subset
        ((isClosed_le hproj_cont.norm continuous_const).inter
          ((isClosed_le continuous_const hlast_cont).inter (isClosed_le hlast_cont continuous_const)))
        fun x ⟨h1, h2, h3⟩ => by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq := s5_norm_sq_split hN x
          have h1' : ‖projHoriz hN x‖ ≤ r' := le_trans h1 (by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            nlinarith)
          have h2' : 0 ≤ lastCoord hN x := le_trans (by positivity) h2
          nlinarith [norm_nonneg x, norm_nonneg (projHoriz hN x)],
      fun x ⟨h1, h2, h3⟩ =>
        ⟨lt_of_le_of_lt h1 (by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith),
         lt_of_lt_of_le (by positivity) h2, by linarith⟩⟩
    have hQ_cov : Q_pos ⊆ ⋃ n, Kn n ∩ Q_pos := fun x hx => by
      obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx.1) hr')
      obtain ⟨n2, hn2⟩ := exists_nat_one_div_lt (div_pos hx.2.1 ha)
      let n := max n1 n2
      refine Set.mem_iUnion.mpr ⟨n, ⟨?_, ?_, le_of_lt hx.2.2⟩, hx⟩
      · have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n1 : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by have : (n1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left _ _); linarith)
        have hlt := (lt_div_iff₀ hr').mp (lt_of_le_of_lt hle1 hn1); nlinarith
      · have hle2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n2 : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by have : (n2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _); linarith)
        have hlt := (lt_div_iff₀ ha).mp (lt_of_le_of_lt hle2 hn2)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have hmul := mul_le_mul_of_nonneg_right (le_of_lt hlt) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
        have hl : 1 / ((n : ℝ) + 2) * a * ((n : ℝ) + 2) = a := by field_simp
        linarith
    refine (aestronglyMeasurable_iUnion_iff.mpr fun n => ?_).mono_set hQ_cov
    have hGn_ij : ∀ i j, AEStronglyMeasurable (fun x => weakGrad utilde U_ref x i j) (volume.restrict (Kn n ∩ Q_pos)) := fun i j =>
      (((s5_nitsche_loc_L2 hN ha hu (hKn n).1 (hKn n).2).2.2.2 i j).mono_set inter_subset_left).aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans (hKn n).2) hwg_eq] with x hx; rw [hx])
    have heq : (fun x => frobNormSq (symGrad utilde U_ref x)) =
        ∑ i : Fin N, ∑ j : Fin N, fun x =>
          ((1 / 2 : ℝ) * (weakGrad utilde U_ref x i j + weakGrad utilde U_ref x j i)) *
          ((1 / 2 : ℝ) * (weakGrad utilde U_ref x i j + weakGrad utilde U_ref x j i)) := by
      ext x; simp [frobNormSq, frobInner, symGrad, symPart, Finset.sum_apply]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum _ fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ =>
      (((hGn_ij i j).add (hGn_ij j i)).const_mul (1 / 2 : ℝ)).mul (((hGn_ij i j).add (hGn_ij j i)).const_mul (1 / 2 : ℝ))
  have hint_Q_sym : IntegrableOn (fun x => frobNormSq (symGrad utilde U_ref x)) Q_pos volume := by
    refine ((hint_Q1.const_mul 18).add (hint_Q2.const_mul 128)).mono' hmeas_sym ?_
    filter_upwards [hwg_Q] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (s5_frobNormSq_nonneg _), hx]
    exact nitscheReflect_pointwise_sq _ _
  have h82 : (∫ x in Q_pos, frobNormSq (symGrad utilde U_ref x)) ≤
      82 * ∫ x in S_pos, frobNormSq (symGrad u U_src x) := by
    have hpt : (∫ x in Q_pos, frobNormSq (symGrad utilde U_ref x)) ≤
        ∫ x in Q_pos, (18 * frobNormSq (symGrad u U_src (F₁ x)) + 128 * frobNormSq (symGrad u U_src (F₂ x))) :=
      integral_mono_ae hint_Q_sym ((hint_Q1.const_mul 18).add (hint_Q2.const_mul 128))
        (by filter_upwards [hwg_Q] with x hx; rw [hx]; exact nitscheReflect_pointwise_sq _ _)
    have hint1 : (∫ x in Q_pos, frobNormSq (symGrad u U_src (F₁ x))) ≤
        ∫ y in S_pos, frobNormSq (symGrad u U_src y) := by
      have hcv := s5_zAffine_integral hN (2 * a) (-1) (by norm_num) hQ_open.measurableSet
        (fun y => frobNormSq (symGrad u U_src y))
      rw [hF₁_Q, abs_neg, abs_one, one_smul] at hcv
      rw [← hcv]
      exact setIntegral_mono_set hint_S (ae_of_all _ fun _ => s5_frobNormSq_nonneg _) (ae_of_all _ fun _ hx => hS_mid_sub hx)
    have hint2 : (∫ x in Q_pos, frobNormSq (symGrad u U_src (F₂ x))) =
        (1 / 2 : ℝ) * ∫ y in S_pos, frobNormSq (symGrad u U_src y) := by
      have hcv := s5_zAffine_integral hN (3 * a) (-2) (by norm_num) hQ_open.measurableSet
        (fun y => frobNormSq (symGrad u U_src y))
      rw [hF₂_Q, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] at hcv
      linarith
    rw [integral_add (hint_Q1.const_mul 18) (hint_Q2.const_mul 128),
        integral_const_mul, integral_const_mul, hint2] at hpt
    linarith
  exact ⟨hutilde_w12, hwg_S, hint_Q_sym, h82⟩

/-- Linear isometry reflecting the last coordinate `(y', z) ↦ (y', -z)`. -/
private def s5_zFlip {N : ℕ} (hN : 2 ≤ N) : Euc N ≃ₗᵢ[ℝ] Euc N :=
  let f : Euc N →ₗ[ℝ] Euc N :=
    { toFun := fun x => mkPairEuc hN (projHoriz hN x) (-lastCoord hN x)
      map_add' := fun u v => by
        ext i; change (if h : i.val < N - 1 then (u + v) ⟨i.val, by omega⟩ else -(u + v) ⟨N - 1, by omega⟩) =
          (if h : i.val < N - 1 then u ⟨i.val, by omega⟩ else -u ⟨N - 1, by omega⟩) +
          (if h : i.val < N - 1 then v ⟨i.val, by omega⟩ else -v ⟨N - 1, by omega⟩)
        split_ifs
        · simp [PiLp.add_apply]
        · simp [PiLp.add_apply]; ring
      map_smul' := fun r v => by
        ext i; change (if h : i.val < N - 1 then (r • v) ⟨i.val, by omega⟩ else -(r • v) ⟨N - 1, by omega⟩) =
          r * (if h : i.val < N - 1 then v ⟨i.val, by omega⟩ else -v ⟨N - 1, by omega⟩)
        split_ifs
        · simp [PiLp.smul_apply]
        · simp [PiLp.smul_apply] }
  have hinv : ∀ x, f (f x) = x := fun x => by
    rw [← s5_mkPair_eta hN x]; dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [s5_mkPair_proj, s5_mkPair_last, s5_mkPair_proj, s5_mkPair_last, neg_neg]
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [s5_norm_sq_split hN, s5_norm_sq_split hN]
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [s5_mkPair_proj, s5_mkPair_last, neg_sq]
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  ⟨⟨f, f, hinv, hinv⟩, hnorm⟩

/-- `AEStronglyMeasurable` for `elasticDensity CE' v U` from entrywise local integrability of `weakGrad v U`. -/
private lemma s5_aestronglyMeasurable_elasticDensity {N : ℕ} (CE' : ElasticityTensor N)
    {U S : Set (Euc N)} {v : Euc N → Euc N} (hv : InW12Loc v U) (hSU : S ⊆ U) :
    AEStronglyMeasurable (fun x => elasticDensity CE' v U x) (volume.restrict S) := by
  have hsp := s5_weakGrad_spec hv
  have hG : ∀ i j : Fin N, AEStronglyMeasurable (fun x => weakGrad v U x i j) (volume.restrict S) := fun i j =>
    (hsp.1.2.1 i j).aestronglyMeasurable.mono_measure (Measure.restrict_mono hSU le_rfl)
  have hsym : ∀ i j : Fin N, AEStronglyMeasurable (fun x => symGrad v U x i j) (volume.restrict S) := fun i j => by
    have heq : (fun x => symGrad v U x i j) = fun x => (1 / 2 : ℝ) * (weakGrad v U x i j + weakGrad v U x j i) := by
      ext x; simp [symGrad, symPart, Matrix.transpose_apply]
    rw [heq]; exact ((hG i j).add (hG j i)).const_mul _
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Euc N → ℝ),
      (∀ k ∈ s, AEStronglyMeasurable (f k) (volume.restrict S)) →
      AEStronglyMeasurable (fun x => ∑ k ∈ s, f k x) (volume.restrict S) := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using aestronglyMeasurable_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
  have hL : ∀ i j : Fin N, AEStronglyMeasurable (fun x => CE'.toLinearMap (symGrad v U x) i j) (volume.restrict S) := by
    intro i j
    have heq : (fun x => CE'.toLinearMap (symGrad v U x) i j) =
        fun x => ∑ p : Fin N, ∑ q : Fin N,
          (CE'.toLinearMap (Matrix.single p q (1 : ℝ)) i j) * symGrad v U x p q := by
      ext x
      have hdecomp : symGrad v U x = ∑ p : Fin N, ∑ q : Fin N, (symGrad v U x p q) • Matrix.single p q (1 : ℝ) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single a (fun p _ hpa => Finset.sum_eq_zero fun q _ => by simp [hpa]) (fun h => absurd (Finset.mem_univ a) h)]
        rw [Finset.sum_eq_single b (fun q _ hqb => by simp [hqb]) (fun h => absurd (Finset.mem_univ b) h)]
        simp
      conv_lhs => rw [hdecomp]
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact hsum Finset.univ _ fun p _ => hsum Finset.univ _ fun q _ => (hsym p q).const_mul _
  unfold elasticDensity frobInner
  exact hsum Finset.univ _ fun i _ => hsum Finset.univ _ fun j _ => (hL i j).mul (hsym i j)

/-- Helper: construct the Nitsche-reflected competitor pair `(utilde, Ktilde)` on a flat ball
`closedBall 0 r ⊆ Ω` and bound its elastic energy on `B(0, r) \ Ktilde`. -/
private lemma s5_nitsche_competitor_pair {N : ℕ} (hN : 2 ≤ N) {Ω : Set (Euc N)}
    {CE' : ElasticityTensor N} {h : Gauge}
    (M : GriffithAlmostMinimizer Ω CE' h)
    {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1 / 30)
    (hcb : Metric.closedBall (0 : Euc N) r ⊆ Ω)
    (hK_slab : ∀ x ∈ M.K ∩ Metric.closedBall (0 : Euc N) r, |lastCoord hN x| < (1 / 2) * ε * ((1 - 10 * ε) * r)) :
    let r' := (1 - 10 * ε) * r
    let a := ε * r'
    let Q_ε := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ |lastCoord hN x| < a }
    let Q_cl := { x : Euc N | ‖projHoriz hN x‖ ≤ r' ∧ |lastCoord hN x| ≤ a }
    let D_0 := { x : Euc N | ‖projHoriz hN x‖ ≤ r' ∧ lastCoord hN x = 0 }
    let W_0 := { x : Euc N | ‖projHoriz hN x‖ = r' ∧ |lastCoord hN x| ≤ a }
    let S_ε := { x : Euc N | ‖projHoriz hN x‖ ≤ r' ∧ ε * r' ≤ |lastCoord hN x| ∧ |lastCoord hN x| ≤ 3 * (ε * r') }
    let Ktilde := (M.K \ Q_ε) ∪ D_0 ∪ W_0
    let B_out := Metric.ball (0 : Euc N) r \ (M.K ∪ Q_cl)
    ∃ utilde : Euc N → Euc N,
      IsRelClosedIn Ktilde Ω ∧
      InW12Loc utilde (Ω \ Ktilde) ∧
      IntegrableOn (fun x => frobNormSq (symGrad utilde (Ω \ Ktilde) x)) (Metric.ball (0 : Euc N) r \ Ktilde) volume ∧
      (∀ x, x ∉ Q_ε → utilde x = M.u x) ∧
      (∫ y in Metric.ball (0 : Euc N) r \ Ktilde, elasticDensity CE' utilde (Ω \ Ktilde) y) ≤
        (∫ y in B_out, elasticDensity CE' M.u (Ω \ M.K) y) +
          82 * CE'.C₀ * (∫ y in S_ε \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y)) := by
  intro r' a Q_ε Q_cl D_0 W_0 S_ε Ktilde B_out
  have hr'_pos : 0 < r' := mul_pos (by linarith) hr
  have ha_pos : 0 < a := mul_pos hε0 hr'_pos
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  have hcyl_in_Br : ∀ x : Euc N, ‖projHoriz hN x‖ ≤ r' → |lastCoord hN x| ≤ 3 * a → x ∈ Metric.ball (0 : Euc N) r := by
    intro x h1 h2
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < r ^ 2 := by
      rw [s5_norm_sq_split hN]
      have h1sq : ‖projHoriz hN x‖ ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : (lastCoord hN x) ^ 2 ≤ (3 * a) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hfac : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) < 1 := by
        have : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) - 1 = ε * (-20 + 109 * ε - 180 * ε ^ 2 + 900 * ε ^ 3) := by ring
        nlinarith [sq_nonneg ε]
      have hsum : r' ^ 2 + (3 * a) ^ 2 = (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) * r ^ 2 := by dsimp only [a, r']; ring
      nlinarith [sq_pos_of_pos hr]
    nlinarith [norm_nonneg x]
  have hQ_open : IsOpen Q_ε := (isOpen_lt hproj_cont.norm continuous_const).inter (isOpen_lt hlast_cont.abs continuous_const)
  have hQ_cl_closed : IsClosed Q_cl := (isClosed_le hproj_cont.norm continuous_const).inter (isClosed_le hlast_cont.abs continuous_const)
  have hD0_closed : IsClosed D_0 := (isClosed_le hproj_cont.norm continuous_const).inter (isClosed_eq hlast_cont continuous_const)
  have hW0_closed : IsClosed W_0 := (isClosed_eq hproj_cont.norm continuous_const).inter (isClosed_le hlast_cont.abs continuous_const)
  have hQ_cl_sub_Br : Q_cl ⊆ Metric.ball (0 : Euc N) r := fun x hx => hcyl_in_Br x hx.1 (by linarith [hx.2])
  have hQ_sub_Br : Q_ε ⊆ Metric.ball (0 : Euc N) r := fun x hx => hQ_cl_sub_Br ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hD0_sub_Br : D_0 ⊆ Metric.ball (0 : Euc N) r := fun x hx => hQ_cl_sub_Br ⟨hx.1, by rw [hx.2, abs_zero]; exact le_of_lt ha_pos⟩
  have hW0_sub_Br : W_0 ⊆ Metric.ball (0 : Euc N) r := fun x hx => hQ_cl_sub_Br ⟨le_of_eq hx.1, hx.2⟩
  have hS_sub_Br : S_ε ⊆ Metric.ball (0 : Euc N) r := fun x hx => hcyl_in_Br x hx.1 hx.2.2
  have hKt_closed : IsRelClosedIn Ktilde Ω := by
    obtain ⟨hKsub, F, hF_cl, hKF⟩ := M.hK_closed
    refine ⟨union_subset (union_subset (Set.sdiff_subset.trans hKsub) (hD0_sub_Br.trans (Metric.ball_subset_closedBall.trans hcb)))
      (hW0_sub_Br.trans (Metric.ball_subset_closedBall.trans hcb)),
      (F \ Q_ε) ∪ D_0 ∪ W_0, ((hF_cl.sdiff hQ_open).union hD0_closed).union hW0_closed, ?_⟩
    ext x; simp only [Ktilde, hKF, mem_union, Set.mem_sdiff, mem_inter_iff]
    constructor
    · rintro ((⟨⟨hxF, hxB⟩, hxQ⟩ | hxD) | hxW)
      · exact ⟨Or.inl (Or.inl ⟨hxF, hxQ⟩), hxB⟩
      · exact ⟨Or.inl (Or.inr hxD), hcb (Metric.ball_subset_closedBall (hD0_sub_Br hxD))⟩
      · exact ⟨Or.inr hxW, hcb (Metric.ball_subset_closedBall (hW0_sub_Br hxW))⟩
    · rintro ⟨((⟨hxF, hxQ⟩ | hxD) | hxW), hxB⟩
      · exact Or.inl (Or.inl ⟨⟨hxF, hxB⟩, hxQ⟩)
      · exact Or.inl (Or.inr hxD)
      · exact Or.inr hxW
  have hloc_r := M.hloc_fin (Metric.ball (0 : Euc N) r) Metric.isOpen_ball
    (by rw [closure_ball (0 : Euc N) (ne_of_gt hr)]; exact hcb)
    (by rw [closure_ball (0 : Euc N) (ne_of_gt hr)]; exact isCompact_closedBall _ _)
  have hΩK_open : IsOpen (Ω \ M.K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    have heq : Ω \ M.K = Ω \ F := by ext x; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact M.hΩ_open.sdiff hF_cl
  let U_src_pos := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a / 2 < lastCoord hN x ∧ lastCoord hN x < 3 * a }
  let U_src_neg := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ -(3 * a) < lastCoord hN x ∧ lastCoord hN x < -(a / 2) }
  have hUsp_open : IsOpen U_src_pos :=
    (isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hUsn_open : IsOpen U_src_neg :=
    (isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hUsp_sub : U_src_pos ⊆ Ω \ M.K := fun x ⟨h1, h2, h3⟩ => by
    have hxBr : x ∈ Metric.ball (0 : Euc N) r := hcyl_in_Br x (le_of_lt h1) (by rw [abs_of_pos (by linarith)]; exact le_of_lt h3)
    refine ⟨hcb (Metric.ball_subset_closedBall hxBr), fun hxK => ?_⟩
    have hslab := hK_slab x ⟨hxK, Metric.ball_subset_closedBall hxBr⟩
    rw [abs_of_pos (by linarith)] at hslab; linarith
  have hUsn_sub : U_src_neg ⊆ Ω \ M.K := fun x ⟨h1, h2, h3⟩ => by
    have hxBr : x ∈ Metric.ball (0 : Euc N) r := hcyl_in_Br x (le_of_lt h1) (by rw [abs_of_neg (by linarith)]; linarith)
    refine ⟨hcb (Metric.ball_subset_closedBall hxBr), fun hxK => ?_⟩
    have hslab := hK_slab x ⟨hxK, Metric.ball_subset_closedBall hxBr⟩
    rw [abs_of_neg (by linarith)] at hslab; linarith
  let U_pos := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ 0 < lastCoord hN x ∧ lastCoord hN x < 3 * a }
  let U_neg := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ -(3 * a) < lastCoord hN x ∧ lastCoord hN x < 0 }
  let Q_pos := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ 0 < lastCoord hN x ∧ lastCoord hN x < a }
  let Q_neg := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ -a < lastCoord hN x ∧ lastCoord hN x < 0 }
  let S_pos := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ a < lastCoord hN x ∧ lastCoord hN x < 3 * a }
  let S_neg := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ -(3 * a) < lastCoord hN x ∧ lastCoord hN x < -a }
  have hUp_open : IsOpen U_pos := (isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hUn_open : IsOpen U_neg := (isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hQp_open : IsOpen Q_pos := (isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hQn_open : IsOpen Q_neg := (isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))
  have hSp_sub_Usp : S_pos ⊆ U_src_pos := fun x ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩
  have hSn_sub_Usn : S_neg ⊆ U_src_neg := fun x ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩
  have hQp_sub_Up : Q_pos ⊆ U_pos := fun x ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩
  have hQn_sub_Un : Q_neg ⊆ U_neg := fun x ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩
  have hSp_sub_S : S_pos ⊆ S_ε \ M.K := fun x ⟨h1, h2, h3⟩ =>
    ⟨⟨le_of_lt h1, by rw [abs_of_pos (by linarith)]; exact le_of_lt h2, by rw [abs_of_pos (by linarith)]; exact le_of_lt h3⟩,
     (hUsp_sub (hSp_sub_Usp ⟨h1, h2, h3⟩)).2⟩
  have hSn_sub_S : S_neg ⊆ S_ε \ M.K := fun x ⟨h1, h2, h3⟩ =>
    ⟨⟨le_of_lt h1, by rw [abs_of_neg (by linarith)]; linarith, by rw [abs_of_neg (by linarith)]; linarith⟩,
     (hUsn_sub (hSn_sub_Usn ⟨h1, h2, h3⟩)).2⟩
  have hS_sub_BrK : S_ε \ M.K ⊆ Metric.ball (0 : Euc N) r \ M.K := Set.sdiff_subset_sdiff_left hS_sub_Br
  have hu_pos_mono := s5_inW12Loc_mono_open hΩK_open hUsp_open hUsp_sub M.hu_w12
  have hint_Sp : IntegrableOn (fun x => frobNormSq (symGrad M.u U_src_pos x)) S_pos volume :=
    (hloc_r.1.mono_set (hSp_sub_S.trans hS_sub_BrK)).congr
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hSp_sub_Usp hu_pos_mono.2] with x hx; unfold symGrad; rw [hx])
  have hnit_pos := s5_nitsche_inW12Loc_pos hN hr'_pos ha_pos hu_pos_mono.1 hint_Sp
  let u_pos : Euc N → Euc N := fun x =>
    if lastCoord hN x < a then nitscheReflect hN a (fun p => M.u (mkPairEuc hN p.1 p.2)) (projHoriz hN x) (a - lastCoord hN x)
    else M.u x
  -- Lower Nitsche reflection via zFlip conjugation
  let R := s5_zFlip hN
  have hR_apply : ∀ x, R x = mkPairEuc hN (projHoriz hN x) (-lastCoord hN x) := fun _ => rfl
  have hR_symm : R.symm = R := rfl
  have hR_inv : ∀ x, R (R x) = x := fun x => R.apply_symm_apply x
  have hR_pre_src : (fun y => (0 : Euc N) + (1 : ℝ) • R.symm y) ⁻¹' U_src_neg = U_src_pos := by
    ext x; simp only [zero_add, one_smul, hR_symm, mem_preimage, U_src_neg, U_src_pos, mem_ofPred_eq, hR_apply, s5_mkPair_proj, s5_mkPair_last]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hR_pre_ref : (fun y => (0 : Euc N) + (1 : ℝ) • R.symm y) ⁻¹' U_pos = U_neg := by
    ext x; simp only [zero_add, one_smul, hR_symm, mem_preimage, U_pos, U_neg, mem_ofPred_eq, hR_apply, s5_mkPair_proj, s5_mkPair_last]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hu_neg_mono := s5_inW12Loc_mono_open hΩK_open hUsn_open hUsn_sub M.hu_w12
  let u_flip : Euc N → Euc N := fun y => R (M.u (R y))
  have hflip_raw := s5_inW12Loc_affine_sim R (0 : Euc N) zero_lt_one (1 : ℝ) hUsn_open hu_neg_mono.1
  have hflip_eq : (fun y => (1 : ℝ) • R (M.u ((0 : Euc N) + (1 : ℝ) • R.symm y))) = u_flip := funext fun y => by simp [u_flip, hR_symm]
  have hu_flip_w12 : InW12Loc u_flip U_src_pos := by
    have h1 := hflip_raw.1; dsimp only at h1; rwa [hflip_eq, hR_pre_src] at h1
  have hflip_wg : ∀ᵐ y ∂(volume.restrict U_src_pos),
      weakGrad u_flip U_src_pos y = s5_matOfIso R * weakGrad M.u U_src_neg (R y) * (s5_matOfIso R)ᵀ := by
    have h2 := hflip_raw.2; dsimp only at h2; rw [hflip_eq, hR_pre_src] at h2
    filter_upwards [h2] with y hy; simpa [hR_symm] using hy
  have hSn_img : (fun y => (0 : Euc N) + (1 : ℝ) • R.symm y) '' S_pos = S_neg := by
    ext z; simp only [zero_add, one_smul, hR_symm, mem_image, S_pos, S_neg, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩; simp only [hR_apply, s5_mkPair_proj, s5_mkPair_last]; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨R z, ?_, hR_inv z⟩; simp only [hR_apply, s5_mkPair_proj, s5_mkPair_last]; exact ⟨h1, by linarith, by linarith⟩
  have hQn_img : (fun y => (0 : Euc N) + (1 : ℝ) • R.symm y) '' Q_pos = Q_neg := by
    ext z; simp only [zero_add, one_smul, hR_symm, mem_image, Q_pos, Q_neg, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩; simp only [hR_apply, s5_mkPair_proj, s5_mkPair_last]; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨R z, ?_, hR_inv z⟩; simp only [hR_apply, s5_mkPair_proj, s5_mkPair_last]; exact ⟨h1, by linarith, by linarith⟩
  have hSp_meas : MeasurableSet S_pos :=
    ((isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))).measurableSet
  have hint_Sn : IntegrableOn (fun z => frobNormSq (symGrad M.u U_src_neg z)) S_neg volume :=
    (hloc_r.1.mono_set (hSn_sub_S.trans hS_sub_BrK)).congr
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hSn_sub_Usn hu_neg_mono.2] with x hx
          unfold symGrad; rw [hx])
  have hint_Sflip : IntegrableOn (fun y => frobNormSq (symGrad u_flip U_src_pos y)) S_pos volume := by
    have hpull : IntegrableOn (fun y => frobNormSq (symGrad M.u U_src_neg (R y))) S_pos volume := by
      have h1 := (s5_integrableOn_affine_sim R (0 : Euc N) zero_lt_one hSp_meas (f := fun z => frobNormSq (symGrad M.u U_src_neg z))).mp
        (by rw [hSn_img]; exact hint_Sn)
      simpa [hR_symm] using h1
    refine hpull.congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSp_sub_Usp hflip_wg] with y hy
    unfold symGrad; rw [hy, s5_symPart_conj, s5_frobNormSq_conj R]
  have hnit_neg_flip := s5_nitsche_inW12Loc_pos hN hr'_pos ha_pos hu_flip_w12 hint_Sflip
  let u_flip_ref : Euc N → Euc N := fun y =>
    if lastCoord hN y < a then nitscheReflect hN a (fun p => u_flip (mkPairEuc hN p.1 p.2)) (projHoriz hN y) (a - lastCoord hN y)
    else u_flip y
  let u_neg : Euc N → Euc N := fun z => R (u_flip_ref (R z))
  have hun_raw := s5_inW12Loc_affine_sim R (0 : Euc N) zero_lt_one (1 : ℝ) hUp_open hnit_neg_flip.1
  have hun_eq : (fun z => (1 : ℝ) • R (u_flip_ref ((0 : Euc N) + (1 : ℝ) • R.symm z))) = u_neg := funext fun z => by simp [u_neg, hR_symm]
  have hu_neg_w12 : InW12Loc u_neg U_neg := by
    have h1 := hun_raw.1; dsimp only at h1; rwa [hun_eq, hR_pre_ref] at h1
  have hu_neg_wg : ∀ᵐ z ∂(volume.restrict U_neg),
      weakGrad u_neg U_neg z = s5_matOfIso R * weakGrad u_flip_ref U_pos (R z) * (s5_matOfIso R)ᵀ := by
    have h2 := hun_raw.2; dsimp only at h2; rw [hun_eq, hR_pre_ref] at h2
    filter_upwards [h2] with z hz; simpa [hR_symm] using hz
  have hu_neg_eq_u_on_Sn : ∀ z : Euc N, lastCoord hN z ≤ -a → u_neg z = M.u z := fun z hz => by
    dsimp only [u_neg, u_flip_ref]
    have hge : ¬ (lastCoord hN (R z) < a) := by rw [hR_apply, s5_mkPair_last]; linarith
    simp only [hge, ↓reduceIte, u_flip, hR_inv]
  -- Assemble global competitor displacement utilde
  let utilde : Euc N → Euc N := fun x =>
    if x ∈ Q_ε ∧ 0 < lastCoord hN x then u_pos x
    else if x ∈ Q_ε ∧ lastCoord hN x < 0 then u_neg x
    else M.u x
  let U_out := Ω \ (Ktilde ∪ Q_cl)
  have hUout_open : IsOpen U_out := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hKt_closed
    have heq : U_out = Ω \ (F ∪ Q_cl) := by
      ext x; simp only [U_out, hKF, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
    rw [heq]; exact M.hΩ_open.sdiff (hF_cl.union hQ_cl_closed)
  have hUout_sub_ΩK : U_out ⊆ Ω \ M.K := fun x ⟨hxB, hxnot⟩ =>
    ⟨hxB, fun hxK => hxnot (by
      by_cases hxQ : x ∈ Q_ε
      · exact Or.inr ⟨le_of_lt hxQ.1, le_of_lt hxQ.2⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hxK, hxQ⟩)))⟩
  have hdom_eq : Ω \ Ktilde = U_out ∪ (U_pos ∪ U_neg) := by
    ext x; simp only [Set.mem_sdiff, mem_union, U_out, U_pos, U_neg, Ktilde, Q_cl, Q_ε, D_0, W_0, mem_ofPred_eq]
    constructor
    · rintro ⟨hxB, hxnot⟩
      by_cases hxQcl : ‖projHoriz hN x‖ ≤ r' ∧ |lastCoord hN x| ≤ a
      · right
        have hlt_r' : ‖projHoriz hN x‖ < r' := lt_of_le_of_ne hxQcl.1 fun heq => hxnot (Or.inr ⟨heq, hxQcl.2⟩)
        have hne0 : lastCoord hN x ≠ 0 := fun h0 => hxnot (Or.inl (Or.inr ⟨hxQcl.1, h0⟩))
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · right; refine ⟨hlt_r', ?_, hneg⟩; have := (abs_le.mp hxQcl.2).1; linarith
        · left; refine ⟨hlt_r', hpos, ?_⟩; have := (abs_le.mp hxQcl.2).2; linarith
      · left; exact ⟨hxB, fun h => h.elim hxnot hxQcl⟩
    · rintro (⟨hxB, hxnot⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩))
      · exact ⟨hxB, fun h => hxnot (Or.inl h)⟩
      · have hxBr : x ∈ Metric.ball (0 : Euc N) r := hcyl_in_Br x (le_of_lt h1) (by rw [abs_of_pos h2]; exact le_of_lt h3)
        refine ⟨hcb (Metric.ball_subset_closedBall hxBr), ?_⟩
        rintro ((⟨hxK, hxnotQ⟩ | ⟨_, h0⟩) | ⟨heq, _⟩)
        · have hslab := hK_slab x ⟨hxK, Metric.ball_subset_closedBall hxBr⟩
          exact hxnotQ ⟨h1, lt_trans hslab (by linarith)⟩
        · linarith
        · linarith
      · have hxBr : x ∈ Metric.ball (0 : Euc N) r := hcyl_in_Br x (le_of_lt h1) (by rw [abs_of_neg h3]; linarith)
        refine ⟨hcb (Metric.ball_subset_closedBall hxBr), ?_⟩
        rintro ((⟨hxK, hxnotQ⟩ | ⟨_, h0⟩) | ⟨heq, _⟩)
        · have hslab := hK_slab x ⟨hxK, Metric.ball_subset_closedBall hxBr⟩
          exact hxnotQ ⟨h1, lt_trans hslab (by linarith)⟩
        · linarith
        · linarith
  have hut_out : ∀ x ∈ U_out, utilde x = M.u x := fun x ⟨_, hxnot⟩ => by
    have hnotQ : x ∉ Q_ε := fun h => hxnot (Or.inr ⟨le_of_lt h.1, le_of_lt h.2⟩)
    dsimp only [utilde]; simp [hnotQ]
  have hut_pos : ∀ x ∈ U_pos, utilde x = u_pos x := fun x ⟨h1, h2, _⟩ => by
    dsimp only [utilde, u_pos]
    by_cases hlt : lastCoord hN x < a
    · have hxQ : x ∈ Q_ε := ⟨h1, by rw [abs_of_pos h2]; exact hlt⟩
      simp [hxQ, h2, hlt]
    · have hnotQ : x ∉ Q_ε := fun h => hlt (by have h2' := h.2; rw [abs_of_pos h2] at h2'; exact h2')
      simp [hnotQ, hlt]
  have hut_neg : ∀ x ∈ U_neg, utilde x = u_neg x := fun x ⟨h1, _, h3⟩ => by
    dsimp only [utilde]
    have hnotp : ¬ (0 < lastCoord hN x) := not_lt.mpr (le_of_lt h3)
    by_cases hlt : -a < lastCoord hN x
    · have hxQ : x ∈ Q_ε := ⟨h1, by rw [abs_of_neg h3]; linarith⟩
      simp [hxQ, hnotp, h3]
    · have hnotQ : x ∉ Q_ε := fun h => hlt (by have h2' := h.2; rw [abs_of_neg h3] at h2'; linarith)
      simp only [hnotQ, false_and, ↓reduceIte]
      exact (hu_neg_eq_u_on_Sn x (not_lt.mp hlt)).symm
  have hcongr_w12 : ∀ {U : Set (Euc N)} {f g : Euc N → Euc N}, IsOpen U → InW12Loc f U → (∀ x ∈ U, g x = f x) →
      InW12Loc g U ∧ ∀ᵐ x ∂(volume.restrict U), weakGrad g U x = weakGrad f U x := by
    intro U f g hU hf hfg
    have hsp := s5_weakGrad_spec hf
    have hG : HasWeakDerivOn g (weakGrad f U) U :=
      ⟨hsp.1.1.congr (ae_restrict_of_forall_mem hU.measurableSet fun x hx => (hfg x hx).symm), hsp.1.2.1,
       fun φ hφ i j => by
         rw [setIntegral_congr_fun hU.measurableSet fun x hx => by rw [hfg x hx]]
         exact hsp.1.2.2 φ hφ i j⟩
    have hg : InW12Loc g U := ⟨weakGrad f U, hG, fun K hK hKU =>
      ⟨(hsp.2 K hK hKU).1.congr_fun (fun x hx => by rw [hfg x (hKU hx)]) hK.measurableSet, (hsp.2 K hK hKU).2⟩⟩
    exact ⟨hg, s5_weakGrad_eq_ae hU hg hG⟩
  have hw_out := hcongr_w12 hUout_open (s5_inW12Loc_mono_open hΩK_open hUout_open hUout_sub_ΩK M.hu_w12).1 hut_out
  have hw_pos := hcongr_w12 hUp_open hnit_pos.1 hut_pos
  have hw_neg := hcongr_w12 hUn_open hu_neg_w12 hut_neg
  have hw_pn := s5_inW12Loc_union_open hUp_open hUn_open hw_pos.1 hw_neg.1
  have hw_all := s5_inW12Loc_union_open hUout_open (hUp_open.union hUn_open) hw_out.1 hw_pn.1
  have hut_w12 : InW12Loc utilde (Ω \ Ktilde) := by rw [hdom_eq]; exact hw_all.1
  have hQ_neg_int : IntegrableOn (fun z => frobNormSq (symGrad u_neg U_neg z)) Q_neg volume := by
    have h1 := (s5_integrableOn_affine_sim R (0 : Euc N) zero_lt_one hQp_open.measurableSet
      (f := fun z => frobNormSq (symGrad u_flip_ref U_pos (R z)))).mpr (by
        simpa [hR_symm, hR_inv] using hnit_neg_flip.2.2.1)
    rw [hQn_img] at h1
    refine h1.congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQn_sub_Un hu_neg_wg] with z hz
    unfold symGrad; rw [hz, s5_symPart_conj, s5_frobNormSq_conj R]
  have hQ_neg_82 : (∫ z in Q_neg, frobNormSq (symGrad u_neg U_neg z)) ≤
      82 * ∫ z in S_neg, frobNormSq (symGrad M.u U_src_neg z) := by
    have h1 : (∫ z in Q_neg, frobNormSq (symGrad u_neg U_neg z)) =
        ∫ y in Q_pos, frobNormSq (symGrad u_flip_ref U_pos y) := by
      have hae : ∀ᵐ z ∂(volume.restrict Q_neg),
          frobNormSq (symGrad u_neg U_neg z) = frobNormSq (symGrad u_flip_ref U_pos (R z)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hQn_sub_Un hu_neg_wg] with z hz
        unfold symGrad; rw [hz, s5_symPart_conj, s5_frobNormSq_conj R]
      rw [integral_congr_ae hae, ← hQn_img, s5_setIntegral_affine_sim R (0 : Euc N) zero_lt_one hQp_open.measurableSet]
      simp [hR_symm, hR_inv]
    have h2 : (∫ y in S_pos, frobNormSq (symGrad u_flip U_src_pos y)) =
        ∫ z in S_neg, frobNormSq (symGrad M.u U_src_neg z) := by
      have hae : ∀ᵐ y ∂(volume.restrict S_pos),
          frobNormSq (symGrad u_flip U_src_pos y) = frobNormSq (symGrad M.u U_src_neg (R y)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hSp_sub_Usp hflip_wg] with y hy
        unfold symGrad; rw [hy, s5_symPart_conj, s5_frobNormSq_conj R]
      rw [integral_congr_ae hae, ← hSn_img, s5_setIntegral_affine_sim R (0 : Euc N) zero_lt_one hSp_meas]
      simp [hR_symm]
    rw [h1, ← h2]; exact hnit_neg_flip.2.2.2
  have hB_out_sub_Uout : B_out ⊆ U_out := fun x ⟨hxBr, hxnot⟩ =>
    ⟨hcb (Metric.ball_subset_closedBall hxBr), fun h => by
      rcases h with ((⟨hxK, _⟩ | hxD) | hxW) | hxQcl
      · exact hxnot (Or.inl hxK)
      · exact hxnot (Or.inr ⟨hxD.1, by rw [hxD.2, abs_zero]; exact le_of_lt ha_pos⟩)
      · exact hxnot (Or.inr ⟨le_of_eq hxW.1, hxW.2⟩)
      · exact hxnot (Or.inr hxQcl)⟩
  have hBrKt_ae : (Metric.ball (0 : Euc N) r \ Ktilde : Set (Euc N)) =ᵐ[volume] (B_out ∪ Q_pos ∪ Q_neg) := by
    have hsub : B_out ∪ Q_pos ∪ Q_neg ⊆ Metric.ball (0 : Euc N) r \ Ktilde := by
      rintro x ((⟨hxBr, hxnot⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
      · refine ⟨hxBr, ?_⟩
        rintro ((⟨hxK, _⟩ | hxD) | hxW)
        · exact hxnot (Or.inl hxK)
        · exact hxnot (Or.inr ⟨hxD.1, by rw [hxD.2, abs_zero]; exact le_of_lt ha_pos⟩)
        · exact hxnot (Or.inr ⟨le_of_eq hxW.1, hxW.2⟩)
      · refine ⟨hQ_sub_Br ⟨h1, by rw [abs_of_pos h2]; exact h3⟩, ?_⟩
        rintro ((⟨_, hxnotQ⟩ | ⟨_, h0⟩) | ⟨heq, _⟩)
        · exact hxnotQ ⟨h1, by rw [abs_of_pos h2]; exact h3⟩
        · linarith
        · linarith
      · refine ⟨hQ_sub_Br ⟨h1, by rw [abs_of_neg h3]; linarith⟩, ?_⟩
        rintro ((⟨_, hxnotQ⟩ | ⟨_, h0⟩) | ⟨heq, _⟩)
        · exact hxnotQ ⟨h1, by rw [abs_of_neg h3]; linarith⟩
        · linarith
        · linarith
    have hdiff_sub : (Metric.ball (0 : Euc N) r \ Ktilde) \ (B_out ∪ Q_pos ∪ Q_neg) ⊆
        { x : Euc N | lastCoord hN x = a } ∪ { x : Euc N | lastCoord hN x = -a } := by
      rintro x ⟨⟨hxBr, hxnot⟩, hxnotU⟩
      by_cases hxQcl : ‖projHoriz hN x‖ ≤ r' ∧ |lastCoord hN x| ≤ a
      · have hlt_r' : ‖projHoriz hN x‖ < r' := lt_of_le_of_ne hxQcl.1 fun heq => hxnot (Or.inr ⟨heq, hxQcl.2⟩)
        have hne0 : lastCoord hN x ≠ 0 := fun h0 => hxnot (Or.inl (Or.inr ⟨hxQcl.1, h0⟩))
        rcases lt_or_eq_of_le hxQcl.2 with ha_lt | ha_eq
        · exfalso
          rcases lt_or_gt_of_ne hne0 with hneg | hpos
          · exact hxnotU (Or.inr ⟨hlt_r', by rw [abs_of_neg hneg] at ha_lt; linarith, hneg⟩)
          · exact hxnotU (Or.inl (Or.inr ⟨hlt_r', hpos, by rw [abs_of_pos hpos] at ha_lt; exact ha_lt⟩))
        · rcases eq_or_eq_neg_of_abs_eq ha_eq with hpos | hneg
          · exact Or.inl hpos
          · exact Or.inr hneg
      · exfalso
        exact hxnotU (Or.inl (Or.inl ⟨hxBr, fun h => h.elim
          (fun hxK => hxnot (Or.inl (Or.inl ⟨hxK, fun hq => hxQcl ⟨le_of_lt hq.1, le_of_lt hq.2⟩⟩))) hxQcl⟩))
    have hnull : volume ((Metric.ball (0 : Euc N) r \ Ktilde) \ (B_out ∪ Q_pos ∪ Q_neg)) = 0 :=
      measure_mono_null hdiff_sub (measure_union_null (s5_volume_hyperplane_zero hN a) (s5_volume_hyperplane_zero hN (-a)))
    exact (MeasureTheory.ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub], hnull⟩).symm
  have hwg_all_out : ∀ᵐ x ∂(volume.restrict B_out),
      weakGrad utilde (Ω \ Ktilde) x = weakGrad M.u (Ω \ M.K) x := by
    have h1 : ∀ᵐ x ∂(volume.restrict U_out),
        weakGrad utilde (Ω \ Ktilde) x = weakGrad utilde U_out x := by
      have := hw_all.2.1; simp only [hdom_eq]; exact this
    have h2 := hw_out.2
    have h3 := (s5_inW12Loc_mono_open hΩK_open hUout_open hUout_sub_ΩK M.hu_w12).2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_out_sub_Uout h1,
      ae_restrict_of_ae_restrict_of_subset hB_out_sub_Uout h2,
      ae_restrict_of_ae_restrict_of_subset hB_out_sub_Uout h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hwg_all_pos : ∀ᵐ x ∂(volume.restrict Q_pos),
      weakGrad utilde (Ω \ Ktilde) x = weakGrad u_pos U_pos x := by
    have h1 : ∀ᵐ x ∂(volume.restrict (U_pos ∪ U_neg)),
        weakGrad utilde (Ω \ Ktilde) x = weakGrad utilde (U_pos ∪ U_neg) x := by
      have := hw_all.2.2; simp only [hdom_eq]; exact this
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hQp_sub_Up.trans subset_union_left) h1,
      ae_restrict_of_ae_restrict_of_subset hQp_sub_Up hw_pn.2.1,
      ae_restrict_of_ae_restrict_of_subset hQp_sub_Up hw_pos.2] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hwg_all_neg : ∀ᵐ x ∂(volume.restrict Q_neg),
      weakGrad utilde (Ω \ Ktilde) x = weakGrad u_neg U_neg x := by
    have h1 : ∀ᵐ x ∂(volume.restrict (U_pos ∪ U_neg)),
        weakGrad utilde (Ω \ Ktilde) x = weakGrad utilde (U_pos ∪ U_neg) x := by
      have := hw_all.2.2; simp only [hdom_eq]; exact this
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hQn_sub_Un.trans subset_union_right) h1,
      ae_restrict_of_ae_restrict_of_subset hQn_sub_Un hw_pn.2.2,
      ae_restrict_of_ae_restrict_of_subset hQn_sub_Un hw_neg.2] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hBout_sub_BrK : B_out ⊆ Metric.ball (0 : Euc N) r \ M.K := fun x ⟨hx1, hx2⟩ => ⟨hx1, fun h => hx2 (Or.inl h)⟩
  have hint_ut_out : IntegrableOn (fun x => frobNormSq (symGrad utilde (Ω \ Ktilde) x)) B_out volume :=
    (hloc_r.1.mono_set hBout_sub_BrK).congr (by filter_upwards [hwg_all_out] with x hx; unfold symGrad; rw [hx])
  have hint_ut_pos : IntegrableOn (fun x => frobNormSq (symGrad utilde (Ω \ Ktilde) x)) Q_pos volume :=
    hnit_pos.2.2.1.congr (by filter_upwards [hwg_all_pos] with x hx; unfold symGrad; rw [hx])
  have hint_ut_neg : IntegrableOn (fun x => frobNormSq (symGrad utilde (Ω \ Ktilde) x)) Q_neg volume :=
    hQ_neg_int.congr (by filter_upwards [hwg_all_neg] with x hx; unfold symGrad; rw [hx])
  have hint_ut_BrKt : IntegrableOn (fun x => frobNormSq (symGrad utilde (Ω \ Ktilde) x))
      (Metric.ball (0 : Euc N) r \ Ktilde) volume :=
    ((hint_ut_out.union hint_ut_pos).union hint_ut_neg).congr_set_ae hBrKt_ae
  have hsym_idem : ∀ A : Mat N, symPart (symPart A) = symPart A := fun A => by
    ext i j; simp [symPart, Matrix.transpose_apply]; ring
  have hed_ut_BrKt : IntegrableOn (fun x => elasticDensity CE' utilde (Ω \ Ktilde) x)
      (Metric.ball (0 : Euc N) r \ Ktilde) volume := by
    refine (hint_ut_BrKt.const_mul CE'.C₀).mono'
      (s5_aestronglyMeasurable_elasticDensity CE' hut_w12
        (Set.sdiff_subset_sdiff_left (Metric.ball_subset_closedBall.trans hcb)))
      (Filter.Eventually.of_forall fun x => ?_)
    have hnn := CE'.coercive (symGrad utilde (Ω \ Ktilde) x)
    have hle := CE'.bounded (symGrad utilde (Ω \ Ktilde) x)
    dsimp only [elasticDensity]
    unfold symGrad at hnn hle ⊢
    rw [hsym_idem] at hnn hle
    have hfn : 0 ≤ frobNormSq (symPart (weakGrad utilde (Ω \ Ktilde) x)) := s5_frobNormSq_nonneg _
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg (le_of_lt CE'.hc₀) hfn) hnn)]
    exact hle
  have hdisj_op : Disjoint B_out Q_pos := Set.disjoint_left.mpr fun x ⟨_, hxnot⟩ hxQp =>
    hxnot (Or.inr ⟨le_of_lt hxQp.1, by rw [abs_of_pos hxQp.2.1]; exact le_of_lt hxQp.2.2⟩)
  have hdisj_on : Disjoint B_out Q_neg := Set.disjoint_left.mpr fun x ⟨_, hxnot⟩ hxQn =>
    hxnot (Or.inr ⟨le_of_lt hxQn.1, by rw [abs_of_neg hxQn.2.2]; linarith [hxQn.2.1]⟩)
  have hdisj_pn : Disjoint Q_pos Q_neg := Set.disjoint_left.mpr fun x hxQp hxQn => by linarith [hxQp.2.1, hxQn.2.2]
  have hed_ut_union : IntegrableOn (fun y => elasticDensity CE' utilde (Ω \ Ktilde) y)
      (B_out ∪ Q_pos ∪ Q_neg) volume := hed_ut_BrKt.congr_set_ae hBrKt_ae.symm
  have hRHS_el_split : (∫ y in Metric.ball (0 : Euc N) r \ Ktilde, elasticDensity CE' utilde (Ω \ Ktilde) y) =
      (∫ y in B_out, elasticDensity CE' M.u (Ω \ M.K) y) +
      (∫ y in Q_pos, elasticDensity CE' utilde (Ω \ Ktilde) y) +
      (∫ y in Q_neg, elasticDensity CE' utilde (Ω \ Ktilde) y) := by
    rw [setIntegral_congr_set hBrKt_ae,
      setIntegral_union (hdisj_on.union_left hdisj_pn) hQn_open.measurableSet
        (hed_ut_union.mono_set subset_union_left) (hed_ut_union.mono_set subset_union_right),
      setIntegral_union hdisj_op hQp_open.measurableSet
        (hed_ut_union.mono_set (subset_union_left.trans subset_union_left))
        (hed_ut_union.mono_set (subset_union_right.trans subset_union_left))]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [hwg_all_out] with y hy
    unfold elasticDensity symGrad; rw [hy]
  have hC₀_nn : 0 ≤ CE'.C₀ := le_of_lt (lt_of_lt_of_le CE'.hc₀ CE'.hC₀)
  have hQ_pos_el : (∫ y in Q_pos, elasticDensity CE' utilde (Ω \ Ktilde) y) ≤
      82 * CE'.C₀ * ∫ y in S_pos, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
    have h1 : (∫ y in Q_pos, elasticDensity CE' utilde (Ω \ Ktilde) y) ≤
        CE'.C₀ * ∫ y in Q_pos, frobNormSq (symGrad u_pos U_pos y) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hed_ut_union.mono_set (subset_union_right.trans subset_union_left))
        (hnit_pos.2.2.1.const_mul CE'.C₀) ?_
      filter_upwards [hwg_all_pos] with y hy
      dsimp only [elasticDensity, symGrad]; rw [hy]
      have hle := CE'.bounded (symPart (weakGrad u_pos U_pos y))
      rwa [hsym_idem] at hle
    have hSp_eq : (∫ y in S_pos, frobNormSq (symGrad M.u U_src_pos y)) =
        ∫ y in S_pos, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSp_sub_Usp hu_pos_mono.2] with y hy
      unfold symGrad; rw [hy]
    calc (∫ y in Q_pos, elasticDensity CE' utilde (Ω \ Ktilde) y)
        ≤ CE'.C₀ * ∫ y in Q_pos, frobNormSq (symGrad u_pos U_pos y) := h1
      _ ≤ CE'.C₀ * (82 * ∫ y in S_pos, frobNormSq (symGrad M.u U_src_pos y)) :=
          mul_le_mul_of_nonneg_left hnit_pos.2.2.2 hC₀_nn
      _ = 82 * CE'.C₀ * ∫ y in S_pos, frobNormSq (symGrad M.u (Ω \ M.K) y) := by rw [hSp_eq]; ring
  have hQ_neg_el : (∫ y in Q_neg, elasticDensity CE' utilde (Ω \ Ktilde) y) ≤
      82 * CE'.C₀ * ∫ y in S_neg, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
    have h1 : (∫ y in Q_neg, elasticDensity CE' utilde (Ω \ Ktilde) y) ≤
        CE'.C₀ * ∫ y in Q_neg, frobNormSq (symGrad u_neg U_neg y) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hed_ut_union.mono_set subset_union_right)
        (hQ_neg_int.const_mul CE'.C₀) ?_
      filter_upwards [hwg_all_neg] with y hy
      dsimp only [elasticDensity, symGrad]; rw [hy]
      have hle := CE'.bounded (symPart (weakGrad u_neg U_neg y))
      rwa [hsym_idem] at hle
    have hSn_eq : (∫ y in S_neg, frobNormSq (symGrad M.u U_src_neg y)) =
        ∫ y in S_neg, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSn_sub_Usn hu_neg_mono.2] with y hy
      unfold symGrad; rw [hy]
    calc (∫ y in Q_neg, elasticDensity CE' utilde (Ω \ Ktilde) y)
        ≤ CE'.C₀ * ∫ y in Q_neg, frobNormSq (symGrad u_neg U_neg y) := h1
      _ ≤ CE'.C₀ * (82 * ∫ y in S_neg, frobNormSq (symGrad M.u U_src_neg y)) :=
          mul_le_mul_of_nonneg_left hQ_neg_82 hC₀_nn
      _ = 82 * CE'.C₀ * ∫ y in S_neg, frobNormSq (symGrad M.u (Ω \ M.K) y) := by rw [hSn_eq]; ring
  have hS_sum : (∫ y in S_pos, frobNormSq (symGrad M.u (Ω \ M.K) y)) +
      (∫ y in S_neg, frobNormSq (symGrad M.u (Ω \ M.K) y)) ≤
      ∫ y in S_ε \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
    have hSn_meas : MeasurableSet S_neg :=
      ((isOpen_lt hproj_cont.norm continuous_const).inter ((isOpen_lt continuous_const hlast_cont).inter (isOpen_lt hlast_cont continuous_const))).measurableSet
    have hdisj_S : Disjoint S_pos S_neg := Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.1, h2.2.2]
    rw [← setIntegral_union hdisj_S hSn_meas
      (hloc_r.1.mono_set (hSp_sub_S.trans hS_sub_BrK)) (hloc_r.1.mono_set (hSn_sub_S.trans hS_sub_BrK))]
    exact setIntegral_mono_set (hloc_r.1.mono_set hS_sub_BrK)
      (Filter.Eventually.of_forall fun _ => s5_frobNormSq_nonneg _)
      (Filter.Eventually.of_forall (union_subset hSp_sub_S hSn_sub_S))
  refine ⟨utilde, hKt_closed, hut_w12, hint_ut_BrKt, fun x hx => by dsimp only [utilde]; simp [hx], ?_⟩
  rw [hRHS_el_split]
  have h82C : 0 ≤ 82 * CE'.C₀ := by linarith
  have hsum : (∫ y in Q_pos, elasticDensity CE' utilde (Ω \ Ktilde) y) +
      (∫ y in Q_neg, elasticDensity CE' utilde (Ω \ Ktilde) y) ≤
      82 * CE'.C₀ * ∫ y in S_ε \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
    calc _ ≤ (82 * CE'.C₀ * ∫ y in S_pos, frobNormSq (symGrad M.u (Ω \ M.K) y)) +
            (82 * CE'.C₀ * ∫ y in S_neg, frobNormSq (symGrad M.u (Ω \ M.K) y)) := add_le_add hQ_pos_el hQ_neg_el
      _ = 82 * CE'.C₀ * ((∫ y in S_pos, frobNormSq (symGrad M.u (Ω \ M.K) y)) +
            (∫ y in S_neg, frobNormSq (symGrad M.u (Ω \ M.K) y))) := by ring
      _ ≤ 82 * CE'.C₀ * ∫ y in S_ε \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y) :=
          mul_le_mul_of_nonneg_left hS_sum h82C
  linarith

/-- **Step 2 Nitsche competitor inequality** on a flat ball `closedBall 0 r ⊆ Ω`:
for any Griffith almost-minimizer `M` on open `Ω` (with arbitrary elasticity tensor `CE'` and gauge `h`),
if `M.K ∩ closedBall 0 r ⊆ {|x_N| < (1/2) ε r'}` (`r' = (1 - 10 ε) r`, `ε ∈ (0, 1/30)`), then
`H^{N-1}(M.K ∩ B(0, (1 - 11 ε) r)) ≤ 82 * CE'.C₀ * ∫_{S_ε} |e(u)|^2 + ω_{N-1} r^{N-1} + cWall ε r^{N-1} + h(r) r^{N-1}`. -/
private lemma s5_nitsche_competitor_bound {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {Ω : Set (Euc N)} {CE' : ElasticityTensor N} {h : Gauge}
    (M : GriffithAlmostMinimizer Ω CE' h)
    {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1 / 30)
    (hcb : Metric.closedBall (0 : Euc N) r ⊆ Ω)
    (hK_slab : ∀ x ∈ M.K ∩ Metric.closedBall (0 : Euc N) r, |lastCoord hN x| < (1 / 2) * ε * ((1 - 10 * ε) * r)) :
    let r' := (1 - 10 * ε) * r
    let S_ε := { x : Euc N | ‖projHoriz hN x‖ ≤ r' ∧ ε * r' ≤ |lastCoord hN x| ∧ |lastCoord hN x| ≤ 3 * (ε * r') }
    (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (0 : Euc N) ((1 - 11 * ε) * r))).toReal ≤
      82 * CE'.C₀ * (∫ x in S_ε \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) x)) +
        unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + h.val r * r ^ (N - 1) := by
  intro r' S_ε
  set a := ε * r'
  have hr'_pos : 0 < r' := mul_pos (by linarith) hr
  have ha_pos : 0 < a := mul_pos hε0 hr'_pos
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  let Q_ε := { x : Euc N | ‖projHoriz hN x‖ < r' ∧ |lastCoord hN x| < a }
  let Q_cl := { x : Euc N | ‖projHoriz hN x‖ ≤ r' ∧ |lastCoord hN x| ≤ a }
  let D_0 := { x : Euc N | ‖projHoriz hN x‖ ≤ r' ∧ lastCoord hN x = 0 }
  let W_0 := { x : Euc N | ‖projHoriz hN x‖ = r' ∧ |lastCoord hN x| ≤ a }
  let Ktilde := (M.K \ Q_ε) ∪ D_0 ∪ W_0
  let B_out := Metric.ball (0 : Euc N) r \ (M.K ∪ Q_cl)
  have hQ_open : IsOpen Q_ε := (isOpen_lt hproj_cont.norm continuous_const).inter (isOpen_lt hlast_cont.abs continuous_const)
  have hcyl_in_Br : ∀ x : Euc N, ‖projHoriz hN x‖ ≤ r' → |lastCoord hN x| ≤ 3 * a → x ∈ Metric.ball (0 : Euc N) r := by
    intro x h1 h2
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < r ^ 2 := by
      rw [s5_norm_sq_split hN]
      have h1sq : ‖projHoriz hN x‖ ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : (lastCoord hN x) ^ 2 ≤ (3 * a) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hfac : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) < 1 := by
        have : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) - 1 = ε * (-20 + 109 * ε - 180 * ε ^ 2 + 900 * ε ^ 3) := by ring
        nlinarith [sq_nonneg ε]
      have hsum : r' ^ 2 + (3 * a) ^ 2 = (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) * r ^ 2 := by dsimp only [a, r']; ring
      nlinarith [sq_pos_of_pos hr]
    nlinarith [norm_nonneg x]
  have hQ_sub_Br : Q_ε ⊆ Metric.ball (0 : Euc N) r := fun x hx => hcyl_in_Br x (le_of_lt hx.1) (by linarith [hx.2])
  have hD0_sub_Br : D_0 ⊆ Metric.ball (0 : Euc N) r := fun x hx => hcyl_in_Br x hx.1 (by rw [hx.2, abs_zero]; linarith)
  have hW0_sub_Br : W_0 ⊆ Metric.ball (0 : Euc N) r := fun x hx => hcyl_in_Br x (le_of_eq hx.1) (by linarith [hx.2])
  obtain ⟨utilde, hKt_closed, hut_w12, hint_ut_BrKt, hut_eq, hel_ut⟩ :=
    s5_nitsche_competitor_pair hN M hr hε0 hε1 hcb hK_slab
  have hloc_r := M.hloc_fin (Metric.ball (0 : Euc N) r) Metric.isOpen_ball
    (by rw [closure_ball (0 : Euc N) (ne_of_gt hr)]; exact hcb)
    (by rw [closure_ball (0 : Euc N) (ne_of_gt hr)]; exact isCompact_closedBall _ _)
  -- H^{N-1} bounds for D_0, W_0, Ktilde ∩ B(0, r)
  let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have hD0_le : hausdorffEuc (N - 1) D_0 ≤ ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1)) := by
    have hD0_sub_hp : D_0 ⊆ hyperplane (0 : Euc N) e_last ∩ Metric.ball (0 : Euc N) r := fun x hx =>
      ⟨by change inner ℝ (x - 0) e_last = 0; rw [sub_zero, s5_inner_eN]; exact hx.2, hD0_sub_Br hx⟩
    calc hausdorffEuc (N - 1) D_0
        ≤ hausdorffEuc (N - 1) (hyperplane (0 : Euc N) e_last ∩ Metric.ball (0 : Euc N) r) := measure_mono hD0_sub_hp
      _ = ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1)) :=
          (ext.afp00_hausdorff_disk_sphere 0 e_last r hr (by rw [Metric.mem_sphere, dist_zero_right]; exact s5_eN_norm hN)).1
  have hW0_le : hausdorffEuc (N - 1) W_0 ≤ ENNReal.ofReal (s5_cWall N * ε * r ^ (N - 1)) := by
    have h1 := s5_hausdorffEuc_cyl_wall_le hN hr'_pos (le_of_lt ha_pos)
    refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
    have hpow : a * r' ^ (N - 2) = ε * r' ^ (N - 1) := by
      have hNm1 : N - 1 = (N - 2) + 1 := by omega
      rw [hNm1, pow_succ]; dsimp only [a]; ring
    have hr'_le_r : r' ≤ r := by dsimp only [r']; nlinarith
    have hpow_le : r' ^ (N - 1) ≤ r ^ (N - 1) := pow_le_pow_left₀ (le_of_lt hr'_pos) hr'_le_r (N - 1)
    have hcW : 0 ≤ s5_cWall N := le_of_lt (s5_cWall_pos hN)
    calc s5_cWall N * a * r' ^ (N - 2)
        = s5_cWall N * (a * r' ^ (N - 2)) := by ring
      _ = s5_cWall N * ε * r' ^ (N - 1) := by rw [hpow]; ring
      _ ≤ s5_cWall N * ε * r ^ (N - 1) := mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hcW (le_of_lt hε0))
  have hKt_inter_eq : Ktilde ∩ Metric.ball (0 : Euc N) r = ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) ∪ D_0 ∪ W_0 := by
    ext x; simp only [Ktilde, mem_inter_iff, mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨((⟨hxK, hxQ⟩ | hxD) | hxW), hxBr⟩
      · exact Or.inl (Or.inl ⟨⟨hxK, hxBr⟩, hxQ⟩)
      · exact Or.inl (Or.inr hxD)
      · exact Or.inr hxW
    · rintro ((⟨⟨hxK, hxBr⟩, hxQ⟩ | hxD) | hxW)
      · exact ⟨Or.inl (Or.inl ⟨hxK, hxQ⟩), hxBr⟩
      · exact ⟨Or.inl (Or.inr hxD), hD0_sub_Br hxD⟩
      · exact ⟨Or.inr hxW, hW0_sub_Br hxW⟩
  have hKt_H_le : hausdorffEuc (N - 1) (Ktilde ∩ Metric.ball (0 : Euc N) r) ≤
      hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) +
        ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1)) +
        ENNReal.ofReal (s5_cWall N * ε * r ^ (N - 1)) := by
    rw [hKt_inter_eq]
    calc hausdorffEuc (N - 1) (((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) ∪ D_0 ∪ W_0)
        ≤ hausdorffEuc (N - 1) (((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) ∪ D_0) + hausdorffEuc (N - 1) W_0 :=
          measure_union_le _ _
      _ ≤ hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) + hausdorffEuc (N - 1) D_0 +
          hausdorffEuc (N - 1) W_0 := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) +
          ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1)) +
          ENNReal.ofReal (s5_cWall N * ε * r ^ (N - 1)) := add_le_add (add_le_add le_rfl hD0_le) hW0_le
  have hKdiff_lt_top : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hloc_r.2
  have hKt_lt_top : hausdorffEuc (N - 1) (Ktilde ∩ Metric.ball (0 : Euc N) r) < ⊤ :=
    lt_of_le_of_lt hKt_H_le (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hKdiff_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩)
  have hKt_outside : Ktilde \ Metric.ball (0 : Euc N) r = M.K \ Metric.ball (0 : Euc N) r := by
    ext x; simp only [Ktilde, Set.mem_sdiff, mem_union]
    constructor
    · rintro ⟨((⟨hxK, _⟩ | hxD) | hxW), hxBr⟩
      · exact ⟨hxK, hxBr⟩
      · exact absurd (hD0_sub_Br hxD) hxBr
      · exact absurd (hW0_sub_Br hxW) hxBr
    · rintro ⟨hxK, hxBr⟩
      exact ⟨Or.inl (Or.inl ⟨hxK, fun hxQ => hxBr (hQ_sub_Br hxQ)⟩), hxBr⟩
  have hut_outside : ∀ᵐ y ∂(volume.restrict (Ω \ (M.K ∪ Metric.ball (0 : Euc N) r))),
      utilde y = M.u y := by
    refine ae_restrict_of_forall_mem (M.hΩ_open.measurableSet.diff ?_) fun y ⟨_, hy⟩ => ?_
    · obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
      have hKm : MeasurableSet M.K := by rw [hKF]; exact hF_cl.measurableSet.inter M.hΩ_open.measurableSet
      exact hKm.union Metric.isOpen_ball.measurableSet
    · exact hut_eq y fun h => hy (Or.inr (hQ_sub_Br h))
  have hmin := M.halmost_min 0 r hr hcb ⟨utilde, Ktilde, hKt_closed, hut_w12⟩
    hKt_outside hut_outside hint_ut_BrKt hKt_lt_top
  dsimp only at hmin
  -- Lower bound LHS elastic energy by ∫_{B_out}
  have hsym_idem : ∀ A : Mat N, symPart (symPart A) = symPart A := fun A => by
    ext i j; simp [symPart, Matrix.transpose_apply]; ring
  have hed_M_BrK : IntegrableOn (fun x => elasticDensity CE' M.u (Ω \ M.K) x)
      (Metric.ball (0 : Euc N) r \ M.K) volume := by
    refine (hloc_r.1.const_mul CE'.C₀).mono'
      (s5_aestronglyMeasurable_elasticDensity CE' M.hu_w12
        (Set.sdiff_subset_sdiff_left (Metric.ball_subset_closedBall.trans hcb)))
      (Filter.Eventually.of_forall fun x => ?_)
    have hnn := CE'.coercive (symGrad M.u (Ω \ M.K) x)
    have hle := CE'.bounded (symGrad M.u (Ω \ M.K) x)
    dsimp only [elasticDensity]
    unfold symGrad at hnn hle ⊢; rw [hsym_idem] at hnn hle
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg (le_of_lt CE'.hc₀) (s5_frobNormSq_nonneg _)) hnn)]
    exact hle
  have hLHS_el : (∫ y in B_out, elasticDensity CE' M.u (Ω \ M.K) y) ≤
      ∫ y in Metric.ball (0 : Euc N) r \ M.K, elasticDensity CE' M.u (Ω \ M.K) y := by
    refine setIntegral_mono_set hed_M_BrK ?_ (Filter.Eventually.of_forall fun x ⟨hx1, hx2⟩ => ⟨hx1, fun h => hx2 (Or.inl h)⟩)
    exact Filter.Eventually.of_forall fun y => by
      change 0 ≤ elasticDensity CE' M.u (Ω \ M.K) y
      have hnn := CE'.coercive (symGrad M.u (Ω \ M.K) y)
      exact le_trans (mul_nonneg (le_of_lt CE'.hc₀) (s5_frobNormSq_nonneg _)) hnn
  have hK_split : (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (0 : Euc N) r)).toReal =
      (hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε)).toReal +
      (hausdorffEuc (N - 1) (M.K ∩ Q_ε)).toReal := by
    have hK_meas_inter : hausdorffEuc (N - 1) (M.K ∩ Metric.ball (0 : Euc N) r) =
        hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε) + hausdorffEuc (N - 1) (M.K ∩ Q_ε) := by
      have h1 := measure_inter_add_sdiff (M.K ∩ Metric.ball (0 : Euc N) r) hQ_open.measurableSet (μ := hausdorffEuc (N - 1))
      have h2 : (M.K ∩ Metric.ball (0 : Euc N) r) ∩ Q_ε = M.K ∩ Q_ε := by
        ext x; simp only [mem_inter_iff]; exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, hQ_sub_Br c⟩, c⟩⟩
      rw [h2, add_comm] at h1; exact h1.symm
    have hKQ_lt : hausdorffEuc (N - 1) (M.K ∩ Q_ε) < ⊤ :=
      lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ hQ_sub_Br)) hloc_r.2
    rw [hK_meas_inter, ENNReal.toReal_add hKdiff_lt_top.ne hKQ_lt.ne]
  have hKt_toReal : (hausdorffEuc (N - 1) (Ktilde ∩ Metric.ball (0 : Euc N) r)).toReal ≤
      (hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) r) \ Q_ε)).toReal +
        unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) := by
    have hnn1 : 0 ≤ unitBallVol (N - 1) * r ^ (N - 1) := mul_nonneg (le_of_lt (s5_unitBallVol_pos _)) (pow_nonneg (le_of_lt hr) _)
    have hnn2 : 0 ≤ s5_cWall N * ε * r ^ (N - 1) := mul_nonneg (mul_nonneg (le_of_lt (s5_cWall_pos hN)) (le_of_lt hε0)) (pow_nonneg (le_of_lt hr) _)
    have hle := ENNReal.toReal_mono
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hKdiff_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩).ne hKt_H_le
    rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hKdiff_lt_top, ENNReal.ofReal_lt_top⟩).ne ENNReal.ofReal_lt_top.ne,
      ENNReal.toReal_add hKdiff_lt_top.ne ENNReal.ofReal_lt_top.ne,
      ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hle
    exact hle
  have hinner_sub : M.K ∩ Metric.ball (0 : Euc N) ((1 - 11 * ε) * r) ⊆ M.K ∩ Q_ε := by
    rintro x ⟨hxK, hxB⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB
    have hx_lt_r' : ‖x‖ < r' := lt_trans hxB (by dsimp only [r']; nlinarith)
    have hx_cb : x ∈ Metric.closedBall (0 : Euc N) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [r'] at hx_lt_r'; nlinarith
    have hproj_le : ‖projHoriz hN x‖ ≤ ‖x‖ := by
      have hsq : ‖projHoriz hN x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [s5_norm_sq_split hN]; linarith [sq_nonneg (lastCoord hN x)]
      nlinarith [norm_nonneg (projHoriz hN x), norm_nonneg x]
    have hslab := hK_slab x ⟨hxK, hx_cb⟩
    exact ⟨hxK, lt_of_le_of_lt hproj_le hx_lt_r', lt_trans hslab (by dsimp only [a, r']; linarith)⟩
  have hKQ_lt : hausdorffEuc (N - 1) (M.K ∩ Q_ε) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ hQ_sub_Br)) hloc_r.2
  have hinner_le : (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (0 : Euc N) ((1 - 11 * ε) * r))).toReal ≤
      (hausdorffEuc (N - 1) (M.K ∩ Q_ε)).toReal := ENNReal.toReal_mono hKQ_lt.ne (measure_mono hinner_sub)
  linarith [hmin, hLHS_el, hel_ut, hK_split, hKt_toReal, hinner_le]

/-- Helper: change-of-variables for the rotated Nitsche strip energy integral. -/
private lemma s5_step2_nitsche_integral_eq {N : ℕ}
    {Ω : Set (Euc N)} {CE' : ElasticityTensor N} {h : Gauge}
    (M : GriffithAlmostMinimizer Ω CE' h)
    (hB1_sub : Metric.ball (0 : Euc N) 1 ⊆ Ω)
    {x₀ : Euc N} (R₀ : Euc N ≃ₗᵢ[ℝ] Euc N)
    {S_ε : Set (Euc N)} (hSε_cpct : IsCompact S_ε)
    (hSorig_sub_B1 : (fun y => x₀ + (1 : ℝ) • R₀.symm y) '' S_ε ⊆ Metric.ball (0 : Euc N) 1)
    {Mk'K : Set (Euc N)} {Mk'u : Euc N → Euc N}
    (hMk'_K : Mk'K = (fun y => x₀ + (1 : ℝ) • R₀.symm y) ⁻¹' M.K)
    (hMk'_u : Mk'u = fun y => (Real.sqrt 1)⁻¹ • R₀ (M.u (x₀ + (1 : ℝ) • R₀.symm y))) :
    let T₀ : Euc N → Euc N := fun y => x₀ + (1 : ℝ) • R₀.symm y
    let S_orig := T₀ '' S_ε
    (∫ w in S_ε \ Mk'K, frobNormSq (symGrad Mk'u (T₀ ⁻¹' Ω \ Mk'K) w)) =
      ∫ x in S_orig \ (M.K ∩ Metric.ball (0 : Euc N) 1),
        frobNormSq (symGrad M.u (Metric.ball (0 : Euc N) 1 \ (M.K ∩ Metric.ball (0 : Euc N) 1)) x) := by
  intro T₀ S_orig
  have hT₀_cont : Continuous T₀ := by dsimp only [T₀]; fun_prop
  have hS_img : T₀ '' (S_ε \ Mk'K) = S_orig \ (M.K ∩ Metric.ball (0 : Euc N) 1) := by
    rw [hMk'_K]; ext z; simp only [S_orig, mem_image, Set.mem_sdiff, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨w, ⟨hwS, hwK⟩, rfl⟩; exact ⟨⟨w, hwS, rfl⟩, fun h => hwK h.1⟩
    · rintro ⟨⟨w, hwS, rfl⟩, hzK⟩
      exact ⟨w, ⟨hwS, fun hwK => hzK ⟨hwK, hSorig_sub_B1 ⟨w, hwS, rfl⟩⟩⟩, rfl⟩
  have hΩK_open : IsOpen (Ω \ M.K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    have heq : Ω \ M.K = Ω \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact M.hΩ_open.sdiff hF_cl
  have hB1K_eq : Metric.ball (0 : Euc N) 1 \ (M.K ∩ Metric.ball (0 : Euc N) 1) =
      Metric.ball (0 : Euc N) 1 \ M.K := by ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have hB1K_open : IsOpen (Metric.ball (0 : Euc N) 1 \ M.K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    have heq : Metric.ball (0 : Euc N) 1 \ M.K = Metric.ball (0 : Euc N) 1 \ F := by
      ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hmono := s5_inW12Loc_mono_open hΩK_open hB1K_open (Set.sdiff_subset_sdiff_left hB1_sub) M.hu_w12
  have hMk'_w12 := s5_inW12Loc_affine_sim R₀ x₀ zero_lt_one (Real.sqrt 1)⁻¹ hΩK_open M.hu_w12
  have hSK_meas : MeasurableSet (S_ε \ Mk'K) := by
    rw [hMk'_K]
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    have hKm : MeasurableSet (T₀ ⁻¹' M.K) := by
      rw [hKF, Set.preimage_inter]
      exact (hF_cl.preimage hT₀_cont).measurableSet.inter (M.hΩ_open.preimage hT₀_cont).measurableSet
    exact hSε_cpct.measurableSet.diff hKm
  have hsub_dom : S_ε \ T₀ ⁻¹' M.K ⊆ T₀ ⁻¹' (Ω \ M.K) := fun w ⟨hwS, hwK⟩ =>
    ⟨hB1_sub (hSorig_sub_B1 ⟨w, hwS, rfl⟩), hwK⟩
  have hTpre_eq : T₀ ⁻¹' (Ω \ M.K) = T₀ ⁻¹' Ω \ T₀ ⁻¹' M.K := rfl
  have hae1 : ∀ᵐ w ∂(volume.restrict (S_ε \ Mk'K)),
      frobNormSq (symGrad Mk'u (T₀ ⁻¹' Ω \ Mk'K) w) =
        frobNormSq (symGrad M.u (Ω \ M.K) (T₀ w)) := by
    rw [hMk'_K, hMk'_u, ← hTpre_eq]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_dom hMk'_w12.2] with w hw
    unfold symGrad
    have h1 : weakGrad (fun y => (Real.sqrt 1)⁻¹ • R₀ (M.u (T₀ y))) (T₀ ⁻¹' (Ω \ M.K)) w =
        ((Real.sqrt 1)⁻¹ * 1) • (s5_matOfIso R₀ * weakGrad M.u (Ω \ M.K) (T₀ w) * (s5_matOfIso R₀)ᵀ) := hw
    rw [h1, Real.sqrt_one, inv_one, mul_one, one_smul, s5_symPart_conj, s5_frobNormSq_conj R₀]
  have hsub_B1K : S_orig \ (M.K ∩ Metric.ball (0 : Euc N) 1) ⊆ Metric.ball (0 : Euc N) 1 \ M.K :=
    fun z ⟨hzS, hzK⟩ => ⟨hSorig_sub_B1 hzS, fun h => hzK ⟨h, hSorig_sub_B1 hzS⟩⟩
  rw [integral_congr_ae hae1, ← hS_img]
  have hcov : (∫ x in T₀ '' (S_ε \ Mk'K), frobNormSq (symGrad M.u (Ω \ M.K) x)) =
      ∫ y in S_ε \ Mk'K, frobNormSq (symGrad M.u (Ω \ M.K) (T₀ y)) := by
    simpa [T₀, one_pow, one_smul] using s5_setIntegral_affine_sim R₀ x₀ zero_lt_one hSK_meas
      (f := fun z => frobNormSq (symGrad M.u (Ω \ M.K) z))
  rw [← hcov, hS_img, hB1K_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_B1K hmono.2] with z hz
  unfold symGrad; rw [hz]

/-- Helper: rotated Nitsche competitor inequality for a single `M` around `x₀` with normal `ν₀`. -/
private lemma s5_step2_nitsche_rotated {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {CE' : ElasticityTensor N} {h : Gauge}
    (M : GriffithAlmostMinimizer Ω CE' h)
    (hB1_sub : Metric.ball (0 : Euc N) 1 ⊆ Ω)
    (hC₀_eq : CE'.C₀ = CE.C₀)
    {x₀ ν₀ : Euc N} (R₀ : Euc N ≃ₗᵢ[ℝ] Euc N)
    (hR₀ : R₀ ν₀ = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))
    {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1 / 30)
    (hcb_x₀ : Metric.closedBall x₀ r ⊆ Metric.ball (0 : Euc N) 1)
    (hslab : ∀ z ∈ M.K ∩ Metric.closedBall x₀ r, |inner ℝ (z - x₀) ν₀| < (1 / 2) * ε * ((1 - 10 * ε) * r)) :
    let T₀ : Euc N → Euc N := fun y => x₀ + (1 : ℝ) • R₀.symm y
    let r' := (1 - 10 * ε) * r
    let S_ε := { w : Euc N | ‖projHoriz hN w‖ ≤ r' ∧ ε * r' ≤ |lastCoord hN w| ∧ |lastCoord hN w| ≤ 3 * (ε * r') }
    let S_orig := T₀ '' S_ε
    hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ ((1 - 11 * ε) * r)) ≤
      ENNReal.ofReal (82 * CE.C₀) *
        ENNReal.ofReal (∫ x in S_orig \ (M.K ∩ Metric.ball (0 : Euc N) 1),
          frobNormSq (symGrad M.u (Metric.ball (0 : Euc N) 1 \ (M.K ∩ Metric.ball (0 : Euc N) 1)) x)) +
      ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + h.val r * r ^ (N - 1)) := by
  intro T₀ r' S_ε S_orig
  have hT₀_apply : ∀ y, T₀ y = x₀ + R₀.symm y := fun y => by simp [T₀]
  have hT₀_inv : ∀ z, T₀ (R₀ (z - x₀)) = z := fun z => by simp [T₀]
  have hR₀_T₀ : ∀ y, R₀ (T₀ y - x₀) = y := fun y => by simp [T₀]
  have hT₀_dist : ∀ y₁ y₂, dist (T₀ y₁) (T₀ y₂) = dist y₁ y₂ := fun y₁ y₂ => by
    simp [T₀, dist_eq_norm, ← map_sub]
  have hT₀_inner : ∀ y, inner ℝ (T₀ y - x₀) ν₀ = lastCoord hN y := fun y => by
    rw [hT₀_apply, add_sub_cancel_left]
    calc inner ℝ (R₀.symm y) ν₀ = inner ℝ (R₀ (R₀.symm y)) (R₀ ν₀) := (R₀.inner_map_map _ _).symm
      _ = inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) := by rw [R₀.apply_symm_apply, hR₀]
      _ = lastCoord hN y := s5_inner_eN hN y
  have hT₀_ball : ∀ s : ℝ, T₀ '' Metric.ball (0 : Euc N) s = Metric.ball x₀ s := fun s => by
    ext z; simp only [mem_image, Metric.mem_ball]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [show x₀ = T₀ 0 by simp [T₀], hT₀_dist]; exact hy
    · intro hz; refine ⟨R₀ (z - x₀), ?_, hT₀_inv z⟩
      rw [dist_zero_right, R₀.norm_map]; simpa [dist_eq_norm] using hz
  have hT₀_cball : ∀ s : ℝ, T₀ '' Metric.closedBall (0 : Euc N) s = Metric.closedBall x₀ s := fun s => by
    ext z; simp only [mem_image, Metric.mem_closedBall]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [show x₀ = T₀ 0 by simp [T₀], hT₀_dist]; exact hy
    · intro hz; refine ⟨R₀ (z - x₀), ?_, hT₀_inv z⟩
      rw [dist_zero_right, R₀.norm_map]; simpa [dist_eq_norm] using hz
  have hB11_sub : Metric.ball x₀ ((1 - 11 * ε) * r) ⊆ Metric.ball (0 : Euc N) 1 :=
    (Metric.ball_subset_ball (by nlinarith)).trans (Metric.ball_subset_closedBall.trans hcb_x₀)
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  have hSε_sub_Br : S_ε ⊆ Metric.ball (0 : Euc N) r := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖w‖ ^ 2 < r ^ 2 := by
      rw [s5_norm_sq_split hN]
      have h1sq : ‖projHoriz hN w‖ ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw.1 2
      have h2sq : (lastCoord hN w) ^ 2 ≤ (3 * (ε * r')) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.2.2 2
      have hfac : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) < 1 := by
        have h1 : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) - 1 = ε * (-20 + 109 * ε - 180 * ε ^ 2 + 900 * ε ^ 3) := by ring
        have h2 : -20 + 109 * ε - 180 * ε ^ 2 + 900 * ε ^ 3 < 0 := by nlinarith [sq_nonneg ε, pow_nonneg (le_of_lt hε0) 3]
        nlinarith
      have hsum : r' ^ 2 + (3 * (ε * r')) ^ 2 = (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) * r ^ 2 := by dsimp only [r']; ring
      nlinarith [sq_pos_of_pos hr0]
    nlinarith [norm_nonneg w]
  have hSε_cpct : IsCompact S_ε :=
    (isCompact_closedBall (0 : Euc N) r).of_isClosed_subset
      ((isClosed_le hproj_cont.norm continuous_const).inter
        ((isClosed_le continuous_const hlast_cont.abs).inter (isClosed_le hlast_cont.abs continuous_const)))
      (hSε_sub_Br.trans Metric.ball_subset_closedBall)
  have hSorig_sub_B1 : S_orig ⊆ Metric.ball (0 : Euc N) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcb_x₀ (Metric.ball_subset_closedBall (by rw [← hT₀_ball]; exact ⟨w, hSε_sub_Br hw, rfl⟩))
  obtain ⟨Mk', hMk'_K, hMk'_u⟩ := s5_exists_affine_sim_griffith hN M R₀ x₀ zero_lt_one
  have hcb_T : Metric.closedBall (0 : Euc N) r ⊆ T₀ ⁻¹' Ω := fun w hw =>
    hB1_sub (hcb_x₀ (by rw [← hT₀_cball]; exact ⟨w, hw, rfl⟩))
  have hK'_slab : ∀ w ∈ Mk'.K ∩ Metric.closedBall (0 : Euc N) r,
      |lastCoord hN w| < (1 / 2) * ε * ((1 - 10 * ε) * r) := by
    intro w ⟨hwK, hwcb⟩
    rw [hMk'_K] at hwK
    rw [← hT₀_inner]
    exact hslab (T₀ w) ⟨hwK, by rw [← hT₀_cball]; exact ⟨w, hwcb, rfl⟩⟩
  have hnit := s5_nitsche_competitor_bound hN ext Mk' hr0 hε0 hε1 hcb_T hK'_slab
  dsimp only at hnit
  have hH_eq : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ ((1 - 11 * ε) * r)) =
      hausdorffEuc (N - 1) (Mk'.K ∩ Metric.ball (0 : Euc N) ((1 - 11 * ε) * r)) := by
    have himg : T₀ '' (Mk'.K ∩ Metric.ball (0 : Euc N) ((1 - 11 * ε) * r)) =
        (M.K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ ((1 - 11 * ε) * r) := by
      rw [hMk'_K]; ext z; simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, ⟨hwK, hwB⟩, rfl⟩
        have hBr : T₀ w ∈ Metric.ball x₀ ((1 - 11 * ε) * r) := by rw [← hT₀_ball]; exact ⟨w, hwB, rfl⟩
        exact ⟨⟨hwK, hB11_sub hBr⟩, hBr⟩
      · rintro ⟨⟨hzK, _⟩, hzB⟩
        have hwB : R₀ (z - x₀) ∈ Metric.ball (0 : Euc N) ((1 - 11 * ε) * r) := by
          rw [← hT₀_ball] at hzB
          obtain ⟨w, hw, hwz⟩ := hzB; rw [← hwz, hR₀_T₀]; exact hw
        refine ⟨R₀ (z - x₀), ⟨?_, hwB⟩, hT₀_inv z⟩
        change T₀ (R₀ (z - x₀)) ∈ M.K
        rwa [hT₀_inv]
    rw [← himg, s5_hausdorffEuc_affine_sim hN R₀ x₀ zero_lt_one, one_pow, ENNReal.ofReal_one, one_mul]
  have hI_eq : (∫ w in S_ε \ Mk'.K, frobNormSq (symGrad Mk'.u (T₀ ⁻¹' Ω \ Mk'.K) w)) =
      ∫ x in S_orig \ (M.K ∩ Metric.ball (0 : Euc N) 1),
        frobNormSq (symGrad M.u (Metric.ball (0 : Euc N) 1 \ (M.K ∩ Metric.ball (0 : Euc N) 1)) x) :=
    s5_step2_nitsche_integral_eq M hB1_sub R₀ hSε_cpct hSorig_sub_B1 hMk'_K hMk'_u
  have hC₀_rot : (s5_rotElasticityTensor CE' R₀).C₀ = CE.C₀ := hC₀_eq
  rw [hC₀_rot, hI_eq] at hnit
  have hH_fin : hausdorffEuc (N - 1) (Mk'.K ∩ Metric.ball (0 : Euc N) ((1 - 11 * ε) * r)) < ⊤ := by
    have hloc := Mk'.hloc_fin (Metric.ball (0 : Euc N) r) Metric.isOpen_ball
      (by rw [closure_ball (0 : Euc N) (ne_of_gt hr0)]; exact hcb_T)
      (by rw [closure_ball (0 : Euc N) (ne_of_gt hr0)]; exact isCompact_closedBall _ _)
    exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball (by nlinarith)))) hloc.2
  have hI_nn : 0 ≤ ∫ x in S_orig \ (M.K ∩ Metric.ball (0 : Euc N) 1),
      frobNormSq (symGrad M.u (Metric.ball (0 : Euc N) 1 \ (M.K ∩ Metric.ball (0 : Euc N) 1)) x) :=
    integral_nonneg fun _ => s5_frobNormSq_nonneg _
  have h82_nn : 0 ≤ 82 * CE.C₀ := by linarith [CE.hc₀, CE.hC₀]
  have hrest_nn : 0 ≤ unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + h.val r * r ^ (N - 1) := by
    have h1 := s5_unitBallVol_pos (N - 1)
    have h2 := s5_cWall_pos hN
    have h3 := h.nonneg r hr0
    positivity
  rw [hH_eq, ← ENNReal.ofReal_toReal hH_fin.ne, ← ENNReal.ofReal_mul h82_nn, ← ENNReal.ofReal_add (mul_nonneg h82_nn hI_nn) hrest_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1r : h.val (1 * r) = h.val r := congrArg h.val (one_mul r)
  rw [h1r] at hnit; linarith

/-- **Step 2: Tangent-slab flatness and exact multiplicity-one (`ϑ₀ = 1`)** at a Besicovitch
differentiation point `x₀ ∈ Sigma_inf \ Z_diff`. -/
private lemma s5_step2_flatness_and_mult_one {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω_seq : ℕ → Set (Euc N)} {CE_seq : ℕ → ElasticityTensor N} {h_seq : ℕ → Gauge}
    (M_seq : ∀ k, GriffithAlmostMinimizer (Ω_seq k) (CE_seq k) (h_seq k))
    (hB1_sub : ∀ k, Metric.ball (0 : Euc N) 1 ⊆ Ω_seq k)
    (hC₀_eq : ∀ k, (CE_seq k).C₀ = CE.C₀)
    (hh_zero : ∀ r, 0 < r → r ≤ 1 → Tendsto (fun k => (h_seq k).val r) atTop (𝓝 0))
    {K_inf : Set (Euc N)} (hK_inf_cl : IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1))
    {ν_inf μ_inf : Measure (Euc N)}
    (hν_fin : ν_inf (Metric.ball (0 : Euc N) 1) < ⊤)
    (hμ_fin : μ_inf (Metric.ball (0 : Euc N) 1) < ⊤)
    (hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ x ∈ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1) ∩ C, ∃ y ∈ K_inf, dist x y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ x ∈ (M_seq k).K ∩ Metric.ball (0 : Euc N) 1, dist x y < ε))
    (hν_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      ν_inf U ≤ Filter.liminf (fun k => hausdorffEuc (N - 1) (((M_seq k).K ∩ Metric.ball (0 : Euc N) 1) ∩ U)) atTop)
    (hμ_usc : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      Filter.limsup (fun k => ENNReal.ofReal (∫ x in C \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1),
        frobNormSq (symGrad (M_seq k).u (Metric.ball (0 : Euc N) 1 \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1)) x))) atTop ≤ μ_inf C)
    {c_low : ℝ} (hc_low : 0 < c_low)
    (hν_low : ∀ x ∈ K_inf, ∀ r > 0, Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
      c_low * r ^ (N - 1) ≤ (ν_inf (Metric.ball x r)).toReal)
    {x₀ ν₀ : Euc N} {ϑ₀ : ℝ}
    (hx₀ : x₀ ∈ K_inf) (hν₀ : ν₀ ∈ Metric.sphere (0 : Euc N) 1) (hϑ_ge : 1 ≤ ϑ₀)
    (hν_dens : Tendsto (fun r : ℝ =>
      (ν_inf (Metric.ball x₀ r)).toReal / (unitBallVol (N - 1) * r ^ (N - 1))) (𝓝[>] 0) (𝓝 ϑ₀))
    (hν_slab : ∀ ε > 0, Tendsto (fun r : ℝ => r ^ (1 - (N : ℤ)) *
      (ν_inf (Metric.ball x₀ r ∩ { x | ε * r < |inner ℝ (x - x₀) ν₀| })).toReal) (𝓝[>] 0) (𝓝 0))
    (hμ_vanish : Tendsto (fun r : ℝ => r ^ (1 - (N : ℤ)) *
      (μ_inf (Metric.ball x₀ r \ K_inf)).toReal) (𝓝[>] 0) (𝓝 0)) :
    (∀ ε > 0, ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ K_inf ∩ Metric.ball x₀ r, |inner ℝ (y - x₀) ν₀| ≤ ε * r) ∧
    ϑ₀ = 1 := by
  have hx₀_B1 : x₀ ∈ Metric.ball (0 : Euc N) 1 := hK_inf_cl.1 hx₀
  have hx₀_norm : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀_B1
  have hν₀_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hν₀
  have hd₀_pos : 0 < (1 - ‖x₀‖) / 4 := by linarith
  have htend2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Continuous (fun r : ℝ => 2 * r) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun r hr => show 0 < 2 * r by have hr0 : 0 < r := hr; linarith)
  -- Part 1: Tangent-slab flatness of K_inf at x₀ along ν₀
  have hflat : ∀ ε > 0, ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ K_inf ∩ Metric.ball x₀ r, |inner ℝ (y - x₀) ν₀| ≤ ε * r := by
    intro ε hε
    set ε' := min ε (1 / 4)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    have hε'_le_q : ε' ≤ 1 / 4 := min_le_right _ _
    have hslab2 := (hν_slab (ε' / 4) (by positivity)).comp htend2
    have hthresh_pos : 0 < c_low * (ε' / 4) ^ (N - 1) := by positivity
    have hev_small : ∀ᶠ r in 𝓝[>] 0,
        (2 * r) ^ (1 - (N : ℤ)) *
          (ν_inf (Metric.ball x₀ (2 * r) ∩ { x | (ε' / 4) * (2 * r) < |inner ℝ (x - x₀) ν₀| })).toReal <
          c_low * (ε' / 4) ^ (N - 1) :=
      hslab2.eventually (Iio_mem_nhds hthresh_pos)
    have hev_rad : ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ r < (1 - ‖x₀‖) / 4 :=
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hd₀_pos) fun r hr hr0 => ⟨hr0, hr⟩)
    filter_upwards [hev_small, hev_rad] with r hsmall ⟨hr0, hrd⟩ y ⟨hyK, hyB⟩
    by_contra hgt; push Not at hgt
    have hgt' : ε' * r < |inner ℝ (y - x₀) ν₀| := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hε'_le_ε (le_of_lt hr0)) hgt
    have hB2r_sub : Metric.ball x₀ (2 * r) ⊆ Metric.ball (0 : Euc N) 1 := fun z hz => by
      rw [Metric.mem_ball]
      have h1 : dist z x₀ < 2 * r := hz
      have h2 : dist x₀ 0 = ‖x₀‖ := dist_zero_right x₀
      linarith [dist_triangle z x₀ 0]
    have hBy_sub_B1 : Metric.ball y (2 * (ε' * r / 2)) ⊆ Metric.ball (0 : Euc N) 1 := fun z hz => by
      apply hB2r_sub
      rw [Metric.mem_ball] at hz hyB ⊢
      have htri := dist_triangle z y x₀
      have h1 : 2 * (ε' * r / 2) = ε' * r := by ring
      rw [h1] at hz; nlinarith
    have hBy_sub_slab : Metric.ball y (ε' * r / 2) ⊆
        Metric.ball x₀ (2 * r) ∩ { x | (ε' / 4) * (2 * r) < |inner ℝ (x - x₀) ν₀| } := by
      intro z hz
      rw [Metric.mem_ball] at hz hyB
      refine ⟨by rw [Metric.mem_ball]; linarith [dist_triangle z y x₀, mul_le_mul_of_nonneg_right hε'_le_q (le_of_lt hr0)], ?_⟩
      change (ε' / 4) * (2 * r) < |inner ℝ (z - x₀) ν₀|
      have hdiff : inner ℝ (y - x₀) ν₀ - inner ℝ (z - x₀) ν₀ = inner ℝ (y - z) ν₀ := by
        rw [← inner_sub_left]; congr 1; abel
      have hcs : |inner ℝ (y - z) ν₀| ≤ ε' * r / 2 := by
        calc |inner ℝ (y - z) ν₀| ≤ ‖y - z‖ * ‖ν₀‖ := abs_real_inner_le_norm _ _
          _ = dist z y := by rw [hν₀_norm, mul_one, ← dist_eq_norm, dist_comm]
          _ ≤ ε' * r / 2 := le_of_lt hz
      have htri : |inner ℝ (y - x₀) ν₀| - |inner ℝ (z - x₀) ν₀| ≤ |inner ℝ (y - z) ν₀| := by
        rw [← hdiff]; exact abs_sub_abs_le_abs_sub _ _
      linarith
    have hlow := hν_low y hyK (ε' * r / 2) (by positivity) hBy_sub_B1
    have hmono : (ν_inf (Metric.ball y (ε' * r / 2))).toReal ≤
        (ν_inf (Metric.ball x₀ (2 * r) ∩ { x | (ε' / 4) * (2 * r) < |inner ℝ (x - x₀) ν₀| })).toReal :=
      ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (inter_subset_left.trans hB2r_sub)) hν_fin).ne
        (measure_mono hBy_sub_slab)
    have hpow_pos : 0 < (2 * r) ^ (1 - (N : ℤ)) := zpow_pos (by linarith) _
    have hmul := mul_le_mul_of_nonneg_left (le_trans hlow hmono) (le_of_lt hpow_pos)
    have hsimp : (2 * r) ^ (1 - (N : ℤ)) * (c_low * (ε' * r / 2) ^ (N - 1)) = c_low * (ε' / 4) ^ (N - 1) := by
      have hexp : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
      have h2r_ne : (2 * r) ^ (N - 1) ≠ 0 := pow_ne_zero _ (by linarith)
      have hdiv : (ε' * r / 2) ^ (N - 1) = (ε' / 4) ^ (N - 1) * (2 * r) ^ (N - 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [hdiv]; field_simp [h2r_ne]
    linarith
  -- Part 2: Exact multiplicity one ϑ₀ = 1 via Nitsche competitor
  refine ⟨hflat, le_antisymm ?_ hϑ_ge⟩
  obtain ⟨R₀, hR₀⟩ := exists_rot_to_eN hN ν₀ hν₀_norm
  let T₀ : Euc N → Euc N := fun y => x₀ + (1 : ℝ) • R₀.symm y
  have hT₀_inner : ∀ y, inner ℝ (T₀ y - x₀) ν₀ = lastCoord hN y := fun y => by
    simp only [T₀, one_smul, add_sub_cancel_left]
    calc inner ℝ (R₀.symm y) ν₀ = inner ℝ (R₀ (R₀.symm y)) (R₀ ν₀) := (R₀.inner_map_map _ _).symm
      _ = inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) := by rw [R₀.apply_symm_apply, hR₀]
      _ = lastCoord hN y := s5_inner_eN hN y
  have hT₀_ball : ∀ s : ℝ, T₀ '' Metric.ball (0 : Euc N) s = Metric.ball x₀ s := fun s => by
    ext z; simp only [mem_image, Metric.mem_ball]
    constructor
    · rintro ⟨y, hy, rfl⟩; simp only [T₀, one_smul, dist_eq_norm, add_sub_cancel_left, R₀.symm.norm_map]; simpa [dist_zero_right] using hy
    · intro hz; refine ⟨R₀ (z - x₀), ?_, by simp [T₀]⟩
      rw [dist_zero_right, R₀.norm_map]; simpa [dist_eq_norm] using hz
  have hϑ_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 30 →
      (1 - 11 * ε) ^ (N - 1) * ϑ₀ ≤ 1 + s5_cWall N * ε / unitBallVol (N - 1) := by
    intro ε hε0 hε1
    have h11_pos : 0 < 1 - 11 * ε := by linarith
    have h10_pos : 0 < 1 - 10 * ε := by linarith
    have hflat_ε := hflat ((1 / 16) * ε * (1 - 10 * ε)) (by positivity)
    have hev_flat2 := htend2.eventually hflat_ε
    have hev_rad : ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ r < (1 - ‖x₀‖) / 4 :=
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hd₀_pos) fun r hr hr0 => ⟨hr0, hr⟩)
    have hlimit_ineq : ∀ᶠ r in 𝓝[>] 0,
        (ν_inf (Metric.ball x₀ ((1 - 11 * ε) * r))).toReal / (unitBallVol (N - 1) * r ^ (N - 1)) ≤
          82 * CE.C₀ * (unitBallVol (N - 1))⁻¹ * (r ^ (1 - (N : ℤ)) * (μ_inf (Metric.ball x₀ r \ K_inf)).toReal) +
            1 + s5_cWall N * ε / unitBallVol (N - 1) := by
      filter_upwards [hev_flat2, hev_rad] with r hfl ⟨hr0, hrd⟩
      set r' := (1 - 10 * ε) * r
      have hr'_pos : 0 < r' := mul_pos h10_pos hr0
      have hcb_x₀ : Metric.closedBall x₀ r ⊆ Metric.ball (0 : Euc N) 1 := fun z hz => by
        rw [Metric.mem_ball]
        have h1 : dist z x₀ ≤ r := hz
        have h2 : dist x₀ 0 = ‖x₀‖ := dist_zero_right x₀
        linarith [dist_triangle z x₀ 0]
      have hB_x₀ : Metric.ball x₀ r ⊆ Metric.ball (0 : Euc N) 1 := Metric.ball_subset_closedBall.trans hcb_x₀
      have hB11_sub : Metric.ball x₀ ((1 - 11 * ε) * r) ⊆ Metric.ball (0 : Euc N) 1 :=
        (Metric.ball_subset_ball (by nlinarith)).trans hB_x₀
      have hK_inf_slab : ∀ y ∈ K_inf ∩ Metric.ball x₀ (2 * r), |inner ℝ (y - x₀) ν₀| ≤ (1 / 8) * ε * r' := by
        intro y hy
        have h1 := hfl y hy
        have h2 : (1 / 16) * ε * (1 - 10 * ε) * (2 * r) = (1 / 8) * ε * r' := by dsimp only [r']; ring
        linarith
      let S_ε := { w : Euc N | ‖projHoriz hN w‖ ≤ r' ∧ ε * r' ≤ |lastCoord hN w| ∧ |lastCoord hN w| ≤ 3 * (ε * r') }
      let S_orig := T₀ '' S_ε
      have hproj_cont : Continuous (projHoriz hN) :=
        (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
          (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
      have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
      have hSε_sub_Br : S_ε ⊆ Metric.ball (0 : Euc N) r := fun w hw => by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖w‖ ^ 2 < r ^ 2 := by
          rw [s5_norm_sq_split hN]
          have h1sq : ‖projHoriz hN w‖ ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw.1 2
          have h2sq : (lastCoord hN w) ^ 2 ≤ (3 * (ε * r')) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.2.2 2
          have hfac : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) < 1 := by
            have h1 : (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) - 1 = ε * (-20 + 109 * ε - 180 * ε ^ 2 + 900 * ε ^ 3) := by ring
            have h2 : -20 + 109 * ε - 180 * ε ^ 2 + 900 * ε ^ 3 < 0 := by nlinarith [sq_nonneg ε, pow_nonneg (le_of_lt hε0) 3]
            nlinarith
          have hsum : r' ^ 2 + (3 * (ε * r')) ^ 2 = (1 - 10 * ε) ^ 2 * (1 + 9 * ε ^ 2) * r ^ 2 := by dsimp only [r']; ring
          nlinarith [sq_pos_of_pos hr0]
        nlinarith [norm_nonneg w]
      have hSε_cpct : IsCompact S_ε :=
        (isCompact_closedBall (0 : Euc N) r).of_isClosed_subset
          ((isClosed_le hproj_cont.norm continuous_const).inter
            ((isClosed_le continuous_const hlast_cont.abs).inter (isClosed_le hlast_cont.abs continuous_const)))
          (hSε_sub_Br.trans Metric.ball_subset_closedBall)
      have hSorig_cpct : IsCompact S_orig := hSε_cpct.image (by dsimp only [T₀]; fun_prop)
      have hSorig_sub_BrK : S_orig ⊆ Metric.ball x₀ r \ K_inf := by
        rintro _ ⟨w, hw, rfl⟩
        have hBr : T₀ w ∈ Metric.ball x₀ r := by rw [← hT₀_ball]; exact ⟨w, hSε_sub_Br hw, rfl⟩
        refine ⟨hBr, fun hK => ?_⟩
        have h1 := hK_inf_slab (T₀ w) ⟨hK, Metric.ball_subset_ball (by linarith) hBr⟩
        rw [hT₀_inner] at h1; linarith [hw.2.1, mul_pos hε0 hr'_pos]
      have hSorig_sub_B1 : S_orig ⊆ Metric.ball (0 : Euc N) 1 := (hSorig_sub_BrK.trans Set.sdiff_subset).trans hB_x₀
      have hev_slab_k : ∀ᶠ k in atTop,
          ∀ z ∈ (M_seq k).K ∩ Metric.closedBall x₀ r, |inner ℝ (z - x₀) ν₀| < (1 / 2) * ε * r' := by
        have hδ_pos : 0 < (1 / 8) * ε * r' := by positivity
        filter_upwards [hHaus (Metric.closedBall x₀ r) (isCompact_closedBall _ _) hcb_x₀ _ hδ_pos] with k hk z ⟨hzK, hzcb⟩
        obtain ⟨y, hyK, hzy⟩ := hk.1 z ⟨⟨hzK, hcb_x₀ hzcb⟩, hzcb⟩
        have hyB2 : y ∈ Metric.ball x₀ (2 * r) := by
          rw [Metric.mem_ball]
          have h1 : dist z x₀ ≤ r := hzcb
          have h2 : (1 / 8) * ε * r' < r := by dsimp only [r']; nlinarith
          linarith [dist_triangle y z x₀, dist_comm z y]
        have hy_sl := hK_inf_slab y ⟨hyK, hyB2⟩
        have hdiff : |inner ℝ (z - x₀) ν₀| - |inner ℝ (y - x₀) ν₀| ≤ dist z y := by
          calc |inner ℝ (z - x₀) ν₀| - |inner ℝ (y - x₀) ν₀|
              ≤ |inner ℝ (z - x₀) ν₀ - inner ℝ (y - x₀) ν₀| := abs_sub_abs_le_abs_sub _ _
            _ = |inner ℝ (z - y) ν₀| := by rw [← inner_sub_left]; congr 2; abel
            _ ≤ ‖z - y‖ * ‖ν₀‖ := abs_real_inner_le_norm _ _
            _ = dist z y := by rw [hν₀_norm, mul_one, ← dist_eq_norm]
        linarith
      have hev_ineq_k : ∀ᶠ k in atTop,
          hausdorffEuc (N - 1) (((M_seq k).K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ ((1 - 11 * ε) * r)) ≤
            ENNReal.ofReal (82 * CE.C₀) *
              ENNReal.ofReal (∫ x in S_orig \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1),
                frobNormSq (symGrad (M_seq k).u (Metric.ball (0 : Euc N) 1 \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1)) x)) +
            ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + (h_seq k).val r * r ^ (N - 1)) := by
        filter_upwards [hev_slab_k] with k hslab_k
        exact s5_step2_nitsche_rotated hN ext (M_seq k) (hB1_sub k) (hC₀_eq k) R₀ hR₀ hr0 hε0 hε1 hcb_x₀ hslab_k
      have hν_le_enn : ν_inf (Metric.ball x₀ ((1 - 11 * ε) * r)) ≤
          ENNReal.ofReal (82 * CE.C₀) * μ_inf S_orig +
            ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1)) := by
        have h1 := hν_lsc (Metric.ball x₀ ((1 - 11 * ε) * r)) Metric.isOpen_ball hB11_sub
        have h2 : Filter.liminf (fun k => hausdorffEuc (N - 1) (((M_seq k).K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ ((1 - 11 * ε) * r))) atTop ≤
            Filter.limsup (fun k => ENNReal.ofReal (82 * CE.C₀) *
              ENNReal.ofReal (∫ x in S_orig \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1),
                frobNormSq (symGrad (M_seq k).u (Metric.ball (0 : Euc N) 1 \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1)) x)) +
              ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + (h_seq k).val r * r ^ (N - 1))) atTop :=
          le_trans Filter.liminf_le_limsup (Filter.limsup_le_limsup hev_ineq_k)
        have h3 : Filter.limsup (fun k => ENNReal.ofReal (82 * CE.C₀) *
              ENNReal.ofReal (∫ x in S_orig \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1),
                frobNormSq (symGrad (M_seq k).u (Metric.ball (0 : Euc N) 1 \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1)) x)) +
              ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + (h_seq k).val r * r ^ (N - 1))) atTop ≤
            Filter.limsup (fun k => ENNReal.ofReal (82 * CE.C₀) *
              ENNReal.ofReal (∫ x in S_orig \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1),
                frobNormSq (symGrad (M_seq k).u (Metric.ball (0 : Euc N) 1 \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1)) x))) atTop +
            Filter.limsup (fun k => ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + (h_seq k).val r * r ^ (N - 1))) atTop :=
          ENNReal.limsup_add_le _ _
        have h4 : Filter.limsup (fun k => ENNReal.ofReal (82 * CE.C₀) *
              ENNReal.ofReal (∫ x in S_orig \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1),
                frobNormSq (symGrad (M_seq k).u (Metric.ball (0 : Euc N) 1 \ ((M_seq k).K ∩ Metric.ball (0 : Euc N) 1)) x))) atTop ≤
            ENNReal.ofReal (82 * CE.C₀) * μ_inf S_orig := by
          rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (hμ_usc S_orig hSorig_cpct hSorig_sub_B1) bot_le
        have h5 : Filter.limsup (fun k => ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + (h_seq k).val r * r ^ (N - 1))) atTop =
            ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1)) := by
          have hr_le1 : r ≤ 1 := by
            let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
            have h1 : x₀ + r • e_last ∈ Metric.ball (0 : Euc N) 1 := hcb_x₀ (by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, s5_eN_norm hN, mul_one])
            have h2 : x₀ - r • e_last ∈ Metric.ball (0 : Euc N) 1 := hcb_x₀ (by
              rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, s5_eN_norm hN, mul_one])
            rw [Metric.mem_ball, dist_zero_right] at h1 h2
            have hdiff : (2 * r) • e_last = (x₀ + r • e_last) - (x₀ - r • e_last) := by
              rw [two_mul, add_smul]; abel
            have hnd : ‖(2 * r) • e_last‖ = 2 * r := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), s5_eN_norm hN, mul_one]
            have htri := norm_sub_le (x₀ + r • e_last) (x₀ - r • e_last)
            rw [← hdiff, hnd] at htri; linarith
          have ht : Tendsto (fun k => ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + (h_seq k).val r * r ^ (N - 1))) atTop
              (𝓝 (ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) + 0 * r ^ (N - 1)))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_const_nhds.add ((hh_zero r hr0 hr_le1).mul_const (r ^ (N - 1))))
          rw [zero_mul, add_zero] at ht
          exact ht.limsup_eq
        exact le_trans h1 (le_trans h2 (le_trans h3 (by rw [h5]; exact add_le_add h4 le_rfl)))
      have hμ_mono : μ_inf S_orig ≤ μ_inf (Metric.ball x₀ r \ K_inf) := measure_mono hSorig_sub_BrK
      have hμ_lt_top : μ_inf (Metric.ball x₀ r \ K_inf) < ⊤ :=
        lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans hB_x₀)) hμ_fin
      have h82_nn : 0 ≤ 82 * CE.C₀ := by linarith [CE.hc₀, CE.hC₀]
      have hrest_nn : 0 ≤ unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) := by
        have := s5_unitBallVol_pos (N - 1); have := s5_cWall_pos hN; positivity
      have hν_le_real : (ν_inf (Metric.ball x₀ ((1 - 11 * ε) * r))).toReal ≤
          82 * CE.C₀ * (μ_inf (Metric.ball x₀ r \ K_inf)).toReal +
            unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) := by
        have hstep := le_trans hν_le_enn (add_le_add (mul_le_mul_of_nonneg_left hμ_mono bot_le) le_rfl)
        have hfin_rhs : ENNReal.ofReal (82 * CE.C₀) * μ_inf (Metric.ball x₀ r \ K_inf) +
            ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1)) ≠ ⊤ :=
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_lt_top, ENNReal.ofReal_lt_top⟩).ne
        have htr := ENNReal.toReal_mono hfin_rhs hstep
        rw [ENNReal.toReal_add (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_lt_top).ne ENNReal.ofReal_lt_top.ne,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal h82_nn, ENNReal.toReal_ofReal hrest_nn] at htr
        linarith
      have hden_pos : 0 < unitBallVol (N - 1) * r ^ (N - 1) := mul_pos (s5_unitBallVol_pos _) (pow_pos hr0 _)
      rw [div_le_iff₀ hden_pos]
      have hexp : r ^ (1 - (N : ℤ)) * r ^ (N - 1) = 1 := by
        have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [h1, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hr0))]
      have hω_ne : unitBallVol (N - 1) ≠ 0 := ne_of_gt (s5_unitBallVol_pos _)
      have hrhs_eq : (82 * CE.C₀ * (unitBallVol (N - 1))⁻¹ * (r ^ (1 - (N : ℤ)) * (μ_inf (Metric.ball x₀ r \ K_inf)).toReal) +
            1 + s5_cWall N * ε / unitBallVol (N - 1)) * (unitBallVol (N - 1) * r ^ (N - 1)) =
          82 * CE.C₀ * (μ_inf (Metric.ball x₀ r \ K_inf)).toReal +
            unitBallVol (N - 1) * r ^ (N - 1) + s5_cWall N * ε * r ^ (N - 1) := by
        calc _ = 82 * CE.C₀ * ((unitBallVol (N - 1))⁻¹ * unitBallVol (N - 1)) *
              (r ^ (1 - (N : ℤ)) * r ^ (N - 1)) * (μ_inf (Metric.ball x₀ r \ K_inf)).toReal +
              unitBallVol (N - 1) * r ^ (N - 1) +
              (s5_cWall N * ε / unitBallVol (N - 1) * unitBallVol (N - 1)) * r ^ (N - 1) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hω_ne, hexp, div_mul_cancel₀ _ hω_ne]; ring
      linarith
    have htend11 : Tendsto (fun r : ℝ => (1 - 11 * ε) * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc : Continuous (fun r : ℝ => (1 - 11 * ε) * r) := by fun_prop
          simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun r hr => show 0 < (1 - 11 * ε) * r by have hr0 : 0 < r := hr; exact mul_pos h11_pos hr0)
    have hLHS_tend : Tendsto (fun r : ℝ =>
        (ν_inf (Metric.ball x₀ ((1 - 11 * ε) * r))).toReal / (unitBallVol (N - 1) * r ^ (N - 1)))
        (𝓝[>] 0) (𝓝 ((1 - 11 * ε) ^ (N - 1) * ϑ₀)) := by
      have hcomp := (hν_dens.comp htend11).const_mul ((1 - 11 * ε) ^ (N - 1))
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
      have hr0 : 0 < r := hr
      have hω_ne : unitBallVol (N - 1) ≠ 0 := ne_of_gt (s5_unitBallVol_pos _)
      have h11_ne : (1 - 11 * ε) ^ (N - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt h11_pos)
      have hr_ne : r ^ (N - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hr0)
      dsimp only [Function.comp_def]; rw [mul_pow]; field_simp [hω_ne, h11_ne, hr_ne]
    have hRHS_tend : Tendsto (fun r : ℝ =>
        82 * CE.C₀ * (unitBallVol (N - 1))⁻¹ * (r ^ (1 - (N : ℤ)) * (μ_inf (Metric.ball x₀ r \ K_inf)).toReal) +
          1 + s5_cWall N * ε / unitBallVol (N - 1))
        (𝓝[>] 0) (𝓝 (1 + s5_cWall N * ε / unitBallVol (N - 1))) := by
      have h1 := ((hμ_vanish.const_mul (82 * CE.C₀ * (unitBallVol (N - 1))⁻¹)).add (tendsto_const_nhds (x := (1 : ℝ)))).add
        (tendsto_const_nhds (x := s5_cWall N * ε / unitBallVol (N - 1)))
      simpa using h1
    exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend hlimit_ineq
  have htL : Tendsto (fun ε : ℝ => (1 - 11 * ε) ^ (N - 1) * ϑ₀) (𝓝[>] 0) (𝓝 ϑ₀) := by
    have hc : Continuous (fun ε : ℝ => (1 - 11 * ε) ^ (N - 1) * ϑ₀) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have htR : Tendsto (fun ε : ℝ => 1 + s5_cWall N * ε / unitBallVol (N - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => 1 + s5_cWall N * ε / unitBallVol (N - 1)) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto htL htR
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 30)) fun ε h1 h0 => hϑ_eps ε h0 h1))

/-! ### Section D: Rigid-Motion Compactness, Component Dichotomy, and Step 1 Limit Package -/

/-- Helper: algebraic operations on `AffineMapN N`. -/
private def s5_affineSub {N : ℕ} (a₁ a₂ : AffineMapN N) : AffineMapN N :=
  ⟨a₁.A - a₂.A, a₁.b - a₂.b⟩

private def s5_affineSmul {N : ℕ} (c : ℝ) (a : AffineMapN N) : AffineMapN N :=
  ⟨c • a.A, c • a.b⟩

private lemma s5_affineSub_eval {N : ℕ} (a₁ a₂ : AffineMapN N) (x : Euc N) :
    (s5_affineSub a₁ a₂).eval x = a₁.eval x - a₂.eval x := by
  ext i; simp [s5_affineSub, AffineMapN.eval, matMulEuc_apply, sub_mul, Finset.sum_sub_distrib]; ring

private lemma s5_affineSmul_eval {N : ℕ} (c : ℝ) (a : AffineMapN N) (x : Euc N) :
    (s5_affineSmul c a).eval x = c • a.eval x := by
  ext i; simp [s5_affineSmul, AffineMapN.eval, matMulEuc_apply, Finset.mul_sum, mul_assoc]

private lemma s5_affineSub_isRigid {N : ℕ} {a₁ a₂ : AffineMapN N}
    (h₁ : a₁.IsRigid) (h₂ : a₂.IsRigid) : (s5_affineSub a₁ a₂).IsRigid := by
  change (a₁.A - a₂.A)ᵀ = -(a₁.A - a₂.A)
  rw [Matrix.transpose_sub, h₁, h₂]; abel

private lemma s5_affineSmul_isRigid {N : ℕ} (c : ℝ) {a : AffineMapN N} (ha : a.IsRigid) :
    (s5_affineSmul c a).IsRigid := by
  change (c • a.A)ᵀ = -(c • a.A)
  rw [Matrix.transpose_smul, ha, smul_neg]

private lemma s5_matMulEuc_norm_le {N : ℕ} (A : Mat N) (x : Euc N) :
    ‖matMulEuc A x‖ ≤ frobNorm A * ‖x‖ := by
  have hsq : ‖matMulEuc A x‖ ^ 2 ≤ (frobNorm A * ‖x‖) ^ 2 := by
    rw [mul_pow, frobNorm, Real.sq_sqrt (s5_frobNormSq_nonneg A)]
    simp only [EuclideanSpace.norm_sq_eq, matMulEuc_apply, Real.norm_eq_abs, sq_abs, frobNormSq, frobInner]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin N => A i j) (fun j : Fin N => x j)
  have hnn : 0 ≤ frobNorm A * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  nlinarith [norm_nonneg (matMulEuc A x)]

/-- Bolzano–Weierstrass compactness for bounded sequences of rigid motions in `Mat N × Euc N`. -/
private lemma s5_rigid_seq_subseq {N : ℕ} (a : ℕ → AffineMapN N) (hrig : ∀ k, (a k).IsRigid)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ k, frobNorm (a k).A ≤ M ∧ ‖(a k).b‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (a_lim : AffineMapN N), StrictMono φ ∧ a_lim.IsRigid ∧
      Tendsto (fun k => frobNorm ((a (φ k)).A - a_lim.A) + ‖(a (φ k)).b - a_lim.b‖) atTop (𝓝 0) := by
  let P := (Fin N → Fin N → ℝ) × Euc N
  let p : ℕ → P := fun k => (fun i j => (a k).A i j, (a k).b)
  have hp_mem : ∀ k, p k ∈ Metric.closedBall (0 : P) M := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ (hbdd k).2
    rw [pi_norm_le_iff_of_nonneg hM]
    intro i
    rw [pi_norm_le_iff_of_nonneg hM]
    intro j
    rw [Real.norm_eq_abs]
    have hsq : ((a k).A i j) ^ 2 ≤ frobNormSq (a k).A := by
      unfold frobNormSq frobInner
      calc ((a k).A i j) ^ 2 = (a k).A i j * (a k).A i j := sq _
        _ ≤ ∑ l : Fin N, (a k).A i l * (a k).A i l :=
            Finset.single_le_sum (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ r : Fin N, ∑ l : Fin N, (a k).A r l * (a k).A r l :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hle : |(a k).A i j| ≤ frobNorm (a k).A := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    exact le_trans hle (hbdd k).1
  obtain ⟨q, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : P) M).tendsto_subseq hp_mem
  let a_lim : AffineMapN N := ⟨Matrix.of q.1, q.2⟩
  have hA_tend : ∀ i j : Fin N, Tendsto (fun k => (a (φ k)).A i j) atTop (𝓝 (a_lim.A i j)) := fun i j => by
    have hc : Continuous (fun x : P => x.1 i j) := (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    exact hc.continuousAt.tendsto.comp hφ_tend
  have hb_tend : Tendsto (fun k => (a (φ k)).b) atTop (𝓝 a_lim.b) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hlim_rig : a_lim.IsRigid := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    have h1 := hA_tend j i
    have h2 := (hA_tend i j).neg
    have heq : (fun k => (a (φ k)).A j i) = fun k => -((a (φ k)).A i j) := by
      ext k; have h := congr_fun (congr_fun (hrig (φ k)) i) j; simpa [Matrix.transpose_apply] using h
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨φ, a_lim, hφ_mono, hlim_rig, ?_⟩
  have hsq_tend : Tendsto (fun k => frobNormSq ((a (φ k)).A - a_lim.A)) atTop (𝓝 0) := by
    have hterm : ∀ i j : Fin N, Tendsto (fun k => ((a (φ k)).A i j - a_lim.A i j) * ((a (φ k)).A i j - a_lim.A i j)) atTop (𝓝 0) := by
      intro i j
      have h0 : Tendsto (fun k => (a (φ k)).A i j - a_lim.A i j) atTop (𝓝 0) := by
        simpa using (hA_tend i j).sub (tendsto_const_nhds (x := a_lim.A i j))
      simpa using h0.mul h0
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ),
        (∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) → Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 0) := by
      intro ι s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        simp_rw [Finset.sum_insert hx]
        simpa using (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    unfold frobNormSq frobInner
    exact hsum Finset.univ _ fun i _ => hsum Finset.univ _ fun j _ => hterm i j
  have hfn_tend : Tendsto (fun k => frobNorm ((a (φ k)).A - a_lim.A)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [frobNorm, Function.comp_def] using h1
  have hbn_tend : Tendsto (fun k => ‖(a (φ k)).b - a_lim.b‖) atTop (𝓝 0) := by
    simpa using ((hb_tend.sub (tendsto_const_nhds (x := a_lim.b))).norm)
  simpa using hfn_tend.add hbn_tend

/-- Two affine maps agreeing a.e. on a bounded measurable set of positive volume are equal! -/
private lemma s5_affine_eq_of_ae_eq_pos_vol {N : ℕ} (hN : 2 ≤ N)
    {a₁ a₂ : AffineMapN N} {x₀ : Euc N} {R : ℝ} (hR : 0 < R)
    {U : Set (Euc N)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Metric.ball x₀ R)
    (hU_pos : 0 < volume U) (hae : ∀ᵐ x ∂(volume.restrict U), a₁.eval x = a₂.eval x) :
    a₁ = a₂ := by
  have hB_fin : volume (Metric.ball x₀ R) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x₀ R).measure_lt_top
  have hB_pos : 0 < (volume (Metric.ball x₀ R)).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hR⟩).ne' hB_fin.ne
  have hU_fin : volume U < ⊤ := lt_of_le_of_lt (measure_mono hU_sub) hB_fin
  have hU_tr_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hU_pos.ne' hU_fin.ne
  set ϑ := (volume U).toReal / (volume (Metric.ball x₀ R)).toReal
  have hϑ_pos : 0 < ϑ := div_pos hU_tr_pos hB_pos
  obtain ⟨c_aff, _, haff⟩ := lemma_5_2_affine_norm_equiv hN hϑ_pos
  have hvol_ge : ϑ * (volume (Metric.ball x₀ R)).toReal ≤ (volume U).toReal := by
    dsimp only [ϑ]; rw [div_mul_cancel₀ _ (ne_of_gt hB_pos)]
  have hbnd := haff (s5_affineSub a₁ a₂) x₀ R U hR hU_meas hU_sub hvol_ge
  have hint0 : (∫ y in U, ‖(s5_affineSub a₁ a₂).eval y‖ ^ 2) = 0 := by
    rw [integral_congr_ae (by filter_upwards [hae] with y hy; rw [s5_affineSub_eval, hy, sub_self, norm_zero, zero_pow two_ne_zero])]
    simp
  rw [hint0, Real.sqrt_zero, mul_zero] at hbnd
  have hA0 : a₁.A = a₂.A := by
    have hfn0 : frobNorm (a₁.A - a₂.A) = 0 := by
      have h2 := hbnd.2; dsimp only [s5_affineSub] at h2; rw [mul_zero] at h2; exact le_antisymm h2 (Real.sqrt_nonneg _)
    have hsq0 : frobNormSq (a₁.A - a₂.A) = 0 := by
      have := congrArg (fun t => t ^ 2) hfn0; dsimp only [frobNorm] at this
      rwa [Real.sq_sqrt (s5_frobNormSq_nonneg _), zero_pow two_ne_zero] at this
    ext i j
    have hle : ((a₁.A - a₂.A) i j) ^ 2 ≤ frobNormSq (a₁.A - a₂.A) := by
      unfold frobNormSq frobInner
      calc ((a₁.A - a₂.A) i j) ^ 2 = (a₁.A - a₂.A) i j * (a₁.A - a₂.A) i j := sq _
        _ ≤ ∑ l : Fin N, (a₁.A - a₂.A) i l * (a₁.A - a₂.A) i l :=
            Finset.single_le_sum (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ r : Fin N, ∑ l : Fin N, (a₁.A - a₂.A) r l * (a₁.A - a₂.A) r l :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hij : (a₁.A - a₂.A) i j = 0 := by nlinarith [sq_nonneg ((a₁.A - a₂.A) i j)]
    exact sub_eq_zero.mp hij
  have hb0 : a₁.b = a₂.b := by
    have hx₀_le := hbnd.1 x₀ (Metric.mem_ball_self hR)
    have hev0 : (s5_affineSub a₁ a₂).eval x₀ = 0 := norm_le_zero_iff.mp hx₀_le
    rw [s5_affineSub_eval] at hev0
    have heq : a₁.eval x₀ = a₂.eval x₀ := sub_eq_zero.mp hev0
    simp only [AffineMapN.eval, hA0] at heq
    exact add_left_cancel heq
  cases a₁; cases a₂; simp only at hA0 hb0; subst hA0; subst hb0; rfl

/-- Continuity of `x ↦ a.eval x` for any `AffineMapN N`. -/
private lemma s5_affine_eval_cont {N : ℕ} (a : AffineMapN N) : Continuous a.eval := by
  have hL : Continuous (matMulEuc a.A) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
      (((Matrix.toLin' a.A).continuous_of_finiteDimensional).comp
        (EuclideanSpace.equiv (Fin N) ℝ).continuous)
  exact hL.add continuous_const

/-- Uniform-to-`L^2` convergence on a ball for a converging sequence of affine maps. -/
private lemma s5_affine_L2_tendsto {N : ℕ} (a_seq : ℕ → AffineMapN N) (a_lim : AffineMapN N)
    (y : Euc N) {r : ℝ} (hr : 0 < r)
    (htend : Tendsto (fun k => frobNorm ((a_seq k).A - a_lim.A) + ‖(a_seq k).b - a_lim.b‖) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in Metric.ball y r, ‖(a_seq k).eval x - a_lim.eval x‖ ^ 2) atTop (𝓝 0) := by
  have hBy_fin : volume (Metric.ball y r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall y r).measure_lt_top
  let R_max := ‖y‖ + r + 1
  have hpt : ∀ k (x : Euc N), x ∈ Metric.ball y r →
      ‖(a_seq k).eval x - a_lim.eval x‖ ^ 2 ≤
        (R_max * (frobNorm ((a_seq k).A - a_lim.A) + ‖(a_seq k).b - a_lim.b‖)) ^ 2 := by
    intro k x hx
    have hx_norm : ‖x‖ ≤ R_max := by
      rw [Metric.mem_ball] at hx
      have h1 : ‖x‖ = dist x 0 := (dist_zero_right x).symm
      have h2 : ‖y‖ = dist y 0 := (dist_zero_right y).symm
      linarith [dist_triangle x y 0]
    have hle : ‖(a_seq k).eval x - a_lim.eval x‖ ≤
        R_max * (frobNorm ((a_seq k).A - a_lim.A) + ‖(a_seq k).b - a_lim.b‖) := by
      rw [← s5_affineSub_eval]
      have h1 : ‖(s5_affineSub (a_seq k) a_lim).eval x‖ ≤
          frobNorm ((a_seq k).A - a_lim.A) * ‖x‖ + ‖(a_seq k).b - a_lim.b‖ := by
        calc ‖matMulEuc ((a_seq k).A - a_lim.A) x + ((a_seq k).b - a_lim.b)‖
            ≤ ‖matMulEuc ((a_seq k).A - a_lim.A) x‖ + ‖(a_seq k).b - a_lim.b‖ := norm_add_le _ _
          _ ≤ frobNorm ((a_seq k).A - a_lim.A) * ‖x‖ + ‖(a_seq k).b - a_lim.b‖ :=
              add_le_add (s5_matMulEuc_norm_le _ _) le_rfl
      have hR1 : 1 ≤ R_max := by dsimp only [R_max]; linarith [norm_nonneg y]
      have hfn_nn : 0 ≤ frobNorm ((a_seq k).A - a_lim.A) := Real.sqrt_nonneg _
      nlinarith [norm_nonneg ((a_seq k).b - a_lim.b)]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine squeeze_zero (g := fun k => (volume (Metric.ball y r)).toReal *
      (R_max * (frobNorm ((a_seq k).A - a_lim.A) + ‖(a_seq k).b - a_lim.b‖)) ^ 2)
    (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) ?_
  · have hcont : Continuous (fun x => ‖(a_seq k).eval x - a_lim.eval x‖ ^ 2) :=
      (((s5_affine_eval_cont (a_seq k)).sub (s5_affine_eval_cont a_lim)).norm).pow 2
    have hint : IntegrableOn (fun x => ‖(a_seq k).eval x - a_lim.eval x‖ ^ 2) (Metric.ball y r) volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall y r)).mono_set Metric.ball_subset_closedBall
    have hle := setIntegral_mono_on hint (integrableOn_const (hs := hBy_fin.ne)) measurableSet_ball (hpt k)
    simpa [setIntegral_const, smul_eq_mul, Measure.real] using hle
  · have h1 := ((htend.const_mul R_max).pow 2).const_mul (volume (Metric.ball y r)).toReal
    simpa using h1

/-- Helper: extract a subsequence with `L (φ n) > n + 1` and `φ n ≥ N₀` from unbounded `L`. -/
private lemma s5_unbounded_subseq (L : ℕ → ℝ) (N₀ : ℕ) (hunb : ¬ ∃ M : ℝ, 0 ≤ M ∧ ∀ k, L k ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, N₀ ≤ φ n) ∧ (∀ n : ℕ, (n : ℝ) + 1 < L (φ n)) := by
  push Not at hunb
  have hstep : ∀ (n m : ℕ), ∃ k > m, (n : ℝ) + 1 < L k := fun n m => by
    let M0 := max ((n : ℝ) + 1) (Finset.sup' (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ L)
    obtain ⟨k, hk⟩ := hunb M0 (le_trans (by positivity) (le_max_left _ _))
    have hgt_m : m < k := by
      by_contra hle; push Not at hle
      have hle_sup : L k ≤ Finset.sup' (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ L :=
        Finset.le_sup' L (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      linarith [le_max_right ((n : ℝ) + 1) (Finset.sup' (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ L)]
    exact ⟨k, hgt_m, lt_of_le_of_lt (le_max_left _ _) hk⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 N₀)) fun n prev => Classical.choose (hstep (n + 1) prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hstep (n + 1) (φ n))).1
  have hφ_ge : ∀ n, N₀ ≤ φ n := fun n => by
    induction n with
    | zero => exact le_of_lt (Classical.choose_spec (hstep 0 N₀)).1
    | succ n ih => exact le_trans ih (le_of_lt (hφ_mono (Nat.lt_succ_self n)))
  have hφ_gt : ∀ n : ℕ, (n : ℝ) + 1 < L (φ n) := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0 N₀)).2
    | succ n => exact (Classical.choose_spec (hstep (n + 1) (φ n))).2
  exact ⟨φ, hφ_mono, hφ_ge, hφ_gt⟩

/-- Helper: Fatou contradiction showing `b_lim = 0` when `L_n⁻¹ v_n → b_lim` in `L^2(B(y, r))`
and `v_n → v_inf` a.e. on `E = B(y, r) \ A_inf` (`volume E > 0`). -/
private lemma s5_local_ball_fatou_contra {N : ℕ} (hN : 2 ≤ N)
    {v_seq : ℕ → Euc N → Euc N} {A_inf : Set (Euc N)} {v_inf : Euc N → Euc N}
    {y : Euc N} {r : ℝ} (hr : 0 < r)
    (hBy_sub_B1 : Metric.ball y r ⊆ Metric.ball (0 : Euc N) 1)
    (hA_meas : MeasurableSet A_inf)
    (hv_conv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
      Tendsto (fun k => v_seq k x) atTop (𝓝 (v_inf x)))
    {φ_all : ℕ → ℕ} (hφ_mono : StrictMono φ_all)
    {L_inv : ℕ → ℝ} (hLinv_tend : Tendsto L_inv atTop (𝓝 0))
    {b_lim : AffineMapN N} (hb_ne0 : b_lim ≠ ⟨0, 0⟩)
    (hv_aem : ∀ n, AEStronglyMeasurable (v_seq (φ_all n)) (volume.restrict (Metric.ball y r)))
    (hint_sub : ∀ n, IntegrableOn (fun x => ‖L_inv n • v_seq (φ_all n) x - b_lim.eval x‖ ^ 2) (Metric.ball y r) volume)
    (hdiff_tend : Tendsto (fun n => ∫ x in Metric.ball y r, ‖L_inv n • v_seq (φ_all n) x - b_lim.eval x‖ ^ 2) atTop (𝓝 0))
    (hpos_E : 0 < volume (Metric.ball y r \ A_inf)) : False := by
  let E := Metric.ball y r \ A_inf
  have hE_meas : MeasurableSet E := measurableSet_ball.diff hA_meas
  have hae_E : ∀ᵐ x ∂(volume.restrict E),
      Tendsto (fun n => ENNReal.ofReal (‖L_inv n • v_seq (φ_all n) x - b_lim.eval x‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (‖b_lim.eval x‖ ^ 2))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset_sdiff_left hBy_sub_B1) hv_conv] with x hx
    have hv0 : Tendsto (fun n => L_inv n • v_seq (φ_all n) x) atTop (𝓝 (0 : Euc N)) := by
      simpa using hLinv_tend.smul (hx.comp hφ_mono.tendsto_atTop)
    have hsub : Tendsto (fun n => ‖L_inv n • v_seq (φ_all n) x - b_lim.eval x‖ ^ 2) atTop (𝓝 (‖b_lim.eval x‖ ^ 2)) := by
      have h1 : Tendsto (fun n => L_inv n • v_seq (φ_all n) x - b_lim.eval x) atTop (𝓝 (0 - b_lim.eval x)) :=
        hv0.sub tendsto_const_nhds
      rw [zero_sub] at h1
      have h2 := (h1.norm).pow 2
      rwa [norm_neg] at h2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hfatou : ∫⁻ x in E, ENNReal.ofReal (‖b_lim.eval x‖ ^ 2) = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in E, ENNReal.ofReal (‖b_lim.eval x‖ ^ 2)
        = ∫⁻ x in E, liminf (fun n => ENNReal.ofReal (‖L_inv n • v_seq (φ_all n) x - b_lim.eval x‖ ^ 2)) atTop :=
          lintegral_congr_ae (by filter_upwards [hae_E] with x hx; exact hx.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x in E, ENNReal.ofReal (‖L_inv n • v_seq (φ_all n) x - b_lim.eval x‖ ^ 2)) atTop :=
          lintegral_liminf_le' fun n =>
            ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              (((((hv_aem n).mono_measure (Measure.restrict_mono (s := E) (s' := Metric.ball y r) Set.sdiff_subset le_rfl)).const_smul
                (L_inv n)).sub (s5_affine_eval_cont b_lim).aestronglyMeasurable).norm.pow 2).aemeasurable
      _ ≤ liminf (fun n => ENNReal.ofReal (∫ x in Metric.ball y r, ‖L_inv n • v_seq (φ_all n) x - b_lim.eval x‖ ^ 2)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [ofReal_integral_eq_lintegral_ofReal (hint_sub n) (Eventually.of_forall fun _ => sq_nonneg _)]
          exact lintegral_mono_set Set.sdiff_subset
      _ = 0 := by
          have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiff_tend
          rw [ENNReal.ofReal_zero] at ht; exact ht.liminf_eq
  have hae_b0 : ∀ᵐ x ∂(volume.restrict E), b_lim.eval x = (⟨0, 0⟩ : AffineMapN N).eval x := by
    have h0 := (lintegral_eq_zero_iff' ((s5_affine_eval_cont b_lim).norm.pow 2).aemeasurable.ennreal_ofReal).mp hfatou
    filter_upwards [h0] with x hx
    have hsq0 : ‖b_lim.eval x‖ ^ 2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (sq_nonneg _)
    have h1 : b_lim.eval x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [h1]; ext i; simp [AffineMapN.eval, matMulEuc_apply]
  exact hb_ne0 (s5_affine_eq_of_ae_eq_pos_vol hN hr hE_meas Set.sdiff_subset hpos_E hae_b0)

/-- Helper: `L^2` integrability and convergence of `L_inv n • v_seq (χ n) - b_lim` on `B(y, r)`. -/
private lemma s5_local_ball_L_diff_tend {N : ℕ}
    {v_seq : ℕ → Euc N → Euc N} {a_seq : ℕ → AffineMapN N}
    {y : Euc N} {r : ℝ}
    {χ : ℕ → ℕ} {L_inv : ℕ → ℝ} {b_lim : AffineMapN N}
    (hLinv_pos : ∀ n, 0 < L_inv n)
    (hLinv_tend : Tendsto L_inv atTop (𝓝 0))
    (hv_aem : ∀ n, AEStronglyMeasurable (v_seq (χ n)) (volume.restrict (Metric.ball y r)))
    (hkp_int : ∀ n, IntegrableOn (fun x => ‖v_seq (χ n) x - (a_seq (χ n)).eval x‖ ^ 2) (Metric.ball y r) volume)
    (hkp_tend : Tendsto (fun n => ∫ x in Metric.ball y r, ‖v_seq (χ n) x - (a_seq (χ n)).eval x‖ ^ 2) atTop (𝓝 0))
    (hb_unif : Tendsto (fun n => ∫ x in Metric.ball y r,
      ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖ ^ 2) atTop (𝓝 0)) :
    (∀ n, IntegrableOn (fun x => ‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2) (Metric.ball y r) volume) ∧
    Tendsto (fun n => ∫ x in Metric.ball y r, ‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2) atTop (𝓝 0) := by
  have hhint_sub : ∀ n,
      IntegrableOn (fun x => ‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ ^ 2) (Metric.ball y r) volume ∧
      IntegrableOn (fun x => ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖ ^ 2) (Metric.ball y r) volume ∧
      IntegrableOn (fun x => ‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2) (Metric.ball y r) volume := fun n => by
    have hint1 : IntegrableOn (fun x => ‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ ^ 2) (Metric.ball y r) volume := by
      have heq : (fun x => ‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ ^ 2) =
          fun x => (L_inv n) ^ 2 * ‖v_seq (χ n) x - (a_seq (χ n)).eval x‖ ^ 2 := by
        ext x; rw [s5_affineSmul_eval, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hLinv_pos n), mul_pow]
      rw [heq]; exact (hkp_int n).const_mul _
    have hint2 : IntegrableOn (fun x => ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖ ^ 2) (Metric.ball y r) volume :=
      ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont b_lim)).norm).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall y r) |>.mono_set Metric.ball_subset_closedBall
    have haes : AEStronglyMeasurable (fun x => ‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2) (volume.restrict (Metric.ball y r)) :=
      ((((hv_aem n).const_smul (L_inv n)).sub (s5_affine_eval_cont b_lim).aestronglyMeasurable).norm).pow 2
    have hint_lhs : IntegrableOn (fun x => ‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2) (Metric.ball y r) volume :=
      ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun x => by
        change ‖‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2‖ ≤
          2 * ‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ ^ 2 +
          2 * ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri := norm_sub_le_norm_sub_add_norm_sub (L_inv n • v_seq (χ n) x)
          ((s5_affineSmul (L_inv n) (a_seq (χ n))).eval x) (b_lim.eval x)
        nlinarith [norm_nonneg (L_inv n • v_seq (χ n) x - b_lim.eval x),
          sq_nonneg (‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ -
            ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖)])
    exact ⟨hint1, hint2, hint_lhs⟩
  refine ⟨fun n => (hhint_sub n).2.2, ?_⟩
  have hbound : ∀ n,
      (∫ x in Metric.ball y r, ‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2) ≤
        2 * ((L_inv n) ^ 2 * ∫ x in Metric.ball y r, ‖v_seq (χ n) x - (a_seq (χ n)).eval x‖ ^ 2) +
        2 * ∫ x in Metric.ball y r, ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖ ^ 2 := fun n => by
    obtain ⟨hint1, hint2, hint_lhs⟩ := hhint_sub n
    have hpt : ∀ x, ‖L_inv n • v_seq (χ n) x - b_lim.eval x‖ ^ 2 ≤
        2 * ‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ ^ 2 +
        2 * ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖ ^ 2 := fun x => by
      have htri := norm_sub_le_norm_sub_add_norm_sub (L_inv n • v_seq (χ n) x)
        ((s5_affineSmul (L_inv n) (a_seq (χ n))).eval x) (b_lim.eval x)
      nlinarith [norm_nonneg (L_inv n • v_seq (χ n) x - b_lim.eval x),
        sq_nonneg (‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ -
          ‖(s5_affineSmul (L_inv n) (a_seq (χ n))).eval x - b_lim.eval x‖)]
    have hle := integral_mono hint_lhs ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
    have hadd := integral_add (hint1.const_mul 2) (hint2.const_mul 2)
    rw [integral_const_mul, integral_const_mul] at hadd
    have heq1 : (∫ x in Metric.ball y r, ‖L_inv n • v_seq (χ n) x - (s5_affineSmul (L_inv n) (a_seq (χ n))).eval x‖ ^ 2) =
        (L_inv n) ^ 2 * ∫ x in Metric.ball y r, ‖v_seq (χ n) x - (a_seq (χ n)).eval x‖ ^ 2 := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      rw [s5_affineSmul_eval, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hLinv_pos n), mul_pow]
    rw [heq1] at hadd
    exact le_trans hle (le_of_eq hadd)
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hbound ?_
  have h1 := ((hLinv_tend.pow 2).mul hkp_tend).const_mul 2
  have h2 := hb_unif.const_mul 2
  simpa using h1.add h2

/-- Helper: boundedness of `L_k = ‖a_seq k‖_{L^2(B(y, r))}` when `volume (B(y, r) \ A_inf) > 0`. -/
private lemma s5_local_ball_L_bdd {N : ℕ} (hN : 2 ≤ N)
    {v_seq : ℕ → Euc N → Euc N} {a_seq : ℕ → AffineMapN N}
    {A_inf : Set (Euc N)} {v_inf : Euc N → Euc N}
    (ha_rig : ∀ k, (a_seq k).IsRigid)
    {y : Euc N} {r : ℝ} (hr : 0 < r)
    (hBy_sub_B1 : Metric.ball y r ⊆ Metric.ball (0 : Euc N) 1)
    (hA_meas : MeasurableSet A_inf)
    (hv_conv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
      Tendsto (fun k => v_seq k x) atTop (𝓝 (v_inf x)))
    {N₀ : ℕ}
    (hv_aem : ∀ k ≥ N₀, AEStronglyMeasurable (v_seq k) (volume.restrict (Metric.ball y r)))
    (hkp_int : ∀ k ≥ N₀, IntegrableOn (fun x => ‖v_seq k x - (a_seq k).eval x‖ ^ 2) (Metric.ball y r) volume)
    (hkp_tend : Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq k x - (a_seq k).eval x‖ ^ 2) atTop (𝓝 0))
    {C_ab : ℝ} (hC_ab_nn : 0 ≤ C_ab)
    (hab_le : ∀ a : AffineMapN N,
      frobNorm a.A ≤ C_ab * Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2) ∧
      ‖a.b‖ ≤ C_ab * Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2))
    (hpos_E : 0 < volume (Metric.ball y r \ A_inf)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, Real.sqrt (∫ x in Metric.ball y r, ‖(a_seq k).eval x‖ ^ 2) ≤ M := by
  let L : ℕ → ℝ := fun k => Real.sqrt (∫ x in Metric.ball y r, ‖(a_seq k).eval x‖ ^ 2)
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ_ge, hφ_gt⟩ := s5_unbounded_subseq L N₀ hnot
  have hLφ_pos : ∀ n, 0 < L (φ n) := fun n => lt_trans (by positivity) (hφ_gt n)
  have hLφ_inv : Tendsto (fun n => (L (φ n))⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun n => inv_nonneg.mpr (le_of_lt (hLφ_pos n)))
      (fun n => (inv_le_inv₀ (hLφ_pos n) (by positivity)).mpr (le_of_lt (hφ_gt n)))
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let b : ℕ → AffineMapN N := fun n => s5_affineSmul (L (φ n))⁻¹ (a_seq (φ n))
  have hb_L2 : ∀ n, (∫ x in Metric.ball y r, ‖(b n).eval x‖ ^ 2) = 1 := fun n => by
    have heq : (fun x => ‖(b n).eval x‖ ^ 2) = fun x => ((L (φ n))⁻¹) ^ 2 * ‖(a_seq (φ n)).eval x‖ ^ 2 := by
      ext x; rw [s5_affineSmul_eval, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hLφ_pos n)), mul_pow]
    rw [heq, integral_const_mul, inv_pow, ← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (hLφ_pos n)))
  obtain ⟨ψ, b_lim, hψ_mono, _, hb_tend⟩ := s5_rigid_seq_subseq b
    (fun n => s5_affineSmul_isRigid _ (ha_rig _)) hC_ab_nn
    (fun n => by have h := hab_le (b n); rw [hb_L2 n, Real.sqrt_one, mul_one] at h; exact h)
  have hψ_comp : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
  have hb_unif := s5_affine_L2_tendsto (fun n => b (ψ n)) b_lim y hr hb_tend
  have hb_lim_ne0 : b_lim ≠ ⟨0, 0⟩ := by
    intro h0
    have h1 : ∀ n, (∫ x in Metric.ball y r, ‖(b (ψ n)).eval x - b_lim.eval x‖ ^ 2) = 1 := fun n => by
      have hev0 : ∀ x, b_lim.eval x = 0 := fun x => by rw [h0]; ext i; simp [AffineMapN.eval, matMulEuc_apply]
      simpa [hev0] using hb_L2 (ψ n)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have heq_f : (fun n => ∫ x in Metric.ball y r, ‖(b (ψ n)).eval x - b_lim.eval x‖ ^ 2) = fun _ => 1 := funext h1
    rw [heq_f] at hb_unif
    have h01 := tendsto_nhds_unique hb_unif hconst
    norm_num at h01
  obtain ⟨hint_sub, hdiff_tend⟩ := s5_local_ball_L_diff_tend
    (fun n => inv_pos.mpr (hLφ_pos (ψ n))) (hLφ_inv.comp hψ_mono.tendsto_atTop)
    (fun n => hv_aem _ (hφ_ge (ψ n))) (fun n => hkp_int _ (hφ_ge (ψ n)))
    (hkp_tend.comp hψ_comp.tendsto_atTop) hb_unif
  exact s5_local_ball_fatou_contra hN hr hBy_sub_B1 hA_meas hv_conv hψ_comp (hLφ_inv.comp hψ_mono.tendsto_atTop)
    hb_lim_ne0 (fun n => hv_aem _ (hφ_ge (ψ n))) hint_sub hdiff_tend hpos_E

/-- Local ball dichotomy (helper for `s5_component_rigid_dichotomy`): on any ball `B(y, r)` with
`closedBall y (6 * r) ⊆ B_1 \ K_inf`, either `B(y, r) ⊆ A_inf` a.e., or `B(y, r) ∩ A_inf` is null
and `v_seq k → a.eval` in `L^2(B(y, r))` for a rigid motion `a` with `v_inf = a.eval` a.e. on `B(y, r)`. -/
private lemma s5_local_ball_dichotomy {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K_seq : ℕ → Set (Euc N)} {v_seq : ℕ → Euc N → Euc N}
    {K_inf A_inf : Set (Euc N)} {v_inf : Euc N → Euc N}
    (hv_ld : ∀ k, InLD (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k))
    (hstrain : Tendsto (fun k => ∫ x in Metric.ball (0 : Euc N) 1 \ K_seq k,
      frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) x)) atTop (𝓝 0))
    (hK_inf_cl : IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1))
    (hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ x ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist x y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ x ∈ K_seq k, dist x y < ε))
    (hA_meas : MeasurableSet A_inf)
    (hA_inf : ∀ᵐ x ∂(volume.restrict A_inf), Tendsto (fun k => ‖v_seq k x‖) atTop atTop)
    (hv_conv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
      Tendsto (fun k => v_seq k x) atTop (𝓝 (v_inf x)))
    (y : Euc N) (r : ℝ) (hr : 0 < r) (hcb6 : Metric.closedBall y (6 * r) ⊆ Metric.ball (0 : Euc N) 1 \ K_inf) :
    volume (Metric.ball y r \ A_inf) = 0 ∨
    ∃ a : AffineMapN N, a.IsRigid ∧ volume (Metric.ball y r ∩ A_inf) = 0 ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball y r)), v_inf x = a.eval x) ∧
      Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq k x - a.eval x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C_KP, hC_KP_pos, hKP⟩ := ext.korn_poincare_cap
  let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have he_sph : e_last ∈ Metric.sphere (0 : Euc N) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact s5_eN_norm hN
  have hcb6_B1 : Metric.closedBall y (6 * r) ⊆ Metric.ball (0 : Euc N) 1 := hcb6.trans Set.sdiff_subset
  have hBy_sub_B1 : Metric.ball y r ⊆ Metric.ball (0 : Euc N) 1 :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb6_B1
  have hdisj_k : ∀ᶠ k in atTop, Disjoint (K_seq k) (Metric.closedBall y (6 * r)) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_inf_cl
    have hdisj_F : Disjoint (Metric.closedBall y (6 * r)) F := Set.disjoint_left.mpr fun z hz hzF =>
      (hcb6 hz).2 (by rw [hKF]; exact ⟨hzF, hcb6_B1 hz⟩)
    have hpos_dist : ∀ z ∈ Metric.closedBall y (6 * r), ∃ δ > 0, Metric.ball z δ ⊆ Fᶜ := fun z hz =>
      Metric.isOpen_iff.mp hF_cl.isOpen_compl z (Set.disjoint_left.mp hdisj_F hz)
    let rfun : Euc N → ℝ := fun z => if h : z ∈ Metric.closedBall y (6 * r) then (Classical.choose (hpos_dist z h)) / 2 else 1
    have hrfun_pos : ∀ z ∈ Metric.closedBall y (6 * r), 0 < rfun z := fun z hz => by
      dsimp only [rfun]; simp only [hz, ↓reduceDIte]; exact half_pos (Classical.choose_spec (hpos_dist z hz)).1
    obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_closedBall y (6 * r)).elim_nhds_subcover
      (fun z => Metric.ball z (rfun z)) (fun z hz => Metric.ball_mem_nhds z (hrfun_pos z hz))
    have hs_ne : s.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hmem := hs_cov (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ 6 * r))
      simp [hempty] at hmem
    set δ₀ := s.inf' hs_ne rfun
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun z hz => hrfun_pos z (hs_sub z hz)
    filter_upwards [hHaus (Metric.closedBall y (6 * r)) (isCompact_closedBall _ _) hcb6_B1 δ₀ hδ₀_pos] with k hk
    refine Set.disjoint_left.mpr fun w hwK hwcb => ?_
    obtain ⟨z₀, hz₀_K, hdist⟩ := hk.1 w ⟨hwK, hwcb⟩
    have hmem_s := hs_cov hwcb; simp only [mem_iUnion] at hmem_s
    obtain ⟨z, hz_s, hw_ball⟩ := hmem_s
    have hz_cb : z ∈ Metric.closedBall y (6 * r) := hs_sub z hz_s
    have hδ_le : δ₀ ≤ rfun z := Finset.inf'_le rfun hz_s
    have hspec := Classical.choose_spec (hpos_dist z hz_cb)
    have hz₀_in : z₀ ∈ Metric.ball z (Classical.choose (hpos_dist z hz_cb)) := by
      rw [Metric.mem_ball] at hw_ball ⊢
      have hr_eq : rfun z = Classical.choose (hpos_dist z hz_cb) / 2 := by dsimp only [rfun]; simp [hz_cb]
      rw [hr_eq] at hw_ball hδ_le
      linarith [dist_triangle z₀ w z, dist_comm w z₀]
    exact hspec.2 hz₀_in (by rw [hKF] at hz₀_K; exact hz₀_K.1)
  suffices volume (Metric.ball y r \ A_inf) = 0 ∨
      ∃ a : AffineMapN N, a.IsRigid ∧ volume (Metric.ball y r ∩ A_inf) = 0 ∧
        (∀ᵐ x ∂(volume.restrict (Metric.ball y r)), v_inf x = a.eval x) ∧
        Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq k x - a.eval x‖ ^ 2) atTop (𝓝 0) by
    exact this
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdisj_k
    have hBy_disj : ∀ k ≥ N₀, Metric.ball y r ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun k hk x hx =>
      ⟨hBy_sub_B1 hx, Set.disjoint_left.mp (hN₀ k hk).symm
        (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hx))⟩
    -- Step L2: Korn–Poincaré on B(z₀, 4r) with z₀ = y - 2r•e_last gives rigid motions a_seq
    let z₀ : Euc N := y - (2 * r) • e_last
    let R : ℝ := 4 * r
    have hR_pos : 0 < R := by positivity
    let Dp := polarCapPos z₀ R 0 e_last
    have hBy_sub_Dp : Metric.ball y r ⊆ Dp := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have h1 : x - z₀ = (x - y) + (2 * r) • e_last := by dsimp only [z₀]; abel
        rw [h1]
        have h2 : ‖(2 * r) • e_last‖ = 2 * r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), s5_eN_norm hN, mul_one]
        calc ‖(x - y) + (2 * r) • e_last‖ ≤ ‖x - y‖ + ‖(2 * r) • e_last‖ := norm_add_le _ _
          _ < r + 2 * r := by linarith
          _ < R := by dsimp only [R]; linarith
      · have h1 : x - z₀ = (x - y) + (2 * r) • e_last := by dsimp only [z₀]; abel
        rw [h1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN, one_pow, mul_one]
        have hcs : |inner ℝ (x - y) e_last| ≤ r := by
          calc |inner ℝ (x - y) e_last| ≤ ‖x - y‖ * ‖e_last‖ := abs_real_inner_le_norm _ _
            _ ≤ r := by rw [s5_eN_norm hN, mul_one]; exact le_of_lt hx
        linarith [(abs_le.mp hcs).1]
    have hBz_sub_cb6 : Metric.ball z₀ R ⊆ Metric.closedBall y (6 * r) := fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : x - y = (x - z₀) - (2 * r) • e_last := by dsimp only [z₀]; abel
      rw [h1]
      have h2 : ‖(2 * r) • e_last‖ = 2 * r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), s5_eN_norm hN, mul_one]
      calc ‖(x - z₀) - (2 * r) • e_last‖ ≤ ‖x - z₀‖ + ‖(2 * r) • e_last‖ := norm_sub_le _ _
        _ ≤ R + 2 * r := by linarith
        _ = 6 * r := by dsimp only [R]; ring
    let a_seq : ℕ → AffineMapN N := fun k => meanRigidMotion (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) Dp
    have ha_rig : ∀ k, (a_seq k).IsRigid := fun k => s5_meanRigidMotion_isRigid _ _ _
    have hkp_all : ∀ k ≥ N₀,
        IntegrableOn (fun x => ‖v_seq k x - (a_seq k).eval x‖ ^ 2) (Metric.ball y r) volume ∧
        (∫ x in Metric.ball y r, ‖v_seq k x - (a_seq k).eval x‖ ^ 2) ≤
          C_KP * R ^ 2 * ∫ x in Metric.ball (0 : Euc N) 1 \ K_seq k,
            frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) x) := by
      intro k hk
      have hK_empty : K_seq k ∩ Metric.ball z₀ R = ∅ := Set.disjoint_iff_inter_eq_empty.mp ((hN₀ k hk).mono_right hBz_sub_cb6)
      have hKP_k := hKP (v_seq k) (K_seq k) z₀ e_last R 0 hR_pos le_rfl (by norm_num)
        (hBz_sub_cb6.trans hcb6_B1) he_sph (hv_ld k).1
        (fun w hw => by rw [hK_empty] at hw; exact False.elim hw)
        ((hv_ld k).2.mono_set (Set.sdiff_subset_sdiff_left (hBz_sub_cb6.trans hcb6_B1)))
      dsimp only at hKP_k; rw [zero_mul] at hKP_k
      refine ⟨hKP_k.1.mono_set hBy_sub_Dp, ?_⟩
      have h1 : (∫ x in Metric.ball y r, ‖v_seq k x - (a_seq k).eval x‖ ^ 2) ≤
          ∫ x in Dp, ‖v_seq k x - (a_seq k).eval x‖ ^ 2 :=
        setIntegral_mono_set hKP_k.1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hBy_sub_Dp)
      have hDp_sub_B1K : Dp ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun w hw =>
        ⟨(hBz_sub_cb6.trans hcb6_B1) hw.1, Set.disjoint_left.mp (hN₀ k hk).symm (hBz_sub_cb6 hw.1)⟩
      have h2 : (∫ x in Dp, frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) x)) ≤
          ∫ x in Metric.ball (0 : Euc N) 1 \ K_seq k, frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) x) :=
        setIntegral_mono_set (hv_ld k).2 (Filter.Eventually.of_forall fun _ => s5_frobNormSq_nonneg _)
          (Filter.Eventually.of_forall hDp_sub_B1K)
      exact le_trans h1 (le_trans hKP_k.2.2.1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have hkp_tend : Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq k x - (a_seq k).eval x‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (eventually_atTop.mpr ⟨N₀, fun k hk => (hkp_all k hk).2⟩)
        (by simpa using hstrain.const_mul (C_KP * R ^ 2))
    -- Helper: AEStronglyMeasurable of v_seq k on B(y, r) for k ≥ N₀
    have hv_aem : ∀ k ≥ N₀, AEStronglyMeasurable (v_seq k) (volume.restrict (Metric.ball y r)) := fun k hk =>
      (s5_weakGrad_spec (hv_ld k).1).1.1.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (hBy_disj k hk) le_rfl)
    -- Step L3: Dichotomy on volume (B(y, r) \ A_inf)
    by_cases hnull : volume (Metric.ball y r \ A_inf) = 0
    · exact Or.inl hnull
    · right
      let E := Metric.ball y r \ A_inf
      have hE_meas : MeasurableSet E := measurableSet_ball.diff hA_meas
      have hpos_E : 0 < volume E := pos_iff_ne_zero.mpr hnull
      obtain ⟨c_aff, hc_aff_pos, haff⟩ := lemma_5_2_affine_norm_equiv hN zero_lt_one
      -- Helper: bound (frobNorm a.A, ‖a.b‖) by C * √(∫_{B(y, r)} ‖a‖^2)
      let C_ab : ℝ := max (c_aff * r ^ (-1 - (N : ℝ) / 2))
        (c_aff * r ^ (-(N : ℝ) / 2) + c_aff * r ^ (-1 - (N : ℝ) / 2) * ‖y‖)
      have hC_ab_nn : 0 ≤ C_ab := le_trans (by positivity) (le_max_left _ _)
      have hab_le : ∀ a : AffineMapN N,
          frobNorm a.A ≤ C_ab * Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2) ∧
          ‖a.b‖ ≤ C_ab * Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2) := by
        intro a
        have hbn := haff a y r (Metric.ball y r) hr measurableSet_ball subset_rfl (by simp)
        have hsq_nn : 0 ≤ Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2) := Real.sqrt_nonneg _
        refine ⟨le_trans hbn.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_nn), ?_⟩
        have hy0 := hbn.1 y (Metric.mem_ball_self hr)
        have hsub : a.b = a.eval y - matMulEuc a.A y := by simp [AffineMapN.eval]
        rw [hsub]
        calc ‖a.eval y - matMulEuc a.A y‖ ≤ ‖a.eval y‖ + ‖matMulEuc a.A y‖ := norm_sub_le _ _
          _ ≤ c_aff * r ^ (-(N : ℝ) / 2) * Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2) +
              frobNorm a.A * ‖y‖ := add_le_add hy0 (s5_matMulEuc_norm_le _ _)
          _ ≤ (c_aff * r ^ (-(N : ℝ) / 2) + c_aff * r ^ (-1 - (N : ℝ) / 2) * ‖y‖) *
              Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2) := by
              have h1 := mul_le_mul_of_nonneg_right hbn.2 (norm_nonneg y); linarith
          _ ≤ C_ab * Real.sqrt (∫ x in Metric.ball y r, ‖a.eval x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hsq_nn
      let L : ℕ → ℝ := fun k => Real.sqrt (∫ x in Metric.ball y r, ‖(a_seq k).eval x‖ ^ 2)
      -- Prove L_k is bounded (using Fatou on E = B(y, r) \ A_inf)!
      have hL_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, L k ≤ M :=
        s5_local_ball_L_bdd hN ha_rig hr hBy_sub_B1 hA_meas hv_conv hv_aem (fun k hk => (hkp_all k hk).1)
          hkp_tend hC_ab_nn hab_le hpos_E
      -- Now L_k is bounded! Extract a limit a_lim along a subsequence, show uniqueness & full-sequence convergence!
      obtain ⟨M_L, hM_L_nn, hL_le⟩ := hL_bdd
      have ha_bdd : ∀ k, frobNorm (a_seq k).A ≤ C_ab * M_L ∧ ‖(a_seq k).b‖ ≤ C_ab * M_L := fun k => by
        have h := hab_le (a_seq k)
        exact ⟨le_trans h.1 (mul_le_mul_of_nonneg_left (hL_le k) hC_ab_nn),
          le_trans h.2 (mul_le_mul_of_nonneg_left (hL_le k) hC_ab_nn)⟩
      -- Helper: any subsequence limit a' of a_seq satisfies v_inf = a'.eval a.e. on E!
      have hsub_id : ∀ (φ : ℕ → ℕ) (a' : AffineMapN N), StrictMono φ →
          Tendsto (fun k => frobNorm ((a_seq (φ k)).A - a'.A) + ‖(a_seq (φ k)).b - a'.b‖) atTop (𝓝 0) →
          (∀ᵐ x ∂(volume.restrict E), v_inf x = a'.eval x) ∧
          Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq (φ k) x - a'.eval x‖ ^ 2) atTop (𝓝 0) := by
        intro φ a' hφ_mono ha'_tend
        have ha'_L2 := s5_affine_L2_tendsto (fun k => a_seq (φ k)) a' y hr ha'_tend
        have hv_a'_tend : Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq (φ k) x - a'.eval x‖ ^ 2) atTop (𝓝 0) := by
          have hbound : ∀ᶠ k in atTop,
              (∫ x in Metric.ball y r, ‖v_seq (φ k) x - a'.eval x‖ ^ 2) ≤
                2 * (∫ x in Metric.ball y r, ‖v_seq (φ k) x - (a_seq (φ k)).eval x‖ ^ 2) +
                2 * (∫ x in Metric.ball y r, ‖(a_seq (φ k)).eval x - a'.eval x‖ ^ 2) := by
            filter_upwards [eventually_atTop.mpr ⟨N₀, fun k hk => hk⟩] with k hk
            have hk' : N₀ ≤ φ k := le_trans hk (hφ_mono.id_le k)
            have hint1 := (hkp_all (φ k) hk').1
            have hint2 : IntegrableOn (fun x => ‖(a_seq (φ k)).eval x - a'.eval x‖ ^ 2) (Metric.ball y r) volume :=
              ((((s5_affine_eval_cont (a_seq (φ k))).sub (s5_affine_eval_cont a')).norm).pow 2).continuousOn.integrableOn_compact
                (isCompact_closedBall y r) |>.mono_set Metric.ball_subset_closedBall
            have haes : AEStronglyMeasurable (fun x => ‖v_seq (φ k) x - a'.eval x‖ ^ 2) (volume.restrict (Metric.ball y r)) :=
              (((hv_aem _ hk').sub (s5_affine_eval_cont a').aestronglyMeasurable).norm).pow 2
            have hpt : ∀ x, ‖v_seq (φ k) x - a'.eval x‖ ^ 2 ≤
                2 * ‖v_seq (φ k) x - (a_seq (φ k)).eval x‖ ^ 2 + 2 * ‖(a_seq (φ k)).eval x - a'.eval x‖ ^ 2 := fun x => by
              have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq (φ k) x) ((a_seq (φ k)).eval x) (a'.eval x)
              nlinarith [norm_nonneg (v_seq (φ k) x - a'.eval x),
                sq_nonneg (‖v_seq (φ k) x - (a_seq (φ k)).eval x‖ - ‖(a_seq (φ k)).eval x - a'.eval x‖)]
            have hint_lhs : IntegrableOn (fun x => ‖v_seq (φ k) x - a'.eval x‖ ^ 2) (Metric.ball y r) volume :=
              ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun x => by
                change ‖‖v_seq (φ k) x - a'.eval x‖ ^ 2‖ ≤ 2 * ‖v_seq (φ k) x - (a_seq (φ k)).eval x‖ ^ 2 + 2 * ‖(a_seq (φ k)).eval x - a'.eval x‖ ^ 2
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
            have hle := integral_mono hint_lhs ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
            have hadd := integral_add (hint1.const_mul 2) (hint2.const_mul 2)
            rw [integral_const_mul, integral_const_mul] at hadd
            exact le_trans hle (le_of_eq hadd)
          exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hbound
            (by simpa using ((hkp_tend.comp hφ_mono.tendsto_atTop).const_mul 2).add (ha'_L2.const_mul 2))
        -- Fatou on E gives v_inf = a'.eval a.e. on E
        have hfatou : ∫⁻ x in E, ENNReal.ofReal (‖v_inf x - a'.eval x‖ ^ 2) = 0 := by
          refine le_antisymm ?_ bot_le
          have hae_E : ∀ᵐ x ∂(volume.restrict E),
              Tendsto (fun k => ENNReal.ofReal (‖v_seq (φ (k + N₀)) x - a'.eval x‖ ^ 2))
                atTop (𝓝 (ENNReal.ofReal (‖v_inf x - a'.eval x‖ ^ 2))) := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset_sdiff_left hBy_sub_B1) hv_conv] with x hx
            have hshift : Tendsto (fun k => φ (k + N₀)) atTop atTop :=
              hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₀)
            exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hx.comp hshift).sub tendsto_const_nhds).norm.pow 2)
          calc ∫⁻ x in E, ENNReal.ofReal (‖v_inf x - a'.eval x‖ ^ 2)
              = ∫⁻ x in E, liminf (fun k => ENNReal.ofReal (‖v_seq (φ (k + N₀)) x - a'.eval x‖ ^ 2)) atTop :=
                lintegral_congr_ae (by filter_upwards [hae_E] with x hx; exact hx.liminf_eq.symm)
            _ ≤ liminf (fun k => ∫⁻ x in E, ENNReal.ofReal (‖v_seq (φ (k + N₀)) x - a'.eval x‖ ^ 2)) atTop := by
                refine lintegral_liminf_le' fun k => ?_
                have hk' : N₀ ≤ φ (k + N₀) := le_trans (Nat.le_add_left N₀ k) (hφ_mono.id_le _)
                exact (((hv_aem _ hk').mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).sub
                  (s5_affine_eval_cont a').aestronglyMeasurable).norm.pow 2 |>.aemeasurable.ennreal_ofReal
            _ ≤ liminf (fun k => ENNReal.ofReal (∫ x in Metric.ball y r, ‖v_seq (φ (k + N₀)) x - a'.eval x‖ ^ 2)) atTop := by
                refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
                have hk' : N₀ ≤ φ (k + N₀) := le_trans (Nat.le_add_left N₀ k) (hφ_mono.id_le _)
                have hint1 := (hkp_all (φ (k + N₀)) hk').1
                have hint2 : IntegrableOn (fun x => ‖(a_seq (φ (k + N₀))).eval x - a'.eval x‖ ^ 2) (Metric.ball y r) volume :=
                  ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a')).norm).pow 2).continuousOn.integrableOn_compact
                    (isCompact_closedBall y r) |>.mono_set Metric.ball_subset_closedBall
                have haes := ((hv_aem _ hk').sub (s5_affine_eval_cont a').aestronglyMeasurable).norm.pow 2
                have hint_By : IntegrableOn (fun x => ‖v_seq (φ (k + N₀)) x - a'.eval x‖ ^ 2) (Metric.ball y r) volume :=
                  ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun x => by
                    change ‖‖v_seq (φ (k + N₀)) x - a'.eval x‖ ^ 2‖ ≤
                      2 * ‖v_seq (φ (k + N₀)) x - (a_seq (φ (k + N₀))).eval x‖ ^ 2 + 2 * ‖(a_seq (φ (k + N₀))).eval x - a'.eval x‖ ^ 2
                    rw [Real.norm_of_nonneg (sq_nonneg _)]
                    have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq (φ (k + N₀)) x) ((a_seq (φ (k + N₀))).eval x) (a'.eval x)
                    nlinarith [norm_nonneg (v_seq (φ (k + N₀)) x - a'.eval x),
                      sq_nonneg (‖v_seq (φ (k + N₀)) x - (a_seq (φ (k + N₀))).eval x‖ - ‖(a_seq (φ (k + N₀))).eval x - a'.eval x‖)])
                rw [ofReal_integral_eq_lintegral_ofReal hint_By (Eventually.of_forall fun _ => sq_nonneg _)]
                exact lintegral_mono_set Set.sdiff_subset
            _ = 0 := by
                have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv_a'_tend.comp (tendsto_add_atTop_nat N₀))
                rw [ENNReal.ofReal_zero] at ht; exact ht.liminf_eq
        have hae_v : ∀ᵐ x ∂(volume.restrict E), v_inf x = a'.eval x := by
          have hv_aem_inf : AEStronglyMeasurable v_inf (volume.restrict E) :=
            aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hv_aem _ (le_trans (Nat.le_add_left N₀ k) (hφ_mono.id_le _))).mono_measure
              (Measure.restrict_mono Set.sdiff_subset le_rfl))
              (by filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset_sdiff_left hBy_sub_B1) hv_conv] with x hx
                  exact hx.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₀)))
          have h0 := (lintegral_eq_zero_iff' ((hv_aem_inf.sub (s5_affine_eval_cont a').aestronglyMeasurable).norm.pow 2).aemeasurable.ennreal_ofReal).mp hfatou
          filter_upwards [h0] with x hx
          have hsq0 : ‖v_inf x - a'.eval x‖ ^ 2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (sq_nonneg _)
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
        exact ⟨hae_v, hv_a'_tend⟩
      obtain ⟨φ₀, a_lim, hφ₀_mono, ha_lim_rig, ha₀_tend⟩ := s5_rigid_seq_subseq a_seq ha_rig (mul_nonneg hC_ab_nn hM_L_nn) ha_bdd
      have hsub₀ := hsub_id φ₀ a_lim hφ₀_mono ha₀_tend
      -- Full sequence a_seq → a_lim by uniqueness of subsequential limits!
      have ha_full_tend : Tendsto (fun k => frobNorm ((a_seq k).A - a_lim.A) + ‖(a_seq k).b - a_lim.b‖) atTop (𝓝 0) := by
        by_contra hnot
        rw [Metric.tendsto_atTop] at hnot; push Not at hnot
        obtain ⟨ε, hε, hfreq⟩ := hnot
        have hstep : ∀ m : ℕ, ∃ k > m, ε ≤ frobNorm ((a_seq k).A - a_lim.A) + ‖(a_seq k).b - a_lim.b‖ := fun m => by
          obtain ⟨k, hk, hdist⟩ := hfreq (m + 1)
          have hnn : 0 ≤ frobNorm ((a_seq k).A - a_lim.A) + ‖(a_seq k).b - a_lim.b‖ :=
            add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
          exact ⟨k, by omega, hdist⟩
        let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ prev => Classical.choose (hstep prev)
        have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hstep (ψ n))).1
        have hψ_ge : ∀ n, ε ≤ frobNorm ((a_seq (ψ n)).A - a_lim.A) + ‖(a_seq (ψ n)).b - a_lim.b‖ := fun n => by
          cases n with
          | zero => exact (Classical.choose_spec (hstep 0)).2
          | succ n => exact (Classical.choose_spec (hstep (ψ n))).2
        obtain ⟨θ, a', hθ_mono, _, ha'_tend⟩ := s5_rigid_seq_subseq (fun n => a_seq (ψ n)) (fun _ => ha_rig _)
          (mul_nonneg hC_ab_nn hM_L_nn) (fun _ => ha_bdd _)
        have hsub' := hsub_id (ψ ∘ θ) a' (hψ_mono.comp hθ_mono) ha'_tend
        have heq_a : a' = a_lim := s5_affine_eq_of_ae_eq_pos_vol hN hr hE_meas Set.sdiff_subset hpos_E
          (by filter_upwards [hsub'.1, hsub₀.1] with x hx1 hx2; rw [← hx1, hx2])
        subst heq_a
        have hlt := (ha'_tend.eventually (Iio_mem_nhds hε)).exists
        obtain ⟨n, hn⟩ := hlt
        linarith [hψ_ge (θ n)]
      have hfull := hsub_id id a_lim strictMono_id ha_full_tend
      -- Fatou on B(y, r) ∩ A_inf proves volume (B(y, r) ∩ A_inf) = 0!
      have hA_null : volume (Metric.ball y r ∩ A_inf) = 0 := by
        let F := Metric.ball y r ∩ A_inf
        have hfatou_A : ∫⁻ _x in F, (⊤ : ℝ≥0∞) ≤ 0 := by
          have hae_F : ∀ᵐ x ∂(volume.restrict F),
              Tendsto (fun k => ENNReal.ofReal (‖v_seq (k + N₀) x - a_lim.eval x‖ ^ 2)) atTop (𝓝 (⊤ : ℝ≥0∞)) := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hA_inf] with x hx
            have hnorm_top : Tendsto (fun k => ‖v_seq (k + N₀) x - a_lim.eval x‖) atTop atTop :=
              tendsto_atTop_mono (fun k => norm_sub_norm_le (v_seq (k + N₀) x) (a_lim.eval x))
                ((hx.comp (tendsto_add_atTop_nat N₀)).atTop_add tendsto_const_nhds)
            have hsq_top : Tendsto (fun k => ‖v_seq (k + N₀) x - a_lim.eval x‖ ^ 2) atTop atTop := by
              rw [tendsto_atTop_atTop] at hnorm_top ⊢
              intro b; obtain ⟨K, hK⟩ := hnorm_top (max 1 b)
              exact ⟨K, fun k hk => by
                have h1 := hK k hk
                have hge1 : 1 ≤ ‖v_seq (k + N₀) x - a_lim.eval x‖ := le_trans (le_max_left _ _) h1
                have hgeb : b ≤ ‖v_seq (k + N₀) x - a_lim.eval x‖ := le_trans (le_max_right _ _) h1
                nlinarith⟩
            exact ENNReal.tendsto_ofReal_atTop.comp hsq_top
          calc ∫⁻ _x in F, (⊤ : ℝ≥0∞)
              = ∫⁻ x in F, liminf (fun k => ENNReal.ofReal (‖v_seq (k + N₀) x - a_lim.eval x‖ ^ 2)) atTop :=
                lintegral_congr_ae (by filter_upwards [hae_F] with x hx; exact hx.liminf_eq.symm)
            _ ≤ liminf (fun k => ∫⁻ x in F, ENNReal.ofReal (‖v_seq (k + N₀) x - a_lim.eval x‖ ^ 2)) atTop :=
                lintegral_liminf_le' fun k =>
                  (((hv_aem _ (Nat.le_add_left N₀ k)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).sub
                    (s5_affine_eval_cont a_lim).aestronglyMeasurable).norm.pow 2 |>.aemeasurable.ennreal_ofReal
            _ ≤ liminf (fun k => ENNReal.ofReal (∫ x in Metric.ball y r, ‖v_seq (k + N₀) x - a_lim.eval x‖ ^ 2)) atTop := by
                refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
                have hint1 := (hkp_all (k + N₀) (Nat.le_add_left N₀ k)).1
                have hint2 : IntegrableOn (fun x => ‖(a_seq (k + N₀)).eval x - a_lim.eval x‖ ^ 2) (Metric.ball y r) volume :=
                  ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a_lim)).norm).pow 2).continuousOn.integrableOn_compact
                    (isCompact_closedBall y r) |>.mono_set Metric.ball_subset_closedBall
                have haes := ((hv_aem _ (Nat.le_add_left N₀ k)).sub (s5_affine_eval_cont a_lim).aestronglyMeasurable).norm.pow 2
                have hint_By : IntegrableOn (fun x => ‖v_seq (k + N₀) x - a_lim.eval x‖ ^ 2) (Metric.ball y r) volume :=
                  ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun x => by
                    change ‖‖v_seq (k + N₀) x - a_lim.eval x‖ ^ 2‖ ≤
                      2 * ‖v_seq (k + N₀) x - (a_seq (k + N₀)).eval x‖ ^ 2 + 2 * ‖(a_seq (k + N₀)).eval x - a_lim.eval x‖ ^ 2
                    rw [Real.norm_of_nonneg (sq_nonneg _)]
                    have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq (k + N₀) x) ((a_seq (k + N₀)).eval x) (a_lim.eval x)
                    nlinarith [norm_nonneg (v_seq (k + N₀) x - a_lim.eval x),
                      sq_nonneg (‖v_seq (k + N₀) x - (a_seq (k + N₀)).eval x‖ - ‖(a_seq (k + N₀)).eval x - a_lim.eval x‖)])
                rw [ofReal_integral_eq_lintegral_ofReal hint_By (Eventually.of_forall fun _ => sq_nonneg _)]
                exact lintegral_mono_set inter_subset_left
            _ = 0 := by
                have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hfull.2.comp (tendsto_add_atTop_nat N₀))
                rw [ENNReal.ofReal_zero] at ht; exact ht.liminf_eq
        rw [setLIntegral_const] at hfatou_A
        by_contra hne
        rw [ENNReal.top_mul hne] at hfatou_A
        exact absurd (le_antisymm hfatou_A bot_le) ENNReal.top_ne_zero
      have hae_By : ∀ᵐ x ∂(volume.restrict (Metric.ball y r)), v_inf x = a_lim.eval x := by
        have hEq_ae : (Metric.ball y r : Set (Euc N)) =ᵐ[volume] E :=
          MeasureTheory.ae_eq_set.mpr ⟨by
            have h1 : Metric.ball y r \ E = Metric.ball y r ∩ A_inf := by ext z; simp [E]
            rw [h1]; exact hA_null, by simp [E]⟩
        rw [Measure.restrict_congr_set hEq_ae]; exact hfull.1
      exact ⟨a_lim, ha_lim_rig, hA_null, hae_By, hfull.2⟩

/-- **Step 1 Component Rigid-Motion Dichotomy**: on any connected open subset `U ⊆ B_1 \ K_inf`,
either `U ⊆ A_inf` a.e., or `U ∩ A_inf` is null and there is a unique rigid motion `a_U` such that
`v_inf = a_U.eval` a.e. on `U` and `v_seq k → a_U.eval` in `L^2(C)` on every compact `C ⊆ U`. -/
private lemma s5_component_rigid_dichotomy {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K_seq : ℕ → Set (Euc N)} {v_seq : ℕ → Euc N → Euc N}
    {K_inf A_inf : Set (Euc N)} {v_inf : Euc N → Euc N}
    (hv_ld : ∀ k, InLD (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k))
    (hstrain : Tendsto (fun k => ∫ x in Metric.ball (0 : Euc N) 1 \ K_seq k,
      frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) x)) atTop (𝓝 0))
    (hK_inf_cl : IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1))
    (hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ x ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist x y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ x ∈ K_seq k, dist x y < ε))
    (hA_meas : MeasurableSet A_inf)
    (hA_inf : ∀ᵐ x ∂(volume.restrict A_inf), Tendsto (fun k => ‖v_seq k x‖) atTop atTop)
    (hv_conv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
      Tendsto (fun k => v_seq k x) atTop (𝓝 (v_inf x)))
    {U : Set (Euc N)} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_sub : U ⊆ Metric.ball (0 : Euc N) 1 \ K_inf) :
    volume (U \ A_inf) = 0 ∨
    ∃ a : AffineMapN N, a.IsRigid ∧ volume (U ∩ A_inf) = 0 ∧
      (∀ᵐ x ∂(volume.restrict U), v_inf x = a.eval x) ∧
      ∀ C : Set (Euc N), IsCompact C → C ⊆ U →
        Tendsto (fun k => ∫ x in C, ‖v_seq k x - a.eval x‖ ^ 2) atTop (𝓝 0) := by
  have hlocal : ∀ (y : Euc N) (r : ℝ), 0 < r → Metric.closedBall y (6 * r) ⊆ U →
      volume (Metric.ball y r \ A_inf) = 0 ∨
      ∃ a : AffineMapN N, a.IsRigid ∧ volume (Metric.ball y r ∩ A_inf) = 0 ∧
        (∀ᵐ x ∂(volume.restrict (Metric.ball y r)), v_inf x = a.eval x) ∧
        Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq k x - a.eval x‖ ^ 2) atTop (𝓝 0) :=
    fun y r hr hcb6 => s5_local_ball_dichotomy hN ext hv_ld hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv y r hr (hcb6.trans hU_sub)
  -- Globalize local ball dichotomy over connected open U!
  let U_inf := { y ∈ U | ∃ r > 0, Metric.ball y r ⊆ U ∧ volume (Metric.ball y r \ A_inf) = 0 }
  let U_fin := { y ∈ U | ∃ r > 0, Metric.ball y r ⊆ U ∧ volume (Metric.ball y r ∩ A_inf) = 0 }
  have hUinf_open : IsOpen U_inf := Metric.isOpen_iff.mpr fun y ⟨_, r, hr, hsub, hnull⟩ =>
    ⟨r, hr, fun z hz => by
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
      exact ⟨hsub hz, δ, hδ, hδ_sub.trans hsub, measure_mono_null (Set.sdiff_subset_sdiff_left hδ_sub) hnull⟩⟩
  have hUfin_open : IsOpen U_fin := Metric.isOpen_iff.mpr fun y ⟨_, r, hr, hsub, hnull⟩ =>
    ⟨r, hr, fun z hz => by
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
      exact ⟨hsub hz, δ, hδ, hδ_sub.trans hsub, measure_mono_null (inter_subset_inter_left _ hδ_sub) hnull⟩⟩
  have hU_cov : U ⊆ U_inf ∪ U_fin := fun y hy => by
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open y hy
    have hcb6 : Metric.closedBall y (6 * (ρ / 7)) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub
    have hball : Metric.ball y (ρ / 7) ⊆ U :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb6
    rcases hlocal y (ρ / 7) (by positivity) hcb6 with h1 | ⟨_, _, h2, _, _⟩
    · exact Or.inl ⟨hy, ρ / 7, by positivity, hball, h1⟩
    · exact Or.inr ⟨hy, ρ / 7, by positivity, hball, h2⟩
  have hU_disj : Disjoint U_inf U_fin := Set.disjoint_left.mpr fun y ⟨_, r₁, hr₁, _, h1⟩ ⟨_, r₂, hr₂, _, h2⟩ => by
    set r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball y r ⊆ (Metric.ball y r₁ \ A_inf) ∪ (Metric.ball y r₂ ∩ A_inf) := fun z hz => by
      by_cases hzA : z ∈ A_inf
      · exact Or.inr ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hzA⟩
      · exact Or.inl ⟨Metric.ball_subset_ball (min_le_left _ _) hz, hzA⟩
    have h0 : volume (Metric.ball y r) = 0 := measure_mono_null hsub (measure_union_null h1 h2)
    exact (Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self hr⟩).ne' h0
  have hconn_dich : ∀ {W₁ W₂ : Set (Euc N)}, IsOpen W₁ → IsOpen W₂ → Disjoint W₁ W₂ → U ⊆ W₁ ∪ W₂ → U ⊆ W₁ ∨ U ⊆ W₂ := by
    intro W₁ W₂ hW₁ hW₂ hdisj hcov
    by_contra hnot; push Not at hnot
    obtain ⟨x₁, hx₁U, hx₁not⟩ := Set.not_subset.mp hnot.1
    obtain ⟨x₂, hx₂U, hx₂not⟩ := Set.not_subset.mp hnot.2
    have hx₁ : x₁ ∈ U ∩ W₂ := ⟨hx₁U, (hcov hx₁U).resolve_left hx₁not⟩
    have hx₂ : x₂ ∈ U ∩ W₁ := ⟨hx₂U, (hcov hx₂U).resolve_right hx₂not⟩
    obtain ⟨z, _, hz₁, hz₂⟩ := hU_conn.2 W₁ W₂ hW₁ hW₂ hcov ⟨x₂, hx₂⟩ ⟨x₁, hx₁⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  rcases hconn_dich hUinf_open hUfin_open hU_disj hU_cov with hsub_inf | hsub_fin
  · -- Case 1: U ⊆ U_inf → volume (U \ A_inf) = 0 by Lindelöf countable cover!
    left
    have hcov_U : U ⊆ ⋃ y : U, Metric.ball y.1 (Classical.choose (hsub_inf y.2).2) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (Classical.choose_spec (hsub_inf hx).2).1⟩
    obtain ⟨s, hs_count, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun y : U => Metric.ball y.1 (Classical.choose (hsub_inf y.2).2)) (fun _ => Metric.isOpen_ball)
    have hsub_s : U \ A_inf ⊆ ⋃ y ∈ s, (Metric.ball y.1 (Classical.choose (hsub_inf y.2).2) \ A_inf) := fun x ⟨hxU, hxA⟩ => by
      have hx1 : x ∈ ⋃ y ∈ s, Metric.ball y.1 (Classical.choose (hsub_inf y.2).2) := by rw [hs_eq]; exact hcov_U hxU
      simp only [mem_iUnion] at hx1 ⊢
      obtain ⟨y, hy, hxB⟩ := hx1; exact ⟨y, hy, hxB, hxA⟩
    exact measure_mono_null hsub_s ((measure_biUnion_null_iff hs_count).mpr fun y _ => (Classical.choose_spec (hsub_inf y.2).2).2.2)
  · -- Case 2: U ⊆ U_fin → every y ∈ U has a local rigid motion a_y; by connectedness all a_y coincide!
    right
    obtain ⟨y₀, hy₀⟩ := hU_conn.nonempty
    obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀
    have hcb6₀ : Metric.closedBall y₀ (6 * (ρ₀ / 7)) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hρ₀_sub
    have hloc₀ := hlocal y₀ (ρ₀ / 7) (by positivity) hcb6₀
    obtain ⟨a₀, ha₀_rig, _, hv₀, _⟩ : ∃ a : AffineMapN N, a.IsRigid ∧ volume (Metric.ball y₀ (ρ₀ / 7) ∩ A_inf) = 0 ∧
        (∀ᵐ x ∂(volume.restrict (Metric.ball y₀ (ρ₀ / 7))), v_inf x = a.eval x) ∧
        Tendsto (fun k => ∫ x in Metric.ball y₀ (ρ₀ / 7), ‖v_seq k x - a.eval x‖ ^ 2) atTop (𝓝 0) := by
      rcases hloc₀ with hnull | hex
      · exfalso
        have hball₀ : Metric.ball y₀ (ρ₀ / 7) ⊆ U :=
          (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb6₀
        exact Set.disjoint_left.mp hU_disj ⟨hy₀, ρ₀ / 7, by positivity, hball₀, hnull⟩ (hsub_fin hy₀)
      · exact hex
    let W_eq := { y ∈ U | ∃ r > 0, Metric.ball y r ⊆ U ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball y r)), v_inf x = a₀.eval x) }
    let W_ne := { y ∈ U | ∃ (a : AffineMapN N), a ≠ a₀ ∧ ∃ r > 0, Metric.ball y r ⊆ U ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball y r)), v_inf x = a.eval x) }
    have hWeq_open : IsOpen W_eq := Metric.isOpen_iff.mpr fun y ⟨_, r, hr, hsub, hv⟩ =>
      ⟨r, hr, fun z hz => by
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
        exact ⟨hsub hz, δ, hδ, hδ_sub.trans hsub, ae_restrict_of_ae_restrict_of_subset hδ_sub hv⟩⟩
    have hWne_open : IsOpen W_ne := Metric.isOpen_iff.mpr fun y ⟨_, a, hne, r, hr, hsub, hv⟩ =>
      ⟨r, hr, fun z hz => by
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
        exact ⟨hsub hz, a, hne, δ, hδ, hδ_sub.trans hsub, ae_restrict_of_ae_restrict_of_subset hδ_sub hv⟩⟩
    have hW_disj : Disjoint W_eq W_ne := Set.disjoint_left.mpr fun y ⟨_, r₁, hr₁, _, hv₁⟩ ⟨_, a, hne, r₂, hr₂, _, hv₂⟩ => by
      set r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have hpos : 0 < volume (Metric.ball y r) := Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self hr⟩
      have hae : ∀ᵐ x ∂(volume.restrict (Metric.ball y r)), a.eval x = a₀.eval x := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_right _ _)) hv₂,
          ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_left _ _)) hv₁] with x hx2 hx1
        rw [← hx2, hx1]
      exact hne (s5_affine_eq_of_ae_eq_pos_vol hN hr measurableSet_ball subset_rfl hpos hae)
    have hW_cov : U ⊆ W_eq ∪ W_ne := fun y hy => by
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open y hy
      have hcb6 : Metric.closedBall y (6 * (ρ / 7)) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub
      have hball : Metric.ball y (ρ / 7) ⊆ U :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb6
      rcases hlocal y (ρ / 7) (by positivity) hcb6 with hnull | ⟨a, _, _, hv, _⟩
      · exfalso; exact Set.disjoint_left.mp hU_disj ⟨hy, ρ / 7, by positivity, hball, hnull⟩ (hsub_fin hy)
      · by_cases heq : a = a₀
        · subst heq; exact Or.inl ⟨hy, ρ / 7, by positivity, hball, hv⟩
        · exact Or.inr ⟨hy, a, heq, ρ / 7, by positivity, hball, hv⟩
    have hy₀_Weq : y₀ ∈ W_eq := by
      have hball₀ : Metric.ball y₀ (ρ₀ / 7) ⊆ U :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb6₀
      rcases hloc₀ with hnull | ⟨a, _, _, hv, _⟩
      · exfalso; exact Set.disjoint_left.mp hU_disj ⟨hy₀, ρ₀ / 7, by positivity, hball₀, hnull⟩ (hsub_fin hy₀)
      · have heq : a = a₀ := by
          -- Wait: we already chose a₀ from hloc₀! Let's get a₀ directly from hloc₀!
          exact s5_affine_eq_of_ae_eq_pos_vol hN (by positivity : (0 : ℝ) < ρ₀ / 7) measurableSet_ball subset_rfl
            (Metric.isOpen_ball.measure_pos volume ⟨y₀, Metric.mem_ball_self (by positivity)⟩)
            (by filter_upwards [hv, hv₀] with x h1 h2; rw [← h1, h2])
        subst heq; exact ⟨hy₀, ρ₀ / 7, by positivity, hball₀, hv⟩
    have hU_Weq : U ⊆ W_eq := by
      rcases hconn_dich hWeq_open hWne_open hW_disj hW_cov with hL | hR
      · exact hL
      · exfalso; exact Set.disjoint_left.mp hW_disj hy₀_Weq (hR hy₀)
    -- Deduce global volume (U ∩ A_inf) = 0, v_inf = a₀.eval a.e. on U, and L^2(C) convergence!
    have hUA_null : volume (U ∩ A_inf) = 0 := by
      have hcov_U : U ⊆ ⋃ y : U, Metric.ball y.1 (Classical.choose (hsub_fin y.2).2) := fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (Classical.choose_spec (hsub_fin hx).2).1⟩
      obtain ⟨s, hs_count, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun y : U => Metric.ball y.1 (Classical.choose (hsub_fin y.2).2)) (fun _ => Metric.isOpen_ball)
      have hsub_s : U ∩ A_inf ⊆ ⋃ y ∈ s, (Metric.ball y.1 (Classical.choose (hsub_fin y.2).2) ∩ A_inf) := fun x ⟨hxU, hxA⟩ => by
        have hx1 : x ∈ ⋃ y ∈ s, Metric.ball y.1 (Classical.choose (hsub_fin y.2).2) := by rw [hs_eq]; exact hcov_U hxU
        simp only [mem_iUnion] at hx1 ⊢
        obtain ⟨y, hy, hxB⟩ := hx1; exact ⟨y, hy, hxB, hxA⟩
      exact measure_mono_null hsub_s ((measure_biUnion_null_iff hs_count).mpr fun y _ => (Classical.choose_spec (hsub_fin y.2).2).2.2)
    have hUv_ae : ∀ᵐ x ∂(volume.restrict U), v_inf x = a₀.eval x := by
      have hcov_U : U ⊆ ⋃ y : U, Metric.ball y.1 (Classical.choose (hU_Weq y.2).2) := fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (Classical.choose_spec (hU_Weq hx).2).1⟩
      obtain ⟨s, hs_count, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun y : U => Metric.ball y.1 (Classical.choose (hU_Weq y.2).2)) (fun _ => Metric.isOpen_ball)
      have hnull_bad : volume ({ x ∈ U | v_inf x ≠ a₀.eval x }) = 0 := by
        have hsub_s : { x ∈ U | v_inf x ≠ a₀.eval x } ⊆
            ⋃ y ∈ s, { x ∈ Metric.ball y.1 (Classical.choose (hU_Weq y.2).2) | v_inf x ≠ a₀.eval x } := fun x ⟨hxU, hne⟩ => by
          have hx1 : x ∈ ⋃ y ∈ s, Metric.ball y.1 (Classical.choose (hU_Weq y.2).2) := by rw [hs_eq]; exact hcov_U hxU
          simp only [mem_iUnion] at hx1 ⊢
          obtain ⟨y, hy, hxB⟩ := hx1; exact ⟨y, hy, hxB, hne⟩
        refine measure_mono_null hsub_s ((measure_biUnion_null_iff hs_count).mpr fun y _ => ?_)
        have hv_y := (Classical.choose_spec (hU_Weq y.2).2).2.2
        rw [ae_iff, Measure.restrict_apply' measurableSet_ball] at hv_y
        have heq : { x ∈ Metric.ball y.1 (Classical.choose (hU_Weq y.2).2) | v_inf x ≠ a₀.eval x } =
            { x | ¬ v_inf x = a₀.eval x } ∩ Metric.ball y.1 (Classical.choose (hU_Weq y.2).2) := by
          ext x; simp [and_comm]
        rwa [heq]
      rw [ae_iff, Measure.restrict_apply' hU_open.measurableSet]
      have heq : { x | ¬ v_inf x = a₀.eval x } ∩ U = { x ∈ U | v_inf x ≠ a₀.eval x } := by ext x; simp [and_comm]
      rwa [heq]
    refine ⟨a₀, ha₀_rig, hUA_null, hUv_ae, fun C hC_cpct hCU => ?_⟩
    -- Finite subcover of compact C ⊆ U by local L^2-convergent balls!
    have hrad_C : ∀ y ∈ C, ∃ r > 0, Metric.closedBall y (6 * r) ⊆ U ∧
        Tendsto (fun k => ∫ x in Metric.ball y r, ‖v_seq k x - a₀.eval x‖ ^ 2) atTop (𝓝 0) ∧
        (∀ᶠ k in atTop, IntegrableOn (fun x => ‖v_seq k x - a₀.eval x‖ ^ 2) (Metric.ball y r) volume) := by
      intro y hy
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open y (hCU hy)
      have hcb6 : Metric.closedBall y (6 * (ρ / 7)) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub
      have hball : Metric.ball y (ρ / 7) ⊆ U :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb6
      rcases hlocal y (ρ / 7) (by positivity) hcb6 with hnull | ⟨a, _, _, hv, ht⟩
      · exfalso; exact Set.disjoint_left.mp hU_disj ⟨hCU hy, ρ / 7, by positivity, hball, hnull⟩ (hsub_fin (hCU hy))
      · have heq : a = a₀ := s5_affine_eq_of_ae_eq_pos_vol hN (by positivity : (0 : ℝ) < ρ / 7) measurableSet_ball subset_rfl
          (Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self (by positivity)⟩)
          (by filter_upwards [hv, ae_restrict_of_ae_restrict_of_subset hball hUv_ae] with x h1 h2; rw [← h1, h2])
        rw [heq] at ht
        -- Also eventually integrable on B(y, ρ/7) because K_seq k misses closedBall y (ρ/7) eventually!
        have hint_ev : ∀ᶠ k in atTop, IntegrableOn (fun x => ‖v_seq k x - a₀.eval x‖ ^ 2) (Metric.ball y (ρ / 7)) volume := by
          obtain ⟨_, F, hF_cl, hKF⟩ := hK_inf_cl
          have hcb_sub : Metric.closedBall y (ρ / 7) ⊆ Metric.ball (0 : Euc N) 1 :=
            (Metric.closedBall_subset_closedBall (by linarith)).trans (hcb6.trans (hU_sub.trans Set.sdiff_subset))
          have hpos_d : ∀ z ∈ Metric.closedBall y (ρ / 7), ∃ δ > 0, Metric.ball z δ ⊆ Fᶜ := fun z hz =>
            Metric.isOpen_iff.mp hF_cl.isOpen_compl z fun hzF =>
              (hU_sub (hcb6 (Metric.closedBall_subset_closedBall (by linarith) hz))).2 (by rw [hKF]; exact ⟨hzF, hcb_sub hz⟩)
          let rfun : Euc N → ℝ := fun z => if h : z ∈ Metric.closedBall y (ρ / 7) then (Classical.choose (hpos_d z h)) / 2 else 1
          have hrfun_pos : ∀ z ∈ Metric.closedBall y (ρ / 7), 0 < rfun z := fun z hz => by
            dsimp only [rfun]; simp only [hz, ↓reduceDIte]; exact half_pos (Classical.choose_spec (hpos_d z hz)).1
          obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_closedBall y (ρ / 7)).elim_nhds_subcover
            (fun z => Metric.ball z (rfun z)) (fun z hz => Metric.ball_mem_nhds z (hrfun_pos z hz))
          have hs_ne : s.Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hmem := hs_cov (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ ρ / 7))
            simp [hempty] at hmem
          set δ₀ := s.inf' hs_ne rfun
          have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun z hz => hrfun_pos z (hs_sub z hz)
          filter_upwards [hHaus (Metric.closedBall y (ρ / 7)) (isCompact_closedBall _ _) hcb_sub δ₀ hδ₀_pos] with k hk
          have hsub_dom : Metric.closedBall y (ρ / 7) ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun w hw => by
            refine ⟨hcb_sub hw, fun hwK => ?_⟩
            obtain ⟨z₀, hz₀_K, hdist⟩ := hk.1 w ⟨hwK, hw⟩
            have hmem_s := hs_cov hw; simp only [mem_iUnion] at hmem_s
            obtain ⟨z, hz_s, hw_ball⟩ := hmem_s
            have hz_cb : z ∈ Metric.closedBall y (ρ / 7) := hs_sub z hz_s
            have hδ_le : δ₀ ≤ rfun z := Finset.inf'_le rfun hz_s
            have hspec := Classical.choose_spec (hpos_d z hz_cb)
            have hz₀_in : z₀ ∈ Metric.ball z (Classical.choose (hpos_d z hz_cb)) := by
              rw [Metric.mem_ball] at hw_ball ⊢
              have hr_eq : rfun z = Classical.choose (hpos_d z hz_cb) / 2 := by dsimp only [rfun]; simp [hz_cb]
              rw [hr_eq] at hw_ball hδ_le; linarith [dist_triangle z₀ w z, dist_comm w z₀]
            exact hspec.2 hz₀_in (by rw [hKF] at hz₀_K; exact hz₀_K.1)
          have hv2 := ((s5_weakGrad_spec (hv_ld k).1).2 (Metric.closedBall y (ρ / 7)) (isCompact_closedBall _ _) hsub_dom).1
          have ha2 : IntegrableOn (fun x => ‖a₀.eval x‖ ^ 2) (Metric.closedBall y (ρ / 7)) volume :=
            ((s5_affine_eval_cont a₀).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
          have haes : AEStronglyMeasurable (fun x => ‖v_seq k x - a₀.eval x‖ ^ 2) (volume.restrict (Metric.closedBall y (ρ / 7))) :=
            ((((s5_weakGrad_spec (hv_ld k).1).1.1.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono hsub_dom le_rfl)).sub (s5_affine_eval_cont a₀).aestronglyMeasurable).norm).pow 2
          have hint_cb : IntegrableOn (fun x => ‖v_seq k x - a₀.eval x‖ ^ 2) (Metric.closedBall y (ρ / 7)) volume :=
            ((hv2.const_mul 2).add (ha2.const_mul 2)).mono' haes (Eventually.of_forall fun x => by
              change ‖‖v_seq k x - a₀.eval x‖ ^ 2‖ ≤ 2 * ‖v_seq k x‖ ^ 2 + 2 * ‖a₀.eval x‖ ^ 2
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have htri := norm_sub_le (v_seq k x) (a₀.eval x)
              nlinarith [norm_nonneg (v_seq k x - a₀.eval x), sq_nonneg (‖v_seq k x‖ - ‖a₀.eval x‖)])
          exact hint_cb.mono_set Metric.ball_subset_closedBall
        exact ⟨ρ / 7, by positivity, hcb6, ht, hint_ev⟩
    let rC : Euc N → ℝ := fun y => if h : y ∈ C then Classical.choose (hrad_C y h) else 1
    have hrC_pos : ∀ y ∈ C, 0 < rC y := fun y hy => by
      dsimp only [rC]; simp only [hy, ↓reduceDIte]; exact (Classical.choose_spec (hrad_C y hy)).1
    obtain ⟨s, hs_sub, hs_cov⟩ := hC_cpct.elim_nhds_subcover (fun y => Metric.ball y (rC y))
      (fun y hy => Metric.ball_mem_nhds y (hrC_pos y hy))
    have hsum_tend : Tendsto (fun k => ∑ y ∈ s, ∫ x in Metric.ball y (rC y), ‖v_seq k x - a₀.eval x‖ ^ 2) atTop (𝓝 0) := by
      have hsum : ∀ (t : Finset (Euc N)), (∀ y ∈ t, y ∈ C) →
          Tendsto (fun k => ∑ y ∈ t, ∫ x in Metric.ball y (rC y), ‖v_seq k x - a₀.eval x‖ ^ 2) atTop (𝓝 0) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert y t hy ih =>
          simp_rw [Finset.sum_insert hy]
          have hyC : y ∈ C := ht y (Finset.mem_insert_self y t)
          have hty : Tendsto (fun k => ∫ x in Metric.ball y (rC y), ‖v_seq k x - a₀.eval x‖ ^ 2) atTop (𝓝 0) := by
            have h1 := (Classical.choose_spec (hrad_C y hyC)).2.2.1
            have hr_eq : rC y = Classical.choose (hrad_C y hyC) := by dsimp only [rC]; simp [hyC]
            rwa [hr_eq]
          simpa using hty.add (ih fun z hz => ht z (Finset.mem_insert_of_mem hz))
      exact hsum s hs_sub
    have hsum_int : ∀ᶠ k in atTop, ∀ y ∈ s, IntegrableOn (fun x => ‖v_seq k x - a₀.eval x‖ ^ 2) (Metric.ball y (rC y)) volume := by
      rw [Filter.eventually_all_finset]
      intro y hy
      have hyC : y ∈ C := hs_sub y hy
      have h1 := (Classical.choose_spec (hrad_C y hyC)).2.2.2
      have hr_eq : rC y = Classical.choose (hrad_C y hyC) := by dsimp only [rC]; simp [hyC]
      rwa [hr_eq]
    have hle_ev : ∀ᶠ k in atTop,
        (∫ x in C, ‖v_seq k x - a₀.eval x‖ ^ 2) ≤
          ∑ y ∈ s, ∫ x in Metric.ball y (rC y), ‖v_seq k x - a₀.eval x‖ ^ 2 := by
      filter_upwards [hsum_int] with k hk
      have hfin_union : ∀ (u : Finset (Euc N)),
          (∀ y ∈ u, IntegrableOn (fun x => ‖v_seq k x - a₀.eval x‖ ^ 2) (Metric.ball y (rC y)) volume) →
          IntegrableOn (fun x => ‖v_seq k x - a₀.eval x‖ ^ 2) (⋃ y ∈ u, Metric.ball y (rC y)) volume ∧
          (∫ x in ⋃ y ∈ u, Metric.ball y (rC y), ‖v_seq k x - a₀.eval x‖ ^ 2) ≤
            ∑ y ∈ u, ∫ x in Metric.ball y (rC y), ‖v_seq k x - a₀.eval x‖ ^ 2 := by
        intro u
        induction u using Finset.induction_on with
        | empty => intro _; simp [IntegrableOn]
        | @insert y t hy ih =>
          intro hku
          have h1 := hku y (Finset.mem_insert_self y t)
          have h2 := ih (fun z hz => hku z (Finset.mem_insert_of_mem hz))
          have hu_eq : (⋃ z ∈ insert y t, Metric.ball z (rC z)) = Metric.ball y (rC y) ∪ (⋃ z ∈ t, Metric.ball z (rC z)) := by
            ext x; simp [mem_iUnion, Finset.mem_insert]
          rw [hu_eq, Finset.sum_insert hy]
          refine ⟨h1.union h2.1, ?_⟩
          have hsplit : Metric.ball y (rC y) ∪ (⋃ z ∈ t, Metric.ball z (rC z)) =
              Metric.ball y (rC y) ∪ ((⋃ z ∈ t, Metric.ball z (rC z)) \ Metric.ball y (rC y)) := by
            ext x; simp only [mem_union, Set.mem_sdiff]; tauto
          have hmeas_t : MeasurableSet ((⋃ z ∈ t, Metric.ball z (rC z)) \ Metric.ball y (rC y)) :=
            (Finset.measurableSet_biUnion t fun _ _ => measurableSet_ball).diff measurableSet_ball
          rw [hsplit, setIntegral_union disjoint_sdiff_self_right hmeas_t h1 (h2.1.mono_set Set.sdiff_subset)]
          have hmono := setIntegral_mono_set h2.1 (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall (Set.sdiff_subset (s := ⋃ z ∈ t, Metric.ball z (rC z)) (t := Metric.ball y (rC y))))
          linarith [h2.2]
      have hfu := hfin_union s hk
      exact le_trans (setIntegral_mono_set hfu.1 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs_cov)) hfu.2
    exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hle_ev hsum_tend

/-- Helper: both open half-balls `{⟪y - x, ν⟫ > 0} ∩ B(x, s)` and `{⟪y - x, ν⟫ < 0} ∩ B(x, s)`
have relative Lebesgue volume at least `1 / 2` (in fact `= 1 / 2`). -/
private lemma s5_volume_halfball_ge_half {N : ℕ} (hN : 2 ≤ N)
    (x ν : Euc N) (hν : ‖ν‖ = 1) {s : ℝ} (hs : 0 < s) :
    (1 / 2 : ℝ) ≤ (volume ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal ∧
    (1 / 2 : ℝ) ≤ (volume ({ y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal := by
  obtain ⟨R, hR⟩ := exists_rot_to_eN hN ν hν
  let flip : Euc N → Euc N := fun z => x - (z - x)
  have hflip_inv : ∀ z, flip (flip z) = z := fun z => by dsimp only [flip]; abel
  have hflip_mp : MeasurePreserving flip volume volume := by
    have h1 : flip = (fun w => (x + x) + w) ∘ (fun z => -z) := by ext z i; simp [flip]; ring
    rw [h1]; exact (measurePreserving_add_left volume (x + x)).comp (Measure.measurePreserving_neg volume)
  have hflip_pre : flip ⁻¹' ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) =
      { y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s := by
    ext z; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, flip]
    have hsub : x - (z - x) - x = -(z - x) := by abel
    rw [hsub, inner_neg_left, norm_neg]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩⟩
  have hHpos_meas : MeasurableSet ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) :=
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet.inter measurableSet_ball
  have hvol_eq : volume ({ y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s) =
      volume ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) := by
    rw [← hflip_pre, hflip_mp.measure_preimage hHpos_meas.nullMeasurableSet]
  have hhp0 : volume { y | inner ℝ (y - x) ν = 0 } = 0 := by
    let T : Euc N → Euc N := fun w => x + (1 : ℝ) • R.symm w
    have himg : T '' { w | lastCoord hN w = 0 } = { y | inner ℝ (y - x) ν = 0 } := by
      ext z; simp only [mem_image, mem_ofPred_eq, T, one_smul]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [add_sub_cancel_left]
        calc inner ℝ (R.symm w) ν = inner ℝ (R (R.symm w)) (R ν) := (R.inner_map_map _ _).symm
          _ = lastCoord hN w := by rw [R.apply_symm_apply, hR, s5_inner_eN]
          _ = 0 := hw
      · intro hz; refine ⟨R (z - x), ?_, by simp⟩; rw [← s5_inner_eN, ← hR, R.inner_map_map]; exact hz
    have hmeas0 : MeasurableSet { w : Euc N | lastCoord hN w = 0 } :=
      (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous continuous_const).measurableSet
    have hvol := s5_volume_affine_sim R x zero_lt_one hmeas0
    dsimp only at hvol; rw [himg] at hvol
    rw [hvol, s5_volume_hyperplane_zero hN 0, mul_zero]
  have hsum_ge : volume (Metric.ball x s) ≤
      volume ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) +
      volume ({ y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s) := by
    have hsub : Metric.ball x s ⊆ ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) ∪
        ({ y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s) ∪ { y | inner ℝ (y - x) ν = 0 } := fun z hz => by
      rcases lt_trichotomy (inner ℝ (z - x) ν) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hlt, hz⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inl ⟨hgt, hz⟩)
    calc volume (Metric.ball x s)
        ≤ volume (({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) ∪
            ({ y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s)) + volume { y | inner ℝ (y - x) ν = 0 } :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
      _ ≤ _ := by rw [hhp0, add_zero]; exact measure_union_le _ _
  have hB_fin : volume (Metric.ball x s) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x s).measure_lt_top
  have hH_fin : volume ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin
  have hB_pos : 0 < (volume (Metric.ball x s)).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hs⟩).ne' hB_fin.ne
  rw [hvol_eq] at hsum_ge
  have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hH_fin, hH_fin⟩).ne hsum_ge
  rw [ENNReal.toReal_add hH_fin.ne hH_fin.ne] at htr
  have h1 : (1 / 2 : ℝ) ≤ (volume ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal := by
    rw [le_div_iff₀ hB_pos]; linarith
  exact ⟨h1, by rwa [hvol_eq]⟩

/-- **Step 1 Two-Phase Lower Semicontinuity**: given the limit crack `K_inf` (`H^{N-1}(K_inf) < ⊤`),
the open union of `a_inf`-components `P_pos ⊆ B_1 \ K_inf`, and the GSBD^2 compactness limit `(A_inf, v_inf)`,
proves `perimeter P_pos B_1 < ⊤`, `Sigma_inf := reducedBoundary P_pos ∩ B_1 ⊆ K_inf`, and for every open `U ⊆ B_1`:
`H^{N-1}(Sigma_inf ∩ U) ≤ liminf H^{N-1}(K_k ∩ U)` and `H^{N-1}(Sigma_inf ∩ U) ≤ ν_inf U`. -/
private lemma s5_step1_two_phase_lsc {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K_seq : ℕ → Set (Euc N)} {v_seq : ℕ → Euc N → Euc N}
    {K_inf A_inf : Set (Euc N)} {v_inf : Euc N → Euc N} {ν_inf : Measure (Euc N)}
    {a_inf : AffineMapN N} (ha_inf_rig : a_inf.IsRigid)
    (hv_ld : ∀ k, InLD (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k))
    (hstrain : Tendsto (fun k => ∫ x in Metric.ball (0 : Euc N) 1 \ K_seq k,
      frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) x)) atTop (𝓝 0))
    (hK_inf_cl : IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1))
    (hK_inf_fin : hausdorffEuc (N - 1) (K_inf ∩ Metric.ball (0 : Euc N) 1) < ⊤)
    (hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ x ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist x y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ x ∈ K_seq k, dist x y < ε))
    (hν_usc : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ C)) atTop ≤ ν_inf C)
    (hA_meas : MeasurableSet A_inf)
    (hA_inf : ∀ᵐ x ∂(volume.restrict A_inf), Tendsto (fun k => ‖v_seq k x‖) atTop atTop)
    (hv_conv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
      Tendsto (fun k => v_seq k x) atTop (𝓝 (v_inf x)))
    (hcc_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) ((JumpSet v_inf (Metric.ball (0 : Euc N) 1) ∪ reducedBoundary A_inf) ∩ U) ≤
        Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ U)) atTop) :
    let U_comp := Metric.ball (0 : Euc N) 1 \ K_inf
    let P_pos := { y ∈ U_comp | volume (connectedComponentIn U_comp y ∩ A_inf) = 0 ∧
      ∀ᵐ z ∂(volume.restrict (connectedComponentIn U_comp y)), v_inf z = a_inf.eval z }
    let Sigma_inf := reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1
    IsOpen P_pos ∧ P_pos ⊆ U_comp ∧
    (∀ x ∈ P_pos, connectedComponentIn U_comp x ⊆ P_pos) ∧
    perimeter P_pos (Metric.ball (0 : Euc N) 1) < ⊤ ∧
    Sigma_inf ⊆ K_inf ∧
    (∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) (Sigma_inf ∩ U) ≤ Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ U)) atTop ∧
      hausdorffEuc (N - 1) (Sigma_inf ∩ U) ≤ ν_inf U) := by
  intro U_comp P_pos Sigma_inf
  have hUc_open : IsOpen U_comp := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_inf_cl
    have heq : U_comp = Metric.ball (0 : Euc N) 1 \ F := by ext x; simp only [U_comp, Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hP_comp : ∀ x ∈ P_pos, connectedComponentIn U_comp x ⊆ P_pos := fun x hx y hy => by
    have heq : connectedComponentIn U_comp y = connectedComponentIn U_comp x :=
      (connectedComponentIn_eq hy).symm
    refine ⟨connectedComponentIn_subset U_comp x hy, ?_, ?_⟩
    · rw [heq]; exact hx.2.1
    · rw [heq]; exact hx.2.2
  have hP_open : IsOpen P_pos := isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨connectedComponentIn U_comp x, hP_comp x hx, hUc_open.connectedComponentIn, mem_connectedComponentIn hx.1⟩
  have hP_sub : P_pos ⊆ U_comp := fun _ hx => hx.1
  have hQ_open : IsOpen (U_comp \ P_pos) := isOpen_iff_forall_mem_open.mpr fun x ⟨hxU, hxnotP⟩ => by
    refine ⟨connectedComponentIn U_comp x, fun y hy => ⟨connectedComponentIn_subset U_comp x hy, fun hyP => ?_⟩,
      hUc_open.connectedComponentIn, mem_connectedComponentIn hxU⟩
    have hx_in : x ∈ connectedComponentIn U_comp y := by
      rw [← connectedComponentIn_eq hy]; exact mem_connectedComponentIn hxU
    exact hxnotP (hP_comp y hyP hx_in)
  -- Essential boundary of P_pos in B_1 is contained in K_inf!
  have hess_sub : essentialBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 ⊆ K_inf := by
    rintro x ⟨hxess, hxB⟩
    by_contra hxnotK
    have hxU : x ∈ U_comp := ⟨hxB, hxnotK⟩
    by_cases hxP : x ∈ P_pos
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hP_open x hxP
      apply hxess.2
      have h0 : ∀ᶠ s in 𝓝[>] 0, (volume (P_posᶜ ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal = 0 := by
        filter_upwards [eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hr) fun s hs _ => hs)] with s hs
        have hemp : P_posᶜ ∩ Metric.ball x s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ =>
          hz1 (hsub (Metric.ball_subset_ball (le_of_lt hs) hz2))
        simp [hemp]
      exact tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm)
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hQ_open x ⟨hxU, hxP⟩
      apply hxess.1
      have h0 : ∀ᶠ s in 𝓝[>] 0, (volume (P_pos ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal = 0 := by
        filter_upwards [eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hr) fun s hs _ => hs)] with s hs
        have hemp : P_pos ∩ Metric.ball x s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ =>
          (hsub (Metric.ball_subset_ball (le_of_lt hs) hz2)).2 hz1
        simp [hemp]
      exact tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm)
  have hSig_sub_K : Sigma_inf ⊆ K_inf := fun x ⟨⟨ν, hν_sph, hdz⟩, hxB⟩ => by
    have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hν_sph
    refine hess_sub ⟨⟨?_, ?_⟩, hxB⟩
    · intro hdz0
      have hle_sum : ∀ s > 0,
          (volume ({ y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal ≤
          (volume (P_pos ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal +
          (volume (symmDiff P_pos { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal := by
        intro s _
        have hsub : { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s ⊆
            (P_pos ∩ Metric.ball x s) ∪ (symmDiff P_pos { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) := by
          intro z ⟨hzH, hzB⟩
          by_cases hzP : z ∈ P_pos
          · exact Or.inl ⟨hzP, hzB⟩
          · exact Or.inr ⟨Or.inr ⟨hzH, hzP⟩, hzB⟩
        have hB_fin : volume (Metric.ball x s) < ⊤ :=
          lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x s).measure_lt_top
        have h1_fin : volume (P_pos ∩ Metric.ball x s) < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin
        have h2_fin : volume (symmDiff P_pos { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) < ⊤ :=
          lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin
        have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h1_fin, h2_fin⟩).ne (le_trans (measure_mono hsub) (measure_union_le _ _))
        rw [ENNReal.toReal_add h1_fin.ne h2_fin.ne] at htr
        rw [← add_div]
        exact div_le_div_of_nonneg_right htr ENNReal.toReal_nonneg
      have hcontra := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hdz0.add hdz)
        (eventually_nhdsWithin_of_forall fun s hs => le_trans (s5_volume_halfball_ge_half hN x ν hν_norm hs).1 (hle_sum s hs))
      norm_num at hcontra
    · intro hdz0
      have hle_sum : ∀ s > 0,
          (volume ({ y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal ≤
          (volume (P_posᶜ ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal +
          (volume (symmDiff P_pos { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s)).toReal / (volume (Metric.ball x s)).toReal := by
        intro s _
        have hsub : { y | inner ℝ (y - x) ν < 0 } ∩ Metric.ball x s ⊆
            (P_posᶜ ∩ Metric.ball x s) ∪ (symmDiff P_pos { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) := by
          intro z ⟨hzH, hzB⟩
          by_cases hzP : z ∈ P_pos
          · exact Or.inr ⟨Or.inl ⟨hzP, by change ¬ (0 < inner ℝ (z - x) ν); linarith [show inner ℝ (z - x) ν < 0 from hzH]⟩, hzB⟩
          · exact Or.inl ⟨hzP, hzB⟩
        have hB_fin : volume (Metric.ball x s) < ⊤ :=
          lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x s).measure_lt_top
        have h1_fin : volume (P_posᶜ ∩ Metric.ball x s) < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin
        have h2_fin : volume (symmDiff P_pos { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x s) < ⊤ :=
          lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin
        have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h1_fin, h2_fin⟩).ne (le_trans (measure_mono hsub) (measure_union_le _ _))
        rw [ENNReal.toReal_add h1_fin.ne h2_fin.ne] at htr
        rw [← add_div]
        exact div_le_div_of_nonneg_right htr ENNReal.toReal_nonneg
      have hcontra := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hdz0.add hdz)
        (eventually_nhdsWithin_of_forall fun s hs => le_trans (s5_volume_halfball_ge_half hN x ν hν_norm hs).2 (hle_sum s hs))
      norm_num at hcontra
  have hP_per_fin : perimeter P_pos (Metric.ball (0 : Euc N) 1) < ⊤ := by
    have hess_fin : hausdorffEuc (N - 1) (essentialBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono (show essentialBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 ⊆ K_inf ∩ Metric.ball (0 : Euc N) 1
        from fun x hx => ⟨hess_sub hx, hx.2⟩)) hK_inf_fin
    rw [(ext.afp00_federer_perim P_pos (Metric.ball (0 : Euc N) 1) Metric.isOpen_ball hP_open.measurableSet hess_fin).1]
    exact lt_of_le_of_lt (measure_mono (show reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 ⊆ K_inf ∩ Metric.ball (0 : Euc N) 1
      from fun x hx => ⟨hSig_sub_K hx, hx.2⟩)) hK_inf_fin
  -- Apply Caccioppoli partition two-phase theorem to show Sigma_inf ⊆ JumpSet v_inf ∪ reducedBoundary A_inf up to H^{N-1}-null!
  obtain ⟨Z_part, hZ_part_null, htwo⟩ :=
    ext.afp00_caccioppoli_partition_two_phase K_inf P_pos hK_inf_cl hK_inf_fin hP_open hP_sub hP_comp
  -- Countable set of dense rational points in U_comp \ P_pos enumerates all non-P_pos components!
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Euc N)
  let Z_rigid : Set (Euc N) := ⋃ q ∈ D,
    if hq : q ∈ U_comp \ P_pos then
      if ha : ∃ a : AffineMapN N, a.IsRigid ∧ a ≠ a_inf ∧
          (∀ᵐ z ∂(volume.restrict (connectedComponentIn U_comp q)), v_inf z = a.eval z) then
        { y : Euc N | a_inf.eval y = (Classical.choose ha).eval y }
      else ∅
    else ∅
  have hZ_rigid_null : hausdorffEuc (N - 1) Z_rigid = 0 := by
    refine (measure_biUnion_null_iff hD_count).mpr fun q _ => ?_
    split_ifs with hq ha
    · have hspec := Classical.choose_spec ha
      set a' := Classical.choose ha
      have hne_sub : (s5_affineSub a_inf a').A ≠ 0 ∨ (s5_affineSub a_inf a').b ≠ 0 := by
        by_contra h0; push Not at h0
        apply hspec.2.1.symm
        have hA : a_inf.A = a'.A := sub_eq_zero.mp h0.1
        have hb : a_inf.b = a'.b := sub_eq_zero.mp h0.2
        cases a_inf with | mk A1 b1 =>
        cases h : a' with | mk A2 b2 =>
        simp only [h] at hA hb
        exact congrArg₂ AffineMapN.mk hA hb
      have heq_set : { y : Euc N | a_inf.eval y = a'.eval y } =
          { y : Euc N | (s5_affineSub a_inf a').eval y = 0 } := by
        ext y; simp [s5_affineSub_eval, sub_eq_zero]
      rw [heq_set]
      exact s5_hausdorffEuc_skew_zero_set_eq_zero hN (s5_affineSub a_inf a') (s5_affineSub_isRigid ha_inf_rig hspec.1) hne_sub
    · simp
    · simp
  have hSig_sub_JA : Sigma_inf \ (Z_part ∪ Z_rigid) ⊆ JumpSet v_inf (Metric.ball (0 : Euc N) 1) ∪ reducedBoundary A_inf := by
    rintro x ⟨hxSig, hxnot⟩
    have hxnotP : x ∉ Z_part := fun h => hxnot (Or.inl h)
    have hxnotR : x ∉ Z_rigid := fun h => hxnot (Or.inr h)
    obtain ⟨U_m, U_l, ν, hUm_open, hUm_conn, hUm_sub, hUl_open, hUl_conn, hUl_sub, hν_in, _, _, hd_pos, hd_neg⟩ :=
      htwo x ⟨hxSig, hxnotP⟩
    have hν_sph : ν ∈ Metric.sphere (0 : Euc N) 1 := hν_in.1
    have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hν_sph
    obtain ⟨ym, hym⟩ := hUm_conn.nonempty
    have hUm_in_comp : U_m ⊆ connectedComponentIn U_comp ym :=
      hUm_conn.2.subset_connectedComponentIn hym (hUm_sub.trans hP_sub)
    have hUm_A : volume (U_m ∩ A_inf) = 0 :=
      measure_mono_null (inter_subset_inter_left _ hUm_in_comp) (hUm_sub hym).2.1
    have hUm_v : ∀ᵐ z ∂(volume.restrict U_m), v_inf z = a_inf.eval z :=
      ae_restrict_of_ae_restrict_of_subset hUm_in_comp (hUm_sub hym).2.2
    obtain ⟨yl, hyl⟩ := hUl_conn.nonempty
    have hyl_U : yl ∈ U_comp := ⟨(hUl_sub hyl).1, fun hK => (hUl_sub hyl).2 (Or.inl hK)⟩
    let C_l := connectedComponentIn U_comp yl
    have hCl_open : IsOpen C_l := hUc_open.connectedComponentIn
    have hCl_conn : IsConnected C_l := isConnected_connectedComponentIn_iff.mpr hyl_U
    have hCl_sub : C_l ⊆ U_comp := connectedComponentIn_subset U_comp yl
    have hUl_in_Cl : U_l ⊆ C_l :=
      hUl_conn.2.subset_connectedComponentIn hyl fun z hz => ⟨(hUl_sub hz).1, fun hK => (hUl_sub hz).2 (Or.inl hK)⟩
    rcases s5_component_rigid_dichotomy hN ext hv_ld hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv
        hCl_open hCl_conn hCl_sub with hCl_inf | ⟨a_l, ha_l_rig, _, hCl_v, _⟩
    · right
      refine ⟨-ν, by simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using hν_sph, ?_⟩
      have hUl_A : volume (U_l \ A_inf) = 0 := measure_mono_null (Set.sdiff_subset_sdiff_left hUl_in_Cl) hCl_inf
      have hhp0 : volume { y : Euc N | inner ℝ (y - x) ν = 0 } = 0 := by
        obtain ⟨R, hR⟩ := exists_rot_to_eN hN ν hν_norm
        let T : Euc N → Euc N := fun w => x + (1 : ℝ) • R.symm w
        have himg : T '' { w | lastCoord hN w = 0 } = { y | inner ℝ (y - x) ν = 0 } := by
          ext z; simp only [mem_image, mem_ofPred_eq, T, one_smul]
          constructor
          · rintro ⟨w, hw, rfl⟩; rw [add_sub_cancel_left]
            calc inner ℝ (R.symm w) ν = inner ℝ (R (R.symm w)) (R ν) := (R.inner_map_map _ _).symm
              _ = lastCoord hN w := by rw [R.apply_symm_apply, hR, s5_inner_eN]
              _ = 0 := hw
          · intro hz; refine ⟨R (z - x), ?_, by simp⟩; rw [← s5_inner_eN, ← hR, R.inner_map_map]; exact hz
        have hmeas0 : MeasurableSet { w : Euc N | lastCoord hN w = 0 } :=
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous continuous_const).measurableSet
        have hvol := s5_volume_affine_sim R x zero_lt_one hmeas0
        dsimp only at hvol; rw [himg] at hvol
        rw [hvol, s5_volume_hyperplane_zero hN 0, mul_zero]
      have hle : ∀ r > 0,
          (volume (symmDiff A_inf { y | 0 < inner ℝ (y - x) (-ν) } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal ≤
          (volume (polarCapPos x r 0 ν \ U_m)).toReal / (volume (Metric.ball x r)).toReal +
          (volume (polarCapNeg x r 0 ν \ U_l)).toReal / (volume (Metric.ball x r)).toReal := by
        intro r hr
        have hsub : symmDiff A_inf { y | 0 < inner ℝ (y - x) (-ν) } ∩ Metric.ball x r ⊆
            ((polarCapPos x r 0 ν \ U_m) ∪ (polarCapNeg x r 0 ν \ U_l)) ∪ ((U_m ∩ A_inf) ∪ (U_l \ A_inf) ∪ { y | inner ℝ (y - x) ν = 0 }) := by
          rintro z ⟨hzS, hzB⟩
          rcases lt_trichotomy (inner ℝ (z - x) ν) 0 with hlt | heq | hgt
          · have hzHn : 0 < inner ℝ (z - x) (-ν) := by rw [inner_neg_right]; linarith
            have hznotA : z ∉ A_inf := by
              rcases hzS with ⟨_, hnot⟩ | ⟨_, hnot⟩
              · exact absurd hzHn hnot
              · exact hnot
            by_cases hzUl : z ∈ U_l
            · exact Or.inr (Or.inl (Or.inr ⟨hzUl, hznotA⟩))
            · exact Or.inl (Or.inr ⟨⟨hzB, by linarith⟩, hzUl⟩)
          · exact Or.inr (Or.inr heq)
          · have hznotHn : ¬ (0 < inner ℝ (z - x) (-ν)) := by rw [inner_neg_right]; linarith
            have hzA : z ∈ A_inf := by
              rcases hzS with ⟨hzA, _⟩ | ⟨hzH, _⟩
              · exact hzA
              · exact absurd hzH hznotHn
            by_cases hzUm : z ∈ U_m
            · exact Or.inr (Or.inl (Or.inl ⟨hzUm, hzA⟩))
            · exact Or.inl (Or.inl ⟨⟨hzB, hgt⟩, hzUm⟩)
        have hnull3 : volume ((U_m ∩ A_inf) ∪ (U_l \ A_inf) ∪ { y | inner ℝ (y - x) ν = 0 }) = 0 :=
          measure_union_null (measure_union_null hUm_A hUl_A) hhp0
        have hB_fin : volume (Metric.ball x r) < ⊤ :=
          lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x r).measure_lt_top
        have h1_fin : volume (polarCapPos x r 0 ν \ U_m) < ⊤ :=
          lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans fun _ h => h.1)) hB_fin
        have h2_fin : volume (polarCapNeg x r 0 ν \ U_l) < ⊤ :=
          lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans fun _ h => h.1)) hB_fin
        have hmeas_le : volume (symmDiff A_inf { y | 0 < inner ℝ (y - x) (-ν) } ∩ Metric.ball x r) ≤
            volume (polarCapPos x r 0 ν \ U_m) + volume (polarCapNeg x r 0 ν \ U_l) := by
          calc _ ≤ volume ((polarCapPos x r 0 ν \ U_m) ∪ (polarCapNeg x r 0 ν \ U_l)) +
                volume ((U_m ∩ A_inf) ∪ (U_l \ A_inf) ∪ { y | inner ℝ (y - x) ν = 0 }) :=
                le_trans (measure_mono hsub) (measure_union_le _ _)
            _ = volume ((polarCapPos x r 0 ν \ U_m) ∪ (polarCapNeg x r 0 ν \ U_l)) := by rw [hnull3, add_zero]
            _ ≤ _ := measure_union_le _ _
        have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h1_fin, h2_fin⟩).ne hmeas_le
        rw [ENNReal.toReal_add h1_fin.ne h2_fin.ne] at htr
        rw [← add_div]
        exact div_le_div_of_nonneg_right htr ENNReal.toReal_nonneg
      exact squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (eventually_nhdsWithin_of_forall hle) (by simpa using hd_pos.add hd_neg)
    · -- Case 2: v_inf = a_l.eval a.e. on C_l, with a_l ≠ a_inf!
      left
      have ha_ne : a_l ≠ a_inf := by
        intro heq; subst heq
        -- If a_l = a_inf, then yl ∈ P_pos, contradicting U_l ⊆ B_1 \ (K_inf ∪ P_pos)!
        have hCl_A : volume (C_l ∩ A_inf) = 0 := by assumption
        have hyl_P : yl ∈ P_pos := ⟨hyl_U, hCl_A, hCl_v⟩
        exact (hUl_sub hyl).2 (Or.inr hyl_P)
      -- Pick a dense point q ∈ D ∩ U_l ⊆ U_comp \ P_pos!
      obtain ⟨q, hq_Ul, hq_D⟩ := hD_dense.inter_open_nonempty U_l hUl_open hUl_conn.nonempty
      have hq_UP : q ∈ U_comp \ P_pos := ⟨⟨(hUl_sub hq_Ul).1, fun hK => (hUl_sub hq_Ul).2 (Or.inl hK)⟩,
        fun hP => (hUl_sub hq_Ul).2 (Or.inr hP)⟩
      have hCq_eq : connectedComponentIn U_comp q = C_l := (connectedComponentIn_eq (hUl_in_Cl hq_Ul)).symm
      have hex_q : ∃ a : AffineMapN N, a.IsRigid ∧ a ≠ a_inf ∧
          (∀ᵐ z ∂(volume.restrict (connectedComponentIn U_comp q)), v_inf z = a.eval z) :=
        ⟨a_l, ha_l_rig, ha_ne, by rw [hCq_eq]; exact hCl_v⟩
      have hchoose_eq : Classical.choose hex_q = a_l := by
        have hspec := Classical.choose_spec hex_q
        have hspec_v : ∀ᵐ z ∂(volume.restrict C_l), v_inf z = (Classical.choose hex_q).eval z := by
          rw [← hCq_eq]; exact hspec.2.2
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hCl_open yl (mem_connectedComponentIn hyl_U)
        exact s5_affine_eq_of_ae_eq_pos_vol hN hρ measurableSet_ball subset_rfl
          (Metric.isOpen_ball.measure_pos volume ⟨yl, Metric.mem_ball_self hρ⟩)
          (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hρ_sub hspec_v,
                ae_restrict_of_ae_restrict_of_subset hρ_sub hCl_v] with z h1 h2; rw [← h1, h2])
      have hval_ne : a_inf.eval x ≠ a_l.eval x := by
        intro heq
        apply hxnotR
        refine Set.mem_iUnion₂.mpr ⟨q, hq_D, ?_⟩
        simp only [hq_UP, ↓reduceDIte, hex_q, hchoose_eq]
        exact heq
      -- Show x ∈ JumpSet v_inf B_1 with one-sided limits a_inf.eval x and a_l.eval x!
      refine ⟨hxSig.2, ν, a_inf.eval x, a_l.eval x, hval_ne, hν_sph, ?_, ?_⟩
      · intro ε hε
        obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (s5_affine_eval_cont a_inf).continuousAt ε hε
        have hev_r : ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ r < δ :=
          eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hδ) fun r hr hr0 => ⟨hr0, hr⟩)
        have hle : ∀ᶠ r in 𝓝[>] 0,
            (volume { y ∈ polarCapPos (0 : Euc N) 1 0 ν | ε < ‖v_inf (x + r • y) - a_inf.eval x‖ }).toReal ≤
            (volume (Metric.ball (0 : Euc N) 1)).toReal *
              ((volume (polarCapPos x r 0 ν \ U_m)).toReal / (volume (Metric.ball x r)).toReal) := by
          filter_upwards [hev_r] with r ⟨hr0, hrd⟩
          let T : Euc N → Euc N := fun y => x + r • y
          have hT_refl : ∀ y, x + r • (LinearIsometryEquiv.refl ℝ (Euc N)).symm y = T y := fun _ => rfl
          have hT_img : T '' { y ∈ polarCapPos (0 : Euc N) 1 0 ν | ε < ‖v_inf (x + r • y) - a_inf.eval x‖ } ⊆
              (polarCapPos x r 0 ν \ U_m) ∪ { z ∈ U_m | v_inf z ≠ a_inf.eval z } := by
            rintro _ ⟨y, ⟨⟨hyB, hyP⟩, hgt⟩, rfl⟩
            have hz_cap : T y ∈ polarCapPos x r 0 ν := by
              refine ⟨?_, ?_⟩
              · rw [Metric.mem_ball, dist_eq_norm]; dsimp only [T]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
                have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
                nlinarith
              · dsimp only [T]; rw [add_sub_cancel_left, real_inner_smul_left]
                exact mul_pos hr0 (by simpa [sub_zero] using hyP)
            by_cases hzUm : T y ∈ U_m
            · right; refine ⟨hzUm, fun heq => ?_⟩
              have hclose : dist (a_inf.eval (T y)) (a_inf.eval x) < ε := by
                apply hδ_cont
                rw [dist_eq_norm]; dsimp only [T]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
                have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
                nlinarith
              rw [dist_eq_norm] at hclose
              dsimp only [T] at heq hclose
              rw [heq] at hgt; linarith
            · left; exact ⟨hz_cap, hzUm⟩
          have hnull_Um : volume { z ∈ U_m | v_inf z ≠ a_inf.eval z } = 0 := by
            rw [ae_iff, Measure.restrict_apply' hUm_open.measurableSet] at hUm_v
            have heq : { z ∈ U_m | v_inf z ≠ a_inf.eval z } = { z | ¬ v_inf z = a_inf.eval z } ∩ U_m := by ext z; simp [and_comm]
            rwa [heq]
          have hvol_T : ∀ S : Set (Euc N), volume (T '' S) = ENNReal.ofReal (r ^ N) * volume S := fun S => by
            let tm := toMeasurable volume S
            have h1 : volume (T '' tm) = ENNReal.ofReal (r ^ N) * volume tm :=
              s5_volume_affine_sim (LinearIsometryEquiv.refl ℝ (Euc N)) x hr0 (measurableSet_toMeasurable volume S)
            have hT_meas : Measurable T := by dsimp only [T]; fun_prop
            have hT_surj : Function.Surjective T := fun z => ⟨r⁻¹ • (z - x), by
              dsimp only [T]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr0), one_smul, add_sub_cancel]⟩
            have hle1 : volume (T '' S) ≤ ENNReal.ofReal (r ^ N) * volume S := by
              rw [← measure_toMeasurable S, ← h1]; exact measure_mono (Set.image_mono (subset_toMeasurable volume S))
            have hle2 : ENNReal.ofReal (r ^ N) * volume S ≤ volume (T '' S) := by
              let tm2 := toMeasurable volume (T '' S)
              have hpre_meas : MeasurableSet (T ⁻¹' tm2) := (measurableSet_toMeasurable volume (T '' S)).preimage hT_meas
              have h2 : volume (T '' (T ⁻¹' tm2)) = ENNReal.ofReal (r ^ N) * volume (T ⁻¹' tm2) :=
                s5_volume_affine_sim (LinearIsometryEquiv.refl ℝ (Euc N)) x hr0 hpre_meas
              rw [Set.image_preimage_eq tm2 hT_surj, measure_toMeasurable] at h2
              calc ENNReal.ofReal (r ^ N) * volume S
                  ≤ ENNReal.ofReal (r ^ N) * volume (T ⁻¹' tm2) :=
                    mul_le_mul_of_nonneg_left (measure_mono ((Set.subset_preimage_image T S).trans (Set.preimage_mono (subset_toMeasurable volume (T '' S))))) bot_le
                _ = volume (T '' S) := h2.symm
            exact le_antisymm hle1 hle2
          have hmeas_le : ENNReal.ofReal (r ^ N) * volume { y ∈ polarCapPos (0 : Euc N) 1 0 ν | ε < ‖v_inf (x + r • y) - a_inf.eval x‖ } ≤
              volume (polarCapPos x r 0 ν \ U_m) := by
            rw [← hvol_T]
            calc volume (T '' _) ≤ volume (polarCapPos x r 0 ν \ U_m) + volume { z ∈ U_m | v_inf z ≠ a_inf.eval z } :=
                  le_trans (measure_mono hT_img) (measure_union_le _ _)
              _ = volume (polarCapPos x r 0 ν \ U_m) := by rw [hnull_Um, add_zero]
          have hB_fin : volume (Metric.ball x r) < ⊤ :=
            lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x r).measure_lt_top
          have hcap_fin : volume (polarCapPos x r 0 ν \ U_m) < ⊤ :=
            lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans fun _ h => h.1)) hB_fin
          have htr := ENNReal.toReal_mono hcap_fin.ne hmeas_le
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr0) N)] at htr
          have hvol_B : (volume (Metric.ball x r)).toReal = r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
            have himg_B : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x r := by
              ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T]
              constructor
              · rintro ⟨y, hy, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; simpa [sub_zero] using mul_lt_mul_of_pos_left hy hr0
              · intro hz; refine ⟨r⁻¹ • (z - x), ?_, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr0), one_smul, add_sub_cancel]⟩
                rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_lt_iff₀ hr0, mul_one]; exact hz
            rw [← himg_B, hvol_T, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr0) N)]
          have hB1_pos : 0 < (volume (Metric.ball (0 : Euc N) 1)).toReal :=
            ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
              (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall (0 : Euc N) 1).measure_lt_top).ne
          rw [hvol_B]
          have hrN_pos : 0 < r ^ N := pow_pos hr0 N
          have hmul : (volume (Metric.ball (0 : Euc N) 1)).toReal * ((volume (polarCapPos x r 0 ν \ U_m)).toReal / (r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal)) =
              (volume (polarCapPos x r 0 ν \ U_m)).toReal / r ^ N := by field_simp [ne_of_gt hB1_pos, ne_of_gt hrN_pos]
          rw [hmul, le_div_iff₀ hrN_pos]; linarith
        exact squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ => ENNReal.toReal_nonneg) hle
          (by simpa using hd_pos.const_mul (volume (Metric.ball (0 : Euc N) 1)).toReal)
      · intro ε hε
        obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (s5_affine_eval_cont a_l).continuousAt ε hε
        have hUl_v : ∀ᵐ z ∂(volume.restrict U_l), v_inf z = a_l.eval z := ae_restrict_of_ae_restrict_of_subset hUl_in_Cl hCl_v
        have hev_r : ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ r < δ :=
          eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hδ) fun r hr hr0 => ⟨hr0, hr⟩)
        have hle : ∀ᶠ r in 𝓝[>] 0,
            (volume { y ∈ polarCapNeg (0 : Euc N) 1 0 ν | ε < ‖v_inf (x + r • y) - a_l.eval x‖ }).toReal ≤
            (volume (Metric.ball (0 : Euc N) 1)).toReal *
              ((volume (polarCapNeg x r 0 ν \ U_l)).toReal / (volume (Metric.ball x r)).toReal) := by
          filter_upwards [hev_r] with r ⟨hr0, hrd⟩
          let T : Euc N → Euc N := fun y => x + r • y
          have hT_img : T '' { y ∈ polarCapNeg (0 : Euc N) 1 0 ν | ε < ‖v_inf (x + r • y) - a_l.eval x‖ } ⊆
              (polarCapNeg x r 0 ν \ U_l) ∪ { z ∈ U_l | v_inf z ≠ a_l.eval z } := by
            rintro _ ⟨y, ⟨⟨hyB, hyN⟩, hgt⟩, rfl⟩
            have hz_cap : T y ∈ polarCapNeg x r 0 ν := by
              refine ⟨?_, ?_⟩
              · rw [Metric.mem_ball, dist_eq_norm]; dsimp only [T]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
                have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
                nlinarith
              · dsimp only [T]; rw [add_sub_cancel_left, real_inner_smul_left]
                have hneg : 0 < -(inner ℝ y ν) := by simpa [sub_zero] using hyN
                nlinarith
            by_cases hzUl : T y ∈ U_l
            · right; refine ⟨hzUl, fun heq => ?_⟩
              have hclose : dist (a_l.eval (T y)) (a_l.eval x) < ε := by
                apply hδ_cont
                rw [dist_eq_norm]; dsimp only [T]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
                have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
                nlinarith
              rw [dist_eq_norm] at hclose
              dsimp only [T] at heq hclose
              rw [heq] at hgt; linarith
            · left; exact ⟨hz_cap, hzUl⟩
          have hnull_Ul : volume { z ∈ U_l | v_inf z ≠ a_l.eval z } = 0 := by
            rw [ae_iff, Measure.restrict_apply' hUl_open.measurableSet] at hUl_v
            have heq : { z ∈ U_l | v_inf z ≠ a_l.eval z } = { z | ¬ v_inf z = a_l.eval z } ∩ U_l := by ext z; simp [and_comm]
            rwa [heq]
          have hvol_T : ∀ S : Set (Euc N), volume (T '' S) = ENNReal.ofReal (r ^ N) * volume S := fun S => by
            let tm := toMeasurable volume S
            have h1 : volume (T '' tm) = ENNReal.ofReal (r ^ N) * volume tm :=
              s5_volume_affine_sim (LinearIsometryEquiv.refl ℝ (Euc N)) x hr0 (measurableSet_toMeasurable volume S)
            have hT_meas : Measurable T := by dsimp only [T]; fun_prop
            have hT_surj : Function.Surjective T := fun z => ⟨r⁻¹ • (z - x), by
              dsimp only [T]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr0), one_smul, add_sub_cancel]⟩
            have hle1 : volume (T '' S) ≤ ENNReal.ofReal (r ^ N) * volume S := by
              rw [← measure_toMeasurable S, ← h1]; exact measure_mono (Set.image_mono (subset_toMeasurable volume S))
            have hle2 : ENNReal.ofReal (r ^ N) * volume S ≤ volume (T '' S) := by
              let tm2 := toMeasurable volume (T '' S)
              have hpre_meas : MeasurableSet (T ⁻¹' tm2) := (measurableSet_toMeasurable volume (T '' S)).preimage hT_meas
              have h2 : volume (T '' (T ⁻¹' tm2)) = ENNReal.ofReal (r ^ N) * volume (T ⁻¹' tm2) :=
                s5_volume_affine_sim (LinearIsometryEquiv.refl ℝ (Euc N)) x hr0 hpre_meas
              rw [Set.image_preimage_eq tm2 hT_surj, measure_toMeasurable] at h2
              calc ENNReal.ofReal (r ^ N) * volume S
                  ≤ ENNReal.ofReal (r ^ N) * volume (T ⁻¹' tm2) :=
                    mul_le_mul_of_nonneg_left (measure_mono ((Set.subset_preimage_image T S).trans (Set.preimage_mono (subset_toMeasurable volume (T '' S))))) bot_le
                _ = volume (T '' S) := h2.symm
            exact le_antisymm hle1 hle2
          have hmeas_le : ENNReal.ofReal (r ^ N) * volume { y ∈ polarCapNeg (0 : Euc N) 1 0 ν | ε < ‖v_inf (x + r • y) - a_l.eval x‖ } ≤
              volume (polarCapNeg x r 0 ν \ U_l) := by
            rw [← hvol_T]
            calc volume (T '' _) ≤ volume (polarCapNeg x r 0 ν \ U_l) + volume { z ∈ U_l | v_inf z ≠ a_l.eval z } :=
                  le_trans (measure_mono hT_img) (measure_union_le _ _)
              _ = volume (polarCapNeg x r 0 ν \ U_l) := by rw [hnull_Ul, add_zero]
          have hB_fin : volume (Metric.ball x r) < ⊤ :=
            lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x r).measure_lt_top
          have hcap_fin : volume (polarCapNeg x r 0 ν \ U_l) < ⊤ :=
            lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans fun _ h => h.1)) hB_fin
          have htr := ENNReal.toReal_mono hcap_fin.ne hmeas_le
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr0) N)] at htr
          have hvol_B : (volume (Metric.ball x r)).toReal = r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
            have himg_B : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x r := by
              ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T]
              constructor
              · rintro ⟨y, hy, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; simpa [sub_zero] using mul_lt_mul_of_pos_left hy hr0
              · intro hz; refine ⟨r⁻¹ • (z - x), ?_, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr0), one_smul, add_sub_cancel]⟩
                rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_lt_iff₀ hr0, mul_one]; exact hz
            rw [← himg_B, hvol_T, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr0) N)]
          have hB1_pos : 0 < (volume (Metric.ball (0 : Euc N) 1)).toReal :=
            ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
              (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall (0 : Euc N) 1).measure_lt_top).ne
          rw [hvol_B]
          have hrN_pos : 0 < r ^ N := pow_pos hr0 N
          have hmul : (volume (Metric.ball (0 : Euc N) 1)).toReal * ((volume (polarCapNeg x r 0 ν \ U_l)).toReal / (r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal)) =
              (volume (polarCapNeg x r 0 ν \ U_l)).toReal / r ^ N := by field_simp [ne_of_gt hB1_pos, ne_of_gt hrN_pos]
          rw [hmul, le_div_iff₀ hrN_pos]; linarith
        exact squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ => ENNReal.toReal_nonneg) hle
          (by simpa using hd_neg.const_mul (volume (Metric.ball (0 : Euc N) 1)).toReal)
  -- Deduce l.s.c. and ≤ ν_inf on every open U ⊆ B_1!
  have hSig_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) (Sigma_inf ∩ U) ≤ Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ U)) atTop := by
    intro U hU hUB
    have hsub : Sigma_inf ∩ U ⊆ ((JumpSet v_inf (Metric.ball (0 : Euc N) 1) ∪ reducedBoundary A_inf) ∩ U) ∪ (Z_part ∪ Z_rigid) := fun x ⟨hxSig, hxU⟩ => by
      by_cases hxZ : x ∈ Z_part ∪ Z_rigid
      · exact Or.inr hxZ
      · exact Or.inl ⟨hSig_sub_JA ⟨hxSig, hxZ⟩, hxU⟩
    calc hausdorffEuc (N - 1) (Sigma_inf ∩ U)
        ≤ hausdorffEuc (N - 1) ((JumpSet v_inf (Metric.ball (0 : Euc N) 1) ∪ reducedBoundary A_inf) ∩ U) +
          hausdorffEuc (N - 1) (Z_part ∪ Z_rigid) := le_trans (measure_mono hsub) (measure_union_le _ _)
      _ = hausdorffEuc (N - 1) ((JumpSet v_inf (Metric.ball (0 : Euc N) 1) ∪ reducedBoundary A_inf) ∩ U) := by
          rw [measure_union_null hZ_part_null hZ_rigid_null, add_zero]
      _ ≤ Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ U)) atTop := hcc_lsc U hU hUB
  refine ⟨hP_open, hP_sub, hP_comp, hP_per_fin, hSig_sub_K, fun U hU hUB => ⟨hSig_lsc U hU hUB, ?_⟩⟩
  -- Inner exhaustion of open U ⊆ B_1 by open V_n with compact closure V_n ⊆ U!
  let V : ℕ → Set (Euc N) := fun n => { x ∈ U | 1 / ((n : ℝ) + 1) < Metric.infDist x Uᶜ }
  have hV_open : ∀ n, IsOpen (V n) := fun n =>
    hU.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ))
  have hV_mono : Monotone V := fun m n hmn x ⟨hxU, hgt⟩ => ⟨hxU, lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])) hgt⟩
  have hV_cl_sub : ∀ n, closure (V n) ⊆ U := fun n x hx => by
    have hge : 1 / ((n : ℝ) + 1) ≤ Metric.infDist x Uᶜ :=
      closure_minimal (fun z (hz : z ∈ V n) => le_of_lt hz.2) (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)) hx
    by_contra hxnotU
    have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hxnotU
    rw [h0] at hge; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hV_cl_cpct : ∀ n, IsCompact (closure (V n)) := fun n =>
    (isCompact_closedBall (0 : Euc N) 1).of_isClosed_subset isClosed_closure
      ((hV_cl_sub n).trans (hUB.trans Metric.ball_subset_closedBall))
  have hV_union : (⋃ n : ℕ, V n) = U := by
    ext x; simp only [mem_iUnion, V, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hxU
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hxU
      have hinf_ge : δ ≤ Metric.infDist x Uᶜ := by
        have hne : Uᶜ.Nonempty := ⟨(2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h => by
          have h1 := hUB h
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
          have hsn : ‖(EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) : Euc N)‖ = 1 := by simp
          rw [hsn, mul_one] at h1; norm_num at h1⟩
        exact (Metric.le_infDist hne).mpr fun z hz => le_of_not_gt fun hlt => hz (hδ_sub (by rwa [Metric.mem_ball, dist_comm]))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact ⟨n, hxU, lt_of_lt_of_le hn hinf_ge⟩
  have hU_eq : Sigma_inf ∩ U = ⋃ n : ℕ, Sigma_inf ∩ V n := by rw [← Set.inter_iUnion, hV_union]
  have hmono_inter : Monotone (fun n : ℕ => Sigma_inf ∩ V n) := fun _ _ hmn => inter_subset_inter_right Sigma_inf (hV_mono hmn)
  rw [hU_eq, hmono_inter.measure_iUnion]
  refine iSup_le fun n => ?_
  calc hausdorffEuc (N - 1) (Sigma_inf ∩ V n)
      ≤ Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ V n)) atTop :=
        hSig_lsc (V n) (hV_open n) ((subset_closure.trans (hV_cl_sub n)).trans hUB)
    _ ≤ Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ V n)) atTop := Filter.liminf_le_limsup
    _ ≤ Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ closure (V n))) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall fun k => measure_mono (inter_subset_inter_right _ subset_closure))
    _ ≤ ν_inf (closure (V n)) := hν_usc (closure (V n)) (hV_cl_cpct n) ((hV_cl_sub n).trans hUB)
    _ ≤ ν_inf U := measure_mono (hV_cl_sub n)

/-! ### Section E: Vitali Finite Disjoint Cover & Perimeter Lower Bound on Slab Complements -/

/-- Helper: for any set `Σ` of finite `H^{N-1}`-measure, point `x`, and `δ > 0`, there exists
`r ∈ (0, δ)` such that `H^{N-1}(Σ ∩ sphere x ((7/16) * r)) = 0`. -/
private lemma s5_exists_sphere_null_radius {N : ℕ} {Sigma_inf : Set (Euc N)}
    (hSig_fin : hausdorffEuc (N - 1) Sigma_inf < ⊤) (x : Euc N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo (0 : ℝ) δ, hausdorffEuc (N - 1) (Sigma_inf ∩ Metric.sphere x ((7 / 16 : ℝ) * r)) = 0 := by
  by_contra hnone; push Not at hnone
  let μ := (hausdorffEuc (N - 1)).restrict Sigma_inf
  have hμ_fin : μ Set.univ < ⊤ := by simpa [μ] using hSig_fin
  have hpos : ∀ r ∈ Ioo (0 : ℝ) δ, 0 < μ (Metric.sphere x ((7 / 16 : ℝ) * r)) := fun r hr => by
    rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet, Set.inter_comm]
    exact pos_iff_ne_zero.mpr (hnone r hr)
  -- For each n : ℕ, let A_n := { r ∈ Ioo 0 δ | 1 / (n + 1) ≤ (μ (sphere x ((7/16) r))).toReal }
  let A : ℕ → Set ℝ := fun n => { r ∈ Ioo (0 : ℝ) δ | (1 : ℝ) / ((n : ℝ) + 1) ≤ (μ (Metric.sphere x ((7 / 16 : ℝ) * r))).toReal }
  have hcov : Ioo (0 : ℝ) δ ⊆ ⋃ n : ℕ, A n := fun r hr => by
    have htr_pos : 0 < (μ (Metric.sphere x ((7 / 16 : ℝ) * r))).toReal :=
      ENNReal.toReal_pos (hpos r hr).ne' (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_fin).ne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt htr_pos
    exact Set.mem_iUnion.mpr ⟨n, hr, le_of_lt hn⟩
  -- Each A_n is finite (otherwise a finite subset of size > (n+1) * (μ univ).toReal contradicts additivity)!
  have hfin : ∀ n : ℕ, (A n).Finite := fun n => by
    by_contra hinf
    obtain ⟨K, hK⟩ := exists_nat_gt (((n : ℝ) + 1) * (μ Set.univ).toReal)
    obtain ⟨F, hFA, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq K
    have hdisj : (F : Set ℝ).PairwiseDisjoint (fun r => Metric.sphere x ((7 / 16 : ℝ) * r)) := fun r₁ _ r₂ _ hne =>
      Set.disjoint_left.mpr fun z hz₁ hz₂ => by
        rw [Metric.mem_sphere] at hz₁ hz₂
        exact hne (by linarith)
    have hsum_le : (∑ r ∈ F, μ (Metric.sphere x ((7 / 16 : ℝ) * r))) ≤ μ Set.univ := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => Metric.isClosed_sphere.measurableSet)]
      exact measure_mono (subset_univ _)
    have htr_le : (∑ r ∈ F, (μ (Metric.sphere x ((7 / 16 : ℝ) * r))).toReal) ≤ (μ Set.univ).toReal := by
      rw [← ENNReal.toReal_sum fun r _ => (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_fin).ne]
      exact ENNReal.toReal_mono hμ_fin.ne hsum_le
    have hsum_ge : (K : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) ≤ ∑ r ∈ F, (μ (Metric.sphere x ((7 / 16 : ℝ) * r))).toReal := by
      calc (K : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1))
          = ∑ _r ∈ F, ((1 : ℝ) / ((n : ℝ) + 1)) := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
        _ ≤ ∑ r ∈ F, (μ (Metric.sphere x ((7 / 16 : ℝ) * r))).toReal :=
            Finset.sum_le_sum fun r hr => (hFA hr).2
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (K : ℝ) ≤ ((n : ℝ) + 1) * (μ Set.univ).toReal := by
      have h2 := mul_le_mul_of_nonneg_left (le_trans hsum_ge htr_le) (le_of_lt hpos_n)
      have h3 : ((n : ℝ) + 1) * ((K : ℝ) * (1 / ((n : ℝ) + 1))) = (K : ℝ) := by field_simp [ne_of_gt hpos_n]
      linarith
    linarith
  have hcount : (Ioo (0 : ℝ) δ).Countable :=
    (Set.countable_iUnion fun n => (hfin n).countable).mono hcov
  have h0 : volume (Ioo (0 : ℝ) δ) = 0 := hcount.measure_zero volume
  rw [Real.volume_Ioo, sub_zero] at h0
  exact (ENNReal.ofReal_pos.mpr hδ).ne' h0

/-- **Step 3 Greedy Vitali Finite Disjoint Cover**:
Given `Sigma_inf` (`H^{N-1}(Sigma_inf) < ⊤`), null set `Z_bad`, and a local `Good x r` predicate holding
eventually as `r → 0⁺` at every `x ∈ Sigma_inf \ Z_bad` (along with local lower density `≥ (1/2) ω_{N-1}`
and 5r upper doubling `≤ M_dens (6 ρ)^{N-1}`), extracts a finite set `S : Finset (Euc N)` and
radii `rad : Euc N → ℝ` with pairwise disjoint closed balls `closedBall x ((7/16) * rad x)` covering
all of `Sigma_inf` up to `H^{N-1}`-measure `τ`, and `∑_{x ∈ S} (rad x)^{N-1} ≤ 2 (16/7)^{N-1} ω_{N-1}^{-1} H^{N-1}(Sigma_inf)`. -/
private lemma s5_vitali_finite_disjoint_cover {N : ℕ} (_hN : 2 ≤ N)
    {Sigma_inf Z_bad : Set (Euc N)}
    (hSig_fin : hausdorffEuc (N - 1) Sigma_inf < ⊤)
    (hZ_null : hausdorffEuc (N - 1) Z_bad = 0)
    {M_dens : ℝ} (hM_pos : 0 < M_dens)
    (Good : Euc N → ℝ → Prop)
    (hGood : ∀ x ∈ Sigma_inf \ Z_bad, ∀ᶠ r in 𝓝[>] 0,
      Good x r ∧
      (1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * r) ^ (N - 1) ≤
        (hausdorffEuc (N - 1) (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * r))).toReal ∧
      (hausdorffEuc (N - 1) (Sigma_inf ∩ Metric.closedBall x (5 * ((7 / 16 : ℝ) * r)))).toReal ≤
        M_dens * (6 * ((7 / 16 : ℝ) * r)) ^ (N - 1))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (S : Finset (Euc N)) (rad : Euc N → ℝ),
      (∀ x ∈ S, x ∈ Sigma_inf \ Z_bad ∧ 0 < rad x ∧ Good x (rad x)) ∧
      (S : Set (Euc N)).PairwiseDisjoint (fun x => Metric.closedBall x ((7 / 16 : ℝ) * rad x)) ∧
      hausdorffEuc (N - 1) (Sigma_inf \ ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)) ≤ ENNReal.ofReal τ ∧
      ∑ x ∈ S, (rad x) ^ (N - 1) ≤
        (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) * (hausdorffEuc (N - 1) Sigma_inf).toReal := by
  let μ : Measure (Euc N) := hausdorffEuc (N - 1)
  have hω_pos : 0 < unitBallVol (N - 1) := s5_unitBallVol_pos (N - 1)
  let D₀ : ℝ := max 1 (2 * M_dens * (6 : ℝ) ^ (N - 1) / unitBallVol (N - 1))
  have hD₀_ge1 : 1 ≤ D₀ := le_max_left _ _
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one hD₀_ge1
  have hD₀_ge : 2 * M_dens * (6 : ℝ) ^ (N - 1) / unitBallVol (N - 1) ≤ D₀ := le_max_right _ _
  let Inv (S : Finset (Euc N)) (rad : Euc N → ℝ) : Prop :=
    (∀ x ∈ S, x ∈ Sigma_inf \ Z_bad ∧ 0 < rad x ∧ Good x (rad x) ∧
      (1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * rad x) ^ (N - 1) ≤
        (μ (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * rad x))).toReal ∧
      μ (Sigma_inf ∩ Metric.sphere x ((7 / 16 : ℝ) * rad x)) = 0) ∧
    (S : Set (Euc N)).PairwiseDisjoint (fun x => Metric.closedBall x ((7 / 16 : ℝ) * rad x))
  -- One greedy step reducing remaining measure by factor (1 - 1 / (2 * D₀))!
  have hstep : ∀ (S : Finset (Euc N)) (rad : Euc N → ℝ), Inv S rad →
      ∃ (S' : Finset (Euc N)) (rad' : Euc N → ℝ), Inv S' rad' ∧
        (μ (Sigma_inf \ ⋃ x ∈ S', Metric.ball x ((7 / 16 : ℝ) * rad' x))).toReal ≤
          (1 - 1 / (2 * D₀)) * (μ (Sigma_inf \ ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x))).toReal := by
    intro S rad ⟨hS, hS_disj⟩
    let W : Set (Euc N) := ⋃ x ∈ S, Metric.closedBall x ((7 / 16 : ℝ) * rad x)
    let O : Set (Euc N) := ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)
    have hW_closed : IsClosed W := Set.Finite.isClosed_biUnion S.finite_toSet fun x _ => Metric.isClosed_closedBall
    have hO_open : IsOpen O := isOpen_biUnion fun x _ => Metric.isOpen_ball
    let Rem : Set (Euc N) := (Sigma_inf \ Z_bad) \ W
    have hRem_fin : μ Rem < ⊤ := lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans Set.sdiff_subset)) hSig_fin
    have hO_fin : μ (Sigma_inf \ O) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hSig_fin
    -- μ(Sigma_inf \ O) = μ(Rem) because Z_bad and all boundary spheres of S are μ-null!
    have hRem_eq : μ (Sigma_inf \ O) = μ Rem := by
      have hsub1 : Rem ⊆ Sigma_inf \ O := fun z ⟨⟨hzSig, _⟩, hzW⟩ =>
        ⟨hzSig, fun hzO => hzW (by
          simp only [O, W, mem_iUnion] at hzO ⊢
          obtain ⟨x, hx, hzb⟩ := hzO; exact ⟨x, hx, Metric.ball_subset_closedBall hzb⟩)⟩
      have hsub2 : (Sigma_inf \ O) \ Rem ⊆ Z_bad ∪ ⋃ x ∈ S, (Sigma_inf ∩ Metric.sphere x ((7 / 16 : ℝ) * rad x)) := by
        rintro z ⟨⟨hzSig, hzO⟩, hzRem⟩
        by_cases hzZ : z ∈ Z_bad
        · exact Or.inl hzZ
        · right
          have hzW : z ∈ W := by by_contra h; exact hzRem ⟨⟨hzSig, hzZ⟩, h⟩
          simp only [W, mem_iUnion] at hzW
          obtain ⟨x, hxS, hzcb⟩ := hzW
          refine Set.mem_iUnion₂.mpr ⟨x, hxS, hzSig, ?_⟩
          have hznb : z ∉ Metric.ball x ((7 / 16 : ℝ) * rad x) := fun h => hzO (Set.mem_iUnion₂.mpr ⟨x, hxS, h⟩)
          rw [Metric.mem_closedBall] at hzcb; rw [Metric.mem_ball, not_lt] at hznb
          exact le_antisymm hzcb hznb
      have hnull_sp : μ (⋃ x ∈ S, (Sigma_inf ∩ Metric.sphere x ((7 / 16 : ℝ) * rad x))) = 0 :=
        (measure_biUnion_null_iff S.countable_toSet).mpr fun x hx => (hS x hx).2.2.2.2
      have hnull_diff : μ ((Sigma_inf \ O) \ Rem) = 0 :=
        measure_mono_null hsub2 (measure_union_null hZ_null hnull_sp)
      refine le_antisymm ?_ (measure_mono hsub1)
      calc μ (Sigma_inf \ O) ≤ μ (Rem ∪ ((Sigma_inf \ O) \ Rem)) := measure_mono (fun z hz => by by_cases h : z ∈ Rem; exact Or.inl h; exact Or.inr ⟨hz, h⟩)
        _ ≤ μ Rem + μ ((Sigma_inf \ O) \ Rem) := measure_union_le _ _
        _ = μ Rem := by rw [hnull_diff, add_zero]
    by_cases hRem0 : μ Rem = 0
    · refine ⟨S, rad, ⟨hS, hS_disj⟩, ?_⟩
      rw [hRem_eq, hRem0, ENNReal.toReal_zero, mul_zero]
    · have hRem_pos : 0 < (μ Rem).toReal := ENNReal.toReal_pos hRem0 hRem_fin.ne
      -- At each y ∈ Rem, choose good r_y ∈ (0, 1) with closedBall y ((7/16) r_y) ⊆ Wᶜ and sphere null!
      have hpick : ∀ y ∈ Rem, ∃ r > 0, r ≤ 1 ∧
          Disjoint (Metric.closedBall y ((7 / 16 : ℝ) * r)) W ∧
          Good y r ∧
          (1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * r) ^ (N - 1) ≤
            (μ (Sigma_inf ∩ Metric.ball y ((7 / 16 : ℝ) * r))).toReal ∧
          (μ (Sigma_inf ∩ Metric.closedBall y (5 * ((7 / 16 : ℝ) * r)))).toReal ≤
            M_dens * (6 * ((7 / 16 : ℝ) * r)) ^ (N - 1) ∧
          μ (Sigma_inf ∩ Metric.sphere y ((7 / 16 : ℝ) * r)) = 0 := by
        intro y ⟨hySigZ, hyW⟩
        obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp hW_closed.isOpen_compl y hyW
        have hg := hGood y hySigZ
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg
        obtain ⟨δ₂, hδ₂, hδ₂_good⟩ := hg
        set δ := min 1 (min δ₁ δ₂)
        have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ hδ₂)
        obtain ⟨r, ⟨hr0, hrδ⟩, hsp0⟩ := s5_exists_sphere_null_radius hSig_fin y hδ_pos
        have hr_d1 : r < δ₁ := lt_of_lt_of_le hrδ ((min_le_right _ _).trans (min_le_left _ _))
        have hr_d2 : r < δ₂ := lt_of_lt_of_le hrδ ((min_le_right _ _).trans (min_le_right _ _))
        have hgood_r := hδ₂_good (by simpa [Real.dist_eq, abs_of_pos hr0] using hr_d2) hr0
        refine ⟨r, hr0, le_of_lt (lt_of_lt_of_le hrδ (min_le_left _ _)), ?_, hgood_r.1, hgood_r.2.1, hgood_r.2.2, hsp0⟩
        exact Set.disjoint_left.mpr fun z hzcb hzW =>
          hδ₁_sub (Metric.closedBall_subset_ball (by linarith : (7 / 16 : ℝ) * r < δ₁) hzcb) hzW
      let rfun : Euc N → ℝ := fun y => if h : y ∈ Rem then (7 / 16 : ℝ) * Classical.choose (hpick y h) else 0
      obtain ⟨t, ht_Rem, ht_disj, ht_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        Rem id rfun (7 / 16 : ℝ) (fun y hy => by
          dsimp only [rfun]; simp only [hy, ↓reduceDIte]
          linarith [(Classical.choose_spec (hpick y hy)).2.1]) 5 (by norm_num)
      have ht_count : t.Countable := ht_disj.countable_of_nonempty_interior fun y hy =>
        ⟨y, by
          dsimp only [id, rfun]; simp only [ht_Rem hy, ↓reduceDIte]
          have hr0 : 0 < (7 / 16 : ℝ) * Classical.choose (hpick y (ht_Rem hy)) :=
            mul_pos (by norm_num) (Classical.choose_spec (hpick y (ht_Rem hy))).1
          rw [interior_closedBall y (ne_of_gt hr0)]; exact Metric.mem_ball_self hr0⟩
      let _ : Countable t := ht_count.to_subtype
      -- Lower bound ∑' y : t, μ(Sigma_inf ∩ B(y, rfun y)) ≥ μ(Rem) / D₀!
      have hdoub : ∀ y : t, μ (Sigma_inf ∩ Metric.closedBall y.1 (5 * rfun y.1)) ≤
          ENNReal.ofReal D₀ * μ (Sigma_inf ∩ Metric.ball y.1 (rfun y.1)) := fun y => by
        have hy := ht_Rem y.2
        have hsp := Classical.choose_spec (hpick y.1 hy)
        set r_y := Classical.choose (hpick y.1 hy)
        have hrf : rfun y.1 = (7 / 16 : ℝ) * r_y := by dsimp only [rfun]; simp [hy, r_y]
        rw [hrf]
        have hfin1 : μ (Sigma_inf ∩ Metric.closedBall y.1 (5 * ((7 / 16 : ℝ) * r_y))) < ⊤ :=
          lt_of_le_of_lt (measure_mono inter_subset_left) hSig_fin
        have hfin2 : μ (Sigma_inf ∩ Metric.ball y.1 ((7 / 16 : ℝ) * r_y)) < ⊤ :=
          lt_of_le_of_lt (measure_mono inter_subset_left) hSig_fin
        rw [← ENNReal.ofReal_toReal hfin1.ne, ← ENNReal.ofReal_toReal hfin2.ne, ← ENNReal.ofReal_mul (le_of_lt hD₀_pos)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr_pow : 0 ≤ ((7 / 16 : ℝ) * r_y) ^ (N - 1) := by have := hsp.1; positivity
        have h1 : M_dens * (6 * ((7 / 16 : ℝ) * r_y)) ^ (N - 1) =
            (2 * M_dens * (6 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) *
              ((1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * r_y) ^ (N - 1)) := by
          rw [mul_pow, mul_pow]; field_simp [ne_of_gt hω_pos]
        have h2 : (2 * M_dens * (6 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) *
              ((1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * r_y) ^ (N - 1)) ≤
            D₀ * ((1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * r_y) ^ (N - 1)) :=
          mul_le_mul_of_nonneg_right hD₀_ge (by positivity)
        have h3 := mul_le_mul_of_nonneg_left hsp.2.2.2.2.1 (le_of_lt hD₀_pos)
        linarith [hsp.2.2.2.2.2.1]
      have htsum_ge : μ Rem ≤ ENNReal.ofReal D₀ * ∑' y : t, μ (Sigma_inf ∩ Metric.ball y.1 (rfun y.1)) := by
        have hcov' : Rem ⊆ ⋃ y : t, (Sigma_inf ∩ Metric.closedBall y.1 (5 * rfun y.1)) := fun z hz => by
          obtain ⟨y, hy, hzy⟩ := ht_cov z hz
          exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hz.1.1, hzy (Metric.mem_closedBall_self (by
            dsimp only [rfun]; simp only [hz, ↓reduceDIte]; have := (Classical.choose_spec (hpick z hz)).1; positivity))⟩
        calc μ Rem ≤ ∑' y : t, μ (Sigma_inf ∩ Metric.closedBall y.1 (5 * rfun y.1)) :=
              le_trans (measure_mono hcov') (measure_iUnion_le _)
          _ ≤ ∑' y : t, ENNReal.ofReal D₀ * μ (Sigma_inf ∩ Metric.ball y.1 (rfun y.1)) := tsum_le_tsum hdoub
          _ = ENNReal.ofReal D₀ * ∑' y : t, μ (Sigma_inf ∩ Metric.ball y.1 (rfun y.1)) := ENNReal.tsum_mul_left
      -- Extract finite subset F ⊆ t achieving ≥ (1 / (2 * D₀)) * μ(Rem)!
      have hlt_tsum : ENNReal.ofReal ((μ Rem).toReal / (2 * D₀)) < ∑' y : t, μ (Sigma_inf ∩ Metric.ball y.1 (rfun y.1)) := by
        have hpos_half : ENNReal.ofReal ((μ Rem).toReal / (2 * D₀)) < ENNReal.ofReal ((μ Rem).toReal / D₀) :=
          ENNReal.ofReal_lt_ofReal_iff (div_pos hRem_pos hD₀_pos) |>.mpr (by
            rw [div_lt_div_iff₀ (by positivity) hD₀_pos]; nlinarith)
        refine lt_of_lt_of_le hpos_half ?_
        have hmul := mul_le_mul_of_nonneg_left htsum_ge (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal D₀⁻¹)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hD₀_pos)), inv_mul_cancel₀ (ne_of_gt hD₀_pos),
          ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_toReal hRem_fin.ne,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hD₀_pos)), inv_mul_eq_div] at hmul
        exact hmul
      rw [tsum_eq_iSup_sum, lt_iSup_iff] at hlt_tsum
      obtain ⟨F_sub, hF_gt⟩ := hlt_tsum
      let F : Finset (Euc N) := F_sub.image Subtype.val
      have hF_disj_S : Disjoint F S := Finset.disjoint_left.mpr fun y hyF hyS => by
        obtain ⟨⟨y', hy't⟩, _, rfl⟩ := Finset.mem_image.mp hyF
        exact (ht_Rem hy't).2 (Set.mem_iUnion₂.mpr ⟨y', hyS, Metric.mem_closedBall_self (by have := (hS y' hyS).2.1; positivity)⟩)
      let S' : Finset (Euc N) := S ∪ F
      let rad' : Euc N → ℝ := fun y => if y ∈ S then rad y else if h : y ∈ Rem then Classical.choose (hpick y h) else 1
      have hrad'_S : ∀ y ∈ S, rad' y = rad y := fun y hy => by dsimp only [rad']; simp [hy]
      have hrad'_F : ∀ y ∈ F, ∃ h : y ∈ Rem, rad' y = Classical.choose (hpick y h) := fun y hy => by
        obtain ⟨⟨y', hy't⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hnotS : y' ∉ S := Finset.disjoint_left.mp hF_disj_S hy
        exact ⟨ht_Rem hy't, by dsimp only [rad']; simp [hnotS, ht_Rem hy't]⟩
      have hInv' : Inv S' rad' := by
        refine ⟨fun y hyS' => ?_, ?_⟩
        · rcases Finset.mem_union.mp hyS' with hyS | hyF
          · rw [hrad'_S y hyS]; exact hS y hyS
          · obtain ⟨hyRem, hr_eq⟩ := hrad'_F y hyF
            rw [hr_eq]; have hsp := Classical.choose_spec (hpick y hyRem)
            exact ⟨hyRem.1, hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2⟩
        · intro y₁ hy₁ y₂ hy₂ hne
          change Disjoint (Metric.closedBall y₁ ((7 / 16 : ℝ) * rad' y₁)) (Metric.closedBall y₂ ((7 / 16 : ℝ) * rad' y₂))
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy₁) with h1S | h1F <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy₂) with h2S | h2F
          · rw [hrad'_S y₁ h1S, hrad'_S y₂ h2S]; exact hS_disj h1S h2S hne
          · obtain ⟨h2R, hr2⟩ := hrad'_F y₂ h2F; rw [hrad'_S y₁ h1S, hr2]
            exact ((Classical.choose_spec (hpick y₂ h2R)).2.2.1.mono_right (Set.subset_biUnion_of_mem (u := fun x => Metric.closedBall x ((7 / 16 : ℝ) * rad x)) h1S)).symm
          · obtain ⟨h1R, hr1⟩ := hrad'_F y₁ h1F; rw [hr1, hrad'_S y₂ h2S]
            exact (Classical.choose_spec (hpick y₁ h1R)).2.2.1.mono_right (Set.subset_biUnion_of_mem (u := fun x => Metric.closedBall x ((7 / 16 : ℝ) * rad x)) h2S)
          · obtain ⟨h1R, hr1⟩ := hrad'_F y₁ h1F; obtain ⟨h2R, hr2⟩ := hrad'_F y₂ h2F
            have hy1t : y₁ ∈ t := by obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp h1F; exact hz
            have hy2t : y₂ ∈ t := by obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp h2F; exact hz
            have hd := ht_disj hy1t hy2t hne
            change Disjoint (Metric.closedBall y₁ (rfun y₁)) (Metric.closedBall y₂ (rfun y₂)) at hd
            dsimp only [rfun] at hd; simp only [h1R, h2R, ↓reduceDIte] at hd
            rwa [hr1, hr2]
      refine ⟨S', rad', hInv', ?_⟩
      -- Show μ(Sigma_inf \ O') ≤ (1 - 1 / (2 * D₀)) * μ(Sigma_inf \ O)!
      let O_F : Set (Euc N) := ⋃ y ∈ F, Metric.ball y ((7 / 16 : ℝ) * rad' y)
      have hO'_eq : (⋃ y ∈ S', Metric.ball y ((7 / 16 : ℝ) * rad' y)) = O ∪ O_F := by
        ext z; simp only [S', O, O_F, mem_union, mem_iUnion, Finset.mem_union]
        constructor
        · rintro ⟨y, hyS | hyF, hz⟩
          · left; exact ⟨y, hyS, by rwa [hrad'_S y hyS] at hz⟩
          · right; exact ⟨y, hyF, hz⟩
        · rintro (⟨y, hyS, hz⟩ | ⟨y, hyF, hz⟩)
          · exact ⟨y, Or.inl hyS, by rwa [hrad'_S y hyS]⟩
          · exact ⟨y, Or.inr hyF, hz⟩
      have hOF_disj_O : Disjoint O_F O := Set.disjoint_left.mpr fun z hzF hzO => by
        simp only [O_F, O, mem_iUnion] at hzF hzO
        obtain ⟨y, hyF, hzy⟩ := hzF; obtain ⟨x, hxS, hzx⟩ := hzO
        obtain ⟨hyR, hr_eq⟩ := hrad'_F y hyF; rw [hr_eq] at hzy
        exact Set.disjoint_left.mp (Classical.choose_spec (hpick y hyR)).2.2.1
          (Metric.ball_subset_closedBall hzy) (Set.mem_iUnion₂.mpr ⟨x, hxS, Metric.ball_subset_closedBall hzx⟩)
      have hsplit : Sigma_inf \ O = (Sigma_inf \ (O ∪ O_F)) ∪ (Sigma_inf ∩ O_F) := by
        ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
        constructor
        · rintro ⟨hzSig, hzO⟩; by_cases hF : z ∈ O_F; exact Or.inr ⟨hzSig, hF⟩; exact Or.inl ⟨hzSig, fun h => h.elim hzO hF⟩
        · rintro (⟨hzSig, hnot⟩ | ⟨hzSig, hzF⟩)
          · exact ⟨hzSig, fun h => hnot (Or.inl h)⟩
          · exact ⟨hzSig, fun h => Set.disjoint_left.mp hOF_disj_O hzF h⟩
      have hOF_open : IsOpen O_F := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hmeas_split : μ (Sigma_inf \ O) = μ (Sigma_inf \ (O ∪ O_F)) + μ (Sigma_inf ∩ O_F) := by
        have h1 := measure_inter_add_sdiff (Sigma_inf \ O) hOF_open.measurableSet (μ := μ)
        have h2 : (Sigma_inf \ O) ∩ O_F = Sigma_inf ∩ O_F := by
          ext z; simp only [mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, fun h => Set.disjoint_left.mp hOF_disj_O c h⟩, c⟩⟩
        have h3 : (Sigma_inf \ O) \ O_F = Sigma_inf \ (O ∪ O_F) := by ext z; simp; tauto
        rw [h2, h3, add_comm] at h1; exact h1.symm
      have hOF_ge : ENNReal.ofReal ((μ Rem).toReal / (2 * D₀)) ≤ μ (Sigma_inf ∩ O_F) := by
        have hF_disj_balls : (F : Set (Euc N)).PairwiseDisjoint (fun y => Sigma_inf ∩ Metric.ball y ((7 / 16 : ℝ) * rad' y)) :=
          fun y₁ hy₁ y₂ hy₂ hne =>
            (hInv'.2 (Finset.mem_union_right S hy₁) (Finset.mem_union_right S hy₂) hne).mono
              (inter_subset_right.trans Metric.ball_subset_closedBall)
              (inter_subset_right.trans Metric.ball_subset_closedBall)
        have heq_u : Sigma_inf ∩ O_F = ⋃ y ∈ F, (Sigma_inf ∩ Metric.ball y ((7 / 16 : ℝ) * rad' y)) := by
          ext z; simp [O_F]
        have hsum_F : ∑ y ∈ F, μ (Sigma_inf ∩ Metric.ball y ((7 / 16 : ℝ) * rad' y)) ≤ μ (Sigma_inf ∩ O_F) := by
          -- Use `measure_biUnion_finset` on `(μ.restrict Sigma_inf)` (balls are measurable!)
          have h1 : μ (Sigma_inf ∩ O_F) = (μ.restrict Sigma_inf) O_F := by
            rw [Measure.restrict_apply hOF_open.measurableSet, Set.inter_comm]
          rw [h1, MeasureTheory.measure_biUnion_finset
            (fun y₁ hy₁ y₂ hy₂ hne => (hInv'.2 (Finset.mem_union_right S hy₁) (Finset.mem_union_right S hy₂) hne).mono
              Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
            (fun _ _ => measurableSet_ball)]
          refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
          rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm]
        have hsum_eq : ∑ y ∈ F_sub, μ (Sigma_inf ∩ Metric.ball y.1 (rfun y.1)) =
            ∑ y ∈ F, μ (Sigma_inf ∩ Metric.ball y ((7 / 16 : ℝ) * rad' y)) := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun y hy => ?_
          obtain ⟨hyR, hr_eq⟩ := hrad'_F y.1 (Finset.mem_image_of_mem Subtype.val hy)
          have hrf : rfun y.1 = (7 / 16 : ℝ) * Classical.choose (hpick y.1 hyR) := by dsimp only [rfun]; simp [hyR]
          rw [hr_eq, hrf]
        exact le_trans (le_of_lt hF_gt) (hsum_eq ▸ hsum_F)
      have hO'_fin : μ (Sigma_inf \ (O ∪ O_F)) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hSig_fin
      have hOF_fin : μ (Sigma_inf ∩ O_F) < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) hSig_fin
      rw [hO'_eq]
      have htr_eq := congrArg ENNReal.toReal hmeas_split
      rw [ENNReal.toReal_add hO'_fin.ne hOF_fin.ne] at htr_eq
      have htr_ge := ENNReal.toReal_mono hOF_fin.ne hOF_ge
      rw [ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (by positivity)), ← hRem_eq] at htr_ge
      have hcalc : (1 - 1 / (2 * D₀)) * (μ (Sigma_inf \ O)).toReal =
          (μ (Sigma_inf \ O)).toReal - (μ (Sigma_inf \ O)).toReal / (2 * D₀) := by ring
      linarith
  -- Iterate hstep inductively!
  have hiter : ∀ n : ℕ, ∃ (S : Finset (Euc N)) (rad : Euc N → ℝ), Inv S rad ∧
      (μ (Sigma_inf \ ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x))).toReal ≤
        (1 - 1 / (2 * D₀)) ^ n * (μ Sigma_inf).toReal := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, fun _ => 1, ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp⟩, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨S, rad, hInv, hle⟩ := ih
      obtain ⟨S', rad', hInv', hle'⟩ := hstep S rad hInv
      refine ⟨S', rad', hInv', le_trans hle' ?_⟩
      rw [pow_succ', mul_assoc]
      have hfac_nn : 0 ≤ 1 - 1 / (2 * D₀) := by
        have : 1 / (2 * D₀) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      exact mul_le_mul_of_nonneg_left hle hfac_nn
  -- Pick K large enough that (1 - 1/(2*D₀))^K * (μ Sigma_inf).toReal ≤ τ!
  have hbase_lt1 : 1 - 1 / (2 * D₀) < 1 := by linarith [show (0 : ℝ) < 1 / (2 * D₀) by positivity]
  have hbase_nn : 0 ≤ 1 - 1 / (2 * D₀) := by
    have : 1 / (2 * D₀) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have htend0 : Tendsto (fun n : ℕ => (1 - 1 / (2 * D₀)) ^ n * (μ Sigma_inf).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt1).mul_const (μ Sigma_inf).toReal
  obtain ⟨K, hK⟩ := (htend0.eventually (Iio_mem_nhds hτ)).exists
  obtain ⟨S, rad, ⟨hS, hS_disj⟩, hrem_le⟩ := hiter K
  refine ⟨S, rad, fun x hx => ⟨(hS x hx).1, (hS x hx).2.1, (hS x hx).2.2.1⟩, hS_disj, ?_, ?_⟩
  · have hfin : μ (Sigma_inf \ ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) hSig_fin
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal (le_trans hrem_le (le_of_lt hK))
  · -- Sum bound: ∑_{x ∈ S} (rad x)^{N-1} ≤ 2 (16/7)^{N-1} ω_{N-1}^{-1} (μ Sigma_inf).toReal
    have hdisj_balls : (S : Set (Euc N)).PairwiseDisjoint (fun x => Metric.ball x ((7 / 16 : ℝ) * rad x)) :=
      fun x hx y hy hne => (hS_disj hx hy hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hsum_meas : (∑ x ∈ S, (μ (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * rad x))).toReal) ≤ (μ Sigma_inf).toReal := by
      have hle_enn : (∑ x ∈ S, μ (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * rad x))) ≤ μ Sigma_inf := by
        have h1 : (∑ x ∈ S, μ (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * rad x))) =
            (μ.restrict Sigma_inf) (⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)) := by
          rw [MeasureTheory.measure_biUnion_finset hdisj_balls (fun _ _ => measurableSet_ball)]
          exact Finset.sum_congr rfl fun x _ => by rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm]
        rw [h1]
        exact (measure_mono (Set.subset_univ _)).trans (by rw [Measure.restrict_apply_univ])
      rw [← ENNReal.toReal_sum fun x _ => (lt_of_le_of_lt (measure_mono inter_subset_left) hSig_fin).ne]
      exact ENNReal.toReal_mono hSig_fin.ne hle_enn
    have hterm : ∀ x ∈ S, (rad x) ^ (N - 1) ≤
        (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) * (μ (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * rad x))).toReal := fun x hx => by
      have hlow := (hS x hx).2.2.2.1
      have hcoeff_pos : 0 < 2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlow (le_of_lt hcoeff_pos)
      have hsimp : (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) *
          ((1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * rad x) ^ (N - 1)) = (rad x) ^ (N - 1) := by
        rw [mul_pow]
        have h167 : (16 / 7 : ℝ) ^ (N - 1) * (7 / 16 : ℝ) ^ (N - 1) = 1 := by
          rw [← mul_pow]; norm_num
        field_simp [ne_of_gt hω_pos]
        rw [h167, one_mul]
      linarith
    calc ∑ x ∈ S, (rad x) ^ (N - 1)
        ≤ ∑ x ∈ S, (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) *
            (μ (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * rad x))).toReal := Finset.sum_le_sum hterm
      _ = (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) *
            ∑ x ∈ S, (μ (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * rad x))).toReal := by rw [← Finset.mul_sum]
      _ ≤ (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) * (μ Sigma_inf).toReal :=
          mul_le_mul_of_nonneg_left hsum_meas (by positivity)

/-- **Step 4 Perimeter Lower Bound on Slab Complement**:
If a measurable finite-perimeter set `P ⊆ B_1` satisfies `{z > 2ε} ∩ B_1 ⊆ P` and `{z < -2ε} ∩ B_1 ∩ P = ∅`
(`ε ∈ (0, 1/40)`), then for every `y₀ ∈ closedBall 0 (1/2)` and `ρ₁ ∈ (0, 1/4]`, on the open complement
`U_comp := B_1 \ closedBall (y₀, 0) ρ₁`:
`ENNReal.ofReal (ω_{N-1} * ((1 - 5 ε)^{N-1} - ρ₁^{N-1})) ≤ H^{N-1}(∂^* P ∩ U_comp)`. -/
private lemma s5_perimeter_lower_slab_complement {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {P : Set (Euc N)} (hP_meas : MeasurableSet P) (hP_per : perimeter P (Metric.ball (0 : Euc N) 1) < ⊤)
    {ε ρ₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 40) (hρ0 : 0 < ρ₁) (_hρ1 : ρ₁ ≤ 1 / 4)
    (hP_pos : ∀ x ∈ Metric.ball (0 : Euc N) 1, 2 * ε < lastCoord hN x → x ∈ P)
    (hP_neg : ∀ x ∈ Metric.ball (0 : Euc N) 1, lastCoord hN x < -(2 * ε) → x ∉ P)
    (y₀ : Euc (N - 1)) (hy₀ : ‖y₀‖ ≤ 1 / 2) :
    let U_comp := Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁
    ENNReal.ofReal (unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - ρ₁ ^ (N - 1))) ≤
      hausdorffEuc (N - 1) (reducedBoundary P ∩ U_comp) := by
  intro U_comp
  have hUc_open : IsOpen U_comp := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hP_per_Uc : perimeter P U_comp < ⊤ := by
    refine lt_of_le_of_lt ?_ hP_per
    unfold perimeter
    refine iSup_le fun φ => iSup_le fun hφ => ?_
    have hφB : IsUnitDivTest (Metric.ball (0 : Euc N) 1) φ :=
      ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans Set.sdiff_subset, hφ.2.2.2⟩
    refine le_iSup₂_of_le φ hφB ?_
    have heq : (∫ x in P ∩ U_comp, divVec φ x) = ∫ x in P ∩ Metric.ball (0 : Euc N) 1, divVec φ x := by
      have hsub : P ∩ U_comp ⊆ P ∩ Metric.ball (0 : Euc N) 1 := inter_subset_inter_right P Set.sdiff_subset
      rw [← integral_indicator (hP_meas.inter hUc_open.measurableSet),
        ← integral_indicator (hP_meas.inter measurableSet_ball)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ P ∩ U_comp
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
      · simp only [Set.indicator_of_notMem hx]
        by_cases hxB : x ∈ P ∩ Metric.ball (0 : Euc N) 1
        · rw [Set.indicator_of_mem hxB]
          have hnotts : x ∉ tsupport φ := fun h => hx ⟨hxB.1, hφ.2.2.1 h⟩
          have h0 : fderiv ℝ φ x = 0 := by
            have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotts
            rw [hev.fderiv_eq]; simp
          unfold divVec; simp [h0]
        · simp [Set.indicator_of_notMem hxB]
    rw [heq]
  rw [← ext.afp00_degiorgi_perim P U_comp hUc_open hP_meas hP_per_Uc]
  -- For every δ ∈ (0, 1/16), construct smooth divergence test field φ_δ supported in U_comp!
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < 1 / 16 →
      ENNReal.ofReal (unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - (ρ₁ + δ) ^ (N - 1))) ≤
        perimeter P U_comp := by
    intro δ hδ0 hδ1
    let χ_bump : ContDiffBump (0 : ℝ) := ⟨2 * ε, 3 * ε, by linarith, by linarith⟩
    let b_out : ContDiffBump (0 : Euc (N - 1)) := ⟨1 - 5 * ε, 1 - 4 * ε, by linarith, by linarith⟩
    let b_in : ContDiffBump y₀ := ⟨ρ₁ + δ / 2, ρ₁ + δ, by linarith, by linarith⟩
    let ψ : Euc (N - 1) → ℝ := fun y' => b_out y' * (1 - b_in y')
    let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    let φ : Euc N → Euc N := fun x => -(ψ (projHoriz hN x) * χ_bump (lastCoord hN x)) • e_last
    have hproj_cd : ContDiff ℝ ∞ (projHoriz hN) := by
      have hL : projHoriz hN = (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin (N - 1) => EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)) := rfl
      rw [hL]; exact ContinuousLinearMap.contDiff _
    have hlast_cd : ContDiff ℝ ∞ (lastCoord hN) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).contDiff
    have hψ_cd : ContDiff ℝ ∞ ψ := b_out.contDiff.mul (contDiff_const.sub b_in.contDiff)
    have hχ_cd : ContDiff ℝ ∞ χ_bump := χ_bump.contDiff
    have hφ_cd : ContDiff ℝ 1 φ :=
      (((hψ_cd.comp hproj_cd).mul (hχ_cd.comp hlast_cd)).neg.smul contDiff_const).of_le (by simp)
    have hsupp_sub : Function.support φ ⊆
        Metric.closedBall (0 : Euc N) (1 - 2 * ε) \ Metric.ball (mkPairEuc hN y₀ 0) (ρ₁ + δ / 2) := by
      intro x hx
      have hne : ψ (projHoriz hN x) * χ_bump (lastCoord hN x) ≠ 0 := by
        intro h0; apply hx; dsimp only [φ]; rw [h0, neg_zero, zero_smul]
      have hψ_ne : ψ (projHoriz hN x) ≠ 0 := left_ne_zero_of_mul hne
      have hχ_ne : χ_bump (lastCoord hN x) ≠ 0 := right_ne_zero_of_mul hne
      have hbo_ne : b_out (projHoriz hN x) ≠ 0 := left_ne_zero_of_mul hψ_ne
      have hbi_ne : 1 - b_in (projHoriz hN x) ≠ 0 := right_ne_zero_of_mul hψ_ne
      have hy'_lt : ‖projHoriz hN x‖ < 1 - 4 * ε := by
        have hm : projHoriz hN x ∈ Metric.ball (0 : Euc (N - 1)) (1 - 4 * ε) := by
          rw [← b_out.support_eq]; exact Function.mem_support.mpr hbo_ne
        simpa [Metric.mem_ball, dist_zero_right] using hm
      have hz_lt : |lastCoord hN x| < 3 * ε := by
        have hm : lastCoord hN x ∈ Metric.ball (0 : ℝ) (3 * ε) := by
          rw [← χ_bump.support_eq]; exact Function.mem_support.mpr hχ_ne
        simpa [Metric.mem_ball, Real.dist_eq] using hm
      have hy'_ge : ρ₁ + δ / 2 < ‖projHoriz hN x - y₀‖ := by
        by_contra hle; push Not at hle
        have h1 : b_in (projHoriz hN x) = 1 := b_in.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
        exact hbi_ne (by linarith)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖x‖ ^ 2 ≤ (1 - 2 * ε) ^ 2 := by
          rw [s5_norm_sq_split hN]
          have h1 : ‖projHoriz hN x‖ ^ 2 ≤ (1 - 4 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy'_lt) 2
          have h2 : (lastCoord hN x) ^ 2 ≤ (3 * ε) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hz_lt) 2
          nlinarith
        nlinarith [norm_nonneg x]
      · rw [Metric.mem_ball, dist_eq_norm, not_lt]
        have hsq : ‖projHoriz hN x - y₀‖ ^ 2 ≤ ‖x - mkPairEuc hN y₀ 0‖ ^ 2 := by
          rw [s5_norm_sq_split hN]
          have hp : projHoriz hN (x - mkPairEuc hN y₀ 0) = projHoriz hN x - y₀ := by
            ext k; change x ⟨k.val, by omega⟩ - (mkPairEuc hN y₀ 0) ⟨k.val, by omega⟩ = _; simp [mkPairEuc, k.isLt, projHoriz]
          rw [hp]; linarith [sq_nonneg (lastCoord hN (x - mkPairEuc hN y₀ 0))]
        nlinarith [norm_nonneg (x - mkPairEuc hN y₀ 0), norm_nonneg (projHoriz hN x - y₀)]
    have hK_cl : IsClosed (Metric.closedBall (0 : Euc N) (1 - 2 * ε) \ Metric.ball (mkPairEuc hN y₀ 0) (ρ₁ + δ / 2)) :=
      Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
    have htsupp_sub : tsupport φ ⊆ Metric.closedBall (0 : Euc N) (1 - 2 * ε) \ Metric.ball (mkPairEuc hN y₀ 0) (ρ₁ + δ / 2) :=
      closure_minimal hsupp_sub hK_cl
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc N) (1 - 2 * ε))
        (hsupp_sub.trans Set.sdiff_subset)
    have htsupp_Uc : tsupport φ ⊆ U_comp := htsupp_sub.trans fun x ⟨h1, h2⟩ =>
      ⟨Metric.closedBall_subset_ball (by linarith) h1, fun hcb => h2 (Metric.closedBall_subset_ball (by linarith) hcb)⟩
    have hφ_unit : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
      dsimp only [φ]
      rw [norm_smul, s5_eN_norm hN, mul_one, Real.norm_eq_abs, abs_neg, abs_mul]
      have h1 : 0 ≤ b_out (projHoriz hN x) ∧ b_out (projHoriz hN x) ≤ 1 := ⟨b_out.nonneg, b_out.le_one⟩
      have hbi_nn : 0 ≤ b_in (projHoriz hN x) := b_in.nonneg
      have hbi_le : b_in (projHoriz hN x) ≤ 1 := b_in.le_one
      have h2 : 0 ≤ 1 - b_in (projHoriz hN x) ∧ 1 - b_in (projHoriz hN x) ≤ 1 := ⟨by linarith, by linarith⟩
      have h3 : 0 ≤ χ_bump (lastCoord hN x) ∧ χ_bump (lastCoord hN x) ≤ 1 := ⟨χ_bump.nonneg, χ_bump.le_one⟩
      have hψ_b : 0 ≤ ψ (projHoriz hN x) ∧ ψ (projHoriz hN x) ≤ 1 := ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
      rw [abs_of_nonneg hψ_b.1, abs_of_nonneg h3.1]; nlinarith
    have htest : IsUnitDivTest U_comp φ := ⟨hφ_cd, hφ_cs, htsupp_Uc, hφ_unit⟩
    -- Compute divVec φ x = -(ψ (projHoriz hN x)) * deriv χ_bump (lastCoord hN x)!
    have hdiv_eq : ∀ x : Euc N, divVec φ x = -(ψ (projHoriz hN x)) * deriv χ_bump (lastCoord hN x) := by
      intro x
      unfold divVec
      let last : Fin N := ⟨N - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hother : ∀ i ∈ Finset.univ.erase last, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i = 0 := by
        intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hproj0 : (fun w => (φ w) i) = 0 := by
          ext w; simp only [φ, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, e_last, EuclideanSpace.single]
          have h0 : (Pi.single last (1 : ℝ) : Fin N → ℝ) i = 0 := Pi.single_eq_of_ne hne 1
          change -(ψ (projHoriz hN w) * χ_bump (lastCoord hN w)) * (Pi.single last (1 : ℝ) : Fin N → ℝ) i = 0
          rw [h0, mul_zero]
        have h1 : (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i =
            fderiv ℝ (fun w => (φ w) i) x (EuclideanSpace.single i (1 : ℝ)) := by
          have hd := (hφ_cd.differentiable (by simp) x).hasFDerivAt
          have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd).fderiv
          exact (congrArg (fun L : Euc N →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) hc).symm
        rw [h1, hproj0]; simp
      rw [Finset.sum_eq_zero hother, add_zero]
      have hcomp_last : (fun w => (φ w) last) = fun w => -(ψ (projHoriz hN w) * χ_bump (lastCoord hN w)) := by
        ext w; simp [φ, e_last, last, EuclideanSpace.single]
      have h1 : (fderiv ℝ φ x (EuclideanSpace.single last (1 : ℝ))) last =
          fderiv ℝ (fun w => (φ w) last) x (EuclideanSpace.single last (1 : ℝ)) := by
        have hd := (hφ_cd.differentiable (by simp) x).hasFDerivAt
        have hc := ((EuclideanSpace.proj (𝕜 := ℝ) last).hasFDerivAt.comp x hd).fderiv
        exact (congrArg (fun L : Euc N →L[ℝ] ℝ => L (EuclideanSpace.single last (1 : ℝ))) hc).symm
      rw [h1, hcomp_last]
      let L_proj : Euc N →L[ℝ] Euc (N - 1) :=
        (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin (N - 1) => EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N))
      have hL_eq : projHoriz hN = L_proj := rfl
      have hd1 : HasFDerivAt (fun w => ψ (projHoriz hN w))
          ((fderiv ℝ ψ (projHoriz hN x)).comp L_proj) x :=
        ((hψ_cd.differentiable (by simp) _).hasFDerivAt).comp x L_proj.hasFDerivAt
      have hd2 : HasFDerivAt (fun w => χ_bump (lastCoord hN w))
          (deriv χ_bump (lastCoord hN x) • EuclideanSpace.proj (𝕜 := ℝ) last) x :=
        ((hχ_cd.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) last).hasFDerivAt
      have hfun_eq : (fun w => -(ψ (projHoriz hN w) * χ_bump (lastCoord hN w))) =
          -((fun w => ψ (projHoriz hN w)) * (fun w => χ_bump (lastCoord hN w))) := rfl
      rw [hfun_eq, (hd1.mul hd2).neg.fderiv]
      have hpe : L_proj (EuclideanSpace.single last (1 : ℝ)) = 0 := by
        ext k
        change (EuclideanSpace.single last (1 : ℝ) : Euc N) ⟨k.val, by omega⟩ = 0
        have hne : (⟨k.val, by omega⟩ : Fin N) ≠ last := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
        simp [EuclideanSpace.single, hne]
      have hle_eval : (EuclideanSpace.proj (𝕜 := ℝ) last) (EuclideanSpace.single last (1 : ℝ)) = 1 := by
        simp [EuclideanSpace.single]
      simp [hpe, hle_eval]
    -- Compute ∫_{P ∩ U_comp} divVec φ = ∫ y', ψ y' via Fubini + 1D FTC!
    have hint_eq : (∫ x in P ∩ U_comp, divVec φ x) = ∫ y' : Euc (N - 1), ψ y' := by
      -- On P ∩ U_comp, divVec φ vanishes unless 2*ε < lastCoord x < 3*ε and y' ∈ support ψ, where x ∈ P ∩ U_comp ALWAYS holds!
      let Strip := { x : Euc N | 2 * ε < lastCoord hN x ∧ lastCoord hN x < 3 * ε }
      have heq_ind : ∀ x : Euc N,
          (P ∩ U_comp).indicator (divVec φ) x =
            Strip.indicator (fun x => -(ψ (projHoriz hN x)) * deriv χ_bump (lastCoord hN x)) x := by
        intro x
        by_cases hψ0 : ψ (projHoriz hN x) = 0
        · simp [Set.indicator, hdiv_eq x, hψ0]
        · by_cases hstrip : x ∈ Strip
          · have hy'_lt : ‖projHoriz hN x‖ < 1 - 4 * ε := by
              have hm : projHoriz hN x ∈ Metric.ball (0 : Euc (N - 1)) (1 - 4 * ε) := by
                rw [← b_out.support_eq]; exact Function.mem_support.mpr (left_ne_zero_of_mul hψ0)
              simpa [Metric.mem_ball, dist_zero_right] using hm
            have hy'_ge : ρ₁ + δ / 2 < ‖projHoriz hN x - y₀‖ := by
              by_contra hle; push Not at hle
              exact right_ne_zero_of_mul hψ0 (by rw [b_in.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)]; ring)
            have hxB1 : x ∈ Metric.ball (0 : Euc N) 1 := by
              rw [Metric.mem_ball, dist_zero_right]
              have hsq : ‖x‖ ^ 2 < 1 ^ 2 := by
                rw [s5_norm_sq_split hN]
                have h1 : ‖projHoriz hN x‖ ^ 2 ≤ (1 - 4 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy'_lt) 2
                have h2 : (lastCoord hN x) ^ 2 ≤ (3 * ε) ^ 2 := by
                  rw [← sq_abs, abs_of_pos (by linarith [hstrip.1])]; exact pow_le_pow_left₀ (by linarith [hstrip.1]) (le_of_lt hstrip.2) 2
                nlinarith
              nlinarith [norm_nonneg x]
            have hxnotcb : x ∉ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁ := by
              rw [Metric.mem_closedBall, dist_eq_norm, not_le]
              have hsq : ‖projHoriz hN x - y₀‖ ^ 2 ≤ ‖x - mkPairEuc hN y₀ 0‖ ^ 2 := by
                rw [s5_norm_sq_split hN]
                have hp : projHoriz hN (x - mkPairEuc hN y₀ 0) = projHoriz hN x - y₀ := by
                  ext k; change x ⟨k.val, by omega⟩ - (mkPairEuc hN y₀ 0) ⟨k.val, by omega⟩ = _; simp [mkPairEuc, k.isLt, projHoriz]
                rw [hp]; linarith [sq_nonneg (lastCoord hN (x - mkPairEuc hN y₀ 0))]
              nlinarith [norm_nonneg (x - mkPairEuc hN y₀ 0), norm_nonneg (projHoriz hN x - y₀)]
            have hxPU : x ∈ P ∩ U_comp := ⟨hP_pos x hxB1 hstrip.1, hxB1, hxnotcb⟩
            rw [Set.indicator_of_mem hxPU, Set.indicator_of_mem hstrip, hdiv_eq x]
          · rw [Set.indicator_of_notMem hstrip]
            by_cases hxPU : x ∈ P ∩ U_comp
            · rw [Set.indicator_of_mem hxPU, hdiv_eq x]
              -- Outside Strip, either z ≤ 2ε or z ≥ 3ε; if z < -2ε then x ∉ P (contradiction!), else |z| ≤ 2ε or |z| ≥ 3ε so deriv χ_bump z = 0!
              have hnot_neg : ¬ (lastCoord hN x < -(2 * ε)) := fun h => hP_neg x hxPU.2.1 h hxPU.1
              have hderiv0 : deriv χ_bump (lastCoord hN x) = 0 := by
                rcases le_or_gt (lastCoord hN x) (2 * ε) with hle | hgt
                · have habs : |lastCoord hN x| ≤ 2 * ε := abs_le.mpr ⟨not_lt.mp hnot_neg, hle⟩
                  by_cases hlt : |lastCoord hN x| < 2 * ε
                  · have hev : (χ_bump : ℝ → ℝ) =ᶠ[𝓝 (lastCoord hN x)] fun _ => 1 :=
                      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hlt))
                        fun t ht => χ_bump.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
                    rw [hev.deriv_eq]; simp
                  · -- |z| = 2*ε: deriv χ_bump vanishes on closedBall 0 (2*ε) because χ_bump = 1 on ball 0 (2*ε) and deriv is continuous!
                    have heq_abs : |lastCoord hN x| = 2 * ε := le_antisymm habs (not_lt.mp hlt)
                    have hcont_d : Continuous (deriv χ_bump) := hχ_cd.continuous_deriv (by simp)
                    have hseq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * lastCoord hN x) atTop (𝓝 (lastCoord hN x)) := by
                      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
                        have hsub : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
                          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
                        have heq : (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) = fun n : ℕ => 1 / ((n : ℝ) + 2) := by
                          ext n; push_cast; ring
                        rw [heq] at hsub
                        exact (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
                      simpa using h1.mul_const (lastCoord hN x)
                    have hd_zero : ∀ n : ℕ, deriv χ_bump ((1 - 1 / ((n : ℝ) + 2)) * lastCoord hN x) = 0 := fun n => by
                      have hlt_n : |(1 - 1 / ((n : ℝ) + 2)) * lastCoord hN x| < 2 * ε := by
                        rw [abs_mul, heq_abs, abs_of_pos (by
                          have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                          linarith)]
                        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
                        nlinarith
                      have hev : (χ_bump : ℝ → ℝ) =ᶠ[𝓝 ((1 - 1 / ((n : ℝ) + 2)) * lastCoord hN x)] fun _ => 1 :=
                        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hlt_n))
                          fun t ht => χ_bump.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
                      rw [hev.deriv_eq]; simp
                    have ht_d : Tendsto (fun n : ℕ => deriv χ_bump ((1 - 1 / ((n : ℝ) + 2)) * lastCoord hN x)) atTop (𝓝 (deriv χ_bump (lastCoord hN x))) :=
                      (hcont_d.tendsto _).comp hseq
                    rw [show (fun n : ℕ => deriv χ_bump ((1 - 1 / ((n : ℝ) + 2)) * lastCoord hN x)) = fun _ => 0 from funext hd_zero] at ht_d
                    exact tendsto_nhds_unique ht_d (tendsto_const_nhds (x := (0 : ℝ)))
                · have hge3 : 3 * ε ≤ lastCoord hN x := not_lt.mp fun h => hstrip ⟨hgt, h⟩
                  have hcont_d : Continuous (deriv χ_bump) := hχ_cd.continuous_deriv (by simp)
                  have hseq : Tendsto (fun n : ℕ => lastCoord hN x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (lastCoord hN x)) := by
                    simpa using (tendsto_const_nhds (x := lastCoord hN x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
                  have hd_zero : ∀ n : ℕ, deriv χ_bump (lastCoord hN x + 1 / ((n : ℝ) + 1)) = 0 := fun n => by
                    have hgt3 : 3 * ε < lastCoord hN x + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
                    have hev : (χ_bump : ℝ → ℝ) =ᶠ[𝓝 (lastCoord hN x + 1 / ((n : ℝ) + 1))] 0 :=
                      Filter.eventually_of_mem (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt3) fun t ht =>
                        χ_bump.zero_of_le_dist (by
                          have ht' : 3 * ε < t := ht
                          rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact le_of_lt ht')
                    rw [hev.deriv_eq]; simp
                  have ht_d : Tendsto (fun n : ℕ => deriv χ_bump (lastCoord hN x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv χ_bump (lastCoord hN x))) :=
                    (hcont_d.tendsto _).comp hseq
                  rw [show (fun n : ℕ => deriv χ_bump (lastCoord hN x + 1 / ((n : ℝ) + 1))) = fun _ => 0 from funext hd_zero] at ht_d
                  exact tendsto_nhds_unique ht_d (tendsto_const_nhds (x := (0 : ℝ)))
              rw [hderiv0, mul_zero]
            · rw [Set.indicator_of_notMem hxPU]
      rw [← integral_indicator (hP_meas.inter hUc_open.measurableSet)]
      simp_rw [heq_ind]
      cases N with
      | zero => omega
      | succ n =>
        let e_lp : Euc (n + 1) ≃ᵐ (Fin (n + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
        let e_split : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
        let e_lp' : (Fin n → ℝ) ≃ᵐ Euc n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
        let e_full : Euc (n + 1) ≃ᵐ ℝ × Euc n := e_lp.trans (e_split.trans ((MeasurableEquiv.refl ℝ).prodCongr e_lp'))
        have hmp : MeasurePreserving e_full volume (volume.prod volume) := by
          have h1 : MeasurePreserving e_lp volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
          have h2 : MeasurePreserving e_split volume (volume.prod volume) :=
            volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
          have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e_lp') (volume.prod volume) (volume.prod volume) :=
            (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))
          exact h3.comp (h2.comp h1)
        have hinv_proj : ∀ p : ℝ × Euc n, projHoriz hN (e_full.symm p) = p.2 := fun p => by
          ext k
          change (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) (Fin.last n) p.1 p.2.ofLp) ⟨k.val, by omega⟩ = p.2.ofLp k
          have hcast : (⟨k.val, by omega⟩ : Fin (n + 1)) = (Fin.last n).succAbove k := by
            ext; simp [Fin.succAbove_last]
          rw [hcast, Fin.insertNth_apply_succAbove]
        have hinv_last : ∀ p : ℝ × Euc n, lastCoord hN (e_full.symm p) = p.1 := fun p => by
          change (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) (Fin.last n) p.1 p.2.ofLp) ⟨n, by omega⟩ = p.1
          have hlast_eq : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
          rw [hlast_eq, Fin.insertNth_apply_same]
        rw [← hmp.symm.integral_comp']
        have hcongr_p : (∫ p : ℝ × Euc n, Strip.indicator (fun x => -ψ (projHoriz hN x) * deriv χ_bump (lastCoord hN x)) (e_full.symm p) ∂(volume.prod volume)) =
            ∫ p : ℝ × Euc n, ((Ioo (2 * ε) (3 * ε)).indicator (fun z => -deriv χ_bump z) p.1) * ψ p.2 ∂(volume.prod volume) := by
          refine integral_congr_ae (Eventually.of_forall fun ⟨z, y'⟩ => ?_)
          change Strip.indicator (fun x => -ψ (projHoriz hN x) * deriv χ_bump (lastCoord hN x)) (e_full.symm (z, y')) =
            (Ioo (2 * ε) (3 * ε)).indicator (fun z => -deriv χ_bump z) z * ψ y'
          by_cases hz : z ∈ Ioo (2 * ε) (3 * ε)
          · have hmem : e_full.symm (z, y') ∈ Strip := by
              change 2 * ε < lastCoord hN (e_full.symm (z, y')) ∧ lastCoord hN (e_full.symm (z, y')) < 3 * ε
              rw [hinv_last]; exact hz
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz, hinv_proj, hinv_last]; ring
          · have hnot : e_full.symm (z, y') ∉ Strip := fun hmem => hz (by
              change 2 * ε < lastCoord hN (e_full.symm (z, y')) ∧ lastCoord hN (e_full.symm (z, y')) < 3 * ε at hmem
              rwa [hinv_last] at hmem)
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz, zero_mul]
        rw [hcongr_p, integral_prod_mul]
        have h1d : (∫ z : ℝ, (Ioo (2 * ε) (3 * ε)).indicator (fun z => -deriv χ_bump z) z) = 1 := by
          rw [integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (by linarith : 2 * ε ≤ 3 * ε)]
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
            (fun t _ => hχ_cd.differentiable (by simp) t)
            ((hχ_cd.continuous_deriv (by simp)).intervalIntegrable _ _)]
          have h2e : χ_bump (2 * ε) = 1 := χ_bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by linarith)])
          have h3e : χ_bump (3 * ε) = 0 := χ_bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)])
          rw [h2e, h3e]; ring
        rw [h1d, one_mul]; rfl
    -- Lower bound ∫ ψ ≥ ω_{N-1} * ((1 - 5 ε)^{N-1} - (ρ₁ + δ)^{N-1})!
    have hψ_ge : unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - (ρ₁ + δ) ^ (N - 1)) ≤ ∫ y' : Euc (N - 1), ψ y' := by
      let D_good := Metric.ball (0 : Euc (N - 1)) (1 - 5 * ε) \ Metric.closedBall y₀ (ρ₁ + δ)
      have hψ_int : Integrable ψ volume :=
        hψ_cd.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc (N - 1)) (1 - 4 * ε)) fun y' hy' => by
            have hm : y' ∈ Metric.ball (0 : Euc (N - 1)) (1 - 4 * ε) := by
              rw [← b_out.support_eq]; exact Function.mem_support.mpr (left_ne_zero_of_mul hy')
            exact Metric.ball_subset_closedBall hm)
      have hψ_nn : ∀ y', 0 ≤ ψ y' := fun y' => mul_nonneg b_out.nonneg (sub_nonneg.mpr b_in.le_one)
      have hψ_one : ∀ y' ∈ D_good, 1 ≤ ψ y' := fun y' ⟨hy1, hy2⟩ => by
        have h1 : b_out y' = 1 := b_out.one_of_mem_closedBall (Metric.ball_subset_closedBall hy1)
        have h2 : b_in y' = 0 := b_in.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at hy2; exact le_of_lt hy2)
        dsimp only [ψ]; rw [h1, h2]; norm_num
      have hDg_meas : MeasurableSet D_good := measurableSet_ball.diff Metric.isClosed_closedBall.measurableSet
      have hDg_fin : volume D_good < ⊤ :=
        lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
          (isCompact_closedBall (0 : Euc (N - 1)) (1 - 5 * ε)).measure_lt_top
      have h1 : (volume D_good).toReal ≤ ∫ y' in D_good, ψ y' := by
        have hle := setIntegral_mono_on (integrableOn_const (hs := hDg_fin.ne)) hψ_int.integrableOn hDg_meas hψ_one
        simpa [setIntegral_const, Measure.real] using hle
      have h2 : (∫ y' in D_good, ψ y') ≤ ∫ y' : Euc (N - 1), ψ y' :=
        setIntegral_le_integral hψ_int (Eventually.of_forall hψ_nn)
      have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
      have hvol_ball : ∀ (c : Euc (N - 1)) (s : ℝ), 0 < s →
          (volume (Metric.ball c s)).toReal = unitBallVol (N - 1) * s ^ (N - 1) := fun c s hs => by
        rw [EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hs)]
        have hne : N - 1 ≠ 0 := by omega
        have h1 : (volume (Metric.ball (0 : Euc (N - 1)) 1)).toReal = unitBallVol (N - 1) := by
          simp [unitBallVol, hne]
        rw [← h1, EuclideanSpace.volume_ball]; simp [mul_comm]
      have hvol_cb : (volume (Metric.closedBall y₀ (ρ₁ + δ))).toReal = unitBallVol (N - 1) * (ρ₁ + δ) ^ (N - 1) := by
        rw [EuclideanSpace.volume_closedBall, ← EuclideanSpace.volume_ball]
        exact hvol_ball y₀ (ρ₁ + δ) (by linarith)
      have hvol_diff : unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - (ρ₁ + δ) ^ (N - 1)) ≤ (volume D_good).toReal := by
        have hsub : Metric.ball (0 : Euc (N - 1)) (1 - 5 * ε) ⊆ D_good ∪ Metric.closedBall y₀ (ρ₁ + δ) := fun z hz => by
          by_cases hc : z ∈ Metric.closedBall y₀ (ρ₁ + δ); exact Or.inr hc; exact Or.inl ⟨hz, hc⟩
        have hcb_fin : volume (Metric.closedBall y₀ (ρ₁ + δ)) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
        have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hDg_fin, hcb_fin⟩).ne
          (le_trans (measure_mono hsub) (measure_union_le _ _))
        rw [ENNReal.toReal_add hDg_fin.ne hcb_fin.ne, hvol_ball 0 (1 - 5 * ε) (by linarith), hvol_cb] at htr
        linarith
      linarith
    calc ENNReal.ofReal (unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - (ρ₁ + δ) ^ (N - 1)))
        ≤ ENNReal.ofReal (∫ x in P ∩ U_comp, divVec φ x) := ENNReal.ofReal_le_ofReal (by rw [hint_eq]; exact hψ_ge)
      _ ≤ perimeter P U_comp := le_iSup₂_of_le φ htest le_rfl
  -- Send δ → 0⁺!
  have htend_δ : Tendsto (fun δ : ℝ => ENNReal.ofReal (unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - (ρ₁ + δ) ^ (N - 1))))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - ρ₁ ^ (N - 1))))) := by
    have hc : Continuous (fun δ : ℝ => ENNReal.ofReal (unitBallVol (N - 1) * ((1 - 5 * ε) ^ (N - 1) - (ρ₁ + δ) ^ (N - 1)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend_δ
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)) fun δ h1 h0 => hδ_bound δ h0 h1))

/-! ### Section F: Step 4 Local Gluing, Step 5 Global Gluing, and Proposition 5.3 Part (1) -/

/-- Helper: apply `theorem_4_1_local_sep` on a single good cube ball `B((y₀, 0), ρ₁) ⊆ B_1`,
transferring local multiplicity-one via `s5_perimeter_lower_slab_complement` and pushing the
resulting epigraph back via `perimeter_image_affine_sim`. -/
private lemma s5_step4_cube_apply {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {c₁ θ ε₀ η₀ δ₀ ε_flat η_flat ρ₁ : ℝ}
    (hε0 : 0 < ε_flat) (hε_le : ε_flat / ρ₁ ≤ ε₀) (hε_40 : ε_flat < 1 / 40)
    (hη_pos : 0 < η_flat) (hρ0 : 0 < ρ₁) (hρ1 : ρ₁ ≤ 1 / 4)
    (hη_le : (5 * ((N - 1 : ℕ) : ℝ) * ε_flat + 2 * η_flat) / ρ₁ ^ (N - 1) ≤ η₀)
    (hsep_thm : ∀ (K' : Set (Euc N)) (v' : Euc N → Euc N) (a' : AffineMapN N) (ε₁ η₁ δ₁ : ℝ),
      0 < ε₁ → ε₁ ≤ ε₀ → 0 ≤ η₁ → η₁ ≤ η₀ → 0 ≤ δ₁ → δ₁ ≤ δ₀ →
      IsRelClosedIn K' (Metric.ball (0 : Euc N) 1) →
      (∀ x ∈ K', |lastCoord hN x| ≤ ε₁) →
      hausdorffEuc (N - 1) (K' ∩ Metric.ball (0 : Euc N) 1) ≤
        ENNReal.ofReal ((1 + η₁) * unitBallVol (N - 1)) →
      InLD v' (Metric.ball (0 : Euc N) 1 \ K') →
      a'.IsRigid → c₁ ≤ ‖a'.eval 0‖ →
      (∀ x ∈ Metric.ball (0 : Euc N) 1, ‖a'.eval x - a'.eval 0‖ ≤ c₁ / 200) →
      IntegrableOn (fun x => ‖v' x - a'.eval x‖ ^ 2)
        (Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x }) volume →
      IntegrableOn (fun x => ‖v' x‖ ^ 2)
        (Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) }) volume →
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 \ K',
        frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') x)) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x },
        ‖v' x - a'.eval x‖ ^ 2) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) },
        ‖v' x‖ ^ 2) ≤ δ₁ →
      ∃ E' : Set (Euc N),
        MeasurableSet E' ∧ perimeter E' (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε₁ < lastCoord hN x → x ∈ E') ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε₁ → x ∉ E') ∧
        perimeter E' (Metric.ball (0 : Euc N) (7 / 16) \ K') ≤ ENNReal.ofReal θ)
    {K P : Set (Euc N)} (hK_cl : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hK_slab : ∀ x ∈ K, |lastCoord hN x| ≤ ε_flat)
    (hK_area : hausdorffEuc (N - 1) (K ∩ Metric.ball (0 : Euc N) 1) ≤
      ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1)))
    (hP_meas : MeasurableSet P) (hP_per : perimeter P (Metric.ball (0 : Euc N) 1) < ⊤)
    (hP_pos : ∀ x ∈ Metric.ball (0 : Euc N) 1, 2 * ε_flat < lastCoord hN x → x ∈ P)
    (hP_neg : ∀ x ∈ Metric.ball (0 : Euc N) 1, lastCoord hN x < -(2 * ε_flat) → x ∉ P)
    {y₀ : Euc (N - 1)} (hy₀ : ‖y₀‖ ≤ 1 / 2)
    (hP_lsc : hausdorffEuc (N - 1) (reducedBoundary P ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁)) ≤
      hausdorffEuc (N - 1) (K ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁)) +
        ENNReal.ofReal (η_flat * unitBallVol (N - 1)))
    {aPos : AffineMapN N} (ha_rig : aPos.IsRigid)
    (ha_val : c₁ ≤ ‖aPos.eval (mkPairEuc hN y₀ 0)‖)
    (ha_osc : ∀ x ∈ Metric.ball (mkPairEuc hN y₀ 0) ρ₁, ‖aPos.eval x - aPos.eval (mkPairEuc hN y₀ 0)‖ ≤ c₁ / 200)
    {v : Euc N → Euc N} (hv_ld : InLD v (Metric.ball (0 : Euc N) 1 \ K))
    (hv_intp : IntegrableOn (fun x => ‖v x - aPos.eval x‖ ^ 2)
      (Metric.ball (0 : Euc N) (7 / 8) ∩ { x | 2 * ε_flat < lastCoord hN x }) volume)
    (hv_intn : IntegrableOn (fun x => ‖v x‖ ^ 2)
      (Metric.ball (0 : Euc N) (7 / 8) ∩ { x | lastCoord hN x < -(2 * ε_flat) }) volume)
    (hv_small : Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ x in Metric.ball (0 : Euc N) 1 \ K,
        frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) x)) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ x in Metric.ball (0 : Euc N) (7 / 8) ∩ { x | 2 * ε_flat < lastCoord hN x },
        ‖v x - aPos.eval x‖ ^ 2) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ x in Metric.ball (0 : Euc N) (7 / 8) ∩ { x | lastCoord hN x < -(2 * ε_flat) },
        ‖v x‖ ^ 2) ≤ δ₀) :
    let x₀ := mkPairEuc hN y₀ 0
    ∃ E : Set (Euc N),
      MeasurableSet E ∧ perimeter E (Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁)) < ⊤ ∧
      (∀ x ∈ Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁), ε_flat < lastCoord hN x → x ∈ E) ∧
      (∀ x ∈ Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁), lastCoord hN x < -ε_flat → x ∉ E) ∧
      perimeter E (Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁) \ K) ≤ ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) := by
  intro x₀
  let R := LinearIsometryEquiv.refl ℝ (Euc N)
  let T : Euc N → Euc N := fun w => x₀ + ρ₁ • R.symm w
  have hT_apply : ∀ w, T w = x₀ + ρ₁ • w := fun _ => rfl
  have hT_last : ∀ w, lastCoord hN (T w) = ρ₁ * lastCoord hN w := fun w => by
    change x₀ ⟨N - 1, by omega⟩ + ρ₁ * w ⟨N - 1, by omega⟩ = _
    have hx₀_last : x₀ ⟨N - 1, by omega⟩ = 0 := s5_mkPair_last hN y₀ 0
    rw [hx₀_last, zero_add]; rfl
  have hT_ball : ∀ s : ℝ, T '' Metric.ball (0 : Euc N) s = Metric.ball x₀ (ρ₁ * s) := fun s => by
    ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, hT_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      exact mul_lt_mul_of_pos_left (by simpa [sub_zero] using hw) hρ0
    · intro hz; refine ⟨ρ₁⁻¹ • (z - x₀), ?_, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hρ0), one_smul, add_sub_cancel]⟩
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ0), inv_mul_lt_iff₀ hρ0]; exact hz
  have hT_ball1 : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x₀ ρ₁ := by simpa [mul_one] using hT_ball 1
  have hBx₀_sub_78 : Metric.ball x₀ ρ₁ ⊆ Metric.ball (0 : Euc N) (7 / 8) := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    have hx₀_norm : ‖x₀‖ ≤ 1 / 2 := by
      have hsq : ‖x₀‖ ^ 2 = ‖y₀‖ ^ 2 := by rw [s5_norm_sq_split hN, s5_mkPair_proj, s5_mkPair_last]; ring
      nlinarith [norm_nonneg x₀, norm_nonneg y₀]
    have h1 : dist z x₀ < ρ₁ := hz
    have h2 := dist_triangle z x₀ 0; rw [dist_zero_right, dist_zero_right] at h2; linarith
  have hBx₀_sub_B1 : Metric.ball x₀ ρ₁ ⊆ Metric.ball (0 : Euc N) 1 :=
    hBx₀_sub_78.trans (Metric.ball_subset_ball (by norm_num))
  -- Step 1: Local multiplicity-one area bound H^{N-1}(K ∩ B(x₀, ρ₁)) ≤ (1 + η₁) ω_{N-1} ρ₁^{N-1}!
  let η₁ := (5 * ((N - 1 : ℕ) : ℝ) * ε_flat + 2 * η_flat) / ρ₁ ^ (N - 1)
  have hη₁_nn : 0 ≤ η₁ := by positivity
  have hK_Bx₀ : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ ρ₁) ≤
      ENNReal.ofReal ((1 + η₁) * unitBallVol (N - 1) * ρ₁ ^ (N - 1)) := by
    have hlow := s5_perimeter_lower_slab_complement hN ext hP_meas hP_per hε0 hε_40 hρ0 hρ1 hP_pos hP_neg y₀ hy₀
    have hK_fin : hausdorffEuc (N - 1) (K ∩ Metric.ball (0 : Euc N) 1) < ⊤ :=
      lt_of_le_of_lt hK_area ENNReal.ofReal_lt_top
    let U_c := Metric.ball (0 : Euc N) 1 \ Metric.closedBall x₀ ρ₁
    have hdisj_c : Disjoint (Metric.ball x₀ ρ₁) U_c := Set.disjoint_left.mpr fun z hz1 hz2 =>
      hz2.2 (Metric.ball_subset_closedBall hz1)
    have hsplit : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ ρ₁) + hausdorffEuc (N - 1) (K ∩ U_c) ≤
        hausdorffEuc (N - 1) (K ∩ Metric.ball (0 : Euc N) 1) := by
      have h1 := measure_inter_add_sdiff (K ∩ Metric.ball (0 : Euc N) 1) (t := Metric.ball x₀ ρ₁) measurableSet_ball (μ := hausdorffEuc (N - 1))
      have heq1 : (K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ ρ₁ = K ∩ Metric.ball x₀ ρ₁ := by
        ext z; simp only [mem_inter_iff]; exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, hBx₀_sub_B1 c⟩, c⟩⟩
      have hsub2 : K ∩ U_c ⊆ (K ∩ Metric.ball (0 : Euc N) 1) \ Metric.ball x₀ ρ₁ := fun z ⟨hK, hB, hncb⟩ =>
        ⟨⟨hK, hB⟩, fun h => hncb (Metric.ball_subset_closedBall h)⟩
      rw [heq1] at h1
      exact le_trans (add_le_add le_rfl (measure_mono hsub2)) (le_of_eq h1)
    have hfin1 : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ ρ₁) < ⊤ :=
      lt_of_le_of_lt (measure_mono (inter_subset_inter_right K hBx₀_sub_B1)) hK_fin
    have hfin2 : hausdorffEuc (N - 1) (K ∩ U_c) < ⊤ :=
      lt_of_le_of_lt (measure_mono (inter_subset_inter_right K Set.sdiff_subset)) hK_fin
    have hlow_tr : unitBallVol (N - 1) * ((1 - 5 * ε_flat) ^ (N - 1) - ρ₁ ^ (N - 1)) ≤
        (hausdorffEuc (N - 1) (K ∩ U_c)).toReal + η_flat * unitBallVol (N - 1) := by
      have h1 := le_trans hlow hP_lsc
      have hfin_rhs : hausdorffEuc (N - 1) (K ∩ U_c) + ENNReal.ofReal (η_flat * unitBallVol (N - 1)) ≠ ⊤ :=
        (ENNReal.add_lt_top.mpr ⟨hfin2, ENNReal.ofReal_lt_top⟩).ne
      have htr := ENNReal.toReal_mono hfin_rhs h1
      rw [ENNReal.toReal_add hfin2.ne ENNReal.ofReal_lt_top.ne,
        ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hη_pos) (le_of_lt (s5_unitBallVol_pos _)))] at htr
      have hnn_l : 0 ≤ unitBallVol (N - 1) * ((1 - 5 * ε_flat) ^ (N - 1) - ρ₁ ^ (N - 1)) := by
        have h1_ge : ρ₁ ≤ 1 - 5 * ε_flat := by linarith
        have hpow : ρ₁ ^ (N - 1) ≤ (1 - 5 * ε_flat) ^ (N - 1) := pow_le_pow_left₀ (le_of_lt hρ0) h1_ge (N - 1)
        exact mul_nonneg (le_of_lt (s5_unitBallVol_pos _)) (sub_nonneg.mpr hpow)
      rwa [ENNReal.toReal_ofReal hnn_l] at htr
    have hbern : 1 - 5 * ((N - 1 : ℕ) : ℝ) * ε_flat ≤ (1 - 5 * ε_flat) ^ (N - 1) := by
      have h1 := one_add_mul_le_pow (a := -(5 * ε_flat)) (by linarith) (N - 1)
      have h2 : 1 + -(5 * ε_flat) = 1 - 5 * ε_flat := by ring
      rw [h2] at h1; linarith
    have htot_tr : (hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ ρ₁)).toReal + (hausdorffEuc (N - 1) (K ∩ U_c)).toReal ≤
        (1 + η_flat) * unitBallVol (N - 1) := by
      have h1 := le_trans hsplit hK_area
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_add hfin1.ne hfin2.ne,
        ENNReal.toReal_ofReal (mul_nonneg (by linarith) (le_of_lt (s5_unitBallVol_pos _)))] at htr
      exact htr
    rw [← ENNReal.ofReal_toReal hfin1.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hω_pos := s5_unitBallVol_pos (N - 1)
    have hrhs_eq : (1 + η₁) * unitBallVol (N - 1) * ρ₁ ^ (N - 1) =
        unitBallVol (N - 1) * (ρ₁ ^ (N - 1) + 5 * ((N - 1 : ℕ) : ℝ) * ε_flat + 2 * η_flat) := by
      dsimp only [η₁]; field_simp [pow_ne_zero (N - 1) (ne_of_gt hρ0)]; ring
    rw [hrhs_eq]
    have hmul_b := mul_le_mul_of_nonneg_left hbern (le_of_lt hω_pos)
    linarith
  -- Step 2: Rescale (K, v, aPos) to B_1 via T w = x₀ + ρ₁ • w and invoke hsep_thm!
  let K' : Set (Euc N) := T ⁻¹' K ∩ Metric.ball (0 : Euc N) 1
  let v' : Euc N → Euc N := fun w => v (T w)
  let a' : AffineMapN N := ⟨ρ₁ • aPos.A, aPos.eval x₀⟩
  have ha'_eval : ∀ w, a'.eval w = aPos.eval (T w) := fun w => by
    ext i; simp only [a', AffineMapN.eval, matMulEuc_apply, hT_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin N, ρ₁ * aPos.A i j * w j = ∑ j : Fin N, aPos.A i j * (ρ₁ * w j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h1]; ring
  have ha'_rig : a'.IsRigid := by
    change (ρ₁ • aPos.A)ᵀ = -(ρ₁ • aPos.A); rw [Matrix.transpose_smul, ha_rig, smul_neg]
  have hK'_cl : IsRelClosedIn K' (Metric.ball (0 : Euc N) 1) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    refine ⟨inter_subset_right, T ⁻¹' F, hF_cl.preimage (by dsimp only [T]; fun_prop), ?_⟩
    ext w; simp only [K', hKF, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨⟨hwF, _⟩, hwB⟩ => ⟨hwF, hwB⟩,
      fun ⟨hwF, hwB⟩ => ⟨⟨hwF, hBx₀_sub_B1 (by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩)⟩, hwB⟩⟩
  have hK'_slab : ∀ w ∈ K', |lastCoord hN w| ≤ ε_flat / ρ₁ := fun w ⟨hwK, _⟩ => by
    have h1 := hK_slab (T w) hwK; rw [hT_last, abs_mul, abs_of_pos hρ0] at h1
    exact (le_div_iff₀' hρ0).mpr h1
  have hK'_area : hausdorffEuc (N - 1) (K' ∩ Metric.ball (0 : Euc N) 1) ≤
      ENNReal.ofReal ((1 + η₁) * unitBallVol (N - 1)) := by
    have himg : T '' (K' ∩ Metric.ball (0 : Euc N) 1) = K ∩ Metric.ball x₀ ρ₁ := by
      ext z; simp only [K', mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, ⟨⟨hwK, hwB⟩, _⟩, rfl⟩; exact ⟨hwK, by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩⟩
      · rintro ⟨hzK, hzB⟩
        rw [← hT_ball1] at hzB; obtain ⟨w, hwB, rfl⟩ := hzB
        exact ⟨w, ⟨⟨hzK, hwB⟩, hwB⟩, rfl⟩
    have hH := s5_hausdorffEuc_affine_sim hN R x₀ hρ0 (K' ∩ Metric.ball (0 : Euc N) 1)
    dsimp only at hH
    have hH' : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ ρ₁) = ENNReal.ofReal (ρ₁ ^ (N - 1)) * hausdorffEuc (N - 1) (K' ∩ Metric.ball (0 : Euc N) 1) := by
      rw [← himg]; exact hH
    have h1 := hH' ▸ hK_Bx₀
    have hpos_p : (0 : ℝ) < ρ₁ ^ (N - 1) := pow_pos hρ0 _
    have hmul := mul_le_mul_of_nonneg_left h1 (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (ρ₁ ^ (N - 1))⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos_p)), inv_mul_cancel₀ (ne_of_gt hpos_p),
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos_p))] at hmul
    have heq_r : (ρ₁ ^ (N - 1))⁻¹ * ((1 + η₁) * unitBallVol (N - 1) * ρ₁ ^ (N - 1)) = (1 + η₁) * unitBallVol (N - 1) := by
      field_simp [ne_of_gt hpos_p]
    rwa [heq_r] at hmul
  -- Rescale InLD v' on B_1 \ K' via s5_inW12Loc_affine_sim!
  have hB1K_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    have heq : Metric.ball (0 : Euc N) 1 \ K = Metric.ball (0 : Euc N) 1 \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hB1K'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K') := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK'_cl
    have heq : Metric.ball (0 : Euc N) 1 \ K' = Metric.ball (0 : Euc N) 1 \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hv'_raw := s5_inW12Loc_affine_sim R x₀ hρ0 (1 : ℝ) hB1K_open hv_ld.1
  have hv'_eq : (fun w => (1 : ℝ) • R (v (T w))) = v' := funext fun w => by simp [v', R]
  have hB1K'_sub : Metric.ball (0 : Euc N) 1 \ K' ⊆ T ⁻¹' (Metric.ball (0 : Euc N) 1 \ K) := fun w ⟨hwB, hwK'⟩ =>
    ⟨hBx₀_sub_B1 (by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩), fun hwK => hwK' ⟨hwK, hwB⟩⟩
  have hv'_w12_pre : InW12Loc v' (T ⁻¹' (Metric.ball (0 : Euc N) 1 \ K)) := by
    have h1 := hv'_raw.1; dsimp only at h1; rwa [hv'_eq] at h1
  have hv'_mono := s5_inW12Loc_mono_open (hB1K_open.preimage (by dsimp only [T]; fun_prop)) hB1K'_open hB1K'_sub hv'_w12_pre
  have hv'_wg : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ K')),
      frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') w) =
        ρ₁ ^ 2 * frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) (T w)) := by
    have h2 := hv'_raw.2; dsimp only at h2; rw [hv'_eq] at h2
    filter_upwards [hv'_mono.2, ae_restrict_of_ae_restrict_of_subset hB1K'_sub h2] with w hw1 hw2
    unfold symGrad; rw [hw1, hw2]
    have hQ : s5_matOfIso R = 1 := by ext i j; simp [s5_matOfIso, R, EuclideanSpace.single, Matrix.one_apply]
    rw [hQ, one_mul, Matrix.transpose_one, mul_one, one_mul]
    have hsm : symPart (ρ₁ • weakGrad v (Metric.ball (0 : Euc N) 1 \ K) (T w)) =
        ρ₁ • symPart (weakGrad v (Metric.ball (0 : Euc N) 1 \ K) (T w)) := by ext i j; simp [symPart]; ring
    rw [hsm, s5_frobNormSq_smul]
  have hT_B1K' : T '' (Metric.ball (0 : Euc N) 1 \ K') = Metric.ball x₀ ρ₁ \ K := by
    ext z; simp only [K', mem_image, Set.mem_sdiff, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨w, ⟨hwB, hwK'⟩, rfl⟩
      exact ⟨by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩, fun h => hwK' ⟨h, hwB⟩⟩
    · rintro ⟨hzB, hzK⟩
      rw [← hT_ball1] at hzB; obtain ⟨w, hwB, rfl⟩ := hzB
      exact ⟨w, ⟨hwB, fun h => hzK h.1⟩, rfl⟩
  have hv'_int_strain : IntegrableOn (fun w => frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') w))
      (Metric.ball (0 : Euc N) 1 \ K') volume := by
    have hpull := (s5_integrableOn_affine_sim R x₀ hρ0 hB1K'_open.measurableSet
      (f := fun z => frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) z))).mp
      (by
        have heq : (fun y => x₀ + ρ₁ • R.symm y) '' (Metric.ball (0 : Euc N) 1 \ K') = Metric.ball x₀ ρ₁ \ K := hT_B1K'
        rw [heq]; exact hv_ld.2.mono_set (Set.sdiff_subset_sdiff_left hBx₀_sub_B1))
    exact (hpull.const_mul (ρ₁ ^ 2)).congr (by filter_upwards [hv'_wg] with w hw; exact hw.symm)
  have hv'_strain_le : (∫ w in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') w)) ≤
      ρ₁ ^ (2 - (N : ℤ)) * ∫ z in Metric.ball (0 : Euc N) 1 \ K, frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) z) := by
    rw [integral_congr_ae hv'_wg, integral_const_mul]
    have hcov := s5_setIntegral_affine_sim R x₀ hρ0 hB1K'_open.measurableSet
      (f := fun z => frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) z))
    have hcov' : (∫ z in Metric.ball x₀ ρ₁ \ K, frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) z)) =
        ρ₁ ^ N * ∫ w in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) (T w)) := by
      rw [← hT_B1K']; exact hcov
    have h1 : (∫ w in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) (T w))) =
        (ρ₁ ^ N)⁻¹ * ∫ z in Metric.ball x₀ ρ₁ \ K, frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) z) := by
      rw [hcov', inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hρ0))]
    rw [h1]
    have hmono := setIntegral_mono_set hv_ld.2 (Eventually.of_forall fun _ => s5_frobNormSq_nonneg _)
      (Eventually.of_forall (Set.sdiff_subset_sdiff_left hBx₀_sub_B1))
    have hpow : ρ₁ ^ 2 * (ρ₁ ^ N)⁻¹ = ρ₁ ^ (2 - (N : ℤ)) := by
      rw [zpow_sub₀ (ne_of_gt hρ0), zpow_natCast, zpow_ofNat, div_eq_mul_inv]
    rw [← mul_assoc, hpow]
    exact mul_le_mul_of_nonneg_left hmono (zpow_nonneg (le_of_lt hρ0) _)
  -- Rescale L^2 cap integrals!
  let CapP := Metric.ball (0 : Euc N) 1 ∩ { w | 2 * (ε_flat / ρ₁) < lastCoord hN w }
  let CapN := Metric.ball (0 : Euc N) 1 ∩ { w | lastCoord hN w < -(2 * (ε_flat / ρ₁)) }
  have hCapP_meas : MeasurableSet CapP :=
    measurableSet_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous).measurableSet
  have hCapN_meas : MeasurableSet CapN :=
    measurableSet_ball.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous continuous_const).measurableSet
  have hT_CapP : T '' CapP ⊆ Metric.ball (0 : Euc N) (7 / 8) ∩ { z | 2 * ε_flat < lastCoord hN z } := by
    rintro _ ⟨w, ⟨hwB, hwz⟩, rfl⟩
    refine ⟨hBx₀_sub_78 (by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩), ?_⟩
    change 2 * ε_flat < lastCoord hN (T w)
    rw [hT_last]; have := mul_lt_mul_of_pos_left hwz hρ0
    have heq : ρ₁ * (2 * (ε_flat / ρ₁)) = 2 * ε_flat := by field_simp [ne_of_gt hρ0]
    linarith
  have hT_CapN : T '' CapN ⊆ Metric.ball (0 : Euc N) (7 / 8) ∩ { z | lastCoord hN z < -(2 * ε_flat) } := by
    rintro _ ⟨w, ⟨hwB, hwz⟩, rfl⟩
    refine ⟨hBx₀_sub_78 (by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩), ?_⟩
    change lastCoord hN (T w) < -(2 * ε_flat)
    rw [hT_last]; have := mul_lt_mul_of_pos_left hwz hρ0
    have heq : ρ₁ * -(2 * (ε_flat / ρ₁)) = -(2 * ε_flat) := by field_simp [ne_of_gt hρ0]
    linarith
  have hv'_intp : IntegrableOn (fun w => ‖v' w - a'.eval w‖ ^ 2) CapP volume := by
    have h1 := (s5_integrableOn_affine_sim R x₀ hρ0 hCapP_meas
      (f := fun z => ‖v z - aPos.eval z‖ ^ 2)).mp (hv_intp.mono_set hT_CapP)
    exact h1.congr_fun (fun w _ => by dsimp only [v']; rw [ha'_eval]) hCapP_meas
  have hv'_intn : IntegrableOn (fun w => ‖v' w‖ ^ 2) CapN volume :=
    (s5_integrableOn_affine_sim R x₀ hρ0 hCapN_meas (f := fun z => ‖v z‖ ^ 2)).mp (hv_intn.mono_set hT_CapN)
  have hv'_p_le : (∫ w in CapP, ‖v' w - a'.eval w‖ ^ 2) ≤
      ρ₁ ^ (-(N : ℤ)) * ∫ z in Metric.ball (0 : Euc N) (7 / 8) ∩ { z | 2 * ε_flat < lastCoord hN z }, ‖v z - aPos.eval z‖ ^ 2 := by
    have hcongr : (∫ w in CapP, ‖v' w - a'.eval w‖ ^ 2) = ∫ w in CapP, ‖v (T w) - aPos.eval (T w)‖ ^ 2 :=
      setIntegral_congr_fun hCapP_meas fun w _ => by dsimp only [v']; rw [ha'_eval]
    rw [hcongr]
    have hcov : (∫ z in T '' CapP, ‖v z - aPos.eval z‖ ^ 2) = ρ₁ ^ N * ∫ w in CapP, ‖v (T w) - aPos.eval (T w)‖ ^ 2 :=
      s5_setIntegral_affine_sim R x₀ hρ0 hCapP_meas (f := fun z => ‖v z - aPos.eval z‖ ^ 2)
    have h1 : (∫ w in CapP, ‖v (T w) - aPos.eval (T w)‖ ^ 2) =
        ρ₁ ^ (-(N : ℤ)) * ∫ z in T '' CapP, ‖v z - aPos.eval z‖ ^ 2 := by
      rw [hcov, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hρ0))]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hv_intp (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hT_CapP)) (zpow_nonneg (le_of_lt hρ0) _)
  have hv'_n_le : (∫ w in CapN, ‖v' w‖ ^ 2) ≤
      ρ₁ ^ (-(N : ℤ)) * ∫ z in Metric.ball (0 : Euc N) (7 / 8) ∩ { z | lastCoord hN z < -(2 * ε_flat) }, ‖v z‖ ^ 2 := by
    have hcov : (∫ z in T '' CapN, ‖v z‖ ^ 2) = ρ₁ ^ N * ∫ w in CapN, ‖v (T w)‖ ^ 2 :=
      s5_setIntegral_affine_sim R x₀ hρ0 hCapN_meas (f := fun z => ‖v z‖ ^ 2)
    have h1 : (∫ w in CapN, ‖v' w‖ ^ 2) = ρ₁ ^ (-(N : ℤ)) * ∫ z in T '' CapN, ‖v z‖ ^ 2 := by
      dsimp only [v']; rw [hcov, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hρ0))]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hv_intn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hT_CapN)) (zpow_nonneg (le_of_lt hρ0) _)
  have hv'_small : Real.sqrt (∫ w in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') w)) +
      Real.sqrt (∫ w in CapP, ‖v' w - a'.eval w‖ ^ 2) +
      Real.sqrt (∫ w in CapN, ‖v' w‖ ^ 2) ≤ δ₀ :=
    le_trans (add_le_add (add_le_add (Real.sqrt_le_sqrt hv'_strain_le) (Real.sqrt_le_sqrt hv'_p_le)) (Real.sqrt_le_sqrt hv'_n_le)) hv_small
  -- Invoke Theorem 4.1!
  obtain ⟨E', hE'_meas, hE'_per, hE'_pos, hE'_neg, hE'_cost⟩ :=
    hsep_thm K' v' a' (ε_flat / ρ₁) η₁ δ₀ (div_pos hε0 hρ0) hε_le hη₁_nn hη_le
      (le_trans (by positivity) hv'_small) le_rfl hK'_cl hK'_slab hK'_area
      ⟨hv'_mono.1, hv'_int_strain⟩ ha'_rig
      (by rw [ha'_eval 0, hT_apply, smul_zero, add_zero]; exact ha_val)
      (fun w hw => by
        rw [ha'_eval w, ha'_eval 0, hT_apply, hT_apply, smul_zero, add_zero]
        exact ha_osc (T w) (by rw [← hT_ball1]; exact ⟨w, hw, rfl⟩))
      hv'_intp hv'_intn hv'_small
  -- Push E' forward via T!
  let E : Set (Euc N) := T '' E'
  let hT_homeo : Euc N ≃ₜ Euc N :=
    ⟨⟨T, fun z => ρ₁⁻¹ • (z - x₀),
      fun w => by change ρ₁⁻¹ • (x₀ + ρ₁ • w - x₀) = w; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hρ0), one_smul],
      fun z => by change x₀ + ρ₁ • (ρ₁⁻¹ • (z - x₀)) = z; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hρ0), one_smul, add_sub_cancel]⟩,
      by dsimp [T]; fun_prop, by fun_prop⟩
  have hE_meas : MeasurableSet E := hT_homeo.measurableEmbedding.measurableSet_image.mpr hE'_meas
  have hT_716 : T '' Metric.ball (0 : Euc N) (7 / 16) = Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁) := by
    rw [hT_ball, mul_comm]
  have hT_716K : T '' (Metric.ball (0 : Euc N) (7 / 16) \ K') = Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁) \ K := by
    ext z; simp only [K', mem_image, Set.mem_sdiff, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨w, ⟨hwB, hwK'⟩, rfl⟩
      exact ⟨by rw [← hT_716]; exact ⟨w, hwB, rfl⟩,
        fun h => hwK' ⟨h, Metric.ball_subset_ball (by norm_num) hwB⟩⟩
    · rintro ⟨hzB, hzK⟩
      rw [← hT_716] at hzB; obtain ⟨w, hwB, rfl⟩ := hzB
      exact ⟨w, ⟨hwB, fun h => hzK h.1⟩, rfl⟩
  have hper_E : perimeter E (Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁)) < ⊤ := by
    have hsim := perimeter_image_affine_sim hN R x₀ hρ0 hE'_meas (U := Metric.ball (0 : Euc N) (7 / 16)) measurableSet_ball
    dsimp only at hsim
    have h1 : perimeter E (Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁)) = ENNReal.ofReal (ρ₁ ^ (N - 1)) * perimeter E' (Metric.ball (0 : Euc N) (7 / 16)) := by
      rw [← hT_716]; exact hsim
    rw [h1]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE'_per
  have hper_EK : perimeter E (Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁) \ K) ≤ ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) := by
    have hUmeas : MeasurableSet (Metric.ball (0 : Euc N) (7 / 16) \ K') :=
      measurableSet_ball.diff (by obtain ⟨_, F, hF, hKF⟩ := hK'_cl; rw [hKF]; exact hF.measurableSet.inter measurableSet_ball)
    have hsim := perimeter_image_affine_sim hN R x₀ hρ0 hE'_meas hUmeas
    dsimp only at hsim
    have h1 : perimeter E (Metric.ball x₀ ((7 / 16 : ℝ) * ρ₁) \ K) = ENNReal.ofReal (ρ₁ ^ (N - 1)) * perimeter E' (Metric.ball (0 : Euc N) (7 / 16) \ K') := by
      rw [← hT_716K]; exact hsim
    rw [h1]
    calc ENNReal.ofReal (ρ₁ ^ (N - 1)) * perimeter E' (Metric.ball (0 : Euc N) (7 / 16) \ K')
        ≤ ENNReal.ofReal (ρ₁ ^ (N - 1)) * ENNReal.ofReal θ := mul_le_mul_of_nonneg_left hE'_cost bot_le
      _ = ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) := by rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ0) _), mul_comm]
  refine ⟨E, hE_meas, hper_E, fun x hxB hxpos => ?_, fun x hxB hxneg hxE => ?_, hper_EK⟩
  · rw [← hT_716] at hxB; obtain ⟨w, hwB, rfl⟩ := hxB
    rw [hT_last] at hxpos
    exact ⟨w, hE'_pos w hwB ((div_lt_iff₀' hρ0).mpr hxpos), rfl⟩
  · obtain ⟨w, hwE', rfl⟩ := hxE
    rw [← hT_716] at hxB; obtain ⟨w', hw'B, hw_eq⟩ := hxB
    have hww : w' = w := hT_homeo.injective hw_eq; subst hww
    rw [hT_last] at hxneg
    have hlt : lastCoord hN w' < -(ε_flat / ρ₁) := by
      have h1 : -(ε_flat / ρ₁) = (-ε_flat) / ρ₁ := by ring
      rw [h1, lt_div_iff₀' hρ0]; linarith
    exact hE'_neg w' hw'B hlt hwE'

/-- Helper: `y ∉ reducedBoundary F` whenever `F` locally equals `univ` or `∅` on a ball around `y`. -/
private lemma s5_notMem_reducedBoundary_of_const_ball {N : ℕ} (hN : 2 ≤ N)
    {F : Set (Euc N)} {y : Euc N} {r : ℝ} (hr : 0 < r)
    (hconst : Metric.ball y r ⊆ F ∨ Disjoint (Metric.ball y r) F) :
    y ∉ reducedBoundary F := by
  rintro ⟨ν, hν_sph, hdz⟩
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hν_sph
  have hev_s : ∀ᶠ s in 𝓝[>] 0, 0 < s ∧ s < r :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hr) fun s hs hs0 => ⟨hs0, hs⟩)
  have hge_ev : ∀ᶠ s in 𝓝[>] 0, (1 / 2 : ℝ) ≤ (volume (symmDiff F { z | 0 < inner ℝ (z - y) ν } ∩ Metric.ball y s)).toReal / (volume (Metric.ball y s)).toReal := by
    filter_upwards [hev_s] with s ⟨hs0, hsr⟩
    have hB_fin : volume (Metric.ball y s) < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall y s).measure_lt_top
    rcases hconst with hsub | hdisj
    · refine le_trans (s5_volume_halfball_ge_half hN y ν hν_norm hs0).2
        (div_le_div_of_nonneg_right (ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin).ne (measure_mono fun z ⟨hzH, hzB⟩ => ?_)) ENNReal.toReal_nonneg)
      exact ⟨Or.inl ⟨hsub (Metric.ball_subset_ball (le_of_lt hsr) hzB), by change ¬ (0 < inner ℝ (z - y) ν); linarith [show inner ℝ (z - y) ν < 0 from hzH]⟩, hzB⟩
    · refine le_trans (s5_volume_halfball_ge_half hN y ν hν_norm hs0).1
        (div_le_div_of_nonneg_right (ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin).ne (measure_mono fun z ⟨hzH, hzB⟩ => ?_)) ENNReal.toReal_nonneg)
      exact ⟨Or.inr ⟨hzH, Set.disjoint_left.mp hdisj (Metric.ball_subset_ball (le_of_lt hsr) hzB)⟩, hzB⟩
  have hcontra := le_of_tendsto_of_tendsto tendsto_const_nhds hdz hge_ev
  norm_num at hcontra

/-- Helper: Step 4 inductive gluing of good-cube separators `E_z` into `F₀ = B_{7/16} ∩ {x_N > 0}`. -/
private lemma s5_step4_glue_cubes {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {ρ₁ s θ ε_flat : ℝ} (hρ0 : 0 < ρ₁) (hρ1 : ρ₁ ≤ 1 / 4) (hs0 : 0 < s)
    (hs_ρ : s * Real.sqrt (N : ℝ) ≤ ρ₁ / 4) (_hθ0 : 0 < θ) (hε0 : 0 < ε_flat) (hε_ρ : ε_flat < ρ₁ / 8)
    {K : Set (Euc N)} (_hK_cl : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (GoodCubes : Finset (Fin (N - 1) → ℤ))
    (y_center : (Fin (N - 1) → ℤ) → Euc (N - 1))
    (_hy_def : ∀ z, y_center z = (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j => ((z j : ℝ) + 1 / 2) * s)
    (hy_in_cube : ∀ z, y_center z ∈ s5_gridCube (N := N) s z)
    (hcube_diam : ∀ (z : Fin (N - 1) → ℤ) (w₁ w₂ : Euc (N - 1)),
      w₁ ∈ closure (s5_gridCube (N := N) s z) → w₂ ∈ closure (s5_gridCube (N := N) s z) →
      dist w₁ w₂ ≤ s * Real.sqrt (N : ℝ))
    (_hGood_norm : ∀ z ∈ GoodCubes, ‖y_center z‖ ≤ 1 / 2)
    (hEz : ∀ z ∈ GoodCubes,
      ∃ E : Set (Euc N),
        MeasurableSet E ∧
        perimeter E (Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁)) < ⊤ ∧
        (∀ x ∈ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁), ε_flat < lastCoord hN x → x ∈ E) ∧
        (∀ x ∈ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁), lastCoord hN x < -ε_flat → x ∉ E) ∧
        perimeter E (Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁) \ K) ≤
          ENNReal.ofReal (θ * ρ₁ ^ (N - 1)))
    {F₀ : Set (Euc N)} (hF₀_def : F₀ = { x ∈ Metric.ball (0 : Euc N) (7 / 16) | 0 < lastCoord hN x })
    (hF₀_open : IsOpen F₀) (hF₀_per_fin : perimeter F₀ (Metric.ball (0 : Euc N) (7 / 16)) < ⊤) :
    let V : (Fin (N - 1) → ℤ) → Set (Euc N) := fun z =>
      { x ∈ Metric.ball (0 : Euc N) (7 / 16) | projHoriz hN x ∈ s5_gridCube (N := N) s z ∧ |lastCoord hN x| < ρ₁ / 4 }
    ∃ E_loc : Set (Euc N),
      MeasurableSet E_loc ∧ E_loc ⊆ Metric.ball (0 : Euc N) (7 / 16) ∧
      perimeter E_loc (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
      (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε_flat < lastCoord hN x → x ∈ E_loc) ∧
      (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε_flat → x ∉ E_loc) ∧
      ∀ (U : Set (Euc N)), IsOpen U → U ⊆ Metric.ball (0 : Euc N) (7 / 16) \ K →
        perimeter E_loc U ≤ perimeter F₀ (U \ ⋃ z ∈ GoodCubes, closure (V z)) +
          ∑ _z ∈ GoodCubes, (ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) + ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) := by
  intro V
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  have hgrid_open : ∀ z, IsOpen (s5_gridCube (N := N) s z) := fun z => by
    have heq : s5_gridCube (N := N) s z =
        ⋂ j : Fin (N - 1), ({ y : Euc (N - 1) | (z j : ℝ) * s < y j } ∩ { y : Euc (N - 1) | y j < ((z j : ℝ) + 1) * s }) := by ext y; simp [s5_gridCube]
    rw [heq]; exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).inter
      (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const)
  have hV_open : ∀ z, IsOpen (V z) := fun z =>
    Metric.isOpen_ball.inter (((hgrid_open z).preimage hproj_cont).inter (isOpen_lt hlast_cont.abs continuous_const))
  have hV_sub_ball : ∀ z, V z ⊆ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁) := fun z x ⟨_, hcube, hz⟩ => by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖x - mkPairEuc hN (y_center z) 0‖ ^ 2 < ((7 / 16 : ℝ) * ρ₁) ^ 2 := by
      rw [s5_norm_sq_split hN]
      have hp : projHoriz hN (x - mkPairEuc hN (y_center z) 0) = projHoriz hN x - y_center z := by
        ext k; change x ⟨k.val, by omega⟩ - (mkPairEuc hN (y_center z) 0) ⟨k.val, by omega⟩ = _; simp [mkPairEuc, k.isLt, projHoriz]
      have hl : lastCoord hN (x - mkPairEuc hN (y_center z) 0) = lastCoord hN x := by
        change x ⟨N - 1, by omega⟩ - (mkPairEuc hN (y_center z) 0) ⟨N - 1, by omega⟩ = _; simp [mkPairEuc, lastCoord]
      rw [hp, hl]
      have h1 : ‖projHoriz hN x - y_center z‖ ≤ ρ₁ / 4 := by
        have hd := hcube_diam z (projHoriz hN x) (y_center z) (subset_closure hcube) (subset_closure (hy_in_cube z))
        rw [dist_eq_norm] at hd; linarith
      have h1sq : ‖projHoriz hN x - y_center z‖ ^ 2 ≤ (ρ₁ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : (lastCoord hN x) ^ 2 ≤ (ρ₁ / 4) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hz) 2
      nlinarith [sq_pos_of_pos hρ0]
    nlinarith [norm_nonneg (x - mkPairEuc hN (y_center z) 0)]
  have hglue_ind : ∀ t : Finset (Fin (N - 1) → ℤ), t ⊆ GoodCubes →
      ∃ F_t : Set (Euc N),
        MeasurableSet F_t ∧ F_t ⊆ Metric.ball (0 : Euc N) (7 / 16) ∧
        perimeter F_t (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε_flat < lastCoord hN x → x ∈ F_t) ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε_flat → x ∉ F_t) ∧
        ∀ (U : Set (Euc N)), IsOpen U → U ⊆ Metric.ball (0 : Euc N) (7 / 16) \ K →
          perimeter F_t U ≤ perimeter F₀ (U \ ⋃ z ∈ t, closure (V z)) +
            ∑ _z ∈ t, (ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) + ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨F₀, hF₀_open.measurableSet, fun _ h => by rw [hF₀_def] at h; exact h.1, hF₀_per_fin,
        fun x hxB hx => by rw [hF₀_def]; exact ⟨hxB, by linarith⟩,
        fun x _ hx hF => by rw [hF₀_def] at hF; linarith [hF.2], fun U _ _ => ?_⟩
      simp
    | @insert z t hzt ih =>
      intro hsub
      obtain ⟨F_t, hFt_meas, hFt_sub, hFt_per, hFt_pos, hFt_neg, hFt_bound⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert z t) hsub)
      obtain ⟨E_z, hEz_meas, hEz_per, hEz_pos, hEz_neg, hEz_cost⟩ :=
        hEz z (hsub (Finset.mem_insert_self z t))
      let F' := (F_t \ V z) ∪ (E_z ∩ V z)
      let Z_z : Set (Euc N) := { x : Euc N | projHoriz hN x ∈ frontier (s5_gridCube (N := N) s z) ∧ |lastCoord hN x| ≤ ε_flat }
      have hZz_le : hausdorffEuc (N - 1) Z_z ≤ ENNReal.ofReal (s5_cCubeWall N * ε_flat * s ^ (N - 2)) :=
        s5_hausdorffEuc_cube_wall_le hN hs0 (le_of_lt hε0) z
      have hcl_proj : ∀ y ∈ closure (V z), projHoriz hN y ∈ closure (s5_gridCube (N := N) s z) := fun y hy =>
        closure_minimal (s := V z) (t := projHoriz hN ⁻¹' closure (s5_gridCube (N := N) s z))
          (fun w hw => subset_closure hw.2.1) (isClosed_closure.preimage hproj_cont) hy
      have hagree_off_Z : ∀ y ∈ (frontier (V z) ∩ Metric.ball (0 : Euc N) (7 / 16)) \ Z_z,
          ∃ r > 0, (Metric.ball y r ⊆ F_t ∧ Metric.ball y r ⊆ E_z) ∨
            (Disjoint (Metric.ball y r) F_t ∧ Disjoint (Metric.ball y r) E_z) := by
        intro y ⟨⟨hyfr, hyB⟩, hynotZ⟩
        have hgt_ε : ε_flat < |lastCoord hN y| := by
          by_contra hle; push Not at hle
          apply hynotZ
          refine ⟨⟨hcl_proj y hyfr.1, ?_⟩, hle⟩
          rw [(hgrid_open z).interior_eq]
          intro hmem_g
          exact hyfr.2 (by rw [(hV_open z).interior_eq]; exact ⟨hyB, hmem_g, by linarith⟩)
        have hy_in_Ez_ball : y ∈ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁) := by
          have hy_cl_g : projHoriz hN y ∈ closure (s5_gridCube (N := N) s z) := hcl_proj y hyfr.1
          have hy_cl_z : |lastCoord hN y| ≤ ρ₁ / 4 :=
            closure_minimal (fun w (hw : w ∈ V z) => le_of_lt hw.2.2) (isClosed_le hlast_cont.abs continuous_const) hyfr.1
          rw [Metric.mem_ball, dist_eq_norm]
          have hsq : ‖y - mkPairEuc hN (y_center z) 0‖ ^ 2 < ((7 / 16 : ℝ) * ρ₁) ^ 2 := by
            rw [s5_norm_sq_split hN]
            have hp : projHoriz hN (y - mkPairEuc hN (y_center z) 0) = projHoriz hN y - y_center z := by
              ext k; change y ⟨k.val, by omega⟩ - (mkPairEuc hN (y_center z) 0) ⟨k.val, by omega⟩ = _; simp [mkPairEuc, k.isLt, projHoriz]
            have hl : lastCoord hN (y - mkPairEuc hN (y_center z) 0) = lastCoord hN y := by
              change y ⟨N - 1, by omega⟩ - (mkPairEuc hN (y_center z) 0) ⟨N - 1, by omega⟩ = _; simp [mkPairEuc, lastCoord]
            rw [hp, hl]
            have h1 : ‖projHoriz hN y - y_center z‖ ≤ ρ₁ / 4 := by
              have hd := hcube_diam z (projHoriz hN y) (y_center z) hy_cl_g (subset_closure (hy_in_cube z))
              rw [dist_eq_norm] at hd; linarith
            have h1sq : ‖projHoriz hN y - y_center z‖ ^ 2 ≤ (ρ₁ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have h2sq : (lastCoord hN y) ^ 2 ≤ (ρ₁ / 4) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_cl_z 2
            nlinarith [sq_pos_of_pos hρ0]
          nlinarith [norm_nonneg (y - mkPairEuc hN (y_center z) 0)]
        rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans hε0 hgt_ε)) with hneg | hpos
        · rw [abs_of_neg hneg] at hgt_ε
          have hopen_n : IsOpen (Metric.ball (0 : Euc N) (7 / 16) ∩ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁) ∩
              { w | lastCoord hN w < -ε_flat }) :=
            (Metric.isOpen_ball.inter Metric.isOpen_ball).inter (isOpen_lt hlast_cont continuous_const)
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen_n y ⟨⟨hyB, hy_in_Ez_ball⟩, show lastCoord hN y < -ε_flat by linarith⟩
          exact ⟨r, hr, Or.inr ⟨Set.disjoint_left.mpr fun w hw => hFt_neg w (hrsub hw).1.1 (hrsub hw).2,
            Set.disjoint_left.mpr fun w hw => hEz_neg w (hrsub hw).1.2 (hrsub hw).2⟩⟩
        · rw [abs_of_pos hpos] at hgt_ε
          have hopen_p : IsOpen (Metric.ball (0 : Euc N) (7 / 16) ∩ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁) ∩
              { w | ε_flat < lastCoord hN w }) :=
            (Metric.isOpen_ball.inter Metric.isOpen_ball).inter (isOpen_lt continuous_const hlast_cont)
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen_p y ⟨⟨hyB, hy_in_Ez_ball⟩, hgt_ε⟩
          exact ⟨r, hr, Or.inl ⟨fun w hw => hFt_pos w (hrsub hw).1.1 (hrsub hw).2,
            fun w hw => hEz_pos w (hrsub hw).1.2 (hrsub hw).2⟩⟩
      have hglue_apply : ∀ (U : Set (Euc N)), IsOpen U → U ⊆ Metric.ball (0 : Euc N) (7 / 16) →
          perimeter F' U ≤ perimeter F_t (U \ closure (V z)) + perimeter E_z (U ∩ V z) +
            ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)) := by
        intro U hU hUsub
        have hFt_U : perimeter F_t U < ⊤ := lt_of_le_of_lt (perimeter_mono_open hFt_meas hU hUsub) hFt_per
        have hEz_UV : perimeter E_z (U ∩ V z) < ⊤ :=
          lt_of_le_of_lt (perimeter_mono_open hEz_meas (hU.inter (hV_open z)) (inter_subset_right.trans (hV_sub_ball z))) hEz_per
        have hglue := ext.afp00_perim_glue_open F_t E_z U (V z) Z_z hU (hV_open z) hFt_meas hEz_meas hFt_U hEz_UV (fun y hy => by
          obtain ⟨r, hr, hcase⟩ := hagree_off_Z y ⟨⟨hy.1.1, hUsub hy.1.2⟩, hy.2⟩
          refine ⟨r, hr, ?_⟩
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Set.inter_eq_right.mpr h1, Set.inter_eq_right.mpr h2]
          · rw [Set.disjoint_iff_inter_eq_empty.mp h1.symm, Set.disjoint_iff_inter_eq_empty.mp h2.symm])
        have hred_sub : reducedBoundary F_t ∩ frontier (V z) ∩ U ⊆ Z_z := fun y ⟨⟨hyR, hyfr⟩, hyU⟩ => by
          by_contra hnotZ
          obtain ⟨r, hr, hcase⟩ := hagree_off_Z y ⟨⟨hyfr, hUsub hyU⟩, hnotZ⟩
          exact s5_notMem_reducedBoundary_of_const_ball hN hr (hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hyR
        have h1 : hausdorffEuc (N - 1) (reducedBoundary F_t ∩ frontier (V z) ∩ U) ≤ ENNReal.ofReal (s5_cCubeWall N * ε_flat * s ^ (N - 2)) :=
          le_trans (measure_mono hred_sub) hZz_le
        have h2 : hausdorffEuc (N - 1) (Z_z ∩ frontier (V z) ∩ U) ≤ ENNReal.ofReal (s5_cCubeWall N * ε_flat * s ^ (N - 2)) :=
          le_trans (measure_mono fun _ h => h.1.1) hZz_le
        have hnn : 0 ≤ s5_cCubeWall N * ε_flat * s ^ (N - 2) := mul_nonneg (mul_nonneg (le_of_lt (s5_cCubeWall_pos hN)) (le_of_lt hε0)) (pow_nonneg (le_of_lt hs0) _)
        calc perimeter F' U
            ≤ perimeter F_t (U \ closure (V z)) + perimeter E_z (U ∩ V z) +
              (hausdorffEuc (N - 1) (reducedBoundary F_t ∩ frontier (V z) ∩ U) + hausdorffEuc (N - 1) (Z_z ∩ frontier (V z) ∩ U)) := by
              rw [← add_assoc]; exact hglue
          _ ≤ perimeter F_t (U \ closure (V z)) + perimeter E_z (U ∩ V z) +
              (ENNReal.ofReal (s5_cCubeWall N * ε_flat * s ^ (N - 2)) + ENNReal.ofReal (s5_cCubeWall N * ε_flat * s ^ (N - 2))) :=
              add_le_add le_rfl (add_le_add h1 h2)
          _ = perimeter F_t (U \ closure (V z)) + perimeter E_z (U ∩ V z) +
              ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)) := by
              rw [← ENNReal.ofReal_add hnn hnn]; congr 2; ring
      have hF'_meas : MeasurableSet F' := (hFt_meas.diff (hV_open z).measurableSet).union (hEz_meas.inter (hV_open z).measurableSet)
      have hF'_sub : F' ⊆ Metric.ball (0 : Euc N) (7 / 16) := union_subset (Set.sdiff_subset.trans hFt_sub) (inter_subset_right.trans fun _ h => h.1)
      have hF'_per : perimeter F' (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ := by
        have hg := hglue_apply (Metric.ball (0 : Euc N) (7 / 16)) Metric.isOpen_ball subset_rfl
        have h1 : perimeter F_t (Metric.ball (0 : Euc N) (7 / 16) \ closure (V z)) < ⊤ :=
          lt_of_le_of_lt (perimeter_mono_open hFt_meas (Metric.isOpen_ball.sdiff isClosed_closure) Set.sdiff_subset) hFt_per
        have h2 : perimeter E_z (Metric.ball (0 : Euc N) (7 / 16) ∩ V z) < ⊤ :=
          lt_of_le_of_lt (perimeter_mono_open hEz_meas (Metric.isOpen_ball.inter (hV_open z)) (inter_subset_right.trans (hV_sub_ball z))) hEz_per
        exact lt_of_le_of_lt hg (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1, h2⟩, ENNReal.ofReal_lt_top⟩)
      refine ⟨F', hF'_meas, hF'_sub, hF'_per, fun x hxB hxpos => ?_, fun x hxB hxneg hxF' => ?_, fun U hU hUK => ?_⟩
      · by_cases hxV : x ∈ V z
        · exact Or.inr ⟨hEz_pos x (hV_sub_ball z hxV) hxpos, hxV⟩
        · exact Or.inl ⟨hFt_pos x hxB hxpos, hxV⟩
      · rcases hxF' with ⟨hxFt, _⟩ | ⟨hxEz, hxV⟩
        · exact hFt_neg x hxB hxneg hxFt
        · exact hEz_neg x (hV_sub_ball z hxV) hxneg hxEz
      · have hg := hglue_apply U hU (hUK.trans Set.sdiff_subset)
        have hih := hFt_bound (U \ closure (V z)) (hU.sdiff isClosed_closure) (Set.sdiff_subset.trans hUK)
        have hEz_le : perimeter E_z (U ∩ V z) ≤ ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) := by
          have hsub_UV : U ∩ V z ⊆ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁) \ K := fun x ⟨hxU, hxV⟩ =>
            ⟨hV_sub_ball z hxV, (hUK hxU).2⟩
          exact le_trans (perimeter_mono_open hEz_meas (hU.inter (hV_open z)) hsub_UV) hEz_cost
        have hset_eq : (U \ closure (V z)) \ ⋃ z' ∈ t, closure (V z') = U \ ⋃ z' ∈ insert z t, closure (V z') := by
          ext x; simp [Set.mem_sdiff, mem_iUnion, Finset.mem_insert]; tauto
        rw [hset_eq] at hih
        rw [Finset.sum_insert hzt]
        calc perimeter F' U
            ≤ perimeter F_t (U \ closure (V z)) + perimeter E_z (U ∩ V z) + ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)) := hg
          _ ≤ (perimeter F₀ (U \ ⋃ z' ∈ insert z t, closure (V z')) +
                ∑ _z' ∈ t, (ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) + ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)))) +
              ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) + ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)) :=
              add_le_add (add_le_add hih hEz_le) le_rfl
          _ = _ := by ring
  exact hglue_ind GoodCubes Finset.Subset.rfl

/-- Helper: any point on `B_{7/16} ∩ {x_N = 0}` outside `⋃ z ∈ GoodCubes, closure (V z)`
has horizontal projection in `BadSlab2`. -/
private lemma s5_step4_uncovered_sub {N : ℕ} (hN : 2 ≤ N)
    {δ ρ₁ s : ℝ} (hρ0 : 0 < ρ₁) (hs0 : 0 < s) (hs_δ : s * Real.sqrt (N : ℝ) ≤ δ / 2)
    {K : Set (Euc N)} {BadSlab BadSlab2 : Set (Euc (N - 1))}
    (hBad_nbhd : ∀ y₁ y₂ : Euc (N - 1), y₁ ∈ BadSlab → dist y₁ y₂ < δ → y₂ ∈ BadSlab2)
    (hcube_diam : ∀ (z : Fin (N - 1) → ℤ) (w₁ w₂ : Euc (N - 1)),
      w₁ ∈ closure (s5_gridCube (N := N) s z) → w₂ ∈ closure (s5_gridCube (N := N) s z) →
      dist w₁ w₂ ≤ s * Real.sqrt (N : ℝ)) :
    let M_grid : ℕ := ⌈(1 : ℝ) / s⌉₊ + 1
    let GridAll : Finset (Fin (N - 1) → ℤ) := Fintype.piFinset fun _ : Fin (N - 1) => Finset.Icc (-(M_grid : ℤ)) (M_grid : ℤ)
    let GoodCubes := GridAll.filter fun z => (s5_gridCube (N := N) s z ∩ Metric.ball (0 : Euc (N - 1)) (7 / 16)).Nonempty ∧ Disjoint (s5_gridCube (N := N) s z) BadSlab
    let V : (Fin (N - 1) → ℤ) → Set (Euc N) := fun z =>
      { x ∈ Metric.ball (0 : Euc N) (7 / 16) | projHoriz hN x ∈ s5_gridCube (N := N) s z ∧ |lastCoord hN x| < ρ₁ / 4 }
    { x ∈ (Metric.ball (0 : Euc N) (7 / 16) \ K) \ ⋃ z ∈ GoodCubes, closure (V z) | lastCoord hN x = 0 } ⊆
      { x : Euc N | ‖projHoriz hN x‖ < 7 / 16 ∧ projHoriz hN x ∈ BadSlab2 ∧ lastCoord hN x = 0 } := by
  intro M_grid GridAll GoodCubes V
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  let y_center : (Fin (N - 1) → ℤ) → Euc (N - 1) := fun z =>
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j => ((z j : ℝ) + 1 / 2) * s
  rintro x ⟨⟨⟨hxB, _⟩, hxnotU⟩, hx0⟩
  have hx_norm : ‖projHoriz hN x‖ < 7 / 16 := by
    have h1 : ‖x‖ < 7 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hxB
    have hsq : ‖projHoriz hN x‖ ^ 2 = ‖x‖ ^ 2 := by rw [s5_norm_sq_split hN, hx0]; ring
    nlinarith [norm_nonneg (projHoriz hN x), norm_nonneg x]
  refine ⟨hx_norm, ?_, hx0⟩
  let zx : Fin (N - 1) → ℤ := fun j => ⌊projHoriz hN x j / s⌋
  have hzx_grid : zx ∈ GridAll := by
    rw [Fintype.mem_piFinset]; intro j
    rw [Finset.mem_Icc]
    have hcoord : |projHoriz hN x j| < 1 := by
      have hle : |projHoriz hN x j| ≤ ‖projHoriz hN x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (projHoriz hN x) j
      linarith
    have hdiv_ub : projHoriz hN x j / s ≤ (M_grid : ℝ) := by
      have h1 : projHoriz hN x j / s < 1 / s := (div_lt_div_iff_of_pos_right hs0).mpr (abs_lt.mp hcoord).2
      have h2 : 1 / s ≤ (⌈(1 : ℝ) / s⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [M_grid]; push_cast; linarith
    have hdiv_lb : -(M_grid : ℝ) ≤ projHoriz hN x j / s := by
      have h1 : -(1 / s) < projHoriz hN x j / s := by
        rw [← neg_div]; exact (div_lt_div_iff_of_pos_right hs0).mpr (abs_lt.mp hcoord).1
      have h2 : 1 / s ≤ (⌈(1 : ℝ) / s⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [M_grid]; push_cast; linarith
    exact ⟨Int.le_floor.mpr (by exact_mod_cast hdiv_lb), by
      have h1 : (⌊projHoriz hN x j / s⌋ : ℝ) ≤ (M_grid : ℝ) := le_trans (Int.floor_le _) hdiv_ub
      exact_mod_cast h1⟩
  have hx_cl_V : x ∈ closure (V zx) := by
    rw [Metric.mem_closure_iff]
    intro ε' hε'
    have hx_lt : ‖x‖ < 7 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hxB
    let lam := min (1 / 2 : ℝ) (min (ε' / (2 * (s * Real.sqrt (N : ℝ) + 1))) ((7 / 16 - ‖x‖) / (2 * (s * Real.sqrt (N : ℝ) + 1))))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hlam_lt1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y_w : Euc (N - 1) := (1 - lam) • projHoriz hN x + lam • y_center zx
    let w : Euc N := mkPairEuc hN y_w 0
    have hcl_zx : ∀ j : Fin (N - 1), (zx j : ℝ) * s ≤ projHoriz hN x j ∧ projHoriz hN x j ≤ ((zx j : ℝ) + 1) * s := fun j =>
      ⟨(le_div_iff₀ hs0).mp (Int.floor_le _), le_of_lt ((div_lt_iff₀ hs0).mp (Int.lt_floor_add_one _))⟩
    have hyw_in : y_w ∈ s5_gridCube (N := N) s zx := fun j => by
      change (zx j : ℝ) * s < (1 - lam) * projHoriz hN x j + lam * (((zx j : ℝ) + 1 / 2) * s) ∧
        (1 - lam) * projHoriz hN x j + lam * (((zx j : ℝ) + 1 / 2) * s) < ((zx j : ℝ) + 1) * s
      have h1 := hcl_zx j
      constructor <;> nlinarith
    have hdist_w : dist x w < min ε' (7 / 16 - ‖x‖) := by
      rw [dist_eq_norm]
      have hdiff : x - w = mkPairEuc hN (lam • (projHoriz hN x - y_center zx)) 0 := by
        rw [← s5_mkPair_eta hN (x - w)]
        have hp : projHoriz hN (x - w) = lam • (projHoriz hN x - y_center zx) := by
          ext k
          change projHoriz hN x k - (mkPairEuc hN y_w 0) ⟨k.val, by omega⟩ = (lam • (projHoriz hN x - y_center zx)) k
          have h1 := congr_fun (congrArg WithLp.ofLp (s5_mkPair_proj hN y_w 0)) k
          change (mkPairEuc hN y_w 0) ⟨k.val, by omega⟩ = y_w k at h1
          rw [h1]; dsimp only [y_w]
          change projHoriz hN x k - ((1 - lam) * projHoriz hN x k + lam * y_center zx k) = lam * (projHoriz hN x k - y_center zx k)
          ring
        have hl : lastCoord hN (x - w) = 0 := by
          change lastCoord hN x - lastCoord hN (mkPairEuc hN y_w 0) = 0
          rw [hx0, s5_mkPair_last, sub_self]
        rw [hp, hl]
      have hnorm_w : ‖x - w‖ = lam * ‖projHoriz hN x - y_center zx‖ := by
        rw [hdiff]
        have hsq : ‖mkPairEuc hN (lam • (projHoriz hN x - y_center zx)) 0‖ ^ 2 = (lam * ‖projHoriz hN x - y_center zx‖) ^ 2 := by
          rw [s5_norm_sq_split hN, s5_mkPair_proj, s5_mkPair_last, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]; ring
        nlinarith [norm_nonneg (mkPairEuc hN (lam • (projHoriz hN x - y_center zx)) 0),
          mul_nonneg (le_of_lt hlam_pos) (norm_nonneg (projHoriz hN x - y_center zx))]
      have hhd_le : ‖projHoriz hN x - y_center zx‖ ≤ s * Real.sqrt (N : ℝ) := by
        have hsq : ‖projHoriz hN x - y_center zx‖ ^ 2 ≤ (s * Real.sqrt (N : ℝ)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          calc ∑ j : Fin (N - 1), ‖(projHoriz hN x - y_center zx) j‖ ^ 2
              ≤ ∑ _j : Fin (N - 1), s ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                have h1 := hcl_zx j
                have habs : |projHoriz hN x j - ((zx j : ℝ) + 1 / 2) * s| ≤ s := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = ((N - 1 : ℕ) : ℝ) * s ^ 2 := by simp
            _ ≤ (N : ℝ) * s ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (sq_nonneg s)
            _ = s ^ 2 * (N : ℝ) := mul_comm _ _
        nlinarith [norm_nonneg (projHoriz hN x - y_center zx), mul_nonneg (le_of_lt hs0) (Real.sqrt_nonneg (N : ℝ))]
      rw [hnorm_w]
      have hden_pos : 0 < s * Real.sqrt (N : ℝ) + 1 := by positivity
      refine lt_min ?_ ?_
      · have hlam1 : lam ≤ ε' / (2 * (s * Real.sqrt (N : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        have h1 : lam * (s * Real.sqrt (N : ℝ) + 1) ≤ ε' / 2 := by
          have := mul_le_mul_of_nonneg_right hlam1 (le_of_lt hden_pos)
          have heq : ε' / (2 * (s * Real.sqrt (N : ℝ) + 1)) * (s * Real.sqrt (N : ℝ) + 1) = ε' / 2 := by field_simp [ne_of_gt hden_pos]
          linarith
        nlinarith
      · have hlam2 : lam ≤ (7 / 16 - ‖x‖) / (2 * (s * Real.sqrt (N : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have h1 : lam * (s * Real.sqrt (N : ℝ) + 1) ≤ (7 / 16 - ‖x‖) / 2 := by
          have := mul_le_mul_of_nonneg_right hlam2 (le_of_lt hden_pos)
          have heq : (7 / 16 - ‖x‖) / (2 * (s * Real.sqrt (N : ℝ) + 1)) * (s * Real.sqrt (N : ℝ) + 1) = (7 / 16 - ‖x‖) / 2 := by field_simp [ne_of_gt hden_pos]
          linarith
        nlinarith
    refine ⟨w, ⟨?_, by simp [w, s5_mkPair_proj, hyw_in], by simp [w, s5_mkPair_last]; positivity⟩, lt_of_lt_of_le hdist_w (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_zero_right]
    have htri := dist_triangle w x 0; rw [dist_zero_right, dist_zero_right, dist_comm w x] at htri
    linarith [lt_of_lt_of_le hdist_w (min_le_right _ _)]
  have hzx_not_good : zx ∉ GoodCubes := fun hg => hxnotU (Set.mem_iUnion₂.mpr ⟨zx, hg, hx_cl_V⟩)
  have hcl_g : projHoriz hN x ∈ closure (s5_gridCube (N := N) s zx) :=
    closure_minimal (s := V zx) (t := projHoriz hN ⁻¹' closure (s5_gridCube (N := N) s zx))
      (fun u hu => subset_closure hu.2.1) (isClosed_closure.preimage hproj_cont) hx_cl_V
  have hzx_meets_D : (s5_gridCube (N := N) s zx ∩ Metric.ball (0 : Euc (N - 1)) (7 / 16)).Nonempty := by
    obtain ⟨w, hw_g, hw_dist⟩ := Metric.mem_closure_iff.mp hcl_g (7 / 16 - ‖projHoriz hN x‖) (by linarith)
    refine ⟨w, hw_g, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have htri := dist_triangle w (projHoriz hN x) 0; rw [dist_zero_right, dist_zero_right, dist_comm w] at htri; linarith
  have hzx_meets_Bad : ¬ Disjoint (s5_gridCube (N := N) s zx) BadSlab := fun hdisj =>
    hzx_not_good (Finset.mem_filter.mpr ⟨hzx_grid, hzx_meets_D, hdisj⟩)
  rw [Set.not_disjoint_iff] at hzx_meets_Bad
  obtain ⟨w, hw_g, hw_bad⟩ := hzx_meets_Bad
  have hpos_sn : 0 < s * Real.sqrt (N : ℝ) := mul_pos hs0 (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N)))
  have hdist_wx : dist w (projHoriz hN x) < δ :=
    lt_of_le_of_lt (hcube_diam zx w (projHoriz hN x) (subset_closure hw_g) hcl_g) (by linarith)
  exact hBad_nbhd w (projHoriz hN x) hw_bad hdist_wx

/-- **Step 4 Local Glued Caccioppoli Set** in the rescaled unit ball `B_1`:
combines `prop_5_3_svd_hyperplane_bound`, `s5_step4_cube_apply` (using `theorem_4_1_local_sep` +
`s5_perimeter_lower_slab_complement`), and iterative `ext.afp00_perim_glue_open` over good grid cubes. -/
private lemma s5_step4_local_glued_set {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {δ c₁ ρ₁ s θ ε_flat η_flat ε₀ η₀ δ₀ L_a : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 32)
    (_hc₁_pos : 0 < c₁)
    (hc₁_le1 : c₁ ≤ 1 / (2 * Real.sqrt (unitBallVol N)))
    (hc₁_le2 : c₁ ≤ δ / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * unitBallVol N)))
    (hρ0 : 0 < ρ₁) (hρ1 : ρ₁ ≤ 1 / 4)
    (hLa_pos : 0 < L_a) (hρ_La : L_a * ρ₁ ≤ c₁ / 200)
    (hs0 : 0 < s) (hs_ρ : s * Real.sqrt (N : ℝ) ≤ ρ₁ / 4) (hs_δ : s * Real.sqrt (N : ℝ) ≤ δ / 2)
    (hθ0 : 0 < θ)
    (hε0 : 0 < ε_flat) (hε_40 : ε_flat < 1 / 40) (hε_le : ε_flat / ρ₁ ≤ ε₀)
    (hε_ρ : ε_flat < ρ₁ / 8)
    (hη_pos : 0 < η_flat)
    (hη_le : (5 * ((N - 1 : ℕ) : ℝ) * ε_flat + 2 * η_flat) / ρ₁ ^ (N - 1) ≤ η₀)
    (hsep_thm : ∀ (K' : Set (Euc N)) (v' : Euc N → Euc N) (a' : AffineMapN N) (ε₁ η₁ δ₁ : ℝ),
      0 < ε₁ → ε₁ ≤ ε₀ → 0 ≤ η₁ → η₁ ≤ η₀ → 0 ≤ δ₁ → δ₁ ≤ δ₀ →
      IsRelClosedIn K' (Metric.ball (0 : Euc N) 1) →
      (∀ x ∈ K', |lastCoord hN x| ≤ ε₁) →
      hausdorffEuc (N - 1) (K' ∩ Metric.ball (0 : Euc N) 1) ≤
        ENNReal.ofReal ((1 + η₁) * unitBallVol (N - 1)) →
      InLD v' (Metric.ball (0 : Euc N) 1 \ K') →
      a'.IsRigid → c₁ ≤ ‖a'.eval 0‖ →
      (∀ x ∈ Metric.ball (0 : Euc N) 1, ‖a'.eval x - a'.eval 0‖ ≤ c₁ / 200) →
      IntegrableOn (fun x => ‖v' x - a'.eval x‖ ^ 2)
        (Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x }) volume →
      IntegrableOn (fun x => ‖v' x‖ ^ 2)
        (Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) }) volume →
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 \ K',
        frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') x)) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x },
        ‖v' x - a'.eval x‖ ^ 2) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) },
        ‖v' x‖ ^ 2) ≤ δ₁ →
      ∃ E' : Set (Euc N),
        MeasurableSet E' ∧ perimeter E' (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε₁ < lastCoord hN x → x ∈ E') ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε₁ → x ∉ E') ∧
        perimeter E' (Metric.ball (0 : Euc N) (7 / 16) \ K') ≤ ENNReal.ofReal θ)
    {K P : Set (Euc N)} (hK_cl : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hK_slab : ∀ x ∈ K, |lastCoord hN x| ≤ ε_flat)
    (hK_area : hausdorffEuc (N - 1) (K ∩ Metric.ball (0 : Euc N) 1) ≤
      ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1)))
    (hP_meas : MeasurableSet P) (hP_per : perimeter P (Metric.ball (0 : Euc N) 1) < ⊤)
    (hP_pos : ∀ x ∈ Metric.ball (0 : Euc N) 1, 2 * ε_flat < lastCoord hN x → x ∈ P)
    (hP_neg : ∀ x ∈ Metric.ball (0 : Euc N) 1, lastCoord hN x < -(2 * ε_flat) → x ∉ P)
    (hP_lsc : ∀ z ∈ (Fintype.piFinset fun _ : Fin (N - 1) =>
        Finset.Icc (-((⌈(1 : ℝ) / s⌉₊ + 1 : ℕ) : ℤ)) ((⌈(1 : ℝ) / s⌉₊ + 1 : ℕ) : ℤ)),
      let y₀ : Euc (N - 1) := (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j => ((z j : ℝ) + 1 / 2) * s
      ‖y₀‖ ≤ 1 / 2 →
      hausdorffEuc (N - 1) (reducedBoundary P ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁)) ≤
        hausdorffEuc (N - 1) (K ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁)) +
          ENNReal.ofReal (η_flat * unitBallVol (N - 1)))
    {aPos : AffineMapN N} (ha_rig : aPos.IsRigid)
    (ha_A_le : frobNorm aPos.A ≤ L_a)
    (ha_norm : 1 ≤ Real.sqrt (unitBallVol N) * (frobNorm aPos.A + ‖aPos.b‖))
    {v : Euc N → Euc N} (hv_ld : InLD v (Metric.ball (0 : Euc N) 1 \ K))
    (hv_intp : IntegrableOn (fun x => ‖v x - aPos.eval x‖ ^ 2)
      (Metric.ball (0 : Euc N) (7 / 8) ∩ { x | 2 * ε_flat < lastCoord hN x }) volume)
    (hv_intn : IntegrableOn (fun x => ‖v x‖ ^ 2)
      (Metric.ball (0 : Euc N) (7 / 8) ∩ { x | lastCoord hN x < -(2 * ε_flat) }) volume)
    (hv_small : Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ x in Metric.ball (0 : Euc N) 1 \ K,
        frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) x)) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ x in Metric.ball (0 : Euc N) (7 / 8) ∩ { x | 2 * ε_flat < lastCoord hN x },
        ‖v x - aPos.eval x‖ ^ 2) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ x in Metric.ball (0 : Euc N) (7 / 8) ∩ { x | lastCoord hN x < -(2 * ε_flat) },
        ‖v x‖ ^ 2) ≤ δ₀) :
    let L_max : ℕ := (2 * (⌈(1 : ℝ) / s⌉₊ + 1) + 1) ^ (N - 1)
    ∃ E_loc : Set (Euc N),
      MeasurableSet E_loc ∧ E_loc ⊆ Metric.ball (0 : Euc N) (7 / 16) ∧
      perimeter E_loc (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
      (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε_flat < lastCoord hN x → x ∈ E_loc) ∧
      (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε_flat → x ∉ E_loc) ∧
      perimeter E_loc (Metric.ball (0 : Euc N) (7 / 16) \ K) ≤
        ENNReal.ofReal ((L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)) +
          s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) := by
  intro L_max
  have hωN_pos : 0 < unitBallVol N := s5_unitBallVol_pos N
  -- Step 1: SVD hyperplane bound gives BadSlab, BadSlab2
  obtain ⟨BadSlab, BadSlab2, hBad_lb, hBad_nbhd, hBad_H⟩ :
      ∃ BadSlab BadSlab2 : Set (Euc (N - 1)),
        (∀ y : Euc (N - 1), ‖y‖ ≤ 1 / 2 → y ∉ BadSlab → c₁ ≤ ‖aPos.eval (mkPairEuc hN y 0)‖) ∧
        (∀ y₁ y₂ : Euc (N - 1), y₁ ∈ BadSlab → dist y₁ y₂ < δ → y₂ ∈ BadSlab2) ∧
        hausdorffEuc (N - 1) { x : Euc N | ‖projHoriz hN x‖ < 7 / 16 ∧ projHoriz hN x ∈ BadSlab2 ∧ lastCoord hN x = 0 } ≤
          ENNReal.ofReal (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) := by
    rcases prop_5_3_svd_hyperplane_bound hN aPos ha_rig (unitBallVol N) hωN_pos ha_norm with
      ⟨_, hcase1⟩ | ⟨_, e, u, σ₁, he_norm, _, hσ₁_gt, hcase2⟩
    · refine ⟨∅, ∅, fun y hy _ => le_trans hc₁_le1 (by simpa [embedHoriz, mkPairEuc] using hcase1 y hy),
        fun _ _ h => False.elim h, ?_⟩
      have hemp : { x : Euc N | ‖projHoriz hN x‖ < 7 / 16 ∧ projHoriz hN x ∈ (∅ : Set (Euc (N - 1))) ∧ lastCoord hN x = 0 } = ∅ := by ext x; simp
      rw [hemp, measure_empty]; exact bot_le
    · let c₀ := inner ℝ aPos.b u / σ₁
      refine ⟨{ y | |inner ℝ y e + c₀| < δ }, { y | |inner ℝ y e + c₀| < 2 * δ }, ?_, ?_, ?_⟩
      · intro y _ hnot
        have hge : δ ≤ |inner ℝ y e + c₀| := not_lt.mp hnot
        have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
        have hσ_pos : 0 < σ₁ := lt_trans (by positivity) hσ₁_gt
        have h1 := hcase2 y
        have h2 : c₁ ≤ σ₁ * δ := by
          have h3 : δ / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * unitBallVol N)) =
              (1 / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * unitBallVol N))) * δ := by ring
          exact le_trans hc₁_le2 (by rw [h3]; exact mul_le_mul_of_nonneg_right (le_of_lt hσ₁_gt) (le_of_lt hδ0))
        have h3 : σ₁ * δ ≤ σ₁ * |inner ℝ y e + c₀| := mul_le_mul_of_nonneg_left hge (le_of_lt hσ_pos)
        exact le_trans h2 (le_trans h3 (by simpa [embedHoriz, mkPairEuc] using h1))
      · intro y₁ y₂ hy₁ hdist
        change |inner ℝ y₂ e + c₀| < 2 * δ
        have h1 : |inner ℝ y₁ e + c₀| < δ := hy₁
        have hdiff : |(inner ℝ y₂ e + c₀) - (inner ℝ y₁ e + c₀)| < δ := by
          have heq : (inner ℝ y₂ e + c₀) - (inner ℝ y₁ e + c₀) = inner ℝ (y₂ - y₁) e := by rw [inner_sub_left]; ring
          rw [heq]
          calc |inner ℝ (y₂ - y₁) e| ≤ ‖y₂ - y₁‖ * ‖e‖ := abs_real_inner_le_norm _ _
            _ = dist y₁ y₂ := by rw [he_norm, mul_one, ← dist_eq_norm, dist_comm]
            _ < δ := hdist
        have htri := abs_sub_abs_le_abs_sub (inner ℝ y₂ e + c₀) (inner ℝ y₁ e + c₀)
        linarith
      · exact s5_hausdorffEuc_slab_disk_le hN e he_norm c₀ (by norm_num) (by positivity)
  -- Step 2: Finite grid of cubes covering D_{7/16}
  let M_grid : ℕ := ⌈(1 : ℝ) / s⌉₊ + 1
  let GridAll : Finset (Fin (N - 1) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M_grid : ℤ)) (M_grid : ℤ)
  have hGrid_card : GridAll.card = L_max := by
    dsimp only [GridAll, L_max]
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  let GoodCubes : Finset (Fin (N - 1) → ℤ) :=
    GridAll.filter fun z => (s5_gridCube (N := N) s z ∩ Metric.ball (0 : Euc (N - 1)) (7 / 16)).Nonempty ∧
      Disjoint (s5_gridCube (N := N) s z) BadSlab
  have hGood_card : GoodCubes.card ≤ L_max := by rw [← hGrid_card]; exact Finset.card_filter_le _ _
  -- Center y_z and properties for every z ∈ GoodCubes
  let y_center : (Fin (N - 1) → ℤ) → Euc (N - 1) := fun z =>
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j => ((z j : ℝ) + 1 / 2) * s
  have hcube_diam : ∀ (z : Fin (N - 1) → ℤ) (w₁ w₂ : Euc (N - 1)),
      w₁ ∈ closure (s5_gridCube (N := N) s z) → w₂ ∈ closure (s5_gridCube (N := N) s z) →
      dist w₁ w₂ ≤ s * Real.sqrt (N : ℝ) := by
    intro z w₁ w₂ hw₁ hw₂
    have hcl_sub : closure (s5_gridCube (N := N) s z) ⊆
        { y : Euc (N - 1) | ∀ j : Fin (N - 1), (z j : ℝ) * s ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * s } := by
      refine closure_minimal (fun y hy j => ⟨le_of_lt (hy j).1, le_of_lt (hy j).2⟩) ?_
      have heq : { y : Euc (N - 1) | ∀ j : Fin (N - 1), (z j : ℝ) * s ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * s } =
          ⋂ j : Fin (N - 1), ({ y : Euc (N - 1) | (z j : ℝ) * s ≤ y j } ∩ { y : Euc (N - 1) | y j ≤ ((z j : ℝ) + 1) * s }) := by ext y; simp
      rw [heq]
      exact isClosed_iInter fun j =>
        (isClosed_le continuous_const (EuclideanSpace.proj j).continuous).inter
        (isClosed_le (EuclideanSpace.proj j).continuous continuous_const)
    have h1 := hcl_sub hw₁; have h2 := hcl_sub hw₂
    rw [dist_eq_norm]
    have hsq : ‖w₁ - w₂‖ ^ 2 ≤ (s * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      calc ∑ j : Fin (N - 1), ‖(w₁ - w₂) j‖ ^ 2
          ≤ ∑ _j : Fin (N - 1), s ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have habs : |w₁ j - w₂ j| ≤ s := abs_le.mpr ⟨by linarith [(h1 j).1, (h2 j).2], by linarith [(h1 j).2, (h2 j).1]⟩
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ((N - 1 : ℕ) : ℝ) * s ^ 2 := by simp
        _ ≤ (N : ℝ) * s ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (sq_nonneg s)
        _ = s ^ 2 * (N : ℝ) := mul_comm _ _
    nlinarith [norm_nonneg (w₁ - w₂), mul_nonneg (le_of_lt hs0) (Real.sqrt_nonneg (N : ℝ))]
  have hy_in_cube : ∀ z : Fin (N - 1) → ℤ, y_center z ∈ s5_gridCube (N := N) s z := fun z j => by
    change (z j : ℝ) * s < ((z j : ℝ) + 1 / 2) * s ∧ ((z j : ℝ) + 1 / 2) * s < ((z j : ℝ) + 1) * s
    constructor <;> nlinarith
  -- Step 3: For each z ∈ GoodCubes, apply s5_step4_cube_apply!
  have hEz : ∀ z ∈ GoodCubes, ∃ E : Set (Euc N),
      MeasurableSet E ∧ perimeter E (Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁)) < ⊤ ∧
      (∀ x ∈ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁), ε_flat < lastCoord hN x → x ∈ E) ∧
      (∀ x ∈ Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁), lastCoord hN x < -ε_flat → x ∉ E) ∧
      perimeter E (Metric.ball (mkPairEuc hN (y_center z) 0) ((7 / 16 : ℝ) * ρ₁) \ K) ≤ ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) := by
    intro z hz
    have hspec := (Finset.mem_filter.mp hz).2
    obtain ⟨w, hw_cube, hw_ball⟩ := hspec.1
    have hy_norm : ‖y_center z‖ ≤ 1 / 2 := by
      have hw_norm : ‖w‖ < 7 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      have hdist := hcube_diam z (y_center z) w (subset_closure (hy_in_cube z)) (subset_closure hw_cube)
      rw [dist_eq_norm] at hdist
      have h1 : ‖y_center z‖ ≤ ‖y_center z - w‖ + ‖w‖ := by
        calc ‖y_center z‖ = ‖(y_center z - w) + w‖ := by abel_nf
          _ ≤ ‖y_center z - w‖ + ‖w‖ := norm_add_le _ _
      linarith
    have hy_notBad : y_center z ∉ BadSlab := Set.disjoint_left.mp hspec.2 (hy_in_cube z)
    have ha_val : c₁ ≤ ‖aPos.eval (mkPairEuc hN (y_center z) 0)‖ := hBad_lb (y_center z) hy_norm hy_notBad
    have ha_osc : ∀ x ∈ Metric.ball (mkPairEuc hN (y_center z) 0) ρ₁,
        ‖aPos.eval x - aPos.eval (mkPairEuc hN (y_center z) 0)‖ ≤ c₁ / 200 := fun x hx => by
      have hdiff : aPos.eval x - aPos.eval (mkPairEuc hN (y_center z) 0) =
          matMulEuc aPos.A (x - mkPairEuc hN (y_center z) 0) := by
        ext i; simp only [AffineMapN.eval, matMulEuc_apply, PiLp.add_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hdiff]
      have hx_dist : ‖x - mkPairEuc hN (y_center z) 0‖ < ρ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      calc ‖matMulEuc aPos.A (x - mkPairEuc hN (y_center z) 0)‖
          ≤ frobNorm aPos.A * ‖x - mkPairEuc hN (y_center z) 0‖ := s5_matMulEuc_norm_le _ _
        _ ≤ L_a * ρ₁ := mul_le_mul ha_A_le (le_of_lt hx_dist) (norm_nonneg _) (le_of_lt hLa_pos)
        _ ≤ c₁ / 200 := hρ_La
    exact s5_step4_cube_apply hN ext hε0 hε_le hε_40 hη_pos hρ0 hρ1 hη_le hsep_thm
      hK_cl hK_slab hK_area hP_meas hP_per hP_pos hP_neg hy_norm (hP_lsc z (Finset.mem_filter.mp hz).1 hy_norm)
      ha_rig ha_val ha_osc hv_ld hv_intp hv_intn hv_small
  -- Step 4: Iterative gluing of V z := {x ∈ B_{7/16} | projHoriz x ∈ gridCube s z ∧ |z| < ρ₁/4} onto F₀!
  have hproj_cont : Continuous (projHoriz hN) :=
    (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.val, by omega⟩ : Fin N)).continuous)
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  let F₀ : Set (Euc N) := { x ∈ Metric.ball (0 : Euc N) (7 / 16) | 0 < lastCoord hN x }
  have hF₀_open : IsOpen F₀ := Metric.isOpen_ball.inter (isOpen_lt continuous_const hlast_cont)
  have hF₀_per_le : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) (7 / 16) →
      perimeter F₀ U ≤ hausdorffEuc (N - 1) { x ∈ U | lastCoord hN x = 0 } := by
    intro U hU hUsub
    have hess : essentialBoundary F₀ ∩ U ⊆ { x ∈ U | lastCoord hN x = 0 } := by
      rintro x ⟨hxess, hxU⟩
      refine ⟨hxU, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hU.inter (isOpen_lt hlast_cont continuous_const)) x ⟨hxU, hneg⟩
        apply hxess.1
        have h0 : ∀ᶠ t in 𝓝[>] 0, (volume (F₀ ∩ Metric.ball x t)).toReal / (volume (Metric.ball x t)).toReal = 0 := by
          filter_upwards [eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hr) fun t ht _ => ht)] with t ht
          have hemp : F₀ ∩ Metric.ball x t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwF, hwB⟩ => by
            have h1 : lastCoord hN w < 0 := (hrsub (Metric.ball_subset_ball (le_of_lt ht) hwB)).2
            have h2 : 0 < lastCoord hN w := hwF.2
            linarith
          simp [hemp]
        exact tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm)
      · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hU.inter (isOpen_lt continuous_const hlast_cont)) x ⟨hxU, hpos⟩
        apply hxess.2
        have h0 : ∀ᶠ t in 𝓝[>] 0, (volume (F₀ᶜ ∩ Metric.ball x t)).toReal / (volume (Metric.ball x t)).toReal = 0 := by
          filter_upwards [eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hr) fun t ht _ => ht)] with t ht
          have hemp : F₀ᶜ ∩ Metric.ball x t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwF, hwB⟩ =>
            hwF ⟨hUsub (hrsub (Metric.ball_subset_ball (le_of_lt ht) hwB)).1, (hrsub (Metric.ball_subset_ball (le_of_lt ht) hwB)).2⟩
          simp [hemp]
        exact tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm)
    have hhp_fin : hausdorffEuc (N - 1) { x ∈ U | lastCoord hN x = 0 } < ⊤ := by
      let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
      have hsub : { x ∈ U | lastCoord hN x = 0 } ⊆ hyperplane (0 : Euc N) e_last ∩ Metric.ball (0 : Euc N) (7 / 16) :=
        fun x ⟨hxU, h0⟩ => ⟨by change inner ℝ (x - 0) e_last = 0; rw [sub_zero, s5_inner_eN]; exact h0, hUsub hxU⟩
      calc hausdorffEuc (N - 1) { x ∈ U | lastCoord hN x = 0 }
          ≤ hausdorffEuc (N - 1) (hyperplane (0 : Euc N) e_last ∩ Metric.ball (0 : Euc N) (7 / 16)) := measure_mono hsub
        _ = ENNReal.ofReal (unitBallVol (N - 1) * (7 / 16 : ℝ) ^ (N - 1)) :=
            (ext.afp00_hausdorff_disk_sphere 0 e_last (7 / 16) (by norm_num) (by rw [Metric.mem_sphere, dist_zero_right]; exact s5_eN_norm hN)).1
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hfed := ext.afp00_federer_perim F₀ U hU hF₀_open.measurableSet (lt_of_le_of_lt (measure_mono hess) hhp_fin)
    rw [hfed.1]
    have hred_sub : reducedBoundary F₀ ∩ U ⊆ { x ∈ U | lastCoord hN x = 0 } := fun x ⟨hxR, hxU⟩ => by
      by_contra hne
      have hne0 : lastCoord hN x ≠ 0 := fun h0 => hne ⟨hxU, h0⟩
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hU.inter (isOpen_lt hlast_cont continuous_const)) x ⟨hxU, hneg⟩
        exact s5_notMem_reducedBoundary_of_const_ball hN hr (Or.inr (Set.disjoint_left.mpr fun w hwB hwF => by
          have h1 : lastCoord hN w < 0 := (hrsub hwB).2
          have h2 : 0 < lastCoord hN w := hwF.2
          linarith)) hxR
      · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hU.inter (isOpen_lt continuous_const hlast_cont)) x ⟨hxU, hpos⟩
        exact s5_notMem_reducedBoundary_of_const_ball hN hr (Or.inl fun w hwB =>
          show w ∈ F₀ from ⟨hUsub (hrsub hwB).1, (hrsub hwB).2⟩) hxR
    exact measure_mono hred_sub
  have hF₀_per_fin : perimeter F₀ (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ := by
    refine lt_of_le_of_lt (hF₀_per_le _ Metric.isOpen_ball subset_rfl) ?_
    let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    have hsub : { x ∈ Metric.ball (0 : Euc N) (7 / 16) | lastCoord hN x = 0 } ⊆
        hyperplane (0 : Euc N) e_last ∩ Metric.ball (0 : Euc N) (7 / 16) :=
      fun x ⟨hxB, h0⟩ => ⟨by change inner ℝ (x - 0) e_last = 0; rw [sub_zero, s5_inner_eN]; exact h0, hxB⟩
    calc hausdorffEuc (N - 1) _ ≤ hausdorffEuc (N - 1) (hyperplane (0 : Euc N) e_last ∩ Metric.ball (0 : Euc N) (7 / 16)) := measure_mono hsub
      _ = ENNReal.ofReal (unitBallVol (N - 1) * (7 / 16 : ℝ) ^ (N - 1)) :=
          (ext.afp00_hausdorff_disk_sphere 0 e_last (7 / 16) (by norm_num) (by rw [Metric.mem_sphere, dist_zero_right]; exact s5_eN_norm hN)).1
      _ < ⊤ := ENNReal.ofReal_lt_top
  let V : (Fin (N - 1) → ℤ) → Set (Euc N) := fun z =>
    { x ∈ Metric.ball (0 : Euc N) (7 / 16) | projHoriz hN x ∈ s5_gridCube (N := N) s z ∧ |lastCoord hN x| < ρ₁ / 4 }
  have hGood_norm : ∀ z ∈ GoodCubes, ‖y_center z‖ ≤ 1 / 2 := fun z hz => by
    have hspec := (Finset.mem_filter.mp hz).2
    obtain ⟨w, hw_c, hw_b⟩ := hspec.1
    have hw_n : ‖w‖ < 7 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hw_b
    have hd := hcube_diam z (y_center z) w (subset_closure (hy_in_cube z)) (subset_closure hw_c)
    rw [dist_eq_norm] at hd
    calc ‖y_center z‖ = ‖(y_center z - w) + w‖ := by abel_nf
      _ ≤ ‖y_center z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 / 2 := by linarith
  have hB716K_open : IsOpen (Metric.ball (0 : Euc N) (7 / 16) \ K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    have heq : Metric.ball (0 : Euc N) (7 / 16) \ K = Metric.ball (0 : Euc N) (7 / 16) \ F := by
      ext x; simp only [Set.mem_sdiff, hKF, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hF => h2 ⟨hF, Metric.ball_subset_ball (by norm_num) h1⟩⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun hK => h2 hK.1⟩⟩
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  obtain ⟨E_loc, hEl_meas, hEl_sub, hEl_per, hEl_pos, hEl_neg, hEl_bound⟩ :=
    s5_step4_glue_cubes hN ext hρ0 hρ1 hs0 hs_ρ hθ0 hε0 hε_ρ hK_cl GoodCubes y_center (fun _ => rfl)
      hy_in_cube hcube_diam hGood_norm hEz rfl hF₀_open hF₀_per_fin
  refine ⟨E_loc, hEl_meas, hEl_sub, hEl_per, hEl_pos, hEl_neg, ?_⟩
  have h1 := hEl_bound (Metric.ball (0 : Euc N) (7 / 16) \ K) hB716K_open subset_rfl
  -- Bound uncovered perimeter F₀ on (B_{7/16} \ K) \ ⋃_{z ∈ GoodCubes} closure (V z) by BadSlab2!
  have huncov_open : IsOpen ((Metric.ball (0 : Euc N) (7 / 16) \ K) \ ⋃ z ∈ GoodCubes, closure (V z)) :=
    hB716K_open.sdiff (Set.Finite.isClosed_biUnion GoodCubes.finite_toSet fun _ _ => isClosed_closure)
  have huncov_sub : { x ∈ (Metric.ball (0 : Euc N) (7 / 16) \ K) \ ⋃ z ∈ GoodCubes, closure (V z) | lastCoord hN x = 0 } ⊆
      { x : Euc N | ‖projHoriz hN x‖ < 7 / 16 ∧ projHoriz hN x ∈ BadSlab2 ∧ lastCoord hN x = 0 } :=
    s5_step4_uncovered_sub hN hρ0 hs0 hs_δ hBad_nbhd hcube_diam
  have huncov_per : perimeter F₀ ((Metric.ball (0 : Euc N) (7 / 16) \ K) \ ⋃ z ∈ GoodCubes, closure (V z)) ≤
      ENNReal.ofReal (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) :=
    le_trans (hF₀_per_le _ huncov_open (Set.sdiff_subset.trans Set.sdiff_subset))
      (le_trans (measure_mono huncov_sub) hBad_H)
  have hnn1 : 0 ≤ θ * ρ₁ ^ (N - 1) := by positivity
  have hnn2 : 0 ≤ 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (s5_cCubeWall_pos hN))) (le_of_lt hε0)) (pow_nonneg (le_of_lt hs0) _)
  have hnn3 : 0 ≤ s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) :=
    mul_nonneg (mul_nonneg (le_of_lt (s5_cSlab_pos hN)) (pow_nonneg (by norm_num) _)) (by positivity)
  have hsum_le : ∑ _z ∈ GoodCubes, (ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) + ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) ≤
      ENNReal.ofReal ((L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hGood_card) (add_nonneg hnn1 hnn2))
  calc perimeter E_loc (Metric.ball (0 : Euc N) (7 / 16) \ K)
      ≤ ENNReal.ofReal (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) +
          ∑ _z ∈ GoodCubes, (ENNReal.ofReal (θ * ρ₁ ^ (N - 1)) + ENNReal.ofReal (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) :=
        le_trans h1 (add_le_add huncov_per le_rfl)
    _ ≤ ENNReal.ofReal ((L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) +
          ENNReal.ofReal (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) := by
        rw [add_comm]; exact add_le_add hsum_le le_rfl
    _ = ENNReal.ofReal ((L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)) +
          s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hnn1 hnn2)) hnn3]

/-- **Step 5 Global Gluing**: glues finitely many local Caccioppoli sets `E x ⊆ B(x, (7/16) rad x)`
onto `P_pos` across pairwise disjoint closed balls `closedBall x ((7/16) rad x) ⊆ B_1 \ (D^+_{1/8} ∪ D^-_{1/8})`,
bounding the total perimeter on `B_1 \ K` via `ext.afp00_perim_glue_open` and `s5_hausdorffEuc_sphere_belt_le`. -/
private lemma s5_step5_global_glue {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {P_pos K : Set (Euc N)} (hP_meas : MeasurableSet P_pos)
    (hP_sub : P_pos ⊆ Metric.ball (0 : Euc N) 1) (hP_per : perimeter P_pos (Metric.ball (0 : Euc N) 1) < ⊤)
    (hK_cl : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hP_dp : polarCapPos (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ⊆ P_pos)
    (hP_dm : Disjoint (polarCapNeg (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))) P_pos)
    (S : Finset (Euc N)) (rad : Euc N → ℝ) (ν : Euc N → Euc N) (E : Euc N → Set (Euc N))
    {ε_flat : ℝ} (hε0 : 0 < ε_flat) (hε_sm : 2 * ε_flat ≤ (7 / 16 : ℝ) / 2)
    (hS_disj : (S : Set (Euc N)).PairwiseDisjoint (fun x => Metric.closedBall x ((7 / 16 : ℝ) * rad x)))
    (hS_prop : ∀ x ∈ S, 0 < rad x ∧ ‖ν x‖ = 1 ∧
      Metric.closedBall x ((7 / 16 : ℝ) * rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧
      Disjoint (Metric.closedBall x ((7 / 16 : ℝ) * rad x))
        (polarCapPos (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))) ∧
      Disjoint (Metric.closedBall x ((7 / 16 : ℝ) * rad x))
        (polarCapNeg (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))) ∧
      MeasurableSet (E x) ∧ E x ⊆ Metric.ball x ((7 / 16 : ℝ) * rad x) ∧
      perimeter (E x) (Metric.ball x ((7 / 16 : ℝ) * rad x)) < ⊤ ∧
      (∀ y ∈ Metric.ball x ((7 / 8 : ℝ) * rad x), 2 * ε_flat * rad x < inner ℝ (y - x) (ν x) → y ∈ P_pos) ∧
      (∀ y ∈ Metric.ball x ((7 / 8 : ℝ) * rad x), inner ℝ (y - x) (ν x) < -(2 * ε_flat * rad x) → y ∉ P_pos) ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), ε_flat * rad x < inner ℝ (y - x) (ν x) → y ∈ E x) ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), inner ℝ (y - x) (ν x) < -(ε_flat * rad x) → y ∉ E x)) :
    ∃ Q : Set (Euc N),
      MeasurableSet Q ∧ Q ⊆ Metric.ball (0 : Euc N) 1 ∧
      perimeter Q (Metric.ball (0 : Euc N) 1) < ⊤ ∧
      polarCapPos (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ⊆ Q ∧
      Disjoint (polarCapNeg (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))) Q ∧
      perimeter Q (Metric.ball (0 : Euc N) 1 \ K) ≤
        hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) \ ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)) +
        ∑ x ∈ S, (perimeter (E x) (Metric.ball x ((7 / 16 : ℝ) * rad x) \ K) +
          ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2))) := by
  have hper_mono : ∀ (Q W₁ W₂ : Set (Euc N)), MeasurableSet Q → IsOpen W₁ → IsOpen W₂ → W₁ ⊆ W₂ →
      perimeter Q W₁ ≤ perimeter Q W₂ := fun Q W₁ W₂ hQm hW₁ hW₂ hW => by
    unfold perimeter
    refine iSup_le fun φ => iSup_le fun hφ => ?_
    have hφ2 : IsUnitDivTest W₂ φ := ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hW, hφ.2.2.2⟩
    refine le_iSup₂_of_le φ hφ2 ?_
    have heq : (∫ x in Q ∩ W₁, divVec φ x) = ∫ x in Q ∩ W₂, divVec φ x := by
      rw [← integral_indicator (hQm.inter hW₁.measurableSet), ← integral_indicator (hQm.inter hW₂.measurableSet)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Q ∩ W₁
      · have hx2 : x ∈ Q ∩ W₂ := ⟨hx.1, hW hx.2⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx2]
      · simp only [Set.indicator_of_notMem hx]
        by_cases hx2 : x ∈ Q ∩ W₂
        · rw [Set.indicator_of_mem hx2]
          have hnotts : x ∉ tsupport φ := fun h => hx ⟨hx2.1, hφ.2.2.1 h⟩
          have h0 : fderiv ℝ φ x = 0 := by rw [(notMem_tsupport_iff_eventuallyEq.mp hnotts).fderiv_eq]; simp
          unfold divVec; simp [h0]
        · simp [Set.indicator_of_notMem hx2]
    rw [heq]
  have hB1K_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    have heq : Metric.ball (0 : Euc N) 1 \ K = Metric.ball (0 : Euc N) 1 \ F := by ext x; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have hind : ∀ t : Finset (Euc N), t ⊆ S →
      ∃ Q_t : Set (Euc N),
        MeasurableSet Q_t ∧ Q_t ⊆ Metric.ball (0 : Euc N) 1 ∧
        perimeter Q_t (Metric.ball (0 : Euc N) 1) < ⊤ ∧
        polarCapPos (0 : Euc N) 1 (1 / 8) e_last ⊆ Q_t ∧
        Disjoint (polarCapNeg (0 : Euc N) 1 (1 / 8) e_last) Q_t ∧
        (∀ y ∈ Metric.ball (0 : Euc N) 1 \ ⋃ x ∈ t, Metric.closedBall x ((7 / 16 : ℝ) * rad x), y ∈ Q_t ↔ y ∈ P_pos) ∧
        ∀ (U : Set (Euc N)), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 \ K →
          perimeter Q_t U ≤ perimeter P_pos (U \ ⋃ x ∈ t, Metric.closedBall x ((7 / 16 : ℝ) * rad x)) +
            ∑ x ∈ t, (perimeter (E x) (Metric.ball x ((7 / 16 : ℝ) * rad x) \ K) +
              ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2))) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨P_pos, hP_meas, hP_sub, hP_per, hP_dp, hP_dm, fun _ _ => Iff.rfl, fun U _ _ => ?_⟩
      simp
    | @insert x t hxt ih =>
      intro hsub
      obtain ⟨Q_t, hQt_meas, hQt_sub, hQt_per, hQt_dp, hQt_dm, hQt_eq, hQt_bound⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert x t) hsub)
      have hxS := hS_prop x (hsub (Finset.mem_insert_self x t))
      let B_x := Metric.ball x ((7 / 16 : ℝ) * rad x)
      let Z_x := { y ∈ Metric.sphere x ((7 / 16 : ℝ) * rad x) | |inner ℝ (y - x) (ν x)| ≤ 2 * ε_flat * rad x }
      have hZx_le : hausdorffEuc (N - 1) Z_x ≤ ENNReal.ofReal (s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) :=
        s5_hausdorffEuc_sphere_belt_le hN x (ν x) hxS.2.1 (by have := hxS.1; positivity) (by have := hxS.1; positivity) (by nlinarith [hxS.1])
      -- Wait: E x is only defined INSIDE B_x, whereas afp00_perim_glue_open needs Q_t ∩ B(y, r) = E_ext ∩ B(y, r) across sphere!
      -- Define E_ext := (E x ∩ B_x) ∪ ({y | 0 < ⟪y - x, ν x⟫} \ B_x)! Then E_ext ∩ B_x = E x (since E x ⊆ B_x)
      -- AND on B(x, (7/8) rad x) ∩ {|⟪y-x, ν x⟫| > 2 ε_flat rad x}, E_ext agrees with P_pos AND Q_t!
      let E_ext : Set (Euc N) := E x ∪ ({ y : Euc N | 0 < inner ℝ (y - x) (ν x) } \ B_x)
      have hEext_meas : MeasurableSet E_ext :=
        hxS.2.2.2.2.2.1.union ((isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet.diff measurableSet_ball)
      have hEext_eq_Bx : E_ext ∩ B_x = E x := by
        ext y; simp only [E_ext, mem_inter_iff, mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨hE | ⟨_, hnB⟩, hB⟩
          · exact hE
          · exact absurd hB hnB
        · intro hE; exact ⟨Or.inl hE, hxS.2.2.2.2.2.2.1 hE⟩
      -- Wait: Q_t agrees with P_pos in a neighborhood of sphere x ((7/16) rad x) since closedBall x is disjoint from ⋃ y ∈ t, closedBall y!
      have hdisj_t : Disjoint (Metric.closedBall x ((7 / 16 : ℝ) * rad x)) (⋃ y ∈ t, Metric.closedBall y ((7 / 16 : ℝ) * rad y)) :=
        Set.disjoint_iUnion₂_right.mpr fun y hy =>
          hS_disj (hsub (Finset.mem_insert_self x t)) (hsub (Finset.mem_insert_of_mem hy)) (fun heq => hxt (heq ▸ hy))
      have hW_open : IsOpen (Metric.ball (0 : Euc N) 1 \ ⋃ y ∈ t, Metric.closedBall y ((7 / 16 : ℝ) * rad y)) :=
        Metric.isOpen_ball.sdiff (Set.Finite.isClosed_biUnion t.finite_toSet fun _ _ => Metric.isClosed_closedBall)
      have hagree_off_Z : ∀ y ∈ (frontier B_x ∩ Metric.ball (0 : Euc N) 1) \ Z_x,
          ∃ r > 0, (Metric.ball y r ⊆ Q_t ∧ Metric.ball y r ⊆ E_ext) ∨
            (Disjoint (Metric.ball y r) Q_t ∧ Disjoint (Metric.ball y r) E_ext) := by
        intro y ⟨⟨hyfr, hyB1⟩, hynotZ⟩
        have hysph : y ∈ Metric.sphere x ((7 / 16 : ℝ) * rad x) := by
          have h1 : frontier B_x ⊆ Metric.sphere x ((7 / 16 : ℝ) * rad x) := by
            rw [frontier, closure_ball x (ne_of_gt (by have := hxS.1; positivity)), Metric.isOpen_ball.interior_eq]
            intro z ⟨h1, h2⟩; rw [Metric.mem_closedBall] at h1; rw [Metric.mem_ball, not_lt] at h2; exact le_antisymm h1 h2
          exact h1 hyfr
        have hgt : 2 * ε_flat * rad x < |inner ℝ (y - x) (ν x)| := by
          by_contra hle; push Not at hle; exact hynotZ ⟨hysph, hle⟩
        have hy_B78 : y ∈ Metric.ball x ((7 / 8 : ℝ) * rad x) := by
          rw [Metric.mem_sphere] at hysph; rw [Metric.mem_ball]; linarith [hxS.1]
        have hy_W : y ∈ Metric.ball (0 : Euc N) 1 \ ⋃ z ∈ t, Metric.closedBall z ((7 / 16 : ℝ) * rad z) :=
          ⟨hyB1, Set.disjoint_left.mp hdisj_t (Metric.sphere_subset_closedBall hysph)⟩
        have hdot_cont : Continuous (fun z : Euc N => inner ℝ (z - x) (ν x)) :=
          (continuous_id.sub continuous_const).inner continuous_const
        rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans (by have := hxS.1; positivity) hgt)) with hneg | hpos
        · rw [abs_of_neg hneg] at hgt
          have hop : IsOpen ((Metric.ball (0 : Euc N) 1 \ ⋃ y ∈ t, Metric.closedBall y ((7 / 16 : ℝ) * rad y)) ∩
              Metric.ball x ((7 / 8 : ℝ) * rad x) ∩ { z : Euc N | inner ℝ (z - x) (ν x) < -(2 * ε_flat * rad x) }) :=
            (hW_open.inter Metric.isOpen_ball).inter (isOpen_lt hdot_cont continuous_const)
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hop y ⟨⟨hy_W, hy_B78⟩, show inner ℝ (y - x) (ν x) < -(2 * ε_flat * rad x) by linarith⟩
          refine ⟨r, hr, Or.inr ⟨Set.disjoint_left.mpr fun z hz hQt => ?_, Set.disjoint_left.mpr fun z hz hEe => ?_⟩⟩
          · exact hxS.2.2.2.2.2.2.2.2.2.1 z (hrsub hz).1.2 (hrsub hz).2 ((hQt_eq z (hrsub hz).1.1).mp hQt)
          · have hlt_z : inner ℝ (z - x) (ν x) < -(2 * ε_flat * rad x) := (hrsub hz).2
            rcases hEe with hEx | ⟨hpos_z, _⟩
            · exact hxS.2.2.2.2.2.2.2.2.2.2.2 z (hxS.2.2.2.2.2.2.1 hEx) (by linarith [mul_pos hε0 hxS.1]) hEx
            · have hpz : 0 < inner ℝ (z - x) (ν x) := hpos_z; linarith [mul_pos hε0 hxS.1]
        · rw [abs_of_pos hpos] at hgt
          have hop : IsOpen ((Metric.ball (0 : Euc N) 1 \ ⋃ y ∈ t, Metric.closedBall y ((7 / 16 : ℝ) * rad y)) ∩
              Metric.ball x ((7 / 8 : ℝ) * rad x) ∩ { z : Euc N | 2 * ε_flat * rad x < inner ℝ (z - x) (ν x) }) :=
            (hW_open.inter Metric.isOpen_ball).inter (isOpen_lt continuous_const hdot_cont)
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hop y ⟨⟨hy_W, hy_B78⟩, hgt⟩
          refine ⟨r, hr, Or.inl ⟨fun z hz => (hQt_eq z (hrsub hz).1.1).mpr (hxS.2.2.2.2.2.2.2.2.1 z (hrsub hz).1.2 (hrsub hz).2), fun z hz => ?_⟩⟩
          have hgt_z : 2 * ε_flat * rad x < inner ℝ (z - x) (ν x) := (hrsub hz).2
          by_cases hzB : z ∈ B_x
          · exact Or.inl (hxS.2.2.2.2.2.2.2.2.2.2.1 z hzB (by linarith [mul_pos hε0 hxS.1]))
          · exact Or.inr ⟨show 0 < inner ℝ (z - x) (ν x) by linarith [mul_pos hε0 hxS.1], hzB⟩
      let Q' := (Q_t \ B_x) ∪ (E_ext ∩ B_x)
      have hEext_per_congr : ∀ U : Set (Euc N), IsOpen U → perimeter E_ext (U ∩ B_x) = perimeter (E x) (U ∩ B_x) := fun U _ => by
        unfold perimeter
        congr 1; ext φ; congr 1; ext hφ; congr 1
        have heq : E_ext ∩ (U ∩ B_x) = E x ∩ (U ∩ B_x) := by
          ext y; simp only [E_ext, mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
        rw [heq]
      have hglue_apply : ∀ (U : Set (Euc N)), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
          perimeter Q' U ≤ perimeter Q_t (U \ closure B_x) + perimeter (E x) (U ∩ B_x) +
            ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) := by
        intro U hU hUsub
        have hQt_U : perimeter Q_t U < ⊤ := lt_of_le_of_lt (hper_mono Q_t U _ hQt_meas hU Metric.isOpen_ball hUsub) hQt_per
        have hEext_UV : perimeter E_ext (U ∩ B_x) < ⊤ := by
          rw [hEext_per_congr U hU]
          exact lt_of_le_of_lt (hper_mono (E x) _ _ hxS.2.2.2.2.2.1 (hU.inter Metric.isOpen_ball) Metric.isOpen_ball inter_subset_right) hxS.2.2.2.2.2.2.2.1
        have hglue := ext.afp00_perim_glue_open Q_t E_ext U B_x Z_x hU Metric.isOpen_ball hQt_meas hEext_meas hQt_U hEext_UV (fun y hy => by
          obtain ⟨r, hr, hcase⟩ := hagree_off_Z y ⟨⟨hy.1.1, hUsub hy.1.2⟩, hy.2⟩
          refine ⟨r, hr, ?_⟩
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Set.inter_eq_right.mpr h1, Set.inter_eq_right.mpr h2]
          · rw [Set.disjoint_iff_inter_eq_empty.mp h1.symm, Set.disjoint_iff_inter_eq_empty.mp h2.symm])
        rw [hEext_per_congr U hU] at hglue
        have hred_sub : reducedBoundary Q_t ∩ frontier B_x ∩ U ⊆ Z_x := fun y ⟨⟨hyR, hyfr⟩, hyU⟩ => by
          by_contra hnotZ
          obtain ⟨r, hr, hcase⟩ := hagree_off_Z y ⟨⟨hyfr, hUsub hyU⟩, hnotZ⟩
          exact s5_notMem_reducedBoundary_of_const_ball hN hr (hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hyR
        have h1 : hausdorffEuc (N - 1) (reducedBoundary Q_t ∩ frontier B_x ∩ U) ≤
            ENNReal.ofReal (s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) :=
          le_trans (measure_mono hred_sub) hZx_le
        have h2 : hausdorffEuc (N - 1) (Z_x ∩ frontier B_x ∩ U) ≤
            ENNReal.ofReal (s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) :=
          le_trans (measure_mono fun _ h => h.1.1) hZx_le
        have hnn : 0 ≤ s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2) :=
          mul_nonneg (mul_nonneg (le_of_lt (s5_cBelt_pos hN)) (by have := hxS.1; positivity)) (by have := hxS.1; positivity)
        calc perimeter Q' U
            ≤ perimeter Q_t (U \ closure B_x) + perimeter (E x) (U ∩ B_x) +
              (hausdorffEuc (N - 1) (reducedBoundary Q_t ∩ frontier B_x ∩ U) + hausdorffEuc (N - 1) (Z_x ∩ frontier B_x ∩ U)) := by
              rw [← add_assoc]; exact hglue
          _ ≤ perimeter Q_t (U \ closure B_x) + perimeter (E x) (U ∩ B_x) +
              (ENNReal.ofReal (s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) +
               ENNReal.ofReal (s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2))) :=
              add_le_add le_rfl (add_le_add h1 h2)
          _ = perimeter Q_t (U \ closure B_x) + perimeter (E x) (U ∩ B_x) +
              ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) := by
              rw [← ENNReal.ofReal_add hnn hnn]; congr 2; ring
      have hQ'_meas : MeasurableSet Q' := (hQt_meas.diff measurableSet_ball).union (hEext_meas.inter measurableSet_ball)
      have hQ'_sub : Q' ⊆ Metric.ball (0 : Euc N) 1 :=
        union_subset (Set.sdiff_subset.trans hQt_sub) (inter_subset_right.trans (Metric.ball_subset_closedBall.trans hxS.2.2.1))
      have hQ'_per : perimeter Q' (Metric.ball (0 : Euc N) 1) < ⊤ := by
        have hg := hglue_apply (Metric.ball (0 : Euc N) 1) Metric.isOpen_ball subset_rfl
        have h1 : perimeter Q_t (Metric.ball (0 : Euc N) 1 \ closure B_x) < ⊤ :=
          lt_of_le_of_lt (hper_mono Q_t _ _ hQt_meas (Metric.isOpen_ball.sdiff isClosed_closure) Metric.isOpen_ball Set.sdiff_subset) hQt_per
        have h2 : perimeter (E x) (Metric.ball (0 : Euc N) 1 ∩ B_x) < ⊤ :=
          lt_of_le_of_lt (hper_mono (E x) _ _ hxS.2.2.2.2.2.1 (Metric.isOpen_ball.inter Metric.isOpen_ball) Metric.isOpen_ball inter_subset_right) hxS.2.2.2.2.2.2.2.1
        exact lt_of_le_of_lt hg (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1, h2⟩, ENNReal.ofReal_lt_top⟩)
      refine ⟨Q', hQ'_meas, hQ'_sub, hQ'_per, fun y hy => Or.inl ⟨hQt_dp hy, fun hyB => Set.disjoint_left.mp hxS.2.2.2.1 (Metric.ball_subset_closedBall hyB) hy⟩,
        Set.disjoint_left.mpr fun y hy hQ' => by
          rcases hQ' with ⟨hQt, _⟩ | ⟨_, hyB⟩
          · exact Set.disjoint_left.mp hQt_dm hy hQt
          · exact Set.disjoint_left.mp hxS.2.2.2.2.1 (Metric.ball_subset_closedBall hyB) hy,
        fun y ⟨hyB1, hynot⟩ => by
          have hnotBx : y ∉ B_x := fun h => hynot (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_self x t, Metric.ball_subset_closedBall h⟩)
          have hnot_t : y ∉ ⋃ z ∈ t, Metric.closedBall z ((7 / 16 : ℝ) * rad z) := fun h => by
            simp only [mem_iUnion] at h; obtain ⟨z, hzt, hzc⟩ := h
            exact hynot (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hzt, hzc⟩)
          simp only [Q', mem_union, Set.mem_sdiff, mem_inter_iff, hnotBx, not_false_eq_true, and_true, and_false, or_false]
          exact hQt_eq y ⟨hyB1, hnot_t⟩,
        fun U hU hUK => ?_⟩
      have hg := hglue_apply U hU (hUK.trans Set.sdiff_subset)
      have hcl_eq : closure B_x = Metric.closedBall x ((7 / 16 : ℝ) * rad x) :=
        closure_ball x (ne_of_gt (by have := hxS.1; positivity))
      rw [hcl_eq] at hg
      have hih := hQt_bound (U \ Metric.closedBall x ((7 / 16 : ℝ) * rad x)) (hU.sdiff Metric.isClosed_closedBall)
        (Set.sdiff_subset.trans hUK)
      have hset_eq : (U \ Metric.closedBall x ((7 / 16 : ℝ) * rad x)) \ ⋃ z ∈ t, Metric.closedBall z ((7 / 16 : ℝ) * rad z) =
          U \ ⋃ z ∈ insert x t, Metric.closedBall z ((7 / 16 : ℝ) * rad z) := by
        ext z; simp [Set.mem_sdiff, mem_iUnion, Finset.mem_insert]; tauto
      rw [hset_eq] at hih
      have hEx_le : perimeter (E x) (U ∩ B_x) ≤ perimeter (E x) (B_x \ K) := by
        have hBxK_open : IsOpen (B_x \ K) := by
          obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
          have heq : B_x \ K = B_x \ F := by
            ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hF => h2 ⟨hF, hxS.2.2.1 (Metric.ball_subset_closedBall h1)⟩⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun hK => h2 hK.1⟩⟩
          rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
        exact hper_mono (E x) (U ∩ B_x) (B_x \ K) hxS.2.2.2.2.2.1 (hU.inter Metric.isOpen_ball) hBxK_open
          (fun z ⟨hzU, hzB⟩ => ⟨hzB, (hUK hzU).2⟩)
      rw [Finset.sum_insert hxt]
      calc perimeter Q' U
          ≤ perimeter Q_t (U \ Metric.closedBall x ((7 / 16 : ℝ) * rad x)) + perimeter (E x) (U ∩ B_x) +
              ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) := hg
        _ ≤ (perimeter P_pos (U \ ⋃ z ∈ insert x t, Metric.closedBall z ((7 / 16 : ℝ) * rad z)) +
              ∑ z ∈ t, (perimeter (E z) (Metric.ball z ((7 / 16 : ℝ) * rad z) \ K) +
                ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad z) * ((7 / 16 : ℝ) * rad z) ^ (N - 2)))) +
            perimeter (E x) (B_x \ K) +
            ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) :=
            add_le_add (add_le_add hih hEx_le) le_rfl
        _ = _ := by ring
  obtain ⟨Q, hQ_meas, hQ_sub, hQ_per, hQ_dp, hQ_dm, _, hQ_bound⟩ := hind S Finset.Subset.rfl
  refine ⟨Q, hQ_meas, hQ_sub, hQ_per, hQ_dp, hQ_dm, ?_⟩
  have h1 := hQ_bound (Metric.ball (0 : Euc N) 1 \ K) hB1K_open subset_rfl
  have hrem_open : IsOpen ((Metric.ball (0 : Euc N) 1 \ K) \ ⋃ x ∈ S, Metric.closedBall x ((7 / 16 : ℝ) * rad x)) :=
    hB1K_open.sdiff (Set.Finite.isClosed_biUnion S.finite_toSet fun _ _ => Metric.isClosed_closedBall)
  have hrem_per_fin : perimeter P_pos ((Metric.ball (0 : Euc N) 1 \ K) \ ⋃ x ∈ S, Metric.closedBall x ((7 / 16 : ℝ) * rad x)) < ⊤ :=
    lt_of_le_of_lt (hper_mono P_pos _ _ hP_meas hrem_open Metric.isOpen_ball (Set.sdiff_subset.trans Set.sdiff_subset)) hP_per
  have hrem_le : perimeter P_pos ((Metric.ball (0 : Euc N) 1 \ K) \ ⋃ x ∈ S, Metric.closedBall x ((7 / 16 : ℝ) * rad x)) ≤
      hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) \ ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)) := by
    rw [ext.afp00_degiorgi_perim P_pos _ hrem_open hP_meas hrem_per_fin]
    refine measure_mono fun z ⟨hzR, ⟨hzB, _⟩, hznot⟩ => ⟨⟨hzR, hzB⟩, fun hzO => hznot ?_⟩
    simp only [mem_iUnion] at hzO ⊢
    obtain ⟨x, hxS, hzb⟩ := hzO
    exact ⟨x, hxS, Metric.ball_subset_closedBall hzb⟩
  exact le_trans h1 (add_le_add hrem_le le_rfl)

/-- Helper: Step 5 obstacle-to-`η_K` reduction via `lemma_2_2_radial_flattening`,
`perimeter_image_affine_sim`, and `theorem_3_1_part3_equiv`. -/
private lemma s5_eta_le_of_rotated_obstacle {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {Ω : Set (Euc N)} {h : Gauge}
    (M : GriffithAlmostMinimizer Ω CE h) (x₀ : Euc N) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hx₀ : x₀ ∈ M.K) (hB : Metric.ball x₀ r₀ ⊆ Ω) (hh : h.val r₀ ≤ ext.eps_Ahlf)
    (hβ : betaK M.K x₀ r₀ ≤ 1 / 100)
    (ν : Euc N) (hν : IsOptimalNormal M.K x₀ r₀ ν)
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (hR : R ν = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))
    {Q : Set (Euc N)} (hQ_meas : MeasurableSet Q) (hQ_sub : Q ⊆ Metric.ball (0 : Euc N) 1)
    (hQ_per : perimeter Q (Metric.ball (0 : Euc N) 1) < ⊤)
    (hQ_dp : polarCapPos (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ⊆ Q)
    (hQ_dm : Disjoint (polarCapNeg (0 : Euc N) 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))) Q) :
    let T : Euc N → Euc N := fun y => x₀ + r₀ • R.symm y
    let K' := T ⁻¹' M.K ∩ Metric.ball (0 : Euc N) 1
    ENNReal.ofReal (etaK M.K x₀ r₀) ≤
      ENNReal.ofReal (cCone N (1 / 4) (1 / 2)) * perimeter Q (Metric.ball (0 : Euc N) 1 \ K') := by
  intro T K'
  let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hν.1
  have hT_inv : ∀ z, T (r₀⁻¹ • R (z - x₀)) = z := fun z => by
    dsimp only [T]; rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr₀), one_smul, add_sub_cancel]
  have hT_ball : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x₀ r₀ := by
    ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, R.symm.norm_map]
      simpa [sub_zero] using mul_lt_mul_of_pos_left hy hr₀
    · intro hz; refine ⟨r₀⁻¹ • R (z - x₀), ?_, hT_inv z⟩
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀), R.norm_map, inv_mul_lt_iff₀ hr₀, mul_one]
      exact hz
  have hT_inner : ∀ y, inner ℝ (T y - x₀) ν = r₀ * inner ℝ y e_last := fun y => by
    simp only [T, add_sub_cancel_left, real_inner_smul_left]
    congr 1
    calc inner ℝ (R.symm y) ν = inner ℝ (R (R.symm y)) (R ν) := (R.inner_map_map _ _).symm
      _ = inner ℝ y e_last := by rw [R.apply_symm_apply, hR]
  have hβ0 : 0 ≤ betaK M.K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hK'_cl : IsRelClosedIn K' (Metric.ball (0 : Euc N) 1) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    refine ⟨inter_subset_right, T ⁻¹' F, hF_cl.preimage (by dsimp only [T]; fun_prop), ?_⟩
    ext y; simp only [K', hKF, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨⟨hyF, _⟩, hyB⟩ => ⟨hyF, hyB⟩, fun ⟨hyF, hyB⟩ => ⟨⟨hyF, hB (by rw [← hT_ball]; exact ⟨y, hyB, rfl⟩)⟩, hyB⟩⟩
  have hK'_slab : ∀ y ∈ K', |inner ℝ y e_last| ≤ betaK M.K x₀ r₀ := fun y ⟨hyK, hyB⟩ => by
    have h1 := hν.2; unfold betaKDir at h1
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν|) '' (M.K ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      calc |inner ℝ (z - x₀) ν| ≤ ‖z - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hTy_mem : T y ∈ M.K ∩ Metric.ball x₀ r₀ := ⟨hyK, by rw [← hT_ball]; exact ⟨y, hyB, rfl⟩⟩
    have hle := le_csSup hbdd ⟨T y, hTy_mem, rfl⟩
    dsimp only at hle
    rw [hT_inner, abs_mul, abs_of_pos hr₀] at hle
    have hsup : sSup ((fun z : Euc N => |inner ℝ (z - x₀) ν|) '' (M.K ∩ Metric.ball x₀ r₀)) = betaK M.K x₀ r₀ * r₀ := by
      rw [← h1]; field_simp [ne_of_gt hr₀]
    nlinarith
  have hanc_p : Metric.ball ((1 / 2 : ℝ) • e_last) (1 / 4) ⊆ Q := fun y hy => by
    refine hQ_dp ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have h1 : dist y ((1 / 2 : ℝ) • e_last) < 1 / 4 := hy
      have h2 : ‖(1 / 2 : ℝ) • e_last‖ = 1 / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), s5_eN_norm hN, mul_one]
      have htri := dist_triangle y ((1 / 2 : ℝ) • e_last) 0; rw [dist_zero_right, dist_zero_right] at htri; linarith
    · rw [sub_zero]
      have hdiff : inner ℝ y e_last = 1 / 2 + inner ℝ (y - (1 / 2 : ℝ) • e_last) e_last := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN, one_pow, mul_one]; ring
      have hcs : |inner ℝ (y - (1 / 2 : ℝ) • e_last) e_last| < 1 / 4 := by
        calc |inner ℝ (y - (1 / 2 : ℝ) • e_last) e_last| ≤ ‖y - (1 / 2 : ℝ) • e_last‖ * ‖e_last‖ := abs_real_inner_le_norm _ _
          _ < 1 / 4 := by rw [s5_eN_norm hN, mul_one]; simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith [(abs_lt.mp hcs).1]
  have hanc_n : Disjoint (Metric.ball (-(1 / 2 : ℝ) • e_last) (1 / 4)) Q :=
    hQ_dm.mono_left fun y hy => by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have h1 : dist y (-(1 / 2 : ℝ) • e_last) < 1 / 4 := hy
        have h2 : ‖-(1 / 2 : ℝ) • e_last‖ = 1 / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), s5_eN_norm hN, mul_one]
        have htri := dist_triangle y (-(1 / 2 : ℝ) • e_last) 0; rw [dist_zero_right, dist_zero_right] at htri; linarith
      · rw [sub_zero]
        have hdiff : inner ℝ y e_last = -(1 / 2) + inner ℝ (y - -(1 / 2 : ℝ) • e_last) e_last := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN, one_pow, mul_one]; ring
        have hcs : |inner ℝ (y - -(1 / 2 : ℝ) • e_last) e_last| < 1 / 4 := by
          calc |inner ℝ (y - -(1 / 2 : ℝ) • e_last) e_last| ≤ ‖y - -(1 / 2 : ℝ) • e_last‖ * ‖e_last‖ := abs_real_inner_le_norm _ _
            _ < 1 / 4 := by rw [s5_eN_norm hN, mul_one]; simpa [Metric.mem_ball, dist_eq_norm] using hy
        linarith [(abs_lt.mp hcs).2]
  have hrad := lemma_2_2_radial_flattening hN ext hβ0 (by linarith) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
    hK'_cl hK'_slab hQ_meas hQ_sub hQ_per hanc_p hanc_n
  dsimp only at hrad
  set Qtilde := (Q ∪ polarCapPos 0 1 (betaK M.K x₀ r₀) e_last) \ polarCapNeg 0 1 (betaK M.K x₀ r₀) e_last
  -- Push Qtilde forward via T to ObstacleClass (M.K ∩ B(x₀, r₀)) x₀ r₀ ν!
  let K_loc := M.K ∩ Metric.ball x₀ r₀
  let hT_homeo : Euc N ≃ₜ Euc N :=
    ⟨⟨T, fun z => r₀⁻¹ • R (z - x₀),
      fun y => by dsimp only [T]; rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr₀), one_smul],
      hT_inv⟩, by dsimp [T]; fun_prop, by fun_prop⟩
  have hQ_push_meas : MeasurableSet (T '' Qtilde) := hT_homeo.measurableEmbedding.measurableSet_image.mpr hrad.1
  have hbeta_loc : betaK K_loc x₀ r₀ = betaK M.K x₀ r₀ := by
    have hdir : ∀ u, betaKDir K_loc x₀ r₀ u = betaKDir M.K x₀ r₀ u := fun u => by unfold betaKDir K_loc; rw [inter_assoc, inter_self]
    unfold betaK; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
  have hν_loc : IsOptimalNormal K_loc x₀ r₀ ν := ⟨hν.1, by
    rw [hbeta_loc]; unfold betaKDir K_loc; rw [inter_assoc, inter_self]; exact hν.2⟩
  have hQ_push_obs : T '' Qtilde ∈ ObstacleClass K_loc x₀ r₀ ν := by
    refine ⟨hQ_push_meas, by rw [← hT_ball]; exact Set.image_mono hrad.2.1, ?_, ?_⟩
    · rw [hbeta_loc]
      have hemp : polarCapPos x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν \ T '' Qtilde = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨hzB, hzP⟩, hznot⟩ => by
        rw [← hT_ball] at hzB; obtain ⟨y, hyB, rfl⟩ := hzB
        rw [hT_inner] at hzP
        have hyDp : y ∈ polarCapPos 0 1 (betaK M.K x₀ r₀) e_last := ⟨hyB, by rw [sub_zero]; nlinarith⟩
        exact hznot ⟨y, hrad.2.2.1 hyDp, rfl⟩
      rw [hemp, measure_empty]
    · rw [hbeta_loc]
      have hemp : T '' Qtilde ∩ polarCapNeg x₀ r₀ (betaK M.K x₀ r₀ * r₀) ν = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro _ ⟨⟨y, hyQt, rfl⟩, ⟨hzB, hzN⟩⟩
        rw [hT_inner] at hzN
        have hyDm : y ∈ polarCapNeg 0 1 (betaK M.K x₀ r₀) e_last := ⟨hrad.2.1 hyQt, by rw [sub_zero]; nlinarith⟩
        exact Set.disjoint_left.mp hrad.2.2.2.1 hyDm hyQt
      rw [hemp, measure_empty]
  -- Invoke theorem_3_1_part3_equiv on K_loc!
  have hKloc_cl : IsRelClosedIn K_loc (Metric.ball x₀ r₀) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    exact ⟨inter_subset_right, F, hF_cl, by dsimp only [K_loc]; rw [hKF, inter_assoc, inter_eq_right.mpr hB]⟩
  have hKloc_coral : IsCoral K_loc := fun z ⟨hzK, hzB⟩ s hs => by
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
    exact lt_of_lt_of_le (M.hK_coral z hzK (min s δ) (lt_min hs hδ))
      (measure_mono fun w ⟨hwK, hwB⟩ => ⟨⟨hwK, hδsub (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩, Metric.ball_subset_ball (min_le_left _ _) hwB⟩)
  have hKloc_fin : hausdorffEuc (N - 1) (K_loc ∩ Metric.ball x₀ r₀) < ⊤ := by
    dsimp only [K_loc]; rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  obtain ⟨⟨νstar, Ωstar, hνstar_opt, _, _, hΩ_min, hEstar_mem, hEstar_H, _, _⟩, _⟩ :=
    theorem_3_1_part3_equiv hN ext hr₀ hKloc_cl hKloc_coral ⟨hx₀, Metric.mem_ball_self hr₀⟩ (by rw [hbeta_loc]; linarith) hKloc_fin
  set Estar := (K_loc ∩ Metric.ball x₀ r₀) ∪ (sptPerimeter Ωstar (Metric.ball x₀ r₀) \ K_loc)
  have hmin_le := hΩ_min ν (T '' Qtilde) hν_loc hQ_push_obs
  have hT_B1K' : T '' (Metric.ball (0 : Euc N) 1 \ K') = Metric.ball x₀ r₀ \ K_loc := by
    ext z; simp only [K', K_loc, mem_image, Set.mem_sdiff, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨y, ⟨hyB, hyK'⟩, rfl⟩
      exact ⟨by rw [← hT_ball]; exact ⟨y, hyB, rfl⟩, fun h => hyK' ⟨h.1, hyB⟩⟩
    · rintro ⟨hzB, hzK⟩
      rw [← hT_ball] at hzB; obtain ⟨y, hyB, rfl⟩ := hzB
      exact ⟨y, ⟨hyB, fun h => hzK ⟨h.1, by rw [← hT_ball]; exact ⟨y, hyB, rfl⟩⟩⟩, rfl⟩
  have hB1K'_meas : MeasurableSet (Metric.ball (0 : Euc N) 1 \ K') := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK'_cl
    have heq : Metric.ball (0 : Euc N) 1 \ K' = Metric.ball (0 : Euc N) 1 \ F := by ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact (Metric.isOpen_ball.sdiff hF_cl).measurableSet
  have hper_push : perimeter (T '' Qtilde) (Metric.ball x₀ r₀ \ K_loc) =
      ENNReal.ofReal (r₀ ^ (N - 1)) * perimeter Qtilde (Metric.ball (0 : Euc N) 1 \ K') := by
    rw [← hT_B1K', perimeter_image_affine_sim hN R x₀ hr₀ hrad.1 hB1K'_meas]
  -- Relate etaK M.K x₀ r₀ to Estar ∈ Csep M.K x₀ r₀!
  have hνstar_M : IsOptimalNormal M.K x₀ r₀ νstar := ⟨hνstar_opt.1, by
    rw [← hbeta_loc]; have h1 := hνstar_opt.2; unfold betaKDir K_loc at h1; rw [inter_assoc, inter_self] at h1; exact h1⟩
  have hEstar_CsepM : Estar ∈ Csep M.K x₀ r₀ := by
    refine ⟨νstar, hνstar_M, hEstar_mem.1, hEstar_mem.2.1, ?_, ?_, hEstar_mem.2.2.2.2.1, ?_⟩
    · have h1 := hEstar_mem.2.2.1; dsimp only [K_loc] at h1; rwa [inter_assoc, inter_self] at h1
    · intro y hy; rw [← hbeta_loc]; exact hEstar_mem.2.2.2.1 y hy
    · have heq : Estar \ M.K = Estar \ K_loc := by
        ext z; simp only [Set.mem_sdiff, K_loc, mem_inter_iff]
        exact ⟨fun ⟨hE, hnK⟩ => ⟨hE, fun h => hnK h.1⟩, fun ⟨hE, hn⟩ => ⟨hE, fun hK => hn ⟨hK, hEstar_mem.1.1 hE⟩⟩⟩
      rw [heq]; exact hEstar_mem.2.2.2.2.2
  have heta_le_Estar : etaK M.K x₀ r₀ ≤ r₀ ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (Estar \ K_loc)).toReal := by
    unfold etaK
    have hle := csInf_le (⟨0, by rintro _ ⟨F, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ :
      BddBelow ((fun F : Set (Euc N) => (hausdorffEuc (N - 1) (F \ M.K)).toReal) '' Csep M.K x₀ r₀))
      ⟨Estar, hEstar_CsepM, rfl⟩
    dsimp only at hle
    have heq : Estar \ M.K = Estar \ K_loc := by
      ext z; simp only [Set.mem_sdiff, K_loc, mem_inter_iff]
      exact ⟨fun ⟨hE, hnK⟩ => ⟨hE, fun h => hnK h.1⟩, fun ⟨hE, hn⟩ => ⟨hE, fun hK => hn ⟨hK, hEstar_mem.1.1 hE⟩⟩⟩
    rw [heq] at hle
    exact mul_le_mul_of_nonneg_left hle (zpow_nonneg (le_of_lt hr₀) _)
  have hEstar_fin : hausdorffEuc (N - 1) (Estar \ K_loc) < ⊤ := by
    rw [hEstar_H]
    exact lt_of_le_of_lt hmin_le (by
      rw [hper_push]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (perimeter_mono_open hrad.1 (by
          obtain ⟨_, F, hF_cl, hKF⟩ := hK'_cl
          have heq : Metric.ball (0 : Euc N) 1 \ K' = Metric.ball (0 : Euc N) 1 \ F := by ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
          rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl) Set.sdiff_subset) hrad.2.2.2.2.1))
  have hr₀_pos_pow : 0 < r₀ ^ (N - 1) := pow_pos hr₀ (N - 1)
  calc ENNReal.ofReal (etaK M.K x₀ r₀)
      ≤ ENNReal.ofReal (r₀ ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (Estar \ K_loc)).toReal) :=
        ENNReal.ofReal_le_ofReal heta_le_Estar
    _ = ENNReal.ofReal (r₀ ^ (N - 1))⁻¹ * hausdorffEuc (N - 1) (Estar \ K_loc) := by
        rw [ENNReal.ofReal_mul (zpow_nonneg (le_of_lt hr₀) _), ENNReal.ofReal_toReal hEstar_fin.ne]
        congr 2; have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [h1, zpow_neg, zpow_natCast]
    _ ≤ ENNReal.ofReal (r₀ ^ (N - 1))⁻¹ * (ENNReal.ofReal (r₀ ^ (N - 1)) * perimeter Qtilde (Metric.ball (0 : Euc N) 1 \ K')) := by
        rw [hEstar_H]; exact mul_le_mul_of_nonneg_left (hper_push ▸ hmin_le) bot_le
    _ = perimeter Qtilde (Metric.ball (0 : Euc N) 1 \ K') := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hr₀_pos_pow)),
          inv_mul_cancel₀ (ne_of_gt hr₀_pos_pow), ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (cCone N (1 / 4) (1 / 2)) * perimeter Q (Metric.ball (0 : Euc N) 1 \ K') := hrad.2.2.2.2.2

/-- Pullback of an `AffineMapN N` by `T w = x₀ + r • R.symm w` with rotation `R`:
`a_pull.eval w = R (a.eval (T w))`. -/
private def s5_affinePull {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) (r : ℝ) (a : AffineMapN N) : AffineMapN N :=
  ⟨r • (s5_matOfIso R * a.A * (s5_matOfIso R)ᵀ), R (a.eval x₀)⟩

private lemma s5_affinePull_eval {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) (r : ℝ) (a : AffineMapN N) (w : Euc N) :
    (s5_affinePull R x₀ r a).eval w = R (a.eval (x₀ + r • R.symm w)) := by
  dsimp only [s5_affinePull, AffineMapN.eval]
  have h1 : matMulEuc (r • (s5_matOfIso R * a.A * (s5_matOfIso R)ᵀ)) w = r • R (matMulEuc a.A (R.symm w)) := by
    have hsm : matMulEuc (r • (s5_matOfIso R * a.A * (s5_matOfIso R)ᵀ)) w =
        r • matMulEuc (s5_matOfIso R * a.A * (s5_matOfIso R)ᵀ) w := by
      ext i; simp [matMulEuc_apply, Finset.mul_sum, mul_assoc]
    rw [hsm]; congr 1
    have hmul : ∀ (A B : Mat N) (v : Euc N), matMulEuc (A * B) v = matMulEuc A (matMulEuc B v) := fun A B v => by
      ext i; simp only [matMulEuc_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, hmul, s5_matMulEuc_matOfIso, s5_matMulEuc_matOfIso_transpose]
  rw [h1]
  have h2 : matMulEuc a.A (x₀ + r • R.symm w) = matMulEuc a.A x₀ + r • matMulEuc a.A (R.symm w) := by
    ext i; simp only [matMulEuc_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, map_add, map_add, map_add, map_smul]; abel

private lemma s5_affinePull_isRigid {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x₀ : Euc N) (r : ℝ) {a : AffineMapN N}
    (ha : a.IsRigid) : (s5_affinePull R x₀ r a).IsRigid := by
  change (r • (s5_matOfIso R * a.A * (s5_matOfIso R)ᵀ))ᵀ = -(r • (s5_matOfIso R * a.A * (s5_matOfIso R)ᵀ))
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ha]
  simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]

/-- Helper: Step 3 single-ball renormalization (both finite-component and infinity-component cases). -/
private lemma s5_renorm_one_ball {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K_seq : ℕ → Set (Euc N)} {v_seq : ℕ → Euc N → Euc N}
    {K_inf A_inf P_pos : Set (Euc N)} {v_inf : Euc N → Euc N} {a_inf : AffineMapN N}
    (ha_inf_rig : a_inf.IsRigid)
    (hK_cl : ∀ k, IsRelClosedIn (K_seq k) (Metric.ball (0 : Euc N) 1))
    (hv_ld : ∀ k, InLD (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k))
    (hstrain : Tendsto (fun k => ∫ z in Metric.ball (0 : Euc N) 1 \ K_seq k,
      frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z)) atTop (𝓝 0))
    (hK_inf_cl : IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1))
    (hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ z ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist z y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ z ∈ K_seq k, dist z y < ε))
    (hA_meas : MeasurableSet A_inf)
    (hA_inf : ∀ᵐ z ∂(volume.restrict A_inf), Tendsto (fun k => ‖v_seq k z‖) atTop atTop)
    (hv_conv : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
      Tendsto (fun k => v_seq k z) atTop (𝓝 (v_inf z)))
    (hP_def : P_pos = { y ∈ Metric.ball (0 : Euc N) 1 \ K_inf |
      volume (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ∩ A_inf) = 0 ∧
      ∀ᵐ z ∂(volume.restrict (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y)), v_inf z = a_inf.eval z })
    {x₀ ν₀ : Euc N} {r ε_flat : ℝ} (R : Euc N ≃ₗᵢ[ℝ] Euc N)
    (hr : 0 < r) (hν₀ : ‖ν₀‖ = 1) (hR : R ν₀ = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))
    (hε0 : 0 < ε_flat) (hε_sm : ε_flat < 1 / 40)
    (hBx_sub : Metric.closedBall x₀ r ⊆ Metric.ball (0 : Euc N) 1)
    (hK_flat_ev : ∀ᶠ k in atTop, ∀ w ∈ (fun w => x₀ + r • R.symm w) ⁻¹' K_seq k ∩ Metric.ball (0 : Euc N) 1,
      |lastCoord hN w| ≤ ε_flat)
    {U_m U_l : Set (Euc N)}
    (hUm_open : IsOpen U_m) (hUm_conn : IsConnected U_m) (hUm_sub : U_m ⊆ P_pos)
    (hUl_open : IsOpen U_l) (hUl_conn : IsConnected U_l) (hUl_sub : U_l ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos))
    (hCp_sub : (fun w => x₀ + r • R.symm w) '' (Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | (3 / 2 : ℝ) * ε_flat ≤ lastCoord hN w }) ⊆ U_m)
    (hCn_sub : (fun w => x₀ + r • R.symm w) '' (Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w ≤ -((3 / 2 : ℝ) * ε_flat) }) ⊆ U_l) :
    let T : Euc N → Euc N := fun w => x₀ + r • R.symm w
    let K_loc := fun k => T ⁻¹' K_seq k ∩ Metric.ball (0 : Euc N) 1
    let CapP := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | 2 * ε_flat < lastCoord hN w }
    let CapN := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w < -(2 * ε_flat) }
    ∃ (τ : ℕ → ℕ) (a_tilde : AffineMapN N) (v_tilde : ℕ → Euc N → Euc N),
      StrictMono τ ∧ a_tilde.IsRigid ∧
      (∫ w in Metric.ball (0 : Euc N) 1, ‖a_tilde.eval w‖ ^ 2) = 1 ∧
      (∀ k, InLD (v_tilde k) (Metric.ball (0 : Euc N) 1 \ K_loc (τ k))) ∧
      Tendsto (fun k => ∫ w in Metric.ball (0 : Euc N) 1 \ K_loc (τ k),
        frobNormSq (symGrad (v_tilde k) (Metric.ball (0 : Euc N) 1 \ K_loc (τ k)) w)) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, IntegrableOn (fun w => ‖v_tilde k w - a_tilde.eval w‖ ^ 2) CapP volume) ∧
      (∀ᶠ k in atTop, IntegrableOn (fun w => ‖v_tilde k w‖ ^ 2) CapN volume) ∧
      Tendsto (fun k => ∫ w in CapP, ‖v_tilde k w - a_tilde.eval w‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ w in CapN, ‖v_tilde k w‖ ^ 2) atTop (𝓝 0) := by
  intro T K_loc CapP CapN
  have hT_cont : Continuous T := by dsimp only [T]; fun_prop
  have hT_ball : ∀ s : ℝ, T '' Metric.ball (0 : Euc N) s = Metric.ball x₀ (r * s) := fun s => by
    ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]
      exact mul_lt_mul_of_pos_left (by simpa [sub_zero] using hw) hr
    · intro hz; refine ⟨r⁻¹ • R (z - x₀), ?_, by rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]⟩
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), R.norm_map, inv_mul_lt_iff₀ hr]; exact hz
  have hT_ball1 : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x₀ r := by simpa [mul_one] using hT_ball 1
  have hT_inner : ∀ w, inner ℝ (T w - x₀) ν₀ = r * lastCoord hN w := fun w => by
    simp only [T, add_sub_cancel_left, real_inner_smul_left]
    congr 1
    calc inner ℝ (R.symm w) ν₀ = inner ℝ (R (R.symm w)) (R ν₀) := (R.inner_map_map _ _).symm
      _ = lastCoord hN w := by rw [R.apply_symm_apply, hR, s5_inner_eN]
  have hlast_cont : Continuous (lastCoord hN) := (EuclideanSpace.proj (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N)).continuous
  let C_pos := Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | (3 / 2 : ℝ) * ε_flat ≤ lastCoord hN w }
  let C_neg := Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w ≤ -((3 / 2 : ℝ) * ε_flat) }
  have hCp_cpct : IsCompact (T '' C_pos) :=
    ((isCompact_closedBall (0 : Euc N) (7 / 8)).inter_right (isClosed_le continuous_const hlast_cont)).image hT_cont
  have hCn_cpct : IsCompact (T '' C_neg) :=
    ((isCompact_closedBall (0 : Euc N) (7 / 8)).inter_right (isClosed_le hlast_cont continuous_const)).image hT_cont
  have hCapP_sub : CapP ⊆ C_pos := fun w ⟨hwB, hwz⟩ => ⟨Metric.ball_subset_closedBall hwB,
    show (3 / 2 : ℝ) * ε_flat ≤ lastCoord hN w by have hz : 2 * ε_flat < lastCoord hN w := hwz; linarith⟩
  have hCapN_sub : CapN ⊆ C_neg := fun w ⟨hwB, hwz⟩ => ⟨Metric.ball_subset_closedBall hwB,
    show lastCoord hN w ≤ -((3 / 2 : ℝ) * ε_flat) by have hz : lastCoord hN w < -(2 * ε_flat) := hwz; linarith⟩
  have hCapP_meas : MeasurableSet CapP := measurableSet_ball.inter (isOpen_lt continuous_const hlast_cont).measurableSet
  have hCapN_meas : MeasurableSet CapN := measurableSet_ball.inter (isOpen_lt hlast_cont continuous_const).measurableSet
  -- On U_m ⊆ P_pos: v_seq k → a_inf.eval in L^2(T '' C_pos) by s5_component_rigid_dichotomy!
  have hUm_B1K : U_m ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := fun z hz => by rw [hP_def] at hUm_sub; exact (hUm_sub hz).1
  have hUm_L2 : Tendsto (fun k => ∫ z in T '' C_pos, ‖v_seq k z - a_inf.eval z‖ ^ 2) atTop (𝓝 0) := by
    obtain ⟨ym, hym⟩ := hUm_conn.nonempty
    have hym_P : ym ∈ P_pos := hUm_sub hym
    rw [hP_def] at hym_P
    have hUm_in_comp : U_m ⊆ connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) ym :=
      hUm_conn.2.subset_connectedComponentIn hym hUm_B1K
    rcases s5_component_rigid_dichotomy hN ext hv_ld hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv
        hUm_open hUm_conn hUm_B1K with hnull | ⟨a_m, _, _, hvm, hL2m⟩
    · exfalso
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hUm_open ym hym
      have h1 : volume (Metric.ball ym ρ \ A_inf) = 0 := measure_mono_null (Set.sdiff_subset_sdiff_left hρsub) hnull
      have h2 : volume (Metric.ball ym ρ ∩ A_inf) = 0 :=
        measure_mono_null (inter_subset_inter_left _ (hρsub.trans hUm_in_comp)) hym_P.2.1
      have h0 : volume (Metric.ball ym ρ) = 0 :=
        measure_mono_null (fun z hz => by by_cases hA : z ∈ A_inf; exact Or.inr ⟨hz, hA⟩; exact Or.inl ⟨hz, hA⟩) (measure_union_null h1 h2)
      exact (Metric.isOpen_ball.measure_pos volume ⟨ym, Metric.mem_ball_self hρ⟩).ne' h0
    · obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hUm_open ym hym
      have heq_a : a_m = a_inf := s5_affine_eq_of_ae_eq_pos_vol hN hρ measurableSet_ball subset_rfl
        (Metric.isOpen_ball.measure_pos volume ⟨ym, Metric.mem_ball_self hρ⟩)
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hρsub hvm,
              ae_restrict_of_ae_restrict_of_subset (hρsub.trans hUm_in_comp) hym_P.2.2] with z h1 h2; rw [← h1, h2])
      subst heq_a
      exact hL2m (T '' C_pos) hCp_cpct hCp_sub
  -- Helper: given a rigid sequence aNeg_k and positive scale L_k with ‖(a_inf - aNeg_k)_pull‖_{L^2(B_1)} = L_k,
  -- build rescaled v_tilde k w := L_k⁻¹ • R (v_seq k (T w) - aNeg_k (T w)) with InLD and exact energy/L^2 formulas!
  have hbuild_v : ∀ (k : ℕ) (aNeg : AffineMapN N) (Lk : ℝ), 0 < Lk → aNeg.IsRigid →
      let vk := fun w => Lk⁻¹ • R (v_seq k (T w) - aNeg.eval (T w))
      InLD vk (Metric.ball (0 : Euc N) 1 \ K_loc k) ∧
      (∫ w in Metric.ball (0 : Euc N) 1 \ K_loc k,
        frobNormSq (symGrad vk (Metric.ball (0 : Euc N) 1 \ K_loc k) w)) ≤
        (Lk⁻¹ * r) ^ 2 * r ^ (-(N : ℤ)) * ∫ z in Metric.ball (0 : Euc N) 1 \ K_seq k,
          frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z) := by
    intro k aNeg Lk hLk haNeg_rig vk
    have hB1K_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K_seq k) := by
      obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl k
      have heq : Metric.ball (0 : Euc N) 1 \ K_seq k = Metric.ball (0 : Euc N) 1 \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
      rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
    have hKloc_cl : IsRelClosedIn (K_loc k) (Metric.ball (0 : Euc N) 1) := by
      obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl k
      refine ⟨inter_subset_right, T ⁻¹' F, hF_cl.preimage hT_cont, ?_⟩
      ext w; simp only [K_loc, hKF, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨⟨hwF, _⟩, hwB⟩ => ⟨hwF, hwB⟩,
        fun ⟨hwF, hwB⟩ => ⟨⟨hwF, hBx_sub (Metric.ball_subset_closedBall (by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩))⟩, hwB⟩⟩
    have hB1Kloc_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K_loc k) := by
      obtain ⟨_, F, hF_cl, hKF⟩ := hKloc_cl
      have heq : Metric.ball (0 : Euc N) 1 \ K_loc k = Metric.ball (0 : Euc N) 1 \ F := by ext w; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
      rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
    have hsub_v := s5_inW12Loc_sub_rigid_smul hB1K_open (hv_ld k).1 aNeg haNeg_rig Lk⁻¹
    have hsim := s5_inW12Loc_affine_sim R x₀ hr (1 : ℝ) hB1K_open hsub_v.1
    have hvk_eq : (fun w => (1 : ℝ) • R (Lk⁻¹ • (v_seq k (T w) - aNeg.eval (T w)))) = vk := funext fun w => by
      simp only [vk, one_smul, map_smul]
    have hdom_sub : Metric.ball (0 : Euc N) 1 \ K_loc k ⊆ T ⁻¹' (Metric.ball (0 : Euc N) 1 \ K_seq k) := fun w ⟨hwB, hwK⟩ =>
      ⟨hBx_sub (Metric.ball_subset_closedBall (by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩)), fun h => hwK ⟨h, hwB⟩⟩
    have hw12_pre : InW12Loc vk (T ⁻¹' (Metric.ball (0 : Euc N) 1 \ K_seq k)) := by
      have h1 := hsim.1; dsimp only at h1; rwa [hvk_eq] at h1
    have hmono := s5_inW12Loc_mono_open (hB1K_open.preimage hT_cont) hB1Kloc_open hdom_sub hw12_pre
    have hae_sym : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ K_loc k)),
        frobNormSq (symGrad vk (Metric.ball (0 : Euc N) 1 \ K_loc k) w) =
          (Lk⁻¹ * r) ^ 2 * frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) (T w)) := by
      have h2 := hsim.2; dsimp only at h2; rw [hvk_eq] at h2
      have hsub_pre : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ K_loc k)),
          symGrad (fun z => Lk⁻¹ • (v_seq k z - aNeg.eval z)) (Metric.ball (0 : Euc N) 1 \ K_seq k) (T w) =
            Lk⁻¹ • symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) (T w) := by
        -- Pullback null set via T!
        have hnull_orig : volume { z ∈ Metric.ball (0 : Euc N) 1 \ K_seq k |
            symGrad (fun z => Lk⁻¹ • (v_seq k z - aNeg.eval z)) (Metric.ball (0 : Euc N) 1 \ K_seq k) z ≠
              Lk⁻¹ • symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z } = 0 := by
          have h3 := hsub_v.2
          rw [ae_iff, Measure.restrict_apply' hB1K_open.measurableSet] at h3
          have heq : { z ∈ Metric.ball (0 : Euc N) 1 \ K_seq k |
              symGrad (fun z => Lk⁻¹ • (v_seq k z - aNeg.eval z)) (Metric.ball (0 : Euc N) 1 \ K_seq k) z ≠
                Lk⁻¹ • symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z } =
              { a | ¬ symGrad (fun y => Lk⁻¹ • (v_seq k y - aNeg.eval y)) (Metric.ball (0 : Euc N) 1 \ K_seq k) a =
                Lk⁻¹ • symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) a } ∩ (Metric.ball (0 : Euc N) 1 \ K_seq k) := by
            ext z; simp [and_comm]
          rwa [heq]
        rw [ae_iff, Measure.restrict_apply' hB1Kloc_open.measurableSet]
        let Bad := { w | ¬ symGrad (fun z => Lk⁻¹ • (v_seq k z - aNeg.eval z)) (Metric.ball (0 : Euc N) 1 \ K_seq k) (T w) =
          Lk⁻¹ • symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) (T w) } ∩ (Metric.ball (0 : Euc N) 1 \ K_loc k)
        have hT_Bad : T '' Bad ⊆ { z ∈ Metric.ball (0 : Euc N) 1 \ K_seq k |
            symGrad (fun z => Lk⁻¹ • (v_seq k z - aNeg.eval z)) (Metric.ball (0 : Euc N) 1 \ K_seq k) z ≠
              Lk⁻¹ • symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z } := by
          rintro _ ⟨w, ⟨hne, hwD⟩, rfl⟩; exact ⟨hdom_sub hwD, hne⟩
        have hT_surj : Function.Surjective T := fun z => ⟨r⁻¹ • R (z - x₀), by
          dsimp only [T]; rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]⟩
        let S0 := { z ∈ Metric.ball (0 : Euc N) 1 \ K_seq k |
            symGrad (fun z => Lk⁻¹ • (v_seq k z - aNeg.eval z)) (Metric.ball (0 : Euc N) 1 \ K_seq k) z ≠
              Lk⁻¹ • symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z }
        have hBad_sub : Bad ⊆ T ⁻¹' toMeasurable volume S0 := fun w hw => subset_toMeasurable volume S0 (hT_Bad ⟨w, hw, rfl⟩)
        have hpre_meas : MeasurableSet (T ⁻¹' toMeasurable volume S0) := (measurableSet_toMeasurable volume S0).preimage hT_cont.measurable
        have hvol_pre : volume (T '' (T ⁻¹' toMeasurable volume S0)) = ENNReal.ofReal (r ^ N) * volume (T ⁻¹' toMeasurable volume S0) :=
          s5_volume_affine_sim R x₀ hr hpre_meas
        rw [Set.image_preimage_eq _ hT_surj, measure_toMeasurable, hnull_orig] at hvol_pre
        have hpre0 : volume (T ⁻¹' toMeasurable volume S0) = 0 := by
          rcases mul_eq_zero.mp hvol_pre.symm with h0 | h0
          · exact absurd h0 (ENNReal.ofReal_pos.mpr (pow_pos hr N)).ne'
          · exact h0
        exact measure_mono_null hBad_sub hpre0
      filter_upwards [hmono.2, ae_restrict_of_ae_restrict_of_subset hdom_sub h2, hsub_pre] with w hw1 hw2 hw3
      unfold symGrad at hw3 ⊢
      rw [hw1, hw2, one_mul]
      have hsm : ∀ (c : ℝ) (A : Mat N), symPart (c • A) = c • symPart A := fun c A => by ext i j; simp [symPart]; ring
      rw [hsm, s5_symPart_conj, s5_frobNormSq_smul, s5_frobNormSq_conj R, hw3, s5_frobNormSq_smul]
      ring
    have hT_dom : T '' (Metric.ball (0 : Euc N) 1 \ K_loc k) = Metric.ball x₀ r \ K_seq k := by
      ext z; simp only [K_loc, mem_image, Set.mem_sdiff, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, ⟨hwB, hwK⟩, rfl⟩; exact ⟨by rw [← hT_ball1]; exact ⟨w, hwB, rfl⟩, fun h => hwK ⟨h, hwB⟩⟩
      · rintro ⟨hzB, hzK⟩; rw [← hT_ball1] at hzB; obtain ⟨w, hwB, rfl⟩ := hzB
        exact ⟨w, ⟨hwB, fun h => hzK h.1⟩, rfl⟩
    have hint_vk : IntegrableOn (fun w => frobNormSq (symGrad vk (Metric.ball (0 : Euc N) 1 \ K_loc k) w))
        (Metric.ball (0 : Euc N) 1 \ K_loc k) volume := by
      have hpull := (s5_integrableOn_affine_sim R x₀ hr hB1Kloc_open.measurableSet
        (f := fun z => frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z))).mp
        (by rw [hT_dom]; exact (hv_ld k).2.mono_set (Set.sdiff_subset_sdiff_left (Metric.ball_subset_closedBall.trans hBx_sub)))
      exact (hpull.const_mul ((Lk⁻¹ * r) ^ 2)).congr (by filter_upwards [hae_sym] with w hw; exact hw.symm)
    refine ⟨⟨hmono.1, hint_vk⟩, ?_⟩
    rw [integral_congr_ae hae_sym, integral_const_mul]
    have hcov : (∫ z in T '' (Metric.ball (0 : Euc N) 1 \ K_loc k), frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z)) =
        r ^ N * ∫ w in Metric.ball (0 : Euc N) 1 \ K_loc k, frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) (T w)) := by
      simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr hB1Kloc_open.measurableSet
        (f := fun z => frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z))
    rw [hT_dom] at hcov
    have h1 : (∫ w in Metric.ball (0 : Euc N) 1 \ K_loc k, frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) (T w))) =
        r ^ (-(N : ℤ)) * ∫ z in Metric.ball x₀ r \ K_seq k, frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z) := by
      rw [hcov, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr))]
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hv_ld k).2 (Eventually.of_forall fun _ => s5_frobNormSq_nonneg _)
        (Eventually.of_forall (Set.sdiff_subset_sdiff_left (Metric.ball_subset_closedBall.trans hBx_sub))))
      (mul_nonneg (sq_nonneg _) (zpow_nonneg (le_of_lt hr) _))
  -- Also helper: IntegrableOn of ‖v_seq k - a.eval‖^2 on T '' CapP / T '' CapN for large k!
  have hint_cap : ∀ (C : Set (Euc N)), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 \ K_inf →
      ∀ (a : AffineMapN N), ∀ᶠ k in atTop, IntegrableOn (fun z => ‖v_seq k z - a.eval z‖ ^ 2) C volume := by
    intro C hC_cpct hC_sub a
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_inf_cl
    have hpos_d : ∀ z ∈ C, ∃ δ > 0, Metric.ball z δ ⊆ Fᶜ := fun z hz =>
      Metric.isOpen_iff.mp hF_cl.isOpen_compl z fun hzF => (hC_sub hz).2 (by rw [hKF]; exact ⟨hzF, (hC_sub hz).1⟩)
    let rfun : Euc N → ℝ := fun z => if h : z ∈ C then (Classical.choose (hpos_d z h)) / 2 else 1
    have hrfun_pos : ∀ z ∈ C, 0 < rfun z := fun z hz => by
      dsimp only [rfun]; simp only [hz, ↓reduceDIte]; exact half_pos (Classical.choose_spec (hpos_d z hz)).1
    by_cases hC_emp : C = ∅
    · subst hC_emp; exact Eventually.of_forall fun _ => integrableOn_empty
    · obtain ⟨z0, hz0⟩ := Set.ne_empty_iff_nonempty.mp hC_emp
      obtain ⟨s, hs_sub, hs_cov⟩ := hC_cpct.elim_nhds_subcover (fun z => Metric.ball z (rfun z)) (fun z hz => Metric.ball_mem_nhds z (hrfun_pos z hz))
      have hs_ne : s.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; have hm := hs_cov hz0; simp [he] at hm
      set δ₀ := s.inf' hs_ne rfun
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun z hz => hrfun_pos z (hs_sub z hz)
      filter_upwards [hHaus C hC_cpct (hC_sub.trans Set.sdiff_subset) δ₀ hδ₀_pos] with k hk
      have hC_dom : C ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun w hw => by
        refine ⟨(hC_sub hw).1, fun hwK => ?_⟩
        obtain ⟨z', hz'K, hdist⟩ := hk.1 w ⟨hwK, hw⟩
        have hm := hs_cov hw; simp only [mem_iUnion] at hm
        obtain ⟨z, hzs, hwb⟩ := hm
        have hzc := hs_sub z hzs
        have hδ_le : δ₀ ≤ rfun z := Finset.inf'_le rfun hzs
        have hspec := Classical.choose_spec (hpos_d z hzc)
        have hz'_in : z' ∈ Metric.ball z (Classical.choose (hpos_d z hzc)) := by
          rw [Metric.mem_ball] at hwb ⊢
          have hreq : rfun z = Classical.choose (hpos_d z hzc) / 2 := by dsimp only [rfun]; simp [hzc]
          rw [hreq] at hwb hδ_le; linarith [dist_triangle z' w z, dist_comm w z']
        exact hspec.2 hz'_in (by rw [hKF] at hz'K; exact hz'K.1)
      have hv2 := ((s5_weakGrad_spec (hv_ld k).1).2 C hC_cpct hC_dom).1
      have ha2 : IntegrableOn (fun z => ‖a.eval z‖ ^ 2) C volume := ((s5_affine_eval_cont a).norm.pow 2).continuousOn.integrableOn_compact hC_cpct
      have haes : AEStronglyMeasurable (fun z => ‖v_seq k z - a.eval z‖ ^ 2) (volume.restrict C) :=
        (((s5_weakGrad_spec (hv_ld k).1).1.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hC_dom le_rfl)).sub
          (s5_affine_eval_cont a).aestronglyMeasurable).norm.pow 2
      exact ((hv2.const_mul 2).add (ha2.const_mul 2)).mono' haes (Eventually.of_forall fun z => by
        change ‖‖v_seq k z - a.eval z‖ ^ 2‖ ≤ 2 * ‖v_seq k z‖ ^ 2 + 2 * ‖a.eval z‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri := norm_sub_le (v_seq k z) (a.eval z)
        nlinarith [norm_nonneg (v_seq k z - a.eval z), sq_nonneg (‖v_seq k z‖ - ‖a.eval z‖)])
  -- Now apply s5_component_rigid_dichotomy to U_l ⊆ B_1 \ (K_inf ∪ P_pos)!
  have hUl_B1K : U_l ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := fun z hz => ⟨(hUl_sub hz).1, fun hK => (hUl_sub hz).2 (Or.inl hK)⟩
  rcases s5_component_rigid_dichotomy hN ext hv_ld hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv
      hUl_open hUl_conn hUl_B1K with hUl_inf | ⟨a_l, ha_l_rig, hUl_A, hUl_v, hUl_L2⟩
  · -- Case 1: U_l ⊆ A_inf a.e.! Apply Korn–Poincaré on B(x₀, (7/8)*r) to get aNeg_k with L_k → ∞!
    obtain ⟨C_KP, hC_KP_pos, hKP⟩ := ext.korn_poincare_cap
    let r78 := (7 / 8 : ℝ) * r
    let β_cap := (2 * ε_flat) / (7 / 8 : ℝ)
    let Dm := polarCapNeg x₀ r78 (β_cap * r78) ν₀
    have hDm_eq : T '' CapN = Dm := by
      have hr78_eq : r78 = r * (7 / 8 : ℝ) := by dsimp only [r78]; ring
      ext z; simp only [CapN, Dm, polarCapNeg, mem_image, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hwB, hwz⟩, rfl⟩
        refine ⟨by rw [hr78_eq, ← hT_ball]; exact ⟨w, hwB, rfl⟩, ?_⟩
        rw [hT_inner]; have h1 : β_cap * r78 = 2 * ε_flat * r := by dsimp only [β_cap, r78]; ring
        rw [h1]; nlinarith
      · rintro ⟨hzB, hzn⟩
        have hB' : z ∈ T '' Metric.ball (0 : Euc N) (7 / 8) := by rw [hT_ball, ← hr78_eq]; exact hzB
        obtain ⟨w, hwB, rfl⟩ := hB'
        refine ⟨w, ⟨hwB, ?_⟩, rfl⟩
        rw [hT_inner] at hzn
        have h1 : β_cap * r78 = 2 * ε_flat * r := by dsimp only [β_cap, r78]; ring
        rw [h1] at hzn; nlinarith
    let aNeg_seq : ℕ → AffineMapN N := fun k => meanRigidMotion (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) Dm
    have haNeg_rig : ∀ k, (aNeg_seq k).IsRigid := fun k => s5_meanRigidMotion_isRigid _ _ _
    have hkp_neg : ∀ᶠ k in atTop,
        IntegrableOn (fun z => ‖v_seq k z - (aNeg_seq k).eval z‖ ^ 2) Dm volume ∧
        (∫ z in Dm, ‖v_seq k z - (aNeg_seq k).eval z‖ ^ 2) ≤
          C_KP * r78 ^ 2 * ∫ z in Metric.ball (0 : Euc N) 1 \ K_seq k,
            frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z) := by
      filter_upwards [hK_flat_ev] with k hfl
      have hKP_k := hKP (v_seq k) (K_seq k) x₀ ν₀ r78 β_cap (by positivity) (by dsimp only [β_cap]; positivity)
        (by dsimp only [β_cap]; linarith)
        ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by dsimp only [r78]; linarith))).trans hBx_sub)
        (by rw [Metric.mem_sphere, dist_zero_right]; exact hν₀) (hv_ld k).1
        (fun z ⟨hzK, hzB⟩ => by
          have hzB1 : z ∈ T '' Metric.ball (0 : Euc N) 1 := by
            rw [hT_ball1]; exact Metric.ball_subset_ball (by dsimp only [r78]; linarith) hzB
          obtain ⟨w, hwB, rfl⟩ := hzB1
          have h1 := hfl w ⟨hzK, hwB⟩
          rw [hT_inner, abs_mul, abs_of_pos hr]
          have h2 : β_cap * r78 = 2 * ε_flat * r := by dsimp only [β_cap, r78]; ring
          rw [h2]; nlinarith)
        ((hv_ld k).2.mono_set (Set.sdiff_subset_sdiff_left
          ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by dsimp only [r78]; linarith))).trans hBx_sub)))
      dsimp only at hKP_k
      refine ⟨hKP_k.2.1, le_trans hKP_k.2.2.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      have hDm_sub_B1K : Dm ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun z hz => by
        rw [← hDm_eq] at hz; obtain ⟨w, hwC, rfl⟩ := hz
        refine ⟨hBx_sub (Metric.ball_subset_closedBall (by rw [← hT_ball1]; exact ⟨w, Metric.ball_subset_ball (by norm_num) hwC.1, rfl⟩)), fun hK => ?_⟩
        have h1 := hfl w ⟨hK, Metric.ball_subset_ball (by norm_num) hwC.1⟩
        have h2 : lastCoord hN w < -(2 * ε_flat) := hwC.2
        linarith [(abs_le.mp h1).1]
      exact setIntegral_mono_set (hv_ld k).2 (Eventually.of_forall fun _ => s5_frobNormSq_nonneg _)
        (Eventually.of_forall hDm_sub_B1K)
    have hkp_neg_tend : Tendsto (fun k => ∫ z in Dm, ‖v_seq k z - (aNeg_seq k).eval z‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (hkp_neg.mono fun _ h => h.2) (by simpa using hstrain.const_mul (C_KP * r78 ^ 2))
    let d_pull : ℕ → AffineMapN N := fun k => s5_affinePull R x₀ r (s5_affineSub a_inf (aNeg_seq k))
    let L : ℕ → ℝ := fun k => Real.sqrt (∫ w in Metric.ball (0 : Euc N) 1, ‖(d_pull k).eval w‖ ^ 2)
    -- Show L k → ∞ (otherwise a bounded subsequence gives a_neg_lim with ∫_{Dm} ‖v_seq - a_neg_lim‖^2 → 0, contradicting Dm ⊆ A_inf a.e.!)
    have hL_atTop : Tendsto L atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      by_contra hnot; push Not at hnot
      have hstep : ∀ m : ℕ, ∃ k > m, L k < M := fun m => by
        obtain ⟨k, hk, hlt⟩ := hnot (m + 1); exact ⟨k, by omega, hlt⟩
      let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ prev => Classical.choose (hstep prev)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hstep (φ n))).1
      have hφ_lt : ∀ n : ℕ, L (φ n) < M := fun n => by
        cases n with
        | zero => exact (Classical.choose_spec (hstep 0)).2
        | succ n => exact (Classical.choose_spec (hstep (φ n))).2
      obtain ⟨c_aff, _, haff⟩ := lemma_5_2_affine_norm_equiv hN zero_lt_one
      have hM_nn : 0 ≤ max M 0 := le_max_right _ _
      have hd_bdd : ∀ n, frobNorm (d_pull (φ n)).A ≤ c_aff * max M 0 ∧ ‖(d_pull (φ n)).b‖ ≤ c_aff * max M 0 := fun n => by
        have hbn := haff (d_pull (φ n)) 0 1 (Metric.ball (0 : Euc N) 1) zero_lt_one measurableSet_ball subset_rfl (by simp)
        simp only [Real.one_rpow, mul_one] at hbn
        have hL_le : L (φ n) ≤ max M 0 := le_trans (le_of_lt (hφ_lt n)) (le_max_left _ _)
        refine ⟨le_trans hbn.2 (mul_le_mul_of_nonneg_left hL_le (le_of_lt ‹0 < c_aff›)), ?_⟩
        have h0 := hbn.1 0 (Metric.mem_ball_self zero_lt_one)
        have hev0 : (d_pull (φ n)).eval 0 = (d_pull (φ n)).b := by ext i; simp [AffineMapN.eval, matMulEuc_apply]
        rw [hev0] at h0
        exact le_trans h0 (mul_le_mul_of_nonneg_left hL_le (le_of_lt ‹0 < c_aff›))
      obtain ⟨ψ, d_lim, hψ_mono, _, hd_tend⟩ := s5_rigid_seq_subseq (fun n => d_pull (φ n))
        (fun n => s5_affinePull_isRigid R x₀ r (s5_affineSub_isRigid ha_inf_rig (haNeg_rig _)))
        (mul_nonneg (le_of_lt ‹0 < c_aff›) hM_nn) hd_bdd
      -- On CapN, w ↦ R (v_seq (φ (ψ n)) (T w) - a_inf.eval (T w)) + d_lim.eval w → 0 in L^2(CapN), contradicting Dm ⊆ A_inf a.e.!
      have hDm_sub_Ul : Dm ⊆ U_l := by rw [← hDm_eq]; exact (Set.image_mono hCapN_sub).trans hCn_sub
      have hDm_A : volume (Dm \ A_inf) = 0 := measure_mono_null (Set.sdiff_subset_sdiff_left hDm_sub_Ul) hUl_inf
      have hDm_pos : 0 < volume (Dm ∩ A_inf) := by
        have hCapN_open : IsOpen CapN := Metric.isOpen_ball.inter (isOpen_lt hlast_cont continuous_const)
        let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
        have hCapN_ne : CapN.Nonempty := ⟨(-(1 / 2 : ℝ)) • eN, by
          refine ⟨?_, ?_⟩
          · have h12 : (0 : ℝ) < 1 / 2 := by norm_num
            have hn : ‖(-(1 / 2 : ℝ)) • eN‖ = 1 / 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h12, s5_eN_norm hN, mul_one]
            rw [Metric.mem_ball, dist_zero_right, hn]; norm_num
          · change lastCoord hN ((-(1 / 2 : ℝ)) • eN) < -(2 * ε_flat)
            have heN_last : lastCoord hN ((-(1 / 2 : ℝ)) • eN) = -(1 / 2) := by
              rw [← s5_inner_eN, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN]; ring
            rw [heN_last]; linarith⟩
        have hDm_open : IsOpen Dm := by
          have hc : Continuous (fun z : Euc N => -(inner ℝ (z - x₀) ν₀)) :=
            Continuous.neg ((continuous_id.sub continuous_const).inner continuous_const)
          exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hc)
        have hDm_ne : Dm.Nonempty := by rw [← hDm_eq]; exact hCapN_ne.image T
        have hDm_vol_pos : 0 < volume Dm := hDm_open.measure_pos volume hDm_ne
        by_contra h0; push Not at h0
        have hA0 : volume (Dm ∩ A_inf) = 0 := le_antisymm h0 bot_le
        have htot0 : volume Dm = 0 := measure_mono_null
          (fun z hz => by by_cases hA : z ∈ A_inf; exact Or.inl ⟨hz, hA⟩; exact Or.inr ⟨hz, hA⟩)
          (measure_union_null hA0 hDm_A)
        exact hDm_vol_pos.ne' htot0
      -- Pullback to CapN: fatou gives volume (Dm ∩ A_inf) = 0!
      have hd_L2 := s5_affine_L2_tendsto (fun n => d_pull (φ (ψ n))) d_lim 0 zero_lt_one hd_tend
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hkp_neg.and hK_flat_ev)
      have hψ_comp : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      have hfatou_top : ∫⁻ _z in Dm ∩ A_inf, (⊤ : ℝ≥0∞) ≤ 0 := by
        let g_lim : Euc N → Euc N := fun z => a_inf.eval z - R.symm (d_lim.eval (r⁻¹ • R (z - x₀)))
        have hg_cont : Continuous g_lim :=
          (s5_affine_eval_cont a_inf).sub (R.symm.continuous.comp ((s5_affine_eval_cont d_lim).comp (by fun_prop)))
        have hae_top : ∀ᵐ z ∂(volume.restrict (Dm ∩ A_inf)),
            Tendsto (fun n => ENNReal.ofReal (‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2)) atTop (𝓝 (⊤ : ℝ≥0∞)) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hA_inf] with z hz
          have hshift : Tendsto (fun n => φ (ψ (n + N₁))) atTop atTop := hψ_comp.tendsto_atTop.comp (tendsto_add_atTop_nat N₁)
          have hnorm_top : Tendsto (fun n => ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖) atTop atTop :=
            tendsto_atTop_mono (fun n => norm_sub_norm_le (v_seq (φ (ψ (n + N₁))) z) (g_lim z))
              ((hz.comp hshift).atTop_add tendsto_const_nhds)
          have hsq_top : Tendsto (fun n => ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2) atTop atTop := by
            rw [tendsto_atTop_atTop] at hnorm_top ⊢
            intro b; obtain ⟨K, hK⟩ := hnorm_top (max 1 b)
            exact ⟨K, fun n hn => by have h1 := hK n hn; nlinarith [le_max_left 1 b, le_max_right 1 b]⟩
          exact ENNReal.tendsto_ofReal_atTop.comp hsq_top
        have hL2_g : Tendsto (fun n => ∫ z in Dm, ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2) atTop (𝓝 0) := by
          have hle_n : ∀ n, (∫ z in Dm, ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2) ≤
              2 * (∫ z in Dm, ‖v_seq (φ (ψ (n + N₁))) z - (aNeg_seq (φ (ψ (n + N₁)))).eval z‖ ^ 2) +
              2 * (r ^ N * ∫ w in Metric.ball (0 : Euc N) 1, ‖(d_pull (φ (ψ (n + N₁)))).eval w - d_lim.eval w‖ ^ 2) := by
            intro n
            have hn_ge : N₁ ≤ φ (ψ (n + N₁)) := le_trans (Nat.le_add_left N₁ n) (hψ_comp.id_le _)
            have hint1 := (hN₁ _ hn_ge).1.1
            have hint2 : IntegrableOn (fun z => ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2) Dm volume :=
              ((((s5_affine_eval_cont _).sub hg_cont).norm).pow 2).continuousOn.integrableOn_compact
                (isCompact_closedBall x₀ r78) |>.mono_set (fun z hz => Metric.ball_subset_closedBall hz.1)
            have hDm_sub_dom : Dm ⊆ Metric.ball (0 : Euc N) 1 \ K_seq (φ (ψ (n + N₁))) := fun z hz => by
              rw [← hDm_eq] at hz; obtain ⟨w, hwC, rfl⟩ := hz
              refine ⟨hBx_sub (Metric.ball_subset_closedBall (by rw [← hT_ball1]; exact ⟨w, Metric.ball_subset_ball (by norm_num) hwC.1, rfl⟩)), fun hK => ?_⟩
              have h1 := (hN₁ _ hn_ge).2 w ⟨hK, Metric.ball_subset_ball (by norm_num) hwC.1⟩
              have h2 : lastCoord hN w < -(2 * ε_flat) := hwC.2; linarith [(abs_le.mp h1).1]
            have haes : AEStronglyMeasurable (fun z => ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2) (volume.restrict Dm) :=
              (((s5_weakGrad_spec (hv_ld _).1).1.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hDm_sub_dom le_rfl)).sub
                hg_cont.aestronglyMeasurable).norm.pow 2
            have hpt : ∀ z, ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2 ≤
                2 * ‖v_seq (φ (ψ (n + N₁))) z - (aNeg_seq (φ (ψ (n + N₁)))).eval z‖ ^ 2 +
                2 * ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2 := fun z => by
              have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq (φ (ψ (n + N₁))) z) ((aNeg_seq (φ (ψ (n + N₁)))).eval z) (g_lim z)
              nlinarith [norm_nonneg (v_seq (φ (ψ (n + N₁))) z - g_lim z),
                sq_nonneg (‖v_seq (φ (ψ (n + N₁))) z - (aNeg_seq (φ (ψ (n + N₁)))).eval z‖ - ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖)]
            have hint_lhs : IntegrableOn (fun z => ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2) Dm volume :=
              ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun z => by
                change ‖‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2‖ ≤ 2 * ‖v_seq (φ (ψ (n + N₁))) z - (aNeg_seq (φ (ψ (n + N₁)))).eval z‖ ^ 2 +
                  2 * ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
            have hle := integral_mono hint_lhs ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
            have hadd := integral_add (hint1.const_mul 2) (hint2.const_mul 2)
            rw [integral_const_mul, integral_const_mul] at hadd
            -- Bound ∫_{Dm} ‖aNeg - g_lim‖^2 = r^N ∫_{CapN} ‖d_pull - d_lim‖^2 ≤ r^N ∫_{B_1} ‖d_pull - d_lim‖^2!
            have hdiff_id : ∀ w, ‖(aNeg_seq (φ (ψ (n + N₁)))).eval (T w) - g_lim (T w)‖ ^ 2 =
                ‖(d_pull (φ (ψ (n + N₁)))).eval w - d_lim.eval w‖ ^ 2 := fun w => by
              have hTw_inv : r⁻¹ • R (T w - x₀) = w := by
                dsimp only [T]; rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
              have h1 : (d_pull (φ (ψ (n + N₁)))).eval w - d_lim.eval w =
                  R (g_lim (T w) - (aNeg_seq (φ (ψ (n + N₁)))).eval (T w)) := by
                dsimp only [d_pull, g_lim]
                rw [hTw_inv]
                simp only [s5_affinePull_eval, s5_affineSub_eval, map_sub, R.apply_symm_apply]
                dsimp only [T]; abel
              rw [h1, R.norm_map, norm_sub_rev]
            have h2_le : (∫ z in Dm, ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2) ≤
                r ^ N * ∫ w in Metric.ball (0 : Euc N) 1, ‖(d_pull (φ (ψ (n + N₁)))).eval w - d_lim.eval w‖ ^ 2 := by
              have hcov : (∫ z in T '' CapN, ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2) =
                  r ^ N * ∫ w in CapN, ‖(aNeg_seq (φ (ψ (n + N₁)))).eval (T w) - g_lim (T w)‖ ^ 2 := by
                simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr hCapN_meas
                  (f := fun z => ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2)
              rw [← hDm_eq, hcov]
              simp_rw [hdiff_id]
              refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_ (Eventually.of_forall fun _ => sq_nonneg _)
                (Eventually.of_forall (fun w hw => Metric.ball_subset_ball (by norm_num) hw.1))) (pow_nonneg (le_of_lt hr) N)
              exact ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont d_lim)).norm).pow 2).continuousOn.integrableOn_compact
                (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
            have hle' : (∫ z in Dm, ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2) ≤
                ∫ z in Dm, (2 * ‖v_seq (φ (ψ (n + N₁))) z - (aNeg_seq (φ (ψ (n + N₁)))).eval z‖ ^ 2 +
                  2 * ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2) := hle
            linarith [hle', hadd, h2_le]
          refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle_n ?_
          have h1 := (hkp_neg_tend.comp (hψ_comp.tendsto_atTop.comp (tendsto_add_atTop_nat N₁))).const_mul 2
          have h2 := ((hd_L2.comp (tendsto_add_atTop_nat N₁)).const_mul (r ^ N)).const_mul 2
          simpa using h1.add h2
        calc ∫⁻ _z in Dm ∩ A_inf, (⊤ : ℝ≥0∞)
            = ∫⁻ z in Dm ∩ A_inf, liminf (fun n => ENNReal.ofReal (‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2)) atTop :=
              lintegral_congr_ae (by filter_upwards [hae_top] with z hz; exact hz.liminf_eq.symm)
          _ ≤ liminf (fun n => ∫⁻ z in Dm ∩ A_inf, ENNReal.ofReal (‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2)) atTop :=
              lintegral_liminf_le' fun n => by
                have hn_ge : N₁ ≤ φ (ψ (n + N₁)) := le_trans (Nat.le_add_left N₁ n) (hψ_comp.id_le _)
                have hDm_sub_dom : Dm ⊆ Metric.ball (0 : Euc N) 1 \ K_seq (φ (ψ (n + N₁))) := fun z hz => by
                  rw [← hDm_eq] at hz; obtain ⟨w, hwC, rfl⟩ := hz
                  refine ⟨hBx_sub (Metric.ball_subset_closedBall (by rw [← hT_ball1]; exact ⟨w, Metric.ball_subset_ball (by norm_num) hwC.1, rfl⟩)), fun hK => ?_⟩
                  have h1 := (hN₁ _ hn_ge).2 w ⟨hK, Metric.ball_subset_ball (by norm_num) hwC.1⟩
                  have h2 : lastCoord hN w < -(2 * ε_flat) := hwC.2; linarith [(abs_le.mp h1).1]
                exact (((s5_weakGrad_spec (hv_ld _).1).1.1.aestronglyMeasurable.mono_measure
                  (Measure.restrict_mono (inter_subset_left.trans hDm_sub_dom) le_rfl)).sub hg_cont.aestronglyMeasurable).norm.pow 2
                  |>.aemeasurable.ennreal_ofReal
          _ ≤ liminf (fun n => ENNReal.ofReal (∫ z in Dm, ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2)) atTop := by
              refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
              have hn_ge : N₁ ≤ φ (ψ (n + N₁)) := le_trans (Nat.le_add_left N₁ n) (hψ_comp.id_le _)
              have hint1 := (hN₁ _ hn_ge).1.1
              have hint2 : IntegrableOn (fun z => ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2) Dm volume :=
                ((((s5_affine_eval_cont _).sub hg_cont).norm).pow 2).continuousOn.integrableOn_compact
                  (isCompact_closedBall x₀ r78) |>.mono_set (fun z hz => Metric.ball_subset_closedBall hz.1)
              have hDm_sub_dom : Dm ⊆ Metric.ball (0 : Euc N) 1 \ K_seq (φ (ψ (n + N₁))) := fun z hz => by
                rw [← hDm_eq] at hz; obtain ⟨w, hwC, rfl⟩ := hz
                refine ⟨hBx_sub (Metric.ball_subset_closedBall (by rw [← hT_ball1]; exact ⟨w, Metric.ball_subset_ball (by norm_num) hwC.1, rfl⟩)), fun hK => ?_⟩
                have h1 := (hN₁ _ hn_ge).2 w ⟨hK, Metric.ball_subset_ball (by norm_num) hwC.1⟩
                have h2 : lastCoord hN w < -(2 * ε_flat) := hwC.2; linarith [(abs_le.mp h1).1]
              have haes := (((s5_weakGrad_spec (hv_ld _).1).1.1.aestronglyMeasurable.mono_measure
                (Measure.restrict_mono hDm_sub_dom le_rfl)).sub hg_cont.aestronglyMeasurable).norm.pow 2
              have hint_Dm : IntegrableOn (fun z => ‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2) Dm volume :=
                ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun z => by
                  change ‖‖v_seq (φ (ψ (n + N₁))) z - g_lim z‖ ^ 2‖ ≤ 2 * ‖v_seq (φ (ψ (n + N₁))) z - (aNeg_seq (φ (ψ (n + N₁)))).eval z‖ ^ 2 +
                    2 * ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖ ^ 2
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq (φ (ψ (n + N₁))) z) ((aNeg_seq (φ (ψ (n + N₁)))).eval z) (g_lim z)
                  nlinarith [norm_nonneg (v_seq (φ (ψ (n + N₁))) z - g_lim z),
                    sq_nonneg (‖v_seq (φ (ψ (n + N₁))) z - (aNeg_seq (φ (ψ (n + N₁)))).eval z‖ - ‖(aNeg_seq (φ (ψ (n + N₁)))).eval z - g_lim z‖)])
              rw [ofReal_integral_eq_lintegral_ofReal hint_Dm (Eventually.of_forall fun _ => sq_nonneg _)]
              exact lintegral_mono_set inter_subset_left
          _ = 0 := by
              have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL2_g
              rw [ENNReal.ofReal_zero] at ht; exact ht.liminf_eq
      rw [setLIntegral_const, ENNReal.top_mul hDm_pos.ne'] at hfatou_top
      exact absurd (le_antisymm hfatou_top bot_le) ENNReal.top_ne_zero
    -- Since L k → ∞, pick N₂ with L k ≥ 1 for k ≥ N₂, normalize b_k := (L (k + N₂))⁻¹ • d_pull (k + N₂), extract subseq!
    obtain ⟨N₂, hN₂⟩ := (tendsto_atTop.mp hL_atTop 1).exists_forall_of_atTop
    let b_seq : ℕ → AffineMapN N := fun k => s5_affineSmul (L (k + N₂))⁻¹ (d_pull (k + N₂))
    have hL_ge1 : ∀ k, 1 ≤ L (k + N₂) := fun k => hN₂ (k + N₂) (Nat.le_add_left N₂ k)
    have hL_pos : ∀ k, 0 < L (k + N₂) := fun k => lt_of_lt_of_le zero_lt_one (hL_ge1 k)
    have hb_L2 : ∀ k, (∫ w in Metric.ball (0 : Euc N) 1, ‖(b_seq k).eval w‖ ^ 2) = 1 := fun k => by
      have heq : (fun w => ‖(b_seq k).eval w‖ ^ 2) = fun w => ((L (k + N₂))⁻¹) ^ 2 * ‖(d_pull (k + N₂)).eval w‖ ^ 2 := by
        ext w; rw [s5_affineSmul_eval, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hL_pos k)), mul_pow]
      rw [heq, integral_const_mul, inv_pow, ← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (hL_pos k)))
    obtain ⟨c_aff, hc_aff, haff⟩ := lemma_5_2_affine_norm_equiv hN zero_lt_one
    obtain ⟨ψ, a_tilde, hψ_mono, ha_tilde_rig, ha_tilde_tend⟩ := s5_rigid_seq_subseq b_seq
      (fun k => s5_affineSmul_isRigid _ (s5_affinePull_isRigid R x₀ r (s5_affineSub_isRigid ha_inf_rig (haNeg_rig _))))
      (le_of_lt hc_aff) (fun k => by
        have hbn := haff (b_seq k) 0 1 (Metric.ball (0 : Euc N) 1) zero_lt_one measurableSet_ball subset_rfl (by simp)
        rw [hb_L2 k, Real.sqrt_one, mul_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hbn
        have h0 := hbn.1 0 (Metric.mem_ball_self zero_lt_one)
        have hev0 : (b_seq k).eval 0 = (b_seq k).b := by ext i; simp [AffineMapN.eval, matMulEuc_apply]
        rw [hev0] at h0; exact ⟨hbn.2, h0⟩)
    let τ : ℕ → ℕ := fun k => ψ k + N₂
    have hτ_mono : StrictMono τ := fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N₂
    let v_tilde : ℕ → Euc N → Euc N := fun k w => (L (τ k))⁻¹ • R (v_seq (τ k) (T w) - (aNeg_seq (τ k)).eval (T w))
    have hb_unif := s5_affine_L2_tendsto (fun k => b_seq (ψ k)) a_tilde 0 zero_lt_one ha_tilde_tend
    have ha_tilde_L2 : (∫ w in Metric.ball (0 : Euc N) 1, ‖a_tilde.eval w‖ ^ 2) = 1 := by
      -- √(∫ ‖b_k‖^2) = 1 and ∫ ‖b_k - a_tilde‖^2 → 0 implies ∫ ‖a_tilde‖^2 = 1!
      have hdiff0 : Tendsto (fun k => ∫ w in Metric.ball (0 : Euc N) 1, (‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2)) atTop (𝓝 0) := by
        -- |‖u‖^2 - ‖v‖^2| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) ≤ ‖u - v‖ * (‖u - v‖ + 2 ‖v‖) ≤ ‖u - v‖^2 + 2 M_a ‖u - v‖
        have hM_a : ∃ M_a : ℝ, 0 ≤ M_a ∧ ∀ w ∈ Metric.ball (0 : Euc N) 1, ‖a_tilde.eval w‖ ≤ M_a := by
          obtain ⟨M_a, hMa⟩ := (isCompact_closedBall (0 : Euc N) 1).exists_bound_of_continuousOn (s5_affine_eval_cont a_tilde).continuousOn
          exact ⟨max M_a 0, le_max_right _ _, fun w hw => le_trans (hMa w (Metric.ball_subset_closedBall hw)) (le_max_left _ _)⟩
        obtain ⟨M_a, hMa_nn, hMa⟩ := hM_a
        have hB1_fin : volume (Metric.ball (0 : Euc N) 1) < ⊤ :=
          lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall 0 1).measure_lt_top
        have hunif_pt : ∀ k, ∀ w ∈ Metric.ball (0 : Euc N) 1,
            |‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2| ≤
              (frobNorm ((b_seq (ψ k)).A - a_tilde.A) + ‖(b_seq (ψ k)).b - a_tilde.b‖) *
                ((frobNorm ((b_seq (ψ k)).A - a_tilde.A) + ‖(b_seq (ψ k)).b - a_tilde.b‖) + 2 * M_a) := fun k w hw => by
          have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
          have hd_le : ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ≤ frobNorm ((b_seq (ψ k)).A - a_tilde.A) + ‖(b_seq (ψ k)).b - a_tilde.b‖ := by
            rw [← s5_affineSub_eval]
            calc ‖matMulEuc ((b_seq (ψ k)).A - a_tilde.A) w + ((b_seq (ψ k)).b - a_tilde.b)‖
                ≤ ‖matMulEuc ((b_seq (ψ k)).A - a_tilde.A) w‖ + ‖(b_seq (ψ k)).b - a_tilde.b‖ := norm_add_le _ _
              _ ≤ frobNorm ((b_seq (ψ k)).A - a_tilde.A) * ‖w‖ + ‖(b_seq (ψ k)).b - a_tilde.b‖ := add_le_add (s5_matMulEuc_norm_le _ _) le_rfl
              _ ≤ frobNorm ((b_seq (ψ k)).A - a_tilde.A) + ‖(b_seq (ψ k)).b - a_tilde.b‖ := by
                  have hnn_f : 0 ≤ frobNorm ((b_seq (ψ k)).A - a_tilde.A) := Real.sqrt_nonneg _
                  nlinarith
          have htri := le_trans (abs_norm_sub_norm_le ((b_seq (ψ k)).eval w) (a_tilde.eval w)) hd_le
          have hsum : ‖(b_seq (ψ k)).eval w‖ + ‖a_tilde.eval w‖ ≤
              (frobNorm ((b_seq (ψ k)).A - a_tilde.A) + ‖(b_seq (ψ k)).b - a_tilde.b‖) + 2 * M_a := by
            linarith [hMa w hw, (abs_le.mp htri).2]
          rw [show ‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2 =
            (‖(b_seq (ψ k)).eval w‖ - ‖a_tilde.eval w‖) * (‖(b_seq (ψ k)).eval w‖ + ‖a_tilde.eval w‖) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul htri hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        refine squeeze_zero_norm (a := fun k => (volume (Metric.ball (0 : Euc N) 1)).toReal *
            ((frobNorm ((b_seq (ψ k)).A - a_tilde.A) + ‖(b_seq (ψ k)).b - a_tilde.b‖) *
              ((frobNorm ((b_seq (ψ k)).A - a_tilde.A) + ‖(b_seq (ψ k)).b - a_tilde.b‖) + 2 * M_a))) (fun k => ?_) ?_
        · have hint_d : IntegrableOn (fun w => |‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2|) (Metric.ball (0 : Euc N) 1) volume :=
            ((((s5_affine_eval_cont _).norm.pow 2).sub ((s5_affine_eval_cont a_tilde).norm.pow 2)).abs).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
          calc ‖∫ w in Metric.ball (0 : Euc N) 1, (‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2)‖
              ≤ ∫ w in Metric.ball (0 : Euc N) 1, |‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2| :=
                (norm_integral_le_integral_norm _).trans_eq (by simp [Real.norm_eq_abs])
            _ ≤ _ := by
                have hle := setIntegral_mono_on hint_d (integrableOn_const (hs := hB1_fin.ne)) measurableSet_ball (hunif_pt k)
                simpa [setIntegral_const, smul_eq_mul, Measure.real] using hle
        · have ht := (ha_tilde_tend.mul (ha_tilde_tend.add (tendsto_const_nhds (x := 2 * M_a)))).const_mul (volume (Metric.ball (0 : Euc N) 1)).toReal
          simpa using ht
      have hconst_diff : ∀ k, (∫ w in Metric.ball (0 : Euc N) 1, (‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2)) =
          1 - ∫ w in Metric.ball (0 : Euc N) 1, ‖a_tilde.eval w‖ ^ 2 := fun k => by
        have hint1 : IntegrableOn (fun w => ‖(b_seq (ψ k)).eval w‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume :=
          ((s5_affine_eval_cont _).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
        have hint2 : IntegrableOn (fun w => ‖a_tilde.eval w‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume :=
          ((s5_affine_eval_cont a_tilde).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
        rw [integral_sub hint1 hint2, hb_L2 (ψ k)]
      rw [show (fun k => ∫ w in Metric.ball (0 : Euc N) 1, (‖(b_seq (ψ k)).eval w‖ ^ 2 - ‖a_tilde.eval w‖ ^ 2)) =
        fun _ => 1 - ∫ w in Metric.ball (0 : Euc N) 1, ‖a_tilde.eval w‖ ^ 2 from funext hconst_diff] at hdiff0
      have h0 := tendsto_nhds_unique hdiff0 (tendsto_const_nhds (x := 1 - ∫ w in Metric.ball (0 : Euc N) 1, ‖a_tilde.eval w‖ ^ 2))
      linarith
    refine ⟨τ, a_tilde, v_tilde, hτ_mono, ha_tilde_rig, ha_tilde_L2,
      fun k => (hbuild_v (τ k) (aNeg_seq (τ k)) (L (τ k)) (hL_pos (ψ k)) (haNeg_rig _)).1, ?_, ?_, ?_, ?_, ?_⟩
    · refine squeeze_zero (fun _ => integral_nonneg fun _ => s5_frobNormSq_nonneg _)
        (fun k => (hbuild_v (τ k) (aNeg_seq (τ k)) (L (τ k)) (hL_pos (ψ k)) (haNeg_rig _)).2) ?_
      have hLinv : Tendsto (fun k => ((L (τ k))⁻¹ * r) ^ 2 * r ^ (-(N : ℤ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => (L (τ k))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (hL_atTop.comp hτ_mono.tendsto_atTop)
        simpa using ((h1.mul_const r).pow 2).mul_const (r ^ (-(N : ℤ)))
      simpa using hLinv.mul (hstrain.comp hτ_mono.tendsto_atTop)
    · -- Integrability on CapP
      filter_upwards [hτ_mono.tendsto_atTop.eventually (hint_cap (T '' C_pos) hCp_cpct (hCp_sub.trans hUm_B1K) a_inf),
        hτ_mono.tendsto_atTop.eventually hK_flat_ev] with k hk hfl
      have hpull := (s5_integrableOn_affine_sim R x₀ hr hCapP_meas
        (f := fun z => ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2)).mp (hk.mono_set (Set.image_mono hCapP_sub))
      have hint1 : IntegrableOn (fun w => ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2) CapP volume := by
        have heq : (fun w => ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2) =
            fun w => ((L (τ k))⁻¹) ^ 2 * ‖v_seq (τ k) (T w) - a_inf.eval (T w)‖ ^ 2 := by
          ext w
          have hsub_eq : v_tilde k w - (b_seq (ψ k)).eval w = (L (τ k))⁻¹ • R (v_seq (τ k) (T w) - a_inf.eval (T w)) := by
            dsimp only [v_tilde, b_seq, d_pull, τ]
            rw [s5_affineSmul_eval, s5_affinePull_eval, s5_affineSub_eval, ← smul_sub, ← map_sub]
            congr 2; abel
          rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hL_pos (ψ k))), R.norm_map, mul_pow]
        rw [heq]; exact hpull.const_mul _
      have hint2 : IntegrableOn (fun w => ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2) CapP volume :=
        ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a_tilde)).norm).pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (7 / 8)) |>.mono_set (fun w hw => Metric.ball_subset_closedBall hw.1)
      have hCapP_sub_dom : CapP ⊆ Metric.ball (0 : Euc N) 1 \ K_loc (τ k) := fun w ⟨hwB, hwz⟩ =>
        ⟨Metric.ball_subset_ball (by norm_num) hwB, fun hwK => by
          have h1 := hfl w hwK
          have h2 : 2 * ε_flat < lastCoord hN w := hwz
          linarith [(abs_le.mp h1).2]⟩
      have haes : AEStronglyMeasurable (fun w => ‖v_tilde k w - a_tilde.eval w‖ ^ 2) (volume.restrict CapP) :=
        (((s5_weakGrad_spec (hbuild_v (τ k) (aNeg_seq (τ k)) (L (τ k)) (hL_pos (ψ k)) (haNeg_rig _)).1.1).1.1.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hCapP_sub_dom le_rfl)).sub (s5_affine_eval_cont a_tilde).aestronglyMeasurable).norm.pow 2
      exact ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun w => by
        change ‖‖v_tilde k w - a_tilde.eval w‖ ^ 2‖ ≤ 2 * ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2 + 2 * ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri := norm_sub_le_norm_sub_add_norm_sub (v_tilde k w) ((b_seq (ψ k)).eval w) (a_tilde.eval w)
        nlinarith [norm_nonneg (v_tilde k w - a_tilde.eval w),
          sq_nonneg (‖v_tilde k w - (b_seq (ψ k)).eval w‖ - ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖)])
    · -- Integrability on CapN
      filter_upwards [hτ_mono.tendsto_atTop.eventually hkp_neg] with k hk
      have hpull := (s5_integrableOn_affine_sim R x₀ hr hCapN_meas
        (f := fun z => ‖v_seq (τ k) z - (aNeg_seq (τ k)).eval z‖ ^ 2)).mp (by rw [hDm_eq]; exact hk.1)
      have heq : (fun w => ‖v_tilde k w‖ ^ 2) = fun w => ((L (τ k))⁻¹) ^ 2 * ‖v_seq (τ k) (T w) - (aNeg_seq (τ k)).eval (T w)‖ ^ 2 := by
        ext w; dsimp only [v_tilde]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hL_pos (ψ k))), R.norm_map, mul_pow]
      rw [heq]; exact hpull.const_mul _
    · -- L^2 convergence on CapP
      refine squeeze_zero' (g := fun k =>
          2 * (((L (τ k))⁻¹) ^ 2 * r ^ (-(N : ℤ)) * ∫ z in T '' C_pos, ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2) +
          2 * ∫ w in Metric.ball (0 : Euc N) 1, ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2)
        (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ ?_
      · filter_upwards [hτ_mono.tendsto_atTop.eventually (hint_cap (T '' C_pos) hCp_cpct (hCp_sub.trans hUm_B1K) a_inf),
          hτ_mono.tendsto_atTop.eventually hK_flat_ev] with k hk hfl
        have hpull := (s5_integrableOn_affine_sim R x₀ hr hCapP_meas
          (f := fun z => ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2)).mp (hk.mono_set (Set.image_mono hCapP_sub))
        have hsub_eq : ∀ w, ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2 = ((L (τ k))⁻¹) ^ 2 * ‖v_seq (τ k) (T w) - a_inf.eval (T w)‖ ^ 2 := fun w => by
          have h1 : v_tilde k w - (b_seq (ψ k)).eval w = (L (τ k))⁻¹ • R (v_seq (τ k) (T w) - a_inf.eval (T w)) := by
            dsimp only [v_tilde, b_seq, d_pull, τ]
            rw [s5_affineSmul_eval, s5_affinePull_eval, s5_affineSub_eval, ← smul_sub, ← map_sub]
            congr 2; abel
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hL_pos (ψ k))), R.norm_map, mul_pow]
        have hint1 : IntegrableOn (fun w => ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2) CapP volume := by
          rw [show (fun w => ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2) = _ from funext hsub_eq]
          exact hpull.const_mul _
        have hint2 : IntegrableOn (fun w => ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2) CapP volume :=
          ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a_tilde)).norm).pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 (7 / 8)) |>.mono_set (fun w hw => Metric.ball_subset_closedBall hw.1)
        have hCapP_sub_dom : CapP ⊆ Metric.ball (0 : Euc N) 1 \ K_loc (τ k) := fun w ⟨hwB, hwz⟩ =>
          ⟨Metric.ball_subset_ball (by norm_num) hwB, fun hwK => by
            have h1 := hfl w hwK
            have h2 : 2 * ε_flat < lastCoord hN w := hwz
            linarith [(abs_le.mp h1).2]⟩
        have haes : AEStronglyMeasurable (fun w => ‖v_tilde k w - a_tilde.eval w‖ ^ 2) (volume.restrict CapP) :=
          (((s5_weakGrad_spec (hbuild_v (τ k) (aNeg_seq (τ k)) (L (τ k)) (hL_pos (ψ k)) (haNeg_rig _)).1.1).1.1.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hCapP_sub_dom le_rfl)).sub (s5_affine_eval_cont a_tilde).aestronglyMeasurable).norm.pow 2
        have hpt : ∀ w, ‖v_tilde k w - a_tilde.eval w‖ ^ 2 ≤
            2 * ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2 + 2 * ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2 := fun w => by
          have htri := norm_sub_le_norm_sub_add_norm_sub (v_tilde k w) ((b_seq (ψ k)).eval w) (a_tilde.eval w)
          nlinarith [norm_nonneg (v_tilde k w - a_tilde.eval w),
            sq_nonneg (‖v_tilde k w - (b_seq (ψ k)).eval w‖ - ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖)]
        have hint_lhs : IntegrableOn (fun w => ‖v_tilde k w - a_tilde.eval w‖ ^ 2) CapP volume :=
          ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun w => by
            change ‖‖v_tilde k w - a_tilde.eval w‖ ^ 2‖ ≤ 2 * ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2 + 2 * ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt w)
        have hle := integral_mono hint_lhs ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
        have hadd := integral_add (hint1.const_mul 2) (hint2.const_mul 2)
        rw [integral_const_mul, integral_const_mul] at hadd
        have h1_le : (∫ w in CapP, ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2) ≤
            ((L (τ k))⁻¹) ^ 2 * r ^ (-(N : ℤ)) * ∫ z in T '' C_pos, ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2 := by
          rw [show (fun w => ‖v_tilde k w - (b_seq (ψ k)).eval w‖ ^ 2) = _ from funext hsub_eq, integral_const_mul]
          have hcov : (∫ z in T '' CapP, ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2) =
              r ^ N * ∫ w in CapP, ‖v_seq (τ k) (T w) - a_inf.eval (T w)‖ ^ 2 := by
            simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr hCapP_meas (f := fun z => ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2)
          have hinv : (∫ w in CapP, ‖v_seq (τ k) (T w) - a_inf.eval (T w)‖ ^ 2) =
              r ^ (-(N : ℤ)) * ∫ z in T '' CapP, ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2 := by
            rw [hcov, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr))]
          rw [hinv, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hk (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (Set.image_mono hCapP_sub)))
            (mul_nonneg (sq_nonneg _) (zpow_nonneg (le_of_lt hr) _))
        have h2_le : (∫ w in CapP, ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2) ≤
            ∫ w in Metric.ball (0 : Euc N) 1, ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2 :=
          setIntegral_mono_set
            (((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a_tilde)).norm).pow 2).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall)
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun w hw => Metric.ball_subset_ball (by norm_num) hw.1)
        simp only [Pi.add_apply] at hle hadd
        linarith [hle, hadd, h1_le, h2_le]
      · have h1 : Tendsto (fun k => 2 * (((L (τ k))⁻¹) ^ 2 * r ^ (-(N : ℤ)) * ∫ z in T '' C_pos, ‖v_seq (τ k) z - a_inf.eval z‖ ^ 2)) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun k => ((L (τ k))⁻¹) ^ 2 * r ^ (-(N : ℤ))) atTop (𝓝 0) := by
            simpa using ((tendsto_inv_atTop_zero.comp (hL_atTop.comp hτ_mono.tendsto_atTop)).pow 2).mul_const (r ^ (-(N : ℤ)))
          simpa using (ht1.mul (hUm_L2.comp hτ_mono.tendsto_atTop)).const_mul 2
        have h2 : Tendsto (fun k => 2 * ∫ w in Metric.ball (0 : Euc N) 1, ‖(b_seq (ψ k)).eval w - a_tilde.eval w‖ ^ 2) atTop (𝓝 0) := by
          simpa using hb_unif.const_mul 2
        simpa using h1.add h2
    · -- L^2 convergence on CapN
      refine squeeze_zero'
        (g := fun k => ((L (τ k))⁻¹) ^ 2 * r ^ (-(N : ℤ)) * ∫ z in Dm, ‖v_seq (τ k) z - (aNeg_seq (τ k)).eval z‖ ^ 2)
        (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (Eventually.of_forall fun k => ?_) ?_
      · have heq : (∫ w in CapN, ‖v_tilde k w‖ ^ 2) =
            ((L (τ k))⁻¹) ^ 2 * r ^ (-(N : ℤ)) * ∫ z in Dm, ‖v_seq (τ k) z - (aNeg_seq (τ k)).eval z‖ ^ 2 := by
          have h1 : (fun w => ‖v_tilde k w‖ ^ 2) = fun w => ((L (τ k))⁻¹) ^ 2 * ‖v_seq (τ k) (T w) - (aNeg_seq (τ k)).eval (T w)‖ ^ 2 := by
            ext w; dsimp only [v_tilde]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hL_pos (ψ k))), R.norm_map, mul_pow]
          rw [h1, integral_const_mul]
          have hcov : (∫ z in Dm, ‖v_seq (τ k) z - (aNeg_seq (τ k)).eval z‖ ^ 2) =
              r ^ N * ∫ w in CapN, ‖v_seq (τ k) (T w) - (aNeg_seq (τ k)).eval (T w)‖ ^ 2 := by
            rw [← hDm_eq]
            simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr hCapN_meas (f := fun z => ‖v_seq (τ k) z - (aNeg_seq (τ k)).eval z‖ ^ 2)
          rw [mul_assoc]; congr 1
          rw [hcov, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr))]
        exact le_of_eq heq
      · have h1 : Tendsto (fun k => ((L (τ k))⁻¹) ^ 2 * r ^ (-(N : ℤ))) atTop (𝓝 0) := by
          simpa using ((tendsto_inv_atTop_zero.comp (hL_atTop.comp hτ_mono.tendsto_atTop)).pow 2).mul_const (r ^ (-(N : ℤ)))
        simpa using h1.mul (hkp_neg_tend.comp hτ_mono.tendsto_atTop)
  · -- Case 2: v_inf = a_l.eval a.e. on U_l with a_l ≠ a_inf! No subsequence needed (τ = id)!
    have ha_ne : a_l ≠ a_inf := by
      intro heq; subst heq
      obtain ⟨yl, hyl⟩ := hUl_conn.nonempty
      let C_l := connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) yl
      have hB1K_inf_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K_inf) := by
        obtain ⟨_, F, hF_cl, hKF⟩ := hK_inf_cl
        have h1 : Metric.ball (0 : Euc N) 1 \ K_inf = Metric.ball (0 : Euc N) 1 \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
        rw [h1]; exact Metric.isOpen_ball.sdiff hF_cl
      have hCl_open : IsOpen C_l := hB1K_inf_open.connectedComponentIn
      have hCl_conn : IsConnected C_l := isConnected_connectedComponentIn_iff.mpr (hUl_B1K hyl)
      have hCl_sub : C_l ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := connectedComponentIn_subset _ yl
      have hUl_in_Cl : U_l ⊆ C_l := hUl_conn.2.subset_connectedComponentIn hyl hUl_B1K
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hUl_open yl hyl
      rcases s5_component_rigid_dichotomy hN ext hv_ld hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv
          hCl_open hCl_conn hCl_sub with hnull | ⟨a_c, _, hCl_A, hCl_v, _⟩
      · have h1 : volume (Metric.ball yl ρ \ A_inf) = 0 := measure_mono_null (Set.sdiff_subset_sdiff_left (hρ_sub.trans hUl_in_Cl)) hnull
        have h2 : volume (Metric.ball yl ρ ∩ A_inf) = 0 := measure_mono_null (inter_subset_inter_left _ hρ_sub) hUl_A
        have h0 : volume (Metric.ball yl ρ) = 0 :=
          measure_mono_null (fun z hz => by by_cases hA : z ∈ A_inf; exact Or.inr ⟨hz, hA⟩; exact Or.inl ⟨hz, hA⟩) (measure_union_null h1 h2)
        exact (Metric.isOpen_ball.measure_pos volume ⟨yl, Metric.mem_ball_self hρ⟩).ne' h0
      · have heq_ac : a_c = a_l := s5_affine_eq_of_ae_eq_pos_vol hN hρ measurableSet_ball subset_rfl
          (Metric.isOpen_ball.measure_pos volume ⟨yl, Metric.mem_ball_self hρ⟩)
          (by filter_upwards [ae_restrict_of_ae_restrict_of_subset (hρ_sub.trans hUl_in_Cl) hCl_v,
                ae_restrict_of_ae_restrict_of_subset hρ_sub hUl_v] with z h1 h2; rw [← h1, h2])
        subst heq_ac
        have hyl_P : yl ∈ P_pos := by rw [hP_def]; exact ⟨hUl_B1K hyl, hCl_A, hCl_v⟩
        exact (hUl_sub hyl).2 (Or.inr hyl_P)
    let d_pull : AffineMapN N := s5_affinePull R x₀ r (s5_affineSub a_inf a_l)
    let L : ℝ := Real.sqrt (∫ w in Metric.ball (0 : Euc N) 1, ‖d_pull.eval w‖ ^ 2)
    have hL_pos : 0 < L := by
      refine Real.sqrt_pos.mpr ?_
      have hnn : 0 ≤ ∫ w in Metric.ball (0 : Euc N) 1, ‖d_pull.eval w‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      refine lt_of_le_of_ne hnn fun h0 => ha_ne ?_
      have hint_d : IntegrableOn (fun w => ‖d_pull.eval w‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume :=
        ((s5_affine_eval_cont d_pull).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
      have hae0 : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc N) 1)), ‖d_pull.eval w‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint_d).mp h0.symm
      have hae_eval : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc N) 1)), d_pull.eval w = (⟨0, 0⟩ : AffineMapN N).eval w := by
        filter_upwards [hae0] with w hw
        have hnw : ‖d_pull.eval w‖ = 0 := by nlinarith [norm_nonneg (d_pull.eval w)]
        rw [norm_eq_zero.mp hnw]; ext i; simp [AffineMapN.eval, matMulEuc_apply]
      have hd0 : d_pull = ⟨0, 0⟩ := s5_affine_eq_of_ae_eq_pos_vol hN zero_lt_one measurableSet_ball subset_rfl
        (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩) hae_eval
      have hall : ∀ z : Euc N, a_l.eval z = a_inf.eval z := fun z => by
        let w : Euc N := r⁻¹ • R (z - x₀)
        have hTw : T w = z := by dsimp only [T, w]; rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]
        have hev : d_pull.eval w = 0 := by rw [hd0]; ext i; simp [AffineMapN.eval, matMulEuc_apply]
        dsimp only [d_pull] at hev
        rw [s5_affinePull_eval, s5_affineSub_eval, show x₀ + r • R.symm w = z from hTw] at hev
        have hsub0 : a_inf.eval z - a_l.eval z = 0 := R.injective (by simpa using hev)
        exact (sub_eq_zero.mp hsub0).symm
      exact s5_affine_eq_of_ae_eq_pos_vol hN zero_lt_one measurableSet_ball subset_rfl
        (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩) (Eventually.of_forall hall)
    let a_tilde : AffineMapN N := s5_affineSmul L⁻¹ d_pull
    let v_tilde : ℕ → Euc N → Euc N := fun k w => L⁻¹ • R (v_seq k (T w) - a_l.eval (T w))
    have ha_tilde_rig : a_tilde.IsRigid :=
      s5_affineSmul_isRigid _ (s5_affinePull_isRigid R x₀ r (s5_affineSub_isRigid ha_inf_rig ha_l_rig))
    have ha_tilde_L2 : (∫ w in Metric.ball (0 : Euc N) 1, ‖a_tilde.eval w‖ ^ 2) = 1 := by
      have heq : (fun w => ‖a_tilde.eval w‖ ^ 2) = fun w => (L⁻¹) ^ 2 * ‖d_pull.eval w‖ ^ 2 := by
        ext w; rw [s5_affineSmul_eval, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), mul_pow]
      rw [heq, integral_const_mul, inv_pow, ← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hL_pos))
    have hv_sub_a : ∀ k w, ‖v_tilde k w - a_tilde.eval w‖ ^ 2 = (L⁻¹) ^ 2 * ‖v_seq k (T w) - a_inf.eval (T w)‖ ^ 2 := fun k w => by
      have h1 : v_tilde k w - a_tilde.eval w = L⁻¹ • R (v_seq k (T w) - a_inf.eval (T w)) := by
        dsimp only [v_tilde, a_tilde, d_pull]
        rw [s5_affineSmul_eval, s5_affinePull_eval, s5_affineSub_eval, ← smul_sub, ← map_sub]; congr 2; abel
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), R.norm_map, mul_pow]
    have hv_norm : ∀ k w, ‖v_tilde k w‖ ^ 2 = (L⁻¹) ^ 2 * ‖v_seq k (T w) - a_l.eval (T w)‖ ^ 2 := fun k w => by
      dsimp only [v_tilde]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), R.norm_map, mul_pow]
    refine ⟨id, a_tilde, v_tilde, strictMono_id, ha_tilde_rig, ha_tilde_L2,
      fun k => (hbuild_v k a_l L hL_pos ha_l_rig).1, ?_, ?_, ?_, ?_, ?_⟩
    · refine squeeze_zero (fun _ => integral_nonneg fun _ => s5_frobNormSq_nonneg _)
        (fun k => (hbuild_v k a_l L hL_pos ha_l_rig).2) ?_
      simpa using hstrain.const_mul ((L⁻¹ * r) ^ 2 * r ^ (-(N : ℤ)))
    · filter_upwards [hint_cap (T '' C_pos) hCp_cpct (hCp_sub.trans hUm_B1K) a_inf] with k hk
      rw [show (fun w => ‖v_tilde k w - a_tilde.eval w‖ ^ 2) = _ from funext (hv_sub_a k)]
      exact ((s5_integrableOn_affine_sim R x₀ hr hCapP_meas (f := fun z => ‖v_seq k z - a_inf.eval z‖ ^ 2)).mp
        (hk.mono_set (Set.image_mono hCapP_sub))).const_mul _
    · filter_upwards [hint_cap (T '' C_neg) hCn_cpct (hCn_sub.trans hUl_B1K) a_l] with k hk
      rw [show (fun w => ‖v_tilde k w‖ ^ 2) = _ from funext (hv_norm k)]
      exact ((s5_integrableOn_affine_sim R x₀ hr hCapN_meas (f := fun z => ‖v_seq k z - a_l.eval z‖ ^ 2)).mp
        (hk.mono_set (Set.image_mono hCapN_sub))).const_mul _
    · refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
        (by simpa using hUm_L2.const_mul ((L⁻¹) ^ 2 * r ^ (-(N : ℤ))))
      filter_upwards [hint_cap (T '' C_pos) hCp_cpct (hCp_sub.trans hUm_B1K) a_inf] with k hk
      rw [show (fun w => ‖v_tilde k w - a_tilde.eval w‖ ^ 2) = _ from funext (hv_sub_a k), integral_const_mul]
      have hcov : (∫ z in T '' CapP, ‖v_seq k z - a_inf.eval z‖ ^ 2) =
          r ^ N * ∫ w in CapP, ‖v_seq k (T w) - a_inf.eval (T w)‖ ^ 2 := by
        simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr hCapP_meas (f := fun z => ‖v_seq k z - a_inf.eval z‖ ^ 2)
      have hinv : (∫ w in CapP, ‖v_seq k (T w) - a_inf.eval (T w)‖ ^ 2) =
          r ^ (-(N : ℤ)) * ∫ z in T '' CapP, ‖v_seq k z - a_inf.eval z‖ ^ 2 := by
        rw [hcov, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr))]
      rw [hinv, ← mul_assoc, zpow_neg, zpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hk (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (Set.image_mono hCapP_sub)))
        (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hr) _)))
    · have hUl_L2_Cn := hUl_L2 (T '' C_neg) hCn_cpct hCn_sub
      refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
        (by simpa using hUl_L2_Cn.const_mul ((L⁻¹) ^ 2 * r ^ (-(N : ℤ))))
      filter_upwards [hint_cap (T '' C_neg) hCn_cpct (hCn_sub.trans hUl_B1K) a_l] with k hk
      rw [show (fun w => ‖v_tilde k w‖ ^ 2) = _ from funext (hv_norm k), integral_const_mul]
      have hcov : (∫ z in T '' CapN, ‖v_seq k z - a_l.eval z‖ ^ 2) =
          r ^ N * ∫ w in CapN, ‖v_seq k (T w) - a_l.eval (T w)‖ ^ 2 := by
        simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr hCapN_meas (f := fun z => ‖v_seq k z - a_l.eval z‖ ^ 2)
      have hinv : (∫ w in CapN, ‖v_seq k (T w) - a_l.eval (T w)‖ ^ 2) =
          r ^ (-(N : ℤ)) * ∫ z in T '' CapN, ‖v_seq k z - a_l.eval z‖ ^ 2 := by
        rw [hcov, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr))]
      rw [hinv, ← mul_assoc, zpow_neg, zpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hk (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (Set.image_mono hCapN_sub)))
        (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hr) _)))

/-- Helper: Step 3 simultaneous renormalization across a finite set `S` of good Vitali balls
by `Finset.induction_on S`, producing a single `StrictMono` subsequence `σ`. -/
private lemma s5_unified_renorm_finset {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K_seq : ℕ → Set (Euc N)} {v_seq : ℕ → Euc N → Euc N}
    {K_inf A_inf P_pos : Set (Euc N)} {v_inf : Euc N → Euc N} {a_inf : AffineMapN N}
    (ha_inf_rig : a_inf.IsRigid)
    (hK_cl : ∀ k, IsRelClosedIn (K_seq k) (Metric.ball (0 : Euc N) 1))
    (hv_ld : ∀ k, InLD (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k))
    (hstrain : Tendsto (fun k => ∫ z in Metric.ball (0 : Euc N) 1 \ K_seq k,
      frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) z)) atTop (𝓝 0))
    (hK_inf_cl : IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1))
    (hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ z ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist z y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ z ∈ K_seq k, dist z y < ε))
    (hA_meas : MeasurableSet A_inf)
    (hA_inf : ∀ᵐ z ∂(volume.restrict A_inf), Tendsto (fun k => ‖v_seq k z‖) atTop atTop)
    (hv_conv : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
      Tendsto (fun k => v_seq k z) atTop (𝓝 (v_inf z)))
    (hP_def : P_pos = { y ∈ Metric.ball (0 : Euc N) 1 \ K_inf |
      volume (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ∩ A_inf) = 0 ∧
      ∀ᵐ z ∂(volume.restrict (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y)), v_inf z = a_inf.eval z })
    (S : Finset (Euc N)) (rad : Euc N → ℝ) (ν : Euc N → Euc N) (R : Euc N → (Euc N ≃ₗᵢ[ℝ] Euc N))
    (U_m U_l : Euc N → Set (Euc N)) (ε_flat : ℝ)
    (hε0 : 0 < ε_flat) (hε_sm : ε_flat < 1 / 40)
    (hS_good : ∀ x ∈ S,
      0 < rad x ∧ ‖ν x‖ = 1 ∧ R x (ν x) = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) ∧
      Metric.closedBall x (rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧
      (∀ᶠ k in atTop, ∀ w ∈ (fun w => x + rad x • (R x).symm w) ⁻¹' K_seq k ∩ Metric.ball (0 : Euc N) 1,
        |lastCoord hN w| ≤ ε_flat) ∧
      IsOpen (U_m x) ∧ IsConnected (U_m x) ∧ U_m x ⊆ P_pos ∧
      IsOpen (U_l x) ∧ IsConnected (U_l x) ∧ U_l x ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
      (fun w => x + rad x • (R x).symm w) '' (Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | (3 / 2 : ℝ) * ε_flat ≤ lastCoord hN w }) ⊆ U_m x ∧
      (fun w => x + rad x • (R x).symm w) '' (Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w ≤ -((3 / 2 : ℝ) * ε_flat) }) ⊆ U_l x) :
    let CapP := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | 2 * ε_flat < lastCoord hN w }
    let CapN := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w < -(2 * ε_flat) }
    ∃ (σ : ℕ → ℕ) (a_tilde : Euc N → AffineMapN N) (v_tilde : Euc N → ℕ → Euc N → Euc N),
      StrictMono σ ∧
      ∀ x ∈ S,
        let K_loc := fun k => (fun w => x + rad x • (R x).symm w) ⁻¹' K_seq (σ k) ∩ Metric.ball (0 : Euc N) 1
        (a_tilde x).IsRigid ∧
        (∫ w in Metric.ball (0 : Euc N) 1, ‖(a_tilde x).eval w‖ ^ 2) = 1 ∧
        (∀ k, InLD (v_tilde x k) (Metric.ball (0 : Euc N) 1 \ K_loc k)) ∧
        Tendsto (fun k => ∫ w in Metric.ball (0 : Euc N) 1 \ K_loc k,
          frobNormSq (symGrad (v_tilde x k) (Metric.ball (0 : Euc N) 1 \ K_loc k) w)) atTop (𝓝 0) ∧
        (∀ᶠ k in atTop, IntegrableOn (fun w => ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) CapP volume) ∧
        (∀ᶠ k in atTop, IntegrableOn (fun w => ‖v_tilde x k w‖ ^ 2) CapN volume) ∧
        Tendsto (fun k => ∫ w in CapP, ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ w in CapN, ‖v_tilde x k w‖ ^ 2) atTop (𝓝 0) := by
  intro CapP CapN
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨id, fun _ => ⟨0, 0⟩, fun _ _ _ => 0, strictMono_id, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert x t hxt ih =>
    obtain ⟨σ_t, a_t, v_t, hσ_mono, ht_prop⟩ :=
      ih (fun y hy => hS_good y (Finset.mem_insert_of_mem hy))
    have hx := hS_good x (Finset.mem_insert_self x t)
    obtain ⟨τ, a_x, v_x, hτ_mono, hax_rig, hax_L2, hvx_ld, hvx_str, hvx_ip, hvx_in, hvx_p, hvx_n⟩ :=
      s5_renorm_one_ball hN ext (K_seq := fun k => K_seq (σ_t k)) (v_seq := fun k => v_seq (σ_t k))
        ha_inf_rig (fun k => hK_cl (σ_t k)) (fun k => hv_ld (σ_t k))
        (hstrain.comp hσ_mono.tendsto_atTop) hK_inf_cl
        (fun C hC hCB ε hε => hσ_mono.tendsto_atTop.eventually (hHaus C hC hCB ε hε))
        hA_meas
        (by filter_upwards [hA_inf] with z hz; exact hz.comp hσ_mono.tendsto_atTop)
        (by filter_upwards [hv_conv] with z hz; exact hz.comp hσ_mono.tendsto_atTop)
        hP_def (R x) hx.1 hx.2.1 hx.2.2.1 hε0 hε_sm hx.2.2.2.1
        (hσ_mono.tendsto_atTop.eventually hx.2.2.2.2.1)
        hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.1
        hx.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.2.1
        hx.2.2.2.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨σ_t ∘ τ, fun y => if y = x then a_x else a_t y, fun y k => if y = x then v_x k else v_t y (τ k),
      hσ_mono.comp hτ_mono, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hyt
    · simp only [↓reduceIte]
      exact ⟨hax_rig, hax_L2, hvx_ld, hvx_str, hvx_ip, hvx_in, hvx_p, hvx_n⟩
    · have hne : y ≠ x := fun h => hxt (h ▸ hyt)
      simp only [hne, ↓reduceIte]
      have hy_p := ht_prop y hyt
      exact ⟨hy_p.1, hy_p.2.1, fun k => hy_p.2.2.1 (τ k),
        hy_p.2.2.2.1.comp hτ_mono.tendsto_atTop,
        hτ_mono.tendsto_atTop.eventually hy_p.2.2.2.2.1,
        hτ_mono.tendsto_atTop.eventually hy_p.2.2.2.2.2.1,
        hy_p.2.2.2.2.2.2.1.comp hτ_mono.tendsto_atTop,
        hy_p.2.2.2.2.2.2.2.comp hτ_mono.tendsto_atTop⟩

/-- Uniqueness of the measure-theoretic inner unit normal `HasInnerUnitNormal Q x ν`. -/
private lemma s5_innerUnitNormal_unique {N : ℕ} (_hN : 2 ≤ N) {Q : Set (Euc N)} {x ν₁ ν₂ : Euc N}
    (h1 : HasInnerUnitNormal Q x ν₁) (h2 : HasInnerUnitNormal Q x ν₂) : ν₁ = ν₂ := by
  by_contra hne
  have hν₁ : ‖ν₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h1.1
  have hν₂ : ‖ν₂‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h2.1
  have hdiff_pos : 0 < ‖ν₁ - ν₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let w₀ : Euc N := (1 / (2 * ‖ν₁ - ν₂‖)) • (ν₁ - ν₂)
  have hdot_lt : inner ℝ ν₁ ν₂ < 1 := by
    have hsq : 0 < ‖ν₁ - ν₂‖ ^ 2 := sq_pos_of_pos hdiff_pos
    rw [norm_sub_sq_real, hν₁, hν₂] at hsq; linarith
  let W : Set (Euc N) := Metric.ball (0 : Euc N) 1 ∩ { w | 0 < inner ℝ w ν₁ ∧ inner ℝ w ν₂ < 0 }
  have hW_open : IsOpen W := by
    have hc1 : Continuous (fun w : Euc N => inner ℝ w ν₁) := continuous_id.inner continuous_const
    have hc2 : Continuous (fun w : Euc N => inner ℝ w ν₂) := continuous_id.inner continuous_const
    exact Metric.isOpen_ball.inter ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc2 continuous_const))
  have hW_ne : W.Nonempty := ⟨w₀, by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : 1 / (2 * ‖ν₁ - ν₂‖) * ‖ν₁ - ν₂‖ = 1 / 2 := by field_simp [ne_of_gt hdiff_pos]
      linarith
    · rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hν₁, one_pow, real_inner_comm]
      exact mul_pos (by positivity) (by linarith)
    · rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hν₂, one_pow]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)⟩
  have hW_pos : 0 < (volume W).toReal :=
    ENNReal.toReal_pos (hW_open.measure_pos volume hW_ne).ne'
      (lt_of_le_of_lt (measure_mono (inter_subset_left.trans Metric.ball_subset_closedBall))
        (isCompact_closedBall 0 1).measure_lt_top).ne
  have hB1_pos : 0 < (volume (Metric.ball (0 : Euc N) 1)).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall 0 1).measure_lt_top).ne
  have hge : ∀ r > 0, (volume W).toReal / (volume (Metric.ball (0 : Euc N) 1)).toReal ≤
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal +
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal := by
    intro r hr
    let T : Euc N → Euc N := fun w => x + r • w
    have hT_sub : T '' W ⊆ (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r) ∪
        (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r) := by
      rintro _ ⟨w, ⟨hwB, hw1, hw2⟩, rfl⟩
      have hB : T w ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]; dsimp only [T]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hwB
        nlinarith
      have hpos1 : 0 < inner ℝ (T w - x) ν₁ := by
        dsimp only [T]; rw [add_sub_cancel_left, real_inner_smul_left]; exact mul_pos hr hw1
      have hneg2 : ¬ (0 < inner ℝ (T w - x) ν₂) := by
        dsimp only [T]; rw [add_sub_cancel_left, real_inner_smul_left]; linarith [mul_neg_of_pos_of_neg hr hw2]
      by_cases hQ : T w ∈ Q
      · exact Or.inr ⟨Or.inl ⟨hQ, hneg2⟩, hB⟩
      · exact Or.inl ⟨Or.inr ⟨hpos1, hQ⟩, hB⟩
    have hvol_W : volume (T '' W) = ENNReal.ofReal (r ^ N) * volume W :=
      s5_volume_affine_sim (LinearIsometryEquiv.refl ℝ (Euc N)) x hr hW_open.measurableSet
    have hT_B : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x r := by
      ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]; simpa [sub_zero] using mul_lt_mul_of_pos_left hw hr
      · intro hz; refine ⟨r⁻¹ • (z - x), ?_, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]⟩
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]; exact hz
    have hvol_B : volume (Metric.ball x r) = ENNReal.ofReal (r ^ N) * volume (Metric.ball (0 : Euc N) 1) := by
      rw [← hT_B]; exact s5_volume_affine_sim (LinearIsometryEquiv.refl ℝ (Euc N)) x hr measurableSet_ball
    have hB_fin : volume (Metric.ball x r) < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x r).measure_lt_top
    have h1_fin : volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin
    have h2_fin : volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin
    have hmeas : ENNReal.ofReal (r ^ N) * volume W ≤
        volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r) +
        volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r) := by
      rw [← hvol_W]; exact le_trans (measure_mono hT_sub) (measure_union_le _ _)
    have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h1_fin, h2_fin⟩).ne hmeas
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) N),
      ENNReal.toReal_add h1_fin.ne h2_fin.ne] at htr
    have hBr : (volume (Metric.ball x r)).toReal = r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
      rw [hvol_B, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) N)]
    rw [← add_div, hBr]
    have hdiv_eq : (volume W).toReal / (volume (Metric.ball (0 : Euc N) 1)).toReal =
        (r ^ N * (volume W).toReal) / (r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal) := by
      have hrN : 0 < r ^ N := pow_pos hr N
      field_simp [ne_of_gt hrN, ne_of_gt hB1_pos]
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right htr (mul_nonneg (pow_nonneg (le_of_lt hr) N) (le_of_lt hB1_pos))
  have htend0 : Tendsto (fun r =>
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal +
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal)
      (𝓝[>] 0) (𝓝 0) := by simpa using h1.2.add h2.2
  have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (eventually_nhdsWithin_of_forall hge)
  linarith [div_pos hW_pos hB1_pos]

/-- Affine invariance of `reducedBoundary` under `T w = x₀ + r • R.symm w`:
`reducedBoundary (T ⁻¹' P) = T ⁻¹' reducedBoundary P`. -/
private lemma s5_reducedBoundary_preimage_affine {N : ℕ} (R : Euc N ≃ₗᵢ[ℝ] Euc N)
    (x₀ : Euc N) {r : ℝ} (hr : 0 < r) (P : Set (Euc N)) :
    let T : Euc N → Euc N := fun w => x₀ + r • R.symm w
    reducedBoundary (T ⁻¹' P) = T ⁻¹' reducedBoundary P := by
  intro T
  have hT_dist : ∀ w₁ w₂, dist (T w₁) (T w₂) = r * dist w₁ w₂ := fun w₁ w₂ => by
    dsimp only [T]; rw [dist_eq_norm, dist_eq_norm, show x₀ + r • R.symm w₁ - (x₀ + r • R.symm w₂) = r • R.symm (w₁ - w₂) by
      rw [map_sub, smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]
  have hT_surj : Function.Surjective T := fun z => ⟨r⁻¹ • R (z - x₀), by
    dsimp only [T]; rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]⟩
  have hT_cont : Continuous T := by dsimp only [T]; fun_prop
  have hT_ball : ∀ (w : Euc N) (s : ℝ), T '' Metric.ball w s = Metric.ball (T w) (r * s) := fun w s => by
    ext z; simp only [mem_image, Metric.mem_ball]
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [hT_dist]; exact mul_lt_mul_of_pos_left hu hr
    · intro hz; obtain ⟨u, rfl⟩ := hT_surj z; rw [hT_dist] at hz
      exact ⟨u, (mul_lt_mul_iff_right₀ hr).mp hz, rfl⟩
  have hvol_T : ∀ S : Set (Euc N), volume (T '' S) = ENNReal.ofReal (r ^ N) * volume S := fun S => by
    let tm := toMeasurable volume S
    have h1 : volume (T '' tm) = ENNReal.ofReal (r ^ N) * volume tm :=
      s5_volume_affine_sim R x₀ hr (measurableSet_toMeasurable volume S)
    have hle1 : volume (T '' S) ≤ ENNReal.ofReal (r ^ N) * volume S := by
      rw [← measure_toMeasurable S, ← h1]; exact measure_mono (Set.image_mono (subset_toMeasurable volume S))
    have hle2 : ENNReal.ofReal (r ^ N) * volume S ≤ volume (T '' S) := by
      let tm2 := toMeasurable volume (T '' S)
      have hpre_meas : MeasurableSet (T ⁻¹' tm2) := (measurableSet_toMeasurable volume (T '' S)).preimage hT_cont.measurable
      have h2 : volume (T '' (T ⁻¹' tm2)) = ENNReal.ofReal (r ^ N) * volume (T ⁻¹' tm2) :=
        s5_volume_affine_sim R x₀ hr hpre_meas
      rw [Set.image_preimage_eq tm2 hT_surj, measure_toMeasurable] at h2
      calc ENNReal.ofReal (r ^ N) * volume S
          ≤ ENNReal.ofReal (r ^ N) * volume (T ⁻¹' tm2) :=
            mul_le_mul_of_nonneg_left (measure_mono ((Set.subset_preimage_image T S).trans (Set.preimage_mono (subset_toMeasurable volume (T '' S))))) bot_le
        _ = volume (T '' S) := h2.symm
    exact le_antisymm hle1 hle2
  have hratio_eq : ∀ (w ν : Euc N) (s : ℝ), 0 < s →
      (volume (symmDiff (T ⁻¹' P) { u | 0 < inner ℝ (u - w) ν } ∩ Metric.ball w s)).toReal / (volume (Metric.ball w s)).toReal =
      (volume (symmDiff P { z | 0 < inner ℝ (z - T w) (R.symm ν) } ∩ Metric.ball (T w) (r * s))).toReal /
        (volume (Metric.ball (T w) (r * s))).toReal := fun w ν s hs => by
    have himg : T '' (symmDiff (T ⁻¹' P) { u | 0 < inner ℝ (u - w) ν } ∩ Metric.ball w s) =
        symmDiff P { z | 0 < inner ℝ (z - T w) (R.symm ν) } ∩ Metric.ball (T w) (r * s) := by
      ext z; simp only [mem_image, mem_inter_iff, mem_symmDiff, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨u, ⟨hS, huB⟩, rfl⟩
        have hdot : inner ℝ (T u - T w) (R.symm ν) = r * inner ℝ (u - w) ν := by
          dsimp only [T]; rw [show x₀ + r • R.symm u - (x₀ + r • R.symm w) = r • R.symm (u - w) by rw [map_sub, smul_sub]; abel,
            real_inner_smul_left, R.symm.inner_map_map]
        refine ⟨?_, by rw [← hT_ball]; exact ⟨u, huB, rfl⟩⟩
        rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1, fun hpos => h2 (by rw [hdot] at hpos; exact (mul_pos_iff_of_pos_left hr).mp hpos)⟩
        · right; exact ⟨by rw [hdot]; exact mul_pos hr h1, h2⟩
      · rintro ⟨hS, hzB⟩
        rw [← hT_ball] at hzB; obtain ⟨u, huB, rfl⟩ := hzB
        have hdot : inner ℝ (T u - T w) (R.symm ν) = r * inner ℝ (u - w) ν := by
          dsimp only [T]; rw [show x₀ + r • R.symm u - (x₀ + r • R.symm w) = r • R.symm (u - w) by rw [map_sub, smul_sub]; abel,
            real_inner_smul_left, R.symm.inner_map_map]
        refine ⟨u, ⟨?_, huB⟩, rfl⟩
        rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1, fun hpos => h2 (by rw [hdot]; exact mul_pos hr hpos)⟩
        · right; exact ⟨by rw [hdot] at h1; exact (mul_pos_iff_of_pos_left hr).mp h1, h2⟩
    rw [← himg, ← hT_ball w s, hvol_T, hvol_T, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) N)]
    have hrN : r ^ N ≠ 0 := pow_ne_zero N (ne_of_gt hr)
    exact (mul_div_mul_left _ _ hrN).symm
  ext w; simp only [reducedBoundary, HasInnerUnitNormal, HasDensityZero, mem_preimage, mem_ofPred_eq]
  have ht_mul : Tendsto (fun s : ℝ => r * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Continuous (fun s : ℝ => r * s) := continuous_const.mul continuous_id
        simpa [mul_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hs => mul_pos hr hs)
  have ht_inv : Tendsto (fun s : ℝ => r⁻¹ * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Continuous (fun s : ℝ => r⁻¹ * s) := continuous_const.mul continuous_id
        simpa [mul_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hs => mul_pos (inv_pos.mpr hr) hs)
  constructor
  · rintro ⟨ν, hν, hdz⟩
    refine ⟨R.symm ν, by simpa [Metric.mem_sphere, dist_zero_right, R.symm.norm_map] using hν, ?_⟩
    have hcomp := hdz.comp ht_inv
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    dsimp only [Function.comp_def]
    rw [hratio_eq w ν (r⁻¹ * s) (mul_pos (inv_pos.mpr hr) hs), mul_inv_cancel_left₀ (ne_of_gt hr)]
  · rintro ⟨ν', hν', hdz⟩
    refine ⟨R ν', by simpa [Metric.mem_sphere, dist_zero_right, R.norm_map] using hν', ?_⟩
    have hcomp := hdz.comp ht_mul
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    dsimp only [Function.comp_def]
    rw [hratio_eq w (R ν') s hs, R.symm_apply_apply]

/-- Helper: rescale a single counterexample `(M, x₀, r₀)` to the unit ball `B_1` with optimal
normal rotated to `e_N`, Ahlfors bounds, Korn–Poincaré cap bounds, and normalized displacement `v`. -/
private lemma s5_rescale_one_contradiction {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {C_KP c_aff : ℝ} (hC_KP_pos : 0 < C_KP) (hc_aff_pos : 0 < c_aff)
    (hKP : ∀ {Ω : Set (Euc N)} (u : Euc N → Euc N) (K : Set (Euc N))
        (x₀ ν : Euc N) (r β : ℝ),
        0 < r → 0 ≤ β → β ≤ 1 / 2 → Metric.ball x₀ r ⊆ Ω →
        ν ∈ Metric.sphere (0 : Euc N) 1 → InW12Loc u (Ω \ K) →
        (∀ y ∈ K ∩ Metric.ball x₀ r, |inner ℝ (y - x₀) ν| ≤ β * r) →
        IntegrableOn (fun y => frobNormSq (symGrad u (Ω \ K) y)) (Metric.ball x₀ r \ K) volume →
        let Dp := polarCapPos x₀ r (β * r) ν
        let Dm := polarCapNeg x₀ r (β * r) ν
        let ap := meanRigidMotion u (Ω \ K) Dp
        let am := meanRigidMotion u (Ω \ K) Dm
        IntegrableOn (fun y => ‖u y - ap.eval y‖ ^ 2) Dp volume ∧
        IntegrableOn (fun y => ‖u y - am.eval y‖ ^ 2) Dm volume ∧
        (∫ y in Dp, ‖u y - ap.eval y‖ ^ 2) ≤ C_KP * r ^ 2 * ∫ y in Dp, frobNormSq (symGrad u (Ω \ K) y) ∧
        (∫ y in Dm, ‖u y - am.eval y‖ ^ 2) ≤ C_KP * r ^ 2 * ∫ y in Dm, frobNormSq (symGrad u (Ω \ K) y))
    (haff : ∀ (a : AffineMapN N) (x₀ : Euc N) (R : ℝ) (U : Set (Euc N)),
        0 < R → MeasurableSet U → U ⊆ Metric.ball x₀ R →
        (1 : ℝ) * (volume (Metric.ball x₀ R)).toReal ≤ (volume U).toReal →
        (∀ x ∈ Metric.ball x₀ R, ‖a.eval x‖ ≤ c_aff * R ^ (-(N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2)) ∧
        frobNorm a.A ≤ c_aff * R ^ (-1 - (N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2))
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    (x₀ : Euc N) {r₀ : ℝ} (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ M.K) (hB : Metric.ball x₀ r₀ ⊆ Ω)
    (hh : h.val r₀ ≤ ext.eps_Ahlf) (hβ : betaK M.K x₀ r₀ ≤ 1 / 100)
    (hJpos : 0 < jumpNorm M.u M.K Ω x₀ r₀) :
    let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    ∃ (ν : Euc N) (R : Euc N ≃ₗᵢ[ℝ] Euc N)
      (h' : Gauge) (M' : GriffithAlmostMinimizer ((fun y => x₀ + r₀ • R.symm y) ⁻¹' Ω) (s5_rotElasticityTensor CE R) h')
      (L : ℝ) (a_unit : AffineMapN N) (v : Euc N → Euc N),
      IsOptimalNormal M.K x₀ r₀ ν ∧ R ν = e_last ∧
      (∀ ρ, h'.val ρ = h.val (r₀ * ρ)) ∧
      M'.K = (fun y => x₀ + r₀ • R.symm y) ⁻¹' M.K ∧
      M'.u = (fun y => (Real.sqrt r₀)⁻¹ • R (M.u (x₀ + r₀ • R.symm y))) ∧
      Metric.ball (0 : Euc N) 1 ⊆ (fun y => x₀ + r₀ • R.symm y) ⁻¹' Ω ∧
      IsRelClosedIn (M'.K ∩ Metric.ball (0 : Euc N) 1) (Metric.ball (0 : Euc N) 1) ∧
      (∀ y ∈ M'.K ∩ Metric.ball (0 : Euc N) 1, |lastCoord hN y| ≤ 1 / 100) ∧
      (∀ y s, 0 < s → Metric.ball y s ⊆ Metric.ball (0 : Euc N) 1 →
        hausdorffEuc (N - 1) ((M'.K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball y s) ≤
          ENNReal.ofReal (ext.C_Ahlf * s ^ (N - 1))) ∧
      (∀ y ∈ M'.K ∩ Metric.ball (0 : Euc N) 1, ∀ s, 0 < s → Metric.ball y s ⊆ Metric.ball (0 : Euc N) 1 →
        ext.C_Ahlf⁻¹ * s ^ (N - 1) ≤
          (hausdorffEuc (N - 1) ((M'.K ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball y s)).toReal) ∧
      InLD M'.u (Metric.ball (0 : Euc N) 1 \ (M'.K ∩ Metric.ball (0 : Euc N) 1)) ∧
      (∫ y in Metric.ball (0 : Euc N) 1 \ (M'.K ∩ Metric.ball (0 : Euc N) 1),
        frobNormSq (symGrad M'.u (Metric.ball (0 : Euc N) 1 \ (M'.K ∩ Metric.ball (0 : Euc N) 1)) y)) ≤ ext.Cbar_Ahlf ∧
      0 < L ∧ c_aff⁻¹ * jumpNorm M.u M.K Ω x₀ r₀ ≤ L ∧
      a_unit.IsRigid ∧ (∫ y in Metric.ball (0 : Euc N) 1, ‖a_unit.eval y‖ ^ 2) = 1 ∧
      InLD v (Metric.ball (0 : Euc N) 1 \ (M'.K ∩ Metric.ball (0 : Euc N) 1)) ∧
      (∫ y in Metric.ball (0 : Euc N) 1 \ (M'.K ∩ Metric.ball (0 : Euc N) 1),
        frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ (M'.K ∩ Metric.ball (0 : Euc N) 1)) y)) ≤
        (L⁻¹) ^ 2 * ext.Cbar_Ahlf ∧
      IntegrableOn (fun y => ‖v y - a_unit.eval y‖ ^ 2) (polarCapPos 0 1 (1 / 100) e_last) volume ∧
      (∫ y in polarCapPos 0 1 (1 / 100) e_last, ‖v y - a_unit.eval y‖ ^ 2) ≤ (L⁻¹) ^ 2 * C_KP * ext.Cbar_Ahlf ∧
      IntegrableOn (fun y => ‖v y‖ ^ 2) (polarCapNeg 0 1 (1 / 100) e_last) volume ∧
      (∫ y in polarCapNeg 0 1 (1 / 100) e_last, ‖v y‖ ^ 2) ≤ (L⁻¹) ^ 2 * C_KP * ext.Cbar_Ahlf := by
  intro e_last
  obtain ⟨ν, hν⟩ := exists_optimal_normal_betaK hN M.K x₀ r₀ hr₀ hx₀
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hν.1
  obtain ⟨R, hR⟩ := exists_rot_to_eN hN ν hν_norm
  let T : Euc N → Euc N := fun y => x₀ + r₀ • R.symm y
  obtain ⟨M', hM'_K, hM'_u⟩ := s5_exists_affine_sim_griffith hN M R x₀ hr₀
  have hT_ball : ∀ (y : Euc N) (s : ℝ), T '' Metric.ball y s = Metric.ball (T y) (r₀ * s) := fun y s => by
    ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [show x₀ + r₀ • R.symm w - (x₀ + r₀ • R.symm y) = r₀ • R.symm (w - y) by rw [map_sub, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, R.symm.norm_map]
      exact mul_lt_mul_of_pos_left hw hr₀
    · intro hz
      refine ⟨r₀⁻¹ • R (z - x₀), ?_, by rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr₀), one_smul, add_sub_cancel]⟩
      have hsub : r₀⁻¹ • R (z - x₀) - y = r₀⁻¹ • R (z - (x₀ + r₀ • R.symm y)) := by
        conv_rhs =>
          rw [show z - (x₀ + r₀ • R.symm y) = (z - x₀) - r₀ • R.symm y by abel,
            map_sub, map_smul, R.apply_symm_apply, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hr₀), one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀), R.norm_map, inv_mul_lt_iff₀ hr₀]; exact hz
  have hT_B1 : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x₀ r₀ := by
    have h0 : T 0 = x₀ := by simp [T]
    simpa [h0, mul_one] using hT_ball 0 1
  have hT_inner : ∀ y, inner ℝ (T y - x₀) ν = r₀ * lastCoord hN y := fun y => by
    dsimp only [T]; rw [add_sub_cancel_left, real_inner_smul_left]
    congr 1
    calc inner ℝ (R.symm y) ν = inner ℝ (R (R.symm y)) (R ν) := (R.inner_map_map _ _).symm
      _ = lastCoord hN y := by rw [R.apply_symm_apply, hR, s5_inner_eN]
  have hB1_pre : Metric.ball (0 : Euc N) 1 ⊆ T ⁻¹' Ω := fun y hy => hB (by rw [← hT_B1]; exact ⟨y, hy, rfl⟩)
  let K' := M'.K ∩ Metric.ball (0 : Euc N) 1
  have hK'_cl : IsRelClosedIn K' (Metric.ball (0 : Euc N) 1) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M'.hK_closed
    exact ⟨inter_subset_right, F, hF_cl, by dsimp only [K']; rw [hKF, inter_assoc, inter_eq_right.mpr hB1_pre]⟩
  have hK'_slab : ∀ y ∈ K', |lastCoord hN y| ≤ 1 / 100 := fun y ⟨hyK, hyB⟩ => by
    rw [hM'_K] at hyK
    have h1 := hν.2; unfold betaKDir at h1
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν|) '' (M.K ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      calc |inner ℝ (z - x₀) ν| ≤ ‖z - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hle := le_csSup hbdd ⟨T y, ⟨hyK, by rw [← hT_B1]; exact ⟨y, hyB, rfl⟩⟩, rfl⟩
    dsimp only at hle; rw [hT_inner, abs_mul, abs_of_pos hr₀] at hle
    have hsup : sSup ((fun z : Euc N => |inner ℝ (z - x₀) ν|) '' (M.K ∩ Metric.ball x₀ r₀)) = betaK M.K x₀ r₀ * r₀ := by
      rw [← h1]; field_simp [ne_of_gt hr₀]
    nlinarith
  have hAhlf_ball : ∀ y s, 0 < s → Metric.ball y s ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) (K' ∩ Metric.ball y s) ≤ ENNReal.ofReal (ext.C_Ahlf * s ^ (N - 1)) ∧
      (y ∈ K' → ext.C_Ahlf⁻¹ * s ^ (N - 1) ≤ (hausdorffEuc (N - 1) (K' ∩ Metric.ball y s)).toReal) := by
    intro y s hs hysub
    have hs_le1 : s ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1' : y + (1 : ℝ) • e_last ∈ Metric.ball (0 : Euc N) 1 := hysub (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, one_smul, s5_eN_norm hN]; exact hgt)
      have h2' : y - (1 : ℝ) • e_last ∈ Metric.ball (0 : Euc N) 1 := hysub (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, one_smul, s5_eN_norm hN]; exact hgt)
      rw [Metric.mem_ball, dist_zero_right] at h1' h2'
      have hd2 : (2 : ℝ) • e_last = (y + (1 : ℝ) • e_last) - (y - (1 : ℝ) • e_last) := by
        rw [show (2 : ℝ) = 1 + 1 by ring, add_smul]; abel
      have hnd2 : ‖(2 : ℝ) • e_last‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), s5_eN_norm hN, mul_one]
      have htri2 := norm_sub_le (y + (1 : ℝ) • e_last) (y - (1 : ℝ) • e_last)
      rw [← hd2, hnd2] at htri2; linarith
    have hB_img_sub : Metric.ball (T y) (r₀ * s) ⊆ Ω := by
      rw [← hT_ball]; exact (Set.image_mono hysub).trans (by rw [hT_B1]; exact hB)
    have hh_s : h.val (r₀ * s) ≤ ext.eps_Ahlf :=
      le_trans (h.mono (r₀ * s) r₀ (mul_pos hr₀ hs) (by nlinarith)) hh
    have hahlf := ext.ahlfors_regularity M (T y) (r₀ * s) (mul_pos hr₀ hs) hB_img_sub hh_s
    have himg : T '' (K' ∩ Metric.ball y s) = M.K ∩ Metric.ball (T y) (r₀ * s) := by
      ext z; simp only [K', hM'_K, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨w, ⟨⟨hwK, _⟩, hwB⟩, rfl⟩; exact ⟨hwK, by rw [← hT_ball]; exact ⟨w, hwB, rfl⟩⟩
      · rintro ⟨hzK, hzB⟩; rw [← hT_ball] at hzB; obtain ⟨w, hwB, rfl⟩ := hzB
        exact ⟨w, ⟨⟨hzK, hysub hwB⟩, hwB⟩, rfl⟩
    have hH_eq : hausdorffEuc (N - 1) (M.K ∩ Metric.ball (T y) (r₀ * s)) =
        ENNReal.ofReal (r₀ ^ (N - 1)) * hausdorffEuc (N - 1) (K' ∩ Metric.ball y s) := by
      rw [← himg, s5_hausdorffEuc_affine_sim hN R x₀ hr₀]
    have hrpow_pos : 0 < r₀ ^ (N - 1) := pow_pos hr₀ (N - 1)
    constructor
    · have h1 := hahlf.2.1; rw [hH_eq, mul_pow] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (r₀ ^ (N - 1))⁻¹)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hrpow_pos)),
        inv_mul_cancel₀ (ne_of_gt hrpow_pos), ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hrpow_pos))] at hmul
      have hsimp : (r₀ ^ (N - 1))⁻¹ * (ext.C_Ahlf * (r₀ ^ (N - 1) * s ^ (N - 1))) = ext.C_Ahlf * s ^ (N - 1) := by
        field_simp [ne_of_gt hrpow_pos]
      rwa [hsimp] at hmul
    · intro hyK
      have h1 := hahlf.2.2 (by dsimp only [K'] at hyK; rw [hM'_K] at hyK; exact hyK.1)
      rw [hH_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hrpow_pos), mul_pow] at h1
      have h2 : r₀ ^ (N - 1) * (ext.C_Ahlf⁻¹ * s ^ (N - 1)) ≤
          r₀ ^ (N - 1) * (hausdorffEuc (N - 1) (K' ∩ Metric.ball y s)).toReal := by linarith
      exact le_of_mul_le_mul_left h2 hrpow_pos
  -- Energy bound on M'.u in B_1 \ K' via omegaU!
  have hB1K'_eq : Metric.ball (0 : Euc N) 1 \ K' = Metric.ball (0 : Euc N) 1 \ M'.K := by
    ext y; simp only [K', Set.mem_sdiff, mem_inter_iff]; tauto
  have hΩK_open : IsOpen (Ω \ M.K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    have heq : Ω \ M.K = Ω \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact M.hΩ_open.sdiff hF_cl
  have hB1K'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K') := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK'_cl
    have heq : Metric.ball (0 : Euc N) 1 \ K' = Metric.ball (0 : Euc N) 1 \ F := by ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hsim_u := s5_inW12Loc_affine_sim R x₀ hr₀ (Real.sqrt r₀)⁻¹ hΩK_open M.hu_w12
  have hdom_sub : Metric.ball (0 : Euc N) 1 \ K' ⊆ T ⁻¹' (Ω \ M.K) := fun y ⟨hyB, hyK'⟩ =>
    ⟨hB1_pre hyB, fun h => hyK' ⟨by rw [hM'_K]; exact h, hyB⟩⟩
  have hM'u_w12 : InW12Loc M'.u (Metric.ball (0 : Euc N) 1 \ K') ∧
      ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ K')),
        frobNormSq (symGrad M'.u (Metric.ball (0 : Euc N) 1 \ K') y) =
          r₀ * frobNormSq (symGrad M.u (Ω \ M.K) (T y)) := by
    have h1 := s5_inW12Loc_mono_open (hΩK_open.preimage (by dsimp only [T]; fun_prop)) hB1K'_open hdom_sub
      (show InW12Loc M'.u (T ⁻¹' (Ω \ M.K)) by rw [hM'_u]; exact hsim_u.1)
    refine ⟨h1.1, ?_⟩
    have h2 := hsim_u.2; dsimp only at h2
    filter_upwards [h1.2, ae_restrict_of_ae_restrict_of_subset hdom_sub (by rw [← hM'_u] at h2; exact h2)] with y hy1 hy2
    unfold symGrad; rw [hy1, hy2]
    have hsm : ∀ (c : ℝ) (A : Mat N), symPart (c • A) = c • symPart A := fun c A => by ext i j; simp [symPart]; ring
    rw [hsm, s5_symPart_conj, s5_frobNormSq_smul, s5_frobNormSq_conj R]
    have hc : ((Real.sqrt r₀)⁻¹ * r₀) ^ 2 = r₀ := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hr₀)]; field_simp [ne_of_gt hr₀]
    rw [hc]
  have hT_B1K' : T '' (Metric.ball (0 : Euc N) 1 \ K') = Metric.ball x₀ r₀ \ M.K := by
    ext z; simp only [K', hM'_K, mem_image, Set.mem_sdiff, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨y, ⟨hyB, hyK'⟩, rfl⟩; exact ⟨by rw [← hT_B1]; exact ⟨y, hyB, rfl⟩, fun h => hyK' ⟨h, hyB⟩⟩
    · rintro ⟨hzB, hzK⟩; rw [← hT_B1] at hzB; obtain ⟨y, hyB, rfl⟩ := hzB
      exact ⟨y, ⟨hyB, fun h => hzK h.1⟩, rfl⟩
  have hM_el_int : IntegrableOn (fun z => frobNormSq (symGrad M.u (Ω \ M.K) z)) (Metric.ball x₀ r₀ \ M.K) volume := by
    let f : Euc N → ℝ := fun z => frobNormSq (symGrad M.u (Ω \ M.K) z)
    let r_n : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * r₀
    have hrn_pos : ∀ n, 0 < r_n n := fun n => by
      dsimp only [r_n]
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact mul_pos (by linarith) hr₀
    have hrn_lt : ∀ n, r_n n < r₀ := fun n => by
      dsimp only [r_n]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith [hr₀]
    have hrn_mono : Monotone r_n := fun m n hmn => by
      dsimp only [r_n]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
      nlinarith
    let S_n : ℕ → Set (Euc N) := fun n => Metric.ball x₀ (r_n n) \ M.K
    have hSn_union : (⋃ n : ℕ, S_n n) = Metric.ball x₀ r₀ \ M.K := by
      ext z; simp only [S_n, mem_iUnion, Set.mem_sdiff, Metric.mem_ball]
      constructor
      · rintro ⟨n, hzB, hzK⟩; exact ⟨lt_trans hzB (hrn_lt n), hzK⟩
      · rintro ⟨hzB, hzK⟩
        have hgap : 0 < (r₀ - dist z x₀) / r₀ := div_pos (by linarith) hr₀
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
        refine ⟨n, ?_, hzK⟩
        have h1 : 1 / ((n : ℝ) + 2) < (r₀ - dist z x₀) / r₀ := lt_of_le_of_lt
          (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
        have h2 := (lt_div_iff₀ hr₀).mp h1
        dsimp only [r_n]; linarith
    have hSn_int : ∀ n, IntegrableOn f (S_n n) volume := fun n =>
      (M.hloc_fin (Metric.ball x₀ (r_n n)) Metric.isOpen_ball
        (by rw [closure_ball x₀ (ne_of_gt (hrn_pos n))]; exact (Metric.closedBall_subset_ball (hrn_lt n)).trans hB)
        (by rw [closure_ball x₀ (ne_of_gt (hrn_pos n))]; exact isCompact_closedBall _ _)).1
    have hSn_bound : ∀ n, ∫⁻ z in S_n n, ENNReal.ofReal (f z) ≤ ENNReal.ofReal (r₀ ^ (N - 1) * ext.Cbar_Ahlf) := fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hSn_int n) (Eventually.of_forall fun _ => s5_frobNormSq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hahlf := (ext.ahlfors_regularity M x₀ (r_n n) (hrn_pos n) ((Metric.ball_subset_ball (le_of_lt (hrn_lt n))).trans hB)
        (le_trans (h.mono (r_n n) r₀ (hrn_pos n) (le_of_lt (hrn_lt n))) hh)).1
      unfold omegaU at hahlf
      have hrp : 0 < (r_n n) ^ (N - 1) := pow_pos (hrn_pos n) (N - 1)
      have hmul := mul_le_mul_of_nonneg_left hahlf (le_of_lt hrp)
      have hpow : (r_n n) ^ (N - 1) * (r_n n) ^ (1 - (N : ℤ)) = 1 := by
        have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [h1, zpow_neg, zpow_natCast, mul_inv_cancel₀ (ne_of_gt hrp)]
      rw [← mul_assoc, hpow, one_mul] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt (hrn_pos n)) (le_of_lt (hrn_lt n)) _)
        (le_trans zero_le_one ext.hCbar_Ahlf))
    have hK_meas : MeasurableSet M.K := by
      obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
      rw [hKF]; exact hF_cl.measurableSet.inter M.hΩ_open.measurableSet
    have hSn_meas : ∀ n, MeasurableSet (S_n n) := fun n => measurableSet_ball.diff hK_meas
    have haes : AEStronglyMeasurable f (volume.restrict (Metric.ball x₀ r₀ \ M.K)) := by
      have hwg := (s5_weakGrad_spec M.hu_w12).1.2.1
      have haes_sym : AEStronglyMeasurable (fun z => frobNormSq (symGrad M.u (Ω \ M.K) z)) (volume.restrict (Ω \ M.K)) := by
        unfold frobNormSq frobInner symGrad symPart
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
        have h1 : AEStronglyMeasurable (fun z => weakGrad M.u (Ω \ M.K) z i j) (volume.restrict (Ω \ M.K)) := (hwg i j).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun z => weakGrad M.u (Ω \ M.K) z j i) (volume.restrict (Ω \ M.K)) := (hwg j i).aestronglyMeasurable
        exact (((h1.add h2).const_mul (1 / 2 : ℝ)).mul ((h1.add h2).const_mul (1 / 2 : ℝ)))
      exact haes_sym.mono_measure (Measure.restrict_mono (Set.sdiff_subset_sdiff_left hB) le_rfl)
    have hlint : ∫⁻ z in Metric.ball x₀ r₀ \ M.K, ‖f z‖ₑ < ⊤ := by
      have heq_e : ∀ z, ‖f z‖ₑ = ENNReal.ofReal (f z) := fun z => by
        rw [Real.eNorm_eq_ofReal (s5_frobNormSq_nonneg _)]
      simp_rw [heq_e]
      have hmono_ind : Monotone (fun n => (S_n n).indicator (fun z => ENNReal.ofReal (f z))) := fun m n hmn z => by
        dsimp only
        by_cases h : z ∈ S_n m
        · have h' : z ∈ S_n n := ⟨Metric.ball_subset_ball (hrn_mono hmn) h.1, h.2⟩
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        · rw [Set.indicator_of_notMem h]; exact bot_le
      have hsup_eq : (⋃ n, S_n n).indicator (fun z => ENNReal.ofReal (f z)) =
          fun z => ⨆ n, (S_n n).indicator (fun z => ENNReal.ofReal (f z)) z := by
        ext z; by_cases h : z ∈ ⋃ n, S_n n
        · rw [Set.indicator_of_mem h]
          obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp h
          refine le_antisymm (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])) (iSup_le fun n => ?_)
          by_cases hn : z ∈ S_n n
          · rw [Set.indicator_of_mem hn]
          · rw [Set.indicator_of_notMem hn]; exact bot_le
        · rw [Set.indicator_of_notMem h]
          exact (le_antisymm (iSup_le fun n => by rw [Set.indicator_of_notMem (fun hn => h (Set.mem_iUnion.mpr ⟨n, hn⟩))]; exact bot_le) bot_le).symm
      have hSn_sub : ∀ n, S_n n ⊆ Metric.ball x₀ r₀ \ M.K := fun n z hz => ⟨Metric.ball_subset_ball (le_of_lt (hrn_lt n)) hz.1, hz.2⟩
      have hmeas_ind : ∀ n, AEMeasurable (fun z => (S_n n).indicator (fun z => ENNReal.ofReal (f z)) z) (volume.restrict (Metric.ball x₀ r₀ \ M.K)) :=
        fun n => haes.aemeasurable.ennreal_ofReal.indicator (hSn_meas n)
      have heq_on : ∀ z ∈ Metric.ball x₀ r₀ \ M.K, ENNReal.ofReal (f z) = ⨆ n, (S_n n).indicator (fun z => ENNReal.ofReal (f z)) z := fun z hz => by
        have h1 := congr_fun hsup_eq z
        rw [hSn_union, Set.indicator_of_mem hz] at h1; exact h1
      rw [setLIntegral_congr_fun (measurableSet_ball.diff hK_meas) heq_on,
        lintegral_iSup' hmeas_ind (Eventually.of_forall fun z => fun m n hmn => hmono_ind hmn z)]
      refine lt_of_le_of_lt (b := ENNReal.ofReal (r₀ ^ (N - 1) * ext.Cbar_Ahlf)) (iSup_le fun n => ?_) ENNReal.ofReal_lt_top
      rw [lintegral_indicator (hSn_meas n), Measure.restrict_restrict (hSn_meas n), inter_eq_left.mpr (hSn_sub n)]
      exact hSn_bound n
    exact ⟨haes, hlint⟩
  have hM'u_int : IntegrableOn (fun y => frobNormSq (symGrad M'.u (Metric.ball (0 : Euc N) 1 \ K') y))
      (Metric.ball (0 : Euc N) 1 \ K') volume := by
    have hpull := (s5_integrableOn_affine_sim R x₀ hr₀ hB1K'_open.measurableSet
      (f := fun z => frobNormSq (symGrad M.u (Ω \ M.K) z))).mp (by rw [hT_B1K']; exact hM_el_int)
    exact (hpull.const_mul r₀).congr (by filter_upwards [hM'u_w12.2] with y hy; exact hy.symm)
  have hM'u_en : (∫ y in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad M'.u (Metric.ball (0 : Euc N) 1 \ K') y)) ≤ ext.Cbar_Ahlf := by
    rw [integral_congr_ae hM'u_w12.2, integral_const_mul]
    have hcov : (∫ z in T '' (Metric.ball (0 : Euc N) 1 \ K'), frobNormSq (symGrad M.u (Ω \ M.K) z)) =
        r₀ ^ N * ∫ y in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad M.u (Ω \ M.K) (T y)) := by
      simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr₀ hB1K'_open.measurableSet
        (f := fun z => frobNormSq (symGrad M.u (Ω \ M.K) z))
    rw [hT_B1K'] at hcov
    have h1 : r₀ * (∫ y in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad M.u (Ω \ M.K) (T y))) =
        omegaU M.u M.K Ω x₀ r₀ := by
      unfold omegaU
      have hinv : (∫ y in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad M.u (Ω \ M.K) (T y))) =
          (r₀ ^ N)⁻¹ * ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z) := by
        rw [hcov, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr₀))]
      rw [hinv, ← mul_assoc]
      congr 1
      rw [zpow_sub₀ (ne_of_gt hr₀), zpow_one, zpow_natCast, div_eq_mul_inv]
    rw [h1]
    exact (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).1
  -- Korn–Poincaré on M in B(x₀, r₀) with β = betaK M.K x₀ r₀ ≤ 1/100!
  let β := betaK M.K x₀ r₀
  have hβ0 : 0 ≤ β := betaK_nonneg hN hr₀ hx₀
  have hK_raw_slab : ∀ z ∈ M.K ∩ Metric.ball x₀ r₀, |inner ℝ (z - x₀) ν| ≤ β * r₀ := fun z ⟨hzK, hzB⟩ => by
    have h1 := hν.2; unfold betaKDir at h1
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν|) '' (M.K ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀, ?_⟩; rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
      calc |inner ℝ (w - x₀) ν| ≤ ‖w - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    have hle := le_csSup hbdd ⟨z, ⟨hzK, hzB⟩, rfl⟩
    dsimp only at hle
    have hsup : sSup ((fun z : Euc N => |inner ℝ (z - x₀) ν|) '' (M.K ∩ Metric.ball x₀ r₀)) = β * r₀ := by
      dsimp only [β]; rw [← h1]; field_simp [ne_of_gt hr₀]
    linarith
  have hKP_raw := hKP M.u M.K x₀ ν r₀ β hr₀ hβ0 (by linarith) hB hν.1 M.hu_w12 hK_raw_slab hM_el_int
  dsimp only at hKP_raw
  let Dp_raw := polarCapPos x₀ r₀ (β * r₀) ν
  let Dm_raw := polarCapNeg x₀ r₀ (β * r₀) ν
  let aPos_raw := meanRigidMotion M.u (Ω \ M.K) Dp_raw
  let aNeg_raw := meanRigidMotion M.u (Ω \ M.K) Dm_raw
  let aPos := s5_affineSmul (Real.sqrt r₀)⁻¹ (s5_affinePull R x₀ r₀ aPos_raw)
  let aNeg := s5_affineSmul (Real.sqrt r₀)⁻¹ (s5_affinePull R x₀ r₀ aNeg_raw)
  have haPos_rig : aPos.IsRigid := s5_affineSmul_isRigid _ (s5_affinePull_isRigid R x₀ r₀ (s5_meanRigidMotion_isRigid _ _ _))
  have haNeg_rig : aNeg.IsRigid := s5_affineSmul_isRigid _ (s5_affinePull_isRigid R x₀ r₀ (s5_meanRigidMotion_isRigid _ _ _))
  let d_aff := s5_affineSub aPos aNeg
  let L := Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖d_aff.eval y‖ ^ 2)
  have hJ_le_d0 : jumpNorm M.u M.K Ω x₀ r₀ ≤ ‖d_aff.eval 0‖ := by
    have h1 : jumpNorm M.u M.K Ω x₀ r₀ ≤ jumpNormWith M.u M.K Ω x₀ r₀ ν := by
      unfold jumpNorm
      refine csInf_le ⟨0, ?_⟩ ⟨ν, hν, rfl⟩
      rintro _ ⟨u, _, rfl⟩
      unfold jumpNormWith
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _)
    have h2 : jumpNormWith M.u M.K Ω x₀ r₀ ν ≤ ‖d_aff.eval 0‖ := by
      unfold jumpNormWith
      have hle_sInf : sInf ((fun y : Euc N => ‖aPos_raw.eval y - aNeg_raw.eval y‖) '' (M.K ∩ Metric.ball x₀ r₀)) ≤
          ‖aPos_raw.eval x₀ - aNeg_raw.eval x₀‖ :=
        csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩
      have hd0 : ‖d_aff.eval 0‖ = (Real.sqrt r₀)⁻¹ * ‖aPos_raw.eval x₀ - aNeg_raw.eval x₀‖ := by
        dsimp only [d_aff, aPos, aNeg]
        rw [s5_affineSub_eval, s5_affineSmul_eval, s5_affineSmul_eval, s5_affinePull_eval, s5_affinePull_eval,
          map_zero, smul_zero, add_zero, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr₀)), R.norm_map]
      rw [hd0]
      exact mul_le_mul_of_nonneg_left hle_sInf (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact le_trans h1 h2
  have hL_ge : c_aff⁻¹ * jumpNorm M.u M.K Ω x₀ r₀ ≤ L := by
    have hbn := haff d_aff 0 1 (Metric.ball (0 : Euc N) 1) zero_lt_one measurableSet_ball subset_rfl (by simp)
    have h0 := hbn.1 0 (Metric.mem_ball_self zero_lt_one)
    simp only [Real.one_rpow, mul_one] at h0
    have h1 : jumpNorm M.u M.K Ω x₀ r₀ ≤ c_aff * L := le_trans hJ_le_d0 h0
    rw [inv_mul_le_iff₀ hc_aff_pos]; exact h1
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos (inv_pos.mpr hc_aff_pos) hJpos) hL_ge
  let a_unit := s5_affineSmul L⁻¹ d_aff
  let v : Euc N → Euc N := fun y => L⁻¹ • (M'.u y - aNeg.eval y)
  have ha_unit_rig : a_unit.IsRigid := s5_affineSmul_isRigid _ (s5_affineSub_isRigid haPos_rig haNeg_rig)
  have ha_unit_L2 : (∫ y in Metric.ball (0 : Euc N) 1, ‖a_unit.eval y‖ ^ 2) = 1 := by
    have heq : (fun y => ‖a_unit.eval y‖ ^ 2) = fun y => (L⁻¹) ^ 2 * ‖d_aff.eval y‖ ^ 2 := by
      ext y; rw [s5_affineSmul_eval, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), mul_pow]
    rw [heq, integral_const_mul, inv_pow, ← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hL_pos))
  have hv_sub := s5_inW12Loc_sub_rigid_smul hB1K'_open hM'u_w12.1 aNeg haNeg_rig L⁻¹
  have hv_int : IntegrableOn (fun y => frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K') y))
      (Metric.ball (0 : Euc N) 1 \ K') volume :=
    (hM'u_int.const_mul ((L⁻¹) ^ 2)).congr (by filter_upwards [hv_sub.2] with y hy; rw [hy, s5_frobNormSq_smul])
  have hv_en : (∫ y in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K') y)) ≤
      (L⁻¹) ^ 2 * ext.Cbar_Ahlf := by
    have heq : (∫ y in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K') y)) =
        (L⁻¹) ^ 2 * ∫ y in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad M'.u (Metric.ball (0 : Euc N) 1 \ K') y) := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hv_sub.2] with y hy; rw [hy, s5_frobNormSq_smul]
    rw [heq]; exact mul_le_mul_of_nonneg_left hM'u_en (sq_nonneg _)
  -- Cap L^2 bounds on D^±_{1/100}!
  let Dp1 := polarCapPos (0 : Euc N) 1 (1 / 100) e_last
  let Dm1 := polarCapNeg (0 : Euc N) 1 (1 / 100) e_last
  have hDp1_meas : MeasurableSet Dp1 := by
    have hc : Continuous (fun y : Euc N => inner ℝ (y - 0) e_last) := (continuous_id.sub continuous_const).inner continuous_const
    exact measurableSet_ball.inter (isOpen_lt continuous_const hc).measurableSet
  have hDm1_meas : MeasurableSet Dm1 := by
    have hc : Continuous (fun y : Euc N => -(inner ℝ (y - 0) e_last)) := Continuous.neg ((continuous_id.sub continuous_const).inner continuous_const)
    exact measurableSet_ball.inter (isOpen_lt continuous_const hc).measurableSet
  have hT_Dp1 : T '' Dp1 ⊆ Dp_raw := by
    rintro _ ⟨y, ⟨hyB, hyP⟩, rfl⟩
    refine ⟨by rw [← hT_B1]; exact ⟨y, hyB, rfl⟩, ?_⟩
    rw [hT_inner]; have h1 : (1 / 100 : ℝ) < lastCoord hN y := by rw [← s5_inner_eN]; simpa [sub_zero] using hyP
    nlinarith [hβ]
  have hT_Dm1 : T '' Dm1 ⊆ Dm_raw := by
    rintro _ ⟨y, ⟨hyB, hyN⟩, rfl⟩
    refine ⟨by rw [← hT_B1]; exact ⟨y, hyB, rfl⟩, ?_⟩
    rw [hT_inner]; have h1 : (1 / 100 : ℝ) < -lastCoord hN y := by rw [← s5_inner_eN]; simpa [sub_zero] using hyN
    nlinarith [hβ]
  have hv_a_eq : ∀ y, ‖v y - a_unit.eval y‖ ^ 2 = (L⁻¹) ^ 2 * r₀⁻¹ * ‖M.u (T y) - aPos_raw.eval (T y)‖ ^ 2 := fun y => by
    have h1 : v y - a_unit.eval y = L⁻¹ • ((Real.sqrt r₀)⁻¹ • R (M.u (T y) - aPos_raw.eval (T y))) := by
      dsimp only [v, a_unit, d_aff, aPos, aNeg]
      simp only [hM'_u, s5_affineSmul_eval, s5_affineSub_eval, s5_affinePull_eval, ← smul_sub, ← map_sub]
      dsimp only [T]; congr 2; abel
    rw [h1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL_pos), abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr₀)),
      R.norm_map, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (le_of_lt hr₀)]; ring
  have hv_0_eq : ∀ y, ‖v y‖ ^ 2 = (L⁻¹) ^ 2 * r₀⁻¹ * ‖M.u (T y) - aNeg_raw.eval (T y)‖ ^ 2 := fun y => by
    have h1 : v y = L⁻¹ • ((Real.sqrt r₀)⁻¹ • R (M.u (T y) - aNeg_raw.eval (T y))) := by
      dsimp only [v, aNeg]
      simp only [hM'_u, s5_affineSmul_eval, s5_affinePull_eval, ← smul_sub, ← map_sub]
      dsimp only [T]
    rw [h1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL_pos), abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr₀)),
      R.norm_map, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (le_of_lt hr₀)]; ring
  have hv_intp : IntegrableOn (fun y => ‖v y - a_unit.eval y‖ ^ 2) Dp1 volume := by
    rw [show (fun y => ‖v y - a_unit.eval y‖ ^ 2) = _ from funext hv_a_eq]
    exact ((s5_integrableOn_affine_sim R x₀ hr₀ hDp1_meas (f := fun z => ‖M.u z - aPos_raw.eval z‖ ^ 2)).mp
      (hKP_raw.1.mono_set hT_Dp1)).const_mul _
  have hv_intn : IntegrableOn (fun y => ‖v y‖ ^ 2) Dm1 volume := by
    rw [show (fun y => ‖v y‖ ^ 2) = _ from funext hv_0_eq]
    exact ((s5_integrableOn_affine_sim R x₀ hr₀ hDm1_meas (f := fun z => ‖M.u z - aNeg_raw.eval z‖ ^ 2)).mp
      (hKP_raw.2.1.mono_set hT_Dm1)).const_mul _
  have hDp_sub_B1K : Dp_raw ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzP⟩ =>
    ⟨hzB, fun hzK => by have h1 := hK_raw_slab z ⟨hzK, hzB⟩; linarith [(abs_le.mp h1).2]⟩
  have hDm_sub_B1K : Dm_raw ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzN⟩ =>
    ⟨hzB, fun hzK => by have h1 := hK_raw_slab z ⟨hzK, hzB⟩; linarith [(abs_le.mp h1).1]⟩
  have hkp_en_le : ∀ D_cap : Set (Euc N), D_cap ⊆ Metric.ball x₀ r₀ \ M.K →
      r₀⁻¹ * (r₀ ^ N)⁻¹ * (C_KP * r₀ ^ 2 * ∫ z in D_cap, frobNormSq (symGrad M.u (Ω \ M.K) z)) ≤
      C_KP * ext.Cbar_Ahlf := fun D_cap hDsub => by
    have h1 := setIntegral_mono_set hM_el_int (Eventually.of_forall fun _ => s5_frobNormSq_nonneg _) (Eventually.of_forall hDsub)
    have h2 : r₀⁻¹ * (r₀ ^ N)⁻¹ * (C_KP * r₀ ^ 2 * ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z)) =
        C_KP * omegaU M.u M.K Ω x₀ r₀ := by
      unfold omegaU
      rw [zpow_sub₀ (ne_of_gt hr₀), zpow_one, zpow_natCast]
      field_simp [ne_of_gt hr₀]
    calc r₀⁻¹ * (r₀ ^ N)⁻¹ * (C_KP * r₀ ^ 2 * ∫ z in D_cap, frobNormSq (symGrad M.u (Ω \ M.K) z))
        ≤ r₀⁻¹ * (r₀ ^ N)⁻¹ * (C_KP * r₀ ^ 2 * ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = C_KP * omegaU M.u M.K Ω x₀ r₀ := h2
      _ ≤ C_KP * ext.Cbar_Ahlf := mul_le_mul_of_nonneg_left (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).1 (le_of_lt hC_KP_pos)
  have hv_p_le : (∫ y in Dp1, ‖v y - a_unit.eval y‖ ^ 2) ≤ (L⁻¹) ^ 2 * C_KP * ext.Cbar_Ahlf := by
    rw [show (fun y => ‖v y - a_unit.eval y‖ ^ 2) = _ from funext hv_a_eq, integral_const_mul]
    have hcov : (∫ z in T '' Dp1, ‖M.u z - aPos_raw.eval z‖ ^ 2) = r₀ ^ N * ∫ y in Dp1, ‖M.u (T y) - aPos_raw.eval (T y)‖ ^ 2 := by
      simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr₀ hDp1_meas (f := fun z => ‖M.u z - aPos_raw.eval z‖ ^ 2)
    have hinv : (∫ y in Dp1, ‖M.u (T y) - aPos_raw.eval (T y)‖ ^ 2) = (r₀ ^ N)⁻¹ * ∫ z in T '' Dp1, ‖M.u z - aPos_raw.eval z‖ ^ 2 := by
      rw [hcov, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr₀))]
    rw [hinv, show (L⁻¹) ^ 2 * r₀⁻¹ * ((r₀ ^ N)⁻¹ * ∫ z in T '' Dp1, ‖M.u z - aPos_raw.eval z‖ ^ 2) =
      (L⁻¹) ^ 2 * (r₀⁻¹ * (r₀ ^ N)⁻¹ * ∫ z in T '' Dp1, ‖M.u z - aPos_raw.eval z‖ ^ 2) by ring,
      show (L⁻¹) ^ 2 * C_KP * ext.Cbar_Ahlf = (L⁻¹) ^ 2 * (C_KP * ext.Cbar_Ahlf) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc r₀⁻¹ * (r₀ ^ N)⁻¹ * ∫ z in T '' Dp1, ‖M.u z - aPos_raw.eval z‖ ^ 2
        ≤ r₀⁻¹ * (r₀ ^ N)⁻¹ * ∫ z in Dp_raw, ‖M.u z - aPos_raw.eval z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hKP_raw.1 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hT_Dp1)) (by positivity)
      _ ≤ r₀⁻¹ * (r₀ ^ N)⁻¹ * (C_KP * r₀ ^ 2 * ∫ z in Dp_raw, frobNormSq (symGrad M.u (Ω \ M.K) z)) :=
          mul_le_mul_of_nonneg_left hKP_raw.2.2.1 (by positivity)
      _ ≤ C_KP * ext.Cbar_Ahlf := hkp_en_le Dp_raw hDp_sub_B1K
  have hv_n_le : (∫ y in Dm1, ‖v y‖ ^ 2) ≤ (L⁻¹) ^ 2 * C_KP * ext.Cbar_Ahlf := by
    rw [show (fun y => ‖v y‖ ^ 2) = _ from funext hv_0_eq, integral_const_mul]
    have hcov : (∫ z in T '' Dm1, ‖M.u z - aNeg_raw.eval z‖ ^ 2) = r₀ ^ N * ∫ y in Dm1, ‖M.u (T y) - aNeg_raw.eval (T y)‖ ^ 2 := by
      simpa [smul_eq_mul] using s5_setIntegral_affine_sim R x₀ hr₀ hDm1_meas (f := fun z => ‖M.u z - aNeg_raw.eval z‖ ^ 2)
    have hinv : (∫ y in Dm1, ‖M.u (T y) - aNeg_raw.eval (T y)‖ ^ 2) = (r₀ ^ N)⁻¹ * ∫ z in T '' Dm1, ‖M.u z - aNeg_raw.eval z‖ ^ 2 := by
      rw [hcov, inv_mul_cancel_left₀ (pow_ne_zero N (ne_of_gt hr₀))]
    rw [hinv, show (L⁻¹) ^ 2 * r₀⁻¹ * ((r₀ ^ N)⁻¹ * ∫ z in T '' Dm1, ‖M.u z - aNeg_raw.eval z‖ ^ 2) =
      (L⁻¹) ^ 2 * (r₀⁻¹ * (r₀ ^ N)⁻¹ * ∫ z in T '' Dm1, ‖M.u z - aNeg_raw.eval z‖ ^ 2) by ring,
      show (L⁻¹) ^ 2 * C_KP * ext.Cbar_Ahlf = (L⁻¹) ^ 2 * (C_KP * ext.Cbar_Ahlf) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc r₀⁻¹ * (r₀ ^ N)⁻¹ * ∫ z in T '' Dm1, ‖M.u z - aNeg_raw.eval z‖ ^ 2
        ≤ r₀⁻¹ * (r₀ ^ N)⁻¹ * ∫ z in Dm_raw, ‖M.u z - aNeg_raw.eval z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hKP_raw.2.1 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hT_Dm1)) (by positivity)
      _ ≤ r₀⁻¹ * (r₀ ^ N)⁻¹ * (C_KP * r₀ ^ 2 * ∫ z in Dm_raw, frobNormSq (symGrad M.u (Ω \ M.K) z)) :=
          mul_le_mul_of_nonneg_left hKP_raw.2.2.2 (by positivity)
      _ ≤ C_KP * ext.Cbar_Ahlf := hkp_en_le Dm_raw hDm_sub_B1K
  exact ⟨ν, R, _, M', L, a_unit, v, hν, hR, fun _ => rfl, hM'_K, hM'_u, hB1_pre, hK'_cl, hK'_slab,
    fun y s hs hys => (hAhlf_ball y s hs hys).1, fun y hy s hs hys => (hAhlf_ball y s hs hys).2 hy,
    ⟨hM'u_w12.1, hM'u_int⟩, hM'u_en, hL_pos, hL_ge, ha_unit_rig, ha_unit_L2,
    ⟨hv_sub.1, hv_int⟩, hv_en, hv_intp, hv_p_le, hv_intn, hv_n_le⟩

/-- **Step 1 + Step 2 Contradiction Limit Package**:
Given a sequence of counterexamples `(M_raw k, x_raw k, r_raw k)` with `h_raw k (r_raw k) → 0` and
`jumpNorm (M_raw k) ... → ∞`, rescales to `B_1`, extracts the Blaschke/Radon/GSBD^2 limit
`(K_inf, ν_inf, μ_inf, A_inf, v_inf, a_inf, P_pos, Sigma_inf)`, and proves:
- `D^+_{1/100} ⊆ P_pos`, `Disjoint D^-_{1/100} P_pos`, `perimeter P_pos B_1 < ⊤`,
- `Sigma_inf := reducedBoundary P_pos ∩ B_1 ⊆ K_inf`, `H^{N-1}(Sigma_inf) < ⊤`,
- lower semicontinuity `H^{N-1}(Sigma_inf ∩ U) ≤ liminf_k H^{N-1}(K_k ∩ U)` and `≤ ν_inf U`,
- null bad set `Z_bad` (`H^{N-1}(Z_bad) = 0`) off which every `x₀ ∈ Sigma_inf \ Z_bad` has
  exact multiplicity `1` (`ν_inf(B(x₀, r)) / (ω_{N-1} r^{N-1}) → 1`), tangent-slab flatness
  (`∀ ε > 0, ∀ᶠ r, ∀ y ∈ K_inf ∩ B(x₀, r), |⟪y - x₀, ν₀⟫| ≤ ε r`), two-phase components
  `(C_m, C_l)` of `B_1 \ K_inf` with `C_m ⊆ P_pos`, `C_l ⊆ B_1 \ (K_inf ∪ P_pos)` and density `1`
  on upper/lower half-balls, and `H^{N-1}(Sigma_inf ∩ B(x₀, r)) / (ω_{N-1} r^{N-1}) → 1`. -/
private lemma s5_step1_contradiction_package {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    (Ω_raw : ℕ → Set (Euc N)) (h_raw : ℕ → Gauge)
    (M_raw : ∀ k, GriffithAlmostMinimizer (Ω_raw k) CE (h_raw k))
    (x_raw : ℕ → Euc N) (r_raw : ℕ → ℝ)
    (hr_raw : ∀ k, 0 < r_raw k) (hx_raw : ∀ k, x_raw k ∈ (M_raw k).K)
    (hB_raw : ∀ k, Metric.ball (x_raw k) (r_raw k) ⊆ Ω_raw k)
    (hh_raw : ∀ k, (h_raw k).val (r_raw k) ≤ ext.eps_Ahlf)
    (hβ_raw : ∀ k, betaK (M_raw k).K (x_raw k) (r_raw k) ≤ 1 / 100)
    (hJ_raw : ∀ k, 0 < jumpNorm (M_raw k).u (M_raw k).K (Ω_raw k) (x_raw k) (r_raw k))
    (hsmall_raw : ∀ k, (h_raw k).val (r_raw k) + (jumpNorm (M_raw k).u (M_raw k).K (Ω_raw k) (x_raw k) (r_raw k))⁻¹ ≤
      1 / ((k : ℝ) + 1)) :
    let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    ∃ (σ : ℕ → ℕ) (ν_seq : ℕ → Euc N) (R_seq : ℕ → (Euc N ≃ₗᵢ[ℝ] Euc N))
      (K_seq : ℕ → Set (Euc N)) (v_seq : ℕ → Euc N → Euc N)
      (K_inf A_inf P_pos Z_bad : Set (Euc N)) (v_inf : Euc N → Euc N)
      (ν_inf : Measure (Euc N)) (a_inf : AffineMapN N),
      StrictMono σ ∧
      (∀ k, IsOptimalNormal (M_raw (σ k)).K (x_raw (σ k)) (r_raw (σ k)) (ν_seq k)) ∧
      (∀ k, R_seq k (ν_seq k) = e_last) ∧
      (∀ k, K_seq k = (fun y => x_raw (σ k) + r_raw (σ k) • (R_seq k).symm y) ⁻¹' (M_raw (σ k)).K ∩ Metric.ball (0 : Euc N) 1) ∧
      (∀ k, IsRelClosedIn (K_seq k) (Metric.ball (0 : Euc N) 1)) ∧
      (∀ k, InLD (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k)) ∧
      Tendsto (fun k => ∫ y in Metric.ball (0 : Euc N) 1 \ K_seq k,
        frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) y)) atTop (𝓝 0) ∧
      IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1) ∧
      (∀ y ∈ K_inf, |lastCoord hN y| ≤ 1 / 100) ∧
      (∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
        ∀ ε > 0, ∀ᶠ k in atTop,
          (∀ z ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist z y < ε) ∧
          (∀ y ∈ K_inf ∩ C, ∃ z ∈ K_seq k, dist z y < ε)) ∧
      (∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
        Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ C)) atTop ≤ ν_inf C) ∧
      ν_inf (Metric.ball (0 : Euc N) 1) < ⊤ ∧
      (∀ x ∈ K_inf, ∀ r > 0, Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
        (ν_inf (Metric.ball x r)).toReal ≤ ext.C_Ahlf * r ^ (N - 1)) ∧
      MeasurableSet A_inf ∧
      (∀ᵐ z ∂(volume.restrict A_inf), Tendsto (fun k => ‖v_seq k z‖) atTop atTop) ∧
      (∀ᵐ z ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
        Tendsto (fun k => v_seq k z) atTop (𝓝 (v_inf z))) ∧
      a_inf.IsRigid ∧
      P_pos = { y ∈ Metric.ball (0 : Euc N) 1 \ K_inf |
        volume (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ∩ A_inf) = 0 ∧
        ∀ᵐ z ∂(volume.restrict (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y)), v_inf z = a_inf.eval z } ∧
      IsOpen P_pos ∧ P_pos ⊆ Metric.ball (0 : Euc N) 1 ∧
      perimeter P_pos (Metric.ball (0 : Euc N) 1) < ⊤ ∧
      polarCapPos 0 1 (1 / 8) e_last ⊆ P_pos ∧
      Disjoint (polarCapNeg 0 1 (1 / 8) e_last) P_pos ∧
      reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 ⊆ K_inf ∧
      hausdorffEuc (N - 1) (reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) < ⊤ ∧
      (∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
        hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) ∩ U) ≤
          Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ U)) atTop ∧
        hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) ∩ U) ≤ ν_inf U) ∧
      hausdorffEuc (N - 1) Z_bad = 0 ∧
      ∀ x₀ ∈ (reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) \ Z_bad,
        ∃ (C_m C_l : Set (Euc N)) (ν₀ : Euc N),
          ‖ν₀‖ = 1 ∧
          IsOpen C_m ∧ IsConnected C_m ∧ C_m ⊆ P_pos ∧
          IsOpen C_l ∧ IsConnected C_l ∧ C_l ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
          (∀ y ∈ C_m, connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ⊆ C_m) ∧
          (∀ y ∈ C_l, connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ⊆ C_l) ∧
          Tendsto (fun r => (volume (polarCapPos x₀ r 0 ν₀ \ C_m)).toReal / (volume (Metric.ball x₀ r)).toReal) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun r => (volume (polarCapNeg x₀ r 0 ν₀ \ C_l)).toReal / (volume (Metric.ball x₀ r)).toReal) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun r => (hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ r)).toReal /
            (unitBallVol (N - 1) * r ^ (N - 1))) (𝓝[>] 0) (𝓝 1) ∧
          Tendsto (fun r => (ν_inf (Metric.ball x₀ r)).toReal / (unitBallVol (N - 1) * r ^ (N - 1))) (𝓝[>] 0) (𝓝 1) ∧
          (∀ ε > 0, ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ K_inf ∩ Metric.ball x₀ r, |inner ℝ (y - x₀) ν₀| ≤ ε * r) := by
  intro e_last
  obtain ⟨C_KP, hC_KP_pos, hKP⟩ := ext.korn_poincare_cap
  obtain ⟨c_aff, hc_aff_pos, haff⟩ := lemma_5_2_affine_norm_equiv hN zero_lt_one
  have hres := fun k => s5_rescale_one_contradiction hN ext hC_KP_pos hc_aff_pos hKP haff
    (M_raw k) (x_raw k) (hr_raw k) (hx_raw k) (hB_raw k) (hh_raw k) (hβ_raw k) (hJ_raw k)
  choose ν0 R0 h0 M0 L0 a0 v0 hν0 hR0 hh0 hM0K hM0u hB0 hK0_cl hK0_slab hK0_up hK0_low
    hu0_ld hu0_en hL0_pos hL0_ge ha0_rig ha0_L2 hv0_ld hv0_en hv0_ip hv0_ple hv0_in hv0_nle using hres
  let K0 : ℕ → Set (Euc N) := fun k => (M0 k).K ∩ Metric.ball (0 : Euc N) 1
  -- Show h_raw k (r_raw k) → 0 and (L0 k)⁻¹ → 0!
  have hL0_inv_tend : Tendsto (fun k => (L0 k)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => inv_nonneg.mpr (le_of_lt (hL0_pos k))) (fun k => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c_aff)
    have h1 : (L0 k)⁻¹ ≤ c_aff * (jumpNorm (M_raw k).u (M_raw k).K (Ω_raw k) (x_raw k) (r_raw k))⁻¹ := by
      have hposJ := hJ_raw k
      rw [inv_le_iff_one_le_mul₀ (hL0_pos k)]
      have h2 := mul_le_mul_of_nonneg_left (hL0_ge k) (le_of_lt hc_aff_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_aff_pos), one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (le_of_lt hposJ))
      rw [mul_inv_cancel₀ (ne_of_gt hposJ)] at h3
      linarith
    have h2 : (jumpNorm (M_raw k).u (M_raw k).K (Ω_raw k) (x_raw k) (r_raw k))⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
      rw [← one_div ((k : ℝ) + 1)]; have hnn := (h_raw k).nonneg (r_raw k) (hr_raw k); linarith [hsmall_raw k]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hc_aff_pos))
  have hh0_zero : ∀ r, 0 < r → r ≤ 1 → Tendsto (fun k => (h0 k).val r) atTop (𝓝 0) := fun r hr0 hr1 => by
    refine squeeze_zero (fun k => (h0 k).nonneg r hr0) (fun k => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [hh0 k r]
    have h1 := (h_raw k).mono (r_raw k * r) (r_raw k) (mul_pos (hr_raw k) hr0) (by nlinarith [hr_raw k])
    have h2 : (h_raw k).val (r_raw k) ≤ 1 / ((k : ℝ) + 1) := by
      have hposJ := inv_pos.mpr (hJ_raw k); linarith [hsmall_raw k]
    exact le_trans h1 h2
  -- Extract Subsequence 1: a0 (φ₁ k) → a_inf!
  have ha0_bdd : ∀ k, frobNorm (a0 k).A ≤ c_aff ∧ ‖(a0 k).b‖ ≤ c_aff := fun k => by
    have hbn := haff (a0 k) 0 1 (Metric.ball (0 : Euc N) 1) zero_lt_one measurableSet_ball subset_rfl (by simp)
    rw [ha0_L2 k, Real.sqrt_one, mul_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hbn
    have h0b := hbn.1 0 (Metric.mem_ball_self zero_lt_one)
    have hev0 : (a0 k).eval 0 = (a0 k).b := by ext i; simp [AffineMapN.eval, matMulEuc_apply]
    rw [hev0] at h0b; exact ⟨hbn.2, h0b⟩
  obtain ⟨φ₁, a_inf, hφ₁_mono, ha_inf_rig, ha_inf_tend⟩ := s5_rigid_seq_subseq a0 ha0_rig (le_of_lt hc_aff_pos) ha0_bdd
  -- Extract Subsequence 2: Blaschke–Radon compactness on (K0 ∘ φ₁, (M0 ∘ φ₁).u)!
  obtain ⟨φ₂, K_inf, ν_inf, μ_inf, hφ₂_mono, hK_inf_cl, hν_B1, hμ_B1, hHaus2, hν_lsc2, hμ_usc2⟩ :=
    ext.afp00_blaschke_radon_compactness (fun k => K0 (φ₁ k)) (fun k => (M0 (φ₁ k)).u) ext.C_Ahlf ext.Cbar_Ahlf
      (le_trans zero_le_one ext.hC_Ahlf) (le_trans zero_le_one ext.hCbar_Ahlf) (fun k => by
        refine ⟨hK0_cl (φ₁ k), ?_, hu0_ld (φ₁ k), hu0_en (φ₁ k)⟩
        dsimp only [K0]; rw [inter_assoc, inter_self]
        simpa using hK0_up (φ₁ k) 0 1 zero_lt_one subset_rfl)
  let σ₂ : ℕ → ℕ := φ₁ ∘ φ₂
  have hσ₂_mono : StrictMono σ₂ := hφ₁_mono.comp hφ₂_mono
  have hstrain₂ : Tendsto (fun k => ∫ y in Metric.ball (0 : Euc N) 1 \ K0 (σ₂ k),
      frobNormSq (symGrad (v0 (σ₂ k)) (Metric.ball (0 : Euc N) 1 \ K0 (σ₂ k)) y)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => s5_frobNormSq_nonneg _)
      (fun k => hv0_en (σ₂ k))
      (by simpa using ((hL0_inv_tend.comp hσ₂_mono.tendsto_atTop).pow 2).mul_const ext.Cbar_Ahlf)
  -- Extract Subsequence 3: CC21 GSBD^2 compactness on (K0 ∘ σ₂, v0 ∘ σ₂)!
  obtain ⟨φ₃, A_inf, v_inf, hφ₃_mono, hA_meas, _, _, hA_inf, hv_conv, hcc_lsc⟩ :=
    ext.cc21_gsbd_zero_strain_compactness (fun k => K0 (σ₂ k)) (fun k => v0 (σ₂ k)) ext.C_Ahlf
      (le_trans zero_le_one ext.hC_Ahlf) (fun k => by
        refine ⟨hK0_cl (σ₂ k), ?_, hv0_ld (σ₂ k)⟩
        dsimp only [K0]; rw [inter_assoc, inter_self]
        simpa using hK0_up (σ₂ k) 0 1 zero_lt_one subset_rfl) hstrain₂
  let σ : ℕ → ℕ := σ₂ ∘ φ₃
  have hσ_mono : StrictMono σ := hσ₂_mono.comp hφ₃_mono
  let K_seq : ℕ → Set (Euc N) := fun k => K0 (σ k)
  let v_seq : ℕ → Euc N → Euc N := fun k => v0 (σ k)
  have hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ z ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist z y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ z ∈ K_seq k, dist z y < ε) :=
    fun C hC hCB ε hε => hφ₃_mono.tendsto_atTop.eventually (hHaus2 C hC hCB ε hε)
  have hliminf_comp : ∀ (f : ℕ → ℝ≥0∞), Filter.liminf f atTop ≤ Filter.liminf (fun k => f (φ₃ k)) atTop := fun f => by
    rw [Filter.liminf_eq, Filter.liminf_eq]
    exact sSup_le_sSup fun a ha => hφ₃_mono.tendsto_atTop.eventually ha
  have hlimsup_comp : ∀ (f : ℕ → ℝ≥0∞), Filter.limsup (fun k => f (φ₃ k)) atTop ≤ Filter.limsup f atTop := fun f => by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun a ha => hφ₃_mono.tendsto_atTop.eventually ha
  have hν_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      ν_inf U ≤ Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ U)) atTop := fun U hU hUB =>
    le_trans (hν_lsc2 U hU hUB) (hliminf_comp (fun k => hausdorffEuc (N - 1) (K0 (φ₁ (φ₂ k)) ∩ U)))
  have hν_usc : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ C)) atTop ≤ ν_inf C := fun C hC hCB =>
    le_trans (hlimsup_comp (fun k => hausdorffEuc (N - 1) (K0 (φ₁ (φ₂ k)) ∩ C))) (hμ_usc2 C hC hCB).1
  have hμ_usc : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      Filter.limsup (fun k => ENNReal.ofReal (∫ x in C \ K_seq k,
        frobNormSq (symGrad (M0 (σ k)).u (Metric.ball (0 : Euc N) 1 \ K_seq k) x))) atTop ≤ μ_inf C := fun C hC hCB =>
    le_trans (hlimsup_comp (fun k => ENNReal.ofReal (∫ x in C \ K0 (φ₁ (φ₂ k)),
      frobNormSq (symGrad (M0 (φ₁ (φ₂ k))).u (Metric.ball (0 : Euc N) 1 \ K0 (φ₁ (φ₂ k))) x)))) (hμ_usc2 C hC hCB).2
  have hstrain : Tendsto (fun k => ∫ y in Metric.ball (0 : Euc N) 1 \ K_seq k,
      frobNormSq (symGrad (v_seq k) (Metric.ball (0 : Euc N) 1 \ K_seq k) y)) atTop (𝓝 0) :=
    hstrain₂.comp hφ₃_mono.tendsto_atTop
  have hν_fin : ν_inf (Metric.ball (0 : Euc N) 1) < ⊤ := lt_of_le_of_lt hν_B1 ENNReal.ofReal_lt_top
  have hμ_fin : μ_inf (Metric.ball (0 : Euc N) 1) < ⊤ := lt_of_le_of_lt hμ_B1 ENNReal.ofReal_lt_top
  -- K_inf lies in the slab {|x_N| ≤ 1/100}!
  have hK_inf_slab : ∀ y ∈ K_inf, |lastCoord hN y| ≤ 1 / 100 := fun y hy => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := (hHaus {y} isCompact_singleton (Set.singleton_subset_iff.mpr (hK_inf_cl.1 hy)) ε hε).exists
    obtain ⟨z, hzK, hdist⟩ := hk.2 y ⟨hy, Set.mem_singleton y⟩
    have h1 := hK0_slab (σ k) z hzK
    have h2 : |lastCoord hN y - lastCoord hN z| ≤ dist z y := by
      rw [dist_comm, dist_eq_norm]
      have := PiLp.norm_apply_le (y - z) ⟨N - 1, by omega⟩
      simpa [lastCoord, Real.norm_eq_abs] using this
    have htri := abs_sub_abs_le_abs_sub (lastCoord hN y) (lastCoord hN z)
    linarith
  -- Two-sided Ahlfors bounds on ν_inf and finite H^{N-1}(K_inf ∩ B_1)!
  have hν_up : ∀ x ∈ K_inf, ∀ r > 0, Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
      (ν_inf (Metric.ball x r)).toReal ≤ ext.C_Ahlf * r ^ (N - 1) := fun x _ r hr hB2 => by
    have hBr : Metric.ball x r ⊆ Metric.ball (0 : Euc N) 1 := (Metric.ball_subset_ball (by linarith)).trans hB2
    have h1 : ν_inf (Metric.ball x r) ≤ ENNReal.ofReal (ext.C_Ahlf * r ^ (N - 1)) :=
      le_trans (hν_lsc _ Metric.isOpen_ball hBr)
        (le_trans (Filter.liminf_le_liminf (Eventually.of_forall fun k => hK0_up (σ k) x r hr hBr))
          (le_of_eq (tendsto_const_nhds (x := ENNReal.ofReal (ext.C_Ahlf * r ^ (N - 1)))).liminf_eq))
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg (le_trans zero_le_one ext.hC_Ahlf) (pow_nonneg (le_of_lt hr) _))] at htr
  let c_low : ℝ := ext.C_Ahlf⁻¹ * (1 / 4 : ℝ) ^ (N - 1)
  have hc_low : 0 < c_low := mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one ext.hC_Ahlf)) (by positivity)
  have hν_low : ∀ x ∈ K_inf, ∀ r > 0, Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
      c_low * r ^ (N - 1) ≤ (ν_inf (Metric.ball x r)).toReal := fun x hx r hr hB2 => by
    have hcb : Metric.closedBall x (r / 2) ⊆ Metric.ball (0 : Euc N) 1 :=
      (Metric.closedBall_subset_ball (by linarith)).trans hB2
    have hge_ev : ∀ᶠ k in atTop, ENNReal.ofReal (c_low * r ^ (N - 1)) ≤ hausdorffEuc (N - 1) (K_seq k ∩ Metric.closedBall x (r / 2)) := by
      filter_upwards [hHaus {x} isCompact_singleton (Set.singleton_subset_iff.mpr (hK_inf_cl.1 hx)) (r / 4) (by positivity)] with k hk
      obtain ⟨z, hzK, hdist⟩ := hk.2 x ⟨hx, Set.mem_singleton x⟩
      have hsub_cb : Metric.ball z (r / 4) ⊆ Metric.closedBall x (r / 2) := fun w hw => by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hw
        linarith [dist_triangle w z x]
      have hBz_B1 : Metric.ball z (r / 4) ⊆ Metric.ball (0 : Euc N) 1 := hsub_cb.trans hcb
      have hlow_z := hK0_low (σ k) z hzK (r / 4) (by positivity) hBz_B1
      have hfin_z : hausdorffEuc (N - 1) (K_seq k ∩ Metric.ball z (r / 4)) < ⊤ :=
        lt_of_le_of_lt (hK0_up (σ k) z (r / 4) (by positivity) hBz_B1) ENNReal.ofReal_lt_top
      have h1 : ENNReal.ofReal (c_low * r ^ (N - 1)) ≤ hausdorffEuc (N - 1) (K_seq k ∩ Metric.ball z (r / 4)) := by
        rw [← ENNReal.ofReal_toReal hfin_z.ne]; refine ENNReal.ofReal_le_ofReal ?_
        have heq : c_low * r ^ (N - 1) = ext.C_Ahlf⁻¹ * (r / 4) ^ (N - 1) := by
          dsimp only [c_low]; rw [div_pow, one_pow, div_pow]; ring
        rwa [heq]
      exact le_trans h1 (measure_mono (inter_subset_inter_right _ hsub_cb))
    have h2 : ENNReal.ofReal (c_low * r ^ (N - 1)) ≤ ν_inf (Metric.ball x r) := by
      calc ENNReal.ofReal (c_low * r ^ (N - 1))
          ≤ Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ Metric.closedBall x (r / 2))) atTop :=
            le_trans (le_of_eq (tendsto_const_nhds (x := ENNReal.ofReal (c_low * r ^ (N - 1)))).limsup_eq.symm)
              (Filter.limsup_le_limsup hge_ev)
        _ ≤ ν_inf (Metric.closedBall x (r / 2)) := hν_usc _ (isCompact_closedBall _ _) hcb
        _ ≤ ν_inf (Metric.ball x r) := measure_mono (Metric.closedBall_subset_ball (by linarith))
    have htr := ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono ((Metric.ball_subset_ball (by linarith)).trans hB2)) hν_fin).ne h2
    rwa [ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hc_low) (pow_nonneg (le_of_lt hr) _))] at htr
  have hK_inf_fin : hausdorffEuc (N - 1) (K_inf ∩ Metric.ball (0 : Euc N) 1) < ⊤ := by
    rw [inter_eq_left.mpr hK_inf_cl.1]
    refine s5_hausdorffEuc_finite_of_lower_dens hN hc_low hK_inf_cl.1 hν_fin fun x hx r hr hB2 => ?_
    have hfin := lt_of_le_of_lt (measure_mono ((Metric.ball_subset_ball (by linarith)).trans hB2)) hν_fin
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal (hν_low x hx r hr hB2)
  -- Step 1 two-phase lower semicontinuity!
  let P_pos := { y ∈ Metric.ball (0 : Euc N) 1 \ K_inf |
    volume (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ∩ A_inf) = 0 ∧
    ∀ᵐ z ∂(volume.restrict (connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y)), v_inf z = a_inf.eval z }
  obtain ⟨hP_open, hP_sub_B1K, hP_comp, hP_per_fin, hSig_sub_K, hSig_lsc⟩ :=
    s5_step1_two_phase_lsc hN ext ha_inf_rig (fun k => hv0_ld (σ k)) hstrain hK_inf_cl hK_inf_fin
      hHaus hν_usc hA_meas hA_inf hv_conv hcc_lsc
  have hP_sub : P_pos ⊆ Metric.ball (0 : Euc N) 1 := hP_sub_B1K.trans Set.sdiff_subset
  let Sigma_inf := reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1
  have hSig_fin : hausdorffEuc (N - 1) Sigma_inf < ⊤ :=
    lt_of_le_of_lt (measure_mono hSig_sub_K) (by rwa [inter_eq_left.mpr hK_inf_cl.1] at hK_inf_fin)
  -- Verify a_inf ≠ 0 and polar-cap membership D^+_{1/8} ⊆ P_pos, Disjoint D^-_{1/8} P_pos!
  have ha_inf_L2 : (∫ y in Metric.ball (0 : Euc N) 1, ‖a_inf.eval y‖ ^ 2) = 1 := by
    have hL2_diff := s5_affine_L2_tendsto (fun k => a0 (φ₁ k)) a_inf 0 zero_lt_one ha_inf_tend
    have ha_cont := s5_affine_eval_cont a_inf
    have ha_int : IntegrableOn (fun y => ‖a_inf.eval y‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume :=
      (ha_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
    have hsq_tend : Tendsto (fun k => Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖(a0 (φ₁ k)).eval y‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖a_inf.eval y‖ ^ 2))) := by
      have h1 : ∀ k, |Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖(a0 (φ₁ k)).eval y‖ ^ 2) -
          Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖a_inf.eval y‖ ^ 2)| ≤
          Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖(a0 (φ₁ k)).eval y - a_inf.eval y‖ ^ 2) := fun k => by
        -- Use L^2 triangle inequality via √(∫ f^2) - √(∫ g^2) ≤ √(∫ (f-g)^2)!
        have hf_int : IntegrableOn (fun y => ‖(a0 (φ₁ k)).eval y‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume :=
          ((s5_affine_eval_cont _).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
        have hd_int : IntegrableOn (fun y => ‖(a0 (φ₁ k)).eval y - a_inf.eval y‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume :=
          ((((s5_affine_eval_cont _).sub ha_cont).norm).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
        have htri_int : ∀ (f g : Euc N → Euc N),
            IntegrableOn (fun y => ‖f y‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume →
            IntegrableOn (fun y => ‖g y‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume →
            IntegrableOn (fun y => ‖f y - g y‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume →
            Continuous f → Continuous g →
            Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖f y‖ ^ 2) ≤
              Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) +
              Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) := fun f g hfi hgi hdi hfc hgc => by
          have hcross : IntegrableOn (fun y => ‖g y‖ * ‖f y - g y‖) (Metric.ball (0 : Euc N) 1) volume :=
            (hgc.norm.mul (hfc.sub hgc).norm).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
          have hcs : (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) ^ 2 ≤
              (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) * (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) := by
            have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) +
                2 * t * (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) +
                (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) := fun t => by
              have heq : t ^ 2 * (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) +
                  2 * t * (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) +
                  (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) =
                  ∫ y in Metric.ball (0 : Euc N) 1, (t * ‖g y‖ + ‖f y - g y‖) ^ 2 := by
                have h1 := integral_add (hgi.const_mul (t ^ 2)) (hcross.const_mul (2 * t))
                have h2 := integral_add ((hgi.const_mul (t ^ 2)).add (hcross.const_mul (2 * t))) hdi
                simp only [Pi.add_apply, integral_const_mul] at h1 h2
                rw [← h1, ← h2]
                exact setIntegral_congr_fun measurableSet_ball fun y _ => by ring
              rw [heq]; exact integral_nonneg fun _ => sq_nonneg _
            by_cases hA0 : (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) = 0
            · have hq' := fun t => hq t; simp only [hA0, mul_zero, zero_add] at hq'
              have hB0 : (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) = 0 := by
                by_contra hne
                have h := hq' (-((∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) + 1) / (2 * ∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖))
                have hc : 2 * (-((∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) + 1) /
                    (2 * ∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖)) *
                    (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) =
                    -((∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) + 1) := by field_simp [hne]
                rw [hc] at h; linarith
              rw [hA0, hB0]; norm_num
            · have hApos : 0 < ∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2 :=
                lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm hA0)
              have h := hq (-(∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) / ∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2)
              have hmul := mul_nonneg (le_of_lt hApos) h
              have hsimp : (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) *
                  ((-(∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) / ∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) ^ 2 *
                    (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) +
                    2 * (-(∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) / ∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) *
                      (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) +
                    (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2)) =
                  (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) * (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) -
                  (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) ^ 2 := by field_simp [ne_of_gt hApos]; ring
              linarith
          have hcs_sqrt : (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) ≤
              Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) * Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) := by
            rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
            exact Real.le_sqrt_of_sq_le hcs
          have hpt_sq : ∀ y, ‖f y‖ ^ 2 ≤ ‖g y‖ ^ 2 + 2 * (‖g y‖ * ‖f y - g y‖) + ‖f y - g y‖ ^ 2 := fun y => by
            have h1 : ‖f y‖ ≤ ‖g y‖ + ‖f y - g y‖ := by simpa [add_sub_cancel] using norm_add_le (g y) (f y - g y)
            nlinarith [norm_nonneg (f y), norm_nonneg (g y), norm_nonneg (f y - g y)]
          have hint_sq : (∫ y in Metric.ball (0 : Euc N) 1, ‖f y‖ ^ 2) ≤
              (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) + 2 * (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ * ‖f y - g y‖) +
              (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) := by
            have h1 := integral_mono hfi ((hgi.add (hcross.const_mul 2)).add hdi) (fun y => hpt_sq y)
            have h2 := integral_add (hgi.add (hcross.const_mul 2)) hdi
            have h3 := integral_add hgi (hcross.const_mul 2)
            simp only [Pi.add_apply, integral_const_mul] at h1 h2 h3
            linarith
          have hsq_le : (∫ y in Metric.ball (0 : Euc N) 1, ‖f y‖ ^ 2) ≤
              (Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) + Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2)) ^ 2 := by
            have h1 : (Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) + Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2)) ^ 2 =
                (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) + 2 * (Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖g y‖ ^ 2) * Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2)) +
                (∫ y in Metric.ball (0 : Euc N) 1, ‖f y - g y‖ ^ 2) := by
              rw [add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; ring
            linarith
          exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_le⟩
        have h_up := htri_int (a0 (φ₁ k)).eval a_inf.eval hf_int ha_int hd_int (s5_affine_eval_cont _) ha_cont
        have hd_rev : IntegrableOn (fun y => ‖a_inf.eval y - (a0 (φ₁ k)).eval y‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume := by
          simpa only [norm_sub_rev] using hd_int
        have h_dn := htri_int a_inf.eval (a0 (φ₁ k)).eval ha_int hf_int hd_rev ha_cont (s5_affine_eval_cont _)
        simp_rw [fun y => norm_sub_rev (a_inf.eval y)] at h_dn
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun k => Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖(a0 (φ₁ k)).eval y - a_inf.eval y‖ ^ 2)) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp hL2_diff
        rw [Real.sqrt_zero] at h; exact h
      obtain ⟨K, hK⟩ := (ht0.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
      exact ⟨K, fun k hk => by rw [Real.dist_eq]; exact lt_of_le_of_lt (h1 k) (hK k hk)⟩
    have hconst1 : (fun k => Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖(a0 (φ₁ k)).eval y‖ ^ 2)) = fun _ => 1 :=
      funext fun k => by rw [ha0_L2 (φ₁ k), Real.sqrt_one]
    rw [hconst1] at hsq_tend
    have hsqrt1 : Real.sqrt (∫ y in Metric.ball (0 : Euc N) 1, ‖a_inf.eval y‖ ^ 2) = 1 :=
      tendsto_nhds_unique hsq_tend tendsto_const_nhds
    have hnn : 0 ≤ ∫ y in Metric.ball (0 : Euc N) 1, ‖a_inf.eval y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    nlinarith [Real.sq_sqrt hnn]
  have ha_inf_ne0 : a_inf ≠ ⟨0, 0⟩ := fun h0 => by
    have h0y : ∀ y, a_inf.eval y = 0 := fun y => by rw [h0]; ext i; simp [AffineMapN.eval, matMulEuc_apply]
    have hzero : (∫ y in Metric.ball (0 : Euc N) 1, ‖a_inf.eval y‖ ^ 2) = 0 := by
      have heq : (fun y => ‖a_inf.eval y‖ ^ 2) = fun _ => 0 := funext fun y => by simp [h0y]
      rw [heq, integral_zero]
    linarith
  have hB1K_inf_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K_inf) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_inf_cl
    have heq : Metric.ball (0 : Euc N) 1 \ K_inf = Metric.ball (0 : Euc N) 1 \ F := by ext z; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  -- Prove D^+_{1/8} ⊆ P_pos and Disjoint D^-_{1/8} P_pos!
  have hDp_sub_P : polarCapPos 0 1 (1 / 8) e_last ⊆ P_pos := by
    let Dp1 := polarCapPos (0 : Euc N) 1 (1 / 100) e_last
    have hDp1_eq : Dp1 = Metric.ball (0 : Euc N) 1 ∩ { x : Euc N | (1 / 100 : ℝ) < inner ℝ (x - 0) e_last } := rfl
    have hDp1_open : IsOpen Dp1 := by
      rw [hDp1_eq]
      exact Metric.isOpen_ball.inter (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
    have hDp1_conv : Convex ℝ Dp1 := by
      rw [hDp1_eq]
      exact (convex_ball (0 : Euc N) 1).inter (fun x hx y hy a b ha hb hab => by
        change (1 / 100 : ℝ) < inner ℝ ((a • x + b • y) - 0) e_last
        have hx' : (1 / 100 : ℝ) < inner ℝ x e_last := by simpa [sub_zero] using hx
        have hy' : (1 / 100 : ℝ) < inner ℝ y e_last := by simpa [sub_zero] using hy
        rw [sub_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · have h1 := mul_lt_mul_of_pos_left hx' ha_pos
          have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
          have h3 : a * (1 / 100 : ℝ) + b * (1 / 100 : ℝ) = 1 / 100 := by rw [← add_mul, hab, one_mul]
          linarith)
    have hp0_mem : (1 / 2 : ℝ) • e_last ∈ Dp1 := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), s5_eN_norm hN]; norm_num
      · change (1 / 100 : ℝ) < inner ℝ ((1 / 2 : ℝ) • e_last - 0) e_last
        rw [sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN]; norm_num
    have hDp1_conn : IsConnected Dp1 := ⟨⟨_, hp0_mem⟩, hDp1_conv.isPreconnected⟩
    have hDp1_sub_B1K : Dp1 ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := fun z ⟨hzB, hzP⟩ =>
      ⟨hzB, fun hzK => by
        have h1 := hK_inf_slab z hzK
        have h2 : (1 / 100 : ℝ) < lastCoord hN z := by simpa [e_last, sub_zero, s5_inner_eN hN] using hzP
        linarith [(abs_le.mp h1).2]⟩
    let C_p := connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) ((1 / 2 : ℝ) • e_last)
    have hCp_open : IsOpen C_p := hB1K_inf_open.connectedComponentIn
    have hCp_conn : IsConnected C_p := isConnected_connectedComponentIn_iff.mpr (hDp1_sub_B1K hp0_mem)
    have hCp_sub : C_p ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := connectedComponentIn_subset _ _
    have hDp1_in_Cp : Dp1 ⊆ C_p := hDp1_conn.2.subset_connectedComponentIn hp0_mem hDp1_sub_B1K
    have hL2_Dp1 : Tendsto (fun k => ∫ y in Dp1, ‖v_seq k y - a_inf.eval y‖ ^ 2) atTop (𝓝 0) := by
      have ha_L2 := (s5_affine_L2_tendsto (fun k => a0 (φ₁ k)) a_inf 0 zero_lt_one ha_inf_tend).comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
      have hv_a_tend : Tendsto (fun k => ∫ y in Dp1, ‖v_seq k y - (a0 (σ k)).eval y‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
          (fun k => hv0_ple (σ k))
          (by simpa using (((hL0_inv_tend.comp hσ_mono.tendsto_atTop).pow 2).mul_const C_KP).mul_const ext.Cbar_Ahlf)
      have hle_k : ∀ k, (∫ y in Dp1, ‖v_seq k y - a_inf.eval y‖ ^ 2) ≤
          2 * (∫ y in Dp1, ‖v_seq k y - (a0 (σ k)).eval y‖ ^ 2) +
          2 * (∫ y in Metric.ball (0 : Euc N) 1, ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2) := fun k => by
        have hint1 := hv0_ip (σ k)
        have hint2 : IntegrableOn (fun y => ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2) Dp1 volume :=
          ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a_inf)).norm).pow 2).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1) |>.mono_set (fun y hy => Metric.ball_subset_closedBall hy.1)
        have hDp1_dom : Dp1 ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun y ⟨hyB, hyP⟩ =>
          ⟨hyB, fun hyK => by
            have h1 := hK0_slab (σ k) y hyK
            have h2 : (1 / 100 : ℝ) < lastCoord hN y := by simpa [e_last, sub_zero, s5_inner_eN hN] using hyP
            linarith [(abs_le.mp h1).2]⟩
        have haes : AEStronglyMeasurable (fun y => ‖v_seq k y - a_inf.eval y‖ ^ 2) (volume.restrict Dp1) :=
          (((s5_weakGrad_spec (hv0_ld (σ k)).1).1.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hDp1_dom le_rfl)).sub
            (s5_affine_eval_cont a_inf).aestronglyMeasurable).norm.pow 2
        have hpt : ∀ y, ‖v_seq k y - a_inf.eval y‖ ^ 2 ≤ 2 * ‖v_seq k y - (a0 (σ k)).eval y‖ ^ 2 + 2 * ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2 := fun y => by
          have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq k y) ((a0 (σ k)).eval y) (a_inf.eval y)
          nlinarith [norm_nonneg (v_seq k y - a_inf.eval y), sq_nonneg (‖v_seq k y - (a0 (σ k)).eval y‖ - ‖(a0 (σ k)).eval y - a_inf.eval y‖)]
        have hint_lhs : IntegrableOn (fun y => ‖v_seq k y - a_inf.eval y‖ ^ 2) Dp1 volume :=
          ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun y => by
            change ‖‖v_seq k y - a_inf.eval y‖ ^ 2‖ ≤ 2 * ‖v_seq k y - (a0 (σ k)).eval y‖ ^ 2 + 2 * ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
        have hle := integral_mono hint_lhs ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
        have hadd := integral_add (hint1.const_mul 2) (hint2.const_mul 2)
        simp only [Pi.add_apply, integral_const_mul] at hle hadd
        have h2_le : (∫ y in Dp1, ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2) ≤
            ∫ y in Metric.ball (0 : Euc N) 1, ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2 :=
          setIntegral_mono_set
            (((((s5_affine_eval_cont (a0 (σ k))).sub (s5_affine_eval_cont a_inf)).norm).pow 2).continuousOn.integrableOn_compact
              (μ := volume) (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall)
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun (y : Euc N) (hy : y ∈ Dp1) => hy.1)
        dsimp only [Dp1, e_last, v_seq] at hle hadd h2_le ⊢
        linarith [hle, hadd, h2_le]
      exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle_k (by simpa [σ, σ₂] using (hv_a_tend.const_mul 2).add (ha_L2.const_mul 2))
    have hB_in_Dp1 : Metric.closedBall ((1 / 2 : ℝ) • e_last) (1 / 4) ⊆ Dp1 := fun y hy => by
      have h1 : dist y ((1 / 2 : ℝ) • e_last) ≤ 1 / 4 := hy
      have h2 : ‖(1 / 2 : ℝ) • e_last‖ = 1 / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), s5_eN_norm hN, mul_one]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have htri := dist_triangle y ((1 / 2 : ℝ) • e_last) 0; rw [dist_zero_right, dist_zero_right] at htri; linarith
      · change (1 / 100 : ℝ) < inner ℝ (y - 0) e_last; rw [sub_zero]
        have hdiff : inner ℝ y e_last = 1 / 2 + inner ℝ (y - (1 / 2 : ℝ) • e_last) e_last := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN, one_pow, mul_one]; ring
        have hcs : |inner ℝ (y - (1 / 2 : ℝ) • e_last) e_last| ≤ 1 / 4 := by
          calc |inner ℝ (y - (1 / 2 : ℝ) • e_last) e_last| ≤ ‖y - (1 / 2 : ℝ) • e_last‖ * ‖e_last‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 / 4 := by rw [s5_eN_norm hN, mul_one]; simpa [dist_eq_norm] using h1
        linarith [(abs_le.mp hcs).1]
    rcases s5_component_rigid_dichotomy hN ext (fun k => hv0_ld (σ k)) hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv
        hCp_open hCp_conn hCp_sub with hCp_inf | ⟨a_p, _, hCp_A, hCp_v, hCp_L2⟩
    · exfalso
      have hDp1_pos : 0 < volume (Dp1 ∩ A_inf) := by
        have hvol_pos : 0 < volume Dp1 := hDp1_open.measure_pos volume ⟨_, hp0_mem⟩
        have hnull : volume (Dp1 \ A_inf) = 0 := measure_mono_null (Set.sdiff_subset_sdiff_left hDp1_in_Cp) hCp_inf
        by_contra h0; push Not at h0
        exact hvol_pos.ne' (measure_mono_null (fun z hz => by by_cases hA : z ∈ A_inf; exact Or.inl ⟨hz, hA⟩; exact Or.inr ⟨hz, hA⟩)
          (measure_union_null (le_antisymm h0 bot_le) hnull))
      have hae_top : ∀ᵐ y ∂(volume.restrict (Dp1 ∩ A_inf)),
          Tendsto (fun k => ENNReal.ofReal (‖v_seq k y - a_inf.eval y‖ ^ 2)) atTop (𝓝 (⊤ : ℝ≥0∞)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hA_inf] with y hy
        have hnorm_top : Tendsto (fun k => ‖v_seq k y - a_inf.eval y‖) atTop atTop :=
          tendsto_atTop_mono (fun k => norm_sub_norm_le (v_seq k y) (a_inf.eval y)) (hy.atTop_add tendsto_const_nhds)
        have hsq_top : Tendsto (fun k => ‖v_seq k y - a_inf.eval y‖ ^ 2) atTop atTop := by
          rw [tendsto_atTop_atTop] at hnorm_top ⊢
          intro b; obtain ⟨K, hK⟩ := hnorm_top (max 1 b)
          exact ⟨K, fun k hk => by have h1 := hK k hk; nlinarith [le_max_left 1 b, le_max_right 1 b]⟩
        exact ENNReal.tendsto_ofReal_atTop.comp hsq_top
      have hfat : ∫⁻ _y in Dp1 ∩ A_inf, (⊤ : ℝ≥0∞) ≤ 0 := by
        calc ∫⁻ _y in Dp1 ∩ A_inf, (⊤ : ℝ≥0∞)
            = ∫⁻ y in Dp1 ∩ A_inf, liminf (fun k => ENNReal.ofReal (‖v_seq k y - a_inf.eval y‖ ^ 2)) atTop :=
              lintegral_congr_ae (by filter_upwards [hae_top] with y hy; exact hy.liminf_eq.symm)
          _ ≤ liminf (fun k => ∫⁻ y in Dp1 ∩ A_inf, ENNReal.ofReal (‖v_seq k y - a_inf.eval y‖ ^ 2)) atTop := by
              refine lintegral_liminf_le' fun k => ?_
              have hDp1_dom : Dp1 ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun y ⟨hyB, hyP⟩ =>
                ⟨hyB, fun hyK => by have h1 := hK0_slab (σ k) y hyK; have h2 : (1 / 100 : ℝ) < lastCoord hN y := by simpa [e_last, sub_zero, s5_inner_eN hN] using hyP
                                    linarith [(abs_le.mp h1).2]⟩
              exact (((s5_weakGrad_spec (hv0_ld (σ k)).1).1.1.aestronglyMeasurable.mono_measure
                (Measure.restrict_mono (inter_subset_left.trans hDp1_dom) le_rfl)).sub
                (s5_affine_eval_cont a_inf).aestronglyMeasurable).norm.pow 2 |>.aemeasurable.ennreal_ofReal
          _ ≤ liminf (fun k => ENNReal.ofReal (∫ y in Dp1, ‖v_seq k y - a_inf.eval y‖ ^ 2)) atTop := by
              refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
              have hDp1_dom : Dp1 ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun y ⟨hyB, hyP⟩ =>
                ⟨hyB, fun hyK => by have h1 := hK0_slab (σ k) y hyK; have h2 : (1 / 100 : ℝ) < lastCoord hN y := by simpa [e_last, sub_zero, s5_inner_eN hN] using hyP
                                    linarith [(abs_le.mp h1).2]⟩
              have hint1 := hv0_ip (σ k)
              have hint2 : IntegrableOn (fun y => ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2) Dp1 volume :=
                ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a_inf)).norm).pow 2).continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 1) |>.mono_set (fun y hy => Metric.ball_subset_closedBall hy.1)
              have haes := (((s5_weakGrad_spec (hv0_ld (σ k)).1).1.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hDp1_dom le_rfl)).sub
                (s5_affine_eval_cont a_inf).aestronglyMeasurable).norm.pow 2
              have hint_Dp1 : IntegrableOn (fun y => ‖v_seq k y - a_inf.eval y‖ ^ 2) Dp1 volume :=
                ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' haes (Eventually.of_forall fun y => by
                  change ‖‖v_seq k y - a_inf.eval y‖ ^ 2‖ ≤ 2 * ‖v_seq k y - (a0 (σ k)).eval y‖ ^ 2 + 2 * ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq k y) ((a0 (σ k)).eval y) (a_inf.eval y)
                  nlinarith [norm_nonneg (v_seq k y - a_inf.eval y), sq_nonneg (‖v_seq k y - (a0 (σ k)).eval y‖ - ‖(a0 (σ k)).eval y - a_inf.eval y‖)])
              rw [ofReal_integral_eq_lintegral_ofReal hint_Dp1 (Eventually.of_forall fun _ => sq_nonneg _)]
              exact lintegral_mono_set inter_subset_left
          _ = 0 := by
              have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL2_Dp1
              rw [ENNReal.ofReal_zero] at ht; exact ht.liminf_eq
      rw [setLIntegral_const, ENNReal.top_mul hDp1_pos.ne'] at hfat
      exact absurd (le_antisymm hfat bot_le) ENNReal.top_ne_zero
    · -- Show a_p = a_inf on closedBall ((1/2)•e_last) (1/4) ⊆ Dp1 ⊆ C_p!
      have heq_ap : a_p = a_inf := by
        have hL2_B := hCp_L2 _ (isCompact_closedBall ((1 / 2 : ℝ) • e_last) (1 / 4)) (hB_in_Dp1.trans hDp1_in_Cp)
        have h0_diff : (∫ y in Metric.ball ((1 / 2 : ℝ) • e_last) (1 / 4), ‖a_p.eval y - a_inf.eval y‖ ^ 2) = 0 := by
          refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
          have hle_k : ∀ k, (∫ y in Metric.ball ((1 / 2 : ℝ) • e_last) (1 / 4), ‖a_p.eval y - a_inf.eval y‖ ^ 2) ≤
              2 * (∫ y in Metric.closedBall ((1 / 2 : ℝ) • e_last) (1 / 4), ‖v_seq k y - a_p.eval y‖ ^ 2) +
              2 * (∫ y in Dp1, ‖v_seq k y - a_inf.eval y‖ ^ 2) := fun k => by
            have hB_dom : Metric.closedBall ((1 / 2 : ℝ) • e_last) (1 / 4) ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun y hy =>
              ⟨(hB_in_Dp1 hy).1, fun hyK => by
                have h1 := hK0_slab (σ k) y hyK
                have h2 : (1 / 100 : ℝ) < lastCoord hN y := by simpa [e_last, sub_zero, s5_inner_eN hN] using (hB_in_Dp1 hy).2
                linarith [(abs_le.mp h1).2]⟩
            have hv2 := ((s5_weakGrad_spec (hv0_ld (σ k)).1).2 _ (isCompact_closedBall _ _) hB_dom).1
            have hint_vp : IntegrableOn (fun y => ‖v_seq k y - a_p.eval y‖ ^ 2) (Metric.closedBall ((1 / 2 : ℝ) • e_last) (1 / 4)) volume :=
              ((hv2.const_mul 2).add (((s5_affine_eval_cont a_p).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.const_mul 2)).mono'
                ((((s5_weakGrad_spec (hv0_ld (σ k)).1).1.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB_dom le_rfl)).sub
                  (s5_affine_eval_cont a_p).aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun y => by
                  change ‖‖v_seq k y - a_p.eval y‖ ^ 2‖ ≤ 2 * ‖v_seq k y‖ ^ 2 + 2 * ‖a_p.eval y‖ ^ 2
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  have htri := norm_sub_le (v_seq k y) (a_p.eval y)
                  nlinarith [norm_nonneg (v_seq k y - a_p.eval y), sq_nonneg (‖v_seq k y‖ - ‖a_p.eval y‖)])
            have hint_va : IntegrableOn (fun y => ‖v_seq k y - a_inf.eval y‖ ^ 2) Dp1 volume := by
              have hint1 := hv0_ip (σ k)
              have hint2 : IntegrableOn (fun y => ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2) Dp1 volume :=
                ((((s5_affine_eval_cont _).sub (s5_affine_eval_cont a_inf)).norm).pow 2).continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 1) |>.mono_set (fun y hy => Metric.ball_subset_closedBall hy.1)
              have hDp1_dom : Dp1 ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun y ⟨hyB, hyP⟩ =>
                ⟨hyB, fun hyK => by have h1 := hK0_slab (σ k) y hyK; have h2 : (1 / 100 : ℝ) < lastCoord hN y := by simpa [e_last, sub_zero, s5_inner_eN hN] using hyP
                                    linarith [(abs_le.mp h1).2]⟩
              exact ((hint1.const_mul 2).add (hint2.const_mul 2)).mono'
                ((((s5_weakGrad_spec (hv0_ld (σ k)).1).1.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hDp1_dom le_rfl)).sub
                  (s5_affine_eval_cont a_inf).aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun y => by
                  change ‖‖v_seq k y - a_inf.eval y‖ ^ 2‖ ≤ 2 * ‖v_seq k y - (a0 (σ k)).eval y‖ ^ 2 + 2 * ‖(a0 (σ k)).eval y - a_inf.eval y‖ ^ 2
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  have htri := norm_sub_le_norm_sub_add_norm_sub (v_seq k y) ((a0 (σ k)).eval y) (a_inf.eval y)
                  nlinarith [norm_nonneg (v_seq k y - a_inf.eval y), sq_nonneg (‖v_seq k y - (a0 (σ k)).eval y‖ - ‖(a0 (σ k)).eval y - a_inf.eval y‖)])
            have hint_diff : IntegrableOn (fun y => ‖a_p.eval y - a_inf.eval y‖ ^ 2) (Metric.ball ((1 / 2 : ℝ) • e_last) (1 / 4)) volume :=
              ((((s5_affine_eval_cont a_p).sub (s5_affine_eval_cont a_inf)).norm).pow 2).continuousOn.integrableOn_compact
                (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
            have h1 := integral_mono hint_diff (((hint_vp.mono_set Metric.ball_subset_closedBall).const_mul 2).add
              ((hint_va.mono_set (Metric.ball_subset_closedBall.trans hB_in_Dp1)).const_mul 2)) (fun y => by
                dsimp only [Pi.add_apply]
                have htri := norm_sub_le_norm_sub_add_norm_sub (a_p.eval y) (v_seq k y) (a_inf.eval y)
                rw [norm_sub_rev (a_p.eval y) (v_seq k y)] at htri
                nlinarith [norm_nonneg (a_p.eval y - a_inf.eval y), sq_nonneg (‖v_seq k y - a_p.eval y‖ - ‖v_seq k y - a_inf.eval y‖)])
            have hadd := integral_add ((hint_vp.mono_set Metric.ball_subset_closedBall).const_mul 2)
              ((hint_va.mono_set (Metric.ball_subset_closedBall.trans hB_in_Dp1)).const_mul 2)
            simp only [Pi.add_apply, integral_const_mul] at h1 hadd
            have hm1 := setIntegral_mono_set hint_vp (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall Metric.ball_subset_closedBall)
            have hm2 := setIntegral_mono_set hint_va (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (Metric.ball_subset_closedBall.trans hB_in_Dp1))
            linarith [h1, hadd, hm1, hm2]
          exact le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using (hL2_B.const_mul 2).add (hL2_Dp1.const_mul 2))
            (Eventually.of_forall hle_k)
        have hae0 : ∀ᵐ y ∂(volume.restrict (Metric.ball ((1 / 2 : ℝ) • e_last) (1 / 4))), ‖a_p.eval y - a_inf.eval y‖ ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
            (((((s5_affine_eval_cont a_p).sub (s5_affine_eval_cont a_inf)).norm).pow 2).continuousOn.integrableOn_compact
              (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall)).mp h0_diff
        refine s5_affine_eq_of_ae_eq_pos_vol hN (x₀ := (1 / 2 : ℝ) • e_last) (U := Metric.ball ((1 / 2 : ℝ) • e_last) (1 / 4))
          (by norm_num : (0 : ℝ) < 1 / 4) measurableSet_ball subset_rfl
          (Metric.isOpen_ball.measure_pos volume ⟨(1 / 2 : ℝ) • e_last, Metric.mem_ball_self (by norm_num)⟩) ?_
        filter_upwards [hae0] with y hy
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a_p.eval y - a_inf.eval y)]))
      rw [heq_ap] at hCp_v
      intro y ⟨hyB, hyP⟩
      have hy_Dp1 : y ∈ Dp1 := ⟨hyB, by linarith [show (1 / 8 : ℝ) < inner ℝ (y - 0) e_last from hyP]⟩
      have hy_Cp : y ∈ C_p := hDp1_in_Cp hy_Dp1
      have hcy_eq : connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y = C_p := (connectedComponentIn_eq hy_Cp).symm
      exact ⟨hCp_sub hy_Cp, by rw [hcy_eq]; exact hCp_A, by rw [hcy_eq]; exact hCp_v⟩
  have hDm_disj_P : Disjoint (polarCapNeg 0 1 (1 / 8) e_last) P_pos := by
    let Dm1 := polarCapNeg (0 : Euc N) 1 (1 / 100) e_last
    have hDm1_eq : Dm1 = Metric.ball (0 : Euc N) 1 ∩ { x : Euc N | (1 / 100 : ℝ) < -(inner ℝ (x - 0) e_last) } := rfl
    have hDm1_open : IsOpen Dm1 := by
      rw [hDm1_eq]
      have hc : Continuous (fun z : Euc N => -(inner ℝ (z - 0) e_last)) :=
        ((continuous_id.sub continuous_const).inner continuous_const).neg
      exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hc)
    have hDm1_conv : Convex ℝ Dm1 := by
      rw [hDm1_eq]
      exact (convex_ball (0 : Euc N) 1).inter (fun x hx y hy a b ha hb hab => by
        change (1 / 100 : ℝ) < -(inner ℝ ((a • x + b • y) - 0) e_last)
        have hx' : (1 / 100 : ℝ) < -(inner ℝ x e_last) := by simpa [sub_zero] using hx
        have hy' : (1 / 100 : ℝ) < -(inner ℝ y e_last) := by simpa [sub_zero] using hy
        rw [sub_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · have h1 := mul_lt_mul_of_pos_left hx' ha_pos
          have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
          have h3 : a * (1 / 100 : ℝ) + b * (1 / 100 : ℝ) = 1 / 100 := by rw [← add_mul, hab, one_mul]
          linarith)
    have hp1_mem : (-(1 / 2 : ℝ)) • e_last ∈ Dm1 := by
      refine ⟨?_, ?_⟩
      · have h12 : (0 : ℝ) < 1 / 2 := by norm_num
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h12, s5_eN_norm hN]; norm_num
      · change (1 / 100 : ℝ) < -(inner ℝ ((-(1 / 2 : ℝ)) • e_last - 0) e_last)
        rw [sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN]; norm_num
    have hDm1_conn : IsConnected Dm1 := ⟨⟨_, hp1_mem⟩, hDm1_conv.isPreconnected⟩
    have hDm1_sub_B1K : Dm1 ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := fun z ⟨hzB, hzN⟩ =>
      ⟨hzB, fun hzK => by
        have h1 := hK_inf_slab z hzK
        have h2 : (1 / 100 : ℝ) < -lastCoord hN z := by simpa [e_last, sub_zero, s5_inner_eN hN] using hzN
        linarith [(abs_le.mp h1).1]⟩
    let C_n := connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) ((-(1 / 2 : ℝ)) • e_last)
    have hCn_open : IsOpen C_n := hB1K_inf_open.connectedComponentIn
    have hCn_conn : IsConnected C_n := isConnected_connectedComponentIn_iff.mpr (hDm1_sub_B1K hp1_mem)
    have hCn_sub : C_n ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := connectedComponentIn_subset _ _
    have hDm1_in_Cn : Dm1 ⊆ C_n := hDm1_conn.2.subset_connectedComponentIn hp1_mem hDm1_sub_B1K
    have hL2_Dm1 : Tendsto (fun k => ∫ y in Dm1, ‖v_seq k y‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
        (fun k => hv0_nle (σ k))
        (by simpa using (((hL0_inv_tend.comp hσ_mono.tendsto_atTop).pow 2).mul_const C_KP).mul_const ext.Cbar_Ahlf)
    refine Set.disjoint_left.mpr fun y ⟨hyB, hyN⟩ hyP => ?_
    have hy_Dm1 : y ∈ Dm1 := ⟨hyB, by linarith [show (1 / 8 : ℝ) < -(inner ℝ (y - 0) e_last) from hyN]⟩
    have hy_Cn : y ∈ C_n := hDm1_in_Cn hy_Dm1
    have hcy_eq : connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y = C_n := (connectedComponentIn_eq hy_Cn).symm
    have hCn_P : C_n ⊆ P_pos := hcy_eq ▸ hP_comp y hyP
    have hB_in_Dm1 : Metric.closedBall ((-(1 / 2 : ℝ)) • e_last) (1 / 4) ⊆ Dm1 := fun z hz => by
      have h1 : dist z ((-(1 / 2 : ℝ)) • e_last) ≤ 1 / 4 := hz
      have h12 : (0 : ℝ) < 1 / 2 := by norm_num
      have h2 : ‖(-(1 / 2 : ℝ)) • e_last‖ = 1 / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h12, s5_eN_norm hN, mul_one]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have htri := dist_triangle z ((-(1 / 2 : ℝ)) • e_last) 0; rw [dist_zero_right, dist_zero_right] at htri; linarith
      · change (1 / 100 : ℝ) < -(inner ℝ (z - 0) e_last); rw [sub_zero]
        have hdiff : inner ℝ z e_last = -(1 / 2) + inner ℝ (z - (-(1 / 2 : ℝ)) • e_last) e_last := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, s5_eN_norm hN, one_pow, mul_one]; ring
        have hcs : |inner ℝ (z - (-(1 / 2 : ℝ)) • e_last) e_last| ≤ 1 / 4 := by
          calc |inner ℝ (z - (-(1 / 2 : ℝ)) • e_last) e_last| ≤ ‖z - (-(1 / 2 : ℝ)) • e_last‖ * ‖e_last‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 / 4 := by rw [s5_eN_norm hN, mul_one]; simpa [dist_eq_norm] using h1
        linarith [(abs_le.mp hcs).2]
    rcases s5_component_rigid_dichotomy hN ext (fun k => hv0_ld (σ k)) hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv
        hCn_open hCn_conn hCn_sub with hCn_inf | ⟨a_n, _, _, hCn_v, hCn_L2⟩
    · have h1 : volume (C_n ∩ A_inf) = 0 := by rw [← hcy_eq]; exact hyP.2.1
      have h0 : volume C_n = 0 := measure_mono_null (fun z hz => by by_cases hA : z ∈ A_inf; exact Or.inl ⟨hz, hA⟩; exact Or.inr ⟨hz, hA⟩)
        (measure_union_null h1 hCn_inf)
      exact (hCn_open.measure_pos volume hCn_conn.nonempty).ne' h0
    · have ha_n_eq : a_n = a_inf := s5_affine_eq_of_ae_eq_pos_vol hN (by norm_num : (0 : ℝ) < 1 / 4) measurableSet_ball subset_rfl
        (Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩)
        (by
          have hBsub := Metric.ball_subset_closedBall.trans (hB_in_Dm1.trans hDm1_in_Cn)
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hBsub hCn_v,
            ae_restrict_of_ae_restrict_of_subset hBsub (by rw [← hcy_eq]; exact hyP.2.2)] with z h1 h2; rw [← h1, h2])
      rw [ha_n_eq] at hCn_L2
      have hL2_B := hCn_L2 _ (isCompact_closedBall ((-(1 / 2 : ℝ)) • e_last) (1 / 4)) (hB_in_Dm1.trans hDm1_in_Cn)
      have h0_a : (∫ z in Metric.ball ((-(1 / 2 : ℝ)) • e_last) (1 / 4), ‖a_inf.eval z‖ ^ 2) = 0 := by
        refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
        have hle_k : ∀ k, (∫ z in Metric.ball ((-(1 / 2 : ℝ)) • e_last) (1 / 4), ‖a_inf.eval z‖ ^ 2) ≤
            2 * (∫ z in Metric.closedBall ((-(1 / 2 : ℝ)) • e_last) (1 / 4), ‖v_seq k z - a_inf.eval z‖ ^ 2) +
            2 * (∫ z in Dm1, ‖v_seq k z‖ ^ 2) := fun k => by
          have hB_dom : Metric.closedBall ((-(1 / 2 : ℝ)) • e_last) (1 / 4) ⊆ Metric.ball (0 : Euc N) 1 \ K_seq k := fun z hz =>
            ⟨(hB_in_Dm1 hz).1, fun hzK => by
              have h1 := hK0_slab (σ k) z hzK
              have h2 : (1 / 100 : ℝ) < -lastCoord hN z := by simpa [e_last, sub_zero, s5_inner_eN hN] using (hB_in_Dm1 hz).2
              linarith [(abs_le.mp h1).1]⟩
          have hv2 := ((s5_weakGrad_spec (hv0_ld (σ k)).1).2 _ (isCompact_closedBall _ _) hB_dom).1
          have hint_va : IntegrableOn (fun z => ‖v_seq k z - a_inf.eval z‖ ^ 2) (Metric.closedBall ((-(1 / 2 : ℝ)) • e_last) (1 / 4)) volume :=
            ((hv2.const_mul 2).add (((s5_affine_eval_cont a_inf).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.const_mul 2)).mono'
              ((((s5_weakGrad_spec (hv0_ld (σ k)).1).1.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB_dom le_rfl)).sub
                (s5_affine_eval_cont a_inf).aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun z => by
                change ‖‖v_seq k z - a_inf.eval z‖ ^ 2‖ ≤ 2 * ‖v_seq k z‖ ^ 2 + 2 * ‖a_inf.eval z‖ ^ 2
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have htri := norm_sub_le (v_seq k z) (a_inf.eval z)
                nlinarith [norm_nonneg (v_seq k z - a_inf.eval z), sq_nonneg (‖v_seq k z‖ - ‖a_inf.eval z‖)])
          have hint_v0 := hv0_in (σ k)
          have hint_a : IntegrableOn (fun z => ‖a_inf.eval z‖ ^ 2) (Metric.ball ((-(1 / 2 : ℝ)) • e_last) (1 / 4)) volume :=
            ((s5_affine_eval_cont a_inf).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
          have h1 := integral_mono hint_a (((hint_va.mono_set Metric.ball_subset_closedBall).const_mul 2).add
            ((hint_v0.mono_set (Metric.ball_subset_closedBall.trans hB_in_Dm1)).const_mul 2)) (fun z => by
              dsimp only [Pi.add_apply]
              have htri : ‖a_inf.eval z‖ ≤ ‖v_seq k z‖ + ‖v_seq k z - a_inf.eval z‖ := by
                simpa [sub_sub_cancel] using norm_sub_le (v_seq k z) (v_seq k z - a_inf.eval z)
              nlinarith [norm_nonneg (a_inf.eval z), sq_nonneg (‖v_seq k z - a_inf.eval z‖ - ‖v_seq k z‖)])
          have hadd := integral_add ((hint_va.mono_set Metric.ball_subset_closedBall).const_mul 2)
            ((hint_v0.mono_set (Metric.ball_subset_closedBall.trans hB_in_Dm1)).const_mul 2)
          simp only [Pi.add_apply, integral_const_mul] at h1 hadd
          have hm1 := setIntegral_mono_set hint_va (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall Metric.ball_subset_closedBall)
          have hm2 := setIntegral_mono_set hint_v0 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (Metric.ball_subset_closedBall.trans hB_in_Dm1))
          linarith [h1, hadd, hm1, hm2]
        exact le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using (hL2_B.const_mul 2).add (hL2_Dm1.const_mul 2))
          (Eventually.of_forall hle_k)
      have hae0 : ∀ᵐ z ∂(volume.restrict (Metric.ball ((-(1 / 2 : ℝ)) • e_last) (1 / 4))), ‖a_inf.eval z‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
          (((s5_affine_eval_cont a_inf).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall)).mp h0_a
      have hzero : a_inf = ⟨0, 0⟩ := s5_affine_eq_of_ae_eq_pos_vol hN (by norm_num : (0 : ℝ) < 1 / 4) measurableSet_ball subset_rfl
        (Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩)
        (by filter_upwards [hae0] with z hz
            have hnz : a_inf.eval z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (a_inf.eval z)])
            rw [hnz]; ext i; simp [AffineMapN.eval, matMulEuc_apply])
      exact ha_inf_ne0 hzero
  -- Combine AFP00 Caccioppoli partition + Besicovitch differentiation + Step 2 multiplicity-one!
  obtain ⟨Z_part, hZ_part_null, htwo⟩ :=
    ext.afp00_caccioppoli_partition_two_phase K_inf P_pos hK_inf_cl hK_inf_fin hP_open hP_sub_B1K hP_comp
  obtain ⟨Z_diff, ϑ, hZ_diff_null, hdiff⟩ :=
    ext.afp00_radon_besicovitch_diff Sigma_inf K_inf ν_inf μ_inf ext.C_Ahlf
      ((s5_measurableSet_reducedBoundary hN hP_open.measurableSet).inter measurableSet_ball) hSig_sub_K hK_inf_cl.1
      (fun U hU hUB => (hSig_lsc U hU hUB).2) hν_up hν_fin hμ_fin P_pos hP_open.measurableSet hP_per_fin rfl
  refine ⟨σ, fun k => ν0 (σ k), fun k => R0 (σ k), K_seq, v_seq, K_inf, A_inf, P_pos, Z_part ∪ Z_diff,
    v_inf, ν_inf, a_inf, hσ_mono, fun k => hν0 (σ k), fun k => hR0 (σ k),
    fun k => by dsimp only [K_seq, K0]; rw [hM0K (σ k)], fun k => hK0_cl (σ k), fun k => hv0_ld (σ k),
    hstrain, hK_inf_cl, hK_inf_slab, hHaus, hν_usc, hν_fin, hν_up, hA_meas, hA_inf, hv_conv, ha_inf_rig,
    rfl, hP_open, hP_sub, hP_per_fin, hDp_sub_P, hDm_disj_P, hSig_sub_K, hSig_fin, hSig_lsc,
    measure_union_null hZ_part_null hZ_diff_null, ?_⟩
  intro x₀ ⟨hx₀_Sig, hx₀_notZ⟩
  obtain ⟨U_m, U_l, ν_part, hUm_open, hUm_conn, hUm_sub, hUl_open, hUl_conn, hUl_sub, hν_part_in, _, _, hd_pos, hd_neg⟩ :=
    htwo x₀ ⟨hx₀_Sig, fun h => hx₀_notZ (Or.inl h)⟩
  obtain ⟨hϑ_ge, _, hSig_dens, hν_dens, hν_slab, hμ_van⟩ := hdiff x₀ ⟨hx₀_Sig, fun h => hx₀_notZ (Or.inr h)⟩
  have hν_eq : innerUnitNormal P_pos x₀ = ν_part := by
    have hex : ∃ ν, HasInnerUnitNormal P_pos x₀ ν := ⟨ν_part, hν_part_in⟩
    have hch : HasInnerUnitNormal P_pos x₀ (innerUnitNormal P_pos x₀) := by
      unfold innerUnitNormal; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
    exact s5_innerUnitNormal_unique hN hch hν_part_in
  rw [hν_eq] at hν_slab
  have hstep2 := s5_step2_flatness_and_mult_one hN ext (fun k => M0 (σ k)) (fun k => hB0 (σ k)) (fun _ => rfl)
    (fun r hr0 hr1 => (hh0_zero r hr0 hr1).comp hσ_mono.tendsto_atTop) hK_inf_cl hν_fin hμ_fin
    hHaus hν_lsc hμ_usc hc_low hν_low (hSig_sub_K hx₀_Sig) hν_part_in.1 hϑ_ge hν_dens hν_slab hμ_van
  rw [hstep2.2] at hν_dens
  -- Upgrade U_m, U_l to full ambient connected components C_m, C_l of B_1 \ K_inf!
  obtain ⟨ym, hym⟩ := hUm_conn.nonempty
  obtain ⟨yl, hyl⟩ := hUl_conn.nonempty
  let C_m := connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) ym
  let C_l := connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) yl
  have hUm_in_Cm : U_m ⊆ C_m := hUm_conn.2.subset_connectedComponentIn hym (hUm_sub.trans hP_sub_B1K)
  have hUl_in_Cl : U_l ⊆ C_l := hUl_conn.2.subset_connectedComponentIn hyl (fun z hz => ⟨(hUl_sub hz).1, fun hK => (hUl_sub hz).2 (Or.inl hK)⟩)
  have hCm_sub_P : C_m ⊆ P_pos := hP_comp ym (hUm_sub hym)
  have hCl_sub_out : C_l ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) := fun z hz => by
    have hz_B1K : z ∈ Metric.ball (0 : Euc N) 1 \ K_inf := connectedComponentIn_subset _ _ hz
    refine ⟨hz_B1K.1, fun hKP => hKP.elim hz_B1K.2 fun hzP => ?_⟩
    have heq_c : connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) z = C_l := (connectedComponentIn_eq hz).symm
    have hyl_P : yl ∈ P_pos := (heq_c ▸ hP_comp z hzP) (mem_connectedComponentIn (⟨(hUl_sub hyl).1, fun hK => (hUl_sub hyl).2 (Or.inl hK)⟩))
    exact (hUl_sub hyl).2 (Or.inr hyl_P)
  refine ⟨C_m, C_l, ν_part, by simpa [Metric.mem_sphere, dist_zero_right] using hν_part_in.1,
    hB1K_inf_open.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr (hP_sub_B1K (hUm_sub hym)), hCm_sub_P,
    hB1K_inf_open.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr ⟨(hUl_sub hyl).1, fun hK => (hUl_sub hyl).2 (Or.inl hK)⟩,
    hCl_sub_out,
    fun y hy => (connectedComponentIn_eq hy).symm ▸ subset_rfl,
    fun y hy => (connectedComponentIn_eq hy).symm ▸ subset_rfl,
    squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (eventually_nhdsWithin_of_forall fun r _ => div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans (fun (_ : Euc N) (h : _ ∈ polarCapPos x₀ r 0 ν_part) => Metric.ball_subset_closedBall h.1)))
          (isCompact_closedBall x₀ r).measure_lt_top).ne (measure_mono (Set.sdiff_subset_sdiff_right hUm_in_Cm))) ENNReal.toReal_nonneg) hd_pos,
    squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (eventually_nhdsWithin_of_forall fun r _ => div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans (fun (_ : Euc N) (h : _ ∈ polarCapNeg x₀ r 0 ν_part) => Metric.ball_subset_closedBall h.1)))
          (isCompact_closedBall x₀ r).measure_lt_top).ne (measure_mono (Set.sdiff_subset_sdiff_right hUl_in_Cl))) ENNReal.toReal_nonneg) hd_neg,
    hSig_dens, hν_dens, hstep2.1⟩

/-- **Step 3 Good-Ball Vitali Cover**: extracts the finite disjoint family `S` of flat,
multiplicity-one, two-phase balls covering `Sigma_inf` up to `H^{N-1}`-measure `τ`. -/
private lemma s5_step3_vitali_good_cover {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K_inf P_pos Z_bad : Set (Euc N)} {ν_inf : Measure (Euc N)}
    (hν_fin : ν_inf (Metric.ball (0 : Euc N) 1) < ⊤)
    (hν_up : ∀ x ∈ K_inf, ∀ r > 0, Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
      (ν_inf (Metric.ball x r)).toReal ≤ ext.C_Ahlf * r ^ (N - 1))
    (hSig_sub_K : reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 ⊆ K_inf)
    (hSig_fin : hausdorffEuc (N - 1) (reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) < ⊤)
    (hSig_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) ∩ U) ≤ ν_inf U)
    (hZ_null : hausdorffEuc (N - 1) Z_bad = 0)
    (hgood_pt : ∀ x₀ ∈ (reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) \ Z_bad,
      ∃ (C_m C_l : Set (Euc N)) (ν₀ : Euc N),
        ‖ν₀‖ = 1 ∧
        IsOpen C_m ∧ IsConnected C_m ∧ C_m ⊆ P_pos ∧
        IsOpen C_l ∧ IsConnected C_l ∧ C_l ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
        (∀ y ∈ C_m, connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ⊆ C_m) ∧
        (∀ y ∈ C_l, connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) y ⊆ C_l) ∧
        Tendsto (fun r => (volume (polarCapPos x₀ r 0 ν₀ \ C_m)).toReal / (volume (Metric.ball x₀ r)).toReal) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r => (volume (polarCapNeg x₀ r 0 ν₀ \ C_l)).toReal / (volume (Metric.ball x₀ r)).toReal) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r => (hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball x₀ r)).toReal /
          (unitBallVol (N - 1) * r ^ (N - 1))) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r => (ν_inf (Metric.ball x₀ r)).toReal / (unitBallVol (N - 1) * r ^ (N - 1))) (𝓝[>] 0) (𝓝 1) ∧
        (∀ ε > 0, ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ K_inf ∩ Metric.ball x₀ r, |inner ℝ (y - x₀) ν₀| ≤ ε * r))
    {η_flat ε_flat τ : ℝ} (hη_pos : 0 < η_flat) (hη_le : η_flat ≤ 1 / 4)
    (hε0 : 0 < ε_flat) (hε_40 : ε_flat < 1 / 40) (hτ_pos : 0 < τ) :
    let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    let Sigma_inf := reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1
    ∃ (S : Finset (Euc N)) (rad : Euc N → ℝ) (Cm_b Cl_b : Euc N → Set (Euc N))
      (ν_b : Euc N → Euc N) (R_b : Euc N → (Euc N ≃ₗᵢ[ℝ] Euc N)),
      (∀ x ∈ S, x ∈ Sigma_inf \ Z_bad ∧
        0 < rad x ∧ ‖ν_b x‖ = 1 ∧ R_b x (ν_b x) = e_last ∧
        Metric.closedBall x (2 * rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧ rad x < 1 / 16 ∧
        IsOpen (Cm_b x) ∧ IsConnected (Cm_b x) ∧ Cm_b x ⊆ P_pos ∧
        IsOpen (Cl_b x) ∧ IsConnected (Cl_b x) ∧ Cl_b x ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
        (∀ y ∈ K_inf ∩ Metric.closedBall x (2 * rad x), |inner ℝ (y - x) (ν_b x)| ≤ (ε_flat / 2) * rad x) ∧
        (∀ y ∈ Metric.ball x (rad x), (3 / 2 : ℝ) * ε_flat * rad x ≤ inner ℝ (y - x) (ν_b x) → y ∈ Cm_b x) ∧
        (∀ y ∈ Metric.ball x (rad x), inner ℝ (y - x) (ν_b x) ≤ -((3 / 2 : ℝ) * ε_flat * rad x) → y ∈ Cl_b x) ∧
        ν_inf (Metric.closedBall x (rad x)) ≤ ENNReal.ofReal ((1 + η_flat / 2) * unitBallVol (N - 1) * (rad x) ^ (N - 1))) ∧
      (S : Set (Euc N)).PairwiseDisjoint (fun x => Metric.closedBall x ((7 / 16 : ℝ) * rad x)) ∧
      hausdorffEuc (N - 1) (Sigma_inf \ ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)) ≤ ENNReal.ofReal τ ∧
      (∑ x ∈ S, (rad x) ^ (N - 1)) ≤
        (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) * (hausdorffEuc (N - 1) Sigma_inf).toReal := by
  classical
  intro e_last Sigma_inf
  have hω_pos : 0 < unitBallVol (N - 1) := s5_unitBallVol_pos (N - 1)
  let Good : Euc N → ℝ → Prop := fun x r =>
    ∃ (C_m C_l : Set (Euc N)) (ν₀ : Euc N) (R : Euc N ≃ₗᵢ[ℝ] Euc N),
      ‖ν₀‖ = 1 ∧ R ν₀ = e_last ∧ Metric.closedBall x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 ∧ r < 1 / 16 ∧
      IsOpen C_m ∧ IsConnected C_m ∧ C_m ⊆ P_pos ∧
      IsOpen C_l ∧ IsConnected C_l ∧ C_l ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
      (∀ y ∈ K_inf ∩ Metric.closedBall x (2 * r), |inner ℝ (y - x) ν₀| ≤ (ε_flat / 2) * r) ∧
      (∀ y ∈ Metric.ball x r, (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (y - x) ν₀ → y ∈ C_m) ∧
      (∀ y ∈ Metric.ball x r, inner ℝ (y - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r) → y ∈ C_l) ∧
      ν_inf (Metric.closedBall x r) ≤ ENNReal.ofReal ((1 + η_flat / 2) * unitBallVol (N - 1) * r ^ (N - 1))
  have hGood_ev : ∀ x ∈ Sigma_inf \ Z_bad, ∀ᶠ r in 𝓝[>] 0,
      Good x r ∧
      (1 / 2) * unitBallVol (N - 1) * ((7 / 16 : ℝ) * r) ^ (N - 1) ≤
        (hausdorffEuc (N - 1) (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * r))).toReal ∧
      (hausdorffEuc (N - 1) (Sigma_inf ∩ Metric.closedBall x (5 * ((7 / 16 : ℝ) * r)))).toReal ≤
        ext.C_Ahlf * (6 * ((7 / 16 : ℝ) * r)) ^ (N - 1) := by
    intro x hx
    obtain ⟨C_m, C_l, ν₀, hν₀, hCm_open, hCm_conn, hCm_sub, hCl_open, hCl_conn, hCl_sub,
      hCm_comp, hCl_comp, hd_pos, hd_neg, hSig_dens, hν_dens, hflat⟩ := hgood_pt x hx
    obtain ⟨R, hR⟩ := exists_rot_to_eN hN ν₀ hν₀
    have hx_B1 : x ∈ Metric.ball (0 : Euc N) 1 := hx.1.2
    have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx_B1
    have hcont_pow : Continuous (fun α : ℝ => (1 + η_flat / 4) * (1 + α) ^ (N - 1)) := by fun_prop
    have hα_ex : ∃ α > 0, (1 + η_flat / 4) * (1 + α) ^ (N - 1) ≤ 1 + η_flat / 2 := by
      have hlt0 : (1 + η_flat / 4) * (1 + (0 : ℝ)) ^ (N - 1) < 1 + η_flat / 2 := by simp; linarith
      obtain ⟨δa, hδa, hδa_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_pow continuous_const) 0 hlt0
      exact ⟨δa / 2, by positivity, le_of_lt (hδa_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith))⟩
    obtain ⟨α, hα0, hα_le⟩ := hα_ex
    have ht_mul : ∀ c : ℝ, 0 < c → Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := fun c hc =>
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hcm : Continuous (fun r : ℝ => c * r) := continuous_const.mul continuous_id
          simpa [mul_zero] using (hcm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hr => mul_pos hc hr)
    have hflat_3 : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ K_inf ∩ Metric.ball x (3 * r), |inner ℝ (y - x) ν₀| ≤ (ε_flat / 6) * (3 * r) :=
      (ht_mul 3 (by norm_num)).eventually (hflat (ε_flat / 6) (by positivity))
    have hdens_716 : ∀ᶠ r in 𝓝[>] 0, (1 / 2 : ℝ) <
        (hausdorffEuc (N - 1) (Sigma_inf ∩ Metric.ball x ((7 / 16 : ℝ) * r))).toReal /
          (unitBallVol (N - 1) * ((7 / 16 : ℝ) * r) ^ (N - 1)) :=
      (ht_mul (7 / 16) (by norm_num)).eventually (hSig_dens.eventually (Ioi_mem_nhds (by norm_num)))
    have hν_α : ∀ᶠ r in 𝓝[>] 0,
        (ν_inf (Metric.ball x ((1 + α) * r))).toReal / (unitBallVol (N - 1) * ((1 + α) * r) ^ (N - 1)) < 1 + η_flat / 4 :=
      (ht_mul (1 + α) (by linarith)).eventually (hν_dens.eventually (Iio_mem_nhds (by linarith)))
    have hcap_pos_ev : ∀ᶠ r in 𝓝[>] 0,
        (volume (polarCapPos x r 0 ν₀ \ C_m)).toReal / (volume (Metric.ball x r)).toReal < (1 / 4 : ℝ) ^ N :=
      hd_pos.eventually (Iio_mem_nhds (by positivity))
    have hcap_neg_ev : ∀ᶠ r in 𝓝[>] 0,
        (volume (polarCapNeg x r 0 ν₀ \ C_l)).toReal / (volume (Metric.ball x r)).toReal < (1 / 4 : ℝ) ^ N :=
      hd_neg.eventually (Iio_mem_nhds (by positivity))
    have hr_small : ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ r < min (1 / 16) ((1 - ‖x‖) / 100) :=
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds (lt_min (by norm_num) (by linarith))) fun r hr hr0 => ⟨hr0, hr⟩)
    filter_upwards [hflat_3, hdens_716, hν_α, hcap_pos_ev, hcap_neg_ev, hr_small] with r hfl h716 hνα hcp hcn ⟨hr0, hr_sm⟩
    have hr_16 : r < 1 / 16 := lt_of_lt_of_le hr_sm (min_le_left _ _)
    have hr_B : 12 * r < 1 - ‖x‖ := by have := lt_of_lt_of_le hr_sm (min_le_right _ _); linarith
    have hcb2 : Metric.closedBall x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      have htri := dist_triangle z x 0; rw [dist_zero_right, dist_zero_right] at htri
      have h1 : dist z x ≤ 2 * r := hz; linarith
    have hfl_cb2 : ∀ y ∈ K_inf ∩ Metric.closedBall x (2 * r), |inner ℝ (y - x) ν₀| ≤ (ε_flat / 2) * r := fun y ⟨hyK, hycb⟩ => by
      have h1 := hfl y ⟨hyK, Metric.closedBall_subset_ball (by linarith : 2 * r < 3 * r) hycb⟩
      have h2 : (ε_flat / 6) * (3 * r) = (ε_flat / 2) * r := by ring
      linarith
    have hvol_ratio : ∀ (c : Euc N), (volume (Metric.ball c (r / 4))).toReal / (volume (Metric.ball x r)).toReal = (1 / 4 : ℝ) ^ N := fun c => by
      have h1 : (volume (Metric.ball c (r / 4))).toReal = (r / 4) ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
        rw [Measure.addHaar_ball_of_pos]
        · simp (disch := positivity) [Euc, ENNReal.toReal_ofReal]
        · positivity
      have h2 : (volume (Metric.ball x r)).toReal = r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
        rw [Measure.addHaar_ball_of_pos]
        · simp (disch := positivity) [Euc, ENNReal.toReal_ofReal]
        · exact hr0
      have hVpos : 0 < (volume (Metric.ball (0 : Euc N) 1)).toReal :=
        ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
          (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall (0 : Euc N) 1).measure_lt_top).ne
      rw [h1, h2, show r / 4 = (1 / 4 : ℝ) * r by ring, mul_pow]
      field_simp [ne_of_gt hVpos, pow_ne_zero N (ne_of_gt hr0)]
    have hCm_cap : ∀ y ∈ Metric.ball x r, (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (y - x) ν₀ → y ∈ C_m := by
      let S_pos := Metric.ball x r ∩ { y | (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (y - x) ν₀ }
      have hS_sub_B1K : S_pos ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := fun z ⟨hzB, hzP⟩ =>
        ⟨hcb2 (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hzB)), fun hzK => by
          have h1 := hfl_cb2 z ⟨hzK, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hzB)⟩
          have h2 : (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (z - x) ν₀ := hzP
          linarith [(abs_le.mp h1).2, mul_pos hε0 hr0]⟩
      have hS_conv : Convex ℝ S_pos :=
        (convex_ball x r).inter (fun u hu v hv a b ha hb hab => by
          change (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ ((a • u + b • v) - x) ν₀
          have hsub : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
            rw [smul_sub, smul_sub]; calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
              _ = _ := by rw [add_smul]; abel
          rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have hu' : (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (u - x) ν₀ := hu
          have hv' : (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (v - x) ν₀ := hv
          have h1 := mul_le_mul_of_nonneg_left hu' ha
          have h2 := mul_le_mul_of_nonneg_left hv' hb
          have h3 : a * ((3 / 2 : ℝ) * ε_flat * r) + b * ((3 / 2 : ℝ) * ε_flat * r) = (3 / 2 : ℝ) * ε_flat * r := by
            rw [← add_mul, hab, one_mul]
          linarith)
      have hB_in_S : Metric.ball (x + (1 / 2 * r) • ν₀) (r / 4) ⊆ S_pos := fun z hz => by
        have h1 : dist z (x + (1 / 2 * r) • ν₀) < r / 4 := hz
        have h2 : ‖(1 / 2 * r) • ν₀‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν₀]; ring
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball]; have htri := dist_triangle z (x + (1 / 2 * r) • ν₀) x
          rw [dist_eq_norm (x + _), add_sub_cancel_left, h2] at htri; linarith
        · change (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (z - x) ν₀
          have hdiff : inner ℝ (z - x) ν₀ = r / 2 + inner ℝ (z - (x + (1 / 2 * r) • ν₀)) ν₀ := by
            have heq : z - x = (1 / 2 * r) • ν₀ + (z - (x + (1 / 2 * r) • ν₀)) := by abel
            rw [heq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀]; ring
          have hcs : |inner ℝ (z - (x + (1 / 2 * r) • ν₀)) ν₀| < r / 4 := by
            calc |inner ℝ (z - (x + (1 / 2 * r) • ν₀)) ν₀| ≤ ‖z - (x + (1 / 2 * r) • ν₀)‖ * ‖ν₀‖ := abs_real_inner_le_norm _ _
              _ < r / 4 := by rw [hν₀, mul_one]; simpa [dist_eq_norm] using h1
          nlinarith [(abs_lt.mp hcs).1, hε_40, hr0]
      have hmeet : (S_pos ∩ C_m).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub_diff : Metric.ball (x + (1 / 2 * r) • ν₀) (r / 4) ⊆ polarCapPos x r 0 ν₀ \ C_m := fun z hz => by
          have hzS := hB_in_S hz
          exact ⟨⟨hzS.1, lt_of_lt_of_le (by positivity) hzS.2⟩, fun hzC => by
            have : z ∈ S_pos ∩ C_m := ⟨hzS, hzC⟩; rw [hemp] at this; exact this⟩
        have hB_fin : volume (Metric.ball x r) < ⊤ :=
          lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x r).measure_lt_top
        have hcap_sub : polarCapPos x r 0 ν₀ \ C_m ⊆ Metric.ball x r := fun _ h => h.1.1
        have hle := div_le_div_of_nonneg_right (ENNReal.toReal_mono
          (lt_of_le_of_lt (measure_mono hcap_sub) hB_fin).ne (measure_mono hsub_diff))
          (ENNReal.toReal_nonneg (a := volume (Metric.ball x r)))
        rw [hvol_ratio] at hle; linarith
      obtain ⟨z₀, hz₀_S, hz₀_Cm⟩ := hmeet
      intro y hyB hyP
      exact hCm_comp z₀ hz₀_Cm (hS_conv.isPreconnected.subset_connectedComponentIn hz₀_S hS_sub_B1K ⟨hyB, hyP⟩)
    have hCl_cap : ∀ y ∈ Metric.ball x r, inner ℝ (y - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r) → y ∈ C_l := by
      let S_neg := Metric.ball x r ∩ { y | inner ℝ (y - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r) }
      have hS_sub_B1K : S_neg ⊆ Metric.ball (0 : Euc N) 1 \ K_inf := fun z ⟨hzB, hzN⟩ =>
        ⟨hcb2 (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hzB)), fun hzK => by
          have h1 := hfl_cb2 z ⟨hzK, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hzB)⟩
          have h2 : inner ℝ (z - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r) := hzN
          linarith [(abs_le.mp h1).1, mul_pos hε0 hr0]⟩
      have hS_conv : Convex ℝ S_neg :=
        (convex_ball x r).inter (fun u hu v hv a b ha hb hab => by
          change inner ℝ ((a • u + b • v) - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r)
          have hsub : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
            rw [smul_sub, smul_sub]; calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
              _ = _ := by rw [add_smul]; abel
          rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have hu' : inner ℝ (u - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r) := hu
          have hv' : inner ℝ (v - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r) := hv
          have h1 := mul_le_mul_of_nonneg_left hu' ha
          have h2 := mul_le_mul_of_nonneg_left hv' hb
          have h3 : a * -((3 / 2 : ℝ) * ε_flat * r) + b * -((3 / 2 : ℝ) * ε_flat * r) = -((3 / 2 : ℝ) * ε_flat * r) := by
            rw [← add_mul, hab, one_mul]
          linarith)
      have hB_in_S : Metric.ball (x - (1 / 2 * r) • ν₀) (r / 4) ⊆ S_neg := fun z hz => by
        have h1 : dist z (x - (1 / 2 * r) • ν₀) < r / 4 := hz
        have h2 : ‖(1 / 2 * r) • ν₀‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν₀]; ring
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball]; have htri := dist_triangle z (x - (1 / 2 * r) • ν₀) x
          rw [dist_eq_norm (x - _), sub_sub_cancel_left, norm_neg, h2] at htri; linarith
        · change inner ℝ (z - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r)
          have hdiff : inner ℝ (z - x) ν₀ = -(r / 2) + inner ℝ (z - (x - (1 / 2 * r) • ν₀)) ν₀ := by
            have heq : z - x = -((1 / 2 * r) • ν₀) + (z - (x - (1 / 2 * r) • ν₀)) := by abel
            rw [heq, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀]; ring
          have hcs : |inner ℝ (z - (x - (1 / 2 * r) • ν₀)) ν₀| < r / 4 := by
            calc |inner ℝ (z - (x - (1 / 2 * r) • ν₀)) ν₀| ≤ ‖z - (x - (1 / 2 * r) • ν₀)‖ * ‖ν₀‖ := abs_real_inner_le_norm _ _
              _ < r / 4 := by rw [hν₀, mul_one]; simpa [dist_eq_norm] using h1
          nlinarith [(abs_lt.mp hcs).2, hε_40, hr0]
      have hmeet : (S_neg ∩ C_l).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub_diff : Metric.ball (x - (1 / 2 * r) • ν₀) (r / 4) ⊆ polarCapNeg x r 0 ν₀ \ C_l := fun z hz => by
          have hzS := hB_in_S hz
          have hzN : inner ℝ (z - x) ν₀ ≤ -((3 / 2 : ℝ) * ε_flat * r) := hzS.2
          exact ⟨⟨hzS.1, by linarith [mul_pos hε0 hr0]⟩, fun hzC => by
            have : z ∈ S_neg ∩ C_l := ⟨hzS, hzC⟩; rw [hemp] at this; exact this⟩
        have hB_fin : volume (Metric.ball x r) < ⊤ :=
          lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall x r).measure_lt_top
        have hcap_sub : polarCapNeg x r 0 ν₀ \ C_l ⊆ Metric.ball x r := fun _ h => h.1.1
        have hle := div_le_div_of_nonneg_right (ENNReal.toReal_mono
          (lt_of_le_of_lt (measure_mono hcap_sub) hB_fin).ne (measure_mono hsub_diff))
          (ENNReal.toReal_nonneg (a := volume (Metric.ball x r)))
        rw [hvol_ratio] at hle; linarith
      obtain ⟨z₀, hz₀_S, hz₀_Cl⟩ := hmeet
      intro y hyB hyN
      exact hCl_comp z₀ hz₀_Cl (hS_conv.isPreconnected.subset_connectedComponentIn hz₀_S hS_sub_B1K ⟨hyB, hyN⟩)
    have hν_cb : ν_inf (Metric.closedBall x r) ≤ ENNReal.ofReal ((1 + η_flat / 2) * unitBallVol (N - 1) * r ^ (N - 1)) := by
      have hcb_sub_B : Metric.closedBall x r ⊆ Metric.ball x ((1 + α) * r) :=
        Metric.closedBall_subset_ball (by nlinarith)
      have hBα_sub : Metric.ball x ((1 + α) * r) ⊆ Metric.ball (0 : Euc N) 1 := by
        have hα_le1 : 1 + α ≤ 2 := by
          by_contra hgt; push Not at hgt
          have hpow : (2 : ℝ) ^ (N - 1) ≤ (1 + α) ^ (N - 1) := pow_le_pow_left₀ (by norm_num) (le_of_lt hgt) _
          have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by
            have h1' : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (N - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            simpa using h1'
          nlinarith
        exact (Metric.ball_subset_ball (by nlinarith)).trans (Metric.ball_subset_closedBall.trans hcb2)
      have hfin_α : ν_inf (Metric.ball x ((1 + α) * r)) < ⊤ := lt_of_le_of_lt (measure_mono hBα_sub) hν_fin
      refine le_trans (measure_mono hcb_sub_B) ?_
      rw [← ENNReal.ofReal_toReal hfin_α.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hden_pos : 0 < unitBallVol (N - 1) * ((1 + α) * r) ^ (N - 1) := by positivity
      have h1 := (div_lt_iff₀ hden_pos).mp hνα
      rw [mul_pow] at h1
      have h2 : (1 + η_flat / 4) * (1 + α) ^ (N - 1) * (unitBallVol (N - 1) * r ^ (N - 1)) ≤
          (1 + η_flat / 2) * (unitBallVol (N - 1) * r ^ (N - 1)) :=
        mul_le_mul_of_nonneg_right hα_le (by positivity)
      linarith
    refine ⟨⟨C_m, C_l, ν₀, R, hν₀, hR, hcb2, hr_16, hCm_open, hCm_conn, hCm_sub, hCl_open, hCl_conn, hCl_sub,
      hfl_cb2, hCm_cap, hCl_cap, hν_cb⟩, ?_, ?_⟩
    · have hden_pos : 0 < unitBallVol (N - 1) * ((7 / 16 : ℝ) * r) ^ (N - 1) := by positivity
      linarith [(lt_div_iff₀ hden_pos).mp h716]
    · have hB6_sub : Metric.ball x (2 * (6 * ((7 / 16 : ℝ) * r))) ⊆ Metric.ball (0 : Euc N) 1 := fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]
        have htri := dist_triangle z x 0; rw [dist_zero_right, dist_zero_right] at htri
        have h1 : dist z x < 2 * (6 * ((7 / 16 : ℝ) * r)) := hz; linarith
      have h5_sub_6 : Metric.closedBall x (5 * ((7 / 16 : ℝ) * r)) ⊆ Metric.ball x (6 * ((7 / 16 : ℝ) * r)) :=
        Metric.closedBall_subset_ball (by linarith)
      have hle_ν := le_trans (measure_mono (inter_subset_inter_right Sigma_inf h5_sub_6))
        (hSig_lsc _ Metric.isOpen_ball ((Metric.ball_subset_ball (by linarith)).trans hB6_sub))
      have hfin6 : ν_inf (Metric.ball x (6 * ((7 / 16 : ℝ) * r))) < ⊤ :=
        lt_of_le_of_lt (measure_mono ((Metric.ball_subset_ball (by linarith)).trans hB6_sub)) hν_fin
      exact le_trans (ENNReal.toReal_mono hfin6.ne hle_ν) (hν_up x (hSig_sub_K hx.1) _ (by positivity) hB6_sub)
  obtain ⟨S, rad, hS_mem, hS_disj, hS_rem, hS_sum⟩ :=
    s5_vitali_finite_disjoint_cover hN hSig_fin hZ_null (lt_of_lt_of_le zero_lt_one ext.hC_Ahlf) Good hGood_ev hτ_pos
  let Cm_b : Euc N → Set (Euc N) := fun x => if h : x ∈ S then Classical.choose (hS_mem x h).2.2 else ∅
  let Cl_b : Euc N → Set (Euc N) := fun x => if h : x ∈ S then Classical.choose (Classical.choose_spec (hS_mem x h).2.2) else ∅
  let ν_b : Euc N → Euc N := fun x => if h : x ∈ S then Classical.choose (Classical.choose_spec (Classical.choose_spec (hS_mem x h).2.2)) else e_last
  let R_b : Euc N → (Euc N ≃ₗᵢ[ℝ] Euc N) := fun x => if h : x ∈ S then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hS_mem x h).2.2))) else LinearIsometryEquiv.refl ℝ (Euc N)
  refine ⟨S, rad, Cm_b, Cl_b, ν_b, R_b, fun x hx => ?_, hS_disj, hS_rem, hS_sum⟩
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hS_mem x hx).2.2)))
  simpa only [Cm_b, Cl_b, ν_b, R_b, hx, ↓reduceDIte] using And.intro (hS_mem x hx).1 (And.intro (hS_mem x hx).2.1 hsp)

/-- Helper: intersects finitely many eventual estimates across the Vitali cover `S` and
the finite grid `GridAll` to produce a single index `k₀` for Steps 4–5. -/
private lemma s5_step45_ev_index {N : ℕ} (hN : 2 ≤ N)
    {K_seq : ℕ → Set (Euc N)} {P_pos : Set (Euc N)} {ν_inf : Measure (Euc N)}
    (hν_usc : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ C)) atTop ≤ ν_inf C)
    (hSig_fin : hausdorffEuc (N - 1) (reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) < ⊤)
    (hSig_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) ∩ U) ≤
        Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq k ∩ U)) atTop)
    {S : Finset (Euc N)} {rad : Euc N → ℝ} {R_b : Euc N → (Euc N ≃ₗᵢ[ℝ] Euc N)}
    {σ_u : ℕ → ℕ} (hσu_mono : StrictMono σ_u)
    {a_tilde : Euc N → AffineMapN N} {v_tilde : Euc N → ℕ → Euc N → Euc N}
    {ε_flat η_flat ρ₁ s δ₀ : ℝ} (hη_pos : 0 < η_flat) (hδ₀_pos : 0 < δ₀)
    (hS_ball : ∀ x ∈ S,
      0 < rad x ∧ Metric.closedBall x (2 * rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧
      ν_inf (Metric.closedBall x (rad x)) ≤
        ENNReal.ofReal ((1 + η_flat / 2) * unitBallVol (N - 1) * (rad x) ^ (N - 1)) ∧
      (∀ᶠ k in atTop, ∀ w ∈ (fun w => x + rad x • (R_b x).symm w) ⁻¹' K_seq k ∩ Metric.ball (0 : Euc N) 1,
        |lastCoord hN w| ≤ ε_flat))
    (hrenorm : ∀ x ∈ S,
      let CapP := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | 2 * ε_flat < lastCoord hN w }
      let CapN := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w < -(2 * ε_flat) }
      let K_loc := fun k => (fun w => x + rad x • (R_b x).symm w) ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1
      Tendsto (fun k => ∫ w in Metric.ball (0 : Euc N) 1 \ K_loc k,
        frobNormSq (symGrad (v_tilde x k) (Metric.ball (0 : Euc N) 1 \ K_loc k) w)) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, IntegrableOn (fun w => ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) CapP volume) ∧
      (∀ᶠ k in atTop, IntegrableOn (fun w => ‖v_tilde x k w‖ ^ 2) CapN volume) ∧
      Tendsto (fun k => ∫ w in CapP, ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ w in CapN, ‖v_tilde x k w‖ ^ 2) atTop (𝓝 0)) :
    let GridAll : Finset (Fin (N - 1) → ℤ) := Fintype.piFinset fun _ : Fin (N - 1) =>
      Finset.Icc (-((⌈(1 : ℝ) / s⌉₊ + 1 : ℕ) : ℤ)) ((⌈(1 : ℝ) / s⌉₊ + 1 : ℕ) : ℤ)
    let y_center : (Fin (N - 1) → ℤ) → Euc (N - 1) := fun z =>
      (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j => ((z j : ℝ) + 1 / 2) * s
    let CapP := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | 2 * ε_flat < lastCoord hN w }
    let CapN := Metric.ball (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w < -(2 * ε_flat) }
    ∃ k₀ : ℕ, ∀ x ∈ S,
      let T_x : Euc N → Euc N := fun w => x + rad x • (R_b x).symm w
      let K_loc := T_x ⁻¹' K_seq (σ_u k₀) ∩ Metric.ball (0 : Euc N) 1
      (∀ w ∈ K_loc, |lastCoord hN w| ≤ ε_flat) ∧
      hausdorffEuc (N - 1) (K_loc ∩ Metric.ball (0 : Euc N) 1) ≤ ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1)) ∧
      (∀ z ∈ GridAll, ‖y_center z‖ ≤ 1 / 2 →
        hausdorffEuc (N - 1) (reducedBoundary (T_x ⁻¹' P_pos) ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN (y_center z) 0) ρ₁)) ≤
          hausdorffEuc (N - 1) (K_loc ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN (y_center z) 0) ρ₁)) +
          ENNReal.ofReal (η_flat * unitBallVol (N - 1))) ∧
      IntegrableOn (fun w => ‖v_tilde x k₀ w - (a_tilde x).eval w‖ ^ 2) CapP volume ∧
      IntegrableOn (fun w => ‖v_tilde x k₀ w‖ ^ 2) CapN volume ∧
      Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) 1 \ K_loc,
        frobNormSq (symGrad (v_tilde x k₀) (Metric.ball (0 : Euc N) 1 \ K_loc) w)) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapP, ‖v_tilde x k₀ w - (a_tilde x).eval w‖ ^ 2) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapN, ‖v_tilde x k₀ w‖ ^ 2) ≤ δ₀ := by
  intro GridAll y_center CapP CapN
  let Sigma_inf := reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1
  have hω_pos : 0 < unitBallVol (N - 1) := s5_unitBallVol_pos (N - 1)
  have hliminf_comp_u : ∀ (f : ℕ → ℝ≥0∞), Filter.liminf f atTop ≤ Filter.liminf (fun k => f (σ_u k)) atTop := fun f => by
    rw [Filter.liminf_eq, Filter.liminf_eq]
    exact sSup_le_sSup fun a ha => hσu_mono.tendsto_atTop.eventually ha
  have hlimsup_comp_u : ∀ (f : ℕ → ℝ≥0∞), Filter.limsup (fun k => f (σ_u k)) atTop ≤ Filter.limsup f atTop := fun f => by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun a ha => hσu_mono.tendsto_atTop.eventually ha
  have hev_all : ∀ᶠ k in atTop, ∀ x ∈ S,
      let T_x : Euc N → Euc N := fun w => x + rad x • (R_b x).symm w
      let K_loc := T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1
      (∀ w ∈ K_loc, |lastCoord hN w| ≤ ε_flat) ∧
      hausdorffEuc (N - 1) (K_loc ∩ Metric.ball (0 : Euc N) 1) ≤ ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1)) ∧
      (∀ z ∈ GridAll, ‖y_center z‖ ≤ 1 / 2 →
        hausdorffEuc (N - 1) (reducedBoundary (T_x ⁻¹' P_pos) ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN (y_center z) 0) ρ₁)) ≤
          hausdorffEuc (N - 1) (K_loc ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN (y_center z) 0) ρ₁)) +
          ENNReal.ofReal (η_flat * unitBallVol (N - 1))) ∧
      IntegrableOn (fun w => ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) CapP volume ∧
      IntegrableOn (fun w => ‖v_tilde x k w‖ ^ 2) CapN volume ∧
      Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) 1 \ K_loc,
        frobNormSq (symGrad (v_tilde x k) (Metric.ball (0 : Euc N) 1 \ K_loc) w)) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapP, ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapN, ‖v_tilde x k w‖ ^ 2) ≤ δ₀ := by
    rw [Filter.eventually_all_finset]
    intro x hx
    obtain ⟨hrx, hcb2, hν_cb, hK_fl_ev⟩ := hS_ball x hx
    obtain ⟨hstr_x, hip_x, hin_x, htp_x, htn_x⟩ := hrenorm x hx
    let T_x : Euc N → Euc N := fun w => x + rad x • (R_b x).symm w
    have hTx_ball : T_x '' Metric.ball (0 : Euc N) 1 = Metric.ball x (rad x) := by
      ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T_x]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrx, (R_b x).symm.norm_map]
        simpa [sub_zero] using mul_lt_mul_of_pos_left hw hrx
      · intro hz; refine ⟨(rad x)⁻¹ • (R_b x) (z - x), ?_, by rw [map_smul, (R_b x).symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hrx), one_smul, add_sub_cancel]⟩
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrx), (R_b x).norm_map, inv_mul_lt_iff₀ hrx, mul_one]; exact hz
    have hTx_cont : Continuous T_x := by dsimp only [T_x]; fun_prop
    have hTx_surj : Function.Surjective T_x := fun z => ⟨(rad x)⁻¹ • (R_b x) (z - x), by
      dsimp only [T_x]; rw [map_smul, (R_b x).symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hrx), one_smul, add_sub_cancel]⟩
    have hTx_inj : Function.Injective T_x := fun w₁ w₂ heq => by
      have h1 : (rad x) • (R_b x).symm w₁ = (rad x) • (R_b x).symm w₂ := add_left_cancel heq
      exact (R_b x).symm.injective (smul_right_injective _ (ne_of_gt hrx) h1)
    have harea_ev : ∀ᶠ k in atTop,
        hausdorffEuc (N - 1) ((T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball (0 : Euc N) 1) ≤
          ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1)) := by
      have hcb1 : Metric.closedBall x (rad x) ⊆ Metric.ball (0 : Euc N) 1 :=
        (Metric.closedBall_subset_closedBall (by linarith)).trans hcb2
      have hlimsup : Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq (σ_u k) ∩ Metric.closedBall x (rad x))) atTop <
          ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1) * (rad x) ^ (N - 1)) := by
        calc Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq (σ_u k) ∩ Metric.closedBall x (rad x))) atTop
            ≤ Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq k ∩ Metric.closedBall x (rad x))) atTop :=
              hlimsup_comp_u (fun k => hausdorffEuc (N - 1) (K_seq k ∩ Metric.closedBall x (rad x)))
          _ ≤ ν_inf (Metric.closedBall x (rad x)) := hν_usc _ (isCompact_closedBall _ _) hcb1
          _ ≤ ENNReal.ofReal ((1 + η_flat / 2) * unitBallVol (N - 1) * (rad x) ^ (N - 1)) := hν_cb
          _ < ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1) * (rad x) ^ (N - 1)) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
                have hpos : 0 < unitBallVol (N - 1) * (rad x) ^ (N - 1) := by positivity
                nlinarith)
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlimsup] with k hk
      have himg : T_x '' ((T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball (0 : Euc N) 1) =
          K_seq (σ_u k) ∩ Metric.ball x (rad x) := by
        rw [inter_assoc, inter_self, Set.image_inter hTx_inj, Set.image_preimage_eq _ hTx_surj, hTx_ball]
      have hH_eq : hausdorffEuc (N - 1) (K_seq (σ_u k) ∩ Metric.ball x (rad x)) =
          ENNReal.ofReal ((rad x) ^ (N - 1)) * hausdorffEuc (N - 1) ((T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball (0 : Euc N) 1) := by
        rw [← himg, s5_hausdorffEuc_affine_sim hN (R_b x) x hrx]
      have hle := le_trans (measure_mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)) (le_of_lt hk)
      rw [hH_eq] at hle
      have hrp : 0 < (rad x) ^ (N - 1) := pow_pos hrx (N - 1)
      have hmul := mul_le_mul_of_nonneg_left hle (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((rad x) ^ (N - 1))⁻¹)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hrp)), inv_mul_cancel₀ (ne_of_gt hrp),
        ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hrp))] at hmul
      have hsimp : ((rad x) ^ (N - 1))⁻¹ * ((1 + η_flat) * unitBallVol (N - 1) * (rad x) ^ (N - 1)) = (1 + η_flat) * unitBallVol (N - 1) := by
        field_simp [ne_of_gt hrp]
      rwa [hsimp] at hmul
    have hlsc_grid_ev : ∀ᶠ k in atTop, ∀ z ∈ GridAll, ‖y_center z‖ ≤ 1 / 2 →
        hausdorffEuc (N - 1) (reducedBoundary (T_x ⁻¹' P_pos) ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN (y_center z) 0) ρ₁)) ≤
          hausdorffEuc (N - 1) ((T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1) ∩ (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN (y_center z) 0) ρ₁)) +
          ENNReal.ofReal (η_flat * unitBallVol (N - 1)) := by
      rw [Filter.eventually_all_finset]
      intro z _
      by_cases hyz : ‖y_center z‖ ≤ 1 / 2
      · let V_z := Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN (y_center z) 0) ρ₁
        let U_z := T_x '' V_z
        have hVz_open : IsOpen V_z := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
        let hTx_homeo : Euc N ≃ₜ Euc N :=
          ⟨⟨T_x, fun z => (rad x)⁻¹ • (R_b x) (z - x),
            fun w => by dsimp only [T_x]; rw [add_sub_cancel_left, map_smul, (R_b x).apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hrx), one_smul],
            fun z => by dsimp only [T_x]; rw [map_smul, (R_b x).symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hrx), one_smul, add_sub_cancel]⟩,
            hTx_cont, by fun_prop⟩
        have hUz_open : IsOpen U_z := hTx_homeo.isOpenMap V_z hVz_open
        have hUz_sub : U_z ⊆ Metric.ball (0 : Euc N) 1 := by
          calc U_z ⊆ T_x '' Metric.ball (0 : Euc N) 1 := Set.image_mono Set.sdiff_subset
            _ = Metric.ball x (rad x) := hTx_ball
            _ ⊆ Metric.ball (0 : Euc N) 1 := Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb2)
        have hlim := le_trans (hSig_lsc U_z hUz_open hUz_sub) (hliminf_comp_u _)
        have hrp : 0 < (rad x) ^ (N - 1) := pow_pos hrx (N - 1)
        have hstep_ev : ∀ᶠ k in atTop,
            hausdorffEuc (N - 1) (Sigma_inf ∩ U_z) ≤
              hausdorffEuc (N - 1) (K_seq (σ_u k) ∩ U_z) + ENNReal.ofReal (η_flat * unitBallVol (N - 1) * (rad x) ^ (N - 1)) := by
          have hfin_lhs : hausdorffEuc (N - 1) (Sigma_inf ∩ U_z) < ⊤ :=
            lt_of_le_of_lt (measure_mono inter_subset_left) hSig_fin
          by_cases h0 : hausdorffEuc (N - 1) (Sigma_inf ∩ U_z) = 0
          · exact Eventually.of_forall fun _ => by rw [h0]; exact bot_le
          · have hsub_lt : hausdorffEuc (N - 1) (Sigma_inf ∩ U_z) - ENNReal.ofReal (η_flat * unitBallVol (N - 1) * (rad x) ^ (N - 1)) <
                hausdorffEuc (N - 1) (Sigma_inf ∩ U_z) :=
              ENNReal.sub_lt_self hfin_lhs.ne h0 (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            filter_upwards [Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hsub_lt hlim)] with k hk
            exact tsub_le_iff_right.mp (le_of_lt hk)
        filter_upwards [hstep_ev] with k hk _
        have himg_P : T_x '' (reducedBoundary (T_x ⁻¹' P_pos) ∩ V_z) = Sigma_inf ∩ U_z := by
          rw [s5_reducedBoundary_preimage_affine (R_b x) x hrx P_pos, Set.image_inter hTx_inj, Set.image_preimage_eq _ hTx_surj]
          ext z; simp only [Sigma_inf, mem_inter_iff]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hUz_sub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        have himg_K : T_x '' ((T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1) ∩ V_z) = K_seq (σ_u k) ∩ U_z := by
          have heq1 : (T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1) ∩ V_z = T_x ⁻¹' K_seq (σ_u k) ∩ V_z := by
            ext w; simp only [V_z, mem_inter_iff, Set.mem_sdiff]; tauto
          rw [heq1, Set.image_inter hTx_inj, Set.image_preimage_eq _ hTx_surj]
        have hHP : hausdorffEuc (N - 1) (Sigma_inf ∩ U_z) =
            ENNReal.ofReal ((rad x) ^ (N - 1)) * hausdorffEuc (N - 1) (reducedBoundary (T_x ⁻¹' P_pos) ∩ V_z) := by
          rw [← himg_P, s5_hausdorffEuc_affine_sim hN (R_b x) x hrx]
        have hHK : hausdorffEuc (N - 1) (K_seq (σ_u k) ∩ U_z) =
            ENNReal.ofReal ((rad x) ^ (N - 1)) * hausdorffEuc (N - 1) ((T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1) ∩ V_z) := by
          rw [← himg_K, s5_hausdorffEuc_affine_sim hN (R_b x) x hrx]
        rw [hHP, hHK] at hk
        have hmul := mul_le_mul_of_nonneg_left hk (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((rad x) ^ (N - 1))⁻¹)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hrp)), inv_mul_cancel₀ (ne_of_gt hrp),
          ENNReal.ofReal_one, one_mul, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hrp)),
          inv_mul_cancel₀ (ne_of_gt hrp), ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hrp))] at hmul
        have hsimp : ((rad x) ^ (N - 1))⁻¹ * (η_flat * unitBallVol (N - 1) * (rad x) ^ (N - 1)) = η_flat * unitBallVol (N - 1) := by
          field_simp [ne_of_gt hrp]
        rwa [hsimp] at hmul
      · exact Eventually.of_forall fun _ h => absurd h hyz
    have hsmall_ev : ∀ᶠ k in atTop,
        Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) 1 \ (T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1),
          frobNormSq (symGrad (v_tilde x k) (Metric.ball (0 : Euc N) 1 \ (T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1)) w)) +
        Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapP, ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) +
        Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapN, ‖v_tilde x k w‖ ^ 2) ≤ δ₀ := by
      have ht1 : Tendsto (fun k => Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) 1 \ (T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1),
          frobNormSq (symGrad (v_tilde x k) (Metric.ball (0 : Euc N) 1 \ (T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1)) w))) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hstr_x.const_mul (ρ₁ ^ (2 - (N : ℤ))))
        rw [mul_zero, Real.sqrt_zero] at h; exact h
      have ht2 : Tendsto (fun k => Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapP, ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2)) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp (htp_x.const_mul (ρ₁ ^ (-(N : ℤ))))
        rw [mul_zero, Real.sqrt_zero] at h; exact h
      have ht3 : Tendsto (fun k => Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapN, ‖v_tilde x k w‖ ^ 2)) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp (htn_x.const_mul (ρ₁ ^ (-(N : ℤ))))
        rw [mul_zero, Real.sqrt_zero] at h; exact h
      have htsum : Tendsto (fun k =>
          Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) 1 \ (T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1),
            frobNormSq (symGrad (v_tilde x k) (Metric.ball (0 : Euc N) 1 \ (T_x ⁻¹' K_seq (σ_u k) ∩ Metric.ball (0 : Euc N) 1)) w)) +
          Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapP, ‖v_tilde x k w - (a_tilde x).eval w‖ ^ 2) +
          Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in CapN, ‖v_tilde x k w‖ ^ 2)) atTop (𝓝 0) := by
        simpa using (ht1.add ht2).add ht3
      exact (htsum.eventually (Iio_mem_nhds hδ₀_pos)).mono fun _ h => le_of_lt h
    filter_upwards [hσu_mono.tendsto_atTop.eventually hK_fl_ev, harea_ev, hlsc_grid_ev, hip_x, hin_x, hsmall_ev] with k hfl harea hlsc hip hin hsm
    exact ⟨hfl, harea, hlsc, hip, hin, hsm⟩
  exact hev_all.exists

/-- Helper: Step 4 local gluing on a single good Vitali ball `B(x, rad_x)`, pushing the local
competitor `E_loc` forward via `T_x w = x + rad_x • R_x.symm w`. -/
private lemma s5_step4_push_ball {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {δ c₁ ρ₁ L_a s θ ε₀ η₀ δ₀ ε_flat η_flat : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 32)
    (hc₁_pos : 0 < c₁) (hc₁_le1 : c₁ ≤ 1 / (2 * Real.sqrt (unitBallVol N)))
    (hc₁_le2 : c₁ ≤ δ / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * unitBallVol N)))
    (hρ0 : 0 < ρ₁) (hρ1 : ρ₁ ≤ 1 / 4)
    (hLa_pos : 0 < L_a) (hρ_La : L_a * ρ₁ ≤ c₁ / 200)
    (haff_La : ∀ (a : AffineMapN N) (x₀ : Euc N) (R : ℝ) (U : Set (Euc N)),
      0 < R → MeasurableSet U → U ⊆ Metric.ball x₀ R →
      (1 : ℝ) * (volume (Metric.ball x₀ R)).toReal ≤ (volume U).toReal →
      (∀ x ∈ Metric.ball x₀ R,
        ‖a.eval x‖ ≤ L_a * R ^ (-(N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2)) ∧
      frobNorm a.A ≤ L_a * R ^ (-1 - (N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2))
    (hs0 : 0 < s) (hs_ρ : s * Real.sqrt (N : ℝ) ≤ ρ₁ / 4) (hs_δ : s * Real.sqrt (N : ℝ) ≤ δ / 2)
    (hθ0 : 0 < θ) (hε0 : 0 < ε_flat) (hε_40 : ε_flat < 1 / 40)
    (hε_le : ε_flat / ρ₁ ≤ ε₀) (hε_ρ : ε_flat < ρ₁ / 8)
    (hη_pos : 0 < η_flat) (hη_le : (5 * ((N - 1 : ℕ) : ℝ) * ε_flat + 2 * η_flat) / ρ₁ ^ (N - 1) ≤ η₀)
    (hsep_wrap : ∀ (K' : Set (Euc N)) (v' : Euc N → Euc N) (a' : AffineMapN N) (ε₁ η₁ δ₁ : ℝ),
      0 < ε₁ → ε₁ ≤ ε₀ → 0 ≤ η₁ → η₁ ≤ η₀ → 0 ≤ δ₁ → δ₁ ≤ δ₀ →
      IsRelClosedIn K' (Metric.ball (0 : Euc N) 1) →
      (∀ x ∈ K', |lastCoord hN x| ≤ ε₁) →
      hausdorffEuc (N - 1) (K' ∩ Metric.ball (0 : Euc N) 1) ≤ ENNReal.ofReal ((1 + η₁) * unitBallVol (N - 1)) →
      InLD v' (Metric.ball (0 : Euc N) 1 \ K') →
      a'.IsRigid → c₁ ≤ ‖a'.eval 0‖ →
      (∀ x ∈ Metric.ball (0 : Euc N) 1, ‖a'.eval x - a'.eval 0‖ ≤ c₁ / 200) →
      IntegrableOn (fun x => ‖v' x - a'.eval x‖ ^ 2) (Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x }) volume →
      IntegrableOn (fun x => ‖v' x‖ ^ 2) (Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) }) volume →
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') x)) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x }, ‖v' x - a'.eval x‖ ^ 2) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) }, ‖v' x‖ ^ 2) ≤ δ₁ →
      ∃ E' : Set (Euc N),
        MeasurableSet E' ∧ perimeter E' (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε₁ < lastCoord hN x → x ∈ E') ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε₁ → x ∉ E') ∧
        perimeter E' (Metric.ball (0 : Euc N) (7 / 16) \ K') ≤ ENNReal.ofReal θ)
    {K_fin P_pos : Set (Euc N)}
    (hK_cl : IsRelClosedIn K_fin (Metric.ball (0 : Euc N) 1))
    (hP_open : IsOpen P_pos) (hP_per_fin : perimeter P_pos (Metric.ball (0 : Euc N) 1) < ⊤)
    (x : Euc N) (r : ℝ) (ν : Euc N) (R : Euc N ≃ₗᵢ[ℝ] Euc N)
    (hr : 0 < r) (hR : R ν = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))
    (hcb2 : Metric.closedBall x (2 * r) ⊆ Metric.ball (0 : Euc N) 1)
    (hP_pos_cap : ∀ y ∈ Metric.ball x r, (3 / 2 : ℝ) * ε_flat * r ≤ inner ℝ (y - x) ν → y ∈ P_pos)
    (hP_neg_cap : ∀ y ∈ Metric.ball x r, inner ℝ (y - x) ν ≤ -((3 / 2 : ℝ) * ε_flat * r) → y ∉ P_pos)
    {a_x : AffineMapN N} (ha_rig : a_x.IsRigid)
    (ha_L2 : (∫ w in Metric.ball (0 : Euc N) 1, ‖a_x.eval w‖ ^ 2) = 1)
    {v_x : Euc N → Euc N}
    (hK_flat : ∀ w ∈ (fun w => x + r • R.symm w) ⁻¹' K_fin ∩ Metric.ball (0 : Euc N) 1, |lastCoord hN w| ≤ ε_flat)
    (hK_area : hausdorffEuc (N - 1) (((fun w => x + r • R.symm w) ⁻¹' K_fin ∩ Metric.ball (0 : Euc N) 1) ∩ Metric.ball (0 : Euc N) 1) ≤
      ENNReal.ofReal ((1 + η_flat) * unitBallVol (N - 1)))
    (hP_lsc : ∀ z ∈ (Fintype.piFinset fun _ : Fin (N - 1) =>
        Finset.Icc (-((⌈(1 : ℝ) / s⌉₊ + 1 : ℕ) : ℤ)) ((⌈(1 : ℝ) / s⌉₊ + 1 : ℕ) : ℤ)),
      let y₀ : Euc (N - 1) := (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j => ((z j : ℝ) + 1 / 2) * s
      ‖y₀‖ ≤ 1 / 2 →
      hausdorffEuc (N - 1) (reducedBoundary ((fun w => x + r • R.symm w) ⁻¹' P_pos) ∩
        (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁)) ≤
        hausdorffEuc (N - 1) (((fun w => x + r • R.symm w) ⁻¹' K_fin ∩ Metric.ball (0 : Euc N) 1) ∩
          (Metric.ball (0 : Euc N) 1 \ Metric.closedBall (mkPairEuc hN y₀ 0) ρ₁)) +
          ENNReal.ofReal (η_flat * unitBallVol (N - 1)))
    (hv_ld : InLD v_x (Metric.ball (0 : Euc N) 1 \ ((fun w => x + r • R.symm w) ⁻¹' K_fin ∩ Metric.ball (0 : Euc N) 1)))
    (hv_intp : IntegrableOn (fun w => ‖v_x w - a_x.eval w‖ ^ 2)
      (Metric.ball (0 : Euc N) (7 / 8) ∩ { w | 2 * ε_flat < lastCoord hN w }) volume)
    (hv_intn : IntegrableOn (fun w => ‖v_x w‖ ^ 2)
      (Metric.ball (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w < -(2 * ε_flat) }) volume)
    (hv_small : Real.sqrt (ρ₁ ^ (2 - (N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) 1 \ ((fun w => x + r • R.symm w) ⁻¹' K_fin ∩ Metric.ball (0 : Euc N) 1),
        frobNormSq (symGrad v_x (Metric.ball (0 : Euc N) 1 \ ((fun w => x + r • R.symm w) ⁻¹' K_fin ∩ Metric.ball (0 : Euc N) 1)) w)) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) (7 / 8) ∩ { w | 2 * ε_flat < lastCoord hN w }, ‖v_x w - a_x.eval w‖ ^ 2) +
      Real.sqrt (ρ₁ ^ (-(N : ℤ)) * ∫ w in Metric.ball (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w < -(2 * ε_flat) }, ‖v_x w‖ ^ 2) ≤ δ₀) :
    let L_max : ℕ := (2 * (⌈(1 : ℝ) / s⌉₊ + 1) + 1) ^ (N - 1)
    ∃ E : Set (Euc N),
      MeasurableSet E ∧ E ⊆ Metric.ball x ((7 / 16 : ℝ) * r) ∧
      perimeter E (Metric.ball x ((7 / 16 : ℝ) * r)) < ⊤ ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * r), ε_flat * r < inner ℝ (y - x) ν → y ∈ E) ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * r), inner ℝ (y - x) ν < -(ε_flat * r) → y ∉ E) ∧
      perimeter E (Metric.ball x ((7 / 16 : ℝ) * r) \ K_fin) ≤
        ENNReal.ofReal ((s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
          (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) * r ^ (N - 1)) := by
  intro L_max
  have hωN_pos : 0 < unitBallVol N := s5_unitBallVol_pos N
  let T_x : Euc N → Euc N := fun w => x + r • R.symm w
  let K_loc := T_x ⁻¹' K_fin ∩ Metric.ball (0 : Euc N) 1
  let P_loc := T_x ⁻¹' P_pos
  have hTx_cont : Continuous T_x := by dsimp only [T_x]; fun_prop
  have hTx_ball : ∀ t : ℝ, T_x '' Metric.ball (0 : Euc N) t = Metric.ball x (r * t) := fun t => by
    ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, T_x]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]
      exact mul_lt_mul_of_pos_left (by simpa [sub_zero] using hw) hr
    · intro hz; refine ⟨r⁻¹ • R (z - x), ?_, by rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]⟩
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), R.norm_map, inv_mul_lt_iff₀ hr]; exact hz
  have hTx_ball1 : T_x '' Metric.ball (0 : Euc N) 1 = Metric.ball x r := by simpa [mul_one] using hTx_ball 1
  have hTx_dot : ∀ w, inner ℝ (T_x w - x) ν = r * lastCoord hN w := fun w => by
    dsimp only [T_x]; rw [add_sub_cancel_left, real_inner_smul_left]; congr 1
    calc inner ℝ (R.symm w) ν = inner ℝ (R (R.symm w)) (R ν) := (R.inner_map_map _ _).symm
      _ = lastCoord hN w := by rw [R.apply_symm_apply, hR, s5_inner_eN]
  have hKloc_cl : IsRelClosedIn K_loc (Metric.ball (0 : Euc N) 1) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    refine ⟨inter_subset_right, T_x ⁻¹' F, hF_cl.preimage hTx_cont, ?_⟩
    ext w; simp only [K_loc, hKF, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
      ⟨⟨h1, (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hcb2))
        (by rw [← hTx_ball1]; exact ⟨w, h2, rfl⟩)⟩, h2⟩⟩
  have hPloc_per : perimeter P_loc (Metric.ball (0 : Euc N) 1) < ⊤ := by
    have hTx_surj : Function.Surjective T_x := fun z => ⟨r⁻¹ • R (z - x), by
      dsimp only [T_x]; rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]⟩
    have hsim := perimeter_image_affine_sim hN R x hr (hP_open.preimage hTx_cont).measurableSet (U := Metric.ball (0 : Euc N) 1) measurableSet_ball
    dsimp only at hsim
    rw [show (fun y => x + r • R.symm y) = T_x from rfl, Set.image_preimage_eq P_pos hTx_surj, hTx_ball1] at hsim
    have hBx_sub : Metric.ball x r ⊆ Metric.ball (0 : Euc N) 1 :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hcb2)
    have hper_Bx : perimeter P_pos (Metric.ball x r) < ⊤ :=
      lt_of_le_of_lt (perimeter_mono_open hP_open.measurableSet Metric.isOpen_ball hBx_sub) hP_per_fin
    rw [hsim] at hper_Bx
    rcases ENNReal.mul_lt_top_iff.mp hper_Bx with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exfalso; exact (ENNReal.ofReal_pos.mpr (pow_pos hr (N - 1))).ne' h0
    · rw [h0]; exact ENNReal.zero_lt_top
  have ha_A_le : frobNorm a_x.A ≤ L_a := by
    have hbn := (haff_La a_x 0 1 (Metric.ball (0 : Euc N) 1) zero_lt_one measurableSet_ball subset_rfl (by simp)).2
    simpa [ha_L2] using hbn
  have ha_norm : 1 ≤ Real.sqrt (unitBallVol N) * (frobNorm a_x.A + ‖a_x.b‖) := by
    have hpt : ∀ w ∈ Metric.ball (0 : Euc N) 1, ‖a_x.eval w‖ ^ 2 ≤ (frobNorm a_x.A + ‖a_x.b‖) ^ 2 := fun w hw => by
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have h1 : ‖a_x.eval w‖ ≤ frobNorm a_x.A + ‖a_x.b‖ := by
        calc ‖matMulEuc a_x.A w + a_x.b‖ ≤ ‖matMulEuc a_x.A w‖ + ‖a_x.b‖ := norm_add_le _ _
          _ ≤ frobNorm a_x.A * ‖w‖ + ‖a_x.b‖ := add_le_add (s5_matMulEuc_norm_le _ _) le_rfl
          _ ≤ frobNorm a_x.A + ‖a_x.b‖ := by have : 0 ≤ frobNorm a_x.A := Real.sqrt_nonneg _; nlinarith
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hB1_fin : volume (Metric.ball (0 : Euc N) 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall 0 1).measure_lt_top
    have hint_a : IntegrableOn (fun w => ‖a_x.eval w‖ ^ 2) (Metric.ball (0 : Euc N) 1) volume :=
      ((s5_affine_eval_cont _).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
    have hle := setIntegral_mono_on hint_a (integrableOn_const (hs := hB1_fin.ne)) measurableSet_ball hpt
    rw [ha_L2, setIntegral_const, smul_eq_mul, Measure.real] at hle
    have hvol1 : (volume (Metric.ball (0 : Euc N) 1)).toReal = unitBallVol N := by
      have hne : N ≠ 0 := by omega
      simp [unitBallVol, hne]
    rw [hvol1] at hle
    have hsq := Real.sqrt_le_sqrt hle
    have hnn_ab : 0 ≤ frobNorm a_x.A + ‖a_x.b‖ := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [Real.sqrt_one, Real.sqrt_mul (le_of_lt hωN_pos), Real.sqrt_sq hnn_ab] at hsq
    exact hsq
  obtain ⟨E_loc, hEl_meas, hEl_sub, hEl_per, hEl_pos, hEl_neg, hEl_cost⟩ :=
    s5_step4_local_glued_set hN ext hδ0 hδ1 hc₁_pos hc₁_le1 hc₁_le2 hρ0 hρ1 hLa_pos hρ_La hs0 hs_ρ hs_δ
      hθ0 hε0 hε_40 hε_le hε_ρ hη_pos hη_le hsep_wrap hKloc_cl hK_flat hK_area
      (hP_open.preimage hTx_cont).measurableSet hPloc_per
      (fun w hwB hwz => hP_pos_cap (T_x w) (by rw [← hTx_ball1]; exact ⟨w, hwB, rfl⟩) (by rw [hTx_dot]; nlinarith))
      (fun w hwB hwz => hP_neg_cap (T_x w) (by rw [← hTx_ball1]; exact ⟨w, hwB, rfl⟩) (by rw [hTx_dot]; nlinarith))
      hP_lsc ha_rig ha_A_le ha_norm hv_ld hv_intp hv_intn hv_small
  let hTx_homeo : Euc N ≃ₜ Euc N :=
    ⟨⟨T_x, fun z => r⁻¹ • R (z - x),
      fun w => by dsimp only [T_x]; rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul],
      fun z => by dsimp only [T_x]; rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]⟩,
      hTx_cont, by fun_prop⟩
  have hT_716 : T_x '' Metric.ball (0 : Euc N) (7 / 16) = Metric.ball x ((7 / 16 : ℝ) * r) := by
    rw [hTx_ball, mul_comm]
  have hT_716K : T_x '' (Metric.ball (0 : Euc N) (7 / 16) \ K_loc) = Metric.ball x ((7 / 16 : ℝ) * r) \ K_fin := by
    ext z; simp only [K_loc, mem_image, Set.mem_sdiff, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨w, ⟨hwB, hwK⟩, rfl⟩; exact ⟨by rw [← hT_716]; exact ⟨w, hwB, rfl⟩, fun h => hwK ⟨h, Metric.ball_subset_ball (by norm_num) hwB⟩⟩
    · rintro ⟨hzB, hzK⟩; rw [← hT_716] at hzB; obtain ⟨w, hwB, rfl⟩ := hzB
      exact ⟨w, ⟨hwB, fun h => hzK h.1⟩, rfl⟩
  have hper_push := perimeter_image_affine_sim hN R x hr hEl_meas (U := Metric.ball (0 : Euc N) (7 / 16)) measurableSet_ball
  dsimp only at hper_push
  rw [show (fun y => x + r • R.symm y) = T_x from rfl, hT_716] at hper_push
  have hB716K_meas : MeasurableSet (Metric.ball (0 : Euc N) (7 / 16) \ K_loc) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hKloc_cl
    have heq : Metric.ball (0 : Euc N) (7 / 16) \ K_loc = Metric.ball (0 : Euc N) (7 / 16) \ F := by
      ext w; simp only [Set.mem_sdiff, hKF, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hF => h2 ⟨hF, Metric.ball_subset_ball (by norm_num) h1⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun hK => h2 hK.1⟩⟩
    rw [heq]; exact (Metric.isOpen_ball.sdiff hF_cl).measurableSet
  have hper_K := perimeter_image_affine_sim hN R x hr hEl_meas hB716K_meas
  dsimp only at hper_K
  rw [show (fun y => x + r • R.symm y) = T_x from rfl, hT_716K] at hper_K
  refine ⟨T_x '' E_loc, hTx_homeo.measurableEmbedding.measurableSet_image.mpr hEl_meas,
    by rw [← hT_716]; exact Set.image_mono hEl_sub,
    by rw [hper_push]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEl_per,
    fun y hyB hypos => ?_, fun y hyB hyneg hyE => ?_, ?_⟩
  · rw [← hT_716] at hyB; obtain ⟨w, hwB, rfl⟩ := hyB
    rw [hTx_dot] at hypos
    exact ⟨w, hEl_pos w hwB (by nlinarith), rfl⟩
  · obtain ⟨w, hwE, rfl⟩ := hyE
    rw [← hT_716] at hyB; obtain ⟨w', hw'B, hw_eq⟩ := hyB
    have hww : w' = w := hTx_homeo.injective hw_eq; subst hww
    rw [hTx_dot] at hyneg
    exact hEl_neg w' hw'B (by nlinarith) hwE
  · rw [hper_K]
    have hEl_cost' : perimeter E_loc (Metric.ball (0 : Euc N) (7 / 16) \ K_loc) ≤
        ENNReal.ofReal (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
          (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) := by
      convert hEl_cost using 2; dsimp only [L_max]; ring
    calc ENNReal.ofReal (r ^ (N - 1)) * perimeter E_loc (Metric.ball (0 : Euc N) (7 / 16) \ K_loc)
        ≤ ENNReal.ofReal (r ^ (N - 1)) * ENNReal.ofReal (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
            (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) :=
          mul_le_mul_of_nonneg_left hEl_cost' bot_le
      _ = ENNReal.ofReal ((s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
            (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) * r ^ (N - 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _), mul_comm]

/-- Helper: converts the Step 3 Vitali ball data into the flatness and two-phase cap hypotheses
needed by `s5_unified_renorm_finset`. -/
private lemma s5_step3_renorm_setup {N : ℕ} (hN : 2 ≤ N)
    {K_seq : ℕ → Set (Euc N)} {K_inf P_pos : Set (Euc N)}
    (hHaus : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ ε > 0, ∀ᶠ k in atTop,
        (∀ z ∈ K_seq k ∩ C, ∃ y ∈ K_inf, dist z y < ε) ∧
        (∀ y ∈ K_inf ∩ C, ∃ z ∈ K_seq k, dist z y < ε))
    {S : Finset (Euc N)} {rad : Euc N → ℝ} {Cm_b Cl_b : Euc N → Set (Euc N)}
    {ν_b : Euc N → Euc N} {R_b : Euc N → (Euc N ≃ₗᵢ[ℝ] Euc N)}
    {ε_flat : ℝ} (hε0 : 0 < ε_flat) (hε_40 : ε_flat < 1 / 40)
    (hS_data : ∀ x ∈ S,
      0 < rad x ∧ ‖ν_b x‖ = 1 ∧ R_b x (ν_b x) = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) ∧
      Metric.closedBall x (2 * rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧ rad x < 1 / 16 ∧
      IsOpen (Cm_b x) ∧ IsConnected (Cm_b x) ∧ Cm_b x ⊆ P_pos ∧
      IsOpen (Cl_b x) ∧ IsConnected (Cl_b x) ∧ Cl_b x ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
      (∀ y ∈ K_inf ∩ Metric.closedBall x (2 * rad x), |inner ℝ (y - x) (ν_b x)| ≤ (ε_flat / 2) * rad x) ∧
      (∀ y ∈ Metric.ball x (rad x), (3 / 2 : ℝ) * ε_flat * rad x ≤ inner ℝ (y - x) (ν_b x) → y ∈ Cm_b x) ∧
      (∀ y ∈ Metric.ball x (rad x), inner ℝ (y - x) (ν_b x) ≤ -((3 / 2 : ℝ) * ε_flat * rad x) → y ∈ Cl_b x)) :
    (∀ x ∈ S, ∀ᶠ k in atTop,
      ∀ w ∈ (fun w => x + rad x • (R_b x).symm w) ⁻¹' K_seq k ∩ Metric.ball (0 : Euc N) 1,
        |lastCoord hN w| ≤ ε_flat) ∧
    (∀ x ∈ S,
      0 < rad x ∧ ‖ν_b x‖ = 1 ∧ R_b x (ν_b x) = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) ∧
      Metric.closedBall x (rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧
      (∀ᶠ k in atTop, ∀ w ∈ (fun w => x + rad x • (R_b x).symm w) ⁻¹' K_seq k ∩ Metric.ball (0 : Euc N) 1,
        |lastCoord hN w| ≤ ε_flat) ∧
      IsOpen (Cm_b x) ∧ IsConnected (Cm_b x) ∧ Cm_b x ⊆ P_pos ∧
      IsOpen (Cl_b x) ∧ IsConnected (Cl_b x) ∧ Cl_b x ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
      (fun w => x + rad x • (R_b x).symm w) '' (Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | (3 / 2 : ℝ) * ε_flat ≤ lastCoord hN w }) ⊆ Cm_b x ∧
      (fun w => x + rad x • (R_b x).symm w) '' (Metric.closedBall (0 : Euc N) (7 / 8) ∩ { w | lastCoord hN w ≤ -((3 / 2 : ℝ) * ε_flat) }) ⊆ Cl_b x) := by
  have hK_flat_ev_S : ∀ x ∈ S, ∀ᶠ k in atTop,
      ∀ w ∈ (fun w => x + rad x • (R_b x).symm w) ⁻¹' K_seq k ∩ Metric.ball (0 : Euc N) 1, |lastCoord hN w| ≤ ε_flat := fun x hx => by
    obtain ⟨hrx, hνx, hRx, hcb2, _, _, _, _, _, _, _, hfl_cb2, _, _⟩ := hS_data x hx
    have hcb1 : Metric.closedBall x (rad x) ⊆ Metric.ball (0 : Euc N) 1 :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb2
    filter_upwards [hHaus (Metric.closedBall x (rad x)) (isCompact_closedBall _ _) hcb1 ((ε_flat / 2) * rad x) (by positivity)] with k hk
    intro w ⟨hwK, hwB⟩
    let T_x : Euc N → Euc N := fun w => x + rad x • (R_b x).symm w
    have hTx_cb : T_x w ∈ Metric.closedBall x (rad x) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [T_x]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrx, (R_b x).symm.norm_map]
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hwB
      nlinarith
    obtain ⟨y, hyK, hdist⟩ := hk.1 (T_x w) ⟨hwK, hTx_cb⟩
    have hy_cb2 : y ∈ Metric.closedBall x (2 * rad x) := by
      rw [Metric.mem_closedBall]; rw [Metric.mem_closedBall] at hTx_cb
      have htri := dist_triangle y (T_x w) x; rw [dist_comm y (T_x w)] at htri
      nlinarith [hrx, hε_40]
    have h1 := hfl_cb2 y ⟨hyK, hy_cb2⟩
    have hdot_w : inner ℝ (T_x w - x) (ν_b x) = rad x * lastCoord hN w := by
      dsimp only [T_x]; rw [add_sub_cancel_left, real_inner_smul_left]
      congr 1
      calc inner ℝ ((R_b x).symm w) (ν_b x) = inner ℝ ((R_b x) ((R_b x).symm w)) ((R_b x) (ν_b x)) := ((R_b x).inner_map_map _ _).symm
        _ = lastCoord hN w := by rw [(R_b x).apply_symm_apply, hRx, s5_inner_eN]
    have hdiff : |inner ℝ (T_x w - x) (ν_b x) - inner ℝ (y - x) (ν_b x)| ≤ dist (T_x w) y := by
      rw [← inner_sub_left, show T_x w - x - (y - x) = T_x w - y by abel, dist_eq_norm]
      calc |inner ℝ (T_x w - y) (ν_b x)| ≤ ‖T_x w - y‖ * ‖ν_b x‖ := abs_real_inner_le_norm _ _
        _ = ‖T_x w - y‖ := by rw [hνx, mul_one]
    have htri := abs_sub_abs_le_abs_sub (inner ℝ (T_x w - x) (ν_b x)) (inner ℝ (y - x) (ν_b x))
    have hle : |inner ℝ (T_x w - x) (ν_b x)| ≤ ε_flat * rad x := by linarith
    rw [hdot_w, abs_mul, abs_of_pos hrx] at hle
    nlinarith
  refine ⟨hK_flat_ev_S, fun x hx => ?_⟩
  obtain ⟨hrx, hνx, hRx, hcb2, _, hCm_op, hCm_cn, hCm_sub, hCl_op, hCl_cn, hCl_sub, _, hCm_cap, hCl_cap⟩ := hS_data x hx
  have hdot_w : ∀ w, inner ℝ ((x + rad x • (R_b x).symm w) - x) (ν_b x) = rad x * lastCoord hN w := fun w => by
    rw [add_sub_cancel_left, real_inner_smul_left]; congr 1
    calc inner ℝ ((R_b x).symm w) (ν_b x) = inner ℝ ((R_b x) ((R_b x).symm w)) ((R_b x) (ν_b x)) := ((R_b x).inner_map_map _ _).symm
      _ = lastCoord hN w := by rw [(R_b x).apply_symm_apply, hRx, s5_inner_eN]
  refine ⟨hrx, hνx, hRx, (Metric.closedBall_subset_closedBall (by linarith)).trans hcb2,
    hK_flat_ev_S x hx, hCm_op, hCm_cn, hCm_sub, hCl_op, hCl_cn, hCl_sub, ?_, ?_⟩
  · rintro _ ⟨w, ⟨hwB, hwz⟩, rfl⟩
    refine hCm_cap _ ?_ ?_
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrx, (R_b x).symm.norm_map]
      have h1 : ‖w‖ ≤ 7 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwB
      nlinarith
    · rw [hdot_w]; have hz : (3 / 2 : ℝ) * ε_flat ≤ lastCoord hN w := hwz; nlinarith
  · rintro _ ⟨w, ⟨hwB, hwz⟩, rfl⟩
    refine hCl_cap _ ?_ ?_
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrx, (R_b x).symm.norm_map]
      have h1 : ‖w‖ ≤ 7 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwB
      nlinarith
    · rw [hdot_w]; have hz : lastCoord hN w ≤ -((3 / 2 : ℝ) * ε_flat) := hwz; nlinarith

/-- Helper: Step 5 global gluing and total perimeter bound `≤ 5 * κ / (100 * C_flat)`. -/
private lemma s5_step5_glue_and_bound {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K_fin K_inf P_pos : Set (Euc N)}
    (hK_fin_cl : IsRelClosedIn K_fin (Metric.ball (0 : Euc N) 1))
    (hK_inf_slab : ∀ z ∈ K_inf, |lastCoord hN z| ≤ 1 / 100)
    (hP_open : IsOpen P_pos) (hP_sub : P_pos ⊆ Metric.ball (0 : Euc N) 1)
    (hP_per_fin : perimeter P_pos (Metric.ball (0 : Euc N) 1) < ⊤)
    (hP_dp : polarCapPos 0 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ⊆ P_pos)
    (hP_dm : Disjoint (polarCapNeg 0 1 (1 / 8) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))) P_pos)
    (hSig_sub_K : reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 ⊆ K_inf)
    {κ C_flat C_vit τ δ ρ₁ s θ ε_flat : ℝ} {L_max : ℕ}
    (hτ_eq : τ = κ / (100 * C_flat)) (hτ_pos : 0 < τ)
    (hδ0 : 0 < δ) (hρ0 : 0 < ρ₁) (hs0 : 0 < s) (hθ0 : 0 < θ)
    (hε0 : 0 < ε_flat) (hε_sm : 2 * ε_flat ≤ (7 / 16 : ℝ) / 2)
    (hδ_cost : C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) ≤ κ / (100 * C_flat))
    (hθ_cost : C_vit * ((L_max : ℝ) * (θ * ρ₁ ^ (N - 1))) = κ / (100 * C_flat))
    (hwall_cost : C_vit * ((L_max : ℝ) * (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) ≤ κ / (100 * C_flat))
    (hbelt_cost : C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2) * ε_flat) ≤ κ / (100 * C_flat))
    {S : Finset (Euc N)} {rad : Euc N → ℝ} {ν_b : Euc N → Euc N} {E_ball : Euc N → Set (Euc N)}
    (hS_disj : (S : Set (Euc N)).PairwiseDisjoint (fun x => Metric.closedBall x ((7 / 16 : ℝ) * rad x)))
    (hS_rem : hausdorffEuc (N - 1) ((reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) \
      ⋃ x ∈ S, Metric.ball x ((7 / 16 : ℝ) * rad x)) ≤ ENNReal.ofReal τ)
    (hS_sum_le : ∑ x ∈ S, (rad x) ^ (N - 1) ≤ C_vit)
    (hS_info : ∀ x ∈ S,
      x ∈ reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 ∧
      0 < rad x ∧ ‖ν_b x‖ = 1 ∧
      Metric.closedBall x (2 * rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧ rad x < 1 / 16 ∧
      (∀ y ∈ Metric.ball x (rad x), (3 / 2 : ℝ) * ε_flat * rad x ≤ inner ℝ (y - x) (ν_b x) → y ∈ P_pos) ∧
      (∀ y ∈ Metric.ball x (rad x), inner ℝ (y - x) (ν_b x) ≤ -((3 / 2 : ℝ) * ε_flat * rad x) → y ∉ P_pos) ∧
      MeasurableSet (E_ball x) ∧ E_ball x ⊆ Metric.ball x ((7 / 16 : ℝ) * rad x) ∧
      perimeter (E_ball x) (Metric.ball x ((7 / 16 : ℝ) * rad x)) < ⊤ ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), ε_flat * rad x < inner ℝ (y - x) (ν_b x) → y ∈ E_ball x) ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), inner ℝ (y - x) (ν_b x) < -(ε_flat * rad x) → y ∉ E_ball x) ∧
      perimeter (E_ball x) (Metric.ball x ((7 / 16 : ℝ) * rad x) \ K_fin) ≤
        ENNReal.ofReal ((s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
          (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) * (rad x) ^ (N - 1))) :
    let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    ∃ Q : Set (Euc N),
      MeasurableSet Q ∧ Q ⊆ Metric.ball (0 : Euc N) 1 ∧
      perimeter Q (Metric.ball (0 : Euc N) 1) < ⊤ ∧
      polarCapPos 0 1 (1 / 8) e_last ⊆ Q ∧
      Disjoint (polarCapNeg 0 1 (1 / 8) e_last) Q ∧
      perimeter Q (Metric.ball (0 : Euc N) 1 \ K_fin) ≤ ENNReal.ofReal (5 * κ / (100 * C_flat)) := by
  intro e_last
  have hcSlab_pos : 0 < s5_cSlab N := s5_cSlab_pos hN
  have hcWall_pos : 0 < s5_cCubeWall N := s5_cCubeWall_pos hN
  have hcBelt_pos : 0 < s5_cBelt N := s5_cBelt_pos hN
  have hS_glue : ∀ x ∈ S,
      0 < rad x ∧ ‖ν_b x‖ = 1 ∧
      Metric.closedBall x ((7 / 16 : ℝ) * rad x) ⊆ Metric.ball (0 : Euc N) 1 ∧
      Disjoint (Metric.closedBall x ((7 / 16 : ℝ) * rad x)) (polarCapPos 0 1 (1 / 8) e_last) ∧
      Disjoint (Metric.closedBall x ((7 / 16 : ℝ) * rad x)) (polarCapNeg 0 1 (1 / 8) e_last) ∧
      MeasurableSet (E_ball x) ∧ E_ball x ⊆ Metric.ball x ((7 / 16 : ℝ) * rad x) ∧
      perimeter (E_ball x) (Metric.ball x ((7 / 16 : ℝ) * rad x)) < ⊤ ∧
      (∀ y ∈ Metric.ball x ((7 / 8 : ℝ) * rad x), 2 * ε_flat * rad x < inner ℝ (y - x) (ν_b x) → y ∈ P_pos) ∧
      (∀ y ∈ Metric.ball x ((7 / 8 : ℝ) * rad x), inner ℝ (y - x) (ν_b x) < -(2 * ε_flat * rad x) → y ∉ P_pos) ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), ε_flat * rad x < inner ℝ (y - x) (ν_b x) → y ∈ E_ball x) ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), inner ℝ (y - x) (ν_b x) < -(ε_flat * rad x) → y ∉ E_ball x) := fun x hx => by
    obtain ⟨hx_Sig, hrx, hνx, hcb2, hrx16, hPpos, hPneg, hEm, hEs, hEp, hEpos, hEneg, _⟩ := hS_info x hx
    have hx_slab : |lastCoord hN x| ≤ 1 / 100 := hK_inf_slab x (hSig_sub_K hx_Sig)
    have hcb_slab : ∀ z ∈ Metric.closedBall x ((7 / 16 : ℝ) * rad x), |lastCoord hN z| < 1 / 8 := fun z hz => by
      have h1 : dist z x ≤ (7 / 16 : ℝ) * rad x := hz
      have h2 : |lastCoord hN z - lastCoord hN x| ≤ dist z x := by
        rw [dist_eq_norm]; simpa [lastCoord, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) ⟨N - 1, by omega⟩
      have htri := abs_sub_abs_le_abs_sub (lastCoord hN z) (lastCoord hN x)
      linarith
    refine ⟨hrx, hνx, (Metric.closedBall_subset_closedBall (by linarith)).trans hcb2,
      Set.disjoint_left.mpr fun z hz hP => by
        have h1 := hcb_slab z hz; have h2 : (1 / 8 : ℝ) < lastCoord hN z := by simpa [e_last, sub_zero, s5_inner_eN hN] using hP.2
        linarith [(abs_lt.mp h1).2],
      Set.disjoint_left.mpr fun z hz hN' => by
        have h1 := hcb_slab z hz; have h2 : (1 / 8 : ℝ) < -lastCoord hN z := by simpa [e_last, sub_zero, s5_inner_eN hN] using hN'.2
        linarith [(abs_lt.mp h1).1],
      hEm, hEs, hEp,
      fun y hyB hyP => hPpos y (Metric.ball_subset_ball (by linarith) hyB) (by nlinarith),
      fun y hyB hyN => hPneg y (Metric.ball_subset_ball (by linarith) hyB) (by nlinarith),
      hEpos, hEneg⟩
  obtain ⟨Q, hQ_meas, hQ_sub, hQ_per, hQ_dp, hQ_dm, hQ_bound⟩ :=
    s5_step5_global_glue hN ext hP_open.measurableSet hP_sub hP_per_fin hK_fin_cl hP_dp hP_dm S rad ν_b E_ball hε0 hε_sm hS_disj hS_glue
  refine ⟨Q, hQ_meas, hQ_sub, hQ_per, hQ_dp, hQ_dm, ?_⟩
  let C_per : ℝ := s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
    (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2)) +
    4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2) * ε_flat
  have hCper_nn : 0 ≤ C_per := by dsimp only [C_per]; positivity
  have hsum_le : (∑ x ∈ S, (perimeter (E_ball x) (Metric.ball x ((7 / 16 : ℝ) * rad x) \ K_fin) +
      ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)))) ≤
      ENNReal.ofReal (C_per * ∑ x ∈ S, (rad x) ^ (N - 1)) := by
    have hterm : ∀ x ∈ S,
        perimeter (E_ball x) (Metric.ball x ((7 / 16 : ℝ) * rad x) \ K_fin) +
          ENNReal.ofReal (2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2)) ≤
        ENNReal.ofReal (C_per * (rad x) ^ (N - 1)) := fun x hx => by
      have hinfo := hS_info x hx
      have hrx := hinfo.2.1
      have hEper := hinfo.2.2.2.2.2.2.2.2.2.2.2.2
      have hbelt_eq : 2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) * rad x) ^ (N - 2) =
          (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2) * ε_flat) * (rad x) ^ (N - 1) := by
        rw [mul_pow]
        have hexp : rad x * (rad x) ^ (N - 2) = (rad x) ^ (N - 1) := by
          rw [← pow_succ', show N - 2 + 1 = N - 1 by omega]
        calc 2 * s5_cBelt N * (2 * ε_flat * rad x) * ((7 / 16 : ℝ) ^ (N - 2) * (rad x) ^ (N - 2))
            = (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2) * ε_flat) * (rad x * (rad x) ^ (N - 2)) := by ring
          _ = _ := by rw [hexp]
      rw [hbelt_eq]
      refine le_trans (add_le_add hEper le_rfl) ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [C_per]; ring_nf; exact le_rfl
    calc _ ≤ ∑ x ∈ S, ENNReal.ofReal (C_per * (rad x) ^ (N - 1)) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ x ∈ S, C_per * (rad x) ^ (N - 1)) :=
          (ENNReal.ofReal_sum_of_nonneg fun x hx => mul_nonneg hCper_nn (pow_nonneg (le_of_lt (hS_info x hx).2.1) _)).symm
      _ = ENNReal.ofReal (C_per * ∑ x ∈ S, (rad x) ^ (N - 1)) := by rw [← Finset.mul_sum]
  calc perimeter Q (Metric.ball (0 : Euc N) 1 \ K_fin)
      ≤ ENNReal.ofReal τ + ENNReal.ofReal (C_per * ∑ x ∈ S, (rad x) ^ (N - 1)) :=
        le_trans hQ_bound (add_le_add hS_rem hsum_le)
    _ = ENNReal.ofReal (τ + C_per * ∑ x ∈ S, (rad x) ^ (N - 1)) :=
        (ENNReal.ofReal_add (le_of_lt hτ_pos) (mul_nonneg hCper_nn (Finset.sum_nonneg fun x hx => pow_nonneg (le_of_lt (hS_info x hx).2.1) _))).symm
    _ ≤ ENNReal.ofReal (5 * κ / (100 * C_flat)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C_per * ∑ x ∈ S, (rad x) ^ (N - 1) ≤ C_per * C_vit := mul_le_mul_of_nonneg_left hS_sum_le hCper_nn
        have h2 : C_per * C_vit = C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) +
            C_vit * ((L_max : ℝ) * (θ * ρ₁ ^ (N - 1))) +
            C_vit * ((L_max : ℝ) * (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) +
            C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2) * ε_flat) := by dsimp only [C_per]; ring
        have h5 : 5 * κ / (100 * C_flat) = 5 * (κ / (100 * C_flat)) := by ring
        linarith [h1, h2, h5, hτ_eq, hδ_cost, hθ_cost, hwall_cost, hbelt_cost]

/-!
# Section 5: Filling the Holes in All Dimensions (`prop:hole-filling`)

Proves Proposition 5.3 (`prop_5_3_hole_filling`) in arbitrary dimension `N ≥ 2` without Friedrich's
2D piecewise Korn inequality, combining:
- `lemma_5_1_nitsche_reflection_kernel` (`Lemma 5.1`),
- `lemma_5_2_affine_norm_equiv` (`Lemma 5.2`),
- `prop_5_3_svd_screw_bound` (`Prop53_SVDBound`),
- `theorem_4_1_local_sep` (`Theorem 4.1`),
- `theorem_3_1_part3_equiv` (`Theorem 3.1`),
- `lemma_6_4_eta_scale` (`Lemma 6.4`),
- `lemma_2_2_boundary_accounting` / `Sec2_ConeTrace` (`Lemma 2.2`), and
- `ext.afp00_blaschke_radon_compactness`, `ext.cc21_gsbd_zero_strain_compactness`,
  `ext.afp00_caccioppoli_partition_two_phase`, `ext.afp00_radon_besicovitch_diff`.
-/

/-- **Proposition 5.3, Part (1) (`prop:hole-filling` (1))**: Hole filling in `ℝ^N`:
for every `κ ∈ (0, 1]`, there exists `delta_hole(N, CE, κ) ∈ (0, eps_Ahlf]` such that
`β_K(x₀, r₀) ≤ 1/100` and `h(r₀) + J_u(x₀, r₀)⁻¹ ≤ delta_hole` imply `η_K(x₀, r₀) ≤ κ`. -/
theorem prop_5_3_hole_filling_part1 {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ delta_hole : ℝ, 0 < delta_hole ∧ delta_hole ≤ ext.eps_Ahlf ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        h.val r₀ ≤ ext.eps_Ahlf → betaK M.K x₀ r₀ ≤ 1 / 100 →
        0 < jumpNorm M.u M.K Ω x₀ r₀ →
        h.val r₀ + (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ ≤ delta_hole →
        etaK M.K x₀ r₀ ≤ κ := by
  classical
  let _ := hκ1
  by_contra hcontra
  have hex_bad : ∀ k : ℕ, ∃ (Ω : Set (Euc N)) (h : Gauge) (M : GriffithAlmostMinimizer Ω CE h)
      (x₀ : Euc N) (r₀ : ℝ),
      0 < r₀ ∧ x₀ ∈ M.K ∧ Metric.ball x₀ r₀ ⊆ Ω ∧
      h.val r₀ ≤ ext.eps_Ahlf ∧ betaK M.K x₀ r₀ ≤ 1 / 100 ∧
      0 < jumpNorm M.u M.K Ω x₀ r₀ ∧
      h.val r₀ + (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ ≤ 1 / ((k : ℝ) + 1) ∧
      κ < etaK M.K x₀ r₀ := fun k => by
    let δ_k : ℝ := min ext.eps_Ahlf (1 / ((k : ℝ) + 1))
    have hδ_pos : 0 < δ_k := lt_min ext.heps_Ahlf.1 (by positivity)
    have hδ_le : δ_k ≤ ext.eps_Ahlf := min_le_left _ _
    have hnot : ¬ ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        h.val r₀ ≤ ext.eps_Ahlf → betaK M.K x₀ r₀ ≤ 1 / 100 →
        0 < jumpNorm M.u M.K Ω x₀ r₀ →
        h.val r₀ + (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ ≤ δ_k →
        etaK M.K x₀ r₀ ≤ κ := fun hall => hcontra ⟨δ_k, hδ_pos, hδ_le, hall⟩
    push Not at hnot
    obtain ⟨Ω, h, M, x₀, r₀, hr₀, hx₀, hB, hh, hβ, hJ, hsm, heta⟩ := hnot
    exact ⟨Ω, h, M, x₀, r₀, hr₀, hx₀, hB, hh, hβ, hJ, le_trans hsm (min_le_right _ _), heta⟩
  choose Ω_raw h_raw M_raw x_raw r_raw hr_raw hx_raw hB_raw hh_raw hβ_raw hJ_raw hsmall_raw heta_raw using hex_bad
  let e_last : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  -- Steps 1 & 2: extract limit package
  obtain ⟨σ, ν_seq, R_seq, K_seq, v_seq, K_inf, A_inf, P_pos, Z_bad, v_inf, ν_inf, a_inf,
    hσ_mono, hν_seq, hR_seq, hK_seq_eq, hK_cl, hv_ld, hstrain, hK_inf_cl, hK_inf_slab,
    hHaus, hν_usc, hν_fin, hν_up, hA_meas, hA_inf, hv_conv, ha_inf_rig, hP_def,
    hP_open, hP_sub, hP_per_fin, hP_dp, hP_dm, hSig_sub_K, hSig_fin, hSig_lsc, hZ_null, hgood_pt⟩ :=
    s5_step1_contradiction_package hN ext Ω_raw h_raw M_raw x_raw r_raw hr_raw hx_raw hB_raw hh_raw hβ_raw hJ_raw hsmall_raw
  let Sigma_inf := reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1
  -- Step 3 parameter selection (a)–(e)
  let C_flat : ℝ := max 1 (cCone N (1 / 4) (1 / 2))
  have hC_flat_pos : 0 < C_flat := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_flat_ge : cCone N (1 / 4) (1 / 2) ≤ C_flat := le_max_right _ _
  have hω_pos : 0 < unitBallVol (N - 1) := s5_unitBallVol_pos (N - 1)
  have hωN_pos : 0 < unitBallVol N := s5_unitBallVol_pos N
  let M_sig : ℝ := (hausdorffEuc (N - 1) Sigma_inf).toReal + 1
  have hMsig_pos : 0 < M_sig := by dsimp only [M_sig]; linarith [ENNReal.toReal_nonneg (a := hausdorffEuc (N - 1) Sigma_inf)]
  let C_vit : ℝ := (2 * (16 / 7 : ℝ) ^ (N - 1) / unitBallVol (N - 1)) * M_sig
  have hCvit_pos : 0 < C_vit := by dsimp only [C_vit]; positivity
  let τ : ℝ := κ / (100 * C_flat)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hcSlab_pos : 0 < s5_cSlab N := s5_cSlab_pos hN
  have hcWall_pos : 0 < s5_cCubeWall N := s5_cCubeWall_pos hN
  have hcBelt_pos : 0 < s5_cBelt N := s5_cBelt_pos hN
  let δ : ℝ := min (1 / 64 : ℝ) (κ / (100 * C_flat * C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * 2)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 32 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_cost : C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ)) ≤ κ / (100 * C_flat) := by
    have hle : δ ≤ κ / (100 * C_flat * C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * 2)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * 2))
    have hsimp : C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * 2) *
        (κ / (100 * C_flat * C_vit * (s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * 2))) = κ / (100 * C_flat) := by
      have hd1 : C_vit ≠ 0 := ne_of_gt hCvit_pos
      have hd2 : s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * 2 ≠ 0 := by positivity
      have hd3 : C_flat ≠ 0 := ne_of_gt hC_flat_pos
      field_simp [hd1, hd2, hd3]
    linarith
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  let c₁ : ℝ := min (1 / (2 * Real.sqrt (unitBallVol N))) (δ / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * unitBallVol N)))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₁_le1 : c₁ ≤ 1 / (2 * Real.sqrt (unitBallVol N)) := min_le_left _ _
  have hc₁_le2 : c₁ ≤ δ / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * unitBallVol N)) := min_le_right _ _
  obtain ⟨L_a, hLa_pos, haff_La⟩ := lemma_5_2_affine_norm_equiv hN zero_lt_one
  let ρ₁ : ℝ := min (1 / 4 : ℝ) (c₁ / (200 * L_a))
  have hρ0 : 0 < ρ₁ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ₁ ≤ 1 / 4 := min_le_left _ _
  have hρ_La : L_a * ρ₁ ≤ c₁ / 200 := by
    have hle : ρ₁ ≤ c₁ / (200 * L_a) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hLa_pos)
    have hsimp : L_a * (c₁ / (200 * L_a)) = c₁ / 200 := by field_simp [ne_of_gt hLa_pos]
    linarith
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  let s : ℝ := min (ρ₁ / (4 * Real.sqrt (N : ℝ))) (δ / (2 * Real.sqrt (N : ℝ)))
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hs_ρ : s * Real.sqrt (N : ℝ) ≤ ρ₁ / 4 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_left _ _ : s ≤ ρ₁ / (4 * Real.sqrt (N : ℝ))) (le_of_lt hsqN_pos)
    have hsimp : ρ₁ / (4 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = ρ₁ / 4 := by field_simp [ne_of_gt hsqN_pos]
    linarith
  have hs_δ : s * Real.sqrt (N : ℝ) ≤ δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right _ _ : s ≤ δ / (2 * Real.sqrt (N : ℝ))) (le_of_lt hsqN_pos)
    have hsimp : δ / (2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = δ / 2 := by field_simp [ne_of_gt hsqN_pos]
    linarith
  let L_max : ℕ := (2 * (⌈(1 : ℝ) / s⌉₊ + 1) + 1) ^ (N - 1)
  have hLmax_pos : (0 : ℝ) < (L_max : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < 2 * (⌈(1 : ℝ) / s⌉₊ + 1) + 1) (N - 1))
  let θ : ℝ := κ / (100 * C_flat * C_vit * (L_max : ℝ) * ρ₁ ^ (N - 1))
  have hθ0 : 0 < θ := by dsimp only [θ]; positivity
  have hθ_cost : C_vit * ((L_max : ℝ) * (θ * ρ₁ ^ (N - 1))) = κ / (100 * C_flat) := by
    dsimp only [θ]
    have hd1 : C_vit ≠ 0 := ne_of_gt hCvit_pos
    have hd2 : (L_max : ℝ) ≠ 0 := ne_of_gt hLmax_pos
    have hd3 : ρ₁ ^ (N - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hρ0)
    have hd4 : C_flat ≠ 0 := ne_of_gt hC_flat_pos
    field_simp [hd1, hd2, hd3, hd4]
  obtain ⟨ε₀, η₀, δ₀, hε₀_pos, _, hη₀_pos, hδ₀_pos, hsep41⟩ := theorem_4_1_local_sep hN ext c₁ θ hc₁_pos hθ0
  let η_flat : ℝ := min (1 / 4 : ℝ) (η₀ * ρ₁ ^ (N - 1) / 4)
  have hη_pos : 0 < η_flat := lt_min (by norm_num) (by positivity)
  let ε_flat : ℝ := min (min (1 / 64 : ℝ) (ρ₁ / 16))
    (min (min (ε₀ * ρ₁) (η₀ * ρ₁ ^ (N - 1) / (10 * ((N - 1 : ℕ) : ℝ))))
      (min (κ / (100 * C_flat * C_vit * (L_max : ℝ) * (2 * s5_cCubeWall N * s ^ (N - 2))))
        (κ / (100 * C_flat * C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2))))))
  have hε0 : 0 < ε_flat := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hε_40 : ε_flat < 1 / 40 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hε_ρ : ε_flat < ρ₁ / 8 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hε_sm : 2 * ε_flat ≤ (7 / 16 : ℝ) / 2 := by linarith
  have hε_le : ε_flat / ρ₁ ≤ ε₀ := by
    rw [div_le_iff₀ hρ0]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_le : (5 * ((N - 1 : ℕ) : ℝ) * ε_flat + 2 * η_flat) / ρ₁ ^ (N - 1) ≤ η₀ := by
    rw [div_le_iff₀ (pow_pos hρ0 _)]
    have h1 : ε_flat ≤ η₀ * ρ₁ ^ (N - 1) / (10 * ((N - 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : η_flat ≤ η₀ * ρ₁ ^ (N - 1) / 4 := min_le_right _ _
    have h3 : 5 * ((N - 1 : ℕ) : ℝ) * ε_flat ≤ η₀ * ρ₁ ^ (N - 1) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 5 * ((N - 1 : ℕ) : ℝ))
      have hsimp : 5 * ((N - 1 : ℕ) : ℝ) * (η₀ * ρ₁ ^ (N - 1) / (10 * ((N - 1 : ℕ) : ℝ))) = η₀ * ρ₁ ^ (N - 1) / 2 := by
        field_simp [ne_of_gt hN1_pos]; ring
      linarith
    linarith
  have hwall_cost : C_vit * ((L_max : ℝ) * (2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) ≤ κ / (100 * C_flat) := by
    have h1 : ε_flat ≤ κ / (100 * C_flat * C_vit * (L_max : ℝ) * (2 * s5_cCubeWall N * s ^ (N - 2))) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C_vit * (L_max : ℝ) * (2 * s5_cCubeWall N * s ^ (N - 2)))
    have hsimp : C_vit * (L_max : ℝ) * (2 * s5_cCubeWall N * s ^ (N - 2)) *
        (κ / (100 * C_flat * C_vit * (L_max : ℝ) * (2 * s5_cCubeWall N * s ^ (N - 2)))) = κ / (100 * C_flat) := by
      have hd1 : C_vit ≠ 0 := ne_of_gt hCvit_pos
      have hd2 : (L_max : ℝ) ≠ 0 := ne_of_gt hLmax_pos
      have hd3 : 2 * s5_cCubeWall N * s ^ (N - 2) ≠ 0 := by positivity
      have hd4 : C_flat ≠ 0 := ne_of_gt hC_flat_pos
      field_simp [hd1, hd2, hd3, hd4]
    linarith
  have hbelt_cost : C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2) * ε_flat) ≤ κ / (100 * C_flat) := by
    have h1 : ε_flat ≤ κ / (100 * C_flat * C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2))) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2)))
    have hsimp : C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2)) *
        (κ / (100 * C_flat * C_vit * (4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2)))) = κ / (100 * C_flat) := by
      have hd1 : C_vit ≠ 0 := ne_of_gt hCvit_pos
      have hd2 : 4 * s5_cBelt N * (7 / 16 : ℝ) ^ (N - 2) ≠ 0 := by positivity
      have hd3 : C_flat ≠ 0 := ne_of_gt hC_flat_pos
      field_simp [hd1, hd2, hd3]
    linarith
  -- Step 3 Vitali finite disjoint cover of Sigma_inf!
  obtain ⟨S, rad, Cm_b, Cl_b, ν_b, R_b, hS_all, hS_disj, hS_rem, hS_sum⟩ :=
    s5_step3_vitali_good_cover hN ext hν_fin hν_up hSig_sub_K hSig_fin
      (fun U hU hUB => (hSig_lsc U hU hUB).2) hZ_null hgood_pt hη_pos (min_le_left _ _) hε0 hε_40 hτ_pos
  have hS_sum_le : ∑ x ∈ S, (rad x) ^ (N - 1) ≤ C_vit :=
    le_trans hS_sum (mul_le_mul_of_nonneg_left (by dsimp only [M_sig]; linarith) (by positivity))
  have hS_data := fun x hx => (hS_all x hx).2
  have hS_mem := fun x hx => (hS_all x hx).1
  -- Step 3 simultaneous renormalization across S!
  obtain ⟨hK_flat_ev_S, hS_renorm_hyp⟩ := s5_step3_renorm_setup hN hHaus hε0 hε_40
    (fun x hx => let hd := hS_data x hx;
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
       hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
       hd.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨σ_u, a_tilde, v_tilde, hσu_mono, hrenorm⟩ :=
    s5_unified_renorm_finset hN ext ha_inf_rig hK_cl hv_ld hstrain hK_inf_cl hHaus hA_meas hA_inf hv_conv hP_def
      S rad ν_b R_b Cm_b Cl_b ε_flat hε0 hε_40 hS_renorm_hyp
  -- Intersect finitely many eventual conditions over x ∈ S and the finite grid GridAll!
  obtain ⟨k₀, hk₀⟩ := s5_step45_ev_index hN hν_usc hSig_fin
    (fun U hU hUB => (hSig_lsc U hU hUB).1) hσu_mono hη_pos hδ₀_pos
    (fun x hx => let hd := hS_data x hx; ⟨hd.1, hd.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hK_flat_ev_S x hx⟩)
    (fun x hx => let hr := hrenorm x hx; ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩)
  let K_fin := K_seq (σ_u k₀)
  -- Step 4: on each x ∈ S, apply s5_step4_push_ball!
  have hsep_wrap : ∀ (K' : Set (Euc N)) (v' : Euc N → Euc N) (a' : AffineMapN N) (ε₁ η₁ δ₁ : ℝ),
      0 < ε₁ → ε₁ ≤ ε₀ → 0 ≤ η₁ → η₁ ≤ η₀ → 0 ≤ δ₁ → δ₁ ≤ δ₀ →
      IsRelClosedIn K' (Metric.ball (0 : Euc N) 1) →
      (∀ x ∈ K', |lastCoord hN x| ≤ ε₁) →
      hausdorffEuc (N - 1) (K' ∩ Metric.ball (0 : Euc N) 1) ≤ ENNReal.ofReal ((1 + η₁) * unitBallVol (N - 1)) →
      InLD v' (Metric.ball (0 : Euc N) 1 \ K') →
      a'.IsRigid → c₁ ≤ ‖a'.eval 0‖ →
      (∀ x ∈ Metric.ball (0 : Euc N) 1, ‖a'.eval x - a'.eval 0‖ ≤ c₁ / 200) →
      IntegrableOn (fun x => ‖v' x - a'.eval x‖ ^ 2) (Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x }) volume →
      IntegrableOn (fun x => ‖v' x‖ ^ 2) (Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) }) volume →
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 \ K', frobNormSq (symGrad v' (Metric.ball (0 : Euc N) 1 \ K') x)) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x }, ‖v' x - a'.eval x‖ ^ 2) +
      Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) }, ‖v' x‖ ^ 2) ≤ δ₁ →
      ∃ E' : Set (Euc N),
        MeasurableSet E' ∧ perimeter E' (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε₁ < lastCoord hN x → x ∈ E') ∧
        (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε₁ → x ∉ E') ∧
        perimeter E' (Metric.ball (0 : Euc N) (7 / 16) \ K') ≤ ENNReal.ofReal θ := by
    intro K' v' a' ε₁ η₁ δ₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    obtain ⟨_, _, _, _, _, _, _, _, hEm, hEp, hEpos, hEneg, hEper, hEH⟩ :=
      hsep41 K' v' a' ε₁ η₁ δ₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    exact ⟨_, hEm, hEp, hEpos, hEneg, le_trans hEper hEH⟩
  have hE_ball : ∀ x ∈ S,
      ∃ E : Set (Euc N),
        MeasurableSet E ∧ E ⊆ Metric.ball x ((7 / 16 : ℝ) * rad x) ∧
        perimeter E (Metric.ball x ((7 / 16 : ℝ) * rad x)) < ⊤ ∧
        (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), ε_flat * rad x < inner ℝ (y - x) (ν_b x) → y ∈ E) ∧
        (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), inner ℝ (y - x) (ν_b x) < -(ε_flat * rad x) → y ∉ E) ∧
        perimeter E (Metric.ball x ((7 / 16 : ℝ) * rad x) \ K_fin) ≤
          ENNReal.ofReal ((s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
            (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) * (rad x) ^ (N - 1)) := fun x hx => by
    have hd := hS_data x hx
    have hr_x := hrenorm x hx
    have hk_x := hk₀ x hx
    exact s5_step4_push_ball hN ext hδ0 hδ1 hc₁_pos hc₁_le1 hc₁_le2 hρ0 hρ1 hLa_pos hρ_La haff_La
      hs0 hs_ρ hs_δ hθ0 hε0 hε_40 hε_le hε_ρ hη_pos hη_le hsep_wrap
      (hK_cl (σ_u k₀)) hP_open hP_per_fin x (rad x) (ν_b x) (R_b x) hd.1 hd.2.2.1 hd.2.2.2.1
      (fun y hyB hyP => hd.2.2.2.2.2.2.2.1 (hd.2.2.2.2.2.2.2.2.2.2.2.2.1 y hyB hyP))
      (fun y hyB hyN hP => (hd.2.2.2.2.2.2.2.2.2.2.1 (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hyB hyN)).2 (Or.inr hP))
      hr_x.1 hr_x.2.1 hk_x.1 hk_x.2.1 hk_x.2.2.1 (hr_x.2.2.1 k₀) hk_x.2.2.2.1 hk_x.2.2.2.2.1 hk_x.2.2.2.2.2
  let E_ball : Euc N → Set (Euc N) := fun x => if h : x ∈ S then Classical.choose (hE_ball x h) else ∅
  have hE_ball_spec : ∀ x ∈ S,
      MeasurableSet (E_ball x) ∧ E_ball x ⊆ Metric.ball x ((7 / 16 : ℝ) * rad x) ∧
      perimeter (E_ball x) (Metric.ball x ((7 / 16 : ℝ) * rad x)) < ⊤ ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), ε_flat * rad x < inner ℝ (y - x) (ν_b x) → y ∈ E_ball x) ∧
      (∀ y ∈ Metric.ball x ((7 / 16 : ℝ) * rad x), inner ℝ (y - x) (ν_b x) < -(ε_flat * rad x) → y ∉ E_ball x) ∧
      perimeter (E_ball x) (Metric.ball x ((7 / 16 : ℝ) * rad x) \ K_fin) ≤
        ENNReal.ofReal ((s5_cSlab N * (7 / 16 : ℝ) ^ (N - 2) * (2 * δ) +
          (L_max : ℝ) * (θ * ρ₁ ^ (N - 1) + 2 * s5_cCubeWall N * ε_flat * s ^ (N - 2))) * (rad x) ^ (N - 1)) := fun x hx => by
    simpa only [E_ball, hx, ↓reduceDIte] using Classical.choose_spec (hE_ball x hx)
  -- Step 5: global gluing into P_pos and total perimeter bound!
  obtain ⟨Q, hQ_meas, hQ_sub, hQ_per, hQ_dp, hQ_dm, hQ_per_le⟩ :=
    s5_step5_glue_and_bound hN ext (hK_cl (σ_u k₀)) hK_inf_slab hP_open hP_sub hP_per_fin hP_dp hP_dm hSig_sub_K
      rfl hτ_pos hδ0 hρ0 hs0 hθ0 hε0 hε_sm hδ_cost hθ_cost hwall_cost hbelt_cost hS_disj hS_rem hS_sum_le
      (fun x hx => let hd := hS_data x hx; let hE := hE_ball_spec x hx;
        ⟨(hS_mem x hx).1, hd.1, hd.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
         fun y hyB hyP => hd.2.2.2.2.2.2.2.1 (hd.2.2.2.2.2.2.2.2.2.2.2.2.1 y hyB hyP),
         fun y hyB hyN hP => (hd.2.2.2.2.2.2.2.2.2.2.1 (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hyB hyN)).2 (Or.inr hP),
         hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2⟩)
  -- Final contradiction via s5_eta_le_of_rotated_obstacle!
  let k_fin := σ (σ_u k₀)
  have heta_enn := s5_eta_le_of_rotated_obstacle hN ext (M_raw k_fin) (x_raw k_fin) (hr_raw k_fin)
    (hx_raw k_fin) (hB_raw k_fin) (hh_raw k_fin) (hβ_raw k_fin) (ν_seq (σ_u k₀)) (hν_seq (σ_u k₀))
    (R_seq (σ_u k₀)) (hR_seq (σ_u k₀)) hQ_meas hQ_sub hQ_per hQ_dp hQ_dm
  dsimp only at heta_enn
  rw [← hK_seq_eq (σ_u k₀)] at heta_enn
  have heta_le_5 : ENNReal.ofReal (etaK (M_raw k_fin).K (x_raw k_fin) (r_raw k_fin)) ≤ ENNReal.ofReal (5 * κ / 100) := by
    calc ENNReal.ofReal (etaK (M_raw k_fin).K (x_raw k_fin) (r_raw k_fin))
        ≤ ENNReal.ofReal (cCone N (1 / 4) (1 / 2)) * perimeter Q (Metric.ball (0 : Euc N) 1 \ K_fin) := heta_enn
      _ ≤ ENNReal.ofReal C_flat * ENNReal.ofReal (5 * κ / (100 * C_flat)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hC_flat_ge) hQ_per_le
      _ = ENNReal.ofReal (C_flat * (5 * κ / (100 * C_flat))) := (ENNReal.ofReal_mul (le_of_lt hC_flat_pos)).symm
      _ = ENNReal.ofReal (5 * κ / 100) := by congr 1; field_simp [ne_of_gt hC_flat_pos]
  have heta_real : etaK (M_raw k_fin).K (x_raw k_fin) (r_raw k_fin) ≤ 5 * κ / 100 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp heta_le_5
  linarith [heta_raw k_fin]

/-- **Proposition 5.3, Part (2) (`prop:hole-filling` (2))**: Immediate corollary of Lemma 6.4
(`lemma_6_4_eta_scale`) with `eps_hole(γ) = min (1/100) (γ/8)`: scaling bound
`η_K(x₀, b r₀) ≤ C_flat_N * b^{1 - N} * η_K(x₀, r₀)` for all `b ∈ [γ, 1]`. -/
theorem prop_5_3_hole_filling_part2 {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ C_flat_N : ℝ, 2 ≤ C_flat_N ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ 1 →
        let eps_hole := min (1 / 100 : ℝ) (γ / 8)
        ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
          (x₀ : Euc N) (r₀ b : ℝ),
          0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
          h.val r₀ ≤ ext.eps_Ahlf → betaK M.K x₀ r₀ ≤ eps_hole →
          γ ≤ b → b ≤ 1 →
          etaK M.K x₀ (b * r₀) ≤ C_flat_N * b ^ (1 - (N : ℤ)) * etaK M.K x₀ r₀ := by
  obtain ⟨C_flat_N, hC_flat, heta_scale⟩ := lemma_6_4_eta_scale hN ext
  refine ⟨C_flat_N, hC_flat, fun γ hγ0 hγ1 => ?_⟩
  intro eps_hole Ω h M x₀ r₀ b hr₀ hx₀ hB hh hβ hb_ge hb_le
  have hβ100 : betaK M.K x₀ r₀ ≤ 1 / 100 := le_trans hβ (min_le_left _ _)
  have hβ_half : betaK M.K x₀ r₀ ≤ 1 / 2 := by linarith
  have hK_cl : IsRelClosedIn (M.K ∩ Metric.ball x₀ r₀) (Metric.ball x₀ r₀) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    refine ⟨inter_subset_right, F, hF_cl, ?_⟩
    rw [hKF, inter_assoc, inter_eq_right.mpr hB]
  have hK_fin : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₀) < ⊤ :=
    lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  have hK_coral_inter : IsCoral (M.K ∩ Metric.ball x₀ r₀) := by
    intro z ⟨hzK, hzB⟩ s hs
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
    have hsub : M.K ∩ Metric.ball z (min s δ) ⊆ (M.K ∩ Metric.ball x₀ r₀) ∩ Metric.ball z s := by
      intro w ⟨hwK, hwB⟩
      exact ⟨⟨hwK, hδ_sub (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩,
        Metric.ball_subset_ball (min_le_left _ _) hwB⟩
    exact lt_of_lt_of_le (M.hK_coral z hzK (min s δ) (lt_min hs hδ_pos)) (measure_mono hsub)
  have hβ_inter : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ ≤ 1 / 2 := by
    have hdir : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ u = betaKDir M.K x₀ r₀ u := fun u => by
      unfold betaKDir; rw [inter_assoc, inter_self]
    have hbeta : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ = betaK M.K x₀ r₀ := by
      unfold betaK; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
    rwa [hbeta]
  have hfin_inter : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x₀ r₀) ∩ Metric.ball x₀ r₀) < ⊤ := by
    rwa [inter_assoc, inter_self]
  obtain ⟨⟨νstar, Ωstar, _, _, _, _, hE_mem, _, hE_min, _⟩, _⟩ :=
    theorem_3_1_part3_equiv hN ext hr₀ hK_cl hK_coral_inter ⟨hx₀, Metric.mem_ball_self hr₀⟩ hβ_inter hfin_inter
  set E := ((M.K ∩ Metric.ball x₀ r₀) ∩ Metric.ball x₀ r₀) ∪
    (sptPerimeter Ωstar (Metric.ball x₀ r₀) \ (M.K ∩ Metric.ball x₀ r₀))
  have hbr_pos : 0 < b * r₀ := mul_pos (lt_of_lt_of_le hγ0 hb_ge) hr₀
  have hbr_le : b * r₀ ≤ r₀ := by nlinarith
  -- Apply lemma_6_4_eta_scale to K' := M.K ∩ B(x₀, r₀), E, x = x₀, r₀x = r₀, r = b * r₀
  have hβE_chain : ∀ t : ℝ, b * r₀ ≤ t → t ≤ r₀ → betaK E x₀ t ≤ 1 / 8 := by
    intro t ht_ge ht_le
    have ht_pos : 0 < t := lt_of_lt_of_le hbr_pos ht_ge
    have hβE_r₀ : betaK E x₀ r₀ ≤ betaK M.K x₀ r₀ := by
      have hle_dir : betaK E x₀ r₀ ≤ betaKDir E x₀ r₀ νstar := by
        unfold betaK
        refine csInf_le ⟨0, ?_⟩ ⟨νstar, hE_mem.2.2.2.2.1.1.1, rfl⟩
        rintro _ ⟨u, _, rfl⟩
        unfold betaKDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
          refine ⟨r₀ * ‖u‖, ?_⟩
          rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
        exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
          (le_csSup hbdd ⟨x₀, ⟨hE_mem.2.2.1 ⟨⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩)
      have hdir_le : betaKDir E x₀ r₀ νstar ≤ betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ := by
        unfold betaKDir
        rw [inv_mul_le_iff₀ hr₀]
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) νstar|, x₀,
          ⟨hE_mem.2.2.1 ⟨⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩
        linarith [hE_mem.2.2.2.1 y hyE]
      have hdir : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ u = betaKDir M.K x₀ r₀ u := fun u => by
        unfold betaKDir; rw [inter_assoc, inter_self]
      have hbeta : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ = betaK M.K x₀ r₀ := by
        unfold betaK; congr 1; ext v; simp only [mem_image]
        constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
      linarith
    have hx₀_E : x₀ ∈ E := hE_mem.2.2.1 ⟨⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩
    have hscale := betaK_scale_le hN ht_pos ht_le hx₀_E
    have hβ_γ : betaK M.K x₀ r₀ ≤ γ / 8 := le_trans hβ (min_le_right _ _)
    have hr₀t : r₀ / t ≤ γ⁻¹ := by
      rw [div_le_iff₀ ht_pos]
      have h1 : γ * r₀ ≤ t := le_trans (mul_le_mul_of_nonneg_right hb_ge (le_of_lt hr₀)) ht_ge
      calc r₀ = γ⁻¹ * (γ * r₀) := by field_simp [ne_of_gt hγ0]
        _ ≤ γ⁻¹ * t := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hγ0))
    calc betaK E x₀ t ≤ (r₀ / t) * betaK E x₀ r₀ := hscale
      _ ≤ γ⁻¹ * (γ / 8) := mul_le_mul hr₀t (le_trans hβE_r₀ hβ_γ)
          (betaK_nonneg hN hr₀ hx₀_E) (inv_nonneg.mpr (le_of_lt hγ0))
      _ = 1 / 8 := by field_simp [ne_of_gt hγ0]
  have hβ100_inter : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ ≤ 1 / 100 := by
    have hdir : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ u = betaKDir M.K x₀ r₀ u := fun u => by
      unfold betaKDir; rw [inter_assoc, inter_self]
    have hbeta : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ = betaK M.K x₀ r₀ := by
      unfold betaK; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
    rwa [hbeta]
  have hmain := heta_scale (M.K ∩ Metric.ball x₀ r₀) E x₀ x₀ r₀ r₀ (b * r₀) hr₀ hK_cl hK_coral_inter
    ⟨hx₀, Metric.mem_ball_self hr₀⟩ hβ100_inter hfin_inter hE_min
    ⟨⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self (by positivity)⟩
    (by linarith) subset_rfl hbr_pos hbr_le hβE_chain
  -- etaK (M.K ∩ B(x₀, r₀)) x₀ s = etaK M.K x₀ s for s ≤ r₀
  have heta_eq : ∀ s : ℝ, 0 < s → s ≤ r₀ → etaK (M.K ∩ Metric.ball x₀ r₀) x₀ s = etaK M.K x₀ s := by
    intro s hs hs_le
    have hsub_s : Metric.ball x₀ s ⊆ Metric.ball x₀ r₀ := Metric.ball_subset_ball hs_le
    have hdir : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ r₀) x₀ s u = betaKDir M.K x₀ s u := fun u => by
      unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hsub_s]
    have hbeta : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ s = betaK M.K x₀ s := by
      unfold betaK; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
    have hCsep : Csep (M.K ∩ Metric.ball x₀ r₀) x₀ s = Csep M.K x₀ s := by
      ext F
      simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hdir, hbeta, inter_assoc, inter_eq_right.mpr hsub_s]
      constructor <;> rintro ⟨ν, hν, h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨ν, hν, h1, h2, h3, h4, h5, ?_⟩
      · have heq : F \ M.K = F \ (M.K ∩ Metric.ball x₀ r₀) := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub_s (h1.1 hzF)⟩⟩
        rwa [heq]
      · have heq : F \ (M.K ∩ Metric.ball x₀ r₀) = F \ M.K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub_s (h1.1 hzF)⟩⟩
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
        rwa [heq]
    unfold etaK
    rw [hCsep]
    congr 1; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨F, hF, rfl⟩; refine ⟨F, hF, ?_⟩)
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ (M.K ∩ Metric.ball x₀ r₀) = F \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub_s (h1.1 hzF)⟩⟩
        · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
      rw [heq]
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ (M.K ∩ Metric.ball x₀ r₀) = F \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub_s (h1.1 hzF)⟩⟩
        · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
      rw [heq]
  rw [heta_eq (b * r₀) hbr_pos hbr_le, heta_eq r₀ hr₀ le_rfl] at hmain
  have hpow_eq : (r₀ / (b * r₀)) ^ (N - 1) = b ^ (1 - (N : ℤ)) := by
    have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
    rw [h1, zpow_neg, zpow_natCast]
    have hb_pos : 0 < b := lt_of_lt_of_le hγ0 hb_ge
    have hdiv : r₀ / (b * r₀) = b⁻¹ := by field_simp [ne_of_gt hr₀, ne_of_gt hb_pos]
    rw [hdiv, inv_pow]
  rwa [hpow_eq] at hmain

end Griffith325
end
