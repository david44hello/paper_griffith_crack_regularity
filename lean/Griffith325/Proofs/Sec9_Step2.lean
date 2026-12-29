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
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace Pointwise

noncomputable section

namespace Griffith325

/-- Coordinate evaluation of `(EuclideanSpace.equiv (Fin d) ℝ).symm`. -/
private lemma euc_equiv_symm_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    ((EuclideanSpace.equiv (Fin d) ℝ).symm f) i = f i := rfl

/-- Translation invariance of Lebesgue measure under right addition `z ↦ z + b`. -/
private lemma volume_image_add_right {N : ℕ} (b : Euc N) (S : Set (Euc N)) :
    volume ((fun z : Euc N => z + b) '' S) = volume S := by
  have hpre : (fun z : Euc N => z + b) '' S = (fun z : Euc N => z + (-b)) ⁻¹' S := by
    ext y; simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hy; exact ⟨y + (-b), hy, by abel⟩
  rw [hpre, measure_preimage_add_right]

/-- Translation invariance of Lebesgue measure under left addition `z ↦ b + z`. -/
private lemma volume_image_add_left {N : ℕ} (b : Euc N) (S : Set (Euc N)) :
    volume ((fun z : Euc N => b + z) '' S) = volume S := by
  have hpre : (fun z : Euc N => b + z) '' S = (fun z : Euc N => (-b) + z) ⁻¹' S := by
    ext y; simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hy; exact ⟨(-b) + y, hy, by abel⟩
  rw [hpre, measure_preimage_add]

/-- Scaling of Lebesgue measure under scalar multiplication `z ↦ s • z`. -/
private lemma volume_image_smul {N : ℕ} (s : ℝ) (S : Set (Euc N)) :
    volume ((fun z : Euc N => s • z) '' S) = ENNReal.ofReal (|s| ^ N) * volume S := by
  change volume (s • S) = _
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow]

/-- Finset sum of integrable real-valued functions is integrable. -/
private lemma step2_integrable_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Integral of a finite sum of integrable real-valued functions equals the sum of integrals. -/
private lemma step2_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (step2_integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-!
# Section 9 (Step 2): Blow-up Slope Bound, Tilt-Excess Decay, and `C^{1, α/2}` Graph Regularity
-/

/-- Equatorial collar area bound on `sphere 0 s ∩ {|x_N| ≤ 2 ε}` (`s ∈ [1/2, 3/4]`, `0 ≤ ε ≤ 1/16`):
covered by `2 (N - 1)` coordinate-chart Lipschitz images of `[-1, 1]^{N-2} × [-2ε, 2ε]`. -/
private lemma equatorial_collar_hausdorff_le {N : ℕ} (hN : 2 ≤ N) :
    ∃ C_col : ℝ, 1 ≤ C_col ∧
      ∀ (s ε : ℝ), 1 / 2 ≤ s → s ≤ 3 / 4 → 0 ≤ ε → ε ≤ 1 / 16 →
        hausdorffEuc (N - 1) (Metric.sphere (0 : Euc N) s ∩ { x : Euc N | |lastCoord hN x| ≤ 2 * ε }) ≤
          ENNReal.ofReal (C_col * ε) := by
  have hN1 : N - 1 ≠ 0 := by omega
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  let L_val : ℝ := 1 + 16 * (N : ℝ)
  have hL_pos : 0 < L_val := by dsimp only [L_val]; positivity
  let C_col : ℝ := max 1 (2 * ((N - 1 : ℕ) : ℝ) * (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
    ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * 4))
  refine ⟨C_col, le_max_left _ _, ?_⟩
  intro s ε hs_lo hs_hi hε_nn hε_hi
  set S_col : Set (Euc N) := Metric.sphere (0 : Euc N) s ∩ { x : Euc N | |lastCoord hN x| ≤ 2 * ε }
  let c0 : ℝ := 1 / (32 * (N : ℝ))
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  let sqrtC : ℝ → ℝ := fun t => Real.sqrt (max c0 t)
  have hsqrtC_lip : ∀ a b : ℝ, |sqrtC a - sqrtC b| ≤ (1 / (2 * Real.sqrt c0)) * |a - b| := fun a b => by
    have hma : c0 ≤ max c0 a := le_max_left _ _
    have hmb : c0 ≤ max c0 b := le_max_left _ _
    have hsa : Real.sqrt c0 ≤ sqrtC a := Real.sqrt_le_sqrt hma
    have hsb : Real.sqrt c0 ≤ sqrtC b := Real.sqrt_le_sqrt hmb
    have hsum : 2 * Real.sqrt c0 ≤ sqrtC a + sqrtC b := by linarith
    have hsum_pos : 0 < sqrtC a + sqrtC b := by positivity
    have hdiff : sqrtC a - sqrtC b = (max c0 a - max c0 b) / (sqrtC a + sqrtC b) := by
      rw [eq_div_iff (ne_of_gt hsum_pos)]
      have hsq1 : (sqrtC a) ^ 2 = max c0 a := Real.sq_sqrt (le_trans (le_of_lt hc0_pos) hma)
      have hsq2 : (sqrtC b) ^ 2 = max c0 b := Real.sq_sqrt (le_trans (le_of_lt hc0_pos) hmb)
      nlinarith
    rw [hdiff, abs_div, abs_of_pos hsum_pos]
    have hmax_lip : |max c0 a - max c0 b| ≤ |a - b| := by
      rw [max_comm c0 a, max_comm c0 b]; exact abs_max_sub_max_le_abs a b c0
    calc |max c0 a - max c0 b| / (sqrtC a + sqrtC b)
        ≤ |a - b| / (2 * Real.sqrt c0) := by
          rw [div_le_div_iff₀ hsum_pos (by positivity)]
          exact le_trans (mul_le_mul_of_nonneg_right hmax_lip (by positivity))
            (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
      _ = (1 / (2 * Real.sqrt c0)) * |a - b| := by ring
  let box : Fin (N - 1) → Set (Euc (N - 1)) := fun k =>
    { u : Euc (N - 1) | |u k| ≤ 2 * ε ∧ ∀ j : Fin (N - 1), j ≠ k → |u j| ≤ 1 }
  let chart : Fin (N - 1) → ℝ → Euc (N - 1) → Euc N := fun k sgn u =>
    (EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
      if hi : i.val < N - 1 then
        if (⟨i.val, hi⟩ : Fin (N - 1)) = k then
          sgn * sqrtC (s ^ 2 - (u k) ^ 2 - ∑ j ∈ Finset.univ.erase k, (u j) ^ 2)
        else u ⟨i.val, hi⟩
      else u k
  -- Every x ∈ S_col lies in chart k (±1) '' box k for some k : Fin (N - 1)
  have hcov : S_col ⊆ ⋃ k : Fin (N - 1), (chart k 1 '' box k) ∪ (chart k (-1) '' box k) := by
    intro x ⟨hxS, hxN⟩
    have hx_norm : ‖x‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hxS
    have hsum_all : (∑ i : Fin (N - 1), (x ⟨i.val, by omega⟩) ^ 2) + (lastCoord hN x) ^ 2 = s ^ 2 := by
      have hsq : ‖x‖ ^ 2 = s ^ 2 := by rw [hx_norm]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j : Fin N => j.val < N - 1) (fun i => ‖x i‖ ^ 2)).symm
      rw [hsp] at hsq
      have h1 : (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1), ‖x i‖ ^ 2) =
          ∑ i : Fin (N - 1), (x ⟨i.val, by omega⟩) ^ 2 := by
        refine (Finset.sum_nbij (fun i : Fin (N - 1) => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_).symm
        · intro i _; simp [i.isLt]
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro i _; simp [Real.norm_eq_abs, sq_abs]
      have h2 : Finset.univ.filter (fun j : Fin N => ¬ j.val < N - 1) = {⟨N - 1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [h1, h2, Finset.sum_singleton] at hsq
      simpa [lastCoord, Real.norm_eq_abs, sq_abs] using hsq
    have hsum_ge : (1 / 8 : ℝ) ≤ ∑ i : Fin (N - 1), (x ⟨i.val, by omega⟩) ^ 2 := by
      have hxN' : |lastCoord hN x| ≤ 2 * ε := hxN
      have h1 : (lastCoord hN x) ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith [abs_le.mp hxN']
      nlinarith
    -- Pick k maximizing (x_k)^2: at least (1 / 8) / (N - 1) ≥ c0!
    have hex_k : ∃ k : Fin (N - 1), c0 ≤ (x ⟨k.val, by omega⟩) ^ 2 := by
      by_contra hall; push Not at hall
      have hle : (∑ i : Fin (N - 1), (x ⟨i.val, by omega⟩) ^ 2) < ∑ _i : Fin (N - 1), c0 :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ => hall i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hprod : ((N - 1 : ℕ) : ℝ) * c0 ≤ 1 / 8 := by
        dsimp only [c0]
        have hlt : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    obtain ⟨k, hk_ge⟩ := hex_k
    let u : Euc (N - 1) := (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun j : Fin (N - 1) =>
      if j = k then lastCoord hN x else x ⟨j.val, by omega⟩
    have hu_box : u ∈ box k := by
      refine ⟨by simpa [u, euc_equiv_symm_apply] using hxN, fun j hjk => ?_⟩
      simp only [u, euc_equiv_symm_apply, hjk, ↓reduceIte]
      have h1 : (x ⟨j.val, by omega⟩) ^ 2 ≤ s ^ 2 := by
        have hmem : (x ⟨j.val, by omega⟩) ^ 2 ≤ ∑ i : Fin (N - 1), (x ⟨i.val, by omega⟩) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin (N - 1) => (x ⟨i.val, by omega⟩) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [sq_nonneg (lastCoord hN x)]
      have : |x ⟨j.val, by omega⟩| ≤ s := by
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith)] at h2
      linarith
    have hrem_eq : s ^ 2 - (u k) ^ 2 - ∑ j ∈ Finset.univ.erase k, (u j) ^ 2 = (x ⟨k.val, by omega⟩) ^ 2 := by
      have hsum_er : (∑ j ∈ Finset.univ.erase k, (u j) ^ 2) =
          ∑ j ∈ Finset.univ.erase k, (x ⟨j.val, by omega⟩) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by simp [u, (Finset.mem_erase.mp hj).1]
      have hsplit_k := Finset.add_sum_erase Finset.univ (fun i : Fin (N - 1) => (x ⟨i.val, by omega⟩) ^ 2) (Finset.mem_univ k)
      have huk : u k = lastCoord hN x := by simp [u]
      rw [huk, hsum_er]; linarith
    refine mem_iUnion.mpr ⟨k, ?_⟩
    by_cases hx_nn : 0 ≤ x ⟨k.val, by omega⟩
    · refine Or.inl ⟨u, hu_box, ?_⟩
      ext i; simp only [chart, euc_equiv_symm_apply]
      split_ifs with hi hki
      · rw [one_mul, hrem_eq]; dsimp only [sqrtC]; rw [max_eq_right hk_ge, Real.sqrt_sq hx_nn]
        have hi_eq : (⟨k.val, by omega⟩ : Fin N) = i := Fin.ext (congrArg Fin.val hki).symm
        rw [hi_eq]
      · simp [u, hki]
      · have hiN : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        simp [u, lastCoord, hiN]
    · refine Or.inr ⟨u, hu_box, ?_⟩
      ext i; simp only [chart, euc_equiv_symm_apply]
      split_ifs with hi hki
      · rw [hrem_eq]; dsimp only [sqrtC]; rw [max_eq_right hk_ge, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hx_nn)]
        have hi_eq : i = ⟨k.val, by omega⟩ := Fin.ext (congrArg Fin.val hki : i.val = k.val)
        rw [hi_eq]; ring
      · simp [u, hki]
      · have hiN : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        simp [u, lastCoord, hiN]
  -- Each chart k (±1) is L_val-Lipschitz on box k!
  let L_nn : ℝ≥0 := ⟨L_val, le_of_lt hL_pos⟩
  have hchart_lip : ∀ (k : Fin (N - 1)) (sgn : ℝ), |sgn| = 1 →
      LipschitzOnWith L_nn (chart k sgn) (box k) := by
    intro k sgn hsgn
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    change dist (chart k sgn u) (chart k sgn v) ≤ L_val * dist u v
    rw [dist_eq_norm, dist_eq_norm]
    set a := s ^ 2 - (u k) ^ 2 - ∑ j ∈ Finset.univ.erase k, (u j) ^ 2
    set b := s ^ 2 - (v k) ^ 2 - ∑ j ∈ Finset.univ.erase k, (v j) ^ 2
    have hdiff_ab : |a - b| ≤ 2 * Real.sqrt (N : ℝ) * ‖u - v‖ := by
      have hre : a - b = ∑ j : Fin (N - 1), ((v j) ^ 2 - (u j) ^ 2) := by
        have hu_sp := Finset.add_sum_erase Finset.univ (fun j : Fin (N - 1) => (u j) ^ 2) (Finset.mem_univ k)
        have hv_sp := Finset.add_sum_erase Finset.univ (fun j : Fin (N - 1) => (v j) ^ 2) (Finset.mem_univ k)
        dsimp only [a, b]; rw [Finset.sum_sub_distrib]; linarith
      rw [hre]
      calc |∑ j : Fin (N - 1), ((v j) ^ 2 - (u j) ^ 2)|
          ≤ ∑ j : Fin (N - 1), |(v j) ^ 2 - (u j) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (N - 1), 2 * |u j - v j| := Finset.sum_le_sum fun j _ => by
            have h1 : |u j| ≤ 1 := by by_cases hj : j = k; rw [hj]; linarith [hu.1]; exact hu.2 j hj
            have h2 : |v j| ≤ 1 := by by_cases hj : j = k; rw [hj]; linarith [hv.1]; exact hv.2 j hj
            have hfac : (v j) ^ 2 - (u j) ^ 2 = -(v j + u j) * (u j - v j) := by ring
            rw [hfac, abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_right (le_trans (abs_add_le _ _) (by linarith)) (abs_nonneg _)
        _ = 2 * ∑ j : Fin (N - 1), |u j - v j| := by rw [Finset.mul_sum]
        _ ≤ 2 * (Real.sqrt (N : ℝ) * ‖u - v‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hcs : (∑ j : Fin (N - 1), |u j - v j|) ^ 2 ≤
                ((N - 1 : ℕ) : ℝ) * ∑ j : Fin (N - 1), |u j - v j| ^ 2 := by
              have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N - 1)))
                (fun _ => (1 : ℝ)) (fun j => |u j - v j|)
              simpa using h1
            have hsq : ∑ j : Fin (N - 1), |u j - v j| ^ 2 = ‖u - v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs]
            rw [hsq] at hcs
            have hleN : ((N - 1 : ℕ) : ℝ) * ‖u - v‖ ^ 2 ≤ (N : ℝ) * ‖u - v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (sq_nonneg _)
            have hrt := Real.sqrt_le_sqrt (le_trans hcs hleN)
            rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
              Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg _)] at hrt
            exact hrt
        _ = 2 * Real.sqrt (N : ℝ) * ‖u - v‖ := by ring
    have hcoord_k : |sgn * sqrtC a - sgn * sqrtC b| ≤ 16 * (N : ℝ) * ‖u - v‖ := by
      rw [← mul_sub, abs_mul, hsgn, one_mul]
      have h1 := hsqrtC_lip a b
      have hrt_c0 : (1 / (2 * Real.sqrt c0)) * (2 * Real.sqrt (N : ℝ)) = Real.sqrt (32 : ℝ) * (N : ℝ) := by
        have hc0_eq : Real.sqrt c0 = (Real.sqrt 32 * Real.sqrt (N : ℝ))⁻¹ := by
          dsimp only [c0]; rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by norm_num)]
        rw [hc0_eq]
        have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 32)),
          ne_of_gt (Real.sqrt_pos.mpr hN_pos_r)]
        nlinarith [Real.sq_sqrt (le_of_lt hN_pos_r)]
      have hrt32 : Real.sqrt 32 ≤ 16 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc |sqrtC a - sqrtC b| ≤ (1 / (2 * Real.sqrt c0)) * |a - b| := h1
        _ ≤ (1 / (2 * Real.sqrt c0)) * (2 * Real.sqrt (N : ℝ) * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left hdiff_ab (by positivity)
        _ = (Real.sqrt 32 * (N : ℝ)) * ‖u - v‖ := by rw [← mul_assoc, hrt_c0]
        _ ≤ 16 * (N : ℝ) * ‖u - v‖ := by
            nlinarith [mul_nonneg (Nat.cast_nonneg N) (norm_nonneg (u - v))]
    have hnorm_sq : ‖chart k sgn u - chart k sgn v‖ ^ 2 ≤ (‖u - v‖ + 16 * (N : ℝ) * ‖u - v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j : Fin N => j.val < N - 1) (fun i => ‖(chart k sgn u - chart k sgn v) i‖ ^ 2)).symm
      rw [hsp]
      have h2 : Finset.univ.filter (fun j : Fin N => ¬ j.val < N - 1) = {⟨N - 1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [h2, Finset.sum_singleton]
      have hlast : ‖(chart k sgn u - chart k sgn v) ⟨N - 1, by omega⟩‖ ^ 2 = (u k - v k) ^ 2 := by
        simp [chart, Real.norm_eq_abs, sq_abs]
      have hfirst : (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1),
          ‖(chart k sgn u - chart k sgn v) i‖ ^ 2) =
          (sgn * sqrtC a - sgn * sqrtC b) ^ 2 + ∑ j ∈ Finset.univ.erase k, (u j - v j) ^ 2 := by
        have hbij : (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1),
            ‖(chart k sgn u - chart k sgn v) i‖ ^ 2) =
            ∑ j : Fin (N - 1), ‖(chart k sgn u - chart k sgn v) ⟨j.val, by omega⟩‖ ^ 2 := by
          refine (Finset.sum_nbij (fun j : Fin (N - 1) => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_).symm
          · intro j _; simp [j.isLt]
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by ext; rfl⟩
          · intro _ _; rfl
        rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        congr 1
        · simp [chart, a, b, Real.norm_eq_abs, sq_abs]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [chart, hjk, Real.norm_eq_abs, sq_abs]
      have huv_sq : (u k - v k) ^ 2 + ∑ j ∈ Finset.univ.erase k, (u j - v j) ^ 2 = ‖u - v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        congr 1 <;> simp [Real.norm_eq_abs, sq_abs]
      rw [hfirst, hlast]
      have hck_sq : (sgn * sqrtC a - sgn * sqrtC b) ^ 2 ≤ (16 * (N : ℝ) * ‖u - v‖) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hcoord_k 2; rwa [sq_abs] at this
      nlinarith [norm_nonneg (u - v), mul_nonneg (Nat.cast_nonneg N) (norm_nonneg (u - v))]
    have hL_eq : ‖u - v‖ + 16 * (N : ℝ) * ‖u - v‖ = L_val * ‖u - v‖ := by dsimp only [L_val]; ring
    rw [hL_eq] at hnorm_sq
    nlinarith [norm_nonneg (chart k sgn u - chart k sgn v), mul_nonneg (le_of_lt hL_pos) (norm_nonneg (u - v))]
  -- Measure of each box k under μH[N - 1] is ≤ (√N)^{N-1} * volume(box k) ≤ (√N)^{N-1} * 2^{N-1} * (4 ε)
  have hbox_meas : ∀ k : Fin (N - 1), μH[((N - 1 : ℕ) : ℝ)] (box k) ≤
      ENNReal.ofReal ((Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε)) := by
    intro k
    have htoLp_sub : box k ⊆ (WithLp.toLp 2) '' (Set.univ.pi fun j : Fin (N - 1) =>
        if j = k then Icc (-(2 * ε)) (2 * ε) else Icc (-1 : ℝ) 1) := by
      intro u hu
      refine ⟨WithLp.ofLp u, fun j _ => ?_, rfl⟩
      dsimp only
      split_ifs with hjk
      · rw [hjk]; exact abs_le.mp hu.1
      · exact abs_le.mp (hu.2 j hjk)
    have hvol_box : volume (box k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (N - 1) * (4 * ε)) := by
      have hmp := PiLp.volume_preserving_toLp (Fin (N - 1))
      have hvol_im : volume ((WithLp.toLp 2) '' (Set.univ.pi fun j : Fin (N - 1) =>
            if j = k then Icc (-(2 * ε)) (2 * ε) else Icc (-1 : ℝ) 1)) =
          volume (Set.univ.pi fun j : Fin (N - 1) =>
            if j = k then Icc (-(2 * ε)) (2 * ε) else Icc (-1 : ℝ) 1) := by
        have h := hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin (N - 1) → ℝ)).measurableEmbedding
          ((WithLp.toLp 2) '' (Set.univ.pi fun j : Fin (N - 1) =>
            if j = k then Icc (-(2 * ε)) (2 * ε) else Icc (-1 : ℝ) 1))
        rw [Set.preimage_image_eq _ (WithLp.toLp_injective 2)] at h
        exact h.symm
      calc volume (box k)
          ≤ volume ((WithLp.toLp 2) '' (Set.univ.pi fun j : Fin (N - 1) =>
              if j = k then Icc (-(2 * ε)) (2 * ε) else Icc (-1 : ℝ) 1)) := measure_mono htoLp_sub
        _ = volume (Set.univ.pi fun j : Fin (N - 1) =>
              if j = k then Icc (-(2 * ε)) (2 * ε) else Icc (-1 : ℝ) 1) := hvol_im
        _ = ∏ j : Fin (N - 1), volume (if j = k then Icc (-(2 * ε)) (2 * ε) else Icc (-1 : ℝ) 1) :=
            volume_pi_pi _
        _ = ENNReal.ofReal (4 * ε) * ∏ _j ∈ Finset.univ.erase k, ENNReal.ofReal 2 := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
            congr 1
            · simp only [↓reduceIte, Real.volume_Icc]; congr 1; ring
            · refine Finset.prod_congr rfl fun j hj => by
                have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
                simp only [hjk, ↓reduceIte, Real.volume_Icc]; congr 1; norm_num
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (N - 1) * (4 * ε)) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : (2 : ℝ) ^ (N - 1 - 1) ≤ (2 : ℝ) ^ (N - 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
            nlinarith
    let sqrtN_nn : ℝ≥0 := ⟨Real.sqrt (N : ℝ), Real.sqrt_nonneg _⟩
    have htoLp_lip : LipschitzWith sqrtN_nn
        (WithLp.toLp 2 : (Fin (N - 1) → ℝ) → Euc (N - 1)) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        change dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤ Real.sqrt (N : ℝ) * dist a b
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ‖a - b‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          have h1 : (∑ j : Fin (N - 1), ‖(WithLp.toLp 2 a - WithLp.toLp 2 b) j‖ ^ 2) ≤
              ∑ _j : Fin (N - 1), ‖a - b‖ ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (a - b) j) 2
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
          have h2 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          nlinarith [sq_nonneg ‖a - b‖]
        nlinarith [norm_nonneg (WithLp.toLp 2 a - WithLp.toLp 2 b),
          mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg (a - b))]
    have h1 : box k = (WithLp.toLp 2) '' ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' box k) := by
      ext u; simp
    have hpi : μH[((N - 1 : ℕ) : ℝ)] ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' box k) = volume (box k) := by
      have hcard : (Fintype.card (Fin (N - 1)) : ℝ) = ((N - 1 : ℕ) : ℝ) := by simp
      rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real]
      have hmp := PiLp.volume_preserving_ofLp (Fin (N - 1))
      have h := hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin (N - 1) → ℝ)).symm.measurableEmbedding
        ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' box k)
      rw [Set.preimage_image_eq _ (WithLp.ofLp_injective 2)] at h
      exact h.symm
    rw [h1]
    have him := htoLp_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1))
      ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' box k)
    rw [hpi] at him
    have hcoeff : (sqrtN_nn : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) =
        ENNReal.ofReal ((Real.sqrt (N : ℝ)) ^ (N - 1)) := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
      congr 1; exact ENNReal.ofReal_coe_nnreal.symm
    rw [hcoeff] at him
    calc μH[((N - 1 : ℕ) : ℝ)] ((WithLp.toLp 2) '' ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' box k))
        ≤ ENNReal.ofReal ((Real.sqrt (N : ℝ)) ^ (N - 1)) * volume (box k) := him
      _ ≤ ENNReal.ofReal ((Real.sqrt (N : ℝ)) ^ (N - 1)) * ENNReal.ofReal ((2 : ℝ) ^ (N - 1) * (4 * ε)) :=
          mul_le_mul_of_nonneg_left hvol_box zero_le
      _ = ENNReal.ofReal ((Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _), mul_assoc]
  -- Combine chart Lipschitz bounds over all 2 (N - 1) patches!
  have hpatch : ∀ (k : Fin (N - 1)) (sgn : ℝ), |sgn| = 1 →
      μH[((N - 1 : ℕ) : ℝ)] (chart k sgn '' box k) ≤
        ENNReal.ofReal ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε)) := by
    intro k sgn hsgn
    have him := (hchart_lip k sgn hsgn).hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1))
    have hcoeff : (L_nn : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) = ENNReal.ofReal (L_val ^ (N - 1)) := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (le_of_lt hL_pos)]
      congr 1; exact ENNReal.ofReal_coe_nnreal.symm
    rw [hcoeff] at him
    calc μH[((N - 1 : ℕ) : ℝ)] (chart k sgn '' box k)
        ≤ ENNReal.ofReal (L_val ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] (box k) := him
      _ ≤ ENNReal.ofReal (L_val ^ (N - 1)) *
            ENNReal.ofReal ((Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε)) :=
          mul_le_mul_of_nonneg_left (hbox_meas k) zero_le
      _ = ENNReal.ofReal ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hL_pos) _), mul_pow]; congr 1; ring
  have hμH_S : μH[((N - 1 : ℕ) : ℝ)] S_col ≤
      ENNReal.ofReal (2 * ((N - 1 : ℕ) : ℝ) * ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε))) := by
    calc μH[((N - 1 : ℕ) : ℝ)] S_col
        ≤ μH[((N - 1 : ℕ) : ℝ)] (⋃ k : Fin (N - 1), (chart k 1 '' box k) ∪ (chart k (-1) '' box k)) :=
          measure_mono hcov
      _ ≤ ∑ k : Fin (N - 1), μH[((N - 1 : ℕ) : ℝ)] ((chart k 1 '' box k) ∪ (chart k (-1) '' box k)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ k : Fin (N - 1), (μH[((N - 1 : ℕ) : ℝ)] (chart k 1 '' box k) + μH[((N - 1 : ℕ) : ℝ)] (chart k (-1) '' box k)) :=
          Finset.sum_le_sum fun k _ => measure_union_le _ _
      _ ≤ ∑ _k : Fin (N - 1), (ENNReal.ofReal ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε)) +
            ENNReal.ofReal ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε))) :=
          Finset.sum_le_sum fun k _ => add_le_add (hpatch k 1 (by norm_num)) (hpatch k (-1) (by norm_num))
      _ = ENNReal.ofReal (2 * ((N - 1 : ℕ) : ℝ) * ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hvol_nn : 0 ≤ unitBallVol (N - 1) := by
    unfold unitBallVol; simp only [hN1, ↓reduceIte]; exact ENNReal.toReal_nonneg
  unfold hausdorffEuc; simp only [hN1, ↓reduceIte, smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] S_col
      ≤ ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
          ENNReal.ofReal (2 * ((N - 1 : ℕ) : ℝ) * ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * (4 * ε))) :=
        mul_le_mul_of_nonneg_left hμH_S zero_le
    _ = ENNReal.ofReal ((2 * ((N - 1 : ℕ) : ℝ) * (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
          ((L_val * Real.sqrt (N : ℝ)) ^ (N - 1) * (2 : ℝ) ^ (N - 1) * 4)) * ε) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (C_col * ε) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hε_nn)

/-- Blow-up slope bound (Step 2d of Theorem 1.1):
Uniform two-phase volume density `c_vol > 0` + uniform perimeter bound `C_perim` + tiny tilt excess
on `B(0, 3)` force every point `y ∈ K ∩ sphere 0 1` to satisfy `|y_N| ≤ 3 / 20`. -/
private lemma step2_blowup_slope_bound {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    (c_vol C_perim : ℝ) (hc_vol : 0 < c_vol) (_hC_perim : 0 ≤ C_perim) :
    ∃ ε_blow : ℝ, 0 < ε_blow ∧
      ∀ (E K : Set (Euc N)) (y : Euc N),
        MeasurableSet E → (0 : Euc N) ∈ K → y ∈ K → ‖y‖ = 1 →
        perimeter E (Metric.ball (0 : Euc N) 3) ≤ ENNReal.ofReal C_perim →
        (∀ z ∈ K ∩ Metric.ball (0 : Euc N) 3, ∀ ρ : ℝ, 0 < ρ → Metric.ball z ρ ⊆ Metric.ball (0 : Euc N) 3 →
          c_vol * ρ ^ N ≤ (volume (E ∩ Metric.ball z ρ)).toReal ∧
          c_vol * ρ ^ N ≤ (volume (Metric.ball z ρ \ E)).toReal) →
        tiltExcess E (0 : Euc N) 3 (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ≤ ε_blow →
        |lastCoord hN y| ≤ 3 / 20 := by
  classical
  set eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  set C3 : Set (Euc N) := Metric.ball (0 : Euc N) 3
  by_contra hno; push Not at hno
  have hex : ∀ k : ℕ, ∃ (E K : Set (Euc N)) (y : Euc N),
      MeasurableSet E ∧ (0 : Euc N) ∈ K ∧ y ∈ K ∧ ‖y‖ = 1 ∧
      perimeter E C3 ≤ ENNReal.ofReal C_perim ∧
      (∀ z ∈ K ∩ C3, ∀ ρ : ℝ, 0 < ρ → Metric.ball z ρ ⊆ C3 →
        c_vol * ρ ^ N ≤ (volume (E ∩ Metric.ball z ρ)).toReal ∧
        c_vol * ρ ^ N ≤ (volume (Metric.ball z ρ \ E)).toReal) ∧
      tiltExcess E 0 3 eN ≤ 1 / ((k : ℝ) + 1) ∧
      (3 / 20 : ℝ) < |lastCoord hN y| := fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
  choose E_seq K_seq y_seq hE_meas h0K hyK hy_norm hperim hdens htilt hy_gt using hex
  let E_in : ℕ → Set (Euc N) := fun k => E_seq k ∩ C3
  have hperim_in : ∀ k, perimeter (E_in k) C3 = perimeter (E_seq k) C3 := fun k => by
    unfold perimeter; congr 1; ext φ; congr 1; ext _
    simp only [E_in, inter_assoc, inter_self]
  have hred_in : ∀ k, reducedBoundary (E_in k) ∩ C3 = reducedBoundary (E_seq k) ∩ C3 := fun k => by
    ext x; simp only [mem_inter_iff, reducedBoundary, mem_ofPred_eq]
    constructor <;> rintro ⟨⟨ν, hν1, hν2⟩, hx3⟩ <;> refine ⟨⟨ν, hν1, ?_⟩, hx3⟩
    · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx3
      refine hν2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => ?_)
      have hset : symmDiff (E_in k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t =
          symmDiff (E_seq k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t := by
        ext w; simp only [mem_inter_iff, Set.mem_symmDiff, E_in]
        have hw3 : w ∈ Metric.ball x t → w ∈ C3 := fun hw => hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw)
        by_cases hw : w ∈ Metric.ball x t <;> simp [hw, hw3]
      rw [hset]
    · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx3
      refine hν2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => ?_)
      have hset : symmDiff (E_seq k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t =
          symmDiff (E_in k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t := by
        ext w; simp only [mem_inter_iff, Set.mem_symmDiff, E_in]
        have hw3 : w ∈ Metric.ball x t → w ∈ C3 := fun hw => hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw)
        by_cases hw : w ∈ Metric.ball x t <;> simp [hw, hw3]
      rw [hset]
  have hnorm_in : ∀ k, ∀ x ∈ C3, innerUnitNormal (E_in k) x = innerUnitNormal (E_seq k) x := fun k x hx3 => by
    have hiff : ∀ ν, HasInnerUnitNormal (E_in k) x ν ↔ HasInnerUnitNormal (E_seq k) x ν := fun ν => by
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx3
      constructor <;> rintro ⟨hν1, hν2⟩ <;> refine ⟨hν1, hν2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => ?_)⟩
      · have hset : symmDiff (E_in k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t =
            symmDiff (E_seq k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t := by
          ext w; simp only [mem_inter_iff, Set.mem_symmDiff, E_in]
          have hw3 : w ∈ Metric.ball x t → w ∈ C3 := fun hw => hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw)
          by_cases hw : w ∈ Metric.ball x t <;> simp [hw, hw3]
        rw [hset]
      · have hset : symmDiff (E_seq k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t =
            symmDiff (E_in k) {y | 0 < inner ℝ (y - x) ν} ∩ Metric.ball x t := by
          ext w; simp only [mem_inter_iff, Set.mem_symmDiff, E_in]
          have hw3 : w ∈ Metric.ball x t → w ∈ C3 := fun hw => hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw)
          by_cases hw : w ∈ Metric.ball x t <;> simp [hw, hw3]
        rw [hset]
    have hpred : HasInnerUnitNormal (E_in k) x = HasInnerUnitNormal (E_seq k) x :=
      funext fun ν => propext (hiff ν)
    simp only [innerUnitNormal, hpred]
  have htilt_in : ∀ k, tiltExcess (E_in k) 0 3 eN = tiltExcess (E_seq k) 0 3 eN := fun k => by
    unfold tiltExcess; rw [hred_in k]; congr 1
    refine integral_congr_ae ?_
    have hae_C3 : ∀ᵐ x ∂((hausdorffEuc (N - 1)).restrict (reducedBoundary (E_seq k) ∩ C3)), x ∈ C3 :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem measurableSet_ball)
    filter_upwards [hae_C3] with x hx3
    rw [hnorm_in k x hx3]
  -- BV compactness on C3
  obtain ⟨φ, E_inf, hφ_mono, hEinf_meas, hEinf_sub, hL1_loc, _⟩ :=
    ext.mag12_bv_compactness C3 E_in (ENNReal.ofReal C_perim) Metric.isOpen_ball ENNReal.ofReal_lt_top
      fun k => ⟨(hE_meas k).inter measurableSet_ball, inter_subset_right, by rw [hperim_in]; exact hperim k⟩
  have htilt_lim : Tendsto (fun k => tiltExcess (E_in (φ k)) 0 3 eN) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    · unfold tiltExcess
      exact mul_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (by norm_num))
        (integral_nonneg fun _ => sq_nonneg _)
    · rw [htilt_in]; exact htilt (φ k)
  have hres := ext.afp00_reshetnyak_zero_excess_halfspace (fun k => E_in (φ k)) E_inf
    (fun k => ⟨(hE_meas (φ k)).inter measurableSet_ball,
      lt_of_le_of_lt (by rw [hperim_in]; exact hperim (φ k)) ENNReal.ofReal_lt_top⟩)
    hEinf_meas hL1_loc htilt_lim
  -- Helper: L^1 convergence rules out vanishing of E_inf or C3 \ E_inf on any closedBall z ρ ⊆ C3 around z_k → z!
  have hnot_empty_ball : ∀ (z : Euc N) (ρ : ℝ), 0 < ρ → Metric.closedBall z (2 * ρ) ⊆ C3 →
      (∀ᶠ k in atTop, ∃ zk ∈ K_seq (φ k) ∩ C3, dist zk z < ρ) →
      0 < (volume (E_inf ∩ Metric.closedBall z (2 * ρ))).toReal ∧
      0 < (volume (Metric.closedBall z (2 * ρ) \ E_inf)).toReal := by
    intro z ρ hρ hcb hnear
    have hcomp : IsCompact (Metric.closedBall z (2 * ρ)) := isCompact_closedBall z (2 * ρ)
    have hlim := hL1_loc (Metric.closedBall z (2 * ρ)) hcomp hcb
    have hpos_c : 0 < c_vol * ρ ^ N := by positivity
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have h0 : (volume (E_inf ∩ Metric.closedBall z (2 * ρ))).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      have hev := (hlim.eventually (gt_mem_nhds hpos_c)).and hnear
      obtain ⟨k, hlt, zk, hzk, hdz⟩ := hev.exists
      have hBzk_sub : Metric.ball zk ρ ⊆ Metric.closedBall z (2 * ρ) := fun w hw => by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hw; linarith [dist_triangle w zk z]
      have hdens_k := (hdens (φ k) zk hzk ρ hρ (hBzk_sub.trans hcb)).1
      have hsub : E_seq (φ k) ∩ Metric.ball zk ρ ⊆
          (symmDiff (E_in (φ k)) E_inf ∩ Metric.closedBall z (2 * ρ)) ∪ (E_inf ∩ Metric.closedBall z (2 * ρ)) := by
        intro w ⟨hwE, hwB⟩
        have hwcb := hBzk_sub hwB
        by_cases hwI : w ∈ E_inf
        · exact Or.inr ⟨hwI, hwcb⟩
        · exact Or.inl ⟨Or.inl ⟨⟨hwE, hcb hwcb⟩, hwI⟩, hwcb⟩
      have hf1 : volume (symmDiff (E_in (φ k)) E_inf ∩ Metric.closedBall z (2 * ρ)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top)
      have hf2 : volume (E_inf ∩ Metric.closedBall z (2 * ρ)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top)
      have hle_m := le_trans (measure_mono (μ := volume) hsub) (measure_union_le _ _)
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle_m
      rw [ENNReal.toReal_add hf1 hf2, h0, add_zero] at hreal
      linarith
    · by_contra hle; push Not at hle
      have h0 : (volume (Metric.closedBall z (2 * ρ) \ E_inf)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      have hev := (hlim.eventually (gt_mem_nhds hpos_c)).and hnear
      obtain ⟨k, hlt, zk, hzk, hdz⟩ := hev.exists
      have hBzk_sub : Metric.ball zk ρ ⊆ Metric.closedBall z (2 * ρ) := fun w hw => by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hw; linarith [dist_triangle w zk z]
      have hdens_k := (hdens (φ k) zk hzk ρ hρ (hBzk_sub.trans hcb)).2
      have hsub : Metric.ball zk ρ \ E_seq (φ k) ⊆
          (symmDiff (E_in (φ k)) E_inf ∩ Metric.closedBall z (2 * ρ)) ∪ (Metric.closedBall z (2 * ρ) \ E_inf) := by
        intro w ⟨hwB, hwNotE⟩
        have hwcb := hBzk_sub hwB
        by_cases hwI : w ∈ E_inf
        · exact Or.inl ⟨Or.inr ⟨hwI, fun h => hwNotE h.1⟩, hwcb⟩
        · exact Or.inr ⟨hwcb, hwI⟩
      have hf1 : volume (symmDiff (E_in (φ k)) E_inf ∩ Metric.closedBall z (2 * ρ)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top)
      have hf2 : volume (Metric.closedBall z (2 * ρ) \ E_inf) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top)
      have hle_m := le_trans (measure_mono (μ := volume) hsub) (measure_union_le _ _)
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle_m
      rw [ENNReal.toReal_add hf1 hf2, h0, add_zero] at hreal
      linarith
  -- Rule out empty, full, and c ≠ 0 using 0 ∈ K_seq (φ k)!
  have h0_near : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, ∃ zk ∈ K_seq (φ k) ∩ C3, dist zk (0 : Euc N) < ρ :=
    fun ρ hρ => Eventually.of_forall fun k => ⟨0, ⟨h0K (φ k), Metric.mem_ball_self (by norm_num)⟩, by simpa using hρ⟩
  have h0_both := hnot_empty_ball 0 1 zero_lt_one (Metric.closedBall_subset_ball (by norm_num)) (h0_near 1 zero_lt_one)
  have hhalf_zero : volume (symmDiff (E_inf ∩ C3) ({ w : Euc N | 0 < lastCoord hN w } ∩ C3)) = 0 := by
    rcases hres with h1 | h2 | ⟨c, hc⟩
    · have : volume (E_inf ∩ Metric.closedBall (0 : Euc N) (2 * 1)) = 0 :=
        measure_mono_null (inter_subset_inter_right E_inf (Metric.closedBall_subset_ball (by norm_num))) h1
      rw [this, ENNReal.toReal_zero] at h0_both; linarith [h0_both.1]
    · have : volume (Metric.closedBall (0 : Euc N) (2 * 1) \ E_inf) = 0 :=
        measure_mono_null (Set.sdiff_subset_sdiff_left (Metric.closedBall_subset_ball (by norm_num))) h2
      rw [this, ENNReal.toReal_zero] at h0_both; linarith [h0_both.2]
    · have hc0 : c = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · let ρ := min ((-c) / 4) 1
          have hρ : 0 < ρ := lt_min (by linarith) zero_lt_one
          have hcb : Metric.closedBall (0 : Euc N) (2 * ρ) ⊆ C3 := Metric.closedBall_subset_ball (by linarith [min_le_right ((-c) / 4) 1])
          have hsub : Metric.closedBall (0 : Euc N) (2 * ρ) \ E_inf ⊆
              symmDiff (E_inf ∩ C3) ({ w : Euc N | c < lastCoord hN w } ∩ C3) := by
            intro w ⟨hwcb, hwNotE⟩
            refine Or.inr ⟨⟨?_, hcb hwcb⟩, fun h => hwNotE h.1⟩
            change c < lastCoord hN w
            have hwn : |lastCoord hN w| ≤ 2 * ρ := by
              have h1 : ‖w‖ ≤ 2 * ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hwcb
              exact le_trans (by simpa [lastCoord, Real.norm_eq_abs] using PiLp.norm_apply_le w ⟨N - 1, by omega⟩) h1
            have : 2 * ρ ≤ (-c) / 2 := by linarith [min_le_left ((-c) / 4) 1]
            linarith [(abs_le.mp hwn).1]
          have h0_vol := measure_mono_null hsub hc
          have hb := (hnot_empty_ball 0 ρ hρ hcb (h0_near ρ hρ)).2
          rw [h0_vol, ENNReal.toReal_zero] at hb; linarith
        · let ρ := min (c / 4) 1
          have hρ : 0 < ρ := lt_min (by linarith) zero_lt_one
          have hcb : Metric.closedBall (0 : Euc N) (2 * ρ) ⊆ C3 := Metric.closedBall_subset_ball (by linarith [min_le_right (c / 4) 1])
          have hsub : E_inf ∩ Metric.closedBall (0 : Euc N) (2 * ρ) ⊆
              symmDiff (E_inf ∩ C3) ({ w : Euc N | c < lastCoord hN w } ∩ C3) := by
            intro w ⟨hwE, hwcb⟩
            refine Or.inl ⟨⟨hwE, hcb hwcb⟩, fun ⟨hgt, _⟩ => ?_⟩
            change c < lastCoord hN w at hgt
            have hwn : |lastCoord hN w| ≤ 2 * ρ := by
              have h1 : ‖w‖ ≤ 2 * ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hwcb
              exact le_trans (by simpa [lastCoord, Real.norm_eq_abs] using PiLp.norm_apply_le w ⟨N - 1, by omega⟩) h1
            have : 2 * ρ ≤ c / 2 := by linarith [min_le_left (c / 4) 1]
            linarith [(abs_le.mp hwn).2]
          have h0_vol := measure_mono_null hsub hc
          have hb := (hnot_empty_ball 0 ρ hρ hcb (h0_near ρ hρ)).1
          rw [h0_vol, ENNReal.toReal_zero] at hb; linarith
      rwa [hc0] at hc
  -- Extract convergent subsequence of y_{φ k} ∈ sphere 0 1!
  have hsph_cpct : IsCompact (Metric.sphere (0 : Euc N) 1) := isCompact_sphere 0 1
  obtain ⟨y_inf, hy_inf_sph, ψ, hψ_mono, hy_lim⟩ :=
    hsph_cpct.tendsto_subseq (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using hy_norm (φ k))
  have hy_inf_norm : ‖y_inf‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_inf_sph
  have hy_inf_gt : (3 / 20 : ℝ) ≤ |lastCoord hN y_inf| := by
    have hcont : Continuous (fun w : Euc N => |lastCoord hN w|) :=
      (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous.abs
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hy_lim)
      (Eventually.of_forall fun m => le_of_lt (hy_gt (φ (ψ m))))
  have hcb_y : Metric.closedBall y_inf (1 / 20) ⊆ C3 := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have : ‖w‖ ≤ ‖w - y_inf‖ + ‖y_inf‖ := by
      have hre : w = (w - y_inf) + y_inf := by abel
      conv_lhs => rw [hre]
      exact norm_add_le _ _
    linarith
  have hnear_y : ∀ᶠ m in atTop, dist (y_seq (φ (ψ m))) y_inf < 1 / 40 :=
    (Metric.tendsto_nhds.mp hy_lim) (1 / 40) (by norm_num)
  have hlim_y := (hL1_loc (Metric.closedBall y_inf (1 / 20)) (isCompact_closedBall y_inf (1 / 20))
    hcb_y).comp hψ_mono.tendsto_atTop
  have hpos_c : 0 < c_vol * (1 / 40 : ℝ) ^ N := by positivity
  obtain ⟨m, hlt, hdm⟩ := ((hlim_y.eventually (gt_mem_nhds hpos_c)).and hnear_y).exists
  dsimp only [Function.comp_apply] at hlt
  have hBym_sub : Metric.ball (y_seq (φ (ψ m))) (1 / 40) ⊆ Metric.closedBall y_inf (1 / 20) := fun w hw => by
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hw; linarith [dist_triangle w (y_seq (φ (ψ m))) y_inf]
  have hym_in : y_seq (φ (ψ m)) ∈ K_seq (φ (ψ m)) ∩ C3 :=
    ⟨hyK _, by rw [Metric.mem_ball, dist_zero_right, hy_norm]; norm_num⟩
  have hdens_m := hdens (φ (ψ m)) (y_seq (φ (ψ m))) hym_in (1 / 40) (by norm_num)
    (hBym_sub.trans hcb_y)
  rcases le_or_gt 0 (lastCoord hN y_inf) with hy_pos | hy_neg
  · -- y_inf has lastCoord ≥ 3/20, so closedBall y_inf (1/20) ⊆ {0 < lastCoord}, contradicting lower density of Eᶜ!
    rw [abs_of_nonneg hy_pos] at hy_inf_gt
    have hEinf_full : volume (Metric.closedBall y_inf (1 / 20) \ E_inf) = 0 := by
      refine measure_mono_null (fun w ⟨hwcb, hwNotE⟩ => ?_) hhalf_zero
      refine Or.inr ⟨⟨?_, hcb_y hwcb⟩, fun h => hwNotE h.1⟩
      change 0 < lastCoord hN w
      have hdiff : |lastCoord hN w - lastCoord hN y_inf| ≤ 1 / 20 := by
        have h1 : ‖w - y_inf‖ ≤ 1 / 20 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hwcb
        exact le_trans (by simpa [lastCoord, Real.norm_eq_abs] using PiLp.norm_apply_le (w - y_inf) ⟨N - 1, by omega⟩) h1
      linarith [(abs_le.mp hdiff).1]
    have hsub : Metric.ball (y_seq (φ (ψ m))) (1 / 40) \ E_seq (φ (ψ m)) ⊆
        (symmDiff (E_in (φ (ψ m))) E_inf ∩ Metric.closedBall y_inf (1 / 20)) ∪
        (Metric.closedBall y_inf (1 / 20) \ E_inf) := by
      intro w ⟨hwB, hwNotE⟩
      have hwcb := hBym_sub hwB
      by_cases hwI : w ∈ E_inf
      · exact Or.inl ⟨Or.inr ⟨hwI, fun h => hwNotE h.1⟩, hwcb⟩
      · exact Or.inr ⟨hwcb, hwI⟩
    have hf1 : volume (symmDiff (E_in (φ (ψ m))) E_inf ∩ Metric.closedBall y_inf (1 / 20)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top)
    have hle_m := le_trans (measure_mono (μ := volume) hsub) (measure_union_le _ _)
    rw [hEinf_full, add_zero] at hle_m
    have hreal := ENNReal.toReal_mono hf1 hle_m
    linarith [hdens_m.2]
  · -- y_inf has lastCoord ≤ -3/20, so closedBall y_inf (1/20) ⊆ {lastCoord < 0}, contradicting lower density of E!
    rw [abs_of_neg hy_neg] at hy_inf_gt
    have hEinf_empty : volume (E_inf ∩ Metric.closedBall y_inf (1 / 20)) = 0 := by
      refine measure_mono_null (fun w ⟨hwE, hwcb⟩ => ?_) hhalf_zero
      refine Or.inl ⟨⟨hwE, hcb_y hwcb⟩, fun ⟨hgt, _⟩ => ?_⟩
      change 0 < lastCoord hN w at hgt
      have hdiff : |lastCoord hN w - lastCoord hN y_inf| ≤ 1 / 20 := by
        have h1 : ‖w - y_inf‖ ≤ 1 / 20 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hwcb
        exact le_trans (by simpa [lastCoord, Real.norm_eq_abs] using PiLp.norm_apply_le (w - y_inf) ⟨N - 1, by omega⟩) h1
      linarith [(abs_le.mp hdiff).2]
    have hsub : E_seq (φ (ψ m)) ∩ Metric.ball (y_seq (φ (ψ m))) (1 / 40) ⊆
        (symmDiff (E_in (φ (ψ m))) E_inf ∩ Metric.closedBall y_inf (1 / 20)) ∪
        (E_inf ∩ Metric.closedBall y_inf (1 / 20)) := by
      intro w ⟨hwE, hwB⟩
      have hwcb := hBym_sub hwB
      by_cases hwI : w ∈ E_inf
      · exact Or.inr ⟨hwI, hwcb⟩
      · exact Or.inl ⟨Or.inl ⟨⟨hwE, hcb_y hwcb⟩, hwI⟩, hwcb⟩
    have hf1 : volume (symmDiff (E_in (φ (ψ m))) E_inf ∩ Metric.closedBall y_inf (1 / 20)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top)
    have hle_m := le_trans (measure_mono (μ := volume) hsub) (measure_union_le _ _)
    rw [hEinf_empty, add_zero] at hle_m
    have hreal := ENNReal.toReal_mono hf1 hle_m
    linarith [hdens_m.1]

/-- Uniqueness of the measure-theoretic inner unit normal `HasInnerUnitNormal Q x ν`. -/
private lemma hasInnerUnitNormal_unique {N : ℕ} {Q : Set (Euc N)} {x ν₁ ν₂ : Euc N}
    (h1 : HasInnerUnitNormal Q x ν₁) (h2 : HasInnerUnitNormal Q x ν₂) : ν₁ = ν₂ := by
  by_contra hne
  have hν1 : ‖ν₁‖ = 1 := by simpa [Metric.mem_sphere] using h1.1
  have hν2 : ‖ν₂‖ = 1 := by simpa [Metric.mem_sphere] using h2.1
  have hdiff_pos : 0 < ‖ν₁ - ν₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdot_lt : inner ℝ ν₁ ν₂ < 1 := by
    have hsq : 0 < ‖ν₁ - ν₂‖ ^ 2 := sq_pos_of_pos hdiff_pos
    rw [norm_sub_sq_real, hν1, hν2] at hsq; linarith
  set w : Euc N := ‖ν₁ - ν₂‖⁻¹ • (ν₁ - ν₂)
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdiff_pos),
      inv_mul_cancel₀ (ne_of_gt hdiff_pos)]
  have hw_dot1 : 0 < inner ℝ w ν₁ := by
    dsimp only [w]; rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hν1, real_inner_comm ν₁ ν₂]
    exact mul_pos (inv_pos.mpr hdiff_pos) (by linarith)
  have hw_dot2 : inner ℝ w ν₂ < 0 := by
    dsimp only [w]; rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hν2]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hdiff_pos) (by linarith)
  set δ : ℝ := min (1 / 4) (min (inner ℝ w ν₁ / 2) ((-inner ℝ w ν₂) / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by linarith))
  -- For every r > 0, the ball B(x + (r/2) • w, δ * r / 2) lies inside B(x, r) ∩ {⟪y-x, ν₁⟫ > 0} ∩ {⟪y-x, ν₂⟫ < 0}!
  have hball_in : ∀ r : ℝ, 0 < r →
      Metric.ball (x + (r / 2) • w) (δ * r / 2) ⊆
        (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r) ∪
        (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r) := by
    intro r hr y hy
    have hyd : ‖y - (x + (r / 2) • w)‖ < δ * r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hyB : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hre : y - x = (y - (x + (r / 2) • w)) + (r / 2) • w := by abel
      have h1 : ‖(r / 2) • w‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]
      have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
      calc ‖y - x‖ ≤ ‖y - (x + (r / 2) • w)‖ + ‖(r / 2) • w‖ := by rw [hre]; exact norm_add_le _ _
        _ < δ * r / 2 + r / 2 := by linarith
        _ < r := by nlinarith
    have hy_pos1 : 0 < inner ℝ (y - x) ν₁ := by
      have hre : y - x = (y - (x + (r / 2) • w)) + (r / 2) • w := by abel
      rw [hre, inner_add_left, real_inner_smul_left]
      have h1 : |inner ℝ (y - (x + (r / 2) • w)) ν₁| < δ * r / 2 := by
        calc |inner ℝ (y - (x + (r / 2) • w)) ν₁| ≤ ‖y - (x + (r / 2) • w)‖ * ‖ν₁‖ := abs_real_inner_le_norm _ _
          _ < δ * r / 2 := by rw [hν1, mul_one]; exact hyd
      have hδ1 : δ ≤ inner ℝ w ν₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      nlinarith [(abs_lt.mp h1).1]
    have hy_neg2 : inner ℝ (y - x) ν₂ < 0 := by
      have hre : y - x = (y - (x + (r / 2) • w)) + (r / 2) • w := by abel
      rw [hre, inner_add_left, real_inner_smul_left]
      have h1 : |inner ℝ (y - (x + (r / 2) • w)) ν₂| < δ * r / 2 := by
        calc |inner ℝ (y - (x + (r / 2) • w)) ν₂| ≤ ‖y - (x + (r / 2) • w)‖ * ‖ν₂‖ := abs_real_inner_le_norm _ _
          _ < δ * r / 2 := by rw [hν2, mul_one]; exact hyd
      have hδ2 : δ ≤ (-inner ℝ w ν₂) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      nlinarith [(abs_lt.mp h1).2]
    by_cases hyQ : y ∈ Q
    · exact Or.inr ⟨Or.inl ⟨hyQ, by simpa using le_of_lt hy_neg2⟩, hyB⟩
    · exact Or.inl ⟨Or.inr ⟨hy_pos1, hyQ⟩, hyB⟩
  have hlim_sum : Tendsto (fun r : ℝ =>
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal +
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [add_zero] using h1.2.add h2.2
  have hge_const : ∀ r : ℝ, 0 < r → (δ / 2) ^ N ≤
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal +
      (volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal := by
    intro r hr
    have hvol_r_pos : 0 < (volume (Metric.ball x r)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr)) (ne_of_lt measure_ball_lt_top)
    have hvol_small : (volume (Metric.ball (x + (r / 2) • w) (δ * r / 2))).toReal =
        (δ / 2) ^ N * (volume (Metric.ball x r)).toReal := by
      rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < δ * r / 2),
        Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        finrank_euclideanSpace_fin, show δ * r / 2 = (δ / 2) * r by ring, mul_pow]
      ring
    have hf1 : volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₁ } ∩ Metric.ball x r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have hf2 : volume (symmDiff Q { y | 0 < inner ℝ (y - x) ν₂ } ∩ Metric.ball x r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have hle := le_trans (measure_mono (μ := volume) (hball_in r hr)) (measure_union_le _ _)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle
    rw [ENNReal.toReal_add hf1 hf2, hvol_small] at hreal
    rw [← add_div, le_div_iff₀ hvol_r_pos]; exact hreal
  have hpos_const : 0 < (δ / 2) ^ N := by positivity
  obtain ⟨r, hlt, hr0⟩ := (hlim_sum.eventually (gt_mem_nhds hpos_const)).and self_mem_nhdsWithin |>.exists
  linarith [hge_const r hr0]

/-- Affine similarity invariance of `HasInnerUnitNormal`, `reducedBoundary`, `tiltExcess`, and
`minTiltExcess` under `T(y) = s • Q y + b` (`s > 0`, `Q ∈ O(N)`). -/
theorem tiltExcess_image_affine_sim {N : ℕ} (hN : 2 ≤ N) (E : Set (Euc N))
    (Q : Euc N ≃ₗᵢ[ℝ] Euc N) (b : Euc N) (s : ℝ) (hs : 0 < s) :
    let T : Euc N → Euc N := fun y => s • Q y + b
    (∀ x ν, HasInnerUnitNormal (T '' E) (T x) (Q ν) ↔ HasInnerUnitNormal E x ν) ∧
    reducedBoundary (T '' E) = T '' reducedBoundary E ∧
    (∀ x r ν, 0 < r → tiltExcess (T '' E) (T x) (s * r) (Q ν) = tiltExcess E x r ν) ∧
    (∀ x r, 0 < r → minTiltExcess (T '' E) (T x) (s * r) = minTiltExcess E x r) := by
  dsimp only
  let T : Euc N → Euc N := fun y => s • Q y + b
  have hT_inj : Function.Injective T := fun x y h => by
    dsimp only [T] at h; exact Q.injective (smul_right_injective (Euc N) (ne_of_gt hs) (add_right_cancel h))
  have hT_dist : ∀ x y, dist (T x) (T y) = s * dist x y := fun x y => by
    dsimp only [T]; rw [dist_eq_norm, dist_eq_norm]
    have hre : (s • Q x + b) - (s • Q y + b) = s • Q (x - y) := by rw [map_sub, smul_sub]; abel
    rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hs, Q.norm_map]
  have hT_ball : ∀ x r, T '' Metric.ball x r = Metric.ball (T x) (s * r) := fun x r => by
    ext y; simp only [mem_image, Metric.mem_ball]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [hT_dist]; exact mul_lt_mul_of_pos_left hw hs
    · intro hy
      refine ⟨Q.symm (s⁻¹ • (y - b)), ?_, by dsimp only [T]; simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hs)]⟩
      have h1 : dist (T (Q.symm (s⁻¹ • (y - b)))) (T x) < s * r := by
        simpa [T, smul_smul, mul_inv_cancel₀ (ne_of_gt hs)] using hy
      rw [hT_dist] at h1; exact lt_of_mul_lt_mul_left h1 (le_of_lt hs)
  have hT_vol : ∀ A : Set (Euc N), (volume (T '' A)).toReal = s ^ N * (volume A).toReal := fun A => by
    have h1 : T '' A = (fun z => z + b) '' ((fun z => s • z) '' (Q '' A)) := by
      ext y; simp only [mem_image, T]; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨s • Q w, ⟨Q w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    have hQvol : volume (Q '' A) = volume A := by
      have h := Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Q '' A)
      rw [Set.preimage_image_eq _ Q.injective] at h
      exact h.symm
    rw [h1, volume_image_add_right, volume_image_smul, abs_of_pos hs,
      hQvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hhas : ∀ x ν, HasInnerUnitNormal (T '' E) (T x) (Q ν) ↔ HasInnerUnitNormal E x ν := fun x ν => by
    have hsph : Q ν ∈ Metric.sphere (0 : Euc N) 1 ↔ ν ∈ Metric.sphere (0 : Euc N) 1 := by
      simp [Q.norm_map]
    have hhalf : { y : Euc N | 0 < inner ℝ (y - T x) (Q ν) } = T '' { w : Euc N | 0 < inner ℝ (w - x) ν } := by
      ext y; simp only [mem_ofPred_eq, mem_image, T]
      constructor
      · intro hy
        refine ⟨Q.symm (s⁻¹ • (y - b)), ?_, by simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hs)]⟩
        have hre : Q (Q.symm (s⁻¹ • (y - b)) - x) = s⁻¹ • (y - (s • Q x + b)) := by
          rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
          symm
          rw [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul, smul_sub]
          abel
        rw [← Q.inner_map_map, hre, real_inner_smul_left]
        exact mul_pos (inv_pos.mpr hs) hy
      · rintro ⟨w, hw, rfl⟩
        have hre : (s • Q w + b) - (s • Q x + b) = s • Q (w - x) := by rw [map_sub, smul_sub]; abel
        rw [hre, real_inner_smul_left, Q.inner_map_map]
        exact mul_pos hs hw
    have hsymm : symmDiff (T '' E) { y | 0 < inner ℝ (y - T x) (Q ν) } =
        T '' symmDiff E { w | 0 < inner ℝ (w - x) ν } := by
      rw [hhalf]; exact (Set.image_symmDiff hT_inj _ _).symm
    have hratio : ∀ t : ℝ, 0 < t →
        (volume (symmDiff (T '' E) { y | 0 < inner ℝ (y - T x) (Q ν) } ∩ Metric.ball (T x) (s * t))).toReal /
          (volume (Metric.ball (T x) (s * t))).toReal =
        (volume (symmDiff E { w | 0 < inner ℝ (w - x) ν } ∩ Metric.ball x t)).toReal /
          (volume (Metric.ball x t)).toReal := fun t _ => by
      rw [hsymm, ← hT_ball x t, ← Set.image_inter hT_inj, hT_vol, hT_vol]
      field_simp [ne_of_gt (pow_pos hs N)]
    have hdens_iff : HasDensityZero (symmDiff (T '' E) { y | 0 < inner ℝ (y - T x) (Q ν) }) (T x) ↔
        HasDensityZero (symmDiff E { w | 0 < inner ℝ (w - x) ν }) x := by
      unfold HasDensityZero
      have hscale_gt : Tendsto (fun t : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul s).mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => mul_pos hs ht)
      have hscale_inv : Tendsto (fun t : ℝ => s⁻¹ * t) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul s⁻¹).mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => mul_pos (inv_pos.mpr hs) ht)
      constructor
      · intro h
        exact (h.comp hscale_gt).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hratio t ht)
      · intro h
        exact (h.comp hscale_inv).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
          have h1 := hratio (s⁻¹ * t) (mul_pos (inv_pos.mpr hs) ht)
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs), one_mul] at h1; exact h1.symm)
    exact ⟨fun ⟨h1, h2⟩ => ⟨hsph.mp h1, hdens_iff.mp h2⟩, fun ⟨h1, h2⟩ => ⟨hsph.mpr h1, hdens_iff.mpr h2⟩⟩
  have hred : reducedBoundary (T '' E) = T '' reducedBoundary E := by
    ext y; simp only [reducedBoundary, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨ν, hν⟩
      refine ⟨Q.symm (s⁻¹ • (y - b)), ⟨Q.symm ν, ?_⟩, by dsimp only [T]; simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hs)]⟩
      have h1 := (hhas (Q.symm (s⁻¹ • (y - b))) (Q.symm ν)).mp
      simpa [T, smul_smul, mul_inv_cancel₀ (ne_of_gt hs)] using h1 (by simpa [T, smul_smul, mul_inv_cancel₀ (ne_of_gt hs)] using hν)
    · rintro ⟨x, ⟨ν, hν⟩, rfl⟩
      exact ⟨Q ν, (hhas x ν).mpr hν⟩
  have hnorm_T : ∀ x ∈ reducedBoundary E, innerUnitNormal (T '' E) (T x) = Q (innerUnitNormal E x) := fun x hx => by
    have h1 : HasInnerUnitNormal E x (innerUnitNormal E x) := by
      unfold innerUnitNormal; split_ifs with h
      · exact Classical.choose_spec h
      · exact absurd hx h
    have h2 : HasInnerUnitNormal (T '' E) (T x) (Q (innerUnitNormal E x)) := (hhas x _).mpr h1
    have hTx : T x ∈ reducedBoundary (T '' E) := ⟨Q (innerUnitNormal E x), h2⟩
    have h3 : HasInnerUnitNormal (T '' E) (T x) (innerUnitNormal (T '' E) (T x)) := by
      unfold innerUnitNormal; split_ifs with h
      · exact Classical.choose_spec h
      · exact absurd hTx h
    exact hasInnerUnitNormal_unique h3 h2
  -- Hausdorff measure scaling under T: H^{N-1}(T '' A) = s^{N-1} * H^{N-1}(A)
  have hT_emb : MeasurableEmbedding T :=
    ((Q.toHomeomorph.trans (Homeomorph.smulOfNeZero s (ne_of_gt hs))).trans
      (Homeomorph.addRight b)).toMeasurableEquiv.measurableEmbedding
  have hT_map_H : Measure.map T (hausdorffEuc (N - 1)) =
      ENNReal.ofReal ((s ^ (N - 1))⁻¹) • hausdorffEuc (N - 1) := by
    have hN1 : N - 1 ≠ 0 := by omega
    ext A hA
    rw [Measure.map_apply hT_emb.measurable hA, smul_apply, smul_eq_mul]
    have hpre_eq : A = T '' (T ⁻¹' A) := (Set.image_preimage_eq A (by
      intro y; exact ⟨Q.symm (s⁻¹ • (y - b)), by dsimp only [T]; simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hs)]⟩)).symm
    have hscale : hausdorffEuc (N - 1) (T '' (T ⁻¹' A)) =
        ENNReal.ofReal (s ^ (N - 1)) * hausdorffEuc (N - 1) (T ⁻¹' A) := by
      let s_nn : ℝ≥0 := ⟨s, le_of_lt hs⟩
      let sinv_nn : ℝ≥0 := ⟨s⁻¹, inv_nonneg.mpr (le_of_lt hs)⟩
      have hlip1 : LipschitzWith s_nn T :=
        LipschitzWith.of_dist_le_mul fun a b' => by change dist (T a) (T b') ≤ s * dist a b'; rw [hT_dist]
      let Tinv : Euc N → Euc N := fun y => Q.symm (s⁻¹ • (y - b))
      have hlip2 : LipschitzWith sinv_nn Tinv :=
        LipschitzWith.of_dist_le_mul fun a b' => by
          change dist (Tinv a) (Tinv b') ≤ s⁻¹ * dist a b'
          rw [dist_eq_norm, dist_eq_norm]
          dsimp only [Tinv]; rw [← map_sub, Q.symm.norm_map, ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hs)]
          exact le_of_eq (by congr 2; abel)
      have hle1 : μH[((N - 1 : ℕ) : ℝ)] (T '' (T ⁻¹' A)) ≤
          ENNReal.ofReal (s ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] (T ⁻¹' A) := by
        have h1 := hlip1.hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1)) (T ⁻¹' A)
        have hc : (s_nn : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) = ENNReal.ofReal (s ^ (N - 1)) := by
          rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (le_of_lt hs)]
          congr 1; exact ENNReal.ofReal_coe_nnreal.symm
        rwa [hc] at h1
      have hle2 : μH[((N - 1 : ℕ) : ℝ)] (T ⁻¹' A) ≤
          ENNReal.ofReal ((s ^ (N - 1))⁻¹) * μH[((N - 1 : ℕ) : ℝ)] (T '' (T ⁻¹' A)) := by
        have him : T ⁻¹' A = Tinv '' (T '' (T ⁻¹' A)) := by
          ext w; simp only [mem_image, Tinv, T]
          exact ⟨fun hw => ⟨s • Q w + b, ⟨w, hw, rfl⟩, by simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hs)]⟩,
            by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs)] using hw⟩
        conv_lhs => rw [him]
        have h1 := hlip2.hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1)) (T '' (T ⁻¹' A))
        have hc : (sinv_nn : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) =
            ENNReal.ofReal ((s ^ (N - 1))⁻¹) := by
          rw [ENNReal.rpow_natCast, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt hs))]
          congr 1; exact ENNReal.ofReal_coe_nnreal.symm
        rwa [hc] at h1
      have hge1 : ENNReal.ofReal (s ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] (T ⁻¹' A) ≤
          μH[((N - 1 : ℕ) : ℝ)] (T '' (T ⁻¹' A)) := by
        have h1 := mul_le_mul_of_nonneg_left hle2 (a := ENNReal.ofReal (s ^ (N - 1))) zero_le
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hs) _),
          mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs)), ENNReal.ofReal_one, one_mul] at h1
        exact h1
      have heq_μ := le_antisymm hle1 hge1
      unfold hausdorffEuc; simp only [hN1, ↓reduceIte, smul_apply, smul_eq_mul]
      rw [heq_μ]; ring
    conv_rhs => rw [hpre_eq]
    rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (le_of_lt hs) _)),
      inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hs)), ENNReal.ofReal_one, one_mul]
  have htilt_eq : ∀ x r ν, 0 < r → tiltExcess (T '' E) (T x) (s * r) (Q ν) = tiltExcess E x r ν := fun x r ν hr => by
    unfold tiltExcess
    rw [hred, ← hT_ball x r, ← Set.image_inter hT_inj]
    have hmp_s : MeasurePreserving T (ENNReal.ofReal (s ^ (N - 1)) • hausdorffEuc (N - 1)) (hausdorffEuc (N - 1)) := by
      refine ⟨hT_emb.measurable, ?_⟩
      ext A hA
      rw [Measure.map_apply hT_emb.measurable hA, smul_apply, smul_eq_mul,
        ← Measure.map_apply hT_emb.measurable hA, hT_map_H, smul_apply, smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hs) _),
        mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs)), ENNReal.ofReal_one, one_mul]
    rw [hmp_s.setIntegral_image_emb hT_emb]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hs) _), smul_eq_mul]
    have hcongr : (∫ y in reducedBoundary E ∩ Metric.ball x r,
          ‖innerUnitNormal (T '' E) (T y) - Q ν‖ ^ 2 ∂hausdorffEuc (N - 1)) =
        ∫ y in reducedBoundary E ∩ Metric.ball x r, ‖innerUnitNormal E y - ν‖ ^ 2 ∂hausdorffEuc (N - 1) := by
      have hall : ∀ y : Euc N, innerUnitNormal (T '' E) (T y) = Q (innerUnitNormal E y) := fun y => by
        by_cases hy : y ∈ reducedBoundary E
        · exact hnorm_T y hy
        · have hTy : T y ∉ reducedBoundary (T '' E) := by
            rw [hred]; rintro ⟨w, hw, heq⟩; exact hy (hT_inj heq ▸ hw)
          have h1 : innerUnitNormal E y = 0 := by unfold innerUnitNormal; split_ifs with h; exact absurd h hy; rfl
          have h2 : innerUnitNormal (T '' E) (T y) = 0 := by unfold innerUnitNormal; split_ifs with h; exact absurd h hTy; rfl
          rw [h1, h2, map_zero]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [hall y, ← map_sub, Q.norm_map]
    rw [hcongr]
    have hpow : (s * r) ^ (1 - (N : ℤ)) * s ^ (N - 1) = r ^ (1 - (N : ℤ)) := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow]
      field_simp [ne_of_gt (pow_pos hs (N - 1)), ne_of_gt (pow_pos hr (N - 1))]
    calc (s * r) ^ (1 - (N : ℤ)) * (1 / 2) * (s ^ (N - 1) *
            ∫ y in reducedBoundary E ∩ Metric.ball x r, ‖innerUnitNormal E y - ν‖ ^ 2 ∂hausdorffEuc (N - 1))
        = ((s * r) ^ (1 - (N : ℤ)) * s ^ (N - 1)) * (1 / 2) *
            ∫ y in reducedBoundary E ∩ Metric.ball x r, ‖innerUnitNormal E y - ν‖ ^ 2 ∂hausdorffEuc (N - 1) := by ring
      _ = r ^ (1 - (N : ℤ)) * (1 / 2) *
            ∫ y in reducedBoundary E ∩ Metric.ball x r, ‖innerUnitNormal E y - ν‖ ^ 2 ∂hausdorffEuc (N - 1) := by rw [hpow]
  refine ⟨hhas, hred, htilt_eq, fun x r hr => ?_⟩
  unfold minTiltExcess; congr 1
  ext t; simp only [mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Q.symm u, by rwa [Q.symm.norm_map], by rw [← htilt_eq x r (Q.symm u) hr, LinearIsometryEquiv.apply_symm_apply]⟩
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨Q ν, by rwa [Q.norm_map], htilt_eq x r ν hr⟩

/-- `innerUnitNormal E` is `AEStronglyMeasurable` on `reducedBoundary E ∩ U` (whenever `reducedBoundary E ∩ U`
agrees up to `H^{N-1}`-null with a Borel set `K ∩ U` of finite `H^{N-1}`-measure):
on `reducedBoundary E`, `innerUnitNormal E x` is the pointwise limit of the continuous first-moment
averages `x ↦ (c_N r^{N+1})⁻¹ • ∫_{E ∩ B(x, r)} (y - x) dy` as `r = 1 / (k + 1) → 0`. -/
private lemma innerUnitNormal_aestronglyMeasurable {N : ℕ} (hN : 2 ≤ N)
    (E K U : Set (Euc N)) (hE_meas : MeasurableSet E) (hKU_meas : MeasurableSet (K ∩ U))
    (hsub : reducedBoundary E ∩ U ⊆ K ∩ U)
    (hnull : hausdorffEuc (N - 1) ((K ∩ U) \ (reducedBoundary E ∩ U)) = 0) :
    AEStronglyMeasurable (innerUnitNormal E)
      ((hausdorffEuc (N - 1)).restrict (reducedBoundary E ∩ U)) := by
  -- First show (hausdorffEuc (N - 1)).restrict (reducedBoundary E ∩ U) = (hausdorffEuc (N - 1)).restrict (K ∩ U)
  have hrestrict_eq : (hausdorffEuc (N - 1)).restrict (reducedBoundary E ∩ U) =
      (hausdorffEuc (N - 1)).restrict (K ∩ U) := by
    refine Measure.restrict_congr_set ?_
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; exact measure_empty, hnull⟩
  rw [hrestrict_eq]
  -- Define c_N := ∫_{B_1 ∩ {w_N > 0}} w_N dw > 0
  let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  let Hpos : Set (Euc N) := Metric.ball (0 : Euc N) 1 ∩ { w : Euc N | 0 < lastCoord hN w }
  let cN : ℝ := ∫ w in Hpos, lastCoord hN w
  have hcN_pos : 0 < cN := by
    have hball_in : Metric.ball ((1 / 2 : ℝ) • eN) (1 / 4) ⊆ Hpos := fun w hw => by
      have hwd : ‖w - (1 / 2 : ℝ) • eN‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have heN : ‖eN‖ = 1 := by simp [eN]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖(1 / 2 : ℝ) • eN‖ = 1 / 2 := by rw [norm_smul, Real.norm_eq_abs, heN]; norm_num
        have htri : ‖w‖ ≤ ‖w - (1 / 2 : ℝ) • eN‖ + ‖(1 / 2 : ℝ) • eN‖ := by
          have hre : w = (w - (1 / 2 : ℝ) • eN) + (1 / 2 : ℝ) • eN := by abel
          conv_lhs => rw [hre]
          exact norm_add_le _ _
        linarith
      · change 0 < lastCoord hN w
        have h2 : |lastCoord hN w - 1 / 2| < 1 / 4 := by
          have h3 : ‖(w - (1 / 2 : ℝ) • eN) ⟨N - 1, by omega⟩‖ ≤ ‖w - (1 / 2 : ℝ) • eN‖ :=
            PiLp.norm_apply_le _ _
          simpa [lastCoord, eN, Real.norm_eq_abs] using lt_of_le_of_lt h3 hwd
        linarith [(abs_lt.mp h2).1]
    have hHpos_meas : MeasurableSet Hpos :=
      measurableSet_ball.inter (measurableSet_lt measurable_const (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous.measurable)
    have hint_H : IntegrableOn (fun w : Euc N => lastCoord hN w) Hpos volume :=
      ((EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set (inter_subset_left.trans Metric.ball_subset_closedBall)
    have hge1 : (∫ w in Metric.ball ((1 / 2 : ℝ) • eN) (1 / 4), lastCoord hN w) ≤ cN :=
      setIntegral_mono_set hint_H
        ((ae_restrict_iff' hHpos_meas).mpr (ae_of_all _ fun w hw => le_of_lt hw.2))
        (Eventually.of_forall hball_in)
    have hge2 : (1 / 4 : ℝ) * (volume (Metric.ball ((1 / 2 : ℝ) • eN) (1 / 4))).toReal ≤
        ∫ w in Metric.ball ((1 / 2 : ℝ) • eN) (1 / 4), lastCoord hN w := by
      have h1 : (∫ _ in Metric.ball ((1 / 2 : ℝ) • eN) (1 / 4), (1 / 4 : ℝ)) ≤
          ∫ w in Metric.ball ((1 / 2 : ℝ) • eN) (1 / 4), lastCoord hN w :=
        setIntegral_mono_on (integrableOn_const (ne_of_lt measure_ball_lt_top))
          (hint_H.mono_set hball_in) measurableSet_ball fun w hw => by
            have hwd : ‖w - (1 / 2 : ℝ) • eN‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have h2 : |lastCoord hN w - 1 / 2| < 1 / 4 := by
              have h3 : ‖(w - (1 / 2 : ℝ) • eN) ⟨N - 1, by omega⟩‖ ≤ ‖w - (1 / 2 : ℝ) • eN‖ :=
                PiLp.norm_apply_le _ _
              simpa [lastCoord, eN, Real.norm_eq_abs] using lt_of_le_of_lt h3 hwd
            linarith [(abs_lt.mp h2).1]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1; linarith
    have hvol_pos : 0 < (volume (Metric.ball ((1 / 2 : ℝ) • eN) (1 / 4))).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume _ (by norm_num))) (ne_of_lt measure_ball_lt_top)
    nlinarith
  -- For any unit normal ν, ∫_{B_1 ∩ {⟪w, ν⟫ > 0}} w dw = cN • ν!
  have hhalf_moment : ∀ ν : Euc N, ‖ν‖ = 1 →
      (∫ w in Metric.ball (0 : Euc N) 1 ∩ { w | 0 < inner ℝ w ν }, w) = cN • ν := by
    intro ν hν
    obtain ⟨Q, hQν⟩ := exists_rot_to_eN hN ν hν
    have hQ_im : Q.symm '' Hpos = Metric.ball (0 : Euc N) 1 ∩ { w | 0 < inner ℝ w ν } := by
      ext w; simp only [mem_image, Hpos, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
      constructor
      · rintro ⟨z, ⟨hz1, hzp⟩, rfl⟩
        refine ⟨by rwa [Q.symm.norm_map], ?_⟩
        rw [← Q.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hQν]
        simpa [lastCoord, eN, EuclideanSpace.inner_single_right] using hzp
      · rintro ⟨hw1, hwp⟩
        refine ⟨Q w, ⟨by rwa [Q.norm_map], ?_⟩, by simp⟩
        rw [← Q.inner_map_map, hQν] at hwp
        simpa [lastCoord, eN, EuclideanSpace.inner_single_right] using hwp
    have hQ_int : (∫ w in Metric.ball (0 : Euc N) 1 ∩ { w | 0 < inner ℝ w ν }, w) = Q.symm (∫ z in Hpos, z) := by
      rw [← hQ_im, Q.symm.measurePreserving.setIntegral_image_emb
        Q.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
      have hint_id : IntegrableOn (fun z : Euc N => z) Hpos volume :=
        (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
          (inter_subset_left.trans Metric.ball_subset_closedBall)
      exact Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint_id
    -- On Hpos, reflection of coordinate i < N - 1 negates z_i while fixing Hpos, so ∫_{Hpos} z = cN • eN!
    have hH_vec : (∫ z in Hpos, z) = cN • eN := by
      have hint_id : IntegrableOn (fun z : Euc N => z) Hpos volume :=
        (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
          (inter_subset_left.trans Metric.ball_subset_closedBall)
      ext i
      have hproj : (∫ z in Hpos, z) i = ∫ z in Hpos, z i := by
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).integral_comp_comm hint_id
        exact h1.symm
      rw [hproj]
      by_cases hi : i = ⟨N - 1, by omega⟩
      · subst hi; simp [cN, lastCoord, eN]
      · have heNi : eN i = 0 := by
          simp [eN, EuclideanSpace.single, hi]
        rw [PiLp.smul_apply, smul_eq_mul, heNi, mul_zero]
        -- Reflect coordinate i: preserves Hpos and volume, negates z i!
        let refl_i : Euc N ≃ₗᵢ[ℝ] Euc N := LinearIsometryEquiv.mk
          { toFun := fun z => (EuclideanSpace.equiv (Fin N) ℝ).symm fun j => if j = i then -z j else z j
            map_add' := fun a b => by ext j; dsimp only [PiLp.add_apply, euc_equiv_symm_apply]; split_ifs <;> ring
            map_smul' := fun r a => by ext j; dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, euc_equiv_symm_apply]; split_ifs <;> ring
            invFun := fun z => (EuclideanSpace.equiv (Fin N) ℝ).symm fun j => if j = i then -z j else z j
            left_inv := fun z => by ext j; dsimp only [euc_equiv_symm_apply]; split_ifs <;> ring
            right_inv := fun z => by ext j; dsimp only [euc_equiv_symm_apply]; split_ifs <;> ring }
          (fun z => by
            let z' : Euc N := (EuclideanSpace.equiv (Fin N) ℝ).symm fun j => if j = i then -z j else z j
            change ‖z'‖ = ‖z‖
            have hsq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 := by
              simp only [z', EuclideanSpace.norm_sq_eq, euc_equiv_symm_apply]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg z, norm_nonneg z'])
        have hrim : refl_i '' Hpos = Hpos := by
          ext w; simp only [mem_image, Hpos, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
          constructor
          · rintro ⟨z, ⟨hz1, hzp⟩, rfl⟩
            refine ⟨by rwa [refl_i.norm_map], ?_⟩
            have hne : (⟨N - 1, by omega⟩ : Fin N) ≠ i := fun h => hi h.symm
            simpa [lastCoord, refl_i, hne] using hzp
          · rintro ⟨hw1, hwp⟩
            refine ⟨refl_i w, ⟨by rwa [refl_i.norm_map], ?_⟩, ?_⟩
            · have hne : (⟨N - 1, by omega⟩ : Fin N) ≠ i := fun h => hi h.symm
              simpa [lastCoord, refl_i, hne] using hwp
            · ext j
              change ((EuclideanSpace.equiv (Fin N) ℝ).symm fun m => if m = i then -(refl_i w) m else (refl_i w) m) j = w j
              rw [euc_equiv_symm_apply]
              have hpt : ∀ m, (refl_i w) m = if m = i then -w m else w m := fun _ => rfl
              rw [hpt]; split_ifs <;> ring
        have heq_neg : (∫ z in Hpos, z i) = -(∫ z in Hpos, z i) := by
          conv_lhs => rw [← hrim]
          rw [refl_i.measurePreserving.setIntegral_image_emb
            refl_i.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
          have hpt : ∀ z : Euc N, (refl_i z) i = -(z i) := fun z => by simp [refl_i]
          simp_rw [hpt, integral_neg]
        linarith
    rw [hQ_int, hH_vec, map_smul]; dsimp only [eN]; rw [← hQν, LinearIsometryEquiv.symm_apply_apply]
  -- Define continuous sequence F_k(x) := (cN * (1/(k+1))^{N+1})⁻¹ • ∫_{E ∩ B(x, 1/(k+1))} (y - x) dy
  let rk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let F : ℕ → Euc N → Euc N := fun k x =>
    (cN * (rk k) ^ (N + 1))⁻¹ • ∫ y in E ∩ Metric.ball x (rk k), (y - x)
  have hF_cont : ∀ k, Continuous (F k) := fun k => by
    refine (continuous_const_smul ((cN * (rk k) ^ (N + 1))⁻¹)).comp ?_
    rw [continuous_iff_continuousAt]
    intro x₀
    have hrk : 0 < rk k := by dsimp only [rk]; positivity
    -- Rewrite ∫_{E ∩ B(x, rk k)} (y - x) dy = ∫ y, (E ∩ B(x, rk k)).indicator (fun y => y - x) y
    have hrew : (fun x : Euc N => ∫ y in E ∩ Metric.ball x (rk k), (y - x)) =
        fun x => ∫ y, (E ∩ Metric.ball x (rk k)).indicator (fun y => y - x) y :=
      funext fun x => (integral_indicator (hE_meas.inter measurableSet_ball)).symm
    rw [hrew]
    refine continuousAt_of_dominated (bound := (Metric.ball x₀ (rk k + 1)).indicator (fun _ => rk k)) ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x _ =>
        ((continuous_id.sub continuous_const).aestronglyMeasurable).indicator (hE_meas.inter measurableSet_ball)
    · exact Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx => ae_of_all _ fun y => by
        by_cases hy : y ∈ E ∩ Metric.ball x (rk k)
        · have hyB : y ∈ Metric.ball x₀ (rk k + 1) := by
            rw [Metric.mem_ball] at hx ⊢
            have : dist y x < rk k := Metric.mem_ball.mp hy.2
            linarith [dist_triangle y x x₀]
          simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hyB]
          exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy.2)
        · simp only [Set.indicator_of_notMem hy, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => le_of_lt hrk) y
    · exact (integrableOn_const (ne_of_lt measure_ball_lt_top)).integrable_indicator measurableSet_ball
    · have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      have hsph0 : volume (Metric.sphere x₀ (rk k)) = 0 := Measure.addHaar_sphere volume x₀ (rk k)
      have hnot_sph : ∀ᵐ y ∂volume, y ∉ Metric.sphere x₀ (rk k) := by
        have heq : { y : Euc N | ¬ y ∉ Metric.sphere x₀ (rk k) } = Metric.sphere x₀ (rk k) := by ext y; simp
        rw [ae_iff, heq]; exact hsph0
      filter_upwards [hnot_sph] with y hy_sph
      by_cases hyE : y ∈ E
      · by_cases hyB : y ∈ Metric.ball x₀ (rk k)
        · have hpos : 0 < rk k - dist y x₀ := sub_pos.mpr (Metric.mem_ball.mp hyB)
          have hcont_sub : Continuous (fun x : Euc N => y - x) := continuous_const.sub continuous_id
          refine hcont_sub.continuousAt.congr ?_
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hpos) fun x hx => ?_
          have hyx : y ∈ E ∩ Metric.ball x (rk k) := ⟨hyE, by
            rw [Metric.mem_ball]; linarith [dist_triangle y x₀ x, dist_comm x x₀, Metric.mem_ball.mp hx]⟩
          simp [hyx]
        · have hgt : rk k < dist y x₀ := lt_of_le_of_ne (not_lt.mp hyB) (fun heq => hy_sph heq.symm)
          have hcont0 : ContinuousAt (fun _ : Euc N => (0 : Euc N)) x₀ := continuousAt_const
          refine hcont0.congr ?_
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ (sub_pos.mpr hgt)) fun x hx => ?_
          have hnot : y ∉ E ∩ Metric.ball x (rk k) := fun h => by
            have := dist_triangle y x x₀; linarith [Metric.mem_ball.mp h.2, Metric.mem_ball.mp hx]
          simp [hnot]
      · have hcont0 : ContinuousAt (fun _ : Euc N => (0 : Euc N)) x₀ := continuousAt_const
        refine hcont0.congr (Eventually.of_forall fun x => ?_)
        simp [hyE]
  -- Pointwise convergence F k x → innerUnitNormal E x for every x ∈ reducedBoundary E!
  have hF_lim : ∀ x ∈ reducedBoundary E, Tendsto (fun k => F k x) atTop (𝓝 (innerUnitNormal E x)) := by
    intro x hx
    have hhas : HasInnerUnitNormal E x (innerUnitNormal E x) := by
      unfold innerUnitNormal; split_ifs with h
      · exact Classical.choose_spec h
      · exact absurd hx h
    set ν := innerUnitNormal E x
    have hν : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hhas.1
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hV1_pos : 0 < (volume (Metric.ball (0 : Euc N) 1)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)) (ne_of_lt measure_ball_lt_top)
    have hdens_ev := (Metric.tendsto_nhds.mp hhas.2) (ε * cN / (volume (Metric.ball (0 : Euc N) 1)).toReal)
      (div_pos (mul_pos hε hcN_pos) hV1_pos)
    have hrk_lim : Tendsto rk atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun k => one_div_pos.mpr (by positivity))
    filter_upwards [hrk_lim.eventually hdens_ev] with k hk
    set r := rk k
    have hr : 0 < r := one_div_pos.mpr (by positivity)
    set H_x : Set (Euc N) := Metric.ball x r ∩ { y | 0 < inner ℝ (y - x) ν }
    -- ∫_{H_x} (y - x) = r^{N+1} • (cN • ν)
    have hHx_int : (∫ y in H_x, (y - x)) = (cN * r ^ (N + 1)) • ν := by
      let T : Euc N → Euc N := fun w => x + r • w
      have hT_im : T '' (Metric.ball (0 : Euc N) 1 ∩ { w | 0 < inner ℝ w ν }) = H_x := by
        ext y; simp only [mem_image, T, H_x, mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero, mem_ofPred_eq]
        constructor
        · rintro ⟨w, ⟨hw1, hwp⟩, rfl⟩
          refine ⟨by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]; nlinarith,
            by rw [add_sub_cancel_left, real_inner_smul_left]; exact mul_pos hr hwp⟩
        · rintro ⟨hyB, hyp⟩
          refine ⟨r⁻¹ • (y - x), ⟨?_, ?_⟩, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
            calc r⁻¹ * ‖y - x‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hyB (inv_pos.mpr hr)
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hr)
          · rw [real_inner_smul_left]; exact mul_pos (inv_pos.mpr hr) hyp
          · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]; abel
      have hT_emb : MeasurableEmbedding T :=
        ((Homeomorph.smulOfNeZero r (ne_of_gt hr)).trans (Homeomorph.addLeft x)).toMeasurableEquiv.measurableEmbedding
      have hmp_r : MeasurePreserving T (ENNReal.ofReal (r ^ N) • volume) volume := by
        refine ⟨hT_emb.measurable, ?_⟩
        ext A hA
        rw [Measure.map_apply hT_emb.measurable hA, smul_apply, smul_eq_mul]
        have h1 : A = T '' (T ⁻¹' A) := (Set.image_preimage_eq A (fun y =>
          ⟨r⁻¹ • (y - x), by dsimp only [T]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]; abel⟩)).symm
        have h2 : T '' (T ⁻¹' A) = (fun z => x + z) '' ((fun w => r • w) '' (T ⁻¹' A)) := by
          ext y; simp only [mem_image, T]
          exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨r • a, ⟨a, ha, rfl⟩, rfl⟩,
            by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩⟩
        conv_rhs => rw [h1, h2]
        rw [volume_image_add_left, volume_image_smul, abs_of_pos hr]
      rw [← hT_im, hmp_r.setIntegral_image_emb hT_emb, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]
      have hsub_T : (∫ w in Metric.ball (0 : Euc N) 1 ∩ { w | 0 < inner ℝ w ν }, (T w - x)) =
          r • ∫ w in Metric.ball (0 : Euc N) 1 ∩ { w | 0 < inner ℝ w ν }, w := by
        simp only [T, add_sub_cancel_left]; exact integral_smul r _
      rw [hsub_T, hhalf_moment ν hν, smul_smul, smul_smul]
      congr 1; rw [pow_succ]; ring
    -- Bound ‖F k x - ν‖ ≤ (cN * r^{N+1})⁻¹ * r * vol(symmDiff E {0 < ⟪y-x, ν⟫} ∩ B(x, r))
    have hdiff_int : (∫ y in E ∩ Metric.ball x r, (y - x)) - (∫ y in H_x, (y - x)) =
        ∫ y, ((E ∩ Metric.ball x r).indicator (fun y => y - x) y - H_x.indicator (fun y => y - x) y) := by
      have hHx_meas : MeasurableSet H_x :=
        measurableSet_ball.inter (measurableSet_lt measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable)
      have hi1 : Integrable ((E ∩ Metric.ball x r).indicator (fun y => y - x)) volume :=
        ((continuous_id.sub continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall x r) |>.mono_set (inter_subset_right.trans Metric.ball_subset_closedBall)).integrable_indicator
          (hE_meas.inter measurableSet_ball)
      have hi2 : Integrable (H_x.indicator (fun y => y - x)) volume :=
        ((continuous_id.sub continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall x r) |>.mono_set (inter_subset_left.trans Metric.ball_subset_closedBall)).integrable_indicator hHx_meas
      rw [← integral_indicator (hE_meas.inter measurableSet_ball), ← integral_indicator hHx_meas, integral_sub hi1 hi2]
    have hnorm_diff : ‖(∫ y in E ∩ Metric.ball x r, (y - x)) - (∫ y in H_x, (y - x))‖ ≤
        r * (volume (symmDiff E { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal := by
      rw [hdiff_int]
      set S_diff := symmDiff E { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r
      have hS_meas : MeasurableSet S_diff :=
        (hE_meas.symmDiff (measurableSet_lt measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable)).inter
          measurableSet_ball
      have h1 : ‖∫ y, ((E ∩ Metric.ball x r).indicator (fun y => y - x) y - H_x.indicator (fun y => y - x) y)‖ ≤
          ∫ y, ‖(E ∩ Metric.ball x r).indicator (fun y => y - x) y - H_x.indicator (fun y => y - x) y‖ :=
        norm_integral_le_integral_norm _
      have h2 : (∫ y, ‖(E ∩ Metric.ball x r).indicator (fun y => y - x) y - H_x.indicator (fun y => y - x) y‖) ≤
          ∫ y, S_diff.indicator (fun _ => r) y := by
        refine integral_mono ?_ ((integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
            measure_ball_lt_top))).integrable_indicator hS_meas) fun y => ?_
        · have hHx_meas : MeasurableSet H_x :=
            measurableSet_ball.inter (measurableSet_lt measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable)
          have hi1 : Integrable ((E ∩ Metric.ball x r).indicator (fun y => y - x)) volume :=
            ((continuous_id.sub continuous_const).continuousOn.integrableOn_compact
              (isCompact_closedBall x r) |>.mono_set (inter_subset_right.trans Metric.ball_subset_closedBall)).integrable_indicator
              (hE_meas.inter measurableSet_ball)
          have hi2 : Integrable (H_x.indicator (fun y => y - x)) volume :=
            ((continuous_id.sub continuous_const).continuousOn.integrableOn_compact
              (isCompact_closedBall x r) |>.mono_set (inter_subset_left.trans Metric.ball_subset_closedBall)).integrable_indicator hHx_meas
          exact (hi1.sub hi2).norm
        · by_cases hyB : y ∈ Metric.ball x r
          · have hyn : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
            by_cases hyE : y ∈ E <;> by_cases hyp : 0 < inner ℝ (y - x) ν
            · simp [H_x, hyB, hyE, hyp, Set.indicator_nonneg (fun _ _ => le_of_lt hr)]
            · have hyS : y ∈ S_diff := ⟨Or.inl ⟨hyE, hyp⟩, hyB⟩
              simp [H_x, hyB, hyE, hyp, hyS, le_of_lt hyn]
            · have hyS : y ∈ S_diff := ⟨Or.inr ⟨hyp, hyE⟩, hyB⟩
              have hnot1 : y ∉ E ∩ Metric.ball x r := fun h => hyE h.1
              have hmem2 : y ∈ H_x := ⟨hyB, hyp⟩
              rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2, Set.indicator_of_mem hyS, zero_sub, norm_neg]
              exact le_of_lt hyn
            · simp [H_x, hyB, hyE, hyp, Set.indicator_nonneg (fun _ _ => le_of_lt hr)]
          · simp [H_x, hyB, Set.indicator_nonneg (fun _ _ => le_of_lt hr)]
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, Measure.real_def] at h2
      linarith [h1, h2]
    have hF_sub : F k x - ν = (cN * r ^ (N + 1))⁻¹ •
        ((∫ y in E ∩ Metric.ball x r, (y - x)) - (∫ y in H_x, (y - x))) := by
      dsimp only [F]; rw [hHx_int, smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [dist_eq_norm, hF_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hvol_ball : (volume (Metric.ball x r)).toReal = r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
      rw [Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        finrank_euclideanSpace_fin]
    have hk_lt : (volume (symmDiff E { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal /
        (volume (Metric.ball x r)).toReal < ε * cN / (volume (Metric.ball (0 : Euc N) 1)).toReal := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hk
      exact hk
    have hvol_lt : (volume (symmDiff E { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal <
        r ^ N * (ε * cN) := by
      rw [hvol_ball, div_lt_div_iff₀ (mul_pos (pow_pos hr N) hV1_pos) hV1_pos] at hk_lt
      nlinarith
    calc (cN * r ^ (N + 1))⁻¹ * ‖(∫ y in E ∩ Metric.ball x r, (y - x)) - (∫ y in H_x, (y - x))‖
        ≤ (cN * r ^ (N + 1))⁻¹ * (r * (volume (symmDiff E { y | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal) :=
          mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
      _ < (cN * r ^ (N + 1))⁻¹ * (r * (r ^ N * (ε * cN))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hvol_lt hr) (by positivity)
      _ = ε := by rw [pow_succ]; field_simp [ne_of_gt hcN_pos, ne_of_gt hr]
  -- Conclude AEStronglyMeasurable via aestronglyMeasurable_of_tendsto_ae!
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hF_cont k).aestronglyMeasurable) ?_
  have hae_red : ∀ᵐ x ∂((hausdorffEuc (N - 1)).restrict (K ∩ U)), x ∈ reducedBoundary E := by
    rw [ae_restrict_iff' hKU_meas]
    have hzero : hausdorffEuc (N - 1) { x | ¬ (x ∈ K ∩ U → x ∈ reducedBoundary E) } = 0 := by
      refine measure_mono_null (fun x hx => ?_) hnull
      simp only [mem_ofPred_eq, not_imp] at hx
      exact ⟨hx.1, fun h => hx.2 h.1⟩
    rw [ae_iff]; exact hzero
  filter_upwards [hae_red] with x hx
  exact hF_lim x hx

set_option maxHeartbeats 1600000 in
/-- **Step 2 (Part A — Initial Excess, GNR22 Tilt Decay, and Hölder Unit Normal)** on `B_1`:
Produces a `C^{0, α/2}` limit unit normal field `ν_lim` on `K̃ ∩ B(0, 1/4)` with
`‖ν_lim x - eN‖ ≤ 1 / 20` and `tiltExcess Ω̃⁺ x r (ν_lim x) ≤ C_7 * ε₁ * r^α`. -/
theorem step2_tilt_excess_holder_normal {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) (α C_2 : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hC_2 : 1 ≤ C_2) :
    ∃ (ε_a C_7 C_9 : ℝ), 0 < ε_a ∧ ε_a ≤ 1 / 32 ∧ 1 ≤ C_7 ∧ 1 ≤ C_9 ∧
      ∀ (K_t Ωp_t Ωm_t : Set (Euc N)) (ε₁ : ℝ),
        0 < ε₁ → ε₁ ≤ ε_a →
        IsRelClosedIn K_t (Metric.ball (0 : Euc N) 1) → (0 : Euc N) ∈ K_t →
        IsOpen Ωp_t → IsOpen Ωm_t → Disjoint Ωp_t Ωm_t →
        Metric.ball (0 : Euc N) 1 \ K_t = (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 →
        (∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball (0 : Euc N) 1 →
          perimeter Ωp_t V = hausdorffEuc (N - 1) (K_t ∩ V)) →
        hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) 1) < ⊤ →
        hausdorffEuc (N - 1) ((K_t \ reducedBoundary Ωp_t) ∩ Metric.ball (0 : Euc N) 1) = 0 →
        (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (3 / 4), ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball (0 : Euc N) 1 →
          ext.C_Ahlf⁻¹ * r ^ (N - 1) ≤ (hausdorffEuc (N - 1) (K_t ∩ Metric.ball x r)).toReal ∧
          (hausdorffEuc (N - 1) (K_t ∩ Metric.ball x r)).toReal ≤ ext.C_Ahlf * r ^ (N - 1)) →
        (∀ y ∈ Metric.ball (0 : Euc N) 1, 2 * ε₁ < lastCoord hN y → y ∈ Ωp_t) →
        (∀ y ∈ Metric.ball (0 : Euc N) 1, lastCoord hN y < -(2 * ε₁) → y ∈ Ωm_t) →
        (∀ (z : Euc N) (r : ℝ), 0 < r → Metric.ball z r ⊆ Metric.ball (0 : Euc N) 1 →
          ∀ F : Set (Euc N), MeasurableSet F → closure (symmDiff F Ωp_t) ⊆ Metric.ball z r →
          perimeter Ωp_t (Metric.ball z r) ≤
            perimeter F (Metric.ball z r) + ENNReal.ofReal (C_2 * ε₁ * r ^ (((N - 1 : ℕ) : ℝ) + α))) →
        ∃ ν_lim : Euc N → Euc N,
          (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
            ‖ν_lim x‖ = 1 ∧ ‖ν_lim x - EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)‖ ≤ 1 / 20 ∧
            ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → tiltExcess Ωp_t x r (ν_lim x) ≤ C_7 * ε₁ * r ^ α) ∧
          (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
            ‖ν_lim x - ν_lim y‖ ≤ C_9 * Real.sqrt ε₁ * (dist x y) ^ (α / 2)) := by
  classical
  set eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  have heN_sph : eN ∈ Metric.sphere (0 : Euc N) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using heN_norm
  obtain ⟨C_col, hC_col, hcollar⟩ := equatorial_collar_hausdorff_le hN
  have hCgnr_pos : 0 < ext.C_gnr := by linarith [ext.hC_gnr]
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  have hCgg_pos : 0 < ext.C_gg := by linarith [ext.hC_gg]
  -- Choose θ_t ∈ (0, 1/4) so ext.C_gnr * θ_t^2 ≤ (1/2) * θ_t^α
  let θ_t : ℝ := min (1 / 8) ((2 * ext.C_gnr)⁻¹ ^ ((2 - α)⁻¹))
  have hθ_pos : 0 < θ_t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hθ_lt : θ_t < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθ_contr : ext.C_gnr * θ_t ^ 2 ≤ (1 / 2) * θ_t ^ α := by
    have hle : θ_t ≤ (2 * ext.C_gnr)⁻¹ ^ ((2 - α)⁻¹) := min_le_right _ _
    have hpow : θ_t ^ (2 - α) ≤ (2 * ext.C_gnr)⁻¹ := by
      calc θ_t ^ (2 - α) ≤ ((2 * ext.C_gnr)⁻¹ ^ ((2 - α)⁻¹)) ^ (2 - α) :=
            Real.rpow_le_rpow (le_of_lt hθ_pos) hle (by linarith)
        _ = (2 * ext.C_gnr)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have hsq : θ_t ^ 2 = θ_t ^ α * θ_t ^ (2 - α) := by
      rw [← Real.rpow_add hθ_pos, show α + (2 - α) = (2 : ℕ) by ring, Real.rpow_natCast]
    rw [hsq]
    calc ext.C_gnr * (θ_t ^ α * θ_t ^ (2 - α))
        = (ext.C_gnr * θ_t ^ (2 - α)) * θ_t ^ α := by ring
      _ ≤ (ext.C_gnr * (2 * ext.C_gnr)⁻¹) * θ_t ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (le_of_lt hCgnr_pos)) (Real.rpow_nonneg (le_of_lt hθ_pos) _)
      _ = (1 / 2) * θ_t ^ α := by field_simp [ne_of_gt hCgnr_pos]
  obtain ⟨ε_it, C_θ, hε_it_pos, hC_θ_ge1, hgnr⟩ := ext.gnr22_tilt_decay θ_t hθ_pos hθ_lt
  obtain ⟨C_3, hC3_eq⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (N - 1) * (C_col + C_2 + ext.C_gg) := ⟨_, rfl⟩
  have hC3_pos : 0 < C_3 := by rw [hC3_eq]; positivity
  obtain ⟨M_0, hM0_eq⟩ : ∃ x : ℝ, x = max 1 (max ((4 : ℝ) ^ α * (4 : ℝ) ^ (N - 1) * C_3) (2 * C_θ * (2 : ℝ) ^ α * C_2 * θ_t ^ (-α))) := ⟨_, rfl⟩
  have hM0_ge1 : 1 ≤ M_0 := by rw [hM0_eq]; exact le_max_left _ _
  have hM0_pos : 0 < M_0 := lt_of_lt_of_le zero_lt_one hM0_ge1
  obtain ⟨C_4, hC4_eq⟩ : ∃ x : ℝ, x = M_0 * θ_t ^ (-(N - 1 : ℝ) - α) := ⟨_, rfl⟩
  have hC4_ge1 : 1 ≤ C_4 := by
    have h1 : (1 : ℝ) ≤ θ_t ^ (-(N - 1 : ℝ) - α) := by
      rw [show (-(N - 1 : ℝ) - α) = -(((N - 1 : ℝ)) + α) by ring, Real.rpow_neg (le_of_lt hθ_pos)]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hθ_pos _)).mpr
        (Real.rpow_le_one (le_of_lt hθ_pos) (by linarith) (by
          have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith))
    rw [hC4_eq]; nlinarith
  have hC4_pos : 0 < C_4 := lt_of_lt_of_le zero_lt_one hC4_ge1
  obtain ⟨C_5, hC5_eq⟩ : ∃ x : ℝ, x = Real.sqrt (4 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * (2 * (C_4 + 1))) := ⟨_, rfl⟩
  have hC5_pos : 0 < C_5 := by rw [hC5_eq]; exact Real.sqrt_pos.mpr (by positivity)
  have h2α_lt : (1 / 2 : ℝ) ^ (α / 2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  obtain ⟨C_6, hC6_eq⟩ : ∃ x : ℝ, x = 2 * C_5 / (1 - (1 / 2 : ℝ) ^ (α / 2)) := ⟨_, rfl⟩
  have hC6_pos : 0 < C_6 := by rw [hC6_eq]; exact div_pos (by positivity) (sub_pos.mpr h2α_lt)
  obtain ⟨C_7, hC7_eq⟩ : ∃ x : ℝ, x = max 1 (2 * (C_4 + 1) + ext.C_Ahlf * C_6 ^ 2) := ⟨_, rfl⟩
  have hC7_ge1 : 1 ≤ C_7 := by rw [hC7_eq]; exact le_max_left _ _
  have hC7_ge_expr : 2 * (C_4 + 1) + ext.C_Ahlf * C_6 ^ 2 ≤ C_7 := by rw [hC7_eq]; exact le_max_right _ _
  have hC7_pos : 0 < C_7 := lt_of_lt_of_le zero_lt_one hC7_ge1
  obtain ⟨C_8, hC8_eq⟩ : ∃ x : ℝ, x = Real.sqrt (4 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * (C_3 + C_7)) := ⟨_, rfl⟩
  have hC8_nn : 0 ≤ C_8 := by rw [hC8_eq]; exact Real.sqrt_nonneg _
  obtain ⟨C_9, hC9_eq⟩ : ∃ x : ℝ, x = max 1 (max (2 * C_6 * (2 : ℝ) ^ (α / 2) +
      Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α))
    (2 * C_8 * (8 : ℝ) ^ (α / 2))) := ⟨_, rfl⟩
  have hC9_ge1 : 1 ≤ C_9 := by rw [hC9_eq]; exact le_max_left _ _
  obtain ⟨ε_a, hεa_eq⟩ : ∃ x : ℝ, x = min (1 / 32) (min (ε_it / (2 * (M_0 + (2 : ℝ) ^ α * C_2)))
    ((1 / (20 * (C_8 + 1))) ^ 2)) := ⟨_, rfl⟩
  have hε_a_pos : 0 < ε_a := by
    rw [hεa_eq]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_a_32 : ε_a ≤ 1 / 32 := by rw [hεa_eq]; exact min_le_left _ _
  have hε_a_it : ε_a ≤ ε_it / (2 * (M_0 + (2 : ℝ) ^ α * C_2)) := by
    rw [hεa_eq]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_a_c8 : ε_a ≤ (1 / (20 * (C_8 + 1))) ^ 2 := by
    rw [hεa_eq]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ε_a, C_7, C_9, hε_a_pos, hε_a_32, hC7_ge1, hC9_ge1, ?_⟩
  intro K_t Ωp_t Ωm_t ε₁ hε₁_pos hε₁_le hK_cl h0K hΩp_open hΩm_open hΩ_disj hΩ_cov
    hperim_eq hK_fin1 hK_red_null hAhlf hpos_in hneg_in ham
  have hε₁_32 : ε₁ ≤ 1 / 32 := le_trans hε₁_le hε_a_32
  have hΩp_fin1 : perimeter Ωp_t (Metric.ball (0 : Euc N) 1) < ⊤ := by
    rw [hperim_eq _ Metric.isOpen_ball subset_rfl]; exact hK_fin1
  -- Reduced boundary inside B(0, 1) is contained in K_t (since Ωp_t, Ωm_t are disjoint open sets covering B_1 \ K_t)
  have hred_sub_K : reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) 1 ⊆ K_t ∩ Metric.ball (0 : Euc N) 1 := by
    intro y ⟨⟨ν, hν1, hν2⟩, hy1⟩
    refine ⟨?_, hy1⟩
    by_contra hyNotK
    have hy_in : y ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
      rw [← hΩ_cov]; exact ⟨hy1, hyNotK⟩
    have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν1
    rcases hy_in.1 with hyΩp | hyΩm
    · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩp_open y hyΩp
      have hge : ∀ r : ℝ, 0 < r → r ≤ δ → (1 / 4 : ℝ) ^ N ≤
          (volume (symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r)).toReal /
            (volume (Metric.ball y r)).toReal := fun r hr hrδ => by
        have hsub : Metric.ball (y - (r / 2) • ν) (r / 4) ⊆
            symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r := fun w hw => by
          have hwd : ‖w - (y - (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hwB : w ∈ Metric.ball y r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hre : w - y = (w - (y - (r / 2) • ν)) - (r / 2) • ν := by abel
            have h1 : ‖(r / 2) • ν‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]
            calc ‖w - y‖ ≤ ‖w - (y - (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_sub_le _ _
              _ < r / 4 + r / 2 := by linarith
              _ < r := by linarith
          have hw_neg : inner ℝ (w - y) ν < 0 := by
            have hre : w - y = (w - (y - (r / 2) • ν)) - (r / 2) • ν := by abel
            rw [hre, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
            have h1 : |inner ℝ (w - (y - (r / 2) • ν)) ν| < r / 4 := by
              calc |inner ℝ (w - (y - (r / 2) • ν)) ν| ≤ ‖w - (y - (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
                _ < r / 4 := by rw [hν_norm, mul_one]; exact hwd
            linarith [(abs_lt.mp h1).2]
          exact ⟨Or.inl ⟨hBδ (Metric.ball_subset_ball hrδ hwB), by simpa using le_of_lt hw_neg⟩, hwB⟩
        have hvol_pos : 0 < (volume (Metric.ball y r)).toReal :=
          ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y hr)) (ne_of_lt measure_ball_lt_top)
        have hvol_sm : (volume (Metric.ball (y - (r / 2) • ν) (r / 4))).toReal =
            (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
          rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
            show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
        have h1 := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right) measure_ball_lt_top))
          (measure_mono hsub)
        rw [hvol_sm] at h1; exact (le_div_iff₀ hvol_pos).mpr h1
      obtain ⟨r, ⟨hlt, _, hrδ⟩, hr0⟩ := (((hν2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
        (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
      linarith [hge r hr0 hrδ]
    · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩm_open y hyΩm
      have hge : ∀ r : ℝ, 0 < r → r ≤ δ → (1 / 4 : ℝ) ^ N ≤
          (volume (symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r)).toReal /
            (volume (Metric.ball y r)).toReal := fun r hr hrδ => by
        have hsub : Metric.ball (y + (r / 2) • ν) (r / 4) ⊆
            symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r := fun w hw => by
          have hwd : ‖w - (y + (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hwB : w ∈ Metric.ball y r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hre : w - y = (w - (y + (r / 2) • ν)) + (r / 2) • ν := by abel
            have h1 : ‖(r / 2) • ν‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]
            calc ‖w - y‖ ≤ ‖w - (y + (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_add_le _ _
              _ < r / 4 + r / 2 := by linarith
              _ < r := by linarith
          have hw_pos : 0 < inner ℝ (w - y) ν := by
            have hre : w - y = (w - (y + (r / 2) • ν)) + (r / 2) • ν := by abel
            rw [hre, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
            have h1 : |inner ℝ (w - (y + (r / 2) • ν)) ν| < r / 4 := by
              calc |inner ℝ (w - (y + (r / 2) • ν)) ν| ≤ ‖w - (y + (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
                _ < r / 4 := by rw [hν_norm, mul_one]; exact hwd
            linarith [(abs_lt.mp h1).1]
          exact ⟨Or.inr ⟨hw_pos, Set.disjoint_right.mp hΩ_disj (hBδ (Metric.ball_subset_ball hrδ hwB))⟩, hwB⟩
        have hvol_pos : 0 < (volume (Metric.ball y r)).toReal :=
          ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y hr)) (ne_of_lt measure_ball_lt_top)
        have hvol_sm : (volume (Metric.ball (y + (r / 2) • ν) (r / 4))).toReal =
            (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
          rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
            show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
        have h1 := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right) measure_ball_lt_top))
          (measure_mono hsub)
        rw [hvol_sm] at h1; exact (le_div_iff₀ hvol_pos).mpr h1
      obtain ⟨r, ⟨hlt, _, hrδ⟩, hr0⟩ := (((hν2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
        (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
      linarith [hge r hr0 hrδ]
  -- Helper: measurability & integrability of innerUnitNormal Ωp_t on reducedBoundary Ωp_t ∩ U for any open U ⊆ B_1!
  have hnorm_aem : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      AEStronglyMeasurable (innerUnitNormal Ωp_t) ((hausdorffEuc (N - 1)).restrict (reducedBoundary Ωp_t ∩ U)) := by
    intro U hU hU1
    have hKU_meas : MeasurableSet (K_t ∩ U) := by
      obtain ⟨_, FK, hFK, hKF⟩ := hK_cl
      have : K_t ∩ U = FK ∩ U := by rw [hKF, inter_assoc, inter_eq_right.mpr hU1]
      rw [this]; exact hFK.measurableSet.inter hU.measurableSet
    have hsubU : reducedBoundary Ωp_t ∩ U ⊆ K_t ∩ U := fun y ⟨hyR, hyU⟩ => ⟨(hred_sub_K ⟨hyR, hU1 hyU⟩).1, hyU⟩
    have hnullU : hausdorffEuc (N - 1) ((K_t ∩ U) \ (reducedBoundary Ωp_t ∩ U)) = 0 := by
      have hsub_n : (K_t ∩ U) \ (reducedBoundary Ωp_t ∩ U) ⊆ (K_t \ reducedBoundary Ωp_t) ∩ Metric.ball (0 : Euc N) 1 :=
        fun y ⟨⟨hyK, hyU⟩, hyNot⟩ => ⟨⟨hyK, fun hyR => hyNot ⟨hyR, hyU⟩⟩, hU1 hyU⟩
      exact measure_mono_null hsub_n hK_red_null
    exact innerUnitNormal_aestronglyMeasurable hN Ωp_t K_t U hΩp_open.measurableSet hKU_meas hsubU hnullU
  have hnorm_unit_ae : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ᵐ y ∂((hausdorffEuc (N - 1)).restrict (reducedBoundary Ωp_t ∩ U)), ‖innerUnitNormal Ωp_t y‖ = 1 := by
    intro U hU hU1
    have hKU_meas : MeasurableSet (K_t ∩ U) := by
      obtain ⟨_, FK, hFK, hKF⟩ := hK_cl
      have : K_t ∩ U = FK ∩ U := by rw [hKF, inter_assoc, inter_eq_right.mpr hU1]
      rw [this]; exact hFK.measurableSet.inter hU.measurableSet
    have hsubU : reducedBoundary Ωp_t ∩ U ⊆ K_t ∩ U := fun y ⟨hyR, hyU⟩ => ⟨(hred_sub_K ⟨hyR, hU1 hyU⟩).1, hyU⟩
    have hnullU : hausdorffEuc (N - 1) ((K_t ∩ U) \ (reducedBoundary Ωp_t ∩ U)) = 0 := by
      have hsub_n : (K_t ∩ U) \ (reducedBoundary Ωp_t ∩ U) ⊆ (K_t \ reducedBoundary Ωp_t) ∩ Metric.ball (0 : Euc N) 1 :=
        fun y ⟨⟨hyK, hyU⟩, hyNot⟩ => ⟨⟨hyK, fun hyR => hyNot ⟨hyR, hyU⟩⟩, hU1 hyU⟩
      exact measure_mono_null hsub_n hK_red_null
    have hreq : (hausdorffEuc (N - 1)).restrict (reducedBoundary Ωp_t ∩ U) = (hausdorffEuc (N - 1)).restrict (K_t ∩ U) := by
      refine Measure.restrict_congr_set ?_
      rw [MeasureTheory.ae_eq_set]
      exact ⟨by rw [Set.sdiff_eq_empty.mpr hsubU]; exact measure_empty, hnullU⟩
    rw [hreq, ae_restrict_iff' hKU_meas, MeasureTheory.ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnullU
    simp only [mem_ofPred_eq, not_imp] at hy
    refine ⟨hy.1, fun hyR => hy.2 ?_⟩
    unfold innerUnitNormal; split_ifs with h
    · simpa [Metric.mem_sphere] using (Classical.choose_spec h).1
    · exact absurd hyR.1 h
  -- (2a) Initial tilt-excess bound on B(0, s) for a null sphere s ∈ (27/40, 3/4) ⊆ (1/2, 3/4)!
  have hK_fin_34 : hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (3 / 4)) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t (Metric.ball_subset_ball (by norm_num)))) hK_fin1
  obtain ⟨s0, ⟨hs0_lo', hs0_hi⟩, hK_sph0⟩ := exists_null_sphere_radius (by norm_num : (0 : ℝ) < 3 / 4) hK_fin_34
  have hs0_lo : (1 / 2 : ℝ) ≤ s0 := by linarith
  have hs0_pos : 0 < s0 := by linarith
  have hinit_exc_s0 : tiltExcess Ωp_t 0 s0 eN ≤ C_3 * ε₁ := by
    let H_pos : Set (Euc N) := { y : Euc N | 0 < lastCoord hN y }
    let F0 : Set (Euc N) := (Ωp_t \ Metric.ball (0 : Euc N) s0) ∪ (H_pos ∩ Metric.ball (0 : Euc N) s0)
    have hH_open : IsOpen H_pos := isOpen_lt continuous_const (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous
    have hF0_meas : MeasurableSet F0 :=
      (hΩp_open.measurableSet.diff measurableSet_ball).union (hH_open.measurableSet.inter measurableSet_ball)
    have hF0_symm : closure (symmDiff F0 Ωp_t) ⊆ Metric.ball (0 : Euc N) (7 / 8) := by
      have hsub : symmDiff F0 Ωp_t ⊆ Metric.ball (0 : Euc N) s0 := by
        intro y hy
        by_contra hnot
        rcases hy with ⟨hF, hnotΩ⟩ | ⟨hΩ, hnotF⟩
        · rcases hF with ⟨h1, _⟩ | ⟨_, h2⟩; exact hnotΩ h1; exact hnot h2
        · exact hnotF (Or.inl ⟨hΩ, hnot⟩)
      exact (closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith))
    have ham0 := ham 0 (7 / 8) (by norm_num) (Metric.ball_subset_ball (by norm_num)) F0 hF0_meas hF0_symm
    -- Bound perimeter F0 (B(0, 7/8)) via ext.afp00_perim_glue_open!
    have hH_perim_s0 : perimeter H_pos (Metric.ball (0 : Euc N) s0) =
        ENNReal.ofReal (unitBallVol (N - 1) * s0 ^ (N - 1)) := by
      have hdot_eN : ∀ w : Euc N, inner ℝ w eN = lastCoord hN w := fun w => by
        simp [eN, lastCoord, EuclideanSpace.inner_single_right]
      have hH_ess : essentialBoundary H_pos ∩ Metric.ball (0 : Euc N) s0 = hyperplane 0 eN ∩ Metric.ball 0 s0 := by
        ext y; simp only [essentialBoundary, mem_inter_iff, mem_ofPred_eq, hyperplane, sub_zero, hdot_eN]
        constructor
        · rintro ⟨⟨h1, h2⟩, hyB⟩
          refine ⟨?_, hyB⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · apply h1; unfold HasDensityZero
            have hopen : IsOpen { w : Euc N | lastCoord hN w < 0 } :=
              isOpen_lt (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous continuous_const
            obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hopen y hlt
            exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => by
              have hemp : H_pos ∩ Metric.ball y t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ => by
                have hltw : lastCoord hN w < 0 := hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw2)
                have hgtw : 0 < lastCoord hN w := hw1
                linarith
              simp [hemp])
          · apply h2; unfold HasDensityZero
            obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hH_open y hgt
            exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => by
              have hemp : H_posᶜ ∩ Metric.ball y t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ =>
                hw1 (hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw2))
              simp [hemp])
        · rintro ⟨hy0, hyB⟩
          have hdens_pos : ∀ (S : Set (Euc N)), (∀ r > 0, (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal ≤
              (volume (S ∩ Metric.ball y r)).toReal) → ¬ HasDensityZero S y := fun S hS h0 => by
            obtain ⟨r, hlt, hr0⟩ := ((h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
              self_mem_nhdsWithin).exists
            have hvol_pos : 0 < (volume (Metric.ball y r)).toReal :=
              ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y hr0)) (ne_of_lt measure_ball_lt_top)
            have h1 := (div_lt_iff₀ hvol_pos).mp hlt; linarith [hS r hr0]
          refine ⟨⟨hdens_pos H_pos fun r hr => ?_, hdens_pos H_posᶜ fun r hr => ?_⟩, hyB⟩
          · have hsub : Metric.ball (y + (r / 2) • eN) (r / 4) ⊆ H_pos ∩ Metric.ball y r := fun w hw => by
              have hwd : ‖w - (y + (r / 2) • eN)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
              refine ⟨?_, ?_⟩
              · change 0 < lastCoord hN w
                have h1 : |lastCoord hN (w - (y + (r / 2) • eN))| < r / 4 := by
                  have h2 := PiLp.norm_apply_le (w - (y + (r / 2) • eN)) ⟨N - 1, by omega⟩
                  simpa [lastCoord, Real.norm_eq_abs] using lt_of_le_of_lt h2 hwd
                have h2 : lastCoord hN (w - (y + (r / 2) • eN)) = lastCoord hN w - r / 2 := by
                  have hy0' : y ⟨N - 1, by omega⟩ = 0 := hy0
                  simp [lastCoord, eN, hy0']
                rw [h2] at h1; linarith [(abs_lt.mp h1).1]
              · rw [Metric.mem_ball, dist_eq_norm]
                have hre : w - y = (w - (y + (r / 2) • eN)) + (r / 2) • eN := by abel
                have h1 : ‖(r / 2) • eN‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]
                calc ‖w - y‖ ≤ ‖w - (y + (r / 2) • eN)‖ + ‖(r / 2) • eN‖ := by rw [hre]; exact norm_add_le _ _
                  _ < r / 4 + r / 2 := by linarith
                  _ < r := by linarith
            have hvol_sm : (volume (Metric.ball (y + (r / 2) • eN) (r / 4))).toReal =
                (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
              rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr,
                ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
                ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
                show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
            rw [← hvol_sm]
            exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)) (measure_mono hsub)
          · have hsub : Metric.ball (y - (r / 2) • eN) (r / 4) ⊆ H_posᶜ ∩ Metric.ball y r := fun w hw => by
              have hwd : ‖w - (y - (r / 2) • eN)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
              refine ⟨?_, ?_⟩
              · have h1 : |lastCoord hN (w - (y - (r / 2) • eN))| < r / 4 := by
                  have h2 := PiLp.norm_apply_le (w - (y - (r / 2) • eN)) ⟨N - 1, by omega⟩
                  simpa [lastCoord, Real.norm_eq_abs] using lt_of_le_of_lt h2 hwd
                have h2 : lastCoord hN (w - (y - (r / 2) • eN)) = lastCoord hN w + r / 2 := by
                  have hy0' : y ⟨N - 1, by omega⟩ = 0 := hy0
                  simp [lastCoord, eN, hy0']
                rw [h2] at h1; simp only [H_pos, mem_compl_iff, mem_ofPred_eq, not_lt]; linarith [(abs_lt.mp h1).2]
              · rw [Metric.mem_ball, dist_eq_norm]
                have hre : w - y = (w - (y - (r / 2) • eN)) - (r / 2) • eN := by abel
                have h1 : ‖(r / 2) • eN‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]
                calc ‖w - y‖ ≤ ‖w - (y - (r / 2) • eN)‖ + ‖(r / 2) • eN‖ := by rw [hre]; exact norm_sub_le _ _
                  _ < r / 4 + r / 2 := by linarith
                  _ < r := by linarith
            have hvol_sm : (volume (Metric.ball (y - (r / 2) • eN) (r / 4))).toReal =
                (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
              rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr,
                ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
                ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
                show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
            rw [← hvol_sm]
            exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)) (measure_mono hsub)
      have hdisk := (ext.afp00_hausdorff_disk_sphere 0 eN s0 hs0_pos heN_sph).1
      have hfed := ext.afp00_federer_perim H_pos (Metric.ball (0 : Euc N) s0) Metric.isOpen_ball hH_open.measurableSet
        (by rw [hH_ess, hdisk]; exact ENNReal.ofReal_lt_top)
      have hred_eq : reducedBoundary H_pos ∩ Metric.ball (0 : Euc N) s0 = hyperplane 0 eN ∩ Metric.ball 0 s0 := by
        ext y; simp only [mem_inter_iff, hyperplane, sub_zero, hdot_eN]
        constructor
        · rintro ⟨⟨ν, hν1, hν2⟩, hyB⟩
          have hy_ess : y ∈ essentialBoundary H_pos ∩ Metric.ball (0 : Euc N) s0 := by
            refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, hyB⟩
            · have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν1
              have hsub : ∀ r > 0, Metric.ball (y + (r / 2) • ν) (r / 4) ⊆
                  (H_pos ∩ Metric.ball y r) ∪ (symmDiff H_pos { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r) := fun r hr w hw => by
                have hwd : ‖w - (y + (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
                have hwB : w ∈ Metric.ball y r := by
                  rw [Metric.mem_ball, dist_eq_norm]
                  have hre : w - y = (w - (y + (r / 2) • ν)) + (r / 2) • ν := by abel
                  have h1 : ‖(r / 2) • ν‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]
                  calc ‖w - y‖ ≤ ‖w - (y + (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_add_le _ _
                    _ < r / 4 + r / 2 := by linarith
                    _ < r := by linarith
                have hw_pos : 0 < inner ℝ (w - y) ν := by
                  have hre : w - y = (w - (y + (r / 2) • ν)) + (r / 2) • ν := by abel
                  rw [hre, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
                  have h1 : |inner ℝ (w - (y + (r / 2) • ν)) ν| < r / 4 := by
                    calc |inner ℝ (w - (y + (r / 2) • ν)) ν| ≤ ‖w - (y + (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
                      _ < r / 4 := by rw [hν_norm, mul_one]; exact hwd
                  linarith [(abs_lt.mp h1).1]
                by_cases hwH : w ∈ H_pos; exact Or.inl ⟨hwH, hwB⟩; exact Or.inr ⟨Or.inr ⟨hw_pos, hwH⟩, hwB⟩
              have hlim : Tendsto (fun r : ℝ =>
                  (volume (H_pos ∩ Metric.ball y r)).toReal / (volume (Metric.ball y r)).toReal +
                  (volume (symmDiff H_pos { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r)).toReal /
                    (volume (Metric.ball y r)).toReal) (𝓝[>] 0) (𝓝 0) := by simpa [add_zero] using h0.add hν2
              obtain ⟨r, hlt, hr0⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
                self_mem_nhdsWithin).exists
              have hvol_pos : 0 < (volume (Metric.ball y r)).toReal :=
                ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y hr0)) (ne_of_lt measure_ball_lt_top)
              have hvol_sm : (volume (Metric.ball (y + (r / 2) • ν) (r / 4))).toReal =
                  (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
                rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr0,
                  ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
                  ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
                  show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
              have hf1 : volume (H_pos ∩ Metric.ball y r) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
              have hf2 : volume (symmDiff H_pos { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r) ≠ ⊤ :=
                ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
              have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩)
                (le_trans (measure_mono (μ := volume) (hsub r hr0)) (measure_union_le _ _))
              rw [ENNReal.toReal_add hf1 hf2, hvol_sm] at hle
              rw [← add_div, div_lt_iff₀ hvol_pos] at hlt; linarith
            · have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν1
              have hsub : ∀ r > 0, Metric.ball (y - (r / 2) • ν) (r / 4) ⊆
                  (H_posᶜ ∩ Metric.ball y r) ∪ (symmDiff H_pos { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r) := fun r hr w hw => by
                have hwd : ‖w - (y - (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
                have hwB : w ∈ Metric.ball y r := by
                  rw [Metric.mem_ball, dist_eq_norm]
                  have hre : w - y = (w - (y - (r / 2) • ν)) - (r / 2) • ν := by abel
                  have h1 : ‖(r / 2) • ν‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]
                  calc ‖w - y‖ ≤ ‖w - (y - (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_sub_le _ _
                    _ < r / 4 + r / 2 := by linarith
                    _ < r := by linarith
                have hw_neg : inner ℝ (w - y) ν < 0 := by
                  have hre : w - y = (w - (y - (r / 2) • ν)) - (r / 2) • ν := by abel
                  rw [hre, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
                  have h1 : |inner ℝ (w - (y - (r / 2) • ν)) ν| < r / 4 := by
                    calc |inner ℝ (w - (y - (r / 2) • ν)) ν| ≤ ‖w - (y - (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
                      _ < r / 4 := by rw [hν_norm, mul_one]; exact hwd
                  linarith [(abs_lt.mp h1).2]
                by_cases hwH : w ∈ H_pos; exact Or.inr ⟨Or.inl ⟨hwH, by simpa using le_of_lt hw_neg⟩, hwB⟩; exact Or.inl ⟨hwH, hwB⟩
              have hlim : Tendsto (fun r : ℝ =>
                  (volume (H_posᶜ ∩ Metric.ball y r)).toReal / (volume (Metric.ball y r)).toReal +
                  (volume (symmDiff H_pos { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r)).toReal /
                    (volume (Metric.ball y r)).toReal) (𝓝[>] 0) (𝓝 0) := by simpa [add_zero] using h0.add hν2
              obtain ⟨r, hlt, hr0⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
                self_mem_nhdsWithin).exists
              have hvol_pos : 0 < (volume (Metric.ball y r)).toReal :=
                ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y hr0)) (ne_of_lt measure_ball_lt_top)
              have hvol_sm : (volume (Metric.ball (y - (r / 2) • ν) (r / 4))).toReal =
                  (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
                rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr0,
                  ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
                  ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
                  show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
              have hf1 : volume (H_posᶜ ∩ Metric.ball y r) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
              have hf2 : volume (symmDiff H_pos { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r) ≠ ⊤ :=
                ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
              have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩)
                (le_trans (measure_mono (μ := volume) (hsub r hr0)) (measure_union_le _ _))
              rw [ENNReal.toReal_add hf1 hf2, hvol_sm] at hle
              rw [← add_div, div_lt_iff₀ hvol_pos] at hlt; linarith
          rw [hH_ess] at hy_ess
          refine ⟨by simpa [hyperplane, sub_zero, hdot_eN] using hy_ess.1, hyB⟩
        · rintro ⟨hy0, hyB⟩
          refine ⟨⟨eN, heN_sph, ?_⟩, hyB⟩
          have heq : symmDiff H_pos { w : Euc N | 0 < inner ℝ (w - y) eN } = ∅ := by
            ext w; simp only [Set.mem_symmDiff, H_pos, mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_or, not_and, not_not]
            rw [inner_sub_left, hdot_eN, hdot_eN, hy0, sub_zero]
            exact ⟨id, id⟩
          unfold HasDensityZero; simp [heq]
      rw [hfed.1, hred_eq, hdisk]
    have hglue := ext.afp00_perim_glue_open Ωp_t H_pos (Metric.ball (0 : Euc N) (7 / 8)) (Metric.ball (0 : Euc N) s0)
      { y : Euc N | |lastCoord hN y| ≤ 2 * ε₁ } Metric.isOpen_ball Metric.isOpen_ball
      hΩp_open.measurableSet hH_open.measurableSet
      (by rw [hperim_eq _ Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))]
          exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t (Metric.ball_subset_ball (by norm_num)))) hK_fin1)
      (by rw [inter_eq_right.mpr (Metric.ball_subset_ball (by linarith)), hH_perim_s0]; exact ENNReal.ofReal_lt_top)
      (fun y ⟨⟨hyfr, hy78⟩, hyNotZ⟩ => by
        simp only [mem_ofPred_eq, not_le] at hyNotZ
        have hopen_slab : IsOpen ({ w : Euc N | 2 * ε₁ < |lastCoord hN w| } ∩ Metric.ball (0 : Euc N) 1) :=
          (isOpen_lt continuous_const (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous.abs).inter Metric.isOpen_ball
        obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hopen_slab y ⟨hyNotZ, Metric.ball_subset_ball (by norm_num) hy78⟩
        refine ⟨δ, hδ, ?_⟩
        ext w; simp only [mem_inter_iff]
        constructor <;> rintro ⟨hw1, hw2⟩
        · refine ⟨?_, hw2⟩
          obtain ⟨hw_abs, hw1B⟩ := hBδ hw2
          change 2 * ε₁ < |lastCoord hN w| at hw_abs
          change 0 < lastCoord hN w
          have hne : lastCoord hN w ≠ 0 := fun h0 => by rw [h0, abs_zero] at hw_abs; linarith
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · rw [abs_of_neg hneg] at hw_abs
            exact absurd (hneg_in w hw1B (by linarith)) (Set.disjoint_left.mp hΩ_disj hw1)
          · exact hpos
        · refine ⟨?_, hw2⟩
          obtain ⟨hw_abs, hw1B⟩ := hBδ hw2
          change 2 * ε₁ < |lastCoord hN w| at hw_abs
          change 0 < lastCoord hN w at hw1
          rw [abs_of_pos hw1] at hw_abs
          exact hpos_in w hw1B hw_abs)
    rw [inter_eq_right.mpr (Metric.ball_subset_ball (by linarith)), hH_perim_s0,
      frontier_ball 0 (ne_of_gt hs0_pos), closure_ball 0 (ne_of_gt hs0_pos)] at hglue
    have hred_sph0 : hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.sphere 0 s0 ∩ Metric.ball 0 (7 / 8)) = 0 := by
      have hsub_s : reducedBoundary Ωp_t ∩ Metric.sphere 0 s0 ∩ Metric.ball 0 (7 / 8) ⊆ K_t ∩ Metric.sphere 0 s0 :=
        fun y ⟨⟨hyR, hyS⟩, hy78⟩ => ⟨(hred_sub_K ⟨hyR, Metric.ball_subset_ball (by norm_num) hy78⟩).1, hyS⟩
      exact measure_mono_null hsub_s hK_sph0
    have hZ_sph : hausdorffEuc (N - 1) ({ y : Euc N | |lastCoord hN y| ≤ 2 * ε₁ } ∩ Metric.sphere 0 s0 ∩ Metric.ball 0 (7 / 8)) ≤
        ENNReal.ofReal (C_col * ε₁) := by
      have hsub_z : { y : Euc N | |lastCoord hN y| ≤ 2 * ε₁ } ∩ Metric.sphere 0 s0 ∩ Metric.ball 0 (7 / 8) ⊆
          Metric.sphere (0 : Euc N) s0 ∩ { y : Euc N | |lastCoord hN y| ≤ 2 * ε₁ } :=
        fun y ⟨⟨hyZ, hyS⟩, _⟩ => ⟨hyS, hyZ⟩
      exact le_trans (measure_mono hsub_z)
        (hcollar s0 ε₁ hs0_lo (le_of_lt hs0_hi) (le_of_lt hε₁_pos) (by linarith))
    -- Cancel P(Ωp_t; B(0, 7/8) \ closedBall 0 s0) using hperim_eq and hK_sph0!
    have hperim_s0_le : (perimeter Ωp_t (Metric.ball (0 : Euc N) s0)).toReal ≤
        unitBallVol (N - 1) * s0 ^ (N - 1) + (C_col + C_2) * ε₁ := by
      have h78_split : perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8)) =
          perimeter Ωp_t (Metric.ball (0 : Euc N) s0) +
          perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0) := by
        rw [hperim_eq _ Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num)),
          hperim_eq _ Metric.isOpen_ball (Metric.ball_subset_ball (by linarith)),
          hperim_eq _ (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall) (Set.sdiff_subset.trans (Metric.ball_subset_ball (by norm_num)))]
        have hsp := (measure_inter_add_sdiff (μ := hausdorffEuc (N - 1)) (K_t ∩ Metric.ball (0 : Euc N) (7 / 8))
          (measurableSet_ball (x := (0 : Euc N)) (ε := s0))).symm
        have hl : (K_t ∩ Metric.ball (0 : Euc N) (7 / 8)) ∩ Metric.ball 0 s0 = K_t ∩ Metric.ball 0 s0 := by
          rw [inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball (by linarith))]
        have hr : (K_t ∩ Metric.ball (0 : Euc N) (7 / 8)) \ Metric.ball 0 s0 =
            (K_t ∩ (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0)) ∪ (K_t ∩ Metric.sphere 0 s0) := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff, mem_union]
          constructor
          · rintro ⟨⟨hyK, hy78⟩, hnot⟩
            by_cases hycb : y ∈ Metric.closedBall (0 : Euc N) s0
            · exact Or.inr ⟨hyK, le_antisymm (Metric.mem_closedBall.mp hycb) (not_lt.mp hnot)⟩
            · exact Or.inl ⟨hyK, hy78, hycb⟩
          · rintro (⟨hyK, hy78, hnotcb⟩ | ⟨hyK, hysph⟩)
            · exact ⟨⟨hyK, hy78⟩, fun h => hnotcb (Metric.ball_subset_closedBall h)⟩
            · exact ⟨⟨hyK, Metric.ball_subset_ball (by linarith) (Metric.closedBall_subset_ball (by linarith : s0 < 7 / 8)
                (Metric.sphere_subset_closedBall hysph))⟩, fun h => by linarith [Metric.mem_ball.mp h, Metric.mem_sphere.mp hysph]⟩
        rw [hl, hr] at hsp
        have hdisj_s : Disjoint (K_t ∩ (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0)) (K_t ∩ Metric.sphere 0 s0) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h1.2.2 (Metric.sphere_subset_closedBall h2.2)
        have hmeas_s : MeasurableSet (K_t ∩ Metric.sphere (0 : Euc N) s0) := by
          obtain ⟨_, FK, hFK, hKF⟩ := hK_cl
          have : K_t ∩ Metric.sphere (0 : Euc N) s0 = FK ∩ Metric.sphere 0 s0 := by
            rw [hKF, inter_assoc, inter_eq_right.mpr (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)))]
          rw [this]; exact hFK.measurableSet.inter isClosed_sphere.measurableSet
        rw [measure_union hdisj_s hmeas_s, hK_sph0, add_zero] at hsp
        exact hsp
      have h78_pow : (7 / 8 : ℝ) ^ (((N - 1 : ℕ) : ℝ) + α) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
      have hle_tot : perimeter Ωp_t (Metric.ball (0 : Euc N) s0) +
            perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0) ≤
          perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0) +
            ENNReal.ofReal (unitBallVol (N - 1) * s0 ^ (N - 1) + (C_col + C_2) * ε₁) := by
        rw [← h78_split]
        calc perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8))
            ≤ perimeter F0 (Metric.ball (0 : Euc N) (7 / 8)) +
                ENNReal.ofReal (C_2 * ε₁ * (7 / 8 : ℝ) ^ (((N - 1 : ℕ) : ℝ) + α)) := ham0
          _ ≤ (perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0) +
                ENNReal.ofReal (unitBallVol (N - 1) * s0 ^ (N - 1)) + 0 + ENNReal.ofReal (C_col * ε₁)) +
                ENNReal.ofReal (C_2 * ε₁) := by
              refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) h78_pow))
              rw [hred_sph0] at hglue
              exact le_trans hglue (add_le_add le_rfl hZ_sph)
          _ = perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0) +
                ENNReal.ofReal (unitBallVol (N - 1) * s0 ^ (N - 1) + (C_col + C_2) * ε₁) := by
              have hvn : 0 ≤ unitBallVol (N - 1) := by
                unfold unitBallVol; split_ifs; exact zero_le_one; exact ENNReal.toReal_nonneg
              rw [add_zero, add_assoc, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg hvn (pow_nonneg (le_of_lt hs0_pos) _)) (by positivity)]
              congr 2; ring
      have hout_fin : perimeter Ωp_t (Metric.ball (0 : Euc N) (7 / 8) \ Metric.closedBall 0 s0) ≠ ⊤ := by
        rw [hperim_eq _ (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall) (Set.sdiff_subset.trans (Metric.ball_subset_ball (by norm_num)))]
        exact ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t
          (Set.sdiff_subset.trans (Metric.ball_subset_ball (by norm_num))))) hK_fin1)
      rw [add_comm (perimeter Ωp_t (Metric.ball (0 : Euc N) s0))] at hle_tot
      have hle_s0 := (ENNReal.add_le_add_iff_left hout_fin).mp hle_tot
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_s0
      rwa [ENNReal.toReal_ofReal (by
        have hvn : 0 ≤ unitBallVol (N - 1) := by unfold unitBallVol; split_ifs; norm_num; exact ENNReal.toReal_nonneg
        positivity)] at hreal
    -- Gauss-Green lower bound on ∫_{∂^* Ωp_t ∩ B(0, s0)} ⟪ν, eN⟫ dH^{N-1}!
    have hgg := ext.afp00_gauss_green_ball_excess Ωp_t s0 ε₁ hs0_lo (le_of_lt hs0_hi) (le_of_lt hε₁_pos) (by linarith)
      hΩp_open.measurableSet hΩp_fin1 hpos_in (fun x hx1 hlt => Set.disjoint_right.mp hΩ_disj (hneg_in x hx1 hlt))
    -- Identity: ∫ ‖ν - eN‖² = 2 * P(Ωp_t; B(0, s0)) - 2 * ∫ ⟪ν, eN⟫!
    have hμ_fin_s0 : hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0) < ⊤ := by
      have h1 : perimeter Ωp_t (Metric.ball (0 : Euc N) s0) < ⊤ := by
        rw [hperim_eq _ Metric.isOpen_ball (Metric.ball_subset_ball (by linarith))]
        exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t (Metric.ball_subset_ball (by linarith)))) hK_fin1
      rwa [ext.afp00_degiorgi_perim Ωp_t _ Metric.isOpen_ball hΩp_open.measurableSet h1] at h1
    have hperim_red_s0 : perimeter Ωp_t (Metric.ball (0 : Euc N) s0) =
        hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0) :=
      ext.afp00_degiorgi_perim Ωp_t _ Metric.isOpen_ball hΩp_open.measurableSet
        (by rw [hperim_eq _ Metric.isOpen_ball (Metric.ball_subset_ball (by linarith))]
            exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t (Metric.ball_subset_ball (by linarith)))) hK_fin1)
    have hint_dot : IntegrableOn (fun y => inner ℝ (innerUnitNormal Ωp_t y) eN)
        (reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0) (hausdorffEuc (N - 1)) := by
      refine (integrableOn_const (ne_of_lt hμ_fin_s0) (C := (1 : ℝ))).mono'
        ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
          (hnorm_aem (Metric.ball (0 : Euc N) s0) Metric.isOpen_ball (Metric.ball_subset_ball (by linarith)))) ?_
      filter_upwards [hnorm_unit_ae (Metric.ball (0 : Euc N) s0) Metric.isOpen_ball (Metric.ball_subset_ball (by linarith))] with y hy
      rw [Real.norm_eq_abs]; exact le_trans (abs_real_inner_le_norm _ _) (by rw [hy, heN_norm, mul_one])
    have hint_eq : (∫ y in reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0,
          ‖innerUnitNormal Ωp_t y - eN‖ ^ 2 ∂hausdorffEuc (N - 1)) =
        2 * (perimeter Ωp_t (Metric.ball (0 : Euc N) s0)).toReal -
        2 * ∫ y in reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0,
          inner ℝ (innerUnitNormal Ωp_t y) eN ∂hausdorffEuc (N - 1) := by
      have hae : ∀ᵐ y ∂((hausdorffEuc (N - 1)).restrict (reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0)),
          ‖innerUnitNormal Ωp_t y - eN‖ ^ 2 = (2 : ℝ) - 2 * inner ℝ (innerUnitNormal Ωp_t y) eN := by
        filter_upwards [hnorm_unit_ae (Metric.ball (0 : Euc N) s0) Metric.isOpen_ball (Metric.ball_subset_ball (by linarith))] with y hy
        rw [norm_sub_sq_real, hy, heN_norm]; ring
      rw [integral_congr_ae hae, integral_sub (integrableOn_const (ne_of_lt hμ_fin_s0)) (hint_dot.const_mul 2),
        setIntegral_const, smul_eq_mul, Measure.real_def, integral_const_mul, hperim_red_s0]; ring
    unfold tiltExcess; rw [hint_eq]
    have hpow_le : s0 ^ (1 - (N : ℤ)) ≤ (2 : ℝ) ^ (N - 1) := by
      have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_natCast]
      have h2 : (1 / 2 : ℝ) ^ (N - 1) ≤ s0 ^ (N - 1) := pow_le_pow_left₀ (by norm_num) hs0_lo _
      rw [one_div_pow, one_div] at h2
      have h3 := inv_anti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (N - 1))⁻¹) h2
      rwa [inv_inv] at h3
    have hdiff_le : (perimeter Ωp_t (Metric.ball (0 : Euc N) s0)).toReal -
        ∫ y in reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0,
          inner ℝ (innerUnitNormal Ωp_t y) eN ∂hausdorffEuc (N - 1) ≤ (C_col + C_2 + ext.C_gg) * ε₁ := by
      linarith [hperim_s0_le, hgg]
    have hdiff_nn : 0 ≤ (perimeter Ωp_t (Metric.ball (0 : Euc N) s0)).toReal -
        ∫ y in reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0,
          inner ℝ (innerUnitNormal Ωp_t y) eN ∂hausdorffEuc (N - 1) := by
      have h1 : 0 ≤ ∫ y in reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0,
          ‖innerUnitNormal Ωp_t y - eN‖ ^ 2 ∂hausdorffEuc (N - 1) := integral_nonneg fun _ => sq_nonneg _
      linarith [hint_eq]
    rw [hC3_eq]
    calc s0 ^ (1 - (N : ℤ)) * (1 / 2) * (2 * (perimeter Ωp_t (Metric.ball (0 : Euc N) s0)).toReal -
            2 * ∫ y in reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0,
              inner ℝ (innerUnitNormal Ωp_t y) eN ∂hausdorffEuc (N - 1))
        = s0 ^ (1 - (N : ℤ)) * ((perimeter Ωp_t (Metric.ball (0 : Euc N) s0)).toReal -
            ∫ y in reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) s0,
              inner ℝ (innerUnitNormal Ωp_t y) eN ∂hausdorffEuc (N - 1)) := by ring
      _ ≤ (2 : ℝ) ^ (N - 1) * ((C_col + C_2 + ext.C_gg) * ε₁) :=
          mul_le_mul hpow_le hdiff_le hdiff_nn (by positivity)
      _ = (2 : ℝ) ^ (N - 1) * (C_col + C_2 + ext.C_gg) * ε₁ := by ring
  -- Helper: tiltExcess monotonicity on nested balls B(x₁, r₁) ⊆ B(x₂, r₂)
  have htilt_mono : ∀ (x₁ x₂ : Euc N) (r₁ r₂ : ℝ) (ν : Euc N), 0 < r₁ → 0 < r₂ →
      Metric.ball x₁ r₁ ⊆ Metric.ball x₂ r₂ → Metric.ball x₂ r₂ ⊆ Metric.ball (0 : Euc N) 1 →
      tiltExcess Ωp_t x₁ r₁ ν ≤ (r₂ / r₁) ^ (N - 1) * tiltExcess Ωp_t x₂ r₂ ν := by
    intro x₁ x₂ r₁ r₂ ν hr₁ hr₂ h12 h21
    have hμ_fin2 : hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x₂ r₂) < ⊤ := by
      have h1 : perimeter Ωp_t (Metric.ball x₂ r₂) < ⊤ := by
        rw [hperim_eq _ Metric.isOpen_ball h21]
        exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t h21)) hK_fin1
      rwa [ext.afp00_degiorgi_perim Ωp_t _ Metric.isOpen_ball hΩp_open.measurableSet h1] at h1
    have hint2 : IntegrableOn (fun y => ‖innerUnitNormal Ωp_t y - ν‖ ^ 2)
        (reducedBoundary Ωp_t ∩ Metric.ball x₂ r₂) (hausdorffEuc (N - 1)) := by
      refine (integrableOn_const (ne_of_lt hμ_fin2) (C := (1 + ‖ν‖) ^ 2)).mono'
        (((hnorm_aem _ Metric.isOpen_ball h21).sub aestronglyMeasurable_const).norm.pow 2) ?_
      filter_upwards [hnorm_unit_ae _ Metric.isOpen_ball h21] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖innerUnitNormal Ωp_t y - ν‖ ≤ 1 + ‖ν‖ := le_trans (norm_sub_le _ _) (by linarith)
      nlinarith [norm_nonneg (innerUnitNormal Ωp_t y - ν)]
    have hle_int : (∫ y in reducedBoundary Ωp_t ∩ Metric.ball x₁ r₁, ‖innerUnitNormal Ωp_t y - ν‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤
        ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x₂ r₂, ‖innerUnitNormal Ωp_t y - ν‖ ^ 2 ∂hausdorffEuc (N - 1) :=
      setIntegral_mono_set hint2 (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall (inter_subset_inter_right _ h12))
    unfold tiltExcess
    have hpow : (r₂ / r₁) ^ (N - 1) * r₂ ^ (1 - (N : ℤ)) = r₁ ^ (1 - (N : ℤ)) := by
      have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
      field_simp [ne_of_gt (pow_pos hr₁ (N - 1)), ne_of_gt (pow_pos hr₂ (N - 1))]
    calc r₁ ^ (1 - (N : ℤ)) * (1 / 2) *
            ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x₁ r₁, ‖innerUnitNormal Ωp_t y - ν‖ ^ 2 ∂hausdorffEuc (N - 1)
        ≤ r₁ ^ (1 - (N : ℤ)) * (1 / 2) *
            ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x₂ r₂, ‖innerUnitNormal Ωp_t y - ν‖ ^ 2 ∂hausdorffEuc (N - 1) :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = (r₂ / r₁) ^ (N - 1) * (r₂ ^ (1 - (N : ℤ)) * (1 / 2) *
            ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x₂ r₂, ‖innerUnitNormal Ωp_t y - ν‖ ^ 2 ∂hausdorffEuc (N - 1)) := by
          rw [← hpow]; ring
  have hmin_le : ∀ x r ν, 0 < r → ν ∈ Metric.sphere (0 : Euc N) 1 → minTiltExcess Ωp_t x r ≤ tiltExcess Ωp_t x r ν := by
    intro x r ν hr hν
    unfold minTiltExcess; refine csInf_le ⟨0, ?_⟩ ⟨ν, hν, rfl⟩
    rintro _ ⟨u, _, rfl⟩; unfold tiltExcess
    exact mul_nonneg (mul_nonneg (zpow_nonneg (le_of_lt hr) _) (by norm_num)) (integral_nonneg fun _ => sq_nonneg _)
  -- (2b) Localized (Λ_r, 2r)-minimality + GNR22 tilt decay induction on K_t ∩ B(0, 1/4)!
  have hloc_am : ∀ (x : Euc N) (r : ℝ), 0 < r → Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
      IsLocalPerimeterAlmostMinimizer Ωp_t x (2 * r) ((2 : ℝ) ^ α * C_2 * ε₁ * r ^ α) := by
    intro x r hr hB2r
    refine ⟨by rw [hperim_eq _ Metric.isOpen_ball hB2r]
               exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hB2r)) hK_fin1, ?_⟩
    intro y s hs hcb F hF_meas hsymm
    by_cases hF_top : perimeter F (Metric.ball x (2 * r)) = ⊤
    · rw [hF_top, top_add]; exact le_top
    have hF_fin : perimeter F (Metric.ball x (2 * r)) < ⊤ := lt_top_iff_ne_top.mpr hF_top
    have hΩ_fin : perimeter Ωp_t (Metric.ball x (2 * r)) < ⊤ := by
      rw [hperim_eq _ Metric.isOpen_ball hB2r]
      exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hB2r)) hK_fin1
    -- For every s' > s with closedBall y s' ⊆ B(x, 2r), closure (symmDiff F Ωp_t) ⊆ B(y, s')!
    have hs_lt_2r : s ≤ 2 * r := by
      have h1 : y ∈ Metric.ball x (2 * r) := hcb (Metric.mem_closedBall_self (le_of_lt hs))
      have h2 : dist y x + s ≤ 2 * r := by
        by_contra hgt; push Not at hgt
        let u : Euc N := if y = x then eN else ‖y - x‖⁻¹ • (y - x)
        have hu : ‖u‖ = 1 := by
          dsimp only [u]; split_ifs with h
          · exact heN_norm
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h))),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
        have hpt : y + s • u ∈ Metric.closedBall y s := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs, hu, mul_one]
        have hlt2r : dist (y + s • u) x < 2 * r := Metric.mem_ball.mp (hcb hpt)
        have heq_d : dist (y + s • u) x = dist y x + s := by
          rw [dist_eq_norm, dist_eq_norm]; dsimp only [u]; split_ifs with h
          · rw [h]; simp [norm_smul, Real.norm_eq_abs, abs_of_pos hs, heN_norm]
          · have hre : (y + s • (‖y - x‖⁻¹ • (y - x))) - x = (1 + s * ‖y - x‖⁻¹) • (y - x) := by module
            rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
            field_simp [hne]
        linarith
      linarith [dist_nonneg (x := y) (y := x)]
    have hgap_pos : 0 < 2 * r - (dist y x + s) := by
      -- Since closedBall y s ⊆ open ball x (2r), compact closedBall has max dist < 2r!
      by_cases hyx : y = x
      · rw [hyx] at hcb ⊢
        have hpt : x + s • eN ∈ Metric.closedBall x s := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs, heN_norm, mul_one]
        have hlt : dist (x + s • eN) x < 2 * r := Metric.mem_ball.mp (hcb hpt)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs, heN_norm, mul_one] at hlt
        simp; linarith
      · let u : Euc N := ‖y - x‖⁻¹ • (y - x)
        have hpt : y + s • u ∈ Metric.closedBall y s := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)), mul_one]
        have hlt : dist (y + s • u) x < 2 * r := Metric.mem_ball.mp (hcb hpt)
        have heq_d : dist (y + s • u) x = dist y x + s := by
          rw [dist_eq_norm, dist_eq_norm]; dsimp only [u]
          have hre : (y + s • (‖y - x‖⁻¹ • (y - x))) - x = (1 + s * ‖y - x‖⁻¹) • (y - x) := by module
          rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
          field_simp [hne]
        linarith
    -- For every small δ ∈ (0, gap), apply ham on B(y, s + δ) and let δ → 0⁺!
    have hstep_δ : ∀ δ : ℝ, 0 < δ → δ < 2 * r - (dist y x + s) →
        (perimeter Ωp_t (Metric.ball x (2 * r))).toReal ≤
          (perimeter F (Metric.ball x (2 * r))).toReal + C_2 * ε₁ * (s + δ) ^ (((N - 1 : ℕ) : ℝ) + α) := by
      intro δ hδ hδ_lt
      have hBys'_sub : Metric.ball y (s + δ) ⊆ Metric.ball x (2 * r) := fun w hw => by
        rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w y x]
      have hcl_sub : closure (symmDiff F Ωp_t) ⊆ Metric.ball y (s + δ) :=
        (closure_minimal (hsymm.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall).trans
          (Metric.closedBall_subset_ball (by linarith))
      have ham_y := ham y (s + δ) (by linarith) (hBys'_sub.trans hB2r) F hF_meas hcl_sub
      -- Split perimeter on B(x, 2r) into B(y, s + δ) and B(x, 2r) \ B(y, s + δ) via afp00_degiorgi_perim!
      have hred_out : reducedBoundary F ∩ (Metric.ball x (2 * r) \ Metric.ball y (s + δ)) =
          reducedBoundary Ωp_t ∩ (Metric.ball x (2 * r) \ Metric.ball y (s + δ)) := by
        ext w; simp only [mem_inter_iff, Set.mem_sdiff]
        constructor <;> rintro ⟨⟨ν, hν1, hν2⟩, hw2r, hwnot⟩ <;> refine ⟨⟨ν, hν1, ?_⟩, hw2r, hwnot⟩
        · have hw_nc : w ∉ closure (symmDiff F Ωp_t) := fun h => hwnot (hcl_sub h)
          obtain ⟨d, hd, hBd⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw_nc
          refine hν2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hd) fun t ⟨_, htd⟩ => ?_)
          have hset : symmDiff F {p | 0 < inner ℝ (p - w) ν} ∩ Metric.ball w t =
              symmDiff Ωp_t {p | 0 < inner ℝ (p - w) ν} ∩ Metric.ball w t := by
            ext p; simp only [mem_inter_iff, Set.mem_symmDiff]
            have ha : p ∈ Metric.ball w t → (p ∈ F ↔ p ∈ Ωp_t) := fun hp => by
              have hpB := Metric.ball_subset_ball (le_of_lt htd) hp
              constructor <;> intro hm <;> by_contra hnm
              · exact hBd hpB (subset_closure (Or.inl ⟨hm, hnm⟩))
              · exact hBd hpB (subset_closure (Or.inr ⟨hm, hnm⟩))
            by_cases hp : p ∈ Metric.ball w t <;> simp [hp, ha]
          rw [hset]
        · have hw_nc : w ∉ closure (symmDiff F Ωp_t) := fun h => hwnot (hcl_sub h)
          obtain ⟨d, hd, hBd⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw_nc
          refine hν2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hd) fun t ⟨_, htd⟩ => ?_)
          have hset : symmDiff Ωp_t {p | 0 < inner ℝ (p - w) ν} ∩ Metric.ball w t =
              symmDiff F {p | 0 < inner ℝ (p - w) ν} ∩ Metric.ball w t := by
            ext p; simp only [mem_inter_iff, Set.mem_symmDiff]
            have ha : p ∈ Metric.ball w t → (p ∈ F ↔ p ∈ Ωp_t) := fun hp => by
              have hpB := Metric.ball_subset_ball (le_of_lt htd) hp
              constructor <;> intro hm <;> by_contra hnm
              · exact hBd hpB (subset_closure (Or.inl ⟨hm, hnm⟩))
              · exact hBd hpB (subset_closure (Or.inr ⟨hm, hnm⟩))
            by_cases hp : p ∈ Metric.ball w t <;> simp [hp, ha]
          rw [hset]
      have hsplit : ∀ Q : Set (Euc N), MeasurableSet Q → perimeter Q (Metric.ball x (2 * r)) < ⊤ →
          perimeter Q (Metric.ball x (2 * r)) = perimeter Q (Metric.ball y (s + δ)) +
            hausdorffEuc (N - 1) (reducedBoundary Q ∩ (Metric.ball x (2 * r) \ Metric.ball y (s + δ))) := by
        intro Q hQm hQfin
        have hQ_s' : perimeter Q (Metric.ball y (s + δ)) < ⊤ := by
          refine lt_of_le_of_lt ?_ hQfin
          unfold perimeter; refine iSup_le fun φ => iSup_le fun hφ => ?_
          have hφ' : IsUnitDivTest (Metric.ball x (2 * r)) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hBys'_sub, hφ.2.2.2⟩
          have hdiv0 : ∀ p ∉ Metric.ball y (s + δ), divVec φ p = 0 := fun p hp => by
            have h0 : fderiv ℝ φ p = 0 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc N) p).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hp (hφ.2.2.1 h)))
                fun q hq => image_eq_zero_of_notMem_tsupport hq)).fderiv
            simp [divVec, h0]
          have heq : (∫ p in Q ∩ Metric.ball y (s + δ), divVec φ p) = ∫ p in Q ∩ Metric.ball x (2 * r), divVec φ p := by
            rw [← integral_indicator (hQm.inter measurableSet_ball), ← integral_indicator (hQm.inter measurableSet_ball)]
            refine integral_congr_ae (ae_of_all _ fun p => ?_)
            by_cases hp : p ∈ Metric.ball y (s + δ)
            · by_cases hpQ : p ∈ Q
              · simp [hp, hBys'_sub hp, hpQ]
              · simp [hpQ]
            · rw [Set.indicator_of_notMem (fun (h : p ∈ Q ∩ Metric.ball y (s + δ)) => hp h.2)]
              by_cases hpQ : p ∈ Q ∩ Metric.ball x (2 * r)
              · rw [Set.indicator_of_mem hpQ, hdiv0 p hp]
              · rw [Set.indicator_of_notMem hpQ]
          rw [heq]; exact le_iSup₂_of_le φ hφ' le_rfl
        rw [ext.afp00_degiorgi_perim Q _ Metric.isOpen_ball hQm hQfin,
          ext.afp00_degiorgi_perim Q _ Metric.isOpen_ball hQm hQ_s']
        have hsp := (measure_inter_add_sdiff (μ := hausdorffEuc (N - 1))
          (reducedBoundary Q ∩ Metric.ball x (2 * r)) (measurableSet_ball (x := y) (ε := s + δ))).symm
        have hl : (reducedBoundary Q ∩ Metric.ball x (2 * r)) ∩ Metric.ball y (s + δ) =
            reducedBoundary Q ∩ Metric.ball y (s + δ) := by
          rw [inter_assoc, inter_eq_right.mpr hBys'_sub]
        have hr_eq : (reducedBoundary Q ∩ Metric.ball x (2 * r)) \ Metric.ball y (s + δ) =
            reducedBoundary Q ∩ (Metric.ball x (2 * r) \ Metric.ball y (s + δ)) := by
          ext p; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
        rwa [hl, hr_eq] at hsp
      have htot : perimeter Ωp_t (Metric.ball x (2 * r)) ≤
          perimeter F (Metric.ball x (2 * r)) + ENNReal.ofReal (C_2 * ε₁ * (s + δ) ^ (((N - 1 : ℕ) : ℝ) + α)) := by
        rw [hsplit Ωp_t hΩp_open.measurableSet hΩ_fin, hsplit F hF_meas hF_fin, hred_out, add_right_comm]
        exact add_le_add ham_y le_rfl
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_of_lt hF_fin, ENNReal.ofReal_ne_top⟩) htot
      rwa [ENNReal.toReal_add (ne_of_lt hF_fin) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hreal
    -- Let δ → 0⁺!
    have hcont_rhs : Tendsto (fun δ : ℝ => (perimeter F (Metric.ball x (2 * r))).toReal +
        C_2 * ε₁ * (s + δ) ^ (((N - 1 : ℕ) : ℝ) + α)) (𝓝[>] 0)
        (𝓝 ((perimeter F (Metric.ball x (2 * r))).toReal + C_2 * ε₁ * s ^ (((N - 1 : ℕ) : ℝ) + α))) := by
      have h1 : Tendsto (fun δ : ℝ => s + δ) (𝓝[>] 0) (𝓝 s) := by
        simpa [add_zero] using (tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (h1.rpow_const (Or.inl (ne_of_gt hs))))
    have hreal_lim : (perimeter Ωp_t (Metric.ball x (2 * r))).toReal ≤
        (perimeter F (Metric.ball x (2 * r))).toReal + C_2 * ε₁ * s ^ (((N - 1 : ℕ) : ℝ) + α) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hcont_rhs
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hgap_pos) fun δ ⟨hδ0, hδlt⟩ => hstep_δ δ hδ0 hδlt)
    have hpow_le : s ^ (((N - 1 : ℕ) : ℝ) + α) ≤ ((2 : ℝ) ^ α * r ^ α) * s ^ (N - 1) := by
      rw [Real.rpow_add hs, Real.rpow_natCast]
      have hs_rpow : s ^ α ≤ (2 * r) ^ α := Real.rpow_le_rpow (le_of_lt hs) hs_lt_2r (le_of_lt hα0)
      rw [Real.mul_rpow (by norm_num) (le_of_lt hr)] at hs_rpow
      nlinarith [pow_nonneg (le_of_lt hs) (N - 1)]
    have hreal_final : (perimeter Ωp_t (Metric.ball x (2 * r))).toReal ≤
        (perimeter F (Metric.ball x (2 * r))).toReal + ((2 : ℝ) ^ α * C_2 * ε₁ * r ^ α) * s ^ (N - 1) := by
      nlinarith [hpow_le, mul_nonneg (by linarith : (0 : ℝ) ≤ C_2) (le_of_lt hε₁_pos)]
    rw [← ENNReal.ofReal_toReal (ne_of_lt hΩ_fin), ← ENNReal.ofReal_toReal (ne_of_lt hF_fin),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal_final
  -- Induction across r_k = θ_t^k / 4 for all x ∈ K_t ∩ B(0, 1/4)!
  have hexc_ind : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ k : ℕ,
      minTiltExcess Ωp_t x (θ_t ^ k / 4) ≤ M_0 * ε₁ * (θ_t ^ k / 4) ^ α := by
    intro x ⟨hxK, hx14⟩ k
    induction k with
    | zero =>
      rw [pow_zero]
      have hBx14_sub : Metric.ball x (1 / 4) ⊆ Metric.ball (0 : Euc N) s0 := fun y hy => by
        rw [Metric.mem_ball] at hy ⊢; have : dist x 0 < 1 / 4 := Metric.mem_ball.mp hx14
        linarith [dist_triangle y x 0]
      have h1 := htilt_mono x 0 (1 / 4) s0 eN (by norm_num) hs0_pos hBx14_sub (Metric.ball_subset_ball (by linarith))
      have h2 := hmin_le x (1 / 4) eN (by norm_num) heN_sph
      have hrat : (s0 / (1 / 4)) ^ (N - 1) ≤ (4 : ℝ) ^ (N - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hM0_1 : (4 : ℝ) ^ α * (4 : ℝ) ^ (N - 1) * C_3 ≤ M_0 := by
        rw [hM0_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      have h4α : (4 : ℝ) ^ α * (1 / 4 : ℝ) ^ α = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.one_rpow]
      have hte_nn : 0 ≤ tiltExcess Ωp_t 0 s0 eN := by
        unfold tiltExcess; exact mul_nonneg (mul_nonneg (zpow_nonneg (le_of_lt hs0_pos) _) (by norm_num))
          (integral_nonneg fun _ => sq_nonneg _)
      calc minTiltExcess Ωp_t x (1 / 4) ≤ tiltExcess Ωp_t x (1 / 4) eN := h2
        _ ≤ (s0 / (1 / 4)) ^ (N - 1) * tiltExcess Ωp_t 0 s0 eN := h1
        _ ≤ (4 : ℝ) ^ (N - 1) * (C_3 * ε₁) := mul_le_mul hrat hinit_exc_s0 hte_nn (by positivity)
        _ = ((4 : ℝ) ^ α * (4 : ℝ) ^ (N - 1) * C_3) * ε₁ * (1 / 4 : ℝ) ^ α := by
            have : (4 : ℝ) ^ α * (1 / 4 : ℝ) ^ α = 1 := h4α
            calc (4 : ℝ) ^ (N - 1) * (C_3 * ε₁) = ((4 : ℝ) ^ α * (1 / 4 : ℝ) ^ α) * ((4 : ℝ) ^ (N - 1) * (C_3 * ε₁)) := by
                  rw [this, one_mul]
              _ = ((4 : ℝ) ^ α * (4 : ℝ) ^ (N - 1) * C_3) * ε₁ * (1 / 4 : ℝ) ^ α := by ring
        _ ≤ M_0 * ε₁ * (1 / 4 : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM0_1 (le_of_lt hε₁_pos)) (by positivity)
    | succ k ih =>
      set rk := θ_t ^ k / 4
      have hrk_pos : 0 < rk := by dsimp only [rk]; positivity
      have hrk_le : rk ≤ 1 / 4 := by
        dsimp only [rk]; have : θ_t ^ k ≤ 1 := pow_le_one₀ (le_of_lt hθ_pos) (by linarith); linarith
      have hB2rk : Metric.ball x (2 * rk) ⊆ Metric.ball (0 : Euc N) 1 := fun y hy => by
        rw [Metric.mem_ball] at hy ⊢; have : dist x 0 < 1 / 4 := Metric.mem_ball.mp hx14
        linarith [dist_triangle y x 0]
      have hx_spt : x ∈ sptPerimeter Ωp_t (Metric.ball (0 : Euc N) 1) := by
        refine ⟨Metric.ball_subset_ball (by norm_num) hx14, fun t ht hBt => ?_⟩
        rw [hperim_eq _ Metric.isOpen_ball hBt]
        have hlow := (hAhlf x ⟨hxK, Metric.ball_subset_ball (by norm_num) hx14⟩ t ht hBt).1
        have hpos_r : 0 < ext.C_Ahlf⁻¹ * t ^ (N - 1) := by positivity
        by_contra hle; rw [not_lt, nonpos_iff_eq_zero] at hle
        rw [hle, ENNReal.toReal_zero] at hlow; linarith
      set Λk : ℝ := (2 : ℝ) ^ α * C_2 * ε₁ * rk ^ α
      have hsum_le : minTiltExcess Ωp_t x rk + Λk ≤ ε_it := by
        have hrk_α : rk ^ α ≤ 1 := Real.rpow_le_one (le_of_lt hrk_pos) (by linarith) (le_of_lt hα0)
        have hε_it_bd : ε₁ ≤ ε_it / (2 * (M_0 + (2 : ℝ) ^ α * C_2)) :=
          le_trans hε₁_le hε_a_it
        have h1 : (M_0 + (2 : ℝ) ^ α * C_2) * ε₁ ≤ ε_it / 2 := by
          have := mul_le_mul_of_nonneg_left hε_it_bd (by positivity : 0 ≤ M_0 + (2 : ℝ) ^ α * C_2)
          have hden : 0 < M_0 + (2 : ℝ) ^ α * C_2 := by positivity
          have hrew : (M_0 + (2 : ℝ) ^ α * C_2) * (ε_it / (2 * (M_0 + (2 : ℝ) ^ α * C_2))) = ε_it / 2 := by
            field_simp [ne_of_gt hden]
          linarith
        dsimp only [Λk]
        have hM0_ε_nn : 0 ≤ M_0 * ε₁ := mul_nonneg (by linarith) (le_of_lt hε₁_pos)
        have hC2_ε_nn : 0 ≤ (2 : ℝ) ^ α * C_2 * ε₁ := by positivity
        nlinarith [ih]
      have hstep := hgnr Ωp_t x rk Λk hrk_pos (by dsimp only [Λk]; positivity) hB2rk hΩp_open.measurableSet
        hx_spt (hloc_am x rk hrk_pos hB2rk) hsum_le
      have hpow_succ : θ_t ^ (k + 1) / 4 = θ_t * rk := by dsimp only [rk]; rw [pow_succ]; ring
      rw [hpow_succ]
      have hM0_2 : 2 * C_θ * (2 : ℝ) ^ α * C_2 * θ_t ^ (-α) ≤ M_0 := by
        rw [hM0_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hrpow_mul : (θ_t * rk) ^ α = θ_t ^ α * rk ^ α := Real.mul_rpow (le_of_lt hθ_pos) (le_of_lt hrk_pos)
      have hCθ_bd : C_θ * Λk ≤ (1 / 2) * M_0 * ε₁ * (θ_t * rk) ^ α := by
        dsimp only [Λk]; rw [hrpow_mul]
        have h1 := mul_le_mul_of_nonneg_right hM0_2 (Real.rpow_nonneg (le_of_lt hθ_pos) α)
        have hcancel : θ_t ^ (-α) * θ_t ^ α = 1 := by
          rw [← Real.rpow_add hθ_pos, neg_add_cancel, Real.rpow_zero]
        have h2 : 2 * C_θ * (2 : ℝ) ^ α * C_2 ≤ M_0 * θ_t ^ α := by
          have hrew : 2 * C_θ * (2 : ℝ) ^ α * C_2 * θ_t ^ (-α) * θ_t ^ α = 2 * C_θ * (2 : ℝ) ^ α * C_2 := by
            rw [mul_assoc, hcancel, mul_one]
          linarith
        nlinarith [mul_pos hε₁_pos (Real.rpow_pos_of_pos hrk_pos α)]
      have hgnr_bd : ext.C_gnr * θ_t ^ 2 * minTiltExcess Ωp_t x rk ≤ (1 / 2) * M_0 * ε₁ * (θ_t * rk) ^ α := by
        rw [hrpow_mul]
        calc ext.C_gnr * θ_t ^ 2 * minTiltExcess Ωp_t x rk
            ≤ ((1 / 2) * θ_t ^ α) * (M_0 * ε₁ * rk ^ α) :=
              mul_le_mul hθ_contr ih (le_csInf ⟨tiltExcess Ωp_t x rk eN, eN, heN_sph, rfl⟩
                (by rintro _ ⟨u, _, rfl⟩; unfold tiltExcess
                    exact mul_nonneg (mul_nonneg (zpow_nonneg (le_of_lt hrk_pos) _) (by norm_num))
                      (integral_nonneg fun _ => sq_nonneg _))) (by positivity)
          _ = (1 / 2) * M_0 * ε₁ * (θ_t ^ α * rk ^ α) := by ring
      linarith
  -- Interpolate to all r ∈ (0, 1/4]!
  have hexc_all : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      minTiltExcess Ωp_t x r ≤ C_4 * ε₁ * r ^ α := by
    intro x hx r hr hr14
    -- Pick k : ℕ with θ_t^(k+1) / 4 < r ≤ θ_t^k / 4
    have hex_k : ∃ k : ℕ, θ_t ^ (k + 1) / 4 < r ∧ r ≤ θ_t ^ k / 4 := by
      have hlim0 : Tendsto (fun k : ℕ => θ_t ^ k / 4) atTop (𝓝 0) := by
        simpa [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hθ_pos) (by linarith)).div_const 4
      obtain ⟨K, hK⟩ := (hlim0.eventually (gt_mem_nhds hr)).exists
      have hne_set : { n : ℕ | θ_t ^ n / 4 < r }.Nonempty := ⟨K, hK⟩
      let m := Nat.find hne_set
      have hm_lt : θ_t ^ m / 4 < r := Nat.find_spec hne_set
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, pow_zero] at hm_lt; linarith
      refine ⟨m - 1, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel hm_pos]
      · exact not_lt.mp (Nat.find_min hne_set (Nat.sub_lt hm_pos zero_lt_one))
    obtain ⟨k, hk_lo, hk_hi⟩ := hex_k
    set rk := θ_t ^ k / 4
    have hrk_pos : 0 < rk := by dsimp only [rk]; positivity
    have hrk_le14 : rk ≤ 1 / 4 := by
      dsimp only [rk]
      have h1 : θ_t ^ k ≤ 1 := pow_le_one₀ (le_of_lt hθ_pos) (by linarith : θ_t ≤ 1)
      linarith
    have hBrk_sub : Metric.ball x rk ⊆ Metric.ball (0 : Euc N) 1 := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢
      have : dist x 0 < 1 / 4 := Metric.mem_ball.mp hx.2
      linarith [dist_triangle y x 0]
    have hmin_mono : minTiltExcess Ωp_t x r ≤ (rk / r) ^ (N - 1) * minTiltExcess Ωp_t x rk := by
      -- For every u ∈ S^{N-1}, minTiltExcess x r ≤ tiltExcess x r u ≤ (rk/r)^{N-1} tiltExcess x rk u!
      have hne : ((fun u => tiltExcess Ωp_t x rk u) '' Metric.sphere (0 : Euc N) 1).Nonempty :=
        ⟨tiltExcess Ωp_t x rk eN, eN, heN_sph, rfl⟩
      have hle_all : ∀ u ∈ Metric.sphere (0 : Euc N) 1,
          minTiltExcess Ωp_t x r / (rk / r) ^ (N - 1) ≤ tiltExcess Ωp_t x rk u := fun u hu => by
        rw [div_le_iff₀ (pow_pos (div_pos hrk_pos hr) (N - 1))]
        rw [mul_comm]
        exact le_trans (hmin_le x r u hr hu) (htilt_mono x x r rk u hr hrk_pos (Metric.ball_subset_ball hk_hi) hBrk_sub)
      have h1 : minTiltExcess Ωp_t x r / (rk / r) ^ (N - 1) ≤ minTiltExcess Ωp_t x rk :=
        le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact hle_all u hu)
      rwa [div_le_iff₀ (pow_pos (div_pos hrk_pos hr) (N - 1)), mul_comm] at h1
    have hrat_le : rk / r ≤ θ_t⁻¹ := by
      rw [div_le_iff₀ hr]; have h1 : θ_t * rk = θ_t ^ (k + 1) / 4 := by dsimp only [rk]; rw [pow_succ]; ring
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hk_lo) (inv_nonneg.mpr (le_of_lt hθ_pos))
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hθ_pos), one_mul] at h2; linarith
    have hrk_le_r : rk ^ α ≤ θ_t ^ (-α) * r ^ α := by
      have h1 : rk ≤ θ_t⁻¹ * r := (div_le_iff₀ hr).mp hrat_le
      calc rk ^ α ≤ (θ_t⁻¹ * r) ^ α := Real.rpow_le_rpow (le_of_lt hrk_pos) h1 (le_of_lt hα0)
        _ = θ_t ^ (-α) * r ^ α := by rw [Real.mul_rpow (by positivity) (le_of_lt hr), Real.inv_rpow (le_of_lt hθ_pos), Real.rpow_neg (le_of_lt hθ_pos)]
    have hpow_rat : (rk / r) ^ (N - 1) ≤ θ_t ^ (-(N - 1 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hθ_pos), show ((N - 1 : ℝ)) = ((N - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one], Real.rpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hrat_le (N - 1)
    have hrpow_comb : θ_t ^ (-(N - 1 : ℝ)) * θ_t ^ (-α) = θ_t ^ (-(N - 1 : ℝ) - α) := by
      rw [← Real.rpow_add hθ_pos]; congr 1
    have hmin_nn : 0 ≤ minTiltExcess Ωp_t x rk :=
      le_csInf ⟨tiltExcess Ωp_t x rk eN, eN, heN_sph, rfl⟩ fun _ ⟨u, _, hu⟩ => by
        rw [← hu]; unfold tiltExcess
        exact mul_nonneg (mul_nonneg (zpow_nonneg (le_of_lt hrk_pos) _) (by norm_num)) (integral_nonneg fun _ => sq_nonneg _)
    calc minTiltExcess Ωp_t x r
        ≤ (rk / r) ^ (N - 1) * minTiltExcess Ωp_t x rk := hmin_mono
      _ ≤ θ_t ^ (-(N - 1 : ℝ)) * (M_0 * ε₁ * rk ^ α) :=
          mul_le_mul hpow_rat (hexc_ind x hx k) hmin_nn (Real.rpow_nonneg (le_of_lt hθ_pos) _)
      _ ≤ θ_t ^ (-(N - 1 : ℝ)) * (M_0 * ε₁ * (θ_t ^ (-α) * r ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrk_le_r (by positivity)) (Real.rpow_nonneg (le_of_lt hθ_pos) _)
      _ = C_4 * ε₁ * r ^ α := by rw [hC4_eq, ← hrpow_comb]; ring
  -- (2c) Comparable-radius Cauchy sequence → limit unit normal ν_lim with C^{0, α/2} Hölder bound!
  -- Near-optimal normal selector ν_sel x r ∈ S^{N-1}
  have hex_sel : ∀ (x : Euc N) (r : ℝ), x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) → 0 < r → r ≤ 1 / 4 →
      ∃ ν ∈ Metric.sphere (0 : Euc N) 1, tiltExcess Ωp_t x r ν ≤ (C_4 + 1) * ε₁ * r ^ α := by
    intro x r hx hr hr14
    have h1 := hexc_all x hx r hr hr14
    have hlt : minTiltExcess Ωp_t x r < (C_4 + 1) * ε₁ * r ^ α := by
      have hpos : 0 < ε₁ * r ^ α := mul_pos hε₁_pos (Real.rpow_pos_of_pos hr α)
      linarith
    have hne : ((fun u => tiltExcess Ωp_t x r u) '' Metric.sphere (0 : Euc N) 1).Nonempty :=
      ⟨tiltExcess Ωp_t x r eN, eN, heN_sph, rfl⟩
    obtain ⟨_, ⟨ν, hν, rfl⟩, hν_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨ν, hν, le_of_lt hν_lt⟩
  let ν_sel : Euc N → ℝ → Euc N := fun x r =>
    if h : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) ∧ 0 < r ∧ r ≤ 1 / 4 then
      Classical.choose (hex_sel x r h.1 h.2.1 h.2.2)
    else eN
  have hν_sel_spec : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      ‖ν_sel x r‖ = 1 ∧ tiltExcess Ωp_t x r (ν_sel x r) ≤ (C_4 + 1) * ε₁ * r ^ α := fun x hx r hr hr14 => by
    have h : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) ∧ 0 < r ∧ r ≤ 1 / 4 := ⟨hx, hr, hr14⟩
    dsimp only [ν_sel]; simp only [h]
    have hs := Classical.choose_spec (hex_sel x r hx hr hr14)
    exact ⟨by simpa [Metric.mem_sphere] using hs.1, hs.2⟩
  -- Core two-vector averaging comparison lemma on any ball B(z, t) ⊆ B(x₁, r₁) ∩ B(x₂, r₂) with z ∈ K_t ∩ B(0, 3/4):
  have havg_cmp : ∀ (z x₁ x₂ : Euc N) (t r₁ r₂ : ℝ) (u₁ u₂ : Euc N),
      z ∈ K_t ∩ Metric.ball (0 : Euc N) (3 / 4) → 0 < t → 0 < r₁ → 0 < r₂ →
      Metric.ball z t ⊆ Metric.ball x₁ r₁ → Metric.ball z t ⊆ Metric.ball x₂ r₂ →
      Metric.ball x₁ r₁ ⊆ Metric.ball (0 : Euc N) 1 → Metric.ball x₂ r₂ ⊆ Metric.ball (0 : Euc N) 1 →
      ‖u₁ - u₂‖ ^ 2 ≤ 4 * ext.C_Ahlf *
        ((r₁ / t) ^ (N - 1) * tiltExcess Ωp_t x₁ r₁ u₁ + (r₂ / t) ^ (N - 1) * tiltExcess Ωp_t x₂ r₂ u₂) := by
    intro z x₁ x₂ t r₁ r₂ u₁ u₂ hz ht hr₁ hr₂ h1 h2 h1B h2B
    have hBt_sub : Metric.ball z t ⊆ Metric.ball (0 : Euc N) 1 := h1.trans h1B
    have hperim_t : perimeter Ωp_t (Metric.ball z t) = hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball z t) :=
      ext.afp00_degiorgi_perim Ωp_t _ Metric.isOpen_ball hΩp_open.measurableSet
        (by rw [hperim_eq _ Metric.isOpen_ball hBt_sub]
            exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hBt_sub)) hK_fin1)
    have hμ_fin : hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball z t) < ⊤ := by
      rw [← hperim_t, hperim_eq _ Metric.isOpen_ball hBt_sub]
      exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hBt_sub)) hK_fin1
    have hμ_low : ext.C_Ahlf⁻¹ * t ^ (N - 1) ≤ (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball z t)).toReal := by
      rw [← hperim_t, hperim_eq _ Metric.isOpen_ball hBt_sub]; exact (hAhlf z hz t ht hBt_sub).1
    have hint_u : ∀ u : Euc N, IntegrableOn (fun y => ‖innerUnitNormal Ωp_t y - u‖ ^ 2)
        (reducedBoundary Ωp_t ∩ Metric.ball z t) (hausdorffEuc (N - 1)) := fun u => by
      refine (integrableOn_const (ne_of_lt hμ_fin) (C := (1 + ‖u‖) ^ 2)).mono'
        (((hnorm_aem _ Metric.isOpen_ball hBt_sub).sub aestronglyMeasurable_const).norm.pow 2) ?_
      filter_upwards [hnorm_unit_ae _ Metric.isOpen_ball hBt_sub] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : ‖innerUnitNormal Ωp_t y - u‖ ≤ 1 + ‖u‖ := le_trans (norm_sub_le _ _) (by linarith)
      nlinarith [norm_nonneg (innerUnitNormal Ωp_t y - u)]
    have hpt : ∀ y : Euc N, ‖u₁ - u₂‖ ^ 2 ≤ 2 * ‖innerUnitNormal Ωp_t y - u₁‖ ^ 2 + 2 * ‖innerUnitNormal Ωp_t y - u₂‖ ^ 2 := fun y => by
      have htri : ‖u₁ - u₂‖ ≤ ‖innerUnitNormal Ωp_t y - u₁‖ + ‖innerUnitNormal Ωp_t y - u₂‖ := by
        have hre : u₁ - u₂ = -(innerUnitNormal Ωp_t y - u₁) + (innerUnitNormal Ωp_t y - u₂) := by abel
        calc ‖u₁ - u₂‖ ≤ ‖-(innerUnitNormal Ωp_t y - u₁)‖ + ‖innerUnitNormal Ωp_t y - u₂‖ := by rw [hre]; exact norm_add_le _ _
          _ = _ := by rw [norm_neg]
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (innerUnitNormal Ωp_t y - u₁), norm_nonneg (innerUnitNormal Ωp_t y - u₂),
        sq_nonneg (‖innerUnitNormal Ωp_t y - u₁‖ - ‖innerUnitNormal Ωp_t y - u₂‖)]
    have hint_le : (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball z t)).toReal * ‖u₁ - u₂‖ ^ 2 ≤
        2 * (∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₁‖ ^ 2 ∂hausdorffEuc (N - 1)) +
        2 * (∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₂‖ ^ 2 ∂hausdorffEuc (N - 1)) := by
      have h1 := integral_mono (integrableOn_const (ne_of_lt hμ_fin))
        (((hint_u u₁).const_mul 2).add ((hint_u u₂).const_mul 2)) hpt
      dsimp only [Pi.add_apply] at h1
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, integral_add ((hint_u u₁).const_mul 2) ((hint_u u₂).const_mul 2),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have ht1 : (∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₁‖ ^ 2 ∂hausdorffEuc (N - 1)) =
        2 * t ^ (N - 1) * tiltExcess Ωp_t z t u₁ := by
      unfold tiltExcess
      have hpow : t ^ (N - 1) * t ^ (1 - (N : ℤ)) = 1 := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ht))]
      calc (∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₁‖ ^ 2 ∂hausdorffEuc (N - 1))
          = (t ^ (N - 1) * t ^ (1 - (N : ℤ))) *
              ∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₁‖ ^ 2 ∂hausdorffEuc (N - 1) := by
            rw [hpow, one_mul]
        _ = 2 * t ^ (N - 1) * (t ^ (1 - (N : ℤ)) * (1 / 2) *
              ∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₁‖ ^ 2 ∂hausdorffEuc (N - 1)) := by ring
    have ht2 : (∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₂‖ ^ 2 ∂hausdorffEuc (N - 1)) =
        2 * t ^ (N - 1) * tiltExcess Ωp_t z t u₂ := by
      unfold tiltExcess
      have hpow : t ^ (N - 1) * t ^ (1 - (N : ℤ)) = 1 := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ht))]
      calc (∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₂‖ ^ 2 ∂hausdorffEuc (N - 1))
          = (t ^ (N - 1) * t ^ (1 - (N : ℤ))) *
              ∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₂‖ ^ 2 ∂hausdorffEuc (N - 1) := by
            rw [hpow, one_mul]
        _ = 2 * t ^ (N - 1) * (t ^ (1 - (N : ℤ)) * (1 / 2) *
              ∫ y in reducedBoundary Ωp_t ∩ Metric.ball z t, ‖innerUnitNormal Ωp_t y - u₂‖ ^ 2 ∂hausdorffEuc (N - 1)) := by ring
    rw [ht1, ht2] at hint_le
    have hlow_mul : (ext.C_Ahlf⁻¹ * t ^ (N - 1)) * ‖u₁ - u₂‖ ^ 2 ≤
        4 * t ^ (N - 1) * (tiltExcess Ωp_t z t u₁ + tiltExcess Ωp_t z t u₂) :=
      le_trans (mul_le_mul_of_nonneg_right hμ_low (sq_nonneg _)) (by linarith)
    have hdiv : ‖u₁ - u₂‖ ^ 2 ≤ 4 * ext.C_Ahlf * (tiltExcess Ωp_t z t u₁ + tiltExcess Ωp_t z t u₂) := by
      have hmul := mul_le_mul_of_nonneg_left hlow_mul (by positivity : 0 ≤ ext.C_Ahlf * (t ^ (N - 1))⁻¹)
      have hl : ext.C_Ahlf * (t ^ (N - 1))⁻¹ * (ext.C_Ahlf⁻¹ * t ^ (N - 1) * ‖u₁ - u₂‖ ^ 2) = ‖u₁ - u₂‖ ^ 2 := by
        field_simp [ne_of_gt hCA_pos, ne_of_gt (pow_pos ht (N - 1))]
      have hr : ext.C_Ahlf * (t ^ (N - 1))⁻¹ * (4 * t ^ (N - 1) * (tiltExcess Ωp_t z t u₁ + tiltExcess Ωp_t z t u₂)) =
          4 * ext.C_Ahlf * (tiltExcess Ωp_t z t u₁ + tiltExcess Ωp_t z t u₂) := by
        field_simp [ne_of_gt (pow_pos ht (N - 1))]
      linarith
    have hm1 := htilt_mono z x₁ t r₁ u₁ ht hr₁ h1 h1B
    have hm2 := htilt_mono z x₂ t r₂ u₂ ht hr₂ h2 h2B
    nlinarith
  -- Comparable-radius bound: ‖ν_sel x r - ν_sel x s‖ ≤ C_5 * √ε₁ * r^{α/2} for s ∈ [r/2, r]
  have hcomp_rad : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ r s : ℝ,
      0 < r → r ≤ 1 / 4 → r / 2 ≤ s → s ≤ r →
      ‖ν_sel x r - ν_sel x s‖ ≤ C_5 * Real.sqrt ε₁ * r ^ (α / 2) := by
    intro x hx r s hr hr14 hs_lo hs_hi
    have hs : 0 < s := by linarith
    have hB_sub : Metric.ball x r ⊆ Metric.ball (0 : Euc N) 1 := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢; have : dist x 0 < 1 / 4 := Metric.mem_ball.mp hx.2; linarith [dist_triangle y x 0]
    have hcmp := havg_cmp x x x s r s (ν_sel x r) (ν_sel x s)
      ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩ hs hr hs (Metric.ball_subset_ball hs_hi) subset_rfl
      hB_sub ((Metric.ball_subset_ball hs_hi).trans hB_sub)
    rw [div_self (ne_of_gt hs), one_pow, one_mul] at hcmp
    have hrat : (r / s) ^ (N - 1) ≤ (2 : ℝ) ^ (N - 1) :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hs).mpr (by linarith)) _
    have h1 := (hν_sel_spec x hx r hr hr14).2
    have h2 := (hν_sel_spec x hx s hs (le_trans hs_hi hr14)).2
    have hs_rpow : s ^ α ≤ r ^ α := Real.rpow_le_rpow (le_of_lt hs) hs_hi (le_of_lt hα0)
    have h2' : tiltExcess Ωp_t x s (ν_sel x s) ≤ (C_4 + 1) * ε₁ * r ^ α :=
      le_trans h2 (mul_le_mul_of_nonneg_left hs_rpow (mul_nonneg (by linarith [hC4_ge1]) (le_of_lt hε₁_pos)))
    have h1_nn : 0 ≤ tiltExcess Ωp_t x r (ν_sel x r) := by
      unfold tiltExcess; exact mul_nonneg (mul_nonneg (zpow_nonneg (le_of_lt hr) _) (by norm_num)) (integral_nonneg fun _ => sq_nonneg _)
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num)
    have hsq : ‖ν_sel x r - ν_sel x s‖ ^ 2 ≤ (C_5 * Real.sqrt ε₁ * r ^ (α / 2)) ^ 2 := by
      have hC5_sq : C_5 ^ 2 = 4 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * (2 * (C_4 + 1)) := by
        rw [hC5_eq]
        exact Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCA_pos)) (by positivity))
          (by linarith [hC4_ge1]))
      have hr_sq : (r ^ (α / 2)) ^ 2 = r ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr)]; congr 1; ring
      rw [mul_pow, mul_pow, hC5_sq, Real.sq_sqrt (le_of_lt hε₁_pos), hr_sq]
      have hterm1 : (r / s) ^ (N - 1) * tiltExcess Ωp_t x r (ν_sel x r) ≤ (2 : ℝ) ^ (N - 1) * ((C_4 + 1) * ε₁ * r ^ α) :=
        mul_le_mul hrat h1 h1_nn (by positivity)
      have hterm2 : tiltExcess Ωp_t x s (ν_sel x s) ≤ (2 : ℝ) ^ (N - 1) * ((C_4 + 1) * ε₁ * r ^ α) :=
        le_trans h2' (le_mul_of_one_le_left
          (mul_nonneg (mul_nonneg (by linarith [hC4_ge1]) (le_of_lt hε₁_pos)) (Real.rpow_nonneg (le_of_lt hr) α)) h2N)
      calc ‖ν_sel x r - ν_sel x s‖ ^ 2
          ≤ 4 * ext.C_Ahlf * ((r / s) ^ (N - 1) * tiltExcess Ωp_t x r (ν_sel x r) + tiltExcess Ωp_t x s (ν_sel x s)) := hcmp
        _ ≤ 4 * ext.C_Ahlf * ((2 : ℝ) ^ (N - 1) * ((C_4 + 1) * ε₁ * r ^ α) + (2 : ℝ) ^ (N - 1) * ((C_4 + 1) * ε₁ * r ^ α)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
        _ = 4 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * (2 * (C_4 + 1)) * ε₁ * r ^ α := by ring
    nlinarith [norm_nonneg (ν_sel x r - ν_sel x s), mul_nonneg (mul_nonneg (le_of_lt hC5_pos) (Real.sqrt_nonneg ε₁))
      (Real.rpow_nonneg (le_of_lt hr) (α / 2))]
  -- Construct Cauchy limit normal ν_lim x = lim_{k → ∞} ν_sel x (2^{-k} / 4) for x ∈ K_t ∩ B(0, 1/4)!
  have hcauchy_dyad : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
      ∃ v : Euc N, Tendsto (fun k : ℕ => ν_sel x ((1 / 2 : ℝ) ^ k / 4)) atTop (𝓝 v) ∧
        ‖v‖ = 1 ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ‖v - ν_sel x r‖ ≤ C_6 * Real.sqrt ε₁ * r ^ (α / 2) := by
    intro x hx
    let seq : ℕ → Euc N := fun k => ν_sel x ((1 / 2 : ℝ) ^ k / 4)
    have hstep : ∀ k : ℕ, dist (seq k) (seq (k + 1)) ≤
        (C_5 * Real.sqrt ε₁ * (1 / 4 : ℝ) ^ (α / 2)) * ((1 / 2 : ℝ) ^ (α / 2)) ^ k := fun k => by
      rw [dist_eq_norm]
      have h1 := hcomp_rad x hx ((1 / 2 : ℝ) ^ k / 4) ((1 / 2 : ℝ) ^ (k + 1) / 4)
        (by positivity) (by have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)
        (by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])
        (by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])
      have hpow : ((1 / 2 : ℝ) ^ k / 4) ^ (α / 2) = (1 / 4 : ℝ) ^ (α / 2) * ((1 / 2 : ℝ) ^ (α / 2)) ^ k := by
        rw [show (1 / 2 : ℝ) ^ k / 4 = (1 / 4) * (1 / 2) ^ k by ring, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (α / 2)), ← Real.rpow_natCast (1 / 2 : ℝ),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ)]
      rw [hpow] at h1; linarith
    have hcau : CauchySeq seq := cauchySeq_of_le_geometric ((1 / 2 : ℝ) ^ (α / 2))
      (C_5 * Real.sqrt ε₁ * (1 / 4 : ℝ) ^ (α / 2)) h2α_lt hstep
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcau
    have hv_norm : ‖v‖ = 1 := by
      have h1 : Tendsto (fun k => ‖seq k‖) atTop (𝓝 ‖v‖) := hv.norm
      have hconst : (fun k => ‖seq k‖) = fun _ => (1 : ℝ) := funext fun k =>
        (hν_sel_spec x hx ((1 / 2 : ℝ) ^ k / 4) (by positivity)
          (by have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)).1
      rw [hconst] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    refine ⟨v, hv, hv_norm, fun r hr hr14 => ?_⟩
    -- Build geometric chain starting from r: r_m := (1/2)^m * r → 0!
    -- Wait: compare ν_sel x r with ν_sel x ((1/2)^k / 4) directly via geometric tail from k where (1/2)^{k+1}/4 < r ≤ (1/2)^k/4!
    have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / 4 < r ∧ r ≤ (1 / 2 : ℝ) ^ k / 4 := by
      have hlim0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k / 4) atTop (𝓝 0) := by
        simpa [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).div_const 4
      obtain ⟨K, hK⟩ := (hlim0.eventually (gt_mem_nhds hr)).exists
      have hex_n : ∃ n : ℕ, (1 / 2 : ℝ) ^ n / 4 < r := ⟨K, hK⟩
      let m := Nat.find hex_n
      have hm_lt : (1 / 2 : ℝ) ^ m / 4 < r := Nat.find_spec hex_n
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, pow_zero] at hm_lt; linarith
      refine ⟨m - 1, ?_, not_lt.mp (Nat.find_min hex_n (Nat.sub_lt hm_pos zero_lt_one))⟩
      rwa [show m - 1 + 1 = m by omega]
    obtain ⟨k, hk_lo, hk_hi⟩ := hex_k
    -- Bound ‖v - seq (k + 1)‖ via dist_le_of_le_geometric_of_tendsto and ‖seq (k + 1) - ν_sel x r‖ via hcomp_rad!
    have htail : dist (seq (k + 1)) v ≤
        (C_5 * Real.sqrt ε₁ * ((1 / 2 : ℝ) ^ (k + 1) / 4) ^ (α / 2)) / (1 - (1 / 2 : ℝ) ^ (α / 2)) := by
      have h1 := dist_le_of_le_geometric_of_tendsto ((1 / 2 : ℝ) ^ (α / 2))
        (C_5 * Real.sqrt ε₁ * (1 / 4 : ℝ) ^ (α / 2)) h2α_lt hstep hv (k + 1)
      have hpow : ((1 / 2 : ℝ) ^ (k + 1) / 4) ^ (α / 2) = (1 / 4 : ℝ) ^ (α / 2) * ((1 / 2 : ℝ) ^ (α / 2)) ^ (k + 1) := by
        rw [show (1 / 2 : ℝ) ^ (k + 1) / 4 = (1 / 4) * (1 / 2) ^ (k + 1) by ring, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (α / 2)), ← Real.rpow_natCast (1 / 2 : ℝ),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm ((k + 1 : ℕ) : ℝ)]
      rw [hpow]; convert h1 using 1; ring
    have hhead : ‖ν_sel x r - seq (k + 1)‖ ≤ C_5 * Real.sqrt ε₁ * r ^ (α / 2) :=
      hcomp_rad x hx r ((1 / 2 : ℝ) ^ (k + 1) / 4) hr hr14 (by rw [pow_succ]; linarith) (le_of_lt hk_lo)
    have htail_r : dist (seq (k + 1)) v ≤
        (C_5 * Real.sqrt ε₁ * r ^ (α / 2)) / (1 - (1 / 2 : ℝ) ^ (α / 2)) := by
      have hrpow_le : ((1 / 2 : ℝ) ^ (k + 1) / 4) ^ (α / 2) ≤ r ^ (α / 2) :=
        Real.rpow_le_rpow (by positivity) (le_of_lt hk_lo) (by positivity)
      exact le_trans htail (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (by linarith))
    have htri : ‖v - ν_sel x r‖ ≤ ‖ν_sel x r - seq (k + 1)‖ + dist (seq (k + 1)) v := by
      rw [dist_eq_norm, norm_sub_rev (seq (k + 1)) v, norm_sub_rev (ν_sel x r) (seq (k + 1))]
      have hre : v - ν_sel x r = (v - seq (k + 1)) + (seq (k + 1) - ν_sel x r) := by abel
      rw [hre]; linarith [norm_add_le (v - seq (k + 1)) (seq (k + 1) - ν_sel x r)]
    have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ (α / 2) := sub_pos.mpr h2α_lt
    have hden_le1 : 1 - (1 / 2 : ℝ) ^ (α / 2) ≤ 1 := by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (α / 2)]
    have h1_le_inv : C_5 * Real.sqrt ε₁ * r ^ (α / 2) ≤
        (C_5 * Real.sqrt ε₁ * r ^ (α / 2)) / (1 - (1 / 2 : ℝ) ^ (α / 2)) := by
      have hnn : 0 ≤ C_5 * Real.sqrt ε₁ * r ^ (α / 2) :=
        mul_nonneg (mul_nonneg (le_of_lt hC5_pos) (Real.sqrt_nonneg ε₁)) (Real.rpow_nonneg (le_of_lt hr) (α / 2))
      exact (le_div_iff₀ hden_pos).mpr (by nlinarith)
    calc ‖v - ν_sel x r‖ ≤ C_5 * Real.sqrt ε₁ * r ^ (α / 2) +
            (C_5 * Real.sqrt ε₁ * r ^ (α / 2)) / (1 - (1 / 2 : ℝ) ^ (α / 2)) := by linarith
      _ ≤ 2 * ((C_5 * Real.sqrt ε₁ * r ^ (α / 2)) / (1 - (1 / 2 : ℝ) ^ (α / 2))) := by linarith
      _ = C_6 * Real.sqrt ε₁ * r ^ (α / 2) := by rw [hC6_eq]; ring
  let ν_lim : Euc N → Euc N := fun x =>
    if h : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) then Classical.choose (hcauchy_dyad x h) else eN
  have hν_lim_spec : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
      ‖ν_lim x‖ = 1 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ‖ν_lim x - ν_sel x r‖ ≤ C_6 * Real.sqrt ε₁ * r ^ (α / 2) :=
    fun x hx => by
      dsimp only [ν_lim]; simp only [hx, ↓reduceDIte]
      have hs := Classical.choose_spec (hcauchy_dyad x hx)
      exact ⟨hs.2.1, hs.2.2⟩
  -- Tilt excess at ν_lim x: ≤ C_7 * ε₁ * r^α
  have hν_lim_tilt : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      tiltExcess Ωp_t x r (ν_lim x) ≤ C_7 * ε₁ * r ^ α := by
    intro x hx r hr hr14
    have hBr_sub : Metric.ball x r ⊆ Metric.ball (0 : Euc N) 1 := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢; have : dist x 0 < 1 / 4 := Metric.mem_ball.mp hx.2; linarith [dist_triangle y x 0]
    have hperim_r : perimeter Ωp_t (Metric.ball x r) = hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x r) :=
      ext.afp00_degiorgi_perim Ωp_t _ Metric.isOpen_ball hΩp_open.measurableSet
        (by rw [hperim_eq _ Metric.isOpen_ball hBr_sub]
            exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hBr_sub)) hK_fin1)
    have hμ_fin : hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x r) < ⊤ := by
      rw [← hperim_r, hperim_eq _ Metric.isOpen_ball hBr_sub]
      exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hBr_sub)) hK_fin1
    have hμ_up : (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x r)).toReal ≤ ext.C_Ahlf * r ^ (N - 1) := by
      rw [← hperim_r, hperim_eq _ Metric.isOpen_ball hBr_sub]
      exact (hAhlf x ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩ r hr hBr_sub).2
    have hint_u : ∀ u : Euc N, IntegrableOn (fun y => ‖innerUnitNormal Ωp_t y - u‖ ^ 2)
        (reducedBoundary Ωp_t ∩ Metric.ball x r) (hausdorffEuc (N - 1)) := fun u => by
      refine (integrableOn_const (ne_of_lt hμ_fin) (C := (1 + ‖u‖) ^ 2)).mono'
        (((hnorm_aem _ Metric.isOpen_ball hBr_sub).sub aestronglyMeasurable_const).norm.pow 2) ?_
      filter_upwards [hnorm_unit_ae _ Metric.isOpen_ball hBr_sub] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : ‖innerUnitNormal Ωp_t y - u‖ ≤ 1 + ‖u‖ := le_trans (norm_sub_le _ _) (by linarith)
      nlinarith [norm_nonneg (innerUnitNormal Ωp_t y - u)]
    have hpt : ∀ y : Euc N, ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ≤
        2 * ‖innerUnitNormal Ωp_t y - ν_sel x r‖ ^ 2 + 2 * ‖ν_lim x - ν_sel x r‖ ^ 2 := fun y => by
      have htri : ‖innerUnitNormal Ωp_t y - ν_lim x‖ ≤ ‖innerUnitNormal Ωp_t y - ν_sel x r‖ + ‖ν_lim x - ν_sel x r‖ := by
        have hre : innerUnitNormal Ωp_t y - ν_lim x = (innerUnitNormal Ωp_t y - ν_sel x r) - (ν_lim x - ν_sel x r) := by abel
        rw [hre]; exact norm_sub_le _ _
      nlinarith [norm_nonneg (innerUnitNormal Ωp_t y - ν_lim x), norm_nonneg (innerUnitNormal Ωp_t y - ν_sel x r),
        norm_nonneg (ν_lim x - ν_sel x r), sq_nonneg (‖innerUnitNormal Ωp_t y - ν_sel x r‖ - ‖ν_lim x - ν_sel x r‖)]
    have hint_le : (∫ y in reducedBoundary Ωp_t ∩ Metric.ball x r, ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤
        2 * (∫ y in reducedBoundary Ωp_t ∩ Metric.ball x r, ‖innerUnitNormal Ωp_t y - ν_sel x r‖ ^ 2 ∂hausdorffEuc (N - 1)) +
        2 * (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x r)).toReal * ‖ν_lim x - ν_sel x r‖ ^ 2 := by
      have h1 := integral_mono (hint_u (ν_lim x))
        (((hint_u (ν_sel x r)).const_mul 2).add (integrableOn_const (ne_of_lt hμ_fin))) hpt
      dsimp only [Pi.add_apply] at h1
      rw [integral_add ((hint_u (ν_sel x r)).const_mul 2) (integrableOn_const (ne_of_lt hμ_fin)),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at h1
      linarith
    have hpow : r ^ (1 - (N : ℤ)) * r ^ (N - 1) = 1 := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hr))]
    have hdiff_sq : ‖ν_lim x - ν_sel x r‖ ^ 2 ≤ C_6 ^ 2 * ε₁ * r ^ α := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ((hν_lim_spec x hx).2 r hr hr14) 2
      have hr_sq : (r ^ (α / 2)) ^ 2 = r ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr)]; congr 1; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hε₁_pos), hr_sq] at h1; exact h1
    have hC7_ge : 2 * (C_4 + 1) + ext.C_Ahlf * C_6 ^ 2 ≤ C_7 := hC7_ge_expr
    unfold tiltExcess
    calc r ^ (1 - (N : ℤ)) * (1 / 2) *
            ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x r, ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1)
        ≤ 2 * tiltExcess Ωp_t x r (ν_sel x r) +
            r ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x r)).toReal *
              ‖ν_lim x - ν_sel x r‖ ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ r ^ (1 - (N : ℤ)) * (1 / 2))
          unfold tiltExcess; linarith
      _ ≤ 2 * ((C_4 + 1) * ε₁ * r ^ α) + ext.C_Ahlf * (C_6 ^ 2 * ε₁ * r ^ α) := by
          have h1 := (hν_sel_spec x hx r hr hr14).2
          have h2 : r ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x r)).toReal ≤ ext.C_Ahlf := by
            calc r ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x r)).toReal
                ≤ r ^ (1 - (N : ℤ)) * (ext.C_Ahlf * r ^ (N - 1)) :=
                  mul_le_mul_of_nonneg_left hμ_up (zpow_nonneg (le_of_lt hr) _)
              _ = ext.C_Ahlf * (r ^ (1 - (N : ℤ)) * r ^ (N - 1)) := by ring
              _ = ext.C_Ahlf := by rw [hpow, mul_one]
          have h3 := mul_le_mul h2 hdiff_sq (sq_nonneg _) (le_of_lt hCA_pos)
          linarith
      _ = (2 * (C_4 + 1) + ext.C_Ahlf * C_6 ^ 2) * ε₁ * r ^ α := by ring
      _ ≤ C_7 * ε₁ * r ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC7_ge (le_of_lt hε₁_pos)) (Real.rpow_nonneg (le_of_lt hr) _)
  -- Bound ‖ν_lim x - eN‖ ≤ C_8 * √ε₁ ≤ 1 / 20
  have hν_lim_eN : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ‖ν_lim x - eN‖ ≤ C_8 * Real.sqrt ε₁ := by
    intro x hx
    have hBx14_s0 : Metric.ball x (1 / 4) ⊆ Metric.ball (0 : Euc N) s0 := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢; have : dist x 0 < 1 / 4 := Metric.mem_ball.mp hx.2; linarith [dist_triangle y x 0]
    have hcmp := havg_cmp x x 0 (1 / 4) (1 / 4) s0 (ν_lim x) eN
      ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩ (by norm_num) (by norm_num) hs0_pos
      subset_rfl hBx14_s0 (hBx14_s0.trans (Metric.ball_subset_ball (by linarith))) (Metric.ball_subset_ball (by linarith))
    rw [div_self (by norm_num : (1 / 4 : ℝ) ≠ 0), one_pow, one_mul] at hcmp
    have hrat : (s0 / (1 / 4)) ^ (N - 1) ≤ (4 : ℝ) ^ (N - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h1 := hν_lim_tilt x hx (1 / 4) (by norm_num) le_rfl
    have h14_α : (1 / 4 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (le_of_lt hα0)
    have h1' : tiltExcess Ωp_t x (1 / 4) (ν_lim x) ≤ C_7 * ε₁ :=
      le_trans h1 (mul_le_of_le_one_right (mul_nonneg (le_of_lt hC7_pos) (le_of_lt hε₁_pos)) h14_α)
    have hte_nn : 0 ≤ tiltExcess Ωp_t 0 s0 eN := by
      unfold tiltExcess; exact mul_nonneg (mul_nonneg (zpow_nonneg (le_of_lt hs0_pos) _) (by norm_num)) (integral_nonneg fun _ => sq_nonneg _)
    have h4N : (1 : ℝ) ≤ (4 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num)
    have hC8_arg_nn : 0 ≤ 4 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * (C_3 + C_7) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCA_pos)) (by positivity))
        (add_nonneg (le_of_lt hC3_pos) (le_of_lt hC7_pos))
    have hC8_sq : C_8 ^ 2 = 4 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * (C_3 + C_7) := by
      rw [hC8_eq]; exact Real.sq_sqrt hC8_arg_nn
    have hsq : ‖ν_lim x - eN‖ ^ 2 ≤ (C_8 * Real.sqrt ε₁) ^ 2 := by
      rw [mul_pow, hC8_sq, Real.sq_sqrt (le_of_lt hε₁_pos)]
      have hmul : (s0 / (1 / 4)) ^ (N - 1) * tiltExcess Ωp_t 0 s0 eN ≤ (4 : ℝ) ^ (N - 1) * (C_3 * ε₁) :=
        mul_le_mul hrat hinit_exc_s0 hte_nn (by positivity)
      have h1'' : tiltExcess Ωp_t x (1 / 4) (ν_lim x) ≤ (4 : ℝ) ^ (N - 1) * (C_7 * ε₁) :=
        le_trans h1' (le_mul_of_one_le_left (mul_nonneg (le_of_lt hC7_pos) (le_of_lt hε₁_pos)) h4N)
      calc ‖ν_lim x - eN‖ ^ 2
          ≤ 4 * ext.C_Ahlf * (tiltExcess Ωp_t x (1 / 4) (ν_lim x) + (s0 / (1 / 4)) ^ (N - 1) * tiltExcess Ωp_t 0 s0 eN) := hcmp
        _ ≤ 4 * ext.C_Ahlf * ((4 : ℝ) ^ (N - 1) * (C_7 * ε₁) + (4 : ℝ) ^ (N - 1) * (C_3 * ε₁)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1'' hmul) (by positivity)
        _ = 4 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * (C_3 + C_7) * ε₁ := by ring
    nlinarith [norm_nonneg (ν_lim x - eN), mul_nonneg hC8_nn (Real.sqrt_nonneg ε₁)]
  have hν_lim_20 : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ‖ν_lim x - eN‖ ≤ 1 / 20 := fun x hx => by
    have hden_nn : 0 ≤ 1 / (20 * (C_8 + 1)) := one_div_nonneg.mpr (by linarith)
    have hε_bd : ε₁ ≤ (1 / (20 * (C_8 + 1))) ^ 2 := le_trans hε₁_le hε_a_c8
    have hrt : Real.sqrt ε₁ ≤ 1 / (20 * (C_8 + 1)) := by
      have h1 := Real.sqrt_le_sqrt hε_bd
      rwa [Real.sqrt_sq hden_nn] at h1
    calc ‖ν_lim x - eN‖ ≤ C_8 * Real.sqrt ε₁ := hν_lim_eN x hx
      _ ≤ C_8 * (1 / (20 * (C_8 + 1))) := mul_le_mul_of_nonneg_left hrt hC8_nn
      _ ≤ (C_8 + 1) * (1 / (20 * (C_8 + 1))) := mul_le_mul_of_nonneg_right (by linarith) hden_nn
      _ = 1 / 20 := by field_simp [ne_of_gt (by linarith : 0 < C_8 + 1)]
  -- Hölder bound ‖ν_lim x - ν_lim y‖ ≤ C_9 * √ε₁ * (dist x y)^{α/2} on K_t ∩ B(0, 1/4)!
  refine ⟨ν_lim, fun x hx => ⟨(hν_lim_spec x hx).1, hν_lim_20 x hx, hν_lim_tilt x hx⟩, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow (by positivity : α / 2 ≠ 0)]
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  by_cases hd_le : dist x y ≤ 1 / 8
  · set d := dist x y
    have h2d_le : 2 * d ≤ 1 / 4 := by linarith
    have hBx_sub : Metric.ball x d ⊆ Metric.ball y (2 * d) := fun w hw => by
      rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w x y]
    have hBx2d_1 : Metric.ball x (2 * d) ⊆ Metric.ball (0 : Euc N) 1 := fun w hw => by
      rw [Metric.mem_ball] at hw ⊢; have : dist x 0 < 1 / 4 := Metric.mem_ball.mp hx.2; linarith [dist_triangle w x 0]
    have hBy2d_1 : Metric.ball y (2 * d) ⊆ Metric.ball (0 : Euc N) 1 := fun w hw => by
      rw [Metric.mem_ball] at hw ⊢; have : dist y 0 < 1 / 4 := Metric.mem_ball.mp hy.2; linarith [dist_triangle w y 0]
    have hcmp := havg_cmp x x y d (2 * d) (2 * d) (ν_lim x) (ν_lim y)
      ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩ hd_pos (by positivity) (by positivity)
      (Metric.ball_subset_ball (by linarith)) hBx_sub hBx2d_1 hBy2d_1
    have h2d_div : 2 * d / d = 2 := by field_simp [ne_of_gt hd_pos]
    rw [h2d_div] at hcmp
    have hx_t := hν_lim_tilt x hx (2 * d) (by positivity) h2d_le
    have hy_t := hν_lim_tilt y hy (2 * d) (by positivity) h2d_le
    have hsq : ‖ν_lim x - ν_lim y‖ ^ 2 ≤
        (Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α) * Real.sqrt ε₁ * d ^ (α / 2)) ^ 2 := by
      have hC7_nn : 0 ≤ C_7 := le_of_lt hC7_pos
      have harg_nn : 0 ≤ 8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCA_pos)) (by positivity)) hC7_nn)
          (Real.rpow_nonneg (by norm_num) _)
      have hrt_sq : (Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α)) ^ 2 =
          8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α := Real.sq_sqrt harg_nn
      have hd_sq : (d ^ (α / 2)) ^ 2 = d ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]; congr 1; ring
      have h2d_pow : (2 * d) ^ α = (2 : ℝ) ^ α * d ^ α := Real.mul_rpow (by norm_num) (le_of_lt hd_pos)
      rw [mul_pow, mul_pow, hrt_sq, Real.sq_sqrt (le_of_lt hε₁_pos), hd_sq]
      rw [h2d_pow] at hx_t hy_t
      have h2N_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by positivity
      calc ‖ν_lim x - ν_lim y‖ ^ 2
          ≤ 4 * ext.C_Ahlf * ((2 : ℝ) ^ (N - 1) * tiltExcess Ωp_t x (2 * d) (ν_lim x) +
              (2 : ℝ) ^ (N - 1) * tiltExcess Ωp_t y (2 * d) (ν_lim y)) := hcmp
        _ ≤ 4 * ext.C_Ahlf * ((2 : ℝ) ^ (N - 1) * (C_7 * ε₁ * ((2 : ℝ) ^ α * d ^ α)) +
              (2 : ℝ) ^ (N - 1) * (C_7 * ε₁ * ((2 : ℝ) ^ α * d ^ α))) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx_t h2N_nn)
              (mul_le_mul_of_nonneg_left hy_t h2N_nn)) (by positivity)
        _ = 8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α * ε₁ * d ^ α := by ring
    have hrt_le : Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α) ≤ C_9 := by
      have h1 : Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α) ≤
          2 * C_6 * (2 : ℝ) ^ (α / 2) + Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α) := by
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hC6_pos)
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (α / 2))]
      rw [hC9_eq]; exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have hrt_norm : ‖ν_lim x - ν_lim y‖ ≤
        Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α) * Real.sqrt ε₁ * d ^ (α / 2) := by
      have hrhs_nn : 0 ≤ Real.sqrt (8 * ext.C_Ahlf * (2 : ℝ) ^ (N - 1) * C_7 * (2 : ℝ) ^ α) *
          Real.sqrt ε₁ * d ^ (α / 2) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg ε₁)) (Real.rpow_nonneg (le_of_lt hd_pos) (α / 2))
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at h1
    exact le_trans hrt_norm (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg ε₁))
      (Real.rpow_nonneg (le_of_lt hd_pos) (α / 2)))
  · push Not at hd_le
    have htri : ‖ν_lim x - ν_lim y‖ ≤ ‖ν_lim x - eN‖ + ‖ν_lim y - eN‖ := by
      have hre : ν_lim x - ν_lim y = (ν_lim x - eN) - (ν_lim y - eN) := by abel
      rw [hre]; exact norm_sub_le _ _
    have h18_le : (1 / 8 : ℝ) ^ (α / 2) ≤ (dist x y) ^ (α / 2) :=
      Real.rpow_le_rpow (by norm_num) (le_of_lt hd_le) (by positivity)
    have h8_cancel : (8 : ℝ) ^ (α / 2) * (1 / 8 : ℝ) ^ (α / 2) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.one_rpow]
    have hC9_ge : 2 * C_8 * (8 : ℝ) ^ (α / 2) ≤ C_9 := by rw [hC9_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hC9_nn : 0 ≤ C_9 := le_trans zero_le_one hC9_ge1
    calc ‖ν_lim x - ν_lim y‖ ≤ 2 * C_8 * Real.sqrt ε₁ := by linarith [hν_lim_eN x hx, hν_lim_eN y hy]
      _ = (2 * C_8 * (8 : ℝ) ^ (α / 2)) * Real.sqrt ε₁ * (1 / 8 : ℝ) ^ (α / 2) := by
          calc 2 * C_8 * Real.sqrt ε₁ = ((8 : ℝ) ^ (α / 2) * (1 / 8 : ℝ) ^ (α / 2)) * (2 * C_8 * Real.sqrt ε₁) := by
                rw [h8_cancel, one_mul]
            _ = (2 * C_8 * (8 : ℝ) ^ (α / 2)) * Real.sqrt ε₁ * (1 / 8 : ℝ) ^ (α / 2) := by ring
      _ ≤ C_9 * Real.sqrt ε₁ * (dist x y) ^ (α / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC9_ge (Real.sqrt_nonneg ε₁)) h18_le
            (Real.rpow_nonneg (by norm_num) _) (mul_nonneg hC9_nn (Real.sqrt_nonneg ε₁))

set_option maxHeartbeats 800000 in
/-- **Step 2 (Part B — Blow-up Slope Bound, Vitali Normal Identification, and `C^{1, α/2}` Graph)** on `B_1`:
Takes the Hölder limit normal `ν_lim` from `step2_tilt_excess_holder_normal` and produces a `C^{1, α/2}`
graph `g_ext` on `B(0, 1/64)` with `g_ext 0 = 0`, `‖fderiv ℝ g_ext y'‖ ≤ 1/4`, matching `K_t, Ωp_t, Ωm_t`. -/
theorem step2_holder_normal_to_c1alpha_graph {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) (α c_vol C_7 C_9 : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hc_vol : 0 < c_vol) (hC_7 : 1 ≤ C_7) (hC_9 : 1 ≤ C_9) :
    ∃ ε_b : ℝ, 0 < ε_b ∧ ε_b ≤ 1 / 256 ∧
      ∀ (K_t Ωp_t Ωm_t : Set (Euc N)) (ν_lim : Euc N → Euc N) (ε₁ : ℝ),
        0 < ε₁ → ε₁ ≤ ε_b →
        IsRelClosedIn K_t (Metric.ball (0 : Euc N) 1) → (0 : Euc N) ∈ K_t →
        IsOpen Ωp_t → IsOpen Ωm_t → Disjoint Ωp_t Ωm_t →
        Metric.ball (0 : Euc N) 1 \ K_t = (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 →
        (∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball (0 : Euc N) 1 →
          perimeter Ωp_t V = hausdorffEuc (N - 1) (K_t ∩ V)) →
        hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) 1) < ⊤ →
        hausdorffEuc (N - 1) ((K_t \ reducedBoundary Ωp_t) ∩ Metric.ball (0 : Euc N) 1) = 0 →
        (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (3 / 4), ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball (0 : Euc N) 1 →
          ext.C_Ahlf⁻¹ * r ^ (N - 1) ≤ (hausdorffEuc (N - 1) (K_t ∩ Metric.ball x r)).toReal ∧
          (hausdorffEuc (N - 1) (K_t ∩ Metric.ball x r)).toReal ≤ ext.C_Ahlf * r ^ (N - 1)) →
        (∀ z ∈ K_t ∩ Metric.ball (0 : Euc N) (3 / 4), ∀ ρ : ℝ, 0 < ρ → Metric.ball z ρ ⊆ Metric.ball (0 : Euc N) 1 →
          c_vol * ρ ^ N ≤ (volume (Ωp_t ∩ Metric.ball z ρ)).toReal ∧
          c_vol * ρ ^ N ≤ (volume (Metric.ball z ρ \ Ωp_t)).toReal) →
        (∀ y ∈ Metric.ball (0 : Euc N) 1, 2 * ε₁ < lastCoord hN y → y ∈ Ωp_t) →
        (∀ y ∈ Metric.ball (0 : Euc N) 1, lastCoord hN y < -(2 * ε₁) → y ∈ Ωm_t) →
        (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
          ‖ν_lim x‖ = 1 ∧ ‖ν_lim x - EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)‖ ≤ 1 / 20 ∧
          ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → tiltExcess Ωp_t x r (ν_lim x) ≤ C_7 * ε₁ * r ^ α) →
        (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
          ‖ν_lim x - ν_lim y‖ ≤ C_9 * Real.sqrt ε₁ * (dist x y) ^ (α / 2)) →
        ∃ (g_ext : Euc (N - 1) → ℝ) (C_g : ℝ≥0),
          ContDiff ℝ 1 g_ext ∧
          HolderOnWith C_g ⟨α / 2, by positivity⟩ (fderiv ℝ g_ext) (Metric.ball (0 : Euc (N - 1)) (1 / 128)) ∧
          g_ext 0 = 0 ∧
          (∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128), ‖fderiv ℝ g_ext y'‖ ≤ 1 / 4) ∧
          K_t ∩ Metric.ball (0 : Euc N) (1 / 128) =
            { x | x ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ lastCoord hN x = g_ext (projHoriz hN x) } ∧
          Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 128) =
            { x | x ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ g_ext (projHoriz hN x) < lastCoord hN x } ∧
          Ωm_t ∩ Metric.ball (0 : Euc N) (1 / 128) =
            { x | x ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ lastCoord hN x < g_ext (projHoriz hN x) } := by
  classical
  set eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  obtain ⟨ε_blow, hε_blow_pos, hblow⟩ :=
    step2_blowup_slope_bound hN ext c_vol (ext.C_Ahlf * (3 : ℝ) ^ (N - 1)) hc_vol (by positivity)
  let ε_b : ℝ := min (1 / 256) (ε_blow / C_7)
  have hε_b_pos : 0 < ε_b := lt_min (by norm_num) (by positivity)
  refine ⟨ε_b, hε_b_pos, min_le_left _ _, ?_⟩
  intro K_t Ωp_t Ωm_t ν_lim ε₁ hε₁_pos hε₁_le hK_cl h0K hΩp_open hΩm_open hΩ_disj hΩ_cov
    hperim_eq hK_fin1 hK_red_null hAhlf hdens hpos_in hneg_in hν_spec hν_hold
  have hε₁_256 : ε₁ ≤ 1 / 256 := le_trans hε₁_le (min_le_left _ _)
  have hC7_ε₁ : C_7 * ε₁ ≤ ε_blow := by
    have h1 : ε₁ ≤ ε_blow / C_7 := le_trans hε₁_le (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C_7)
    rwa [mul_div_cancel₀ _ (by linarith)] at this
  -- (2d) Lipschitz cone bound on K_t ∩ B(0, 1/40): |y_N - x_N| ≤ (1/4) ‖y' - x'‖
  have hslope_14 : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 40),
      ∀ y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 40),
      |lastCoord hN y - lastCoord hN x| ≤ (1 / 4) * ‖projHoriz hN y - projHoriz hN x‖ := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    set r : ℝ := dist x y
    have hr_pos : 0 < r := dist_pos.mpr hxy
    have hr_lt : r < 1 / 20 := by
      have hx_d : dist x 0 < 1 / 40 := Metric.mem_ball.mp hx.2
      have hy_d : dist y 0 < 1 / 40 := Metric.mem_ball.mp hy.2
      dsimp only [r]; linarith [dist_triangle x 0 y, dist_comm y 0]
    have hx14 : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) := ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩
    have hνx_norm : ‖ν_lim x‖ = 1 := (hν_spec x hx14).1
    obtain ⟨Qx, hQx⟩ := exists_rot_to_eN hN (ν_lim x) hνx_norm
    let T : Euc N → Euc N := fun w => r⁻¹ • Qx w + -(r⁻¹ • Qx x)
    have hT_eq : ∀ w, T w = r⁻¹ • Qx (w - x) := fun w => by
      dsimp only [T]; rw [map_sub, smul_sub, sub_eq_add_neg]
    have hT_inj : Function.Injective T := fun a b h => by
      rw [hT_eq, hT_eq] at h
      have h1 := Qx.injective (smul_right_injective (Euc N) (inv_ne_zero (ne_of_gt hr_pos)) h)
      exact sub_left_inj.mp h1
    have hT_dist : ∀ a b, dist (T a) (T b) = r⁻¹ * dist a b := fun a b => by
      rw [dist_eq_norm, dist_eq_norm, hT_eq, hT_eq]
      have hre : r⁻¹ • Qx (a - x) - r⁻¹ • Qx (b - x) = r⁻¹ • Qx (a - b) := by
        rw [← smul_sub, ← map_sub]; congr 2; abel
      rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), Qx.norm_map]
    have hT_ball : ∀ z ρ, T '' Metric.ball z ρ = Metric.ball (T z) (r⁻¹ * ρ) := fun z ρ => by
      ext w; simp only [mem_image, Metric.mem_ball]
      constructor
      · rintro ⟨a, ha, rfl⟩; rw [hT_dist]; exact mul_lt_mul_of_pos_left ha (inv_pos.mpr hr_pos)
      · intro hw
        refine ⟨x + r • Qx.symm w, ?_, by rw [hT_eq]; simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hr_pos)]⟩
        have h1 : dist (T (x + r • Qx.symm w)) (T z) < r⁻¹ * ρ := by
          simpa [hT_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hr_pos)] using hw
        rw [hT_dist] at h1; exact lt_of_mul_lt_mul_left h1 (inv_nonneg.mpr (le_of_lt hr_pos))
    have hT_vol : ∀ A : Set (Euc N), (volume (T '' A)).toReal = (r⁻¹) ^ N * (volume A).toReal := fun A => by
      have h1 : T '' A = (fun z => z + -(r⁻¹ • Qx x)) '' ((fun z => r⁻¹ • z) '' (Qx '' A)) := by
        ext w; simp only [mem_image, T]; constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨r⁻¹ • Qx a, ⟨Qx a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      have hQxvol : volume (Qx '' A) = volume A := by
        have h := Qx.measurePreserving.measure_preimage_emb Qx.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Qx '' A)
        rw [Set.preimage_image_eq _ Qx.injective] at h
        exact h.symm
      rw [h1, volume_image_add_right, volume_image_smul, abs_of_pos (inv_pos.mpr hr_pos),
        hQxvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hT0 : T x = 0 := by rw [hT_eq, sub_self, map_zero, smul_zero]
    have hTy_norm : ‖T y‖ = 1 := by
      rw [hT_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), Qx.norm_map, ← dist_eq_norm, dist_comm]
      exact inv_mul_cancel₀ (ne_of_gt hr_pos)
    have hBx3r_sub : Metric.ball x (3 * r) ⊆ Metric.ball (0 : Euc N) 1 := fun w hw => by
      rw [Metric.mem_ball] at hw ⊢; have : dist x 0 < 1 / 40 := Metric.mem_ball.mp hx.2; linarith [dist_triangle w x 0]
    have hperim_T : perimeter (T '' Ωp_t) (Metric.ball (0 : Euc N) 3) ≤ ENNReal.ofReal (ext.C_Ahlf * (3 : ℝ) ^ (N - 1)) := by
      have hB3 : T '' Metric.ball x (3 * r) = Metric.ball (0 : Euc N) 3 := by
        rw [hT_ball, hT0, show r⁻¹ * (3 * r) = 3 by field_simp [ne_of_gt hr_pos]]
      have hT_form : T = fun w => -(r⁻¹ • Qx x) + r⁻¹ • Qx.symm.symm w := funext fun w => by
        dsimp only [T]; rw [LinearIsometryEquiv.symm_symm, add_comm]
      have hper_sim : perimeter (T '' Ωp_t) (T '' Metric.ball x (3 * r)) =
          ENNReal.ofReal ((r⁻¹) ^ (N - 1)) * perimeter Ωp_t (Metric.ball x (3 * r)) := by
        rw [hT_form]
        exact perimeter_image_affine_sim hN Qx.symm (-(r⁻¹ • Qx x)) (inv_pos.mpr hr_pos)
          hΩp_open.measurableSet measurableSet_ball
      rw [← hB3, hper_sim, hperim_eq _ Metric.isOpen_ball hBx3r_sub]
      have hfin : hausdorffEuc (N - 1) (K_t ∩ Metric.ball x (3 * r)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hBx3r_sub)) hK_fin1)
      have hup := (hAhlf x ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩ (3 * r) (by positivity) hBx3r_sub).2
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (r⁻¹) ^ (N - 1) * (hausdorffEuc (N - 1) (K_t ∩ Metric.ball x (3 * r))).toReal
          ≤ (r⁻¹) ^ (N - 1) * (ext.C_Ahlf * (3 * r) ^ (N - 1)) := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = ext.C_Ahlf * (3 : ℝ) ^ (N - 1) := by rw [mul_pow, inv_pow]; field_simp [ne_of_gt (pow_pos hr_pos (N - 1))]
    have htilt_T : tiltExcess (T '' Ωp_t) 0 3 eN ≤ ε_blow := by
      have hsim : tiltExcess (T '' Ωp_t) (T x) (r⁻¹ * (3 * r)) (Qx (ν_lim x)) =
          tiltExcess Ωp_t x (3 * r) (ν_lim x) :=
        (tiltExcess_image_affine_sim hN Ωp_t Qx (-(r⁻¹ • Qx x)) r⁻¹ (inv_pos.mpr hr_pos)).2.2.1
          x (3 * r) (ν_lim x) (by positivity)
      rw [hT0, show r⁻¹ * (3 * r) = 3 by field_simp [ne_of_gt hr_pos], hQx] at hsim
      change tiltExcess (T '' Ωp_t) 0 3 eN = _ at hsim
      rw [hsim]
      have h1 := (hν_spec x hx14).2.2 (3 * r) (by positivity) (by linarith)
      have h3r_pow : (3 * r) ^ α ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (le_of_lt hα0)
      nlinarith [mul_pos (by linarith : 0 < C_7) hε₁_pos]
    have hT_open : MeasurableSet (T '' Ωp_t) :=
      (((Qx.toHomeomorph.trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero (ne_of_gt hr_pos)))).trans
        (Homeomorph.addRight (-(r⁻¹ • Qx x)))).isOpenMap _ hΩp_open).measurableSet
    have hdens_T : ∀ z' ∈ (T '' K_t) ∩ Metric.ball (0 : Euc N) 3, ∀ ρ : ℝ, 0 < ρ →
        Metric.ball z' ρ ⊆ Metric.ball (0 : Euc N) 3 →
        c_vol * ρ ^ N ≤ (volume ((T '' Ωp_t) ∩ Metric.ball z' ρ)).toReal ∧
        c_vol * ρ ^ N ≤ (volume (Metric.ball z' ρ \ (T '' Ωp_t))).toReal := by
      rintro z' ⟨⟨z, hzK, rfl⟩, hz3⟩ ρ hρ hBz'
      have hz_d : dist z x < 3 * r := by
        have h1 : dist (T z) (T x) < r⁻¹ * (3 * r) := by
          rw [hT0, show r⁻¹ * (3 * r) = 3 by field_simp [ne_of_gt hr_pos]]; exact Metric.mem_ball.mp hz3
        rw [hT_dist] at h1; exact lt_of_mul_lt_mul_left h1 (inv_nonneg.mpr (le_of_lt hr_pos))
      have hz_34 : z ∈ K_t ∩ Metric.ball (0 : Euc N) (3 / 4) := ⟨hzK, by
        rw [Metric.mem_ball]; have : dist x 0 < 1 / 40 := Metric.mem_ball.mp hx.2; linarith [dist_triangle z x 0]⟩
      have hBρ_eq : Metric.ball (T z) ρ = T '' Metric.ball z (r * ρ) := by
        rw [hT_ball, show r⁻¹ * (r * ρ) = ρ by field_simp [ne_of_gt hr_pos]]
      have hBzr_sub : Metric.ball z (r * ρ) ⊆ Metric.ball (0 : Euc N) 1 := fun w hw => by
        have hTw : T w ∈ Metric.ball (T z) ρ := hBρ_eq ▸ ⟨w, hw, rfl⟩
        have hTw3 : dist (T w) (T x) < r⁻¹ * (3 * r) := by
          rw [hT0, show r⁻¹ * (3 * r) = 3 by field_simp [ne_of_gt hr_pos]]; exact Metric.mem_ball.mp (hBz' hTw)
        rw [hT_dist] at hTw3
        exact hBx3r_sub (Metric.mem_ball.mpr (lt_of_mul_lt_mul_left hTw3 (inv_nonneg.mpr (le_of_lt hr_pos))))
      have hd := hdens z hz_34 (r * ρ) (mul_pos hr_pos hρ) hBzr_sub
      rw [hBρ_eq, ← Set.image_inter hT_inj, ← Set.image_sdiff hT_inj, hT_vol, hT_vol]
      have hpow_c : (r⁻¹) ^ N * (c_vol * (r * ρ) ^ N) = c_vol * ρ ^ N := by
        rw [mul_pow, inv_pow]; field_simp [ne_of_gt (pow_pos hr_pos N)]
      exact ⟨by rw [← hpow_c]; exact mul_le_mul_of_nonneg_left hd.1 (by positivity),
        by rw [← hpow_c]; exact mul_le_mul_of_nonneg_left hd.2 (by positivity)⟩
    have hblow_res := hblow (T '' Ωp_t) (T '' K_t) (T y) hT_open (hT0 ▸ ⟨x, hx.1, rfl⟩)
      ⟨y, hy.1, rfl⟩ hTy_norm hperim_T hdens_T htilt_T
    have hdot_le : |inner ℝ (y - x) (ν_lim x)| ≤ (3 / 20) * ‖y - x‖ := by
      have heq : lastCoord hN (T y) = r⁻¹ * inner ℝ (y - x) (ν_lim x) := by
        have h1 : lastCoord hN (T y) = inner ℝ (T y) eN := by simp [lastCoord, eN, EuclideanSpace.inner_single_right]
        rw [h1, hT_eq, real_inner_smul_left]; dsimp only [eN]; rw [← hQx, Qx.inner_map_map]
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)] at hblow_res
      have hmul := mul_le_mul_of_nonneg_left hblow_res (le_of_lt hr_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_pos), one_mul] at hmul
      dsimp only [r] at hmul; rw [dist_comm, dist_eq_norm] at hmul; linarith
    have hν_20 : ‖ν_lim x - eN‖ ≤ 1 / 20 := (hν_spec x hx14).2.1
    have hyx_last : |lastCoord hN y - lastCoord hN x| ≤ (1 / 5) * ‖y - x‖ := by
      have h1 : lastCoord hN y - lastCoord hN x = inner ℝ (y - x) (ν_lim x) - inner ℝ (y - x) (ν_lim x - eN) := by
        rw [← inner_sub_right, sub_sub_cancel]; simp [lastCoord, eN, EuclideanSpace.inner_single_right, inner_sub_left]
      rw [h1]
      have h2 : |inner ℝ (y - x) (ν_lim x - eN)| ≤ (1 / 20) * ‖y - x‖ :=
        le_trans (abs_real_inner_le_norm _ _) (by nlinarith [norm_nonneg (y - x)])
      linarith [abs_sub (inner ℝ (y - x) (ν_lim x)) (inner ℝ (y - x) (ν_lim x - eN))]
    have hpyth : ‖y - x‖ ^ 2 = ‖projHoriz hN y - projHoriz hN x‖ ^ 2 + (lastCoord hN y - lastCoord hN x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j : Fin N => j.val < N - 1) (fun i => ‖(y - x) i‖ ^ 2)).symm
      rw [hsp]
      have h1 : (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1), ‖(y - x) i‖ ^ 2) =
          ∑ j : Fin (N - 1), ‖(projHoriz hN y - projHoriz hN x) j‖ ^ 2 := by
        refine (Finset.sum_nbij (fun j : Fin (N - 1) => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_).symm
        · intro j _; simp [j.isLt]
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro j _; simp [projHoriz, Real.norm_eq_abs]
      have h2 : Finset.univ.filter (fun j : Fin N => ¬ j.val < N - 1) = {⟨N - 1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [h1, h2, Finset.sum_singleton]; simp [lastCoord, Real.norm_eq_abs, sq_abs]
    have hsq : |lastCoord hN y - lastCoord hN x| ^ 2 ≤ ((1 / 5) * ‖y - x‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hyx_last 2
    rw [sq_abs] at hsq
    nlinarith [abs_nonneg (lastCoord hN y - lastCoord hN x), norm_nonneg (projHoriz hN y - projHoriz hN x),
      sq_abs (lastCoord hN y - lastCoord hN x)]
  -- (2e) Unique vertical intersection on B(0, 1/64) → 1/4-Lipschitz graph g!
  let embed : Euc (N - 1) → ℝ → Euc N := fun x' t =>
    (EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
      if h : i.val < N - 1 then x' ⟨i.val, h⟩ else t
  have hembed_proj : ∀ x' t, projHoriz hN (embed x' t) = x' := fun x' t => by
    ext i; simp [projHoriz, embed]
  have hembed_last : ∀ x' t, lastCoord hN (embed x' t) = t := fun x' t => by
    simp [lastCoord, embed]
  have hembed_eta : ∀ x : Euc N, embed (projHoriz hN x) (lastCoord hN x) = x := fun x => by
    ext i; simp only [embed, euc_equiv_symm_apply]
    split_ifs with hi
    · simp [projHoriz]
    · have hiN : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hiN]; simp [lastCoord]
  have hembed_norm_sq : ∀ x' t, ‖embed x' t‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := fun x' t => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun j : Fin N => j.val < N - 1) (fun i => ‖(embed x' t) i‖ ^ 2)).symm
    rw [hsp]
    have h1 : (∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1), ‖(embed x' t) i‖ ^ 2) =
        ∑ j : Fin (N - 1), ‖x' j‖ ^ 2 := by
      refine (Finset.sum_nbij (fun j : Fin (N - 1) => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_).symm
      · intro j _; simp [j.isLt]
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro j _; simp [embed, j.isLt]
    have h2 : Finset.univ.filter (fun j : Fin N => ¬ j.val < N - 1) = {⟨N - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [h1, h2, Finset.sum_singleton]
    simp [embed, Real.norm_eq_abs, sq_abs]
  have hembed_in40 : ∀ x' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64), ∀ t ∈ Icc (-(1 / 64) : ℝ) (1 / 64),
      embed x' t ∈ Metric.ball (0 : Euc N) (1 / 40) := fun x' hx' t ht => by
    rw [Metric.mem_ball, dist_zero_right]
    have hx'n : ‖x'‖ < 1 / 64 := by simpa [Metric.mem_ball, dist_zero_right] using hx'
    have hsq : ‖embed x' t‖ ^ 2 < (1 / 40) ^ 2 := by
      rw [hembed_norm_sq]; nlinarith [norm_nonneg x', ht.1, ht.2]
    nlinarith [norm_nonneg (embed x' t)]
  have hex_unique_t : ∀ x' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64),
      ∃! t : ℝ, t ∈ Icc (-(1 / 64) : ℝ) (1 / 64) ∧ embed x' t ∈ K_t := by
    intro x' hx'
    have hex : ∃ t ∈ Icc (-(1 / 64) : ℝ) (1 / 64), embed x' t ∈ K_t := by
      by_contra hnone; push Not at hnone
      have hcont : Continuous (embed x') :=
        (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
          (continuous_pi fun i => by by_cases hi : i.val < N - 1 <;> simp [hi]; exact continuous_const; exact continuous_id)
      let Up := (embed x') ⁻¹' Ωp_t
      let Um := (embed x') ⁻¹' Ωm_t
      have hUp : IsOpen Up := hΩp_open.preimage hcont
      have hUm : IsOpen Um := hΩm_open.preimage hcont
      have hcov : Icc (-(1 / 64) : ℝ) (1 / 64) ⊆ Up ∪ Um := fun t ht => by
        have hB1 : embed x' t ∈ Metric.ball (0 : Euc N) 1 := Metric.ball_subset_ball (by norm_num) (hembed_in40 x' hx' t ht)
        have hmem : embed x' t ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
          rw [← hΩ_cov]; exact ⟨hB1, hnone t ht⟩
        exact hmem.1
      have hp_mem : (1 / 64 : ℝ) ∈ Icc (-(1 / 64) : ℝ) (1 / 64) ∩ Up :=
        ⟨⟨by norm_num, le_rfl⟩, hpos_in _ (Metric.ball_subset_ball (by norm_num) (hembed_in40 x' hx' (1 / 64) ⟨by norm_num, le_rfl⟩))
          (by rw [hembed_last]; linarith)⟩
      have hm_mem : (-(1 / 64) : ℝ) ∈ Icc (-(1 / 64) : ℝ) (1 / 64) ∩ Um :=
        ⟨⟨le_rfl, by norm_num⟩, hneg_in _ (Metric.ball_subset_ball (by norm_num) (hembed_in40 x' hx' (-(1 / 64)) ⟨le_rfl, by norm_num⟩))
          (by rw [hembed_last]; linarith)⟩
      obtain ⟨t, _, htp, htm⟩ := isPreconnected_Icc _ _ hUp hUm hcov ⟨_, hp_mem⟩ ⟨_, hm_mem⟩
      exact Set.disjoint_left.mp hΩ_disj htp htm
    obtain ⟨t, ht_in, ht_K⟩ := hex
    refine ⟨t, ⟨ht_in, ht_K⟩, fun t' ⟨ht'_in, ht'_K⟩ => ?_⟩
    have h1 := hslope_14 (embed x' t) ⟨ht_K, hembed_in40 x' hx' t ht_in⟩
      (embed x' t') ⟨ht'_K, hembed_in40 x' hx' t' ht'_in⟩
    rw [hembed_proj, hembed_proj, hembed_last, hembed_last, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
  let g : Euc (N - 1) → ℝ := fun x' =>
    if h : x' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64) then Classical.choose (hex_unique_t x' h) else 0
  have hg_spec : ∀ x' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64),
      |g x'| ≤ 2 * ε₁ ∧ embed x' (g x') ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 40) := fun x' hx' => by
    dsimp only [g]; simp only [hx', ↓reduceDIte]
    have hs := (Classical.choose_spec (hex_unique_t x' hx')).1
    have hB40 := hembed_in40 x' hx' _ hs.1
    have hB1 := Metric.ball_subset_ball (by norm_num : (1 / 40 : ℝ) ≤ 1) hB40
    have habs : |Classical.choose (hex_unique_t x' hx')| ≤ 2 * ε₁ := by
      by_contra hgt; push Not at hgt
      rcases le_or_gt 0 (Classical.choose (hex_unique_t x' hx')) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hgt
        have hp := hpos_in _ hB1 (by rw [hembed_last]; exact hgt)
        have hmem : embed x' (Classical.choose (hex_unique_t x' hx')) ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := ⟨Or.inl hp, hB1⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hs.2
      · rw [abs_of_neg hneg] at hgt
        have hm := hneg_in _ hB1 (by rw [hembed_last]; linarith)
        have hmem : embed x' (Classical.choose (hex_unique_t x' hx')) ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := ⟨Or.inr hm, hB1⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hs.2
    exact ⟨habs, hs.2, hB40⟩
  have hg0 : g 0 = 0 := by
    have h0_in : (0 : Euc (N - 1)) ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64) := Metric.mem_ball_self (by norm_num)
    have huniq := (Classical.choose_spec (hex_unique_t 0 h0_in)).2 0 ⟨⟨by norm_num, by norm_num⟩, by
      have : embed 0 0 = 0 := by ext i; simp [embed]
      rwa [this]⟩
    dsimp only [g]; simp only [h0_in, ↓reduceDIte]; exact huniq.symm
  have hg_lip : LipschitzOnWith (1 / 4 : ℝ≥0) g (Metric.ball (0 : Euc (N - 1)) (1 / 64)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x' hx' y' hy' => ?_
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm]
    have h1 := hslope_14 (embed y' (g y')) (hg_spec y' hy').2 (embed x' (g x')) (hg_spec x' hx').2
    simpa [hembed_proj, hembed_last] using h1
  -- Exact characterizations of K_t, Ωp_t, Ωm_t on B(0, 1/64)!
  have hK_eq_g : K_t ∩ Metric.ball (0 : Euc N) (1 / 64) =
      { x | x ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ lastCoord hN x = g (projHoriz hN x) } := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj_B : x ∈ Metric.ball (0 : Euc N) (1 / 64) → projHoriz hN x ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64) ∧
        lastCoord hN x ∈ Icc (-(1 / 64) : ℝ) (1 / 64) := fun hxB => by
      have hxn : ‖x‖ < 1 / 64 := by simpa [Metric.mem_ball, dist_zero_right] using hxB
      have hsq : ‖projHoriz hN x‖ ^ 2 + (lastCoord hN x) ^ 2 = ‖x‖ ^ 2 := by
        rw [← hembed_norm_sq, hembed_eta]
      refine ⟨by rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (projHoriz hN x), norm_nonneg x, sq_nonneg (lastCoord hN x)],
        abs_le.mp (by nlinarith [abs_nonneg (lastCoord hN x), sq_abs (lastCoord hN x), norm_nonneg x, sq_nonneg ‖projHoriz hN x‖])⟩
    constructor
    · rintro ⟨hxK, hxB⟩
      obtain ⟨hpx, hlx⟩ := hproj_B hxB
      refine ⟨hxB, ?_⟩
      have huniq := (Classical.choose_spec (hex_unique_t (projHoriz hN x) hpx)).2 (lastCoord hN x)
        ⟨hlx, by rwa [hembed_eta]⟩
      dsimp only [g]; simp only [hpx, ↓reduceDIte]; exact huniq
    · rintro ⟨hxB, heq⟩
      obtain ⟨hpx, _⟩ := hproj_B hxB
      have hmem := (hg_spec (projHoriz hN x) hpx).2.1
      rw [← heq, hembed_eta] at hmem
      exact ⟨hmem, hxB⟩
  have hΩp_eq_g : Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 64) =
      { x | x ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ g (projHoriz hN x) < lastCoord hN x } := by
    have hseg_side : ∀ x' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64),
        (∀ t ∈ Ioo (g x') (1 / 64), embed x' t ∈ Ωp_t) ∧
        (∀ t ∈ Ioo (-(1 / 64)) (g x'), embed x' t ∈ Ωm_t) := by
      intro x' hx'
      have hcont : Continuous (embed x') :=
        (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
          (continuous_pi fun i => by by_cases hi : i.val < N - 1 <;> simp [hi]; exact continuous_const; exact continuous_id)
      have hgx_bd : |g x'| ≤ 2 * ε₁ := (hg_spec x' hx').1
      constructor
      · intro t ⟨ht1, ht2⟩
        have hconn : IsPreconnected (Ioc (g x') (1 / 64)) := isPreconnected_Ioc
        have hcov : Ioc (g x') (1 / 64) ⊆ ((embed x') ⁻¹' Ωp_t) ∪ ((embed x') ⁻¹' Ωm_t) := fun s hs => by
          have hs_in : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64) := ⟨by linarith [(abs_le.mp hgx_bd).1, hs.1], hs.2⟩
          have hB1 := Metric.ball_subset_ball (by norm_num : (1 / 40 : ℝ) ≤ 1) (hembed_in40 x' hx' s hs_in)
          have hnotK : embed x' s ∉ K_t := fun hK => by
            have huniq := (Classical.choose_spec (hex_unique_t x' hx')).2 s ⟨hs_in, hK⟩
            have hgeq : g x' = Classical.choose (hex_unique_t x' hx') := by
              dsimp only [g]; simp only [hx', ↓reduceDIte]
            linarith [hs.1]
          have hmem : embed x' s ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
            rw [← hΩ_cov]; exact ⟨hB1, hnotK⟩
          exact hmem.1
        have hsub_or : Ioc (g x') (1 / 64) ⊆ (embed x') ⁻¹' Ωp_t ∨ Ioc (g x') (1 / 64) ⊆ (embed x') ⁻¹' Ωm_t := by
          by_contra hneither; push Not at hneither
          rw [Set.not_subset, Set.not_subset] at hneither
          obtain ⟨⟨a, haI, haNotP⟩, ⟨b, hbI, hbNotM⟩⟩ := hneither
          have haM : a ∈ (embed x') ⁻¹' Ωm_t := (hcov haI).resolve_left haNotP
          have hbP : b ∈ (embed x') ⁻¹' Ωp_t := (hcov hbI).resolve_right hbNotM
          obtain ⟨c, _, hcp, hcm⟩ := hconn _ _ (hΩp_open.preimage hcont) (hΩm_open.preimage hcont) hcov ⟨b, hbI, hbP⟩ ⟨a, haI, haM⟩
          exact Set.disjoint_left.mp hΩ_disj hcp hcm
        have htop : (1 / 64 : ℝ) ∈ (embed x') ⁻¹' Ωp_t :=
          hpos_in _ (Metric.ball_subset_ball (by norm_num) (hembed_in40 x' hx' (1 / 64) ⟨by norm_num, le_rfl⟩))
            (by rw [hembed_last]; linarith)
        have htop_I : (1 / 64 : ℝ) ∈ Ioc (g x') (1 / 64) := ⟨by linarith [(abs_le.mp hgx_bd).2], le_rfl⟩
        rcases hsub_or with hp | hm
        · exact hp ⟨ht1, le_of_lt ht2⟩
        · exact absurd (hm htop_I) (Set.disjoint_left.mp hΩ_disj htop)
      · intro t ⟨ht1, ht2⟩
        have hconn : IsPreconnected (Ico (-(1 / 64) : ℝ) (g x')) := isPreconnected_Ico
        have hcov : Ico (-(1 / 64) : ℝ) (g x') ⊆ ((embed x') ⁻¹' Ωp_t) ∪ ((embed x') ⁻¹' Ωm_t) := fun s hs => by
          have hs_in : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64) := ⟨hs.1, by linarith [(abs_le.mp hgx_bd).2, hs.2]⟩
          have hB1 := Metric.ball_subset_ball (by norm_num : (1 / 40 : ℝ) ≤ 1) (hembed_in40 x' hx' s hs_in)
          have hnotK : embed x' s ∉ K_t := fun hK => by
            have huniq := (Classical.choose_spec (hex_unique_t x' hx')).2 s ⟨hs_in, hK⟩
            have hgeq : g x' = Classical.choose (hex_unique_t x' hx') := by
              dsimp only [g]; simp only [hx', ↓reduceDIte]
            linarith [hs.2]
          have hmem : embed x' s ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
            rw [← hΩ_cov]; exact ⟨hB1, hnotK⟩
          exact hmem.1
        have hsub_or : Ico (-(1 / 64) : ℝ) (g x') ⊆ (embed x') ⁻¹' Ωp_t ∨ Ico (-(1 / 64) : ℝ) (g x') ⊆ (embed x') ⁻¹' Ωm_t := by
          by_contra hneither; push Not at hneither
          rw [Set.not_subset, Set.not_subset] at hneither
          obtain ⟨⟨a, haI, haNotP⟩, ⟨b, hbI, hbNotM⟩⟩ := hneither
          have haM : a ∈ (embed x') ⁻¹' Ωm_t := (hcov haI).resolve_left haNotP
          have hbP : b ∈ (embed x') ⁻¹' Ωp_t := (hcov hbI).resolve_right hbNotM
          obtain ⟨c, _, hcp, hcm⟩ := hconn _ _ (hΩp_open.preimage hcont) (hΩm_open.preimage hcont) hcov ⟨b, hbI, hbP⟩ ⟨a, haI, haM⟩
          exact Set.disjoint_left.mp hΩ_disj hcp hcm
        have hbot : (-(1 / 64) : ℝ) ∈ (embed x') ⁻¹' Ωm_t :=
          hneg_in _ (Metric.ball_subset_ball (by norm_num) (hembed_in40 x' hx' (-(1 / 64)) ⟨le_rfl, by norm_num⟩))
            (by rw [hembed_last]; linarith)
        have hbot_I : (-(1 / 64) : ℝ) ∈ Ico (-(1 / 64) : ℝ) (g x') := ⟨le_rfl, by linarith [(abs_le.mp hgx_bd).1]⟩
        rcases hsub_or with hp | hm
        · exact absurd (hp hbot_I) (Set.disjoint_right.mp hΩ_disj hbot)
        · exact hm ⟨le_of_lt ht1, ht2⟩
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj_B : x ∈ Metric.ball (0 : Euc N) (1 / 64) → projHoriz hN x ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64) ∧
        -(1 / 64) < lastCoord hN x ∧ lastCoord hN x < 1 / 64 := fun hxB => by
      have hxn : ‖x‖ < 1 / 64 := by simpa [Metric.mem_ball, dist_zero_right] using hxB
      have hsq : ‖projHoriz hN x‖ ^ 2 + (lastCoord hN x) ^ 2 = ‖x‖ ^ 2 := by rw [← hembed_norm_sq, hembed_eta]
      refine ⟨by rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (projHoriz hN x), norm_nonneg x, sq_nonneg (lastCoord hN x)],
        abs_lt.mp (by nlinarith [abs_nonneg (lastCoord hN x), sq_abs (lastCoord hN x), norm_nonneg x, sq_nonneg ‖projHoriz hN x‖])⟩
    constructor
    · rintro ⟨hxΩp, hxB⟩
      obtain ⟨hpx, hl1, hl2⟩ := hproj_B hxB
      refine ⟨hxB, ?_⟩
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hxK : x ∈ K_t := by
          have h : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 64) := by rw [hK_eq_g]; exact ⟨hxB, heq⟩
          exact h.1
        have hmem : x ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := ⟨Or.inl hxΩp, Metric.ball_subset_ball (by norm_num) hxB⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hxK
      · have hxΩm : x ∈ Ωm_t := by
          have := (hseg_side (projHoriz hN x) hpx).2 (lastCoord hN x) ⟨hl1, hlt⟩
          rwa [hembed_eta] at this
        exact Set.disjoint_left.mp hΩ_disj hxΩp hxΩm
    · rintro ⟨hxB, hgt⟩
      obtain ⟨hpx, _, hl2⟩ := hproj_B hxB
      have := (hseg_side (projHoriz hN x) hpx).1 (lastCoord hN x) ⟨hgt, hl2⟩
      rw [hembed_eta] at this; exact ⟨this, hxB⟩
  have hΩm_eq_g : Ωm_t ∩ Metric.ball (0 : Euc N) (1 / 64) =
      { x | x ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ lastCoord hN x < g (projHoriz hN x) } := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hxΩm, hxB⟩
      refine ⟨hxB, ?_⟩
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hxK : x ∈ K_t := by
          have h : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 64) := by rw [hK_eq_g]; exact ⟨hxB, heq.symm⟩
          exact h.1
        have hmem : x ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := ⟨Or.inr hxΩm, Metric.ball_subset_ball (by norm_num) hxB⟩
        rw [← hΩ_cov] at hmem; exact hmem.2 hxK
      · have hxΩp : x ∈ Ωp_t := by
          have h : x ∈ Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 64) := by rw [hΩp_eq_g]; exact ⟨hxB, hgt⟩
          exact h.1
        exact Set.disjoint_left.mp hΩ_disj hxΩp hxΩm
    · rintro ⟨hxB, hlt⟩
      have hxNotK : x ∉ K_t := fun hxK => by
        have h : x ∈ { x | x ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ lastCoord hN x = g (projHoriz hN x) } := by
          rw [← hK_eq_g]; exact ⟨hxK, hxB⟩
        linarith [h.2]
      have hxNotΩp : x ∉ Ωp_t := fun hxΩp => by
        have h : x ∈ { x | x ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ g (projHoriz hN x) < lastCoord hN x } := by
          rw [← hΩp_eq_g]; exact ⟨hxΩp, hxB⟩
        linarith [h.2]
      have hmem : x ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
        rw [← hΩ_cov]; exact ⟨Metric.ball_subset_ball (by norm_num) hxB, hxNotK⟩
      exact ⟨hmem.1.resolve_left hxNotΩp, hxB⟩
  -- Vitali normal identification: H^{N-1}-a.e. y ∈ K_t ∩ B(0, 1/64) has HasInnerUnitNormal Ωp_t y (ν_lim y)!
  have hν_ae_K : hausdorffEuc (N - 1) { y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 64) |
      ¬ HasInnerUnitNormal Ωp_t y (ν_lim y) } = 0 := by
    -- Show ∫_{reducedBoundary Ωp_t ∩ B(0, 1/64)} ‖innerUnitNormal Ωp_t y - ν_lim y‖^2 dH^{N-1} = 0 via Vitali!
    set S64 := reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 64)
    have hred_sub_K : reducedBoundary Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 64) ⊆ K_t ∩ Metric.ball (0 : Euc N) (1 / 64) := by
      intro y ⟨⟨ν, hν1, hν2⟩, hy64⟩
      refine ⟨?_, hy64⟩
      by_contra hyNotK
      have hνn : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν1
      have hmem : y ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
        rw [← hΩ_cov]; exact ⟨Metric.ball_subset_ball (by norm_num) hy64, hyNotK⟩
      rcases hmem.1 with hyΩp | hyΩm
      · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩp_open y hyΩp
        obtain ⟨r, ⟨hlt, _, hrδ⟩, hr0⟩ := (((hν2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
          (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
        have hsub : Metric.ball (y - (r / 2) • ν) (r / 4) ⊆ symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r := fun w hw => by
          have hwd : ‖w - (y - (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hwB : w ∈ Metric.ball y r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hre : w - y = (w - (y - (r / 2) • ν)) - (r / 2) • ν := by abel
            have h1 : ‖(r / 2) • ν‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνn, mul_one]
            calc ‖w - y‖ ≤ ‖w - (y - (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_sub_le _ _
              _ < r := by linarith
          have hw_neg : inner ℝ (w - y) ν < 0 := by
            have hre : w - y = (w - (y - (r / 2) • ν)) - (r / 2) • ν := by abel
            rw [hre, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]
            have h1 : |inner ℝ (w - (y - (r / 2) • ν)) ν| < r / 4 :=
              lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact hwd)
            linarith [(abs_lt.mp h1).2]
          exact ⟨Or.inl ⟨hBδ (Metric.ball_subset_ball hrδ hwB), by simpa using le_of_lt hw_neg⟩, hwB⟩
        have hvol_pos : 0 < (volume (Metric.ball y r)).toReal :=
          ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y hr0)) (ne_of_lt measure_ball_lt_top)
        have hvol_sm : (volume (Metric.ball (y - (r / 2) • ν) (r / 4))).toReal = (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
          rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr0,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
            finrank_euclideanSpace_fin, show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
        have h1 := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right) measure_ball_lt_top)) (measure_mono hsub)
        rw [hvol_sm] at h1; rw [div_lt_iff₀ hvol_pos] at hlt; linarith
      · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩm_open y hyΩm
        obtain ⟨r, ⟨hlt, _, hrδ⟩, hr0⟩ := (((hν2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
          (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
        have hsub : Metric.ball (y + (r / 2) • ν) (r / 4) ⊆ symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y r := fun w hw => by
          have hwd : ‖w - (y + (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hwB : w ∈ Metric.ball y r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hre : w - y = (w - (y + (r / 2) • ν)) + (r / 2) • ν := by abel
            have h1 : ‖(r / 2) • ν‖ = r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνn, mul_one]
            calc ‖w - y‖ ≤ ‖w - (y + (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_add_le _ _
              _ < r := by linarith
          have hw_pos : 0 < inner ℝ (w - y) ν := by
            have hre : w - y = (w - (y + (r / 2) • ν)) + (r / 2) • ν := by abel
            rw [hre, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]
            have h1 : |inner ℝ (w - (y + (r / 2) • ν)) ν| < r / 4 :=
              lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact hwd)
            linarith [(abs_lt.mp h1).1]
          exact ⟨Or.inr ⟨hw_pos, Set.disjoint_right.mp hΩ_disj (hBδ (Metric.ball_subset_ball hrδ hwB))⟩, hwB⟩
        have hvol_pos : 0 < (volume (Metric.ball y r)).toReal :=
          ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y hr0)) (ne_of_lt measure_ball_lt_top)
        have hvol_sm : (volume (Metric.ball (y + (r / 2) • ν) (r / 4))).toReal = (1 / 4 : ℝ) ^ N * (volume (Metric.ball y r)).toReal := by
          rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 4), Measure.addHaar_ball_of_pos volume _ hr0,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
            finrank_euclideanSpace_fin, show r / 4 = (1 / 4) * r by ring, mul_pow]; ring
        have h1 := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right) measure_ball_lt_top)) (measure_mono hsub)
        rw [hvol_sm] at h1; rw [div_lt_iff₀ hvol_pos] at hlt; linarith
    have hK64_meas : MeasurableSet (K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) := by
      obtain ⟨_, FK, hFK, hKF⟩ := hK_cl
      have : K_t ∩ Metric.ball (0 : Euc N) (1 / 64) = FK ∩ Metric.ball 0 (1 / 64) := by
        rw [hKF, inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball (by norm_num))]
      rw [this]; exact hFK.measurableSet.inter measurableSet_ball
    have hK64_null : hausdorffEuc (N - 1) ((K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) \ S64) = 0 := by
      have hsub_n : (K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) \ S64 ⊆ (K_t \ reducedBoundary Ωp_t) ∩ Metric.ball (0 : Euc N) 1 :=
        fun y ⟨⟨hyK, hy64⟩, hnot⟩ => ⟨⟨hyK, fun hyR => hnot ⟨hyR, hy64⟩⟩, Metric.ball_subset_ball (by norm_num) hy64⟩
      exact measure_mono_null hsub_n hK_red_null
    have hreq64 : (hausdorffEuc (N - 1)).restrict S64 = (hausdorffEuc (N - 1)).restrict (K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) := by
      refine Measure.restrict_congr_set ?_
      rw [MeasureTheory.ae_eq_set]
      exact ⟨by rw [Set.sdiff_eq_empty.mpr hred_sub_K]; exact measure_empty, hK64_null⟩
    -- Fix typo hx -> hy below! Actually write clean inline:
    have hnorm_aem64 := innerUnitNormal_aestronglyMeasurable hN Ωp_t K_t (Metric.ball 0 (1 / 64))
      hΩp_open.measurableSet hK64_meas hred_sub_K hK64_null
    -- ν_lim is continuous on K_t ∩ B(0, 1/64) (from hν_hold!), hence AEStronglyMeasurable on K_t ∩ B(0, 1/64)!
    have hν_cont64 : ContinuousOn ν_lim (K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) := by
      intro x hx
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ := min (1 / 8) ((ε / (C_9 * Real.sqrt ε₁ + 1)) ^ ((α / 2)⁻¹))
      refine ⟨δ, lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _), fun y hy hdy => ?_⟩
      rw [dist_eq_norm]
      have h1 := hν_hold y ⟨hy.1, Metric.ball_subset_ball (by norm_num) hy.2⟩
        x ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩
      have hdy_le : dist y x < (ε / (C_9 * Real.sqrt ε₁ + 1)) ^ ((α / 2)⁻¹) :=
        lt_of_lt_of_le hdy (min_le_right _ _)
      have hpow_lt : (dist y x) ^ (α / 2) < ε / (C_9 * Real.sqrt ε₁ + 1) := by
        calc (dist y x) ^ (α / 2) < ((ε / (C_9 * Real.sqrt ε₁ + 1)) ^ ((α / 2)⁻¹)) ^ (α / 2) :=
              Real.rpow_lt_rpow dist_nonneg hdy_le (by positivity)
          _ = ε / (C_9 * Real.sqrt ε₁ + 1) := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one]
      have hden_pos : 0 < C_9 * Real.sqrt ε₁ + 1 := by positivity
      calc ‖ν_lim y - ν_lim x‖ ≤ C_9 * Real.sqrt ε₁ * (dist y x) ^ (α / 2) := h1
        _ ≤ (C_9 * Real.sqrt ε₁ + 1) * (dist y x) ^ (α / 2) := by
            nlinarith [Real.rpow_nonneg (dist_nonneg (x := y) (y := x)) (α / 2)]
        _ < (C_9 * Real.sqrt ε₁ + 1) * (ε / (C_9 * Real.sqrt ε₁ + 1)) := mul_lt_mul_of_pos_left hpow_lt hden_pos
        _ = ε := mul_div_cancel₀ _ (ne_of_gt hden_pos)
    have hμ64_fin : hausdorffEuc (N - 1) S64 < ⊤ :=
      lt_of_le_of_lt (measure_mono (hred_sub_K.trans (inter_subset_inter_right K_t (Metric.ball_subset_ball (by norm_num))))) hK_fin1
    have hint_diff : IntegrableOn (fun y => ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2) S64 (hausdorffEuc (N - 1)) := by
      have hν_aem : AEStronglyMeasurable ν_lim ((hausdorffEuc (N - 1)).restrict S64) := by
        rw [hreq64]; exact hν_cont64.aestronglyMeasurable hK64_meas
      refine (integrableOn_const (ne_of_lt hμ64_fin) (C := (4 : ℝ))).mono'
        ((hnorm_aem64.sub hν_aem).norm.pow 2) ?_
      rw [hreq64, ae_restrict_iff' hK64_meas]
      refine ae_of_all _ fun y hy => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖innerUnitNormal Ωp_t y‖ ≤ 1 := by
        unfold innerUnitNormal; split_ifs with h
        · exact le_of_eq (by simpa [Metric.mem_sphere] using (Classical.choose_spec h).1)
        · simp
      have h2 : ‖ν_lim y‖ = 1 := (hν_spec y ⟨hy.1, Metric.ball_subset_ball (by norm_num) hy.2⟩).1
      have h3 : ‖innerUnitNormal Ωp_t y - ν_lim y‖ ≤ 2 := le_trans (norm_sub_le _ _) (by linarith)
      nlinarith [norm_nonneg (innerUnitNormal Ωp_t y - ν_lim y)]
    -- Vitali bound: ∫_{S64} ‖ν_E - ν_lim‖² ≤ C_vit * r^α for every r ∈ (0, 1/100)!
    let C_vit : ℝ := ext.C_Ahlf * (hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32))).toReal *
      (4 * (4 : ℝ) ^ (N - 1) * C_7 * ε₁ * (4 : ℝ) ^ α + 2 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * C_9 ^ 2 * ε₁ * (4 : ℝ) ^ α)
    have hvit_le : ∀ r : ℝ, 0 < r → r ≤ 1 / 100 →
        (∫ y in S64, ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤ C_vit * r ^ α := by
      intro r hr hr100
      obtain ⟨u, hu_sub, hdisj_cl, hcov_cl⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
          (K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) id (fun _ => r) r (fun _ _ => le_rfl) (7 / 2) (by norm_num)
      have hdisj_u : u.PairwiseDisjoint fun x => Metric.ball x r :=
        hdisj_cl.mono fun _ => Metric.ball_subset_closedBall
      have hcov_4r : K_t ∩ Metric.ball (0 : Euc N) (1 / 64) ⊆ ⋃ x ∈ u, Metric.ball x (4 * r) := fun y hy => by
        obtain ⟨b, hb, hsub⟩ := hcov_cl y hy
        exact mem_iUnion₂.mpr ⟨b, hb, Metric.closedBall_subset_ball (by linarith) (hsub (Metric.mem_closedBall_self (le_of_lt hr)))⟩
      -- u is finite because each x ∈ u has H^{N-1}(K_t ∩ B(x, r)) ≥ C_Ahlf⁻¹ r^{N-1} inside B(0, 1/32)!
      have hB_in32 : ∀ x ∈ u, Metric.ball x r ⊆ Metric.ball (0 : Euc N) (1 / 32) := fun x hx w hw => by
        rw [Metric.mem_ball] at hw ⊢; have : dist x 0 < 1 / 64 := Metric.mem_ball.mp (hu_sub hx).2; linarith [dist_triangle w x 0]
      have hK32_fin : hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32)) < ⊤ :=
        lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t (Metric.ball_subset_ball (by norm_num)))) hK_fin1
      have hcard_le : ∀ F : Finset (Euc N), (F : Set (Euc N)) ⊆ u →
          (F.card : ℝ) * (ext.C_Ahlf⁻¹ * r ^ (N - 1)) ≤ (hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32))).toReal := by
        intro F hFu
        have hdisj_F : (F : Set (Euc N)).PairwiseDisjoint fun x => Metric.ball x r := hdisj_u.subset hFu
        have hsum_eq : ((hausdorffEuc (N - 1)).restrict K_t) (⋃ x ∈ F, Metric.ball x r) =
            ∑ x ∈ F, ((hausdorffEuc (N - 1)).restrict K_t) (Metric.ball x r) :=
          measure_biUnion_finset hdisj_F fun _ _ => measurableSet_ball
        have hle1 : ∑ x ∈ F, ENNReal.ofReal (ext.C_Ahlf⁻¹ * r ^ (N - 1)) ≤
            hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32)) := by
          calc ∑ x ∈ F, ENNReal.ofReal (ext.C_Ahlf⁻¹ * r ^ (N - 1))
              ≤ ∑ x ∈ F, ((hausdorffEuc (N - 1)).restrict K_t) (Metric.ball x r) := Finset.sum_le_sum fun x hxF => by
                rw [Measure.restrict_apply measurableSet_ball, inter_comm]
                have hfin_x : hausdorffEuc (N - 1) (K_t ∩ Metric.ball x r) ≠ ⊤ :=
                  ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t (hB_in32 x (hFu hxF)))) hK32_fin)
                rw [← ENNReal.ofReal_toReal hfin_x]
                exact ENNReal.ofReal_le_ofReal (hAhlf x ⟨(hu_sub (hFu hxF)).1, Metric.ball_subset_ball (by norm_num) (hu_sub (hFu hxF)).2⟩
                  r hr ((hB_in32 x (hFu hxF)).trans (Metric.ball_subset_ball (by norm_num)))).1
            _ = ((hausdorffEuc (N - 1)).restrict K_t) (⋃ x ∈ F, Metric.ball x r) := hsum_eq.symm
            _ ≤ ((hausdorffEuc (N - 1)).restrict K_t) (Metric.ball (0 : Euc N) (1 / 32)) :=
                measure_mono (iUnion₂_subset fun x hxF => hB_in32 x (hFu hxF))
            _ = hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32)) := by
                rw [Measure.restrict_apply measurableSet_ball, inter_comm]
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle1
        have hreal := ENNReal.toReal_mono (ne_of_lt hK32_fin) hle1
        rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
      have hu_fin : u.Finite := by
        by_contra hinf
        let Mnat : ℕ := Nat.floor ((hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32))).toReal /
          (ext.C_Ahlf⁻¹ * r ^ (N - 1))) + 1
        obtain ⟨F, hFu, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf Mnat
        have h1 := hcard_le F hFu; rw [hFcard] at h1
        have h2 : (hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32))).toReal / (ext.C_Ahlf⁻¹ * r ^ (N - 1)) < (Mnat : ℝ) := by
          dsimp only [Mnat]; push_cast; exact Nat.lt_floor_add_one _
        have h3 := (div_lt_iff₀ (by positivity : 0 < ext.C_Ahlf⁻¹ * r ^ (N - 1))).mp h2
        linarith
      let Fu : Finset (Euc N) := hu_fin.toFinset
      have hFu_eq : (Fu : Set (Euc N)) = u := Set.Finite.coe_toFinset hu_fin
      -- Bound ∫_{S64} ≤ ∑_{x ∈ Fu} ∫_{S64 ∩ B(x, 4r)}!
      have hsum_int : (∫ y in S64, ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤
          ∑ x ∈ Fu, ∫ y in S64 ∩ Metric.ball x (4 * r), ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1) := by
        have hcovS : S64 ⊆ ⋃ x ∈ Fu, S64 ∩ Metric.ball x (4 * r) := fun y hy => by
          obtain ⟨x, hxu, hyB⟩ := mem_iUnion₂.mp (hcov_4r (hred_sub_K hy))
          exact mem_iUnion₂.mpr ⟨x, hu_fin.mem_toFinset.mpr hxu, hy, hyB⟩
        -- Prove by induction on Finset using setIntegral_union_le for nonnegative integrands!
        have hle_biU : (∫ y in S64, ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤
            ∫ y in ⋃ x ∈ Fu, S64 ∩ Metric.ball x (4 * r), ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1) := by
          have heq_u : (⋃ x ∈ Fu, S64 ∩ Metric.ball x (4 * r)) = S64 := subset_antisymm
            (iUnion₂_subset fun _ _ => inter_subset_left) hcovS
          rw [heq_u]
        -- Even simpler: pointwise 1_{S64}(y) ≤ ∑_{x ∈ Fu} 1_{S64 ∩ B(x, 4r)}(y) inside integral over S64!
        have hpt_sum : ∀ y ∈ S64, ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ≤
            ∑ x ∈ Fu, (Metric.ball x (4 * r)).indicator (fun w => ‖innerUnitNormal Ωp_t w - ν_lim w‖ ^ 2) y := fun y hy => by
          obtain ⟨x, hxu, hyB⟩ := mem_iUnion₂.mp (hcov_4r (hred_sub_K hy))
          have hmemF : x ∈ Fu := hu_fin.mem_toFinset.mpr hxu
          have h1 := Finset.single_le_sum (f := fun z => (Metric.ball z (4 * r)).indicator
            (fun w => ‖innerUnitNormal Ωp_t w - ν_lim w‖ ^ 2) y)
            (fun z _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) y) hmemF
          rwa [Set.indicator_of_mem hyB] at h1
        have hle_s : (∫ y in S64, ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤
            ∫ y in S64, (∑ x ∈ Fu, (Metric.ball x (4 * r)).indicator (fun w => ‖innerUnitNormal Ωp_t w - ν_lim w‖ ^ 2) y)
              ∂hausdorffEuc (N - 1) := by
          have h_ae : ∀ᵐ y ∂((hausdorffEuc (N - 1)).restrict S64),
              ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ≤
                ∑ x ∈ Fu, (Metric.ball x (4 * r)).indicator (fun w => ‖innerUnitNormal Ωp_t w - ν_lim w‖ ^ 2) y := by
            rw [hreq64, ae_restrict_iff' hK64_meas, MeasureTheory.ae_iff]
            refine measure_mono_null (fun y hy => ?_) hK64_null
            simp only [mem_ofPred_eq, not_imp] at hy
            refine ⟨hy.1, fun hyS => hy.2 (hpt_sum y hyS)⟩
          exact integral_mono_ae hint_diff
            (step2_integrable_finset_sum Fu fun x _ => hint_diff.indicator measurableSet_ball) h_ae
        rw [step2_integral_finset_sum Fu fun x _ => hint_diff.indicator measurableSet_ball] at hle_s
        refine le_trans hle_s (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        rw [setIntegral_indicator measurableSet_ball]
      -- Bound each ball term ≤ (4 * 4^{N-1} C_7 ε₁ 4^α + 2 C_Ahlf 4^{N-1} C_9^2 ε₁ 4^α) * r^{N-1+α}!
      have hterm_le : ∀ x ∈ Fu,
          (∫ y in S64 ∩ Metric.ball x (4 * r), ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤
            (4 * (4 : ℝ) ^ (N - 1) * C_7 * ε₁ * (4 : ℝ) ^ α +
              2 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * C_9 ^ 2 * ε₁ * (4 : ℝ) ^ α) * r ^ (N - 1) * r ^ α := by
        intro x hxF
        have hxu : x ∈ u := hu_fin.mem_toFinset.mp hxF
        have hx14 : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) := ⟨(hu_sub hxu).1, Metric.ball_subset_ball (by norm_num) (hu_sub hxu).2⟩
        have hBx4r_1 : Metric.ball x (4 * r) ⊆ Metric.ball (0 : Euc N) 1 := fun w hw => by
          rw [Metric.mem_ball] at hw ⊢; have : dist x 0 < 1 / 64 := Metric.mem_ball.mp (hu_sub hxu).2; linarith [dist_triangle w x 0]
        have hperim_4r : perimeter Ωp_t (Metric.ball x (4 * r)) = hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x (4 * r)) :=
          ext.afp00_degiorgi_perim Ωp_t _ Metric.isOpen_ball hΩp_open.measurableSet
            (by rw [hperim_eq _ Metric.isOpen_ball hBx4r_1]
                exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hBx4r_1)) hK_fin1)
        have hμ4r_fin : hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x (4 * r)) < ⊤ := by
          rw [← hperim_4r, hperim_eq _ Metric.isOpen_ball hBx4r_1]
          exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K_t hBx4r_1)) hK_fin1
        have hμ4r_up : (hausdorffEuc (N - 1) (reducedBoundary Ωp_t ∩ Metric.ball x (4 * r))).toReal ≤ ext.C_Ahlf * (4 * r) ^ (N - 1) := by
          rw [← hperim_4r, hperim_eq _ Metric.isOpen_ball hBx4r_1]
          exact (hAhlf x ⟨hx14.1, Metric.ball_subset_ball (by norm_num) hx14.2⟩ (4 * r) (by positivity) hBx4r_1).2
        have hS4_sub : S64 ∩ Metric.ball x (4 * r) ⊆ reducedBoundary Ωp_t ∩ Metric.ball x (4 * r) := fun y hy => ⟨hy.1.1, hy.2⟩
        have hpt : ∀ y ∈ S64 ∩ Metric.ball x (4 * r),
            ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ≤
              2 * ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 + 2 * (C_9 * Real.sqrt ε₁ * (4 * r) ^ (α / 2)) ^ 2 := fun y hy => by
          have hy14 : y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) :=
            ⟨(hred_sub_K hy.1).1, Metric.ball_subset_ball (by norm_num) (hred_sub_K hy.1).2⟩
          have hhold := hν_hold x hx14 y hy14
          have hdy : dist x y ≤ 4 * r := by rw [dist_comm]; exact le_of_lt (Metric.mem_ball.mp hy.2)
          have hν_le : ‖ν_lim x - ν_lim y‖ ≤ C_9 * Real.sqrt ε₁ * (4 * r) ^ (α / 2) :=
            le_trans hhold (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdy (by positivity)) (by positivity))
          have htri : ‖innerUnitNormal Ωp_t y - ν_lim y‖ ≤ ‖innerUnitNormal Ωp_t y - ν_lim x‖ + ‖ν_lim x - ν_lim y‖ := by
            have hre : innerUnitNormal Ωp_t y - ν_lim y = (innerUnitNormal Ωp_t y - ν_lim x) + (ν_lim x - ν_lim y) := by abel
            rw [hre]; exact norm_add_le _ _
          nlinarith [norm_nonneg (innerUnitNormal Ωp_t y - ν_lim y), norm_nonneg (innerUnitNormal Ωp_t y - ν_lim x),
            norm_nonneg (ν_lim x - ν_lim y), sq_nonneg (‖innerUnitNormal Ωp_t y - ν_lim x‖ - ‖ν_lim x - ν_lim y‖),
            pow_le_pow_left₀ (norm_nonneg _) hν_le 2]
        have hint_x : IntegrableOn (fun y => ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2)
            (reducedBoundary Ωp_t ∩ Metric.ball x (4 * r)) (hausdorffEuc (N - 1)) := by
          have hK4_meas : MeasurableSet (K_t ∩ Metric.ball x (4 * r)) := by
            obtain ⟨_, FK, hFK, hKF⟩ := hK_cl
            have : K_t ∩ Metric.ball x (4 * r) = FK ∩ Metric.ball x (4 * r) := by
              rw [hKF, inter_assoc, inter_eq_right.mpr hBx4r_1]
            rw [this]; exact hFK.measurableSet.inter measurableSet_ball
          have hred4_sub : reducedBoundary Ωp_t ∩ Metric.ball x (4 * r) ⊆ K_t ∩ Metric.ball x (4 * r) := by
            -- Reuse the same openness argument on B_1
            intro y ⟨⟨ν, hν1, hν2⟩, hy4⟩
            refine ⟨?_, hy4⟩
            by_contra hyNotK
            have hνn : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν1
            have hmem : y ∈ (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
              rw [← hΩ_cov]; exact ⟨hBx4r_1 hy4, hyNotK⟩
            rcases hmem.1 with hyΩp | hyΩm
            · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩp_open y hyΩp
              obtain ⟨t, ⟨hlt, _, htδ⟩, ht0⟩ := (((hν2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
                (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
              have hsub : Metric.ball (y - (t / 2) • ν) (t / 4) ⊆ symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y t := fun w hw => by
                have hwd : ‖w - (y - (t / 2) • ν)‖ < t / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
                have hwB : w ∈ Metric.ball y t := by
                  rw [Metric.mem_ball, dist_eq_norm]; have hre : w - y = (w - (y - (t / 2) • ν)) - (t / 2) • ν := by abel
                  have h1 : ‖(t / 2) • ν‖ = t / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνn, mul_one]
                  calc ‖w - y‖ ≤ ‖w - (y - (t / 2) • ν)‖ + ‖(t / 2) • ν‖ := by rw [hre]; exact norm_sub_le _ _
                    _ < t := by linarith
                have hw_neg : inner ℝ (w - y) ν < 0 := by
                  have hre : w - y = (w - (y - (t / 2) • ν)) - (t / 2) • ν := by abel
                  rw [hre, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]
                  have h1 : |inner ℝ (w - (y - (t / 2) • ν)) ν| < t / 4 := lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact hwd)
                  linarith [(abs_lt.mp h1).2]
                exact ⟨Or.inl ⟨hBδ (Metric.ball_subset_ball htδ hwB), by simpa using le_of_lt hw_neg⟩, hwB⟩
              have hvol_pos : 0 < (volume (Metric.ball y t)).toReal := ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y ht0)) (ne_of_lt measure_ball_lt_top)
              have hvol_sm : (volume (Metric.ball (y - (t / 2) • ν) (t / 4))).toReal = (1 / 4 : ℝ) ^ N * (volume (Metric.ball y t)).toReal := by
                rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < t / 4), Measure.addHaar_ball_of_pos volume _ ht0,
                  ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
                  finrank_euclideanSpace_fin, show t / 4 = (1 / 4) * t by ring, mul_pow]; ring
              have h1 := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right) measure_ball_lt_top)) (measure_mono hsub)
              rw [hvol_sm] at h1; rw [div_lt_iff₀ hvol_pos] at hlt; linarith
            · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩm_open y hyΩm
              obtain ⟨t, ⟨hlt, _, htδ⟩, ht0⟩ := (((hν2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
                (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
              have hsub : Metric.ball (y + (t / 2) • ν) (t / 4) ⊆ symmDiff Ωp_t { w | 0 < inner ℝ (w - y) ν } ∩ Metric.ball y t := fun w hw => by
                have hwd : ‖w - (y + (t / 2) • ν)‖ < t / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
                have hwB : w ∈ Metric.ball y t := by
                  rw [Metric.mem_ball, dist_eq_norm]; have hre : w - y = (w - (y + (t / 2) • ν)) + (t / 2) • ν := by abel
                  have h1 : ‖(t / 2) • ν‖ = t / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνn, mul_one]
                  calc ‖w - y‖ ≤ ‖w - (y + (t / 2) • ν)‖ + ‖(t / 2) • ν‖ := by rw [hre]; exact norm_add_le _ _
                    _ < t := by linarith
                have hw_pos : 0 < inner ℝ (w - y) ν := by
                  have hre : w - y = (w - (y + (t / 2) • ν)) + (t / 2) • ν := by abel
                  rw [hre, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]
                  have h1 : |inner ℝ (w - (y + (t / 2) • ν)) ν| < t / 4 := lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact hwd)
                  linarith [(abs_lt.mp h1).1]
                exact ⟨Or.inr ⟨hw_pos, Set.disjoint_right.mp hΩ_disj (hBδ (Metric.ball_subset_ball htδ hwB))⟩, hwB⟩
              have hvol_pos : 0 < (volume (Metric.ball y t)).toReal := ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume y ht0)) (ne_of_lt measure_ball_lt_top)
              have hvol_sm : (volume (Metric.ball (y + (t / 2) • ν) (t / 4))).toReal = (1 / 4 : ℝ) ^ N * (volume (Metric.ball y t)).toReal := by
                rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < t / 4), Measure.addHaar_ball_of_pos volume _ ht0,
                  ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
                  finrank_euclideanSpace_fin, show t / 4 = (1 / 4) * t by ring, mul_pow]; ring
              have h1 := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right) measure_ball_lt_top)) (measure_mono hsub)
              rw [hvol_sm] at h1; rw [div_lt_iff₀ hvol_pos] at hlt; linarith
          have hK4_null : hausdorffEuc (N - 1) ((K_t ∩ Metric.ball x (4 * r)) \ (reducedBoundary Ωp_t ∩ Metric.ball x (4 * r))) = 0 := by
            have hsub_n : (K_t ∩ Metric.ball x (4 * r)) \ (reducedBoundary Ωp_t ∩ Metric.ball x (4 * r)) ⊆
                (K_t \ reducedBoundary Ωp_t) ∩ Metric.ball (0 : Euc N) 1 :=
              fun y ⟨⟨hyK, hy4⟩, hnot⟩ => ⟨⟨hyK, fun hyR => hnot ⟨hyR, hy4⟩⟩, hBx4r_1 hy4⟩
            exact measure_mono_null hsub_n hK_red_null
          have haem4 := innerUnitNormal_aestronglyMeasurable hN Ωp_t K_t (Metric.ball x (4 * r))
            hΩp_open.measurableSet hK4_meas hred4_sub hK4_null
          refine (integrableOn_const (ne_of_lt hμ4r_fin) (C := (4 : ℝ))).mono'
            ((haem4.sub aestronglyMeasurable_const).norm.pow 2) (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : ‖innerUnitNormal Ωp_t y‖ ≤ 1 := by
            unfold innerUnitNormal; split_ifs with h
            · exact le_of_eq (by simpa [Metric.mem_sphere] using (Classical.choose_spec h).1)
            · simp
          have h2 : ‖ν_lim x‖ = 1 := (hν_spec x hx14).1
          have h3 : ‖innerUnitNormal Ωp_t y - ν_lim x‖ ≤ 2 := le_trans (norm_sub_le _ _) (by linarith)
          nlinarith [norm_nonneg (innerUnitNormal Ωp_t y - ν_lim x)]
        have hS4_ae : ∀ᵐ y ∂((hausdorffEuc (N - 1)).restrict (S64 ∩ Metric.ball x (4 * r))),
            ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ≤
              2 * ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 + 2 * (C_9 * Real.sqrt ε₁ * (4 * r) ^ (α / 2)) ^ 2 := by
          have hreq4 : (hausdorffEuc (N - 1)).restrict (S64 ∩ Metric.ball x (4 * r)) =
              (hausdorffEuc (N - 1)).restrict ((K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) ∩ Metric.ball x (4 * r)) := by
            rw [inter_comm S64, ← Measure.restrict_restrict measurableSet_ball, hreq64,
              Measure.restrict_restrict measurableSet_ball, inter_comm]
          rw [hreq4, ae_restrict_iff' (hK64_meas.inter measurableSet_ball), MeasureTheory.ae_iff]
          refine measure_mono_null (fun y hy => ?_) hK64_null
          simp only [mem_ofPred_eq, not_imp] at hy
          refine ⟨hy.1.1, fun hyS => hy.2 (hpt y ⟨hyS, hy.1.2⟩)⟩
        have hle1 := integral_mono_ae (hint_diff.mono_set inter_subset_left)
          (((hint_x.mono_set hS4_sub).const_mul 2).add (integrableOn_const
            (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hμ64_fin)))) hS4_ae
        dsimp only [Pi.add_apply] at hle1
        rw [integral_add ((hint_x.mono_set hS4_sub).const_mul 2)
          (integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hμ64_fin))),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hle1
        have hle2 : (∫ y in S64 ∩ Metric.ball x (4 * r), ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1)) ≤
            ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x (4 * r), ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1) :=
          setIntegral_mono_set hint_x (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hS4_sub)
        have hμ_le : (hausdorffEuc (N - 1) (S64 ∩ Metric.ball x (4 * r))).toReal ≤ ext.C_Ahlf * (4 * r) ^ (N - 1) :=
          le_trans (ENNReal.toReal_mono (ne_of_lt hμ4r_fin) (measure_mono hS4_sub)) hμ4r_up
        have htilt4 := (hν_spec x hx14).2.2 (4 * r) (by positivity) (by linarith)
        have htilt4_int : (∫ y in reducedBoundary Ωp_t ∩ Metric.ball x (4 * r),
              ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1)) =
            2 * (4 * r) ^ (N - 1) * tiltExcess Ωp_t x (4 * r) (ν_lim x) := by
          unfold tiltExcess
          have hpow : (4 * r) ^ (N - 1) * (4 * r) ^ (1 - (N : ℤ)) = 1 := by
            have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
            rw [this, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (by positivity))]
          calc (∫ y in reducedBoundary Ωp_t ∩ Metric.ball x (4 * r),
                  ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1))
              = ((4 * r) ^ (N - 1) * (4 * r) ^ (1 - (N : ℤ))) *
                  ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x (4 * r),
                    ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1) := by rw [hpow, one_mul]
            _ = 2 * (4 * r) ^ (N - 1) * ((4 * r) ^ (1 - (N : ℤ)) * (1 / 2) *
                  ∫ y in reducedBoundary Ωp_t ∩ Metric.ball x (4 * r),
                    ‖innerUnitNormal Ωp_t y - ν_lim x‖ ^ 2 ∂hausdorffEuc (N - 1)) := by ring
        have h4r_sq : ((4 * r) ^ (α / 2)) ^ 2 = (4 : ℝ) ^ α * r ^ α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show α / 2 * (2 : ℕ) = α by ring,
            Real.mul_rpow (by norm_num) (le_of_lt hr)]
        have h4r_α : (4 * r) ^ α = (4 : ℝ) ^ α * r ^ α := Real.mul_rpow (by norm_num) (le_of_lt hr)
        have h4r_N : (4 * r) ^ (N - 1) = (4 : ℝ) ^ (N - 1) * r ^ (N - 1) := mul_pow 4 r (N - 1)
        have hsq_c9 : (C_9 * Real.sqrt ε₁ * (4 * r) ^ (α / 2)) ^ 2 = C_9 ^ 2 * ε₁ * ((4 : ℝ) ^ α * r ^ α) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hε₁_pos), h4r_sq]
        rw [hsq_c9] at hle1; rw [h4r_α] at htilt4
        calc (∫ y in S64 ∩ Metric.ball x (4 * r), ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1))
            ≤ 2 * (2 * (4 * r) ^ (N - 1) * (C_7 * ε₁ * ((4 : ℝ) ^ α * r ^ α))) +
              (ext.C_Ahlf * (4 * r) ^ (N - 1)) * (2 * (C_9 ^ 2 * ε₁ * ((4 : ℝ) ^ α * r ^ α))) := by
              have h1 := mul_le_mul_of_nonneg_left htilt4 (by positivity : 0 ≤ 2 * (4 * r) ^ (N - 1))
              have h2 := mul_le_mul_of_nonneg_right hμ_le (by positivity : 0 ≤ 2 * (C_9 ^ 2 * ε₁ * ((4 : ℝ) ^ α * r ^ α)))
              linarith [hle1, hle2, htilt4_int]
          _ = (4 * (4 : ℝ) ^ (N - 1) * C_7 * ε₁ * (4 : ℝ) ^ α +
                2 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * C_9 ^ 2 * ε₁ * (4 : ℝ) ^ α) * r ^ (N - 1) * r ^ α := by
              rw [h4r_N]; ring
      have hcard_Fu := hcard_le Fu (by rw [hFu_eq])
      have hcard_r : (Fu.card : ℝ) * r ^ (N - 1) ≤
          ext.C_Ahlf * (hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) (1 / 32))).toReal := by
        have hmul := mul_le_mul_of_nonneg_left hcard_Fu (le_of_lt hCA_pos)
        have hl : ext.C_Ahlf * ((Fu.card : ℝ) * (ext.C_Ahlf⁻¹ * r ^ (N - 1))) = (Fu.card : ℝ) * r ^ (N - 1) := by
          field_simp [ne_of_gt hCA_pos]
        linarith
      calc (∫ y in S64, ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1))
          ≤ ∑ _x ∈ Fu, ((4 * (4 : ℝ) ^ (N - 1) * C_7 * ε₁ * (4 : ℝ) ^ α +
              2 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * C_9 ^ 2 * ε₁ * (4 : ℝ) ^ α) * r ^ (N - 1) * r ^ α) :=
            le_trans hsum_int (Finset.sum_le_sum hterm_le)
        _ = ((Fu.card : ℝ) * r ^ (N - 1)) * (4 * (4 : ℝ) ^ (N - 1) * C_7 * ε₁ * (4 : ℝ) ^ α +
              2 * ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * C_9 ^ 2 * ε₁ * (4 : ℝ) ^ α) * r ^ α := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ C_vit * r ^ α := by
            dsimp only [C_vit]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_r (by positivity))
              (Real.rpow_nonneg (le_of_lt hr) _)
    -- Let r → 0⁺: ∫_{S64} ‖ν_E - ν_lim‖² = 0!
    have hint_zero : (∫ y in S64, ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2 ∂hausdorffEuc (N - 1)) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
      have hlim0 : Tendsto (fun r : ℝ => C_vit * r ^ α) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (ne_of_gt hα0), mul_zero] using
          ((Real.continuousAt_rpow_const 0 α (Or.inr (le_of_lt hα0))).tendsto.mono_left nhdsWithin_le_nhds |>.const_mul C_vit)
      exact ge_of_tendsto hlim0 (Filter.eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100))
        fun r ⟨hr0, hr100⟩ => hvit_le r hr0 hr100)
    have hae_eq0 : (fun y => ‖innerUnitNormal Ωp_t y - ν_lim y‖ ^ 2) =ᵐ[(hausdorffEuc (N - 1)).restrict S64] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_diff).mp hint_zero
    have hnull_neq : hausdorffEuc (N - 1) { y ∈ S64 | innerUnitNormal Ωp_t y ≠ ν_lim y } = 0 := by
      rw [hreq64] at hae_eq0
      have h1 := MeasureTheory.ae_iff.mp ((ae_restrict_iff' hK64_meas).mp hae_eq0)
      refine measure_mono_null (fun y ⟨hyS, hne⟩ => ?_) h1
      simp only [mem_ofPred_eq, Pi.zero_apply, not_imp]
      exact ⟨hred_sub_K hyS, fun h0 => hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))⟩
    have hcov_bad : { y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 64) | ¬ HasInnerUnitNormal Ωp_t y (ν_lim y) } ⊆
        ((K_t ∩ Metric.ball (0 : Euc N) (1 / 64)) \ S64) ∪ { y ∈ S64 | innerUnitNormal Ωp_t y ≠ ν_lim y } := by
      intro y ⟨hyK64, hnotH⟩
      by_cases hyS : y ∈ S64
      · refine Or.inr ⟨hyS, fun heq => hnotH ?_⟩
        rw [← heq]; unfold innerUnitNormal; split_ifs with h
        · exact Classical.choose_spec h
        · exact absurd hyS.1 h
      · exact Or.inl ⟨hyK64, hyS⟩
    exact measure_mono_null hcov_bad (measure_union_null hK64_null hnull_neq)
  -- Push null set to L^{N-1} on B^{N-1}(0, 1/64) and apply ext.afp00_lipschitz_holder_normal_c1alpha!
  let ν_f : Euc (N - 1) → Euc N := fun y' => ν_lim (embed y' (g y'))
  let C_ν_real : ℝ := C_9 * Real.sqrt ε₁ * (5 / 4 : ℝ) ^ (α / 2)
  let C_ν : ℝ≥0 := ⟨C_ν_real, by dsimp only [C_ν_real]; positivity⟩
  have hνf_hold : HolderOnWith C_ν ⟨α / 2, by positivity⟩ ν_f (Metric.ball (0 : Euc (N - 1)) (1 / 64)) := by
    intro x' hx' y' hy'
    have hbound : ‖ν_f x' - ν_f y'‖ ≤ C_ν_real * (dist x' y') ^ (α / 2) := by
      have hx_in : embed x' (g x') ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) :=
        ⟨(hg_spec x' hx').2.1, Metric.ball_subset_ball (by norm_num) (hg_spec x' hx').2.2⟩
      have hy_in : embed y' (g y') ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) :=
        ⟨(hg_spec y' hy').2.1, Metric.ball_subset_ball (by norm_num) (hg_spec y' hy').2.2⟩
      have h1 := hν_hold _ hx_in _ hy_in
      have hdist_le : dist (embed x' (g x')) (embed y' (g y')) ≤ (5 / 4) * dist x' y' := by
        rw [dist_eq_norm, dist_eq_norm]
        have hre : embed x' (g x') - embed y' (g y') = embed (x' - y') (g x' - g y') := by
          ext i; simp only [embed, PiLp.sub_apply, euc_equiv_symm_apply]; split_ifs <;> rfl
        rw [hre]
        have hgl : |g x' - g y'| ≤ (1 / 4) * ‖x' - y'‖ := by
          have := hg_lip.dist_le_mul x' hx' y' hy'
          simpa [Real.dist_eq, dist_eq_norm] using this
        have hsq : ‖embed (x' - y') (g x' - g y')‖ ^ 2 ≤ ((5 / 4) * ‖x' - y'‖) ^ 2 := by
          rw [hembed_norm_sq]; nlinarith [abs_nonneg (g x' - g y'), sq_abs (g x' - g y'), norm_nonneg (x' - y')]
        nlinarith [norm_nonneg (embed (x' - y') (g x' - g y')), norm_nonneg (x' - y')]
      have hpow := Real.rpow_le_rpow dist_nonneg hdist_le (by positivity : (0 : ℝ) ≤ α / 2)
      rw [Real.mul_rpow (by norm_num) dist_nonneg] at hpow
      calc ‖ν_f x' - ν_f y'‖ ≤ C_9 * Real.sqrt ε₁ * (dist (embed x' (g x')) (embed y' (g y'))) ^ (α / 2) := h1
        _ ≤ C_9 * Real.sqrt ε₁ * ((5 / 4 : ℝ) ^ (α / 2) * (dist x' y') ^ (α / 2)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C_ν_real * (dist x' y') ^ (α / 2) := by dsimp only [C_ν_real]; ring
    rw [edist_dist, edist_dist]
    change ENNReal.ofReal (dist (ν_f x') (ν_f y')) ≤ (C_ν : ℝ≥0∞) * (ENNReal.ofReal (dist x' y')) ^ (α / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
    have hC_eq : (C_ν : ℝ≥0∞) = ENNReal.ofReal C_ν_real := ENNReal.ofReal_coe_nnreal.symm
    rw [hC_eq, ← ENNReal.ofReal_mul (by dsimp only [C_ν_real]; positivity)]
    exact ENNReal.ofReal_le_ofReal (by rwa [dist_eq_norm])
  have hνf_unit : ∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 64), ‖ν_f y'‖ = 1 ∧ 19 / 20 ≤ lastCoord hN (ν_f y') := by
    intro y' hy'
    have hy_in : embed y' (g y') ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4) :=
      ⟨(hg_spec y' hy').2.1, Metric.ball_subset_ball (by norm_num) (hg_spec y' hy').2.2⟩
    refine ⟨(hν_spec _ hy_in).1, ?_⟩
    have h20 := (hν_spec _ hy_in).2.1
    have hdiff : |lastCoord hN (ν_f y') - 1| ≤ 1 / 20 := by
      have h1 := PiLp.norm_apply_le (ν_f y' - eN) ⟨N - 1, by omega⟩
      simpa [lastCoord, eN, Real.norm_eq_abs] using le_trans h1 h20
    linarith [(abs_le.mp hdiff).1]
  have hνf_ae : ∀ᵐ y' ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 128))),
      HasInnerUnitNormal { x : Euc N | g (projHoriz hN x) < lastCoord hN x } (embed y' (g y')) (ν_f y') := by
    -- For every y' ∈ B(0, 1/128), embed y' (g y') ∈ B(0, 1/64) and on B(0, 1/64) the epigraph equals Ωp_t!
    have hembed_in64 : ∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128), embed y' (g y') ∈ Metric.ball (0 : Euc N) (1 / 64) :=
      fun y' hy' => by
        rw [Metric.mem_ball, dist_zero_right]
        have hy'n : ‖y'‖ < 1 / 128 := by simpa [Metric.mem_ball, dist_zero_right] using hy'
        have hgn : |g y'| ≤ 2 * ε₁ := (hg_spec y' (Metric.ball_subset_ball (by norm_num) hy')).1
        have hsq : ‖embed y' (g y')‖ ^ 2 < (1 / 64) ^ 2 := by
          rw [hembed_norm_sq]; nlinarith [norm_nonneg y', abs_le.mp hgn, hε₁_256]
        nlinarith [norm_nonneg (embed y' (g y'))]
    set BadK : Set (Euc N) := { y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 64) | ¬ HasInnerUnitNormal Ωp_t y (ν_lim y) }
    have hBadK_μ0 : μH[((N - 1 : ℕ) : ℝ)] BadK = 0 := by
      have hN1 : N - 1 ≠ 0 := by omega
      have hvol_pos : 0 < unitBallVol (N - 1) := by
        unfold unitBallVol; simp only [hN1, ↓reduceIte]
        exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)) (ne_of_lt measure_ball_lt_top)
      have hc_ne : ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h1 := hν_ae_K
      unfold hausdorffEuc at h1; simp only [hN1, ↓reduceIte, smul_apply, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left hc_ne
    -- projHoriz hN is 1-Lipschitz, and WithLp.ofLp is 1-Lipschitz, so volume(projHoriz '' BadK) = μH[N-1](ofLp '' projHoriz '' BadK) = 0!
    have hproj_lip : LipschitzWith 1 (projHoriz hN) := LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsq : ‖projHoriz hN a - projHoriz hN b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
        have hre : projHoriz hN a - projHoriz hN b = projHoriz hN (a - b) := by ext i; simp [projHoriz]
        rw [hre]
        have h1 : ‖projHoriz hN (a - b)‖ ^ 2 + (lastCoord hN (a - b)) ^ 2 = ‖a - b‖ ^ 2 := by
          rw [← hembed_norm_sq, hembed_eta]
        nlinarith [sq_nonneg (lastCoord hN (a - b))]
      nlinarith [norm_nonneg (projHoriz hN a - projHoriz hN b), norm_nonneg (a - b)]
    have hofLp_lip : LipschitzWith 1 (WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
        intro j; rw [Real.dist_eq, dist_eq_norm]; exact PiLp.norm_apply_le (a - b) j
    have hvol_proj_zero : volume (projHoriz hN '' BadK) = 0 := by
      have hmp := PiLp.volume_preserving_ofLp (Fin (N - 1))
      have h1 : volume (projHoriz hN '' BadK) =
          volume ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' (projHoriz hN '' BadK)) := by
        have h := hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin (N - 1) → ℝ)).symm.measurableEmbedding
          ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' (projHoriz hN '' BadK))
        rw [Set.preimage_image_eq _ (WithLp.ofLp_injective 2)] at h
        exact h
      have hcard : (Fintype.card (Fin (N - 1)) : ℝ) = ((N - 1 : ℕ) : ℝ) := by simp
      rw [h1, ← MeasureTheory.hausdorffMeasure_pi_real, hcard]
      have h2 := (hofLp_lip.comp hproj_lip).hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1)) BadK
      rw [hBadK_μ0, mul_zero] at h2
      have hcomp_im : ((WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) ∘ projHoriz hN) '' BadK =
          (WithLp.ofLp : Euc (N - 1) → Fin (N - 1) → ℝ) '' (projHoriz hN '' BadK) := Set.image_comp _ _ _
      rw [hcomp_im] at h2
      exact le_antisymm h2 zero_le
    rw [ae_restrict_iff' measurableSet_ball, MeasureTheory.ae_iff]
    refine measure_mono_null (fun y' hy' => ?_) hvol_proj_zero
    simp only [mem_ofPred_eq, not_imp] at hy'
    obtain ⟨hy'B, hnotH⟩ := hy'
    refine ⟨embed y' (g y'), ⟨⟨(hg_spec y' (Metric.ball_subset_ball (by norm_num) hy'B)).2.1, hembed_in64 y' hy'B⟩, ?_⟩,
      hembed_proj y' (g y')⟩
    intro hH_Ωp
    apply hnotH
    refine ⟨hH_Ωp.1, ?_⟩
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (embed y' (g y')) (hembed_in64 y' hy'B)
    refine hH_Ωp.2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => ?_)
    have hset : symmDiff Ωp_t { w | 0 < inner ℝ (w - embed y' (g y')) (ν_f y') } ∩ Metric.ball (embed y' (g y')) t =
        symmDiff { x : Euc N | g (projHoriz hN x) < lastCoord hN x } { w | 0 < inner ℝ (w - embed y' (g y')) (ν_f y') } ∩
          Metric.ball (embed y' (g y')) t := by
      ext w; simp only [mem_inter_iff, Set.mem_symmDiff, mem_ofPred_eq]
      have hiff : w ∈ Metric.ball (embed y' (g y')) t → (w ∈ Ωp_t ↔ g (projHoriz hN w) < lastCoord hN w) := fun hw => by
        have hw64 := hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw)
        have hmem := Set.ext_iff.mp hΩp_eq_g w
        simp only [mem_inter_iff, mem_ofPred_eq, hw64, and_true, true_and] at hmem
        exact hmem
      by_cases hw : w ∈ Metric.ball (embed y' (g y')) t <;> simp [hw, hiff]
    rw [hset]
  -- Apply ext.afp00_lipschitz_holder_normal_c1alpha on B(0, 1/128)!
  obtain ⟨g_ext, C_g, hg_ext_eq, hg_ext_cd, hg_ext_hold⟩ :=
    ext.afp00_lipschitz_holder_normal_c1alpha g ν_f (1 / 128) ⟨α / 2, by positivity⟩ C_ν
      (by norm_num) (by exact_mod_cast (by positivity : (0 : ℝ) < α / 2)) hg0
      (hg_lip.mono (Metric.ball_subset_ball (by norm_num)))
      (hνf_hold.mono (Metric.ball_subset_ball (by norm_num)))
      (fun y' hy' => hνf_unit y' (Metric.ball_subset_ball (by norm_num) hy'))
      hνf_ae
  -- Slope bound ‖fderiv ℝ g_ext y'‖ ≤ 1/4 on B(0, 1/128) from 1/4-Lipschitzness of g!
  have hg_ext_slope : ∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128), ‖fderiv ℝ g_ext y'‖ ≤ 1 / 4 := by
    intro y' hy'
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hfd : HasFDerivAt g_ext (fderiv ℝ g_ext y') y' := (hg_ext_cd.differentiable (by simp) y').hasFDerivAt
    have hdir : HasDerivAt (fun t : ℝ => g_ext (y' + t • v)) (fderiv ℝ g_ext y' v) 0 := by
      have hline : HasDerivAt (fun t : ℝ => y' + t • v) v 0 := by
        have h1 : HasDerivAt (fun t : ℝ => y' + t • v) (0 + (1 : ℝ) • v) 0 :=
          (hasDerivAt_const (0 : ℝ) y').add ((hasDerivAt_id (0 : ℝ)).smul_const v)
        simpa using h1
      have hfd0 : HasFDerivAt g_ext (fderiv ℝ g_ext y') (y' + (0 : ℝ) • v) := by simpa using hfd
      exact hfd0.comp_hasDerivAt 0 hline
    have hlim : Tendsto (fun t : ℝ => |g_ext (y' + t • v) - g_ext y'| / |t|) (𝓝[≠] 0) (𝓝 ‖fderiv ℝ g_ext y' v‖) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hdir).norm
      simp only [slope_def_field, Real.norm_eq_abs, abs_div, sub_zero, zero_smul, add_zero] at h1
      exact h1
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y' hy'
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, |g_ext (y' + t • v) - g_ext y'| / |t| ≤ (1 / 4) * ‖v‖ := by
      let δ' := δ / (‖v‖ + 1)
      have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
      refine Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ'_pos)) self_mem_nhdsWithin)
        fun t ⟨htB, ht0⟩ => ?_
      have ht_abs : |t| < δ' := by simpa [Metric.mem_ball, Real.dist_eq] using htB
      have hyt_in : y' + t • v ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128) := hBδ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h1 : |t| * ‖v‖ < δ' * (‖v‖ + 1) := by nlinarith [norm_nonneg v, abs_nonneg t]
        have h2 : δ' * (‖v‖ + 1) = δ := div_mul_cancel₀ _ (by positivity)
        linarith)
      rw [hg_ext_eq _ hyt_in, hg_ext_eq _ hy']
      have hlip := hg_lip.dist_le_mul (y' + t • v) (Metric.ball_subset_ball (by norm_num) hyt_in)
        y' (Metric.ball_subset_ball (by norm_num) hy')
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      rw [div_le_iff₀ ht_pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hlip
    exact le_of_tendsto hlim hle_ev
  refine ⟨g_ext, C_g, hg_ext_cd, hg_ext_hold, by rw [hg_ext_eq 0 (Metric.mem_ball_self (by norm_num)), hg0],
    hg_ext_slope, ?_, ?_, ?_⟩
  · ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj128 : x ∈ Metric.ball (0 : Euc N) (1 / 128) → projHoriz hN x ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128) := fun hxB => by
      have hxn : ‖x‖ < 1 / 128 := by simpa [Metric.mem_ball, dist_zero_right] using hxB
      have hsq : ‖projHoriz hN x‖ ^ 2 + (lastCoord hN x) ^ 2 = ‖x‖ ^ 2 := by rw [← hembed_norm_sq, hembed_eta]
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg (projHoriz hN x), norm_nonneg x, sq_nonneg (lastCoord hN x)]
    constructor
    · rintro ⟨hxK, hxB⟩
      have h1 : x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 64) := ⟨hxK, Metric.ball_subset_ball (by norm_num) hxB⟩
      rw [hK_eq_g] at h1; exact ⟨hxB, by rw [hg_ext_eq _ (hproj128 hxB)]; exact h1.2⟩
    · rintro ⟨hxB, heq⟩
      rw [hg_ext_eq _ (hproj128 hxB)] at heq
      have h1 : x ∈ { y | y ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ lastCoord hN y = g (projHoriz hN y) } :=
        ⟨Metric.ball_subset_ball (by norm_num) hxB, heq⟩
      rw [← hK_eq_g] at h1; exact ⟨h1.1, hxB⟩
  · ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj128 : x ∈ Metric.ball (0 : Euc N) (1 / 128) → projHoriz hN x ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128) := fun hxB => by
      have hxn : ‖x‖ < 1 / 128 := by simpa [Metric.mem_ball, dist_zero_right] using hxB
      have hsq : ‖projHoriz hN x‖ ^ 2 + (lastCoord hN x) ^ 2 = ‖x‖ ^ 2 := by rw [← hembed_norm_sq, hembed_eta]
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg (projHoriz hN x), norm_nonneg x, sq_nonneg (lastCoord hN x)]
    constructor
    · rintro ⟨hxΩp, hxB⟩
      have h1 : x ∈ Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 64) := ⟨hxΩp, Metric.ball_subset_ball (by norm_num) hxB⟩
      rw [hΩp_eq_g] at h1; exact ⟨hxB, by rw [hg_ext_eq _ (hproj128 hxB)]; exact h1.2⟩
    · rintro ⟨hxB, hgt⟩
      rw [hg_ext_eq _ (hproj128 hxB)] at hgt
      have h1 : x ∈ { y | y ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ g (projHoriz hN y) < lastCoord hN y } :=
        ⟨Metric.ball_subset_ball (by norm_num) hxB, hgt⟩
      rw [← hΩp_eq_g] at h1; exact ⟨h1.1, hxB⟩
  · ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj128 : x ∈ Metric.ball (0 : Euc N) (1 / 128) → projHoriz hN x ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128) := fun hxB => by
      have hxn : ‖x‖ < 1 / 128 := by simpa [Metric.mem_ball, dist_zero_right] using hxB
      have hsq : ‖projHoriz hN x‖ ^ 2 + (lastCoord hN x) ^ 2 = ‖x‖ ^ 2 := by rw [← hembed_norm_sq, hembed_eta]
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg (projHoriz hN x), norm_nonneg x, sq_nonneg (lastCoord hN x)]
    constructor
    · rintro ⟨hxΩm, hxB⟩
      have h1 : x ∈ Ωm_t ∩ Metric.ball (0 : Euc N) (1 / 64) := ⟨hxΩm, Metric.ball_subset_ball (by norm_num) hxB⟩
      rw [hΩm_eq_g] at h1; exact ⟨hxB, by rw [hg_ext_eq _ (hproj128 hxB)]; exact h1.2⟩
    · rintro ⟨hxB, hlt⟩
      rw [hg_ext_eq _ (hproj128 hxB)] at hlt
      have h1 : x ∈ { y | y ∈ Metric.ball (0 : Euc N) (1 / 64) ∧ lastCoord hN y < g (projHoriz hN y) } :=
        ⟨Metric.ball_subset_ball (by norm_num) hxB, hlt⟩
      rw [← hΩm_eq_g] at h1; exact ⟨h1.1, hxB⟩


end Griffith325
