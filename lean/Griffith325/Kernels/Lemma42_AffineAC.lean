module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Griffith325

/-!
# Lemma 4.2: Affine Anti-Concentration on a Ball (`lem:affine-ac`)

Let `N ≥ 2`, `ρ₀ > 0`, `W = B^{N-1}(w_*, ρ₀) ⊆ ℝ^{N-1}`, and `L(w) = ⟨α, w⟩ + β`.
If `A ⊆ W` is measurable with `vol(A) ≥ (1/4) vol(W)` and `|L(w)| ≤ M₀` for all `w ∈ A`, then
`‖α‖ ≤ (C_ac(N) / ρ₀) * M₀` and `|L(w)| ≤ (1 + 2 * C_ac(N)) * M₀` for all `w ∈ W`,
where `C_ac(N) = 8 * ω_{N-2} / ω_{N-1}` (equals `4` for `N = 2`).
-/

/-- Dimension-dependent affine anti-concentration constant `C_ac(N) = 8 ω_{N-2} / ω_{N-1}`
(for `N = 2`, `ω_0 = 1` and `ω_1 = 2`, so `C_ac(2) = 4`). -/
noncomputable def cAffineAC (N : ℕ) : ℝ :=
  8 * unitBallVol (N - 2) / unitBallVol (N - 1)

/-- Positivity of `unitBallVol d` for every `d : ℕ`. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  split_ifs with h
  · norm_num
  · exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
      (ne_of_lt measure_ball_lt_top)

/-- Positivity of `cAffineAC N`. -/
theorem cAffineAC_pos (N : ℕ) : 0 < cAffineAC N := by
  unfold cAffineAC
  exact div_pos (mul_pos (by norm_num) (unitBallVol_pos (N - 2))) (unitBallVol_pos (N - 1))

private lemma ac_isometry_of_norm_eq {d : ℕ} (a b : Euc d) (hab : ‖a‖ = ‖b‖) :
    ∃ R : Euc d ≃ₗᵢ[ℝ] Euc d, R a = b := by
  by_cases heq : a = b
  · exact ⟨LinearIsometryEquiv.refl ℝ _, heq⟩
  let u := a - b
  have hu : u ≠ 0 := sub_ne_zero.mpr heq
  have hu' : inner ℝ u u ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  let k : Euc d → ℝ := fun x => 2 * inner ℝ u x / inner ℝ u u
  let f : Euc d → Euc d := fun x => x - k x • u
  have hk (x : Euc d) : k x * inner ℝ u u = 2 * inner ℝ u x :=
    div_mul_cancel₀ _ hu'
  have hka : k a = 1 := by
    apply (div_eq_iff hu').2
    have hc : inner ℝ b a = inner ℝ a b := real_inner_comm _ _
    simp only [u, inner_sub_left, inner_sub_right, hc, real_inner_self_eq_norm_sq, hab]
    ring
  have hff (x : Euc d) : f (f x) = x := by
    have hkf : k (f x) = -k x := by
      apply mul_right_cancel₀ hu'
      rw [hk, neg_mul, hk]
      change 2 * inner ℝ u (x - k x • u) = -(2 * inner ℝ u x)
      rw [inner_sub_right, real_inner_smul_right, hk]
      ring
    change f x - k (f x) • u = x
    rw [hkf, neg_smul, sub_neg_eq_add]
    exact sub_add_cancel _ _
  have hnorm (x : Euc d) : ‖f x‖ = ‖x‖ := by
    have hs : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hc : inner ℝ x u = inner ℝ u x := real_inner_comm _ _
      simp only [f, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hc, hk]
      ring
    nlinarith only [hs, norm_nonneg (f x), norm_nonneg x]
  let R : Euc d ≃ₗᵢ[ℝ] Euc d :=
    { toFun := f
      invFun := f
      left_inv := hff
      right_inv := hff
      map_add' := by
        intro x y
        have hadd : k (x + y) = k x + k y := by
          simp only [k, inner_add_right, mul_add, add_div]
        simp only [f, hadd, add_smul]
        rw [sub_add_sub_comm]
      map_smul' := by
        intro c x
        have hsmul : k (c • x) = c * k x := by
          simp only [k, real_inner_smul_right]
          ring
        change f (c • x) = c • f x
        simp only [f, hsmul, smul_sub, mul_smul]
      norm_map' := hnorm }
  refine ⟨R, ?_⟩
  change a - k a • u = b
  rw [hka, one_smul]
  exact sub_sub_cancel _ _

private lemma ac_coords_preserving (d : ℕ) :
    MeasurePreserving (fun x : Euc d => fun i : Fin d => x i) volume volume := by
  change MeasurePreserving (WithLp.ofLp : Euc d → Fin d → ℝ) volume volume
  first
  | apply EuclideanSpace.volume_preserving_ofLp
  | apply EuclideanSpace.volume_preserving_equiv
  | apply EuclideanSpace.volume_preserving
  | exact?
  | change MeasurePreserving (EuclideanSpace.equiv (Fin d) ℝ) volume volume
    exact?
  | have h : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → Euc d)
        volume volume := by
      exact?
    have hm : Measurable (WithLp.ofLp : Euc d → Fin d → ℝ) :=
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
    refine ⟨hm, ?_⟩
    rw [← h.map_eq, Measure.map_map hm h.measurable]
    exact Measure.map_id

private lemma ac_split_preserving (n : ℕ) :
    MeasurePreserving
      (fun x : Euc (n + 1) => (x 0, fun i : Fin n => x i.succ)) volume volume := by
  have hs : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      volume volume := by
    apply volume_preserving_piFinSuccAbove
  have h := hs.comp (ac_coords_preserving (n + 1))
  change MeasurePreserving
    (fun x : Euc (n + 1) =>
      (x 0, fun i : Fin n => x ((0 : Fin (n + 1)).succAbove i)))
    volume volume at h
  simpa only [Fin.zero_succAbove] using h

private lemma ac_dist_sq {d : ℕ} (x z : Euc d) :
    dist x z ^ 2 = ∑ i : Fin d, (x i - z i) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  change inner ℝ (x i - z i) (x i - z i) = (x i - z i) ^ 2
  rw [Real.inner_apply, pow_two]

private def ac_coordBall {d : ℕ} (z : Euc d) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | (∑ i : Fin d, (x i - z i) ^ 2) < r ^ 2}

private lemma ac_coordBall_measurable {d : ℕ} (z : Euc d) (r : ℝ) :
    MeasurableSet (ac_coordBall z r) := by
  have hc : Continuous (fun x : Fin d → ℝ => ∑ i : Fin d, (x i - z i) ^ 2) := by
    fun_prop
  exact (isOpen_lt hc
    (show Continuous (fun _ : Fin d → ℝ => r ^ 2) from continuous_const)).measurableSet

private lemma ac_coordBall_volume {d : ℕ} (z : Euc d) {r : ℝ} (hr : 0 < r) :
    volume (ac_coordBall z r) = volume (Metric.ball z r) := by
  have heq : (fun x : Euc d => fun i : Fin d => x i) ⁻¹' ac_coordBall z r =
      Metric.ball z r := by
    ext x
    change (∑ i : Fin d, (x i - z i) ^ 2) < r ^ 2 ↔ dist x z < r
    rw [← ac_dist_sq]
    exact sq_lt_sq₀ dist_nonneg hr.le
  rw [← (ac_coords_preserving d).measure_preimage
    (ac_coordBall_measurable z r).nullMeasurableSet, heq]

private lemma ac_ball_volume {d : ℕ} (x : Euc d) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal = r ^ d * unitBallVol d := by
  by_cases hd : d = 0
  · subst d
    have hu : ac_coordBall x r = Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      change (∑ i : Fin 0, (v i - x i) ^ 2) < r ^ 2
      simpa using (pow_pos hr 2)
    have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [← ac_coordBall_volume x hr, hu, hv]
    simp [unitBallVol]
  · letI : NeZero d := ⟨hd⟩
    have hdim : Module.finrank ℝ (Euc d) = d := by
      simp [Euc]
    rw [Measure.addHaar_ball volume x hr.le, unitBallVol, if_neg hd,
      ENNReal.toReal_mul, hdim]
    simp (disch := positivity) [ENNReal.toReal_ofReal]

private lemma ac_slab_volume {n : ℕ} {z α : Euc (n + 1)} {r β M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (ha : α ≠ 0)
    {A : Set (Euc (n + 1))} (hsub : A ⊆ Metric.ball z r)
    (hmeas : MeasurableSet A)
    (hL : ∀ w ∈ A, |inner ℝ α w + β| ≤ M) :
    (volume A).toReal ≤ 2 * M / ‖α‖ * (r ^ n * unitBallVol n) := by
  have ha' : 0 < ‖α‖ := norm_pos_iff.mpr ha
  let e : Euc (n + 1) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (fun i => if i = 0 then ‖α‖ else 0)
  have hecoord (i : Fin (n + 1)) : e i = if i = 0 then ‖α‖ else 0 := rfl
  have heinner (w : Euc (n + 1)) : inner ℝ e w = ‖α‖ * w 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [hecoord, Real.inner_apply, mul_comm]
  have he : ‖e‖ = ‖α‖ := by
    have hs : ‖e‖ ^ 2 = ‖α‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, heinner, hecoord, if_pos rfl, pow_two]
    nlinarith only [hs, norm_nonneg e, norm_nonneg α]
  obtain ⟨R, hR⟩ := ac_isometry_of_norm_eq e α he
  let z₁ := R.symm z
  let z₂ : Euc n :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i : Fin n => z₁ i.succ)
  let I := Set.Icc ((-M - β) / ‖α‖) ((M - β) / ‖α‖)
  let T := ac_coordBall z₂ r
  let p : Euc (n + 1) → ℝ × (Fin n → ℝ) :=
    fun w => (w 0, fun i : Fin n => w i.succ)
  have hp : MeasurePreserving p volume volume := ac_split_preserving n
  have hT : MeasurableSet T := ac_coordBall_measurable z₂ r
  have hI : MeasurableSet I := measurableSet_Icc
  have hcontain : R ⁻¹' A ⊆ p ⁻¹' (I ×ˢ T) := by
    intro w hw
    change R w ∈ A at hw
    have hinner : inner ℝ α (R w) = ‖α‖ * w 0 := by
      calc
        inner ℝ α (R w) = inner ℝ (R e) (R w) := by rw [hR]
        _ = inner ℝ e w := R.inner_map_map _ _
        _ = ‖α‖ * w 0 := heinner w
    have hwL := hL (R w) hw
    rw [hinner, abs_le] at hwL
    have hd : dist w z₁ < r := by
      calc
        dist w z₁ = dist (R w) (R z₁) := (R.isometry.dist_eq w z₁).symm
        _ = dist (R w) z := by rw [show R z₁ = z from R.apply_symm_apply z]
        _ < r := hsub hw
    change w 0 ∈ I ∧ (fun i : Fin n => w i.succ) ∈ T
    constructor
    · change (-M - β) / ‖α‖ ≤ w 0 ∧ w 0 ≤ (M - β) / ‖α‖
      constructor
      · apply (div_le_iff₀ ha').2
        rw [mul_comm]
        linarith [hwL.1]
      · apply (le_div_iff₀ ha').2
        rw [mul_comm]
        linarith [hwL.2]
    · have hs : dist w z₁ ^ 2 < r ^ 2 :=
        (sq_lt_sq₀ dist_nonneg hr.le).2 hd
      rw [ac_dist_sq, Fin.sum_univ_succ] at hs
      change (∑ i : Fin n, (w i.succ - z₁ i.succ) ^ 2) < r ^ 2
      exact lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hs
  have hvol : volume A ≤ volume I * volume (Metric.ball z₂ r) := by
    calc
      volume A = volume (R ⁻¹' A) :=
        (R.measurePreserving.measure_preimage hmeas.nullMeasurableSet).symm
      _ ≤ volume (p ⁻¹' (I ×ˢ T)) := measure_mono hcontain
      _ = volume (I ×ˢ T) :=
        hp.measure_preimage (hI.prod hT).nullMeasurableSet
      _ = volume I * volume T := by
        change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
          (I ×ˢ T) = _
        rw [Measure.prod_prod]
      _ = volume I * volume (Metric.ball z₂ r) := by
        rw [show volume T = volume (Metric.ball z₂ r) from ac_coordBall_volume z₂ hr]
  have hlen : (M - β) / ‖α‖ - (-M - β) / ‖α‖ = 2 * M / ‖α‖ := by ring
  have hvolI : volume I = ENNReal.ofReal (2 * M / ‖α‖) := by
    unfold I
    rw [Real.volume_Icc, hlen]
  rw [hvolI] at hvol
  have hfin : ENNReal.ofReal (2 * M / ‖α‖) * volume (Metric.ball z₂ r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt measure_ball_lt_top)
  have hreal := ENNReal.toReal_mono hfin hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ac_ball_volume z₂ hr] at hreal
  exact hreal

private lemma ac_slope {n : ℕ} {z α : Euc (n + 1)} {r β M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    {A : Set (Euc (n + 1))} (hsub : A ⊆ Metric.ball z r)
    (hmeas : MeasurableSet A)
    (hvol : (volume (Metric.ball z r)).toReal / 4 ≤ (volume A).toReal)
    (hL : ∀ w ∈ A, |inner ℝ α w + β| ≤ M) :
    ‖α‖ ≤ (cAffineAC (n + 2) / r) * M := by
  by_cases ha : α = 0
  · rw [ha, norm_zero]
    exact mul_nonneg (div_pos (cAffineAC_pos _) hr).le hM
  have ha' : 0 < ‖α‖ := norm_pos_iff.mpr ha
  have h := hvol.trans (ac_slab_volume hr hM ha hsub hmeas hL)
  rw [ac_ball_volume z hr, pow_succ] at h
  have hcomp := (div_le_iff₀ (show (0 : ℝ) < 4 by norm_num)).mp h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha'] at hcomp
  change ‖α‖ ≤ (8 * unitBallVol n / unitBallVol (n + 1) / r) * M
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, div_mul_eq_mul_div,
    le_div_iff₀ (unitBallVol_pos (n + 1))]
  apply le_of_mul_le_mul_left _ (pow_pos hr n)
  calc
    _ = (r ^ n * r * unitBallVol (n + 1)) * ‖α‖ := by ring
    _ ≤ 2 * M * (r ^ n * unitBallVol n) * 4 := hcomp
    _ = _ := by ring

/-- **Lemma 4.2 (`lem:affine-ac`)**: Affine anti-concentration on a Euclidean ball
`W = B^{N-1}(w_*, ρ₀)` in all dimensions `N ≥ 2`. -/
theorem lemma_4_2_affine_anticoncentration {N : ℕ} (hN : 2 ≤ N)
    {wStar α : Euc (N - 1)} {ρ₀ β M₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hM₀ : 0 ≤ M₀)
    {A : Set (Euc (N - 1))}
    (hA_sub : A ⊆ Metric.ball wStar ρ₀)
    (hA_meas : MeasurableSet A)
    (hA_vol : (volume (Metric.ball wStar ρ₀)).toReal / 4 ≤ (volume A).toReal)
    (hL_bound : ∀ w ∈ A, |inner ℝ α w + β| ≤ M₀) :
    ‖α‖ ≤ (cAffineAC N / ρ₀) * M₀ ∧
    ∀ w ∈ Metric.ball wStar ρ₀, |inner ℝ α w + β| ≤ (1 + 2 * cAffineAC N) * M₀ := by
  have hslope : ‖α‖ ≤ (cAffineAC N / ρ₀) * M₀ := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 2 := ⟨N - 2, by omega⟩
    exact ac_slope hρ₀ hM₀ hA_sub hA_meas hA_vol hL_bound
  refine ⟨hslope, ?_⟩
  have hball : 0 < (volume (Metric.ball wStar ρ₀)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume wStar hρ₀))
      (ne_of_lt measure_ball_lt_top)
  have hpos : 0 < (volume A).toReal :=
    lt_of_lt_of_le (div_pos hball (by norm_num)) hA_vol
  have hne : A.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨w₀, hw₀⟩ := hne
  intro w hw
  have hdist : ‖w - w₀‖ ≤ 2 * ρ₀ := by
    rw [← dist_eq_norm, two_mul]
    calc
      dist w w₀ ≤ dist w wStar + dist wStar w₀ := dist_triangle _ _ _
      _ = dist w wStar + dist w₀ wStar := by rw [dist_comm wStar w₀]
      _ ≤ ρ₀ + ρ₀ :=
        add_le_add (Metric.mem_ball.mp hw).le (Metric.mem_ball.mp (hA_sub hw₀)).le
  calc
    |inner ℝ α w + β| =
        |(inner ℝ α w₀ + β) + inner ℝ α (w - w₀)| := by
      rw [inner_sub_right]
      congr 1
      ring
    _ ≤ |inner ℝ α w₀ + β| + |inner ℝ α (w - w₀)| := abs_add_le _ _
    _ ≤ M₀ + ‖α‖ * ‖w - w₀‖ :=
      add_le_add (hL_bound w₀ hw₀) (abs_real_inner_le_norm _ _)
    _ ≤ M₀ + ((cAffineAC N / ρ₀) * M₀) * (2 * ρ₀) :=
      add_le_add (le_refl _)
        (mul_le_mul hslope hdist (norm_nonneg _) ((norm_nonneg _).trans hslope))
    _ = M₀ + 2 * (cAffineAC N / ρ₀ * ρ₀) * M₀ := by ring
    _ = (1 + 2 * cAffineAC N) * M₀ := by
      rw [div_mul_cancel₀ _ hρ₀.ne']
      ring

end Griffith325
end
