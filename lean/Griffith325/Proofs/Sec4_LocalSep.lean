module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Kernels.Lemma42_AffineAC
public import Griffith325.Kernels.Lemma43_GoodCone
public import Griffith325.Kernels.Lemma44_Antipodal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal RealInnerProductSpace Classical Matrix Pointwise

noncomputable section

namespace Griffith325

/-!
# Section 4: Quantitative Local Separation Theorem Without Piecewise Korn (`thm:local-sep`)

The main new geometric-analytic engine of the paper, proved in all dimensions `N ≥ 2` without
assuming rectifiability of `K` and without Friedrich's 2D piecewise Korn inequality, combining:
- `lemma_4_2_affine_anticoncentration` (`Lemma 4.2`),
- `lemma_4_3_good_direction_cone` (`Lemma 4.3`),
- `lemma_4_4_antipodal_jacobian` (`Lemma 4.4`),
- `ext.mat95_besicovitch_federer` (`[Mat95 Thm 15.6, 18.1(2)]` + `[AFP00 Thm 2.91]`),
- `ext.eva10_mollify_ld` (`[Eva10 §5.3]`), and
- `ext.afp00_federer_perim` (`[AFP00 Prop 3.62]`).
-/

set_option linter.unusedVariables false in
/-- Helper: reconstruct an `ℝ^N` vector from horizontal coordinates `y ∈ ℝ^{N-1}` and height `z ∈ ℝ`. -/
def mkPairEuc {N : ℕ} (hN : 2 ≤ N) (y : Euc (N - 1)) (z : ℝ) : Euc N :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
    if h : i.val < N - 1 then y ⟨i.val, h⟩ else z

private def lsProj {N : ℕ} (hN : 2 ≤ N) (w : Euc (N - 1)) (x : Euc N) :
    Euc (N - 1) :=
  projHoriz hN x - lastCoord hN x • w

private def lsDot {N : ℕ} (hN : 2 ≤ N) (v : Euc N) (w : Euc (N - 1)) : ℝ :=
  inner ℝ (projHoriz hN v) w + lastCoord hN v

private lemma ls_fst {N : ℕ} (hN : 2 ≤ N) (y : Euc (N - 1)) (z : ℝ) :
    projHoriz hN (mkPairEuc hN y z) = y := by
  ext i
  change (if h : i.val < N - 1 then y ⟨i.val, h⟩ else z) = y i
  simp [i.isLt]

private lemma ls_snd {N : ℕ} (hN : 2 ≤ N) (y : Euc (N - 1)) (z : ℝ) :
    lastCoord hN (mkPairEuc hN y z) = z := by
  change (if h : N - 1 < N - 1 then y ⟨N - 1, h⟩ else z) = z
  simp

private lemma ls_pair_eta {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    mkPairEuc hN (projHoriz hN x) (lastCoord hN x) = x := by
  ext i
  change (if h : i.val < N - 1 then projHoriz hN x ⟨i.val, h⟩
    else lastCoord hN x) = x i
  split
  · rfl
  · have hi : (⟨N - 1, by omega⟩ : Fin N) = i := by
      apply Fin.ext
      simp only
      omega
    exact congrArg (fun j : Fin N => x j) hi

private lemma ls_norm_sq {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    ‖x‖ ^ 2 = ‖projHoriz hN x‖ ^ 2 + (lastCoord hN x) ^ 2 := by
  cases N with
  | zero => omega
  | succ n =>
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl

private lemma ls_norm_sub_sq {N : ℕ} (hN : 2 ≤ N) (x y : Euc N) :
    ‖x - y‖ ^ 2 = ‖projHoriz hN x - projHoriz hN y‖ ^ 2 +
      (lastCoord hN x - lastCoord hN y) ^ 2 := by
  exact ls_norm_sq hN (x - y)

private lemma ls_horiz_le {N : ℕ} (hN : 2 ≤ N) (x : Euc N) :
    ‖projHoriz hN x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [ls_norm_sq hN x, sq_nonneg (lastCoord hN x)]

private lemma ls_horiz_lip {N : ℕ} (hN : 2 ≤ N) :
    LipschitzWith 1 (projHoriz hN) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [ls_norm_sub_sq hN x y, sq_nonneg (lastCoord hN x - lastCoord hN y)]

private lemma ls_last_lip {N : ℕ} (hN : 2 ≤ N) :
    LipschitzWith 1 (lastCoord hN) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  linarith [ls_norm_sub_sq hN x y, sq_nonneg ‖projHoriz hN x - projHoriz hN y‖]

private lemma ls_proj_continuous {N : ℕ} (hN : 2 ≤ N) (w : Euc (N - 1)) :
    Continuous (lsProj hN w) := by
  exact (ls_horiz_lip hN).continuous.sub
    ((ls_last_lip hN).continuous.smul continuous_const)

private lemma ls_dot_sub {N : ℕ} (hN : 2 ≤ N) (u a : Euc N) (w : Euc (N - 1)) :
    lsDot hN (u - a) w = lsDot hN u w - lsDot hN a w := by
  change inner ℝ (projHoriz hN u - projHoriz hN a) w +
      (lastCoord hN u - lastCoord hN a) =
    (inner ℝ (projHoriz hN u) w + lastCoord hN u) -
      (inner ℝ (projHoriz hN a) w + lastCoord hN a)
  rw [inner_sub_left]
  ring

private lemma ls_good_cone {N : ℕ} (hN : 2 ≤ N) (a : AffineMapN N)
    {c : ℝ} (hc : 0 < c) (ha : c ≤ ‖a.eval 0‖)
    (hosc : ∀ x ∈ Metric.ball (0 : Euc N) 1, ‖a.eval x - a.eval 0‖ ≤ c / 200) :
    ∃ w₀ : Euc (N - 1), ‖w₀‖ ≤ 19 / 100 ∧
      ∀ w ∈ Metric.ball w₀ (1 / 100 : ℝ), ‖w‖ < 1 / 4 ∧
        ∀ x ∈ Metric.ball (0 : Euc N) 1,
          c / 50 ≤ |lsDot hN (a.eval x) w| ∧
          c / 50 ≤ |lsDot hN (a.eval x) (-w)| := by
  apply lemma_4_3_good_direction_cone (Metric.ball (0 : Euc N) 1) 0
    (fun x => projHoriz hN (a.eval x)) (fun x => lastCoord hN (a.eval x)) c hc
  · rw [← ls_norm_sq hN]
    exact pow_le_pow_left₀ hc.le ha 2
  · intro x hx
    rw [← ls_norm_sub_sq hN]
    exact pow_le_pow_left₀ (norm_nonneg _) (hosc x hx) 2

private lemma ls_smaller_cone {d : ℕ} {w₀ wStar : Euc d}
    (h₀ : ‖w₀‖ ≤ 19 / 100) (hw : wStar ∈ Metric.ball w₀ (1 / 400 : ℝ)) :
    ‖wStar‖ ≤ 1 / 5 ∧
      Metric.ball wStar (1 / 200 : ℝ) ⊆ Metric.ball w₀ (1 / 100 : ℝ) := by
  have hs := Metric.mem_ball.mp hw
  constructor
  · have ht := dist_triangle wStar w₀ 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  · intro w hw'
    apply Metric.mem_ball.mpr
    linarith [Metric.mem_ball.mp hw', dist_triangle w wStar w₀]

private lemma ls_open_complement {N : ℕ} {K : Set (Euc N)}
    (hK : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    {U : Set (Euc N)} (hU : IsOpen U) (hsub : U ⊆ Metric.ball (0 : Euc N) 1) :
    IsOpen (U \ K) := by
  obtain ⟨F, hF, hKF⟩ := hK.2
  have heq : U \ K = U \ F := by
    rw [hKF]
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨hx, fun hf => hn ⟨hf, hsub hx⟩⟩
    · rintro ⟨hx, hn⟩
      exact ⟨hx, fun hf => hn hf.1⟩
  rw [heq]
  exact hU.sdiff hF

private def lsTarget {N : ℕ} (hN : 2 ≤ N) (σ : ℝ) : Set (Euc N) :=
  Metric.ball (0 : Euc N) (1 - σ / 4) ∩ {x | σ / 2 < |lastCoord hN x|}

private lemma ls_mollify {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K : Set (Euc N)} {v : Euc N → Euc N} {ε σ δ : ℝ}
    (hσ : 0 < σ) (hε : ε < σ / 4) (hδ : 0 < δ)
    (hK : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hflat : ∀ x ∈ K, |lastCoord hN x| ≤ ε)
    (hv : InLD v (Metric.ball (0 : Euc N) 1 \ K)) :
    let U := Metric.ball (0 : Euc N) 1 \ K
    let T := lsTarget hN σ
    ∃ u : Euc N → Euc N, ContDiffOn ℝ ∞ u U ∧ InLD u U ∧
      IntegrableOn (fun x => frobNormSq (symGrad u U x - symGrad v U x)) U volume ∧
      IntegrableOn (fun x => ‖u x - v x‖ ^ 2) T volume ∧
      Real.sqrt (∫ x in U, frobNormSq (symGrad u U x - symGrad v U x)) +
      Real.sqrt (∫ x in T, ‖u x - v x‖ ^ 2) ≤ δ := by
  let C := Metric.closedBall (0 : Euc N) (1 - σ / 4) ∩
    {x | σ / 2 ≤ |lastCoord hN x|}
  have hc := (ls_last_lip hN).continuous.abs
  have hC : IsClosed C :=
    isClosed_closedBall.inter (isClosed_le continuous_const hc)
  have hTC : closure (lsTarget hN σ) ⊆ C := by
    apply closure_minimal _ hC
    intro x hx
    have hxz : σ / 2 < |lastCoord hN x| := hx.2
    exact ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx.1).le, le_of_lt hxz⟩
  have hsub : closure (lsTarget hN σ) ⊆ Metric.ball (0 : Euc N) 1 \ K := by
    intro x hx
    obtain ⟨hxb, hxz⟩ := hTC hx
    change σ / 2 ≤ |lastCoord hN x| at hxz
    refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
    · linarith [Metric.mem_closedBall.mp hxb]
    · intro hxK
      linarith [hflat x hxK]
  have hcomp : IsCompact (closure (lsTarget hN σ)) := by
    apply (isCompact_closedBall (0 : Euc N) (1 - σ / 4)).of_isClosed_subset
      isClosed_closure
    exact fun _ hx => (hTC hx).1
  have hT : IsOpen (lsTarget hN σ) :=
    isOpen_ball.inter (isOpen_lt continuous_const hc)
  exact ext.eva10_mollify_ld _ _ v δ
    (ls_open_complement hK isOpen_ball (Subset.rfl)) hT hsub hcomp hv hδ

private def lsFree {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (B : Set (Euc (N - 1) × Euc (N - 1))) (σ : ℝ)
    (q : Euc N) (w : Euc (N - 1)) (I : Set ℝ) : Prop :=
  ‖lsProj hN w q‖ < 1 - 2 * σ ∧
  (w, lsProj hN w q) ∉ B ∧
  ∀ t ∈ I, mkPairEuc hN (lsProj hN w q + t • w) t ∉ K

private def lsUp {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (B : Set (Euc (N - 1) × Euc (N - 1))) (σ : ℝ)
    (q : Euc N) (w : Euc (N - 1)) : Prop :=
  lsFree hN K B σ q w (Icc (lastCoord hN q) σ)

private def lsDown {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (B : Set (Euc (N - 1) × Euc (N - 1))) (σ : ℝ)
    (q : Euc N) (w : Euc (N - 1)) : Prop :=
  lsFree hN K B σ q w (Icc (-σ) (lastCoord hN q))

private def lsControl {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (B : Set (Euc (N - 1) × Euc (N - 1))) (σ M : ℝ)
    (u : Euc N → Euc N) (a : AffineMapN N) : Prop :=
  ∀ q ∈ Metric.ball (0 : Euc N) 1, |lastCoord hN q| ≤ σ / 2 →
    ∀ w : Euc (N - 1), ‖w‖ < 1 / 4 →
      (lsUp hN K B σ q w → |lsDot hN (u q - a.eval q) w| ≤ M) ∧
      (lsDown hN K B σ q w → |lsDot hN (u q) w| ≤ M)

private lemma ls_inner_mkPair {N : ℕ} (hN : 2 ≤ N) (v : Euc N) (w : Euc (N - 1)) :
    inner ℝ v (mkPairEuc hN w 1) = lsDot hN v w := by
  cases N with
  | zero => omega
  | succ n =>
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    unfold lsDot
    rw [PiLp.inner_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change inner ℝ (v i.castSucc) (if h : (i.castSucc : Fin (n + 1)).val < n then w ⟨i.val, h⟩ else 1) =
        inner ℝ (v i.castSucc) (w i)
      simp [i.isLt]
    · change inner ℝ (v (Fin.last n)) (if h : n < n then w ⟨n, h⟩ else 1) = v (Fin.last n)
      simp

private lemma ls_mkPair_add_smul {N : ℕ} (hN : 2 ≤ N) (y w : Euc (N - 1)) (t : ℝ) :
    mkPairEuc hN (y + t • w) t = mkPairEuc hN y 0 + t • mkPairEuc hN w 1 := by
  ext i
  change (if h : i.val < N - 1 then (y + t • w) ⟨i.val, h⟩ else t) =
    (if h : i.val < N - 1 then y ⟨i.val, h⟩ else 0) +
    t * (if h : i.val < N - 1 then w ⟨i.val, h⟩ else 1)
  split_ifs with h
  · rfl
  · ring

private lemma ls_mkPair_continuous {N : ℕ} (hN : 2 ≤ N) :
    Continuous (fun p : Euc (N - 1) × ℝ => mkPairEuc hN p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  by_cases hi : i.val < N - 1
  · simp only [hi, dite_true]
    exact ((EuclideanSpace.proj (⟨i.val, hi⟩ : Fin (N - 1))).continuous).comp continuous_fst
  · simp only [hi, dite_false]
    exact continuous_snd

private lemma ls_ball_finite {d : ℕ} (x : Euc d) (r : ℝ) :
    volume (Metric.ball x r) ≠ ⊤ := by
  exact ne_of_lt ((measure_mono
    (show Metric.ball x r ⊆ Metric.closedBall x r from
      fun _ h => Metric.mem_closedBall.mpr (Metric.mem_ball.mp h).le)).trans_lt
        (isCompact_closedBall x r).measure_lt_top)

private lemma ls_measurable_indicator_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} {f : α → β} (hs : IsOpen s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  refine measurable_of_isOpen fun U hU => ?_
  have heq : (s.indicator f) ⁻¹' U = (s ∩ f ⁻¹' U) ∪ (if (0 : β) ∈ U then sᶜ else ∅) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [heq]
  refine MeasurableSet.union (hf.isOpen_inter_preimage hs hU).measurableSet ?_
  split_ifs <;> simp [hs.measurableSet.compl]

private lemma ls_ofLp_preserving (d : ℕ) :
    MeasurePreserving (WithLp.ofLp : Euc d → Fin d → ℝ) volume volume :=
  PiLp.volume_preserving_ofLp (Fin d)

private lemma ls_toLp_preserving (d : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) volume volume :=
  PiLp.volume_preserving_toLp (Fin d)

private lemma ls_mkPair_measurePreserving {N : ℕ} (hN : 2 ≤ N) :
    MeasurePreserving (fun p : Euc (N - 1) × ℝ => mkPairEuc hN p.1 p.2) volume volume := by
  cases N with
  | zero => omega
  | succ n =>
    have h1 : MeasurePreserving
        (fun p : Euc n × ℝ => (p.2, WithLp.ofLp p.1)) volume volume := by
      have hswap : MeasurePreserving (Prod.swap : Euc n × ℝ → ℝ × Euc n) volume volume :=
        Measure.measurePreserving_swap
      have hprod : MeasurePreserving
          (Prod.map (id : ℝ → ℝ) (WithLp.ofLp : Euc n → Fin n → ℝ)) volume volume :=
        (MeasurePreserving.id volume).prod (ls_ofLp_preserving n)
      exact hprod.comp hswap
    have h2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
        volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
    have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → Euc (n + 1)) volume volume :=
      ls_toLp_preserving (n + 1)
    have hcomp := (h3.comp h2).comp h1
    have hfun : (fun p : Euc n × ℝ => mkPairEuc hN p.1 p.2) =
        ((WithLp.toLp 2 : (Fin (n + 1) → ℝ) → Euc (n + 1)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm) ∘
          (fun p : Euc n × ℝ => (p.2, WithLp.ofLp p.1)) := by
      funext ⟨y, z⟩
      ext i
      change (if h : i.val < n then y ⟨i.val, h⟩ else z) =
        Fin.insertNth (α := fun _ => ℝ) (Fin.last n) z (WithLp.ofLp y) i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp [j.isLt]
    exact hfun.symm ▸ hcomp

private lemma ls_mkPair_measurableEmbedding {N : ℕ} (hN : 2 ≤ N) :
    MeasurableEmbedding (fun p : Euc (N - 1) × ℝ => mkPairEuc hN p.1 p.2) := by
  let e : Euc (N - 1) × ℝ ≃ₜ Euc N :=
    { toFun := fun p => mkPairEuc hN p.1 p.2
      invFun := fun x => (projHoriz hN x, lastCoord hN x)
      left_inv := fun ⟨y, z⟩ => Prod.ext (ls_fst hN y z) (ls_snd hN y z)
      right_inv := fun x => ls_pair_eta hN x
      continuous_toFun := ls_mkPair_continuous hN
      continuous_invFun := (ls_horiz_lip hN).continuous.prodMk (ls_last_lip hN).continuous }
  exact e.measurableEmbedding

private lemma ls_shear_lintegral {N : ℕ} (hN : 2 ≤ N) (w : Euc (N - 1))
    {H : Euc N → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ y : Euc (N - 1), ∫⁻ t : ℝ, H (mkPairEuc hN (y + t • w) t)) =
      ∫⁻ x : Euc N, H x := by
  have hcomp : Measurable (fun p : Euc (N - 1) × ℝ => H (mkPairEuc hN (p.1 + p.2 • w) p.2)) :=
    hH.comp ((ls_mkPair_continuous hN).measurable.comp
      ((measurable_fst.add (measurable_snd.smul_const w)).prodMk measurable_snd))
  have h1 : (∫⁻ y : Euc (N - 1), ∫⁻ t : ℝ, H (mkPairEuc hN (y + t • w) t)) =
      ∫⁻ t : ℝ, ∫⁻ y : Euc (N - 1), H (mkPairEuc hN (y + t • w) t) := by
    rw [← lintegral_prod _ hcomp.aemeasurable, lintegral_prod_symm' _ hcomp]
  rw [h1]
  have h2 : ∀ t : ℝ, (∫⁻ y : Euc (N - 1), H (mkPairEuc hN (y + t • w) t)) =
      ∫⁻ y : Euc (N - 1), H (mkPairEuc hN y t) := fun t =>
    lintegral_add_right_eq_self (fun y => H (mkPairEuc hN y t)) (t • w)
  simp_rw [h2]
  have hcomp0 : Measurable (fun p : Euc (N - 1) × ℝ => H (mkPairEuc hN p.1 p.2)) :=
    hH.comp (ls_mkPair_continuous hN).measurable
  rw [← lintegral_prod_symm' _ hcomp0]
  exact (ls_mkPair_measurePreserving hN).lintegral_comp_emb (ls_mkPair_measurableEmbedding hN) H

private def lsClassGrad {N : ℕ} (u : Euc N → Euc N) (x : Euc N) : Mat N :=
  Matrix.of fun i j => fderiv ℝ u x (EuclideanSpace.single j 1) i

private lemma ls_fderiv_eq_matMul {N : ℕ} (L : Euc N →L[ℝ] Euc N) (ξ : Euc N) :
    L ξ = matMulEuc (Matrix.of fun i j => L (EuclideanSpace.single j 1) i) ξ := by
  have hξ : ξ = ∑ j : Fin N, ξ j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    have h1 := congrArg (fun f : Fin N → ℝ => f i)
      (map_sum (EuclideanSpace.equiv (Fin N) ℝ)
        (fun j : Fin N => ξ j • EuclideanSpace.single j (1 : ℝ)) Finset.univ)
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hξ]
  rw [map_sum]
  ext i
  simp only [map_smul]
  have h2 := congrArg (fun f : Fin N → ℝ => f i)
    (map_sum (EuclideanSpace.equiv (Fin N) ℝ)
      (fun j : Fin N => ξ j • L (EuclideanSpace.single j 1)) Finset.univ)
  change (EuclideanSpace.equiv (Fin N) ℝ (∑ j : Fin N, ξ j • L (EuclideanSpace.single j 1))) i =
    ∑ j : Fin N, L (EuclideanSpace.single j 1) i * ξ j
  rw [h2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ξ j * L (EuclideanSpace.single j 1) i = L (EuclideanSpace.single j 1) i * ξ j
  exact mul_comm _ _

private lemma ls_inner_matMul_transpose {N : ℕ} (A : Mat N) (ξ : Euc N) :
    inner ℝ (matMulEuc Aᵀ ξ) ξ = inner ℝ (matMulEuc A ξ) ξ := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  change (∑ i : Fin N, (∑ j : Fin N, A j i * ξ j) * ξ i) =
    ∑ i : Fin N, (∑ j : Fin N, A i j * ξ j) * ξ i
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma ls_inner_symPart {N : ℕ} (A : Mat N) (ξ : Euc N) :
    inner ℝ (matMulEuc (symPart A) ξ) ξ = inner ℝ (matMulEuc A ξ) ξ := by
  have hlin : matMulEuc (symPart A) ξ = (1 / 2 : ℝ) • (matMulEuc A ξ + matMulEuc Aᵀ ξ) := by
    ext i
    change ((1 / 2 : ℝ) • (A + Aᵀ)).mulVec (WithLp.ofLp ξ) i =
      (1 / 2 : ℝ) * (A.mulVec (WithLp.ofLp ξ) i + Aᵀ.mulVec (WithLp.ofLp ξ) i)
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, add_mul, mul_add, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hlin, real_inner_smul_left, inner_add_left, ls_inner_matMul_transpose]
  ring

private lemma ls_inner_rigid {N : ℕ} {a : AffineMapN N} (ha : a.IsRigid) (ξ : Euc N) :
    inner ℝ (matMulEuc a.A ξ) ξ = 0 := by
  have h1 := ls_inner_matMul_transpose a.A ξ
  rw [ha] at h1
  have hneg : matMulEuc (-a.A) ξ = -matMulEuc a.A ξ := by
    ext i
    change (-a.A).mulVec (WithLp.ofLp ξ) i = -(a.A.mulVec (WithLp.ofLp ξ) i)
    simp [Matrix.mulVec, dotProduct]
  rw [hneg, inner_neg_left] at h1
  linarith

private lemma ls_frobNormSq_nonneg {N : ℕ} (A : Mat N) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma ls_frobNormSq_add_le {N : ℕ} (A B : Mat N) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  unfold frobNormSq frobInner
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  change (A i j + B i j) * (A i j + B i j) ≤ 2 * (A i j * A i j) + 2 * (B i j * B i j)
  nlinarith [sq_nonneg (A i j - B i j)]

private lemma ls_norm_add_sq_le {N : ℕ} (x y : Euc N) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

private lemma ls_inner_matMul_le_frob {N : ℕ} (M : Mat N) (ξ : Euc N) :
    |inner ℝ (matMulEuc M ξ) ξ| ≤ frobNorm M * ‖ξ‖ ^ 2 := by
  have hsum : inner ℝ (matMulEuc M ξ) ξ =
      ∑ p : Fin N × Fin N, M p.1 p.2 * (ξ p.1 * ξ p.2) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ξ i * (∑ j : Fin N, M i j * ξ j) = ∑ j : Fin N, M i j * (ξ i * ξ j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun p => M p.1 p.2) (fun p => ξ p.1 * ξ p.2)
  have h1 : (∑ p : Fin N × Fin N, (M p.1 p.2) ^ 2) = frobNormSq M := by
    rw [Fintype.sum_prod_type]
    unfold frobNormSq frobInner
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ p : Fin N × Fin N, (ξ p.1 * ξ p.2) ^ 2) = (‖ξ‖ ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2] at hcs
  have hnn : 0 ≤ frobNorm M * ‖ξ‖ ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  apply le_of_sq_le_sq _ hnn
  unfold frobNorm
  rw [sq_abs, hsum, mul_pow, Real.sq_sqrt (ls_frobNormSq_nonneg M)]
  exact hcs

private lemma ls_integral_fderiv_single_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {g : Euc N → ℝ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) (j : Fin N) :
    (∫ x : Euc N, fderiv ℝ g x (EuclideanSpace.single j 1)) = 0 := by
  cases N with
  | zero => omega
  | succ n =>
    let p : Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.toMeasurableEquiv.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j)
    have hp : MeasurePreserving p volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).comp
        (ls_ofLp_preserving (n + 1))
    let f : Euc (n + 1) → ℝ := fun x => fderiv ℝ g x (EuclideanSpace.single j 1)
    have hf_cont : Continuous f :=
      (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hf_supp : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
      by_contra hnot
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have h0 : fderiv ℝ g x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hnot) fun y hy =>
            image_eq_zero_of_notMem_tsupport hy)).fderiv
      exact hx (by simp [f, h0])
    have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
    have hfp_int : Integrable (fun q : ℝ × (Fin n → ℝ) => f (p.symm q)) volume :=
      (hp.symm.integrable_comp_emb p.symm.measurableEmbedding).mpr hf_int
    rw [← hp.symm.integral_comp' (g := f)]
    change (∫ q : ℝ × (Fin n → ℝ), f (p.symm q) ∂(volume.prod volume)) = 0
    rw [integral_prod_symm _ hfp_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y' => ?_)
    -- Along the 1D line `t ↦ p.symm (t, y')`, apply FTC on a large interval `[-R, R]`.
    obtain ⟨R, hR⟩ := (hcs.isCompact.isBounded).subset_closedBall (0 : Euc (n + 1))
    let M : ℝ := max R 0 + 1
    have hM : 0 < M := by positivity
    let γ : ℝ → Euc (n + 1) := fun t => p.symm (t, y')
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single j (1 : ℝ) := by
      intro t
      ext i
      change Fin.insertNth (α := fun _ => ℝ) j t y' i =
        Fin.insertNth (α := fun _ => ℝ) j 0 y' i + t * (EuclideanSpace.single j (1 : ℝ) i)
      refine Fin.succAboveCases j ?_ ?_ i
      · simp
      · intro k
        simp [EuclideanSpace.single, Fin.succAbove_ne]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single j (1 : ℝ)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => γ 0 + s • EuclideanSpace.single j (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) t :=
        ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add (γ 0)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => g (γ s)) (f (γ t)) t := fun t =>
      (hg.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hout : ∀ t : ℝ, M ≤ |t| → γ t ∉ tsupport g := by
      intro t ht hmem
      have hnorm : ‖γ t‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hcoord : |t| ≤ ‖γ t‖ := by
        have hle := PiLp.norm_apply_le (γ t) j
        have heval : γ t j = t := by
          change Fin.insertNth (α := fun _ => ℝ) j t y' j = t
          simp
        rw [heval, Real.norm_eq_abs] at hle
        exact hle
      have hRM : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
      linarith
    have hf_zero_out : ∀ t : ℝ, t ∉ Ioc (-M) M → f (γ t) = 0 := by
      intro t ht
      have habs : M ≤ |t| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hnot : γ t ∉ tsupport g := hout t habs
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have h0 : fderiv ℝ g (γ t) = 0 :=
        ((hasFDerivAt_const (0 : ℝ) (γ t)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hnot) fun y hy =>
            image_eq_zero_of_notMem_tsupport hy)).fderiv
      simp [f, h0]
    have hg_M : g (γ M) = 0 :=
      image_eq_zero_of_notMem_tsupport (hout M (by rw [abs_of_pos hM]))
    have hg_negM : g (γ (-M)) = 0 :=
      image_eq_zero_of_notMem_tsupport (hout (-M) (by rw [abs_neg, abs_of_pos hM]))
    have hcont_line : Continuous (fun t => f (γ t)) := by
      have hγc : Continuous γ := by
        have hfun : γ = fun t => γ 0 + t • EuclideanSpace.single j (1 : ℝ) := funext hγ_eq
        rw [hfun]
        fun_prop
      exact hf_cont.comp hγc
    have hset : (∫ t : ℝ, f (γ t)) = ∫ t in Ioc (-M) M, f (γ t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hf_zero_out).symm
    change (∫ t : ℝ, f (γ t)) = 0
    rw [hset, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp_deriv t)
        (hcont_line.intervalIntegrable (-M) M), hg_M, hg_negM, sub_self]

private lemma ls_symGrad_eq_classGrad_ae {N : ℕ} (hN : 2 ≤ N)
    {U : Set (Euc N)} (hU : IsOpen U) {u : Euc N → Euc N}
    (hus : ContDiffOn ℝ ∞ u U) (hu : InW12Loc u U) :
    ∀ᵐ x ∂(volume.restrict U), symGrad u U x = symPart (lsClassGrad u x) := by
  have hG : HasWeakDerivOn u (weakGrad u U) U := by
    unfold weakGrad
    simp only [hu, ↓reduceDIte]
    exact (Classical.choose_spec hu).1
  have hJ_cont : ∀ i j : Fin N, ContinuousOn (fun x => lsClassGrad u x i j) U := by
    intro i j
    have hdf : ContinuousOn (fderiv ℝ u) U := by
      have h1 : ContinuousOn (fderivWithin ℝ u U) U :=
        (hus.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
      exact h1.congr fun x hx => (fderivWithin_of_isOpen hU hx).symm
    have h2 : ContinuousOn (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) U :=
      hdf.clm_apply continuousOn_const
    exact (EuclideanSpace.proj i).continuous.comp_continuousOn h2
  have hentry : ∀ i j : Fin N,
      ∀ᵐ x ∂volume, x ∈ U → weakGrad u U x i j - lsClassGrad u x i j = 0 := by
    intro i j
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => weakGrad u U x i j - lsClassGrad u x i j)
      ((hG.2.1 i j).sub ((hJ_cont i j).locallyIntegrableOn hU.measurableSet)) ?_
    intro φ hφ_cd hφ_cs hφ_sub
    let g : Euc N → ℝ := fun x => u x i * φ x
    have hg_cd : ContDiff ℝ 1 g := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ U
      · have hu_at : ContDiffAt ℝ 1 u x :=
          ((hus.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).contDiffWithinAt hx).contDiffAt
            (hU.mem_nhds hx)
        have hui_at : ContDiffAt ℝ 1 (fun y => u y i) x := by
          have h := (EuclideanSpace.proj i).contDiff.contDiffAt.comp x hu_at
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        exact hui_at.mul (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).contDiffAt
      · have hxnot : x ∉ tsupport φ := fun h => hx (hφ_sub h)
        have hev : g =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot) fun y hy => by
            simp [g, image_eq_zero_of_notMem_tsupport hy]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg_cs : HasCompactSupport g := hφ_cs.mul_left
    have hzero := ls_integral_fderiv_single_eq_zero hN hg_cd hg_cs j
    have hg_fderiv : ∀ x : Euc N, fderiv ℝ g x (EuclideanSpace.single j 1) =
        lsClassGrad u x i j * φ x + u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
      intro x
      by_cases hx : x ∈ U
      · have hu_at : DifferentiableAt ℝ u x :=
          (((hus.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).contDiffWithinAt
            hx).differentiableWithinAt (by norm_num)).differentiableAt (hU.mem_nhds hx)
        have hui_at : HasFDerivAt (fun y => u y i)
            ((EuclideanSpace.proj i).comp (fderiv ℝ u x)) x := by
          change HasFDerivAt ((EuclideanSpace.proj i) ∘ u) ((EuclideanSpace.proj i).comp (fderiv ℝ u x)) x
          exact (EuclideanSpace.proj i).hasFDerivAt.comp x hu_at.hasFDerivAt
        have hφ_at : HasFDerivAt φ (fderiv ℝ φ x) x :=
          (hφ_cd.differentiable (by simp) x).hasFDerivAt
        have hprod := hui_at.mul hφ_at
        have hgeq : g = (fun y => u y i) * φ := rfl
        rw [hgeq, hprod.fderiv]
        simp [lsClassGrad, mul_comm]; ring
      · have hxnot : x ∉ tsupport φ := fun h => hx (hφ_sub h)
        have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxnot
        have hdφ0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hopen.mem_nhds hxnot) fun y hy =>
              image_eq_zero_of_notMem_tsupport hy)).fderiv
        have hdg0 : fderiv ℝ g x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hopen.mem_nhds hxnot) fun y hy => by
              simp [g, image_eq_zero_of_notMem_tsupport hy])).fderiv
        simp [hφ0, hdφ0, hdg0]
    have hφ_zero : ∀ x ∉ U, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)
    have hdφ_zero : ∀ x ∉ U, fderiv ℝ φ x = 0 := fun x hx => by
      have hxnot : x ∉ tsupport φ := fun h => hx (hφ_sub h)
      exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot) fun y hy =>
          image_eq_zero_of_notMem_tsupport hy)).fderiv
    have h1_int : Integrable (fun x => lsClassGrad u x i j * φ x) volume := by
      have hsub : IntegrableOn (fun x => lsClassGrad u x i j * φ x) (tsupport φ) volume :=
        ((hJ_cont i j).mono hφ_sub).mul hφ_cd.continuous.continuousOn
          |>.integrableOn_compact hφ_cs
      exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp hsub
    have h2_int : Integrable (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) volume := by
      have hu_cont : ContinuousOn (fun x => u x i) (tsupport φ) :=
        (EuclideanSpace.proj i).continuous.comp_continuousOn (hus.continuousOn.mono hφ_sub)
      have hdφ_cont : ContinuousOn (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) :=
        ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).continuous_fderiv
          (by norm_num)).clm_apply continuous_const |>.continuousOn
      have hsub : IntegrableOn (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1))
          (tsupport φ) volume := (hu_cont.mul hdφ_cont).integrableOn_compact hφ_cs
      exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot
        have hd0 : fderiv ℝ φ x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun y hy =>
              image_eq_zero_of_notMem_tsupport hy)).fderiv
        exact hx (by simp [hd0])).mp hsub
    have hG_int : Integrable (fun x => φ x • weakGrad u U x i j) volume := by
      have h1 : IntegrableOn (fun x => weakGrad u U x i j) (tsupport φ) volume :=
        (hG.2.1 i j).integrableOn_compact_subset hφ_sub hφ_cs
      have h2 : IntegrableOn (fun x => φ x • weakGrad u U x i j) (tsupport φ) volume := by
        simpa only [smul_eq_mul, mul_comm] using
          h1.smul_continuousOn hφ_cd.continuous.continuousOn hφ_cs
      exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp h2
    have hJ_int : Integrable (fun x => φ x • lsClassGrad u x i j) volume := by
      simpa only [smul_eq_mul, mul_comm] using h1_int
    simp_rw [hg_fderiv] at hzero
    rw [integral_add h1_int h2_int] at hzero
    have heq_J : (∫ x, φ x • lsClassGrad u x i j) = ∫ x, lsClassGrad u x i j * φ x :=
      integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul, mul_comm])
    have heq_G : (∫ x, φ x • weakGrad u U x i j) = ∫ x in U, weakGrad u U x i j * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (fun x hx => by simp [hφ_zero x hx])]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul, mul_comm])
    have heq_u : (∫ x in U, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hdφ_zero x hx]
    have hweak := hG.2.2 φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j
    rw [heq_u] at hweak
    simp_rw [smul_sub]
    rw [integral_sub hG_int hJ_int, heq_G, heq_J]
    linarith
  have hall : ∀ᵐ x ∂volume, x ∈ U → ∀ i j : Fin N, weakGrad u U x i j = lsClassGrad u x i j := by
    have h1 := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
    filter_upwards [h1] with x hx hxU i j
    linarith [hx i j hxU]
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hall] with x hx hxU
  unfold symGrad
  congr 1
  ext i j
  exact hx hxU i j

private lemma ls_slab_mem_ball {N : ℕ} (hN : 2 ≤ N) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1 / 16)
    {y w : Euc (N - 1)} (hy : ‖y‖ < 1 - 2 * σ) (hw : ‖w‖ < 1 / 4)
    {t : ℝ} (ht : |t| ≤ σ) :
    mkPairEuc hN (y + t • w) t ∈ Metric.ball (0 : Euc N) (1 - σ / 4) := by
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm_sum : ‖y + t • w‖ < 1 - 7 / 4 * σ := by
    have h1 := norm_add_le y (t • w)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : |t| * ‖w‖ ≤ σ * (1 / 4) :=
      mul_le_mul ht hw.le (norm_nonneg w) hσ.le
    linarith
  have hsq : ‖mkPairEuc hN (y + t • w) t‖ ^ 2 < (1 - σ / 4) ^ 2 := by
    rw [ls_norm_sq hN, ls_fst, ls_snd]
    have ht2 : t ^ 2 ≤ σ ^ 2 := by
      have := sq_abs t
      nlinarith [abs_nonneg t]
    have hsum_nn : 0 ≤ ‖y + t • w‖ := norm_nonneg _
    have hsum2 : ‖y + t • w‖ ^ 2 < (1 - 7 / 4 * σ) ^ 2 := by nlinarith
    nlinarith
  nlinarith [norm_nonneg (mkPairEuc hN (y + t • w) t)]

private lemma ls_lintegral_ofReal_le_of_sq {N : ℕ} (hN : 2 ≤ N) {S : Set (Euc N)}
    (hS_sub : S ⊆ Metric.ball (0 : Euc N) 1) {g : Euc N → ℝ}
    (_hg_nn : ∀ x, 0 ≤ g x)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) S volume)
    {C δ : ℝ} (_hC : 0 ≤ C) (hδ : 0 < δ)
    (hbd : (∫ x in S, (g x) ^ 2) ≤ (C * δ) ^ 2) :
    (∫⁻ x in S, ENNReal.ofReal (g x)) ≤
      ENNReal.ofReal ((C ^ 2 / 2 + unitBallVol N / 2) * δ) := by
  have hpt : ∀ x : Euc N, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal (1 / (2 * δ)) * ENNReal.ofReal ((g x) ^ 2) + ENNReal.ofReal (δ / 2) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : 0 ≤ (g x - δ) ^ 2 := sq_nonneg _
    have h1 : 2 * δ * g x ≤ (g x) ^ 2 + δ ^ 2 := by nlinarith
    have h2 : g x ≤ ((g x) ^ 2 + δ ^ 2) / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : ((g x) ^ 2 + δ ^ 2) / (2 * δ) = 1 / (2 * δ) * (g x) ^ 2 + δ / 2 := by
      field_simp
    linarith
  have hvol : volume S ≤ ENNReal.ofReal (unitBallVol N) := by
    refine (measure_mono hS_sub).trans ?_
    have hN0 : N ≠ 0 := by omega
    unfold unitBallVol
    simp only [hN0, ↓reduceIte, ENNReal.ofReal_toReal (ls_ball_finite (0 : Euc N) 1), le_refl]
  have hsq_lint : (∫⁻ x in S, ENNReal.ofReal ((g x) ^ 2)) ≤ ENNReal.ofReal ((C * δ) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_sq (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hbd
  calc
    (∫⁻ x in S, ENNReal.ofReal (g x))
      ≤ ∫⁻ x in S, (ENNReal.ofReal (1 / (2 * δ)) * ENNReal.ofReal ((g x) ^ 2) +
          ENNReal.ofReal (δ / 2)) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / (2 * δ)) * (∫⁻ x in S, ENNReal.ofReal ((g x) ^ 2)) +
          ENNReal.ofReal (δ / 2) * volume S := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ ≤ ENNReal.ofReal (1 / (2 * δ)) * ENNReal.ofReal ((C * δ) ^ 2) +
          ENNReal.ofReal (δ / 2) * ENNReal.ofReal (unitBallVol N) :=
        add_le_add (mul_le_mul_of_nonneg_left hsq_lint bot_le)
          (mul_le_mul_of_nonneg_left hvol bot_le)
    _ = ENNReal.ofReal ((C ^ 2 / 2 + unitBallVol N / 2) * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (unitBallVol_pos N).le)]
        congr 1
        field_simp

private lemma ls_slice_estimates {N : ℕ} (hN : 2 ≤ N)
    {σ M : ℝ} (hσ : 0 < σ) (hσ' : σ < 1 / 16) (hM : 0 < M) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (K : Set (Euc N)) (v u : Euc N → Euc N) (a : AffineMapN N) (ε : ℝ),
        0 < ε → ε < σ / 4 →
        IsRelClosedIn K (Metric.ball (0 : Euc N) 1) →
        (∀ x ∈ K, |lastCoord hN x| ≤ ε) →
        InLD v (Metric.ball (0 : Euc N) 1 \ K) →
        a.IsRigid →
        IntegrableOn (fun x => ‖v x - a.eval x‖ ^ 2)
          (Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x}) volume →
        IntegrableOn (fun x => ‖v x‖ ^ 2)
          (Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)}) volume →
        Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 \ K,
          frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) x)) +
        Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x},
          ‖v x - a.eval x‖ ^ 2) +
        Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)},
          ‖v x‖ ^ 2) ≤ δ₀ →
        let U := Metric.ball (0 : Euc N) 1 \ K
        let T := lsTarget hN σ
        ContDiffOn ℝ ∞ u U → InLD u U →
        IntegrableOn (fun x => frobNormSq (symGrad u U x - symGrad v U x)) U volume →
        IntegrableOn (fun x => ‖u x - v x‖ ^ 2) T volume →
        Real.sqrt (∫ x in U, frobNormSq (symGrad u U x - symGrad v U x)) +
        Real.sqrt (∫ x in T, ‖u x - v x‖ ^ 2) ≤ δ₀ →
        ∃ B : Set (Euc (N - 1) × Euc (N - 1)), MeasurableSet B ∧
          (∀ w : Euc (N - 1), ‖w‖ < 1 / 4 →
            volume {y : Euc (N - 1) | (w, y) ∈ B} ≤ ENNReal.ofReal σ) ∧
          lsControl hN K B σ M u a := by
  let C_tot : ℝ := (2 + 8 / σ) * (2 + unitBallVol N / 2)
  have hC_pos : 0 < C_tot := by
    have hvol := unitBallVol_pos N
    unfold C_tot
    positivity
  refine ⟨σ * M / C_tot, by positivity, ?_⟩
  intro K v u a ε hε hεσ hK hflat hv hrigid hvp_int hvm_int hv_bd
    U T hus hu hdu_int huv_int hu_bd
  let δ₀ : ℝ := σ * M / C_tot
  have hδ₀ : 0 < δ₀ := by positivity
  have hU_open : IsOpen U := ls_open_complement hK isOpen_ball Subset.rfl
  have hT_open : IsOpen T := isOpen_ball.inter (isOpen_lt continuous_const (ls_last_lip hN).continuous.abs)
  let Tp : Set (Euc N) := T ∩ {x | σ / 2 < lastCoord hN x}
  let Tm : Set (Euc N) := T ∩ {x | lastCoord hN x < -(σ / 2)}
  have hTp_open : IsOpen Tp := hT_open.inter (isOpen_lt continuous_const (ls_last_lip hN).continuous)
  have hTm_open : IsOpen Tm := hT_open.inter (isOpen_lt (ls_last_lip hN).continuous continuous_const)
  have hT_sub_U : T ⊆ U := by
    intro x hx
    have hxz : σ / 2 < |lastCoord hN x| := hx.2
    refine ⟨Metric.ball_subset_ball (by linarith) hx.1, ?_⟩
    intro hxK
    linarith [hflat x hxK]
  -- Define measurable nonnegative integrands supported on `U`, `Tp`, `Tm`.
  let gE : Euc N → ℝ≥0∞ :=
    U.indicator (fun x => ENNReal.ofReal (2 * frobNorm (symPart (lsClassGrad u x))))
  let gP : Euc N → ℝ≥0∞ :=
    Tp.indicator (fun x => ENNReal.ofReal ‖u x - a.eval x‖)
  let gM : Euc N → ℝ≥0∞ :=
    Tm.indicator (fun x => ENNReal.ofReal ‖u x‖)
  have hgE_meas : Measurable gE := by
    have hdf : ContinuousOn (fderiv ℝ u) U :=
      ((hus.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderivWithin hU_open.uniqueDiffOn
        le_rfl).congr fun x hx => (fderivWithin_of_isOpen hU_open hx).symm
    have hcont : ContinuousOn (fun x => ENNReal.ofReal (2 * frobNorm (symPart (lsClassGrad u x)))) U := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ?_)
      unfold frobNormSq frobInner symPart
      have hsum : ∀ (S : Finset (Fin N)) (F : Fin N → Euc N → ℝ),
          (∀ k ∈ S, ContinuousOn (F k) U) → ContinuousOn (fun x => ∑ k ∈ S, F k x) U := by
        intro S F hF
        induction S using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          exact ((hF a (Finset.mem_insert_self _ _)).add
            (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))).congr
            fun x _ => Finset.sum_insert ha
      refine hsum Finset.univ _ fun i _ => hsum Finset.univ _ fun j _ => ?_
      have hij : ContinuousOn (fun x => lsClassGrad u x i j) U :=
        (EuclideanSpace.proj i).continuous.comp_continuousOn (hdf.clm_apply continuousOn_const)
      have hji : ContinuousOn (fun x => lsClassGrad u x j i) U :=
        (EuclideanSpace.proj j).continuous.comp_continuousOn (hdf.clm_apply continuousOn_const)
      have hsym : ContinuousOn (fun x => (1 / 2 : ℝ) * (lsClassGrad u x i j + lsClassGrad u x j i)) U :=
        continuousOn_const.mul (hij.add hji)
      exact hsym.mul hsym
    exact ls_measurable_indicator_of_continuousOn hU_open hcont
  have ha_cont : Continuous a.eval := by
    unfold AffineMapN.eval matMulEuc
    refine Continuous.add ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp ?_) continuous_const
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    have hproj : ∀ j : Fin N, Continuous (fun x : Euc N => a.A i j * (EuclideanSpace.equiv (Fin N) ℝ x) j) :=
      fun j => continuous_const.mul (EuclideanSpace.proj j).continuous
    fun_prop
  have hgP_meas : Measurable gP := by
    have hcont : ContinuousOn (fun x => ENNReal.ofReal ‖u x - a.eval x‖) Tp :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((hus.continuousOn.mono (inter_subset_left.trans hT_sub_U)).sub ha_cont.continuousOn).norm)
    exact ls_measurable_indicator_of_continuousOn hTp_open hcont
  have hgM_meas : Measurable gM := by
    have hcont : ContinuousOn (fun x => ENNReal.ofReal ‖u x‖) Tm :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((hus.continuousOn.mono (inter_subset_left.trans hT_sub_U)).norm)
    exact ls_measurable_indicator_of_continuousOn hTm_open hcont
  -- Define the jointly measurable 1D badness function `F(w, y)`.
  let F1 : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p =>
    ∫⁻ t in Icc (-σ) σ, gE (mkPairEuc hN (p.2 + t • p.1) t)
  let F2 : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p =>
    ∫⁻ t in Ioo (σ / 2) σ, gP (mkPairEuc hN (p.2 + t • p.1) t)
  let F3 : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p =>
    ∫⁻ t in Ioo (-σ) (-(σ / 2)), gM (mkPairEuc hN (p.2 + t • p.1) t)
  let F : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p =>
    F1 p + ENNReal.ofReal (4 / σ) * F2 p + ENNReal.ofReal (4 / σ) * F3 p
  have hmap_meas : Measurable (fun q : (Euc (N - 1) × Euc (N - 1)) × ℝ =>
      mkPairEuc hN (q.1.2 + q.2 • q.1.1) q.2) :=
    (ls_mkPair_continuous hN).measurable.comp
      (((measurable_snd.comp measurable_fst).add
        (measurable_snd.smul (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
  have hF1_meas : Measurable F1 :=
    (hgE_meas.comp hmap_meas).lintegral_prod_right'
  have hF2_meas : Measurable F2 :=
    (hgP_meas.comp hmap_meas).lintegral_prod_right'
  have hF3_meas : Measurable F3 :=
    (hgM_meas.comp hmap_meas).lintegral_prod_right'
  have hF_meas : Measurable F :=
    (hF1_meas.add (measurable_const.mul hF2_meas)).add (measurable_const.mul hF3_meas)
  let B : Set (Euc (N - 1) × Euc (N - 1)) := {p | ENNReal.ofReal M < F p}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hF_meas
  -- Extract individual L² bounds from the sum hypotheses.
  have h_ev_le : Real.sqrt (∫ x in U, frobNormSq (symGrad v U x)) ≤ δ₀ := by
    have h2 : 0 ≤ Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x},
        ‖v x - a.eval x‖ ^ 2) := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)},
        ‖v x‖ ^ 2) := Real.sqrt_nonneg _
    linarith
  have h_vp_le : Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x},
      ‖v x - a.eval x‖ ^ 2) ≤ δ₀ := by
    have h1 : 0 ≤ Real.sqrt (∫ x in U, frobNormSq (symGrad v U x)) := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)},
        ‖v x‖ ^ 2) := Real.sqrt_nonneg _
    linarith
  have h_vm_le : Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)},
      ‖v x‖ ^ 2) ≤ δ₀ := by
    have h1 : 0 ≤ Real.sqrt (∫ x in U, frobNormSq (symGrad v U x)) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x},
        ‖v x - a.eval x‖ ^ 2) := Real.sqrt_nonneg _
    linarith
  have h_du_le : Real.sqrt (∫ x in U, frobNormSq (symGrad u U x - symGrad v U x)) ≤ δ₀ := by
    have h2 : 0 ≤ Real.sqrt (∫ x in T, ‖u x - v x‖ ^ 2) := Real.sqrt_nonneg _
    linarith
  have h_uv_le : Real.sqrt (∫ x in T, ‖u x - v x‖ ^ 2) ≤ δ₀ := by
    have h1 : 0 ≤ Real.sqrt (∫ x in U, frobNormSq (symGrad u U x - symGrad v U x)) :=
      Real.sqrt_nonneg _
    linarith
  have hsq_of_sqrt : ∀ {r : ℝ}, 0 ≤ r → Real.sqrt r ≤ δ₀ → r ≤ δ₀ ^ 2 := by
    intro r hr hsr
    calc r = (Real.sqrt r) ^ 2 := (Real.sq_sqrt hr).symm
      _ ≤ δ₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsr 2
  have h_ev_sq : (∫ x in U, frobNormSq (symGrad v U x)) ≤ δ₀ ^ 2 :=
    hsq_of_sqrt (integral_nonneg fun _ => ls_frobNormSq_nonneg _) h_ev_le
  have h_du_sq : (∫ x in U, frobNormSq (symGrad u U x - symGrad v U x)) ≤ δ₀ ^ 2 :=
    hsq_of_sqrt (integral_nonneg fun _ => ls_frobNormSq_nonneg _) h_du_le
  have h_vp_sq : (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x},
      ‖v x - a.eval x‖ ^ 2) ≤ δ₀ ^ 2 :=
    hsq_of_sqrt (integral_nonneg fun _ => sq_nonneg _) h_vp_le
  have h_vm_sq : (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)},
      ‖v x‖ ^ 2) ≤ δ₀ ^ 2 :=
    hsq_of_sqrt (integral_nonneg fun _ => sq_nonneg _) h_vm_le
  have h_uv_sq : (∫ x in T, ‖u x - v x‖ ^ 2) ≤ δ₀ ^ 2 :=
    hsq_of_sqrt (integral_nonneg fun _ => sq_nonneg _) h_uv_le
  -- Bound the three ambient L¹ lintegrals via AM-GM.
  have h_eu_sq : (∫ x in U, frobNormSq (symGrad u U x)) ≤ (2 * δ₀) ^ 2 := by
    have hle : ∀ x : Euc N, frobNormSq (symGrad u U x) ≤
        2 * frobNormSq (symGrad u U x - symGrad v U x) + 2 * frobNormSq (symGrad v U x) := by
      intro x
      have h := ls_frobNormSq_add_le (symGrad u U x - symGrad v U x) (symGrad v U x)
      rwa [sub_add_cancel] at h
    have hint_rhs : IntegrableOn (fun x =>
        2 * frobNormSq (symGrad u U x - symGrad v U x) + 2 * frobNormSq (symGrad v U x)) U volume :=
      (hdu_int.const_mul 2).add (hv.2.const_mul 2)
    calc (∫ x in U, frobNormSq (symGrad u U x))
        ≤ ∫ x in U, (2 * frobNormSq (symGrad u U x - symGrad v U x) + 2 * frobNormSq (symGrad v U x)) :=
          setIntegral_mono_on hu.2 hint_rhs hU_open.measurableSet fun x _ => hle x
      _ = 2 * (∫ x in U, frobNormSq (symGrad u U x - symGrad v U x)) +
          2 * (∫ x in U, frobNormSq (symGrad v U x)) := by
          rw [integral_add (hdu_int.const_mul 2) (hv.2.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * δ₀ ^ 2 + 2 * δ₀ ^ 2 := by linarith
      _ = (2 * δ₀) ^ 2 := by ring
  have hI1 : (∫⁻ x : Euc N, gE x) ≤ ENNReal.ofReal (2 * (2 + unitBallVol N / 2) * δ₀) := by
    rw [lintegral_indicator hU_open.measurableSet]
    have hae := ls_symGrad_eq_classGrad_ae hN hU_open hus hu.1
    have hcongr : (∫⁻ x in U, ENNReal.ofReal (2 * frobNorm (symPart (lsClassGrad u x)))) =
        ENNReal.ofReal 2 * ∫⁻ x in U, ENNReal.ofReal (frobNorm (symGrad u U x)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx, ENNReal.ofReal_mul (by norm_num)]
    rw [hcongr]
    have hbd := ls_lintegral_ofReal_le_of_sq hN (S := U) sdiff_subset
      (g := fun x => frobNorm (symGrad u U x)) (fun _ => Real.sqrt_nonneg _)
      (hu.2.congr_fun (fun x _ => (Real.sq_sqrt (ls_frobNormSq_nonneg _)).symm) hU_open.measurableSet)
      (C := 2) (by norm_num) hδ₀ (by
        have heq : (∫ x in U, (frobNorm (symGrad u U x)) ^ 2) =
            ∫ x in U, frobNormSq (symGrad u U x) :=
          setIntegral_congr_fun hU_open.measurableSet fun x _ => Real.sq_sqrt (ls_frobNormSq_nonneg _)
        rw [heq]; exact h_eu_sq)
    calc ENNReal.ofReal 2 * (∫⁻ x in U, ENNReal.ofReal (frobNorm (symGrad u U x)))
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((2 ^ 2 / 2 + unitBallVol N / 2) * δ₀) :=
          mul_le_mul_of_nonneg_left hbd bot_le
      _ = ENNReal.ofReal (2 * (2 + unitBallVol N / 2) * δ₀) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hTp_sub_pos : Tp ⊆ Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x} := by
    intro x hx
    have hx2 : σ / 2 < lastCoord hN x := hx.2
    exact ⟨Metric.ball_subset_ball (by linarith : 1 - σ / 4 ≤ 1) hx.1.1,
      show 2 * ε < lastCoord hN x by linarith⟩
  have hTm_sub_neg : Tm ⊆ Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)} := by
    intro x hx
    have hx2 : lastCoord hN x < -(σ / 2) := hx.2
    exact ⟨Metric.ball_subset_ball (by linarith : 1 - σ / 4 ≤ 1) hx.1.1,
      show lastCoord hN x < -(2 * ε) by linarith⟩
  have hI2 : (∫⁻ x : Euc N, gP x) ≤ ENNReal.ofReal ((2 + unitBallVol N / 2) * δ₀) := by
    rw [lintegral_indicator hTp_open.measurableSet]
    have h1 : IntegrableOn (fun x => ‖u x - v x‖ ^ 2) Tp volume :=
      huv_int.mono_set inter_subset_left
    have h2 : IntegrableOn (fun x => ‖v x - a.eval x‖ ^ 2) Tp volume :=
      hvp_int.mono_set hTp_sub_pos
    have h12 : IntegrableOn (fun x => 2 * ‖u x - v x‖ ^ 2 + 2 * ‖v x - a.eval x‖ ^ 2) Tp volume :=
      (h1.const_mul 2).add (h2.const_mul 2)
    have h_int : IntegrableOn (fun x => ‖u x - a.eval x‖ ^ 2) Tp volume := by
      refine Integrable.mono' h12 ?_ ?_
      · exact ((((hus.continuousOn.mono (inter_subset_left.trans hT_sub_U)).sub
          ha_cont.continuousOn).norm.pow 2).aestronglyMeasurable hTp_open.measurableSet)
      · refine ae_of_all _ fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h := ls_norm_add_sq_le (u x - v x) (v x - a.eval x)
        simpa only [sub_add_sub_cancel] using h
    have h_sq : (∫ x in Tp, ‖u x - a.eval x‖ ^ 2) ≤ (2 * δ₀) ^ 2 := by
      calc (∫ x in Tp, ‖u x - a.eval x‖ ^ 2)
          ≤ ∫ x in Tp, (2 * ‖u x - v x‖ ^ 2 + 2 * ‖v x - a.eval x‖ ^ 2) :=
            setIntegral_mono_on h_int h12 hTp_open.measurableSet fun x _ => by
              have h := ls_norm_add_sq_le (u x - v x) (v x - a.eval x)
              simpa only [sub_add_sub_cancel] using h
        _ = 2 * (∫ x in Tp, ‖u x - v x‖ ^ 2) + 2 * (∫ x in Tp, ‖v x - a.eval x‖ ^ 2) := by
            rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ 2 * (∫ x in T, ‖u x - v x‖ ^ 2) +
            2 * (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x},
              ‖v x - a.eval x‖ ^ 2) := by
            have ha1 : (∫ x in Tp, ‖u x - v x‖ ^ 2) ≤ ∫ x in T, ‖u x - v x‖ ^ 2 :=
              setIntegral_mono_set huv_int (ae_of_all _ fun _ => sq_nonneg _)
                (Eventually.of_forall inter_subset_left)
            have ha2 : (∫ x in Tp, ‖v x - a.eval x‖ ^ 2) ≤
                ∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | 2 * ε < lastCoord hN x},
                  ‖v x - a.eval x‖ ^ 2 :=
              setIntegral_mono_set hvp_int (ae_of_all _ fun _ => sq_nonneg _)
                (Eventually.of_forall hTp_sub_pos)
            linarith
        _ ≤ 2 * δ₀ ^ 2 + 2 * δ₀ ^ 2 := by linarith
        _ = (2 * δ₀) ^ 2 := by ring
    have hbd := ls_lintegral_ofReal_le_of_sq hN (S := Tp) (hTp_sub_pos.trans inter_subset_left)
      (g := fun x => ‖u x - a.eval x‖) (fun _ => norm_nonneg _) h_int
      (C := 2) (by norm_num) hδ₀ h_sq
    simpa [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using hbd
  have hI3 : (∫⁻ x : Euc N, gM x) ≤ ENNReal.ofReal ((2 + unitBallVol N / 2) * δ₀) := by
    rw [lintegral_indicator hTm_open.measurableSet]
    have h1 : IntegrableOn (fun x => ‖u x - v x‖ ^ 2) Tm volume :=
      huv_int.mono_set inter_subset_left
    have h2 : IntegrableOn (fun x => ‖v x‖ ^ 2) Tm volume :=
      hvm_int.mono_set hTm_sub_neg
    have h12 : IntegrableOn (fun x => 2 * ‖u x - v x‖ ^ 2 + 2 * ‖v x‖ ^ 2) Tm volume :=
      (h1.const_mul 2).add (h2.const_mul 2)
    have h_int : IntegrableOn (fun x => ‖u x‖ ^ 2) Tm volume := by
      refine Integrable.mono' h12 ?_ ?_
      · exact (((hus.continuousOn.mono (inter_subset_left.trans hT_sub_U)).norm.pow 2).aestronglyMeasurable
          hTm_open.measurableSet)
      · refine ae_of_all _ fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h := ls_norm_add_sq_le (u x - v x) (v x)
        simpa only [sub_add_cancel] using h
    have h_sq : (∫ x in Tm, ‖u x‖ ^ 2) ≤ (2 * δ₀) ^ 2 := by
      calc (∫ x in Tm, ‖u x‖ ^ 2)
          ≤ ∫ x in Tm, (2 * ‖u x - v x‖ ^ 2 + 2 * ‖v x‖ ^ 2) :=
            setIntegral_mono_on h_int h12 hTm_open.measurableSet fun x _ => by
              have h := ls_norm_add_sq_le (u x - v x) (v x)
              simpa only [sub_add_cancel] using h
        _ = 2 * (∫ x in Tm, ‖u x - v x‖ ^ 2) + 2 * (∫ x in Tm, ‖v x‖ ^ 2) := by
            rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ 2 * (∫ x in T, ‖u x - v x‖ ^ 2) +
            2 * (∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)},
              ‖v x‖ ^ 2) := by
            have ha1 : (∫ x in Tm, ‖u x - v x‖ ^ 2) ≤ ∫ x in T, ‖u x - v x‖ ^ 2 :=
              setIntegral_mono_set huv_int (ae_of_all _ fun _ => sq_nonneg _)
                (Eventually.of_forall inter_subset_left)
            have ha2 : (∫ x in Tm, ‖v x‖ ^ 2) ≤
                ∫ x in Metric.ball (0 : Euc N) 1 ∩ {x | lastCoord hN x < -(2 * ε)},
                  ‖v x‖ ^ 2 :=
              setIntegral_mono_set hvm_int (ae_of_all _ fun _ => sq_nonneg _)
                (Eventually.of_forall hTm_sub_neg)
            linarith
        _ ≤ 2 * δ₀ ^ 2 + 2 * δ₀ ^ 2 := by linarith
        _ = (2 * δ₀) ^ 2 := by ring
    have hbd := ls_lintegral_ofReal_le_of_sq hN (S := Tm) (hTm_sub_neg.trans inter_subset_left)
      (g := fun x => ‖u x‖) (fun _ => norm_nonneg _) h_int
      (C := 2) (by norm_num) hδ₀ h_sq
    simpa [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using hbd
  refine ⟨B, hB_meas, ?_, ?_⟩
  · -- Markov bound for each direction `w`.
    intro w _hw
    have hFw_meas : Measurable (fun y => F (w, y)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hF1_int : (∫⁻ y : Euc (N - 1), F1 (w, y)) ≤ ∫⁻ x : Euc N, gE x := by
      rw [← ls_shear_lintegral hN w hgE_meas]
      exact lintegral_mono fun y => setLIntegral_le_lintegral _ _
    have hF2_int : (∫⁻ y : Euc (N - 1), F2 (w, y)) ≤ ∫⁻ x : Euc N, gP x := by
      rw [← ls_shear_lintegral hN w hgP_meas]
      exact lintegral_mono fun y => setLIntegral_le_lintegral _ _
    have hF3_int : (∫⁻ y : Euc (N - 1), F3 (w, y)) ≤ ∫⁻ x : Euc N, gM x := by
      rw [← ls_shear_lintegral hN w hgM_meas]
      exact lintegral_mono fun y => setLIntegral_le_lintegral _ _
    have hF_int : (∫⁻ y : Euc (N - 1), F (w, y)) ≤ ENNReal.ofReal (σ * M) := by
      have hsum : (∫⁻ y : Euc (N - 1), F (w, y)) =
          (∫⁻ y, F1 (w, y)) + ENNReal.ofReal (4 / σ) * (∫⁻ y, F2 (w, y)) +
          ENNReal.ofReal (4 / σ) * (∫⁻ y, F3 (w, y)) := by
        dsimp only [F]
        have hm1 : Measurable (fun y => F1 (w, y)) := hF1_meas.comp (measurable_const.prodMk measurable_id)
        have hm2 : Measurable (fun y => ENNReal.ofReal (4 / σ) * F2 (w, y)) :=
          measurable_const.mul (hF2_meas.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_add_left (f := fun y => F1 (w, y) + ENNReal.ofReal (4 / σ) * F2 (w, y))
              (hm1.add hm2),
            lintegral_add_left (f := fun y => F1 (w, y)) hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hsum]
      calc _ ≤ ENNReal.ofReal (2 * (2 + unitBallVol N / 2) * δ₀) +
               ENNReal.ofReal (4 / σ) * ENNReal.ofReal ((2 + unitBallVol N / 2) * δ₀) +
               ENNReal.ofReal (4 / σ) * ENNReal.ofReal ((2 + unitBallVol N / 2) * δ₀) := by
              gcongr
              · exact hF1_int.trans hI1
              · exact hF2_int.trans hI2
              · exact hF3_int.trans hI3
        _ = ENNReal.ofReal (σ * M) := by
              have hvolN : 0 < unitBallVol N := unitBallVol_pos N
              have hnn : 0 ≤ (2 + unitBallVol N / 2) * δ₀ := by positivity
              rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / σ),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              dsimp only [δ₀, C_tot]
              have h2vol : 2 + unitBallVol N / 2 ≠ 0 := by positivity
              have h28 : 2 + 8 / σ ≠ 0 := by positivity
              field_simp [hσ.ne', h2vol, h28]
              ring
    have hsub : {y : Euc (N - 1) | (w, y) ∈ B} ⊆ {y | ENNReal.ofReal M ≤ F (w, y)} := by
      intro y hy
      have hy' : ENNReal.ofReal M < F (w, y) := hy
      exact le_of_lt hy'
    have hmarkov := mul_meas_ge_le_lintegral (μ := volume) hFw_meas (ENNReal.ofReal M)
    have hM_ne0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
    have h1 : ENNReal.ofReal M * volume {y : Euc (N - 1) | (w, y) ∈ B} ≤
        ENNReal.ofReal M * ENNReal.ofReal σ := by
      calc ENNReal.ofReal M * volume {y : Euc (N - 1) | (w, y) ∈ B}
          ≤ ENNReal.ofReal M * volume {y | ENNReal.ofReal M ≤ F (w, y)} :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
        _ ≤ ∫⁻ y, F (w, y) := hmarkov
        _ ≤ ENNReal.ofReal (σ * M) := hF_int
        _ = ENNReal.ofReal M * ENNReal.ofReal σ := by
            rw [← ENNReal.ofReal_mul hM.le, mul_comm]
    exact (ENNReal.mul_le_mul_iff_right hM_ne0 ENNReal.ofReal_ne_top).mp h1
  · -- Pointwise 1D FTC along crack-free upward and downward oblique segments.
    intro q _hq hqz w hw
    let y := lsProj hN w q
    let zq := lastCoord hN q
    let ξ := mkPairEuc hN w 1
    let γ : ℝ → Euc N := fun t => mkPairEuc hN (y + t • w) t
    have hγ_q : γ zq = q := by
      dsimp only [γ, y, zq, lsProj]
      rw [sub_add_cancel]
      exact ls_pair_eta hN q
    have hξ_sq : ‖ξ‖ ^ 2 ≤ 2 := by
      rw [ls_norm_sq hN, ls_fst, ls_snd]
      nlinarith [norm_nonneg w]
    have hξ_norm : ‖ξ‖ ≤ 2 := by nlinarith [norm_nonneg ξ]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ξ t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => mkPairEuc hN y 0 + s • ξ) ((1 : ℝ) • ξ) t :=
        ((hasDerivAt_id t).smul_const ξ).const_add (mkPairEuc hN y 0)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ls_mkPair_add_smul hN y w s)
    have hdu_deriv : ∀ t : ℝ, γ t ∈ U →
        HasDerivAt (fun s => lsDot hN (u (γ s)) w)
          (inner ℝ (matMulEuc (symPart (lsClassGrad u (γ t))) ξ) ξ) t := by
      intro t htU
      have hu_at : HasFDerivAt u (fderiv ℝ u (γ t)) (γ t) :=
        ((((hus.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ _)).contDiffWithinAt
          htU).differentiableWithinAt (by norm_num)).differentiableAt (hU_open.mem_nhds htU)).hasFDerivAt
      have hcomp := hu_at.comp_hasDerivAt t (hγ_deriv t)
      have hinner : HasDerivAt (fun s => inner ℝ (u (γ s)) ξ)
          (inner ℝ (fderiv ℝ u (γ t) ξ) ξ) t := by
        have h := hcomp.inner ℝ (hasDerivAt_const t ξ)
        rw [inner_zero_right, zero_add] at h
        exact h
      have hder_eq : inner ℝ (fderiv ℝ u (γ t) ξ) ξ =
          inner ℝ (matMulEuc (symPart (lsClassGrad u (γ t))) ξ) ξ := by
        rw [ls_fderiv_eq_matMul, ls_inner_symPart]; rfl
      rw [hder_eq] at hinner
      exact hinner.congr_of_eventuallyEq
        (Eventually.of_forall fun s => (ls_inner_mkPair hN (u (γ s)) w).symm)
    have ha_deriv : ∀ t : ℝ, HasDerivAt (fun s => lsDot hN (a.eval (γ s)) w) 0 t := by
      intro t
      let L : Euc N →L[ℝ] Euc N := LinearMap.toContinuousLinearMap
        { toFun := fun x => matMulEuc a.A x
          map_add' := fun x₁ x₂ => by
            ext i; change a.A.mulVec (WithLp.ofLp (x₁ + x₂)) i =
              a.A.mulVec (WithLp.ofLp x₁) i + a.A.mulVec (WithLp.ofLp x₂) i
            simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            ext i; change a.A.mulVec (WithLp.ofLp (c • x)) i = c * a.A.mulVec (WithLp.ofLp x) i
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }
      have ha_at : HasFDerivAt a.eval L (γ t) :=
        L.hasFDerivAt.add_const a.b
      have hcomp := ha_at.comp_hasDerivAt t (hγ_deriv t)
      have hinner : HasDerivAt (fun s => inner ℝ (a.eval (γ s)) ξ)
          (inner ℝ (matMulEuc a.A ξ) ξ) t := by
        have h := hcomp.inner ℝ (hasDerivAt_const t ξ)
        rw [inner_zero_right, zero_add] at h
        exact h
      rw [ls_inner_rigid hrigid ξ] at hinner
      exact hinner.congr_of_eventuallyEq
        (Eventually.of_forall fun s => (ls_inner_mkPair hN (a.eval (γ s)) w).symm)
    have hdot_le : ∀ v' : Euc N, |lsDot hN v' w| ≤ 2 * ‖v'‖ := by
      intro v'
      rw [← ls_inner_mkPair hN v' w]
      calc |inner ℝ v' ξ| ≤ ‖v'‖ * ‖ξ‖ := abs_real_inner_le_norm v' ξ
        _ ≤ ‖v'‖ * 2 := mul_le_mul_of_nonneg_left hξ_norm (norm_nonneg v')
        _ = 2 * ‖v'‖ := mul_comm _ _
    have hder_bound : ∀ t : ℝ, γ t ∈ U →
        |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ t))) ξ) ξ| ≤
          2 * frobNorm (symPart (lsClassGrad u (γ t))) := by
      intro t _
      calc |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ t))) ξ) ξ|
          ≤ frobNorm (symPart (lsClassGrad u (γ t))) * ‖ξ‖ ^ 2 := ls_inner_matMul_le_frob _ _
        _ ≤ frobNorm (symPart (lsClassGrad u (γ t))) * 2 :=
            mul_le_mul_of_nonneg_left hξ_sq (Real.sqrt_nonneg _)
        _ = 2 * frobNorm (symPart (lsClassGrad u (γ t))) := mul_comm _ _
    have hder_cont_on : ∀ I : Set ℝ, (∀ t ∈ I, γ t ∈ U) →
        ContinuousOn (fun t => inner ℝ (matMulEuc (symPart (lsClassGrad u (γ t))) ξ) ξ) I := by
      intro I hIU
      have hγc : Continuous γ := by
        have hfun : γ = fun t => mkPairEuc hN y 0 + t • ξ := funext (ls_mkPair_add_smul hN y w)
        rw [hfun]; fun_prop
      have hdf : ContinuousOn (fderiv ℝ u) U :=
        ((hus.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderivWithin hU_open.uniqueDiffOn
          le_rfl).congr fun x hx => (fderivWithin_of_isOpen hU_open hx).symm
      have h1 : ContinuousOn (fun t => inner ℝ (fderiv ℝ u (γ t) ξ) ξ) I :=
        ((hdf.comp hγc.continuousOn hIU).clm_apply continuousOn_const).inner continuousOn_const
      refine h1.congr fun t _ => ?_
      change inner ℝ (matMulEuc (symPart (lsClassGrad u (γ t))) ξ) ξ =
        inner ℝ (fderiv ℝ u (γ t) ξ) ξ
      rw [ls_fderiv_eq_matMul, ls_inner_symPart]; rfl
    constructor
    · -- Upward segment `[zq, σ]` avoids `K`.
      rintro ⟨hy_lt, hnotB, havoid⟩
      have hF_le : F (w, y) ≤ ENNReal.ofReal M := not_lt.mp hnotB
      have hzq_le : zq ≤ σ / 2 := (abs_le.mp hqz).2
      have hzq_ge : -(σ / 2) ≤ zq := (abs_le.mp hqz).1
      have hsegU : ∀ t ∈ Icc zq σ, γ t ∈ U := by
        intro t ht
        have ht_abs : |t| ≤ σ := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        exact ⟨Metric.ball_subset_ball (by linarith : 1 - σ / 4 ≤ 1)
          (ls_slab_mem_ball hN hσ hσ' hy_lt hw ht_abs), havoid t ht⟩
      have hpt : ∀ t ∈ Ioo (σ / 2) σ,
          ENNReal.ofReal |lsDot hN (u q - a.eval q) w| ≤
            ENNReal.ofReal 2 * gP (γ t) + F1 (w, y) := by
        intro t ht
        have hzt : zq ≤ t := by linarith [ht.1]
        have hsub : uIcc zq t ⊆ Icc zq σ := by
          rw [uIcc_of_le hzt]; exact Icc_subset_Icc_right ht.2.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => lsDot hN (u (γ s) - a.eval (γ s)) w)
          (f' := fun s => inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ)
          (fun s hs => by
            have hd := (hdu_deriv s (hsegU s (hsub hs))).sub (ha_deriv s)
            rw [sub_zero] at hd
            exact hd.congr_of_eventuallyEq
              (Eventually.of_forall fun r => ls_dot_sub hN (u (γ r)) (a.eval (γ r)) w))
          ((hder_cont_on (Icc zq σ) hsegU).mono hsub).intervalIntegrable
        have habs_le : |lsDot hN (u q - a.eval q) w| ≤
            2 * ‖u (γ t) - a.eval (γ t)‖ +
            ∫ s in zq..t, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ| := by
          have h1 : lsDot hN (u q - a.eval q) w =
              lsDot hN (u (γ t) - a.eval (γ t)) w -
              ∫ s in zq..t, inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ := by
            rw [hftc, hγ_q]; ring
          rw [h1]
          calc |lsDot hN (u (γ t) - a.eval (γ t)) w -
                  ∫ s in zq..t, inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|
              ≤ |lsDot hN (u (γ t) - a.eval (γ t)) w| +
                |∫ s in zq..t, inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ| :=
                abs_sub _ _
            _ ≤ 2 * ‖u (γ t) - a.eval (γ t)‖ +
                ∫ s in zq..t, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ| :=
                add_le_add (hdot_le _) (intervalIntegral.abs_integral_le_integral_abs hzt)
        have hγt_Tp : γ t ∈ Tp := by
          have ht_abs : |t| ≤ σ := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
          refine ⟨⟨ls_slab_mem_ball hN hσ hσ' hy_lt hw ht_abs, ?_⟩, ?_⟩
          · change σ / 2 < |lastCoord hN (γ t)|
            rw [ls_snd, abs_of_pos (by linarith [ht.1])]; exact ht.1
          · change σ / 2 < lastCoord hN (γ t)
            rw [ls_snd]; exact ht.1
        have hint_le : ENNReal.ofReal
            (∫ s in zq..t, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|) ≤
            F1 (w, y) := by
          rw [intervalIntegral.integral_of_le hzt,
            ofReal_integral_eq_lintegral_ofReal
              (((hder_cont_on (Icc zq σ) hsegU).abs.mono
                (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (ae_of_all _ fun _ => abs_nonneg _)]
          refine (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_).trans
            (lintegral_mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc (by linarith) ht.2.le)))
          have hsU : γ s ∈ U := hsegU s ⟨hs.1.le, hs.2.trans ht.2.le⟩
          dsimp only [gE]
          rw [Set.indicator_of_mem hsU]
          exact ENNReal.ofReal_le_ofReal (hder_bound s hsU)
        calc ENNReal.ofReal |lsDot hN (u q - a.eval q) w|
            ≤ ENNReal.ofReal (2 * ‖u (γ t) - a.eval (γ t)‖ +
                ∫ s in zq..t, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|) :=
              ENNReal.ofReal_le_ofReal habs_le
          _ = ENNReal.ofReal 2 * ENNReal.ofReal ‖u (γ t) - a.eval (γ t)‖ +
              ENNReal.ofReal (∫ s in zq..t,
                |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|) := by
              rw [ENNReal.ofReal_add (by positivity)
                (intervalIntegral.integral_nonneg hzt fun _ _ => abs_nonneg _),
                ENNReal.ofReal_mul (by norm_num)]
          _ ≤ ENNReal.ofReal 2 * gP (γ t) + F1 (w, y) := by
              dsimp only [gP]
              rw [Set.indicator_of_mem hγt_Tp]
              exact add_le_add le_rfl hint_le
      -- Average over `t ∈ Ioo (σ / 2) σ` (length `σ / 2`).
      have hlen : volume (Ioo (σ / 2) σ) = ENNReal.ofReal (σ / 2) := by
        rw [Real.volume_Ioo]; congr 1; ring
      have havg : ENNReal.ofReal (σ / 2) * ENNReal.ofReal |lsDot hN (u q - a.eval q) w| ≤
          ENNReal.ofReal (σ / 2) * F (w, y) := by
        calc ENNReal.ofReal (σ / 2) * ENNReal.ofReal |lsDot hN (u q - a.eval q) w|
            = ∫⁻ _ in Ioo (σ / 2) σ, ENNReal.ofReal |lsDot hN (u q - a.eval q) w| := by
              rw [setLIntegral_const, hlen, mul_comm]
          _ ≤ ∫⁻ t in Ioo (σ / 2) σ, (ENNReal.ofReal 2 * gP (γ t) + F1 (w, y)) :=
              setLIntegral_mono' measurableSet_Ioo hpt
          _ = ENNReal.ofReal 2 * F2 (w, y) + ENNReal.ofReal (σ / 2) * F1 (w, y) := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                setLIntegral_const, hlen, mul_comm (F1 (w, y))]
          _ = ENNReal.ofReal (σ / 2) * (F1 (w, y) + ENNReal.ofReal (4 / σ) * F2 (w, y)) := by
              rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              have h4 : (σ / 2) * (4 / σ) = 2 := by field_simp; ring
              rw [h4, add_comm]
          _ ≤ ENNReal.ofReal (σ / 2) * F (w, y) := by
              refine mul_le_mul_of_nonneg_left ?_ bot_le
              exact le_add_right le_rfl
      have hσ2_ne0 : ENNReal.ofReal (σ / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h_ofReal : ENNReal.ofReal |lsDot hN (u q - a.eval q) w| ≤ ENNReal.ofReal M :=
        ((ENNReal.mul_le_mul_iff_right hσ2_ne0 ENNReal.ofReal_ne_top).mp havg).trans hF_le
      exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp h_ofReal
    · -- Downward segment `[-σ, zq]` avoids `K`.
      rintro ⟨hy_lt, hnotB, havoid⟩
      have hF_le : F (w, y) ≤ ENNReal.ofReal M := not_lt.mp hnotB
      have hzq_le : zq ≤ σ / 2 := (abs_le.mp hqz).2
      have hzq_ge : -(σ / 2) ≤ zq := (abs_le.mp hqz).1
      have hsegU : ∀ t ∈ Icc (-σ) zq, γ t ∈ U := by
        intro t ht
        have ht_abs : |t| ≤ σ := abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩
        exact ⟨Metric.ball_subset_ball (by linarith : 1 - σ / 4 ≤ 1)
          (ls_slab_mem_ball hN hσ hσ' hy_lt hw ht_abs), havoid t ht⟩
      have hpt : ∀ t ∈ Ioo (-σ) (-(σ / 2)),
          ENNReal.ofReal |lsDot hN (u q) w| ≤
            ENNReal.ofReal 2 * gM (γ t) + F1 (w, y) := by
        intro t ht
        have htz : t ≤ zq := by linarith [ht.2]
        have hsub : uIcc t zq ⊆ Icc (-σ) zq := by
          rw [uIcc_of_le htz]; exact Icc_subset_Icc_left ht.1.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => lsDot hN (u (γ s)) w)
          (f' := fun s => inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ)
          (fun s hs => hdu_deriv s (hsegU s (hsub hs)))
          ((hder_cont_on (Icc (-σ) zq) hsegU).mono hsub).intervalIntegrable
        have habs_le : |lsDot hN (u q) w| ≤
            2 * ‖u (γ t)‖ +
            ∫ s in t..zq, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ| := by
          have h1 : lsDot hN (u q) w =
              lsDot hN (u (γ t)) w +
              ∫ s in t..zq, inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ := by
            rw [hftc, hγ_q]; ring
          rw [h1]
          calc |lsDot hN (u (γ t)) w +
                  ∫ s in t..zq, inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|
              ≤ |lsDot hN (u (γ t)) w| +
                |∫ s in t..zq, inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ| :=
                abs_add_le _ _
            _ ≤ 2 * ‖u (γ t)‖ +
                ∫ s in t..zq, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ| :=
                add_le_add (hdot_le _) (intervalIntegral.abs_integral_le_integral_abs htz)
        have hγt_Tm : γ t ∈ Tm := by
          have ht_abs : |t| ≤ σ := abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩
          refine ⟨⟨ls_slab_mem_ball hN hσ hσ' hy_lt hw ht_abs, ?_⟩, ?_⟩
          · change σ / 2 < |lastCoord hN (γ t)|
            rw [ls_snd, abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
          · change lastCoord hN (γ t) < -(σ / 2)
            rw [ls_snd]; exact ht.2
        have hint_le : ENNReal.ofReal
            (∫ s in t..zq, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|) ≤
            F1 (w, y) := by
          rw [intervalIntegral.integral_of_le htz,
            ofReal_integral_eq_lintegral_ofReal
              (((hder_cont_on (Icc (-σ) zq) hsegU).abs.mono
                (Icc_subset_Icc_left ht.1.le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (ae_of_all _ fun _ => abs_nonneg _)]
          refine (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_).trans
            (lintegral_mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc ht.1.le (by linarith))))
          have hsU : γ s ∈ U := hsegU s ⟨ht.1.le.trans hs.1.le, hs.2⟩
          dsimp only [gE]
          rw [Set.indicator_of_mem hsU]
          exact ENNReal.ofReal_le_ofReal (hder_bound s hsU)
        calc ENNReal.ofReal |lsDot hN (u q) w|
            ≤ ENNReal.ofReal (2 * ‖u (γ t)‖ +
                ∫ s in t..zq, |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|) :=
              ENNReal.ofReal_le_ofReal habs_le
          _ = ENNReal.ofReal 2 * ENNReal.ofReal ‖u (γ t)‖ +
              ENNReal.ofReal (∫ s in t..zq,
                |inner ℝ (matMulEuc (symPart (lsClassGrad u (γ s))) ξ) ξ|) := by
              rw [ENNReal.ofReal_add (by positivity)
                (intervalIntegral.integral_nonneg htz fun _ _ => abs_nonneg _),
                ENNReal.ofReal_mul (by norm_num)]
          _ ≤ ENNReal.ofReal 2 * gM (γ t) + F1 (w, y) := by
              dsimp only [gM]
              rw [Set.indicator_of_mem hγt_Tm]
              exact add_le_add le_rfl hint_le
      have hlen : volume (Ioo (-σ) (-(σ / 2))) = ENNReal.ofReal (σ / 2) := by
        rw [Real.volume_Ioo]; congr 1; ring
      have havg : ENNReal.ofReal (σ / 2) * ENNReal.ofReal |lsDot hN (u q) w| ≤
          ENNReal.ofReal (σ / 2) * F (w, y) := by
        calc ENNReal.ofReal (σ / 2) * ENNReal.ofReal |lsDot hN (u q) w|
            = ∫⁻ _ in Ioo (-σ) (-(σ / 2)), ENNReal.ofReal |lsDot hN (u q) w| := by
              rw [setLIntegral_const, hlen, mul_comm]
          _ ≤ ∫⁻ t in Ioo (-σ) (-(σ / 2)), (ENNReal.ofReal 2 * gM (γ t) + F1 (w, y)) :=
              setLIntegral_mono' measurableSet_Ioo hpt
          _ = ENNReal.ofReal 2 * F3 (w, y) + ENNReal.ofReal (σ / 2) * F1 (w, y) := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                setLIntegral_const, hlen, mul_comm (F1 (w, y))]
          _ = ENNReal.ofReal (σ / 2) * (F1 (w, y) + ENNReal.ofReal (4 / σ) * F3 (w, y)) := by
              rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              have h4 : (σ / 2) * (4 / σ) = 2 := by field_simp; ring
              rw [h4, add_comm]
          _ ≤ ENNReal.ofReal (σ / 2) * F (w, y) := by
              refine mul_le_mul_of_nonneg_left ?_ bot_le
              dsimp only [F]
              exact add_le_add (le_add_right le_rfl) le_rfl
      have hσ2_ne0 : ENNReal.ofReal (σ / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h_ofReal : ENNReal.ofReal |lsDot hN (u q) w| ≤ ENNReal.ofReal M :=
        ((ENNReal.mul_le_mul_iff_right hσ2_ne0 ENNReal.ofReal_ne_top).mp havg).trans hF_le
      exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp h_ofReal

private lemma ls_dot_conflict {N : ℕ} (hN : 2 ≤ N)
    {a u : Euc N} {w : Euc (N - 1)} {c A D : ℝ}
    (ha : c ≤ |lsDot hN a w|)
    (hu : |lsDot hN u w| ≤ A)
    (hd : |lsDot hN (u - a) w| ≤ D)
    (hgap : A + D < c) : False := by
  rw [ls_dot_sub] at hd
  have hbound : |lsDot hN a w| ≤ A + D := by
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge (ha.trans hbound)) hgap

private def lsShadow {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (B : Set (Euc (N - 1) × Euc (N - 1))) (σ : ℝ)
    (w : Euc (N - 1)) : Prop :=
  ∀ y ∈ Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ),
    y ∉ lsProj hN w '' K → (w, y) ∈ B

private lemma ls_shadow {N : ℕ} (hN : 2 ≤ N)
    {K : Set (Euc N)} {B : Set (Euc (N - 1) × Euc (N - 1))}
    {σ M c : ℝ} {u : Euc N → Euc N} {a : AffineMapN N}
    {w : Euc (N - 1)} (hσ : 0 < σ) (hw : ‖w‖ < 1 / 4)
    (hc : ∀ q ∈ Metric.ball (0 : Euc N) 1, c ≤ |lsDot hN (a.eval q) w|)
    (hgap : M + M < c) (hctrl : lsControl hN K B σ M u a) :
    lsShadow hN K B σ w := by
  intro y hy hmiss
  by_contra hbad
  let q := mkPairEuc hN y 0
  have hy' : ‖y‖ < 1 - 2 * σ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hqz : lastCoord hN q = 0 := ls_snd hN y 0
  have hqp : lsProj hN w q = y := by
    simp [lsProj, q, ls_fst, ls_snd]
  have hq : q ∈ Metric.ball (0 : Euc N) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have he := ls_norm_sq hN q
    rw [hqz, show projHoriz hN q = y from ls_fst hN y 0] at he
    have hn : ‖q‖ ≤ ‖y‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      linarith
    linarith
  have hfree (I : Set ℝ) : lsFree hN K B σ q w I := by
    unfold lsFree
    rw [hqp]
    refine ⟨hy', hbad, ?_⟩
    intro t _ ht
    apply hmiss
    refine ⟨mkPairEuc hN (y + t • w) t, ht, ?_⟩
    simp [lsProj, ls_fst, ls_snd]
  have hcz : |lastCoord hN q| ≤ σ / 2 := by
    rw [hqz, abs_zero]
    positivity
  obtain ⟨hup, hdown⟩ := hctrl q hq hcz w hw
  exact ls_dot_conflict hN (hc q hq) (hdown (hfree _)) (hup (hfree _)) hgap

private lemma ls_antipodal {N : ℕ} (hN : 2 ≤ N)
    {v : Euc N} (hv : ‖v‖ = 1) {w : Euc (N - 1)} (hw : ‖w‖ < 1 / 4) :
    (1 / 2 : ℝ) * (|lsDot hN v w| + |lsDot hN v (-w)|) ≤
        1 - (1 / 2 : ℝ) * (if |lastCoord hN v| < 1 / 2 then 1 else 0) ∧
    (1 / 2 ≤ |lastCoord hN v| → 1 / 4 < |lsDot hN v w|) := by
  have hunit : ‖projHoriz hN v‖ ^ 2 + (lastCoord hN v) ^ 2 = 1 := by
    rw [← ls_norm_sq hN, hv]
    norm_num
  obtain ⟨he, hle, hlo⟩ :=
    lemma_4_4_antipodal_jacobian (projHoriz hN v) (lastCoord hN v) hunit w hw
  exact ⟨he.le.trans hle, hlo⟩

private def lsAreaData {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N)) : Prop :=
  ∃ (R U : Set (Euc N)) (ν : Euc N → Euc N),
    MeasurableSet R ∧ MeasurableSet U ∧ Disjoint R U ∧ K = R ∪ U ∧
    Measurable ν ∧ (∀ x ∈ R, ‖ν x‖ = 1) ∧
    (∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 4))),
      volume (lsProj hN w '' U) = 0) ∧
    (∀ w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4),
      (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ R | lsProj hN w x = y}) =
        ∫⁻ x in R, ENNReal.ofReal |inner ℝ (ν x) (mkPairEuc hN w 1)|
          ∂hausdorffEuc (N - 1)) ∧
    (∀ x ∈ R, ∀ w : Euc (N - 1), ‖w‖ < 1 / 4 →
      (1 / 2 : ℝ) * (|lsDot hN (ν x) w| + |lsDot hN (ν x) (-w)|) ≤
          1 - (1 / 2 : ℝ) * (if |lastCoord hN (ν x)| < 1 / 2 then 1 else 0) ∧
      (1 / 2 ≤ |lastCoord hN (ν x)| → 1 / 4 < |lsDot hN (ν x) w|))

private lemma ls_area_data_meas {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {A : Set (Euc N)}
    (hm : MeasurableSet A) (hsub : A ⊆ Metric.ball (0 : Euc N) 1)
    (hfin : hausdorffEuc (N - 1) A < ⊤) :
    lsAreaData hN A := by
  obtain ⟨R, U, ν, hR, hU, hd, he, hmν, hν, hnull, harea⟩ :=
    ext.mat95_besicovitch_federer A hm hsub hfin
  refine ⟨R, U, ν, hR, hU, hd, he, hmν, hν, hnull, harea, ?_⟩
  intro x hx w hw
  exact ls_antipodal hN (hν x hx) hw

private def lsMeeting {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (B : Set (Euc (N - 1) × Euc (N - 1))) (σ : ℝ)
    (wStar : Euc (N - 1)) : Prop :=
  let W := Metric.ball wStar (1 / 200 : ℝ)
  ∃ q ∈ Metric.ball (0 : Euc N) 1, |lastCoord hN q| ≤ σ / 2 ∧
    (∃ w ∈ W, lsUp hN K B σ q w) ∧
    (∃ w ∈ W, lsDown hN K B σ q w) ∧
    (volume W).toReal / 2 ≤
      (volume {w ∈ W | lsUp hN K B σ q w ∨ lsDown hN K B σ q w}).toReal

/-! ### Helper lemmas for `ls_geometric_selection` (Steps 2, 3, and 4) -/

private lemma ls_ofLp_lip (d : ℕ) :
    LipschitzWith 1 (WithLp.ofLp : Euc d → Fin d → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i =>
    PiLp.norm_apply_le (x - y) i

private lemma ls_toLp_lip (d : ℕ) :
    LipschitzWith ⟨Real.sqrt d, Real.sqrt_nonneg d⟩ (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ Real.sqrt d * ‖x - y‖
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    show WithLp.toLp 2 x - WithLp.toLp 2 y = WithLp.toLp 2 (x - y) from rfl,
    EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin d, ‖(x - y) i‖ ^ 2) ≤ ∑ _ : Fin d, ‖x - y‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - y) i) 2
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

private lemma ls_volume_le_hausdorff_raw (d : ℕ) (E : Set (Euc d)) :
    volume E ≤ μH[((d : ℕ) : ℝ)] E := by
  have hmp := ls_ofLp_preserving d
  have hemb : MeasurableEmbedding (WithLp.ofLp : Euc d → Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.measurableEmbedding
  have hvol : volume E = volume ((WithLp.ofLp : Euc d → Fin d → ℝ) '' E) := by
    rw [← hmp.measure_preimage_emb hemb, Set.preimage_image_eq E hemb.injective]
  have hpi : (volume : Measure (Fin d → ℝ)) = μH[((d : ℕ) : ℝ)] := by
    simpa [Fintype.card_fin] using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin d)).symm
  rw [hvol, hpi]
  have h := (ls_ofLp_lip d).hausdorffMeasure_image_le (Nat.cast_nonneg d) E
  simpa using h

private lemma ls_hausdorff_raw_le_volume (d : ℕ) (E : Set (Euc d)) :
    μH[((d : ℕ) : ℝ)] E ≤ ENNReal.ofReal ((Real.sqrt d) ^ d) * volume E := by
  have hmp := ls_ofLp_preserving d
  have hemb : MeasurableEmbedding (WithLp.ofLp : Euc d → Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.measurableEmbedding
  have hvol : volume E = volume ((WithLp.ofLp : Euc d → Fin d → ℝ) '' E) := by
    rw [← hmp.measure_preimage_emb hemb, Set.preimage_image_eq E hemb.injective]
  have hpi : (volume : Measure (Fin d → ℝ)) = μH[((d : ℕ) : ℝ)] := by
    simpa [Fintype.card_fin] using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin d)).symm
  have hrec : (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) '' ((WithLp.ofLp : Euc d → Fin d → ℝ) '' E) = E := by
    ext x; simp
  conv_lhs => rw [← hrec]
  have h := (ls_toLp_lip d).hausdorffMeasure_image_le (Nat.cast_nonneg d)
    ((WithLp.ofLp : Euc d → Fin d → ℝ) '' E)
  rw [hvol, hpi]
  refine h.trans_eq ?_
  congr 1
  rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  congr 1
  exact (ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg d)).symm

private lemma ls_hausdorff_le_const_volume {d : ℕ} (hd : 1 ≤ d) :
    ∃ C_hd : ℝ, 0 < C_hd ∧ ∀ E : Set (Euc d),
      hausdorffEuc d E ≤ ENNReal.ofReal C_hd * volume E := by
  have hd0 : d ≠ 0 := by omega
  let c : ℝ := (unitBallVol d / (2 : ℝ) ^ d) * (Real.sqrt d) ^ d
  have hc_pos : 0 < c := by
    have h1 := unitBallVol_pos d
    have h2 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    positivity
  refine ⟨c, hc_pos, fun E => ?_⟩
  unfold hausdorffEuc
  simp only [hd0, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (unitBallVol d / (2 : ℝ) ^ d) * μH[((d : ℕ) : ℝ)] E
      ≤ ENNReal.ofReal (unitBallVol d / (2 : ℝ) ^ d) *
          (ENNReal.ofReal ((Real.sqrt d) ^ d) * volume E) :=
        mul_le_mul_of_nonneg_left (ls_hausdorff_raw_le_volume d E) bot_le
    _ = ENNReal.ofReal c * volume E := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (unitBallVol_pos d).le (by positivity))]

private lemma ls_volume_null_of_hausdorff_lt_top {N : ℕ} (hN : 2 ≤ N)
    {K : Set (Euc N)} (hfin : hausdorffEuc (N - 1) K < ⊤) :
    volume K = 0 := by
  have hd : N - 1 ≠ 0 := by omega
  have hc_pos : 0 < unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1) := by
    have := unitBallVol_pos (N - 1); positivity
  have hraw_lt : μH[((N - 1 : ℕ) : ℝ)] K < ⊤ := by
    unfold hausdorffEuc at hfin
    simp only [hd, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hfin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hfin
    exact lt_irrefl ⊤ hfin
  have hlt : ((N - 1 : ℕ) : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast (show N - 1 < N by omega)
  have hNzero : μH[((N : ℕ) : ℝ)] K = 0 := by
    rcases Measure.hausdorffMeasure_zero_or_top hlt K with h | h
    · exact h
    · exact (hraw_lt.ne h).elim
  exact le_antisymm ((ls_volume_le_hausdorff_raw N K).trans_eq hNzero) bot_le

private lemma ls_proj_lip {N : ℕ} (hN : 2 ≤ N) {w : Euc (N - 1)} (hw : ‖w‖ ≤ 1 / 4) :
    LipschitzWith 2 (lsProj hN w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : lsProj hN w x - lsProj hN w y =
      (projHoriz hN x - projHoriz hN y) - (lastCoord hN x - lastCoord hN y) • w := by
    unfold lsProj
    rw [sub_smul]
    abel
  rw [h1]
  have h2 := norm_sub_le (projHoriz hN x - projHoriz hN y) ((lastCoord hN x - lastCoord hN y) • w)
  rw [norm_smul, Real.norm_eq_abs] at h2
  have h3 : ‖projHoriz hN x - projHoriz hN y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using (ls_horiz_lip hN).dist_le_mul x y
  have h4 : |lastCoord hN x - lastCoord hN y| ≤ ‖x - y‖ := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using (ls_last_lip hN).dist_le_mul x y
  have h5 : |lastCoord hN x - lastCoord hN y| * ‖w‖ ≤ ‖x - y‖ * (1 / 4) :=
    mul_le_mul h4 hw (norm_nonneg w) (norm_nonneg (x - y))
  norm_num
  linarith [norm_nonneg (x - y)]

private lemma ls_hausdorff_proj_image {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} (hw : ‖w‖ ≤ 1 / 4) (E : Set (Euc N)) :
    hausdorffEuc (N - 1) (lsProj hN w '' E) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) * hausdorffEuc (N - 1) E := by
  have hd : N - 1 ≠ 0 := by omega
  have hd' : 0 ≤ ((N - 1 : ℕ) : ℝ) := by positivity
  have hraw : μH[((N - 1 : ℕ) : ℝ)] (lsProj hN w '' E) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] E := by
    have h := (ls_proj_lip hN hw).hausdorffMeasure_image_le hd' E
    rw [ENNReal.ofReal_pow (by norm_num)]
    simpa [ENNReal.rpow_natCast, NNReal.rpow_natCast] using h
  unfold hausdorffEuc
  simp only [hd, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal ((2 : ℝ) ^ (N - 1)))]
  exact mul_le_mul_of_nonneg_left hraw bot_le

private lemma ls_ball_volume_ennreal {d : ℕ} (hd : 1 ≤ d) (x : Euc d) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ d * unitBallVol d) := by
  have hd0 : d ≠ 0 := by omega
  have hdim : Module.finrank ℝ (Euc d) = d := by simp [Euc]
  rw [Measure.addHaar_ball_of_pos volume x hr, hdim]
  unfold unitBallVol
  simp only [hd0, ↓reduceIte]
  rw [ENNReal.ofReal_mul (pow_nonneg hr.le d), ENNReal.ofReal_toReal (ls_ball_finite (0 : Euc d) 1),
    ENNReal.ofReal_pow hr.le]

private lemma ls_bernoulli (k : ℕ) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

private lemma ls_hausdorff0_eq_finset_card {N : ℕ} (F : Finset (Euc N)) :
    hausdorffEuc 0 (F : Set (Euc N)) = (F.card : ℝ≥0∞) := by
  unfold hausdorffEuc
  simp only [↓reduceIte]
  have hbi : (F : Set (Euc N)) = ⋃ x ∈ F, ({x} : Set (Euc N)) := by
    ext y; simp
  rw [hbi, measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
    (fun _ _ => measurableSet_singleton _)]
  simp [Measure.hausdorffMeasure_zero_singleton]

private lemma ls_hausdorff0_ge_iff {N : ℕ} {s : Set (Euc N)} {m : ℕ} :
    (m : ℝ≥0∞) ≤ hausdorffEuc 0 s ↔
      ∃ f : Fin m → Euc N, Function.Injective f ∧ ∀ i, f i ∈ s := by
  constructor
  · intro hm
    by_cases hfin : s.Finite
    · have hcard : m ≤ hfin.toFinset.card := by
        have hset : s = (hfin.toFinset : Set (Euc N)) := hfin.coe_toFinset.symm
        have heq : hausdorffEuc 0 s = (hfin.toFinset.card : ℝ≥0∞) := by
          conv_lhs => rw [hset]
          exact ls_hausdorff0_eq_finset_card hfin.toFinset
        rw [heq] at hm
        exact_mod_cast hm
      let e := hfin.toFinset.equivFin
      refine ⟨fun i => (e.symm (Fin.castLE hcard i)).val, ?_, ?_⟩
      · intro i j hij
        have h1 : e.symm (Fin.castLE hcard i) = e.symm (Fin.castLE hcard j) := Subtype.ext hij
        have h2 := e.symm.injective h1
        exact Fin.castLE_injective hcard h2
      · intro i
        exact hfin.mem_toFinset.mp (e.symm (Fin.castLE hcard i)).prop
    · have hinf : s.Infinite := hfin
      let emb := hinf.natEmbedding
      refine ⟨fun i => (emb i.val).val, ?_, fun i => (emb i.val).prop⟩
      intro i j hij
      have h1 : emb i.val = emb j.val := Subtype.ext hij
      exact Fin.ext (emb.injective h1)
  · rintro ⟨f, hinj, hmem⟩
    let F : Finset (Euc N) := Finset.univ.image f
    have hsub : (F : Set (Euc N)) ⊆ s := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact hmem i
    have hcard : F.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    calc (m : ℝ≥0∞) = (F.card : ℝ≥0∞) := by rw [hcard]
      _ = hausdorffEuc 0 (F : Set (Euc N)) := (ls_hausdorff0_eq_finset_card F).symm
      _ ≤ hausdorffEuc 0 s := measure_mono hsub

private lemma ls_hausdorff0_nat_or_top {N : ℕ} (s : Set (Euc N)) :
    (∃ k : ℕ, hausdorffEuc 0 s = (k : ℝ≥0∞)) ∨ hausdorffEuc 0 s = ⊤ := by
  by_cases hfin : s.Finite
  · left
    have hset : s = (hfin.toFinset : Set (Euc N)) := hfin.coe_toFinset.symm
    exact ⟨hfin.toFinset.card, by conv_lhs => rw [hset]; exact ls_hausdorff0_eq_finset_card hfin.toFinset⟩
  · right
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hc.ne
    have hle : (m : ℝ≥0∞) ≤ hausdorffEuc 0 s := by
      rw [ls_hausdorff0_ge_iff]
      have hinf : s.Infinite := hfin
      let emb := hinf.natEmbedding
      refine ⟨fun i => (emb i.val).val, ?_, fun i => (emb i.val).prop⟩
      intro i j hij
      exact Fin.ext (emb.injective (Subtype.ext hij))
    exact hm.le.trans hle

private lemma ls_hausdorff0_ge_two {N : ℕ} {s : Set (Euc N)} {x₁ x₂ : Euc N}
    (h₁ : x₁ ∈ s) (h₂ : x₂ ∈ s) (hne : x₁ ≠ x₂) :
    (2 : ℝ≥0∞) ≤ hausdorffEuc 0 s := by
  have h : ((2 : ℕ) : ℝ≥0∞) ≤ hausdorffEuc 0 s := by
    rw [ls_hausdorff0_ge_iff]
    refine ⟨fun i => if i = 0 then x₁ else x₂, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · exact h₁
      · exact h₂
  simpa using h

private def lsCountK {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (p : Euc (N - 1) × Euc (N - 1)) : ℝ≥0∞ :=
  if p.1 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
    hausdorffEuc 0 {x ∈ K | lsProj hN p.1 x = p.2}
  else 0

private lemma ls_countK_nat_or_top {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N))
    (p : Euc (N - 1) × Euc (N - 1)) :
    (∃ k : ℕ, lsCountK hN K p = (k : ℝ≥0∞)) ∨ lsCountK hN K p = ⊤ := by
  unfold lsCountK
  split_ifs
  · exact ls_hausdorff0_nat_or_top _
  · exact Or.inl ⟨0, by simp⟩

private lemma ls_countK_measurable {N : ℕ} (hN : 2 ≤ N) {K : Set (Euc N)}
    (hK : IsRelClosedIn K (Metric.ball (0 : Euc N) 1)) :
    Measurable (lsCountK hN K) := by
  obtain ⟨F, hF, hKF⟩ := hK.2
  have hge_meas : ∀ m : ℕ, 1 ≤ m →
      MeasurableSet {p : Euc (N - 1) × Euc (N - 1) | (m : ℝ≥0∞) ≤ lsCountK hN K p} := by
    intro m hm
    let Kn : ℕ → Set (Euc N) := fun n => F ∩ Metric.closedBall (0 : Euc N) (1 - 1 / (n + 2 : ℝ))
    have hKn_comp : ∀ n : ℕ, IsCompact (Kn n) := fun n =>
      (isCompact_closedBall (0 : Euc N) (1 - 1 / (n + 2 : ℝ))).of_isClosed_subset
        (hF.inter isClosed_closedBall) inter_subset_right
    have hKn_sub : ∀ n : ℕ, Kn n ⊆ K := by
      intro n x hx
      rw [hKF]
      refine ⟨hx.1, Metric.mem_ball.mpr ?_⟩
      have h1 : dist x 0 ≤ 1 - 1 / (n + 2 : ℝ) := Metric.mem_closedBall.mp hx.2
      have h2 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
      linarith
    let C : ℕ → ℕ → Set (Euc (N - 1) × (Fin m → Euc N)) := fun n j =>
      {q | q.1 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 ∧
        (∀ i : Fin m, q.2 i ∈ Kn n) ∧
        (∀ i₁ i₂ : Fin m, lsProj hN q.1 (q.2 i₁) = lsProj hN q.1 (q.2 i₂)) ∧
        (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → 1 / (j + 1 : ℝ) ≤ dist (q.2 i₁) (q.2 i₂))}
    have hproj_joint : Continuous (fun q : Euc (N - 1) × Euc N => lsProj hN q.1 q.2) :=
      ((ls_horiz_lip hN).continuous.comp continuous_snd).sub
        (((ls_last_lip hN).continuous.comp continuous_snd).smul continuous_fst)
    have hC_comp : ∀ n j : ℕ, IsCompact (C n j) := by
      intro n j
      have hbox : IsCompact (Metric.closedBall (0 : Euc (N - 1)) 1 ×ˢ Set.univ.pi (fun _ : Fin m => Kn n)) :=
        (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => hKn_comp n)
      refine hbox.of_isClosed_subset ?_ (fun q hq => ⟨hq.1, fun i _ => hq.2.1 i⟩)
      have h1 : IsClosed {q : Euc (N - 1) × (Fin m → Euc N) | q.1 ∈ Metric.closedBall (0 : Euc (N - 1)) 1} :=
        isClosed_closedBall.preimage continuous_fst
      have h2 : IsClosed {q : Euc (N - 1) × (Fin m → Euc N) | ∀ i : Fin m, q.2 i ∈ Kn n} := by
        have heq : {q : Euc (N - 1) × (Fin m → Euc N) | ∀ i : Fin m, q.2 i ∈ Kn n} =
            ⋂ i : Fin m, {q | q.2 i ∈ Kn n} := by ext q; simp
        rw [heq]
        exact isClosed_iInter fun i =>
          (hKn_comp n).isClosed.preimage ((continuous_apply i).comp continuous_snd)
      have h3 : IsClosed {q : Euc (N - 1) × (Fin m → Euc N) |
          ∀ i₁ i₂ : Fin m, lsProj hN q.1 (q.2 i₁) = lsProj hN q.1 (q.2 i₂)} := by
        have heq : {q : Euc (N - 1) × (Fin m → Euc N) |
            ∀ i₁ i₂ : Fin m, lsProj hN q.1 (q.2 i₁) = lsProj hN q.1 (q.2 i₂)} =
            ⋂ i₁ : Fin m, ⋂ i₂ : Fin m, {q | lsProj hN q.1 (q.2 i₁) = lsProj hN q.1 (q.2 i₂)} := by
          ext q; simp
        rw [heq]
        refine isClosed_iInter fun i₁ => isClosed_iInter fun i₂ => isClosed_eq ?_ ?_
        · exact hproj_joint.comp (continuous_fst.prodMk ((continuous_apply i₁).comp continuous_snd))
        · exact hproj_joint.comp (continuous_fst.prodMk ((continuous_apply i₂).comp continuous_snd))
      have h4 : IsClosed {q : Euc (N - 1) × (Fin m → Euc N) |
          ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → 1 / (j + 1 : ℝ) ≤ dist (q.2 i₁) (q.2 i₂)} := by
        have heq : {q : Euc (N - 1) × (Fin m → Euc N) |
            ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → 1 / (j + 1 : ℝ) ≤ dist (q.2 i₁) (q.2 i₂)} =
            ⋂ i₁ : Fin m, ⋂ i₂ : Fin m, ⋂ (_ : i₁ ≠ i₂),
              {q | 1 / (j + 1 : ℝ) ≤ dist (q.2 i₁) (q.2 i₂)} := by
          ext q; simp
        rw [heq]
        refine isClosed_iInter fun i₁ => isClosed_iInter fun i₂ => isClosed_iInter fun _ => ?_
        exact isClosed_le continuous_const
          (((continuous_apply i₁).comp continuous_snd).dist ((continuous_apply i₂).comp continuous_snd))
      exact h1.inter (h2.inter (h3.inter h4))
    let i0 : Fin m := ⟨0, hm⟩
    let Φ : Euc (N - 1) × (Fin m → Euc N) → Euc (N - 1) × Euc (N - 1) :=
      fun q => (q.1, lsProj hN q.1 (q.2 i0))
    have hΦ_cont : Continuous Φ :=
      continuous_fst.prodMk (hproj_joint.comp (continuous_fst.prodMk ((continuous_apply i0).comp continuous_snd)))
    have heq_set : {p : Euc (N - 1) × Euc (N - 1) | (m : ℝ≥0∞) ≤ lsCountK hN K p} =
        ⋃ n : ℕ, ⋃ j : ℕ, Φ '' C n j := by
      ext ⟨w, y⟩
      simp only [Set.mem_ofPred_eq, mem_iUnion, mem_image]
      constructor
      · intro hge
        have hw : w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
          by_contra hnot
          unfold lsCountK at hge
          simp only [hnot, ↓reduceIte] at hge
          have hpos : (0 : ℝ≥0∞) < (m : ℝ≥0∞) := by exact_mod_cast hm
          exact not_lt_of_ge hge hpos
        unfold lsCountK at hge
        simp only [hw, ↓reduceIte] at hge
        obtain ⟨f, hinj, hmem⟩ := ls_hausdorff0_ge_iff.mp hge
        -- Choose `n` large enough that `f i ∈ Kn n` for all `i : Fin m`.
        have hrad : ∀ i : Fin m, ∃ ni : ℕ, dist (f i) 0 ≤ 1 - 1 / (ni + 2 : ℝ) := by
          intro i
          have hlt : dist (f i) 0 < 1 := Metric.mem_ball.mp (hK.1 (hmem i).1)
          obtain ⟨ni, hni⟩ := exists_nat_gt (1 / (1 - dist (f i) 0))
          refine ⟨ni, ?_⟩
          have hpos : 0 < 1 - dist (f i) 0 := by linarith
          have hni2 : 1 / (1 - dist (f i) 0) < (ni + 2 : ℝ) := by linarith
          have hle : 1 / (ni + 2 : ℝ) < 1 - dist (f i) 0 := by
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ hpos] at hni2
            linarith
          linarith
        choose ns hns using hrad
        let n : ℕ := Finset.univ.sup ns
        -- Choose `j` large enough that distinct `f i₁, f i₂` are separated by `1 / (j + 1)`.
        have hsep : ∀ p : Fin m × Fin m, ∃ jp : ℕ, p.1 ≠ p.2 → 1 / (jp + 1 : ℝ) ≤ dist (f p.1) (f p.2) := by
          rintro ⟨i₁, i₂⟩
          by_cases he : i₁ = i₂
          · exact ⟨0, fun hne => (hne he).elim⟩
          · have hd : 0 < dist (f i₁) (f i₂) := dist_pos.mpr fun h => he (hinj h)
            obtain ⟨jp, hjp⟩ := exists_nat_gt (1 / dist (f i₁) (f i₂))
            refine ⟨jp, fun _ => ?_⟩
            rw [div_le_iff₀ (by positivity)]
            rw [div_lt_iff₀ hd] at hjp
            linarith
        choose js hjs using hsep
        let j : ℕ := Finset.univ.sup js
        refine ⟨n, j, (w, f), ⟨hw, ?_, ?_, ?_⟩, ?_⟩
        · intro i
          have hFmem : f i ∈ F := by
            have := (hmem i).1; rw [hKF] at this; exact this.1
          have hns_le : (ns i + 2 : ℝ) ≤ (n + 2 : ℝ) := by
            have : ns i ≤ n := Finset.le_sup (Finset.mem_univ i)
            exact_mod_cast Nat.add_le_add_right this 2
          have hdiv : 1 / (n + 2 : ℝ) ≤ 1 / (ns i + 2 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) hns_le
          exact ⟨hFmem, Metric.mem_closedBall.mpr (by linarith [hns i])⟩
        · intro i₁ i₂
          rw [(hmem i₁).2, (hmem i₂).2]
        · intro i₁ i₂ hne
          have hjs_le : (js (i₁, i₂) + 1 : ℝ) ≤ (j + 1 : ℝ) := by
            have : js (i₁, i₂) ≤ j := Finset.le_sup (Finset.mem_univ (i₁, i₂))
            exact_mod_cast Nat.add_le_add_right this 1
          have hdiv : 1 / (j + 1 : ℝ) ≤ 1 / (js (i₁, i₂) + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) hjs_le
          exact hdiv.trans (hjs (i₁, i₂) hne)
        · exact Prod.ext rfl (hmem i0).2
      · rintro ⟨n, j, ⟨w', f⟩, ⟨hw', hfK, hfproj, hfsep⟩, hΦeq⟩
        have hw_eq : w' = w := congrArg Prod.fst hΦeq
        have hy_eq : lsProj hN w' (f i0) = y := congrArg Prod.snd hΦeq
        subst hw_eq
        unfold lsCountK
        simp only [hw', ↓reduceIte]
        rw [ls_hausdorff0_ge_iff]
        refine ⟨f, ?_, fun i => ⟨hKn_sub n (hfK i), (hfproj i i0).trans hy_eq⟩⟩
        intro i₁ i₂ heq
        by_contra hne
        have hpos : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
        have hdist := hfsep i₁ i₂ hne
        dsimp only at hdist
        rw [heq, dist_self] at hdist
        linarith
    rw [heq_set]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j =>
      ((hC_comp n j).image hΦ_cont).isClosed.measurableSet
  refine measurable_of_Ioi fun t => ?_
  have heq : (lsCountK hN K) ⁻¹' Ioi t =
      ⋃ (m : ℕ), ⋃ (_ : t < (m : ℝ≥0∞)), {p | (m : ℝ≥0∞) ≤ lsCountK hN K p} := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      have hnt : (∃ k : ℕ, lsCountK hN K p = (k : ℝ≥0∞)) ∨ lsCountK hN K p = ⊤ := by
        unfold lsCountK
        split_ifs
        · exact ls_hausdorff0_nat_or_top _
        · left; exact ⟨0, by simp⟩
      rcases hnt with ⟨k, hk⟩ | htop
      · exact ⟨k, hk ▸ hlt, hk ▸ le_rfl⟩
      · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp (lt_of_lt_of_eq hlt htop))
        exact ⟨m, hm, htop ▸ le_top⟩
    · rintro ⟨m, htm, hmp⟩
      exact lt_of_lt_of_le htm hmp
  rw [heq]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun htm => ?_
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at htm
  exact hge_meas m hm

private abbrev LsRat := {q : ℚ // (0 : ℚ) < q ∧ (q : ℝ) ≤ 1}

private def lsMaxFn {d : ℕ} (f : Euc d → ℝ≥0∞) (x : Euc d) : ℝ≥0∞ :=
  ⨆ q : LsRat, (∫⁻ z in Metric.ball x (q.val : ℝ), f z) / volume (Metric.ball x (q.val : ℝ))

private lemma ls_maxFn_measurable {d : ℕ} {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (lsMaxFn f) := by
  unfold lsMaxFn
  refine Measurable.iSup fun q => ?_
  have hvol_const : ∀ x : Euc d, volume (Metric.ball x (q.val : ℝ)) =
      volume (Metric.ball (0 : Euc d) (q.val : ℝ)) := fun x =>
    Measure.addHaar_ball_center volume x (q.val : ℝ)
  simp_rw [hvol_const]
  refine Measurable.div_const ?_ _
  have hind : ∀ x : Euc d,
      (∫⁻ z in Metric.ball x (q.val : ℝ), f z) =
        ∫⁻ z : Euc d, (if dist z x < (q.val : ℝ) then f z else 0) := by
    intro x
    rw [← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : dist z x < (q.val : ℝ) <;> simp [Metric.mem_ball, hz]
  simp_rw [hind]
  have hcond : MeasurableSet {u : Euc d × Euc d | dist u.2 u.1 < (q.val : ℝ)} :=
    measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const
  exact (Measurable.ite hcond (hf.comp measurable_snd) measurable_const).lintegral_prod_right'

private lemma ls_maxFn_joint_measurable {d : ℕ}
    {g : Euc d × Euc d → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : Euc d × Euc d => lsMaxFn (fun z => g (p.1, z)) p.2) := by
  unfold lsMaxFn
  refine Measurable.iSup fun q => ?_
  have hvol_const : ∀ x : Euc d, volume (Metric.ball x (q.val : ℝ)) =
      volume (Metric.ball (0 : Euc d) (q.val : ℝ)) := fun x =>
    Measure.addHaar_ball_center volume x (q.val : ℝ)
  simp_rw [hvol_const]
  refine Measurable.div_const ?_ _
  have hind : ∀ p : Euc d × Euc d,
      (∫⁻ z in Metric.ball p.2 (q.val : ℝ), g (p.1, z)) =
        ∫⁻ z : Euc d, (if dist z p.2 < (q.val : ℝ) then g (p.1, z) else 0) := by
    intro p
    rw [← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : dist z p.2 < (q.val : ℝ)
    · simp [Metric.mem_ball, hz]
    · simp [Metric.mem_ball, hz]
  simp_rw [hind]
  have hcond : MeasurableSet {u : (Euc d × Euc d) × Euc d | dist u.2 u.1.2 < (q.val : ℝ)} :=
    measurableSet_lt (continuous_snd.dist (continuous_snd.comp continuous_fst)).measurable measurable_const
  have hfun : Measurable (fun u : (Euc d × Euc d) × Euc d =>
      if dist u.2 u.1.2 < (q.val : ℝ) then g (u.1.1, u.2) else 0) :=
    Measurable.ite hcond (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  exact hfun.lintegral_prod_right'

private lemma ls_maxFn_weak_type {d : ℕ} (hd : 1 ≤ d) {f : Euc d → ℝ≥0∞}
    {lam : ℝ} (hlam : 0 < lam) :
    volume {x : Euc d | ENNReal.ofReal lam < lsMaxFn f x} ≤
      ENNReal.ofReal ((4 : ℝ) ^ d / lam) * ∫⁻ z : Euc d, f z := by
  let E : Set (Euc d) := {x : Euc d | ENNReal.ofReal lam < lsMaxFn f x}
  have hex : ∀ x : Euc d, ∃ q : LsRat,
      x ∈ E → ENNReal.ofReal lam * volume (Metric.ball x (q.val : ℝ)) <
        ∫⁻ z in Metric.ball x (q.val : ℝ), f z := by
    intro x
    by_cases hx : x ∈ E
    · have hlt : ENNReal.ofReal lam < lsMaxFn f x := hx
      rw [lsMaxFn, lt_iSup_iff] at hlt
      obtain ⟨q, hq⟩ := hlt
      have hq_pos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.prop.1
      have hvol_ne0 : volume (Metric.ball x (q.val : ℝ)) ≠ 0 :=
        (Metric.measure_ball_pos volume x hq_pos).ne'
      have hvol_top : volume (Metric.ball x (q.val : ℝ)) ≠ ⊤ := ls_ball_finite x (q.val : ℝ)
      refine ⟨q, fun _ => ?_⟩
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hvol_ne0) (Or.inl hvol_top)] at hq
    · exact ⟨⟨1, by norm_num, by norm_num⟩, fun h => (hx h).elim⟩
  choose qf hqf using hex
  let rad : Euc d → ℝ := fun x => ((qf x).val : ℝ)
  have hrad_pos : ∀ x, 0 < rad x := fun x => by dsimp only [rad]; exact_mod_cast (qf x).prop.1
  have hrad_le : ∀ x ∈ E, rad x ≤ 1 := fun x _ => (qf x).prop.2
  obtain ⟨u, huE, hudisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball E id rad 1 hrad_le 4 (by norm_num)
  have hu_count : u.Countable :=
    hudisj.countable_of_isOpen (fun _ _ => isOpen_ball) (fun x _ => ⟨x, Metric.mem_ball_self (hrad_pos x)⟩)
  have hE_sub : E ⊆ ⋃ b ∈ u, Metric.ball b (4 * rad b) := by
    intro a ha
    obtain ⟨b, hbu, hab⟩ := hcov a ha
    exact mem_biUnion hbu (hab (Metric.mem_ball_self (hrad_pos a)))
  have hscale : ∀ b : Euc d,
      volume (Metric.ball b (4 * rad b)) = ENNReal.ofReal ((4 : ℝ) ^ d) * volume (Metric.ball b (rad b)) := by
    intro b
    rw [ls_ball_volume_ennreal hd b (by linarith [hrad_pos b]),
      ls_ball_volume_ennreal hd b (hrad_pos b), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, mul_assoc]
  have : Countable u := hu_count.to_subtype
  have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hmul : ENNReal.ofReal lam * volume E ≤
      ENNReal.ofReal ((4 : ℝ) ^ d) * ∫⁻ z : Euc d, f z := by
    calc ENNReal.ofReal lam * volume E
        ≤ ENNReal.ofReal lam * volume (⋃ b ∈ u, Metric.ball b (4 * rad b)) :=
          mul_le_mul_of_nonneg_left (measure_mono hE_sub) bot_le
      _ ≤ ENNReal.ofReal lam * ∑' b : u, volume (Metric.ball b.val (4 * rad b.val)) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [biUnion_eq_iUnion]
          exact measure_iUnion_le _
      _ = ENNReal.ofReal ((4 : ℝ) ^ d) *
          ∑' b : u, (ENNReal.ofReal lam * volume (Metric.ball b.val (rad b.val))) := by
          simp_rw [hscale, ← ENNReal.tsum_mul_left]
          congr 1; ext b; ac_rfl
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) *
          ∑' b : u, ∫⁻ z in Metric.ball b.val (rad b.val), f z := by
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun b => (hqf b.val (huE b.prop)).le) bot_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ d) *
          ∫⁻ z in (⋃ b ∈ u, Metric.ball b (rad b)), f z := by
          congr 1
          have hudisj' : u.PairwiseDisjoint (fun b => Metric.ball b (rad b)) := hudisj
          rw [lintegral_biUnion hu_count (fun _ _ => isOpen_ball.measurableSet) hudisj']
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * ∫⁻ z : Euc d, f z :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
  have hgoal : ENNReal.ofReal lam * volume E ≤
      ENNReal.ofReal lam * (ENNReal.ofReal ((4 : ℝ) ^ d / lam) * ∫⁻ z : Euc d, f z) := by
    calc ENNReal.ofReal lam * volume E
        ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * ∫⁻ z : Euc d, f z := hmul
      _ = ENNReal.ofReal lam * (ENNReal.ofReal ((4 : ℝ) ^ d / lam) * ∫⁻ z : Euc d, f z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, mul_div_cancel₀ _ hlam.ne']
  exact (ENNReal.mul_le_mul_iff_right hlam_ne0 ENNReal.ofReal_ne_top).mp hgoal

private lemma ls_ball_lintegral_le_maxFn {d : ℕ} (hd : 1 ≤ d) {f : Euc d → ℝ≥0∞}
    {x : Euc d} {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    (∫⁻ z in Metric.ball x h, f z) ≤
      ENNReal.ofReal ((2 * h) ^ d * unitBallVol d) * lsMaxFn f x := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show h < 2 * h by linarith)
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (hh.trans hq_gt)
  have hq_le1 : (q : ℝ) ≤ 1 := by linarith
  let qr : LsRat := ⟨q, hq_pos, hq_le1⟩
  have hvol_le : volume (Metric.ball x (q : ℝ)) ≤
      ENNReal.ofReal ((2 * h) ^ d * unitBallVol d) := by
    rw [ls_ball_volume_ennreal hd x (hh.trans hq_gt)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hh.trans hq_gt).le hq_lt.le d) (unitBallVol_pos d).le)
  have hvol_ne0 : volume (Metric.ball x (q : ℝ)) ≠ 0 :=
    (Metric.measure_ball_pos volume x (hh.trans hq_gt)).ne'
  have hvol_top : volume (Metric.ball x (q : ℝ)) ≠ ⊤ := ls_ball_finite x (q : ℝ)
  have hdiv : (∫⁻ z in Metric.ball x (q : ℝ), f z) / volume (Metric.ball x (q : ℝ)) ≤ lsMaxFn f x :=
    le_iSup (fun r : LsRat =>
      (∫⁻ z in Metric.ball x (r.val : ℝ), f z) / volume (Metric.ball x (r.val : ℝ))) qr
  have h1 : (∫⁻ z in Metric.ball x (q : ℝ), f z) ≤
      volume (Metric.ball x (q : ℝ)) * lsMaxFn f x := by
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hvol_ne0) (Or.inl hvol_top)).mp hdiv
  calc (∫⁻ z in Metric.ball x h, f z)
      ≤ ∫⁻ z in Metric.ball x (q : ℝ), f z := lintegral_mono_set (Metric.ball_subset_ball hq_gt.le)
    _ ≤ volume (Metric.ball x (q : ℝ)) * lsMaxFn f x := h1
    _ ≤ ENNReal.ofReal ((2 * h) ^ d * unitBallVol d) * lsMaxFn f x :=
        mul_le_mul_of_nonneg_right hvol_le bot_le

private lemma ls_fiber_count_measurable_iUnion_compact {N : ℕ} (hN : 2 ≤ N)
    (w : Euc (N - 1)) (Cseq : ℕ → Set (Euc N)) (hC : ∀ n, IsCompact (Cseq n))
    (hmono : Monotone Cseq) :
    Measurable (fun y : Euc (N - 1) => hausdorffEuc 0 {x ∈ ⋃ n, Cseq n | lsProj hN w x = y}) := by
  let E : Set (Euc N) := ⋃ n, Cseq n
  have hge_meas : ∀ m : ℕ, 1 ≤ m →
      MeasurableSet {y : Euc (N - 1) | (m : ℝ≥0∞) ≤ hausdorffEuc 0 {x ∈ E | lsProj hN w x = y}} := by
    intro m hm
    let D : ℕ → ℕ → Set (Fin m → Euc N) := fun n j =>
      {f | (∀ i : Fin m, f i ∈ Cseq n) ∧
        (∀ i₁ i₂ : Fin m, lsProj hN w (f i₁) = lsProj hN w (f i₂)) ∧
        (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → 1 / (j + 1 : ℝ) ≤ dist (f i₁) (f i₂))}
    have hD_comp : ∀ n j : ℕ, IsCompact (D n j) := by
      intro n j
      refine (isCompact_univ_pi fun _ : Fin m => hC n).of_isClosed_subset ?_ (fun f hf i _ => hf.1 i)
      have h1 : IsClosed {f : Fin m → Euc N | ∀ i : Fin m, f i ∈ Cseq n} := by
        have heq : {f : Fin m → Euc N | ∀ i : Fin m, f i ∈ Cseq n} =
            ⋂ i : Fin m, {f | f i ∈ Cseq n} := by ext f; simp
        rw [heq]
        exact isClosed_iInter fun i => (hC n).isClosed.preimage (continuous_apply i)
      have h2 : IsClosed {f : Fin m → Euc N | ∀ i₁ i₂ : Fin m, lsProj hN w (f i₁) = lsProj hN w (f i₂)} := by
        have heq : {f : Fin m → Euc N | ∀ i₁ i₂ : Fin m, lsProj hN w (f i₁) = lsProj hN w (f i₂)} =
            ⋂ i₁ : Fin m, ⋂ i₂ : Fin m, {f | lsProj hN w (f i₁) = lsProj hN w (f i₂)} := by
          ext f; simp
        rw [heq]
        exact isClosed_iInter fun i₁ => isClosed_iInter fun i₂ =>
          isClosed_eq ((ls_proj_continuous hN w).comp (continuous_apply i₁))
            ((ls_proj_continuous hN w).comp (continuous_apply i₂))
      have h3 : IsClosed {f : Fin m → Euc N |
          ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → 1 / (j + 1 : ℝ) ≤ dist (f i₁) (f i₂)} := by
        have heq : {f : Fin m → Euc N |
            ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → 1 / (j + 1 : ℝ) ≤ dist (f i₁) (f i₂)} =
            ⋂ i₁ : Fin m, ⋂ i₂ : Fin m, ⋂ (_ : i₁ ≠ i₂),
              {f | 1 / (j + 1 : ℝ) ≤ dist (f i₁) (f i₂)} := by ext f; simp
        rw [heq]
        exact isClosed_iInter fun i₁ => isClosed_iInter fun i₂ => isClosed_iInter fun _ =>
          isClosed_le continuous_const ((continuous_apply i₁).dist (continuous_apply i₂))
      exact h1.inter (h2.inter h3)
    let i0 : Fin m := ⟨0, hm⟩
    let Φ : (Fin m → Euc N) → Euc (N - 1) := fun f => lsProj hN w (f i0)
    have hΦ : Continuous Φ := (ls_proj_continuous hN w).comp (continuous_apply i0)
    have heq_set : {y : Euc (N - 1) | (m : ℝ≥0∞) ≤ hausdorffEuc 0 {x ∈ E | lsProj hN w x = y}} =
        ⋃ n : ℕ, ⋃ j : ℕ, Φ '' D n j := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_iUnion, mem_image]
      constructor
      · intro hge
        obtain ⟨f, hinj, hmem⟩ := ls_hausdorff0_ge_iff.mp hge
        have hexn : ∀ i : Fin m, ∃ ni : ℕ, f i ∈ Cseq ni := fun i => mem_iUnion.mp (hmem i).1
        choose ns hns using hexn
        let n : ℕ := Finset.univ.sup ns
        have hsep : ∀ p : Fin m × Fin m, ∃ jp : ℕ, p.1 ≠ p.2 → 1 / (jp + 1 : ℝ) ≤ dist (f p.1) (f p.2) := by
          rintro ⟨i₁, i₂⟩
          by_cases he : i₁ = i₂
          · exact ⟨0, fun hne => (hne he).elim⟩
          · have hd : 0 < dist (f i₁) (f i₂) := dist_pos.mpr fun h => he (hinj h)
            obtain ⟨jp, hjp⟩ := exists_nat_gt (1 / dist (f i₁) (f i₂))
            refine ⟨jp, fun _ => ?_⟩
            rw [div_le_iff₀ (by positivity)]
            rw [div_lt_iff₀ hd] at hjp
            linarith
        choose js hjs using hsep
        let j : ℕ := Finset.univ.sup js
        refine ⟨n, j, f, ⟨fun i => hmono (Finset.le_sup (Finset.mem_univ i)) (hns i),
          fun i₁ i₂ => by rw [(hmem i₁).2, (hmem i₂).2], fun i₁ i₂ hne => ?_⟩, (hmem i0).2⟩
        have hjs_le : (js (i₁, i₂) + 1 : ℝ) ≤ (j + 1 : ℝ) := by
          have : js (i₁, i₂) ≤ j := Finset.le_sup (Finset.mem_univ (i₁, i₂))
          exact_mod_cast Nat.add_le_add_right this 1
        exact (one_div_le_one_div_of_le (by positivity) hjs_le).trans (hjs (i₁, i₂) hne)
      · rintro ⟨n, j, f, ⟨hfC, hfproj, hfsep⟩, hΦeq⟩
        rw [ls_hausdorff0_ge_iff]
        refine ⟨f, ?_, fun i => ⟨mem_iUnion.mpr ⟨n, hfC i⟩, (hfproj i i0).trans hΦeq⟩⟩
        intro i₁ i₂ heq
        by_contra hne
        have hpos : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
        have hdist := hfsep i₁ i₂ hne
        rw [heq, dist_self] at hdist
        linarith
    rw [heq_set]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j =>
      ((hD_comp n j).image hΦ).isClosed.measurableSet
  refine measurable_of_Ioi fun t => ?_
  have heq : (fun y => hausdorffEuc 0 {x ∈ E | lsProj hN w x = y}) ⁻¹' Ioi t =
      ⋃ (m : ℕ), ⋃ (_ : t < (m : ℝ≥0∞)),
        {y | (m : ℝ≥0∞) ≤ hausdorffEuc 0 {x ∈ E | lsProj hN w x = y}} := by
    ext y
    simp only [mem_preimage, mem_Ioi, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      rcases ls_hausdorff0_nat_or_top {x ∈ E | lsProj hN w x = y} with ⟨k, hk⟩ | htop
      · exact ⟨k, hk ▸ hlt, hk ▸ le_rfl⟩
      · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp (lt_of_lt_of_eq hlt htop))
        exact ⟨m, hm, htop ▸ le_top⟩
    · rintro ⟨m, htm, hmy⟩
      exact lt_of_lt_of_le htm hmy
  rw [heq]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun htm => ?_
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at htm
  exact hge_meas m hm

private lemma ls_fiber_count_aemeasurable {N : ℕ} (hN : 2 ≤ N)
    {A : Set (Euc N)} (hA : MeasurableSet A) (hA_fin : hausdorffEuc (N - 1) A < ⊤)
    {w : Euc (N - 1)} (hw : ‖w‖ ≤ 1 / 4) :
    AEMeasurable (fun y : Euc (N - 1) => hausdorffEuc 0 {x ∈ A | lsProj hN w x = y}) volume := by
  let μA : Measure (Euc N) := (hausdorffEuc (N - 1)).restrict A
  have : IsFiniteMeasure μA := ⟨by simp [μA, hA_fin]⟩
  have hex : ∀ n : ℕ, ∃ C : Set (Euc N), C ⊆ A ∧ IsCompact C ∧
      μA (A \ C) < ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have hpos : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact hA.exists_isCompact_sdiff_lt (measure_ne_top μA A) hpos
  choose Cs hCs_sub hCs_comp hCs_lt using hex
  let Cmono : ℕ → Set (Euc N) := fun n => ⋃ k ≤ n, Cs k
  have hCmono_comp : ∀ n : ℕ, IsCompact (Cmono n) := fun n =>
    (Set.finite_le_nat n).isCompact_biUnion fun k _ => hCs_comp k
  have hCmono_mono : Monotone Cmono := fun m n hmn x hx => by
    simp only [Cmono, mem_iUnion] at hx ⊢
    obtain ⟨k, hkm, hxk⟩ := hx
    exact ⟨k, hkm.trans hmn, hxk⟩
  let E : Set (Euc N) := ⋃ n, Cmono n
  have hE_sub : E ⊆ A := iUnion_subset fun n => iUnion₂_subset fun k _ => hCs_sub k
  have hZ_zero : hausdorffEuc (N - 1) (A \ E) = 0 := by
    have hμA_zero : μA (A \ E) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
      rw [zero_add]
      by_cases htop : ε = ⊤
      · subst htop; exact le_top
      · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε.toReal)
        have h1 : 1 / (n + 1 : ℝ) ≤ ε.toReal := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hε_pos] at hn
          linarith
        have hsub : A \ E ⊆ A \ Cs n := fun x hx =>
          ⟨hx.1, fun hxn => hx.2 (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨n, le_rfl, hxn⟩⟩)⟩
        calc μA (A \ E) ≤ μA (A \ Cs n) := measure_mono hsub
          _ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := (hCs_lt n).le
          _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal h1
          _ = ε := ENNReal.ofReal_toReal htop
    have hAE_meas : MeasurableSet (A \ E) :=
      hA.diff (MeasurableSet.iUnion fun n => (hCmono_comp n).isClosed.measurableSet)
    rw [Measure.restrict_apply hAE_meas, inter_eq_self_of_subset_left sdiff_subset] at hμA_zero
    exact hμA_zero
  have hproj_null : volume (lsProj hN w '' (A \ E)) = 0 := by
    have hH0 : hausdorffEuc (N - 1) (lsProj hN w '' (A \ E)) = 0 := by
      have hle := ls_hausdorff_proj_image hN hw (A \ E)
      rw [hZ_zero, mul_zero] at hle
      exact le_antisymm hle bot_le
    have hd : N - 1 ≠ 0 := by omega
    have hraw0 : (μH[((N - 1 : ℕ) : ℝ)] : Measure (Euc (N - 1))) (lsProj hN w '' (A \ E)) = 0 := by
      unfold hausdorffEuc at hH0
      simp only [hd, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hH0
      have hc : ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (div_pos (unitBallVol_pos (N - 1)) (by positivity))).ne'
      exact (mul_eq_zero.mp hH0).resolve_left hc
    exact le_antisymm ((ls_volume_le_hausdorff_raw (N - 1) _).trans_eq hraw0) bot_le
  refine ⟨fun y => hausdorffEuc 0 {x ∈ E | lsProj hN w x = y},
    ls_fiber_count_measurable_iUnion_compact hN w Cmono hCmono_comp hCmono_mono, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hproj_null] with y hy
  congr 1; ext x
  constructor
  · rintro ⟨hxA, hxp⟩
    by_cases hxE : x ∈ E
    · exact ⟨hxE, hxp⟩
    · exact (hy ⟨x, ⟨hxA, hxE⟩, hxp⟩).elim
  · rintro ⟨hxE, hxp⟩; exact ⟨hE_sub hxE, hxp⟩

private lemma ls_subset_area_lower {N : ℕ} (hN : 2 ≤ N)
    (hBF : ∀ A : Set (Euc N), MeasurableSet A → A ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) A < ⊤ → lsAreaData hN A)
    {R : Set (Euc N)} (hR : MeasurableSet R) (hR_sub : R ⊆ Metric.ball (0 : Euc N) 1)
    (hR_fin : hausdorffEuc (N - 1) R < ⊤)
    {ν : Euc N → Euc N} (hν_meas : Measurable ν) (hν_unit : ∀ x ∈ R, ‖ν x‖ = 1)
    (harea_R : ∀ w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4),
      (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ R | lsProj hN w x = y}) =
        ∫⁻ x in R, ENNReal.ofReal |inner ℝ (ν x) (mkPairEuc hN w 1)| ∂hausdorffEuc (N - 1))
    {C : ℝ} (_hC : 0 ≤ C)
    (hvert : (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂hausdorffEuc (N - 1)) ≤
      ENNReal.ofReal C)
    {A : Set (Euc N)} (hA : MeasurableSet A) (hAR : A ⊆ R)
    {w : Euc (N - 1)} (hw : w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4)) :
    hausdorffEuc (N - 1) A ≤
      ENNReal.ofReal (4 / 3) * (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ A | lsProj hN w x = y}) +
      ENNReal.ofReal (4 / 3 * C) := by
  let μ : Measure (Euc N) := hausdorffEuc (N - 1)
  let R' : Set (Euc N) := R \ A
  have hR' : MeasurableSet R' := hR.diff hA
  have hA_fin : μ A < ⊤ := (measure_mono hAR).trans_lt hR_fin
  have hR'_fin : μ R' < ⊤ := (measure_mono sdiff_subset).trans_lt hR_fin
  obtain ⟨Ar, Au, νA, hAr, hAu, hdA, heA, hmνA, hνA, hnullA, hareaA, _⟩ :=
    hBF A hA (hAR.trans hR_sub) hA_fin
  obtain ⟨R'r, R'u, νR', hR'r, hR'u, hdR', heR', hmνR', hνR', hnullR', hareaR', _⟩ :=
    hBF R' hR' (sdiff_subset.trans hR_sub) hR'_fin
  have hAr_sub : Ar ⊆ A := by rw [heA]; exact subset_union_left
  have hR'r_sub : R'r ⊆ R' := by rw [heR']; exact subset_union_left
  have hae_sum : ∀ᵐ w' ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 4))),
      (∫⁻ x in Ar, ENNReal.ofReal |lsDot hN (νA x) w'| ∂μ) +
      (∫⁻ x in R'r, ENNReal.ofReal |lsDot hN (νR' x) w'| ∂μ) =
      ∫⁻ x in R, ENNReal.ofReal |lsDot hN (ν x) w'| ∂μ := by
    filter_upwards [hnullA, hnullR',
      ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : Euc (N - 1)) (1 / 4)))]
      with w' hA0 hR'0 hw'
    have hw'_le : ‖w'‖ ≤ 1 / 4 := (by simpa [Metric.mem_ball, dist_zero_right] using hw' : ‖w'‖ < 1 / 4).le
    have hsplit_R : ∀ y : Euc (N - 1),
        hausdorffEuc 0 {x ∈ R | lsProj hN w' x = y} =
          hausdorffEuc 0 {x ∈ A | lsProj hN w' x = y} +
          hausdorffEuc 0 {x ∈ R' | lsProj hN w' x = y} := by
      intro y
      have hU : {x ∈ R | lsProj hN w' x = y} =
          {x ∈ A | lsProj hN w' x = y} ∪ {x ∈ R' | lsProj hN w' x = y} := by
        ext x
        constructor
        · rintro ⟨hxR, hxp⟩
          by_cases hxA : x ∈ A
          · exact Or.inl ⟨hxA, hxp⟩
          · exact Or.inr ⟨⟨hxR, hxA⟩, hxp⟩
        · rintro (⟨hxA, hxp⟩ | ⟨hxR', hxp⟩)
          · exact ⟨hAR hxA, hxp⟩
          · exact ⟨hxR'.1, hxp⟩
      have hdisj : Disjoint {x ∈ A | lsProj hN w' x = y} {x ∈ R' | lsProj hN w' x = y} :=
        Set.disjoint_left.mpr fun x hx1 hx2 => hx2.1.2 hx1.1
      have hmeas2 : MeasurableSet {x ∈ R' | lsProj hN w' x = y} :=
        hR'.inter ((isClosed_singleton.preimage (ls_proj_continuous hN w')).measurableSet)
      rw [hU, measure_union hdisj hmeas2]
    have hA_ae : (fun y => hausdorffEuc 0 {x ∈ A | lsProj hN w' x = y}) =ᵐ[volume]
        (fun y => hausdorffEuc 0 {x ∈ Ar | lsProj hN w' x = y}) := by
      filter_upwards [compl_mem_ae_iff.mpr hA0] with y hy
      congr 1; ext x
      constructor
      · rintro ⟨hxA, hxp⟩
        rw [heA] at hxA
        rcases hxA with hxAr | hxAu
        · exact ⟨hxAr, hxp⟩
        · exact (hy ⟨x, hxAu, hxp⟩).elim
      · rintro ⟨hxAr, hxp⟩; exact ⟨hAr_sub hxAr, hxp⟩
    have hR'_ae : (fun y => hausdorffEuc 0 {x ∈ R' | lsProj hN w' x = y}) =ᵐ[volume]
        (fun y => hausdorffEuc 0 {x ∈ R'r | lsProj hN w' x = y}) := by
      filter_upwards [compl_mem_ae_iff.mpr hR'0] with y hy
      congr 1; ext x
      constructor
      · rintro ⟨hxR', hxp⟩
        rw [heR'] at hxR'
        rcases hxR' with hxR'r | hxR'u
        · exact ⟨hxR'r, hxp⟩
        · exact (hy ⟨x, hxR'u, hxp⟩).elim
      · rintro ⟨hxR'r, hxp⟩; exact ⟨hR'r_sub hxR'r, hxp⟩
    have hAr_aem : AEMeasurable (fun y => hausdorffEuc 0 {x ∈ Ar | lsProj hN w' x = y}) volume :=
      ls_fiber_count_aemeasurable hN hAr ((measure_mono hAr_sub).trans_lt hA_fin) hw'_le
    have hR'r_aem : AEMeasurable (fun y => hausdorffEuc 0 {x ∈ R'r | lsProj hN w' x = y}) volume :=
      ls_fiber_count_aemeasurable hN hR'r ((measure_mono hR'r_sub).trans_lt hR'_fin) hw'_le
    have hadd_lint : (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ R | lsProj hN w' x = y}) =
        (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ Ar | lsProj hN w' x = y}) +
        (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ R'r | lsProj hN w' x = y}) := by
      have h1 : (∫⁻ y, hausdorffEuc 0 {x ∈ R | lsProj hN w' x = y}) =
          ∫⁻ y, (hausdorffEuc 0 {x ∈ Ar | lsProj hN w' x = y} +
            hausdorffEuc 0 {x ∈ R'r | lsProj hN w' x = y}) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hA_ae, hR'_ae] with y hyA hyR'
        rw [hsplit_R y, hyA, hyR']
      rw [h1, lintegral_add_left' hAr_aem]
    simp_rw [← ls_inner_mkPair hN]
    rw [← hareaA w' hw', ← hareaR' w' hw', ← harea_R w' hw']
    exact hadd_lint.symm
  -- Let `w' → 0` to get `∫_R |ν_N| ≤ ∫_{Ar} |(νA)_N| + ∫_{R'r} |(νR')_N|`.
  have hvert_le : (∫⁻ x in R, ENNReal.ofReal |lastCoord hN (ν x)| ∂μ) ≤
      (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) +
      (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    by_cases hδ_top : δ = ⊤
    · subst hδ_top; simp
    have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
    let rR : ℝ := (μ R).toReal + 1
    have hrR : 0 < rR := by positivity
    let eps : ℝ := min (1 / 8) (δ.toReal / (4 * rR))
    have heps_pos : 0 < eps := by positivity
    have heps_le : eps ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
    have hsub_ball : Metric.ball (0 : Euc (N - 1)) eps ⊆ Metric.ball (0 : Euc (N - 1)) (1 / 4) :=
      Metric.ball_subset_ball heps_le
    have hball_pos : 0 < volume (Metric.ball (0 : Euc (N - 1)) eps) :=
      Metric.measure_ball_pos volume 0 heps_pos
    have hae_eps : ∀ᵐ w' ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) eps)),
        (∫⁻ x in Ar, ENNReal.ofReal |lsDot hN (νA x) w'| ∂μ) +
        (∫⁻ x in R'r, ENNReal.ofReal |lsDot hN (νR' x) w'| ∂μ) =
        ∫⁻ x in R, ENNReal.ofReal |lsDot hN (ν x) w'| ∂μ :=
      ae_restrict_of_ae_restrict_of_subset hsub_ball hae_sum
    have : (ae (volume.restrict (Metric.ball (0 : Euc (N - 1)) eps))).NeBot := by
      rw [ae_neBot]
      intro h0
      have h1 := congrArg (fun m : Measure (Euc (N - 1)) => m Set.univ) h0
      simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h1
      exact hball_pos.ne' h1
    obtain ⟨w', hw'_eq, hw'_in⟩ := (hae_eps.and (ae_restrict_mem isOpen_ball.measurableSet)).exists
    have hw'_norm : ‖w'‖ < eps := by simpa [Metric.mem_ball, dist_zero_right] using hw'_in
    have hdiff_dot : ∀ (v : Euc N), ‖v‖ = 1 →
        |lsDot hN v w'| ≤ |lastCoord hN v| + eps ∧ |lastCoord hN v| ≤ |lsDot hN v w'| + eps := by
      intro v hv
      have hhoriz : ‖projHoriz hN v‖ ≤ 1 := by
        have hsq := ls_norm_sq hN v; rw [hv] at hsq
        have h1 : ‖projHoriz hN v‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (lastCoord hN v)]
        nlinarith [norm_nonneg (projHoriz hN v)]
      have hcs : |inner ℝ (projHoriz hN v) w'| ≤ eps :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hhoriz hw'_norm.le (norm_nonneg w') zero_le_one).trans (by linarith))
      unfold lsDot
      constructor
      · exact (abs_add_le _ _).trans (by linarith)
      · have h1 := abs_sub_abs_le_abs_add (lastCoord hN v) (inner ℝ (projHoriz hN v) w')
        rw [add_comm] at h1; linarith
    have h1 : (∫⁻ x in R, ENNReal.ofReal |lastCoord hN (ν x)| ∂μ) ≤
        (∫⁻ x in R, ENNReal.ofReal |lsDot hN (ν x) w'| ∂μ) + ENNReal.ofReal eps * μ R := by
      calc (∫⁻ x in R, ENNReal.ofReal |lastCoord hN (ν x)| ∂μ)
          ≤ ∫⁻ x in R, (ENNReal.ofReal |lsDot hN (ν x) w'| + ENNReal.ofReal eps) ∂μ := by
            refine setLIntegral_mono' hR fun x hx => ?_
            rw [← ENNReal.ofReal_add (abs_nonneg _) heps_pos.le]
            exact ENNReal.ofReal_le_ofReal (hdiff_dot (ν x) (hν_unit x hx)).2
        _ = (∫⁻ x in R, ENNReal.ofReal |lsDot hN (ν x) w'| ∂μ) + ENNReal.ofReal eps * μ R := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    have h2 : (∫⁻ x in Ar, ENNReal.ofReal |lsDot hN (νA x) w'| ∂μ) ≤
        (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) + ENNReal.ofReal eps * μ Ar := by
      calc (∫⁻ x in Ar, ENNReal.ofReal |lsDot hN (νA x) w'| ∂μ)
          ≤ ∫⁻ x in Ar, (ENNReal.ofReal |lastCoord hN (νA x)| + ENNReal.ofReal eps) ∂μ := by
            refine setLIntegral_mono' hAr fun x hx => ?_
            rw [← ENNReal.ofReal_add (abs_nonneg _) heps_pos.le]
            exact ENNReal.ofReal_le_ofReal (hdiff_dot (νA x) (hνA x hx)).1
        _ = (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) + ENNReal.ofReal eps * μ Ar := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    have h3 : (∫⁻ x in R'r, ENNReal.ofReal |lsDot hN (νR' x) w'| ∂μ) ≤
        (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ) + ENNReal.ofReal eps * μ R'r := by
      calc (∫⁻ x in R'r, ENNReal.ofReal |lsDot hN (νR' x) w'| ∂μ)
          ≤ ∫⁻ x in R'r, (ENNReal.ofReal |lastCoord hN (νR' x)| + ENNReal.ofReal eps) ∂μ := by
            refine setLIntegral_mono' hR'r fun x hx => ?_
            rw [← ENNReal.ofReal_add (abs_nonneg _) heps_pos.le]
            exact ENNReal.ofReal_le_ofReal (hdiff_dot (νR' x) (hνR' x hx)).1
        _ = (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ) + ENNReal.ofReal eps * μ R'r := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    have herr_le : ENNReal.ofReal eps * μ Ar + ENNReal.ofReal eps * μ R'r + ENNReal.ofReal eps * μ R ≤ δ := by
      have hAr_le : μ Ar ≤ μ R := measure_mono (hAr_sub.trans hAR)
      have hR'r_leR : μ R'r ≤ μ R := measure_mono (hR'r_sub.trans sdiff_subset)
      have h3eps : ENNReal.ofReal eps * μ R + ENNReal.ofReal eps * μ R + ENNReal.ofReal eps * μ R ≤ δ := by
        rw [← ENNReal.ofReal_toReal hR_fin.ne, ← ENNReal.ofReal_mul heps_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_toReal hδ_top]
        refine ENNReal.ofReal_le_ofReal ?_
        have heps_bd : eps ≤ δ.toReal / (4 * rR) := min_le_right _ _
        have hmul : eps * (4 * rR) ≤ δ.toReal := (le_div_iff₀ (by positivity)).mp heps_bd
        have hμR_le : (μ R).toReal ≤ rR := by dsimp [rR]; linarith
        nlinarith [ENNReal.toReal_nonneg (a := μ R)]
      calc ENNReal.ofReal eps * μ Ar + ENNReal.ofReal eps * μ R'r + ENNReal.ofReal eps * μ R
          ≤ ENNReal.ofReal eps * μ R + ENNReal.ofReal eps * μ R + ENNReal.ofReal eps * μ R :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAr_le bot_le)
              (mul_le_mul_of_nonneg_left hR'r_leR bot_le)) le_rfl
        _ ≤ δ := h3eps
    calc (∫⁻ x in R, ENNReal.ofReal |lastCoord hN (ν x)| ∂μ)
        ≤ (∫⁻ x in R, ENNReal.ofReal |lsDot hN (ν x) w'| ∂μ) + ENNReal.ofReal eps * μ R := h1
      _ = ((∫⁻ x in Ar, ENNReal.ofReal |lsDot hN (νA x) w'| ∂μ) +
          (∫⁻ x in R'r, ENNReal.ofReal |lsDot hN (νR' x) w'| ∂μ)) + ENNReal.ofReal eps * μ R := by
          rw [hw'_eq]
      _ ≤ (((∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) + ENNReal.ofReal eps * μ Ar) +
          ((∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ) + ENNReal.ofReal eps * μ R'r)) +
          ENNReal.ofReal eps * μ R := add_le_add (add_le_add h2 h3) le_rfl
      _ = ((∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) +
          (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ)) +
          (ENNReal.ofReal eps * μ Ar + ENNReal.ofReal eps * μ R'r + ENNReal.ofReal eps * μ R) := by ac_rfl
      _ ≤ ((∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) +
          (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ)) + δ :=
          add_le_add le_rfl herr_le
  -- Combine with `μ R = μ A + μ R'` and `μ A = μ Ar + μ Au`.
  have hR_eq : μ R = μ A + μ R' := by
    have hU : R = A ∪ R' := (union_sdiff_cancel hAR).symm
    have hd : Disjoint A R' := disjoint_sdiff_self_right
    rw [hU, measure_union hd hR']
  have hA_eq : μ A = μ Ar + μ Au := by
    rw [heA, measure_union hdA hAu]
  have hR'r_le : (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ) ≤ μ R' := by
    calc (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ)
        ≤ ∫⁻ _ in R'r, (1 : ℝ≥0∞) ∂μ := by
          refine setLIntegral_mono' hR'r fun x hx => ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq := ls_norm_sq hN (νR' x)
          rw [hνR' x hx] at hsq
          have habs : |lastCoord hN (νR' x)| ^ 2 ≤ 1 := by
            rw [sq_abs]; nlinarith [sq_nonneg ‖projHoriz hN (νR' x)‖]
          nlinarith [abs_nonneg (lastCoord hN (νR' x))]
      _ = μ R'r := by rw [setLIntegral_one]
      _ ≤ μ R' := measure_mono hR'r_sub
  have hR_split : (∫⁻ x in R, ENNReal.ofReal |lastCoord hN (ν x)| ∂μ) +
      (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) = μ R := by
    have hm1 : Measurable (fun x => ENNReal.ofReal |lastCoord hN (ν x)|) :=
      ENNReal.continuous_ofReal.measurable.comp ((ls_last_lip hN).continuous.abs.measurable.comp hν_meas)
    rw [← lintegral_add_left hm1]
    have h1 : ∀ x ∈ R, ENNReal.ofReal |lastCoord hN (ν x)| +
        ENNReal.ofReal (1 - |lastCoord hN (ν x)|) = 1 := by
      intro x hx
      have hsq := ls_norm_sq hN (ν x)
      rw [hν_unit x hx] at hsq
      have hle1 : |lastCoord hN (ν x)| ≤ 1 := by
        have habs : |lastCoord hN (ν x)| ^ 2 ≤ 1 := by
          rw [sq_abs]; nlinarith [sq_nonneg ‖projHoriz hN (ν x)‖]
        nlinarith [abs_nonneg (lastCoord hN (ν x))]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (by linarith)]
      simp
    rw [setLIntegral_congr_fun hR h1, setLIntegral_one]
  have hAr_split : (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) +
      (∫⁻ x in Ar, ENNReal.ofReal (1 - |lastCoord hN (νA x)|) ∂μ) = μ Ar := by
    have hm1 : Measurable (fun x => ENNReal.ofReal |lastCoord hN (νA x)|) :=
      ENNReal.continuous_ofReal.measurable.comp ((ls_last_lip hN).continuous.abs.measurable.comp hmνA)
    rw [← lintegral_add_left hm1]
    have h1 : ∀ x ∈ Ar, ENNReal.ofReal |lastCoord hN (νA x)| +
        ENNReal.ofReal (1 - |lastCoord hN (νA x)|) = 1 := by
      intro x hx
      have hsq := ls_norm_sq hN (νA x)
      rw [hνA x hx] at hsq
      have hle1 : |lastCoord hN (νA x)| ≤ 1 := by
        have habs : |lastCoord hN (νA x)| ^ 2 ≤ 1 := by
          rw [sq_abs]; nlinarith [sq_nonneg ‖projHoriz hN (νA x)‖]
        nlinarith [abs_nonneg (lastCoord hN (νA x))]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (by linarith)]
      simp
    rw [setLIntegral_congr_fun hAr h1, setLIntegral_one]
  -- Deduce `μ Au + ∫_{Ar} (1 - |(νA)_N|) ≤ ENNReal.ofReal C`.
  have hbad_A : μ Au + (∫⁻ x in Ar, ENNReal.ofReal (1 - |lastCoord hN (νA x)|) ∂μ) ≤
      ENNReal.ofReal C := by
    have hfin1 : (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) ≠ ⊤ := by
      have hle : (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) ≤ μ Ar := by
        rw [← hAr_split]; exact le_add_right le_rfl
      exact (hle.trans_lt ((measure_mono hAr_sub).trans_lt hA_fin)).ne
    have hfin2 : μ R' ≠ ⊤ := hR'_fin.ne
    have hsum_le :
        (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) + μ R' +
        (μ Au + (∫⁻ x in Ar, ENNReal.ofReal (1 - |lastCoord hN (νA x)|) ∂μ)) ≤
        (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) + μ R' + ENNReal.ofReal C := by
      have hL : (∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) + μ R' +
          (μ Au + (∫⁻ x in Ar, ENNReal.ofReal (1 - |lastCoord hN (νA x)|) ∂μ)) = μ R := by
        rw [hR_eq, hA_eq, ← hAr_split]; ac_rfl
      rw [hL, ← hR_split]
      calc (∫⁻ x in R, ENNReal.ofReal |lastCoord hN (ν x)| ∂μ) +
            (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ)
          ≤ ((∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) +
            (∫⁻ x in R'r, ENNReal.ofReal |lastCoord hN (νR' x)| ∂μ)) +
            ENNReal.ofReal C := add_le_add hvert_le hvert
        _ ≤ ((∫⁻ x in Ar, ENNReal.ofReal |lastCoord hN (νA x)| ∂μ) + μ R') +
            ENNReal.ofReal C := add_le_add (add_le_add le_rfl hR'r_le) le_rfl
    exact (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)).mp hsum_le
  -- Now use `3/4 ≤ |lsDot (νA x) w| + (1 - |lastCoord (νA x)|)` on `Ar`.
  have hw_norm : ‖w‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h34 : ENNReal.ofReal (3 / 4) * μ Ar ≤
      (∫⁻ x in Ar, ENNReal.ofReal |inner ℝ (νA x) (mkPairEuc hN w 1)| ∂μ) +
      (∫⁻ x in Ar, ENNReal.ofReal (1 - |lastCoord hN (νA x)|) ∂μ) := by
    have hm1 : Measurable (fun x => ENNReal.ofReal |inner ℝ (νA x) (mkPairEuc hN w 1)|) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_id.inner continuous_const).abs.measurable.comp hmνA)
    rw [← lintegral_add_left hm1, ← setLIntegral_const]
    refine setLIntegral_mono' hAr fun x hx => ?_
    have hsq := ls_norm_sq hN (νA x)
    rw [hνA x hx] at hsq
    have hle1 : |lastCoord hN (νA x)| ≤ 1 := by
      have habs : |lastCoord hN (νA x)| ^ 2 ≤ 1 := by
        rw [sq_abs]; nlinarith [sq_nonneg ‖projHoriz hN (νA x)‖]
      nlinarith [abs_nonneg (lastCoord hN (νA x))]
    have hhoriz1 : ‖projHoriz hN (νA x)‖ ≤ 1 := by
      have h1 : ‖projHoriz hN (νA x)‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (lastCoord hN (νA x))]
      nlinarith [norm_nonneg (projHoriz hN (νA x))]
    have hcs : |inner ℝ (projHoriz hN (νA x)) w| ≤ 1 / 4 := by
      calc |inner ℝ (projHoriz hN (νA x)) w|
          ≤ ‖projHoriz hN (νA x)‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (1 / 4) := mul_le_mul hhoriz1 hw_norm.le (norm_nonneg w) zero_le_one
        _ = 1 / 4 := one_mul _
    rw [← ENNReal.ofReal_add (abs_nonneg _) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ls_inner_mkPair hN (νA x) w]
    unfold lsDot
    have htri : |lastCoord hN (νA x)| - |inner ℝ (projHoriz hN (νA x)) w| ≤
        |inner ℝ (projHoriz hN (νA x)) w + lastCoord hN (νA x)| := by
      rw [add_comm]
      exact abs_sub_abs_le_abs_add _ _
    linarith
  have hAr_proj : (∫⁻ x in Ar, ENNReal.ofReal |inner ℝ (νA x) (mkPairEuc hN w 1)| ∂μ) ≤
      ∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ A | lsProj hN w x = y} := by
    rw [← hareaA w hw]
    exact lintegral_mono fun y => measure_mono fun x hx => ⟨hAr_sub hx.1, hx.2⟩
  have h34_A : ENNReal.ofReal (3 / 4) * μ A ≤
      (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ A | lsProj hN w x = y}) + ENNReal.ofReal C := by
    calc ENNReal.ofReal (3 / 4) * μ A
        = ENNReal.ofReal (3 / 4) * μ Ar + ENNReal.ofReal (3 / 4) * μ Au := by
          rw [hA_eq, mul_add]
      _ ≤ ((∫⁻ x in Ar, ENNReal.ofReal |inner ℝ (νA x) (mkPairEuc hN w 1)| ∂μ) +
          (∫⁻ x in Ar, ENNReal.ofReal (1 - |lastCoord hN (νA x)|) ∂μ)) + μ Au := by
          refine add_le_add h34 ?_
          calc ENNReal.ofReal (3 / 4) * μ Au ≤ 1 * μ Au :=
                mul_le_mul_of_nonneg_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) bot_le
            _ = μ Au := one_mul _
      _ = (∫⁻ x in Ar, ENNReal.ofReal |inner ℝ (νA x) (mkPairEuc hN w 1)| ∂μ) +
          (μ Au + (∫⁻ x in Ar, ENNReal.ofReal (1 - |lastCoord hN (νA x)|) ∂μ)) := by ac_rfl
      _ ≤ (∫⁻ y, hausdorffEuc 0 {x ∈ A | lsProj hN w x = y}) + ENNReal.ofReal C :=
          add_le_add hAr_proj hbad_A
  calc μ A = ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (3 / 4) * μ A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal (4 / 3) *
        ((∫⁻ y, hausdorffEuc 0 {x ∈ A | lsProj hN w x = y}) + ENNReal.ofReal C) :=
        mul_le_mul_of_nonneg_left h34_A bot_le
    _ = ENNReal.ofReal (4 / 3) * (∫⁻ y, hausdorffEuc 0 {x ∈ A | lsProj hN w x = y}) +
        ENNReal.ofReal (4 / 3 * C) := by
        rw [mul_add, ← ENNReal.ofReal_mul (by norm_num)]

private lemma ls_cone_ray_volume_down {N : ℕ} (hN : 2 ≤ N)
    (p₁ qStar : Euc N) {r h : ℝ} (_hr : 0 < r) (hh : 0 < h)
    (ht_bd : ∀ q ∈ Metric.ball qStar r,
      (3 / 8) * h ≤ lastCoord hN p₁ - lastCoord hN q ∧
      lastCoord hN p₁ - lastCoord hN q ≤ (5 / 8) * h)
    {A : Set (Euc (N - 1))} (hA : MeasurableSet A) :
    volume {q ∈ Metric.ball qStar r |
      (lastCoord hN p₁ - lastCoord hN q)⁻¹ • (projHoriz hN p₁ - projHoriz hN q) ∈ A} ≤
      ENNReal.ofReal (h ^ N) * volume A := by
  let S : Set (Euc N) := {q ∈ Metric.ball qStar r |
    (lastCoord hN p₁ - lastCoord hN q)⁻¹ • (projHoriz hN p₁ - projHoriz hN q) ∈ A}
  let I : Set ℝ := Icc (lastCoord hN p₁ - (5 / 8) * h) (lastCoord hN p₁ - (3 / 8) * h)
  let T : Set (Euc (N - 1) × ℝ) :=
    {u | u.2 ∈ I ∧ (lastCoord hN p₁ - u.2)⁻¹ • (projHoriz hN p₁ - u.1) ∈ A}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {u : Euc (N - 1) × ℝ | u.2 ∈ I} :=
      measurableSet_Icc.preimage measurable_snd
    have h2 : Measurable (fun u : Euc (N - 1) × ℝ =>
        (lastCoord hN p₁ - u.2)⁻¹ • (projHoriz hN p₁ - u.1)) :=
      ((measurable_const.sub measurable_snd).inv).smul (measurable_const.sub measurable_fst)
    exact h1.inter (hA.preimage h2)
  have hsub : S ⊆ (fun u : Euc (N - 1) × ℝ => mkPairEuc hN u.1 u.2) '' T := by
    intro q hq
    refine ⟨(projHoriz hN q, lastCoord hN q), ?_, ls_pair_eta hN q⟩
    have hbd := ht_bd q hq.1
    exact ⟨⟨by linarith, by linarith⟩, hq.2⟩
  have hvol_T : volume T ≤ ENNReal.ofReal (h ^ N) * volume A := by
    have hind : volume T = ∫⁻ z : ℝ, ∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z) := by
      rw [← lintegral_indicator_one hT_meas]
      change (∫⁻ u : Euc (N - 1) × ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) u ∂(volume.prod volume)) = _
      exact lintegral_prod_symm' _ (measurable_const.indicator hT_meas)
    rw [hind]
    have hslice : ∀ z : ℝ,
        (∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z)) ≤
          I.indicator (fun _ => ENNReal.ofReal (h ^ (N - 1)) * volume A) z := by
      intro z
      by_cases hz : z ∈ I
      · rw [Set.indicator_of_mem hz]
        let t : ℝ := lastCoord hN p₁ - z
        have ht_pos : 0 < t := by dsimp only [t, I] at hz ⊢; linarith [hz.2]
        have ht_le : t ≤ h := by dsimp only [t, I] at hz ⊢; linarith [hz.1]
        have hslice_eq : {y : Euc (N - 1) | (y, z) ∈ T} =
            (fun w => projHoriz hN p₁ + (-t) • w) '' A := by
          ext y
          simp only [T, Set.mem_ofPred_eq, hz, true_and, mem_image]
          constructor
          · intro hy
            refine ⟨t⁻¹ • (projHoriz hN p₁ - y), hy, ?_⟩
            rw [neg_smul, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
            abel
          · rintro ⟨w, hw, rfl⟩
            have hsimp : projHoriz hN p₁ - (projHoriz hN p₁ + (-t) • w) = t • w := by
              rw [neg_smul]; abel
            rw [show lastCoord hN p₁ - z = t from rfl, hsimp, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
            exact hw
        have hmeas_sl : MeasurableSet {y : Euc (N - 1) | (y, z) ∈ T} :=
          hT_meas.preimage (measurable_id.prodMk measurable_const)
        have hlint_eq : (∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z)) =
            volume {y : Euc (N - 1) | (y, z) ∈ T} := by
          rw [← lintegral_indicator_one hmeas_sl]
          refine lintegral_congr fun y => ?_
          by_cases hy : (y, z) ∈ T <;> simp [hy]
        rw [hlint_eq, hslice_eq]
        have htrans : volume ((fun w => projHoriz hN p₁ + (-t) • w) '' A) =
            volume ((-t) • A) := by
          have hpre : (fun v => -(projHoriz hN p₁) + v) ⁻¹' ((-t) • A) =
              (fun w => projHoriz hN p₁ + (-t) • w) '' A := by
            ext v
            simp only [mem_preimage, Set.mem_smul_set, mem_image]
            constructor
            · rintro ⟨w, hw, heq⟩
              refine ⟨w, hw, ?_⟩
              have h1 := congrArg (fun u => projHoriz hN p₁ + u) heq
              simpa [add_neg_cancel_left] using h1
            · rintro ⟨w, hw, rfl⟩
              exact ⟨w, hw, by abel⟩
          rw [← hpre, measure_preimage_add]
        rw [htrans]
        have hdim : Module.finrank ℝ (Euc (N - 1)) = N - 1 := by simp [Euc]
        rw [Measure.addHaar_smul volume (-t) A, hdim, abs_pow, abs_neg, abs_of_pos ht_pos]
        gcongr
      · rw [Set.indicator_of_notMem hz]
        have h0 : ∀ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z) = 0 := fun y =>
          Set.indicator_of_notMem (fun (h : (y, z) ∈ T) => hz h.1) _
        simp [h0]
    calc (∫⁻ z : ℝ, ∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z))
        ≤ ∫⁻ z : ℝ, I.indicator (fun _ => ENNReal.ofReal (h ^ (N - 1)) * volume A) z :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (h ^ (N - 1)) * volume A * volume I := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal ((1 / 4) * h) * ENNReal.ofReal (h ^ (N - 1)) * volume A := by
          have hvolI : volume I = ENNReal.ofReal ((1 / 4) * h) := by
            dsimp only [I]; rw [Real.volume_Icc]; congr 1; ring
          rw [hvolI]; ac_rfl
      _ ≤ ENNReal.ofReal (h ^ N) * volume A := by
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : h * h ^ (N - 1) = h ^ N := by
            cases N with
            | zero => omega
            | succ n => simp [pow_succ']
          nlinarith [pow_nonneg hh.le (N - 1)]
  calc volume S
      ≤ volume ((fun u : Euc (N - 1) × ℝ => mkPairEuc hN u.1 u.2) '' T) := measure_mono hsub
    _ = volume T := by
        rw [← (ls_mkPair_measurePreserving hN).measure_preimage_emb (ls_mkPair_measurableEmbedding hN),
          Set.preimage_image_eq _ (ls_mkPair_measurableEmbedding hN).injective]
    _ ≤ ENNReal.ofReal (h ^ N) * volume A := hvol_T

private lemma ls_cone_ray_volume_up {N : ℕ} (hN : 2 ≤ N)
    (p₂ qStar : Euc N) {r h : ℝ} (_hr : 0 < r) (hh : 0 < h)
    (ht_bd : ∀ q ∈ Metric.ball qStar r,
      (3 / 8) * h ≤ lastCoord hN q - lastCoord hN p₂ ∧
      lastCoord hN q - lastCoord hN p₂ ≤ (5 / 8) * h)
    {A : Set (Euc (N - 1))} (hA : MeasurableSet A) :
    volume {q ∈ Metric.ball qStar r |
      (lastCoord hN q - lastCoord hN p₂)⁻¹ • (projHoriz hN q - projHoriz hN p₂) ∈ A} ≤
      ENNReal.ofReal (h ^ N) * volume A := by
  let S : Set (Euc N) := {q ∈ Metric.ball qStar r |
    (lastCoord hN q - lastCoord hN p₂)⁻¹ • (projHoriz hN q - projHoriz hN p₂) ∈ A}
  let I : Set ℝ := Icc (lastCoord hN p₂ + (3 / 8) * h) (lastCoord hN p₂ + (5 / 8) * h)
  let T : Set (Euc (N - 1) × ℝ) :=
    {u | u.2 ∈ I ∧ (u.2 - lastCoord hN p₂)⁻¹ • (u.1 - projHoriz hN p₂) ∈ A}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {u : Euc (N - 1) × ℝ | u.2 ∈ I} :=
      measurableSet_Icc.preimage measurable_snd
    have h2 : Measurable (fun u : Euc (N - 1) × ℝ =>
        (u.2 - lastCoord hN p₂)⁻¹ • (u.1 - projHoriz hN p₂)) :=
      ((measurable_snd.sub measurable_const).inv).smul (measurable_fst.sub measurable_const)
    exact h1.inter (hA.preimage h2)
  have hsub : S ⊆ (fun u : Euc (N - 1) × ℝ => mkPairEuc hN u.1 u.2) '' T := by
    intro q hq
    refine ⟨(projHoriz hN q, lastCoord hN q), ?_, ls_pair_eta hN q⟩
    have hbd := ht_bd q hq.1
    exact ⟨⟨by linarith, by linarith⟩, hq.2⟩
  have hvol_T : volume T ≤ ENNReal.ofReal (h ^ N) * volume A := by
    have hind : volume T = ∫⁻ z : ℝ, ∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z) := by
      rw [← lintegral_indicator_one hT_meas]
      change (∫⁻ u : Euc (N - 1) × ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) u ∂(volume.prod volume)) = _
      exact lintegral_prod_symm' _ (measurable_const.indicator hT_meas)
    rw [hind]
    have hslice : ∀ z : ℝ,
        (∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z)) ≤
          I.indicator (fun _ => ENNReal.ofReal (h ^ (N - 1)) * volume A) z := by
      intro z
      by_cases hz : z ∈ I
      · rw [Set.indicator_of_mem hz]
        let t : ℝ := z - lastCoord hN p₂
        have ht_pos : 0 < t := by dsimp only [t, I] at hz ⊢; linarith [hz.1]
        have ht_le : t ≤ h := by dsimp only [t, I] at hz ⊢; linarith [hz.2]
        have hslice_eq : {y : Euc (N - 1) | (y, z) ∈ T} =
            (fun w => projHoriz hN p₂ + t • w) '' A := by
          ext y
          simp only [T, Set.mem_ofPred_eq, hz, true_and, mem_image]
          constructor
          · intro hy
            refine ⟨t⁻¹ • (y - projHoriz hN p₂), hy, ?_⟩
            rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
            abel
          · rintro ⟨w, hw, rfl⟩
            have hsimp : (projHoriz hN p₂ + t • w) - projHoriz hN p₂ = t • w := by abel
            rw [show z - lastCoord hN p₂ = t from rfl, hsimp, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
            exact hw
        have hmeas_sl : MeasurableSet {y : Euc (N - 1) | (y, z) ∈ T} :=
          hT_meas.preimage (measurable_id.prodMk measurable_const)
        have hlint_eq : (∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z)) =
            volume {y : Euc (N - 1) | (y, z) ∈ T} := by
          rw [← lintegral_indicator_one hmeas_sl]
          refine lintegral_congr fun y => ?_
          by_cases hy : (y, z) ∈ T <;> simp [hy]
        rw [hlint_eq, hslice_eq]
        have htrans : volume ((fun w => projHoriz hN p₂ + t • w) '' A) =
            volume (t • A) := by
          have hpre : (fun v => -(projHoriz hN p₂) + v) ⁻¹' (t • A) =
              (fun w => projHoriz hN p₂ + t • w) '' A := by
            ext v
            simp only [mem_preimage, Set.mem_smul_set, mem_image]
            constructor
            · rintro ⟨w, hw, heq⟩
              refine ⟨w, hw, ?_⟩
              have h1 := congrArg (fun u => projHoriz hN p₂ + u) heq
              simpa [add_neg_cancel_left] using h1
            · rintro ⟨w, hw, rfl⟩
              exact ⟨w, hw, by abel⟩
          rw [← hpre, measure_preimage_add]
        rw [htrans]
        have hdim : Module.finrank ℝ (Euc (N - 1)) = N - 1 := by simp [Euc]
        rw [Measure.addHaar_smul volume t A, hdim, abs_pow, abs_of_pos ht_pos]
        gcongr
      · rw [Set.indicator_of_notMem hz]
        have h0 : ∀ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z) = 0 := fun y =>
          Set.indicator_of_notMem (fun (h : (y, z) ∈ T) => hz h.1) _
        simp [h0]
    calc (∫⁻ z : ℝ, ∫⁻ y : Euc (N - 1), T.indicator (fun _ => (1 : ℝ≥0∞)) (y, z))
        ≤ ∫⁻ z : ℝ, I.indicator (fun _ => ENNReal.ofReal (h ^ (N - 1)) * volume A) z :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (h ^ (N - 1)) * volume A * volume I := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal ((1 / 4) * h) * ENNReal.ofReal (h ^ (N - 1)) * volume A := by
          have hvolI : volume I = ENNReal.ofReal ((1 / 4) * h) := by
            dsimp only [I]; rw [Real.volume_Icc]; congr 1; ring
          rw [hvolI]; ac_rfl
      _ ≤ ENNReal.ofReal (h ^ N) * volume A := by
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : h * h ^ (N - 1) = h ^ N := by
            cases N with
            | zero => omega
            | succ n => simp [pow_succ']
          nlinarith [pow_nonneg hh.le (N - 1)]
  calc volume S
      ≤ volume ((fun u : Euc (N - 1) × ℝ => mkPairEuc hN u.1 u.2) '' T) := measure_mono hsub
    _ = volume T := by
        rw [← (ls_mkPair_measurePreserving hN).measure_preimage_emb (ls_mkPair_measurableEmbedding hN),
          Set.preimage_image_eq _ (ls_mkPair_measurableEmbedding hN).injective]
    _ ≤ ENNReal.ofReal (h ^ N) * volume A := hvol_T

private lemma ls_step2_antipodal {N : ℕ} (hN : 2 ≤ N)
    {K R U : Set (Euc N)} {B : Set (Euc (N - 1) × Euc (N - 1))} {ν : Euc N → Euc N}
    {σ η : ℝ} (hσ : 0 < σ) (hσ_lt : σ < 1 / 16) (hη : 0 ≤ η) (hησ : η ≤ σ)
    (hR : MeasurableSet R) (hU : MeasurableSet U) (hRU_disj : Disjoint R U) (hK_eq : K = R ∪ U)
    (hmν : Measurable ν) (hν_unit : ∀ x ∈ R, ‖ν x‖ = 1)
    (hKarea : hausdorffEuc (N - 1) K ≤ ENNReal.ofReal ((1 + η) * unitBallVol (N - 1)))
    (hB_meas : MeasurableSet B)
    (hBvol : ∀ w : Euc (N - 1), ‖w‖ < 1 / 4 →
      volume {y : Euc (N - 1) | (w, y) ∈ B} ≤ ENNReal.ofReal σ)
    (hareaR : ∀ w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4),
      (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ R | lsProj hN w x = y}) =
        ∫⁻ x in R, ENNReal.ofReal |inner ℝ (ν x) (mkPairEuc hN w 1)| ∂hausdorffEuc (N - 1))
    (hantipod : ∀ x ∈ R, ∀ w : Euc (N - 1), ‖w‖ < 1 / 4 →
      (1 / 2 : ℝ) * (|lsDot hN (ν x) w| + |lsDot hN (ν x) (-w)|) ≤
          1 - (1 / 2 : ℝ) * (if |lastCoord hN (ν x)| < 1 / 2 then 1 else 0) ∧
      (1 / 2 ≤ |lastCoord hN (ν x)| → 1 / 4 < |lsDot hN (ν x) w|))
    {w : Euc (N - 1)} (hw_norm : ‖w‖ < 1 / 4)
    (hsh_p : lsShadow hN K B σ w) (hsh_m : lsShadow hN K B σ (-w))
    (hU0_p : volume (lsProj hN w '' U) = 0) (hU0_m : volume (lsProj hN (-w) '' U) = 0) :
    let γ : ℝ := 2 * ((1 + 2 * ((N - 1 : ℕ) : ℝ)) * unitBallVol (N - 1) + 1) * σ
    hausdorffEuc (N - 1) U ≤ ENNReal.ofReal γ ∧
    (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂hausdorffEuc (N - 1)) ≤
      ENNReal.ofReal (2 * γ) ∧
    (∫⁻ y in Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ), (lsCountK hN K (w, y) - 1)) ≤
      ENNReal.ofReal γ := by
  intro γ
  have hNm1 : 1 ≤ N - 1 := by omega
  have hω_pos : 0 < unitBallVol (N - 1) := unitBallVol_pos (N - 1)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let μ : Measure (Euc N) := hausdorffEuc (N - 1)
  let D : Set (Euc (N - 1)) := Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ)
  let NK := lsCountK hN K
  have hR_sub : R ⊆ K := by rw [hK_eq]; exact subset_union_left
  have hw_in : w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4) := by
    simpa [Metric.mem_ball, dist_zero_right] using hw_norm
  have hnegw_norm : ‖-w‖ < 1 / 4 := by rw [norm_neg]; exact hw_norm
  have hnegw_in : -w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4) := by
    simpa [Metric.mem_ball, dist_zero_right] using hnegw_norm
  have hNK_eq_R_ae : ∀ w' : Euc (N - 1), ‖w'‖ < 1 / 4 → volume (lsProj hN w' '' U) = 0 →
      (fun y => NK (w', y)) =ᵐ[volume] (fun y => hausdorffEuc 0 {x ∈ R | lsProj hN w' x = y}) := by
    intro w' hw' hU0
    have hw'1 : w' ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    filter_upwards [compl_mem_ae_iff.mpr hU0] with y hy
    change (if w' ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
      hausdorffEuc 0 {x ∈ K | lsProj hN w' x = y} else 0) = _
    simp only [hw'1, ↓reduceIte]
    congr 1; ext x
    constructor
    · rintro ⟨hxK, hxp⟩
      rw [hK_eq] at hxK
      rcases hxK with hxR | hxU
      · exact ⟨hxR, hxp⟩
      · exact (hy ⟨x, hxU, hxp⟩).elim
    · rintro ⟨hxR, hxp⟩; exact ⟨hR_sub hxR, hxp⟩
  have hlow : ∀ w' : Euc (N - 1), ‖w'‖ < 1 / 4 → lsShadow hN K B σ w' →
      volume D + (∫⁻ y in D, (NK (w', y) - 1)) ≤
        (∫⁻ y : Euc (N - 1), NK (w', y)) + ENNReal.ofReal σ := by
    intro w' hw' hsh
    have hw'1 : w' ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    let Bw' : Set (Euc (N - 1)) := {y | (w', y) ∈ B}
    have hBw'_meas : MeasurableSet Bw' := hB_meas.preimage (measurable_const.prodMk measurable_id)
    have hpt : ∀ y ∈ D, (D \ Bw').indicator (fun _ => (1 : ℝ≥0∞)) y + (NK (w', y) - 1) ≤ NK (w', y) := by
      intro y hyD
      by_cases hyB : y ∈ Bw'
      · rw [Set.indicator_of_notMem (fun (h : y ∈ D \ Bw') => h.2 hyB), zero_add]
        exact tsub_le_self
      · rw [Set.indicator_of_mem (show y ∈ D \ Bw' from ⟨hyD, hyB⟩)]
        have hyK : y ∈ lsProj hN w' '' K := by
          by_contra hmiss
          exact hyB (hsh y hyD hmiss)
        obtain ⟨x, hxK, hxp⟩ := hyK
        have h1le : (1 : ℝ≥0∞) ≤ NK (w', y) := by
          change (1 : ℝ≥0∞) ≤ if w' ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
            hausdorffEuc 0 {x ∈ K | lsProj hN w' x = y} else 0
          simp only [hw'1, ↓reduceIte]
          rw [show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by simp, ls_hausdorff0_ge_iff]
          exact ⟨fun _ => x, fun i j _ => Subsingleton.elim i j, fun _ => ⟨hxK, hxp⟩⟩
        rw [add_tsub_cancel_of_le h1le]
    have hD_le : volume D ≤ volume (D \ Bw') + ENNReal.ofReal σ := by
      have hsub : D ⊆ (D \ Bw') ∪ Bw' := fun y hy => by
        by_cases h : y ∈ Bw'
        · exact Or.inr h
        · exact Or.inl ⟨hy, h⟩
      exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
        (add_le_add le_rfl (hBvol w' hw'))
    have hint_D : volume (D \ Bw') + (∫⁻ y in D, (NK (w', y) - 1)) ≤ ∫⁻ y in D, NK (w', y) := by
      have hind_meas : Measurable ((D \ Bw').indicator (fun _ => (1 : ℝ≥0∞))) :=
        measurable_const.indicator (isOpen_ball.measurableSet.diff hBw'_meas)
      have hvol_ind : (∫⁻ y in D, (D \ Bw').indicator (fun _ => (1 : ℝ≥0∞)) y) = volume (D \ Bw') := by
        rw [lintegral_indicator (isOpen_ball.measurableSet.diff hBw'_meas),
          setLIntegral_one, Measure.restrict_apply (isOpen_ball.measurableSet.diff hBw'_meas),
          inter_eq_self_of_subset_left sdiff_subset]
      rw [← hvol_ind, ← lintegral_add_left hind_meas]
      exact setLIntegral_mono' isOpen_ball.measurableSet hpt
    calc volume D + (∫⁻ y in D, (NK (w', y) - 1))
        ≤ (volume (D \ Bw') + ENNReal.ofReal σ) + (∫⁻ y in D, (NK (w', y) - 1)) :=
          add_le_add hD_le le_rfl
      _ = (volume (D \ Bw') + (∫⁻ y in D, (NK (w', y) - 1))) + ENNReal.ofReal σ := by ac_rfl
      _ ≤ (∫⁻ y in D, NK (w', y)) + ENNReal.ofReal σ := add_le_add hint_D le_rfl
      _ ≤ (∫⁻ y : Euc (N - 1), NK (w', y)) + ENNReal.ofReal σ :=
          add_le_add (setLIntegral_le_lintegral _ _) le_rfl
  have hlow_p := hlow w hw_norm hsh_p
  have hlow_m := hlow (-w) hnegw_norm hsh_m
  have harea_p : (∫⁻ y : Euc (N - 1), NK (w, y)) =
      ∫⁻ x in R, ENNReal.ofReal |lsDot hN (ν x) w| ∂μ := by
    rw [lintegral_congr_ae (hNK_eq_R_ae w hw_norm hU0_p), hareaR w hw_in]
    exact setLIntegral_congr_fun hR fun x _ => by rw [ls_inner_mkPair hN]
  have harea_m : (∫⁻ y : Euc (N - 1), NK (-w, y)) =
      ∫⁻ x in R, ENNReal.ofReal |lsDot hN (ν x) (-w)| ∂μ := by
    rw [lintegral_congr_ae (hNK_eq_R_ae (-w) hnegw_norm hU0_m), hareaR (-w) hnegw_in]
    exact setLIntegral_congr_fun hR fun x _ => by rw [ls_inner_mkPair hN]
  have hanti_add : ∀ x ∈ R,
      (1 / 2 : ℝ) * (|lsDot hN (ν x) w| + |lsDot hN (ν x) (-w)|) +
        (1 / 2 : ℝ) * (1 - |lastCoord hN (ν x)|) ≤ 1 := by
    intro x hx
    have hunit : ‖projHoriz hN (ν x)‖ ^ 2 + (lastCoord hN (ν x)) ^ 2 = 1 := by
      rw [← ls_norm_sq hN, hν_unit x hx]; norm_num
    have hle1 : |lastCoord hN (ν x)| ≤ 1 := by
      have h1 : |lastCoord hN (ν x)| ^ 2 ≤ 1 := by
        rw [sq_abs]; nlinarith [sq_nonneg ‖projHoriz hN (ν x)‖]
      nlinarith [abs_nonneg (lastCoord hN (ν x))]
    by_cases hge : (1 / 2 : ℝ) ≤ |lastCoord hN (ν x)|
    · have hhoriz : ‖projHoriz hN (ν x)‖ ≤ 1 := by
        have h1 : ‖projHoriz hN (ν x)‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (lastCoord hN (ν x))]
        nlinarith [norm_nonneg (projHoriz hN (ν x))]
      have hcs : |inner ℝ (projHoriz hN (ν x)) w| ≤ 1 / 4 := by
        calc |inner ℝ (projHoriz hN (ν x)) w|
            ≤ ‖projHoriz hN (ν x)‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (1 / 4) := mul_le_mul hhoriz hw_norm.le (norm_nonneg w) zero_le_one
          _ = 1 / 4 := one_mul _
      obtain ⟨heq, _, _⟩ :=
        lemma_4_4_antipodal_jacobian (projHoriz hN (ν x)) (lastCoord hN (ν x)) hunit w hw_norm
      have hmax : max |lastCoord hN (ν x)| |inner ℝ (projHoriz hN (ν x)) w| = |lastCoord hN (ν x)| :=
        max_eq_left (hcs.trans (by linarith))
      change (1 / 2 : ℝ) * (|inner ℝ (projHoriz hN (ν x)) w + lastCoord hN (ν x)| +
          |inner ℝ (projHoriz hN (ν x)) (-w) + lastCoord hN (ν x)|) +
          (1 / 2 : ℝ) * (1 - |lastCoord hN (ν x)|) ≤ 1
      rw [heq, hmax]
      linarith
    · have hanti := (hantipod x hx w hw_norm).1
      have hlt : |lastCoord hN (ν x)| < 1 / 2 := lt_of_not_ge hge
      simp only [hlt, ↓reduceIte] at hanti
      linarith [abs_nonneg (lastCoord hN (ν x))]
  have hR_bound :
      ENNReal.ofReal (1 / 2) * ((∫⁻ y, NK (w, y)) + (∫⁻ y, NK (-w, y))) +
      ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) ≤ μ R := by
    rw [harea_p, harea_m]
    have hdot_meas : ∀ w' : Euc (N - 1), Measurable (fun x => ENNReal.ofReal |lsDot hN (ν x) w'|) := by
      intro w'
      have hc : Continuous (fun v : Euc N => lsDot hN v w') :=
        ((ls_horiz_lip hN).continuous.inner continuous_const).add (ls_last_lip hN).continuous
      exact ENNReal.continuous_ofReal.measurable.comp (hc.abs.measurable.comp hmν)
    have hm_p := hdot_meas w
    have hm_m := hdot_meas (-w)
    have hm_pm : Measurable (fun x => ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal |lsDot hN (ν x) w| + ENNReal.ofReal |lsDot hN (ν x) (-w)|)) :=
      measurable_const.mul (hm_p.add hm_m)
    rw [← lintegral_add_left hm_p,
      ← lintegral_const_mul' (ENNReal.ofReal (1 / 2))
        (fun x => ENNReal.ofReal |lsDot hN (ν x) w| + ENNReal.ofReal |lsDot hN (ν x) (-w)|)
        ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal (1 / 2))
        (fun x => ENNReal.ofReal (1 - |lastCoord hN (ν x)|))
        ENNReal.ofReal_ne_top,
      ← lintegral_add_left (f := fun x => ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal |lsDot hN (ν x) w| + ENNReal.ofReal |lsDot hN (ν x) (-w)|)) hm_pm,
      ← setLIntegral_one]
    refine setLIntegral_mono' hR fun x hx => ?_
    have hle1 : |lastCoord hN (ν x)| ≤ 1 := by
      have hsq := ls_norm_sq hN (ν x); rw [hν_unit x hx] at hsq
      have h1 : |lastCoord hN (ν x)| ^ 2 ≤ 1 := by
        rw [sq_abs]; nlinarith [sq_nonneg ‖projHoriz hN (ν x)‖]
      nlinarith [abs_nonneg (lastCoord hN (ν x))]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hanti_add x hx)
  have hK_split : μ K = μ R + μ U := by rw [hK_eq, measure_union hRU_disj hU]
  have hvolD_ge : ENNReal.ofReal ((1 - 2 * ((N - 1 : ℕ) : ℝ) * σ) * unitBallVol (N - 1)) ≤ volume D := by
    rw [ls_ball_volume_ennreal hNm1 0 (by linarith)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hω_pos.le)
    have hb := ls_bernoulli (N - 1) (x := 2 * σ) (by linarith) (by linarith)
    linarith
  have hhalf_two : ∀ a : ℝ≥0∞, ENNReal.ofReal (1 / 2) * (a + a) = a := fun a => by
    have h2 : ENNReal.ofReal (1 / 2) * 2 = 1 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [← two_mul, ← mul_assoc, h2, one_mul]
  have hcomb : volume D +
      ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
      ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U ≤
      ENNReal.ofReal ((1 + η) * unitBallVol (N - 1) + σ) := by
    have hhalf_low : volume D + ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) ≤
        ENNReal.ofReal (1 / 2) * ((∫⁻ y, NK (w, y)) + (∫⁻ y, NK (-w, y))) + ENNReal.ofReal σ := by
      have hsum2 : (volume D + (∫⁻ y in D, (NK (w, y) - 1))) + (volume D + (∫⁻ y in D, (NK (-w, y) - 1))) ≤
          ((∫⁻ y, NK (w, y)) + ENNReal.ofReal σ) + ((∫⁻ y, NK (-w, y)) + ENNReal.ofReal σ) :=
        add_le_add hlow_p hlow_m
      have hmul := mul_le_mul_of_nonneg_left hsum2 (bot_le : 0 ≤ ENNReal.ofReal (1 / 2))
      calc volume D + ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1))
          ≤ volume D + ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
            ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (-w, y) - 1)) := le_add_right le_rfl
        _ = ENNReal.ofReal (1 / 2) *
            ((volume D + (∫⁻ y in D, (NK (w, y) - 1))) + (volume D + (∫⁻ y in D, (NK (-w, y) - 1)))) := by
            rw [show (volume D + (∫⁻ y in D, (NK (w, y) - 1))) + (volume D + (∫⁻ y in D, (NK (-w, y) - 1))) =
                (volume D + volume D) + ((∫⁻ y in D, (NK (w, y) - 1)) + (∫⁻ y in D, (NK (-w, y) - 1))) by ac_rfl,
              mul_add, hhalf_two (volume D), mul_add, add_assoc]
        _ ≤ ENNReal.ofReal (1 / 2) *
            (((∫⁻ y, NK (w, y)) + ENNReal.ofReal σ) + ((∫⁻ y, NK (-w, y)) + ENNReal.ofReal σ)) := hmul
        _ = ENNReal.ofReal (1 / 2) * ((∫⁻ y, NK (w, y)) + (∫⁻ y, NK (-w, y))) + ENNReal.ofReal σ := by
            rw [show ((∫⁻ y, NK (w, y)) + ENNReal.ofReal σ) + ((∫⁻ y, NK (-w, y)) + ENNReal.ofReal σ) =
                ((∫⁻ y, NK (w, y)) + (∫⁻ y, NK (-w, y))) + (ENNReal.ofReal σ + ENNReal.ofReal σ) by ac_rfl,
              mul_add, hhalf_two (ENNReal.ofReal σ)]
    calc volume D + ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
          ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U
        ≤ (ENNReal.ofReal (1 / 2) * ((∫⁻ y, NK (w, y)) + (∫⁻ y, NK (-w, y))) + ENNReal.ofReal σ) +
          ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U :=
          add_le_add (add_le_add hhalf_low le_rfl) le_rfl
      _ = (ENNReal.ofReal (1 / 2) * ((∫⁻ y, NK (w, y)) + (∫⁻ y, NK (-w, y))) +
          ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ)) +
          μ U + ENNReal.ofReal σ := by ac_rfl
      _ ≤ μ R + μ U + ENNReal.ofReal σ := add_le_add (add_le_add hR_bound le_rfl) le_rfl
      _ = μ K + ENNReal.ofReal σ := by rw [hK_split]
      _ ≤ ENNReal.ofReal ((1 + η) * unitBallVol (N - 1)) + ENNReal.ofReal σ :=
          add_le_add hKarea le_rfl
      _ = ENNReal.ofReal ((1 + η) * unitBallVol (N - 1) + σ) := by
          rw [← ENNReal.ofReal_add (by positivity) hσ.le]
  let base : ℝ := max 0 ((1 - 2 * ((N - 1 : ℕ) : ℝ) * σ) * unitBallVol (N - 1))
  have hbase_le_D : ENNReal.ofReal base ≤ volume D := by
    unfold base
    rcases le_total 0 ((1 - 2 * ((N - 1 : ℕ) : ℝ) * σ) * unitBallVol (N - 1)) with h | h
    · rw [max_eq_right h]; exact hvolD_ge
    · rw [max_eq_left h, ENNReal.ofReal_zero]; exact bot_le
  have hrem : ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
      ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U ≤
      ENNReal.ofReal (γ / 2) := by
    have hdiff_le : (1 + η) * unitBallVol (N - 1) + σ ≤ base + γ / 2 := by
      have h1 : (1 - 2 * ((N - 1 : ℕ) : ℝ) * σ) * unitBallVol (N - 1) ≤ base := le_max_right _ _
      have h2 : η * unitBallVol (N - 1) ≤ σ * unitBallVol (N - 1) :=
        mul_le_mul_of_nonneg_right hησ hω_pos.le
      dsimp only [γ]; linarith
    have hsum_le : ENNReal.ofReal base +
        (ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
        ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U) ≤
        ENNReal.ofReal base + ENNReal.ofReal (γ / 2) := by
      rw [← ENNReal.ofReal_add (le_max_left _ _) (by positivity)]
      calc ENNReal.ofReal base +
            (ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
            ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U)
          = ENNReal.ofReal base + ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
            ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U := by ac_rfl
        _ ≤ volume D + ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) +
            ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) + μ U :=
            add_le_add (add_le_add (add_le_add hbase_le_D le_rfl) le_rfl) le_rfl
        _ ≤ ENNReal.ofReal ((1 + η) * unitBallVol (N - 1) + σ) := hcomb
        _ ≤ ENNReal.ofReal (base + γ / 2) := ENNReal.ofReal_le_ofReal hdiff_le
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum_le
  have hmul2 : ∀ a : ℝ≥0∞, ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * a) = a := fun a => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · calc μ U ≤ ENNReal.ofReal (γ / 2) := (le_add_left le_rfl).trans hrem
      _ ≤ ENNReal.ofReal γ := ENNReal.ofReal_le_ofReal (by linarith)
  · have hhalf : ENNReal.ofReal (1 / 2) * (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) ≤
        ENNReal.ofReal (γ / 2) :=
      ((le_add_left le_rfl).trans (le_add_right le_rfl)).trans hrem
    calc (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ)
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) *
            (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ)) := (hmul2 _).symm
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (γ / 2) := mul_le_mul_of_nonneg_left hhalf bot_le
      _ ≤ ENNReal.ofReal (2 * γ) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hhalf : ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1)) ≤ ENNReal.ofReal (γ / 2) :=
      ((le_add_right le_rfl).trans (le_add_right le_rfl)).trans hrem
    calc (∫⁻ y in D, (NK (w, y) - 1))
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * (∫⁻ y in D, (NK (w, y) - 1))) := (hmul2 _).symm
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (γ / 2) := mul_le_mul_of_nonneg_left hhalf bot_le
      _ = ENNReal.ofReal γ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

private lemma ls_vol_inter_eq_setLIntegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} {W : Set β} (hW : MeasurableSet W)
    {Bad : Set (α × β)} (hBad : MeasurableSet Bad) (p : α) :
    μ {w ∈ W | (p, w) ∈ Bad} = ∫⁻ w in W, Bad.indicator (fun _ => (1 : ℝ≥0∞)) (p, w) ∂μ := by
  have hm : MeasurableSet {w : β | (p, w) ∈ Bad} :=
    hBad.preimage (measurable_const.prodMk measurable_id)
  have hmi : MeasurableSet {w ∈ W | (p, w) ∈ Bad} := hW.inter hm
  rw [← lintegral_indicator_one hmi, ← lintegral_indicator hW]
  refine lintegral_congr fun w => ?_
  by_cases h1 : (p, w) ∈ Bad <;> by_cases h2 : w ∈ W
  · rw [Set.indicator_of_mem (show w ∈ {w ∈ W | (p, w) ∈ Bad} from ⟨h2, h1⟩),
      Set.indicator_of_mem h2, Set.indicator_of_mem h1]; rfl
  · rw [Set.indicator_of_notMem (fun (h : w ∈ W ∧ (p, w) ∈ Bad) => h2 h.1),
      Set.indicator_of_notMem h2]
  · rw [Set.indicator_of_notMem (fun (h : w ∈ W ∧ (p, w) ∈ Bad) => h1 h.2),
      Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
  · rw [Set.indicator_of_notMem (fun (h : w ∈ W ∧ (p, w) ∈ Bad) => h2 h.1),
      Set.indicator_of_notMem h2]

private lemma ls_vol_inter_left_eq_setLIntegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {B₀ : Set α} (hB₀ : MeasurableSet B₀)
    {Bad : Set (α × β)} (hBad : MeasurableSet Bad) (w : β) :
    μ {x ∈ B₀ | (x, w) ∈ Bad} = ∫⁻ x in B₀, Bad.indicator (fun _ => (1 : ℝ≥0∞)) (x, w) ∂μ := by
  have hm : MeasurableSet {x : α | (x, w) ∈ Bad} :=
    hBad.preimage (measurable_id.prodMk measurable_const)
  have hmi : MeasurableSet {x ∈ B₀ | (x, w) ∈ Bad} := hB₀.inter hm
  rw [← lintegral_indicator_one hmi, ← lintegral_indicator hB₀]
  refine lintegral_congr fun x => ?_
  by_cases h1 : (x, w) ∈ Bad <;> by_cases h2 : x ∈ B₀
  · rw [Set.indicator_of_mem (show x ∈ {x ∈ B₀ | (x, w) ∈ Bad} from ⟨h2, h1⟩),
      Set.indicator_of_mem h2, Set.indicator_of_mem h1]; rfl
  · rw [Set.indicator_of_notMem (fun (h : x ∈ B₀ ∧ (x, w) ∈ Bad) => h2 h.1),
      Set.indicator_of_notMem h2]
  · rw [Set.indicator_of_notMem (fun (h : x ∈ B₀ ∧ (x, w) ∈ Bad) => h1 h.2),
      Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
  · rw [Set.indicator_of_notMem (fun (h : x ∈ B₀ ∧ (x, w) ∈ Bad) => h2 h.1),
      Set.indicator_of_notMem h2]

private lemma ls_step3_fubini_markov {N : ℕ}
    {K₀ : Set (Euc N)} (hK₀_fin : hausdorffEuc (N - 1) K₀ < ⊤)
    {wStar : Euc (N - 1)} {ρ₀ θ₀ σ C_sl : ℝ} (hρ₀ : 0 < ρ₀) (hθ₀ : 0 < θ₀) (hσ : 0 < σ) (_hCsl : 0 ≤ C_sl)
    {Bad : Set (Euc N × Euc (N - 1))} (hBad : MeasurableSet Bad)
    (hslice_bd : ∀ᵐ w ∂(volume.restrict (Metric.ball wStar ρ₀)),
      hausdorffEuc (N - 1) {p ∈ K₀ | (p, w) ∈ Bad} ≤ ENNReal.ofReal (C_sl * σ)) :
    let W := Metric.ball wStar ρ₀
    hausdorffEuc (N - 1) {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad}} ≤
      ENNReal.ofReal ((C_sl / θ₀) * σ) := by
  intro W
  let μ : Measure (Euc N) := hausdorffEuc (N - 1)
  let μ₀ : Measure (Euc N) := μ.restrict K₀
  have : IsFiniteMeasure μ₀ := ⟨by rw [Measure.restrict_apply_univ]; exact hK₀_fin⟩
  have h1 : ∀ p : Euc N, volume {w ∈ W | (p, w) ∈ Bad} =
      ∫⁻ w in W, Bad.indicator (fun _ => (1 : ℝ≥0∞)) (p, w) := fun p =>
    ls_vol_inter_eq_setLIntegral isOpen_ball.measurableSet hBad p
  have h2 : ∀ w : Euc (N - 1), μ {p ∈ K₀ | (p, w) ∈ Bad} =
      ∫⁻ p : Euc N, Bad.indicator (fun _ => (1 : ℝ≥0∞)) (p, w) ∂μ₀ := by
    intro w
    have hm : MeasurableSet {p : Euc N | (p, w) ∈ Bad} :=
      hBad.preimage (measurable_id.prodMk measurable_const)
    have hset : μ {p ∈ K₀ | (p, w) ∈ Bad} = μ₀ {p | (p, w) ∈ Bad} := by
      rw [Measure.restrict_apply hm, inter_comm]; rfl
    rw [hset, ← lintegral_indicator_one hm]
    refine lintegral_congr fun p => ?_
    by_cases hp : (p, w) ∈ Bad <;> simp [hp]
  have hton : (∫⁻ p : Euc N, volume {w ∈ W | (p, w) ∈ Bad} ∂μ₀) =
      ∫⁻ w in W, μ {p ∈ K₀ | (p, w) ∈ Bad} := by
    simp_rw [h1, h2]
    have hprod_eq := lintegral_prod_symm' (μ := μ₀) (ν := volume.restrict W)
      (Bad.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hBad)
    rw [lintegral_prod _ (measurable_const.indicator hBad).aemeasurable] at hprod_eq
    exact hprod_eq
  have hint_le : (∫⁻ p : Euc N, volume {w ∈ W | (p, w) ∈ Bad} ∂μ₀) ≤
      ENNReal.ofReal (C_sl * σ) * volume W := by
    rw [hton]
    calc (∫⁻ w in W, μ {p ∈ K₀ | (p, w) ∈ Bad})
        ≤ ∫⁻ _ in W, ENNReal.ofReal (C_sl * σ) := lintegral_mono_ae hslice_bd
      _ = ENNReal.ofReal (C_sl * σ) * volume W := setLIntegral_const _ _
  have hfun_meas : Measurable (fun p : Euc N => volume {w ∈ W | (p, w) ∈ Bad}) := by
    have heq : (fun p : Euc N => volume {w ∈ W | (p, w) ∈ Bad}) =
        fun p => ∫⁻ w in W, Bad.indicator (fun _ => (1 : ℝ≥0∞)) (p, w) := funext h1
    rw [heq]
    exact (measurable_const.indicator hBad).lintegral_prod_right'
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ₀) hfun_meas (ENNReal.ofReal θ₀ * volume W)
  have hμ₀_eq : μ₀ {p | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad}} =
      μ {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad}} := by
    have hm : MeasurableSet {p | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad}} :=
      measurableSet_le measurable_const hfun_meas
    rw [Measure.restrict_apply hm, inter_comm]; rfl
  rw [hμ₀_eq] at hmarkov
  have hvolW_pos : 0 < volume W := Metric.measure_ball_pos volume wStar hρ₀
  have hvolW_fin : volume W ≠ ⊤ := ls_ball_finite wStar ρ₀
  have hfac_ne0 : ENNReal.ofReal θ₀ * volume W ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hθ₀).ne' hvolW_pos.ne'
  have hfac_top : ENNReal.ofReal θ₀ * volume W ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolW_fin
  have hmul : (ENNReal.ofReal θ₀ * volume W) *
      μ {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad}} ≤
      (ENNReal.ofReal θ₀ * volume W) * ENNReal.ofReal ((C_sl / θ₀) * σ) := by
    calc _ ≤ ∫⁻ p, volume {w ∈ W | (p, w) ∈ Bad} ∂μ₀ := hmarkov
      _ ≤ ENNReal.ofReal (C_sl * σ) * volume W := hint_le
      _ = (ENNReal.ofReal θ₀ * volume W) * ENNReal.ofReal ((C_sl / θ₀) * σ) := by
          rw [mul_comm (ENNReal.ofReal θ₀) (volume W), mul_assoc,
            ← ENNReal.ofReal_mul hθ₀.le, mul_comm (volume W)]
          congr 2
          field_simp [hθ₀.ne']
  exact (ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_top).mp hmul

private lemma ls_step4_meeting {N : ℕ} (hN : 2 ≤ N)
    {K : Set (Euc N)} {B : Set (Euc (N - 1) × Euc (N - 1))}
    {wStar : Euc (N - 1)} {σ ε θ₀ lam : ℝ}
    (_hσ : 0 < σ) (hσ_lt : σ < 1 / 16) (hε : 0 < ε) (hεσ : ε < σ / 4)
    (hθ₀ : 0 < θ₀) (hlam : 0 < lam)
    (hθ_3 : 3 * θ₀ ≤ 1 / 100)
    (hθ_ray : 2 * θ₀ * (((8 : ℝ) ^ N * unitBallVol (N - 1)) / (unitBallVol N * (1 / 200 : ℝ))) ≤ 1 / 100)
    (hlam_bd : lam = 1 / (100 * (4 * (16 / (1 / 200 : ℝ)) ^ (N - 1) * unitBallVol (N - 1) / unitBallVol N)))
    (hK : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hflat : ∀ x ∈ K, |lastCoord hN x| ≤ ε)
    (hK_fin : hausdorffEuc (N - 1) K < ⊤)
    (hB_meas : MeasurableSet B)
    (hwStar_norm : ‖wStar‖ ≤ 1 / 5)
    (hW_sub_14 : Metric.ball wStar (1 / 200 : ℝ) ⊆ Metric.ball (0 : Euc (N - 1)) (1 / 4))
    {p₁ p₂ : Euc N} (hp₁K : p₁ ∈ K) (hp₂K : p₂ ∈ K)
    (hp₁_half : ‖lsProj hN wStar p₁‖ ≤ 1 / 2) (hp₂_half : ‖lsProj hN wStar p₂‖ ≤ 1 / 2)
    (hzlt : lastCoord hN p₂ < lastCoord hN p₁)
    (hslope : 800 * dist (lsProj hN wStar p₁) (lsProj hN wStar p₂) < lastCoord hN p₁ - lastCoord hN p₂)
    (hp₁_b1 : volume {w ∈ Metric.ball wStar (1 / 200 : ℝ) |
      (2 : ℝ≥0∞) ≤ lsCountK hN K (w, lsProj hN w p₁)} <
      ENNReal.ofReal θ₀ * volume (Metric.ball wStar (1 / 200 : ℝ)))
    (hp₁_b2 : volume {w ∈ Metric.ball wStar (1 / 200 : ℝ) |
      lsCountK hN K (w, lsProj hN w p₁) = 1 ∧
      ENNReal.ofReal lam < lsMaxFn (fun z => (Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ)).indicator
        (fun y => lsCountK hN K (w, y) - 1) z) (lsProj hN w p₁)} <
      ENNReal.ofReal θ₀ * volume (Metric.ball wStar (1 / 200 : ℝ)))
    (hp₁_b3 : volume {w ∈ Metric.ball wStar (1 / 200 : ℝ) |
      lsCountK hN K (w, lsProj hN w p₁) = 1 ∧
      ((w, lsProj hN w p₁) ∈ B ∨
      ENNReal.ofReal lam < lsMaxFn (fun z => B.indicator (fun _ => (1 : ℝ≥0∞)) (w, z)) (lsProj hN w p₁))} <
      ENNReal.ofReal θ₀ * volume (Metric.ball wStar (1 / 200 : ℝ)))
    (hp₂_b1 : volume {w ∈ Metric.ball wStar (1 / 200 : ℝ) |
      (2 : ℝ≥0∞) ≤ lsCountK hN K (w, lsProj hN w p₂)} <
      ENNReal.ofReal θ₀ * volume (Metric.ball wStar (1 / 200 : ℝ)))
    (hp₂_b3 : volume {w ∈ Metric.ball wStar (1 / 200 : ℝ) |
      lsCountK hN K (w, lsProj hN w p₂) = 1 ∧
      ((w, lsProj hN w p₂) ∈ B ∨
      ENNReal.ofReal lam < lsMaxFn (fun z => B.indicator (fun _ => (1 : ℝ≥0∞)) (w, z)) (lsProj hN w p₂))} <
      ENNReal.ofReal θ₀ * volume (Metric.ball wStar (1 / 200 : ℝ))) :
    lsMeeting hN K B σ wStar := by
  have hNm1 : 1 ≤ N - 1 := by omega
  have hω_pos : 0 < unitBallVol (N - 1) := unitBallVol_pos (N - 1)
  have hωN_pos : 0 < unitBallVol N := unitBallVol_pos N
  let ρ₀ : ℝ := 1 / 200
  have hρ₀ : 0 < ρ₀ := by norm_num [ρ₀]
  let W : Set (Euc (N - 1)) := Metric.ball wStar ρ₀
  let D : Set (Euc (N - 1)) := Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ)
  let NK := lsCountK hN K
  have hNK_meas : Measurable NK := ls_countK_measurable hN hK
  let gw : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => D.indicator (fun y => NK (p.1, y) - 1) p.2
  let bw : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => B.indicator (fun _ => (1 : ℝ≥0∞)) p
  have hgw_meas : Measurable gw := by
    have hcond : MeasurableSet {p : Euc (N - 1) × Euc (N - 1) | p.2 ∈ D} :=
      isOpen_ball.measurableSet.preimage measurable_snd
    have heq : gw = fun p => if p.2 ∈ D then NK p - 1 else 0 := by
      funext ⟨w, y⟩; by_cases hy : y ∈ D <;> simp [gw, hy]
    rw [heq]
    exact Measurable.ite hcond (hNK_meas.sub measurable_const) measurable_const
  have hbw_meas : Measurable bw := measurable_const.indicator hB_meas
  let M_g : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => lsMaxFn (fun z => gw (p.1, z)) p.2
  let M_b : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => lsMaxFn (fun z => bw (p.1, z)) p.2
  have hMg_meas : Measurable M_g := ls_maxFn_joint_measurable hgw_meas
  have hMb_meas : Measurable M_b := ls_maxFn_joint_measurable hbw_meas
  have hproj_joint : Measurable (fun q : Euc N × Euc (N - 1) => (q.2, lsProj hN q.2 q.1)) := by
    have hc : Continuous (fun q : Euc N × Euc (N - 1) => lsProj hN q.2 q.1) :=
      ((ls_horiz_lip hN).continuous.comp continuous_fst).sub
        (((ls_last_lip hN).continuous.comp continuous_fst).smul continuous_snd)
    exact measurable_snd.prodMk hc.measurable
  let h : ℝ := lastCoord hN p₁ - lastCoord hN p₂
  have hh : 0 < h := sub_pos.mpr hzlt
  have hzp₁ : |lastCoord hN p₁| ≤ ε := hflat p₁ hp₁K
  have hzp₂ : |lastCoord hN p₂| ≤ ε := hflat p₂ hp₂K
  have hh_le : h ≤ 2 * ε := by
    have := (abs_le.mp hzp₁).2; have := (abs_le.mp hzp₂).1; dsimp only [h]; linarith
  have hh_half : h ≤ 1 / 2 := by linarith
  have hproj_dist : ‖lsProj hN wStar p₁ - lsProj hN wStar p₂‖ < (ρ₀ / 4) * h := by
    rw [← dist_eq_norm]; dsimp only [ρ₀, h] at hslope ⊢; linarith
  let qStar : Euc N := (1 / 2 : ℝ) • (p₁ + p₂)
  let r : ℝ := (ρ₀ / 8) * h
  have hr : 0 < r := by positivity
  let B₀ : Set (Euc N) := Metric.ball qStar r
  have hB₀_sub : B₀ ⊆ Metric.ball (0 : Euc N) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hp_norm : ∀ p' : Euc N, p' ∈ K → ‖lsProj hN wStar p'‖ ≤ 1 / 2 → ‖p'‖ < 3 / 4 := by
      intro p' hp'K h1
      have h2 : |lastCoord hN p'| ≤ ε := hflat p' hp'K
      have h3 : ‖projHoriz hN p'‖ ≤ ‖lsProj hN wStar p'‖ + |lastCoord hN p'| * ‖wStar‖ := by
        have he : projHoriz hN p' = lsProj hN wStar p' + lastCoord hN p' • wStar := by
          unfold lsProj; abel
        rw [he]
        calc ‖lsProj hN wStar p' + lastCoord hN p' • wStar‖
            ≤ ‖lsProj hN wStar p'‖ + ‖lastCoord hN p' • wStar‖ := norm_add_le _ _
          _ = ‖lsProj hN wStar p'‖ + |lastCoord hN p'| * ‖wStar‖ := by
              rw [norm_smul, Real.norm_eq_abs]
      have h4 : ‖p'‖ ≤ ‖projHoriz hN p'‖ + |lastCoord hN p'| := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [ls_norm_sq hN p']
        nlinarith [mul_nonneg (norm_nonneg (projHoriz hN p')) (abs_nonneg (lastCoord hN p')),
          sq_abs (lastCoord hN p')]
      have h5 : |lastCoord hN p'| * ‖wStar‖ ≤ ε * (1 / 5) :=
        mul_le_mul h2 hwStar_norm (norm_nonneg wStar) hε.le
      linarith
    have hqStar_norm : ‖qStar‖ < 3 / 4 := by
      dsimp only [qStar]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le p₁ p₂, hp_norm p₁ hp₁K hp₁_half, hp_norm p₂ hp₂K hp₂_half]
    have hx_dist : ‖x - qStar‖ < r := by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hx
    have htri : ‖x‖ ≤ ‖x - qStar‖ + ‖qStar‖ := by simpa using norm_add_le (x - qStar) qStar
    dsimp only [r, ρ₀] at hx_dist
    linarith
  have hqH : projHoriz hN qStar = (1 / 2 : ℝ) • (projHoriz hN p₁ + projHoriz hN p₂) := by
    ext i
    change (1 / 2 : ℝ) * (p₁ ⟨i.val, by omega⟩ + p₂ ⟨i.val, by omega⟩) =
      (1 / 2 : ℝ) * (p₁ ⟨i.val, by omega⟩ + p₂ ⟨i.val, by omega⟩)
    rfl
  have hqZ : lastCoord hN qStar = (1 / 2 : ℝ) * (lastCoord hN p₁ + lastCoord hN p₂) := rfl
  have hB₀_z : ∀ x ∈ B₀, |lastCoord hN x| ≤ σ / 2 := by
    intro x hx
    have hz_diff : |lastCoord hN x - lastCoord hN qStar| < r := by
      have h1 : |lastCoord hN x - lastCoord hN qStar| ≤ ‖x - qStar‖ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using (ls_last_lip hN).dist_le_mul x qStar
      exact h1.trans_lt (by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hx)
    have h1 := abs_le.mp hzp₁; have h2 := abs_le.mp hzp₂; have h3 := abs_lt.mp hz_diff
    rw [hqZ] at h3
    dsimp only [r, ρ₀] at h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB₀_t1 : ∀ x ∈ B₀, (3 / 8) * h ≤ lastCoord hN p₁ - lastCoord hN x ∧
      lastCoord hN p₁ - lastCoord hN x ≤ (5 / 8) * h := by
    intro x hx
    have hz_diff : |lastCoord hN x - lastCoord hN qStar| < r := by
      have h1 : |lastCoord hN x - lastCoord hN qStar| ≤ ‖x - qStar‖ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using (ls_last_lip hN).dist_le_mul x qStar
      exact h1.trans_lt (by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hx)
    have h3 := abs_lt.mp hz_diff
    rw [hqZ] at h3
    dsimp only [r, ρ₀, h] at h3 ⊢
    exact ⟨by linarith, by linarith⟩
  have hB₀_t2 : ∀ x ∈ B₀, (3 / 8) * h ≤ lastCoord hN x - lastCoord hN p₂ ∧
      lastCoord hN x - lastCoord hN p₂ ≤ (5 / 8) * h := by
    intro x hx
    have hz_diff : |lastCoord hN x - lastCoord hN qStar| < r := by
      have h1 : |lastCoord hN x - lastCoord hN qStar| ≤ ‖x - qStar‖ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using (ls_last_lip hN).dist_le_mul x qStar
      exact h1.trans_lt (by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hx)
    have h3 := abs_lt.mp hz_diff
    rw [hqZ] at h3
    dsimp only [r, ρ₀, h] at h3 ⊢
    exact ⟨by linarith, by linarith⟩
  have hnum1_lt : ∀ x ∈ B₀,
      ‖projHoriz hN p₁ - projHoriz hN x - (lastCoord hN p₁ - lastCoord hN x) • wStar‖ <
        (11 / 40) * ρ₀ * h := by
    intro x hx
    have hnum : projHoriz hN p₁ - projHoriz hN x - (lastCoord hN p₁ - lastCoord hN x) • wStar =
        (1 / 2 : ℝ) • (lsProj hN wStar p₁ - lsProj hN wStar p₂) +
        (projHoriz hN qStar - projHoriz hN x) - (lastCoord hN qStar - lastCoord hN x) • wStar := by
      unfold lsProj; rw [hqH, hqZ]; ext i; simp; ring
    rw [hnum]
    have h1 := norm_sub_le ((1 / 2 : ℝ) • (lsProj hN wStar p₁ - lsProj hN wStar p₂) +
      (projHoriz hN qStar - projHoriz hN x)) ((lastCoord hN qStar - lastCoord hN x) • wStar)
    have h2 := norm_add_le ((1 / 2 : ℝ) • (lsProj hN wStar p₁ - lsProj hN wStar p₂))
      (projHoriz hN qStar - projHoriz hN x)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h3 : ‖projHoriz hN qStar - projHoriz hN x‖ < r := by
      have := (ls_horiz_lip hN).dist_le_mul qStar x
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at this
      have hx' : ‖qStar - x‖ < r := by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hx
      linarith
    have h4 : |lastCoord hN qStar - lastCoord hN x| < r := by
      have := (ls_last_lip hN).dist_le_mul qStar x
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] at this
      have hx' : ‖qStar - x‖ < r := by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hx
      linarith
    have h5 : |lastCoord hN qStar - lastCoord hN x| * ‖wStar‖ ≤ r * (1 / 5) :=
      mul_le_mul h4.le hwStar_norm (norm_nonneg wStar) hr.le
    dsimp only [r] at h3 h5
    linarith
  let w₁ : Euc N → Euc (N - 1) := fun x =>
    (lastCoord hN p₁ - lastCoord hN x)⁻¹ • (projHoriz hN p₁ - projHoriz hN x)
  let w₂ : Euc N → Euc (N - 1) := fun x =>
    (lastCoord hN x - lastCoord hN p₂)⁻¹ • (projHoriz hN x - projHoriz hN p₂)
  have hw₁_in : ∀ x ∈ B₀, w₁ x ∈ W := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have ht := (hB₀_t1 x hx).1
    have ht_pos : 0 < lastCoord hN p₁ - lastCoord hN x := by linarith
    have heq : w₁ x - wStar = (lastCoord hN p₁ - lastCoord hN x)⁻¹ •
        (projHoriz hN p₁ - projHoriz hN x - (lastCoord hN p₁ - lastCoord hN x) • wStar) := by
      dsimp only [w₁]
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hmul : (lastCoord hN p₁ - lastCoord hN x)⁻¹ *
        ‖projHoriz hN p₁ - projHoriz hN x - (lastCoord hN p₁ - lastCoord hN x) • wStar‖ <
        ((3 / 8) * h)⁻¹ * ((11 / 40) * ρ₀ * h) := by
      calc _ ≤ ((3 / 8) * h)⁻¹ *
            ‖projHoriz hN p₁ - projHoriz hN x - (lastCoord hN p₁ - lastCoord hN x) • wStar‖ :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ht) (norm_nonneg _)
        _ < ((3 / 8) * h)⁻¹ * ((11 / 40) * ρ₀ * h) :=
            mul_lt_mul_of_pos_left (hnum1_lt x hx) (by positivity)
    have h11 : ((3 / 8) * h)⁻¹ * ((11 / 40) * ρ₀ * h) = (11 / 15) * ρ₀ := by
      field_simp [hh.ne']; ring
    linarith
  have hw₂_in : ∀ x ∈ B₀, w₂ x ∈ W := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have ht := (hB₀_t2 x hx).1
    have ht_pos : 0 < lastCoord hN x - lastCoord hN p₂ := by linarith
    have hnum2_lt : ‖projHoriz hN x - projHoriz hN p₂ - (lastCoord hN x - lastCoord hN p₂) • wStar‖ <
        (11 / 40) * ρ₀ * h := by
      have hnum : projHoriz hN x - projHoriz hN p₂ - (lastCoord hN x - lastCoord hN p₂) • wStar =
          (1 / 2 : ℝ) • (lsProj hN wStar p₁ - lsProj hN wStar p₂) +
          (projHoriz hN x - projHoriz hN qStar) - (lastCoord hN x - lastCoord hN qStar) • wStar := by
        unfold lsProj; rw [hqH, hqZ]; ext i; simp; ring
      rw [hnum]
      have h1 := norm_sub_le ((1 / 2 : ℝ) • (lsProj hN wStar p₁ - lsProj hN wStar p₂) +
        (projHoriz hN x - projHoriz hN qStar)) ((lastCoord hN x - lastCoord hN qStar) • wStar)
      have h2 := norm_add_le ((1 / 2 : ℝ) • (lsProj hN wStar p₁ - lsProj hN wStar p₂))
        (projHoriz hN x - projHoriz hN qStar)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h3 : ‖projHoriz hN x - projHoriz hN qStar‖ < r := by
        have := (ls_horiz_lip hN).dist_le_mul x qStar
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at this
        have hx' : ‖x - qStar‖ < r := by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hx
        linarith
      have h4 : |lastCoord hN x - lastCoord hN qStar| < r := by
        have := (ls_last_lip hN).dist_le_mul x qStar
        rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] at this
        have hx' : ‖x - qStar‖ < r := by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hx
        linarith
      have h5 : |lastCoord hN x - lastCoord hN qStar| * ‖wStar‖ ≤ r * (1 / 5) :=
        mul_le_mul h4.le hwStar_norm (norm_nonneg wStar) hr.le
      dsimp only [r] at h3 h5; linarith
    have heq : w₂ x - wStar = (lastCoord hN x - lastCoord hN p₂)⁻¹ •
        (projHoriz hN x - projHoriz hN p₂ - (lastCoord hN x - lastCoord hN p₂) • wStar) := by
      dsimp only [w₂]
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hmul : (lastCoord hN x - lastCoord hN p₂)⁻¹ *
        ‖projHoriz hN x - projHoriz hN p₂ - (lastCoord hN x - lastCoord hN p₂) • wStar‖ <
        ((3 / 8) * h)⁻¹ * ((11 / 40) * ρ₀ * h) := by
      calc _ ≤ ((3 / 8) * h)⁻¹ *
            ‖projHoriz hN x - projHoriz hN p₂ - (lastCoord hN x - lastCoord hN p₂) • wStar‖ :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ht) (norm_nonneg _)
        _ < ((3 / 8) * h)⁻¹ * ((11 / 40) * ρ₀ * h) :=
            mul_lt_mul_of_pos_left hnum2_lt (by positivity)
    have h11 : ((3 / 8) * h)⁻¹ * ((11 / 40) * ρ₀ * h) = (11 / 15) * ρ₀ := by
      field_simp [hh.ne']; ring
    linarith
  -- Bad ray sets `A₁, A₂ ⊆ W`.
  let P1_b1 : Set (Euc (N - 1)) := {w ∈ W | (2 : ℝ≥0∞) ≤ NK (w, lsProj hN w p₁)}
  let P1_b2 : Set (Euc (N - 1)) := {w ∈ W | NK (w, lsProj hN w p₁) = 1 ∧ ENNReal.ofReal lam < M_g (w, lsProj hN w p₁)}
  let P1_b3 : Set (Euc (N - 1)) := {w ∈ W | NK (w, lsProj hN w p₁) = 1 ∧
    ((w, lsProj hN w p₁) ∈ B ∨ ENNReal.ofReal lam < M_b (w, lsProj hN w p₁))}
  let P2_b1 : Set (Euc (N - 1)) := {w ∈ W | (2 : ℝ≥0∞) ≤ NK (w, lsProj hN w p₂)}
  let P2_b3 : Set (Euc (N - 1)) := {w ∈ W | NK (w, lsProj hN w p₂) = 1 ∧
    ((w, lsProj hN w p₂) ∈ B ∨ ENNReal.ofReal lam < M_b (w, lsProj hN w p₂))}
  have hmeas_w : ∀ p' : Euc N, Measurable (fun w : Euc (N - 1) => (w, lsProj hN w p')) :=
    fun p' => hproj_joint.comp (measurable_const.prodMk measurable_id)
  have hP1_b1_m : MeasurableSet P1_b1 :=
    isOpen_ball.measurableSet.inter (measurableSet_le measurable_const (hNK_meas.comp (hmeas_w p₁)))
  have hP1_b2_m : MeasurableSet P1_b2 :=
    isOpen_ball.measurableSet.inter ((measurableSet_eq_fun (hNK_meas.comp (hmeas_w p₁)) measurable_const).inter
      (measurableSet_lt measurable_const (hMg_meas.comp (hmeas_w p₁))))
  have hP1_b3_m : MeasurableSet P1_b3 :=
    isOpen_ball.measurableSet.inter ((measurableSet_eq_fun (hNK_meas.comp (hmeas_w p₁)) measurable_const).inter
      ((hB_meas.preimage (hmeas_w p₁)).union (measurableSet_lt measurable_const (hMb_meas.comp (hmeas_w p₁)))))
  have hP2_b1_m : MeasurableSet P2_b1 :=
    isOpen_ball.measurableSet.inter (measurableSet_le measurable_const (hNK_meas.comp (hmeas_w p₂)))
  have hP2_b3_m : MeasurableSet P2_b3 :=
    isOpen_ball.measurableSet.inter ((measurableSet_eq_fun (hNK_meas.comp (hmeas_w p₂)) measurable_const).inter
      ((hB_meas.preimage (hmeas_w p₂)).union (measurableSet_lt measurable_const (hMb_meas.comp (hmeas_w p₂)))))
  let A₁ : Set (Euc (N - 1)) := P1_b1 ∪ P1_b3
  let A₂ : Set (Euc (N - 1)) := P2_b1 ∪ P2_b3
  have hvolW : volume W = ENNReal.ofReal (ρ₀ ^ (N - 1) * unitBallVol (N - 1)) :=
    ls_ball_volume_ennreal hNm1 wStar hρ₀
  have hvolB₀ : volume B₀ = ENNReal.ofReal (r ^ N * unitBallVol N) :=
    ls_ball_volume_ennreal (by omega : 1 ≤ N) qStar hr
  have hray_scale : ENNReal.ofReal (h ^ N) * (ENNReal.ofReal (2 * θ₀) * volume W) ≤
      ENNReal.ofReal (1 / 100) * volume B₀ := by
    rw [hvolW, hvolB₀, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    let C_ray : ℝ := ((8 : ℝ) ^ N * unitBallVol (N - 1)) / (unitBallVol N * ρ₀)
    have hid : h ^ N * (2 * θ₀) * (ρ₀ ^ (N - 1) * unitBallVol (N - 1)) =
        (2 * θ₀ * C_ray) * (r ^ N * unitBallVol N) := by
      have hpow : ρ₀ * ρ₀ ^ (N - 1) = ρ₀ ^ N := by
        cases N with | zero => omega | succ n => simp [pow_succ']
      have h8 : (8 : ℝ) ^ N ≠ 0 := by positivity
      have hrN : r ^ N = ρ₀ ^ N / (8 : ℝ) ^ N * h ^ N := by
        dsimp only [r]; rw [mul_pow, div_pow]
      rw [hrN]
      dsimp only [C_ray]
      rw [← hpow]
      field_simp [hωN_pos.ne', hρ₀.ne', h8]
    rw [hid]
    exact mul_le_mul_of_nonneg_right hθ_ray (by positivity)
  have hbad_ray1 : volume {x ∈ B₀ | w₁ x ∈ A₁} ≤ ENNReal.ofReal (1 / 100) * volume B₀ := by
    have hA₁_vol : volume A₁ ≤ ENNReal.ofReal (2 * θ₀) * volume W := by
      calc volume A₁ ≤ volume P1_b1 + volume P1_b3 := measure_union_le _ _
        _ ≤ ENNReal.ofReal θ₀ * volume W + ENNReal.ofReal θ₀ * volume W :=
            add_le_add hp₁_b1.le hp₁_b3.le
        _ = ENNReal.ofReal (2 * θ₀) * volume W := by
            rw [← add_mul, ← ENNReal.ofReal_add hθ₀.le hθ₀.le]; congr 2; ring
    exact (ls_cone_ray_volume_down hN p₁ qStar hr hh hB₀_t1 (hP1_b1_m.union hP1_b3_m)).trans
      ((mul_le_mul_of_nonneg_left hA₁_vol bot_le).trans hray_scale)
  have hbad_ray2 : volume {x ∈ B₀ | w₂ x ∈ A₂} ≤ ENNReal.ofReal (1 / 100) * volume B₀ := by
    have hA₂_vol : volume A₂ ≤ ENNReal.ofReal (2 * θ₀) * volume W := by
      calc volume A₂ ≤ volume P2_b1 + volume P2_b3 := measure_union_le _ _
        _ ≤ ENNReal.ofReal θ₀ * volume W + ENNReal.ofReal θ₀ * volume W :=
            add_le_add hp₂_b1.le hp₂_b3.le
        _ = ENNReal.ofReal (2 * θ₀) * volume W := by
            rw [← add_mul, ← ENNReal.ofReal_add hθ₀.le hθ₀.le]; congr 2; ring
    exact (ls_cone_ray_volume_up hN p₂ qStar hr hh hB₀_t2 (hP2_b1_m.union hP2_b3_m)).trans
      ((mul_le_mul_of_nonneg_left hA₂_vol bot_le).trans hray_scale)
  let BadPair : Set (Euc N × Euc (N - 1)) :=
    {u | (2 : ℝ≥0∞) ≤ NK (u.2, lsProj hN u.2 u.1) ∨ (u.2, lsProj hN u.2 u.1) ∈ B}
  have hBadPair_meas : MeasurableSet BadPair :=
    (measurableSet_le measurable_const (hNK_meas.comp hproj_joint)).union (hB_meas.preimage hproj_joint)
  have hB₀_proj_ball : ∀ x ∈ B₀, ∀ w ∈ W,
      lsProj hN w x ∈ Metric.ball (lsProj hN w p₁) h ∧ lsProj hN w x ∈ D := by
    intro x hx w hw
    have h1 : ‖lsProj hN w x - lsProj hN w p₁‖ < h := by
      have he : lsProj hN w x - lsProj hN w p₁ =
          -(projHoriz hN p₁ - projHoriz hN x - (lastCoord hN p₁ - lastCoord hN x) • wStar) +
          (lastCoord hN p₁ - lastCoord hN x) • (w - wStar) := by
        unfold lsProj; rw [smul_sub, sub_smul, sub_smul]; abel
      rw [he]
      have htri := norm_add_le
        (-(projHoriz hN p₁ - projHoriz hN x - (lastCoord hN p₁ - lastCoord hN x) • wStar))
        ((lastCoord hN p₁ - lastCoord hN x) • (w - wStar))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [(hB₀_t1 x hx).1])] at htri
      have hw_dist : ‖w - wStar‖ < ρ₀ := by simpa [W, Metric.mem_ball, dist_eq_norm] using hw
      have hprod : (lastCoord hN p₁ - lastCoord hN x) * ‖w - wStar‖ ≤ (5 / 8) * h * ρ₀ :=
        mul_le_mul (hB₀_t1 x hx).2 hw_dist.le (norm_nonneg _) (by positivity)
      have hnum := hnum1_lt x hx
      dsimp only [ρ₀] at hnum hprod
      linarith
    refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using h1, ?_⟩
    dsimp only [D]
    rw [Metric.mem_ball, dist_zero_right]
    have hp1_D : ‖lsProj hN w p₁‖ < 1 / 2 + ε * ρ₀ := by
      have hd : lsProj hN w p₁ = lsProj hN wStar p₁ + lastCoord hN p₁ • (wStar - w) := by
        unfold lsProj; rw [smul_sub]; abel
      rw [hd]
      have ha := norm_add_le (lsProj hN wStar p₁) (lastCoord hN p₁ • (wStar - w))
      rw [norm_smul, Real.norm_eq_abs] at ha
      have hww : ‖wStar - w‖ < ρ₀ := by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hw
      have hm : |lastCoord hN p₁| * ‖wStar - w‖ < ε * ρ₀ :=
        (mul_le_mul_of_nonneg_right hzp₁ (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hww hε)
      exact ha.trans_lt (add_lt_add_of_le_of_lt hp₁_half hm)
    have htri : ‖lsProj hN w x‖ ≤ ‖lsProj hN w x - lsProj hN w p₁‖ + ‖lsProj hN w p₁‖ := by
      simpa using norm_add_le (lsProj hN w x - lsProj hN w p₁) (lsProj hN w p₁)
    dsimp only [ρ₀] at hp1_D
    linarith [hh_le, hεσ, hσ_lt]
  let W_bad1 : Set (Euc (N - 1)) := P1_b1 ∪ P1_b2 ∪ P1_b3
  have hW_bad1_vol : volume W_bad1 ≤ ENNReal.ofReal (1 / 100) * volume W := by
    calc volume W_bad1 ≤ volume (P1_b1 ∪ P1_b2) + volume P1_b3 := measure_union_le _ _
      _ ≤ (volume P1_b1 + volume P1_b2) + volume P1_b3 := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal θ₀ * volume W + ENNReal.ofReal θ₀ * volume W) +
          ENNReal.ofReal θ₀ * volume W := add_le_add (add_le_add hp₁_b1.le hp₁_b2.le) hp₁_b3.le
      _ = ENNReal.ofReal (3 * θ₀) * volume W := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hθ₀.le hθ₀.le,
            ← ENNReal.ofReal_add (by positivity) hθ₀.le]; congr 2; ring
      _ ≤ ENNReal.ofReal (1 / 100) * volume W :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hθ_3) bot_le
  have hW_ok_slice : ∀ w ∈ W, w ∉ W_bad1 →
      volume {x ∈ B₀ | (x, w) ∈ BadPair} ≤ ENNReal.ofReal (1 / 100) * volume B₀ := by
    intro w hw hw_ok
    have hnot1 : w ∉ P1_b1 := fun h => hw_ok (Or.inl (Or.inl h))
    have hnot2 : w ∉ P1_b2 := fun h => hw_ok (Or.inl (Or.inr h))
    have hnot3 : w ∉ P1_b3 := fun h => hw_ok (Or.inr h)
    have hw1 : w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [(by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hw : ‖w‖ < 1 / 4)]
    have hNK_p1 : NK (w, lsProj hN w p₁) = 1 := by
      have hlt2 : NK (w, lsProj hN w p₁) < 2 := lt_of_not_ge fun hge => hnot1 ⟨hw, hge⟩
      have hge1 : (1 : ℝ≥0∞) ≤ NK (w, lsProj hN w p₁) := by
        change (1 : ℝ≥0∞) ≤ if w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
          hausdorffEuc 0 {x ∈ K | lsProj hN w x = lsProj hN w p₁} else 0
        simp only [hw1, ↓reduceIte]
        rw [show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by simp, ls_hausdorff0_ge_iff]
        exact ⟨fun _ => p₁, fun i j _ => Subsingleton.elim i j, fun _ => ⟨hp₁K, rfl⟩⟩
      rcases ls_countK_nat_or_top hN K (w, lsProj hN w p₁) with ⟨k, hk⟩ | htop
      · dsimp only [NK] at hlt2 hge1 ⊢
        rw [hk] at hlt2 hge1 ⊢
        have hk1 : 1 ≤ k := by exact_mod_cast hge1
        have hk2 : k < 2 := by exact_mod_cast hlt2
        have : k = 1 := by omega
        simp [this]
      · dsimp only [NK] at hlt2
        rw [htop] at hlt2; simp at hlt2
    have hMg_le : M_g (w, lsProj hN w p₁) ≤ ENNReal.ofReal lam :=
      le_of_not_gt fun hgt => hnot2 ⟨hw, hNK_p1, hgt⟩
    have hMb_le : M_b (w, lsProj hN w p₁) ≤ ENNReal.ofReal lam :=
      le_of_not_gt fun hgt => hnot3 ⟨hw, hNK_p1, Or.inr hgt⟩
    let Ew : Set (Euc (N - 1)) :=
      {y ∈ Metric.ball (lsProj hN w p₁) h | y ∈ D ∧ ((2 : ℝ≥0∞) ≤ NK (w, y) ∨ (w, y) ∈ B)}
    have hEw_meas : MeasurableSet Ew :=
      isOpen_ball.measurableSet.inter (isOpen_ball.measurableSet.inter
        ((measurableSet_le measurable_const (hNK_meas.comp (measurable_const.prodMk measurable_id))).union
          (hB_meas.preimage (measurable_const.prodMk measurable_id))))
    have hEw_vol : volume Ew ≤ ENNReal.ofReal (2 * (2 * h) ^ (N - 1) * unitBallVol (N - 1) * lam) := by
      have hpt : ∀ y : Euc (N - 1), Ew.indicator (fun _ => (1 : ℝ≥0∞)) y ≤
          (Metric.ball (lsProj hN w p₁) h).indicator (fun z => gw (w, z) + bw (w, z)) y := by
        intro y
        by_cases hy : y ∈ Ew
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy.1]
          rcases hy.2.2 with hge2 | hyB
          · have h1 : (1 : ℝ≥0∞) ≤ NK (w, y) - 1 := by
              have hsub2 : (2 : ℝ≥0∞) - 1 = 1 := by
                have h21 : ((2 : ℕ) : ℝ≥0∞) - ((1 : ℕ) : ℝ≥0∞) = ((2 - 1 : ℕ) : ℝ≥0∞) :=
                  (ENNReal.natCast_sub 2 1).symm
                simpa using h21
              simpa [hsub2] using tsub_le_tsub_right hge2 1
            calc (1 : ℝ≥0∞) ≤ gw (w, y) := by dsimp only [gw]; rw [Set.indicator_of_mem hy.2.1]; exact h1
              _ ≤ gw (w, y) + bw (w, y) := le_add_right le_rfl
          · calc (1 : ℝ≥0∞) = bw (w, y) := by dsimp only [bw]; rw [Set.indicator_of_mem hyB]
              _ ≤ gw (w, y) + bw (w, y) := le_add_left le_rfl
        · rw [Set.indicator_of_notMem hy]; exact bot_le
      calc volume Ew = ∫⁻ y, Ew.indicator (fun _ => (1 : ℝ≥0∞)) y := (lintegral_indicator_one hEw_meas).symm
        _ ≤ ∫⁻ y in Metric.ball (lsProj hN w p₁) h, (gw (w, y) + bw (w, y)) := by
            rw [← lintegral_indicator isOpen_ball.measurableSet]; exact lintegral_mono hpt
        _ = (∫⁻ y in Metric.ball (lsProj hN w p₁) h, gw (w, y)) +
            (∫⁻ y in Metric.ball (lsProj hN w p₁) h, bw (w, y)) :=
            lintegral_add_left (hgw_meas.comp (measurable_const.prodMk measurable_id)) _
        _ ≤ ENNReal.ofReal ((2 * h) ^ (N - 1) * unitBallVol (N - 1)) * M_g (w, lsProj hN w p₁) +
            ENNReal.ofReal ((2 * h) ^ (N - 1) * unitBallVol (N - 1)) * M_b (w, lsProj hN w p₁) :=
            add_le_add (ls_ball_lintegral_le_maxFn hNm1 hh hh_half)
              (ls_ball_lintegral_le_maxFn hNm1 hh hh_half)
        _ ≤ ENNReal.ofReal ((2 * h) ^ (N - 1) * unitBallVol (N - 1)) * ENNReal.ofReal lam +
            ENNReal.ofReal ((2 * h) ^ (N - 1) * unitBallVol (N - 1)) * ENNReal.ofReal lam :=
            add_le_add (mul_le_mul_of_nonneg_left hMg_le bot_le)
              (mul_le_mul_of_nonneg_left hMb_le bot_le)
        _ = ENNReal.ofReal (2 * (2 * h) ^ (N - 1) * unitBallVol (N - 1) * lam) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    let Iz : Set ℝ := Icc (lastCoord hN qStar - r) (lastCoord hN qStar + r)
    let H : Euc N → ℝ≥0∞ :=
      ({x : Euc N | lsProj hN w x ∈ Ew ∧ lastCoord hN x ∈ Iz}).indicator (fun _ => (1 : ℝ≥0∞))
    have hH_meas : Measurable H := measurable_const.indicator
      ((hEw_meas.preimage (ls_proj_continuous hN w).measurable).inter
        (measurableSet_Icc.preimage (ls_last_lip hN).continuous.measurable))
    have hsub_H : {x ∈ B₀ | (x, w) ∈ BadPair} ⊆ {x : Euc N | lsProj hN w x ∈ Ew ∧ lastCoord hN x ∈ Iz} := by
      intro x ⟨hxB₀, hxBad⟩
      have hpb := hB₀_proj_ball x hxB₀ w hw
      have hz_diff : |lastCoord hN x - lastCoord hN qStar| < r := by
        have h1 : |lastCoord hN x - lastCoord hN qStar| ≤ ‖x - qStar‖ := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using (ls_last_lip hN).dist_le_mul x qStar
        exact h1.trans_lt (by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hxB₀)
      have h3 := abs_lt.mp hz_diff
      exact ⟨⟨hpb.1, hpb.2, hxBad⟩, ⟨by linarith, by linarith⟩⟩
    have hvol_H : volume {x : Euc N | lsProj hN w x ∈ Ew ∧ lastCoord hN x ∈ Iz} =
        volume Ew * ENNReal.ofReal (2 * r) := by
      have hset_meas : MeasurableSet {x : Euc N | lsProj hN w x ∈ Ew ∧ lastCoord hN x ∈ Iz} :=
        (hEw_meas.preimage (ls_proj_continuous hN w).measurable).inter
          (measurableSet_Icc.preimage (ls_last_lip hN).continuous.measurable)
      rw [← lintegral_indicator_one hset_meas]
      change (∫⁻ x : Euc N, H x) = volume Ew * ENNReal.ofReal (2 * r)
      rw [← ls_shear_lintegral hN w hH_meas]
      have hpt : ∀ y : Euc (N - 1),
          (∫⁻ t : ℝ, H (mkPairEuc hN (y + t • w) t)) =
            Ew.indicator (fun _ => ENNReal.ofReal (2 * r)) y := by
        intro y
        have hproj_y : ∀ t : ℝ, lsProj hN w (mkPairEuc hN (y + t • w) t) = y := fun t => by
          simp [lsProj, ls_fst, ls_snd]
        by_cases hy : y ∈ Ew
        · rw [Set.indicator_of_mem hy]
          have heq : ∀ t : ℝ, H (mkPairEuc hN (y + t • w) t) =
              Iz.indicator (1 : ℝ → ℝ≥0∞) t := fun t => by
            by_cases ht : t ∈ Iz <;> simp [H, hproj_y, ls_snd, hy, ht]
          simp_rw [heq]
          rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; congr 1; ring
        · rw [Set.indicator_of_notMem hy]
          have h0 : ∀ t : ℝ, H (mkPairEuc hN (y + t • w) t) = 0 := fun t => by
            simp [H, hproj_y, hy]
          simp [h0]
      simp_rw [hpt]
      rw [lintegral_indicator hEw_meas, setLIntegral_const, mul_comm]
    calc volume {x ∈ B₀ | (x, w) ∈ BadPair}
        ≤ volume {x : Euc N | lsProj hN w x ∈ Ew ∧ lastCoord hN x ∈ Iz} := measure_mono hsub_H
      _ = volume Ew * ENNReal.ofReal (2 * r) := hvol_H
      _ ≤ ENNReal.ofReal (2 * (2 * h) ^ (N - 1) * unitBallVol (N - 1) * lam) *
          ENNReal.ofReal (2 * r) := mul_le_mul_of_nonneg_right hEw_vol bot_le
      _ = ENNReal.ofReal (1 / 100) * volume B₀ := by
          rw [hvolB₀, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          have hh_eq : 2 * h = (16 / (1 / 200 : ℝ)) * r := by
            dsimp only [r, ρ₀]; ring
          have hr_pow : r * r ^ (N - 1) = r ^ N := by
            cases N with | zero => omega | succ n => simp [pow_succ']
          rw [hh_eq, mul_pow, hlam_bd]
          have h16 : (16 / (1 / 200 : ℝ)) ^ (N - 1) ≠ 0 := by positivity
          field_simp [hωN_pos.ne', hω_pos.ne', h16]
          rw [← hr_pow]; ring
  have hfub_B₀ : (∫⁻ x in B₀, volume {w ∈ W | (x, w) ∈ BadPair}) ≤
      ENNReal.ofReal (2 / 100) * volume W * volume B₀ := by
    have h1 : ∀ x : Euc N, volume {w ∈ W | (x, w) ∈ BadPair} =
        ∫⁻ w in W, BadPair.indicator (fun _ => (1 : ℝ≥0∞)) (x, w) := fun x =>
      ls_vol_inter_eq_setLIntegral isOpen_ball.measurableSet hBadPair_meas x
    have h2 : ∀ w : Euc (N - 1), volume {x ∈ B₀ | (x, w) ∈ BadPair} =
        ∫⁻ x in B₀, BadPair.indicator (fun _ => (1 : ℝ≥0∞)) (x, w) := fun w =>
      ls_vol_inter_left_eq_setLIntegral isOpen_ball.measurableSet hBadPair_meas w
    have hton : (∫⁻ x in B₀, volume {w ∈ W | (x, w) ∈ BadPair}) =
        ∫⁻ w in W, volume {x ∈ B₀ | (x, w) ∈ BadPair} := by
      simp_rw [h1, h2]
      have hprod_eq := lintegral_prod_symm' (μ := volume.restrict B₀) (ν := volume.restrict W)
        (BadPair.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hBadPair_meas)
      rw [lintegral_prod _ (measurable_const.indicator hBadPair_meas).aemeasurable] at hprod_eq
      exact hprod_eq
    rw [hton]
    have hpt : ∀ w ∈ W, volume {x ∈ B₀ | (x, w) ∈ BadPair} ≤
        W_bad1.indicator (fun _ => volume B₀) w + ENNReal.ofReal (1 / 100) * volume B₀ := by
      intro w hw
      by_cases hbad : w ∈ W_bad1
      · rw [Set.indicator_of_mem hbad]
        exact (measure_mono (show {x ∈ B₀ | (x, w) ∈ BadPair} ⊆ B₀ from fun _ hx => hx.1)).trans
          (le_add_right le_rfl)
      · rw [Set.indicator_of_notMem hbad, zero_add]
        exact hW_ok_slice w hw hbad
    calc (∫⁻ w in W, volume {x ∈ B₀ | (x, w) ∈ BadPair})
        ≤ ∫⁻ w in W, (W_bad1.indicator (fun _ => volume B₀) w +
            ENNReal.ofReal (1 / 100) * volume B₀) := setLIntegral_mono' isOpen_ball.measurableSet hpt
      _ = (∫⁻ w in W, W_bad1.indicator (fun _ => volume B₀) w) +
          ENNReal.ofReal (1 / 100) * volume B₀ * volume W := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ volume B₀ * volume W_bad1 + ENNReal.ofReal (1 / 100) * volume B₀ * volume W := by
          refine add_le_add ?_ le_rfl
          rw [lintegral_indicator ((hP1_b1_m.union hP1_b2_m).union hP1_b3_m), setLIntegral_const]
          exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self _) bot_le
      _ ≤ volume B₀ * (ENNReal.ofReal (1 / 100) * volume W) +
          ENNReal.ofReal (1 / 100) * volume B₀ * volume W :=
          add_le_add (mul_le_mul_of_nonneg_left hW_bad1_vol bot_le) le_rfl
      _ = ENNReal.ofReal (2 / 100) * volume W * volume B₀ := by
          have h2 : ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100) = ENNReal.ofReal (2 / 100) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
          calc volume B₀ * (ENNReal.ofReal (1 / 100) * volume W) +
                ENNReal.ofReal (1 / 100) * volume B₀ * volume W
              = (ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100)) * volume W * volume B₀ := by
                rw [add_mul, add_mul]; ac_rfl
            _ = ENNReal.ofReal (2 / 100) * volume W * volume B₀ := by rw [h2]
  let BadQ : Set (Euc N) := {x ∈ B₀ | ENNReal.ofReal (1 / 2) * volume W ≤ volume {w ∈ W | (x, w) ∈ BadPair}}
  have hBadQ_vol : volume BadQ ≤ ENNReal.ofReal (4 / 100) * volume B₀ := by
    have hfun_meas : Measurable (fun x : Euc N => volume {w ∈ W | (x, w) ∈ BadPair}) := by
      have heq : (fun x : Euc N => volume {w ∈ W | (x, w) ∈ BadPair}) =
          fun x => ∫⁻ w in W, BadPair.indicator (fun _ => (1 : ℝ≥0∞)) (x, w) :=
        funext fun x => ls_vol_inter_eq_setLIntegral isOpen_ball.measurableSet hBadPair_meas x
      rw [heq]
      exact (measurable_const.indicator hBadPair_meas).lintegral_prod_right'
    have hmarkov := mul_meas_ge_le_lintegral (μ := volume.restrict B₀) hfun_meas
      (ENNReal.ofReal (1 / 2) * volume W)
    have hres_eq : (volume.restrict B₀) {x | ENNReal.ofReal (1 / 2) * volume W ≤
        volume {w ∈ W | (x, w) ∈ BadPair}} = volume BadQ := by
      have hm : MeasurableSet {x | ENNReal.ofReal (1 / 2) * volume W ≤
          volume {w ∈ W | (x, w) ∈ BadPair}} := measurableSet_le measurable_const hfun_meas
      rw [Measure.restrict_apply hm, inter_comm]; rfl
    rw [hres_eq] at hmarkov
    have hvolW_pos : 0 < volume W := Metric.measure_ball_pos volume wStar hρ₀
    have hvolW_fin : volume W ≠ ⊤ := ls_ball_finite wStar ρ₀
    have hfac_ne0 : ENNReal.ofReal (1 / 2) * volume W ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hvolW_pos.ne'
    have hfac_top : ENNReal.ofReal (1 / 2) * volume W ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolW_fin
    have hmul : (ENNReal.ofReal (1 / 2) * volume W) * volume BadQ ≤
        (ENNReal.ofReal (1 / 2) * volume W) * (ENNReal.ofReal (4 / 100) * volume B₀) := by
      calc _ ≤ ∫⁻ x in B₀, volume {w ∈ W | (x, w) ∈ BadPair} := hmarkov
        _ ≤ ENNReal.ofReal (2 / 100) * volume W * volume B₀ := hfub_B₀
        _ = (ENNReal.ofReal (1 / 2) * volume W) * (ENNReal.ofReal (4 / 100) * volume B₀) := by
            have h2 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 / 100) = ENNReal.ofReal (2 / 100) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
            calc ENNReal.ofReal (2 / 100) * volume W * volume B₀
                = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 / 100)) * volume W * volume B₀ := by rw [h2]
              _ = _ := by ac_rfl
    exact (ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_top).mp hmul
  let BadAll : Set (Euc N) := K ∪ {x ∈ B₀ | w₁ x ∈ A₁} ∪ {x ∈ B₀ | w₂ x ∈ A₂} ∪ BadQ
  have hK_null : volume K = 0 := ls_volume_null_of_hausdorff_lt_top hN hK_fin
  have hBadAll_lt : volume BadAll < volume B₀ := by
    have hle : volume BadAll ≤ ENNReal.ofReal (6 / 100) * volume B₀ := by
      calc volume BadAll
          ≤ volume (K ∪ {x ∈ B₀ | w₁ x ∈ A₁} ∪ {x ∈ B₀ | w₂ x ∈ A₂}) + volume BadQ :=
            measure_union_le _ _
        _ ≤ (volume (K ∪ {x ∈ B₀ | w₁ x ∈ A₁}) + volume {x ∈ B₀ | w₂ x ∈ A₂}) + volume BadQ :=
            add_le_add (measure_union_le _ _) le_rfl
        _ ≤ ((volume K + volume {x ∈ B₀ | w₁ x ∈ A₁}) + volume {x ∈ B₀ | w₂ x ∈ A₂}) + volume BadQ :=
            add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
        _ ≤ ((0 + ENNReal.ofReal (1 / 100) * volume B₀) +
            ENNReal.ofReal (1 / 100) * volume B₀) + ENNReal.ofReal (4 / 100) * volume B₀ := by
            rw [hK_null]
            exact add_le_add (add_le_add (add_le_add le_rfl hbad_ray1) hbad_ray2) hBadQ_vol
        _ = ENNReal.ofReal (6 / 100) * volume B₀ := by
            rw [zero_add, ← add_mul, ← add_mul,
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hB₀_pos : 0 < volume B₀ := Metric.measure_ball_pos volume qStar hr
    have hB₀_fin : volume B₀ ≠ ⊤ := ls_ball_finite qStar r
    have hlt1 : ENNReal.ofReal (6 / 100) * volume B₀ < 1 * volume B₀ := by
      rw [mul_comm _ (volume B₀), mul_comm (1 : ℝ≥0∞) (volume B₀)]
      refine ENNReal.mul_lt_mul_right hB₀_pos.ne' hB₀_fin ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    rw [one_mul] at hlt1
    exact hle.trans_lt hlt1
  have hex_q0 : ∃ q0 ∈ B₀, q0 ∉ BadAll := by
    by_contra hno
    push Not at hno
    exact (not_le_of_gt hBadAll_lt) (measure_mono hno)
  obtain ⟨q0, hq0_B₀, hq0_good⟩ := hex_q0
  have hq0_notK : q0 ∉ K := fun h => hq0_good (Or.inl (Or.inl (Or.inl h)))
  have hq0_w1 : w₁ q0 ∉ A₁ := fun h => hq0_good (Or.inl (Or.inl (Or.inr ⟨hq0_B₀, h⟩)))
  have hq0_w2 : w₂ q0 ∉ A₂ := fun h => hq0_good (Or.inl (Or.inr ⟨hq0_B₀, h⟩))
  have hq0_notBadQ : q0 ∉ BadQ := fun h => hq0_good (Or.inr h)
  refine ⟨q0, hB₀_sub hq0_B₀, hB₀_z q0 hq0_B₀, ?_, ?_, ?_⟩
  · -- Upward ray `w₂ q0`.
    have hw2W : w₂ q0 ∈ W := hw₂_in q0 hq0_B₀
    have hw2_1 : w₂ q0 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [(by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hw2W : ‖w₂ q0‖ < 1 / 4)]
    have hproj2 : lsProj hN (w₂ q0) q0 = lsProj hN (w₂ q0) p₂ := by
      have ht : 0 < lastCoord hN q0 - lastCoord hN p₂ := by linarith [(hB₀_t2 q0 hq0_B₀).1]
      unfold lsProj w₂
      have h1 : (lastCoord hN q0 - lastCoord hN p₂) •
          ((lastCoord hN q0 - lastCoord hN p₂)⁻¹ • (projHoriz hN q0 - projHoriz hN p₂)) =
          projHoriz hN q0 - projHoriz hN p₂ := by
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rw [sub_smul] at h1
      have h2 : projHoriz hN q0 - lastCoord hN q0 •
          ((lastCoord hN q0 - lastCoord hN p₂)⁻¹ • (projHoriz hN q0 - projHoriz hN p₂)) -
          (projHoriz hN p₂ - lastCoord hN p₂ •
          ((lastCoord hN q0 - lastCoord hN p₂)⁻¹ • (projHoriz hN q0 - projHoriz hN p₂))) = 0 := by
        have h3 : (projHoriz hN q0 - projHoriz hN p₂) -
            (lastCoord hN q0 • ((lastCoord hN q0 - lastCoord hN p₂)⁻¹ • (projHoriz hN q0 - projHoriz hN p₂)) -
            lastCoord hN p₂ • ((lastCoord hN q0 - lastCoord hN p₂)⁻¹ • (projHoriz hN q0 - projHoriz hN p₂))) = 0 := by
          rw [h1, sub_self]
        convert h3 using 1; abel
      exact sub_eq_zero.mp h2
    have hNK2 : NK (w₂ q0, lsProj hN (w₂ q0) p₂) = 1 := by
      have hlt2 : NK (w₂ q0, lsProj hN (w₂ q0) p₂) < 2 :=
        lt_of_not_ge fun hge => hq0_w2 (Or.inl ⟨hw2W, hge⟩)
      have hge1 : (1 : ℝ≥0∞) ≤ NK (w₂ q0, lsProj hN (w₂ q0) p₂) := by
        change (1 : ℝ≥0∞) ≤ if w₂ q0 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
          hausdorffEuc 0 {x ∈ K | lsProj hN (w₂ q0) x = lsProj hN (w₂ q0) p₂} else 0
        simp only [hw2_1, ↓reduceIte]
        rw [show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by simp, ls_hausdorff0_ge_iff]
        exact ⟨fun _ => p₂, fun i j _ => Subsingleton.elim i j, fun _ => ⟨hp₂K, rfl⟩⟩
      rcases ls_countK_nat_or_top hN K (w₂ q0, lsProj hN (w₂ q0) p₂) with ⟨k, hk⟩ | htop
      · dsimp only [NK] at hlt2 hge1 ⊢
        rw [hk] at hlt2 hge1 ⊢
        have hk1 : 1 ≤ k := by exact_mod_cast hge1
        have hk2 : k < 2 := by exact_mod_cast hlt2
        have : k = 1 := by omega
        simp [this]
      · dsimp only [NK] at hlt2
        rw [htop] at hlt2; simp at hlt2
    have hnotB2 : (w₂ q0, lsProj hN (w₂ q0) q0) ∉ B := by
      rw [hproj2]
      exact fun hmemB => hq0_w2 (Or.inr ⟨hw2W, hNK2, Or.inl hmemB⟩)
    refine ⟨w₂ q0, hw2W, ?_, hnotB2, ?_⟩
    · simpa [D, Metric.mem_ball, dist_zero_right] using (hB₀_proj_ball q0 hq0_B₀ (w₂ q0) hw2W).2
    · intro t ht htK
      have ht_gt : lastCoord hN p₂ < t := by linarith [(hB₀_t2 q0 hq0_B₀).1, ht.1]
      let xt : Euc N := mkPairEuc hN (lsProj hN (w₂ q0) q0 + t • w₂ q0) t
      have hxt_ne : xt ≠ p₂ := by
        intro heq; have hzt := congrArg (lastCoord hN) heq; rw [ls_snd] at hzt; linarith
      have hxt_proj : lsProj hN (w₂ q0) xt = lsProj hN (w₂ q0) p₂ := by
        rw [← hproj2]; simp [xt, lsProj, ls_fst, ls_snd]
      have hge2 : (2 : ℝ≥0∞) ≤ NK (w₂ q0, lsProj hN (w₂ q0) p₂) := by
        change (2 : ℝ≥0∞) ≤ if w₂ q0 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
          hausdorffEuc 0 {x ∈ K | lsProj hN (w₂ q0) x = lsProj hN (w₂ q0) p₂} else 0
        simp only [hw2_1, ↓reduceIte]
        exact ls_hausdorff0_ge_two ⟨hp₂K, rfl⟩ ⟨htK, hxt_proj⟩ hxt_ne.symm
      rw [hNK2] at hge2; exact (by norm_num : ¬ ((2 : ℝ≥0∞) ≤ 1)) hge2
  · -- Downward ray `w₁ q0`.
    have hw1W : w₁ q0 ∈ W := hw₁_in q0 hq0_B₀
    have hw1_1 : w₁ q0 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [(by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hw1W : ‖w₁ q0‖ < 1 / 4)]
    have hproj1 : lsProj hN (w₁ q0) q0 = lsProj hN (w₁ q0) p₁ := by
      have ht : 0 < lastCoord hN p₁ - lastCoord hN q0 := by linarith [(hB₀_t1 q0 hq0_B₀).1]
      unfold lsProj w₁
      have h1 : (lastCoord hN p₁ - lastCoord hN q0) •
          ((lastCoord hN p₁ - lastCoord hN q0)⁻¹ • (projHoriz hN p₁ - projHoriz hN q0)) =
          projHoriz hN p₁ - projHoriz hN q0 := by
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rw [sub_smul] at h1
      have h2 : projHoriz hN q0 - lastCoord hN q0 •
          ((lastCoord hN p₁ - lastCoord hN q0)⁻¹ • (projHoriz hN p₁ - projHoriz hN q0)) -
          (projHoriz hN p₁ - lastCoord hN p₁ •
          ((lastCoord hN p₁ - lastCoord hN q0)⁻¹ • (projHoriz hN p₁ - projHoriz hN q0))) = 0 := by
        have h3 : (lastCoord hN p₁ • ((lastCoord hN p₁ - lastCoord hN q0)⁻¹ • (projHoriz hN p₁ - projHoriz hN q0)) -
            lastCoord hN q0 • ((lastCoord hN p₁ - lastCoord hN q0)⁻¹ • (projHoriz hN p₁ - projHoriz hN q0))) -
            (projHoriz hN p₁ - projHoriz hN q0) = 0 := by
          rw [h1, sub_self]
        convert h3 using 1; abel
      exact sub_eq_zero.mp h2
    have hNK1 : NK (w₁ q0, lsProj hN (w₁ q0) p₁) = 1 := by
      have hlt2 : NK (w₁ q0, lsProj hN (w₁ q0) p₁) < 2 :=
        lt_of_not_ge fun hge => hq0_w1 (Or.inl ⟨hw1W, hge⟩)
      have hge1 : (1 : ℝ≥0∞) ≤ NK (w₁ q0, lsProj hN (w₁ q0) p₁) := by
        change (1 : ℝ≥0∞) ≤ if w₁ q0 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
          hausdorffEuc 0 {x ∈ K | lsProj hN (w₁ q0) x = lsProj hN (w₁ q0) p₁} else 0
        simp only [hw1_1, ↓reduceIte]
        rw [show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by simp, ls_hausdorff0_ge_iff]
        exact ⟨fun _ => p₁, fun i j _ => Subsingleton.elim i j, fun _ => ⟨hp₁K, rfl⟩⟩
      rcases ls_countK_nat_or_top hN K (w₁ q0, lsProj hN (w₁ q0) p₁) with ⟨k, hk⟩ | htop
      · dsimp only [NK] at hlt2 hge1 ⊢
        rw [hk] at hlt2 hge1 ⊢
        have hk1 : 1 ≤ k := by exact_mod_cast hge1
        have hk2 : k < 2 := by exact_mod_cast hlt2
        have : k = 1 := by omega
        simp [this]
      · dsimp only [NK] at hlt2
        rw [htop] at hlt2; simp at hlt2
    have hnotB1 : (w₁ q0, lsProj hN (w₁ q0) q0) ∉ B := by
      rw [hproj1]
      exact fun hmemB => hq0_w1 (Or.inr ⟨hw1W, hNK1, Or.inl hmemB⟩)
    refine ⟨w₁ q0, hw1W, ?_, hnotB1, ?_⟩
    · simpa [D, Metric.mem_ball, dist_zero_right] using (hB₀_proj_ball q0 hq0_B₀ (w₁ q0) hw1W).2
    · intro t ht htK
      have ht_lt : t < lastCoord hN p₁ := by linarith [(hB₀_t1 q0 hq0_B₀).1, ht.2]
      let xt : Euc N := mkPairEuc hN (lsProj hN (w₁ q0) q0 + t • w₁ q0) t
      have hxt_ne : xt ≠ p₁ := by
        intro heq; have hzt := congrArg (lastCoord hN) heq; rw [ls_snd] at hzt; linarith
      have hxt_proj : lsProj hN (w₁ q0) xt = lsProj hN (w₁ q0) p₁ := by
        rw [← hproj1]; simp [xt, lsProj, ls_fst, ls_snd]
      have hge2 : (2 : ℝ≥0∞) ≤ NK (w₁ q0, lsProj hN (w₁ q0) p₁) := by
        change (2 : ℝ≥0∞) ≤ if w₁ q0 ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
          hausdorffEuc 0 {x ∈ K | lsProj hN (w₁ q0) x = lsProj hN (w₁ q0) p₁} else 0
        simp only [hw1_1, ↓reduceIte]
        exact ls_hausdorff0_ge_two ⟨hp₁K, rfl⟩ ⟨htK, hxt_proj⟩ hxt_ne.symm
      rw [hNK1] at hge2; exact (by norm_num : ¬ ((2 : ℝ≥0∞) ≤ 1)) hge2
  · -- Half-measure cone `{w ∈ W | lsUp ∨ lsDown}`.
    let Wgood : Set (Euc (N - 1)) := {w ∈ W | (q0, w) ∉ BadPair}
    have hWgood_sub : Wgood ⊆ {w ∈ W | lsUp hN K B σ q0 w ∨ lsDown hN K B σ q0 w} := by
      intro w ⟨hwW, hnotBad⟩
      refine ⟨hwW, ?_⟩
      have hw1 : w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [(by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hwW : ‖w‖ < 1 / 4)]
      have hlt2 : NK (w, lsProj hN w q0) < 2 := lt_of_not_ge fun hge => hnotBad (Or.inl hge)
      have hnotB : (w, lsProj hN w q0) ∉ B := fun hB => hnotBad (Or.inr hB)
      have hyD : ‖lsProj hN w q0‖ < 1 - 2 * σ := by
        simpa [D, Metric.mem_ball, dist_zero_right] using (hB₀_proj_ball q0 hq0_B₀ w hwW).2
      by_contra hneither
      push Not at hneither
      have hhit_up : ∃ t₁ ∈ Icc (lastCoord hN q0) σ,
          mkPairEuc hN (lsProj hN w q0 + t₁ • w) t₁ ∈ K := by
        by_contra hno; push Not at hno; exact hneither.1 ⟨hyD, hnotB, hno⟩
      have hhit_dn : ∃ t₂ ∈ Icc (-σ) (lastCoord hN q0),
          mkPairEuc hN (lsProj hN w q0 + t₂ • w) t₂ ∈ K := by
        by_contra hno; push Not at hno; exact hneither.2 ⟨hyD, hnotB, hno⟩
      obtain ⟨t₁, ht₁, hxt₁⟩ := hhit_up
      obtain ⟨t₂, ht₂, hxt₂⟩ := hhit_dn
      let x₁ := mkPairEuc hN (lsProj hN w q0 + t₁ • w) t₁
      let x₂ := mkPairEuc hN (lsProj hN w q0 + t₂ • w) t₂
      have ht₁_ne : t₁ ≠ lastCoord hN q0 := by
        intro heq
        have hx1_eq : x₁ = q0 := by
          dsimp only [x₁, lsProj]; rw [heq, sub_add_cancel]; exact ls_pair_eta hN q0
        exact hq0_notK (hx1_eq ▸ hxt₁)
      have ht₂_ne : t₂ ≠ lastCoord hN q0 := by
        intro heq
        have hx2_eq : x₂ = q0 := by
          dsimp only [x₂, lsProj]; rw [heq, sub_add_cancel]; exact ls_pair_eta hN q0
        exact hq0_notK (hx2_eq ▸ hxt₂)
      have hx_ne : x₁ ≠ x₂ := by
        intro heq; have hz := congrArg (lastCoord hN) heq; rw [ls_snd, ls_snd] at hz
        have hlt1 : lastCoord hN q0 < t₁ := lt_of_le_of_ne ht₁.1 ht₁_ne.symm
        have hlt2' : t₂ < lastCoord hN q0 := lt_of_le_of_ne ht₂.2 ht₂_ne
        linarith
      have hge2 : (2 : ℝ≥0∞) ≤ NK (w, lsProj hN w q0) := by
        change (2 : ℝ≥0∞) ≤ if w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
          hausdorffEuc 0 {x ∈ K | lsProj hN w x = lsProj hN w q0} else 0
        simp only [hw1, ↓reduceIte]
        exact ls_hausdorff0_ge_two
          ⟨hxt₁, by simp [lsProj, ls_fst, ls_snd]⟩
          ⟨hxt₂, by simp [lsProj, ls_fst, ls_snd]⟩ hx_ne
      exact (not_le_of_gt hlt2) hge2
    have hbad_lt : volume {w ∈ W | (q0, w) ∈ BadPair} < ENNReal.ofReal (1 / 2) * volume W :=
      lt_of_not_ge fun hge => hq0_notBadQ ⟨hq0_B₀, hge⟩
    have hvol_Wgood : ENNReal.ofReal (1 / 2) * volume W ≤ volume Wgood := by
      have hsub : W ⊆ Wgood ∪ {w ∈ W | (q0, w) ∈ BadPair} := fun w hw => by
        by_cases h : (q0, w) ∈ BadPair
        · exact Or.inr ⟨hw, h⟩
        · exact Or.inl ⟨hw, h⟩
      have hunion : volume W ≤ volume Wgood + volume {w ∈ W | (q0, w) ∈ BadPair} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have hW_eq : volume W = ENNReal.ofReal (1 / 2) * volume W + ENNReal.ofReal (1 / 2) * volume W := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have hfin : ENNReal.ofReal (1 / 2) * volume W ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ls_ball_finite wStar ρ₀)
      have hsum : volume Wgood + ENNReal.ofReal (1 / 2) * volume W ≥
          ENNReal.ofReal (1 / 2) * volume W + ENNReal.ofReal (1 / 2) * volume W := by
        calc _ ≥ volume Wgood + volume {w ∈ W | (q0, w) ∈ BadPair} := add_le_add le_rfl hbad_lt.le
          _ ≥ volume W := hunion
          _ = _ := hW_eq
      exact (ENNReal.add_le_add_iff_right hfin).mp hsum
    have hfin_G : volume {w ∈ W | lsUp hN K B σ q0 w ∨ lsDown hN K B σ q0 w} ≠ ⊤ :=
      ne_of_lt ((measure_mono
        (show {w ∈ W | lsUp hN K B σ q0 w ∨ lsDown hN K B σ q0 w} ⊆ W from fun _ hw => hw.1)).trans_lt
        (lt_top_iff_ne_top.mpr (ls_ball_finite wStar ρ₀)))
    have hmono := ENNReal.toReal_mono hfin_G (hvol_Wgood.trans (measure_mono hWgood_sub))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hmono
    linarith

private lemma ls_step3_bad_bounds {N : ℕ} (hN : 2 ≤ N)
    {K R : Set (Euc N)} {B : Set (Euc (N - 1) × Euc (N - 1))} {ν : Euc N → Euc N}
    {wStar : Euc (N - 1)} {ρ₀ σ θ₀ lam C_γ C_vert : ℝ}
    (hρ₀ : 0 < ρ₀) (hσ : 0 < σ) (hθ₀ : 0 < θ₀) (hlam : 0 < lam)
    (hCγ : 0 < C_γ) (hCvert : 0 < C_vert)
    (hK : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hR : MeasurableSet R) (hR_sub : R ⊆ K) (hR_fin : hausdorffEuc (N - 1) R < ⊤)
    (hmν : Measurable ν) (hν_unit : ∀ x ∈ R, ‖ν x‖ = 1)
    (hBF : ∀ A : Set (Euc N), MeasurableSet A → A ⊆ Metric.ball (0 : Euc N) 1 →
      hausdorffEuc (N - 1) A < ⊤ → lsAreaData hN A)
    (hareaR : ∀ w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4),
      (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ R | lsProj hN w x = y}) =
        ∫⁻ x in R, ENNReal.ofReal |inner ℝ (ν x) (mkPairEuc hN w 1)| ∂hausdorffEuc (N - 1))
    (hvert_le : (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂hausdorffEuc (N - 1)) ≤
      ENNReal.ofReal (C_vert * σ))
    (hB_meas : MeasurableSet B)
    (hBvol : ∀ w : Euc (N - 1), ‖w‖ < 1 / 4 →
      volume {y : Euc (N - 1) | (w, y) ∈ B} ≤ ENNReal.ofReal σ)
    (hW_sub_14 : Metric.ball wStar ρ₀ ⊆ Metric.ball (0 : Euc (N - 1)) (1 / 4))
    (hstep2_ae : ∀ᵐ w ∂(volume.restrict (Metric.ball wStar ρ₀)),
      (∫⁻ y in Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ), (lsCountK hN K (w, y) - 1)) ≤
        ENNReal.ofReal (C_γ * σ))
    {K₀ : Set (Euc N)} (hK₀_meas : MeasurableSet K₀) (hK₀_sub_R : K₀ ⊆ R)
    (hK₀_proj_D : ∀ p ∈ K₀, ∀ w ∈ Metric.ball wStar ρ₀,
      lsProj hN w p ∈ Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ)) :
    let W := Metric.ball wStar ρ₀
    let D := Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ)
    let NK := lsCountK hN K
    let gw : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => D.indicator (fun y => NK (p.1, y) - 1) p.2
    let bw : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => B.indicator (fun _ => (1 : ℝ≥0∞)) p
    let Bad1 : Set (Euc N × Euc (N - 1)) := {q | (2 : ℝ≥0∞) ≤ NK (q.2, lsProj hN q.2 q.1)}
    let Bad2 : Set (Euc N × Euc (N - 1)) :=
      {q | NK (q.2, lsProj hN q.2 q.1) = 1 ∧
        ENNReal.ofReal lam < lsMaxFn (fun z => gw (q.2, z)) (lsProj hN q.2 q.1)}
    let Bad3 : Set (Euc N × Euc (N - 1)) :=
      {q | NK (q.2, lsProj hN q.2 q.1) = 1 ∧
        ((q.2, lsProj hN q.2 q.1) ∈ B ∨
          ENNReal.ofReal lam < lsMaxFn (fun z => bw (q.2, z)) (lsProj hN q.2 q.1))}
    let C_a : ℝ := (8 / 3) * C_γ + (4 / 3) * C_vert
    let C_b : ℝ := (4 / 3) * ((4 : ℝ) ^ (N - 1) / lam) * C_γ + (4 / 3) * C_vert
    let C_c : ℝ := (4 / 3) * (1 + (4 : ℝ) ^ (N - 1) / lam) + (4 / 3) * C_vert
    hausdorffEuc (N - 1) {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad1}} ≤
      ENNReal.ofReal ((C_a / θ₀) * σ) ∧
    hausdorffEuc (N - 1) {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad2}} ≤
      ENNReal.ofReal ((C_b / θ₀) * σ) ∧
    hausdorffEuc (N - 1) {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad3}} ≤
      ENNReal.ofReal ((C_c / θ₀) * σ) := by
  intro W D NK gw bw Bad1 Bad2 Bad3 C_a C_b C_c
  have hNm1 : 1 ≤ N - 1 := by omega
  let μ : Measure (Euc N) := hausdorffEuc (N - 1)
  have hK₀_fin : μ K₀ < ⊤ := (measure_mono hK₀_sub_R).trans_lt hR_fin
  have hNK_meas : Measurable NK := ls_countK_measurable hN hK
  have hgw_meas : Measurable gw := by
    have hcond : MeasurableSet {p : Euc (N - 1) × Euc (N - 1) | p.2 ∈ D} :=
      isOpen_ball.measurableSet.preimage measurable_snd
    have heq : gw = fun p => if p.2 ∈ D then NK p - 1 else 0 := by
      funext ⟨w, y⟩; by_cases hy : y ∈ D <;> simp [gw, hy]
    rw [heq]
    exact Measurable.ite hcond (hNK_meas.sub measurable_const) measurable_const
  have hbw_meas : Measurable bw := measurable_const.indicator hB_meas
  have hMg_meas : Measurable (fun p : Euc (N - 1) × Euc (N - 1) => lsMaxFn (fun z => gw (p.1, z)) p.2) :=
    ls_maxFn_joint_measurable hgw_meas
  have hMb_meas : Measurable (fun p : Euc (N - 1) × Euc (N - 1) => lsMaxFn (fun z => bw (p.1, z)) p.2) :=
    ls_maxFn_joint_measurable hbw_meas
  have hproj_joint : Measurable (fun q : Euc N × Euc (N - 1) => (q.2, lsProj hN q.2 q.1)) := by
    have hc : Continuous (fun q : Euc N × Euc (N - 1) => lsProj hN q.2 q.1) :=
      ((ls_horiz_lip hN).continuous.comp continuous_fst).sub
        (((ls_last_lip hN).continuous.comp continuous_fst).smul continuous_snd)
    exact measurable_snd.prodMk hc.measurable
  have hBad1_meas : MeasurableSet Bad1 := measurableSet_le measurable_const (hNK_meas.comp hproj_joint)
  have hBad2_meas : MeasurableSet Bad2 :=
    (measurableSet_eq_fun (hNK_meas.comp hproj_joint) measurable_const).inter
      (measurableSet_lt measurable_const (hMg_meas.comp hproj_joint))
  have hBad3_meas : MeasurableSet Bad3 :=
    (measurableSet_eq_fun (hNK_meas.comp hproj_joint) measurable_const).inter
      ((hB_meas.preimage hproj_joint).union (measurableSet_lt measurable_const (hMb_meas.comp hproj_joint)))
  let γ : ℝ := C_γ * σ
  have hγ_pos : 0 < γ := by positivity
  have hCa_pos : 0 < C_a := by dsimp only [C_a]; positivity
  have hCb_pos : 0 < C_b := by dsimp only [C_b]; positivity
  have hCc_pos : 0 < C_c := by dsimp only [C_c]; positivity
  refine ⟨?_, ?_, ?_⟩
  · -- Bad1 bound
    refine ls_step3_fubini_markov hK₀_fin hρ₀ hθ₀ hσ hCa_pos.le hBad1_meas ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hstep2_ae] with w hw hstep2_w
    let Aw : Set (Euc N) := {p ∈ K₀ | (p, w) ∈ Bad1}
    have hAw_meas : MeasurableSet Aw :=
      hK₀_meas.inter (hBad1_meas.preimage (measurable_id.prodMk measurable_const))
    have hAw_sub_R : Aw ⊆ R := fun _ hp => hK₀_sub_R hp.1
    have hlow := ls_subset_area_lower hN hBF hR (hR_sub.trans hK.1) hR_fin hmν hν_unit hareaR
      (by positivity) hvert_le hAw_meas hAw_sub_R (hW_sub_14 hw)
    have hfib : (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y}) ≤
        ENNReal.ofReal (2 * γ) := by
      have hw1 : w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [(by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hw : ‖w‖ < 1 / 4)]
      have hpt : ∀ y : Euc (N - 1),
          hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y} ≤
            D.indicator (fun y => 2 * (NK (w, y) - 1)) y := by
        intro y
        by_cases hne : {x ∈ Aw | lsProj hN w x = y}.Nonempty
        · obtain ⟨p, hpAw, hpy⟩ := hne
          have hyD : y ∈ D := hpy ▸ hK₀_proj_D p hpAw.1 w hw
          rw [Set.indicator_of_mem hyD]
          have hge2 : (2 : ℝ≥0∞) ≤ NK (w, y) := by rw [← hpy]; exact hpAw.2
          have hle_NK : hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y} ≤ NK (w, y) := by
            change _ ≤ if w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
              hausdorffEuc 0 {x ∈ K | lsProj hN w x = y} else 0
            simp only [hw1, ↓reduceIte]
            exact measure_mono fun x hx => ⟨hR_sub (hAw_sub_R hx.1), hx.2⟩
          have h2m : NK (w, y) ≤ 2 * (NK (w, y) - 1) := by
            rcases ls_countK_nat_or_top hN K (w, y) with ⟨k, hk⟩ | htop
            · dsimp only [NK] at hge2 ⊢
              rw [hk] at hge2 ⊢
              have hk2 : 2 ≤ k := by exact_mod_cast hge2
              have hsub : (k : ℝ≥0∞) - 1 = ((k - 1 : ℕ) : ℝ≥0∞) := by
                have h1 := (ENNReal.natCast_sub k 1).symm
                rw [Nat.cast_one] at h1
                exact h1
              rw [hsub]
              have : k ≤ 2 * (k - 1) := by omega
              exact_mod_cast this
            · dsimp only [NK]
              rw [htop]; simp
          exact hle_NK.trans h2m
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
      calc (∫⁻ y, hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y})
          ≤ ∫⁻ y, D.indicator (fun y => 2 * (NK (w, y) - 1)) y := lintegral_mono hpt
        _ = 2 * ∫⁻ y in D, (NK (w, y) - 1) := by
            rw [lintegral_indicator isOpen_ball.measurableSet, lintegral_const_mul' _ _ (by simp)]
        _ ≤ 2 * ENNReal.ofReal γ := mul_le_mul_of_nonneg_left hstep2_w bot_le
        _ = ENNReal.ofReal (2 * γ) := by
            symm
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    calc μ Aw ≤ ENNReal.ofReal (4 / 3) * ENNReal.ofReal (2 * γ) +
          ENNReal.ofReal (4 / 3 * (C_vert * σ)) :=
          hlow.trans (add_le_add (mul_le_mul_of_nonneg_left hfib bot_le) le_rfl)
      _ = ENNReal.ofReal (C_a * σ) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C_a, γ]; ring
  · -- Bad2 bound
    refine ls_step3_fubini_markov hK₀_fin hρ₀ hθ₀ hσ hCb_pos.le hBad2_meas ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hstep2_ae] with w hw hstep2_w
    let Aw : Set (Euc N) := {p ∈ K₀ | (p, w) ∈ Bad2}
    have hAw_meas : MeasurableSet Aw :=
      hK₀_meas.inter (hBad2_meas.preimage (measurable_id.prodMk measurable_const))
    have hAw_sub_R : Aw ⊆ R := fun _ hp => hK₀_sub_R hp.1
    have hlow := ls_subset_area_lower hN hBF hR (hR_sub.trans hK.1) hR_fin hmν hν_unit hareaR
      (by positivity) hvert_le hAw_meas hAw_sub_R (hW_sub_14 hw)
    have hfib : (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y}) ≤
        ENNReal.ofReal (((4 : ℝ) ^ (N - 1) / lam) * γ) := by
      have hw1 : w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [(by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hw : ‖w‖ < 1 / 4)]
      let Ew : Set (Euc (N - 1)) := {y | ENNReal.ofReal lam < lsMaxFn (fun z => gw (w, z)) y}
      have hEw_meas : MeasurableSet Ew :=
        measurableSet_lt measurable_const
          (ls_maxFn_measurable (hgw_meas.comp (measurable_const.prodMk measurable_id)))
      have hpt : ∀ y : Euc (N - 1),
          hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y} ≤ Ew.indicator (fun _ => (1 : ℝ≥0∞)) y := by
        intro y
        by_cases hne : {x ∈ Aw | lsProj hN w x = y}.Nonempty
        · obtain ⟨p, hpAw, hpy⟩ := hne
          have hyEw : y ∈ Ew := by rw [← hpy]; exact hpAw.2.2
          rw [Set.indicator_of_mem hyEw]
          have h1 : NK (w, y) = 1 := by rw [← hpy]; exact hpAw.2.1
          have hle : hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y} ≤ NK (w, y) := by
            change _ ≤ if w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
              hausdorffEuc 0 {x ∈ K | lsProj hN w x = y} else 0
            simp only [hw1, ↓reduceIte]
            exact measure_mono fun x hx => ⟨hR_sub (hAw_sub_R hx.1), hx.2⟩
          exact hle.trans h1.le
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
      have hgw_int : (∫⁻ z : Euc (N - 1), gw (w, z)) ≤ ENNReal.ofReal γ := by
        dsimp only [gw]
        rw [lintegral_indicator isOpen_ball.measurableSet]
        exact hstep2_w
      calc (∫⁻ y, hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y})
          ≤ ∫⁻ y, Ew.indicator (fun _ => (1 : ℝ≥0∞)) y := lintegral_mono hpt
        _ = volume Ew := lintegral_indicator_one hEw_meas
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (N - 1) / lam) * ∫⁻ z, gw (w, z) :=
            ls_maxFn_weak_type hNm1 hlam
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (N - 1) / lam) * ENNReal.ofReal γ :=
            mul_le_mul_of_nonneg_left hgw_int bot_le
        _ = ENNReal.ofReal (((4 : ℝ) ^ (N - 1) / lam) * γ) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    calc μ Aw ≤ ENNReal.ofReal (4 / 3) * ENNReal.ofReal (((4 : ℝ) ^ (N - 1) / lam) * γ) +
          ENNReal.ofReal (4 / 3 * (C_vert * σ)) :=
          hlow.trans (add_le_add (mul_le_mul_of_nonneg_left hfib bot_le) le_rfl)
      _ = ENNReal.ofReal (C_b * σ) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C_b, γ]; ring
  · -- Bad3 bound
    refine ls_step3_fubini_markov hK₀_fin hρ₀ hθ₀ hσ hCc_pos.le hBad3_meas ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
    have hw_norm : ‖w‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hw
    let Aw : Set (Euc N) := {p ∈ K₀ | (p, w) ∈ Bad3}
    have hAw_meas : MeasurableSet Aw :=
      hK₀_meas.inter (hBad3_meas.preimage (measurable_id.prodMk measurable_const))
    have hAw_sub_R : Aw ⊆ R := fun _ hp => hK₀_sub_R hp.1
    have hlow := ls_subset_area_lower hN hBF hR (hR_sub.trans hK.1) hR_fin hmν hν_unit hareaR
      (by positivity) hvert_le hAw_meas hAw_sub_R (hW_sub_14 hw)
    have hfib : (∫⁻ y : Euc (N - 1), hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y}) ≤
        ENNReal.ofReal ((1 + (4 : ℝ) ^ (N - 1) / lam) * σ) := by
      have hw1 : w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      let Bw : Set (Euc (N - 1)) := {y | (w, y) ∈ B}
      let Ew : Set (Euc (N - 1)) := {y | ENNReal.ofReal lam < lsMaxFn (fun z => bw (w, z)) y}
      have hBw_meas : MeasurableSet Bw := hB_meas.preimage (measurable_const.prodMk measurable_id)
      have hEw_meas : MeasurableSet Ew :=
        measurableSet_lt measurable_const
          (ls_maxFn_measurable (hbw_meas.comp (measurable_const.prodMk measurable_id)))
      have hpt : ∀ y : Euc (N - 1),
          hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y} ≤ (Bw ∪ Ew).indicator (fun _ => (1 : ℝ≥0∞)) y := by
        intro y
        by_cases hne : {x ∈ Aw | lsProj hN w x = y}.Nonempty
        · obtain ⟨p, hpAw, hpy⟩ := hne
          have hyU : y ∈ Bw ∪ Ew := by rw [← hpy]; exact hpAw.2.2
          rw [Set.indicator_of_mem hyU]
          have h1 : NK (w, y) = 1 := by rw [← hpy]; exact hpAw.2.1
          have hle : hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y} ≤ NK (w, y) := by
            change _ ≤ if w ∈ Metric.closedBall (0 : Euc (N - 1)) 1 then
              hausdorffEuc 0 {x ∈ K | lsProj hN w x = y} else 0
            simp only [hw1, ↓reduceIte]
            exact measure_mono fun x hx => ⟨hR_sub (hAw_sub_R hx.1), hx.2⟩
          exact hle.trans h1.le
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
      have hbw_int : (∫⁻ z : Euc (N - 1), bw (w, z)) ≤ ENNReal.ofReal σ := by
        have heq : (∫⁻ z : Euc (N - 1), bw (w, z)) = volume Bw := by
          rw [← lintegral_indicator_one hBw_meas]
          refine lintegral_congr fun z => ?_
          by_cases hz : (w, z) ∈ B <;> simp [bw, Bw, hz]
        rw [heq]; exact hBvol w hw_norm
      calc (∫⁻ y, hausdorffEuc 0 {x ∈ Aw | lsProj hN w x = y})
          ≤ ∫⁻ y, (Bw ∪ Ew).indicator (fun _ => (1 : ℝ≥0∞)) y := lintegral_mono hpt
        _ = volume (Bw ∪ Ew) := lintegral_indicator_one (hBw_meas.union hEw_meas)
        _ ≤ volume Bw + volume Ew := measure_union_le _ _
        _ ≤ ENNReal.ofReal σ + ENNReal.ofReal ((4 : ℝ) ^ (N - 1) / lam) * ∫⁻ z, bw (w, z) :=
            add_le_add (hBvol w hw_norm) (ls_maxFn_weak_type hNm1 hlam)
        _ ≤ ENNReal.ofReal σ + ENNReal.ofReal ((4 : ℝ) ^ (N - 1) / lam) * ENNReal.ofReal σ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hbw_int bot_le)
        _ = ENNReal.ofReal ((1 + (4 : ℝ) ^ (N - 1) / lam) * σ) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hσ.le (by positivity)]
            congr 1; ring
    calc μ Aw ≤ ENNReal.ofReal (4 / 3) * ENNReal.ofReal ((1 + (4 : ℝ) ^ (N - 1) / lam) * σ) +
          ENNReal.ofReal (4 / 3 * (C_vert * σ)) :=
          hlow.trans (add_le_add (mul_le_mul_of_nonneg_left hfib bot_le) le_rfl)
      _ = ENNReal.ofReal (C_c * σ) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C_c]; ring

private lemma ls_geometric_selection {N : ℕ} (hN : 2 ≤ N)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 / 16 ∧
      ∀ (K : Set (Euc N)) (B : Set (Euc (N - 1) × Euc (N - 1)))
        (w₀ : Euc (N - 1)) (ε η : ℝ),
        0 < ε → ε < σ / 4 → 0 ≤ η → η ≤ σ →
        IsRelClosedIn K (Metric.ball (0 : Euc N) 1) →
        (∀ x ∈ K, |lastCoord hN x| ≤ ε) →
        hausdorffEuc (N - 1) K ≤ ENNReal.ofReal ((1 + η) * unitBallVol (N - 1)) →
        (∀ A : Set (Euc N), MeasurableSet A → A ⊆ Metric.ball (0 : Euc N) 1 →
          hausdorffEuc (N - 1) A < ⊤ → lsAreaData hN A) →
        ‖w₀‖ ≤ 19 / 100 →
        MeasurableSet B →
        (∀ w : Euc (N - 1), ‖w‖ < 1 / 4 →
          volume {y : Euc (N - 1) | (w, y) ∈ B} ≤ ENNReal.ofReal σ) →
        (∀ w ∈ Metric.ball w₀ (1 / 100 : ℝ),
          lsShadow hN K B σ w ∧ lsShadow hN K B σ (-w)) →
        ∃ wStar ∈ Metric.ball w₀ (1 / 400 : ℝ), ∃ S ⊆ K,
          hausdorffEuc (N - 1)
            (Metric.closedBall (0 : Euc (N - 1)) (1 / 2) \ lsProj hN wStar '' S) ≤
              ENNReal.ofReal τ ∧
          (∀ p ∈ S, ∀ q ∈ S,
            800 * dist (lsProj hN wStar p) (lsProj hN wStar q) <
              |lastCoord hN p - lastCoord hN q| →
            lsMeeting hN K B σ wStar) := by
  have hNm1 : 1 ≤ N - 1 := by omega
  obtain ⟨C_hd, hChd_pos, hChd⟩ := ls_hausdorff_le_const_volume (d := N - 1) hNm1
  have hω_pos : 0 < unitBallVol (N - 1) := unitBallVol_pos (N - 1)
  have hωN_pos : 0 < unitBallVol N := unitBallVol_pos N
  let ρ₀ : ℝ := 1 / 200
  have hρ₀ : 0 < ρ₀ := by norm_num [ρ₀]
  let C_ray : ℝ := ((8 : ℝ) ^ N * unitBallVol (N - 1)) / (unitBallVol N * ρ₀)
  have hCray_pos : 0 < C_ray := by positivity
  let θ₀ : ℝ := min (1 / 300) (1 / (200 * C_ray))
  have hθ₀_pos : 0 < θ₀ := by positivity
  let C_max : ℝ := 4 * (16 / ρ₀) ^ (N - 1) * unitBallVol (N - 1) / unitBallVol N
  have hCmax_pos : 0 < C_max := by positivity
  let lam : ℝ := 1 / (100 * C_max)
  have hlam_pos : 0 < lam := by positivity
  let C_γ : ℝ := 2 * ((1 + 2 * ((N - 1 : ℕ) : ℝ)) * unitBallVol (N - 1) + 1)
  have hCγ_pos : 0 < C_γ := by positivity
  let C_vert : ℝ := 2 * C_γ
  have hCvert_pos : 0 < C_vert := by positivity
  let C_a : ℝ := (8 / 3) * C_γ + (4 / 3) * C_vert
  let C_b : ℝ := (4 / 3) * ((4 : ℝ) ^ (N - 1) / lam) * C_γ + (4 / 3) * C_vert
  let C_c : ℝ := (4 / 3) * (1 + (4 : ℝ) ^ (N - 1) / lam) + (4 / 3) * C_vert
  let C_bad : ℝ := (C_a + C_b + C_c) / θ₀
  let C_final : ℝ := C_hd + (2 : ℝ) ^ (N - 1) * (C_γ + C_bad)
  have hCa_pos : 0 < C_a := by positivity
  have hCb_pos : 0 < C_b := by positivity
  have hCc_pos : 0 < C_c := by positivity
  have hCbad_pos : 0 < C_bad := by positivity
  have hCfin_pos : 0 < C_final := by positivity
  let σ : ℝ := min (1 / 32) (τ / C_final)
  have hσ : 0 < σ := by positivity
  have hσ_lt : σ < 1 / 16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hσ_tau : C_final * σ ≤ τ := by
    have h1 : σ ≤ τ / C_final := min_le_right _ _
    have h2 := (le_div_iff₀ hCfin_pos).mp h1
    linarith
  refine ⟨σ, hσ, hσ_lt, ?_⟩
  intro K B w₀ ε η hε hεσ hη hησ hK hflat hKarea hBF hw₀ hB_meas hBvol hshadow
  have hK_meas : MeasurableSet K := by
    obtain ⟨F, hF, hKF⟩ := hK.2
    rw [hKF]
    exact hF.measurableSet.inter isOpen_ball.measurableSet
  have hK_fin : hausdorffEuc (N - 1) K < ⊤ := hKarea.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨R, U, ν, hR, hU, hRU_disj, hK_eq, hmν, hν_unit, hnullU, hareaR, hantipod⟩ :=
    hBF K hK_meas hK.1 hK_fin
  have hR_sub : R ⊆ K := by rw [hK_eq]; exact subset_union_left
  have hR_fin : hausdorffEuc (N - 1) R < ⊤ := (measure_mono hR_sub).trans_lt hK_fin
  let μ : Measure (Euc N) := hausdorffEuc (N - 1)
  let W_BF : Set (Euc (N - 1)) :=
    {w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4) |
      volume (lsProj hN w '' U) = 0 ∧ volume (lsProj hN (-w) '' U) = 0}
  have hWBF_ae : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 4))), w ∈ W_BF := by
    have hneg_null : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 4))),
        volume (lsProj hN (-w) '' U) = 0 := by
      have hmp : MeasurePreserving (Neg.neg : Euc (N - 1) → Euc (N - 1)) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (Neg.neg : Euc (N - 1) → Euc (N - 1)) ⁻¹' Metric.ball (0 : Euc (N - 1)) (1 / 4) =
          Metric.ball (0 : Euc (N - 1)) (1 / 4) := by
        ext w; simp [Metric.mem_ball, dist_zero_right]
      have hmp_res : MeasurePreserving (Neg.neg : Euc (N - 1) → Euc (N - 1))
          (volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 4)))
          (volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 4))) := by
        refine ⟨measurable_neg, ?_⟩
        ext s hs
        rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
          Measure.restrict_apply hs]
        have hinter : (Neg.neg : Euc (N - 1) → Euc (N - 1)) ⁻¹' (s ∩ Metric.ball (0 : Euc (N - 1)) (1 / 4)) =
            (Neg.neg ⁻¹' s) ∩ Metric.ball (0 : Euc (N - 1)) (1 / 4) := by
          rw [Set.preimage_inter, hpre]
        rw [← hinter, hmp.measure_preimage (hs.inter isOpen_ball.measurableSet).nullMeasurableSet]
      exact hmp_res.quasiMeasurePreserving.ae hnullU
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hnullU, hneg_null] with w hw h1 h2
    exact ⟨hw, h1, h2⟩
  have hball400_sub : Metric.ball w₀ (1 / 400 : ℝ) ⊆ Metric.ball (0 : Euc (N - 1)) (1 / 4) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    have htri := dist_triangle w w₀ 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith [Metric.mem_ball.mp hw]
  have hWBF_400 : ∀ᵐ w ∂(volume.restrict (Metric.ball w₀ (1 / 400 : ℝ))), w ∈ W_BF :=
    ae_restrict_of_ae_restrict_of_subset hball400_sub hWBF_ae
  have : (ae (volume.restrict (Metric.ball w₀ (1 / 400 : ℝ)))).NeBot := by
    rw [ae_neBot]
    intro h0
    have h1 := congrArg (fun m : Measure (Euc (N - 1)) => m Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h1
    exact (Metric.measure_ball_pos volume w₀ (by norm_num)).ne' h1
  obtain ⟨wStar, hwStar_in, hwStar_BF⟩ :=
    ((ae_restrict_mem isOpen_ball.measurableSet).and hWBF_400).exists
  obtain ⟨hwStar_norm, hW_sub_w0⟩ := ls_smaller_cone hw₀ hwStar_in
  let W : Set (Euc (N - 1)) := Metric.ball wStar ρ₀
  have hW_sub_14 : W ⊆ Metric.ball (0 : Euc (N - 1)) (1 / 4) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    have htri := dist_triangle w w₀ 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith [Metric.mem_ball.mp (hW_sub_w0 hw)]
  have hW_BF_ae : ∀ᵐ w ∂(volume.restrict W), w ∈ W_BF :=
    ae_restrict_of_ae_restrict_of_subset hW_sub_14 hWBF_ae
  have hwStar_W : wStar ∈ W := Metric.mem_ball_self hρ₀
  let D : Set (Euc (N - 1)) := Metric.ball (0 : Euc (N - 1)) (1 - 2 * σ)
  let NK := lsCountK hN K
  have hNK_meas : Measurable NK := ls_countK_measurable hN hK
  let γ : ℝ := C_γ * σ
  have hstep2 : ∀ w ∈ W, w ∈ W_BF →
      μ U ≤ ENNReal.ofReal γ ∧
      (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) ≤ ENNReal.ofReal (C_vert * σ) ∧
      (∫⁻ y in D, (NK (w, y) - 1)) ≤ ENNReal.ofReal γ := by
    intro w hw hwBF
    have hw_norm : ‖w‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hW_sub_14 hw
    have hshad := hshadow w (hW_sub_w0 hw)
    have hres := ls_step2_antipodal hN hσ hσ_lt hη hησ hR hU hRU_disj hK_eq hmν hν_unit
      hKarea hB_meas hBvol hareaR hantipod hw_norm hshad.1 hshad.2 hwBF.2.1 hwBF.2.2
    refine ⟨hres.1, ?_, hres.2.2⟩
    simpa only [C_vert, C_γ, mul_assoc] using hres.2.1
  have hstep2_star := hstep2 wStar hwStar_W hwStar_BF
  have hU_le : μ U ≤ ENNReal.ofReal γ := hstep2_star.1
  have hvert_le : (∫⁻ x in R, ENNReal.ofReal (1 - |lastCoord hN (ν x)|) ∂μ) ≤
      ENNReal.ofReal (C_vert * σ) := hstep2_star.2.1
  -- Step 3: Good set `S ⊆ K₀`.
  let D_half : Set (Euc (N - 1)) := Metric.closedBall (0 : Euc (N - 1)) (1 / 2)
  let K₀ : Set (Euc N) := {p ∈ R | lsProj hN wStar p ∈ D_half}
  have hK₀_meas : MeasurableSet K₀ :=
    hR.inter (isClosed_closedBall.preimage (ls_proj_continuous hN wStar)).measurableSet
  have hK₀_sub_R : K₀ ⊆ R := fun _ hp => hp.1
  have hK₀_fin : μ K₀ < ⊤ := (measure_mono hK₀_sub_R).trans_lt hR_fin
  have hK₀_proj_D : ∀ p ∈ K₀, ∀ w ∈ W, lsProj hN w p ∈ D := by
    intro p hp w hw
    rw [Metric.mem_ball, dist_zero_right]
    have hp_half : ‖lsProj hN wStar p‖ ≤ 1 / 2 := by
      simpa [D_half, Metric.mem_closedBall, dist_zero_right] using hp.2
    have hdiff : lsProj hN w p = lsProj hN wStar p + lastCoord hN p • (wStar - w) := by
      unfold lsProj; rw [smul_sub]; abel
    rw [hdiff]
    have h1 := norm_add_le (lsProj hN wStar p) (lastCoord hN p • (wStar - w))
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hzp : |lastCoord hN p| ≤ ε := hflat p (hR_sub hp.1)
    have hww : ‖wStar - w‖ < ρ₀ := by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hw
    have hprod : |lastCoord hN p| * ‖wStar - w‖ ≤ ε * ρ₀ :=
      mul_le_mul hzp hww.le (norm_nonneg _) hε.le
    dsimp only [ρ₀] at hprod
    linarith
  let gw : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => D.indicator (fun y => NK (p.1, y) - 1) p.2
  let bw : Euc (N - 1) × Euc (N - 1) → ℝ≥0∞ := fun p => B.indicator (fun _ => (1 : ℝ≥0∞)) p
  let Bad1 : Set (Euc N × Euc (N - 1)) := {q | (2 : ℝ≥0∞) ≤ NK (q.2, lsProj hN q.2 q.1)}
  let Bad2 : Set (Euc N × Euc (N - 1)) :=
    {q | NK (q.2, lsProj hN q.2 q.1) = 1 ∧
      ENNReal.ofReal lam < lsMaxFn (fun z => gw (q.2, z)) (lsProj hN q.2 q.1)}
  let Bad3 : Set (Euc N × Euc (N - 1)) :=
    {q | NK (q.2, lsProj hN q.2 q.1) = 1 ∧
      ((q.2, lsProj hN q.2 q.1) ∈ B ∨
        ENNReal.ofReal lam < lsMaxFn (fun z => bw (q.2, z)) (lsProj hN q.2 q.1))}
  have hstep2_ae : ∀ᵐ w ∂(volume.restrict W),
      (∫⁻ y in D, (NK (w, y) - 1)) ≤ ENNReal.ofReal (C_γ * σ) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hW_BF_ae] with w hw hwBF
    exact (hstep2 w hw hwBF).2.2
  obtain ⟨hbad1_bound, hbad2_bound, hbad3_bound⟩ :=
    ls_step3_bad_bounds hN hρ₀ hσ hθ₀_pos hlam_pos hCγ_pos hCvert_pos
      hK hR hR_sub hR_fin hmν hν_unit hBF hareaR hvert_le hB_meas hBvol hW_sub_14 hstep2_ae
      hK₀_meas hK₀_sub_R hK₀_proj_D
  let S : Set (Euc N) := {p ∈ K₀ |
    volume {w ∈ W | (p, w) ∈ Bad1} < ENNReal.ofReal θ₀ * volume W ∧
    volume {w ∈ W | (p, w) ∈ Bad2} < ENNReal.ofReal θ₀ * volume W ∧
    volume {w ∈ W | (p, w) ∈ Bad3} < ENNReal.ofReal θ₀ * volume W}
  have hS_sub_K₀ : S ⊆ K₀ := fun _ hp => hp.1
  have hS_sub_K : S ⊆ K := hS_sub_K₀.trans (hK₀_sub_R.trans hR_sub)
  refine ⟨wStar, hwStar_in, S, hS_sub_K, ?_, ?_⟩
  · -- Projection complement bound.
    have hK₀_diff_S : μ (K₀ \ S) ≤ ENNReal.ofReal (C_bad * σ) := by
      have hsub : K₀ \ S ⊆
          {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad1}} ∪
          {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad2}} ∪
          {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad3}} := by
        intro p ⟨hpK₀, hpnotS⟩
        by_contra hnot
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hnot
        exact hpnotS ⟨hpK₀, hnot.1.1 hpK₀, hnot.1.2 hpK₀, hnot.2 hpK₀⟩
      calc μ (K₀ \ S)
          ≤ μ ({p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad1}} ∪
              {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad2}}) +
            μ {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad3}} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ (μ {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad1}} +
              μ {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad2}}) +
            μ {p ∈ K₀ | ENNReal.ofReal θ₀ * volume W ≤ volume {w ∈ W | (p, w) ∈ Bad3}} :=
            add_le_add (measure_union_le _ _) le_rfl
        _ ≤ (ENNReal.ofReal ((C_a / θ₀) * σ) + ENNReal.ofReal ((C_b / θ₀) * σ)) +
            ENNReal.ofReal ((C_c / θ₀) * σ) :=
            add_le_add (add_le_add hbad1_bound hbad2_bound) hbad3_bound
        _ = ENNReal.ofReal (C_bad * σ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [C_bad]; ring
    have hcov : D_half \ lsProj hN wStar '' S ⊆
        (D_half \ lsProj hN wStar '' K) ∪ (lsProj hN wStar '' U) ∪ (lsProj hN wStar '' (K₀ \ S)) := by
      intro y ⟨hyD, hyS⟩
      by_cases hyK : y ∈ lsProj hN wStar '' K
      · obtain ⟨p, hpK, rfl⟩ := hyK
        rw [hK_eq] at hpK
        rcases hpK with hpR | hpU
        · exact Or.inr ⟨p, ⟨⟨hpR, hyD⟩, fun hpS => hyS ⟨p, hpS, rfl⟩⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨p, hpU, rfl⟩)
      · exact Or.inl (Or.inl ⟨hyD, hyK⟩)
    let μH' : Measure (Euc (N - 1)) := hausdorffEuc (N - 1)
    have hmiss_K : μH' (D_half \ lsProj hN wStar '' K) ≤ ENNReal.ofReal (C_hd * σ) := by
      have hDhalf_sub_D : Metric.ball (0 : Euc (N - 1)) (1 / 2) ⊆ D :=
        Metric.ball_subset_ball (by linarith)
      have hsub1 : D_half \ lsProj hN wStar '' K ⊆
          (D_half \ Metric.ball (0 : Euc (N - 1)) (1 / 2)) ∪
          {y : Euc (N - 1) | (wStar, y) ∈ B} := by
        intro y ⟨hyD, hyK⟩
        by_cases hyb : y ∈ Metric.ball (0 : Euc (N - 1)) (1 / 2)
        · exact Or.inr ((hshadow wStar (hW_sub_w0 hwStar_W)).1 y (hDhalf_sub_D hyb) hyK)
        · exact Or.inl ⟨hyD, hyb⟩
      have hbdry0 : volume (D_half \ Metric.ball (0 : Euc (N - 1)) (1 / 2)) = 0 := by
        have : Nontrivial (Euc (N - 1)) := by
          refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩⟩
          intro h
          have h0 := congrArg (fun x : Euc (N - 1) => x ⟨0, by omega⟩) h
          simp [EuclideanSpace.single] at h0
        have heq := Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure (Euc (N - 1))) 0 (1 / 2)
        have hsub : Metric.ball (0 : Euc (N - 1)) (1 / 2) ⊆ D_half := Metric.ball_subset_closedBall
        have hfin : volume (Metric.ball (0 : Euc (N - 1)) (1 / 2)) ≠ ⊤ := ls_ball_finite 0 (1 / 2)
        rw [measure_sdiff hsub isOpen_ball.nullMeasurableSet hfin, heq, tsub_self]
      have hvol_le : volume (D_half \ lsProj hN wStar '' K) ≤ ENNReal.ofReal σ := by
        calc volume (D_half \ lsProj hN wStar '' K)
            ≤ volume (D_half \ Metric.ball (0 : Euc (N - 1)) (1 / 2)) +
              volume {y : Euc (N - 1) | (wStar, y) ∈ B} :=
              (measure_mono hsub1).trans (measure_union_le _ _)
          _ = volume {y : Euc (N - 1) | (wStar, y) ∈ B} := by rw [hbdry0, zero_add]
          _ ≤ ENNReal.ofReal σ := hBvol wStar (by linarith)
      calc μH' (D_half \ lsProj hN wStar '' K)
          ≤ ENNReal.ofReal C_hd * volume (D_half \ lsProj hN wStar '' K) := hChd _
        _ ≤ ENNReal.ofReal C_hd * ENNReal.ofReal σ := mul_le_mul_of_nonneg_left hvol_le bot_le
        _ = ENNReal.ofReal (C_hd * σ) := by rw [← ENNReal.ofReal_mul hChd_pos.le]
    have hwStar_14 : ‖wStar‖ ≤ 1 / 4 := hwStar_norm.trans (by norm_num)
    calc μH' (D_half \ lsProj hN wStar '' S)
        ≤ μH' ((D_half \ lsProj hN wStar '' K) ∪ (lsProj hN wStar '' U)) +
          μH' (lsProj hN wStar '' (K₀ \ S)) := (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ (μH' (D_half \ lsProj hN wStar '' K) + μH' (lsProj hN wStar '' U)) +
          μH' (lsProj hN wStar '' (K₀ \ S)) := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal (C_hd * σ) + ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) * μ U) +
          ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) * μ (K₀ \ S) :=
          add_le_add (add_le_add hmiss_K (ls_hausdorff_proj_image hN hwStar_14 U))
            (ls_hausdorff_proj_image hN hwStar_14 (K₀ \ S))
      _ ≤ (ENNReal.ofReal (C_hd * σ) + ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) * ENNReal.ofReal γ) +
          ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) * ENNReal.ofReal (C_bad * σ) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU_le bot_le))
            (mul_le_mul_of_nonneg_left hK₀_diff_S bot_le)
      _ = ENNReal.ofReal (C_final * σ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C_final, γ]; ring
      _ ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal hσ_tau
  · -- Step 4: invoke `ls_step4_meeting`.
    intro p hpS q hqS hsteep
    have hθ_3 : 3 * θ₀ ≤ 1 / 100 := by linarith [min_le_left (1 / 300 : ℝ) (1 / (200 * C_ray))]
    have hθ_ray : 2 * θ₀ * C_ray ≤ 1 / 100 := by
      have h1 : θ₀ ≤ 1 / (200 * C_ray) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * C_ray)).mp h1
      linarith
    have hcall : ∀ p₁ ∈ S, ∀ p₂ ∈ S, lastCoord hN p₂ < lastCoord hN p₁ →
        800 * dist (lsProj hN wStar p₁) (lsProj hN wStar p₂) < lastCoord hN p₁ - lastCoord hN p₂ →
        lsMeeting hN K B σ wStar := fun p₁ hp₁S p₂ hp₂S hzlt hslope =>
      ls_step4_meeting hN hσ hσ_lt hε hεσ hθ₀_pos hlam_pos hθ_3 hθ_ray rfl
        hK hflat hK_fin hB_meas hwStar_norm hW_sub_14
        (hS_sub_K hp₁S) (hS_sub_K hp₂S)
        (by simpa [D_half, Metric.mem_closedBall, dist_zero_right] using hp₁S.1.2)
        (by simpa [D_half, Metric.mem_closedBall, dist_zero_right] using hp₂S.1.2)
        hzlt hslope hp₁S.2.1 hp₁S.2.2.1 hp₁S.2.2.2 hp₂S.2.1 hp₂S.2.2.2
    rcases lt_trichotomy (lastCoord hN q) (lastCoord hN p) with hlt | heq | hgt
    · rw [abs_of_pos (sub_pos.mpr hlt)] at hsteep
      exact hcall p hpS q hqS hlt hsteep
    · rw [heq, sub_self, abs_zero] at hsteep
      have : (0 : ℝ) ≤ 800 * dist (lsProj hN wStar p) (lsProj hN wStar q) := by positivity
      linarith
    · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub, dist_comm] at hsteep
      exact hcall q hqS p hpS hgt hsteep

private lemma ls_affine_dichotomy {N : ℕ} (hN : 2 ≤ N)
    {wStar : Euc (N - 1)} {M : ℝ} (hM : 0 ≤ M)
    (u v : Euc N) {G : Set (Euc (N - 1))}
    (hG : G ⊆ Metric.ball wStar (1 / 200 : ℝ))
    (hvol : (volume (Metric.ball wStar (1 / 200 : ℝ))).toReal / 2 ≤
      (volume G).toReal)
    (hsmall : ∀ w ∈ G, |lsDot hN u w| ≤ M ∨ |lsDot hN v w| ≤ M) :
    (∀ w ∈ Metric.ball wStar (1 / 200 : ℝ),
      |lsDot hN u w| ≤ (1 + 2 * cAffineAC N) * M) ∨
    (∀ w ∈ Metric.ball wStar (1 / 200 : ℝ),
      |lsDot hN v w| ≤ (1 + 2 * cAffineAC N) * M) := by
  let W := Metric.ball wStar (1 / 200 : ℝ)
  let A (b : Euc N) := {w ∈ W | |lsDot hN b w| ≤ M}
  have hA (b : Euc N) : A b ⊆ W := fun _ hw => hw.1
  have hm (b : Euc N) : MeasurableSet (A b) := by
    have hc : Continuous (fun w => lsDot hN b w) := by
      unfold lsDot
      fun_prop
    exact isOpen_ball.measurableSet.inter
      (isClosed_le hc.abs continuous_const).measurableSet
  have hf (b : Euc N) : volume (A b) ≠ ⊤ :=
    ne_of_lt ((measure_mono (hA b)).trans_lt
      (lt_top_iff_ne_top.mpr (ls_ball_finite wStar (1 / 200))))
  have hsub : G ⊆ A u ∪ A v := by
    intro w hw
    rcases hsmall w hw with h | h
    · exact Or.inl ⟨hG hw, h⟩
    · exact Or.inr ⟨hG hw, h⟩
  have hle : (volume G).toReal ≤ (volume (A u)).toReal + (volume (A v)).toReal := by
    rw [← ENNReal.toReal_add (hf u) (hf v)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf u, hf v⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  have hac (b : Euc N) (hb : (volume W).toReal / 4 ≤ (volume (A b)).toReal) :
      ∀ w ∈ W, |lsDot hN b w| ≤ (1 + 2 * cAffineAC N) * M := by
    exact (lemma_4_2_affine_anticoncentration hN
      (α := projHoriz hN b) (β := lastCoord hN b)
      (ρ₀ := 1 / 200) (by norm_num) hM (hA b) (hm b) hb
      (fun _ hw => hw.2)).2
  change (volume W).toReal / 2 ≤ (volume G).toReal at hvol
  by_cases hu : (volume W).toReal / 4 ≤ (volume (A u)).toReal
  · exact Or.inl (hac u hu)
  · exact Or.inr (hac v (by linarith))

private lemma ls_no_meeting {N : ℕ} (hN : 2 ≤ N)
    {K : Set (Euc N)} {B : Set (Euc (N - 1) × Euc (N - 1))}
    {σ M c : ℝ} {u : Euc N → Euc N} {a : AffineMapN N}
    {wStar : Euc (N - 1)}
    (hM : 0 < M) (hgap : (1 + 2 * cAffineAC N) * M + M < c)
    (hctrl : lsControl hN K B σ M u a)
    (hcone : ∀ w ∈ Metric.ball wStar (1 / 200 : ℝ), ‖w‖ < 1 / 4 ∧
      ∀ q ∈ Metric.ball (0 : Euc N) 1, c ≤ |lsDot hN (a.eval q) w|) :
    ¬ lsMeeting hN K B σ wStar := by
  rintro ⟨q, hq, hz, ⟨wp, hwp, hup⟩, ⟨wm, hwm, hdown⟩, hvol⟩
  let W := Metric.ball wStar (1 / 200 : ℝ)
  let G := {w ∈ W | lsUp hN K B σ q w ∨ lsDown hN K B σ q w}
  have hsmall : ∀ w ∈ G,
      |lsDot hN (u q - a.eval q) w| ≤ M ∨ |lsDot hN (u q) w| ≤ M := by
    intro w hw
    have hs := hctrl q hq hz w (hcone w hw.1).1
    exact hw.2.imp hs.1 hs.2
  have hp := (hctrl q hq hz wp (hcone wp hwp).1).1 hup
  have hm := (hctrl q hq hz wm (hcone wm hwm).1).2 hdown
  rcases ls_affine_dichotomy hN hM.le (u q - a.eval q) (u q)
      (G := G) (wStar := wStar) (fun _ hw => hw.1) hvol hsmall with h | h
  · exact ls_dot_conflict hN ((hcone wm hwm).2 q hq) hm (h wm hwm) (by linarith)
  · exact ls_dot_conflict hN ((hcone wp hwp).2 q hq) (h wp hwp) hp hgap

private lemma ls_clamp_dist {ε a b : ℝ} :
    |max (-ε) (min ε a) - max (-ε) (min ε b)| ≤ |a - b| := by
  have hle (x y : ℝ) :
      max (-ε) (min ε x) ≤ max (-ε) (min ε y) + |x - y| := by
    have hn := abs_nonneg (x - y)
    apply max_le
    · exact le_add_of_le_of_nonneg (le_max_left _ _) hn
    · by_cases h : ε ≤ y
      · have he : ε ≤ max (-ε) (min ε y) := by
          rw [min_eq_left h]
          exact le_max_right _ _
        exact (min_le_left _ _).trans (le_add_of_le_of_nonneg he hn)
      · have he : y ≤ max (-ε) (min ε y) := by
          rw [min_eq_right (le_of_not_ge h)]
          exact le_max_right _ _
        exact (min_le_right _ _).trans (by linarith [le_abs_self (x - y)])
  have h₁ := hle a b
  have h₂ := hle b a
  rw [abs_sub_comm b a] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ls_extend_height {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} {S : Set (Euc N)} {ε : ℝ}
    (hε : 0 ≤ ε) (hflat : ∀ p ∈ S, |lastCoord hN p| ≤ ε)
    (hslope : ∀ p ∈ S, ∀ q ∈ S, |lastCoord hN p - lastCoord hN q| ≤
      800 * dist (lsProj hN w p) (lsProj hN w q)) :
    ∃ φ : Euc (N - 1) → ℝ, LipschitzWith 800 φ ∧
      (∀ y, |φ y| ≤ ε) ∧
      ∀ p ∈ S, φ (lsProj hN w p) = lastCoord hN p := by
  let π := lsProj hN w
  have hex : ∀ y : Euc (N - 1), ∃ z : ℝ, ∀ p ∈ S, π p = y → lastCoord hN p = z := by
    intro y
    by_cases hy : y ∈ π '' S
    · obtain ⟨q, hq, hqy⟩ := hy
      refine ⟨lastCoord hN q, ?_⟩
      intro p hp hpy
      have h := hslope p hp q hq
      change |lastCoord hN p - lastCoord hN q| ≤ 800 * dist (π p) (π q) at h
      rw [hpy, hqy, dist_self, mul_zero] at h
      obtain ⟨h₁, h₂⟩ := abs_le.mp h
      linarith
    · exact ⟨0, fun p hp hpy => (hy ⟨p, hp, hpy⟩).elim⟩
  choose f hf using hex
  have hLip : LipschitzOnWith 800 f (π '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [Real.dist_eq, ← hf _ p hp rfl, ← hf _ q hq rfl]
    norm_num
    exact hslope p hp q hq
  obtain ⟨g, hg, he⟩ := hLip.extend_real
  let φ := fun y => max (-ε) (min ε (g y))
  refine ⟨φ, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hg.dist_le_mul x y
    rw [Real.dist_eq] at h
    rw [Real.dist_eq]
    exact (ls_clamp_dist (ε := ε) (a := g x) (b := g y)).trans h
  · intro y
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro p hp
    have hx : π p ∈ π '' S := ⟨p, hp, rfl⟩
    have hg' : g (π p) = f (π p) := (he hx).symm
    obtain ⟨hl, hr⟩ := abs_le.mp (hflat p hp)
    change max (-ε) (min ε (g (π p))) = lastCoord hN p
    rw [hg', ← hf _ p hp rfl, min_eq_right hr, max_eq_right hl]

private def lsGraphMap {N : ℕ} (hN : 2 ≤ N) (w : Euc (N - 1))
    (φ : Euc (N - 1) → ℝ) (y : Euc (N - 1)) : Euc N :=
  mkPairEuc hN (y + φ y • w) (φ y)

private lemma ls_graph_lip {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} {φ : Euc (N - 1) → ℝ}
    (hw : ‖w‖ ≤ 1 / 5) (hφ : LipschitzWith 800 φ) :
    LipschitzWith 1200 (lsGraphMap hN w φ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let g := lsGraphMap hN w φ
  have hφxy : |φ x - φ y| ≤ 800 * ‖x - y‖ := by
    have h := hφ.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h
    norm_num at h
    exact h
  have he := ls_norm_sub_sq hN (g x) (g y)
  simp only [g, lsGraphMap, ls_fst, ls_snd] at he
  have hadd : x + φ x • w - (y + φ y • w) =
      x - y + (φ x - φ y) • w := by
    rw [sub_smul]
    abel
  rw [hadd] at he
  have h₁ : ‖g x - g y‖ ≤ ‖x - y + (φ x - φ y) • w‖ + |φ x - φ y| := by
    apply le_of_sq_le_sq _ (by positivity)
    dsimp only [g, lsGraphMap]
    rw [he]
    nlinarith [mul_nonneg (norm_nonneg (x - y + (φ x - φ y) • w))
      (abs_nonneg (φ x - φ y)), sq_abs (φ x - φ y)]
  have h₂ := norm_add_le (x - y) ((φ x - φ y) • w)
  rw [norm_smul, Real.norm_eq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hw (abs_nonneg (φ x - φ y))
  rw [dist_eq_norm, dist_eq_norm]
  norm_num
  change ‖g x - g y‖ ≤ 1200 * ‖x - y‖
  linarith [norm_nonneg (x - y)]

private lemma ls_graph_recovers {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} {φ : Euc (N - 1) → ℝ} {x : Euc N}
    (he : φ (lsProj hN w x) = lastCoord hN x) :
    lsGraphMap hN w φ (lsProj hN w x) = x := by
  unfold lsGraphMap
  rw [he]
  unfold lsProj
  rw [sub_add_cancel]
  exact ls_pair_eta hN x

private lemma ls_graph_missing {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} {φ : Euc (N - 1) → ℝ}
    {K S : Set (Euc N)} (hS : S ⊆ K)
    (he : ∀ p ∈ S, φ (lsProj hN w p) = lastCoord hN p)
    (D : Set (Euc (N - 1))) :
    (lsGraphMap hN w φ '' D) \ K ⊆
      lsGraphMap hN w φ '' (D \ lsProj hN w '' S) := by
  rintro x ⟨⟨y, hy, rfl⟩, hn⟩
  refine ⟨y, ⟨hy, ?_⟩, rfl⟩
  rintro ⟨p, hp, rfl⟩
  apply hn
  rw [ls_graph_recovers hN (he p hp)]
  exact hS hp

private lemma ls_hausdorff_image {N : ℕ} (hN : 2 ≤ N)
    {g : Euc (N - 1) → Euc N} (hg : LipschitzWith 1200 g)
    (D : Set (Euc (N - 1))) :
    hausdorffEuc (N - 1) (g '' D) ≤
      ENNReal.ofReal ((1200 : ℝ) ^ (N - 1)) * hausdorffEuc (N - 1) D := by
  have hd : N - 1 ≠ 0 := by omega
  have hd' : 0 ≤ ((N - 1 : ℕ) : ℝ) := by positivity
  have hraw :
      μH[((N - 1 : ℕ) : ℝ)] (g '' D) ≤
        ENNReal.ofReal ((1200 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] D := by
    have h := hg.hausdorffMeasure_image_le hd' D
    rw [ENNReal.ofReal_pow (by norm_num)]
    simpa [ENNReal.rpow_natCast, NNReal.rpow_natCast] using h
  unfold hausdorffEuc
  simp only [hd, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal ((1200 : ℝ) ^ (N - 1)))]
  exact mul_le_mul_of_nonneg_left hraw bot_le

private lemma ls_graph_cost {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} {φ : Euc (N - 1) → ℝ}
    {K S : Set (Euc N)} {θ : ℝ}
    (hw : ‖w‖ ≤ 1 / 5) (hφ : LipschitzWith 800 φ) (hS : S ⊆ K)
    (he : ∀ p ∈ S, φ (lsProj hN w p) = lastCoord hN p)
    (D : Set (Euc (N - 1)))
    (hmiss : hausdorffEuc (N - 1) (D \ lsProj hN w '' S) ≤
      ENNReal.ofReal (θ / (1200 : ℝ) ^ (N - 1))) :
    hausdorffEuc (N - 1) ((lsGraphMap hN w φ '' D) \ K) ≤ ENNReal.ofReal θ := by
  calc
    _ ≤ hausdorffEuc (N - 1)
        (lsGraphMap hN w φ '' (D \ lsProj hN w '' S)) :=
      measure_mono (ls_graph_missing hN hS he D)
    _ ≤ ENNReal.ofReal ((1200 : ℝ) ^ (N - 1)) *
        hausdorffEuc (N - 1) (D \ lsProj hN w '' S) :=
      ls_hausdorff_image hN (ls_graph_lip hN hw hφ) _
    _ ≤ ENNReal.ofReal ((1200 : ℝ) ^ (N - 1)) *
        ENNReal.ofReal (θ / (1200 : ℝ) ^ (N - 1)) :=
      mul_le_mul_of_nonneg_left hmiss bot_le
    _ = ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

private lemma ls_zero_on_graph {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} {φ : Euc (N - 1) → ℝ} {ε : ℝ}
    (hw : ‖w‖ ≤ 1 / 5) (hφ : ∀ y, |φ y| ≤ ε) (hε : ε < 1 / 64)
    {x : Euc N} (hx : x ∈ Metric.ball (0 : Euc N) (7 / 16))
    (hz : lastCoord hN x - φ (lsProj hN w x) = 0) :
    x ∈ lsGraphMap hN w φ '' Metric.closedBall (0 : Euc (N - 1)) (1 / 2) := by
  have he : φ (lsProj hN w x) = lastCoord hN x := by linarith
  refine ⟨lsProj hN w x, ?_, ls_graph_recovers hN he⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxn : ‖x‖ < 7 / 16 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hlast := hφ (lsProj hN w x)
  rw [he] at hlast
  have ht := norm_sub_le (projHoriz hN x) (lastCoord hN x • w)
  rw [norm_smul, Real.norm_eq_abs] at ht
  have hm := mul_le_mul_of_nonneg_left hw (abs_nonneg (lastCoord hN x))
  unfold lsProj
  linarith [ls_horiz_le hN x]

private lemma ls_separates {N : ℕ} (hN : 2 ≤ N)
    {w : Euc (N - 1)} {φ : Euc (N - 1) → ℝ} {ε : ℝ}
    (hw : ‖w‖ ≤ 1 / 5) (hφ : LipschitzWith 800 φ)
    (hb : ∀ y, |φ y| ≤ ε) (hε : ε < 1 / 64) :
    let Γ := lsGraphMap hN w φ '' Metric.closedBall (0 : Euc (N - 1)) (1 / 2)
    ∀ x ∈ Metric.ball (0 : Euc N) (7 / 16) ∩ {x | ε < lastCoord hN x},
      ∀ y ∈ Metric.ball (0 : Euc N) (7 / 16) ∩ {x | lastCoord hN x < -ε},
        ¬ JoinedIn (Metric.ball (0 : Euc N) (7 / 16) \ Γ) x y := by
  intro Γ x hx y hy hjoin
  let f := fun p : Euc N => lastCoord hN p - φ (lsProj hN w p)
  have hf : Continuous f :=
    (ls_last_lip hN).continuous.sub (hφ.continuous.comp (ls_proj_continuous hN w))
  have hfx : 0 < f x := by
    have h := (abs_le.mp (hb (lsProj hN w x))).2
    have hx2 : ε < lastCoord hN x := hx.2
    exact sub_pos.mpr (h.trans_lt hx2)
  have hfy : f y < 0 := by
    have h := (abs_le.mp (hb (lsProj hN w y))).1
    have hy2 : lastCoord hN y < -ε := hy.2
    exact sub_neg.mpr (hy2.trans_le h)
  obtain ⟨p, hp⟩ := hjoin
  have hzero : (0 : ℝ) ∈ Icc ((f ∘ p) 1) ((f ∘ p) 0) := by
    simp only [Function.comp_apply, p.source, p.target]
    exact ⟨hfy.le, hfx.le⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 (hf.comp p.continuous) hzero
  exact (hp t).2 (ls_zero_on_graph hN hw hb hε (hp t).1 ht)

private lemma ls_density_zero_of_avoid {N : ℕ} {Q : Set (Euc N)} {x : Euc N}
    (h : Qᶜ ∈ 𝓝 x) : HasDensityZero Q x := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  unfold HasDensityZero
  refine (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr' ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r :=
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev] with t ht
  have he : Q ∩ Metric.ball x t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (hs (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy.2).trans ht))) hy.1
  simp [he]

private lemma ls_ball_toReal {N : ℕ} (x : Euc N) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal =
      r ^ Module.finrank ℝ (Euc N) * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume x hr]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal, hr.le]

private lemma ls_halfball_not_zero {N : ℕ} {Q : Set (Euc N)} {x v : Euc N}
    (hv : ‖v‖ = 1)
    (hloc : ∀ᶠ y in 𝓝 x, 0 < inner ℝ (y - x) v → y ∈ Q) :
    ¬ HasDensityZero Q x := by
  intro hz
  obtain ⟨r₀, hr₀, hloc'⟩ := Metric.mem_nhds_iff.mp hloc
  let d := Module.finrank ℝ (Euc N)
  have hc : 0 < (1 / 2 : ℝ) ^ d := by positivity
  unfold HasDensityZero at hz
  have hev := hz.eventually (gt_mem_nhds hc)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < r₀ :=
    (eventually_lt_nhds hr₀).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, ⟨hr, hr'⟩, hratio⟩ := ((hpos.and hsmall).and hev).exists
  let z := x + (r / 2) • v
  have hr2 : 0 < r / 2 := by positivity
  have hzx : dist z x = r / 2 := by
    rw [dist_eq_norm]
    unfold z
    rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hr2.le]
  have hsub : Metric.ball z (r / 2) ⊆ Q ∩ Metric.ball x r := by
    intro y hy
    have hdist := Metric.mem_ball.mp hy
    have hyx : dist y x < r := by
      linarith [dist_triangle y z x]
    refine ⟨?_, Metric.mem_ball.mpr hyx⟩
    apply hloc' (Metric.mem_ball.mpr (hyx.trans hr'))
    have hi := norm_inner_le_norm (𝕜 := ℝ) (y - z) v
    rw [Real.norm_eq_abs, hv, mul_one] at hi
    rw [dist_eq_norm] at hdist
    have hlo := (abs_le.mp hi).1
    have he : inner ℝ (y - z) v = inner ℝ (y - x) v - r / 2 := by
      unfold z
      rw [sub_add_eq_sub_sub, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv]
      ring
    rw [he] at hlo
    linarith
  have hfin : volume (Q ∩ Metric.ball x r) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt
      (lt_top_iff_ne_top.mpr (ls_ball_finite x r)))
  have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
  have hvol : 0 < (volume (Metric.ball x r)).toReal := by
    apply ENNReal.toReal_pos _ (ls_ball_finite x r)
    exact ne_of_gt (isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩)
  have hscale : (volume (Metric.ball z (r / 2))).toReal =
      (1 / 2 : ℝ) ^ d * (volume (Metric.ball x r)).toReal := by
    rw [ls_ball_toReal z hr2, ls_ball_toReal x hr]
    change (r / 2) ^ d * _ = (1 / 2 : ℝ) ^ d * (r ^ d * _)
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring, mul_pow, mul_assoc]
  rw [hscale] at hmono
  exact (not_lt_of_ge ((le_div_iff₀ hvol).mpr hmono)) hratio

private lemma ls_boundaries_local {N : ℕ} {Q : Set (Euc N)} {x : Euc N}
    (h : Q ∈ 𝓝 x ∨ Qᶜ ∈ 𝓝 x) :
    x ∉ essentialBoundary Q ∧ x ∉ reducedBoundary Q := by
  constructor
  · intro hx
    rcases h with h | h
    · apply hx.2
      apply ls_density_zero_of_avoid
      simpa only [compl_compl] using h
    · exact hx.1 (ls_density_zero_of_avoid h)
  · rintro ⟨ν, hν, hz⟩
    have hn : ‖ν‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hν
    let H := {y : Euc N | 0 < inner ℝ (y - x) ν}
    rcases h with h | h
    · have hn' : ‖-ν‖ = 1 := by rw [norm_neg, hn]
      apply ls_halfball_not_zero (Q := symmDiff Q H) (x := x) hn' _ hz
      filter_upwards [h] with y hy
      intro hneg
      rw [inner_neg_right] at hneg
      have hnot : y ∉ H := by
        change ¬ 0 < inner ℝ (y - x) ν
        linarith
      exact Or.inl ⟨hy, hnot⟩
    · apply ls_halfball_not_zero (Q := symmDiff Q H) (x := x) hn _ hz
      filter_upwards [h] with y hy
      intro hpos
      exact Or.inr ⟨hpos, hy⟩

private lemma ls_perimeter {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K Γ : Set (Euc N)} {f : Euc N → ℝ}
    (hK : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hKfin : hausdorffEuc (N - 1) K < ⊤)
    (hΓfin : hausdorffEuc (N - 1) (Γ \ K) < ⊤)
    (hf : Continuous f)
    (hz : ∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), f x = 0 → x ∈ Γ) :
    let U := Metric.ball (0 : Euc N) (7 / 16)
    let Q := {x ∈ U | 0 < f x}
    MeasurableSet Q ∧ perimeter Q U < ⊤ ∧
      perimeter Q (U \ K) ≤ hausdorffEuc (N - 1) (Γ \ K) := by
  intro U Q
  have hU : IsOpen U := isOpen_ball
  have hQ : IsOpen Q := hU.inter (isOpen_lt continuous_const hf)
  have hΓ : hausdorffEuc (N - 1) Γ < ⊤ := by
    have hsub : Γ ⊆ (Γ \ K) ∪ K := by
      intro x hx
      by_cases hk : x ∈ K
      · exact Or.inr hk
      · exact Or.inl ⟨hx, hk⟩
    exact lt_of_le_of_lt
      ((measure_mono hsub).trans (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hΓfin, hKfin⟩)
  have hloc (x : Euc N) (hx : x ∈ U) (hn : x ∉ Γ) :
      x ∉ essentialBoundary Q ∧ x ∉ reducedBoundary Q := by
    have hne : f x ≠ 0 := fun he => hn (hz x hx he)
    apply ls_boundaries_local
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      have he : {y | f y < 0} ∈ 𝓝 x :=
        (isOpen_lt hf continuous_const).mem_nhds hneg
      apply Filter.mem_of_superset he
      intro y hy
      exact fun hyQ => (not_lt_of_ge (le_of_lt hy)) hyQ.2
    · left
      exact hQ.mem_nhds ⟨hx, hpos⟩
  have he : essentialBoundary Q ∩ U ⊆ Γ := by
    intro x hx
    by_contra hn
    exact (hloc x hx.2 hn).1 hx.1
  have hr : reducedBoundary Q ∩ U ⊆ Γ := by
    intro x hx
    by_contra hn
    exact (hloc x hx.2 hn).2 hx.1
  have hsubU : U ⊆ Metric.ball (0 : Euc N) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hUK : IsOpen (U \ K) := ls_open_complement hK hU hsubU
  have he' : essentialBoundary Q ∩ (U \ K) ⊆ Γ \ K := by
    intro x hx
    exact ⟨he ⟨hx.1, hx.2.1⟩, hx.2.2⟩
  have hr' : reducedBoundary Q ∩ (U \ K) ⊆ Γ \ K := by
    intro x hx
    exact ⟨hr ⟨hx.1, hx.2.1⟩, hx.2.2⟩
  refine ⟨hQ.measurableSet, ?_, ?_⟩
  · rw [(ext.afp00_federer_perim Q U hU hQ.measurableSet
      ((measure_mono he).trans_lt hΓ)).1]
    exact (measure_mono hr).trans_lt hΓ
  · rw [(ext.afp00_federer_perim Q (U \ K) hUK hQ.measurableSet
      ((measure_mono he').trans_lt hΓfin)).1]
    exact measure_mono hr'

/-- **Theorem 4.1 (`thm:local-sep`)**: Quantitative local separation in flat balls of nearly
minimal crack area in all dimensions `N ≥ 2`. -/
theorem theorem_4_1_local_sep {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    (c₀ θ : ℝ) (hc₀ : 0 < c₀) (hθ : 0 < θ) :
    ∃ (ε₀ η₀ δ₀ : ℝ),
      0 < ε₀ ∧ ε₀ < 1 / 64 ∧ 0 < η₀ ∧ 0 < δ₀ ∧
      ∀ (K : Set (Euc N)) (v : Euc N → Euc N) (aPos : AffineMapN N) (ε₁ η₁ δ₁ : ℝ),
        0 < ε₁ → ε₁ ≤ ε₀ → 0 ≤ η₁ → η₁ ≤ η₀ → 0 ≤ δ₁ → δ₁ ≤ δ₀ →
        IsRelClosedIn K (Metric.ball (0 : Euc N) 1) →
        (∀ x ∈ K, |lastCoord hN x| ≤ ε₁) →
        hausdorffEuc (N - 1) (K ∩ Metric.ball (0 : Euc N) 1) ≤
          ENNReal.ofReal ((1 + η₁) * unitBallVol (N - 1)) →
        InLD v (Metric.ball (0 : Euc N) 1 \ K) →
        aPos.IsRigid →
        c₀ ≤ ‖aPos.eval 0‖ →
        (∀ x ∈ Metric.ball (0 : Euc N) 1, ‖aPos.eval x - aPos.eval 0‖ ≤ c₀ / 200) →
        IntegrableOn (fun x => ‖v x - aPos.eval x‖ ^ 2)
          (Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x }) volume →
        IntegrableOn (fun x => ‖v x‖ ^ 2)
          (Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) }) volume →
        Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 \ K,
          frobNormSq (symGrad v (Metric.ball (0 : Euc N) 1 \ K) x)) +
        Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | 2 * ε₁ < lastCoord hN x },
          ‖v x - aPos.eval x‖ ^ 2) +
        Real.sqrt (∫ x in Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN x < -(2 * ε₁) },
          ‖v x‖ ^ 2) ≤ δ₁ →
        ∃ (wStar : Euc (N - 1)) (φ : Euc (N - 1) → ℝ),
          ‖wStar‖ ≤ 1 / 5 ∧
          LipschitzOnWith 800 φ (Metric.closedBall (0 : Euc (N - 1)) (1 / 2)) ∧
          (∀ y ∈ Metric.closedBall (0 : Euc (N - 1)) (1 / 2), |φ y| ≤ ε₁) ∧
          let Γ : Set (Euc N) :=
            (fun y : Euc (N - 1) => mkPairEuc hN (y + (φ y) • wStar) (φ y)) ''
              Metric.closedBall (0 : Euc (N - 1)) (1 / 2)
          let Epos : Set (Euc N) :=
            { x ∈ Metric.ball (0 : Euc N) (7 / 16) |
              φ (projHoriz hN x - (lastCoord hN x) • wStar) < lastCoord hN x }
          IsClosed Γ ∧
          (∀ x ∈ Γ, |lastCoord hN x| ≤ ε₁) ∧
          (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16) ∩ { x | ε₁ < lastCoord hN x },
            ∀ y ∈ Metric.ball (0 : Euc N) (7 / 16) ∩ { x | lastCoord hN x < -ε₁ },
              ¬ JoinedIn (Metric.ball (0 : Euc N) (7 / 16) \ Γ) x y) ∧
          MeasurableSet Epos ∧
          perimeter Epos (Metric.ball (0 : Euc N) (7 / 16)) < ⊤ ∧
          (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), ε₁ < lastCoord hN x → x ∈ Epos) ∧
          (∀ x ∈ Metric.ball (0 : Euc N) (7 / 16), lastCoord hN x < -ε₁ → x ∉ Epos) ∧
          perimeter Epos (Metric.ball (0 : Euc N) (7 / 16) \ K) ≤ hausdorffEuc (N - 1) (Γ \ K) ∧
          hausdorffEuc (N - 1) (Γ \ K) ≤ ENNReal.ofReal θ := by
  let M := (c₀ / 50) / (3 + 2 * cAffineAC N)
  have hac := cAffineAC_pos N
  have hM : 0 < M := by
    unfold M
    positivity
  have hMeq : (3 + 2 * cAffineAC N) * M = c₀ / 50 := by
    unfold M
    have hd : 3 + 2 * cAffineAC N ≠ 0 := by positivity
    field_simp
  have hgap : (1 + 2 * cAffineAC N) * M + M < c₀ / 50 := by
    linarith
  have hgap' : M + M < c₀ / 50 := by
    linarith [mul_pos hac hM]
  let τ := θ / (1200 : ℝ) ^ (N - 1)
  have hτ : 0 < τ := by
    unfold τ
    positivity
  obtain ⟨σ, hσ, hσ', hselect⟩ := ls_geometric_selection hN hτ
  obtain ⟨δ₀, hδ₀, hslices⟩ := ls_slice_estimates hN hσ hσ' hM
  refine ⟨σ / 8, σ, δ₀, by positivity, by linarith, hσ, hδ₀, ?_⟩
  intro K v aPos ε₁ η₁ δ₁ hε₁ hε₁' hη₁ hη₁' _hδ₁ hδ₁'
    hK hflat harea hv hrigid ha0 hosc hp hm henergy
  have hεσ : ε₁ < σ / 4 := by linarith
  have hεsmall : ε₁ < 1 / 64 := by linarith
  rw [Set.inter_eq_self_of_subset_left hK.1] at harea
  have hKfin : hausdorffEuc (N - 1) K < ⊤ :=
    harea.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨w₀, hw₀, hcone⟩ := ls_good_cone hN aPos hc₀ ha0 hosc
  obtain ⟨u, hus, hu, hdu, huv, happrox⟩ :=
    ls_mollify hN ext hσ hεσ hδ₀ hK hflat hv
  obtain ⟨B, hB, hBvol, hctrl⟩ :=
    hslices K v u aPos ε₁ hε₁ hεσ hK hflat hv hrigid hp hm
      (henergy.trans hδ₁') hus hu hdu huv happrox
  have hshadow : ∀ w ∈ Metric.ball w₀ (1 / 100 : ℝ),
      lsShadow hN K B σ w ∧ lsShadow hN K B σ (-w) := by
    intro w hw
    obtain ⟨hwn, hwc⟩ := hcone w hw
    constructor
    · exact ls_shadow hN hσ hwn (fun q hq => (hwc q hq).1) hgap' hctrl
    · have hneg : ‖-w‖ < 1 / 4 := by rw [norm_neg]; exact hwn
      exact ls_shadow hN hσ hneg (fun q hq => (hwc q hq).2) hgap' hctrl
  obtain ⟨wStar, hwStar, S, hS, hmiss, hmeet⟩ :=
    hselect K B w₀ ε₁ η₁ hε₁ hεσ hη₁ hη₁' hK hflat harea
      (fun A hm hsub hfin => ls_area_data_meas hN ext hm hsub hfin)
      hw₀ hB hBvol hshadow
  obtain ⟨hw, hW⟩ := ls_smaller_cone hw₀ hwStar
  have hno : ¬ lsMeeting hN K B σ wStar := by
    apply ls_no_meeting hN hM hgap hctrl
    intro w hwin
    obtain ⟨hwn, hwc⟩ := hcone w (hW hwin)
    exact ⟨hwn, fun q hq => (hwc q hq).1⟩
  have hslope : ∀ p ∈ S, ∀ q ∈ S,
      |lastCoord hN p - lastCoord hN q| ≤
        800 * dist (lsProj hN wStar p) (lsProj hN wStar q) := by
    intro p hp' q hq'
    exact le_of_not_gt (fun h => hno (hmeet p hp' q hq' h))
  obtain ⟨φ, hφ, hb, he⟩ := ls_extend_height hN hε₁.le
    (fun p hp' => hflat p (hS hp')) hslope
  let D := Metric.closedBall (0 : Euc (N - 1)) (1 / 2)
  let Γ := lsGraphMap hN wStar φ '' D
  let U := Metric.ball (0 : Euc N) (7 / 16)
  let f := fun x : Euc N => lastCoord hN x - φ (lsProj hN wStar x)
  let Epos := {x ∈ U | φ (lsProj hN wStar x) < lastCoord hN x}
  have hcost : hausdorffEuc (N - 1) (Γ \ K) ≤ ENNReal.ofReal θ :=
    ls_graph_cost hN hw hφ hS he D hmiss
  have hΓfin : hausdorffEuc (N - 1) (Γ \ K) < ⊤ :=
    hcost.trans_lt ENNReal.ofReal_lt_top
  have hf : Continuous f := (ls_last_lip hN).continuous.sub
    (hφ.continuous.comp (ls_proj_continuous hN wStar))
  have hz : ∀ x ∈ U, f x = 0 → x ∈ Γ := by
    intro x hx hxz
    exact ls_zero_on_graph hN hw hb hεsmall hx hxz
  have hepos : {x ∈ U | 0 < f x} = Epos := by
    ext x
    simp only [Epos, f, Set.mem_ofPred_eq, sub_pos]
  have hper := ls_perimeter hN ext hK hKfin hΓfin hf hz
  change MeasurableSet {x ∈ U | 0 < f x} ∧
    perimeter {x ∈ U | 0 < f x} U < ⊤ ∧
    perimeter {x ∈ U | 0 < f x} (U \ K) ≤ hausdorffEuc (N - 1) (Γ \ K) at hper
  rw [hepos] at hper
  have hclosed : IsClosed Γ :=
    ((isCompact_closedBall (0 : Euc (N - 1)) (1 / 2)).image
      (ls_graph_lip hN hw hφ).continuous).isClosed
  have hstrip : ∀ x ∈ Γ, |lastCoord hN x| ≤ ε₁ := by
    rintro _ ⟨y, _, rfl⟩
    unfold lsGraphMap
    rw [ls_snd]
    exact hb y
  have hpos : ∀ x ∈ U, ε₁ < lastCoord hN x → x ∈ Epos := by
    intro x hx hxl
    exact ⟨hx, ((abs_le.mp (hb (lsProj hN wStar x))).2.trans_lt hxl)⟩
  have hneg : ∀ x ∈ U, lastCoord hN x < -ε₁ → x ∉ Epos := by
    intro x _ hxl hx
    have hlo := (abs_le.mp (hb (lsProj hN wStar x))).1
    exact (not_lt_of_ge (hxl.le.trans hlo)) hx.2
  exact ⟨wStar, φ, hw, hφ.lipschitzOnWith, fun y _ => hb y,
    hclosed, hstrip, ls_separates hN hw hφ hb hεsmall,
    hper.1, hper.2.1, hpos, hneg, hper.2.2, hcost⟩

end Griffith325
end
