module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Griffith325

/-!
# Lemma 5.2: Norm Equivalence on Affine Maps (`lem:affine-norm`)

For any affine map `a(x) = A x + b` on `ℝ^N` (`N ≥ 2`) and any measurable `U ⊆ B(x₀, R)` with
`|U| ≥ ϑ |B(x₀, R)|` (`ϑ > 0`):
- `‖a‖_{L^∞(B(x₀, R))} ≤ c_aff(N, ϑ) * R^{-N/2} * ‖a‖_{L^2(U)}`,
- `|A| ≤ c_aff(N, ϑ) * R^{-1 - N/2} * ‖a‖_{L^2(U)}`.
-/

private def affineLinear {N : ℕ} (A : Mat N) : Euc N →ₗ[ℝ] Euc N where
  toFun := matMulEuc A
  map_add' := by
    intro x y
    ext i
    change (∑ j : Fin N, A i j * (x j + y j)) =
      (∑ j : Fin N, A i j * x j) + (∑ j : Fin N, A i j * y j)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext i
    change (∑ j : Fin N, A i j * (c * x j)) =
      c * (∑ j : Fin N, A i j * x j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma affine_eval_sub {N : ℕ} (a : AffineMapN N) (x y : Euc N) :
    a.eval x - a.eval y = affineLinear a.A (x - y) := by
  change affineLinear a.A x + a.b - (affineLinear a.A y + a.b) =
    affineLinear a.A (x - y)
  rw [add_sub_add_right_eq_sub, map_sub]

private lemma affine_eval_continuous {N : ℕ} (a : AffineMapN N) :
    Continuous a.eval := by
  change Continuous (fun x => affineLinear a.A x + a.b)
  exact (affineLinear a.A).continuous_of_finiteDimensional.add continuous_const

private lemma affine_ball_finite {N : ℕ} (x : Euc N) (r : ℝ) :
    volume (Metric.ball x r) < ⊤ :=
  lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (isCompact_closedBall x r).measure_lt_top

private lemma affine_ball_mass {N : ℕ} (x : Euc N) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal =
      r ^ N * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos]
  · simp (disch := positivity) [Euc, ENNReal.toReal_ofReal]
  · exact hr

private lemma affine_unit_ball_pos (N : ℕ) :
    0 < (volume (Metric.ball (0 : Euc N) 1)).toReal := by
  apply ENNReal.toReal_pos
  · exact (isOpen_ball.measure_pos volume
      ⟨(0 : Euc N), Metric.mem_ball_self one_pos⟩).ne'
  · exact (affine_ball_finite (0 : Euc N) 1).ne

private lemma affine_frob_le {N : ℕ} (A : Mat N) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : Fin N, ‖affineLinear A (EuclideanSpace.single j (1 : ℝ))‖ ≤ B) :
    frobNorm A ≤ Real.sqrt (N : ℝ) * B := by
  have hcol (i j : Fin N) :
      affineLinear A (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
    change (∑ l : Fin N, A i l * (Pi.single j (1 : ℝ) : Fin N → ℝ) l) = A i j
    simp [Pi.single_apply, mul_ite]
  have hsq : frobNormSq A ≤ (N : ℝ) * B ^ 2 := by
    unfold frobNormSq frobInner
    rw [Finset.sum_comm]
    calc
      _ = ∑ j : Fin N, ‖affineLinear A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        rw [hcol, Real.norm_eq_abs, sq_abs, pow_two]
      _ ≤ ∑ _j : Fin N, B ^ 2 := by
        exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
      _ = (N : ℝ) * B ^ 2 := by simp
  unfold frobNorm
  calc
    _ ≤ Real.sqrt ((N : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]

private lemma affine_good_set {N : ℕ} (a : AffineMapN N) (x₀ : Euc N)
    (R : ℝ) (U : Set (Euc N)) (hU : MeasurableSet U)
    (hsub : U ⊆ Metric.ball x₀ R) {d t : ℝ}
    (hdU : d ≤ (volume U).toReal) (ht : 0 < t)
    (hsmall : 2 * (∫ y in U, ‖a.eval y‖ ^ 2) < t ^ 2 * d) :
    ∃ G : Set (Euc N), MeasurableSet G ∧ G ⊆ Metric.ball x₀ R ∧
      d / 2 < (volume G).toReal ∧ ∀ y ∈ G, ‖a.eval y‖ ≤ t := by
  let G : Set (Euc N) := {y ∈ U | ‖a.eval y‖ ≤ t}
  let D := U \ G
  have ha := affine_eval_continuous a
  have hG : MeasurableSet G :=
    hU.inter (measurableSet_le ha.norm.measurable measurable_const)
  have hD : MeasurableSet D := hU.diff hG
  have hGU : G ⊆ U := fun _ hy => hy.1
  have hDU : D ⊆ U := fun _ hy => hy.1
  have hfin (S : Set (Euc N)) (hS : S ⊆ U) : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (hS.trans hsub)) (affine_ball_finite x₀ R)).ne
  have hGfin := hfin G hGU
  have hDfin := hfin D hDU
  have hint : IntegrableOn (fun y => ‖a.eval y‖ ^ 2) U volume :=
    ((ha.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set (hsub.trans Metric.ball_subset_closedBall)
  have hbad : (volume D).toReal * t ^ 2 ≤ ∫ y in U, ‖a.eval y‖ ^ 2 := by
    calc
      _ = ∫ _y in D, t ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ∫ y in D, ‖a.eval y‖ ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const hDfin)
          (hint.mono_set hDU) hD ?_
        intro y hy
        have hty : t ≤ ‖a.eval y‖ :=
          le_of_not_ge (fun h => hy.2 ⟨hy.1, h⟩)
        exact pow_le_pow_left₀ ht.le hty 2
      _ ≤ ∫ y in U, ‖a.eval y‖ ^ 2 := by
        apply setIntegral_mono_set hint
        · exact Filter.Eventually.of_forall fun y => sq_nonneg _
        · exact Filter.Eventually.of_forall fun y hy => hDU hy
  have hcover : U ⊆ D ∪ G := by
    intro y hy
    by_cases h : y ∈ G
    · exact Or.inr h
    · exact Or.inl ⟨hy, h⟩
  have hmass : (volume U).toReal ≤ (volume D).toReal + (volume G).toReal := by
    rw [← ENNReal.toReal_add hDfin hGfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hDfin, hGfin⟩)
      ((measure_mono hcover).trans (measure_union_le D G))
  refine ⟨G, hG, hGU.trans hsub, ?_, fun _ hy => hy.2⟩
  by_contra! h
  have hlow : d ≤ 2 * (volume D).toReal := by
    linarith only [hdU, hmass, h]
  have hmul := mul_le_mul_of_nonneg_left hlow (sq_nonneg t)
  linarith only [hsmall, hbad, hmul]

private lemma affine_packing_bound {N : ℕ} (a : AffineMapN N) (x₀ : Euc N)
    {R t : ℝ} {k : ℕ} (hk : 0 < (k : ℝ)) (G : Set (Euc N))
    (hG : MeasurableSet G) (hsub : G ⊆ Metric.ball x₀ R)
    (hgood : ∀ y ∈ G, ‖a.eval y‖ ≤ t)
    (hpack : (volume (Metric.ball x₀ (3 * R))).toReal <
      (k : ℝ) * (volume G).toReal)
    (v : Euc N) (hv : ‖v‖ ≤ 2 * R) :
    ‖affineLinear a.A v‖ ≤ 2 * (k : ℝ) * t := by
  let s : Fin k → ℝ := fun i => (i.val : ℝ) / (k : ℝ)
  let T : Fin k → Set (Euc N) := fun i => (fun x => s i • v + x) ⁻¹' G
  have hs0 (i : Fin k) : 0 ≤ s i := by
    dsimp only [s]
    positivity
  have hs1 (i : Fin k) : s i ≤ 1 :=
    (div_le_one hk).mpr (Nat.cast_le.mpr i.isLt.le)
  have hm (i : Fin k) : MeasurableSet (T i) := by
    have hc : Continuous (fun x : Euc N => s i • v + x) :=
      continuous_const.add continuous_id
    exact hG.preimage hc.measurable
  have hvol (i : Fin k) : volume (T i) = volume G := by
    have hc : Continuous (fun x : Euc N => s i • v + x) :=
      continuous_const.add continuous_id
    have hmap : Measure.map (fun x : Euc N => s i • v + x) volume = volume := by
      obtain ⟨hinv⟩ :=
        (inferInstance : Measure.IsAddLeftInvariant (volume : Measure (Euc N)))
      exact hinv (s i • v)
    unfold T
    rw [← Measure.map_apply hc.measurable hG, hmap]
  have hcontain : (⋃ i : Fin k, T i) ⊆ Metric.ball x₀ (3 * R) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hy : s i • v + x ∈ Metric.ball x₀ R := hsub hi
    have hlen : dist x (s i • v + x) ≤ 2 * R := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (hs0 i)]
      exact (mul_le_of_le_one_left (norm_nonneg v) (hs1 i)).trans hv
    rw [Metric.mem_ball] at hy ⊢
    linarith only [dist_triangle x (s i • v + x) x₀, hlen, hy]
  by_contra! hlarge
  have hordered (i j : Fin k) (hij : i < j) : Disjoint (T i) (T j) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    have hij' : i.val < j.val := hij
    have hstep : 1 ≤ (s j - s i) * (k : ℝ) := by
      dsimp only [s]
      rw [← sub_div, div_mul_cancel₀ _ hk.ne']
      have hcast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hij')
      linarith only [hcast]
    have hdiff : 0 ≤ s j - s i :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr hij'.le) hk.le)
    have hi := hgood (s i • v + x) hxi
    have hj := hgood (s j • v + x) hxj
    apply (not_le.mpr hlarge)
    calc
      ‖affineLinear a.A v‖ = 1 * ‖affineLinear a.A v‖ := (one_mul _).symm
      _ ≤ ((s j - s i) * (k : ℝ)) * ‖affineLinear a.A v‖ :=
        mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
      _ = (k : ℝ) * ‖a.eval (s j • v + x) - a.eval (s i • v + x)‖ := by
        rw [affine_eval_sub, add_sub_add_right_eq_sub, ← sub_smul,
          map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff]
        ring
      _ ≤ (k : ℝ) * (t + t) :=
        mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add hj hi)) hk.le
      _ = 2 * (k : ℝ) * t := by ring
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hordered i j h
    · exact (hordered j i h).symm
  have hu := ENNReal.toReal_mono (affine_ball_finite x₀ (3 * R)).ne
    (measure_mono hcontain)
  rw [measure_iUnion hd hm, tsum_fintype] at hu
  apply (not_le.mpr hpack)
  simpa [hvol, nsmul_eq_mul] using hu

private lemma affine_bounds_of_good {N : ℕ} (a : AffineMapN N) (x₀ : Euc N)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {k : ℕ} (hk : 0 < (k : ℝ))
    (G : Set (Euc N)) (hG : MeasurableSet G) (hsub : G ⊆ Metric.ball x₀ R)
    (hgood : ∀ y ∈ G, ‖a.eval y‖ ≤ t)
    (hpos : 0 < (volume G).toReal)
    (hpack : (volume (Metric.ball x₀ (3 * R))).toReal <
      (k : ℝ) * (volume G).toReal) :
    (∀ x ∈ Metric.ball x₀ R, ‖a.eval x‖ ≤ (2 * (k : ℝ) + 1) * t) ∧
      R * frobNorm a.A ≤ (Real.sqrt (N : ℝ) * (2 * (k : ℝ))) * t := by
  have hlin := affine_packing_bound a x₀ hk G hG hsub hgood hpack
  have hne : G.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    simp [he] at hpos
  obtain ⟨y, hy⟩ := hne
  constructor
  · intro x hx
    have hv : ‖x - y‖ ≤ 2 * R := by
      rw [← dist_eq_norm]
      have htri := dist_triangle x x₀ y
      rw [dist_comm x₀ y] at htri
      linarith only [htri, Metric.mem_ball.mp hx, Metric.mem_ball.mp (hsub hy)]
    calc
      ‖a.eval x‖ = ‖(a.eval x - a.eval y) + a.eval y‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖a.eval x - a.eval y‖ + ‖a.eval y‖ := norm_add_le _ _
      _ = ‖affineLinear a.A (x - y)‖ + ‖a.eval y‖ := by rw [affine_eval_sub]
      _ ≤ 2 * (k : ℝ) * t + t := add_le_add (hlin _ hv) (hgood y hy)
      _ = _ := by ring
  · have hf : frobNorm a.A ≤ Real.sqrt (N : ℝ) * (2 * (k : ℝ) * t / R) := by
      refine affine_frob_le a.A (by positivity) ?_
      intro j
      let e : Euc N := EuclideanSpace.single j (1 : ℝ)
      have he : ‖e‖ = 1 := by simp [e]
      have hv : ‖R • e‖ ≤ 2 * R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, he, mul_one]
        linarith
      have hl := hlin (R • e) hv
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hl
      exact (le_div_iff₀' hR).mpr hl
    calc
      R * frobNorm a.A ≤ R * (Real.sqrt (N : ℝ) * (2 * (k : ℝ) * t / R)) :=
        mul_le_mul_of_nonneg_left hf hR.le
      _ = (Real.sqrt (N : ℝ) * (2 * (k : ℝ))) * t * (R / R) := by
        ring
      _ = _ := by rw [div_self hR.ne', mul_one]

private lemma affine_threshold_sq {N : ℕ} {d R I : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hI : 0 ≤ I) :
    (Real.sqrt (2 / d) * R ^ (-(N : ℝ) / 2) * Real.sqrt I) ^ 2 *
      (d * R ^ N) = 2 * I := by
  have he : (R ^ (-(N : ℝ) / 2)) ^ 2 = (R ^ N)⁻¹ := by
    rw [pow_two, ← Real.rpow_add hR,
      show -(N : ℝ) / 2 + -(N : ℝ) / 2 = -(N : ℝ) by ring,
      Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [mul_pow, mul_pow, he, Real.sq_sqrt (by positivity), Real.sq_sqrt hI]
  calc
    _ = 2 * I * (d⁻¹ * d) * ((R ^ N)⁻¹ * R ^ N) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ hd.ne', inv_mul_cancel₀ (pow_ne_zero N hR.ne'),
        mul_one, mul_one]

private lemma affine_close_bound {x c m : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, m < t → x ≤ c * t) : x ≤ c * m := by
  by_contra! hlt
  obtain ⟨t, ht, ht'⟩ := exists_between ((lt_div_iff₀' hc).mpr hlt)
  exact (not_lt_of_ge (h t ht)) ((lt_div_iff₀' hc).mp ht')

/-- **Lemma 5.2 (`lem:affine-norm`)**: Uniform `L^∞` and matrix-norm equivalence against `L^2(U)`
for affine maps `a(x) = A x + b` on any subset `U ⊆ B(x₀, R)` of relative volume `≥ ϑ`. -/
theorem lemma_5_2_affine_norm_equiv {N : ℕ} (hN : 2 ≤ N) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ c_aff : ℝ, 0 < c_aff ∧
      ∀ (a : AffineMapN N) (x₀ : Euc N) (R : ℝ) (U : Set (Euc N)),
        0 < R → MeasurableSet U → U ⊆ Metric.ball x₀ R →
        ϑ * (volume (Metric.ball x₀ R)).toReal ≤ (volume U).toReal →
        (∀ x ∈ Metric.ball x₀ R,
          ‖a.eval x‖ ≤ c_aff * R ^ (-(N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2)) ∧
        frobNorm a.A ≤ c_aff * R ^ (-1 - (N : ℝ) / 2) * Real.sqrt (∫ y in U, ‖a.eval y‖ ^ 2) := by
  let V := (volume (Metric.ball (0 : Euc N) 1)).toReal
  have hV : 0 < V := affine_unit_ball_pos N
  let d := ϑ * V
  have hd : 0 < d := mul_pos hϑ hV
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (3 : ℝ) ^ N / ϑ)
  have hk₀ : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hn : 0 < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hN)
  let P : ℝ := 2 * (k : ℝ) + 1
  let Q : ℝ := Real.sqrt (N : ℝ) * (2 * (k : ℝ))
  let K := P + Q
  have hP : 0 < P := by
    dsimp only [P]
    positivity
  have hQ : 0 < Q := mul_pos (Real.sqrt_pos.mpr hn) (by positivity)
  have hK : 0 < K := add_pos hP hQ
  let C := Real.sqrt (2 / d)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro a x₀ R U hR hU hsub hvol
  let I := ∫ y in U, ‖a.eval y‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let M := C * R ^ (-(N : ℝ) / 2) * Real.sqrt I
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hmass : d * R ^ N ≤ (volume U).toReal := by
    rw [affine_ball_mass x₀ hR] at hvol
    calc
      d * R ^ N = ϑ * (R ^ N * V) := by
        dsimp only [d]
        ring
      _ ≤ _ := hvol
  have hM2 : M ^ 2 * (d * R ^ N) = 2 * I :=
    affine_threshold_sq (N := N) hd hR hI
  have hest (t : ℝ) (ht : M < t) :
      (∀ x ∈ Metric.ball x₀ R, ‖a.eval x‖ ≤ K * t) ∧
        R * frobNorm a.A ≤ K * t := by
    have ht₀ : 0 < t := lt_of_le_of_lt hM ht
    have hsq : M ^ 2 < t ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr ht) (add_pos_of_pos_of_nonneg ht₀ hM)]
    have hsmall : 2 * I < t ^ 2 * (d * R ^ N) := by
      rw [← hM2]
      exact mul_lt_mul_of_pos_right hsq (by positivity)
    obtain ⟨G, hG, hGB, hGvol, hgood⟩ :=
      affine_good_set a x₀ R U hU hsub hmass ht₀ hsmall
    have hGpos : 0 < (volume G).toReal :=
      lt_trans (by positivity) hGvol
    have hcoeff : (3 : ℝ) ^ N < (k : ℝ) * (ϑ / 2) := by
      linarith only [(div_lt_iff₀ hϑ).mp hk]
    have hpack : (volume (Metric.ball x₀ (3 * R))).toReal <
        (k : ℝ) * (volume G).toReal := by
      rw [affine_ball_mass x₀ (by positivity : 0 < 3 * R), mul_pow]
      calc
        _ = (3 : ℝ) ^ N * (V * R ^ N) := by
          dsimp only [V]
          ring
        _ ≤ ((k : ℝ) * (ϑ / 2)) * (V * R ^ N) :=
          mul_le_mul_of_nonneg_right hcoeff.le (by positivity)
        _ = (k : ℝ) * (d * R ^ N / 2) := by
          dsimp only [d]
          ring
        _ < _ := mul_lt_mul_of_pos_left hGvol hk₀
    obtain ⟨hpoint, hfrob⟩ :=
      affine_bounds_of_good a x₀ hR ht₀ hk₀ G hG hGB hgood hGpos hpack
    have hPK : P ≤ K := le_add_of_nonneg_right hQ.le
    have hQK : Q ≤ K := le_add_of_nonneg_left hP.le
    constructor
    · intro x hx
      exact (hpoint x hx).trans (mul_le_mul_of_nonneg_right hPK ht₀.le)
    · exact hfrob.trans (mul_le_mul_of_nonneg_right hQK ht₀.le)
  constructor
  · intro x hx
    calc
      ‖a.eval x‖ ≤ K * M :=
        affine_close_bound hK fun t ht => (hest t ht).1 x hx
      _ = (K * C) * R ^ (-(N : ℝ) / 2) * Real.sqrt I := by
        dsimp only [M]
        ring
  · have hf : R * frobNorm a.A ≤ K * M :=
      affine_close_bound hK fun t ht => (hest t ht).2
    calc
      frobNorm a.A = R⁻¹ * (R * frobNorm a.A) :=
        (inv_mul_cancel_left₀ hR.ne' _).symm
      _ ≤ R⁻¹ * (K * M) := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (K * C) * R ^ (-1 - (N : ℝ) / 2) * Real.sqrt I := by
        rw [show -1 - (N : ℝ) / 2 = (-1 : ℝ) + (-(N : ℝ) / 2) by ring,
          Real.rpow_add hR, Real.rpow_neg_one]
        dsimp only [M]
        ring

end Griffith325
end
