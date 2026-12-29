module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Proofs.Sec3_Equiv
public import Griffith325.Proofs.Sec6_Scaling
public import Griffith325.Proofs.Sec6_EtaScale
public import Griffith325.Proofs.Sec7_Stopping
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace Classical

noncomputable section

namespace Griffith325

/-!
# Section 8: Minimality Defect, Bad-Mass Decay, and Elastic Energy Decay

This module formalizes:
- **Proposition 8.1 (`prop:defect`)**: Minimality defect of a minimal separating extension `E`
  against every deformation competitor `L = f(E)` in `B(x₀, κ₀ r₀)` (`κ₀ = 10^{-6}`).
- **Lemma 8.2 (`lem:bad-mass-aux`)**: Bad-mass scaling/shifting and favorable deformations on
  flatness-stopped balls `i ∈ I_1`.
- **Proposition 8.3 (`prop:mass-decay`)**: Decay of the normalized bad mass `m_K`.
- **Proposition 8.4 (`prop:energy-decay`)**: Decay of the normalized elastic energy `ω_u` via
  blow-up, flat-slit elasticity regularity (`gm12_flat_slit_elasticity`), and no energy
  concentration on `P_0` via `[LL23 Lem 3.1 & Rmk 3.2]`.
-/

/-- Universal defect radius fraction `κ₀ = 10^{-6}`. -/
noncomputable def kappaZero : ℝ := (10 : ℝ) ^ (-6 : ℤ)

private lemma kappaZero_eq : kappaZero = (1 : ℝ) / 1000000 := by unfold kappaZero; norm_num

/-! ### Shared Algebraic, Measure-Theoretic, Geometric, and Sobolev Helpers -/

private lemma frobNormSq_nonneg {N : ℕ} (A : Mat N) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma symPart_symPart {N : ℕ} (A : Mat N) : symPart (symPart A) = symPart A := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma symPart_symGrad {N : ℕ} (u : Euc N → Euc N) (U : Set (Euc N)) (x : Euc N) :
    symPart (symGrad u U x) = symGrad u U x :=
  symPart_symPart _

private lemma nontrivial_euc {N : ℕ} (hN : 2 ≤ N) : Nontrivial (Euc N) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, by
    intro h; have := congrArg (fun v : Euc N => v ⟨0, by omega⟩) h; simp at this⟩⟩

private lemma integrableOn_continuous_smul {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Euc N)} (hK : IsCompact K) {c : Euc N → ℝ} (hc : ContinuousOn c K)
    {u : Euc N → E} (hu : IntegrableOn u K volume) :
    IntegrableOn (fun x => c x • u x) K volume := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine (hu.norm.const_mul (max M 0)).mono'
    ((hc.aestronglyMeasurable hK.measurableSet).smul hu.aestronglyMeasurable)
    ((ae_restrict_iff' hK.measurableSet).mpr (ae_of_all _ fun x hx => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (le_trans (hM x hx) (le_max_left _ _)) (norm_nonneg _)

open scoped Pointwise in
private lemma qmp_affine {N : ℕ} (x₀ : Euc N) {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun y : Euc N => x₀ + r • y) volume volume := by
  have h1 : QuasiMeasurePreserving (fun w : Euc N => x₀ + w) volume volume :=
    (measurePreserving_add_left volume x₀).quasiMeasurePreserving
  have h2 : QuasiMeasurePreserving (fun y : Euc N => r • y) volume volume := by
    refine ⟨(continuous_const_smul r).measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply (continuous_const_smul r).measurable hs]
    have hpre : ((fun y : Euc N => r • y) ⁻¹' s) = r⁻¹ • s := by
      ext y; simp only [mem_preimage, Set.mem_smul_set]
      exact ⟨fun hy => ⟨r • y, hy, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩,
             fun ⟨z, hz, hzy⟩ => by rwa [← hzy, smul_smul, mul_inv_cancel₀ hr, one_smul]⟩
    rw [hpre, Measure.addHaar_smul volume r⁻¹, h0, mul_zero]
  exact h1.comp h2

private lemma qmp_affine_right {N : ℕ} (v : Euc N) {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun y : Euc N => r • y + v) volume volume := by
  have heq : (fun y : Euc N => r • y + v) = fun y => v + r • y := funext fun y => add_comm _ _
  rw [heq]; exact qmp_affine v hr

private lemma qmp_restrict {N : ℕ} {T : Euc N → Euc N} {V U : Set (Euc N)}
    (hT : QuasiMeasurePreserving T volume volume) (hV : MeasurableSet V)
    (hmaps : MapsTo T V U) :
    QuasiMeasurePreserving T (volume.restrict V) (volume.restrict U) := by
  refine ⟨hT.aemeasurable.restrict, Measure.AbsolutelyContinuous.mk fun s hs hUs => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hT.aemeasurable.restrict hs]
  rw [Measure.restrict_apply hs] at hUs
  have hae : (T ⁻¹' s : Set (Euc N)) =ᵐ[volume.restrict V] (T ⁻¹' s ∩ V) := by
    filter_upwards [ae_restrict_mem hV] with y hy
    simp [hy]
  rw [measure_congr hae]
  refine le_antisymm (le_trans (Measure.restrict_apply_le _ _) ?_) zero_le
  have hsub : T ⁻¹' s ∩ V ⊆ T ⁻¹' (s ∩ U) := fun y ⟨hys, hyV⟩ => ⟨hys, hmaps hyV⟩
  exact (measure_mono_null hsub (hT.preimage_null hUs)).le

private lemma ennreal_tsum_split {ι : Type*} (s : Set ι) (f : ι → ℝ≥0∞) :
    (∑' i : ι, f i) = (∑' i : s, f i.val) + (∑' i : (sᶜ : Set ι), f i.val) := by
  rw [tsum_subtype s f, tsum_subtype sᶜ f, ← tsum_add]
  refine tsum_congr fun i => ?_
  by_cases h : i ∈ s <;> simp [h]

private lemma tsum_ofReal_le_const_mul_measure {N : ℕ} {ι : Type} [Countable ι]
    (μ : Measure (Euc N)) (S : Set (Euc N)) (xB : ι → Euc N) (rB : ι → ℝ) (c : ℝ)
    (hpair : Pairwise fun i j => Disjoint (Metric.ball (xB i) (rB i)) (Metric.ball (xB j) (rB j)))
    (hsub : (⋃ i, Metric.ball (xB i) (rB i)) ⊆ S)
    (hterm : ∀ i, ENNReal.ofReal ((rB i) ^ (N - 1)) ≤ ENNReal.ofReal c * μ (Metric.ball (xB i) (rB i))) :
    (∑' i : ι, ENNReal.ofReal ((rB i) ^ (N - 1))) ≤ ENNReal.ofReal c * μ S := by
  calc (∑' i : ι, ENNReal.ofReal ((rB i) ^ (N - 1)))
      ≤ ∑' i : ι, ENNReal.ofReal c * μ (Metric.ball (xB i) (rB i)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal c * ∑' i : ι, μ (Metric.ball (xB i) (rB i)) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal c * μ (⋃ i, Metric.ball (xB i) (rB i)) := by
        rw [measure_iUnion hpair (fun _ => measurableSet_ball)]
    _ ≤ ENNReal.ofReal c * μ S := mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le

private lemma elasticDensity_nonneg {N : ℕ} (CE : ElasticityTensor N)
    (u : Euc N → Euc N) (U : Set (Euc N)) (x : Euc N) :
    0 ≤ elasticDensity CE u U x := by
  unfold elasticDensity
  have h := CE.coercive (symGrad u U x)
  rw [symPart_symGrad] at h
  exact le_trans (mul_nonneg (le_of_lt CE.hc₀) (frobNormSq_nonneg _)) h

private lemma elasticDensity_le_C0 {N : ℕ} (CE : ElasticityTensor N)
    (u : Euc N → Euc N) (U : Set (Euc N)) (x : Euc N) :
    elasticDensity CE u U x ≤ CE.C₀ * frobNormSq (symGrad u U x) := by
  unfold elasticDensity
  have h := CE.bounded (symGrad u U x)
  rwa [symPart_symGrad] at h

private lemma c0_le_elasticDensity {N : ℕ} (CE : ElasticityTensor N)
    (u : Euc N → Euc N) (U : Set (Euc N)) (x : Euc N) :
    CE.c₀ * frobNormSq (symGrad u U x) ≤ elasticDensity CE u U x := by
  unfold elasticDensity
  have h := CE.coercive (symGrad u U x)
  rwa [symPart_symGrad] at h

private lemma isOpen_sdiff_relClosed {N : ℕ} {S U : Set (Euc N)}
    (hU : IsOpen U) (hS : IsRelClosedIn S U) : IsOpen (U \ S) := by
  obtain ⟨_, F, hF_cl, hSF⟩ := hS
  have heq : U \ S = U \ F := by
    ext x; simp only [Set.mem_sdiff, hSF, mem_inter_iff]; tauto
  rw [heq]
  exact hU.sdiff hF_cl

private lemma unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  split_ifs
  · norm_num
  · exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
      (ne_of_lt measure_ball_lt_top)

private lemma unitSphereArea_pos {N : ℕ} (hN : 2 ≤ N) : 0 < unitSphereArea N := by
  unfold unitSphereArea
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact mul_pos hNpos (unitBallVol_pos N)

private lemma zpow_one_sub_eq_inv_pow {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    r ^ (1 - (N : ℤ)) = (r ^ (N - 1))⁻¹ := by
  have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
  rw [this, zpow_neg, zpow_natCast]

private lemma isRelClosedIn_inter_ball {N : ℕ} {K Ω : Set (Euc N)} {x : Euc N} {r : ℝ}
    (hK : IsRelClosedIn K Ω) (hB : Metric.ball x r ⊆ Ω) :
    IsRelClosedIn (K ∩ Metric.ball x r) (Metric.ball x r) := by
  obtain ⟨_, F, hF_cl, hKF⟩ := hK
  refine ⟨inter_subset_right, F, hF_cl, ?_⟩
  rw [hKF, inter_assoc, inter_eq_right.mpr hB]

private lemma isCoral_inter_ball {N : ℕ} {K : Set (Euc N)} {x : Euc N} {r : ℝ}
    (hK : IsCoral K) : IsCoral (K ∩ Metric.ball x r) := by
  intro z ⟨hzK, hzB⟩ s hs
  obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
  have hsub : K ∩ Metric.ball z (min s δ) ⊆ (K ∩ Metric.ball x r) ∩ Metric.ball z s :=
    fun w ⟨hwK, hwB⟩ => ⟨⟨hwK, hBδ (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩,
      Metric.ball_subset_ball (min_le_left _ _) hwB⟩
  exact lt_of_lt_of_le (hK z hzK (min s δ) (lt_min hs hδ)) (measure_mono hsub)

private lemma betaK_eq_inter_ball {N : ℕ} (K : Set (Euc N)) (x : Euc N) (r : ℝ)
    {y : Euc N} {s : ℝ} (hsub : Metric.ball x r ⊆ Metric.ball y s) :
    betaK (K ∩ Metric.ball y s) x r = betaK K x r := by
  have hdir : ∀ u, betaKDir (K ∩ Metric.ball y s) x r u = betaKDir K x r u := fun u => by
    unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hsub]
  unfold betaK; congr 1; ext v; simp only [mem_image]
  constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)

private lemma betaK_shift_le {N : ℕ} (hN : 2 ≤ N) {S : Set (Euc N)}
    {x₁ x₂ : Euc N} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hsub : Metric.ball x₁ r₁ ⊆ Metric.ball x₂ r₂) :
    betaK S x₁ r₁ ≤ (2 * r₂ / r₁) * betaK S x₂ r₂ := by
  obtain ⟨ν, hν⟩ := exists_optimal_normal_betaK hN S x₂ r₂ hr₂ hx₂
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν.1
  have hbdd2 : BddAbove ((fun z : Euc N => |inner ℝ (z - x₂) ν|) '' (S ∩ Metric.ball x₂ r₂)) := by
    refine ⟨r₂, ?_⟩
    rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
    calc |inner ℝ (z - x₂) ν| ≤ ‖z - x₂‖ * ‖ν‖ := abs_real_inner_le_norm _ _
      _ ≤ r₂ := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hsup2 : sSup ((fun z : Euc N => |inner ℝ (z - x₂) ν|) '' (S ∩ Metric.ball x₂ r₂)) =
      betaK S x₂ r₂ * r₂ := by
    have heq := hν.2; unfold betaKDir at heq; rw [← heq]; field_simp [ne_of_gt hr₂]
  have hdir : betaKDir S x₁ r₁ ν ≤ (2 * r₂ / r₁) * betaK S x₂ r₂ := by
    unfold betaKDir; rw [inv_mul_le_iff₀ hr₁]
    refine csSup_le ⟨|inner ℝ (x₁ - x₁) ν|, x₁, ⟨hx₁, Metric.mem_ball_self hr₁⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hyS, hyB⟩, rfl⟩
    have h1 : |inner ℝ (y - x₂) ν| ≤ betaK S x₂ r₂ * r₂ := by
      rw [← hsup2]; exact le_csSup hbdd2 ⟨y, ⟨hyS, hsub hyB⟩, rfl⟩
    have h2 : |inner ℝ (x₁ - x₂) ν| ≤ betaK S x₂ r₂ * r₂ := by
      rw [← hsup2]; exact le_csSup hbdd2 ⟨x₁, ⟨hx₁, hsub (Metric.mem_ball_self hr₁)⟩, rfl⟩
    have htri : |inner ℝ (y - x₁) ν| ≤ |inner ℝ (y - x₂) ν| + |inner ℝ (x₁ - x₂) ν| := by
      have : inner ℝ (y - x₁) ν = inner ℝ (y - x₂) ν - inner ℝ (x₁ - x₂) ν := by
        rw [← inner_sub_left]; congr 1; abel
      rw [this]; exact abs_sub _ _
    have hmul : r₁ * ((2 * r₂ / r₁) * betaK S x₂ r₂) = 2 * (betaK S x₂ r₂ * r₂) := by
      field_simp [ne_of_gt hr₁]
    linarith
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν, hν.1, rfl⟩) hdir
  rintro _ ⟨u, _, rfl⟩; unfold betaKDir
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₁)) ?_
  have hbdd1 : BddAbove ((fun z : Euc N => |inner ℝ (z - x₁) u|) '' (S ∩ Metric.ball x₁ r₁)) := by
    refine ⟨r₁ * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
    exact le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
  exact le_trans (abs_nonneg (inner ℝ (x₁ - x₁) u))
    (le_csSup hbdd1 ⟨x₁, ⟨hx₁, Metric.mem_ball_self hr₁⟩, rfl⟩)

private lemma betaK_mono_subset {N : ℕ} (hN : 2 ≤ N) {S₁ S₂ : Set (Euc N)}
    {x : Euc N} {r : ℝ} (hr : 0 < r) (hx : x ∈ S₁) (hsub : S₁ ∩ Metric.ball x r ⊆ S₂ ∩ Metric.ball x r) :
    betaK S₁ x r ≤ betaK S₂ x r := by
  obtain ⟨ν, hν_sph, hν_eq⟩ := exists_optimal_normal_betaK hN S₂ x r hr (hsub ⟨hx, Metric.mem_ball_self hr⟩).1
  rw [← hν_eq]
  have hle_dir : betaK S₁ x r ≤ betaKDir S₁ x r ν := by
    unfold betaK; refine csInf_le ⟨0, ?_⟩ ⟨ν, hν_sph, rfl⟩
    rintro _ ⟨u, _, rfl⟩; unfold betaKDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) ?_
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x) u|) '' (S₁ ∩ Metric.ball x r)) := by
      refine ⟨r * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x - x) u))
      (le_csSup hbdd ⟨x, ⟨hx, Metric.mem_ball_self hr⟩, rfl⟩)
  refine le_trans hle_dir ?_
  unfold betaKDir
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hr))
  have hbdd2 : BddAbove ((fun z : Euc N => |inner ℝ (z - x) ν|) '' (S₂ ∩ Metric.ball x r)) := by
    refine ⟨r * ‖ν‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
    exact le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg ν))
  refine csSup_le ⟨|inner ℝ (x - x) ν|, x, ⟨hx, Metric.mem_ball_self hr⟩, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact le_csSup hbdd2 ⟨y, hsub hy, rfl⟩

private lemma betaK_le_betaBil {N : ℕ} (hN : 2 ≤ N) {S : Set (Euc N)}
    {x : Euc N} {r : ℝ} (hr : 0 < r) (hx : x ∈ S) :
    betaK S x r ≤ betaBil S x r := by
  obtain ⟨ν, hν_sph, hν_eq⟩ := exists_optimal_normal_betaBil hN S x r hr hx
  rw [← hν_eq]
  have hle_dir : betaK S x r ≤ betaKDir S x r ν := by
    unfold betaK; refine csInf_le ⟨0, ?_⟩ ⟨ν, hν_sph, rfl⟩
    rintro _ ⟨u, _, rfl⟩; unfold betaKDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) ?_
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x) u|) '' (S ∩ Metric.ball x r)) := by
      refine ⟨r * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x - x) u))
      (le_csSup hbdd ⟨x, ⟨hx, Metric.mem_ball_self hr⟩, rfl⟩)
  refine le_trans hle_dir ?_
  unfold betaKDir betaBilDir
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr (le_of_lt hr))

private lemma betaK_minSepExt_eq {N : ℕ} (hN : 2 ≤ N) {K E : Set (Euc N)}
    {x₀ : Euc N} {r₀ : ℝ} (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ K) (hE : IsMinSepExt K E x₀ r₀) :
    betaK E x₀ r₀ = betaK K x₀ r₀ := by
  obtain ⟨ν₀, hν₀, hEν₀⟩ := hE.1
  have hK_le : betaK K x₀ r₀ ≤ betaK E x₀ r₀ :=
    betaK_mono_subset hN hr₀ hx₀ (fun y hy => ⟨hEν₀.2.2.1 hy, hy.2⟩)
  have hE_le : betaK E x₀ r₀ ≤ betaK K x₀ r₀ := by
    have hdir : betaKDir E x₀ r₀ ν₀ ≤ betaK K x₀ r₀ := by
      unfold betaKDir; rw [inv_mul_le_iff₀ hr₀]
      refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν₀|, x₀,
        ⟨hEν₀.2.2.1 ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩; linarith [hEν₀.2.2.2.1 y hyE]
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν₀, hν₀.1, rfl⟩) hdir
    rintro _ ⟨u, _, rfl⟩; unfold betaKDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
      (le_csSup hbdd ⟨x₀, ⟨hEν₀.2.2.1 ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩)
  exact le_antisymm hE_le hK_le

private lemma Csep_eq_inter_ball {N : ℕ} (K : Set (Euc N)) (x : Euc N) (r : ℝ)
    {y : Euc N} {s : ℝ} (hsub : Metric.ball x r ⊆ Metric.ball y s) :
    Csep (K ∩ Metric.ball y s) x r = Csep K x r := by
  have hdirK : ∀ u, betaKDir (K ∩ Metric.ball y s) x r u = betaKDir K x r u := fun u => by
    unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hsub]
  have hbetaK : betaK (K ∩ Metric.ball y s) x r = betaK K x r := betaK_eq_inter_ball K x r hsub
  ext F
  simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hdirK, hbetaK,
    inter_assoc, inter_eq_right.mpr hsub]
  constructor <;> (rintro ⟨ν, hν, h1, h2, h3, h4, h5, h6⟩; refine ⟨ν, hν, h1, h2, h3, h4, h5, ?_⟩)
  · have heq : F \ K = F \ (K ∩ Metric.ball y s) := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
      · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub (h1.1 hzF)⟩⟩
    rwa [heq]
  · have heq : F \ (K ∩ Metric.ball y s) = F \ K := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub (h1.1 hzF)⟩⟩
      · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
    rwa [heq]

private lemma etaK_eq_inter_ball {N : ℕ} (K : Set (Euc N)) (x : Euc N) (r : ℝ)
    {y : Euc N} {s : ℝ} (hsub : Metric.ball x r ⊆ Metric.ball y s) :
    etaK (K ∩ Metric.ball y s) x r = etaK K x r := by
  unfold etaK
  rw [Csep_eq_inter_ball K x r hsub]
  congr 1; congr 1; ext v; simp only [mem_image]
  constructor <;> (rintro ⟨F, hF, rfl⟩; refine ⟨F, hF, ?_⟩)
  · rcases hF with ⟨_, _, h1, _⟩
    have heq : F \ (K ∩ Metric.ball y s) = F \ K := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub (h1.1 hzF)⟩⟩
      · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
    rw [heq]
  · rcases hF with ⟨_, _, h1, _⟩
    have heq : F \ (K ∩ Metric.ball y s) = F \ K := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, hsub (h1.1 hzF)⟩⟩
      · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
    rw [heq]

private lemma isMinSepExt_inter_ball {N : ℕ} {K E : Set (Euc N)} {x : Euc N} {r : ℝ}
    {y : Euc N} {s : ℝ} (hsub : Metric.ball x r ⊆ Metric.ball y s) :
    IsMinSepExt (K ∩ Metric.ball y s) E x r ↔ IsMinSepExt K E x r := by
  unfold IsMinSepExt
  rw [Csep_eq_inter_ball K x r hsub, etaK_eq_inter_ball K x r hsub]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · rcases h1 with ⟨_, _, hcl, _⟩
    have heq : E \ (K ∩ Metric.ball y s) = E \ K := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hzE, hnot⟩; exact ⟨hzE, fun hzK => hnot ⟨hzK, hsub (hcl.1 hzE)⟩⟩
      · rintro ⟨hzE, hzK⟩; exact ⟨hzE, fun h => hzK h.1⟩
    rwa [← heq]
  · rcases h1 with ⟨_, _, hcl, _⟩
    have heq : E \ (K ∩ Metric.ball y s) = E \ K := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hzE, hnot⟩; exact ⟨hzE, fun hzK => hnot ⟨hzK, hsub (hcl.1 hzE)⟩⟩
      · rintro ⟨hzE, hzK⟩; exact ⟨hzE, fun h => hzK h.1⟩
    rwa [heq]

/-- Existence of a minimal separating extension of `M.K` on any sub-ball `B(x, r) ⊆ Ω`. -/
private lemma exists_minSepExt {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x : Euc N} {r : ℝ} (hr : 0 < r) (hx : x ∈ M.K) (hB : Metric.ball x r ⊆ Ω)
    (hh : h.val r ≤ ext.eps_Ahlf) (hβ : betaK M.K x r ≤ 1 / 2) :
    ∃ E : Set (Euc N), IsMinSepExt M.K E x r := by
  have hcl := isRelClosedIn_inter_ball M.hK_closed hB
  have hcor := isCoral_inter_ball (x := x) (r := r) M.hK_coral
  have hβ' : betaK (M.K ∩ Metric.ball x r) x r ≤ 1 / 2 := by
    rwa [betaK_eq_inter_ball M.K x r subset_rfl]
  have hfin : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x r) ∩ Metric.ball x r) < ⊤ := by
    rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x r hr hB hh).2.1 ENNReal.ofReal_lt_top
  obtain ⟨⟨_, Ωstar, _, _, _, _, _, _, hE_min, _⟩, _⟩ :=
    theorem_3_1_part3_equiv hN ext hr hcl hcor ⟨hx, Metric.mem_ball_self hr⟩ hβ' hfin
  exact ⟨_, (isMinSepExt_inter_ball subset_rfl).mp hE_min⟩

/-- Integrability of `|e(M.u)|^2` on `B(x₀, r₀) \ M.K` whenever `B(x₀, r₀) ⊆ Ω` and
`h(r₀) ≤ eps_Ahlf`, obtained by monotone convergence from `M.hloc_fin` and `ext.ahlfors_regularity`. -/
private lemma integrableOn_symGrad_ball {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x₀ : Euc N} {r₀ : ℝ} (hr₀ : 0 < r₀) (hB : Metric.ball x₀ r₀ ⊆ Ω)
    (hh : h.val r₀ ≤ ext.eps_Ahlf) :
    IntegrableOn (fun x => frobNormSq (symGrad M.u (Ω \ M.K) x))
      (Metric.ball x₀ r₀ \ M.K) volume := by
  let f : Euc N → ℝ := fun x => frobNormSq (symGrad M.u (Ω \ M.K) x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => frobNormSq_nonneg _
  let rseq : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * r₀
  have hrseq_pos : ∀ n, 0 < rseq n := fun n => by
    dsimp only [rseq]
    have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
    nlinarith
  have hrseq_lt : ∀ n, rseq n < r₀ := fun n => by
    dsimp only [rseq]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hrseq_mono : Monotone rseq := fun m n hmn => by
    dsimp only [rseq]
    have h1 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) h1
    nlinarith
  let Sn : ℕ → Set (Euc N) := fun n => Metric.ball x₀ (rseq n) \ M.K
  have hSn_union : (⋃ n : ℕ, Sn n) = Metric.ball x₀ r₀ \ M.K := by
    ext x
    simp only [Sn, mem_iUnion, Set.mem_sdiff, Metric.mem_ball]
    constructor
    · rintro ⟨n, hxn, hxK⟩; exact ⟨lt_trans hxn (hrseq_lt n), hxK⟩
    · rintro ⟨hxr, hxK⟩
      have hdiff : 0 < (r₀ - dist x x₀) / r₀ := div_pos (by linarith) hr₀
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff
      refine ⟨n, ?_, hxK⟩
      have hlt : 1 / ((n : ℝ) + 2) < (r₀ - dist x x₀) / r₀ := by
        have hstep : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact lt_of_le_of_lt hstep hn
      have hmul := (lt_div_iff₀ hr₀).mp hlt
      dsimp only [rseq]; linarith
  have hSn_int : ∀ n, IntegrableOn f (Sn n) volume := fun n => by
    have hcl : closure (Metric.ball x₀ (rseq n)) ⊆ Ω :=
      (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (hrseq_lt n))).trans hB
    have hcpct : IsCompact (closure (Metric.ball x₀ (rseq n))) :=
      (isCompact_closedBall x₀ (rseq n)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    exact (M.hloc_fin (Metric.ball x₀ (rseq n)) Metric.isOpen_ball hcl hcpct).1
  have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n => by
    have hopen : IsOpen (Sn n) := by
      have heq : Sn n = Metric.ball x₀ (rseq n) \ (M.K ∩ Metric.ball x₀ (rseq n)) := by
        ext x; simp [Sn, Set.mem_sdiff]
      rw [heq]
      exact isOpen_sdiff_relClosed Metric.isOpen_ball
        (isRelClosedIn_inter_ball M.hK_closed ((Metric.ball_subset_ball (le_of_lt (hrseq_lt n))).trans hB))
    exact hopen.measurableSet
  have hSn_bdd : ∀ n, (∫⁻ x in Sn n, ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal (ext.Cbar_Ahlf * r₀ ^ (N - 1)) := fun n => by
    have hint_eq : (∫⁻ x in Sn n, ENNReal.ofReal (f x)) = ENNReal.ofReal (∫ x in Sn n, f x) :=
      (ofReal_integral_eq_lintegral_ofReal (hSn_int n) (ae_of_all _ hf_nn)).symm
    rw [hint_eq]
    have hahlf := (ext.ahlfors_regularity M x₀ (rseq n) (hrseq_pos n)
      ((Metric.ball_subset_ball (le_of_lt (hrseq_lt n))).trans hB)
      (le_trans (h.mono (rseq n) r₀ (hrseq_pos n) (le_of_lt (hrseq_lt n))) hh)).1
    unfold omegaU at hahlf
    rw [zpow_one_sub_eq_inv_pow hN] at hahlf
    have h1 : (∫ x in Sn n, f x) ≤ ext.Cbar_Ahlf * (rseq n) ^ (N - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hahlf (pow_nonneg (le_of_lt (hrseq_pos n)) (N - 1))
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt (hrseq_pos n))), one_mul] at hmul
      linarith
    have h2 : (rseq n) ^ (N - 1) ≤ r₀ ^ (N - 1) :=
      pow_le_pow_left₀ (le_of_lt (hrseq_pos n)) (le_of_lt (hrseq_lt n)) _
    have h3 : ext.Cbar_Ahlf * (rseq n) ^ (N - 1) ≤ ext.Cbar_Ahlf * r₀ ^ (N - 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith [ext.hCbar_Ahlf])
    exact ENNReal.ofReal_le_ofReal (le_trans h1 h3)
  have haesm : AEStronglyMeasurable f (volume.restrict (Metric.ball x₀ r₀ \ M.K)) := by
    rw [← hSn_union, aestronglyMeasurable_iUnion_iff]
    exact fun n => (hSn_int n).aestronglyMeasurable
  have hfin : HasFiniteIntegral f (volume.restrict (Metric.ball x₀ r₀ \ M.K)) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
    have hmono : Monotone (fun n x => (Sn n).indicator (fun y => ENNReal.ofReal (f y)) x) := by
      intro m n hmn x
      by_cases hx : x ∈ Sn m
      · have hxn : x ∈ Sn n := ⟨Metric.ball_subset_ball (hrseq_mono hmn) hx.1, hx.2⟩
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxn]
      · simp [Set.indicator_of_notMem hx]
    have hsup : (fun x => (Metric.ball x₀ r₀ \ M.K).indicator (fun y => ENNReal.ofReal (f y)) x) =
        fun x => ⨆ n, (Sn n).indicator (fun y => ENNReal.ofReal (f y)) x := by
      ext x
      rw [← hSn_union]
      by_cases hx : x ∈ ⋃ n, Sn n
      · rw [Set.indicator_of_mem hx]
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        refine le_antisymm (le_iSup_of_le n (by simp [hn])) (iSup_le fun k => by
          by_cases hk : x ∈ Sn k <;> simp [hk])
      · rw [Set.indicator_of_notMem hx]
        symm; refine le_antisymm (iSup_le fun k => ?_) zero_le
        have hnk : x ∉ Sn k := fun hk => hx (mem_iUnion.mpr ⟨k, hk⟩)
        simp [hnk]
    have hball_meas : MeasurableSet (Metric.ball x₀ r₀ \ M.K) := by
      rw [← hSn_union]; exact MeasurableSet.iUnion hSn_meas
    have haemeas_ind : ∀ n, AEMeasurable ((Sn n).indicator (fun y => ENNReal.ofReal (f y))) volume := fun n => by
      have heq : (Sn n).indicator (fun y => ENNReal.ofReal (f y)) = fun y => ENNReal.ofReal ((Sn n).indicator f y) := by
        ext y; by_cases hy : y ∈ Sn n <;> simp [hy]
      rw [heq]
      exact ((hSn_int n).integrable_indicator (hSn_meas n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [← lintegral_indicator hball_meas, hsup,
      lintegral_iSup' haemeas_ind (ae_of_all _ fun x m n hmn => hmono hmn x)]
    have hle : (⨆ n, ∫⁻ a, (Sn n).indicator (fun y => ENNReal.ofReal (f y)) a) ≤
        ENNReal.ofReal (ext.Cbar_Ahlf * r₀ ^ (N - 1)) :=
      iSup_le fun n => by rw [lintegral_indicator (hSn_meas n)]; exact hSn_bdd n
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  exact ⟨haesm, hfin⟩

/-- `M.u ∈ LD(B(x₀, r₀) \ E)` whenever `E` is a minimal separating extension of `M.K` in `B(x₀, r₀)`. -/
private lemma inLD_ball_of_minSepExt {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x₀ : Euc N} {r₀ : ℝ} {E : Set (Euc N)}
    (hr₀ : 0 < r₀) (hB : Metric.ball x₀ r₀ ⊆ Ω) (hh : h.val r₀ ≤ ext.eps_Ahlf)
    (hE : IsMinSepExt M.K E x₀ r₀) :
    InLD M.u (Metric.ball x₀ r₀ \ E) ∧
    (∫ x in Metric.ball x₀ r₀ \ E, frobNormSq (symGrad M.u (Metric.ball x₀ r₀ \ E) x)) =
      ∫ x in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) x) := by
  obtain ⟨_, _, hE_cl, _, hKE, _, _, hE_diff_fin⟩ := hE.1
  have hsub : Metric.ball x₀ r₀ \ E ⊆ Ω \ M.K := fun x ⟨hxB, hxnotE⟩ =>
    ⟨hB hxB, fun hxK => hxnotE (hKE ⟨hxK, hxB⟩)⟩
  have hBE_open : IsOpen (Metric.ball x₀ r₀ \ E) := isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl
  have hu_w12_BE : InW12Loc M.u (Metric.ball x₀ r₀ \ E) := by
    obtain ⟨G, ⟨hGu, hGG, hGw⟩, hGcomp⟩ := M.hu_w12
    refine ⟨G, ⟨hGu.mono_set hsub, fun i j => (hGG i j).mono_set hsub, fun φ hφ i j => ?_⟩,
      fun K hK hKsub => hGcomp K hK (hKsub.trans hsub)⟩
    have hφ_Ω : IsSmoothTestFun (Ω \ M.K) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
    have h1 := hGw φ hφ_Ω i j
    have hfderiv_zero : ∀ x ∉ Metric.ball x₀ r₀ \ E, fderiv ℝ φ x = 0 := fun x hx => by
      have hxnot : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      exact ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot)
          fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
    have hφ_zero : ∀ x ∉ Metric.ball x₀ r₀ \ E, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
    have hlhs : (∫ x in Ω \ M.K, M.u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in Metric.ball x₀ r₀ \ E, M.u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
            (fun x hx => by simp [hfderiv_zero x (fun h => hx (hsub h))]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x₀ r₀ \ E)
            (fun x hx => by simp [hfderiv_zero x hx])]
    have hrhs : (∫ x in Ω \ M.K, G x i j * φ x) =
        ∫ x in Metric.ball x₀ r₀ \ E, G x i j * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
            (fun x hx => by simp [hφ_zero x (fun h => hx (hsub h))]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x₀ r₀ \ E)
            (fun x hx => by simp [hφ_zero x hx])]
    rw [← hlhs, ← hrhs]
    exact h1
  have hae_wg : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀ \ E)),
      weakGrad M.u (Metric.ball x₀ r₀ \ E) x = weakGrad M.u (Ω \ M.K) x :=
    weakGrad_eq_ae_on_open hBE_open subset_rfl hsub hu_w12_BE M.hu_w12 (ae_of_all _ fun _ => rfl)
  have hint_BK : IntegrableOn (fun x => frobNormSq (symGrad M.u (Ω \ M.K) x))
      (Metric.ball x₀ r₀ \ M.K) volume :=
    integrableOn_symGrad_ball hN ext M hr₀ hB hh
  have hBE_sub_BK : Metric.ball x₀ r₀ \ E ⊆ Metric.ball x₀ r₀ \ M.K := fun x ⟨hxB, hxnotE⟩ =>
    ⟨hxB, fun hxK => hxnotE (hKE ⟨hxK, hxB⟩)⟩
  have hint_BE_old : IntegrableOn (fun x => frobNormSq (symGrad M.u (Ω \ M.K) x))
      (Metric.ball x₀ r₀ \ E) volume :=
    hint_BK.mono_set hBE_sub_BK
  have hint_BE : IntegrableOn (fun x => frobNormSq (symGrad M.u (Metric.ball x₀ r₀ \ E) x))
      (Metric.ball x₀ r₀ \ E) volume := by
    refine hint_BE_old.congr_fun_ae ?_
    filter_upwards [hae_wg] with x hx
    unfold symGrad; rw [hx]
  have hvol_diff : volume ((Metric.ball x₀ r₀ \ M.K) \ (Metric.ball x₀ r₀ \ E)) = 0 := by
    have hsub_EK : (Metric.ball x₀ r₀ \ M.K) \ (Metric.ball x₀ r₀ \ E) ⊆ E \ M.K := by
      intro x ⟨⟨hxB, hxnotK⟩, hnot⟩
      refine ⟨?_, hxnotK⟩
      by_contra hxnotE
      exact hnot ⟨hxB, hxnotE⟩
    exact measure_mono_null hsub_EK (volume_eq_zero_of_hausdorff_lt_top hN hE_diff_fin)
  have hset_ae : (Metric.ball x₀ r₀ \ E : Set (Euc N)) =ᵐ[volume] Metric.ball x₀ r₀ \ M.K := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hBE_sub_BK ▸ subset_rfl) measure_empty, hvol_diff⟩
  refine ⟨⟨hu_w12_BE, hint_BE⟩, ?_⟩
  calc (∫ x in Metric.ball x₀ r₀ \ E, frobNormSq (symGrad M.u (Metric.ball x₀ r₀ \ E) x))
      = ∫ x in Metric.ball x₀ r₀ \ E, frobNormSq (symGrad M.u (Ω \ M.K) x) := by
          refine integral_congr_ae ?_
          filter_upwards [hae_wg] with x hx
          unfold symGrad; rw [hx]
    _ = ∫ x in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) x) :=
        setIntegral_congr_set hset_ae

/-- `InW12Loc` for the zero function on any open set. -/
private lemma inW12Loc_zero {N : ℕ} (U : Set (Euc N)) :
    InW12Loc (fun _ : Euc N => (0 : Euc N)) U := by
  refine ⟨fun _ => 0, ⟨locallyIntegrableOn_const 0, fun _ _ => locallyIntegrableOn_const 0,
    fun φ _ _ _ => by simp⟩, fun K hK _ => ?_⟩
  have h0 : (fun _ : Euc N => frobNormSq (0 : Mat N)) = fun _ => 0 := by
    ext x; simp [frobNormSq, frobInner]
  rw [h0]
  exact ⟨by simp, by simp⟩

/-- Weak gradient of the zero function vanishes a.e. on any open set. -/
private lemma symGrad_zero_ae {N : ℕ} {U : Set (Euc N)} (hU : IsOpen U) :
    ∀ᵐ x ∂(volume.restrict U), symGrad (fun _ : Euc N => (0 : Euc N)) U x = 0 := by
  have hu0 : InW12Loc (fun _ : Euc N => (0 : Euc N)) U := inW12Loc_zero U
  have hG : HasWeakDerivOn (fun _ : Euc N => (0 : Euc N))
      (weakGrad (fun _ : Euc N => (0 : Euc N)) U) U := by
    unfold weakGrad; simp only [hu0, ↓reduceDIte]; exact (Classical.choose_spec hu0).1
  have hentry : ∀ i j : Fin N, ∀ᵐ x ∂volume, x ∈ U →
      weakGrad (fun _ : Euc N => (0 : Euc N)) U x i j = 0 := fun i j => by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.2.1 i j) fun φ hφ_cd hφ_cs hφ_sub => ?_
    have htest : IsSmoothTestFun U φ := ⟨hφ_cd, hφ_cs, hφ_sub⟩
    have hφ0 : ∀ x ∉ U, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)
    have hw := hG.2.2 φ htest i j
    simp only [PiLp.zero_apply, zero_mul, integral_zero] at hw
    have heq : (∫ x, φ x • weakGrad (fun _ : Euc N => (0 : Euc N)) U x i j) =
        ∫ x in U, weakGrad (fun _ : Euc N => (0 : Euc N)) U x i j * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (fun x hx => by simp [hφ0 x hx])]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul, mul_comm])
    rw [heq]; linarith
  have hall := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hall] with x hx hxU
  unfold symGrad symPart
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply,
    hx i j hxU, hx j i hxU, add_zero, smul_zero]

/-- Restricting `InW12Loc u U` to a subset `V ⊆ U`. -/
private lemma inW12Loc_mono {N : ℕ} {u : Euc N → Euc N} {U V : Set (Euc N)}
    (hVsub : V ⊆ U) (hu : InW12Loc u U) : InW12Loc u V := by
  obtain ⟨G, ⟨hGu, hGG, hGw⟩, hGcomp⟩ := hu
  refine ⟨G, ⟨hGu.mono_set hVsub, fun i j => (hGG i j).mono_set hVsub, fun φ hφ i j => ?_⟩,
    fun K hK hKsub => hGcomp K hK (hKsub.trans hVsub)⟩
  have hφ_U : IsSmoothTestFun U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVsub⟩
  have hfderiv_zero : ∀ x ∉ V, fderiv ℝ φ x = 0 := fun x hx => by
    have hxnot : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    exact ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot)
        fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
  have hφ_zero : ∀ x ∉ V, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  have hlhs : (∫ x in U, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
      ∫ x in V, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
          (fun x hx => by simp [hfderiv_zero x (fun h => hx (hVsub h))]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
          (fun x hx => by simp [hfderiv_zero x hx])]
  have hrhs : (∫ x in U, G x i j * φ x) = ∫ x in V, G x i j * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
          (fun x hx => by simp [hφ_zero x (fun h => hx (hVsub h))]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
          (fun x hx => by simp [hφ_zero x hx])]
  rw [← hlhs, ← hrhs]
  exact hGw φ hφ_U i j

/-- Congruence of `InW12Loc` under pointwise equality on an open set `V`. -/
private lemma inW12Loc_congr {N : ℕ} {u₁ u₂ : Euc N → Euc N} {V : Set (Euc N)}
    (hV : IsOpen V) (heq : ∀ x ∈ V, u₁ x = u₂ x) (hu₁ : InW12Loc u₁ V) : InW12Loc u₂ V := by
  obtain ⟨G, ⟨hGu, hGG, hGw⟩, hGcomp⟩ := hu₁
  refine ⟨G, ⟨?_, hGG, fun φ hφ i j => ?_⟩, fun K hK hKsub => ?_⟩
  · intro x hx
    obtain ⟨s, hs, hint⟩ := hGu x hx
    obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hV x hx
    have hmem : s ∩ Metric.ball x r ∈ 𝓝[V] x :=
      Filter.inter_mem hs (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    refine ⟨s ∩ Metric.ball x r, hmem, ?_⟩
    have h1 : IntegrableOn u₁ (s ∩ Metric.ball x r) volume := hint.mono_set inter_subset_left
    have hsub : s ∩ Metric.ball x r ⊆ V := inter_subset_right.trans hBr
    refine h1.congr_fun_ae ?_
    have hae : ∀ᵐ y ∂(volume.restrict V), u₁ y = u₂ y :=
      (ae_restrict_iff' hV.measurableSet).mpr (ae_of_all _ heq)
    exact (ae_restrict_of_ae_restrict_of_subset hsub hae)
  · have h1 := hGw φ hφ i j
    have hint : (∫ x in V, u₂ x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in V, u₁ x i * fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      setIntegral_congr_fun hV.measurableSet fun x hx => by rw [heq x hx]
    rw [hint]; exact h1
  · exact ⟨(hGcomp K hK hKsub).1.congr_fun (fun x hx => by dsimp only; rw [heq x (hKsub hx)]) hK.measurableSet,
      (hGcomp K hK hKsub).2⟩

/-- Gluing `InW12Loc` across two disjoint open sets `V₁, V₂`. -/
private lemma inW12Loc_union_disjoint {N : ℕ} {u : Euc N → Euc N} {V₁ V₂ : Set (Euc N)}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hdisj : Disjoint V₁ V₂)
    (hu₁ : InW12Loc u V₁) (hu₂ : InW12Loc u V₂) :
    InW12Loc u (V₁ ∪ V₂) := by
  obtain ⟨G₁, ⟨hGu₁, hGG₁, hGw₁⟩, hGcomp₁⟩ := hu₁
  obtain ⟨G₂, ⟨hGu₂, hGG₂, hGw₂⟩, hGcomp₂⟩ := hu₂
  let G : Euc N → Mat N := fun x => if x ∈ V₁ then G₁ x else G₂ x
  have hG_eq1 : ∀ x ∈ V₁, G x = G₁ x := fun x hx => by simp [G, hx]
  have hG_eq2 : ∀ x ∈ V₂, G x = G₂ x := fun x hx => by simp [G, Set.disjoint_right.mp hdisj hx]
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases hx with hx1 | hx2
    · obtain ⟨s, hs, hint⟩ := hGu₁ x hx1
      rw [hV₁.nhdsWithin_eq hx1] at hs
      exact ⟨s, nhdsWithin_le_nhds hs, hint⟩
    · obtain ⟨s, hs, hint⟩ := hGu₂ x hx2
      rw [hV₂.nhdsWithin_eq hx2] at hs
      exact ⟨s, nhdsWithin_le_nhds hs, hint⟩
  · intro i j x hx
    rcases hx with hx1 | hx2
    · obtain ⟨s, hs, hint⟩ := hGG₁ i j x hx1
      rw [hV₁.nhdsWithin_eq hx1] at hs
      have hmem : s ∩ V₁ ∈ 𝓝[V₁ ∪ V₂] x :=
        Filter.inter_mem (nhdsWithin_le_nhds hs) (nhdsWithin_le_nhds (hV₁.mem_nhds hx1))
      refine ⟨s ∩ V₁, hmem, (hint.mono_set inter_subset_left).congr_fun_ae ?_⟩
      have hae : ∀ᵐ y ∂(volume.restrict V₁), G₁ y i j = G y i j :=
        (ae_restrict_iff' hV₁.measurableSet).mpr (ae_of_all _ fun y hy => (hG_eq1 y hy).symm ▸ rfl)
      exact ae_restrict_of_ae_restrict_of_subset inter_subset_right hae
    · obtain ⟨s, hs, hint⟩ := hGG₂ i j x hx2
      rw [hV₂.nhdsWithin_eq hx2] at hs
      have hmem : s ∩ V₂ ∈ 𝓝[V₁ ∪ V₂] x :=
        Filter.inter_mem (nhdsWithin_le_nhds hs) (nhdsWithin_le_nhds (hV₂.mem_nhds hx2))
      refine ⟨s ∩ V₂, hmem, (hint.mono_set inter_subset_left).congr_fun_ae ?_⟩
      have hae : ∀ᵐ y ∂(volume.restrict V₂), G₂ y i j = G y i j :=
        (ae_restrict_iff' hV₂.measurableSet).mpr (ae_of_all _ fun y hy => (hG_eq2 y hy).symm ▸ rfl)
      exact ae_restrict_of_ae_restrict_of_subset inter_subset_right hae
  · intro φ hφ i j
    let φ₁ : Euc N → ℝ := fun x => if x ∈ V₁ then φ x else 0
    let φ₂ : Euc N → ℝ := fun x => if x ∈ V₂ then φ x else 0
    have hts1_sub : tsupport φ₁ ⊆ tsupport φ \ V₂ := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport φ).inter hV₂.isClosed_compl)
      have hx1 : x ∈ V₁ := by
        by_contra hnot; exact hx (by simp [φ₁, hnot])
      have hφx : φ x ≠ 0 := by simpa [φ₁, hx1] using hx
      exact ⟨subset_tsupport φ hφx, Set.disjoint_left.mp hdisj hx1⟩
    have hts2_sub : tsupport φ₂ ⊆ tsupport φ \ V₁ := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport φ).inter hV₁.isClosed_compl)
      have hx2 : x ∈ V₂ := by
        by_contra hnot; exact hx (by simp [φ₂, hnot])
      have hφx : φ x ≠ 0 := by simpa [φ₂, hx2] using hx
      exact ⟨subset_tsupport φ hφx, Set.disjoint_right.mp hdisj hx2⟩
    have hK1_eq : tsupport φ \ V₂ = tsupport φ ∩ V₁ := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hx, hnot2⟩; exact ⟨hx, (hφ.2.2 hx).resolve_right hnot2⟩
      · rintro ⟨hx, hx1⟩; exact ⟨hx, Set.disjoint_left.mp hdisj hx1⟩
    have hK2_eq : tsupport φ \ V₁ = tsupport φ ∩ V₂ := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hx, hnot1⟩; exact ⟨hx, (hφ.2.2 hx).resolve_left hnot1⟩
      · rintro ⟨hx, hx2⟩; exact ⟨hx, Set.disjoint_right.mp hdisj hx2⟩
    have hK1_cpct : IsCompact (tsupport φ ∩ V₁) := by rw [← hK1_eq]; exact hφ.2.1.diff hV₂
    have hK2_cpct : IsCompact (tsupport φ ∩ V₂) := by rw [← hK2_eq]; exact hφ.2.1.diff hV₁
    have hφ1_cd : ContDiff ℝ ∞ φ₁ := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx1 : x ∈ V₁
      · exact hφ.1.contDiffAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hV₁.mem_nhds hx1) fun y hy => by simp only [φ₁, hy, ↓reduceIte])
      · by_cases hx2 : x ∈ V₂
        · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hV₂.mem_nhds hx2) fun y hy => by
              have hnot : y ∉ V₁ := Set.disjoint_right.mp hdisj hy
              simp [φ₁, hnot])
        · have hxnot : x ∉ tsupport φ := fun h => (hφ.2.2 h).elim hx1 hx2
          exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot) fun y hy => by
              dsimp only [φ₁]; split_ifs
              · exact image_eq_zero_of_notMem_tsupport hy
              · rfl)
    have hφ2_cd : ContDiff ℝ ∞ φ₂ := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx2 : x ∈ V₂
      · exact hφ.1.contDiffAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hV₂.mem_nhds hx2) fun y hy => by simp only [φ₂, hy, ↓reduceIte])
      · by_cases hx1 : x ∈ V₁
        · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hV₁.mem_nhds hx1) fun y hy => by
              have hnot : y ∉ V₂ := Set.disjoint_left.mp hdisj hy
              simp [φ₂, hnot])
        · have hxnot : x ∉ tsupport φ := fun h => (hφ.2.2 h).elim hx1 hx2
          exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot) fun y hy => by
              dsimp only [φ₂]; split_ifs
              · exact image_eq_zero_of_notMem_tsupport hy
              · rfl)
    have htest1 : IsSmoothTestFun V₁ φ₁ :=
      ⟨hφ1_cd, hφ.2.1.of_isClosed_subset (isClosed_tsupport φ₁) (hts1_sub.trans sdiff_subset),
        hts1_sub.trans (hK1_eq ▸ inter_subset_right)⟩
    have htest2 : IsSmoothTestFun V₂ φ₂ :=
      ⟨hφ2_cd, hφ.2.1.of_isClosed_subset (isClosed_tsupport φ₂) (hts2_sub.trans sdiff_subset),
        hts2_sub.trans (hK2_eq ▸ inter_subset_right)⟩
    have hfd1 : ∀ x ∈ V₁, fderiv ℝ φ₁ x = fderiv ℝ φ x := fun x hx =>
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV₁.mem_nhds hx) fun y hy => by simp [φ₁, hy])
    have hfd2 : ∀ x ∈ V₂, fderiv ℝ φ₂ x = fderiv ℝ φ x := fun x hx =>
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV₂.mem_nhds hx) fun y hy => by simp [φ₂, hy])
    have hfderiv_zero : ∀ x ∉ tsupport φ, fderiv ℝ φ x = 0 := fun x hx =>
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)
          fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
    have hcont_fd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    -- Integrability on V₁ and V₂ for setIntegral_union
    have hint_u1 : IntegrableOn (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) V₁ volume := by
      have h1 : IntegrableOn (fun x => u x i) (tsupport φ ∩ V₁) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          (hGu₁.integrableOn_compact_subset inter_subset_right hK1_cpct)
      have h2 : IntegrableOn (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • u x i)
          (tsupport φ ∩ V₁) volume := integrableOn_continuous_smul hK1_cpct hcont_fd.continuousOn h1
      have h2' : IntegrableOn (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1))
          (tsupport φ ∩ V₁) volume :=
        h2.congr_fun (fun x _ => by simp [smul_eq_mul, mul_comm]) hK1_cpct.measurableSet
      have heq : V₁ = (tsupport φ ∩ V₁) ∪ (V₁ \ (tsupport φ ∩ V₁)) := by
        ext x; by_cases h : x ∈ tsupport φ <;> simp [h]
      rw [heq]
      refine h2'.union (integrableOn_zero.congr_fun (fun x hx => ?_)
        (hV₁.measurableSet.diff hK1_cpct.measurableSet))
      have hxnot : x ∉ tsupport φ := fun h => hx.2 ⟨h, hx.1⟩
      simp [hfderiv_zero x hxnot]
    have hint_u2 : IntegrableOn (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) V₂ volume := by
      have h1 : IntegrableOn (fun x => u x i) (tsupport φ ∩ V₂) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          (hGu₂.integrableOn_compact_subset inter_subset_right hK2_cpct)
      have h2 : IntegrableOn (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • u x i)
          (tsupport φ ∩ V₂) volume := integrableOn_continuous_smul hK2_cpct hcont_fd.continuousOn h1
      have h2' : IntegrableOn (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1))
          (tsupport φ ∩ V₂) volume :=
        h2.congr_fun (fun x _ => by simp [smul_eq_mul, mul_comm]) hK2_cpct.measurableSet
      have heq : V₂ = (tsupport φ ∩ V₂) ∪ (V₂ \ (tsupport φ ∩ V₂)) := by
        ext x; by_cases h : x ∈ tsupport φ <;> simp [h]
      rw [heq]
      refine h2'.union (integrableOn_zero.congr_fun (fun x hx => ?_)
        (hV₂.measurableSet.diff hK2_cpct.measurableSet))
      have hxnot : x ∉ tsupport φ := fun h => hx.2 ⟨h, hx.1⟩
      simp [hfderiv_zero x hxnot]
    have hint_G1 : IntegrableOn (fun x => G x i j * φ x) V₁ volume := by
      have h1 : IntegrableOn (fun x => G₁ x i j) (tsupport φ ∩ V₁) volume :=
        (hGG₁ i j).integrableOn_compact_subset inter_subset_right hK1_cpct
      have h2 : IntegrableOn (fun x => φ x • G₁ x i j) (tsupport φ ∩ V₁) volume :=
        integrableOn_continuous_smul hK1_cpct hφ.1.continuous.continuousOn h1
      have h2' : IntegrableOn (fun x => G x i j * φ x) (tsupport φ ∩ V₁) volume :=
        h2.congr_fun (fun x hx => by simp [hG_eq1 x hx.2, smul_eq_mul, mul_comm]) hK1_cpct.measurableSet
      have heq : V₁ = (tsupport φ ∩ V₁) ∪ (V₁ \ (tsupport φ ∩ V₁)) := by
        ext x; by_cases h : x ∈ tsupport φ <;> simp [h]
      rw [heq]
      refine h2'.union (integrableOn_zero.congr_fun (fun x hx => ?_)
        (hV₁.measurableSet.diff hK1_cpct.measurableSet))
      have hxnot : x ∉ tsupport φ := fun h => hx.2 ⟨h, hx.1⟩
      simp [image_eq_zero_of_notMem_tsupport hxnot]
    have hint_G2 : IntegrableOn (fun x => G x i j * φ x) V₂ volume := by
      have h1 : IntegrableOn (fun x => G₂ x i j) (tsupport φ ∩ V₂) volume :=
        (hGG₂ i j).integrableOn_compact_subset inter_subset_right hK2_cpct
      have h2 : IntegrableOn (fun x => φ x • G₂ x i j) (tsupport φ ∩ V₂) volume :=
        integrableOn_continuous_smul hK2_cpct hφ.1.continuous.continuousOn h1
      have h2' : IntegrableOn (fun x => G x i j * φ x) (tsupport φ ∩ V₂) volume :=
        h2.congr_fun (fun x hx => by simp [hG_eq2 x hx.2, smul_eq_mul, mul_comm]) hK2_cpct.measurableSet
      have heq : V₂ = (tsupport φ ∩ V₂) ∪ (V₂ \ (tsupport φ ∩ V₂)) := by
        ext x; by_cases h : x ∈ tsupport φ <;> simp [h]
      rw [heq]
      refine h2'.union (integrableOn_zero.congr_fun (fun x hx => ?_)
        (hV₂.measurableSet.diff hK2_cpct.measurableSet))
      have hxnot : x ∉ tsupport φ := fun h => hx.2 ⟨h, hx.1⟩
      simp [image_eq_zero_of_notMem_tsupport hxnot]
    rw [setIntegral_union hdisj hV₂.measurableSet hint_u1 hint_u2,
        setIntegral_union hdisj hV₂.measurableSet hint_G1 hint_G2]
    have hw1 := hGw₁ φ₁ htest1 i j
    have hw2 := hGw₂ φ₂ htest2 i j
    have heq_u1 : (∫ x in V₁, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in V₁, u x i * fderiv ℝ φ₁ x (EuclideanSpace.single j 1) :=
      setIntegral_congr_fun hV₁.measurableSet fun x hx => by rw [hfd1 x hx]
    have heq_u2 : (∫ x in V₂, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        ∫ x in V₂, u x i * fderiv ℝ φ₂ x (EuclideanSpace.single j 1) :=
      setIntegral_congr_fun hV₂.measurableSet fun x hx => by rw [hfd2 x hx]
    have heq_G1 : (∫ x in V₁, G x i j * φ x) = ∫ x in V₁, G₁ x i j * φ₁ x :=
      setIntegral_congr_fun hV₁.measurableSet fun x hx => by simp [hG_eq1 x hx, φ₁, hx]
    have heq_G2 : (∫ x in V₂, G x i j * φ x) = ∫ x in V₂, G₂ x i j * φ₂ x :=
      setIntegral_congr_fun hV₂.measurableSet fun x hx => by simp [hG_eq2 x hx, φ₂, hx]
    rw [heq_u1, heq_u2, heq_G1, heq_G2, hw1, hw2]; ring
  · intro K hK hKsub
    have hK1 : IsCompact (K ∩ V₁) := by
      have heq : K ∩ V₁ = K \ V₂ := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨hxK, hx1⟩; exact ⟨hxK, Set.disjoint_left.mp hdisj hx1⟩
        · rintro ⟨hxK, hnot2⟩; exact ⟨hxK, (hKsub hxK).resolve_right hnot2⟩
      rw [heq]; exact hK.diff hV₂
    have hK2 : IsCompact (K ∩ V₂) := by
      have heq : K ∩ V₂ = K \ V₁ := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨hxK, hx2⟩; exact ⟨hxK, Set.disjoint_right.mp hdisj hx2⟩
        · rintro ⟨hxK, hnot1⟩; exact ⟨hxK, (hKsub hxK).resolve_left hnot1⟩
      rw [heq]; exact hK.diff hV₁
    have hK_eq : K = (K ∩ V₁) ∪ (K ∩ V₂) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hKsub]
    rw [hK_eq]
    refine ⟨(hGcomp₁ (K ∩ V₁) hK1 inter_subset_right).1.union (hGcomp₂ (K ∩ V₂) hK2 inter_subset_right).1, ?_⟩
    have h1 : IntegrableOn (fun x => frobNormSq (G x)) (K ∩ V₁) volume :=
      (hGcomp₁ (K ∩ V₁) hK1 inter_subset_right).2.congr_fun
        (fun x hx => by rw [hG_eq1 x hx.2]) hK1.measurableSet
    have h2 : IntegrableOn (fun x => frobNormSq (G x)) (K ∩ V₂) volume :=
      (hGcomp₂ (K ∩ V₂) hK2 inter_subset_right).2.congr_fun
        (fun x hx => by rw [hG_eq2 x hx.2]) hK2.measurableSet
    exact h1.union h2

/-- Any open connected subset of `Euc N` is path-connected. -/
private lemma isPathConnected_of_isOpen_isPreconnected {N : ℕ} {U : Set (Euc N)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) {x y : Euc N} (hx : x ∈ U) (hy : y ∈ U) :
    JoinedIn U x y := by
  let V : Set (Euc N) := { z ∈ U | JoinedIn U x z }
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]; intro z ⟨hzU, hxz⟩
    obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hU_open z hzU
    refine ⟨r, hr, fun w hw => ⟨hBr hw, hxz.trans ?_⟩⟩
    exact ((convex_ball z r).isPathConnected ⟨z, Metric.mem_ball_self hr⟩).joinedIn
      z (Metric.mem_ball_self hr) w hw |>.mono hBr
  have hW_open : IsOpen (U \ V) := by
    rw [Metric.isOpen_iff]; intro z ⟨hzU, hznotV⟩
    obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hU_open z hzU
    refine ⟨r, hr, fun w hw => ⟨hBr hw, fun hwV => hznotV ⟨hzU, hwV.2.trans ?_⟩⟩⟩
    exact ((convex_ball z r).isPathConnected ⟨z, Metric.mem_ball_self hr⟩).joinedIn
      w hw z (Metric.mem_ball_self hr) |>.mono hBr
  have hcov : U ⊆ V ∪ (U \ V) := fun z hz => by by_cases h : z ∈ V <;> tauto
  have hdisj : Disjoint V (U \ V) := disjoint_sdiff_self_right
  have hxV : x ∈ V := ⟨hx, JoinedIn.refl hx⟩
  by_contra hnot
  have hyW : y ∈ U \ V := ⟨hy, fun h => hnot h.2⟩
  have hne := hU_conn V (U \ V) hV_open hW_open hcov ⟨x, hx, hxV⟩ ⟨y, hy, hyW⟩
  obtain ⟨z, _, hzV, hzW⟩ := hne
  exact hzW.2 hzV

/-- Path first-hitting lemma: if a connected open set `U` meets `sphere x₀ s`, every point of
`U ∩ sphere x₀ s` lies in `C = connectedComponentIn O p₀`, and `U \ ball x₀ s ⊆ O`, then
`U \ closedBall x₀ s ⊆ C`. -/
private lemma outside_closedBall_subset_component {N : ℕ} {U O : Set (Euc N)}
    {x₀ p₀ : Euc N} {s : ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hy₀ : (U ∩ Metric.sphere x₀ s).Nonempty)
    (hsph_sub : U ∩ Metric.sphere x₀ s ⊆ connectedComponentIn O p₀)
    (hout_sub : U \ Metric.ball x₀ s ⊆ O) :
    U \ Metric.closedBall x₀ s ⊆ connectedComponentIn O p₀ := by
  intro z ⟨hzU, hz_out⟩
  obtain ⟨y₀, hy₀U, hy₀S⟩ := hy₀
  have hjoin : JoinedIn U z y₀ := isPathConnected_of_isOpen_isPreconnected hU_open hU_conn hzU hy₀U
  obtain ⟨γ, hγ_sub⟩ := hjoin
  let γ' : ℝ → Euc N := fun t => γ (Set.projIcc 0 1 zero_le_one t)
  have hγ'_cont : Continuous γ' := γ.continuous.comp continuous_projIcc
  let T : Set ℝ := { t ∈ Icc (0 : ℝ) 1 | dist (γ' t) x₀ ≤ s }
  have hT_cl : IsClosed T :=
    isClosed_Icc.inter (isClosed_le (hγ'_cont.dist continuous_const) continuous_const)
  have h1_mem : (1 : ℝ) ∈ T := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    have h1 : γ' 1 = y₀ := by simp [γ']
    rw [h1, Metric.mem_sphere.mp hy₀S]
  have hT_bdd : BddBelow T := ⟨0, fun _ ht => ht.1.1⟩
  let t₀ : ℝ := sInf T
  have ht₀_mem : t₀ ∈ T := hT_cl.csInf_mem ⟨1, h1_mem⟩ hT_bdd
  have hz_gt : s < dist z x₀ := not_le.mp (by simpa [Metric.mem_closedBall] using hz_out)
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 ?_
    intro h0
    have h0' : dist (γ' 0) x₀ ≤ s := by simpa [t₀, ← h0] using ht₀_mem.2
    have hγ0 : γ' 0 = z := by simp [γ']
    rw [hγ0] at h0'; linarith
  have ht₀_sph : dist (γ' t₀) x₀ = s := by
    refine le_antisymm ht₀_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen { t : ℝ | dist (γ' t) x₀ < s } :=
      isOpen_lt (hγ'_cont.dist continuous_const) continuous_const
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hopen t₀ hlt
    let t₁ := max 0 (t₀ - δ / 2)
    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
    have ht₁_mem : t₁ ∈ T := by
      refine ⟨⟨le_max_left _ _, le_trans (le_of_lt ht₁_lt) ht₀_mem.1.2⟩, le_of_lt (hBδ ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) (t₀ - δ / 2)]
    have := csInf_le hT_bdd ht₁_mem
    linarith
  have hγt₀_U : γ' t₀ ∈ U := hγ_sub (Set.projIcc 0 1 zero_le_one t₀)
  have hγt₀_C : γ' t₀ ∈ connectedComponentIn O p₀ :=
    hsph_sub ⟨hγt₀_U, Metric.mem_sphere.mpr ht₀_sph⟩
  have himg_sub : γ' '' Icc 0 t₀ ⊆ O := by
    rintro _ ⟨t, ⟨ht0, htt0⟩, rfl⟩
    refine hout_sub ⟨hγ_sub _, ?_⟩
    rw [Metric.mem_ball, not_lt]
    by_cases hteq : t = t₀
    · rw [hteq, ht₀_sph]
    · have htlt : t < t₀ := lt_of_le_of_ne htt0 hteq
      have htnot : t ∉ T := fun h => not_lt.mpr (csInf_le hT_bdd h) htlt
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, le_trans htt0 ht₀_mem.1.2⟩
      by_contra hlt_s
      push Not at hlt_s
      exact htnot ⟨htIcc, le_of_lt hlt_s⟩
  have himg_conn : IsPreconnected (γ' '' Icc 0 t₀) :=
    isPreconnected_Icc.image γ' hγ'_cont.continuousOn
  have hz_img : z ∈ γ' '' Icc 0 t₀ := ⟨0, ⟨le_rfl, le_of_lt ht₀_pos⟩, by simp [γ']⟩
  have hγt₀_img : γ' t₀ ∈ γ' '' Icc 0 t₀ := ⟨t₀, ⟨le_of_lt ht₀_pos, le_rfl⟩, rfl⟩
  have hsub_C : γ' '' Icc 0 t₀ ⊆ connectedComponentIn O (γ' t₀) :=
    himg_conn.subset_connectedComponentIn hγt₀_img himg_sub
  have hC_eq : connectedComponentIn O (γ' t₀) = connectedComponentIn O p₀ :=
    (connectedComponentIn_eq hγt₀_C).symm
  rw [← hC_eq]
  exact hsub_C hz_img

/-! ### Parameterized Good-Radius Wall Lemma -/

set_option maxHeartbeats 1200000 in
/-- Parameterized version of Lemma 7.3 on any sub-interval `(a r₀, b r₀)` (`0 < a < b ≤ 3/4`)
with ball dilation factor `K_rad ≥ 10`. -/
private lemma good_radii_interval {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    (a b K_rad : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 / 4) (hKrad : 10 ≤ K_rad) :
    ∃ C_int : ℝ, 1 ≤ C_int ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ) (E : Set (Euc N)),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        h.val r₀ ≤ ext.eps_Ahlf →
        betaK M.K x₀ r₀ + etaK M.K x₀ r₀ ≤ barEpsFlat hN ext →
        IsMinSepExt M.K E x₀ r₀ →
        ∀ (ι : Type) [Countable ι] (xB : ι → Euc N) (rB : ι → ℝ)
          (I_flat I_sep : Set ι),
          (∀ i, xB i ∈ M.K ∩ Metric.ball x₀ (9 * r₀ / 10) ∧
            rB i = stopM hN ext * stoppingRadius M.K E (stopTau hN ext) (stopTau1 hN ext) r₀ (xB i) ∧
            0 < rB i ∧ rB i ≤ r₀ / 200) →
          Pairwise (fun i j => Disjoint (Metric.ball (xB i) (rB i)) (Metric.ball (xB j) (rB j))) →
          (⋃ i, Metric.ball (xB i) (rB i)) ⊆
            badRegion M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ →
          Disjoint I_flat I_sep → I_flat ∪ I_sep = Set.univ →
          (∀ i ∈ I_flat, stopTau hN ext ≤
            betaK M.K (xB i) (stoppingRadius M.K E (stopTau hN ext) (stopTau1 hN ext) r₀ (xB i))) →
          (∀ i ∈ I_sep,
            let σi := stoppingRadius M.K E (stopTau hN ext) (stopTau1 hN ext) r₀ (xB i)
            stopTau1 hN ext ≤ σi ^ (1 - (N : ℤ)) *
              (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) σi) \ M.K)).toReal) →
          ∃ Ξ : Set ℝ, MeasurableSet Ξ ∧ Ξ ⊆ Ioo (a * r₀) (b * r₀) ∧
            volume (Ioo (a * r₀) (b * r₀) \ Ξ) ≤ ENNReal.ofReal ((b - a) * r₀ / 2) ∧
            ∀ ρ ∈ Ξ,
              let Iρ : Set ι := { i | (Metric.ball (xB i) (K_rad * rB i) ∩ Metric.sphere x₀ ρ).Nonempty }
              let Γρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.sphere (xB i) (K_rad * rB i)
              (∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1))) ≤
                ENNReal.ofReal (C_int *
                  (betaK M.K x₀ r₀ *
                    badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
                   etaK M.K x₀ r₀) * r₀ ^ (N - 1)) ∧
              closure Γρ \ Γρ ⊆ Metric.sphere x₀ ρ ∩ M.K := by
  set τ := stopTau hN ext
  set τ₁ := stopTau1 hN ext
  set Mstop := stopM hN ext
  have hτ_pos : 0 < τ := stopTau_pos hN ext
  have hτ₁_pos : 0 < τ₁ := stopTau1_pos hN ext
  have hM_pos : 0 < Mstop := stopM_pos hN ext
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  have hba_pos : 0 < b - a := by linarith
  have hKrad_pos : 0 < K_rad := by linarith
  let C_int : ℝ := max 1 ((4 * K_rad / (b - a)) * max (2 * Mstop * τ⁻¹ * ext.C_Ahlf) (Mstop ^ (N - 1) * τ₁⁻¹))
  refine ⟨C_int, le_max_left _ _, ?_⟩
  intro Ω h M x₀ r₀ E hr₀ hx₀ hB hh hflat hE ι _ xB rB I_flat I_sep
    hrB hpair hunion_bad hdisj_I hunion_I hflat_I hsep_I
  change (∀ i, xB i ∈ M.K ∩ Metric.ball x₀ (9 * r₀ / 10) ∧
    rB i = Mstop * stoppingRadius M.K E τ τ₁ r₀ (xB i) ∧ 0 < rB i ∧ rB i ≤ r₀ / 200) at hrB
  change (⋃ i, Metric.ball (xB i) (rB i)) ⊆ badRegion M.K E τ τ₁ Mstop x₀ r₀ at hunion_bad
  change (∀ i ∈ I_flat, τ ≤ betaK M.K (xB i) (stoppingRadius M.K E τ τ₁ r₀ (xB i))) at hflat_I
  change (∀ i ∈ I_sep,
    let σi := stoppingRadius M.K E τ τ₁ r₀ (xB i)
    τ₁ ≤ σi ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) σi) \ M.K)).toReal) at hsep_I
  obtain ⟨_, _, _, _, _, _, _, hE_diff_fin⟩ := hE.1
  have hβ_nn : 0 ≤ betaK M.K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hη_nn : 0 ≤ etaK M.K x₀ r₀ := etaK_nonneg hr₀
  have hm_nn : 0 ≤ badMass M.K E τ τ₁ Mstop x₀ r₀ := badMass_nonneg hr₀
  have hK_fin : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₀) < ⊤ :=
    lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  have hEK_eq : (hausdorffEuc (N - 1) (E \ M.K)).toReal = etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
    have h1 := hE.2
    rw [zpow_one_sub_eq_inv_pow hN] at h1
    calc (hausdorffEuc (N - 1) (E \ M.K)).toReal
        = ((r₀ ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E \ M.K)).toReal) * r₀ ^ (N - 1) := by
            field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
      _ = etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by rw [h1]
  have hm_eq : (hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀)).toReal =
      badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1) := by
    unfold badMass; rw [zpow_one_sub_eq_inv_pow hN]; field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
  have hbad_fin : hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K fun y hy => hy.1)) hK_fin
  have hM_ge : (1 : ℝ) ≤ Mstop := by
    dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
  have hflat_rad : ∀ i ∈ I_flat, rB i ≤ 2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀ := by
    intro i hi
    set σi := stoppingRadius M.K E τ τ₁ r₀ (xB i)
    have hrB_eq : rB i = Mstop * σi := (hrB i).2.1
    have hσi_pos : 0 < σi := by nlinarith [(hrB i).2.2.1]
    have hσi_le : σi ≤ r₀ / 200 := by nlinarith [(hrB i).2.2.2]
    have hBσ_sub : Metric.ball (xB i) σi ⊆ Metric.ball x₀ r₀ := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢
      have h1 := Metric.mem_ball.mp (hrB i).1.2
      linarith [dist_triangle z (xB i) x₀]
    have hβi_le : betaK M.K (xB i) σi ≤ (2 * r₀ / σi) * betaK M.K x₀ r₀ :=
      betaK_shift_le hN hσi_pos hr₀ (hrB i).1.1 hx₀ hBσ_sub
    have hτ_le := le_trans (hflat_I i hi) hβi_le
    have h1 := mul_le_mul_of_nonneg_left hτ_le (le_of_lt hσi_pos)
    have h2 : σi * ((2 * r₀ / σi) * betaK M.K x₀ r₀) = 2 * r₀ * betaK M.K x₀ r₀ := by
      field_simp [ne_of_gt hσi_pos]
    have hσ_bd : σi ≤ 2 * τ⁻¹ * betaK M.K x₀ r₀ * r₀ := by
      have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hτ_pos))
      rw [h2] at h3
      have hl : τ⁻¹ * (σi * τ) = σi := by field_simp [ne_of_gt hτ_pos]
      linarith
    rw [hrB_eq]
    have := mul_le_mul_of_nonneg_left hσ_bd (le_of_lt hM_pos)
    linarith
  have hflat_sum : ∑' i : I_flat, ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
      ENNReal.ofReal (ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1)) := by
    have hterm : ∀ i : I_flat, ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
        ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val)) := by
      intro i
      have hBi_sub : Metric.ball (xB i.val) (rB i.val) ⊆ Metric.ball x₀ r₀ := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z (xB i.val) x₀, Metric.mem_ball.mp (hrB i.val).1.2, (hrB i.val).2.2.2]
      have hahlf := (ext.ahlfors_regularity M (xB i.val) (rB i.val) (hrB i.val).2.2.1
        (hBi_sub.trans hB) (le_trans (h.mono (rB i.val) r₀ (hrB i.val).2.2.1 (by linarith [(hrB i.val).2.2.2])) hh)).2.2
        (hrB i.val).1.1
      have hfin_i : hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBi_sub)) hK_fin)
      have h1 : (rB i.val) ^ (N - 1) ≤ ext.C_Ahlf * (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val))).toReal := by
        have := mul_le_mul_of_nonneg_left hahlf (le_of_lt hCA_pos)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hCA_pos), one_mul] at this
        exact this
      calc ENNReal.ofReal ((rB i.val) ^ (N - 1))
          ≤ ENNReal.ofReal (ext.C_Ahlf * (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val))).toReal) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val)) := by
            rw [ENNReal.ofReal_mul (le_of_lt hCA_pos), ENNReal.ofReal_toReal hfin_i]
    have hdisj_sub : Pairwise (fun i j : I_flat =>
        Disjoint (Metric.ball (xB i.val) (rB i.val)) (Metric.ball (xB j.val) (rB j.val))) :=
      fun i j hij => hpair (fun h => hij (Subtype.ext h))
    have hsub_bad : (⋃ i : I_flat, Metric.ball (xB i.val) (rB i.val)) ⊆ badRegion M.K E τ τ₁ Mstop x₀ r₀ :=
      fun y hy => hunion_bad (by rcases mem_iUnion.mp hy with ⟨i, hi⟩; exact mem_iUnion.mpr ⟨i.val, hi⟩)
    have hbad_open : IsOpen (badRegion M.K E τ τ₁ Mstop x₀ r₀) := by
      unfold badRegion
      exact Metric.isOpen_ball.inter (isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
    have hstep : (∑' i : I_flat, ENNReal.ofReal ((rB i.val) ^ (N - 1))) ≤
        ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀) := by
      calc (∑' i : I_flat, ENNReal.ofReal ((rB i.val) ^ (N - 1)))
          ≤ ∑' i : I_flat, ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xB i.val) (rB i.val)) :=
            tsum_le_tsum fun i => by rw [Measure.restrict_apply measurableSet_ball, inter_comm]; exact hterm i
        _ = ENNReal.ofReal ext.C_Ahlf * ∑' i : I_flat, ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xB i.val) (rB i.val)) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (⋃ i : I_flat, Metric.ball (xB i.val) (rB i.val)) := by
            rw [measure_iUnion hdisj_sub (fun _ => measurableSet_ball)]
        _ ≤ ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (badRegion M.K E τ τ₁ Mstop x₀ r₀) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub_bad) zero_le
        _ = ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀) := by
            rw [Measure.restrict_apply hbad_open.measurableSet, inter_comm]
    calc ∑' i : I_flat, ENNReal.ofReal ((rB i.val) ^ (N - 1))
        ≤ ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀) := hstep
      _ = ENNReal.ofReal (ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1)) := by
          rw [← ENNReal.ofReal_toReal (ne_of_lt hbad_fin), hm_eq, ← ENNReal.ofReal_mul (le_of_lt hCA_pos), mul_assoc]
  have hsep_sum : ∑' i : I_sep, ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
      ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
    have hterm : ∀ i : I_sep, ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
        ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
          ((hausdorffEuc (N - 1)).restrict (E \ M.K)) (Metric.ball (xB i.val) (rB i.val)) := by
      intro i
      set σi := stoppingRadius M.K E τ τ₁ r₀ (xB i.val)
      have hrB_eq : rB i.val = Mstop * σi := (hrB i.val).2.1
      have hσi_pos : 0 < σi := by nlinarith [(hrB i.val).2.2.1]
      have hσi_le_rB : σi ≤ rB i.val := by rw [hrB_eq]; nlinarith
      have h1 := hsep_I i.val i.2
      dsimp only at h1; rw [zpow_one_sub_eq_inv_pow hN] at h1
      have h2 : σi ^ (N - 1) ≤ τ₁⁻¹ * (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i.val) σi) \ M.K)).toReal := by
        have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hσi_pos) (N - 1))
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hσi_pos)), one_mul] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hτ₁_pos))
        have hl : τ₁⁻¹ * (σi ^ (N - 1) * τ₁) = σi ^ (N - 1) := by field_simp [ne_of_gt hτ₁_pos]
        linarith
      have hfin_i : hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i.val) σi) \ M.K) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hE_diff_fin)
      have h3 : (rB i.val) ^ (N - 1) ≤ Mstop ^ (N - 1) * τ₁⁻¹ *
          (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i.val) σi) \ M.K)).toReal := by
        rw [hrB_eq, mul_pow]
        have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hM_pos) (N - 1))
        linarith
      have hsub_i : (E ∩ Metric.ball (xB i.val) σi) \ M.K ⊆ Metric.ball (xB i.val) (rB i.val) ∩ (E \ M.K) :=
        fun z ⟨⟨hzE, hzB⟩, hzNotK⟩ => ⟨Metric.ball_subset_ball hσi_le_rB hzB, hzE, hzNotK⟩
      rw [Measure.restrict_apply measurableSet_ball]
      calc ENNReal.ofReal ((rB i.val) ^ (N - 1))
          ≤ ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ *
              (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i.val) σi) \ M.K)).toReal) :=
            ENNReal.ofReal_le_ofReal h3
        _ = ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
              hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i.val) σi) \ M.K) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_i]
        _ ≤ ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
              hausdorffEuc (N - 1) (Metric.ball (xB i.val) (rB i.val) ∩ (E \ M.K)) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub_i) zero_le
    have hdisj_sub : Pairwise (fun i j : I_sep =>
        Disjoint (Metric.ball (xB i.val) (rB i.val)) (Metric.ball (xB j.val) (rB j.val))) :=
      fun i j hij => hpair (fun h => hij (Subtype.ext h))
    have hstep := tsum_ofReal_le_const_mul_measure ((hausdorffEuc (N - 1)).restrict (E \ M.K))
      Set.univ (fun i : I_sep => xB i.val) (fun i : I_sep => rB i.val)
      (Mstop ^ (N - 1) * τ₁⁻¹) hdisj_sub (subset_univ _) hterm
    calc ∑' i : I_sep, ENNReal.ofReal ((rB i.val) ^ (N - 1))
        ≤ ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) * ((hausdorffEuc (N - 1)).restrict (E \ M.K)) Set.univ := hstep
      _ = ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
          rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (ne_of_lt hE_diff_fin), hEK_eq,
              ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- Tonelli + Markov on Ioo (a * r₀) (b * r₀)
  let Aint : ι → Set ℝ := fun i => Ioo (dist (xB i) x₀ - K_rad * rB i) (dist (xB i) x₀ + K_rad * rB i)
  let G : ℝ → ℝ≥0∞ := fun t => ∑' i : ι, (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t
  have hG_meas : Measurable G := by
    dsimp only [G]; simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s : Finset ι =>
      Finset.measurable_sum s fun i _ => measurable_const.indicator measurableSet_Ioo
  have hpowN : ∀ x : ℝ, x ^ N = x * x ^ (N - 1) := fun x => by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
  have hint_G : (∫⁻ t in Ioo (a * r₀) (b * r₀), G t) ≤
      ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
        (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
        Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
    have hton : (∫⁻ t in Ioo (a * r₀) (b * r₀), G t) =
        ∑' i : ι, ∫⁻ t in Ioo (a * r₀) (b * r₀),
          (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t :=
      lintegral_tsum fun i => (measurable_const.indicator measurableSet_Ioo).aemeasurable
    have hterm_int : ∀ i : ι,
        (∫⁻ t in Ioo (a * r₀) (b * r₀),
          (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t) ≤
        ENNReal.ofReal (2 * K_rad * (rB i) ^ N) := by
      intro i
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
      have hvol : (volume.restrict (Ioo (a * r₀) (b * r₀))) (Aint i) ≤ ENNReal.ofReal (2 * K_rad * rB i) := by
        calc (volume.restrict (Ioo (a * r₀) (b * r₀))) (Aint i)
            ≤ volume (Aint i) := Measure.restrict_apply_le _ _
          _ = ENNReal.ofReal ((dist (xB i) x₀ + K_rad * rB i) - (dist (xB i) x₀ - K_rad * rB i)) := Real.volume_Ioo
          _ = ENNReal.ofReal (2 * K_rad * rB i) := by congr 1; ring
      calc ENNReal.ofReal ((rB i) ^ (N - 1)) * (volume.restrict (Ioo (a * r₀) (b * r₀))) (Aint i)
          ≤ ENNReal.ofReal ((rB i) ^ (N - 1)) * ENNReal.ofReal (2 * K_rad * rB i) :=
            mul_le_mul_of_nonneg_left hvol zero_le
        _ = ENNReal.ofReal (2 * K_rad * (rB i) ^ N) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt (hrB i).2.2.1) _), hpowN (rB i)]; congr 1; ring
    have hsplit : ∑' i : ι, ENNReal.ofReal (2 * K_rad * (rB i) ^ N) =
        (∑' i : I_flat, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N)) +
        (∑' i : I_sep, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N)) := by
      have hsep_eq : I_sep = I_flatᶜ := by
        ext i; simp only [mem_compl_iff]
        constructor
        · intro hi hfl; exact Set.disjoint_left.mp hdisj_I hfl hi
        · intro hnfl
          have : i ∈ I_flat ∪ I_sep := by rw [hunion_I]; trivial
          exact this.resolve_left hnfl
      rw [hsep_eq]
      exact ennreal_tsum_split I_flat (fun i => ENNReal.ofReal (2 * K_rad * (rB i) ^ N))
    have hflat_N : (∑' i : I_flat, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N)) ≤
        ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
          (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀)) * r₀ ^ N) := by
      have hterm : ∀ i : I_flat, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N) ≤
          ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
            ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
        intro i
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hpowN (rB i.val)]
        have h1 := hflat_rad i.val i.2
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hrB i.val).2.2.1) (N - 1))
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * K_rad)
        linarith
      calc (∑' i : I_flat, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N))
          ≤ ∑' i : I_flat, ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
              ENNReal.ofReal ((rB i.val) ^ (N - 1)) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
              ∑' i : I_flat, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
              ENNReal.ofReal (ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left hflat_sum zero_le
        _ = ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
              (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀)) * r₀ ^ N) := by
            rw [← ENNReal.ofReal_mul (by positivity), hpowN r₀]; congr 1; ring
    have hsep_N : (∑' i : I_sep, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N)) ≤
        ENNReal.ofReal (2 * K_rad * (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
      have hterm : ∀ i : I_sep, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N) ≤
          ENNReal.ofReal (2 * K_rad * r₀) * ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
        intro i
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hpowN (rB i.val)]
        have h1 : rB i.val ≤ r₀ := by linarith [(hrB i.val).2.2.2]
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hrB i.val).2.2.1) (N - 1))
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * K_rad)
        linarith
      calc (∑' i : I_sep, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N))
          ≤ ∑' i : I_sep, ENNReal.ofReal (2 * K_rad * r₀) * ENNReal.ofReal ((rB i.val) ^ (N - 1)) :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (2 * K_rad * r₀) * ∑' i : I_sep, ENNReal.ofReal ((rB i.val) ^ (N - 1)) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (2 * K_rad * r₀) * ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left hsep_sum zero_le
        _ = ENNReal.ofReal (2 * K_rad * (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
            rw [← ENNReal.ofReal_mul (by positivity), hpowN r₀]; congr 1; ring
    calc (∫⁻ t in Ioo (a * r₀) (b * r₀), G t)
        = ∑' i : ι, ∫⁻ t in Ioo (a * r₀) (b * r₀),
            (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t := hton
      _ ≤ ∑' i : ι, ENNReal.ofReal (2 * K_rad * (rB i) ^ N) := tsum_le_tsum hterm_int
      _ = (∑' i : I_flat, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N)) +
          (∑' i : I_sep, ENNReal.ofReal (2 * K_rad * (rB i.val) ^ N)) := hsplit
      _ ≤ ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
            (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀)) * r₀ ^ N) +
          ENNReal.ofReal (2 * K_rad * (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) :=
          add_le_add hflat_N hsep_N
      _ = ENNReal.ofReal (2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
            (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
            Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  let Bval : ℝ := C_int * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)
  have hBval_nn : 0 ≤ Bval := by dsimp only [Bval]; positivity
  let Ξ : Set ℝ := { ρ ∈ Ioo (a * r₀) (b * r₀) | G ρ ≤ ENNReal.ofReal Bval }
  have hΞ_meas : MeasurableSet Ξ := measurableSet_Ioo.inter (measurableSet_le hG_meas measurable_const)
  have hΞ_sub : Ξ ⊆ Ioo (a * r₀) (b * r₀) := fun _ h => h.1
  have hΞ_compl : volume (Ioo (a * r₀) (b * r₀) \ Ξ) ≤ ENNReal.ofReal ((b - a) * r₀ / 2) := by
    have hcomp_eq : Ioo (a * r₀) (b * r₀) \ Ξ = { ρ ∈ Ioo (a * r₀) (b * r₀) | ENNReal.ofReal Bval < G ρ } := by
      ext ρ; simp only [Ξ, Set.mem_sdiff, mem_ofPred_eq, not_and_or, not_le]; tauto
    have hC1 : (4 * K_rad / (b - a)) * (2 * Mstop * τ⁻¹ * ext.C_Ahlf) ≤ C_int :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (le_max_right _ _)
    have hC2 : (4 * K_rad / (b - a)) * (Mstop ^ (N - 1) * τ₁⁻¹) ≤ C_int :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (le_max_right _ _)
    have hint_le_B : (∫⁻ t in Ioo (a * r₀) (b * r₀), G t) ≤ ENNReal.ofReal (((b - a) * r₀ / 2) * Bval) := by
      refine le_trans hint_G (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [Bval]; rw [hpowN r₀]
      have hC1' : 2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf) ≤ ((b - a) / 2) * C_int := by
        have := mul_le_mul_of_nonneg_left hC1 (by positivity : (0 : ℝ) ≤ (b - a) / 2)
        have hl : (b - a) / 2 * (4 * K_rad / (b - a) * (2 * Mstop * τ⁻¹ * ext.C_Ahlf)) =
            2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf) := by field_simp [ne_of_gt hba_pos]; ring
        linarith
      have hC2' : 2 * K_rad * (Mstop ^ (N - 1) * τ₁⁻¹) ≤ ((b - a) / 2) * C_int := by
        have := mul_le_mul_of_nonneg_left hC2 (by positivity : (0 : ℝ) ≤ (b - a) / 2)
        have hl : (b - a) / 2 * (4 * K_rad / (b - a) * (Mstop ^ (N - 1) * τ₁⁻¹)) =
            2 * K_rad * (Mstop ^ (N - 1) * τ₁⁻¹) := by field_simp [ne_of_gt hba_pos]; ring
        linarith
      have h1 : 2 * K_rad * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
          (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
          Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) ≤
          ((b - a) / 2) * C_int * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) := by
        nlinarith [mul_nonneg hβ_nn hm_nn]
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r₀ * r₀ ^ (N - 1))
      linarith
    by_cases hB0 : Bval = 0
    · rw [hB0, mul_zero, ENNReal.ofReal_zero] at hint_le_B
      have hG0 : (∫⁻ t in Ioo (a * r₀) (b * r₀), G t) = 0 := le_antisymm hint_le_B zero_le
      have hae0 : ∀ᵐ ρ ∂(volume.restrict (Ioo (a * r₀) (b * r₀))), G ρ = 0 :=
        (lintegral_eq_zero_iff hG_meas).mp hG0
      have hnull : (volume.restrict (Ioo (a * r₀) (b * r₀))) { ρ | G ρ ≠ 0 } = 0 := ae_iff.mp hae0
      rw [hcomp_eq, hB0, ENNReal.ofReal_zero]
      have hvol0 : volume { ρ ∈ Ioo (a * r₀) (b * r₀) | 0 < G ρ } = 0 := by
        have h1 : { ρ ∈ Ioo (a * r₀) (b * r₀) | 0 < G ρ } = { ρ | 0 < G ρ } ∩ Ioo (a * r₀) (b * r₀) := by
          ext ρ; simp [and_comm]
        rw [h1, ← Measure.restrict_apply (measurableSet_lt measurable_const hG_meas)]
        exact measure_mono_null (fun ρ h => ne_of_gt h) hnull
      rw [hvol0]; exact zero_le
    · have hB_pos : 0 < Bval := lt_of_le_of_ne hBval_nn (Ne.symm hB0)
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioo (a * r₀) (b * r₀)))
        hG_meas.aemeasurable (ENNReal.ofReal Bval)
      have hle_set : volume (Ioo (a * r₀) (b * r₀) \ Ξ) ≤
          (volume.restrict (Ioo (a * r₀) (b * r₀))) { ρ | ENNReal.ofReal Bval ≤ G ρ } := by
        rw [hcomp_eq, Measure.restrict_apply (measurableSet_le measurable_const hG_meas)]
        exact measure_mono fun ρ ⟨h1, h2⟩ => ⟨le_of_lt h2, h1⟩
      have hmul_le : ENNReal.ofReal Bval * volume (Ioo (a * r₀) (b * r₀) \ Ξ) ≤
          ENNReal.ofReal Bval * ENNReal.ofReal ((b - a) * r₀ / 2) := by
        calc ENNReal.ofReal Bval * volume (Ioo (a * r₀) (b * r₀) \ Ξ)
            ≤ ENNReal.ofReal Bval *
                (volume.restrict (Ioo (a * r₀) (b * r₀))) { ρ | ENNReal.ofReal Bval ≤ G ρ } :=
              mul_le_mul_of_nonneg_left hle_set zero_le
          _ ≤ ∫⁻ t in Ioo (a * r₀) (b * r₀), G t := hmarkov
          _ ≤ ENNReal.ofReal (((b - a) * r₀ / 2) * Bval) := hint_le_B
          _ = ENNReal.ofReal Bval * ENNReal.ofReal ((b - a) * r₀ / 2) := by
              rw [mul_comm, ENNReal.ofReal_mul (le_of_lt hB_pos)]
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hB_pos).ne' ENNReal.ofReal_ne_top).mp hmul_le
  refine ⟨Ξ, hΞ_meas, hΞ_sub, hΞ_compl, ?_⟩
  intro ρ hρ Iρ Γρ
  have hsum_bd : (∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1))) ≤ ENNReal.ofReal Bval := by
    have hIρ_sub : ∀ i : ι, i ∈ Iρ → ρ ∈ Aint i := by
      intro i ⟨y, hyB, hyS⟩
      have hdy : dist y x₀ = ρ := Metric.mem_sphere.mp hyS
      have hdi : dist y (xB i) < K_rad * rB i := Metric.mem_ball.mp hyB
      refine ⟨?_, ?_⟩
      · have := dist_triangle (xB i) y x₀; rw [dist_comm (xB i) y] at this; linarith
      · have := dist_triangle y (xB i) x₀; linarith
    calc (∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1)))
        = ∑' i : Iρ, (Aint i.val).indicator (fun _ => ENNReal.ofReal ((rB i.val) ^ (N - 1))) ρ := by
          refine tsum_congr fun i => (Set.indicator_of_mem (hIρ_sub i.val i.2) (fun _ => ENNReal.ofReal ((rB i.val) ^ (N - 1)))).symm
      _ = ∑' i : ι, Iρ.indicator (fun j => (Aint j).indicator (fun _ => ENNReal.ofReal ((rB j) ^ (N - 1))) ρ) i :=
          tsum_subtype Iρ (fun j => (Aint j).indicator (fun _ => ENNReal.ofReal ((rB j) ^ (N - 1))) ρ)
      _ ≤ ∑' i : ι, (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) ρ :=
          tsum_le_tsum fun i => by by_cases h : i ∈ Iρ <;> simp [h]
      _ ≤ ENNReal.ofReal Bval := hρ.2
  have hcl_sub : closure Γρ \ Γρ ⊆ Metric.sphere x₀ ρ ∩ M.K := by
    intro z ⟨hz_cl, hz_not⟩
    have hnear : ∀ ε : ℝ, 0 < ε → ∃ i ∈ Iρ, dist z (xB i) < ε ∧ rB i < ε := by
      intro ε hε
      let δr := min (ε / (2 * K_rad + 2)) (r₀ / 200)
      have hδr_pos : 0 < δr := lt_min (by positivity) (by positivity)
      let Big : Set Iρ := { i : Iρ | δr ≤ rB i.val }
      have hBig_fin : Big.Finite := by
        by_contra hinf
        let Mnat : ℕ := Nat.floor (Bval / δr ^ (N - 1)) + 1
        obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf Mnat
        have hF_gt : Bval < (F.card : ℝ) * δr ^ (N - 1) := by
          rw [hF_card]
          have h1 : Bval / δr ^ (N - 1) < (Mnat : ℝ) := by dsimp only [Mnat]; push_cast; exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ (pow_pos hδr_pos (N - 1))).mp h1; linarith
        have hsum_F : ENNReal.ofReal ((F.card : ℝ) * δr ^ (N - 1)) ≤ ∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
          calc ENNReal.ofReal ((F.card : ℝ) * δr ^ (N - 1))
              = ∑ _i ∈ F, ENNReal.ofReal (δr ^ (N - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ ∑ i ∈ F, ENNReal.ofReal ((rB i.val) ^ (N - 1)) :=
                Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_of_lt hδr_pos) (hF_sub hi) _)
            _ ≤ ∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := sum_le_tsum F
        have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans hsum_F hsum_bd)
        rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hBval_nn] at hreal
        linarith
      let Γbig : Set (Euc N) := ⋃ i ∈ Big, Metric.sphere (xB i.val) (K_rad * rB i.val)
      have hΓbig_cl : IsClosed Γbig := hBig_fin.isClosed_biUnion fun i _ => isClosed_sphere
      have hz_not_big : z ∉ Γbig := fun hz => by
        obtain ⟨i, _, hzi⟩ := mem_iUnion₂.mp hz
        exact hz_not (mem_iUnion₂.mpr ⟨i.val, i.2, hzi⟩)
      obtain ⟨s, hs_pos, hBs⟩ := Metric.isOpen_iff.mp hΓbig_cl.isOpen_compl z hz_not_big
      let s' := min s (ε / 2)
      have hs'_pos : 0 < s' := lt_min hs_pos (by positivity)
      obtain ⟨y, hyΓ, hyB⟩ := Metric.mem_closure_iff.mp hz_cl s' hs'_pos
      obtain ⟨i, hi_Iρ, hyS⟩ := mem_iUnion₂.mp hyΓ
      have hi_small : rB i < δr := by
        by_contra hge; push Not at hge
        have hy_big : y ∈ Γbig := mem_iUnion₂.mpr ⟨⟨i, hi_Iρ⟩, hge, hyS⟩
        have hy_s : y ∈ Metric.ball z s := by
          rw [Metric.mem_ball, dist_comm]; exact lt_of_lt_of_le hyB (min_le_left _ _)
        exact hBs hy_s hy_big
      have hδr_le : δr ≤ ε / (2 * K_rad + 2) := min_le_left _ _
      have hs'_le : s' ≤ ε / 2 := min_le_right _ _
      have hK_mul : K_rad * rB i < ε / 2 := by
        have h1 : rB i < ε / (2 * K_rad + 2) := lt_of_lt_of_le hi_small hδr_le
        have h2 : K_rad * (ε / (2 * K_rad + 2)) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        nlinarith
      refine ⟨i, hi_Iρ, ?_, by nlinarith⟩
      have hdy : dist y (xB i) = K_rad * rB i := Metric.mem_sphere.mp hyS
      linarith [dist_triangle z y (xB i)]
    have hz_sph : z ∈ Metric.sphere x₀ ρ := by
      rw [← isClosed_sphere.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨i, ⟨w, hwB, hwS⟩, hzx, hri⟩ := hnear (ε / (K_rad + 2)) (by positivity)
      refine ⟨w, hwS, ?_⟩
      have hdw : dist w (xB i) < K_rad * rB i := Metric.mem_ball.mp hwB
      have hmul : (K_rad + 1) * (ε / (K_rad + 2)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      have h1 : dist z (xB i) + dist (xB i) w < (K_rad + 1) * (ε / (K_rad + 2)) := by
        rw [dist_comm (xB i) w]; nlinarith
      linarith [dist_triangle z (xB i) w]
    refine ⟨hz_sph, ?_⟩
    obtain ⟨_, FK, hFK_cl, hKF⟩ := M.hK_closed
    have hz_FK : z ∈ FK := by
      rw [← hFK_cl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨i, _, hzx, _⟩ := hnear ε hε
      exact ⟨xB i, (hKF ▸ (hrB i).1.1).1, hzx⟩
    have hz_B : z ∈ Metric.ball x₀ r₀ := by
      rw [Metric.mem_ball, Metric.mem_sphere.mp hz_sph]
      have hρ_lt : ρ < b * r₀ := hρ.1.2
      nlinarith
    exact hKF.symm ▸ ⟨hz_FK, hB hz_B⟩
  exact ⟨hsum_bd, hcl_sub⟩

/-! ### Proposition 8.1 (`prop:defect`) -/

/-- `L = f '' E` is relatively closed in `B(x₀, r₀)` when `E` is relatively closed in `B(x₀, r₀)`
and `f` is a deformation competitor of `E` in `B(x₀, r)` (`0 < r ≤ r₀ / 2`). -/
private lemma isRelClosedIn_deform {N : ℕ} {E : Set (Euc N)} {x₀ : Euc N} {r₀ r : ℝ}
    (hr : 0 < r) (hr_le : r ≤ r₀ / 2) (hE_cl : IsRelClosedIn E (Metric.ball x₀ r₀))
    {f : Euc N → Euc N} {K_lip : ℝ≥0}
    (hf_lip : LipschitzWith K_lip f)
    (hf_supp : closure { y : Euc N | f y ≠ y } ⊆ Metric.ball x₀ r)
    (hf_in : ∀ y ∈ E ∩ Metric.ball x₀ r, f y ∈ Metric.ball x₀ r) :
    IsRelClosedIn (f '' E) (Metric.ball x₀ r₀) ∧
    (f '' E) \ Metric.ball x₀ r = E \ Metric.ball x₀ r := by
  obtain ⟨hE_sub, FE, hFE_cl, hEF⟩ := hE_cl
  have hD_sub : Metric.ball x₀ r ⊆ Metric.ball x₀ r₀ := Metric.ball_subset_ball (by linarith)
  have hf_id_out : ∀ y, y ∉ Metric.ball x₀ r → f y = y := fun y hy => by
    by_contra hne; exact hy (hf_supp (subset_closure hne))
  have hKsupp_cpct : IsCompact (closure { y : Euc N | f y ≠ y }) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
      (hf_supp.trans Metric.ball_subset_closedBall)
  have hEK_cpct : IsCompact (E ∩ closure { y : Euc N | f y ≠ y }) := by
    have heq : E ∩ closure { y : Euc N | f y ≠ y } = FE ∩ closure { y : Euc N | f y ≠ y } := by
      ext y; simp only [mem_inter_iff, hEF]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hD_sub (hf_supp h3)⟩, h3⟩⟩
    rw [heq]
    exact hKsupp_cpct.of_isClosed_subset (hFE_cl.inter isClosed_closure) inter_subset_right
  have himg_cl : IsClosed (f '' (E ∩ closure { y : Euc N | f y ≠ y })) :=
    (hEK_cpct.image hf_lip.continuous).isClosed
  have hfix_cl : IsClosed { y : Euc N | f y = y } :=
    isClosed_eq hf_lip.continuous continuous_id
  let FL : Set (Euc N) := f '' (E ∩ closure { y : Euc N | f y ≠ y }) ∪ (FE ∩ { y : Euc N | f y = y })
  have hFL_cl : IsClosed FL := himg_cl.union (hFE_cl.inter hfix_cl)
  have hL_sub : f '' E ⊆ Metric.ball x₀ r₀ := by
    rintro _ ⟨y, hyE, rfl⟩
    by_cases hyD : y ∈ Metric.ball x₀ r
    · exact hD_sub (hf_in y ⟨hyE, hyD⟩)
    · rw [hf_id_out y hyD]; exact hE_sub hyE
  have hL_eq : f '' E = FL ∩ Metric.ball x₀ r₀ := by
    ext z; simp only [FL, mem_inter_iff, mem_union]
    constructor
    · intro hz
      refine ⟨?_, hL_sub hz⟩
      rcases hz with ⟨y, hyE, rfl⟩
      by_cases hyK : y ∈ closure { w : Euc N | f w ≠ w }
      · exact Or.inl ⟨y, ⟨hyE, hyK⟩, rfl⟩
      · have hfy : f y = y := by by_contra hne; exact hyK (subset_closure hne)
        rw [hfy]; exact Or.inr ⟨(hEF ▸ hyE).1, hfy⟩
    · rintro ⟨(⟨y, ⟨hyE, _⟩, rfl⟩ | ⟨hzFE, hfz⟩), hzB⟩
      · exact ⟨y, hyE, rfl⟩
      · exact ⟨z, hEF.symm ▸ ⟨hzFE, hzB⟩, hfz⟩
  have hdiff : (f '' E) \ Metric.ball x₀ r = E \ Metric.ball x₀ r := by
    ext z; simp only [Set.mem_sdiff, mem_image]
    constructor
    · rintro ⟨⟨y, hyE, rfl⟩, hnotD⟩
      have hy_notD : y ∉ Metric.ball x₀ r := fun hyD => hnotD (hf_in y ⟨hyE, hyD⟩)
      rw [hf_id_out y hy_notD] at hnotD ⊢
      exact ⟨hyE, hnotD⟩
    · rintro ⟨hzE, hz_notD⟩
      exact ⟨⟨z, hzE, hf_id_out z hz_notD⟩, hz_notD⟩
  exact ⟨⟨hL_sub, FL, hFL_cl, hL_eq⟩, hdiff⟩

set_option maxHeartbeats 1200000 in
/-- **Proposition 8.1 (`prop:defect`)**: Minimality defect of a minimal separating extension `E`
in `B(x₀, κ₀ r₀)` against every deformation competitor `L` in `B(x₀, κ₀ r₀)`. -/
theorem prop_8_1_defect {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ (C_def eps_flat : ℝ), 1 ≤ C_def ∧ 0 < eps_flat ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ) (E L : Set (Euc N)),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        h.val r₀ ≤ ext.eps_Ahlf → betaK M.K x₀ r₀ ≤ eps_flat →
        IsMinSepExt M.K E x₀ r₀ →
        IsDeformationCompetitor E L x₀ (kappaZero * r₀) →
        hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ (kappaZero * r₀)) ≤
          hausdorffEuc (N - 1) (L ∩ Metric.ball x₀ (kappaZero * r₀)) +
            ENNReal.ofReal (C_def *
              (omegaU M.u M.K Ω x₀ r₀ +
               betaK M.K x₀ r₀ * badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
               etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
  obtain ⟨_, C_ext, _, hC_ext, hExtAhlf⟩ := lemma_3_2_ext_ahlfors hN ext
  obtain ⟨C₀, hC₀, hGoodRho⟩ := lemma_7_3_good_radii hN ext
  have hκ_pos : 0 < kappaZero := by unfold kappaZero; positivity
  have h2κ_le : 2 * kappaZero ≤ 3 / 4 := by unfold kappaZero; norm_num
  obtain ⟨C_s, hC_s, hGoodS⟩ := good_radii_interval hN ext kappaZero (2 * kappaZero) 30
    hκ_pos (by linarith) h2κ_le (by norm_num)
  let eps_flat : ℝ := barEpsFlat hN ext / 2
  have heps_pos : 0 < eps_flat := by dsimp only [eps_flat]; linarith [barEpsFlat_pos hN ext]
  have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
  have hσ_pos : 0 < unitSphereArea N := unitSphereArea_pos hN
  let C_wall : ℝ := unitSphereArea N * ((10 : ℝ) ^ (N - 1) * C₀ + (30 : ℝ) ^ (N - 1) * C_s)
  let C_def : ℝ := max (max 1 (C_ext / eps_flat))
    (max (CE.C₀ * (1 + ext.C_LL_ext)) (C_wall + 1))
  have hC_def_ge1 : 1 ≤ C_def := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨C_def, eps_flat, hC_def_ge1, heps_pos, ?_⟩
  intro Ω h M x₀ r₀ E L hr₀ hx₀ hB hh hβ_le hE hL_def
  set τ := stopTau hN ext
  set τ₁ := stopTau1 hN ext
  set Mstop := stopM hN ext
  have hβ_nn : 0 ≤ betaK M.K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hη_nn : 0 ≤ etaK M.K x₀ r₀ := etaK_nonneg hr₀
  have hω_nn : 0 ≤ omegaU M.u M.K Ω x₀ r₀ := omegaU_nonneg hr₀
  have hm_nn : 0 ≤ badMass M.K E τ τ₁ Mstop x₀ r₀ := badMass_nonneg hr₀
  have hh_nn : 0 ≤ h.val r₀ := h.nonneg r₀ hr₀
  have hbar_le_half : barEpsFlat hN ext ≤ 1 / 2 := by
    have h1 : barEpsFlat hN ext ≤ τ / (400 * Mstop) := min_le_left _ _
    have h2 : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
    have h3 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have h4 : τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 := by
      calc τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / (400 * Mstop) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h5 : (10 : ℝ) ^ (-10 : ℤ) / 400 ≤ 1 / 2 := by norm_num
    linarith
  have hβ_half : betaK M.K x₀ r₀ ≤ 1 / 2 := by dsimp only [eps_flat] at hβ_le; linarith
  -- Case 1: etaK > eps_flat (trivial from upper Ahlfors regularity of E!)
  by_cases hη_big : eps_flat < etaK M.K x₀ r₀
  · obtain ⟨_, _, _, _, hKE, _, _, _⟩ := hE.1
    have hx₀E : x₀ ∈ E := hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩
    have hE_up := (hExtAhlf M x₀ r₀ E hr₀ hx₀ hB hβ_half hh hE).2 x₀ hx₀E r₀ hr₀ subset_rfl |>.2
    have hκ1 : kappaZero ≤ 1 := by unfold kappaZero; norm_num
    have hsub : E ∩ Metric.ball x₀ (kappaZero * r₀) ⊆ E ∩ Metric.ball x₀ r₀ :=
      inter_subset_inter_right E (Metric.ball_subset_ball (by nlinarith))
    refine le_trans (measure_mono hsub) (le_trans hE_up (le_trans ?_ le_add_self))
    refine ENNReal.ofReal_le_ofReal ?_
    have hC_ge : C_ext / eps_flat ≤ C_def := le_trans (le_max_right _ _) (le_max_left _ _)
    have h1 : C_ext ≤ C_def * eps_flat := (div_le_iff₀ heps_pos).mp hC_ge
    have h2 : C_ext ≤ C_def * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
        etaK M.K x₀ r₀ + h.val r₀) := by
      have : eps_flat ≤ omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀ := by nlinarith [mul_nonneg hβ_nn hm_nn]
      nlinarith
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (le_of_lt hr₀) _)
  -- Case 2: etaK ≤ eps_flat, so betaK + etaK ≤ barEpsFlat
  push Not at hη_big
  have hflat : betaK M.K x₀ r₀ + etaK M.K x₀ r₀ ≤ barEpsFlat hN ext := by
    dsimp only [eps_flat] at hβ_le hη_big; linarith
  -- If H^{N-1}(L ∩ B(x₀, κ₀ r₀)) = ⊤, the inequality is trivial
  by_cases hL_top : hausdorffEuc (N - 1) (L ∩ Metric.ball x₀ (kappaZero * r₀)) = ⊤
  · rw [hL_top, top_add]; exact le_top
  -- Unpack E and L
  obtain ⟨ν₀, hν₀, hEν₀⟩ := hE.1
  have hE_cl : IsRelClosedIn E (Metric.ball x₀ r₀) := hEν₀.1
  have hKE : M.K ∩ Metric.ball x₀ r₀ ⊆ E := hEν₀.2.2.1
  have hE_sep : SeparatesWith E x₀ r₀ ν₀ := hEν₀.2.2.2.2.1
  have hE_diff_fin : hausdorffEuc (N - 1) (E \ M.K) < ⊤ := hEν₀.2.2.2.2.2
  have hx₀E : x₀ ∈ E := hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩
  have hK_fin : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₀) < ⊤ :=
    lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  have hE_fin : hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀) < ⊤ := by
    have hsub : E ∩ Metric.ball x₀ r₀ ⊆ (M.K ∩ Metric.ball x₀ r₀) ∪ (E \ M.K) := fun y ⟨hyE, hyB⟩ => by
      by_cases hyK : y ∈ M.K; exact Or.inl ⟨hyK, hyB⟩; exact Or.inr ⟨hyE, hyK⟩
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hK_fin, hE_diff_fin⟩)
  obtain ⟨f, K_lip, hf_lip, hf_supp, hf_in, rfl⟩ := hL_def
  set D : Set (Euc N) := Metric.ball x₀ (kappaZero * r₀)
  have hL_props := isRelClosedIn_deform (mul_pos hκ_pos hr₀) (by rw [kappaZero_eq]; nlinarith)
    hE_cl hf_lip hf_supp hf_in
  have hL_cl : IsRelClosedIn (f '' E) (Metric.ball x₀ r₀) := hL_props.1
  have hL_diffD : (f '' E) \ D = E \ D := hL_props.2
  -- Apply Lemma 7.2 to K_loc := M.K ∩ B(x₀, r₀) and E
  have hK_loc_cl := isRelClosedIn_inter_ball M.hK_closed hB
  have hK_loc_cor := isCoral_inter_ball (x := x₀) (r := r₀) M.hK_coral
  have hK_loc_fin : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x₀ r₀) ∩ Metric.ball x₀ r₀) < ⊤ := by
    rwa [inter_assoc, inter_self]
  have hflat_loc : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ + etaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ ≤
      barEpsFlat hN ext := by
    rwa [betaK_eq_inter_ball M.K x₀ r₀ subset_rfl, etaK_eq_inter_ball M.K x₀ r₀ subset_rfl]
  have hE_loc : IsMinSepExt (M.K ∩ Metric.ball x₀ r₀) E x₀ r₀ :=
    (isMinSepExt_inter_ball subset_rfl).mpr hE
  obtain ⟨_, ι, hι_cnt, xB, rB, I_flat, I_sep, δ,
    hrB_loc, hpair, hunion_bad_loc, _, hdisj_I, hunion_I, hflat_I_loc, hsep_I_loc,
    _, hδ_bd, hδ_ball, hδ_geom⟩ :=
    lemma_7_2_geom_fn hN ext hr₀ hK_loc_cl hK_loc_cor ⟨hx₀, Metric.mem_ball_self hr₀⟩
      hK_loc_fin hflat_loc hE_loc
  -- Translate stoppingRadius / badRegion from K_loc to M.K
  have hσ_eq : ∀ y ∈ Metric.ball x₀ (9 * r₀ / 10),
      stoppingRadius (M.K ∩ Metric.ball x₀ r₀) E τ τ₁ r₀ y = stoppingRadius M.K E τ τ₁ r₀ y := by
    intro y hyB
    have hgood_eq : ∀ t, 0 < t → t ≤ r₀ / 10 →
        (IsGoodBall (M.K ∩ Metric.ball x₀ r₀) E τ τ₁ y t ↔ IsGoodBall M.K E τ τ₁ y t) := by
      intro t ht ht_le
      have hBt : Metric.ball y t ⊆ Metric.ball x₀ r₀ := fun z hz => by
        rw [Metric.mem_ball] at hz hyB ⊢; linarith [dist_triangle z y x₀]
      have hdiff_eq : (E ∩ Metric.ball y t) \ (M.K ∩ Metric.ball x₀ r₀) = (E ∩ Metric.ball y t) \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBt h2⟩⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
      unfold IsGoodBall
      rw [betaK_eq_inter_ball M.K y t hBt, hdiff_eq]
    unfold stoppingRadius
    congr 1; congr 1; ext s; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood_eq t (lt_of_lt_of_le h1 hst) ht).mp (h3 t hst ht)⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood_eq t (lt_of_lt_of_le h1 hst) ht).mpr (h3 t hst ht)⟩⟩
  have hbad_eq : badRegion (M.K ∩ Metric.ball x₀ r₀) E τ τ₁ Mstop x₀ r₀ =
      badRegion M.K E τ τ₁ Mstop x₀ r₀ := by
    unfold badRegion
    ext z; simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hzB, y, ⟨⟨hyK, _⟩, hy9⟩, hσ, hzy⟩
      rw [hσ_eq y hy9] at hσ hzy
      exact ⟨hzB, y, ⟨hyK, hy9⟩, hσ, hzy⟩
    · rintro ⟨hzB, y, ⟨hyK, hy9⟩, hσ, hzy⟩
      have hyB : y ∈ Metric.ball x₀ r₀ := Metric.ball_subset_ball (by linarith) hy9
      exact ⟨hzB, y, ⟨⟨hyK, hyB⟩, hy9⟩, by rwa [hσ_eq y hy9], by rwa [hσ_eq y hy9]⟩
  have hrB : ∀ i, xB i ∈ M.K ∩ Metric.ball x₀ (9 * r₀ / 10) ∧
      rB i = Mstop * stoppingRadius M.K E τ τ₁ r₀ (xB i) ∧ 0 < rB i ∧ rB i ≤ r₀ / 200 := fun i => by
    have hi := hrB_loc i
    exact ⟨⟨hi.1.1.1, hi.1.2⟩, by rw [← hσ_eq (xB i) hi.1.2]; exact hi.2.1, hi.2.2.1, hi.2.2.2⟩
  have hunion_bad : (⋃ i, Metric.ball (xB i) (rB i)) ⊆ badRegion M.K E τ τ₁ Mstop x₀ r₀ := by
    rwa [← hbad_eq]
  have hflat_I : ∀ i ∈ I_flat, τ ≤ betaK M.K (xB i) (stoppingRadius M.K E τ τ₁ r₀ (xB i)) := fun i hi => by
    have h1 := hflat_I_loc i hi
    rw [hσ_eq (xB i) (hrB i).1.2] at h1
    have hBσ : Metric.ball (xB i) (stoppingRadius M.K E τ τ₁ r₀ (xB i)) ⊆ Metric.ball x₀ r₀ := fun z hz => by
      have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
      have hσle : stoppingRadius M.K E τ τ₁ r₀ (xB i) ≤ r₀ / 200 := by nlinarith [(hrB i).2.1, (hrB i).2.2.2]
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (xB i) x₀, Metric.mem_ball.mp (hrB i).1.2]
    rwa [betaK_eq_inter_ball M.K _ _ hBσ] at h1
  have hsep_I : ∀ i ∈ I_sep,
      let σi := stoppingRadius M.K E τ τ₁ r₀ (xB i)
      τ₁ ≤ σi ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) σi) \ M.K)).toReal := fun i hi => by
    have h1 := hsep_I_loc i hi
    dsimp only at h1 ⊢
    rw [hσ_eq (xB i) (hrB i).1.2] at h1
    have hBσ : Metric.ball (xB i) (stoppingRadius M.K E τ τ₁ r₀ (xB i)) ⊆ Metric.ball x₀ r₀ := fun z hz => by
      have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
      have hσle : stoppingRadius M.K E τ τ₁ r₀ (xB i) ≤ r₀ / 200 := by nlinarith [(hrB i).2.1, (hrB i).2.2.2]
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (xB i) x₀, Metric.mem_ball.mp (hrB i).1.2]
    have hdiff_eq : (E ∩ Metric.ball (xB i) (stoppingRadius M.K E τ τ₁ r₀ (xB i))) \ (M.K ∩ Metric.ball x₀ r₀) =
        (E ∩ Metric.ball (xB i) (stoppingRadius M.K E τ τ₁ r₀ (xB i))) \ M.K := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBσ h2⟩⟩
      · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
    rwa [hdiff_eq] at h1
  -- Pick good outer radius ρ ∈ [r₀/2, 3r₀/4] via Lemma 7.3
  obtain ⟨Ξρ, _, hΞρ_sub, hΞρ_compl, hΞρ_prop⟩ :=
    hGoodRho M x₀ r₀ E hr₀ hx₀ hB hh hflat hE ι xB rB I_flat I_sep δ
      hrB hpair hunion_bad hdisj_I hunion_I hflat_I hsep_I hδ_ball
  have hΞρ_ne : Ξρ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.sdiff_empty, Real.volume_Icc] at hΞρ_compl
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΞρ_compl
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hreal
    linarith
  obtain ⟨ρ, hρ_mem⟩ := hΞρ_ne
  have hρ_lo : r₀ / 2 ≤ ρ := (hΞρ_sub hρ_mem).1
  have hρ_hi : ρ ≤ 3 * r₀ / 4 := (hΞρ_sub hρ_mem).2
  obtain ⟨hIρ_sum, hwall_sub, hΓρ_cl⟩ := hΞρ_prop ρ hρ_mem
  set Iρ : Set ι := { i | (Metric.ball (xB i) (10 * rB i) ∩ Metric.sphere x₀ ρ).Nonempty }
  set Γρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.sphere (xB i) (10 * rB i)
  set Bρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.ball (xB i) (10 * rB i)
  -- Pick good inner radius s ∈ (κ₀ r₀, 2 κ₀ r₀) via good_radii_interval
  obtain ⟨Ξs, _, hΞs_sub, hΞs_compl, hΞs_prop⟩ :=
    hGoodS M x₀ r₀ E hr₀ hx₀ hB hh hflat hE ι xB rB I_flat I_sep
      hrB hpair hunion_bad hdisj_I hunion_I hflat_I hsep_I
  have hΞs_ne : Ξs.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.sdiff_empty, Real.volume_Ioo] at hΞs_compl
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΞs_compl
    rw [ENNReal.toReal_ofReal (by nlinarith), ENNReal.toReal_ofReal (by nlinarith)] at hreal
    nlinarith
  obtain ⟨s, hs_mem⟩ := hΞs_ne
  have hs_lo : kappaZero * r₀ < s := (hΞs_sub hs_mem).1
  have hs_hi : s < 2 * kappaZero * r₀ := (hΞs_sub hs_mem).2
  obtain ⟨hIs_sum, hΓs_cl⟩ := hΞs_prop s hs_mem
  set Is30 : Set ι := { i | (Metric.ball (xB i) (30 * rB i) ∩ Metric.sphere x₀ s).Nonempty }
  set Γs30 : Set (Euc N) := ⋃ i ∈ Is30, Metric.sphere (xB i) (30 * rB i)
  set Bs30 : Set (Euc N) := ⋃ i ∈ Is30, Metric.ball (xB i) (30 * rB i)
  -- Check Bρ ∪ Γρ ∪ Bs30 ∪ Γs30 ⊆ B(x₀, 9 r₀ / 10)
  have hBρ_sub9 : ∀ i ∈ Iρ, Metric.closedBall (xB i) (10 * rB i) ⊆ Metric.ball x₀ (9 * r₀ / 10) := by
    intro i ⟨w, hwB, hwS⟩ z hz
    rw [Metric.mem_ball] at hwB ⊢
    have hdw : dist w x₀ = ρ := Metric.mem_sphere.mp hwS
    have hdz : dist z (xB i) ≤ 10 * rB i := Metric.mem_closedBall.mp hz
    have hri : rB i ≤ r₀ / 200 := (hrB i).2.2.2
    have h1 := dist_triangle z (xB i) w
    have h2 := dist_triangle z w x₀
    rw [dist_comm (xB i) w] at h1
    linarith
  have hBs_sub9 : ∀ i ∈ Is30, Metric.closedBall (xB i) (30 * rB i) ⊆ Metric.ball x₀ (9 * r₀ / 10) := by
    intro i ⟨w, hwB, hwS⟩ z hz
    rw [Metric.mem_ball] at hwB ⊢
    have hdw : dist w x₀ = s := Metric.mem_sphere.mp hwS
    have hdz : dist z (xB i) ≤ 30 * rB i := Metric.mem_closedBall.mp hz
    have hri : rB i ≤ r₀ / 200 := (hrB i).2.2.2
    have h1 := dist_triangle z (xB i) w
    have h2 := dist_triangle z w x₀
    rw [dist_comm (xB i) w] at h1
    have h2κ : 2 * kappaZero * r₀ ≤ r₀ / 10 := by rw [kappaZero_eq]; nlinarith
    linarith
  -- Enlarged geometric function δ₁(x) = max (r₀ / 4 - ‖x - x₀‖) (δ x)
  let δ₁ : Euc N → ℝ := fun x => max (r₀ / 4 - ‖x - x₀‖) (δ x)
  have hδ₁_lip : LipschitzWith 1 δ₁ := by
    have h1 : LipschitzWith 1 (fun x : Euc N => r₀ / 4 - ‖x - x₀‖) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have heq : (r₀ / 4 - ‖a - x₀‖) - (r₀ / 4 - ‖b - x₀‖) = ‖b - x₀‖ - ‖a - x₀‖ := by ring
      rw [heq]
      have htri : |‖b - x₀‖ - ‖a - x₀‖| ≤ ‖(b - x₀) - (a - x₀)‖ := abs_norm_sub_norm_le (b - x₀) (a - x₀)
      have hsub : (b - x₀) - (a - x₀) = b - a := by abel
      rw [hsub] at htri
      rw [dist_eq_norm, norm_sub_rev a b]; exact htri
    exact (h1.max (hδ_geom ρ hρ_lo hρ_hi).1).weaken (by simp)
  have hδ₁_geom : IsGeometricFunction E x₀ r₀ ρ (32 * τ) δ₁ := by
    have horig := hδ_geom ρ hρ_lo hρ_hi
    refine ⟨hδ₁_lip, fun x hx => ?_, fun x hx r hlt hle => ?_⟩
    · refine ⟨le_trans (horig.2.1 x hx).1 (le_max_right _ _), max_le ?_ (horig.2.1 x hx).2⟩
      linarith [norm_nonneg (x - x₀)]
    · exact horig.2.2 x hx r (lt_of_le_of_lt (le_max_right _ _) hlt) hle
  -- Check 8 * betaBil E x₀ r₀ ≤ 32 * τ and 32 * τ ≤ 10^{-8}
  have h8bil : 8 * betaBil E x₀ r₀ ≤ 32 * τ := by
    have hbil_le : betaBil E x₀ r₀ ≤ 2 * betaK E x₀ r₀ :=
      lemma_6_3_bilat_sep hN hr₀ hx₀E ⟨ν₀, hE_sep⟩
    have hβE_eq : betaK E x₀ r₀ = betaK M.K x₀ r₀ := betaK_minSepExt_eq hN hr₀ hx₀ hE
    have hβ_le_τ : betaK M.K x₀ r₀ ≤ τ / (400 * Mstop) :=
      le_trans (show betaK M.K x₀ r₀ ≤ barEpsFlat hN ext by linarith) (min_le_left _ _)
    have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have hτ_pos : 0 < τ := stopTau_pos hN ext
    have hdiv : τ / (400 * Mstop) ≤ τ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h32τ_pos : 0 < 32 * τ := by linarith [stopTau_pos hN ext]
  have h32τ_le : 32 * τ ≤ (10 : ℝ) ^ (-8 : ℤ) := by
    have : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
    have hnum : (32 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ (10 : ℝ) ^ (-8 : ℤ) := by norm_num
    linarith
  have hLD := inLD_ball_of_minSepExt hN ext M hr₀ hB hh hE
  -- Apply ll23_extension_lemma twice: (1) with δ to bound B(x₀, ρ) \ (E ∪ Ωp ∪ Ωm), (2) with δ₁ for vp, vm
  have hExt0 := ext.ll23_extension_lemma E x₀ ν₀ r₀ ρ (32 * τ) δ M.u
    hr₀ hρ_lo hρ_hi h32τ_pos h32τ_le hE_cl hx₀E hE_sep h8bil (hδ_geom ρ hρ_lo hρ_hi) hLD.1
  have hExt1 := ext.ll23_extension_lemma E x₀ ν₀ r₀ ρ (32 * τ) δ₁ M.u
    hr₀ hρ_lo hρ_hi h32τ_pos h32τ_le hE_cl hx₀E hE_sep h8bil hδ₁_geom hLD.1
  set Ωp := polarCompPos E x₀ r₀ ν₀
  set Ωm := polarCompNeg E x₀ r₀ ν₀
  set W1 := geomTube E x₀ ρ δ₁
  set W10_1 := geomTube10 E x₀ ρ δ₁
  set Z1 := geomWall E x₀ ρ δ₁
  obtain ⟨vp, vm, hvp_w12, hvm_w12, hvp_eq, hvm_eq, hvp_int, hvm_int, hvpvm_bd, _⟩ := hExt1.2
  -- Key inclusion (1): B(x₀, ρ) \ (E ∪ Ωp ∪ Ωm) ⊆ ⋃ i, B(xB i, 29 * rB i)
  have hother_sub : Metric.ball x₀ ρ \ (E ∪ Ωp ∪ Ωm) ⊆ ⋃ i : ι, Metric.ball (xB i) (29 * rB i) := by
    intro z hz
    obtain ⟨x, _, hzx⟩ := mem_iUnion₂.mp (hExt0.1 hz)
    have hδ_pos : 0 < δ x := by
      have : dist z x < 2 * δ x := Metric.mem_ball.mp hzx
      linarith [dist_nonneg (x := z) (y := x)]
    obtain ⟨i, hxi, hδ_le⟩ := hδ_ball x hδ_pos
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [Metric.mem_ball] at hzx hxi ⊢
    rw [← dist_eq_norm] at hδ_le
    linarith [dist_triangle z x (xB i)]
  -- Key inclusion (2): B(x₀, s) ⊆ W1
  have hBs_sub_W1 : Metric.ball x₀ s ⊆ W1 := by
    intro z hz
    refine mem_iUnion₂.mpr ⟨x₀, ⟨hx₀E, Metric.mem_closedBall_self (by linarith)⟩, ?_⟩
    rw [Metric.mem_ball] at hz ⊢
    have hδ1_x0 : r₀ / 4 ≤ δ₁ x₀ := by
      dsimp only [δ₁]; simp
    have h2κ_lt : 2 * kappaZero * r₀ < (r₀ / 4) / 100000 := by rw [kappaZero_eq]; nlinarith
    linarith
  -- Key inclusion (3): Z1 ⊆ Bρ and W10_1 ∪ Z1 ⊆ B(x₀, 9 r₀ / 10)
  have hZ1_sub_Bρ : Z1 ⊆ Bρ := by
    refine Subset.trans ?_ hwall_sub
    intro y hy
    obtain ⟨x, hx, hy'⟩ := mem_iUnion₂.mp hy
    obtain ⟨⟨w, hwB, hwS⟩, hyB⟩ := mem_iUnion.mp hy'
    have hδ_eq : δ₁ x = δ x := by
      dsimp only [δ₁]
      refine max_eq_right ?_
      by_contra hlt; push Not at hlt
      have hx_norm : ‖x - x₀‖ < r₀ / 4 := by linarith [(hδ_bd x).1]
      have hδ1_le : δ₁ x ≤ r₀ / 4 := by
        dsimp only [δ₁]; exact max_le (by linarith [norm_nonneg (x - x₀)]) (hδ_bd x).2
      have hdw : dist w x₀ = ρ := Metric.mem_sphere.mp hwS
      have hwx : dist w x < 50 * (δ₁ x / 100000) := Metric.mem_ball.mp hwB
      have htri := dist_triangle w x x₀
      simp only [dist_eq_norm] at htri hdw hwx
      linarith
    refine mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨⟨w, ?_, hwS⟩, ?_⟩⟩
    · rwa [← hδ_eq]
    · rwa [← hδ_eq]
  have hW10_sub9 : W10_1 ∪ Z1 ⊆ Metric.ball x₀ (9 * r₀ / 10) := by
    rintro y (hy | hy)
    · obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.mp hy
      rw [Metric.mem_ball] at hyB ⊢
      have hx_le : dist x x₀ ≤ ρ := Metric.mem_closedBall.mp hx.2
      have hδ1_le : δ₁ x ≤ r₀ / 4 := (hδ₁_geom.2.1 x hx).2
      linarith [dist_triangle y x x₀]
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hZ1_sub_Bρ hy)
      exact hBρ_sub9 i hi (Metric.ball_subset_closedBall hyi)
  -- Define competitor crack G := (f '' E) ∪ Γρ ∪ Γs30
  let G : Set (Euc N) := (f '' E) ∪ Γρ ∪ Γs30
  have hG_cl : IsRelClosedIn G (Metric.ball x₀ r₀) := by
    obtain ⟨hL_sub, FL, hFL_cl, hLF⟩ := hL_cl
    have hΓρ_sub : Γρ ⊆ Metric.ball x₀ r₀ := fun y hy => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      exact Metric.ball_subset_ball (by linarith) (hBρ_sub9 i hi (Metric.sphere_subset_closedBall hyi))
    have hΓs_sub : Γs30 ⊆ Metric.ball x₀ r₀ := fun y hy => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      exact Metric.ball_subset_ball (by linarith) (hBs_sub9 i hi (Metric.sphere_subset_closedBall hyi))
    have hclΓρ_sub : closure Γρ ⊆ (f '' E) ∪ Γρ := fun z hz => by
      by_cases hzΓ : z ∈ Γρ
      · exact Or.inr hzΓ
      · left
        have ⟨hzS, hzK⟩ := hΓρ_cl ⟨hz, hzΓ⟩
        have hz_notD : z ∉ D := by
          rw [Metric.mem_ball, Metric.mem_sphere.mp hzS]; rw [kappaZero_eq]; nlinarith
        have hzB : z ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, Metric.mem_sphere.mp hzS]; linarith
        exact ((Set.ext_iff.mp hL_diffD z).mpr ⟨hKE ⟨hzK, hzB⟩, hz_notD⟩).1
    have hclΓs_sub : closure Γs30 ⊆ (f '' E) ∪ Γs30 := fun z hz => by
      by_cases hzΓ : z ∈ Γs30
      · exact Or.inr hzΓ
      · left
        have ⟨hzS, hzK⟩ := hΓs_cl ⟨hz, hzΓ⟩
        have hz_notD : z ∉ D := by
          rw [Metric.mem_ball, Metric.mem_sphere.mp hzS]; linarith
        have hzB : z ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, Metric.mem_sphere.mp hzS]
          have hκ : kappaZero = 1 / 1000000 := kappaZero_eq
          nlinarith
        exact ((Set.ext_iff.mp hL_diffD z).mpr ⟨hKE ⟨hzK, hzB⟩, hz_notD⟩).1
    refine ⟨union_subset (union_subset hL_sub hΓρ_sub) hΓs_sub,
      FL ∪ closure Γρ ∪ closure Γs30, (hFL_cl.union isClosed_closure).union isClosed_closure, ?_⟩
    ext z; simp only [G, mem_inter_iff, mem_union, hLF]
    constructor
    · rintro ((⟨h1, h2⟩ | h) | h)
      · exact ⟨Or.inl (Or.inl h1), h2⟩
      · exact ⟨Or.inl (Or.inr (subset_closure h)), hΓρ_sub h⟩
      · exact ⟨Or.inr (subset_closure h), hΓs_sub h⟩
    · rintro ⟨((h1 | h2) | h3), hzB⟩
      · exact Or.inl (Or.inl ⟨h1, hzB⟩)
      · rcases hclΓρ_sub h2 with hL | hΓ
        · exact Or.inl (Or.inl ((Set.ext_iff.mp hLF z).mp hL))
        · exact Or.inl (Or.inr hΓ)
      · rcases hclΓs_sub h3 with hL | hΓ
        · exact Or.inl (Or.inl ((Set.ext_iff.mp hLF z).mp hL))
        · exact Or.inr hΓ
  have hG_eq9 : G \ Metric.ball x₀ (9 * r₀ / 10) = E \ Metric.ball x₀ (9 * r₀ / 10) := by
    have hD_sub9 : D ⊆ Metric.ball x₀ (9 * r₀ / 10) :=
      Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith)
    have hΓρ_sub9 : Γρ ⊆ Metric.ball x₀ (9 * r₀ / 10) := fun y hy => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      exact hBρ_sub9 i hi (Metric.sphere_subset_closedBall hyi)
    have hΓs_sub9 : Γs30 ⊆ Metric.ball x₀ (9 * r₀ / 10) := fun y hy => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      exact hBs_sub9 i hi (Metric.sphere_subset_closedBall hyi)
    ext z; simp only [G, Set.mem_sdiff, mem_union]
    constructor
    · rintro ⟨((hzL | hz1) | hz2), hznot9⟩
      · have hznotD : z ∉ D := fun h => hznot9 (hD_sub9 h)
        exact ⟨((Set.ext_iff.mp hL_diffD z).mp ⟨hzL, hznotD⟩).1, hznot9⟩
      · exact absurd (hΓρ_sub9 hz1) hznot9
      · exact absurd (hΓs_sub9 hz2) hznot9
    · rintro ⟨hzE, hznot9⟩
      have hznotD : z ∉ D := fun h => hznot9 (hD_sub9 h)
      exact ⟨Or.inl (Or.inl ((Set.ext_iff.mp hL_diffD z).mpr ⟨hzE, hznotD⟩).1), hznot9⟩
  -- Hausdorff measure bound for G ∩ B(x₀, r₀)
  have hΓρ_meas : hausdorffEuc (N - 1) Γρ ≤ ENNReal.ofReal
      (unitSphereArea N * (10 : ℝ) ^ (N - 1) * C₀ *
        (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) := by
    have heq_u : Γρ = ⋃ i : Iρ, Metric.sphere (xB i.val) (10 * rB i.val) := by
      ext z; simp [Γρ]
    rw [heq_u]
    calc hausdorffEuc (N - 1) (⋃ i : Iρ, Metric.sphere (xB i.val) (10 * rB i.val))
        ≤ ∑' i : Iρ, hausdorffEuc (N - 1) (Metric.sphere (xB i.val) (10 * rB i.val)) :=
          measure_iUnion_le _
      _ = ∑' i : Iρ, ENNReal.ofReal (unitSphereArea N * (10 : ℝ) ^ (N - 1)) *
            ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
          refine tsum_congr fun i => ?_
          have hsph := (ext.afp00_hausdorff_disk_sphere (xB i.val) ν₀ (10 * rB i.val)
            (by linarith [(hrB i.val).2.2.1]) hν₀.1).2
          rw [hsph, mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (unitSphereArea N * (10 : ℝ) ^ (N - 1)) *
            ∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (unitSphereArea N * (10 : ℝ) ^ (N - 1)) *
            ENNReal.ofReal (C₀ * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hIρ_sum zero_le
      _ = ENNReal.ofReal (unitSphereArea N * (10 : ℝ) ^ (N - 1) * C₀ *
            (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hΓs_meas : hausdorffEuc (N - 1) Γs30 ≤ ENNReal.ofReal
      (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_s *
        (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) := by
    have heq_u : Γs30 = ⋃ i : Is30, Metric.sphere (xB i.val) (30 * rB i.val) := by
      ext z; simp [Γs30]
    rw [heq_u]
    calc hausdorffEuc (N - 1) (⋃ i : Is30, Metric.sphere (xB i.val) (30 * rB i.val))
        ≤ ∑' i : Is30, hausdorffEuc (N - 1) (Metric.sphere (xB i.val) (30 * rB i.val)) :=
          measure_iUnion_le _
      _ = ∑' i : Is30, ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1)) *
            ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
          refine tsum_congr fun i => ?_
          have hsph := (ext.afp00_hausdorff_disk_sphere (xB i.val) ν₀ (30 * rB i.val)
            (by linarith [(hrB i.val).2.2.1]) hν₀.1).2
          rw [hsph, mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1)) *
            ∑' i : Is30, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1)) *
            ENNReal.ofReal (C_s * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hIs_sum zero_le
      _ = ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_s *
            (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hL_fin : hausdorffEuc (N - 1) ((f '' E) ∩ Metric.ball x₀ r₀) < ⊤ := by
    have hsub : (f '' E) ∩ Metric.ball x₀ r₀ ⊆ ((f '' E) ∩ D) ∪ (E ∩ Metric.ball x₀ r₀) := by
      intro z ⟨hzL, hzB⟩
      by_cases hzD : z ∈ D
      · exact Or.inl ⟨hzL, hzD⟩
      · exact Or.inr ⟨((Set.ext_iff.mp hL_diffD z).mp ⟨hzL, hzD⟩).1, hzB⟩
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hL_top, hE_fin⟩)
  have hG_fin : hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ r₀) < ⊤ := by
    have hsub : G ∩ Metric.ball x₀ r₀ ⊆ ((f '' E) ∩ Metric.ball x₀ r₀) ∪ Γρ ∪ Γs30 := by
      rintro z ⟨((h1 | h2) | h3), hzB⟩
      · exact Or.inl (Or.inl ⟨h1, hzB⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (le_trans (measure_union_le _ _)
      (add_le_add (measure_union_le _ _) le_rfl)))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hL_fin, lt_of_le_of_lt hΓρ_meas ENNReal.ofReal_lt_top⟩,
        lt_of_le_of_lt hΓs_meas ENNReal.ofReal_lt_top⟩)
  -- Partition open set O := B(x₀, r₀) \ G into 4 pairwise disjoint open sets U_0, U_B, U_Cp, U_Cm
  let O : Set (Euc N) := Metric.ball x₀ r₀ \ G
  have hO_open : IsOpen O := isOpen_sdiff_relClosed Metric.isOpen_ball hG_cl
  -- Every component U of O either lies inside Bρ ∪ Bs30 or is disjoint from Bρ ∪ Bs30
  have hcomp_wall : ∀ z ∈ O,
      connectedComponentIn O z ⊆ Bρ ∪ Bs30 ∨ Disjoint (connectedComponentIn O z) (Bρ ∪ Bs30) := by
    intro z hz
    let U := connectedComponentIn O z
    by_cases hhit : (U ∩ (Bρ ∪ Bs30)).Nonempty
    · left
      obtain ⟨w, hwU, hwB⟩ := hhit
      have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
      rcases hwB with hwρ | hws
      · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hwρ
        have hsub_i : U ⊆ Metric.ball (xB i) (10 * rB i) := by
          intro u huU
          by_contra hu_not
          have hu_out : u ∈ (Metric.closedBall (xB i) (10 * rB i))ᶜ := by
            intro hcl
            have hsph : u ∈ Metric.sphere (xB i) (10 * rB i) := by
              rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
                (not_lt.mp (by simpa [Metric.mem_ball] using hu_not))
            exact (connectedComponentIn_subset O z huU).2 (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hsph⟩)))
          have hcov : U ⊆ Metric.ball (xB i) (10 * rB i) ∪ (Metric.closedBall (xB i) (10 * rB i))ᶜ := by
            intro x hx
            by_cases hxB : x ∈ Metric.ball (xB i) (10 * rB i)
            · exact Or.inl hxB
            · right; intro hcl
              have hsph : x ∈ Metric.sphere (xB i) (10 * rB i) := by
                rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
                  (not_lt.mp (by simpa [Metric.mem_ball] using hxB))
              exact (connectedComponentIn_subset O z hx).2 (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hsph⟩)))
          obtain ⟨y, _, hy1, hy2⟩ := hU_conn _ _ Metric.isOpen_ball isClosed_closedBall.isOpen_compl hcov
            ⟨w, hwU, hwi⟩ ⟨u, huU, hu_out⟩
          exact hy2 (Metric.ball_subset_closedBall hy1)
        exact hsub_i.trans fun x hx => Or.inl (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
      · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hws
        have hsub_i : U ⊆ Metric.ball (xB i) (30 * rB i) := by
          intro u huU
          by_contra hu_not
          have hu_out : u ∈ (Metric.closedBall (xB i) (30 * rB i))ᶜ := by
            intro hcl
            have hsph : u ∈ Metric.sphere (xB i) (30 * rB i) := by
              rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
                (not_lt.mp (by simpa [Metric.mem_ball] using hu_not))
            exact (connectedComponentIn_subset O z huU).2 (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hsph⟩))
          have hcov : U ⊆ Metric.ball (xB i) (30 * rB i) ∪ (Metric.closedBall (xB i) (30 * rB i))ᶜ := by
            intro x hx
            by_cases hxB : x ∈ Metric.ball (xB i) (30 * rB i)
            · exact Or.inl hxB
            · right; intro hcl
              have hsph : x ∈ Metric.sphere (xB i) (30 * rB i) := by
                rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
                  (not_lt.mp (by simpa [Metric.mem_ball] using hxB))
              exact (connectedComponentIn_subset O z hx).2 (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hsph⟩))
          obtain ⟨y, _, hy1, hy2⟩ := hU_conn _ _ Metric.isOpen_ball isClosed_closedBall.isOpen_compl hcov
            ⟨w, hwU, hwi⟩ ⟨u, huU, hu_out⟩
          exact hy2 (Metric.ball_subset_closedBall hy1)
        exact hsub_i.trans fun x hx => Or.inr (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
    · right; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit)
  -- Borsuk separation on O: no component U of O can meet both Ωp \ D and Ωm \ D
  have hborsuk : ∀ p ∈ Ωp \ D, ∀ q ∈ Ωm \ D, ¬ JoinedIn (Metric.ball x₀ r₀ \ (f '' E)) p q := by
    refine ext.ll23_borsuk_sep E D x₀ ν₀ r₀ f K_lip hr₀ hE_cl hE_sep Metric.isOpen_ball
      (Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith)) hf_lip hf_supp hf_in ?_
    intro y hyE hne t ht
    have hyD : y ∈ D := hf_supp (subset_closure hne)
    exact (convex_ball x₀ (kappaZero * r₀)) hyD (hf_in y ⟨hyE, hyD⟩)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  -- Every point y ∈ (O \ Bs30) ∩ sphere x₀ s lies in Ωp ∪ Ωm!
  have hsph_in_Ω : ∀ y ∈ O, y ∉ Bs30 → y ∈ Metric.sphere x₀ s → y ∈ Ωp ∪ Ωm := by
    intro y hyO hynotB hyS
    have hy_notD : y ∉ D := by rw [Metric.mem_ball, Metric.mem_sphere.mp hyS]; linarith
    have hy_notL : y ∉ f '' E := fun h => hyO.2 (Or.inl (Or.inl h))
    have hy_notE : y ∉ E := fun h => hy_notL ((Set.ext_iff.mp hL_diffD y).mpr ⟨h, hy_notD⟩).1
    have hy_Bρ : y ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, Metric.mem_sphere.mp hyS]
      have : 2 * kappaZero * r₀ < r₀ / 2 := by rw [kappaZero_eq]; nlinarith
      linarith
    by_contra hnot
    have hmem : y ∈ Metric.ball x₀ ρ \ (E ∪ Ωp ∪ Ωm) := by
      simp only [Set.mem_sdiff, mem_union, not_or] at hnot ⊢
      exact ⟨hy_Bρ, ⟨hy_notE, hnot.1⟩, hnot.2⟩
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hother_sub hmem)
    have hyi30 : y ∈ Metric.ball (xB i) (30 * rB i) :=
      Metric.ball_subset_ball (by linarith [(hrB i).2.2.1]) hyi
    have hi_Is : i ∈ Is30 := ⟨y, hyi30, hyS⟩
    exact hynotB (mem_iUnion₂.mpr ⟨i, hi_Is, hyi30⟩)
  -- Define the 4 disjoint open sets covering O
  let U0 : Set (Euc N) := { z ∈ O | connectedComponentIn O z ⊆ Bρ ∪ Bs30 ∨ connectedComponentIn O z ⊆ Metric.ball x₀ s }
  let UB : Set (Euc N) := { z ∈ O | Disjoint (connectedComponentIn O z) (Bρ ∪ Bs30) ∧
      Disjoint (connectedComponentIn O z) (Metric.closedBall x₀ s) }
  let UCp : Set (Euc N) := { z ∈ O | Disjoint (connectedComponentIn O z) (Bρ ∪ Bs30) ∧
      (connectedComponentIn O z ∩ Metric.sphere x₀ s).Nonempty ∧
      connectedComponentIn O z ∩ Metric.sphere x₀ s ⊆ Ωp }
  let UCm : Set (Euc N) := { z ∈ O | Disjoint (connectedComponentIn O z) (Bρ ∪ Bs30) ∧
      (connectedComponentIn O z ∩ Metric.sphere x₀ s).Nonempty ∧
      connectedComponentIn O z ∩ Metric.sphere x₀ s ⊆ Ωm }
  -- Helper: any union of connected components of O is open
  have hopen_of_comp : ∀ P : Set (Euc N) → Prop,
      IsOpen { z ∈ O | P (connectedComponentIn O z) } := fun P => by
    rw [isOpen_iff_forall_mem_open]
    intro z ⟨hzO, hPz⟩
    refine ⟨connectedComponentIn O z, fun w hw => ?_, hO_open.connectedComponentIn, mem_connectedComponentIn hzO⟩
    exact ⟨connectedComponentIn_subset O z hw, by rwa [← connectedComponentIn_eq hw]⟩
  have hU0_open : IsOpen U0 := hopen_of_comp fun U => U ⊆ Bρ ∪ Bs30 ∨ U ⊆ Metric.ball x₀ s
  have hUB_open : IsOpen UB := hopen_of_comp fun U => Disjoint U (Bρ ∪ Bs30) ∧ Disjoint U (Metric.closedBall x₀ s)
  have hUCp_open : IsOpen UCp := hopen_of_comp fun U => Disjoint U (Bρ ∪ Bs30) ∧ (U ∩ Metric.sphere x₀ s).Nonempty ∧ U ∩ Metric.sphere x₀ s ⊆ Ωp
  have hUCm_open : IsOpen UCm := hopen_of_comp fun U => Disjoint U (Bρ ∪ Bs30) ∧ (U ∩ Metric.sphere x₀ s).Nonempty ∧ U ∩ Metric.sphere x₀ s ⊆ Ωm
  -- Ωp and Ωm are disjoint (from SeparatesWith E x₀ r₀ ν₀)
  have hΩ_disj : Disjoint Ωp Ωm := by
    rw [Set.disjoint_left]
    intro y hyp hym
    have heq : Ωp = Ωm := (connectedComponentIn_eq hyp).trans (connectedComponentIn_eq hym).symm
    have hβE_eq : betaK E x₀ r₀ = betaK M.K x₀ r₀ := betaK_minSepExt_eq hN hr₀ hx₀ hE
    have hβE_nn : 0 ≤ betaK E x₀ r₀ := by rw [hβE_eq]; exact hβ_nn
    have hanchor_p : x₀ + (((1 + betaK E x₀ r₀) / 2) * r₀) • ν₀ ∈ polarCapPos x₀ r₀ (betaK E x₀ r₀ * r₀) ν₀ := by
      have hν_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere] using hν₀.1
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hν_norm, mul_one,
          abs_of_pos (by nlinarith [hE_sep.2.1])]
        nlinarith [hE_sep.2.1]
      · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
        nlinarith [hE_sep.2.1]
    have hanchor_m : x₀ - (((1 + betaK E x₀ r₀) / 2) * r₀) • ν₀ ∈ polarCapNeg x₀ r₀ (betaK E x₀ r₀ * r₀) ν₀ := by
      have hν_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere] using hν₀.1
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hν_norm,
          mul_one, abs_of_pos (by nlinarith [hE_sep.2.1])]
        nlinarith [hE_sep.2.1]
      · rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
        nlinarith [hE_sep.2.1]
    have hBE_open : IsOpen (Metric.ball x₀ r₀ \ E) := isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl
    have hanchor_p_O : x₀ + (((1 + betaK E x₀ r₀) / 2) * r₀) • ν₀ ∈ Metric.ball x₀ r₀ \ E := by
      refine ⟨hanchor_p.1, fun hE_in => ?_⟩
      have h1 := hEν₀.2.2.2.1 _ hE_in
      have h2 := hanchor_p.2
      rw [hβE_eq] at h1 h2
      linarith [le_abs_self (inner ℝ (x₀ + (((1 + betaK M.K x₀ r₀) / 2) * r₀) • ν₀ - x₀) ν₀)]
    have hanchor_m_O : x₀ - (((1 + betaK E x₀ r₀) / 2) * r₀) • ν₀ ∈ Metric.ball x₀ r₀ \ E := by
      refine ⟨hanchor_m.1, fun hE_in => ?_⟩
      have h1 := hEν₀.2.2.2.1 _ hE_in
      have h2 := hanchor_m.2
      rw [hβE_eq] at h1 h2
      linarith [neg_le_abs (inner ℝ (x₀ - (((1 + betaK M.K x₀ r₀) / 2) * r₀) • ν₀ - x₀) ν₀)]
    have hm_in_p : x₀ - (((1 + betaK E x₀ r₀) / 2) * r₀) • ν₀ ∈ Ωp :=
      heq ▸ mem_connectedComponentIn hanchor_m_O
    have hjoin := isPathConnected_of_isOpen_isPreconnected (hBE_open.connectedComponentIn)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hanchor_p_O) hm_in_p
    exact hE_sep.2.2 _ hanchor_p _ hanchor_m (hjoin.mono (connectedComponentIn_subset _ _))
  -- Check O = U0 ∪ UB ∪ UCp ∪ UCm and pairwise disjointness
  have hO_cov : O = U0 ∪ UB ∪ UCp ∪ UCm := by
    ext z; constructor
    · intro hz
      rcases hcomp_wall z hz with hsub_wall | hdisj_wall
      · exact Or.inl (Or.inl (Or.inl ⟨hz, Or.inl hsub_wall⟩))
      · let U := connectedComponentIn O z
        by_cases hsub_s : U ⊆ Metric.ball x₀ s
        · exact Or.inl (Or.inl (Or.inl ⟨hz, Or.inr hsub_s⟩))
        · by_cases hdisj_s : Disjoint U (Metric.closedBall x₀ s)
          · exact Or.inl (Or.inl (Or.inr ⟨hz, hdisj_wall, hdisj_s⟩))
          · -- U meets both closedBall x₀ s and (ball x₀ s)ᶜ, so connected U meets sphere x₀ s!
            have hne_sph : (U ∩ Metric.sphere x₀ s).Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              have hcov : U ⊆ Metric.ball x₀ s ∪ (Metric.closedBall x₀ s)ᶜ := fun w hw => by
                by_cases hwB : w ∈ Metric.ball x₀ s
                · exact Or.inl hwB
                · right; intro hcl
                  have hS : w ∈ Metric.sphere x₀ s := by
                    rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
                      (not_lt.mp (by simpa [Metric.mem_ball] using hwB))
                  have : w ∈ (∅ : Set (Euc N)) := hemp ▸ ⟨hw, hS⟩
                  exact this
              have h1 : (U ∩ Metric.ball x₀ s).Nonempty := by
                obtain ⟨w, hwU, hwcl⟩ := Set.not_disjoint_iff.mp hdisj_s
                refine ⟨w, hwU, ?_⟩
                by_contra hnot
                have hS : w ∈ Metric.sphere x₀ s := by
                  rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hwcl)
                    (not_lt.mp (by simpa [Metric.mem_ball] using hnot))
                have : w ∈ (∅ : Set (Euc N)) := hemp ▸ ⟨hwU, hS⟩
                exact this
              have h2 : (U ∩ (Metric.closedBall x₀ s)ᶜ).Nonempty := by
                obtain ⟨w, hwU, hwnot⟩ := Set.not_subset.mp hsub_s
                refine ⟨w, hwU, fun hcl => ?_⟩
                have hS : w ∈ Metric.sphere x₀ s := by
                  rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
                    (not_lt.mp (by simpa [Metric.mem_ball] using hwnot))
                have : w ∈ (∅ : Set (Euc N)) := hemp ▸ ⟨hwU, hS⟩
                exact this
              obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_connectedComponentIn _ _
                Metric.isOpen_ball isClosed_closedBall.isOpen_compl hcov h1 h2
              exact hw2 (Metric.ball_subset_closedBall hw1)
            -- Every point of U ∩ sphere x₀ s is in Ωp ∪ Ωm, and by Borsuk cannot meet both!
            have hall_Ω : U ∩ Metric.sphere x₀ s ⊆ Ωp ∪ Ωm := fun y ⟨hyU, hyS⟩ =>
              hsph_in_Ω y (connectedComponentIn_subset O z hyU)
                (fun h => Set.disjoint_left.mp hdisj_wall hyU (Or.inr h)) hyS
            have ⟨y₀, hy₀U, hy₀S⟩ := hne_sph
            rcases hall_Ω ⟨hy₀U, hy₀S⟩ with hy₀p | hy₀m
            · refine Or.inl (Or.inr ⟨hz, hdisj_wall, hne_sph, fun y ⟨hyU, hyS⟩ => ?_⟩)
              rcases hall_Ω ⟨hyU, hyS⟩ with hyp | hym
              · exact hyp
              · exfalso
                have hnotD0 : y₀ ∉ D := by rw [Metric.mem_ball, Metric.mem_sphere.mp hy₀S]; linarith
                have hnotDy : y ∉ D := by rw [Metric.mem_ball, Metric.mem_sphere.mp hyS]; linarith
                have hjoin := isPathConnected_of_isOpen_isPreconnected hO_open.connectedComponentIn
                  isPreconnected_connectedComponentIn hy₀U hyU
                have hU_subL : U ⊆ Metric.ball x₀ r₀ \ (f '' E) := fun w hw =>
                  let hwO := connectedComponentIn_subset O z hw
                  ⟨hwO.1, fun h => hwO.2 (Or.inl (Or.inl h))⟩
                exact hborsuk y₀ ⟨hy₀p, hnotD0⟩ y ⟨hym, hnotDy⟩ (hjoin.mono hU_subL)
            · refine Or.inr ⟨hz, hdisj_wall, hne_sph, fun y ⟨hyU, hyS⟩ => ?_⟩
              rcases hall_Ω ⟨hyU, hyS⟩ with hyp | hym
              · exfalso
                have hnotD0 : y₀ ∉ D := by rw [Metric.mem_ball, Metric.mem_sphere.mp hy₀S]; linarith
                have hnotDy : y ∉ D := by rw [Metric.mem_ball, Metric.mem_sphere.mp hyS]; linarith
                have hjoin := isPathConnected_of_isOpen_isPreconnected hO_open.connectedComponentIn
                  isPreconnected_connectedComponentIn hyU hy₀U
                have hU_subL : U ⊆ Metric.ball x₀ r₀ \ (f '' E) := fun w hw =>
                  let hwO := connectedComponentIn_subset O z hw
                  ⟨hwO.1, fun h => hwO.2 (Or.inl (Or.inl h))⟩
                exact hborsuk y ⟨hyp, hnotDy⟩ y₀ ⟨hy₀m, hnotD0⟩ (hjoin.mono hU_subL)
              · exact hym
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hdisj_0_B : Disjoint U0 UB := Set.disjoint_left.mpr fun z h0 hB_ => by
    rcases h0.2 with h1 | h2
    · exact Set.disjoint_left.mp hB_.2.1 (mem_connectedComponentIn h0.1) (h1 (mem_connectedComponentIn h0.1))
    · exact Set.disjoint_left.mp hB_.2.2 (mem_connectedComponentIn h0.1)
        (Metric.ball_subset_closedBall (h2 (mem_connectedComponentIn h0.1)))
  have hdisj_0_Cp : Disjoint U0 UCp := Set.disjoint_left.mpr fun z h0 hp => by
    rcases h0.2 with h1 | h2
    · exact Set.disjoint_left.mp hp.2.1 (mem_connectedComponentIn h0.1) (h1 (mem_connectedComponentIn h0.1))
    · obtain ⟨w, hwU, hwS⟩ := hp.2.2.1
      have hwB := Metric.mem_ball.mp (h2 hwU)
      linarith [Metric.mem_sphere.mp hwS]
  have hdisj_0_Cm : Disjoint U0 UCm := Set.disjoint_left.mpr fun z h0 hm => by
    rcases h0.2 with h1 | h2
    · exact Set.disjoint_left.mp hm.2.1 (mem_connectedComponentIn h0.1) (h1 (mem_connectedComponentIn h0.1))
    · obtain ⟨w, hwU, hwS⟩ := hm.2.2.1
      have hwB := Metric.mem_ball.mp (h2 hwU)
      linarith [Metric.mem_sphere.mp hwS]
  have hdisj_B_Cp : Disjoint UB UCp := Set.disjoint_left.mpr fun z hB_ hp => by
    obtain ⟨w, hwU, hwS⟩ := hp.2.2.1
    exact Set.disjoint_left.mp hB_.2.2 hwU (Metric.sphere_subset_closedBall hwS)
  have hdisj_B_Cm : Disjoint UB UCm := Set.disjoint_left.mpr fun z hB_ hm => by
    obtain ⟨w, hwU, hwS⟩ := hm.2.2.1
    exact Set.disjoint_left.mp hB_.2.2 hwU (Metric.sphere_subset_closedBall hwS)
  have hdisj_Cp_Cm : Disjoint UCp UCm := Set.disjoint_left.mpr fun z hp hm => by
    obtain ⟨w, hwU, hwS⟩ := hp.2.2.1
    exact Set.disjoint_left.mp hΩ_disj (hp.2.2.2 ⟨hwU, hwS⟩) (hm.2.2.2 ⟨hwU, hwS⟩)
  -- Inclusions for each of the 4 open sets
  have hU0_sub9 : U0 ⊆ Metric.ball x₀ (9 * r₀ / 10) := fun z hz => by
    rcases hz.2 with h1 | h2
    · rcases h1 (mem_connectedComponentIn hz.1) with hρ | hs_
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hρ
        exact hBρ_sub9 i hi (Metric.ball_subset_closedBall hzi)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hs_
        exact hBs_sub9 i hi (Metric.ball_subset_closedBall hzi)
    · have hzB := h2 (mem_connectedComponentIn hz.1)
      have hs9 : s ≤ 9 * r₀ / 10 := by rw [kappaZero_eq] at hs_hi; nlinarith
      exact Metric.ball_subset_ball hs9 hzB
  have hUB_subE : UB ⊆ Metric.ball x₀ r₀ \ E := fun z hz => by
    have hz_notcl : z ∉ Metric.closedBall x₀ s :=
      Set.disjoint_left.mp hz.2.2 (mem_connectedComponentIn hz.1)
    have hz_notD : z ∉ D := fun h => hz_notcl (Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_of_lt hs_lo) h))
    have hz_notL : z ∉ f '' E := fun h => hz.1.2 (Or.inl (Or.inl h))
    exact ⟨hz.1.1, fun hE_in => hz_notL ((Set.ext_iff.mp hL_diffD z).mpr ⟨hE_in, hz_notD⟩).1⟩
  have hUCp_sub : UCp ⊆ (Ωp ∪ W1) \ Z1 := by
    intro z hz
    have hz_notZ : z ∉ Z1 := fun h =>
      Set.disjoint_left.mp hz.2.1 (mem_connectedComponentIn hz.1) (Or.inl (hZ1_sub_Bρ h))
    refine ⟨?_, hz_notZ⟩
    by_cases hzB : z ∈ Metric.ball x₀ s
    · exact Or.inr (hBs_sub_W1 hzB)
    · by_cases hzS : z ∈ Metric.sphere x₀ s
      · exact Or.inl (hz.2.2.2 ⟨mem_connectedComponentIn hz.1, hzS⟩)
      · left
        have hz_out : z ∉ Metric.closedBall x₀ s := fun hcl =>
          hzS (Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hcl)
            (not_lt.mp (by simpa [Metric.mem_ball] using hzB))))
        have hout_sub : connectedComponentIn O z \ Metric.ball x₀ s ⊆ Metric.ball x₀ r₀ \ E := fun w ⟨hwU, hwnotB⟩ => by
          have hwO := connectedComponentIn_subset O z hwU
          have hw_notD : w ∉ D := fun h => hwnotB (Metric.ball_subset_ball (le_of_lt hs_lo) h)
          have hw_notL : w ∉ f '' E := fun h => hwO.2 (Or.inl (Or.inl h))
          exact ⟨hwO.1, fun hE_in => hw_notL ((Set.ext_iff.mp hL_diffD w).mpr ⟨hE_in, hw_notD⟩).1⟩
        exact outside_closedBall_subset_component hO_open.connectedComponentIn
          isPreconnected_connectedComponentIn hz.2.2.1 hz.2.2.2 hout_sub
          ⟨mem_connectedComponentIn hz.1, hz_out⟩
  have hUCm_sub : UCm ⊆ (Ωm ∪ W1) \ Z1 := by
    intro z hz
    have hz_notZ : z ∉ Z1 := fun h =>
      Set.disjoint_left.mp hz.2.1 (mem_connectedComponentIn hz.1) (Or.inl (hZ1_sub_Bρ h))
    refine ⟨?_, hz_notZ⟩
    by_cases hzB : z ∈ Metric.ball x₀ s
    · exact Or.inr (hBs_sub_W1 hzB)
    · by_cases hzS : z ∈ Metric.sphere x₀ s
      · exact Or.inl (hz.2.2.2 ⟨mem_connectedComponentIn hz.1, hzS⟩)
      · left
        have hz_out : z ∉ Metric.closedBall x₀ s := fun hcl =>
          hzS (Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hcl)
            (not_lt.mp (by simpa [Metric.mem_ball] using hzB))))
        have hout_sub : connectedComponentIn O z \ Metric.ball x₀ s ⊆ Metric.ball x₀ r₀ \ E := fun w ⟨hwU, hwnotB⟩ => by
          have hwO := connectedComponentIn_subset O z hwU
          have hw_notD : w ∉ D := fun h => hwnotB (Metric.ball_subset_ball (le_of_lt hs_lo) h)
          have hw_notL : w ∉ f '' E := fun h => hwO.2 (Or.inl (Or.inl h))
          exact ⟨hwO.1, fun hE_in => hw_notL ((Set.ext_iff.mp hL_diffD w).mpr ⟨hE_in, hw_notD⟩).1⟩
        exact outside_closedBall_subset_component hO_open.connectedComponentIn
          isPreconnected_connectedComponentIn hz.2.2.1 hz.2.2.2 hout_sub
          ⟨mem_connectedComponentIn hz.1, hz_out⟩
  -- Define piecewise displacement v on O
  let v : Euc N → Euc N := fun z =>
    if z ∈ UCp then vp z
    else if z ∈ UCm then vm z
    else if z ∈ UB then M.u z
    else 0
  have hv_U0 : ∀ z ∈ U0, v z = 0 := fun z hz => by
    have h1 : z ∉ UCp := Set.disjoint_left.mp hdisj_0_Cp hz
    have h2 : z ∉ UCm := Set.disjoint_left.mp hdisj_0_Cm hz
    have h3 : z ∉ UB := Set.disjoint_left.mp hdisj_0_B hz
    simp only [v, h1, h2, h3, ↓reduceIte]
  have hv_UB : ∀ z ∈ UB, v z = M.u z := fun z hz => by
    have h1 : z ∉ UCp := Set.disjoint_left.mp hdisj_B_Cp hz
    have h2 : z ∉ UCm := Set.disjoint_left.mp hdisj_B_Cm hz
    simp only [v, h1, h2, hz, ↓reduceIte]
  have hv_UCp : ∀ z ∈ UCp, v z = vp z := fun z hz => by simp only [v, hz, ↓reduceIte]
  have hv_UCm : ∀ z ∈ UCm, v z = vm z := fun z hz => by
    have h1 : z ∉ UCp := Set.disjoint_right.mp hdisj_Cp_Cm hz
    simp only [v, h1, hz, ↓reduceIte]
  -- Prove InW12Loc v O by gluing across the 4 disjoint open sets
  have hv_w12_U0 : InW12Loc v U0 :=
    inW12Loc_congr hU0_open (fun z hz => (hv_U0 z hz).symm) (inW12Loc_zero U0)
  have hv_w12_UB : InW12Loc v UB :=
    inW12Loc_congr hUB_open (fun z hz => (hv_UB z hz).symm) (inW12Loc_mono hUB_subE hLD.1.1)
  have hv_w12_UCp : InW12Loc v UCp :=
    inW12Loc_congr hUCp_open (fun z hz => (hv_UCp z hz).symm) (inW12Loc_mono (hUCp_sub.trans sdiff_subset) hvp_w12)
  have hv_w12_UCm : InW12Loc v UCm :=
    inW12Loc_congr hUCm_open (fun z hz => (hv_UCm z hz).symm) (inW12Loc_mono (hUCm_sub.trans sdiff_subset) hvm_w12)
  have hv_w12 : InW12Loc v O := by
    rw [hO_cov]
    exact inW12Loc_union_disjoint ((hU0_open.union hUB_open).union hUCp_open) hUCm_open
      ((hdisj_0_Cm.union_left hdisj_B_Cm).union_left hdisj_Cp_Cm)
      (inW12Loc_union_disjoint (hU0_open.union hUB_open) hUCp_open
        (hdisj_0_Cp.union_left hdisj_B_Cp)
        (inW12Loc_union_disjoint hU0_open hUB_open hdisj_0_B hv_w12_U0 hv_w12_UB)
        hv_w12_UCp)
      hv_w12_UCm
  -- Prove v = M.u a.e. on B(x₀, r₀) \ (E ∪ B(x₀, 9 r₀ / 10))
  have hv_eq_out : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r₀ \ (E ∪ Metric.ball x₀ (9 * r₀ / 10)))),
      v y = M.u y := by
    let Sout := Metric.ball x₀ r₀ \ (E ∪ Metric.ball x₀ (9 * r₀ / 10))
    have hSout_sub_O : Sout ⊆ O := fun y ⟨hyB, hnot⟩ => by
      have hy_notE : y ∉ E := fun h => hnot (Or.inl h)
      have hy_not9 : y ∉ Metric.ball x₀ (9 * r₀ / 10) := fun h => hnot (Or.inr h)
      refine ⟨hyB, fun hG => ?_⟩
      have : y ∈ E \ Metric.ball x₀ (9 * r₀ / 10) := (Set.ext_iff.mp hG_eq9 y).mp ⟨hG, hy_not9⟩
      exact hy_notE this.1
    have hSout_meas : MeasurableSet Sout := by
      have heq : Sout = (Metric.ball x₀ r₀ \ E) \ Metric.ball x₀ (9 * r₀ / 10) := by
        ext y; simp [Sout, Set.mem_sdiff]; tauto
      rw [heq]; exact (isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl).measurableSet.diff measurableSet_ball
    have hCp_out : Sout ∩ UCp ⊆ Ωp \ (W10_1 ∪ Z1) := fun y ⟨hyS, hyCp⟩ => by
      have hynot9 : y ∉ Metric.ball x₀ (9 * r₀ / 10) := fun h => hyS.2 (Or.inr h)
      have hynotW10 : y ∉ W10_1 ∪ Z1 := fun h => hynot9 (hW10_sub9 h)
      have hyin := (hUCp_sub hyCp).1
      have hynotW1 : y ∉ W1 := fun h => hynotW10 (Or.inl (by
        obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.mp h
        refine mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_ball ?_ hyB⟩
        have hδnn := (hδ₁_geom.2.1 x hx).1; linarith))
      exact ⟨hyin.resolve_right hynotW1, hynotW10⟩
    have hCm_out : Sout ∩ UCm ⊆ Ωm \ (W10_1 ∪ Z1) := fun y ⟨hyS, hyCm⟩ => by
      have hynot9 : y ∉ Metric.ball x₀ (9 * r₀ / 10) := fun h => hyS.2 (Or.inr h)
      have hynotW10 : y ∉ W10_1 ∪ Z1 := fun h => hynot9 (hW10_sub9 h)
      have hyin := (hUCm_sub hyCm).1
      have hynotW1 : y ∉ W1 := fun h => hynotW10 (Or.inl (by
        obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.mp h
        refine mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_ball ?_ hyB⟩
        have hδnn := (hδ₁_geom.2.1 x hx).1; linarith))
      exact ⟨hyin.resolve_right hynotW1, hynotW10⟩
    have hW10_meas : MeasurableSet (Ωp \ (W10_1 ∪ Z1)) := by
      have hΩp_open : IsOpen Ωp := (isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl).connectedComponentIn
      have hW10_open : IsOpen W10_1 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hZ1_open : IsOpen Z1 := isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => Metric.isOpen_ball
      exact hΩp_open.measurableSet.diff (hW10_open.union hZ1_open).measurableSet
    have hW10m_meas : MeasurableSet (Ωm \ (W10_1 ∪ Z1)) := by
      have hΩm_open : IsOpen Ωm := (isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl).connectedComponentIn
      have hW10_open : IsOpen W10_1 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hZ1_open : IsOpen Z1 := isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => Metric.isOpen_ball
      exact hΩm_open.measurableSet.diff (hW10_open.union hZ1_open).measurableSet
    rw [ae_restrict_iff' hSout_meas]
    filter_upwards [(ae_restrict_iff' hW10_meas).mp hvp_eq, (ae_restrict_iff' hW10m_meas).mp hvm_eq] with y hpy hmy hyS
    have hyO := hSout_sub_O hyS
    rw [hO_cov] at hyO
    rcases hyO with ((hy0 | hyB) | hyCp) | hyCm
    · exfalso; exact hyS.2 (Or.inr (hU0_sub9 hy0))
    · exact hv_UB y hyB
    · rw [hv_UCp y hyCp]; exact hpy (hCp_out ⟨hyS, hyCp⟩)
    · rw [hv_UCm y hyCm]; exact hmy (hCm_out ⟨hyS, hyCm⟩)
  -- Energy integrability and upper bound on O = U0 ∪ UB ∪ UCp ∪ UCm
  have hwg_U0 : ∀ᵐ y ∂(volume.restrict U0), symGrad v O y = 0 := by
    have h1 := weakGrad_eq_ae_on_open hU0_open (hO_cov ▸ fun z hz => Or.inl (Or.inl (Or.inl hz)))
      subset_rfl hv_w12 (inW12Loc_zero U0)
      ((ae_restrict_iff' hU0_open.measurableSet).mpr (ae_of_all _ hv_U0))
    filter_upwards [h1, symGrad_zero_ae hU0_open] with y hy1 hy2
    unfold symGrad at hy2 ⊢; rw [hy1]; exact hy2
  have hwg_UB : ∀ᵐ y ∂(volume.restrict UB), symGrad v O y = symGrad M.u (Metric.ball x₀ r₀ \ E) y := by
    have h1 := weakGrad_eq_ae_on_open hUB_open (hO_cov ▸ fun z hz => Or.inl (Or.inl (Or.inr hz)))
      hUB_subE hv_w12 hLD.1.1
      ((ae_restrict_iff' hUB_open.measurableSet).mpr (ae_of_all _ hv_UB))
    filter_upwards [h1] with y hy; unfold symGrad; rw [hy]
  have hwg_UCp : ∀ᵐ y ∂(volume.restrict UCp), symGrad v O y = symGrad vp (Ωp ∪ W1) y := by
    have h1 := weakGrad_eq_ae_on_open hUCp_open (hO_cov ▸ fun z hz => Or.inl (Or.inr hz))
      (hUCp_sub.trans sdiff_subset) hv_w12 hvp_w12
      ((ae_restrict_iff' hUCp_open.measurableSet).mpr (ae_of_all _ hv_UCp))
    filter_upwards [h1] with y hy; unfold symGrad; rw [hy]
  have hwg_UCm : ∀ᵐ y ∂(volume.restrict UCm), symGrad v O y = symGrad vm (Ωm ∪ W1) y := by
    have h1 := weakGrad_eq_ae_on_open hUCm_open (hO_cov ▸ fun z hz => Or.inr hz)
      (hUCm_sub.trans sdiff_subset) hv_w12 hvm_w12
      ((ae_restrict_iff' hUCm_open.measurableSet).mpr (ae_of_all _ hv_UCm))
    filter_upwards [h1] with y hy; unfold symGrad; rw [hy]
  have hint_U0 : IntegrableOn (fun y => frobNormSq (symGrad v O y)) U0 volume := by
    refine integrableOn_zero.congr_fun_ae ?_
    filter_upwards [hwg_U0] with y hy; rw [hy]; simp [frobNormSq, frobInner]
  have hint_UB : IntegrableOn (fun y => frobNormSq (symGrad v O y)) UB volume :=
    (hLD.1.2.mono_set hUB_subE).congr_fun_ae (by filter_upwards [hwg_UB] with y hy; rw [hy])
  have hint_UCp : IntegrableOn (fun y => frobNormSq (symGrad v O y)) UCp volume :=
    (hvp_int.mono_set hUCp_sub).congr_fun_ae (by filter_upwards [hwg_UCp] with y hy; rw [hy])
  have hint_UCm : IntegrableOn (fun y => frobNormSq (symGrad v O y)) UCm volume :=
    (hvm_int.mono_set hUCm_sub).congr_fun_ae (by filter_upwards [hwg_UCm] with y hy; rw [hy])
  have hv_int : IntegrableOn (fun y => frobNormSq (symGrad v O y)) O volume := by
    let fO : Euc N → ℝ := fun y => frobNormSq (symGrad v O y)
    change IntegrableOn fO O volume
    rw [hO_cov]; exact ((hint_U0.union hint_UB).union hint_UCp).union hint_UCm
  have hv_en_bd : (∫ y in O, frobNormSq (symGrad v O y)) ≤
      (1 + ext.C_LL_ext) * ∫ y in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y) := by
    let fO : Euc N → ℝ := fun y => frobNormSq (symGrad v O y)
    change (∫ y in O, fO y) ≤ _
    rw [hO_cov,
      setIntegral_union ((hdisj_0_Cm.union_left hdisj_B_Cm).union_left hdisj_Cp_Cm) hUCm_open.measurableSet
        ((hint_U0.union hint_UB).union hint_UCp) hint_UCm,
      setIntegral_union (hdisj_0_Cp.union_left hdisj_B_Cp) hUCp_open.measurableSet
        (hint_U0.union hint_UB) hint_UCp,
      setIntegral_union hdisj_0_B hUB_open.measurableSet hint_U0 hint_UB]
    have hI0 : (∫ y in U0, frobNormSq (symGrad v O y)) = 0 := by
      have : (∫ y in U0, frobNormSq (symGrad v O y)) = ∫ y in U0, (0 : ℝ) :=
        integral_congr_ae (by filter_upwards [hwg_U0] with y hy; rw [hy]; simp [frobNormSq, frobInner])
      rw [this, integral_zero]
    have hIB : (∫ y in UB, frobNormSq (symGrad v O y)) ≤
        ∫ y in Metric.ball x₀ r₀ \ E, frobNormSq (symGrad M.u (Metric.ball x₀ r₀ \ E) y) := by
      calc (∫ y in UB, frobNormSq (symGrad v O y))
          = ∫ y in UB, frobNormSq (symGrad M.u (Metric.ball x₀ r₀ \ E) y) :=
            integral_congr_ae (by filter_upwards [hwg_UB] with y hy; rw [hy])
        _ ≤ ∫ y in Metric.ball x₀ r₀ \ E, frobNormSq (symGrad M.u (Metric.ball x₀ r₀ \ E) y) :=
            setIntegral_mono_set hLD.1.2 (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall hUB_subE)
    have hICp : (∫ y in UCp, frobNormSq (symGrad v O y)) ≤
        ∫ y in (Ωp ∪ W1) \ Z1, frobNormSq (symGrad vp (Ωp ∪ W1) y) := by
      calc (∫ y in UCp, frobNormSq (symGrad v O y))
          = ∫ y in UCp, frobNormSq (symGrad vp (Ωp ∪ W1) y) :=
            integral_congr_ae (by filter_upwards [hwg_UCp] with y hy; rw [hy])
        _ ≤ ∫ y in (Ωp ∪ W1) \ Z1, frobNormSq (symGrad vp (Ωp ∪ W1) y) :=
            setIntegral_mono_set hvp_int (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall hUCp_sub)
    have hICm : (∫ y in UCm, frobNormSq (symGrad v O y)) ≤
        ∫ y in (Ωm ∪ W1) \ Z1, frobNormSq (symGrad vm (Ωm ∪ W1) y) := by
      calc (∫ y in UCm, frobNormSq (symGrad v O y))
          = ∫ y in UCm, frobNormSq (symGrad vm (Ωm ∪ W1) y) :=
            integral_congr_ae (by filter_upwards [hwg_UCm] with y hy; rw [hy])
        _ ≤ ∫ y in (Ωm ∪ W1) \ Z1, frobNormSq (symGrad vm (Ωm ∪ W1) y) :=
            setIntegral_mono_set hvm_int (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall hUCm_sub)
    rw [hI0, zero_add, ← hLD.2]
    linarith
  -- Apply Lemma 7.4 (competitor transfer)!
  have htrans := lemma_7_4_comp_transfer hN ext M hr₀ hx₀ hB hβ_half hK_fin hE
    v G hG_cl hv_w12 hv_eq_out hG_eq9 hv_int hG_fin
  have hlhs_en_nn : 0 ≤ ∫ y in Metric.ball x₀ r₀ \ E, elasticDensity CE M.u (Ω \ M.K) y :=
    integral_nonneg fun y => elasticDensity_nonneg CE M.u (Ω \ M.K) y
  have hrhs_en_le : (∫ y in O, elasticDensity CE v O y) ≤
      CE.C₀ * (1 + ext.C_LL_ext) * omegaU M.u M.K Ω x₀ r₀ * r₀ ^ (N - 1) := by
    have h1 : (∫ y in O, elasticDensity CE v O y) ≤
        ∫ y in O, CE.C₀ * frobNormSq (symGrad v O y) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => elasticDensity_nonneg CE v O y)
        (hv_int.const_mul CE.C₀) (ae_of_all _ fun y => elasticDensity_le_C0 CE v O y)
    rw [integral_const_mul] at h1
    have hω_eq : (∫ y in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y)) =
        omegaU M.u M.K Ω x₀ r₀ * r₀ ^ (N - 1) := by
      unfold omegaU; rw [zpow_one_sub_eq_inv_pow hN]; field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
    rw [hω_eq] at hv_en_bd
    have h2 := mul_le_mul_of_nonneg_left hv_en_bd (le_of_lt hC0_pos)
    linarith
  -- Relate H^{N-1}(G ∩ B(x₀, r₀)) to H^{N-1}((f '' E) ∩ B(x₀, r₀)) + wall terms
  have hG_meas_le : (hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ r₀)).toReal ≤
      (hausdorffEuc (N - 1) ((f '' E) ∩ Metric.ball x₀ r₀)).toReal +
        C_wall * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1) := by
    have hsub : G ∩ Metric.ball x₀ r₀ ⊆ ((f '' E) ∩ Metric.ball x₀ r₀) ∪ Γρ ∪ Γs30 := by
      rintro z ⟨((h1 | h2) | h3), hzB⟩
      · exact Or.inl (Or.inl ⟨h1, hzB⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hle1 : hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ r₀) ≤
        hausdorffEuc (N - 1) ((f '' E) ∩ Metric.ball x₀ r₀) +
          (hausdorffEuc (N - 1) Γρ + hausdorffEuc (N - 1) Γs30) := by
      rw [← add_assoc]
      exact le_trans (measure_mono hsub) (le_trans (measure_union_le _ _)
        (add_le_add (measure_union_le _ _) le_rfl))
    have hsum_wall : hausdorffEuc (N - 1) Γρ + hausdorffEuc (N - 1) Γs30 ≤
        ENNReal.ofReal (C_wall * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) := by
      calc hausdorffEuc (N - 1) Γρ + hausdorffEuc (N - 1) Γs30
          ≤ ENNReal.ofReal (unitSphereArea N * (10 : ℝ) ^ (N - 1) * C₀ *
              (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) +
            ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_s *
              (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) :=
            add_le_add hΓρ_meas hΓs_meas
        _ = ENNReal.ofReal (C_wall * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            dsimp only [C_wall]; congr 1; ring
    have hle2 := le_trans hle1 (add_le_add le_rfl hsum_wall)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_of_lt hL_fin, ENNReal.ofReal_ne_top⟩) hle2
    rw [ENNReal.toReal_add (ne_of_lt hL_fin) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by dsimp only [C_wall]; positivity)] at hto
    exact hto
  -- Cancel the identical outer piece (E ∩ (B(x₀, r₀) \ D)) = ((f '' E) ∩ (B(x₀, r₀) \ D))
  have hD_meas : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD_sub : D ⊆ Metric.ball x₀ r₀ := Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith)
  have hE_split : (hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀)).toReal =
      (hausdorffEuc (N - 1) (E ∩ D)).toReal + (hausdorffEuc (N - 1) ((E ∩ Metric.ball x₀ r₀) \ D)).toReal := by
    have h1 : E ∩ Metric.ball x₀ r₀ = (E ∩ D) ∪ ((E ∩ Metric.ball x₀ r₀) \ D) := by
      ext z; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      by_cases hzD : z ∈ D
      · exact ⟨fun h => Or.inl ⟨h.1, hzD⟩, fun h => h.elim (fun a => ⟨a.1, hD_sub a.2⟩) (fun a => a.1)⟩
      · exact ⟨fun h => Or.inr ⟨h, hzD⟩, fun h => h.elim (fun a => absurd a.2 hzD) (fun a => a.1)⟩
    have hdisj : Disjoint (E ∩ D) ((E ∩ Metric.ball x₀ r₀) \ D) :=
      Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
    have hmeas_out : MeasurableSet ((E ∩ Metric.ball x₀ r₀) \ D) := by
      obtain ⟨_, FE, hFE, hEF⟩ := hE_cl
      have heq : (E ∩ Metric.ball x₀ r₀) \ D = (FE ∩ Metric.ball x₀ r₀) \ D := by
        rw [hEF, inter_assoc, inter_self]
      rw [heq]; exact (hFE.measurableSet.inter Metric.isOpen_ball.measurableSet).diff hD_meas
    have hfin1 : hausdorffEuc (N - 1) (E ∩ D) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right E hD_sub)) hE_fin)
    have hfin2 : hausdorffEuc (N - 1) ((E ∩ Metric.ball x₀ r₀) \ D) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) hE_fin)
    conv_lhs => rw [h1, measure_union hdisj hmeas_out, ENNReal.toReal_add hfin1 hfin2]
  have hL_split : (hausdorffEuc (N - 1) ((f '' E) ∩ Metric.ball x₀ r₀)).toReal =
      (hausdorffEuc (N - 1) ((f '' E) ∩ D)).toReal + (hausdorffEuc (N - 1) (((f '' E) ∩ Metric.ball x₀ r₀) \ D)).toReal := by
    have h1 : (f '' E) ∩ Metric.ball x₀ r₀ = ((f '' E) ∩ D) ∪ (((f '' E) ∩ Metric.ball x₀ r₀) \ D) := by
      ext z; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      by_cases hzD : z ∈ D
      · exact ⟨fun h => Or.inl ⟨h.1, hzD⟩, fun h => h.elim (fun a => ⟨a.1, hD_sub a.2⟩) (fun a => a.1)⟩
      · exact ⟨fun h => Or.inr ⟨h, hzD⟩, fun h => h.elim (fun a => absurd a.2 hzD) (fun a => a.1)⟩
    have hdisj : Disjoint ((f '' E) ∩ D) (((f '' E) ∩ Metric.ball x₀ r₀) \ D) :=
      Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
    have hmeas_out : MeasurableSet (((f '' E) ∩ Metric.ball x₀ r₀) \ D) := by
      obtain ⟨_, FL, hFL, hLF⟩ := hL_cl
      have heq : ((f '' E) ∩ Metric.ball x₀ r₀) \ D = (FL ∩ Metric.ball x₀ r₀) \ D := by
        rw [hLF, inter_assoc, inter_self]
      rw [heq]; exact (hFL.measurableSet.inter Metric.isOpen_ball.measurableSet).diff hD_meas
    have hfin1 : hausdorffEuc (N - 1) ((f '' E) ∩ D) ≠ ⊤ := hL_top
    have hfin2 : hausdorffEuc (N - 1) (((f '' E) ∩ Metric.ball x₀ r₀) \ D) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) hL_fin)
    conv_lhs => rw [h1, measure_union hdisj hmeas_out, ENNReal.toReal_add hfin1 hfin2]
  have hout_eq : ((f '' E) ∩ Metric.ball x₀ r₀) \ D = (E ∩ Metric.ball x₀ r₀) \ D := by
    ext z; simp only [Set.mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨⟨hzL, hzB⟩, hnotD⟩; exact ⟨⟨((Set.ext_iff.mp hL_diffD z).mp ⟨hzL, hnotD⟩).1, hzB⟩, hnotD⟩
    · rintro ⟨⟨hzE, hzB⟩, hnotD⟩; exact ⟨⟨((Set.ext_iff.mp hL_diffD z).mpr ⟨hzE, hnotD⟩).1, hzB⟩, hnotD⟩
  -- Combine into final inequality!
  have hreal_bd : (hausdorffEuc (N - 1) (E ∩ D)).toReal ≤
      (hausdorffEuc (N - 1) ((f '' E) ∩ D)).toReal +
        C_def * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) := by
    have hC1 : CE.C₀ * (1 + ext.C_LL_ext) ≤ C_def := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC2 : C_wall + 1 ≤ C_def := le_trans (le_max_right _ _) (le_max_right _ _)
    have hC_wall_nn : 0 ≤ C_wall := by dsimp only [C_wall]; positivity
    have hdiff_le : (hausdorffEuc (N - 1) (E ∩ D)).toReal - (hausdorffEuc (N - 1) ((f '' E) ∩ D)).toReal ≤
        (CE.C₀ * (1 + ext.C_LL_ext) * omegaU M.u M.K Ω x₀ r₀ +
          C_wall * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) +
          etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) := by
      rw [hE_split] at htrans
      rw [hL_split, hout_eq] at hG_meas_le
      linarith
    have hcoeff : CE.C₀ * (1 + ext.C_LL_ext) * omegaU M.u M.K Ω x₀ r₀ +
        C_wall * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) +
        etaK M.K x₀ r₀ + h.val r₀ ≤
        C_def * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) := by
      nlinarith [mul_nonneg hβ_nn hm_nn]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (le_of_lt hr₀) (N - 1))
    linarith
  have hED_fin : hausdorffEuc (N - 1) (E ∩ D) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right E hD_sub)) hE_fin)
  have hdef_nn : 0 ≤ C_def * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
      etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith [mul_nonneg hβ_nn hm_nn])) (pow_nonneg (le_of_lt hr₀) (N - 1))
  rw [← ENNReal.ofReal_toReal hED_fin, ← ENNReal.ofReal_toReal hL_top,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hdef_nn]
  exact ENNReal.ofReal_le_ofReal hreal_bd

/-! ### Lemma 8.2 (`lem:bad-mass-aux`, Part 1 — Bad-Mass Scaling & Shifting) -/

/-- Ball-containment geometry: `B(x, 9 r / 10) ⊆ B(x₀, 9 r₀ / 10)` implies `r ≤ r₀` and
`B(x, r) ⊆ B(x₀, r₀)`. -/
private lemma ball_subset_of_nine_tenths {N : ℕ} (hN : 2 ≤ N) {x₀ x : Euc N} {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r)
    (hsub : Metric.ball x (9 * r / 10) ⊆ Metric.ball x₀ (9 * r₀ / 10)) :
    dist x x₀ + 9 * r / 10 ≤ 9 * r₀ / 10 ∧ r ≤ r₀ ∧ Metric.ball x r ⊆ Metric.ball x₀ r₀ := by
  have h1 : dist x x₀ + 9 * r / 10 ≤ 9 * r₀ / 10 := by
    by_cases heq : x = x₀
    · rw [heq, dist_self, zero_add]
      let e0 : Euc N := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      by_contra hgt; push Not at hgt
      have hmem : x₀ + (9 * r₀ / 10) • e0 ∈ Metric.ball x₀ (9 * r / 10) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he0, mul_one,
          abs_of_pos (by positivity)]
        exact hgt
      have hout := Metric.mem_ball.mp (hsub (heq ▸ hmem))
      rw [heq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he0, mul_one,
        abs_of_pos (by positivity)] at hout
      linarith
    · have hd_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      let u : Euc N := ‖x - x₀‖⁻¹ • (x - x₀)
      have hu : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
          inv_mul_cancel₀ (ne_of_gt hd_pos)]
      by_contra hgt; push Not at hgt
      let t : ℝ := (9 * r / 10 + (9 * r₀ / 10 - dist x x₀)) / 2
      have ht_pos : 0 < t := by
        have hxB : dist x x₀ < 9 * r₀ / 10 := Metric.mem_ball.mp (hsub (Metric.mem_ball_self (by positivity)))
        dsimp only [t]; linarith
      have ht_lt : t < 9 * r / 10 := by dsimp only [t]; linarith
      have ht_gt : 9 * r₀ / 10 - dist x x₀ < t := by dsimp only [t]; linarith
      have hmem : x + t • u ∈ Metric.ball x (9 * r / 10) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu, mul_one,
          abs_of_pos ht_pos]
        exact ht_lt
      have hout := Metric.mem_ball.mp (hsub hmem)
      rw [dist_eq_norm] at hout
      rw [dist_eq_norm] at ht_gt
      have hvec : x + t • u - x₀ = (1 + t * ‖x - x₀‖⁻¹) • (x - x₀) := by
        dsimp only [u]; rw [add_smul, one_smul, smul_smul]; abel
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul, mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hd_pos), mul_one] at hout
      linarith
  have hr_le : r ≤ r₀ := by linarith [dist_nonneg (x := x) (y := x₀)]
  refine ⟨h1, hr_le, fun z hz => ?_⟩
  rw [Metric.mem_ball] at hz ⊢
  linarith [dist_triangle z x x₀]

set_option maxHeartbeats 1200000 in
/-- **Lemma 8.2 (`lem:bad-mass-aux`, Part 1 — Bad-Mass Scaling & Shifting)**:
Uniform scaling/shifting bound for `m_K(x, r)` when `r ≥ γ r₀` and `B(x, 9r/10) ⊆ B(x₀, 9r₀/10)`. -/
theorem lemma_8_2_bad_mass_scale {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ C_mscale : ℝ, 1 ≤ C_mscale ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        ∃ eps0_mass : ℝ, 0 < eps0_mass ∧ eps0_mass ≤ barEpsFlat hN ext ∧
          ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
            (x₀ x : Euc N) (r₀ r : ℝ) (E F : Set (Euc N)),
            0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
            betaK M.K x₀ r₀ + etaK M.K x₀ r₀ ≤ eps0_mass →
            h.val r₀ ≤ ext.eps_Ahlf →
            x ∈ M.K ∩ Metric.ball x₀ (9 * r₀ / 10) →
            γ * r₀ ≤ r → Metric.ball x (9 * r / 10) ⊆ Metric.ball x₀ (9 * r₀ / 10) →
            IsMinSepExt M.K E x₀ r₀ → IsMinSepExt M.K F x r →
            badMass M.K F (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x r ≤
              C_mscale * (r₀ / r) ^ (N - 1) *
                (badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
                 etaK M.K x₀ r₀) := by
  obtain ⟨C_flat_N, hC_flat_ge, hEtaScale⟩ := lemma_6_4_eta_scale hN ext
  set τ := stopTau hN ext
  set τ₁ := stopTau1 hN ext
  set Mstop := stopM hN ext
  have hτ_pos : 0 < τ := stopTau_pos hN ext
  have hτ₁_pos : 0 < τ₁ := stopTau1_pos hN ext
  have hM_pos : 0 < Mstop := stopM_pos hN ext
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  let C_mscale : ℝ := max 1 (ext.C_Ahlf * (4 : ℝ) ^ (N - 1) *
    max ext.C_Ahlf ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N))
  refine ⟨C_mscale, le_max_left _ _, ?_⟩
  intro γ hγ_pos hγ_le
  let denom : ℝ := 2 * γ⁻¹ + C_flat_N * γ ^ (1 - (N : ℤ))
  have hdenom_ge1 : 1 ≤ denom := by
    dsimp only [denom]
    have h1 : 1 ≤ γ⁻¹ := one_le_inv₀ hγ_pos |>.mpr hγ_le
    have h2 : 0 ≤ C_flat_N * γ ^ (1 - (N : ℤ)) := mul_nonneg (by linarith) (zpow_nonneg (le_of_lt hγ_pos) _)
    linarith
  let eps0_mass : ℝ := barEpsFlat hN ext / denom
  have heps0_pos : 0 < eps0_mass := div_pos (barEpsFlat_pos hN ext) (by linarith)
  have heps0_le : eps0_mass ≤ barEpsFlat hN ext :=
    div_le_self (le_of_lt (barEpsFlat_pos hN ext)) hdenom_ge1
  refine ⟨eps0_mass, heps0_pos, heps0_le, ?_⟩
  intro Ω h M x₀ x r₀ r E F hr₀ hx₀ hB hsmall hh hx hγr hsub9 hE hF
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hγ_pos hr₀) hγr
  obtain ⟨_, hr_le, hBr_sub⟩ := ball_subset_of_nine_tenths hN hr₀ hr_pos hsub9
  have hβ_nn : 0 ≤ betaK M.K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hη_nn : 0 ≤ etaK M.K x₀ r₀ := etaK_nonneg hr₀
  have hbar_le100 : barEpsFlat hN ext ≤ 1 / 100 := by
    have h1 : barEpsFlat hN ext ≤ τ / (400 * Mstop) := min_le_left _ _
    have h2 : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
    have h3 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have h4 : τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 := by
      calc τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / (400 * Mstop) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h5 : (10 : ℝ) ^ (-10 : ℤ) / 400 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 1: Apply Lemma 6.4 to bound etaK M.K x r and betaK M.K x r + etaK M.K x r ≤ barEpsFlat
  let r₀x : ℝ := max r (r₀ / 10)
  have hr₀x_sub : Metric.ball x r₀x ⊆ Metric.ball x₀ r₀ := by
    by_cases hcase : r ≤ r₀ / 10
    · have : r₀x = r₀ / 10 := max_eq_right hcase
      rw [this]; intro z hz; rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z x x₀, Metric.mem_ball.mp hx.2]
    · have : r₀x = r := max_eq_left (le_of_not_ge hcase)
      rwa [this]
  obtain ⟨_, _, _, _, hKE, _, _, _⟩ := hE.1
  have hxE : x ∈ E := hKE ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩
  have hx₀E : x₀ ∈ E := hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩
  have hβE_eq : betaK E x₀ r₀ = betaK M.K x₀ r₀ := betaK_minSepExt_eq hN hr₀ hx₀ hE
  have hβE_chain : ∀ t : ℝ, r ≤ t → t ≤ r₀x → betaK E x t ≤ 1 / 8 := by
    intro t hrt htr₀x
    have ht_pos : 0 < t := lt_of_lt_of_le hr_pos hrt
    have hBt_sub : Metric.ball x t ⊆ Metric.ball x₀ r₀ := (Metric.ball_subset_ball htr₀x).trans hr₀x_sub
    have h1 := betaK_shift_le hN ht_pos hr₀ hxE hx₀E hBt_sub
    rw [hβE_eq] at h1
    have h2 : 2 * r₀ / t ≤ 2 * γ⁻¹ := by
      rw [div_le_iff₀ ht_pos]
      have hmul : 2 * γ⁻¹ * t ≥ 2 * γ⁻¹ * (γ * r₀) := mul_le_mul_of_nonneg_left (le_trans hγr hrt) (by positivity)
      have hsimp : 2 * γ⁻¹ * (γ * r₀) = 2 * r₀ := by field_simp [ne_of_gt hγ_pos]
      linarith
    have h3 : 2 * γ⁻¹ * betaK M.K x₀ r₀ ≤ barEpsFlat hN ext := by
      have hβle : betaK M.K x₀ r₀ ≤ eps0_mass := by linarith
      calc 2 * γ⁻¹ * betaK M.K x₀ r₀ ≤ 2 * γ⁻¹ * (barEpsFlat hN ext / denom) :=
            mul_le_mul_of_nonneg_left hβle (by positivity)
        _ ≤ denom * (barEpsFlat hN ext / denom) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt heps0_pos)
            dsimp only [denom]; linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C_flat_N) (zpow_nonneg (le_of_lt hγ_pos) (1 - (N : ℤ)))]
        _ = barEpsFlat hN ext := mul_div_cancel₀ _ (by linarith)
    calc betaK E x t ≤ (2 * r₀ / t) * betaK M.K x₀ r₀ := h1
      _ ≤ (2 * γ⁻¹) * betaK M.K x₀ r₀ := mul_le_mul_of_nonneg_right h2 hβ_nn
      _ ≤ barEpsFlat hN ext := h3
      _ ≤ 1 / 8 := by linarith
  have hK_fin : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x₀ r₀) ∩ Metric.ball x₀ r₀) < ⊤ := by
    rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  have hη_scale : etaK M.K x r ≤ C_flat_N * (r₀ / r) ^ (N - 1) * etaK M.K x₀ r₀ := by
    have h1 := hEtaScale (M.K ∩ Metric.ball x₀ r₀) E x₀ x r₀ r₀x r hr₀
      (isRelClosedIn_inter_ball M.hK_closed hB) (isCoral_inter_ball M.hK_coral)
      ⟨hx₀, Metric.mem_ball_self hr₀⟩
      (by rw [betaK_eq_inter_ball M.K x₀ r₀ subset_rfl]; linarith)
      hK_fin ((isMinSepExt_inter_ball subset_rfl).mpr hE)
      ⟨⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩, hx.2⟩
      (le_max_right _ _) hr₀x_sub hr_pos (le_max_left _ _) hβE_chain
    rwa [etaK_eq_inter_ball M.K x r hBr_sub, etaK_eq_inter_ball M.K x₀ r₀ subset_rfl] at h1
  have hβ_x_le : betaK M.K x r ≤ (2 * γ⁻¹) * betaK M.K x₀ r₀ := by
    have h1 := betaK_shift_le hN hr_pos hr₀ hx.1 hx₀ hBr_sub
    have h2 : 2 * r₀ / r ≤ 2 * γ⁻¹ := by
      rw [div_le_iff₀ hr_pos]
      have hmul := mul_le_mul_of_nonneg_left hγr (by positivity : (0 : ℝ) ≤ 2 * γ⁻¹)
      have hsimp : 2 * γ⁻¹ * (γ * r₀) = 2 * r₀ := by field_simp [ne_of_gt hγ_pos]
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hβ_nn)
  have hflat_xr : betaK M.K x r + etaK M.K x r ≤ barEpsFlat hN ext := by
    have hr0r_le : (r₀ / r) ^ (N - 1) ≤ γ ^ (1 - (N : ℤ)) := by
      rw [zpow_one_sub_eq_inv_pow hN, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ hr_pos]
      have hmul := mul_le_mul_of_nonneg_left hγr (inv_nonneg.mpr (le_of_lt hγ_pos))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hγ_pos), one_mul] at hmul
    have hη_le : etaK M.K x r ≤ C_flat_N * γ ^ (1 - (N : ℤ)) * etaK M.K x₀ r₀ :=
      le_trans hη_scale (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr0r_le (by linarith)) hη_nn)
    have hsum1 : betaK M.K x r + etaK M.K x r ≤ denom * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := by
      dsimp only [denom]
      have h1 : 0 ≤ C_flat_N * γ ^ (1 - (N : ℤ)) := mul_nonneg (by linarith) (zpow_nonneg (le_of_lt hγ_pos) _)
      have h2 : 0 ≤ 2 * γ⁻¹ := by positivity
      nlinarith
    calc betaK M.K x r + etaK M.K x r ≤ denom * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := hsum1
      _ ≤ denom * eps0_mass := mul_le_mul_of_nonneg_left hsmall (by linarith)
      _ = barEpsFlat hN ext := mul_div_cancel₀ _ (by linarith)
  -- Step 2: Apply Lemma 7.2(1) to (E, x₀, r₀) and Lemma 7.2(2) to (F, x, r)
  have hflat_x0 : betaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ + etaK (M.K ∩ Metric.ball x₀ r₀) x₀ r₀ ≤
      barEpsFlat hN ext := by
    rw [betaK_eq_inter_ball M.K x₀ r₀ subset_rfl, etaK_eq_inter_ball M.K x₀ r₀ subset_rfl]
    linarith
  have h72_E := (lemma_7_2_geom_fn hN ext hr₀ (isRelClosedIn_inter_ball M.hK_closed hB)
    (isCoral_inter_ball M.hK_coral) ⟨hx₀, Metric.mem_ball_self hr₀⟩ hK_fin hflat_x0
    ((isMinSepExt_inter_ball subset_rfl).mpr hE)).1
  have hK_fin_xr : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x r) ∩ Metric.ball x r) < ⊤ := by
    rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x r hr_pos (hBr_sub.trans hB)
      (le_trans (h.mono r r₀ hr_pos hr_le) hh)).2.1 ENNReal.ofReal_lt_top
  have hflat_xr_loc : betaK (M.K ∩ Metric.ball x r) x r + etaK (M.K ∩ Metric.ball x r) x r ≤
      barEpsFlat hN ext := by
    rwa [betaK_eq_inter_ball M.K x r subset_rfl, etaK_eq_inter_ball M.K x r subset_rfl]
  obtain ⟨_, ι, hι_cnt, xB, rB, _, _, _, hrB_loc, hpair, _, hbad_cov_loc, _, _, _, _, _, _, _, _⟩ :=
    lemma_7_2_geom_fn hN ext hr_pos (isRelClosedIn_inter_ball M.hK_closed (hBr_sub.trans hB))
      (isCoral_inter_ball M.hK_coral) ⟨hx.1, Metric.mem_ball_self hr_pos⟩ hK_fin_xr hflat_xr_loc
      ((isMinSepExt_inter_ball subset_rfl).mpr hF)
  -- Translate stoppingRadius / badRegion from localized K back to M.K
  have hσ_eq_r : ∀ y ∈ Metric.ball x (9 * r / 10),
      stoppingRadius (M.K ∩ Metric.ball x r) F τ τ₁ r y = stoppingRadius M.K F τ τ₁ r y := by
    intro y hyB
    have hgood : ∀ t, 0 < t → t ≤ r / 10 →
        (IsGoodBall (M.K ∩ Metric.ball x r) F τ τ₁ y t ↔ IsGoodBall M.K F τ τ₁ y t) := by
      intro t ht ht_le
      have hBt : Metric.ball y t ⊆ Metric.ball x r := fun z hz => by
        rw [Metric.mem_ball] at hz hyB ⊢; linarith [dist_triangle z y x]
      have hdiff : (F ∩ Metric.ball y t) \ (M.K ∩ Metric.ball x r) = (F ∩ Metric.ball y t) \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBt h2⟩⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
      unfold IsGoodBall; rw [betaK_eq_inter_ball M.K y t hBt, hdiff]
    unfold stoppingRadius; congr 1; congr 1; ext s; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mp (h3 t hst ht)⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mpr (h3 t hst ht)⟩⟩
  have hσ_eq_r0 : ∀ y ∈ Metric.ball x₀ (9 * r₀ / 10),
      stoppingRadius (M.K ∩ Metric.ball x₀ r₀) E τ τ₁ r₀ y = stoppingRadius M.K E τ τ₁ r₀ y := by
    intro y hyB
    have hgood : ∀ t, 0 < t → t ≤ r₀ / 10 →
        (IsGoodBall (M.K ∩ Metric.ball x₀ r₀) E τ τ₁ y t ↔ IsGoodBall M.K E τ τ₁ y t) := by
      intro t ht ht_le
      have hBt : Metric.ball y t ⊆ Metric.ball x₀ r₀ := fun z hz => by
        rw [Metric.mem_ball] at hz hyB ⊢; linarith [dist_triangle z y x₀]
      have hdiff : (E ∩ Metric.ball y t) \ (M.K ∩ Metric.ball x₀ r₀) = (E ∩ Metric.ball y t) \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBt h2⟩⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
      unfold IsGoodBall; rw [betaK_eq_inter_ball M.K y t hBt, hdiff]
    unfold stoppingRadius; congr 1; congr 1; ext s; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mp (h3 t hst ht)⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mpr (h3 t hst ht)⟩⟩
  have hbad_eq_r : badRegion (M.K ∩ Metric.ball x r) F τ τ₁ Mstop x r =
      badRegion M.K F τ τ₁ Mstop x r := by
    unfold badRegion; ext z; simp only [mem_inter_iff, mem_iUnion]; constructor
    · rintro ⟨hzB, y, ⟨⟨hyK, _⟩, hy9⟩, hσ, hzy⟩
      rw [hσ_eq_r y hy9] at hσ hzy; exact ⟨hzB, y, ⟨hyK, hy9⟩, hσ, hzy⟩
    · rintro ⟨hzB, y, ⟨hyK, hy9⟩, hσ, hzy⟩
      exact ⟨hzB, y, ⟨⟨hyK, Metric.ball_subset_ball (by linarith) hy9⟩, hy9⟩,
        by rwa [hσ_eq_r y hy9], by rwa [hσ_eq_r y hy9]⟩
  have hbad_cov : badRegion M.K F τ τ₁ Mstop x r ⊆ ⋃ i, Metric.ball (xB i) (4 * rB i) := by
    rwa [← hbad_eq_r]
  have hrB : ∀ i, xB i ∈ M.K ∩ Metric.ball x (9 * r / 10) ∧
      rB i = Mstop * stoppingRadius M.K F τ τ₁ r (xB i) ∧ 0 < rB i ∧ rB i ≤ r / 200 := fun i => by
    have hi := hrB_loc i
    exact ⟨⟨hi.1.1.1, hi.1.2⟩, by rw [← hσ_eq_r (xB i) hi.1.2]; exact hi.2.1, hi.2.2.1, hi.2.2.2⟩
  -- Step 3: Split ι into I1 := { i | σ_F(xB i) ≤ σ_E(xB i) } and I2 := I1ᶜ
  let I1 : Set ι := { i | stoppingRadius M.K F τ τ₁ r (xB i) ≤ stoppingRadius M.K E τ τ₁ r₀ (xB i) }
  have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
  have hI1_sum : ∑' i : I1, ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
      ENNReal.ofReal (ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1)) := by
    have hK_fin0 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₀) < ⊤ :=
      lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
    have hbad_fin0 : hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀) < ⊤ :=
      lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K fun y hy => hy.1)) hK_fin0
    have hterm : ∀ i : I1, ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
        ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xB i.val) (rB i.val)) := by
      intro i
      have hBi_sub : Metric.ball (xB i.val) (rB i.val) ⊆ Metric.ball x₀ r₀ := fun z hz => hBr_sub (by
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z (xB i.val) x, Metric.mem_ball.mp (hrB i.val).1.2, (hrB i.val).2.2.2])
      have hahlf := (ext.ahlfors_regularity M (xB i.val) (rB i.val) (hrB i.val).2.2.1
        (hBi_sub.trans hB) (le_trans (h.mono (rB i.val) r₀ (hrB i.val).2.2.1 (by linarith [(hrB i.val).2.2.2])) hh)).2.2
        (hrB i.val).1.1
      have hfin_i : hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBi_sub)) hK_fin0)
      have h1 : (rB i.val) ^ (N - 1) ≤ ext.C_Ahlf * (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val))).toReal := by
        have := mul_le_mul_of_nonneg_left hahlf (le_of_lt hCA_pos)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hCA_pos), one_mul] at this
        exact this
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      calc ENNReal.ofReal ((rB i.val) ^ (N - 1))
          ≤ ENNReal.ofReal (ext.C_Ahlf * (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val))).toReal) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i.val) (rB i.val)) := by
            rw [ENNReal.ofReal_mul (le_of_lt hCA_pos), ENNReal.ofReal_toReal hfin_i]
    have hsub_bad0 : (⋃ i : I1, Metric.ball (xB i.val) (rB i.val)) ⊆ badRegion M.K E τ τ₁ Mstop x₀ r₀ := by
      intro z hz
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
      have hBi_sub : Metric.ball (xB i.val) (rB i.val) ⊆ Metric.ball x₀ r₀ := fun w hw => hBr_sub (by
        rw [Metric.mem_ball] at hw ⊢
        linarith [dist_triangle w (xB i.val) x, Metric.mem_ball.mp (hrB i.val).1.2, (hrB i.val).2.2.2])
      have hσF_pos : 0 < stoppingRadius M.K F τ τ₁ r (xB i.val) := by nlinarith [(hrB i.val).2.1, (hrB i.val).2.2.1]
      have hσE_pos : 0 < stoppingRadius M.K E τ τ₁ r₀ (xB i.val) := lt_of_lt_of_le hσF_pos i.2
      have hrB_le : rB i.val ≤ Mstop * stoppingRadius M.K E τ τ₁ r₀ (xB i.val) := by
        rw [(hrB i.val).2.1]; exact mul_le_mul_of_nonneg_left i.2 (le_of_lt hM_pos)
      refine ⟨hBi_sub hzi, mem_iUnion₂.mpr ⟨xB i.val, ⟨(hrB i.val).1.1, hsub9 (hrB i.val).1.2⟩,
        mem_iUnion.mpr ⟨hσE_pos, Metric.ball_subset_ball hrB_le hzi⟩⟩⟩
    have hdisj_sub : Pairwise (fun i j : I1 =>
        Disjoint (Metric.ball (xB i.val) (rB i.val)) (Metric.ball (xB j.val) (rB j.val))) :=
      fun i j hij => hpair (fun h => hij (Subtype.ext h))
    have hm_eq0 : (hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀)).toReal =
        badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1) := by
      unfold badMass; rw [zpow_one_sub_eq_inv_pow hN]; field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
    calc ∑' i : I1, ENNReal.ofReal ((rB i.val) ^ (N - 1))
        ≤ ∑' i : I1, ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xB i.val) (rB i.val)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal ext.C_Ahlf * ∑' i : I1, ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xB i.val) (rB i.val)) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (⋃ i : I1, Metric.ball (xB i.val) (rB i.val)) := by
          rw [measure_iUnion hdisj_sub (fun _ => measurableSet_ball)]
      _ ≤ ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (badRegion M.K E τ τ₁ Mstop x₀ r₀) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_bad0) zero_le
      _ = ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀) := by
          have hopen : IsOpen (badRegion M.K E τ τ₁ Mstop x₀ r₀) := by
            unfold badRegion
            exact Metric.isOpen_ball.inter (isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
          rw [Measure.restrict_apply hopen.measurableSet, inter_comm]
      _ = ENNReal.ofReal (ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1)) := by
          rw [← ENNReal.ofReal_toReal (ne_of_lt hbad_fin0), hm_eq0, ← ENNReal.ofReal_mul (le_of_lt hCA_pos), mul_assoc]
  have hI2_sum : ∑' i : (I1ᶜ : Set ι), ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
      ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
    obtain ⟨_, _, _, _, _, _, _, hF_diff_fin⟩ := hF.1
    have hFK_eq : (hausdorffEuc (N - 1) (F \ M.K)).toReal = etaK M.K x r * r ^ (N - 1) := by
      have h1 := hF.2; rw [zpow_one_sub_eq_inv_pow hN] at h1
      calc (hausdorffEuc (N - 1) (F \ M.K)).toReal
          = ((r ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (F \ M.K)).toReal) * r ^ (N - 1) := by
              field_simp [ne_of_gt (pow_pos hr_pos (N - 1))]
        _ = etaK M.K x r * r ^ (N - 1) := by rw [h1]
    have hterm : ∀ i : (I1ᶜ : Set ι), ENNReal.ofReal ((rB i.val) ^ (N - 1)) ≤
        ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
          ((hausdorffEuc (N - 1)).restrict (F \ M.K)) (Metric.ball (xB i.val) (rB i.val)) := by
      intro i
      have hlt : stoppingRadius M.K E τ τ₁ r₀ (xB i.val) < stoppingRadius M.K F τ τ₁ r (xB i.val) :=
        lt_of_not_ge i.2
      set σF := stoppingRadius M.K F τ τ₁ r (xB i.val)
      set σE := stoppingRadius M.K E τ τ₁ r₀ (xB i.val)
      have hσF_pos : 0 < σF := by nlinarith [(hrB i.val).2.1, (hrB i.val).2.2.1]
      have hσF_le : σF ≤ r / 200 := by nlinarith [(hrB i.val).2.1, (hrB i.val).2.2.2]
      let s : ℝ := max ((σE + σF) / 2) (σF / 2)
      have hs_gt_E : σE < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hs_lt_F : s < σF := max_lt (by linarith) (by linarith)
      have hs_ge_half : σF / 2 ≤ s := le_max_right _ _
      have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge_half
      -- Since s < σF = sInf { s' | ... }, ∃ t ∈ [s, r/10] with ¬ IsGoodBall M.K F τ τ₁ (xB i) t
      have hnot_all : ¬ ∀ t : ℝ, s ≤ t → t ≤ r / 10 → IsGoodBall M.K F τ τ₁ (xB i.val) t := by
        intro hall
        have hmem : s ∈ { s' : ℝ | 0 < s' ∧ s' ≤ r / 10 ∧
            ∀ t : ℝ, s' ≤ t → t ≤ r / 10 → IsGoodBall M.K F τ τ₁ (xB i.val) t } ∪ {r / 10} :=
          Or.inl ⟨hs_pos, by linarith, hall⟩
        have hbdd : BddBelow ({ s' : ℝ | 0 < s' ∧ s' ≤ r / 10 ∧
            ∀ t : ℝ, s' ≤ t → t ≤ r / 10 → IsGoodBall M.K F τ τ₁ (xB i.val) t } ∪ {r / 10}) :=
          ⟨0, by rintro u (⟨hu, _⟩ | rfl); exact le_of_lt hu; positivity⟩
        have hle : σF ≤ s := csInf_le hbdd hmem
        linarith
      push Not at hnot_all
      obtain ⟨t, hst, ht_le, hnotgood⟩ := hnot_all
      have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
      -- Check t ≤ σF (otherwise by sInf there is s' < t in the set, forcing IsGoodBall at t!)
      have ht_le_σF : t ≤ σF := by
        by_contra hgt; push Not at hgt
        have hne : ({ s' : ℝ | 0 < s' ∧ s' ≤ r / 10 ∧
            ∀ u : ℝ, s' ≤ u → u ≤ r / 10 → IsGoodBall M.K F τ τ₁ (xB i.val) u } ∪ {r / 10}).Nonempty :=
          ⟨r / 10, Or.inr rfl⟩
        obtain ⟨s', hs'_mem, hs'_lt⟩ := exists_lt_of_csInf_lt hne hgt
        rcases hs'_mem with ⟨_, _, hs'_good⟩ | rfl
        · exact hnotgood (hs'_good t (le_of_lt hs'_lt) ht_le)
        · linarith
      -- Since σE < t ≤ r/10 ≤ r₀/10, Lemma 7.2(1) at (E, x₀, r₀) gives betaK M.K (xB i) t ≤ τ!
      have hβ_good : betaK M.K (xB i.val) t ≤ τ := by
        have hx9 : xB i.val ∈ Metric.ball x₀ (9 * r₀ / 10) := hsub9 (hrB i.val).1.2
        have h1 := (h72_E (xB i.val) ⟨⟨(hrB i.val).1.1, Metric.ball_subset_ball (by linarith) hx9⟩, hx9⟩
          t (by rw [hσ_eq_r0 (xB i.val) hx9]; linarith) (by linarith)).1
        have hBt : Metric.ball (xB i.val) t ⊆ Metric.ball x₀ r₀ := fun z hz => by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xB i.val) x₀, Metric.mem_ball.mp hx9]
        rwa [betaK_eq_inter_ball M.K (xB i.val) t hBt] at h1
      -- Hence the area condition in IsGoodBall must fail!
      have hsep_fail : τ₁ < t ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K)).toReal := by
        unfold IsGoodBall at hnotgood; push Not at hnotgood; exact hnotgood hβ_good
      rw [zpow_one_sub_eq_inv_pow hN] at hsep_fail
      have ht_bd : t ^ (N - 1) ≤ τ₁⁻¹ * (hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K)).toReal := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hsep_fail) (pow_nonneg (le_of_lt ht_pos) (N - 1))
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ht_pos)), one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hτ₁_pos))
        have hl : τ₁⁻¹ * (t ^ (N - 1) * τ₁) = t ^ (N - 1) := by field_simp [ne_of_gt hτ₁_pos]
        linarith
      have hrB_le_2Mt : rB i.val ≤ 2 * Mstop * t := by
        rw [(hrB i.val).2.1]; nlinarith
      have hrB_pow : (rB i.val) ^ (N - 1) ≤ (2 * Mstop) ^ (N - 1) * τ₁⁻¹ *
          (hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K)).toReal := by
        calc (rB i.val) ^ (N - 1) ≤ (2 * Mstop * t) ^ (N - 1) :=
              pow_le_pow_left₀ (le_of_lt (hrB i.val).2.2.1) hrB_le_2Mt _
          _ = (2 * Mstop) ^ (N - 1) * t ^ (N - 1) := mul_pow _ _ _
          _ ≤ (2 * Mstop) ^ (N - 1) * (τ₁⁻¹ * (hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K)).toReal) :=
              mul_le_mul_of_nonneg_left ht_bd (by positivity)
          _ = (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * (hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K)).toReal := by ring
      have hfin_i : hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hF_diff_fin)
      have ht_le_rB : t ≤ rB i.val := by rw [(hrB i.val).2.1]; nlinarith
      have hsub_i : (F ∩ Metric.ball (xB i.val) t) \ M.K ⊆ Metric.ball (xB i.val) (rB i.val) ∩ (F \ M.K) :=
        fun z ⟨⟨hzF, hzB⟩, hzK⟩ => ⟨Metric.ball_subset_ball ht_le_rB hzB, hzF, hzK⟩
      rw [Measure.restrict_apply measurableSet_ball]
      calc ENNReal.ofReal ((rB i.val) ^ (N - 1))
          ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ *
              (hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K)).toReal) :=
            ENNReal.ofReal_le_ofReal hrB_pow
        _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
              hausdorffEuc (N - 1) ((F ∩ Metric.ball (xB i.val) t) \ M.K) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_i]
        _ ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
              hausdorffEuc (N - 1) (Metric.ball (xB i.val) (rB i.val) ∩ (F \ M.K)) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub_i) zero_le
    have hdisj_sub : Pairwise (fun i j : (I1ᶜ : Set ι) =>
        Disjoint (Metric.ball (xB i.val) (rB i.val)) (Metric.ball (xB j.val) (rB j.val))) :=
      fun i j hij => hpair (fun h => hij (Subtype.ext h))
    have hη_r_bd : etaK M.K x r * r ^ (N - 1) ≤ C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hη_scale (pow_nonneg (le_of_lt hr_pos) (N - 1))
      have hsimp : C_flat_N * (r₀ / r) ^ (N - 1) * etaK M.K x₀ r₀ * r ^ (N - 1) =
          C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
        rw [div_pow]; field_simp [ne_of_gt hr_pos]
      linarith
    calc ∑' i : (I1ᶜ : Set ι), ENNReal.ofReal ((rB i.val) ^ (N - 1))
        ≤ ∑' i : (I1ᶜ : Set ι), ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
            ((hausdorffEuc (N - 1)).restrict (F \ M.K)) (Metric.ball (xB i.val) (rB i.val)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
            ∑' i : (I1ᶜ : Set ι), ((hausdorffEuc (N - 1)).restrict (F \ M.K)) (Metric.ball (xB i.val) (rB i.val)) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
            ((hausdorffEuc (N - 1)).restrict (F \ M.K)) (⋃ i : (I1ᶜ : Set ι), Metric.ball (xB i.val) (rB i.val)) := by
          rw [measure_iUnion hdisj_sub (fun _ => measurableSet_ball)]
      _ ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) * ((hausdorffEuc (N - 1)).restrict (F \ M.K)) Set.univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * (etaK M.K x r * r ^ (N - 1))) := by
          rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (ne_of_lt hF_diff_fin), hFK_eq,
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hη_r_bd (by positivity : (0 : ℝ) ≤ (2 * Mstop) ^ (N - 1) * τ₁⁻¹)
          linarith
  -- Step 4: Bound H^{N-1}(M.K ∩ badRegion M.K F x r) by ∑'_i C_Ahlf * (4 * rB i)^{N-1}
  have hbad_meas : hausdorffEuc (N - 1) (M.K ∩ badRegion M.K F τ τ₁ Mstop x r) ≤
      ENNReal.ofReal (C_mscale * r₀ ^ (N - 1) *
        (badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀)) := by
    have hcov_K : M.K ∩ badRegion M.K F τ τ₁ Mstop x r ⊆ ⋃ i : ι, M.K ∩ Metric.ball (xB i) (4 * rB i) := by
      intro z ⟨hzK, hzB⟩
      obtain ⟨i, hzi⟩ := mem_iUnion.mp (hbad_cov hzB)
      exact mem_iUnion.mpr ⟨i, hzK, hzi⟩
    have hball4 : ∀ i : ι, hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i) (4 * rB i)) ≤
        ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rB i) ^ (N - 1)) := fun i => by
      have h4_sub : Metric.ball (xB i) (4 * rB i) ⊆ Metric.ball x r := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z (xB i) x, Metric.mem_ball.mp (hrB i).1.2, (hrB i).2.2.2]
      have h4_pos : 0 < 4 * rB i := by linarith [(hrB i).2.2.1]
      have hahlf := (ext.ahlfors_regularity M (xB i) (4 * rB i) h4_pos
        ((h4_sub.trans hBr_sub).trans hB)
        (le_trans (h.mono (4 * rB i) r₀ h4_pos (by linarith [(hrB i).2.2.2])) hh)).2.1
      rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)] at hahlf
      exact hahlf
    have hsplit : ∑' i : ι, ENNReal.ofReal ((rB i) ^ (N - 1)) =
        (∑' i : I1, ENNReal.ofReal ((rB i.val) ^ (N - 1))) +
        (∑' i : (I1ᶜ : Set ι), ENNReal.ofReal ((rB i.val) ^ (N - 1))) :=
      ennreal_tsum_split I1 (fun i => ENNReal.ofReal ((rB i) ^ (N - 1)))
    calc hausdorffEuc (N - 1) (M.K ∩ badRegion M.K F τ τ₁ Mstop x r)
        ≤ hausdorffEuc (N - 1) (⋃ i : ι, M.K ∩ Metric.ball (xB i) (4 * rB i)) := measure_mono hcov_K
      _ ≤ ∑' i : ι, hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xB i) (4 * rB i)) := measure_iUnion_le _
      _ ≤ ∑' i : ι, ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rB i) ^ (N - 1)) :=
          tsum_le_tsum hball4
      _ = ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ∑' i : ι, ENNReal.ofReal ((rB i) ^ (N - 1)) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) *
            (ENNReal.ofReal (ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1)) +
             ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1))) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_left (add_le_add hI1_sum hI2_sum) zero_le
      _ ≤ ENNReal.ofReal (C_mscale * r₀ ^ (N - 1) * (badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀)) := by
          have hm_nn := badMass_nonneg (K := M.K) (E := E) (τ := τ) (τ₁ := τ₁) (M := Mstop) (x₀ := x₀) hr₀
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hC1 : ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * ext.C_Ahlf ≤ C_mscale :=
            le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (le_max_right _ _)
          have hC2 : ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N) ≤ C_mscale :=
            le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (le_max_right _ _)
          have hpow_nn : 0 ≤ r₀ ^ (N - 1) := pow_nonneg (le_of_lt hr₀) _
          have h1 : ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ ≤
              C_mscale * badMass M.K E τ τ₁ Mstop x₀ r₀ := mul_le_mul_of_nonneg_right hC1 hm_nn
          have h2 : ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N) * etaK M.K x₀ r₀ ≤
              C_mscale * etaK M.K x₀ r₀ := mul_le_mul_of_nonneg_right hC2 hη_nn
          have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hpow_nn
          linarith
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_meas
  have hm_nn := badMass_nonneg (K := M.K) (E := E) (τ := τ) (τ₁ := τ₁) (M := Mstop) (x₀ := x₀) hr₀
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  unfold badMass
  rw [zpow_one_sub_eq_inv_pow hN]
  calc (r ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (M.K ∩ badRegion M.K F τ τ₁ Mstop x r)).toReal
      ≤ (r ^ (N - 1))⁻¹ * (C_mscale * r₀ ^ (N - 1) * (badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = C_mscale * (r₀ / r) ^ (N - 1) * (badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) := by
        rw [div_pow]; field_simp [ne_of_gt hr_pos]

/-! ### Proposition 8.3 (`prop:mass-decay`) -/

/-- Finite `δ`-net covering of any subset `S ⊆ B(x₀, R)` with universal cardinality bound
`≤ ⌊(4 R / δ)^N⌋ + 1` (by Lebesgue volume packing). -/
private lemma exists_finite_net_ball {N : ℕ} (hN : 2 ≤ N)
    (S : Set (Euc N)) (x₀ : Euc N) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ_le : δ ≤ R)
    (hS : S ⊆ Metric.ball x₀ R) :
    ∃ Y : Finset (Euc N), (Y : Set (Euc N)) ⊆ S ∧
      S ⊆ ⋃ y ∈ Y, Metric.ball y δ ∧
      (Y.card : ℝ) ≤ (4 * R / δ) ^ N := by
  let Mmax : ℕ := Nat.floor ((4 * R / δ) ^ N)
  have hpack : ∀ Y : Finset (Euc N), (Y : Set (Euc N)) ⊆ S →
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → δ ≤ dist y₁ y₂) →
      (Y.card : ℝ) ≤ (4 * R / δ) ^ N := by
    intro Y hYS hsep
    have hdisj : Set.Pairwise (Y : Set (Euc N)) (fun y₁ y₂ => Disjoint (Metric.ball y₁ (δ / 2)) (Metric.ball y₂ (δ / 2))) := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Set.disjoint_left]; intro z hz1 hz2
      have h1 := Metric.mem_ball.mp hz1
      have h2 := Metric.mem_ball.mp hz2
      have h3 := hsep y₁ hy₁ y₂ hy₂ hne
      linarith [dist_triangle y₁ z y₂, dist_comm z y₁]
    have hsub : (⋃ y ∈ Y, Metric.ball y (δ / 2)) ⊆ Metric.ball x₀ (2 * R) := by
      intro z hz
      obtain ⟨y, hyY, hzy⟩ := mem_iUnion₂.mp hz
      rw [Metric.mem_ball] at hzy ⊢
      have hyR : dist y x₀ < R := Metric.mem_ball.mp (hS (hYS hyY))
      linarith [dist_triangle z y x₀]
    have hvol_ball : ∀ (c : Euc N) (t : ℝ), 0 < t →
        volume (Metric.ball c t) = ENNReal.ofReal (t ^ N) * volume (Metric.ball (0 : Euc N) 1) := by
      intro c t ht
      have : Nontrivial (Euc N) := nontrivial_euc hN
      rw [Measure.addHaar_ball volume c (le_of_lt ht), finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow (le_of_lt ht)]
    have hsum_le : (Y.card : ℝ≥0∞) * volume (Metric.ball (0 : Euc N) (δ / 2)) ≤ volume (Metric.ball x₀ (2 * R)) := by
      calc (Y.card : ℝ≥0∞) * volume (Metric.ball (0 : Euc N) (δ / 2))
          = ∑ y ∈ Y, volume (Metric.ball y (δ / 2)) := by
            rw [Finset.sum_congr rfl fun y _ => Measure.addHaar_ball_center volume y (δ / 2),
                Finset.sum_const, nsmul_eq_mul]
        _ = volume (⋃ y ∈ Y, Metric.ball y (δ / 2)) :=
            (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
        _ ≤ volume (Metric.ball x₀ (2 * R)) := measure_mono hsub
    rw [hvol_ball 0 (δ / 2) (by positivity), hvol_ball x₀ (2 * R) (by positivity), ← mul_assoc] at hsum_le
    have hunit_pos : volume (Metric.ball (0 : Euc N) 1) ≠ 0 :=
      ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)
    have hunit_fin : volume (Metric.ball (0 : Euc N) 1) ≠ ⊤ := ne_of_lt measure_ball_lt_top
    have hle_enn : (Y.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ N) ≤ ENNReal.ofReal ((2 * R) ^ N) :=
      (ENNReal.mul_le_mul_iff_left hunit_pos hunit_fin).mp hsum_le
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at hreal
    have hdiv : (2 * R) ^ N / (δ / 2) ^ N = (4 * R / δ) ^ N := by
      rw [← div_pow]; congr 1; field_simp [ne_of_gt hδ]; ring
    rw [← hdiv]
    exact (le_div_iff₀ (by positivity)).mpr hreal
  -- Take a maximal δ-separated finite subset of S by finite induction / Nat.find
  let P : ℕ → Prop := fun n => ∃ Y : Finset (Euc N), (Y : Set (Euc N)) ⊆ S ∧
    (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → δ ≤ dist y₁ y₂) ∧ Y.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hPbdd : ∀ n, P n → n ≤ Mmax := fun n ⟨Y, hYS, hsep, hcard⟩ => by
    rw [← hcard]; exact Nat.le_floor (hpack Y hYS hsep)
  -- Pick maximum n ≤ Mmax satisfying P n
  have hex_max : ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
    let F : Finset ℕ := (Finset.range (Mmax + 1)).filter P
    have hF_ne : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hP0⟩⟩
    obtain ⟨n, hnF, hn_max⟩ := F.exists_max_image id hF_ne
    refine ⟨n, (Finset.mem_filter.mp hnF).2, fun m hm => ?_⟩
    exact hn_max m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbdd m hm)), hm⟩)
  obtain ⟨n, ⟨Y, hYS, hsep, hcard⟩, hmax⟩ := hex_max
  refine ⟨Y, hYS, fun z hzS => ?_, hpack Y hYS hsep⟩
  by_contra hnot
  simp only [mem_iUnion, exists_prop, not_exists, not_and, Metric.mem_ball, not_lt] at hnot
  have hz_notY : z ∉ Y := fun hzY => by
    have := hnot z hzY; rw [dist_self] at this; linarith
  have hY'_sub : ((insert z Y : Finset (Euc N)) : Set (Euc N)) ⊆ S := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwY
    · exact hzS
    · exact hYS hwY
  have hY'_sep : ∀ y₁ ∈ insert z Y, ∀ y₂ ∈ insert z Y, y₁ ≠ y₂ → δ ≤ dist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂ hne
    rcases Finset.mem_insert.mp hy₁ with rfl | hy₁Y <;> rcases Finset.mem_insert.mp hy₂ with rfl | hy₂Y
    · exact absurd rfl hne
    · exact hnot y₂ hy₂Y
    · rw [dist_comm]; exact hnot y₁ hy₁Y
    · exact hsep y₁ hy₁Y y₂ hy₂Y hne
  have hcard' : (insert z Y).card = n + 1 := by rw [Finset.card_insert_of_notMem hz_notY, hcard]
  have := hmax (n + 1) ⟨insert z Y, hY'_sub, hY'_sep, hcard'⟩
  omega

/-- Gluing finitely many Lipschitz deformation competitors supported on pairwise disjoint balls
`B(x_i, r_i) ⊆ B(y, R)` (with `2 r_i < dist x_i x_j` for `i ≠ j`, so their closed balls are
pairwise disjoint) into a single deformation competitor in `B(y, R)`. -/
private lemma glue_deform_competitors {N : ℕ} {ι : Type*}
    {E : Set (Euc N)} {y : Euc N} {R : ℝ}
    (F_I : Finset ι) (c : ι → Euc N) (rad : ι → ℝ)
    (_hrad_pos : ∀ i ∈ F_I, 0 < rad i)
    (hsub : ∀ i ∈ F_I, Metric.ball (c i) (rad i) ⊆ Metric.ball y R)
    (hdisj_cl : ∀ i ∈ F_I, ∀ j ∈ F_I, i ≠ j →
      Disjoint (Metric.closedBall (c i) (rad i)) (Metric.closedBall (c j) (rad j)))
    (f_i : ι → Euc N → Euc N) (K_i : ι → ℝ≥0)
    (hf_lip : ∀ i ∈ F_I, LipschitzWith (K_i i) (f_i i))
    (hf_supp : ∀ i ∈ F_I, closure { z : Euc N | f_i i z ≠ z } ⊆ Metric.ball (c i) (rad i))
    (hf_in : ∀ i ∈ F_I, ∀ z ∈ E ∩ Metric.ball (c i) (rad i), f_i i z ∈ Metric.ball (c i) (rad i)) :
    let f : Euc N → Euc N := fun z =>
      if h : ∃ i ∈ F_I, z ∈ Metric.ball (c i) (rad i) then f_i (Classical.choose h) z else z
    IsDeformationCompetitor E (f '' E) y R ∧
    (∀ i ∈ F_I, (f '' E) ∩ Metric.ball (c i) (rad i) = (f_i i '' E) ∩ Metric.ball (c i) (rad i)) ∧
    (f '' E) \ (⋃ i ∈ F_I, Metric.ball (c i) (rad i)) = E \ (⋃ i ∈ F_I, Metric.ball (c i) (rad i)) := by
  intro f
  have huniq : ∀ i ∈ F_I, ∀ j ∈ F_I, ∀ z,
      z ∈ Metric.ball (c i) (rad i) → z ∈ Metric.ball (c j) (rad j) → i = j := by
    intro i hi j hj z hzi hzj
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_cl i hi j hj hne)
      (Metric.ball_subset_closedBall hzi) (Metric.ball_subset_closedBall hzj)
  have hf_on : ∀ i ∈ F_I, ∀ z ∈ Metric.ball (c i) (rad i), f z = f_i i z := by
    intro i hi z hz
    have hex : ∃ j ∈ F_I, z ∈ Metric.ball (c j) (rad j) := ⟨i, hi, hz⟩
    dsimp only [f]; simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    rw [huniq (Classical.choose hex) hch.1 i hi z hch.2 hz]
  have hf_id_i : ∀ i ∈ F_I, ∀ z, z ∉ Metric.ball (c i) (rad i) → f_i i z = z := fun i hi z hz => by
    by_contra hne; exact hz (hf_supp i hi (subset_closure hne))
  have hf_out : ∀ z, (∀ i ∈ F_I, z ∉ Metric.ball (c i) (rad i)) → f z = z := by
    intro z hz
    have hnot : ¬ ∃ i ∈ F_I, z ∈ Metric.ball (c i) (rad i) := by
      rintro ⟨i, hi, hzi⟩; exact hz i hi hzi
    dsimp only [f]; simp only [hnot, ↓reduceDIte]
  -- Helper: segment boundary hitting point w ∈ sphere (c i) (rad i) on [z₁, z₂]
  have hhit_sph : ∀ i ∈ F_I, ∀ z₁ z₂ : Euc N,
      z₁ ∈ Metric.ball (c i) (rad i) → z₂ ∉ Metric.ball (c i) (rad i) →
      ∃ w : Euc N, dist w (c i) = rad i ∧ dist z₁ w + dist w z₂ = dist z₁ z₂ := by
    intro i _ z₁ z₂ hz₁ hz₂
    let g : ℝ → ℝ := fun t => dist ((1 - t) • z₁ + t • z₂) (c i)
    have hg_cont : Continuous g := by
      dsimp only [g]; fun_prop
    have hg0 : g 0 < rad i := by
      dsimp only [g]; simpa [Metric.mem_ball] using hz₁
    have hg1 : rad i ≤ g 1 := by
      dsimp only [g]; simpa [Metric.mem_ball, not_lt] using hz₂
    have hmem : rad i ∈ Icc (g 0) (g 1) := ⟨le_of_lt hg0, hg1⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
    refine ⟨(1 - t) • z₁ + t • z₂, hgt, ?_⟩
    have h1 : z₁ - ((1 - t) • z₁ + t • z₂) = t • (z₁ - z₂) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have h2 : ((1 - t) • z₁ + t • z₂) - z₂ = (1 - t) • (z₁ - z₂) := by
      rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  let K_lip : ℝ≥0 := max 1 (F_I.sup K_i)
  have hK1 : (1 : ℝ) ≤ (K_lip : ℝ) := by exact_mod_cast le_max_left (1 : ℝ≥0) (F_I.sup K_i)
  have hKi_le : ∀ i ∈ F_I, (K_i i : ℝ) ≤ (K_lip : ℝ) := fun i hi => by
    exact_mod_cast le_trans (Finset.le_sup hi) (le_max_right (1 : ℝ≥0) (F_I.sup K_i))
  have hf_lip_all : LipschitzWith K_lip f := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    by_cases h1 : ∃ i ∈ F_I, z₁ ∈ Metric.ball (c i) (rad i)
    · obtain ⟨i, hi, hz₁i⟩ := h1
      rw [hf_on i hi z₁ hz₁i]
      by_cases h2 : ∃ j ∈ F_I, z₂ ∈ Metric.ball (c j) (rad j)
      · obtain ⟨j, hj, hz₂j⟩ := h2
        rw [hf_on j hj z₂ hz₂j]
        by_cases hij : i = j
        · subst hij
          have h := (hf_lip i hi).dist_le_mul z₁ z₂
          exact le_trans h (mul_le_mul_of_nonneg_right (hKi_le i hi) dist_nonneg)
        · have hz₂_noti : z₂ ∉ Metric.ball (c i) (rad i) := fun h =>
            hij (huniq i hi j hj z₂ h hz₂j)
          obtain ⟨w₁, hw₁_sph, hw₁_dist⟩ := hhit_sph i hi z₁ z₂ hz₁i hz₂_noti
          have hw₁_notj : w₁ ∉ Metric.ball (c j) (rad j) := fun h =>
            Set.disjoint_left.mp (hdisj_cl i hi j hj hij)
              (Metric.mem_closedBall.mpr (le_of_eq hw₁_sph)) (Metric.ball_subset_closedBall h)
          obtain ⟨w₂, hw₂_sph, hw₂_dist⟩ := hhit_sph j hj z₂ w₁ hz₂j hw₁_notj
          have hw₁_fix : f_i i w₁ = w₁ := hf_id_i i hi w₁ (by rw [Metric.mem_ball, hw₁_sph]; exact lt_irrefl _)
          have hw₂_fix : f_i j w₂ = w₂ := hf_id_i j hj w₂ (by rw [Metric.mem_ball, hw₂_sph]; exact lt_irrefl _)
          have hd1 : dist (f_i i z₁) w₁ ≤ (K_lip : ℝ) * dist z₁ w₁ := by
            conv_lhs => rw [← hw₁_fix]
            exact le_trans ((hf_lip i hi).dist_le_mul z₁ w₁) (mul_le_mul_of_nonneg_right (hKi_le i hi) dist_nonneg)
          have hd2 : dist w₂ (f_i j z₂) ≤ (K_lip : ℝ) * dist w₂ z₂ := by
            conv_lhs => rw [← hw₂_fix]
            exact le_trans ((hf_lip j hj).dist_le_mul w₂ z₂) (mul_le_mul_of_nonneg_right (hKi_le j hj) dist_nonneg)
          have hdmid : dist w₁ w₂ ≤ (K_lip : ℝ) * dist w₁ w₂ :=
            le_mul_of_one_le_left dist_nonneg hK1
          have htri : dist (f_i i z₁) (f_i j z₂) ≤ dist (f_i i z₁) w₁ + dist w₁ w₂ + dist w₂ (f_i j z₂) := by
            linarith [dist_triangle (f_i i z₁) w₁ (f_i j z₂), dist_triangle w₁ w₂ (f_i j z₂)]
          have hsum_d : dist z₁ w₁ + dist w₁ w₂ + dist w₂ z₂ = dist z₁ z₂ := by
            rw [dist_comm w₁ w₂, dist_comm w₂ z₂] at *
            rw [dist_comm w₁ z₂] at hw₁_dist
            linarith
          nlinarith
      · push Not at h2
        rw [hf_out z₂ h2]
        obtain ⟨w₁, hw₁_sph, hw₁_dist⟩ := hhit_sph i hi z₁ z₂ hz₁i (h2 i hi)
        have hw₁_fix : f_i i w₁ = w₁ := hf_id_i i hi w₁ (by rw [Metric.mem_ball, hw₁_sph]; exact lt_irrefl _)
        have hd1 : dist (f_i i z₁) w₁ ≤ (K_lip : ℝ) * dist z₁ w₁ := by
          conv_lhs => rw [← hw₁_fix]
          exact le_trans ((hf_lip i hi).dist_le_mul z₁ w₁) (mul_le_mul_of_nonneg_right (hKi_le i hi) dist_nonneg)
        have hd2 : dist w₁ z₂ ≤ (K_lip : ℝ) * dist w₁ z₂ := le_mul_of_one_le_left dist_nonneg hK1
        have htri := dist_triangle (f_i i z₁) w₁ z₂
        nlinarith
    · push Not at h1
      rw [hf_out z₁ h1]
      by_cases h2 : ∃ j ∈ F_I, z₂ ∈ Metric.ball (c j) (rad j)
      · obtain ⟨j, hj, hz₂j⟩ := h2
        rw [hf_on j hj z₂ hz₂j]
        obtain ⟨w₂, hw₂_sph, hw₂_dist⟩ := hhit_sph j hj z₂ z₁ hz₂j (h1 j hj)
        have hw₂_fix : f_i j w₂ = w₂ := hf_id_i j hj w₂ (by rw [Metric.mem_ball, hw₂_sph]; exact lt_irrefl _)
        have hd2 : dist w₂ (f_i j z₂) ≤ (K_lip : ℝ) * dist w₂ z₂ := by
          conv_lhs => rw [← hw₂_fix]
          exact le_trans ((hf_lip j hj).dist_le_mul w₂ z₂) (mul_le_mul_of_nonneg_right (hKi_le j hj) dist_nonneg)
        have hd1 : dist z₁ w₂ ≤ (K_lip : ℝ) * dist z₁ w₂ := le_mul_of_one_le_left dist_nonneg hK1
        have htri := dist_triangle z₁ w₂ (f_i j z₂)
        rw [dist_comm z₂ w₂, dist_comm w₂ z₁, dist_comm z₂ z₁] at hw₂_dist
        nlinarith
      · push Not at h2
        rw [hf_out z₂ h2]
        exact le_mul_of_one_le_left dist_nonneg hK1
  have hsupp : closure { z : Euc N | f z ≠ z } ⊆ Metric.ball y R := by
    have hcl_sub : closure { z : Euc N | f z ≠ z } ⊆ ⋃ i ∈ F_I, closure { z : Euc N | f_i i z ≠ z } := by
      refine closure_minimal (fun z hz => ?_) (F_I.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)
      by_contra hnot
      simp only [mem_iUnion, exists_prop, not_exists, not_and] at hnot
      apply hz
      by_cases hex : ∃ i ∈ F_I, z ∈ Metric.ball (c i) (rad i)
      · obtain ⟨i, hi, hzi⟩ := hex
        rw [hf_on i hi z hzi]
        by_contra hne; exact hnot i hi (subset_closure hne)
      · push Not at hex; exact hf_out z hex
    refine hcl_sub.trans ?_
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact hsub i hi (hf_supp i hi hzi)
  have hin : ∀ z ∈ E ∩ Metric.ball y R, f z ∈ Metric.ball y R := by
    intro z ⟨hzE, hzB⟩
    by_cases hex : ∃ i ∈ F_I, z ∈ Metric.ball (c i) (rad i)
    · obtain ⟨i, hi, hzi⟩ := hex
      rw [hf_on i hi z hzi]
      exact hsub i hi (hf_in i hi z ⟨hzE, hzi⟩)
    · push Not at hex; rw [hf_out z hex]; exact hzB
  refine ⟨⟨f, K_lip, hf_lip_all, hsupp, hin, rfl⟩, ?_, ?_⟩
  · intro i hi
    ext z; simp only [mem_inter_iff, mem_image]
    constructor
    · rintro ⟨⟨w, hwE, rfl⟩, hfwB⟩
      by_cases hwi : w ∈ Metric.ball (c i) (rad i)
      · rw [hf_on i hi w hwi] at hfwB ⊢
        exact ⟨⟨w, hwE, rfl⟩, hfwB⟩
      · exfalso
        by_cases hwj : ∃ j ∈ F_I, w ∈ Metric.ball (c j) (rad j)
        · obtain ⟨j, hj, hwjB⟩ := hwj
          have hij : i ≠ j := fun h => hwi (h ▸ hwjB)
          rw [hf_on j hj w hwjB] at hfwB
          exact Set.disjoint_left.mp (hdisj_cl i hi j hj hij)
            (Metric.ball_subset_closedBall hfwB) (Metric.ball_subset_closedBall (hf_in j hj w ⟨hwE, hwjB⟩))
        · push Not at hwj; rw [hf_out w hwj] at hfwB; exact hwi hfwB
    · rintro ⟨⟨w, hwE, rfl⟩, hfwB⟩
      by_cases hwi : w ∈ Metric.ball (c i) (rad i)
      · exact ⟨⟨w, hwE, hf_on i hi w hwi⟩, hfwB⟩
      · rw [hf_id_i i hi w hwi] at hfwB; exact absurd hfwB hwi
  · ext z; simp only [Set.mem_sdiff, mem_image, mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨⟨w, hwE, rfl⟩, hnot⟩
      have hwnot : ∀ i ∈ F_I, w ∉ Metric.ball (c i) (rad i) := fun i hi hwi => by
        rw [hf_on i hi w hwi] at hnot
        exact hnot i hi (hf_in i hi w ⟨hwE, hwi⟩)
      rw [hf_out w hwnot] at hnot ⊢
      exact ⟨hwE, hnot⟩
    · rintro ⟨hzE, hnot⟩
      exact ⟨⟨z, hzE, hf_out z hnot⟩, hnot⟩

set_option maxHeartbeats 5000000 in
/-- **Proposition 8.3 (`prop:mass-decay`)**: Decay of the normalized bad mass `m_K`. -/
theorem prop_8_3_mass_decay {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ C_mass : ℝ, 1 ≤ C_mass ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        ∃ eps_mass : ℝ, 0 < eps_mass ∧
          ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
            (x₀ : Euc N) (r₀ : ℝ) (E E_quarter : Set (Euc N)),
            0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
            h.val r₀ ≤ ext.eps_Ahlf →
            betaK M.K x₀ r₀ + etaK M.K x₀ r₀ ≤ eps_mass →
            IsMinSepExt M.K E x₀ r₀ → IsMinSepExt M.K E_quarter x₀ (r₀ / 4) →
            -- (1) Decay at r₀/4
            badMass M.K E_quarter (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (r₀ / 4) ≤
              C_mass * (omegaU M.u M.K Ω x₀ r₀ +
                betaK M.K x₀ r₀ * badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
                etaK M.K x₀ r₀ + h.val r₀) ∧
            -- (2) Scaling to b r₀ for b ∈ [γ/4, 1/4]
            ∀ (b : ℝ) (E_b : Set (Euc N)), γ / 4 ≤ b → b ≤ 1 / 4 →
              IsMinSepExt M.K E_b x₀ (b * r₀) →
              badMass M.K E_b (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (b * r₀) ≤
                C_mass * b ^ (1 - (N : ℤ)) *
                  (badMass M.K E_quarter (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (r₀ / 4) +
                   etaK M.K x₀ r₀) := by
  obtain ⟨C_def, eps_flat, hC_def, heps_flat, hDefect⟩ := prop_8_1_defect hN ext
  obtain ⟨C_mscale, hC_mscale, hMscale⟩ := lemma_8_2_bad_mass_scale hN ext
  obtain ⟨C_flat_N, hC_flat_ge, hEtaScale⟩ := lemma_6_4_eta_scale hN ext
  obtain ⟨_, C_ext, _, hC_ext, hExtAhlf⟩ := lemma_3_2_ext_ahlfors hN ext
  set τ := stopTau hN ext
  set τ₁ := stopTau1 hN ext
  set Mstop := stopM hN ext
  set A0 := stopA0 hN ext
  have hτ_pos : 0 < τ := stopTau_pos hN ext
  have hτ₁_pos : 0 < τ₁ := stopTau1_pos hN ext
  have hM_pos : 0 < Mstop := stopM_pos hN ext
  have hκ_pos : 0 < kappaZero := by unfold kappaZero; positivity
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  have hA0_ge2 : (2 : ℝ) ≤ A0 := by dsimp only [A0, stopA0]; have := ext.hC_star; nlinarith
  have hA0_pos : 0 < A0 := by linarith
  have h8τ_le : 8 * τ ≤ ext.eps_star := by
    have : τ ≤ ext.eps_star / 8 := min_le_left _ _; linarith
  obtain ⟨lam, hlam_pos, hLL41⟩ := ext.ll23_lemma_4_1 C_ext hC_ext (8 * τ) A0⁻¹
    (by positivity) h8τ_le (inv_pos.mpr hA0_pos) ((inv_le_comm₀ hA0_pos (by norm_num)).mpr (by norm_num; linarith))
  let θ₀ : ℝ := lam / (100000 : ℝ) ^ (N - 1)
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; positivity
  -- Universal packing count for covering M.K ∩ B(x₀, r₀/4) by balls of radius κ₀ r₀ / 8
  let M_cov : ℝ := (8 / kappaZero) ^ N
  have hMcov_pos : 0 < M_cov := by dsimp only [M_cov]; positivity
  -- Constants for Part (1) and Part (2)
  let C_y : ℝ := C_def * max ((2 : ℝ) ^ (N - 1))
    (max (4 * C_mscale * (2 : ℝ) ^ (N - 1)) (4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) + 1))
  let C_one_y : ℝ := ext.C_Ahlf * (4 : ℝ) ^ (N - 1) * (θ₀⁻¹ * C_y + Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N)
  let C_part1 : ℝ := (4 : ℝ) ^ (N - 1) * (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) *
    (ext.C_Ahlf * M_cov * C_one_y + (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N)
  let C_mass : ℝ := max (max 1 (C_mscale * C_flat_N)) C_part1
  refine ⟨C_mass, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro γ hγ_pos hγ_le
  obtain ⟨eps0_γ, heps0_γ_pos, heps0_γ_le, hMscale_γ⟩ := hMscale γ hγ_pos hγ_le
  obtain ⟨eps0_half, heps0_half_pos, heps0_half_le, hMscale_half⟩ := hMscale (1 / 2) (by norm_num) (by norm_num)
  let eps_mass : ℝ := min
    (min (eps0_γ / (4 + C_flat_N * (4 : ℝ) ^ (N - 1))) (eps0_half))
    (min (eps_flat / 4) (min (barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1)))
      (kappaZero * τ / (1000 * Mstop))))
  have heps_mass_pos : 0 < eps_mass := by
    dsimp only [eps_mass]
    refine lt_min (lt_min (div_pos heps0_γ_pos (by positivity)) heps0_half_pos)
      (lt_min (by positivity) (lt_min (div_pos (barEpsFlat_pos hN ext) (by positivity)) (by positivity)))
  refine ⟨eps_mass, heps_mass_pos, ?_⟩
  intro Ω h M x₀ r₀ E E_quarter hr₀ hx₀ hB hh hsmall hE hEq
  have hβ_nn : 0 ≤ betaK M.K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hη_nn : 0 ≤ etaK M.K x₀ r₀ := etaK_nonneg hr₀
  have hω_nn : 0 ≤ omegaU M.u M.K Ω x₀ r₀ := omegaU_nonneg hr₀
  have hm_nn : 0 ≤ badMass M.K E τ τ₁ Mstop x₀ r₀ := badMass_nonneg hr₀
  have hh_nn : 0 ≤ h.val r₀ := h.nonneg r₀ hr₀
  have heps_le_bar : eps_mass ≤ barEpsFlat hN ext := by
    have h1 : eps_mass ≤ barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hden : (1 : ℝ) ≤ 4 + C_flat_N * (4 : ℝ) ^ (N - 1) := by
      have : (0 : ℝ) ≤ C_flat_N * (4 : ℝ) ^ (N - 1) := by positivity
      linarith
    exact le_trans h1 (div_le_self (le_of_lt (barEpsFlat_pos hN ext)) hden)
  have hbar_le100 : barEpsFlat hN ext ≤ 1 / 100 := by
    have h1 : barEpsFlat hN ext ≤ τ / (400 * Mstop) := min_le_left _ _
    have h2 : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
    have h3 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have h4 : τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 := by
      calc τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / (400 * Mstop) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h5 : (10 : ℝ) ^ (-10 : ℤ) / 400 ≤ 1 / 100 := by norm_num
    linarith
  have hK_fin : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x₀ r₀) ∩ Metric.ball x₀ r₀) < ⊤ := by
    rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  obtain ⟨_, _, _, _, hKE, _, _, _⟩ := hE.1
  have hx₀E : x₀ ∈ E := hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩
  have hβE_eq : betaK E x₀ r₀ = betaK M.K x₀ r₀ := betaK_minSepExt_eq hN hr₀ hx₀ hE
  -- Helper: etaK scaling on any sub-ball B(y, s) with y ∈ M.K ∩ B(x₀, r₀/4) and s ∈ [r₀/4, r₀/2]
  have heta_sub : ∀ y ∈ M.K ∩ Metric.ball x₀ (r₀ / 4), ∀ s : ℝ, r₀ / 4 ≤ s → s ≤ r₀ / 2 →
      etaK M.K y s ≤ C_flat_N * (r₀ / s) ^ (N - 1) * etaK M.K x₀ r₀ ∧
      betaK M.K y s ≤ (2 * r₀ / s) * betaK M.K x₀ r₀ := by
    intro y hy s hs_lo hs_hi
    have hs_pos : 0 < s := by linarith
    have hB_half : Metric.ball y (r₀ / 2) ⊆ Metric.ball x₀ r₀ := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x₀, Metric.mem_ball.mp hy.2]
    have hBs : Metric.ball y s ⊆ Metric.ball x₀ r₀ := (Metric.ball_subset_ball hs_hi).trans hB_half
    have hyE : y ∈ E := hKE ⟨hy.1, Metric.ball_subset_ball (by linarith) hy.2⟩
    have hβ_chain : ∀ t : ℝ, s ≤ t → t ≤ r₀ / 2 → betaK E y t ≤ 1 / 8 := fun t hst ht_hi => by
      have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
      have hBt : Metric.ball y t ⊆ Metric.ball x₀ r₀ := (Metric.ball_subset_ball ht_hi).trans hB_half
      have h1 := betaK_shift_le hN ht_pos hr₀ hyE hx₀E hBt
      rw [hβE_eq] at h1
      have h2 : 2 * r₀ / t ≤ 8 := by rw [div_le_iff₀ ht_pos]; linarith
      have h3 : betaK M.K x₀ r₀ ≤ 1 / 100 := by linarith
      nlinarith
    have h1 := hEtaScale (M.K ∩ Metric.ball x₀ r₀) E x₀ y r₀ (r₀ / 2) s hr₀
      (isRelClosedIn_inter_ball M.hK_closed hB) (isCoral_inter_ball M.hK_coral)
      ⟨hx₀, Metric.mem_ball_self hr₀⟩
      (by rw [betaK_eq_inter_ball M.K x₀ r₀ subset_rfl]; linarith)
      hK_fin ((isMinSepExt_inter_ball subset_rfl).mpr hE)
      ⟨⟨hy.1, Metric.ball_subset_ball (by linarith) hy.2⟩, Metric.ball_subset_ball (by linarith) hy.2⟩
      (by linarith) hB_half hs_pos hs_hi hβ_chain
    rw [etaK_eq_inter_ball M.K y s hBs, etaK_eq_inter_ball M.K x₀ r₀ subset_rfl] at h1
    exact ⟨h1, betaK_shift_le hN hs_pos hr₀ hy.1 hx₀ hBs⟩
  have hη_q : etaK M.K x₀ (r₀ / 4) ≤ C_flat_N * (4 : ℝ) ^ (N - 1) * etaK M.K x₀ r₀ := by
    have h1 := (heta_sub x₀ ⟨hx₀, Metric.mem_ball_self (by positivity)⟩ (r₀ / 4) le_rfl (by linarith)).1
    have hdiv : r₀ / (r₀ / 4) = 4 := by field_simp [ne_of_gt hr₀]
    rwa [hdiv] at h1
  have hβ_q : betaK M.K x₀ (r₀ / 4) ≤ 4 * betaK M.K x₀ r₀ := by
    have h1 := betaK_scale_le hN (by positivity : 0 < r₀ / 4) (by linarith : r₀ / 4 ≤ r₀) hx₀
    have hdiv : r₀ / (r₀ / 4) = 4 := by field_simp [ne_of_gt hr₀]
    rwa [hdiv] at h1
  -- Proof of Part (2) first (direct from lemma_8_2_bad_mass_scale at (x₀, r₀/4))
  have hpart2 : ∀ (b : ℝ) (E_b : Set (Euc N)), γ / 4 ≤ b → b ≤ 1 / 4 →
      IsMinSepExt M.K E_b x₀ (b * r₀) →
      badMass M.K E_b τ τ₁ Mstop x₀ (b * r₀) ≤
        C_mass * b ^ (1 - (N : ℤ)) *
          (badMass M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) + etaK M.K x₀ r₀) := by
    intro b E_b hb_lo hb_hi hEb
    have hb_pos : 0 < b := by linarith
    have hflat_q_γ : betaK M.K x₀ (r₀ / 4) + etaK M.K x₀ (r₀ / 4) ≤ eps0_γ := by
      have h1 : eps_mass ≤ eps0_γ / (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      have hsum : betaK M.K x₀ (r₀ / 4) + etaK M.K x₀ (r₀ / 4) ≤
          (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := by
        have : (0 : ℝ) ≤ C_flat_N * (4 : ℝ) ^ (N - 1) := by positivity
        nlinarith
      calc betaK M.K x₀ (r₀ / 4) + etaK M.K x₀ (r₀ / 4)
          ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := hsum
        _ ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (eps0_γ / (4 + C_flat_N * (4 : ℝ) ^ (N - 1))) :=
            mul_le_mul_of_nonneg_left (le_trans hsmall h1) (by positivity)
        _ = eps0_γ := mul_div_cancel₀ _ (by positivity)
    have hms := hMscale_γ M x₀ x₀ (r₀ / 4) (b * r₀) E_quarter E_b (by positivity) hx₀
      ((Metric.ball_subset_ball (by linarith)).trans hB) hflat_q_γ
      (le_trans (h.mono (r₀ / 4) r₀ (by positivity) (by linarith)) hh)
      ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
      (by nlinarith) (Metric.ball_subset_ball (by nlinarith)) hEq hEb
    have hrat : ((r₀ / 4) / (b * r₀)) ^ (N - 1) = (4 : ℝ) ^ (1 - (N : ℤ)) * b ^ (1 - (N : ℤ)) := by
      rw [zpow_one_sub_eq_inv_pow hN, zpow_one_sub_eq_inv_pow hN, div_pow, ← mul_inv, ← mul_pow]
      have h1 : (r₀ / 4) / (b * r₀) = (4 * b)⁻¹ := by field_simp [ne_of_gt hr₀, ne_of_gt hb_pos]
      rw [← div_pow, h1, inv_pow]
    have h4pow : (4 : ℝ) ^ (1 - (N : ℤ)) * (4 : ℝ) ^ (N - 1) = 1 := by
      rw [zpow_one_sub_eq_inv_pow hN]; exact inv_mul_cancel₀ (by positivity)
    have h4le1 : (4 : ℝ) ^ (1 - (N : ℤ)) ≤ 1 := by
      rw [zpow_one_sub_eq_inv_pow hN]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hmq_nn := badMass_nonneg (K := M.K) (E := E_quarter) (τ := τ) (τ₁ := τ₁) (M := Mstop) (x₀ := x₀) (by positivity : 0 < r₀ / 4)
    have hC_ge : C_mscale * C_flat_N ≤ C_mass := le_trans (le_max_right _ _) (le_max_left _ _)
    calc badMass M.K E_b τ τ₁ Mstop x₀ (b * r₀)
        ≤ C_mscale * ((r₀ / 4) / (b * r₀)) ^ (N - 1) * (badMass M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) + etaK M.K x₀ (r₀ / 4)) := hms
      _ ≤ C_mscale * ((4 : ℝ) ^ (1 - (N : ℤ)) * b ^ (1 - (N : ℤ))) *
            (badMass M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) + C_flat_N * (4 : ℝ) ^ (N - 1) * etaK M.K x₀ r₀) := by
          rw [hrat]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hη_q) (by positivity)
      _ = C_mscale * b ^ (1 - (N : ℤ)) *
            ((4 : ℝ) ^ (1 - (N : ℤ)) * badMass M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) +
              C_flat_N * ((4 : ℝ) ^ (1 - (N : ℤ)) * (4 : ℝ) ^ (N - 1)) * etaK M.K x₀ r₀) := by ring
      _ ≤ C_mscale * b ^ (1 - (N : ℤ)) *
            (C_flat_N * badMass M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) + C_flat_N * etaK M.K x₀ r₀) := by
          rw [h4pow, mul_one]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (mul_nonneg (by linarith) (zpow_nonneg (le_of_lt hb_pos) _))
          nlinarith
      _ = (C_mscale * C_flat_N) * b ^ (1 - (N : ℤ)) *
            (badMass M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) + etaK M.K x₀ r₀) := by ring
      _ ≤ C_mass * b ^ (1 - (N : ℤ)) *
            (badMass M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) + etaK M.K x₀ r₀) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (zpow_nonneg (le_of_lt hb_pos) _)) (by linarith)
  -- Proof of Part (1): finite covering of M.K ∩ B(x₀, r₀/4) by balls B(y, κ₀ r₀ / 8)
  refine ⟨?_, hpart2⟩
  obtain ⟨Y, hYS, hYcov, hYcard⟩ := exists_finite_net_ball hN
    (M.K ∩ Metric.ball x₀ (r₀ / 4)) x₀ (by positivity : 0 < r₀ / 4)
    (by positivity : 0 < kappaZero * r₀ / 8) (by rw [kappaZero_eq]; nlinarith) inter_subset_right
  have hYcard_le : (Y.card : ℝ) ≤ M_cov := by
    have heq : 4 * (r₀ / 4) / (kappaZero * r₀ / 8) = 8 / kappaZero := by
      field_simp [ne_of_gt hr₀, ne_of_gt hκ_pos]
    rwa [heq] at hYcard
  -- Key claim for each net center y ∈ Y: choose E_y (IsMinSepExt on B(y, r₀/2)) and bound
  -- H^{N-1}(M.K ∩ badRegion M.K E_y y (r₀/2) ∩ B(y, κ₀ r₀ / 4))
  have hEy_ex : ∀ y ∈ Y, ∃ E_y : Set (Euc N), IsMinSepExt M.K E_y y (r₀ / 2) ∧
      hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E_y τ τ₁ Mstop y (r₀ / 2) ∩ Metric.ball y (kappaZero * r₀ / 4)) ≤
        ENNReal.ofReal (C_one_y *
          (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
            etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
    intro y hyY
    have hy : y ∈ M.K ∩ Metric.ball x₀ (r₀ / 4) := hYS hyY
    have hBy_sub : Metric.ball y (r₀ / 2) ⊆ Metric.ball x₀ r₀ := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x₀, Metric.mem_ball.mp hy.2]
    have hhy : h.val (r₀ / 2) ≤ ext.eps_Ahlf := le_trans (h.mono (r₀ / 2) r₀ (by positivity) (by linarith)) hh
    have ⟨hη_y, hβ_y⟩ := heta_sub y hy (r₀ / 2) (by linarith) le_rfl
    have hdiv2 : r₀ / (r₀ / 2) = 2 := by field_simp [ne_of_gt hr₀]
    have h2div2 : 2 * r₀ / (r₀ / 2) = 4 := by field_simp [ne_of_gt hr₀]; norm_num
    rw [hdiv2] at hη_y; rw [h2div2] at hβ_y
    have hβ_y_flat : betaK M.K y (r₀ / 2) ≤ eps_flat := by
      have h1 : eps_mass ≤ eps_flat / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hflat_y : betaK M.K y (r₀ / 2) + etaK M.K y (r₀ / 2) ≤ barEpsFlat hN ext := by
      have h1 : eps_mass ≤ barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hpow24 : (2 : ℝ) ^ (N - 1) ≤ (4 : ℝ) ^ (N - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hsum : betaK M.K y (r₀ / 2) + etaK M.K y (r₀ / 2) ≤
          (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := by
        have : C_flat_N * (2 : ℝ) ^ (N - 1) ≤ C_flat_N * (4 : ℝ) ^ (N - 1) :=
          mul_le_mul_of_nonneg_left hpow24 (by linarith)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C_flat_N) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (N - 1))]
      calc betaK M.K y (r₀ / 2) + etaK M.K y (r₀ / 2)
          ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := hsum
        _ ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1))) :=
            mul_le_mul_of_nonneg_left (le_trans hsmall h1) (by positivity)
        _ = barEpsFlat hN ext := mul_div_cancel₀ _ (by positivity)
    have hβ_y_half : betaK M.K y (r₀ / 2) ≤ 1 / 2 := by
      have : 0 ≤ etaK M.K y (r₀ / 2) := etaK_nonneg (by positivity); linarith
    obtain ⟨E_y, hEy⟩ := exists_minSepExt hN ext M (by positivity : 0 < r₀ / 2) hy.1 (hBy_sub.trans hB) hhy hβ_y_half
    refine ⟨E_y, hEy, ?_⟩
    -- Apply Lemma 7.2 to (M.K ∩ B(y, r₀/2), E_y, y, r₀/2)
    have hK_fin_y : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball y (r₀ / 2)) ∩ Metric.ball y (r₀ / 2)) < ⊤ := by
      rw [inter_assoc, inter_self]
      exact lt_of_le_of_lt (ext.ahlfors_regularity M y (r₀ / 2) (by positivity) (hBy_sub.trans hB) hhy).2.1
        ENNReal.ofReal_lt_top
    have hflat_y_loc : betaK (M.K ∩ Metric.ball y (r₀ / 2)) y (r₀ / 2) +
        etaK (M.K ∩ Metric.ball y (r₀ / 2)) y (r₀ / 2) ≤ barEpsFlat hN ext := by
      rwa [betaK_eq_inter_ball M.K y (r₀ / 2) subset_rfl, etaK_eq_inter_ball M.K y (r₀ / 2) subset_rfl]
    obtain ⟨h72_y1, ιy, hιy_cnt, xBy, rBy, I_flat_y, I_sep_y, _,
      hrBy_loc, hpair_y, _, hbad_cov_y_loc, hdisj_Iy, hunion_Iy, hflat_Iy_loc, hsep_Iy_loc,
      _, _, _, _⟩ :=
      lemma_7_2_geom_fn hN ext (by positivity : 0 < r₀ / 2)
        (isRelClosedIn_inter_ball M.hK_closed (hBy_sub.trans hB))
        (isCoral_inter_ball M.hK_coral) ⟨hy.1, Metric.mem_ball_self (by positivity)⟩
        hK_fin_y hflat_y_loc ((isMinSepExt_inter_ball subset_rfl).mpr hEy)
    -- Translate stoppingRadius / badRegion from localized K back to M.K
    have hσy_eq : ∀ z ∈ Metric.ball y (9 * (r₀ / 2) / 10),
        stoppingRadius (M.K ∩ Metric.ball y (r₀ / 2)) E_y τ τ₁ (r₀ / 2) z =
        stoppingRadius M.K E_y τ τ₁ (r₀ / 2) z := by
      intro z hzB
      have hgood : ∀ t, 0 < t → t ≤ (r₀ / 2) / 10 →
          (IsGoodBall (M.K ∩ Metric.ball y (r₀ / 2)) E_y τ τ₁ z t ↔ IsGoodBall M.K E_y τ τ₁ z t) := by
        intro t ht ht_le
        have hBt : Metric.ball z t ⊆ Metric.ball y (r₀ / 2) := fun w hw => by
          rw [Metric.mem_ball] at hw hzB ⊢; linarith [dist_triangle w z y]
        have hdiff : (E_y ∩ Metric.ball z t) \ (M.K ∩ Metric.ball y (r₀ / 2)) = (E_y ∩ Metric.ball z t) \ M.K := by
          ext w; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
          · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hwK => hnot ⟨hwK, hBt h2⟩⟩
          · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hw => hnot hw.1⟩
        unfold IsGoodBall; rw [betaK_eq_inter_ball M.K z t hBt, hdiff]
      unfold stoppingRadius; congr 1; congr 1; ext s; simp only [mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mp (h3 t hst ht)⟩,
             fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mpr (h3 t hst ht)⟩⟩
    have hbad_y_eq : badRegion (M.K ∩ Metric.ball y (r₀ / 2)) E_y τ τ₁ Mstop y (r₀ / 2) =
        badRegion M.K E_y τ τ₁ Mstop y (r₀ / 2) := by
      unfold badRegion; ext z; simp only [mem_inter_iff, mem_iUnion]; constructor
      · rintro ⟨hzB, w, ⟨⟨hwK, _⟩, hw9⟩, hσ, hzw⟩
        rw [hσy_eq w hw9] at hσ hzw; exact ⟨hzB, w, ⟨hwK, hw9⟩, hσ, hzw⟩
      · rintro ⟨hzB, w, ⟨hwK, hw9⟩, hσ, hzw⟩
        exact ⟨hzB, w, ⟨⟨hwK, Metric.ball_subset_ball (by linarith) hw9⟩, hw9⟩,
          by rwa [hσy_eq w hw9], by rwa [hσy_eq w hw9]⟩
    have hbad_cov_y : badRegion M.K E_y τ τ₁ Mstop y (r₀ / 2) ⊆ ⋃ i, Metric.ball (xBy i) (4 * rBy i) := by
      rwa [← hbad_y_eq]
    have hrBy : ∀ i, xBy i ∈ M.K ∩ Metric.ball y (9 * (r₀ / 2) / 10) ∧
        rBy i = Mstop * stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i) ∧
        0 < rBy i ∧ rBy i ≤ (r₀ / 2) / 200 := fun i => by
      have hi := hrBy_loc i
      exact ⟨⟨hi.1.1.1, hi.1.2⟩, by rw [← hσy_eq (xBy i) hi.1.2]; exact hi.2.1, hi.2.2.1, hi.2.2.2⟩
    have hflat_Iy : ∀ i ∈ I_flat_y, τ ≤ betaK M.K (xBy i) (stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i)) := by
      intro i hi
      have h1 := hflat_Iy_loc i hi
      rw [hσy_eq (xBy i) (hrBy i).1.2] at h1
      have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
      have hσle : stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i) ≤ (r₀ / 2) / 200 := by
        nlinarith [(hrBy i).2.1, (hrBy i).2.2.2]
      have hBσ : Metric.ball (xBy i) (stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i)) ⊆ Metric.ball y (r₀ / 2) := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xBy i) y, Metric.mem_ball.mp (hrBy i).1.2]
      rwa [betaK_eq_inter_ball M.K _ _ hBσ] at h1
    have hsep_Iy : ∀ i ∈ I_sep_y,
        let σi := stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i)
        τ₁ ≤ σi ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((E_y ∩ Metric.ball (xBy i) σi) \ M.K)).toReal := by
      intro i hi
      have h1 := hsep_Iy_loc i hi; dsimp only at h1 ⊢
      rw [hσy_eq (xBy i) (hrBy i).1.2] at h1
      have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
      have hσle : stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i) ≤ (r₀ / 2) / 200 := by
        nlinarith [(hrBy i).2.1, (hrBy i).2.2.2]
      have hBσ : Metric.ball (xBy i) (stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i)) ⊆ Metric.ball y (r₀ / 2) := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xBy i) y, Metric.mem_ball.mp (hrBy i).1.2]
      have hdiff : (E_y ∩ Metric.ball (xBy i) (stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i))) \ (M.K ∩ Metric.ball y (r₀ / 2)) =
          (E_y ∩ Metric.ball (xBy i) (stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i))) \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBσ h2⟩⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
      rwa [hdiff] at h1
    -- Define I1_y := { i ∈ I_flat_y | 4 B_i^σ ∩ B(y, κ₀ r₀ / 4) ≠ ∅ }
    let I1_y : Set ιy := { i | i ∈ I_flat_y ∧ (Metric.ball (xBy i) (4 * rBy i) ∩ Metric.ball y (kappaZero * r₀ / 4)).Nonempty }
    -- Favorable deformation on each i ∈ I1_y via ll23_lemma_4_1
    obtain ⟨νy, _, hEy_cl, _, hKEy, _, hEy_sep, hEy_diff_fin⟩ := hEy.1
    have hEy_fin : hausdorffEuc (N - 1) (E_y ∩ Metric.ball y (r₀ / 2)) < ⊤ := by
      have hsub : E_y ∩ Metric.ball y (r₀ / 2) ⊆ (M.K ∩ Metric.ball y (r₀ / 2)) ∪ (E_y \ M.K) := fun z ⟨hzE, hzB⟩ => by
        by_cases hzK : z ∈ M.K; exact Or.inl ⟨hzK, hzB⟩; exact Or.inr ⟨hzE, hzK⟩
      exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
        (ENNReal.add_lt_top.mpr ⟨by rwa [inter_assoc, inter_self] at hK_fin_y, hEy_diff_fin⟩)
    have hfav_y : ∀ i ∈ I1_y,
        let σi := stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i)
        Metric.ball (xBy i) (A0 * σi) ⊆ Metric.ball y (kappaZero * (r₀ / 2)) ∧
        ∃ (f_i : Euc N → Euc N) (K_i : ℝ≥0),
          LipschitzWith K_i f_i ∧
          closure { z : Euc N | f_i z ≠ z } ⊆ Metric.ball (xBy i) (A0 * σi) ∧
          (∀ z ∈ E_y ∩ Metric.ball (xBy i) (A0 * σi), f_i z ∈ Metric.ball (xBy i) (A0 * σi)) ∧
          hausdorffEuc (N - 1) ((f_i '' E_y) ∩ Metric.ball (xBy i) (A0 * σi)) +
            ENNReal.ofReal (θ₀ * (rBy i) ^ (N - 1)) ≤
            hausdorffEuc (N - 1) (E_y ∩ Metric.ball (xBy i) (A0 * σi)) := by
      intro i ⟨hi_flat, ⟨w, hw4, hwy⟩⟩
      set σi := stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i)
      have hrB_eq : rBy i = Mstop * σi := (hrBy i).2.1
      have hσi_pos : 0 < σi := by nlinarith [(hrBy i).2.2.1]
      have hA0σ_eq : A0 * σi = rBy i / 100000 := by
        rw [hrB_eq]; dsimp only [Mstop, stopM, stopU, A0]; ring
      have hA0σ_pos : 0 < A0 * σi := mul_pos hA0_pos hσi_pos
      -- Bound rBy i ≤ 2 Mstop τ⁻¹ β_K(y, r₀/2) (r₀/2) ≤ 4 Mstop τ⁻¹ β_K(x₀, r₀) r₀ ≤ κ₀ r₀ / 250
      have hrB_small : rBy i ≤ kappaZero * r₀ / 250 := by
        have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
        have hσ_le : σi ≤ (r₀ / 2) / 200 := by nlinarith [(hrBy i).2.2.2]
        have hBσ : Metric.ball (xBy i) σi ⊆ Metric.ball y (r₀ / 2) := fun z hz => by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xBy i) y, Metric.mem_ball.mp (hrBy i).1.2]
        have hβi_le := betaK_shift_le hN hσi_pos (by positivity : 0 < r₀ / 2) (hrBy i).1.1 hy.1 hBσ
        have hτ_le := le_trans (hflat_Iy i hi_flat) hβi_le
        have h1 := mul_le_mul_of_nonneg_left hτ_le (le_of_lt hσi_pos)
        have h2 : σi * ((2 * (r₀ / 2) / σi) * betaK M.K y (r₀ / 2)) = r₀ * betaK M.K y (r₀ / 2) := by
          field_simp [ne_of_gt hσi_pos]
        have hσ_bd : σi ≤ τ⁻¹ * r₀ * betaK M.K y (r₀ / 2) := by
          have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hτ_pos))
          rw [h2] at h3
          have hl : τ⁻¹ * (σi * τ) = σi := by field_simp [ne_of_gt hτ_pos]
          linarith
        have heps_κ : betaK M.K x₀ r₀ ≤ kappaZero * τ / (1000 * Mstop) :=
          le_trans (by linarith) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        have h4 : Mstop * (τ⁻¹ * r₀ * (4 * betaK M.K x₀ r₀)) ≤ kappaZero * r₀ / 250 := by
          have hmul := mul_le_mul_of_nonneg_left heps_κ (by positivity : (0 : ℝ) ≤ 4 * Mstop * τ⁻¹ * r₀)
          have hrhs : 4 * Mstop * τ⁻¹ * r₀ * (kappaZero * τ / (1000 * Mstop)) = kappaZero * r₀ / 250 := by
            field_simp [ne_of_gt hM_pos, ne_of_gt hτ_pos]; ring
          linarith
        have h5 : rBy i ≤ Mstop * (τ⁻¹ * r₀ * betaK M.K y (r₀ / 2)) := by
          rw [hrB_eq]; exact mul_le_mul_of_nonneg_left hσ_bd (le_of_lt hM_pos)
        have h6 : Mstop * (τ⁻¹ * r₀ * betaK M.K y (r₀ / 2)) ≤ Mstop * (τ⁻¹ * r₀ * (4 * betaK M.K x₀ r₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ_y (by positivity)) (le_of_lt hM_pos)
        linarith
      have hDi_sub : Metric.ball (xBy i) (A0 * σi) ⊆ Metric.ball y (kappaZero * (r₀ / 2)) := fun z hz => by
        rw [Metric.mem_ball] at hz hw4 hwy ⊢
        have h1 := dist_triangle z (xBy i) w
        have h2 := dist_triangle z w y
        rw [dist_comm (xBy i) w] at h1
        linarith [hA0σ_eq]
      refine ⟨hDi_sub, ?_⟩
      -- Apply ext.ll23_lemma_4_1 to E_loc := E_y ∩ D_i on D_i := B(xBy i, A0 * σi)
      set Di := Metric.ball (xBy i) (A0 * σi)
      have hDi_sub_y : Di ⊆ Metric.ball y (r₀ / 2) :=
        hDi_sub.trans (Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith))
      have hEi_cl : IsRelClosedIn (E_y ∩ Di) Di := isRelClosedIn_inter_ball hEy_cl hDi_sub_y
      have hxi_Ey : xBy i ∈ E_y := hKEy ⟨(hrBy i).1.1, Metric.ball_subset_ball (by linarith) (hrBy i).1.2⟩
      -- E_y separates D_i by lemma_6_2_sep_small
      have hsep_Di : Separates E_y (xBy i) (A0 * σi) := by
        have hβEy0 : betaK E_y y (r₀ / 2) ≤ 1 / 100 := by
          rw [betaK_minSepExt_eq hN (by positivity) hy.1 hEy]
          have : 0 ≤ etaK M.K y (r₀ / 2) := etaK_nonneg (by positivity); linarith
        have hB20 : Metric.ball (xBy i) ((r₀ / 2) / 10) ⊆ Metric.ball y (r₀ / 2) := fun z hz => by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xBy i) y, Metric.mem_ball.mp (hrBy i).1.2]
        have hA0σ_le : A0 * σi ≤ (r₀ / 2) / 10 := by linarith [(hrBy i).2.2.2, hA0σ_eq]
        refine lemma_6_2_sep_small hN ext (by positivity : 0 < r₀ / 2) hEy_cl
          (hKEy ⟨hy.1, Metric.mem_ball_self (by positivity)⟩) ⟨νy, hEy_sep⟩ hβEy0
          ⟨hxi_Ey, (hrBy i).1.2⟩ le_rfl hB20 hA0σ_pos hA0σ_le fun t ht_lo ht_hi => ?_
        have ht_gt_σ : σi < t := by
          have : σi < A0 * σi := by nlinarith
          linarith
        have h72 : betaK E_y (xBy i) t ≤ 4 * τ := (h72_y1 (xBy i) ⟨⟨(hrBy i).1.1, Metric.ball_subset_ball (by linarith) (hrBy i).1.2⟩, (hrBy i).1.2⟩
          t (by rw [hσy_eq (xBy i) (hrBy i).1.2]; exact ht_gt_σ) ht_hi).2
        have hτ10 : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
        calc betaK E_y (xBy i) t ≤ 4 * τ := h72
          _ ≤ 4 * (10 : ℝ) ^ (-10 : ℤ) := by linarith
          _ ≤ 1 / 8 := by norm_num
      have hsep_Ei : Separates (E_y ∩ Di) (xBy i) (A0 * σi) := by
        obtain ⟨ν, ⟨h1, h2⟩, h3, h4⟩ := hsep_Di
        have hdir : ∀ u, betaKDir (E_y ∩ Di) (xBy i) (A0 * σi) u = betaKDir E_y (xBy i) (A0 * σi) u := fun u => by
          unfold betaKDir; rw [inter_assoc, inter_self]
        have hbeta : betaK (E_y ∩ Di) (xBy i) (A0 * σi) = betaK E_y (xBy i) (A0 * σi) :=
          betaK_eq_inter_ball E_y (xBy i) (A0 * σi) subset_rfl
        have hsdiff : Di \ (E_y ∩ Di) = Di \ E_y := by ext z; simp [Set.mem_sdiff]
        exact ⟨ν, ⟨h1, by rw [hdir, hbeta]; exact h2⟩, by rw [hbeta]; exact h3, by rw [hbeta, hsdiff]; exact h4⟩
      have hbil_Di : betaBil (E_y ∩ Di) (xBy i) (A0 * σi) ≤ 8 * τ := by
        have h1 := lemma_6_3_bilat_sep hN (E := E_y ∩ Di) hA0σ_pos ⟨hxi_Ey, Metric.mem_ball_self hA0σ_pos⟩ hsep_Ei
        rw [betaK_eq_inter_ball E_y (xBy i) (A0 * σi) subset_rfl] at h1
        have h72 : betaK E_y (xBy i) (A0 * σi) ≤ 4 * τ := (h72_y1 (xBy i) ⟨⟨(hrBy i).1.1, Metric.ball_subset_ball (by linarith) (hrBy i).1.2⟩, (hrBy i).1.2⟩
          (A0 * σi) (by rw [hσy_eq (xBy i) (hrBy i).1.2]; nlinarith) (by linarith [(hrBy i).2.2.2, hA0σ_eq])).2
        linarith
      have hAhlf_Ei : ∀ z ∈ E_y ∩ Di, ∀ t : ℝ, 0 < t → Metric.ball z t ⊆ Di →
          C_ext⁻¹ * t ^ (N - 1) ≤ (hausdorffEuc (N - 1) ((E_y ∩ Di) ∩ Metric.ball z t)).toReal ∧
          (hausdorffEuc (N - 1) ((E_y ∩ Di) ∩ Metric.ball z t)).toReal ≤ C_ext * t ^ (N - 1) := by
        intro z ⟨hzE, _⟩ t ht hBt
        have heq : (E_y ∩ Di) ∩ Metric.ball z t = E_y ∩ Metric.ball z t := by
          rw [inter_assoc, inter_eq_right.mpr hBt]
        rw [heq]
        have h2 := (hExtAhlf M y (r₀ / 2) E_y (by positivity) hy.1 (hBy_sub.trans hB) hβ_y_half hhy hEy).2
          z hzE t ht (hBt.trans hDi_sub_y)
        refine ⟨h2.1, ?_⟩
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2.2
        rwa [ENNReal.toReal_ofReal (by positivity)] at hto
      -- Contradict the conclusion of ll23_lemma_4_1 to get a favorable deformation competitor!
      have hconc_false : ¬ (betaBil (E_y ∩ Di) (xBy i) (A0⁻¹ * (A0 * σi)) ≤ 4 * ext.C_star * Real.sqrt A0⁻¹ * (8 * τ)) := by
        have hmul_eq : A0⁻¹ * (A0 * σi) = σi := inv_mul_cancel_left₀ (ne_of_gt hA0_pos) σi
        rw [hmul_eq]
        have hsqrt : Real.sqrt A0⁻¹ = (64 * ext.C_star)⁻¹ := by
          dsimp only [A0, stopA0]
          rw [Real.sqrt_inv, Real.sqrt_sq (by linarith [ext.hC_star])]
        have hrhs : 4 * ext.C_star * Real.sqrt A0⁻¹ * (8 * τ) = τ / 2 := by
          rw [hsqrt]; field_simp [ne_of_gt (by linarith [ext.hC_star] : (0 : ℝ) < ext.C_star)]; ring
        rw [hrhs]
        have hσ_sub : Metric.ball (xBy i) σi ⊆ Di := Metric.ball_subset_ball (by nlinarith)
        have hβK_le : betaK M.K (xBy i) σi ≤ betaBil (E_y ∩ Di) (xBy i) σi := by
          have h1 : betaK M.K (xBy i) σi ≤ betaK (E_y ∩ Di) (xBy i) σi :=
            betaK_mono_subset hN hσi_pos (hrBy i).1.1 fun z ⟨hzK, hzB⟩ =>
              ⟨⟨hKEy ⟨hzK, hDi_sub_y (hσ_sub hzB)⟩, hσ_sub hzB⟩, hzB⟩
          have h2 : betaK (E_y ∩ Di) (xBy i) σi ≤ betaBil (E_y ∩ Di) (xBy i) σi :=
            betaK_le_betaBil hN hσi_pos ⟨hxi_Ey, Metric.mem_ball_self hA0σ_pos⟩
          linarith
        linarith [hflat_Iy i hi_flat]
      have hnot_all : ¬ ∀ L : Set (Euc N), IsDeformationCompetitor (E_y ∩ Di) L (xBy i) (A0 * σi) →
          hausdorffEuc (N - 1) ((E_y ∩ Di) ∩ Di) ≤
            hausdorffEuc (N - 1) (L ∩ Di) + ENNReal.ofReal (lam * (A0 * σi) ^ (N - 1)) := by
        intro hall
        exact hconc_false (hLL41 (E_y ∩ Di) (xBy i) (A0 * σi) hA0σ_pos hEi_cl
          ⟨hxi_Ey, Metric.mem_ball_self hA0σ_pos⟩ hsep_Ei hbil_Di hAhlf_Ei hall)
      push Not at hnot_all
      obtain ⟨Li, ⟨fi, Ki, hfi_lip, hfi_supp, hfi_in, rfl⟩, hlt_meas⟩ := hnot_all
      refine ⟨fi, Ki, hfi_lip, hfi_supp, fun z ⟨hzE, hzD⟩ => hfi_in z ⟨⟨hzE, hzD⟩, hzD⟩, ?_⟩
      have hfi_id : ∀ z, z ∉ Di → fi z = z := fun z hz => by
        by_contra hne; exact hz (hfi_supp (subset_closure hne))
      have himg_eq : (fi '' E_y) ∩ Di = (fi '' (E_y ∩ Di)) ∩ Di := by
        ext z; simp only [mem_inter_iff, mem_image]; constructor
        · rintro ⟨⟨u, huE, rfl⟩, hfu⟩
          by_cases huD : u ∈ Di
          · exact ⟨⟨u, ⟨huE, huD⟩, rfl⟩, hfu⟩
          · rw [hfi_id u huD] at hfu; exact absurd hfu huD
        · rintro ⟨⟨u, ⟨huE, _⟩, rfl⟩, hfu⟩; exact ⟨⟨u, huE, rfl⟩, hfu⟩
      have hθ_eq : θ₀ * (rBy i) ^ (N - 1) = lam * (A0 * σi) ^ (N - 1) := by
        rw [hA0σ_eq, div_pow]; dsimp only [θ₀]; ring
      rw [himg_eq, hθ_eq]
      rw [inter_assoc, inter_self] at hlt_meas
      exact le_of_lt hlt_meas
    -- Bound ∑' i : I1_y, ENNReal.ofReal ((rBy i)^{N-1}) via gluing + prop_8_1_defect!
    have hI1_y_sum : ∑' i : I1_y, ENNReal.ofReal ((rBy i.val) ^ (N - 1)) ≤
        ENNReal.ofReal (θ₀⁻¹ * C_y *
          (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
            etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
      -- Bound every finite subset F_I ⊆ I1_y and take iSup!
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F_I => ?_
      -- Extract deformation data for each i ∈ F_I
      let σf : I1_y → ℝ := fun i => stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i.val)
      have hrad_pos : ∀ i ∈ F_I, 0 < A0 * σf i := fun i _ =>
        mul_pos hA0_pos (by nlinarith [(hrBy i.val).2.1, (hrBy i.val).2.2.1])
      have hsub_F : ∀ i ∈ F_I, Metric.ball (xBy i.val) (A0 * σf i) ⊆ Metric.ball y (kappaZero * (r₀ / 2)) :=
        fun i _ => (hfav_y i.val i.2).1
      have hdisj_cl : ∀ i ∈ F_I, ∀ j ∈ F_I, i ≠ j →
          Disjoint (Metric.closedBall (xBy i.val) (A0 * σf i)) (Metric.closedBall (xBy j.val) (A0 * σf j)) := by
        intro i _ j _ hij
        have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        have hA0i : A0 * σf i < rBy i.val := by
          have : A0 * σf i = rBy i.val / 100000 := by
            rw [(hrBy i.val).2.1]; dsimp only [Mstop, stopM, stopU, A0, σf]; ring
          linarith [(hrBy i.val).2.2.1]
        have hA0j : A0 * σf j < rBy j.val := by
          have : A0 * σf j = rBy j.val / 100000 := by
            rw [(hrBy j.val).2.1]; dsimp only [Mstop, stopM, stopU, A0, σf]; ring
          linarith [(hrBy j.val).2.2.1]
        exact (hpair_y hne).mono (Metric.closedBall_subset_ball hA0i) (Metric.closedBall_subset_ball hA0j)
      let f_i : I1_y → Euc N → Euc N := fun i => Classical.choose (hfav_y i.val i.2).2
      let K_i : I1_y → ℝ≥0 := fun i => Classical.choose (Classical.choose_spec (hfav_y i.val i.2).2)
      have hspec_i : ∀ i : I1_y,
          LipschitzWith (K_i i) (f_i i) ∧
          closure { z : Euc N | f_i i z ≠ z } ⊆ Metric.ball (xBy i.val) (A0 * σf i) ∧
          (∀ z ∈ E_y ∩ Metric.ball (xBy i.val) (A0 * σf i), f_i i z ∈ Metric.ball (xBy i.val) (A0 * σf i)) ∧
          hausdorffEuc (N - 1) ((f_i i '' E_y) ∩ Metric.ball (xBy i.val) (A0 * σf i)) +
            ENNReal.ofReal (θ₀ * (rBy i.val) ^ (N - 1)) ≤
            hausdorffEuc (N - 1) (E_y ∩ Metric.ball (xBy i.val) (A0 * σf i)) :=
        fun i => Classical.choose_spec (Classical.choose_spec (hfav_y i.val i.2).2)
      have hglue := glue_deform_competitors F_I (fun i => xBy i.val) (fun i => A0 * σf i)
        hrad_pos hsub_F hdisj_cl f_i K_i
        (fun i _ => (hspec_i i).1) (fun i _ => (hspec_i i).2.1) (fun i _ => (hspec_i i).2.2.1)
      set f_F : Euc N → Euc N := fun z =>
        if h : ∃ i ∈ F_I, z ∈ Metric.ball (xBy i.val) (A0 * σf i) then f_i (Classical.choose h) z else z
      set L_F : Set (Euc N) := f_F '' E_y
      -- Apply prop_8_1_defect to (y, r₀ / 2, E_y, L_F)!
      have hdef_y := hDefect M y (r₀ / 2) E_y L_F (by positivity) hy.1 (hBy_sub.trans hB) hhy hβ_y_flat hEy hglue.1
      -- Compare H^{N-1}(E_y ∩ B(y, κ₀ r₀ / 2)) and H^{N-1}(L_F ∩ B(y, κ₀ r₀ / 2)) using pairwise disjoint D_i
      set Byκ := Metric.ball y (kappaZero * (r₀ / 2))
      set U_F : Set (Euc N) := ⋃ i ∈ F_I, Metric.ball (xBy i.val) (A0 * σf i)
      have hUF_sub : U_F ⊆ Byκ := iUnion₂_subset hsub_F
      have hUF_open : IsOpen U_F := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hdisj_open : Set.Pairwise (F_I : Set I1_y)
          (fun i j => Disjoint (Metric.ball (xBy i.val) (A0 * σf i)) (Metric.ball (xBy j.val) (A0 * σf j))) :=
        fun i hi j hj hij => (hdisj_cl i hi j hj hij).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
      have hEy_split : hausdorffEuc (N - 1) (E_y ∩ Byκ) =
          hausdorffEuc (N - 1) ((E_y ∩ Byκ) \ U_F) +
          ∑ i ∈ F_I, hausdorffEuc (N - 1) (E_y ∩ Metric.ball (xBy i.val) (A0 * σf i)) := by
        have h1 : E_y ∩ Byκ = ((E_y ∩ Byκ) \ U_F) ∪ (E_y ∩ U_F) := by
          ext z; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
          by_cases hz : z ∈ U_F
          · exact ⟨fun h => Or.inr ⟨h.1, hz⟩, fun h => h.elim (fun a => a.1) (fun a => ⟨a.1, hUF_sub a.2⟩)⟩
          · exact ⟨fun h => Or.inl ⟨h, hz⟩, fun h => h.elim (fun a => a.1) (fun a => absurd a.2 hz)⟩
        have hdisj : Disjoint ((E_y ∩ Byκ) \ U_F) (E_y ∩ U_F) :=
          Set.disjoint_left.mpr fun z h1 h2 => h1.2 h2.2
        have hmeas : MeasurableSet (E_y ∩ U_F) := by
          obtain ⟨_, FEy, hFEy, hEyF⟩ := hEy_cl
          have heq : E_y ∩ U_F = FEy ∩ U_F := by
            ext z; simp only [mem_inter_iff, hEyF]
            exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩,
              fun ⟨a, b⟩ => ⟨⟨a, (hUF_sub.trans (Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith))) b⟩, b⟩⟩
          rw [heq]; exact hFEy.measurableSet.inter hUF_open.measurableSet
        conv_lhs => rw [h1, measure_union hdisj hmeas]
        congr 1
        have hmu_eq : hausdorffEuc (N - 1) (E_y ∩ U_F) = ((hausdorffEuc (N - 1)).restrict E_y) U_F := by
          rw [Measure.restrict_apply hUF_open.measurableSet, inter_comm]
        rw [hmu_eq, measure_biUnion_finset hdisj_open fun _ _ => measurableSet_ball]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      have hLF_split : hausdorffEuc (N - 1) (L_F ∩ Byκ) =
          hausdorffEuc (N - 1) ((L_F ∩ Byκ) \ U_F) +
          ∑ i ∈ F_I, hausdorffEuc (N - 1) (L_F ∩ Metric.ball (xBy i.val) (A0 * σf i)) := by
        obtain ⟨g, Kg, hg_lip, hg_supp, hg_in, hg_eq⟩ := hglue.1
        have hLF_cl : IsRelClosedIn L_F (Metric.ball y (r₀ / 2)) := by
          change IsRelClosedIn (f_F '' E_y) (Metric.ball y (r₀ / 2))
          rw [hg_eq]
          exact (isRelClosedIn_deform (by positivity : 0 < kappaZero * (r₀ / 2))
            (by rw [kappaZero_eq]; nlinarith) hEy_cl hg_lip hg_supp hg_in).1
        have h1 : L_F ∩ Byκ = ((L_F ∩ Byκ) \ U_F) ∪ (L_F ∩ U_F) := by
          ext z; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
          by_cases hz : z ∈ U_F
          · exact ⟨fun h => Or.inr ⟨h.1, hz⟩, fun h => h.elim (fun a => a.1) (fun a => ⟨a.1, hUF_sub a.2⟩)⟩
          · exact ⟨fun h => Or.inl ⟨h, hz⟩, fun h => h.elim (fun a => a.1) (fun a => absurd a.2 hz)⟩
        have hdisj : Disjoint ((L_F ∩ Byκ) \ U_F) (L_F ∩ U_F) :=
          Set.disjoint_left.mpr fun z h1 h2 => h1.2 h2.2
        have hmeas : MeasurableSet (L_F ∩ U_F) := by
          obtain ⟨_, FLF, hFLF, hLFF⟩ := hLF_cl
          have heq : L_F ∩ U_F = FLF ∩ U_F := by
            ext z; simp only [mem_inter_iff, hLFF]
            exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩,
              fun ⟨a, b⟩ => ⟨⟨a, (hUF_sub.trans (Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith))) b⟩, b⟩⟩
          rw [heq]; exact hFLF.measurableSet.inter hUF_open.measurableSet
        conv_lhs => rw [h1, measure_union hdisj hmeas]
        congr 1
        have hmu_eq : hausdorffEuc (N - 1) (L_F ∩ U_F) = ((hausdorffEuc (N - 1)).restrict L_F) U_F := by
          rw [Measure.restrict_apply hUF_open.measurableSet, inter_comm]
        rw [hmu_eq, measure_biUnion_finset hdisj_open fun _ _ => measurableSet_ball]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      have hout_LF_eq : (L_F ∩ Byκ) \ U_F = (E_y ∩ Byκ) \ U_F := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]
        have h22 := hglue.2.2
        constructor
        · rintro ⟨⟨hzL, hzB⟩, hnot⟩
          have hzE : z ∈ E_y \ U_F := (Set.ext_iff.mp h22 z).mp ⟨hzL, hnot⟩
          exact ⟨⟨hzE.1, hzB⟩, hnot⟩
        · rintro ⟨⟨hzE, hzB⟩, hnot⟩
          have hzL : z ∈ L_F \ U_F := (Set.ext_iff.mp h22 z).mpr ⟨hzE, hnot⟩
          exact ⟨⟨hzL.1, hzB⟩, hnot⟩
      have hsum_gain : hausdorffEuc (N - 1) (L_F ∩ Byκ) +
          ∑ i ∈ F_I, ENNReal.ofReal (θ₀ * (rBy i.val) ^ (N - 1)) ≤
          hausdorffEuc (N - 1) (E_y ∩ Byκ) := by
        rw [hLF_split, hEy_split, hout_LF_eq, add_assoc, ← Finset.sum_add_distrib]
        refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
        rw [hglue.2.1 i hi]
        exact (hspec_i i).2.2.2
      have hLF_Byκ_fin : hausdorffEuc (N - 1) (L_F ∩ Byκ) ≠ ⊤ := by
        have hle := le_trans le_self_add hsum_gain
        have hEy_Byκ_fin : hausdorffEuc (N - 1) (E_y ∩ Byκ) < ⊤ :=
          lt_of_le_of_lt (measure_mono (inter_subset_inter_right E_y
            (Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith)))) hEy_fin
        exact ne_of_lt (lt_of_le_of_lt hle hEy_Byκ_fin)
      have hgain_le_def : ∑ i ∈ F_I, ENNReal.ofReal (θ₀ * (rBy i.val) ^ (N - 1)) ≤
          ENNReal.ofReal (C_def *
            (omegaU M.u M.K Ω y (r₀ / 2) +
             betaK M.K y (r₀ / 2) * badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) +
             etaK M.K y (r₀ / 2) + h.val (r₀ / 2)) * (r₀ / 2) ^ (N - 1)) :=
        (ENNReal.add_le_add_iff_left hLF_Byκ_fin).mp (le_trans hsum_gain hdef_y)
      -- Bound defect RHS at (y, r₀/2) by C_y * (...) * r₀^{N-1}
      have hω_y : omegaU M.u M.K Ω y (r₀ / 2) ≤ (2 : ℝ) ^ (N - 1) * omegaU M.u M.K Ω x₀ r₀ := by
        unfold omegaU
        rw [zpow_one_sub_eq_inv_pow hN, zpow_one_sub_eq_inv_pow hN]
        have hint := integrableOn_symGrad_ball hN ext M hr₀ hB hh
        have hint_le : (∫ z in Metric.ball y (r₀ / 2) \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z)) ≤
            ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z) :=
          setIntegral_mono_set hint (ae_of_all _ fun _ => frobNormSq_nonneg _)
            (Eventually.of_forall (Set.sdiff_subset_sdiff_left hBy_sub))
        have hpow_eq : ((r₀ / 2) ^ (N - 1))⁻¹ = (2 : ℝ) ^ (N - 1) * (r₀ ^ (N - 1))⁻¹ := by
          rw [div_pow, inv_div]; field_simp [ne_of_gt hr₀]
        rw [hpow_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
      have hm_y : badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) ≤
          C_mscale * (2 : ℝ) ^ (N - 1) * (badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) := by
        have hsmall_half : betaK M.K x₀ r₀ + etaK M.K x₀ r₀ ≤ eps0_half :=
          le_trans hsmall (le_trans (min_le_left _ _) (min_le_right _ _))
        have hsub9_y : Metric.ball y (9 * (r₀ / 2) / 10) ⊆ Metric.ball x₀ (9 * r₀ / 10) := fun z hz => by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x₀, Metric.mem_ball.mp hy.2]
        have hms := hMscale_half M x₀ y r₀ (r₀ / 2) E E_y hr₀ hx₀ hB hsmall_half hh
          ⟨hy.1, Metric.ball_subset_ball (by linarith) hy.2⟩ (by linarith) hsub9_y hE hEy
        rwa [hdiv2] at hms
      have hhy_le : h.val (r₀ / 2) ≤ h.val r₀ := h.mono (r₀ / 2) r₀ (by positivity) (by linarith)
      have hdef_bd : C_def * (omegaU M.u M.K Ω y (r₀ / 2) +
          betaK M.K y (r₀ / 2) * badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) +
          etaK M.K y (r₀ / 2) + h.val (r₀ / 2)) * (r₀ / 2) ^ (N - 1) ≤
          C_y * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
            etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) := by
        have hβ1 : betaK M.K x₀ r₀ ≤ 1 := by linarith
        have hmy_nn := badMass_nonneg (K := M.K) (E := E_y) (τ := τ) (τ₁ := τ₁) (M := Mstop) (x₀ := y) (by positivity : 0 < r₀ / 2)
        have hβm_y : betaK M.K y (r₀ / 2) * badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) ≤
            4 * C_mscale * (2 : ℝ) ^ (N - 1) * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
            4 * C_mscale * (2 : ℝ) ^ (N - 1) * etaK M.K x₀ r₀ := by
          have h1 : betaK M.K y (r₀ / 2) * badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) ≤
              (4 * betaK M.K x₀ r₀) * (C_mscale * (2 : ℝ) ^ (N - 1) * (badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀)) :=
            mul_le_mul hβ_y hm_y hmy_nn (by positivity)
          have h2 : 4 * C_mscale * (2 : ℝ) ^ (N - 1) * (betaK M.K x₀ r₀ * etaK M.K x₀ r₀) ≤
              4 * C_mscale * (2 : ℝ) ^ (N - 1) * etaK M.K x₀ r₀ := by
            have : betaK M.K x₀ r₀ * etaK M.K x₀ r₀ ≤ etaK M.K x₀ r₀ := by nlinarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          linarith
        have hpow_le : (r₀ / 2) ^ (N - 1) ≤ r₀ ^ (N - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        have hCy1 : C_def * (2 : ℝ) ^ (N - 1) ≤ C_y :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        have hCy2 : C_def * (4 * C_mscale * (2 : ℝ) ^ (N - 1)) ≤ C_y :=
          mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
        have hCy3 : C_def * (4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) + 1) ≤ C_y :=
          mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
        have hCy4 : C_def ≤ C_y := by
          have : (1 : ℝ) ≤ 4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) + 1 := by
            have : (0 : ℝ) ≤ 4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) := by positivity
            linarith
          nlinarith
        have hsum_le : C_def * (omegaU M.u M.K Ω y (r₀ / 2) +
            betaK M.K y (r₀ / 2) * badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) +
            etaK M.K y (r₀ / 2) + h.val (r₀ / 2)) ≤
            C_y * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
              etaK M.K x₀ r₀ + h.val r₀) := by
          have hA : omegaU M.u M.K Ω y (r₀ / 2) +
              betaK M.K y (r₀ / 2) * badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) +
              etaK M.K y (r₀ / 2) + h.val (r₀ / 2) ≤
              (2 : ℝ) ^ (N - 1) * omegaU M.u M.K Ω x₀ r₀ +
              4 * C_mscale * (2 : ℝ) ^ (N - 1) * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
              (4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) + 1) * etaK M.K x₀ r₀ +
              h.val r₀ := by linarith
          have hB_ := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ C_def)
          nlinarith [mul_nonneg hβ_nn hm_nn]
        have hnn_lhs : 0 ≤ C_def * (omegaU M.u M.K Ω y (r₀ / 2) +
            betaK M.K y (r₀ / 2) * badMass M.K E_y τ τ₁ Mstop y (r₀ / 2) +
            etaK M.K y (r₀ / 2) + h.val (r₀ / 2)) := by
          have h1 := omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := y) (r₀ := r₀ / 2) (by positivity)
          have h2 := betaK_nonneg hN (by positivity : 0 < r₀ / 2) hy.1
          have h3 := etaK_nonneg (K := M.K) (x₀ := y) (r₀ := r₀ / 2) (by positivity)
          have h4 := h.nonneg (r₀ / 2) (by positivity)
          nlinarith [mul_nonneg h2 hmy_nn]
        exact mul_le_mul hsum_le hpow_le (pow_nonneg (by positivity) _) (le_trans hnn_lhs hsum_le)
      -- Divide by θ₀!
      have hfactor : ∑ i ∈ F_I, ENNReal.ofReal (θ₀ * (rBy i.val) ^ (N - 1)) =
          ENNReal.ofReal θ₀ * ∑ i ∈ F_I, ENNReal.ofReal ((rBy i.val) ^ (N - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (le_of_lt hθ₀_pos))
      have hstep := le_trans hgain_le_def (ENNReal.ofReal_le_ofReal hdef_bd)
      rw [hfactor] at hstep
      have hmul_inv := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal θ₀⁻¹) hstep zero_le
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hθ₀_pos),
          ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul_inv
      refine le_trans hmul_inv (ENNReal.ofReal_le_ofReal ?_)
      have : θ₀⁻¹ * (C_y * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) =
        θ₀⁻¹ * C_y * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) := by ring
      linarith
    -- Bound ∑' i : I_sep_y, ENNReal.ofReal ((rBy i)^{N-1})
    have hIsep_y_sum : ∑' i : I_sep_y, ENNReal.ofReal ((rBy i.val) ^ (N - 1)) ≤
        ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
      have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
      have hEyK_eq : (hausdorffEuc (N - 1) (E_y \ M.K)).toReal = etaK M.K y (r₀ / 2) * (r₀ / 2) ^ (N - 1) := by
        have h1 := hEy.2; rw [zpow_one_sub_eq_inv_pow hN] at h1
        calc (hausdorffEuc (N - 1) (E_y \ M.K)).toReal
            = (((r₀ / 2) ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E_y \ M.K)).toReal) * (r₀ / 2) ^ (N - 1) := by
                field_simp [ne_of_gt (pow_pos (by positivity : 0 < r₀ / 2) (N - 1))]
          _ = etaK M.K y (r₀ / 2) * (r₀ / 2) ^ (N - 1) := by rw [h1]
      have hterm : ∀ i : I_sep_y, ENNReal.ofReal ((rBy i.val) ^ (N - 1)) ≤
          ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
            ((hausdorffEuc (N - 1)).restrict (E_y \ M.K)) (Metric.ball (xBy i.val) (rBy i.val)) := by
        intro i
        set σi := stoppingRadius M.K E_y τ τ₁ (r₀ / 2) (xBy i.val)
        have hσi_pos : 0 < σi := by nlinarith [(hrBy i.val).2.1, (hrBy i.val).2.2.1]
        have hσi_le_rB : σi ≤ rBy i.val := by rw [(hrBy i.val).2.1]; nlinarith
        have h1 := hsep_Iy i.val i.2; dsimp only at h1; rw [zpow_one_sub_eq_inv_pow hN] at h1
        have h2 : σi ^ (N - 1) ≤ τ₁⁻¹ * (hausdorffEuc (N - 1) ((E_y ∩ Metric.ball (xBy i.val) σi) \ M.K)).toReal := by
          have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hσi_pos) (N - 1))
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hσi_pos)), one_mul] at hmul
          have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hτ₁_pos))
          have hl : τ₁⁻¹ * (σi ^ (N - 1) * τ₁) = σi ^ (N - 1) := by field_simp [ne_of_gt hτ₁_pos]
          linarith
        have hfin_i : hausdorffEuc (N - 1) ((E_y ∩ Metric.ball (xBy i.val) σi) \ M.K) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hEy_diff_fin)
        have h3 : (rBy i.val) ^ (N - 1) ≤ Mstop ^ (N - 1) * τ₁⁻¹ *
            (hausdorffEuc (N - 1) ((E_y ∩ Metric.ball (xBy i.val) σi) \ M.K)).toReal := by
          rw [(hrBy i.val).2.1, mul_pow]
          have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hM_pos) (N - 1)); linarith
        have hsub_i : (E_y ∩ Metric.ball (xBy i.val) σi) \ M.K ⊆ Metric.ball (xBy i.val) (rBy i.val) ∩ (E_y \ M.K) :=
          fun z ⟨⟨hzE, hzB⟩, hzK⟩ => ⟨Metric.ball_subset_ball hσi_le_rB hzB, hzE, hzK⟩
        rw [Measure.restrict_apply measurableSet_ball]
        calc ENNReal.ofReal ((rBy i.val) ^ (N - 1))
            ≤ ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ *
                (hausdorffEuc (N - 1) ((E_y ∩ Metric.ball (xBy i.val) σi) \ M.K)).toReal) :=
              ENNReal.ofReal_le_ofReal h3
          _ = ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
                hausdorffEuc (N - 1) ((E_y ∩ Metric.ball (xBy i.val) σi) \ M.K) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_i]
          _ ≤ ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
                hausdorffEuc (N - 1) (Metric.ball (xBy i.val) (rBy i.val) ∩ (E_y \ M.K)) :=
              mul_le_mul_of_nonneg_left (measure_mono hsub_i) zero_le
      have hdisj_sub : Pairwise (fun i j : I_sep_y =>
          Disjoint (Metric.ball (xBy i.val) (rBy i.val)) (Metric.ball (xBy j.val) (rBy j.val))) :=
        fun i j hij => hpair_y (fun h => hij (Subtype.ext h))
      have hη_mul : etaK M.K y (r₀ / 2) * (r₀ / 2) ^ (N - 1) ≤ C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
        have h1 := mul_le_mul_of_nonneg_right hη_y (pow_nonneg (by positivity : (0 : ℝ) ≤ r₀ / 2) (N - 1))
        have hsimp : C_flat_N * (2 : ℝ) ^ (N - 1) * etaK M.K x₀ r₀ * (r₀ / 2) ^ (N - 1) =
            C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
          rw [div_pow]; field_simp
        linarith
      calc ∑' i : I_sep_y, ENNReal.ofReal ((rBy i.val) ^ (N - 1))
          ≤ ∑' i : I_sep_y, ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
              ((hausdorffEuc (N - 1)).restrict (E_y \ M.K)) (Metric.ball (xBy i.val) (rBy i.val)) :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
              ∑' i : I_sep_y, ((hausdorffEuc (N - 1)).restrict (E_y \ M.K)) (Metric.ball (xBy i.val) (rBy i.val)) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) *
              ((hausdorffEuc (N - 1)).restrict (E_y \ M.K)) (⋃ i : I_sep_y, Metric.ball (xBy i.val) (rBy i.val)) := by
            rw [measure_iUnion hdisj_sub (fun _ => measurableSet_ball)]
        _ ≤ ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹) * ((hausdorffEuc (N - 1)).restrict (E_y \ M.K)) Set.univ :=
            mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
        _ = ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * (etaK M.K y (r₀ / 2) * (r₀ / 2) ^ (N - 1))) := by
            rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (ne_of_lt hEy_diff_fin), hEyK_eq,
                ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left hη_mul (by positivity : (0 : ℝ) ≤ Mstop ^ (N - 1) * τ₁⁻¹)
            linarith
    -- Cover M.K ∩ badRegion(E_y, y, r₀/2) ∩ B(y, κ₀ r₀ / 4) by 4 B_i^σ for i ∈ I1_y ∪ I_sep_y
    have hcov_y : M.K ∩ badRegion M.K E_y τ τ₁ Mstop y (r₀ / 2) ∩ Metric.ball y (kappaZero * r₀ / 4) ⊆
        (⋃ i : I1_y, M.K ∩ Metric.ball (xBy i.val) (4 * rBy i.val)) ∪
        (⋃ i : I_sep_y, M.K ∩ Metric.ball (xBy i.val) (4 * rBy i.val)) := by
      intro z ⟨⟨hzK, hzBad⟩, hzB⟩
      obtain ⟨i, hzi⟩ := mem_iUnion.mp (hbad_cov_y hzBad)
      have hi_mem : i ∈ I_flat_y ∪ I_sep_y := by rw [hunion_Iy]; trivial
      rcases hi_mem with hi_fl | hi_sp
      · exact Or.inl (mem_iUnion.mpr ⟨⟨i, hi_fl, ⟨z, hzi, hzB⟩⟩, hzK, hzi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi_sp⟩, hzK, hzi⟩)
    have hball4_y : ∀ i : ιy, hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBy i) (4 * rBy i)) ≤
        ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rBy i) ^ (N - 1)) := fun i => by
      have h4_sub : Metric.ball (xBy i) (4 * rBy i) ⊆ Metric.ball y (r₀ / 2) := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z (xBy i) y, Metric.mem_ball.mp (hrBy i).1.2, (hrBy i).2.2.2]
      have h4_pos : 0 < 4 * rBy i := by linarith [(hrBy i).2.2.1]
      have hahlf := (ext.ahlfors_regularity M (xBy i) (4 * rBy i) h4_pos
        ((h4_sub.trans hBy_sub).trans hB)
        (le_trans (h.mono (4 * rBy i) r₀ h4_pos (by linarith [(hrBy i).2.2.2])) hh)).2.1
      rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)] at hahlf
      exact hahlf
    calc hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E_y τ τ₁ Mstop y (r₀ / 2) ∩ Metric.ball y (kappaZero * r₀ / 4))
        ≤ hausdorffEuc (N - 1) (⋃ i : I1_y, M.K ∩ Metric.ball (xBy i.val) (4 * rBy i.val)) +
          hausdorffEuc (N - 1) (⋃ i : I_sep_y, M.K ∩ Metric.ball (xBy i.val) (4 * rBy i.val)) :=
          le_trans (measure_mono hcov_y) (measure_union_le _ _)
      _ ≤ (∑' i : I1_y, hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBy i.val) (4 * rBy i.val))) +
          (∑' i : I_sep_y, hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBy i.val) (4 * rBy i.val))) :=
          add_le_add (measure_iUnion_le _) (measure_iUnion_le _)
      _ ≤ (∑' i : I1_y, ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rBy i.val) ^ (N - 1))) +
          (∑' i : I_sep_y, ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rBy i.val) ^ (N - 1))) :=
          add_le_add (tsum_le_tsum fun i => hball4_y i.val) (tsum_le_tsum fun i => hball4_y i.val)
      _ = ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) *
            ((∑' i : I1_y, ENNReal.ofReal ((rBy i.val) ^ (N - 1))) +
             (∑' i : I_sep_y, ENNReal.ofReal ((rBy i.val) ^ (N - 1)))) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_add]
      _ ≤ ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) *
            (ENNReal.ofReal (θ₀⁻¹ * C_y * (omegaU M.u M.K Ω x₀ r₀ +
              betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) +
             ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add hI1_y_sum hIsep_y_sum) zero_le
      _ ≤ ENNReal.ofReal (C_one_y * (omegaU M.u M.K Ω x₀ r₀ +
            betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
          have hCy_nn : 0 ≤ C_y := by
            dsimp only [C_y]
            exact mul_nonneg (by linarith) (le_trans (by positivity) (le_max_left _ _))
          have hterm1_nn : 0 ≤ θ₀⁻¹ * C_y * (omegaU M.u M.K Ω x₀ r₀ +
              betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) :=
            mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hθ₀_pos)) hCy_nn)
              (by nlinarith [mul_nonneg hβ_nn hm_nn])) (pow_nonneg (le_of_lt hr₀) (N - 1))
          rw [← ENNReal.ofReal_add hterm1_nn (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C_one_y]
          have h1 : etaK M.K x₀ r₀ ≤ omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
              etaK M.K x₀ r₀ + h.val r₀ := by nlinarith [mul_nonneg hβ_nn hm_nn]
          have h2 : Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ ≤
              Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N * (omegaU M.u M.K Ω x₀ r₀ +
                betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : (θ₀⁻¹ * C_y * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
                etaK M.K x₀ r₀ + h.val r₀) + Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀) * r₀ ^ (N - 1) ≤
              (θ₀⁻¹ * C_y + Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N) * (omegaU M.u M.K Ω x₀ r₀ +
                betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) := by
            have := mul_le_mul_of_nonneg_right (by linarith : θ₀⁻¹ * C_y * (omegaU M.u M.K Ω x₀ r₀ +
              betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) +
              Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ ≤
              (θ₀⁻¹ * C_y + Mstop ^ (N - 1) * τ₁⁻¹ * C_flat_N) * (omegaU M.u M.K Ω x₀ r₀ +
                betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀))
              (pow_nonneg (le_of_lt hr₀) (N - 1))
            linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ext.C_Ahlf * (4 : ℝ) ^ (N - 1))
          linarith
  -- Choose E_y for each y ∈ Y
  let Ey_fn : (y : Euc N) → y ∈ Y → Set (Euc N) := fun y hy => Classical.choose (hEy_ex y hy)
  have hEy_spec : ∀ (y : Euc N) (hy : y ∈ Y),
      IsMinSepExt M.K (Ey_fn y hy) y (r₀ / 2) ∧
      hausdorffEuc (N - 1) (M.K ∩ badRegion M.K (Ey_fn y hy) τ τ₁ Mstop y (r₀ / 2) ∩ Metric.ball y (kappaZero * r₀ / 4)) ≤
        ENNReal.ofReal (C_one_y * (omegaU M.u M.K Ω x₀ r₀ +
          betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) :=
    fun y hy => Classical.choose_spec (hEy_ex y hy)
  -- Apply Lemma 7.2 to (M.K ∩ B(x₀, r₀/4), E_quarter, x₀, r₀/4)
  have hflat_q : betaK M.K x₀ (r₀ / 4) + etaK M.K x₀ (r₀ / 4) ≤ barEpsFlat hN ext := by
    have h1 : eps_mass ≤ barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsum : betaK M.K x₀ (r₀ / 4) + etaK M.K x₀ (r₀ / 4) ≤
        (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := by
      have : (0 : ℝ) ≤ C_flat_N * (4 : ℝ) ^ (N - 1) := by positivity
      nlinarith
    calc betaK M.K x₀ (r₀ / 4) + etaK M.K x₀ (r₀ / 4)
        ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := hsum
      _ ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1))) :=
          mul_le_mul_of_nonneg_left (le_trans hsmall h1) (by positivity)
      _ = barEpsFlat hN ext := mul_div_cancel₀ _ (by positivity)
  have hK_fin_q : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x₀ (r₀ / 4)) ∩ Metric.ball x₀ (r₀ / 4)) < ⊤ := by
    rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x₀ (r₀ / 4) (by positivity)
      ((Metric.ball_subset_ball (by linarith)).trans hB)
      (le_trans (h.mono (r₀ / 4) r₀ (by positivity) (by linarith)) hh)).2.1 ENNReal.ofReal_lt_top
  have hflat_q_loc : betaK (M.K ∩ Metric.ball x₀ (r₀ / 4)) x₀ (r₀ / 4) +
      etaK (M.K ∩ Metric.ball x₀ (r₀ / 4)) x₀ (r₀ / 4) ≤ barEpsFlat hN ext := by
    rwa [betaK_eq_inter_ball M.K x₀ (r₀ / 4) subset_rfl, etaK_eq_inter_ball M.K x₀ (r₀ / 4) subset_rfl]
  obtain ⟨_, ιq, hιq_cnt, xBq, rBq, I_flat_q, I_sep_q, _, hrBq_loc, hpair_q, _, hbad_cov_q_loc,
    _, hunion_Iq, hflat_Iq_loc, hsep_Iq_loc, _, _, _, _⟩ :=
    lemma_7_2_geom_fn hN ext (by positivity : 0 < r₀ / 4)
      (isRelClosedIn_inter_ball M.hK_closed ((Metric.ball_subset_ball (by linarith)).trans hB))
      (isCoral_inter_ball M.hK_coral) ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
      hK_fin_q hflat_q_loc ((isMinSepExt_inter_ball subset_rfl).mpr hEq)
  have hσq_eq : ∀ z ∈ Metric.ball x₀ (9 * (r₀ / 4) / 10),
      stoppingRadius (M.K ∩ Metric.ball x₀ (r₀ / 4)) E_quarter τ τ₁ (r₀ / 4) z =
      stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) z := by
    intro z hzB
    have hgood : ∀ t, 0 < t → t ≤ (r₀ / 4) / 10 →
        (IsGoodBall (M.K ∩ Metric.ball x₀ (r₀ / 4)) E_quarter τ τ₁ z t ↔ IsGoodBall M.K E_quarter τ τ₁ z t) := by
      intro t ht ht_le
      have hBt : Metric.ball z t ⊆ Metric.ball x₀ (r₀ / 4) := fun w hw => by
        rw [Metric.mem_ball] at hw hzB ⊢; linarith [dist_triangle w z x₀]
      have hdiff : (E_quarter ∩ Metric.ball z t) \ (M.K ∩ Metric.ball x₀ (r₀ / 4)) = (E_quarter ∩ Metric.ball z t) \ M.K := by
        ext w; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hwK => hnot ⟨hwK, hBt h2⟩⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hw => hnot hw.1⟩
      unfold IsGoodBall; rw [betaK_eq_inter_ball M.K z t hBt, hdiff]
    unfold stoppingRadius; congr 1; congr 1; ext s; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mp (h3 t hst ht)⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mpr (h3 t hst ht)⟩⟩
  have hbad_q_eq : badRegion (M.K ∩ Metric.ball x₀ (r₀ / 4)) E_quarter τ τ₁ Mstop x₀ (r₀ / 4) =
      badRegion M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) := by
    unfold badRegion; ext z; simp only [mem_inter_iff, mem_iUnion]; constructor
    · rintro ⟨hzB, w, ⟨⟨hwK, _⟩, hw9⟩, hσ, hzw⟩
      rw [hσq_eq w hw9] at hσ hzw; exact ⟨hzB, w, ⟨hwK, hw9⟩, hσ, hzw⟩
    · rintro ⟨hzB, w, ⟨hwK, hw9⟩, hσ, hzw⟩
      exact ⟨hzB, w, ⟨⟨hwK, Metric.ball_subset_ball (by linarith) hw9⟩, hw9⟩,
        by rwa [hσq_eq w hw9], by rwa [hσq_eq w hw9]⟩
  have hbad_cov_q : badRegion M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) ⊆ ⋃ j, Metric.ball (xBq j) (4 * rBq j) := by
    rwa [← hbad_q_eq]
  have hrBq : ∀ j, xBq j ∈ M.K ∩ Metric.ball x₀ (9 * (r₀ / 4) / 10) ∧
      rBq j = Mstop * stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) (xBq j) ∧
      0 < rBq j ∧ rBq j ≤ (r₀ / 4) / 200 := fun j => by
    have hj := hrBq_loc j
    exact ⟨⟨hj.1.1.1, hj.1.2⟩, by rw [← hσq_eq (xBq j) hj.1.2]; exact hj.2.1, hj.2.2.1, hj.2.2.2⟩
  have hflat_Iq : ∀ j ∈ I_flat_q, τ ≤ betaK M.K (xBq j) (stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) (xBq j)) := by
    intro j hj
    have h1 := hflat_Iq_loc j hj
    rw [hσq_eq (xBq j) (hrBq j).1.2] at h1
    have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have hσle : stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) (xBq j) ≤ (r₀ / 4) / 200 := by
      nlinarith [(hrBq j).2.1, (hrBq j).2.2.2]
    have hBσ : Metric.ball (xBq j) (stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) (xBq j)) ⊆ Metric.ball x₀ (r₀ / 4) := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xBq j) x₀, Metric.mem_ball.mp (hrBq j).1.2]
    rwa [betaK_eq_inter_ball M.K _ _ hBσ] at h1
  -- Split ιq into Jq1 (flat-stopped AND σ_q ≤ σ_{Ey} for some net ball y ∈ Y containing xBq j) and Jq1ᶜ
  let Jq1 : Set ιq := { j | j ∈ I_flat_q ∧ ∃ (y : Euc N) (hy : y ∈ Y),
    xBq j ∈ Metric.ball y (kappaZero * r₀ / 8) ∧
    stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) (xBq j) ≤
      stoppingRadius M.K (Ey_fn y hy) τ τ₁ (r₀ / 2) (xBq j) }
  have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
  have hJq1_sum : ∑' j : Jq1, ENNReal.ofReal ((rBq j.val) ^ (N - 1)) ≤
      ENNReal.ofReal (ext.C_Ahlf * M_cov * C_one_y *
        (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
    have hK_fin0 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₀) < ⊤ :=
      lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
    have hterm : ∀ j : Jq1, ENNReal.ofReal ((rBq j.val) ^ (N - 1)) ≤
        ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xBq j.val) (rBq j.val)) := by
      intro j
      have hBj_sub : Metric.ball (xBq j.val) (rBq j.val) ⊆ Metric.ball x₀ r₀ := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z (xBq j.val) x₀, Metric.mem_ball.mp (hrBq j.val).1.2, (hrBq j.val).2.2.2]
      have hahlf := (ext.ahlfors_regularity M (xBq j.val) (rBq j.val) (hrBq j.val).2.2.1
        (hBj_sub.trans hB) (le_trans (h.mono (rBq j.val) r₀ (hrBq j.val).2.2.1 (by linarith [(hrBq j.val).2.2.2])) hh)).2.2
        (hrBq j.val).1.1
      have hfin_j : hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBq j.val) (rBq j.val)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K hBj_sub)) hK_fin0)
      have h1 : (rBq j.val) ^ (N - 1) ≤ ext.C_Ahlf * (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBq j.val) (rBq j.val))).toReal := by
        have := mul_le_mul_of_nonneg_left hahlf (le_of_lt hCA_pos)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hCA_pos), one_mul] at this; exact this
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      calc ENNReal.ofReal ((rBq j.val) ^ (N - 1))
          ≤ ENNReal.ofReal (ext.C_Ahlf * (hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBq j.val) (rBq j.val))).toReal) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBq j.val) (rBq j.val)) := by
            rw [ENNReal.ofReal_mul (le_of_lt hCA_pos), ENNReal.ofReal_toReal hfin_j]
    have hsub_union : (⋃ j : Jq1, M.K ∩ Metric.ball (xBq j.val) (rBq j.val)) ⊆
        ⋃ y : Y, (M.K ∩ badRegion M.K (Ey_fn y.val y.2) τ τ₁ Mstop y.val (r₀ / 2) ∩
          Metric.ball y.val (kappaZero * r₀ / 4)) := by
      intro z hz
      obtain ⟨j, hzK, hzj⟩ := mem_iUnion.mp hz
      obtain ⟨hj_flat, y, hyY, hxj_y, hσ_le⟩ := j.2
      -- Bound rBq j ≤ κ₀ r₀ / 8 so B(xBq j, rBq j) ⊆ B(y, κ₀ r₀ / 4)
      have hrBq_small : rBq j.val ≤ kappaZero * r₀ / 8 := by
        set σj := stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) (xBq j.val)
        have hσj_pos : 0 < σj := by nlinarith [(hrBq j.val).2.1, (hrBq j.val).2.2.1]
        have hσj_le : σj ≤ (r₀ / 4) / 200 := by nlinarith [(hrBq j.val).2.1, (hrBq j.val).2.2.2]
        have hBσ : Metric.ball (xBq j.val) σj ⊆ Metric.ball x₀ (r₀ / 4) := fun w hw => by
          rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w (xBq j.val) x₀, Metric.mem_ball.mp (hrBq j.val).1.2]
        have hβj_le := betaK_shift_le hN hσj_pos (by positivity : 0 < r₀ / 4) (hrBq j.val).1.1 hx₀ hBσ
        have hτ_le := le_trans (hflat_Iq j.val hj_flat) hβj_le
        have h1 := mul_le_mul_of_nonneg_left hτ_le (le_of_lt hσj_pos)
        have h2 : σj * ((2 * (r₀ / 4) / σj) * betaK M.K x₀ (r₀ / 4)) = (r₀ / 2) * betaK M.K x₀ (r₀ / 4) := by
          field_simp [ne_of_gt hσj_pos]; ring
        have hσ_bd : σj ≤ τ⁻¹ * (r₀ / 2) * betaK M.K x₀ (r₀ / 4) := by
          have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hτ_pos))
          rw [h2] at h3
          have hl : τ⁻¹ * (σj * τ) = σj := by field_simp [ne_of_gt hτ_pos]
          linarith
        have heps_κ : betaK M.K x₀ r₀ ≤ kappaZero * τ / (1000 * Mstop) :=
          le_trans (by linarith) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        have h4 : Mstop * (τ⁻¹ * (r₀ / 2) * (4 * betaK M.K x₀ r₀)) ≤ kappaZero * r₀ / 8 := by
          have hmul := mul_le_mul_of_nonneg_left heps_κ (by positivity : (0 : ℝ) ≤ 2 * Mstop * τ⁻¹ * r₀)
          have hlhs_eq : Mstop * (τ⁻¹ * (r₀ / 2) * (4 * betaK M.K x₀ r₀)) = 2 * Mstop * τ⁻¹ * r₀ * betaK M.K x₀ r₀ := by ring
          have hrhs : 2 * Mstop * τ⁻¹ * r₀ * (kappaZero * τ / (1000 * Mstop)) = kappaZero * r₀ / 500 := by
            field_simp [ne_of_gt hM_pos, ne_of_gt hτ_pos]; ring
          have h500 : kappaZero * r₀ / 500 ≤ kappaZero * r₀ / 8 := by
            have : 0 < kappaZero * r₀ := mul_pos hκ_pos hr₀; linarith
          linarith
        have h5 : rBq j.val ≤ Mstop * (τ⁻¹ * (r₀ / 2) * betaK M.K x₀ (r₀ / 4)) := by
          rw [(hrBq j.val).2.1]; exact mul_le_mul_of_nonneg_left hσ_bd (le_of_lt hM_pos)
        have h6 : Mstop * (τ⁻¹ * (r₀ / 2) * betaK M.K x₀ (r₀ / 4)) ≤ Mstop * (τ⁻¹ * (r₀ / 2) * (4 * betaK M.K x₀ r₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ_q (by positivity)) (le_of_lt hM_pos)
        linarith
      have hzy : z ∈ Metric.ball y (kappaZero * r₀ / 4) := by
        rw [Metric.mem_ball] at hzj hxj_y ⊢; linarith [dist_triangle z (xBq j.val) y]
      have hzBy : z ∈ Metric.ball y (r₀ / 2) := Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith) hzy
      have hxj_y9 : xBq j.val ∈ Metric.ball y (9 * (r₀ / 2) / 10) :=
        Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith) hxj_y
      have hσy_pos : 0 < stoppingRadius M.K (Ey_fn y hyY) τ τ₁ (r₀ / 2) (xBq j.val) :=
        lt_of_lt_of_le (by nlinarith [(hrBq j.val).2.1, (hrBq j.val).2.2.1]) hσ_le
      have hr_le : rBq j.val ≤ Mstop * stoppingRadius M.K (Ey_fn y hyY) τ τ₁ (r₀ / 2) (xBq j.val) := by
        rw [(hrBq j.val).2.1]; exact mul_le_mul_of_nonneg_left hσ_le (le_of_lt hM_pos)
      exact mem_iUnion.mpr ⟨⟨y, hyY⟩, ⟨hzK, hzBy, mem_iUnion₂.mpr ⟨xBq j.val, ⟨(hrBq j.val).1.1, hxj_y9⟩,
        mem_iUnion.mpr ⟨hσy_pos, Metric.ball_subset_ball hr_le hzj⟩⟩⟩, hzy⟩
    have hdisj_sub : Pairwise (fun i j : Jq1 =>
        Disjoint (Metric.ball (xBq i.val) (rBq i.val)) (Metric.ball (xBq j.val) (rBq j.val))) :=
      fun i j hij => hpair_q (fun h => hij (Subtype.ext h))
    calc ∑' j : Jq1, ENNReal.ofReal ((rBq j.val) ^ (N - 1))
        ≤ ∑' j : Jq1, ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xBq j.val) (rBq j.val)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal ext.C_Ahlf * ∑' j : Jq1, ((hausdorffEuc (N - 1)).restrict M.K) (Metric.ball (xBq j.val) (rBq j.val)) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ext.C_Ahlf * ((hausdorffEuc (N - 1)).restrict M.K) (⋃ j : Jq1, Metric.ball (xBq j.val) (rBq j.val)) := by
          rw [measure_iUnion hdisj_sub (fun _ => measurableSet_ball)]
      _ = ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1) (⋃ j : Jq1, M.K ∩ Metric.ball (xBq j.val) (rBq j.val)) := by
          have hopen : IsOpen (⋃ j : Jq1, Metric.ball (xBq j.val) (rBq j.val)) := isOpen_iUnion fun _ => Metric.isOpen_ball
          rw [Measure.restrict_apply hopen.measurableSet, inter_comm, inter_iUnion]
      _ ≤ ENNReal.ofReal ext.C_Ahlf * hausdorffEuc (N - 1)
            (⋃ y : Y, (M.K ∩ badRegion M.K (Ey_fn y.val y.2) τ τ₁ Mstop y.val (r₀ / 2) ∩
              Metric.ball y.val (kappaZero * r₀ / 4))) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_union) zero_le
      _ ≤ ENNReal.ofReal ext.C_Ahlf * ∑' y : Y, hausdorffEuc (N - 1)
            (M.K ∩ badRegion M.K (Ey_fn y.val y.2) τ τ₁ Mstop y.val (r₀ / 2) ∩
              Metric.ball y.val (kappaZero * r₀ / 4)) :=
          mul_le_mul_of_nonneg_left (measure_iUnion_le _) zero_le
      _ ≤ ENNReal.ofReal ext.C_Ahlf * ∑' _y : Y, ENNReal.ofReal (C_one_y *
            (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
              etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left (tsum_le_tsum fun y => (hEy_spec y.val y.2).2) zero_le
      _ = ENNReal.ofReal ext.C_Ahlf * ((Y.card : ℝ≥0∞) * ENNReal.ofReal (C_one_y *
            (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
              etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1))) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (ext.C_Ahlf * M_cov * C_one_y *
            (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
              etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
          have hC1_nn : 0 ≤ C_one_y := by
            dsimp only [C_one_y, C_y]
            have hCy_nn : 0 ≤ C_def * max ((2 : ℝ) ^ (N - 1))
              (max (4 * C_mscale * (2 : ℝ) ^ (N - 1)) (4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) + 1)) :=
              mul_nonneg (by linarith) (le_trans (by positivity) (le_max_left _ _))
            positivity
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (le_of_lt hCA_pos)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hC1_term_nn : 0 ≤ C_one_y * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
                etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) :=
            mul_nonneg (mul_nonneg hC1_nn (by nlinarith [mul_nonneg hβ_nn hm_nn])) (pow_nonneg (le_of_lt hr₀) (N - 1))
          have hmul := mul_le_mul_of_nonneg_right hYcard_le hC1_term_nn
          have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hCA_pos)
          linarith
  have hJq2_sum : ∑' j : (Jq1ᶜ : Set ιq), ENNReal.ofReal ((rBq j.val) ^ (N - 1)) ≤
      ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
    obtain ⟨_, _, _, _, _, _, _, hEq_diff_fin⟩ := hEq.1
    have hEqK_eq : (hausdorffEuc (N - 1) (E_quarter \ M.K)).toReal = etaK M.K x₀ (r₀ / 4) * (r₀ / 4) ^ (N - 1) := by
      have h1 := hEq.2; rw [zpow_one_sub_eq_inv_pow hN] at h1
      calc (hausdorffEuc (N - 1) (E_quarter \ M.K)).toReal
          = (((r₀ / 4) ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E_quarter \ M.K)).toReal) * (r₀ / 4) ^ (N - 1) := by
              field_simp [ne_of_gt (pow_pos (by positivity : 0 < r₀ / 4) (N - 1))]
        _ = etaK M.K x₀ (r₀ / 4) * (r₀ / 4) ^ (N - 1) := by rw [h1]
    have hterm : ∀ j : (Jq1ᶜ : Set ιq), ENNReal.ofReal ((rBq j.val) ^ (N - 1)) ≤
        ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
          ((hausdorffEuc (N - 1)).restrict (E_quarter \ M.K)) (Metric.ball (xBq j.val) (rBq j.val)) := by
      intro j
      set σq := stoppingRadius M.K E_quarter τ τ₁ (r₀ / 4) (xBq j.val)
      have hσq_pos : 0 < σq := by nlinarith [(hrBq j.val).2.1, (hrBq j.val).2.2.1]
      have hσq_le : σq ≤ (r₀ / 4) / 200 := by nlinarith [(hrBq j.val).2.1, (hrBq j.val).2.2.2]
      by_cases hj_sep : j.val ∈ I_sep_q
      · have h1 := hsep_Iq_loc j.val hj_sep; dsimp only at h1
        rw [hσq_eq (xBq j.val) (hrBq j.val).1.2, zpow_one_sub_eq_inv_pow hN] at h1
        have hBσ : Metric.ball (xBq j.val) σq ⊆ Metric.ball x₀ (r₀ / 4) := fun z hz => by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xBq j.val) x₀, Metric.mem_ball.mp (hrBq j.val).1.2]
        have hdiff : (E_quarter ∩ Metric.ball (xBq j.val) σq) \ (M.K ∩ Metric.ball x₀ (r₀ / 4)) =
            (E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
          · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBσ h2⟩⟩
          · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
        rw [hdiff] at h1
        have h2 : σq ^ (N - 1) ≤ τ₁⁻¹ * (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K)).toReal := by
          have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hσq_pos) (N - 1))
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hσq_pos)), one_mul] at hmul
          have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hτ₁_pos))
          have hl : τ₁⁻¹ * (σq ^ (N - 1) * τ₁) = σq ^ (N - 1) := by field_simp [ne_of_gt hτ₁_pos]
          linarith
        have hfin_j : hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hEq_diff_fin)
        have hr_pow : (rBq j.val) ^ (N - 1) ≤ (2 * Mstop) ^ (N - 1) * τ₁⁻¹ *
            (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K)).toReal := by
          have hMle : Mstop ^ (N - 1) ≤ (2 * Mstop) ^ (N - 1) := pow_le_pow_left₀ (le_of_lt hM_pos) (by linarith) _
          rw [(hrBq j.val).2.1, mul_pow]
          calc Mstop ^ (N - 1) * σq ^ (N - 1) ≤ (2 * Mstop) ^ (N - 1) * σq ^ (N - 1) :=
                mul_le_mul_of_nonneg_right hMle (pow_nonneg (le_of_lt hσq_pos) _)
            _ ≤ (2 * Mstop) ^ (N - 1) * (τ₁⁻¹ * (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K)).toReal) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K)).toReal := by ring
        have hσ_le_rB : σq ≤ rBq j.val := by rw [(hrBq j.val).2.1]; nlinarith
        have hsub_j : (E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K ⊆ Metric.ball (xBq j.val) (rBq j.val) ∩ (E_quarter \ M.K) :=
          fun z ⟨⟨hzE, hzB⟩, hzK⟩ => ⟨Metric.ball_subset_ball hσ_le_rB hzB, hzE, hzK⟩
        rw [Measure.restrict_apply measurableSet_ball]
        calc ENNReal.ofReal ((rBq j.val) ^ (N - 1))
            ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ *
                (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K)).toReal) :=
              ENNReal.ofReal_le_ofReal hr_pow
          _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
                hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) σq) \ M.K) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_j]
          _ ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
                hausdorffEuc (N - 1) (Metric.ball (xBq j.val) (rBq j.val) ∩ (E_quarter \ M.K)) :=
              mul_le_mul_of_nonneg_left (measure_mono hsub_j) zero_le
      · -- j ∈ I_flat_q, pick y ∈ Y with xBq j ∈ B(y, κ₀ r₀ / 8), so σ_{Ey} < σq!
        have hj_flat : j.val ∈ I_flat_q := by
          have : j.val ∈ I_flat_q ∪ I_sep_q := by rw [hunion_Iq]; trivial
          exact this.resolve_right hj_sep
        have hxj_S : xBq j.val ∈ M.K ∩ Metric.ball x₀ (r₀ / 4) :=
          ⟨(hrBq j.val).1.1, Metric.ball_subset_ball (by linarith) (hrBq j.val).1.2⟩
        obtain ⟨y, hyY, hxj_y⟩ := mem_iUnion₂.mp (hYcov hxj_S)
        set σy := stoppingRadius M.K (Ey_fn y hyY) τ τ₁ (r₀ / 2) (xBq j.val)
        have hlt : σy < σq := by
          by_contra hge; push Not at hge
          exact j.2 ⟨hj_flat, y, hyY, hxj_y, hge⟩
        -- Apply Lemma 7.2(1) to Ey_fn y hyY on B(y, r₀/2)
        have hy : y ∈ M.K ∩ Metric.ball x₀ (r₀ / 4) := hYS hyY
        have hBy_sub : Metric.ball y (r₀ / 2) ⊆ Metric.ball x₀ r₀ := fun z hz => by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x₀, Metric.mem_ball.mp hy.2]
        have hhy : h.val (r₀ / 2) ≤ ext.eps_Ahlf := le_trans (h.mono (r₀ / 2) r₀ (by positivity) (by linarith)) hh
        have ⟨hη_y, hβ_y⟩ := heta_sub y hy (r₀ / 2) (by linarith) le_rfl
        have hdiv2 : r₀ / (r₀ / 2) = 2 := by field_simp [ne_of_gt hr₀]
        have h2div2 : 2 * r₀ / (r₀ / 2) = 4 := by field_simp [ne_of_gt hr₀]; norm_num
        rw [hdiv2] at hη_y; rw [h2div2] at hβ_y
        have hK_fin_y : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball y (r₀ / 2)) ∩ Metric.ball y (r₀ / 2)) < ⊤ := by
          rw [inter_assoc, inter_self]
          exact lt_of_le_of_lt (ext.ahlfors_regularity M y (r₀ / 2) (by positivity) (hBy_sub.trans hB) hhy).2.1
            ENNReal.ofReal_lt_top
        have hflat_y_loc : betaK (M.K ∩ Metric.ball y (r₀ / 2)) y (r₀ / 2) +
            etaK (M.K ∩ Metric.ball y (r₀ / 2)) y (r₀ / 2) ≤ barEpsFlat hN ext := by
          rw [betaK_eq_inter_ball M.K y (r₀ / 2) subset_rfl, etaK_eq_inter_ball M.K y (r₀ / 2) subset_rfl]
          have h1 : eps_mass ≤ barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          have hpow24 : (2 : ℝ) ^ (N - 1) ≤ (4 : ℝ) ^ (N - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hsum : betaK M.K y (r₀ / 2) + etaK M.K y (r₀ / 2) ≤
              (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := by
            have : C_flat_N * (2 : ℝ) ^ (N - 1) ≤ C_flat_N * (4 : ℝ) ^ (N - 1) :=
              mul_le_mul_of_nonneg_left hpow24 (by linarith)
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C_flat_N) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (N - 1))]
          calc betaK M.K y (r₀ / 2) + etaK M.K y (r₀ / 2)
              ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (betaK M.K x₀ r₀ + etaK M.K x₀ r₀) := hsum
            _ ≤ (4 + C_flat_N * (4 : ℝ) ^ (N - 1)) * (barEpsFlat hN ext / (4 + C_flat_N * (4 : ℝ) ^ (N - 1))) :=
                mul_le_mul_of_nonneg_left (le_trans hsmall h1) (by positivity)
            _ = barEpsFlat hN ext := mul_div_cancel₀ _ (by positivity)
        have h72_y := (lemma_7_2_geom_fn hN ext (by positivity : 0 < r₀ / 2)
          (isRelClosedIn_inter_ball M.hK_closed (hBy_sub.trans hB))
          (isCoral_inter_ball M.hK_coral) ⟨hy.1, Metric.mem_ball_self (by positivity)⟩
          hK_fin_y hflat_y_loc ((isMinSepExt_inter_ball subset_rfl).mpr (hEy_spec y hyY).1)).1
        -- Pick s ∈ (max σy (σq/2), σq) and find t ∈ [s, σq] failing IsGoodBall for E_quarter!
        let s : ℝ := max ((σy + σq) / 2) (σq / 2)
        have hs_gt : σy < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hs_lt : s < σq := max_lt (by linarith) (by linarith)
        have hs_half : σq / 2 ≤ s := le_max_right _ _
        have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_half
        have hnot_all : ¬ ∀ t : ℝ, s ≤ t → t ≤ (r₀ / 4) / 10 → IsGoodBall M.K E_quarter τ τ₁ (xBq j.val) t := by
          intro hall
          have hmem : s ∈ { s' : ℝ | 0 < s' ∧ s' ≤ (r₀ / 4) / 10 ∧
              ∀ t : ℝ, s' ≤ t → t ≤ (r₀ / 4) / 10 → IsGoodBall M.K E_quarter τ τ₁ (xBq j.val) t } ∪ {(r₀ / 4) / 10} :=
            Or.inl ⟨hs_pos, by linarith, hall⟩
          have hbdd : BddBelow ({ s' : ℝ | 0 < s' ∧ s' ≤ (r₀ / 4) / 10 ∧
              ∀ t : ℝ, s' ≤ t → t ≤ (r₀ / 4) / 10 → IsGoodBall M.K E_quarter τ τ₁ (xBq j.val) t } ∪ {(r₀ / 4) / 10}) :=
            ⟨0, by rintro u (⟨hu, _⟩ | rfl); exact le_of_lt hu; positivity⟩
          have hcs : σq ≤ s := by unfold σq stoppingRadius; exact csInf_le hbdd hmem
          linarith
        push Not at hnot_all
        obtain ⟨t, hst, ht_le, hnotgood⟩ := hnot_all
        have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
        have ht_le_σq : t ≤ σq := by
          by_contra hgt; push Not at hgt
          have hne : ({ s' : ℝ | 0 < s' ∧ s' ≤ (r₀ / 4) / 10 ∧
              ∀ u : ℝ, s' ≤ u → u ≤ (r₀ / 4) / 10 → IsGoodBall M.K E_quarter τ τ₁ (xBq j.val) u } ∪ {(r₀ / 4) / 10}).Nonempty :=
            ⟨(r₀ / 4) / 10, Or.inr rfl⟩
          obtain ⟨s', hs'_mem, hs'_lt⟩ := exists_lt_of_csInf_lt hne hgt
          rcases hs'_mem with ⟨_, _, hs'_good⟩ | rfl
          · exact hnotgood (hs'_good t (le_of_lt hs'_lt) ht_le)
          · linarith
        -- Since σy < t ≤ (r₀/4)/10 ≤ (r₀/2)/10, betaK M.K (xBq j) t ≤ τ by h72_y!
        have hxj_y9 : xBq j.val ∈ Metric.ball y (9 * (r₀ / 2) / 10) :=
          Metric.ball_subset_ball (by rw [kappaZero_eq]; nlinarith) hxj_y
        have hσy_loc_eq : stoppingRadius (M.K ∩ Metric.ball y (r₀ / 2)) (Ey_fn y hyY) τ τ₁ (r₀ / 2) (xBq j.val) = σy := by
          have hgood : ∀ u, 0 < u → u ≤ (r₀ / 2) / 10 →
              (IsGoodBall (M.K ∩ Metric.ball y (r₀ / 2)) (Ey_fn y hyY) τ τ₁ (xBq j.val) u ↔
              IsGoodBall M.K (Ey_fn y hyY) τ τ₁ (xBq j.val) u) := by
            intro u hu hu_le
            have hBu : Metric.ball (xBq j.val) u ⊆ Metric.ball y (r₀ / 2) := fun w hw => by
              rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w (xBq j.val) y, Metric.mem_ball.mp hxj_y9]
            have hdiff : (Ey_fn y hyY ∩ Metric.ball (xBq j.val) u) \ (M.K ∩ Metric.ball y (r₀ / 2)) =
                (Ey_fn y hyY ∩ Metric.ball (xBq j.val) u) \ M.K := by
              ext w; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
              · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hwK => hnot ⟨hwK, hBu h2⟩⟩
              · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hw => hnot hw.1⟩
            unfold IsGoodBall; rw [betaK_eq_inter_ball M.K (xBq j.val) u hBu, hdiff]
          unfold stoppingRadius σy; congr 1; congr 1; ext s'; simp only [mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hsu hu => (hgood u (lt_of_lt_of_le h1 hsu) hu).mp (h3 u hsu hu)⟩,
                 fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hsu hu => (hgood u (lt_of_lt_of_le h1 hsu) hu).mpr (h3 u hsu hu)⟩⟩
        have hβ_good : betaK M.K (xBq j.val) t ≤ τ := by
          have h1 := (h72_y (xBq j.val) ⟨⟨(hrBq j.val).1.1, Metric.ball_subset_ball (by linarith) hxj_y9⟩, hxj_y9⟩
            t (by rw [hσy_loc_eq]; linarith) (by linarith)).1
          have hBt : Metric.ball (xBq j.val) t ⊆ Metric.ball y (r₀ / 2) := fun z hz => by
            rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xBq j.val) y, Metric.mem_ball.mp hxj_y9]
          rwa [betaK_eq_inter_ball M.K (xBq j.val) t hBt] at h1
        have hsep_fail : τ₁ < t ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K)).toReal := by
          unfold IsGoodBall at hnotgood; push Not at hnotgood; exact hnotgood hβ_good
        rw [zpow_one_sub_eq_inv_pow hN] at hsep_fail
        have ht_bd : t ^ (N - 1) ≤ τ₁⁻¹ * (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K)).toReal := by
          have h1 := mul_le_mul_of_nonneg_left (le_of_lt hsep_fail) (pow_nonneg (le_of_lt ht_pos) (N - 1))
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ht_pos)), one_mul] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hτ₁_pos))
          have hl : τ₁⁻¹ * (t ^ (N - 1) * τ₁) = t ^ (N - 1) := by field_simp [ne_of_gt hτ₁_pos]
          linarith
        have hrB_le_2Mt : rBq j.val ≤ 2 * Mstop * t := by rw [(hrBq j.val).2.1]; nlinarith
        have hrB_pow : (rBq j.val) ^ (N - 1) ≤ (2 * Mstop) ^ (N - 1) * τ₁⁻¹ *
            (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K)).toReal := by
          calc (rBq j.val) ^ (N - 1) ≤ (2 * Mstop * t) ^ (N - 1) :=
                pow_le_pow_left₀ (le_of_lt (hrBq j.val).2.2.1) hrB_le_2Mt _
            _ = (2 * Mstop) ^ (N - 1) * t ^ (N - 1) := mul_pow _ _ _
            _ ≤ (2 * Mstop) ^ (N - 1) * (τ₁⁻¹ * (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K)).toReal) :=
                mul_le_mul_of_nonneg_left ht_bd (by positivity)
            _ = (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K)).toReal := by ring
        have hfin_j : hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hEq_diff_fin)
        have ht_le_rB : t ≤ rBq j.val := by rw [(hrBq j.val).2.1]; nlinarith
        have hsub_j : (E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K ⊆ Metric.ball (xBq j.val) (rBq j.val) ∩ (E_quarter \ M.K) :=
          fun z ⟨⟨hzE, hzB⟩, hzK⟩ => ⟨Metric.ball_subset_ball ht_le_rB hzB, hzE, hzK⟩
        rw [Measure.restrict_apply measurableSet_ball]
        calc ENNReal.ofReal ((rBq j.val) ^ (N - 1))
            ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ *
                (hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K)).toReal) :=
              ENNReal.ofReal_le_ofReal hrB_pow
          _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
                hausdorffEuc (N - 1) ((E_quarter ∩ Metric.ball (xBq j.val) t) \ M.K) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_j]
          _ ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
                hausdorffEuc (N - 1) (Metric.ball (xBq j.val) (rBq j.val) ∩ (E_quarter \ M.K)) :=
              mul_le_mul_of_nonneg_left (measure_mono hsub_j) zero_le
    have hdisj_sub : Pairwise (fun i j : (Jq1ᶜ : Set ιq) =>
        Disjoint (Metric.ball (xBq i.val) (rBq i.val)) (Metric.ball (xBq j.val) (rBq j.val))) :=
      fun i j hij => hpair_q (fun h => hij (Subtype.ext h))
    have hηq_mul : etaK M.K x₀ (r₀ / 4) * (r₀ / 4) ^ (N - 1) ≤ C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hη_q (pow_nonneg (by positivity : (0 : ℝ) ≤ r₀ / 4) (N - 1))
      have hsimp : C_flat_N * (4 : ℝ) ^ (N - 1) * etaK M.K x₀ r₀ * (r₀ / 4) ^ (N - 1) =
          C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by rw [div_pow]; field_simp
      linarith
    calc ∑' j : (Jq1ᶜ : Set ιq), ENNReal.ofReal ((rBq j.val) ^ (N - 1))
        ≤ ∑' j : (Jq1ᶜ : Set ιq), ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
            ((hausdorffEuc (N - 1)).restrict (E_quarter \ M.K)) (Metric.ball (xBq j.val) (rBq j.val)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
            ∑' j : (Jq1ᶜ : Set ιq), ((hausdorffEuc (N - 1)).restrict (E_quarter \ M.K)) (Metric.ball (xBq j.val) (rBq j.val)) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) *
            ((hausdorffEuc (N - 1)).restrict (E_quarter \ M.K)) (⋃ j : (Jq1ᶜ : Set ιq), Metric.ball (xBq j.val) (rBq j.val)) := by
          rw [measure_iUnion hdisj_sub (fun _ => measurableSet_ball)]
      _ ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹) * ((hausdorffEuc (N - 1)).restrict (E_quarter \ M.K)) Set.univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * (etaK M.K x₀ (r₀ / 4) * (r₀ / 4) ^ (N - 1))) := by
          rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (ne_of_lt hEq_diff_fin), hEqK_eq,
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hηq_mul (by positivity : (0 : ℝ) ≤ (2 * Mstop) ^ (N - 1) * τ₁⁻¹)
          linarith
  -- Combine Jq1 and Jq1ᶜ to bound H^{N-1}(M.K ∩ badRegion(E_quarter, x₀, r₀/4)) and multiply by (r₀/4)^{1-N}
  have hcov_q : M.K ∩ badRegion M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4) ⊆
      ⋃ j : ιq, M.K ∩ Metric.ball (xBq j) (4 * rBq j) := by
    intro z ⟨hzK, hzBad⟩
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hbad_cov_q hzBad)
    exact mem_iUnion.mpr ⟨j, hzK, hzj⟩
  have hball4_q : ∀ j : ιq, hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBq j) (4 * rBq j)) ≤
      ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rBq j) ^ (N - 1)) := fun j => by
    have h4_sub : Metric.ball (xBq j) (4 * rBq j) ⊆ Metric.ball x₀ (r₀ / 4) := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (xBq j) x₀, Metric.mem_ball.mp (hrBq j).1.2, (hrBq j).2.2.2]
    have h4_pos : 0 < 4 * rBq j := by linarith [(hrBq j).2.2.1]
    have hahlf := (ext.ahlfors_regularity M (xBq j) (4 * rBq j) h4_pos
      ((h4_sub.trans (Metric.ball_subset_ball (by linarith))).trans hB)
      (le_trans (h.mono (4 * rBq j) r₀ h4_pos (by linarith [(hrBq j).2.2.2])) hh)).2.1
    rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)] at hahlf
    exact hahlf
  have hsplit_q : ∑' j : ιq, ENNReal.ofReal ((rBq j) ^ (N - 1)) =
      (∑' j : Jq1, ENNReal.ofReal ((rBq j.val) ^ (N - 1))) +
      (∑' j : (Jq1ᶜ : Set ιq), ENNReal.ofReal ((rBq j.val) ^ (N - 1))) :=
    ennreal_tsum_split Jq1 (fun j => ENNReal.ofReal ((rBq j) ^ (N - 1)))
  have hbad_q_meas : hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4)) ≤
      ENNReal.ofReal (((4 : ℝ) ^ (N - 1))⁻¹ * C_part1 *
        (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
    have hC1_nn : 0 ≤ C_one_y := by
      dsimp only [C_one_y, C_y]
      have hCy_nn : 0 ≤ C_def * max ((2 : ℝ) ^ (N - 1))
        (max (4 * C_mscale * (2 : ℝ) ^ (N - 1)) (4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) + 1)) :=
        mul_nonneg (by linarith) (le_trans (by positivity) (le_max_left _ _))
      positivity
    calc hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E_quarter τ τ₁ Mstop x₀ (r₀ / 4))
        ≤ hausdorffEuc (N - 1) (⋃ j : ιq, M.K ∩ Metric.ball (xBq j) (4 * rBq j)) := measure_mono hcov_q
      _ ≤ ∑' j : ιq, hausdorffEuc (N - 1) (M.K ∩ Metric.ball (xBq j) (4 * rBq j)) := measure_iUnion_le _
      _ ≤ ∑' j : ιq, ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rBq j) ^ (N - 1)) :=
          tsum_le_tsum hball4_q
      _ = ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * ∑' j : ιq, ENNReal.ofReal ((rBq j) ^ (N - 1)) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) *
            (ENNReal.ofReal (ext.C_Ahlf * M_cov * C_one_y *
              (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
                etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) +
             ENNReal.ofReal ((2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ * r₀ ^ (N - 1))) := by
          rw [hsplit_q]; exact mul_le_mul_of_nonneg_left (add_le_add hJq1_sum hJq2_sum) zero_le
      _ ≤ ENNReal.ofReal (((4 : ℝ) ^ (N - 1))⁻¹ * C_part1 *
            (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
              etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) := by
          have hterm_q1_nn : 0 ≤ ext.C_Ahlf * M_cov * C_one_y *
              (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
                etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) :=
            mul_nonneg (mul_nonneg (by positivity) (by nlinarith [mul_nonneg hβ_nn hm_nn]))
              (pow_nonneg (le_of_lt hr₀) (N - 1))
          rw [← ENNReal.ofReal_add hterm_q1_nn (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : etaK M.K x₀ r₀ ≤ omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
              etaK M.K x₀ r₀ + h.val r₀ := by nlinarith [mul_nonneg hβ_nn hm_nn]
          have h2 : (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ ≤
              (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * (omegaU M.u M.K Ω x₀ r₀ +
                betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have hsimp : ((4 : ℝ) ^ (N - 1))⁻¹ * C_part1 =
              (ext.C_Ahlf * (4 : ℝ) ^ (N - 1)) * (ext.C_Ahlf * M_cov * C_one_y + (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N) := by
            dsimp only [C_part1]; field_simp
          rw [hsimp]
          have h3 := mul_le_mul_of_nonneg_right
            (by linarith : ext.C_Ahlf * M_cov * C_one_y * (omegaU M.u M.K Ω x₀ r₀ +
              betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀ + h.val r₀) +
              (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N * etaK M.K x₀ r₀ ≤
              (ext.C_Ahlf * M_cov * C_one_y + (2 * Mstop) ^ (N - 1) * τ₁⁻¹ * C_flat_N) *
                (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
                  etaK M.K x₀ r₀ + h.val r₀))
            (pow_nonneg (le_of_lt hr₀) (N - 1))
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ext.C_Ahlf * (4 : ℝ) ^ (N - 1))
          linarith
  have hCpart1_nn : 0 ≤ C_part1 := by
    dsimp only [C_part1, C_one_y, C_y]
    have hCy_nn : 0 ≤ C_def * max ((2 : ℝ) ^ (N - 1))
      (max (4 * C_mscale * (2 : ℝ) ^ (N - 1)) (4 * C_mscale * (2 : ℝ) ^ (N - 1) + C_flat_N * (2 : ℝ) ^ (N - 1) + 1)) :=
      mul_nonneg (by linarith) (le_trans (by positivity) (le_max_left _ _))
    positivity
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_q_meas
  have hrhs_q_nn : 0 ≤ ((4 : ℝ) ^ (N - 1))⁻¹ * C_part1 *
      (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
        etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith [mul_nonneg hβ_nn hm_nn]))
      (pow_nonneg (le_of_lt hr₀) (N - 1))
  rw [ENNReal.toReal_ofReal hrhs_q_nn] at hreal
  unfold badMass
  rw [zpow_one_sub_eq_inv_pow hN, div_pow, inv_div]
  have hstep1 := mul_le_mul_of_nonneg_left hreal (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (N - 1) / r₀ ^ (N - 1))
  have hsimp : (4 : ℝ) ^ (N - 1) / r₀ ^ (N - 1) *
      (((4 : ℝ) ^ (N - 1))⁻¹ * C_part1 *
        (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) * r₀ ^ (N - 1)) =
      C_part1 * (omegaU M.u M.K Ω x₀ r₀ + betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ +
        etaK M.K x₀ r₀ + h.val r₀) := by
    field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
  rw [hsimp] at hstep1
  refine le_trans hstep1 (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
  nlinarith [mul_nonneg hβ_nn hm_nn]

/-! ### Proposition 8.4 (`prop:energy-decay`) Helpers -/

/-- Uniqueness of weak gradients on an open set: any `G` satisfying `HasWeakDerivOn u G U`
agrees with `weakGrad u U` a.e. on `U`. -/
private lemma weakGrad_unique_ae {N : ℕ} {u : Euc N → Euc N} {G : Euc N → Mat N} {U : Set (Euc N)}
    (hU : IsOpen U) (hG : HasWeakDerivOn u G U) (hu : InW12Loc u U) :
    ∀ᵐ x ∂(volume.restrict U), weakGrad u U x = G x := by
  have hG0 : HasWeakDerivOn u (weakGrad u U) U := by
    unfold weakGrad; simp only [hu, ↓reduceDIte]; exact (Classical.choose_spec hu).1
  have hentry : ∀ i j : Fin N, ∀ᵐ x ∂volume, x ∈ U → weakGrad u U x i j - G x i j = 0 := fun i j => by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hG0.2.1 i j).sub (hG.2.1 i j))
      fun φ hφ_cd hφ_cs hφ_sub => ?_
    have htest : IsSmoothTestFun U φ := ⟨hφ_cd, hφ_cs, hφ_sub⟩
    have hφ0 : ∀ x ∉ U, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)
    have hint1 : Integrable (fun x => φ x • weakGrad u U x i j) volume := by
      have h1 : IntegrableOn (fun x => φ x • weakGrad u U x i j) (tsupport φ) volume :=
        integrableOn_continuous_smul hφ_cs hφ_cd.continuous.continuousOn
          ((hG0.2.1 i j).integrableOn_compact_subset hφ_sub hφ_cs)
      exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp h1
    have hint2 : Integrable (fun x => φ x • G x i j) volume := by
      have h1 : IntegrableOn (fun x => φ x • G x i j) (tsupport φ) volume :=
        integrableOn_continuous_smul hφ_cs hφ_cd.continuous.continuousOn
          ((hG.2.1 i j).integrableOn_compact_subset hφ_sub hφ_cs)
      exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp h1
    have hsub : (∫ x, φ x • (weakGrad u U x i j - G x i j)) =
        (∫ x, φ x • weakGrad u U x i j) - ∫ x, φ x • G x i j := by
      simp_rw [smul_sub]; exact integral_sub hint1 hint2
    have heq1 : (∫ x, φ x • weakGrad u U x i j) = ∫ x in U, weakGrad u U x i j * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by simp [hφ0 x hx])]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul, mul_comm])
    have heq2 : (∫ x, φ x • G x i j) = ∫ x in U, G x i j * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by simp [hφ0 x hx])]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul, mul_comm])
    rw [hsub, heq1, heq2]
    linarith [hG0.2.2 φ htest i j, hG.2.2 φ htest i j]
  have hall := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hall] with x hx hxU
  ext i j; linarith [hx i j hxU]

/-- Frobenius algebraic identities for linear combinations and the `CE`-bilinear form. -/
private lemma frobNormSq_smul {N : ℕ} (c : ℝ) (A : Mat N) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq frobInner
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

private lemma frobNormSq_add_le {N : ℕ} (A B : Mat N) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  unfold frobNormSq frobInner
  have h1 : ∀ i j : Fin N, (A i j + B i j) * (A i j + B i j) ≤ 2 * (A i j * A i j) + 2 * (B i j * B i j) :=
    fun i j => by nlinarith [sq_nonneg (A i j - B i j)]
  calc ∑ i : Fin N, ∑ j : Fin N, (A + B) i j * (A + B) i j
      ≤ ∑ i : Fin N, ∑ j : Fin N, (2 * (A i j * A i j) + 2 * (B i j * B i j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = 2 * (∑ i : Fin N, ∑ j : Fin N, A i j * A i j) + 2 * (∑ i : Fin N, ∑ j : Fin N, B i j * B i j) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma frobInner_add_left {N : ℕ} (A B C : Mat N) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_add_right {N : ℕ} (A B C : Mat N) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma frobInner_comm {N : ℕ} (A B : Mat N) : frobInner A B = frobInner B A := by
  unfold frobInner; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma frobInner_smul_left {N : ℕ} (c : ℝ) (A B : Mat N) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma frobInner_smul_right {N : ℕ} (c : ℝ) (A B : Mat N) :
    frobInner A (c • B) = c * frobInner A B := by
  unfold frobInner
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

private lemma symPart_add {N : ℕ} (A B : Mat N) : symPart (A + B) = symPart A + symPart B := by
  ext i j; simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring

private lemma symPart_smul {N : ℕ} (c : ℝ) (A : Mat N) : symPart (c • A) = c • symPart A := by
  ext i j; simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring

private lemma symPart_sub {N : ℕ} (A B : Mat N) : symPart (A - B) = symPart A - symPart B := by
  ext i j; simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]; ring

/-- Cauchy–Schwarz for the positive semi-definite `CE`-bilinear form. -/
private lemma frobInner_CE_abs_le {N : ℕ} (CE : ElasticityTensor N) (A B : Mat N) :
    |frobInner (CE.toLinearMap A) B| ≤
      CE.C₀ * Real.sqrt (frobNormSq (symPart A)) * Real.sqrt (frobNormSq (symPart B)) := by
  have hQ_nn : ∀ X : Mat N, 0 ≤ frobInner (CE.toLinearMap X) X := fun X =>
    le_trans (mul_nonneg (le_of_lt CE.hc₀) (frobNormSq_nonneg _)) (CE.coercive X)
  have hQ_exp : ∀ t : ℝ, 0 ≤ frobInner (CE.toLinearMap A) A + 2 * t * frobInner (CE.toLinearMap A) B +
      t ^ 2 * frobInner (CE.toLinearMap B) B := fun t => by
    have h := hQ_nn (A + t • B)
    have hsym : frobInner (CE.toLinearMap B) A = frobInner (CE.toLinearMap A) B := by
      rw [CE.major_sym, frobInner_comm]
    rw [map_add, map_smul, frobInner_add_left, frobInner_add_right, frobInner_add_right,
        frobInner_smul_left, frobInner_smul_right, frobInner_smul_right, frobInner_smul_left,
        hsym] at h
    linarith
  have hdisc : (frobInner (CE.toLinearMap A) B) ^ 2 ≤
      frobInner (CE.toLinearMap A) A * frobInner (CE.toLinearMap B) B := by
    by_cases hB0 : frobInner (CE.toLinearMap B) B = 0
    · have hlin : ∀ t : ℝ, 0 ≤ frobInner (CE.toLinearMap A) A + 2 * t * frobInner (CE.toLinearMap A) B := by
        intro t; have := hQ_exp t; rw [hB0, mul_zero, add_zero] at this; exact this
      have hab0 : frobInner (CE.toLinearMap A) B = 0 := by
        by_contra hne
        have := hlin (-(frobInner (CE.toLinearMap A) A + 1) / (2 * frobInner (CE.toLinearMap A) B))
        have hcalc : 2 * (-(frobInner (CE.toLinearMap A) A + 1) / (2 * frobInner (CE.toLinearMap A) B)) *
            frobInner (CE.toLinearMap A) B = -(frobInner (CE.toLinearMap A) A + 1) := by
          field_simp [hne]
        linarith
      rw [hab0, hB0]; simp
    · have hB_pos : 0 < frobInner (CE.toLinearMap B) B := lt_of_le_of_ne (hQ_nn B) (Ne.symm hB0)
      have hmin := hQ_exp (-frobInner (CE.toLinearMap A) B / frobInner (CE.toLinearMap B) B)
      have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt hB_pos)
      have hsimp : frobInner (CE.toLinearMap B) B *
          (frobInner (CE.toLinearMap A) A +
            2 * (-frobInner (CE.toLinearMap A) B / frobInner (CE.toLinearMap B) B) * frobInner (CE.toLinearMap A) B +
            (-frobInner (CE.toLinearMap A) B / frobInner (CE.toLinearMap B) B) ^ 2 * frobInner (CE.toLinearMap B) B) =
          frobInner (CE.toLinearMap A) A * frobInner (CE.toLinearMap B) B - (frobInner (CE.toLinearMap A) B) ^ 2 := by
        field_simp [ne_of_gt hB_pos]; ring
      linarith
  have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
  have hsq : (frobInner (CE.toLinearMap A) B) ^ 2 ≤
      (CE.C₀ * Real.sqrt (frobNormSq (symPart A)) * Real.sqrt (frobNormSq (symPart B))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]
    have h1 := mul_le_mul (CE.bounded A) (CE.bounded B) (hQ_nn B) (mul_nonneg (le_of_lt hC0_pos) (frobNormSq_nonneg _))
    linarith
  have hrhs_nn : 0 ≤ CE.C₀ * Real.sqrt (frobNormSq (symPart A)) * Real.sqrt (frobNormSq (symPart B)) := by positivity
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (frobInner (CE.toLinearMap A) B)]

/-- Linear combination `u + c • v` in `W^{1,2}_{loc}(U)` with additive symmetric gradient. -/
private lemma inW12Loc_add_smul {N : ℕ} {u v : Euc N → Euc N} {U : Set (Euc N)}
    (hU : IsOpen U) (hu : InW12Loc u U) (hv : InW12Loc v U) (c : ℝ) :
    InW12Loc (fun x => u x + c • v x) U ∧
    (∀ᵐ x ∂(volume.restrict U),
      symGrad (fun y => u y + c • v y) U x = symGrad u U x + c • symGrad v U x) := by
  obtain ⟨Gu, ⟨hGu_u, hGu_G, hGu_w⟩, hGu_c⟩ := hu
  obtain ⟨Gv, ⟨hGv_u, hGv_G, hGv_w⟩, hGv_c⟩ := hv
  let G : Euc N → Mat N := fun x => Gu x + c • Gv x
  have hG_weak : HasWeakDerivOn (fun x => u x + c • v x) G U := by
    refine ⟨hGu_u.add (hGv_u.smul c), fun i j => (hGu_G i j).add ((hGv_G i j).smul c), fun φ hφ i j => ?_⟩
    have hfderiv_zero : ∀ x ∉ tsupport φ, fderiv ℝ φ x = 0 := fun x hx =>
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)
          fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
    have hcont_fd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint_f : ∀ (w : Euc N → Euc N), LocallyIntegrableOn w U volume →
        IntegrableOn (fun x => w x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) U volume := fun w hw => by
      have h1 : IntegrableOn (fun x => w x i) (tsupport φ) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hw.integrableOn_compact_subset hφ.2.2 hφ.2.1)
      have h2 : IntegrableOn (fun x => w x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) volume :=
        (integrableOn_continuous_smul hφ.2.1 hcont_fd.continuousOn h1).congr_fun
          (fun x _ => by simp [smul_eq_mul, mul_comm]) hφ.2.1.measurableSet
      have heq : U = tsupport φ ∪ (U \ tsupport φ) := by
        ext x; by_cases h : x ∈ tsupport φ
        · exact ⟨fun _ => Or.inl h, fun _ => hφ.2.2 h⟩
        · simp [h]
      rw [heq]
      exact h2.union (integrableOn_zero.congr_fun (fun x hx => by simp [hfderiv_zero x hx.2])
        (hU.measurableSet.diff hφ.2.1.measurableSet))
    have hint_g : ∀ (H : Euc N → Mat N), LocallyIntegrableOn (fun x => H x i j) U volume →
        IntegrableOn (fun x => H x i j * φ x) U volume := fun H hH => by
      have h1 : IntegrableOn (fun x => H x i j) (tsupport φ) volume :=
        hH.integrableOn_compact_subset hφ.2.2 hφ.2.1
      have h2 : IntegrableOn (fun x => H x i j * φ x) (tsupport φ) volume :=
        (integrableOn_continuous_smul hφ.2.1 hφ.1.continuous.continuousOn h1).congr_fun
          (fun x _ => by simp [smul_eq_mul, mul_comm]) hφ.2.1.measurableSet
      have heq : U = tsupport φ ∪ (U \ tsupport φ) := by
        ext x; by_cases h : x ∈ tsupport φ
        · exact ⟨fun _ => Or.inl h, fun _ => hφ.2.2 h⟩
        · simp [h]
      rw [heq]
      exact h2.union (integrableOn_zero.congr_fun
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx.2])
        (hU.measurableSet.diff hφ.2.1.measurableSet))
    have h1 : (∫ x in U, (u x + c • v x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        (∫ x in U, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
        c * ∫ x in U, v x i * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
      have heq : (fun x => (u x + c • v x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) +
            c * (v x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
        ext x; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq, integral_add (hint_f u hGu_u) ((hint_f v hGv_u).const_mul c), integral_const_mul]
    have h2 : (∫ x in U, G x i j * φ x) =
        (∫ x in U, Gu x i j * φ x) + c * ∫ x in U, Gv x i j * φ x := by
      have heq : (fun x => G x i j * φ x) = fun x => Gu x i j * φ x + c * (Gv x i j * φ x) := by
        ext x; simp only [G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq, integral_add (hint_g Gu (hGu_G i j)) ((hint_g Gv (hGv_G i j)).const_mul c), integral_const_mul]
    rw [h1, h2, hGu_w φ hφ i j, hGv_w φ hφ i j]; ring
  have hcomp : ∀ K : Set (Euc N), IsCompact K → K ⊆ U →
      IntegrableOn (fun x => ‖u x + c • v x‖ ^ 2) K volume ∧
      IntegrableOn (fun x => frobNormSq (G x)) K volume := fun K hK hKsub => by
    have h1 := hGu_c K hK hKsub
    have h2 := hGv_c K hK hKsub
    refine ⟨?_, ?_⟩
    · have hdom : IntegrableOn (fun x => 2 * ‖u x‖ ^ 2 + 2 * c ^ 2 * ‖v x‖ ^ 2) K volume :=
        (h1.1.const_mul 2).add (h2.1.const_mul (2 * c ^ 2))
      have haesm : AEStronglyMeasurable (fun x => ‖u x + c • v x‖ ^ 2) (volume.restrict K) :=
        ((hGu_u.integrableOn_compact_subset hKsub hK).aestronglyMeasurable.add
          ((hGv_u.integrableOn_compact_subset hKsub hK).aestronglyMeasurable.const_smul c)).norm.pow 2
      refine hdom.mono' haesm (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_add_le (u x) (c • v x)
      rw [norm_smul, Real.norm_eq_abs] at htri
      have hsq1 : ‖u x + c • v x‖ ^ 2 ≤ (‖u x‖ + |c| * ‖v x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖u x‖ - |c| * ‖v x‖), sq_abs c]
    · have hdom : IntegrableOn (fun x => 2 * frobNormSq (Gu x) + 2 * c ^ 2 * frobNormSq (Gv x)) K volume :=
        (h1.2.const_mul 2).add (h2.2.const_mul (2 * c ^ 2))
      have haesm_G : ∀ i j : Fin N, AEStronglyMeasurable (fun x => G x i j) (volume.restrict K) := fun i j =>
        ((hGu_G i j).integrableOn_compact_subset hKsub hK).aestronglyMeasurable.add
          (((hGv_G i j).integrableOn_compact_subset hKsub hK).aestronglyMeasurable.const_mul c)
      have haesm : AEStronglyMeasurable (fun x => frobNormSq (G x)) (volume.restrict K) := by
        unfold frobNormSq frobInner
        exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          (haesm_G i j).mul (haesm_G i j)
      refine hdom.mono' haesm (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
      have hle := frobNormSq_add_le (Gu x) (c • Gv x)
      rw [frobNormSq_smul] at hle; linarith
  have hw12 : InW12Loc (fun x => u x + c • v x) U := ⟨G, hG_weak, hcomp⟩
  refine ⟨hw12, ?_⟩
  have hwg_comb := weakGrad_unique_ae hU hG_weak hw12
  have hwg_u := weakGrad_unique_ae hU ⟨hGu_u, hGu_G, hGu_w⟩ ⟨Gu, ⟨hGu_u, hGu_G, hGu_w⟩, hGu_c⟩
  have hwg_v := weakGrad_unique_ae hU ⟨hGv_u, hGv_G, hGv_w⟩ ⟨Gv, ⟨hGv_u, hGv_G, hGv_w⟩, hGv_c⟩
  filter_upwards [hwg_comb, hwg_u, hwg_v] with x hx1 hx2 hx3
  unfold symGrad; rw [hx1, hx2, hx3]; dsimp only [G]
  rw [symPart_add, symPart_smul]

/-- Scalar multiple `c • u` in `W^{1,2}_{loc}(U)`. -/
private lemma inW12Loc_smul {N : ℕ} {u : Euc N → Euc N} {U : Set (Euc N)}
    (hU : IsOpen U) (hu : InW12Loc u U) (c : ℝ) :
    InW12Loc (fun x => c • u x) U ∧
    (∀ᵐ x ∂(volume.restrict U), symGrad (fun y => c • u y) U x = c • symGrad u U x) := by
  have h := inW12Loc_add_smul hU (inW12Loc_zero U) hu c
  have heq : (fun x => (0 : Euc N) + c • u x) = fun x => c • u x := by ext x; simp
  rw [heq] at h
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, symGrad_zero_ae hU] with x hx1 hx2
  rw [hx1, hx2, zero_add]

/-- Integration by parts on `ℝ^N`: `∫ x, ∂_j g(x) = 0` for `g ∈ C_c^1(ℝ^N)`. -/
private lemma s8_integral_fderiv_single_eq_zero {N : ℕ}
    {g : Euc N → ℝ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) (j : Fin N) :
    (∫ x : Euc N, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ))) = 0 := by
  let e : (Fin N → ℝ) → Euc N := WithLp.toLp 2
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin N)
  let F : (Fin N → ℝ) → ℝ := fun v => fderiv ℝ g (e v) (EuclideanSpace.single j (1 : ℝ))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    exact (h1.comp (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous).clm_apply continuous_const
  have hF_cs : HasCompactSupport F := by
    have hsupp : Function.support F ⊆ e ⁻¹' tsupport g := by
      intro v hv; by_contra hnot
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
  have hmp2 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => ℝ) (fun i => i = j)
  let Φ : (Fin N → ℝ) ≃ᵐ ({i : Fin N // i = j} → ℝ) × ({i : Fin N // i ≠ j} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℝ) (fun i => i = j)
  rw [← hmp2.symm.integral_comp' (g := F)]
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_symm (fun p => F (Φ.symm p))
    (by rw [← Measure.volume_eq_prod]; exact (hmp2.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hF_int)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
  rw [Pi.zero_apply]; dsimp only
  let ψ : ℝ ≃ᵐ ({i : Fin N // i = j} → ℝ) := MeasurableEquiv.funUnique {i : Fin N // i = j} ℝ |>.symm
  have hmp_u : MeasurePreserving ψ volume volume :=
    (MeasureTheory.volume_preserving_funUnique {i : Fin N // i = j} ℝ).symm
  have hstep_u := hmp_u.integral_comp' (g := fun u => F (Φ.symm (u, w)))
  have hvol_eq : @volume ({i : Fin N // i = j} → ℝ)
      (@MeasureSpace.pi {i : Fin N // i = j} (Subtype.fintype fun i => i = j) (fun _ => ℝ) fun _ => Real.measureSpace) =
      @volume ({i : Fin N // i = j} → ℝ)
      (@MeasureSpace.pi {i : Fin N // i = j} (Fintype.subtypeEq j) (fun _ => ℝ) fun _ => Real.measureSpace) := by
    have hinst : ∀ (inst1 inst2 : Fintype {i : Fin N // i = j}),
        @volume ({i : Fin N // i = j} → ℝ) (@MeasureSpace.pi {i : Fin N // i = j} inst1 (fun _ => ℝ) fun _ => Real.measureSpace) =
        @volume ({i : Fin N // i = j} → ℝ) (@MeasureSpace.pi {i : Fin N // i = j} inst2 (fun _ => ℝ) fun _ => Real.measureSpace) :=
      fun inst1 inst2 => by rw [Subsingleton.elim inst1 inst2]
    exact hinst _ _
  rw [hvol_eq, ← hstep_u]
  obtain ⟨M, hM⟩ := hcs.isBounded.subset_closedBall (0 : Euc N)
  let h1d : ℝ → ℝ := fun t => g (e (Φ.symm (ψ t, w)))
  have hline : ∀ t : ℝ, e (Φ.symm (ψ t, w)) =
      e (Φ.symm (ψ 0, w)) + t • EuclideanSpace.single j (1 : ℝ) := by
    intro t; ext i
    change (Φ.symm (ψ t, w)) i = (Φ.symm (ψ 0, w)) i + t * (EuclideanSpace.single j (1 : ℝ)) i
    by_cases hi : i = j
    · subst hi; simp [Φ, ψ, MeasurableEquiv.piEquivPiSubtypeProd, EuclideanSpace.single]
    · simp [Φ, ψ, MeasurableEquiv.piEquivPiSubtypeProd, hi, EuclideanSpace.single]
  have hderiv : ∀ t : ℝ, HasDerivAt h1d (F (Φ.symm (ψ t, w))) t := by
    intro t
    have hγ : HasDerivAt (fun s : ℝ => e (Φ.symm (ψ s, w))) (EuclideanSpace.single j (1 : ℝ)) t := by
      have heq : (fun s : ℝ => e (Φ.symm (ψ s, w))) =
          fun s => e (Φ.symm (ψ 0, w)) + s • EuclideanSpace.single j (1 : ℝ) := funext hline
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add (e (Φ.symm (ψ 0, w)))
    have hg_der : HasFDerivAt g (fderiv ℝ g (e (Φ.symm (ψ t, w)))) (e (Φ.symm (ψ t, w))) :=
      (hg.differentiable (by norm_num) _).hasFDerivAt
    exact hg_der.comp_hasDerivAt t hγ
  have hzero_out : ∀ t : ℝ, max M 1 + 1 ≤ |t| → h1d t = 0 := by
    intro t ht; by_contra hnz
    have hmem : e (Φ.symm (ψ t, w)) ∈ Metric.closedBall (0 : Euc N) M := hM (subset_tsupport g hnz)
    have hnorm : ‖e (Φ.symm (ψ t, w))‖ ≤ M := by simpa [Metric.mem_closedBall] using hmem
    have hcoord : |t| ≤ ‖e (Φ.symm (ψ t, w))‖ := by
      have h1 := PiLp.norm_apply_le (e (Φ.symm (ψ t, w))) j
      have hj_eq : (e (Φ.symm (ψ t, w))) j = t := by
        change (Φ.symm (ψ t, w)) j = t; simp [Φ, ψ, MeasurableEquiv.piEquivPiSubtypeProd]
      rwa [hj_eq, Real.norm_eq_abs] at h1
    linarith [le_max_left M 1]
  let R := max M 1 + 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right M 1]
  have hsupp_R : ∀ t : ℝ, t ∉ Icc (-R) R → F (Φ.symm (ψ t, w)) = 0 := by
    intro t ht
    have hgt : max M 1 + 1 < |t| := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; dsimp only [R] at h; linarith
      · rw [abs_of_pos (by linarith)]; dsimp only [R] at h; linarith
    have hev : h1d =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
        fun s hs => hzero_out s (le_of_lt hs)
    exact (hderiv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hEq_int' : (∫ t : ℝ, F (Φ.symm (ψ t, w))) = ∫ t in (-R)..R, F (Φ.symm (ψ t, w)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_R).symm
  rw [hEq_int']
  have hcont_1d : Continuous (fun t : ℝ => F (Φ.symm (ψ t, w))) := by
    have heq : (fun t : ℝ => F (Φ.symm (ψ t, w))) =
        fun t => fderiv ℝ g (e (Φ.symm (ψ 0, w)) + t • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      ext t; dsimp only [F]; rw [hline t]
    rw [heq]
    exact ((hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont_1d.intervalIntegrable (-R) R)]
  rw [hzero_out R (by rw [abs_of_pos hR_pos]; dsimp only [R]; linarith),
      hzero_out (-R) (by rw [abs_neg, abs_of_pos hR_pos]; dsimp only [R]; linarith), sub_self]

/-- Every linearized rigid motion `a(x) = A x + b` (`Aᵀ = -A`) is in `W^{1,2}_{loc}(U)` with
vanishing symmetric gradient a.e. -/
private lemma inW12Loc_rigid {N : ℕ} (a : AffineMapN N) (ha : a.IsRigid) {U : Set (Euc N)}
    (hU : IsOpen U) :
    InW12Loc a.eval U ∧ ∀ᵐ x ∂(volume.restrict U), symGrad a.eval U x = 0 := by
  have ha_cont : Continuous a.eval := by
    unfold AffineMapN.eval matMulEuc
    have hlin : Continuous (fun x : Euc N => a.A.mulVec (EuclideanSpace.equiv (Fin N) ℝ x)) :=
      (Matrix.mulVecLin a.A).continuous_of_finiteDimensional.comp (EuclideanSpace.equiv (Fin N) ℝ).continuous
    exact ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp hlin).add continuous_const
  have hderiv_entry : ∀ i j : Fin N, ∀ x : Euc N,
      fderiv ℝ (fun y => a.eval y i) x (EuclideanSpace.single j 1) = a.A i j := fun i j x => by
    have hfun : (fun y => a.eval y i) = fun y => (∑ k : Fin N, a.A i k * y k) + a.b i := by
      ext y; simp [AffineMapN.eval, matMulEuc, Matrix.mulVec, dotProduct]
    rw [hfun]
    have hhas : HasFDerivAt (fun y : Euc N => (∑ k : Fin N, a.A i k * y k) + a.b i)
        (∑ k : Fin N, a.A i k • (EuclideanSpace.proj (𝕜 := ℝ) k : Euc N →L[ℝ] ℝ)) x := by
      have h1 : HasFDerivAt (fun y : Euc N => ∑ k : Fin N, a.A i k * y k)
          (∑ k : Fin N, a.A i k • (EuclideanSpace.proj (𝕜 := ℝ) k : Euc N →L[ℝ] ℝ)) x :=
        HasFDerivAt.fun_sum fun k _ => ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).const_mul (a.A i k)
      exact h1.add_const (a.b i)
    rw [hhas.fderiv]
    simp [EuclideanSpace.single]
  have hG : HasWeakDerivOn a.eval (fun _ => a.A) U := by
    refine ⟨ha_cont.locallyIntegrable.locallyIntegrableOn U, fun _ _ => locallyIntegrableOn_const _, fun φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j => ?_⟩
    let g : Euc N → ℝ := fun x => a.eval x i * φ x
    have hai_cd : ContDiff ℝ 1 (fun x : Euc N => a.eval x i) := by
      have heq : (fun x : Euc N => a.eval x i) = fun x => (∑ k : Fin N, a.A i k * (EuclideanSpace.proj (𝕜 := ℝ) k x)) + a.b i := by
        ext x; simp [AffineMapN.eval, matMulEuc, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (ContDiff.sum fun k _ => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top)).add contDiff_const
    have hg_cd : ContDiff ℝ 1 g := hai_cd.mul (hφ_cd.of_le (by simp))
    have hg_cs : HasCompactSupport g := hφ_cs.mul_left
    have hzero := s8_integral_fderiv_single_eq_zero hg_cd hg_cs j
    have hdg : ∀ x : Euc N, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) =
        a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) + a.A i j * φ x := fun x => by
      have hd1 : HasFDerivAt (fun y => a.eval y i) (fderiv ℝ (fun y => a.eval y i) x) x :=
        (hai_cd.differentiable (by norm_num) x).hasFDerivAt
      have hd2 : HasFDerivAt φ (fderiv ℝ φ x) x :=
        (hφ_cd.differentiable (by simp) x).hasFDerivAt
      have hmul := hd1.fun_mul hd2
      rw [hmul.fderiv]
      simp [hderiv_entry i j x]
      ring
    have hfderiv_zero : ∀ x ∉ U, fderiv ℝ φ x = 0 := fun x hx =>
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hx (hφ_sub h))
          fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
    have hφ_zero : ∀ x ∉ U, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)
    have hint1 : Integrable (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) volume := by
      have hcont : Continuous (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ha_cont).mul
          ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcs1 : HasCompactSupport (fun x => a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
        hφ_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
          by_contra hnot; exact hx (by simp [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
              fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv])) (isClosed_tsupport φ))
      exact hcont.integrable_of_hasCompactSupport hcs1
    have hint2 : Integrable (fun x => a.A i j * φ x) volume :=
      (continuous_const.mul hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
    have hsum_zero : (∫ x, a.eval x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
        (∫ x, a.A i j * φ x) = 0 := by
      rw [← integral_add hint1 hint2]; simpa [hdg] using hzero
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hfderiv_zero x hx]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ_zero x hx])]
    linarith
  have hw12 : InW12Loc a.eval U := ⟨fun _ => a.A, hG, fun K hK _ =>
    ⟨(ha_cont.norm.pow 2).continuousOn.integrableOn_compact hK,
     integrableOn_const (hs := hK.measure_lt_top.ne)⟩⟩
  refine ⟨hw12, ?_⟩
  filter_upwards [weakGrad_unique_ae hU hG hw12] with x hx
  unfold symGrad symPart
  rw [hx, ha, add_neg_cancel, smul_zero]

/-- Change-of-variables integral for affine dilation `T(y) = x₀ + r • y` (`r > 0`). -/
private lemma setIntegral_affine_dilation {N : ℕ} (x₀ : Euc N) {r : ℝ} (hr : 0 < r)
    {S : Set (Euc N)} (hS : MeasurableSet S) (f : Euc N → ℝ) :
    (∫ x in (fun y => x₀ + r • y) '' S, f x) = r ^ N * ∫ y in S, f (x₀ + r • y) := by
  let L : Euc N →L[ℝ] Euc N := r • ContinuousLinearMap.id ℝ (Euc N)
  have hdet : |L.det| = r ^ N := by
    change |LinearMap.det (r • (LinearMap.id : Euc N →ₗ[ℝ] Euc N))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, abs_of_pos (pow_pos hr N)]
  have hL : ∀ y : Euc N, L y = r • y := fun _ => rfl
  have himg : (fun y => x₀ + r • y) '' S = (fun w => x₀ + w) '' (L '' S) := by
    ext x; simp only [mem_image, hL]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨r • y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [himg, (measurePreserving_add_left volume x₀).setIntegral_image_emb
    (Homeomorph.addLeft x₀).measurableEmbedding f (L '' S)]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun y _ => L.hasFDerivAt.hasFDerivWithinAt)
    (fun y _ z _ hyz => smul_right_injective (Euc N) (ne_of_gt hr) hyz)]
  simp only [hdet, smul_eq_mul, integral_const_mul, hL]

/-- Affine pullback of `InW12Loc`: for `T(y) = x₀ + r • y` (`r > 0`), `v(y) = c • u (T y)`
is in `W^{1,2}_{loc}(T ⁻¹' U)` with `symGrad v (T ⁻¹' U) y = (c * r) • symGrad u U (T y)` a.e. -/
private lemma inW12Loc_affine_pullback {N : ℕ} {u : Euc N → Euc N} {U : Set (Euc N)}
    (hU : IsOpen U) (hu : InW12Loc u U) (x₀ : Euc N) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    InW12Loc (fun y => c • u (x₀ + r • y)) ((fun y => x₀ + r • y) ⁻¹' U) ∧
    (∀ᵐ y ∂(volume.restrict ((fun y => x₀ + r • y) ⁻¹' U)),
      symGrad (fun z => c • u (x₀ + r • z)) ((fun y => x₀ + r • y) ⁻¹' U) y =
        (c * r) • symGrad u U (x₀ + r • y)) := by
  let T : Euc N → Euc N := fun y => x₀ + r • y
  let V : Set (Euc N) := T ⁻¹' U
  change InW12Loc (fun y => c • u (T y)) V ∧
    (∀ᵐ y ∂(volume.restrict V), symGrad (fun z => c • u (T z)) V y = (c * r) • symGrad u U (T y))
  let Tinv : Euc N → Euc N := fun x => r⁻¹ • (x - x₀)
  have hT_inv : ∀ y, Tinv (T y) = y := fun y => by
    dsimp only [T, Tinv]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
  have hinv_T : ∀ x, T (Tinv x) = x := fun x => by
    dsimp only [T, Tinv]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]
  have hT_cont : Continuous T := by dsimp only [T]; fun_prop
  have hTinv_cont : Continuous Tinv := by dsimp only [Tinv]; fun_prop
  let hT_homeo : Euc N ≃ₜ Euc N := ⟨⟨T, Tinv, hT_inv, hinv_T⟩, hT_cont, hTinv_cont⟩
  have hV_open : IsOpen V := hU.preimage hT_cont
  have hT_img_V : T '' V = U := by
    ext x; simp only [V, mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨Tinv x, by rwa [hinv_T], hinv_T x⟩⟩
  obtain ⟨Gu, ⟨hGu_u, hGu_G, hGu_w⟩, hGu_c⟩ := hu
  let Gv : Euc N → Mat N := fun y => (c * r) • Gu (T y)
  -- Helper: IntegrableOn pullback along T
  have hpull_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Euc N → E) (K : Set (Euc N)), IsCompact K →
      IntegrableOn f (T '' K) volume → IntegrableOn (fun y => f (T y)) K volume := by
    intro E _ _ f K hK hf
    have h1 : IntegrableOn (fun y => ‖f (T y)‖) K volume := by
      let L : Euc N →L[ℝ] Euc N := r • ContinuousLinearMap.id ℝ (Euc N)
      have hL : ∀ y : Euc N, L y = r • y := fun _ => rfl
      have hdet : |L.det| = r ^ N := by
        change |LinearMap.det (r • (LinearMap.id : Euc N →ₗ[ℝ] Euc N))| = _
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, abs_of_pos (pow_pos hr N)]
      have hTK_eq : T '' K = (fun w => x₀ + w) '' (L '' K) := by
        ext x; simp only [mem_image, T, hL]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨r • y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      have hf1 : IntegrableOn (fun w => ‖f (x₀ + w)‖) (L '' K) volume := by
        rw [hTK_eq] at hf
        have hmp := (measurePreserving_add_left volume x₀).integrableOn_comp_preimage
          (Homeomorph.addLeft x₀).measurableEmbedding (s := (fun w => x₀ + w) '' (L '' K)) (f := fun x => ‖f x‖)
        rw [Set.preimage_image_eq _ (add_right_injective x₀)] at hmp
        exact hmp.mpr hf.norm
      have hf2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet
        (fun y _ => L.hasFDerivAt.hasFDerivWithinAt)
        (fun y _ z _ hyz => smul_right_injective (Euc N) (ne_of_gt hr) (by simpa [hL] using hyz))
        (g := fun w => ‖f (x₀ + w)‖)).mp hf1
      simp only [hdet, smul_eq_mul, hL] at hf2
      have h3 : IntegrableOn (fun y => (r ^ N)⁻¹ * (r ^ N * ‖f (x₀ + r • y)‖)) K volume :=
        hf2.const_mul (r ^ N)⁻¹
      refine h3.congr_fun (fun y _ => by dsimp only [T]; field_simp [ne_of_gt (pow_pos hr N)]) hK.measurableSet
    have haesm : AEStronglyMeasurable (fun y => f (T y)) (volume.restrict K) := by
      have hqmp : QuasiMeasurePreserving T (volume.restrict K) (volume.restrict (T '' K)) :=
        qmp_restrict (qmp_affine x₀ (ne_of_gt hr)) hK.measurableSet (mapsTo_image T K)
      exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact (integrable_norm_iff haesm).mp h1
  have hGv_weak : HasWeakDerivOn (fun y => c • u (T y)) Gv V := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hV_open y hy
      refine ⟨Metric.closedBall y (s / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds y (by positivity)), ?_⟩
      have hcpct : IsCompact (Metric.closedBall y (s / 2)) := isCompact_closedBall y (s / 2)
      have hsub_V : Metric.closedBall y (s / 2) ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hsub
      have hsub_U : T '' Metric.closedBall y (s / 2) ⊆ U := by
        rintro _ ⟨z, hz, rfl⟩; exact hsub_V hz
      exact (hpull_int u _ hcpct (hGu_u.integrableOn_compact_subset hsub_U (hcpct.image hT_cont))).smul c
    · intro i j y hy
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hV_open y hy
      refine ⟨Metric.closedBall y (s / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds y (by positivity)), ?_⟩
      have hcpct : IsCompact (Metric.closedBall y (s / 2)) := isCompact_closedBall y (s / 2)
      have hsub_V : Metric.closedBall y (s / 2) ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hsub
      have hsub_U : T '' Metric.closedBall y (s / 2) ⊆ U := by
        rintro _ ⟨z, hz, rfl⟩; exact hsub_V hz
      exact (hpull_int (fun x => Gu x i j) _ hcpct
        ((hGu_G i j).integrableOn_compact_subset hsub_U (hcpct.image hT_cont))).const_mul (c * r)
    · intro φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j
      let ψ : Euc N → ℝ := fun x => φ (Tinv x)
      have hTinv_cd : ContDiff ℝ ∞ Tinv := by dsimp only [Tinv]; fun_prop
      have hts_ψ : tsupport ψ = T '' tsupport φ := by
        have hsupp : Function.support ψ = hT_homeo.symm ⁻¹' Function.support φ := rfl
        unfold tsupport
        rw [hsupp, ← hT_homeo.symm.preimage_closure]
        ext x; simp [hT_homeo, mem_image]
        exact ⟨fun hx => ⟨Tinv x, hx, hinv_T x⟩, fun ⟨y, hy, hxy⟩ => by rwa [← hxy, hT_inv]⟩
      have hψ_test : IsSmoothTestFun U ψ :=
        ⟨hφ_cd.comp hTinv_cd, by rw [HasCompactSupport, hts_ψ]; exact hφ_cs.image hT_cont,
          by rw [hts_ψ]; rintro _ ⟨y, hy, rfl⟩; exact hφ_sub hy⟩
      have hfd_ψ : ∀ y : Euc N, fderiv ℝ ψ (T y) (EuclideanSpace.single j 1) =
          r⁻¹ * fderiv ℝ φ y (EuclideanSpace.single j 1) := fun y => by
        have hTinv_der : HasFDerivAt Tinv (r⁻¹ • ContinuousLinearMap.id ℝ (Euc N)) (T y) := by
          have h1 : HasFDerivAt (fun x : Euc N => x - x₀) (ContinuousLinearMap.id ℝ (Euc N)) (T y) :=
            (hasFDerivAt_id (T y)).sub_const x₀
          exact h1.const_smul r⁻¹
        have hφ_der : HasFDerivAt φ (fderiv ℝ φ y) (Tinv (T y)) := by
          rw [hT_inv]; exact (hφ_cd.differentiable (by simp) y).hasFDerivAt
        have hcomp := hφ_der.comp (T y) hTinv_der
        have hψ_comp : ψ = φ ∘ Tinv := rfl
        rw [hψ_comp, hcomp.fderiv]
        simp
      have hw := hGu_w ψ hψ_test i j
      rw [← hT_img_V, setIntegral_affine_dilation x₀ hr hV_open.measurableSet,
          setIntegral_affine_dilation x₀ hr hV_open.measurableSet] at hw
      have h1 : (∫ y in V, u (T y) i * fderiv ℝ ψ (T y) (EuclideanSpace.single j 1)) =
          r⁻¹ * ∫ y in V, u (T y) i * fderiv ℝ φ y (EuclideanSpace.single j 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hV_open.measurableSet fun y _ => ?_
        rw [hfd_ψ y]; ring
      have h2 : (∫ y in V, Gu (T y) i j * ψ (T y)) = ∫ y in V, Gu (T y) i j * φ y :=
        setIntegral_congr_fun hV_open.measurableSet fun y _ => by simp [ψ, hT_inv]
      rw [h1, h2] at hw
      have hlhs : (∫ y in V, (c • u (T y)) i * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
          c * ∫ y in V, u (T y) i * fderiv ℝ φ y (EuclideanSpace.single j 1) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun hV_open.measurableSet fun y _ => by
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hrhs : (∫ y in V, Gv y i j * φ y) = (c * r) * ∫ y in V, Gu (T y) i j * φ y := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun hV_open.measurableSet fun y _ => by
          simp only [Gv, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hlhs, hrhs]
      have hrN_ne : r ^ N ≠ 0 := ne_of_gt (pow_pos hr N)
      have hhw : r⁻¹ * ∫ y in V, u (T y) i * fderiv ℝ φ y (EuclideanSpace.single j 1) =
          -(∫ y in V, Gu (T y) i j * φ y) := by
        have hmul := congrArg (fun z => (r ^ N)⁻¹ * z) hw
        dsimp only at hmul
        rw [← mul_assoc, inv_mul_cancel₀ hrN_ne, one_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ hrN_ne, one_mul] at hmul
        exact hmul
      have hmul2 := congrArg (fun z => (c * r) * z) hhw
      dsimp only at hmul2
      have hl2 : c * r * (r⁻¹ * ∫ y in V, u (T y) i * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
          c * ∫ y in V, u (T y) i * fderiv ℝ φ y (EuclideanSpace.single j 1) := by
        field_simp [ne_of_gt hr]
      linarith
  have hcomp : ∀ K : Set (Euc N), IsCompact K → K ⊆ V →
      IntegrableOn (fun y => ‖c • u (T y)‖ ^ 2) K volume ∧
      IntegrableOn (fun y => frobNormSq (Gv y)) K volume := fun K hK hKsub => by
    have hTK_sub : T '' K ⊆ U := by rintro _ ⟨y, hy, rfl⟩; exact hKsub hy
    have hc := hGu_c (T '' K) (hK.image hT_cont) hTK_sub
    refine ⟨?_, ?_⟩
    · have h1 : IntegrableOn (fun y => c ^ 2 * ‖u (T y)‖ ^ 2) K volume :=
        (hpull_int (fun x => ‖u x‖ ^ 2) K hK hc.1).const_mul (c ^ 2)
      refine h1.congr_fun (fun y _ => ?_) hK.measurableSet
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · have h1 : IntegrableOn (fun y => (c * r) ^ 2 * frobNormSq (Gu (T y))) K volume :=
        (hpull_int (fun x => frobNormSq (Gu x)) K hK hc.2).const_mul ((c * r) ^ 2)
      refine h1.congr_fun (fun y _ => ?_) hK.measurableSet
      simp only [Gv, frobNormSq_smul]
  have hw12 : InW12Loc (fun y => c • u (T y)) V := ⟨Gv, hGv_weak, hcomp⟩
  refine ⟨hw12, ?_⟩
  have hwg_v := weakGrad_unique_ae hV_open hGv_weak hw12
  have hwg_u := weakGrad_unique_ae hU ⟨hGu_u, hGu_G, hGu_w⟩ ⟨Gu, ⟨hGu_u, hGu_G, hGu_w⟩, hGu_c⟩
  -- Pull back a.e. equality along T
  have hwg_u_pull : ∀ᵐ y ∂(volume.restrict V), weakGrad u U (T y) = Gu (T y) :=
    (qmp_restrict (qmp_affine x₀ (ne_of_gt hr)) hV_open.measurableSet (fun _ hy => hy)).ae hwg_u
  filter_upwards [hwg_v, hwg_u_pull] with y hy1 hy2
  unfold symGrad; rw [hy1, hy2]; dsimp only [Gv]; rw [symPart_smul]

/-- Product rule for `χ • u` where `χ ∈ C^∞(ℝ^N)` and `u ∈ W^{1,2}_{loc}(U)`. -/
private lemma inW12Loc_mul_smooth {N : ℕ} {χ : Euc N → ℝ} {u : Euc N → Euc N} {U : Set (Euc N)}
    (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ) (hu : InW12Loc u U) :
    InW12Loc (fun x => χ x • u x) U ∧
    (∀ᵐ x ∂(volume.restrict U),
      symGrad (fun y => χ y • u y) U x =
        χ x • symGrad u U x +
          symPart (Matrix.of fun i j => u x i * fderiv ℝ χ x (EuclideanSpace.single j 1))) := by
  obtain ⟨Gu, ⟨hGu_u, hGu_G, hGu_w⟩, hGu_c⟩ := hu
  let outer : Euc N → Mat N := fun x => Matrix.of fun i j => u x i * fderiv ℝ χ x (EuclideanSpace.single j 1)
  let G : Euc N → Mat N := fun x => χ x • Gu x + outer x
  have hcont_fd : ∀ j : Fin N, Continuous (fun x => fderiv ℝ χ x (EuclideanSpace.single j 1)) := fun j =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hG_weak : HasWeakDerivOn (fun x => χ x • u x) G U := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      refine ⟨Metric.closedBall x (s / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by positivity)), ?_⟩
      have hcpct : IsCompact (Metric.closedBall x (s / 2)) := isCompact_closedBall x (s / 2)
      have hsub_U : Metric.closedBall x (s / 2) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hsub
      exact integrableOn_continuous_smul hcpct hχ.continuous.continuousOn
        (hGu_u.integrableOn_compact_subset hsub_U hcpct)
    · intro i j x hx
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      refine ⟨Metric.closedBall x (s / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by positivity)), ?_⟩
      have hcpct : IsCompact (Metric.closedBall x (s / 2)) := isCompact_closedBall x (s / 2)
      have hsub_U : Metric.closedBall x (s / 2) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hsub
      have h1 : IntegrableOn (fun y => χ y * Gu y i j) (Metric.closedBall x (s / 2)) volume :=
        integrableOn_continuous_smul hcpct hχ.continuous.continuousOn
          ((hGu_G i j).integrableOn_compact_subset hsub_U hcpct)
      have h2 : IntegrableOn (fun y => u y i * fderiv ℝ χ y (EuclideanSpace.single j 1)) (Metric.closedBall x (s / 2)) volume := by
        have h2a := integrableOn_continuous_smul hcpct (hcont_fd j).continuousOn
          ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hGu_u.integrableOn_compact_subset hsub_U hcpct))
        exact h2a.congr_fun (fun y _ => by simp [smul_eq_mul, mul_comm]) hcpct.measurableSet
      exact h1.add h2
    · intro φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j
      let ψ : Euc N → ℝ := fun x => χ x * φ x
      have hψ_test : IsSmoothTestFun U ψ :=
        ⟨hχ.mul hφ_cd, hφ_cs.mul_left, (tsupport_mul_subset_right (f := χ) (g := φ)).trans hφ_sub⟩
      have hfd_ψ : ∀ x : Euc N, fderiv ℝ ψ x (EuclideanSpace.single j 1) =
          χ x * fderiv ℝ φ x (EuclideanSpace.single j 1) + φ x * fderiv ℝ χ x (EuclideanSpace.single j 1) := fun x => by
        have hd1 : HasFDerivAt χ (fderiv ℝ χ x) x := (hχ.differentiable (by simp) x).hasFDerivAt
        have hd2 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ_cd.differentiable (by simp) x).hasFDerivAt
        rw [(hd1.fun_mul hd2).fderiv]
        simp
      have hw := hGu_w ψ hψ_test i j
      have hfderiv_zero : ∀ x ∉ tsupport φ, fderiv ℝ φ x = 0 := fun x hx =>
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)
            fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
      have hint_a : IntegrableOn (fun x => (χ x • u x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) U volume := by
        have h1 : IntegrableOn (fun x => u x i) (tsupport φ) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hGu_u.integrableOn_compact_subset hφ_sub hφ_cs)
        have hcont : Continuous (fun x => χ x * fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
          hχ.continuous.mul ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        have h2 : IntegrableOn (fun x => (χ x • u x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) (tsupport φ) volume :=
          (integrableOn_continuous_smul hφ_cs hcont.continuousOn h1).congr_fun
            (fun x _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring) hφ_cs.measurableSet
        have heq : U = tsupport φ ∪ (U \ tsupport φ) := by
          ext x; by_cases h : x ∈ tsupport φ
          · exact ⟨fun _ => Or.inl h, fun _ => hφ_sub h⟩
          · simp [h]
        rw [heq]; exact h2.union (integrableOn_zero.congr_fun
          (fun x hx => by simp [hfderiv_zero x hx.2]) (hU.measurableSet.diff hφ_cs.measurableSet))
      have hint_b : IntegrableOn (fun x => outer x i j * φ x) U volume := by
        have h1 : IntegrableOn (fun x => u x i) (tsupport φ) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hGu_u.integrableOn_compact_subset hφ_sub hφ_cs)
        have hcont : Continuous (fun x => fderiv ℝ χ x (EuclideanSpace.single j 1) * φ x) :=
          (hcont_fd j).mul hφ_cd.continuous
        have h2 : IntegrableOn (fun x => outer x i j * φ x) (tsupport φ) volume :=
          (integrableOn_continuous_smul hφ_cs hcont.continuousOn h1).congr_fun
            (fun x _ => by simp only [outer, Matrix.of_apply, smul_eq_mul]; ring) hφ_cs.measurableSet
        have heq : U = tsupport φ ∪ (U \ tsupport φ) := by
          ext x; by_cases h : x ∈ tsupport φ
          · exact ⟨fun _ => Or.inl h, fun _ => hφ_sub h⟩
          · simp [h]
        rw [heq]; exact h2.union (integrableOn_zero.congr_fun
          (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx.2]) (hU.measurableSet.diff hφ_cs.measurableSet))
      have hint_c : IntegrableOn (fun x => (χ x • Gu x) i j * φ x) U volume := by
        have h1 := (hGu_G i j).integrableOn_compact_subset hφ_sub hφ_cs
        have hcont : Continuous (fun x => χ x * φ x) := hχ.continuous.mul hφ_cd.continuous
        have h2 : IntegrableOn (fun x => (χ x • Gu x) i j * φ x) (tsupport φ) volume :=
          (integrableOn_continuous_smul hφ_cs hcont.continuousOn h1).congr_fun
            (fun x _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring) hφ_cs.measurableSet
        have heq : U = tsupport φ ∪ (U \ tsupport φ) := by
          ext x; by_cases h : x ∈ tsupport φ
          · exact ⟨fun _ => Or.inl h, fun _ => hφ_sub h⟩
          · simp [h]
        rw [heq]; exact h2.union (integrableOn_zero.congr_fun
          (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx.2]) (hU.measurableSet.diff hφ_cs.measurableSet))
      have hlhs : (∫ x in U, u x i * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =
          (∫ x in U, (χ x • u x) i * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
          ∫ x in U, outer x i j * φ x := by
        rw [← integral_add hint_a hint_b]
        refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
        rw [hfd_ψ x]; simp only [PiLp.smul_apply, outer, Matrix.of_apply, smul_eq_mul]; ring
      have hrhs : (∫ x in U, G x i j * φ x) =
          (∫ x in U, Gu x i j * ψ x) + ∫ x in U, outer x i j * φ x := by
        have hEq1 : (∫ x in U, (χ x • Gu x) i j * φ x) = ∫ x in U, Gu x i j * ψ x :=
          setIntegral_congr_fun hU.measurableSet fun x _ => by simp only [Matrix.smul_apply, ψ, smul_eq_mul]; ring
        rw [← hEq1, ← integral_add hint_c hint_b]
        refine setIntegral_congr_fun hU.measurableSet fun x _ => by
          simp only [G, Matrix.add_apply]; ring
      linarith
  have hcomp : ∀ K : Set (Euc N), IsCompact K → K ⊆ U →
      IntegrableOn (fun x => ‖χ x • u x‖ ^ 2) K volume ∧
      IntegrableOn (fun x => frobNormSq (G x)) K volume := fun K hK hKsub => by
    have hc := hGu_c K hK hKsub
    obtain ⟨Mχ, hMχ⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
    let Bχ : ℝ := max Mχ 0
    have hBχ : ∀ x ∈ K, ‖χ x‖ ≤ Bχ := fun x hx => le_trans (hMχ x hx) (le_max_left _ _)
    obtain ⟨Md, hMd⟩ := hK.exists_bound_of_continuousOn (hχ.continuous_fderiv (by simp)).continuousOn
    let Bd : ℝ := max Md 0
    have hBd : ∀ x ∈ K, ‖fderiv ℝ χ x‖ ≤ Bd := fun x hx => le_trans (hMd x hx) (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · have hdom : IntegrableOn (fun x => Bχ ^ 2 * ‖u x‖ ^ 2) K volume := hc.1.const_mul (Bχ ^ 2)
      have haesm : AEStronglyMeasurable (fun x => ‖χ x • u x‖ ^ 2) (volume.restrict K) :=
        ((hχ.continuous.aestronglyMeasurable.smul
          (hGu_u.integrableOn_compact_subset hKsub hK).aestronglyMeasurable)).norm.pow 2
      refine hdom.mono' haesm ((ae_restrict_iff' hK.measurableSet).mpr (ae_of_all _ fun x hx => ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBχ x hx) 2) (sq_nonneg _)
    · have hdom : IntegrableOn (fun x => 2 * Bχ ^ 2 * frobNormSq (Gu x) + 2 * (N : ℝ) * Bd ^ 2 * ‖u x‖ ^ 2) K volume :=
        (hc.2.const_mul (2 * Bχ ^ 2)).add (hc.1.const_mul (2 * (N : ℝ) * Bd ^ 2))
      have haesm_G : ∀ i j : Fin N, AEStronglyMeasurable (fun x => G x i j) (volume.restrict K) := fun i j =>
        (hχ.continuous.aestronglyMeasurable.mul
          ((hGu_G i j).integrableOn_compact_subset hKsub hK).aestronglyMeasurable).add
          (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
            (hGu_u.integrableOn_compact_subset hKsub hK)).aestronglyMeasurable.mul (hcont_fd j).aestronglyMeasurable)
      have haesm : AEStronglyMeasurable (fun x => frobNormSq (G x)) (volume.restrict K) := by
        unfold frobNormSq frobInner
        exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          (haesm_G i j).mul (haesm_G i j)
      refine hdom.mono' haesm ((ae_restrict_iff' hK.measurableSet).mpr (ae_of_all _ fun x hx => ?_))
      rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
      have h1 := frobNormSq_add_le (χ x • Gu x) (outer x)
      rw [frobNormSq_smul] at h1
      have h2 : χ x ^ 2 ≤ Bχ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hBχ x hx) 2
      have h3 : frobNormSq (outer x) ≤ (N : ℝ) * Bd ^ 2 * ‖u x‖ ^ 2 := by
        unfold frobNormSq frobInner outer
        have hsum_i : ∀ j : Fin N, (∑ i : Fin N, (u x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) *
            (u x i * fderiv ℝ χ x (EuclideanSpace.single j 1))) ≤ Bd ^ 2 * ‖u x‖ ^ 2 := fun j => by
          have hfj : (fderiv ℝ χ x (EuclideanSpace.single j 1)) ^ 2 ≤ Bd ^ 2 := by
            have hle : |fderiv ℝ χ x (EuclideanSpace.single j 1)| ≤ Bd := by
              calc |fderiv ℝ χ x (EuclideanSpace.single j 1)|
                  = ‖fderiv ℝ χ x (EuclideanSpace.single j 1)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ χ x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ χ x).le_opNorm _
                _ ≤ Bd * 1 := by simp [hBd x hx]
                _ = Bd := mul_one _
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          have hu_sq : ∑ i : Fin N, u x i ^ 2 = ‖u x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
          calc ∑ i : Fin N, (u x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) *
                (u x i * fderiv ℝ χ x (EuclideanSpace.single j 1))
              = (fderiv ℝ χ x (EuclideanSpace.single j 1)) ^ 2 * ∑ i : Fin N, u x i ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = (fderiv ℝ χ x (EuclideanSpace.single j 1)) ^ 2 * ‖u x‖ ^ 2 := by rw [hu_sq]
            _ ≤ Bd ^ 2 * ‖u x‖ ^ 2 := mul_le_mul_of_nonneg_right hfj (sq_nonneg _)
        calc ∑ i : Fin N, ∑ j : Fin N, (Matrix.of fun i j => u x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) i j *
              (Matrix.of fun i j => u x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) i j
            = ∑ j : Fin N, ∑ i : Fin N, (u x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) *
                (u x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) := Finset.sum_comm
          _ ≤ ∑ _j : Fin N, Bd ^ 2 * ‖u x‖ ^ 2 := Finset.sum_le_sum fun j _ => hsum_i j
          _ = (N : ℝ) * Bd ^ 2 * ‖u x‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      nlinarith [frobNormSq_nonneg (Gu x)]
  have hw12 : InW12Loc (fun x => χ x • u x) U := ⟨G, hG_weak, hcomp⟩
  refine ⟨hw12, ?_⟩
  have hwg_p := weakGrad_unique_ae hU hG_weak hw12
  have hwg_u := weakGrad_unique_ae hU ⟨hGu_u, hGu_G, hGu_w⟩ ⟨Gu, ⟨hGu_u, hGu_G, hGu_w⟩, hGu_c⟩
  filter_upwards [hwg_p, hwg_u] with x hx1 hx2
  unfold symGrad; rw [hx1, hx2]; dsimp only [G, outer]; rw [symPart_add, symPart_smul]

/-- Extending a `W^{1,2}_{loc}(B_1 \ P_0)` field vanishing outside `B(0, 9/10)` to all of `P_0ᶜ`. -/
private lemma inW12Loc_extend_zero_outside_ball {N : ℕ} {P0 : Set (Euc N)}
    (hP0_cl : IsClosed P0) {φ : Euc N → Euc N}
    (hφ_w12 : InW12Loc φ (Metric.ball 0 1 \ P0))
    (hφ_supp : ∀ x, x ∉ Metric.ball 0 (9 / 10) → φ x = 0) :
    InW12Loc φ P0ᶜ ∧
    (∀ᵐ x ∂(volume.restrict (Metric.ball 0 1 \ P0)),
      symGrad φ P0ᶜ x = symGrad φ (Metric.ball 0 1 \ P0) x) ∧
    (∀ᵐ x ∂(volume.restrict (P0ᶜ \ Metric.ball 0 (9 / 10))),
      symGrad φ P0ᶜ x = 0) := by
  have hB_open : IsOpen (Metric.ball (0 : Euc N) 1 \ P0) := Metric.isOpen_ball.sdiff hP0_cl
  have hOut_open : IsOpen (P0ᶜ \ Metric.closedBall (0 : Euc N) (9 / 10)) :=
    hP0_cl.isOpen_compl.sdiff isClosed_closedBall
  have hB_out_open : IsOpen ((Metric.ball (0 : Euc N) 1 \ P0) \ Metric.closedBall 0 (9 / 10)) :=
    hB_open.sdiff isClosed_closedBall
  have ⟨G0, ⟨hG0_u, hG0_G, hG0_w⟩, hG0_c⟩ := hφ_w12
  -- G0 = 0 a.e. on (B_1 \ P0) \ closedBall 0 (9/10)
  have hG0_zero_ann : ∀ᵐ x ∂(volume.restrict ((Metric.ball (0 : Euc N) 1 \ P0) \ Metric.closedBall 0 (9 / 10))),
      G0 x = 0 := by
    have h1 := weakGrad_eq_ae_on_open hB_out_open sdiff_subset subset_rfl hφ_w12 (inW12Loc_zero _)
      ((ae_restrict_iff' hB_out_open.measurableSet).mpr (ae_of_all _ fun x hx =>
        hφ_supp x (fun h => hx.2 (Metric.ball_subset_closedBall h))))
    have h2 := weakGrad_unique_ae hB_open ⟨hG0_u, hG0_G, hG0_w⟩ hφ_w12
    have h3 := weakGrad_unique_ae hB_out_open (⟨locallyIntegrableOn_const 0,
      fun _ _ => locallyIntegrableOn_const 0, fun _ _ _ _ => by simp⟩ :
        HasWeakDerivOn (fun _ : Euc N => (0 : Euc N)) (fun _ => 0) _) (inW12Loc_zero _)
    filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset sdiff_subset h2, h3] with x hx1 hx2 hx3
    rw [← hx2, hx1, hx3]
  let G : Euc N → Mat N := fun x => if x ∈ Metric.ball (0 : Euc N) (19 / 20) then G0 x else 0
  have hG_eq_B : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ P0)), G x = G0 x := by
    rw [ae_restrict_iff' hB_open.measurableSet]
    have hae := (ae_restrict_iff' hB_out_open.measurableSet).mp hG0_zero_ann
    filter_upwards [hae] with x hx hxB
    dsimp only [G]; split_ifs with h19
    · rfl
    · have hnot9 : x ∉ Metric.closedBall (0 : Euc N) (9 / 10) := fun hcl =>
        h19 (Metric.closedBall_subset_ball (by norm_num) hcl)
      exact (hx ⟨hxB, hnot9⟩).symm
  have hG_weak : HasWeakDerivOn φ G P0ᶜ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      by_cases hxB : x ∈ Metric.ball (0 : Euc N) 1
      · have hnhds : 𝓝[Metric.ball (0 : Euc N) 1 \ P0] x = 𝓝[P0ᶜ] x := by
          have heq : Metric.ball (0 : Euc N) 1 \ P0 = Metric.ball 0 1 ∩ P0ᶜ := rfl
          rw [heq, inter_comm, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hxB))]
        obtain ⟨s, hs, hint⟩ := hG0_u x ⟨hxB, hx⟩
        exact ⟨s, hnhds ▸ hs, hint⟩
      · have hxOut : x ∈ P0ᶜ \ Metric.closedBall (0 : Euc N) (9 / 10) :=
          ⟨hx, fun hcl => hxB (Metric.closedBall_subset_ball (by norm_num) hcl)⟩
        refine ⟨P0ᶜ \ Metric.closedBall 0 (9 / 10), nhdsWithin_le_nhds (hOut_open.mem_nhds hxOut), ?_⟩
        exact integrableOn_zero.congr_fun (fun y hy => (hφ_supp y fun h => hy.2 (Metric.ball_subset_closedBall h)).symm)
          hOut_open.measurableSet
    · intro i j x hx
      by_cases hxB : x ∈ Metric.ball (0 : Euc N) 1
      · have hnhds : 𝓝[Metric.ball (0 : Euc N) 1 \ P0] x = 𝓝[P0ᶜ] x := by
          have heq : Metric.ball (0 : Euc N) 1 \ P0 = Metric.ball 0 1 ∩ P0ᶜ := rfl
          rw [heq, inter_comm, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hxB))]
        obtain ⟨s, hs, hint⟩ := hG0_G i j x ⟨hxB, hx⟩
        refine ⟨s ∩ (Metric.ball 0 1 \ P0), Filter.inter_mem (hnhds ▸ hs)
          (nhdsWithin_le_nhds (hB_open.mem_nhds ⟨hxB, hx⟩)), ?_⟩
        exact (hint.mono_set inter_subset_left).congr_fun_ae
          (ae_restrict_of_ae_restrict_of_subset inter_subset_right
            (by filter_upwards [hG_eq_B] with y hy; rw [hy]))
      · have hxOut : x ∈ P0ᶜ \ Metric.closedBall (0 : Euc N) (19 / 20) :=
          ⟨hx, fun hcl => hxB (Metric.closedBall_subset_ball (by norm_num) hcl)⟩
        have hopen19 : IsOpen (P0ᶜ \ Metric.closedBall (0 : Euc N) (19 / 20)) :=
          hP0_cl.isOpen_compl.sdiff isClosed_closedBall
        refine ⟨P0ᶜ \ Metric.closedBall 0 (19 / 20), nhdsWithin_le_nhds (hopen19.mem_nhds hxOut), ?_⟩
        exact integrableOn_zero.congr_fun (fun y hy => by
          have hnot : y ∉ Metric.ball (0 : Euc N) (19 / 20) := fun h => hy.2 (Metric.ball_subset_closedBall h)
          simp only [G, hnot, ↓reduceIte, Matrix.zero_apply]) hopen19.measurableSet
    · intro ψ ⟨hψ_cd, hψ_cs, hψ_sub⟩ i j
      -- Use a smooth bump η = 1 on closedBall 0 (19/20) supported in B(0, 1)
      let b : ContDiffBump (0 : Euc N) := ⟨19 / 20, 39 / 40, by norm_num, by norm_num⟩
      have hb_cd : ContDiff ℝ ∞ b := b.contDiff
      have hb_one : ∀ x ∈ Metric.closedBall (0 : Euc N) (19 / 20), b x = 1 := fun x hx => b.one_of_mem_closedBall hx
      let ψ1 : Euc N → ℝ := fun x => b x * ψ x
      have hts_ψ1 : tsupport ψ1 ⊆ Metric.ball (0 : Euc N) 1 \ P0 := by
        have h1 : tsupport ψ1 ⊆ tsupport b ∩ tsupport ψ :=
          subset_inter (tsupport_mul_subset_left) (tsupport_mul_subset_right)
        refine h1.trans fun x ⟨hxb, hxψ⟩ => ⟨?_, hψ_sub hxψ⟩
        have hcl : tsupport b ⊆ Metric.closedBall (0 : Euc N) (39 / 40) := by
          rw [b.tsupport_eq]
        exact Metric.closedBall_subset_ball (by norm_num) (hcl hxb)
      have hψ1_test : IsSmoothTestFun (Metric.ball 0 1 \ P0) ψ1 :=
        ⟨hb_cd.mul hψ_cd, hψ_cs.mul_left, hts_ψ1⟩
      have hw := hG0_w ψ1 hψ1_test i j
      -- On B(0, 19/20), ψ1 = ψ and fderiv ψ1 = fderiv ψ; outside B(0, 19/20), φ = 0 and G = 0!
      have hfd_eq : ∀ x ∈ Metric.ball (0 : Euc N) (19 / 20), fderiv ℝ ψ1 x = fderiv ℝ ψ x := fun x hx => by
        have hev : ψ1 =ᶠ[𝓝 x] ψ := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy => by
          dsimp only [ψ1]; rw [hb_one y (Metric.ball_subset_closedBall hy), one_mul]
        exact hev.fderiv_eq
      have hlhs : (∫ x in P0ᶜ, φ x i * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =
          ∫ x in Metric.ball 0 1 \ P0, φ x i * fderiv ℝ ψ1 x (EuclideanSpace.single j 1) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := P0ᶜ) (fun x hx => by
              have hnot : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
              have hd0 : fderiv ℝ ψ x = 0 := ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
                (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
                  fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
              simp [hd0]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1 \ P0) (fun x hx => by
              have hnot : x ∉ tsupport ψ1 := fun h => hx (hts_ψ1 h)
              have hd0 : fderiv ℝ ψ1 x = 0 := ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
                (Filter.eventually_of_mem ((isClosed_tsupport ψ1).isOpen_compl.mem_nhds hnot)
                  fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
              simp [hd0])]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        by_cases hx19 : x ∈ Metric.ball (0 : Euc N) (19 / 20)
        · rw [hfd_eq x hx19]
        · have hnot9 : x ∉ Metric.ball (0 : Euc N) (9 / 10) := fun h => hx19 (Metric.ball_subset_ball (by norm_num) h)
          simp [hφ_supp x hnot9]
      have hrhs : (∫ x in P0ᶜ, G x i j * ψ x) = ∫ x in Metric.ball 0 1 \ P0, G0 x i j * ψ1 x := by
        have h1 : (∫ x in P0ᶜ, G x i j * ψ x) = ∫ x in Metric.ball 0 1 \ P0, G x i j * ψ x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := P0ᶜ)
                (fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h => hx (hψ_sub h)]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1 \ P0) (fun x hx => by
                by_cases hxP : x ∈ P0
                · simp [image_eq_zero_of_notMem_tsupport fun h => (hψ_sub h) hxP]
                · have hxnotB : x ∉ Metric.ball (0 : Euc N) 1 := fun h => hx ⟨h, hxP⟩
                  have hnot19 : x ∉ Metric.ball (0 : Euc N) (19 / 20) := fun h => hxnotB (Metric.ball_subset_ball (by norm_num) h)
                  simp only [G, hnot19, ↓reduceIte, Matrix.zero_apply, zero_mul])]
        rw [h1]
        refine setIntegral_congr_ae hB_open.measurableSet ?_
        have hae := (ae_restrict_iff' hB_out_open.measurableSet).mp hG0_zero_ann
        filter_upwards [hae] with x hx hxB
        by_cases hx19 : x ∈ Metric.ball (0 : Euc N) (19 / 20)
        · simp only [G, hx19, ↓reduceIte, ψ1, hb_one x (Metric.ball_subset_closedBall hx19), one_mul]
        · have hnot9 : x ∉ Metric.closedBall (0 : Euc N) (9 / 10) := fun hcl =>
            hx19 (Metric.closedBall_subset_ball (by norm_num) hcl)
          have h0 := hx ⟨hxB, hnot9⟩
          simp only [G, hx19, ↓reduceIte, h0, Matrix.zero_apply, zero_mul]
      rw [hlhs, hrhs]; exact hw
  have hcomp : ∀ K : Set (Euc N), IsCompact K → K ⊆ P0ᶜ →
      IntegrableOn (fun x => ‖φ x‖ ^ 2) K volume ∧ IntegrableOn (fun x => frobNormSq (G x)) K volume := by
    intro K hK hKsub
    let K1 := K ∩ Metric.closedBall (0 : Euc N) (19 / 20)
    have hK1_cpct : IsCompact K1 := hK.inter_right isClosed_closedBall
    have hK1_sub : K1 ⊆ Metric.ball (0 : Euc N) 1 \ P0 := fun x ⟨hxK, hxcl⟩ =>
      ⟨Metric.closedBall_subset_ball (by norm_num) hxcl, hKsub hxK⟩
    have hc1 := hG0_c K1 hK1_cpct hK1_sub
    have hK_split : K = K1 ∪ (K \ Metric.closedBall 0 (19 / 20)) := by
      ext x; by_cases h : x ∈ Metric.closedBall (0 : Euc N) (19 / 20) <;> simp [K1]
    rw [hK_split]
    refine ⟨hc1.1.union (integrableOn_zero.congr_fun (fun x hx => by
      have hnot9 : x ∉ Metric.ball (0 : Euc N) (9 / 10) := fun h => hx.2 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) h))
      simp [hφ_supp x hnot9]) (hK.measurableSet.diff isClosed_closedBall.measurableSet)), ?_⟩
    have hG_K1 : IntegrableOn (fun x => frobNormSq (G x)) K1 volume :=
      hc1.2.congr_fun_ae (ae_restrict_of_ae_restrict_of_subset hK1_sub
        (by filter_upwards [hG_eq_B] with x hx; rw [hx]))
    refine hG_K1.union (integrableOn_zero.congr_fun (fun x hx => by
      have hnot19 : x ∉ Metric.ball (0 : Euc N) (19 / 20) := fun h => hx.2 (Metric.ball_subset_closedBall h)
      simp only [G, hnot19, ↓reduceIte, frobNormSq, frobInner, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]) (hK.measurableSet.diff isClosed_closedBall.measurableSet))
  have hw12 : InW12Loc φ P0ᶜ := ⟨G, hG_weak, hcomp⟩
  refine ⟨hw12, ?_, ?_⟩
  · have h1 := weakGrad_eq_ae_on_open hB_open (fun x hx => hx.2) subset_rfl hw12 hφ_w12 (ae_of_all _ fun _ => rfl)
    filter_upwards [h1] with x hx; unfold symGrad; rw [hx]
  · have hOut_open' : IsOpen (P0ᶜ \ Metric.closedBall (0 : Euc N) (9 / 10)) :=
      hP0_cl.isOpen_compl.sdiff isClosed_closedBall
    have h1 := weakGrad_eq_ae_on_open hOut_open' sdiff_subset subset_rfl hw12 (inW12Loc_zero _)
      ((ae_restrict_iff' hOut_open'.measurableSet).mpr (ae_of_all _ fun x hx =>
        hφ_supp x (fun h => hx.2 (Metric.ball_subset_closedBall h))))
    have h2 := symGrad_zero_ae hOut_open'
    -- Note sphere 0 (9/10) has volume 0, so P0ᶜ \ ball 0 (9/10) =ᵐ P0ᶜ \ closedBall 0 (9/10)
    have hsph0 : volume (Metric.sphere (0 : Euc N) (9 / 10)) = 0 :=
      Measure.addHaar_sphere_of_ne_zero volume 0 (by norm_num : (9 / 10 : ℝ) ≠ 0)
    have hdiff_null : volume ((P0ᶜ \ Metric.ball (0 : Euc N) (9 / 10)) \ (P0ᶜ \ Metric.closedBall 0 (9 / 10))) = 0 := by
      refine measure_mono_null (fun x hx => ?_) hsph0
      have h1 : 9 / 10 ≤ dist x 0 := not_lt.mp (by simpa [Metric.mem_ball] using hx.1.2)
      have h2 : dist x 0 ≤ 9 / 10 := by
        by_contra hgt; push Not at hgt
        exact hx.2 ⟨hx.1.1, by simpa [Metric.mem_closedBall, not_le] using hgt⟩
      exact Metric.mem_sphere.mpr (le_antisymm h2 h1)
    have hmeas1 : MeasurableSet (P0ᶜ \ Metric.ball (0 : Euc N) (9 / 10)) :=
      hP0_cl.isOpen_compl.measurableSet.diff measurableSet_ball
    rw [ae_restrict_iff' hmeas1]
    have hae1 := (ae_restrict_iff' hOut_open'.measurableSet).mp h1
    have hae2 := (ae_restrict_iff' hOut_open'.measurableSet).mp h2
    have hae3 : ∀ᵐ x ∂volume, x ∉ (P0ᶜ \ Metric.ball (0 : Euc N) (9 / 10)) \ (P0ᶜ \ Metric.closedBall 0 (9 / 10)) :=
      compl_mem_ae_iff.mpr (by simpa using hdiff_null)
    filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3 hxmem
    have hxout : x ∈ P0ᶜ \ Metric.closedBall (0 : Euc N) (9 / 10) := by
      by_contra hnot; exact hx3 ⟨hxmem, hnot⟩
    unfold symGrad at hx2 ⊢
    rw [hx1 hxout]; exact hx2 hxout

/-- `L^2` continuity of affine shift-dilation `x ↦ (1 + 3 ε) • g ((1 + 3 ε) • x + ε • v)` as `ε → 0⁺`. -/
private lemma tendsto_l2_affine_shift {N : ℕ} (g : Euc N → Mat N) (v : Euc N)
    (hg_aesm : ∀ i j : Fin N, AEStronglyMeasurable (fun x => g x i j) volume)
    (hg_int : Integrable (fun x => frobNormSq (g x)) volume) :
    Tendsto (fun ε : ℝ => ∫ x : Euc N,
      frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • v) - g x)) (𝓝[>] 0) (𝓝 0) := by
  -- Entrywise reduction: frobNormSq = ∑ i j, ((1+3ε) * g_ij(T x) - g_ij x)^2
  suffices hentry : ∀ i j : Fin N,
      Tendsto (fun ε : ℝ => ∫ x : Euc N,
        ((1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • v) i j - g x i j) ^ 2) (𝓝[>] 0) (𝓝 0) by
    have htend_sum : ∀ {α : Type} (s : Finset α) (F : α → ℝ → ℝ),
        (∀ a ∈ s, Tendsto (F a) (𝓝[>] 0) (𝓝 0)) →
        Tendsto (fun ε => ∑ a ∈ s, F a ε) (𝓝[>] 0) (𝓝 0) := by
      intro α s F hF
      induction s using Finset.cons_induction_on with
      | empty => simp
      | cons a s ha ih =>
        have h1 : (fun ε => ∑ b ∈ Finset.cons a s ha, F b ε) = fun ε => F a ε + ∑ b ∈ s, F b ε := by
          ext ε; exact Finset.sum_cons ha
        rw [h1]
        simpa using (hF a (Finset.mem_cons_self a s)).add (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))
    have hint_sum_int : ∀ {α : Type} (s : Finset α) (F : α → Euc N → ℝ),
        (∀ a ∈ s, Integrable (F a) volume) →
        Integrable (fun x => ∑ a ∈ s, F a x) volume := by
      intro α s F hF
      induction s using Finset.cons_induction_on with
      | empty => simp
      | cons a s ha ih =>
        have h1 : (fun x => ∑ b ∈ Finset.cons a s ha, F b x) = fun x => F a x + ∑ b ∈ s, F b x := by
          ext x; exact Finset.sum_cons ha
        rw [h1]
        exact (hF a (Finset.mem_cons_self a s)).add (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))
    have hint_sum : ∀ {α : Type} (s : Finset α) (F : α → Euc N → ℝ),
        (∀ a ∈ s, Integrable (F a) volume) →
        (∑ a ∈ s, ∫ x : Euc N, F a x) = ∫ x : Euc N, ∑ a ∈ s, F a x := by
      intro α s F hF
      induction s using Finset.cons_induction_on with
      | empty => simp
      | cons a s ha ih =>
        have h1 : (fun x => ∑ b ∈ Finset.cons a s ha, F b x) = fun x => F a x + ∑ b ∈ s, F b x := by
          ext x; exact Finset.sum_cons ha
        rw [Finset.sum_cons, ih (fun b hb => hF b (Finset.mem_cons_of_mem hb)), h1,
            integral_add (hF a (Finset.mem_cons_self a s))
              (hint_sum_int s F fun b hb => hF b (Finset.mem_cons_of_mem hb))]
    have hsum : Tendsto (fun ε : ℝ => ∑ i : Fin N, ∑ j : Fin N,
        ∫ x : Euc N, ((1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • v) i j - g x i j) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      htend_sum Finset.univ _ fun i _ => htend_sum Finset.univ _ fun j _ => hentry i j
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 40)] with ε hε
    have hc_pos : 0 < 1 + 3 * ε := by linarith [hε.1]
    have hcomp_int : ∀ i j : Fin N, Integrable (fun x : Euc N =>
        ((1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • v) i j - g x i j) ^ 2) volume := fun i j => by
      have hij_sq : Integrable (fun x => (g x i j) ^ 2) volume := by
        refine hg_int.mono' ((hg_aesm i j).pow 2) (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        unfold frobNormSq frobInner
        have h1 : g x i j * g x i j ≤ ∑ j' : Fin N, g x i j' * g x i j' :=
          Finset.single_le_sum (fun j' _ => mul_self_nonneg _) (Finset.mem_univ j)
        have h2 : ∑ j' : Fin N, g x i j' * g x i j' ≤ ∑ i' : Fin N, ∑ j' : Fin N, g x i' j' * g x i' j' :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg _) (Finset.mem_univ i)
        nlinarith
      -- Pullback of hij_sq along T(x) = (1 + 3 ε) • x + ε • v is integrable!
      have hT_int : Integrable (fun x => (g ((1 + 3 * ε) • x + ε • v) i j) ^ 2) volume :=
        (hij_sq.comp_add_right (ε • v)).comp_smul (ne_of_gt hc_pos)
      have hdom : Integrable (fun x => 2 * (1 + 3 * ε) ^ 2 * (g ((1 + 3 * ε) • x + ε • v) i j) ^ 2 +
          2 * (g x i j) ^ 2) volume :=
        (hT_int.const_mul (2 * (1 + 3 * ε) ^ 2)).add (hij_sq.const_mul 2)
      have haesm_T : AEStronglyMeasurable (fun x => g ((1 + 3 * ε) • x + ε • v) i j) volume := by
        have h1 : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x + ε • v) volume volume :=
          qmp_affine_right (ε • v) (ne_of_gt hc_pos)
        exact (hg_aesm i j).comp_quasiMeasurePreserving h1
      refine hdom.mono' ((((haesm_T.const_mul (1 + 3 * ε)).sub (hg_aesm i j)).pow 2)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ((1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • v) i j + g x i j)]
    have hsum_eq2 : (∑ i : Fin N, ∑ j : Fin N, ∫ x : Euc N,
        ((1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • v) i j - g x i j) ^ 2) =
        ∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • v) - g x) := by
      have h1 : ∀ i : Fin N, (∑ j : Fin N, ∫ x : Euc N,
          ((1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • v) i j - g x i j) ^ 2) =
          ∫ x : Euc N, ∑ j : Fin N, ((1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • v) i j - g x i j) ^ 2 := fun i =>
        hint_sum Finset.univ _ fun j _ => hcomp_int i j
      simp_rw [h1]
      rw [hint_sum Finset.univ _ fun i _ => hint_sum_int Finset.univ _ fun j _ => hcomp_int i j]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold frobNormSq frobInner
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    exact hsum_eq2
  -- Entrywise proof using MemLp.exists_hasCompactSupport_integral_rpow_sub_le!
  intro i j
  let f : Euc N → ℝ := fun x => g x i j
  have hf_sq : Integrable (fun x => (f x) ^ 2) volume := by
    refine hg_int.mono' ((hg_aesm i j).pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold frobNormSq frobInner
    have h1 : g x i j * g x i j ≤ ∑ j' : Fin N, g x i j' * g x i j' :=
      Finset.single_le_sum (fun j' _ => mul_self_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin N, g x i j' * g x i j' ≤ ∑ i' : Fin N, ∑ j' : Fin N, g x i' j' * g x i' j' :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg _) (Finset.mem_univ i)
    nlinarith
  have hf_memLp : MemLp f (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
    rw [memLp_two_iff_integrable_sq (hg_aesm i j)]
    exact hf_sq
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Approximate f in L^2 by continuous compactly supported h with ∫ (f - h)^2 ≤ η / 100
  obtain ⟨h, hh_cs, hh_err, hh_cont, _⟩ :=
    hf_memLp.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < η / 100)
  have hh_err' : (∫ x : Euc N, (f x - h x) ^ 2) ≤ η / 100 := by
    simpa [Real.norm_eq_abs, sq_abs] using hh_err
  -- Dominated convergence for the continuous compactly supported part h!
  obtain ⟨R, hR⟩ := hh_cs.isBounded.subset_closedBall (0 : Euc N)
  let Rbig : ℝ := max R 0 + ‖v‖ + 2
  have hRbig_pos : 0 < Rbig := by dsimp only [Rbig]; linarith [le_max_right R 0, norm_nonneg v]
  obtain ⟨Mh, hMh⟩ := (isCompact_closedBall (0 : Euc N) R).exists_bound_of_continuousOn hh_cont.continuousOn
  let Bh : ℝ := max Mh 0
  have hBh : ∀ x : Euc N, |h x| ≤ Bh := fun x => by
    by_cases hx : x ∈ tsupport h
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMh x (hR hx)) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hh_tend : Tendsto (fun ε : ℝ => ∫ x : Euc N, ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    let bound : Euc N → ℝ := (Metric.closedBall (0 : Euc N) Rbig).indicator (fun _ => (3 * Bh) ^ 2)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator isClosed_closedBall.measurableSet
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ : Euc N, (0 : ℝ)) by simp]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 40)] with ε _
      exact (((continuous_const.mul (hh_cont.comp ((continuous_const_smul (1 + 3 * ε)).add continuous_const))).sub hh_cont).pow 2).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 40)] with ε hε
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ Metric.closedBall (0 : Euc N) Rbig
      · dsimp only [bound]; rw [Set.indicator_of_mem hx]
        have h1 : |(1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x| ≤ 3 * Bh := by
          have htri := abs_sub ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v)) (h x)
          rw [abs_mul, abs_of_pos (show 0 < 1 + 3 * ε by linarith [hε.1])] at htri
          have hb1 := hBh ((1 + 3 * ε) • x + ε • v)
          have hb2 := hBh x
          nlinarith [hε.1, hε.2, abs_nonneg (h ((1 + 3 * ε) • x + ε • v)), abs_nonneg (h x)]
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · dsimp only [bound]; rw [Set.indicator_of_notMem hx]
        have hx_gt : Rbig < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hx
        have hx_not : x ∉ tsupport h := fun hmem => by
          have : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
          dsimp only [Rbig] at hx_gt; linarith [le_max_left R 0, norm_nonneg v]
        have hTx_not : (1 + 3 * ε) • x + ε • v ∉ tsupport h := fun hmem => by
          have hle : ‖(1 + 3 * ε) • x + ε • v‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
          have htri := norm_add_le ((1 + 3 * ε) • x + ε • v) (-(ε • v))
          have hsub : ((1 + 3 * ε) • x + ε • v) + -(ε • v) = (1 + 3 * ε) • x := by abel
          rw [hsub, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (show 0 < 1 + 3 * ε by linarith [hε.1]), abs_of_pos hε.1] at htri
          dsimp only [Rbig] at hx_gt
          have h1 : (1 + 3 * ε) * ‖x‖ > Rbig := by nlinarith [hε.1, norm_nonneg x]
          nlinarith [le_max_left R 0, hε.2, norm_nonneg v]
        rw [image_eq_zero_of_notMem_tsupport hx_not, image_eq_zero_of_notMem_tsupport hTx_not]
        simp
    · refine ae_of_all _ fun x => ?_
      have hc : Continuous (fun ε : ℝ => ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2) := by
        exact (((continuous_const.add (continuous_const.mul continuous_id)).mul
          (hh_cont.comp (((continuous_const.add (continuous_const.mul continuous_id)).smul continuous_const).add
            (continuous_id.smul continuous_const)))).sub continuous_const).pow 2
      have h0 : ((1 + 3 * (0 : ℝ)) * h ((1 + 3 * (0 : ℝ)) • x + (0 : ℝ) • v) - h x) ^ 2 = 0 := by simp
      simpa [h0] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  -- Combine with triangle inequality and change of variables!
  have hh_ev : ∀ᶠ ε in 𝓝[>] 0, ∫ x : Euc N, ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2 < η / 10 := by
    have := (Metric.tendsto_nhds.mp hh_tend) (η / 10) (by positivity)
    filter_upwards [this] with ε hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hε
    exact hε
  filter_upwards [hh_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 40)] with ε hε_h hε
  have hc_pos : 0 < 1 + 3 * ε := by linarith [hε.1]
  have hc_le : 1 + 3 * ε ≤ 2 := by linarith [hε.2]
  have hh_sq_int : Integrable (fun x => (h x) ^ 2) volume :=
    ((continuous_pow 2).comp hh_cont).integrable_of_hasCompactSupport (hh_cs.comp_left (by simp))
  have hdiff_int : Integrable (fun x => (f x - h x) ^ 2) volume := by
    refine ((hf_sq.const_mul 2).add (hh_sq_int.const_mul 2)).mono' (((hg_aesm i j).sub hh_cont.aestronglyMeasurable).pow 2)
      (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (f x + h x)]
  have hdiff_pull_int : Integrable (fun x => (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v)) ^ 2) volume :=
    (hdiff_int.comp_add_right (ε • v)).comp_smul (ne_of_gt hc_pos)
  have hdiff_pull_eq : (∫ x : Euc N, (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v)) ^ 2) =
      ((1 + 3 * ε) ^ N)⁻¹ * ∫ x : Euc N, (f x - h x) ^ 2 := by
    have himg_u : (fun y : Euc N => (0 : Euc N) + (1 + 3 * ε) • y) '' Set.univ = Set.univ := by
      ext w; simp only [mem_image, mem_univ, true_and, zero_add, iff_true]
      exact ⟨(1 + 3 * ε)⁻¹ • w, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]⟩
    have h1 := setIntegral_affine_dilation (0 : Euc N) hc_pos MeasurableSet.univ
      (fun w => (f (w + ε • v) - h (w + ε • v)) ^ 2)
    rw [himg_u, setIntegral_univ, setIntegral_univ] at h1
    simp only [zero_add] at h1
    have h2 : (∫ w : Euc N, (f (w + ε • v) - h (w + ε • v)) ^ 2) = ∫ x : Euc N, (f x - h x) ^ 2 :=
      integral_add_right_eq_self (fun x => (f x - h x) ^ 2) (ε • v)
    rw [h2] at h1
    have hmul := congrArg (fun z => ((1 + 3 * ε) ^ N)⁻¹ * z) h1
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos hc_pos N)), one_mul] at hmul
    exact hmul.symm
  have hh_diff_int : Integrable (fun x => ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2) volume := by
    have h1 : Integrable (fun x => (h ((1 + 3 * ε) • x + ε • v)) ^ 2) volume :=
      (hh_sq_int.comp_add_right (ε • v)).comp_smul (ne_of_gt hc_pos)
    refine ((h1.const_mul (2 * (1 + 3 * ε) ^ 2)).add (hh_sq_int.const_mul 2)).mono'
      (((continuous_const.mul (hh_cont.comp ((continuous_const_smul (1 + 3 * ε)).add continuous_const))).sub hh_cont).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) + h x)]
  have hpoint : ∀ x : Euc N, ((1 + 3 * ε) * f ((1 + 3 * ε) • x + ε • v) - f x) ^ 2 ≤
      3 * (1 + 3 * ε) ^ 2 * (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v)) ^ 2 +
      3 * ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2 +
      3 * (f x - h x) ^ 2 := fun x => by
    set a := (1 + 3 * ε) * (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v))
    set b := (1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x
    set c := h x - f x
    have hsum : (1 + 3 * ε) * f ((1 + 3 * ε) • x + ε • v) - f x = a + b + c := by dsimp only [a, b, c]; ring
    rw [hsum]
    have h3 : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have ha2 : a ^ 2 = (1 + 3 * ε) ^ 2 * (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v)) ^ 2 := by
      dsimp only [a]; ring
    have hc2 : c ^ 2 = (f x - h x) ^ 2 := by dsimp only [c]; ring
    linarith
  have hdom_int : Integrable (fun x =>
      3 * (1 + 3 * ε) ^ 2 * (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v)) ^ 2 +
      3 * ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2 +
      3 * (f x - h x) ^ 2) volume :=
    ((hdiff_pull_int.const_mul (3 * (1 + 3 * ε) ^ 2)).add (hh_diff_int.const_mul 3)).add (hdiff_int.const_mul 3)
  have hle_int : (∫ x : Euc N, ((1 + 3 * ε) * f ((1 + 3 * ε) • x + ε • v) - f x) ^ 2) ≤
      3 * (1 + 3 * ε) ^ 2 * ((1 + 3 * ε) ^ N)⁻¹ * (∫ x : Euc N, (f x - h x) ^ 2) +
      3 * (∫ x : Euc N, ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2) +
      3 * (∫ x : Euc N, (f x - h x) ^ 2) := by
    have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hdom_int (ae_of_all _ hpoint)
    have h2 : (∫ x : Euc N,
        3 * (1 + 3 * ε) ^ 2 * (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v)) ^ 2 +
        3 * ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2 +
        3 * (f x - h x) ^ 2) =
        3 * (1 + 3 * ε) ^ 2 * (∫ x : Euc N, (f ((1 + 3 * ε) • x + ε • v) - h ((1 + 3 * ε) • x + ε • v)) ^ 2) +
        3 * (∫ x : Euc N, ((1 + 3 * ε) * h ((1 + 3 * ε) • x + ε • v) - h x) ^ 2) +
        3 * (∫ x : Euc N, (f x - h x) ^ 2) := by
      have ha := integral_add ((hdiff_pull_int.const_mul (3 * (1 + 3 * ε) ^ 2)).add (hh_diff_int.const_mul 3)) (hdiff_int.const_mul 3)
      have hb := integral_add (hdiff_pull_int.const_mul (3 * (1 + 3 * ε) ^ 2)) (hh_diff_int.const_mul 3)
      simp only [Pi.add_apply] at ha hb
      rw [ha, hb, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [h2, hdiff_pull_eq] at h1
    linarith
  have hinv_le1 : ((1 + 3 * ε) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hε.1]))
  have hcoeff : 3 * (1 + 3 * ε) ^ 2 * ((1 + 3 * ε) ^ N)⁻¹ ≤ 12 := by
    have : (1 + 3 * ε) ^ 2 ≤ 4 := by nlinarith
    have : 3 * (1 + 3 * ε) ^ 2 * ((1 + 3 * ε) ^ N)⁻¹ ≤ 3 * (1 + 3 * ε) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hinv_le1 (by positivity)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have herr_nn : 0 ≤ ∫ x : Euc N, (f x - h x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  nlinarith

/-- The topological frontier of `geomTube10 E x₀ ρ δ` has Lebesgue measure `0` whenever `E` is
relatively closed in `B(x₀, r₀)`, `ρ < r₀`, and `H^{N-1}(E ∩ B(x₀, r₀)) < ⊤`. -/
private lemma volume_frontier_geomTube10_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {E : Set (Euc N)} {x₀ : Euc N} {r₀ ρ : ℝ} (hρ_lt : ρ < r₀)
    (hE_cl : IsRelClosedIn E (Metric.ball x₀ r₀))
    (hE_fin : hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀) < ⊤) (δ : Euc N → ℝ) :
    volume (frontier (geomTube10 E x₀ ρ δ)) = 0 := by
  set W10 := geomTube10 E x₀ ρ δ
  have hW10_open : IsOpen W10 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  -- E ∩ closedBall x₀ ρ is compact
  have hEρ_cpct : IsCompact (E ∩ Metric.closedBall x₀ ρ) := by
    obtain ⟨_, FE, hFE_cl, hEF⟩ := hE_cl
    have heq : E ∩ Metric.closedBall x₀ ρ = FE ∩ Metric.closedBall x₀ ρ := by
      ext x; simp only [mem_inter_iff, hEF]
      exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, Metric.closedBall_subset_ball hρ_lt b⟩, b⟩⟩
    rw [heq]; exact (isCompact_closedBall x₀ ρ).of_isClosed_subset (hFE_cl.inter isClosed_closedBall) inter_subset_right
  -- Every y ∈ frontier W10 \ E has lower Lebesgue density ≥ 4^{-N} in W10!
  have hlow_dens : ∀ y ∈ frontier W10 \ E,
      ∃ s₀ > 0, ∀ s ∈ Ioo (0 : ℝ) s₀,
        ENNReal.ofReal ((1 / 4 : ℝ) ^ N) ≤ volume (W10 ∩ Metric.closedBall y s) / volume (Metric.closedBall y s) := by
    intro y ⟨hy_fr, hy_notE⟩
    have hy_notEρ : y ∉ E ∩ Metric.closedBall x₀ ρ := fun h => hy_notE h.1
    obtain ⟨s₁, hs₁_pos, hBs₁⟩ := Metric.isOpen_iff.mp hEρ_cpct.isClosed.isOpen_compl y hy_notEρ
    refine ⟨s₁ / 2, by positivity, fun s ⟨hs_pos, hs_lt⟩ => ?_⟩
    have hy_cl : y ∈ closure W10 := hy_fr.1
    obtain ⟨z, hzW, hzy⟩ := Metric.mem_closure_iff.mp hy_cl (s / 4) (by positivity)
    obtain ⟨x, hxEρ, hzx⟩ := mem_iUnion₂.mp hzW
    set rx := 10 * (δ x / 100000)
    have hxy_ge : s₁ ≤ dist x y := by
      by_contra hlt; push Not at hlt
      exact hBs₁ (Metric.mem_ball.mpr hlt) hxEρ
    have hzx_lt : dist z x < rx := Metric.mem_ball.mp hzx
    have hzx_gt : s < dist z x := by
      have := dist_triangle x z y; rw [dist_comm x z, dist_comm z y] at this
      have : dist y z < s / 4 := hzy
      linarith
    have hrx_gt : s < rx := lt_trans hzx_gt hzx_lt
    -- Move from z toward x by distance s / 2 to get a point w with B(w, s / 4) ⊆ B(x, rx) ∩ closedBall y s!
    have hzx_pos : 0 < ‖z - x‖ := by rw [← dist_eq_norm]; linarith
    let t : ℝ := (s / 2) / ‖z - x‖
    have ht_pos : 0 < t := div_pos (by positivity) hzx_pos
    have ht_lt1 : t < 1 := (div_lt_one hzx_pos).mpr (by rw [← dist_eq_norm]; linarith)
    let w : Euc N := z + t • (x - z)
    have hBw_sub : Metric.ball w (s / 4) ⊆ W10 ∩ Metric.closedBall y s := by
      intro u hu
      have huw : dist u w < s / 4 := Metric.mem_ball.mp hu
      have hwx : dist w x = dist z x - s / 2 := by
        rw [dist_eq_norm, dist_eq_norm]
        have hvec : w - x = (1 - t) • (z - x) := by dsimp only [w]; module
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), sub_mul, one_mul]
        dsimp only [t]; rw [div_mul_cancel₀ _ (ne_of_gt hzx_pos)]
      have hwz : dist w z = s / 2 := by
        rw [dist_eq_norm]
        have hvec : w - z = t • (x - z) := by dsimp only [w]; abel
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, norm_sub_rev]
        dsimp only [t]; exact div_mul_cancel₀ _ (ne_of_gt hzx_pos)
      refine ⟨mem_iUnion₂.mpr ⟨x, hxEρ, ?_⟩, ?_⟩
      · rw [Metric.mem_ball]; change dist u x < rx; linarith [dist_triangle u w x]
      · rw [Metric.mem_closedBall]
        have h1 := dist_triangle u w z
        have h2 := dist_triangle u z y
        rw [dist_comm y z] at hzy
        linarith
    have hvol_ball : volume (Metric.ball w (s / 4)) = ENNReal.ofReal ((1 / 4 : ℝ) ^ N) * volume (Metric.closedBall y s) := by
      have : Nontrivial (Euc N) := nontrivial_euc hN
      rw [Measure.addHaar_ball volume w (by positivity : 0 ≤ s / 4),
          Measure.addHaar_closedBall volume y (le_of_lt hs_pos), finrank_euclideanSpace_fin]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 2; ring
    have hle : ENNReal.ofReal ((1 / 4 : ℝ) ^ N) * volume (Metric.closedBall y s) ≤
        volume (W10 ∩ Metric.closedBall y s) := by
      rw [← hvol_ball]; exact measure_mono hBw_sub
    have hcb_pos : volume (Metric.closedBall y s) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume y hs_pos) (measure_mono Metric.ball_subset_closedBall))
    have hcb_fin : volume (Metric.closedBall y s) ≠ ⊤ := ne_of_lt measure_closedBall_lt_top
    exact (ENNReal.le_div_iff_mul_le (Or.inl hcb_pos) (Or.inl hcb_fin)).mpr hle
  -- By Besicovitch Lebesgue density theorem, almost every point of W10ᶜ has density 0 in W10!
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hW10_open.measurableSet
  have hdiff0 : volume (frontier W10 \ E) = 0 := by
    have hsub_null : frontier W10 \ E ⊆ { y : Euc N | ¬ Tendsto (fun r => volume (W10 ∩ Metric.closedBall y r) /
        volume (Metric.closedBall y r)) (𝓝[>] 0) (𝓝 (W10.indicator 1 y)) } := by
      intro y hy htend
      have hnotW : y ∉ W10 := by
        have := hy.1.2; rwa [hW10_open.interior_eq] at this
      rw [Set.indicator_of_notMem hnotW] at htend
      obtain ⟨s₀, hs₀, hlow⟩ := hlow_dens y hy
      have hpos_c : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 4 : ℝ) ^ N) := ENNReal.ofReal_pos.mpr (by positivity)
      have hev := (ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal ((1 / 4 : ℝ) ^ N) / 2)
        (ENNReal.div_pos hpos_c.ne' ENNReal.ofNat_ne_top)
      obtain ⟨s, hs1, hs2⟩ := (Filter.eventually_and.mpr ⟨hev, Ioo_mem_nhdsGT hs₀⟩).exists
      have h1 := hlow s hs2
      have hle_half : ENNReal.ofReal ((1 / 4 : ℝ) ^ N) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ N) / 2 := le_trans h1 hs1
      have hreal := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num)) hle_half
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at hreal
      have : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
      linarith
    have hae_compl : volume { y : Euc N | ¬ Tendsto (fun r => volume (W10 ∩ Metric.closedBall y r) /
        volume (Metric.closedBall y r)) (𝓝[>] 0) (𝓝 (W10.indicator 1 y)) } = 0 := by
      rwa [ae_iff] at hdens
    exact measure_mono_null hsub_null hae_compl
  have hE0 : volume E = 0 := by
    have heq : E = E ∩ Metric.ball x₀ r₀ := (inter_eq_left.mpr hE_cl.1).symm
    rw [heq]; exact volume_eq_zero_of_hausdorff_lt_top hN hE_fin
  have hcov : frontier W10 ⊆ (frontier W10 \ E) ∪ E := fun y hy => by
    by_cases h : y ∈ E; exact Or.inr h; exact Or.inl ⟨hy, h⟩
  exact measure_mono_null hcov (measure_union_null hdiff0 hE0)

/-- Packaged blow-up sequence data for the contradiction proof of Proposition 8.4. -/
private structure BlowupData {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) where
  Ωs : ℕ → Set (Euc N)
  hs : ℕ → Gauge
  Ms : (k : ℕ) → GriffithAlmostMinimizer (Ωs k) CE (hs k)
  xs : ℕ → Euc N
  rs : ℕ → ℝ
  Es : ℕ → Set (Euc N)
  νs : ℕ → Euc N
  ωs : ℕ → ℝ
  hrs : ∀ k, 0 < rs k
  hxs : ∀ k, xs k ∈ (Ms k).K
  hBs : ∀ k, Metric.ball (xs k) (rs k) ⊆ Ωs k
  hhs : ∀ k, (hs k).val (rs k) ≤ ext.eps_Ahlf
  hEs : ∀ k, IsMinSepExt (Ms k).K (Es k) (xs k) (rs k)
  hνs_opt : ∀ k, IsOptimalNormal (Ms k).K (xs k) (rs k) (νs k)
  hEs_ν : ∀ k, Es k ∈ CsepWith (Ms k).K (xs k) (rs k) (νs k)
  hωs_pos : ∀ k, 0 < ωs k
  hωs_eq : ∀ k, ωs k = omegaU (Ms k).u (Ms k).K (Ωs k) (xs k) (rs k)
  hβ_tend : Tendsto (fun k => betaK (Ms k).K (xs k) (rs k)) atTop (𝓝 0)
  hη_tend : Tendsto (fun k => etaK (Ms k).K (xs k) (rs k)) atTop (𝓝 0)
  herr_tend : Tendsto (fun k =>
    (betaK (Ms k).K (xs k) (rs k) *
      badMass (Ms k).K (Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (xs k) (rs k) +
     etaK (Ms k).K (xs k) (rs k) + (hs k).val (rs k)) / ωs k) atTop (𝓝 0)
  Q : Euc N ≃ₗᵢ[ℝ] Euc N
  ν₀ : Euc N
  hν₀_sph : ν₀ ∈ Metric.sphere (0 : Euc N) 1
  hQν₀ : Q ν₀ = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  hν_tend : Tendsto νs atTop (𝓝 ν₀)

private def BlowupData.T {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) (y : Euc N) : Euc N :=
  D.xs k + D.rs k • y

private def BlowupData.Tinv {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) (x : Euc N) : Euc N :=
  (D.rs k)⁻¹ • (x - D.xs k)

private def BlowupData.E' {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) : Set (Euc N) :=
  D.T k ⁻¹' D.Es k

private noncomputable def BlowupData.u' {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) (y : Euc N) : Euc N :=
  (Real.sqrt (D.ωs k * D.rs k))⁻¹ • (D.Ms k).u (D.T k y)

private def BlowupData.P0 {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) : Set (Euc N) :=
  { x : Euc N | lastCoord hN (D.Q x) = 0 }

private noncomputable def BlowupData.τ {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) : ℝ :=
  betaK (D.Ms k).K (D.xs k) (D.rs k) + ‖D.νs k - D.ν₀‖

private lemma BlowupData.lastCoord_Q_eq_inner {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (x : Euc N) :
    lastCoord hN (D.Q x) = inner ℝ x D.ν₀ := by
  have h1 : lastCoord hN (D.Q x) = inner ℝ (D.Q x) (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) := by
    unfold lastCoord
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  rw [h1, ← D.hQν₀, D.Q.inner_map_map]

private lemma BlowupData.T_preimage_ball {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) (r : ℝ) :
    D.T k ⁻¹' Metric.ball (D.xs k) (r * D.rs k) = Metric.ball (0 : Euc N) r := by
  ext y; simp only [BlowupData.T, mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
    sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (D.hrs k)]
  rw [mul_comm r (D.rs k)]
  exact mul_lt_mul_iff_right₀ (D.hrs k)

private lemma BlowupData.T_image_ball {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) (r : ℝ) :
    D.T k '' Metric.ball (0 : Euc N) r = Metric.ball (D.xs k) (r * D.rs k) := by
  ext x; simp only [BlowupData.T, mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (D.hrs k)]
    nlinarith [D.hrs k]
  · intro hx
    refine ⟨D.Tinv k x, ?_, ?_⟩
    · dsimp only [BlowupData.Tinv]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (D.hrs k))]
      have hmul := mul_lt_mul_of_pos_left hx (inv_pos.mpr (D.hrs k))
      rwa [mul_comm r (D.rs k), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (D.hrs k)), one_mul] at hmul
    · dsimp only [BlowupData.Tinv]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (D.hrs k)), one_smul, add_sub_cancel]

private lemma BlowupData.rescaled_props {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ) :
    IsRelClosedIn (D.E' k) (Metric.ball 0 1) ∧
    0 ≤ D.τ k ∧
    (∀ y ∈ D.E' k, |lastCoord hN (D.Q y)| ≤ D.τ k) ∧
    InLD (D.u' k) (Metric.ball 0 1 \ D.E' k) ∧
    (∫ y in Metric.ball 0 1 \ D.E' k,
      frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) = 1 ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      (∫ y in Metric.ball 0 r \ D.E' k,
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) =
      r ^ (N - 1) * omegaU (D.Ms k).u (D.Ms k).K (D.Ωs k) (D.xs k) (r * D.rs k) / D.ωs k) := by
  have hrk : 0 < D.rs k := D.hrs k
  have hωk : 0 < D.ωs k := D.hωs_pos k
  have hT_cont : Continuous (D.T k) := by unfold BlowupData.T; fun_prop
  have hE_cl := (D.hEs_ν k).1
  have hE'_cl : IsRelClosedIn (D.E' k) (Metric.ball 0 1) := by
    obtain ⟨hE_sub, FE, hFE_cl, hEF⟩ := hE_cl
    refine ⟨fun y hy => ?_, D.T k ⁻¹' FE, hFE_cl.preimage hT_cont, ?_⟩
    · have h1 := hE_sub hy
      rw [← one_mul (D.rs k)] at h1
      exact (D.T_preimage_ball k 1) ▸ h1
    · ext y; simp only [BlowupData.E', mem_preimage, mem_inter_iff, hEF]
      rw [← D.T_preimage_ball k 1, one_mul, mem_preimage]
  have hτ_nn : 0 ≤ D.τ k := add_nonneg (betaK_nonneg hN hrk (D.hxs k)) (norm_nonneg _)
  have hslab : ∀ y ∈ D.E' k, |lastCoord hN (D.Q y)| ≤ D.τ k := by
    intro y hy
    rw [D.lastCoord_Q_eq_inner y]
    have hyB : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hE'_cl.1 hy
    have h1 : |inner ℝ (D.T k y - D.xs k) (D.νs k)| ≤ betaK (D.Ms k).K (D.xs k) (D.rs k) * D.rs k :=
      (D.hEs_ν k).2.2.2.1 (D.T k y) hy
    have h2 : |inner ℝ y (D.νs k)| ≤ betaK (D.Ms k).K (D.xs k) (D.rs k) := by
      dsimp only [BlowupData.T] at h1
      rw [add_sub_cancel_left, real_inner_smul_left, abs_mul, abs_of_pos hrk] at h1
      nlinarith
    have h3 : |inner ℝ y (D.ν₀ - D.νs k)| ≤ ‖D.νs k - D.ν₀‖ := by
      calc |inner ℝ y (D.ν₀ - D.νs k)| ≤ ‖y‖ * ‖D.ν₀ - D.νs k‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖D.ν₀ - D.νs k‖ := mul_le_mul_of_nonneg_right (le_of_lt hyB) (norm_nonneg _)
        _ = ‖D.νs k - D.ν₀‖ := by rw [one_mul, norm_sub_rev]
    have htri : |inner ℝ y D.ν₀| ≤ |inner ℝ y (D.νs k)| + |inner ℝ y (D.ν₀ - D.νs k)| := by
      have : inner ℝ y D.ν₀ = inner ℝ y (D.νs k) + inner ℝ y (D.ν₀ - D.νs k) := by
        rw [inner_sub_right]; ring
      rw [this]; exact abs_add_le _ _
    dsimp only [BlowupData.τ]; linarith
  -- Pullback InW12Loc and energy formula
  have hLD := inLD_ball_of_minSepExt hN ext (D.Ms k) hrk (D.hBs k) (D.hhs k) (D.hEs k)
  have hBE_open : IsOpen (Metric.ball (D.xs k) (D.rs k) \ D.Es k) :=
    isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl
  have hpre_eq : (fun y => D.xs k + D.rs k • y) ⁻¹' (Metric.ball (D.xs k) (D.rs k) \ D.Es k) = Metric.ball 0 1 \ D.E' k := by
    ext y; simp only [BlowupData.E', BlowupData.T, mem_preimage, Set.mem_sdiff]
    rw [← D.T_preimage_ball k 1, one_mul, mem_preimage]; rfl
  have hpull := inW12Loc_affine_pullback hBE_open hLD.1.1 (D.xs k) hrk (Real.sqrt (D.ωs k * D.rs k))⁻¹
  rw [hpre_eq] at hpull
  -- Integral scaling on any measurable S ⊆ B_1 \ E' k
  have hint_scale : ∀ S : Set (Euc N), MeasurableSet S → S ⊆ Metric.ball 0 1 \ D.E' k →
      IntegrableOn (fun y => frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) S volume ∧
      (∫ y in S, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) =
        (D.ωs k * (D.rs k) ^ (N - 1))⁻¹ *
          ∫ x in D.T k '' S, frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x) := by
    intro S hS hSsub
    set c := (Real.sqrt (D.ωs k * D.rs k))⁻¹
    have hc_sq : (c * D.rs k) ^ 2 * ((D.rs k) ^ N)⁻¹ = (D.ωs k * (D.rs k) ^ (N - 1))⁻¹ := by
      dsimp only [c]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      have hpowN : (D.rs k) ^ N = D.rs k * (D.rs k) ^ (N - 1) := by
        cases N with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      rw [hpowN]; field_simp [ne_of_gt hrk, ne_of_gt hωk]
    have hTS_sub : D.T k '' S ⊆ Metric.ball (D.xs k) (D.rs k) \ D.Es k := by
      rintro _ ⟨y, hy, rfl⟩; exact (Set.ext_iff.mp hpre_eq y).mpr (hSsub hy)
    have hchg := setIntegral_affine_dilation (D.xs k) hrk hS
      (fun x => frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x))
    have hae_S : ∀ᵐ y ∂(volume.restrict S),
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y) =
        (c * D.rs k) ^ 2 * frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.T k y)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSsub hpull.2] with y hy
      change frobNormSq (symGrad (fun z => c • (D.Ms k).u (D.xs k + D.rs k • z)) (Metric.ball 0 1 \ D.E' k) y) = _
      rw [hy, frobNormSq_smul]; rfl
    have hint_pull : IntegrableOn (fun y => frobNormSq (symGrad (D.Ms k).u
        (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.T k y))) S volume := by
      have h1 := hLD.1.2.mono_set hTS_sub
      let L : Euc N →L[ℝ] Euc N := D.rs k • ContinuousLinearMap.id ℝ (Euc N)
      have hL : ∀ y : Euc N, L y = D.rs k • y := fun _ => rfl
      have hdet : |L.det| = (D.rs k) ^ N := by
        change |LinearMap.det (D.rs k • (LinearMap.id : Euc N →ₗ[ℝ] Euc N))| = _
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, abs_of_pos (pow_pos hrk N)]
      have himg : D.T k '' S = (fun w => D.xs k + w) '' (L '' S) := by
        ext x; simp only [BlowupData.T, mem_image, hL]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨D.rs k • y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      rw [himg] at h1
      have h2 : IntegrableOn (fun w => frobNormSq (symGrad (D.Ms k).u
          (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.xs k + w))) (L '' S) volume := by
        have hmp := (measurePreserving_add_left volume (D.xs k)).integrableOn_comp_preimage
          (Homeomorph.addLeft (D.xs k)).measurableEmbedding (s := (fun w => D.xs k + w) '' (L '' S))
          (f := fun x => frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x))
        rw [Set.preimage_image_eq _ (add_right_injective (D.xs k))] at hmp
        exact hmp.mpr h1
      have h3 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS
        (fun y _ => L.hasFDerivAt.hasFDerivWithinAt)
        (fun y _ z _ hyz => smul_right_injective (Euc N) (ne_of_gt hrk) (by simpa [hL] using hyz))
        (g := fun w => frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.xs k + w)))).mp h2
      simp only [hdet, smul_eq_mul, hL] at h3
      have h3sc : IntegrableOn (fun y => ((D.rs k) ^ N)⁻¹ * ((D.rs k) ^ N * frobNormSq (symGrad (D.Ms k).u
          (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.xs k + D.rs k • y)))) S volume := h3.const_mul ((D.rs k) ^ N)⁻¹
      exact h3sc.congr_fun
        (fun y _ => by dsimp only [BlowupData.T]; field_simp [ne_of_gt (pow_pos hrk N)]) hS
    have hpull_sc : IntegrableOn (fun y => (c * D.rs k) ^ 2 * frobNormSq (symGrad (D.Ms k).u
        (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.T k y))) S volume := hint_pull.const_mul ((c * D.rs k) ^ 2)
    refine ⟨hpull_sc.congr_fun_ae (hae_S.mono fun _ h => h.symm), ?_⟩
    rw [integral_congr_ae hae_S, integral_const_mul]
    have h4 : (∫ y in S, frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.T k y))) =
        ((D.rs k) ^ N)⁻¹ * ∫ x in D.T k '' S, frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x) := by
      change _ = ((D.rs k) ^ N)⁻¹ * ∫ x in (fun y => D.xs k + D.rs k • y) '' S, _
      rw [hchg, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos hrk N)), one_mul]; rfl
    rw [h4, ← mul_assoc, hc_sq]
  have hBE'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.E' k) :=
    isOpen_sdiff_relClosed Metric.isOpen_ball hE'_cl
  have h1_all := hint_scale (Metric.ball 0 1 \ D.E' k) hBE'_open.measurableSet subset_rfl
  have himg_1 : D.T k '' (Metric.ball 0 1 \ D.E' k) = Metric.ball (D.xs k) (D.rs k) \ D.Es k := by
    rw [← hpre_eq]; ext x; simp only [BlowupData.T, mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨D.Tinv k x, by
      have hinv : D.xs k + D.rs k • D.Tinv k x = x := by
        dsimp only [BlowupData.Tinv]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
      rwa [hinv], by
      dsimp only [BlowupData.Tinv]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]⟩⟩
  have hnorm1 : (∫ y in Metric.ball 0 1 \ D.E' k,
      frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) = 1 := by
    rw [h1_all.2, himg_1, hLD.2]
    have hω_eq : (∫ x in Metric.ball (D.xs k) (D.rs k) \ (D.Ms k).K,
        frobNormSq (symGrad (D.Ms k).u (D.Ωs k \ (D.Ms k).K) x)) = D.ωs k * (D.rs k) ^ (N - 1) := by
      have h0 := D.hωs_eq k; unfold omegaU at h0; rw [zpow_one_sub_eq_inv_pow hN] at h0
      rw [h0]; field_simp [ne_of_gt (pow_pos hrk (N - 1))]
    rw [hω_eq, inv_mul_cancel₀ (ne_of_gt (mul_pos hωk (pow_pos hrk (N - 1))))]
  refine ⟨hE'_cl, hτ_nn, hslab, ⟨hpull.1, h1_all.1⟩, hnorm1, fun r hr_pos hr_le => ?_⟩
  have hBr_meas : MeasurableSet (Metric.ball (0 : Euc N) r \ D.E' k) :=
    Metric.isOpen_ball.measurableSet.diff (by
      obtain ⟨_, FE, hFE_cl, hEF⟩ := hE'_cl
      rw [hEF]; exact hFE_cl.measurableSet.inter Metric.isOpen_ball.measurableSet)
  have hBr_sub : Metric.ball (0 : Euc N) r \ D.E' k ⊆ Metric.ball 0 1 \ D.E' k :=
    Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr_le)
  have hr_all := hint_scale (Metric.ball 0 r \ D.E' k) hBr_meas hBr_sub
  have himg_r : D.T k '' (Metric.ball 0 r \ D.E' k) = Metric.ball (D.xs k) (r * D.rs k) \ D.Es k := by
    ext x; simp only [mem_image, Set.mem_sdiff, BlowupData.E', mem_preimage]
    constructor
    · rintro ⟨y, ⟨hyB, hyE⟩, rfl⟩
      exact ⟨(D.T_image_ball k r) ▸ ⟨y, hyB, rfl⟩, hyE⟩
    · rintro ⟨hxB, hxE⟩
      obtain ⟨y, hyB, hxy⟩ := (D.T_image_ball k r).symm ▸ hxB
      exact ⟨y, ⟨hyB, hxy.symm ▸ hxE⟩, hxy⟩
  rw [hr_all.2, himg_r]
  -- Replace symGrad on B(xs k, rs k) \ Es k by symGrad on Ωs k \ Ms.K, and set B_r \ Es k =ᵐ B_r \ Ms.K
  have hsub_r : Metric.ball (D.xs k) (r * D.rs k) \ D.Es k ⊆ Metric.ball (D.xs k) (D.rs k) \ D.Es k :=
    Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by nlinarith))
  have hsub_Ω : Metric.ball (D.xs k) (D.rs k) \ D.Es k ⊆ D.Ωs k \ (D.Ms k).K := fun x ⟨hxB, hxE⟩ =>
    ⟨D.hBs k hxB, fun hxK => hxE ((D.hEs_ν k).2.2.1 ⟨hxK, hxB⟩)⟩
  have hwg_eq := weakGrad_eq_ae_on_open hBE_open subset_rfl hsub_Ω hLD.1.1 (D.Ms k).hu_w12 (ae_of_all _ fun _ => rfl)
  have hvol_diff : volume ((Metric.ball (D.xs k) (r * D.rs k) \ (D.Ms k).K) \
      (Metric.ball (D.xs k) (r * D.rs k) \ D.Es k)) = 0 := by
    have hsub : (Metric.ball (D.xs k) (r * D.rs k) \ (D.Ms k).K) \
        (Metric.ball (D.xs k) (r * D.rs k) \ D.Es k) ⊆ D.Es k \ (D.Ms k).K := fun x ⟨⟨hxB, hxK⟩, hnot⟩ =>
      ⟨by by_contra hxnotE; exact hnot ⟨hxB, hxnotE⟩, hxK⟩
    exact measure_mono_null hsub (volume_eq_zero_of_hausdorff_lt_top hN (D.hEs_ν k).2.2.2.2.2)
  have hsub_BK : Metric.ball (D.xs k) (r * D.rs k) \ D.Es k ⊆ Metric.ball (D.xs k) (r * D.rs k) \ (D.Ms k).K :=
    fun x ⟨hxB, hxE⟩ => ⟨hxB, fun hxK => hxE ((D.hEs_ν k).2.2.1 ⟨hxK, Metric.ball_subset_ball (by nlinarith) hxB⟩)⟩
  have hset_ae : (Metric.ball (D.xs k) (r * D.rs k) \ D.Es k : Set (Euc N)) =ᵐ[volume]
      Metric.ball (D.xs k) (r * D.rs k) \ (D.Ms k).K := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub_BK ▸ subset_rfl) measure_empty, hvol_diff⟩
  have hint_eq : (∫ x in Metric.ball (D.xs k) (r * D.rs k) \ D.Es k,
      frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x)) =
      ∫ x in Metric.ball (D.xs k) (r * D.rs k) \ (D.Ms k).K,
        frobNormSq (symGrad (D.Ms k).u (D.Ωs k \ (D.Ms k).K) x) := by
    calc (∫ x in Metric.ball (D.xs k) (r * D.rs k) \ D.Es k,
          frobNormSq (symGrad (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x))
        = ∫ x in Metric.ball (D.xs k) (r * D.rs k) \ D.Es k,
            frobNormSq (symGrad (D.Ms k).u (D.Ωs k \ (D.Ms k).K) x) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_r hwg_eq] with x hx
          unfold symGrad; rw [hx]
      _ = ∫ x in Metric.ball (D.xs k) (r * D.rs k) \ (D.Ms k).K,
            frobNormSq (symGrad (D.Ms k).u (D.Ωs k \ (D.Ms k).K) x) := setIntegral_congr_set hset_ae
  rw [hint_eq]
  unfold omegaU; rw [zpow_one_sub_eq_inv_pow hN, mul_pow]
  field_simp [ne_of_gt hr_pos, ne_of_gt hrk, ne_of_gt hωk]

/-- Rescaled competitor transfer with unchanged crack `G' = D.E' k` (for Steps 1 and 2a of Prop 8.4). -/
private lemma BlowupData.transfer_same_crack {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ)
    (hβ_half : betaK (D.Ms k).K (D.xs k) (D.rs k) ≤ 1 / 2)
    (v' : Euc N → Euc N) (hv'_ld : InLD v' (Metric.ball 0 1 \ D.E' k))
    (hv'_eq : ∀ᵐ y ∂(volume.restrict (Metric.ball 0 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10)))),
      v' y = D.u' k y) :
    (∫ y in Metric.ball 0 1 \ D.E' k,
      elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) y) ≤
    (∫ y in Metric.ball 0 1 \ D.E' k,
      elasticDensity CE v' (Metric.ball 0 1 \ D.E' k) y) +
    (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k := by
  have hrk : 0 < D.rs k := D.hrs k
  have hωk : 0 < D.ωs k := D.hωs_pos k
  have hprops := D.rescaled_props k
  have hE_cl := (D.hEs_ν k).1
  have hK_fin : hausdorffEuc (N - 1) ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) < ⊤ :=
    lt_of_le_of_lt (ext.ahlfors_regularity (D.Ms k) (D.xs k) (D.rs k) hrk (D.hBs k) (D.hhs k)).2.1
      ENNReal.ofReal_lt_top
  have hE_fin : hausdorffEuc (N - 1) (D.Es k ∩ Metric.ball (D.xs k) (D.rs k)) < ⊤ := by
    have hsub : D.Es k ∩ Metric.ball (D.xs k) (D.rs k) ⊆
        ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) ∪ (D.Es k \ (D.Ms k).K) := fun x ⟨hxE, hxB⟩ => by
      by_cases hxK : x ∈ (D.Ms k).K; exact Or.inl ⟨hxK, hxB⟩; exact Or.inr ⟨hxE, hxK⟩
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hK_fin, (D.hEs_ν k).2.2.2.2.2⟩)
  -- Push v' back to v(x) = √(ω_k r_k) • v'(Tinv k x) on B(xs k, rs k) \ Es k
  set sc := Real.sqrt (D.ωs k * D.rs k)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (mul_pos hωk hrk)
  let v : Euc N → Euc N := fun x => sc • v' (D.Tinv k x)
  have hBE'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.E' k) :=
    isOpen_sdiff_relClosed Metric.isOpen_ball hprops.1
  have hBE_open : IsOpen (Metric.ball (D.xs k) (D.rs k) \ D.Es k) :=
    isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl
  -- Notice Tinv k x = (- (rs k)⁻¹ • xs k) + (rs k)⁻¹ • x!
  have hTinv_eq : D.Tinv k = fun x => (-(D.rs k)⁻¹ • D.xs k) + (D.rs k)⁻¹ • x := by
    ext x; dsimp only [BlowupData.Tinv]; rw [smul_sub, sub_eq_add_neg, neg_smul, add_comm]
  have hpre_inv : (fun x => (-(D.rs k)⁻¹ • D.xs k) + (D.rs k)⁻¹ • x) ⁻¹' (Metric.ball 0 1 \ D.E' k) =
      Metric.ball (D.xs k) (D.rs k) \ D.Es k := by
    rw [← hTinv_eq]; ext x; simp only [mem_preimage, Set.mem_sdiff, BlowupData.E']
    have hinv : D.T k (D.Tinv k x) = x := by
      dsimp only [BlowupData.T, BlowupData.Tinv]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
    have hB : D.Tinv k x ∈ Metric.ball (0 : Euc N) 1 ↔ x ∈ Metric.ball (D.xs k) (D.rs k) := by
      rw [← D.T_preimage_ball k 1, one_mul, mem_preimage, hinv]
    rw [hinv, hB]
  have hv_pull := inW12Loc_affine_pullback hBE'_open hv'_ld.1 (-(D.rs k)⁻¹ • D.xs k) (inv_pos.mpr hrk) sc
  rw [hpre_inv] at hv_pull
  have hv_eq_fn : (fun x => sc • v' ((-(D.rs k)⁻¹ • D.xs k) + (D.rs k)⁻¹ • x)) = v := by
    ext x; dsimp only [v]; rw [hTinv_eq]
  rw [hv_eq_fn] at hv_pull
  -- Check v = (D.Ms k).u a.e. outside B(xs k, 9 * rs k / 10)
  have hv_eq_out : ∀ᵐ x ∂(volume.restrict (Metric.ball (D.xs k) (D.rs k) \ (D.Es k ∪ Metric.ball (D.xs k) (9 * D.rs k / 10)))),
      v x = (D.Ms k).u x := by
    let Sout := Metric.ball (D.xs k) (D.rs k) \ (D.Es k ∪ Metric.ball (D.xs k) (9 * D.rs k / 10))
    let Sout' := Metric.ball (0 : Euc N) 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10))
    have hpre_out : D.Tinv k ⁻¹' Sout' = Sout := by
      ext x; simp only [Sout, Sout', mem_preimage, Set.mem_sdiff, mem_union, BlowupData.E']
      have hinv : D.T k (D.Tinv k x) = x := by
        dsimp only [BlowupData.T, BlowupData.Tinv]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
      have hB1 : D.Tinv k x ∈ Metric.ball (0 : Euc N) 1 ↔ x ∈ Metric.ball (D.xs k) (D.rs k) := by
        rw [← D.T_preimage_ball k 1, one_mul, mem_preimage, hinv]
      have hB9 : D.Tinv k x ∈ Metric.ball (0 : Euc N) (9 / 10) ↔ x ∈ Metric.ball (D.xs k) (9 * D.rs k / 10) := by
        rw [← D.T_preimage_ball k (9 / 10), mem_preimage, hinv]
        have : 9 / 10 * D.rs k = 9 * D.rs k / 10 := by ring
        rw [this]
      rw [hinv, hB1, hB9]
    have hSout_meas : MeasurableSet Sout :=
      (hBE_open.measurableSet.diff measurableSet_ball).congr (by ext x; simp [Sout, Set.mem_sdiff]; tauto)
    have hqmp : QuasiMeasurePreserving (D.Tinv k) (volume.restrict Sout) (volume.restrict Sout') := by
      have hmp : QuasiMeasurePreserving (D.Tinv k) volume volume := by
        rw [hTinv_eq]; exact qmp_affine (-(D.rs k)⁻¹ • D.xs k) (inv_ne_zero (ne_of_gt hrk))
      exact qmp_restrict hmp hSout_meas (fun x hx => (Set.ext_iff.mp hpre_out x).mpr hx)
    filter_upwards [hqmp.ae hv'_eq] with x hx
    dsimp only [v]
    rw [hx]; dsimp only [BlowupData.u']
    have hinv : D.T k (D.Tinv k x) = x := by
      dsimp only [BlowupData.T, BlowupData.Tinv]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
    rw [hinv, smul_smul, mul_inv_cancel₀ (ne_of_gt hsc_pos), one_smul]
  -- Integrability of |e(v)|^2 on B(xs k, rs k) \ Es k
  have hv_int : IntegrableOn (fun x => frobNormSq (symGrad v (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x))
      (Metric.ball (D.xs k) (D.rs k) \ D.Es k) volume := by
    have hae : ∀ᵐ x ∂(volume.restrict (Metric.ball (D.xs k) (D.rs k) \ D.Es k)),
        frobNormSq (symGrad v (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x) =
        (sc * (D.rs k)⁻¹) ^ 2 * frobNormSq (symGrad v' (Metric.ball 0 1 \ D.E' k) (D.Tinv k x)) := by
      filter_upwards [hv_pull.2] with x hx
      rw [hx, frobNormSq_smul, hTinv_eq]
    have h1 : IntegrableOn (fun x => frobNormSq (symGrad v' (Metric.ball 0 1 \ D.E' k) (D.Tinv k x)))
        (Metric.ball (D.xs k) (D.rs k) \ D.Es k) volume := by
      have himg : Metric.ball (D.xs k) (D.rs k) \ D.Es k = D.T k '' (Metric.ball 0 1 \ D.E' k) := by
        ext x; simp only [mem_image, Set.mem_sdiff, BlowupData.E', mem_preimage]
        constructor
        · rintro ⟨hxB, hxE⟩
          refine ⟨D.Tinv k x, ⟨?_, ?_⟩, ?_⟩
          · rw [← D.T_preimage_ball k 1, one_mul, mem_preimage]
            dsimp only [BlowupData.T, BlowupData.Tinv]
            rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
          · dsimp only [BlowupData.T, BlowupData.Tinv]
            rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
          · dsimp only [BlowupData.T, BlowupData.Tinv]
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
        · rintro ⟨y, ⟨hyB, hyE⟩, rfl⟩
          have h1 : D.T k y ∈ Metric.ball (D.xs k) (1 * D.rs k) := (Set.ext_iff.mp (D.T_preimage_ball k 1) y).mpr hyB
          rw [one_mul] at h1; exact ⟨h1, hyE⟩
      rw [himg]
      let L : Euc N →L[ℝ] Euc N := D.rs k • ContinuousLinearMap.id ℝ (Euc N)
      have hL : ∀ y : Euc N, L y = D.rs k • y := fun _ => rfl
      have hdet : |L.det| = (D.rs k) ^ N := by
        change |LinearMap.det (D.rs k • (LinearMap.id : Euc N →ₗ[ℝ] Euc N))| = _
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, abs_of_pos (pow_pos hrk N)]
      have himg2 : D.T k '' (Metric.ball 0 1 \ D.E' k) = (fun w => D.xs k + w) '' (L '' (Metric.ball 0 1 \ D.E' k)) := by
        ext x; simp only [BlowupData.T, mem_image, hL]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨D.rs k • y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      rw [himg2]
      refine ((measurePreserving_add_left volume (D.xs k)).integrableOn_comp_preimage
        (Homeomorph.addLeft (D.xs k)).measurableEmbedding).mp ?_
      rw [Set.preimage_image_eq _ (add_right_injective (D.xs k))]
      refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hBE'_open.measurableSet
        (fun y _ => L.hasFDerivAt.hasFDerivWithinAt)
        (fun y _ z _ hyz => smul_right_injective (Euc N) (ne_of_gt hrk) (by simpa [hL] using hyz))
        (g := (fun x => frobNormSq (symGrad v' (Metric.ball 0 1 \ D.E' k) (D.Tinv k x))) ∘ fun x => D.xs k + x)).mpr ?_
      simp only [hdet, smul_eq_mul, hL]
      have hscaled : IntegrableOn (fun y => (D.rs k) ^ N * frobNormSq (symGrad v' (Metric.ball 0 1 \ D.E' k) y))
          (Metric.ball 0 1 \ D.E' k) volume := hv'_ld.2.const_mul ((D.rs k) ^ N)
      refine hscaled.congr_fun (fun y _ => ?_) hBE'_open.measurableSet
      have hinv : D.Tinv k (D.xs k + D.rs k • y) = y := by
        dsimp only [BlowupData.Tinv]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hrk), one_smul]
      rw [Function.comp_apply, hinv]
    have h1sc : IntegrableOn (fun x => (sc * (D.rs k)⁻¹) ^ 2 * frobNormSq (symGrad v' (Metric.ball 0 1 \ D.E' k) (D.Tinv k x)))
        (Metric.ball (D.xs k) (D.rs k) \ D.Es k) volume := h1.const_mul ((sc * (D.rs k)⁻¹) ^ 2)
    exact h1sc.congr_fun_ae (hae.mono fun _ h => h.symm)
  -- Apply Lemma 7.4 to (v, D.Es k) on B(xs k, rs k)!
  have htrans := lemma_7_4_comp_transfer hN ext (D.Ms k) hrk (D.hxs k) (D.hBs k) hβ_half hK_fin (D.hEs k)
    v (D.Es k) hE_cl hv_pull.1 hv_eq_out rfl hv_int hE_fin
  -- Cancel the identical Hausdorff measure terms and change variables to B_1 \ D.E' k!
  have hscale_factor : (sc * (D.rs k)⁻¹) ^ 2 * (D.rs k) ^ N = D.ωs k * (D.rs k) ^ (N - 1) := by
    dsimp only [sc]
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hpowN : (D.rs k) ^ N = D.rs k * (D.rs k) ^ (N - 1) := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [hpowN]; field_simp [ne_of_gt hrk]
  have himg_all : (fun y => D.xs k + D.rs k • y) '' (Metric.ball 0 1 \ D.E' k) = Metric.ball (D.xs k) (D.rs k) \ D.Es k := by
    ext x; simp only [mem_image, Set.mem_sdiff, BlowupData.E', mem_preimage]
    constructor
    · rintro ⟨y, ⟨hyB, hyE⟩, rfl⟩
      have h1 : D.T k y ∈ Metric.ball (D.xs k) (1 * D.rs k) := (Set.ext_iff.mp (D.T_preimage_ball k 1) y).mpr hyB
      rw [one_mul] at h1; exact ⟨h1, hyE⟩
    · rintro ⟨hxB, hxE⟩
      refine ⟨D.Tinv k x, ⟨?_, ?_⟩, ?_⟩
      · rw [← D.T_preimage_ball k 1, one_mul, mem_preimage]
        dsimp only [BlowupData.T, BlowupData.Tinv]
        rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
      · dsimp only [BlowupData.T, BlowupData.Tinv]
        rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
      · dsimp only [BlowupData.Tinv]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
  have hrhs_eq : (∫ x in Metric.ball (D.xs k) (D.rs k) \ D.Es k,
      elasticDensity CE v (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x) =
      D.ωs k * (D.rs k) ^ (N - 1) * ∫ y in Metric.ball 0 1 \ D.E' k,
        elasticDensity CE v' (Metric.ball 0 1 \ D.E' k) y := by
    have h1 : (∫ x in Metric.ball (D.xs k) (D.rs k) \ D.Es k,
        elasticDensity CE v (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x) =
        ∫ x in Metric.ball (D.xs k) (D.rs k) \ D.Es k,
          (sc * (D.rs k)⁻¹) ^ 2 * elasticDensity CE v' (Metric.ball 0 1 \ D.E' k) (D.Tinv k x) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_pull.2] with x hx
      unfold elasticDensity; rw [hx, hTinv_eq, map_smul, frobInner_smul_left, frobInner_smul_right]; ring
    rw [h1, ← himg_all, setIntegral_affine_dilation (D.xs k) hrk hBE'_open.measurableSet,
        integral_const_mul, ← mul_assoc, mul_comm ((D.rs k) ^ N), hscale_factor]
    congr 1
    refine setIntegral_congr_fun hBE'_open.measurableSet fun y _ => ?_
    have hinv : D.Tinv k (D.xs k + D.rs k • y) = y := by
      dsimp only [BlowupData.Tinv]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hrk), one_smul]
    rw [hinv]
  have hlhs_eq : (∫ x in Metric.ball (D.xs k) (D.rs k) \ D.Es k,
      elasticDensity CE (D.Ms k).u (D.Ωs k \ (D.Ms k).K) x) =
      D.ωs k * (D.rs k) ^ (N - 1) * ∫ y in Metric.ball 0 1 \ D.E' k,
        elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) y := by
    have hLD := inLD_ball_of_minSepExt hN ext (D.Ms k) hrk (D.hBs k) (D.hhs k) (D.hEs k)
    have hsub_Ω : Metric.ball (D.xs k) (D.rs k) \ D.Es k ⊆ D.Ωs k \ (D.Ms k).K := fun x ⟨hxB, hxE⟩ =>
      ⟨D.hBs k hxB, fun hxK => hxE ((D.hEs_ν k).2.2.1 ⟨hxK, hxB⟩)⟩
    have hwg_eq := weakGrad_eq_ae_on_open hBE_open subset_rfl hsub_Ω hLD.1.1 (D.Ms k).hu_w12 (ae_of_all _ fun _ => rfl)
    have h1 : (∫ x in Metric.ball (D.xs k) (D.rs k) \ D.Es k,
        elasticDensity CE (D.Ms k).u (D.Ωs k \ (D.Ms k).K) x) =
        ∫ x in Metric.ball (D.xs k) (D.rs k) \ D.Es k,
          elasticDensity CE (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x := by
      refine integral_congr_ae ?_
      filter_upwards [hwg_eq] with x hx; unfold elasticDensity symGrad; rw [hx]
    have hchg := setIntegral_affine_dilation (D.xs k) hrk hBE'_open.measurableSet
      (fun x => elasticDensity CE (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) x)
    rw [himg_all] at hchg
    rw [h1, hchg]
    have hpre_eq : (fun y => D.xs k + D.rs k • y) ⁻¹' (Metric.ball (D.xs k) (D.rs k) \ D.Es k) = Metric.ball 0 1 \ D.E' k := by
      ext y; simp only [BlowupData.E', BlowupData.T, mem_preimage, Set.mem_sdiff]
      rw [← D.T_preimage_ball k 1, one_mul, mem_preimage]; rfl
    have hpull := inW12Loc_affine_pullback hBE_open hLD.1.1 (D.xs k) hrk sc⁻¹
    rw [hpre_eq] at hpull
    have h2 : (∫ y in Metric.ball 0 1 \ D.E' k,
        elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) y) =
        (sc⁻¹ * D.rs k) ^ 2 * ∫ y in Metric.ball 0 1 \ D.E' k,
          elasticDensity CE (D.Ms k).u (Metric.ball (D.xs k) (D.rs k) \ D.Es k) (D.xs k + D.rs k • y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hpull.2] with y hy
      change elasticDensity CE (fun z => sc⁻¹ • (D.Ms k).u (D.xs k + D.rs k • z)) (Metric.ball 0 1 \ D.E' k) y = _
      unfold elasticDensity
      rw [hy, map_smul, frobInner_smul_left, frobInner_smul_right]; ring
    rw [h2, ← mul_assoc]
    congr 1
    dsimp only [sc]
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hpowN : (D.rs k) ^ N = D.rs k * (D.rs k) ^ (N - 1) := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [hpowN]; field_simp [ne_of_gt hrk, ne_of_gt hωk]
  rw [hlhs_eq, hrhs_eq] at htrans
  have hden_pos : 0 < D.ωs k * (D.rs k) ^ (N - 1) := mul_pos hωk (pow_pos hrk (N - 1))
  have h1 : D.ωs k * (D.rs k) ^ (N - 1) *
      (∫ y in Metric.ball 0 1 \ D.E' k, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) y) ≤
      D.ωs k * (D.rs k) ^ (N - 1) *
      ((∫ y in Metric.ball 0 1 \ D.E' k, elasticDensity CE v' (Metric.ball 0 1 \ D.E' k) y) +
        (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k) := by
    have hsimp : D.ωs k * (D.rs k) ^ (N - 1) *
        ((etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k) =
        etaK (D.Ms k).K (D.xs k) (D.rs k) * (D.rs k) ^ (N - 1) + (D.hs k).val (D.rs k) * (D.rs k) ^ (N - 1) := by
      field_simp [ne_of_gt hωk]
    linarith
  exact le_of_mul_le_mul_left h1 hden_pos

private def BlowupData.subseq {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : BlowupData hN ext where
  Ωs := fun k => D.Ωs (φ k)
  hs := fun k => D.hs (φ k)
  Ms := fun k => D.Ms (φ k)
  xs := fun k => D.xs (φ k)
  rs := fun k => D.rs (φ k)
  Es := fun k => D.Es (φ k)
  νs := fun k => D.νs (φ k)
  ωs := fun k => D.ωs (φ k)
  hrs := fun k => D.hrs (φ k)
  hxs := fun k => D.hxs (φ k)
  hBs := fun k => D.hBs (φ k)
  hhs := fun k => D.hhs (φ k)
  hEs := fun k => D.hEs (φ k)
  hνs_opt := fun k => D.hνs_opt (φ k)
  hEs_ν := fun k => D.hEs_ν (φ k)
  hωs_pos := fun k => D.hωs_pos (φ k)
  hωs_eq := fun k => D.hωs_eq (φ k)
  hβ_tend := D.hβ_tend.comp hφ.tendsto_atTop
  hη_tend := D.hη_tend.comp hφ.tendsto_atTop
  herr_tend := D.herr_tend.comp hφ.tendsto_atTop
  Q := D.Q
  ν₀ := D.ν₀
  hν₀_sph := D.hν₀_sph
  hQν₀ := D.hQν₀
  hν_tend := D.hν_tend.comp hφ.tendsto_atTop

private lemma BlowupData.τ_tendsto_zero {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) :
    Tendsto D.τ atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ‖D.νs k - D.ν₀‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp D.hν_tend
  unfold BlowupData.τ
  simpa [add_zero] using D.hβ_tend.add h1

private lemma BlowupData.eta_h_div_ω_tendsto_zero {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) :
    Tendsto (fun k => (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun k => div_nonneg (add_nonneg (etaK_nonneg (D.hrs k)) ((D.hs k).nonneg (D.rs k) (D.hrs k)))
    (le_of_lt (D.hωs_pos k))) (fun k => ?_) D.herr_tend
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (D.hωs_pos k))
  have h1 : 0 ≤ betaK (D.Ms k).K (D.xs k) (D.rs k) *
      badMass (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) :=
    mul_nonneg (betaK_nonneg hN (D.hrs k) (D.hxs k)) (badMass_nonneg (D.hrs k))
  linarith

private lemma aesm_symGrad {N : ℕ} {w : Euc N → Euc N} {O : Set (Euc N)} (hw : InW12Loc w O) :
    ∀ i j : Fin N, AEStronglyMeasurable (fun x => symGrad w O x i j) (volume.restrict O) := fun i j => by
  have hG : LocallyIntegrableOn (fun x => weakGrad w O x i j) O volume := by
    unfold weakGrad; simp only [hw, ↓reduceDIte]; exact (Classical.choose_spec hw).1.2.1 i j
  have hG' : LocallyIntegrableOn (fun x => weakGrad w O x j i) O volume := by
    unfold weakGrad; simp only [hw, ↓reduceDIte]; exact (Classical.choose_spec hw).1.2.1 j i
  have heq : (fun x => symGrad w O x i j) = fun x => (1 / 2 : ℝ) * (weakGrad w O x i j + weakGrad w O x j i) := by
    ext x; simp [symGrad, symPart, smul_eq_mul]
  rw [heq]; exact (hG.aestronglyMeasurable.add hG'.aestronglyMeasurable).const_mul (1 / 2)

private lemma aesm_frobInner_CE {N : ℕ} (CE : ElasticityTensor N) {μ : Measure (Euc N)}
    {A B : Euc N → Mat N}
    (hA : ∀ i j : Fin N, AEStronglyMeasurable (fun x => A x i j) μ)
    (hB : ∀ i j : Fin N, AEStronglyMeasurable (fun x => B x i j) μ) :
    AEStronglyMeasurable (fun x => frobInner (CE.toLinearMap (A x)) (B x)) μ := by
  have hmat : ∀ M : Mat N, M = ∑ k : Fin N, ∑ l : Fin N, M k l • Matrix.single k l (1 : ℝ) := fun M => by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun k _ hki => Finset.sum_eq_zero fun l _ => by simp [hki]) (by simp),
        Finset.sum_eq_single j (fun l _ hlj => by simp [hlj]) (by simp)]
    simp
  have heq : (fun x => frobInner (CE.toLinearMap (A x)) (B x)) =
      fun x => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (CE.toLinearMap (Matrix.single k l (1 : ℝ)) i j) * (A x k l * B x i j) := by
    ext x
    unfold frobInner
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hmat (A x)]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      ((hA k l).mul (hB i j)).const_mul _

set_option maxHeartbeats 2000000 in
/-- **Proposition 8.4, Step 1**: The blow-up limit `u_lim` solves the weak traction-free linear
elasticity system `∫_{B_1 \ P_0} CE e(u_lim) : e(φ) = 0`. -/
private lemma energy_decay_step1_euler_lagrange {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext)
    (u_lim : Euc N → Euc N) (hu_lim : InLD u_lim (Metric.ball 0 1 \ D.P0))
    (hweak : ∀ φ_test : Euc N → Euc N, InW12Loc φ_test (Metric.ball 0 1 \ D.P0) →
      (∀ x, x ∉ Metric.ball 0 (9 / 10) → φ_test x = 0) →
      IntegrableOn (fun x => frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x))
        (Metric.ball 0 1 \ D.P0) volume →
      ∀ φ_n : ℕ → Euc N → Euc N,
        (∀ k, InLD (φ_n k) (Metric.ball 0 1 \ D.E' k)) →
        Tendsto (fun k => ∫ x in Metric.ball 0 1 \ (D.P0 ∪ D.E' k),
          frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x -
                      symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) atTop (𝓝 0) →
        Tendsto (fun k => ∫ x in Metric.ball 0 1 \ D.E' k,
          frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))
            (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x))
          atTop (𝓝 (∫ x in Metric.ball 0 1 \ D.P0,
            frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
              (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)))) :
    ∀ φ_test : Euc N → Euc N, InW12Loc φ_test (Metric.ball 0 1 \ D.P0) →
      (∀ x, x ∉ Metric.ball 0 (9 / 10) → φ_test x = 0) →
      IntegrableOn (fun x => frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x))
        (Metric.ball 0 1 \ D.P0) volume →
      (∫ x in Metric.ball 0 1 \ D.P0,
        frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) = 0 := by
  intro φ_test hφ_w12 hφ_supp hφ_int
  have hν₀_norm : ‖D.ν₀‖ = 1 := by simpa [Metric.mem_sphere] using D.hν₀_sph
  have hlast_cont : Continuous (fun x : Euc N => lastCoord hN (D.Q x)) := by
    have heq : (fun x : Euc N => lastCoord hN (D.Q x)) = fun x => inner ℝ x D.ν₀ :=
      funext D.lastCoord_Q_eq_inner
    rw [heq]; fun_prop
  have hP0_cl : IsClosed D.P0 := isClosed_eq hlast_cont continuous_const
  have hBP0_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.P0) := Metric.isOpen_ball.sdiff hP0_cl
  -- Extend φ_test to all of D.P0ᶜ
  obtain ⟨hφ_ext, hφ_ext_eq, hφ_ext_out⟩ := inW12Loc_extend_zero_outside_ball hP0_cl hφ_w12 hφ_supp
  -- Global L² strain g of φ_test (supported in B_1 \ D.P0)
  let g : Euc N → Mat N := fun x => if x ∈ Metric.ball (0 : Euc N) 1 \ D.P0 then symGrad φ_test (Metric.ball 0 1 \ D.P0) x else 0
  have hg_ae_P0c : ∀ᵐ x ∂(volume.restrict D.P0ᶜ), symGrad φ_test D.P0ᶜ x = g x := by
    rw [ae_restrict_iff' hP0_cl.isOpen_compl.measurableSet]
    have hae1 := (ae_restrict_iff' hBP0_open.measurableSet).mp hφ_ext_eq
    have hae2 := (ae_restrict_iff' (hP0_cl.isOpen_compl.measurableSet.diff measurableSet_ball)).mp hφ_ext_out
    filter_upwards [hae1, hae2] with x hx1 hx2 hxP0c
    dsimp only [g]
    by_cases hxB : x ∈ Metric.ball (0 : Euc N) 1
    · have hmem : x ∈ Metric.ball (0 : Euc N) 1 \ D.P0 := ⟨hxB, hxP0c⟩
      simp only [hmem, ↓reduceIte]; exact hx1 hmem
    · have hnot : x ∉ Metric.ball (0 : Euc N) 1 \ D.P0 := fun h => hxB h.1
      simp only [hnot, ↓reduceIte]
      exact hx2 ⟨hxP0c, fun h9 => hxB (Metric.ball_subset_ball (by norm_num) h9)⟩
  have hg_int : Integrable (fun x => frobNormSq (g x)) volume := by
    have heq : (fun x => frobNormSq (g x)) = (Metric.ball (0 : Euc N) 1 \ D.P0).indicator
        (fun x => frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) := by
      ext x; dsimp only [g]; split_ifs with h
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h, frobNormSq, frobInner]
    rw [heq]; exact hφ_int.integrable_indicator hBP0_open.measurableSet
  have hg_aesm : ∀ i j : Fin N, AEStronglyMeasurable (fun x => g x i j) volume := fun i j => by
    have hG_loc : LocallyIntegrableOn (fun x => weakGrad φ_test (Metric.ball 0 1 \ D.P0) x i j)
        (Metric.ball 0 1 \ D.P0) volume := by
      unfold weakGrad; simp only [hφ_w12, ↓reduceDIte]; exact (Classical.choose_spec hφ_w12).1.2.1 i j
    have hG_loc' : LocallyIntegrableOn (fun x => weakGrad φ_test (Metric.ball 0 1 \ D.P0) x j i)
        (Metric.ball 0 1 \ D.P0) volume := by
      unfold weakGrad; simp only [hφ_w12, ↓reduceDIte]; exact (Classical.choose_spec hφ_w12).1.2.1 j i
    have hsym_aesm : AEStronglyMeasurable (fun x => symGrad φ_test (Metric.ball 0 1 \ D.P0) x i j)
        (volume.restrict (Metric.ball 0 1 \ D.P0)) := by
      have heq : (fun x => symGrad φ_test (Metric.ball 0 1 \ D.P0) x i j) =
          fun x => (1 / 2 : ℝ) * (weakGrad φ_test (Metric.ball 0 1 \ D.P0) x i j +
            weakGrad φ_test (Metric.ball 0 1 \ D.P0) x j i) := by
        ext x; simp [symGrad, symPart, smul_eq_mul]
      rw [heq]
      exact (hG_loc.aestronglyMeasurable.add hG_loc'.aestronglyMeasurable).const_mul (1 / 2)
    have heq_ind : (fun x => g x i j) = (Metric.ball (0 : Euc N) 1 \ D.P0).indicator
        (fun x => symGrad φ_test (Metric.ball 0 1 \ D.P0) x i j) := by
      ext x; dsimp only [g]; split_ifs with h <;> simp [h]
    rw [heq_ind]
    exact (aestronglyMeasurable_indicator_iff hBP0_open.measurableSet).mpr hsym_aesm
  -- Key claim: for every ε ∈ (0, 1/40), the shifted-dilated field φ_eps satisfies ∫ Q(e(u_lim), e(φ_eps)) = 0!
  have hEL_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 40 →
      let Tpos : Euc N → Euc N := fun x => (1 + 3 * ε) • x + ε • D.ν₀
      let Tneg : Euc N → Euc N := fun x => (1 + 3 * ε) • x - ε • D.ν₀
      let φ_eps : Euc N → Euc N := fun x =>
        if 0 < lastCoord hN (D.Q x) then φ_test (Tpos x) else φ_test (Tneg x)
      (∫ x in Metric.ball 0 1 \ D.P0,
        frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          ((1 + 3 * ε) • (if 0 < lastCoord hN (D.Q x) then g (Tpos x) else g (Tneg x)))) = 0 := by
    intro ε hε_pos hε_lt Tpos Tneg φ_eps
    have hc_pos : 0 < 1 + 3 * ε := by linarith
    let Hpos : Set (Euc N) := { x | -(ε / 2) < lastCoord hN (D.Q x) }
    let Hneg : Set (Euc N) := { x | lastCoord hN (D.Q x) < ε / 2 }
    have hHpos_open : IsOpen Hpos := isOpen_lt continuous_const hlast_cont
    have hHneg_open : IsOpen Hneg := isOpen_lt hlast_cont continuous_const
    have hTpos_maps : Hpos ⊆ Tpos ⁻¹' D.P0ᶜ := fun x hx => by
      simp only [BlowupData.P0, Tpos, mem_preimage, mem_compl_iff, mem_ofPred_eq]
      rw [D.lastCoord_Q_eq_inner, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν₀_norm, ← D.lastCoord_Q_eq_inner]
      have hx' : -(ε / 2) < lastCoord hN (D.Q x) := hx
      have hpos : 0 < (1 + 3 * ε) * lastCoord hN (D.Q x) + ε * 1 ^ 2 := by nlinarith
      exact ne_of_gt hpos
    have hTneg_maps : Hneg ⊆ Tneg ⁻¹' D.P0ᶜ := fun x hx => by
      simp only [BlowupData.P0, Tneg, mem_preimage, mem_compl_iff, mem_ofPred_eq]
      rw [D.lastCoord_Q_eq_inner, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν₀_norm, ← D.lastCoord_Q_eq_inner]
      have hx' : lastCoord hN (D.Q x) < ε / 2 := hx
      have hneg : (1 + 3 * ε) * lastCoord hN (D.Q x) - ε * 1 ^ 2 < 0 := by nlinarith
      exact ne_of_lt hneg
    -- Pull back φ_test along Tpos and Tneg
    have hpull_pos := inW12Loc_affine_pullback hP0_cl.isOpen_compl hφ_ext (ε • D.ν₀) hc_pos 1
    have hpull_neg := inW12Loc_affine_pullback hP0_cl.isOpen_compl hφ_ext (-(ε • D.ν₀)) hc_pos 1
    have hTpos_pt : ∀ x, ε • D.ν₀ + (1 + 3 * ε) • x = Tpos x := fun x => by dsimp only [Tpos]; abel
    have hTneg_pt : ∀ x, -(ε • D.ν₀) + (1 + 3 * ε) • x = Tneg x := fun x => by dsimp only [Tneg]; abel
    have hTpos_eq : (fun x => ε • D.ν₀ + (1 + 3 * ε) • x) = Tpos := funext hTpos_pt
    have hTneg_eq : (fun x => -(ε • D.ν₀) + (1 + 3 * ε) • x) = Tneg := funext hTneg_pt
    simp only [one_smul, one_mul, hTpos_pt] at hpull_pos
    simp only [one_smul, one_mul, hTneg_pt] at hpull_neg
    have hφpos_w12 : InW12Loc (fun x => φ_test (Tpos x)) Hpos := inW12Loc_mono hTpos_maps hpull_pos.1
    have hφneg_w12 : InW12Loc (fun x => φ_test (Tneg x)) Hneg := inW12Loc_mono hTneg_maps hpull_neg.1
    -- Both φ_pos and φ_neg vanish outside B(0, 9/10)
    have hφpos_out : ∀ x, x ∉ Metric.ball (0 : Euc N) (9 / 10) → φ_test (Tpos x) = 0 := fun x hx => by
      refine hφ_supp (Tpos x) fun hB => ?_
      have hx_ge : 9 / 10 ≤ ‖x‖ := by simpa [Metric.mem_ball, not_lt] using hx
      have hB_lt : ‖(1 + 3 * ε) • x + ε • D.ν₀‖ < 9 / 10 := by simpa [Tpos, Metric.mem_ball] using hB
      have htri := norm_add_le ((1 + 3 * ε) • x + ε • D.ν₀) (-(ε • D.ν₀))
      have hsub : ((1 + 3 * ε) • x + ε • D.ν₀) + -(ε • D.ν₀) = (1 + 3 * ε) • x := by abel
      rw [hsub, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hc_pos, abs_of_pos hε_pos, hν₀_norm, mul_one] at htri
      nlinarith
    have hφneg_out : ∀ x, x ∉ Metric.ball (0 : Euc N) (9 / 10) → φ_test (Tneg x) = 0 := fun x hx => by
      refine hφ_supp (Tneg x) fun hB => ?_
      have hx_ge : 9 / 10 ≤ ‖x‖ := by simpa [Metric.mem_ball, not_lt] using hx
      have hB_lt : ‖(1 + 3 * ε) • x - ε • D.ν₀‖ < 9 / 10 := by simpa [Tneg, Metric.mem_ball] using hB
      have htri := norm_add_le ((1 + 3 * ε) • x - ε • D.ν₀) (ε • D.ν₀)
      have hsub : ((1 + 3 * ε) • x - ε • D.ν₀) + ε • D.ν₀ = (1 + 3 * ε) • x := by abel
      rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hc_pos, abs_of_pos hε_pos, hν₀_norm, mul_one] at htri
      nlinarith
    -- Check φ_eps ∈ InLD (B_1 \ D.P0) and symGrad φ_eps = (1 + 3 ε) • g(Tpos/Tneg x) a.e.
    let Bpos : Set (Euc N) := Metric.ball 0 1 ∩ { x | 0 < lastCoord hN (D.Q x) }
    let Bneg : Set (Euc N) := Metric.ball 0 1 ∩ { x | lastCoord hN (D.Q x) < 0 }
    have hBpos_open : IsOpen Bpos := Metric.isOpen_ball.inter (isOpen_lt continuous_const hlast_cont)
    have hBneg_open : IsOpen Bneg := Metric.isOpen_ball.inter (isOpen_lt hlast_cont continuous_const)
    have hB_split : Metric.ball (0 : Euc N) 1 \ D.P0 = Bpos ∪ Bneg := by
      ext x; simp only [Bpos, Bneg, BlowupData.P0, Set.mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hxB, hxne⟩; rcases lt_or_gt_of_ne hxne with h | h; exact Or.inr ⟨hxB, h⟩; exact Or.inl ⟨hxB, h⟩
      · rintro (⟨hxB, h⟩ | ⟨hxB, h⟩); exact ⟨hxB, ne_of_gt h⟩; exact ⟨hxB, ne_of_lt h⟩
    have hB_disj : Disjoint Bpos Bneg := Set.disjoint_left.mpr fun x h1 h2 => by
      have h1' : 0 < lastCoord hN (D.Q x) := h1.2
      have h2' : lastCoord hN (D.Q x) < 0 := h2.2
      linarith
    have hBpos_sub : Bpos ⊆ Hpos := fun x hx => by
      have hx' : 0 < lastCoord hN (D.Q x) := hx.2
      change -(ε / 2) < lastCoord hN (D.Q x); linarith
    have hBneg_sub : Bneg ⊆ Hneg := fun x hx => by
      have hx' : lastCoord hN (D.Q x) < 0 := hx.2
      change lastCoord hN (D.Q x) < ε / 2; linarith
    have hφeps_w12 : InW12Loc φ_eps (Metric.ball 0 1 \ D.P0) := by
      rw [hB_split]
      exact inW12Loc_union_disjoint hBpos_open hBneg_open hB_disj
        (inW12Loc_congr hBpos_open (fun x hx => by have h : 0 < lastCoord hN (D.Q x) := hx.2; simp only [φ_eps, h, ↓reduceIte]) (inW12Loc_mono hBpos_sub hφpos_w12))
        (inW12Loc_congr hBneg_open (fun x hx => by have h : ¬ 0 < lastCoord hN (D.Q x) := not_lt.mpr (le_of_lt hx.2); simp only [φ_eps, h, ↓reduceIte]) (inW12Loc_mono hBneg_sub hφneg_w12))
    have hqmp_pos : QuasiMeasurePreserving Tpos volume volume := by
      rw [← hTpos_eq]; exact qmp_affine (ε • D.ν₀) (ne_of_gt hc_pos)
    have hqmp_neg : QuasiMeasurePreserving Tneg volume volume := by
      rw [← hTneg_eq]; exact qmp_affine (-(ε • D.ν₀)) (ne_of_gt hc_pos)
    have hsym_pos_ae : ∀ᵐ x ∂(volume.restrict Hpos), symGrad (fun y => φ_test (Tpos y)) Hpos x = (1 + 3 * ε) • g (Tpos x) := by
      have h1 := weakGrad_eq_ae_on_open hHpos_open subset_rfl hTpos_maps hφpos_w12 hpull_pos.1 (ae_of_all _ fun _ => rfl)
      have h2 := ae_restrict_of_ae_restrict_of_subset hTpos_maps hpull_pos.2
      have h3 := (qmp_restrict (U := D.P0ᶜ) hqmp_pos hHpos_open.measurableSet hTpos_maps).ae hg_ae_P0c
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      unfold symGrad at hx2 hx3 ⊢; rw [hx1, hx2, hx3]
    have hsym_neg_ae : ∀ᵐ x ∂(volume.restrict Hneg), symGrad (fun y => φ_test (Tneg y)) Hneg x = (1 + 3 * ε) • g (Tneg x) := by
      have h1 := weakGrad_eq_ae_on_open hHneg_open subset_rfl hTneg_maps hφneg_w12 hpull_neg.1 (ae_of_all _ fun _ => rfl)
      have h2 := ae_restrict_of_ae_restrict_of_subset hTneg_maps hpull_neg.2
      have h3 := (qmp_restrict (U := D.P0ᶜ) hqmp_neg hHneg_open.measurableSet hTneg_maps).ae hg_ae_P0c
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      unfold symGrad at hx2 hx3 ⊢; rw [hx1, hx2, hx3]
    have hsym_eps_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 1 \ D.P0)),
        symGrad φ_eps (Metric.ball 0 1 \ D.P0) x =
        (1 + 3 * ε) • (if 0 < lastCoord hN (D.Q x) then g (Tpos x) else g (Tneg x)) := by
      have hp1 := weakGrad_eq_ae_on_open hBpos_open (hB_split ▸ subset_union_left) hBpos_sub hφeps_w12 hφpos_w12
        ((ae_restrict_iff' hBpos_open.measurableSet).mpr (ae_of_all _ fun x hx => by
          have h : 0 < lastCoord hN (D.Q x) := hx.2; simp only [φ_eps, h, ↓reduceIte]))
      have hm1 := weakGrad_eq_ae_on_open hBneg_open (hB_split ▸ subset_union_right) hBneg_sub hφeps_w12 hφneg_w12
        ((ae_restrict_iff' hBneg_open.measurableSet).mpr (ae_of_all _ fun x hx => by
          have h : ¬ 0 < lastCoord hN (D.Q x) := not_lt.mpr (le_of_lt hx.2); simp only [φ_eps, h, ↓reduceIte]))
      rw [ae_restrict_iff' hBP0_open.measurableSet]
      filter_upwards [(ae_restrict_iff' hBpos_open.measurableSet).mp hp1,
        (ae_restrict_iff' hBneg_open.measurableSet).mp hm1,
        (ae_restrict_iff' hHpos_open.measurableSet).mp hsym_pos_ae,
        (ae_restrict_iff' hHneg_open.measurableSet).mp hsym_neg_ae] with x hxp hxm hsp hsm hxmem
      rw [hB_split] at hxmem
      rcases hxmem with hxBpos | hxBneg
      · have h : 0 < lastCoord hN (D.Q x) := hxBpos.2
        simp only [h, ↓reduceIte]; unfold symGrad; rw [hxp hxBpos]; exact hsp (hBpos_sub hxBpos)
      · have h : ¬ 0 < lastCoord hN (D.Q x) := not_lt.mpr (le_of_lt hxBneg.2)
        simp only [h, ↓reduceIte]; unfold symGrad; rw [hxm hxBneg]; exact hsm (hBneg_sub hxBneg)
    have hgtpos_int : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g (Tpos x))) volume := by
      have h1 : Integrable (fun x => frobNormSq (g (Tpos x))) volume :=
        (hg_int.comp_add_right (ε • D.ν₀)).comp_smul (ne_of_gt hc_pos)
      exact (h1.const_mul ((1 + 3 * ε) ^ 2)).congr (ae_of_all _ fun x => (frobNormSq_smul _ _).symm)
    have hgtneg_int : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g (Tneg x))) volume := by
      have h1 : Integrable (fun x => frobNormSq (g (Tneg x))) volume := by
        have heq : (fun x => frobNormSq (g (Tneg x))) = fun x => frobNormSq (g ((1 + 3 * ε) • x + -(ε • D.ν₀))) := by
          ext x; dsimp only [Tneg]; rw [sub_eq_add_neg]
        rw [heq]; exact (hg_int.comp_add_right (-(ε • D.ν₀))).comp_smul (ne_of_gt hc_pos)
      exact (h1.const_mul ((1 + 3 * ε) ^ 2)).congr (ae_of_all _ fun x => (frobNormSq_smul _ _).symm)
    have hφeps_int : IntegrableOn (fun x => frobNormSq (symGrad φ_eps (Metric.ball 0 1 \ D.P0) x))
        (Metric.ball 0 1 \ D.P0) volume := by
      have h1 : IntegrableOn (fun x => frobNormSq ((1 + 3 * ε) • g (Tpos x))) Bpos volume := hgtpos_int.integrableOn
      have h2 : IntegrableOn (fun x => frobNormSq ((1 + 3 * ε) • g (Tneg x))) Bneg volume := hgtneg_int.integrableOn
      have hu : IntegrableOn (fun x => frobNormSq ((1 + 3 * ε) • (if 0 < lastCoord hN (D.Q x) then g (Tpos x) else g (Tneg x))))
          (Bpos ∪ Bneg) volume :=
        (h1.congr_fun (fun x hx => by have h : 0 < lastCoord hN (D.Q x) := hx.2; simp only [h, ↓reduceIte]) hBpos_open.measurableSet).union
          (h2.congr_fun (fun x hx => by have h : ¬ 0 < lastCoord hN (D.Q x) := not_lt.mpr (le_of_lt hx.2); simp only [h, ↓reduceIte]) hBneg_open.measurableSet)
      rw [← hB_split] at hu
      exact hu.congr_fun_ae (hsym_eps_ae.mono fun _ h => by dsimp only; rw [h])
    -- Build sequence φ_n k on B_1 \ D.E' k
    let Ωp_k : ℕ → Set (Euc N) := fun k => connectedComponentIn (Metric.ball 0 1 \ D.E' k) ((1 / 2 : ℝ) • D.ν₀)
    let Ωm_k : ℕ → Set (Euc N) := fun k => connectedComponentIn (Metric.ball 0 1 \ D.E' k) ((-(1 / 2 : ℝ)) • D.ν₀)
    have hcomp_sep : ∀ k, D.τ k < ε / 4 →
        Ωp_k k ⊆ Hpos ∧ Ωm_k k ⊆ Hneg ∧ Disjoint (Ωp_k k) (Ωm_k k) ∧
        Metric.ball 0 1 ∩ { x | D.τ k < lastCoord hN (D.Q x) } ⊆ Ωp_k k ∧
        Metric.ball 0 1 ∩ { x | lastCoord hN (D.Q x) < -(D.τ k) } ⊆ Ωm_k k := by
      intro k hτk
      have hprops := D.rescaled_props k
      have hτ_small : D.τ k < 1 / 160 := by linarith
      have hβ_le_τ : betaK (D.Ms k).K (D.xs k) (D.rs k) ≤ D.τ k := by
        dsimp only [BlowupData.τ]; linarith [norm_nonneg (D.νs k - D.ν₀)]
      have hν_le_τ : ‖D.νs k - D.ν₀‖ ≤ D.τ k := by
        dsimp only [BlowupData.τ]; linarith [betaK_nonneg hN (D.hrs k) (D.hxs k)]
      have hβE_eq : betaK (D.Es k) (D.xs k) (D.rs k) = betaK (D.Ms k).K (D.xs k) (D.rs k) :=
        betaK_minSepExt_eq hN (D.hrs k) (D.hxs k) (D.hEs k)
      have hsep_k := (D.hEs_ν k).2.2.2.2.1
      have hcap_p : ∀ y ∈ Metric.ball (0 : Euc N) 1, 2 * D.τ k < lastCoord hN (D.Q y) →
          D.T k y ∈ polarCapPos (D.xs k) (D.rs k) (betaK (D.Es k) (D.xs k) (D.rs k) * D.rs k) (D.νs k) := by
        intro y hyB hyl
        have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hyB
        have hyT : D.T k y ∈ Metric.ball (D.xs k) (D.rs k) := by
          have h1 : D.T k y ∈ Metric.ball (D.xs k) (1 * D.rs k) := (Set.ext_iff.mp (D.T_preimage_ball k 1) y).mpr hyB
          rwa [one_mul] at h1
        refine ⟨hyT, ?_⟩
        dsimp only [BlowupData.T]; rw [add_sub_cancel_left, real_inner_smul_left, hβE_eq]
        have hdiff : |inner ℝ y (D.νs k) - inner ℝ y D.ν₀| ≤ D.τ k := by
          rw [← inner_sub_right]
          exact le_trans (abs_real_inner_le_norm _ _) (by nlinarith [norm_nonneg (D.νs k - D.ν₀)])
        rw [D.lastCoord_Q_eq_inner] at hyl
        have h1 : betaK (D.Ms k).K (D.xs k) (D.rs k) < inner ℝ y (D.νs k) := by
          linarith [(abs_le.mp hdiff).1]
        nlinarith [D.hrs k]
      have hcap_m : ∀ y ∈ Metric.ball (0 : Euc N) 1, lastCoord hN (D.Q y) < -(2 * D.τ k) →
          D.T k y ∈ polarCapNeg (D.xs k) (D.rs k) (betaK (D.Es k) (D.xs k) (D.rs k) * D.rs k) (D.νs k) := by
        intro y hyB hyl
        have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hyB
        have hyT : D.T k y ∈ Metric.ball (D.xs k) (D.rs k) := by
          have h1 : D.T k y ∈ Metric.ball (D.xs k) (1 * D.rs k) := (Set.ext_iff.mp (D.T_preimage_ball k 1) y).mpr hyB
          rwa [one_mul] at h1
        refine ⟨hyT, ?_⟩
        dsimp only [BlowupData.T]; rw [add_sub_cancel_left, real_inner_smul_left, hβE_eq]
        have hdiff : |inner ℝ y (D.νs k) - inner ℝ y D.ν₀| ≤ D.τ k := by
          rw [← inner_sub_right]
          exact le_trans (abs_real_inner_le_norm _ _) (by nlinarith [norm_nonneg (D.νs k - D.ν₀)])
        rw [D.lastCoord_Q_eq_inner] at hyl
        have h1 : betaK (D.Ms k).K (D.xs k) (D.rs k) < -(inner ℝ y (D.νs k)) := by
          linarith [(abs_le.mp hdiff).2]
        nlinarith [D.hrs k]
      have hp0_mem : (1 / 2 : ℝ) • D.ν₀ ∈ Metric.ball (0 : Euc N) 1 \ D.E' k := by
        refine ⟨by rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hν₀_norm]; norm_num, fun hE => ?_⟩
        have h1 := hprops.2.2.1 _ hE
        rw [D.lastCoord_Q_eq_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm] at h1
        rw [abs_of_pos (by norm_num)] at h1; linarith
      have hm0_mem : (-(1 / 2 : ℝ)) • D.ν₀ ∈ Metric.ball (0 : Euc N) 1 \ D.E' k := by
        refine ⟨by rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hν₀_norm]; norm_num, fun hE => ?_⟩
        have h1 := hprops.2.2.1 _ hE
        rw [D.lastCoord_Q_eq_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm] at h1
        rw [abs_of_neg (by norm_num)] at h1; linarith
      have hBE'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.E' k) :=
        isOpen_sdiff_relClosed Metric.isOpen_ball hprops.1
      have hnot_join : ∀ a b : Euc N, a ∈ Metric.ball (0 : Euc N) 1 → b ∈ Metric.ball (0 : Euc N) 1 →
          2 * D.τ k < lastCoord hN (D.Q a) → lastCoord hN (D.Q b) < -(2 * D.τ k) →
          ¬ JoinedIn (Metric.ball 0 1 \ D.E' k) a b := by
        intro a b ha hb hal hbl ⟨γ, hγ⟩
        have hT_cont : Continuous (D.T k) := by unfold BlowupData.T; fun_prop
        let γ' : Path (D.T k a) (D.T k b) := γ.map hT_cont
        have hγ' : ∀ t, γ' t ∈ Metric.ball (D.xs k) (D.rs k) \ D.Es k := fun t => by
          have ht := hγ t
          have h1 : D.T k (γ t) ∈ Metric.ball (D.xs k) (1 * D.rs k) := (Set.ext_iff.mp (D.T_preimage_ball k 1) (γ t)).mpr ht.1
          rw [one_mul] at h1
          exact ⟨h1, ht.2⟩
        exact hsep_k.2.2 _ (hcap_p a ha hal) _ (hcap_m b hb hbl) ⟨γ', hγ'⟩
      have hp0_l : 2 * D.τ k < lastCoord hN (D.Q ((1 / 2 : ℝ) • D.ν₀)) := by
        rw [D.lastCoord_Q_eq_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm]; linarith
      have hm0_l : lastCoord hN (D.Q ((-(1 / 2 : ℝ)) • D.ν₀)) < -(2 * D.τ k) := by
        rw [D.lastCoord_Q_eq_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm]; linarith
      have hΩp_sub : Ωp_k k ⊆ Hpos := fun y hy => by
        by_contra hle
        change ¬ (-(ε / 2) < lastCoord hN (D.Q y)) at hle; push Not at hle
        have hjoin := isPathConnected_of_isOpen_isPreconnected hBE'_open.connectedComponentIn
          isPreconnected_connectedComponentIn (mem_connectedComponentIn hp0_mem) hy
        exact hnot_join _ y hp0_mem.1 (connectedComponentIn_subset _ _ hy).1 hp0_l (by linarith)
          (hjoin.mono (connectedComponentIn_subset _ _))
      have hΩm_sub : Ωm_k k ⊆ Hneg := fun y hy => by
        by_contra hge
        change ¬ (lastCoord hN (D.Q y) < ε / 2) at hge; push Not at hge
        have hjoin := isPathConnected_of_isOpen_isPreconnected hBE'_open.connectedComponentIn
          isPreconnected_connectedComponentIn hy (mem_connectedComponentIn hm0_mem)
        exact hnot_join y _ (connectedComponentIn_subset _ _ hy).1 hm0_mem.1 (by linarith) hm0_l
          (hjoin.mono (connectedComponentIn_subset _ _))
      have hdisj : Disjoint (Ωp_k k) (Ωm_k k) := Set.disjoint_left.mpr fun y hyp hym => by
        have heq : Ωp_k k = Ωm_k k := (connectedComponentIn_eq hyp).trans (connectedComponentIn_eq hym).symm
        have hm_in_p : (-(1 / 2 : ℝ)) • D.ν₀ ∈ Ωp_k k := by rw [heq]; exact mem_connectedComponentIn hm0_mem
        have hjoin := isPathConnected_of_isOpen_isPreconnected hBE'_open.connectedComponentIn
          isPreconnected_connectedComponentIn (mem_connectedComponentIn hp0_mem) hm_in_p
        exact hnot_join _ _ hp0_mem.1 hm0_mem.1 hp0_l hm0_l (hjoin.mono (connectedComponentIn_subset _ _))
      have hconv_p : Metric.ball 0 1 ∩ { x | D.τ k < lastCoord hN (D.Q x) } ⊆ Ωp_k k := by
        have hconv : Convex ℝ (Metric.ball (0 : Euc N) 1 ∩ { x | D.τ k < lastCoord hN (D.Q x) }) :=
          (convex_ball 0 1).inter fun x hx y hy a b ha hb hab => by
            have hx' : D.τ k < lastCoord hN (D.Q x) := hx
            have hy' : D.τ k < lastCoord hN (D.Q y) := hy
            change D.τ k < lastCoord hN (D.Q (a • x + b • y))
            rw [D.lastCoord_Q_eq_inner, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                ← D.lastCoord_Q_eq_inner, ← D.lastCoord_Q_eq_inner]
            have h1 : a * D.τ k + b * D.τ k = D.τ k := by nlinarith
            have h2 : a * D.τ k ≤ a * lastCoord hN (D.Q x) := mul_le_mul_of_nonneg_left (le_of_lt hx') ha
            have h3 : b * D.τ k ≤ b * lastCoord hN (D.Q y) := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
            rcases lt_or_eq_of_le ha with ha_pos | rfl
            · nlinarith [mul_lt_mul_of_pos_left hx' ha_pos]
            · have hb1 : b = 1 := by linarith
              rw [hb1, zero_mul, zero_add, one_mul]; exact hy'
        have hsub : Metric.ball 0 1 ∩ { x | D.τ k < lastCoord hN (D.Q x) } ⊆ Metric.ball 0 1 \ D.E' k := fun x ⟨hxB, hxl⟩ =>
          ⟨hxB, fun hE => by have hxl' : D.τ k < lastCoord hN (D.Q x) := hxl; linarith [hprops.2.2.1 x hE, le_abs_self (lastCoord hN (D.Q x))]⟩
        have hmem : (1 / 2 : ℝ) • D.ν₀ ∈ Metric.ball 0 1 ∩ { x | D.τ k < lastCoord hN (D.Q x) } :=
          ⟨hp0_mem.1, by change D.τ k < lastCoord hN (D.Q ((1 / 2 : ℝ) • D.ν₀)); rw [D.lastCoord_Q_eq_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm]; linarith⟩
        exact hconv.isPreconnected.subset_connectedComponentIn hmem hsub
      have hconv_m : Metric.ball 0 1 ∩ { x | lastCoord hN (D.Q x) < -(D.τ k) } ⊆ Ωm_k k := by
        have hconv : Convex ℝ (Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN (D.Q x) < -(D.τ k) }) :=
          (convex_ball 0 1).inter fun x hx y hy a b ha hb hab => by
            have hx' : lastCoord hN (D.Q x) < -(D.τ k) := hx
            have hy' : lastCoord hN (D.Q y) < -(D.τ k) := hy
            change lastCoord hN (D.Q (a • x + b • y)) < -(D.τ k)
            rw [D.lastCoord_Q_eq_inner, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                ← D.lastCoord_Q_eq_inner, ← D.lastCoord_Q_eq_inner]
            have h2 : a * lastCoord hN (D.Q x) ≤ a * -(D.τ k) := mul_le_mul_of_nonneg_left (le_of_lt hx') ha
            have h3 : b * lastCoord hN (D.Q y) ≤ b * -(D.τ k) := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
            rcases lt_or_eq_of_le ha with ha_pos | rfl
            · nlinarith [mul_lt_mul_of_pos_left hx' ha_pos]
            · have hb1 : b = 1 := by linarith
              rw [hb1, zero_mul, zero_add, one_mul]; exact hy'
        have hsub : Metric.ball 0 1 ∩ { x | lastCoord hN (D.Q x) < -(D.τ k) } ⊆ Metric.ball 0 1 \ D.E' k := fun x ⟨hxB, hxl⟩ =>
          ⟨hxB, fun hE => by have hxl' : lastCoord hN (D.Q x) < -(D.τ k) := hxl; linarith [hprops.2.2.1 x hE, neg_le_abs (lastCoord hN (D.Q x))]⟩
        have hmem : (-(1 / 2 : ℝ)) • D.ν₀ ∈ Metric.ball 0 1 ∩ { x | lastCoord hN (D.Q x) < -(D.τ k) } :=
          ⟨hm0_mem.1, by change lastCoord hN (D.Q ((-(1 / 2 : ℝ)) • D.ν₀)) < -(D.τ k); rw [D.lastCoord_Q_eq_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm]; linarith⟩
        exact hconv.isPreconnected.subset_connectedComponentIn hmem hsub
      exact ⟨hΩp_sub, hΩm_sub, hdisj, hconv_p, hconv_m⟩
    -- Define φ_n k
    let φ_n : ℕ → Euc N → Euc N := fun k x =>
      if D.τ k < ε / 4 then
        if x ∈ Ωp_k k then φ_test (Tpos x)
        else if x ∈ Ωm_k k then φ_test (Tneg x)
        else 0
      else 0
    have hφn_ld : ∀ k, InLD (φ_n k) (Metric.ball 0 1 \ D.E' k) := fun k => by
      have hBE'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.E' k) :=
        isOpen_sdiff_relClosed Metric.isOpen_ball (D.rescaled_props k).1
      by_cases hτk : D.τ k < ε / 4
      · obtain ⟨hΩp_sub, hΩm_sub, hdisj, _, _⟩ := hcomp_sep k hτk
        let Orest : Set (Euc N) := (Metric.ball 0 1 \ D.E' k) \ (Ωp_k k ∪ Ωm_k k)
        have hΩp_open : IsOpen (Ωp_k k) := hBE'_open.connectedComponentIn
        have hΩm_open : IsOpen (Ωm_k k) := hBE'_open.connectedComponentIn
        have hrest_open : IsOpen Orest := by
          rw [isOpen_iff_forall_mem_open]; intro z ⟨hzO, hnot⟩
          refine ⟨connectedComponentIn (Metric.ball 0 1 \ D.E' k) z, fun w hw => ⟨connectedComponentIn_subset _ _ hw, ?_⟩,
            hBE'_open.connectedComponentIn, mem_connectedComponentIn hzO⟩
          rintro (hwp | hwm)
          · exact hnot (Or.inl (by
              have : connectedComponentIn (Metric.ball 0 1 \ D.E' k) z = Ωp_k k :=
                (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwp).symm
              exact this ▸ mem_connectedComponentIn hzO))
          · exact hnot (Or.inr (by
              have : connectedComponentIn (Metric.ball 0 1 \ D.E' k) z = Ωm_k k :=
                (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwm).symm
              exact this ▸ mem_connectedComponentIn hzO))
        have hcov : Metric.ball 0 1 \ D.E' k = (Ωp_k k ∪ Ωm_k k) ∪ Orest := by
          ext z; simp only [Orest, mem_union, Set.mem_sdiff]
          constructor
          · intro hz; by_cases h : z ∈ Ωp_k k ∪ Ωm_k k; exact Or.inl h; exact Or.inr ⟨hz, h⟩
          · rintro ((hp | hm) | ⟨hz, _⟩)
            · exact connectedComponentIn_subset _ _ hp
            · exact connectedComponentIn_subset _ _ hm
            · exact hz
        have hw12 : InW12Loc (φ_n k) (Metric.ball 0 1 \ D.E' k) := by
          rw [hcov]
          exact inW12Loc_union_disjoint (hΩp_open.union hΩm_open) hrest_open disjoint_sdiff_self_right
            (inW12Loc_union_disjoint hΩp_open hΩm_open hdisj
              (inW12Loc_congr hΩp_open (fun x hx => by simp [φ_n, hτk, hx]) (inW12Loc_mono hΩp_sub hφpos_w12))
              (inW12Loc_congr hΩm_open (fun x hx => by simp [φ_n, hτk, hx, Set.disjoint_right.mp hdisj hx])
                (inW12Loc_mono hΩm_sub hφneg_w12)))
            (inW12Loc_congr hrest_open (fun x hx => by
              simp [φ_n, hτk, show x ∉ Ωp_k k from fun h => hx.2 (Or.inl h),
                    show x ∉ Ωm_k k from fun h => hx.2 (Or.inr h)]) (inW12Loc_zero Orest))
        refine ⟨hw12, ?_⟩
        have hwg_p := weakGrad_eq_ae_on_open hΩp_open (connectedComponentIn_subset _ _) hΩp_sub hw12 hφpos_w12
          ((ae_restrict_iff' hΩp_open.measurableSet).mpr (ae_of_all _ fun x hx => by simp [φ_n, hτk, hx]))
        have hwg_m := weakGrad_eq_ae_on_open hΩm_open (connectedComponentIn_subset _ _) hΩm_sub hw12 hφneg_w12
          ((ae_restrict_iff' hΩm_open.measurableSet).mpr (ae_of_all _ fun x hx => by
            simp [φ_n, hτk, hx, Set.disjoint_right.mp hdisj hx]))
        have hwg_r := weakGrad_eq_ae_on_open hrest_open sdiff_subset subset_rfl hw12 (inW12Loc_zero Orest)
          ((ae_restrict_iff' hrest_open.measurableSet).mpr (ae_of_all _ fun x hx => by
            simp [φ_n, hτk, show x ∉ Ωp_k k from fun h => hx.2 (Or.inl h),
                  show x ∉ Ωm_k k from fun h => hx.2 (Or.inr h)]))
        have hint_p : IntegrableOn (fun x => frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) (Ωp_k k) volume := by
          refine hgtpos_int.integrableOn.congr_fun_ae ?_
          filter_upwards [hwg_p, ae_restrict_of_ae_restrict_of_subset hΩp_sub hsym_pos_ae] with x hx1 hx2
          unfold symGrad at hx2 ⊢; rw [hx1]; rw [← hx2]
        have hint_m : IntegrableOn (fun x => frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) (Ωm_k k) volume := by
          refine hgtneg_int.integrableOn.congr_fun_ae ?_
          filter_upwards [hwg_m, ae_restrict_of_ae_restrict_of_subset hΩm_sub hsym_neg_ae] with x hx1 hx2
          unfold symGrad at hx2 ⊢; rw [hx1]; rw [← hx2]
        have hint_r : IntegrableOn (fun x => frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) Orest volume := by
          refine integrableOn_zero.congr_fun_ae ?_
          filter_upwards [hwg_r, symGrad_zero_ae hrest_open] with x hx1 hx2
          unfold symGrad at hx2 ⊢; rw [hx1, hx2]; simp [frobNormSq, frobInner]
        let fφ : Euc N → ℝ := fun x => frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)
        change IntegrableOn fφ (Metric.ball 0 1 \ D.E' k) volume
        rw [hcov]; exact (hint_p.union hint_m).union hint_r
      · have h0 : φ_n k = fun _ => 0 := by ext x; simp [φ_n, hτk]
        rw [h0]
        refine ⟨inW12Loc_zero _, integrableOn_zero.congr_fun_ae ?_⟩
        filter_upwards [symGrad_zero_ae hBE'_open] with x hx; rw [hx]; simp [frobNormSq, frobInner]
    -- Show ∫_{B_1 \ (P0 ∪ E' k)} |e(φ_n k) - e(φ_eps)|^2 → 0 as k → ∞!
    have hφn_conv : Tendsto (fun k => ∫ x in Metric.ball 0 1 \ (D.P0 ∪ D.E' k),
        frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x -
                    symGrad φ_eps (Metric.ball 0 1 \ D.P0) x)) atTop (𝓝 0) := by
      -- Dominate by 4 * (frobNormSq ((1+3ε) g(Tpos x)) + frobNormSq ((1+3ε) g(Tneg x))) on {|lastCoord (Q x)| ≤ D.τ k}!
      let dom : Euc N → ℝ := fun x =>
        4 * (frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)))
      have hdom_int : Integrable dom volume := (hgtpos_int.add hgtneg_int).const_mul 4
      have hdom_nn : ∀ y : Euc N, 0 ≤ dom y := fun y =>
        mul_nonneg (by norm_num) (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
      have hslab_tend : Tendsto (fun k => ∫ x : Euc N,
          ({ y : Euc N | |lastCoord hN (D.Q y)| ≤ D.τ k }).indicator dom x) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∫ _ : Euc N, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
        · intro k
          exact hdom_int.aestronglyMeasurable.indicator (isClosed_le hlast_cont.abs continuous_const).measurableSet
        · intro k; refine ae_of_all _ fun x => ?_
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ => hdom_nn y) _)]
          exact Set.indicator_le_self' (fun y _ => hdom_nn y) x
        · -- Pointwise a.e. (off D.P0, which has Lebesgue measure 0!)
          have hP0_null : volume D.P0 = 0 := by
            have hsub : D.P0 = D.Q ⁻¹' { y : Euc N | lastCoord hN y = 0 } := rfl
            rw [hsub, D.Q.measurePreserving.measure_preimage_emb D.Q.toHomeomorph.measurableEmbedding]
            have hfin : hausdorffEuc (N - 1) ({ y : Euc N | lastCoord hN y = 0 } ∩ Metric.ball 0 1) < ⊤ := by
              have heq : { y : Euc N | lastCoord hN y = 0 } =
                  hyperplane 0 (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) := by
                ext y; simp [hyperplane, lastCoord, EuclideanSpace.inner_single_right]
              rw [heq, (ext.afp00_hausdorff_disk_sphere 0 (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) 1
                zero_lt_one (by simp)).1]
              exact ENNReal.ofReal_lt_top
            -- Cover {y | lastCoord y = 0} by balls B(0, n + 1)
            have hcov : { y : Euc N | lastCoord hN y = 0 } = ⋃ n : ℕ, ({ y : Euc N | lastCoord hN y = 0 } ∩ Metric.ball 0 ((n : ℝ) + 1)) := by
              ext y; simp only [mem_iUnion, mem_inter_iff, Metric.mem_ball, dist_zero_right]
              exact ⟨fun h => ⟨Nat.floor ‖y‖, h, Nat.lt_floor_add_one ‖y‖⟩, fun ⟨_, h, _⟩ => h⟩
            rw [hcov]
            refine measure_iUnion_null fun n => volume_eq_zero_of_hausdorff_lt_top hN ?_
            have heq : { y : Euc N | lastCoord hN y = 0 } =
                hyperplane 0 (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) := by
              ext y; simp [hyperplane, lastCoord, EuclideanSpace.inner_single_right]
            rw [heq, (ext.afp00_hausdorff_disk_sphere 0 (EuclideanSpace.single ⟨N - 1, by omega⟩ 1) ((n : ℝ) + 1)
              (by positivity) (by simp)).1]
            exact ENNReal.ofReal_lt_top
          filter_upwards [compl_mem_ae_iff.mpr hP0_null] with x hxnotP0
          have habs_pos : 0 < |lastCoord hN (D.Q x)| := abs_pos.mpr hxnotP0
          have hev := (Metric.tendsto_nhds.mp D.τ_tendsto_zero) (|lastCoord hN (D.Q x)|) habs_pos
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.rescaled_props k).2.1] at hk
          exact (Set.indicator_of_notMem (by simp [not_le, hk]) _).symm
      refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun _ => frobNormSq_nonneg _) ?_ hslab_tend
      have hev_τ : ∀ᶠ k in atTop, D.τ k < ε / 4 := by
        have := (Metric.tendsto_nhds.mp D.τ_tendsto_zero) (ε / 4) (by positivity)
        filter_upwards [this] with k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.rescaled_props k).2.1] at hk; exact hk
      filter_upwards [hev_τ] with k hτk
      obtain ⟨hΩp_sub, hΩm_sub, hdisj, hconv_p, hconv_m⟩ := hcomp_sep k hτk
      have hBE'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.E' k) :=
        isOpen_sdiff_relClosed Metric.isOpen_ball (D.rescaled_props k).1
      have hBPE_open : IsOpen (Metric.ball (0 : Euc N) 1 \ (D.P0 ∪ D.E' k)) := by
        have heq : Metric.ball (0 : Euc N) 1 \ (D.P0 ∪ D.E' k) = (Metric.ball 0 1 \ D.E' k) \ D.P0 := by
          ext x; simp [Set.mem_sdiff]; tauto
        rw [heq]; exact hBE'_open.sdiff hP0_cl
      have hΩp_open : IsOpen (Ωp_k k) := hBE'_open.connectedComponentIn
      have hΩm_open : IsOpen (Ωm_k k) := hBE'_open.connectedComponentIn
      let Orest : Set (Euc N) := (Metric.ball 0 1 \ D.E' k) \ (Ωp_k k ∪ Ωm_k k)
      have hrest_open : IsOpen Orest := by
        rw [isOpen_iff_forall_mem_open]; intro z ⟨hzO, hnot⟩
        refine ⟨connectedComponentIn (Metric.ball 0 1 \ D.E' k) z, fun w hw => ⟨connectedComponentIn_subset _ _ hw, ?_⟩,
          hBE'_open.connectedComponentIn, mem_connectedComponentIn hzO⟩
        rintro (hwp | hwm)
        · have heq : connectedComponentIn (Metric.ball 0 1 \ D.E' k) z = Ωp_k k :=
            (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwp).symm
          exact hnot (Or.inl (heq ▸ mem_connectedComponentIn hzO))
        · have heq : connectedComponentIn (Metric.ball 0 1 \ D.E' k) z = Ωm_k k :=
            (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwm).symm
          exact hnot (Or.inr (heq ▸ mem_connectedComponentIn hzO))
      have hwg_p := weakGrad_eq_ae_on_open hΩp_open (connectedComponentIn_subset _ _) hΩp_sub (hφn_ld k).1 hφpos_w12
        ((ae_restrict_iff' hΩp_open.measurableSet).mpr (ae_of_all _ fun x hx => by simp [φ_n, hτk, hx]))
      have hwg_m := weakGrad_eq_ae_on_open hΩm_open (connectedComponentIn_subset _ _) hΩm_sub (hφn_ld k).1 hφneg_w12
        ((ae_restrict_iff' hΩm_open.measurableSet).mpr (ae_of_all _ fun x hx => by
          simp [φ_n, hτk, hx, Set.disjoint_right.mp hdisj hx]))
      have hwg_r := weakGrad_eq_ae_on_open hrest_open sdiff_subset subset_rfl (hφn_ld k).1 (inW12Loc_zero Orest)
        ((ae_restrict_iff' hrest_open.measurableSet).mpr (ae_of_all _ fun x hx => by
          simp [φ_n, hτk, show x ∉ Ωp_k k from fun h => hx.2 (Or.inl h),
                show x ∉ Ωm_k k from fun h => hx.2 (Or.inr h)]))
      have hae_le : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 1 \ (D.P0 ∪ D.E' k))),
          frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x - symGrad φ_eps (Metric.ball 0 1 \ D.P0) x) ≤
          ({ y : Euc N | |lastCoord hN (D.Q y)| ≤ D.τ k }).indicator dom x := by
        rw [ae_restrict_iff' hBPE_open.measurableSet]
        filter_upwards [(ae_restrict_iff' hBP0_open.measurableSet).mp hsym_eps_ae,
          (ae_restrict_iff' hΩp_open.measurableSet).mp hwg_p,
          (ae_restrict_iff' hΩm_open.measurableSet).mp hwg_m,
          (ae_restrict_iff' hrest_open.measurableSet).mp hwg_r,
          (ae_restrict_iff' hHpos_open.measurableSet).mp hsym_pos_ae,
          (ae_restrict_iff' hHneg_open.measurableSet).mp hsym_neg_ae,
          (ae_restrict_iff' hrest_open.measurableSet).mp (symGrad_zero_ae hrest_open)]
          with x hse hwp hwm hwr hsp hsm hsr ⟨hxB, hxnot⟩
        have hxnotP0 : x ∉ D.P0 := fun h => hxnot (Or.inl h)
        have hxnotE : x ∉ D.E' k := fun h => hxnot (Or.inr h)
        rw [hse ⟨hxB, hxnotP0⟩]
        by_cases hgt : D.τ k < lastCoord hN (D.Q x)
        · have hxΩp : x ∈ Ωp_k k := hconv_p ⟨hxB, hgt⟩
          have hpos : 0 < lastCoord hN (D.Q x) := lt_of_le_of_lt (D.rescaled_props k).2.1 hgt
          simp only [hpos, ↓reduceIte]; unfold symGrad; rw [hwp hxΩp, show symPart (weakGrad (fun y => φ_test (Tpos y)) Hpos x) =
            (1 + 3 * ε) • g (Tpos x) from hsp (hΩp_sub hxΩp), sub_self]
          simp only [frobNormSq, frobInner, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
          exact Set.indicator_nonneg (fun y _ => hdom_nn y) _
        · by_cases hlt : lastCoord hN (D.Q x) < -(D.τ k)
          · have hxΩm : x ∈ Ωm_k k := hconv_m ⟨hxB, hlt⟩
            have hneg : ¬ 0 < lastCoord hN (D.Q x) := by linarith [(D.rescaled_props k).2.1]
            simp only [hneg, ↓reduceIte]; unfold symGrad; rw [hwm hxΩm, show symPart (weakGrad (fun y => φ_test (Tneg y)) Hneg x) =
              (1 + 3 * ε) • g (Tneg x) from hsm (hΩm_sub hxΩm), sub_self]
            simp only [frobNormSq, frobInner, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
            exact Set.indicator_nonneg (fun y _ => hdom_nn y) _
          · have hslab : |lastCoord hN (D.Q x)| ≤ D.τ k := abs_le.mpr ⟨by linarith [not_lt.mp hlt], by linarith [not_lt.mp hgt]⟩
            rw [Set.indicator_of_mem hslab]
            have hle_sub : ∀ A B : Mat N, frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := fun A B => by
              have h1 := frobNormSq_add_le A ((-1 : ℝ) • B)
              rw [frobNormSq_smul] at h1
              have h2 : A + (-1 : ℝ) • B = A - B := by ext i j; simp [sub_eq_add_neg]
              rw [h2] at h1; linarith
            have hB_le : frobNormSq ((1 + 3 * ε) • (if 0 < lastCoord hN (D.Q x) then g (Tpos x) else g (Tneg x))) ≤
                frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)) := by
              split_ifs <;> linarith [frobNormSq_nonneg ((1 + 3 * ε) • g (Tpos x)), frobNormSq_nonneg ((1 + 3 * ε) • g (Tneg x))]
            have hA_le : frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x) ≤
                frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)) := by
              by_cases hxp : x ∈ Ωp_k k
              · unfold symGrad; rw [hwp hxp, show symPart (weakGrad (fun y => φ_test (Tpos y)) Hpos x) =
                  (1 + 3 * ε) • g (Tpos x) from hsp (hΩp_sub hxp)]
                linarith [frobNormSq_nonneg ((1 + 3 * ε) • g (Tneg x))]
              · by_cases hxm : x ∈ Ωm_k k
                · unfold symGrad; rw [hwm hxm, show symPart (weakGrad (fun y => φ_test (Tneg y)) Hneg x) =
                    (1 + 3 * ε) • g (Tneg x) from hsm (hΩm_sub hxm)]
                  linarith [frobNormSq_nonneg ((1 + 3 * ε) • g (Tpos x))]
                · have hxr : x ∈ Orest := ⟨⟨hxB, hxnotE⟩, fun h => h.elim hxp hxm⟩
                  unfold symGrad; rw [hwr hxr, show symPart (weakGrad (fun _ => (0 : Euc N)) Orest x) = 0 from hsr hxr]
                  have h0 : frobNormSq (0 : Mat N) = 0 := by simp [frobNormSq, frobInner]
                  rw [h0]
                  linarith [frobNormSq_nonneg ((1 + 3 * ε) • g (Tpos x)), frobNormSq_nonneg ((1 + 3 * ε) • g (Tneg x))]
            dsimp only [dom]; linarith [hle_sub (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)
              ((1 + 3 * ε) • (if 0 < lastCoord hN (D.Q x) then g (Tpos x) else g (Tneg x)))]
      calc (∫ x in Metric.ball 0 1 \ (D.P0 ∪ D.E' k),
            frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x - symGrad φ_eps (Metric.ball 0 1 \ D.P0) x))
          ≤ ∫ x in Metric.ball 0 1 \ (D.P0 ∪ D.E' k),
              ({ y : Euc N | |lastCoord hN (D.Q y)| ≤ D.τ k }).indicator dom x :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => frobNormSq_nonneg _)
              (hdom_int.indicator (isClosed_le hlast_cont.abs continuous_const).measurableSet).integrableOn hae_le
        _ ≤ ∫ x : Euc N, ({ y : Euc N | |lastCoord hN (D.Q y)| ≤ D.τ k }).indicator dom x :=
            setIntegral_le_integral (hdom_int.indicator (isClosed_le hlast_cont.abs continuous_const).measurableSet)
              (ae_of_all _ fun _ => Set.indicator_nonneg (fun y _ => hdom_nn y) _)
    -- Apply hweak to φ_eps and φ_n!
    have hweak_eps := hweak φ_eps hφeps_w12 (fun x hx => by
      dsimp only [φ_eps]; split_ifs; exact hφpos_out x hx; exact hφneg_out x hx) hφeps_int φ_n hφn_ld hφn_conv
    -- Test D.transfer_same_crack with D.u' k + t • φ_n k for arbitrary t : ℝ!
    set I_eps := ∫ x in Metric.ball 0 1 \ D.P0,
      frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad φ_eps (Metric.ball 0 1 \ D.P0) x)
    have hI_eq : I_eps = ∫ x in Metric.ball 0 1 \ D.P0,
        frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          ((1 + 3 * ε) • (if 0 < lastCoord hN (D.Q x) then g (Tpos x) else g (Tneg x))) := by
      dsimp only [I_eps]; refine integral_congr_ae ?_
      filter_upwards [hsym_eps_ae] with x hx; rw [hx]
    rw [← hI_eq]
    have hquad_ge : ∀ t : ℝ, 0 ≤ 2 * t * I_eps +
        t ^ 2 * (CE.C₀ * (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)))) := by
      intro t
      have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
      set C_φ := CE.C₀ * (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)))
      have hlim_rhs : Tendsto (fun k =>
          2 * t * (∫ x in Metric.ball 0 1 \ D.E' k,
            frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))
              (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) +
          t ^ 2 * C_φ + (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k)
          atTop (𝓝 (2 * t * I_eps + t ^ 2 * C_φ)) := by
        simpa [add_zero] using ((hweak_eps.const_mul (2 * t)).add tendsto_const_nhds).add D.eta_h_div_ω_tendsto_zero
      refine ge_of_tendsto hlim_rhs ?_
      have hev_β : ∀ᶠ k in atTop, betaK (D.Ms k).K (D.xs k) (D.rs k) ≤ 1 / 2 := by
        have := (Metric.tendsto_nhds.mp D.hβ_tend) (1 / 2) (by norm_num)
        filter_upwards [this] with k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (betaK_nonneg hN (D.hrs k) (D.hxs k))] at hk; linarith
      filter_upwards [hev_β] with k hβk
      have hprops := D.rescaled_props k
      have hBE'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.E' k) :=
        isOpen_sdiff_relClosed Metric.isOpen_ball hprops.1
      have hcomb := inW12Loc_add_smul hBE'_open hprops.2.2.2.1.1 (hφn_ld k).1 t
      have hcomb_int : IntegrableOn (fun x => frobNormSq (symGrad (fun y => D.u' k y + t • φ_n k y) (Metric.ball 0 1 \ D.E' k) x))
          (Metric.ball 0 1 \ D.E' k) volume := by
        have hdom := (hprops.2.2.2.1.2.const_mul 2).add ((hφn_ld k).2.const_mul (2 * t ^ 2))
        refine hdom.mono' ?_ ?_
        · have h1 := aesm_symGrad hcomb.1
          unfold frobNormSq frobInner
          exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
            (h1 i j).mul (h1 i j)
        · filter_upwards [hcomb.2] with x hx
          dsimp only [Pi.add_apply]
          rw [hx, Real.norm_of_nonneg (frobNormSq_nonneg _)]
          have hle := frobNormSq_add_le (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
            (t • symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)
          rw [frobNormSq_smul] at hle; linarith
      have hv_eq_out : ∀ᵐ y ∂(volume.restrict (Metric.ball 0 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10)))),
          D.u' k y + t • φ_n k y = D.u' k y := by
        have hmeas : MeasurableSet (Metric.ball (0 : Euc N) 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10))) := by
          have heq : Metric.ball (0 : Euc N) 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10)) = (Metric.ball 0 1 \ D.E' k) \ Metric.ball 0 (9 / 10) := by
            ext x; simp [Set.mem_sdiff]; tauto
          rw [heq]; exact hBE'_open.measurableSet.diff measurableSet_ball
        rw [ae_restrict_iff' hmeas]
        refine ae_of_all _ fun y ⟨_, hnot⟩ => ?_
        have hynot9 : y ∉ Metric.ball (0 : Euc N) (9 / 10) := fun h => hnot (Or.inr h)
        have hφ0 : φ_n k y = 0 := by
          dsimp only [φ_n]; split_ifs
          · exact hφpos_out y hynot9
          · exact hφneg_out y hynot9
          · rfl
          · rfl
        rw [hφ0, smul_zero, add_zero]
      have htr := D.transfer_same_crack k hβk (fun y => D.u' k y + t • φ_n k y) ⟨hcomb.1, hcomb_int⟩ hv_eq_out
      -- Expand elasticDensity CE (u' + t • φ_n) = Q(u', u') + 2 t Q(u', φ_n) + t^2 Q(φ_n, φ_n)
      have hint_Qu : IntegrableOn (fun x => elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
          (Metric.ball 0 1 \ D.E' k) volume :=
        (hprops.2.2.2.1.2.const_mul CE.C₀).mono'
          (aesm_frobInner_CE CE (aesm_symGrad hprops.2.2.2.1.1) (aesm_symGrad hprops.2.2.2.1.1))
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
      have hint_Qφ : IntegrableOn (fun x => elasticDensity CE (φ_n k) (Metric.ball 0 1 \ D.E' k) x)
          (Metric.ball 0 1 \ D.E' k) volume :=
        ((hφn_ld k).2.const_mul CE.C₀).mono'
          (aesm_frobInner_CE CE (aesm_symGrad (hφn_ld k).1) (aesm_symGrad (hφn_ld k).1))
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
      have hint_cross : IntegrableOn (fun x =>
          frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))
            (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) (Metric.ball 0 1 \ D.E' k) volume := by
        have hdom := ((hprops.2.2.2.1.2.add (hφn_ld k).2).const_mul CE.C₀)
        refine hdom.mono' (aesm_frobInner_CE CE (aesm_symGrad hprops.2.2.2.1.1) (aesm_symGrad (hφn_ld k).1))
          (ae_of_all _ fun x => ?_)
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
        have hcs := frobInner_CE_abs_le CE (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
          (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)
        rw [symPart_symGrad, symPart_symGrad] at hcs
        have ham := two_mul_le_add_sq (Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)))
          (Real.sqrt (frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)))
        rw [Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at ham
        have hC0_nn : 0 ≤ CE.C₀ := le_of_lt (lt_of_lt_of_le CE.hc₀ CE.hC₀)
        have hprod_nn : 0 ≤ CE.C₀ * Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)) *
            Real.sqrt (frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) :=
          mul_nonneg (mul_nonneg hC0_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        have hmul : 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)) *
            Real.sqrt (frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x))) ≤
            CE.C₀ * (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) +
              frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) := by
          calc 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)) *
                Real.sqrt (frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)))
              = CE.C₀ * (2 * Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)) *
                Real.sqrt (frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x))) := by ring
            _ ≤ CE.C₀ * (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) +
                frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) := mul_le_mul_of_nonneg_left ham hC0_nn
        linarith
      have hexp : (∫ x in Metric.ball 0 1 \ D.E' k,
          elasticDensity CE (fun y => D.u' k y + t • φ_n k y) (Metric.ball 0 1 \ D.E' k) x) =
          (∫ x in Metric.ball 0 1 \ D.E' k, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x) +
          2 * t * (∫ x in Metric.ball 0 1 \ D.E' k,
            frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))
              (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) +
          t ^ 2 * (∫ x in Metric.ball 0 1 \ D.E' k, elasticDensity CE (φ_n k) (Metric.ball 0 1 \ D.E' k) x) := by
        have hae : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 1 \ D.E' k)),
            elasticDensity CE (fun y => D.u' k y + t • φ_n k y) (Metric.ball 0 1 \ D.E' k) x =
            elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x +
            2 * t * frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))
              (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x) +
            t ^ 2 * elasticDensity CE (φ_n k) (Metric.ball 0 1 \ D.E' k) x := by
          filter_upwards [hcomb.2] with x hx
          have hsym : frobInner (CE.toLinearMap (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x))
              (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) =
              frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))
                (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x) := by rw [CE.major_sym, frobInner_comm]
          unfold elasticDensity; rw [hx, map_add, map_smul, frobInner_add_left, frobInner_add_right,
            frobInner_add_right, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
            frobInner_smul_left, hsym]
          ring
        have ha1 := integral_add (hint_Qu.add (hint_cross.const_mul (2 * t))) (hint_Qφ.const_mul (t ^ 2))
        have ha2 := integral_add hint_Qu (hint_cross.const_mul (2 * t))
        simp only [Pi.add_apply] at ha1 ha2
        rw [integral_congr_ae hae, ha1, ha2, integral_const_mul, integral_const_mul]
      -- Bound ∫ elasticDensity CE (φ_n k) ≤ C_φ!
      have hQφ_le : (∫ x in Metric.ball 0 1 \ D.E' k, elasticDensity CE (φ_n k) (Metric.ball 0 1 \ D.E' k) x) ≤ C_φ := by
        have h1 : (∫ x in Metric.ball 0 1 \ D.E' k, elasticDensity CE (φ_n k) (Metric.ball 0 1 \ D.E' k) x) ≤
            CE.C₀ * ∫ x in Metric.ball 0 1 \ D.E' k, frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x) := by
          rw [← integral_const_mul]
          exact integral_mono_of_nonneg (ae_of_all _ fun _ => elasticDensity_nonneg _ _ _ _)
            ((hφn_ld k).2.const_mul CE.C₀) (ae_of_all _ fun _ => elasticDensity_le_C0 _ _ _ _)
        have h2 : (∫ x in Metric.ball 0 1 \ D.E' k, frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x)) ≤
            ∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)) := by
          by_cases hτk : D.τ k < ε / 4
          · obtain ⟨hΩp_sub, hΩm_sub, hdisj, _, _⟩ := hcomp_sep k hτk
            have hΩp_open : IsOpen (Ωp_k k) := hBE'_open.connectedComponentIn
            have hΩm_open : IsOpen (Ωm_k k) := hBE'_open.connectedComponentIn
            let Orest : Set (Euc N) := (Metric.ball 0 1 \ D.E' k) \ (Ωp_k k ∪ Ωm_k k)
            have hrest_open : IsOpen Orest := by
              rw [isOpen_iff_forall_mem_open]; intro z ⟨hzO, hnot⟩
              refine ⟨connectedComponentIn (Metric.ball 0 1 \ D.E' k) z, fun w hw => ⟨connectedComponentIn_subset _ _ hw, ?_⟩,
                hBE'_open.connectedComponentIn, mem_connectedComponentIn hzO⟩
              rintro (hwp | hwm)
              · have heq : connectedComponentIn (Metric.ball 0 1 \ D.E' k) z = Ωp_k k :=
                  (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwp).symm
                exact hnot (Or.inl (heq ▸ mem_connectedComponentIn hzO))
              · have heq : connectedComponentIn (Metric.ball 0 1 \ D.E' k) z = Ωm_k k :=
                  (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwm).symm
                exact hnot (Or.inr (heq ▸ mem_connectedComponentIn hzO))
            have hwg_p := weakGrad_eq_ae_on_open hΩp_open (connectedComponentIn_subset _ _) hΩp_sub (hφn_ld k).1 hφpos_w12
              ((ae_restrict_iff' hΩp_open.measurableSet).mpr (ae_of_all _ fun x hx => by simp [φ_n, hτk, hx]))
            have hwg_m := weakGrad_eq_ae_on_open hΩm_open (connectedComponentIn_subset _ _) hΩm_sub (hφn_ld k).1 hφneg_w12
              ((ae_restrict_iff' hΩm_open.measurableSet).mpr (ae_of_all _ fun x hx => by
                simp [φ_n, hτk, hx, Set.disjoint_right.mp hdisj hx]))
            have hwg_r := weakGrad_eq_ae_on_open hrest_open sdiff_subset subset_rfl (hφn_ld k).1 (inW12Loc_zero Orest)
              ((ae_restrict_iff' hrest_open.measurableSet).mpr (ae_of_all _ fun x hx => by
                simp [φ_n, hτk, show x ∉ Ωp_k k from fun h => hx.2 (Or.inl h),
                      show x ∉ Ωm_k k from fun h => hx.2 (Or.inr h)]))
            have hae : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 1 \ D.E' k)),
                frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x) ≤
                frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)) := by
              rw [ae_restrict_iff' hBE'_open.measurableSet]
              filter_upwards [(ae_restrict_iff' hΩp_open.measurableSet).mp hwg_p,
                (ae_restrict_iff' hΩm_open.measurableSet).mp hwg_m,
                (ae_restrict_iff' hrest_open.measurableSet).mp hwg_r,
                (ae_restrict_iff' hHpos_open.measurableSet).mp hsym_pos_ae,
                (ae_restrict_iff' hHneg_open.measurableSet).mp hsym_neg_ae,
                (ae_restrict_iff' hrest_open.measurableSet).mp (symGrad_zero_ae hrest_open)]
                with x hwp hwm hwr hsp hsm hsr hxO
              by_cases hxp : x ∈ Ωp_k k
              · unfold symGrad; rw [hwp hxp, show symPart (weakGrad (fun y => φ_test (Tpos y)) Hpos x) =
                  (1 + 3 * ε) • g (Tpos x) from hsp (hΩp_sub hxp)]
                linarith [frobNormSq_nonneg ((1 + 3 * ε) • g (Tneg x))]
              · by_cases hxm : x ∈ Ωm_k k
                · unfold symGrad; rw [hwm hxm, show symPart (weakGrad (fun y => φ_test (Tneg y)) Hneg x) =
                    (1 + 3 * ε) • g (Tneg x) from hsm (hΩm_sub hxm)]
                  linarith [frobNormSq_nonneg ((1 + 3 * ε) • g (Tpos x))]
                · have hxr : x ∈ Orest := ⟨hxO, fun h => h.elim hxp hxm⟩
                  unfold symGrad; rw [hwr hxr, show symPart (weakGrad (fun _ => (0 : Euc N)) Orest x) = 0 from hsr hxr]
                  have h0 : frobNormSq (0 : Mat N) = 0 := by simp [frobNormSq, frobInner]
                  rw [h0]
                  linarith [frobNormSq_nonneg ((1 + 3 * ε) • g (Tpos x)), frobNormSq_nonneg ((1 + 3 * ε) • g (Tneg x))]
            calc (∫ x in Metric.ball 0 1 \ D.E' k, frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ D.E' k) x))
                ≤ ∫ x in Metric.ball 0 1 \ D.E' k, frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)) :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => frobNormSq_nonneg _) (hgtpos_int.add hgtneg_int).integrableOn hae
              _ ≤ ∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)) :=
                  setIntegral_le_integral (hgtpos_int.add hgtneg_int)
                    (ae_of_all _ fun _ => add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
          · have h0 : φ_n k = fun _ => 0 := by ext x; simp [φ_n, hτk]
            rw [h0]
            have hz : (∫ x in Metric.ball 0 1 \ D.E' k, frobNormSq (symGrad (fun _ => (0 : Euc N)) (Metric.ball 0 1 \ D.E' k) x)) = 0 := by
              have : (∫ x in Metric.ball 0 1 \ D.E' k, frobNormSq (symGrad (fun _ => (0 : Euc N)) (Metric.ball 0 1 \ D.E' k) x)) =
                  ∫ x in Metric.ball 0 1 \ D.E' k, (0 : ℝ) :=
                integral_congr_ae (by filter_upwards [symGrad_zero_ae hBE'_open] with x hx; rw [hx]; simp [frobNormSq, frobInner])
              rw [this, integral_zero]
            rw [hz]; exact integral_nonneg fun _ => add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)
        dsimp only [C_φ]; nlinarith
      rw [hexp] at htr
      nlinarith [sq_nonneg t]
    -- From 0 ≤ 2 t I_eps + t^2 C_φ for all t, deduce I_eps = 0!
    by_contra hne
    set C_φ := CE.C₀ * (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g (Tpos x)) + frobNormSq ((1 + 3 * ε) • g (Tneg x)))
    have hCφ_nn : 0 ≤ C_φ := mul_nonneg (le_of_lt (lt_of_lt_of_le CE.hc₀ CE.hC₀))
      (integral_nonneg fun _ => add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
    have h1 := hquad_ge (-I_eps / (C_φ + 1))
    have hsimp : 2 * (-I_eps / (C_φ + 1)) * I_eps + (-I_eps / (C_φ + 1)) ^ 2 * C_φ =
        -(I_eps ^ 2 * (C_φ + 2)) / (C_φ + 1) ^ 2 := by
      field_simp [ne_of_gt (by linarith : 0 < C_φ + 1)]; ring
    rw [hsimp] at h1
    have hpos_num : 0 < I_eps ^ 2 * (C_φ + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
    have hneg_val : -(I_eps ^ 2 * (C_φ + 2)) / (C_φ + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_num) (sq_pos_of_pos (by linarith))
    linarith
  -- Step 1b: Pass to ε → 0⁺ via tendsto_l2_affine_shift!
  have ht_pos := tendsto_l2_affine_shift g D.ν₀ hg_aesm hg_int
  have ht_neg : Tendsto (fun ε : ℝ => ∫ x : Euc N,
      frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_l2_affine_shift g (-D.ν₀) hg_aesm hg_int
    refine h.congr fun ε => ?_
    congr 1; ext x; rw [smul_neg, ← sub_eq_add_neg]
  set I := ∫ x in Metric.ball 0 1 \ D.P0,
    frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
      (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)
  have hI_tend : Tendsto (fun _ : ℝ => I) (𝓝[>] 0) (𝓝 0) := by
    have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
    have hrad_tend : Tendsto (fun ε : ℝ =>
        CE.C₀ * Real.sqrt (∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt ((∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x)) +
                     (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x))))
        (𝓝[>] 0) (𝓝 0) := by
      have hsum : Tendsto (fun ε : ℝ =>
          (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x)) +
          (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)))
          (𝓝[>] 0) (𝓝 0) := by simpa using ht_pos.add ht_neg
      have hsq : Tendsto (fun ε : ℝ => Real.sqrt (
          (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x)) +
          (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x))))
          (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsum
      simpa using hsq.const_mul (CE.C₀ * Real.sqrt (∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
    refine squeeze_zero_norm' ?_ hrad_tend
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 40)] with ε hε
    rw [Real.norm_eq_abs]
    have hzero := hEL_eps ε hε.1 hε.2
    let h_eps : Euc N → Mat N := fun x => (1 + 3 * ε) • (if 0 < lastCoord hN (D.Q x) then g ((1 + 3 * ε) • x + ε • D.ν₀) else g ((1 + 3 * ε) • x - ε • D.ν₀))
    have hint1 : IntegrableOn (fun x => frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) (Metric.ball 0 1 \ D.P0) volume := by
      have hdom := (hu_lim.2.add hφ_int).const_mul CE.C₀
      refine hdom.mono' (aesm_frobInner_CE CE (aesm_symGrad hu_lim.1) (aesm_symGrad hφ_w12)) (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      have hcs := frobInner_CE_abs_le CE (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)
      rw [symPart_symGrad, symPart_symGrad] at hcs
      have ham := two_mul_le_add_sq (Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
        (Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)))
      rw [Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at ham
      have hC0_nn : 0 ≤ CE.C₀ := le_of_lt (lt_of_lt_of_le CE.hc₀ CE.hC₀)
      have hprod_nn : 0 ≤ CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) :=
        mul_nonneg (mul_nonneg hC0_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hmul : 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x))) ≤
          CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
            frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) := by
        calc 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)))
            = CE.C₀ * (2 * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x))) := by ring
          _ ≤ CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
              frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) := mul_le_mul_of_nonneg_left ham hC0_nn
      linarith
    have hc_pos : 0 < 1 + 3 * ε := by linarith [hε.1]
    have hheps_int : Integrable (fun x => frobNormSq (h_eps x)) volume := by
      have hp : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀))) volume :=
        (((hg_int.comp_add_right (ε • D.ν₀)).comp_smul (ne_of_gt hc_pos)).const_mul ((1 + 3 * ε) ^ 2)).congr
          (ae_of_all _ fun x => (frobNormSq_smul _ _).symm)
      have hm : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀))) volume := by
        have h1 : Integrable (fun x => frobNormSq (g ((1 + 3 * ε) • x - ε • D.ν₀))) volume := by
          have heq : (fun x => frobNormSq (g ((1 + 3 * ε) • x - ε • D.ν₀))) =
              fun x => frobNormSq (g ((1 + 3 * ε) • x + -(ε • D.ν₀))) := by ext x; rw [sub_eq_add_neg]
          rw [heq]; exact (hg_int.comp_add_right (-(ε • D.ν₀))).comp_smul (ne_of_gt hc_pos)
        exact (h1.const_mul ((1 + 3 * ε) ^ 2)).congr (ae_of_all _ fun x => (frobNormSq_smul _ _).symm)
      have haesm : AEStronglyMeasurable (fun x => frobNormSq (h_eps x)) volume := by
        have hmeas_pos : MeasurableSet { x : Euc N | 0 < lastCoord hN (D.Q x) } :=
          (isOpen_lt continuous_const hlast_cont).measurableSet
        have heq : (fun x => frobNormSq (h_eps x)) =
            { x : Euc N | 0 < lastCoord hN (D.Q x) }.indicator (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀))) +
            ({ x : Euc N | 0 < lastCoord hN (D.Q x) }ᶜ).indicator (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀))) := by
          ext x; dsimp only [h_eps]; by_cases hx : 0 < lastCoord hN (D.Q x) <;> simp [hx]
        rw [heq]
        exact (hp.aestronglyMeasurable.indicator hmeas_pos).add (hm.aestronglyMeasurable.indicator hmeas_pos.compl)
      refine (hp.add hm).mono' haesm (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
      dsimp only [h_eps]; split_ifs <;> linarith [frobNormSq_nonneg ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀)),
        frobNormSq_nonneg ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀))]
    have hint2 : IntegrableOn (fun x => frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (h_eps x)) (Metric.ball 0 1 \ D.P0) volume := by
      have hdom := (hu_lim.2.add hheps_int.integrableOn).const_mul CE.C₀
      have h2_aesm : ∀ i j : Fin N, AEStronglyMeasurable (fun x => h_eps x i j) (volume.restrict (Metric.ball 0 1 \ D.P0)) := fun i j => by
        have hmeas_pos : MeasurableSet { x : Euc N | 0 < lastCoord hN (D.Q x) } :=
          (isOpen_lt continuous_const hlast_cont).measurableSet
        have hqmp_p : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x + ε • D.ν₀) volume volume :=
            qmp_affine_right (ε • D.ν₀) (ne_of_gt hc_pos)
        have hqmp_m : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) volume volume := by
            have heq : (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) = fun x => (1 + 3 * ε) • x + -(ε • D.ν₀) := by ext x; rw [sub_eq_add_neg]
            rw [heq]; exact qmp_affine_right (-(ε • D.ν₀)) (ne_of_gt hc_pos)
        have heq : (fun x => h_eps x i j) =
            { x : Euc N | 0 < lastCoord hN (D.Q x) }.indicator (fun x => (1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • D.ν₀) i j) +
            ({ x : Euc N | 0 < lastCoord hN (D.Q x) }ᶜ).indicator (fun x => (1 + 3 * ε) * g ((1 + 3 * ε) • x - ε • D.ν₀) i j) := by
          ext x; dsimp only [h_eps]; by_cases hx : 0 < lastCoord hN (D.Q x) <;> simp [hx, Matrix.smul_apply, smul_eq_mul]
        rw [heq]
        exact (((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_p).const_mul (1 + 3 * ε)).indicator hmeas_pos).add
          ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_m).const_mul (1 + 3 * ε)).indicator hmeas_pos.compl)).restrict
      refine hdom.mono' (aesm_frobInner_CE CE (aesm_symGrad hu_lim.1) h2_aesm) (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      have hcs := frobInner_CE_abs_le CE (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) (h_eps x)
      rw [symPart_symGrad] at hcs
      have hsym_h : symPart (h_eps x) = h_eps x := by
        dsimp only [h_eps]; rw [symPart_smul]; congr 1
        split_ifs <;> (dsimp only [g]; split_ifs; exact symPart_symGrad _ _ _; ext i j; simp [symPart])
      rw [hsym_h] at hcs
      have ham := two_mul_le_add_sq (Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
        (Real.sqrt (frobNormSq (h_eps x)))
      rw [Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at ham
      have hC0_nn : 0 ≤ CE.C₀ := le_of_lt (lt_of_lt_of_le CE.hc₀ CE.hC₀)
      have hprod_nn : 0 ≤ CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (h_eps x)) :=
        mul_nonneg (mul_nonneg hC0_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hmul : 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (h_eps x))) ≤
          CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) + frobNormSq (h_eps x)) := by
        calc 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (h_eps x)))
            = CE.C₀ * (2 * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (h_eps x))) := by ring
          _ ≤ CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
              frobNormSq (h_eps x)) := mul_le_mul_of_nonneg_left ham hC0_nn
      linarith
    have hI_sub : I = ∫ x in Metric.ball 0 1 \ D.P0,
        frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x) := by
      have h1 : I = I - 0 := by ring
      have hzero' : (∫ x in Metric.ball 0 1 \ D.P0,
          frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (h_eps x)) = 0 := hzero
      rw [h1, ← hzero']; dsimp only [I]
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun hBP0_open.measurableSet fun x _ => ?_
      have hsub : symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x =
          symGrad φ_test (Metric.ball 0 1 \ D.P0) x + (-1 : ℝ) • h_eps x := by ext i j; simp [sub_eq_add_neg]
      rw [hsub, frobInner_add_right, frobInner_smul_right (-1 : ℝ)]; ring
    -- Apply Cauchy-Schwarz in L²(B_1 \ P0)!
    set A_int := ∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
    set B_int := (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x)) +
                 (∫ x : Euc N, frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x))
    have hA_nn : 0 ≤ A_int := integral_nonneg fun _ => frobNormSq_nonneg _
    have hB_nn : 0 ≤ B_int := add_nonneg (integral_nonneg fun _ => frobNormSq_nonneg _) (integral_nonneg fun _ => frobNormSq_nonneg _)
    -- For every t > 0: |I| ≤ (CE.C₀ / 2) * (t * A_int + t⁻¹ * B_int)
    have hAB_t : ∀ t : ℝ, 0 < t → |I| ≤ (CE.C₀ / 2) * (t * A_int + t⁻¹ * B_int) := fun t ht => by
      have hB_int_ge : (∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)) ≤ B_int := by
        have hdom_B : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x) +
            frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)) volume := by
          have hp_int : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x)) volume := by
            have h1 : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀))) volume :=
              (((hg_int.comp_add_right (ε • D.ν₀)).comp_smul (ne_of_gt hc_pos)).const_mul ((1 + 3 * ε) ^ 2)).congr
                (ae_of_all _ fun x => (frobNormSq_smul _ _).symm)
            refine ((h1.const_mul 2).add (hg_int.const_mul 2)).mono' ?_ (ae_of_all _ fun x => ?_)
            · have hqmp_p : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x + ε • D.ν₀) volume volume :=
                qmp_affine_right (ε • D.ν₀) (ne_of_gt hc_pos)
              unfold frobNormSq frobInner
              exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
                ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_p).const_mul (1 + 3 * ε)).sub (hg_aesm i j)).mul
                ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_p).const_mul (1 + 3 * ε)).sub (hg_aesm i j))
            · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
              have hle := frobNormSq_add_le ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀)) ((-1 : ℝ) • g x)
              rw [frobNormSq_smul (-1 : ℝ) (g x)] at hle
              have heq : (1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) + (-1 : ℝ) • g x =
                  (1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x := by ext i j; simp [sub_eq_add_neg]
              rw [heq] at hle; linarith
          have hm_int : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)) volume := by
            have h1 : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀))) volume := by
              have h2 : Integrable (fun x => frobNormSq (g ((1 + 3 * ε) • x - ε • D.ν₀))) volume := by
                have heq : (fun x => frobNormSq (g ((1 + 3 * ε) • x - ε • D.ν₀))) =
                    fun x => frobNormSq (g ((1 + 3 * ε) • x + -(ε • D.ν₀))) := by ext x; rw [sub_eq_add_neg]
                rw [heq]; exact (hg_int.comp_add_right (-(ε • D.ν₀))).comp_smul (ne_of_gt hc_pos)
              exact (h2.const_mul ((1 + 3 * ε) ^ 2)).congr (ae_of_all _ fun x => (frobNormSq_smul _ _).symm)
            refine ((h1.const_mul 2).add (hg_int.const_mul 2)).mono' ?_ (ae_of_all _ fun x => ?_)
            · have hqmp_m : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) volume volume := by
                have heq : (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) = fun x => (1 + 3 * ε) • x + -(ε • D.ν₀) := by ext x; rw [sub_eq_add_neg]
                rw [heq]; exact qmp_affine_right (-(ε • D.ν₀)) (ne_of_gt hc_pos)
              unfold frobNormSq frobInner
              exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
                ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_m).const_mul (1 + 3 * ε)).sub (hg_aesm i j)).mul
                ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_m).const_mul (1 + 3 * ε)).sub (hg_aesm i j))
            · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
              have hle := frobNormSq_add_le ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀)) ((-1 : ℝ) • g x)
              rw [frobNormSq_smul (-1 : ℝ) (g x)] at hle
              have heq : (1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) + (-1 : ℝ) • g x =
                  (1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x := by ext i j; simp [sub_eq_add_neg]
              rw [heq] at hle; linarith
          exact hp_int.add hm_int
        have hstep : (∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)) ≤
            ∫ x in Metric.ball 0 1 \ D.P0, (frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x) +
              frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => frobNormSq_nonneg _) hdom_B.integrableOn
            ((ae_restrict_iff' hBP0_open.measurableSet).mpr (ae_of_all _ fun x hx => ?_))
          dsimp only
          have hgx : g x = symGrad φ_test (Metric.ball 0 1 \ D.P0) x := by simp only [g, hx, ↓reduceIte]
          rw [← hgx]
          have hrev : ∀ A B : Mat N, frobNormSq (A - B) = frobNormSq (B - A) := fun A B => by
            unfold frobNormSq frobInner; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              simp only [Matrix.sub_apply]; ring
          rw [hrev]; dsimp only [h_eps]
          split_ifs <;> linarith [frobNormSq_nonneg ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x),
            frobNormSq_nonneg ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)]
        have hstep2 := setIntegral_le_integral (s := Metric.ball 0 1 \ D.P0) hdom_B (ae_of_all _ fun _ => add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
        -- Split integral_add of hdom_B
        have hp_int : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x)) volume := by
          refine hdom_B.mono' ?_ (ae_of_all _ fun x => ?_)
          · have hqmp_p : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x + ε • D.ν₀) volume volume :=
              qmp_affine_right (ε • D.ν₀) (ne_of_gt hc_pos)
            unfold frobNormSq frobInner
            exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
              ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_p).const_mul (1 + 3 * ε)).sub (hg_aesm i j)).mul
              ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_p).const_mul (1 + 3 * ε)).sub (hg_aesm i j))
          · rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]; linarith [frobNormSq_nonneg ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)]
        have hm_int : Integrable (fun x => frobNormSq ((1 + 3 * ε) • g ((1 + 3 * ε) • x - ε • D.ν₀) - g x)) volume := by
          refine hdom_B.mono' ?_ (ae_of_all _ fun x => ?_)
          · have hqmp_m : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) volume volume := by
              have heq : (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) = fun x => (1 + 3 * ε) • x + -(ε • D.ν₀) := by ext x; rw [sub_eq_add_neg]
              rw [heq]; exact qmp_affine_right (-(ε • D.ν₀)) (ne_of_gt hc_pos)
            unfold frobNormSq frobInner
            exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
              ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_m).const_mul (1 + 3 * ε)).sub (hg_aesm i j)).mul
              ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_m).const_mul (1 + 3 * ε)).sub (hg_aesm i j))
          · rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]; linarith [frobNormSq_nonneg ((1 + 3 * ε) • g ((1 + 3 * ε) • x + ε • D.ν₀) - g x)]
        rw [integral_add hp_int hm_int] at hstep2
        exact le_trans hstep hstep2
      have hdiff_int : IntegrableOn (fun x => frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x))
          (Metric.ball 0 1 \ D.P0) volume := by
        refine ((hφ_int.const_mul 2).add (hheps_int.integrableOn.const_mul 2)).mono' ?_ (ae_of_all _ fun x => ?_)
        · have h1 : ∀ i j : Fin N, AEStronglyMeasurable (fun x => symGrad φ_test (Metric.ball 0 1 \ D.P0) x i j)
              (volume.restrict (Metric.ball 0 1 \ D.P0)) := fun i j => by
            have hG : LocallyIntegrableOn (fun x => weakGrad φ_test (Metric.ball 0 1 \ D.P0) x i j) (Metric.ball 0 1 \ D.P0) volume := by
              unfold weakGrad; simp only [hφ_w12, ↓reduceDIte]; exact (Classical.choose_spec hφ_w12).1.2.1 i j
            have hG' : LocallyIntegrableOn (fun x => weakGrad φ_test (Metric.ball 0 1 \ D.P0) x j i) (Metric.ball 0 1 \ D.P0) volume := by
              unfold weakGrad; simp only [hφ_w12, ↓reduceDIte]; exact (Classical.choose_spec hφ_w12).1.2.1 j i
            have heq : (fun x => symGrad φ_test (Metric.ball 0 1 \ D.P0) x i j) =
                fun x => (1 / 2 : ℝ) * (weakGrad φ_test (Metric.ball 0 1 \ D.P0) x i j +
                  weakGrad φ_test (Metric.ball 0 1 \ D.P0) x j i) := by ext x; simp [symGrad, symPart, smul_eq_mul]
            rw [heq]; exact (hG.aestronglyMeasurable.add hG'.aestronglyMeasurable).const_mul (1 / 2)
          have h2 : ∀ i j : Fin N, AEStronglyMeasurable (fun x => h_eps x i j)
              (volume.restrict (Metric.ball 0 1 \ D.P0)) := fun i j => by
            have hmeas_pos : MeasurableSet { x : Euc N | 0 < lastCoord hN (D.Q x) } := (isOpen_lt continuous_const hlast_cont).measurableSet
            have hqmp_p : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x + ε • D.ν₀) volume volume :=
                qmp_affine_right (ε • D.ν₀) (ne_of_gt hc_pos)
            have hqmp_m : QuasiMeasurePreserving (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) volume volume := by
                have heq : (fun x : Euc N => (1 + 3 * ε) • x - ε • D.ν₀) = fun x => (1 + 3 * ε) • x + -(ε • D.ν₀) := by ext x; rw [sub_eq_add_neg]
                rw [heq]; exact qmp_affine_right (-(ε • D.ν₀)) (ne_of_gt hc_pos)
            have heq : (fun x => h_eps x i j) =
                { x : Euc N | 0 < lastCoord hN (D.Q x) }.indicator (fun x => (1 + 3 * ε) * g ((1 + 3 * ε) • x + ε • D.ν₀) i j) +
                ({ x : Euc N | 0 < lastCoord hN (D.Q x) }ᶜ).indicator (fun x => (1 + 3 * ε) * g ((1 + 3 * ε) • x - ε • D.ν₀) i j) := by
              ext x; dsimp only [h_eps]; by_cases hx : 0 < lastCoord hN (D.Q x) <;> simp [hx, Matrix.smul_apply, smul_eq_mul]
            rw [heq]
            exact (((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_p).const_mul (1 + 3 * ε)).indicator hmeas_pos).add
              ((((hg_aesm i j).comp_quasiMeasurePreserving hqmp_m).const_mul (1 + 3 * ε)).indicator hmeas_pos.compl)).restrict
          unfold frobNormSq frobInner
          exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
            ((h1 i j).sub (h2 i j)).mul ((h1 i j).sub (h2 i j))
        · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
          have hle := frobNormSq_add_le (symGrad φ_test (Metric.ball 0 1 \ D.P0) x) ((-1 : ℝ) • h_eps x)
          rw [frobNormSq_smul] at hle
          have heq : symGrad φ_test (Metric.ball 0 1 \ D.P0) x + (-1 : ℝ) • h_eps x =
              symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x := by ext i j; simp [sub_eq_add_neg]
          rw [heq] at hle; linarith
      have hpoint_abs : ∀ x : Euc N,
          |frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
            (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)| ≤
          (CE.C₀ / 2) * (t * frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
            t⁻¹ * frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)) := fun x => by
        have hcs := frobInner_CE_abs_le CE (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
          (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)
        rw [symPart_symGrad] at hcs
        have hsym_sub : symPart (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x) =
            symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x := by
          rw [symPart_sub, symPart_symGrad]; congr 1
          dsimp only [h_eps]; rw [symPart_smul]; congr 1
          split_ifs <;> (dsimp only [g]; split_ifs; exact symPart_symGrad _ _ _; ext i j; simp [symPart])
        rw [hsym_sub] at hcs
        have ham := two_mul_le_add_sq (Real.sqrt t * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
          (Real.sqrt t⁻¹ * Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)))
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ht), Real.sq_sqrt (inv_nonneg.mpr (le_of_lt ht)),
            Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at ham
        have hmul_rt : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
          rw [← Real.sqrt_mul (le_of_lt ht), mul_inv_cancel₀ (ne_of_gt ht), Real.sqrt_one]
        have hprod : 2 * (Real.sqrt t * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))) *
            (Real.sqrt t⁻¹ * Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x))) =
            2 * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)) := by
          calc 2 * (Real.sqrt t * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))) *
                (Real.sqrt t⁻¹ * Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)))
              = 2 * (Real.sqrt t * Real.sqrt t⁻¹) * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
                Real.sqrt (frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)) := by ring
            _ = _ := by rw [hmul_rt, mul_one]
        nlinarith
      rw [hI_sub]
      calc |∫ x in Metric.ball 0 1 \ D.P0,
            frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
              (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)|
          ≤ ∫ x in Metric.ball 0 1 \ D.P0,
              |frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
                (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Metric.ball 0 1 \ D.P0,
              (CE.C₀ / 2) * (t * frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
                t⁻¹ * frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (((hu_lim.2.const_mul t).add (hdiff_int.const_mul t⁻¹)).const_mul (CE.C₀ / 2))
              (ae_of_all _ hpoint_abs)
        _ = (CE.C₀ / 2) * (t * A_int + t⁻¹ * ∫ x in Metric.ball 0 1 \ D.P0,
              frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x - h_eps x)) := by
            rw [integral_const_mul, integral_add (hu_lim.2.const_mul t) (hdiff_int.const_mul t⁻¹),
                integral_const_mul, integral_const_mul]
        _ ≤ (CE.C₀ / 2) * (t * A_int + t⁻¹ * B_int) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB_int_ge (by positivity))) (by positivity)
    -- Optimize t: if A_int = 0 or B_int = 0, send t → ∞ or 0; otherwise t = √(B_int / A_int)!
    by_cases hA0 : A_int = 0
    · by_cases hB0 : B_int = 0
      · have := hAB_t 1 zero_lt_one; rw [hA0, hB0] at this; simp at this; rw [this, abs_zero]; positivity
      · have hB_pos : 0 < B_int := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hI0 : |I| = 0 := le_antisymm (le_of_forall_pos_le_add fun δ hδ => by
          have h1 := hAB_t ((CE.C₀ / 2) * B_int / δ + 1) (by positivity)
          rw [hA0, mul_zero, zero_add] at h1
          have h2 : (CE.C₀ / 2) * (((CE.C₀ / 2) * B_int / δ + 1)⁻¹ * B_int) ≤ δ := by
            have hd_pos : 0 < (CE.C₀ / 2) * B_int / δ + 1 := by positivity
            have hle : (CE.C₀ / 2) * B_int / δ ≤ (CE.C₀ / 2) * B_int / δ + 1 := by linarith
            have hinv := inv_anti₀ (by positivity) hle
            have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (CE.C₀ / 2) * B_int)
            have hrhs : (CE.C₀ / 2) * B_int * ((CE.C₀ / 2) * B_int / δ)⁻¹ = δ := by
              field_simp [ne_of_gt hC0_pos, ne_of_gt hB_pos, ne_of_gt hδ]
            linarith
          linarith) (abs_nonneg _)
        rw [hI0]; positivity
    · have hA_pos : 0 < A_int := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      by_cases hB0 : B_int = 0
      · have hI0 : |I| = 0 := le_antisymm (le_of_forall_pos_le_add fun δ hδ => by
          have h1 := hAB_t (δ / ((CE.C₀ / 2) * A_int + 1)) (by positivity)
          rw [hB0, mul_zero, add_zero] at h1
          have h2 : (CE.C₀ / 2) * (δ / ((CE.C₀ / 2) * A_int + 1) * A_int) ≤ δ := by
            have hden : 0 < (CE.C₀ / 2) * A_int + 1 := by positivity
            have heq : CE.C₀ / 2 * (δ / (CE.C₀ / 2 * A_int + 1) * A_int) =
                (CE.C₀ / 2 * A_int * δ) / (CE.C₀ / 2 * A_int + 1) := by ring
            rw [heq, div_le_iff₀ hden]; nlinarith
          linarith) (abs_nonneg _)
        rw [hI0]; positivity
      · have hB_pos : 0 < B_int := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have h1 := hAB_t (Real.sqrt (B_int / A_int)) (Real.sqrt_pos.mpr (div_pos hB_pos hA_pos))
        have hsimp : (CE.C₀ / 2) * (Real.sqrt (B_int / A_int) * A_int + (Real.sqrt (B_int / A_int))⁻¹ * B_int) =
            CE.C₀ * Real.sqrt A_int * Real.sqrt B_int := by
          rw [Real.sqrt_div hB_nn, inv_div]
          have hA_sq : Real.sqrt A_int * Real.sqrt A_int = A_int := Real.mul_self_sqrt hA_nn
          have hB_sq : Real.sqrt B_int * Real.sqrt B_int = B_int := Real.mul_self_sqrt hB_nn
          have hA_ne : Real.sqrt A_int ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
          have hB_ne : Real.sqrt B_int ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB_pos)
          field_simp [hA_ne, hB_ne]; nlinarith
        rwa [hsimp] at h1
  exact tendsto_nhds_unique tendsto_const_nhds hI_tend

set_option maxHeartbeats 1200000 in
/-- Helper for Step 2a: for a smooth cutoff `χ ∈ C_c^∞(B(0, 9/10))` supported strictly away from
`P_0` where `D.u' k - a_seq k → u_lim` strongly in `L^2(tsupport χ)`, we have strong `L^2`
convergence of strains `e(D.u' k) → e(u_lim)` on `{ x | χ x = 1 }`. -/
private lemma energy_decay_step2a_cutoff {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext)
    (u_lim : Euc N → Euc N) (hu_lim : InLD u_lim (Metric.ball 0 1 \ D.P0))
    (hu_lim_le1 : (∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤ 1)
    (hEL : ∀ φ_test : Euc N → Euc N, InW12Loc φ_test (Metric.ball 0 1 \ D.P0) →
      (∀ x, x ∉ Metric.ball 0 (9 / 10) → φ_test x = 0) →
      IntegrableOn (fun x => frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x))
        (Metric.ball 0 1 \ D.P0) volume →
      (∫ x in Metric.ball 0 1 \ D.P0,
        frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) = 0)
    (χ : Euc N → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_bd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ_supp : tsupport χ ⊆ Metric.ball (0 : Euc N) (9 / 10) ∩ { x | δ / 2 < |lastCoord hN (D.Q x)| })
    (a_seq : ℕ → AffineMapN N) (ha_rig : ∀ k, (a_seq k).IsRigid)
    (hL2 : Tendsto (fun k => ∫ x in tsupport χ, ‖(D.u' k x - (a_seq k).eval x) - u_lim x‖ ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in { y : Euc N | χ y = 1 },
      frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                  symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) atTop (𝓝 0) := by
  have hlast_cont : Continuous (fun x : Euc N => lastCoord hN (D.Q x)) := by
    have heq : (fun x : Euc N => lastCoord hN (D.Q x)) = fun x => inner ℝ x D.ν₀ :=
      funext D.lastCoord_Q_eq_inner
    rw [heq]; fun_prop
  by_cases hδ_ge : 2 ≤ δ
  · have hemp : { y : Euc N | χ y = 1 } = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h1
      have hts := hχ_supp (subset_tsupport χ (show χ x ≠ 0 by rw [h1]; norm_num))
      have hxl : δ / 2 < |lastCoord hN (D.Q x)| := hts.2
      have hx_norm : ‖x‖ < 9 / 10 := by simpa [Metric.mem_ball] using hts.1
      have hν : ‖D.ν₀‖ = 1 := by simpa [Metric.mem_sphere] using D.hν₀_sph
      have hle : |lastCoord hN (D.Q x)| < 9 / 10 := by
        rw [D.lastCoord_Q_eq_inner]
        exact lt_of_le_of_lt (abs_real_inner_le_norm x D.ν₀) (by rw [hν, mul_one]; exact hx_norm)
      linarith
    rw [hemp]; simp
  push Not at hδ_ge
  have hP0_cl : IsClosed D.P0 := isClosed_eq hlast_cont continuous_const
  have hBP0_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.P0) := Metric.isOpen_ball.sdiff hP0_cl
  let V : Set (Euc N) := Metric.ball (0 : Euc N) (19 / 20) ∩ { x | δ / 3 < |lastCoord hN (D.Q x)| }
  have hV_open : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const hlast_cont.abs)
  have hts_sub_V : tsupport χ ⊆ V := fun x hx =>
    ⟨Metric.ball_subset_ball (by norm_num) (hχ_supp hx).1, by
      have hxl : δ / 2 < |lastCoord hN (D.Q x)| := (hχ_supp hx).2
      change δ / 3 < |lastCoord hN (D.Q x)|; linarith⟩
  have hV_sub_P0 : V ⊆ Metric.ball (0 : Euc N) 1 \ D.P0 := fun x hx =>
    ⟨Metric.ball_subset_ball (by norm_num) hx.1, fun hP => by
      have h0 : lastCoord hN (D.Q x) = 0 := hP
      have hgt : δ / 3 < |lastCoord hN (D.Q x)| := hx.2
      rw [h0, abs_zero] at hgt; linarith⟩
  obtain ⟨Md, hMd⟩ := hχ_cs.exists_bound_of_continuousOn (hχ_cd.continuous_fderiv (by simp)).continuousOn
  let Bd : ℝ := max Md 0
  have hBd : ∀ x ∈ tsupport χ, ‖fderiv ℝ χ x‖ ≤ Bd := fun x hx => le_trans (hMd x hx) (le_max_left _ _)
  have hBd_nn : 0 ≤ Bd := le_max_right _ _
  have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
  -- Define error bound going to 0!
  let errL2 : ℕ → ℝ := fun k => (N : ℝ) * Bd ^ 2 * ∫ x in tsupport χ, ‖(D.u' k x - (a_seq k).eval x) - u_lim x‖ ^ 2
  have herrL2_nn : ∀ k, 0 ≤ errL2 k := fun k =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have herrL2_tend : Tendsto errL2 atTop (𝓝 0) := by
    simpa [errL2] using hL2.const_mul ((N : ℝ) * Bd ^ 2)
  have hC_bound_tend : Tendsto (fun k =>
      CE.c₀⁻¹ * (4 * CE.C₀ * Real.sqrt (errL2 k) + CE.C₀ * errL2 k +
        (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k => Real.sqrt (errL2 k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp herrL2_tend
    have h1 := ((hsqrt.const_mul (4 * CE.C₀)).add (herrL2_tend.const_mul CE.C₀)).add D.eta_h_div_ω_tendsto_zero
    simpa using h1.const_mul CE.c₀⁻¹
  refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun _ => frobNormSq_nonneg _) ?_ hC_bound_tend
  have hev_τ : ∀ᶠ k in atTop, D.τ k < δ / 4 := by
    have := (Metric.tendsto_nhds.mp D.τ_tendsto_zero) (δ / 4) (by positivity)
    filter_upwards [this] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.rescaled_props k).2.1] at hk; exact hk
  have hev_β : ∀ᶠ k in atTop, betaK (D.Ms k).K (D.xs k) (D.rs k) ≤ 1 / 2 := by
    have := (Metric.tendsto_nhds.mp D.hβ_tend) (1 / 2) (by norm_num)
    filter_upwards [this] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (betaK_nonneg hN (D.hrs k) (D.hxs k))] at hk; linarith
  filter_upwards [hev_τ, hev_β] with k hτk hβk
  have hprops := D.rescaled_props k
  have hBE'_open : IsOpen (Metric.ball (0 : Euc N) 1 \ D.E' k) :=
    isOpen_sdiff_relClosed Metric.isOpen_ball hprops.1
  have hV_sub_Ek : V ⊆ Metric.ball (0 : Euc N) 1 \ D.E' k := fun x hx =>
    ⟨Metric.ball_subset_ball (by norm_num) hx.1, fun hE => by
      have hgt : δ / 3 < |lastCoord hN (D.Q x)| := hx.2
      linarith [hprops.2.2.1 x hE]⟩
  -- Define w_k := u_lim + a_seq k - D.u' k, and φ_k := χ • w_k (extended by 0 outside V)
  let w_k : Euc N → Euc N := fun x => (u_lim x + (a_seq k).eval x) + (-1 : ℝ) • D.u' k x
  let φ_k : Euc N → Euc N := fun x => χ x • w_k x
  have hwk_w12 : InW12Loc w_k V ∧
      (∀ᵐ x ∂(volume.restrict V), symGrad w_k V x =
        symGrad u_lim (Metric.ball 0 1 \ D.P0) x - symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) := by
    have hu_V := inW12Loc_mono hV_sub_P0 hu_lim.1
    have huk_V := inW12Loc_mono hV_sub_Ek hprops.2.2.2.1.1
    have ha_V := inW12Loc_rigid (a_seq k) (ha_rig k) hV_open
    have h1 := inW12Loc_add_smul hV_open hu_V ha_V.1 1
    have h1' : InW12Loc (fun x => u_lim x + (a_seq k).eval x) V ∧
        ∀ᵐ x ∂(volume.restrict V), symGrad (fun y => u_lim y + (a_seq k).eval y) V x = symGrad u_lim V x := by
      simp only [one_smul] at h1
      refine ⟨h1.1, ?_⟩
      filter_upwards [h1.2, ha_V.2] with x hx1 hx2; rw [hx1, hx2, add_zero]
    have h2 := inW12Loc_add_smul hV_open h1'.1 huk_V (-1)
    refine ⟨h2.1, ?_⟩
    have hwg_u := weakGrad_eq_ae_on_open hV_open subset_rfl hV_sub_P0 hu_V hu_lim.1 (ae_of_all _ fun _ => rfl)
    have hwg_uk := weakGrad_eq_ae_on_open hV_open subset_rfl hV_sub_Ek huk_V hprops.2.2.2.1.1 (ae_of_all _ fun _ => rfl)
    filter_upwards [h2.2, h1'.2, hwg_u, hwg_uk] with x hx2 hx1 hxu hxuk
    rw [hx2, hx1]; unfold symGrad; rw [hxu, hxuk]
    ext i j; simp [sub_eq_add_neg]
  have hφk_V := inW12Loc_mul_smooth hV_open hχ_cd hwk_w12.1
  -- Extend φ_k ∈ InW12Loc V to ANY open O ⊇ V (since tsupport χ ⊆ V, φ_k vanishes outside tsupport χ!)
  have hφk_ext : ∀ (O : Set (Euc N)), IsOpen O → V ⊆ O →
      InW12Loc φ_k O ∧
      (∀ᵐ x ∂(volume.restrict V), symGrad φ_k O x = symGrad φ_k V x) ∧
      (∀ᵐ x ∂(volume.restrict (O \ tsupport χ)), symGrad φ_k O x = 0) := by
    intro O hO hVO
    obtain ⟨GV, ⟨hGV_u, hGV_G, hGV_w⟩, hGV_c⟩ := hφk_V.1
    have hGV_zero_out : ∀ᵐ x ∂(volume.restrict (V \ tsupport χ)), GV x = 0 := by
      have hopen : IsOpen (V \ tsupport χ) := hV_open.sdiff (isClosed_tsupport χ)
      have h1 := weakGrad_eq_ae_on_open hopen sdiff_subset subset_rfl hφk_V.1 (inW12Loc_zero _)
        ((ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx.2, zero_smul]))
      have h2 := weakGrad_unique_ae hV_open ⟨hGV_u, hGV_G, hGV_w⟩ hφk_V.1
      have h3 := weakGrad_unique_ae hopen (⟨locallyIntegrableOn_const 0, fun _ _ => locallyIntegrableOn_const 0,
        fun _ _ _ _ => by simp⟩ : HasWeakDerivOn (fun _ : Euc N => (0 : Euc N)) (fun _ => 0) _) (inW12Loc_zero _)
      filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset sdiff_subset h2, h3] with x hx1 hx2 hx3
      rw [← hx2, hx1, hx3]
    let GO : Euc N → Mat N := fun x => if x ∈ tsupport χ then GV x else 0
    have hGO_eq_V : ∀ᵐ x ∂(volume.restrict V), GO x = GV x := by
      rw [ae_restrict_iff' hV_open.measurableSet]
      have hae := (ae_restrict_iff' (hV_open.sdiff (isClosed_tsupport χ)).measurableSet).mp hGV_zero_out
      filter_upwards [hae] with x hx hxV
      dsimp only [GO]; split_ifs with hts
      · rfl
      · exact (hx ⟨hxV, hts⟩).symm
    have hGO_weak : HasWeakDerivOn φ_k GO O := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        by_cases hxV : x ∈ V
        · have hnhds : 𝓝[V] x = 𝓝[O] x := by
            rw [← inter_eq_right.mpr hVO, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hV_open.mem_nhds hxV))]
          obtain ⟨s, hs, hint⟩ := hGV_u x hxV
          exact ⟨s, hnhds ▸ hs, hint⟩
        · have hxout : x ∈ O \ tsupport χ := ⟨hx, fun h => hxV (hts_sub_V h)⟩
          have hopen : IsOpen (O \ tsupport χ) := hO.sdiff (isClosed_tsupport χ)
          refine ⟨O \ tsupport χ, nhdsWithin_le_nhds (hopen.mem_nhds hxout), ?_⟩
          exact integrableOn_zero.congr_fun (fun y hy => by
            change (0 : Euc N) = χ y • w_k y; rw [image_eq_zero_of_notMem_tsupport hy.2, zero_smul]) hopen.measurableSet
      · intro i j x hx
        by_cases hxV : x ∈ V
        · have hnhds : 𝓝[V] x = 𝓝[O] x := by
            rw [← inter_eq_right.mpr hVO, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hV_open.mem_nhds hxV))]
          obtain ⟨s, hs, hint⟩ := hGV_G i j x hxV
          refine ⟨s ∩ V, Filter.inter_mem (hnhds ▸ hs) (nhdsWithin_le_nhds (hV_open.mem_nhds hxV)), ?_⟩
          exact (hint.mono_set inter_subset_left).congr_fun_ae
            (ae_restrict_of_ae_restrict_of_subset inter_subset_right
              (by filter_upwards [hGO_eq_V] with y hy; rw [hy]))
        · have hxout : x ∈ O \ tsupport χ := ⟨hx, fun h => hxV (hts_sub_V h)⟩
          have hopen : IsOpen (O \ tsupport χ) := hO.sdiff (isClosed_tsupport χ)
          refine ⟨O \ tsupport χ, nhdsWithin_le_nhds (hopen.mem_nhds hxout), ?_⟩
          exact integrableOn_zero.congr_fun (fun y hy => by simp [GO, hy.2]) hopen.measurableSet
      · intro ψ ⟨hψ_cd, hψ_cs, hψ_sub⟩ i j
        let br : ContDiffBump (0 : Euc N) := ⟨9 / 10, 37 / 40, by norm_num, by norm_num⟩
        let bs2 : ContDiffBump (4 : ℝ) := ⟨4 - (δ / 2) ^ 2, 4 - (5 * δ / 12) ^ 2, by nlinarith, by nlinarith⟩
        let η : Euc N → ℝ := fun x => br x * bs2 ((lastCoord hN (D.Q x)) ^ 2)
        have hη_cd : ContDiff ℝ ∞ η := by
          have hsq_cd : ContDiff ℝ ∞ (fun x : Euc N => (lastCoord hN (D.Q x)) ^ 2) := by
            have hlin : ContDiff ℝ ∞ (fun x : Euc N => lastCoord hN (D.Q x)) := by
              have heq : (fun x : Euc N => lastCoord hN (D.Q x)) = fun x => inner ℝ D.ν₀ x := by
                ext x; rw [D.lastCoord_Q_eq_inner, real_inner_comm]
              rw [heq]
              exact (innerSL ℝ D.ν₀).contDiff
            exact hlin.pow 2
          exact br.contDiff.mul (bs2.contDiff.comp hsq_cd)
        have hη_one : ∀ x ∈ Metric.ball (0 : Euc N) (9 / 10) ∩ { x | δ / 2 < |lastCoord hN (D.Q x)| }, η x = 1 := by
          intro x ⟨hxB, hxl⟩
          have hbr1 : br x = 1 := br.one_of_mem_closedBall (Metric.ball_subset_closedBall hxB)
          have hx_lt1 : |lastCoord hN (D.Q x)| < 1 := by
            rw [D.lastCoord_Q_eq_inner]
            have hν : ‖D.ν₀‖ = 1 := by simpa [Metric.mem_sphere] using D.hν₀_sph
            have hx9 : ‖x‖ < 9 / 10 := by simpa [Metric.mem_ball] using hxB
            exact lt_of_le_of_lt (abs_real_inner_le_norm x D.ν₀) (by rw [hν, mul_one]; linarith)
          have hsq_lt4 : (lastCoord hN (D.Q x)) ^ 2 ≤ 4 := by
            have : (lastCoord hN (D.Q x)) ^ 2 = |lastCoord hN (D.Q x)| ^ 2 := (sq_abs _).symm
            nlinarith [abs_nonneg (lastCoord hN (D.Q x))]
          have hsq_gt : (δ / 2) ^ 2 < (lastCoord hN (D.Q x)) ^ 2 := by
            have : (lastCoord hN (D.Q x)) ^ 2 = |lastCoord hN (D.Q x)| ^ 2 := (sq_abs _).symm
            rw [this]; exact pow_lt_pow_left₀ hxl (by positivity) (by norm_num)
          have hbs1 : bs2 ((lastCoord hN (D.Q x)) ^ 2) = 1 := by
            refine bs2.one_of_mem_closedBall ?_
            rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith)]
            dsimp only [bs2]; linarith
          dsimp only [η]; rw [hbr1, hbs1, mul_one]
        have hη_supp : tsupport η ⊆ V := by
          have hsub_cl : tsupport η ⊆ Metric.closedBall (0 : Euc N) (37 / 40) ∩ { x | 5 * δ / 12 ≤ |lastCoord hN (D.Q x)| } := by
            refine closure_minimal (fun x hx => ?_) (isClosed_closedBall.inter (isClosed_le continuous_const hlast_cont.abs))
            have hbr_nz : br x ≠ 0 := fun h => hx (by simp [η, h])
            have hbs_nz : bs2 ((lastCoord hN (D.Q x)) ^ 2) ≠ 0 := fun h => hx (by simp [η, h])
            have hx1 : x ∈ Metric.closedBall (0 : Euc N) (37 / 40) :=
              Metric.ball_subset_closedBall (br.support_eq ▸ hbr_nz)
            have hx_lt1 : |lastCoord hN (D.Q x)| < 1 := by
              rw [D.lastCoord_Q_eq_inner]
              have hν : ‖D.ν₀‖ = 1 := by simpa [Metric.mem_sphere] using D.hν₀_sph
              have hxle : ‖x‖ ≤ 37 / 40 := by simpa [Metric.mem_closedBall] using hx1
              exact lt_of_le_of_lt (abs_real_inner_le_norm x D.ν₀) (by rw [hν, mul_one]; linarith)
            have hdist_lt : dist ((lastCoord hN (D.Q x)) ^ 2) 4 < 4 - (5 * δ / 12) ^ 2 := by
              have : (lastCoord hN (D.Q x)) ^ 2 ∈ Function.support bs2 := hbs_nz
              rw [bs2.support_eq, Metric.mem_ball] at this; exact this
            rw [Real.dist_eq, abs_of_nonpos (by
              have : (lastCoord hN (D.Q x)) ^ 2 = |lastCoord hN (D.Q x)| ^ 2 := (sq_abs _).symm
              nlinarith [abs_nonneg (lastCoord hN (D.Q x))])] at hdist_lt
            have hsq_gt : (5 * δ / 12) ^ 2 < |lastCoord hN (D.Q x)| ^ 2 := by
              rw [sq_abs]; linarith
            have hx2 : 5 * δ / 12 ≤ |lastCoord hN (D.Q x)| := by
              by_contra hlt; push Not at hlt
              have := pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hlt) 2
              linarith
            exact ⟨hx1, hx2⟩
          exact hsub_cl.trans fun x ⟨hx1, hx2⟩ => ⟨Metric.closedBall_subset_ball (by norm_num) hx1, by
            have hx2' : 5 * δ / 12 ≤ |lastCoord hN (D.Q x)| := hx2
            change δ / 3 < |lastCoord hN (D.Q x)|; linarith⟩
        let ψ1 : Euc N → ℝ := fun x => η x * ψ x
        have hψ1_test : IsSmoothTestFun V ψ1 :=
          ⟨hη_cd.mul hψ_cd, hψ_cs.mul_left, (tsupport_mul_subset_left).trans hη_supp⟩
        have hw := hGV_w ψ1 hψ1_test i j
        have hfd_eq : ∀ x ∈ tsupport χ, fderiv ℝ ψ1 x = fderiv ℝ ψ x := fun x hx => by
          have hopen : IsOpen (Metric.ball (0 : Euc N) (9 / 10) ∩ { y | δ / 2 < |lastCoord hN (D.Q y)| }) :=
            Metric.isOpen_ball.inter (isOpen_lt continuous_const hlast_cont.abs)
          have hev : ψ1 =ᶠ[𝓝 x] ψ := Filter.eventually_of_mem (hopen.mem_nhds (hχ_supp hx)) fun y hy => by
            dsimp only [ψ1]; rw [hη_one y hy, one_mul]
          exact hev.fderiv_eq
        have hlhs : (∫ x in O, φ_k x i * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =
            ∫ x in V, φ_k x i * fderiv ℝ ψ1 x (EuclideanSpace.single j 1) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (fun x hx => by
                have hnot : x ∉ tsupport χ := fun h => hx (hVO (hts_sub_V h))
                simp [φ_k, image_eq_zero_of_notMem_tsupport hnot]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun x hx => by
                have hnot : x ∉ tsupport χ := fun h => hx (hts_sub_V h)
                simp [φ_k, image_eq_zero_of_notMem_tsupport hnot])]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          by_cases hts : x ∈ tsupport χ
          · rw [hfd_eq x hts]
          · simp [φ_k, image_eq_zero_of_notMem_tsupport hts]
        have hrhs : (∫ x in O, GO x i j * ψ x) = ∫ x in V, GV x i j * ψ1 x := by
          have h1 : (∫ x in O, GO x i j * ψ x) = ∫ x in V, GO x i j * ψ x := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (fun x hx => by
                  have hnot : x ∉ tsupport χ := fun h => hx (hVO (hts_sub_V h))
                  simp [GO, hnot]),
                setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun x hx => by
                  have hnot : x ∉ tsupport χ := fun h => hx (hts_sub_V h)
                  simp [GO, hnot])]
          rw [h1]
          refine setIntegral_congr_ae hV_open.measurableSet ?_
          have hae := (ae_restrict_iff' (hV_open.sdiff (isClosed_tsupport χ)).measurableSet).mp hGV_zero_out
          filter_upwards [hae] with x hx hxV
          by_cases hts : x ∈ tsupport χ
          · simp [GO, hts, ψ1, hη_one x (hχ_supp hts)]
          · simp [GO, hts, hx ⟨hxV, hts⟩]
        rw [hlhs, hrhs]; exact hw
    have hcomp : ∀ K : Set (Euc N), IsCompact K → K ⊆ O →
        IntegrableOn (fun x => ‖φ_k x‖ ^ 2) K volume ∧ IntegrableOn (fun x => frobNormSq (GO x)) K volume := by
      intro K hK _
      let K1 := K ∩ tsupport χ
      have hK1_cpct : IsCompact K1 := hK.inter_right (isClosed_tsupport χ)
      have hK1_sub : K1 ⊆ V := inter_subset_right.trans hts_sub_V
      have hc1 := hGV_c K1 hK1_cpct hK1_sub
      have hK_split : K = K1 ∪ (K \ tsupport χ) := by
        ext x; by_cases h : x ∈ tsupport χ <;> simp [K1]
      rw [hK_split]
      refine ⟨hc1.1.union (integrableOn_zero.congr_fun (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx.2]) (hK.measurableSet.diff (isClosed_tsupport χ).measurableSet)), ?_⟩
      have hGO_K1 : IntegrableOn (fun x => frobNormSq (GO x)) K1 volume :=
        hc1.2.congr_fun (fun x hx => by simp [GO, hx.2]) hK1_cpct.measurableSet
      exact hGO_K1.union (integrableOn_zero.congr_fun (fun x hx => by
        simp [GO, hx.2, frobNormSq, frobInner]) (hK.measurableSet.diff (isClosed_tsupport χ).measurableSet))
    have hw12 : InW12Loc φ_k O := ⟨GO, hGO_weak, hcomp⟩
    refine ⟨hw12, ?_, ?_⟩
    · have h1 := weakGrad_eq_ae_on_open hV_open hVO subset_rfl hw12 hφk_V.1 (ae_of_all _ fun _ => rfl)
      filter_upwards [h1] with x hx; unfold symGrad; rw [hx]
    · have hopen : IsOpen (O \ tsupport χ) := hO.sdiff (isClosed_tsupport χ)
      have h1 := weakGrad_eq_ae_on_open hopen sdiff_subset subset_rfl hw12 (inW12Loc_zero _)
        ((ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ fun x hx => by
          dsimp only [φ_k]; rw [image_eq_zero_of_notMem_tsupport hx.2, zero_smul]))
      filter_upwards [h1, symGrad_zero_ae hopen] with x hx1 hx2; unfold symGrad at hx2 ⊢; rw [hx1]; exact hx2
  -- Define err_k on V and bound ∫_V frobNormSq (err_k x) ≤ errL2 k!
  let err_k : Euc N → Mat N := fun x =>
    symPart (Matrix.of fun i j => w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1))
  have herr_le_pt : ∀ x : Euc N, frobNormSq (err_k x) ≤
      (tsupport χ).indicator (fun y => (N : ℝ) * Bd ^ 2 * ‖(D.u' k y - (a_seq k).eval y) - u_lim y‖ ^ 2) x := fun x => by
    have hsym_le : ∀ A : Mat N, frobNormSq (symPart A) ≤ frobNormSq A := fun A => by
      unfold frobNormSq frobInner symPart
      have h1 : ∀ i j : Fin N, ((1 / 2 : ℝ) * (A i j + A j i)) * ((1 / 2 : ℝ) * (A i j + A j i)) ≤
          (1 / 2 : ℝ) * (A i j * A i j) + (1 / 2 : ℝ) * (A j i * A j i) := fun i j => by
        nlinarith [sq_nonneg (A i j - A j i)]
      calc ∑ i : Fin N, ∑ j : Fin N, ((1 / 2 : ℝ) • (A + A.transpose)) i j * ((1 / 2 : ℝ) • (A + A.transpose)) i j
          ≤ ∑ i : Fin N, ∑ j : Fin N, ((1 / 2 : ℝ) * (A i j * A i j) + (1 / 2 : ℝ) * (A j i * A j i)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              simpa [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul] using h1 i j
        _ = (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, A i j * A i j) +
            (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, A j i * A j i) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = ∑ i : Fin N, ∑ j : Fin N, A i j * A i j := by
            rw [Finset.sum_comm (f := fun i j => A j i * A j i)]; ring
    by_cases hxts : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hxts]
      have hw_norm : ‖w_k x‖ = ‖(D.u' k x - (a_seq k).eval x) - u_lim x‖ := by
        have : w_k x = -((D.u' k x - (a_seq k).eval x) - u_lim x) := by
          dsimp only [w_k]; rw [neg_one_smul]; abel
        rw [this, norm_neg]
      refine le_trans (hsym_le _) ?_
      rw [← hw_norm]
      unfold frobNormSq frobInner
      have hsum_i : ∀ j : Fin N, (∑ i : Fin N, (w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) *
          (w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1))) ≤ Bd ^ 2 * ‖w_k x‖ ^ 2 := fun j => by
        have hfj : (fderiv ℝ χ x (EuclideanSpace.single j 1)) ^ 2 ≤ Bd ^ 2 := by
          have hle : |fderiv ℝ χ x (EuclideanSpace.single j 1)| ≤ Bd := by
            calc |fderiv ℝ χ x (EuclideanSpace.single j 1)|
                = ‖fderiv ℝ χ x (EuclideanSpace.single j 1)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ χ x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ χ x).le_opNorm _
              _ ≤ Bd * 1 := by simp [hBd x hxts]
              _ = Bd := mul_one _
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        have hw_sq : ∑ i : Fin N, w_k x i ^ 2 = ‖w_k x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
        calc ∑ i : Fin N, (w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) *
              (w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1))
            = (fderiv ℝ χ x (EuclideanSpace.single j 1)) ^ 2 * ∑ i : Fin N, w_k x i ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = (fderiv ℝ χ x (EuclideanSpace.single j 1)) ^ 2 * ‖w_k x‖ ^ 2 := by rw [hw_sq]
          _ ≤ Bd ^ 2 * ‖w_k x‖ ^ 2 := mul_le_mul_of_nonneg_right hfj (sq_nonneg _)
      calc ∑ i : Fin N, ∑ j : Fin N, (Matrix.of fun i j => w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) i j *
            (Matrix.of fun i j => w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) i j
          = ∑ j : Fin N, ∑ i : Fin N, (w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) *
              (w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1)) := Finset.sum_comm
        _ ≤ ∑ _j : Fin N, Bd ^ 2 * ‖w_k x‖ ^ 2 := Finset.sum_le_sum fun j _ => hsum_i j
        _ = (N : ℝ) * Bd ^ 2 * ‖w_k x‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · rw [Set.indicator_of_notMem hxts]
      have hd0 : fderiv ℝ χ x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hxts)
            fun y hy => image_eq_zero_of_notMem_tsupport hy)).fderiv
      have herr0 : err_k x = 0 := by
        dsimp only [err_k]; ext i j; simp [symPart, hd0]
      rw [herr0]; simp [frobNormSq, frobInner]
  have hwk_L2_int : IntegrableOn (fun y => ‖(D.u' k y - (a_seq k).eval y) - u_lim y‖ ^ 2) (tsupport χ) volume := by
    have h1 := ((Classical.choose_spec hwk_w12.1).2 (tsupport χ) hχ_cs hts_sub_V).1
    refine h1.congr_fun (fun y _ => ?_) hχ_cs.measurableSet
    dsimp only
    have : w_k y = -((D.u' k y - (a_seq k).eval y) - u_lim y) := by dsimp only [w_k]; rw [neg_one_smul]; abel
    rw [this, norm_neg]
  have herr_int_V : IntegrableOn (fun x => frobNormSq (err_k x)) V volume ∧
      (∫ x in V, frobNormSq (err_k x)) ≤ errL2 k := by
    have hwk_sc : IntegrableOn (fun y => (N : ℝ) * Bd ^ 2 * ‖(D.u' k y - (a_seq k).eval y) - u_lim y‖ ^ 2) (tsupport χ) volume :=
      hwk_L2_int.const_mul ((N : ℝ) * Bd ^ 2)
    have hdom_int : IntegrableOn ((tsupport χ).indicator fun y => (N : ℝ) * Bd ^ 2 *
        ‖(D.u' k y - (a_seq k).eval y) - u_lim y‖ ^ 2) V volume :=
      (hwk_sc.integrable_indicator hχ_cs.measurableSet).integrableOn
    have haesm_err : AEStronglyMeasurable (fun x => frobNormSq (err_k x)) (volume.restrict V) := by
      have hw_aesm : AEStronglyMeasurable w_k (volume.restrict V) :=
        (Classical.choose_spec hwk_w12.1).1.1.aestronglyMeasurable
      have hfd_cont : ∀ j : Fin N, Continuous (fun x => fderiv ℝ χ x (EuclideanSpace.single j 1)) := fun j =>
        (hχ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hE : ∀ i j : Fin N, AEStronglyMeasurable (fun x => err_k x i j) (volume.restrict V) := fun i j => by
        have heq : (fun x => err_k x i j) = fun x => (1 / 2 : ℝ) *
            (w_k x i * fderiv ℝ χ x (EuclideanSpace.single j 1) +
             w_k x j * fderiv ℝ χ x (EuclideanSpace.single i 1)) := by
          ext x; simp [err_k, symPart, Matrix.of_apply, smul_eq_mul]; ring
        rw [heq]
        exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_aesm).mul (hfd_cont j).aestronglyMeasurable).add
          (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hw_aesm).mul (hfd_cont i).aestronglyMeasurable)).const_mul (1 / 2)
      unfold frobNormSq frobInner
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (hE i j).mul (hE i j)
    have hint : IntegrableOn (fun x => frobNormSq (err_k x)) V volume :=
      hdom_int.mono' haesm_err (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]; exact herr_le_pt x)
    refine ⟨hint, ?_⟩
    calc (∫ x in V, frobNormSq (err_k x))
        ≤ ∫ x in V, (tsupport χ).indicator (fun y => (N : ℝ) * Bd ^ 2 *
            ‖(D.u' k y - (a_seq k).eval y) - u_lim y‖ ^ 2) x :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => frobNormSq_nonneg _) hdom_int (ae_of_all _ herr_le_pt)
      _ = ∫ x in tsupport χ, (N : ℝ) * Bd ^ 2 * ‖(D.u' k x - (a_seq k).eval x) - u_lim x‖ ^ 2 := by
          rw [setIntegral_indicator hχ_cs.measurableSet, inter_eq_right.mpr hts_sub_V]
      _ = errL2 k := integral_const_mul _ _
  -- Check φ_k ∈ InLD (B_1 \ D.P0) and φ_k ∈ InLD (B_1 \ D.E' k)
  obtain ⟨hφk_P0_w12, hφk_P0_V, hφk_P0_out⟩ := hφk_ext (Metric.ball 0 1 \ D.P0) hBP0_open hV_sub_P0
  obtain ⟨hφk_Ek_w12, hφk_Ek_V, hφk_Ek_out⟩ := hφk_ext (Metric.ball 0 1 \ D.E' k) hBE'_open hV_sub_Ek
  -- Express symGrad φ_k on V in terms of symGrad u_lim - symGrad (D.u' k) + err_k
  have hsym_φk_V : ∀ᵐ x ∂(volume.restrict V),
      symGrad φ_k V x = χ x • (symGrad u_lim (Metric.ball 0 1 \ D.P0) x -
        symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) + err_k x := by
    filter_upwards [hφk_V.2, hwk_w12.2] with x hx1 hx2
    rw [hx1, hx2]
  have hφk_int_V : IntegrableOn (fun x => frobNormSq (symGrad φ_k V x)) V volume := by
    have hdom : IntegrableOn (fun x => 4 * frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
        4 * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) + 2 * frobNormSq (err_k x)) V volume :=
      (((hu_lim.2.mono_set hV_sub_P0).const_mul 4).add ((hprops.2.2.2.1.2.mono_set hV_sub_Ek).const_mul 4)).add
        (herr_int_V.1.const_mul 2)
    have haesm : AEStronglyMeasurable (fun x => frobNormSq (symGrad φ_k V x)) (volume.restrict V) := by
      have h1 := aesm_symGrad hφk_V.1
      unfold frobNormSq frobInner
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h1 i j).mul (h1 i j)
    refine hdom.mono' haesm ?_
    filter_upwards [hsym_φk_V] with x hx
    rw [hx, Real.norm_of_nonneg (frobNormSq_nonneg _)]
    have h1 := frobNormSq_add_le (χ x • (symGrad u_lim (Metric.ball 0 1 \ D.P0) x -
      symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)) (err_k x)
    rw [frobNormSq_smul] at h1
    have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [(hχ_bd x).1, (hχ_bd x).2]
    have h2 : frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x - symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) ≤
        2 * frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
        2 * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) := by
      have ha := frobNormSq_add_le (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
        ((-1 : ℝ) • symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
      rw [frobNormSq_smul] at ha
      have heq : symGrad u_lim (Metric.ball 0 1 \ D.P0) x + (-1 : ℝ) • symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x =
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x - symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x := by
        ext i j; simp [sub_eq_add_neg]
      rw [heq] at ha; linarith
    nlinarith [frobNormSq_nonneg (symGrad u_lim (Metric.ball 0 1 \ D.P0) x - symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)]
  have hφk_int_P0 : IntegrableOn (fun x => frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x))
      (Metric.ball 0 1 \ D.P0) volume := by
    let Fp : Euc N → ℝ := fun x => frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)
    change IntegrableOn Fp (Metric.ball 0 1 \ D.P0) volume
    have heq : Metric.ball (0 : Euc N) 1 \ D.P0 = V ∪ ((Metric.ball 0 1 \ D.P0) \ tsupport χ) := by
      ext x; by_cases hx : x ∈ tsupport χ
      · exact ⟨fun _ => Or.inl (hts_sub_V hx), fun _ => hV_sub_P0 (hts_sub_V hx)⟩
      · exact ⟨fun h => Or.inr ⟨h, hx⟩, fun h => h.elim (fun a => hV_sub_P0 a) (fun a => a.1)⟩
    rw [heq]
    exact (hφk_int_V.congr_fun_ae (hφk_P0_V.mono fun x h => by dsimp only [Fp]; rw [h])).union
      (integrableOn_zero.congr_fun_ae (hφk_P0_out.mono fun x h => by dsimp only [Fp]; rw [h]; simp [frobNormSq, frobInner]))
  have hφk_int_Ek : IntegrableOn (fun x => frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.E' k) x))
      (Metric.ball 0 1 \ D.E' k) volume := by
    let Fe : Euc N → ℝ := fun x => frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.E' k) x)
    change IntegrableOn Fe (Metric.ball 0 1 \ D.E' k) volume
    have heq : Metric.ball (0 : Euc N) 1 \ D.E' k = V ∪ ((Metric.ball 0 1 \ D.E' k) \ tsupport χ) := by
      ext x; by_cases hx : x ∈ tsupport χ
      · exact ⟨fun _ => Or.inl (hts_sub_V hx), fun _ => hV_sub_Ek (hts_sub_V hx)⟩
      · exact ⟨fun h => Or.inr ⟨h, hx⟩, fun h => h.elim (fun a => hV_sub_Ek a) (fun a => a.1)⟩
    rw [heq]
    exact (hφk_int_V.congr_fun_ae (hφk_Ek_V.mono fun x h => by dsimp only [Fe]; rw [h])).union
      (integrableOn_zero.congr_fun_ae (hφk_Ek_out.mono fun x h => by dsimp only [Fe]; rw [h]; simp [frobNormSq, frobInner]))
  -- Competitor v_k := D.u' k + φ_k on B_1 \ D.E' k!
  have hvk_add := inW12Loc_add_smul hBE'_open hprops.2.2.2.1.1 hφk_Ek_w12 1
  simp only [one_smul] at hvk_add
  let v_k : Euc N → Euc N := fun x => D.u' k x + φ_k x
  have hvk_int : IntegrableOn (fun x => frobNormSq (symGrad v_k (Metric.ball 0 1 \ D.E' k) x))
      (Metric.ball 0 1 \ D.E' k) volume := by
    have hdom := (hprops.2.2.2.1.2.const_mul 2).add (hφk_int_Ek.const_mul 2)
    have haesm : AEStronglyMeasurable (fun x => frobNormSq (symGrad v_k (Metric.ball 0 1 \ D.E' k) x))
        (volume.restrict (Metric.ball 0 1 \ D.E' k)) := by
      have h1 := aesm_symGrad hvk_add.1
      unfold frobNormSq frobInner
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h1 i j).mul (h1 i j)
    refine hdom.mono' haesm ?_
    filter_upwards [hvk_add.2] with x hx
    dsimp only [Pi.add_apply]; rw [hx, Real.norm_of_nonneg (frobNormSq_nonneg _)]
    exact frobNormSq_add_le _ _
  have hvk_eq_out : ∀ᵐ y ∂(volume.restrict (Metric.ball 0 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10)))),
      v_k y = D.u' k y := by
    have hmeas : MeasurableSet (Metric.ball (0 : Euc N) 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10))) := by
      have heq : Metric.ball (0 : Euc N) 1 \ (D.E' k ∪ Metric.ball 0 (9 / 10)) = (Metric.ball 0 1 \ D.E' k) \ Metric.ball 0 (9 / 10) := by
        ext x; simp [Set.mem_sdiff]; tauto
      rw [heq]; exact hBE'_open.measurableSet.diff measurableSet_ball
    rw [ae_restrict_iff' hmeas]
    refine ae_of_all _ fun y ⟨_, hnot⟩ => ?_
    have hnotts : y ∉ tsupport χ := fun h => hnot (Or.inr (hχ_supp h).1)
    simp [v_k, φ_k, image_eq_zero_of_notMem_tsupport hnotts]
  -- Apply transfer_same_crack to v_k and Step 1 (hEL) to φ_k!
  have htr := D.transfer_same_crack k hβk v_k ⟨hvk_add.1, hvk_int⟩ hvk_eq_out
  have hEL_φk := hEL φ_k hφk_P0_w12 (fun x hx => by
    have hnotts : x ∉ tsupport χ := fun h => hx (hχ_supp h).1
    simp [φ_k, image_eq_zero_of_notMem_tsupport hnotts]) hφk_int_P0
  -- Combine htr and hEL_φk on V via the pointwise quadratic identity!
  -- Q(A, A) - Q((1-χ)A + χ B + E, (1-χ)A + χ B + E) + 2 Q(B, χ(B - A) + E)
  -- = χ(2 - χ) Q(A - B, A - B) - 2 Q((1-χ)A + (χ - 1)B, E) - Q(E, E)
  -- WAIT A SECOND! CHECK THAT ALGEBRAIC IDENTITY!!
  -- Let D_mat = A - B, so:
  -- • (1-χ)A + χ B = B + (1-χ)D_mat
  -- • Q(A, A) - Q(B + (1-χ)D_mat + E, B + (1-χ)D_mat + E)
  --   = [Q(B, B) + 2 Q(B, D) + Q(D, D)] - [Q(B, B) + 2(1-χ)Q(B, D) + (1-χ)^2 Q(D, D) + 2 Q(B + (1-χ)D, E) + Q(E, E)]
  --   = 2 χ Q(B, D) + χ(2 - χ) Q(D, D) - 2 Q(B + (1-χ)D, E) - Q(E, E)
  -- • Add 2 Q(B, χ(-D) + E) = -2 χ Q(B, D) + 2 Q(B, E):
  --   THE 2 χ Q(B, D) AND 2 Q(B, E) TERMS BOTH CANCEL IDENTICALLY!!
  --   LEAVING: χ(2 - χ) Q(D, D) - 2 (1 - χ) Q(D, E) - Q(E, E)!!
  -- Wait: EVEN CLEANER! Write -2 (1 - χ) Q(D, E) = -2 (1 - χ) Q(A - B, E)!
  -- By Cauchy-Schwarz: |2 (1 - χ) Q(A - B, E)| ≤ 2 CE.C₀ (|A| + |B|) |E|!
  -- And ∫_V (|A| + |B|) |E| ≤ (√(∫ |A|^2) + √(∫ |B|^2)) √(∫ |E|^2) ≤ (1 + 1) √(errL2 k) = 2 √(errL2 k)!!
  -- SO 2 CE.C₀ * 2 √(errL2 k) = 4 CE.C₀ √(errL2 k)!!
  -- OH!! MY!! GOD!! THAT ONE-LINE IDENTITY CANCELLED EVERYTHING AT ONCE!!
  have hQ_ident : ∀ (A B E_mat : Mat N) (t : ℝ),
      frobInner (CE.toLinearMap A) A -
        frobInner (CE.toLinearMap (A + (t • (B - A) + E_mat))) (A + (t • (B - A) + E_mat)) +
        2 * frobInner (CE.toLinearMap B) (t • (B - A) + E_mat) =
      t * (2 - t) * frobInner (CE.toLinearMap (A - B)) (A - B) -
        2 * (1 - t) * frobInner (CE.toLinearMap (A - B)) E_mat -
        frobInner (CE.toLinearMap E_mat) E_mat := by
    intro A B E_mat t
    have hsym : ∀ X Y : Mat N, frobInner (CE.toLinearMap Y) X = frobInner (CE.toLinearMap X) Y := fun X Y => by
      rw [CE.major_sym, frobInner_comm]
    have hlin : ∀ X Y : Mat N, frobInner (CE.toLinearMap (X + Y)) (X + Y) =
        frobInner (CE.toLinearMap X) X + 2 * frobInner (CE.toLinearMap X) Y + frobInner (CE.toLinearMap Y) Y := fun X Y => by
      rw [map_add, frobInner_add_left, frobInner_add_right, frobInner_add_right, hsym X Y]; ring
    let Dmat := A - B
    have hA : A = B + Dmat := by ext i j; simp [Dmat, Matrix.add_apply, Matrix.sub_apply]
    have hBA : B - A = (-1 : ℝ) • Dmat := by ext i j; simp [Dmat, Matrix.sub_apply, Matrix.smul_apply]
    have h1 : A + (t • (B - A) + E_mat) = B + ((1 - t) • Dmat + E_mat) := by
      ext i j; simp [Dmat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hQ1 : frobInner (CE.toLinearMap A) A = frobInner (CE.toLinearMap (B + Dmat)) (B + Dmat) := by rw [← hA]
    rw [h1, hBA, hQ1, hlin B Dmat, hlin B ((1 - t) • Dmat + E_mat), hlin ((1 - t) • Dmat) E_mat]
    simp only [frobInner_add_right, map_smul, frobInner_smul_left, frobInner_smul_right]
    dsimp only [Dmat]; ring
  -- Show integral over B_1 \ E' k minus V vanishes for (u' k, v_k) and over B_1 \ P0 minus V vanishes for (u_lim, φ_k)!
  have htr_V : (∫ x in V, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x) -
      (∫ x in V, elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x) ≤
      (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k := by
    have hsplit : Metric.ball (0 : Euc N) 1 \ D.E' k = V ∪ ((Metric.ball 0 1 \ D.E' k) \ V) := by
      ext x; by_cases hx : x ∈ V
      · exact ⟨fun _ => Or.inl hx, fun _ => hV_sub_Ek hx⟩
      · exact ⟨fun h => Or.inr ⟨h, hx⟩, fun h => h.elim (fun a => hV_sub_Ek a) (fun a => a.1)⟩
    have hdisj : Disjoint V ((Metric.ball (0 : Euc N) 1 \ D.E' k) \ V) := disjoint_sdiff_self_right
    have hmeas_out : MeasurableSet ((Metric.ball (0 : Euc N) 1 \ D.E' k) \ V) :=
      hBE'_open.measurableSet.diff hV_open.measurableSet
    have hint_Qu : IntegrableOn (fun x => elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
        (Metric.ball 0 1 \ D.E' k) volume :=
      (hprops.2.2.2.1.2.const_mul CE.C₀).mono'
        (aesm_frobInner_CE CE (aesm_symGrad hprops.2.2.2.1.1) (aesm_symGrad hprops.2.2.2.1.1))
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
    have hint_Qv : IntegrableOn (fun x => elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x)
        (Metric.ball 0 1 \ D.E' k) volume :=
      (hvk_int.const_mul CE.C₀).mono'
        (aesm_frobInner_CE CE (aesm_symGrad hvk_add.1) (aesm_symGrad hvk_add.1))
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
    have hout_eq : (∫ x in (Metric.ball 0 1 \ D.E' k) \ V, elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x) =
        ∫ x in (Metric.ball 0 1 \ D.E' k) \ V, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x := by
      have hsub_out : (Metric.ball (0 : Euc N) 1 \ D.E' k) \ V ⊆ (Metric.ball 0 1 \ D.E' k) \ tsupport χ :=
        Set.sdiff_subset_sdiff_right hts_sub_V
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (sdiff_subset) hvk_add.2,
        ae_restrict_of_ae_restrict_of_subset hsub_out hφk_Ek_out] with x hx1 hx2
      unfold elasticDensity; rw [hx1, hx2, add_zero]
    have hsplit_u : (∫ x in Metric.ball 0 1 \ D.E' k, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x) =
        (∫ x in V, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x) +
        (∫ x in (Metric.ball 0 1 \ D.E' k) \ V, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x) := by
      let Fu : Euc N → ℝ := fun x => elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x
      change (∫ x in Metric.ball 0 1 \ D.E' k, Fu x) = (∫ x in V, Fu x) + ∫ x in (Metric.ball 0 1 \ D.E' k) \ V, Fu x
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj hmeas_out (hint_Qu.mono_set hV_sub_Ek) (hint_Qu.mono_set sdiff_subset)
    have hsplit_v : (∫ x in Metric.ball 0 1 \ D.E' k, elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x) =
        (∫ x in V, elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x) +
        (∫ x in (Metric.ball 0 1 \ D.E' k) \ V, elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x) := by
      let Fv : Euc N → ℝ := fun x => elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x
      change (∫ x in Metric.ball 0 1 \ D.E' k, Fv x) = (∫ x in V, Fv x) + ∫ x in (Metric.ball 0 1 \ D.E' k) \ V, Fv x
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj hmeas_out (hint_Qv.mono_set hV_sub_Ek) (hint_Qv.mono_set sdiff_subset)
    rw [hsplit_u, hsplit_v, hout_eq] at htr
    linarith
  have hEL_V : (∫ x in V, frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
      (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) = 0 := by
    have hsplit : Metric.ball (0 : Euc N) 1 \ D.P0 = V ∪ ((Metric.ball 0 1 \ D.P0) \ V) := by
      ext x; by_cases hx : x ∈ V
      · exact ⟨fun _ => Or.inl hx, fun _ => hV_sub_P0 hx⟩
      · exact ⟨fun h => Or.inr ⟨h, hx⟩, fun h => h.elim (fun a => hV_sub_P0 a) (fun a => a.1)⟩
    have hdisj : Disjoint V ((Metric.ball (0 : Euc N) 1 \ D.P0) \ V) := disjoint_sdiff_self_right
    have hmeas_out : MeasurableSet ((Metric.ball (0 : Euc N) 1 \ D.P0) \ V) :=
      hBP0_open.measurableSet.diff hV_open.measurableSet
    have hint_all : IntegrableOn (fun x => frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) (Metric.ball 0 1 \ D.P0) volume := by
      refine ((hu_lim.2.add hφk_int_P0).const_mul CE.C₀).mono'
        (aesm_frobInner_CE CE (aesm_symGrad hu_lim.1) (aesm_symGrad hφk_P0_w12)) (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      have hcs := frobInner_CE_abs_le CE (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)
      rw [symPart_symGrad, symPart_symGrad] at hcs
      have ham := two_mul_le_add_sq (Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
        (Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)))
      rw [Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at ham
      have hC0_nn : 0 ≤ CE.C₀ := le_of_lt (lt_of_lt_of_le CE.hc₀ CE.hC₀)
      have hprod_nn : 0 ≤ CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) :=
        mul_nonneg (mul_nonneg hC0_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hmul : 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x))) ≤
          CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
            frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) := by
        calc 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)))
            = CE.C₀ * (2 * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x))) := by ring
          _ ≤ CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
              frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) := mul_le_mul_of_nonneg_left ham hC0_nn
      linarith
    have hout0 : (∫ x in (Metric.ball 0 1 \ D.P0) \ V, frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) = 0 := by
      have hsub_out : (Metric.ball (0 : Euc N) 1 \ D.P0) \ V ⊆ (Metric.ball 0 1 \ D.P0) \ tsupport χ :=
        Set.sdiff_subset_sdiff_right hts_sub_V
      have heq0 : (∫ x in (Metric.ball 0 1 \ D.P0) \ V, frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) = ∫ x in (Metric.ball 0 1 \ D.P0) \ V, (0 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_out hφk_P0_out] with x hx
        rw [hx]; simp [frobInner]
      rw [heq0, integral_zero]
    have hsplit_el : (∫ x in Metric.ball 0 1 \ D.P0, frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) =
        (∫ x in V, frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) +
        (∫ x in (Metric.ball 0 1 \ D.P0) \ V, frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) := by
      let Fel : Euc N → ℝ := fun x => frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)
      change (∫ x in Metric.ball 0 1 \ D.P0, Fel x) = (∫ x in V, Fel x) + ∫ x in (Metric.ball 0 1 \ D.P0) \ V, Fel x
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj hmeas_out (hint_all.mono_set hV_sub_P0) (hint_all.mono_set sdiff_subset)
    rw [hsplit_el, hout0, add_zero] at hEL_φk
    exact hEL_φk
  -- Integrate hQ_ident on V!
  have hae_ident : ∀ᵐ x ∂(volume.restrict V),
      elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
        elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x +
        2 * frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_k (Metric.ball 0 1 \ D.P0) x) =
      χ x * (2 - χ x) * frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x) -
      2 * (1 - χ x) * frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (err_k x) -
      frobInner (CE.toLinearMap (err_k x)) (err_k x) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hV_sub_Ek hvk_add.2,
      hφk_Ek_V, hφk_P0_V, hsym_φk_V] with x hvk hEk hP0 hφV
    unfold elasticDensity
    rw [hvk, hEk, hP0, hφV]
    exact hQ_ident (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
      (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) (err_k x) (χ x)
  -- Pointwise lower bound on the RHS of hae_ident and upper bound on the LHS integral!
  -- Wait: for any t > 0:
  -- 2 (1 - χ) |Q(A - B, E)| ≤ 2 CE.C₀ |A - B| |E| ≤ CE.C₀ (t |A - B|^2 + t⁻¹ |E|^2)
  -- Even simpler: integrate the upper bound directly using:
  -- χ(2 - χ) c₀ |A - B|^2 ≤ LHS_x + 2 (1 - χ) |Q(A - B, E)| + CE.C₀ |E|^2
  -- ≤ LHS_x + CE.C₀ (t |A - B|^2 + t⁻¹ |E|^2) + CE.C₀ |E|^2!
  -- Wait: on V, ∫ |A - B|^2 ≤ 2 ∫ |A|^2 + 2 ∫ |B|^2 ≤ 2 * 1 + 2 * 1 = 4!
  -- So optimizing t = √(errL2 k) / 2 gives CE.C₀ * (t * 4 + t⁻¹ * errL2 k) = 4 CE.C₀ √(errL2 k)!!
  have hAB_int_le4 : (∫ x in V, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
      symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤ 4 := by
    have h1 : (∫ x in V, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
        symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤
        ∫ x in V, (2 * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) +
          2 * frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => frobNormSq_nonneg _)
        (((hprops.2.2.2.1.2.mono_set hV_sub_Ek).const_mul 2).add ((hu_lim.2.mono_set hV_sub_P0).const_mul 2))
        (ae_of_all _ fun x => ?_)
      have ha := frobNormSq_add_le (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
        ((-1 : ℝ) • symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
      rw [frobNormSq_smul] at ha
      have heq : symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x + (-1 : ℝ) • symGrad u_lim (Metric.ball 0 1 \ D.P0) x =
          symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x := by
        ext i j; simp [sub_eq_add_neg]
      rw [heq] at ha; linarith
    rw [integral_add ((hprops.2.2.2.1.2.mono_set hV_sub_Ek).const_mul 2) ((hu_lim.2.mono_set hV_sub_P0).const_mul 2),
        integral_const_mul, integral_const_mul] at h1
    have hA_le1 : (∫ x in V, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)) ≤ 1 :=
      le_trans (setIntegral_mono_set hprops.2.2.2.1.2 (ae_of_all _ fun _ => frobNormSq_nonneg _)
        (Eventually.of_forall hV_sub_Ek)) (le_of_eq hprops.2.2.2.2.1)
    have hB_le1 : (∫ x in V, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤ 1 :=
      le_trans (setIntegral_mono_set hu_lim.2 (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall hV_sub_P0)) hu_lim_le1
    linarith
  have hAB_int : IntegrableOn (fun x => frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
      symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) V volume := by
    have hdom := ((hprops.2.2.2.1.2.mono_set hV_sub_Ek).const_mul 2).add ((hu_lim.2.mono_set hV_sub_P0).const_mul 2)
    have haesm : AEStronglyMeasurable (fun x => frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
        symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (volume.restrict V) := by
      have h1 := fun i j => (aesm_symGrad hprops.2.2.2.1.1 i j).mono_measure (Measure.restrict_mono hV_sub_Ek le_rfl)
      have h2 := fun i j => (aesm_symGrad hu_lim.1 i j).mono_measure (Measure.restrict_mono hV_sub_P0 le_rfl)
      unfold frobNormSq frobInner
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        ((h1 i j).sub (h2 i j)).mul ((h1 i j).sub (h2 i j))
    refine hdom.mono' haesm (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
    have ha := frobNormSq_add_le (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
      ((-1 : ℝ) • symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
    rw [frobNormSq_smul] at ha
    have heq : symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x + (-1 : ℝ) • symGrad u_lim (Metric.ball 0 1 \ D.P0) x =
        symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x := by
      ext i j; simp [sub_eq_add_neg]
    rw [heq] at ha; linarith
  -- Pointwise bound: for any t > 0,
  -- CE.c₀ * (χ (2 - χ) |A - B|^2) ≤ LHS_x + CE.C₀ * (t * |A - B|^2 + t⁻¹ * |err_k|^2) + CE.C₀ * |err_k|^2
  have hmain_t : ∀ t : ℝ, 0 < t →
      CE.c₀ * (∫ x in { y : Euc N | χ y = 1 },
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤
      (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k +
        CE.C₀ * (t * 4 + t⁻¹ * errL2 k) + CE.C₀ * errL2 k := by
    intro t ht
    have hK1_sub_V : { y : Euc N | χ y = 1 } ⊆ V := fun y hy =>
      hts_sub_V (subset_tsupport χ (show χ y ≠ 0 by have h : χ y = 1 := hy; rw [h]; norm_num))
    have hK1_meas : MeasurableSet { y : Euc N | χ y = 1 } := (isClosed_eq hχ_cd.continuous continuous_const).measurableSet
    have h1 : (∫ x in { y : Euc N | χ y = 1 },
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤
        ∫ x in V, χ x * (2 - χ x) * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x) := by
      have hint_w : IntegrableOn (fun x => χ x * (2 - χ x) *
          frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) V volume := by
        refine hAB_int.mono' ((hχ_cd.continuous.mul (continuous_const.sub hχ_cd.continuous)).aestronglyMeasurable.mul
          hAB_int.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        have hχw_nn : 0 ≤ χ x * (2 - χ x) := mul_nonneg (hχ_bd x).1 (by linarith [(hχ_bd x).2])
        have hχw_le1 : χ x * (2 - χ x) ≤ 1 := by nlinarith [sq_nonneg (χ x - 1)]
        rw [Real.norm_of_nonneg (mul_nonneg hχw_nn (frobNormSq_nonneg _))]
        nlinarith [frobNormSq_nonneg (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)]
      calc (∫ x in { y : Euc N | χ y = 1 },
            frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          = ∫ x in { y : Euc N | χ y = 1 },
              χ x * (2 - χ x) * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                symGrad u_lim (Metric.ball 0 1 \ D.P0) x) :=
            setIntegral_congr_fun hK1_meas fun x hx => by have h : χ x = 1 := hx; rw [h]; ring
        _ ≤ ∫ x in V, χ x * (2 - χ x) * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x) :=
            setIntegral_mono_set hint_w (ae_of_all _ fun x => mul_nonneg (mul_nonneg (hχ_bd x).1 (by linarith [(hχ_bd x).2]))
              (frobNormSq_nonneg _)) (Eventually.of_forall hK1_sub_V)
    have hpt_le : ∀ᵐ x ∂(volume.restrict V),
        CE.c₀ * (χ x * (2 - χ x) * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤
        (elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x +
          2 * frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
            (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) +
        CE.C₀ * (t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
          t⁻¹ * frobNormSq (err_k x)) + CE.C₀ * frobNormSq (err_k x) := by
      filter_upwards [hae_ident] with x hx
      have hχw_nn : 0 ≤ χ x * (2 - χ x) := mul_nonneg (hχ_bd x).1 (by linarith [(hχ_bd x).2])
      have hcoerc := CE.coercive (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
      rw [symPart_sub, symPart_symGrad, symPart_symGrad] at hcoerc
      have hcs := frobInner_CE_abs_le CE (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
        symGrad u_lim (Metric.ball 0 1 \ D.P0) x) (err_k x)
      rw [symPart_sub, symPart_symGrad, symPart_symGrad] at hcs
      have hsym_err : symPart (err_k x) = err_k x := symPart_symPart _
      rw [hsym_err] at hcs
      have ham := two_mul_le_add_sq
        (Real.sqrt t * Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
        (Real.sqrt t⁻¹ * Real.sqrt (frobNormSq (err_k x)))
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ht), Real.sq_sqrt (inv_nonneg.mpr (le_of_lt ht)),
          Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at ham
      have hrt : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul (le_of_lt ht), mul_inv_cancel₀ (ne_of_gt ht), Real.sqrt_one]
      have hcross_bd : 2 * (1 - χ x) * frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (err_k x) ≤
          CE.C₀ * (t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
            t⁻¹ * frobNormSq (err_k x)) := by
        have h1m : 0 ≤ 1 - χ x := by linarith [(hχ_bd x).2]
        have h1m_le : 1 - χ x ≤ 1 := by linarith [(hχ_bd x).1]
        have hle_abs : frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
            symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (err_k x) ≤
            CE.C₀ * Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) * Real.sqrt (frobNormSq (err_k x)) :=
          le_trans (le_abs_self _) hcs
        have h2mul : 2 * (Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) * Real.sqrt (frobNormSq (err_k x))) ≤
            t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x) + t⁻¹ * frobNormSq (err_k x) := by
          have : 2 * (Real.sqrt t * Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x))) *
              (Real.sqrt t⁻¹ * Real.sqrt (frobNormSq (err_k x))) =
              2 * (Real.sqrt t * Real.sqrt t⁻¹) * (Real.sqrt (frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) * Real.sqrt (frobNormSq (err_k x))) := by ring
          rw [this, hrt, mul_one] at ham; exact ham
        have h3 : 2 * frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
            symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (err_k x) ≤
            CE.C₀ * (t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x) + t⁻¹ * frobNormSq (err_k x)) := by nlinarith
        have hrhs_nn : 0 ≤ CE.C₀ * (t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
            symGrad u_lim (Metric.ball 0 1 \ D.P0) x) + t⁻¹ * frobNormSq (err_k x)) :=
          mul_nonneg (le_of_lt hC0_pos) (add_nonneg (mul_nonneg (le_of_lt ht) (frobNormSq_nonneg _))
            (mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (frobNormSq_nonneg _)))
        have hmul_1m : (1 - χ x) * (2 * frobInner (CE.toLinearMap (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
            symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (err_k x)) ≤
            (1 - χ x) * (CE.C₀ * (t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x) + t⁻¹ * frobNormSq (err_k x))) :=
          mul_le_mul_of_nonneg_left h3 h1m
        nlinarith
      have hQerr_bd : frobInner (CE.toLinearMap (err_k x)) (err_k x) ≤ CE.C₀ * frobNormSq (err_k x) := by
        have := CE.bounded (err_k x); rwa [hsym_err] at this
      nlinarith
    -- Integrate hpt_le over V!
    have hint_Qu_V : IntegrableOn (fun x => elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x) V volume :=
      ((hprops.2.2.2.1.2.mono_set hV_sub_Ek).const_mul CE.C₀).mono'
        (aesm_frobInner_CE CE (fun i j => (aesm_symGrad hprops.2.2.2.1.1 i j).mono_measure (Measure.restrict_mono hV_sub_Ek le_rfl))
          (fun i j => (aesm_symGrad hprops.2.2.2.1.1 i j).mono_measure (Measure.restrict_mono hV_sub_Ek le_rfl)))
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
    have hint_Qv_V : IntegrableOn (fun x => elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x) V volume :=
      ((hvk_int.mono_set hV_sub_Ek).const_mul CE.C₀).mono'
        (aesm_frobInner_CE CE (fun i j => (aesm_symGrad hvk_add.1 i j).mono_measure (Measure.restrict_mono hV_sub_Ek le_rfl))
          (fun i j => (aesm_symGrad hvk_add.1 i j).mono_measure (Measure.restrict_mono hV_sub_Ek le_rfl)))
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
    have hint_EL_V : IntegrableOn (fun x => frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
        (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) V volume := by
      refine (((hu_lim.2.mono_set hV_sub_P0).add (hφk_int_P0.mono_set hV_sub_P0)).const_mul CE.C₀).mono'
        (aesm_frobInner_CE CE (fun i j => (aesm_symGrad hu_lim.1 i j).mono_measure (Measure.restrict_mono hV_sub_P0 le_rfl))
          (fun i j => (aesm_symGrad hφk_P0_w12 i j).mono_measure (Measure.restrict_mono hV_sub_P0 le_rfl)))
        (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      have hcs := frobInner_CE_abs_le CE (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)
      rw [symPart_symGrad, symPart_symGrad] at hcs
      have ham := two_mul_le_add_sq (Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
        (Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)))
      rw [Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)] at ham
      have hC0_nn : 0 ≤ CE.C₀ := le_of_lt (lt_of_lt_of_le CE.hc₀ CE.hC₀)
      have hprod_nn : 0 ≤ CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) :=
        mul_nonneg (mul_nonneg hC0_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hmul : 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
          Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x))) ≤
          CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
            frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) := by
        calc 2 * (CE.C₀ * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)))
            = CE.C₀ * (2 * Real.sqrt (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) *
              Real.sqrt (frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x))) := by ring
          _ ≤ CE.C₀ * (frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
              frobNormSq (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) := mul_le_mul_of_nonneg_left ham hC0_nn
      linarith
    have hint_rhs : IntegrableOn (fun x =>
        (elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x +
          2 * frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
            (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) +
        CE.C₀ * (t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
          t⁻¹ * frobNormSq (err_k x)) + CE.C₀ * frobNormSq (err_k x)) V volume :=
      (((hint_Qu_V.sub hint_Qv_V).add (hint_EL_V.const_mul 2)).add
        (((hAB_int.const_mul t).add (herr_int_V.1.const_mul t⁻¹)).const_mul CE.C₀)).add (herr_int_V.1.const_mul CE.C₀)
    have h2 := integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (le_of_lt CE.hc₀)
      (mul_nonneg (mul_nonneg (hχ_bd x).1 (by linarith [(hχ_bd x).2])) (frobNormSq_nonneg _))) hint_rhs hpt_le
    rw [integral_const_mul] at h2
    have hsplit_rhs : (∫ x in V,
        ((elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x +
          2 * frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
            (symGrad φ_k (Metric.ball 0 1 \ D.P0) x)) +
        CE.C₀ * (t * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
          t⁻¹ * frobNormSq (err_k x)) + CE.C₀ * frobNormSq (err_k x))) =
        ((∫ x in V, elasticDensity CE (D.u' k) (Metric.ball 0 1 \ D.E' k) x) -
          (∫ x in V, elasticDensity CE v_k (Metric.ball 0 1 \ D.E' k) x)) +
        CE.C₀ * (t * (∫ x in V, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) +
          t⁻¹ * (∫ x in V, frobNormSq (err_k x))) + CE.C₀ * (∫ x in V, frobNormSq (err_k x)) := by
      have ha1 := integral_add (((hint_Qu_V.sub hint_Qv_V).add (hint_EL_V.const_mul 2)).add
          (((hAB_int.const_mul t).add (herr_int_V.1.const_mul t⁻¹)).const_mul CE.C₀)) (herr_int_V.1.const_mul CE.C₀)
      have ha2 := integral_add ((hint_Qu_V.sub hint_Qv_V).add (hint_EL_V.const_mul 2))
          (((hAB_int.const_mul t).add (herr_int_V.1.const_mul t⁻¹)).const_mul CE.C₀)
      have ha3 := integral_add (hint_Qu_V.sub hint_Qv_V) (hint_EL_V.const_mul 2)
      have ha4 := integral_sub hint_Qu_V hint_Qv_V
      have ha5 := integral_add (hAB_int.const_mul t) (herr_int_V.1.const_mul t⁻¹)
      simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3 ha4 ha5
      rw [ha1, ha2, ha3, ha4, integral_const_mul, integral_const_mul, integral_const_mul, ha5,
          integral_const_mul, integral_const_mul, hEL_V, mul_zero, add_zero]
    rw [hsplit_rhs] at h2
    have h3 : CE.c₀ * (∫ x in { y : Euc N | χ y = 1 },
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤
        CE.c₀ * (∫ x in V, χ x * (2 - χ x) * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt CE.hc₀)
    have h4 : CE.C₀ * (t * (∫ x in V, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
        symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) + t⁻¹ * (∫ x in V, frobNormSq (err_k x))) ≤
        CE.C₀ * (t * 4 + t⁻¹ * errL2 k) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hAB_int_le4 (le_of_lt ht))
        (mul_le_mul_of_nonneg_left herr_int_V.2 (inv_nonneg.mpr (le_of_lt ht)))) (le_of_lt hC0_pos)
    have h5 : CE.C₀ * (∫ x in V, frobNormSq (err_k x)) ≤ CE.C₀ * errL2 k :=
      mul_le_mul_of_nonneg_left herr_int_V.2 (le_of_lt hC0_pos)
    linarith
  -- Optimize t > 0: if errL2 k = 0 send t → 0⁺, else t = √(errL2 k) / 2!
  have hopt : CE.c₀ * (∫ x in { y : Euc N | χ y = 1 },
      frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤
      4 * CE.C₀ * Real.sqrt (errL2 k) + CE.C₀ * errL2 k +
        (etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k := by
    by_cases he0 : errL2 k = 0
    · rw [he0, Real.sqrt_zero, mul_zero, mul_zero, zero_add, zero_add]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := hmain_t (ε / (4 * CE.C₀)) (by positivity)
      rw [he0, mul_zero, add_zero, mul_zero, add_zero] at h1
      have hsimp : CE.C₀ * (ε / (4 * CE.C₀) * 4) = ε := by field_simp [ne_of_gt hC0_pos]
      linarith
    · have he_pos : 0 < errL2 k := lt_of_le_of_ne (herrL2_nn k) (Ne.symm he0)
      have h1 := hmain_t (Real.sqrt (errL2 k) / 2) (by positivity)
      have hsimp : CE.C₀ * (Real.sqrt (errL2 k) / 2 * 4 + (Real.sqrt (errL2 k) / 2)⁻¹ * errL2 k) =
          4 * CE.C₀ * Real.sqrt (errL2 k) := by
        have hsq : Real.sqrt (errL2 k) * Real.sqrt (errL2 k) = errL2 k := Real.mul_self_sqrt (herrL2_nn k)
        have hne : Real.sqrt (errL2 k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he_pos)
        field_simp [hne]; nlinarith
      linarith
  have hmul := mul_le_mul_of_nonneg_left hopt (inv_nonneg.mpr (le_of_lt CE.hc₀))
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt CE.hc₀), one_mul] at hmul

set_option maxHeartbeats 1200000 in
/-- **Proposition 8.4, Step 2a**: On the interior `B(0, b') \ P_0` (`0 < b' ≤ 1/2`), the limit
Radon measure `μ_lim` is bounded above by `|e(u_lim)|^2 L^N`. -/
private lemma energy_decay_step2a_interior_strong {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext)
    (u_lim : Euc N → Euc N) (μ_lim : Measure (Euc N))
    (a_pos a_neg : ℕ → AffineMapN N)
    (ha_rig : ∀ k, (a_pos k).IsRigid ∧ (a_neg k).IsRigid)
    (hu_lim : InLD u_lim (Metric.ball 0 1 \ D.P0))
    (hu_lim_le1 : (∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤ 1)
    (hL2_pos : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 ∩ { x | 0 < lastCoord hN (D.Q x) } →
      Tendsto (fun k => ∫ x in C, ‖(D.u' k x - (a_pos k).eval x) - u_lim x‖ ^ 2) atTop (𝓝 0))
    (hL2_neg : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN (D.Q x) < 0 } →
      Tendsto (fun k => ∫ x in C, ‖(D.u' k x - (a_neg k).eval x) - u_lim x‖ ^ 2) atTop (𝓝 0))
    (hμ_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      μ_lim U ≤ Filter.liminf (fun k => ENNReal.ofReal (∫ x in U \ D.E' k,
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))) atTop)
    (hEL : ∀ φ_test : Euc N → Euc N, InW12Loc φ_test (Metric.ball 0 1 \ D.P0) →
      (∀ x, x ∉ Metric.ball 0 (9 / 10) → φ_test x = 0) →
      IntegrableOn (fun x => frobNormSq (symGrad φ_test (Metric.ball 0 1 \ D.P0) x))
        (Metric.ball 0 1 \ D.P0) volume →
      (∫ x in Metric.ball 0 1 \ D.P0,
        frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))
          (symGrad φ_test (Metric.ball 0 1 \ D.P0) x)) = 0)
    {b' : ℝ} (hb'_pos : 0 < b') (hb'_le : b' ≤ 1 / 2) :
    μ_lim (Metric.ball (0 : Euc N) b' \ D.P0) ≤
      ENNReal.ofReal (∫ x in Metric.ball (0 : Euc N) b' \ D.P0,
        frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) := by
  have hlast_cont : Continuous (fun x : Euc N => lastCoord hN (D.Q x)) := by
    have heq : (fun x : Euc N => lastCoord hN (D.Q x)) = fun x => inner ℝ x D.ν₀ :=
      funext D.lastCoord_Q_eq_inner
    rw [heq]; fun_prop
  have hlast_cd : ContDiff ℝ ∞ (fun x : Euc N => lastCoord hN (D.Q x)) := by
    have heq : (fun x : Euc N => lastCoord hN (D.Q x)) = fun x => inner ℝ D.ν₀ x := by
      ext x; rw [D.lastCoord_Q_eq_inner, real_inner_comm]
    rw [heq]; exact (innerSL ℝ D.ν₀).contDiff
  have hP0_cl : IsClosed D.P0 := isClosed_eq hlast_cont continuous_const
  have hν₀_norm : ‖D.ν₀‖ = 1 := by simpa [Metric.mem_sphere] using D.hν₀_sph
  -- For any δ ∈ (0, 1/8), bound μ_lim (B(0, b') ∩ {δ < |lastCoord (Q x)|})!
  have hδ_bd : ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
      μ_lim (Metric.ball (0 : Euc N) b' ∩ { x | δ < |lastCoord hN (D.Q x)| }) ≤
        ENNReal.ofReal (∫ x in Metric.ball (0 : Euc N) b' \ D.P0,
          frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) := by
    intro δ hδ_pos hδ_lt
    -- Build smooth cutoffs χp (upper side) and χm (lower side) using ContDiffBump!
    let br : ContDiffBump (0 : Euc N) := ⟨b', 3 / 4, hb'_pos, by linarith⟩
    let bs : ContDiffBump (2 : ℝ) := ⟨2 - δ, 2 - δ / 2, by linarith, by linarith⟩
    let χp : Euc N → ℝ := fun x => br x * bs (lastCoord hN (D.Q x))
    let χm : Euc N → ℝ := fun x => br x * bs (-(lastCoord hN (D.Q x)))
    have hχp_cd : ContDiff ℝ ∞ χp := br.contDiff.mul (bs.contDiff.comp hlast_cd)
    have hχm_cd : ContDiff ℝ ∞ χm := br.contDiff.mul (bs.contDiff.comp hlast_cd.neg)
    have hχp_bd : ∀ x, 0 ≤ χp x ∧ χp x ≤ 1 := fun x =>
      ⟨mul_nonneg br.nonneg bs.nonneg, le_trans (mul_le_mul_of_nonneg_left bs.le_one br.nonneg) (by linarith [br.le_one (x := x)])⟩
    have hχm_bd : ∀ x, 0 ≤ χm x ∧ χm x ≤ 1 := fun x =>
      ⟨mul_nonneg br.nonneg bs.nonneg, le_trans (mul_le_mul_of_nonneg_left bs.le_one br.nonneg) (by linarith [br.le_one (x := x)])⟩
    have hχp_supp_side : tsupport χp ⊆ Metric.closedBall (0 : Euc N) (3 / 4) ∩ { x | δ / 2 ≤ lastCoord hN (D.Q x) } := by
      refine closure_minimal (fun x hx => ?_) (isClosed_closedBall.inter (isClosed_le continuous_const hlast_cont))
      have hbr_nz : br x ≠ 0 := fun h => hx (by simp [χp, h])
      have hbs_nz : bs (lastCoord hN (D.Q x)) ≠ 0 := fun h => hx (by simp [χp, h])
      have hxcl : x ∈ Metric.closedBall (0 : Euc N) (3 / 4) :=
        Metric.ball_subset_closedBall (br.support_eq ▸ hbr_nz)
      have hx_le1 : |lastCoord hN (D.Q x)| ≤ 3 / 4 := by
        rw [D.lastCoord_Q_eq_inner]
        have hx34 : ‖x‖ ≤ 3 / 4 := by simpa [Metric.mem_closedBall] using hxcl
        exact le_trans (abs_real_inner_le_norm _ _) (by rw [hν₀_norm, mul_one]; exact hx34)
      have hdist : dist (lastCoord hN (D.Q x)) 2 < 2 - δ / 2 := by
        have : lastCoord hN (D.Q x) ∈ Function.support bs := hbs_nz
        rw [bs.support_eq, Metric.mem_ball] at this; exact this
      rw [Real.dist_eq, abs_of_nonpos (by linarith [(abs_le.mp hx_le1).2])] at hdist
      exact ⟨hxcl, by change δ / 2 ≤ lastCoord hN (D.Q x); linarith⟩
    have hχm_supp_side : tsupport χm ⊆ Metric.closedBall (0 : Euc N) (3 / 4) ∩ { x | lastCoord hN (D.Q x) ≤ -(δ / 2) } := by
      refine closure_minimal (fun x hx => ?_) (isClosed_closedBall.inter (isClosed_le hlast_cont continuous_const))
      have hbr_nz : br x ≠ 0 := fun h => hx (by simp [χm, h])
      have hbs_nz : bs (-(lastCoord hN (D.Q x))) ≠ 0 := fun h => hx (by simp [χm, h])
      have hxcl : x ∈ Metric.closedBall (0 : Euc N) (3 / 4) :=
        Metric.ball_subset_closedBall (br.support_eq ▸ hbr_nz)
      have hx_le1 : |lastCoord hN (D.Q x)| ≤ 3 / 4 := by
        rw [D.lastCoord_Q_eq_inner]
        have hx34 : ‖x‖ ≤ 3 / 4 := by simpa [Metric.mem_closedBall] using hxcl
        exact le_trans (abs_real_inner_le_norm _ _) (by rw [hν₀_norm, mul_one]; exact hx34)
      have hdist : dist (-(lastCoord hN (D.Q x))) 2 < 2 - δ / 2 := by
        have : -(lastCoord hN (D.Q x)) ∈ Function.support bs := hbs_nz
        rw [bs.support_eq, Metric.mem_ball] at this; exact this
      rw [Real.dist_eq, abs_of_nonpos (by linarith [(abs_le.mp hx_le1).1])] at hdist
      exact ⟨hxcl, by change lastCoord hN (D.Q x) ≤ -(δ / 2); linarith⟩
    have hχp_cs : HasCompactSupport χp :=
      (isCompact_closedBall (0 : Euc N) (3 / 4)).of_isClosed_subset (isClosed_tsupport χp)
        (hχp_supp_side.trans inter_subset_left)
    have hχm_cs : HasCompactSupport χm :=
      (isCompact_closedBall (0 : Euc N) (3 / 4)).of_isClosed_subset (isClosed_tsupport χm)
        (hχm_supp_side.trans inter_subset_left)
    -- Apply energy_decay_step2a_cutoff with δ/2 (so tsupport ⊆ {|lastCoord| ≥ δ/2 > δ/4})!
    have hconv_p := energy_decay_step2a_cutoff D u_lim hu_lim hu_lim_le1 hEL χp (δ / 2) (by positivity)
      hχp_cd hχp_cs hχp_bd (fun x hx => ⟨Metric.closedBall_subset_ball (by norm_num) (hχp_supp_side hx).1, by
        have h1 : δ / 2 ≤ lastCoord hN (D.Q x) := (hχp_supp_side hx).2
        change (δ / 2) / 2 < |lastCoord hN (D.Q x)|
        rw [abs_of_pos (by linarith)]; linarith⟩)
      a_pos (fun k => (ha_rig k).1)
      (hL2_pos (tsupport χp) hχp_cs fun x hx => ⟨Metric.closedBall_subset_ball (by norm_num) (hχp_supp_side hx).1, by
        have h1 : δ / 2 ≤ lastCoord hN (D.Q x) := (hχp_supp_side hx).2
        change 0 < lastCoord hN (D.Q x); linarith⟩)
    have hconv_m := energy_decay_step2a_cutoff D u_lim hu_lim hu_lim_le1 hEL χm (δ / 2) (by positivity)
      hχm_cd hχm_cs hχm_bd (fun x hx => ⟨Metric.closedBall_subset_ball (by norm_num) (hχm_supp_side hx).1, by
        have h1 : lastCoord hN (D.Q x) ≤ -(δ / 2) := (hχm_supp_side hx).2
        change (δ / 2) / 2 < |lastCoord hN (D.Q x)|
        rw [abs_of_neg (by linarith)]; linarith⟩)
      a_neg (fun k => (ha_rig k).2)
      (hL2_neg (tsupport χm) hχm_cs fun x hx => ⟨Metric.closedBall_subset_ball (by norm_num) (hχm_supp_side hx).1, by
        have h1 : lastCoord hN (D.Q x) ≤ -(δ / 2) := (hχm_supp_side hx).2
        change lastCoord hN (D.Q x) < 0; linarith⟩)
    -- Show Vp := B(0, b') ∩ {δ < lastCoord (Q x)} ⊆ {χp = 1} and Vm := B(0, b') ∩ {lastCoord (Q x) < -δ} ⊆ {χm = 1}
    let Vp : Set (Euc N) := Metric.ball (0 : Euc N) b' ∩ { x | δ < lastCoord hN (D.Q x) }
    let Vm : Set (Euc N) := Metric.ball (0 : Euc N) b' ∩ { x | lastCoord hN (D.Q x) < -δ }
    have hVp_open : IsOpen Vp := Metric.isOpen_ball.inter (isOpen_lt continuous_const hlast_cont)
    have hVm_open : IsOpen Vm := Metric.isOpen_ball.inter (isOpen_lt hlast_cont continuous_const)
    have hVp_sub1 : Vp ⊆ { y : Euc N | χp y = 1 } := fun x ⟨hxB, hxl⟩ => by
      have hxl' : δ < lastCoord hN (D.Q x) := hxl
      have hbr1 : br x = 1 := br.one_of_mem_closedBall (Metric.ball_subset_closedBall hxB)
      have hx_le : lastCoord hN (D.Q x) ≤ 1 := by
        rw [D.lastCoord_Q_eq_inner]
        have hxlt : ‖x‖ < b' := by simpa [Metric.mem_ball] using hxB
        exact le_trans (le_abs_self _) (le_trans (abs_real_inner_le_norm _ _) (by rw [hν₀_norm, mul_one]; linarith))
      have hbs1 : bs (lastCoord hN (D.Q x)) = 1 := by
        refine bs.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith)]; dsimp only [bs]; linarith
      simp [χp, hbr1, hbs1]
    have hVm_sub1 : Vm ⊆ { y : Euc N | χm y = 1 } := fun x ⟨hxB, hxl⟩ => by
      have hxl' : lastCoord hN (D.Q x) < -δ := hxl
      have hbr1 : br x = 1 := br.one_of_mem_closedBall (Metric.ball_subset_closedBall hxB)
      have hx_ge : -1 ≤ lastCoord hN (D.Q x) := by
        rw [D.lastCoord_Q_eq_inner]
        have hxlt : ‖x‖ < b' := by simpa [Metric.mem_ball] using hxB
        have h1 := le_trans (abs_real_inner_le_norm x D.ν₀) (by rw [hν₀_norm, mul_one]; linarith : ‖x‖ * ‖D.ν₀‖ ≤ 1)
        exact (abs_le.mp h1).1
      have hbs1 : bs (-(lastCoord hN (D.Q x))) = 1 := by
        refine bs.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith)]; dsimp only [bs]; linarith
      simp [χm, hbr1, hbs1]
    -- Helper: from ∫_S |e(u'_k) - e(u_lim)|^2 → 0, deduce limsup ∫_{U \ E'_k} |e(u'_k)|^2 ≤ ∫_U |e(u_lim)|^2
    have hside_bd : ∀ (U S : Set (Euc N)), IsOpen U → U ⊆ Metric.ball (0 : Euc N) b' \ D.P0 → U ⊆ S →
        S ⊆ Metric.closedBall (0 : Euc N) (3 / 4) ∩ { x | δ / 2 ≤ |lastCoord hN (D.Q x)| } →
        Tendsto (fun k => ∫ x in S, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
          symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) atTop (𝓝 0) →
        μ_lim U ≤ ENNReal.ofReal (∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) := by
      intro U S hU_open hU_sub hUS hS_sub hS_conv
      have hU_sub1 : U ⊆ Metric.ball (0 : Euc N) 1 := hU_sub.trans (fun x hx => Metric.ball_subset_ball (by linarith) hx.1)
      have hU_subP0 : U ⊆ Metric.ball (0 : Euc N) 1 \ D.P0 := fun x hx => ⟨hU_sub1 hx, (hU_sub hx).2⟩
      have hS_subP0 : S ⊆ Metric.ball (0 : Euc N) 1 \ D.P0 := fun x hx =>
        ⟨Metric.closedBall_subset_ball (by norm_num) (hS_sub hx).1, fun hP => by
          have h0 : lastCoord hN (D.Q x) = 0 := hP
          have hle : δ / 2 ≤ |lastCoord hN (D.Q x)| := (hS_sub hx).2
          rw [h0, abs_zero] at hle; linarith⟩
      refine le_trans (hμ_lsc U hU_open hU_sub1) ?_
      have hreal_le : ∀ η : ℝ, 0 < η →
          Filter.liminf (fun k => ENNReal.ofReal (∫ x in U \ D.E' k,
            frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))) atTop ≤
          ENNReal.ofReal ((1 + η) * ∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) := by
        intro η hη
        have hlim_rhs : Tendsto (fun k => ENNReal.ofReal ((1 + η) * (∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) +
            (1 + η⁻¹) * ∫ x in S, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x))) atTop
            (𝓝 (ENNReal.ofReal ((1 + η) * ∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))) := by
          have h1 : Tendsto (fun k => (1 + η) * (∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) +
              (1 + η⁻¹) * ∫ x in S, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) atTop
              (𝓝 ((1 + η) * ∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x))) := by
            simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hS_conv.const_mul (1 + η⁻¹))
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        rw [← hlim_rhs.liminf_eq]
        have hev_τ : ∀ᶠ k in atTop, D.τ k < δ / 4 := by
          have := (Metric.tendsto_nhds.mp D.τ_tendsto_zero) (δ / 4) (by positivity)
          filter_upwards [this] with k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.rescaled_props k).2.1] at hk; exact hk
        refine Filter.liminf_le_liminf ?_
        filter_upwards [hev_τ] with k hτk
        refine ENNReal.ofReal_le_ofReal ?_
        have hS_subEk : S ⊆ Metric.ball (0 : Euc N) 1 \ D.E' k := fun x hx =>
          ⟨Metric.closedBall_subset_ball (by norm_num) (hS_sub hx).1, fun hE => by
            have hle : δ / 2 ≤ |lastCoord hN (D.Q x)| := (hS_sub hx).2
            linarith [(D.rescaled_props k).2.2.1 x hE]⟩
        have hpt : ∀ x : Euc N, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x) ≤
            (1 + η) * frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
            (1 + η⁻¹) * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x) := fun x => by
          unfold frobNormSq frobInner
          have h1 : ∀ i j : Fin N, (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x i j) ^ 2 ≤
              (1 + η) * (symGrad u_lim (Metric.ball 0 1 \ D.P0) x i j) ^ 2 +
              (1 + η⁻¹) * (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x i j -
                symGrad u_lim (Metric.ball 0 1 \ D.P0) x i j) ^ 2 := fun i j => by
            set a := symGrad u_lim (Metric.ball 0 1 \ D.P0) x i j
            set d := symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x i j - a
            have hA : symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x i j = a + d := by ring
            rw [hA]
            have hsq : 0 ≤ (Real.sqrt η * a - Real.sqrt η⁻¹ * d) ^ 2 := sq_nonneg _
            have hrt : Real.sqrt η * Real.sqrt η⁻¹ = 1 := by
              rw [← Real.sqrt_mul (le_of_lt hη), mul_inv_cancel₀ (ne_of_gt hη), Real.sqrt_one]
            have hexp : (Real.sqrt η * a - Real.sqrt η⁻¹ * d) ^ 2 = η * a ^ 2 - 2 * a * d + η⁻¹ * d ^ 2 := by
              have h1 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt (le_of_lt hη)
              have h2 : (Real.sqrt η⁻¹) ^ 2 = η⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (le_of_lt hη))
              calc (Real.sqrt η * a - Real.sqrt η⁻¹ * d) ^ 2
                  = (Real.sqrt η) ^ 2 * a ^ 2 - 2 * (Real.sqrt η * Real.sqrt η⁻¹) * a * d + (Real.sqrt η⁻¹) ^ 2 * d ^ 2 := by ring
                _ = η * a ^ 2 - 2 * a * d + η⁻¹ * d ^ 2 := by rw [h1, h2, hrt, mul_one]
            linarith
          calc ∑ i : Fin N, ∑ j : Fin N, symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x i j *
                symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x i j
              ≤ ∑ i : Fin N, ∑ j : Fin N, ((1 + η) * (symGrad u_lim (Metric.ball 0 1 \ D.P0) x i j *
                  symGrad u_lim (Metric.ball 0 1 \ D.P0) x i j) +
                (1 + η⁻¹) * ((symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                  symGrad u_lim (Metric.ball 0 1 \ D.P0) x) i j *
                  (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                  symGrad u_lim (Metric.ball 0 1 \ D.P0) x) i j)) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                  simpa only [sq, Matrix.sub_apply] using h1 i j
            _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hS_int : IntegrableOn (fun x => frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
            symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) S volume := by
          have hdom := (((D.rescaled_props k).2.2.2.1.2.mono_set hS_subEk).const_mul 2).add
            ((hu_lim.2.mono_set hS_subP0).const_mul 2)
          have h1 : ∀ (w : Euc N → Euc N) (O : Set (Euc N)), S ⊆ O → InW12Loc w O →
              ∀ i j : Fin N, AEStronglyMeasurable (fun x => symGrad w O x i j) (volume.restrict S) := fun w O hsub hw i j => by
            have hG : LocallyIntegrableOn (fun x => weakGrad w O x i j) S volume := by
              unfold weakGrad; simp only [hw, ↓reduceDIte]; exact ((Classical.choose_spec hw).1.2.1 i j).mono_set hsub
            have hG' : LocallyIntegrableOn (fun x => weakGrad w O x j i) S volume := by
              unfold weakGrad; simp only [hw, ↓reduceDIte]; exact ((Classical.choose_spec hw).1.2.1 j i).mono_set hsub
            have heq : (fun x => symGrad w O x i j) = fun x => (1 / 2 : ℝ) * (weakGrad w O x i j + weakGrad w O x j i) := by
              ext x; simp [symGrad, symPart, smul_eq_mul]
            rw [heq]; exact (hG.aestronglyMeasurable.add hG'.aestronglyMeasurable).const_mul (1 / 2)
          have haesm : AEStronglyMeasurable (fun x => frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
              symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (volume.restrict S) := by
            unfold frobNormSq frobInner
            exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
              ((h1 _ _ hS_subEk (D.rescaled_props k).2.2.2.1.1 i j).sub (h1 _ _ hS_subP0 hu_lim.1 i j)).mul
              ((h1 _ _ hS_subEk (D.rescaled_props k).2.2.2.1.1 i j).sub (h1 _ _ hS_subP0 hu_lim.1 i j))
          refine hdom.mono' haesm (ae_of_all _ fun x => ?_)
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (frobNormSq_nonneg _)]
          have ha := frobNormSq_add_le (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x)
            ((-1 : ℝ) • symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
          rw [frobNormSq_smul] at ha
          have heq : symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x + (-1 : ℝ) • symGrad u_lim (Metric.ball 0 1 \ D.P0) x =
              symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x - symGrad u_lim (Metric.ball 0 1 \ D.P0) x := by
            ext i j; simp [sub_eq_add_neg]
          rw [heq] at ha; linarith
        have hU_int_u : IntegrableOn (fun x => frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (U \ D.E' k) volume :=
          hu_lim.2.mono_set (sdiff_subset.trans hU_subP0)
        have hU_int_d : IntegrableOn (fun x => frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
            symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) (U \ D.E' k) volume :=
          hS_int.mono_set (sdiff_subset.trans hUS)
        calc (∫ x in U \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))
            ≤ ∫ x in U \ D.E' k, ((1 + η) * frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x) +
                (1 + η⁻¹) * frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                  symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => frobNormSq_nonneg _)
                ((hU_int_u.const_mul (1 + η)).add (hU_int_d.const_mul (1 + η⁻¹))) (ae_of_all _ hpt)
          _ = (1 + η) * (∫ x in U \ D.E' k, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) +
              (1 + η⁻¹) * (∫ x in U \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) := by
              rw [integral_add (hU_int_u.const_mul (1 + η)) (hU_int_d.const_mul (1 + η⁻¹)),
                  integral_const_mul, integral_const_mul]
          _ ≤ (1 + η) * (∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) +
              (1 + η⁻¹) * (∫ x in S, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x -
                symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (setIntegral_mono_set (hu_lim.2.mono_set hU_subP0)
                  (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall sdiff_subset)) (by positivity))
                (mul_le_mul_of_nonneg_left (setIntegral_mono_set hS_int
                  (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall (sdiff_subset.trans hUS))) (by positivity))
      have hlim0 : Tendsto (fun η : ℝ => ENNReal.ofReal ((1 + η) * ∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)))) := by
        let CU := ∫ x in U, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)
        have h1 : Tendsto (fun η : ℝ => (1 + η) * CU) (𝓝[>] 0) (𝓝 ((1 + 0) * CU)) :=
          (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).mul (tendsto_const_nhds (x := CU))).mono_left nhdsWithin_le_nhds
        simp only [add_zero, one_mul] at h1
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      exact ge_of_tendsto hlim0 (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => hreal_le η hη)
    -- Apply hside_bd to Vp and Vm and add!
    have hVp_sub : Vp ⊆ Metric.ball (0 : Euc N) b' \ D.P0 := fun x hx => ⟨hx.1, by
      have hxl : δ < lastCoord hN (D.Q x) := hx.2
      change lastCoord hN (D.Q x) ≠ 0; linarith⟩
    have hVm_sub : Vm ⊆ Metric.ball (0 : Euc N) b' \ D.P0 := fun x hx => ⟨hx.1, by
      have hxl : lastCoord hN (D.Q x) < -δ := hx.2
      change lastCoord hN (D.Q x) ≠ 0; linarith⟩
    have hSp_sub : { y : Euc N | χp y = 1 } ⊆ Metric.closedBall (0 : Euc N) (3 / 4) ∩ { x | δ / 2 ≤ |lastCoord hN (D.Q x)| } := fun x hx => by
      have hx1 : χp x = 1 := hx
      have hts := hχp_supp_side (subset_tsupport χp (show χp x ≠ 0 by rw [hx1]; norm_num))
      have h2 : δ / 2 ≤ lastCoord hN (D.Q x) := hts.2
      exact ⟨hts.1, by change δ / 2 ≤ |lastCoord hN (D.Q x)|; rw [abs_of_pos (by linarith)]; exact h2⟩
    have hSm_sub : { y : Euc N | χm y = 1 } ⊆ Metric.closedBall (0 : Euc N) (3 / 4) ∩ { x | δ / 2 ≤ |lastCoord hN (D.Q x)| } := fun x hx => by
      have hx1 : χm x = 1 := hx
      have hts := hχm_supp_side (subset_tsupport χm (show χm x ≠ 0 by rw [hx1]; norm_num))
      have h2 : lastCoord hN (D.Q x) ≤ -(δ / 2) := hts.2
      exact ⟨hts.1, by change δ / 2 ≤ |lastCoord hN (D.Q x)|; rw [abs_of_neg (by linarith)]; linarith⟩
    have hVp_bd := hside_bd Vp { y | χp y = 1 } hVp_open hVp_sub hVp_sub1 hSp_sub hconv_p
    have hVm_bd := hside_bd Vm { y | χm y = 1 } hVm_open hVm_sub hVm_sub1 hSm_sub hconv_m
    have heq_U : Metric.ball (0 : Euc N) b' ∩ { x | δ < |lastCoord hN (D.Q x)| } = Vp ∪ Vm := by
      ext x; simp only [Vp, Vm, mem_inter_iff, mem_union, mem_ofPred_eq, lt_abs]
      constructor
      · rintro ⟨h1, h2 | h2⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, Or.inl h2⟩; exact ⟨h1, Or.inr (by linarith)⟩
    have hdisj_V : Disjoint Vp Vm := Set.disjoint_left.mpr fun x h1 h2 => by
      have h1' : δ < lastCoord hN (D.Q x) := h1.2
      have h2' : lastCoord hN (D.Q x) < -δ := h2.2
      linarith
    have hint_Vp : IntegrableOn (fun x => frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) Vp volume :=
      hu_lim.2.mono_set (hVp_sub.trans (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))))
    have hint_Vm : IntegrableOn (fun x => frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) Vm volume :=
      hu_lim.2.mono_set (hVm_sub.trans (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))))
    rw [heq_U, measure_union hdisj_V hVm_open.measurableSet]
    calc μ_lim Vp + μ_lim Vm
        ≤ ENNReal.ofReal (∫ x in Vp, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) +
          ENNReal.ofReal (∫ x in Vm, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) :=
          add_le_add hVp_bd hVm_bd
      _ = ENNReal.ofReal (∫ x in Vp ∪ Vm, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) := by
          rw [← ENNReal.ofReal_add (integral_nonneg fun _ => frobNormSq_nonneg _) (integral_nonneg fun _ => frobNormSq_nonneg _),
              ← setIntegral_union hdisj_V hVm_open.measurableSet hint_Vp hint_Vm]
      _ ≤ ENNReal.ofReal (∫ x in Metric.ball (0 : Euc N) b' \ D.P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) :=
          ENNReal.ofReal_le_ofReal (setIntegral_mono_set
            (hu_lim.2.mono_set (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))))
            (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall (union_subset hVp_sub hVm_sub)))
  -- Let δ = 1 / (m + 10) → 0⁺ via monotone convergence of measures!
  let An : ℕ → Set (Euc N) := fun m => Metric.ball (0 : Euc N) b' ∩ { x | 1 / ((m : ℝ) + 10) < |lastCoord hN (D.Q x)| }
  have hAn_mono : Monotone An := fun m n hmn x ⟨hxB, hxl⟩ => ⟨hxB, by
    have hxl' : 1 / ((m : ℝ) + 10) < |lastCoord hN (D.Q x)| := hxl
    have h1 : (m : ℝ) + 10 ≤ (n : ℝ) + 10 := by exact_mod_cast Nat.add_le_add_right hmn 10
    have h2 : 1 / ((n : ℝ) + 10) ≤ 1 / ((m : ℝ) + 10) := one_div_le_one_div_of_le (by positivity) h1
    change 1 / ((n : ℝ) + 10) < |lastCoord hN (D.Q x)|; linarith⟩
  have hAn_union : (⋃ m : ℕ, An m) = Metric.ball (0 : Euc N) b' \ D.P0 := by
    ext x; simp only [An, BlowupData.P0, mem_iUnion, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
    constructor
    · rintro ⟨m, hxB, hxl⟩; exact ⟨hxB, fun h0 => by rw [h0, abs_zero] at hxl; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 10) by positivity]⟩
    · rintro ⟨hxB, hne⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
      refine ⟨m, hxB, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hm⟩
  conv_lhs => rw [← hAn_union, hAn_mono.measure_iUnion]
  exact iSup_le fun m => by
    change μ_lim (Metric.ball (0 : Euc N) b' ∩ { x | 1 / ((m : ℝ) + 10) < |lastCoord hN (D.Q x)| }) ≤ _
    exact hδ_bd (1 / ((m : ℝ) + 10)) (by positivity) (by
      have : (10 : ℝ) ≤ (m : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 : 1 / ((m : ℝ) + 10) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) this
      linarith)

set_option maxHeartbeats 1400000 in
/-- Single-step energy localization estimate for Proposition 8.4 Step 2b: for a good radius
`ρ_k ∈ (1/2, 11/20)` and slab scale `a ∈ (0, 1/40)` with `D.τ k < a / 400000` and all stopping
balls having `rB i ≤ a * D.rs k / 100`, bounds the normalized elastic energy in the inner tube
`B(0, ρ_k - 5 a) ∩ {|(Q y)_N| < a / 200000}` by the shell energy + wall/transfer error. -/
private lemma energy_decay_step2b_single_k {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext) (k : ℕ)
    {a ρ_k C_30 : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1 / 40)
    (hρ_lo : 1 / 2 < ρ_k) (hρ_hi : ρ_k < 11 / 20) (hC30_pos : 0 < C_30)
    (hflat : betaK (D.Ms k).K (D.xs k) (D.rs k) + etaK (D.Ms k).K (D.xs k) (D.rs k) ≤ barEpsFlat hN ext)
    (hτ_small : D.τ k < a / 2000000)
    (ι : Type) [Countable ι] (xB : ι → Euc N) (rB : ι → ℝ) (δ : Euc N → ℝ)
    (hrB : ∀ i, xB i ∈ (D.Ms k).K ∩ Metric.ball (D.xs k) (9 * D.rs k / 10) ∧
      rB i = stopM hN ext * stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i) ∧
      0 < rB i ∧ rB i ≤ D.rs k / 200)
    (hrB_a : ∀ i, rB i ≤ a * D.rs k / 100)
    (hδ_bd : ∀ x, 0 ≤ δ x ∧ δ x ≤ D.rs k / 4)
    (hδ_ball : ∀ x, 0 < δ x → ∃ i : ι, x ∈ Metric.ball (xB i) (9 * rB i) ∧ δ x ≤ ‖x - xB i‖ + rB i)
    (hδ_geom : IsGeometricFunction (D.Es k) (D.xs k) (D.rs k) (ρ_k * D.rs k) (32 * stopTau hN ext) δ)
    (hIρ_sum :
      let Iρ : Set ι := { i | (Metric.ball (xB i) (30 * rB i) ∩ Metric.sphere (D.xs k) (ρ_k * D.rs k)).Nonempty }
      (∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1))) ≤
        ENNReal.ofReal (C_30 *
          (betaK (D.Ms k).K (D.xs k) (D.rs k) *
            badMass (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) +
           etaK (D.Ms k).K (D.xs k) (D.rs k)) * (D.rs k) ^ (N - 1)))
    (hΓρ_cl :
      let Iρ : Set ι := { i | (Metric.ball (xB i) (30 * rB i) ∩ Metric.sphere (D.xs k) (ρ_k * D.rs k)).Nonempty }
      let Γρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.sphere (xB i) (30 * rB i)
      closure Γρ \ Γρ ⊆ Metric.sphere (D.xs k) (ρ_k * D.rs k) ∩ (D.Ms k).K) :
    let Ta' : Set (Euc N) := Metric.ball (0 : Euc N) (ρ_k - 5 * a) ∩ { y | |lastCoord hN (D.Q y)| < a / 200000 }
    let Shell' : Set (Euc N) :=
      ((Metric.closedBall (0 : Euc N) (ρ_k + a) ∩ { y | |lastCoord hN (D.Q y)| ≤ 2 * a }) \ Ta') ∪
      (Metric.closedBall (0 : Euc N) (ρ_k + a) \ Metric.ball (0 : Euc N) (ρ_k - 5 * a))
    (∫ y in Ta' \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) ≤
      (CE.C₀ / CE.c₀) * ext.C_LL_ext *
        (∫ y in Shell' \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) +
      CE.c₀⁻¹ * (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 + 1) *
        (betaK (D.Ms k).K (D.xs k) (D.rs k) *
          badMass (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) +
         etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) / D.ωs k := by
  intro Ta' Shell'
  set xk := D.xs k
  set rk := D.rs k
  set Mk := D.Ms k
  set Ek := D.Es k
  set νk := D.νs k
  set ρ := ρ_k * rk
  set a' := a * rk
  set τ := stopTau hN ext
  set τ₁ := stopTau1 hN ext
  set Mstop := stopM hN ext
  have hrk : 0 < rk := D.hrs k
  have hωk : 0 < D.ωs k := D.hωs_pos k
  have ha'_pos : 0 < a' := mul_pos ha_pos hrk
  have hρ_lo' : rk / 2 ≤ ρ := by dsimp only [ρ]; nlinarith
  have hρ_hi' : ρ ≤ 3 * rk / 4 := by dsimp only [ρ]; nlinarith
  have hν₀_norm : ‖D.ν₀‖ = 1 := by simpa [Metric.mem_sphere] using D.hν₀_sph
  have hE_cl : IsRelClosedIn Ek (Metric.ball xk rk) := (D.hEs_ν k).1
  have hKE : Mk.K ∩ Metric.ball xk rk ⊆ Ek := (D.hEs_ν k).2.2.1
  have hE_sep : SeparatesWith Ek xk rk νk := (D.hEs_ν k).2.2.2.2.1
  have hxkE : xk ∈ Ek := hKE ⟨D.hxs k, Metric.mem_ball_self hrk⟩
  have hK_fin : hausdorffEuc (N - 1) (Mk.K ∩ Metric.ball xk rk) < ⊤ :=
    lt_of_le_of_lt (ext.ahlfors_regularity Mk xk rk hrk (D.hBs k) (D.hhs k)).2.1 ENNReal.ofReal_lt_top
  have hE_fin : hausdorffEuc (N - 1) (Ek ∩ Metric.ball xk rk) < ⊤ := by
    have hsub : Ek ∩ Metric.ball xk rk ⊆ (Mk.K ∩ Metric.ball xk rk) ∪ (Ek \ Mk.K) := fun z ⟨hzE, hzB⟩ => by
      by_cases hzK : z ∈ Mk.K; exact Or.inl ⟨hzK, hzB⟩; exact Or.inr ⟨hzE, hzK⟩
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hK_fin, (D.hEs_ν k).2.2.2.2.2⟩)
  -- Enlarged 1-Lipschitz geometric function δt(x) = max (δ x) (min a' (max 0 ((ρ - ‖x - xk‖) / 4)))
  let δt : Euc N → ℝ := fun x => max (δ x) (min a' (max 0 ((ρ - ‖x - xk‖) / 4)))
  have hδ_le_a : ∀ x, δ x ≤ a' / 10 := fun x => by
    by_cases hpos : 0 < δ x
    · obtain ⟨i, hxi, hle⟩ := hδ_ball x hpos
      have hdist : ‖x - xB i‖ < 9 * rB i := by simpa [Metric.mem_ball, dist_eq_norm] using hxi
      have hri := hrB_a i
      linarith
    · push Not at hpos; linarith
  have hδt_lip : LipschitzWith 1 δt := by
    have h1 : LipschitzWith 1 (fun x : Euc N => (ρ - ‖x - xk‖) / 4) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have heq : (ρ - ‖x - xk‖) / 4 - (ρ - ‖y - xk‖) / 4 = (‖y - xk‖ - ‖x - xk‖) / 4 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have htri := abs_norm_sub_norm_le (y - xk) (x - xk)
      have hsub : (y - xk) - (x - xk) = y - x := by abel
      rw [hsub] at htri
      rw [dist_eq_norm, norm_sub_rev x y]; linarith [abs_nonneg (‖y - xk‖ - ‖x - xk‖)]
    have h2 : LipschitzWith 1 (fun x : Euc N => max (0 : ℝ) ((ρ - ‖x - xk‖) / 4)) :=
      ((LipschitzWith.const (0 : ℝ)).max h1).weaken (by simp)
    have h3 : LipschitzWith 1 (fun x : Euc N => min a' (max (0 : ℝ) ((ρ - ‖x - xk‖) / 4))) :=
      ((LipschitzWith.const a').min h2).weaken (by simp)
    exact (hδ_geom.1.max h3).weaken (by simp)
  have hδt_le_a' : ∀ x, δt x ≤ a' := fun x => max_le (by linarith [hδ_le_a x]) (min_le_left _ _)
  have hδt_geom : IsGeometricFunction Ek xk rk ρ (32 * τ) δt := by
    refine ⟨hδt_lip, fun x hx => ?_, fun x hx r hlt hle => ?_⟩
    · refine ⟨le_trans (hδ_geom.2.1 x hx).1 (le_max_left _ _), le_trans (hδt_le_a' x) (by dsimp only [a']; nlinarith)⟩
    · exact hδ_geom.2.2 x hx r (lt_of_le_of_lt (le_max_left _ _) hlt) hle
  -- Check 8 * betaBil Ek xk rk ≤ 32 * τ and 32 * τ ≤ 10^{-8}
  have hβ_half : betaK Mk.K xk rk ≤ 1 / 2 := by
    have h1 : barEpsFlat hN ext ≤ τ / (400 * Mstop) := min_le_left _ _
    have h2 : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
    have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have h3 : τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 := by
      calc τ / (400 * Mstop) ≤ (10 : ℝ) ^ (-10 : ℤ) / (400 * Mstop) := div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h4 : (10 : ℝ) ^ (-10 : ℤ) / 400 ≤ 1 / 2 := by norm_num
    linarith [etaK_nonneg (K := Mk.K) (x₀ := xk) hrk]
  have h8bil : 8 * betaBil Ek xk rk ≤ 32 * τ := by
    have hbil_le : betaBil Ek xk rk ≤ 2 * betaK Ek xk rk := lemma_6_3_bilat_sep hN hrk hxkE ⟨νk, hE_sep⟩
    have hβE_eq : betaK Ek xk rk = betaK Mk.K xk rk := betaK_minSepExt_eq hN hrk (D.hxs k) (D.hEs k)
    have hβ_le_bar : betaK Mk.K xk rk ≤ barEpsFlat hN ext := by
      linarith [etaK_nonneg (K := Mk.K) (x₀ := xk) hrk]
    have hβ_le_τ : betaK Mk.K xk rk ≤ τ / (400 * Mstop) :=
      le_trans hβ_le_bar (min_le_left _ _)
    have hM1 : (1 : ℝ) ≤ Mstop := by dsimp only [Mstop, stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have hdiv : τ / (400 * Mstop) ≤ τ := by rw [div_le_iff₀ (by positivity)]; nlinarith [stopTau_pos hN ext]
    linarith [stopTau_pos hN ext]
  have h32τ_pos : 0 < 32 * τ := by linarith [stopTau_pos hN ext]
  have h32τ_le : 32 * τ ≤ (10 : ℝ) ^ (-8 : ℤ) := by
    have : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
    have hnum : (32 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ (10 : ℝ) ^ (-8 : ℤ) := by norm_num
    linarith
  have hLD := inLD_ball_of_minSepExt hN ext Mk hrk (D.hBs k) (D.hhs k) (D.hEs k)
  have hExt := ext.ll23_extension_lemma Ek xk νk rk ρ (32 * τ) δt Mk.u
    hrk hρ_lo' hρ_hi' h32τ_pos h32τ_le hE_cl hxkE hE_sep h8bil hδt_geom hLD.1
  set Ωp := polarCompPos Ek xk rk νk
  set Ωm := polarCompNeg Ek xk rk νk
  set W := geomTube Ek xk ρ δt
  set W10 := geomTube10 Ek xk ρ δt
  set Z := geomWall Ek xk ρ δt
  set Dshell := geomShell Ek xk ρ δt
  obtain ⟨vp, vm, hvp_w12, hvm_w12, hvp_eq, hvm_eq, hvp_int, hvm_int, _, hvpvm_shell⟩ := hExt.2
  set Iρ : Set ι := { i | (Metric.ball (xB i) (30 * rB i) ∩ Metric.sphere xk ρ).Nonempty }
  set Γρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.sphere (xB i) (30 * rB i)
  set Bρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.ball (xB i) (30 * rB i)
  -- Check Bρ ∪ Γρ ⊆ B(xk, 9 rk / 10) and Z ⊆ Bρ and W10 ∪ Z ⊆ B(xk, 9 rk / 10)
  have hBρ_sub9 : ∀ i ∈ Iρ, Metric.closedBall (xB i) (30 * rB i) ⊆ Metric.ball xk (9 * rk / 10) := by
    intro i ⟨w, hwB, hwS⟩ z hz
    rw [Metric.mem_ball] at hwB ⊢
    have hdw : dist w xk = ρ := Metric.mem_sphere.mp hwS
    have hdz : dist z (xB i) ≤ 30 * rB i := Metric.mem_closedBall.mp hz
    have hri : rB i ≤ rk / 200 := (hrB i).2.2.2
    have h1 := dist_triangle z (xB i) w
    have h2 := dist_triangle z w xk
    rw [dist_comm (xB i) w] at h1
    dsimp only [ρ] at hdw; nlinarith
  have hZ_sub_Bρ : Z ⊆ Bρ := by
    intro y hy
    obtain ⟨x, hx, hy'⟩ := mem_iUnion₂.mp hy
    obtain ⟨⟨w, hwB, hwS⟩, hyB⟩ := mem_iUnion.mp hy'
    have hδ_eq : δt x = δ x := by
      dsimp only [δt]
      refine max_eq_left ?_
      by_contra hlt; push Not at hlt
      have hpos : 0 < min a' (max 0 ((ρ - ‖x - xk‖) / 4)) := lt_of_le_of_lt (hδ_bd x).1 hlt
      have hpos2 : 0 < (ρ - ‖x - xk‖) / 4 := by
        have := (lt_min_iff.mp hpos).2
        rcases lt_max_iff.mp this with h0 | h1; exact absurd h0 (lt_irrefl 0); exact h1
      have hle4 : δt x ≤ (ρ - ‖x - xk‖) / 4 := by
        dsimp only [δt]; rw [max_eq_right (le_of_lt hlt)]
        exact le_trans (min_le_right _ _) (max_le (le_of_lt hpos2) le_rfl)
      have hdw : dist w xk = ρ := Metric.mem_sphere.mp hwS
      have hwx : dist w x < 50 * (δt x / 100000) := Metric.mem_ball.mp hwB
      have htri : dist w xk ≤ dist w x + dist x xk := dist_triangle w x xk
      rw [dist_eq_norm x xk] at htri
      linarith
    have hδ_pos : 0 < δ x := by
      have : dist y x < 10 * (δt x / 100000) := Metric.mem_ball.mp hyB
      rw [hδ_eq] at this; linarith [dist_nonneg (x := y) (y := x)]
    obtain ⟨i, hxi, hδ_le⟩ := hδ_ball x hδ_pos
    have hxi_lt : dist x (xB i) < 9 * rB i := Metric.mem_ball.mp hxi
    have hδ_lt10 : δ x < 10 * rB i := by rw [← dist_eq_norm] at hδ_le; linarith
    have hi_Iρ : i ∈ Iρ := by
      refine ⟨w, ?_, hwS⟩
      rw [Metric.mem_ball] at hwB ⊢; rw [hδ_eq] at hwB
      linarith [dist_triangle w x (xB i)]
    refine mem_iUnion₂.mpr ⟨i, hi_Iρ, ?_⟩
    rw [Metric.mem_ball] at hyB ⊢; rw [hδ_eq] at hyB
    linarith [dist_triangle y x (xB i)]
  have hW10_sub9 : W10 ∪ Z ⊆ Metric.ball xk (9 * rk / 10) := by
    rintro y (hy | hy)
    · obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.mp hy
      rw [Metric.mem_ball] at hyB ⊢
      have hx_le : dist x xk ≤ ρ := Metric.mem_closedBall.mp hx.2
      have hδle := hδt_le_a' x
      dsimp only [ρ, a'] at hx_le hδle; nlinarith [dist_triangle y x xk]
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hZ_sub_Bρ hy)
      exact hBρ_sub9 i hi (Metric.ball_subset_closedBall hyi)
  -- Define competitor crack G := Ek ∪ Γρ
  let G : Set (Euc N) := Ek ∪ Γρ
  have hG_cl : IsRelClosedIn G (Metric.ball xk rk) := by
    obtain ⟨hE_sub, FE, hFE_cl, hEF⟩ := hE_cl
    have hΓ_sub : Γρ ⊆ Metric.ball xk rk := fun z hz => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      exact Metric.ball_subset_ball (by linarith) (hBρ_sub9 i hi (Metric.sphere_subset_closedBall hzi))
    have hclΓ_sub : closure Γρ ⊆ Ek ∪ Γρ := fun z hz => by
      by_cases hzΓ : z ∈ Γρ
      · exact Or.inr hzΓ
      · left
        have ⟨hzS, hzK⟩ := hΓρ_cl ⟨hz, hzΓ⟩
        have hzB : z ∈ Metric.ball xk rk := by rw [Metric.mem_ball, Metric.mem_sphere.mp hzS]; linarith
        exact hKE ⟨hzK, hzB⟩
    refine ⟨union_subset hE_sub hΓ_sub, FE ∪ closure Γρ, hFE_cl.union isClosed_closure, ?_⟩
    ext z; simp only [G, mem_inter_iff, mem_union, hEF]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr (subset_closure h), hΓ_sub h⟩
    · rintro ⟨(h1 | h2), hzB⟩
      · exact Or.inl ⟨h1, hzB⟩
      · rcases hclΓ_sub h2 with hE | hΓ
        · exact Or.inl ((Set.ext_iff.mp hEF z).mp hE)
        · exact Or.inr hΓ
  have hG_eq9 : G \ Metric.ball xk (9 * rk / 10) = Ek \ Metric.ball xk (9 * rk / 10) := by
    have hΓ_sub9 : Γρ ⊆ Metric.ball xk (9 * rk / 10) := fun z hz => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      exact hBρ_sub9 i hi (Metric.sphere_subset_closedBall hzi)
    ext z; simp only [G, Set.mem_sdiff, mem_union]; constructor
    · rintro ⟨(h1 | h2), hnot⟩; exact ⟨h1, hnot⟩; exact absurd (hΓ_sub9 h2) hnot
    · rintro ⟨h1, hnot⟩; exact ⟨Or.inl h1, hnot⟩
  -- Hausdorff measure bound for Γρ
  have hΓ_meas : hausdorffEuc (N - 1) Γρ ≤ ENNReal.ofReal
      (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 *
        (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk) * rk ^ (N - 1)) := by
    have heq_u : Γρ = ⋃ i : Iρ, Metric.sphere (xB i.val) (30 * rB i.val) := by ext z; simp [Γρ]
    rw [heq_u]
    calc hausdorffEuc (N - 1) (⋃ i : Iρ, Metric.sphere (xB i.val) (30 * rB i.val))
        ≤ ∑' i : Iρ, hausdorffEuc (N - 1) (Metric.sphere (xB i.val) (30 * rB i.val)) := measure_iUnion_le _
      _ = ∑' i : Iρ, ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
          refine tsum_congr fun i => ?_
          have hsph := (ext.afp00_hausdorff_disk_sphere (xB i.val) D.ν₀ (30 * rB i.val)
            (by linarith [(hrB i.val).2.2.1]) D.hν₀_sph).2
          have hσ := unitSphereArea_pos hN
          rw [hsph, mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1)) * ∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1)) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1)) *
            ENNReal.ofReal (C_30 * (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk) * rk ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hIρ_sum zero_le
      _ = ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 *
            (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk) * rk ^ (N - 1)) := by
          have hσ := unitSphereArea_pos hN
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hG_fin : hausdorffEuc (N - 1) (G ∩ Metric.ball xk rk) < ⊤ := by
    have hsub : G ∩ Metric.ball xk rk ⊆ (Ek ∩ Metric.ball xk rk) ∪ Γρ := fun z ⟨hzG, hzB⟩ =>
      hzG.elim (fun h => Or.inl ⟨h, hzB⟩) Or.inr
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hE_fin, lt_of_le_of_lt hΓ_meas ENNReal.ofReal_lt_top⟩)
  -- Boundary avoidance at sphere xk ρ for δt!
  have hno_cross : ∀ y ∈ Metric.sphere xk ρ \ (Ek ∪ Bρ),
      ∃ ε > 0, ∀ z ∈ Metric.ball y ε ∩ Metric.ball xk ρ,
        z ∉ ⋃ x ∈ Ek ∩ Metric.closedBall xk ρ, Metric.ball x (2 * δt x) := by
    intro y ⟨hyS, hynot⟩
    have hynotE : y ∉ Ek := fun h => hynot (Or.inl h)
    have hynotB : y ∉ Bρ := fun h => hynot (Or.inr h)
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ z ∈ Metric.ball y (1 / ((n : ℝ) + 1)) ∩ Metric.ball xk ρ,
        ∃ x ∈ Ek ∩ Metric.closedBall xk ρ, z ∈ Metric.ball x (2 * δt x) := fun n => by
      obtain ⟨z, hz, hzU⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hzU
      exact ⟨z, hz, x, hx, hzx⟩
    choose zn hzn xn hxn hzxn using hseq
    -- For every n, either δt (xn n) = δ (xn n) (so ∃ i, dist zn (xB i) < 29 rB i and dist zn xn < 20 rB i)
    -- or δt (xn n) ≤ (ρ - dist (xn n) xk) / 4 (so dist zn xn < dist y zn)!
    have hclose : ∀ n : ℕ, dist (zn n) (xn n) ≤ 20 * dist y (zn n) := fun n => by
      have hdy : dist y xk = ρ := Metric.mem_sphere.mp hyS
      by_cases hδmax : δ (xn n) ≥ min a' (max 0 ((ρ - ‖xn n - xk‖) / 4))
      · have hδt_eq : δt (xn n) = δ (xn n) := max_eq_left hδmax
        have hzx : dist (zn n) (xn n) < 2 * δ (xn n) := by
          have := Metric.mem_ball.mp (hzxn n); rwa [hδt_eq] at this
        have hδpos : 0 < δ (xn n) := by linarith [dist_nonneg (x := zn n) (y := xn n)]
        obtain ⟨i, hxi, hδle⟩ := hδ_ball (xn n) hδpos
        have hxi_lt : dist (xn n) (xB i) < 9 * rB i := Metric.mem_ball.mp hxi
        rw [← dist_eq_norm] at hδle
        have hdz_i : dist (zn n) (xB i) < 29 * rB i := by linarith [dist_triangle (zn n) (xn n) (xB i)]
        have hri_le : rB i ≤ dist y (zn n) := by
          by_contra hgt; push Not at hgt
          have hy_i : y ∈ Metric.ball (xB i) (30 * rB i) := by
            rw [Metric.mem_ball]; linarith [dist_triangle y (zn n) (xB i)]
          exact hynotB (mem_iUnion₂.mpr ⟨i, ⟨y, hy_i, hyS⟩, hy_i⟩)
        linarith
      · push Not at hδmax
        have hδt_eq : δt (xn n) = min a' (max 0 ((ρ - ‖xn n - xk‖) / 4)) := max_eq_right (le_of_lt hδmax)
        have hzx : dist (zn n) (xn n) < 2 * δt (xn n) := Metric.mem_ball.mp (hzxn n)
        have hpos : 0 < min a' (max 0 ((ρ - ‖xn n - xk‖) / 4)) := by
          rw [← hδt_eq]; linarith [dist_nonneg (x := zn n) (y := xn n)]
        have hle4 : δt (xn n) ≤ (ρ - dist (xn n) xk) / 4 := by
          rw [hδt_eq, dist_eq_norm]
          exact le_trans (min_le_right _ _) (max_le (by
            rcases lt_max_iff.mp (lt_min_iff.mp hpos).2 with h0 | h1
            · exact absurd h0 (lt_irrefl 0)
            · exact le_of_lt h1) le_rfl)
        have h1 : dist (zn n) xk ≤ dist (zn n) (xn n) + dist (xn n) xk := dist_triangle _ _ _
        have h2 : ρ ≤ dist y (zn n) + dist (zn n) xk := by rw [← hdy]; exact dist_triangle y (zn n) xk
        linarith [dist_nonneg (x := y) (y := zn n)]
    -- Hence xn → y, contradicting y ∉ Ek (since Ek is relatively closed in B(xk, rk) and y ∈ B(xk, rk))!
    obtain ⟨_, FE, hFE_cl, hEF⟩ := hE_cl
    have hy_FE : y ∈ FE := by
      rw [← hFE_cl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 21 by positivity)
      refine ⟨xn n, (hEF ▸ (hxn n).1).1, ?_⟩
      have hdyz : dist y (zn n) < 1 / ((n : ℝ) + 1) := by
        rw [dist_comm]; exact Metric.mem_ball.mp (hzn n).1
      have htri := dist_triangle y (zn n) (xn n)
      linarith [hclose n]
    have hy_B : y ∈ Metric.ball xk rk := by rw [Metric.mem_ball, Metric.mem_sphere.mp hyS]; linarith
    exact hynotE (hEF.symm ▸ ⟨hy_FE, hy_B⟩)
  -- Partition open set O := B(xk, rk) \ G into 4 pairwise disjoint open sets U0, Uout, Up, Um!
  let O : Set (Euc N) := Metric.ball xk rk \ G
  have hO_open : IsOpen O := isOpen_sdiff_relClosed Metric.isOpen_ball hG_cl
  have hBE_open : IsOpen (Metric.ball xk rk \ Ek) := isOpen_sdiff_relClosed Metric.isOpen_ball hE_cl
  have hΩ_disj : Disjoint Ωp Ωm := by
    rw [Set.disjoint_left]; intro y hyp hym
    have heq : Ωp = Ωm := (connectedComponentIn_eq hyp).trans (connectedComponentIn_eq hym).symm
    have hνk_norm : ‖νk‖ = 1 := by simpa [Metric.mem_sphere] using hE_sep.1.1
    have hβE_eq : betaK Ek xk rk = betaK Mk.K xk rk := betaK_minSepExt_eq hN hrk (D.hxs k) (D.hEs k)
    have hβE_nn : 0 ≤ betaK Ek xk rk := by rw [hβE_eq]; exact betaK_nonneg hN hrk (D.hxs k)
    have hp : xk + (((1 + betaK Ek xk rk) / 2) * rk) • νk ∈ polarCapPos xk rk (betaK Ek xk rk * rk) νk :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hνk_norm, mul_one,
            abs_of_pos (by nlinarith [hE_sep.2.1])]; nlinarith [hE_sep.2.1],
       by rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνk_norm]; nlinarith [hE_sep.2.1]⟩
    have hm : xk - (((1 + betaK Ek xk rk) / 2) * rk) • νk ∈ polarCapNeg xk rk (betaK Ek xk rk * rk) νk :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hνk_norm, mul_one,
            abs_of_pos (by nlinarith [hE_sep.2.1])]; nlinarith [hE_sep.2.1],
       by rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνk_norm]; nlinarith [hE_sep.2.1]⟩
    have hpO : xk + (((1 + betaK Ek xk rk) / 2) * rk) • νk ∈ Metric.ball xk rk \ Ek :=
      ⟨hp.1, fun hIn => by have := (D.hEs_ν k).2.2.2.1 _ hIn; rw [← hβE_eq] at this; linarith [hp.2, le_abs_self (inner ℝ (xk + (((1 + betaK Ek xk rk) / 2) * rk) • νk - xk) νk)]⟩
    have hmO : xk - (((1 + betaK Ek xk rk) / 2) * rk) • νk ∈ Metric.ball xk rk \ Ek :=
      ⟨hm.1, fun hIn => by have := (D.hEs_ν k).2.2.2.1 _ hIn; rw [← hβE_eq] at this; linarith [hm.2, neg_le_abs (inner ℝ (xk - (((1 + betaK Ek xk rk) / 2) * rk) • νk - xk) νk)]⟩
    have hm_in_p : xk - (((1 + betaK Ek xk rk) / 2) * rk) • νk ∈ Ωp := by
      rw [heq]; exact mem_connectedComponentIn hmO
    have hjoin := isPathConnected_of_isOpen_isPreconnected hBE_open.connectedComponentIn
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hpO) hm_in_p
    exact hE_sep.2.2 _ hp _ hm (hjoin.mono (connectedComponentIn_subset _ _))
  have hcomp_wall : ∀ z ∈ O, connectedComponentIn O z ⊆ Bρ ∨ Disjoint (connectedComponentIn O z) Bρ := by
    intro z hz
    let U := connectedComponentIn O z
    by_cases hhit : (U ∩ Bρ).Nonempty
    · left
      obtain ⟨w, hwU, hwB⟩ := hhit
      obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hwB
      have hsub_i : U ⊆ Metric.ball (xB i) (30 * rB i) := by
        intro u huU; by_contra hu_not
        have hu_out : u ∈ (Metric.closedBall (xB i) (30 * rB i))ᶜ := fun hcl => by
          have hsph : u ∈ Metric.sphere (xB i) (30 * rB i) := by
            rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
              (not_lt.mp (by simpa [Metric.mem_ball] using hu_not))
          exact (connectedComponentIn_subset O z huU).2 (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hsph⟩))
        have hcov : U ⊆ Metric.ball (xB i) (30 * rB i) ∪ (Metric.closedBall (xB i) (30 * rB i))ᶜ := fun x hx => by
          by_cases hxB : x ∈ Metric.ball (xB i) (30 * rB i)
          · exact Or.inl hxB
          · right; intro hcl
            have hsph : x ∈ Metric.sphere (xB i) (30 * rB i) := by
              rw [Metric.mem_sphere]; exact le_antisymm (Metric.mem_closedBall.mp hcl)
                (not_lt.mp (by simpa [Metric.mem_ball] using hxB))
            exact (connectedComponentIn_subset O z hx).2 (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hsph⟩))
        obtain ⟨y, _, hy1, hy2⟩ := isPreconnected_connectedComponentIn _ _
          Metric.isOpen_ball isClosed_closedBall.isOpen_compl hcov ⟨w, hwU, hwi⟩ ⟨u, huU, hu_out⟩
        exact hy2 (Metric.ball_subset_closedBall hy1)
      exact hsub_i.trans (subset_biUnion_of_mem (u := fun j => Metric.ball (xB j) (30 * rB j)) hi)
    · right; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit)
  let U0 : Set (Euc N) := { z ∈ O | connectedComponentIn O z ⊆ Bρ ∨
      (Disjoint (connectedComponentIn O z) Bρ ∧ Disjoint (connectedComponentIn O z) (Ωp ∪ Ωm) ∧
        connectedComponentIn O z ⊆ Metric.ball xk ρ) }
  let Uout : Set (Euc N) := { z ∈ O | Disjoint (connectedComponentIn O z) Bρ ∧
      Disjoint (connectedComponentIn O z) (Ωp ∪ Ωm) ∧
      Disjoint (connectedComponentIn O z) (Metric.closedBall xk ρ) }
  let Up : Set (Euc N) := { z ∈ O | Disjoint (connectedComponentIn O z) Bρ ∧ connectedComponentIn O z ⊆ Ωp }
  let Um : Set (Euc N) := { z ∈ O | Disjoint (connectedComponentIn O z) Bρ ∧ connectedComponentIn O z ⊆ Ωm }
  have hopen_of_comp : ∀ P : Set (Euc N) → Prop, IsOpen { z ∈ O | P (connectedComponentIn O z) } := fun P => by
    rw [isOpen_iff_forall_mem_open]; intro z ⟨hzO, hPz⟩
    refine ⟨connectedComponentIn O z, fun w hw => ⟨connectedComponentIn_subset O z hw, by rwa [← connectedComponentIn_eq hw]⟩,
      hO_open.connectedComponentIn, mem_connectedComponentIn hzO⟩
  have hU0_open : IsOpen U0 := hopen_of_comp fun U => U ⊆ Bρ ∨ (Disjoint U Bρ ∧ Disjoint U (Ωp ∪ Ωm) ∧ U ⊆ Metric.ball xk ρ)
  have hUout_open : IsOpen Uout := hopen_of_comp fun U => Disjoint U Bρ ∧ Disjoint U (Ωp ∪ Ωm) ∧ Disjoint U (Metric.closedBall xk ρ)
  have hUp_open : IsOpen Up := hopen_of_comp fun U => Disjoint U Bρ ∧ U ⊆ Ωp
  have hUm_open : IsOpen Um := hopen_of_comp fun U => Disjoint U Bρ ∧ U ⊆ Ωm
  have hO_cov : O = U0 ∪ Uout ∪ Up ∪ Um := by
    ext z; constructor
    · intro hz
      rcases hcomp_wall z hz with hsubB | hdisjB
      · exact Or.inl (Or.inl (Or.inl ⟨hz, Or.inl hsubB⟩))
      · let U := connectedComponentIn O z
        have hU_subE : U ⊆ Metric.ball xk rk \ Ek := fun w hw =>
          let hwO := connectedComponentIn_subset O z hw; ⟨hwO.1, fun h => hwO.2 (Or.inl h)⟩
        by_cases hzp : z ∈ Ωp
        · have hsubp : U ⊆ Ωp := by
            have := isPreconnected_connectedComponentIn.subset_connectedComponentIn
              (mem_connectedComponentIn hz) hU_subE
            rwa [← connectedComponentIn_eq hzp] at this
          exact Or.inl (Or.inr ⟨hz, hdisjB, hsubp⟩)
        · by_cases hzm : z ∈ Ωm
          · have hsubm : U ⊆ Ωm := by
              have := isPreconnected_connectedComponentIn.subset_connectedComponentIn
                (mem_connectedComponentIn hz) hU_subE
              rwa [← connectedComponentIn_eq hzm] at this
            exact Or.inr ⟨hz, hdisjB, hsubm⟩
          · -- Disjoint U (Ωp ∪ Ωm)
            have hdisjΩ : Disjoint U (Ωp ∪ Ωm) := Set.disjoint_left.mpr fun w hwU hwΩ => by
              have hsubw := isPreconnected_connectedComponentIn.subset_connectedComponentIn hwU hU_subE
              rcases hwΩ with hwp | hwm
              · rw [← connectedComponentIn_eq hwp] at hsubw; exact hzp (hsubw (mem_connectedComponentIn hz))
              · rw [← connectedComponentIn_eq hwm] at hsubw; exact hzm (hsubw (mem_connectedComponentIn hz))
            -- U cannot intersect sphere xk ρ by hno_cross!
            have hno_sph : ∀ y ∈ U, y ∉ Metric.sphere xk ρ := fun y hyU hyS => by
              have hyO := connectedComponentIn_subset O z hyU
              have hy_not : y ∉ Ek ∪ Bρ := fun h => h.elim (fun hE => hyO.2 (Or.inl hE)) (Set.disjoint_left.mp hdisjB hyU)
              obtain ⟨ε, hε, hε_avoid⟩ := hno_cross y ⟨hyS, hy_not⟩
              obtain ⟨r1, hr1, hBr1⟩ := Metric.isOpen_iff.mp hO_open.connectedComponentIn y hyU
              let t := min (ε / 2) (min (r1 / 2) (ρ / 2))
              have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by linarith))
              -- Move from y slightly toward xk by t!
              have hρ_pos : 0 < ρ := by linarith
              have hy_norm : ‖y - xk‖ = ρ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hyS
              let z' : Euc N := xk + ((ρ - t) / ρ) • (y - xk)
              have hz'_Bρ : z' ∈ Metric.ball xk ρ := by
                rw [Metric.mem_ball, dist_eq_norm]; dsimp only [z']
                rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hy_norm, abs_of_pos (by
                  have : t ≤ ρ / 2 := le_trans (min_le_right _ _) (min_le_right _ _); exact div_pos (by linarith) hρ_pos)]
                rw [div_mul_cancel₀ _ (ne_of_gt hρ_pos)]; linarith
              have hz'_dist : dist z' y = t := by
                rw [dist_eq_norm]; dsimp only [z']
                have hvec : xk + ((ρ - t) / ρ) • (y - xk) - y = (-(t / ρ)) • (y - xk) := by
                  have h1 : (ρ - t) / ρ - 1 = -(t / ρ) := by field_simp [ne_of_gt hρ_pos]; ring
                  calc xk + ((ρ - t) / ρ) • (y - xk) - y = ((ρ - t) / ρ) • (y - xk) - (1 : ℝ) • (y - xk) := by rw [one_smul]; abel
                    _ = ((ρ - t) / ρ - 1) • (y - xk) := (sub_smul _ _ _).symm
                    _ = (-(t / ρ)) • (y - xk) := by rw [h1]
                rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ht_pos hρ_pos), hy_norm,
                    div_mul_cancel₀ _ (ne_of_gt hρ_pos)]
              have hz'_U : z' ∈ U := hBr1 (Metric.mem_ball.mpr (by
                have : t ≤ r1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith))
              have hz'_Bε : z' ∈ Metric.ball y ε := Metric.mem_ball.mpr (by
                have : t ≤ ε / 2 := min_le_left _ _; linarith)
              have hz'_not : z' ∉ Ek ∪ Ωp ∪ Ωm := by
                rintro ((hE | hp) | hm)
                · exact (hU_subE hz'_U).2 hE
                · exact Set.disjoint_left.mp hdisjΩ hz'_U (Or.inl hp)
                · exact Set.disjoint_left.mp hdisjΩ hz'_U (Or.inr hm)
              exact hε_avoid z' ⟨hz'_Bε, hz'_Bρ⟩ (hExt.1 ⟨hz'_Bρ, hz'_not⟩)
            -- Hence U ⊆ B(xk, ρ) or Disjoint U (closedBall xk ρ) by connectedness of U!
            by_cases hhitB : (U ∩ Metric.ball xk ρ).Nonempty
            · have hsub_ρ : U ⊆ Metric.ball xk ρ := by
                intro u huU; by_contra hunot
                have huout : u ∈ (Metric.closedBall xk ρ)ᶜ := fun hcl =>
                  hno_sph u huU (Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hcl)
                    (not_lt.mp (by simpa [Metric.mem_ball] using hunot))))
                have hcov : U ⊆ Metric.ball xk ρ ∪ (Metric.closedBall xk ρ)ᶜ := fun w hw => by
                  by_cases hwB : w ∈ Metric.ball xk ρ
                  · exact Or.inl hwB
                  · right; intro hcl; exact hno_sph w hw (Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hcl)
                      (not_lt.mp (by simpa [Metric.mem_ball] using hwB))))
                obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_connectedComponentIn _ _
                  Metric.isOpen_ball isClosed_closedBall.isOpen_compl hcov hhitB ⟨u, huU, huout⟩
                exact hw2 (Metric.ball_subset_closedBall hw1)
              exact Or.inl (Or.inl (Or.inl ⟨hz, Or.inr ⟨hdisjB, hdisjΩ, hsub_ρ⟩⟩))
            · have hdisj_cl : Disjoint U (Metric.closedBall xk ρ) := Set.disjoint_left.mpr fun w hwU hwcl => by
                by_cases hwB : w ∈ Metric.ball xk ρ
                · exact hhitB ⟨w, hwU, hwB⟩
                · exact hno_sph w hwU (Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hwcl)
                    (not_lt.mp (by simpa [Metric.mem_ball] using hwB))))
              exact Or.inl (Or.inl (Or.inr ⟨hz, hdisjB, hdisjΩ, hdisj_cl⟩))
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hdisj_0_out : Disjoint U0 Uout := Set.disjoint_left.mpr fun z h0 ho => by
    rcases h0.2 with h1 | ⟨_, _, h2⟩
    · exact Set.disjoint_left.mp ho.2.1 (mem_connectedComponentIn h0.1) (h1 (mem_connectedComponentIn h0.1))
    · exact Set.disjoint_left.mp ho.2.2.2 (mem_connectedComponentIn h0.1)
        (Metric.ball_subset_closedBall (h2 (mem_connectedComponentIn h0.1)))
  have hdisj_0_p : Disjoint U0 Up := Set.disjoint_left.mpr fun z h0 hp => by
    rcases h0.2 with h1 | ⟨_, h2, _⟩
    · exact Set.disjoint_left.mp hp.2.1 (mem_connectedComponentIn h0.1) (h1 (mem_connectedComponentIn h0.1))
    · exact Set.disjoint_left.mp h2 (mem_connectedComponentIn h0.1) (Or.inl (hp.2.2 (mem_connectedComponentIn h0.1)))
  have hdisj_0_m : Disjoint U0 Um := Set.disjoint_left.mpr fun z h0 hm => by
    rcases h0.2 with h1 | ⟨_, h2, _⟩
    · exact Set.disjoint_left.mp hm.2.1 (mem_connectedComponentIn h0.1) (h1 (mem_connectedComponentIn h0.1))
    · exact Set.disjoint_left.mp h2 (mem_connectedComponentIn h0.1) (Or.inr (hm.2.2 (mem_connectedComponentIn h0.1)))
  have hdisj_out_p : Disjoint Uout Up := Set.disjoint_left.mpr fun z ho hp =>
    Set.disjoint_left.mp ho.2.2.1 (mem_connectedComponentIn ho.1) (Or.inl (hp.2.2 (mem_connectedComponentIn ho.1)))
  have hdisj_out_m : Disjoint Uout Um := Set.disjoint_left.mpr fun z ho hm =>
    Set.disjoint_left.mp ho.2.2.1 (mem_connectedComponentIn ho.1) (Or.inr (hm.2.2 (mem_connectedComponentIn ho.1)))
  have hdisj_p_m : Disjoint Up Um := Set.disjoint_left.mpr fun z hp hm =>
    Set.disjoint_left.mp hΩ_disj (hp.2.2 (mem_connectedComponentIn hp.1)) (hm.2.2 (mem_connectedComponentIn hm.1))
  -- Define piecewise competitor v on O
  let v : Euc N → Euc N := fun z =>
    if z ∈ Up then vp z
    else if z ∈ Um then vm z
    else if z ∈ Uout then Mk.u z
    else 0
  have hv_U0 : ∀ z ∈ U0, v z = 0 := fun z hz => by
    have h1 : z ∉ Up := Set.disjoint_left.mp hdisj_0_p hz
    have h2 : z ∉ Um := Set.disjoint_left.mp hdisj_0_m hz
    have h3 : z ∉ Uout := Set.disjoint_left.mp hdisj_0_out hz
    simp only [v, h1, h2, h3, ↓reduceIte]
  have hv_Uout : ∀ z ∈ Uout, v z = Mk.u z := fun z hz => by
    have h1 : z ∉ Up := Set.disjoint_left.mp hdisj_out_p hz
    have h2 : z ∉ Um := Set.disjoint_left.mp hdisj_out_m hz
    simp only [v, h1, h2, hz, ↓reduceIte]
  have hv_Up : ∀ z ∈ Up, v z = vp z := fun z hz => by simp only [v, hz, ↓reduceIte]
  have hv_Um : ∀ z ∈ Um, v z = vm z := fun z hz => by
    have h1 : z ∉ Up := Set.disjoint_right.mp hdisj_p_m hz
    simp only [v, h1, hz, ↓reduceIte]
  have hUp_sub : Up ⊆ Ωp \ Z := fun z hz =>
    ⟨hz.2.2 (mem_connectedComponentIn hz.1), fun hZ => Set.disjoint_left.mp hz.2.1 (mem_connectedComponentIn hz.1) (hZ_sub_Bρ hZ)⟩
  have hUm_sub : Um ⊆ Ωm \ Z := fun z hz =>
    ⟨hz.2.2 (mem_connectedComponentIn hz.1), fun hZ => Set.disjoint_left.mp hz.2.1 (mem_connectedComponentIn hz.1) (hZ_sub_Bρ hZ)⟩
  have hUout_subE : Uout ⊆ Metric.ball xk rk \ Ek := fun z hz => ⟨hz.1.1, fun h => hz.1.2 (Or.inl h)⟩
  have hU0_sub9 : U0 ⊆ Metric.ball xk (9 * rk / 10) := fun z hz => by
    rcases hz.2 with h1 | ⟨_, _, h2⟩
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (h1 (mem_connectedComponentIn hz.1))
      exact hBρ_sub9 i hi (Metric.ball_subset_closedBall hzi)
    · exact Metric.ball_subset_ball (by linarith) (h2 (mem_connectedComponentIn hz.1))
  have hv_w12 : InW12Loc v O := by
    rw [hO_cov]
    exact inW12Loc_union_disjoint ((hU0_open.union hUout_open).union hUp_open) hUm_open
      ((hdisj_0_m.union_left hdisj_out_m).union_left hdisj_p_m)
      (inW12Loc_union_disjoint (hU0_open.union hUout_open) hUp_open (hdisj_0_p.union_left hdisj_out_p)
        (inW12Loc_union_disjoint hU0_open hUout_open hdisj_0_out
          (inW12Loc_congr hU0_open (fun z hz => (hv_U0 z hz).symm) (inW12Loc_zero U0))
          (inW12Loc_congr hUout_open (fun z hz => (hv_Uout z hz).symm) (inW12Loc_mono hUout_subE hLD.1.1)))
        (inW12Loc_congr hUp_open (fun z hz => (hv_Up z hz).symm)
          (inW12Loc_mono (hUp_sub.trans (sdiff_subset.trans subset_union_left)) hvp_w12)))
      (inW12Loc_congr hUm_open (fun z hz => (hv_Um z hz).symm)
        (inW12Loc_mono (hUm_sub.trans (sdiff_subset.trans subset_union_left)) hvm_w12))
  have hv_eq_out : ∀ᵐ y ∂(volume.restrict (Metric.ball xk rk \ (Ek ∪ Metric.ball xk (9 * rk / 10)))),
      v y = Mk.u y := by
    let Sout := Metric.ball xk rk \ (Ek ∪ Metric.ball xk (9 * rk / 10))
    have hSout_sub_O : Sout ⊆ O := fun y ⟨hyB, hnot⟩ => ⟨hyB, fun hG => by
      have : y ∈ Ek \ Metric.ball xk (9 * rk / 10) := (Set.ext_iff.mp hG_eq9 y).mp ⟨hG, fun h => hnot (Or.inr h)⟩
      exact hnot (Or.inl this.1)⟩
    have hSout_meas : MeasurableSet Sout := by
      have heq : Sout = (Metric.ball xk rk \ Ek) \ Metric.ball xk (9 * rk / 10) := by ext y; simp [Sout, Set.mem_sdiff]; tauto
      rw [heq]; exact hBE_open.measurableSet.diff measurableSet_ball
    have hW10_open : IsOpen W10 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hZ_open : IsOpen Z := isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hΩp_meas : MeasurableSet (Ωp \ (W10 ∪ Z)) := hBE_open.connectedComponentIn.measurableSet.diff (hW10_open.union hZ_open).measurableSet
    have hΩm_meas : MeasurableSet (Ωm \ (W10 ∪ Z)) := hBE_open.connectedComponentIn.measurableSet.diff (hW10_open.union hZ_open).measurableSet
    rw [ae_restrict_iff' hSout_meas]
    filter_upwards [(ae_restrict_iff' hΩp_meas).mp hvp_eq, (ae_restrict_iff' hΩm_meas).mp hvm_eq] with y hpy hmy hyS
    have hyO := hSout_sub_O hyS; rw [hO_cov] at hyO
    rcases hyO with ((hy0 | hyOut) | hyp) | hym
    · exact absurd (hU0_sub9 hy0) (fun h => hyS.2 (Or.inr h))
    · exact hv_Uout y hyOut
    · rw [hv_Up y hyp]; exact hpy ⟨(hUp_sub hyp).1, fun h => hyS.2 (Or.inr (hW10_sub9 h))⟩
    · rw [hv_Um y hym]; exact hmy ⟨(hUm_sub hym).1, fun h => hyS.2 (Or.inr (hW10_sub9 h))⟩
  -- Weak gradients on U0, Uout, Up, Um and cancellation on Uout ∪ (Up \ closure W10) ∪ (Um \ closure W10)!
  have hwg_U0 : ∀ᵐ y ∂(volume.restrict U0), symGrad v O y = 0 := by
    have h1 := weakGrad_eq_ae_on_open hU0_open (hO_cov ▸ fun z hz => Or.inl (Or.inl (Or.inl hz))) subset_rfl
      hv_w12 (inW12Loc_zero U0) ((ae_restrict_iff' hU0_open.measurableSet).mpr (ae_of_all _ hv_U0))
    filter_upwards [h1, symGrad_zero_ae hU0_open] with y hy1 hy2; unfold symGrad at hy2 ⊢; rw [hy1]; exact hy2
  have hwg_Uout : ∀ᵐ y ∂(volume.restrict Uout), symGrad v O y = symGrad Mk.u (Metric.ball xk rk \ Ek) y := by
    have h1 := weakGrad_eq_ae_on_open hUout_open (hO_cov ▸ fun z hz => Or.inl (Or.inl (Or.inr hz))) hUout_subE
      hv_w12 hLD.1.1 ((ae_restrict_iff' hUout_open.measurableSet).mpr (ae_of_all _ hv_Uout))
    filter_upwards [h1] with y hy; unfold symGrad; rw [hy]
  have hwg_Up : ∀ᵐ y ∂(volume.restrict Up), symGrad v O y = symGrad vp (Ωp ∪ W) y := by
    have h1 := weakGrad_eq_ae_on_open hUp_open (hO_cov ▸ fun z hz => Or.inl (Or.inr hz))
      (hUp_sub.trans (sdiff_subset.trans subset_union_left)) hv_w12 hvp_w12
      ((ae_restrict_iff' hUp_open.measurableSet).mpr (ae_of_all _ hv_Up))
    filter_upwards [h1] with y hy; unfold symGrad; rw [hy]
  have hwg_Um : ∀ᵐ y ∂(volume.restrict Um), symGrad v O y = symGrad vm (Ωm ∪ W) y := by
    have h1 := weakGrad_eq_ae_on_open hUm_open (hO_cov ▸ fun z hz => Or.inr hz)
      (hUm_sub.trans (sdiff_subset.trans subset_union_left)) hv_w12 hvm_w12
      ((ae_restrict_iff' hUm_open.measurableSet).mpr (ae_of_all _ hv_Um))
    filter_upwards [h1] with y hy; unfold symGrad; rw [hy]
  have hv_int : IntegrableOn (fun y => frobNormSq (symGrad v O y)) O volume := by
    let fO : Euc N → ℝ := fun y => frobNormSq (symGrad v O y)
    change IntegrableOn fO O volume
    rw [hO_cov]
    have h0 : IntegrableOn fO U0 volume :=
      integrableOn_zero.congr_fun_ae (hwg_U0.mono fun x h => by dsimp only [fO]; rw [h]; simp [frobNormSq, frobInner])
    have ho : IntegrableOn fO Uout volume :=
      (hLD.1.2.mono_set hUout_subE).congr_fun_ae (hwg_Uout.mono fun x h => by dsimp only [fO]; rw [h])
    have hp : IntegrableOn fO Up volume :=
      (hvp_int.mono_set (fun z hz => ⟨Or.inl (hUp_sub hz).1, (hUp_sub hz).2⟩)).congr_fun_ae (hwg_Up.mono fun x h => by dsimp only [fO]; rw [h])
    have hm : IntegrableOn fO Um volume :=
      (hvm_int.mono_set (fun z hz => ⟨Or.inl (hUm_sub hz).1, (hUm_sub hz).2⟩)).congr_fun_ae (hwg_Um.mono fun x h => by dsimp only [fO]; rw [h])
    exact ((h0.union ho).union hp).union hm
  -- Apply Lemma 7.4 to (v, G)!
  have htrans := lemma_7_4_comp_transfer hN ext Mk hrk (D.hxs k) (D.hBs k) hβ_half hK_fin (D.hEs k)
    v G hG_cl hv_w12 hv_eq_out hG_eq9 hv_int hG_fin
  -- Cancel identical elasticDensity on the open set V_cancel := Uout ∪ (Up \ closure W10) ∪ (Um \ closure W10)!
  let V_cancel : Set (Euc N) := Uout ∪ (Up \ closure W10) ∪ (Um \ closure W10)
  have hVc_open : IsOpen V_cancel := (hUout_open.union (hUp_open.sdiff isClosed_closure)).union (hUm_open.sdiff isClosed_closure)
  have hVc_sub_O : V_cancel ⊆ O := fun z hz => by
    rw [hO_cov]
    rcases hz with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h2.1)
    · exact Or.inr h3.1
  have hVc_sub_BE : V_cancel ⊆ Metric.ball xk rk \ Ek := fun z hz =>
    let hzO := hVc_sub_O hz; ⟨hzO.1, fun h => hzO.2 (Or.inl h)⟩
  have hVc_sub_ΩK : V_cancel ⊆ D.Ωs k \ Mk.K := fun z hz =>
    let hzBE := hVc_sub_BE hz; ⟨D.hBs k hzBE.1, fun hK => hzBE.2 (hKE ⟨hK, hzBE.1⟩)⟩
  have hVc_eq_u : ∀ᵐ y ∂(volume.restrict V_cancel), v y = Mk.u y := by
    have hW10_open : IsOpen W10 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hZ_open : IsOpen Z := isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hΩp_meas : MeasurableSet (Ωp \ (W10 ∪ Z)) := hBE_open.connectedComponentIn.measurableSet.diff (hW10_open.union hZ_open).measurableSet
    have hΩm_meas : MeasurableSet (Ωm \ (W10 ∪ Z)) := hBE_open.connectedComponentIn.measurableSet.diff (hW10_open.union hZ_open).measurableSet
    rw [ae_restrict_iff' hVc_open.measurableSet]
    filter_upwards [(ae_restrict_iff' hΩp_meas).mp hvp_eq, (ae_restrict_iff' hΩm_meas).mp hvm_eq] with y hpy hmy hyV
    rcases hyV with (hyOut | ⟨hyp, hnotW⟩) | ⟨hym, hnotW⟩
    · exact hv_Uout y hyOut
    · rw [hv_Up y hyp]
      exact hpy ⟨(hUp_sub hyp).1, fun h => h.elim (fun hw => hnotW (subset_closure hw)) (hUp_sub hyp).2⟩
    · rw [hv_Um y hym]
      exact hmy ⟨(hUm_sub hym).1, fun h => h.elim (fun hw => hnotW (subset_closure hw)) (hUm_sub hym).2⟩
  have hVc_sym_eq : ∀ᵐ y ∂(volume.restrict V_cancel),
      elasticDensity CE v O y = elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y := by
    have h1 := weakGrad_eq_ae_on_open hVc_open hVc_sub_O hVc_sub_ΩK hv_w12 Mk.hu_w12 hVc_eq_u
    filter_upwards [h1] with y hy; unfold elasticDensity symGrad; rw [hy]
  -- Check inner tube Ta := D.T k '' Ta' satisfies Ta \ Ek ⊆ (Metric.ball xk rk \ Ek) \ V_cancel!
  let Ta : Set (Euc N) := Metric.ball xk (ρ - 5 * a') ∩ { x | |inner ℝ (x - xk) D.ν₀| < a' / 200000 }
  have hTa_sub_W : Ta ⊆ W := by
    intro z ⟨hzB, hzl⟩
    let z0 : Euc N := z - (inner ℝ (z - xk) D.ν₀) • D.ν₀
    have hz0_norm : dist z0 xk ≤ dist z xk := by
      rw [dist_eq_norm, dist_eq_norm]
      have hvec : z0 - xk = (z - xk) - (inner ℝ (z - xk) D.ν₀) • D.ν₀ := by dsimp only [z0]; abel
      have hsq : ‖z0 - xk‖ ^ 2 = ‖z - xk‖ ^ 2 - (inner ℝ (z - xk) D.ν₀) ^ 2 := by
        rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one, real_inner_smul_right, sq_abs]; ring
      nlinarith [sq_nonneg (inner ℝ (z - xk) D.ν₀), norm_nonneg (z0 - xk), norm_nonneg (z - xk)]
    have hz0_inner : inner ℝ (z0 - xk) D.ν₀ = 0 := by
      have hvec : z0 - xk = (z - xk) - (inner ℝ (z - xk) D.ν₀) • D.ν₀ := by dsimp only [z0]; abel
      rw [hvec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm]; ring
    -- Vertical segment t ↦ z0 + t • D.ν₀ for t ∈ [-a' / 300000, a' / 300000] must hit Ek!
    let t_seg : ℝ := a' / 300000
    have ht_seg_pos : 0 < t_seg := by dsimp only [t_seg]; positivity
    have hhit_Ek : ∃ t ∈ Icc (-t_seg) t_seg, z0 + t • D.ν₀ ∈ Ek := by
      by_contra hno; push Not at hno
      have hβE_eq : betaK Ek xk rk = betaK Mk.K xk rk := betaK_minSepExt_eq hN hrk (D.hxs k) (D.hEs k)
      have hβ_le_τ : betaK Mk.K xk rk ≤ D.τ k := by dsimp only [BlowupData.τ]; linarith [norm_nonneg (νk - D.ν₀)]
      have hν_le_τ : ‖νk - D.ν₀‖ ≤ D.τ k := by dsimp only [BlowupData.τ]; linarith [betaK_nonneg hN hrk (D.hxs k)]
      have hτ_nn : 0 ≤ D.τ k := (D.rescaled_props k).2.1
      have hseg_B : ∀ t ∈ Icc (-t_seg) t_seg, z0 + t • D.ν₀ ∈ Metric.ball xk rk := fun t ht => by
        rw [Metric.mem_ball]
        have hdt : dist (z0 + t • D.ν₀) z0 = |t| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one]
        have habs : |t| ≤ t_seg := abs_le.mpr ht
        have hzB' : dist z xk < ρ - 5 * a' := Metric.mem_ball.mp hzB
        dsimp only [t_seg, ρ, a'] at habs hzB' ⊢; linarith [dist_triangle (z0 + t • D.ν₀) z0 xk]
      have hdiff1 : |inner ℝ (z0 - xk) νk| ≤ D.τ k * rk := by
        have : inner ℝ (z0 - xk) νk = inner ℝ (z0 - xk) (νk - D.ν₀) := by rw [inner_sub_right, hz0_inner, sub_zero]
        rw [this]
        have hz0_lt : ‖z0 - xk‖ < rk := by rw [← dist_eq_norm]; linarith [Metric.mem_ball.mp hzB]
        exact le_trans (abs_real_inner_le_norm _ _) (by nlinarith [norm_nonneg (νk - D.ν₀)])
      have hdiff2 : 1 / 2 ≤ inner ℝ D.ν₀ νk := by
        have : inner ℝ D.ν₀ νk = 1 + inner ℝ D.ν₀ (νk - D.ν₀) := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, hν₀_norm]; ring
        rw [this]
        have hcs := abs_real_inner_le_norm D.ν₀ (νk - D.ν₀)
        rw [hν₀_norm, one_mul] at hcs; linarith [(abs_le.mp hcs).1]
      let p := z0 + t_seg • D.ν₀
      let q := z0 + (-t_seg) • D.ν₀
      have hp_cap : p ∈ polarCapPos xk rk (betaK Ek xk rk * rk) νk := by
        refine ⟨hseg_B _ ⟨by linarith, le_rfl⟩, ?_⟩
        rw [hβE_eq]; dsimp only [p]
        have hvec : z0 + t_seg • D.ν₀ - xk = (z0 - xk) + t_seg • D.ν₀ := by abel
        rw [hvec, inner_add_left, real_inner_smul_left]
        have h1 : t_seg * (1 / 2) ≤ t_seg * inner ℝ D.ν₀ νk := mul_le_mul_of_nonneg_left hdiff2 (le_of_lt ht_seg_pos)
        dsimp only [t_seg, a'] at h1 ⊢
        have h2 : 2 * D.τ k * rk < a * rk / 1000000 := by nlinarith
        linarith [(abs_le.mp hdiff1).1, mul_le_mul_of_nonneg_right hβ_le_τ (le_of_lt hrk)]
      have hq_cap : q ∈ polarCapNeg xk rk (betaK Ek xk rk * rk) νk := by
        refine ⟨hseg_B _ ⟨le_rfl, by linarith⟩, ?_⟩
        rw [hβE_eq]; dsimp only [q]
        have hvec : z0 + (-t_seg) • D.ν₀ - xk = (z0 - xk) + (-t_seg) • D.ν₀ := by abel
        rw [hvec, inner_add_left, real_inner_smul_left]
        have h1 : t_seg * (1 / 2) ≤ t_seg * inner ℝ D.ν₀ νk := mul_le_mul_of_nonneg_left hdiff2 (le_of_lt ht_seg_pos)
        dsimp only [t_seg, a'] at h1 ⊢
        have h2 : 2 * D.τ k * rk < a * rk / 1000000 := by nlinarith
        linarith [(abs_le.mp hdiff1).2, mul_le_mul_of_nonneg_right hβ_le_τ (le_of_lt hrk)]
      -- Linear path from p to q stays in B(xk, rk) \ Ek, contradicting hE_sep!
      have hjoin : JoinedIn (Metric.ball xk rk \ Ek) p q := by
        refine ⟨⟨⟨fun u => z0 + ((1 - 2 * (u : ℝ)) * t_seg) • D.ν₀, by fun_prop⟩,
          by simp [p], by dsimp only [q]; change z0 + ((1 - 2 * (1 : ℝ)) * t_seg) • D.ν₀ = z0 + (-t_seg) • D.ν₀; rw [show (1 - 2 * (1 : ℝ)) * t_seg = -t_seg by ring]⟩, fun u => ?_⟩
        have hu_mem : (1 - 2 * (u : ℝ)) * t_seg ∈ Icc (-t_seg) t_seg := ⟨by nlinarith [u.2.2], by nlinarith [u.2.1]⟩
        exact ⟨hseg_B _ hu_mem, hno _ hu_mem⟩
      exact hE_sep.2.2 p hp_cap q hq_cap hjoin
    obtain ⟨t, ht, hxEk⟩ := hhit_Ek
    set x := z0 + t • D.ν₀
    have hdz0 : dist z z0 < a' / 200000 := by
      rw [dist_eq_norm]; have : z - z0 = (inner ℝ (z - xk) D.ν₀) • D.ν₀ := by dsimp only [z0]; abel
      rw [this, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one]; exact hzl
    have hdxz0 : dist x z0 ≤ t_seg := by
      rw [dist_eq_norm]; dsimp only [x]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one]
      exact abs_le.mpr ht
    have hdx_xk : dist x xk < ρ - 4 * a' := by
      have hzB' : dist z xk < ρ - 5 * a' := Metric.mem_ball.mp hzB
      dsimp only [t_seg] at hdxz0
      linarith [dist_triangle x z0 xk]
    have hδt_x : δt x = a' := by
      refine le_antisymm (hδt_le_a' x) (le_trans ?_ (le_max_right _ _))
      refine le_min le_rfl (le_trans ?_ (le_max_right _ _))
      rw [← dist_eq_norm]; linarith
    refine mem_iUnion₂.mpr ⟨x, ⟨hxEk, Metric.mem_closedBall.mpr (by linarith)⟩, ?_⟩
    rw [Metric.mem_ball, hδt_x]
    dsimp only [t_seg] at hdxz0
    have htri := dist_triangle z z0 x; rw [dist_comm z0 x] at htri
    linarith
  have hTa_disj_Vc : Disjoint (Ta \ Ek) V_cancel := Set.disjoint_left.mpr fun z ⟨⟨hzB, hzl⟩, _⟩ hzVc => by
    have hzW : z ∈ W := hTa_sub_W ⟨hzB, hzl⟩
    have hzW10 : z ∈ W10 := by
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hzW
      exact mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_ball (by linarith [(hδt_geom.2.1 x hx).1]) hzx⟩
    rcases hzVc with (hzOut | ⟨_, hnotW⟩) | ⟨_, hnotW⟩
    · exact Set.disjoint_left.mp hzOut.2.2.2 (mem_connectedComponentIn hzOut.1)
        (Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hzB]))
    · exact hnotW (subset_closure hzW10)
    · exact hnotW (subset_closure hzW10)
  -- Check Dshell ⊆ Shell := D.T k '' Shell'!
  let Shell : Set (Euc N) :=
    ((Metric.closedBall xk (ρ + a') ∩ { x | |inner ℝ (x - xk) D.ν₀| ≤ 2 * a' }) \ Ta) ∪
    (Metric.closedBall xk (ρ + a') \ Metric.ball xk (ρ - 5 * a'))
  have hDshell_sub : Dshell ⊆ Shell := by
    intro w ⟨hwB, hwU⟩
    obtain ⟨x, hx, hwx, hinf⟩ := mem_iUnion₂.mp hwU
    have hw_cl : w ∈ Metric.closedBall xk (ρ + a') :=
      Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hwB])
    by_cases hw5 : w ∈ Metric.ball xk (ρ - 5 * a')
    · left
      refine ⟨⟨hw_cl, ?_⟩, ?_⟩
      · have hx_slab : |inner ℝ (x - xk) D.ν₀| ≤ D.τ k * rk := by
          have h1 := (D.rescaled_props k).2.2.1 (D.Tinv k x) (by
            change D.xs k + D.rs k • ((D.rs k)⁻¹ • (x - D.xs k)) ∈ D.Es k
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]; exact hx.1)
          rw [D.lastCoord_Q_eq_inner] at h1
          dsimp only [BlowupData.Tinv] at h1
          rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hrk)] at h1
          have := mul_le_mul_of_nonneg_left h1 (le_of_lt hrk)
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hrk), one_mul] at this
          linarith
        have hwx_lt : dist w x < 50 * (a' / 100000) := lt_of_lt_of_le (Metric.mem_ball.mp hwx) (by linarith [hδt_le_a' x])
        have hdiff : |inner ℝ (w - x) D.ν₀| ≤ dist w x := by
          rw [dist_eq_norm]; exact le_trans (abs_real_inner_le_norm _ _) (by rw [hν₀_norm, mul_one])
        have htri : |inner ℝ (w - xk) D.ν₀| ≤ |inner ℝ (x - xk) D.ν₀| + |inner ℝ (w - x) D.ν₀| := by
          have : inner ℝ (w - xk) D.ν₀ = inner ℝ (x - xk) D.ν₀ + inner ℝ (w - x) D.ν₀ := by
            rw [← inner_add_left]; congr 1; abel
          rw [this]; exact abs_add_le _ _
        dsimp only [a'] at hwx_lt ⊢
        change |inner ℝ (w - xk) D.ν₀| ≤ 2 * (a * rk)
        nlinarith [hτ_small, hrk]
      · intro hwTa
        -- Since w ∈ Ta, hTa_sub_W proved ∃ x' ∈ Ek with dist w x' < a'/100000, contradicting Metric.infDist w Ek ≥ δt x / 100000 = a'/100000!
        have hwx_lt : dist w x < 50 * (a' / 100000) := lt_of_lt_of_le (Metric.mem_ball.mp hwx) (by linarith [hδt_le_a' x])
        have hdx_xk : dist x xk < ρ - 4 * a' := by
          have h1 := dist_triangle x w xk; rw [dist_comm x w] at h1
          linarith [Metric.mem_ball.mp hw5]
        have hδt_x : δt x = a' := by
          refine le_antisymm (hδt_le_a' x) (le_trans ?_ (le_max_right _ _))
          refine le_min le_rfl (le_trans ?_ (le_max_right _ _))
          rw [← dist_eq_norm]; linarith
        rw [hδt_x] at hinf
        obtain ⟨x', hx', hwx'⟩ := mem_iUnion₂.mp (hTa_sub_W hwTa)
        have hlt_inf : Metric.infDist w Ek < a' / 100000 :=
          lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hx'.1)
            (lt_of_lt_of_le (Metric.mem_ball.mp hwx') (by linarith [hδt_le_a' x']))
        linarith
    · exact Or.inr ⟨hw_cl, hw5⟩
  -- Split integrals in htrans along V_cancel and its complement!
  have hfr0 : volume (frontier W10) = 0 := volume_frontier_geomTube10_eq_zero hN (by linarith) hE_cl hE_fin δt
  have hO_sub_BE : O ⊆ Metric.ball xk rk \ Ek := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
  have hBE_int_Q : IntegrableOn (fun y => elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y) (Metric.ball xk rk \ Ek) volume := by
    have hsub : Metric.ball xk rk \ Ek ⊆ Metric.ball xk rk \ Mk.K := fun z ⟨hzB, hzE⟩ => ⟨hzB, fun hK => hzE (hKE ⟨hK, hzB⟩)⟩
    have hsubΩ : Metric.ball xk rk \ Ek ⊆ D.Ωs k \ Mk.K := fun z hz => ⟨D.hBs k hz.1, (hsub hz).2⟩
    have hint_f := (integrableOn_symGrad_ball hN ext Mk hrk (D.hBs k) (D.hhs k)).mono_set hsub
    exact (hint_f.const_mul CE.C₀).mono'
      (aesm_frobInner_CE CE (fun i j => (aesm_symGrad Mk.hu_w12 i j).mono_measure (Measure.restrict_mono hsubΩ le_rfl))
        (fun i j => (aesm_symGrad Mk.hu_w12 i j).mono_measure (Measure.restrict_mono hsubΩ le_rfl)))
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
  have hO_int_Qv : IntegrableOn (fun y => elasticDensity CE v O y) O volume :=
    (hv_int.const_mul CE.C₀).mono'
      (aesm_frobInner_CE CE (aesm_symGrad hv_w12) (aesm_symGrad hv_w12))
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (elasticDensity_nonneg _ _ _ _)]; exact elasticDensity_le_C0 _ _ _ _)
  -- Split LHS and RHS integrals along V_cancel
  have hlhs_split : (∫ y in Metric.ball xk rk \ Ek, elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y) =
      (∫ y in V_cancel, elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y) +
      ∫ y in (Metric.ball xk rk \ Ek) \ V_cancel, elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y := by
    let Fl : Euc N → ℝ := fun y => elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y
    change (∫ y in Metric.ball xk rk \ Ek, Fl y) = (∫ y in V_cancel, Fl y) + ∫ y in (Metric.ball xk rk \ Ek) \ V_cancel, Fl y
    have heq : Metric.ball xk rk \ Ek = V_cancel ∪ ((Metric.ball xk rk \ Ek) \ V_cancel) := by
      ext y; by_cases h : y ∈ V_cancel
      · exact ⟨fun _ => Or.inl h, fun _ => hVc_sub_BE h⟩
      · exact ⟨fun a => Or.inr ⟨a, h⟩, fun a => a.elim (fun hy => hVc_sub_BE hy) (fun b => b.1)⟩
    conv_lhs => rw [heq]
    exact setIntegral_union disjoint_sdiff_self_right (hBE_open.measurableSet.diff hVc_open.measurableSet)
      (hBE_int_Q.mono_set hVc_sub_BE) (hBE_int_Q.mono_set sdiff_subset)
  have hrhs_split : (∫ y in O, elasticDensity CE v O y) =
      (∫ y in V_cancel, elasticDensity CE v O y) + ∫ y in O \ V_cancel, elasticDensity CE v O y := by
    let Fr : Euc N → ℝ := fun y => elasticDensity CE v O y
    change (∫ y in O, Fr y) = (∫ y in V_cancel, Fr y) + ∫ y in O \ V_cancel, Fr y
    have heq : O = V_cancel ∪ (O \ V_cancel) := by
      ext y; by_cases h : y ∈ V_cancel
      · exact ⟨fun _ => Or.inl h, fun _ => hVc_sub_O h⟩
      · exact ⟨fun a => Or.inr ⟨a, h⟩, fun a => a.elim (fun hy => hVc_sub_O hy) (fun b => b.1)⟩
    conv_lhs => rw [heq]
    exact setIntegral_union disjoint_sdiff_self_right (hO_open.measurableSet.diff hVc_open.measurableSet)
      (hO_int_Qv.mono_set hVc_sub_O) (hO_int_Qv.mono_set sdiff_subset)
  -- Bound ∫_{O \ V_cancel} elasticDensity CE v O y ≤ CE.C₀ * ext.C_LL_ext * ∫_{Dshell \ Ek} |e(u)|^2!
  have hrhs_rem_le : (∫ y in O \ V_cancel, elasticDensity CE v O y) ≤
      CE.C₀ * ext.C_LL_ext * ∫ y in Dshell \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y) := by
    -- O \ V_cancel = U0 ∪ (Up ∩ closure W10) ∪ (Um ∩ closure W10), and closure W10 = W10 ∪ frontier W10 with volume(frontier W10) = 0!
    have hW10_open : IsOpen W10 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hrem_ae : (O \ V_cancel : Set (Euc N)) =ᵐ[volume] U0 ∪ (Up ∩ W10) ∪ (Um ∩ W10) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun y ⟨⟨hyO, hynotVc⟩, hynotR⟩ => ?_) hfr0,
        measure_mono_null (fun y ⟨hyR, hynotL⟩ => ?_) measure_empty⟩
      · rw [hO_cov] at hyO
        rcases hyO with ((hy0 | hyOut) | hyp) | hym
        · exact absurd (Or.inl (Or.inl hy0)) hynotR
        · exact absurd (Or.inl (Or.inl hyOut)) hynotVc
        · have hycl : y ∈ closure W10 := by
            by_contra hnotcl; exact hynotVc (Or.inl (Or.inr ⟨hyp, hnotcl⟩))
          have hynotW : y ∉ W10 := fun hW => hynotR (Or.inl (Or.inr ⟨hyp, hW⟩))
          exact ⟨hycl, by rwa [hW10_open.interior_eq]⟩
        · have hycl : y ∈ closure W10 := by
            by_contra hnotcl; exact hynotVc (Or.inr ⟨hym, hnotcl⟩)
          have hynotW : y ∉ W10 := fun hW => hynotR (Or.inr ⟨hym, hW⟩)
          exact ⟨hycl, by rwa [hW10_open.interior_eq]⟩
      · exfalso; apply hynotL
        rcases hyR with (hy0 | ⟨hyp, hyW⟩) | ⟨hym, hyW⟩
        · refine ⟨hO_cov ▸ Or.inl (Or.inl (Or.inl hy0)), fun hVc => ?_⟩
          rcases hVc with (hyOut | ⟨hyp, _⟩) | ⟨hym, _⟩
          · exact Set.disjoint_left.mp hdisj_0_out hy0 hyOut
          · exact Set.disjoint_left.mp hdisj_0_p hy0 hyp
          · exact Set.disjoint_left.mp hdisj_0_m hy0 hym
        · refine ⟨hO_cov ▸ Or.inl (Or.inr hyp), fun hVc => ?_⟩
          rcases hVc with (hyOut | ⟨_, hnotcl⟩) | ⟨hym, _⟩
          · exact Set.disjoint_left.mp hdisj_out_p hyOut hyp
          · exact hnotcl (subset_closure hyW)
          · exact Set.disjoint_left.mp hdisj_p_m hyp hym
        · refine ⟨hO_cov ▸ Or.inr hym, fun hVc => ?_⟩
          rcases hVc with (hyOut | ⟨hyp, _⟩) | ⟨_, hnotcl⟩
          · exact Set.disjoint_left.mp hdisj_out_m hyOut hym
          · exact Set.disjoint_left.mp hdisj_p_m hyp hym
          · exact hnotcl (subset_closure hyW)
    rw [setIntegral_congr_set hrem_ae]
    have hdisj1 : Disjoint U0 (Up ∩ W10) := hdisj_0_p.mono_right inter_subset_left
    have hdisj2 : Disjoint (U0 ∪ (Up ∩ W10)) (Um ∩ W10) :=
      (hdisj_0_m.mono_right inter_subset_left).union_left (hdisj_p_m.mono inter_subset_left inter_subset_left)
    have hU0_sub_O : U0 ⊆ O := fun z hz => hz.1
    have hUpW_sub_O : Up ∩ W10 ⊆ O := fun z hz => hz.1.1
    have hUmW_sub_O : Um ∩ W10 ⊆ O := fun z hz => hz.1.1
    rw [setIntegral_union hdisj2 (hUm_open.inter hW10_open).measurableSet
          ((hO_int_Qv.mono_set hU0_sub_O).union (hO_int_Qv.mono_set hUpW_sub_O)) (hO_int_Qv.mono_set hUmW_sub_O),
        setIntegral_union hdisj1 (hUp_open.inter hW10_open).measurableSet
          (hO_int_Qv.mono_set hU0_sub_O) (hO_int_Qv.mono_set hUpW_sub_O)]
    have hI0 : (∫ y in U0, elasticDensity CE v O y) = 0 := by
      have : (∫ y in U0, elasticDensity CE v O y) = ∫ y in U0, (0 : ℝ) :=
        integral_congr_ae (by filter_upwards [hwg_U0] with y hy; unfold elasticDensity; rw [hy, map_zero]; simp [frobInner])
      rw [this, integral_zero]
    have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
    have hIp : (∫ y in Up ∩ W10, elasticDensity CE v O y) ≤
        CE.C₀ * ∫ y in ((Ωp ∪ W) ∩ W10) \ Z, frobNormSq (symGrad vp (Ωp ∪ W) y) := by
      have h1 : (∫ y in Up ∩ W10, elasticDensity CE v O y) ≤
          CE.C₀ * ∫ y in Up ∩ W10, frobNormSq (symGrad v O y) := by
        rw [← integral_const_mul]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ => elasticDensity_nonneg _ _ _ _)
          ((hv_int.mono_set hUpW_sub_O).const_mul CE.C₀) (ae_of_all _ fun _ => elasticDensity_le_C0 _ _ _ _)
      have h2 : (∫ y in Up ∩ W10, frobNormSq (symGrad v O y)) =
          ∫ y in Up ∩ W10, frobNormSq (symGrad vp (Ωp ∪ W) y) :=
        integral_congr_ae (by filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hwg_Up] with y hy; rw [hy])
      have hsub : Up ∩ W10 ⊆ ((Ωp ∪ W) ∩ W10) \ Z := fun z ⟨hzp, hzW⟩ =>
        ⟨⟨Or.inl (hUp_sub hzp).1, hzW⟩, (hUp_sub hzp).2⟩
      have h3 : (∫ y in Up ∩ W10, frobNormSq (symGrad vp (Ωp ∪ W) y)) ≤
          ∫ y in ((Ωp ∪ W) ∩ W10) \ Z, frobNormSq (symGrad vp (Ωp ∪ W) y) :=
        setIntegral_mono_set (hvp_int.mono_set (Set.sdiff_subset_sdiff_left inter_subset_left))
          (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall hsub)
      rw [h2] at h1; nlinarith
    have hIm : (∫ y in Um ∩ W10, elasticDensity CE v O y) ≤
        CE.C₀ * ∫ y in ((Ωm ∪ W) ∩ W10) \ Z, frobNormSq (symGrad vm (Ωm ∪ W) y) := by
      have h1 : (∫ y in Um ∩ W10, elasticDensity CE v O y) ≤
          CE.C₀ * ∫ y in Um ∩ W10, frobNormSq (symGrad v O y) := by
        rw [← integral_const_mul]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ => elasticDensity_nonneg _ _ _ _)
          ((hv_int.mono_set hUmW_sub_O).const_mul CE.C₀) (ae_of_all _ fun _ => elasticDensity_le_C0 _ _ _ _)
      have h2 : (∫ y in Um ∩ W10, frobNormSq (symGrad v O y)) =
          ∫ y in Um ∩ W10, frobNormSq (symGrad vm (Ωm ∪ W) y) :=
        integral_congr_ae (by filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hwg_Um] with y hy; rw [hy])
      have hsub : Um ∩ W10 ⊆ ((Ωm ∪ W) ∩ W10) \ Z := fun z ⟨hzm, hzW⟩ =>
        ⟨⟨Or.inl (hUm_sub hzm).1, hzW⟩, (hUm_sub hzm).2⟩
      have h3 : (∫ y in Um ∩ W10, frobNormSq (symGrad vm (Ωm ∪ W) y)) ≤
          ∫ y in ((Ωm ∪ W) ∩ W10) \ Z, frobNormSq (symGrad vm (Ωm ∪ W) y) :=
        setIntegral_mono_set (hvm_int.mono_set (Set.sdiff_subset_sdiff_left inter_subset_left))
          (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall hsub)
      rw [h2] at h1; nlinarith
    rw [hI0, zero_add]
    have := mul_le_mul_of_nonneg_left hvpvm_shell (le_of_lt hC0_pos)
    linarith
  -- Combine htrans, hlhs_split, hrhs_split, hVc_sym_eq, hrhs_rem_le, and hΓ_meas!
  have hTa_sub_rem : Ta \ Ek ⊆ (Metric.ball xk rk \ Ek) \ V_cancel := fun z ⟨hzTa, hzE⟩ =>
    ⟨⟨Metric.ball_subset_ball (by linarith) hzTa.1, hzE⟩, Set.disjoint_left.mp hTa_disj_Vc ⟨hzTa, hzE⟩⟩
  have hlhs_Ta_le : CE.c₀ * (∫ y in Ta \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y)) ≤
      ∫ y in (Metric.ball xk rk \ Ek) \ V_cancel, elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y := by
    have hsub_Ω : Metric.ball xk rk \ Ek ⊆ D.Ωs k \ Mk.K := fun z ⟨hzB, hzE⟩ =>
      ⟨D.hBs k hzB, fun hK => hzE (hKE ⟨hK, hzB⟩)⟩
    have hwg_eq := weakGrad_eq_ae_on_open hBE_open subset_rfl hsub_Ω hLD.1.1 Mk.hu_w12 (ae_of_all _ fun _ => rfl)
    have h1 : CE.c₀ * (∫ y in Ta \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y)) ≤
        ∫ y in Ta \ Ek, elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (le_of_lt CE.hc₀) (frobNormSq_nonneg _))
        (hBE_int_Q.mono_set (hTa_sub_rem.trans sdiff_subset)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hTa_sub_rem.trans sdiff_subset) hwg_eq] with y hy
      have h := c0_le_elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y
      unfold symGrad at h ⊢; rwa [hy]
    exact le_trans h1 (setIntegral_mono_set (hBE_int_Q.mono_set sdiff_subset)
      (ae_of_all _ fun _ => elasticDensity_nonneg _ _ _ _) (Eventually.of_forall hTa_sub_rem))
  have hG_diff_le : (hausdorffEuc (N - 1) (G ∩ Metric.ball xk rk)).toReal -
      (hausdorffEuc (N - 1) (Ek ∩ Metric.ball xk rk)).toReal ≤
      unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 *
        (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk) * rk ^ (N - 1) := by
    have hsub : G ∩ Metric.ball xk rk ⊆ (Ek ∩ Metric.ball xk rk) ∪ Γρ := fun z ⟨hzG, hzB⟩ =>
      hzG.elim (fun h => Or.inl ⟨h, hzB⟩) Or.inr
    have hle1 : hausdorffEuc (N - 1) (G ∩ Metric.ball xk rk) ≤
        hausdorffEuc (N - 1) (Ek ∩ Metric.ball xk rk) +
        ENNReal.ofReal (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 *
          (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk) * rk ^ (N - 1)) :=
      le_trans (le_trans (measure_mono hsub) (measure_union_le _ _)) (add_le_add le_rfl hΓ_meas)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_of_lt hE_fin, ENNReal.ofReal_ne_top⟩) hle1
    have hβ_nn : 0 ≤ betaK Mk.K xk rk := betaK_nonneg hN hrk (D.hxs k)
    have hm_nn : 0 ≤ badMass Mk.K Ek τ τ₁ Mstop xk rk := badMass_nonneg hrk
    have hη_nn : 0 ≤ etaK Mk.K xk rk := etaK_nonneg hrk
    rw [ENNReal.toReal_add (ne_of_lt hE_fin) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by have := unitSphereArea_pos hN; positivity)] at hto
    linarith
  have hVc_int_eq : (∫ y in V_cancel, elasticDensity CE v O y) =
      ∫ y in V_cancel, elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y :=
    integral_congr_ae hVc_sym_eq
  have hShell_sub : Shell \ Ek ⊆ Metric.ball xk rk \ Ek := fun z ⟨hzS, hzE⟩ => by
    refine ⟨?_, hzE⟩
    have hcl : z ∈ Metric.closedBall xk (ρ + a') := hzS.elim (fun h => h.1.1) (fun h => h.1)
    rw [Metric.mem_ball]; have hle := Metric.mem_closedBall.mp hcl; dsimp only [ρ, a'] at hle; nlinarith
  have hDshell_le_Shell : (∫ y in Dshell \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y)) ≤
      ∫ y in Shell \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y) :=
    setIntegral_mono_set (hLD.1.2.mono_set hShell_sub) (ae_of_all _ fun _ => frobNormSq_nonneg _)
      (Eventually.of_forall (Set.sdiff_subset_sdiff_left hDshell_sub))
  have hbig_unscaled : CE.c₀ * (∫ y in Ta \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y)) ≤
      CE.C₀ * ext.C_LL_ext * (∫ y in Shell \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y)) +
      (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 + 1) *
        (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk + (D.hs k).val rk) * rk ^ (N - 1) := by
    have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
    have hβ_nn : 0 ≤ betaK Mk.K xk rk := betaK_nonneg hN hrk (D.hxs k)
    have hm_nn : 0 ≤ badMass Mk.K Ek τ τ₁ Mstop xk rk := badMass_nonneg hrk
    have hη_nn : 0 ≤ etaK Mk.K xk rk := etaK_nonneg hrk
    have hh_nn : 0 ≤ (D.hs k).val rk := (D.hs k).nonneg rk hrk
    have h1 : (∫ y in (Metric.ball xk rk \ Ek) \ V_cancel, elasticDensity CE Mk.u (D.Ωs k \ Mk.K) y) ≤
        (∫ y in O \ V_cancel, elasticDensity CE v O y) +
        unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 *
          (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk) * rk ^ (N - 1) +
        etaK Mk.K xk rk * rk ^ (N - 1) + (D.hs k).val rk * rk ^ (N - 1) := by
      rw [hlhs_split, hrhs_split, hVc_int_eq] at htrans; linarith
    have h2 : CE.C₀ * ext.C_LL_ext * (∫ y in Dshell \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y)) ≤
        CE.C₀ * ext.C_LL_ext * (∫ y in Shell \ Ek, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) y)) :=
      mul_le_mul_of_nonneg_left hDshell_le_Shell (mul_nonneg (le_of_lt hC0_pos) (by linarith [ext.hC_LL_ext]))
    have h3 : unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 *
        (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk) +
        etaK Mk.K xk rk + (D.hs k).val rk ≤
        (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 + 1) *
          (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk + (D.hs k).val rk) := by
      have hpos : 0 ≤ unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 := by have := unitSphereArea_pos hN; positivity
      nlinarith [mul_nonneg hβ_nn hm_nn]
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (le_of_lt hrk) (N - 1))
    linarith
  -- Rescale both integrals from B(xk, rk) to B(0, 1)!
  have hT_Ta : D.T k '' (Ta' \ D.E' k) = Ta \ Ek := by
    ext x; simp only [Ta', Ta, BlowupData.E', BlowupData.T, mem_image, Set.mem_sdiff, mem_inter_iff,
      Metric.mem_ball, mem_ofPred_eq, mem_preimage, dist_zero_right]
    constructor
    · rintro ⟨y, ⟨⟨hyB, hyl⟩, hyE⟩, rfl⟩
      rw [D.lastCoord_Q_eq_inner] at hyl
      refine ⟨⟨?_, ?_⟩, hyE⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrk]
        dsimp only [ρ, a']; nlinarith
      · rw [add_sub_cancel_left, real_inner_smul_left, abs_mul, abs_of_pos hrk]
        dsimp only [a']; nlinarith
    · rintro ⟨⟨hxB, hxl⟩, hxE⟩
      refine ⟨D.Tinv k x, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [BlowupData.Tinv]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrk)]
        rw [dist_eq_norm] at hxB
        have hmul := mul_lt_mul_of_pos_left hxB (inv_pos.mpr hrk)
        have hrhs : rk⁻¹ * (ρ - 5 * a') = ρ_k - 5 * a := by dsimp only [ρ, a']; field_simp [ne_of_gt hrk]
        rwa [hrhs] at hmul
      · rw [D.lastCoord_Q_eq_inner]; dsimp only [BlowupData.Tinv]
        rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hrk)]
        have hmul := mul_lt_mul_of_pos_left hxl (inv_pos.mpr hrk)
        have hrhs : rk⁻¹ * (a' / 200000) = a / 200000 := by dsimp only [a']; field_simp [ne_of_gt hrk]
        rwa [hrhs] at hmul
      · dsimp only [BlowupData.Tinv]; rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
      · dsimp only [BlowupData.Tinv]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
  have hT_Shell : D.T k '' (Shell' \ D.E' k) = Shell \ Ek := by
    have hT_cl : ∀ r : ℝ, ∀ y : Euc N, D.T k y ∈ Metric.closedBall xk (r * rk) ↔ y ∈ Metric.closedBall (0 : Euc N) r := fun r y => by
      simp only [BlowupData.T, xk, rk, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hrk]
      rw [mul_comm r rk]; exact mul_le_mul_iff_right₀ hrk
    have hT_b : ∀ r : ℝ, ∀ y : Euc N, D.T k y ∈ Metric.ball xk (r * rk) ↔ y ∈ Metric.ball (0 : Euc N) r := fun r y => by
      rw [← D.T_preimage_ball k r, mem_preimage]
    have hT_Ta_iff : ∀ y : Euc N, D.T k y ∈ Ta ↔ y ∈ Ta' := fun y => by
      simp only [Ta, Ta', mem_inter_iff, mem_ofPred_eq]
      have h1 : ρ - 5 * a' = (ρ_k - 5 * a) * rk := by dsimp only [ρ, a']; ring
      rw [h1, hT_b, D.lastCoord_Q_eq_inner]
      dsimp only [BlowupData.T]
      rw [add_sub_cancel_left, real_inner_smul_left, abs_mul, abs_of_pos hrk]
      have h2 : a' / 200000 = rk * (a / 200000) := by dsimp only [a']; ring
      rw [h2, mul_lt_mul_iff_right₀ hrk]
    have hT_Sh_iff : ∀ y : Euc N, D.T k y ∈ Shell ↔ y ∈ Shell' := fun y => by
      simp only [Shell, Shell', mem_union, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
      have h1 : ρ + a' = (ρ_k + a) * rk := by dsimp only [ρ, a']; ring
      have h2 : ρ - 5 * a' = (ρ_k - 5 * a) * rk := by dsimp only [ρ, a']; ring
      rw [h1, h2, hT_cl, hT_b, hT_Ta_iff, D.lastCoord_Q_eq_inner]
      dsimp only [BlowupData.T]
      rw [add_sub_cancel_left, real_inner_smul_left, abs_mul, abs_of_pos hrk]
      have h3 : 2 * a' = rk * (2 * a) := by dsimp only [a']; ring
      rw [h3, mul_le_mul_iff_right₀ hrk]
    ext x; simp only [mem_image, Set.mem_sdiff, BlowupData.E', mem_preimage]
    constructor
    · rintro ⟨y, ⟨hyS, hyE⟩, rfl⟩; exact ⟨(hT_Sh_iff y).mpr hyS, hyE⟩
    · rintro ⟨hxS, hxE⟩
      refine ⟨D.Tinv k x, ⟨?_, ?_⟩, ?_⟩
      · have hinv : D.T k (D.Tinv k x) = x := by
          dsimp only [BlowupData.T, BlowupData.Tinv]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
        exact (hT_Sh_iff _).mp (hinv.symm ▸ hxS)
      · dsimp only [BlowupData.T, BlowupData.Tinv]
        rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
      · dsimp only [BlowupData.T, BlowupData.Tinv]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hrk), one_smul, add_sub_cancel]
  -- Apply change of variables from B_1 \ D.E' k to B(xk, rk) \ Ek!
  have hscale_set : ∀ (S : Set (Euc N)), MeasurableSet S → S ⊆ Metric.ball 0 1 \ D.E' k →
      (∫ x in D.T k '' S, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) x)) =
      D.ωs k * rk ^ (N - 1) * ∫ y in S, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y) := by
    intro S hS hSsub
    have hpre_eq : (fun y => xk + rk • y) ⁻¹' (Metric.ball xk rk \ Ek) = Metric.ball 0 1 \ D.E' k := by
      ext y; simp only [BlowupData.E', BlowupData.T, mem_preimage, Set.mem_sdiff]
      rw [← D.T_preimage_ball k 1, one_mul, mem_preimage]; rfl
    have hpull := inW12Loc_affine_pullback hBE_open hLD.1.1 xk hrk (Real.sqrt (D.ωs k * rk))⁻¹
    rw [hpre_eq] at hpull
    change (∫ x in (fun y => xk + rk • y) '' S, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) x)) = _
    rw [setIntegral_affine_dilation xk hrk hS]
    have h1 : (∫ y in S, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) =
        ((Real.sqrt (D.ωs k * rk))⁻¹ * rk) ^ 2 *
          ∫ y in S, frobNormSq (symGrad Mk.u (Metric.ball xk rk \ Ek) (xk + rk • y)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSsub hpull.2] with y hy
      change frobNormSq (symGrad (fun z => (Real.sqrt (D.ωs k * rk))⁻¹ • Mk.u (xk + rk • z)) _ y) = _
      rw [hy, frobNormSq_smul]
    rw [h1, ← mul_assoc]
    congr 1
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hpowN : rk ^ N = rk * rk ^ (N - 1) := by
      cases N with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [hpowN]; field_simp [ne_of_gt hrk, ne_of_gt hωk]
  have hlast_cont : Continuous (fun x : Euc N => lastCoord hN (D.Q x)) := by
    have heq : (fun x : Euc N => lastCoord hN (D.Q x)) = fun x => inner ℝ x D.ν₀ := funext D.lastCoord_Q_eq_inner
    rw [heq]; fun_prop
  have hE'_meas : MeasurableSet (D.E' k) := by
    obtain ⟨_, FE', hFE'_cl, hEF'⟩ := (D.rescaled_props k).1
    rw [hEF']; exact hFE'_cl.measurableSet.inter measurableSet_ball
  have hTa'_meas : MeasurableSet (Ta' \ D.E' k) :=
    (Metric.isOpen_ball.inter (isOpen_lt hlast_cont.abs continuous_const)).measurableSet.diff hE'_meas
  have hShell'_meas : MeasurableSet (Shell' \ D.E' k) :=
    (((isClosed_closedBall.inter (isClosed_le hlast_cont.abs continuous_const)).measurableSet.diff
      (Metric.isOpen_ball.inter (isOpen_lt hlast_cont.abs continuous_const)).measurableSet).union
      (isClosed_closedBall.measurableSet.diff measurableSet_ball)).diff hE'_meas
  have hTa'_sub : Ta' \ D.E' k ⊆ Metric.ball 0 1 \ D.E' k :=
    Set.sdiff_subset_sdiff_left (inter_subset_left.trans (Metric.ball_subset_ball (by linarith)))
  have hShell'_sub : Shell' \ D.E' k ⊆ Metric.ball 0 1 \ D.E' k :=
    Set.sdiff_subset_sdiff_left fun y hy => Metric.closedBall_subset_ball (by linarith) (hy.elim (fun h => h.1.1) (fun h => h.1))
  rw [← hT_Ta, ← hT_Shell, hscale_set _ hTa'_meas hTa'_sub, hscale_set _ hShell'_meas hShell'_sub] at hbig_unscaled
  have hden_pos : 0 < CE.c₀ * (D.ωs k * rk ^ (N - 1)) := mul_pos CE.hc₀ (mul_pos hωk (pow_pos hrk (N - 1)))
  have hmul := mul_le_mul_of_nonneg_left hbig_unscaled (inv_nonneg.mpr (le_of_lt hden_pos))
  have hlhs_simp : (CE.c₀ * (D.ωs k * rk ^ (N - 1)))⁻¹ *
      (CE.c₀ * (D.ωs k * rk ^ (N - 1) * ∫ y in Ta' \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y))) =
      ∫ y in Ta' \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y) := by
    field_simp [ne_of_gt CE.hc₀, ne_of_gt hωk, ne_of_gt (pow_pos hrk (N - 1))]
  have hrhs_simp : (CE.c₀ * (D.ωs k * rk ^ (N - 1)))⁻¹ *
      (CE.C₀ * ext.C_LL_ext * (D.ωs k * rk ^ (N - 1) * ∫ y in Shell' \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) +
       (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 + 1) *
         (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk + (D.hs k).val rk) * rk ^ (N - 1)) =
      (CE.C₀ / CE.c₀) * ext.C_LL_ext * (∫ y in Shell' \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) +
      CE.c₀⁻¹ * (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 + 1) *
        (betaK Mk.K xk rk * badMass Mk.K Ek τ τ₁ Mstop xk rk + etaK Mk.K xk rk + (D.hs k).val rk) / D.ωs k := by
    field_simp [ne_of_gt CE.hc₀, ne_of_gt hωk, ne_of_gt (pow_pos hrk (N - 1))]
  linarith

set_option maxHeartbeats 1200000 in
/-- **Proposition 8.4, Step 2b**: No energy concentration on the limit flat slit `P_0 ∩ B_{1/2}`. -/
private lemma energy_decay_step2b_no_concentration {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    {ext : PublishedExternalInputs N hN CE} (D : BlowupData hN ext)
    (μ_lim : Measure (Euc N)) (hμ_le1 : μ_lim (Metric.ball (0 : Euc N) 1) ≤ 1)
    (hμ_lsc : ∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
      μ_lim U ≤ Filter.liminf (fun k => ENNReal.ofReal (∫ x in U \ D.E' k,
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))) atTop)
    (hμ_usc : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
      Filter.limsup (fun k => ENNReal.ofReal (∫ x in C \ D.E' k,
        frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) x))) atTop ≤ μ_lim C) :
    μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0) = 0 := by
  obtain ⟨C_30, hC30_ge1, hGood30⟩ := good_radii_interval hN ext (1 / 2) (11 / 20) 30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC30_pos : 0 < C_30 := by linarith
  have hlast_cont : Continuous (fun x : Euc N => lastCoord hN (D.Q x)) := by
    have heq : (fun x : Euc N => lastCoord hN (D.Q x)) = fun x => inner ℝ x D.ν₀ := funext D.lastCoord_Q_eq_inner
    rw [heq]; fun_prop
  set C_ext_el : ℝ := (CE.C₀ / CE.c₀) * ext.C_LL_ext
  have hC_ext_el_pos : 0 < C_ext_el := by
    dsimp only [C_ext_el]
    exact mul_pos (div_pos (lt_of_lt_of_le CE.hc₀ CE.hC₀) CE.hc₀) (by linarith [ext.hC_LL_ext])
  -- Show μ_lim (B(0, 1/2) ∩ D.P0) ≤ ENNReal.ofReal (2 * C_ext_el * ε) for every ε > 0!
  suffices hε_bd : ∀ ε : ℝ, 0 < ε → μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0) ≤ ENNReal.ofReal (2 * C_ext_el * ε) by
    by_contra hne
    have hfin : μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_left.trans (Metric.ball_subset_ball (by norm_num))))
        (lt_of_le_of_lt hμ_le1 ENNReal.one_lt_top))
    have hpos : 0 < (μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0)).toReal :=
      ENNReal.toReal_pos hne hfin
    set val := (μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0)).toReal
    have h1 := hε_bd (val / (4 * C_ext_el)) (by positivity)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    have hsimp : 2 * C_ext_el * (val / (4 * C_ext_el)) = val / 2 := by field_simp [ne_of_gt hC_ext_el_pos]; ring
    linarith
  intro ε hε_pos
  -- Step A: Partition [1/2, 11/20] into K > 10 / ε equal subintervals and pigeonhole a good index j*!
  let K : ℕ := Nat.floor (10 / ε) + 1
  have hK_gt : 10 / ε < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
  have hK_pos : 0 < K := by dsimp only [K]; omega
  let lo : Fin K → ℝ := fun j => 1 / 2 + ((j.val : ℝ) / (K : ℝ)) * (1 / 20)
  let hi : Fin K → ℝ := fun j => 1 / 2 + (((j.val : ℝ) + 1) / (K : ℝ)) * (1 / 20)
  let Ann : Fin K → Set (Euc N) := fun j => { x : Euc N | lo j ≤ ‖x‖ ∧ ‖x‖ ≤ hi j }
  -- Show ∑ j : Fin K, μ_lim (Ann j) ≤ 2 (every x ∈ B_1 belongs to at most 2 closed annuli Ann j!)
  have hsum_ann : ∑ j : Fin K, μ_lim (Ann j) ≤ 2 := by
    have hpt : ∀ x : Euc N, (∑ j : Fin K, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
        (Metric.ball (0 : Euc N) 1).indicator (fun _ => (2 : ℝ≥0∞)) x := fun x => by
      by_cases hxB : x ∈ Metric.ball (0 : Euc N) 1
      · rw [Set.indicator_of_mem hxB]
        let Sx : Finset (Fin K) := Finset.univ.filter fun j => x ∈ Ann j
        have hcard : Sx.card ≤ 2 := by
          -- If j₁ < j₂ < j₃ all in Sx, then hi j₁ ≤ lo j₃? Actually hi j₁ = lo (j₁ + 1) < hi (j₁ + 1) ≤ lo j₃ (strictly since j₁ + 2 ≤ j₃)!
          by_contra hgt; push Not at hgt
          have h3 : 3 ≤ Sx.card := hgt
          obtain ⟨j1, hj1, j2, hj2, j3, hj3, h12, h13, h23⟩ : ∃ j1 ∈ Sx, ∃ j2 ∈ Sx, ∃ j3 ∈ Sx, j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 := by
            obtain ⟨j1, hj1⟩ := Finset.card_pos.mp (by omega : 0 < Sx.card)
            obtain ⟨j2, hj2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj1]; omega : 0 < (Sx.erase j1).card)
            obtain ⟨j3, hj3⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj2, Finset.card_erase_of_mem hj1]; omega : 0 < ((Sx.erase j1).erase j2).card)
            exact ⟨j1, hj1, j2, Finset.mem_of_mem_erase hj2, j3, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj3),
              (Finset.ne_of_mem_erase hj2).symm, (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj3)).symm,
              (Finset.ne_of_mem_erase hj3).symm⟩
          -- Sort j1, j2, j3: max_val ≥ min_val + 2!
          have hgap : ∃ a ∈ Sx, ∃ b ∈ Sx, a.val + 2 ≤ b.val := by
            have hne12 : j1.val ≠ j2.val := fun h => h12 (Fin.ext h)
            have hne13 : j1.val ≠ j3.val := fun h => h13 (Fin.ext h)
            have hne23 : j2.val ≠ j3.val := fun h => h23 (Fin.ext h)
            rcases lt_or_gt_of_ne hne12 with h1 | h1 <;> rcases lt_or_gt_of_ne hne13 with h2 | h2 <;> rcases lt_or_gt_of_ne hne23 with h3 | h3
            · exact ⟨j1, hj1, j3, hj3, by omega⟩
            · exact ⟨j1, hj1, j2, hj2, by omega⟩
            · omega
            · exact ⟨j3, hj3, j2, hj2, by omega⟩
            · exact ⟨j2, hj2, j3, hj3, by omega⟩
            · omega
            · exact ⟨j2, hj2, j1, hj1, by omega⟩
            · exact ⟨j3, hj3, j1, hj1, by omega⟩
          obtain ⟨a, ha, b, hb, hab⟩ := hgap
          have ha_hi : ‖x‖ ≤ hi a := (Finset.mem_filter.mp ha).2.2
          have hb_lo : lo b ≤ ‖x‖ := (Finset.mem_filter.mp hb).2.1
          have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
          have hab_r : (a.val : ℝ) + 1 < (b.val : ℝ) := by exact_mod_cast (by omega : a.val + 1 < b.val)
          have hdiv : ((a.val : ℝ) + 1) / (K : ℝ) < (b.val : ℝ) / (K : ℝ) := div_lt_div_of_pos_right hab_r hK_r
          dsimp only [lo, hi] at ha_hi hb_lo; linarith
        have hsum_eq : (∑ j : Fin K, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x) = (Sx.card : ℝ≥0∞) := by
          trans (∑ _j ∈ Sx, (1 : ℝ≥0∞))
          · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => x ∈ Ann j)]
            have h0 : ∑ j ∈ Finset.univ.filter (fun j => x ∉ Ann j), (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x = 0 :=
              Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (Finset.mem_filter.mp hj).2 _
            rw [h0, add_zero]
            exact Finset.sum_congr rfl fun j hj => Set.indicator_of_mem (Finset.mem_filter.mp hj).2 _
          · simp
        rw [hsum_eq]; exact_mod_cast hcard
      · rw [Set.indicator_of_notMem hxB]
        have h0 : ∀ j : Fin K, x ∉ Ann j := fun j hj => hxB (by
          rw [Metric.mem_ball, dist_zero_right]
          have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
          have hj1 : (j.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
          have hdiv : ((j.val : ℝ) + 1) / (K : ℝ) ≤ 1 := (div_le_one hK_r).mpr hj1
          have hhi : hi j ≤ 11 / 20 := by dsimp only [hi]; linarith
          linarith [hj.2])
        simp [h0]
    have hAnn_meas : ∀ j : Fin K, MeasurableSet (Ann j) := fun j =>
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const) |>.measurableSet
    have hlint_sum : ∀ (s : Finset (Fin K)),
        (∑ j ∈ s, ∫⁻ x, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ_lim) =
        ∫⁻ x, ∑ j ∈ s, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ_lim := by
      intro s
      induction s using Finset.cons_induction_on with
      | empty => simp
      | cons a s ha ih =>
        have h1 : (fun x => ∑ j ∈ Finset.cons a s ha, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x) =
            fun x => (Ann a).indicator (fun _ => (1 : ℝ≥0∞)) x + ∑ j ∈ s, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          ext x; exact Finset.sum_cons ha
        rw [Finset.sum_cons, ih, h1, lintegral_add_left (measurable_const.indicator (hAnn_meas a))]
    calc ∑ j : Fin K, μ_lim (Ann j)
        = ∑ j : Fin K, ∫⁻ x, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ_lim := by
          refine Finset.sum_congr rfl fun j _ => by rw [lintegral_indicator (hAnn_meas j), setLIntegral_one]
      _ = ∫⁻ x, ∑ j : Fin K, (Ann j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ_lim := hlint_sum Finset.univ
      _ ≤ ∫⁻ x, (Metric.ball (0 : Euc N) 1).indicator (fun _ => (2 : ℝ≥0∞)) x ∂μ_lim := lintegral_mono hpt
      _ = 2 * μ_lim (Metric.ball (0 : Euc N) 1) := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hμ_le1 zero_le
      _ = 2 := mul_one 2
  -- Define GoodIdx := { j : Fin K | μ_lim (Ann j) ≤ ENNReal.ofReal ε }
  let GoodIdx : Finset (Fin K) := Finset.univ.filter fun j => μ_lim (Ann j) ≤ ENNReal.ofReal ε
  let BadIdx : Finset (Fin K) := Finset.univ.filter fun j => ENNReal.ofReal ε < μ_lim (Ann j)
  have hBad_card : (BadIdx.card : ℝ) ≤ 2 / ε := by
    have h1 : (BadIdx.card : ℝ≥0∞) * ENNReal.ofReal ε ≤ 2 := by
      calc (BadIdx.card : ℝ≥0∞) * ENNReal.ofReal ε
          = ∑ _j ∈ BadIdx, ENNReal.ofReal ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ BadIdx, μ_lim (Ann j) := Finset.sum_le_sum fun j hj => le_of_lt (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin K, μ_lim (Ann j) := Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
        _ ≤ 2 := hsum_ann
    have hreal := ENNReal.toReal_mono (by norm_num) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (le_of_lt hε_pos), ENNReal.toReal_ofNat] at hreal
    exact (le_div_iff₀ hε_pos).mpr hreal
  -- For every k with betaK + etaK ≤ barEpsFlat, get a good radius ρ_k ∈ Ioo (1/2) (11/20) lying in some GoodIdx j_k!
  have hev_flat : ∀ᶠ k in atTop, betaK (D.Ms k).K (D.xs k) (D.rs k) + etaK (D.Ms k).K (D.xs k) (D.rs k) ≤ barEpsFlat hN ext := by
    have hsum : Tendsto (fun k => betaK (D.Ms k).K (D.xs k) (D.rs k) + etaK (D.Ms k).K (D.xs k) (D.rs k)) atTop (𝓝 0) := by
      simpa using D.hβ_tend.add D.hη_tend
    have := (Metric.tendsto_nhds.mp hsum) (barEpsFlat hN ext) (barEpsFlat_pos hN ext)
    filter_upwards [this] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (betaK_nonneg hN (D.hrs k) (D.hxs k)) (etaK_nonneg (D.hrs k)))] at hk
    exact le_of_lt hk
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_flat
  -- For each k ≥ N0, extract (j_k ∈ GoodIdx, ρ_k ∈ Ioo (1/2) (11/20) ∩ Icc (lo j_k) (hi j_k)) plus Lemma 7.2 + good_radii_interval data!
  have hex_good_k : ∀ k : ℕ, N0 ≤ k →
      ∃ (j : Fin K) (ρ_k : ℝ), j ∈ GoodIdx ∧ 1 / 2 < ρ_k ∧ ρ_k < 11 / 20 ∧ lo j ≤ ρ_k ∧ ρ_k ≤ hi j ∧
      ∃ (ι : Type) (_ : Countable ι) (xB : ι → Euc N) (rB : ι → ℝ) (I_flat I_sep : Set ι) (δ : Euc N → ℝ),
        (∀ i, xB i ∈ (D.Ms k).K ∩ Metric.ball (D.xs k) (9 * D.rs k / 10) ∧
          rB i = stopM hN ext * stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i) ∧
          0 < rB i ∧ rB i ≤ D.rs k / 200) ∧
        (∀ i ∈ I_flat, stopTau hN ext ≤ betaK (D.Ms k).K (xB i) (stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i))) ∧
        (∀ i ∈ I_sep,
          let σi := stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i)
          stopTau1 hN ext ≤ σi ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((D.Es k ∩ Metric.ball (xB i) σi) \ (D.Ms k).K)).toReal) ∧
        I_flat ∪ I_sep = Set.univ ∧
        (∀ x, 0 ≤ δ x ∧ δ x ≤ D.rs k / 4) ∧
        (∀ x, 0 < δ x → ∃ i : ι, x ∈ Metric.ball (xB i) (9 * rB i) ∧ δ x ≤ ‖x - xB i‖ + rB i) ∧
        IsGeometricFunction (D.Es k) (D.xs k) (D.rs k) (ρ_k * D.rs k) (32 * stopTau hN ext) δ ∧
        (let Iρ : Set ι := { i | (Metric.ball (xB i) (30 * rB i) ∩ Metric.sphere (D.xs k) (ρ_k * D.rs k)).Nonempty }
         let Γρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.sphere (xB i) (30 * rB i)
         (∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1))) ≤
           ENNReal.ofReal (C_30 *
             (betaK (D.Ms k).K (D.xs k) (D.rs k) *
               badMass (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) +
              etaK (D.Ms k).K (D.xs k) (D.rs k)) * (D.rs k) ^ (N - 1)) ∧
         closure Γρ \ Γρ ⊆ Metric.sphere (D.xs k) (ρ_k * D.rs k) ∩ (D.Ms k).K) := by
    intro k hkN0
    have hflat_k := hN0 k hkN0
    have hrk := D.hrs k
    have hK_fin_k : hausdorffEuc (N - 1) (((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) ∩ Metric.ball (D.xs k) (D.rs k)) < ⊤ := by
      rw [inter_assoc, inter_self]
      exact lt_of_le_of_lt (ext.ahlfors_regularity (D.Ms k) (D.xs k) (D.rs k) hrk (D.hBs k) (D.hhs k)).2.1 ENNReal.ofReal_lt_top
    have hflat_loc : betaK ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) (D.xs k) (D.rs k) +
        etaK ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) (D.xs k) (D.rs k) ≤ barEpsFlat hN ext := by
      rwa [betaK_eq_inter_ball _ _ _ subset_rfl, etaK_eq_inter_ball _ _ _ subset_rfl]
    obtain ⟨_, ι, hι_cnt, xB, rB, I_flat, I_sep, δ, hrB_loc, hpair, hunion_bad_loc, _, hdisj_I, hunion_I,
      hflat_I_loc, hsep_I_loc, _, hδ_bd, hδ_ball, hδ_geom⟩ :=
      lemma_7_2_geom_fn hN ext hrk (isRelClosedIn_inter_ball (D.Ms k).hK_closed (D.hBs k))
        (isCoral_inter_ball (D.Ms k).hK_coral) ⟨D.hxs k, Metric.mem_ball_self hrk⟩ hK_fin_k hflat_loc
        ((isMinSepExt_inter_ball subset_rfl).mpr (D.hEs k))
    -- Translate from localized K to (D.Ms k).K
    have hσ_eq : ∀ y ∈ Metric.ball (D.xs k) (9 * D.rs k / 10),
        stoppingRadius ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) y =
        stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) y := by
      intro y hyB
      have hgood : ∀ t, 0 < t → t ≤ D.rs k / 10 →
          (IsGoodBall ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) (D.Es k) (stopTau hN ext) (stopTau1 hN ext) y t ↔
          IsGoodBall (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) y t) := by
        intro t ht ht_le
        have hBt : Metric.ball y t ⊆ Metric.ball (D.xs k) (D.rs k) := fun z hz => by
          rw [Metric.mem_ball] at hz hyB ⊢; linarith [dist_triangle z y (D.xs k)]
        have hdiff : (D.Es k ∩ Metric.ball y t) \ ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) =
            (D.Es k ∩ Metric.ball y t) \ (D.Ms k).K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
          · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBt h2⟩⟩
          · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
        unfold IsGoodBall; rw [betaK_eq_inter_ball _ y t hBt, hdiff]
      unfold stoppingRadius; congr 1; congr 1; ext s; simp only [mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mp (h3 t hst ht)⟩,
             fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t hst ht => (hgood t (lt_of_lt_of_le h1 hst) ht).mpr (h3 t hst ht)⟩⟩
    have hbad_eq : badRegion ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) =
        badRegion (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) := by
      unfold badRegion; ext z; simp only [mem_inter_iff, mem_iUnion]; constructor
      · rintro ⟨hzB, y, ⟨⟨hyK, _⟩, hy9⟩, hσ, hzy⟩; rw [hσ_eq y hy9] at hσ hzy; exact ⟨hzB, y, ⟨hyK, hy9⟩, hσ, hzy⟩
      · rintro ⟨hzB, y, ⟨hyK, hy9⟩, hσ, hzy⟩
        exact ⟨hzB, y, ⟨⟨hyK, Metric.ball_subset_ball (by linarith) hy9⟩, hy9⟩, by rwa [hσ_eq y hy9], by rwa [hσ_eq y hy9]⟩
    have hrB : ∀ i, xB i ∈ (D.Ms k).K ∩ Metric.ball (D.xs k) (9 * D.rs k / 10) ∧
        rB i = stopM hN ext * stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i) ∧
        0 < rB i ∧ rB i ≤ D.rs k / 200 := fun i => by
      have hi := hrB_loc i; exact ⟨⟨hi.1.1.1, hi.1.2⟩, by rw [← hσ_eq (xB i) hi.1.2]; exact hi.2.1, hi.2.2.1, hi.2.2.2⟩
    have hunion_bad : (⋃ i, Metric.ball (xB i) (rB i)) ⊆
        badRegion (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) := by
      rwa [← hbad_eq]
    have hM1 : (1 : ℝ) ≤ stopM hN ext := by dsimp only [stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
    have hflat_I : ∀ i ∈ I_flat, stopTau hN ext ≤
        betaK (D.Ms k).K (xB i) (stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i)) := fun i hi => by
      have h1 := hflat_I_loc i hi; rw [hσ_eq (xB i) (hrB i).1.2] at h1
      have hσle : stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i) ≤ D.rs k / 200 := by
        nlinarith [(hrB i).2.1, (hrB i).2.2.2]
      have hBσ : Metric.ball (xB i) (stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i)) ⊆
          Metric.ball (D.xs k) (D.rs k) := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xB i) (D.xs k), Metric.mem_ball.mp (hrB i).1.2]
      rwa [betaK_eq_inter_ball _ _ _ hBσ] at h1
    have hsep_I : ∀ i ∈ I_sep,
        let σi := stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i)
        stopTau1 hN ext ≤ σi ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((D.Es k ∩ Metric.ball (xB i) σi) \ (D.Ms k).K)).toReal := fun i hi => by
      have h1 := hsep_I_loc i hi; dsimp only at h1 ⊢; rw [hσ_eq (xB i) (hrB i).1.2] at h1
      have hσle : stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i) ≤ D.rs k / 200 := by
        nlinarith [(hrB i).2.1, (hrB i).2.2.2]
      have hBσ : Metric.ball (xB i) (stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i)) ⊆
          Metric.ball (D.xs k) (D.rs k) := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xB i) (D.xs k), Metric.mem_ball.mp (hrB i).1.2]
      have hdiff : (D.Es k ∩ Metric.ball (xB i) (stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i))) \
          ((D.Ms k).K ∩ Metric.ball (D.xs k) (D.rs k)) =
          (D.Es k ∩ Metric.ball (xB i) (stoppingRadius (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (D.rs k) (xB i))) \ (D.Ms k).K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hzK => hnot ⟨hzK, hBσ h2⟩⟩
        · rintro ⟨⟨h1, h2⟩, hnot⟩; exact ⟨⟨h1, h2⟩, fun hz => hnot hz.1⟩
      rwa [hdiff] at h1
    obtain ⟨Ξ, _, hΞ_sub, hΞ_compl, hΞ_prop⟩ :=
      hGood30 (D.Ms k) (D.xs k) (D.rs k) (D.Es k) hrk (D.hxs k) (D.hBs k) (D.hhs k) hflat_k (D.hEs k)
        ι xB rB I_flat I_sep hrB hpair hunion_bad hdisj_I hunion_I hflat_I hsep_I
    -- Show ∃ ρ' ∈ Ξ such that ρ' / rk lies in Icc (lo j) (hi j) for some j ∈ GoodIdx!
    have hhit_good : ∃ ρ' ∈ Ξ, ∃ j ∈ GoodIdx, lo j ≤ ρ' / D.rs k ∧ ρ' / D.rs k ≤ hi j := by
      by_contra hno; push Not at hno
      -- Then Ioo ((1/2)*rk) ((11/20)*rk) ⊆ (Ioo \ Ξ) ∪ (⋃ j ∈ BadIdx, Icc (lo j * rk) (hi j * rk))
      have hcov : Ioo ((1 / 2) * D.rs k) ((11 / 20) * D.rs k) ⊆
          (Ioo ((1 / 2) * D.rs k) ((11 / 20) * D.rs k) \ Ξ) ∪
          ⋃ j ∈ BadIdx, Icc (lo j * D.rs k) (hi j * D.rs k) := by
        intro t ht
        by_cases htΞ : t ∈ Ξ
        · right
          -- Find j : Fin K with lo j ≤ t / rk ≤ hi j
          have htr_lo : 1 / 2 < t / D.rs k := (lt_div_iff₀ hrk).mpr ht.1
          have htr_hi : t / D.rs k < 11 / 20 := (div_lt_iff₀ hrk).mpr ht.2
          let idx : ℕ := Nat.floor ((t / D.rs k - 1 / 2) * 20 * (K : ℝ))
          have hidx_lt : idx < K := by
            have h1 : (t / D.rs k - 1 / 2) * 20 * (K : ℝ) < (K : ℝ) := by
              have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
              nlinarith
            exact (Nat.floor_lt (by positivity)).mpr h1
          let j : Fin K := ⟨idx, hidx_lt⟩
          have hj_lo : lo j ≤ t / D.rs k := by
            have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
            have hfl : (idx : ℝ) ≤ (t / D.rs k - 1 / 2) * 20 * (K : ℝ) := Nat.floor_le (by positivity)
            dsimp only [lo, j]
            have h1 : (idx : ℝ) / (K : ℝ) ≤ (t / D.rs k - 1 / 2) * 20 := (div_le_iff₀ hK_r).mpr hfl
            linarith
          have hj_hi : t / D.rs k ≤ hi j := by
            have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
            have hfl : (t / D.rs k - 1 / 2) * 20 * (K : ℝ) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
            dsimp only [hi, j]
            have h1 : (t / D.rs k - 1 / 2) * 20 ≤ ((idx : ℝ) + 1) / (K : ℝ) := (le_div_iff₀ hK_r).mpr (le_of_lt hfl)
            linarith
          have hj_bad : j ∈ BadIdx := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
            by_contra hle; push Not at hle
            exact not_le_of_gt (hno t htΞ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩) hj_lo) hj_hi
          refine mem_iUnion₂.mpr ⟨j, hj_bad, ?_, ?_⟩
          · exact (le_div_iff₀ hrk).mp hj_lo
          · exact (div_le_iff₀ hrk).mp hj_hi
        · exact Or.inl ⟨ht, htΞ⟩
      have hbad_vol : volume (⋃ j ∈ BadIdx, Icc (lo j * D.rs k) (hi j * D.rs k)) ≤
          ENNReal.ofReal ((2 / ε) * (D.rs k / (20 * (K : ℝ)))) := by
        have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
        calc volume (⋃ j ∈ BadIdx, Icc (lo j * D.rs k) (hi j * D.rs k))
            ≤ ∑ j ∈ BadIdx, volume (Icc (lo j * D.rs k) (hi j * D.rs k)) := measure_biUnion_finset_le _ _
          _ = ∑ _j ∈ BadIdx, ENNReal.ofReal (D.rs k / (20 * (K : ℝ))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.volume_Icc]; congr 1; dsimp only [lo, hi]; field_simp [ne_of_gt hK_r]; ring
          _ = (BadIdx.card : ℝ≥0∞) * ENNReal.ofReal (D.rs k / (20 * (K : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal (2 / ε) * ENNReal.ofReal (D.rs k / (20 * (K : ℝ))) := by
              rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hBad_card) zero_le
          _ = ENNReal.ofReal ((2 / ε) * (D.rs k / (20 * (K : ℝ)))) := (ENNReal.ofReal_mul (by positivity)).symm
      have hvol_le := le_trans (measure_mono hcov) (le_trans (measure_union_le _ _) (add_le_add hΞ_compl hbad_vol))
      rw [Real.volume_Ioo, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hvol_le
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)] at hreal
      have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hbad_small : (2 / ε) * (D.rs k / (20 * (K : ℝ))) < D.rs k / 100 := by
        have h1 : (2 / ε) / (K : ℝ) < 1 / 5 := by
          rw [div_lt_iff₀ hK_r]
          have : 2 / ε = (1 / 5) * (10 / ε) := by ring
          linarith
        have h2 : (2 / ε) * (D.rs k / (20 * (K : ℝ))) = ((2 / ε) / (K : ℝ)) * (D.rs k / 20) := by ring
        rw [h2]; nlinarith
      linarith
    obtain ⟨ρ', hρ'_Ξ, j, hj_good, hj_lo, hj_hi⟩ := hhit_good
    have hρ'_in := hΞ_sub hρ'_Ξ
    let ρ_k : ℝ := ρ' / D.rs k
    have hρ_eq : ρ_k * D.rs k = ρ' := div_mul_cancel₀ ρ' (ne_of_gt hrk)
    refine ⟨j, ρ_k, hj_good, (lt_div_iff₀ hrk).mpr hρ'_in.1, (div_lt_iff₀ hrk).mpr hρ'_in.2, hj_lo, hj_hi,
      ι, hι_cnt, xB, rB, I_flat, I_sep, δ, hrB, hflat_I, hsep_I, hunion_I, hδ_bd, hδ_ball, ?_, ?_⟩
    · rw [hρ_eq]; exact hδ_geom ρ' (by linarith [hρ'_in.1]) (by linarith [hρ'_in.2])
    · rw [hρ_eq]; exact hΞ_prop ρ' hρ'_Ξ
  -- Step B: Finite pigeonhole over Fin K to find a fixed j* ∈ GoodIdx occurring infinitely often,
  -- and compactness of Icc (lo j*) (hi j*) to extract ρ_{ψ m} → ρ_∞ ∈ Icc (lo j*) (hi j*)!
  let jseq : ℕ → Fin K := fun n => Classical.choose (hex_good_k (N0 + n) (Nat.le_add_right N0 n))
  have hex_inf_j : ∃ jstar : Fin K, { n : ℕ | jseq n = jstar }.Infinite := by
    by_contra hfin; push Not at hfin
    have hcov : (Set.univ : Set ℕ) ⊆ ⋃ j : Fin K, { n : ℕ | jseq n = j } := fun n _ => mem_iUnion.mpr ⟨jseq n, rfl⟩
    have huniv_fin : (Set.univ : Set ℕ).Finite := (Set.finite_iUnion fun j => hfin j).subset hcov
    exact Set.infinite_univ huniv_fin
  obtain ⟨jstar, hjstar_inf⟩ := hex_inf_j
  -- Extract strictly increasing ψ₁ : ℕ → ℕ with jseq (ψ₁ m) = jstar
  have hex_ψ1 : ∃ ψ1 : ℕ → ℕ, StrictMono ψ1 ∧ ∀ m, jseq (ψ1 m) = jstar := by
    let S := { n : ℕ | jseq n = jstar }
    have hS_ex : ∀ M : ℕ, ∃ n ∈ S, M < n := fun M => by
      by_contra hno; push Not at hno
      exact hjstar_inf ((Set.finite_Iic M).subset fun n hn => hno n hn)
    let f : ℕ → ℕ := Nat.rec (Classical.choose (hS_ex 0)) (fun _ prev => Classical.choose (hS_ex prev))
    have hf_mem : ∀ m, f m ∈ S := fun m => by
      induction m with
      | zero => exact (Classical.choose_spec (hS_ex 0)).1
      | succ m _ => exact (Classical.choose_spec (hS_ex (f m))).1
    have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun m => (Classical.choose_spec (hS_ex (f m))).2
    exact ⟨f, hf_mono, hf_mem⟩
  obtain ⟨ψ1, hψ1_mono, hψ1_eq⟩ := hex_ψ1
  -- Extract ρ_m := ρ_{N0 + ψ1 m} ∈ Icc (lo jstar) (hi jstar) and convergent subsequence ψ2!
  let ρseq : ℕ → ℝ := fun m => Classical.choose (Classical.choose_spec (hex_good_k (N0 + ψ1 m) (Nat.le_add_right N0 _)))
  have hρseq_in : ∀ m, ρseq m ∈ Icc (lo jstar) (hi jstar) := fun m => by
    have hspec := Classical.choose_spec (Classical.choose_spec (hex_good_k (N0 + ψ1 m) (Nat.le_add_right N0 _)))
    have hlo : lo (jseq (ψ1 m)) ≤ ρseq m := hspec.2.2.2.1
    have hhi : ρseq m ≤ hi (jseq (ψ1 m)) := hspec.2.2.2.2.1
    rw [hψ1_eq m] at hlo hhi; exact ⟨hlo, hhi⟩
  have hjstar_good : jstar ∈ GoodIdx := by
    have hspec := Classical.choose_spec (Classical.choose_spec (hex_good_k (N0 + ψ1 0) (Nat.le_add_right N0 _)))
    have hjeq : Classical.choose (hex_good_k (N0 + ψ1 0) (Nat.le_add_right N0 _)) = jstar := hψ1_eq 0
    rw [← hjeq]; exact hspec.1
  obtain ⟨ρ_inf, hρ_inf_in, ψ2, hψ2_mono, hρ_tend⟩ := isCompact_Icc.tendsto_subseq hρseq_in
  have hρ_inf_lo : 1 / 2 ≤ ρ_inf := by
    have hlo_ge : 1 / 2 ≤ lo jstar := by
      dsimp only [lo]; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) jstar.val) (Nat.cast_nonneg (α := ℝ) K)) (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    linarith [hρ_inf_in.1]
  have hρ_inf_hi : ρ_inf ≤ 11 / 20 := by
    have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hj1 : (jstar.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast jstar.isLt
    have hdiv : ((jstar.val : ℝ) + 1) / (K : ℝ) ≤ 1 := (div_le_one hK_r).mpr hj1
    have hhi_le : hi jstar ≤ 11 / 20 := by dsimp only [hi]; linarith
    linarith [hρ_inf_in.2]
  have hμ_sph_le : μ_lim (Metric.sphere (0 : Euc N) ρ_inf) ≤ ENNReal.ofReal ε := by
    have hsub : Metric.sphere (0 : Euc N) ρ_inf ⊆ Ann jstar := fun x hx => by
      have hnorm : ‖x‖ = ρ_inf := by simpa [Metric.mem_sphere] using hx
      change lo jstar ≤ ‖x‖ ∧ ‖x‖ ≤ hi jstar
      rw [hnorm]; exact hρ_inf_in
    exact le_trans (measure_mono hsub) (Finset.mem_filter.mp hjstar_good).2
  -- Step C: For EVERY a ∈ (0, 1/40), prove:
  -- μ_lim (B(0, ρ_inf - 6 a) ∩ D.P0) ≤ ofReal C_ext_el * (μ_lim (S_a) + μ_lim (closedBall 0 (ρ_inf + 2 a) \ B(0, ρ_inf - 6 a)))!
  let Ta_inf : ℝ → Set (Euc N) := fun a =>
    Metric.ball (0 : Euc N) (ρ_inf - 6 * a) ∩ { y | |lastCoord hN (D.Q y)| < a / 200000 }
  let Sa : ℝ → Set (Euc N) := fun a =>
    (Metric.closedBall (0 : Euc N) (ρ_inf + 2 * a) ∩ { y | |lastCoord hN (D.Q y)| ≤ 2 * a }) \ Ta_inf a
  let Rng : ℝ → Set (Euc N) := fun a =>
    Metric.closedBall (0 : Euc N) (ρ_inf + 2 * a) \ Metric.ball (0 : Euc N) (ρ_inf - 6 * a)
  have ha_bd : ∀ a : ℝ, 0 < a → a < 1 / 40 →
      μ_lim (Ta_inf a) ≤ ENNReal.ofReal C_ext_el * (μ_lim (Sa a) + μ_lim (Rng a)) := by
    intro a ha_pos ha_lt
    -- Let idx m := N0 + ψ1 (ψ2 m)
    let idx : ℕ → ℕ := fun m => N0 + ψ1 (ψ2 m)
    have hidx_mono : StrictMono idx := fun m n hmn => Nat.add_lt_add_left (hψ1_mono (hψ2_mono hmn)) N0
    have hTa_open : IsOpen (Ta_inf a) := Metric.isOpen_ball.inter (isOpen_lt hlast_cont.abs continuous_const)
    have hTa_sub1 : Ta_inf a ⊆ Metric.ball (0 : Euc N) 1 := inter_subset_left.trans (Metric.ball_subset_ball (by linarith))
    have hSa_cpct : IsCompact (Sa a) :=
      ((isCompact_closedBall (0 : Euc N) (ρ_inf + 2 * a)).inter_right (isClosed_le hlast_cont.abs continuous_const)).diff hTa_open
    have hRng_cpct : IsCompact (Rng a) := (isCompact_closedBall (0 : Euc N) (ρ_inf + 2 * a)).diff Metric.isOpen_ball
    have hSa_sub1 : Sa a ⊆ Metric.ball (0 : Euc N) 1 := fun x hx => Metric.closedBall_subset_ball (by linarith) hx.1.1
    have hRng_sub1 : Rng a ⊆ Metric.ball (0 : Euc N) 1 := fun x hx => Metric.closedBall_subset_ball (by linarith) hx.1
    -- For all large m: |ρseq (ψ2 m) - ρ_inf| < a, D.τ (idx m) < a / 2000000, and max_i rB i ≤ a * rs / 100!
    have hev_ρ : ∀ᶠ m in atTop, |ρseq (ψ2 m) - ρ_inf| < a := by
      have := (Metric.tendsto_nhds.mp hρ_tend) a ha_pos
      filter_upwards [this] with m hm; simpa [Real.dist_eq] using hm
    have hev_τ : ∀ᶠ m in atTop, D.τ (idx m) < a / 2000000 := by
      have := (Metric.tendsto_nhds.mp (D.τ_tendsto_zero.comp hidx_mono.tendsto_atTop)) (a / 2000000) (by positivity)
      filter_upwards [this] with m hm
      dsimp only [Function.comp_apply] at hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.rescaled_props (idx m)).2.1] at hm; exact hm
    have hev_β_a : ∀ᶠ m in atTop, 2 * stopM hN ext * (stopTau hN ext)⁻¹ * betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) ≤ a / 100 := by
      have h1 : Tendsto (fun m => 2 * stopM hN ext * (stopTau hN ext)⁻¹ * betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m))) atTop (𝓝 0) := by
        simpa using (D.hβ_tend.comp hidx_mono.tendsto_atTop).const_mul (2 * stopM hN ext * (stopTau hN ext)⁻¹)
      have := (Metric.tendsto_nhds.mp h1) (a / 100) (by positivity)
      filter_upwards [this] with m hm
      have hnn : 0 ≤ 2 * stopM hN ext * (stopTau hN ext)⁻¹ * betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (stopM_pos hN ext))) (inv_nonneg.mpr (le_of_lt (stopTau_pos hN ext))))
          (betaK_nonneg hN (D.hrs (idx m)) (D.hxs (idx m)))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hm; exact le_of_lt hm
    have hev_η_a : ∀ᶠ m in atTop, etaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) ≤ stopTau1 hN ext * (a / (100 * stopM hN ext)) ^ (N - 1) := by
      have hpos : 0 < stopTau1 hN ext * (a / (100 * stopM hN ext)) ^ (N - 1) :=
        mul_pos (stopTau1_pos hN ext) (pow_pos (div_pos ha_pos (mul_pos (by norm_num) (stopM_pos hN ext))) _)
      have := (Metric.tendsto_nhds.mp (D.hη_tend.comp hidx_mono.tendsto_atTop)) _ hpos
      filter_upwards [this] with m hm
      dsimp only [Function.comp_apply] at hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (etaK_nonneg (D.hrs (idx m)))] at hm; exact le_of_lt hm
    -- Apply energy_decay_step2b_single_k along idx m!
    let err_m : ℕ → ℝ := fun m =>
      CE.c₀⁻¹ * (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 + 1) *
        (betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) *
          badMass (D.Ms (idx m)).K (D.Es (idx m)) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs (idx m)) (D.rs (idx m)) +
         etaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) + (D.hs (idx m)).val (D.rs (idx m))) / D.ωs (idx m)
    have herr_m_tend : Tendsto (fun m => ENNReal.ofReal (err_m m)) atTop (𝓝 0) := by
      have h1 : Tendsto err_m atTop (𝓝 0) := by
        have h := (D.herr_tend.comp hidx_mono.tendsto_atTop).const_mul (CE.c₀⁻¹ * (unitSphereArea N * (30 : ℝ) ^ (N - 1) * C_30 + 1))
        simpa [err_m, mul_div_assoc] using h
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    have hev_ineq : ∀ᶠ m in atTop,
        ENNReal.ofReal (∫ y in Ta_inf a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) ≤
        ENNReal.ofReal C_ext_el *
          (ENNReal.ofReal (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
           ENNReal.ofReal (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) +
        ENNReal.ofReal (err_m m) := by
      filter_upwards [hev_ρ, hev_τ, hev_β_a, hev_η_a] with m hρm hτm hβm hηm
      have hspec := Classical.choose_spec (Classical.choose_spec (hex_good_k (idx m) (Nat.le_add_right N0 _)))
      obtain ⟨_, hρ_lo, hρ_hi, _, _, ι, hι_cnt, xB, rB, I_flat, I_sep, δ,
        hrB, hflat_I, hsep_I, hunion_I, hδ_bd, hδ_ball, hδ_geom, hIρ_sum, hΓρ_cl⟩ := hspec
      -- Show ∀ i : ι, rB i ≤ a * D.rs (idx m) / 100!
      have hrB_a : ∀ i : ι, rB i ≤ a * D.rs (idx m) / 100 := fun i => by
        have hi_mem : i ∈ I_flat ∪ I_sep := by rw [hunion_I]; trivial
        have hM1 : (1 : ℝ) ≤ stopM hN ext := by dsimp only [stopM, stopU, stopA0]; have := ext.hC_star; nlinarith
        rcases hi_mem with hi_fl | hi_sp
        · set σi := stoppingRadius (D.Ms (idx m)).K (D.Es (idx m)) (stopTau hN ext) (stopTau1 hN ext) (D.rs (idx m)) (xB i)
          have hσi_pos : 0 < σi := by nlinarith [(hrB i).2.1, (hrB i).2.2.1]
          have hσi_le : σi ≤ D.rs (idx m) / 200 := by nlinarith [(hrB i).2.1, (hrB i).2.2.2]
          have hBσ : Metric.ball (xB i) σi ⊆ Metric.ball (D.xs (idx m)) (D.rs (idx m)) := fun z hz => by
            rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (xB i) (D.xs (idx m)), Metric.mem_ball.mp (hrB i).1.2]
          have hβi := betaK_shift_le hN hσi_pos (D.hrs (idx m)) (hrB i).1.1 (D.hxs (idx m)) hBσ
          have hτ_le := le_trans (hflat_I i hi_fl) hβi
          have h1 := mul_le_mul_of_nonneg_left hτ_le (le_of_lt hσi_pos)
          have h2 : σi * ((2 * D.rs (idx m) / σi) * betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m))) =
              2 * D.rs (idx m) * betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) := by field_simp [ne_of_gt hσi_pos]
          have hσ_bd : σi ≤ 2 * (stopTau hN ext)⁻¹ * betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) * D.rs (idx m) := by
            have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt (stopTau_pos hN ext)))
            rw [h2] at h3
            have hl : (stopTau hN ext)⁻¹ * (σi * stopTau hN ext) = σi := by field_simp [ne_of_gt (stopTau_pos hN ext)]
            linarith
          have h4 : rB i ≤ 2 * stopM hN ext * (stopTau hN ext)⁻¹ * betaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) * D.rs (idx m) := by
            rw [(hrB i).2.1]; have := mul_le_mul_of_nonneg_left hσ_bd (le_of_lt (stopM_pos hN ext)); linarith
          have h5 := mul_le_mul_of_nonneg_right hβm (le_of_lt (D.hrs (idx m)))
          linarith
        · set σi := stoppingRadius (D.Ms (idx m)).K (D.Es (idx m)) (stopTau hN ext) (stopTau1 hN ext) (D.rs (idx m)) (xB i)
          have hσi_pos : 0 < σi := by nlinarith [(hrB i).2.1, (hrB i).2.2.1]
          have h1 := hsep_I i hi_sp; dsimp only at h1; rw [zpow_one_sub_eq_inv_pow hN] at h1
          have hfin_E : hausdorffEuc (N - 1) (D.Es (idx m) \ (D.Ms (idx m)).K) ≠ ⊤ :=
            ne_of_lt (D.hEs_ν (idx m)).2.2.2.2.2
          have hsub_E : (D.Es (idx m) ∩ Metric.ball (xB i) σi) \ (D.Ms (idx m)).K ⊆ D.Es (idx m) \ (D.Ms (idx m)).K :=
            Set.sdiff_subset_sdiff_left inter_subset_left
          have hmeas_le : (hausdorffEuc (N - 1) ((D.Es (idx m) ∩ Metric.ball (xB i) σi) \ (D.Ms (idx m)).K)).toReal ≤
              etaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) * (D.rs (idx m)) ^ (N - 1) := by
            have hto := ENNReal.toReal_mono hfin_E (measure_mono hsub_E)
            have hEK_eq : (hausdorffEuc (N - 1) (D.Es (idx m) \ (D.Ms (idx m)).K)).toReal =
                etaK (D.Ms (idx m)).K (D.xs (idx m)) (D.rs (idx m)) * (D.rs (idx m)) ^ (N - 1) := by
              have hE2 := (D.hEs (idx m)).2; rw [zpow_one_sub_eq_inv_pow hN] at hE2
              calc (hausdorffEuc (N - 1) (D.Es (idx m) \ (D.Ms (idx m)).K)).toReal
                  = (((D.rs (idx m)) ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (D.Es (idx m) \ (D.Ms (idx m)).K)).toReal) * (D.rs (idx m)) ^ (N - 1) := by
                      field_simp [ne_of_gt (pow_pos (D.hrs (idx m)) (N - 1))]
                _ = _ := by rw [hE2]
            rwa [← hEK_eq]
          have hσ_pow : σi ^ (N - 1) ≤ (a / (100 * stopM hN ext) * D.rs (idx m)) ^ (N - 1) := by
            have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hσi_pos) (N - 1))
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hσi_pos)), one_mul] at h2
            have h3 := le_trans h2 hmeas_le
            have h4 : stopTau1 hN ext * σi ^ (N - 1) ≤ stopTau1 hN ext * (a / (100 * stopM hN ext) * D.rs (idx m)) ^ (N - 1) := by
              rw [mul_pow]
              have := mul_le_mul_of_nonneg_right hηm (pow_nonneg (le_of_lt (D.hrs (idx m))) (N - 1))
              linarith
            exact le_of_mul_le_mul_left h4 (stopTau1_pos hN ext)
          have hσ_le : σi ≤ a / (100 * stopM hN ext) * D.rs (idx m) := by
            by_contra hgt; push Not at hgt
            have hrhs_nn : 0 ≤ a / (100 * stopM hN ext) * D.rs (idx m) :=
              mul_nonneg (div_nonneg (le_of_lt ha_pos) (mul_nonneg (by norm_num) (le_of_lt (stopM_pos hN ext)))) (le_of_lt (D.hrs (idx m)))
            have hlt := pow_lt_pow_left₀ hgt hrhs_nn (show N - 1 ≠ 0 by omega)
            linarith
          rw [(hrB i).2.1]
          have hmul := mul_le_mul_of_nonneg_left hσ_le (le_of_lt (stopM_pos hN ext))
          have hrhs : stopM hN ext * (a / (100 * stopM hN ext) * D.rs (idx m)) = a * D.rs (idx m) / 100 := by
            field_simp [ne_of_gt (stopM_pos hN ext)]
          linarith
      have hsingle := energy_decay_step2b_single_k D (idx m) ha_pos ha_lt hρ_lo hρ_hi hC30_pos
        (hN0 (idx m) (Nat.le_add_right N0 _)) hτm ι xB rB δ hrB hrB_a hδ_bd hδ_ball hδ_geom hIρ_sum hΓρ_cl
      -- Compare Ta_inf a ⊆ Ta_m and Shell_m ⊆ Sa a ∪ Rng a (since |ρseq (ψ2 m) - ρ_inf| < a)!
      have hρ_diff := abs_lt.mp hρm
      have hTa_sub : Ta_inf a ⊆ Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a) ∩ { y | |lastCoord hN (D.Q y)| < a / 200000 } :=
        inter_subset_inter_left _ (Metric.ball_subset_ball (by linarith))
      have hSh_sub : ((Metric.closedBall (0 : Euc N) (ρseq (ψ2 m) + a) ∩ { y | |lastCoord hN (D.Q y)| ≤ 2 * a }) \
          (Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a) ∩ { y | |lastCoord hN (D.Q y)| < a / 200000 })) ∪
          (Metric.closedBall (0 : Euc N) (ρseq (ψ2 m) + a) \ Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a)) ⊆
          Sa a ∪ Rng a := by
        rintro y (⟨⟨hycl, hyl⟩, hynot⟩ | ⟨hycl, hynot⟩)
        · left; exact ⟨⟨Metric.closedBall_subset_closedBall (by linarith) hycl, hyl⟩, fun h => hynot (hTa_sub h)⟩
        · right; exact ⟨Metric.closedBall_subset_closedBall (by linarith) hycl, fun h => hynot (Metric.ball_subset_ball (by linarith) h)⟩
      have hLD_m := (D.rescaled_props (idx m)).2.2.2.1.2
      have hL_le : (∫ y in Ta_inf a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) ≤
          ∫ y in (Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a) ∩ { y | |lastCoord hN (D.Q y)| < a / 200000 }) \ D.E' (idx m),
            frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y) :=
        setIntegral_mono_set (hLD_m.mono_set (Set.sdiff_subset_sdiff_left (inter_subset_left.trans (Metric.ball_subset_ball (by linarith)))))
          (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall (Set.sdiff_subset_sdiff_left hTa_sub))
      have hR_le : (∫ y in (((Metric.closedBall (0 : Euc N) (ρseq (ψ2 m) + a) ∩ { y | |lastCoord hN (D.Q y)| ≤ 2 * a }) \
            (Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a) ∩ { y | |lastCoord hN (D.Q y)| < a / 200000 })) ∪
            (Metric.closedBall (0 : Euc N) (ρseq (ψ2 m) + a) \ Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a))) \ D.E' (idx m),
            frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) ≤
          (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
          (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) := by
        have h1 : (∫ y in (((Metric.closedBall (0 : Euc N) (ρseq (ψ2 m) + a) ∩ { y | |lastCoord hN (D.Q y)| ≤ 2 * a }) \
              (Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a) ∩ { y | |lastCoord hN (D.Q y)| < a / 200000 })) ∪
              (Metric.closedBall (0 : Euc N) (ρseq (ψ2 m) + a) \ Metric.ball (0 : Euc N) (ρseq (ψ2 m) - 5 * a))) \ D.E' (idx m),
              frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) ≤
            ∫ y in (Sa a \ D.E' (idx m)) ∪ (Rng a \ D.E' (idx m)),
              frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y) := by
          have hun : (Sa a ∪ Rng a) \ D.E' (idx m) = (Sa a \ D.E' (idx m)) ∪ (Rng a \ D.E' (idx m)) := Set.union_sdiff_distrib
          rw [← hun]
          exact setIntegral_mono_set (hLD_m.mono_set (Set.sdiff_subset_sdiff_left (union_subset hSa_sub1 hRng_sub1)))
            (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall (Set.sdiff_subset_sdiff_left hSh_sub))
        have h2 : (∫ y in (Sa a \ D.E' (idx m)) ∪ (Rng a \ D.E' (idx m)),
              frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) ≤
            (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
            (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) := by
          have hun2 : (Sa a \ D.E' (idx m)) ∪ (Rng a \ D.E' (idx m)) =
              (Sa a \ D.E' (idx m)) ∪ ((Rng a \ D.E' (idx m)) \ (Sa a \ D.E' (idx m))) := by
            ext x; by_cases hx : x ∈ Sa a \ D.E' (idx m) <;> simp [hx]
          have hmeas_E' : MeasurableSet (D.E' (idx m)) := by
            obtain ⟨_, FE', hFE'_cl, hEF'⟩ := (D.rescaled_props (idx m)).1
            rw [hEF']; exact hFE'_cl.measurableSet.inter measurableSet_ball
          have hmeas_diff : MeasurableSet ((Rng a \ D.E' (idx m)) \ (Sa a \ D.E' (idx m))) :=
            (hRng_cpct.measurableSet.diff hmeas_E').diff (hSa_cpct.measurableSet.diff hmeas_E')
          rw [hun2, setIntegral_union disjoint_sdiff_self_right hmeas_diff
            (hLD_m.mono_set (Set.sdiff_subset_sdiff_left hSa_sub1))
            (hLD_m.mono_set (sdiff_subset.trans (Set.sdiff_subset_sdiff_left hRng_sub1)))]
          exact add_le_add le_rfl (setIntegral_mono_set (hLD_m.mono_set (Set.sdiff_subset_sdiff_left hRng_sub1))
            (ae_of_all _ fun _ => frobNormSq_nonneg _) (Eventually.of_forall sdiff_subset))
        exact le_trans h1 h2
      have herr_nn : 0 ≤ err_m m := by
        dsimp only [err_m]
        have hβ := betaK_nonneg hN (D.hrs (idx m)) (D.hxs (idx m))
        have hm := badMass_nonneg (K := (D.Ms (idx m)).K) (E := D.Es (idx m)) (τ := stopTau hN ext)
          (τ₁ := stopTau1 hN ext) (M := stopM hN ext) (x₀ := D.xs (idx m)) (D.hrs (idx m))
        have hη := etaK_nonneg (K := (D.Ms (idx m)).K) (x₀ := D.xs (idx m)) (D.hrs (idx m))
        have hh := (D.hs (idx m)).nonneg (D.rs (idx m)) (D.hrs (idx m))
        have hσ := unitSphereArea_pos hN
        have hω := D.hωs_pos (idx m)
        have hc := CE.hc₀
        positivity
      have hmul_nn : 0 ≤ C_ext_el *
          ((∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
           (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) :=
        mul_nonneg (le_of_lt hC_ext_el_pos) (add_nonneg (integral_nonneg fun _ => frobNormSq_nonneg _)
          (integral_nonneg fun _ => frobNormSq_nonneg _))
      rw [← ENNReal.ofReal_add (integral_nonneg fun _ => frobNormSq_nonneg _) (integral_nonneg fun _ => frobNormSq_nonneg _),
          ← ENNReal.ofReal_mul (le_of_lt hC_ext_el_pos), ← ENNReal.ofReal_add hmul_nn herr_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_left hR_le (le_of_lt hC_ext_el_pos)
      dsimp only [C_ext_el, err_m] at hmul ⊢
      linarith
    -- Pass to m → ∞ via liminf / limsup!
    have hL_lsc : μ_lim (Ta_inf a) ≤ Filter.liminf (fun m => ENNReal.ofReal
        (∫ y in Ta_inf a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) atTop := by
      refine le_trans (hμ_lsc (Ta_inf a) hTa_open hTa_sub1) ?_
      rw [Filter.liminf_eq, Filter.liminf_eq]
      exact sSup_le fun b hb => le_sSup (hidx_mono.tendsto_atTop.eventually hb)
    have hR_usc_Sa : Filter.limsup (fun m => ENNReal.ofReal
        (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) atTop ≤ μ_lim (Sa a) := by
      refine le_trans ?_ (hμ_usc (Sa a) hSa_cpct hSa_sub1)
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact le_sInf fun b hb => sInf_le (hidx_mono.tendsto_atTop.eventually hb)
    have hR_usc_Rng : Filter.limsup (fun m => ENNReal.ofReal
        (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) atTop ≤ μ_lim (Rng a) := by
      refine le_trans ?_ (hμ_usc (Rng a) hRng_cpct hRng_sub1)
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact le_sInf fun b hb => sInf_le (hidx_mono.tendsto_atTop.eventually hb)
    calc μ_lim (Ta_inf a)
        ≤ Filter.liminf (fun m => ENNReal.ofReal (∫ y in Ta_inf a \ D.E' (idx m),
            frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) atTop := hL_lsc
      _ ≤ Filter.limsup (fun m => ENNReal.ofReal (∫ y in Ta_inf a \ D.E' (idx m),
            frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) atTop := Filter.liminf_le_limsup
      _ ≤ Filter.limsup (fun m => ENNReal.ofReal C_ext_el *
            (ENNReal.ofReal (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
             ENNReal.ofReal (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) +
            ENNReal.ofReal (err_m m)) atTop :=
          Filter.limsup_le_limsup hev_ineq
      _ ≤ Filter.limsup (fun m => ENNReal.ofReal C_ext_el *
            (ENNReal.ofReal (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
             ENNReal.ofReal (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)))) atTop +
          Filter.limsup (fun m => ENNReal.ofReal (err_m m)) atTop :=
          ENNReal.limsup_add_le (u := fun m => ENNReal.ofReal C_ext_el *
            (ENNReal.ofReal (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
             ENNReal.ofReal (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))))
            (v := fun m => ENNReal.ofReal (err_m m))
      _ = ENNReal.ofReal C_ext_el * Filter.limsup (fun m =>
            ENNReal.ofReal (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)) +
            ENNReal.ofReal (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))) atTop + 0 := by
          rw [herr_m_tend.limsup_eq, ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C_ext_el * (μ_lim (Sa a) + μ_lim (Rng a)) := by
          rw [add_zero]
          exact mul_le_mul_of_nonneg_left (le_trans (ENNReal.limsup_add_le
            (u := fun m => ENNReal.ofReal (∫ y in Sa a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y)))
            (v := fun m => ENNReal.ofReal (∫ y in Rng a \ D.E' (idx m), frobNormSq (symGrad (D.u' (idx m)) (Metric.ball 0 1 \ D.E' (idx m)) y))))
            (add_le_add hR_usc_Sa hR_usc_Rng)) zero_le
  -- Step D: Pass to a = 1 / (m + 50) → 0⁺ via monotone convergence on LHS and dominated convergence on RHS!
  let aseq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 50)
  have haseq_pos : ∀ m, 0 < aseq m := fun m => by dsimp only [aseq]; positivity
  have haseq_lt : ∀ m, aseq m < 1 / 40 := fun m => by
    dsimp only [aseq]
    have h1 : (40 : ℝ) < (m : ℝ) + 50 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact one_div_lt_one_div_of_lt (by norm_num) h1
  have hP0_sub_union : Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0 ⊆ ⋃ m : ℕ, (Metric.ball (0 : Euc N) (ρ_inf - 6 * aseq m) ∩ D.P0) := by
    intro x ⟨hxB, hxP⟩
    have hx_lt : ‖x‖ < ρ_inf := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hxB) hρ_inf_lo
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (ρ_inf - ‖x‖) / 6 by linarith)
    refine mem_iUnion.mpr ⟨m, ?_, hxP⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hle : aseq m ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hmono_P0 : Monotone (fun m => Metric.ball (0 : Euc N) (ρ_inf - 6 * aseq m) ∩ D.P0) := fun m n hmn x ⟨hxB, hxP⟩ =>
    ⟨Metric.ball_subset_ball (by
      have h1 : (m : ℝ) + 50 ≤ (n : ℝ) + 50 := by exact_mod_cast Nat.add_le_add_right hmn 50
      have h2 : aseq n ≤ aseq m := one_div_le_one_div_of_le (by positivity) h1
      linarith) hxB, hxP⟩
  have hP0_lim : μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0) ≤
      Filter.liminf (fun m => μ_lim (Ta_inf (aseq m))) atTop := by
    have h1 : μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0) ≤
        ⨆ m : ℕ, μ_lim (Metric.ball (0 : Euc N) (ρ_inf - 6 * aseq m) ∩ D.P0) := by
      rw [← hmono_P0.measure_iUnion]; exact measure_mono hP0_sub_union
    have h2 : ⨆ m : ℕ, μ_lim (Metric.ball (0 : Euc N) (ρ_inf - 6 * aseq m) ∩ D.P0) =
        Filter.liminf (fun m => μ_lim (Metric.ball (0 : Euc N) (ρ_inf - 6 * aseq m) ∩ D.P0)) atTop := by
      have hm : Monotone (fun m => μ_lim (Metric.ball (0 : Euc N) (ρ_inf - 6 * aseq m) ∩ D.P0)) :=
        fun m n hmn => measure_mono (hmono_P0 hmn)
      exact (tendsto_atTop_iSup hm).liminf_eq.symm
    rw [h2] at h1
    refine le_trans h1 (Filter.liminf_le_liminf (Eventually.of_forall fun m => measure_mono fun x ⟨hxB, hxP⟩ =>
      ⟨hxB, by change |lastCoord hN (D.Q x)| < aseq m / 200000; rw [show lastCoord hN (D.Q x) = 0 from hxP, abs_zero]; positivity⟩))
  -- Dominated convergence for μ_lim (Sa (aseq m)) and μ_lim (Rng (aseq m)) → ≤ μ_lim (sphere 0 ρ_inf)!
  have hSa_lim : Filter.limsup (fun m => μ_lim (Sa (aseq m))) atTop ≤ μ_lim (Metric.sphere (0 : Euc N) ρ_inf) := by
    have hmeas_Sa : ∀ m, MeasurableSet (Sa (aseq m)) := fun m =>
      ((isClosed_closedBall.inter (isClosed_le hlast_cont.abs continuous_const)).measurableSet.diff
        (Metric.isOpen_ball.inter (isOpen_lt hlast_cont.abs continuous_const)).measurableSet)
    have hsub1 : ∀ m, Sa (aseq m) ⊆ Metric.ball (0 : Euc N) 1 := fun m x hx =>
      Metric.closedBall_subset_ball (by linarith [haseq_lt m]) hx.1.1
    let Tail : ℕ → Set (Euc N) := fun m => ⋃ n ≥ m, Sa (aseq n)
    have hTail_anti : Antitone Tail := fun m₁ m₂ h12 x hx => by
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨n, le_trans h12 hn, hxn⟩
    have hTail_meas : ∀ m, NullMeasurableSet (Tail m) μ_lim := fun m =>
      (MeasurableSet.biUnion (to_countable _) fun n _ => hmeas_Sa n).nullMeasurableSet
    have hTail_fin : μ_lim (Tail 0) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (iUnion₂_subset fun n _ => hsub1 n)) (lt_of_le_of_lt hμ_le1 ENNReal.one_lt_top))
    have hInter_sub : (⋂ m : ℕ, Tail m) ⊆ Metric.sphere (0 : Euc N) ρ_inf := by
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases hxP : lastCoord hN (D.Q x) = 0
        · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < (ρ_inf - ‖x‖) / 6 by linarith)
          obtain ⟨n, hnM, hxn⟩ := mem_iUnion₂.mp (mem_iInter.mp hx M)
          have ha_lt : aseq n < (ρ_inf - ‖x‖) / 6 :=
            lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ n + 50))) hM
          exact hxn.2 ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith,
            by change |lastCoord hN (D.Q x)| < aseq n / 200000; rw [hxP, abs_zero]; positivity⟩
        · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < |lastCoord hN (D.Q x)| / 2 by positivity)
          obtain ⟨n, hnM, hxn⟩ := mem_iUnion₂.mp (mem_iInter.mp hx M)
          have ha_lt : aseq n < |lastCoord hN (D.Q x)| / 2 :=
            lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ n + 50))) hM
          have hle2 : |lastCoord hN (D.Q x)| ≤ 2 * aseq n := hxn.1.2
          linarith
      · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < (‖x‖ - ρ_inf) / 2 by linarith)
        obtain ⟨n, hnM, hxn⟩ := mem_iUnion₂.mp (mem_iInter.mp hx M)
        have ha_lt : aseq n < (‖x‖ - ρ_inf) / 2 :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ n + 50))) hM
        have hle := Metric.mem_closedBall.mp hxn.1.1
        rw [dist_zero_right] at hle; linarith
    have htend_Tail : Tendsto (fun m => μ_lim (Tail m)) atTop (𝓝 (μ_lim (⋂ m : ℕ, Tail m))) :=
      tendsto_measure_iInter_atTop hTail_meas hTail_anti ⟨0, hTail_fin⟩
    have hle_Tail : ∀ m, μ_lim (Sa (aseq m)) ≤ μ_lim (Tail m) := fun m =>
      measure_mono fun x hx => mem_iUnion₂.mpr ⟨m, le_rfl, hx⟩
    calc Filter.limsup (fun m => μ_lim (Sa (aseq m))) atTop
        ≤ Filter.limsup (fun m => μ_lim (Tail m)) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hle_Tail)
      _ = μ_lim (⋂ m : ℕ, Tail m) := htend_Tail.limsup_eq
      _ ≤ μ_lim (Metric.sphere (0 : Euc N) ρ_inf) := measure_mono hInter_sub
  have hRng_lim : Filter.limsup (fun m => μ_lim (Rng (aseq m))) atTop ≤ μ_lim (Metric.sphere (0 : Euc N) ρ_inf) := by
    have hRng_anti : Antitone (fun m => Rng (aseq m)) := fun m n hmn x ⟨h1, h2⟩ => by
      have hle : aseq n ≤ aseq m := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 50)
      exact ⟨Metric.closedBall_subset_closedBall (by linarith) h1, fun h => h2 (Metric.ball_subset_ball (by linarith) h)⟩
    have hRng_meas : ∀ m, NullMeasurableSet (Rng (aseq m)) μ_lim := fun m =>
      (isClosed_closedBall.measurableSet.diff measurableSet_ball).nullMeasurableSet
    have hrad0 : ρ_inf + 2 * aseq 0 < 1 := by
      have ha0 : aseq 0 = 1 / 50 := by dsimp only [aseq]; norm_num
      rw [ha0]; linarith [hρ_inf_hi]
    have hRng0_sub : Rng (aseq 0) ⊆ Metric.ball (0 : Euc N) 1 := fun x hx =>
      Metric.closedBall_subset_ball hrad0 hx.1
    have hRng_fin : μ_lim (Rng (aseq 0)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hRng0_sub) (lt_of_le_of_lt hμ_le1 ENNReal.one_lt_top))
    have hInter_sub : (⋂ m : ℕ, Rng (aseq m)) ⊆ Metric.sphere (0 : Euc N) ρ_inf := by
      intro x hx; rw [Metric.mem_sphere, dist_zero_right]
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (ρ_inf - ‖x‖) / 6 by linarith)
        have ha_lt : aseq m < (ρ_inf - ‖x‖) / 6 :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hm
        exact (mem_iInter.mp hx m).2 (by rw [Metric.mem_ball, dist_zero_right]; linarith)
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (‖x‖ - ρ_inf) / 2 by linarith)
        have ha_lt : aseq m < (‖x‖ - ρ_inf) / 2 :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hm
        have hle := Metric.mem_closedBall.mp (mem_iInter.mp hx m).1
        rw [dist_zero_right] at hle; linarith
    have htend : Tendsto (fun m => μ_lim (Rng (aseq m))) atTop (𝓝 (μ_lim (⋂ m : ℕ, Rng (aseq m)))) :=
      tendsto_measure_iInter_atTop hRng_meas hRng_anti ⟨0, hRng_fin⟩
    rw [htend.limsup_eq]; exact measure_mono hInter_sub
  -- Combine Step C + Step D!
  calc μ_lim (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0)
      ≤ Filter.liminf (fun m => μ_lim (Ta_inf (aseq m))) atTop := hP0_lim
    _ ≤ Filter.limsup (fun m => μ_lim (Ta_inf (aseq m))) atTop := Filter.liminf_le_limsup
    _ ≤ Filter.limsup (fun m => ENNReal.ofReal C_ext_el * (μ_lim (Sa (aseq m)) + μ_lim (Rng (aseq m)))) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall fun m => ha_bd (aseq m) (haseq_pos m) (haseq_lt m))
    _ = ENNReal.ofReal C_ext_el * Filter.limsup (fun m => μ_lim (Sa (aseq m)) + μ_lim (Rng (aseq m))) atTop :=
        ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C_ext_el * (μ_lim (Metric.sphere (0 : Euc N) ρ_inf) + μ_lim (Metric.sphere (0 : Euc N) ρ_inf)) :=
        mul_le_mul_of_nonneg_left (le_trans (ENNReal.limsup_add_le (u := fun m => μ_lim (Sa (aseq m))) (v := fun m => μ_lim (Rng (aseq m)))) (add_le_add hSa_lim hRng_lim)) zero_le
    _ ≤ ENNReal.ofReal C_ext_el * (ENNReal.ofReal ε + ENNReal.ofReal ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hμ_sph_le hμ_sph_le) zero_le
    _ = ENNReal.ofReal (2 * C_ext_el * ε) := by
        rw [← ENNReal.ofReal_add (le_of_lt hε_pos) (le_of_lt hε_pos), ← ENNReal.ofReal_mul (le_of_lt hC_ext_el_pos)]
        congr 1; ring

set_option maxHeartbeats 1000000 in
/-- **Proposition 8.4 (`prop:energy-decay`)**: Decay of the normalized elastic energy `ω_u`. -/
theorem prop_8_4_energy_decay {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ C_el : ℝ, 1 ≤ C_el ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        ∃ (C_el_b eps_el : ℝ), 1 ≤ C_el_b ∧ 0 < eps_el ∧
          ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
            (x₀ : Euc N) (r₀ : ℝ) (E : Set (Euc N)),
            0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
            h.val r₀ ≤ ext.eps_Ahlf → betaK M.K x₀ r₀ ≤ eps_el →
            IsMinSepExt M.K E x₀ r₀ →
            omegaU M.u M.K Ω x₀ (b * r₀) ≤
              C_el * b * omegaU M.u M.K Ω x₀ r₀ +
              C_el_b * (betaK M.K x₀ r₀ *
                badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
                etaK M.K x₀ r₀ + h.val r₀) := by
  let C_el : ℝ := max ((2 : ℝ) ^ N) (2 * ext.C_gm12 * unitBallVol N + 1)
  have hC_el_ge1 : 1 ≤ C_el := le_trans (one_le_pow₀ (by norm_num)) (le_max_left _ _)
  refine ⟨C_el, hC_el_ge1, ?_⟩
  intro b hb_pos hb_le
  -- Case 1: 1 / 2 ≤ b ≤ 1 (immediate from omegaU_scale_le!)
  by_cases hb_half : 1 / 2 ≤ b
  · refine ⟨1, 1, le_rfl, zero_lt_one, ?_⟩
    intro Ω h M x₀ r₀ E hr₀ hx₀ hB hh _ _
    have hint := integrableOn_symGrad_ball hN ext M hr₀ hB hh
    have hsc := omegaU_scale_le hN (mul_pos hb_pos hr₀) (by nlinarith) hint
    have hrat : r₀ / (b * r₀) = b⁻¹ := by field_simp [ne_of_gt hr₀, ne_of_gt hb_pos]
    rw [hrat] at hsc
    have hb_inv : b⁻¹ ≤ 2 := (inv_le_comm₀ hb_pos (by norm_num)).mpr (by norm_num; linarith)
    have hpow : (b⁻¹) ^ (N - 1) ≤ (2 : ℝ) ^ (N - 1) := pow_le_pow_left₀ (by positivity) hb_inv _
    have h2N : (2 : ℝ) ^ (N - 1) ≤ (2 : ℝ) ^ N * b := by
      have : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (N - 1)]
    have hω_nn := omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x₀) hr₀
    have hβ_nn := betaK_nonneg hN hr₀ hx₀
    have hm_nn := badMass_nonneg (K := M.K) (E := E) (τ := stopTau hN ext) (τ₁ := stopTau1 hN ext) (M := stopM hN ext) (x₀ := x₀) hr₀
    have hη_nn := etaK_nonneg (K := M.K) (x₀ := x₀) hr₀
    have hh_nn := h.nonneg r₀ hr₀
    have hC_ge : (2 : ℝ) ^ N ≤ C_el := le_max_left _ _
    have h1 : (b⁻¹) ^ (N - 1) * omegaU M.u M.K Ω x₀ r₀ ≤ C_el * b * omegaU M.u M.K Ω x₀ r₀ :=
      mul_le_mul_of_nonneg_right (le_trans hpow (le_trans h2N (mul_le_mul_of_nonneg_right hC_ge (le_of_lt hb_pos)))) hω_nn
    nlinarith [mul_nonneg hβ_nn hm_nn]
  -- Case 2: 0 < b < 1 / 2 (proof by contradiction via blow-up!)
  push Not at hb_half
  by_contra hno; push Not at hno
  -- For every n : ℕ, taking C_el_b = n + 1 and eps_el = 1 / (n + 1) yields a counterexample!
  have hex_n : ∀ n : ℕ, ∃ (Ω : Set (Euc N)) (h : Gauge) (M : GriffithAlmostMinimizer Ω CE h)
      (x₀ : Euc N) (r₀ : ℝ) (E : Set (Euc N)),
      0 < r₀ ∧ x₀ ∈ M.K ∧ Metric.ball x₀ r₀ ⊆ Ω ∧ h.val r₀ ≤ ext.eps_Ahlf ∧
      betaK M.K x₀ r₀ ≤ 1 / ((n : ℝ) + 1) ∧ IsMinSepExt M.K E x₀ r₀ ∧
      C_el * b * omegaU M.u M.K Ω x₀ r₀ +
        ((n : ℝ) + 1) * (betaK M.K x₀ r₀ *
          badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
          etaK M.K x₀ r₀ + h.val r₀) < omegaU M.u M.K Ω x₀ (b * r₀) := fun n => by
    have h1 := hno ((n : ℝ) + 1) (1 / ((n : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact h1
  choose Ωs hs Ms xs rs Es hrs hxs hBs hhs hβ_n hEs hcontra using hex_n
  -- Extract optimal normals νs n ∈ S^{N-1} for Es n
  have hex_ν : ∀ n : ℕ, ∃ ν : Euc N, IsOptimalNormal (Ms n).K (xs n) (rs n) ν ∧
      Es n ∈ CsepWith (Ms n).K (xs n) (rs n) ν := fun n => (hEs n).1
  choose νs hνs_opt hEs_ν using hex_ν
  -- Extract subsequence ψ0 with νs (ψ0 k) → ν₀ ∈ S^{N-1}
  obtain ⟨ν₀, hν₀_sph, ψ0, hψ0_mono, hν_tend⟩ :=
    (isCompact_sphere (0 : Euc N) 1).tendsto_subseq fun n => (hνs_opt n).1
  have hν₀_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere] using hν₀_sph
  obtain ⟨Q, hQν₀⟩ := exists_rot_to_eN hN ν₀ hν₀_norm
  -- Check ω_n > 0 and convergence of β_n, η_n, err_n / ω_n → 0!
  let ωs : ℕ → ℝ := fun n => omegaU (Ms n).u (Ms n).K (Ωs n) (xs n) (rs n)
  have hω_pos : ∀ n, 0 < ωs n := fun n => by
    have hnn := omegaU_nonneg (u := (Ms n).u) (K := (Ms n).K) (Ω := Ωs n) (x₀ := xs n) (hrs n)
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hint := integrableOn_symGrad_ball hN ext (Ms n) (hrs n) (hBs n) (hhs n)
    have hsc := omegaU_scale_le hN (mul_pos hb_pos (hrs n)) (by nlinarith [hb_half, hrs n]) hint
    change omegaU (Ms n).u (Ms n).K (Ωs n) (xs n) (b * rs n) ≤ (rs n / (b * rs n)) ^ (N - 1) * ωs n at hsc
    rw [← h0, mul_zero] at hsc
    have hβ_nn := betaK_nonneg hN (hrs n) (hxs n)
    have hm_nn := badMass_nonneg (K := (Ms n).K) (E := Es n) (τ := stopTau hN ext) (τ₁ := stopTau1 hN ext) (M := stopM hN ext) (x₀ := xs n) (hrs n)
    have hη_nn := etaK_nonneg (K := (Ms n).K) (x₀ := xs n) (hrs n)
    have hh_nn := (hs n).nonneg (rs n) (hrs n)
    have hc := hcontra n
    change C_el * b * ωs n + _ < _ at hc
    rw [← h0, mul_zero, zero_add] at hc
    nlinarith [mul_nonneg hβ_nn hm_nn]
  have hω_le_bar : ∀ n, ωs n ≤ ext.Cbar_Ahlf := fun n =>
    (ext.ahlfors_regularity (Ms n) (xs n) (rs n) (hrs n) (hBs n) (hhs n)).1
  have hωb_le : ∀ n, omegaU (Ms n).u (Ms n).K (Ωs n) (xs n) (b * rs n) ≤ (b⁻¹) ^ (N - 1) * ωs n := fun n => by
    have hint := integrableOn_symGrad_ball hN ext (Ms n) (hrs n) (hBs n) (hhs n)
    have hsc := omegaU_scale_le hN (mul_pos hb_pos (hrs n)) (by nlinarith [hb_half, hrs n]) hint
    have hrat : rs n / (b * rs n) = b⁻¹ := by field_simp [ne_of_gt (hrs n), ne_of_gt hb_pos]
    rwa [hrat] at hsc
  have hβ_tend : Tendsto (fun n => betaK (Ms n).K (xs n) (rs n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => betaK_nonneg hN (hrs n) (hxs n)) hβ_n tendsto_one_div_add_atTop_nhds_zero_nat
  have herr_tend : Tendsto (fun n =>
      (betaK (Ms n).K (xs n) (rs n) *
        badMass (Ms n).K (Es n) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (xs n) (rs n) +
       etaK (Ms n).K (xs n) (rs n) + (hs n).val (rs n)) / ωs n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (by
      have h1 := betaK_nonneg hN (hrs n) (hxs n)
      have h2 := badMass_nonneg (K := (Ms n).K) (E := Es n) (τ := stopTau hN ext) (τ₁ := stopTau1 hN ext) (M := stopM hN ext) (x₀ := xs n) (hrs n)
      have h3 := etaK_nonneg (K := (Ms n).K) (x₀ := xs n) (hrs n)
      have h4 := (hs n).nonneg (rs n) (hrs n)
      nlinarith [mul_nonneg h1 h2]) (le_of_lt (hω_pos n))) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b⁻¹) ^ (N - 1)))
    have h1 : ((n : ℝ) + 1) * (betaK (Ms n).K (xs n) (rs n) *
        badMass (Ms n).K (Es n) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (xs n) (rs n) +
        etaK (Ms n).K (xs n) (rs n) + (hs n).val (rs n)) ≤ (b⁻¹) ^ (N - 1) * ωs n := by
      have hc := hcontra n; have hwb := hωb_le n
      change C_el * b * ωs n + _ < _ at hc
      have hnn : 0 ≤ C_el * b * ωs n := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hb_pos)) (le_of_lt (hω_pos n))
      linarith
    rw [div_le_iff₀ (hω_pos n)]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
    calc betaK (Ms n).K (xs n) (rs n) *
          badMass (Ms n).K (Es n) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (xs n) (rs n) +
          etaK (Ms n).K (xs n) (rs n) + (hs n).val (rs n)
        ≤ ((n : ℝ) + 1)⁻¹ * ((b⁻¹) ^ (N - 1) * ωs n) := h2
      _ = (b ^ (N - 1))⁻¹ * ((n : ℝ) + 1)⁻¹ * ωs n := by rw [inv_pow]; ring
  have hη_tend : Tendsto (fun n => etaK (Ms n).K (xs n) (rs n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => etaK_nonneg (hrs n)) (fun n => ?_)
      (by simpa using herr_tend.const_mul ext.Cbar_Ahlf)
    have h1 : etaK (Ms n).K (xs n) (rs n) / ωs n ≤
        (betaK (Ms n).K (xs n) (rs n) *
          badMass (Ms n).K (Es n) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (xs n) (rs n) +
         etaK (Ms n).K (xs n) (rs n) + (hs n).val (rs n)) / ωs n := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (hω_pos n))
      have hβ := betaK_nonneg hN (hrs n) (hxs n)
      have hm := badMass_nonneg (K := (Ms n).K) (E := Es n) (τ := stopTau hN ext) (τ₁ := stopTau1 hN ext) (M := stopM hN ext) (x₀ := xs n) (hrs n)
      have hh := (hs n).nonneg (rs n) (hrs n)
      nlinarith [mul_nonneg hβ hm]
    have h2 : etaK (Ms n).K (xs n) (rs n) = ωs n * (etaK (Ms n).K (xs n) (rs n) / ωs n) := by
      field_simp [ne_of_gt (hω_pos n)]
    conv_lhs => rw [h2]
    exact mul_le_mul (hω_le_bar n) h1
      (div_nonneg (etaK_nonneg (K := (Ms n).K) (x₀ := xs n) (hrs n)) (le_of_lt (hω_pos n)))
      (by linarith [ext.hCbar_Ahlf])
  -- Package BlowupData along ψ0!
  let D0 : BlowupData hN ext :=
    { Ωs := fun k => Ωs (ψ0 k), hs := fun k => hs (ψ0 k), Ms := fun k => Ms (ψ0 k),
      xs := fun k => xs (ψ0 k), rs := fun k => rs (ψ0 k), Es := fun k => Es (ψ0 k),
      νs := fun k => νs (ψ0 k), ωs := fun k => ωs (ψ0 k),
      hrs := fun k => hrs (ψ0 k), hxs := fun k => hxs (ψ0 k), hBs := fun k => hBs (ψ0 k),
      hhs := fun k => hhs (ψ0 k), hEs := fun k => hEs (ψ0 k), hνs_opt := fun k => hνs_opt (ψ0 k),
      hEs_ν := fun k => hEs_ν (ψ0 k), hωs_pos := fun k => hω_pos (ψ0 k), hωs_eq := fun _ => rfl,
      hβ_tend := hβ_tend.comp hψ0_mono.tendsto_atTop,
      hη_tend := hη_tend.comp hψ0_mono.tendsto_atTop,
      herr_tend := herr_tend.comp hψ0_mono.tendsto_atTop,
      Q := Q, ν₀ := ν₀, hν₀_sph := hν₀_sph, hQν₀ := hQν₀, hν_tend := hν_tend }
  -- Apply ext.eva10_h1_slit_compactness to D0!
  obtain ⟨φ, u_lim, μ_lim, a_pos, a_neg, hφ_mono, ha_rig, hu_lim, hu_lim_le1, hμ_le1,
    hL2_pos, hL2_neg, hμ_lsc, hμ_usc, hweak⟩ :=
    ext.eva10_h1_slit_compactness Q D0.E' D0.u' D0.τ (fun k => by
      have hp := D0.rescaled_props k
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, le_of_eq hp.2.2.2.2.1⟩) D0.τ_tendsto_zero
  let D : BlowupData hN ext := D0.subseq φ hφ_mono
  -- Step 1: Euler–Lagrange equation for u_lim
  have hEL := energy_decay_step1_euler_lagrange D u_lim hu_lim hweak
  -- Choose b' ∈ (b, 1/2] with (b')^N < 2 * b^N (by continuity of t ↦ t^N at b!)
  have hex_b' : ∃ b' : ℝ, b < b' ∧ b' ≤ 1 / 2 ∧ b' ^ N < 2 * b ^ N := by
    have hcont : Continuous (fun t : ℝ => t ^ N) := continuous_pow N
    have hlt : b ^ N < 2 * b ^ N := by linarith [pow_pos hb_pos N]
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) b hlt
    let b' := min (1 / 2) (b + δ / 2)
    refine ⟨b', lt_min hb_half (by linarith), min_le_left _ _, hBδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right (1 / 2) (b + δ / 2), lt_min hb_half (by linarith : b < b + δ / 2)]
  obtain ⟨b', hb'_gt, hb'_le, hb'_pow⟩ := hex_b'
  have hb'_pos : 0 < b' := lt_trans hb_pos hb'_gt
  -- Apply gm12_flat_slit_elasticity to u_lim at b' ≤ 1/2!
  have hgm12 := ext.gm12_flat_slit_elasticity Q u_lim hu_lim hEL b' hb'_pos hb'_le
  -- Step 2a: μ_lim (B(0, b') \ P_0) ≤ ofReal (∫_{B(0, b') \ P_0} |e(u_lim)|^2)
  have h2a := energy_decay_step2a_interior_strong D u_lim μ_lim a_pos a_neg ha_rig hu_lim hu_lim_le1
    hL2_pos hL2_neg hμ_lsc hEL hb'_pos hb'_le
  -- Step 2b: μ_lim (B(0, 1/2) ∩ P_0) = 0
  have h2b := energy_decay_step2b_no_concentration D μ_lim hμ_le1 hμ_lsc hμ_usc
  -- Contradict C_el * b^N ≤ μ_lim (closedBall 0 b) ≤ μ_lim (B(0, b')) < C_el * b^N!
  have hlower : ENNReal.ofReal (C_el * b ^ N) ≤ μ_lim (Metric.closedBall (0 : Euc N) b) := by
    have hcb_sub1 : Metric.closedBall (0 : Euc N) b ⊆ Metric.ball (0 : Euc N) 1 :=
      Metric.closedBall_subset_ball (by linarith)
    refine le_trans ?_ (hμ_usc (Metric.closedBall 0 b) (isCompact_closedBall 0 b) hcb_sub1)
    have hconst : ENNReal.ofReal (C_el * b ^ N) = Filter.limsup (fun _ : ℕ => ENNReal.ofReal (C_el * b ^ N)) atTop :=
      tendsto_const_nhds.limsup_eq.symm
    rw [hconst]
    refine Filter.limsup_le_limsup (Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal ?_)
    have h1 := (D.rescaled_props k).2.2.2.2.2 b hb_pos (le_trans (le_of_lt hb_half) (by norm_num))
    have h2 : (∫ y in Metric.ball 0 b \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)) ≤
        ∫ y in Metric.closedBall 0 b \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y) :=
      setIntegral_mono_set ((D.rescaled_props k).2.2.2.1.2.mono_set (Set.sdiff_subset_sdiff_left hcb_sub1))
        (ae_of_all _ fun _ => frobNormSq_nonneg _)
        (Eventually.of_forall (Set.sdiff_subset_sdiff_left Metric.ball_subset_closedBall))
    have h3 : C_el * b ^ N < b ^ (N - 1) * omegaU (D.Ms k).u (D.Ms k).K (D.Ωs k) (D.xs k) (b * D.rs k) / D.ωs k := by
      have hc := hcontra (ψ0 (φ k))
      have hnn : 0 ≤ ((ψ0 (φ k) : ℝ) + 1) * (betaK (D.Ms k).K (D.xs k) (D.rs k) *
          badMass (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) +
          etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) := by
        have hβ := betaK_nonneg hN (D.hrs k) (D.hxs k)
        have hm := badMass_nonneg (K := (D.Ms k).K) (E := D.Es k) (τ := stopTau hN ext) (τ₁ := stopTau1 hN ext) (M := stopM hN ext) (x₀ := D.xs k) (D.hrs k)
        have hη := etaK_nonneg (K := (D.Ms k).K) (x₀ := D.xs k) (D.hrs k)
        have hh := (D.hs k).nonneg (D.rs k) (D.hrs k)
        have hpos : (0 : ℝ) ≤ (ψ0 (φ k) : ℝ) + 1 := by positivity
        nlinarith [mul_nonneg hβ hm]
      have hgt : C_el * b * D.ωs k < omegaU (D.Ms k).u (D.Ms k).K (D.Ωs k) (D.xs k) (b * D.rs k) := by
        change C_el * b * D.ωs k + ((ψ0 (φ k) : ℝ) + 1) * (betaK (D.Ms k).K (D.xs k) (D.rs k) *
            badMass (D.Ms k).K (D.Es k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) (D.xs k) (D.rs k) +
            etaK (D.Ms k).K (D.xs k) (D.rs k) + (D.hs k).val (D.rs k)) <
          omegaU (D.Ms k).u (D.Ms k).K (D.Ωs k) (D.xs k) (b * D.rs k) at hc
        linarith
      have hmul := mul_lt_mul_of_pos_left hgt (pow_pos hb_pos (N - 1))
      have hpowN : b ^ (N - 1) * b = b ^ N := by
        cases N with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [lt_div_iff₀ (D.hωs_pos k)]
      have hl : C_el * b ^ N * D.ωs k = b ^ (N - 1) * (C_el * b * D.ωs k) := by rw [← hpowN]; ring
      linarith
    change C_el * b ^ N ≤ ∫ y in Metric.closedBall 0 b \ D.E' k, frobNormSq (symGrad (D.u' k) (Metric.ball 0 1 \ D.E' k) y)
    linarith
  have hupper : μ_lim (Metric.closedBall (0 : Euc N) b) ≤ ENNReal.ofReal (ext.C_gm12 * unitBallVol N * b' ^ N) := by
    have hcov : Metric.closedBall (0 : Euc N) b ⊆ (Metric.ball (0 : Euc N) b' \ D.P0) ∪ (Metric.ball (0 : Euc N) (1 / 2) ∩ D.P0) := by
      intro x hx
      have hxb' : x ∈ Metric.ball (0 : Euc N) b' := Metric.closedBall_subset_ball hb'_gt hx
      by_cases hxP : x ∈ D.P0
      · exact Or.inr ⟨Metric.ball_subset_ball hb'_le hxb', hxP⟩
      · exact Or.inl ⟨hxb', hxP⟩
    have h1 : μ_lim (Metric.closedBall (0 : Euc N) b) ≤ μ_lim (Metric.ball (0 : Euc N) b' \ D.P0) + 0 := by
      rw [← h2b]; exact le_trans (measure_mono hcov) (measure_union_le _ _)
    rw [add_zero] at h1
    refine le_trans h1 (le_trans h2a (ENNReal.ofReal_le_ofReal ?_))
    have h2 : ext.C_gm12 * unitBallVol N * b' ^ N * (∫ x in Metric.ball (0 : Euc N) 1 \ D.P0,
        frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤ ext.C_gm12 * unitBallVol N * b' ^ N := by
      have hnn : 0 ≤ ext.C_gm12 * unitBallVol N * b' ^ N := by
        have := ext.hC_gm12; have := unitBallVol_pos N; positivity
      change (∫ x in Metric.ball 0 1 \ D.P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ D.P0) x)) ≤ 1 at hu_lim_le1
      nlinarith
    exact le_trans hgm12 h2
  have hcontra_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans hlower hupper)
  have hωN_pos : 0 < unitBallVol N := unitBallVol_pos N
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by have := ext.hC_gm12; positivity)] at hcontra_real
  have hC_ge : 2 * ext.C_gm12 * unitBallVol N + 1 ≤ C_el := le_max_right _ _
  have hstrict : ext.C_gm12 * unitBallVol N * b' ^ N < (2 * ext.C_gm12 * unitBallVol N + 1) * b ^ N := by
    have h1 : ext.C_gm12 * unitBallVol N * b' ^ N < ext.C_gm12 * unitBallVol N * (2 * b ^ N) :=
      mul_lt_mul_of_pos_left hb'_pow (by have := ext.hC_gm12; positivity)
    linarith [pow_pos hb_pos N]
  have h2 : (2 * ext.C_gm12 * unitBallVol N + 1) * b ^ N ≤ C_el * b ^ N :=
    mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (le_of_lt hb_pos) N)
  linarith

end Griffith325
end
