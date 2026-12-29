module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Proofs.Sec3_Equiv
public import Griffith325.Proofs.Sec6_Scaling
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal RealInnerProductSpace Classical

noncomputable section

namespace Griffith325

/-!
# Section 7: Stopping Time, Good Radii, and Competitor Transfer in `ℝ^N`

This module formalizes:
- **Lemma 7.1 (`lem:vanishing`)**: Smallness of `β_K + η_K` at all centers and scales up to `r₀ / 2`
  forces `η_K(x, r) = m_K(x, r) = 0` on `B(x₀, r₀ / 80)` (from Lemmas 6.1, 6.2, 6.3).
- **Lemma 7.2 (`lem:geom-fn`)**: Stopping time `σ` controls `β_E` and builds the `1`-Lipschitz
  geometric function `δ` with parameters `(ρ, 32 τ)` for `[LL23, Lemma 3.1]`.
- **Lemma 7.3 (`lem:good-radii`)**: Markov + Fubini + disjoint split `I = I_flat ⊔ I_sep` giving
  the linear-in-`η` wall bound `∑_{i ∈ I(ρ)} (r_i^σ)^{N-1} ≤ C₀ (β_K m_K + η_K) r₀^{N-1}`.
- **Lemma 7.4 (`lem:comp-transfer`)**: Sphere-gluing competitor transfer `(u, K) ↔ (u, E)` via
  a sphere `∂B(x₀, r^*)` (`r^* ∈ (9 r₀ / 10, r₀)`) meeting `E` in an `H^{N-1}`-null set.
-/

/-- Pure real-measure pigeonhole lemma for Lemma 7.4: if a set `E` has finite `H^{N-1}`-measure
in `B(x₀, r₀)`, then there exists a radius `rStar ∈ (9 r₀ / 10, r₀)` such that
`H^{N-1}(E ∩ Metric.sphere x₀ rStar) = 0` (since the uncountably many spheres are pairwise disjoint). -/
theorem exists_null_sphere_radius {N : ℕ} {E : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hfin : hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀) < ⊤) :
    ∃ rStar ∈ Ioo (9 * r₀ / 10) r₀, hausdorffEuc (N - 1) (E ∩ Metric.sphere x₀ rStar) = 0 := by
  by_contra hno
  push Not at hno
  -- Every r ∈ Ioo (9 r₀ / 10) r₀ has μ(E ∩ sphere x₀ r) > 0, hence ≥ 1 / (n + 1) for some n : ℕ
  let μ : Measure (Euc N) := hausdorffEuc (N - 1)
  let I : Set ℝ := Ioo (9 * r₀ / 10) r₀
  let S : ℕ → Set ℝ := fun n => { r ∈ I | (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ μ (E ∩ Metric.sphere x₀ r) }
  have hcover : I ⊆ ⋃ n : ℕ, S n := by
    intro r hr
    have hpos : 0 < μ (E ∩ Metric.sphere x₀ r) := pos_iff_ne_zero.mpr (hno r hr)
    -- Choose n with 1 / (n + 1) ≤ μ (E ∩ sphere x₀ r)
    by_cases htop : μ (E ∩ Metric.sphere x₀ r) = ⊤
    · exact mem_iUnion.mpr ⟨0, hr, by rw [htop]; exact le_top⟩
    · have hreal_pos : 0 < (μ (E ∩ Metric.sphere x₀ r)).toReal := ENNReal.toReal_pos (ne_of_gt hpos) htop
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hreal_pos
      refine mem_iUnion.mpr ⟨n, hr, ?_⟩
      have h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ (E ∩ Metric.sphere x₀ r) := by
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hn)
      have heq : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), ENNReal.ofReal_one,
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rwa [heq]
  -- Since I has positive Lebesgue measure, I is uncountable!
  have hI_unc : ¬ I.Countable := by
    intro hc
    have hvol0 : volume I = 0 := hc.measure_zero volume
    have hvol_pos : (0 : ℝ≥0∞) < volume I := by
      simp only [I, Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact ne_of_gt hvol_pos hvol0
  have hex_inf : ∃ n : ℕ, (S n).Infinite := by
    by_contra hfin_all
    push Not at hfin_all
    apply hI_unc
    exact (Set.countable_iUnion fun n => (hfin_all n).countable).mono hcover
  obtain ⟨n, hSn_inf⟩ := hex_inf
  -- Pick M finite points in S n with M > (n + 1) * μ(E ∩ B(x₀, r₀)).toReal
  let M : ℕ := Nat.floor (((n : ℝ) + 1) * (μ (E ∩ Metric.ball x₀ r₀)).toReal) + 1
  obtain ⟨F, hF_sub, hF_card⟩ := hSn_inf.exists_subset_card_eq M
  -- Pairwise disjoint closed (hence Borel measurable) spheres inside B(x₀, r₀), measured by μ.restrict E!
  have hdisj : Set.Pairwise (F : Set ℝ) (fun r₁ r₂ => Disjoint (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂)) := by
    intro r₁ _ r₂ _ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact hne ((Metric.mem_sphere.mp hy1).symm.trans (Metric.mem_sphere.mp hy2))
  have hmeas_sph : ∀ r ∈ F, MeasurableSet (Metric.sphere x₀ r) := fun r _ => isClosed_sphere.measurableSet
  have hsub_ball : (⋃ r ∈ F, Metric.sphere x₀ r) ⊆ Metric.ball x₀ r₀ := by
    intro y hy
    rcases mem_iUnion₂.mp hy with ⟨r, hrF, hyr⟩
    have hrI : r ∈ I := (hF_sub hrF).1
    rw [Metric.mem_ball, Metric.mem_sphere.mp hyr]
    exact hrI.2
  have hsum_eq : (μ.restrict E) (⋃ r ∈ F, Metric.sphere x₀ r) =
      ∑ r ∈ F, (μ.restrict E) (Metric.sphere x₀ r) :=
    measure_biUnion_finset hdisj hmeas_sph
  have hsum_le : ∑ r ∈ F, (μ.restrict E) (Metric.sphere x₀ r) ≤ μ (E ∩ Metric.ball x₀ r₀) := by
    rw [← hsum_eq]
    calc (μ.restrict E) (⋃ r ∈ F, Metric.sphere x₀ r)
        ≤ (μ.restrict E) (Metric.ball x₀ r₀) := measure_mono hsub_ball
      _ = μ (Metric.ball x₀ r₀ ∩ E) := Measure.restrict_apply measurableSet_ball
      _ = μ (E ∩ Metric.ball x₀ r₀) := by rw [inter_comm]
  have hterm_ge : ∀ r ∈ F, (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ (μ.restrict E) (Metric.sphere x₀ r) := by
    intro r hrF
    rw [Measure.restrict_apply isClosed_sphere.measurableSet, inter_comm]
    exact (hF_sub hrF).2
  have hM_le : (M : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) ≤ μ (E ∩ Metric.ball x₀ r₀) := by
    calc (M : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1))
        = ∑ _r ∈ F, (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hF_card]
      _ ≤ ∑ r ∈ F, (μ.restrict E) (Metric.sphere x₀ r) := Finset.sum_le_sum hterm_ge
      _ ≤ μ (E ∩ Metric.ball x₀ r₀) := hsum_le
  -- Convert to ℝ and contradict M = ⌊(n+1) * μ(E ∩ B).toReal⌋ + 1
  have hM_real : ((M : ℝ) / ((n : ℝ) + 1)) ≤ (μ (E ∩ Metric.ball x₀ r₀)).toReal := by
    have hlhs : (M : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) =
        ENNReal.ofReal ((M : ℝ) / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        ENNReal.ofReal_natCast, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, one_div, div_eq_mul_inv]
    rw [hlhs] at hM_le
    have hto := ENNReal.toReal_mono (ne_of_lt hfin) hM_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hM_gt : ((n : ℝ) + 1) * (μ (E ∩ Metric.ball x₀ r₀)).toReal < (M : ℝ) := by
    dsimp only [M]
    push_cast
    exact Nat.lt_floor_add_one _
  have hle_mul : (M : ℝ) ≤ ((n : ℝ) + 1) * (μ (E ∩ Metric.ball x₀ r₀)).toReal := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hM_real
    linarith
  linarith

/-- **Lemma 7.3 Core (`lem:good-radii` — Linear-in-`η` Wall Sum via `I_flat ⊔ I_sep`)**:
For any finite family of pairwise disjoint stopping balls `B_i^σ = B(x_i, r_i)` (`i ∈ I = I_flat ∪ I_sep`)
satisfying:
- on `I_flat`: `r_i ≤ 2 M τ⁻¹ β r₀` and `∑_{i ∈ I_flat} r_i^{N-1} ≤ C_Ahlf m r₀^{N-1}`;
- on `I_sep`: `r_i ≤ r₀` and `∑_{i ∈ I_sep} r_i^{N-1} ≤ M^{N-1} τ₁⁻¹ η r₀^{N-1}`,
the radial integral of `g(t) := ∑_{i : |‖x_i - x₀‖ - t| ≤ 10 r_i} r_i^{N-1}` over `[r₀ / 2, 3 r₀ / 4]`
is bounded by `20 * (2 M τ⁻¹ C_Ahlf β m + M^{N-1} τ₁⁻¹ η) * r₀^N`, so the good-radius set
`Ξ := { t ∈ [r₀/2, 3r₀/4] | g(t) ≤ (8 / r₀) * (integral bound) }` has measure at least `r₀ / 8`
(complement measure `≤ r₀ / 8`) and avoids any `η^{1/(N-1)} m` cross term! -/
theorem lemma_7_3_wall_sum_algebra {N : ℕ} (hN : 2 ≤ N)
    {ι : Type*} [DecidableEq ι] (I_flat I_sep : Finset ι)
    (r : ι → ℝ) (hr_nn : ∀ i, 0 ≤ r i)
    {M τ τ₁ C_Ahlf β m η r₀ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (_hτ₁ : 0 < τ₁) (_hC : 0 < C_Ahlf)
    (hβ : 0 ≤ β) (_hm : 0 ≤ m) (_hη : 0 ≤ η) (hr₀ : 0 < r₀)
    (hflat_rad : ∀ i ∈ I_flat, r i ≤ 2 * M * τ⁻¹ * β * r₀)
    (hflat_sum : ∑ i ∈ I_flat, r i ^ (N - 1) ≤ C_Ahlf * m * r₀ ^ (N - 1))
    (hsep_rad : ∀ i ∈ I_sep, r i ≤ r₀)
    (hsep_sum : ∑ i ∈ I_sep, r i ^ (N - 1) ≤ M ^ (N - 1) * τ₁⁻¹ * η * r₀ ^ (N - 1)) :
    20 * (∑ i ∈ I_flat, r i ^ N) + 20 * (∑ i ∈ I_sep, r i ^ N) ≤
      20 * (2 * M * τ⁻¹ * C_Ahlf * (β * m) + M ^ (N - 1) * τ₁⁻¹ * η) * r₀ ^ N := by
  have hpow : ∀ x : ℝ, x ^ N = x * x ^ (N - 1) := fun x => by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have h1 : ∑ i ∈ I_flat, r i ^ N ≤ (2 * M * τ⁻¹ * β * r₀) * (C_Ahlf * m * r₀ ^ (N - 1)) := by
    calc ∑ i ∈ I_flat, r i ^ N
        = ∑ i ∈ I_flat, r i * r i ^ (N - 1) := Finset.sum_congr rfl fun i _ => hpow (r i)
      _ ≤ ∑ i ∈ I_flat, (2 * M * τ⁻¹ * β * r₀) * r i ^ (N - 1) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hflat_rad i hi) (pow_nonneg (hr_nn i) _)
      _ = (2 * M * τ⁻¹ * β * r₀) * ∑ i ∈ I_flat, r i ^ (N - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * M * τ⁻¹ * β * r₀) * (C_Ahlf * m * r₀ ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hflat_sum (by positivity)
  have h2 : ∑ i ∈ I_sep, r i ^ N ≤ r₀ * (M ^ (N - 1) * τ₁⁻¹ * η * r₀ ^ (N - 1)) := by
    calc ∑ i ∈ I_sep, r i ^ N
        = ∑ i ∈ I_sep, r i * r i ^ (N - 1) := Finset.sum_congr rfl fun i _ => hpow (r i)
      _ ≤ ∑ i ∈ I_sep, r₀ * r i ^ (N - 1) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hsep_rad i hi) (pow_nonneg (hr_nn i) _)
      _ = r₀ * ∑ i ∈ I_sep, r i ^ (N - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ r₀ * (M ^ (N - 1) * τ₁⁻¹ * η * r₀ ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hsep_sum (le_of_lt hr₀)
  have hr₀N : r₀ * r₀ ^ (N - 1) = r₀ ^ N := (hpow r₀).symm
  have h1' : ∑ i ∈ I_flat, r i ^ N ≤ (2 * M * τ⁻¹ * C_Ahlf * (β * m)) * r₀ ^ N := by
    calc ∑ i ∈ I_flat, r i ^ N
        ≤ (2 * M * τ⁻¹ * β * r₀) * (C_Ahlf * m * r₀ ^ (N - 1)) := h1
      _ = (2 * M * τ⁻¹ * C_Ahlf * (β * m)) * (r₀ * r₀ ^ (N - 1)) := by ring
      _ = (2 * M * τ⁻¹ * C_Ahlf * (β * m)) * r₀ ^ N := by rw [hr₀N]
  have h2' : ∑ i ∈ I_sep, r i ^ N ≤ (M ^ (N - 1) * τ₁⁻¹ * η) * r₀ ^ N := by
    calc ∑ i ∈ I_sep, r i ^ N
        ≤ r₀ * (M ^ (N - 1) * τ₁⁻¹ * η * r₀ ^ (N - 1)) := h2
      _ = (M ^ (N - 1) * τ₁⁻¹ * η) * (r₀ * r₀ ^ (N - 1)) := by ring
      _ = (M ^ (N - 1) * τ₁⁻¹ * η) * r₀ ^ N := by rw [hr₀N]
  linarith

/-- Universal flat-obstacle lower density constant `c_{ext, N} > 0` from Theorem 3.1(2). -/
noncomputable def cExtN {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : ℝ :=
  Classical.choose (theorem_3_1_part2_lower_dens hN ext)

theorem cExtN_pos {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : 0 < cExtN hN ext :=
  (Classical.choose_spec (theorem_3_1_part2_lower_dens hN ext)).1

/-- Stopping-time constants `(7.1)–(7.2)` of Section 7. -/
noncomputable def stopTau {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : ℝ :=
  min (ext.eps_star / 8) ((10 : ℝ) ^ (-10 : ℤ))

noncomputable def stopA0 {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : ℝ :=
  (64 * ext.C_star) ^ 2

noncomputable def stopU : ℝ := 100000

noncomputable def stopM {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : ℝ :=
  stopU * stopA0 hN ext

noncomputable def stopTau1 {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : ℝ :=
  min (cExtN hN ext / (2 : ℝ) ^ N) (unitBallVol (N - 1)) * (stopTau hN ext) ^ (N - 1)

noncomputable def barEpsFlat {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : ℝ :=
  min (stopTau hN ext / (400 * stopM hN ext))
      (stopTau1 hN ext * (200 * stopM hN ext) ^ (1 - (N : ℤ)))

theorem stopTau_pos {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : 0 < stopTau hN ext := by
  unfold stopTau
  exact lt_min (by linarith [ext.heps_star.1]) (by positivity)

theorem stopM_pos {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : 0 < stopM hN ext := by
  unfold stopM stopU stopA0
  have : 0 < ext.C_star := by linarith [ext.hC_star]
  positivity

theorem stopTau1_pos {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : 0 < stopTau1 hN ext := by
  unfold stopTau1
  have hc := cExtN_pos hN ext
  have hω : 0 < unitBallVol (N - 1) := by
    unfold unitBallVol
    split_ifs
    · norm_num
    · exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
        (ne_of_lt measure_ball_lt_top)
  have hτ := stopTau_pos hN ext
  exact mul_pos (lt_min (by positivity) hω) (pow_pos hτ _)

theorem barEpsFlat_pos {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) : 0 < barEpsFlat hN ext := by
  unfold barEpsFlat
  have hτ := stopTau_pos hN ext
  have hM := stopM_pos hN ext
  have hτ1 := stopTau1_pos hN ext
  refine lt_min (by positivity) (mul_pos hτ1 (zpow_pos (by positivity) _))

/-- **Lemma 7.1 (`lem:vanishing`)**: Uniform smallness of `β_K + η_K` at all centers and scales
up to `r₀ / 2` forces `K` to separate every sub-ball `B(x, r)` (`x ∈ K ∩ B(x₀, r₀/80)`,
`0 < r ≤ r₀/80`), hence `η_K(x, r) = 0` and `m_K(x, r) = 0`. -/
theorem lemma_7_1_vanishing {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ eps_van : ℝ, 0 < eps_van ∧ eps_van ≤ min (1 / 100) (stopTau hN ext) ∧
      ∀ (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ),
        0 < r₀ → IsRelClosedIn K (Metric.ball x₀ r₀) → IsCoral K → x₀ ∈ K →
        hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤ →
        (∀ x ∈ K ∩ Metric.ball x₀ (r₀ / 2), ∀ r : ℝ, 0 < r → r ≤ r₀ / 2 →
          betaK K x r + etaK K x r ≤ eps_van) →
        ∀ x ∈ K ∩ Metric.ball x₀ (r₀ / 80), ∀ r : ℝ, 0 < r → r ≤ r₀ / 80 →
          Separates K x r ∧ etaK K x r = 0 ∧
          ∀ E : Set (Euc N), IsMinSepExt K E x r →
            badMass K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x r = 0 := by
  obtain ⟨eps_Reif, hepsR_pos, hepsR_lt, hreif⟩ := lemma_6_1_reif_sep hN ext
  have hτ_pos : 0 < stopTau hN ext := stopTau_pos hN ext
  have hω_pos : 0 < unitBallVol (N - 1) := by
    unfold unitBallVol
    split_ifs
    · norm_num
    · exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
        (ne_of_lt measure_ball_lt_top)
  let eps_van : ℝ := min (min (1 / 100) (stopTau hN ext))
    (min (eps_Reif / 4) (unitBallVol (N - 1) * (eps_Reif / 4) ^ (N - 1)))
  have heps_pos : 0 < eps_van :=
    lt_min (lt_min (by norm_num) hτ_pos) (lt_min (by positivity) (by positivity))
  refine ⟨eps_van, heps_pos, min_le_left _ _, fun K x₀ r₀ hr₀ hK_cl hK_coral hx₀ hK_fin hsmall => ?_⟩
  have hsub_cl : ∀ y r, Metric.ball y r ⊆ Metric.ball x₀ r₀ →
      IsRelClosedIn (K ∩ Metric.ball y r) (Metric.ball y r) := by
    intro y r hsub
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    refine ⟨inter_subset_right, F, hF_cl, ?_⟩
    rw [hKF, inter_assoc, inter_eq_right.mpr hsub]
  have hK_coral_inter : ∀ y r, IsCoral (K ∩ Metric.ball y r) := by
    intro y r z ⟨hzK, hzB⟩ s hs
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
    let t := min s δ
    have ht_pos : 0 < t := lt_min hs hδ_pos
    have hsub_inter : K ∩ Metric.ball z t ⊆ (K ∩ Metric.ball y r) ∩ Metric.ball z s := by
      intro w ⟨hwK, hwB⟩
      exact ⟨⟨hwK, hδ_sub (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩,
        Metric.ball_subset_ball (min_le_left _ _) hwB⟩
    exact lt_of_lt_of_le (hK_coral z hzK t ht_pos) (measure_mono hsub_inter)
  -- Helper: betaBil K y r ≤ eps_Reif for every y ∈ K ∩ B(x₀, r₀/2) and 0 < r ≤ r₀/2
  have hbil_all : ∀ y ∈ K ∩ Metric.ball x₀ (r₀ / 2), ∀ r : ℝ, 0 < r → r ≤ r₀ / 2 →
      betaBil K y r ≤ eps_Reif := by
    intro y ⟨hyK, hyB⟩ r hr hr_le
    have hball_sub : Metric.ball y r ⊆ Metric.ball x₀ r₀ := by
      intro z hz
      rw [Metric.mem_ball] at hz hyB ⊢
      linarith [dist_triangle z y x₀]
    have hsum := hsmall y ⟨hyK, hyB⟩ r hr hr_le
    have hβ_nn : 0 ≤ betaK K y r := betaK_nonneg hN hr hyK
    have hη_nn : 0 ≤ etaK K y r := etaK_nonneg hr
    have hβ_le : betaK K y r ≤ eps_van := by linarith
    have hη_le : etaK K y r ≤ eps_van := by linarith
    have hβ_half : betaK (K ∩ Metric.ball y r) y r ≤ 1 / 2 := by
      have hdir : ∀ ν, betaKDir (K ∩ Metric.ball y r) y r ν = betaKDir K y r ν := fun ν => by
        unfold betaKDir; rw [inter_assoc, inter_self]
      have hbeta : betaK (K ∩ Metric.ball y r) y r = betaK K y r := by
        unfold betaK; congr 1; ext v; simp only [mem_image]
        constructor <;> (rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, by rw [hdir]⟩)
      rw [hbeta]
      have : eps_van ≤ 1 / 100 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hfin_y : hausdorffEuc (N - 1) ((K ∩ Metric.ball y r) ∩ Metric.ball y r) < ⊤ := by
      have hsub_K : (K ∩ Metric.ball y r) ∩ Metric.ball y r ⊆ K ∩ Metric.ball x₀ r₀ := fun z hz =>
        ⟨hz.1.1, hball_sub hz.2⟩
      exact lt_of_le_of_lt (measure_mono hsub_K) hK_fin
    obtain ⟨⟨νstar, Ωstar, _, _, _, _, hE_mem, _, hE_min, _⟩, _⟩ :=
      theorem_3_1_part3_equiv hN ext hr (hsub_cl y r hball_sub) (hK_coral_inter y r)
        ⟨hyK, Metric.mem_ball_self hr⟩ hβ_half hfin_y
    set E := ((K ∩ Metric.ball y r) ∩ Metric.ball y r) ∪ (sptPerimeter Ωstar (Metric.ball y r) \ (K ∩ Metric.ball y r))
    have hE_sub : E ⊆ Metric.ball y r := hE_mem.1.1
    have hK_sub_E : K ∩ Metric.ball y r ⊆ E := fun z hz => hE_mem.2.2.1 ⟨hz, hz.2⟩
    have hE_sep : Separates E y r := ⟨νstar, hE_mem.2.2.2.2.1⟩
    have hE_fin : hausdorffEuc (N - 1) (E \ (K ∩ Metric.ball y r)) < ⊤ := hE_mem.2.2.2.2.2
    have hbil_E := lemma_6_3_bilat hN ext hr hK_sub_E hE_sub ⟨hyK, Metric.mem_ball_self hr⟩ hE_sep hE_fin
    -- betaBil K y r ≤ betaBil (K ∩ ball y r) y r (since infDist z K ≤ infDist z (K ∩ ball y r))
    have hbil_mono : betaBil K y r ≤ betaBil (K ∩ Metric.ball y r) y r := by
      unfold betaBil
      refine le_csInf ⟨betaBilDir (K ∩ Metric.ball y r) y r νstar, νstar, hE_mem.2.2.2.2.1.1.1, rfl⟩ ?_
      rintro _ ⟨ν, hν, rfl⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν, hν, rfl⟩) ?_
      · rintro _ ⟨u, _, rfl⟩
        unfold betaBilDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) (le_trans ?_ (le_max_left _ _))
        have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - y) u|) '' (K ∩ Metric.ball y r)) := by
          refine ⟨r * ‖u‖, ?_⟩
          rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
        exact le_trans (abs_nonneg (inner ℝ (y - y) u)) (le_csSup hbdd ⟨y, ⟨hyK, Metric.mem_ball_self hr⟩, rfl⟩)
      · unfold betaBilDir
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hr))
        rw [inter_assoc, inter_self]
        refine max_le_max_left _ ?_
        have hbdd2 : BddAbove ((fun z : Euc N => Metric.infDist z (K ∩ Metric.ball y r)) ''
            (hyperplane y ν ∩ Metric.ball y r)) := by
          refine ⟨r, ?_⟩
          rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
          exact le_trans (Metric.infDist_le_dist_of_mem (x := z) ⟨hyK, Metric.mem_ball_self hr⟩)
            (le_of_lt (by simpa [Metric.mem_ball] using hz))
        refine csSup_le ⟨Metric.infDist y K, y, ⟨by simp [hyperplane], Metric.mem_ball_self hr⟩, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact le_trans (Metric.infDist_le_infDist_of_subset inter_subset_left ⟨y, ⟨hyK, Metric.mem_ball_self hr⟩⟩)
          (le_csSup hbdd2 ⟨z, hz, rfl⟩)
    -- betaK E y r ≤ betaK K y r (from slab bound of E ∈ CsepWith)
    have hβE_le : betaK E y r ≤ betaK K y r := by
      have hdirK : ∀ u, betaKDir (K ∩ Metric.ball y r) y r u = betaKDir K y r u := fun u => by
        unfold betaKDir; rw [inter_assoc, inter_self]
      have hbetaK_eq : betaK (K ∩ Metric.ball y r) y r = betaK K y r := by
        unfold betaK; congr 1; ext v; simp only [mem_image]
        constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdirK]⟩)
      have hle_dir : betaK E y r ≤ betaKDir E y r νstar := by
        unfold betaK
        refine csInf_le ⟨0, ?_⟩ ⟨νstar, hE_mem.2.2.2.2.1.1.1, rfl⟩
        rintro _ ⟨u, _, rfl⟩
        unfold betaKDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) ?_
        have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - y) u|) '' (E ∩ Metric.ball y r)) := by
          refine ⟨r * ‖u‖, ?_⟩
          rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
        exact le_trans (abs_nonneg (inner ℝ (y - y) u))
          (le_csSup hbdd ⟨y, ⟨hK_sub_E ⟨hyK, Metric.mem_ball_self hr⟩, Metric.mem_ball_self hr⟩, rfl⟩)
      have hdir_le : betaKDir E y r νstar ≤ betaK (K ∩ Metric.ball y r) y r := by
        unfold betaKDir
        rw [inv_mul_le_iff₀ hr]
        refine csSup_le ⟨|inner ℝ (y - y) νstar|, y, ⟨hK_sub_E ⟨hyK, Metric.mem_ball_self hr⟩, Metric.mem_ball_self hr⟩, rfl⟩ ?_
        rintro _ ⟨z, ⟨hzE, _⟩, rfl⟩
        linarith [hE_mem.2.2.2.1 z hzE]
      linarith [hle_dir, hdir_le, hbetaK_eq]
    -- etaK (K ∩ ball y r) y r = etaK K y r
    have hCsep_eq : Csep (K ∩ Metric.ball y r) y r = Csep K y r := by
      have hdirK : ∀ u, betaKDir (K ∩ Metric.ball y r) y r u = betaKDir K y r u := fun u => by
        unfold betaKDir; rw [inter_assoc, inter_self]
      have hbetaK_eq : betaK (K ∩ Metric.ball y r) y r = betaK K y r := by
        unfold betaK; congr 1; ext v; simp only [mem_image]
        constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdirK]⟩)
      ext F
      simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hdirK, hbetaK_eq, inter_assoc, inter_self]
      constructor <;> rintro ⟨ν, hν, h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨ν, hν, h1, h2, h3, h4, h5, ?_⟩
      · have heq : F \ K = F \ (K ∩ Metric.ball y r) := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
        rwa [heq]
      · have heq : F \ (K ∩ Metric.ball y r) = F \ K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
        rwa [heq]
    have heta_eq : r ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (E \ (K ∩ Metric.ball y r))).toReal =
        etaK K y r := by
      rw [hE_min.2]
      unfold etaK
      rw [hCsep_eq]
      congr 1; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨F, hF, rfl⟩; refine ⟨F, hF, ?_⟩)
      · rcases hF with ⟨_, _, h1, _⟩
        have heq : F \ (K ∩ Metric.ball y r) = F \ K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
        rw [heq]
      · rcases hF with ⟨_, _, h1, _⟩
        have heq : F \ (K ∩ Metric.ball y r) = F \ K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
        rw [heq]
    have hterm1 : betaK E y r ≤ eps_Reif / 4 :=
      le_trans hβE_le (le_trans hβ_le (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hterm2 : (((unitBallVol (N - 1))⁻¹ * r ^ (1 - (N : ℤ)) *
        (hausdorffEuc (N - 1) (E \ (K ∩ Metric.ball y r))).toReal) ^ ((1 : ℝ) / ((N : ℝ) - 1))) ≤
        eps_Reif / 4 := by
      rw [mul_assoc, heta_eq]
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hη_bound : (unitBallVol (N - 1))⁻¹ * etaK K y r ≤ (eps_Reif / 4) ^ (N - 1) := by
        have h1 : etaK K y r ≤ unitBallVol (N - 1) * (eps_Reif / 4) ^ (N - 1) :=
          le_trans hη_le (le_trans (min_le_right _ _) (min_le_right _ _))
        calc (unitBallVol (N - 1))⁻¹ * etaK K y r
            ≤ (unitBallVol (N - 1))⁻¹ * (unitBallVol (N - 1) * (eps_Reif / 4) ^ (N - 1)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hω_pos))
          _ = (eps_Reif / 4) ^ (N - 1) := inv_mul_cancel_left₀ (ne_of_gt hω_pos) _
      have hpow := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr (le_of_lt hω_pos)) hη_nn)
        hη_bound (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1))
      rw [← Real.rpow_natCast, hN1_eq, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (ne_of_gt hN1_pos), Real.rpow_one] at hpow
      exact hpow
    have hmax_le : max (betaK E y r)
        (((unitBallVol (N - 1))⁻¹ * r ^ (1 - (N : ℤ)) *
          (hausdorffEuc (N - 1) (E \ (K ∩ Metric.ball y r))).toReal) ^ ((1 : ℝ) / ((N : ℝ) - 1))) ≤
        eps_Reif / 4 := max_le hterm1 hterm2
    linarith [hbil_mono, hbil_E]
  -- Step 2: Lemma 6.1 gives Separates K x₀ (r₀ / 40)
  have hsep40 : Separates K x₀ (r₀ / 40) :=
    hreif K x₀ r₀ hr₀ hK_cl hx₀ hbil_all
      (exists_optimal_normal_betaBil hN K x₀ (r₀ / 2) (by positivity) hx₀)
  -- Step 3: Lemma 6.2 gives Separates K x r on every x ∈ K ∩ B(x₀, r₀/80), 0 < r ≤ r₀/80
  intro x ⟨hxK, hxB⟩ r hr hr_le
  have hβ40 : betaK K x₀ (r₀ / 40) ≤ 1 / 100 := by
    have hsum := hsmall x₀ ⟨hx₀, Metric.mem_ball_self (by positivity)⟩ (r₀ / 40) (by positivity) (by linarith)
    have hη_nn := etaK_nonneg (K := K) (x₀ := x₀) (r₀ := r₀ / 40) (by positivity)
    have : eps_van ≤ 1 / 100 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hcl40 : IsRelClosedIn (K ∩ Metric.ball x₀ (r₀ / 40)) (Metric.ball x₀ (r₀ / 40)) :=
    hsub_cl x₀ (r₀ / 40) (Metric.ball_subset_ball (by linarith))
  have hsep_inter : ∀ (S : Set (Euc N)) (y : Euc N) (t : ℝ),
      Separates S y t ↔ Separates (S ∩ Metric.ball y t) y t := fun S y t => by
    have hdir : ∀ u, betaKDir (S ∩ Metric.ball y t) y t u = betaKDir S y t u := fun u => by
      unfold betaKDir; rw [inter_assoc, inter_self]
    have hbeta : betaK (S ∩ Metric.ball y t) y t = betaK S y t := by
      unfold betaK; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
    have hsdiff : Metric.ball y t \ (S ∩ Metric.ball y t) = Metric.ball y t \ S := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    unfold Separates SeparatesWith IsOptimalNormal
    constructor <;> (rintro ⟨u, ⟨h1, h2⟩, h3, h4⟩; refine ⟨u, ⟨h1, ?_⟩, ?_, ?_⟩)
    · rw [hdir, hbeta]; exact h2
    · rw [hbeta]; exact h3
    · rw [hbeta, hsdiff]; exact h4
    · rw [← hdir, ← hbeta]; exact h2
    · rw [← hbeta]; exact h3
    · rw [← hbeta, ← hsdiff]; exact h4
  have hβ40_inter : betaK (K ∩ Metric.ball x₀ (r₀ / 40)) x₀ (r₀ / 40) ≤ 1 / 100 := by
    have hdir : ∀ u, betaKDir (K ∩ Metric.ball x₀ (r₀ / 40)) x₀ (r₀ / 40) u = betaKDir K x₀ (r₀ / 40) u := fun u => by
      unfold betaKDir; rw [inter_assoc, inter_self]
    have hbeta : betaK (K ∩ Metric.ball x₀ (r₀ / 40)) x₀ (r₀ / 40) = betaK K x₀ (r₀ / 40) := by
      unfold betaK; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
    rwa [hbeta]
  have hsub80 : Metric.ball x (r₀ / 80) ⊆ Metric.ball x₀ (r₀ / 40) := by
    intro z hz; rw [Metric.mem_ball] at hz hxB ⊢; linarith [dist_triangle z x x₀]
  have hsep_xr : Separates K x r := by
    have h1 := lemma_6_2_sep_small hN ext (by positivity : 0 < r₀ / 40) hcl40
      ⟨hx₀, Metric.mem_ball_self (by positivity)⟩ ((hsep_inter K x₀ (r₀ / 40)).mp hsep40) hβ40_inter
      ⟨⟨hxK, Metric.ball_subset_ball (by linarith) hxB⟩, Metric.ball_subset_ball (by linarith) hxB⟩
      (by linarith : (r₀ / 40) / 10 ≤ r₀ / 80) hsub80 hr hr_le (fun t ht_ge ht_le => by
        have hbt : Metric.ball x t ⊆ Metric.ball x₀ (r₀ / 40) := (Metric.ball_subset_ball ht_le).trans hsub80
        have hdir : ∀ u, betaKDir (K ∩ Metric.ball x₀ (r₀ / 40)) x t u = betaKDir K x t u := fun u => by
          unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hbt]
        have hbeta : betaK (K ∩ Metric.ball x₀ (r₀ / 40)) x t = betaK K x t := by
          unfold betaK; congr 1; ext v; simp only [mem_image]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
        rw [hbeta]
        have hsum := hsmall x ⟨hxK, Metric.ball_subset_ball (by linarith) hxB⟩ t (lt_of_lt_of_le hr ht_ge) (by linarith)
        have hη_nn := etaK_nonneg (K := K) (x₀ := x) (r₀ := t) (lt_of_lt_of_le hr ht_ge)
        have : eps_van ≤ 1 / 100 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith)
    have h1' := (hsep_inter (K ∩ Metric.ball x₀ (r₀ / 40)) x r).mp h1
    rw [inter_assoc, inter_eq_right.mpr ((Metric.ball_subset_ball hr_le).trans hsub80)] at h1'
    exact (hsep_inter K x r).mpr h1'
  -- Step 4: K ∩ B(x, r) ∈ Csep K x r with excess area 0, hence etaK K x r = 0!
  have heta0 : etaK K x r = 0 := by
    obtain ⟨ν, hν_sep⟩ := hsep_xr
    have hball_sub : Metric.ball x r ⊆ Metric.ball x₀ r₀ :=
      ((Metric.ball_subset_ball hr_le).trans hsub80).trans (Metric.ball_subset_ball (by linarith))
    have hK_mem_Csep : K ∩ Metric.ball x r ∈ Csep K x r := by
      refine ⟨ν, hν_sep.1, hsub_cl x r hball_sub, hK_coral_inter x r, subset_rfl, ?_, ?_, ?_⟩
      · intro z ⟨hzK, hzB⟩
        rw [← hν_sep.1.2]; unfold betaKDir
        rw [mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), mul_one]
        have hbdd : BddAbove ((fun w : Euc N => |inner ℝ (w - x) ν|) '' (K ∩ Metric.ball x r)) := by
          refine ⟨r * ‖ν‖, ?_⟩
          rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)) (norm_nonneg ν))
        exact le_csSup hbdd ⟨z, ⟨hzK, hzB⟩, rfl⟩
      · have hdir : ∀ u, betaKDir (K ∩ Metric.ball x r) x r u = betaKDir K x r u := fun u => by
          unfold betaKDir; rw [inter_assoc, inter_self]
        have hbeta : betaK (K ∩ Metric.ball x r) x r = betaK K x r := by
          unfold betaK; congr 1; ext v; simp only [mem_image]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
        have hsdiff : Metric.ball x r \ (K ∩ Metric.ball x r) = Metric.ball x r \ K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
        exact ⟨⟨hν_sep.1.1, by rw [hdir, hbeta]; exact hν_sep.1.2⟩, by rw [hbeta]; exact hν_sep.2.1,
          by rw [hbeta, hsdiff]; exact hν_sep.2.2⟩
      · have hemp : (K ∩ Metric.ball x r) \ K = ∅ := by ext z; simp [Set.mem_sdiff]; tauto
        rw [hemp, measure_empty]; exact ENNReal.zero_lt_top
    have hle0 : etaK K x r ≤ 0 := by
      unfold etaK
      have h0 : sInf ((fun E : Set (Euc N) => (hausdorffEuc (N - 1) (E \ K)).toReal) '' Csep K x r) ≤ 0 := by
        refine le_trans (csInf_le ⟨0, by rintro _ ⟨E, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
          ⟨K ∩ Metric.ball x r, hK_mem_Csep, rfl⟩) ?_
        have hemp : (K ∩ Metric.ball x r) \ K = ∅ := by ext z; simp [Set.mem_sdiff]; tauto
        dsimp only
        rw [hemp, measure_empty, ENNReal.toReal_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (zpow_nonneg (le_of_lt hr) _) h0
    exact le_antisymm hle0 (etaK_nonneg hr)
  -- Step 5: Every minimal separating extension E of K in B(x, r) has badMass = 0!
  refine ⟨hsep_xr, heta0, fun E hE => ?_⟩
  have hEK0 : (hausdorffEuc (N - 1) (E \ K)).toReal = 0 := by
    have h1 := hE.2
    rw [heta0] at h1
    rcases mul_eq_zero.mp h1 with hpow0 | hmeas0
    · exact absurd hpow0 (ne_of_gt (zpow_pos hr _))
    · exact hmeas0
  have hEK_fin : hausdorffEuc (N - 1) (E \ K) < ⊤ := by
    rcases hE.1 with ⟨_, _, _, _, _, _, _, hfin⟩; exact hfin
  have hEK_zero : hausdorffEuc (N - 1) (E \ K) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hEK0 |>.resolve_right (ne_of_lt hEK_fin)
  have hreg_empty : badRegion K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x r = ∅ := by
    ext z
    simp only [badRegion, mem_inter_iff, mem_iUnion, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ y ⟨hyK, hyB⟩ hσ_pos _
    -- Show stoppingRadius K E τ τ₁ r y ≤ 0, contradicting 0 < stoppingRadius!
    have hσ_le0 : stoppingRadius K E (stopTau hN ext) (stopTau1 hN ext) r y ≤ 0 := by
      unfold stoppingRadius
      have hbdd : BddBelow ({ s : ℝ | 0 < s ∧ s ≤ r / 10 ∧
          ∀ t : ℝ, s ≤ t → t ≤ r / 10 → IsGoodBall K E (stopTau hN ext) (stopTau1 hN ext) y t } ∪ {r / 10}) :=
        ⟨0, by rintro s (⟨hs, _⟩ | rfl); exact le_of_lt hs; positivity⟩
      by_contra hgt
      push Not at hgt
      let s := min (stoppingRadius K E (stopTau hN ext) (stopTau1 hN ext) r y / 2) (r / 10)
      have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
      have hs_mem : s ∈ { s : ℝ | 0 < s ∧ s ≤ r / 10 ∧
          ∀ t : ℝ, s ≤ t → t ≤ r / 10 → IsGoodBall K E (stopTau hN ext) (stopTau1 hN ext) y t } ∪ {r / 10} := by
        left
        refine ⟨hs_pos, min_le_right _ _, fun t ht_ge ht_le => ?_⟩
        have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht_ge
        have hy_big : y ∈ K ∩ Metric.ball x₀ (r₀ / 2) := by
          refine ⟨hyK, ?_⟩
          rw [Metric.mem_ball] at hyB hxB ⊢
          linarith [dist_triangle y x x₀]
        have hsum := hsmall y hy_big t ht_pos (by linarith)
        have hη_nn := etaK_nonneg (K := K) (x₀ := y) (r₀ := t) ht_pos
        have hβ_le_τ : betaK K y t ≤ stopTau hN ext :=
          le_trans (by linarith) (le_trans (min_le_left _ _) (min_le_right _ _))
        have hsub_EK : (E ∩ Metric.ball y t) \ K ⊆ E \ K := Set.sdiff_subset_sdiff_left inter_subset_left
        have hmeas0 : hausdorffEuc (N - 1) ((E ∩ Metric.ball y t) \ K) = 0 :=
          measure_mono_null hsub_EK hEK_zero
        refine ⟨hβ_le_τ, ?_⟩
        rw [hmeas0, ENNReal.toReal_zero, mul_zero]
        exact le_of_lt (stopTau1_pos hN ext)
      have hle := csInf_le hbdd hs_mem
      have hs_lt : s < stoppingRadius K E (stopTau hN ext) (stopTau1 hN ext) r y :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      unfold stoppingRadius at hs_lt
      linarith
    linarith
  unfold badMass
  rw [hreg_empty, inter_empty, measure_empty, ENNReal.toReal_zero, mul_zero]

set_option maxHeartbeats 1200000 in
/-- **Lemma 7.2 (`lem:geom-fn`)**: Stopping time controls `β_E` and builds the `1`-Lipschitz
geometric function `δ` with parameters `(ρ, 32 τ)` on `E ∩ closedBall x₀ (3 r₀ / 4)`. -/
theorem lemma_7_2_geom_fn {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K E : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hK_cl : IsRelClosedIn K (Metric.ball x₀ r₀)) (hK_coral : IsCoral K)
    (hx₀ : x₀ ∈ K) (hK_fin : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤)
    (hflat : betaK K x₀ r₀ + etaK K x₀ r₀ ≤ barEpsFlat hN ext)
    (hE : IsMinSepExt K E x₀ r₀) :
    -- (1) Stopping-time control on β_K and β_E
    (∀ x ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10), ∀ t : ℝ,
      stoppingRadius K E (stopTau hN ext) (stopTau1 hN ext) r₀ x < t → t ≤ r₀ / 10 →
      betaK K x t ≤ stopTau hN ext ∧ betaK E x t ≤ 4 * stopTau hN ext) ∧
    -- (2) Existence of the Vitali stopping balls and 1-Lipschitz geometric function δ
    ∃ (ι : Type) (_ : Countable ι) (xB : ι → Euc N) (rB : ι → ℝ)
      (I_flat I_sep : Set ι) (δ : Euc N → ℝ),
      (∀ i, xB i ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10) ∧
        rB i = stopM hN ext * stoppingRadius K E (stopTau hN ext) (stopTau1 hN ext) r₀ (xB i) ∧
        0 < rB i ∧ rB i ≤ r₀ / 200) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (xB i) (rB i)) (Metric.ball (xB j) (rB j))) ∧
      (⋃ i, Metric.ball (xB i) (rB i)) ⊆
        badRegion K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ ∧
      badRegion K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ ⊆
        ⋃ i, Metric.ball (xB i) (4 * rB i) ∧
      Disjoint I_flat I_sep ∧ I_flat ∪ I_sep = Set.univ ∧
      (∀ i ∈ I_flat, stopTau hN ext ≤
        betaK K (xB i) (stoppingRadius K E (stopTau hN ext) (stopTau1 hN ext) r₀ (xB i))) ∧
      (∀ i ∈ I_sep,
        let σi := stoppingRadius K E (stopTau hN ext) (stopTau1 hN ext) r₀ (xB i)
        stopTau1 hN ext ≤ σi ^ (1 - (N : ℤ)) *
          (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) σi) \ K)).toReal) ∧
      (∀ i, xB i ∈ Metric.closedBall x₀ (3 * r₀ / 4) → δ (xB i) = rB i) ∧
      (∀ x, 0 ≤ δ x ∧ δ x ≤ r₀ / 4) ∧
      (∀ x, 0 < δ x → ∃ i : ι, x ∈ Metric.ball (xB i) (9 * rB i) ∧ δ x ≤ ‖x - xB i‖ + rB i) ∧
      (∀ ρ : ℝ, r₀ / 2 ≤ ρ → ρ ≤ 3 * r₀ / 4 →
        IsGeometricFunction E x₀ r₀ ρ (32 * stopTau hN ext) δ) := by
  set τ := stopTau hN ext
  set τ₁ := stopTau1 hN ext
  set M := stopM hN ext
  set c_ext := cExtN hN ext
  have hτ_pos : 0 < τ := stopTau_pos hN ext
  have hτ₁_pos : 0 < τ₁ := stopTau1_pos hN ext
  have hM_pos : 0 < M := stopM_pos hN ext
  have hc_pos : 0 < c_ext := cExtN_pos hN ext
  have hτ_le10 : τ ≤ (10 : ℝ) ^ (-10 : ℤ) := min_le_right _ _
  have hM_ge : (100000 : ℝ) ≤ M := by
    dsimp only [M, stopM, stopU, stopA0]
    have hC1 : 1 ≤ ext.C_star := ext.hC_star
    nlinarith
  have hβ_nn : 0 ≤ betaK K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hη_nn : 0 ≤ etaK K x₀ r₀ := etaK_nonneg hr₀
  have hbar_le1 : barEpsFlat hN ext ≤ τ / (400 * M) := min_le_left _ _
  have hbar_le2 : barEpsFlat hN ext ≤ τ₁ * (200 * M) ^ (1 - (N : ℤ)) := min_le_right _ _
  have hβ_le_τM : betaK K x₀ r₀ ≤ τ / (400 * M) := by linarith
  have hη_le_τ1M : etaK K x₀ r₀ ≤ τ₁ * (200 * M) ^ (1 - (N : ℤ)) := by linarith
  have hβ_half : betaK K x₀ r₀ ≤ 1 / 2 := by
    have h1 : τ / (400 * M) ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 := by
      have : 400 ≤ 400 * M := by linarith
      calc τ / (400 * M) ≤ (10 : ℝ) ^ (-10 : ℤ) / (400 * M) :=
            div_le_div_of_nonneg_right hτ_le10 (by positivity)
        _ ≤ (10 : ℝ) ^ (-10 : ℤ) / 400 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) this
    have h2 : (10 : ℝ) ^ (-10 : ℤ) / 400 ≤ 1 / 2 := by norm_num
    linarith
  obtain ⟨ν₀, hν₀, hEν₀⟩ := hE.1
  have hν₀_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere] using hν₀.1
  have hE_cl : IsRelClosedIn E (Metric.ball x₀ r₀) := hEν₀.1
  have hKE : K ∩ Metric.ball x₀ r₀ ⊆ E := hEν₀.2.2.1
  have hE_slab : ∀ y ∈ E, |inner ℝ (y - x₀) ν₀| ≤ betaK K x₀ r₀ * r₀ := hEν₀.2.2.2.1
  have hE_sep : SeparatesWith E x₀ r₀ ν₀ := hEν₀.2.2.2.2.1
  have hE_diff_fin : hausdorffEuc (N - 1) (E \ K) < ⊤ := hEν₀.2.2.2.2.2
  have hEK_eq : (hausdorffEuc (N - 1) (E \ K)).toReal = etaK K x₀ r₀ * r₀ ^ (N - 1) := by
    have h1 := hE.2
    have hpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow] at h1
    calc (hausdorffEuc (N - 1) (E \ K)).toReal
        = ((r₀ ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E \ K)).toReal) * r₀ ^ (N - 1) := by
            field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
      _ = etaK K x₀ r₀ * r₀ ^ (N - 1) := by rw [h1]
  -- Lower density of E \ K on any ball B(y, s) ⊆ B(x₀, r₀) \ K via Theorem 3.1(2)–(3)
  have hequiv := (theorem_3_1_part3_equiv hN ext hr₀ hK_cl hK_coral hx₀ hβ_half hK_fin).2 E hE ν₀ hν₀ hEν₀
  set Ωp := polarCompPos E x₀ r₀ ν₀
  have hBE_open : IsOpen (Metric.ball x₀ r₀ \ E) := by
    obtain ⟨_, FE, hFE, hEF⟩ := hE_cl
    have heq : Metric.ball x₀ r₀ \ E = Metric.ball x₀ r₀ \ FE := by
      ext y; simp only [Set.mem_sdiff, hEF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hFE
  have hΩp_open : IsOpen Ωp := hBE_open.connectedComponentIn
  have hred_sub_E : reducedBoundary Ωp ∩ Metric.ball x₀ r₀ ⊆ E := by
    intro z ⟨hzR, hzB⟩
    have hzEss := reducedBoundary_subset_essentialBoundary hzR
    by_contra hznotE
    by_cases hzΩ : z ∈ Ωp
    · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩp_open z hzΩ
      apply hzEss.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      have hnull : Ωpᶜ ∩ Metric.ball z s = ∅ := by
        ext w; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        intro hnot hw; exact hnot (hBδ (Metric.ball_subset_ball (le_of_lt hs.2) hw))
      simp [hnull]
    · let C := connectedComponentIn (Metric.ball x₀ r₀ \ E) z
      have hC_open : IsOpen C := hBE_open.connectedComponentIn
      have hzC : z ∈ C := mem_connectedComponentIn ⟨hzB, hznotE⟩
      have hC_disj : Disjoint C Ωp := Set.disjoint_left.mpr fun w hwC hwΩ => by
        have heq : C = Ωp := by
          dsimp only [C, Ωp, polarCompPos] at hwC hwΩ ⊢
          exact (connectedComponentIn_eq hwC).trans (connectedComponentIn_eq hwΩ).symm
        exact hzΩ (heq ▸ hzC)
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hC_open z hzC
      apply hzEss.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      have hnull : Ωp ∩ Metric.ball z s = ∅ := by
        ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hwΩ hw; exact Set.disjoint_left.mp hC_disj (hBδ (Metric.ball_subset_ball (le_of_lt hs.2) hw)) hwΩ
      simp [hnull]
  have hlow_E : ∀ y ∈ E \ K, ∀ s : ℝ, 0 < s → Metric.ball y s ⊆ Metric.ball x₀ r₀ \ K →
      ENNReal.ofReal (c_ext * s ^ (N - 1)) ≤ hausdorffEuc (N - 1) ((E ∩ Metric.ball y s) \ K) := by
    intro y hy s hs hsub
    have hspec := (Classical.choose_spec (theorem_3_1_part2_lower_dens hN ext)).2
    have h1 := hspec K x₀ ν₀ r₀ Ωp hr₀ hK_cl hx₀ hβ_half hK_fin hν₀ hequiv.1 hequiv.2.1
      (fun Q hQ => hequiv.2.2.2.1 ν₀ Q hν₀ hQ) y s (hequiv.2.2.2.2.2 hy) ⟨hE_cl.1 hy.1, hy.2⟩ hs hsub
    rw [h1.1] at h1
    refine le_trans h1.2 (measure_mono ?_)
    intro z ⟨hzR, hzB⟩
    exact ⟨⟨hred_sub_E ⟨hzR, (hsub hzB).1⟩, hzB⟩, (hsub hzB).2⟩
  -- Shifting helper for betaK on any set S with S ∩ B(x₁, r₁) ⊆ S ∩ B(x₂, r₂)
  have hbeta_shift : ∀ (S : Set (Euc N)) (x₁ x₂ : Euc N) (r₁ r₂ : ℝ),
      0 < r₁ → 0 < r₂ → x₁ ∈ S → x₂ ∈ S → Metric.ball x₁ r₁ ⊆ Metric.ball x₂ r₂ →
      betaK S x₁ r₁ ≤ (2 * r₂ / r₁) * betaK S x₂ r₂ := by
    intro S x₁ x₂ r₁ r₂ hr₁ hr₂ hx₁ hx₂ hsub
    obtain ⟨ν, hν⟩ := exists_optimal_normal_betaK hN S x₂ r₂ hr₂ hx₂
    have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν.1
    have hbdd2 : BddAbove ((fun z : Euc N => |inner ℝ (z - x₂) ν|) '' (S ∩ Metric.ball x₂ r₂)) := by
      refine ⟨r₂, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      calc |inner ℝ (z - x₂) ν| ≤ ‖z - x₂‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ r₂ := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hsup2 : sSup ((fun z : Euc N => |inner ℝ (z - x₂) ν|) '' (S ∩ Metric.ball x₂ r₂)) =
        betaK S x₂ r₂ * r₂ := by
      have heq := hν.2; unfold betaKDir at heq; rw [← heq]; field_simp [ne_of_gt hr₂]
    have hdir_le : betaKDir S x₁ r₁ ν ≤ (2 * r₂ / r₁) * betaK S x₂ r₂ := by
      unfold betaKDir
      rw [inv_mul_le_iff₀ hr₁]
      refine csSup_le ⟨|inner ℝ (x₁ - x₁) ν|, x₁, ⟨hx₁, Metric.mem_ball_self hr₁⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyS, hyB⟩, rfl⟩
      have h1 : |inner ℝ (y - x₂) ν| ≤ betaK S x₂ r₂ * r₂ := by
        rw [← hsup2]; exact le_csSup hbdd2 ⟨y, ⟨hyS, hsub hyB⟩, rfl⟩
      have h2 : |inner ℝ (x₁ - x₂) ν| ≤ betaK S x₂ r₂ * r₂ := by
        rw [← hsup2]; exact le_csSup hbdd2 ⟨x₁, ⟨hx₁, hsub (Metric.mem_ball_self hr₁)⟩, rfl⟩
      have htri : |inner ℝ (y - x₁) ν| ≤ |inner ℝ (y - x₂) ν| + |inner ℝ (x₁ - x₂) ν| := by
        have hre : inner ℝ (y - x₁) ν = inner ℝ (y - x₂) ν - inner ℝ (x₁ - x₂) ν := by
          rw [← inner_sub_left]; congr 1; abel
        rw [hre]; exact abs_sub _ _
      have hrhs : r₁ * ((2 * r₂ / r₁) * betaK S x₂ r₂) = 2 * (betaK S x₂ r₂ * r₂) := by
        field_simp [ne_of_gt hr₁]
      linarith
    have hle : betaK S x₁ r₁ ≤ betaKDir S x₁ r₁ ν := by
      unfold betaK; refine csInf_le ⟨0, ?_⟩ ⟨ν, hν.1, rfl⟩
      rintro _ ⟨u, _, rfl⟩; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₁)) ?_
      have hbdd1 : BddAbove ((fun z : Euc N => |inner ℝ (z - x₁) u|) '' (S ∩ Metric.ball x₁ r₁)) := by
        refine ⟨r₁ * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
      exact le_trans (abs_nonneg (inner ℝ (x₁ - x₁) u)) (le_csSup hbdd1 ⟨x₁, ⟨hx₁, Metric.mem_ball_self hr₁⟩, rfl⟩)
    exact le_trans hle hdir_le
  have hβE_eq_0 : betaK E x₀ r₀ = betaK K x₀ r₀ := by
    have hK_le : betaK K x₀ r₀ ≤ betaK E x₀ r₀ := by
      unfold betaK; refine le_csInf ⟨betaKDir E x₀ r₀ ν₀, ν₀, hν₀.1, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) ?_
      · rintro _ ⟨v, _, rfl⟩; unfold betaKDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)) := by
          refine ⟨r₀ * ‖v‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg v))
        exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) v)) (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)
      · unfold betaKDir; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hr₀))
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
          refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) u|, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; exact le_csSup hbdd ⟨y, ⟨hKE hy, hy.2⟩, rfl⟩
    have hE_le : betaK E x₀ r₀ ≤ betaK K x₀ r₀ := by
      have hdir : betaKDir E x₀ r₀ ν₀ ≤ betaK K x₀ r₀ := by
        unfold betaKDir; rw [inv_mul_le_iff₀ hr₀]
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν₀|, x₀, ⟨hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩; linarith [hE_slab y hyE]
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν₀, hν₀.1, rfl⟩) hdir
      rintro _ ⟨u, _, rfl⟩; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
      exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
        (le_csSup hbdd ⟨x₀, ⟨hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩)
    linarith
  -- Helper: good-ball implication from stoppingRadius < t ≤ r₀ / 10
  have hgood_of_gt : ∀ x t, stoppingRadius K E τ τ₁ r₀ x < t → t ≤ r₀ / 10 →
      IsGoodBall K E τ τ₁ x t := by
    intro x t hlt hle
    have hne : ({ r : ℝ | 0 < r ∧ r ≤ r₀ / 10 ∧
        ∀ s : ℝ, r ≤ s → s ≤ r₀ / 10 → IsGoodBall K E τ τ₁ x s } ∪ {r₀ / 10}).Nonempty :=
      ⟨r₀ / 10, Or.inr rfl⟩
    obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hs_mem with ⟨_, _, hgood⟩ | rfl
    · exact hgood t (le_of_lt hs_lt) hle
    · linarith
  -- Part (1): Stopping-time control on β_K and β_E
  have hpart1 : ∀ x ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10), ∀ t : ℝ,
      stoppingRadius K E τ τ₁ r₀ x < t → t ≤ r₀ / 10 →
      betaK K x t ≤ τ ∧ betaK E x t ≤ 4 * τ := by
    intro x ⟨hxK, hxB⟩ t hlt hle
    have hσ_nn : 0 ≤ stoppingRadius K E τ τ₁ r₀ x := by
      unfold stoppingRadius
      refine le_csInf ⟨r₀ / 10, Or.inr rfl⟩ ?_
      rintro s (⟨hs, _⟩ | rfl); exact le_of_lt hs; positivity
    have ht_pos : 0 < t := lt_of_le_of_lt hσ_nn hlt
    have hxE : x ∈ E := hKE ⟨hxK, Metric.ball_subset_ball (by linarith) hxB⟩
    have hgood_t := hgood_of_gt x t hlt hle
    refine ⟨hgood_t.1, ?_⟩
    by_cases hbig : r₀ / 20 ≤ t
    · have hBxt : Metric.ball x t ⊆ Metric.ball x₀ r₀ := fun z hz => by
        rw [Metric.mem_ball] at hz hxB ⊢; linarith [dist_triangle z x x₀]
      have hsh := hbeta_shift E x x₀ t r₀ ht_pos hr₀ hxE (hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩) hBxt
      rw [hβE_eq_0] at hsh
      have h40 : 2 * r₀ / t ≤ 40 := by rw [div_le_iff₀ ht_pos]; linarith
      have h1 : (2 * r₀ / t) * betaK K x₀ r₀ ≤ 40 * (τ / (400 * M)) :=
        mul_le_mul h40 hβ_le_τM hβ_nn (by norm_num)
      have h2 : 40 * (τ / (400 * M)) ≤ 4 * τ := by
        have hM1 : 1 ≤ M := by linarith
        calc 40 * (τ / (400 * M)) = τ / (10 * M) := by field_simp [ne_of_gt hM_pos]; ring
          _ ≤ τ / 10 := div_le_div_of_nonneg_left (le_of_lt hτ_pos) (by norm_num) (by linarith)
          _ ≤ 4 * τ := by linarith
      linarith
    · push Not at hbig
      have hgood_2t := hgood_of_gt x (2 * t) (by linarith) (by linarith)
      obtain ⟨νK, hνK⟩ := exists_optimal_normal_betaK hN K x (2 * t) (by positivity) hxK
      have hνK_norm : ‖νK‖ = 1 := by simpa [Metric.mem_sphere] using hνK.1
      have hbdd_K : BddAbove ((fun z : Euc N => |inner ℝ (z - x) νK|) '' (K ∩ Metric.ball x (2 * t))) := by
        refine ⟨2 * t, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
        calc |inner ℝ (z - x) νK| ≤ ‖z - x‖ * ‖νK‖ := abs_real_inner_le_norm _ _
          _ ≤ 2 * t := by rw [hνK_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hsup_K : sSup ((fun z : Euc N => |inner ℝ (z - x) νK|) '' (K ∩ Metric.ball x (2 * t))) =
          betaK K x (2 * t) * (2 * t) := by
        have heq := hνK.2; unfold betaKDir at heq; rw [← heq]; field_simp [ne_of_gt ht_pos]
      have hslab_E : ∀ y ∈ E ∩ Metric.ball x t, |inner ℝ (y - x) νK| ≤ 3 * τ * t := by
        intro y ⟨hyE, hyB⟩
        have hy_lt : dist y x < t := Metric.mem_ball.mp hyB
        -- Show ∃ z ∈ K ∩ B(x, 2t) with dist y z ≤ τ * t (for every ε > 0, dist y z < τ * t + ε)
        have hclose : ∀ ε : ℝ, 0 < ε → ∃ z ∈ K, dist y z < τ * t + ε := by
          intro ε hε
          by_contra hno; push Not at hno
          by_cases hyK : y ∈ K
          · have := hno y hyK; rw [dist_self] at this; linarith [mul_pos hτ_pos ht_pos]
          · -- Ball B(y, τ * t) ⊆ B(x, 2t) ∩ (B(x₀, r₀) \ K)
            have hτ1 : τ < 1 := lt_of_le_of_lt hτ_le10 (by norm_num)
            have hBy_sub_2t : Metric.ball y (τ * t) ⊆ Metric.ball x (2 * t) := fun z hz => by
              rw [Metric.mem_ball] at hz ⊢; nlinarith [dist_triangle z y x]
            have hBy_sub_UK : Metric.ball y (τ * t) ⊆ Metric.ball x₀ r₀ \ K := fun z hz => by
              refine ⟨?_, fun hzK => ?_⟩
              · rw [Metric.mem_ball] at hxB ⊢
                have h2t := Metric.mem_ball.mp (hBy_sub_2t hz)
                linarith [dist_triangle z x x₀]
              · have := hno z hzK; linarith [Metric.mem_ball.mp hz, dist_comm y z]
            have hlow1 := hlow_E y ⟨hyE, hyK⟩ (τ * t) (mul_pos hτ_pos ht_pos) hBy_sub_UK
            have hsub_meas : (E ∩ Metric.ball y (τ * t)) \ K ⊆ (E ∩ Metric.ball x (2 * t)) \ K :=
              Set.sdiff_subset_sdiff_left (inter_subset_inter_right E hBy_sub_2t)
            have hfin_2t : hausdorffEuc (N - 1) ((E ∩ Metric.ball x (2 * t)) \ K) ≠ ⊤ :=
              ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hE_diff_fin)
            have hto := ENNReal.toReal_mono hfin_2t (le_trans hlow1 (measure_mono hsub_meas))
            rw [ENNReal.toReal_ofReal (by positivity)] at hto
            have hpow_2t : (2 * t) ^ (1 - (N : ℤ)) = ((2 * t) ^ (N - 1))⁻¹ := by
              have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
              rw [this, zpow_neg, zpow_natCast]
            have hub := hgood_2t.2
            rw [hpow_2t, inv_mul_le_iff₀ (pow_pos (by positivity) (N - 1))] at hub
            have hτ1_le : τ₁ ≤ (c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (le_of_lt hτ_pos) _)
            have hcalc : ((c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1)) * (2 * t) ^ (N - 1) =
                (1 / 2 : ℝ) * (c_ext * (τ * t) ^ (N - 1)) := by
              have h2N : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
                conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
              rw [h2N, mul_pow, mul_pow]
              field_simp [show (2 : ℝ) ^ (N - 1) ≠ 0 by positivity]
            have hpos_lhs : 0 < c_ext * (τ * t) ^ (N - 1) := by positivity
            have hub' : (hausdorffEuc (N - 1) ((E ∩ Metric.ball x (2 * t)) \ K)).toReal ≤
                (1 / 2 : ℝ) * (c_ext * (τ * t) ^ (N - 1)) := by
              calc (hausdorffEuc (N - 1) ((E ∩ Metric.ball x (2 * t)) \ K)).toReal
                  ≤ τ₁ * (2 * t) ^ (N - 1) := by linarith
                _ ≤ ((c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1)) * (2 * t) ^ (N - 1) :=
                    mul_le_mul_of_nonneg_right hτ1_le (pow_nonneg (by positivity) _)
                _ = (1 / 2 : ℝ) * (c_ext * (τ * t) ^ (N - 1)) := hcalc
            linarith
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hτ1 : τ < 1 / 2 := lt_of_le_of_lt hτ_le10 (by norm_num)
        let ε' := min ε (t / 4)
        have hε'_pos : 0 < ε' := lt_min hε (by positivity)
        obtain ⟨z, hzK, hz_dist⟩ := hclose ε' hε'_pos
        have hz_2t : z ∈ Metric.ball x (2 * t) := by
          rw [Metric.mem_ball]; have h1 : ε' ≤ t / 4 := min_le_right _ _
          nlinarith [dist_triangle z y x, dist_comm y z]
        have hz_slab : |inner ℝ (z - x) νK| ≤ 2 * τ * t := by
          have h1 : |inner ℝ (z - x) νK| ≤ betaK K x (2 * t) * (2 * t) := by
            rw [← hsup_K]; exact le_csSup hbdd_K ⟨z, ⟨hzK, hz_2t⟩, rfl⟩
          nlinarith [hgood_2t.1]
        have hyz_dot : |inner ℝ (y - z) νK| ≤ τ * t + ε' := by
          calc |inner ℝ (y - z) νK| ≤ ‖y - z‖ * ‖νK‖ := abs_real_inner_le_norm _ _
            _ ≤ τ * t + ε' := by rw [hνK_norm, mul_one, ← dist_eq_norm]; exact le_of_lt hz_dist
        have htri : |inner ℝ (y - x) νK| ≤ |inner ℝ (y - z) νK| + |inner ℝ (z - x) νK| := by
          have hre : inner ℝ (y - x) νK = inner ℝ (y - z) νK + inner ℝ (z - x) νK := by
            rw [← inner_add_left]; congr 1; abel
          rw [hre]; exact abs_add_le _ _
        have : ε' ≤ ε := min_le_left _ _
        linarith
      have hdir_le : betaKDir E x t νK ≤ 4 * τ := by
        unfold betaKDir; rw [inv_mul_le_iff₀ ht_pos]
        refine csSup_le ⟨|inner ℝ (x - x) νK|, x, ⟨hxE, Metric.mem_ball_self ht_pos⟩, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; linarith [hslab_E y hy, mul_pos hτ_pos ht_pos]
      have hle : betaK E x t ≤ betaKDir E x t νK := by
        unfold betaK; refine csInf_le ⟨0, ?_⟩ ⟨νK, hνK.1, rfl⟩
        rintro _ ⟨u, _, rfl⟩; unfold betaKDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) ?_
        have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x) u|) '' (E ∩ Metric.ball x t)) := by
          refine ⟨t * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
        exact le_trans (abs_nonneg (inner ℝ (x - x) u)) (le_csSup hbdd ⟨x, ⟨hxE, Metric.mem_ball_self ht_pos⟩, rfl⟩)
      exact le_trans hle hdir_le
  refine ⟨hpart1, ?_⟩
  -- Part (2): Upper bound M * σ(x) ≤ r₀ / 200 for all x ∈ K ∩ B(x₀, 9 r₀ / 10)
  have hσ_bound : ∀ x ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10),
      M * stoppingRadius K E τ τ₁ r₀ x ≤ r₀ / 200 := by
    intro x ⟨hxK, hxB⟩
    have hs_mem : r₀ / (200 * M) ∈ { r : ℝ | 0 < r ∧ r ≤ r₀ / 10 ∧
        ∀ t : ℝ, r ≤ t → t ≤ r₀ / 10 → IsGoodBall K E τ τ₁ x t } ∪ {r₀ / 10} := by
      left
      refine ⟨by positivity, by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith, fun t ht_ge ht_le => ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
      have hBxt : Metric.ball x t ⊆ Metric.ball x₀ r₀ := fun z hz => by
        rw [Metric.mem_ball] at hz hxB ⊢; linarith [dist_triangle z x x₀]
      constructor
      · have hsh := hbeta_shift K x x₀ t r₀ ht_pos hr₀ hxK hx₀ hBxt
        have hratio : 2 * r₀ / t ≤ 400 * M := by
          rw [div_le_iff₀ ht_pos]
          have h1 : r₀ ≤ 200 * M * t := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 200 * M)).mp ht_ge; linarith
          linarith
        calc betaK K x t ≤ (2 * r₀ / t) * betaK K x₀ r₀ := hsh
          _ ≤ (400 * M) * (τ / (400 * M)) := mul_le_mul hratio hβ_le_τM hβ_nn (by positivity)
          _ = τ := mul_div_cancel₀ _ (by positivity)
      · have hpow_t : t ^ (1 - (N : ℤ)) = (t ^ (N - 1))⁻¹ := by
          have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
          rw [this, zpow_neg, zpow_natCast]
        have hpow_M : (200 * M) ^ (1 - (N : ℤ)) = ((200 * M) ^ (N - 1))⁻¹ := by
          have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
          rw [this, zpow_neg, zpow_natCast]
        have hmeas_le : (hausdorffEuc (N - 1) ((E ∩ Metric.ball x t) \ K)).toReal ≤
            etaK K x₀ r₀ * r₀ ^ (N - 1) := by
          rw [← hEK_eq]
          exact ENNReal.toReal_mono (ne_of_lt hE_diff_fin)
            (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left))
        have hratio_pow : (r₀ / t) ^ (N - 1) ≤ (200 * M) ^ (N - 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_iff₀ ht_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 200 * M)).mp ht_ge; linarith
        rw [hpow_t]
        calc (t ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) ((E ∩ Metric.ball x t) \ K)).toReal
            ≤ (t ^ (N - 1))⁻¹ * (etaK K x₀ r₀ * r₀ ^ (N - 1)) :=
              mul_le_mul_of_nonneg_left hmeas_le (by positivity)
          _ = (r₀ / t) ^ (N - 1) * etaK K x₀ r₀ := by rw [div_pow]; ring
          _ ≤ (200 * M) ^ (N - 1) * (τ₁ * (200 * M) ^ (1 - (N : ℤ))) :=
              mul_le_mul hratio_pow hη_le_τ1M hη_nn (by positivity)
          _ = τ₁ := by rw [hpow_M]; field_simp [show (200 * M) ^ (N - 1) ≠ 0 by positivity]
    have hbdd : BddBelow ({ r : ℝ | 0 < r ∧ r ≤ r₀ / 10 ∧
        ∀ t : ℝ, r ≤ t → t ≤ r₀ / 10 → IsGoodBall K E τ τ₁ x t } ∪ {r₀ / 10}) :=
      ⟨0, by rintro s (⟨hs, _⟩ | rfl); exact le_of_lt hs; positivity⟩
    have hle := csInf_le hbdd hs_mem
    have hM_mul := mul_le_mul_of_nonneg_left hle (le_of_lt hM_pos)
    have hrhs : M * (r₀ / (200 * M)) = r₀ / 200 := by field_simp [ne_of_gt hM_pos]
    unfold stoppingRadius; linarith
  -- Vitali 7/2-covering of A := { x ∈ K ∩ B(x₀, 9 r₀ / 10) | 0 < σ(x) }
  let A : Set (Euc N) := { x ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10) | 0 < stoppingRadius K E τ τ₁ r₀ x }
  let rad : Euc N → ℝ := fun x => M * stoppingRadius K E τ τ₁ r₀ x
  obtain ⟨u, huA, hdisj_cl, hcov_cl⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A id rad (r₀ / 200)
      (fun x hx => hσ_bound x hx.1) (7 / 2 : ℝ) (by norm_num)
  have hpair_u : u.PairwiseDisjoint (fun x => Metric.ball x (rad x)) :=
    fun x hx y hy hxy => (hdisj_cl hx hy hxy).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hu_cnt : u.Countable := hpair_u.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun x hx => ⟨x, Metric.mem_ball_self (mul_pos hM_pos (huA hx).2)⟩)
  let ι : Type := ↥u
  have : Countable ι := hu_cnt.to_subtype
  let xB : ι → Euc N := fun i => i.1
  let rB : ι → ℝ := fun i => rad i.1
  have hrB_props : ∀ i : ι, xB i ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10) ∧
      rB i = M * stoppingRadius K E τ τ₁ r₀ (xB i) ∧ 0 < rB i ∧ rB i ≤ r₀ / 200 := fun i =>
    ⟨(huA i.2).1, rfl, mul_pos hM_pos (huA i.2).2, hσ_bound i.1 (huA i.2).1⟩
  have hpair_ι : Pairwise (fun i j : ι => Disjoint (Metric.ball (xB i) (rB i)) (Metric.ball (xB j) (rB j))) :=
    fun i j hij => hpair_u i.2 j.2 (fun h => hij (Subtype.ext h))
  have hunion_sub_bad : (⋃ i : ι, Metric.ball (xB i) (rB i)) ⊆ badRegion K E τ τ₁ M x₀ r₀ := by
    rintro z hz; obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
    have hzx : z ∈ Metric.ball x₀ r₀ := by
      rw [Metric.mem_ball] at hzi ⊢
      have h1 := Metric.mem_ball.mp (hrB_props i).1.2
      have h2 := (hrB_props i).2.2.2
      linarith [dist_triangle z (xB i) x₀]
    exact ⟨hzx, mem_iUnion₂.mpr ⟨xB i, (hrB_props i).1, mem_iUnion.mpr ⟨(huA i.2).2, hzi⟩⟩⟩
  have hbad_sub_union : badRegion K E τ τ₁ M x₀ r₀ ⊆ ⋃ i : ι, Metric.ball (xB i) (4 * rB i) := by
    intro z ⟨_, hzU⟩
    obtain ⟨x, hxK, hzU'⟩ := mem_iUnion₂.mp hzU
    obtain ⟨hσx, hzx⟩ := mem_iUnion.mp hzU'
    obtain ⟨y, hyu, hsub⟩ := hcov_cl x ⟨hxK, hσx⟩
    refine mem_iUnion.mpr ⟨⟨y, hyu⟩, ?_⟩
    have hzcl : z ∈ Metric.closedBall y (7 / 2 * rad y) := hsub (Metric.ball_subset_closedBall hzx)
    rw [Metric.mem_ball]; have h1 : dist z y ≤ 7 / 2 * rad y := hzcl
    have hrpos : 0 < rad y := mul_pos hM_pos (huA hyu).2
    dsimp only [xB, rB]; linarith
  -- Partition ι into I_flat ⊔ I_sep via left-continuity of betaK and H^{N-1}((E ∩ B) \ K)
  let I_flat : Set ι := { i : ι | τ ≤ betaK K (xB i) (stoppingRadius K E τ τ₁ r₀ (xB i)) }
  let I_sep : Set ι := I_flatᶜ
  have hI_sep_spec : ∀ i ∈ I_sep,
      let σi := stoppingRadius K E τ τ₁ r₀ (xB i)
      τ₁ ≤ σi ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) σi) \ K)).toReal := by
    intro i hi σi
    have hσi_pos : 0 < σi := (huA i.2).2
    have hσi_lt : σi < r₀ / 10 := by
      have h1 := (hrB_props i).2.2.2; dsimp only [rB, rad] at h1
      nlinarith [hM_ge]
    have hnot_flat : betaK K (xB i) σi < τ := not_le.mp hi
    -- For every k : ℕ, since σi * (1 - 1/(k+2)) < σi = stoppingRadius, there is t_k ∈ [σi*(1-1/(k+2)), σi] failing IsGoodBall
    have hfail : ∀ k : ℕ, ∃ t : ℝ, (1 - 1 / ((k : ℝ) + 2)) * σi ≤ t ∧ t ≤ σi ∧ ¬ IsGoodBall K E τ τ₁ (xB i) t := by
      intro k
      let s := (1 - 1 / ((k : ℝ) + 2)) * σi
      have hs_pos : 0 < s := by
        dsimp only [s]; have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        exact mul_pos (by linarith) hσi_pos
      have hs_lt : s < σi := by
        dsimp only [s]; have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        have h2 : (1 - 1 / ((k : ℝ) + 2)) * σi < 1 * σi := mul_lt_mul_of_pos_right (by linarith) hσi_pos
        linarith
      by_contra hall; push Not at hall
      have hs_mem : s ∈ { r : ℝ | 0 < r ∧ r ≤ r₀ / 10 ∧
          ∀ t : ℝ, r ≤ t → t ≤ r₀ / 10 → IsGoodBall K E τ τ₁ (xB i) t } ∪ {r₀ / 10} := by
        left; refine ⟨hs_pos, by linarith, fun t ht1 ht2 => ?_⟩
        by_cases hts : t ≤ σi
        · exact hall t ht1 hts
        · exact hgood_of_gt (xB i) t (not_le.mp hts) ht2
      have hbdd : BddBelow ({ r : ℝ | 0 < r ∧ r ≤ r₀ / 10 ∧
          ∀ t : ℝ, r ≤ t → t ≤ r₀ / 10 → IsGoodBall K E τ τ₁ (xB i) t } ∪ {r₀ / 10}) :=
        ⟨0, by rintro r (⟨hr, _⟩ | rfl); exact le_of_lt hr; positivity⟩
      have hle : σi ≤ s := csInf_le hbdd hs_mem
      linarith
    -- For large k, t_k is close enough to σi that betaK K (xB i) t_k ≤ (σi / t_k) * betaK K (xB i) σi < τ!
    have hgap : 0 < τ - betaK K (xB i) σi := sub_pos.mpr hnot_flat
    have hfor_all_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (1 - ε) ^ (N - 1) * τ₁ ≤ σi ^ (1 - (N : ℤ)) *
          (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) σi) \ K)).toReal := by
      intro ε hε hε_half
      let δ := min ε ((τ - betaK K (xB i) σi) / (2 * τ))
      have hδ_pos : 0 < δ := lt_min hε (by positivity)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
      obtain ⟨t, ht_lo, ht_hi, hnot_good⟩ := hfail k
      have hk2 : (1 : ℝ) / ((k : ℝ) + 2) < δ :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hk
      have ht_ge : (1 - δ) * σi < t := by
        have : (1 - δ) * σi < (1 - 1 / ((k : ℝ) + 2)) * σi := mul_lt_mul_of_pos_right (by linarith) hσi_pos
        linarith
      have hδε : δ ≤ ε := min_le_left _ _
      have hδ_half : δ ≤ 1 / 2 := by linarith
      have ht_pos : 0 < t := by nlinarith
      -- Show betaK K (xB i) t ≤ τ, so t must fail the τ₁ bound!
      have hβt_le : betaK K (xB i) t ≤ τ := by
        have hsc := betaK_scale_le hN ht_pos ht_hi (hrB_props i).1.1
        have h1 : σi / t < 1 / (1 - δ) := by
          rw [div_lt_div_iff₀ ht_pos (by linarith)]; linarith
        have h2 : (1 / (1 - δ)) * betaK K (xB i) σi ≤ τ := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
          have hδ_gap : δ ≤ (τ - betaK K (xB i) σi) / (2 * τ) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left hδ_gap (by positivity : (0 : ℝ) ≤ 2 * τ)
          rw [mul_div_cancel₀ _ (by positivity)] at hmul
          linarith
        have hβi_nn : 0 ≤ betaK K (xB i) σi := betaK_nonneg hN hσi_pos (hrB_props i).1.1
        nlinarith
      have hfail_τ1 : τ₁ < t ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) t) \ K)).toReal := by
        by_contra hle; push Not at hle; exact hnot_good ⟨hβt_le, hle⟩
      have hpow_t : t ^ (1 - (N : ℤ)) = (t ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      have hpow_σ : σi ^ (1 - (N : ℤ)) = (σi ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      rw [hpow_t] at hfail_τ1; rw [hpow_σ]
      have hmeas_mono : (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) t) \ K)).toReal ≤
          (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) σi) \ K)).toReal :=
        ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hE_diff_fin))
          (measure_mono (Set.sdiff_subset_sdiff_left (inter_subset_inter_right E (Metric.ball_subset_ball ht_hi))))
      have h1 : τ₁ * t ^ (N - 1) < (hausdorffEuc (N - 1) ((E ∩ Metric.ball (xB i) t) \ K)).toReal := by
        have := (lt_inv_mul_iff₀ (pow_pos ht_pos (N - 1))).mp hfail_τ1; linarith
      have h1_le : (1 - ε) * σi ≤ t := by nlinarith
      have hpow_t' : ((1 - ε) * σi) ^ (N - 1) ≤ t ^ (N - 1) :=
        pow_le_pow_left₀ (by nlinarith) h1_le _
      rw [mul_pow] at hpow_t'
      rw [le_inv_mul_iff₀ (pow_pos hσi_pos (N - 1))]
      have : (1 - ε) ^ (N - 1) * τ₁ * σi ^ (N - 1) = τ₁ * ((1 - ε) ^ (N - 1) * σi ^ (N - 1)) := by ring
      nlinarith
    -- Pass ε → 0⁺ via Tendsto!
    have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 3)) ^ (N - 1) * τ₁) atTop (𝓝 ((1 - 0) ^ (N - 1) * τ₁)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2) |>.congr fun n => by
          dsimp only [Function.comp_def]; push_cast; ring_nf
      exact (((tendsto_const_nhds.sub h0).pow (N - 1)).mul_const τ₁)
    rw [sub_zero, one_pow, one_mul] at htend
    exact le_of_tendsto htend (Eventually.of_forall fun n => hfor_all_eps (1 / ((n : ℝ) + 3)) (by positivity)
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith))
  -- Define 1-Lipschitz geometric function δ
  let U9 : Set (Euc N) := ⋃ i : ι, Metric.ball (xB i) (9 * rB i)
  let δ : Euc N → ℝ := fun x =>
    if _ : Nonempty ι then
      min (sInf ((fun i : ι => ‖x - xB i‖ + rB i) '' Set.univ)) (Metric.infDist x U9ᶜ)
    else 0
  have hδ_nn : ∀ x, 0 ≤ δ x := fun x => by
    dsimp only [δ]; split_ifs with hne
    · refine le_min ?_ Metric.infDist_nonneg
      obtain ⟨i₀⟩ := hne
      refine le_csInf ⟨‖x - xB i₀‖ + rB i₀, i₀, trivial, rfl⟩ ?_
      rintro _ ⟨i, _, rfl⟩; linarith [norm_nonneg (x - xB i), (hrB_props i).2.2.1]
    · exact le_rfl
  have hδ_le_inf : ∀ [Nonempty ι] (x : Euc N) (i : ι), δ x ≤ ‖x - xB i‖ + rB i := by
    intro hne x i
    dsimp only [δ]; simp only [hne, ↓reduceDIte]
    refine le_trans (min_le_left _ _) (csInf_le ⟨0, ?_⟩ ⟨i, trivial, rfl⟩)
    rintro _ ⟨j, _, rfl⟩; linarith [norm_nonneg (x - xB j), (hrB_props j).2.2.1]
  have hδ_pos_ball : ∀ x, 0 < δ x → ∃ i : ι, x ∈ Metric.ball (xB i) (9 * rB i) ∧ δ x ≤ ‖x - xB i‖ + rB i := by
    intro x hpos
    by_cases hne : Nonempty ι
    · have hinf_pos : 0 < Metric.infDist x U9ᶜ := by
        dsimp only [δ] at hpos; simp only [hne, ↓reduceDIte] at hpos
        exact lt_of_lt_of_le hpos (min_le_right _ _)
      have hxU9 : x ∈ U9 := by
        by_contra hnot
        have : Metric.infDist x U9ᶜ = 0 := Metric.infDist_zero_of_mem hnot
        linarith
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU9
      exact ⟨i, hxi, hδ_le_inf x i⟩
    · dsimp only [δ] at hpos; simp only [hne, ↓reduceDIte] at hpos; linarith
  have hδ_ub : ∀ x, δ x ≤ r₀ / 4 := fun x => by
    by_cases hpos : 0 < δ x
    · obtain ⟨i, hxi, hle⟩ := hδ_pos_ball x hpos
      have h1 : ‖x - xB i‖ < 9 * rB i := by simpa [Metric.mem_ball, dist_eq_norm] using hxi
      have h2 := (hrB_props i).2.2.2
      linarith
    · linarith
  have hδ_lip : LipschitzWith 1 δ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y; rw [NNReal.coe_one, one_mul]
    by_cases hne : Nonempty ι
    · dsimp only [δ]; simp only [hne, ↓reduceDIte]
      have h1 : |sInf ((fun i : ι => ‖x - xB i‖ + rB i) '' Set.univ) -
          sInf ((fun i : ι => ‖y - xB i‖ + rB i) '' Set.univ)| ≤ dist x y := by
        obtain ⟨i₀⟩ := hne
        have hbdd : ∀ z : Euc N, BddBelow ((fun i : ι => ‖z - xB i‖ + rB i) '' Set.univ) := fun z =>
          ⟨0, by rintro _ ⟨i, _, rfl⟩; linarith [norm_nonneg (z - xB i), (hrB_props i).2.2.1]⟩
        have hside : ∀ a b : Euc N,
            sInf ((fun i : ι => ‖a - xB i‖ + rB i) '' Set.univ) -
            sInf ((fun i : ι => ‖b - xB i‖ + rB i) '' Set.univ) ≤ dist a b := by
          intro a b
          rw [sub_le_iff_le_add]
          have hle_b : sInf ((fun i : ι => ‖a - xB i‖ + rB i) '' Set.univ) - dist a b ≤
              sInf ((fun i : ι => ‖b - xB i‖ + rB i) '' Set.univ) := by
            refine le_csInf ⟨‖b - xB i₀‖ + rB i₀, i₀, trivial, rfl⟩ ?_
            rintro _ ⟨i, _, rfl⟩
            have hcs : sInf ((fun j : ι => ‖a - xB j‖ + rB j) '' Set.univ) ≤ ‖a - xB i‖ + rB i :=
              csInf_le (hbdd a) ⟨i, trivial, rfl⟩
            have htri : ‖a - xB i‖ ≤ dist a b + ‖b - xB i‖ := by
              rw [dist_eq_norm]
              have : a - xB i = (a - b) + (b - xB i) := by abel
              rw [this]; exact norm_add_le _ _
            linarith
          linarith
        exact abs_le.mpr ⟨by linarith [hside y x, dist_comm x y], hside x y⟩
      have h2 : |Metric.infDist x U9ᶜ - Metric.infDist y U9ᶜ| ≤ dist x y := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          (Metric.lipschitz_infDist_pt U9ᶜ).dist_le_mul x y
      rw [Real.dist_eq, abs_le]
      have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
      rcases min_cases (sInf ((fun i : ι => ‖x - xB i‖ + rB i) '' Set.univ)) (Metric.infDist x U9ᶜ) with ⟨ha, hab⟩ | ⟨ha, hab⟩ <;>
      rcases min_cases (sInf ((fun i : ι => ‖y - xB i‖ + rB i) '' Set.univ)) (Metric.infDist y U9ᶜ) with ⟨hc, hcd⟩ | ⟨hc, hcd⟩ <;>
      rw [ha, hc] <;> exact ⟨by linarith, by linarith⟩
    · dsimp only [δ]; simp only [hne, ↓reduceDIte, dist_self]; exact dist_nonneg
  have hδ_at_center : ∀ i : ι, xB i ∈ Metric.closedBall x₀ (3 * r₀ / 4) → δ (xB i) = rB i := by
    intro i _
    have hne_i : Nonempty ι := ⟨i⟩
    refine le_antisymm ?_ ?_
    · simpa only [sub_self, norm_zero, zero_add] using hδ_le_inf (xB i) i
    · dsimp only [δ]; simp only [hne_i, ↓reduceDIte]
      refine le_min ?_ ?_
      · refine le_csInf ⟨‖xB i - xB i‖ + rB i, i, trivial, rfl⟩ ?_
        rintro _ ⟨j, _, rfl⟩
        by_cases hij : i = j
        · subst hij; simp
        · have hdisj := hpair_ι hij
          have hdist_ge : rB i + rB j ≤ ‖xB i - xB j‖ := by
            by_contra hlt; push Not at hlt
            have hri := (hrB_props i).2.2.1; have hrj := (hrB_props j).2.2.1
            have hsum_ne : rB i + rB j ≠ 0 := by linarith
            let t := rB i / (rB i + rB j)
            let p := (1 - t) • xB i + t • xB j
            have hp1 : p ∈ Metric.ball (xB i) (rB i) := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hre : p - xB i = t • (xB j - xB i) := by dsimp only [p]; module
              rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_sub_rev]
              have : t * (rB i + rB j) = rB i := by dsimp only [t]; field_simp [hsum_ne]
              nlinarith
            have hp2 : p ∈ Metric.ball (xB j) (rB j) := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hre : p - xB j = (1 - t) • (xB i - xB j) := by dsimp only [p]; module
              have h1t : 1 - t = rB j / (rB i + rB j) := by dsimp only [t]; field_simp [hsum_ne]; ring
              rw [hre, h1t, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
              have : rB j / (rB i + rB j) * (rB i + rB j) = rB j := by field_simp [hsum_ne]
              nlinarith
            exact Set.disjoint_left.mp hdisj hp1 hp2
          linarith [(hrB_props j).2.2.1]
      · have hU9c_ne : U9ᶜ.Nonempty := by
          refine ⟨x₀ + (2 * r₀) • ν₀, fun hx => ?_⟩
          obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          have h1 := Metric.mem_ball.mp hj
          have h2 := Metric.mem_ball.mp (hrB_props j).1.2
          have h3 := (hrB_props j).2.2.2
          have h4 : dist (x₀ + (2 * r₀) • ν₀) x₀ = 2 * r₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν₀_norm, mul_one]
          linarith [dist_triangle (x₀ + (2 * r₀) • ν₀) (xB j) x₀]
        refine le_trans (show rB i ≤ 9 * rB i by linarith [(hrB_props i).2.2.1]) ?_
        rw [Metric.le_infDist hU9c_ne]
        intro w hw
        by_contra hlt; push Not at hlt
        exact hw (mem_iUnion.mpr ⟨i, by rw [Metric.mem_ball, dist_comm]; exact hlt⟩)
  -- Every x ∈ (E \ K) ∩ closedBall x₀ (3 r₀ / 4) lies in ⋃ i, B(xB i, 4 * rB i)
  have hEK_in_4B : ∀ x ∈ (E \ K) ∩ Metric.closedBall x₀ (3 * r₀ / 4),
      x ∈ ⋃ i : ι, Metric.ball (xB i) (4 * rB i) := by
    intro x ⟨⟨hxE, hxNotK⟩, hxCB⟩
    have hx_le34 : dist x x₀ ≤ 3 * r₀ / 4 := Metric.mem_closedBall.mp hxCB
    have hK_ne : K.Nonempty := ⟨x₀, hx₀⟩
    let dK := Metric.infDist x K
    have hdK_pos : 0 < dK := by
      have hUK_open : IsOpen (Metric.ball x₀ r₀ \ K) := by
        obtain ⟨_, FK, hFK, hKF⟩ := hK_cl
        have heq : Metric.ball x₀ r₀ \ K = Metric.ball x₀ r₀ \ FK := by
          ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
        rw [heq]; exact Metric.isOpen_ball.sdiff hFK
      obtain ⟨s, hs, hBs⟩ := Metric.isOpen_iff.mp hUK_open x ⟨by rw [Metric.mem_ball]; linarith, hxNotK⟩
      refine lt_of_lt_of_le hs ((Metric.le_infDist hK_ne).mpr fun z hzK => ?_)
      by_contra hlt; push Not at hlt
      exact (hBs (by rw [Metric.mem_ball, dist_comm]; exact hlt)).2 hzK
    let ρ := min dK (r₀ / 5)
    have hρ_pos : 0 < ρ := lt_min hdK_pos (by positivity)
    have hBρ_sub : Metric.ball x ρ ⊆ Metric.ball x₀ r₀ \ K := fun y hy => by
      refine ⟨by rw [Metric.mem_ball] at hy ⊢; have : ρ ≤ r₀ / 5 := min_le_right _ _; linarith [dist_triangle y x x₀],
        fun hyK => ?_⟩
      have h1 : dK ≤ dist x y := Metric.infDist_le_dist_of_mem hyK
      have h2 : ρ ≤ dK := min_le_left _ _
      rw [Metric.mem_ball, dist_comm] at hy; linarith
    have hlow_ρ := hlow_E x ⟨hxE, hxNotK⟩ ρ hρ_pos hBρ_sub
    have hto := ENNReal.toReal_mono (ne_of_lt hE_diff_fin)
      (le_trans hlow_ρ (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)))
    rw [ENNReal.toReal_ofReal (by positivity), hEK_eq] at hto
    have hρ_le20 : ρ ≤ r₀ / 20 := by
      have hτ1_le : τ₁ ≤ (c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (le_of_lt hτ_pos) _)
      have hpow_M : (200 * M) ^ (1 - (N : ℤ)) = ((200 * M) ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      have hη_bd : etaK K x₀ r₀ * r₀ ^ (N - 1) ≤ c_ext * (r₀ / 20) ^ (N - 1) := by
        have h1 : τ₁ * (200 * M) ^ (1 - (N : ℤ)) ≤ c_ext * (1 / 20 : ℝ) ^ (N - 1) := by
          rw [hpow_M]
          have h2 : (c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1) * ((200 * M) ^ (N - 1))⁻¹ ≤ c_ext * (1 / 20 : ℝ) ^ (N - 1) := by
            have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
            have hτ20 : τ / (200 * M) ≤ 1 / 20 := by
              have : τ ≤ 1 := le_trans hτ_le10 (by norm_num)
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            calc (c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1) * ((200 * M) ^ (N - 1))⁻¹
                = (c_ext / (2 : ℝ) ^ N) * (τ / (200 * M)) ^ (N - 1) := by rw [div_pow, div_eq_mul_inv]; ring
              _ ≤ c_ext * (1 / 20 : ℝ) ^ (N - 1) := mul_le_mul (div_le_self (le_of_lt hc_pos) h2N)
                  (pow_le_pow_left₀ (by positivity) hτ20 _) (by positivity) (le_of_lt hc_pos)
          exact le_trans (mul_le_mul_of_nonneg_right hτ1_le (by positivity)) h2
        calc etaK K x₀ r₀ * r₀ ^ (N - 1)
            ≤ (τ₁ * (200 * M) ^ (1 - (N : ℤ))) * r₀ ^ (N - 1) := mul_le_mul_of_nonneg_right hη_le_τ1M (by positivity)
          _ ≤ (c_ext * (1 / 20 : ℝ) ^ (N - 1)) * r₀ ^ (N - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = c_ext * (r₀ / 20) ^ (N - 1) := by rw [show r₀ / 20 = (1 / 20) * r₀ by ring, mul_pow]; ring
      have hpow_le : ρ ^ (N - 1) ≤ (r₀ / 20) ^ (N - 1) := le_of_mul_le_mul_left (le_trans hto hη_bd) hc_pos
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge hpow_le (pow_lt_pow_left₀ hgt (by positivity) (by omega : N - 1 ≠ 0))
    have hdK_eq : dK = ρ := by
      have hdK_le : dK ≤ r₀ / 5 := by
        by_contra hgt; push Not at hgt
        have hmin : ρ = r₀ / 5 := min_eq_right (le_of_lt hgt)
        linarith
      exact (min_eq_left hdK_le).symm
    -- Pick z ∈ K with dist x z < 5 * ρ / 4 (so z ∈ K ∩ B(x₀, 9 r₀ / 10) and B(x, 3 * ρ / 4) ⊆ B(z, 2 * ρ))
    obtain ⟨z, hzK, hxz_lt⟩ := (Metric.infDist_lt_iff hK_ne).mp (show dK < 5 * ρ / 4 by linarith)
    have hzB : z ∈ Metric.ball x₀ (9 * r₀ / 10) := by
      rw [Metric.mem_ball]; linarith [dist_triangle z x x₀, dist_comm x z]
    -- Show B(z, 2 * ρ) is NOT good, so σ(z) ≥ 2 * ρ > dist x z, hence x ∈ B(z, M * σ(z)) ⊆ badRegion!
    have hnot_good : ¬ IsGoodBall K E τ τ₁ z (2 * ρ) := by
      intro hgood
      have hB34_sub_UK : Metric.ball x (3 * ρ / 4) ⊆ Metric.ball x₀ r₀ \ K :=
        (Metric.ball_subset_ball (by linarith)).trans hBρ_sub
      have hlow34 := hlow_E x ⟨hxE, hxNotK⟩ (3 * ρ / 4) (by positivity) hB34_sub_UK
      have hsub2 : (E ∩ Metric.ball x (3 * ρ / 4)) \ K ⊆ (E ∩ Metric.ball z (2 * ρ)) \ K :=
        Set.sdiff_subset_sdiff_left (inter_subset_inter_right E fun w hw => by
          rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w x z])
      have hfin2 : hausdorffEuc (N - 1) ((E ∩ Metric.ball z (2 * ρ)) \ K) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left inter_subset_left)) hE_diff_fin)
      have hlow2 := ENNReal.toReal_mono hfin2 (le_trans hlow34 (measure_mono hsub2))
      rw [ENNReal.toReal_ofReal (by positivity)] at hlow2
      have hpow2 : (2 * ρ) ^ (1 - (N : ℤ)) = ((2 * ρ) ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      have hub2 := hgood.2
      rw [hpow2, inv_mul_le_iff₀ (pow_pos (by positivity) (N - 1))] at hub2
      have hτ1_le : τ₁ ≤ (c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (le_of_lt hτ_pos) _)
      have h2τ : 2 * τ ≤ 3 / 4 := by
        have h10 : (10 : ℝ) ^ (-10 : ℤ) ≤ 1 / 4 := by norm_num
        have hτ4 : τ ≤ 1 / 4 := le_trans hτ_le10 h10
        linarith
      have hlt_c : τ₁ * (2 * ρ) ^ (N - 1) < c_ext * (3 * ρ / 4) ^ (N - 1) := by
        have h2N : (1 : ℝ) < (2 : ℝ) ^ N := one_lt_pow₀ (by norm_num) (by omega)
        calc τ₁ * (2 * ρ) ^ (N - 1)
            ≤ ((c_ext / (2 : ℝ) ^ N) * τ ^ (N - 1)) * (2 * ρ) ^ (N - 1) :=
              mul_le_mul_of_nonneg_right hτ1_le (by positivity)
          _ = (c_ext / (2 : ℝ) ^ N) * (2 * τ) ^ (N - 1) * ρ ^ (N - 1) := by rw [mul_pow, mul_pow]; ring
          _ ≤ (c_ext / (2 : ℝ) ^ N) * (3 / 4 : ℝ) ^ (N - 1) * ρ ^ (N - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2τ _) (by positivity)) (by positivity)
          _ = (c_ext / (2 : ℝ) ^ N) * (3 * ρ / 4) ^ (N - 1) := by rw [show 3 * ρ / 4 = (3 / 4) * ρ by ring, mul_pow]; ring
          _ < c_ext * (3 * ρ / 4) ^ (N - 1) :=
              mul_lt_mul_of_pos_right (div_lt_self hc_pos h2N) (pow_pos (by positivity) _)
      linarith
    have hσz_ge : 2 * ρ ≤ stoppingRadius K E τ τ₁ r₀ z := by
      by_contra hlt; push Not at hlt
      exact hnot_good (hgood_of_gt z (2 * ρ) hlt (by linarith))
    have hx_bad : x ∈ badRegion K E τ τ₁ M x₀ r₀ := by
      refine ⟨by rw [Metric.mem_ball]; linarith, mem_iUnion₂.mpr ⟨z, ⟨hzK, hzB⟩,
        mem_iUnion.mpr ⟨by linarith, ?_⟩⟩⟩
      rw [Metric.mem_ball, dist_comm]
      have h1 : 5 * ρ / 4 < M * (2 * ρ) := by nlinarith [hM_ge]
      have h2 : M * (2 * ρ) ≤ M * stoppingRadius K E τ τ₁ r₀ z := mul_le_mul_of_nonneg_left hσz_ge (le_of_lt hM_pos)
      linarith [dist_comm x z]
    exact hbad_sub_union hx_bad
  -- Verify IsGeometricFunction E x₀ ρ (32 * τ) δ for every ρ ∈ [r₀/2, 3r₀/4]
  refine ⟨ι, inferInstance, xB, rB, I_flat, I_sep, δ, hrB_props, hpair_ι, hunion_sub_bad, hbad_sub_union,
    disjoint_compl_right, Set.union_compl_self I_flat, fun _ hi => hi, hI_sep_spec,
    hδ_at_center, fun x => ⟨hδ_nn x, hδ_ub x⟩, hδ_pos_ball, ?_⟩
  intro ρ hρ_lo hρ_hi
  refine ⟨hδ_lip, fun x _ => ⟨hδ_nn x, hδ_ub x⟩, ?_⟩
  intro x ⟨hxE, hxCB⟩ r hr_gt hr_big
  have hr_pos : 0 < r := lt_of_le_of_lt (hδ_nn x) hr_gt
  have hx_34 : x ∈ Metric.closedBall x₀ (3 * r₀ / 4) := Metric.closedBall_subset_closedBall hρ_hi hxCB
  have hx_le34 : dist x x₀ ≤ 3 * r₀ / 4 := Metric.mem_closedBall.mp hx_34
  -- First show betaK E x t ≤ 16 * τ for every t ∈ (δ x, r₀ / 4]
  have hβE_16 : ∀ t : ℝ, δ x < t → t ≤ r₀ / 4 → betaK E x t ≤ 16 * τ := by
    intro t ht_gt ht_le
    have ht_pos : 0 < t := lt_of_le_of_lt (hδ_nn x) ht_gt
    by_cases hbig : r₀ / 20 ≤ t
    · have hBxt : Metric.ball x t ⊆ Metric.ball x₀ r₀ := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z x x₀]
      have hsh := hbeta_shift E x x₀ t r₀ ht_pos hr₀ hxE (hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩) hBxt
      rw [hβE_eq_0] at hsh
      have h40 : 2 * r₀ / t ≤ 40 := by rw [div_le_iff₀ ht_pos]; linarith
      have h1 : (2 * r₀ / t) * betaK K x₀ r₀ ≤ 40 * (τ / (400 * M)) :=
        mul_le_mul h40 hβ_le_τM hβ_nn (by norm_num)
      have h2 : 40 * (τ / (400 * M)) ≤ 16 * τ := by
        calc 40 * (τ / (400 * M)) = τ / (10 * M) := by field_simp [ne_of_gt hM_pos]; ring
          _ ≤ τ / 10 := div_le_div_of_nonneg_left (le_of_lt hτ_pos) (by norm_num) (by linarith)
          _ ≤ 16 * τ := by linarith
      linarith
    · push Not at hbig
      by_cases hx4B : x ∈ ⋃ i : ι, Metric.ball (xB i) (4 * rB i)
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp hx4B
        have hne_k : Nonempty ι := ⟨k⟩
        have hxk_lt : ‖x - xB k‖ < 4 * rB k := by simpa [Metric.mem_ball, dist_eq_norm] using hxk
        -- infDist x U9ᶜ ≥ 5 * rB k ≥ ‖x - xB k‖ + rB k, so δ x = sInf_i (‖x - xB i‖ + rB i) < t!
        have hinf_ge : ‖x - xB k‖ + rB k ≤ Metric.infDist x U9ᶜ := by
          have hU9c_ne : U9ᶜ.Nonempty := by
            refine ⟨x₀ + (2 * r₀) • ν₀, fun hx => ?_⟩
            obtain ⟨j, hj⟩ := mem_iUnion.mp hx
            have h1 := Metric.mem_ball.mp hj; have h2 := Metric.mem_ball.mp (hrB_props j).1.2
            have h3 := (hrB_props j).2.2.2
            have h4 : dist (x₀ + (2 * r₀) • ν₀) x₀ = 2 * r₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν₀_norm, mul_one]
            linarith [dist_triangle (x₀ + (2 * r₀) • ν₀) (xB j) x₀]
          refine le_trans (show ‖x - xB k‖ + rB k ≤ 5 * rB k by linarith) ?_
          rw [Metric.le_infDist hU9c_ne]
          intro w hw; by_contra hlt; push Not at hlt
          exact hw (mem_iUnion.mpr ⟨k, by
            rw [Metric.mem_ball]; rw [← dist_eq_norm] at hxk_lt
            linarith [dist_triangle w x (xB k), dist_comm x w]⟩)
        have hδ_eq : δ x = sInf ((fun i : ι => ‖x - xB i‖ + rB i) '' Set.univ) := by
          dsimp only [δ]; simp only [hne_k, ↓reduceDIte]
          exact min_eq_left (le_trans (csInf_le ⟨0, by rintro _ ⟨j, _, rfl⟩; linarith [norm_nonneg (x - xB j), (hrB_props j).2.2.1]⟩ ⟨k, trivial, rfl⟩) hinf_ge)
        rw [hδ_eq] at ht_gt
        have hset_ne : ((fun i : ι => ‖x - xB i‖ + rB i) '' Set.univ).Nonempty := ⟨‖x - xB k‖ + rB k, k, trivial, rfl⟩
        obtain ⟨_, ⟨i, _, rfl⟩, hi_lt⟩ := exists_lt_of_csInf_lt hset_ne ht_gt
        have hBsub : Metric.ball x t ⊆ Metric.ball (xB i) (2 * t) := fun z hz => by
          rw [Metric.mem_ball] at hz ⊢
          have hd : dist x (xB i) + rB i < t := by rw [dist_eq_norm]; exact hi_lt
          linarith [dist_triangle z x (xB i), (hrB_props i).2.2.1]
        have hσi_lt_2t : stoppingRadius K E τ τ₁ r₀ (xB i) < 2 * t := by
          have h1 := (hrB_props i).2.1; have h2 := (hrB_props i).2.2.1
          nlinarith [norm_nonneg (x - xB i), hM_ge]
        have hβi := (hpart1 (xB i) (hrB_props i).1 (2 * t) hσi_lt_2t (by linarith)).2
        have hsh := hbeta_shift E x (xB i) t (2 * t) ht_pos (by positivity) hxE
          (hKE ⟨(hrB_props i).1.1, Metric.ball_subset_ball (by linarith) (hrB_props i).1.2⟩) hBsub
        have h4 : 2 * (2 * t) / t = 4 := by field_simp [ne_of_gt ht_pos]; ring
        rw [h4] at hsh
        linarith
      · -- x ∉ ⋃ 4 B_i, so x ∈ K and σ(x) = 0 < t!
        have hxK : x ∈ K := by
          by_contra hxnotK; exact hx4B (hEK_in_4B x ⟨⟨hxE, hxnotK⟩, hx_34⟩)
        have hxB9 : x ∈ Metric.ball x₀ (9 * r₀ / 10) := by rw [Metric.mem_ball]; linarith
        have hσ0 : stoppingRadius K E τ τ₁ r₀ x = 0 := by
          by_contra hne0
          have hσ_nn : 0 ≤ stoppingRadius K E τ τ₁ r₀ x := by
            unfold stoppingRadius; refine le_csInf ⟨r₀ / 10, Or.inr rfl⟩ ?_
            rintro s (⟨hs, _⟩ | rfl); exact le_of_lt hs; positivity
          have hσ_pos : 0 < stoppingRadius K E τ τ₁ r₀ x := lt_of_le_of_ne hσ_nn (Ne.symm hne0)
          have hx_bad : x ∈ badRegion K E τ τ₁ M x₀ r₀ :=
            ⟨by rw [Metric.mem_ball]; linarith, mem_iUnion₂.mpr ⟨x, ⟨hxK, hxB9⟩,
              mem_iUnion.mpr ⟨hσ_pos, Metric.mem_ball_self (mul_pos hM_pos hσ_pos)⟩⟩⟩
          exact hx4B (hbad_sub_union hx_bad)
        have h1 := (hpart1 x ⟨hxK, hxB9⟩ t (by linarith) (by linarith)).2
        linarith
  -- Now r ≤ r₀ / 4, so B(x, r) ⊆ B(x, r₀ / 4) ⊆ B(x₀, r₀)!
  have hBx4_sub : Metric.ball x (r₀ / 4) ⊆ Metric.ball x₀ r₀ := fun z hz => by
    rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z x x₀]
  have hE_sep_4 : Separates E x (r₀ / 4) := by
    have hq : (1 / 4 : ℝ) * r₀ = r₀ / 4 := by ring
    have h1 := ext.ll23_lemma_2_1 E x₀ x r₀ (1 / 4) hr₀ (by norm_num) hE_cl
      (hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩) ⟨hxE, by rw [Metric.mem_ball]; linarith⟩
      (by rw [hq]; exact hBx4_sub) ⟨ν₀, hE_sep⟩
      (by rw [hβE_eq_0]; have : τ / (400 * M) ≤ 1 / 16 := by
            have h1 := le_trans hτ_le10 (by norm_num : (10 : ℝ) ^ (-10 : ℤ) ≤ 1)
            rw [div_le_iff₀ (by positivity)]; linarith
          linarith)
    rwa [hq] at h1
  have h16τ_le : 16 * τ ≤ 1 / 100 := by
    have h10 : (10 : ℝ) ^ (-10 : ℤ) ≤ 1 / 10000 := by norm_num
    have hτ_le10' : τ ≤ 1 / 10000 := le_trans hτ_le10 h10
    linarith
  have hE_sep_r : Separates E x r := by
    have hE_cl4 : IsRelClosedIn (E ∩ Metric.ball x (r₀ / 4)) (Metric.ball x (r₀ / 4)) := by
      obtain ⟨_, FE, hFE, hEF⟩ := hE_cl
      refine ⟨inter_subset_right, FE, hFE, ?_⟩
      rw [hEF, inter_assoc, inter_eq_right.mpr hBx4_sub]
    have hsep_inter : ∀ (S : Set (Euc N)) (s : ℝ), Separates S x s ↔ Separates (S ∩ Metric.ball x s) x s := fun S s => by
      have hdir : ∀ u, betaKDir (S ∩ Metric.ball x s) x s u = betaKDir S x s u := fun u => by
        unfold betaKDir; rw [inter_assoc, inter_self]
      have hbeta : betaK (S ∩ Metric.ball x s) x s = betaK S x s := by
        unfold betaK; congr 1; ext v; simp only [mem_image]
        constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
      have hsdiff : Metric.ball x s \ (S ∩ Metric.ball x s) = Metric.ball x s \ S := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
      constructor <;> (rintro ⟨u, ⟨h1, h2⟩, h3, h4⟩; exact ⟨u, ⟨h1, by simpa [hdir, hbeta] using h2⟩,
        by simpa [hbeta] using h3, by simpa [hbeta, hsdiff] using h4⟩)
    have hβ4 : betaK (E ∩ Metric.ball x (r₀ / 4)) x (r₀ / 4) ≤ 1 / 100 := by
      have hdir : ∀ u, betaKDir (E ∩ Metric.ball x (r₀ / 4)) x (r₀ / 4) u = betaKDir E x (r₀ / 4) u := fun u => by
        unfold betaKDir; rw [inter_assoc, inter_self]
      have hbeta : betaK (E ∩ Metric.ball x (r₀ / 4)) x (r₀ / 4) = betaK E x (r₀ / 4) := by
        unfold betaK; congr 1; ext v; simp only [mem_image]
        constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
      rw [hbeta]
      exact le_trans (hβE_16 (r₀ / 4) (lt_of_lt_of_le hr_gt hr_big) le_rfl) h16τ_le
    have h1 := lemma_6_2_sep_small hN ext (by positivity : 0 < r₀ / 4) hE_cl4
      ⟨hxE, Metric.mem_ball_self (by positivity)⟩ ((hsep_inter E (r₀ / 4)).mp hE_sep_4) hβ4
      ⟨⟨hxE, Metric.mem_ball_self (by positivity)⟩, Metric.mem_ball_self (by positivity)⟩
      (by linarith) subset_rfl hr_pos hr_big fun t ht_lo ht_hi => by
        have hdir : ∀ u, betaKDir (E ∩ Metric.ball x (r₀ / 4)) x t u = betaKDir E x t u := fun u => by
          unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball ht_hi)]
        have hbeta : betaK (E ∩ Metric.ball x (r₀ / 4)) x t = betaK E x t := by
          unfold betaK; congr 1; ext v; simp only [mem_image]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
        rw [hbeta]
        exact le_trans (hβE_16 t (lt_of_lt_of_le hr_gt ht_lo) ht_hi) (by linarith [h16τ_le])
    have h1' := (hsep_inter (E ∩ Metric.ball x (r₀ / 4)) r).mp h1
    rw [inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball hr_big)] at h1'
    exact (hsep_inter E r).mpr h1'
  -- Direct sharp bound: Separates E x r with β := betaK E x r ≤ 1/100 implies betaBil E x r ≤ 2 * β ≤ 32 * τ!
  obtain ⟨νE, hsepE⟩ := hE_sep_r
  have hνE_norm : ‖νE‖ = 1 := by simpa [Metric.mem_sphere] using hsepE.1.1
  set β := betaK E x r
  have hβ_nn' : 0 ≤ β := betaK_nonneg hN hr_pos hxE
  have hβ_16 : β ≤ 16 * τ := hβE_16 r hr_gt hr_big
  have hβ_100 : β ≤ 1 / 100 := le_trans hβ_16 h16τ_le
  have hsup_slab : sSup ((fun y : Euc N => |inner ℝ (y - x) νE|) '' (E ∩ Metric.ball x r)) = β * r := by
    have heq := hsepE.1.2; unfold betaKDir at heq; dsimp only [β]; rw [← heq]; field_simp [ne_of_gt hr_pos]
  have hbdd_slab : BddAbove ((fun y : Euc N => |inner ℝ (y - x) νE|) '' (E ∩ Metric.ball x r)) := by
    refine ⟨r, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    calc |inner ℝ (y - x) νE| ≤ ‖y - x‖ * ‖νE‖ := abs_real_inner_le_norm _ _
      _ ≤ r := by rw [hνE_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hinf_le : ∀ z ∈ hyperplane x νE ∩ Metric.ball x r, Metric.infDist z E ≤ 2 * β * r := by
    intro z ⟨hzP, hzB⟩
    have hz_orth : inner ℝ (z - x) νE = 0 := hzP
    have hz_lt : ‖z - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
    by_cases hβ0 : β = 0
    · -- For every ε ∈ (0, 1/2), pull z in to z' = x + (1 - ε) • (z - x); segment of height ε * r meets E at height 0!
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [hβ0, mul_zero, zero_mul, zero_add]
      let δe := min (ε / (2 * r)) (1 / 4)
      have hδe_pos : 0 < δe := lt_min (by positivity) (by norm_num)
      have hδe_le : δe ≤ 1 / 4 := min_le_right _ _
      let z' := x + (1 - δe) • (z - x)
      have hz'_orth : inner ℝ (z' - x) νE = 0 := by
        dsimp only [z']; rw [add_sub_cancel_left, real_inner_smul_left, hz_orth, mul_zero]
      have hz'_norm : ‖z' - x‖ ≤ (1 - δe) * r := by
        dsimp only [z']; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left (le_of_lt hz_lt) (by linarith)
      have hseg_B : ∀ t : ℝ, |t| ≤ δe * r → z' + t • νE ∈ Metric.ball x r := by
        intro t ht; rw [Metric.mem_ball, dist_eq_norm]
        have hre : (z' + t • νE) - x = (z' - x) + t • νE := by abel
        have hsq : ‖(z' + t • νE) - x‖ ^ 2 = ‖z' - x‖ ^ 2 + t ^ 2 := by
          rw [hre, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one,
              real_inner_smul_right, hz'_orth, mul_zero, sq_abs]; ring
        have h1 : ‖z' - x‖ ^ 2 ≤ ((1 - δe) * r) ^ 2 := by nlinarith [norm_nonneg (z' - x)]
        have h2 : t ^ 2 ≤ (δe * r) ^ 2 := by nlinarith [abs_le.mp ht, abs_nonneg t]
        have h3 : ((1 - δe) * r) ^ 2 + (δe * r) ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
        nlinarith [norm_nonneg ((z' + t • νE) - x)]
      have hex : ∃ t : ℝ, |t| ≤ δe * r ∧ z' + t • νE ∈ E := by
        by_contra hnone; push Not at hnone
        have hp : z' + (δe * r) • νE ∈ polarCapPos x r (β * r) νE := by
          refine ⟨hseg_B (δe * r) (by rw [abs_of_pos (by positivity)]), ?_⟩
          have hre : (z' + (δe * r) • νE) - x = (z' - x) + (δe * r) • νE := by abel
          rw [hre, inner_add_left, hz'_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one, hβ0, zero_mul]
          positivity
        have hn : z' + (-(δe * r)) • νE ∈ polarCapNeg x r (β * r) νE := by
          refine ⟨hseg_B (-(δe * r)) (by rw [abs_neg, abs_of_pos (by positivity)]), ?_⟩
          have hre : (z' + (-(δe * r)) • νE) - x = (z' - x) + (-(δe * r)) • νE := by abel
          rw [hre, inner_add_left, hz'_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one, hβ0, zero_mul]
          linarith [mul_pos hδe_pos hr_pos]
        apply hsepE.2.2 _ hp _ hn
        refine ⟨⟨⟨fun u => z' + ((1 - 2 * (u : ℝ)) * (δe * r)) • νE, by fun_prop⟩,
          by simp, by simp; module⟩, fun u => ?_⟩
        have habs : |(1 - 2 * (u : ℝ)) * (δe * r)| ≤ δe * r := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < δe * r by positivity)]
          have : |1 - 2 * (u : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [u.2.1, u.2.2], by linarith [u.2.1, u.2.2]⟩
          exact mul_le_of_le_one_left (by positivity) this
        exact ⟨hseg_B _ habs, hnone _ habs⟩
      obtain ⟨t, ht_le, hpE⟩ := hex
      have hdist_le : Metric.infDist z E ≤ dist z (z' + t • νE) := Metric.infDist_le_dist_of_mem hpE
      have hzz' : dist z z' ≤ δe * r := by
        rw [dist_eq_norm]
        have hre : z - z' = δe • (z - x) := by dsimp only [z']; module
        rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hδe_pos]
        exact mul_le_mul_of_nonneg_left (le_of_lt hz_lt) (le_of_lt hδe_pos)
      have hz'p : dist z' (z' + t • νE) = |t| := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one]
      have hδe_eps : 2 * (δe * r) ≤ ε := by
        have h1 : δe ≤ ε / (2 * r) := min_le_left _ _
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * r)
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
      linarith [dist_triangle z z' (z' + t • νE)]
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn' (Ne.symm hβ0)
      let z' := x + (1 - β) • (z - x)
      have hz'_orth : inner ℝ (z' - x) νE = 0 := by
        dsimp only [z']; rw [add_sub_cancel_left, real_inner_smul_left, hz_orth, mul_zero]
      have hz'_norm : ‖z' - x‖ ≤ (1 - β) * r := by
        dsimp only [z']; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left (le_of_lt hz_lt) (by linarith)
      have hseg_B : ∀ t : ℝ, |t| ≤ (3 / 2) * β * r → z' + t • νE ∈ Metric.ball x r := by
        intro t ht; rw [Metric.mem_ball, dist_eq_norm]
        have hre : (z' + t • νE) - x = (z' - x) + t • νE := by abel
        have hsq : ‖(z' + t • νE) - x‖ ^ 2 = ‖z' - x‖ ^ 2 + t ^ 2 := by
          rw [hre, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one,
              real_inner_smul_right, hz'_orth, mul_zero, sq_abs]; ring
        have h1 : ‖z' - x‖ ^ 2 ≤ ((1 - β) * r) ^ 2 := by nlinarith [norm_nonneg (z' - x)]
        have h2 : t ^ 2 ≤ ((3 / 2) * β * r) ^ 2 := by nlinarith [abs_le.mp ht, abs_nonneg t]
        have h3 : ((1 - β) * r) ^ 2 + ((3 / 2) * β * r) ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
        nlinarith [norm_nonneg ((z' + t • νE) - x)]
      have hex : ∃ t : ℝ, |t| ≤ (3 / 2) * β * r ∧ z' + t • νE ∈ E := by
        by_contra hnone; push Not at hnone
        have hp : z' + ((3 / 2) * β * r) • νE ∈ polarCapPos x r (β * r) νE := by
          refine ⟨hseg_B ((3 / 2) * β * r) (by rw [abs_of_pos (by positivity)]), ?_⟩
          have hre : (z' + ((3 / 2) * β * r) • νE) - x = (z' - x) + ((3 / 2) * β * r) • νE := by abel
          rw [hre, inner_add_left, hz'_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
          nlinarith
        have hn : z' + (-((3 / 2) * β * r)) • νE ∈ polarCapNeg x r (β * r) νE := by
          refine ⟨hseg_B (-((3 / 2) * β * r)) (by rw [abs_neg, abs_of_pos (by positivity)]), ?_⟩
          have hre : (z' + (-((3 / 2) * β * r)) • νE) - x = (z' - x) + (-((3 / 2) * β * r)) • νE := by abel
          rw [hre, inner_add_left, hz'_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
          nlinarith
        apply hsepE.2.2 _ hp _ hn
        refine ⟨⟨⟨fun u => z' + ((1 - 2 * (u : ℝ)) * ((3 / 2) * β * r)) • νE, by fun_prop⟩,
          by simp, by simp; module⟩, fun u => ?_⟩
        have habs : |(1 - 2 * (u : ℝ)) * ((3 / 2) * β * r)| ≤ (3 / 2) * β * r := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < (3 / 2) * β * r by positivity)]
          have : |1 - 2 * (u : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [u.2.1, u.2.2], by linarith [u.2.1, u.2.2]⟩
          exact mul_le_of_le_one_left (by positivity) this
        exact ⟨hseg_B _ habs, hnone _ habs⟩
      obtain ⟨t, ht_le, hpE⟩ := hex
      have hpB : z' + t • νE ∈ Metric.ball x r := hseg_B t ht_le
      have ht_slab : |t| ≤ β * r := by
        have hdot : inner ℝ ((z' + t • νE) - x) νE = t := by
          have hre : (z' + t • νE) - x = (z' - x) + t • νE := by abel
          rw [hre, inner_add_left, hz'_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
        have hle := le_csSup hbdd_slab ⟨z' + t • νE, ⟨hpE, hpB⟩, rfl⟩
        dsimp only at hle; rw [hdot, hsup_slab] at hle; exact hle
      have hdist_le : Metric.infDist z E ≤ dist z (z' + t • νE) := Metric.infDist_le_dist_of_mem hpE
      have hzz' : dist z z' ≤ β * r := by
        rw [dist_eq_norm]
        have hre : z - z' = β • (z - x) := by dsimp only [z']; module
        rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos]
        exact mul_le_mul_of_nonneg_left (le_of_lt hz_lt) (le_of_lt hβ_pos)
      have hz'p : dist z' (z' + t • νE) = |t| := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one]
      linarith [dist_triangle z z' (z' + t • νE)]
  have hbil_dir : betaBilDir E x r νE ≤ 2 * β := by
    unfold betaBilDir; rw [inv_mul_le_iff₀ hr_pos, hsup_slab]
    refine max_le (by linarith [mul_nonneg hβ_nn' (le_of_lt hr_pos)]) ?_
    refine csSup_le ⟨Metric.infDist x E, x, ⟨by simp [hyperplane], Metric.mem_ball_self hr_pos⟩, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; linarith [hinf_le z hz]
  have hbil_le : betaBil E x r ≤ betaBilDir E x r νE := by
    unfold betaBil; refine csInf_le ⟨0, ?_⟩ ⟨νE, hsepE.1.1, rfl⟩
    rintro _ ⟨u, _, rfl⟩; unfold betaBilDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) (le_trans ?_ (le_max_left _ _))
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x) u|) '' (E ∩ Metric.ball x r)) := by
      refine ⟨r * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x - x) u)) (le_csSup hbdd ⟨x, ⟨hxE, Metric.mem_ball_self hr_pos⟩, rfl⟩)
  linarith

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

set_option maxHeartbeats 1200000 in
/-- **Lemma 7.3 (`lem:good-radii`)**: Good radii `Ξ ⊆ [r₀/2, 3r₀/4]` with complement measure
`≤ r₀/8` and linear-in-`η` wall bound `∑_{i ∈ I(ρ)} (r_i^σ)^{N-1} ≤ C₀ (β_K m_K + η_K) r₀^{N-1}`. -/
theorem lemma_7_3_good_radii {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ) (E : Set (Euc N)),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        h.val r₀ ≤ ext.eps_Ahlf →
        betaK M.K x₀ r₀ + etaK M.K x₀ r₀ ≤ barEpsFlat hN ext →
        IsMinSepExt M.K E x₀ r₀ →
        ∀ (ι : Type) [Countable ι] (xB : ι → Euc N) (rB : ι → ℝ)
          (I_flat I_sep : Set ι) (δ : Euc N → ℝ),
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
          (∀ x, 0 < δ x → ∃ i : ι, x ∈ Metric.ball (xB i) (9 * rB i) ∧ δ x ≤ ‖x - xB i‖ + rB i) →
          ∃ Ξ : Set ℝ, MeasurableSet Ξ ∧ Ξ ⊆ Icc (r₀ / 2) (3 * r₀ / 4) ∧
            volume (Icc (r₀ / 2) (3 * r₀ / 4) \ Ξ) ≤ ENNReal.ofReal (r₀ / 8) ∧
            ∀ ρ ∈ Ξ,
              let Iρ : Set ι := { i | (Metric.ball (xB i) (10 * rB i) ∩ Metric.sphere x₀ ρ).Nonempty }
              let Γρ : Set (Euc N) := ⋃ i ∈ Iρ, Metric.sphere (xB i) (10 * rB i)
              (∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1))) ≤
                ENNReal.ofReal (C₀ *
                  (betaK M.K x₀ r₀ *
                    badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
                   etaK M.K x₀ r₀) * r₀ ^ (N - 1)) ∧
              geomWall E x₀ ρ δ ⊆ (⋃ i ∈ Iρ, Metric.ball (xB i) (10 * rB i)) ∧
              closure Γρ \ Γρ ⊆ Metric.sphere x₀ ρ ∩ M.K := by
  set τ := stopTau hN ext
  set τ₁ := stopTau1 hN ext
  set Mstop := stopM hN ext
  have hτ_pos : 0 < τ := stopTau_pos hN ext
  have hτ₁_pos : 0 < τ₁ := stopTau1_pos hN ext
  have hM_pos : 0 < Mstop := stopM_pos hN ext
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  let C₀ : ℝ := max 1 (160 * max (2 * Mstop * τ⁻¹ * ext.C_Ahlf) (Mstop ^ (N - 1) * τ₁⁻¹))
  refine ⟨C₀, le_max_left _ _, ?_⟩
  intro Ω h M x₀ r₀ E hr₀ hx₀ hB hh hflat hE ι _ xB rB I_flat I_sep δ
    hrB hpair hunion_bad hdisj_I hunion_I hflat_I hsep_I hδ_ball
  obtain ⟨_, _, _, _, _, _, _, hE_diff_fin⟩ := hE.1
  have hβ_nn : 0 ≤ betaK M.K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hη_nn : 0 ≤ etaK M.K x₀ r₀ := etaK_nonneg hr₀
  have hm_nn : 0 ≤ badMass M.K E τ τ₁ Mstop x₀ r₀ := by
    unfold badMass; exact mul_nonneg (zpow_nonneg (le_of_lt hr₀) _) ENNReal.toReal_nonneg
  have hK_fin : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₀) < ⊤ :=
    lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  have hEK_eq : (hausdorffEuc (N - 1) (E \ M.K)).toReal = etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
    have h1 := hE.2
    have hpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow] at h1
    calc (hausdorffEuc (N - 1) (E \ M.K)).toReal
        = ((r₀ ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E \ M.K)).toReal) * r₀ ^ (N - 1) := by
            field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
      _ = etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by rw [h1]
  have hm_eq : (hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀)).toReal =
      badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1) := by
    unfold badMass
    have hpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow]; field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
  have hbad_fin : hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E τ τ₁ Mstop x₀ r₀) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K fun y hy => hy.1)) hK_fin
  -- Step 1: Bound ∑'_{i ∈ I_flat} (rB i)^N and ∑'_{i ∈ I_sep} (rB i)^N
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
    -- betaK M.K (xB i) σi ≤ (2 r₀ / σi) * betaK M.K x₀ r₀
    obtain ⟨ν₀, hν₀⟩ := exists_optimal_normal_betaK hN M.K x₀ r₀ hr₀ hx₀
    have hν₀_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere] using hν₀.1
    have hbdd0 : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν₀|) '' (M.K ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      calc |inner ℝ (z - x₀) ν₀| ≤ ‖z - x₀‖ * ‖ν₀‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ := by rw [hν₀_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hsup0 : sSup ((fun z : Euc N => |inner ℝ (z - x₀) ν₀|) '' (M.K ∩ Metric.ball x₀ r₀)) =
        betaK M.K x₀ r₀ * r₀ := by
      have heq := hν₀.2; unfold betaKDir at heq; rw [← heq]; field_simp [ne_of_gt hr₀]
    have hβi_le : betaK M.K (xB i) σi ≤ (2 * r₀ / σi) * betaK M.K x₀ r₀ := by
      have hdir : betaKDir M.K (xB i) σi ν₀ ≤ (2 * r₀ / σi) * betaK M.K x₀ r₀ := by
        unfold betaKDir; rw [inv_mul_le_iff₀ hσi_pos]
        refine csSup_le ⟨|inner ℝ (xB i - xB i) ν₀|, xB i, ⟨(hrB i).1.1, Metric.mem_ball_self hσi_pos⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
        have h1 : |inner ℝ (y - x₀) ν₀| ≤ betaK M.K x₀ r₀ * r₀ := by
          rw [← hsup0]; exact le_csSup hbdd0 ⟨y, ⟨hyK, hBσ_sub hyB⟩, rfl⟩
        have h2 : |inner ℝ (xB i - x₀) ν₀| ≤ betaK M.K x₀ r₀ * r₀ := by
          rw [← hsup0]; exact le_csSup hbdd0 ⟨xB i, ⟨(hrB i).1.1, hBσ_sub (Metric.mem_ball_self hσi_pos)⟩, rfl⟩
        have htri : |inner ℝ (y - xB i) ν₀| ≤ |inner ℝ (y - x₀) ν₀| + |inner ℝ (xB i - x₀) ν₀| := by
          have : inner ℝ (y - xB i) ν₀ = inner ℝ (y - x₀) ν₀ - inner ℝ (xB i - x₀) ν₀ := by
            rw [← inner_sub_left]; congr 1; abel
          rw [this]; exact abs_sub _ _
        have : σi * ((2 * r₀ / σi) * betaK M.K x₀ r₀) = 2 * (betaK M.K x₀ r₀ * r₀) := by
          field_simp [ne_of_gt hσi_pos]
        linarith
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν₀, hν₀.1, rfl⟩) hdir
      rintro _ ⟨u, _, rfl⟩; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hσi_pos)) ?_
      have hbdd1 : BddAbove ((fun z : Euc N => |inner ℝ (z - xB i) u|) '' (M.K ∩ Metric.ball (xB i) σi)) := by
        refine ⟨σi * ‖u‖, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)) (norm_nonneg u))
      exact le_trans (abs_nonneg (inner ℝ (xB i - xB i) u))
        (le_csSup hbdd1 ⟨xB i, ⟨(hrB i).1.1, Metric.mem_ball_self hσi_pos⟩, rfl⟩)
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
        have h1 := Metric.mem_ball.mp (hrB i.val).1.2
        have h2 := (hrB i.val).2.2.2
        linarith [dist_triangle z (xB i.val) x₀]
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
    have hstep := tsum_ofReal_le_const_mul_measure ((hausdorffEuc (N - 1)).restrict M.K)
      (badRegion M.K E τ τ₁ Mstop x₀ r₀) (fun i : I_flat => xB i.val) (fun i : I_flat => rB i.val)
      ext.C_Ahlf hdisj_sub hsub_bad fun i => by
        rw [Measure.restrict_apply measurableSet_ball, inter_comm]; exact hterm i
    have hbad_meas : MeasurableSet (badRegion M.K E τ τ₁ Mstop x₀ r₀) := by
      have hopen : IsOpen (badRegion M.K E τ τ₁ Mstop x₀ r₀) := by
        unfold badRegion
        exact Metric.isOpen_ball.inter (isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
      exact hopen.measurableSet
    rw [Measure.restrict_apply hbad_meas, inter_comm] at hstep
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
      have hpow_σ : σi ^ (1 - (N : ℤ)) = (σi ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      dsimp only at h1; rw [hpow_σ] at h1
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
  -- Step 2: Tonelli + Markov on [r₀/2, 3r₀/4]
  let Aint : ι → Set ℝ := fun i => Ioo (dist (xB i) x₀ - 10 * rB i) (dist (xB i) x₀ + 10 * rB i)
  let G : ℝ → ℝ≥0∞ := fun t => ∑' i : ι, (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t
  have hG_meas : Measurable G := by
    dsimp only [G]; simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s : Finset ι =>
      Finset.measurable_sum s fun i _ => measurable_const.indicator measurableSet_Ioo
  have hpowN : ∀ x : ℝ, x ^ N = x * x ^ (N - 1) := fun x => by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
  have hint_G : (∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4), G t) ≤
      ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
        (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
        Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
    have hton : (∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4), G t) =
        ∑' i : ι, ∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4),
          (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t :=
      lintegral_tsum fun i => (measurable_const.indicator measurableSet_Ioo).aemeasurable
    have hterm_int : ∀ i : ι,
        (∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4),
          (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t) ≤
        ENNReal.ofReal (20 * (rB i) ^ N) := by
      intro i
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
      have hvol : (volume.restrict (Icc (r₀ / 2) (3 * r₀ / 4))) (Aint i) ≤ ENNReal.ofReal (20 * rB i) := by
        calc (volume.restrict (Icc (r₀ / 2) (3 * r₀ / 4))) (Aint i)
            ≤ volume (Aint i) := Measure.restrict_apply_le _ _
          _ = ENNReal.ofReal ((dist (xB i) x₀ + 10 * rB i) - (dist (xB i) x₀ - 10 * rB i)) := Real.volume_Ioo
          _ = ENNReal.ofReal (20 * rB i) := by congr 1; ring
      calc ENNReal.ofReal ((rB i) ^ (N - 1)) * (volume.restrict (Icc (r₀ / 2) (3 * r₀ / 4))) (Aint i)
          ≤ ENNReal.ofReal ((rB i) ^ (N - 1)) * ENNReal.ofReal (20 * rB i) :=
            mul_le_mul_of_nonneg_left hvol zero_le
        _ = ENNReal.ofReal (20 * (rB i) ^ N) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt (hrB i).2.2.1) _), hpowN (rB i)]; congr 1; ring
    have hsplit : ∑' i : ι, ENNReal.ofReal (20 * (rB i) ^ N) =
        (∑' i : I_flat, ENNReal.ofReal (20 * (rB i.val) ^ N)) +
        (∑' i : I_sep, ENNReal.ofReal (20 * (rB i.val) ^ N)) := by
      have hsep_eq : I_sep = I_flatᶜ := by
        ext i; simp only [mem_compl_iff]
        constructor
        · intro hi hfl; exact Set.disjoint_left.mp hdisj_I hfl hi
        · intro hnfl
          have : i ∈ I_flat ∪ I_sep := by rw [hunion_I]; trivial
          exact this.resolve_left hnfl
      rw [hsep_eq, tsum_subtype I_flat (fun i => ENNReal.ofReal (20 * (rB i) ^ N)),
          tsum_subtype I_flatᶜ (fun i => ENNReal.ofReal (20 * (rB i) ^ N)), ← tsum_add]
      refine tsum_congr fun i => ?_
      by_cases hi : i ∈ I_flat <;> simp [hi]
    have hflat_N : (∑' i : I_flat, ENNReal.ofReal (20 * (rB i.val) ^ N)) ≤
        ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
          (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀)) * r₀ ^ N) := by
      have hterm : ∀ i : I_flat, ENNReal.ofReal (20 * (rB i.val) ^ N) ≤
          ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
            ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
        intro i
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hpowN (rB i.val)]
        have h1 := hflat_rad i.val i.2
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hrB i.val).2.2.1) (N - 1))
        linarith
      calc (∑' i : I_flat, ENNReal.ofReal (20 * (rB i.val) ^ N))
          ≤ ∑' i : I_flat, ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
              ENNReal.ofReal ((rB i.val) ^ (N - 1)) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
              ∑' i : I_flat, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * betaK M.K x₀ r₀ * r₀)) *
              ENNReal.ofReal (ext.C_Ahlf * badMass M.K E τ τ₁ Mstop x₀ r₀ * r₀ ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left hflat_sum zero_le
        _ = ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
              (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀)) * r₀ ^ N) := by
            rw [← ENNReal.ofReal_mul (by positivity), hpowN r₀]; congr 1; ring
    have hsep_N : (∑' i : I_sep, ENNReal.ofReal (20 * (rB i.val) ^ N)) ≤
        ENNReal.ofReal (20 * (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
      have hterm : ∀ i : I_sep, ENNReal.ofReal (20 * (rB i.val) ^ N) ≤
          ENNReal.ofReal (20 * r₀) * ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
        intro i
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hpowN (rB i.val)]
        have h1 : rB i.val ≤ r₀ := by linarith [(hrB i.val).2.2.2]
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hrB i.val).2.2.1) (N - 1))
        linarith
      calc (∑' i : I_sep, ENNReal.ofReal (20 * (rB i.val) ^ N))
          ≤ ∑' i : I_sep, ENNReal.ofReal (20 * r₀) * ENNReal.ofReal ((rB i.val) ^ (N - 1)) :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (20 * r₀) * ∑' i : I_sep, ENNReal.ofReal ((rB i.val) ^ (N - 1)) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (20 * r₀) * ENNReal.ofReal (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀ * r₀ ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left hsep_sum zero_le
        _ = ENNReal.ofReal (20 * (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
            rw [← ENNReal.ofReal_mul (by positivity), hpowN r₀]; congr 1; ring
    calc (∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4), G t)
        = ∑' i : ι, ∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4),
            (Aint i).indicator (fun _ => ENNReal.ofReal ((rB i) ^ (N - 1))) t := hton
      _ ≤ ∑' i : ι, ENNReal.ofReal (20 * (rB i) ^ N) := tsum_le_tsum hterm_int
      _ = (∑' i : I_flat, ENNReal.ofReal (20 * (rB i.val) ^ N)) +
          (∑' i : I_sep, ENNReal.ofReal (20 * (rB i.val) ^ N)) := hsplit
      _ ≤ ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
            (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀)) * r₀ ^ N) +
          ENNReal.ofReal (20 * (Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) :=
          add_le_add hflat_N hsep_N
      _ = ENNReal.ofReal (20 * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
            (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
            Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) * r₀ ^ N) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  let Bval : ℝ := C₀ * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) * r₀ ^ (N - 1)
  have hBval_nn : 0 ≤ Bval := by dsimp only [Bval]; positivity
  let Ξ : Set ℝ := { ρ ∈ Icc (r₀ / 2) (3 * r₀ / 4) | G ρ ≤ ENNReal.ofReal Bval }
  have hΞ_meas : MeasurableSet Ξ := measurableSet_Icc.inter (measurableSet_le hG_meas measurable_const)
  have hΞ_sub : Ξ ⊆ Icc (r₀ / 2) (3 * r₀ / 4) := fun _ h => h.1
  have hΞ_compl : volume (Icc (r₀ / 2) (3 * r₀ / 4) \ Ξ) ≤ ENNReal.ofReal (r₀ / 8) := by
    have hcomp_eq : Icc (r₀ / 2) (3 * r₀ / 4) \ Ξ = { ρ ∈ Icc (r₀ / 2) (3 * r₀ / 4) | ENNReal.ofReal Bval < G ρ } := by
      ext ρ; simp only [Ξ, Set.mem_sdiff, mem_ofPred_eq, not_and, not_le]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
    have hC0_ge1 : 160 * (2 * Mstop * τ⁻¹ * ext.C_Ahlf) ≤ C₀ :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (le_max_right _ _)
    have hC0_ge2 : 160 * (Mstop ^ (N - 1) * τ₁⁻¹) ≤ C₀ :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (le_max_right _ _)
    have hint_le_B : (∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4), G t) ≤ ENNReal.ofReal (r₀ / 8 * Bval) := by
      refine le_trans hint_G (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [Bval]; rw [hpowN r₀]
      have h1 : 20 * (2 * Mstop * τ⁻¹ * ext.C_Ahlf *
          (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀) +
          Mstop ^ (N - 1) * τ₁⁻¹ * etaK M.K x₀ r₀) ≤
          (1 / 8 : ℝ) * C₀ * (betaK M.K x₀ r₀ * badMass M.K E τ τ₁ Mstop x₀ r₀ + etaK M.K x₀ r₀) := by
        nlinarith [mul_nonneg hβ_nn hm_nn]
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r₀ * r₀ ^ (N - 1))
      linarith
    by_cases hB0 : Bval = 0
    · rw [hB0, mul_zero, ENNReal.ofReal_zero] at hint_le_B
      have hG0 : (∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4), G t) = 0 := le_antisymm hint_le_B zero_le
      have hae0 := (lintegral_eq_zero_iff hG_meas).mp hG0
      have hnull : (volume.restrict (Icc (r₀ / 2) (3 * r₀ / 4))) { ρ | G ρ ≠ 0 } = 0 :=
        ae_iff.mp hae0
      rw [hcomp_eq, hB0, ENNReal.ofReal_zero]
      have hvol0 : volume { ρ ∈ Icc (r₀ / 2) (3 * r₀ / 4) | 0 < G ρ } = 0 := by
        have h1 : { ρ ∈ Icc (r₀ / 2) (3 * r₀ / 4) | 0 < G ρ } = { ρ | 0 < G ρ } ∩ Icc (r₀ / 2) (3 * r₀ / 4) := by
          ext ρ; simp [and_comm]
        rw [h1, ← Measure.restrict_apply (measurableSet_lt measurable_const hG_meas)]
        exact measure_mono_null (fun ρ h => ne_of_gt h) hnull
      rw [hvol0]; exact zero_le
    · have hB_pos : 0 < Bval := lt_of_le_of_ne hBval_nn (Ne.symm hB0)
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Icc (r₀ / 2) (3 * r₀ / 4)))
        hG_meas.aemeasurable (ENNReal.ofReal Bval)
      have hle_set : volume (Icc (r₀ / 2) (3 * r₀ / 4) \ Ξ) ≤
          (volume.restrict (Icc (r₀ / 2) (3 * r₀ / 4))) { ρ | ENNReal.ofReal Bval ≤ G ρ } := by
        rw [hcomp_eq, Measure.restrict_apply (measurableSet_le measurable_const hG_meas)]
        exact measure_mono fun ρ ⟨h1, h2⟩ => ⟨le_of_lt h2, h1⟩
      have hmul_le : ENNReal.ofReal Bval * volume (Icc (r₀ / 2) (3 * r₀ / 4) \ Ξ) ≤
          ENNReal.ofReal Bval * ENNReal.ofReal (r₀ / 8) := by
        calc ENNReal.ofReal Bval * volume (Icc (r₀ / 2) (3 * r₀ / 4) \ Ξ)
            ≤ ENNReal.ofReal Bval *
                (volume.restrict (Icc (r₀ / 2) (3 * r₀ / 4))) { ρ | ENNReal.ofReal Bval ≤ G ρ } :=
              mul_le_mul_of_nonneg_left hle_set zero_le
          _ ≤ ∫⁻ t in Icc (r₀ / 2) (3 * r₀ / 4), G t := hmarkov
          _ ≤ ENNReal.ofReal (r₀ / 8 * Bval) := hint_le_B
          _ = ENNReal.ofReal Bval * ENNReal.ofReal (r₀ / 8) := by
              rw [mul_comm, ENNReal.ofReal_mul (le_of_lt hB_pos)]
      have hinv := mul_le_mul_of_nonneg_left hmul_le (a := (ENNReal.ofReal Bval)⁻¹) zero_le
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hB_pos).ne' ENNReal.ofReal_ne_top, one_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hB_pos).ne' ENNReal.ofReal_ne_top, one_mul] at hinv
      exact hinv
  refine ⟨Ξ, hΞ_meas, hΞ_sub, hΞ_compl, ?_⟩
  intro ρ hρ Iρ Γρ
  -- (a) Wall sum bound for ρ ∈ Ξ
  have hsum_bd : (∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1))) ≤ ENNReal.ofReal Bval := by
    have hIρ_sub : ∀ i : ι, i ∈ Iρ → ρ ∈ Aint i := by
      intro i ⟨y, hyB, hyS⟩
      have hdy : dist y x₀ = ρ := Metric.mem_sphere.mp hyS
      have hdi : dist y (xB i) < 10 * rB i := Metric.mem_ball.mp hyB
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
  -- (b) Wall inclusion geomWall E x₀ ρ δ ⊆ ⋃ i ∈ Iρ, B(xB i, 10 * rB i)
  have hwall_sub : geomWall E x₀ ρ δ ⊆ ⋃ i ∈ Iρ, Metric.ball (xB i) (10 * rB i) := by
    intro y hy
    obtain ⟨x, _, hy'⟩ := mem_iUnion₂.mp hy
    obtain ⟨⟨w, hwB, hwS⟩, hyB⟩ := mem_iUnion.mp hy'
    have hδ_pos : 0 < δ x := by
      by_contra hle; push Not at hle
      have : dist y x < 10 * (δ x / 100000) := Metric.mem_ball.mp hyB
      linarith [dist_nonneg (x := y) (y := x)]
    obtain ⟨i, hxi, hδ_le⟩ := hδ_ball x hδ_pos
    have hxi_lt : dist x (xB i) < 9 * rB i := Metric.mem_ball.mp hxi
    have hδ_lt10 : δ x < 10 * rB i := by rw [← dist_eq_norm] at hδ_le; linarith
    have hi_Iρ : i ∈ Iρ := by
      refine ⟨w, ?_, hwS⟩
      rw [Metric.mem_ball] at hwB ⊢
      linarith [dist_triangle w x (xB i)]
    refine mem_iUnion₂.mpr ⟨i, hi_Iρ, ?_⟩
    rw [Metric.mem_ball] at hyB ⊢
    linarith [dist_triangle y x (xB i)]
  -- (c) Closure relation closure Γρ \ Γρ ⊆ sphere x₀ ρ ∩ M.K
  have hcl_sub : closure Γρ \ Γρ ⊆ Metric.sphere x₀ ρ ∩ M.K := by
    intro z ⟨hz_cl, hz_not⟩
    -- Every ε > 0 gives i ∈ Iρ with dist z (xB i) < ε and rB i < ε
    have hnear : ∀ ε : ℝ, 0 < ε → ∃ i ∈ Iρ, dist z (xB i) < ε ∧ rB i < ε := by
      intro ε hε
      let δr := min (ε / 22) (r₀ / 200)
      have hδr_pos : 0 < δr := lt_min (by positivity) (by positivity)
      -- Only finitely many i ∈ Iρ have rB i ≥ δr (because ∑'_{i ∈ Iρ} (rB i)^(N-1) ≤ Bval < ⊤)!
      let Big : Set Iρ := { i : Iρ | δr ≤ rB i.val }
      have hBig_fin : Big.Finite := by
        by_contra hinf
        have hM_nat : ∃ F : Finset Iρ, (F : Set Iρ) ⊆ Big ∧
            (F.card : ℝ) * δr ^ (N - 1) > Bval := by
          let Mnat : ℕ := Nat.floor (Bval / δr ^ (N - 1)) + 1
          obtain ⟨F, hF_sub, hF_card⟩ := (Set.Infinite.exists_subset_card_eq hinf Mnat)
          refine ⟨F, hF_sub, ?_⟩
          rw [hF_card]
          have h1 : Bval / δr ^ (N - 1) < (Mnat : ℝ) := by dsimp only [Mnat]; push_cast; exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ (pow_pos hδr_pos (N - 1))).mp h1; linarith
        obtain ⟨F, hF_sub, hF_gt⟩ := hM_nat
        have hsum_F : ENNReal.ofReal ((F.card : ℝ) * δr ^ (N - 1)) ≤ ∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := by
          calc ENNReal.ofReal ((F.card : ℝ) * δr ^ (N - 1))
              = ∑ _i ∈ F, ENNReal.ofReal (δr ^ (N - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ ∑ i ∈ F, ENNReal.ofReal ((rB i.val) ^ (N - 1)) :=
                Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_of_lt hδr_pos) (hF_sub hi) _)
            _ ≤ ∑' i : Iρ, ENNReal.ofReal ((rB i.val) ^ (N - 1)) := sum_le_tsum F
        have hle_B := le_trans hsum_F hsum_bd
        have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_B
        rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hBval_nn] at hreal
        linarith
      -- Closed union of the finitely many Big spheres does NOT contain z (since z ∉ Γρ)
      let Γbig : Set (Euc N) := ⋃ i ∈ Big, Metric.sphere (xB i.val) (10 * rB i.val)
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
      have hδr_le : δr ≤ ε / 22 := min_le_left _ _
      have hs'_le : s' ≤ ε / 2 := min_le_right _ _
      refine ⟨i, hi_Iρ, ?_, by linarith⟩
      have hdy : dist y (xB i) = 10 * rB i := Metric.mem_sphere.mp hyS
      linarith [dist_triangle z y (xB i)]
    refine ⟨?_, ?_⟩
    · -- z ∈ sphere x₀ ρ (closed!)
      rw [← isClosed_sphere.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨i, ⟨w, hwB, hwS⟩, hzx, hri⟩ := hnear (ε / 12) (by positivity)
      refine ⟨w, hwS, ?_⟩
      have hdw : dist w (xB i) < 10 * rB i := Metric.mem_ball.mp hwB
      linarith [dist_triangle z (xB i) w, dist_comm w (xB i)]
    · -- z ∈ M.K (since xB i ∈ M.K ∩ B(x₀, 9 r₀ / 10) and M.K is relatively closed in Ω)
      obtain ⟨_, FK, hFK_cl, hKF⟩ := M.hK_closed
      have hz_FK : z ∈ FK := by
        rw [← hFK_cl.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨i, _, hzx, _⟩ := hnear ε hε
        exact ⟨xB i, (hKF ▸ (hrB i).1.1).1, hzx⟩
      have hz_B : z ∈ Metric.ball x₀ r₀ := by
        -- dist z x₀ = ρ ≤ 3 r₀ / 4 < r₀
        have hz_sph : dist z x₀ = ρ := by
          have : z ∈ Metric.sphere x₀ ρ := by
            rw [← isClosed_sphere.closure_eq, Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨i, ⟨w, hwB, hwS⟩, hzx, hri⟩ := hnear (ε / 12) (by positivity)
            refine ⟨w, hwS, ?_⟩
            have hdw : dist w (xB i) < 10 * rB i := Metric.mem_ball.mp hwB
            linarith [dist_triangle z (xB i) w, dist_comm w (xB i)]
          exact Metric.mem_sphere.mp this
        rw [Metric.mem_ball, hz_sph]; linarith [hρ.1.2]
      exact hKF.symm ▸ ⟨hz_FK, hB hz_B⟩
  exact ⟨hsum_bd, hwall_sub, hcl_sub⟩

/-- Any set `S ⊆ ℝ^N` (`N ≥ 2`) with finite `(N - 1)`-dimensional Hausdorff measure is `L^N`-null. -/
theorem volume_eq_zero_of_hausdorff_lt_top {N : ℕ} (hN : 2 ≤ N) {S : Set (Euc N)}
    (hS : hausdorffEuc (N - 1) S < ⊤) : volume S = 0 := by
  have hN1 : N - 1 ≠ 0 := by omega
  have hvol_pos : 0 < unitBallVol (N - 1) := by
    unfold unitBallVol; simp only [hN1, ↓reduceIte]
    exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
      (ne_of_lt measure_ball_lt_top)
  have hcoeff_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hμH_lt : μH[((N - 1 : ℕ) : ℝ)] S < ⊤ := by
    unfold hausdorffEuc at hS
    simp only [hN1, ↓reduceIte, smul_apply, smul_eq_mul] at hS
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hcoeff_pos.ne'] at hS
    exact lt_irrefl ⊤ hS
  have hμHN : μH[(N : ℝ)] S = 0 := by
    have hlt : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by
      have : N - 1 < N := by omega
      exact_mod_cast this
    rcases Measure.hausdorffMeasure_zero_or_top hlt S with h0 | htop
    · exact h0
    · exact absurd htop (ne_of_lt hμH_lt)
  -- Push forward via the 1-Lipschitz measure-preserving equivalence Euc N ≃ (Fin N → ℝ)
  let e := EuclideanSpace.equiv (Fin N) ℝ
  have hlip : LipschitzWith 1 e := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i =>
      PiLp.norm_apply_le (x - y) i
  have hμH_img : μH[(N : ℝ)] (e '' S) = 0 := by
    have hle := hlip.hausdorffMeasure_image_le (d := (N : ℝ)) (Nat.cast_nonneg N) S
    rw [hμHN, mul_zero] at hle
    exact le_antisymm hle zero_le
  have hvol_img : volume (e '' S) = 0 := by
    have hpi : (μH[(Fintype.card (Fin N) : ℝ)] : Measure (Fin N → ℝ)) = volume := hausdorffMeasure_pi_real
    rw [Fintype.card_fin] at hpi
    rwa [← hpi]
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin N → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin N)
  have hpre : (@WithLp.toLp 2 (Fin N → ℝ)) ⁻¹' S = e '' S := by
    ext f; simp only [mem_preimage, mem_image, e]
    constructor
    · intro hf; exact ⟨WithLp.toLp 2 f, hf, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin N → ℝ)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph.measurableEmbedding
  rw [← hmp.measure_preimage_emb hemb, hpre, hvol_img]

/-- Uniqueness of weak gradients on overlapping open sets: if `u₁ ∈ W^{1,2}_{loc}(U₁)`,
`u₂ ∈ W^{1,2}_{loc}(U₂)`, and `u₁ = u₂` a.e. on an open set `V ⊆ U₁ ∩ U₂`, then
`weakGrad u₁ U₁ = weakGrad u₂ U₂` a.e. on `V`. -/
theorem weakGrad_eq_ae_on_open {N : ℕ} {u₁ u₂ : Euc N → Euc N} {U₁ U₂ V : Set (Euc N)}
    (hV : IsOpen V) (hV1 : V ⊆ U₁) (hV2 : V ⊆ U₂)
    (hu1 : InW12Loc u₁ U₁) (hu2 : InW12Loc u₂ U₂)
    (hae : ∀ᵐ x ∂(volume.restrict V), u₁ x = u₂ x) :
    ∀ᵐ x ∂(volume.restrict V), weakGrad u₁ U₁ x = weakGrad u₂ U₂ x := by
  have hG1 : HasWeakDerivOn u₁ (weakGrad u₁ U₁) U₁ := by
    unfold weakGrad; simp only [hu1, ↓reduceDIte]; exact (Classical.choose_spec hu1).1
  have hG2 : HasWeakDerivOn u₂ (weakGrad u₂ U₂) U₂ := by
    unfold weakGrad; simp only [hu2, ↓reduceDIte]; exact (Classical.choose_spec hu2).1
  have hentry : ∀ i j : Fin N, ∀ᵐ x ∂volume, x ∈ V → weakGrad u₁ U₁ x i j - weakGrad u₂ U₂ x i j = 0 := by
    intro i j
    refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => weakGrad u₁ U₁ x i j - weakGrad u₂ U₂ x i j)
      (((hG1.2.1 i j).mono_set hV1).sub ((hG2.2.1 i j).mono_set hV2)) fun φ hφ_cd hφ_cs hφ_sub => ?_
    have htest1 : IsSmoothTestFun U₁ φ := ⟨hφ_cd, hφ_cs, hφ_sub.trans hV1⟩
    have htest2 : IsSmoothTestFun U₂ φ := ⟨hφ_cd, hφ_cs, hφ_sub.trans hV2⟩
    have hfderiv_zero : ∀ x ∉ V, fderiv ℝ φ x = 0 := fun x hx => by
      have hxnot : x ∉ tsupport φ := fun h => hx (hφ_sub h)
      have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hzero : ∀ y ∈ (tsupport φ)ᶜ, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
      have hhas : HasFDerivAt φ 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hxnot) hzero)
      exact hhas.fderiv
    have hφ_zero : ∀ x ∉ V, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφ_sub h)
    have hG1_int : Integrable (fun x => φ x • weakGrad u₁ U₁ x i j) volume := by
      have h1 : IntegrableOn (fun x => weakGrad u₁ U₁ x i j) (tsupport φ) volume :=
        (hG1.2.1 i j).integrableOn_compact_subset (hφ_sub.trans hV1) hφ_cs
      have h2 : IntegrableOn (fun x => φ x • weakGrad u₁ U₁ x i j) (tsupport φ) volume := by
        simpa only [smul_eq_mul, mul_comm] using h1.smul_continuousOn (hφ_cd.continuous.continuousOn) hφ_cs
      refine (integrableOn_iff_integrable_of_support_subset ?_).mp h2
      intro x hx; by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
    have hG2_int : Integrable (fun x => φ x • weakGrad u₂ U₂ x i j) volume := by
      have h1 : IntegrableOn (fun x => weakGrad u₂ U₂ x i j) (tsupport φ) volume :=
        (hG2.2.1 i j).integrableOn_compact_subset (hφ_sub.trans hV2) hφ_cs
      have h2 : IntegrableOn (fun x => φ x • weakGrad u₂ U₂ x i j) (tsupport φ) volume := by
        simpa only [smul_eq_mul, mul_comm] using h1.smul_continuousOn (hφ_cd.continuous.continuousOn) hφ_cs
      refine (integrableOn_iff_integrable_of_support_subset ?_).mp h2
      intro x hx; by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
    have heq1 : (∫ x, φ x • weakGrad u₁ U₁ x i j) = ∫ x in U₁, weakGrad u₁ U₁ x i j * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U₁)
        (fun x hx => by simp [hφ_zero x (fun h => hx (hV1 h))])]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul, mul_comm])
    have heq2 : (∫ x, φ x • weakGrad u₂ U₂ x i j) = ∫ x in U₂, weakGrad u₂ U₂ x i j * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U₂)
        (fun x hx => by simp [hφ_zero x (fun h => hx (hV2 h))])]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul, mul_comm])
    have hint_sub : (∫ x, φ x • (weakGrad u₁ U₁ x i j - weakGrad u₂ U₂ x i j)) =
        (∫ x, φ x • weakGrad u₁ U₁ x i j) - (∫ x, φ x • weakGrad u₂ U₂ x i j) := by
      simp_rw [smul_sub]
      exact integral_sub hG1_int hG2_int
    rw [hint_sub, heq1, heq2]
    have hw1 := hG1.2.2 φ htest1 i j
    have hw2 := hG2.2.2 φ htest2 i j
    have hu_eq : (∫ x in U₁, u₁ x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
        (∫ x in U₂, u₂ x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
      have h1 : (∫ x in U₁, u₁ x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          ∫ x in V, u₁ x i * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U₁)
              (fun x hx => by simp [hfderiv_zero x (fun h => hx (hV1 h))]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
              (fun x hx => by simp [hfderiv_zero x hx])]
      have h2 : (∫ x in U₂, u₂ x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
          ∫ x in V, u₂ x i * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U₂)
              (fun x hx => by simp [hfderiv_zero x (fun h => hx (hV2 h))]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
              (fun x hx => by simp [hfderiv_zero x hx])]
      rw [h1, h2]
      refine setIntegral_congr_ae hV.measurableSet ?_
      filter_upwards [(ae_restrict_iff' hV.measurableSet).mp hae] with x hx hxV
      rw [hx hxV]
    linarith
  have hall : ∀ᵐ x ∂volume, x ∈ V → ∀ i j : Fin N, weakGrad u₁ U₁ x i j = weakGrad u₂ U₂ x i j := by
    have h1 := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N => hentry i j
    filter_upwards [h1] with x hx hxV i j
    linarith [hx i j hxV]
  rw [ae_restrict_iff' hV.measurableSet]
  filter_upwards [hall] with x hx hxV
  ext i j; exact hx hxV i j

/-- **Lemma 7.4 (`lem:comp-transfer`)**: Competitor transfer `(u, K) ↔ (u, E)` via sphere gluing
on a null sphere `∂B(x₀, r^*)` (`r^* ∈ (9 r₀ / 10, r₀)`). -/
theorem lemma_7_4_comp_transfer {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (_ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x₀ : Euc N} {r₀ : ℝ} {E : Set (Euc N)}
    (hr₀ : 0 < r₀) (_hx₀ : x₀ ∈ M.K) (hB : Metric.ball x₀ r₀ ⊆ Ω)
    (_hβ : betaK M.K x₀ r₀ ≤ 1 / 2)
    (hK_fin : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₀) < ⊤)
    (hE : IsMinSepExt M.K E x₀ r₀)
    (v : Euc N → Euc N) (G : Set (Euc N))
    (hG_cl : IsRelClosedIn G (Metric.ball x₀ r₀))
    (hv_w12 : InW12Loc v (Metric.ball x₀ r₀ \ G))
    (hv_eq : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r₀ \ (E ∪ Metric.ball x₀ (9 * r₀ / 10)))),
      v y = M.u y)
    (hG_eq : G \ Metric.ball x₀ (9 * r₀ / 10) = E \ Metric.ball x₀ (9 * r₀ / 10))
    (hv_int : IntegrableOn (fun y => frobNormSq (symGrad v (Metric.ball x₀ r₀ \ G) y))
      (Metric.ball x₀ r₀ \ G) volume)
    (hG_fin : hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ r₀) < ⊤) :
    (∫ y in Metric.ball x₀ r₀ \ E, elasticDensity CE M.u (Ω \ M.K) y) +
      (hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀)).toReal ≤
    (∫ y in Metric.ball x₀ r₀ \ G, elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) +
      (hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ r₀)).toReal +
      etaK M.K x₀ r₀ * r₀ ^ (N - 1) + h.val r₀ * r₀ ^ (N - 1) := by
  obtain ⟨ν, _, hE_cl, _, hKE, _, _, hE_diff_fin⟩ := hE.1
  have hE_fin : hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀) < ⊤ := by
    have hsub : E ∩ Metric.ball x₀ r₀ ⊆ (M.K ∩ Metric.ball x₀ r₀) ∪ (E \ M.K) := fun y ⟨hyE, hyB⟩ => by
      by_cases hyK : y ∈ M.K; exact Or.inl ⟨hyK, hyB⟩; exact Or.inr ⟨hyE, hyK⟩
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hK_fin, hE_diff_fin⟩)
  -- Pick null sphere radius rStar ∈ (9 r₀ / 10, r₀) with H^{N-1}(E ∩ sphere x₀ rStar) = 0
  obtain ⟨rStar, hrStar_in, hE_sph0⟩ := exists_null_sphere_radius hr₀ hE_fin
  have hrStar_pos : 0 < rStar := by linarith [hrStar_in.1]
  let ρ : ℝ := (rStar + r₀) / 2
  have hρ_gt : rStar < ρ := by dsimp only [ρ]; linarith [hrStar_in.2]
  have hρ_lt : ρ < r₀ := by dsimp only [ρ]; linarith [hrStar_in.2]
  have hρ_pos : 0 < ρ := lt_trans hrStar_pos hρ_gt
  have hρ_closed : Metric.closedBall x₀ ρ ⊆ Ω :=
    (Metric.closedBall_subset_ball hρ_lt).trans hB
  -- Define glued competitor (w, L) in Ω
  let L : Set (Euc N) := (G ∩ Metric.closedBall x₀ rStar) ∪ (M.K \ Metric.ball x₀ rStar)
  let w : Euc N → Euc N := fun y => if y ∈ Metric.ball x₀ rStar then v y else M.u y
  have hL_cl : IsRelClosedIn L Ω := by
    obtain ⟨hG_sub, FG, hFG_cl, hGF⟩ := hG_cl
    obtain ⟨hK_sub, FK, hFK_cl, hKF⟩ := M.hK_closed
    refine ⟨fun y hy => hy.elim (fun h => hB (hG_sub h.1)) (fun h => hK_sub h.1),
      (FG ∩ Metric.closedBall x₀ rStar) ∪ (FK \ Metric.ball x₀ rStar),
      (hFG_cl.inter isClosed_closedBall).union (hFK_cl.inter Metric.isOpen_ball.isClosed_compl), ?_⟩
    ext y; simp only [L, mem_inter_iff, mem_union, Set.mem_sdiff, hGF, hKF]
    have hc_sub : Metric.closedBall x₀ rStar ⊆ Metric.ball x₀ r₀ := Metric.closedBall_subset_ball hrStar_in.2
    constructor
    · rintro (⟨⟨hy1, hy2⟩, hy3⟩ | ⟨⟨hy1, hy2⟩, hy3⟩)
      · exact ⟨Or.inl ⟨hy1, hy3⟩, hB hy2⟩
      · exact ⟨Or.inr ⟨hy1, hy3⟩, hy2⟩
    · rintro ⟨(⟨hy1, hy3⟩ | ⟨hy1, hy3⟩), hyΩ⟩
      · exact Or.inl ⟨⟨hy1, hc_sub hy3⟩, hy3⟩
      · exact Or.inr ⟨⟨hy1, hyΩ⟩, hy3⟩
  -- Open overlap annulus V3 := (B(x₀, r₀) \ closedBall x₀ (9 r₀ / 10)) \ E
  let V3 : Set (Euc N) := (Metric.ball x₀ r₀ \ Metric.closedBall x₀ (9 * r₀ / 10)) \ E
  have hV3_open : IsOpen V3 := by
    obtain ⟨_, FE, hFE_cl, hEF⟩ := hE_cl
    have heq : V3 = (Metric.ball x₀ r₀ \ Metric.closedBall x₀ (9 * r₀ / 10)) \ FE := by
      ext y; simp only [V3, Set.mem_sdiff, hEF, mem_inter_iff]; tauto
    rw [heq]; exact (Metric.isOpen_ball.sdiff isClosed_closedBall).sdiff hFE_cl
  have hG_eq_E_out : ∀ y, y ∉ Metric.ball x₀ (9 * r₀ / 10) → (y ∈ G ↔ y ∈ E) := fun y hy => by
    have := Set.ext_iff.mp hG_eq y
    simp only [Set.mem_sdiff] at this
    exact ⟨fun h => (this.mp ⟨h, hy⟩).1, fun h => (this.mpr ⟨h, hy⟩).1⟩
  have hV3_sub_G : V3 ⊆ Metric.ball x₀ r₀ \ G := fun y ⟨⟨hyB, hyOut⟩, hyNotE⟩ =>
    ⟨hyB, fun hyG => hyNotE ((hG_eq_E_out y (fun h => hyOut (Metric.ball_subset_closedBall h))).mp hyG)⟩
  have hV3_sub_K : V3 ⊆ Ω \ M.K := fun y ⟨⟨hyB, _⟩, hyNotE⟩ =>
    ⟨hB hyB, fun hyK => hyNotE (hKE ⟨hyK, hyB⟩)⟩
  have hv_eq_V3 : ∀ᵐ y ∂(volume.restrict V3), v y = M.u y := by
    have hsub : V3 ⊆ Metric.ball x₀ r₀ \ (E ∪ Metric.ball x₀ (9 * r₀ / 10)) := fun y ⟨⟨hyB, hyOut⟩, hyNotE⟩ =>
      ⟨hyB, fun h => h.elim hyNotE (fun h' => hyOut (Metric.ball_subset_closedBall h'))⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub hv_eq
  have hGv_eq_Gu : ∀ᵐ y ∂(volume.restrict V3),
      weakGrad v (Metric.ball x₀ r₀ \ G) y = weakGrad M.u (Ω \ M.K) y :=
    weakGrad_eq_ae_on_open hV3_open hV3_sub_G hV3_sub_K hv_w12 M.hu_w12 hv_eq_V3
  -- Define glued weak gradient Gw and verify InW12Loc w (Ω \ L)
  let Gv := weakGrad v (Metric.ball x₀ r₀ \ G)
  let Gu := weakGrad M.u (Ω \ M.K)
  let Gw : Euc N → Mat N := fun y => if y ∈ Metric.ball x₀ rStar then Gv y else Gu y
  have hGv_spec : HasWeakDerivOn v Gv (Metric.ball x₀ r₀ \ G) ∧
      ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball x₀ r₀ \ G →
        IntegrableOn (fun x => ‖v x‖ ^ 2) C volume ∧ IntegrableOn (fun x => frobNormSq (Gv x)) C volume := by
    dsimp only [Gv, weakGrad]; simp only [hv_w12, ↓reduceDIte]; exact Classical.choose_spec hv_w12
  have hGu_spec : HasWeakDerivOn M.u Gu (Ω \ M.K) ∧
      ∀ C : Set (Euc N), IsCompact C → C ⊆ Ω \ M.K →
        IntegrableOn (fun x => ‖M.u x‖ ^ 2) C volume ∧ IntegrableOn (fun x => frobNormSq (Gu x)) C volume := by
    dsimp only [Gu, weakGrad]; simp only [M.hu_w12, ↓reduceDIte]; exact Classical.choose_spec M.hu_w12
  let Uin : Set (Euc N) := (Metric.ball x₀ rStar \ G) ∪ V3
  let Uout : Set (Euc N) := ((Ω \ Metric.closedBall x₀ rStar) \ M.K) ∪ V3
  have hUin_sub : Uin ⊆ Metric.ball x₀ r₀ \ G :=
    union_subset (fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hrStar_in.2) hy1, hy2⟩) hV3_sub_G
  have hUout_sub : Uout ⊆ Ω \ M.K :=
    union_subset (fun y ⟨⟨hy1, _⟩, hy2⟩ => ⟨hy1, hy2⟩) hV3_sub_K
  have hw_ae_in : ∀ᵐ y ∂(volume.restrict Uin), w y = v y := by
    have h1 : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ rStar \ G)), w y = v y := by
      rw [ae_restrict_iff' (measurableSet_ball.diff (by
        obtain ⟨_, FG, hFG, hGF⟩ := hG_cl; rw [hGF]; exact hFG.measurableSet.inter measurableSet_ball))]
      exact ae_of_all _ fun y hy => by dsimp only [w]; simp only [hy.1, ↓reduceIte]
    have h2 : ∀ᵐ y ∂(volume.restrict V3), w y = v y := by
      filter_upwards [hv_eq_V3] with y hy
      dsimp only [w]; split_ifs; rfl; exact hy.symm
    exact (ae_restrict_union_iff _ _ _).mpr ⟨h1, h2⟩
  have hw_ae_out : ∀ᵐ y ∂(volume.restrict Uout), w y = M.u y := by
    have h1 : ∀ᵐ y ∂(volume.restrict ((Ω \ Metric.closedBall x₀ rStar) \ M.K)), w y = M.u y := by
      have hmeas : MeasurableSet ((Ω \ Metric.closedBall x₀ rStar) \ M.K) := by
        obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
        rw [hKF]; exact (M.hΩ_open.measurableSet.diff isClosed_closedBall.measurableSet).diff
          (hFK.measurableSet.inter M.hΩ_open.measurableSet)
      rw [ae_restrict_iff' hmeas]
      exact ae_of_all _ fun y ⟨⟨_, hyOut⟩, _⟩ => by
        dsimp only [w]; have hnot : y ∉ Metric.ball x₀ rStar := fun h => hyOut (Metric.ball_subset_closedBall h)
        simp only [hnot, ↓reduceIte]
    have h2 : ∀ᵐ y ∂(volume.restrict V3), w y = M.u y := by
      filter_upwards [hv_eq_V3] with y hy
      dsimp only [w]; split_ifs; exact hy; rfl
    exact (ae_restrict_union_iff _ _ _).mpr ⟨h1, h2⟩
  have hGw_ae_in : ∀ᵐ y ∂(volume.restrict Uin), Gw y = Gv y := by
    have h1 : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ rStar \ G)), Gw y = Gv y := by
      rw [ae_restrict_iff' (measurableSet_ball.diff (by
        obtain ⟨_, FG, hFG, hGF⟩ := hG_cl; rw [hGF]; exact hFG.measurableSet.inter measurableSet_ball))]
      exact ae_of_all _ fun y hy => by dsimp only [Gw]; simp only [hy.1, ↓reduceIte]
    have h2 : ∀ᵐ y ∂(volume.restrict V3), Gw y = Gv y := by
      filter_upwards [hGv_eq_Gu] with y hy
      dsimp only [Gw]; split_ifs; rfl; exact hy.symm
    exact (ae_restrict_union_iff _ _ _).mpr ⟨h1, h2⟩
  have hGw_ae_out : ∀ᵐ y ∂(volume.restrict Uout), Gw y = Gu y := by
    have h1 : ∀ᵐ y ∂(volume.restrict ((Ω \ Metric.closedBall x₀ rStar) \ M.K)), Gw y = Gu y := by
      have hmeas : MeasurableSet ((Ω \ Metric.closedBall x₀ rStar) \ M.K) := by
        obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
        rw [hKF]; exact (M.hΩ_open.measurableSet.diff isClosed_closedBall.measurableSet).diff
          (hFK.measurableSet.inter M.hΩ_open.measurableSet)
      rw [ae_restrict_iff' hmeas]
      exact ae_of_all _ fun y ⟨⟨_, hyOut⟩, _⟩ => by
        dsimp only [Gw]; have hnot : y ∉ Metric.ball x₀ rStar := fun h => hyOut (Metric.ball_subset_closedBall h)
        simp only [hnot, ↓reduceIte]
    have h2 : ∀ᵐ y ∂(volume.restrict V3), Gw y = Gu y := by
      filter_upwards [hGv_eq_Gu] with y hy
      dsimp only [Gw]; split_ifs; exact hy; rfl
    exact (ae_restrict_union_iff _ _ _).mpr ⟨h1, h2⟩
  have hΩL_split : ∀ y ∈ Ω \ L,
      (y ∈ Metric.closedBall x₀ rStar → y ∈ Uin) ∧ (y ∉ Metric.ball x₀ rStar → y ∈ Uout) := by
    intro y ⟨hyΩ, hyNotL⟩
    constructor
    · intro hyCB
      by_cases hyB : y ∈ Metric.ball x₀ rStar
      · exact Or.inl ⟨hyB, fun hyG => hyNotL (Or.inl ⟨hyG, hyCB⟩)⟩
      · right
        have hdist : dist y x₀ = rStar := le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)
        refine ⟨⟨by rw [Metric.mem_ball, hdist]; exact hrStar_in.2,
          by rw [Metric.mem_closedBall, hdist]; exact not_le.mpr hrStar_in.1⟩, fun hyE => ?_⟩
        have hyG : y ∈ G := (hG_eq_E_out y (by rw [Metric.mem_ball, hdist]; exact not_lt.mpr (le_of_lt hrStar_in.1))).mpr hyE
        exact hyNotL (Or.inl ⟨hyG, hyCB⟩)
    · intro hyNotB
      by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
      · right
        have hdist : dist y x₀ = rStar := le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyNotB)
        refine ⟨⟨by rw [Metric.mem_ball, hdist]; exact hrStar_in.2,
          by rw [Metric.mem_closedBall, hdist]; exact not_le.mpr hrStar_in.1⟩, fun hyE => ?_⟩
        have hyG : y ∈ G := (hG_eq_E_out y (by rw [Metric.mem_ball, hdist]; exact not_lt.mpr (le_of_lt hrStar_in.1))).mpr hyE
        exact hyNotL (Or.inl ⟨hyG, hyCB⟩)
      · exact Or.inl ⟨⟨hyΩ, hyCB⟩, fun hyK => hyNotL (Or.inr ⟨hyK, hyNotB⟩)⟩
  have hΩL_open : IsOpen (Ω \ L) := by
    obtain ⟨_, FL, hFL_cl, hLF⟩ := hL_cl
    have heq : Ω \ L = Ω \ FL := by ext y; simp only [Set.mem_sdiff, hLF, mem_inter_iff]; tauto
    rw [heq]; exact M.hΩ_open.sdiff hFL_cl
  have hw_w12 : InW12Loc w (Ω \ L) := by
    refine ⟨Gw, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- LocallyIntegrableOn w (Ω \ L)
      rw [locallyIntegrableOn_iff hΩL_open.isLocallyClosed]
      intro C hC_sub hC_comp
      let C1 := C ∩ Metric.closedBall x₀ rStar
      let C2 := C \ Metric.ball x₀ rStar
      have hC1_sub : C1 ⊆ Uin := fun y ⟨hyC, hyCB⟩ => (hΩL_split y (hC_sub hyC)).1 hyCB
      have hC2_sub : C2 ⊆ Uout := fun y ⟨hyC, hyNotB⟩ => (hΩL_split y (hC_sub hyC)).2 hyNotB
      have hC1_int : IntegrableOn w C1 volume :=
        (hGv_spec.1.1.integrableOn_compact_subset (hC1_sub.trans hUin_sub) (hC_comp.inter_right isClosed_closedBall)).congr_fun_ae
          (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hC1_sub hw_ae_in))
      have hC2_int : IntegrableOn w C2 volume :=
        (hGu_spec.1.1.integrableOn_compact_subset (hC2_sub.trans hUout_sub) (hC_comp.diff Metric.isOpen_ball)).congr_fun_ae
          (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hC2_sub hw_ae_out))
      exact (hC1_int.union hC2_int).mono_set (fun y hy => by
        by_cases h1 : y ∈ Metric.ball x₀ rStar
        · exact Or.inl ⟨hy, Metric.ball_subset_closedBall h1⟩
        · exact Or.inr ⟨hy, h1⟩)
    · -- LocallyIntegrableOn (Gw · i j) (Ω \ L)
      intro i j
      rw [locallyIntegrableOn_iff hΩL_open.isLocallyClosed]
      intro C hC_sub hC_comp
      let C1 := C ∩ Metric.closedBall x₀ rStar
      let C2 := C \ Metric.ball x₀ rStar
      have hC1_sub : C1 ⊆ Uin := fun y ⟨hyC, hyCB⟩ => (hΩL_split y (hC_sub hyC)).1 hyCB
      have hC2_sub : C2 ⊆ Uout := fun y ⟨hyC, hyNotB⟩ => (hΩL_split y (hC_sub hyC)).2 hyNotB
      have hC1_int : IntegrableOn (fun y => Gw y i j) C1 volume :=
        ((hGv_spec.1.2.1 i j).integrableOn_compact_subset (hC1_sub.trans hUin_sub) (hC_comp.inter_right isClosed_closedBall)).congr_fun_ae
          (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hC1_sub hGw_ae_in) fun y hy => by dsimp only; rw [hy])
      have hC2_int : IntegrableOn (fun y => Gw y i j) C2 volume :=
        ((hGu_spec.1.2.1 i j).integrableOn_compact_subset (hC2_sub.trans hUout_sub) (hC_comp.diff Metric.isOpen_ball)).congr_fun_ae
          (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hC2_sub hGw_ae_out) fun y hy => by dsimp only; rw [hy])
      exact (hC1_int.union hC2_int).mono_set (fun y hy => by
        by_cases h1 : y ∈ Metric.ball x₀ rStar
        · exact Or.inl ⟨hy, Metric.ball_subset_closedBall h1⟩
        · exact Or.inr ⟨hy, h1⟩)
    · -- Distributional weak derivative on Ω \ L via a single radial ContDiffBump around sphere x₀ rStar
      intro φ ⟨hφ_cd, hφ_cs, hφ_sub⟩ i j
      let Kφ := tsupport φ
      let Abad := Kφ \ V3
      have hAbad_comp : IsCompact Abad := hφ_cs.diff hV3_open
      have hAbad_disj : ∀ y ∈ Abad, dist y x₀ ≠ rStar := fun y ⟨hyK, hyNotV3⟩ hdist => by
        have hyΩL : y ∈ Ω \ L := hφ_sub hyK
        have hyCB : y ∈ Metric.closedBall x₀ rStar := by rw [Metric.mem_closedBall]; exact le_of_eq hdist
        have hyNotB : y ∉ Metric.ball x₀ rStar := by rw [Metric.mem_ball]; exact not_lt.mpr (le_of_eq hdist.symm)
        rcases (hΩL_split y hyΩL).1 hyCB with h1 | h2
        · exact hyNotB h1.1
        · exact hyNotV3 h2
      have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ε < rStar - 9 * r₀ / 10 ∧ ε < r₀ - rStar ∧
          ∀ y ∈ Abad, ε < |dist y x₀ - rStar| := by
        by_cases hne : Abad.Nonempty
        · have hcont : ContinuousOn (fun y : Euc N => |dist y x₀ - rStar|) Abad :=
            ((continuous_id.dist continuous_const).sub continuous_const).abs.continuousOn
          obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hAbad_comp.exists_isMinOn hne hcont
          have hm_pos : 0 < |dist y₀ x₀ - rStar| := abs_pos.mpr (sub_ne_zero.mpr (hAbad_disj y₀ hy₀_mem))
          let ε := min (min (|dist y₀ x₀ - rStar| / 2) ((rStar - 9 * r₀ / 10) / 2)) ((r₀ - rStar) / 2)
          refine ⟨ε, lt_min (lt_min (by positivity) (by linarith [hrStar_in.1])) (by linarith [hrStar_in.2]),
            lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith [hrStar_in.1]),
            lt_of_le_of_lt (min_le_right _ _) (by linarith [hrStar_in.2]), fun y hy => ?_⟩
          have h1 : ε ≤ |dist y₀ x₀ - rStar| / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          have h2 : |dist y₀ x₀ - rStar| ≤ |dist y x₀ - rStar| := hy₀_min hy
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          let ε := min ((rStar - 9 * r₀ / 10) / 2) ((r₀ - rStar) / 2)
          refine ⟨ε, lt_min (by linarith [hrStar_in.1]) (by linarith [hrStar_in.2]),
            lt_of_le_of_lt (min_le_left _ _) (by linarith [hrStar_in.1]),
            lt_of_le_of_lt (min_le_right _ _) (by linarith [hrStar_in.2]),
            fun y hy => by rw [hne] at hy; exact hy.elim⟩
      obtain ⟨ε, hε_pos, hε_lo, hε_hi, hε_Abad⟩ := hex_ε
      let b : ContDiffBump x₀ := ⟨rStar - ε, rStar + ε, by linarith [hrStar_in.1], by linarith⟩
      let φ1 : Euc N → ℝ := fun y => b y * φ y
      let φ2 : Euc N → ℝ := fun y => (1 - b y) * φ y
      have hφ_sum : ∀ y, φ y = φ1 y + φ2 y := fun y => by dsimp only [φ1, φ2]; ring
      have hφ1_cd : ContDiff ℝ ∞ φ1 := b.contDiff.mul hφ_cd
      have hφ2_cd : ContDiff ℝ ∞ φ2 := (contDiff_const.sub b.contDiff).mul hφ_cd
      have hφ1_cs : HasCompactSupport φ1 := hφ_cs.mul_left
      have hφ2_cs : HasCompactSupport φ2 := hφ_cs.mul_left
      have hφ1_sub_Uin : tsupport φ1 ⊆ Uin := by
        intro y hy
        have hyK : y ∈ Kφ := tsupport_mul_subset_right hy
        have hyB : y ∈ Metric.closedBall x₀ (rStar + ε) := by
          have h1 : y ∈ tsupport b := tsupport_mul_subset_left hy
          rwa [b.tsupport_eq] at h1
        have hdist_le : dist y x₀ ≤ rStar + ε := Metric.mem_closedBall.mp hyB
        by_cases hyV3 : y ∈ V3
        · exact Or.inr hyV3
        · have hgt := hε_Abad y ⟨hyK, hyV3⟩
          have hlt : dist y x₀ < rStar := by
            rcases lt_or_ge (dist y x₀) rStar with hlt | hge
            · exact hlt
            · rw [abs_of_nonneg (by linarith)] at hgt; linarith
          exact (hΩL_split y (hφ_sub hyK)).1 (Metric.ball_subset_closedBall hlt)
      have hφ2_sub_Uout : tsupport φ2 ⊆ Uout := by
        intro y hy
        have hyK : y ∈ Kφ := tsupport_mul_subset_right hy
        have hyNotB : y ∉ Metric.ball x₀ (rStar - ε) := by
          intro hball
          have hzero : ∀ z ∈ Metric.ball x₀ (rStar - ε), φ2 z = 0 := fun z hz => by
            dsimp only [φ2]; rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), sub_self, zero_mul]
          have hdisj : Disjoint (Metric.ball x₀ (rStar - ε)) (Function.support φ2) :=
            Set.disjoint_left.mpr fun z hz hnz => hnz (hzero z hz)
          exact Set.disjoint_left.mp (hdisj.closure_right Metric.isOpen_ball) hball hy
        have hdist_ge : rStar - ε ≤ dist y x₀ := not_lt.mp hyNotB
        by_cases hyV3 : y ∈ V3
        · exact Or.inr hyV3
        · have hgt := hε_Abad y ⟨hyK, hyV3⟩
          have hgt_r : rStar < dist y x₀ := by
            rcases lt_or_ge rStar (dist y x₀) with hlt | hle
            · exact hlt
            · rw [abs_of_nonpos (by linarith)] at hgt; linarith
          exact (hΩL_split y (hφ_sub hyK)).2 (not_lt.mpr (le_of_lt hgt_r))
      have htest1 : IsSmoothTestFun (Metric.ball x₀ r₀ \ G) φ1 := ⟨hφ1_cd, hφ1_cs, hφ1_sub_Uin.trans hUin_sub⟩
      have htest2 : IsSmoothTestFun (Ω \ M.K) φ2 := ⟨hφ2_cd, hφ2_cs, hφ2_sub_Uout.trans hUout_sub⟩
      have hfderiv_zero_off : ∀ (ψ : Euc N → ℝ), ContDiff ℝ ∞ ψ → ∀ x ∉ tsupport ψ, fderiv ℝ ψ x = 0 :=
        fun ψ _ x hx =>
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx)
              fun z hz => image_eq_zero_of_notMem_tsupport hz)).fderiv
      have hfderiv_sum : ∀ y, fderiv ℝ φ y = fderiv ℝ φ1 y + fderiv ℝ φ2 y := fun y => by
        have hfun : φ = φ1 + φ2 := funext hφ_sum
        rw [hfun, fderiv_add (hφ1_cd.differentiable (by simp) y) (hφ2_cd.differentiable (by simp) y)]
      have hlhs1 : (∫ y in Ω \ L, w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) =
          -(∫ y in Ω \ L, Gw y i j * φ1 y) := by
        have h1 : (∫ y in Ω \ L, w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) =
            ∫ y in Uin, w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ L)
                (fun y hy => by simp [hfderiv_zero_off φ1 hφ1_cd y (fun h => hy (hφ_sub (tsupport_mul_subset_right h)))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uin)
                (fun y hy => by simp [hfderiv_zero_off φ1 hφ1_cd y (fun h => hy (hφ1_sub_Uin h))])]
        have h2 : (∫ y in Uin, w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) =
            ∫ y in Uin, v y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1) := by
          refine integral_congr_ae ?_; filter_upwards [hw_ae_in] with y hy; rw [hy]
        have h3 : (∫ y in Uin, v y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) =
            ∫ y in Metric.ball x₀ r₀ \ G, v y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uin)
                (fun y hy => by simp [hfderiv_zero_off φ1 hφ1_cd y (fun h => hy (hφ1_sub_Uin h))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x₀ r₀ \ G)
                (fun y hy => by simp [hfderiv_zero_off φ1 hφ1_cd y (fun h => hy (htest1.2.2 h))])]
        have h4 : (∫ y in Metric.ball x₀ r₀ \ G, Gv y i j * φ1 y) = ∫ y in Uin, Gv y i j * φ1 y := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x₀ r₀ \ G)
                (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (fun h => hy (htest1.2.2 h))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uin)
                (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ1_sub_Uin h))])]
        have h5 : (∫ y in Uin, Gv y i j * φ1 y) = ∫ y in Uin, Gw y i j * φ1 y := by
          refine integral_congr_ae ?_; filter_upwards [hGw_ae_in] with y hy; rw [hy]
        have h6 : (∫ y in Uin, Gw y i j * φ1 y) = ∫ y in Ω \ L, Gw y i j * φ1 y := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uin)
                (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (f := φ1) (fun h => hy (hφ1_sub_Uin h)), mul_zero]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ L)
                (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (f := φ1) (fun h => hy (hφ_sub (tsupport_mul_subset_right h))), mul_zero])]
        rw [h1, h2, h3, hGv_spec.1.2.2 φ1 htest1 i j, h4, h5, h6]
      have hlhs2 : (∫ y in Ω \ L, w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) =
          -(∫ y in Ω \ L, Gw y i j * φ2 y) := by
        have h1 : (∫ y in Ω \ L, w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) =
            ∫ y in Uout, w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ L)
                (fun y hy => by simp [hfderiv_zero_off φ2 hφ2_cd y (fun h => hy (hφ_sub (tsupport_mul_subset_right h)))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uout)
                (fun y hy => by simp [hfderiv_zero_off φ2 hφ2_cd y (fun h => hy (hφ2_sub_Uout h))])]
        have h2 : (∫ y in Uout, w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) =
            ∫ y in Uout, M.u y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1) := by
          refine integral_congr_ae ?_; filter_upwards [hw_ae_out] with y hy; rw [hy]
        have h3 : (∫ y in Uout, M.u y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) =
            ∫ y in Ω \ M.K, M.u y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uout)
                (fun y hy => by simp [hfderiv_zero_off φ2 hφ2_cd y (fun h => hy (hφ2_sub_Uout h))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
                (fun y hy => by simp [hfderiv_zero_off φ2 hφ2_cd y (fun h => hy (htest2.2.2 h))])]
        have h4 : (∫ y in Ω \ M.K, Gu y i j * φ2 y) = ∫ y in Uout, Gu y i j * φ2 y := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K)
                (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (f := φ2) (fun h => hy (htest2.2.2 h)), mul_zero]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uout)
                (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (f := φ2) (fun h => hy (hφ2_sub_Uout h)), mul_zero])]
        have h5 : (∫ y in Uout, Gu y i j * φ2 y) = ∫ y in Uout, Gw y i j * φ2 y := by
          refine integral_congr_ae ?_; filter_upwards [hGw_ae_out] with y hy; rw [hy]
        have h6 : (∫ y in Uout, Gw y i j * φ2 y) = ∫ y in Ω \ L, Gw y i j * φ2 y := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uout)
                (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (f := φ2) (fun h => hy (hφ2_sub_Uout h)), mul_zero]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ L)
                (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (f := φ2) (fun h => hy (hφ_sub (tsupport_mul_subset_right h))), mul_zero])]
        rw [h1, h2, h3, hGu_spec.1.2.2 φ2 htest2 i j, h4, h5, h6]
      -- Integrability of each piece on Ω \ L for integral_add
      have hint_w1 : IntegrableOn (fun y => w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) (Ω \ L) volume := by
        have hv_i : IntegrableOn (fun y => v y i) (tsupport φ1) volume := by
          have h1 := hGv_spec.1.1.integrableOn_compact_subset htest1.2.2 hφ1_cs
          exact ((ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).integrable_comp h1
        have hcont : ContinuousOn (fun y => fderiv ℝ φ1 y (EuclideanSpace.single j 1)) (tsupport φ1) :=
          ((hφ1_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        have h2 : IntegrableOn (fun y => v y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) (tsupport φ1) volume := by
          simpa only [smul_eq_mul] using hv_i.smul_continuousOn hcont hφ1_cs
        have h3 : IntegrableOn (fun y => w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) (tsupport φ1) volume :=
          h2.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hφ1_sub_Uin hw_ae_in)
            fun y hy => by dsimp only; rw [hy])
        exact (integrableOn_iff_integrable_of_support_subset (fun y hy => by
          by_contra hnot; exact hy (by simp [hfderiv_zero_off φ1 hφ1_cd y hnot]))).mp h3 |>.integrableOn
      have hint_w2 : IntegrableOn (fun y => w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) (Ω \ L) volume := by
        have hu_i : IntegrableOn (fun y => M.u y i) (tsupport φ2) volume := by
          have h1 := hGu_spec.1.1.integrableOn_compact_subset htest2.2.2 hφ2_cs
          exact ((ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap).integrable_comp h1
        have hcont : ContinuousOn (fun y => fderiv ℝ φ2 y (EuclideanSpace.single j 1)) (tsupport φ2) :=
          ((hφ2_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        have h2 : IntegrableOn (fun y => M.u y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) (tsupport φ2) volume := by
          simpa only [smul_eq_mul] using hu_i.smul_continuousOn hcont hφ2_cs
        have h3 : IntegrableOn (fun y => w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) (tsupport φ2) volume :=
          h2.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hφ2_sub_Uout hw_ae_out)
            fun y hy => by dsimp only; rw [hy])
        exact (integrableOn_iff_integrable_of_support_subset (fun y hy => by
          by_contra hnot; exact hy (by simp [hfderiv_zero_off φ2 hφ2_cd y hnot]))).mp h3 |>.integrableOn
      have hint_G1 : IntegrableOn (fun y => Gw y i j * φ1 y) (Ω \ L) volume := by
        have h1 : IntegrableOn (fun y => Gv y i j * φ1 y) (tsupport φ1) volume := by
          simpa only [smul_eq_mul] using ((hGv_spec.1.2.1 i j).integrableOn_compact_subset htest1.2.2 hφ1_cs).smul_continuousOn
            hφ1_cd.continuous.continuousOn hφ1_cs
        have h2 : IntegrableOn (fun y => Gw y i j * φ1 y) (tsupport φ1) volume :=
          h1.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hφ1_sub_Uin hGw_ae_in)
            fun y hy => by dsimp only; rw [hy])
        exact (integrableOn_iff_integrable_of_support_subset (fun y hy => by
          by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp h2 |>.integrableOn
      have hint_G2 : IntegrableOn (fun y => Gw y i j * φ2 y) (Ω \ L) volume := by
        have h1 : IntegrableOn (fun y => Gu y i j * φ2 y) (tsupport φ2) volume := by
          simpa only [smul_eq_mul] using ((hGu_spec.1.2.1 i j).integrableOn_compact_subset htest2.2.2 hφ2_cs).smul_continuousOn
            hφ2_cd.continuous.continuousOn hφ2_cs
        have h2 : IntegrableOn (fun y => Gw y i j * φ2 y) (tsupport φ2) volume :=
          h1.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hφ2_sub_Uout hGw_ae_out)
            fun y hy => by dsimp only; rw [hy])
        exact (integrableOn_iff_integrable_of_support_subset (fun y hy => by
          by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))).mp h2 |>.integrableOn
      have hLHS : (∫ y in Ω \ L, w y i * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
          (∫ y in Ω \ L, w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1)) +
          (∫ y in Ω \ L, w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) := by
        have hfn : (fun y => w y i * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
            (fun y => w y i * fderiv ℝ φ1 y (EuclideanSpace.single j 1) +
                      w y i * fderiv ℝ φ2 y (EuclideanSpace.single j 1)) := by
          ext y; rw [hfderiv_sum y]; simp [mul_add]
        rw [hfn]; exact integral_add hint_w1 hint_w2
      have hRHS : (∫ y in Ω \ L, Gw y i j * φ y) =
          (∫ y in Ω \ L, Gw y i j * φ1 y) + (∫ y in Ω \ L, Gw y i j * φ2 y) := by
        have hfn : (fun y => Gw y i j * φ y) = (fun y => Gw y i j * φ1 y + Gw y i j * φ2 y) := by
          ext y; rw [hφ_sum y, mul_add]
        rw [hfn]; exact integral_add hint_G1 hint_G2
      linarith
    · -- L^2_{loc} on compacts C ⊆ Ω \ L
      intro C hC_comp hC_sub
      let C1 := C ∩ Metric.closedBall x₀ rStar
      let C2 := C \ Metric.ball x₀ rStar
      have hC1_sub : C1 ⊆ Uin := fun y ⟨hyC, hyCB⟩ => (hΩL_split y (hC_sub hyC)).1 hyCB
      have hC2_sub : C2 ⊆ Uout := fun y ⟨hyC, hyNotB⟩ => (hΩL_split y (hC_sub hyC)).2 hyNotB
      have h1 := hGv_spec.2 C1 (hC_comp.inter_right isClosed_closedBall) (hC1_sub.trans hUin_sub)
      have h2 := hGu_spec.2 C2 (hC_comp.diff Metric.isOpen_ball) (hC2_sub.trans hUout_sub)
      have hcov : C ⊆ C1 ∪ C2 := fun y hy => by
        by_cases hB1 : y ∈ Metric.ball x₀ rStar
        · exact Or.inl ⟨hy, Metric.ball_subset_closedBall hB1⟩
        · exact Or.inr ⟨hy, hB1⟩
      have h1_w : IntegrableOn (fun y => ‖w y‖ ^ 2) C1 volume :=
        h1.1.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hC1_sub hw_ae_in)
          fun y hy => by dsimp only; rw [hy])
      have h2_w : IntegrableOn (fun y => ‖w y‖ ^ 2) C2 volume :=
        h2.1.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hC2_sub hw_ae_out)
          fun y hy => by dsimp only; rw [hy])
      have h1_G : IntegrableOn (fun y => frobNormSq (Gw y)) C1 volume :=
        h1.2.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hC1_sub hGw_ae_in)
          fun y hy => by dsimp only; rw [hy])
      have h2_G : IntegrableOn (fun y => frobNormSq (Gw y)) C2 volume :=
        h2.2.congr_fun_ae (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hC2_sub hGw_ae_out)
          fun y hy => by dsimp only; rw [hy])
      exact ⟨(h1_w.union h2_w).mono_set hcov, (h1_G.union h2_G).mono_set hcov⟩
  -- Build AdmissiblePair Ω and invoke M.halmost_min x₀ ρ
  let comp : AdmissiblePair Ω := ⟨w, L, hL_cl, hw_w12⟩
  have hcomp_K : comp.K \ Metric.ball x₀ ρ = M.K \ Metric.ball x₀ ρ := by
    ext y; simp only [comp, L, Set.mem_sdiff, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨(⟨_, hyCB⟩ | ⟨hyK, _⟩), hyNotρ⟩
      · exact absurd (Metric.closedBall_subset_ball hρ_gt hyCB) hyNotρ
      · exact ⟨hyK, hyNotρ⟩
    · rintro ⟨hyK, hyNotρ⟩
      exact ⟨Or.inr ⟨hyK, fun hyB => hyNotρ (Metric.ball_subset_ball (le_of_lt hρ_gt) hyB)⟩, hyNotρ⟩
  have hcomp_u : ∀ᵐ y ∂(volume.restrict (Ω \ (M.K ∪ Metric.ball x₀ ρ))), comp.u y = M.u y := by
    have hmeas : MeasurableSet (Ω \ (M.K ∪ Metric.ball x₀ ρ)) := by
      obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
      rw [hKF]; exact M.hΩ_open.measurableSet.diff ((hFK.measurableSet.inter M.hΩ_open.measurableSet).union measurableSet_ball)
    rw [ae_restrict_iff' hmeas]
    exact ae_of_all _ fun y ⟨_, hyNot⟩ => by
      dsimp only [comp, w]
      have hnot : y ∉ Metric.ball x₀ rStar := fun h => hyNot (Or.inr (Metric.ball_subset_ball (le_of_lt hρ_gt) h))
      simp only [hnot, ↓reduceIte]
  -- Identify weakGrad w (Ω \ L) on B(x₀, rStar) \ G and on (B(x₀, ρ) \ closedBall x₀ rStar) \ M.K
  have hBstarG_open : IsOpen (Metric.ball x₀ rStar \ G) := by
    obtain ⟨_, FG, hFG, hGF⟩ := hG_cl
    have heq : Metric.ball x₀ rStar \ G = Metric.ball x₀ rStar \ FG := by
      ext y; simp only [Set.mem_sdiff, hGF, mem_inter_iff]
      exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, Metric.ball_subset_ball (le_of_lt hrStar_in.2) a⟩⟩,
        fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
    rw [heq]; exact Metric.isOpen_ball.sdiff hFG
  have hShell_open : IsOpen ((Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K) := by
    obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
    have heq : (Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K =
        (Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ FK := by
      ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, fun h => c ⟨h, hB (Metric.ball_subset_ball (le_of_lt hρ_lt) a)⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, fun h => c h.1⟩⟩
    rw [heq]; exact (Metric.isOpen_ball.sdiff isClosed_closedBall).sdiff hFK
  have hGw_in_star : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ rStar \ G)),
      weakGrad w (Ω \ L) y = weakGrad v (Metric.ball x₀ r₀ \ G) y :=
    weakGrad_eq_ae_on_open hBstarG_open
      (fun y ⟨hyB, hyNotG⟩ => ⟨hB (Metric.ball_subset_ball (le_of_lt hrStar_in.2) hyB),
        fun hyL => hyL.elim (fun h => hyNotG h.1) (fun h => h.2 hyB)⟩)
      (fun y ⟨hyB, hyNotG⟩ => ⟨Metric.ball_subset_ball (le_of_lt hrStar_in.2) hyB, hyNotG⟩)
      hw_w12 hv_w12
      (by rw [ae_restrict_iff' hBstarG_open.measurableSet]; exact ae_of_all _ fun y hy => by dsimp only [w]; simp only [hy.1, ↓reduceIte])
  have hGw_in_shell : ∀ᵐ y ∂(volume.restrict ((Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K)),
      weakGrad w (Ω \ L) y = weakGrad M.u (Ω \ M.K) y :=
    weakGrad_eq_ae_on_open hShell_open
      (fun y ⟨⟨hyρ, hyOut⟩, hyNotK⟩ => ⟨hB (Metric.ball_subset_ball (le_of_lt hρ_lt) hyρ),
        fun hyL => hyL.elim (fun h => hyOut h.2) (fun h => hyNotK h.1)⟩)
      (fun y ⟨⟨hyρ, _⟩, hyNotK⟩ => ⟨hB (Metric.ball_subset_ball (le_of_lt hρ_lt) hyρ), hyNotK⟩)
      hw_w12 M.hu_w12
      (by
        rw [ae_restrict_iff' hShell_open.measurableSet]
        refine ae_of_all _ fun y ⟨⟨_, hyOut⟩, _⟩ => ?_
        dsimp only [w]
        have hnot : y ∉ Metric.ball x₀ rStar := fun h => hyOut (Metric.ball_subset_closedBall h)
        simp only [hnot, ↓reduceIte])
  -- Sphere, E, G, M.K all have Lebesgue volume 0 inside B(x₀, r₀)
  have : Nontrivial (Euc N) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h => by
    have h0 := congrArg (fun z : Euc N => z ⟨0, by omega⟩) h; simp at h0⟩⟩
  have hvol_sph : volume (Metric.sphere x₀ rStar) = 0 := Measure.addHaar_sphere volume x₀ rStar
  have hvol_E : volume (E ∩ Metric.ball x₀ r₀) = 0 := volume_eq_zero_of_hausdorff_lt_top hN hE_fin
  have hvol_G : volume (G ∩ Metric.ball x₀ r₀) = 0 := volume_eq_zero_of_hausdorff_lt_top hN hG_fin
  have hvol_K : volume (M.K ∩ Metric.ball x₀ r₀) = 0 := volume_eq_zero_of_hausdorff_lt_top hN hK_fin
  have hu_loc_int : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y))
      (Metric.ball x₀ ρ \ M.K) volume :=
    (M.hloc_fin (Metric.ball x₀ ρ) Metric.isOpen_ball (by rw [closure_ball x₀ (ne_of_gt hρ_pos)]; exact hρ_closed)
      (by rw [closure_ball x₀ (ne_of_gt hρ_pos)]; exact isCompact_closedBall x₀ ρ)).1
  have hcomp_int : IntegrableOn (fun y => frobNormSq (symGrad comp.u (Ω \ comp.K) y))
      (Metric.ball x₀ ρ \ comp.K) volume := by
    have h1 : IntegrableOn (fun y => frobNormSq (symGrad comp.u (Ω \ comp.K) y)) (Metric.ball x₀ rStar \ G) volume :=
      (hv_int.mono_set (show (Metric.ball x₀ rStar \ G) ⊆ (Metric.ball x₀ r₀ \ G) from
        fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hrStar_in.2) hy1, hy2⟩)).congr_fun_ae
        (Filter.EventuallyEq.symm (Filter.Eventually.mono hGw_in_star fun y hy => by dsimp only [comp, symGrad]; rw [hy]))
    have h2 : IntegrableOn (fun y => frobNormSq (symGrad comp.u (Ω \ comp.K) y))
        ((Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K) volume :=
      (hu_loc_int.mono_set (show ((Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K) ⊆ (Metric.ball x₀ ρ \ M.K) from
        fun y ⟨⟨hy1, _⟩, hy2⟩ => ⟨hy1, hy2⟩)).congr_fun_ae
        (Filter.EventuallyEq.symm (Filter.Eventually.mono hGw_in_shell fun y hy => by dsimp only [comp, symGrad]; rw [hy]))
    have hae_sub : (Metric.ball x₀ ρ \ comp.K : Set (Euc N)) ≤ᵐ[volume]
        ((Metric.ball x₀ rStar \ G) ∪ ((Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K) : Set (Euc N)) := by
      rw [MeasureTheory.ae_subset]
      refine measure_mono_null (show ((Metric.ball x₀ ρ \ comp.K) \
          ((Metric.ball x₀ rStar \ G) ∪ ((Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K))) ⊆ Metric.sphere x₀ rStar from
        fun y ⟨⟨hyρ, hyNotL⟩, hyNotU⟩ => ?_) hvol_sph
      rw [mem_union, not_or] at hyNotU
      by_cases hyB : y ∈ Metric.ball x₀ rStar
      · exact absurd ⟨hyB, fun hyG => hyNotL (Or.inl ⟨hyG, Metric.ball_subset_closedBall hyB⟩)⟩ hyNotU.1
      · by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
        · exact le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)
        · exact absurd ⟨⟨hyρ, hyCB⟩, fun hyK => hyNotL (Or.inr ⟨hyK, hyB⟩)⟩ hyNotU.2
    exact (h1.union h2).mono_set_ae hae_sub
  have hcomp_Hfin : hausdorffEuc (N - 1) (comp.K ∩ Metric.ball x₀ ρ) < ⊤ := by
    have hsub : comp.K ∩ Metric.ball x₀ ρ ⊆ (G ∩ Metric.ball x₀ r₀) ∪ (M.K ∩ Metric.ball x₀ r₀) := by
      intro y ⟨hyL, hyρ⟩
      rcases hyL with ⟨hyG, _⟩ | ⟨hyK, _⟩
      · exact Or.inl ⟨hyG, Metric.ball_subset_ball (le_of_lt hρ_lt) hyρ⟩
      · exact Or.inr ⟨hyK, Metric.ball_subset_ball (le_of_lt hρ_lt) hyρ⟩
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hG_fin, hK_fin⟩)
  have hmin := M.halmost_min x₀ ρ hρ_pos hρ_closed comp hcomp_K hcomp_u hcomp_int hcomp_Hfin
  -- Integrability of elasticDensity bounds (0 ≤ elasticDensity ≤ C₀ * frobNormSq)
  have hel_le : ∀ (u' : Euc N → Euc N) (U' : Set (Euc N)) (y : Euc N),
      0 ≤ elasticDensity CE u' U' y ∧ elasticDensity CE u' U' y ≤ CE.C₀ * frobNormSq (symGrad u' U' y) := by
    intro u' U' y
    unfold elasticDensity
    have hsym_idem : symPart (symGrad u' U' y) = symGrad u' U' y := by
      unfold symGrad symPart; ext a b; simp [Matrix.transpose_apply]; ring
    have hc := CE.coercive (symGrad u' U' y)
    have hb := CE.bounded (symGrad u' U' y)
    rw [hsym_idem] at hc hb
    have hnn : 0 ≤ frobNormSq (symGrad u' U' y) := by
      unfold frobNormSq frobInner; exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _
    exact ⟨le_trans (mul_nonneg (le_of_lt CE.hc₀) hnn) hc, hb⟩
  have hint_el_of_frob : ∀ {u' : Euc N → Euc N} {U' S : Set (Euc N)},
      InW12Loc u' U' → S ⊆ U' →
      IntegrableOn (fun y => frobNormSq (symGrad u' U' y)) S volume →
      IntegrableOn (fun y => elasticDensity CE u' U' y) S volume := by
    intro u' U' S hu' hSU hfi
    have hG' : HasWeakDerivOn u' (weakGrad u' U') U' := by
      unfold weakGrad; simp only [hu', ↓reduceDIte]; exact (Classical.choose_spec hu').1
    have hsm_entry : ∀ a b : Fin N, AEStronglyMeasurable (fun y => symGrad u' U' y a b) (volume.restrict S) := by
      intro a b
      have h1 : AEStronglyMeasurable (fun y => weakGrad u' U' y a b) (volume.restrict S) :=
        ((hG'.2.1 a b).mono_set hSU).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun y => weakGrad u' U' y b a) (volume.restrict S) :=
        ((hG'.2.1 b a).mono_set hSU).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun y => (1 / 2 : ℝ) * (weakGrad u' U' y a b + weakGrad u' U' y b a)) (volume.restrict S) :=
        (h1.add h2).const_mul (1 / 2 : ℝ)
      exact h3.congr (ae_of_all _ fun y => by simp [symGrad, symPart])
    have hlin_decomp : ∀ (M0 : Mat N) (a b : Fin N),
        CE.toLinearMap M0 a b = ∑ p : Fin N, ∑ q : Fin N,
          CE.toLinearMap (Matrix.single p q (1 : ℝ)) a b * M0 p q := by
      intro M0 a b
      have hM0 : M0 = ∑ p : Fin N, ∑ q : Fin N, M0 p q • Matrix.single p q (1 : ℝ) := by
        ext r c; simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq']
      conv_lhs => rw [hM0]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have haesm : AEStronglyMeasurable (fun y => elasticDensity CE u' U' y) (volume.restrict S) := by
      have hfun : (fun y => elasticDensity CE u' U' y) =
          fun y => ∑ a : Fin N, ∑ b : Fin N,
            (∑ p : Fin N, ∑ q : Fin N,
              CE.toLinearMap (Matrix.single p q (1 : ℝ)) a b * symGrad u' U' y p q) * symGrad u' U' y a b := by
        ext y; unfold elasticDensity frobInner
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hlin_decomp]
      rw [hfun]
      exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun b _ =>
          (Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
            Finset.aestronglyMeasurable_fun_sum _ fun q _ => (hsm_entry p q).const_mul _).mul (hsm_entry a b)
    exact (hfi.const_mul CE.C₀).mono' haesm (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hel_le u' U' y).1]; exact (hel_le u' U' y).2)
  -- Split elastic integrals on B(x₀, ρ) at rStar and cancel the shell (B(x₀, ρ) \ closedBall rStar) \ M.K
  let Shellρ : Set (Euc N) := (Metric.ball x₀ ρ \ Metric.closedBall x₀ rStar) \ M.K
  let Shell0 : Set (Euc N) := (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar) \ E
  have hu_el_int_ρ : IntegrableOn (fun y => elasticDensity CE M.u (Ω \ M.K) y) (Metric.ball x₀ ρ \ M.K) volume :=
    hint_el_of_frob M.hu_w12 (fun y ⟨hy1, hy2⟩ => ⟨hB (Metric.ball_subset_ball (le_of_lt hρ_lt) hy1), hy2⟩) hu_loc_int
  have hv_el_int_0 : IntegrableOn (fun y => elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) (Metric.ball x₀ r₀ \ G) volume :=
    hint_el_of_frob hv_w12 subset_rfl hv_int
  have hcomp_el_int_ρ : IntegrableOn (fun y => elasticDensity CE comp.u (Ω \ comp.K) y) (Metric.ball x₀ ρ \ comp.K) volume :=
    hint_el_of_frob hw_w12 (fun y ⟨hy1, hy2⟩ => ⟨hB (Metric.ball_subset_ball (le_of_lt hρ_lt) hy1), hy2⟩) hcomp_int
  have hmeas_MK : MeasurableSet M.K := by
    obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed; rw [hKF]; exact hFK.measurableSet.inter M.hΩ_open.measurableSet
  have hmeas_G : MeasurableSet G := by
    obtain ⟨_, FG, hFG, hGF⟩ := hG_cl; rw [hGF]; exact hFG.measurableSet.inter measurableSet_ball
  have hmeas_E : MeasurableSet E := by
    obtain ⟨_, FE, hFE, hEF⟩ := hE_cl; rw [hEF]; exact hFE.measurableSet.inter measurableSet_ball
  have hu_split_ρ : (∫ y in Metric.ball x₀ ρ \ M.K, elasticDensity CE M.u (Ω \ M.K) y) =
      (∫ y in Metric.ball x₀ rStar \ M.K, elasticDensity CE M.u (Ω \ M.K) y) +
      (∫ y in Shellρ, elasticDensity CE M.u (Ω \ M.K) y) := by
    have hae_eq : (Metric.ball x₀ ρ \ M.K : Set (Euc N)) =ᵐ[volume]
        ((Metric.ball x₀ rStar \ M.K) ∪ Shellρ : Set (Euc N)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun y ⟨⟨hyρ, hyNotK⟩, hyNotU⟩ => ?_) hvol_sph,
        measure_mono_null (fun y ⟨hyU, hyNot⟩ => absurd (hyU.elim
          (fun h => ⟨Metric.ball_subset_ball (le_of_lt hρ_gt) h.1, h.2⟩)
          (fun h => ⟨h.1.1, h.2⟩)) hyNot) measure_empty⟩
      rw [mem_union, not_or] at hyNotU
      by_cases hyB : y ∈ Metric.ball x₀ rStar
      · exact absurd ⟨hyB, hyNotK⟩ hyNotU.1
      · by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
        · exact le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)
        · exact absurd ⟨⟨hyρ, hyCB⟩, hyNotK⟩ hyNotU.2
    rw [setIntegral_congr_set hae_eq]
    exact setIntegral_union (Set.disjoint_left.mpr fun y h1 h2 => h2.1.2 (Metric.ball_subset_closedBall h1.1))
      hShell_open.measurableSet
      (hu_el_int_ρ.mono_set (fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hρ_gt) hy1, hy2⟩))
      (hu_el_int_ρ.mono_set (fun y ⟨⟨hy1, _⟩, hy2⟩ => ⟨hy1, hy2⟩))
  have hcomp_split_ρ : (∫ y in Metric.ball x₀ ρ \ comp.K, elasticDensity CE comp.u (Ω \ comp.K) y) =
      (∫ y in Metric.ball x₀ rStar \ G, elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) +
      (∫ y in Shellρ, elasticDensity CE M.u (Ω \ M.K) y) := by
    have hae_eq : (Metric.ball x₀ ρ \ comp.K : Set (Euc N)) =ᵐ[volume]
        ((Metric.ball x₀ rStar \ G) ∪ Shellρ : Set (Euc N)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun y ⟨⟨hyρ, hyNotL⟩, hyNotU⟩ => ?_) hvol_sph,
        measure_mono_null (fun y ⟨hyU, hyNot⟩ => absurd (hyU.elim
          (fun h => ⟨Metric.ball_subset_ball (le_of_lt hρ_gt) h.1, fun hyL => hyL.elim (fun h' => h.2 h'.1) (fun h' => h'.2 h.1)⟩)
          (fun h => ⟨h.1.1, fun hyL => hyL.elim (fun h' => h.1.2 h'.2) (fun h' => h.2 h'.1)⟩)) hyNot) measure_empty⟩
      rw [mem_union, not_or] at hyNotU
      by_cases hyB : y ∈ Metric.ball x₀ rStar
      · exact absurd ⟨hyB, fun hyG => hyNotL (Or.inl ⟨hyG, Metric.ball_subset_closedBall hyB⟩)⟩ hyNotU.1
      · by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
        · exact le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)
        · exact absurd ⟨⟨hyρ, hyCB⟩, fun hyK => hyNotL (Or.inr ⟨hyK, hyB⟩)⟩ hyNotU.2
    rw [setIntegral_congr_set hae_eq,
        setIntegral_union (Set.disjoint_left.mpr fun y (h1 : y ∈ Metric.ball x₀ rStar \ G) (h2 : y ∈ Shellρ) =>
          h2.1.2 (Metric.ball_subset_closedBall h1.1))
          hShell_open.measurableSet
          (hcomp_el_int_ρ.mono_set (show (Metric.ball x₀ rStar \ G) ⊆ Metric.ball x₀ ρ \ comp.K from
            fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hρ_gt) hy1,
              fun hyL => hyL.elim (fun h' => hy2 h'.1) (fun h' => h'.2 hy1)⟩))
          (hcomp_el_int_ρ.mono_set (show Shellρ ⊆ Metric.ball x₀ ρ \ comp.K from
            fun y ⟨⟨hy1, hyOut⟩, hy2⟩ => ⟨hy1,
              fun hyL => hyL.elim (fun h' => hyOut h'.2) (fun h' => hy2 h'.1)⟩))]
    congr 1
    · exact integral_congr_ae (hGw_in_star.mono fun y hy => by
        dsimp only [comp, elasticDensity, symGrad]; rw [hy])
    · exact integral_congr_ae (hGw_in_shell.mono fun y hy => by
        dsimp only [comp, elasticDensity, symGrad]; rw [hy])
  -- Split H^{N-1}(M.K ∩ B(x₀, ρ)) and H^{N-1}(L ∩ B(x₀, ρ)) and cancel M.K ∩ (B(x₀, ρ) \ B(x₀, rStar))
  have hK_split_ρ : (hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ ρ)).toReal =
      (hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ rStar)).toReal +
      (hausdorffEuc (N - 1) (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar))).toReal := by
    have hunion : M.K ∩ Metric.ball x₀ ρ =
        (M.K ∩ Metric.ball x₀ rStar) ∪ (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar)) := by
      ext y; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨hyK, hyρ⟩ => by by_cases h1 : y ∈ Metric.ball x₀ rStar; exact Or.inl ⟨hyK, h1⟩; exact Or.inr ⟨hyK, hyρ, h1⟩,
        fun h => h.elim (fun h1 => ⟨h1.1, Metric.ball_subset_ball (le_of_lt hρ_gt) h1.2⟩) (fun h2 => ⟨h2.1, h2.2.1⟩)⟩
    have hdisj : Disjoint (M.K ∩ Metric.ball x₀ rStar) (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2
    have hfin1 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ rStar) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K (Metric.ball_subset_ball (le_of_lt hrStar_in.2)))) hK_fin)
    have hfin2 : hausdorffEuc (N - 1) (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (show (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar)) ⊆ M.K ∩ Metric.ball x₀ r₀ from
        fun y ⟨hyK, hyρ, _⟩ => ⟨hyK, Metric.ball_subset_ball (le_of_lt hρ_lt) hyρ⟩)) hK_fin)
    rw [hunion, measure_union hdisj (hmeas_MK.inter (measurableSet_ball.diff measurableSet_ball)),
        ENNReal.toReal_add hfin1 hfin2]
  have hG_sph0 : hausdorffEuc (N - 1) (G ∩ Metric.sphere x₀ rStar) = 0 := by
    have heq : G ∩ Metric.sphere x₀ rStar = E ∩ Metric.sphere x₀ rStar := by
      ext y; simp only [mem_inter_iff]
      refine ⟨fun ⟨hyG, hyS⟩ => ⟨(hG_eq_E_out y (by
        rw [Metric.mem_ball, Metric.mem_sphere.mp hyS]; exact not_lt.mpr (le_of_lt hrStar_in.1))).mp hyG, hyS⟩,
        fun ⟨hyE, hyS⟩ => ⟨(hG_eq_E_out y (by
        rw [Metric.mem_ball, Metric.mem_sphere.mp hyS]; exact not_lt.mpr (le_of_lt hrStar_in.1))).mpr hyE, hyS⟩⟩
    rw [heq]; exact hE_sph0
  have hL_le_ρ : (hausdorffEuc (N - 1) (comp.K ∩ Metric.ball x₀ ρ)).toReal ≤
      (hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ rStar)).toReal +
      (hausdorffEuc (N - 1) (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar))).toReal := by
    have hcov : comp.K ∩ Metric.ball x₀ ρ ⊆
        (G ∩ Metric.ball x₀ rStar) ∪ (G ∩ Metric.sphere x₀ rStar) ∪
        (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar)) := by
      intro y ⟨hyL, hyρ⟩
      rcases hyL with ⟨hyG, hyCB⟩ | ⟨hyK, hyNotB⟩
      · by_cases hyB : y ∈ Metric.ball x₀ rStar
        · exact Or.inl (Or.inl ⟨hyG, hyB⟩)
        · exact Or.inl (Or.inr ⟨hyG, le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)⟩)
      · exact Or.inr ⟨hyK, hyρ, hyNotB⟩
    have hfin1 : hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ rStar) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right G (Metric.ball_subset_ball (le_of_lt hrStar_in.2)))) hG_fin)
    have hfin2 : hausdorffEuc (N - 1) (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (show (M.K ∩ (Metric.ball x₀ ρ \ Metric.ball x₀ rStar)) ⊆ M.K ∩ Metric.ball x₀ r₀ from
        fun y ⟨hyK, hyρ, _⟩ => ⟨hyK, Metric.ball_subset_ball (le_of_lt hρ_lt) hyρ⟩)) hK_fin)
    have h1 := le_trans (measure_mono (μ := hausdorffEuc (N - 1)) hcov)
      (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl))
    rw [hG_sph0, add_zero] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
    rwa [ENNReal.toReal_add hfin1 hfin2] at h2
  have hstar_ineq :
      (∫ y in Metric.ball x₀ rStar \ M.K, elasticDensity CE M.u (Ω \ M.K) y) +
        (hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ rStar)).toReal ≤
      (∫ y in Metric.ball x₀ rStar \ G, elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) +
        (hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ rStar)).toReal +
        h.val ρ * ρ ^ (N - 1) := by
    rw [hu_split_ρ, hcomp_split_ρ, hK_split_ρ] at hmin
    linarith
  -- Now re-attach the outer shell B(x₀, r₀) \ closedBall x₀ rStar (where v = M.u a.e. and G = E)!
  have hShell0_sub_V3 : Shell0 ⊆ V3 := fun y ⟨⟨hyB, hyOut⟩, hyNotE⟩ =>
    ⟨⟨hyB, fun h => hyOut (Metric.closedBall_subset_closedBall (le_of_lt hrStar_in.1) h)⟩, hyNotE⟩
  have hShell0_eq_G : Shell0 = (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar) \ G := by
    ext y; simp only [Shell0, Set.mem_sdiff]
    constructor <;> rintro ⟨⟨hyB, hyOut⟩, hnot⟩
    · refine ⟨⟨hyB, hyOut⟩, fun hyG => hnot ((hG_eq_E_out y fun h => hyOut
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_of_lt hrStar_in.1) h))).mp hyG)⟩
    · refine ⟨⟨hyB, hyOut⟩, fun hyE => hnot ((hG_eq_E_out y fun h => hyOut
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_of_lt hrStar_in.1) h))).mpr hyE)⟩
  have hel_shell_eq : (∫ y in Shell0, elasticDensity CE M.u (Ω \ M.K) y) =
      (∫ y in Shell0, elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) :=
    integral_congr_ae (Filter.EventuallyEq.symm (Filter.Eventually.mono
      (ae_restrict_of_ae_restrict_of_subset hShell0_sub_V3 hGv_eq_Gu)
      fun y hy => by dsimp only [elasticDensity, symGrad]; rw [hy]))
  have hu_el_int_0 : IntegrableOn (fun y => elasticDensity CE M.u (Ω \ M.K) y) (Metric.ball x₀ r₀ \ E) volume := by
    have h1 : IntegrableOn (fun y => elasticDensity CE M.u (Ω \ M.K) y) (Metric.ball x₀ rStar \ M.K) volume :=
      hu_el_int_ρ.mono_set (fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hρ_gt) hy1, hy2⟩)
    have h2 : IntegrableOn (fun y => elasticDensity CE M.u (Ω \ M.K) y) Shell0 volume :=
      (hv_el_int_0.mono_set (hShell0_sub_V3.trans hV3_sub_G)).congr_fun_ae
        ((ae_restrict_of_ae_restrict_of_subset hShell0_sub_V3 hGv_eq_Gu).mono
          fun y hy => by dsimp only [elasticDensity, symGrad]; rw [hy])
    have hae_sub : (Metric.ball x₀ r₀ \ E : Set (Euc N)) ≤ᵐ[volume]
        ((Metric.ball x₀ rStar \ M.K) ∪ Shell0 : Set (Euc N)) := by
      rw [MeasureTheory.ae_subset]
      refine measure_mono_null (fun y ⟨⟨hy0, hyNotE⟩, hyNotU⟩ => ?_) hvol_sph
      rw [mem_union, not_or] at hyNotU
      by_cases hyB : y ∈ Metric.ball x₀ rStar
      · exact absurd ⟨hyB, fun hyK => hyNotE (hKE ⟨hyK, hy0⟩)⟩ hyNotU.1
      · by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
        · exact le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)
        · exact absurd ⟨⟨hy0, hyCB⟩, hyNotE⟩ hyNotU.2
    exact (h1.union h2).mono_set_ae hae_sub
  have hu_split_0 : (∫ y in Metric.ball x₀ r₀ \ E, elasticDensity CE M.u (Ω \ M.K) y) =
      (∫ y in Metric.ball x₀ rStar \ M.K, elasticDensity CE M.u (Ω \ M.K) y) +
      (∫ y in Shell0, elasticDensity CE M.u (Ω \ M.K) y) := by
    have hae_eq : (Metric.ball x₀ r₀ \ E : Set (Euc N)) =ᵐ[volume]
        ((Metric.ball x₀ rStar \ M.K) ∪ Shell0 : Set (Euc N)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun y ⟨⟨hy0, hyNotE⟩, hyNotU⟩ => ?_) hvol_sph,
        measure_mono_null (fun y ⟨hyU, hyNot⟩ => ?_) hvol_E⟩
      · rw [mem_union, not_or] at hyNotU
        by_cases hyB : y ∈ Metric.ball x₀ rStar
        · exact absurd ⟨hyB, fun hyK => hyNotE (hKE ⟨hyK, hy0⟩)⟩ hyNotU.1
        · by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
          · exact le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)
          · exact absurd ⟨⟨hy0, hyCB⟩, hyNotE⟩ hyNotU.2
      · rcases hyU with ⟨hyB, _⟩ | ⟨⟨hy0, _⟩, hyNotE⟩
        · by_contra hyNotEB
          exact hyNot ⟨Metric.ball_subset_ball (le_of_lt hrStar_in.2) hyB, fun hyE =>
            hyNotEB ⟨hyE, Metric.ball_subset_ball (le_of_lt hrStar_in.2) hyB⟩⟩
        · exact absurd ⟨hy0, hyNotE⟩ hyNot
    have hShell0_meas : MeasurableSet Shell0 :=
      (measurableSet_ball.diff isClosed_closedBall.measurableSet).diff hmeas_E
    rw [setIntegral_congr_set hae_eq]
    exact setIntegral_union (Set.disjoint_left.mpr fun y h1 h2 => h2.1.2 (Metric.ball_subset_closedBall h1.1))
      hShell0_meas
      (hu_el_int_ρ.mono_set (fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hρ_gt) hy1, hy2⟩))
      (hu_el_int_0.mono_set (fun y ⟨⟨hy1, _⟩, hy2⟩ => ⟨hy1, hy2⟩))
  have hv_split_0 : (∫ y in Metric.ball x₀ r₀ \ G, elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) =
      (∫ y in Metric.ball x₀ rStar \ G, elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) +
      (∫ y in Shell0, elasticDensity CE v (Metric.ball x₀ r₀ \ G) y) := by
    have hae_eq : (Metric.ball x₀ r₀ \ G : Set (Euc N)) =ᵐ[volume]
        ((Metric.ball x₀ rStar \ G) ∪ Shell0 : Set (Euc N)) := by
      rw [hShell0_eq_G, MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun y ⟨⟨hy0, hyNotG⟩, hyNotU⟩ => ?_) hvol_sph,
        measure_mono_null (fun y ⟨hyU, hyNot⟩ => absurd (hyU.elim
          (fun h => ⟨Metric.ball_subset_ball (le_of_lt hrStar_in.2) h.1, h.2⟩)
          (fun h => ⟨h.1.1, h.2⟩)) hyNot) measure_empty⟩
      rw [mem_union, not_or] at hyNotU
      by_cases hyB : y ∈ Metric.ball x₀ rStar
      · exact absurd ⟨hyB, hyNotG⟩ hyNotU.1
      · by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
        · exact le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)
        · exact absurd ⟨⟨hy0, hyCB⟩, hyNotG⟩ hyNotU.2
    have hShell0_meas : MeasurableSet Shell0 :=
      (measurableSet_ball.diff isClosed_closedBall.measurableSet).diff hmeas_E
    rw [setIntegral_congr_set hae_eq]
    exact setIntegral_union (Set.disjoint_left.mpr fun y h1 h2 => h2.1.2 (Metric.ball_subset_closedBall h1.1))
      hShell0_meas
      (hv_el_int_0.mono_set (fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hrStar_in.2) hy1, hy2⟩))
      (hv_el_int_0.mono_set (hShell0_sub_V3.trans hV3_sub_G))
  -- Split H^{N-1}(E ∩ B(x₀, r₀)) and H^{N-1}(G ∩ B(x₀, r₀)) at rStar!
  have hEG_out_eq : E ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar) =
      G ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar) := by
    ext y; simp only [mem_inter_iff, Set.mem_sdiff]
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨(hG_eq_E_out y (fun h => h3 (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (le_of_lt hrStar_in.1) h)))).mpr h1, h2, h3⟩
    · exact ⟨(hG_eq_E_out y (fun h => h3 (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (le_of_lt hrStar_in.1) h)))).mp h1, h2, h3⟩
  have hE_le_split : (hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀)).toReal ≤
      (hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ rStar)).toReal +
      (hausdorffEuc (N - 1) (E \ M.K)).toReal +
      (hausdorffEuc (N - 1) (G ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar))).toReal := by
    have hcov : E ∩ Metric.ball x₀ r₀ ⊆
        (M.K ∩ Metric.ball x₀ rStar) ∪ (E \ M.K) ∪ (E ∩ Metric.sphere x₀ rStar) ∪
        (E ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar)) := by
      intro y ⟨hyE, hy0⟩
      by_cases hyB : y ∈ Metric.ball x₀ rStar
      · by_cases hyK : y ∈ M.K
        · exact Or.inl (Or.inl (Or.inl ⟨hyK, hyB⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hyE, hyK⟩))
      · by_cases hyCB : y ∈ Metric.closedBall x₀ rStar
        · exact Or.inl (Or.inr ⟨hyE, le_antisymm (Metric.mem_closedBall.mp hyCB) (not_lt.mp hyB)⟩)
        · exact Or.inr ⟨hyE, hy0, hyCB⟩
    have h1 := le_trans (measure_mono (μ := hausdorffEuc (N - 1)) hcov)
      (le_trans (measure_union_le _ _)
        (add_le_add (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    rw [hE_sph0, add_zero, hEG_out_eq] at h1
    have hf1 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ rStar) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K (Metric.ball_subset_ball (le_of_lt hrStar_in.2)))) hK_fin)
    have hf2 : hausdorffEuc (N - 1) (E \ M.K) ≠ ⊤ := ne_of_lt hE_diff_fin
    have hf3 : hausdorffEuc (N - 1) (G ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right G Set.sdiff_subset)) hG_fin)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩, hf3⟩) h1
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hf3, ENNReal.toReal_add hf1 hf2] at h2
  have hG_ge_split :
      (hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ rStar)).toReal +
      (hausdorffEuc (N - 1) (G ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar))).toReal ≤
      (hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ r₀)).toReal := by
    have hdisj : Disjoint (G ∩ Metric.ball x₀ rStar) (G ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 (Metric.ball_subset_closedBall h1.2)
    have hsub : (G ∩ Metric.ball x₀ rStar) ∪ (G ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar)) ⊆
        G ∩ Metric.ball x₀ r₀ :=
      union_subset (inter_subset_inter_right G (Metric.ball_subset_ball (le_of_lt hrStar_in.2)))
        (inter_subset_inter_right G Set.sdiff_subset)
    have hf1 : hausdorffEuc (N - 1) (G ∩ Metric.ball x₀ rStar) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right G (Metric.ball_subset_ball (le_of_lt hrStar_in.2)))) hG_fin)
    have hf2 : hausdorffEuc (N - 1) (G ∩ (Metric.ball x₀ r₀ \ Metric.closedBall x₀ rStar)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_inter_right G Set.sdiff_subset)) hG_fin)
    have h1 := measure_mono (μ := hausdorffEuc (N - 1)) hsub
    rw [measure_union hdisj (hmeas_G.inter (measurableSet_ball.diff isClosed_closedBall.measurableSet))] at h1
    have h2 := ENNReal.toReal_mono (ne_of_lt hG_fin) h1
    rwa [ENNReal.toReal_add hf1 hf2] at h2
  have hη_eq : (hausdorffEuc (N - 1) (E \ M.K)).toReal = etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by
    have h1 := hE.2
    have hpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow] at h1
    calc (hausdorffEuc (N - 1) (E \ M.K)).toReal
        = ((r₀ ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E \ M.K)).toReal) * r₀ ^ (N - 1) := by
            field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
      _ = etaK M.K x₀ r₀ * r₀ ^ (N - 1) := by rw [h1]
  have hh_le : h.val ρ * ρ ^ (N - 1) ≤ h.val r₀ * r₀ ^ (N - 1) :=
    mul_le_mul (h.mono ρ r₀ hρ_pos (le_of_lt hρ_lt))
      (pow_le_pow_left₀ (le_of_lt hρ_pos) (le_of_lt hρ_lt) _)
      (pow_nonneg (le_of_lt hρ_pos) _) (h.nonneg r₀ hr₀)
  rw [hu_split_0, hv_split_0, hel_shell_eq]
  linarith

end Griffith325
end
