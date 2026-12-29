module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Proofs.Sec2_ConeTrace
public import Griffith325.Proofs.Sec3_Existence
public import Griffith325.Proofs.Sec3_LowerDens
public import Griffith325.Proofs.Sec6_Scaling
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 3 (Part 3) & Lemma 3.2: Equivalence with `C_sep` and Ahlfors Regularity (`thm:min-sep` Part 3, `lem:ext-ahlfors`)

This module proves:
- **Theorem 3.1 (Part 3, `(3.2)`)**: Exact equivalence between global obstacle minimizers
  `(ν_*, Ω_*)` and minimal separating extensions `E ∈ C_sep(K; B(x₀, r₀))`, including existence
  of a minimal separating extension `E_*` and the converse characterization of every minimizer `E`.
- **Lemma 3.2 (`lem:ext-ahlfors`)**: Two-sided Ahlfors regularity `(3.3)` of every minimal
  separating extension `E` of a Griffith local almost-minimizer `(u, K)`.
-/

/-! ### Helper lemmas for perimeter support, essential boundary, and Vitali covering -/

private lemma perim_zero_of_ae_empty {N : ℕ} {Q U : Set (Euc N)}
    (hvol : volume (Q ∩ U) = 0) : perimeter Q U = 0 := by
  unfold perimeter
  refine le_antisymm (iSup_le fun φ => iSup_le fun _ => ?_) zero_le
  rw [Measure.restrict_eq_zero.mpr hvol, integral_zero_measure]
  simp

private lemma perim_zero_of_ae_full {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {Q U : Set (Euc N)}
    (hU : IsOpen U) (hvol : volume (U \ Q) = 0) : perimeter Q U = 0 := by
  have hcongr : ∀ φ : Euc N → Euc N, ∫ x in Q ∩ U, divVec φ x = ∫ x in Set.univ ∩ U, divVec φ x := by
    intro φ
    have hae : (Q ∩ U : Set (Euc N)) =ᵐ[volume] (Set.univ ∩ U : Set (Euc N)) := by
      rw [univ_inter, MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun x hx => absurd hx.1.2 hx.2) measure_empty, ?_⟩
      exact measure_mono_null (show (U \ (Q ∩ U)) ⊆ U \ Q from fun x hx => ⟨hx.1, fun hQ => hx.2 ⟨hQ, hx.1⟩⟩) hvol
    exact setIntegral_congr_set hae
  have hpeq : perimeter Q U = perimeter (Set.univ : Set (Euc N)) U := by
    unfold perimeter
    refine iSup_congr fun φ => iSup_congr fun _ => by rw [hcongr φ]
  rw [hpeq]
  exact perimeter_univ_eq hN ext hU

theorem reducedBoundary_subset_essentialBoundary {N : ℕ} {Q : Set (Euc N)} :
    reducedBoundary Q ⊆ essentialBoundary Q := by
  intro x ⟨ν, hν_sph, hdens⟩
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
  -- On every B(x, r), the positive and negative half-balls each contain a ball of radius r/4
  have hnot_zero : ∀ A : Set (Euc N),
      (∀ r : ℝ, 0 < r → (1 / 4 : ℝ) ^ N ≤
        (volume (A ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal +
        (volume (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal /
          (volume (Metric.ball x r)).toReal) →
      ¬ HasDensityZero A x := by
    intro A hge hA
    have hsum : Tendsto (fun r : ℝ =>
        (volume (A ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal +
        (volume (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal /
          (volume (Metric.ball x r)).toReal) (𝓝[>] 0) (𝓝 (0 + 0)) := hA.add hdens
    rw [add_zero] at hsum
    have hle := ge_of_tendsto hsum (eventually_nhdsWithin_of_forall fun r hr => hge r hr)
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
    linarith
  have hball_vol : ∀ (c : Euc N) (r : ℝ), 0 < r →
      (volume (Metric.ball c (r / 4))).toReal = (1 / 4 : ℝ) ^ N * (volume (Metric.ball x r)).toReal := by
    intro c r hr
    rw [Measure.addHaar_ball_of_pos volume c (by positivity : 0 < r / 4),
        Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        show r / 4 = (1 / 4) * r by ring, mul_pow]
    ring
  refine ⟨hnot_zero Q fun r hr => ?_, hnot_zero Qᶜ fun r hr => ?_⟩
  · -- B(x + (r/2)ν, r/4) ⊆ (Q ∩ B(x, r)) ∪ (symmDiff ∩ B(x, r))
    have hsub : Metric.ball (x + (r / 2) • ν) (r / 4) ⊆
        (Q ∩ Metric.ball x r) ∪ (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r) := by
      intro y hy
      have hy_lt : ‖y - (x + (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_r : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : y - x = (y - (x + (r / 2) • ν)) + (r / 2) • ν := by abel
        calc ‖y - x‖ ≤ ‖y - (x + (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_add_le _ _
          _ < r / 4 + r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; linarith
          _ < r := by linarith
      by_cases hyQ : y ∈ Q
      · exact Or.inl ⟨hyQ, hy_r⟩
      · right
        refine ⟨Or.inr ⟨?_, hyQ⟩, hy_r⟩
        change 0 < inner ℝ (y - x) ν
        have hre : y - x = (y - (x + (r / 2) • ν)) + (r / 2) • ν := by abel
        rw [hre, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, conj_trivial]
        have hcs : |inner ℝ (y - (x + (r / 2) • ν)) ν| ≤ r / 4 := by
          calc |inner ℝ (y - (x + (r / 2) • ν)) ν| ≤ ‖y - (x + (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ ≤ r / 4 := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
        linarith [neg_le_abs (inner ℝ (y - (x + (r / 2) • ν)) ν)]
    have hvol_pos : 0 < (volume (Metric.ball x r)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr)) (ne_of_lt measure_ball_lt_top)
    have h1 := le_trans (measure_mono (μ := volume) hsub) (measure_union_le _ _)
    have hf1 : volume (Q ∩ Metric.ball x r) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have hf2 : volume (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) h1
    rw [ENNReal.toReal_add hf1 hf2, hball_vol (x + (r / 2) • ν) r hr] at h2
    rw [← add_div, le_div_iff₀ hvol_pos]; exact h2
  · -- B(x - (r/2)ν, r/4) ⊆ (Qᶜ ∩ B(x, r)) ∪ (symmDiff ∩ B(x, r))
    have hsub : Metric.ball (x - (r / 2) • ν) (r / 4) ⊆
        (Qᶜ ∩ Metric.ball x r) ∪ (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r) := by
      intro y hy
      have hy_lt : ‖y - (x - (r / 2) • ν)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_r : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : y - x = (y - (x - (r / 2) • ν)) - (r / 2) • ν := by abel
        calc ‖y - x‖ ≤ ‖y - (x - (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_sub_le _ _
          _ < r / 4 + r / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; linarith
          _ < r := by linarith
      by_cases hyQ : y ∈ Q
      · right
        refine ⟨Or.inl ⟨hyQ, ?_⟩, hy_r⟩
        change ¬ (0 < inner ℝ (y - x) ν)
        push Not
        have hre : y - x = (y - (x - (r / 2) • ν)) - (r / 2) • ν := by abel
        rw [hre, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, conj_trivial]
        have hcs : |inner ℝ (y - (x - (r / 2) • ν)) ν| ≤ r / 4 := by
          calc |inner ℝ (y - (x - (r / 2) • ν)) ν| ≤ ‖y - (x - (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ ≤ r / 4 := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
        linarith [le_abs_self (inner ℝ (y - (x - (r / 2) • ν)) ν)]
      · exact Or.inl ⟨hyQ, hy_r⟩
    have hvol_pos : 0 < (volume (Metric.ball x r)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr)) (ne_of_lt measure_ball_lt_top)
    have h1 := le_trans (measure_mono (μ := volume) hsub) (measure_union_le _ _)
    have hf1 : volume (Qᶜ ∩ Metric.ball x r) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have hf2 : volume (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) h1
    rw [ENNReal.toReal_add hf1 hf2, hball_vol (x - (r / 2) • ν) r hr] at h2
    rw [← add_div, le_div_iff₀ hvol_pos]; exact h2

private lemma essentialBoundary_subset_sptPerimeter {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {Q U : Set (Euc N)}
    (hQ : MeasurableSet Q) :
    essentialBoundary Q ∩ U ⊆ sptPerimeter Q U := by
  intro x ⟨hxE, hxU⟩
  refine ⟨hxU, fun r hr _ => ?_⟩
  by_contra hnotpos
  have hp0 : perimeter Q (Metric.ball x r) = 0 := le_antisymm (not_lt.mp hnotpos) zero_le
  have hconst := ext.mag12_zero_perim_const Q (Metric.ball x r) Metric.isOpen_ball
    ((convex_ball x r).isConnected ⟨x, Metric.mem_ball_self hr⟩) hQ hp0
  rcases hconst with h0 | h1
  · apply hxE.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    have hnull : volume (Q ∩ Metric.ball x s) = 0 :=
      measure_mono_null (inter_subset_inter_right Q (Metric.ball_subset_ball (le_of_lt hs.2))) h0
    simp [hnull]
  · apply hxE.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    have hnull : volume (Qᶜ ∩ Metric.ball x s) = 0 :=
      measure_mono_null (show (Qᶜ ∩ Metric.ball x s) ⊆ Metric.ball x r \ Q from
        fun y ⟨hy1, hy2⟩ => ⟨Metric.ball_subset_ball (le_of_lt hs.2) hy2, hy1⟩) h1
    simp [hnull]

private lemma measurableSet_hasDensityZero {N : ℕ} {E : Set (Euc N)} (hE : MeasurableSet E) :
    MeasurableSet { x : Euc N | HasDensityZero E x } := by
  let rseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < rseq n := fun n => by dsimp only [rseq]; positivity
  -- Measurability of x ↦ (volume (E ∩ B(x, r))).toReal / (volume (B(x, r))).toReal for fixed r > 0
  have hmeas_f : ∀ r : ℝ, 0 < r →
      Measurable (fun x : Euc N => (volume (E ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal) := by
    intro r hr
    have hvol_const : ∀ x : Euc N, (volume (Metric.ball x r)).toReal = (volume (Metric.ball (0 : Euc N) r)).toReal := fun x => by
      rw [Measure.addHaar_ball_of_pos volume x hr, Measure.addHaar_ball_of_pos volume 0 hr]
    simp_rw [hvol_const]
    refine Measurable.div_const ?_ _
    refine ENNReal.measurable_toReal.comp ?_
    let S_prod : Set (Euc N × Euc N) := { p : Euc N × Euc N | p.2 ∈ E ∧ dist p.2 p.1 < r }
    have hprod_meas : MeasurableSet S_prod :=
      (hE.preimage measurable_snd).inter
        (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    have hfn : (fun x : Euc N => volume (E ∩ Metric.ball x r)) =
        fun x : Euc N => ∫⁻ y : Euc N, S_prod.indicator 1 (x, y) := by
      ext x
      have hsec : (fun y : Euc N => S_prod.indicator (1 : Euc N × Euc N → ℝ≥0∞) (x, y)) =
          (E ∩ Metric.ball x r).indicator 1 := by
        ext y; by_cases h : y ∈ E ∩ Metric.ball x r
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (x, y) ∈ S_prod from ⟨h.1, h.2⟩)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun (h' : (x, y) ∈ S_prod) => h ⟨h'.1, h'.2⟩)]
      rw [hsec, lintegral_indicator_one (hE.inter measurableSet_ball)]
    rw [hfn]
    exact (measurable_const.indicator hprod_meas).lintegral_prod_right'
  -- Equivalence with sequential limit along r_n = 1/(n+1)
  have heq : { x : Euc N | HasDensityZero E x } =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n),
        { x : Euc N | (volume (E ∩ Metric.ball x (rseq n))).toReal / (volume (Metric.ball x (rseq n))).toReal < 1 / ((k : ℝ) + 1) } := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hdens k
      obtain ⟨s, hs_mem, hs_prop⟩ := Filter.eventually_iff_exists_mem.mp
        ((Metric.tendsto_nhds.mp hdens) (1 / ((k : ℝ) + 1)) (by positivity))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hs_mem
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨m, fun n hmn => ?_⟩
      have hrn_lt : rseq n < δ := by
        dsimp only [rseq]
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) hm
      have hlt := hs_prop (rseq n) (hδ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)]; exact hrn_lt, hr_pos n⟩)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hlt
    · intro hseq
      unfold HasDensityZero
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε (pow_pos (by norm_num : (0 : ℝ) < 2) N))
      obtain ⟨m, hm⟩ := hseq k
      refine ⟨rseq (m + 1), hr_pos (m + 1), fun r hr_pos_r hr_dist => ?_⟩
      have hr_lt : r < rseq (m + 1) := by
        have : |r| < rseq (m + 1) := by simpa [Real.dist_eq] using hr_dist
        rwa [abs_of_pos hr_pos_r] at this
      -- Pick n ≥ m such that rseq (n + 1) ≤ r ≤ rseq n
      have hex : ∃ n : ℕ, m ≤ n ∧ rseq (n + 1) ≤ r ∧ r ≤ rseq n := by
        have hnat : ∃ j : ℕ, rseq (j + 1) ≤ r := by
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr_pos_r
          refine ⟨j, le_of_lt (lt_of_le_of_lt ?_ hj)⟩
          dsimp only [rseq]; exact one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
        let j₀ := Nat.find hnat
        have hj₀ : rseq (j₀ + 1) ≤ r := Nat.find_spec hnat
        have hj₀_ge : m ≤ j₀ := by
          by_contra hlt; push Not at hlt
          have h1 : rseq (m + 1) ≤ rseq (j₀ + 1) := by
            dsimp only [rseq]; exact one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
          linarith
        refine ⟨j₀, hj₀_ge, hj₀, ?_⟩
        by_cases hjz : j₀ = 0
        · rw [hjz]
          have h1 : rseq (m + 1) ≤ rseq 0 := by
            dsimp only [rseq]; exact one_div_le_one_div_of_le (by norm_num) (by norm_cast; omega)
          linarith
        · have hnot := Nat.find_min hnat (show j₀ - 1 < j₀ by omega)
          push Not at hnot
          have : j₀ - 1 + 1 = j₀ := by omega
          rw [this] at hnot; exact le_of_lt hnot
      obtain ⟨n, hmn, hlo, hhi⟩ := hex
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have hratio : rseq n / rseq (n + 1) ≤ 2 := by
        dsimp only [rseq]
        have h1 : ((1 : ℝ) / ((n : ℝ) + 1)) / (1 / (((n + 1 : ℕ) : ℝ) + 1)) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
          push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]; ring
        rw [h1, div_le_iff₀ (by positivity)]; linarith
      have hr_p : 0 < r := hr_pos_r
      have hvol_le : (volume (Metric.ball x (rseq n))).toReal ≤ (2 : ℝ) ^ N * (volume (Metric.ball x r)).toReal := by
        rw [Measure.addHaar_ball_of_pos volume x (hr_pos n), Measure.addHaar_ball_of_pos volume x hr_p,
            finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
        have h1 : rseq n ≤ 2 * r := by
          have := (div_le_iff₀ (hr_pos (n + 1))).mp hratio
          linarith
        have hpow : (rseq n) ^ N ≤ (2 : ℝ) ^ N * r ^ N := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (le_of_lt (hr_pos n)) h1 N
        have hV_nn : 0 ≤ (volume (Metric.ball (0 : Euc N) 1)).toReal := ENNReal.toReal_nonneg
        nlinarith
      have hnum_le : (volume (E ∩ Metric.ball x r)).toReal ≤ (volume (E ∩ Metric.ball x (rseq n))).toReal :=
        ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
          (measure_mono (inter_subset_inter_right E (Metric.ball_subset_ball hhi)))
      have hvol_r_pos : 0 < (volume (Metric.ball x r)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr_pos_r)) (ne_of_lt measure_ball_lt_top)
      have hvol_n_pos : 0 < (volume (Metric.ball x (rseq n))).toReal :=
        ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x (hr_pos n))) (ne_of_lt measure_ball_lt_top)
      have hstep : (volume (E ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal ≤
          (2 : ℝ) ^ N * ((volume (E ∩ Metric.ball x (rseq n))).toReal / (volume (Metric.ball x (rseq n))).toReal) := by
        rw [div_le_iff₀ hvol_r_pos]
        have hmul := mul_le_mul_of_nonneg_left hvol_le
          (div_nonneg (ENNReal.toReal_nonneg (a := volume (E ∩ Metric.ball x (rseq n)))) (le_of_lt hvol_n_pos))
        have hcancel : (volume (E ∩ Metric.ball x (rseq n))).toReal / (volume (Metric.ball x (rseq n))).toReal *
            (volume (Metric.ball x (rseq n))).toReal = (volume (E ∩ Metric.ball x (rseq n))).toReal :=
          div_mul_cancel₀ _ (ne_of_gt hvol_n_pos)
        linarith
      have hlt_k := hm n hmn
      have hε_bound : (2 : ℝ) ^ N * (1 / ((k : ℝ) + 1)) < ε := by
        have := (lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) N)).mp hk
        linarith
      have hstrict := mul_lt_mul_of_pos_left hlt_k (pow_pos (by norm_num : (0 : ℝ) < 2) N)
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hmeas_f (rseq n) (hr_pos n)) measurable_const

private lemma measurableSet_essentialBoundary {N : ℕ} {Q : Set (Euc N)} (hQ : MeasurableSet Q) :
    MeasurableSet (essentialBoundary Q) :=
  (measurableSet_hasDensityZero hQ).compl.inter (measurableSet_hasDensityZero hQ.compl).compl

/-- Vitali 5r packing bound: if every `x ∈ A ⊆ U` (open `U`) satisfies `c r^{N-1} ≤ μ (B(x, r))`
for all `B(x, r) ⊆ U`, then `hausdorffEuc (N - 1) A ≤ ENNReal.ofReal (unitBallVol (N - 1) * 5^{N-1} / c) * μ U`. -/
private lemma hausdorff_le_of_lower_dens {N : ℕ} (hN : 2 ≤ N)
    {A U : Set (Euc N)} (hU : IsOpen U) (hAU : A ⊆ U)
    (μ : Measure (Euc N)) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x ∈ A, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ U →
      ENNReal.ofReal (c * r ^ (N - 1)) ≤ μ (Metric.ball x r)) :
    hausdorffEuc (N - 1) A ≤
      ENNReal.ofReal (unitBallVol (N - 1) * (5 : ℝ) ^ (N - 1) / c) * μ U := by
  -- For each n : ℕ, build a countable Vitali 5r cover of A with radii ≤ 1 / (12 * (n + 1))
  have hex_cov : ∀ n : ℕ, ∃ (t : Set (Euc N)) (r : Euc N → ℝ),
      t.Countable ∧ t ⊆ A ∧
      (∀ x ∈ t, 0 < r x ∧ r x ≤ 1 / (12 * ((n : ℝ) + 1)) ∧ Metric.ball x (r x) ⊆ U) ∧
      t.PairwiseDisjoint (fun x => Metric.ball x (r x)) ∧
      A ⊆ ⋃ x ∈ t, Metric.closedBall x (5 * r x) := by
    intro n
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    let r₀ : Euc N → ℝ := fun x =>
      @dite _ (x ∈ A) (Classical.propDecidable _)
        (fun hx => min (δ / 12) (Classical.choose (Metric.isOpen_iff.mp hU x (hAU hx)) / 2))
        (fun _ => 0)
    have hr₀_spec : ∀ x ∈ A, 0 < r₀ x ∧ r₀ x ≤ δ / 12 ∧ Metric.ball x (r₀ x) ⊆ U := by
      intro x hx
      have hspec := Classical.choose_spec (Metric.isOpen_iff.mp hU x (hAU hx))
      dsimp only [r₀]; simp only [hx, ↓reduceDIte]
      refine ⟨lt_min (by positivity) (by linarith [hspec.1]), min_le_left _ _,
        (Metric.ball_subset_ball (le_trans (min_le_right _ _) (by linarith [hspec.1]))).trans hspec.2⟩
    obtain ⟨t, htA, hdisj, hcov_raw⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      A id r₀ (δ / 12) (fun x hx => (hr₀_spec x hx).2.1) (5 : ℝ) (by norm_num)
    have hcov : A ⊆ ⋃ x ∈ t, Metric.closedBall x (5 * r₀ x) := fun a ha => by
      obtain ⟨b, hb, hsub⟩ := hcov_raw a ha
      exact mem_iUnion₂.mpr ⟨b, hb, hsub (Metric.mem_closedBall_self (le_of_lt (hr₀_spec a ha).1))⟩
    have hpair_open : t.PairwiseDisjoint (fun x => Metric.ball x (r₀ x)) :=
      fun x hx y hy hxy => (hdisj hx hy hxy).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hcount : t.Countable := hpair_open.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun x hx => ⟨x, Metric.mem_ball_self (hr₀_spec x (htA hx)).1⟩)
    refine ⟨t, r₀, hcount, htA, fun x hx => ?_, hpair_open, hcov⟩
    have h1 := hr₀_spec x (htA hx)
    refine ⟨h1.1, ?_, h1.2.2⟩
    have heq : δ / 12 = 1 / (12 * ((n : ℝ) + 1)) := by dsimp only [δ]; field_simp
    linarith [h1.2.1]
  choose t r ht_cnt htA hr_spec hpair hcov using hex_cov
  have : ∀ n : ℕ, Countable ↥(t n) := fun n => (ht_cnt n).to_subtype
  let diam_bd : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (10 / (12 * ((n : ℝ) + 1)))
  have hdiam_tend : Tendsto diam_bd atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (10 : ℝ) / (12 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have heq_fn : (fun n : ℕ => (10 : ℝ) / (12 * ((n : ℝ) + 1))) =
          fun n : ℕ => (10 / 12 : ℝ) * (1 / ((n : ℝ) + 1)) := by
        ext n; field_simp
      rw [heq_fn]
      simpa only [mul_zero] using hnat.const_mul (10 / 12 : ℝ)
    dsimp only [diam_bd]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1)
  let f : ∀ n : ℕ, ↥(t n) → Set (Euc N) := fun n i => Metric.closedBall i.1 (5 * r n i.1)
  have hdiam_le : ∀ n : ℕ, ∀ i : ↥(t n), ediam (f n i) ≤ diam_bd n := by
    intro n i
    refine ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hx' : dist x i.1 ≤ 5 * r n i.1 := hx
    have hy' : dist y i.1 ≤ 5 * r n i.1 := hy
    have htri := dist_triangle x i.1 y
    rw [dist_comm i.1 y] at htri
    have hrle := (hr_spec n i.1 i.2).2.1
    have h10 : 10 * (1 / (12 * ((n : ℝ) + 1))) = 10 / (12 * ((n : ℝ) + 1)) := by ring
    linarith
  have hH_le : μH[((N - 1 : ℕ) : ℝ)] A ≤
      liminf (fun n : ℕ => ∑' i : ↥(t n), ediam (f n i) ^ ((N - 1 : ℕ) : ℝ)) atTop :=
    Measure.hausdorffMeasure_le_liminf_tsum (ι := fun n => ↥(t n)) ((N - 1 : ℕ) : ℝ) A diam_bd
      hdiam_tend f (Eventually.of_forall hdiam_le)
      (Eventually.of_forall fun n => by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov n hx)
        exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩)
  have hstep : ∀ n : ℕ, (∑' i : ↥(t n), ediam (f n i) ^ ((N - 1 : ℕ) : ℝ)) ≤
      ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ U := by
    intro n
    have hterm : ∀ i : ↥(t n), ediam (f n i) ^ ((N - 1 : ℕ) : ℝ) ≤
        ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ (Metric.ball i.1 (r n i.1)) := by
      intro i
      have hri := hr_spec n i.1 i.2
      have hd : ediam (f n i) ≤ ENNReal.ofReal (10 * r n i.1) := by
        refine ediam_le fun x hx y hy => ?_
        rw [edist_dist]; apply ENNReal.ofReal_le_ofReal
        have hx' : dist x i.1 ≤ 5 * r n i.1 := hx
        have hy' : dist y i.1 ≤ 5 * r n i.1 := hy
        have htri := dist_triangle x i.1 y
        rw [dist_comm i.1 y] at htri
        linarith
      rw [ENNReal.rpow_natCast]
      calc ediam (f n i) ^ (N - 1)
          ≤ (ENNReal.ofReal (10 * r n i.1)) ^ (N - 1) := pow_le_pow_left₀ zero_le hd _
        _ = ENNReal.ofReal ((10 * r n i.1) ^ (N - 1)) := (ENNReal.ofReal_pow (by linarith [hri.1]) _).symm
        _ = ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ENNReal.ofReal (c * (r n i.1) ^ (N - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
            congr 1; field_simp [ne_of_gt hc]
        _ ≤ ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ (Metric.ball i.1 (r n i.1)) :=
            mul_le_mul_of_nonneg_left (hlower i.1 (htA n i.2) (r n i.1) hri.1 hri.2.2) zero_le
    have hdisj_sub : Pairwise (fun i j : ↥(t n) =>
        Disjoint (Metric.ball i.1 (r n i.1)) (Metric.ball j.1 (r n j.1))) :=
      fun i j hij => hpair n i.2 j.2 (fun h => hij (Subtype.ext h))
    calc (∑' i : ↥(t n), ediam (f n i) ^ ((N - 1 : ℕ) : ℝ))
        ≤ ∑' i : ↥(t n), ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ (Metric.ball i.1 (r n i.1)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * ∑' i : ↥(t n), μ (Metric.ball i.1 (r n i.1)) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ (⋃ i : ↥(t n), Metric.ball i.1 (r n i.1)) := by
          rw [measure_iUnion hdisj_sub (fun _ => measurableSet_ball)]
      _ ≤ ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ U :=
          mul_le_mul_of_nonneg_left (measure_mono (iUnion_subset fun i => (hr_spec n i.1 i.2).2.2)) zero_le
  have hμH_le : μH[((N - 1 : ℕ) : ℝ)] A ≤ ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ U :=
    le_trans hH_le (liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists; exact le_trans hn (hstep n)))
  -- Convert from μH[N - 1] to normalized hausdorffEuc (N - 1) = (unitBallVol (N - 1) / 2^(N-1)) • μH[N - 1]
  have hN1 : N - 1 ≠ 0 := by omega
  unfold hausdorffEuc
  simp only [hN1, ↓reduceIte, smul_apply, smul_eq_mul]
  have hvol_nn : 0 ≤ unitBallVol (N - 1) := by
    unfold unitBallVol; simp only [hN1, ↓reduceIte]; exact ENNReal.toReal_nonneg
  calc ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] A
      ≤ ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
          (ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c) * μ U) :=
        mul_le_mul_of_nonneg_left hμH_le zero_le
    _ = (ENNReal.ofReal (unitBallVol (N - 1) / (2 : ℝ) ^ (N - 1)) *
          ENNReal.ofReal ((10 : ℝ) ^ (N - 1) / c)) * μ U := (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (unitBallVol (N - 1) * (5 : ℝ) ^ (N - 1) / c) * μ U := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h10 : (10 : ℝ) ^ (N - 1) = (2 : ℝ) ^ (N - 1) * (5 : ℝ) ^ (N - 1) := by
          rw [← mul_pow]; norm_num
        rw [h10]
        field_simp [ne_of_gt hc, show (2 : ℝ) ^ (N - 1) ≠ 0 by positivity]

/-- Helper: `B \ sptPerimeter Q B` is open for any open `B` and measurable `Q`. -/
private lemma isOpen_sdiff_sptPerimeter {N : ℕ} {Q B : Set (Euc N)}
    (_hB : IsOpen B) (hQ : MeasurableSet Q) :
    IsOpen (B \ sptPerimeter Q B) := by
  rw [Metric.isOpen_iff]
  intro y ⟨hyB, hynot⟩
  have hex : ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ B ∧ perimeter Q (Metric.ball y r) = 0 := by
    by_contra h
    push Not at h
    apply hynot
    refine ⟨hyB, fun r hr hsub => lt_of_le_of_ne zero_le (Ne.symm (h r hr hsub))⟩
  obtain ⟨r, hr, hsub, hp0⟩ := hex
  refine ⟨r, hr, fun z hz => ⟨hsub hz, fun hzS => ?_⟩⟩
  have hdz : 0 < r - dist z y := sub_pos.mpr (Metric.mem_ball.mp hz)
  have hBz : Metric.ball z (r - dist z y) ⊆ Metric.ball y r := fun w hw => by
    rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w z y]
  have hpos := hzS.2 (r - dist z y) hdz (hBz.trans hsub)
  have hle : perimeter Q (Metric.ball z (r - dist z y)) ≤ perimeter Q (Metric.ball y r) :=
    perimeter_mono_open hQ Metric.isOpen_ball hBz
  rw [hp0] at hle
  exact not_lt_of_ge hle hpos

/-- Helper: `polarCompPos E x₀ r₀ ν` belongs to `ObstacleClass K x₀ r₀ ν` and satisfies
`perimeter Ωp (B \ K) ≤ H^{N-1}(E \ K)` for every `E ∈ CsepWith K x₀ r₀ ν`. -/
private lemma polarCompPos_mem_obstacle_and_perim {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K E : Set (Euc N)} {x₀ ν : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hK_cl : IsRelClosedIn K (Metric.ball x₀ r₀))
    (hx₀ : x₀ ∈ K) (hβ : betaK K x₀ r₀ ≤ 1 / 2)
    (hK_fin : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤)
    (hν : IsOptimalNormal K x₀ r₀ ν) (hE : E ∈ CsepWith K x₀ r₀ ν) :
    let Ωp := polarCompPos E x₀ r₀ ν
    Ωp ∈ ObstacleClass K x₀ r₀ ν ∧
    essentialBoundary Ωp ∩ Metric.ball x₀ r₀ ⊆ E ∧
    perimeter Ωp (Metric.ball x₀ r₀) < ⊤ ∧
    perimeter Ωp (Metric.ball x₀ r₀ \ K) = hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K)) ∧
    perimeter Ωp (Metric.ball x₀ r₀ \ K) ≤ hausdorffEuc (N - 1) (E \ K) := by
  intro Ωp
  rcases hE with ⟨hE_cl, _, hKE, hE_slab, hE_sep, hE_fin⟩
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν.1
  -- Show betaK E x₀ r₀ = betaK K x₀ r₀
  have hβE_eq : betaK E x₀ r₀ = betaK K x₀ r₀ := by
    have hK_le : betaK K x₀ r₀ ≤ betaK E x₀ r₀ := by
      unfold betaK
      refine le_csInf ⟨betaKDir E x₀ r₀ ν, ν, hν.1, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) ?_
      · rintro _ ⟨v, _, rfl⟩; unfold betaKDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)) := by
          refine ⟨r₀ * ‖v‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg v))
        exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) v)) (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)
      · unfold betaKDir
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hr₀))
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
          refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) u|, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        exact le_csSup hbdd ⟨y, ⟨hKE hy, hy.2⟩, rfl⟩
    have hE_le : betaK E x₀ r₀ ≤ betaK K x₀ r₀ := by
      have hdir : betaKDir E x₀ r₀ ν ≤ betaK K x₀ r₀ := by
        unfold betaKDir; rw [inv_mul_le_iff₀ hr₀]
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν|, x₀, ⟨hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩; linarith [hE_slab y hyE]
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν, hν.1, rfl⟩) hdir
      rintro _ ⟨u, _, rfl⟩; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
      exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
        (le_csSup hbdd ⟨x₀, ⟨hKE ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩)
    linarith
  have hBE_open : IsOpen (Metric.ball x₀ r₀ \ E) := by
    obtain ⟨_, F, hF_cl, hEF⟩ := hE_cl
    have heq : Metric.ball x₀ r₀ \ E = Metric.ball x₀ r₀ \ F := by
      ext y; simp only [Set.mem_sdiff, hEF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hΩp_open : IsOpen Ωp := hBE_open.connectedComponentIn
  have hΩp_sub_BE : Ωp ⊆ Metric.ball x₀ r₀ \ E := connectedComponentIn_subset _ _
  have hΩp_sub : Ωp ⊆ Metric.ball x₀ r₀ := hΩp_sub_BE.trans Set.sdiff_subset
  -- Anchor point p+ ∈ polarCapPos ⊆ Ωp
  let p_pos := x₀ + (((1 + betaK E x₀ r₀) / 2) * r₀) • ν
  have hβK_nn : 0 ≤ betaK K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hp_in_cap : p_pos ∈ polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [p_pos, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
      rw [abs_of_pos (by nlinarith [hβE_eq, hβK_nn, hr₀])]
      nlinarith [hβE_eq, hβ, hr₀]
    · simp only [p_pos, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm,
        one_pow, mul_one]
      nlinarith [hβE_eq, hβ, hr₀]
  have hcap_pos_sub_BE : polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν ⊆ Metric.ball x₀ r₀ \ E := by
    intro y ⟨hyB, hygt⟩
    refine ⟨hyB, fun hyE => ?_⟩
    linarith [(abs_le.mp (hE_slab y hyE)).2]
  have hcap_pos_conn : IsPreconnected (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν) := by
    have hconv : Convex ℝ (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν) := by
      change Convex ℝ (Metric.ball x₀ r₀ ∩ { x : Euc N | betaK K x₀ r₀ * r₀ < inner ℝ (x - x₀) ν })
      refine (convex_ball x₀ r₀).inter ?_
      intro a ha b hb u v hu hv huv
      change betaK K x₀ r₀ * r₀ < inner ℝ ((u • a + v • b) - x₀) ν
      have hre : u • a + v • b - x₀ = u • (a - x₀) + v • (b - x₀) := by
        calc u • a + v • b - x₀ = u • a + v • b - (u + v) • x₀ := by rw [huv, one_smul]
          _ = u • (a - x₀) + v • (b - x₀) := by module
      rw [hre, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have ha' : betaK K x₀ r₀ * r₀ < inner ℝ (a - x₀) ν := ha
      have hb' : betaK K x₀ r₀ * r₀ < inner ℝ (b - x₀) ν := hb
      by_cases hu0 : u = 0
      · subst hu0; have hv1 : v = 1 := by linarith
        subst hv1; simp [hb']
      · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have h1 : u * (betaK K x₀ r₀ * r₀) < u * inner ℝ (a - x₀) ν := mul_lt_mul_of_pos_left ha' hup
        have h2 : v * (betaK K x₀ r₀ * r₀) ≤ v * inner ℝ (b - x₀) ν := mul_le_mul_of_nonneg_left (le_of_lt hb') hv
        have h3 : (u + v) * (betaK K x₀ r₀ * r₀) = betaK K x₀ r₀ * r₀ := by rw [huv, one_mul]
        linarith
    exact hconv.isPreconnected
  have hcap_pos_sub_Ωp : polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν ⊆ Ωp :=
    hcap_pos_conn.subset_connectedComponentIn hp_in_cap hcap_pos_sub_BE
  have hΩp_disj_cap_neg : Disjoint Ωp (polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) ν) := by
    rw [Set.disjoint_left]
    intro q hqΩ hqNeg
    have hconn : IsConnected Ωp := isConnected_connectedComponentIn_iff.mpr (hcap_pos_sub_BE hp_in_cap)
    have hpath : IsPathConnected Ωp := hΩp_open.isConnected_iff_isPathConnected.mp hconn
    have hjoin : JoinedIn Ωp p_pos q := hpath.joinedIn p_pos (hcap_pos_sub_Ωp hp_in_cap) q hqΩ
    have hjoin_BE : JoinedIn (Metric.ball x₀ r₀ \ E) p_pos q := hjoin.mono hΩp_sub_BE
    have hp_E : p_pos ∈ polarCapPos x₀ r₀ (betaK E x₀ r₀ * r₀) ν := by rwa [hβE_eq]
    have hq_E : q ∈ polarCapNeg x₀ r₀ (betaK E x₀ r₀ * r₀) ν := by rwa [hβE_eq]
    exact hE_sep.2.2 p_pos hp_E q hq_E hjoin_BE
  have hΩp_obs : Ωp ∈ ObstacleClass K x₀ r₀ ν := by
    refine ⟨hΩp_open.measurableSet, hΩp_sub, ?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr hcap_pos_sub_Ωp, measure_empty]
    · rw [hΩp_disj_cap_neg.inter_eq, measure_empty]
  -- essentialBoundary Ωp ∩ B ⊆ E because both Ωp and (B \ E) \ Ωp are open!
  have hess_sub : essentialBoundary Ωp ∩ Metric.ball x₀ r₀ ⊆ E := by
    intro x ⟨hxEss, hxB⟩
    by_contra hxnotE
    by_cases hxΩ : x ∈ Ωp
    · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩp_open x hxΩ
      apply hxEss.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      have hnull : Ωpᶜ ∩ Metric.ball x s = ∅ := by
        ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        intro hnot hy; exact hnot (hBδ (Metric.ball_subset_ball (le_of_lt hs.2) hy))
      simp [hnull]
    · -- x ∈ (B \ E) \ Ωp, whose connected component in B \ E is open and disjoint from Ωp!
      let C := connectedComponentIn (Metric.ball x₀ r₀ \ E) x
      have hC_open : IsOpen C := hBE_open.connectedComponentIn
      have hxC : x ∈ C := mem_connectedComponentIn ⟨hxB, hxnotE⟩
      have hC_disj : Disjoint C Ωp := by
        rw [Set.disjoint_left]
        intro z hzC hzΩ
        have heq : C = Ωp := by
          dsimp only [C, Ωp, polarCompPos] at hzC hzΩ ⊢
          have h1 := connectedComponentIn_eq hzC
          have h2 := connectedComponentIn_eq hzΩ
          exact h1.trans h2.symm
        exact hxΩ (heq ▸ hxC)
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hC_open x hxC
      apply hxEss.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      have hnull : Ωp ∩ Metric.ball x s = ∅ := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hyΩ hy; exact Set.disjoint_left.mp hC_disj (hBδ (Metric.ball_subset_ball (le_of_lt hs.2) hy)) hyΩ
      simp [hnull]
  have hE_tot_fin : hausdorffEuc (N - 1) E < ⊤ := by
    have hsub : E ⊆ (K ∩ Metric.ball x₀ r₀) ∪ (E \ K) := fun y hy => by
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, hE_cl.1 hy⟩
      · exact Or.inr ⟨hy, hyK⟩
    exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hK_fin, hE_fin⟩)
  have hfed_B := ext.afp00_federer_perim Ωp (Metric.ball x₀ r₀) Metric.isOpen_ball hΩp_open.measurableSet
    (lt_of_le_of_lt (measure_mono hess_sub) hE_tot_fin)
  have hUK_open : IsOpen (Metric.ball x₀ r₀ \ K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    have heq : Metric.ball x₀ r₀ \ K = Metric.ball x₀ r₀ \ F := by
      ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hess_UK : essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K) ⊆ E \ K := fun y ⟨hy1, hy2, hy3⟩ =>
    ⟨hess_sub ⟨hy1, hy2⟩, hy3⟩
  have hfed_UK := ext.afp00_federer_perim Ωp (Metric.ball x₀ r₀ \ K) hUK_open hΩp_open.measurableSet
    (lt_of_le_of_lt (measure_mono hess_UK) hE_fin)
  have hred_UK : reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K) ⊆ E \ K := fun y ⟨hy1, hy2⟩ =>
    hess_UK ⟨reducedBoundary_subset_essentialBoundary hy1, hy2⟩
  refine ⟨hΩp_obs, hess_sub, ?_, hfed_UK.1, ?_⟩
  · rw [hfed_B.1]
    exact lt_of_le_of_lt (measure_mono fun y ⟨hy1, hy2⟩ => hess_sub ⟨reducedBoundary_subset_essentialBoundary hy1, hy2⟩) hE_tot_fin
  · rw [hfed_UK.1]
    exact measure_mono hred_UK

/-- **Theorem 3.1 (Part 3, Equivalence with `C_sep`, `(3.2)`)**:
(a) For any global minimizer `(νstar, Ωstar)` of `theorem_3_1_part1_global`, setting
    `Estar := (K ∩ B(x₀, r₀)) ∪ (sptPerimeter Ωstar (B(x₀, r₀)) \ K)` gives
    `Estar ∈ CsepWith K x₀ r₀ νstar`, `IsMinSepExt K Estar x₀ r₀`, and
    `H^{N-1}(Estar \ K) = perimeter Ωstar (B(x₀, r₀) \ K)`.
(b) Conversely, for every `E` with `IsMinSepExt K E x₀ r₀` and every optimal normal `ν` with
    `E ∈ CsepWith K x₀ r₀ ν`, the upper component `Ωp := polarCompPos E x₀ r₀ ν` belongs to
    `ObstacleClass K x₀ r₀ ν`, minimizes `perimeter · (B(x₀, r₀) \ K)` globally over all
    `(ν', Q)` with `IsOptimalNormal K x₀ r₀ ν'` and `Q ∈ ObstacleClass K x₀ r₀ ν'`, has finite
    total perimeter in `B(x₀, r₀)`, and satisfies
    `H^{N-1}((E \ K) \ reducedBoundary Ωp) = 0` and `E \ K ⊆ sptPerimeter Ωp (B(x₀, r₀))`. -/
theorem theorem_3_1_part3_equiv {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hK_cl : IsRelClosedIn K (Metric.ball x₀ r₀))
    (hK_coral : IsCoral K) (hx₀ : x₀ ∈ K) (hβ : betaK K x₀ r₀ ≤ 1 / 2)
    (hK_fin : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤) :
    -- (a) Existence of a minimal separating extension attaining the obstacle infimum
    (∃ (νstar : Euc N) (Ωstar : Set (Euc N)),
      IsOptimalNormal K x₀ r₀ νstar ∧
      Ωstar ∈ ObstacleClass K x₀ r₀ νstar ∧
      perimeter Ωstar (Metric.ball x₀ r₀) < ⊤ ∧
      (∀ (ν' : Euc N) (Q : Set (Euc N)),
        IsOptimalNormal K x₀ r₀ ν' → Q ∈ ObstacleClass K x₀ r₀ ν' →
        perimeter Ωstar (Metric.ball x₀ r₀ \ K) ≤ perimeter Q (Metric.ball x₀ r₀ \ K)) ∧
      let Estar := (K ∩ Metric.ball x₀ r₀) ∪ (sptPerimeter Ωstar (Metric.ball x₀ r₀) \ K)
      Estar ∈ CsepWith K x₀ r₀ νstar ∧
      hausdorffEuc (N - 1) (Estar \ K) = perimeter Ωstar (Metric.ball x₀ r₀ \ K) ∧
      IsMinSepExt K Estar x₀ r₀ ∧
      etaK K x₀ r₀ ≤ unitBallVol (N - 1)) ∧
    -- (b) Converse for every minimal separating extension E
    (∀ (E : Set (Euc N)), IsMinSepExt K E x₀ r₀ →
      ∀ (ν : Euc N), IsOptimalNormal K x₀ r₀ ν → E ∈ CsepWith K x₀ r₀ ν →
        let Ωp := polarCompPos E x₀ r₀ ν
        Ωp ∈ ObstacleClass K x₀ r₀ ν ∧
        perimeter Ωp (Metric.ball x₀ r₀) < ⊤ ∧
        perimeter Ωp (Metric.ball x₀ r₀ \ K) = hausdorffEuc (N - 1) (E \ K) ∧
        (∀ (ν' : Euc N) (Q : Set (Euc N)),
          IsOptimalNormal K x₀ r₀ ν' → Q ∈ ObstacleClass K x₀ r₀ ν' →
          perimeter Ωp (Metric.ball x₀ r₀ \ K) ≤ perimeter Q (Metric.ball x₀ r₀ \ K)) ∧
        hausdorffEuc (N - 1) ((E \ K) \ reducedBoundary Ωp) = 0 ∧
        E \ K ⊆ sptPerimeter Ωp (Metric.ball x₀ r₀)) := by
  obtain ⟨c_ext_N, hc_ext, hlow⟩ := theorem_3_1_part2_lower_dens hN ext
  obtain ⟨νstar, Ωstar, hνstar, hΩstar_obs, hΩstar_perB, hΩstar_ub, hΩstar_min⟩ :=
    theorem_3_1_part1_global hN ext hr₀ hK_cl hx₀ hβ hK_fin
  have hΩstar_meas : MeasurableSet Ωstar := hΩstar_obs.1
  have hUK_open : IsOpen (Metric.ball x₀ r₀ \ K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    have heq : Metric.ball x₀ r₀ \ K = Metric.ball x₀ r₀ \ F := by
      ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hΩstar_perUK_fin : perimeter Ωstar (Metric.ball x₀ r₀ \ K) < ⊤ :=
    lt_of_le_of_lt (perimeter_mono_open hΩstar_meas hUK_open Set.sdiff_subset) hΩstar_perB
  let S := sptPerimeter Ωstar (Metric.ball x₀ r₀) \ K
  let R := reducedBoundary Ωstar ∩ (Metric.ball x₀ r₀ \ K)
  let E_ess := essentialBoundary Ωstar ∩ (Metric.ball x₀ r₀ \ K)
  let Estar := (K ∩ Metric.ball x₀ r₀) ∪ S
  have hEstar_diff : Estar \ K = S := by
    ext y; simp only [Estar, S, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
  have hR_sub_Eess : R ⊆ E_ess := fun y ⟨hy1, hy2⟩ => ⟨reducedBoundary_subset_essentialBoundary hy1, hy2⟩
  have hEess_sub_S : E_ess ⊆ S := fun y ⟨hy1, hy2, hy3⟩ =>
    ⟨essentialBoundary_subset_sptPerimeter hN ext hΩstar_meas ⟨hy1, hy2⟩, hy3⟩
  have hR_sub_S : R ⊆ S := hR_sub_Eess.trans hEess_sub_S
  have hP_eq_R : perimeter Ωstar (Metric.ball x₀ r₀ \ K) = hausdorffEuc (N - 1) R :=
    ext.afp00_degiorgi_perim Ωstar (Metric.ball x₀ r₀ \ K) hUK_open hΩstar_meas hΩstar_perUK_fin
  -- Step 1: H^{N-1}(S \ R) = 0 via Vitali 5r + lower density + afp00_federer_perim + outer regularity
  let μ : Measure (Euc N) := (hausdorffEuc (N - 1)).restrict R
  have hμ_fin : μ Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, ← hP_eq_R]; exact hΩstar_perUK_fin
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hlow_S : ∀ x ∈ S, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball x₀ r₀ \ K →
      ENNReal.ofReal (c_ext_N * r ^ (N - 1)) ≤ μ (Metric.ball x r) := by
    intro x hx r hr hsub
    have h1 := hlow K x₀ νstar r₀ Ωstar hr₀ hK_cl hx₀ hβ hK_fin hνstar hΩstar_obs hΩstar_perB
      (fun Q hQ => hΩstar_min νstar Q hνstar hQ) x r hx.1 ⟨hx.1.1, hx.2⟩ hr hsub
    rw [Measure.restrict_apply measurableSet_ball]
    have heq : Metric.ball x r ∩ R = reducedBoundary Ωstar ∩ Metric.ball x r := by
      ext y; simp only [R, mem_inter_iff]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, hsub h1⟩
    rw [heq, ← h1.1]; exact h1.2
  have hS_fin : hausdorffEuc (N - 1) S < ⊤ := by
    have hbd := hausdorff_le_of_lower_dens hN hUK_open (fun x (hx : x ∈ S) => ⟨hx.1.1, hx.2⟩) μ hc_ext hlow_S
    exact lt_of_le_of_lt hbd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_fin))
  have hEess_fin : hausdorffEuc (N - 1) E_ess < ⊤ := lt_of_le_of_lt (measure_mono hEess_sub_S) hS_fin
  have hfed_Eess := (ext.afp00_federer_perim Ωstar (Metric.ball x₀ r₀ \ K) hUK_open hΩstar_meas hEess_fin).2
  have hEess_diff_R : hausdorffEuc (N - 1) (E_ess \ R) = 0 := by
    have heq : E_ess \ R = (essentialBoundary Ωstar \ reducedBoundary Ωstar) ∩ (Metric.ball x₀ r₀ \ K) := by
      ext y; simp only [E_ess, R, Set.mem_sdiff, mem_inter_iff]; tauto
    rw [heq]; exact hfed_Eess
  have hS_diff_Eess : hausdorffEuc (N - 1) (S \ E_ess) = 0 := by
    have hS_meas : MeasurableSet S := by
      have h1 : S = (Metric.ball x₀ r₀ \ K) \ (Metric.ball x₀ r₀ \ sptPerimeter Ωstar (Metric.ball x₀ r₀)) := by
        ext y; simp only [S, Set.mem_sdiff]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1.1, h2⟩, fun h => h.2 h1⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by by_contra hn; exact h3 ⟨h1, hn⟩, h2⟩
      rw [h1]
      exact hUK_open.measurableSet.diff (isOpen_sdiff_sptPerimeter Metric.isOpen_ball hΩstar_meas).measurableSet
    have hEess_meas : MeasurableSet E_ess :=
      (measurableSet_essentialBoundary hΩstar_meas).inter hUK_open.measurableSet
    have hZ_meas : MeasurableSet (S \ E_ess) := hS_meas.diff hEess_meas
    have hμZ : μ (S \ E_ess) = 0 := by
      rw [Measure.restrict_apply hZ_meas]
      have hemp : (S \ E_ess) ∩ R = ∅ := by
        ext y; simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; exact h1.2 (hR_sub_Eess h2)
      rw [hemp, measure_empty]
    -- Outer regularity of finite Borel measure μ on Euc N
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    let Cvit := unitBallVol (N - 1) * (5 : ℝ) ^ (N - 1) / c_ext_N
    have hCvit_nn : 0 ≤ Cvit := by
      dsimp only [Cvit]
      have hvol_nn : 0 ≤ unitBallVol (N - 1) := by
        have hN1 : N - 1 ≠ 0 := by omega
        unfold unitBallVol; simp only [hN1, ↓reduceIte]; exact ENNReal.toReal_nonneg
      positivity
    have hδ_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / ENNReal.ofReal (Cvit + 1) :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
    obtain ⟨U, hZU, hU_open, hμU⟩ := Set.exists_isOpen_lt_of_lt (S \ E_ess) _ (by rwa [hμZ])
    let V := U ∩ (Metric.ball x₀ r₀ \ K)
    have hV_open : IsOpen V := hU_open.inter hUK_open
    have hZV : S \ E_ess ⊆ V := fun x hx => ⟨hZU hx, ⟨hx.1.1.1, hx.1.2⟩⟩
    have hbd := hausdorff_le_of_lower_dens hN hV_open hZV μ hc_ext fun x hx r hr hsub =>
      hlow_S x hx.1 r hr (hsub.trans inter_subset_right)
    have hμV : μ V ≤ (ε : ℝ≥0∞) / ENNReal.ofReal (Cvit + 1) :=
      le_trans (measure_mono inter_subset_left) (le_of_lt hμU)
    calc hausdorffEuc (N - 1) (S \ E_ess)
        ≤ ENNReal.ofReal Cvit * μ V := hbd
      _ ≤ ENNReal.ofReal (Cvit + 1) * ((ε : ℝ≥0∞) / ENNReal.ofReal (Cvit + 1)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hμV
      _ = (ε : ℝ≥0∞) := by
          rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
  have hS_eq_P : hausdorffEuc (N - 1) S = perimeter Ωstar (Metric.ball x₀ r₀ \ K) := by
    rw [hP_eq_R]
    refine le_antisymm ?_ (measure_mono hR_sub_S)
    have hcov : S ⊆ R ∪ (S \ E_ess) ∪ (E_ess \ R) := fun y hy => by
      by_cases h1 : y ∈ R
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : y ∈ E_ess
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl (Or.inr ⟨hy, h2⟩)
    calc hausdorffEuc (N - 1) S
        ≤ hausdorffEuc (N - 1) R + hausdorffEuc (N - 1) (S \ E_ess) + hausdorffEuc (N - 1) (E_ess \ R) :=
          le_trans (measure_mono hcov) (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl))
      _ = hausdorffEuc (N - 1) R := by rw [hS_diff_Eess, hEess_diff_R, add_zero, add_zero]
  -- Step 2: Estar ∈ CsepWith K x₀ r₀ νstar
  have hEstar_in_Csep : Estar ∈ CsepWith K x₀ r₀ νstar := by
    have hEstar_sub : Estar ⊆ Metric.ball x₀ r₀ := fun y hy => hy.elim (fun h => h.2) (fun h => h.1.1)
    have hEstar_cl : IsRelClosedIn Estar (Metric.ball x₀ r₀) := by
      have hBE_open : IsOpen (Metric.ball x₀ r₀ \ Estar) := by
        have heq : Metric.ball x₀ r₀ \ Estar =
            (Metric.ball x₀ r₀ \ K) ∩ (Metric.ball x₀ r₀ \ sptPerimeter Ωstar (Metric.ball x₀ r₀)) := by
          ext y; simp only [Estar, S, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
        rw [heq]; exact hUK_open.inter (isOpen_sdiff_sptPerimeter Metric.isOpen_ball hΩstar_meas)
      refine ⟨hEstar_sub, (Metric.ball x₀ r₀ \ Estar)ᶜ, hBE_open.isClosed_compl, ?_⟩
      ext y; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
      exact ⟨fun hy => ⟨fun h => h.2 hy, hEstar_sub hy⟩, fun ⟨h1, h2⟩ => by by_contra hn; exact h1 ⟨h2, hn⟩⟩
    have hEstar_coral : IsCoral Estar := by
      intro x hx r hr
      rcases hx with ⟨hxK, hxB⟩ | hxS
      · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hxB
        have hsub : K ∩ Metric.ball x (min r δ) ⊆ Estar ∩ Metric.ball x r := fun y ⟨hyK, hyB⟩ =>
          ⟨Or.inl ⟨hyK, hBδ (Metric.ball_subset_ball (min_le_right _ _) hyB)⟩,
           Metric.ball_subset_ball (min_le_left _ _) hyB⟩
        exact lt_of_lt_of_le (hK_coral x hxK (min r δ) (lt_min hr hδ)) (measure_mono hsub)
      · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hUK_open x ⟨hxS.1.1, hxS.2⟩
        let s := min r δ
        have hs : 0 < s := lt_min hr hδ
        have hBs : Metric.ball x s ⊆ Metric.ball x₀ r₀ \ K := (Metric.ball_subset_ball (min_le_right _ _)).trans hBδ
        have h1 := (hlow K x₀ νstar r₀ Ωstar hr₀ hK_cl hx₀ hβ hK_fin hνstar hΩstar_obs hΩstar_perB
          (fun Q hQ => hΩstar_min νstar Q hνstar hQ) x s hxS.1 ⟨hxS.1.1, hxS.2⟩ hs hBs)
        have hsub : reducedBoundary Ωstar ∩ Metric.ball x s ⊆ Estar ∩ Metric.ball x r := fun y ⟨hyR, hyB⟩ =>
          ⟨Or.inr (hR_sub_S ⟨hyR, hBs hyB⟩), Metric.ball_subset_ball (min_le_left _ _) hyB⟩
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (c_ext_N * s ^ (N - 1)) := ENNReal.ofReal_pos.mpr (by positivity)
        rw [h1.1] at h1
        exact lt_of_lt_of_le hpos (le_trans h1.2 (measure_mono hsub))
    have hEstar_slab : ∀ y ∈ Estar, |inner ℝ (y - x₀) νstar| ≤ betaK K x₀ r₀ * r₀ := by
      intro y hy
      rcases hy with ⟨hyK, hyB⟩ | hyS
      · have heq := hνstar.2; unfold betaKDir at heq
        have hν_norm : ‖νstar‖ = 1 := by simpa [Metric.mem_sphere] using hνstar.1
        have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) νstar|) '' (K ∩ Metric.ball x₀ r₀)) := by
          refine ⟨r₀, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
          calc |inner ℝ (z - x₀) νstar| ≤ ‖z - x₀‖ * ‖νstar‖ := abs_real_inner_le_norm _ _
            _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
        have hle := le_csSup hbdd ⟨y, ⟨hyK, hyB⟩, rfl⟩
        have hsup : sSup ((fun z : Euc N => |inner ℝ (z - x₀) νstar|) '' (K ∩ Metric.ball x₀ r₀)) =
            betaK K x₀ r₀ * r₀ := by rw [← heq]; field_simp [ne_of_gt hr₀]
        linarith
      · by_contra hgt; push Not at hgt
        rcases lt_or_gt_of_ne (ne_of_gt (lt_of_le_of_lt (mul_nonneg (betaK_nonneg hN hr₀ hx₀) (le_of_lt hr₀)) hgt)) with hneg | hpos
        · exact absurd hneg (not_lt_of_ge (abs_nonneg _))
        · rcases le_or_gt 0 (inner ℝ (y - x₀) νstar) with hnn | hlt
          · rw [abs_of_nonneg hnn] at hgt
            have hyDp : y ∈ polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) νstar := ⟨hyS.1.1, hgt⟩
            have hDp_open : IsOpen (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) νstar) := by
              change IsOpen (Metric.ball x₀ r₀ ∩ { x : Euc N | betaK K x₀ r₀ * r₀ < inner ℝ (x - x₀) νstar })
              exact Metric.isOpen_ball.inter (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
            obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hDp_open y hyDp
            have hvol0 : volume (Metric.ball y δ \ Ωstar) = 0 :=
              measure_mono_null (Set.sdiff_subset_sdiff_left hBδ) hΩstar_obs.2.2.1
            have hp0 := perim_zero_of_ae_full hN ext Metric.isOpen_ball hvol0
            have hpos_p := hyS.1.2 δ hδ (hBδ.trans fun z hz => hz.1)
            rw [hp0] at hpos_p; exact lt_irrefl _ hpos_p
          · rw [abs_of_neg hlt] at hgt
            have hyDm : y ∈ polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) νstar := ⟨hyS.1.1, by linarith⟩
            have hDm_open : IsOpen (polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) νstar) := by
              change IsOpen (Metric.ball x₀ r₀ ∩ { x : Euc N | betaK K x₀ r₀ * r₀ < -(inner ℝ (x - x₀) νstar) })
              exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (((continuous_id.sub continuous_const).inner continuous_const).neg))
            obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hDm_open y hyDm
            have hvol0 : volume (Ωstar ∩ Metric.ball y δ) = 0 :=
              measure_mono_null (inter_subset_inter_right Ωstar hBδ) hΩstar_obs.2.2.2
            have hp0 := perim_zero_of_ae_empty hvol0
            have hpos_p := hyS.1.2 δ hδ (hBδ.trans fun z hz => hz.1)
            rw [hp0] at hpos_p; exact lt_irrefl _ hpos_p
    have hEstar_sep : SeparatesWith Estar x₀ r₀ νstar := by
      -- First show betaK Estar x₀ r₀ = betaK K x₀ r₀ and IsOptimalNormal Estar x₀ r₀ νstar
      have hβE_eq : betaK Estar x₀ r₀ = betaK K x₀ r₀ ∧ IsOptimalNormal Estar x₀ r₀ νstar := by
        have hK_le : betaK K x₀ r₀ ≤ betaK Estar x₀ r₀ := by
          unfold betaK
          refine le_csInf ⟨betaKDir Estar x₀ r₀ νstar, νstar, hνstar.1, rfl⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          refine le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) ?_
          · rintro _ ⟨v, _, rfl⟩; unfold betaKDir
            refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
            have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)) := by
              refine ⟨r₀ * ‖v‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
              exact le_trans (abs_real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg v))
            exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) v)) (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)
          · unfold betaKDir
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hr₀))
            have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (Estar ∩ Metric.ball x₀ r₀)) := by
              refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
              exact le_trans (abs_real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
            refine csSup_le ⟨|inner ℝ (x₀ - x₀) u|, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
            rintro _ ⟨y, hy, rfl⟩; exact le_csSup hbdd ⟨y, ⟨Or.inl hy, hy.2⟩, rfl⟩
        have hdir : betaKDir Estar x₀ r₀ νstar ≤ betaK K x₀ r₀ := by
          unfold betaKDir; rw [inv_mul_le_iff₀ hr₀]
          refine csSup_le ⟨|inner ℝ (x₀ - x₀) νstar|, x₀, ⟨Or.inl ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
          rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩; linarith [hEstar_slab y hyE]
        have hE_le : betaK Estar x₀ r₀ ≤ betaKDir Estar x₀ r₀ νstar := by
          unfold betaK; refine csInf_le ⟨0, ?_⟩ ⟨νstar, hνstar.1, rfl⟩
          rintro _ ⟨u, _, rfl⟩; unfold betaKDir
          refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
          have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (Estar ∩ Metric.ball x₀ r₀)) := by
            refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
            exact le_trans (abs_real_inner_le_norm _ _)
              (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
          exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
            (le_csSup hbdd ⟨x₀, ⟨Or.inl ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩)
        exact ⟨by linarith, ⟨hνstar.1, by linarith⟩⟩
      refine ⟨hβE_eq.2, by linarith [hβE_eq.1], fun p hp q hq hjoin => ?_⟩
      rw [hβE_eq.1] at hp hq
      -- Connected component V of p in B \ Estar splits into open V₁ (Ωstar conull) and V₀ (Ωstar null)
      have hBE_open : IsOpen (Metric.ball x₀ r₀ \ Estar) := by
        obtain ⟨_, F, hF_cl, hEF⟩ := hEstar_cl
        have heq : Metric.ball x₀ r₀ \ Estar = Metric.ball x₀ r₀ \ F := by
          ext y; simp only [Set.mem_sdiff, hEF, mem_inter_iff]; tauto
        rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
      have hp_BE : p ∈ Metric.ball x₀ r₀ \ Estar := ⟨hp.1, fun hpE => by linarith [(abs_le.mp (hEstar_slab p hpE)).2, hp.2]⟩
      let V := connectedComponentIn (Metric.ball x₀ r₀ \ Estar) p
      have hV_open : IsOpen V := hBE_open.connectedComponentIn
      have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hp_BE
      have hV_sub : V ⊆ Metric.ball x₀ r₀ \ Estar := connectedComponentIn_subset _ _
      have hqV : q ∈ V := by
        obtain ⟨γ, hγ⟩ := hjoin
        exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
          ⟨0, γ.source⟩ (by rintro _ ⟨t, rfl⟩; exact hγ t) ⟨1, γ.target⟩
      let V₁ : Set (Euc N) := { y ∈ V | ∃ δ : ℝ, 0 < δ ∧ Metric.ball y δ ⊆ V ∧ volume (Metric.ball y δ \ Ωstar) = 0 }
      let V₀ : Set (Euc N) := { y ∈ V | ∃ δ : ℝ, 0 < δ ∧ Metric.ball y δ ⊆ V ∧ volume (Ωstar ∩ Metric.ball y δ) = 0 }
      have hV₁_open : IsOpen V₁ := by
        rw [Metric.isOpen_iff]; intro y ⟨_, δ, hδ, hBδ, hvol⟩
        refine ⟨δ, hδ, fun z hz => ⟨hBδ hz, δ - dist z y, sub_pos.mpr (Metric.mem_ball.mp hz), ?_, ?_⟩⟩
        · exact (fun w hw => hBδ (by rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w z y]))
        · exact measure_mono_null (Set.sdiff_subset_sdiff_left fun w hw => by
            rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w z y]) hvol
      have hV₀_open : IsOpen V₀ := by
        rw [Metric.isOpen_iff]; intro y ⟨_, δ, hδ, hBδ, hvol⟩
        refine ⟨δ, hδ, fun z hz => ⟨hBδ hz, δ - dist z y, sub_pos.mpr (Metric.mem_ball.mp hz), ?_, ?_⟩⟩
        · exact (fun w hw => hBδ (by rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w z y]))
        · exact measure_mono_null (inter_subset_inter_right Ωstar fun w hw => by
            rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w z y]) hvol
      have hV_cov : V ⊆ V₁ ∪ V₀ := by
        intro y hyV
        have hynotS : y ∉ sptPerimeter Ωstar (Metric.ball x₀ r₀) := fun hyS =>
          (hV_sub hyV).2 (Or.inr ⟨hyS, fun hyK => (hV_sub hyV).2 (Or.inl ⟨hyK, (hV_sub hyV).1⟩)⟩)
        obtain ⟨δ₁, hδ₁, hBδ₁⟩ := Metric.isOpen_iff.mp hV_open y hyV
        have hex : ∃ δ₂ : ℝ, 0 < δ₂ ∧ Metric.ball y δ₂ ⊆ Metric.ball x₀ r₀ ∧ perimeter Ωstar (Metric.ball y δ₂) = 0 := by
          by_contra h; push Not at h
          exact hynotS ⟨(hV_sub hyV).1, fun r hr hsub => lt_of_le_of_ne zero_le (Ne.symm (h r hr hsub))⟩
        obtain ⟨δ₂, hδ₂, _, hp0⟩ := hex
        let δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        have hBδ_V : Metric.ball y δ ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hBδ₁
        have hpδ : perimeter Ωstar (Metric.ball y δ) = 0 :=
          le_antisymm (le_trans (perimeter_mono_open hΩstar_meas Metric.isOpen_ball (Metric.ball_subset_ball (min_le_right _ _))) (by rw [hp0])) zero_le
        rcases ext.mag12_zero_perim_const Ωstar (Metric.ball y δ) Metric.isOpen_ball
            ((convex_ball y δ).isConnected ⟨y, Metric.mem_ball_self hδ⟩) hΩstar_meas hpδ with h0 | h1
        · exact Or.inr ⟨hyV, δ, hδ, hBδ_V, h0⟩
        · exact Or.inl ⟨hyV, δ, hδ, hBδ_V, h1⟩
      have hdisj : Disjoint V₁ V₀ := by
        rw [Set.disjoint_left]; intro y ⟨_, δ₁, hδ₁, _, h1⟩ ⟨_, δ₀, hδ₀, _, h0⟩
        let δ := min δ₁ δ₀
        have hδ : 0 < δ := lt_min hδ₁ hδ₀
        have hpos := Metric.measure_ball_pos volume y hδ
        have hnull1 : volume (Metric.ball y δ \ Ωstar) = 0 :=
          measure_mono_null (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (min_le_left _ _))) h1
        have hnull0 : volume (Ωstar ∩ Metric.ball y δ) = 0 :=
          measure_mono_null (inter_subset_inter_right Ωstar (Metric.ball_subset_ball (min_le_right _ _))) h0
        have hunion : Metric.ball y δ ⊆ (Metric.ball y δ \ Ωstar) ∪ (Ωstar ∩ Metric.ball y δ) := fun z hz => by
          by_cases hzΩ : z ∈ Ωstar; exact Or.inr ⟨hzΩ, hz⟩; exact Or.inl ⟨hz, hzΩ⟩
        have hle := le_trans (measure_mono (μ := volume) hunion) (measure_union_le _ _)
        rw [hnull1, hnull0, add_zero] at hle
        exact not_lt_of_ge hle hpos
      have hpV₁ : p ∈ V₁ := by
        have hDp_open : IsOpen (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) νstar) := by
          change IsOpen (Metric.ball x₀ r₀ ∩ { x : Euc N | betaK K x₀ r₀ * r₀ < inner ℝ (x - x₀) νstar })
          exact Metric.isOpen_ball.inter (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
        obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp (hV_open.inter hDp_open) p ⟨mem_connectedComponentIn hp_BE, hp⟩
        exact ⟨mem_connectedComponentIn hp_BE, δ, hδ, hBδ.trans inter_subset_left,
          measure_mono_null (Set.sdiff_subset_sdiff_left (hBδ.trans inter_subset_right)) hΩstar_obs.2.2.1⟩
      have hqV₀ : q ∈ V₀ := by
        have hDm_open : IsOpen (polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) νstar) := by
          change IsOpen (Metric.ball x₀ r₀ ∩ { x : Euc N | betaK K x₀ r₀ * r₀ < -(inner ℝ (x - x₀) νstar) })
          exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (((continuous_id.sub continuous_const).inner continuous_const).neg))
        obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp (hV_open.inter hDm_open) q ⟨hqV, hq⟩
        exact ⟨hqV, δ, hδ, hBδ.trans inter_subset_left,
          measure_mono_null (inter_subset_inter_right Ωstar (hBδ.trans inter_subset_right)) hΩstar_obs.2.2.2⟩
      have hne := hV_conn.isPreconnected V₁ V₀ hV₁_open hV₀_open hV_cov ⟨p, mem_connectedComponentIn hp_BE, hpV₁⟩ ⟨q, hqV, hqV₀⟩
      rcases hne with ⟨z, _, hz1, hz0⟩
      exact Set.disjoint_left.mp hdisj hz1 hz0
    exact ⟨hEstar_cl, hEstar_coral, subset_union_left, hEstar_slab, hEstar_sep,
      by rw [hEstar_diff, hS_eq_P]; exact hΩstar_perUK_fin⟩
  -- Step 3: Global minimality of Estar in Csep K x₀ r₀
  have hEstar_le_all : ∀ E ∈ Csep K x₀ r₀,
      hausdorffEuc (N - 1) (Estar \ K) ≤ hausdorffEuc (N - 1) (E \ K) := by
    intro E ⟨ν, hν, hEν⟩
    have hcomp := polarCompPos_mem_obstacle_and_perim hN ext hr₀ hK_cl hx₀ hβ hK_fin hν hEν
    rw [hEstar_diff, hS_eq_P]
    exact le_trans (hΩstar_min ν _ hν hcomp.1) hcomp.2.2.2.2
  have hEstar_isMin : IsMinSepExt K Estar x₀ r₀ := by
    refine ⟨⟨νstar, hνstar, hEstar_in_Csep⟩, ?_⟩
    unfold etaK
    congr 1
    symm
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
        ⟨Estar, ⟨νstar, hνstar, hEstar_in_Csep⟩, rfl⟩
    · refine le_csInf ⟨(hausdorffEuc (N - 1) (Estar \ K)).toReal, Estar, ⟨νstar, hνstar, hEstar_in_Csep⟩, rfl⟩ ?_
      rintro _ ⟨E, hE, rfl⟩
      rcases hE with ⟨ν, hν, hEν⟩
      exact ENNReal.toReal_mono (ne_of_lt hEν.2.2.2.2.2) (hEstar_le_all E ⟨ν, hν, hEν⟩)
  have hη_le : etaK K x₀ r₀ ≤ unitBallVol (N - 1) := by
    rw [← hEstar_isMin.2, hEstar_diff, hS_eq_P]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΩstar_ub
    have hvol_nn : 0 ≤ unitBallVol (N - 1) := by
      have hN1 : N - 1 ≠ 0 := by omega
      unfold unitBallVol; simp only [hN1, ↓reduceIte]; exact ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal (mul_nonneg hvol_nn (pow_nonneg (le_of_lt hr₀) _))] at hto
    have hpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow]
    calc (r₀ ^ (N - 1))⁻¹ * (perimeter Ωstar (Metric.ball x₀ r₀ \ K)).toReal
        ≤ (r₀ ^ (N - 1))⁻¹ * (unitBallVol (N - 1) * r₀ ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr (pow_nonneg (le_of_lt hr₀) _))
      _ = unitBallVol (N - 1) := by field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
  refine ⟨⟨νstar, Ωstar, hνstar, hΩstar_obs, hΩstar_perB, hΩstar_min, hEstar_in_Csep,
    by rw [hEstar_diff, hS_eq_P], hEstar_isMin, hη_le⟩, ?_⟩
  -- Part (b): Converse for every minimal separating extension E
  intro E hE_min ν hν hEν
  have hcomp := polarCompPos_mem_obstacle_and_perim hN ext hr₀ hK_cl hx₀ hβ hK_fin hν hEν
  set Ωp := polarCompPos E x₀ r₀ ν
  have hE_fin : hausdorffEuc (N - 1) (E \ K) < ⊤ := hEν.2.2.2.2.2
  have hE_eq_Estar : hausdorffEuc (N - 1) (E \ K) = hausdorffEuc (N - 1) (Estar \ K) := by
    have hreal : (hausdorffEuc (N - 1) (E \ K)).toReal = (hausdorffEuc (N - 1) (Estar \ K)).toReal := by
      have h1 := hE_min.2
      have h2 := hEstar_isMin.2
      have hrp : 0 < r₀ ^ (1 - (N : ℤ)) := zpow_pos hr₀ _
      exact mul_left_cancel₀ (ne_of_gt hrp) (h1.trans h2.symm)
    have hEstar_fin : hausdorffEuc (N - 1) (Estar \ K) < ⊤ := by rw [hEstar_diff, hS_eq_P]; exact hΩstar_perUK_fin
    exact (ENNReal.toReal_eq_toReal_iff' (ne_of_lt hE_fin) (ne_of_lt hEstar_fin)).mp hreal
  have hP_eq_E : perimeter Ωp (Metric.ball x₀ r₀ \ K) = hausdorffEuc (N - 1) (E \ K) := by
    refine le_antisymm hcomp.2.2.2.2 ?_
    rw [hE_eq_Estar, hEstar_diff, hS_eq_P]
    exact hΩstar_min ν Ωp hν hcomp.1
  have hΩp_min : ∀ (ν' : Euc N) (Q : Set (Euc N)), IsOptimalNormal K x₀ r₀ ν' →
      Q ∈ ObstacleClass K x₀ r₀ ν' →
      perimeter Ωp (Metric.ball x₀ r₀ \ K) ≤ perimeter Q (Metric.ball x₀ r₀ \ K) := by
    intro ν' Q hν' hQ
    rw [hP_eq_E, hE_eq_Estar, hEstar_diff, hS_eq_P]
    exact hΩstar_min ν' Q hν' hQ
  have hdiff_null : hausdorffEuc (N - 1) ((E \ K) \ reducedBoundary Ωp) = 0 := by
    have hred_sub : reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K) ⊆ E \ K := fun y ⟨hy1, hy2, hy3⟩ =>
      ⟨hcomp.2.1 ⟨reducedBoundary_subset_essentialBoundary hy1, hy2⟩, hy3⟩
    have hEK_meas : MeasurableSet (E \ K) := by
      obtain ⟨_, F1, hF1, hEF1⟩ := hEν.1
      obtain ⟨_, F2, hF2, hKF2⟩ := hK_cl
      have heq : E \ K = (F1 ∩ Metric.ball x₀ r₀) \ F2 := by
        ext y; simp only [Set.mem_sdiff, hEF1, hKF2, mem_inter_iff]; tauto
      rw [heq]; exact (hF1.measurableSet.inter measurableSet_ball).diff hF2.measurableSet
    -- Use essentialBoundary Ωp (measurable!) to split E \ K cleanly
    have hess_meas : MeasurableSet (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K)) :=
      (measurableSet_essentialBoundary hcomp.1.1).inter hUK_open.measurableSet
    have hess_sub : essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K) ⊆ E \ K := fun y ⟨hy1, hy2, hy3⟩ =>
      ⟨hcomp.2.1 ⟨hy1, hy2⟩, hy3⟩
    have hfed_diff := (ext.afp00_federer_perim Ωp (Metric.ball x₀ r₀ \ K) hUK_open hcomp.1.1
      (lt_of_le_of_lt (measure_mono hess_sub) hE_fin)).2
    have hEK_split : hausdorffEuc (N - 1) (E \ K) =
        hausdorffEuc (N - 1) (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K)) +
        hausdorffEuc (N - 1) ((E \ K) \ (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K))) := by
      have hunion : E \ K = (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K)) ∪
          ((E \ K) \ (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K))) := (Set.union_sdiff_cancel hess_sub).symm
      conv_lhs => rw [hunion]
      exact measure_union disjoint_sdiff_self_right (hEK_meas.diff hess_meas)
    have hR_eq : hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K)) = hausdorffEuc (N - 1) (E \ K) := by
      rw [← hcomp.2.2.2.1, hP_eq_E]
    have hEess_eq : hausdorffEuc (N - 1) (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K)) = hausdorffEuc (N - 1) (E \ K) := by
      refine le_antisymm (measure_mono hess_sub) ?_
      rw [← hR_eq]
      exact measure_mono fun y ⟨hy1, hy2⟩ => ⟨reducedBoundary_subset_essentialBoundary hy1, hy2⟩
    have hrem0 : hausdorffEuc (N - 1) ((E \ K) \ (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K))) = 0 := by
      rw [hEess_eq] at hEK_split
      have hne : hausdorffEuc (N - 1) (E \ K) ≠ ⊤ := ne_of_lt hE_fin
      exact ENNReal.add_right_inj hne |>.mp (by rw [add_zero]; exact hEK_split.symm)
    have hsub_all : (E \ K) \ reducedBoundary Ωp ⊆
        ((E \ K) \ (essentialBoundary Ωp ∩ (Metric.ball x₀ r₀ \ K))) ∪
        ((essentialBoundary Ωp \ reducedBoundary Ωp) ∩ (Metric.ball x₀ r₀ \ K)) := by
      intro y ⟨⟨hyE, hyK⟩, hynotR⟩
      by_cases hyEss : y ∈ essentialBoundary Ωp
      · exact Or.inr ⟨⟨hyEss, hynotR⟩, ⟨hEν.1.1 hyE, hyK⟩⟩
      · exact Or.inl ⟨⟨hyE, hyK⟩, fun h => hyEss h.1⟩
    exact le_antisymm (le_trans (measure_mono hsub_all)
      (le_trans (measure_union_le _ _) (by rw [hrem0, hfed_diff, add_zero]))) zero_le
  have hEK_sub_spt : E \ K ⊆ sptPerimeter Ωp (Metric.ball x₀ r₀) := by
    intro x ⟨hxE, hxK⟩
    refine ⟨hEν.1.1 hxE, fun r hr hsub => ?_⟩
    by_contra hnotpos
    have hp0 : perimeter Ωp (Metric.ball x r) = 0 := le_antisymm (not_lt.mp hnotpos) zero_le
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hUK_open x ⟨hEν.1.1 hxE, hxK⟩
    let s := min r δ
    have hs : 0 < s := lt_min hr hδ
    have hBs_UK : Metric.ball x s ⊆ Metric.ball x₀ r₀ \ K := (Metric.ball_subset_ball (min_le_right _ _)).trans hBδ
    have hps0 : perimeter Ωp (Metric.ball x s) = 0 :=
      le_antisymm (le_trans (perimeter_mono_open hcomp.1.1 Metric.isOpen_ball (Metric.ball_subset_ball (min_le_left _ _))) (by rw [hp0])) zero_le
    have hred0 : hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ Metric.ball x s) = 0 := by
      rw [← ext.afp00_degiorgi_perim Ωp (Metric.ball x s) Metric.isOpen_ball hcomp.1.1 (by rw [hps0]; exact ENNReal.zero_lt_top)]
      exact hps0
    have hcov : E ∩ Metric.ball x s ⊆ ((E \ K) \ reducedBoundary Ωp) ∪ (reducedBoundary Ωp ∩ Metric.ball x s) := by
      intro y ⟨hyE, hyB⟩
      by_cases hyR : y ∈ reducedBoundary Ωp
      · exact Or.inr ⟨hyR, hyB⟩
      · exact Or.inl ⟨⟨hyE, (hBs_UK hyB).2⟩, hyR⟩
    have hE0 : hausdorffEuc (N - 1) (E ∩ Metric.ball x s) = 0 :=
      le_antisymm (le_trans (measure_mono hcov) (le_trans (measure_union_le _ _) (by rw [hdiff_null, hred0, add_zero]))) zero_le
    exact ne_of_gt (hEν.2.1 x hxE s hs) hE0
  exact ⟨hcomp.1, hcomp.2.2.1, hP_eq_E, hΩp_min, hdiff_null, hEK_sub_spt⟩

/-- **Lemma 3.2 (`lem:ext-ahlfors`)**: Two-sided Ahlfors regularity of minimal separating
extensions `E` of a Griffith local almost-minimizer `(u, K)`. -/
theorem lemma_3_2_ext_ahlfors {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ (c_ext_N C_ext : ℝ), 0 < c_ext_N ∧ 1 ≤ C_ext ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ) (E : Set (Euc N)),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        betaK M.K x₀ r₀ ≤ 1 / 2 → h.val r₀ ≤ ext.eps_Ahlf →
        IsMinSepExt M.K E x₀ r₀ →
        -- (1) Lower density on E \ K
        (∀ x ∈ E \ M.K, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball x₀ r₀ \ M.K →
          ENNReal.ofReal (c_ext_N * r ^ (N - 1)) ≤ hausdorffEuc (N - 1) (E ∩ Metric.ball x r)) ∧
        -- (2) Two-sided Ahlfors regularity on all of E
        (∀ x ∈ E, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball x₀ r₀ →
          C_ext⁻¹ * r ^ (N - 1) ≤ (hausdorffEuc (N - 1) (E ∩ Metric.ball x r)).toReal ∧
          hausdorffEuc (N - 1) (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C_ext * r ^ (N - 1))) := by
  obtain ⟨c_ext_N, hc_ext, hlow⟩ := theorem_3_1_part2_lower_dens hN ext
  have hω_nn : 0 ≤ unitSphereArea N + 2 * unitBallVol (N - 1) := by
    have hN0 : N ≠ 0 := by omega
    have hN1 : N - 1 ≠ 0 := by omega
    unfold unitSphereArea unitBallVol
    simp only [hN0, hN1, ↓reduceIte]
    have h1 : 0 ≤ (volume (Metric.ball (0 : Euc N) 1)).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (volume (Metric.ball (0 : Euc (N - 1)) 1)).toReal := ENNReal.toReal_nonneg
    positivity
  let C_ext : ℝ := max (max 1 (ext.C_Ahlf + (unitSphereArea N + 2 * unitBallVol (N - 1))))
    (max ((2 : ℝ) ^ (N - 1) * ext.C_Ahlf) ((2 : ℝ) ^ (N - 1) / c_ext_N))
  have hC_ext_ge1 : 1 ≤ C_ext := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨c_ext_N, C_ext, hc_ext, hC_ext_ge1, ?_⟩
  intro Ω h M x₀ r₀ E hr₀ hx₀ hB hβ hh hE_min
  -- Localize K to K_loc := M.K ∩ B(x₀, r₀) to invoke theorem_3_1_part3_equiv
  let K_loc := M.K ∩ Metric.ball x₀ r₀
  have hK_cl : IsRelClosedIn K_loc (Metric.ball x₀ r₀) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    refine ⟨inter_subset_right, F, hF_cl, ?_⟩
    dsimp only [K_loc]
    rw [hKF, inter_assoc, inter_eq_right.mpr hB]
  have hK_coral : IsCoral K_loc := by
    intro z ⟨hzK, hzB⟩ s hs
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
    have hsub : M.K ∩ Metric.ball z (min s δ) ⊆ K_loc ∩ Metric.ball z s := fun w ⟨hwK, hwB⟩ =>
      ⟨⟨hwK, hBδ (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩, Metric.ball_subset_ball (min_le_left _ _) hwB⟩
    exact lt_of_lt_of_le (M.hK_coral z hzK (min s δ) (lt_min hs hδ)) (measure_mono hsub)
  have hK_fin : hausdorffEuc (N - 1) (K_loc ∩ Metric.ball x₀ r₀) < ⊤ := by
    dsimp only [K_loc]; rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh).2.1 ENNReal.ofReal_lt_top
  have hdir_eq : ∀ u, betaKDir K_loc x₀ r₀ u = betaKDir M.K x₀ r₀ u := fun u => by
    unfold betaKDir; dsimp only [K_loc]; rw [inter_assoc, inter_self]
  have hbeta_eq : betaK K_loc x₀ r₀ = betaK M.K x₀ r₀ := by
    unfold betaK; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir_eq]⟩)
  obtain ⟨ν, hν, hEν⟩ := hE_min.1
  have hE_diff_eq : E \ K_loc = E \ M.K := by
    ext y; simp only [K_loc, Set.mem_sdiff, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hK => h2 ⟨hK, hEν.1.1 h1⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩⟩
  have hEν_loc : E ∈ CsepWith K_loc x₀ r₀ ν := by
    refine ⟨hEν.1, hEν.2.1, ?_, ?_, hEν.2.2.2.2.1, by rw [hE_diff_eq]; exact hEν.2.2.2.2.2⟩
    · dsimp only [K_loc]; rw [inter_assoc, inter_self]; exact hEν.2.2.1
    · intro y hy; rw [hbeta_eq]; exact hEν.2.2.2.1 y hy
  have hE_min_loc : IsMinSepExt K_loc E x₀ r₀ := by
    have hCsep_eq : Csep K_loc x₀ r₀ = Csep M.K x₀ r₀ := by
      ext F; simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hdir_eq, hbeta_eq, K_loc, inter_assoc, inter_self]
      constructor <;> rintro ⟨u, hu, h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨u, hu, h1, h2, h3, h4, h5, ?_⟩
      · have heq : F \ M.K = F \ (M.K ∩ Metric.ball x₀ r₀) := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff]
          exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩, fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩⟩
        rwa [heq]
      · have heq : F \ (M.K ∩ Metric.ball x₀ r₀) = F \ M.K := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff]
          exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
        rwa [heq]
    refine ⟨⟨ν, ⟨hν.1, by rw [hdir_eq, hbeta_eq]; exact hν.2⟩, hEν_loc⟩, ?_⟩
    rw [hE_diff_eq, hE_min.2]; unfold etaK; rw [hCsep_eq]
    congr 1; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨F, hF, rfl⟩; refine ⟨F, hF, ?_⟩)
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ K_loc = F \ M.K := by
        ext y; simp only [K_loc, Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
      rw [heq]
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ K_loc = F \ M.K := by
        ext y; simp only [K_loc, Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
      rw [heq]
  have hν_loc : IsOptimalNormal K_loc x₀ r₀ ν := ⟨hν.1, by rw [hdir_eq, hbeta_eq]; exact hν.2⟩
  have hequiv := (theorem_3_1_part3_equiv hN ext hr₀ hK_cl hK_coral ⟨hx₀, Metric.mem_ball_self hr₀⟩
    (by rwa [hbeta_eq]) hK_fin).2 E hE_min_loc ν hν_loc hEν_loc
  set Ωp := polarCompPos E x₀ r₀ ν
  have hcomp := polarCompPos_mem_obstacle_and_perim hN ext hr₀ hK_cl ⟨hx₀, Metric.mem_ball_self hr₀⟩
    (by rwa [hbeta_eq]) hK_fin hν_loc hEν_loc
  have hBK_eq : Metric.ball x₀ r₀ \ K_loc = Metric.ball x₀ r₀ \ M.K := by
    ext y; simp only [K_loc, Set.mem_sdiff, mem_inter_iff]; tauto
  -- Part (1): Lower density on E \ M.K
  have hpart1 : ∀ x ∈ E \ M.K, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball x₀ r₀ \ M.K →
      ENNReal.ofReal (c_ext_N * r ^ (N - 1)) ≤ hausdorffEuc (N - 1) (E ∩ Metric.ball x r) := by
    intro x hx r hr hsub
    have hx_loc : x ∈ E \ K_loc := by rwa [hE_diff_eq]
    have h1 := hlow K_loc x₀ ν r₀ Ωp hr₀ hK_cl ⟨hx₀, Metric.mem_ball_self hr₀⟩ (by rwa [hbeta_eq])
      hK_fin hν_loc hequiv.1 hequiv.2.1 (fun Q hQ => hequiv.2.2.2.1 ν Q hν_loc hQ)
      x r (hequiv.2.2.2.2.2 hx_loc) ⟨hEν.1.1 hx.1, fun h => hx.2 h.1⟩ hr (by rwa [hBK_eq])
    have hsub_E : reducedBoundary Ωp ∩ Metric.ball x r ⊆ E ∩ Metric.ball x r := fun y ⟨hyR, hyB⟩ =>
      ⟨hcomp.2.1 ⟨reducedBoundary_subset_essentialBoundary hyR, (hsub hyB).1⟩, hyB⟩
    rw [h1.1] at h1
    exact le_trans h1.2 (measure_mono hsub_E)
  refine ⟨hpart1, ?_⟩
  -- Part (2): Two-sided Ahlfors regularity on all of E
  intro x hxE r hr hBx
  constructor
  · -- Lower bound: split on whether B(x, r/2) meets M.K
    by_cases hhit : (M.K ∩ Metric.ball x (r / 2)).Nonempty
    · obtain ⟨y, hyK, hyB⟩ := hhit
      have hBy_sub : Metric.ball y (r / 2) ⊆ Metric.ball x r := fun z hz => by
        rw [Metric.mem_ball] at hz hyB ⊢; linarith [dist_triangle z y x]
      have hr2_le : r / 2 ≤ r₀ := by
        have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν.1
        have hp1 : x + (r / 2) • ν ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), hν_norm, mul_one]; linarith
        have hp2 : x - (r / 2) • ν ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), hν_norm, mul_one]; linarith
        have hd1 : dist (x + (r / 2) • ν) x₀ < r₀ := hBx hp1
        have hd2 : dist (x - (r / 2) • ν) x₀ < r₀ := hBx hp2
        have htri := dist_triangle (x + (r / 2) • ν) x₀ (x - (r / 2) • ν)
        rw [dist_comm x₀] at htri
        have hdist12 : dist (x + (r / 2) • ν) (x - (r / 2) • ν) = r := by
          rw [dist_eq_norm]
          have hre : (x + (r / 2) • ν) - (x - (r / 2) • ν) = r • ν := by module
          rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hν_norm, mul_one]
        linarith
      have hahlf := (ext.ahlfors_regularity M y (r / 2) (by positivity)
        ((hBy_sub.trans hBx).trans hB)
        (le_trans (h.mono (r / 2) r₀ (by positivity) hr2_le) hh)).2.2 hyK
      have hsub_E : M.K ∩ Metric.ball y (r / 2) ⊆ E ∩ Metric.ball x r := fun z ⟨hzK, hzB⟩ =>
        ⟨hEν.2.2.1 ⟨hzK, hBx (hBy_sub hzB)⟩, hBy_sub hzB⟩
      have hE_fin_B : hausdorffEuc (N - 1) (E ∩ Metric.ball x r) < ⊤ := by
        have hsub : E ∩ Metric.ball x r ⊆ (K_loc ∩ Metric.ball x₀ r₀) ∪ (E \ M.K) := fun z ⟨hzE, hzB⟩ => by
          by_cases hzK : z ∈ M.K; exact Or.inl ⟨⟨hzK, hBx hzB⟩, hBx hzB⟩; exact Or.inr ⟨hzE, hzK⟩
        exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
          (ENNReal.add_lt_top.mpr ⟨hK_fin, hEν.2.2.2.2.2⟩)
      have hmono := ENNReal.toReal_mono (ne_of_lt hE_fin_B) (measure_mono hsub_E)
      have hC_ge : (2 : ℝ) ^ (N - 1) * ext.C_Ahlf ≤ C_ext := le_trans (le_max_left _ _) (le_max_right _ _)
      have hinv : C_ext⁻¹ ≤ ext.C_Ahlf⁻¹ * (1 / 2 : ℝ) ^ (N - 1) := by
        have h1 : C_ext⁻¹ ≤ ((2 : ℝ) ^ (N - 1) * ext.C_Ahlf)⁻¹ :=
          inv_anti₀ (mul_pos (by positivity) (by linarith [ext.hC_Ahlf])) hC_ge
        have heq : ((2 : ℝ) ^ (N - 1) * ext.C_Ahlf)⁻¹ = ext.C_Ahlf⁻¹ * (1 / 2 : ℝ) ^ (N - 1) := by
          rw [mul_inv, ← inv_pow, ← one_div, mul_comm]
        linarith
      calc C_ext⁻¹ * r ^ (N - 1)
          ≤ (ext.C_Ahlf⁻¹ * (1 / 2 : ℝ) ^ (N - 1)) * r ^ (N - 1) :=
            mul_le_mul_of_nonneg_right hinv (pow_nonneg (le_of_lt hr) _)
        _ = ext.C_Ahlf⁻¹ * (r / 2) ^ (N - 1) := by rw [show r / 2 = (1 / 2) * r by ring, mul_pow]; ring
        _ ≤ (hausdorffEuc (N - 1) (M.K ∩ Metric.ball y (r / 2))).toReal := hahlf
        _ ≤ (hausdorffEuc (N - 1) (E ∩ Metric.ball x r)).toReal := hmono
    · -- B(x, r/2) is disjoint from M.K: apply Part (1) at radius r/2
      rw [Set.not_nonempty_iff_eq_empty] at hhit
      have hBx2 : Metric.ball x (r / 2) ⊆ Metric.ball x₀ r₀ \ M.K := fun z hz =>
        ⟨hBx (Metric.ball_subset_ball (by linarith) hz), fun hzK => by
          have : z ∈ M.K ∩ Metric.ball x (r / 2) := ⟨hzK, hz⟩
          rw [hhit] at this; exact this⟩
      have hx_notK : x ∉ M.K := (hBx2 (Metric.mem_ball_self (by positivity))).2
      have h1 := hpart1 x ⟨hxE, hx_notK⟩ (r / 2) (by positivity) hBx2
      have hE_fin_B : hausdorffEuc (N - 1) (E ∩ Metric.ball x r) < ⊤ := by
        have hsub : E ∩ Metric.ball x r ⊆ (K_loc ∩ Metric.ball x₀ r₀) ∪ (E \ M.K) := fun z ⟨hzE, hzB⟩ => by
          by_cases hzK : z ∈ M.K; exact Or.inl ⟨⟨hzK, hBx hzB⟩, hBx hzB⟩; exact Or.inr ⟨hzE, hzK⟩
        exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
          (ENNReal.add_lt_top.mpr ⟨hK_fin, hEν.2.2.2.2.2⟩)
      have hle := le_trans h1 (measure_mono (inter_subset_inter_right E (Metric.ball_subset_ball (show r / 2 ≤ r by linarith))))
      have hto := ENNReal.toReal_mono (ne_of_lt hE_fin_B) hle
      rw [ENNReal.toReal_ofReal (by positivity)] at hto
      have hC_ge : (2 : ℝ) ^ (N - 1) / c_ext_N ≤ C_ext := le_trans (le_max_right _ _) (le_max_right _ _)
      have hinv : C_ext⁻¹ ≤ c_ext_N * (1 / 2 : ℝ) ^ (N - 1) := by
        have h1' : C_ext⁻¹ ≤ ((2 : ℝ) ^ (N - 1) / c_ext_N)⁻¹ := inv_anti₀ (by positivity) hC_ge
        have heq : ((2 : ℝ) ^ (N - 1) / c_ext_N)⁻¹ = c_ext_N * (1 / 2 : ℝ) ^ (N - 1) := by
          rw [inv_div, div_eq_mul_inv, ← inv_pow, ← one_div]
        linarith
      calc C_ext⁻¹ * r ^ (N - 1)
          ≤ (c_ext_N * (1 / 2 : ℝ) ^ (N - 1)) * r ^ (N - 1) :=
            mul_le_mul_of_nonneg_right hinv (pow_nonneg (le_of_lt hr) _)
        _ = c_ext_N * (r / 2) ^ (N - 1) := by rw [show r / 2 = (1 / 2) * r by ring, mul_pow]; ring
        _ ≤ (hausdorffEuc (N - 1) (E ∩ Metric.ball x r)).toReal := hto
  · -- Upper bound: split E ∩ B(x, r) into (M.K ∩ B(x, r)) ∪ ((E \ M.K) ∩ B(x, r))
    have hK_ub : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x r) ≤ ENNReal.ofReal (ext.C_Ahlf * r ^ (N - 1)) := by
      have hr_le : r ≤ r₀ := by
        have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν.1
        have hp1 : x + (r / 2) • ν ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), hν_norm, mul_one]; linarith
        have hp2 : x - (r / 2) • ν ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), hν_norm, mul_one]; linarith
        have htri := dist_triangle (x + (r / 2) • ν) x₀ (x - (r / 2) • ν)
        rw [dist_comm x₀] at htri
        have hdist12 : dist (x + (r / 2) • ν) (x - (r / 2) • ν) = r := by
          rw [dist_eq_norm]
          have hre : (x + (r / 2) • ν) - (x - (r / 2) • ν) = r • ν := by module
          rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hν_norm, mul_one]
        have hd1 : dist (x + (r / 2) • ν) x₀ < r₀ := hBx hp1
        have hd2 : dist (x - (r / 2) • ν) x₀ < r₀ := hBx hp2
        -- Wait: we only get r < 2 * r₀ here; for B(x, r) ⊆ B(x₀, r₀) in fact r ≤ r₀!
        -- Prove r ≤ r₀ directly using x_0 and the opposite direction of (x - x₀)!
        by_contra hgt; push Not at hgt
        by_cases hxx : x = x₀
        · subst hxx
          have hp : x + ((r + r₀) / 2) • ν ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith), hν_norm, mul_one]; linarith
          have hlt : dist (x + ((r + r₀) / 2) • ν) x < r₀ := hBx hp
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith), hν_norm, mul_one] at hlt
          linarith
        · have hd_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
          let u : Euc N := ‖x - x₀‖⁻¹ • (x - x₀)
          have hu_norm : ‖u‖ = 1 := by
            dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ (ne_of_gt hd_pos)]
          let p := x + ((r + r₀) / 2) • u
          have hp : p ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm]
            simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
            rw [abs_of_pos (by linarith)]
            linarith
          have hlt : ‖p - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hBx hp
          have hpeq : p - x₀ = (‖x - x₀‖ + (r + r₀) / 2) • u := by
            dsimp only [p, u]
            rw [add_sub_right_comm, add_smul, smul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hd_pos), one_smul]
          rw [hpeq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_norm, mul_one] at hlt
          linarith
      exact (ext.ahlfors_regularity M x r hr (hBx.trans hB) (le_trans (h.mono r r₀ hr hr_le) hh)).2.1
    -- Bound H^{N-1}(∂^* Ωp ∩ (B(x₀, r₀) \ M.K) ∩ B(x, r)) via mag12_slab_cap_union + cancellation
    have hslab_ae := ext.mag12_slab_cap_union Ωp (Metric.ball x₀ r₀) x₀ x ν r (betaK K_loc x₀ r₀ * r₀)
      Metric.isOpen_ball hequiv.1.1 hequiv.2.1 hr
      (mul_nonneg (betaK_nonneg hN hr₀ ⟨hx₀, Metric.mem_ball_self hr₀⟩) (le_of_lt hr₀))
      hν.1 hBx
      (measure_mono_null (Set.sdiff_subset_sdiff_left
        (show (Metric.ball x r ∩ { y | betaK K_loc x₀ r₀ * r₀ < inner ℝ (y - x₀) ν }) ⊆
            polarCapPos x₀ r₀ (betaK K_loc x₀ r₀ * r₀) ν from fun y ⟨hy1, hy2⟩ => ⟨hBx hy1, hy2⟩)) hequiv.1.2.2.1)
      (measure_mono_null (inter_subset_inter_right Ωp
        (show (Metric.ball x r ∩ { y | inner ℝ (y - x₀) ν < -(betaK K_loc x₀ r₀ * r₀) }) ⊆
            polarCapNeg x₀ r₀ (betaK K_loc x₀ r₀ * r₀) ν from fun y ⟨hy1, hy2⟩ =>
              ⟨hBx hy1, by have hy2' : inner ℝ (y - x₀) ν < -(betaK K_loc x₀ r₀ * r₀) := hy2; linarith⟩)) hequiv.1.2.2.2)
    have hUK_open : IsOpen (Metric.ball x₀ r₀ \ M.K) := by
      obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
      have heq : Metric.ball x₀ r₀ \ M.K = Metric.ball x₀ r₀ \ F := by
        ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, hB a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
      rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
    have hrad_bound : ∀ᵐ r' ∂(volume.restrict (Ioo 0 r)),
        hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r') ≤
          ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r' ^ (N - 1)) := by
      filter_upwards [hslab_ae, ae_restrict_mem measurableSet_Ioo] with r' ⟨hper_le, _⟩ hr'
      let S_slab := { y : Euc N | |inner ℝ (y - x₀) ν| ≤ betaK K_loc x₀ r₀ * r₀ }
      let Q' := Ωp ∪ (Metric.ball x r' ∩ S_slab)
      have hS_meas : MeasurableSet S_slab :=
        (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const).abs continuous_const).measurableSet
      have hQ'_meas : MeasurableSet Q' := hequiv.1.1.union (measurableSet_ball.inter hS_meas)
      have hQ'_obs : Q' ∈ ObstacleClass K_loc x₀ r₀ ν := by
        refine ⟨hQ'_meas, fun y hy => hy.elim (fun h => hequiv.1.2.1 h) (fun h => hBx (Metric.ball_subset_ball (le_of_lt hr'.2) h.1)),
          measure_mono_null (Set.sdiff_subset_sdiff_right subset_union_left) hequiv.1.2.2.1, ?_⟩
        have hdisj : Disjoint (Metric.ball x r' ∩ S_slab) (polarCapNeg x₀ r₀ (betaK K_loc x₀ r₀ * r₀) ν) :=
          Set.disjoint_left.mpr fun y ⟨_, hyS⟩ ⟨_, hyNeg⟩ => by
            have hyS' : |inner ℝ (y - x₀) ν| ≤ betaK K_loc x₀ r₀ * r₀ := hyS
            linarith [(abs_le.mp hyS').1]
        have heq : Q' ∩ polarCapNeg x₀ r₀ (betaK K_loc x₀ r₀ * r₀) ν =
            Ωp ∩ polarCapNeg x₀ r₀ (betaK K_loc x₀ r₀ * r₀) ν := by
          dsimp only [Q']; rw [union_inter_distrib_right, hdisj.inter_eq, union_empty]
        rw [heq]; exact hequiv.1.2.2.2
      have hQ'_perB_fin : perimeter Q' (Metric.ball x₀ r₀) < ⊤ :=
        lt_of_le_of_lt hper_le (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt
          (perimeter_mono_open hequiv.1.1 (Metric.isOpen_ball.sdiff isClosed_closedBall) Set.sdiff_subset) hequiv.2.1,
          ENNReal.ofReal_lt_top⟩)
      -- On W_out := B(x₀, r₀) \ closedBall x r', Q' agrees with Ωp!
      let W_out := Metric.ball x₀ r₀ \ Metric.closedBall x r'
      have hW_out_open : IsOpen W_out := Metric.isOpen_ball.sdiff isClosed_closedBall
      have hQ'_eq_out : Q' ∩ W_out = Ωp ∩ W_out := by
        ext y; simp only [Q', W_out, mem_inter_iff, mem_union, Set.mem_sdiff]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.elim id (fun h => absurd (Metric.ball_subset_closedBall h.1) h3), h2, h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨Or.inl h1, h2, h3⟩⟩
      have hred_out : reducedBoundary Q' ∩ W_out = reducedBoundary Ωp ∩ W_out :=
        reducedBoundary_eq_on_open hW_out_open hQ'_eq_out
      have hQ'_per_out : perimeter Ωp W_out = hausdorffEuc (N - 1) (reducedBoundary Q' ∩ W_out) := by
        rw [hred_out]
        exact ext.afp00_degiorgi_perim Ωp W_out hW_out_open hequiv.1.1
          (lt_of_le_of_lt (perimeter_mono_open hequiv.1.1 hW_out_open Set.sdiff_subset) hequiv.2.1)
      have hQ'_perB_split : perimeter Q' (Metric.ball x₀ r₀) =
          perimeter Ωp W_out + hausdorffEuc (N - 1) (reducedBoundary Q' ∩ (Metric.ball x₀ r₀ ∩ Metric.closedBall x r')) := by
        rw [ext.afp00_degiorgi_perim Q' (Metric.ball x₀ r₀) Metric.isOpen_ball hQ'_meas hQ'_perB_fin, hQ'_per_out]
        have hunion : reducedBoundary Q' ∩ Metric.ball x₀ r₀ =
            (reducedBoundary Q' ∩ W_out) ∪ (reducedBoundary Q' ∩ (Metric.ball x₀ r₀ ∩ Metric.closedBall x r')) := by
          ext y; simp only [W_out, mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
        have hdisj : Disjoint (reducedBoundary Q' ∩ W_out)
            (reducedBoundary Q' ∩ (Metric.ball x₀ r₀ ∩ Metric.closedBall x r')) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h1.2.2 h2.2.2
        have hmeas_c : MeasurableSet (Metric.ball x₀ r₀ ∩ Metric.closedBall x r') :=
          measurableSet_ball.inter isClosed_closedBall.measurableSet
        -- Use measure_inter_add_sdiff on measurable closedBall x r'!
        have hcompl := measure_inter_add_sdiff (μ := hausdorffEuc (N - 1))
          (reducedBoundary Q' ∩ Metric.ball x₀ r₀) (isClosed_closedBall (x := x) (ε := r')).measurableSet
        have h1 : (reducedBoundary Q' ∩ Metric.ball x₀ r₀) ∩ Metric.closedBall x r' =
            reducedBoundary Q' ∩ (Metric.ball x₀ r₀ ∩ Metric.closedBall x r') := by ext y; simp; tauto
        have h2 : (reducedBoundary Q' ∩ Metric.ball x₀ r₀) \ Metric.closedBall x r' =
            reducedBoundary Q' ∩ W_out := by ext y; simp [W_out]; tauto
        rw [← hcompl, h1, h2, add_comm]
      -- Cancel finite perimeter Ωp W_out to get H^{N-1}(∂^* Q' ∩ closedBall x r') ≤ (ω_S + 2 ω_{N-1}) r'^{N-1}!
      have hQ'_in_ball : hausdorffEuc (N - 1) (reducedBoundary Q' ∩ (Metric.ball x₀ r₀ ∩ Metric.closedBall x r')) ≤
          ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r' ^ (N - 1)) := by
        rw [hQ'_perB_split] at hper_le
        have hfin_out : perimeter Ωp W_out ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (perimeter_mono_open hequiv.1.1 hW_out_open Set.sdiff_subset) hequiv.2.1)
        exact (ENNReal.add_le_add_iff_left hfin_out).mp hper_le
      -- Now use minimality of Ωp vs Q' on B(x₀, r₀) \ M.K and cancel W_out \ M.K!
      have hmin_Q' : perimeter Ωp (Metric.ball x₀ r₀ \ M.K) ≤ perimeter Q' (Metric.ball x₀ r₀ \ M.K) := by
        rw [← hBK_eq]; exact hequiv.2.2.2.1 ν Q' hν_loc hQ'_obs
      have hΩp_UK_fin : perimeter Ωp (Metric.ball x₀ r₀ \ M.K) < ⊤ :=
        lt_of_le_of_lt (perimeter_mono_open hequiv.1.1 hUK_open Set.sdiff_subset) hequiv.2.1
      have hQ'_UK_fin : perimeter Q' (Metric.ball x₀ r₀ \ M.K) < ⊤ :=
        lt_of_le_of_lt (perimeter_mono_open hQ'_meas hUK_open Set.sdiff_subset) hQ'_perB_fin
      rw [ext.afp00_degiorgi_perim Ωp (Metric.ball x₀ r₀ \ M.K) hUK_open hequiv.1.1 hΩp_UK_fin,
          ext.afp00_degiorgi_perim Q' (Metric.ball x₀ r₀ \ M.K) hUK_open hQ'_meas hQ'_UK_fin] at hmin_Q'
      have hsplit_Ωp := (measure_inter_add_sdiff (μ := hausdorffEuc (N - 1))
        (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K))
        (isClosed_closedBall (x := x) (ε := r')).measurableSet).symm
      have hsplit_Q' := (measure_inter_add_sdiff (μ := hausdorffEuc (N - 1))
        (reducedBoundary Q' ∩ (Metric.ball x₀ r₀ \ M.K))
        (isClosed_closedBall (x := x) (ε := r')).measurableSet).symm
      have hdiff_eq : (reducedBoundary Q' ∩ (Metric.ball x₀ r₀ \ M.K)) \ Metric.closedBall x r' =
          (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K)) \ Metric.closedBall x r' := by
        ext y; simp only [Set.mem_sdiff, mem_inter_iff]
        have hiff : y ∈ Metric.ball x₀ r₀ → y ∉ Metric.closedBall x r' → (y ∈ reducedBoundary Q' ↔ y ∈ reducedBoundary Ωp) := by
          intro hyB hynotC
          have hyW : y ∈ W_out := ⟨hyB, hynotC⟩
          have := Set.ext_iff.mp hred_out y
          simp only [mem_inter_iff] at this
          exact ⟨fun h => (this.mp ⟨h, hyW⟩).1, fun h => (this.mpr ⟨h, hyW⟩).1⟩
        constructor <;> rintro ⟨⟨h1, h2, h3⟩, h4⟩
        · exact ⟨⟨(hiff h2 h4).mp h1, h2, h3⟩, h4⟩
        · exact ⟨⟨(hiff h2 h4).mpr h1, h2, h3⟩, h4⟩
      rw [hsplit_Ωp, hsplit_Q', hdiff_eq] at hmin_Q'
      have hfin_d : hausdorffEuc (N - 1) ((reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K)) \ Metric.closedBall x r') ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
          (by rw [← ext.afp00_degiorgi_perim Ωp (Metric.ball x₀ r₀ \ M.K) hUK_open hequiv.1.1 hΩp_UK_fin]; exact hΩp_UK_fin))
      have hle_c := (ENNReal.add_le_add_iff_right hfin_d).mp hmin_Q'
      have hsub1 : reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r' ⊆
          (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K)) ∩ Metric.closedBall x r' :=
        inter_subset_inter_right _ Metric.ball_subset_closedBall
      have hsub2 : (reducedBoundary Q' ∩ (Metric.ball x₀ r₀ \ M.K)) ∩ Metric.closedBall x r' ⊆
          reducedBoundary Q' ∩ (Metric.ball x₀ r₀ ∩ Metric.closedBall x r') := fun y ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩
      exact le_trans (measure_mono hsub1) (le_trans hle_c (le_trans (measure_mono hsub2) hQ'_in_ball))
    -- Exhaust B(x, r) by a sequence of good radii r'_n ↑ r
    have hex_good : ∀ n : ℕ, ∃ r' : ℝ, (1 - 1 / ((n : ℝ) + 2)) * r < r' ∧ r' < r ∧
        hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r') ≤
          ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r ^ (N - 1)) := by
      intro n
      let a := (1 - 1 / ((n : ℝ) + 2)) * r
      have ha_pos : 0 < a := by
        dsimp only [a]; have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        exact mul_pos (by linarith) hr
      have ha_lt : a < r := by
        dsimp only [a]
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have h2 : (1 - 1 / ((n : ℝ) + 2)) * r < 1 * r := mul_lt_mul_of_pos_right (by linarith) hr
        linarith
      have hIoo_pos : (volume.restrict (Ioo 0 r)) (Ioo a r) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo (le_of_lt ha_pos) le_rfl), Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)).ne'
      have hex_r' : ∃ r' ∈ Ioo a r,
          hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r') ≤
            ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r' ^ (N - 1)) := by
        by_contra hno; push Not at hno
        have hsub : Ioo a r ⊆ { r' : ℝ | ¬ (hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r') ≤
            ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r' ^ (N - 1))) } :=
          fun r' hr' => not_le.mpr (hno r' hr')
        exact hIoo_pos (measure_mono_null hsub hrad_bound)
      obtain ⟨r', hr'_in, hr'_good⟩ := hex_r'
      refine ⟨r', hr'_in.1, hr'_in.2, le_trans hr'_good (ENNReal.ofReal_le_ofReal ?_)⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (lt_trans ha_pos hr'_in.1)) (le_of_lt hr'_in.2) _) hω_nn
    choose rseq hrseq_lo hrseq_hi hrseq_bd using hex_good
    let rmax : ℕ → ℝ := fun n => Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one rseq
    have hrmax_mono : Monotone rmax := fun m n hmn =>
      Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hmn 1)) _
    have hrmax_bd : ∀ n, hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x (rmax n)) ≤
        ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r ^ (N - 1)) := by
      intro n
      obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n)) rseq
      rw [show rmax n = rseq k from hk_eq]; exact hrseq_bd k
    have hunion_r : reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r =
        ⋃ n : ℕ, reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x (rmax n) := by
      ext y; simp only [mem_inter_iff, mem_iUnion, Metric.mem_ball]
      constructor
      · rintro ⟨h1, hyB⟩
        have hpos : 0 < r - dist y x := by linarith
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hpos hr)
        refine ⟨n, h1, ?_⟩
        have h1' : (1 : ℝ) / ((n : ℝ) + 2) < (r - dist y x) / r :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
        have h2' := (lt_div_iff₀ hr).mp h1'
        have hle_max : rseq n ≤ rmax n := Finset.le_sup' rseq (Finset.mem_range.mpr (Nat.lt_succ_self n))
        linarith [hrseq_lo n]
      · rintro ⟨n, h1, hyB⟩
        refine ⟨h1, lt_trans hyB ?_⟩
        obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n)) rseq
        rw [show rmax n = rseq k from hk_eq]; exact hrseq_hi k
    have hR_ub : hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r) ≤
        ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r ^ (N - 1)) := by
      rw [hunion_r]
      have hmono_set : Monotone (fun n => reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x (rmax n)) :=
        fun m n hmn => inter_subset_inter_right _ (Metric.ball_subset_ball (hrmax_mono hmn))
      rw [hmono_set.measure_iUnion]
      exact iSup_le hrmax_bd
    -- Combine M.K ∩ B(x, r), (E \ M.K) \ ∂^* Ωp (null), and ∂^* Ωp ∩ (B \ M.K) ∩ B(x, r)
    have hcov_E : E ∩ Metric.ball x r ⊆
        (M.K ∩ Metric.ball x r) ∪
        ((E \ K_loc) \ reducedBoundary Ωp) ∪
        (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r) := by
      intro y ⟨hyE, hyB⟩
      by_cases hyK : y ∈ M.K
      · exact Or.inl (Or.inl ⟨hyK, hyB⟩)
      · by_cases hyR : y ∈ reducedBoundary Ωp
        · exact Or.inr ⟨⟨hyR, hBx hyB, hyK⟩, hyB⟩
        · exact Or.inl (Or.inr ⟨⟨hyE, fun h => hyK h.1⟩, hyR⟩)
    have hC_ge_ub : ext.C_Ahlf + (unitSphereArea N + 2 * unitBallVol (N - 1)) ≤ C_ext :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    calc hausdorffEuc (N - 1) (E ∩ Metric.ball x r)
        ≤ hausdorffEuc (N - 1) (M.K ∩ Metric.ball x r) +
          hausdorffEuc (N - 1) ((E \ K_loc) \ reducedBoundary Ωp) +
          hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ (Metric.ball x₀ r₀ \ M.K) ∩ Metric.ball x r) :=
          le_trans (measure_mono hcov_E) (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ ENNReal.ofReal (ext.C_Ahlf * r ^ (N - 1)) + 0 +
          ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r ^ (N - 1)) := by
          rw [hequiv.2.2.2.2.1]; exact add_le_add (add_le_add hK_ub le_rfl) hR_ub
      _ = ENNReal.ofReal ((ext.C_Ahlf + (unitSphereArea N + 2 * unitBallVol (N - 1))) * r ^ (N - 1)) := by
          rw [add_zero, ← ENNReal.ofReal_add (mul_nonneg (by linarith [ext.hC_Ahlf]) (pow_nonneg (le_of_lt hr) _))
            (mul_nonneg hω_nn (pow_nonneg (le_of_lt hr) _))]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C_ext * r ^ (N - 1)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_ge_ub (pow_nonneg (le_of_lt hr) _))

end Griffith325
end