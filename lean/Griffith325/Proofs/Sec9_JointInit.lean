module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Kernels.Lemma91_DAG
public import Griffith325.Proofs.Sec3_Equiv
public import Griffith325.Proofs.Sec5_HoleFilling
public import Griffith325.Proofs.Sec6_Scaling
public import Griffith325.Proofs.Sec6_Jump
public import Griffith325.Proofs.Sec6_EtaScale
public import Griffith325.Proofs.Sec7_Stopping
public import Griffith325.Proofs.Sec8_Decay
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 9 (Part 1): Joint Smallness (`lem:joint-small`) and Initialization (`lem:init`)

Wires the already-proved 9-node acyclic constant hierarchy (`Lemma91_DAG.lean`) together with
Propositions 5.3, 6.6, 8.1, 8.3, 8.4, Lemma 3.2, Lemma 6.4, Lemma 8.2, and `[LL23 Lem 4.1]` to prove:
- **Lemma 9.1 (`lem:joint-small`)**: Joint smallness at all scales `0 < r ≤ r₀`.
- **Lemma 9.2 (`lem:init`)**: Initialization from `β_K + J_u⁻¹ + h ≤ ε₄` to joint smallness
  `≤ ε₃` at scale `θ r₀`.
-/

/-- Helper: `IntegrableOn |e(M.u)|^2 (B(x₀, r) \ M.K)` whenever `B(x₀, r) ⊆ Ω` and `h.val r ≤ eps_Ahlf`
(by monotone exhaustion from compactly contained open sub-balls via `M.hloc_fin` and `ext.ahlfors_regularity`). -/
theorem ahlfors_integrable_ball {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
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
      constructor
      · rintro ⟨hxB, hxnot⟩
        exact ⟨hxB, fun hxF => hxnot ⟨hxF, hB (Metric.ball_subset_ball (le_of_lt (hrseq_lt n)) hxB)⟩⟩
      · rintro ⟨hxB, hxnot⟩
        exact ⟨hxB, fun hx => hxnot hx.1⟩
    rw [heq]
    exact measurableSet_ball.diff hF_cl.measurableSet
  have hunion : Metric.ball x₀ r \ M.K = ⋃ n : ℕ, S n := by
    ext x; simp only [S, Set.mem_sdiff, mem_iUnion, Metric.mem_ball]
    constructor
    · rintro ⟨hxB, hxK⟩
      have hpos : 0 < r - dist x x₀ := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hpos hr)
      refine ⟨n, ?_, hxK⟩
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) < (r - dist x x₀) / r :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
      have h2 := (lt_div_iff₀ hr).mp h1
      dsimp only [rseq]; linarith
    · rintro ⟨n, hxB, hxK⟩
      exact ⟨lt_trans hxB (hrseq_lt n), hxK⟩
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
  -- Bound HasFiniteIntegral via monotone convergence on f' = hmeas.mk f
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
    · rw [Set.indicator_of_mem hx]
      rw [hunion] at hx
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ x)
      exact le_trans (le_of_eq (Set.indicator_of_mem hn₀ (fun y => ‖f' y‖ₑ)).symm)
        (le_iSup (fun n => (S n).indicator (fun y => ‖f' y‖ₑ) x) n₀)
    · rw [Set.indicator_of_notMem hx]
      symm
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
    have hae_n : f =ᵐ[volume.restrict (S n)] f' :=
      ae_restrict_of_ae_restrict_of_subset hSn_sub hf'_ae
    have hcongr : ∫⁻ x in S n, ‖f x‖ₑ = ∫⁻ x in S n, ‖f' x‖ₑ :=
      lintegral_congr_ae (hae_n.mono fun x hx => by dsimp only; rw [hx])
    rw [← hcongr]
    have h1 : ∫⁻ x in S n, ‖f x‖ₑ = ENNReal.ofReal (∫ x in S n, f x) := by
      have hof : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x => by
        rw [Real.eNorm_eq_ofReal (hf_nn x)]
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
      have hr_pow : (rseq n) ^ (N - 1) ≤ r ^ (N - 1) :=
        pow_le_pow_left₀ (le_of_lt (hrseq_pos n)) (le_of_lt (hrseq_lt n)) _
      have hCbar_nn : 0 ≤ ext.Cbar_Ahlf := by linarith [ext.hCbar_Ahlf]
      exact le_trans hmul (mul_le_mul_of_nonneg_right hr_pow hCbar_nn)
    exact ENNReal.ofReal_le_ofReal hint_le
  rw [HasFiniteIntegral, hlint_eq, hsup_eq]
  exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top

/-- Helper: existence of a minimal separating extension of `M.K` on any flat sub-ball `B(x₀, r) ⊆ Ω`. -/
theorem exists_min_sep_ext_ball {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x₀ : Euc N} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ M.K) (hB : Metric.ball x₀ r ⊆ Ω)
    (hh : h.val r ≤ ext.eps_Ahlf) (hβ : betaK M.K x₀ r ≤ 1 / 2) :
    ∃ E : Set (Euc N), IsMinSepExt M.K E x₀ r := by
  have hK_cl : IsRelClosedIn (M.K ∩ Metric.ball x₀ r) (Metric.ball x₀ r) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := M.hK_closed
    refine ⟨inter_subset_right, F, hF_cl, ?_⟩
    rw [hKF, inter_assoc, inter_eq_right.mpr hB]
  have hK_coral : IsCoral (M.K ∩ Metric.ball x₀ r) := by
    intro z ⟨hzK, hzB⟩ s hs
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
    have hsub : M.K ∩ Metric.ball z (min s δ) ⊆ (M.K ∩ Metric.ball x₀ r) ∩ Metric.ball z s := by
      intro w ⟨hwK, hwB⟩
      exact ⟨⟨hwK, hδ_sub (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩,
        Metric.ball_subset_ball (min_le_left _ _) hwB⟩
    exact lt_of_lt_of_le (M.hK_coral z hzK (min s δ) (lt_min hs hδ_pos)) (measure_mono hsub)
  have hK_fin : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x₀ r) ∩ Metric.ball x₀ r) < ⊤ := by
    rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r hr hB hh).2.1 ENNReal.ofReal_lt_top
  have hdir : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ r) x₀ r u = betaKDir M.K x₀ r u := fun u => by
    unfold betaKDir; rw [inter_assoc, inter_self]
  have hbeta : betaK (M.K ∩ Metric.ball x₀ r) x₀ r = betaK M.K x₀ r := by
    unfold betaK; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
  obtain ⟨⟨νstar, Ωstar, _, _, _, _, _, _, hE_min, _⟩, _⟩ :=
    theorem_3_1_part3_equiv hN ext hr hK_cl hK_coral ⟨hx₀, Metric.mem_ball_self hr⟩ (by rwa [hbeta]) hK_fin
  set E := ((M.K ∩ Metric.ball x₀ r) ∩ Metric.ball x₀ r) ∪
    (sptPerimeter Ωstar (Metric.ball x₀ r) \ (M.K ∩ Metric.ball x₀ r))
  refine ⟨E, ?_, ?_⟩
  · rcases hE_min.1 with ⟨ν, hν, h1, h2, h3, h4, h5, h6⟩
    refine ⟨ν, ⟨hν.1, by rw [← hdir, ← hbeta]; exact hν.2⟩, h1, h2, ?_, ?_, h5, ?_⟩
    · exact h3.trans' (by rw [inter_assoc, inter_self])
    · intro y hy; rw [← hbeta]; exact h4 y hy
    · have heq : E \ M.K = E \ (M.K ∩ Metric.ball x₀ r) := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨hzE, hzK⟩; exact ⟨hzE, fun h => hzK h.1⟩
        · rintro ⟨hzE, hnot⟩; exact ⟨hzE, fun hzK => hnot ⟨hzK, h1.1 hzE⟩⟩
      rwa [heq]
  · have hCsep : Csep (M.K ∩ Metric.ball x₀ r) x₀ r = Csep M.K x₀ r := by
      ext F
      simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hdir, hbeta, inter_assoc, inter_self]
      constructor <;> rintro ⟨ν, hν, h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨ν, hν, h1, h2, h3, h4, h5, ?_⟩
      · have heq : F \ M.K = F \ (M.K ∩ Metric.ball x₀ r) := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
        rwa [heq]
      · have heq : F \ (M.K ∩ Metric.ball x₀ r) = F \ M.K := by
          ext z; simp only [Set.mem_sdiff, mem_inter_iff]
          constructor
          · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
          · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
        rwa [heq]
    have hE_diff : E \ M.K = E \ (M.K ∩ Metric.ball x₀ r) := by
      rcases hE_min.1 with ⟨_, _, h1, _⟩
      ext z; simp only [Set.mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hzE, hzK⟩; exact ⟨hzE, fun h => hzK h.1⟩
      · rintro ⟨hzE, hnot⟩; exact ⟨hzE, fun hzK => hnot ⟨hzK, h1.1 hzE⟩⟩
    rw [hE_diff, hE_min.2]
    unfold etaK
    rw [hCsep]
    congr 1; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨F, hF, rfl⟩; refine ⟨F, hF, ?_⟩)
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ (M.K ∩ Metric.ball x₀ r) = F \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
        · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
      rw [heq]
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ (M.K ∩ Metric.ball x₀ r) = F \ M.K := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨hzF, hnot⟩; exact ⟨hzF, fun hzK => hnot ⟨hzK, h1.1 hzF⟩⟩
        · rintro ⟨hzF, hzK⟩; exact ⟨hzF, fun h => hzK h.1⟩
      rw [heq]

set_option maxHeartbeats 1200000 in
/-- **Lemma 9.1 (`lem:joint-small`)**: Joint smallness at all scales `0 < r ≤ r₀`. -/
theorem lemma_9_1_joint_small {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ε₁ ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ) (E₀ : Set (Euc N)),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        IsMinSepExt M.K E₀ x₀ r₀ →
        0 < jumpNorm M.u M.K Ω x₀ r₀ →
        betaK M.K x₀ r₀ + omegaU M.u M.K Ω x₀ r₀ +
          badMass M.K E₀ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
          etaK M.K x₀ r₀ + (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ + h.val r₀ ≤ ε₂ →
        ∀ r : ℝ, 0 < r → r ≤ r₀ →
          0 < jumpNorm M.u M.K Ω x₀ r ∧
          ∀ E_r : Set (Euc N), IsMinSepExt M.K E_r x₀ r →
            betaK M.K x₀ r + omegaU M.u M.K Ω x₀ r +
              badMass M.K E_r (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r +
              etaK M.K x₀ r + (jumpNorm M.u M.K Ω x₀ r)⁻¹ + h.val r ≤ ε₁ := by
  obtain ⟨c_ext_N, C_ext, hc_ext, hC_ext, hahlf_ext⟩ := lemma_3_2_ext_ahlfors hN ext
  obtain ⟨C_flat, hC_flat, hhole2⟩ := prop_5_3_hole_filling_part2 hN ext
  obtain ⟨C_jump, hC_jump, hjump⟩ := prop_6_6_jump_scale hN ext
  obtain ⟨C_def, eps_flat, hC_def, heps_flat, hdefect⟩ := prop_8_1_defect hN ext
  obtain ⟨C_mscale, hC_mscale, hmscale⟩ := lemma_8_2_bad_mass_scale hN ext
  obtain ⟨C_mass, hC_mass, hmass⟩ := prop_8_3_mass_decay hN ext
  obtain ⟨C_el, hC_el, hel⟩ := prop_8_4_energy_decay hN ext
  -- Build opaque helper functions so JointSmallParams P stays compact for whnf
  obtain ⟨f_eps_el, hf_eps_el_pos, hf_eps_el_eq⟩ : ∃ f : ℝ → ℝ,
      (∀ b, 0 < b → 0 < f b) ∧
      ∀ b (hb : 0 < b) (hb1 : b ≤ 1),
        f b = min (min (Classical.choose_spec (hel b hb hb1)).choose
                       (Classical.choose (hmscale b hb hb1) / 2))
                  (min (1 / 100) (min (kappaZero / 4)
                    (ε₁ / (6 * (b⁻¹ + b ^ (1 - (N : ℤ)) + C_flat * b ^ (1 - (N : ℤ)) +
                      2 * C_mscale * b ^ (1 - (N : ℤ)) + 2))))) := by
    refine ⟨fun b => if hb : 0 < b ∧ b ≤ 1 then
      min (min (Classical.choose_spec (hel b hb.1 hb.2)).choose
               (Classical.choose (hmscale b hb.1 hb.2) / 2))
          (min (1 / 100) (min (kappaZero / 4)
            (ε₁ / (6 * (b⁻¹ + b ^ (1 - (N : ℤ)) + C_flat * b ^ (1 - (N : ℤ)) +
              2 * C_mscale * b ^ (1 - (N : ℤ)) + 2)))))
      else 1, ?_, ?_⟩
    · intro b hb
      dsimp only
      split_ifs with h
      · have h1 : 0 < (Classical.choose_spec (hel b h.1 h.2)).choose :=
          (Classical.choose_spec (Classical.choose_spec (hel b h.1 h.2))).2.1
        have h2 : 0 < Classical.choose (hmscale b h.1 h.2) :=
          (Classical.choose_spec (hmscale b h.1 h.2)).1
        have hden : 0 < 6 * (b⁻¹ + b ^ (1 - (N : ℤ)) + C_flat * b ^ (1 - (N : ℤ)) +
            2 * C_mscale * b ^ (1 - (N : ℤ)) + 2) := by
          have hb_z : 0 < b ^ (1 - (N : ℤ)) := zpow_pos hb _
          have hCf : 0 < C_flat := by linarith
          have hCm : 0 < C_mscale := by linarith
          positivity
        have hk0 : (0 : ℝ) < kappaZero / 4 := by unfold kappaZero; norm_num
        exact lt_min (lt_min h1 (by positivity)) (lt_min (by norm_num) (lt_min hk0 (div_pos hε₁ hden)))
      · norm_num
    · intro b hb hb1; simp [hb, hb1]
  obtain ⟨f_eps_mass, hf_eps_mass_pos, hf_eps_mass_eq⟩ : ∃ f : ℝ → ℝ,
      (∀ b, 0 < b → 0 < f b) ∧
      ∀ b (hb : 0 < b) (hb1 : b ≤ 1), f b = Classical.choose (hmass b hb hb1) := by
    refine ⟨fun b => if hb : 0 < b ∧ b ≤ 1 then Classical.choose (hmass b hb.1 hb.2) else 1, ?_, ?_⟩
    · intro b _
      dsimp only
      split_ifs with h
      · exact (Classical.choose_spec (hmass b h.1 h.2)).1
      · norm_num
    · intro b hb hb1; simp [hb, hb1]
  obtain ⟨f_C_el_b, hf_C_el_b_ge, hf_C_el_b_eq⟩ : ∃ f : ℝ → ℝ,
      (∀ b, 0 < b → 1 ≤ f b) ∧
      ∀ b (hb : 0 < b) (hb1 : b ≤ 1), f b = Classical.choose (hel b hb hb1) := by
    refine ⟨fun b => if hb : 0 < b ∧ b ≤ 1 then Classical.choose (hel b hb.1 hb.2) else 1, ?_, ?_⟩
    · intro b _
      dsimp only
      split_ifs with h
      · exact (Classical.choose_spec (Classical.choose_spec (hel b h.1 h.2))).1
      · norm_num
    · intro b hb hb1; simp [hb, hb1]
  obtain ⟨f_lam_LL, hf_lam_LL_pos, hf_lam_LL_eq⟩ : ∃ f : ℝ → ℝ → ℝ,
      (∀ δ₁ b, 0 < δ₁ → 0 < b → 0 < f δ₁ b) ∧
      ∀ δ₁ b (h1 : 0 < 2 * kappaZero⁻¹ * δ₁) (h2 : 2 * kappaZero⁻¹ * δ₁ ≤ ext.eps_star)
        (h3 : 0 < kappaZero⁻¹ * b) (h4 : kappaZero⁻¹ * b ≤ 1 / 2),
        f δ₁ b = Classical.choose (ext.ll23_lemma_4_1 C_ext hC_ext (2 * kappaZero⁻¹ * δ₁)
          (kappaZero⁻¹ * b) h1 h2 h3 h4) := by
    refine ⟨fun δ₁ b => if h : 0 < 2 * kappaZero⁻¹ * δ₁ ∧ 2 * kappaZero⁻¹ * δ₁ ≤ ext.eps_star ∧
        0 < kappaZero⁻¹ * b ∧ kappaZero⁻¹ * b ≤ 1 / 2 then
      Classical.choose (ext.ll23_lemma_4_1 C_ext hC_ext (2 * kappaZero⁻¹ * δ₁)
        (kappaZero⁻¹ * b) h.1 h.2.1 h.2.2.1 h.2.2.2) else 1, ?_, ?_⟩
    · intro δ₁ b _ _
      dsimp only
      split_ifs with h
      · exact (Classical.choose_spec (ext.ll23_lemma_4_1 C_ext hC_ext (2 * kappaZero⁻¹ * δ₁)
          (kappaZero⁻¹ * b) h.1 h.2.1 h.2.2.1 h.2.2.2)).1
      · norm_num
    · intro δ₁ b h1 h2 h3 h4; dsimp only; rw [dite_eq_left ⟨h1, h2, h3, h4⟩]
  obtain ⟨f_delta_hole, hf_delta_hole_pos, hf_delta_hole_eq⟩ : ∃ f : ℝ → ℝ,
      (∀ κ, 0 < κ → 0 < f κ) ∧
      ∀ κ (hκ : 0 < κ),
        f κ = Classical.choose (prop_5_3_hole_filling_part1 hN ext (min κ 1)
          (lt_min hκ zero_lt_one) (min_le_right _ _)) := by
    refine ⟨fun κ => if hκ : 0 < κ then
      Classical.choose (prop_5_3_hole_filling_part1 hN ext (min κ 1)
        (lt_min hκ zero_lt_one) (min_le_right _ _)) else 1, ?_, ?_⟩
    · intro κ hκ
      dsimp only
      rw [dite_eq_left hκ]
      exact (Classical.choose_spec (prop_5_3_hole_filling_part1 hN ext (min κ 1)
        (lt_min hκ zero_lt_one) (min_le_right _ _))).1
    · intro κ hκ; simp [hκ]
  let P : JointSmallParams N := {
    hN := hN
    C_star := ext.C_star
    C_el := C_el
    C_mass := C_mass
    C_def := C_def
    C_flat := C_flat
    κ₀ := kappaZero
    eps_star := ext.eps_star
    eps_flat := eps_flat
    eps_Ahlf := ext.eps_Ahlf
    hC_star := ext.hC_star
    hC_el := hC_el
    hC_mass := hC_mass
    hC_def := hC_def
    hC_flat := hC_flat
    hκ₀ := ⟨by unfold kappaZero; positivity, by unfold kappaZero; norm_num⟩
    heps_star := ext.heps_star
    heps_flat := heps_flat
    heps_Ahlf := ext.heps_Ahlf.1
    eps_el := f_eps_el
    eps_hole := fun b => min (1 / 100) (b / 8)
    eps_mass := f_eps_mass
    eps_jump_lam1 := (1 / (4 * C_jump)) ^ (4 * (N - 1))
    eps_jump_gam := fun b => min (b / 16) (1 / 64)
    C_el_b := f_C_el_b
    heps_el := hf_eps_el_pos
    heps_hole := fun b hb => lt_min (by norm_num) (by positivity)
    heps_mass := hf_eps_mass_pos
    heps_jump_lam1 := by
      have hCj : 0 < C_jump := by linarith
      exact pow_pos (div_pos zero_lt_one (by positivity)) _
    heps_jump_gam := fun b hb => lt_min (by positivity) (by norm_num)
    hC_el_b := hf_C_el_b_ge
    lam_LL := f_lam_LL
    hlam_LL := hf_lam_LL_pos
    delta_hole := f_delta_hole
    hdelta_hole := hf_delta_hole_pos
  }
  obtain ⟨H⟩ := lemma_9_1_constant_hierarchy P ε₁ hε₁
  have hb_pos : 0 < H.b := H.hb_pos
  have hb_le_half_k0 : H.b ≤ kappaZero / 2 := H.hb_le_half_κ₀
  have hb_lt_quarter : H.b < 1 / 4 := by
    have : kappaZero / 2 < 1 / 4 := by unfold kappaZero; norm_num
    linarith
  have hb_le_one : H.b ≤ 1 := by linarith
  -- Unpack the threshold bounds at b = H.b
  have hδ₁_le_P_el : H.δ₁ ≤ P.eps_el H.b := H.hδ₁_el
  have hP_el_eq : P.eps_el H.b =
      min (min (Classical.choose_spec (hel H.b hb_pos hb_le_one)).choose
               (Classical.choose (hmscale H.b hb_pos hb_le_one) / 2))
          (min (1 / 100) (min (kappaZero / 4)
            (ε₁ / (6 * (H.b⁻¹ + H.b ^ (1 - (N : ℤ)) + C_flat * H.b ^ (1 - (N : ℤ)) +
              2 * C_mscale * H.b ^ (1 - (N : ℤ)) + 2))))) :=
    hf_eps_el_eq H.b hb_pos hb_le_one
  have hδ₁_el_raw : H.δ₁ ≤ (Classical.choose_spec (hel H.b hb_pos hb_le_one)).choose := by
    rw [hP_el_eq] at hδ₁_le_P_el
    exact le_trans hδ₁_le_P_el (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ₁_ms_raw : H.δ₁ ≤ Classical.choose (hmscale H.b hb_pos hb_le_one) / 2 := by
    rw [hP_el_eq] at hδ₁_le_P_el
    exact le_trans hδ₁_le_P_el (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ₁_100 : H.δ₁ ≤ 1 / 100 := by
    rw [hP_el_eq] at hδ₁_le_P_el
    exact le_trans hδ₁_le_P_el (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ₁_k04 : H.δ₁ ≤ kappaZero / 4 := by
    rw [hP_el_eq] at hδ₁_le_P_el
    exact le_trans hδ₁_le_P_el (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ₁_interp : H.δ₁ ≤ ε₁ / (6 * (H.b⁻¹ + H.b ^ (1 - (N : ℤ)) + C_flat * H.b ^ (1 - (N : ℤ)) +
      2 * C_mscale * H.b ^ (1 - (N : ℤ)) + 2)) := by
    rw [hP_el_eq] at hδ₁_le_P_el
    exact le_trans hδ₁_le_P_el (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hδ₅_le_ε₁ : H.δ₅ ≤ ε₁ := by
    linarith [H.hδ₅_le_δ₄, H.hδ₄_le, H.hδ₃_le, H.hδ₂_le, H.hδ₁_le_target, H.hδ₁_pos]
  refine ⟨H.δ₅, H.hδ₅_pos, hδ₅_le_ε₁, ?_⟩
  intro Ω h M x₀ r₀ E₀ hr₀ hx₀ hB hE₀ hj₀_pos hinit
  -- Define discrete scales r_k = H.b^k * r₀ and canonical minimal separating extensions E_k
  let rseq : ℕ → ℝ := fun k => H.b ^ k * r₀
  have hrseq_pos : ∀ k, 0 < rseq k := fun k => mul_pos (pow_pos hb_pos k) hr₀
  have hrseq_le : ∀ k, rseq k ≤ r₀ := fun k => by
    have : H.b ^ k ≤ 1 := pow_le_one₀ (le_of_lt hb_pos) hb_le_one
    dsimp only [rseq]; nlinarith
  have hrseq_succ : ∀ k, rseq (k + 1) = H.b * rseq k := fun k => by
    dsimp only [rseq]; rw [pow_succ]; ring
  let Eseq : ℕ → Set (Euc N) := fun k =>
    if hk : k = 0 then E₀
    else @dite _ (∃ E, IsMinSepExt M.K E x₀ (rseq k)) (Classical.propDecidable _)
      (fun hex => Classical.choose hex) (fun _ => E₀)
  have hEseq0 : Eseq 0 = E₀ := by simp [Eseq]
  -- Prove simultaneously by induction on k that:
  -- IsMinSepExt M.K (Eseq k) x₀ (rseq k), 0 < jumpNorm at rseq k, and the 5 bounds hold!
  have hind : ∀ k : ℕ,
      IsMinSepExt M.K (Eseq k) x₀ (rseq k) ∧
      0 < jumpNorm M.u M.K Ω x₀ (rseq k) ∧
      betaK M.K x₀ (rseq k) ≤ H.δ₁ ∧
      badMass M.K (Eseq k) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (rseq k) ≤ H.δ₂ ∧
      omegaU M.u M.K Ω x₀ (rseq k) ≤ H.δ₃ ∧
      etaK M.K x₀ (rseq k) ≤ H.δ₄ ∧
      (jumpNorm M.u M.K Ω x₀ (rseq k))⁻¹ + h.val (rseq k) ≤ H.δ₅ := by
    intro k
    induction k with
    | zero =>
      have hr0_eq : rseq 0 = r₀ := by simp [rseq]
      rw [hEseq0, hr0_eq]
      have hβ0 := betaK_nonneg hN hr₀ hx₀
      have hω0 := omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x₀) hr₀
      have hm0 := badMass_nonneg (K := M.K) (E := E₀) (τ := stopTau hN ext) (τ₁ := stopTau1 hN ext)
        (M := stopM hN ext) (x₀ := x₀) hr₀
      have hη0 := etaK_nonneg (K := M.K) (x₀ := x₀) hr₀
      have hj0_inv : 0 ≤ (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ := inv_nonneg.mpr (le_of_lt hj₀_pos)
      have hh0 := h.nonneg r₀ hr₀
      refine ⟨hE₀, hj₀_pos,
        by linarith [H.hδ₅_le_δ₄, H.hδ₄_le, H.hδ₃_le, H.hδ₂_le],
        by linarith [H.hδ₅_le_δ₄, H.hδ₄_le, H.hδ₃_le],
        by linarith [H.hδ₅_le_δ₄, H.hδ₄_le],
        by linarith [H.hδ₅_le_δ₄],
        by linarith⟩
    | succ k ih =>
      obtain ⟨hEk, hjk_pos, hβk, hmk, hωk, hηk, hjhk⟩ := ih
      set rk := rseq k
      set Ek := Eseq k
      have hrk_pos : 0 < rk := hrseq_pos k
      have hrk_le : rk ≤ r₀ := hrseq_le k
      have hBk : Metric.ball x₀ rk ⊆ Ω := (Metric.ball_subset_ball hrk_le).trans hB
      have hβk_nn : 0 ≤ betaK M.K x₀ rk := betaK_nonneg hN hrk_pos hx₀
      have hmk_nn : 0 ≤ badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk :=
        badMass_nonneg hrk_pos
      have hωk_nn : 0 ≤ omegaU M.u M.K Ω x₀ rk := omegaU_nonneg hrk_pos
      have hηk_nn : 0 ≤ etaK M.K x₀ rk := etaK_nonneg hrk_pos
      have hjk_inv_nn : 0 ≤ (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := inv_nonneg.mpr (le_of_lt hjk_pos)
      have hhk_nn : 0 ≤ h.val rk := h.nonneg rk hrk_pos
      have hhk_le : h.val rk ≤ ext.eps_Ahlf := le_trans (by linarith) H.hδ₅_Ahlf
      have hprod : betaK M.K x₀ rk *
          badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk ≤ H.δ₁ * H.δ₂ :=
        mul_le_mul hβk hmk hmk_nn (le_of_lt H.hδ₁_pos)
      -- (a) Next flatness β_{k+1} ≤ δ₁ via Prop 8.1 + [LL23 Lem 4.1]
      have hβ_next : betaK M.K x₀ (rseq (k + 1)) ≤ H.δ₁ := by
        rw [hrseq_succ k]
        have hk0_pos : 0 < kappaZero := by unfold kappaZero; positivity
        have hk0_le1 : kappaZero ≤ 1 := by unfold kappaZero; norm_num
        have hkr_pos : 0 < kappaZero * rk := mul_pos hk0_pos hrk_pos
        have hE_cl : IsRelClosedIn Ek (Metric.ball x₀ rk) := by
          rcases hEk.1 with ⟨_, _, h1, _⟩; exact h1
        have hE_sep : Separates Ek x₀ rk := by
          rcases hEk.1 with ⟨ν, _, _, _, _, _, h5, _⟩; exact ⟨ν, h5⟩
        have hx₀_Ek : x₀ ∈ Ek := by
          rcases hEk.1 with ⟨_, _, _, _, h3, _⟩; exact h3 ⟨hx₀, Metric.mem_ball_self hrk_pos⟩
        have hβE_eq : betaK Ek x₀ rk ≤ betaK M.K x₀ rk := by
          rcases hEk.1 with ⟨ν, hν, _, _, _, h4, h5, _⟩
          have hle_dir : betaK Ek x₀ rk ≤ betaKDir Ek x₀ rk ν := by
            unfold betaK; refine csInf_le ⟨0, ?_⟩ ⟨ν, hν.1, rfl⟩
            rintro _ ⟨u, _, rfl⟩; unfold betaKDir
            refine mul_nonneg (inv_nonneg.mpr (le_of_lt hrk_pos)) ?_
            have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (Ek ∩ Metric.ball x₀ rk)) := by
              refine ⟨rk * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
              exact le_trans (abs_real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
            exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
              (le_csSup hbdd ⟨x₀, ⟨hx₀_Ek, Metric.mem_ball_self hrk_pos⟩, rfl⟩)
          have hdir_le : betaKDir Ek x₀ rk ν ≤ betaK M.K x₀ rk := by
            unfold betaKDir; rw [inv_mul_le_iff₀ hrk_pos]
            refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν|, x₀, ⟨hx₀_Ek, Metric.mem_ball_self hrk_pos⟩, rfl⟩ ?_
            rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩; linarith [h4 y hyE]
          linarith
        -- Ek separates B(x₀, κ₀ rk) by [LL23 Lem 2.1]
        have hE_sep_k0 : Separates Ek x₀ (kappaZero * rk) :=
          ext.ll23_lemma_2_1 Ek x₀ x₀ rk kappaZero hrk_pos hk0_pos hE_cl hx₀_Ek
            ⟨hx₀_Ek, Metric.mem_ball_self hrk_pos⟩
            (Metric.ball_subset_ball (by nlinarith)) hE_sep (le_trans hβE_eq (le_trans hβk hδ₁_k04))
        -- betaBil Ek x₀ (κ₀ rk) ≤ 2 * betaK Ek x₀ (κ₀ rk) ≤ 2 * κ₀⁻¹ * δ₁
        have hβE_k0_le : betaK Ek x₀ (kappaZero * rk) ≤ kappaZero⁻¹ * H.δ₁ := by
          have hsc := betaK_scale_le hN hkr_pos (by nlinarith : kappaZero * rk ≤ rk) hx₀_Ek
          have hrat : rk / (kappaZero * rk) = kappaZero⁻¹ := by field_simp [ne_of_gt hrk_pos, ne_of_gt hk0_pos]
          rw [hrat] at hsc
          exact le_trans hsc (mul_le_mul_of_nonneg_left (le_trans hβE_eq hβk) (inv_nonneg.mpr (le_of_lt hk0_pos)))
        have hbil_k0 : betaBil Ek x₀ (kappaZero * rk) ≤ 2 * kappaZero⁻¹ * H.δ₁ := by
          have h1 := lemma_6_3_bilat_sep hN hkr_pos hx₀_Ek hE_sep_k0
          linarith
        -- Apply [LL23 Lem 4.1] to Ek ∩ B(x₀, κ₀ rk) with ε = 2 κ₀⁻¹ δ₁, a = κ₀⁻¹ H.b
        have hcond_ll : 0 < 2 * kappaZero⁻¹ * H.δ₁ ∧ 2 * kappaZero⁻¹ * H.δ₁ ≤ ext.eps_star ∧
            0 < kappaZero⁻¹ * H.b ∧ kappaZero⁻¹ * H.b ≤ 1 / 2 := by
          refine ⟨by positivity [H.hδ₁_pos], H.hδ₁_allard, by positivity, ?_⟩
          have := mul_le_mul_of_nonneg_left hb_le_half_k0 (inv_nonneg.mpr (le_of_lt hk0_pos))
          calc kappaZero⁻¹ * H.b ≤ kappaZero⁻¹ * (kappaZero / 2) := this
            _ = 1 / 2 := by field_simp [ne_of_gt hk0_pos]
        have hlam_spec := Classical.choose_spec (ext.ll23_lemma_4_1 C_ext hC_ext
          (2 * kappaZero⁻¹ * H.δ₁) (kappaZero⁻¹ * H.b) hcond_ll.1 hcond_ll.2.1 hcond_ll.2.2.1 hcond_ll.2.2.2)
        have hlam_eq : Classical.choose (ext.ll23_lemma_4_1 C_ext hC_ext
            (2 * kappaZero⁻¹ * H.δ₁) (kappaZero⁻¹ * H.b) hcond_ll.1 hcond_ll.2.1 hcond_ll.2.2.1 hcond_ll.2.2.2) =
            H.lam_LL_val := by
          rw [H.hlam_eq]
          exact (hf_lam_LL_eq H.δ₁ H.b hcond_ll.1 hcond_ll.2.1 hcond_ll.2.2.1 hcond_ll.2.2.2).symm
        set Ek0 := Ek ∩ Metric.ball x₀ (kappaZero * rk)
        have hEk0_cl : IsRelClosedIn Ek0 (Metric.ball x₀ (kappaZero * rk)) := by
          obtain ⟨_, F, hF_cl, hEF⟩ := hE_cl
          refine ⟨inter_subset_right, F, hF_cl, ?_⟩
          dsimp only [Ek0]
          rw [hEF, inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball (by nlinarith))]
        have hEk0_sep : Separates Ek0 x₀ (kappaZero * rk) := by
          have hdir : ∀ u, betaKDir Ek0 x₀ (kappaZero * rk) u = betaKDir Ek x₀ (kappaZero * rk) u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_self]
          have hbeta : betaK Ek0 x₀ (kappaZero * rk) = betaK Ek x₀ (kappaZero * rk) := by
            unfold betaK; congr 1; ext v; simp only [mem_image]
            constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
          have hsdiff : Metric.ball x₀ (kappaZero * rk) \ Ek0 = Metric.ball x₀ (kappaZero * rk) \ Ek := by
            ext z; simp only [Ek0, Set.mem_sdiff, mem_inter_iff]; tauto
          rcases hE_sep_k0 with ⟨ν, ⟨h1, h2⟩, h3, h4⟩
          exact ⟨ν, ⟨h1, by rw [hdir, hbeta]; exact h2⟩, by rw [hbeta]; exact h3,
            by rw [hbeta, hsdiff]; exact h4⟩
        have hEk0_bil : betaBil Ek0 x₀ (kappaZero * rk) ≤ 2 * kappaZero⁻¹ * H.δ₁ := by
          have h1 := lemma_6_3_bilat_sep (E := Ek0) hN hkr_pos ⟨hx₀_Ek, Metric.mem_ball_self hkr_pos⟩ hEk0_sep
          have hdir : ∀ u, betaKDir Ek0 x₀ (kappaZero * rk) u = betaKDir Ek x₀ (kappaZero * rk) u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_self]
          have hbeta : betaK Ek0 x₀ (kappaZero * rk) = betaK Ek x₀ (kappaZero * rk) := by
            unfold betaK; congr 1; ext v; simp only [mem_image]
            constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
          linarith
        have hEk0_ahlf : ∀ x ∈ Ek0, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball x₀ (kappaZero * rk) →
            C_ext⁻¹ * r ^ (N - 1) ≤ (hausdorffEuc (N - 1) (Ek0 ∩ Metric.ball x r)).toReal ∧
            (hausdorffEuc (N - 1) (Ek0 ∩ Metric.ball x r)).toReal ≤ C_ext * r ^ (N - 1) := by
          intro x hx r hr hr_sub
          have hr_big : Metric.ball x r ⊆ Metric.ball x₀ rk :=
            hr_sub.trans (Metric.ball_subset_ball (by nlinarith))
          have h1 := (hahlf_ext M x₀ rk Ek hrk_pos hx₀ hBk (by linarith [hδ₁_100]) hhk_le hEk).2 x hx.1 r hr hr_big
          have heq : Ek0 ∩ Metric.ball x r = Ek ∩ Metric.ball x r := by
            ext z; simp only [Ek0, mem_inter_iff]; constructor
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hr_sub h2⟩, h2⟩
          rw [heq]
          refine ⟨h1.1, ?_⟩
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1.2
          have hnn : 0 ≤ C_ext * r ^ (N - 1) :=
            mul_nonneg (by linarith [hC_ext]) (pow_nonneg (le_of_lt hr) _)
          rwa [ENNReal.toReal_ofReal hnn] at hto
        have hEk0_def : ∀ L : Set (Euc N), IsDeformationCompetitor Ek0 L x₀ (kappaZero * rk) →
            hausdorffEuc (N - 1) (Ek0 ∩ Metric.ball x₀ (kappaZero * rk)) ≤
              hausdorffEuc (N - 1) (L ∩ Metric.ball x₀ (kappaZero * rk)) +
                ENNReal.ofReal (H.lam_LL_val * (kappaZero * rk) ^ (N - 1)) := by
          intro L ⟨f, K_lip, hlip, hsupp, hmap, hL⟩
          have hcomp : IsDeformationCompetitor Ek (f '' Ek) x₀ (kappaZero * rk) :=
            ⟨f, K_lip, hlip, hsupp, fun y hy => hmap y ⟨⟨hy.1, hy.2⟩, hy.2⟩, rfl⟩
          have hdef := hdefect M x₀ rk Ek (f '' Ek) hrk_pos hx₀ hBk hhk_le
            (le_trans hβk H.hδ₁_flat_thresh) hEk hcomp
          have hsub_L : (f '' Ek) ∩ Metric.ball x₀ (kappaZero * rk) ⊆ L ∩ Metric.ball x₀ (kappaZero * rk) := by
            rintro z ⟨⟨y, hyE, rfl⟩, hzB⟩
            refine ⟨?_, hzB⟩
            rw [hL]
            by_cases hyB : y ∈ Metric.ball x₀ (kappaZero * rk)
            · exact ⟨y, ⟨hyE, hyB⟩, rfl⟩
            · have hfy : f y = y := by
                by_contra hne
                exact hyB (hsupp (subset_closure hne))
              rw [hfy] at hzB
              exact absurd hzB hyB
          have hEk0_eq : Ek0 ∩ Metric.ball x₀ (kappaZero * rk) = Ek ∩ Metric.ball x₀ (kappaZero * rk) := by
            dsimp only [Ek0]; rw [inter_assoc, inter_self]
          rw [hEk0_eq]
          have hsum_le : C_def * (omegaU M.u M.K Ω x₀ rk +
              betaK M.K x₀ rk * badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk +
              etaK M.K x₀ rk + h.val rk) * rk ^ (N - 1) ≤
              H.lam_LL_val * (kappaZero * rk) ^ (N - 1) := by
            have h1 : omegaU M.u M.K Ω x₀ rk +
                betaK M.K x₀ rk * badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk +
                etaK M.K x₀ rk + h.val rk ≤ H.δ₃ + H.δ₁ * H.δ₂ + H.δ₄ + H.δ₅ := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [hC_def] : 0 ≤ C_def)
            have h3 := le_trans h2 H.hstep_defect
            rw [mul_pow kappaZero rk, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (le_of_lt hrk_pos) (N - 1))
          exact le_trans hdef (add_le_add (measure_mono hsub_L) (ENNReal.ofReal_le_ofReal hsum_le))
        have hall := hlam_spec.2 Ek0 x₀ (kappaZero * rk) hkr_pos hEk0_cl
          ⟨hx₀_Ek, Metric.mem_ball_self hkr_pos⟩ hEk0_sep hEk0_bil hEk0_ahlf
          (by rw [hlam_eq]; exact hEk0_def)
        have hrad_eq : kappaZero⁻¹ * H.b * (kappaZero * rk) = H.b * rk := by
          field_simp [ne_of_gt hk0_pos]
        rw [hrad_eq] at hall
        -- betaK M.K x₀ (H.b * rk) ≤ betaK Ek0 x₀ (H.b * rk) ≤ betaBil Ek0 x₀ (H.b * rk)
        have hβK_le_bil : betaK M.K x₀ (H.b * rk) ≤ betaBil Ek0 x₀ (H.b * rk) := by
          have hK_sub_Ek0 : M.K ∩ Metric.ball x₀ (H.b * rk) ⊆ Ek0 ∩ Metric.ball x₀ (H.b * rk) := by
            intro y ⟨hyK, hyB⟩
            have hyBk0 : y ∈ Metric.ball x₀ (kappaZero * rk) := Metric.ball_subset_ball (by nlinarith) hyB
            have hyBrk : y ∈ Metric.ball x₀ rk := Metric.ball_subset_ball (by nlinarith) hyB
            rcases hEk.1 with ⟨_, _, _, _, h3, _⟩
            exact ⟨⟨h3 ⟨hyK, hyBrk⟩, hyBk0⟩, hyB⟩
          unfold betaK betaBil
          refine le_csInf ⟨betaBilDir Ek0 x₀ (H.b * rk) (EuclideanSpace.single ⟨0, by omega⟩ 1),
            EuclideanSpace.single ⟨0, by omega⟩ 1, by simp, rfl⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          refine le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) ?_
          · rintro _ ⟨v, _, rfl⟩; unfold betaKDir
            refine mul_nonneg (inv_nonneg.mpr (le_of_lt (mul_pos hb_pos hrk_pos))) ?_
            have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (M.K ∩ Metric.ball x₀ (H.b * rk))) := by
              refine ⟨H.b * rk * ‖v‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
              exact le_trans (abs_real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg v))
            exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) v))
              (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self (mul_pos hb_pos hrk_pos)⟩, rfl⟩)
          · unfold betaKDir betaBilDir
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _))
              (inv_nonneg.mpr (le_of_lt (mul_pos hb_pos hrk_pos)))
            have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (Ek0 ∩ Metric.ball x₀ (H.b * rk))) := by
              refine ⟨H.b * rk * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
              exact le_trans (abs_real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
            refine csSup_le ⟨|inner ℝ (x₀ - x₀) u|, x₀, ⟨hx₀, Metric.mem_ball_self (mul_pos hb_pos hrk_pos)⟩, rfl⟩ ?_
            rintro _ ⟨y, hy, rfl⟩
            exact le_csSup hbdd ⟨y, hK_sub_Ek0 hy, rfl⟩
        have hfac_eq : 4 * ext.C_star * Real.sqrt (kappaZero⁻¹ * H.b) * (2 * kappaZero⁻¹ * H.δ₁) =
            (8 * ext.C_star * kappaZero ^ (-(3 / 2 : ℝ)) * Real.sqrt H.b) * H.δ₁ := by
          rw [Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hk0_pos)), Real.sqrt_inv]
          have hpow : kappaZero ^ (-(3 / 2 : ℝ)) = (Real.sqrt kappaZero)⁻¹ * kappaZero⁻¹ := by
            rw [Real.rpow_neg (le_of_lt hk0_pos), ← mul_inv, Real.sqrt_eq_rpow,
              ← Real.rpow_add_one (ne_of_gt hk0_pos)]
            norm_num
          rw [hpow]; ring
        calc betaK M.K x₀ (H.b * rk)
            ≤ betaBil Ek0 x₀ (H.b * rk) := hβK_le_bil
          _ ≤ 4 * ext.C_star * Real.sqrt (kappaZero⁻¹ * H.b) * (2 * kappaZero⁻¹ * H.δ₁) := hall
          _ = (8 * ext.C_star * kappaZero ^ (-(3 / 2 : ℝ)) * Real.sqrt H.b) * H.δ₁ := hfac_eq
          _ ≤ 1 * H.δ₁ := mul_le_mul_of_nonneg_right H.hb_flat (le_of_lt H.hδ₁_pos)
          _ = H.δ₁ := one_mul _
      -- (b) Next jump and gauge: j_{k+1} + h_{k+1} ≤ δ₅
      have hj_next_pair : 0 < jumpNorm M.u M.K Ω x₀ (rseq (k + 1)) ∧
          (jumpNorm M.u M.K Ω x₀ (rseq (k + 1)))⁻¹ + h.val (rseq (k + 1)) ≤ H.δ₅ := by
        rw [hrseq_succ k]
        have hjk_ge1 : (1 : ℝ) ≤ jumpNorm M.u M.K Ω x₀ rk := by
          have h1 : (jumpNorm M.u M.K Ω x₀ rk)⁻¹ ≤ 1 := by
            have : H.δ₅ ≤ 1 / 100 := le_trans H.hδ₅_le_δ₄ (le_trans H.hδ₄_le (le_trans H.hδ₃_le (le_trans H.hδ₂_le hδ₁_100)))
            linarith
          exact (inv_le_one₀ hjk_pos).mp h1
        have hjs := (hjump 1 H.b zero_lt_one hb_pos hb_le_one M x₀ rk hrk_pos hx₀ hBk hhk_le
          hjk_ge1 (le_trans hβk H.hδ₁_jump_gam) (le_trans hωk H.hδ₁_jump_lam)).1 H.b le_rfl hb_le_one
        have hj_pos : 0 < jumpNorm M.u M.K Ω x₀ (H.b * rk) :=
          lt_of_lt_of_le (by positivity) hjs
        have hj_inv_le : (jumpNorm M.u M.K Ω x₀ (H.b * rk))⁻¹ ≤
            2 * Real.sqrt H.b * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := by
          have hinv := inv_anti₀ (by positivity : 0 < (1 / 2) * (Real.sqrt H.b)⁻¹ * jumpNorm M.u M.K Ω x₀ rk) hjs
          have heq : ((1 / 2 : ℝ) * (Real.sqrt H.b)⁻¹ * jumpNorm M.u M.K Ω x₀ rk)⁻¹ =
              2 * Real.sqrt H.b * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := by
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hb_pos), ne_of_gt hjk_pos]
          rwa [heq] at hinv
        have hh_le : h.val (H.b * rk) ≤ h.val rk :=
          h.mono (H.b * rk) rk (mul_pos hb_pos hrk_pos) (by nlinarith)
        have h2b : 2 * Real.sqrt H.b * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ ≤ (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := by
          calc 2 * Real.sqrt H.b * (jumpNorm M.u M.K Ω x₀ rk)⁻¹
              ≤ 1 * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := mul_le_mul_of_nonneg_right H.hb_jump hjk_inv_nn
            _ = _ := one_mul _
        exact ⟨hj_pos, by linarith⟩
      -- (c) Existence of minimal separating extension at rseq (k + 1)
      have hB_next : Metric.ball x₀ (rseq (k + 1)) ⊆ Ω :=
        (Metric.ball_subset_ball (hrseq_le (k + 1))).trans hB
      have hh_next : h.val (rseq (k + 1)) ≤ ext.eps_Ahlf :=
        le_trans (h.mono (rseq (k + 1)) rk (hrseq_pos (k + 1)) (by rw [hrseq_succ]; nlinarith)) hhk_le
      have hex_next : ∃ E, IsMinSepExt M.K E x₀ (rseq (k + 1)) :=
        exists_min_sep_ext_ball hN ext M (hrseq_pos (k + 1)) hx₀ hB_next hh_next (by linarith [hδ₁_100])
      have hE_next : IsMinSepExt M.K (Eseq (k + 1)) x₀ (rseq (k + 1)) := by
        dsimp only [Eseq]
        rw [dite_eq_right (Nat.succ_ne_zero k), dite_eq_left hex_next]
        exact Classical.choose_spec hex_next
      -- (d) Bad mass m_{k+1} ≤ δ₂ via Prop 8.3
      have hm_next : badMass M.K (Eseq (k + 1)) (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext)
          x₀ (rseq (k + 1)) ≤ H.δ₂ := by
        have hmass_spec := Classical.choose_spec (hmass H.b hb_pos hb_le_one)
        have hsum_mass : betaK M.K x₀ rk + etaK M.K x₀ rk ≤ Classical.choose (hmass H.b hb_pos hb_le_one) := by
          have h1 : P.eps_mass H.b = Classical.choose (hmass H.b hb_pos hb_le_one) :=
            hf_eps_mass_eq H.b hb_pos hb_le_one
          linarith [H.hδ₁_mass]
        have hex_q : ∃ E, IsMinSepExt M.K E x₀ (rk / 4) :=
          exists_min_sep_ext_ball hN ext M (by positivity) hx₀
            ((Metric.ball_subset_ball (by linarith)).trans hBk)
            (le_trans (h.mono (rk / 4) rk (by positivity) (by linarith)) hhk_le)
            (le_trans (betaK_scale_le hN (by positivity) (by linarith : rk / 4 ≤ rk) hx₀)
              (by have h4 : rk / (rk / 4) = 4 := by field_simp [ne_of_gt hrk_pos]
                  rw [h4]; linarith [hδ₁_100]))
        obtain ⟨Eq, hEq⟩ := hex_q
        have hmd := hmass_spec.2 M x₀ rk Ek Eq hrk_pos hx₀ hBk hhk_le hsum_mass hEk hEq
        have hmd2 := hmd.2 H.b (Eseq (k + 1)) (by linarith) (le_of_lt hb_lt_quarter) (by rwa [← hrseq_succ k])
        rw [← hrseq_succ k] at hmd2
        have hinner : badMass M.K Eq (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (rk / 4) +
            etaK M.K x₀ rk ≤ C_mass * (H.δ₃ + H.δ₁ * H.δ₂ + 2 * H.δ₄ + H.δ₅) := by
          have h1 := hmd.1
          have hη_mul : etaK M.K x₀ rk ≤ C_mass * etaK M.K x₀ rk :=
            le_mul_of_one_le_left hηk_nn hC_mass
          have hsum_k : omegaU M.u M.K Ω x₀ rk +
              betaK M.K x₀ rk * badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk +
              etaK M.K x₀ rk + h.val rk ≤ H.δ₃ + H.δ₁ * H.δ₂ + H.δ₄ + H.δ₅ := by
            have hbm_k : betaK M.K x₀ rk * badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk ≤
                H.δ₁ * H.δ₂ := mul_le_mul hβk hmk (badMass_nonneg hrk_pos) (le_of_lt H.hδ₁_pos)
            linarith
          have h1' : badMass M.K Eq (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (rk / 4) ≤
              C_mass * (H.δ₃ + H.δ₁ * H.δ₂ + H.δ₄ + H.δ₅) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hsum_k (by linarith [hC_mass]))
          have hη_d4 : C_mass * etaK M.K x₀ rk ≤ C_mass * H.δ₄ :=
            mul_le_mul_of_nonneg_left hηk (by linarith [hC_mass])
          linarith
        have hstep_m := mul_le_mul_of_nonneg_left hinner
          (mul_nonneg (by linarith [hC_mass] : (0 : ℝ) ≤ C_mass) (zpow_nonneg (le_of_lt hb_pos) (1 - (N : ℤ))))
        have heq_fac : C_mass * H.b ^ (1 - (N : ℤ)) * (C_mass * (H.δ₃ + H.δ₁ * H.δ₂ + 2 * H.δ₄ + H.δ₅)) =
            C_mass ^ 2 * H.b ^ (1 - (N : ℤ)) * (H.δ₃ + H.δ₁ * H.δ₂ + 2 * H.δ₄ + H.δ₅) := by ring
        rw [heq_fac] at hstep_m
        exact le_trans hmd2 (le_trans hstep_m H.hstep_mass)
      -- (e) Energy ω_{k+1} ≤ δ₃ via Prop 8.4
      have hω_next : omegaU M.u M.K Ω x₀ (rseq (k + 1)) ≤ H.δ₃ := by
        rw [hrseq_succ k]
        have hel_spec := Classical.choose_spec (Classical.choose_spec (hel H.b hb_pos hb_le_one))
        have h1 := hel_spec.2.2 M x₀ rk Ek hrk_pos hx₀ hBk hhk_le (le_trans hβk hδ₁_el_raw) hEk
        have hCelb_eq : P.C_el_b H.b = Classical.choose (hel H.b hb_pos hb_le_one) :=
          hf_C_el_b_eq H.b hb_pos hb_le_one
        have hCelb_nn : 0 ≤ P.C_el_b H.b := by linarith [P.hC_el_b H.b hb_pos]
        calc omegaU M.u M.K Ω x₀ (H.b * rk)
            ≤ C_el * H.b * omegaU M.u M.K Ω x₀ rk +
              P.C_el_b H.b * (betaK M.K x₀ rk *
                badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk +
                etaK M.K x₀ rk + h.val rk) := by rw [hCelb_eq]; exact h1
          _ ≤ C_el * H.b * H.δ₃ + P.C_el_b H.b * (H.δ₁ * H.δ₂ + H.δ₄ + H.δ₅) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hωk (by positivity [hC_el]))
                (mul_le_mul_of_nonneg_left (by linarith) hCelb_nn)
          _ ≤ H.δ₃ := H.hstep_energy
      -- (f) Holes η_{k+1} ≤ δ₄ via Prop 5.3(1) + Prop 5.3(2)
      have hη_next : etaK M.K x₀ (rseq (k + 1)) ≤ H.δ₄ := by
        rw [hrseq_succ k]
        have hκ_pos : 0 < H.κ_hole := H.hκ_hole_pos
        have hκ_le1 : H.κ_hole ≤ 1 := by
          rw [H.hκ_hole_eq]
          have hpow1 : H.b ^ (N - 1) ≤ 1 := pow_le_one₀ (le_of_lt hb_pos) hb_le_one
          have hδ4_1 : H.δ₄ ≤ 1 / 100 := le_trans H.hδ₄_le (le_trans H.hδ₃_le (le_trans H.hδ₂_le hδ₁_100))
          have hden : (4 : ℝ) ≤ 2 * C_flat := by linarith
          have hnum : H.b ^ (N - 1) * H.δ₄ ≤ 1 := by nlinarith [H.hδ₄_pos]
          rw [div_le_one (by linarith)]; linarith
        have hhole1_spec := Classical.choose_spec
          (prop_5_3_hole_filling_part1 hN ext (min H.κ_hole 1) (lt_min hκ_pos zero_lt_one) (min_le_right _ _))
        have hδh_eq : P.delta_hole H.κ_hole =
            Classical.choose (prop_5_3_hole_filling_part1 hN ext (min H.κ_hole 1)
              (lt_min hκ_pos zero_lt_one) (min_le_right _ _)) :=
          hf_delta_hole_eq H.κ_hole hκ_pos
        have hηk_hole : etaK M.K x₀ rk ≤ H.κ_hole := by
          have h1 := hhole1_spec.2.2 M x₀ rk hrk_pos hx₀ hBk hhk_le (le_trans hβk hδ₁_100) hjk_pos
            (by rw [← hδh_eq]; linarith [H.hδ₅_le_hole])
          rwa [min_eq_left hκ_le1] at h1
        have h2 := hhole2 H.b hb_pos hb_le_one M x₀ rk H.b hrk_pos hx₀ hBk hhk_le
          (by exact le_trans hβk H.hδ₁_hole) le_rfl hb_le_one
        have h3 := le_trans h2 (mul_le_mul_of_nonneg_left hηk_hole
          (mul_nonneg (by linarith [hC_flat]) (zpow_nonneg (le_of_lt hb_pos) _)))
        linarith [H.hstep_hole, H.hδ₄_pos]
      exact ⟨hE_next, hj_next_pair.1, hβ_next, hm_next, hω_next, hη_next, hj_next_pair.2⟩
  -- Interpolate from discrete scales r_k = H.b^k * r₀ to arbitrary r ∈ (0, r₀]
  intro r hr hr_le
  have hexk : ∃ k : ℕ, H.b ^ (k + 1) * r₀ < r ∧ r ≤ H.b ^ k * r₀ := by
    have htend : Tendsto (fun n : ℕ => H.b ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hb_pos) (by linarith)
    have hev : ∃ n : ℕ, H.b ^ n < r / r₀ := by
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) (r / r₀) (div_pos hr hr₀)
      refine ⟨N0, ?_⟩
      have hd := hN0 N0 le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hb_pos N0)] at hd
      exact hd
    let n₀ := Nat.find hev
    have hn₀_lt : H.b ^ n₀ < r / r₀ := Nat.find_spec hev
    have hn₀_pos : 0 < n₀ := by
      by_contra h0; have : n₀ = 0 := by omega
      rw [this, pow_zero] at hn₀_lt
      have : r / r₀ ≤ 1 := (div_le_one hr₀).mpr hr_le
      linarith
    refine ⟨n₀ - 1, ?_, ?_⟩
    · have : n₀ - 1 + 1 = n₀ := by omega
      rw [this]; exact (lt_div_iff₀ hr₀).mp hn₀_lt
    · have hnot := Nat.find_min hev (show n₀ - 1 < n₀ by omega)
      push Not at hnot
      exact (div_le_iff₀ hr₀).mp hnot
  obtain ⟨k, hk_lt, hk_le⟩ := hexk
  obtain ⟨hEk, hjk_pos, hβk, hmk, hωk, hηk, hjhk⟩ := hind k
  set rk := rseq k
  set Ek := Eseq k
  have hrk_pos : 0 < rk := hrseq_pos k
  have hBk : Metric.ball x₀ rk ⊆ Ω := (Metric.ball_subset_ball (hrseq_le k)).trans hB
  have hhk_nn : 0 ≤ h.val rk := h.nonneg rk hrk_pos
  have hjk_inv_nn : 0 ≤ (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := inv_nonneg.mpr (le_of_lt hjk_pos)
  have hhk_le : h.val rk ≤ ext.eps_Ahlf := le_trans (by linarith) H.hδ₅_Ahlf
  let t := r / rk
  have ht_ge : H.b ≤ t := by
    rw [le_div_iff₀ hrk_pos]
    have : H.b * rk = H.b ^ (k + 1) * r₀ := by dsimp only [rk, rseq]; rw [pow_succ]; ring
    linarith
  have ht_le : t ≤ 1 := (div_le_one hrk_pos).mpr hk_le
  have htrk : t * rk = r := div_mul_cancel₀ r (ne_of_gt hrk_pos)
  have hjk_ge1 : (1 : ℝ) ≤ jumpNorm M.u M.K Ω x₀ rk := by
    have h1 : (jumpNorm M.u M.K Ω x₀ rk)⁻¹ ≤ 1 := by
      have : H.δ₅ ≤ 1 / 100 := le_trans H.hδ₅_le_δ₄ (le_trans H.hδ₄_le (le_trans H.hδ₃_le (le_trans H.hδ₂_le hδ₁_100)))
      linarith
    exact (inv_le_one₀ hjk_pos).mp h1
  have hjs_r := (hjump 1 H.b zero_lt_one hb_pos hb_le_one M x₀ rk hrk_pos hx₀ hBk hhk_le
    hjk_ge1 (le_trans hβk H.hδ₁_jump_gam) (le_trans hωk H.hδ₁_jump_lam)).1 t ht_ge ht_le
  rw [htrk] at hjs_r
  have hjr_pos : 0 < jumpNorm M.u M.K Ω x₀ r := lt_of_lt_of_le (by positivity) hjs_r
  refine ⟨hjr_pos, fun E_r hEr => ?_⟩
  -- Bound each of the 6 terms at r in terms of H.δ₁ and our interpolation factor
  have hden_pos : 0 < H.b⁻¹ + H.b ^ (1 - (N : ℤ)) + C_flat * H.b ^ (1 - (N : ℤ)) +
      2 * C_mscale * H.b ^ (1 - (N : ℤ)) + 2 := by
    have hb_z : 0 < H.b ^ (1 - (N : ℤ)) := zpow_pos hb_pos _
    have hCf : 0 < C_flat := by linarith
    have hCm : 0 < C_mscale := by linarith
    positivity
  have hrat_le : rk / r ≤ H.b⁻¹ := by
    rw [div_le_iff₀ hr]
    have : H.b * rk ≤ r := by rw [← htrk]; exact mul_le_mul_of_nonneg_right ht_ge (le_of_lt hrk_pos)
    calc rk = H.b⁻¹ * (H.b * rk) := by field_simp [ne_of_gt hb_pos]
      _ ≤ H.b⁻¹ * r := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (le_of_lt hb_pos))
  have hrat_pow : (rk / r) ^ (N - 1) ≤ H.b ^ (1 - (N : ℤ)) := by
    have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
    rw [h1, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (div_nonneg (le_of_lt hrk_pos) (le_of_lt hr)) hrat_le _
  have h1_β : betaK M.K x₀ r ≤ H.b⁻¹ * H.δ₁ :=
    le_trans (betaK_scale_le hN hr hk_le hx₀)
      (mul_le_mul hrat_le hβk (betaK_nonneg hN hrk_pos hx₀) (inv_nonneg.mpr (le_of_lt hb_pos)))
  have h2_ω : omegaU M.u M.K Ω x₀ r ≤ H.b ^ (1 - (N : ℤ)) * H.δ₁ := by
    have hint := ahlfors_integrable_ball hN ext M hrk_pos hBk hhk_le
    have hω_sc := omegaU_scale_le hN hr hk_le hint
    have hω_le1 : omegaU M.u M.K Ω x₀ rk ≤ H.δ₁ := le_trans hωk (le_trans H.hδ₃_le H.hδ₂_le)
    exact le_trans hω_sc (mul_le_mul hrat_pow hω_le1 (omegaU_nonneg hrk_pos) (zpow_nonneg (le_of_lt hb_pos) _))
  have h3_m : badMass M.K E_r (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r ≤
      2 * C_mscale * H.b ^ (1 - (N : ℤ)) * H.δ₁ := by
    have hms_spec := Classical.choose_spec (hmscale H.b hb_pos hb_le_one)
    have hsum_ms : betaK M.K x₀ rk + etaK M.K x₀ rk ≤ Classical.choose (hmscale H.b hb_pos hb_le_one) := by
      have : etaK M.K x₀ rk ≤ H.δ₁ := le_trans hηk (le_trans H.hδ₄_le (le_trans H.hδ₃_le H.hδ₂_le))
      linarith [hδ₁_ms_raw]
    have hms := hms_spec.2.2 M x₀ x₀ rk r Ek E_r hrk_pos hx₀ hBk hsum_ms hhk_le
      ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
      (by rw [← htrk]; exact mul_le_mul_of_nonneg_right ht_ge (le_of_lt hrk_pos))
      (Metric.ball_subset_ball (by linarith)) hEk hEr
    have hsum2 : badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk + etaK M.K x₀ rk ≤
        2 * H.δ₁ := by linarith [H.hδ₂_le, H.hδ₄_le, H.hδ₃_le]
    calc badMass M.K E_r (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r
        ≤ C_mscale * (rk / r) ^ (N - 1) *
            (badMass M.K Ek (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rk + etaK M.K x₀ rk) := hms
      _ ≤ C_mscale * H.b ^ (1 - (N : ℤ)) * (2 * H.δ₁) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrat_pow (by linarith [hC_mscale])) hsum2
            (add_nonneg (badMass_nonneg hrk_pos) (etaK_nonneg hrk_pos))
            (mul_nonneg (by linarith [hC_mscale]) (zpow_nonneg (le_of_lt hb_pos) _))
      _ = 2 * C_mscale * H.b ^ (1 - (N : ℤ)) * H.δ₁ := by ring
  have h4_η : etaK M.K x₀ r ≤ C_flat * H.b ^ (1 - (N : ℤ)) * H.δ₁ := by
    have h2 := hhole2 H.b hb_pos hb_le_one M x₀ rk t hrk_pos hx₀ hBk hhk_le
      (le_trans hβk H.hδ₁_hole) ht_ge ht_le
    rw [htrk] at h2
    have ht_pow : t ^ (1 - (N : ℤ)) ≤ H.b ^ (1 - (N : ℤ)) := by
      have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hb_pos _) (pow_le_pow_left₀ (le_of_lt hb_pos) ht_ge _)
    have hη_le1 : etaK M.K x₀ rk ≤ H.δ₁ := le_trans hηk (le_trans H.hδ₄_le (le_trans H.hδ₃_le H.hδ₂_le))
    exact le_trans h2 (mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (by linarith [hC_flat])) hη_le1
      (etaK_nonneg hrk_pos) (mul_nonneg (by linarith [hC_flat]) (zpow_nonneg (le_of_lt hb_pos) _)))
  have h5_jh : (jumpNorm M.u M.K Ω x₀ r)⁻¹ + h.val r ≤ 2 * H.δ₁ := by
    have hinv := inv_anti₀ (by positivity : 0 < (1 / 2) * (Real.sqrt t)⁻¹ * jumpNorm M.u M.K Ω x₀ rk) hjs_r
    have heq : ((1 / 2 : ℝ) * (Real.sqrt t)⁻¹ * jumpNorm M.u M.K Ω x₀ rk)⁻¹ =
        2 * Real.sqrt t * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hb_pos ht_ge)), ne_of_gt hjk_pos]
    rw [heq] at hinv
    have hsqt : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht_le
    have hj_le2 : (jumpNorm M.u M.K Ω x₀ r)⁻¹ ≤ 2 * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := by
      calc (jumpNorm M.u M.K Ω x₀ r)⁻¹ ≤ 2 * Real.sqrt t * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := hinv
        _ ≤ 2 * 1 * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := by nlinarith
        _ = 2 * (jumpNorm M.u M.K Ω x₀ rk)⁻¹ := by ring
    have hh_r : h.val r ≤ h.val rk := h.mono r rk hr hk_le
    have hδ5_1 : H.δ₅ ≤ H.δ₁ := le_trans H.hδ₅_le_δ₄ (le_trans H.hδ₄_le (le_trans H.hδ₃_le H.hδ₂_le))
    linarith
  have htotal : (H.b⁻¹ + H.b ^ (1 - (N : ℤ)) + C_flat * H.b ^ (1 - (N : ℤ)) +
      2 * C_mscale * H.b ^ (1 - (N : ℤ)) + 2) * H.δ₁ ≤ ε₁ := by
    have hmul := mul_le_mul_of_nonneg_left hδ₁_interp (le_of_lt hden_pos)
    have hrhs : (H.b⁻¹ + H.b ^ (1 - (N : ℤ)) + C_flat * H.b ^ (1 - (N : ℤ)) +
        2 * C_mscale * H.b ^ (1 - (N : ℤ)) + 2) *
        (ε₁ / (6 * (H.b⁻¹ + H.b ^ (1 - (N : ℤ)) + C_flat * H.b ^ (1 - (N : ℤ)) +
          2 * C_mscale * H.b ^ (1 - (N : ℤ)) + 2))) = ε₁ / 6 := by
      field_simp [ne_of_gt hden_pos]
    rw [hrhs] at hmul
    linarith
  linarith

set_option maxHeartbeats 1200000 in
/-- **Lemma 9.2 (`lem:init`)**: Initialization from `β_K + J_u⁻¹ + h ≤ ε₄` to joint smallness
`≤ ε₃` at scale `θ r₀`. -/
theorem lemma_9_2_init {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) (ε₃ : ℝ) (hε₃ : 0 < ε₃) :
    ∃ (ε₄ θ : ℝ), 0 < ε₄ ∧ ε₄ ≤ ε₃ ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
        (x₀ : Euc N) (r₀ : ℝ),
        0 < r₀ → x₀ ∈ M.K → Metric.ball x₀ r₀ ⊆ Ω →
        0 < jumpNorm M.u M.K Ω x₀ r₀ →
        betaK M.K x₀ r₀ + (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ + h.val r₀ ≤ ε₄ →
        0 < jumpNorm M.u M.K Ω x₀ (θ * r₀) ∧
        ∀ E_θ : Set (Euc N), IsMinSepExt M.K E_θ x₀ (θ * r₀) →
          betaK M.K x₀ (θ * r₀) + omegaU M.u M.K Ω x₀ (θ * r₀) +
            badMass M.K E_θ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (θ * r₀) +
            etaK M.K x₀ (θ * r₀) + (jumpNorm M.u M.K Ω x₀ (θ * r₀))⁻¹ + h.val (θ * r₀) ≤ ε₃ := by
  obtain ⟨C_flat, hC_flat, hhole2⟩ := prop_5_3_hole_filling_part2 hN ext
  obtain ⟨C_jump, hC_jump, hjump⟩ := prop_6_6_jump_scale hN ext
  obtain ⟨C_mass, hC_mass, hmass⟩ := prop_8_3_mass_decay hN ext
  obtain ⟨C_el, hC_el, hel⟩ := prop_8_4_energy_decay hN ext
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  have hCb_pos : 0 < ext.Cbar_Ahlf := by linarith [ext.hCbar_Ahlf]
  have hCel_pos : 0 < C_el := by linarith
  have hCm_pos : 0 < C_mass := by linarith
  have hCf_pos : 0 < C_flat := by linarith
  have hCj_pos : 0 < C_jump := by linarith
  -- Choose constants in strict order: δ₁ → δ₂ → b, θ → λ → δ₃ → ε₄
  let δ₁ : ℝ := min 1 (ε₃ / 6)
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₁_le1 : δ₁ ≤ 1 := min_le_left _ _
  obtain ⟨eps_mass_q, heps_mq_pos, hmass_q⟩ := hmass (1 / 4) (by norm_num) (by norm_num)
  let δ₂ : ℝ := min δ₁ (min (δ₁ / (3 * C_mass * ext.C_Ahlf))
    (min (δ₁ / (C_flat * (4 : ℝ) ^ (N - 1))) (min (δ₁ / (4 : ℝ) ^ (N - 1)) (δ₁ / 4))))
  have hδ₂_pos : 0 < δ₂ := by
    refine lt_min hδ₁_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hδ₂_le_δ₁ : δ₂ ≤ δ₁ := min_le_left _ _
  let b : ℝ := (1 / 2) * δ₂ * C_el⁻¹ * ext.Cbar_Ahlf⁻¹
  have hb_pos : 0 < b := by positivity
  have hb_le_half : b ≤ 1 / 2 := by
    have h1 : δ₂ ≤ 1 := le_trans hδ₂_le_δ₁ hδ₁_le1
    have h2 : C_el⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC_el
    have h3 : ext.Cbar_Ahlf⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ext.hCbar_Ahlf
    have h12 : δ₂ * C_el⁻¹ ≤ 1 := by
      calc δ₂ * C_el⁻¹ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have h123 : δ₂ * C_el⁻¹ * ext.Cbar_Ahlf⁻¹ ≤ 1 := by
      calc δ₂ * C_el⁻¹ * ext.Cbar_Ahlf⁻¹ ≤ 1 * 1 := mul_le_mul h12 h3 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    dsimp only [b]; linarith
  have hb_le1 : b ≤ 1 := by linarith
  let θ : ℝ := b / 4
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  have hθ_le1 : θ ≤ 1 := le_of_lt hθ_lt1
  -- Pick lam ≥ 1 large enough that (lam / (4 * C_jump))^(4*(N-1)) ≥ ext.Cbar_Ahlf
  let lam : ℝ := max 1 (4 * C_jump * ext.Cbar_Ahlf)
  have hlam_ge1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by linarith
  have hlam_eps : ext.Cbar_Ahlf ≤ (lam / (4 * C_jump)) ^ (4 * (N - 1)) := by
    have h1 : ext.Cbar_Ahlf ≤ lam / (4 * C_jump) := by
      rw [le_div_iff₀ (by positivity)]
      calc ext.Cbar_Ahlf * (4 * C_jump) = 4 * C_jump * ext.Cbar_Ahlf := by ring
        _ ≤ lam := le_max_right _ _
    have hpow_ge1 : (1 : ℕ) ≤ 4 * (N - 1) := by omega
    calc ext.Cbar_Ahlf = ext.Cbar_Ahlf ^ 1 := (pow_one _).symm
      _ ≤ ext.Cbar_Ahlf ^ (4 * (N - 1)) := pow_le_pow_right₀ ext.hCbar_Ahlf hpow_ge1
      _ ≤ (lam / (4 * C_jump)) ^ (4 * (N - 1)) := pow_le_pow_left₀ (le_of_lt hCb_pos) h1 _
  -- Extract Prop 8.4 at b
  obtain ⟨C_el_b, eps_el_b, hCelb_ge1, heps_elb_pos, hel_b⟩ := hel b hb_pos hb_le1
  -- Choose δ₃ > 0 small enough for η_K(x₀, b r₀) ≤ (1/4) min(δ₂, eps_mass_q), η_K(x₀, θ r₀) ≤ δ₁, and energy step
  let δ₃ : ℝ := min (min (δ₂ / (4 * C_el_b * δ₂ ^ (N - 1))) (1 / δ₂ ^ (N - 1)))
    (min ((1 / 4) * min δ₂ eps_mass_q / (C_flat * (2 * C_el * ext.Cbar_Ahlf) ^ (N - 1)))
         (δ₁ / (C_flat * (8 * C_el * ext.Cbar_Ahlf) ^ (N - 1))))
  have hδ₃_pos : 0 < δ₃ := by
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (div_pos (mul_pos (by norm_num) (lt_min hδ₂_pos heps_mq_pos)) (by positivity)) (by positivity))
  have hκ_pos : 0 < δ₃ * δ₂ ^ (N - 1) := mul_pos hδ₃_pos (pow_pos hδ₂_pos _)
  have hκ_le1 : δ₃ * δ₂ ^ (N - 1) ≤ 1 := by
    have h1 : δ₃ ≤ 1 / δ₂ ^ (N - 1) := le_trans (min_le_left _ _) (min_le_right _ _)
    calc δ₃ * δ₂ ^ (N - 1) ≤ (1 / δ₂ ^ (N - 1)) * δ₂ ^ (N - 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hδ₂_pos) _)
      _ = 1 := by field_simp [ne_of_gt (pow_pos hδ₂_pos (N - 1))]
  obtain ⟨delta_hole_val, hdh_pos, hdh_le, hhole1⟩ :=
    prop_5_3_hole_filling_part1 hN ext (δ₃ * δ₂ ^ (N - 1)) hκ_pos hκ_le1
  -- Choose ε₄ > 0
  let ε₄ : ℝ := min (min (min ε₃ δ₁) (min lam⁻¹ ext.eps_Ahlf))
    (min (min (min (1 / 100) (b / 8)) (min eps_el_b (min (θ / 16) (1 / 64))))
         (min (min ((1 / 4) * b * δ₂) ((1 / 4) * b * eps_mass_q))
              (min delta_hole_val (δ₂ / (8 * C_el_b * ext.C_Ahlf)))))
  have hε₄_pos : 0 < ε₄ := by
    refine lt_min (lt_min (lt_min hε₃ hδ₁_pos) (lt_min (by positivity) ext.heps_Ahlf.1))
      (lt_min (lt_min (lt_min (by norm_num) (by positivity))
        (lt_min heps_elb_pos (lt_min (by positivity) (by norm_num))))
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min hdh_pos (by positivity))))
  have hε₄_le_ε₃ : ε₄ ≤ ε₃ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  refine ⟨ε₄, θ, hε₄_pos, hε₄_le_ε₃, hθ_pos, hθ_lt1, ?_⟩
  intro Ω h M x₀ r₀ hr₀ hx₀ hB hj₀_pos hinit
  have hβ0_nn := betaK_nonneg hN hr₀ hx₀
  have hj0_inv_nn : 0 ≤ (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ := inv_nonneg.mpr (le_of_lt hj₀_pos)
  have hh0_nn := h.nonneg r₀ hr₀
  have hβ0_le : betaK M.K x₀ r₀ ≤ ε₄ := by linarith
  have hjh0_le : h.val r₀ + (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ ≤ ε₄ := by linarith
  have hh0_le : h.val r₀ ≤ ε₄ := by linarith
  have hj0_inv_le : (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ ≤ ε₄ := by linarith
  have hh_Ahlf : h.val r₀ ≤ ext.eps_Ahlf :=
    le_trans hh0_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hβ_100 : betaK M.K x₀ r₀ ≤ 1 / 100 :=
    le_trans hβ0_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hβ_b8 : betaK M.K x₀ r₀ ≤ b / 8 :=
    le_trans hβ0_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
  have hβ_el : betaK M.K x₀ r₀ ≤ eps_el_b :=
    le_trans hβ0_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hβ_jgam : betaK M.K x₀ r₀ ≤ min (θ / 16) (1 / 64) :=
    le_trans hβ0_le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hε₄_dh : ε₄ ≤ delta_hole_val :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε₄_en : ε₄ ≤ δ₂ / (8 * C_el_b * ext.C_Ahlf) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hε₄_bδ₂ : ε₄ ≤ (1 / 4) * b * δ₂ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hε₄_bmq : ε₄ ≤ (1 / 4) * b * eps_mass_q :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hε₄_δ₁ : ε₄ ≤ δ₁ :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε₄_lam : ε₄ ≤ lam⁻¹ :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  -- Step (1): η_K(x₀, r₀) ≤ δ₃ * δ₂^{N-1} by Prop 5.3(1)
  have hη0 : etaK M.K x₀ r₀ ≤ δ₃ * δ₂ ^ (N - 1) :=
    hhole1 M x₀ r₀ hr₀ hx₀ hB hh_Ahlf hβ_100 hj₀_pos (le_trans hjh0_le hε₄_dh)
  -- Step (2): ω_u(x₀, b r₀) ≤ δ₂ by Prop 8.4 + Ahlfors bounds (ω_u ≤ Cbar_Ahlf, m_K ≤ C_Ahlf)
  obtain ⟨E₀, hE₀⟩ := exists_min_sep_ext_ball hN ext M hr₀ hx₀ hB hh_Ahlf (by linarith)
  have hahlf0 := ext.ahlfors_regularity M x₀ r₀ hr₀ hB hh_Ahlf
  have hm0_le : badMass M.K E₀ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ ≤ ext.C_Ahlf := by
    unfold badMass
    have hsub : M.K ∩ badRegion M.K E₀ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ ⊆
        M.K ∩ Metric.ball x₀ r₀ :=
      inter_subset_inter_right M.K inter_subset_left
    have hle := le_trans (measure_mono hsub) hahlf0.2.1
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    have hpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow]
    calc (r₀ ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (M.K ∩ badRegion M.K E₀ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀)).toReal
        ≤ (r₀ ^ (N - 1))⁻¹ * (ext.C_Ahlf * r₀ ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr (pow_nonneg (le_of_lt hr₀) _))
      _ = ext.C_Ahlf := by field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
  have hω_b : omegaU M.u M.K Ω x₀ (b * r₀) ≤ δ₂ := by
    have h1 := hel_b M x₀ r₀ E₀ hr₀ hx₀ hB hh_Ahlf hβ_el hE₀
    have hterm1 : C_el * b * omegaU M.u M.K Ω x₀ r₀ ≤ δ₂ / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hahlf0.1 (mul_nonneg (le_of_lt hCel_pos) (le_of_lt hb_pos))
      have heq : C_el * b * ext.Cbar_Ahlf = δ₂ / 2 := by
        dsimp only [b]; field_simp [ne_of_gt hCel_pos, ne_of_gt hCb_pos]
      linarith
    have hterm2 : C_el_b * (betaK M.K x₀ r₀ *
        badMass M.K E₀ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ +
        etaK M.K x₀ r₀ + h.val r₀) ≤ δ₂ / 2 := by
      have hbm : betaK M.K x₀ r₀ *
          badMass M.K E₀ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ r₀ ≤
          ext.C_Ahlf * ε₄ := by
        have := mul_le_mul hβ0_le hm0_le (badMass_nonneg hr₀) (le_of_lt hε₄_pos)
        linarith
      have hh_ca : h.val r₀ ≤ ext.C_Ahlf * ε₄ := by
        calc h.val r₀ ≤ ε₄ := hh0_le
          _ ≤ ext.C_Ahlf * ε₄ := le_mul_of_one_le_left (le_of_lt hε₄_pos) ext.hC_Ahlf
      have h2ca : C_el_b * (2 * ext.C_Ahlf * ε₄) ≤ δ₂ / 4 := by
        have := mul_le_mul_of_nonneg_left hε₄_en (by positivity : 0 ≤ C_el_b * (2 * ext.C_Ahlf))
        calc C_el_b * (2 * ext.C_Ahlf * ε₄)
            = C_el_b * (2 * ext.C_Ahlf) * ε₄ := by ring
          _ ≤ C_el_b * (2 * ext.C_Ahlf) * (δ₂ / (8 * C_el_b * ext.C_Ahlf)) := this
          _ = δ₂ / 4 := by field_simp [ne_of_gt hCA_pos, (by linarith : C_el_b ≠ 0)]; ring
      have hη_en : C_el_b * (δ₃ * δ₂ ^ (N - 1)) ≤ δ₂ / 4 := by
        have hδ3_le : δ₃ ≤ δ₂ / (4 * C_el_b * δ₂ ^ (N - 1)) := le_trans (min_le_left _ _) (min_le_left _ _)
        have := mul_le_mul_of_nonneg_left hδ3_le (by positivity : 0 ≤ C_el_b * δ₂ ^ (N - 1))
        calc C_el_b * (δ₃ * δ₂ ^ (N - 1))
            = C_el_b * δ₂ ^ (N - 1) * δ₃ := by ring
          _ ≤ C_el_b * δ₂ ^ (N - 1) * (δ₂ / (4 * C_el_b * δ₂ ^ (N - 1))) := this
          _ = δ₂ / 4 := by field_simp [ne_of_gt (pow_pos hδ₂_pos (N - 1)), (by linarith : C_el_b ≠ 0)]
      nlinarith
    linarith
  -- Step (3): η_K(x₀, b r₀), β_K(x₀, b r₀), h(b r₀) ≤ (1/4) min(δ₂, eps_mass_q), hence m_K(x₀, θ r₀) ≤ δ₁
  have hbr_pos : 0 < b * r₀ := mul_pos hb_pos hr₀
  have hB_b : Metric.ball x₀ (b * r₀) ⊆ Ω := (Metric.ball_subset_ball (by nlinarith)).trans hB
  have hh_b_le : h.val (b * r₀) ≤ h.val r₀ := h.mono (b * r₀) r₀ hbr_pos (by nlinarith)
  have hh_b_Ahlf : h.val (b * r₀) ≤ ext.eps_Ahlf := le_trans hh_b_le hh_Ahlf
  have hη_b : etaK M.K x₀ (b * r₀) ≤ (1 / 4) * min δ₂ eps_mass_q := by
    have h1 := hhole2 b hb_pos hb_le1 M x₀ r₀ b hr₀ hx₀ hB hh_Ahlf (le_min hβ_100 hβ_b8) le_rfl hb_le1
    have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hη0
      (mul_nonneg (le_of_lt hCf_pos) (zpow_nonneg (le_of_lt hb_pos) _)))
    have hpow : b ^ (1 - (N : ℤ)) * δ₂ ^ (N - 1) = (2 * C_el * ext.Cbar_Ahlf) ^ (N - 1) := by
      have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_natCast, ← div_eq_inv_mul, ← div_pow]
      have hrat : δ₂ / b = 2 * C_el * ext.Cbar_Ahlf := by
        dsimp only [b]; field_simp [ne_of_gt hδ₂_pos, ne_of_gt hCel_pos, ne_of_gt hCb_pos]
      rw [hrat]
    have hδ3_le : δ₃ ≤ (1 / 4) * min δ₂ eps_mass_q / (C_flat * (2 * C_el * ext.Cbar_Ahlf) ^ (N - 1)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    calc etaK M.K x₀ (b * r₀)
        ≤ C_flat * b ^ (1 - (N : ℤ)) * (δ₃ * δ₂ ^ (N - 1)) := h2
      _ = C_flat * (b ^ (1 - (N : ℤ)) * δ₂ ^ (N - 1)) * δ₃ := by ring
      _ = C_flat * (2 * C_el * ext.Cbar_Ahlf) ^ (N - 1) * δ₃ := by rw [hpow]
      _ ≤ C_flat * (2 * C_el * ext.Cbar_Ahlf) ^ (N - 1) *
            ((1 / 4) * min δ₂ eps_mass_q / (C_flat * (2 * C_el * ext.Cbar_Ahlf) ^ (N - 1))) :=
          mul_le_mul_of_nonneg_left hδ3_le (by positivity)
      _ = (1 / 4) * min δ₂ eps_mass_q := by
          field_simp [ne_of_gt hCf_pos, ne_of_gt (pow_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hCel_pos) hCb_pos) (N - 1))]
  have hβ_b : betaK M.K x₀ (b * r₀) ≤ (1 / 4) * min δ₂ eps_mass_q := by
    have hsc := betaK_scale_le hN hbr_pos (by nlinarith : b * r₀ ≤ r₀) hx₀
    have hrat : r₀ / (b * r₀) = b⁻¹ := by field_simp [ne_of_gt hr₀, ne_of_gt hb_pos]
    rw [hrat] at hsc
    have h1 : b⁻¹ * ε₄ ≤ (1 / 4) * min δ₂ eps_mass_q := by
      have hle_min : ε₄ ≤ (1 / 4) * b * min δ₂ eps_mass_q := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        exact le_min hε₄_bδ₂ hε₄_bmq
      calc b⁻¹ * ε₄ ≤ b⁻¹ * ((1 / 4) * b * min δ₂ eps_mass_q) :=
            mul_le_mul_of_nonneg_left hle_min (inv_nonneg.mpr (le_of_lt hb_pos))
        _ = (1 / 4) * min δ₂ eps_mass_q := by field_simp [ne_of_gt hb_pos]
    exact le_trans hsc (le_trans (mul_le_mul_of_nonneg_left hβ0_le (inv_nonneg.mpr (le_of_lt hb_pos))) h1)
  have hβ_b_100 : betaK M.K x₀ (b * r₀) ≤ 1 / 4 := by
    have : (1 / 4) * min δ₂ eps_mass_q ≤ 1 / 4 := by nlinarith [min_le_left δ₂ eps_mass_q]
    linarith
  have hh_b_δ₂ : h.val (b * r₀) ≤ (1 / 4) * δ₂ := by
    have : (1 / 4) * b * δ₂ ≤ (1 / 4) * δ₂ := by nlinarith
    linarith
  -- Step (4): Jump at θ * r₀ via Prop 6.6(1) with lam and γ = θ
  have hj0_ge_lam : lam ≤ jumpNorm M.u M.K Ω x₀ r₀ := by
    have h1 : (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ ≤ lam⁻¹ := le_trans hj0_inv_le hε₄_lam
    exact (inv_le_inv₀ hj₀_pos hlam_pos).mp h1
  have hjs_θ := (hjump lam θ hlam_pos hθ_pos hθ_le1 M x₀ r₀ hr₀ hx₀ hB hh_Ahlf
    hj0_ge_lam hβ_jgam (le_trans hahlf0.1 hlam_eps)).1 θ le_rfl hθ_le1
  have hjθ_pos : 0 < jumpNorm M.u M.K Ω x₀ (θ * r₀) := lt_of_lt_of_le (by positivity) hjs_θ
  refine ⟨hjθ_pos, fun E_θ hEθ => ?_⟩
  have hθr_pos : 0 < θ * r₀ := mul_pos hθ_pos hr₀
  have hθ_eq : θ * r₀ = (b * r₀) / 4 := by dsimp only [θ]; ring
  -- m_K(x₀, θ r₀) ≤ δ₁ via Prop 8.3 on B(x₀, b r₀)
  have hm_θ : badMass M.K E_θ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (θ * r₀) ≤ δ₁ := by
    obtain ⟨Eb, hEb⟩ := exists_min_sep_ext_ball hN ext M hbr_pos hx₀ hB_b hh_b_Ahlf (by linarith)
    have hahlf_b := ext.ahlfors_regularity M x₀ (b * r₀) hbr_pos hB_b hh_b_Ahlf
    have hmb_le : badMass M.K Eb (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (b * r₀) ≤ ext.C_Ahlf := by
      unfold badMass
      have hsub : M.K ∩ badRegion M.K Eb (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (b * r₀) ⊆
          M.K ∩ Metric.ball x₀ (b * r₀) := inter_subset_inter_right M.K inter_subset_left
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans (measure_mono hsub) hahlf_b.2.1)
      rw [ENNReal.toReal_ofReal (by positivity)] at hto
      have hpow : (b * r₀) ^ (1 - (N : ℤ)) = ((b * r₀) ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      rw [hpow]
      calc ((b * r₀) ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (M.K ∩ badRegion M.K Eb (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (b * r₀))).toReal
          ≤ ((b * r₀) ^ (N - 1))⁻¹ * (ext.C_Ahlf * (b * r₀) ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr (pow_nonneg (le_of_lt hbr_pos) _))
        _ = ext.C_Ahlf := by field_simp [ne_of_gt (pow_pos hbr_pos (N - 1))]
    have hsum_mq : betaK M.K x₀ (b * r₀) + etaK M.K x₀ (b * r₀) ≤ eps_mass_q := by
      have : min δ₂ eps_mass_q ≤ eps_mass_q := min_le_right _ _
      linarith
    have hmd := (hmass_q M x₀ (b * r₀) Eb E_θ hbr_pos hx₀ hB_b hh_b_Ahlf hsum_mq hEb
      (by rwa [← hθ_eq])).1
    rw [← hθ_eq] at hmd
    have hβb_δ₂ : betaK M.K x₀ (b * r₀) ≤ (1 / 4) * δ₂ := by linarith [min_le_left δ₂ eps_mass_q]
    have hηb_δ₂ : etaK M.K x₀ (b * r₀) ≤ (1 / 4) * δ₂ := by linarith [min_le_left δ₂ eps_mass_q]
    have hbm : betaK M.K x₀ (b * r₀) *
        badMass M.K Eb (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (b * r₀) ≤
        ext.C_Ahlf * ((1 / 4) * δ₂) := by
      have := mul_le_mul hβb_δ₂ hmb_le (badMass_nonneg hbr_pos) (by positivity)
      linarith
    have hsum_3 : omegaU M.u M.K Ω x₀ (b * r₀) +
        betaK M.K x₀ (b * r₀) * badMass M.K Eb (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (b * r₀) +
        etaK M.K x₀ (b * r₀) + h.val (b * r₀) ≤ 3 * ext.C_Ahlf * δ₂ := by
      have h1 : δ₂ ≤ ext.C_Ahlf * δ₂ := le_mul_of_one_le_left (le_of_lt hδ₂_pos) ext.hC_Ahlf
      nlinarith
    have hδ2_m : δ₂ ≤ δ₁ / (3 * C_mass * ext.C_Ahlf) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc badMass M.K E_θ (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ (θ * r₀)
        ≤ C_mass * (3 * ext.C_Ahlf * δ₂) := le_trans hmd (mul_le_mul_of_nonneg_left hsum_3 (le_of_lt hCm_pos))
      _ = 3 * C_mass * ext.C_Ahlf * δ₂ := by ring
      _ ≤ 3 * C_mass * ext.C_Ahlf * (δ₁ / (3 * C_mass * ext.C_Ahlf)) :=
          mul_le_mul_of_nonneg_left hδ2_m (by positivity)
      _ = δ₁ := by field_simp [ne_of_gt hCm_pos, ne_of_gt hCA_pos]
  -- Scale remaining 5 terms from b * r₀ (or r₀) to θ * r₀ = (1/4) * (b * r₀)
  have hβ_θ : betaK M.K x₀ (θ * r₀) ≤ δ₁ := by
    have hsc := betaK_scale_le hN hθr_pos (show θ * r₀ ≤ b * r₀ by rw [hθ_eq]; linarith) hx₀
    have hrat : b * r₀ / (θ * r₀) = 4 := by rw [hθ_eq]; field_simp [ne_of_gt hbr_pos]
    rw [hrat] at hsc
    have hβb_δ₂ : betaK M.K x₀ (b * r₀) ≤ δ₂ := by linarith [min_le_left δ₂ eps_mass_q]
    have hδ2_4 : δ₂ ≤ δ₁ / 4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith
  have hω_θ : omegaU M.u M.K Ω x₀ (θ * r₀) ≤ δ₁ := by
    have hint := ahlfors_integrable_ball hN ext M hbr_pos hB_b hh_b_Ahlf
    have hsc := omegaU_scale_le hN hθr_pos (by rw [hθ_eq]; linarith) hint
    have hrat : b * r₀ / (θ * r₀) = 4 := by rw [hθ_eq]; field_simp [ne_of_gt hbr_pos]
    rw [hrat] at hsc
    have hδ2_4N : δ₂ ≤ δ₁ / (4 : ℝ) ^ (N - 1) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
    calc omegaU M.u M.K Ω x₀ (θ * r₀)
        ≤ (4 : ℝ) ^ (N - 1) * δ₂ := le_trans hsc (mul_le_mul_of_nonneg_left hω_b (by positivity))
      _ ≤ (4 : ℝ) ^ (N - 1) * (δ₁ / (4 : ℝ) ^ (N - 1)) := mul_le_mul_of_nonneg_left hδ2_4N (by positivity)
      _ = δ₁ := by field_simp
  have hη_θ : etaK M.K x₀ (θ * r₀) ≤ δ₁ := by
    have hβ_θ8 : betaK M.K x₀ r₀ ≤ min (1 / 100) (θ / 8) :=
      le_min hβ_100 (by linarith [le_trans hβ_jgam (min_le_left _ _)])
    have h1 := hhole2 θ hθ_pos hθ_le1 M x₀ r₀ θ hr₀ hx₀ hB hh_Ahlf hβ_θ8 le_rfl hθ_le1
    have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hη0
      (mul_nonneg (le_of_lt hCf_pos) (zpow_nonneg (le_of_lt hθ_pos) _)))
    have hpow : θ ^ (1 - (N : ℤ)) * δ₂ ^ (N - 1) = (8 * C_el * ext.Cbar_Ahlf) ^ (N - 1) := by
      have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_natCast, ← div_eq_inv_mul, ← div_pow]
      have hrat : δ₂ / θ = 8 * C_el * ext.Cbar_Ahlf := by
        dsimp only [θ, b]; field_simp [ne_of_gt hδ₂_pos, ne_of_gt hCel_pos, ne_of_gt hCb_pos]; ring
      rw [hrat]
    have hδ3_θ : δ₃ ≤ δ₁ / (C_flat * (8 * C_el * ext.Cbar_Ahlf) ^ (N - 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    calc etaK M.K x₀ (θ * r₀)
        ≤ C_flat * θ ^ (1 - (N : ℤ)) * (δ₃ * δ₂ ^ (N - 1)) := h2
      _ = C_flat * (θ ^ (1 - (N : ℤ)) * δ₂ ^ (N - 1)) * δ₃ := by ring
      _ = C_flat * (8 * C_el * ext.Cbar_Ahlf) ^ (N - 1) * δ₃ := by rw [hpow]
      _ ≤ C_flat * (8 * C_el * ext.Cbar_Ahlf) ^ (N - 1) *
            (δ₁ / (C_flat * (8 * C_el * ext.Cbar_Ahlf) ^ (N - 1))) :=
          mul_le_mul_of_nonneg_left hδ3_θ (by positivity)
      _ = δ₁ := by
          field_simp [ne_of_gt hCf_pos, ne_of_gt (pow_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hCel_pos) hCb_pos) (N - 1))]
  have hj_θ : (jumpNorm M.u M.K Ω x₀ (θ * r₀))⁻¹ ≤ δ₁ := by
    have hinv := inv_anti₀ (by positivity : 0 < (1 / 2) * (Real.sqrt θ)⁻¹ * jumpNorm M.u M.K Ω x₀ r₀) hjs_θ
    have heq : ((1 / 2 : ℝ) * (Real.sqrt θ)⁻¹ * jumpNorm M.u M.K Ω x₀ r₀)⁻¹ =
        2 * Real.sqrt θ * (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hθ_pos), ne_of_gt hj₀_pos]
    rw [heq] at hinv
    have h2θ : 2 * Real.sqrt θ ≤ 1 := by
      have hθ14 : θ ≤ 1 / 4 := by dsimp only [θ]; linarith
      have h1 : Real.sqrt θ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hθ14
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    calc (jumpNorm M.u M.K Ω x₀ (θ * r₀))⁻¹
        ≤ 2 * Real.sqrt θ * (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ := hinv
      _ ≤ 1 * (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ := mul_le_mul_of_nonneg_right h2θ hj0_inv_nn
      _ ≤ ε₄ := by linarith
      _ ≤ δ₁ := hε₄_δ₁
  have hh_θ : h.val (θ * r₀) ≤ δ₁ :=
    le_trans (h.mono (θ * r₀) r₀ hθr_pos (by nlinarith)) (le_trans hh0_le hε₄_δ₁)
  have h6δ₁ : 6 * δ₁ ≤ ε₃ := by
    have : δ₁ ≤ ε₃ / 6 := min_le_right _ _
    linarith
  linarith

end Griffith325
end
