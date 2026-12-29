module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Proofs.Sec2_ConeTrace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 3 (Part 2): Flat-Obstacle Lower Density (`thm:min-sep` Part 2, `(3.1)`)

Universal dimensional lower density bound `c_{ext, N} r^{N-1}` for any obstacle minimizer
`Ω_* ∈ ObstacleClass K x₀ r₀ ν` on every ball `B(x, r) ⊆ B(x₀, r₀) \ K` centered at
`x ∈ spt(‖D χ_{Ω_*}‖) ∩ (B(x₀, r₀) \ K)`, proved by the three exhaustive regimes:
- Regime A (`r ≥ 4 β r₀`): two opposite interior balls in `D^+` and `D^-` + relative isoperimetric;
- Regime B (`0 < r < β r₀`): inward/outward ball competitors (`mag12_ball_coarea_union/diff`) +
  elementary finite-difference 1D ODE `(m b)^{1/N} - (m a)^{1/N} ≥ (c_iso / N) (b - a)` +
  relative isoperimetric;
- Regime C (`β r₀ ≤ r < 4 β r₀`): monotonicity from Regime B at radius `β r₀ / 2`.
-/

/-- Elementary polynomial inequality: for `0 ≤ v ≤ u` and `N ≥ 1`,
`u ^ N - v ^ N ≤ N * u ^ (N - 1) * (u - v)`. -/
private lemma pow_sub_pow_le_mul_sub {N : ℕ} (hN : 1 ≤ N) {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    u ^ N - v ^ N ≤ (N : ℝ) * u ^ (N - 1) * (u - v) := by
  have hu : 0 ≤ u := le_trans hv hvu
  have hfac : u ^ N - v ^ N = (u - v) * ∑ i ∈ Finset.range N, u ^ i * v ^ (N - 1 - i) := by
    have h1 := geom_sum₂_mul u v N
    -- geom_sum₂_mul gives (∑ i ∈ range N, u^i * v^(N-1-i)) * (u - v) = u^N - v^N
    linarith
  rw [hfac]
  have hsum : ∑ i ∈ Finset.range N, u ^ i * v ^ (N - 1 - i) ≤ (N : ℝ) * u ^ (N - 1) := by
    calc ∑ i ∈ Finset.range N, u ^ i * v ^ (N - 1 - i)
        ≤ ∑ _i ∈ Finset.range N, u ^ (N - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiN : i < N := Finset.mem_range.mp hi
          calc u ^ i * v ^ (N - 1 - i)
              ≤ u ^ i * u ^ (N - 1 - i) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu _) (pow_nonneg hu _)
            _ = u ^ (i + (N - 1 - i)) := (pow_add u i (N - 1 - i)).symm
            _ = u ^ (N - 1) := by congr 1; omega
      _ = (N : ℝ) * u ^ (N - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hvu)
  linarith

/-- Elementary 1D differential inequality via uniform continuity + telescoping sum (no Lebesgue
differentiation needed): if `m(t) = ∫ s in 0..t, shell s` with `shell ≥ 0`, `m > 0` on `(0, r]`,
and `c * m(t)^((N-1)/N) ≤ shell t` for a.e. `t ∈ (a, b)` (`0 < a < b ≤ r`), then
`(c / N) * (b - a) ≤ (m b)^(1/N) - (m a)^(1/N)`. -/
private lemma ode_rpow_diff_ge {N : ℕ} (hN : 2 ≤ N) {r c a b : ℝ}
    (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) (hab : a < b) (hb : b ≤ r)
    {shell : ℝ → ℝ} (hshell_nn : ∀ t, 0 ≤ shell t)
    (hshell_int : IntervalIntegrable shell volume 0 r)
    (m : ℝ → ℝ) (hm_eq : ∀ t ∈ Icc 0 r, m t = ∫ s in (0 : ℝ)..t, shell s)
    (hm_pos : 0 < m a)
    (hode : ∀ᵐ t ∂(volume.restrict (Ioo a b)), c * (m t) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ shell t) :
    (c / (N : ℝ)) * (b - a) ≤ (m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ)) := by
  have hN1_le : 1 ≤ N := Nat.le_trans (by decide) hN
  have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_mono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ r → m s ≤ m t := by
    intro s t hs hst ht
    rw [hm_eq s ⟨hs, le_trans hst ht⟩, hm_eq t ⟨le_trans hs hst, ht⟩]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := s) (c := t)
      (hshell_int.mono_set (by rw [uIcc_of_le hs, uIcc_of_le (le_of_lt hr)]; exact Icc_subset_Icc le_rfl (le_trans hst ht)))
      (hshell_int.mono_set (by rw [uIcc_of_le hst, uIcc_of_le (le_of_lt hr)]; exact Icc_subset_Icc hs ht))
    have hsub : 0 ≤ ∫ u in s..t, shell u := intervalIntegral.integral_nonneg hst (fun u _ => hshell_nn u)
    linarith
  have hm_sub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → m t - m s = ∫ u in s..t, shell u := by
    intro s t hs hst ht
    rw [hm_eq s ⟨by linarith, by linarith⟩, hm_eq t ⟨by linarith, by linarith⟩]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := s) (c := t)
      (hshell_int.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (le_of_lt hr)]; exact Icc_subset_Icc le_rfl (by linarith)))
      (hshell_int.mono_set (by rw [uIcc_of_le hst, uIcc_of_le (le_of_lt hr)]; exact Icc_subset_Icc (by linarith) (by linarith)))
    linarith
  have hm_cont : ContinuousOn m (Icc a b) := by
    have hint_uIcc : IntegrableOn shell (uIcc (0 : ℝ) r) volume := by
      rw [uIcc_of_le (le_of_lt hr)]
      exact hshell_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, shell s) (Icc 0 r) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := r) (f := shell) hint_uIcc
      rwa [uIcc_of_le (le_of_lt hr)] at h1
    exact (hprim.mono (Icc_subset_Icc (le_of_lt ha) hb)).congr fun t ht => hm_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm_ucont : UniformContinuousOn m (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hm_cont
  -- Prove for every ε > 0: c * (b - a) ≤ (1 + ε) * N * ((m b)^(1/N) - (m a)^(1/N))
  suffices hε : ∀ ε : ℝ, 0 < ε →
      c * (b - a) ≤ (1 + ε) * (N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) by
    by_contra hlt; push Not at hlt
    let gap := (c / (N : ℝ)) * (b - a) - ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ)))
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hdiff_nn : 0 ≤ (m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ)) := by
      have := Real.rpow_le_rpow (le_of_lt hm_pos) (hm_mono a b (le_of_lt ha) (le_of_lt hab) hb) (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      linarith
    let ε := (N : ℝ) * gap / (2 * ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) + 1))
    have hε_pos : 0 < ε := by positivity
    have hbound := hε ε hε_pos
    have hmul : ε * ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ)))) < (N : ℝ) * gap / 2 := by
      have hden : 0 < 2 * ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) + 1) := by positivity
      dsimp only [ε]
      calc (N : ℝ) * gap / (2 * ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) + 1)) *
            ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))))
          < (N : ℝ) * gap / (2 * ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) + 1)) *
            ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos (by positivity) hden)
        _ = (N : ℝ) * gap / 2 := by field_simp [ne_of_gt hden]
    have hNgap : (N : ℝ) * gap = c * (b - a) - (N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) := by
      dsimp only [gap]; field_simp [ne_of_gt hN_pos]
    have hdist_eq : (1 + ε) * (N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) =
        (N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ))) +
        ε * ((N : ℝ) * ((m b) ^ ((1 : ℝ) / (N : ℝ)) - (m a) ^ ((1 : ℝ) / (N : ℝ)))) := by ring
    have hNgap_pos : 0 < (N : ℝ) * gap := mul_pos hN_pos hgap
    linarith
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hm_ucont (ε * m a) (mul_pos hε hm_pos)
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
  have hM_pos : 0 < M := by
    by_contra h0; have : M = 0 := by omega
    subst this; simp at hM; linarith [div_pos (sub_pos.mpr hab) hδ_pos]
  let h := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hh_lt_δ : h < δ := by
    dsimp only [h]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
    have := (div_lt_iff₀ hδ_pos).mp hM
    linarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * h
  have ht_mem : ∀ k ≤ M, t k ∈ Icc a b := fun k hk => by
    dsimp only [t, h]; constructor
    · have : 0 ≤ (k : ℝ) * ((b - a) / (M : ℝ)) := by positivity
      linarith
    · have h1 : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
      have h2 : (k : ℝ) * ((b - a) / (M : ℝ)) ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [mul_div_cancel₀ _ (by positivity : (M : ℝ) ≠ 0)] at h2
      linarith
  have ht0 : t 0 = a := by simp [t]
  have htM : t M = b := by dsimp only [t, h]; field_simp [show (M : ℝ) ≠ 0 by positivity]; ring
  -- Bound each step k < M
  have hstep : ∀ k ∈ Finset.range M,
      c * h ≤ (1 + ε) * (N : ℝ) * ((m (t (k + 1))) ^ ((1 : ℝ) / (N : ℝ)) - (m (t k)) ^ ((1 : ℝ) / (N : ℝ))) := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    have htk_mem := ht_mem k (le_of_lt hkM)
    have htk1_mem := ht_mem (k + 1) hkM
    have htk_lt : t k < t (k + 1) := by dsimp only [t]; push_cast; linarith
    have hmk_pos : 0 < m (t k) := lt_of_lt_of_le hm_pos (hm_mono a (t k) (le_of_lt ha) htk_mem.1 (by linarith [htk_mem.2]))
    have hmk1_ge : m (t k) ≤ m (t (k + 1)) := hm_mono (t k) (t (k + 1)) (by linarith [htk_mem.1]) (le_of_lt htk_lt) (by linarith [htk1_mem.2])
    have hmk1_pos : 0 < m (t (k + 1)) := lt_of_lt_of_le hmk_pos hmk1_ge
    -- Integral lower bound on [t k, t (k+1)]: c * h * (m (t k))^((N-1)/N) ≤ m (t (k+1)) - m (t k)
    have hint_ge : c * h * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ m (t (k + 1)) - m (t k) := by
      rw [hm_sub (t k) (t (k + 1)) htk_mem.1 (le_of_lt htk_lt) htk1_mem.2,
          intervalIntegral.integral_of_le (le_of_lt htk_lt)]
      have hsub_Ioo : Ioo (t k) (t (k + 1)) ⊆ Ioo a b := Ioo_subset_Ioo htk_mem.1 htk1_mem.2
      have hode_sub : ∀ᵐ s ∂(volume.restrict (Ioo (t k) (t (k + 1)))),
          c * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ shell s := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hode, ae_restrict_mem measurableSet_Ioo] with s hs hsI
        have hms : m (t k) ≤ m s := hm_mono (t k) s (by linarith [htk_mem.1]) (le_of_lt hsI.1) (by linarith [hsI.2, htk1_mem.2])
        have hpow : (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ (m s) ^ (((N : ℝ) - 1) / (N : ℝ)) :=
          Real.rpow_le_rpow (le_of_lt hmk_pos) hms (div_nonneg (by linarith) (le_of_lt hN_pos))
        exact le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hc)) hs
      have hshell_int_sub : IntegrableOn shell (Ioc (t k) (t (k + 1))) volume :=
        (hshell_int.mono_set (by rw [uIcc_of_le (le_of_lt htk_lt), uIcc_of_le (le_of_lt hr)]; exact Icc_subset_Icc (by linarith [htk_mem.1]) (by linarith [htk1_mem.2]))).1
      have hae_Ioc : (Ioc (t k) (t (k + 1)) : Set ℝ) =ᵐ[volume] (Ioo (t k) (t (k + 1)) : Set ℝ) := Ioo_ae_eq_Ioc.symm
      have hconst_int : IntegrableOn (fun _ : ℝ => c * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ))) (Ioo (t k) (t (k + 1))) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [setIntegral_congr_set hae_Ioc]
      have hmono_int := setIntegral_mono_ae_restrict hconst_int (hshell_int_sub.congr_set_ae hae_Ioc.symm) hode_sub
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt htk_lt))] at hmono_int
      have hdiff_h : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
      rw [hdiff_h] at hmono_int
      linarith
    -- Upper bound by pow_sub_pow_le_mul_sub: m (t(k+1)) - m (t k) ≤ N * (m(t(k+1)))^((N-1)/N) * (u - v)
    let u := (m (t (k + 1))) ^ ((1 : ℝ) / (N : ℝ))
    let v := (m (t k)) ^ ((1 : ℝ) / (N : ℝ))
    have huN : u ^ N = m (t (k + 1)) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hmk1_pos), one_div_mul_cancel (ne_of_gt hN_pos), Real.rpow_one]
    have hvN : v ^ N = m (t k) := by
      dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hmk_pos), one_div_mul_cancel (ne_of_gt hN_pos), Real.rpow_one]
    have huN1 : u ^ (N - 1) = (m (t (k + 1))) ^ (((N : ℝ) - 1) / (N : ℝ)) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hmk1_pos)]
      congr 1; rw [Nat.cast_sub hN1_le, Nat.cast_one]; ring
    have huv_le : v ≤ u := Real.rpow_le_rpow (le_of_lt hmk_pos) hmk1_ge (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hpoly := pow_sub_pow_le_mul_sub hN1_le (Real.rpow_nonneg (le_of_lt hmk_pos) _) huv_le
    rw [huN, hvN, huN1] at hpoly
    -- Compare (m (t(k+1)))^((N-1)/N) ≤ (1 + ε) * (m (t k))^((N-1)/N) via uniform continuity!
    have hdist_t : dist (t (k + 1)) (t k) < δ := by
      rw [Real.dist_eq, show t (k + 1) - t k = h by dsimp only [t]; push_cast; ring, abs_of_pos hh_pos]; exact hh_lt_δ
    have hmdist := hδ (t (k + 1)) htk1_mem (t k) htk_mem hdist_t
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmk1_ge)] at hmdist
    have hratio_m : m (t (k + 1)) ≤ (1 + ε) * m (t k) := by
      have : m a ≤ m (t k) := hm_mono a (t k) (le_of_lt ha) htk_mem.1 (by linarith [htk_mem.2])
      nlinarith
    have hratio_pow : (m (t (k + 1))) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ (1 + ε) * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) := by
      have hexp_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hN_pos)
      have hexp_le1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
      calc (m (t (k + 1))) ^ (((N : ℝ) - 1) / (N : ℝ))
          ≤ ((1 + ε) * m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) := Real.rpow_le_rpow (le_of_lt hmk1_pos) hratio_m hexp_nn
        _ = (1 + ε) ^ (((N : ℝ) - 1) / (N : ℝ)) * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) :=
            Real.mul_rpow (by linarith) (le_of_lt hmk_pos)
        _ ≤ (1 + ε) ^ (1 : ℝ) * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le1) (Real.rpow_nonneg (le_of_lt hmk_pos) _)
        _ = (1 + ε) * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) := by rw [Real.rpow_one]
    have hcomb : c * h * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤
        (1 + ε) * (N : ℝ) * (u - v) * (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) := by
      have huv_nn : 0 ≤ u - v := sub_nonneg.mpr (Real.rpow_le_rpow (le_of_lt hmk_pos) hmk1_ge (by positivity))
      have h1 := mul_le_mul_of_nonneg_left hratio_pow (le_of_lt hN_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 huv_nn
      linarith
    have hpow_pos : 0 < (m (t k)) ^ (((N : ℝ) - 1) / (N : ℝ)) := Real.rpow_pos_of_pos hmk_pos _
    have hfin := le_of_mul_le_mul_right hcomb hpow_pos
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_range_sub (fun k => (m (t k)) ^ ((1 : ℝ) / (N : ℝ))) M, ht0, htM] at hsum
  have hMh : (M : ℝ) * (c * h) = c * (b - a) := by
    dsimp only [h]; field_simp [show (M : ℝ) ≠ 0 by positivity]
  linarith

/-- Core 1D dichotomy: if `m(t) = ∫ s in 0..t, shell s > 0` on `(0, r]` and
`c * m(t)^((N-1)/N) ≤ shell t` a.e. wherever `m(t) ≤ (1/2) * (ω_N * t^N)`, then
`min ((1/2)^(N+1) * ω_N) ((c / (2 * N))^N) * r^N ≤ m r`. -/
private lemma ode_mass_lower_bound {N : ℕ} (hN : 2 ≤ N) {r c ω : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hω : 0 < ω)
    {shell : ℝ → ℝ} (hshell_nn : ∀ t, 0 ≤ shell t)
    (hshell_int : IntervalIntegrable shell volume 0 r)
    (m : ℝ → ℝ) (hm_eq : ∀ t ∈ Icc 0 r, m t = ∫ s in (0 : ℝ)..t, shell s)
    (hm_pos : ∀ t ∈ Ioc 0 r, 0 < m t)
    (hode : ∀ᵐ t ∂(volume.restrict (Ioo 0 r)),
      m t ≤ (1 / 2) * (ω * t ^ N) → c * (m t) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ shell t) :
    min ((1 / 2 : ℝ) ^ (N + 1) * ω) ((c / (2 * (N : ℝ))) ^ N) * r ^ N ≤ m r := by
  have hm_mono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ r → m s ≤ m t := by
    intro s t hs hst ht
    rw [hm_eq s ⟨hs, le_trans hst ht⟩, hm_eq t ⟨le_trans hs hst, ht⟩]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hshell_int.mono_set (by rw [uIcc_of_le hs, uIcc_of_le (le_of_lt hr)]; exact Icc_subset_Icc le_rfl (le_trans hst ht)))
      (hshell_int.mono_set (by rw [uIcc_of_le hst, uIcc_of_le (le_of_lt hr)]; exact Icc_subset_Icc hs ht))
    have hsub : 0 ≤ ∫ u in s..t, shell u := intervalIntegral.integral_nonneg hst (fun u _ => hshell_nn u)
    linarith
  -- Either there exists t ∈ [r/2, r] with m t ≥ (1/2) * ω * t^N (giving (1/2)^(N+1) * ω * r^N ≤ m r),
  -- or m t < (1/2) * ω * t^N for ALL t ∈ [r/2, r] (giving (c / (2N))^N * r^N ≤ m r via ODE on [r/2, r])!
  by_cases hex : ∃ t ∈ Icc (r / 2) r, (1 / 2) * (ω * t ^ N) ≤ m t
  · obtain ⟨t, ⟨ht1, ht2⟩, hmt⟩ := hex
    have hpow : (r / 2) ^ N ≤ t ^ N := pow_le_pow_left₀ (by positivity) ht1 N
    have hle_mr : m t ≤ m r := hm_mono t r (by linarith) ht2 le_rfl
    have hge : (1 / 2 : ℝ) ^ (N + 1) * ω * r ^ N ≤ m r := by
      have heq : (1 / 2 : ℝ) ^ (N + 1) * ω * r ^ N = (1 / 2) * (ω * (r / 2) ^ N) := by
        rw [pow_succ, show r / 2 = (1 / 2) * r by ring, mul_pow]; ring
      rw [heq]; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (le_of_lt hr) N)) hge
  · push Not at hex
    -- On ALL of (r/2, r), m t < (1/2) * ω * t^N, so the ODE holds a.e. on (r/2, r)!
    have hode_half : ∀ᵐ t ∂(volume.restrict (Ioo (r / 2) r)),
        c * (m t) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ shell t := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by linarith) le_rfl) hode,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      exact ht (le_of_lt (hex t ⟨le_of_lt htI.1, le_of_lt htI.2⟩))
    have hdiff := ode_rpow_diff_ge hN hr hc (by positivity : 0 < r / 2) (by linarith : r / 2 < r) le_rfl
      hshell_nn hshell_int m hm_eq (hm_pos (r / 2) ⟨by positivity, by linarith⟩) hode_half
    have hma_nn : 0 ≤ (m (r / 2)) ^ ((1 : ℝ) / (N : ℝ)) :=
      Real.rpow_nonneg (le_of_lt (hm_pos (r / 2) ⟨by positivity, by linarith⟩)) _
    have hmr_rpow : (c / (2 * (N : ℝ))) * r ≤ (m r) ^ ((1 : ℝ) / (N : ℝ)) := by
      have heq : (c / (N : ℝ)) * (r - r / 2) = (c / (2 * (N : ℝ))) * r := by ring
      linarith
    have hmr_pow : ((c / (2 * (N : ℝ))) * r) ^ N ≤ m r := by
      have h1 := pow_le_pow_left₀ (by positivity) hmr_rpow N
      have h2 : ((m r) ^ ((1 : ℝ) / (N : ℝ))) ^ N = m r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hm_pos r ⟨hr, le_rfl⟩)),
          one_div_mul_cancel (by positivity : (N : ℝ) ≠ 0), Real.rpow_one]
      rwa [h2] at h1
    rw [mul_pow] at hmr_pow
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (le_of_lt hr) N)) hmr_pow

/-- **Theorem 3.1 (Part 2, Flat-Obstacle Lower Density `(3.1)`)**:
There exists a universal constant `c_ext_N > 0` (depending only on `N` and `ext`) such that for any
optimal normal `ν` of `K` in `B(x₀, r₀)`, any minimizer `Ωstar ∈ ObstacleClass K x₀ r₀ ν` of
`perimeter · (B(x₀, r₀) \ K)` with finite total perimeter in `B(x₀, r₀)`, every
`x ∈ sptPerimeter Ωstar (B(x₀, r₀)) ∩ (B(x₀, r₀) \ K)`, and every `r > 0` with
`B(x, r) ⊆ B(x₀, r₀) \ K`:
`perimeter Ωstar (B(x, r)) = H^{N-1}(∂^* Ωstar ∩ B(x, r)) ≥ c_ext_N * r^{N-1}`. -/
theorem theorem_3_1_part2_lower_dens {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ c_ext_N : ℝ, 0 < c_ext_N ∧
      ∀ (K : Set (Euc N)) (x₀ ν : Euc N) (r₀ : ℝ) (Ωstar : Set (Euc N)),
        0 < r₀ → IsRelClosedIn K (Metric.ball x₀ r₀) → x₀ ∈ K →
        betaK K x₀ r₀ ≤ 1 / 2 → hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤ →
        IsOptimalNormal K x₀ r₀ ν → Ωstar ∈ ObstacleClass K x₀ r₀ ν →
        perimeter Ωstar (Metric.ball x₀ r₀) < ⊤ →
        (∀ Q ∈ ObstacleClass K x₀ r₀ ν,
          perimeter Ωstar (Metric.ball x₀ r₀ \ K) ≤ perimeter Q (Metric.ball x₀ r₀ \ K)) →
        ∀ (x : Euc N) (r : ℝ),
          x ∈ sptPerimeter Ωstar (Metric.ball x₀ r₀) →
          x ∈ Metric.ball x₀ r₀ \ K →
          0 < r → Metric.ball x r ⊆ Metric.ball x₀ r₀ \ K →
          perimeter Ωstar (Metric.ball x r) =
            hausdorffEuc (N - 1) (reducedBoundary Ωstar ∩ Metric.ball x r) ∧
          ENNReal.ofReal (c_ext_N * r ^ (N - 1)) ≤ perimeter Ωstar (Metric.ball x r) := by
  obtain ⟨c_iso, hc_iso, hisop⟩ := ext.mag12_rel_isop
  have hω_pos : 0 < (volume (Metric.ball (0 : Euc N) 1)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)) (ne_of_lt measure_ball_lt_top)
  let ω := (volume (Metric.ball (0 : Euc N) 1)).toReal
  let c_mass : ℝ := min ((1 / 8 : ℝ) ^ N * ω) (min ((1 / 2 : ℝ) ^ (N + 1) * ω) ((c_iso / (2 * (N : ℝ))) ^ N))
  have hc_mass_pos : 0 < c_mass := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let c_base : ℝ := c_iso * c_mass ^ (((N : ℝ) - 1) / (N : ℝ))
  have hc_base_pos : 0 < c_base := mul_pos hc_iso (Real.rpow_pos_of_pos hc_mass_pos _)
  -- Factor (1/8)^(N-1) covers Regime C (shrink to r' = β r₀ / 2 ≥ r / 8) and Regime B (shrink to r / 2)
  let c_ext_N : ℝ := c_base * (1 / 8 : ℝ) ^ (N - 1)
  have hc_ext_pos : 0 < c_ext_N := by positivity
  refine ⟨c_ext_N, hc_ext_pos, ?_⟩
  intro K x₀ ν r₀ Ωstar hr₀ hK_cl hx₀ hβ _ hν hΩstar_obs hΩstar_perB hΩstar_min x r hx_spt hx_UK hr hBx
  have hΩstar_meas : MeasurableSet Ωstar := hΩstar_obs.1
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν.1
  have hUK_open : IsOpen (Metric.ball x₀ r₀ \ K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    have heq : Metric.ball x₀ r₀ \ K = Metric.ball x₀ r₀ \ F := by
      ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hΩstar_perUK_fin : perimeter Ωstar (Metric.ball x₀ r₀ \ K) < ⊤ :=
    lt_of_le_of_lt (perimeter_mono_open hΩstar_meas hUK_open Set.sdiff_subset) hΩstar_perB
  have hBx_per_fin : perimeter Ωstar (Metric.ball x r) < ⊤ :=
    lt_of_le_of_lt (perimeter_mono_open hΩstar_meas Metric.isOpen_ball (hBx.trans Set.sdiff_subset)) hΩstar_perB
  refine ⟨ext.afp00_degiorgi_perim Ωstar (Metric.ball x r) Metric.isOpen_ball hΩstar_meas hBx_per_fin, ?_⟩
  -- Helper: volume of B(z, s) is ω * s^N
  have hvol_ball : ∀ (z : Euc N) (s : ℝ), 0 < s → (volume (Metric.ball z s)).toReal = ω * s ^ N := by
    intro z s hs
    rw [Measure.addHaar_ball_of_pos volume z hs, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
  -- Helper: if both phases have volume ≥ c_mass * s^N inside B(x, s) ⊆ B(x, r), then perimeter ≥ c_base * s^{N-1}
  have hisop_ball : ∀ s : ℝ, 0 < s → s ≤ r →
      c_mass * s ^ N ≤ (volume (Ωstar ∩ Metric.ball x s)).toReal →
      c_mass * s ^ N ≤ (volume (Metric.ball x s \ Ωstar)).toReal →
      ENNReal.ofReal (c_base * s ^ (N - 1)) ≤ perimeter Ωstar (Metric.ball x r) := by
    intro s hs hsr hpos_vol hneg_vol
    have hmin_ge : c_mass * s ^ N ≤
        min (volume (Ωstar ∩ Metric.ball x s)).toReal (volume (Metric.ball x s \ Ωstar)).toReal :=
      le_min hpos_vol hneg_vol
    have hpow_eq : (c_mass * s ^ N) ^ (((N : ℝ) - 1) / (N : ℝ)) =
        c_mass ^ (((N : ℝ) - 1) / (N : ℝ)) * s ^ (N - 1) := by
      rw [Real.mul_rpow (le_of_lt hc_mass_pos) (pow_nonneg (le_of_lt hs) N),
          ← Real.rpow_natCast s N, ← Real.rpow_mul (le_of_lt hs),
          mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0),
          ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N), Real.rpow_natCast]
    have hiso := hisop Ωstar x s hs hΩstar_meas
    have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) (by positivity)
    have hrpow_le := Real.rpow_le_rpow (by positivity) hmin_ge hexp_nn
    rw [hpow_eq] at hrpow_le
    have hstep : ENNReal.ofReal (c_base * s ^ (N - 1)) ≤ perimeter Ωstar (Metric.ball x s) := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hiso
      dsimp only [c_base]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hc_iso)
    exact le_trans hstep (perimeter_mono_open hΩstar_meas Metric.isOpen_ball (Metric.ball_subset_ball hsr))
  -- Step 0: x ∈ sptPerimeter Ωstar B implies |⟪x - x₀, ν⟫| ≤ β * r₀
  set β := betaK K x₀ r₀
  have hβ_nn : 0 ≤ β := by
    unfold β; unfold betaK
    refine le_csInf ⟨betaKDir K x₀ r₀ ν, ν, hν.1, rfl⟩ ?_
    rintro _ ⟨u, _, rfl⟩; unfold betaKDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
    have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u)) (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)
  have hx_slab : |inner ℝ (x - x₀) ν| ≤ β * r₀ := by
    by_contra hgt; push Not at hgt
    have hper0_of_null : ∀ δ : ℝ, 0 < δ → Metric.ball x δ ⊆ Metric.ball x₀ r₀ →
        (volume (Metric.ball x δ \ Ωstar) = 0 ∨ volume (Ωstar ∩ Metric.ball x δ) = 0) → False := by
      intro δ hδ hBδ hnull
      have hp0 : perimeter Ωstar (Metric.ball x δ) = 0 := by
        rcases hnull with h1 | h0
        · have hcongr : ∀ φ : Euc N → Euc N, ∫ y in Ωstar ∩ Metric.ball x δ, divVec φ y =
              ∫ y in Set.univ ∩ Metric.ball x δ, divVec φ y := fun φ => setIntegral_congr_set (by
                rw [univ_inter, MeasureTheory.ae_eq_set]
                exact ⟨measure_mono_null (fun y hy => absurd hy.1.2 hy.2) measure_empty,
                  measure_mono_null (show (Metric.ball x δ \ (Ωstar ∩ Metric.ball x δ)) ⊆ Metric.ball x δ \ Ωstar from
                    fun y hy => ⟨hy.1, fun h => hy.2 ⟨h, hy.1⟩⟩) h1⟩)
          have heq : perimeter Ωstar (Metric.ball x δ) = perimeter (Set.univ : Set (Euc N)) (Metric.ball x δ) := by
            unfold perimeter; exact iSup_congr fun φ => iSup_congr fun _ => by rw [hcongr φ]
          rw [heq]; exact perimeter_univ_eq hN ext Metric.isOpen_ball
        · unfold perimeter
          refine le_antisymm (iSup_le fun φ => iSup_le fun _ => ?_) zero_le
          rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]; simp
      exact lt_irrefl _ (hp0 ▸ hx_spt.2 δ hδ hBδ)
    rcases le_or_gt 0 (inner ℝ (x - x₀) ν) with hnn | hlt
    · rw [abs_of_nonneg hnn] at hgt
      have hDp_open : IsOpen (polarCapPos x₀ r₀ (β * r₀) ν) := by
        unfold polarCapPos
        exact Metric.isOpen_ball.inter (isOpen_lt continuous_const
          (Continuous.inner (𝕜 := ℝ) (continuous_id.sub continuous_const) continuous_const))
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hDp_open x ⟨hx_UK.1, hgt⟩
      exact hper0_of_null δ hδ (hBδ.trans fun y hy => hy.1)
        (Or.inl (measure_mono_null (Set.sdiff_subset_sdiff_left hBδ) hΩstar_obs.2.2.1))
    · rw [abs_of_neg hlt] at hgt
      have hDm_open : IsOpen (polarCapNeg x₀ r₀ (β * r₀) ν) := by
        unfold polarCapNeg
        exact Metric.isOpen_ball.inter (isOpen_lt continuous_const
          (Continuous.neg (Continuous.inner (𝕜 := ℝ) (continuous_id.sub continuous_const) continuous_const)))
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hDm_open x ⟨hx_UK.1, by linarith⟩
      exact hper0_of_null δ hδ (hBδ.trans fun y hy => hy.1)
        (Or.inr (measure_mono_null (show Ωstar ∩ Metric.ball x δ ⊆ Ωstar ∩ polarCapNeg x₀ r₀ (β * r₀) ν from
          fun y hy => ⟨hy.1, hBδ hy.2⟩) hΩstar_obs.2.2.2))
  -- Helper: for every t ∈ (0, r], both |Ωstar ∩ B(x, t)| > 0 and |B(x, t) \ Ωstar| > 0
  have hboth_pos : ∀ t : ℝ, 0 < t → t ≤ r →
      0 < (volume (Ωstar ∩ Metric.ball x t)).toReal ∧ 0 < (volume (Metric.ball x t \ Ωstar)).toReal := by
    intro t ht htr
    have hBt_sub : Metric.ball x t ⊆ Metric.ball x₀ r₀ := (Metric.ball_subset_ball htr).trans (hBx.trans Set.sdiff_subset)
    have hpos_per := hx_spt.2 t ht hBt_sub
    have hfin : volume (Metric.ball x t) ≠ ⊤ := measure_ball_lt_top.ne
    constructor
    · refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))
      intro h0
      have hp0 : perimeter Ωstar (Metric.ball x t) = 0 := by
        unfold perimeter
        refine le_antisymm (iSup_le fun φ => iSup_le fun _ => ?_) zero_le
        rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]; simp
      rw [hp0] at hpos_per; exact lt_irrefl _ hpos_per
    · refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset))
      intro h0
      have hcongr : ∀ φ : Euc N → Euc N, ∫ y in Ωstar ∩ Metric.ball x t, divVec φ y =
          ∫ y in Set.univ ∩ Metric.ball x t, divVec φ y := fun φ => setIntegral_congr_set (by
            rw [univ_inter, MeasureTheory.ae_eq_set]
            exact ⟨measure_mono_null (fun y hy => absurd hy.1.2 hy.2) measure_empty,
              measure_mono_null (show (Metric.ball x t \ (Ωstar ∩ Metric.ball x t)) ⊆ Metric.ball x t \ Ωstar from
                fun y hy => ⟨hy.1, fun h => hy.2 ⟨h, hy.1⟩⟩) h0⟩)
      have hp0 : perimeter Ωstar (Metric.ball x t) = 0 := by
        have heq : perimeter Ωstar (Metric.ball x t) = perimeter (Set.univ : Set (Euc N)) (Metric.ball x t) := by
          unfold perimeter; exact iSup_congr fun φ => iSup_congr fun _ => by rw [hcongr φ]
        rw [heq]; exact perimeter_univ_eq hN ext Metric.isOpen_ball
      rw [hp0] at hpos_per; exact lt_irrefl _ hpos_per
  -- Helper for Regime B (add competitor Ωstar ∪ B(x, t) valid for all t ∈ (0, s])
  have hode_add : ∀ s : ℝ, 0 < s → s ≤ r →
      Disjoint (Metric.ball x s) (polarCapNeg x₀ r₀ (β * r₀) ν) →
      c_mass * s ^ N ≤ (volume (Metric.ball x s \ Ωstar)).toReal := by
    intro s hs hsr hdisj_neg
    have hBs_UK : Metric.ball x s ⊆ Metric.ball x₀ r₀ \ K := (Metric.ball_subset_ball hsr).trans hBx
    obtain ⟨shell, hshell_nn, hshell_int, hshell_eq, hshell_ae⟩ :=
      ext.mag12_ball_coarea_union Ωstar (Metric.ball x₀ r₀ \ K) x s hUK_open hΩstar_meas hΩstar_perUK_fin hs hBs_UK
    have hode_s : ∀ᵐ t ∂(volume.restrict (Ioo 0 s)),
        (volume (Metric.ball x t \ Ωstar)).toReal ≤ (1 / 2) * (ω * t ^ N) →
        c_iso * ((volume (Metric.ball x t \ Ωstar)).toReal) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ shell t := by
      filter_upwards [hshell_ae, ae_restrict_mem measurableSet_Ioo] with t ⟨hper_comp, hper_split⟩ ht hhalf
      let Q' := Ωstar ∪ Metric.ball x t
      have hQ'_obs : Q' ∈ ObstacleClass K x₀ r₀ ν := by
        refine ⟨hΩstar_meas.union measurableSet_ball,
          union_subset hΩstar_obs.2.1 ((Metric.ball_subset_ball (le_of_lt ht.2)).trans (hBs_UK.trans Set.sdiff_subset)),
          measure_mono_null (Set.sdiff_subset_sdiff_right subset_union_left) hΩstar_obs.2.2.1, ?_⟩
        have hdisj_t : Disjoint (Metric.ball x t) (polarCapNeg x₀ r₀ (β * r₀) ν) :=
          hdisj_neg.mono_left (Metric.ball_subset_ball (le_of_lt ht.2))
        have heq : Q' ∩ polarCapNeg x₀ r₀ (β * r₀) ν = Ωstar ∩ polarCapNeg x₀ r₀ (β * r₀) ν := by
          dsimp only [Q']; rw [union_inter_distrib_right, hdisj_t.inter_eq, union_empty]
        rw [heq]; exact hΩstar_obs.2.2.2
      have hmin := le_trans (hΩstar_min Q' hQ'_obs) hper_comp
      rw [hper_split, add_comm (perimeter Ωstar ((Metric.ball x₀ r₀ \ K) \ Metric.closedBall x t))] at hmin
      have hfin_out : perimeter Ωstar ((Metric.ball x₀ r₀ \ K) \ Metric.closedBall x t) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (perimeter_mono_open hΩstar_meas (hUK_open.sdiff isClosed_closedBall) Set.sdiff_subset) hΩstar_perUK_fin)
      have hper_le_shell : perimeter Ωstar (Metric.ball x t) ≤ ENNReal.ofReal (shell t) :=
        (ENNReal.add_le_add_iff_right hfin_out).mp hmin
      have hsum_vol : (volume (Ωstar ∩ Metric.ball x t)).toReal + (volume (Metric.ball x t \ Ωstar)).toReal = ω * t ^ N := by
        have h1 : Metric.ball x t = (Ωstar ∩ Metric.ball x t) ∪ (Metric.ball x t \ Ωstar) := by
          ext y; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
        have hdisj : Disjoint (Ωstar ∩ Metric.ball x t) (Metric.ball x t \ Ωstar) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
        have hmeas_add : volume (Metric.ball x t) = volume (Ωstar ∩ Metric.ball x t) + volume (Metric.ball x t \ Ωstar) := by
          conv_lhs => rw [h1]
          exact measure_union hdisj (measurableSet_ball.diff hΩstar_meas)
        have hf1 : volume (Ωstar ∩ Metric.ball x t) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
        have hf2 : volume (Metric.ball x t \ Ωstar) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)
        rw [← hvol_ball x t ht.1, hmeas_add, ENNReal.toReal_add hf1 hf2]
      have hmin_eq : min (volume (Ωstar ∩ Metric.ball x t)).toReal (volume (Metric.ball x t \ Ωstar)).toReal =
          (volume (Metric.ball x t \ Ωstar)).toReal := min_eq_right (by linarith)
      have hiso := hisop Ωstar x t ht.1 hΩstar_meas
      rw [hmin_eq] at hiso
      have hle_ofReal := le_trans hiso hper_le_shell
      rwa [ENNReal.ofReal_le_ofReal_iff (hshell_nn t)] at hle_ofReal
    have hbd := ode_mass_lower_bound hN hs hc_iso hω_pos hshell_nn hshell_int
      (fun t => (volume (Metric.ball x t \ Ωstar)).toReal) hshell_eq
      (fun t ht => (hboth_pos t ht.1 (le_trans ht.2 hsr)).2) hode_s
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (le_of_lt hs) N)) hbd
  -- Symmetric helper for Regime B (subtract competitor Ωstar \ B(x, t) valid for all t ∈ (0, s])
  have hode_sub : ∀ s : ℝ, 0 < s → s ≤ r →
      Disjoint (Metric.ball x s) (polarCapPos x₀ r₀ (β * r₀) ν) →
      c_mass * s ^ N ≤ (volume (Ωstar ∩ Metric.ball x s)).toReal := by
    intro s hs hsr hdisj_pos
    have hBs_UK : Metric.ball x s ⊆ Metric.ball x₀ r₀ \ K := (Metric.ball_subset_ball hsr).trans hBx
    obtain ⟨shell, hshell_nn, hshell_int, hshell_eq, hshell_ae⟩ :=
      ext.mag12_ball_coarea_diff Ωstar (Metric.ball x₀ r₀ \ K) x s hUK_open hΩstar_meas hΩstar_perUK_fin hs hBs_UK
    have hode_s : ∀ᵐ t ∂(volume.restrict (Ioo 0 s)),
        (volume (Ωstar ∩ Metric.ball x t)).toReal ≤ (1 / 2) * (ω * t ^ N) →
        c_iso * ((volume (Ωstar ∩ Metric.ball x t)).toReal) ^ (((N : ℝ) - 1) / (N : ℝ)) ≤ shell t := by
      filter_upwards [hshell_ae, ae_restrict_mem measurableSet_Ioo] with t ⟨hper_comp, hper_split⟩ ht hhalf
      let Q' := Ωstar \ Metric.ball x t
      have hQ'_obs : Q' ∈ ObstacleClass K x₀ r₀ ν := by
        refine ⟨hΩstar_meas.diff measurableSet_ball, Set.sdiff_subset.trans hΩstar_obs.2.1, ?_,
          measure_mono_null (show Q' ∩ polarCapNeg x₀ r₀ (β * r₀) ν ⊆ Ωstar ∩ polarCapNeg x₀ r₀ (β * r₀) ν from
            fun y hy => ⟨hy.1.1, hy.2⟩) hΩstar_obs.2.2.2⟩
        have hdisj_t : Disjoint (Metric.ball x t) (polarCapPos x₀ r₀ (β * r₀) ν) :=
          hdisj_pos.mono_left (Metric.ball_subset_ball (le_of_lt ht.2))
        have heq : polarCapPos x₀ r₀ (β * r₀) ν \ Q' = polarCapPos x₀ r₀ (β * r₀) ν \ Ωstar := by
          ext y; simp only [Q', Set.mem_sdiff]; constructor
          · rintro ⟨hyP, hnot⟩; exact ⟨hyP, fun hyΩ => hnot ⟨hyΩ, Set.disjoint_right.mp hdisj_t hyP⟩⟩
          · rintro ⟨hyP, hnot⟩; exact ⟨hyP, fun h => hnot h.1⟩
        rw [heq]; exact hΩstar_obs.2.2.1
      have hmin := le_trans (hΩstar_min Q' hQ'_obs) hper_comp
      rw [hper_split, add_comm (perimeter Ωstar ((Metric.ball x₀ r₀ \ K) \ Metric.closedBall x t))] at hmin
      have hfin_out : perimeter Ωstar ((Metric.ball x₀ r₀ \ K) \ Metric.closedBall x t) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (perimeter_mono_open hΩstar_meas (hUK_open.sdiff isClosed_closedBall) Set.sdiff_subset) hΩstar_perUK_fin)
      have hper_le_shell : perimeter Ωstar (Metric.ball x t) ≤ ENNReal.ofReal (shell t) :=
        (ENNReal.add_le_add_iff_right hfin_out).mp hmin
      have hsum_vol : (volume (Ωstar ∩ Metric.ball x t)).toReal + (volume (Metric.ball x t \ Ωstar)).toReal = ω * t ^ N := by
        have h1 : Metric.ball x t = (Ωstar ∩ Metric.ball x t) ∪ (Metric.ball x t \ Ωstar) := by
          ext y; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
        have hdisj : Disjoint (Ωstar ∩ Metric.ball x t) (Metric.ball x t \ Ωstar) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
        have hmeas_add : volume (Metric.ball x t) = volume (Ωstar ∩ Metric.ball x t) + volume (Metric.ball x t \ Ωstar) := by
          conv_lhs => rw [h1]; exact measure_union hdisj (measurableSet_ball.diff hΩstar_meas)
        have hf1 : volume (Ωstar ∩ Metric.ball x t) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
        have hf2 : volume (Metric.ball x t \ Ωstar) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)
        rw [← hvol_ball x t ht.1, hmeas_add, ENNReal.toReal_add hf1 hf2]
      have hmin_eq : min (volume (Ωstar ∩ Metric.ball x t)).toReal (volume (Metric.ball x t \ Ωstar)).toReal =
          (volume (Ωstar ∩ Metric.ball x t)).toReal := min_eq_left (by linarith)
      have hiso := hisop Ωstar x t ht.1 hΩstar_meas
      rw [hmin_eq] at hiso
      have hle_ofReal := le_trans hiso hper_le_shell
      rwa [ENNReal.ofReal_le_ofReal_iff (hshell_nn t)] at hle_ofReal
    have hbd := ode_mass_lower_bound hN hs hc_iso hω_pos hshell_nn hshell_int
      (fun t => (volume (Ωstar ∩ Metric.ball x t)).toReal) hshell_eq
      (fun t ht => (hboth_pos t ht.1 (le_trans ht.2 hsr)).1) hode_s
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (le_of_lt hs) N)) hbd
  -- Helper for Regime B at any s ∈ (0, r] with s < β * r₀: proves perimeter Ωstar B(x, r) ≥ c_base * (s/2)^{N-1}
  have hregimeB : ∀ s : ℝ, 0 < s → s ≤ r → s < β * r₀ →
      ENNReal.ofReal (c_base * (s / 2) ^ (N - 1)) ≤ perimeter Ωstar (Metric.ball x r) := by
    intro s hs hsr hs_lt
    have hBs_sub : Metric.ball x s ⊆ Metric.ball x₀ r₀ := (Metric.ball_subset_ball hsr).trans (hBx.trans Set.sdiff_subset)
    rcases le_or_gt 0 (inner ℝ (x - x₀) ν) with hd_nn | hd_neg
    · -- d ≥ 0: B(x, s) is disjoint from Dm
      have hdisj_neg : Disjoint (Metric.ball x s) (polarCapNeg x₀ r₀ (β * r₀) ν) := by
        rw [Set.disjoint_left]; intro y hyB hyDm
        have hy_lt : ‖y - x‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
        have hcs : |inner ℝ (y - x) ν| ≤ s := by
          calc |inner ℝ (y - x) ν| ≤ ‖y - x‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ ≤ s := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
        have hsplit : inner ℝ (y - x₀) ν = inner ℝ (y - x) ν + inner ℝ (x - x₀) ν := by
          rw [← inner_add_left]; congr 1; abel
        linarith [hyDm.2, (abs_le.mp hcs).1]
      by_cases hreach : 2 * (β * r₀ - inner ℝ (x - x₀) ν) ≤ s
      · -- B(x, s) reaches Dp: B(x + (3s/4)ν, s/4) ⊆ B(x, s) ∩ Dp gives |Ωstar ∩ B(x, s)| ≥ (1/4)^N ω s^N
        let Btop := Metric.ball (x + (3 * s / 4) • ν) (s / 4)
        have hBtop_sub : Btop ⊆ Metric.ball x s ∩ polarCapPos x₀ r₀ (β * r₀) ν := by
          intro y hy
          have hy_lt : ‖y - (x + (3 * s / 4) • ν)‖ < s / 4 := by simpa [Btop, Metric.mem_ball, dist_eq_norm] using hy
          have hy_s : y ∈ Metric.ball x s := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hre : y - x = (y - (x + (3 * s / 4) • ν)) + (3 * s / 4) • ν := by abel
            calc ‖y - x‖ ≤ ‖y - (x + (3 * s / 4) • ν)‖ + ‖(3 * s / 4) • ν‖ := by rw [hre]; exact norm_add_le _ _
              _ < s / 4 + 3 * s / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; linarith
              _ = s := by ring
          refine ⟨hy_s, hBs_sub hy_s, ?_⟩
          have hre : y - x₀ = (y - (x + (3 * s / 4) • ν)) + (3 * s / 4) • ν + (x - x₀) := by abel
          rw [hre, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
          have hcs : |inner ℝ (y - (x + (3 * s / 4) • ν)) ν| < s / 4 := by
            calc |inner ℝ (y - (x + (3 * s / 4) • ν)) ν| ≤ ‖y - (x + (3 * s / 4) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
              _ < s / 4 := by rw [hν_norm, mul_one]; exact hy_lt
          linarith [(abs_lt.mp hcs).1]
        have hvol_pos_s : c_mass * s ^ N ≤ (volume (Ωstar ∩ Metric.ball x s)).toReal := by
          have hnull : volume (Btop \ Ωstar) = 0 :=
            measure_mono_null (Set.sdiff_subset_sdiff_left (hBtop_sub.trans inter_subset_right)) hΩstar_obs.2.2.1
          have hvol_eq : volume (Btop ∩ Ωstar) = volume Btop := by
            have hu : Btop = (Btop ∩ Ωstar) ∪ (Btop \ Ωstar) := (Set.inter_union_sdiff Btop Ωstar).symm
            exact le_antisymm (measure_mono inter_subset_left) (by
              calc volume Btop = volume ((Btop ∩ Ωstar) ∪ (Btop \ Ωstar)) := by rw [← hu]
                _ ≤ volume (Btop ∩ Ωstar) + volume (Btop \ Ωstar) := measure_union_le _ _
                _ = volume (Btop ∩ Ωstar) := by rw [hnull, add_zero])
          have hle_vol : (volume Btop).toReal ≤ (volume (Ωstar ∩ Metric.ball x s)).toReal := by
            rw [← hvol_eq]
            exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
              (measure_mono fun y hy => ⟨hy.2, (hBtop_sub hy.1).1⟩)
          have hBtop_val : (volume Btop).toReal = (1 / 4 : ℝ) ^ N * ω * s ^ N := by
            rw [hvol_ball _ (s / 4) (by positivity), show s / 4 = (1 / 4) * s by ring, mul_pow]; ring
          have h18_le : (1 / 8 : ℝ) ^ N ≤ (1 / 4 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
          have hcm_le : c_mass ≤ (1 / 4 : ℝ) ^ N * ω :=
            le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h18_le (le_of_lt hω_pos))
          calc c_mass * s ^ N ≤ ((1 / 4 : ℝ) ^ N * ω) * s ^ N := mul_le_mul_of_nonneg_right hcm_le (pow_nonneg (le_of_lt hs) N)
            _ = (volume Btop).toReal := hBtop_val.symm
            _ ≤ (volume (Ωstar ∩ Metric.ball x s)).toReal := hle_vol
        have hvol_neg_s := hode_add s hs hsr hdisj_neg
        have h1 := hisop_ball s hs hsr hvol_pos_s hvol_neg_s
        exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (le_of_lt hc_base_pos))) h1
      · -- B(x, s/2) is disjoint from BOTH Dp and Dm!
        push Not at hreach
        have hdisj_pos : Disjoint (Metric.ball x (s / 2)) (polarCapPos x₀ r₀ (β * r₀) ν) := by
          rw [Set.disjoint_left]; intro y hyB hyDp
          have hy_lt : ‖y - x‖ < s / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
          have hcs : |inner ℝ (y - x) ν| ≤ s / 2 := by
            calc |inner ℝ (y - x) ν| ≤ ‖y - x‖ * ‖ν‖ := abs_real_inner_le_norm _ _
              _ ≤ s / 2 := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
          have hsplit : inner ℝ (y - x₀) ν = inner ℝ (y - x) ν + inner ℝ (x - x₀) ν := by
            rw [← inner_add_left]; congr 1; abel
          linarith [hyDp.2, (abs_le.mp hcs).2]
        have hdisj_neg2 : Disjoint (Metric.ball x (s / 2)) (polarCapNeg x₀ r₀ (β * r₀) ν) :=
          hdisj_neg.mono_left (Metric.ball_subset_ball (by linarith))
        exact hisop_ball (s / 2) (by positivity) (by linarith)
          (hode_sub (s / 2) (by positivity) (by linarith) hdisj_pos)
          (hode_add (s / 2) (by positivity) (by linarith) hdisj_neg2)
    · -- d < 0: completely symmetric (B(x, s) is disjoint from Dp)
      have hdisj_pos : Disjoint (Metric.ball x s) (polarCapPos x₀ r₀ (β * r₀) ν) := by
        rw [Set.disjoint_left]; intro y hyB hyDp
        have hy_lt : ‖y - x‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
        have hcs : |inner ℝ (y - x) ν| ≤ s := by
          calc |inner ℝ (y - x) ν| ≤ ‖y - x‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ ≤ s := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
        have hsplit : inner ℝ (y - x₀) ν = inner ℝ (y - x) ν + inner ℝ (x - x₀) ν := by
          rw [← inner_add_left]; congr 1; abel
        linarith [hyDp.2, (abs_le.mp hcs).2]
      by_cases hreach : 2 * (β * r₀ + inner ℝ (x - x₀) ν) ≤ s
      · let Bbot := Metric.ball (x - (3 * s / 4) • ν) (s / 4)
        have hBbot_sub : Bbot ⊆ Metric.ball x s ∩ polarCapNeg x₀ r₀ (β * r₀) ν := by
          intro y hy
          have hy_lt : ‖y - (x - (3 * s / 4) • ν)‖ < s / 4 := by simpa [Bbot, Metric.mem_ball, dist_eq_norm] using hy
          have hy_s : y ∈ Metric.ball x s := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hre : y - x = (y - (x - (3 * s / 4) • ν)) - (3 * s / 4) • ν := by abel
            calc ‖y - x‖ ≤ ‖y - (x - (3 * s / 4) • ν)‖ + ‖(3 * s / 4) • ν‖ := by rw [hre]; exact norm_sub_le _ _
              _ < s / 4 + 3 * s / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; linarith
              _ = s := by ring
          refine ⟨hy_s, hBs_sub hy_s, ?_⟩
          have hre : y - x₀ = (y - (x - (3 * s / 4) • ν)) - (3 * s / 4) • ν + (x - x₀) := by abel
          rw [hre, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
          have hcs : |inner ℝ (y - (x - (3 * s / 4) • ν)) ν| < s / 4 := by
            calc |inner ℝ (y - (x - (3 * s / 4) • ν)) ν| ≤ ‖y - (x - (3 * s / 4) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
              _ < s / 4 := by rw [hν_norm, mul_one]; exact hy_lt
          linarith [(abs_lt.mp hcs).2]
        have hvol_neg_s : c_mass * s ^ N ≤ (volume (Metric.ball x s \ Ωstar)).toReal := by
          have hnull : volume (Bbot ∩ Ωstar) = 0 :=
            measure_mono_null (show Bbot ∩ Ωstar ⊆ Ωstar ∩ polarCapNeg x₀ r₀ (β * r₀) ν from
              fun y hy => ⟨hy.2, (hBbot_sub hy.1).2⟩) hΩstar_obs.2.2.2
          have hvol_eq : volume (Bbot \ Ωstar) = volume Bbot := by
            have hu : Bbot = (Bbot \ Ωstar) ∪ (Bbot ∩ Ωstar) := (Set.sdiff_union_inter Bbot Ωstar).symm
            exact le_antisymm (measure_mono Set.sdiff_subset) (by
              calc volume Bbot = volume ((Bbot \ Ωstar) ∪ (Bbot ∩ Ωstar)) := by rw [← hu]
                _ ≤ volume (Bbot \ Ωstar) + volume (Bbot ∩ Ωstar) := measure_union_le _ _
                _ = volume (Bbot \ Ωstar) := by rw [hnull, add_zero])
          have hle_vol : (volume Bbot).toReal ≤ (volume (Metric.ball x s \ Ωstar)).toReal := by
            rw [← hvol_eq]
            exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top))
              (measure_mono fun y hy => ⟨(hBbot_sub hy.1).1, hy.2⟩)
          have hBbot_val : (volume Bbot).toReal = (1 / 4 : ℝ) ^ N * ω * s ^ N := by
            rw [hvol_ball _ (s / 4) (by positivity), show s / 4 = (1 / 4) * s by ring, mul_pow]; ring
          have h18_le : (1 / 8 : ℝ) ^ N ≤ (1 / 4 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
          have hcm_le : c_mass ≤ (1 / 4 : ℝ) ^ N * ω :=
            le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h18_le (le_of_lt hω_pos))
          calc c_mass * s ^ N ≤ ((1 / 4 : ℝ) ^ N * ω) * s ^ N := mul_le_mul_of_nonneg_right hcm_le (pow_nonneg (le_of_lt hs) N)
            _ = (volume Bbot).toReal := hBbot_val.symm
            _ ≤ (volume (Metric.ball x s \ Ωstar)).toReal := hle_vol
        have hvol_pos_s := hode_sub s hs hsr hdisj_pos
        have h1 := hisop_ball s hs hsr hvol_pos_s hvol_neg_s
        exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (le_of_lt hc_base_pos))) h1
      · push Not at hreach
        have hdisj_neg : Disjoint (Metric.ball x (s / 2)) (polarCapNeg x₀ r₀ (β * r₀) ν) := by
          rw [Set.disjoint_left]; intro y hyB hyDm
          have hy_lt : ‖y - x‖ < s / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
          have hcs : |inner ℝ (y - x) ν| ≤ s / 2 := by
            calc |inner ℝ (y - x) ν| ≤ ‖y - x‖ * ‖ν‖ := abs_real_inner_le_norm _ _
              _ ≤ s / 2 := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
          have hsplit : inner ℝ (y - x₀) ν = inner ℝ (y - x) ν + inner ℝ (x - x₀) ν := by
            rw [← inner_add_left]; congr 1; abel
          linarith [hyDm.2, (abs_le.mp hcs).1]
        have hdisj_pos2 : Disjoint (Metric.ball x (s / 2)) (polarCapPos x₀ r₀ (β * r₀) ν) :=
          hdisj_pos.mono_left (Metric.ball_subset_ball (by linarith))
        exact hisop_ball (s / 2) (by positivity) (by linarith)
          (hode_sub (s / 2) (by positivity) (by linarith) hdisj_pos2)
          (hode_add (s / 2) (by positivity) (by linarith) hdisj_neg)
  -- Exhaustive split into Regimes A, B, C
  by_cases hA : 4 * β * r₀ ≤ r
  · -- Regime A: r ≥ 4 β r₀ — two opposite balls B(x ± (3r/4)ν, r/8) lie in B(x, r) ∩ D^±!
    have hBr_sub : Metric.ball x r ⊆ Metric.ball x₀ r₀ := hBx.trans Set.sdiff_subset
    let Bpos := Metric.ball (x + (3 * r / 4) • ν) (r / 8)
    let Bneg := Metric.ball (x - (3 * r / 4) • ν) (r / 8)
    have hBpos_sub : Bpos ⊆ Metric.ball x r ∩ polarCapPos x₀ r₀ (β * r₀) ν := by
      intro y hy
      have hy_lt : ‖y - (x + (3 * r / 4) • ν)‖ < r / 8 := by simpa [Bpos, Metric.mem_ball, dist_eq_norm] using hy
      have hy_r : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : y - x = (y - (x + (3 * r / 4) • ν)) + (3 * r / 4) • ν := by abel
        calc ‖y - x‖ ≤ ‖y - (x + (3 * r / 4) • ν)‖ + ‖(3 * r / 4) • ν‖ := by rw [hre]; exact norm_add_le _ _
          _ < r / 8 + 3 * r / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; linarith
          _ < r := by linarith
      refine ⟨hy_r, hBr_sub hy_r, ?_⟩
      have hre : y - x₀ = (y - (x + (3 * r / 4) • ν)) + (3 * r / 4) • ν + (x - x₀) := by abel
      rw [hre, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
      have hcs : |inner ℝ (y - (x + (3 * r / 4) • ν)) ν| < r / 8 := by
        calc |inner ℝ (y - (x + (3 * r / 4) • ν)) ν| ≤ ‖y - (x + (3 * r / 4) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ < r / 8 := by rw [hν_norm, mul_one]; exact hy_lt
      linarith [(abs_lt.mp hcs).1, (abs_le.mp hx_slab).1]
    have hBneg_sub : Bneg ⊆ Metric.ball x r ∩ polarCapNeg x₀ r₀ (β * r₀) ν := by
      intro y hy
      have hy_lt : ‖y - (x - (3 * r / 4) • ν)‖ < r / 8 := by simpa [Bneg, Metric.mem_ball, dist_eq_norm] using hy
      have hy_r : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : y - x = (y - (x - (3 * r / 4) • ν)) - (3 * r / 4) • ν := by abel
        calc ‖y - x‖ ≤ ‖y - (x - (3 * r / 4) • ν)‖ + ‖(3 * r / 4) • ν‖ := by rw [hre]; exact norm_sub_le _ _
          _ < r / 8 + 3 * r / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; linarith
          _ < r := by linarith
      refine ⟨hy_r, hBr_sub hy_r, ?_⟩
      have hre : y - x₀ = (y - (x - (3 * r / 4) • ν)) - (3 * r / 4) • ν + (x - x₀) := by abel
      rw [hre, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
      have hcs : |inner ℝ (y - (x - (3 * r / 4) • ν)) ν| < r / 8 := by
        calc |inner ℝ (y - (x - (3 * r / 4) • ν)) ν| ≤ ‖y - (x - (3 * r / 4) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ < r / 8 := by rw [hν_norm, mul_one]; exact hy_lt
      linarith [(abs_lt.mp hcs).2, (abs_le.mp hx_slab).2]
    have hvol_pos : c_mass * r ^ N ≤ (volume (Ωstar ∩ Metric.ball x r)).toReal := by
      have hnull : volume (Bpos \ Ωstar) = 0 :=
        measure_mono_null (Set.sdiff_subset_sdiff_left (hBpos_sub.trans inter_subset_right)) hΩstar_obs.2.2.1
      have hvol_eq : volume (Bpos ∩ Ωstar) = volume Bpos := by
        have hu : Bpos = (Bpos ∩ Ωstar) ∪ (Bpos \ Ωstar) := (Set.inter_union_sdiff Bpos Ωstar).symm
        exact le_antisymm (measure_mono inter_subset_left) (by
          calc volume Bpos = volume ((Bpos ∩ Ωstar) ∪ (Bpos \ Ωstar)) := by rw [← hu]
            _ ≤ volume (Bpos ∩ Ωstar) + volume (Bpos \ Ωstar) := measure_union_le _ _
            _ = volume (Bpos ∩ Ωstar) := by rw [hnull, add_zero])
      have hle_vol : (volume Bpos).toReal ≤ (volume (Ωstar ∩ Metric.ball x r)).toReal := by
        rw [← hvol_eq]
        exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
          (measure_mono fun y hy => ⟨hy.2, (hBpos_sub hy.1).1⟩)
      have hval : (volume Bpos).toReal = (1 / 8 : ℝ) ^ N * ω * r ^ N := by
        rw [hvol_ball _ (r / 8) (by positivity), show r / 8 = (1 / 8) * r by ring, mul_pow]; ring
      have hcm_le : c_mass ≤ (1 / 8 : ℝ) ^ N * ω := min_le_left _ _
      calc c_mass * r ^ N ≤ ((1 / 8 : ℝ) ^ N * ω) * r ^ N := mul_le_mul_of_nonneg_right hcm_le (pow_nonneg (le_of_lt hr) N)
        _ = (volume Bpos).toReal := hval.symm
        _ ≤ (volume (Ωstar ∩ Metric.ball x r)).toReal := hle_vol
    have hvol_neg : c_mass * r ^ N ≤ (volume (Metric.ball x r \ Ωstar)).toReal := by
      have hnull : volume (Bneg ∩ Ωstar) = 0 :=
        measure_mono_null (show Bneg ∩ Ωstar ⊆ Ωstar ∩ polarCapNeg x₀ r₀ (β * r₀) ν from
          fun y hy => ⟨hy.2, (hBneg_sub hy.1).2⟩) hΩstar_obs.2.2.2
      have hvol_eq : volume (Bneg \ Ωstar) = volume Bneg := by
        have hu : Bneg = (Bneg \ Ωstar) ∪ (Bneg ∩ Ωstar) := (Set.sdiff_union_inter Bneg Ωstar).symm
        exact le_antisymm (measure_mono Set.sdiff_subset) (by
          calc volume Bneg = volume ((Bneg \ Ωstar) ∪ (Bneg ∩ Ωstar)) := by rw [← hu]
            _ ≤ volume (Bneg \ Ωstar) + volume (Bneg ∩ Ωstar) := measure_union_le _ _
            _ = volume (Bneg \ Ωstar) := by rw [hnull, add_zero])
      have hle_vol : (volume Bneg).toReal ≤ (volume (Metric.ball x r \ Ωstar)).toReal := by
        rw [← hvol_eq]
        exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top))
          (measure_mono fun y hy => ⟨(hBneg_sub hy.1).1, hy.2⟩)
      have hval : (volume Bneg).toReal = (1 / 8 : ℝ) ^ N * ω * r ^ N := by
        rw [hvol_ball _ (r / 8) (by positivity), show r / 8 = (1 / 8) * r by ring, mul_pow]; ring
      have hcm_le : c_mass ≤ (1 / 8 : ℝ) ^ N * ω := min_le_left _ _
      calc c_mass * r ^ N ≤ ((1 / 8 : ℝ) ^ N * ω) * r ^ N := mul_le_mul_of_nonneg_right hcm_le (pow_nonneg (le_of_lt hr) N)
        _ = (volume Bneg).toReal := hval.symm
        _ ≤ (volume (Metric.ball x r \ Ωstar)).toReal := hle_vol
    have h1 := hisop_ball r hr le_rfl hvol_pos hvol_neg
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    dsimp only [c_ext_N]
    have h18 : (1 / 8 : ℝ) ^ (N - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc c_base * (1 / 8 : ℝ) ^ (N - 1) * r ^ (N - 1)
        ≤ c_base * 1 * r ^ (N - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h18 (le_of_lt hc_base_pos)) (pow_nonneg (le_of_lt hr) _)
      _ = c_base * r ^ (N - 1) := by ring
  · push Not at hA
    by_cases hB : r < β * r₀
    · -- Regime B: 0 < r < β r₀
      have h1 := hregimeB r hr le_rfl hB
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      dsimp only [c_ext_N]
      have hle : (1 / 8 : ℝ) ^ (N - 1) * r ^ (N - 1) ≤ (r / 2) ^ (N - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
      nlinarith
    · -- Regime C: β r₀ ≤ r < 4 β r₀ — apply Regime B at s = r / 4 < β r₀!
      have hs_lt : r / 4 < β * r₀ := by linarith
      have h1 := hregimeB (r / 4) (by positivity) (by linarith) hs_lt
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      dsimp only [c_ext_N]
      have heq : (r / 4) / 2 = (1 / 8) * r := by ring
      rw [heq, mul_pow]; ring_nf; exact le_rfl

end Griffith325
end