module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Kernels.Lemma63_Bilat
public import Griffith325.Kernels.Lemma52_AffineNorm
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 6: Flatness, Separation, Scaling of `η_K`, and Jump Control in `ℝ^N`

This module formalizes:
- **Lemma 6.1 (`lem:reif-sep`)**: Reifenberg bilateral flatness implies topological separation
  on `B(x₀, r₀ / 40)` (via `[Rei60, DT12]` + intermediate value theorem on continuous paths).
- **Lemma 6.2 (`lem:sep-small`)**: Separation in smaller balls via dyadic iteration of
  `[LL23, Lemma 2.1]`.
- **Lemma 6.3 (`lem:bilat`)**: Unilateral flatness and excess hole area control bilateral flatness
  (building directly on `separating_meets_normal_segment` in `Lemma63_Bilat.lean`).
- **Lemma 6.5 (`lem:jump-stab`) & Proposition 6.6 (`prop:jump-scale`)**: Rigid-motion stability
  across scales with exponent `ϑ = 1 / (4 * (N - 1))` and jump scaling/shifting.
-/

/-- Helper: optimal unit normals exist for unilateral flatness `betaK` when `r₀ > 0`
(compactness of `S^{N-1}` + continuity of `ν ↦ betaKDir`). -/
theorem exists_optimal_normal_betaK {N : ℕ} (hN : 2 ≤ N)
    (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ K) :
    ∃ ν : Euc N, IsOptimalNormal K x₀ r₀ ν := by
  have hS_ne : (Metric.sphere (0 : Euc N) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    simp
  have hS_cpct : IsCompact (Metric.sphere (0 : Euc N) 1) := isCompact_sphere 0 1
  -- Show ν ↦ betaKDir K x₀ r₀ ν is 1-Lipschitz (hence continuous) on ℝ^N
  have hlip : Continuous (fun ν : Euc N => betaKDir K x₀ r₀ ν) := by
    rw [Metric.continuous_iff]
    intro ν ε hε
    refine ⟨ε, hε, fun ν' hν' => ?_⟩
    rw [Real.dist_eq]
    unfold betaKDir
    have hK_ne : (K ∩ Metric.ball x₀ r₀).Nonempty := ⟨x₀, hx₀, Metric.mem_ball_self hr₀⟩
    have hbdd : ∀ u : Euc N, BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)) := by
      intro u
      refine ⟨r₀ * ‖u‖, ?_⟩
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      calc |inner ℝ (y - x₀) u| ≤ ‖y - x₀‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ * ‖u‖ := mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg u)
    have hdiff_le : ∀ u v : Euc N,
        sSup ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)) -
        sSup ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)) ≤
          r₀ * ‖u - v‖ := by
      intro u v
      have h1 : sSup ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)) ≤
          sSup ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)) + r₀ * ‖u - v‖ := by
        refine csSup_le (hK_ne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
        have htri : |inner ℝ (y - x₀) u| ≤ |inner ℝ (y - x₀) v| + |inner ℝ (y - x₀) (u - v)| := by
          have : inner ℝ (y - x₀) u = inner ℝ (y - x₀) v + inner ℝ (y - x₀) (u - v) := by
            rw [inner_sub_right]; ring
          rw [this]; exact abs_add_le _ _
        have hcs : |inner ℝ (y - x₀) (u - v)| ≤ r₀ * ‖u - v‖ := by
          calc |inner ℝ (y - x₀) (u - v)| ≤ ‖y - x₀‖ * ‖u - v‖ := abs_real_inner_le_norm _ _
            _ ≤ r₀ * ‖u - v‖ := mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg _)
        have hle_sup : |inner ℝ (y - x₀) v| ≤
            sSup ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)) :=
          le_csSup (hbdd v) ⟨y, hy, rfl⟩
        linarith
      linarith
    have h1 := hdiff_le ν' ν
    have h2 := hdiff_le ν ν'
    have hdist : ‖ν' - ν‖ < ε := by simpa [dist_eq_norm] using hν'
    have hdist' : ‖ν - ν'‖ < ε := by rw [norm_sub_rev]; exact hdist
    have habs : |r₀⁻¹ * sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν'|) '' (K ∩ Metric.ball x₀ r₀)) -
        r₀⁻¹ * sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀))| ≤ ‖ν' - ν‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr₀), inv_mul_le_iff₀ hr₀, abs_le]
      rw [norm_sub_rev] at h2
      constructor <;> linarith
    exact lt_of_le_of_lt habs hdist
  obtain ⟨ν, hν_mem, hν_min⟩ := hS_cpct.exists_isMinOn hS_ne hlip.continuousOn
  refine ⟨ν, hν_mem, ?_⟩
  unfold betaK
  exact le_antisymm
    (le_csInf (hS_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hν_min hu))
    (csInf_le ⟨0, by
      rintro _ ⟨u, _, rfl⟩
      unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
      exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
        (le_csSup ⟨r₀ * ‖u‖, by
          rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg u))⟩
          ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)⟩
      ⟨ν, hν_mem, rfl⟩)

/-- **Lemma 6.2 (`lem:sep-small`)**: Separation in smaller balls via dyadic iteration of
`[LL23, Lemma 2.1]`. -/
theorem lemma_6_2_sep_small {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {E : Set (Euc N)} {x₀ x : Euc N} {r₀ r₀x r : ℝ}
    (hr₀ : 0 < r₀) (hE_cl : IsRelClosedIn E (Metric.ball x₀ r₀))
    (hx₀ : x₀ ∈ E) (hsep : Separates E x₀ r₀)
    (hβ0 : betaK E x₀ r₀ ≤ 1 / 100)
    (hx_mem : x ∈ E ∩ Metric.ball x₀ (9 * r₀ / 10))
    (hr₀x_ge : r₀ / 10 ≤ r₀x) (hr₀x_sub : Metric.ball x r₀x ⊆ Metric.ball x₀ r₀)
    (hr_pos : 0 < r) (hr_le : r ≤ r₀x)
    (hβ_chain : ∀ t : ℝ, r ≤ t → t ≤ r₀x → betaK E x t ≤ 1 / 8) :
    Separates E x r := by
  have hr₀x_pos : 0 < r₀x := by linarith
  -- Step 1: E separates B(x, r₀x) by [LL23 Lem 2.1] with γ = r₀x / r₀ ≥ 1/10
  have hsep0 : Separates E x r₀x := by
    have hγ_pos : 0 < r₀x / r₀ := div_pos hr₀x_pos hr₀
    have hγ_eq : (r₀x / r₀) * r₀ = r₀x := div_mul_cancel₀ r₀x (ne_of_gt hr₀)
    have hβ_le : betaK E x₀ r₀ ≤ (r₀x / r₀) / 4 := by
      have h1 : (1 / 10 : ℝ) ≤ r₀x / r₀ := (le_div_iff₀ hr₀).mpr (by linarith)
      linarith
    have hx_ball : x ∈ E ∩ Metric.ball x₀ r₀ :=
      ⟨hx_mem.1, Metric.ball_subset_ball (by linarith) hx_mem.2⟩
    have h := ext.ll23_lemma_2_1 E x₀ x r₀ (r₀x / r₀) hr₀ hγ_pos hE_cl hx₀ hx_ball
      (by rwa [hγ_eq]) hsep hβ_le
    rwa [hγ_eq] at h
  -- Helper: IsRelClosedIn E (Metric.ball x t) whenever Metric.ball x t ⊆ Metric.ball x₀ r₀
  have hcl_sub : ∀ t : ℝ, Metric.ball x t ⊆ Metric.ball x₀ r₀ →
      IsRelClosedIn (E ∩ Metric.ball x t) (Metric.ball x t) := by
    intro t ht
    obtain ⟨_, F, hF_cl, hEF⟩ := hE_cl
    refine ⟨inter_subset_right, F, hF_cl, ?_⟩
    rw [hEF, inter_assoc, inter_eq_right.mpr ht]
  -- Wait: Separates E x t uses E directly (not E ∩ ball), and E ⊆ ball x₀ r₀ may not be ⊆ ball x t!
  -- Notice `IsRelClosedIn` requires `E ⊆ U`, whereas in `ll23_lemma_2_1` the set is `E ∩ B(x, t)`!
  -- Let's check: does `Separates E x t` equal `Separates (E ∩ B(x, t)) x t`?
  -- YES! Because `betaKDir`, `betaK`, and `Metric.ball x t \ E` ONLY inspect `E ∩ Metric.ball x t`!
  have hsep_inter : ∀ (S : Set (Euc N)) (t : ℝ),
      Separates S x t ↔ Separates (S ∩ Metric.ball x t) x t := by
    intro S t
    have hdir : ∀ ν : Euc N, betaKDir (S ∩ Metric.ball x t) x t ν = betaKDir S x t ν := fun ν => by
      unfold betaKDir; rw [inter_assoc, inter_self]
    have hbeta : betaK (S ∩ Metric.ball x t) x t = betaK S x t := by
      unfold betaK; congr 1; ext v; simp only [mem_image]; constructor <;>
        (rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, by rw [hdir]⟩)
    have hsdiff : Metric.ball x t \ (S ∩ Metric.ball x t) = Metric.ball x t \ S := by
      ext y; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    unfold Separates SeparatesWith IsOptimalNormal
    constructor <;> (rintro ⟨ν, ⟨h1, h2⟩, h3, h4⟩; refine ⟨ν, ⟨h1, ?_⟩, ?_, ?_⟩)
    · rw [hdir, hbeta]; exact h2
    · rw [hbeta]; exact h3
    · rw [hbeta, hsdiff]; exact h4
    · rw [← hdir, ← hbeta]; exact h2
    · rw [← hbeta]; exact h3
    · rw [← hbeta, ← hsdiff]; exact h4
  -- Step 2: Dyadic induction on k : ℕ for t_k = (1/2)^k * r₀x ≥ r
  have hdyadic : ∀ k : ℕ, r ≤ (1 / 2 : ℝ) ^ k * r₀x → Separates E x ((1 / 2 : ℝ) ^ k * r₀x) := by
    intro k
    induction k with
    | zero => intro _; simpa using hsep0
    | succ k ih =>
      intro hk
      have htk_ge : r ≤ (1 / 2 : ℝ) ^ k * r₀x := by
        have hpos : 0 < (1 / 2 : ℝ) ^ k * r₀x := by positivity
        have : (1 / 2 : ℝ) ^ (k + 1) * r₀x = (1 / 2) * ((1 / 2 : ℝ) ^ k * r₀x) := by ring
        linarith
      have hsepk : Separates E x ((1 / 2 : ℝ) ^ k * r₀x) := ih htk_ge
      set tk := (1 / 2 : ℝ) ^ k * r₀x
      have htk_pos : 0 < tk := by positivity
      have htk_le : tk ≤ r₀x := by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hball_tk : Metric.ball x tk ⊆ Metric.ball x₀ r₀ :=
        (Metric.ball_subset_ball htk_le).trans hr₀x_sub
      have hβk : betaK (E ∩ Metric.ball x tk) x tk ≤ (1 / 2 : ℝ) / 4 := by
        have hdir : ∀ ν : Euc N, betaKDir (E ∩ Metric.ball x tk) x tk ν = betaKDir E x tk ν := fun ν => by
          unfold betaKDir; rw [inter_assoc, inter_self]
        have hbeta : betaK (E ∩ Metric.ball x tk) x tk = betaK E x tk := by
          unfold betaK; congr 1; ext v; simp only [mem_image]; constructor <;>
            (rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, by rw [hdir]⟩)
        rw [hbeta]
        linarith [hβ_chain tk htk_ge htk_le]
      have hstep := ext.ll23_lemma_2_1 (E ∩ Metric.ball x tk) x x tk (1 / 2)
        htk_pos (by norm_num) (hcl_sub tk hball_tk)
        ⟨hx_mem.1, Metric.mem_ball_self htk_pos⟩
        ⟨⟨hx_mem.1, Metric.mem_ball_self htk_pos⟩, Metric.mem_ball_self htk_pos⟩
        (Metric.ball_subset_ball (by linarith))
        ((hsep_inter E tk).mp hsepk) hβk
      have hnext_eq : (1 / 2 : ℝ) * tk = (1 / 2 : ℝ) ^ (k + 1) * r₀x := by dsimp only [tk]; ring
      rw [hnext_eq] at hstep
      have hsub_next : Metric.ball x ((1 / 2 : ℝ) ^ (k + 1) * r₀x) ⊆ Metric.ball x tk :=
        Metric.ball_subset_ball (by rw [← hnext_eq]; linarith)
      have hstep' := (hsep_inter (E ∩ Metric.ball x tk) ((1 / 2 : ℝ) ^ (k + 1) * r₀x)).mp hstep
      rw [inter_assoc, inter_eq_right.mpr hsub_next] at hstep'
      exact (hsep_inter E ((1 / 2 : ℝ) ^ (k + 1) * r₀x)).mpr hstep'
  -- Step 3: Pick k : ℕ with (1/2)^(k+1) * r₀x < r ≤ (1/2)^k * r₀x and finish with γ = r / t_k ∈ (1/2, 1]
  have hexk : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * r₀x < r ∧ r ≤ (1 / 2 : ℝ) ^ k * r₀x := by
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < r / r₀x := by
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (r / r₀x) (div_pos hr_pos hr₀x_pos)
      refine ⟨M, ?_⟩
      have hd := hM M (le_refl M)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
      exact hd
    let n₀ := Nat.find hev
    have hn₀_lt : (1 / 2 : ℝ) ^ n₀ < r / r₀x := Nat.find_spec hev
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have : n₀ = 0 := by omega
      rw [this, pow_zero] at hn₀_lt
      have : r / r₀x ≤ 1 := (div_le_one hr₀x_pos).mpr hr_le
      linarith
    refine ⟨n₀ - 1, ?_, ?_⟩
    · have : n₀ - 1 + 1 = n₀ := by omega
      rw [this]; exact (lt_div_iff₀ hr₀x_pos).mp hn₀_lt
    · have hnot := Nat.find_min hev (show n₀ - 1 < n₀ by omega)
      push Not at hnot
      exact (div_le_iff₀ hr₀x_pos).mp hnot
  obtain ⟨k, hk_lt, hk_le⟩ := hexk
  set tk := (1 / 2 : ℝ) ^ k * r₀x
  have htk_pos : 0 < tk := by positivity
  have htk_le : tk ≤ r₀x := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hball_tk : Metric.ball x tk ⊆ Metric.ball x₀ r₀ :=
    (Metric.ball_subset_ball htk_le).trans hr₀x_sub
  have hγ_gt : (1 / 2 : ℝ) < r / tk := by
    rw [lt_div_iff₀ htk_pos]
    have : (1 / 2 : ℝ) * tk = (1 / 2 : ℝ) ^ (k + 1) * r₀x := by dsimp only [tk]; ring
    linarith
  have hβk : betaK (E ∩ Metric.ball x tk) x tk ≤ (r / tk) / 4 := by
    have hdir : ∀ ν : Euc N, betaKDir (E ∩ Metric.ball x tk) x tk ν = betaKDir E x tk ν := fun ν => by
      unfold betaKDir; rw [inter_assoc, inter_self]
    have hbeta : betaK (E ∩ Metric.ball x tk) x tk = betaK E x tk := by
      unfold betaK; congr 1; ext v; simp only [mem_image]; constructor <;>
        (rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, by rw [hdir]⟩)
    rw [hbeta]
    linarith [hβ_chain tk hk_le htk_le, hγ_gt]
  have hfinal := ext.ll23_lemma_2_1 (E ∩ Metric.ball x tk) x x tk (r / tk)
    htk_pos (div_pos hr_pos htk_pos) (hcl_sub tk hball_tk)
    ⟨hx_mem.1, Metric.mem_ball_self htk_pos⟩
    ⟨⟨hx_mem.1, Metric.mem_ball_self htk_pos⟩, Metric.mem_ball_self htk_pos⟩
    (Metric.ball_subset_ball (by rw [div_mul_cancel₀ r (ne_of_gt htk_pos)]; exact hk_le))
    ((hsep_inter E tk).mp (hdyadic k hk_le)) hβk
  rw [div_mul_cancel₀ r (ne_of_gt htk_pos)] at hfinal
  have hfinal' := (hsep_inter (E ∩ Metric.ball x tk) r).mp hfinal
  rw [inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball hk_le)] at hfinal'
  exact (hsep_inter E r).mpr hfinal'

/-- **Lemma 6.1 (`lem:reif-sep`)**: Reifenberg bilateral flatness at all points and scales up to
`r₀/2` implies topological separation on `B(x₀, r₀ / 40)`. -/
theorem lemma_6_1_reif_sep {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ eps_Reif : ℝ, 0 < eps_Reif ∧ eps_Reif < 1 / 100 ∧
      ∀ (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ),
        0 < r₀ → IsRelClosedIn K (Metric.ball x₀ r₀) → x₀ ∈ K →
        (∀ x ∈ K ∩ Metric.ball x₀ (r₀ / 2), ∀ r : ℝ, 0 < r → r ≤ r₀ / 2 →
          betaBil K x r ≤ eps_Reif) →
        (∃ ν_P ∈ Metric.sphere (0 : Euc N) 1,
          betaBilDir K x₀ (r₀ / 2) ν_P = betaBil K x₀ (r₀ / 2)) →
        Separates K x₀ (r₀ / 40) := by
  obtain ⟨eps_R, heps_pos, heps_lt, hreif⟩ := ext.reif_param
  refine ⟨eps_R, heps_pos, by linarith, fun K x₀ r₀ hr₀ hK_cl hx₀ hbil ⟨ν_P, hνP_mem, hνP_opt⟩ => ?_⟩
  have hνP_norm : ‖ν_P‖ = 1 := by simpa [Metric.mem_sphere] using hνP_mem
  obtain ⟨Φ, hΦ_disp, hΦ_eq⟩ := hreif K x₀ r₀ hr₀ hK_cl hx₀ hbil ν_P hνP_mem hνP_opt
  -- Obtain optimal normal ν' for betaK K x₀ (r₀/40), oriented with ⟪ν_P, ν'⟫ ≥ 0
  obtain ⟨ν0, hν0_opt⟩ := exists_optimal_normal_betaK hN K x₀ (r₀ / 40) (by positivity) hx₀
  let ν' : Euc N := if 0 ≤ inner ℝ ν_P ν0 then ν0 else -ν0
  have hν'_dot : 0 ≤ inner ℝ ν_P ν' := by
    dsimp only [ν']
    split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  have hν'_opt : IsOptimalNormal K x₀ (r₀ / 40) ν' := by
    dsimp only [ν']
    split_ifs
    · exact hν0_opt
    · refine ⟨by simpa [Metric.mem_sphere] using hν0_opt.1, ?_⟩
      have hdir : betaKDir K x₀ (r₀ / 40) (-ν0) = betaKDir K x₀ (r₀ / 40) ν0 := by
        unfold betaKDir
        congr 1; congr 1; ext y; simp only [inner_neg_right, abs_neg]
      rw [hdir]; exact hν0_opt.2
  have hν'_norm : ‖ν'‖ = 1 := by simpa [Metric.mem_sphere] using hν'_opt.1
  -- Show betaK K x₀ (r₀/40) ≤ eps_R ≤ 1/1000
  have hβ_le : betaK K x₀ (r₀ / 40) ≤ eps_R := by
    have h40 : betaBil K x₀ (r₀ / 40) ≤ eps_R :=
      hbil x₀ ⟨hx₀, Metric.mem_ball_self (by positivity)⟩ (r₀ / 40) (by positivity) (by linarith)
    have hle_bil : betaK K x₀ (r₀ / 40) ≤ betaBil K x₀ (r₀ / 40) := by
      unfold betaK betaBil
      refine le_csInf ?_ ?_
      · refine ⟨betaBilDir K x₀ (r₀ / 40) ν_P, ν_P, hνP_mem, rfl⟩
      · rintro _ ⟨ν, hν, rfl⟩
        have hK_ne : (K ∩ Metric.ball x₀ (r₀ / 40)).Nonempty := ⟨x₀, hx₀, Metric.mem_ball_self (by positivity)⟩
        have hbdd : BddBelow ((fun u : Euc N => betaKDir K x₀ (r₀ / 40) u) '' Metric.sphere 0 1) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨u, _, rfl⟩
          unfold betaKDir
          refine mul_nonneg (by positivity) ?_
          exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
            (le_csSup ⟨(r₀ / 40) * ‖u‖, by
              rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
              have hy_lt : ‖y - x₀‖ < r₀ / 40 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
              exact le_trans (abs_real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg u))⟩
              ⟨x₀, ⟨hx₀, Metric.mem_ball_self (by positivity)⟩, rfl⟩)
        refine le_trans (csInf_le hbdd ⟨ν, hν, rfl⟩) ?_
        unfold betaKDir betaBilDir
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    linarith
  -- Step 2: Bound ‖ν_P - ν'‖ < 1/10 by testing along the orthogonal projection of ν' onto ν_P^⊥
  have hnorm_diff : ‖ν_P - ν'‖ ≤ 1 / 10 := by
    -- Let u_perp := ν' - ⟪ν', ν_P⟫ • ν_P ⊥ ν_P
    let u_perp : Euc N := ν' - (inner ℝ ν' ν_P) • ν_P
    have hu_orth : inner ℝ u_perp ν_P = 0 := by
      simp only [u_perp, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hνP_norm, conj_trivial]
      ring
    have hu_norm_sq : ‖u_perp‖ ^ 2 = 1 - (inner ℝ ν_P ν') ^ 2 := by
      have hcomm : inner ℝ ν' ν_P = inner ℝ ν_P ν' := real_inner_comm _ _
      simp only [u_perp, norm_sub_sq_real, hν'_norm, norm_smul, Real.norm_eq_abs, hνP_norm,
        inner_smul_right, hcomm]
      have hsq : |inner ℝ ν_P ν'| ^ 2 = (inner ℝ ν_P ν') ^ 2 := sq_abs _
      nlinarith [hsq]
    have hdiff_sq : ‖ν_P - ν'‖ ^ 2 ≤ 2 * ‖u_perp‖ ^ 2 := by
      have h1 : ‖ν_P - ν'‖ ^ 2 = 2 - 2 * inner ℝ ν_P ν' := by
        rw [norm_sub_sq_real, hνP_norm, hν'_norm]; ring
      have h2 : inner ℝ ν_P ν' ≤ 1 := by
        have := abs_real_inner_le_norm ν_P ν'
        rw [hνP_norm, hν'_norm, mul_one] at this
        exact le_trans (le_abs_self _) this
      nlinarith [hu_norm_sq, hν'_dot]
    -- If u_perp = 0, then ‖ν_P - ν'‖ = 0 ≤ 1/10!
    by_cases hu0 : u_perp = 0
    · rw [hu0, norm_zero, zero_pow two_ne_zero, mul_zero] at hdiff_sq
      have : ‖ν_P - ν'‖ = 0 := by nlinarith [norm_nonneg (ν_P - ν')]
      rw [this]; norm_num
    · have hu_pos : 0 < ‖u_perp‖ := norm_pos_iff.mpr hu0
      let v : Euc N := ‖u_perp‖⁻¹ • u_perp
      have hv_norm : ‖v‖ = 1 := by
        simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos]
        exact inv_mul_cancel₀ (ne_of_gt hu_pos)
      have hv_orth : inner ℝ v ν_P = 0 := by
        simp only [v, inner_smul_left, hu_orth, mul_zero]
      have hv_dot_ν' : inner ℝ v ν' = ‖u_perp‖ := by
        have hcomm : inner ℝ ν' ν_P = inner ℝ ν_P ν' := real_inner_comm _ _
        simp only [v, u_perp, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hν'_norm,
          conj_trivial]
        rw [real_inner_comm ν_P ν']
        have h1 : 1 ^ 2 - inner ℝ ν_P ν' * inner ℝ ν_P ν' = ‖u_perp‖ ^ 2 := by
          dsimp only [u_perp] at hu_norm_sq; linarith [hu_norm_sq]
        have h2 : ‖ν' - inner ℝ ν_P ν' • ν_P‖ = ‖u_perp‖ := by
          dsimp only [u_perp]; rw [hcomm]
        rw [h1, h2]
        field_simp [ne_of_gt hu_pos]
      -- Put w := x₀ + (r₀ / 50) • v ∈ hyperplane x₀ ν_P ∩ B(x₀, r₀ / 2)
      let w : Euc N := x₀ + (r₀ / 50) • v
      have hw_P : w ∈ hyperplane x₀ ν_P := by
        simp only [hyperplane, mem_ofPred_eq, w, add_sub_cancel_left, inner_smul_left, hv_orth, mul_zero]
      have hw_ball : w ∈ Metric.ball x₀ (r₀ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r₀ / 50), hv_norm, mul_one]
        linarith
      -- From betaBilDir K x₀ (r₀/2) ν_P ≤ eps_R, we get infDist w K ≤ (r₀/2) * eps_R
      have hinf_le : Metric.infDist w K ≤ (r₀ / 2) * eps_R := by
        have hbil_half : betaBilDir K x₀ (r₀ / 2) ν_P ≤ eps_R := by
          rw [hνP_opt]
          exact hbil x₀ ⟨hx₀, Metric.mem_ball_self (by positivity)⟩ (r₀ / 2) (by positivity) (le_refl _)
        unfold betaBilDir at hbil_half
        have hmax_le : max
            (sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν_P|) '' (K ∩ Metric.ball x₀ (r₀ / 2))))
            (sSup ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ ν_P ∩ Metric.ball x₀ (r₀ / 2)))) ≤
            (r₀ / 2) * eps_R := by
          have := mul_le_mul_of_nonneg_left hbil_half (by positivity : 0 ≤ r₀ / 2)
          rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
        have hbdd_inf : BddAbove ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ ν_P ∩ Metric.ball x₀ (r₀ / 2))) := by
          refine ⟨r₀ / 2, ?_⟩
          rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          have hy_lt : dist y x₀ < r₀ / 2 := by simpa [Metric.mem_ball] using hy
          exact le_trans (Metric.infDist_le_dist_of_mem hx₀) (le_of_lt hy_lt)
        exact le_trans (le_csSup hbdd_inf ⟨w, ⟨hw_P, hw_ball⟩, rfl⟩) (le_trans (le_max_right _ _) hmax_le)
      -- Pick z ∈ K with ‖z - w‖ < (r₀ / 2) * eps_R + (r₀ / 1000) * eps_R < (3 / 5) * r₀ * eps_R
      have hdist_lt : Metric.infDist w K < (3 / 5) * r₀ * eps_R := by linarith [mul_pos hr₀ heps_pos]
      obtain ⟨z, hzK, hzw⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).mp hdist_lt
      have hz_ball : z ∈ Metric.ball x₀ (r₀ / 40) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖z - x₀‖ ≤ ‖z - w‖ + ‖w - x₀‖ := by
          have : z - x₀ = (z - w) + (w - x₀) := by abel
          rw [this]; exact norm_add_le _ _
        have hzw' : ‖z - w‖ < (3 / 5) * r₀ * eps_R := by simpa [dist_eq_norm, norm_sub_rev] using hzw
        have hwx : ‖w - x₀‖ = r₀ / 50 := by
          simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r₀ / 50), hv_norm, mul_one]
        nlinarith [hr₀, heps_lt]
      -- Bound |⟪z - x₀, ν'⟫| ≤ (r₀ / 40) * eps_R
      have hz_slab : |inner ℝ (z - x₀) ν'| ≤ (r₀ / 40) * eps_R := by
        have hdir_le : betaKDir K x₀ (r₀ / 40) ν' ≤ eps_R := by rw [hν'_opt.2]; exact hβ_le
        unfold betaKDir at hdir_le
        have hsup_le : sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν'|) '' (K ∩ Metric.ball x₀ (r₀ / 40))) ≤
            (r₀ / 40) * eps_R := by
          have := mul_le_mul_of_nonneg_left hdir_le (by positivity : 0 ≤ r₀ / 40)
          rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) ν'|) '' (K ∩ Metric.ball x₀ (r₀ / 40))) := by
          refine ⟨r₀ / 40, ?_⟩
          rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          have hy_lt : ‖y - x₀‖ < r₀ / 40 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          calc |inner ℝ (y - x₀) ν'| ≤ ‖y - x₀‖ * ‖ν'‖ := abs_real_inner_le_norm _ _
            _ ≤ r₀ / 40 := by rw [hν'_norm, mul_one]; exact le_of_lt hy_lt
        exact le_trans (le_csSup hbdd ⟨z, ⟨hzK, hz_ball⟩, rfl⟩) hsup_le
      -- Combine: (r₀ / 50) * ‖u_perp‖ = |⟪w - x₀, ν'⟫| ≤ |⟪w - z, ν'⟫| + |⟪z - x₀, ν'⟫| ≤ (3/5 + 1/40) r₀ eps_R
      have hw_dot : inner ℝ (w - x₀) ν' = (r₀ / 50) * ‖u_perp‖ := by
        simp only [w, add_sub_cancel_left, inner_smul_left, hv_dot_ν', conj_trivial]
      have htri_in : |inner ℝ (w - x₀) ν'| ≤ ‖w - z‖ + |inner ℝ (z - x₀) ν'| := by
        have hsplit : inner ℝ (w - x₀) ν' = inner ℝ (w - z) ν' + inner ℝ (z - x₀) ν' := by
          rw [← inner_add_left]; congr 1; abel
        rw [hsplit]
        have hcs : |inner ℝ (w - z) ν'| ≤ ‖w - z‖ := by
          simpa [hν'_norm] using abs_real_inner_le_norm (w - z) ν'
        linarith [abs_add_le (inner ℝ (w - z) ν') (inner ℝ (z - x₀) ν')]
      have hzw_norm : ‖w - z‖ < (3 / 5) * r₀ * eps_R := by simpa [dist_eq_norm] using hzw
      have hu_bound : ‖u_perp‖ ≤ 35 * eps_R := by
        have h1 : (r₀ / 50) * ‖u_perp‖ ≤ (3 / 5) * r₀ * eps_R + (r₀ / 40) * eps_R := by
          rw [hw_dot, abs_of_pos (mul_pos (by positivity) hu_pos)] at htri_in
          linarith
        nlinarith [hr₀, heps_pos]
      have hu_lt : ‖u_perp‖ ≤ 35 / 1000 := by linarith [heps_lt]
      have hsq_le : ‖ν_P - ν'‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        nlinarith [hdiff_sq, hu_lt, norm_nonneg u_perp]
      nlinarith [norm_nonneg (ν_P - ν')]
  -- Step 3: Show SeparatesWith K x₀ (r₀ / 40) ν' using IVT on t ↦ ⟪Φ.symm (γ t) - x₀, ν_P⟫!
  refine ⟨ν', hν'_opt, by linarith [hβ_le, heps_lt], fun p hp q hq => ?_⟩
  -- For any y ∈ B(x₀, r₀/40), ‖Φ.symm y - y‖ ≤ r₀ / 1000 (since Φ(Φ.symm y) = y)
  have hΦinv_disp : ∀ y : Euc N, ‖Φ.symm y - y‖ ≤ r₀ / 1000 := fun y => by
    have h := hΦ_disp (Φ.symm y)
    rw [Homeomorph.apply_symm_apply, norm_sub_rev] at h
    exact h
  -- On polarCapPos (Wait: use a point p ∈ polarCapPos): since we only know ⟪p - x₀, ν'⟫ > β * (r₀/40),
  -- wait: p could have ⟪p - x₀, ν'⟫ very small if β ≈ 0!
  -- OH! Polar cap is CONVEX, so any p ∈ polarCapPos is JoinedIn (B(x₀, r₀/40) \ K) to the pole
  -- p₀ := x₀ + (r₀ / 60) • ν' (which has ⟪p₀ - x₀, ν'⟫ = r₀ / 60 > r₀ / 80)!
  -- And q ∈ polarCapNeg is JoinedIn (B(x₀, r₀/40) \ K) to q₀ := x₀ - (r₀ / 60) • ν'!
  let p₀ : Euc N := x₀ + (r₀ / 60) • ν'
  let q₀ : Euc N := x₀ - (r₀ / 60) • ν'
  have hcap_sub_compl_pos : polarCapPos x₀ (r₀ / 40) (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ν' ⊆
      Metric.ball x₀ (r₀ / 40) \ K := by
    intro y hy
    refine ⟨hy.1, fun hyK => ?_⟩
    have hdir_eq := hν'_opt.2
    unfold betaKDir at hdir_eq
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν'|) '' (K ∩ Metric.ball x₀ (r₀ / 40))) := by
      refine ⟨r₀ / 40, ?_⟩
      rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      have hz_lt : ‖z - x₀‖ < r₀ / 40 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc |inner ℝ (z - x₀) ν'| ≤ ‖z - x₀‖ * ‖ν'‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ / 40 := by rw [hν'_norm, mul_one]; exact le_of_lt hz_lt
    have hle : |inner ℝ (y - x₀) ν'| ≤ betaK K x₀ (r₀ / 40) * (r₀ / 40) := by
      have h1 := le_csSup hbdd ⟨y, ⟨hyK, hy.1⟩, rfl⟩
      have h2 : (r₀ / 40) * betaK K x₀ (r₀ / 40) =
          sSup ((fun z : Euc N => |inner ℝ (z - x₀) ν'|) '' (K ∩ Metric.ball x₀ (r₀ / 40))) := by
        rw [← hdir_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
    have := le_trans (le_abs_self (inner ℝ (y - x₀) ν')) hle
    linarith [hy.2]
  have hcap_sub_compl_neg : polarCapNeg x₀ (r₀ / 40) (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ν' ⊆
      Metric.ball x₀ (r₀ / 40) \ K := by
    intro y hy
    refine ⟨hy.1, fun hyK => ?_⟩
    have hdir_eq := hν'_opt.2
    unfold betaKDir at hdir_eq
    have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν'|) '' (K ∩ Metric.ball x₀ (r₀ / 40))) := by
      refine ⟨r₀ / 40, ?_⟩
      rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
      have hz_lt : ‖z - x₀‖ < r₀ / 40 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc |inner ℝ (z - x₀) ν'| ≤ ‖z - x₀‖ * ‖ν'‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ / 40 := by rw [hν'_norm, mul_one]; exact le_of_lt hz_lt
    have hle : |inner ℝ (y - x₀) ν'| ≤ betaK K x₀ (r₀ / 40) * (r₀ / 40) := by
      have h1 := le_csSup hbdd ⟨y, ⟨hyK, hy.1⟩, rfl⟩
      have h2 : (r₀ / 40) * betaK K x₀ (r₀ / 40) =
          sSup ((fun z : Euc N => |inner ℝ (z - x₀) ν'|) '' (K ∩ Metric.ball x₀ (r₀ / 40))) := by
        rw [← hdir_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
    have := le_trans (neg_le_abs (inner ℝ (y - x₀) ν')) hle
    linarith [hy.2]
  have hp₀_cap : p₀ ∈ polarCapPos x₀ (r₀ / 40) (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ν' := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [p₀, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r₀ / 60), hν'_norm, mul_one]
      linarith
    · simp only [p₀, add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq, hν'_norm, conj_trivial]
      nlinarith [hβ_le, heps_lt, hr₀]
  have hq₀_cap : q₀ ∈ polarCapNeg x₀ (r₀ / 40) (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ν' := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [q₀, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r₀ / 60), hν'_norm, mul_one]
      linarith
    · simp only [q₀, sub_sub_cancel_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, hν'_norm, conj_trivial, neg_neg]
      nlinarith [hβ_le, heps_lt, hr₀]
  have hcap_pos_convex : Convex ℝ (polarCapPos x₀ (r₀ / 40) (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ν') := by
    intro x hx y hy a b ha hb hab
    refine ⟨(convex_ball x₀ (r₀ / 40)) hx.1 hy.1 ha hb hab, ?_⟩
    have hre : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    rw [hre, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    have hx2 := hx.2
    have hy2 := hy.2
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * (betaK K x₀ (r₀ / 40) * (r₀ / 40)) < a * inner ℝ (x - x₀) ν' :=
        mul_lt_mul_of_pos_left hx2 ha_pos
      have h2 : b * (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ≤ b * inner ℝ (y - x₀) ν' :=
        mul_le_mul_of_nonneg_left (le_of_lt hy2) hb
      have h3 : (a + b) * (betaK K x₀ (r₀ / 40) * (r₀ / 40)) = betaK K x₀ (r₀ / 40) * (r₀ / 40) := by
        rw [hab, one_mul]
      linarith
  have hcap_neg_convex : Convex ℝ (polarCapNeg x₀ (r₀ / 40) (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ν') := by
    intro x hx y hy a b ha hb hab
    refine ⟨(convex_ball x₀ (r₀ / 40)) hx.1 hy.1 ha hb hab, ?_⟩
    have hre : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    rw [hre, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    have hx2 := hx.2
    have hy2 := hy.2
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * (betaK K x₀ (r₀ / 40) * (r₀ / 40)) < a * (-inner ℝ (x - x₀) ν') :=
        mul_lt_mul_of_pos_left hx2 ha_pos
      have h2 : b * (betaK K x₀ (r₀ / 40) * (r₀ / 40)) ≤ b * (-inner ℝ (y - x₀) ν') :=
        mul_le_mul_of_nonneg_left (le_of_lt hy2) hb
      have h3 : (a + b) * (betaK K x₀ (r₀ / 40) * (r₀ / 40)) = betaK K x₀ (r₀ / 40) * (r₀ / 40) := by
        rw [hab, one_mul]
      linarith
  intro hjoined
  -- Chain p₀ -- p -- q -- q₀ in B(x₀, r₀/40) \ K
  have hp₀p : JoinedIn (Metric.ball x₀ (r₀ / 40) \ K) p₀ p :=
    (hcap_pos_convex.isPathConnected ⟨p₀, hp₀_cap⟩).joinedIn p₀ hp₀_cap p hp |>.mono hcap_sub_compl_pos
  have hqq₀ : JoinedIn (Metric.ball x₀ (r₀ / 40) \ K) q q₀ :=
    (hcap_neg_convex.isPathConnected ⟨q₀, hq₀_cap⟩).joinedIn q hq q₀ hq₀_cap |>.mono hcap_sub_compl_neg
  have hp₀q₀ : JoinedIn (Metric.ball x₀ (r₀ / 40) \ K) p₀ q₀ := (hp₀p.trans hjoined).trans hqq₀
  obtain ⟨γ, hγ⟩ := hp₀q₀
  -- Evaluate f(t) := ⟪Φ.symm (γ t) - x₀, ν_P⟫: positive at 0, negative at 1!
  let f : ℝ → ℝ := fun t => inner ℝ (Φ.symm (γ (Set.projIcc 0 1 zero_le_one t)) - x₀) ν_P
  have hf_cont : Continuous f := by fun_prop
  have hf0 : 0 < f 0 := by
    have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by
      ext; simp [Set.projIcc_left]
    simp only [f, hproj0, γ.source]
    have hsplit : Φ.symm p₀ - x₀ = (Φ.symm p₀ - p₀) + (p₀ - x₀) := by abel
    rw [hsplit, inner_add_left]
    have h1 : |inner ℝ (Φ.symm p₀ - p₀) ν_P| ≤ r₀ / 1000 := by
      calc |inner ℝ (Φ.symm p₀ - p₀) ν_P| ≤ ‖Φ.symm p₀ - p₀‖ * ‖ν_P‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ / 1000 := by rw [hνP_norm, mul_one]; exact hΦinv_disp p₀
    have h2 : inner ℝ (p₀ - x₀) ν_P = (r₀ / 60) * inner ℝ ν' ν_P := by
      simp only [p₀, add_sub_cancel_left, inner_smul_left, conj_trivial]
    have hdot_ge : 1 - (1 / 10 : ℝ) ^ 2 / 2 ≤ inner ℝ ν' ν_P := by
      have hsq : ‖ν_P - ν'‖ ^ 2 = 2 - 2 * inner ℝ ν' ν_P := by
        rw [norm_sub_sq_real, hνP_norm, hν'_norm, real_inner_comm]; ring
      have hle_sq : ‖ν_P - ν'‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        have := mul_le_mul hnorm_diff hnorm_diff (norm_nonneg _) (by norm_num)
        simpa [sq] using this
      linarith
    have h3 : |inner ℝ (Φ.symm p₀ - p₀) ν_P| ≥ -inner ℝ (Φ.symm p₀ - p₀) ν_P := neg_le_abs _
    nlinarith [hr₀]
  have hf1 : f 1 < 0 := by
    have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by
      ext; simp [Set.projIcc_right]
    simp only [f, hproj1, γ.target]
    have hsplit : Φ.symm q₀ - x₀ = (Φ.symm q₀ - q₀) + (q₀ - x₀) := by abel
    rw [hsplit, inner_add_left]
    have h1 : |inner ℝ (Φ.symm q₀ - q₀) ν_P| ≤ r₀ / 1000 := by
      calc |inner ℝ (Φ.symm q₀ - q₀) ν_P| ≤ ‖Φ.symm q₀ - q₀‖ * ‖ν_P‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ / 1000 := by rw [hνP_norm, mul_one]; exact hΦinv_disp q₀
    have h2 : inner ℝ (q₀ - x₀) ν_P = -((r₀ / 60) * inner ℝ ν' ν_P) := by
      simp only [q₀, sub_sub_cancel_left, inner_neg_left, inner_smul_left, conj_trivial]
    have hdot_ge : 1 - (1 / 10 : ℝ) ^ 2 / 2 ≤ inner ℝ ν' ν_P := by
      have hsq : ‖ν_P - ν'‖ ^ 2 = 2 - 2 * inner ℝ ν' ν_P := by
        rw [norm_sub_sq_real, hνP_norm, hν'_norm, real_inner_comm]; ring
      have hle_sq : ‖ν_P - ν'‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        have := mul_le_mul hnorm_diff hnorm_diff (norm_nonneg _) (by norm_num)
        simpa [sq] using this
      linarith
    have h3 : inner ℝ (Φ.symm q₀ - q₀) ν_P ≤ |inner ℝ (Φ.symm q₀ - q₀) ν_P| := le_abs_self _
    nlinarith [hr₀]
  have h0_mem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨le_of_lt hf1, le_of_lt hf0⟩
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn h0_mem
  let s : unitInterval := ⟨t, ht_mem⟩
  have hs_proj : Set.projIcc (0 : ℝ) 1 zero_le_one t = s := Set.projIcc_of_mem zero_le_one ht_mem
  dsimp only [f] at hft
  rw [hs_proj] at hft
  have hγs := hγ s
  have hmem_P : Φ.symm (γ s) ∈ hyperplane x₀ ν_P := hft
  have hmem_ball20 : γ s ∈ Metric.ball x₀ (r₀ / 20) := Metric.ball_subset_ball (by linarith) hγs.1
  have hmem_K : γ s ∈ K ∩ Metric.ball x₀ (r₀ / 20) := by
    rw [hΦ_eq]
    exact ⟨⟨Φ.symm (γ s), hmem_P, Homeomorph.apply_symm_apply Φ (γ s)⟩, hmem_ball20⟩
  exact hγs.2 hmem_K.1

/-- **Lemma 6.3 (`lem:bilat`)**: Unilateral flatness and excess hole area control bilateral flatness:
`β^bil_K(x₀, r₀) ≤ 4 * max (β_E(x₀, r₀)) ((ω_{N-1}^{-1} r₀^{1-N} H^{N-1}(E \ K))^{1/(N-1)})`.
In particular, when `K` separates `B(x₀, r₀)` (`E = K`), `β^bil_K(x₀, r₀) ≤ 4 * β_K(x₀, r₀)`
(and in fact `≤ 2 * β_K(x₀, r₀)` using the direct normal segment). -/
theorem lemma_6_3_bilat {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K E : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hKE : K ⊆ E) (_hE_sub : E ⊆ Metric.ball x₀ r₀)
    (hx₀ : x₀ ∈ K) (hsep : Separates E x₀ r₀)
    (hfin : hausdorffEuc (N - 1) (E \ K) < ⊤) :
    betaBil K x₀ r₀ ≤
      4 * max (betaK E x₀ r₀)
        (((unitBallVol (N - 1))⁻¹ * r₀ ^ (1 - (N : ℤ)) *
          (hausdorffEuc (N - 1) (E \ K)).toReal) ^ ((1 : ℝ) / ((N : ℝ) - 1))) := by
  obtain ⟨ν, hsepν⟩ := hsep
  have hν_sph : ν ∈ Metric.sphere (0 : Euc N) 1 := hsepν.1.1
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
  set ε : ℝ := max (betaK E x₀ r₀)
    (((unitBallVol (N - 1))⁻¹ * r₀ ^ (1 - (N : ℤ)) *
      (hausdorffEuc (N - 1) (E \ K)).toReal) ^ ((1 : ℝ) / ((N : ℝ) - 1)))
  -- Helper: betaBil K x₀ r₀ ≤ 1 always (since x₀ ∈ K gives infDist y K ≤ r₀ and |⟪y - x₀, ν⟫| ≤ r₀)
  have hbil_le_dir : betaBil K x₀ r₀ ≤ betaBilDir K x₀ r₀ ν := by
    unfold betaBil
    refine csInf_le ⟨0, ?_⟩ ⟨ν, hν_sph, rfl⟩
    rintro _ ⟨u, _, rfl⟩
    unfold betaBilDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) (le_trans ?_ (le_max_left _ _))
    have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀ * ‖u‖, ?_⟩
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
      (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)
  have hdir_le_1 : betaBilDir K x₀ r₀ ν ≤ 1 := by
    unfold betaBilDir
    rw [inv_mul_le_iff₀ hr₀, mul_one]
    refine max_le ?_ ?_
    · refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν|, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      calc |inner ℝ (y - x₀) ν| ≤ ‖y - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
    · refine csSup_le ⟨Metric.infDist x₀ K, x₀, ⟨by simp [hyperplane], Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have hy_lt : dist y x₀ < r₀ := by simpa [Metric.mem_ball] using hy
      exact le_trans (Metric.infDist_le_dist_of_mem hx₀) (le_of_lt hy_lt)
  -- If ε ≥ 1/4, trivial since betaBil ≤ 1 ≤ 4 * ε!
  by_cases hε_ge : (1 / 4 : ℝ) ≤ ε
  · linarith
  push Not at hε_ge
  -- Show betaBilDir K x₀ r₀ ν ≤ 4 * ε' for every ε' ∈ (ε, 1/4)
  have hfor_all : ∀ ε' : ℝ, ε < ε' → ε' < 1 / 4 → betaBilDir K x₀ r₀ ν ≤ 4 * ε' := by
    intro ε' hε_lt hε'_lt
    have hβ_nn : 0 ≤ betaK E x₀ r₀ := by
      rw [← hsepν.1.2]; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (E ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀, ?_⟩
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc |inner ℝ (y - x₀) ν| ≤ ‖y - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
      exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) ν))
        (le_csSup hbdd ⟨x₀, ⟨hKE hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)
    have hε_nn : 0 ≤ ε := le_trans hβ_nn (le_max_left _ _)
    have hε'_pos : 0 < ε' := by linarith
    have hβE_lt : betaK E x₀ r₀ < ε' := lt_of_le_of_lt (le_max_left _ _) hε_lt
    -- Bound 1: unilateral term for K is ≤ betaK E x₀ r₀ * r₀ ≤ 4 * ε' * r₀
    have hterm1 : sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)) ≤ 4 * ε' * r₀ := by
      refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν|, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
      have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν|) '' (E ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀, ?_⟩
        rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
        have hz_lt : ‖z - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc |inner ℝ (z - x₀) ν| ≤ ‖z - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt hz_lt
      have h1 : |inner ℝ (y - x₀) ν| ≤ r₀ * betaK E x₀ r₀ := by
        rw [← hsepν.1.2]; unfold betaKDir
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr₀), one_mul]
        exact le_csSup hbdd ⟨y, ⟨hKE hyK, hyB⟩, rfl⟩
      nlinarith
    -- Bound 2: every y ∈ P ∩ B(x₀, (1 - 2 ε') r₀) has infDist y K ≤ 2 * ε' * r₀
    have hinner_inf : ∀ y ∈ hyperplane x₀ ν ∩ Metric.ball x₀ ((1 - 2 * ε') * r₀),
        Metric.infDist y K ≤ 2 * ε' * r₀ := by
      intro y ⟨hyP, hyB⟩
      by_contra hgt
      push Not at hgt
      -- Then B(y, 2 * ε' * r₀) ∩ K = ∅!
      have hdisjK : Disjoint (Metric.ball y (2 * ε' * r₀)) K := by
        rw [Set.disjoint_left]
        intro z hzB hzK
        have hlt : dist y z < 2 * ε' * r₀ := by simpa [Metric.mem_ball, dist_comm] using hzB
        linarith [Metric.infDist_le_dist_of_mem (x := y) hzK]
      -- Orthogonal projection π : z ↦ z - ⟪z - x₀, ν⟫ • ν is 1-Lipschitz and maps (E \ K) ∩ B(y, 2ε'r₀)
      -- SURJECTIVELY onto hyperplane x₀ ν ∩ B(y, (3/2) ε' r₀)!
      let π : Euc N → Euc N := fun z => z - (inner ℝ (z - x₀) ν) • ν
      have hπ_lip : LipschitzWith 1 π := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        have hsub : π a - π b = (a - b) - (inner ℝ (a - b) ν) • ν := by
          dsimp only [π]
          have : inner ℝ (a - x₀) ν - inner ℝ (b - x₀) ν = inner ℝ (a - b) ν := by
            rw [← inner_sub_left]; congr 1; abel
          rw [← this]; module
        have hsq : ‖π a - π b‖ ^ 2 = ‖a - b‖ ^ 2 - (inner ℝ (a - b) ν) ^ 2 := by
          rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν_norm, mul_one,
            inner_smul_right, sq_abs]
          ring
        have hle_sq : ‖π a - π b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ (a - b) ν)]
        nlinarith [norm_nonneg (π a - π b), norm_nonneg (a - b)]
      have hsurj : hyperplane x₀ ν ∩ Metric.ball y ((3 / 2) * ε' * r₀) ⊆ π '' (E \ K) := by
        intro z ⟨hzP, hzB⟩
        obtain ⟨t, _, ht_mem⟩ := separating_meets_normal_segment hsepν hr₀ hβE_lt hε'_pos hyP hzP hyB hzB
        refine ⟨z + t • ν, ⟨ht_mem.1, Set.disjoint_left.mp hdisjK ht_mem.2⟩, ?_⟩
        dsimp only [π]
        have hdot : inner ℝ ((z + t • ν) - x₀) ν = t := by
          have : (z + t • ν) - x₀ = (z - x₀) + t • ν := by abel
          rw [this, inner_add_left, hzP, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
          simp
        rw [hdot]; abel
      -- Compare H^{N-1} measures!
      have hdisk_eq : hyperplane x₀ ν ∩ Metric.ball y ((3 / 2) * ε' * r₀) =
          hyperplane y ν ∩ Metric.ball y ((3 / 2) * ε' * r₀) := by
        ext z; simp only [hyperplane, mem_inter_iff, mem_ofPred_eq]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
        · have : z - y = (z - x₀) - (y - x₀) := by abel
          rw [this, inner_sub_left, h1, hyP, sub_zero]
        · have : z - x₀ = (z - y) + (y - x₀) := by abel
          rw [this, inner_add_left, h1, hyP, add_zero]
      have hvol_disk : hausdorffEuc (N - 1) (hyperplane x₀ ν ∩ Metric.ball y ((3 / 2) * ε' * r₀)) =
          ENNReal.ofReal (unitBallVol (N - 1) * ((3 / 2) * ε' * r₀) ^ (N - 1)) := by
        rw [hdisk_eq]
        exact (ext.afp00_hausdorff_disk_sphere y ν ((3 / 2) * ε' * r₀) (by positivity) hν_sph).1
      -- 1-Lipschitz image bound for hausdorffEuc (N - 1)
      have hlip_meas : hausdorffEuc (N - 1) (π '' (E \ K)) ≤ hausdorffEuc (N - 1) (E \ K) := by
        unfold hausdorffEuc
        split_ifs with h0
        · omega
        · simp only [smul_apply, smul_eq_mul]
          have h := hπ_lip.hausdorffMeasure_image_le (d := ((N - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) (E \ K)
          exact mul_le_mul' le_rfl (by simpa using h)
      have hmeas_ge : ENNReal.ofReal (unitBallVol (N - 1) * ((3 / 2) * ε' * r₀) ^ (N - 1)) ≤
          hausdorffEuc (N - 1) (E \ K) := by
        rw [← hvol_disk]
        exact le_trans (measure_mono hsurj) hlip_meas
      have hω_pos : 0 < unitBallVol (N - 1) := by
        unfold unitBallVol
        split_ifs with h0
        · norm_num
        · exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
            (ne_of_lt measure_ball_lt_top)
      have hreal_ge : unitBallVol (N - 1) * ((3 / 2) * ε' * r₀) ^ (N - 1) ≤
          (hausdorffEuc (N - 1) (E \ K)).toReal := by
        have h := ENNReal.toReal_mono (ne_of_lt hfin) hmeas_ge
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      -- Compare with ε' > ε ≥ (ω_{N-1}^{-1} r₀^{1-N} H^{N-1}(E \ K))^{1/(N-1)}
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hε_area : (((unitBallVol (N - 1))⁻¹ * r₀ ^ (1 - (N : ℤ)) *
          (hausdorffEuc (N - 1) (E \ K)).toReal) ^ ((1 : ℝ) / ((N : ℝ) - 1))) < ε' :=
        lt_of_le_of_lt (le_max_right _ _) hε_lt
      have hbase_nn : 0 ≤ (unitBallVol (N - 1))⁻¹ * r₀ ^ (1 - (N : ℤ)) *
          (hausdorffEuc (N - 1) (E \ K)).toReal :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hω_pos)) (zpow_nonneg (le_of_lt hr₀) _))
          ENNReal.toReal_nonneg
      have hpow_lt : (unitBallVol (N - 1))⁻¹ * r₀ ^ (1 - (N : ℤ)) *
          (hausdorffEuc (N - 1) (E \ K)).toReal < ε' ^ (N - 1) := by
        have h1 : (((unitBallVol (N - 1))⁻¹ * r₀ ^ (1 - (N : ℤ)) *
            (hausdorffEuc (N - 1) (E \ K)).toReal) ^ ((1 : ℝ) / ((N : ℝ) - 1))) ^ ((N : ℝ) - 1) <
            ε' ^ ((N : ℝ) - 1) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) hε_area hN1_pos
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hN1_pos), Real.rpow_one,
          ← hN1_eq, Real.rpow_natCast] at h1
        exact h1
      have hr_zpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      rw [hr_zpow] at hpow_lt
      have hupper_area : (hausdorffEuc (N - 1) (E \ K)).toReal <
          unitBallVol (N - 1) * (ε' * r₀) ^ (N - 1) := by
        have hmul := mul_lt_mul_of_pos_left hpow_lt (mul_pos hω_pos (pow_pos hr₀ (N - 1)))
        have hlhs : unitBallVol (N - 1) * r₀ ^ (N - 1) *
            ((unitBallVol (N - 1))⁻¹ * (r₀ ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E \ K)).toReal) =
            (hausdorffEuc (N - 1) (E \ K)).toReal := by
          field_simp [ne_of_gt hω_pos, ne_of_gt (pow_pos hr₀ (N - 1))]
        rw [hlhs] at hmul
        rw [mul_pow]
        linarith
      have h32_gt : (ε' * r₀) ^ (N - 1) < ((3 / 2) * ε' * r₀) ^ (N - 1) :=
        pow_lt_pow_left₀ (by nlinarith) (by positivity) (by omega)
      nlinarith [mul_lt_mul_of_pos_left h32_gt hω_pos]
    -- Extend from B(x₀, (1 - 2 ε') r₀) to all of B(x₀, r₀) via radial pull-in
    have hterm2 : sSup ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ ν ∩ Metric.ball x₀ r₀)) ≤ 4 * ε' * r₀ := by
      refine csSup_le ⟨Metric.infDist x₀ K, x₀, ⟨by simp [hyperplane], Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyP, hyB⟩, rfl⟩
      by_cases hyin : y ∈ Metric.ball x₀ ((1 - 2 * ε') * r₀)
      · have h1 := hinner_inf y ⟨hyP, hyin⟩
        dsimp only
        nlinarith
      · -- Pull y radially toward x₀ inside hyperplane x₀ ν to y' := x₀ + (1 - 2 * ε') • (y - x₀)
        let y' : Euc N := x₀ + (1 - 2 * ε') • (y - x₀)
        have hy'P : y' ∈ hyperplane x₀ ν := by
          have hy0 : inner ℝ (y - x₀) ν = 0 := hyP
          simp [hyperplane, y', real_inner_smul_left, hy0]
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
        have hy'B : y' ∈ Metric.ball x₀ ((1 - 2 * ε') * r₀) := by
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [y', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - 2 * ε')]
          exact mul_lt_mul_of_pos_left hy_lt (by linarith)
        have hdist_yy' : dist y y' ≤ 2 * ε' * r₀ := by
          rw [dist_eq_norm]
          have hre : y - y' = (2 * ε') • (y - x₀) := by dsimp only [y']; module
          rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * ε')]
          exact mul_le_mul_of_nonneg_left (le_of_lt hy_lt) (by positivity)
        have htri : Metric.infDist y K ≤ Metric.infDist y' K + dist y y' := Metric.infDist_le_infDist_add_dist
        have h1 := hinner_inf y' ⟨hy'P, hy'B⟩
        dsimp only
        linarith
    unfold betaBilDir
    rw [inv_mul_le_iff₀ hr₀]
    have hmax := max_le hterm1 hterm2
    linarith
  -- Let ε' ↘ ε
  by_contra hgt
  push Not at hgt
  let ε' := min ((ε + betaBil K x₀ r₀ / 4) / 2) ((ε + 1 / 4) / 2)
  have hε_lt : ε < ε' := lt_min (by linarith) (by linarith)
  have hε'_lt : ε' < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h4 := hfor_all ε' hε_lt hε'_lt
  have hle_left : ε' ≤ (ε + betaBil K x₀ r₀ / 4) / 2 := min_le_left _ _
  linarith

/-- Non-negativity of `betaK` whenever `x₀ ∈ K` and `0 < r₀`. -/
theorem betaK_nonneg {N : ℕ} (hN : 2 ≤ N) {K : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ K) : 0 ≤ betaK K x₀ r₀ := by
  obtain ⟨ν, _, hν_eq⟩ := exists_optimal_normal_betaK hN K x₀ r₀ hr₀ hx₀
  rw [← hν_eq]; unfold betaKDir
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
  have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)) := by
    refine ⟨r₀ * ‖ν‖, ?_⟩
    rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg ν))
  exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) ν))
    (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)

/-- Scaling monotonicity of unilateral flatness: `r ≤ r₀ → betaK K x₀ r ≤ (r₀ / r) * betaK K x₀ r₀`. -/
theorem betaK_scale_le {N : ℕ} (hN : 2 ≤ N) {K : Set (Euc N)} {x₀ : Euc N} {r r₀ : ℝ}
    (hr : 0 < r) (hr_le : r ≤ r₀) (hx₀ : x₀ ∈ K) :
    betaK K x₀ r ≤ (r₀ / r) * betaK K x₀ r₀ := by
  have hr₀ : 0 < r₀ := lt_of_lt_of_le hr hr_le
  obtain ⟨ν, hν_sph, hν_eq⟩ := exists_optimal_normal_betaK hN K x₀ r₀ hr₀ hx₀
  have hle_dir : betaK K x₀ r ≤ betaKDir K x₀ r ν := by
    unfold betaK
    refine csInf_le ⟨0, ?_⟩ ⟨ν, hν_sph, rfl⟩
    rintro _ ⟨u, _, rfl⟩
    unfold betaKDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) ?_
    have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r)) := by
      refine ⟨r * ‖u‖, ?_⟩
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have hy_lt : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
      (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr⟩, rfl⟩)
  have hsup_le : sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r)) ≤
      sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)) := by
    have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀ * ‖ν‖, ?_⟩
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg ν))
    refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν|, x₀, ⟨hx₀, Metric.mem_ball_self hr⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
    exact le_csSup hbdd ⟨y, ⟨hyK, Metric.ball_subset_ball hr_le hyB⟩, rfl⟩
  calc betaK K x₀ r ≤ betaKDir K x₀ r ν := hle_dir
    _ = r⁻¹ * sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r)) := rfl
    _ ≤ r⁻¹ * sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)) :=
        mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr (le_of_lt hr))
    _ = (r₀ / r) * betaKDir K x₀ r₀ ν := by
        unfold betaKDir; field_simp [ne_of_gt hr, ne_of_gt hr₀]
    _ = (r₀ / r) * betaK K x₀ r₀ := by rw [hν_eq]

/-- Non-negativity of `etaK` for `0 < r₀`. -/
theorem etaK_nonneg {N : ℕ} {K : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    0 ≤ etaK K x₀ r₀ := by
  unfold etaK
  refine mul_nonneg (zpow_nonneg (le_of_lt hr₀) _) ?_
  by_cases hne : ((fun E : Set (Euc N) => (hausdorffEuc (N - 1) (E \ K)).toReal) '' Csep K x₀ r₀).Nonempty
  · exact le_csInf hne (by rintro _ ⟨E, _, rfl⟩; exact ENNReal.toReal_nonneg)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Non-negativity of `omegaU` for `0 < r₀`. -/
theorem omegaU_nonneg {N : ℕ} {u : Euc N → Euc N} {K Ω : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) : 0 ≤ omegaU u K Ω x₀ r₀ := by
  unfold omegaU
  refine mul_nonneg (zpow_nonneg (le_of_lt hr₀) _) ?_
  refine integral_nonneg fun x => ?_
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- Scaling monotonicity of `omegaU`: `r ≤ r₀ → omegaU u K Ω x₀ r ≤ (r₀ / r)^{N-1} * omegaU u K Ω x₀ r₀`. -/
theorem omegaU_scale_le {N : ℕ} (hN : 2 ≤ N) {u : Euc N → Euc N} {K Ω : Set (Euc N)}
    {x₀ : Euc N} {r r₀ : ℝ} (hr : 0 < r) (hr_le : r ≤ r₀)
    (hint : IntegrableOn (fun x => frobNormSq (symGrad u (Ω \ K) x)) (Metric.ball x₀ r₀ \ K) volume) :
    omegaU u K Ω x₀ r ≤ (r₀ / r) ^ (N - 1) * omegaU u K Ω x₀ r₀ := by
  have hr₀ : 0 < r₀ := lt_of_lt_of_le hr hr_le
  unfold omegaU
  have hsub : Metric.ball x₀ r \ K ⊆ Metric.ball x₀ r₀ \ K :=
    Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr_le)
  have hnn : ∀ x, 0 ≤ frobNormSq (symGrad u (Ω \ K) x) := fun x => by
    unfold frobNormSq frobInner
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hint_le : (∫ x in Metric.ball x₀ r \ K, frobNormSq (symGrad u (Ω \ K) x)) ≤
      ∫ x in Metric.ball x₀ r₀ \ K, frobNormSq (symGrad u (Ω \ K) x) :=
    setIntegral_mono_set hint (ae_of_all _ hnn) (Eventually.of_forall hsub)
  have hpow_eq : r ^ (1 - (N : ℤ)) = (r₀ / r) ^ (N - 1) * r₀ ^ (1 - (N : ℤ)) := by
    have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
    rw [h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
    field_simp [ne_of_gt hr, ne_of_gt hr₀]
  rw [hpow_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint_le (zpow_nonneg (le_of_lt hr₀) _))
    (pow_nonneg (div_nonneg (le_of_lt hr₀) (le_of_lt hr)) _)

/-- Non-negativity of `badMass` for `0 < r₀`. -/
theorem badMass_nonneg {N : ℕ} {K E : Set (Euc N)} {τ τ₁ M : ℝ} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) : 0 ≤ badMass K E τ τ₁ M x₀ r₀ := by
  unfold badMass
  exact mul_nonneg (zpow_nonneg (le_of_lt hr₀) _) ENNReal.toReal_nonneg

/-- Existence of an optimal unit normal attaining `betaBil K x₀ r₀` (by compactness of `S^{N-1}`
and `1`-Lipschitz continuity of `ν ↦ betaBilDir K x₀ r₀ ν` on `S^{N-1}`). -/
theorem exists_optimal_normal_betaBil {N : ℕ} (hN : 2 ≤ N)
    (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ K) :
    ∃ ν ∈ Metric.sphere (0 : Euc N) 1, betaBilDir K x₀ r₀ ν = betaBil K x₀ r₀ := by
  have hS_ne : (Metric.sphere (0 : Euc N) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hS_cpct : IsCompact (Metric.sphere (0 : Euc N) 1) := isCompact_sphere 0 1
  -- Show ν ↦ betaBilDir K x₀ r₀ ν is continuous on sphere 0 1 (1-Lipschitz on S^{N-1})
  have hcont : ContinuousOn (fun ν : Euc N => betaBilDir K x₀ r₀ ν) (Metric.sphere (0 : Euc N) 1) := by
    rw [Metric.continuousOn_iff]
    intro ν hν ε hε
    refine ⟨ε, hε, fun ν' hν' hdist => ?_⟩
    have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν
    have hν'_norm : ‖ν'‖ = 1 := by simpa [Metric.mem_sphere] using hν'
    have hdiff_le : ∀ u v : Euc N, ‖u‖ = 1 → ‖v‖ = 1 →
        betaBilDir K x₀ r₀ u - betaBilDir K x₀ r₀ v ≤ ‖u - v‖ := by
      intro u v hu hv
      have hbdd1 : ∀ w : Euc N, ‖w‖ = 1 →
          BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) w|) '' (K ∩ Metric.ball x₀ r₀)) := fun w hw => by
        refine ⟨r₀, ?_⟩
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc |inner ℝ (y - x₀) w| ≤ ‖y - x₀‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ ≤ r₀ := by rw [hw, mul_one]; exact le_of_lt hy_lt
      have hbdd2 : ∀ w : Euc N,
          BddAbove ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ w ∩ Metric.ball x₀ r₀)) := fun w => by
        refine ⟨r₀, ?_⟩
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact le_trans (Metric.infDist_le_dist_of_mem (x := y) hx₀) (le_of_lt (by simpa [Metric.mem_ball] using hy))
      have h1 : sSup ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)) ≤
          sSup ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)) + r₀ * ‖u - v‖ := by
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) u|, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
        have htri : |inner ℝ (y - x₀) u| ≤ |inner ℝ (y - x₀) v| + |inner ℝ (y - x₀) (u - v)| := by
          have : inner ℝ (y - x₀) u = inner ℝ (y - x₀) v + inner ℝ (y - x₀) (u - v) := by
            rw [inner_sub_right]; ring
          rw [this]; exact abs_add_le _ _
        have hcs : |inner ℝ (y - x₀) (u - v)| ≤ r₀ * ‖u - v‖ :=
          le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg _))
        linarith [le_csSup (hbdd1 v hv) ⟨y, ⟨hyK, hyB⟩, rfl⟩]
      have h2 : sSup ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ u ∩ Metric.ball x₀ r₀)) ≤
          sSup ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ v ∩ Metric.ball x₀ r₀)) + r₀ * ‖u - v‖ := by
        refine csSup_le ⟨Metric.infDist x₀ K, x₀, ⟨by simp [hyperplane], Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨hyP, hyB⟩, rfl⟩
        have hy0 : inner ℝ (y - x₀) u = 0 := hyP
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
        let y' : Euc N := y - (inner ℝ (y - x₀) v) • v
        have hy'P : y' ∈ hyperplane x₀ v := by
          simp only [hyperplane, mem_ofPred_eq, y']
          have : y - inner ℝ (y - x₀) v • v - x₀ = (y - x₀) - inner ℝ (y - x₀) v • v := by abel
          rw [this, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
          ring
        have hy'B : y' ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y' - x₀ = (y - x₀) - (inner ℝ (y - x₀) v) • v := by dsimp only [y']; abel
          have hsq : ‖y' - x₀‖ ^ 2 = ‖y - x₀‖ ^ 2 - (inner ℝ (y - x₀) v) ^ 2 := by
            rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one,
              real_inner_smul_right, sq_abs]
            ring
          have hle_sq : ‖y' - x₀‖ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ (y - x₀) v)]
          nlinarith [norm_nonneg (y' - x₀), norm_nonneg (y - x₀)]
        have hdist_yy' : dist y y' ≤ r₀ * ‖u - v‖ := by
          rw [dist_eq_norm]
          have hre : y - y' = (inner ℝ (y - x₀) v) • v := by dsimp only [y']; abel
          have hdot : inner ℝ (y - x₀) v = -inner ℝ (y - x₀) (u - v) := by
            rw [inner_sub_right, hy0]; ring
          rw [hre, norm_smul, Real.norm_eq_abs, hv, mul_one, hdot, abs_neg]
          exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg _))
        have htri : Metric.infDist y K ≤ Metric.infDist y' K + dist y y' := Metric.infDist_le_infDist_add_dist
        linarith [le_csSup (hbdd2 v) ⟨y', ⟨hy'P, hy'B⟩, rfl⟩]
      unfold betaBilDir
      have hmax : max (sSup ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)))
          (sSup ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ u ∩ Metric.ball x₀ r₀))) ≤
          max (sSup ((fun y : Euc N => |inner ℝ (y - x₀) v|) '' (K ∩ Metric.ball x₀ r₀)))
          (sSup ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ v ∩ Metric.ball x₀ r₀))) +
          r₀ * ‖u - v‖ :=
        max_le (le_trans h1 (add_le_add (le_max_left _ _) le_rfl))
               (le_trans h2 (add_le_add (le_max_right _ _) le_rfl))
      have hmul := mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr (le_of_lt hr₀))
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr₀), one_mul] at hmul
      linarith
    have ha := hdiff_le ν' ν hν'_norm hν_norm
    have hb := hdiff_le ν ν' hν_norm hν'_norm
    rw [norm_sub_rev] at hb
    rw [Real.dist_eq, abs_lt]
    have hd : ‖ν' - ν‖ < ε := by simpa [dist_eq_norm] using hdist
    constructor <;> linarith
  obtain ⟨ν, hν_mem, hν_min⟩ := hS_cpct.exists_isMinOn hS_ne hcont
  refine ⟨ν, hν_mem, ?_⟩
  unfold betaBil
  exact le_antisymm
    (le_csInf (hS_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hν_min hu))
    (csInf_le ⟨0, by
      rintro _ ⟨u, hu, rfl⟩
      unfold betaBilDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (K ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀ * ‖u‖, ?_⟩
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg u))
      exact le_trans (le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
        (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)) (le_max_left _ _)⟩
      ⟨ν, hν_mem, rfl⟩)

/-- **Lemma 6.3, Separating Case (`[LL23 Rmk 2.9]`)**: If `E` separates `B(x₀, r₀)` with `x₀ ∈ E`,
then `betaBil E x₀ r₀ ≤ 2 * betaK E x₀ r₀`. -/
theorem lemma_6_3_bilat_sep {N : ℕ} (hN : 2 ≤ N)
    {E : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ E) (hsep : Separates E x₀ r₀) :
    betaBil E x₀ r₀ ≤ 2 * betaK E x₀ r₀ := by
  obtain ⟨ν, hsepν⟩ := hsep
  have hν_sph : ν ∈ Metric.sphere (0 : Euc N) 1 := hsepν.1.1
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
  set β := betaK E x₀ r₀
  have hβ_nn : 0 ≤ β := betaK_nonneg hN hr₀ hx₀
  have hβ_le_half : β ≤ 1 / 2 := hsepν.2.1
  have hbil_le_dir : betaBil E x₀ r₀ ≤ betaBilDir E x₀ r₀ ν := by
    unfold betaBil
    refine csInf_le ⟨0, ?_⟩ ⟨ν, hν_sph, rfl⟩
    rintro _ ⟨u, _, rfl⟩
    unfold betaBilDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) (le_trans ?_ (le_max_left _ _))
    have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
      refine ⟨r₀ * ‖u‖, ?_⟩
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u)) (le_csSup hbdd ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩)
  -- If β = 1/2, betaBilDir ≤ 1 = 2 * β trivially
  by_cases hβ_half : β = 1 / 2
  · have hdir1 : betaBilDir E x₀ r₀ ν ≤ 1 := by
      unfold betaBilDir
      rw [inv_mul_le_iff₀ hr₀, mul_one]
      refine max_le ?_ ?_
      · refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν|, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc |inner ℝ (y - x₀) ν| ≤ ‖y - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ ≤ r₀ := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
      · refine csSup_le ⟨Metric.infDist x₀ E, x₀, ⟨by simp [hyperplane], Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact le_trans (Metric.infDist_le_dist_of_mem (x := y) hx₀)
          (le_of_lt (by simpa [Metric.mem_ball] using hy))
    linarith
  have hβ_lt_half : β < 1 / 2 := lt_of_le_of_ne hβ_le_half hβ_half
  -- Key claim: for any y ∈ P ∩ B(x₀, (1 - β) r₀), infDist y E ≤ β * r₀
  have hinner : ∀ y ∈ hyperplane x₀ ν ∩ Metric.ball x₀ ((1 - β) * r₀),
      Metric.infDist y E ≤ β * r₀ := by
    intro y ⟨hyP, hyB⟩
    have hy0 : inner ℝ (y - x₀) ν = 0 := hyP
    have hy_lt : ‖y - x₀‖ < (1 - β) * r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    -- Show infDist y E ≤ β * r₀ + δ for every sufficiently small δ > 0
    by_contra hgt
    push Not at hgt
    set gap : ℝ := r₀ ^ 2 - (‖y - x₀‖ ^ 2 + (β * r₀) ^ 2)
    have hgap : 0 < gap := by
      have h1 : ‖y - x₀‖ ^ 2 < ((1 - β) * r₀) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (y - x₀), mul_pos (by linarith : 0 < 1 - β) hr₀]) hy_lt
      have h2 : ((1 - β) * r₀) ^ 2 + (β * r₀) ^ 2 ≤ r₀ ^ 2 := by
        have : r₀ ^ 2 - (((1 - β) * r₀) ^ 2 + (β * r₀) ^ 2) = 2 * β * (1 - β) * r₀ ^ 2 := by ring
        have hnn : 0 ≤ 2 * β * (1 - β) * r₀ ^ 2 := by nlinarith [sq_nonneg r₀]
        linarith
      dsimp only [gap]; linarith
    -- Pick δ > 0 small enough that δ < infDist y E - β * r₀ and (β * r₀ + δ)^2 - (β * r₀)^2 < gap
    let δ : ℝ := min ((Metric.infDist y E - β * r₀) / 2)
      (min (r₀ / 4) (gap / (4 * r₀)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
    have hδ_lt1 : β * r₀ + δ < Metric.infDist y E := by
      have : δ ≤ (Metric.infDist y E - β * r₀) / 2 := min_le_left _ _
      linarith
    have hδ_le_r4 : δ ≤ r₀ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_gap : δ ≤ gap / (4 * r₀) := le_trans (min_le_right _ _) (min_le_right _ _)
    set t := β * r₀ + δ
    have ht_pos : 0 < t := by dsimp only [t]; nlinarith
    have ht_gt : β * r₀ < t := by linarith
    have ht_sq : ‖y - x₀‖ ^ 2 + t ^ 2 < r₀ ^ 2 := by
      have hdiff : t ^ 2 - (β * r₀) ^ 2 = δ * (2 * β * r₀ + δ) := by dsimp only [t]; ring
      have hfac : 2 * β * r₀ + δ < 2 * r₀ := by nlinarith
      have hprod : δ * (2 * β * r₀ + δ) < δ * (2 * r₀) := mul_lt_mul_of_pos_left hfac hδ_pos
      have h2 : δ * (2 * r₀) ≤ gap / 2 := by
        calc δ * (2 * r₀) ≤ (gap / (4 * r₀)) * (2 * r₀) := mul_le_mul_of_nonneg_right hδ_le_gap (by positivity)
          _ = gap / 2 := by field_simp [ne_of_gt hr₀]; ring
      linarith
    -- Segment s ↦ y + s • ν for s ∈ [-t, t] stays inside ball x₀ r₀ and joins polarCapNeg to polarCapPos
    have hseg_ball : ∀ s : ℝ, |s| ≤ t → y + s • ν ∈ Metric.ball x₀ r₀ := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (y + s • ν) - x₀ = (y - x₀) + s • ν := by abel
      have hsq : ‖(y + s • ν) - x₀‖ ^ 2 = ‖y - x₀‖ ^ 2 + s ^ 2 := by
        rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hν_norm, mul_one,
          real_inner_smul_right, hy0, mul_zero, sq_abs]
        ring
      have hs2 : s ^ 2 ≤ t ^ 2 := by nlinarith [abs_le.mp hs, abs_nonneg s]
      nlinarith [norm_nonneg ((y + s • ν) - x₀)]
    have hseg_disj : ∀ s : ℝ, |s| ≤ t → y + s • ν ∉ E := by
      intro s hs hmem
      have hd : Metric.infDist y E ≤ dist y (y + s • ν) := Metric.infDist_le_dist_of_mem (x := y) hmem
      have hdy : dist y (y + s • ν) = |s| := by
        rw [dist_eq_norm]
        have : y - (y + s • ν) = (-s) • ν := by module
        rw [this, norm_smul, Real.norm_eq_abs, abs_neg, hν_norm, mul_one]
      linarith
    have hp_pos : y + t • ν ∈ polarCapPos x₀ r₀ (β * r₀) ν := by
      refine ⟨hseg_ball t (by rw [abs_of_pos ht_pos]), ?_⟩
      have : (y + t • ν) - x₀ = (y - x₀) + t • ν := by abel
      rw [this, inner_add_left, hy0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
      nlinarith
    have hp_neg : y + (-t) • ν ∈ polarCapNeg x₀ r₀ (β * r₀) ν := by
      refine ⟨hseg_ball (-t) (by rw [abs_neg, abs_of_pos ht_pos]), ?_⟩
      have : (y + (-t) • ν) - x₀ = (y - x₀) + (-t) • ν := by abel
      rw [this, inner_add_left, hy0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
      nlinarith
    -- Linear path joins y + t • ν to y + (-t) • ν inside ball x₀ r₀ \ E, contradicting hsepν.2.2!
    apply hsepν.2.2 (y + t • ν) hp_pos (y + (-t) • ν) hp_neg
    refine ⟨⟨⟨fun u => y + ((1 - 2 * (u : ℝ)) * t) • ν, by fun_prop⟩,
      by simp, by simp; module⟩, fun u => ?_⟩
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have habs : |(1 - 2 * (u : ℝ)) * t| ≤ t := by
      rw [abs_mul, abs_of_pos ht_pos]
      have : |1 - 2 * (u : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    exact ⟨hseg_ball _ habs, hseg_disj _ habs⟩
  -- Extend from B(x₀, (1 - β) r₀) to all of B(x₀, r₀) via radial pull-in
  have hdir_le : betaBilDir E x₀ r₀ ν ≤ 2 * β := by
    unfold betaBilDir
    rw [inv_mul_le_iff₀ hr₀]
    refine max_le ?_ ?_
    · have h1 : sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (E ∩ Metric.ball x₀ r₀)) = r₀ * β := by
        have heq := hsepν.1.2
        unfold betaKDir at heq
        dsimp only [β]
        rw [← heq, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr₀), one_mul]
      nlinarith
    · refine csSup_le ⟨Metric.infDist x₀ E, x₀, ⟨by simp [hyperplane], Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyP, hyB⟩, rfl⟩
      by_cases hyin : y ∈ Metric.ball x₀ ((1 - β) * r₀)
      · have h1 := hinner y ⟨hyP, hyin⟩
        dsimp only
        nlinarith
      · let y' : Euc N := x₀ + (1 - β) • (y - x₀)
        have hy0 : inner ℝ (y - x₀) ν = 0 := hyP
        have hy'P : y' ∈ hyperplane x₀ ν := by
          simp [hyperplane, y', real_inner_smul_left, hy0]
        have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
        have hy'B : y' ∈ Metric.ball x₀ ((1 - β) * r₀) := by
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [y', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - β)]
          exact mul_lt_mul_of_pos_left hy_lt (by linarith)
        have hdist_yy' : dist y y' ≤ β * r₀ := by
          rw [dist_eq_norm]
          have hre : y - y' = β • (y - x₀) := by dsimp only [y']; module
          rw [hre, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ_nn]
          exact mul_le_mul_of_nonneg_left (le_of_lt hy_lt) hβ_nn
        have htri : Metric.infDist y E ≤ Metric.infDist y' E + dist y y' := Metric.infDist_le_infDist_add_dist
        have h1 := hinner y' ⟨hy'P, hy'B⟩
        dsimp only
        nlinarith
  linarith

end Griffith325
end
