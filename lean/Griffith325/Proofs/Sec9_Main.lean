module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Paper.Statements
public import Griffith325.Kernels.GiaquintaIter
public import Griffith325.Kernels.Lemma52_AffineNorm
public import Griffith325.Proofs.Sec6_Scaling
public import Griffith325.Proofs.Sec6_Jump
public import Griffith325.Proofs.Sec6_EtaScale
public import Griffith325.Proofs.Sec7_Stopping
public import Griffith325.Proofs.Sec8_Decay
public import Griffith325.Proofs.Sec9_JointInit
public import Griffith325.Proofs.Sec9_Step2
public import Griffith325.Proofs.Sec9_Step3
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace Pointwise

noncomputable section

namespace Griffith325

/-!
# Section 9 (Main): Proofs of Theorem 1.1 (`thm:main`) and Corollary 1.2 (`cor:partial-reg`)
-/

/-- Ball-inclusion scaling of unilateral flatness `β_K`: if `x₀, x ∈ K` and
`B(x, r) ⊆ B(x₀, r₀)`, then `betaK K x r ≤ (2 * r₀ / r) * betaK K x₀ r₀`. -/
private lemma lemma_6_2_beta_scale {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N)) (x₀ x : Euc N)
    (r₀ r : ℝ) (hr₀ : 0 < r₀) (hr : 0 < r) (hx₀ : x₀ ∈ K) (hx : x ∈ K)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ r₀) :
    betaK K x r ≤ 2 * r₀ / r * betaK K x₀ r₀ := by
  obtain ⟨ν, hν_sph, hν_eq⟩ := exists_optimal_normal_betaK hN K x₀ r₀ hr₀ hx₀
  have hle_dir : betaK K x r ≤ betaKDir K x r ν := by
    unfold betaK
    refine csInf_le ⟨0, ?_⟩ ⟨ν, hν_sph, rfl⟩
    rintro _ ⟨u, _, rfl⟩
    unfold betaKDir
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) ?_
    have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x) u|) '' (K ∩ Metric.ball x r)) := by
      refine ⟨r * ‖u‖, ?_⟩
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have hy_lt : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg u))
    exact le_trans (abs_nonneg (inner ℝ (x - x) u))
      (le_csSup hbdd ⟨x, ⟨hx, Metric.mem_ball_self hr⟩, rfl⟩)
  have hbdd₀ : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)) := by
    refine ⟨r₀ * ‖ν‖, ?_⟩
    rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    have hy_lt : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (le_of_lt hy_lt) (norm_nonneg ν))
  have hx_mem₀ : x ∈ K ∩ Metric.ball x₀ r₀ := ⟨hx, hsub (Metric.mem_ball_self hr)⟩
  have hsup_le : sSup ((fun y : Euc N => |inner ℝ (y - x) ν|) '' (K ∩ Metric.ball x r)) ≤
      2 * sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)) := by
    refine csSup_le ⟨|inner ℝ (x - x) ν|, x, ⟨hx, Metric.mem_ball_self hr⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨hyK, hyB⟩, rfl⟩
    have hy_mem₀ : y ∈ K ∩ Metric.ball x₀ r₀ := ⟨hyK, hsub hyB⟩
    have hsplit : inner ℝ (y - x) ν = inner ℝ (y - x₀) ν - inner ℝ (x - x₀) ν := by
      have : y - x = (y - x₀) - (x - x₀) := by abel
      rw [this, inner_sub_left]
    have hy_le := le_csSup hbdd₀ ⟨y, hy_mem₀, rfl⟩
    have hx_le := le_csSup hbdd₀ ⟨x, hx_mem₀, rfl⟩
    have habs : |inner ℝ (y - x) ν| ≤ |inner ℝ (y - x₀) ν| + |inner ℝ (x - x₀) ν| := by
      rw [hsplit]; exact abs_sub _ _
    linarith
  calc betaK K x r ≤ betaKDir K x r ν := hle_dir
    _ = r⁻¹ * sSup ((fun y : Euc N => |inner ℝ (y - x) ν|) '' (K ∩ Metric.ball x r)) := rfl
    _ ≤ r⁻¹ * (2 * sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀))) :=
        mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr (le_of_lt hr))
    _ = 2 * r₀ / r * betaKDir K x₀ r₀ ν := by
        unfold betaKDir; field_simp [ne_of_gt hr, ne_of_gt hr₀]
    _ = 2 * r₀ / r * betaK K x₀ r₀ := by rw [hν_eq]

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
  have hxV : x ∈ V := ⟨hx, JoinedIn.refl hx⟩
  by_contra hnot
  have hyW : y ∈ U \ V := ⟨hy, fun h => hnot h.2⟩
  obtain ⟨z, _, hzV, hzW⟩ := hU_conn V (U \ V) hV_open hW_open hcov ⟨x, hx, hxV⟩ ⟨y, hy, hyW⟩
  exact hzW.2 hzV

/-- Disjointness of `polarCompPos` and `polarCompNeg` from `SeparatesWith` (factored out to avoid
`whnf` unfolding large local `set` expressions inside `theorem_1_1_main`). -/
private lemma polarComp_disjoint_of_separatesWith {N : ℕ} (hN : 2 ≤ N)
    {E : Set (Euc N)} {x₀ ν : Euc N} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ E)
    (hopen : IsOpen (Metric.ball x₀ r \ E)) (hsep : SeparatesWith E x₀ r ν) :
    Disjoint (polarCompPos E x₀ r ν) (polarCompNeg E x₀ r ν) := by
  rw [Set.disjoint_left]
  intro y hyp hym
  have hνn : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hsep.1.1
  have hβ_nn : 0 ≤ betaK E x₀ r := betaK_nonneg hN hr hx₀
  have hβ_le : betaK E x₀ r ≤ 1 / 2 := hsep.2.1
  let p_anc := x₀ + (((1 + betaK E x₀ r) / 2) * r) • ν
  let m_anc := x₀ - (((1 + betaK E x₀ r) / 2) * r) • ν
  have hp_cap : p_anc ∈ polarCapPos x₀ r (betaK E x₀ r * r) ν := by
    refine ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hνn, mul_one]; nlinarith,
      by rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]; nlinarith⟩
  have hm_cap : m_anc ∈ polarCapNeg x₀ r (betaK E x₀ r * r) ν := by
    refine ⟨by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hνn, mul_one]; nlinarith,
      by rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]; nlinarith⟩
  have hp_in_O : p_anc ∈ Metric.ball x₀ r \ E := by
    refine ⟨hp_cap.1, fun hpE => ?_⟩
    have heq := hsep.1.2; unfold betaKDir at heq
    have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) := by
      refine ⟨r, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
    have hle := le_csSup hbdd ⟨p_anc, ⟨hpE, hp_cap.1⟩, rfl⟩
    have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) = betaK E x₀ r * r := by
      rw [← heq]; field_simp [ne_of_gt hr]
    linarith [le_abs_self (inner ℝ (p_anc - x₀) ν), hp_cap.2]
  have hm_in_O : m_anc ∈ Metric.ball x₀ r \ E := by
    refine ⟨hm_cap.1, fun hmE => ?_⟩
    have heq := hsep.1.2; unfold betaKDir at heq
    have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) := by
      refine ⟨r, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
      exact le_trans (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
    have hle := le_csSup hbdd ⟨m_anc, ⟨hmE, hm_cap.1⟩, rfl⟩
    have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) = betaK E x₀ r * r := by
      rw [← heq]; field_simp [ne_of_gt hr]
    linarith [neg_le_abs (inner ℝ (m_anc - x₀) ν), hm_cap.2]
  have hp_j : JoinedIn (Metric.ball x₀ r \ E) p_anc y :=
    (isPathConnected_of_isOpen_isPreconnected hopen.connectedComponentIn isPreconnected_connectedComponentIn
      (mem_connectedComponentIn hp_in_O) hyp).mono (connectedComponentIn_subset (Metric.ball x₀ r \ E) p_anc)
  have hm_j : JoinedIn (Metric.ball x₀ r \ E) m_anc y :=
    (isPathConnected_of_isOpen_isPreconnected hopen.connectedComponentIn isPreconnected_connectedComponentIn
      (mem_connectedComponentIn hm_in_O) hym).mono (connectedComponentIn_subset (Metric.ball x₀ r \ E) m_anc)
  exact hsep.2.2 _ hp_cap _ hm_cap (hp_j.trans hm_j.symm)

private lemma polarCapPos_isPreconnected {N : ℕ} (x₀ : Euc N) (r d : ℝ) (ν : Euc N) :
    IsPreconnected (polarCapPos x₀ r d ν) := by
  have hconv : Convex ℝ (polarCapPos x₀ r d ν) := by
    intro a ha b hb u v hu hv huv
    refine ⟨(convex_ball x₀ r) ha.1 hb.1 hu hv huv, ?_⟩
    have hre : (u • a + v • b) - x₀ = u • (a - x₀) + v • (b - x₀) := by
      calc (u • a + v • b) - x₀ = (u • a + v • b) - (u + v) • x₀ := by rw [huv, one_smul]
        _ = u • (a - x₀) + v • (b - x₀) := by module
    rw [hre, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : u * d + v * d = d := by rw [← add_mul, huv, one_mul]
    by_cases hu0 : u = 0
    · subst hu0; have hv1 : v = 1 := by linarith
      subst hv1; linarith [hb.2]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      nlinarith [ha.2, hb.2, hu_pos, hv, h1]
  exact hconv.isPreconnected

private lemma polarCapNeg_isPreconnected {N : ℕ} (x₀ : Euc N) (r d : ℝ) (ν : Euc N) :
    IsPreconnected (polarCapNeg x₀ r d ν) := by
  have hconv : Convex ℝ (polarCapNeg x₀ r d ν) := by
    intro a ha b hb u v hu hv huv
    refine ⟨(convex_ball x₀ r) ha.1 hb.1 hu hv huv, ?_⟩
    have hre : (u • a + v • b) - x₀ = u • (a - x₀) + v • (b - x₀) := by
      calc (u • a + v • b) - x₀ = (u • a + v • b) - (u + v) • x₀ := by rw [huv, one_smul]
        _ = u • (a - x₀) + v • (b - x₀) := by module
    rw [hre, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : u * (-d) + v * (-d) = -d := by rw [← add_mul, huv, one_mul]
    by_cases hu0 : u = 0
    · subst hu0; have hv1 : v = 1 := by linarith
      subst hv1; linarith [hb.2]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      nlinarith [ha.2, hb.2, hu_pos, hv, h1]
  exact hconv.isPreconnected

/-- Polar cap inclusions and preconnected-component invariance for `polarCompPos` / `polarCompNeg`
(factored out so `theorem_1_1_main` never unfolds `connectedComponentIn` under local `set`s). -/
private lemma polarComp_cap_and_conn {N : ℕ} (hN : 2 ≤ N)
    {E : Set (Euc N)} {x₀ ν : Euc N} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ E)
    (hsep : SeparatesWith E x₀ r ν) :
    polarCapPos x₀ r (betaK E x₀ r * r) ν ⊆ polarCompPos E x₀ r ν ∧
    polarCapNeg x₀ r (betaK E x₀ r * r) ν ⊆ polarCompNeg E x₀ r ν ∧
    (∀ C : Set (Euc N), IsPreconnected C → C ⊆ Metric.ball x₀ r \ E →
      ∀ p ∈ C, p ∈ polarCompPos E x₀ r ν → C ⊆ polarCompPos E x₀ r ν) ∧
    (∀ C : Set (Euc N), IsPreconnected C → C ⊆ Metric.ball x₀ r \ E →
      ∀ p ∈ C, p ∈ polarCompNeg E x₀ r ν → C ⊆ polarCompNeg E x₀ r ν) := by
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hsep.1.1
  have hβ_nn : 0 ≤ betaK E x₀ r := betaK_nonneg hN hr hx₀
  have hβ_le : betaK E x₀ r ≤ 1 / 2 := hsep.2.1
  have hcap_p : polarCapPos x₀ r (betaK E x₀ r * r) ν ⊆ polarCompPos E x₀ r ν := by
    have hsub_u : polarCapPos x₀ r (betaK E x₀ r * r) ν ⊆ Metric.ball x₀ r \ E := fun y ⟨hyB, hygt⟩ => by
      refine ⟨hyB, fun hyE => ?_⟩
      have heq := hsep.1.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) := by
        refine ⟨r, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _) (by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
      have hle := le_csSup hbdd ⟨y, ⟨hyE, hyB⟩, rfl⟩
      have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) = betaK E x₀ r * r := by
        rw [← heq]; field_simp [ne_of_gt hr]
      linarith [(abs_le.mp (show |inner ℝ (y - x₀) ν| ≤ betaK E x₀ r * r by linarith)).2]
    have hanc : x₀ + (((1 + betaK E x₀ r) / 2) * r) • ν ∈ polarCapPos x₀ r (betaK E x₀ r * r) ν :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; nlinarith only [hβ_nn, hβ_le, hr],
       by rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]; nlinarith only [hβ_nn, hβ_le, hr]⟩
    exact (polarCapPos_isPreconnected _ _ _ _).subset_connectedComponentIn hanc hsub_u
  have hcap_m : polarCapNeg x₀ r (betaK E x₀ r * r) ν ⊆ polarCompNeg E x₀ r ν := by
    have hsub_u : polarCapNeg x₀ r (betaK E x₀ r * r) ν ⊆ Metric.ball x₀ r \ E := fun y ⟨hyB, hygt⟩ => by
      refine ⟨hyB, fun hyE => ?_⟩
      have heq := hsep.1.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) := by
        refine ⟨r, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _) (by rw [hν_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
      have hle := le_csSup hbdd ⟨y, ⟨hyE, hyB⟩, rfl⟩
      have hsup : sSup ((fun q : Euc N => |inner ℝ (q - x₀) ν|) '' (E ∩ Metric.ball x₀ r)) = betaK E x₀ r * r := by
        rw [← heq]; field_simp [ne_of_gt hr]
      linarith [(abs_le.mp (show |inner ℝ (y - x₀) ν| ≤ betaK E x₀ r * r by linarith)).1]
    have hanc : x₀ - (((1 + betaK E x₀ r) / 2) * r) • ν ∈ polarCapNeg x₀ r (betaK E x₀ r * r) ν :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm, mul_one]; nlinarith only [hβ_nn, hβ_le, hr],
       by rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]; nlinarith only [hβ_nn, hβ_le, hr]⟩
    exact (polarCapNeg_isPreconnected _ _ _ _).subset_connectedComponentIn hanc hsub_u
  refine ⟨hcap_p, hcap_m, ?_, ?_⟩
  · intro C hC hCs p hp hpΩ
    rw [polarCompPos] at hpΩ ⊢
    rw [connectedComponentIn_eq hpΩ]
    exact hC.subset_connectedComponentIn hp hCs
  · intro C hC hCs p hp hpΩ
    rw [polarCompNeg] at hpΩ ⊢
    rw [connectedComponentIn_eq hpΩ]
    exact hC.subset_connectedComponentIn hp hCs

/-- Two-phase exhaustion on `B(x₀, r₂ / 2)` via `[LL23]` extension lemma with `δ ≡ 0`. -/
private lemma sec9_two_phase_exhaust {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x₀ ν_r2 : Euc N} {r₂ ε₁ : ℝ}
    (hr₂_pos : 0 < r₂) (hε₁_pos : 0 < ε₁) (hε1_64 : 64 * ε₁ ≤ (10 : ℝ) ^ (-8 : ℤ))
    (hx₀ : x₀ ∈ M.K) (hBr2_sub : Metric.ball x₀ r₂ ⊆ Ω)
    (hh_r2_Ahlf : h.val r₂ ≤ ext.eps_Ahlf)
    (hK_cl_r2 : IsRelClosedIn (M.K ∩ Metric.ball x₀ r₂) (Metric.ball x₀ r₂))
    (hopen_r2 : IsOpen (Metric.ball x₀ r₂ \ (M.K ∩ Metric.ball x₀ r₂)))
    (hsep_Er2 : SeparatesWith (M.K ∩ Metric.ball x₀ r₂) x₀ r₂ ν_r2)
    (hsep_all : ∀ w ∈ M.K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → Separates M.K w t)
    (hβ_all : ∀ w ∈ M.K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → betaK M.K w t ≤ ε₁) :
    Metric.ball x₀ (r₂ / 2) \ M.K =
      (polarCompPos (M.K ∩ Metric.ball x₀ r₂) x₀ r₂ ν_r2 ∪
       polarCompNeg (M.K ∩ Metric.ball x₀ r₂) x₀ r₂ ν_r2) ∩ Metric.ball x₀ (r₂ / 2) := by
  let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  let E_r2 : Set (Euc N) := M.K ∩ Metric.ball x₀ r₂
  let Ωp : Set (Euc N) := polarCompPos E_r2 x₀ r₂ ν_r2
  let Ωm : Set (Euc N) := polarCompNeg E_r2 x₀ r₂ ν_r2
  have hβbil_Er2 : ∀ w ∈ E_r2, ∀ t : ℝ, 0 < t → Metric.ball w t ⊆ Metric.ball x₀ r₂ →
      betaBil E_r2 w t ≤ 4 * ε₁ := fun w hw t ht hsub => by
    have hwt_le : t ≤ r₂ := by
      by_contra hgt; push Not at hgt
      have h1 : w + r₂ • eN ∈ Metric.ball w t := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, heN_norm, mul_one]; exact hgt
      have h2 : w - r₂ • eN ∈ Metric.ball w t := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, heN_norm, mul_one]; exact hgt
      have hd1 := Metric.mem_ball.mp (hsub h1); have hd2 := Metric.mem_ball.mp (hsub h2)
      have htri := dist_triangle (w + r₂ • eN) x₀ (w - r₂ • eN)
      rw [dist_comm x₀, dist_eq_norm] at htri
      have hre : (w + r₂ • eN) - (w - r₂ • eN) = (2 * r₂) • eN := by module
      rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one] at htri; linarith
    have hsep_wt := hsep_all w hw t ht hwt_le
    have hβ_wt := hβ_all w hw t ht hwt_le
    have hd : ∀ u, betaKDir (E_r2 ∩ Metric.ball w t) w t u = betaKDir M.K w t u := fun u => by
      unfold betaKDir; dsimp only [E_r2]; rw [inter_assoc, inter_self, inter_assoc, inter_eq_right.mpr hsub]
    have hb : betaK (E_r2 ∩ Metric.ball w t) w t = betaK M.K w t := by
      unfold betaK; congr 1; ext v; simp only [mem_image]; constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hd]⟩)
    have hsd : Metric.ball w t \ (E_r2 ∩ Metric.ball w t) = Metric.ball w t \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_r2, mem_inter_iff]
      exact ⟨fun ⟨hyB, hnot⟩ => ⟨hyB, fun hyK => hnot ⟨⟨hyK, hsub hyB⟩, hyB⟩⟩, fun ⟨hyB, hnot⟩ => ⟨hyB, fun h => hnot h.1.1⟩⟩
    have h4 := lemma_6_3_bilat_sep hN (E := E_r2 ∩ Metric.ball w t) ht ⟨hw, Metric.mem_ball_self ht⟩
      (by rcases hsep_wt with ⟨u, ⟨h1, h2⟩, h3, h4⟩
          exact ⟨u, ⟨h1, by rw [hd, hb]; exact h2⟩, by rwa [hb], by rw [hb, hsd]; exact h4⟩)
    have hbil_mono : betaBil E_r2 w t ≤ betaBil (E_r2 ∩ Metric.ball w t) w t := by
      unfold betaBil; refine le_csInf ⟨betaBilDir (E_r2 ∩ Metric.ball w t) w t ν_r2, ν_r2, hsep_Er2.1.1, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) ?_
      · rintro _ ⟨v, _, rfl⟩; unfold betaBilDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (le_trans ?_ (le_max_left _ _))
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - w) v|) '' (E_r2 ∩ Metric.ball w t)) := by
          refine ⟨t * ‖v‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg v))
        exact le_trans (abs_nonneg (inner ℝ (w - w) v)) (le_csSup hbdd ⟨w, ⟨hw, Metric.mem_ball_self ht⟩, rfl⟩)
      · unfold betaBilDir; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt ht))
        have hinter_eq : (E_r2 ∩ Metric.ball w t) ∩ Metric.ball w t = E_r2 ∩ Metric.ball w t := by
          rw [inter_assoc, inter_self]
        rw [hinter_eq]
        refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
        have hbdd : BddAbove ((fun y : Euc N => Metric.infDist y (E_r2 ∩ Metric.ball w t)) '' (hyperplane w u ∩ Metric.ball w t)) := by
          refine ⟨t, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (Metric.infDist_le_dist_of_mem ⟨hw, Metric.mem_ball_self ht⟩) (le_of_lt (Metric.mem_ball.mp hy))
        refine csSup_le ⟨Metric.infDist w E_r2, w, ⟨by change inner ℝ (w - w) u = 0; rw [sub_self, inner_zero_left], Metric.mem_ball_self ht⟩, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        exact le_trans (Metric.infDist_le_infDist_of_subset inter_subset_left ⟨w, hw, Metric.mem_ball_self ht⟩) (le_csSup hbdd ⟨y, hy, rfl⟩)
    rw [hb] at h4; linarith
  have hu_ld_r2 : InLD M.u (Metric.ball x₀ r₂ \ E_r2) := by
    have hsub_open : Metric.ball x₀ r₂ \ E_r2 ⊆ Ω \ M.K := fun y ⟨hyB, hyE⟩ => ⟨hBr2_sub hyB, fun hyK => hyE ⟨hyK, hyB⟩⟩
    have hw12 : InW12Loc M.u (Metric.ball x₀ r₂ \ E_r2) := by
      obtain ⟨G, hG, hL2⟩ := M.hu_w12
      refine ⟨G, ⟨hG.1.mono_set hsub_open, fun i j => (hG.2.1 i j).mono_set hsub_open, fun φ hφ i j => ?_⟩,
        fun K hKc hKs => hL2 K hKc (hKs.trans hsub_open)⟩
      have htest : IsSmoothTestFun (Ω \ M.K) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub_open⟩
      have hdiv0 : ∀ y ∉ Metric.ball x₀ r₂ \ E_r2, fderiv ℝ φ y = 0 := fun y hy =>
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hy (hφ.2.2 h)))
            fun w hw => image_eq_zero_of_notMem_tsupport hw)).fderiv
      have hφ0 : ∀ y ∉ Metric.ball x₀ r₂ \ E_r2, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hφ.2.2 h)
      have hL : (∫ y in Metric.ball x₀ r₂ \ E_r2, M.u y i * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
          ∫ y in Ω \ M.K, M.u y i * fderiv ℝ φ y (EuclideanSpace.single j 1) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x₀ r₂ \ E_r2) (fun y hy => by simp [hdiv0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K) (fun y hy => by simp [hdiv0 y (fun h => hy (hsub_open h))])]
      have hR : (∫ y in Metric.ball x₀ r₂ \ E_r2, G y i j * φ y) = ∫ y in Ω \ M.K, G y i j * φ y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x₀ r₂ \ E_r2) (fun y hy => by simp [hφ0 y hy]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω \ M.K) (fun y hy => by simp [hφ0 y (fun h => hy (hsub_open h))])]
      rw [hL, hR]; exact hG.2.2 φ htest i j
    have hint_r2 := ahlfors_integrable_ball hN ext M hr₂_pos hBr2_sub hh_r2_Ahlf
    have hwg := weakGrad_eq_ae_on_open hopen_r2 subset_rfl hsub_open hw12 M.hu_w12 (ae_of_all _ fun _ => rfl)
    have hsd : Metric.ball x₀ r₂ \ E_r2 = Metric.ball x₀ r₂ \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_r2, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h, h1⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩⟩
    refine ⟨hw12, ?_⟩
    rw [hsd]; refine hint_r2.congr_fun_ae ?_; rw [← hsd]
    filter_upwards [hwg] with y hy; simp only [symGrad]; rw [hy]
  have hll_r2 := (ext.ll23_extension_lemma E_r2 x₀ ν_r2 r₂ (r₂ / 2) (10 ^ (-8 : ℤ)) (fun _ => 0) M.u
    hr₂_pos le_rfl (by linarith) (by positivity) le_rfl hK_cl_r2 ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩ hsep_Er2
    (by linarith [hβbil_Er2 x₀ ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩ r₂ hr₂_pos subset_rfl])
    ⟨(LipschitzWith.const 0).weaken (by norm_num : (0 : ℝ≥0) ≤ 1), fun _ _ => ⟨le_rfl, by positivity⟩, fun w hw t ht0 ht4 => by
      have hBwt : Metric.ball w t ⊆ Metric.ball x₀ r₂ := fun y hy => by
        rw [Metric.mem_ball] at hy ⊢; have := Metric.mem_closedBall.mp hw.2; linarith [dist_triangle y w x₀]
      linarith [hβbil_Er2 w hw.1 t ht0 hBwt]⟩ hu_ld_r2).1
  ext y; simp only [Set.mem_sdiff, mem_inter_iff, mem_union]
  constructor
  · rintro ⟨hyB, hyK⟩
    have hnot : y ∉ Metric.ball x₀ (r₂ / 2) \ (E_r2 ∪ Ωp ∪ Ωm) := fun h => by
      have := hll_r2 h; simp [Metric.ball_zero] at this
    have hin : y ∈ E_r2 ∪ Ωp ∪ Ωm := by by_contra hn; exact hnot ⟨hyB, hn⟩
    rcases hin with (hyE | hp) | hm
    · exact absurd hyE.1 hyK
    · exact ⟨Or.inl hp, hyB⟩
    · exact ⟨Or.inr hm, hyB⟩
  · rintro ⟨hp | hm, hyB⟩
    · have hpO : y ∈ Metric.ball x₀ r₂ \ E_r2 := connectedComponentIn_subset (Metric.ball x₀ r₂ \ E_r2) _ hp
      exact ⟨hyB, fun hyK => hpO.2 ⟨hyK, Metric.ball_subset_ball (by linarith) hyB⟩⟩
    · have hmO : y ∈ Metric.ball x₀ r₂ \ E_r2 := connectedComponentIn_subset (Metric.ball x₀ r₂ \ E_r2) _ hm
      exact ⟨hyB, fun hyK => hmO.2 ⟨hyK, Metric.ball_subset_ball (by linarith) hyB⟩⟩

/-- Dyadic cap-chaining giving two-phase volume density and opposite-component polar caps
on every ball `B(z, ρ) ⊆ B(x₀, r₂ / 2)` centered on `K`. -/
private lemma sec9_dens_and_caps {N : ℕ} (hN : 2 ≤ N)
    {K Ωp Ωm : Set (Euc N)} {x₀ ν_r2 : Euc N} {r₂ ε₁ : ℝ}
    (hr₂_pos : 0 < r₂) (hε1_1000 : ε₁ ≤ 1 / 1000)
    (hsep_Er2 : SeparatesWith (K ∩ Metric.ball x₀ r₂) x₀ r₂ ν_r2)
    (hβ_r2 : betaK (K ∩ Metric.ball x₀ r₂) x₀ r₂ ≤ ε₁)
    (hsep_all : ∀ z ∈ K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → Separates K z t)
    (hβ_all : ∀ z ∈ K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → betaK K z t ≤ ε₁)
    (hcap_in_Ωp : polarCapPos x₀ r₂ (betaK (K ∩ Metric.ball x₀ r₂) x₀ r₂ * r₂) ν_r2 ⊆ Ωp)
    (hcap_in_Ωm : polarCapNeg x₀ r₂ (betaK (K ∩ Metric.ball x₀ r₂) x₀ r₂ * r₂) ν_r2 ⊆ Ωm)
    (hconn_p : ∀ C : Set (Euc N), IsPreconnected C → C ⊆ Metric.ball x₀ r₂ \ K → ∀ p ∈ C, p ∈ Ωp → C ⊆ Ωp)
    (hconn_m : ∀ C : Set (Euc N), IsPreconnected C → C ⊆ Metric.ball x₀ r₂ \ K → ∀ p ∈ C, p ∈ Ωm → C ⊆ Ωm) :
    ∀ z ∈ K ∩ Metric.ball x₀ (r₂ / 2), ∀ ρ : ℝ, 0 < ρ →
      Metric.ball z ρ ⊆ Metric.ball x₀ (r₂ / 2) →
      (((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωp ∩ Metric.ball z ρ)).toReal ∧
       ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωm ∩ Metric.ball z ρ)).toReal) ∧
      ∀ νz' : Euc N, SeparatesWith K z ρ νz' →
        (polarCapPos z ρ (betaK K z ρ * ρ) νz' ⊆ Ωp ∧ polarCapNeg z ρ (betaK K z ρ * ρ) νz' ⊆ Ωm) ∨
        (polarCapPos z ρ (betaK K z ρ * ρ) νz' ⊆ Ωm ∧ polarCapNeg z ρ (betaK K z ρ * ρ) νz' ⊆ Ωp) := by
  let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  let c_vol : ℝ := (1 / 4 : ℝ) ^ N * unitBallVol N
  intro z ⟨hzK, hzB⟩ ρ hρ hBzρ
  have hρ_half : ρ ≤ r₂ / 2 := by
    by_contra hgt; push Not at hgt
    have h1 := Metric.mem_ball.mp (hBzρ (show z + (r₂ / 2) • eN ∈ Metric.ball z ρ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]; exact hgt))
    have h2 := Metric.mem_ball.mp (hBzρ (show z - (r₂ / 2) • eN ∈ Metric.ball z ρ by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]; exact hgt))
    have htri := dist_triangle (z + (r₂ / 2) • eN) x₀ (z - (r₂ / 2) • eN)
    rw [dist_comm x₀, dist_eq_norm] at htri
    have hre : (z + (r₂ / 2) • eN) - (z - (r₂ / 2) • eN) = r₂ • eN := by module
    rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, heN_norm, mul_one] at htri; linarith
  have hρ_le : ρ ≤ r₂ := by linarith
  obtain ⟨νz, hsep_z⟩ := hsep_all z ⟨hzK, Metric.ball_subset_ball (by linarith) hzB⟩ ρ hρ hρ_le
  have hνz_norm : ‖νz‖ = 1 := by simpa [Metric.mem_sphere] using hsep_z.1.1
  have hβz_le : betaK K z ρ ≤ ε₁ := hβ_all z ⟨hzK, Metric.ball_subset_ball (by linarith) hzB⟩ ρ hρ hρ_le
  let Bp := Metric.ball (z + (ρ / 2) • νz) (ρ / 4)
  let Bm := Metric.ball (z - (ρ / 2) • νz) (ρ / 4)
  have hBp_cap : Bp ⊆ polarCapPos z ρ (betaK K z ρ * ρ) νz := fun w hw => by
    have hwd : ‖w - (z + (ρ / 2) • νz)‖ < ρ / 4 := by simpa [Bp, Metric.mem_ball, dist_eq_norm] using hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hre : w - z = (w - (z + (ρ / 2) • νz)) + (ρ / 2) • νz := by abel
      have h1 : ‖(ρ / 2) • νz‖ = ρ / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνz_norm, mul_one]
      calc ‖w - z‖ ≤ ‖w - (z + (ρ / 2) • νz)‖ + ‖(ρ / 2) • νz‖ := by rw [hre]; exact norm_add_le _ _
        _ < ρ := by linarith
    · have hre : w - z = (w - (z + (ρ / 2) • νz)) + (ρ / 2) • νz := by abel
      rw [hre, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνz_norm, one_pow, mul_one]
      have h1 : |inner ℝ (w - (z + (ρ / 2) • νz)) νz| < ρ / 4 :=
        lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνz_norm, mul_one]; exact hwd)
      nlinarith [(abs_lt.mp h1).1]
  have hBm_cap : Bm ⊆ polarCapNeg z ρ (betaK K z ρ * ρ) νz := fun w hw => by
    have hwd : ‖w - (z - (ρ / 2) • νz)‖ < ρ / 4 := by simpa [Bm, Metric.mem_ball, dist_eq_norm] using hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hre : w - z = (w - (z - (ρ / 2) • νz)) - (ρ / 2) • νz := by abel
      have h1 : ‖(ρ / 2) • νz‖ = ρ / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνz_norm, mul_one]
      calc ‖w - z‖ ≤ ‖w - (z - (ρ / 2) • νz)‖ + ‖(ρ / 2) • νz‖ := by rw [hre]; exact norm_sub_le _ _
        _ < ρ := by linarith
    · have hre : w - z = (w - (z - (ρ / 2) • νz)) - (ρ / 2) • νz := by abel
      rw [hre, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνz_norm, one_pow, mul_one]
      have h1 : |inner ℝ (w - (z - (ρ / 2) • νz)) νz| < ρ / 4 :=
        lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνz_norm, mul_one]; exact hwd)
      nlinarith [(abs_lt.mp h1).2]
  have hcap_all : ∀ νz' : Euc N, SeparatesWith K z ρ νz' →
      (polarCapPos z ρ (betaK K z ρ * ρ) νz' ⊆ Ωp ∧ polarCapNeg z ρ (betaK K z ρ * ρ) νz' ⊆ Ωm) ∨
      (polarCapPos z ρ (betaK K z ρ * ρ) νz' ⊆ Ωm ∧ polarCapNeg z ρ (betaK K z ρ * ρ) νz' ⊆ Ωp) := by
    have hchain : ∀ (k : ℕ) (t : ℝ), 0 < t → t ≤ r₂ / 2 → (r₂ / 4) / (2 : ℝ) ^ k ≤ t →
        ∀ (νt : Euc N), SeparatesWith K z t νt →
          (polarCapPos z t (betaK K z t * t) νt ⊆ Ωp ∧ polarCapNeg z t (betaK K z t * t) νt ⊆ Ωm) ∨
          (polarCapPos z t (betaK K z t * t) νt ⊆ Ωm ∧ polarCapNeg z t (betaK K z t * t) νt ⊆ Ωp) := by
      intro k; induction k with
      | zero =>
        intro t ht ht_hi ht_lo νt hsep_t
        rw [pow_zero, div_one] at ht_lo
        have hνt_norm : ‖νt‖ = 1 := by simpa [Metric.mem_sphere] using hsep_t.1.1
        have hν2_norm : ‖ν_r2‖ = 1 := by simpa [Metric.mem_sphere] using hsep_Er2.1.1
        have hβt : betaK K z t ≤ ε₁ := hβ_all z ⟨hzK, Metric.ball_subset_ball (by linarith) hzB⟩ t ht (by linarith)
        let sgn : ℝ := if 0 ≤ inner ℝ νt ν_r2 then 1 else -1
        have hsgn_dot : 0 ≤ inner ℝ νt (sgn • ν_r2) := by
          dsimp only [sgn]; split_ifs with h; simpa using h; rw [inner_smul_right]; linarith
        have hs_sq : ‖sgn • ν_r2‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, hν2_norm, show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, mul_one]
        have hsum_sq : (2 : ℝ) ≤ ‖νt + sgn • ν_r2‖ ^ 2 := by rw [norm_add_sq_real, hνt_norm, hs_sq]; linarith
        have hsum_pos : 0 < ‖νt + sgn • ν_r2‖ := by nlinarith [norm_nonneg (νt + sgn • ν_r2)]
        let w : Euc N := ‖νt + sgn • ν_r2‖⁻¹ • (νt + sgn • ν_r2)
        have hw_norm : ‖w‖ = 1 := by
          dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum_pos), inv_mul_cancel₀ (ne_of_gt hsum_pos)]
        have hw_dot1 : 1 / 2 ≤ inner ℝ w νt := by
          have h1 : inner ℝ (νt + sgn • ν_r2) νt = 1 + inner ℝ νt (sgn • ν_r2) := by
            rw [inner_add_left, real_inner_self_eq_norm_sq, hνt_norm, real_inner_comm]; ring
          have h2 : ‖νt + sgn • ν_r2‖ ^ 2 = 2 * (1 + inner ℝ νt (sgn • ν_r2)) := by rw [norm_add_sq_real, hνt_norm, hs_sq]; ring
          have hd : inner ℝ w νt = ‖νt + sgn • ν_r2‖ / 2 := by
            dsimp only [w]; rw [real_inner_smul_left, h1, show 1 + inner ℝ νt (sgn • ν_r2) = ‖νt + sgn • ν_r2‖ ^ 2 / 2 by linarith]
            field_simp [ne_of_gt hsum_pos]
          rw [hd]; nlinarith [hsum_sq]
        have hw_dot2 : 1 / 2 ≤ inner ℝ w (sgn • ν_r2) := by
          have h1 : inner ℝ (νt + sgn • ν_r2) (sgn • ν_r2) = inner ℝ νt (sgn • ν_r2) + 1 := by
            rw [inner_add_left, real_inner_self_eq_norm_sq, hs_sq]; ring
          have h2 : ‖νt + sgn • ν_r2‖ ^ 2 = 2 * (1 + inner ℝ νt (sgn • ν_r2)) := by rw [norm_add_sq_real, hνt_norm, hs_sq]; ring
          have hd : inner ℝ w (sgn • ν_r2) = ‖νt + sgn • ν_r2‖ / 2 := by
            dsimp only [w]; rw [real_inner_smul_left, h1, show inner ℝ νt (sgn • ν_r2) + 1 = ‖νt + sgn • ν_r2‖ ^ 2 / 2 by linarith]
            field_simp [ne_of_gt hsum_pos]
          rw [hd]; nlinarith [hsum_sq]
        have hz_slab : |inner ℝ (z - x₀) ν_r2| ≤ betaK (K ∩ Metric.ball x₀ r₂) x₀ r₂ * r₂ := by
          have heq := hsep_Er2.1.2; unfold betaKDir at heq
          have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) ν_r2|) '' ((K ∩ Metric.ball x₀ r₂) ∩ Metric.ball x₀ r₂)) := by
            refine ⟨r₂, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
            exact le_trans (abs_real_inner_le_norm _ _) (by rw [hν2_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy))
          have hle := le_csSup hbdd ⟨z, ⟨⟨hzK, Metric.ball_subset_ball (by linarith) hzB⟩, Metric.ball_subset_ball (by linarith) hzB⟩, rfl⟩
          have hsup : sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν_r2|) '' ((K ∩ Metric.ball x₀ r₂) ∩ Metric.ball x₀ r₂)) =
              betaK (K ∩ Metric.ball x₀ r₂) x₀ r₂ * r₂ := by
            rw [← heq]; field_simp [ne_of_gt hr₂_pos]
          linarith
        have hBzt_r2 : Metric.ball z t ⊆ Metric.ball x₀ r₂ := fun y hy => by
          rw [Metric.mem_ball] at hy ⊢; have := Metric.mem_ball.mp hzB; linarith [dist_triangle y z x₀]
        have hsub_p : polarCapPos z t (betaK K z t * t) νt ⊆ Metric.ball x₀ r₂ \ K := fun y ⟨hyB, hygt⟩ => by
          refine ⟨hBzt_r2 hyB, fun hyK => ?_⟩
          have heq := hsep_t.1.2; unfold betaKDir at heq
          have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) := by
            refine ⟨t, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
            exact le_trans (abs_real_inner_le_norm _ _) (by rw [hνt_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
          have hle := le_csSup hbdd ⟨y, ⟨hyK, hyB⟩, rfl⟩
          have hsup : sSup ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) = betaK K z t * t := by
            rw [← heq]; field_simp [ne_of_gt ht]
          linarith [(abs_le.mp (show |inner ℝ (y - z) νt| ≤ betaK K z t * t by linarith)).2]
        have hsub_m : polarCapNeg z t (betaK K z t * t) νt ⊆ Metric.ball x₀ r₂ \ K := fun y ⟨hyB, hygt⟩ => by
          refine ⟨hBzt_r2 hyB, fun hyK => ?_⟩
          have heq := hsep_t.1.2; unfold betaKDir at heq
          have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) := by
            refine ⟨t, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
            exact le_trans (abs_real_inner_le_norm _ _) (by rw [hνt_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
          have hle := le_csSup hbdd ⟨y, ⟨hyK, hyB⟩, rfl⟩
          have hsup : sSup ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) = betaK K z t * t := by
            rw [← heq]; field_simp [ne_of_gt ht]
          linarith [(abs_le.mp (show |inner ℝ (y - z) νt| ≤ betaK K z t * t by linarith)).1]
        have hp_in_p : z + (t / 2) • w ∈ polarCapPos z t (betaK K z t * t) νt :=
          ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith,
           by rw [add_sub_cancel_left, real_inner_smul_left]; nlinarith⟩
        have hm_in_m : z - (t / 2) • w ∈ polarCapNeg z t (betaK K z t * t) νt :=
          ⟨by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith,
           by rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]; nlinarith⟩
        dsimp only [sgn] at hw_dot2; split_ifs at hw_dot2 with hsgn_pos
        · rw [one_smul] at hw_dot2
          refine Or.inl ⟨hconn_p _ (polarCapPos_isPreconnected _ _ _ _) hsub_p _ hp_in_p (hcap_in_Ωp ⟨hBzt_r2 hp_in_p.1, ?_⟩),
            hconn_m _ (polarCapNeg_isPreconnected _ _ _ _) hsub_m _ hm_in_m (hcap_in_Ωm ⟨hBzt_r2 hm_in_m.1, ?_⟩)⟩
          · have hre : (z + (t / 2) • w) - x₀ = (z - x₀) + (t / 2) • w := by abel
            rw [hre, inner_add_left, real_inner_smul_left]; nlinarith [(abs_le.mp hz_slab).1]
          · have hre : (z - (t / 2) • w) - x₀ = (z - x₀) - (t / 2) • w := by abel
            rw [hre, inner_sub_left, real_inner_smul_left]; nlinarith [(abs_le.mp hz_slab).2]
        · rw [neg_one_smul, inner_neg_right] at hw_dot2
          refine Or.inr ⟨hconn_m _ (polarCapPos_isPreconnected _ _ _ _) hsub_p _ hp_in_p (hcap_in_Ωm ⟨hBzt_r2 hp_in_p.1, ?_⟩),
            hconn_p _ (polarCapNeg_isPreconnected _ _ _ _) hsub_m _ hm_in_m (hcap_in_Ωp ⟨hBzt_r2 hm_in_m.1, ?_⟩)⟩
          · have hre : (z + (t / 2) • w) - x₀ = (z - x₀) + (t / 2) • w := by abel
            rw [hre, inner_add_left, real_inner_smul_left]; nlinarith [(abs_le.mp hz_slab).2]
          · have hre : (z - (t / 2) • w) - x₀ = (z - x₀) - (t / 2) • w := by abel
            rw [hre, inner_sub_left, real_inner_smul_left]; nlinarith [(abs_le.mp hz_slab).1]
      | succ k ih =>
        intro t ht ht_hi ht_lo νt hsep_t
        by_cases h2t : 2 * t ≤ r₂ / 2
        · obtain ⟨ν2, hsep_2⟩ := hsep_all z ⟨hzK, Metric.ball_subset_ball (by linarith) hzB⟩ (2 * t) (by positivity) (by linarith)
          have hih := ih (2 * t) (by positivity) h2t (by rw [pow_succ, ← div_div] at ht_lo; linarith) ν2 hsep_2
          have hνt_norm : ‖νt‖ = 1 := by simpa [Metric.mem_sphere] using hsep_t.1.1
          have hν2_norm : ‖ν2‖ = 1 := by simpa [Metric.mem_sphere] using hsep_2.1.1
          have hβt : betaK K z t ≤ ε₁ := hβ_all z ⟨hzK, Metric.ball_subset_ball (by linarith) hzB⟩ t ht (by linarith)
          have hβ2 : betaK K z (2 * t) ≤ ε₁ := hβ_all z ⟨hzK, Metric.ball_subset_ball (by linarith) hzB⟩ (2 * t) (by positivity) (by linarith)
          let sgn : ℝ := if 0 ≤ inner ℝ νt ν2 then 1 else -1
          have hsgn_dot : 0 ≤ inner ℝ νt (sgn • ν2) := by
            dsimp only [sgn]; split_ifs with h; simpa using h; rw [inner_smul_right]; linarith
          have hs_sq : ‖sgn • ν2‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, hν2_norm, show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, mul_one]
          have hsum_sq : (2 : ℝ) ≤ ‖νt + sgn • ν2‖ ^ 2 := by rw [norm_add_sq_real, hνt_norm, hs_sq]; linarith
          have hsum_pos : 0 < ‖νt + sgn • ν2‖ := by nlinarith only [hsum_sq, norm_nonneg (νt + sgn • ν2)]
          let w : Euc N := ‖νt + sgn • ν2‖⁻¹ • (νt + sgn • ν2)
          have hw_norm : ‖w‖ = 1 := by
            dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum_pos), inv_mul_cancel₀ (ne_of_gt hsum_pos)]
          have hw_dot1 : 1 / 2 ≤ inner ℝ w νt := by
            have h1 : inner ℝ (νt + sgn • ν2) νt = 1 + inner ℝ νt (sgn • ν2) := by
              rw [inner_add_left, real_inner_self_eq_norm_sq, hνt_norm, real_inner_comm]; ring
            have h2 : ‖νt + sgn • ν2‖ ^ 2 = 2 * (1 + inner ℝ νt (sgn • ν2)) := by rw [norm_add_sq_real, hνt_norm, hs_sq]; ring
            have hd : inner ℝ w νt = ‖νt + sgn • ν2‖ / 2 := by
              dsimp only [w]; rw [real_inner_smul_left, h1, show 1 + inner ℝ νt (sgn • ν2) = ‖νt + sgn • ν2‖ ^ 2 / 2 by linarith only [h2]]
              field_simp [ne_of_gt hsum_pos]
            rw [hd]; nlinarith only [hsum_sq, hsum_pos]
          have hw_dot2 : 1 / 2 ≤ inner ℝ w (sgn • ν2) := by
            have h1 : inner ℝ (νt + sgn • ν2) (sgn • ν2) = inner ℝ νt (sgn • ν2) + 1 := by
              rw [inner_add_left, real_inner_self_eq_norm_sq, hs_sq]; ring
            have h2 : ‖νt + sgn • ν2‖ ^ 2 = 2 * (1 + inner ℝ νt (sgn • ν2)) := by rw [norm_add_sq_real, hνt_norm, hs_sq]; ring
            have hd : inner ℝ w (sgn • ν2) = ‖νt + sgn • ν2‖ / 2 := by
              dsimp only [w]; rw [real_inner_smul_left, h1, show inner ℝ νt (sgn • ν2) + 1 = ‖νt + sgn • ν2‖ ^ 2 / 2 by linarith only [h2]]
              field_simp [ne_of_gt hsum_pos]
            rw [hd]; nlinarith only [hsum_sq, hsum_pos]
          have hBzt_r2 : Metric.ball z t ⊆ Metric.ball x₀ r₂ := fun y hy => by
            rw [Metric.mem_ball] at hy ⊢; have := Metric.mem_ball.mp hzB; linarith [dist_triangle y z x₀]
          have hsub_p : polarCapPos z t (betaK K z t * t) νt ⊆ Metric.ball x₀ r₂ \ K := fun y ⟨hyB, hygt⟩ => by
            refine ⟨hBzt_r2 hyB, fun hyK => ?_⟩
            have heq := hsep_t.1.2; unfold betaKDir at heq
            have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) := by
              refine ⟨t, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
              exact le_trans (abs_real_inner_le_norm _ _) (by rw [hνt_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
            have hle := le_csSup hbdd ⟨y, ⟨hyK, hyB⟩, rfl⟩
            have hsup : sSup ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) = betaK K z t * t := by
              rw [← heq]; field_simp [ne_of_gt ht]
            linarith only [hle, hsup, hygt, (abs_le.mp (show |inner ℝ (y - z) νt| ≤ betaK K z t * t by linarith only [hle, hsup])).2]
          have hsub_m : polarCapNeg z t (betaK K z t * t) νt ⊆ Metric.ball x₀ r₂ \ K := fun y ⟨hyB, hygt⟩ => by
            refine ⟨hBzt_r2 hyB, fun hyK => ?_⟩
            have heq := hsep_t.1.2; unfold betaKDir at heq
            have hbdd : BddAbove ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) := by
              refine ⟨t, ?_⟩; rintro _ ⟨q, ⟨_, hq⟩, rfl⟩
              exact le_trans (abs_real_inner_le_norm _ _) (by rw [hνt_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
            have hle := le_csSup hbdd ⟨y, ⟨hyK, hyB⟩, rfl⟩
            have hsup : sSup ((fun q : Euc N => |inner ℝ (q - z) νt|) '' (K ∩ Metric.ball z t)) = betaK K z t * t := by
              rw [← heq]; field_simp [ne_of_gt ht]
            linarith only [hle, hsup, hygt, (abs_le.mp (show |inner ℝ (y - z) νt| ≤ betaK K z t * t by linarith only [hle, hsup])).1]
          have hp_in_p : z + (t / 2) • w ∈ polarCapPos z t (betaK K z t * t) νt :=
            ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith only [ht],
             by rw [add_sub_cancel_left, real_inner_smul_left]; nlinarith only [hw_dot1, hβt, hε1_1000, ht]⟩
          have hm_in_m : z - (t / 2) • w ∈ polarCapNeg z t (betaK K z t * t) νt :=
            ⟨by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith only [ht],
             by rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]; nlinarith only [hw_dot1, hβt, hε1_1000, ht]⟩
          dsimp only [sgn] at hw_dot2; split_ifs at hw_dot2 with hsgn_pos
          · rw [one_smul] at hw_dot2
            have hp2 : z + (t / 2) • w ∈ polarCapPos z (2 * t) (betaK K z (2 * t) * (2 * t)) ν2 :=
              ⟨Metric.ball_subset_ball (by linarith only [ht]) hp_in_p.1,
               by rw [add_sub_cancel_left, real_inner_smul_left]; nlinarith only [hw_dot2, hβ2, hε1_1000, ht]⟩
            have hm2 : z - (t / 2) • w ∈ polarCapNeg z (2 * t) (betaK K z (2 * t) * (2 * t)) ν2 :=
              ⟨Metric.ball_subset_ball (by linarith only [ht]) hm_in_m.1,
               by rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]; nlinarith only [hw_dot2, hβ2, hε1_1000, ht]⟩
            rcases hih with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hconn_p _ (polarCapPos_isPreconnected _ _ _ _) hsub_p _ hp_in_p (h1 hp2),
                hconn_m _ (polarCapNeg_isPreconnected _ _ _ _) hsub_m _ hm_in_m (h2 hm2)⟩
            · exact Or.inr ⟨hconn_m _ (polarCapPos_isPreconnected _ _ _ _) hsub_p _ hp_in_p (h1 hp2),
                hconn_p _ (polarCapNeg_isPreconnected _ _ _ _) hsub_m _ hm_in_m (h2 hm2)⟩
          · rw [neg_one_smul, inner_neg_right] at hw_dot2
            have hp2 : z + (t / 2) • w ∈ polarCapNeg z (2 * t) (betaK K z (2 * t) * (2 * t)) ν2 :=
              ⟨Metric.ball_subset_ball (by linarith only [ht]) hp_in_p.1,
               by rw [add_sub_cancel_left, real_inner_smul_left]; nlinarith only [hw_dot2, hβ2, hε1_1000, ht]⟩
            have hm2 : z - (t / 2) • w ∈ polarCapPos z (2 * t) (betaK K z (2 * t) * (2 * t)) ν2 :=
              ⟨Metric.ball_subset_ball (by linarith only [ht]) hm_in_m.1,
               by rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]; nlinarith only [hw_dot2, hβ2, hε1_1000, ht]⟩
            rcases hih with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨hconn_m _ (polarCapPos_isPreconnected _ _ _ _) hsub_p _ hp_in_p (h2 hp2),
                hconn_p _ (polarCapNeg_isPreconnected _ _ _ _) hsub_m _ hm_in_m (h1 hm2)⟩
            · exact Or.inl ⟨hconn_p _ (polarCapPos_isPreconnected _ _ _ _) hsub_p _ hp_in_p (h2 hp2),
                hconn_m _ (polarCapNeg_isPreconnected _ _ _ _) hsub_m _ hm_in_m (h1 hm2)⟩
        · push Not at h2t
          exact ih t ht ht_hi (by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have h2 : (r₂ / 4) / (2 : ℝ) ^ k ≤ r₂ / 4 := div_le_self (by positivity) h1
            linarith) νt hsep_t
    have hlim0 : Tendsto (fun k : ℕ => (r₂ / 4) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      have : (fun k : ℕ => (r₂ / 4) / (2 : ℝ) ^ k) = fun k => (r₂ / 4) * (1 / 2 : ℝ) ^ k :=
        funext fun k => by rw [one_div_pow, one_div, div_eq_mul_inv]
      rw [this]; simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (r₂ / 4)
    obtain ⟨k, hk⟩ := (hlim0.eventually (gt_mem_nhds hρ)).exists
    intro νz' hsep_z'
    exact hchain k ρ hρ hρ_half (le_of_lt hk) νz' hsep_z'
  have hcap_opp : (Bp ⊆ Ωp ∧ Bm ⊆ Ωm) ∨ (Bp ⊆ Ωm ∧ Bm ⊆ Ωp) := by
    rcases hcap_all νz hsep_z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hBp_cap.trans h1, hBm_cap.trans h2⟩
    · exact Or.inr ⟨hBp_cap.trans h1, hBm_cap.trans h2⟩
  have hvol_B : ∀ c_pt : Euc N, (volume (Metric.ball c_pt (ρ / 4))).toReal = c_vol * ρ ^ N := fun c_pt => by
    rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < ρ / 4), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
      show ρ / 4 = (1 / 4) * ρ by ring, mul_pow]
    have hN0 : N ≠ 0 := by omega
    dsimp only [c_vol]; unfold unitBallVol; simp only [hN0, ↓reduceIte]; ring
  have hBp_in : Bp ⊆ Metric.ball z ρ := fun w hw => (hBp_cap hw).1
  have hBm_in : Bm ⊆ Metric.ball z ρ := fun w hw => (hBm_cap hw).1
  refine ⟨?_, hcap_all⟩
  rcases hcap_opp with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · refine ⟨?_, ?_⟩
    · rw [← hvol_B (z + (ρ / 2) • νz)]
      exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
        (measure_mono fun w hw => ⟨hp hw, hBp_in hw⟩)
    · rw [← hvol_B (z - (ρ / 2) • νz)]
      exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
        (measure_mono fun w hw => ⟨hm hw, hBm_in hw⟩)
  · refine ⟨?_, ?_⟩
    · rw [← hvol_B (z - (ρ / 2) • νz)]
      exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
        (measure_mono fun w hw => ⟨hm hw, hBm_in hw⟩)
    · rw [← hvol_B (z + (ρ / 2) • νz)]
      exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
        (measure_mono fun w hw => ⟨hp hw, hBp_in hw⟩)

/-- Federer finite-perimeter identity on `B(x₀, r₂ / 2)` from two-phase volume density. -/
private lemma sec9_federer_perim_eq {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K Ωp Ωm : Set (Euc N)} {x₀ : Euc N} {r₂ : ℝ}
    (hr₂_pos : 0 < r₂)
    (hΩp_open : IsOpen Ωp) (hΩm_open : IsOpen Ωm) (hΩ_disj : Disjoint Ωp Ωm)
    (hΩ_cov_half : Metric.ball x₀ (r₂ / 2) \ K = (Ωp ∪ Ωm) ∩ Metric.ball x₀ (r₂ / 2))
    (hK_fin_r2 : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₂) < ⊤)
    (hdens_half : ∀ z ∈ K ∩ Metric.ball x₀ (r₂ / 2), ∀ ρ : ℝ, 0 < ρ →
      Metric.ball z ρ ⊆ Metric.ball x₀ (r₂ / 2) →
      ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωp ∩ Metric.ball z ρ)).toReal ∧
      ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωm ∩ Metric.ball z ρ)).toReal) :
    hausdorffEuc (N - 1) ((K \ reducedBoundary Ωp) ∩ Metric.ball x₀ (r₂ / 2)) = 0 ∧
    ∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball x₀ (r₂ / 2) →
      perimeter Ωp V = hausdorffEuc (N - 1) (K ∩ V) := by
  have hvolN_pos : 0 < unitBallVol N := by
    have hN0 : N ≠ 0 := by omega
    unfold unitBallVol; simp only [hN0, ↓reduceIte]
    exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)) (ne_of_lt measure_ball_lt_top)
  have hess_eq : essentialBoundary Ωp ∩ Metric.ball x₀ (r₂ / 2) = K ∩ Metric.ball x₀ (r₂ / 2) := by
    ext z; simp only [mem_inter_iff, essentialBoundary, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hzB⟩
      refine ⟨?_, hzB⟩
      by_contra hzNotK
      have hmem_cov : z ∈ Metric.ball x₀ (r₂ / 2) \ K := ⟨hzB, hzNotK⟩
      rw [hΩ_cov_half] at hmem_cov
      rcases hmem_cov.1 with hzΩp | hzΩm
      · apply h2; obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩp_open z hzΩp
        unfold HasDensityZero
        exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => by
          have hemp : Ωpᶜ ∩ Metric.ball z t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ =>
            hw1 (hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw2))
          simp [hemp])
      · apply h1; obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hΩm_open z hzΩm
        unfold HasDensityZero
        exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ⟨_, htδ⟩ => by
          have hemp : Ωp ∩ Metric.ball z t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ =>
            Set.disjoint_left.mp hΩ_disj hw1 (hBδ (Metric.ball_subset_ball (le_of_lt htδ) hw2))
          simp [hemp])
    · rintro ⟨hzK, hzB⟩
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
      refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, hzB⟩
      · obtain ⟨t, ⟨hlt, ⟨ht0, htδ⟩⟩, _⟩ := (((h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
          (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
        have hd := (hdens_half z ⟨hzK, hzB⟩ t ht0 ((Metric.ball_subset_ball htδ).trans hBδ)).1
        have hvol_t : (volume (Metric.ball z t)).toReal = unitBallVol N * t ^ N := by
          rw [Measure.addHaar_ball_of_pos volume _ ht0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            finrank_euclideanSpace_fin]
          have hN0 : N ≠ 0 := by omega
          unfold unitBallVol; simp only [hN0, ↓reduceIte]; ring
        rw [hvol_t, div_lt_iff₀ (by positivity)] at hlt; nlinarith
      · obtain ⟨t, ⟨hlt, ⟨ht0, htδ⟩⟩, _⟩ := (((h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4) ^ N))).and
          (Ioc_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
        have hd := (hdens_half z ⟨hzK, hzB⟩ t ht0 ((Metric.ball_subset_ball htδ).trans hBδ)).2
        have hsub : Ωm ∩ Metric.ball z t ⊆ Ωpᶜ ∩ Metric.ball z t := fun w ⟨hwm, hwB⟩ => ⟨Set.disjoint_right.mp hΩ_disj hwm, hwB⟩
        have hle : (volume (Ωm ∩ Metric.ball z t)).toReal ≤ (volume (Ωpᶜ ∩ Metric.ball z t)).toReal :=
          ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right) measure_ball_lt_top))
            (measure_mono (μ := volume) hsub)
        have hvol_t : (volume (Metric.ball z t)).toReal = unitBallVol N * t ^ N := by
          rw [Measure.addHaar_ball_of_pos volume _ ht0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            finrank_euclideanSpace_fin]
          have hN0 : N ≠ 0 := by omega
          unfold unitBallVol; simp only [hN0, ↓reduceIte]; ring
        rw [hvol_t, div_lt_iff₀ (by positivity)] at hlt; nlinarith
  have hfed_half := ext.afp00_federer_perim Ωp (Metric.ball x₀ (r₂ / 2)) Metric.isOpen_ball hΩp_open.measurableSet
    (by rw [hess_eq]; exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K (Metric.ball_subset_ball (by linarith)))) hK_fin_r2)
  have hK_red_null_half : hausdorffEuc (N - 1) ((K \ reducedBoundary Ωp) ∩ Metric.ball x₀ (r₂ / 2)) = 0 := by
    have heq : (K \ reducedBoundary Ωp) ∩ Metric.ball x₀ (r₂ / 2) =
        (essentialBoundary Ωp \ reducedBoundary Ωp) ∩ Metric.ball x₀ (r₂ / 2) := by
      ext z; simp only [mem_inter_iff, Set.mem_sdiff]
      have h1 := Set.ext_iff.mp hess_eq z; simp only [mem_inter_iff] at h1
      tauto
    rw [heq]; exact hfed_half.2
  refine ⟨hK_red_null_half, ?_⟩
  intro V hV hVsub
  have hessV : essentialBoundary Ωp ∩ V = K ∩ V := by
    ext z; simp only [mem_inter_iff]
    have h1 := Set.ext_iff.mp hess_eq z; simp only [mem_inter_iff] at h1
    exact ⟨fun ⟨h, hzV⟩ => ⟨(h1.mp ⟨h, hVsub hzV⟩).1, hzV⟩, fun ⟨h, hzV⟩ => ⟨(h1.mpr ⟨h, hVsub hzV⟩).1, hzV⟩⟩
  have hfedV := ext.afp00_federer_perim Ωp V hV hΩp_open.measurableSet
    (by rw [hessV]; exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K (hVsub.trans (Metric.ball_subset_ball (by linarith))))) hK_fin_r2)
  rw [hfedV.1]
  have hsub : reducedBoundary Ωp ∩ V ⊆ K ∩ V := fun z ⟨hzR, hzV⟩ => by
    have hz_ess : z ∈ essentialBoundary Ωp ∩ V := by
      refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, hzV⟩ <;> (
        rcases hzR with ⟨ν, hν1, hν2⟩; have hνn : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν1
        obtain ⟨t, hlt, ht0⟩ := (((h0.add hν2).eventually (gt_mem_nhds (show (0 : ℝ) + 0 < (1 / 4) ^ N by rw [add_zero]; positivity))).and
          self_mem_nhdsWithin).exists
        have hvol_pos : 0 < (volume (Metric.ball z t)).toReal :=
          ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume z ht0)) (ne_of_lt measure_ball_lt_top))
      · have hsub1 : Metric.ball (z + (t / 2) • ν) (t / 4) ⊆
            (Ωp ∩ Metric.ball z t) ∪ (symmDiff Ωp { w | 0 < inner ℝ (w - z) ν } ∩ Metric.ball z t) := fun w hw => by
          have hwd : ‖w - (z + (t / 2) • ν)‖ < t / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hwB : w ∈ Metric.ball z t := by
            rw [Metric.mem_ball, dist_eq_norm]; have hre : w - z = (w - (z + (t / 2) • ν)) + (t / 2) • ν := by abel
            have h1 : ‖(t / 2) • ν‖ = t / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνn, mul_one]
            calc ‖w - z‖ ≤ ‖w - (z + (t / 2) • ν)‖ + ‖(t / 2) • ν‖ := by rw [hre]; exact norm_add_le _ _
              _ < t := by linarith
          have hw_pos : 0 < inner ℝ (w - z) ν := by
            have hre : w - z = (w - (z + (t / 2) • ν)) + (t / 2) • ν := by abel
            rw [hre, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]
            have h1 : |inner ℝ (w - (z + (t / 2) • ν)) ν| < t / 4 := lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact hwd)
            linarith [(abs_lt.mp h1).1]
          by_cases hwΩ : w ∈ Ωp; exact Or.inl ⟨hwΩ, hwB⟩; exact Or.inr ⟨Or.inr ⟨hw_pos, hwΩ⟩, hwB⟩
        have hvol_sm : (volume (Metric.ball (z + (t / 2) • ν) (t / 4))).toReal = (1 / 4 : ℝ) ^ N * (volume (Metric.ball z t)).toReal := by
          rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < t / 4), Measure.addHaar_ball_of_pos volume _ ht0,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
            finrank_euclideanSpace_fin, show t / 4 = (1 / 4) * t by ring, mul_pow]; ring
        have hf1 : volume (Ωp ∩ Metric.ball z t) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
        have hf2 : volume (symmDiff Ωp { w | 0 < inner ℝ (w - z) ν } ∩ Metric.ball z t) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
        have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (le_trans (measure_mono hsub1) (measure_union_le _ _))
        rw [ENNReal.toReal_add hf1 hf2, hvol_sm] at hle; rw [← add_div, div_lt_iff₀ hvol_pos] at hlt; linarith
      · have hsub1 : Metric.ball (z - (t / 2) • ν) (t / 4) ⊆
            (Ωpᶜ ∩ Metric.ball z t) ∪ (symmDiff Ωp { w | 0 < inner ℝ (w - z) ν } ∩ Metric.ball z t) := fun w hw => by
          have hwd : ‖w - (z - (t / 2) • ν)‖ < t / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have hwB : w ∈ Metric.ball z t := by
            rw [Metric.mem_ball, dist_eq_norm]; have hre : w - z = (w - (z - (t / 2) • ν)) - (t / 2) • ν := by abel
            have h1 : ‖(t / 2) • ν‖ = t / 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνn, mul_one]
            calc ‖w - z‖ ≤ ‖w - (z - (t / 2) • ν)‖ + ‖(t / 2) • ν‖ := by rw [hre]; exact norm_sub_le _ _
              _ < t := by linarith
          have hw_neg : inner ℝ (w - z) ν < 0 := by
            have hre : w - z = (w - (z - (t / 2) • ν)) - (t / 2) • ν := by abel
            rw [hre, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνn, one_pow, mul_one]
            have h1 : |inner ℝ (w - (z - (t / 2) • ν)) ν| < t / 4 := lt_of_le_of_lt (abs_real_inner_le_norm _ _) (by rw [hνn, mul_one]; exact hwd)
            linarith [(abs_lt.mp h1).2]
          by_cases hwΩ : w ∈ Ωp; exact Or.inr ⟨Or.inl ⟨hwΩ, by simpa using le_of_lt hw_neg⟩, hwB⟩; exact Or.inl ⟨hwΩ, hwB⟩
        have hvol_sm : (volume (Metric.ball (z - (t / 2) • ν) (t / 4))).toReal = (1 / 4 : ℝ) ^ N * (volume (Metric.ball z t)).toReal := by
          rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < t / 4), Measure.addHaar_ball_of_pos volume _ ht0,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
            finrank_euclideanSpace_fin, show t / 4 = (1 / 4) * t by ring, mul_pow]; ring
        have hf1 : volume (Ωpᶜ ∩ Metric.ball z t) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
        have hf2 : volume (symmDiff Ωp { w | 0 < inner ℝ (w - z) ν } ∩ Metric.ball z t) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top)
        have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (le_trans (measure_mono hsub1) (measure_union_le _ _))
        rw [ENNReal.toReal_add hf1 hf2, hvol_sm] at hle; rw [← add_div, div_lt_iff₀ hvol_pos] at hlt; linarith
    rwa [hessV] at hz_ess
  have hdiff0 : hausdorffEuc (N - 1) ((K ∩ V) \ (reducedBoundary Ωp ∩ V)) = 0 :=
    measure_mono_null (show (K ∩ V) \ (reducedBoundary Ωp ∩ V) ⊆ (K \ reducedBoundary Ωp) ∩ Metric.ball x₀ (r₂ / 2) from
      fun z ⟨⟨hzK, hzV⟩, hnot⟩ => ⟨⟨hzK, fun hR => hnot ⟨hR, hzV⟩⟩, hVsub hzV⟩) hK_red_null_half
  exact le_antisymm (measure_mono hsub) (by
    have hcov : K ∩ V ⊆ (reducedBoundary Ωp ∩ V) ∪ ((K ∩ V) \ (reducedBoundary Ωp ∩ V)) := fun z hz => by
      by_cases hR : z ∈ reducedBoundary Ωp ∩ V; exact Or.inl hR; exact Or.inr ⟨hz, hR⟩
    calc hausdorffEuc (N - 1) (K ∩ V)
        ≤ hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ V) + hausdorffEuc (N - 1) ((K ∩ V) \ (reducedBoundary Ωp ∩ V)) :=
          le_trans (measure_mono hcov) (measure_union_le _ _)
      _ = hausdorffEuc (N - 1) (reducedBoundary Ωp ∩ V) := by rw [hdiff0, add_zero])

/-- Rescale `B(x₀, r_star)` to `B(0, 1)`, run Step 2A + Step 2B, and map the resulting `C^{1, α/2}`
graph back to physical radius `r_star / 128`. -/
private lemma sec9_rescale_and_step2 {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h : Gauge} (M : GriffithAlmostMinimizer Ω CE h)
    {x₀ ν_rs_raw : Euc N} {r₂ r_star ε₁ α C_2 : ℝ} {Ωp Ωm : Set (Euc N)}
    (hα0 : 0 < α) (hα1 : α < 1) (hC2_ge1 : 1 ≤ C_2)
    (hr₂_pos : 0 < r₂) (hr_star_pos : 0 < r_star) (hrs_le_half : r_star ≤ r₂ / 2)
    (hε₁_pos : 0 < ε₁) (hx₀ : x₀ ∈ M.K) (hBr2_sub : Metric.ball x₀ r₂ ⊆ Ω)
    (hsep_rs_raw : SeparatesWith M.K x₀ r_star ν_rs_raw)
    (hβrs_le : betaK M.K x₀ r_star ≤ ε₁)
    (hh_rs_Ahlf : ∀ r : ℝ, 0 < r → r ≤ r_star → h.val r ≤ ext.eps_Ahlf)
    (hΩp_open : IsOpen Ωp) (hΩm_open : IsOpen Ωm) (hΩ_disj : Disjoint Ωp Ωm)
    (hΩ_cov_half : Metric.ball x₀ (r₂ / 2) \ M.K = (Ωp ∪ Ωm) ∩ Metric.ball x₀ (r₂ / 2))
    (hperim_eq_half : ∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball x₀ (r₂ / 2) →
      perimeter Ωp V = hausdorffEuc (N - 1) (M.K ∩ V))
    (hK_fin_r2 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₂) < ⊤)
    (hK_red_null_half : hausdorffEuc (N - 1) ((M.K \ reducedBoundary Ωp) ∩ Metric.ball x₀ (r₂ / 2)) = 0)
    (hcap_rs : (polarCapPos x₀ r_star (betaK M.K x₀ r_star * r_star) ν_rs_raw ⊆ Ωp ∧
                polarCapNeg x₀ r_star (betaK M.K x₀ r_star * r_star) ν_rs_raw ⊆ Ωm) ∨
               (polarCapPos x₀ r_star (betaK M.K x₀ r_star * r_star) ν_rs_raw ⊆ Ωm ∧
                polarCapNeg x₀ r_star (betaK M.K x₀ r_star * r_star) ν_rs_raw ⊆ Ωp))
    (hdens_half : ∀ z ∈ M.K ∩ Metric.ball x₀ (r₂ / 2), ∀ ρ : ℝ, 0 < ρ →
      Metric.ball z ρ ⊆ Metric.ball x₀ (r₂ / 2) →
      ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωp ∩ Metric.ball z ρ)).toReal ∧
      ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωm ∩ Metric.ball z ρ)).toReal)
    (hperim_am_rs : ∀ (z : Euc N) (r : ℝ), 0 < r → Metric.ball z r ⊆ Metric.ball x₀ r_star →
      ∀ F : Set (Euc N), MeasurableSet F → closure (symmDiff F Ωp) ⊆ Metric.ball z r →
      perimeter Ωp (Metric.ball z r) ≤
        perimeter F (Metric.ball z r) + ENNReal.ofReal (C_2 * ε₁ * (r / r_star) ^ α * r ^ (N - 1)))
    {ε_a C_7 C_9 ε_b : ℝ}
    (hε1_a : ε₁ ≤ ε_a) (hε1_b : ε₁ ≤ ε_b)
    (hstep2_A : ∀ (K_t Ωp_t Ωm_t : Set (Euc N)) (ε : ℝ),
        0 < ε → ε ≤ ε_a →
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
        (∀ y ∈ Metric.ball (0 : Euc N) 1, 2 * ε < lastCoord hN y → y ∈ Ωp_t) →
        (∀ y ∈ Metric.ball (0 : Euc N) 1, lastCoord hN y < -(2 * ε) → y ∈ Ωm_t) →
        (∀ (z : Euc N) (r : ℝ), 0 < r → Metric.ball z r ⊆ Metric.ball (0 : Euc N) 1 →
          ∀ F : Set (Euc N), MeasurableSet F → closure (symmDiff F Ωp_t) ⊆ Metric.ball z r →
          perimeter Ωp_t (Metric.ball z r) ≤
            perimeter F (Metric.ball z r) + ENNReal.ofReal (C_2 * ε * r ^ (((N - 1 : ℕ) : ℝ) + α))) →
        ∃ ν_lim : Euc N → Euc N,
          (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
            ‖ν_lim x‖ = 1 ∧ ‖ν_lim x - EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)‖ ≤ 1 / 20 ∧
            ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → tiltExcess Ωp_t x r (ν_lim x) ≤ C_7 * ε * r ^ α) ∧
          (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
            ‖ν_lim x - ν_lim y‖ ≤ C_9 * Real.sqrt ε * (dist x y) ^ (α / 2)))
    (hstep2_B : ∀ (K_t Ωp_t Ωm_t : Set (Euc N)) (ν_lim : Euc N → Euc N) (ε : ℝ),
        0 < ε → ε ≤ ε_b →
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
          ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωp_t ∩ Metric.ball z ρ)).toReal ∧
          ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Metric.ball z ρ \ Ωp_t)).toReal) →
        (∀ y ∈ Metric.ball (0 : Euc N) 1, 2 * ε < lastCoord hN y → y ∈ Ωp_t) →
        (∀ y ∈ Metric.ball (0 : Euc N) 1, lastCoord hN y < -(2 * ε) → y ∈ Ωm_t) →
        (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
          ‖ν_lim x‖ = 1 ∧ ‖ν_lim x - EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)‖ ≤ 1 / 20 ∧
          ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → tiltExcess Ωp_t x r (ν_lim x) ≤ C_7 * ε * r ^ α) →
        (∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4), ∀ y ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 4),
          ‖ν_lim x - ν_lim y‖ ≤ C_9 * Real.sqrt ε * (dist x y) ^ (α / 2)) →
        ∃ (g_ext : Euc (N - 1) → ℝ) (C_g : ℝ≥0),
          ContDiff ℝ 1 g_ext ∧
          HolderOnWith C_g ⟨α / 2, by positivity⟩ (fderiv ℝ g_ext) (Metric.ball (0 : Euc (N - 1)) (1 / 128)) ∧
          g_ext 0 = 0 ∧
          (∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128), ‖fderiv ℝ g_ext y'‖ ≤ 1 / 4) ∧
          K_t ∩ Metric.ball (0 : Euc N) (1 / 128) =
            { y | y ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ lastCoord hN y = g_ext (projHoriz hN y) } ∧
          Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 128) =
            { y | y ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ g_ext (projHoriz hN y) < lastCoord hN y } ∧
          Ωm_t ∩ Metric.ball (0 : Euc N) (1 / 128) =
            { y | y ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ lastCoord hN y < g_ext (projHoriz hN y) }) :
    ∃ (Q₀ : Euc N ≃ₗᵢ[ℝ] Euc N) (g_phys : Euc (N - 1) → ℝ) (C_g_phys : ℝ≥0),
      ContDiff ℝ 1 g_phys ∧
      HolderOnWith C_g_phys ⟨α / 2, by positivity⟩ (fderiv ℝ g_phys) (Metric.ball (0 : Euc (N - 1)) (r_star / 128)) ∧
      g_phys 0 = 0 ∧
      (∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (r_star / 128), ‖fderiv ℝ g_phys y'‖ ≤ 1 / 4) ∧
      M.K ∩ Metric.ball x₀ (r_star / 128) =
        { x | x ∈ Metric.ball x₀ (r_star / 128) ∧ lastCoord hN (Q₀ (x - x₀)) = g_phys (projHoriz hN (Q₀ (x - x₀))) } ∧
      Ωp ∩ Metric.ball x₀ (r_star / 128) =
        { x | x ∈ Metric.ball x₀ (r_star / 128) ∧ g_phys (projHoriz hN (Q₀ (x - x₀))) < lastCoord hN (Q₀ (x - x₀)) } ∧
      Ωm ∩ Metric.ball x₀ (r_star / 128) =
        { x | x ∈ Metric.ball x₀ (r_star / 128) ∧ lastCoord hN (Q₀ (x - x₀)) < g_phys (projHoriz hN (Q₀ (x - x₀))) } := by
  let _ := hα1
  let _ := hC2_ge1
  let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  have hBrs_half : Metric.ball x₀ r_star ⊆ Metric.ball x₀ (r₂ / 2) := Metric.ball_subset_ball hrs_le_half
  have hνrs_norm : ‖ν_rs_raw‖ = 1 := by simpa [Metric.mem_sphere] using hsep_rs_raw.1.1
  obtain ⟨ν_rs, hνrs_n, hpos_rs, hneg_rs⟩ : ∃ ν_rs : Euc N, ‖ν_rs‖ = 1 ∧
      polarCapPos x₀ r_star (2 * ε₁ * r_star) ν_rs ⊆ Ωp ∧
      polarCapNeg x₀ r_star (2 * ε₁ * r_star) ν_rs ⊆ Ωm := by
    have hsub_p : polarCapPos x₀ r_star (2 * ε₁ * r_star) ν_rs_raw ⊆ polarCapPos x₀ r_star (betaK M.K x₀ r_star * r_star) ν_rs_raw :=
      fun y ⟨hyB, hygt⟩ => ⟨hyB, by nlinarith⟩
    have hsub_m : polarCapNeg x₀ r_star (2 * ε₁ * r_star) ν_rs_raw ⊆ polarCapNeg x₀ r_star (betaK M.K x₀ r_star * r_star) ν_rs_raw :=
      fun y ⟨hyB, hygt⟩ => ⟨hyB, by nlinarith⟩
    rcases hcap_rs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ν_rs_raw, hνrs_norm, hsub_p.trans h1, hsub_m.trans h2⟩
    · refine ⟨-ν_rs_raw, by rwa [norm_neg], ?_, ?_⟩
      · intro y ⟨hyB, hygt⟩; exact h2 (hsub_m ⟨hyB, by rw [inner_neg_right] at hygt; exact hygt⟩)
      · intro y ⟨hyB, hygt⟩; exact h1 (hsub_p ⟨hyB, by rw [inner_neg_right, neg_neg] at hygt; exact hygt⟩)
  obtain ⟨Q₀, hQ₀_eN⟩ := exists_rot_to_eN hN ν_rs hνrs_n
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  let hT_homeo : Homeomorph (Euc N) (Euc N) :=
    (Q₀.toHomeomorph.trans (Homeomorph.smulOfNeZero r_star⁻¹ (inv_ne_zero (ne_of_gt hr_star_pos)))).trans
      (Homeomorph.addRight (-(r_star⁻¹ • Q₀ x₀)))
  let T : Euc N → Euc N := hT_homeo
  have hT_apply_symm : ∀ w, T (hT_homeo.symm w) = w := fun w => hT_homeo.apply_symm_apply w
  have hT_symm_apply : ∀ w, hT_homeo.symm (T w) = w := fun w => hT_homeo.symm_apply_apply w
  have hT_image_closure : ∀ S : Set (Euc N), T '' closure S = closure (T '' S) := fun S => hT_homeo.image_closure S
  have hT_def : ∀ y, T y = r_star⁻¹ • Q₀ y + -(r_star⁻¹ • Q₀ x₀) := fun y => by simp [T, hT_homeo]
  have hT_fun : T = fun y => r_star⁻¹ • Q₀ y + -(r_star⁻¹ • Q₀ x₀) := funext hT_def
  have hT_form : T = fun y => -(r_star⁻¹ • Q₀ x₀) + r_star⁻¹ • Q₀.symm.symm y := funext fun y => by
    rw [hT_def, LinearIsometryEquiv.symm_symm, add_comm]
  have hper_sim : ∀ (S U : Set (Euc N)), MeasurableSet S → MeasurableSet U →
      perimeter (T '' S) (T '' U) = ENNReal.ofReal ((r_star⁻¹) ^ (N - 1)) * perimeter S U := fun S U hS hU => by
    rw [hT_form]
    exact perimeter_image_affine_sim hN Q₀.symm (-(r_star⁻¹ • Q₀ x₀)) (inv_pos.mpr hr_star_pos) hS hU
  have hT_eq : ∀ y, T y = r_star⁻¹ • Q₀ (y - x₀) := fun y => by rw [hT_def, map_sub, smul_sub, sub_eq_add_neg]
  have hT_inj : Function.Injective T := hT_homeo.injective
  have hT_dist : ∀ a b, dist (T a) (T b) = r_star⁻¹ * dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, hT_eq, hT_eq]
    have hre : r_star⁻¹ • Q₀ (a - x₀) - r_star⁻¹ • Q₀ (b - x₀) = r_star⁻¹ • Q₀ (a - b) := by rw [← smul_sub, ← map_sub]; congr 2; abel
    rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_star_pos), Q₀.norm_map]
  have hT_ball : ∀ z s, T '' Metric.ball z s = Metric.ball (T z) (r_star⁻¹ * s) := fun z s => by
    ext w; simp only [mem_image, Metric.mem_ball]
    constructor
    · rintro ⟨a, ha, rfl⟩; rw [hT_dist]; exact mul_lt_mul_of_pos_left ha (inv_pos.mpr hr_star_pos)
    · intro hw
      refine ⟨x₀ + r_star • Q₀.symm w, ?_, by rw [hT_eq]; simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hr_star_pos)]⟩
      have h1 : dist (T (x₀ + r_star • Q₀.symm w)) (T z) < r_star⁻¹ * s := by
        simpa [hT_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hr_star_pos)] using hw
      rw [hT_dist] at h1; exact lt_of_mul_lt_mul_left h1 (inv_nonneg.mpr (le_of_lt hr_star_pos))
  have hT_x₀ : T x₀ = 0 := by rw [hT_eq, sub_self, map_zero, smul_zero]
  have hT_Brs : T '' Metric.ball x₀ r_star = Metric.ball (0 : Euc N) 1 := by
    rw [hT_ball, hT_x₀, inv_mul_cancel₀ (ne_of_gt hr_star_pos)]
  let K_t : Set (Euc N) := T '' (M.K ∩ Metric.ball x₀ r_star)
  let Ωp_t : Set (Euc N) := T '' Ωp
  let Ωm_t : Set (Euc N) := T '' Ωm
  have hKt_cl : IsRelClosedIn K_t (Metric.ball (0 : Euc N) 1) := by
    obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
    refine ⟨by rw [← hT_Brs]; exact Set.image_mono inter_subset_right, T '' FK, hT_homeo.isClosedMap _ hFK, ?_⟩
    dsimp only [K_t]; rw [← hT_Brs, ← Set.image_inter hT_inj]; congr 1
    rw [hKF, inter_assoc, inter_eq_right.mpr ((hBrs_half.trans (Metric.ball_subset_ball (by linarith))).trans hBr2_sub)]
  have hΩpt_open : IsOpen Ωp_t := hT_homeo.isOpenMap _ hΩp_open
  have hΩmt_open : IsOpen Ωm_t := hT_homeo.isOpenMap _ hΩm_open
  have hΩt_disj : Disjoint Ωp_t Ωm_t := Set.disjoint_image_of_injective hT_inj hΩ_disj
  have hΩt_cov : Metric.ball (0 : Euc N) 1 \ K_t = (Ωp_t ∪ Ωm_t) ∩ Metric.ball (0 : Euc N) 1 := by
    rw [← hT_Brs, ← Set.image_union, ← Set.image_inter hT_inj, ← Set.image_sdiff hT_inj]; congr 1
    ext y; simp only [Set.mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨hyB, hnot⟩
      have h1 : y ∈ Metric.ball x₀ (r₂ / 2) \ M.K := ⟨hBrs_half hyB, fun hyK => hnot ⟨hyK, hyB⟩⟩
      rw [hΩ_cov_half] at h1; exact ⟨h1.1, hyB⟩
    · rintro ⟨hyu, hyB⟩
      have h1 : y ∈ (Ωp ∪ Ωm) ∩ Metric.ball x₀ (r₂ / 2) := ⟨hyu, hBrs_half hyB⟩
      rw [← hΩ_cov_half] at h1; exact ⟨hyB, fun h => h1.2 h.1⟩
  have hH_scale : ∀ A : Set (Euc N), hausdorffEuc (N - 1) (T '' A) =
      ENNReal.ofReal ((r_star⁻¹) ^ (N - 1)) * hausdorffEuc (N - 1) A := fun A => by
    have hN1 : N - 1 ≠ 0 := by omega
    let L1 : ℝ≥0 := ⟨r_star⁻¹, inv_nonneg.mpr (le_of_lt hr_star_pos)⟩
    let L2 : ℝ≥0 := ⟨r_star, le_of_lt hr_star_pos⟩
    have hlip1 : LipschitzWith L1 T :=
      LipschitzWith.of_dist_le_mul fun a b => by rw [hT_dist]; rfl
    have hlip2 : LipschitzWith L2 hT_homeo.symm :=
      LipschitzWith.of_dist_le_mul fun a b => by
        change dist (hT_homeo.symm a) (hT_homeo.symm b) ≤ r_star * dist a b
        have h1 : dist (T (hT_homeo.symm a)) (T (hT_homeo.symm b)) = r_star⁻¹ * dist (hT_homeo.symm a) (hT_homeo.symm b) := hT_dist _ _
        have hT_symm : ∀ w, T (hT_homeo.symm w) = w := fun w => hT_homeo.apply_symm_apply w
        rw [hT_symm, hT_symm] at h1
        have h2 := congrArg (r_star * ·) h1
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_star_pos), one_mul] at h2; linarith
    have hle1 : μH[((N - 1 : ℕ) : ℝ)] (T '' A) ≤ ENNReal.ofReal ((r_star⁻¹) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] A := by
      have h1 := hlip1.hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1)) A
      have hc : (L1 : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) = ENNReal.ofReal ((r_star⁻¹) ^ (N - 1)) := by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt hr_star_pos)),
          ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (le_of_lt hr_star_pos))]; rfl
      rwa [hc] at h1
    have hle2 : μH[((N - 1 : ℕ) : ℝ)] A ≤ ENNReal.ofReal (r_star ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] (T '' A) := by
      have him : A = hT_homeo.symm '' (T '' A) := by
        ext w; simp only [mem_image]
        exact ⟨fun hw => ⟨T w, ⟨w, hw, rfl⟩, hT_symm_apply w⟩,
          by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hT_symm_apply]⟩
      have h1 := hlip2.hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1)) (T '' A)
      have hc : (L2 : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) = ENNReal.ofReal (r_star ^ (N - 1)) := by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (le_of_lt hr_star_pos), ENNReal.ofReal_eq_coe_nnreal (le_of_lt hr_star_pos)]; rfl
      rw [← him, hc] at h1; exact h1
    have hge1 : ENNReal.ofReal ((r_star⁻¹) ^ (N - 1)) * μH[((N - 1 : ℕ) : ℝ)] A ≤ μH[((N - 1 : ℕ) : ℝ)] (T '' A) := by
      have h1 := mul_le_mul_of_nonneg_left hle2 (zero_le : 0 ≤ ENNReal.ofReal ((r_star⁻¹) ^ (N - 1)))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ (ne_of_gt hr_star_pos),
        one_pow, ENNReal.ofReal_one, one_mul] at h1; exact h1
    have heq := le_antisymm hle1 hge1
    unfold hausdorffEuc; simp only [hN1, ↓reduceIte, smul_apply, smul_eq_mul]; rw [heq]; ring
  have hperim_t : ∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball (0 : Euc N) 1 →
      perimeter Ωp_t V = hausdorffEuc (N - 1) (K_t ∩ V) := fun V hV hV1 => by
    let V0 := hT_homeo.symm '' V
    have hV_eq : V = T '' V0 := by
      ext w; simp only [V0, mem_image]
      exact ⟨fun hw => ⟨hT_homeo.symm w, ⟨w, hw, rfl⟩, hT_apply_symm w⟩,
        by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hT_apply_symm]⟩
    have hV0_open : IsOpen V0 := hT_homeo.symm.isOpenMap _ hV
    have hV0_rs : V0 ⊆ Metric.ball x₀ r_star := by
      rintro y ⟨w, hw, rfl⟩
      have h1 : T (hT_homeo.symm w) ∈ T '' Metric.ball x₀ r_star := by rw [hT_Brs, hT_apply_symm]; exact hV1 hw
      rcases h1 with ⟨z, hz, heq⟩; rwa [← hT_inj heq]
    rw [hV_eq, hper_sim Ωp V0 hΩp_open.measurableSet hV0_open.measurableSet,
      hperim_eq_half V0 hV0_open (hV0_rs.trans hBrs_half), ← Set.image_inter hT_inj, hH_scale]
    congr 2; ext y; simp only [mem_inter_iff]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hV0_rs h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hKt_fin : hausdorffEuc (N - 1) (K_t ∩ Metric.ball (0 : Euc N) 1) < ⊤ := by
    rw [← hT_Brs, ← Set.image_inter hT_inj, hH_scale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono (inter_subset_left.trans (inter_subset_inter_right M.K (hBrs_half.trans (Metric.ball_subset_ball (by linarith)))))) hK_fin_r2)
  have hKt_red_null : hausdorffEuc (N - 1) ((K_t \ reducedBoundary Ωp_t) ∩ Metric.ball (0 : Euc N) 1) = 0 := by
    have hred_eq : reducedBoundary Ωp_t = T '' reducedBoundary Ωp := by
      dsimp only [Ωp_t]; rw [hT_fun]
      exact (tiltExcess_image_affine_sim hN Ωp Q₀ (-(r_star⁻¹ • Q₀ x₀)) r_star⁻¹ (inv_pos.mpr hr_star_pos)).2.1
    rw [← hT_Brs, hred_eq, ← Set.image_sdiff hT_inj, ← Set.image_inter hT_inj, hH_scale]
    have hzero : hausdorffEuc (N - 1) (((M.K ∩ Metric.ball x₀ r_star) \ reducedBoundary Ωp) ∩ Metric.ball x₀ r_star) = 0 :=
      measure_mono_null (show ((M.K ∩ Metric.ball x₀ r_star) \ reducedBoundary Ωp) ∩ Metric.ball x₀ r_star ⊆
          (M.K \ reducedBoundary Ωp) ∩ Metric.ball x₀ (r₂ / 2) from
        fun y ⟨⟨⟨hyK, _⟩, hnotR⟩, hyB⟩ => ⟨⟨hyK, hnotR⟩, hBrs_half hyB⟩) hK_red_null_half
    rw [hzero, mul_zero]
  have hAhlf_t : ∀ x ∈ K_t ∩ Metric.ball (0 : Euc N) (3 / 4), ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball (0 : Euc N) 1 →
      ext.C_Ahlf⁻¹ * r ^ (N - 1) ≤ (hausdorffEuc (N - 1) (K_t ∩ Metric.ball x r)).toReal ∧
      (hausdorffEuc (N - 1) (K_t ∩ Metric.ball x r)).toReal ≤ ext.C_Ahlf * r ^ (N - 1) := by
    rintro _ ⟨⟨y, ⟨hyK, hyrs⟩, rfl⟩, _⟩ r hr hBr1
    have hB_eq : Metric.ball (T y) r = T '' Metric.ball y (r_star * r) := by
      rw [hT_ball, show r_star⁻¹ * (r_star * r) = r by field_simp [ne_of_gt hr_star_pos]]
    have hBy_rs : Metric.ball y (r_star * r) ⊆ Metric.ball x₀ r_star := fun w hw => by
      have h1 : T w ∈ T '' Metric.ball x₀ r_star := by rw [hT_Brs]; exact hBr1 (hB_eq ▸ ⟨w, hw, rfl⟩)
      rcases h1 with ⟨z, hz, heq⟩; rwa [← hT_inj heq]
    have hBy_Ω : Metric.ball y (r_star * r) ⊆ Ω :=
      (hBy_rs.trans (hBrs_half.trans (Metric.ball_subset_ball (by linarith)))).trans hBr2_sub
    have hr1 : r ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1 := Metric.mem_ball.mp (hBr1 (show T y + (1 : ℝ) • eN ∈ Metric.ball (T y) r by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, one_smul, heN_norm]; exact hgt))
      have h2 := Metric.mem_ball.mp (hBr1 (show T y - (1 : ℝ) • eN ∈ Metric.ball (T y) r by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, one_smul, heN_norm]; exact hgt))
      have htri := dist_triangle (T y + (1 : ℝ) • eN) 0 (T y - (1 : ℝ) • eN)
      rw [dist_comm 0, dist_eq_norm] at htri
      have hre : (T y + (1 : ℝ) • eN) - (T y - (1 : ℝ) • eN) = (2 : ℝ) • eN := by module
      rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heN_norm, mul_one] at htri; linarith
    have hahlf_y := ext.ahlfors_regularity M y (r_star * r) (mul_pos hr_star_pos hr) hBy_Ω
      (hh_rs_Ahlf (r_star * r) (mul_pos hr_star_pos hr) (by nlinarith))
    have hKt_inter : K_t ∩ Metric.ball (T y) r = T '' (M.K ∩ Metric.ball y (r_star * r)) := by
      rw [hB_eq, ← Set.image_inter hT_inj]; congr 1
      ext w; simp only [mem_inter_iff]; exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hBy_rs h2⟩, h2⟩⟩
    rw [hKt_inter, hH_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hpow_c : (r_star⁻¹) ^ (N - 1) * (r_star * r) ^ (N - 1) = r ^ (N - 1) := by
      rw [mul_pow, inv_pow]; field_simp [ne_of_gt (pow_pos hr_star_pos (N - 1))]
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (hahlf_y.2.2 hyK) (by positivity : (0 : ℝ) ≤ (r_star⁻¹) ^ (N - 1))
      calc ext.C_Ahlf⁻¹ * r ^ (N - 1) = (r_star⁻¹) ^ (N - 1) * (ext.C_Ahlf⁻¹ * (r_star * r) ^ (N - 1)) := by rw [← hpow_c]; ring
        _ ≤ _ := h1
    · have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hahlf_y.2.1
      rw [ENNReal.toReal_ofReal (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (r_star⁻¹) ^ (N - 1))
      calc (r_star⁻¹) ^ (N - 1) * (hausdorffEuc (N - 1) (M.K ∩ Metric.ball y (r_star * r))).toReal
          ≤ (r_star⁻¹) ^ (N - 1) * (ext.C_Ahlf * (r_star * r) ^ (N - 1)) := h3
        _ = ext.C_Ahlf * r ^ (N - 1) := by rw [← hpow_c]; ring
  have hpos_t : ∀ y ∈ Metric.ball (0 : Euc N) 1, 2 * ε₁ < lastCoord hN y → y ∈ Ωp_t := by
    intro y hy1 hygt
    have hy_in : hT_homeo.symm y ∈ Metric.ball x₀ r_star := by
      have h1 : T (hT_homeo.symm y) ∈ T '' Metric.ball x₀ r_star := by rw [hT_Brs, hT_apply_symm]; exact hy1
      rcases h1 with ⟨z, hz, heq⟩; rwa [← hT_inj heq]
    refine ⟨hT_homeo.symm y, hpos_rs ⟨hy_in, ?_⟩, hT_apply_symm y⟩
    have h1 : lastCoord hN y = r_star⁻¹ * inner ℝ (hT_homeo.symm y - x₀) ν_rs := by
      have ha : lastCoord hN y = inner ℝ (T (hT_homeo.symm y)) eN := by
        rw [hT_apply_symm]; simp [lastCoord, eN, EuclideanSpace.inner_single_right]
      rw [ha, hT_eq, real_inner_smul_left]; dsimp only [eN]; rw [← hQ₀_eN, Q₀.inner_map_map]
    rw [h1] at hygt
    have := mul_lt_mul_of_pos_left hygt hr_star_pos
    rw [mul_inv_cancel_left₀ (ne_of_gt hr_star_pos)] at this; linarith
  have hneg_t : ∀ y ∈ Metric.ball (0 : Euc N) 1, lastCoord hN y < -(2 * ε₁) → y ∈ Ωm_t := by
    intro y hy1 hylt
    have hy_in : hT_homeo.symm y ∈ Metric.ball x₀ r_star := by
      have h1 : T (hT_homeo.symm y) ∈ T '' Metric.ball x₀ r_star := by rw [hT_Brs, hT_apply_symm]; exact hy1
      rcases h1 with ⟨z, hz, heq⟩; rwa [← hT_inj heq]
    refine ⟨hT_homeo.symm y, hneg_rs ⟨hy_in, ?_⟩, hT_apply_symm y⟩
    have h1 : lastCoord hN y = r_star⁻¹ * inner ℝ (hT_homeo.symm y - x₀) ν_rs := by
      have ha : lastCoord hN y = inner ℝ (T (hT_homeo.symm y)) eN := by
        rw [hT_apply_symm]; simp [lastCoord, eN, EuclideanSpace.inner_single_right]
      rw [ha, hT_eq, real_inner_smul_left]; dsimp only [eN]; rw [← hQ₀_eN, Q₀.inner_map_map]
    rw [h1] at hylt
    have := mul_lt_mul_of_pos_left hylt hr_star_pos
    rw [mul_inv_cancel_left₀ (ne_of_gt hr_star_pos)] at this; linarith
  have ham_t : ∀ (z : Euc N) (r : ℝ), 0 < r → Metric.ball z r ⊆ Metric.ball (0 : Euc N) 1 →
      ∀ F : Set (Euc N), MeasurableSet F → closure (symmDiff F Ωp_t) ⊆ Metric.ball z r →
      perimeter Ωp_t (Metric.ball z r) ≤
        perimeter F (Metric.ball z r) + ENNReal.ofReal (C_2 * ε₁ * r ^ (((N - 1 : ℕ) : ℝ) + α)) := by
    intro z r hr hBz F hF_meas hsymm_cl
    let z0 := hT_homeo.symm z
    let F0 := hT_homeo.symm '' F
    have hTz0 : T z0 = z := hT_apply_symm z
    have hF_eq : F = T '' F0 := by
      ext w; simp only [F0, mem_image]
      exact ⟨fun hw => ⟨hT_homeo.symm w, ⟨w, hw, rfl⟩, hT_apply_symm w⟩,
        by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hT_apply_symm]⟩
    have hB_eq : Metric.ball z r = T '' Metric.ball z0 (r_star * r) := by
      rw [hT_ball, hTz0, show r_star⁻¹ * (r_star * r) = r by field_simp [ne_of_gt hr_star_pos]]
    have hBz0_rs : Metric.ball z0 (r_star * r) ⊆ Metric.ball x₀ r_star := fun w hw => by
      have h1 : T w ∈ T '' Metric.ball x₀ r_star := by rw [hT_Brs]; exact hBz (hB_eq ▸ ⟨w, hw, rfl⟩)
      rcases h1 with ⟨q, hq, heq⟩; rwa [← hT_inj heq]
    have hF0_meas : MeasurableSet F0 := hT_homeo.symm.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hF_meas
    have hsymm0 : closure (symmDiff F0 Ωp) ⊆ Metric.ball z0 (r_star * r) := by
      have h1 : T '' closure (symmDiff F0 Ωp) ⊆ T '' Metric.ball z0 (r_star * r) := by
        rw [hT_image_closure, Set.image_symmDiff hT_inj, ← hF_eq, ← hB_eq]; exact hsymm_cl
      intro w hw; rcases h1 ⟨w, hw, rfl⟩ with ⟨q, hq, heq⟩; rwa [← hT_inj heq]
    have ham0 := hperim_am_rs z0 (r_star * r) (mul_pos hr_star_pos hr) hBz0_rs F0 hF0_meas hsymm0
    rw [hB_eq, hF_eq,
      hper_sim Ωp (Metric.ball z0 (r_star * r)) hΩp_open.measurableSet measurableSet_ball,
      hper_sim F0 (Metric.ball z0 (r_star * r)) hF0_meas measurableSet_ball]
    have hmul := mul_le_mul_of_nonneg_left ham0 (zero_le : 0 ≤ ENNReal.ofReal ((r_star⁻¹) ^ (N - 1)))
    rw [mul_add, ← ENNReal.ofReal_mul (by positivity)] at hmul
    refine le_trans hmul (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have hdiv : r_star * r / r_star = r := mul_div_cancel_left₀ r (ne_of_gt hr_star_pos)
    have hpow : (r_star⁻¹) ^ (N - 1) * (r_star * r) ^ (N - 1) = r ^ (N - 1) := by
      rw [mul_pow, inv_pow]; field_simp [ne_of_gt (pow_pos hr_star_pos (N - 1))]
    rw [hdiv, Real.rpow_add hr, Real.rpow_natCast]
    exact le_of_eq (by
      calc (r_star⁻¹) ^ (N - 1) * (C_2 * ε₁ * r ^ α * (r_star * r) ^ (N - 1))
          = C_2 * ε₁ * r ^ α * ((r_star⁻¹) ^ (N - 1) * (r_star * r) ^ (N - 1)) := by ring
        _ = C_2 * ε₁ * (r ^ (N - 1) * r ^ α) := by rw [hpow]; ring)
  have hdens_t : ∀ z ∈ K_t ∩ Metric.ball (0 : Euc N) (3 / 4), ∀ ρ : ℝ, 0 < ρ →
      Metric.ball z ρ ⊆ Metric.ball (0 : Euc N) 1 →
      ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Ωp_t ∩ Metric.ball z ρ)).toReal ∧
      ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N ≤ (volume (Metric.ball z ρ \ Ωp_t)).toReal := by
    rintro _ ⟨⟨y, ⟨hyK, hyrs⟩, rfl⟩, _⟩ ρ hρ hBρ1
    have hB_eq : Metric.ball (T y) ρ = T '' Metric.ball y (r_star * ρ) := by
      rw [hT_ball, show r_star⁻¹ * (r_star * ρ) = ρ by field_simp [ne_of_gt hr_star_pos]]
    have hBy_rs : Metric.ball y (r_star * ρ) ⊆ Metric.ball x₀ r_star := fun w hw => by
      have h1 : T w ∈ T '' Metric.ball x₀ r_star := by rw [hT_Brs]; exact hBρ1 (hB_eq ▸ ⟨w, hw, rfl⟩)
      rcases h1 with ⟨q, hq, heq⟩; rwa [← hT_inj heq]
    have hd := hdens_half y ⟨hyK, hBrs_half hyrs⟩ (r_star * ρ) (mul_pos hr_star_pos hρ) (hBy_rs.trans hBrs_half)
    have hT_vol : ∀ A : Set (Euc N), (volume (T '' A)).toReal = (r_star⁻¹) ^ N * (volume A).toReal := fun A => by
      have h1 : T '' A = (fun z => z + -(r_star⁻¹ • Q₀ x₀)) '' ((fun z => r_star⁻¹ • z) '' (Q₀ '' A)) := by
        ext w; simp only [mem_image]; constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨r_star⁻¹ • Q₀ a, ⟨Q₀ a, ⟨a, ha, rfl⟩, rfl⟩, (hT_def a).symm⟩
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, hT_def a⟩
      have hadd : ∀ S : Set (Euc N), volume ((fun z => z + -(r_star⁻¹ • Q₀ x₀)) '' S) = volume S := fun S => by
        have : (fun z => z + -(r_star⁻¹ • Q₀ x₀)) '' S = (fun z => z + r_star⁻¹ • Q₀ x₀) ⁻¹' S := by
          ext w; simp only [mem_image, mem_preimage]; constructor
          · rintro ⟨z, hz, rfl⟩; simpa using hz
          · intro hw; exact ⟨w + r_star⁻¹ • Q₀ x₀, hw, by abel⟩
        rw [this, measure_preimage_add_right]
      have hsmul : ∀ S : Set (Euc N), volume ((fun z : Euc N => r_star⁻¹ • z) '' S) =
          ENNReal.ofReal ((r_star⁻¹) ^ N) * volume S := fun S => by
        change volume (r_star⁻¹ • S) = _
        rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow, abs_of_pos (inv_pos.mpr hr_star_pos)]
      have hQvol : volume (Q₀ '' A) = volume A := by
        have h := Q₀.measurePreserving.measure_preimage_emb Q₀.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Q₀ '' A)
        rw [Set.preimage_image_eq _ Q₀.injective] at h
        exact h.symm
      rw [h1, hadd, hsmul, hQvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hpow_c : (r_star⁻¹) ^ N * (((1 / 4 : ℝ) ^ N * unitBallVol N) * (r_star * ρ) ^ N) =
        ((1 / 4 : ℝ) ^ N * unitBallVol N) * ρ ^ N := by
      rw [mul_pow, inv_pow]; field_simp [ne_of_gt (pow_pos hr_star_pos N)]
    have hsub_m : Ωm ∩ Metric.ball y (r_star * ρ) ⊆ Metric.ball y (r_star * ρ) \ Ωp :=
      fun w ⟨hwm, hwB⟩ => ⟨hwB, Set.disjoint_right.mp hΩ_disj hwm⟩
    rw [hB_eq, ← Set.image_inter hT_inj, ← Set.image_sdiff hT_inj, hT_vol, hT_vol]
    refine ⟨by rw [← hpow_c]; exact mul_le_mul_of_nonneg_left hd.1 (by positivity), ?_⟩
    have hm_le : (volume (Ωm ∩ Metric.ball y (r_star * ρ))).toReal ≤ (volume (Metric.ball y (r_star * ρ) \ Ωp)).toReal :=
      ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono (μ := volume) Set.sdiff_subset) measure_ball_lt_top))
        (measure_mono (μ := volume) hsub_m)
    rw [← hpow_c]; exact mul_le_mul_of_nonneg_left (le_trans hd.2 hm_le) (by positivity)
  obtain ⟨ν_lim, hν_spec, hν_hold⟩ := hstep2_A K_t Ωp_t Ωm_t ε₁ hε₁_pos hε1_a hKt_cl
    (hT_x₀ ▸ ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr_star_pos⟩, rfl⟩) hΩpt_open hΩmt_open hΩt_disj hΩt_cov
    hperim_t hKt_fin hKt_red_null hAhlf_t hpos_t hneg_t ham_t
  obtain ⟨g_ext, C_g, hg_cd, hg_hold, hg0, hg_slope, hKt_g, hΩpt_g, hΩmt_g⟩ :=
    hstep2_B K_t Ωp_t Ωm_t ν_lim ε₁ hε₁_pos hε1_b hKt_cl
      (hT_x₀ ▸ ⟨x₀, ⟨hx₀, Metric.mem_ball_self hr_star_pos⟩, rfl⟩) hΩpt_open hΩmt_open hΩt_disj hΩt_cov
      hperim_t hKt_fin hKt_red_null hAhlf_t hdens_t hpos_t hneg_t hν_spec hν_hold
  let g_phys : Euc (N - 1) → ℝ := fun y' => r_star * g_ext (r_star⁻¹ • y')
  have hg_phys_zero : g_phys 0 = 0 := by simp [g_phys, hg0]
  have hg_phys_cd : ContDiff ℝ 1 g_phys :=
    contDiff_const.mul (hg_cd.comp ((contDiff_const (c := r_star⁻¹)).smul contDiff_id))
  have hg_phys_fderiv : ∀ y', fderiv ℝ g_phys y' = fderiv ℝ g_ext (r_star⁻¹ • y') := fun y' => by
    have h1 : HasFDerivAt (fun w' => g_ext (r_star⁻¹ • w'))
        ((fderiv ℝ g_ext (r_star⁻¹ • y')).comp (r_star⁻¹ • ContinuousLinearMap.id ℝ (Euc (N - 1)))) y' :=
      (hg_cd.differentiable (by simp) _).hasFDerivAt.comp y'
        ((hasFDerivAt_id y').const_smul r_star⁻¹)
    have h2 : HasFDerivAt g_phys (r_star • ((fderiv ℝ g_ext (r_star⁻¹ • y')).comp (r_star⁻¹ • ContinuousLinearMap.id ℝ (Euc (N - 1))))) y' :=
      h1.const_smul r_star
    have hsimpl : r_star • ((fderiv ℝ g_ext (r_star⁻¹ • y')).comp (r_star⁻¹ • ContinuousLinearMap.id ℝ (Euc (N - 1)))) =
        fderiv ℝ g_ext (r_star⁻¹ • y') := by
      ext v; simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_star_pos)]
    rw [hsimpl] at h2; exact h2.fderiv
  let C_g_phys : ℝ≥0 := ⟨(C_g : ℝ) * (r_star⁻¹) ^ (α / 2), by positivity⟩
  have hg_phys_hold : HolderOnWith C_g_phys ⟨α / 2, by positivity⟩ (fderiv ℝ g_phys) (Metric.ball (0 : Euc (N - 1)) (r_star / 128)) := by
    intro a ha b hb
    rw [hg_phys_fderiv a, hg_phys_fderiv b]
    have ha' : r_star⁻¹ • a ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_star_pos)]
      have h1 : ‖a‖ < r_star / 128 := by simpa [Metric.mem_ball, dist_zero_right] using ha
      calc r_star⁻¹ * ‖a‖ < r_star⁻¹ * (r_star / 128) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr_star_pos)
        _ = 1 / 128 := by field_simp [ne_of_gt hr_star_pos]
    have hb' : r_star⁻¹ • b ∈ Metric.ball (0 : Euc (N - 1)) (1 / 128) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_star_pos)]
      have h1 : ‖b‖ < r_star / 128 := by simpa [Metric.mem_ball, dist_zero_right] using hb
      calc r_star⁻¹ * ‖b‖ < r_star⁻¹ * (r_star / 128) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr_star_pos)
        _ = 1 / 128 := by field_simp [ne_of_gt hr_star_pos]
    have h1 := hg_hold (r_star⁻¹ • a) ha' (r_star⁻¹ • b) hb'
    have hdist : dist (r_star⁻¹ • a) (r_star⁻¹ • b) = r_star⁻¹ * dist a b := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_star_pos)]
    rw [edist_dist, edist_dist, hdist, ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hr_star_pos))] at h1
    change ENNReal.ofReal (dist (fderiv ℝ g_ext (r_star⁻¹ • a)) (fderiv ℝ g_ext (r_star⁻¹ • b))) ≤
      (C_g : ℝ≥0∞) * (ENNReal.ofReal r_star⁻¹ * ENNReal.ofReal (dist a b)) ^ (α / 2) at h1
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc] at h1
    rw [edist_dist, edist_dist]
    change ENNReal.ofReal (dist (fderiv ℝ g_ext (r_star⁻¹ • a)) (fderiv ℝ g_ext (r_star⁻¹ • b))) ≤
      (C_g_phys : ℝ≥0∞) * ENNReal.ofReal (dist a b) ^ (α / 2)
    refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ zero_le)
    rw [show (C_g_phys : ℝ≥0∞) = ENNReal.ofReal ((C_g : ℝ) * (r_star⁻¹) ^ (α / 2)) from (ENNReal.ofReal_coe_nnreal).symm,
      ENNReal.ofReal_mul (NNReal.coe_nonneg C_g),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (le_of_lt hr_star_pos)) (by positivity),
      ENNReal.ofReal_coe_nnreal]
  have hg_phys_slope : ∀ y' ∈ Metric.ball (0 : Euc (N - 1)) (r_star / 128), ‖fderiv ℝ g_phys y'‖ ≤ 1 / 4 := fun y' hy' => by
    rw [hg_phys_fderiv y']
    refine hg_slope (r_star⁻¹ • y') ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_star_pos)]
    have h1 : ‖y'‖ < r_star / 128 := by simpa [Metric.mem_ball, dist_zero_right] using hy'
    calc r_star⁻¹ * ‖y'‖ < r_star⁻¹ * (r_star / 128) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr_star_pos)
      _ = 1 / 128 := by field_simp [ne_of_gt hr_star_pos]
  have hT_c : T '' Metric.ball x₀ (r_star / 128) = Metric.ball (0 : Euc N) (1 / 128) := by
    rw [hT_ball, hT_x₀]; congr 1; field_simp [ne_of_gt hr_star_pos]
  have hK_phys_graph : M.K ∩ Metric.ball x₀ (r_star / 128) =
      { x | x ∈ Metric.ball x₀ (r_star / 128) ∧ lastCoord hN (Q₀ (x - x₀)) = g_phys (projHoriz hN (Q₀ (x - x₀))) } := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj_smul : projHoriz hN (T x) = r_star⁻¹ • projHoriz hN (Q₀ (x - x₀)) := by ext i; simp [projHoriz, hT_eq]
    have hlast_smul : lastCoord hN (T x) = r_star⁻¹ * lastCoord hN (Q₀ (x - x₀)) := by simp [lastCoord, hT_eq]
    constructor
    · rintro ⟨hxK, hxB⟩
      have h1 : T x ∈ K_t ∩ Metric.ball (0 : Euc N) (1 / 128) :=
        ⟨⟨x, ⟨hxK, Metric.ball_subset_ball (by linarith) hxB⟩, rfl⟩, hT_c ▸ ⟨x, hxB, rfl⟩⟩
      rw [hKt_g] at h1; have h2 := h1.2; rw [hlast_smul, hproj_smul] at h2
      refine ⟨hxB, ?_⟩
      dsimp only [g_phys]; rw [← h2, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_star_pos), one_mul]
    · rintro ⟨hxB, heq⟩
      have h1 : T x ∈ { y | y ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ lastCoord hN y = g_ext (projHoriz hN y) } := by
        refine ⟨hT_c ▸ ⟨x, hxB, rfl⟩, ?_⟩
        rw [hlast_smul, hproj_smul, heq]; dsimp only [g_phys]
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr_star_pos), one_mul]
      rw [← hKt_g] at h1; rcases h1.1 with ⟨w, ⟨hwK, _⟩, hweq⟩; exact ⟨hT_inj hweq ▸ hwK, hxB⟩
  have hΩp_phys_graph : Ωp ∩ Metric.ball x₀ (r_star / 128) =
      { x | x ∈ Metric.ball x₀ (r_star / 128) ∧ g_phys (projHoriz hN (Q₀ (x - x₀))) < lastCoord hN (Q₀ (x - x₀)) } := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj_smul : projHoriz hN (T x) = r_star⁻¹ • projHoriz hN (Q₀ (x - x₀)) := by ext i; simp [projHoriz, hT_eq]
    have hlast_smul : lastCoord hN (T x) = r_star⁻¹ * lastCoord hN (Q₀ (x - x₀)) := by simp [lastCoord, hT_eq]
    constructor
    · rintro ⟨hxΩ, hxB⟩
      have h1 : T x ∈ Ωp_t ∩ Metric.ball (0 : Euc N) (1 / 128) := ⟨⟨x, hxΩ, rfl⟩, hT_c ▸ ⟨x, hxB, rfl⟩⟩
      rw [hΩpt_g] at h1; have h2 := h1.2; rw [hlast_smul, hproj_smul] at h2
      refine ⟨hxB, ?_⟩
      dsimp only [g_phys]; have := mul_lt_mul_of_pos_left h2 hr_star_pos
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_star_pos), one_mul] at this
    · rintro ⟨hxB, hgt⟩
      have h1 : T x ∈ { y | y ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ g_ext (projHoriz hN y) < lastCoord hN y } := by
        refine ⟨hT_c ▸ ⟨x, hxB, rfl⟩, ?_⟩
        rw [hlast_smul, hproj_smul]; dsimp only [g_phys] at hgt
        have := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hr_star_pos)
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr_star_pos), one_mul] at this
      rw [← hΩpt_g] at h1; rcases h1.1 with ⟨w, hw, hweq⟩; exact ⟨hT_inj hweq ▸ hw, hxB⟩
  have hΩm_phys_graph : Ωm ∩ Metric.ball x₀ (r_star / 128) =
      { x | x ∈ Metric.ball x₀ (r_star / 128) ∧ lastCoord hN (Q₀ (x - x₀)) < g_phys (projHoriz hN (Q₀ (x - x₀))) } := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have hproj_smul : projHoriz hN (T x) = r_star⁻¹ • projHoriz hN (Q₀ (x - x₀)) := by ext i; simp [projHoriz, hT_eq]
    have hlast_smul : lastCoord hN (T x) = r_star⁻¹ * lastCoord hN (Q₀ (x - x₀)) := by simp [lastCoord, hT_eq]
    constructor
    · rintro ⟨hxΩ, hxB⟩
      have h1 : T x ∈ Ωm_t ∩ Metric.ball (0 : Euc N) (1 / 128) := ⟨⟨x, hxΩ, rfl⟩, hT_c ▸ ⟨x, hxB, rfl⟩⟩
      rw [hΩmt_g] at h1; have h2 := h1.2; rw [hlast_smul, hproj_smul] at h2
      refine ⟨hxB, ?_⟩
      dsimp only [g_phys]; have := mul_lt_mul_of_pos_left h2 hr_star_pos
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_star_pos), one_mul] at this
    · rintro ⟨hxB, hlt⟩
      have h1 : T x ∈ { y | y ∈ Metric.ball (0 : Euc N) (1 / 128) ∧ lastCoord hN y < g_ext (projHoriz hN y) } := by
        refine ⟨hT_c ▸ ⟨x, hxB, rfl⟩, ?_⟩
        rw [hlast_smul, hproj_smul]; dsimp only [g_phys] at hlt
        have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hr_star_pos)
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr_star_pos), one_mul] at this
      rw [← hΩmt_g] at h1; rcases h1.1 with ⟨w, hw, hweq⟩; exact ⟨hT_inj hweq ▸ hw, hxB⟩
  exact ⟨Q₀, g_phys, C_g_phys, hg_phys_cd, hg_phys_hold, hg_phys_zero, hg_phys_slope,
    hK_phys_graph, hΩp_phys_graph, hΩm_phys_graph⟩

/-- A `C^{1, γ}` graph on `B(x₀, c_rad)` is an embedded `C^{1, γ}` hypersurface on `B(x₀, c_rad)`. -/
private lemma sec9_graph_to_embedded_hypersurface {N : ℕ} (hN : 2 ≤ N)
    {K : Set (Euc N)} {x₀ : Euc N} {c_rad : ℝ} {γ : ℝ≥0}
    {Q₀ : Euc N ≃ₗᵢ[ℝ] Euc N} {g_phys : Euc (N - 1) → ℝ} {C_g_phys : ℝ≥0}
    (hg_phys_cd : ContDiff ℝ 1 g_phys)
    (hg_phys_hold : HolderOnWith C_g_phys γ (fderiv ℝ g_phys) (Metric.ball (0 : Euc (N - 1)) c_rad))
    (hK_phys_graph : K ∩ Metric.ball x₀ c_rad =
      { x | x ∈ Metric.ball x₀ c_rad ∧ lastCoord hN (Q₀ (x - x₀)) = g_phys (projHoriz hN (Q₀ (x - x₀))) }) :
    IsEmbeddedC1AlphaHypersurface hN K (Metric.ball x₀ c_rad) γ := by
  intro x ⟨hxK, hxB⟩
  let ρx := (c_rad - dist x x₀) / 2
  have hρx_pos : 0 < ρx := by dsimp only [ρx]; linarith [Metric.mem_ball.mp hxB]
  have hBρx_sub : Metric.ball x ρx ⊆ Metric.ball x₀ c_rad := fun y hy => by
    rw [Metric.mem_ball] at hy ⊢; dsimp only [ρx] at hy
    have hxB' : dist x x₀ < c_rad := Metric.mem_ball.mp hxB
    linarith [dist_triangle y x x₀]
  let yx := Q₀ (x - x₀)
  let x' := projHoriz hN yx
  have hx'_norm : ‖x'‖ ≤ dist x x₀ := by
    have hsq : ‖x'‖ ^ 2 ≤ ‖yx‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have hx'_coord : ∀ i : Fin (N - 1), x' i = yx ⟨i.val, by omega⟩ := fun _ => rfl
      simp_rw [hx'_coord]
      have h1 : (∑ i : Fin (N - 1), ‖yx ⟨i.val, by omega⟩‖ ^ 2) =
          ∑ i ∈ Finset.univ.filter (fun j : Fin N => j.val < N - 1), ‖yx i‖ ^ 2 := by
        refine Finset.sum_nbij (fun i : Fin (N - 1) => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt
        · intro i₁ _ i₂ _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val (n := N)) h)
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro _ _; rfl
      rw [h1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hyx_n : ‖yx‖ = dist x x₀ := by dsimp only [yx]; rw [Q₀.norm_map, dist_eq_norm]
    nlinarith [norm_nonneg x', norm_nonneg yx]
  have hx_eq : lastCoord hN yx = g_phys x' := by
    have hmem : x ∈ K ∩ Metric.ball x₀ c_rad := ⟨hxK, hxB⟩
    rw [hK_phys_graph] at hmem; exact hmem.2
  let gx : Euc (N - 1) → ℝ := fun z' => g_phys (x' + z') - g_phys x'
  have hgx_fderiv : ∀ z', fderiv ℝ gx z' = fderiv ℝ g_phys (x' + z') := fun z' => by
    have h1 : HasFDerivAt gx ((fderiv ℝ g_phys (x' + z')).comp (ContinuousLinearMap.id ℝ (Euc (N - 1))) - 0) z' :=
      ((hg_phys_cd.differentiable (by simp) _).hasFDerivAt.comp z'
        ((hasFDerivAt_const x' z').add (hasFDerivAt_id z') |>.congr_fderiv (by simp))).sub (hasFDerivAt_const _ z')
    simpa using h1.fderiv
  refine ⟨ρx, hρx_pos, hBρx_sub, Q₀, gx, C_g_phys, (hg_phys_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const,
    fun z₁ hz₁ z₂ hz₂ => by
      rw [hgx_fderiv z₁, hgx_fderiv z₂]
      have hs : ∀ z' ∈ Metric.ball (0 : Euc (N - 1)) ρx, x' + z' ∈ Metric.ball (0 : Euc (N - 1)) c_rad := fun z' hz' => by
        rw [Metric.mem_ball, dist_zero_right] at hz' ⊢
        calc ‖x' + z'‖ ≤ ‖x'‖ + ‖z'‖ := norm_add_le _ _
          _ < dist x x₀ + ρx := by linarith
          _ < c_rad := by dsimp only [ρx]; linarith [Metric.mem_ball.mp hxB]
      simpa [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub] using hg_phys_hold (x' + z₁) (hs z₁ hz₁) (x' + z₂) (hs z₂ hz₂),
    by simp [gx], ?_⟩
  ext w; simp only [mem_inter_iff, mem_ofPred_eq]
  have hproj_add : ∀ a b : Euc N, projHoriz hN (a + b) = projHoriz hN a + projHoriz hN b := fun a b => by ext i; simp [projHoriz]
  have hlast_add : ∀ a b : Euc N, lastCoord hN (a + b) = lastCoord hN a + lastCoord hN b := fun a b => by simp [lastCoord]
  have hcs : projHoriz hN (Q₀ (w - x₀)) = x' + projHoriz hN (Q₀ (w - x)) ∧
      lastCoord hN (Q₀ (w - x₀)) = g_phys x' + lastCoord hN (Q₀ (w - x)) := by
    have hre : w - x₀ = (x - x₀) + (w - x) := by abel
    rw [hre, map_add, hproj_add, hlast_add, hx_eq]; exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨hwK, hwB⟩
    have hmem : w ∈ K ∩ Metric.ball x₀ c_rad := ⟨hwK, hBρx_sub hwB⟩
    rw [hK_phys_graph] at hmem
    have h2 := hmem.2; rw [hcs.1, hcs.2] at h2
    refine ⟨hwB, ?_⟩; dsimp only [gx]; linarith
  · rintro ⟨hwB, heq⟩
    have h1 : w ∈ { q | q ∈ Metric.ball x₀ c_rad ∧ lastCoord hN (Q₀ (q - x₀)) = g_phys (projHoriz hN (Q₀ (q - x₀))) } :=
      ⟨hBρx_sub hwB, by rw [hcs.1, hcs.2]; dsimp only [gx] at heq; linarith⟩
    rw [← hK_phys_graph] at h1; exact ⟨h1.1, hwB⟩

/-- Perimeter almost-minimality on `B(x₀, r_star)` from `ω_u` power decay and `powerGauge` scaling
(factored out with opaque parameters to keep `theorem_1_1_main` fast). -/
private lemma sec9_perim_am_rs {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Ω : Set (Euc N)} {h₁ α : ℝ} {hh₁ : 0 ≤ h₁} {hα0 : 0 < α}
    (M : GriffithAlmostMinimizer Ω CE (powerGauge h₁ α hh₁ hα0))
    {x₀ : Euc N} {rbar r₂ r_star ε₁ D_el C_2 c_vol : ℝ} {Ωp Ωm : Set (Euc N)}
    (hrbar_pos : 0 < rbar) (hr₂_pos : 0 < r₂) (hr_star_pos : 0 < r_star)
    (hr_star_eq : r_star = r₂ / 2 / (200 * 100000))
    (hrs_le_bar : r_star ≤ rbar)
    (hε₁_pos : 0 < ε₁) (hε1_64 : 64 * ε₁ ≤ (10 : ℝ) ^ (-8 : ℤ))
    (hDel_pos : 0 < D_el) (hc_vol_pos : 0 < c_vol)
    (hC2_ge : CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * D_el * (48 * 100000 : ℝ) ^ α +
      (32 * 100000 : ℝ) ^ (N - 1) * (32 * 100000 : ℝ) ^ α ≤ C_2)
    (hbar_h : (powerGauge h₁ α hh₁ hα0).val rbar ≤ ε₁)
    (hBr2_sub : Metric.ball x₀ r₂ ⊆ Ω)
    (hΩp_open : IsOpen Ωp) (hΩm_open : IsOpen Ωm) (hΩ_disj : Disjoint Ωp Ωm)
    (hΩ_cov_half : Metric.ball x₀ (r₂ / 2) \ M.K = (Ωp ∪ Ωm) ∩ Metric.ball x₀ (r₂ / 2))
    (hperim_eq_half : ∀ V : Set (Euc N), IsOpen V → V ⊆ Metric.ball x₀ (r₂ / 2) →
      perimeter Ωp V = hausdorffEuc (N - 1) (M.K ∩ V))
    (hsep_all_r2 : ∀ w ∈ M.K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → Separates M.K w t)
    (hβ_all_r2 : ∀ w ∈ M.K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → betaK M.K w t ≤ ε₁)
    (hω_power : ∀ x ∈ M.K ∩ Metric.ball x₀ r₂, ∀ r : ℝ, 0 < r → r ≤ r₂ →
      omegaU M.u M.K Ω x r ≤ D_el * ε₁ * (r / rbar) ^ α)
    (hK_fin_r2 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₂) < ⊤)
    (hdens_half : ∀ z ∈ M.K ∩ Metric.ball x₀ (r₂ / 2), ∀ ρ : ℝ, 0 < ρ →
      Metric.ball z ρ ⊆ Metric.ball x₀ (r₂ / 2) →
      c_vol * ρ ^ N ≤ (volume (Ωp ∩ Metric.ball z ρ)).toReal ∧
      c_vol * ρ ^ N ≤ (volume (Ωm ∩ Metric.ball z ρ)).toReal) :
    ∀ (z : Euc N) (r : ℝ), 0 < r → Metric.ball z r ⊆ Metric.ball x₀ r_star →
      ∀ F : Set (Euc N), MeasurableSet F → closure (symmDiff F Ωp) ⊆ Metric.ball z r →
      perimeter Ωp (Metric.ball z r) ≤
        perimeter F (Metric.ball z r) + ENNReal.ofReal (C_2 * ε₁ * (r / r_star) ^ α * r ^ (N - 1)) := by
  let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
  have hCL_pos : 0 < ext.C_LL_ext := by linarith [ext.hC_LL_ext]
  intro z r hr hBz F hF_meas hsymm_cl
  have ham := perim_almost_min_from_omega_bound hN ext M (by positivity : 0 < r₂ / 2)
    (by positivity : 0 ≤ D_el * ε₁ * rbar ^ (-α)) (le_of_lt hα0)
    ((Metric.ball_subset_ball (by linarith)).trans hBr2_sub) hΩp_open hΩm_open hΩ_disj hΩ_cov_half hperim_eq_half
    (fun x hx R hR hRsub => by
      have hRle : R ≤ r₂ := by
        by_contra hgt; push Not at hgt
        have h1 := Metric.mem_ball.mp (hRsub (show x + (r₂ / 2) • eN ∈ Metric.ball x R by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]; linarith))
        have h2 := Metric.mem_ball.mp (hRsub (show x - (r₂ / 2) • eN ∈ Metric.ball x R by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]; linarith))
        have htri := dist_triangle (x + (r₂ / 2) • eN) x₀ (x - (r₂ / 2) • eN)
        rw [dist_comm x₀, dist_eq_norm] at htri
        have hre : (x + (r₂ / 2) • eN) - (x - (r₂ / 2) • eN) = r₂ • eN := by module
        rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, heN_norm, mul_one] at htri; linarith
      refine ⟨hsep_all_r2 x ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩ R hR hRle, ?_⟩
      have hβR := hβ_all_r2 x ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩ R hR hRle
      linarith)
    (fun x hx R hR hRle => by
      have h1 := hω_power x ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩ R hR (by linarith)
      rwa [Real.div_rpow (le_of_lt hR) (le_of_lt hrbar_pos), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hrbar_pos),
        show D_el * ε₁ * (R ^ α * rbar ^ (-α)) = D_el * ε₁ * rbar ^ (-α) * R ^ α by ring] at h1)
    (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K (Metric.ball_subset_ball (by linarith)))) hK_fin_r2)
    (fun x hx s hs => by
      have hx_half : x ∈ Metric.ball x₀ (r₂ / 2) := Metric.ball_subset_ball (by linarith) hx.2
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball (x := x₀) (ε := r₂ / 2)) x hx_half
      have hd := hdens_half x ⟨hx.1, hx_half⟩ (min s δ) (lt_min hs hδ)
        ((Metric.ball_subset_ball (min_le_right _ _)).trans hBδ)
      have hpos_v : 0 < c_vol * (min s δ) ^ N := by positivity
      have hp_ne : (Ωp ∩ Metric.ball x (min s δ)).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, measure_empty, ENNReal.toReal_zero] at hd; linarith [hd.1]
      have hm_ne : (Ωm ∩ Metric.ball x (min s δ)).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, measure_empty, ENNReal.toReal_zero] at hd; linarith [hd.2]
      exact ⟨hp_ne.mono (inter_subset_inter_right Ωp (Metric.ball_subset_ball (min_le_left _ _))),
        hm_ne.mono (inter_subset_inter_right Ωm (Metric.ball_subset_ball (min_le_left _ _)))⟩)
    hr (by rwa [← hr_star_eq]) F hF_meas hsymm_cl
  refine le_trans ham (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hhh_le : (powerGauge h₁ α hh₁ hα0).val (32 * 100000 * r) ≤ ε₁ * (32 * 100000 : ℝ) ^ α * (r / r_star) ^ α := by
    have h1 : (powerGauge h₁ α hh₁ hα0).val (32 * 100000 * r) =
        (powerGauge h₁ α hh₁ hα0).val rbar * ((32 * 100000 * r) / rbar) ^ α := by
      dsimp only [powerGauge]; rw [Real.div_rpow (by positivity) (le_of_lt hrbar_pos)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hrbar_pos α)]
    have hrat_le : (32 * 100000 * r) / rbar ≤ (32 * 100000) * (r / r_star) := by
      rw [show (32 * 100000) * (r / r_star) = (32 * 100000 * r) / r_star by ring]
      exact div_le_div_of_nonneg_left (by positivity) hr_star_pos hrs_le_bar
    have hpow_le := Real.rpow_le_rpow (by positivity) hrat_le (le_of_lt hα0)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow_le
    rw [h1]; exact le_trans (mul_le_mul hbar_h hpow_le (by positivity) (le_of_lt hε₁_pos)) (by nlinarith)
  have hrpow_r : rbar ^ (-α) * (48 * 100000 * r) ^ α ≤ (48 * 100000 : ℝ) ^ α * (r / r_star) ^ α := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hr), Real.rpow_neg (le_of_lt hrbar_pos),
      Real.div_rpow (le_of_lt hr) (le_of_lt hr_star_pos)]
    have h1 : (rbar ^ α)⁻¹ ≤ (r_star ^ α)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hr_star_pos α)
        (Real.rpow_le_rpow (le_of_lt hr_star_pos) hrs_le_bar (le_of_lt hα0))
    have hrew : (48 * 100000 : ℝ) ^ α * (r ^ α / r_star ^ α) = (r_star ^ α)⁻¹ * ((48 * 100000 : ℝ) ^ α * r ^ α) := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hcoeff1 : CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * (D_el * ε₁ * rbar ^ (-α)) * (48 * 100000 * r) ^ α ≤
      CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * D_el * (48 * 100000 : ℝ) ^ α * ε₁ * (r / r_star) ^ α := by
    calc CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * (D_el * ε₁ * rbar ^ (-α)) * (48 * 100000 * r) ^ α
        = (CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * D_el * ε₁) * (rbar ^ (-α) * (48 * 100000 * r) ^ α) := by ring
      _ ≤ (CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * D_el * ε₁) * ((48 * 100000 : ℝ) ^ α * (r / r_star) ^ α) :=
          mul_le_mul_of_nonneg_left hrpow_r (by positivity)
      _ = _ := by ring
  have hcoeff2 : (powerGauge h₁ α hh₁ hα0).val (32 * 100000 * r) * (32 * 100000 : ℝ) ^ (N - 1) ≤
      (32 * 100000 : ℝ) ^ (N - 1) * (32 * 100000 : ℝ) ^ α * ε₁ * (r / r_star) ^ α := by
    have := mul_le_mul_of_nonneg_right hhh_le (by positivity : (0 : ℝ) ≤ (32 * 100000 : ℝ) ^ (N - 1))
    linarith
  have hsum_c : CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * (D_el * ε₁ * rbar ^ (-α)) * (48 * 100000 * r) ^ α +
      (powerGauge h₁ α hh₁ hα0).val (32 * 100000 * r) * (32 * 100000 : ℝ) ^ (N - 1) ≤ C_2 * ε₁ * (r / r_star) ^ α := by
    have := mul_le_mul_of_nonneg_right hC2_ge (by positivity : 0 ≤ ε₁ * (r / r_star) ^ α)
    linarith
  exact mul_le_mul_of_nonneg_right hsum_c (pow_nonneg (le_of_lt hr) _)

set_option maxHeartbeats 2000000 in
/-- **Theorem 1.1** gives `ε`-regularity without a separation assumption for `N ≥ 2`,
given `PublishedExternalInputs` (including the paper steps listed in the README). -/
theorem theorem_1_1_main {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Theorem_1_1_Statement N hN CE α hα0 hα1 := by
  classical
  set eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
  have hC0_pos : 0 < CE.C₀ := lt_of_lt_of_le CE.hc₀ CE.hC₀
  have hCL_pos : 0 < ext.C_LL_ext := by linarith [ext.hC_LL_ext]
  have hvolN_pos : 0 < unitBallVol N := by
    have hN0 : N ≠ 0 := by omega
    unfold unitBallVol; simp only [hN0, ↓reduceIte]
    exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)) (ne_of_lt measure_ball_lt_top)
  -- Collect all upstream constants
  obtain ⟨eps_van, heps_van_pos, heps_van_le, hvan⟩ := lemma_7_1_vanishing hN ext
  obtain ⟨C_el, hC_el_ge1, hel⟩ := prop_8_4_energy_decay hN ext
  obtain ⟨C_mscale, hC_mscale_ge1, hmscale⟩ := lemma_8_2_bad_mass_scale hN ext
  obtain ⟨eps0_m2, heps0_m2_pos, _, hmscale_half⟩ := hmscale (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C_flat, hC_flat_ge2, heta_scale⟩ := lemma_6_4_eta_scale hN ext
  obtain ⟨C_jump, hC_jump_ge1, hjump⟩ := prop_6_6_jump_scale hN ext
  let eps_jump_lam : ℝ := (1 / (4 * C_jump)) ^ (4 * (N - 1))
  have heps_jl_pos : 0 < eps_jump_lam := by dsimp only [eps_jump_lam]; positivity
  obtain ⟨M_bridge, hM_bridge_ge1, hbridge⟩ := jumpNorm_ge_half_jumpNormWith hN ext
  -- Step 1 constants: b₁ for ω_u power decay
  let b₁ : ℝ := min (1 / 4) ((2 * C_el)⁻¹ ^ ((1 - α)⁻¹))
  have hb₁_pos : 0 < b₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hb₁_le : b₁ ≤ 1 / 4 := min_le_left _ _
  have hb₁_contr : C_el * b₁ ≤ (1 / 2) * b₁ ^ α := by
    have h1 : b₁ ≤ (2 * C_el)⁻¹ ^ ((1 - α)⁻¹) := min_le_right _ _
    have hpow : b₁ ^ (1 - α) ≤ (2 * C_el)⁻¹ := by
      calc b₁ ^ (1 - α) ≤ ((2 * C_el)⁻¹ ^ ((1 - α)⁻¹)) ^ (1 - α) :=
            Real.rpow_le_rpow (le_of_lt hb₁_pos) h1 (by linarith)
        _ = (2 * C_el)⁻¹ := by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have hmul : b₁ = b₁ ^ (1 - α) * b₁ ^ α := by
      rw [← Real.rpow_add hb₁_pos, sub_add_cancel, Real.rpow_one]
    conv_lhs => rw [hmul]
    calc C_el * (b₁ ^ (1 - α) * b₁ ^ α) = (C_el * b₁ ^ (1 - α)) * b₁ ^ α := by ring
      _ ≤ (C_el * (2 * C_el)⁻¹) * b₁ ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (Real.rpow_nonneg (le_of_lt hb₁_pos) _)
      _ = (1 / 2) * b₁ ^ α := by field_simp [ne_of_gt (by linarith : 0 < C_el)]
  obtain ⟨C_el_b1, eps_el_b1, hCelb1_ge1, heps_elb1_pos, hel_b1⟩ := hel b₁ hb₁_pos (by linarith)
  let D_el : ℝ := (160 : ℝ) ^ α * b₁ ^ (-((N - 1 : ℕ) : ℝ) - α) * (1 + 2 * C_el_b1 * b₁ ^ (-α))
  have hDel_pos : 0 < D_el := by dsimp only [D_el]; positivity
  -- Step 2 constants (independent of r₀, r̄₀, θ!)
  let c_vol : ℝ := (1 / 4 : ℝ) ^ N * unitBallVol N
  have hc_vol_pos : 0 < c_vol := by dsimp only [c_vol]; positivity
  let C_2 : ℝ := max 1 (CE.C₀ * ext.C_LL_ext * (48 * 100000 : ℝ) ^ (N - 1) * D_el * (48 * 100000 : ℝ) ^ α +
    (32 * 100000 : ℝ) ^ (N - 1) * (32 * 100000 : ℝ) ^ α)
  have hC2_ge1 : 1 ≤ C_2 := le_max_left _ _
  obtain ⟨ε_a, C_7, C_9, hε_a_pos, hε_a_le, hC7_ge1, hC9_ge1, hstep2_A⟩ :=
    step2_tilt_excess_holder_normal hN ext α C_2 hα0 hα1 hC2_ge1
  obtain ⟨ε_b, hε_b_pos, hε_b_le, hstep2_B⟩ :=
    step2_holder_normal_to_c1alpha_graph hN ext α c_vol C_7 C_9 hα0 hα1 hc_vol_pos hC7_ge1 hC9_ge1
  -- ε₁ → ε₂ → ε₃ → (ε₄, θ) → (ε₀, c)
  let ε₁ : ℝ := min (min (1 / 1000) ((10 : ℝ) ^ (-8 : ℤ) / 64))
    (min (min ext.eps_Ahlf eps_van) (min eps_el_b1 (min ε_a ε_b)))
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (lt_min ext.heps_Ahlf.1 heps_van_pos) (lt_min heps_elb1_pos (lt_min hε_a_pos hε_b_pos)))
  obtain ⟨ε₂, hε₂_pos, hε₂_le, hjoint⟩ := lemma_9_1_joint_small hN ext ε₁ hε₁_pos
  let C_shift : ℝ := 4 + (2 : ℝ) ^ (N - 1) + C_flat * (2 : ℝ) ^ (N - 1) +
    2 * C_mscale * (2 : ℝ) ^ (N - 1) + 4
  have hCshift_pos : 0 < C_shift := by dsimp only [C_shift]; positivity
  let ε₃ : ℝ := min (min (ε₂ / C_shift) ε₁)
    (min (min ext.eps_Ahlf eps0_m2) (min eps_jump_lam (1 / 100)))
  have hε₃_pos : 0 < ε₃ := lt_min (lt_min (by positivity) hε₁_pos)
    (lt_min (lt_min ext.heps_Ahlf.1 heps0_m2_pos) (lt_min heps_jl_pos (by norm_num)))
  obtain ⟨ε₄, θ, hε₄_pos, hε₄_le, hθ_pos, hθ_lt1, hinit⟩ := lemma_9_2_init hN ext ε₃ hε₃_pos
  let ε₀ : ℝ := min (1 / 2) (min (1 / 8) (min ext.eps_Ahlf (min (1 / M_bridge) (min (ε₄ / 2) (θ / 4)))))
  let c_rad_frac : ℝ := θ / (160 * 400 * 100000 * 128)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min (by norm_num) (lt_min ext.heps_Ahlf.1
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hε₀_le : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hc_pos : 0 < c_rad_frac := by dsimp only [c_rad_frac]; positivity
  have hc_lt1 : c_rad_frac < 1 := by dsimp only [c_rad_frac]; linarith
  refine ⟨ε₀, c_rad_frac, hε₀_pos, hε₀_le, hc_pos, hc_lt1, ?_⟩
  intro Ω h₁ hh₁ M x₀ r₀ hx₀ hr₀ hB_Ω ν₀ hν₀_opt hj_with_pos hsmall0
  let h := powerGauge h₁ α hh₁ hα0
  have hβ0_nn : 0 ≤ betaK M.K x₀ r₀ := betaK_nonneg hN hr₀ hx₀
  have hh0_nn : 0 ≤ h.val r₀ := h.nonneg r₀ hr₀
  have hβ0_le : betaK M.K x₀ r₀ ≤ 1 / 8 := by
    have : ε₀ ≤ 1 / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [inv_nonneg.mpr (le_of_lt hj_with_pos)]
  have hh0_le : h.val r₀ ≤ ext.eps_Ahlf := by
    have : ε₀ ≤ ext.eps_Ahlf := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [inv_nonneg.mpr (le_of_lt hj_with_pos)]
  have hj_ge_M : M_bridge ≤ jumpNormWith M.u M.K Ω x₀ r₀ ν₀ := by
    have h1 : (jumpNormWith M.u M.K Ω x₀ r₀ ν₀)⁻¹ ≤ 1 / M_bridge := by
      have : ε₀ ≤ 1 / M_bridge := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      linarith
    have h2 := inv_anti₀ (inv_pos.mpr hj_with_pos) h1
    rwa [inv_inv, one_div, inv_inv] at h2
  have hj_half := hbridge M x₀ ν₀ r₀ hr₀ hx₀ hB_Ω hh0_le hβ0_le hν₀_opt hj_ge_M
  have hj_pos : 0 < jumpNorm M.u M.K Ω x₀ r₀ := by linarith
  have hsmall_init : betaK M.K x₀ r₀ + (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ + h.val r₀ ≤ ε₄ := by
    have hj_inv : (jumpNorm M.u M.K Ω x₀ r₀)⁻¹ ≤ 2 * (jumpNormWith M.u M.K Ω x₀ r₀ ν₀)⁻¹ := by
      have h1 := inv_anti₀ (by positivity : 0 < (1 / 2) * jumpNormWith M.u M.K Ω x₀ r₀ ν₀) hj_half
      rw [mul_inv, one_div, inv_inv] at h1; exact h1
    have hε4 : ε₀ ≤ ε₄ / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    linarith
  -- Step 1: Initialize at rbar = θ r₀
  set rbar : ℝ := θ * r₀
  have hrbar_pos : 0 < rbar := mul_pos hθ_pos hr₀
  have hBrbar_sub : Metric.ball x₀ rbar ⊆ Ω := (Metric.ball_subset_ball (by nlinarith)).trans hB_Ω
  obtain ⟨hj_rbar_pos, hinit_rbar⟩ := hinit M x₀ r₀ hr₀ hx₀ hB_Ω hj_pos hsmall_init
  have hβbar_half : betaK M.K x₀ rbar ≤ 1 / 2 := by
    have h1 := lemma_6_2_beta_scale hN M.K x₀ x₀ r₀ rbar hr₀ hrbar_pos hx₀ hx₀ (Metric.ball_subset_ball (by nlinarith))
    have hεθ : betaK M.K x₀ r₀ ≤ θ / 4 := by
      have : ε₀ ≤ θ / 4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
      linarith [inv_nonneg.mpr (le_of_lt hj_with_pos)]
    have h2 : 2 * r₀ / rbar * (θ / 4) = 1 / 2 := by dsimp only [rbar]; field_simp [ne_of_gt hθ_pos, ne_of_gt hr₀]; ring
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hεθ (by positivity)) (le_of_eq h2))
  obtain ⟨E_bar, hEbar_min⟩ := exists_min_sep_ext_ball hN ext M hrbar_pos hx₀ hBrbar_sub
    (le_trans (h.mono rbar r₀ hrbar_pos (by nlinarith)) hh0_le) hβbar_half
  have hbar_sum := hinit_rbar E_bar hEbar_min
  have hβbar_nn : 0 ≤ betaK M.K x₀ rbar := betaK_nonneg hN hrbar_pos hx₀
  have hωbar_nn : 0 ≤ omegaU M.u M.K Ω x₀ rbar := omegaU_nonneg hrbar_pos
  have hmbar_nn : 0 ≤ badMass M.K E_bar (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rbar := by
    unfold badMass; exact mul_nonneg (zpow_nonneg (le_of_lt hrbar_pos) _) ENNReal.toReal_nonneg
  have hηbar_nn : 0 ≤ etaK M.K x₀ rbar := etaK_nonneg hrbar_pos
  have hjbar_nn : 0 ≤ (jumpNorm M.u M.K Ω x₀ rbar)⁻¹ := inv_nonneg.mpr (le_of_lt hj_rbar_pos)
  have hhbar_nn : 0 ≤ h.val rbar := h.nonneg rbar hrbar_pos
  have hε3_Ahlf : ε₃ ≤ ext.eps_Ahlf := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε3_m2 : ε₃ ≤ eps0_m2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε3_jl : ε₃ ≤ eps_jump_lam := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε3_100 : ε₃ ≤ 1 / 100 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Joint smallness ≤ ε₁ for EVERY x ∈ M.K ∩ B(x₀, rbar / 4) and 0 < r ≤ rbar / 2!
  have hjoint_all : ∀ x ∈ M.K ∩ Metric.ball x₀ (rbar / 4), ∀ r : ℝ, 0 < r → r ≤ rbar / 2 →
      betaK M.K x r + omegaU M.u M.K Ω x r + etaK M.K x r + h.val r ≤ ε₁ := by
    intro x ⟨hxK, hxB⟩ r hr hr_le
    have hBx2_sub : Metric.ball x (rbar / 2) ⊆ Metric.ball x₀ rbar := fun y hy => by
      rw [Metric.mem_ball] at hy hxB ⊢; linarith [dist_triangle y x x₀]
    have hBx2_9 : Metric.ball x (9 * (rbar / 2) / 10) ⊆ Metric.ball x₀ (9 * rbar / 10) := fun y hy => by
      rw [Metric.mem_ball] at hy hxB ⊢; linarith [dist_triangle y x x₀]
    have hβ_sh : betaK M.K x (rbar / 2) ≤ 4 * betaK M.K x₀ rbar := by
      have h1 := lemma_6_2_beta_scale hN M.K x₀ x rbar (rbar / 2) hrbar_pos (by positivity) hx₀ hxK hBx2_sub
      have h4 : 2 * rbar / (rbar / 2) = 4 := by field_simp [ne_of_gt hrbar_pos]; ring
      rwa [h4] at h1
    have hω_sh : omegaU M.u M.K Ω x (rbar / 2) ≤ (2 : ℝ) ^ (N - 1) * omegaU M.u M.K Ω x₀ rbar := by
      have hint_bar := ahlfors_integrable_ball hN ext M hrbar_pos hBrbar_sub (by linarith)
      have hle_int : (∫ y in Metric.ball x (rbar / 2) \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y)) ≤
          ∫ y in Metric.ball x₀ rbar \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) y) :=
        setIntegral_mono_set hint_bar (ae_of_all _ fun y => by
          unfold frobNormSq frobInner; exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _)
          (Eventually.of_forall (fun y ⟨hy1, hy2⟩ => ⟨hBx2_sub hy1, hy2⟩))
      unfold omegaU
      have hpow : (rbar / 2) ^ (1 - (N : ℤ)) = (2 : ℝ) ^ (N - 1) * rbar ^ (1 - (N : ℤ)) := by
        have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
        field_simp [ne_of_gt (pow_pos hrbar_pos (N - 1))]
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_int (zpow_nonneg (le_of_lt hrbar_pos) _)) (by positivity)
    have hη_sh : etaK M.K x (rbar / 2) ≤ C_flat * (2 : ℝ) ^ (N - 1) * etaK M.K x₀ rbar := by
      have hK_cl_bar : IsRelClosedIn (M.K ∩ Metric.ball x₀ rbar) (Metric.ball x₀ rbar) := by
        obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
        refine ⟨inter_subset_right, FK, hFK, ?_⟩
        rw [hKF, inter_assoc, inter_eq_right.mpr hBrbar_sub]
      have hK_fin_bar : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ rbar) < ⊤ :=
        lt_of_le_of_lt (ext.ahlfors_regularity M x₀ rbar hrbar_pos hBrbar_sub (by linarith)).2.1 ENNReal.ofReal_lt_top
      have hβE_bar : betaK E_bar x₀ rbar ≤ betaK M.K x₀ rbar := by
        obtain ⟨νb, hνb, _, _, _, hslab, _, _⟩ := hEbar_min.1
        have hνn : ‖νb‖ = 1 := by simpa [Metric.mem_sphere] using hνb.1
        have hdir : betaKDir E_bar x₀ rbar νb ≤ betaK M.K x₀ rbar := by
          unfold betaKDir; rw [inv_mul_le_iff₀ hrbar_pos]
          refine csSup_le ⟨|inner ℝ (x₀ - x₀) νb|, x₀, ⟨hEbar_min.1.choose_spec.2.2.2.1 ⟨hx₀, Metric.mem_ball_self hrbar_pos⟩,
            Metric.mem_ball_self hrbar_pos⟩, rfl⟩ ?_
          rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩; linarith [hslab y hyE]
        refine le_trans (csInf_le ⟨0, ?_⟩ ⟨νb, hνb.1, rfl⟩) hdir
        rintro _ ⟨u, _, rfl⟩; unfold betaKDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hrbar_pos)) ?_
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E_bar ∩ Metric.ball x₀ rbar)) := by
          refine ⟨rbar * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
        exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
          (le_csSup hbdd ⟨x₀, ⟨hEbar_min.1.choose_spec.2.2.2.1 ⟨hx₀, Metric.mem_ball_self hrbar_pos⟩, Metric.mem_ball_self hrbar_pos⟩, rfl⟩)
      have hK_cl_raw : IsRelClosedIn (M.K ∩ Metric.ball x₀ rbar) (Metric.ball x₀ rbar) := hK_cl_bar
      -- Apply heta_scale directly to (M.K ∩ Metric.ball x₀ rbar) or M.K!
      -- Actually `lemma_6_4_eta_scale` needs `IsRelClosedIn K (ball x₀ rbar)` — use `K' := M.K ∩ Metric.ball x₀ rbar`!
      have hK'_coral : IsCoral (M.K ∩ Metric.ball x₀ rbar) := fun y ⟨hyK, hyB⟩ t ht => by
        obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
        have hsub : M.K ∩ Metric.ball y (min t δ) ⊆ (M.K ∩ Metric.ball x₀ rbar) ∩ Metric.ball y t := fun w ⟨hwK, hwB⟩ =>
          ⟨⟨hwK, hBδ (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩, Metric.ball_subset_ball (min_le_left _ _) hwB⟩
        exact lt_of_lt_of_le (M.hK_coral y hyK (min t δ) (lt_min ht hδ)) (measure_mono hsub)
      have hβK'_eq : ∀ z s, Metric.ball z s ⊆ Metric.ball x₀ rbar → betaK (M.K ∩ Metric.ball x₀ rbar) z s = betaK M.K z s :=
        fun z s hsub => by
          have hd : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ rbar) z s u = betaKDir M.K z s u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hsub]
          unfold betaK; congr 1; ext v; simp only [mem_image]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hd]⟩)
      have hCsep_eq : ∀ z s, Metric.ball z s ⊆ Metric.ball x₀ rbar →
          Csep (M.K ∩ Metric.ball x₀ rbar) z s = Csep M.K z s ∧ etaK (M.K ∩ Metric.ball x₀ rbar) z s = etaK M.K z s :=
        fun z s hsub => by
          have hbe := hβK'_eq z s hsub
          have hd : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ rbar) z s u = betaKDir M.K z s u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hsub]
          have hC : Csep (M.K ∩ Metric.ball x₀ rbar) z s = Csep M.K z s := by
            ext E; simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hd, hbe, inter_assoc, inter_eq_right.mpr hsub]
            refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun hEcl =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
            have hsdiff : E \ (M.K ∩ Metric.ball x₀ rbar) = E \ M.K := by
              ext y; simp only [Set.mem_sdiff, mem_inter_iff]
              exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hsub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
            rw [hsdiff]
          refine ⟨hC, ?_⟩
          unfold etaK; rw [hC]; congr 2
          ext t; simp only [mem_image]
          constructor <;> rintro ⟨E, hE, rfl⟩ <;> refine ⟨E, hE, ?_⟩
          · have hEcl := hE.choose_spec.2.1
            have hsdiff : E \ (M.K ∩ Metric.ball x₀ rbar) = E \ M.K := by
              ext y; simp only [Set.mem_sdiff, mem_inter_iff]
              exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hsub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
            rw [hsdiff]
          · have hEcl := hE.choose_spec.2.1
            have hsdiff : E \ (M.K ∩ Metric.ball x₀ rbar) = E \ M.K := by
              ext y; simp only [Set.mem_sdiff, mem_inter_iff]
              exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hsub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
            rw [hsdiff]
      have hEbar_min' : IsMinSepExt (M.K ∩ Metric.ball x₀ rbar) E_bar x₀ rbar := by
        have hce := hCsep_eq x₀ rbar subset_rfl
        refine ⟨hce.1.symm ▸ hEbar_min.1, ?_⟩
        rw [hce.2]
        have hEcl := hEbar_min.1.choose_spec.2.1
        have hsdiff : E_bar \ (M.K ∩ Metric.ball x₀ rbar) = E_bar \ M.K := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff]
          exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hEcl.1 hyE⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
        rw [hsdiff]; exact hEbar_min.2
      have hsc := heta_scale (M.K ∩ Metric.ball x₀ rbar) E_bar x₀ x rbar (rbar / 2) (rbar / 2)
        hrbar_pos hK_cl_bar hK'_coral ⟨hx₀, Metric.mem_ball_self hrbar_pos⟩
        (by rw [hβK'_eq x₀ rbar subset_rfl]; linarith)
        (by rwa [inter_assoc, inter_self]) hEbar_min'
        ⟨⟨hxK, Metric.ball_subset_ball (by linarith) hxB⟩, Metric.ball_subset_ball (by linarith) hxB⟩
        (by linarith) hBx2_sub (by positivity) le_rfl (fun t ht1 ht2 => by
          have ht_eq : t = rbar / 2 := le_antisymm ht2 ht1
          subst ht_eq
          have h1 := lemma_6_2_beta_scale hN E_bar x₀ x rbar (rbar / 2) hrbar_pos (by positivity)
            (hEbar_min.1.choose_spec.2.2.2.1 ⟨hx₀, Metric.mem_ball_self hrbar_pos⟩)
            (hEbar_min.1.choose_spec.2.2.2.1 ⟨hxK, Metric.ball_subset_ball (by linarith) hxB⟩) hBx2_sub
          have h4 : 2 * rbar / (rbar / 2) = 4 := by field_simp [ne_of_gt hrbar_pos]; ring
          rw [h4] at h1; linarith)
      rw [(hCsep_eq x (rbar / 2) hBx2_sub).2, (hCsep_eq x₀ rbar subset_rfl).2,
        show rbar / (rbar / 2) = 2 by field_simp [ne_of_gt hrbar_pos]] at hsc
      exact hsc
    have hβx_half : betaK M.K x (rbar / 2) ≤ 1 / 2 := by linarith
    obtain ⟨E_x, hEx_min⟩ := exists_min_sep_ext_ball hN ext M (by positivity : 0 < rbar / 2) hxK
      (hBx2_sub.trans hBrbar_sub)
      (le_trans (h.mono (rbar / 2) rbar (by positivity) (by linarith)) (by linarith)) hβx_half
    have hm_sh : badMass M.K E_x (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x (rbar / 2) ≤
        C_mscale * (2 : ℝ) ^ (N - 1) *
          (badMass M.K E_bar (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rbar + etaK M.K x₀ rbar) := by
      have h1 := hmscale_half M x₀ x rbar (rbar / 2) E_bar E_x hrbar_pos hx₀ hBrbar_sub
        (by linarith) (by linarith) ⟨hxK, Metric.ball_subset_ball (by linarith) hxB⟩ (by linarith) hBx2_9 hEbar_min hEx_min
      have hrat : rbar / (rbar / 2) = 2 := by field_simp [ne_of_gt hrbar_pos]
      rwa [hrat] at h1
    have hj_sh : 0 < jumpNorm M.u M.K Ω x (rbar / 2) ∧
        (jumpNorm M.u M.K Ω x (rbar / 2))⁻¹ ≤ 2 * (jumpNorm M.u M.K Ω x₀ rbar)⁻¹ := by
      have hj_ge1 : 1 ≤ jumpNorm M.u M.K Ω x₀ rbar := by
        have h1 : (jumpNorm M.u M.K Ω x₀ rbar)⁻¹ ≤ 1 := by linarith
        have h2 := inv_anti₀ (inv_pos.mpr hj_rbar_pos) h1
        rwa [inv_inv, inv_one] at h2
      have hjs := (hjump 1 (1 / 2) zero_lt_one (by norm_num) (by norm_num) M x₀ rbar hrbar_pos hx₀ hBrbar_sub
        (by linarith) hj_ge1 (by norm_num; linarith)
        (by change omegaU M.u M.K Ω x₀ rbar ≤ eps_jump_lam; linarith)).2 rfl rfl x ⟨hxK, hxB⟩
      have hpos_x : 0 < jumpNorm M.u M.K Ω x (rbar / 2) :=
        lt_of_lt_of_le (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hj_rbar_pos) hjs
      refine ⟨hpos_x, ?_⟩
      have h1 := inv_anti₀ (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hj_rbar_pos) hjs
      rw [mul_inv, inv_inv] at h1
      have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have hh_sh : h.val (rbar / 2) ≤ h.val rbar := h.mono (rbar / 2) rbar (by positivity) (by linarith)
    have hsum_x : betaK M.K x (rbar / 2) + omegaU M.u M.K Ω x (rbar / 2) +
        badMass M.K E_x (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x (rbar / 2) +
        etaK M.K x (rbar / 2) + (jumpNorm M.u M.K Ω x (rbar / 2))⁻¹ + h.val (rbar / 2) ≤ ε₂ := by
      have hε3_le : ε₃ ≤ ε₂ / C_shift := le_trans (min_le_left _ _) (min_le_left _ _)
      have hCε : C_shift * ε₃ ≤ ε₂ := by
        have := mul_le_mul_of_nonneg_left hε3_le (le_of_lt hCshift_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hCshift_pos)] at this
      have h1 : betaK M.K x (rbar / 2) + omegaU M.u M.K Ω x (rbar / 2) +
          badMass M.K E_x (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x (rbar / 2) +
          etaK M.K x (rbar / 2) + (jumpNorm M.u M.K Ω x (rbar / 2))⁻¹ + h.val (rbar / 2) ≤
          C_shift * (betaK M.K x₀ rbar + omegaU M.u M.K Ω x₀ rbar +
            badMass M.K E_bar (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x₀ rbar +
            etaK M.K x₀ rbar + (jumpNorm M.u M.K Ω x₀ rbar)⁻¹ + h.val rbar) := by
        have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num)
        have hC_ge_4 : 4 ≤ C_shift := by dsimp only [C_shift]; linarith [mul_nonneg (by linarith [hC_flat_ge2] : 0 ≤ C_flat) (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1)), mul_nonneg (by linarith [hC_mscale_ge1] : 0 ≤ C_mscale) (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1))]
        have hC_ge_2N : (2 : ℝ) ^ (N - 1) ≤ C_shift := by dsimp only [C_shift]; linarith [mul_nonneg (by linarith [hC_flat_ge2] : 0 ≤ C_flat) (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1)), mul_nonneg (by linarith [hC_mscale_ge1] : 0 ≤ C_mscale) (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1))]
        have hC_ge_m : C_mscale * (2 : ℝ) ^ (N - 1) ≤ C_shift := by dsimp only [C_shift]; linarith [mul_nonneg (by linarith [hC_flat_ge2] : 0 ≤ C_flat) (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1)), mul_nonneg (by linarith [hC_mscale_ge1] : 0 ≤ C_mscale) (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1))]
        have hC_ge_η : (C_flat + C_mscale) * (2 : ℝ) ^ (N - 1) ≤ C_shift := by dsimp only [C_shift]; linarith [mul_nonneg (by linarith [hC_mscale_ge1] : 0 ≤ C_mscale) (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1))]
        have hb1 := mul_le_mul_of_nonneg_right hC_ge_4 hβbar_nn
        have hb2 := mul_le_mul_of_nonneg_right hC_ge_2N hωbar_nn
        have hb3 := mul_le_mul_of_nonneg_right hC_ge_m hmbar_nn
        have hb4 := mul_le_mul_of_nonneg_right hC_ge_η hηbar_nn
        have hb5 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ C_shift) hjbar_nn
        have hb6 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ C_shift) hhbar_nn
        linarith only [hβ_sh, hω_sh, hm_sh, hη_sh, hj_sh.2, hh_sh, hb1, hb2, hb3, hb4, hb5, hb6]
      linarith only [h1, hCε, hbar_sum, mul_le_mul_of_nonneg_left hbar_sum (le_of_lt hCshift_pos)]
    -- Dyadic bootstrap to instantiate E_r for every r ∈ (0, rbar / 2]!
    have hboot : ∀ k : ℕ, ∀ t : ℝ, (1 / 2 : ℝ) ^ (k + 1) * (rbar / 2) ≤ t → t ≤ (1 / 2 : ℝ) ^ k * (rbar / 2) →
        betaK M.K x t + omegaU M.u M.K Ω x t + etaK M.K x t + h.val t ≤ ε₁ := by
      intro k
      induction k with
      | zero =>
        intro t ht_lo ht_hi
        simp only [pow_zero, one_mul] at ht_lo ht_hi
        have ht_pos : 0 < t := by linarith
        have hβt : betaK M.K x t ≤ 1 / 2 := by
          have h1 := lemma_6_2_beta_scale hN M.K x x (rbar / 2) t (by positivity) ht_pos hxK hxK (Metric.ball_subset_ball ht_hi)
          have h4 : 2 * (rbar / 2) / t ≤ 4 := by rw [div_le_iff₀ ht_pos]; linarith
          have hβx_le : betaK M.K x (rbar / 2) ≤ ε₂ := by
            have h0 : 0 ≤ omegaU M.u M.K Ω x (rbar / 2) := omegaU_nonneg (by positivity)
            have h1' : 0 ≤ badMass M.K E_x (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x (rbar / 2) := by
              unfold badMass; exact mul_nonneg (zpow_nonneg (by positivity) _) ENNReal.toReal_nonneg
            have h2' : 0 ≤ etaK M.K x (rbar / 2) := etaK_nonneg (by positivity)
            have h3' : 0 ≤ (jumpNorm M.u M.K Ω x (rbar / 2))⁻¹ := inv_nonneg.mpr (le_of_lt hj_sh.1)
            have h4' : 0 ≤ h.val (rbar / 2) := h.nonneg _ (by positivity)
            linarith
          have hε1_1000 : ε₁ ≤ 1 / 1000 := le_trans (min_le_left _ _) (min_le_left _ _)
          nlinarith [betaK_nonneg hN (by positivity : 0 < rbar / 2) hxK]
        obtain ⟨E_t, hEt_min⟩ := exists_min_sep_ext_ball hN ext M ht_pos hxK
          ((Metric.ball_subset_ball ht_hi).trans (hBx2_sub.trans hBrbar_sub))
          (le_trans (h.mono t rbar ht_pos (by linarith)) (by linarith)) hβt
        obtain ⟨hj_t, hres_t⟩ := hjoint M x (rbar / 2) E_x (by positivity) hxK (hBx2_sub.trans hBrbar_sub)
          hEx_min hj_sh.1 hsum_x t ht_pos ht_hi
        have ht_sum := hres_t E_t hEt_min
        have hm_nn : 0 ≤ badMass M.K E_t (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x t := by
          unfold badMass; exact mul_nonneg (zpow_nonneg (le_of_lt ht_pos) _) ENNReal.toReal_nonneg
        linarith [inv_nonneg.mpr (le_of_lt hj_t)]
      | succ k ih =>
        intro t ht_lo ht_hi
        set tprev := (1 / 2 : ℝ) ^ (k + 1) * (rbar / 2)
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
        have htprev_pos : 0 < tprev := by dsimp only [tprev]; positivity
        have hprev := ih tprev le_rfl (by dsimp only [tprev]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])
        have hβprev : betaK M.K x tprev ≤ ε₁ := by
          linarith [omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x) htprev_pos,
            etaK_nonneg (K := M.K) (x₀ := x) htprev_pos, h.nonneg tprev htprev_pos]
        have hβt : betaK M.K x t ≤ 1 / 2 := by
          have h1 := lemma_6_2_beta_scale hN M.K x x tprev t htprev_pos ht_pos hxK hxK (Metric.ball_subset_ball ht_hi)
          have h4 : 2 * tprev / t ≤ 4 := by
            rw [div_le_iff₀ ht_pos]; dsimp only [tprev]; rw [pow_succ] at ht_lo; linarith
          have hε1_1000 : ε₁ ≤ 1 / 1000 := le_trans (min_le_left _ _) (min_le_left _ _)
          nlinarith [betaK_nonneg hN htprev_pos hxK]
        have ht_le_bar2 : t ≤ rbar / 2 := by
          have hpow1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hmul1 : (1 / 2 : ℝ) ^ (k + 1) * (rbar / 2) ≤ 1 * (rbar / 2) :=
            mul_le_mul_of_nonneg_right hpow1 (by positivity)
          calc t ≤ tprev := ht_hi
            _ = (1 / 2 : ℝ) ^ (k + 1) * (rbar / 2) := rfl
            _ ≤ 1 * (rbar / 2) := hmul1
            _ = rbar / 2 := one_mul _
        obtain ⟨E_t, hEt_min⟩ := exists_min_sep_ext_ball hN ext M ht_pos hxK
          ((Metric.ball_subset_ball ht_le_bar2).trans (hBx2_sub.trans hBrbar_sub))
          (le_trans (h.mono t rbar ht_pos (by linarith)) (by linarith)) hβt
        obtain ⟨hj_t, hres_t⟩ := hjoint M x (rbar / 2) E_x (by positivity) hxK (hBx2_sub.trans hBrbar_sub)
          hEx_min hj_sh.1 hsum_x t ht_pos ht_le_bar2
        have ht_sum := hres_t E_t hEt_min
        have hm_nn : 0 ≤ badMass M.K E_t (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x t := by
          unfold badMass; exact mul_nonneg (zpow_nonneg (le_of_lt ht_pos) _) ENNReal.toReal_nonneg
        linarith [inv_nonneg.mpr (le_of_lt hj_t)]
    -- Pick k with (1/2)^{k+1} (rbar/2) ≤ r ≤ (1/2)^k (rbar/2)
    have hlim0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * (rbar / 2)) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (rbar / 2)
    obtain ⟨K, hK⟩ := (hlim0.eventually (gt_mem_nhds hr)).exists
    have hne_find : ∃ n : ℕ, (1 / 2 : ℝ) ^ n * (rbar / 2) < r := ⟨K, hK⟩
    let m := Nat.find hne_find
    have hm_lt : (1 / 2 : ℝ) ^ m * (rbar / 2) < r := Nat.find_spec hne_find
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
      have hlt0 : (1 / 2 : ℝ) ^ 0 * (rbar / 2) < r := by simpa [hm0] using hm_lt
      simp only [pow_zero, one_mul] at hlt0
      linarith only [hlt0, hr_le]
    have hlo_r : (1 / 2 : ℝ) ^ (m - 1 + 1) * (rbar / 2) ≤ r := by
      rw [Nat.sub_add_cancel hm_pos]; exact le_of_lt hm_lt
    exact hboot (m - 1) r hlo_r
      (not_lt.mp (Nat.find_min hne_find (Nat.sub_lt hm_pos zero_lt_one)))
  -- Apply Lemma 7.1 (vanishing η_K = m_K = 0 and separation) on B(x₀, r₂) with r₂ = rbar / 160!
  set r₂ : ℝ := rbar / 160
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  have hvan_r2 : ∀ x ∈ M.K ∩ Metric.ball x₀ r₂, ∀ r : ℝ, 0 < r → r ≤ r₂ →
      Separates M.K x r ∧ etaK M.K x r = 0 ∧
      (∀ E : Set (Euc N), IsMinSepExt M.K E x r →
        badMass M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x r = 0) := by
    have hK_cl_half : IsRelClosedIn (M.K ∩ Metric.ball x₀ (rbar / 2)) (Metric.ball x₀ (rbar / 2)) := by
      obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
      refine ⟨inter_subset_right, FK, hFK, ?_⟩
      rw [hKF, inter_assoc, inter_eq_right.mpr ((Metric.ball_subset_ball (by linarith)).trans hBrbar_sub)]
    have hK_coral_half : IsCoral (M.K ∩ Metric.ball x₀ (rbar / 2)) := fun y ⟨hyK, hyB⟩ t ht => by
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
      have hsub : M.K ∩ Metric.ball y (min t δ) ⊆ (M.K ∩ Metric.ball x₀ (rbar / 2)) ∩ Metric.ball y t := fun w ⟨hwK, hwB⟩ =>
        ⟨⟨hwK, hBδ (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩, Metric.ball_subset_ball (min_le_left _ _) hwB⟩
      exact lt_of_lt_of_le (M.hK_coral y hyK (min t δ) (lt_min ht hδ)) (measure_mono hsub)
    have hK_fin_half : hausdorffEuc (N - 1) ((M.K ∩ Metric.ball x₀ (rbar / 2)) ∩ Metric.ball x₀ (rbar / 2)) < ⊤ := by
      rw [inter_assoc, inter_self]
      exact lt_of_le_of_lt (ext.ahlfors_regularity M x₀ (rbar / 2) (by positivity)
        ((Metric.ball_subset_ball (by linarith)).trans hBrbar_sub)
        (le_trans (h.mono (rbar / 2) rbar (by positivity) (by linarith)) (by linarith))).2.1 ENNReal.ofReal_lt_top
    have hε1_van : ε₁ ≤ eps_van := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hv := hvan (M.K ∩ Metric.ball x₀ (rbar / 2)) x₀ (rbar / 2) (by positivity) hK_cl_half hK_coral_half
      ⟨hx₀, Metric.mem_ball_self (by positivity)⟩ hK_fin_half (fun x hx r hr hr4 => by
        have hBx_sub : Metric.ball x r ⊆ Metric.ball x₀ (rbar / 2) := fun y hy => by
          rw [Metric.mem_ball] at hy ⊢; have := Metric.mem_ball.mp hx.2; linarith [dist_triangle y x x₀]
        have hβ_eq : betaK (M.K ∩ Metric.ball x₀ (rbar / 2)) x r = betaK M.K x r := by
          have hd : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ (rbar / 2)) x r u = betaKDir M.K x r u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hBx_sub]
          unfold betaK; congr 1; ext v; simp only [mem_image]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hd]⟩)
        have hη_eq : etaK (M.K ∩ Metric.ball x₀ (rbar / 2)) x r = etaK M.K x r := by
          have hd : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ (rbar / 2)) x r u = betaKDir M.K x r u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hBx_sub]
          have hC : Csep (M.K ∩ Metric.ball x₀ (rbar / 2)) x r = Csep M.K x r := by
            ext E; simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hd, hβ_eq, inter_assoc, inter_eq_right.mpr hBx_sub]
            refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun hEcl =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
            have hsdiff : E \ (M.K ∩ Metric.ball x₀ (rbar / 2)) = E \ M.K := by
              ext y; simp only [Set.mem_sdiff, mem_inter_iff]
              exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hBx_sub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
            rw [hsdiff]
          unfold etaK; rw [hC]; congr 2; ext t; simp only [mem_image]
          constructor <;> rintro ⟨E, hE, rfl⟩ <;> refine ⟨E, hE, ?_⟩ <;> (
            have hEcl := hE.choose_spec.2.1
            have hsdiff : E \ (M.K ∩ Metric.ball x₀ (rbar / 2)) = E \ M.K := by
              ext y; simp only [Set.mem_sdiff, mem_inter_iff]
              exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hBx_sub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
            rw [hsdiff])
        rw [hβ_eq, hη_eq]
        have hj := hjoint_all x ⟨hx.1.1, by convert hx.2 using 2; ring⟩ r hr (by linarith)
        linarith [omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x) hr, h.nonneg r hr])
    intro x ⟨hxK, hxB⟩ r hr hr2
    have hBx_sub : Metric.ball x r ⊆ Metric.ball x₀ (rbar / 2) := fun y hy => by
      rw [Metric.mem_ball] at hy hxB ⊢; dsimp only [r₂] at hxB hr2; linarith [dist_triangle y x x₀]
    have hvx := hv x ⟨⟨hxK, Metric.ball_subset_ball (by dsimp only [r₂]; linarith) hxB⟩,
      by dsimp only [r₂] at hxB; convert hxB using 2; ring⟩ r hr (by dsimp only [r₂] at hr2; linarith)
    have hd : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ (rbar / 2)) x r u = betaKDir M.K x r u := fun u => by
      unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hBx_sub]
    have hβ_eq : betaK (M.K ∩ Metric.ball x₀ (rbar / 2)) x r = betaK M.K x r := by
      unfold betaK; congr 1; ext v; simp only [mem_image]
      constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hd]⟩)
    have hC : Csep (M.K ∩ Metric.ball x₀ (rbar / 2)) x r = Csep M.K x r := by
      ext E; simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hd, hβ_eq, inter_assoc, inter_eq_right.mpr hBx_sub]
      refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun hEcl =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      have hsdiff : E \ (M.K ∩ Metric.ball x₀ (rbar / 2)) = E \ M.K := by
        ext y; simp only [Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hBx_sub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
      rw [hsdiff]
    have hη_eq : etaK (M.K ∩ Metric.ball x₀ (rbar / 2)) x r = etaK M.K x r := by
      unfold etaK; rw [hC]; congr 2; ext t; simp only [mem_image]
      constructor <;> rintro ⟨E, hE, rfl⟩ <;> refine ⟨E, hE, ?_⟩ <;> (
        have hEcl := hE.choose_spec.2.1
        have hsdiff : E \ (M.K ∩ Metric.ball x₀ (rbar / 2)) = E \ M.K := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff]
          exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hBx_sub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
        rw [hsdiff])
    refine ⟨?_, by rw [← hη_eq]; exact hvx.2.1, fun E hE => ?_⟩
    · rcases hvx.1 with ⟨u, ⟨hu1, hu2⟩, hle, hsep⟩
      have hsdiff : Metric.ball x r \ (M.K ∩ Metric.ball x₀ (rbar / 2)) = Metric.ball x r \ M.K := by
        ext y; simp only [Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨hyB, hnot⟩ => ⟨hyB, fun hyK => hnot ⟨hyK, hBx_sub hyB⟩⟩, fun ⟨hyB, hnot⟩ => ⟨hyB, fun h => hnot h.1⟩⟩
      exact ⟨u, ⟨hu1, by rw [← hd, ← hβ_eq]; exact hu2⟩, by rwa [← hβ_eq], by rw [← hβ_eq, ← hsdiff]; exact hsep⟩
    · have hE' : IsMinSepExt (M.K ∩ Metric.ball x₀ (rbar / 2)) E x r := by
        refine ⟨hC.symm ▸ hE.1, ?_⟩
        rw [hη_eq]
        have hEcl := hE.1.choose_spec.2.1
        have hsdiff : E \ (M.K ∩ Metric.ball x₀ (rbar / 2)) = E \ M.K := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff]
          exact ⟨fun ⟨hyE, hnot⟩ => ⟨hyE, fun hyK => hnot ⟨hyK, hBx_sub (hEcl.1 hyE)⟩⟩, fun ⟨hyE, hnot⟩ => ⟨hyE, fun h => hnot h.1⟩⟩
        rw [hsdiff]; exact hE.2
      have hm0 := hvx.2.2 E hE'
      -- badRegion for M.K ∩ B(x₀, rbar/2) equals badRegion for M.K inside B(x, r)!
      have hbad_eq : (M.K ∩ Metric.ball x₀ (rbar / 2)) ∩
            badRegion (M.K ∩ Metric.ball x₀ (rbar / 2)) E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x r =
          M.K ∩ badRegion M.K E (stopTau hN ext) (stopTau1 hN ext) (stopM hN ext) x r := by
        have hgood_eq : ∀ z ∈ M.K ∩ Metric.ball x (9 * r / 10), ∀ t : ℝ, 0 < t → t ≤ r / 10 →
            (IsGoodBall (M.K ∩ Metric.ball x₀ (rbar / 2)) E (stopTau hN ext) (stopTau1 hN ext) z t ↔
            IsGoodBall M.K E (stopTau hN ext) (stopTau1 hN ext) z t) := fun z hz t ht ht10 => by
          have hBzt : Metric.ball z t ⊆ Metric.ball x₀ (rbar / 2) := fun w hw => hBx_sub (by
            have hw' : dist w z < t := Metric.mem_ball.mp hw
            have hz' : dist z x < 9 * r / 10 := Metric.mem_ball.mp hz.2
            rw [Metric.mem_ball]
            linarith only [hw', hz', ht10, dist_triangle w z x])
          have hd' : ∀ u, betaKDir (M.K ∩ Metric.ball x₀ (rbar / 2)) z t u = betaKDir M.K z t u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_eq_right.mpr hBzt]
          have hβ' : betaK (M.K ∩ Metric.ball x₀ (rbar / 2)) z t = betaK M.K z t := by
            unfold betaK; congr 1; ext v; simp only [mem_image]
            constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hd']⟩)
          have hsd' : (E ∩ Metric.ball z t) \ (M.K ∩ Metric.ball x₀ (rbar / 2)) = (E ∩ Metric.ball z t) \ M.K := by
            ext y; simp only [Set.mem_sdiff, mem_inter_iff]
            exact ⟨fun ⟨⟨hyE, hyB⟩, hnot⟩ => ⟨⟨hyE, hyB⟩, fun hyK => hnot ⟨hyK, hBzt hyB⟩⟩,
              fun ⟨⟨hyE, hyB⟩, hnot⟩ => ⟨⟨hyE, hyB⟩, fun h => hnot h.1⟩⟩
          unfold IsGoodBall; rw [hβ', hsd']
        have hstop_eq : ∀ z ∈ M.K ∩ Metric.ball x (9 * r / 10),
            stoppingRadius (M.K ∩ Metric.ball x₀ (rbar / 2)) E (stopTau hN ext) (stopTau1 hN ext) r z =
            stoppingRadius M.K E (stopTau hN ext) (stopTau1 hN ext) r z := fun z hz => by
          unfold stoppingRadius; congr 1; congr 1; ext s; simp only [mem_ofPred_eq]
          refine and_congr_right fun hs => and_congr_right fun _ => forall_congr' fun t =>
            imp_congr_right fun hst => imp_congr_right fun ht10 => hgood_eq z hz t (lt_of_lt_of_le hs hst) ht10
        ext y; simp only [mem_inter_iff, badRegion, mem_iUnion]
        constructor
        · rintro ⟨⟨hyK, _⟩, hyB, z, ⟨⟨hzK, _⟩, hz9⟩, hσ, hyz⟩
          rw [hstop_eq z ⟨hzK, hz9⟩] at hσ hyz
          exact ⟨hyK, hyB, z, ⟨hzK, hz9⟩, hσ, hyz⟩
        · rintro ⟨hyK, hyB, z, ⟨hzK, hz9⟩, hσ, hyz⟩
          refine ⟨⟨hyK, hBx_sub hyB⟩, hyB, z, ⟨⟨hzK, hBx_sub (Metric.ball_subset_ball (by linarith) hz9)⟩, hz9⟩, ?_, ?_⟩
          · rwa [hstop_eq z ⟨hzK, hz9⟩]
          · rwa [hstop_eq z ⟨hzK, hz9⟩]
      unfold badMass at hm0 ⊢; rwa [← hbad_eq]
  -- Power decay of ω_u on B(x₀, r₂): ω_u(x, r) ≤ D_el * ε₁ * (r / rbar)^α!
  have hω_power : ∀ x ∈ M.K ∩ Metric.ball x₀ r₂, ∀ r : ℝ, 0 < r → r ≤ r₂ →
      omegaU M.u M.K Ω x r ≤ D_el * ε₁ * (r / rbar) ^ α := by
    intro x hx r hr hr2
    have hx_bar4 : x ∈ M.K ∩ Metric.ball x₀ (rbar / 4) := ⟨hx.1, Metric.ball_subset_ball (by dsimp only [r₂]; linarith) hx.2⟩
    have hε1_elb1 : ε₁ ≤ eps_el_b1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε1_Ahlf : ε₁ ≤ ext.eps_Ahlf := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hind : ∀ k : ℕ, omegaU M.u M.K Ω x (b₁ ^ k * r₂) ≤
        (1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * (b₁ ^ k) ^ α := by
      intro k; induction k with
      | zero =>
        simp only [pow_zero, one_mul, Real.one_rpow, mul_one]
        have hj := hjoint_all x hx_bar4 r₂ hr₂_pos (by dsimp only [r₂]; linarith)
        have hω0 : omegaU M.u M.K Ω x r₂ ≤ ε₁ := by
          linarith [betaK_nonneg hN hr₂_pos hx.1, etaK_nonneg (K := M.K) (x₀ := x) hr₂_pos, h.nonneg r₂ hr₂_pos]
        have hpos_t : 0 ≤ 2 * C_el_b1 * b₁ ^ (-α) := by positivity
        nlinarith
      | succ k ih =>
        set rk := b₁ ^ k * r₂
        have hrk_pos : 0 < rk := by dsimp only [rk]; positivity
        have hrk_le : rk ≤ r₂ := by
          dsimp only [rk]; have : b₁ ^ k ≤ 1 := pow_le_one₀ (le_of_lt hb₁_pos) (by linarith); nlinarith
        have hBrk_sub : Metric.ball x rk ⊆ Ω := fun y hy => by
          apply hBrbar_sub
          have h1 : dist y x < rk := Metric.mem_ball.mp hy
          have h2 : dist x x₀ < r₂ := Metric.mem_ball.mp hx.2
          have h3 : r₂ = rbar / 160 := rfl
          rw [Metric.mem_ball]
          linarith only [h1, h2, h3, hrk_le, hrbar_pos, dist_triangle y x x₀]
        have hj_k := hjoint_all x hx_bar4 rk hrk_pos (by dsimp only [r₂] at hrk_le; linarith)
        have hvan_k := hvan_r2 x hx rk hrk_pos hrk_le
        have hβk_half : betaK M.K x rk ≤ 1 / 2 := by
          have : ε₁ ≤ 1 / 1000 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith [omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x) hrk_pos,
            etaK_nonneg (K := M.K) (x₀ := x) hrk_pos, h.nonneg rk hrk_pos]
        have hh_k_Ahlf : h.val rk ≤ ext.eps_Ahlf :=
          le_trans (by linarith [betaK_nonneg hN hrk_pos hx.1, omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x) hrk_pos, etaK_nonneg (K := M.K) (x₀ := x) hrk_pos]) hε1_Ahlf
        have hβ_k_elb1 : betaK M.K x rk ≤ eps_el_b1 :=
          le_trans (by linarith [omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x) hrk_pos, etaK_nonneg (K := M.K) (x₀ := x) hrk_pos, h.nonneg rk hrk_pos]) hε1_elb1
        obtain ⟨Ek, hEk_min⟩ := exists_min_sep_ext_ball hN ext M hrk_pos hx.1 hBrk_sub hh_k_Ahlf hβk_half
        have hdec := hel_b1 M x rk Ek hrk_pos hx.1 hBrk_sub hh_k_Ahlf hβ_k_elb1 hEk_min
        rw [hvan_k.2.2 Ek hEk_min, hvan_k.2.1, mul_zero, zero_add, zero_add] at hdec
        -- Bound h.val rk = h.val r₂ * (b₁^k)^α ≤ ε₁ * (b₁^k)^α!
        have hh_rk : h.val rk ≤ ε₁ * (b₁ ^ k) ^ α := by
          have h1 : h.val rk = h.val r₂ * (b₁ ^ k) ^ α := by
            dsimp only [h, powerGauge, rk]
            rw [Real.mul_rpow (pow_nonneg (le_of_lt hb₁_pos) k) (le_of_lt hr₂_pos)]; ring
          have h2 : h.val r₂ ≤ ε₁ := by
            have hj2 := hjoint_all x hx_bar4 r₂ hr₂_pos (by dsimp only [r₂]; linarith)
            linarith [betaK_nonneg hN hr₂_pos hx.1, omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := x) hr₂_pos,
              etaK_nonneg (K := M.K) (x₀ := x) hr₂_pos]
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (pow_nonneg (le_of_lt hb₁_pos) k) _)
        have hpow_succ : b₁ ^ (k + 1) * r₂ = b₁ * rk := by dsimp only [rk]; rw [pow_succ]; ring
        have hpow_α : (b₁ ^ (k + 1)) ^ α = b₁ ^ α * (b₁ ^ k) ^ α := by
          rw [pow_succ, Real.mul_rpow (pow_nonneg (le_of_lt hb₁_pos) k) (le_of_lt hb₁_pos), mul_comm]
        have hcancel : b₁ ^ (-α) * b₁ ^ α = 1 := by rw [← Real.rpow_add hb₁_pos, neg_add_cancel, Real.rpow_zero]
        rw [hpow_succ, hpow_α]
        calc omegaU M.u M.K Ω x (b₁ * rk)
            ≤ C_el * b₁ * omegaU M.u M.K Ω x rk + C_el_b1 * h.val rk := hdec
          _ ≤ ((1 / 2) * b₁ ^ α) * ((1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * (b₁ ^ k) ^ α) +
              C_el_b1 * (ε₁ * (b₁ ^ k) ^ α) :=
              add_le_add (mul_le_mul hb₁_contr ih (omegaU_nonneg hrk_pos) (by positivity))
                (mul_le_mul_of_nonneg_left hh_rk (by linarith))
          _ = ((1 / 2) + C_el_b1 * b₁ ^ (-α)) * ε₁ * (b₁ ^ α * (b₁ ^ k) ^ α) +
              (C_el_b1 * b₁ ^ (-α)) * ε₁ * (b₁ ^ α * (b₁ ^ k) ^ α) := by
              have hrew : C_el_b1 * b₁ ^ (-α) * ε₁ * (b₁ ^ α * (b₁ ^ k) ^ α) = C_el_b1 * (ε₁ * (b₁ ^ k) ^ α) := by
                calc C_el_b1 * b₁ ^ (-α) * ε₁ * (b₁ ^ α * (b₁ ^ k) ^ α)
                    = C_el_b1 * (b₁ ^ (-α) * b₁ ^ α) * (ε₁ * (b₁ ^ k) ^ α) := by ring
                  _ = C_el_b1 * (ε₁ * (b₁ ^ k) ^ α) := by rw [hcancel, mul_one]
              rw [hrew]; ring
          _ ≤ (1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * (b₁ ^ α * (b₁ ^ k) ^ α) := by
              nlinarith [mul_pos hε₁_pos (mul_pos (Real.rpow_pos_of_pos hb₁_pos α) (Real.rpow_pos_of_pos (pow_pos hb₁_pos k) α))]
    -- Interpolate to r ∈ (b₁^{k+1} r₂, b₁^k r₂]
    have hlim0 : Tendsto (fun k : ℕ => b₁ ^ k * r₂) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hb₁_pos) (by linarith)).mul_const r₂
    obtain ⟨K, hK⟩ := (hlim0.eventually (gt_mem_nhds hr)).exists
    have hne_find2 : ∃ n : ℕ, b₁ ^ n * r₂ < r := ⟨K, hK⟩
    let m := Nat.find hne_find2
    have hm_lt : b₁ ^ m * r₂ < r := Nat.find_spec hne_find2
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
      have hlt0 : b₁ ^ 0 * r₂ < r := by simpa [hm0] using hm_lt
      simp only [pow_zero, one_mul] at hlt0
      linarith only [hlt0, hr2]
    set k := m - 1
    set rk := b₁ ^ k * r₂
    have hr_gt : b₁ * rk < r := by
      have : b₁ * rk = b₁ ^ m * r₂ := by dsimp only [rk, k]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm_pos]
      rwa [this]
    have hr_le_rk : r ≤ rk := not_lt.mp (Nat.find_min hne_find2 (Nat.sub_lt hm_pos zero_lt_one))
    have hrk_pos : 0 < rk := lt_of_lt_of_le hr hr_le_rk
    have hBrk_sub : Metric.ball x rk ⊆ Ω := fun y hy => by
      apply hBrbar_sub
      have hy' : dist y x < rk := Metric.mem_ball.mp hy
      have hx' : dist x x₀ < r₂ := Metric.mem_ball.mp hx.2
      have hrk_r2 : rk ≤ r₂ := by
        dsimp only [rk]
        have hpow1 : b₁ ^ k ≤ 1 := pow_le_one₀ (le_of_lt hb₁_pos) (by linarith only [hb₁_le])
        have hmul1 : b₁ ^ k * r₂ ≤ 1 * r₂ := mul_le_mul_of_nonneg_right hpow1 (le_of_lt hr₂_pos)
        linarith only [hmul1]
      have hr2_eq : r₂ = rbar / 160 := rfl
      rw [Metric.mem_ball]
      linarith only [hy', hx', hrk_r2, hr2_eq, hrbar_pos, dist_triangle y x x₀]
    have hω_mono : omegaU M.u M.K Ω x r ≤ (rk / r) ^ (N - 1) * omegaU M.u M.K Ω x rk := by
      have hint_k := ahlfors_integrable_ball hN ext M hrk_pos hBrk_sub
        (le_trans (h.mono rk rbar hrk_pos (by
          have : b₁ ^ k ≤ 1 := pow_le_one₀ (le_of_lt hb₁_pos) (by linarith); dsimp only [rk, r₂]; nlinarith)) (by linarith))
      have hle_int := setIntegral_mono_set hint_k (ae_of_all _ fun y => by
        unfold frobNormSq frobInner; exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _)
        (Eventually.of_forall (fun y (hy : y ∈ Metric.ball x r \ M.K) => ⟨Metric.ball_subset_ball hr_le_rk hy.1, hy.2⟩))
      unfold omegaU
      have hpow : (rk / r) ^ (N - 1) * rk ^ (1 - (N : ℤ)) = r ^ (1 - (N : ℤ)) := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
        field_simp [ne_of_gt (pow_pos hr (N - 1)), ne_of_gt (pow_pos hrk_pos (N - 1))]
      rw [← mul_assoc, hpow]; exact mul_le_mul_of_nonneg_left hle_int (zpow_nonneg (le_of_lt hr) _)
    have hrat_le : rk / r ≤ b₁⁻¹ := (div_le_iff₀ hr).mpr (by
      have := mul_le_mul_of_nonneg_left (le_of_lt hr_gt) (inv_nonneg.mpr (le_of_lt hb₁_pos))
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hb₁_pos), one_mul] at this; linarith)
    have hbk_le : (b₁ ^ k) ^ α ≤ (160 : ℝ) ^ α * b₁ ^ (-α) * (r / rbar) ^ α := by
      have h1 : b₁ ^ k ≤ 160 * b₁⁻¹ * (r / rbar) := by
        have h2 : rk / r₂ = b₁ ^ k := by dsimp only [rk]; field_simp [ne_of_gt hr₂_pos]
        have h3 : rk ≤ b₁⁻¹ * r := (div_le_iff₀ hr).mp hrat_le
        calc b₁ ^ k = rk / r₂ := h2.symm
          _ ≤ (b₁⁻¹ * r) / r₂ := div_le_div_of_nonneg_right h3 (le_of_lt hr₂_pos)
          _ = 160 * b₁⁻¹ * (r / rbar) := by dsimp only [r₂]; field_simp [ne_of_gt hrbar_pos, ne_of_gt hb₁_pos]
      calc (b₁ ^ k) ^ α ≤ (160 * b₁⁻¹ * (r / rbar)) ^ α := Real.rpow_le_rpow (pow_nonneg (le_of_lt hb₁_pos) k) h1 (le_of_lt hα0)
        _ = (160 : ℝ) ^ α * b₁ ^ (-α) * (r / rbar) ^ α := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
              Real.inv_rpow (le_of_lt hb₁_pos), Real.rpow_neg (le_of_lt hb₁_pos)]
    have hpow_N1 : (rk / r) ^ (N - 1) ≤ b₁ ^ (-((N - 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hb₁_pos), Real.rpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hrat_le (N - 1)
    have hpow_comb : b₁ ^ (-((N - 1 : ℕ) : ℝ)) * b₁ ^ (-α) = b₁ ^ (-((N - 1 : ℕ) : ℝ) - α) := by
      rw [← Real.rpow_add hb₁_pos, sub_eq_add_neg]
    calc omegaU M.u M.K Ω x r ≤ (rk / r) ^ (N - 1) * omegaU M.u M.K Ω x rk := hω_mono
      _ ≤ b₁ ^ (-((N - 1 : ℕ) : ℝ)) * ((1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * (b₁ ^ k) ^ α) :=
          mul_le_mul hpow_N1 (hind k) (omegaU_nonneg hrk_pos) (Real.rpow_nonneg (le_of_lt hb₁_pos) _)
      _ ≤ b₁ ^ (-((N - 1 : ℕ) : ℝ)) * ((1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * ((160 : ℝ) ^ α * b₁ ^ (-α) * (r / rbar) ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbk_le (by positivity)) (Real.rpow_nonneg (le_of_lt hb₁_pos) _)
      _ = D_el * ε₁ * (r / rbar) ^ α := by
          dsimp only [D_el]
          calc b₁ ^ (-((N - 1 : ℕ) : ℝ)) * ((1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * ((160 : ℝ) ^ α * b₁ ^ (-α) * (r / rbar) ^ α))
              = (160 : ℝ) ^ α * (b₁ ^ (-((N - 1 : ℕ) : ℝ)) * b₁ ^ (-α)) * (1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * (r / rbar) ^ α := by ring
            _ = (160 : ℝ) ^ α * b₁ ^ (-((N - 1 : ℕ) : ℝ) - α) * (1 + 2 * C_el_b1 * b₁ ^ (-α)) * ε₁ * (r / rbar) ^ α := by rw [hpow_comb]
  -- Step 2: Two-phase split on B(x₀, r₂ / 2), perimeter almost-minimality on B(x₀, r_star), rescale to B_1!
  have hε1_64 : 64 * ε₁ ≤ (10 : ℝ) ^ (-8 : ℤ) := by
    have hle : ε₁ ≤ (10 : ℝ) ^ (-8 : ℤ) / 64 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 64)
    have heq : 64 * ((10 : ℝ) ^ (-8 : ℤ) / 64) = (10 : ℝ) ^ (-8 : ℤ) := by ring
    exact le_trans hmul (le_of_eq heq)
  have hε1_1000 : ε₁ ≤ 1 / 1000 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε1_Ahlf : ε₁ ≤ ext.eps_Ahlf := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε1_a : ε₁ ≤ ε_a := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε1_b : ε₁ ≤ ε_b := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hBr2_sub : Metric.ball x₀ r₂ ⊆ Ω := (Metric.ball_subset_ball (by dsimp only [r₂]; linarith)).trans hBrbar_sub
  have hK_cl_r2 : IsRelClosedIn (M.K ∩ Metric.ball x₀ r₂) (Metric.ball x₀ r₂) := by
    obtain ⟨_, FK, hFK, hKF⟩ := M.hK_closed
    refine ⟨inter_subset_right, FK, hFK, ?_⟩
    rw [hKF, inter_assoc, inter_eq_right.mpr hBr2_sub]
  have hK_fin_r2 : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ r₂) < ⊤ :=
    lt_of_le_of_lt (ext.ahlfors_regularity M x₀ r₂ hr₂_pos hBr2_sub
      (le_trans (h.mono r₂ rbar hr₂_pos (by dsimp only [r₂]; linarith)) (by linarith))).2.1 ENNReal.ofReal_lt_top
  -- Build global components Ωp, Ωm on B(x₀, r₂) via ll23_extension_lemma with δ ≡ 0!
  obtain ⟨ν_r2, hsep_r2⟩ := (hvan_r2 x₀ ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩ r₂ hr₂_pos le_rfl).1
  set E_r2 := M.K ∩ Metric.ball x₀ r₂
  set Ωp := polarCompPos E_r2 x₀ r₂ ν_r2
  set Ωm := polarCompNeg E_r2 x₀ r₂ ν_r2
  have hopen_r2 : IsOpen (Metric.ball x₀ r₂ \ E_r2) := by
    obtain ⟨_, FE, hFE, hEF⟩ := hK_cl_r2
    have : Metric.ball x₀ r₂ \ E_r2 = Metric.ball x₀ r₂ \ FE := by rw [hEF]; ext y; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [this]; exact Metric.isOpen_ball.sdiff hFE
  have hΩp_open : IsOpen Ωp := hopen_r2.connectedComponentIn
  have hΩm_open : IsOpen Ωm := hopen_r2.connectedComponentIn
  have hsep_Er2 : SeparatesWith E_r2 x₀ r₂ ν_r2 := by
    have hd : ∀ u, betaKDir E_r2 x₀ r₂ u = betaKDir M.K x₀ r₂ u := fun u => by unfold betaKDir; dsimp only [E_r2]; rw [inter_assoc, inter_self]
    have hb : betaK E_r2 x₀ r₂ = betaK M.K x₀ r₂ := by
      unfold betaK; congr 1; ext v; simp only [mem_image]; constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hd]⟩)
    have hsd : Metric.ball x₀ r₂ \ E_r2 = Metric.ball x₀ r₂ \ M.K := by
      ext y; simp only [Set.mem_sdiff, E_r2, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h, h1⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩⟩
    exact ⟨⟨hsep_r2.1.1, by rw [hd, hb]; exact hsep_r2.1.2⟩, by rw [hb]; exact hsep_r2.2.1, by rw [hb, hsd]; exact hsep_r2.2.2⟩
  have hΩ_disj : Disjoint Ωp Ωm :=
    polarComp_disjoint_of_separatesWith hN hr₂_pos ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩ hopen_r2 hsep_Er2
  have hsep_all_r2 : ∀ w ∈ M.K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → Separates M.K w t :=
    fun w hw t ht htle => (hvan_r2 w hw t ht htle).1
  have hβ_all_r2 : ∀ w ∈ M.K ∩ Metric.ball x₀ r₂, ∀ t : ℝ, 0 < t → t ≤ r₂ → betaK M.K w t ≤ ε₁ :=
    fun w hw t ht htle => by
      have hj := hjoint_all w ⟨hw.1, Metric.ball_subset_ball (by dsimp only [r₂]; linarith) hw.2⟩ t ht (by dsimp only [r₂] at htle; linarith)
      linarith [omegaU_nonneg (u := M.u) (K := M.K) (Ω := Ω) (x₀ := w) ht, etaK_nonneg (K := M.K) (x₀ := w) ht, h.nonneg t ht]
  have hΩ_cov_half : Metric.ball x₀ (r₂ / 2) \ M.K = (Ωp ∪ Ωm) ∩ Metric.ball x₀ (r₂ / 2) :=
    sec9_two_phase_exhaust hN ext M hr₂_pos hε₁_pos hε1_64 hx₀ hBr2_sub
      (le_trans (h.mono r₂ rbar hr₂_pos (by dsimp only [r₂]; linarith)) (by linarith))
      hK_cl_r2 hopen_r2 hsep_Er2 hsep_all_r2 hβ_all_r2
  -- Two-phase volume density and opposite-component polar caps via dyadic cap-chaining
  have hβ_Er2 : betaK E_r2 x₀ r₂ ≤ ε₁ := by
    have hd : ∀ u, betaKDir E_r2 x₀ r₂ u = betaKDir M.K x₀ r₂ u := fun u => by unfold betaKDir; dsimp only [E_r2]; rw [inter_assoc, inter_self]
    have hb : betaK E_r2 x₀ r₂ = betaK M.K x₀ r₂ := by
      unfold betaK; congr 1; ext v; simp only [mem_image]; constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hd]⟩)
    rw [hb]; exact hβ_all_r2 x₀ ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩ r₂ hr₂_pos le_rfl
  obtain ⟨hcap_in_Ωp, hcap_in_Ωm, hconn_p_E, hconn_m_E⟩ :=
    polarComp_cap_and_conn hN hr₂_pos (show x₀ ∈ E_r2 from ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩) hsep_Er2
  have hsd_r2 : Metric.ball x₀ r₂ \ M.K = Metric.ball x₀ r₂ \ E_r2 := by
    ext y; simp only [Set.mem_sdiff, E_r2, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h, h1⟩⟩⟩
  have hdens_and_caps := sec9_dens_and_caps hN (K := M.K) (Ωp := Ωp) (Ωm := Ωm) hr₂_pos hε1_1000 hsep_Er2 hβ_Er2 hsep_all_r2 hβ_all_r2
    hcap_in_Ωp hcap_in_Ωm
    (fun C hC hCs p hp hpΩ => hconn_p_E C hC (hsd_r2 ▸ hCs) p hp hpΩ)
    (fun C hC hCs p hp hpΩ => hconn_m_E C hC (hsd_r2 ▸ hCs) p hp hpΩ)
  have hdens_half : ∀ z ∈ M.K ∩ Metric.ball x₀ (r₂ / 2), ∀ ρ : ℝ, 0 < ρ →
      Metric.ball z ρ ⊆ Metric.ball x₀ (r₂ / 2) →
      c_vol * ρ ^ N ≤ (volume (Ωp ∩ Metric.ball z ρ)).toReal ∧
      c_vol * ρ ^ N ≤ (volume (Ωm ∩ Metric.ball z ρ)).toReal :=
    fun z hz ρ hρ hB => (hdens_and_caps z hz ρ hρ hB).1
  obtain ⟨hK_red_null_half, hperim_eq_half⟩ :=
    sec9_federer_perim_eq hN ext hr₂_pos hΩp_open hΩm_open hΩ_disj hΩ_cov_half hK_fin_r2 hdens_half
  -- Perimeter almost-minimality on B(x₀, r_star) with r_star := r₂ / (400 * 100000)
  set r_star : ℝ := r₂ / (400 * 100000)
  have hr_star_pos : 0 < r_star := by dsimp only [r_star]; positivity
  have hBrs_half : Metric.ball x₀ r_star ⊆ Metric.ball x₀ (r₂ / 2) := Metric.ball_subset_ball (by dsimp only [r_star]; linarith only [hr₂_pos])
  have hperim_am_rs := sec9_perim_am_rs hN ext M (C_2 := C_2) hrbar_pos hr₂_pos hr_star_pos
    (by dsimp only [r_star]; ring) (by dsimp only [r_star, r₂]; linarith only [hrbar_pos])
    hε₁_pos hε1_64 hDel_pos hc_vol_pos (le_max_right 1 _)
    (by change h.val rbar ≤ ε₁
        have h1 : ε₃ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith only [hbar_sum, h1, hβbar_nn, hωbar_nn, hmbar_nn, hηbar_nn, hjbar_nn])
    hBr2_sub hΩp_open hΩm_open hΩ_disj hΩ_cov_half hperim_eq_half hsep_all_r2 hβ_all_r2 hω_power hK_fin_r2 hdens_half
  -- Rescale B(x₀, r_star) to B(0, 1), run Step 2A + Step 2B, and map back to physical radius c_rad = r_star / 128!
  obtain ⟨ν_rs_raw, hsep_rs_raw⟩ := hsep_all_r2 x₀ ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩ r_star hr_star_pos (by dsimp only [r_star]; linarith only [hr₂_pos])
  have hβrs_le : betaK M.K x₀ r_star ≤ ε₁ := hβ_all_r2 x₀ ⟨hx₀, Metric.mem_ball_self hr₂_pos⟩ r_star hr_star_pos (by dsimp only [r_star]; linarith only [hr₂_pos])
  have hcap_rs := (hdens_and_caps x₀ ⟨hx₀, Metric.mem_ball_self (by positivity)⟩ r_star hr_star_pos hBrs_half).2 ν_rs_raw hsep_rs_raw
  obtain ⟨Q₀, g_phys, C_g_phys, hg_phys_cd, hg_phys_hold, hg_phys_zero, hg_phys_slope,
      hK_phys_graph, hΩp_phys_graph, hΩm_phys_graph⟩ :=
    sec9_rescale_and_step2 hN ext M hα0 hα1 hC2_ge1 hr₂_pos hr_star_pos (by dsimp only [r_star]; linarith only [hr₂_pos])
      hε₁_pos hx₀ hBr2_sub hsep_rs_raw hβrs_le
      (fun r hr hrrs => le_trans (h.mono r rbar hr (by dsimp only [r_star, r₂] at hrrs; linarith only [hrrs, hrbar_pos]))
        (by linarith only [hbar_sum, hε3_Ahlf, hβbar_nn, hωbar_nn, hmbar_nn, hηbar_nn, hjbar_nn]))
      hΩp_open hΩm_open hΩ_disj hΩ_cov_half hperim_eq_half hK_fin_r2 hK_red_null_half hcap_rs
      hdens_half hperim_am_rs hε1_a hε1_b hstep2_A hstep2_B
  have hc_eq : c_rad_frac * r₀ = r_star / 128 := by dsimp only [c_rad_frac, r_star, r₂, rbar]; ring
  rw [← hc_eq] at hg_phys_hold hg_phys_slope hK_phys_graph hΩp_phys_graph hΩm_phys_graph
  set c_rad := c_rad_frac * r₀
  -- Return (1a) IsC1AlphaGraph, (1b) IsEmbeddedC1AlphaHypersurface, (2) h₁ = 0 → C^{1, 1/2} via Step 3!
  refine ⟨⟨Q₀, g_phys, C_g_phys, hg_phys_cd, hg_phys_hold, hg_phys_zero, hK_phys_graph⟩,
    sec9_graph_to_embedded_hypersurface hN hg_phys_cd hg_phys_hold hK_phys_graph, ?_⟩
  · -- (2) When h₁ = 0, cast M to zeroGauge and call theorem_1_1_step3_upgrade!
    intro hh1_zero
    let M0 : GriffithAlmostMinimizer Ω CE zeroGauge :=
      { toAdmissiblePair := M.toAdmissiblePair
        hΩ_open := M.hΩ_open
        hK_coral := M.hK_coral
        hloc_fin := M.hloc_fin
        halmost_min := fun x r hr hcb comp hK hu hint hH => by
          have hm := M.halmost_min x r hr hcb comp hK hu hint hH
          simp only [powerGauge, hh1_zero, zero_mul, zeroGauge] at hm ⊢
          exact hm }
    exact theorem_1_1_step3_upgrade hN ext M0 (by positivity : 0 < r₂ / 2) (mul_pos hc_pos hr₀)
      (by rw [hc_eq]; dsimp only [r_star]; linarith only [hr₂_pos])
      ((Metric.ball_subset_ball (by linarith only [hr₂_pos])).trans hBr2_sub)
      (show (0 : ℝ≥0) < ⟨α / 2, by positivity⟩ from by change (0 : ℝ) < α / 2; positivity)
      (by change α / 2 < 1 / 2; linarith only [hα1])
      hg_phys_cd hg_phys_hold hg_phys_zero hg_phys_slope hK_phys_graph hΩp_open hΩm_open hΩ_disj hΩ_cov_half
      hΩp_phys_graph hΩm_phys_graph hperim_eq_half
      (fun x hx r hr hBr => by
        have hr2_le : r ≤ r₂ := by
          by_contra hgt; push Not at hgt
          have h1 := Metric.mem_ball.mp (hBr (show x + (r₂ / 2) • eN ∈ Metric.ball x r by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]; linarith only [hgt, hr₂_pos]))
          have h2 := Metric.mem_ball.mp (hBr (show x - (r₂ / 2) • eN ∈ Metric.ball x r by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heN_norm, mul_one]; linarith only [hgt, hr₂_pos]))
          have htri := dist_triangle (x + (r₂ / 2) • eN) x₀ (x - (r₂ / 2) • eN)
          rw [dist_comm x₀, dist_eq_norm] at htri
          have hre : (x + (r₂ / 2) • eN) - (x - (r₂ / 2) • eN) = r₂ • eN := by module
          rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, heN_norm, mul_one] at htri
          linarith only [htri, h1, h2]
        refine ⟨hsep_all_r2 x ⟨hx.1, Metric.ball_subset_ball (by linarith only [hr₂_pos]) hx.2⟩ r hr hr2_le, ?_⟩
        have hβr := hβ_all_r2 x ⟨hx.1, Metric.ball_subset_ball (by linarith only [hr₂_pos]) hx.2⟩ r hr hr2_le
        linarith only [hβr, hε1_64, hε₁_pos])
      (lt_of_le_of_lt (measure_mono (inter_subset_inter_right M.K (Metric.ball_subset_ball (by linarith only [hr₂_pos])))) hK_fin_r2)
      (fun x hx s hs => by
        have hx_half : x ∈ Metric.ball x₀ (r₂ / 2) := Metric.ball_subset_ball (by linarith only [hr₂_pos]) hx.2
        obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball (x := x₀) (ε := r₂ / 2)) x hx_half
        have hd := hdens_half x ⟨hx.1, hx_half⟩ (min s δ) (lt_min hs hδ)
          ((Metric.ball_subset_ball (min_le_right _ _)).trans hBδ)
        have hpos_v : 0 < c_vol * (min s δ) ^ N := by positivity
        have hp_ne : (Ωp ∩ Metric.ball x (min s δ)).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, measure_empty, ENNReal.toReal_zero] at hd; linarith only [hd.1, hpos_v]
        have hm_ne : (Ωm ∩ Metric.ball x (min s δ)).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, measure_empty, ENNReal.toReal_zero] at hd; linarith only [hd.2, hpos_v]
        exact ⟨hp_ne.mono (inter_subset_inter_right Ωp (Metric.ball_subset_ball (min_le_left _ _))),
          hm_ne.mono (inter_subset_inter_right Ωm (Metric.ball_subset_ball (min_le_left _ _)))⟩)

set_option maxHeartbeats 2000000 in
/-- **Corollary 1.2** gives almost-everywhere partial regularity for strong representatives,
given `PublishedExternalInputs` (including the paper steps listed in the README). -/
theorem corollary_1_2_partial_reg {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    Corollary_1_2_Statement N hN CE := by
  obtain ⟨ε₀, c, hε₀_pos, hε₀_le, hc_pos, hc_lt, hmain⟩ :=
    theorem_1_1_main hN ext (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C_KP, hC_KP_pos, hKP⟩ := ext.korn_poincare_cap
  obtain ⟨c_aff, hc_aff_pos, haff⟩ :=
    lemma_5_2_affine_norm_equiv hN (ϑ := 1 / (4 * (8 : ℝ) ^ N)) (by positivity)
  intro Ω M
  obtain ⟨Z, hZ_sub, hZ_null, hZ_good⟩ := ext.dm13_afp00_ae_tangent_jump M
  -- Every x₀ ∈ M.K \ Z has a small ball B(x₀, c * r₀) ⊆ Ω where M.K is a C^{1, 1/2} hypersurface
  have hreg_ae : ∀ x₀ ∈ M.K \ Z, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x₀ ρ ⊆ Ω ∧
      IsEmbeddedC1AlphaHypersurface hN M.K (Metric.ball x₀ ρ) ⟨1 / 2, by norm_num⟩ := by
    intro x₀ hx₀
    obtain ⟨hω_lim, ν, uPos, uNeg, hne, ⟨hν_sph, hlim_pos, hlim_neg⟩, htan⟩ := hZ_good x₀ hx₀
    have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
    obtain ⟨RΩ, hRΩ_pos, hRΩ_sub⟩ := Metric.isOpen_iff.mp M.hΩ_open x₀ (M.hK_closed.1 hx₀.1)
    -- Step 1: betaK M.K x₀ r → 0 as r → 0⁺
    have hβ_lim : Tendsto (fun r : ℝ => betaK M.K x₀ r) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let ε' := min (ε / 2) (1 / 4)
      have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
      have hCA_pos : 0 < ext.C_Ahlf := by linarith [ext.hC_Ahlf]
      have hthresh_pos : 0 < ext.C_Ahlf⁻¹ * (ε' / 4) ^ (N - 1) := by positivity
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (htan (ε' / 4) (by positivity))
        (ext.C_Ahlf⁻¹ * (ε' / 4) ^ (N - 1)) hthresh_pos
      refine ⟨min (RΩ / 2) (δ₁ / 2), lt_min (by positivity) (by positivity), fun r hr_pos hr_dist => ?_⟩
      change 0 < r at hr_pos
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (betaK_nonneg hN hr_pos hx₀.1)]
      have hr_lt_R : 2 * r < RΩ := by
        have h1 : r < RΩ / 2 := by
          have : |r| < min (RΩ / 2) (δ₁ / 2) := by simpa [Real.dist_eq] using hr_dist
          rw [abs_of_pos hr_pos] at this
          exact lt_of_lt_of_le this (min_le_left _ _)
        linarith
      have h2r_dist : dist (2 * r) 0 < δ₁ := by
        have : |r| < min (RΩ / 2) (δ₁ / 2) := by simpa [Real.dist_eq] using hr_dist
        rw [abs_of_pos hr_pos] at this
        have h2 : r < δ₁ / 2 := lt_of_lt_of_le this (min_le_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith
      have htan_lt := hδ₁ (show (0 : ℝ) < 2 * r by positivity) h2r_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (zpow_nonneg (by positivity) _) ENNReal.toReal_nonneg)] at htan_lt
      -- Every y ∈ M.K ∩ B(x₀, r) has |⟪y - x₀, ν⟫| ≤ ε' * r
      have hslab : ∀ y ∈ M.K ∩ Metric.ball x₀ r, |inner ℝ (y - x₀) ν| ≤ ε' * r := by
        intro y ⟨hyK, hyB⟩
        by_contra hgt
        push Not at hgt
        have hball_y_sub : Metric.ball y ((ε' / 2) * r) ⊆
            Metric.ball x₀ (2 * r) ∩ { x | (ε' / 4) * (2 * r) < |inner ℝ (x - x₀) ν| } := by
          intro z hz
          have hy_lt : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
          have hz_lt : ‖z - y‖ < (ε' / 2) * r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm]
            have htri : ‖z - x₀‖ ≤ ‖z - y‖ + ‖y - x₀‖ := by
              have : z - x₀ = (z - y) + (y - x₀) := by abel
              rw [this]; exact norm_add_le _ _
            have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
            nlinarith
          · have hdot : |inner ℝ (z - y) ν| ≤ (ε' / 2) * r := by
              calc |inner ℝ (z - y) ν| ≤ ‖z - y‖ * ‖ν‖ := abs_real_inner_le_norm _ _
                _ ≤ (ε' / 2) * r := by rw [hν_norm, mul_one]; exact le_of_lt hz_lt
            have htri : |inner ℝ (y - x₀) ν| ≤ |inner ℝ (z - x₀) ν| + |inner ℝ (z - y) ν| := by
              have : inner ℝ (y - x₀) ν = inner ℝ (z - x₀) ν - inner ℝ (z - y) ν := by
                rw [← inner_sub_left]; congr 1; abel
              rw [this]; exact abs_sub _ _
            have hhalf : (ε' / 4) * (2 * r) = (ε' / 2) * r := by ring
            have htwo : ε' * r = (ε' / 2) * r + (ε' / 2) * r := by ring
            change (ε' / 4) * (2 * r) < |inner ℝ (z - x₀) ν|
            linarith only [hgt, hdot, htri, hhalf, htwo]
        have hBy_Ω : Metric.ball y ((ε' / 2) * r) ⊆ Ω :=
          (hball_y_sub.trans inter_subset_left).trans ((Metric.ball_subset_ball (le_of_lt hr_lt_R)).trans hRΩ_sub)
        have hahlf_y := (ext.ahlfors_regularity M.toGriffithAlmostMinimizer y ((ε' / 2) * r)
          (by positivity) hBy_Ω (by simp [zeroGauge]; exact le_of_lt ext.heps_Ahlf.1)).2.2 hyK
        have h2r_fin : hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ (2 * r)) < ⊤ :=
          lt_of_le_of_lt (ext.ahlfors_regularity M.toGriffithAlmostMinimizer x₀ (2 * r)
            (by positivity) ((Metric.ball_subset_ball (le_of_lt hr_lt_R)).trans hRΩ_sub)
            (by simp [zeroGauge]; exact le_of_lt ext.heps_Ahlf.1)).2.1 ENNReal.ofReal_lt_top
        have hmono_real : (hausdorffEuc (N - 1) (M.K ∩ Metric.ball y ((ε' / 2) * r))).toReal ≤
            (hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ (2 * r) ∩
              { x | (ε' / 4) * (2 * r) < |inner ℝ (x - x₀) ν| })).toReal := by
          refine ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) h2r_fin))
            (measure_mono ?_)
          intro z ⟨hzK, hzB⟩
          exact ⟨⟨hzK, (hball_y_sub hzB).1⟩, (hball_y_sub hzB).2⟩
        have hpow_2r : (2 * r) ^ (1 - (N : ℤ)) = ((2 * r) ^ (N - 1))⁻¹ := by
          have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
          rw [this, zpow_neg, zpow_natCast]
        have hge : ext.C_Ahlf⁻¹ * (ε' / 4) ^ (N - 1) ≤
            (2 * r) ^ (1 - (N : ℤ)) *
              (hausdorffEuc (N - 1) (M.K ∩ Metric.ball x₀ (2 * r) ∩
                { x | (ε' / 4) * (2 * r) < |inner ℝ (x - x₀) ν| })).toReal := by
          rw [hpow_2r]
          have h1 : ((2 * r) ^ (N - 1))⁻¹ * (ext.C_Ahlf⁻¹ * ((ε' / 2) * r) ^ (N - 1)) =
              ext.C_Ahlf⁻¹ * (ε' / 4) ^ (N - 1) := by
            have hdiv : ((ε' / 2) * r) / (2 * r) = ε' / 4 := by field_simp [ne_of_gt hr_pos]; ring
            calc ((2 * r) ^ (N - 1))⁻¹ * (ext.C_Ahlf⁻¹ * ((ε' / 2) * r) ^ (N - 1))
                = ext.C_Ahlf⁻¹ * (((ε' / 2) * r) / (2 * r)) ^ (N - 1) := by rw [div_pow]; ring
              _ = ext.C_Ahlf⁻¹ * (ε' / 4) ^ (N - 1) := by rw [hdiv]
          rw [← h1]
          exact mul_le_mul_of_nonneg_left (le_trans hahlf_y hmono_real) (by positivity)
        linarith
      have hdir_le : betaKDir M.K x₀ r ν ≤ ε' := by
        unfold betaKDir
        rw [inv_mul_le_iff₀ hr_pos]
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν|, x₀, ⟨hx₀.1, Metric.mem_ball_self hr_pos⟩, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        linarith [hslab y hy]
      have hβ_le_dir : betaK M.K x₀ r ≤ betaKDir M.K x₀ r ν := by
        unfold betaK
        refine csInf_le ⟨0, ?_⟩ ⟨ν, hν_sph, rfl⟩
        rintro _ ⟨u, _, rfl⟩
        unfold betaKDir
        refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) ?_
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (M.K ∩ Metric.ball x₀ r)) := by
          refine ⟨r * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
        exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
          (le_csSup hbdd ⟨x₀, ⟨hx₀.1, Metric.mem_ball_self hr_pos⟩, rfl⟩)
      have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      linarith
    -- Step 2: Pick small r₀ > 0 so betaK ≤ min(ε₀/2, 1/8) and jumpNormWith ≥ 2/ε₀
    have hV1_pos : 0 < (volume (Metric.ball (0 : Euc N) 1)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
        (ne_of_lt measure_ball_lt_top)
    have hdiff_pos : 0 < ‖uPos - uNeg‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let δ : ℝ := ‖uPos - uNeg‖ / (8 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_small : 2 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal * δ < ‖uPos - uNeg‖ / 4 := by
      have hden_pos : 0 < 8 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal + 1 := by positivity
      calc 2 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal * δ
          = (2 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal) *
              (‖uPos - uNeg‖ / (8 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal + 1)) := rfl
        _ < (2 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal + 1 / 4) *
              (‖uPos - uNeg‖ / (8 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal + 1)) := by
            refine mul_lt_mul_of_pos_right (by linarith) (div_pos hdiff_pos hden_pos)
        _ = ‖uPos - uNeg‖ / 4 := by field_simp [ne_of_gt hden_pos]; ring
    -- Thresholds for small r₀ > 0:
    let targetVol : ℝ := (1 / (4 * (8 : ℝ) ^ N)) * (volume (Metric.ball (0 : Euc N) 1)).toReal
    have htargetVol_pos : 0 < targetVol := by positivity
    obtain ⟨d1, hd1_pos, hd1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hβ_lim (min (ε₀ / 2) (1 / 8)) (lt_min (by positivity) (by norm_num))
    obtain ⟨d2, hd2_pos, hd2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω_lim (δ ^ 2 * targetVol / (C_KP * (RΩ + 1))) (by positivity)
    obtain ⟨d3, hd3_pos, hd3⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hlim_pos δ hδ_pos) targetVol htargetVol_pos
    obtain ⟨d4, hd4_pos, hd4⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hlim_neg δ hδ_pos) targetVol htargetVol_pos
    let d5 : ℝ := (ε₀ * ‖uPos - uNeg‖ / 4) ^ 2
    have hd5_pos : 0 < d5 := by positivity
    let r₀ : ℝ := (1 / 2) * min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5)
    have hr₀_pos : 0 < r₀ := by
      dsimp only [r₀]
      have h1 : 0 < min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5) :=
        lt_min (lt_min (by positivity) (lt_min hd1_pos hd2_pos)) (lt_min (lt_min hd3_pos hd4_pos) hd5_pos)
      positivity
    have hr₀_lt_RΩ : r₀ < RΩ := by
      have h1 : min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5) ≤ RΩ / 2 :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp only [r₀]; linarith
    have hr₀_lt_d1 : r₀ < d1 := by
      have h1 : min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5) ≤ d1 :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      dsimp only [r₀]; linarith
    have hr₀_lt_d2 : r₀ < d2 := by
      have h1 : min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5) ≤ d2 :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      dsimp only [r₀]; linarith
    have hr₀_lt_d3 : r₀ < d3 := by
      have h1 : min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5) ≤ d3 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      dsimp only [r₀]; linarith
    have hr₀_lt_d4 : r₀ < d4 := by
      have h1 : min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5) ≤ d4 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      dsimp only [r₀]; linarith
    have hr₀_lt_d5 : r₀ < d5 := by
      have h1 : min (min (RΩ / 2) (min d1 d2)) (min (min d3 d4) d5) ≤ d5 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [r₀]; linarith
    have hB_r₀ : Metric.ball x₀ r₀ ⊆ Ω := (Metric.ball_subset_ball (le_of_lt hr₀_lt_RΩ)).trans hRΩ_sub
    have hβ_r₀ : betaK M.K x₀ r₀ < min (ε₀ / 2) (1 / 8) := by
      have h1 := hd1 hr₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; exact hr₀_lt_d1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (betaK_nonneg hN hr₀_pos hx₀.1)] at h1
    have hω_r₀ : omegaU M.u M.K Ω x₀ r₀ < δ ^ 2 * targetVol / (C_KP * (RΩ + 1)) := by
      have h1 := hd2 hr₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; exact hr₀_lt_d2)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (omegaU_nonneg hr₀_pos)] at h1
    have hpos_r₀ : (volume { y ∈ polarCapPos (0 : Euc N) 1 0 ν | δ < ‖M.u (x₀ + r₀ • y) - uPos‖ }).toReal < targetVol := by
      have h1 := hd3 hr₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; exact hr₀_lt_d3)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
    have hneg_r₀ : (volume { y ∈ polarCapNeg (0 : Euc N) 1 0 ν | δ < ‖M.u (x₀ + r₀ • y) - uNeg‖ }).toReal < targetVol := by
      have h1 := hd4 hr₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; exact hr₀_lt_d4)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
    -- Pick optimal normal ν₀ for betaK M.K x₀ r₀ oriented so 0 ≤ ⟪ν₀, ν⟫
    obtain ⟨ν_raw, hν_raw⟩ := exists_optimal_normal_betaK hN M.K x₀ r₀ hr₀_pos hx₀.1
    let ν₀ : Euc N := if 0 ≤ inner ℝ ν_raw ν then ν_raw else -ν_raw
    have hν₀_opt : IsOptimalNormal M.K x₀ r₀ ν₀ := by
      dsimp only [ν₀]; split_ifs
      · exact hν_raw
      · refine ⟨by simpa [Metric.mem_sphere] using hν_raw.1, ?_⟩
        have : betaKDir M.K x₀ r₀ (-ν_raw) = betaKDir M.K x₀ r₀ ν_raw := by
          unfold betaKDir; congr 1; congr 1; ext y; simp only [inner_neg_right, abs_neg]
        rw [this]; exact hν_raw.2
    have hν₀_norm : ‖ν₀‖ = 1 := by simpa [Metric.mem_sphere] using hν₀_opt.1
    have hν₀_dot : 0 ≤ inner ℝ ν₀ ν := by
      dsimp only [ν₀]; split_ifs with h; exact h; rw [inner_neg_left]; linarith
    -- Overlap direction w := (ν₀ + ν) / ‖ν₀ + ν‖ gives ⟪w, ν₀⟫ = ⟪w, ν⟫ ≥ 1 / √2
    have hsum_sq : (2 : ℝ) ≤ ‖ν₀ + ν‖ ^ 2 := by
      rw [norm_add_sq_real, hν₀_norm, hν_norm]; linarith
    have hsum_pos : 0 < ‖ν₀ + ν‖ := by nlinarith [norm_nonneg (ν₀ + ν)]
    let w : Euc N := ‖ν₀ + ν‖⁻¹ • (ν₀ + ν)
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum_pos),
        inv_mul_cancel₀ (ne_of_gt hsum_pos)]
    have hw_dot_ν₀ : 1 / Real.sqrt 2 ≤ inner ℝ w ν₀ := by
      have h1 : inner ℝ (ν₀ + ν) ν₀ = 1 + inner ℝ ν₀ ν := by
        rw [inner_add_left, real_inner_self_eq_norm_sq, hν₀_norm, real_inner_comm]; ring
      have h2 : ‖ν₀ + ν‖ ^ 2 = 2 * (1 + inner ℝ ν₀ ν) := by
        rw [norm_add_sq_real, hν₀_norm, hν_norm]; ring
      have hdot : inner ℝ w ν₀ = ‖ν₀ + ν‖ / 2 := by
        dsimp only [w]; rw [real_inner_smul_left, h1]
        have : 1 + inner ℝ ν₀ ν = ‖ν₀ + ν‖ ^ 2 / 2 := by linarith
        rw [this]; field_simp [ne_of_gt hsum_pos]
      rw [hdot]
      have hrt : Real.sqrt 2 ≤ ‖ν₀ + ν‖ := by
        have := Real.sqrt_le_sqrt hsum_sq
        rwa [Real.sqrt_sq (le_of_lt hsum_pos)] at this
      have h2eq : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
        rw [div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (by norm_num), one_mul]
        exact (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      linarith
    have hw_dot_ν : 1 / Real.sqrt 2 ≤ inner ℝ w ν := by
      have h1 : inner ℝ (ν₀ + ν) ν = inner ℝ ν₀ ν + 1 := by
        rw [inner_add_left, real_inner_self_eq_norm_sq, hν_norm]; ring
      have h2 : ‖ν₀ + ν‖ ^ 2 = 2 * (1 + inner ℝ ν₀ ν) := by
        rw [norm_add_sq_real, hν₀_norm, hν_norm]; ring
      have hdot : inner ℝ w ν = ‖ν₀ + ν‖ / 2 := by
        dsimp only [w]; rw [real_inner_smul_left, h1]
        have : inner ℝ ν₀ ν + 1 = ‖ν₀ + ν‖ ^ 2 / 2 := by linarith
        rw [this]; field_simp [ne_of_gt hsum_pos]
      rw [hdot]
      have hrt : Real.sqrt 2 ≤ ‖ν₀ + ν‖ := by
        have := Real.sqrt_le_sqrt hsum_sq
        rwa [Real.sqrt_sq (le_of_lt hsum_pos)] at this
      have h2eq : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
        rw [div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (by norm_num), one_mul]
        exact (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      linarith
    -- Apply Korn-Poincaré on B(x₀, r₀) to bound ‖M.u - aPos‖_{L^2(D^+)} and ‖M.u - aNeg‖_{L^2(D^-)}
    set β₀ := betaK M.K x₀ r₀
    have hβ₀_nn : 0 ≤ β₀ := betaK_nonneg hN hr₀_pos hx₀.1
    have hβ₀_18 : β₀ < 1 / 8 := lt_of_lt_of_le hβ_r₀ (min_le_right _ _)
    have hβ₀_half : β₀ ≤ 1 / 2 := by linarith
    have hslab₀ : ∀ y ∈ M.K ∩ Metric.ball x₀ r₀, |inner ℝ (y - x₀) ν₀| ≤ β₀ * r₀ := by
      intro y hy
      have heq := hν₀_opt.2
      unfold betaKDir at heq
      have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x₀) ν₀|) '' (M.K ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
        calc |inner ℝ (z - x₀) ν₀| ≤ ‖z - x₀‖ * ‖ν₀‖ := abs_real_inner_le_norm _ _
          _ ≤ r₀ := by rw [hν₀_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hle := le_csSup hbdd ⟨y, hy, rfl⟩
      have : sSup ((fun z : Euc N => |inner ℝ (z - x₀) ν₀|) '' (M.K ∩ Metric.ball x₀ r₀)) = β₀ * r₀ := by
        dsimp only [β₀]; rw [← heq]; field_simp [ne_of_gt hr₀_pos]
      linarith
    have hint₀ : IntegrableOn (fun y => frobNormSq (symGrad M.u (Ω \ M.K) y))
        (Metric.ball x₀ r₀ \ M.K) volume :=
      ahlfors_integrable_ball hN ext M.toGriffithAlmostMinimizer hr₀_pos hB_r₀
        (by simp [zeroGauge]; exact le_of_lt ext.heps_Ahlf.1)
    have hKP₀ := hKP M.u M.K x₀ ν₀ r₀ β₀ hr₀_pos hβ₀_nn hβ₀_half hB_r₀ hν₀_opt.1 M.hu_w12 hslab₀ hint₀
    set aPos := meanRigidMotion M.u (Ω \ M.K) (polarCapPos x₀ r₀ (β₀ * r₀) ν₀)
    set aNeg := meanRigidMotion M.u (Ω \ M.K) (polarCapNeg x₀ r₀ (β₀ * r₀) ν₀)
    -- Helper to bound ‖a(x₀ + r₀ y) - u_lim‖ < ‖uPos - uNeg‖ / 4 on B_1 for either sign ±
    have hcap_bound : ∀ (sgn : ℝ) (a : AffineMapN N) (u_lim : Euc N) (D : Set (Euc N)) (C_cap : Set (Euc N)),
        (sgn = 1 ∨ sgn = -1) →
        C_cap ⊆ Metric.ball (0 : Euc N) 1 →
        (∀ y ∈ Metric.ball ((sgn * (3 / 4 : ℝ)) • w) (1 / 8),
          y ∈ C_cap ∧ x₀ + r₀ • y ∈ D) →
        IntegrableOn (fun z => ‖M.u z - a.eval z‖ ^ 2) D volume →
        (∫ z in D, ‖M.u z - a.eval z‖ ^ 2) ≤
          C_KP * r₀ ^ 2 * ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z) →
        (volume { y ∈ C_cap | δ < ‖M.u (x₀ + r₀ • y) - u_lim‖ }).toReal < targetVol →
        ∀ y ∈ Metric.ball (0 : Euc N) 1, ‖a.eval (x₀ + r₀ • y) - u_lim‖ < ‖uPos - uNeg‖ / 4 := by
      intro sgn a u_lim D C_cap hsgn hC_sub_B1 hball_in hKP_int hKP_side hlim_side
      let Bp := Metric.ball ((sgn * (3 / 4 : ℝ)) • w) (1 / 8)
      have hBp_sub_B1 : Bp ⊆ Metric.ball (0 : Euc N) 1 := fun y hy => hC_sub_B1 (hball_in y hy).1
      -- Define affine map a_resc(y) := a(x₀ + r₀ y) - u_lim = (r₀ • a.A) y + (a(x₀) - u_lim)
      let a_resc : AffineMapN N := ⟨r₀ • a.A, a.eval x₀ - u_lim⟩
      have ha_resc_eval : ∀ y : Euc N, a_resc.eval y = a.eval (x₀ + r₀ • y) - u_lim := fun y => by
        dsimp only [a_resc, AffineMapN.eval, matMulEuc]
        ext i
        change ((r₀ • a.A).mulVec (EuclideanSpace.equiv (Fin N) ℝ y) i) +
            ((a.A.mulVec (EuclideanSpace.equiv (Fin N) ℝ x₀) i + a.b i) - u_lim i) =
          (a.A.mulVec (EuclideanSpace.equiv (Fin N) ℝ (x₀ + r₀ • y)) i + a.b i) - u_lim i
        have hcoord : ∀ j, (EuclideanSpace.equiv (Fin N) ℝ (x₀ + r₀ • y)) j =
            (EuclideanSpace.equiv (Fin N) ℝ x₀) j + r₀ * (EuclideanSpace.equiv (Fin N) ℝ y) j := fun _ => rfl
        have hterm : ∀ j, r₀ * a.A i j * (EuclideanSpace.equiv (Fin N) ℝ y) j =
            a.A i j * (r₀ * (EuclideanSpace.equiv (Fin N) ℝ y) j) := fun _ => by ring
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, hcoord,
          mul_add, Finset.sum_add_distrib, hterm]
        ring
      let U : Set (Euc N) := { y ∈ Bp | ‖a_resc.eval y‖ ≤ 2 * δ }
      have ha_cont : Continuous a_resc.eval := by
        have hlin : Continuous (matMulEuc a_resc.A) := by
          have : matMulEuc a_resc.A = fun y => (EuclideanSpace.equiv (Fin N) ℝ).symm
              (a_resc.A.mulVec (EuclideanSpace.equiv (Fin N) ℝ y)) := rfl
          rw [this]
          exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
            ((Matrix.mulVecLin a_resc.A).continuous_of_finiteDimensional.comp
              (EuclideanSpace.equiv (Fin N) ℝ).continuous)
        exact hlin.add continuous_const
      have hU_meas : MeasurableSet U :=
        measurableSet_ball.inter (isClosed_le ha_cont.norm continuous_const).measurableSet
      have hU_sub : U ⊆ Metric.ball (0 : Euc N) 1 := fun y hy => hBp_sub_B1 hy.1
      have hBp_fin : volume Bp < ⊤ := measure_ball_lt_top
      let S1 := { y ∈ Bp | δ < ‖M.u (x₀ + r₀ • y) - u_lim‖ }
      have hS1_le : (volume S1).toReal < targetVol := by
        have hsub : S1 ⊆ { y ∈ C_cap | δ < ‖M.u (x₀ + r₀ • y) - u_lim‖ } := fun y hy => ⟨(hball_in y hy.1).1, hy.2⟩
        have hC_fin : volume { y ∈ C_cap | δ < ‖M.u (x₀ + r₀ • y) - u_lim‖ } ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (fun y hy => hC_sub_B1 hy.1)) measure_ball_lt_top)
        exact lt_of_le_of_lt (ENNReal.toReal_mono hC_fin (measure_mono hsub)) hlim_side
      let T : Euc N → Euc N := fun y => x₀ + r₀ • y
      let S2 := { y ∈ Bp | δ < ‖M.u (T y) - a.eval (T y)‖ }
      have hS2_le : (volume S2).toReal < targetVol := by
        let Bz := Metric.ball (x₀ + (sgn * (3 * r₀ / 4)) • w) (r₀ / 8)
        have hBz_sub : Bz ⊆ D := by
          intro z hz
          let y := r₀⁻¹ • (z - x₀)
          have hy_mem : y ∈ Bp := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hz_lt : ‖z - (x₀ + (sgn * (3 * r₀ / 4)) • w)‖ < r₀ / 8 := by
              simpa [Bz, Metric.mem_ball, dist_eq_norm] using hz
            have hre : y - (sgn * (3 / 4 : ℝ)) • w = r₀⁻¹ • (z - (x₀ + (sgn * (3 * r₀ / 4)) • w)) := by
              dsimp only [y]
              rw [smul_sub, smul_sub, smul_add, smul_smul r₀⁻¹ (sgn * (3 * r₀ / 4)) w]
              have : r₀⁻¹ * (sgn * (3 * r₀ / 4)) = sgn * (3 / 4) := by field_simp [ne_of_gt hr₀_pos]
              rw [this]; abel
            rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀_pos)]
            calc r₀⁻¹ * ‖z - (x₀ + (sgn * (3 * r₀ / 4)) • w)‖ < r₀⁻¹ * (r₀ / 8) :=
                  mul_lt_mul_of_pos_left hz_lt (inv_pos.mpr hr₀_pos)
              _ = 1 / 8 := by field_simp [ne_of_gt hr₀_pos]
          have hzy : x₀ + r₀ • y = z := by
            dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr₀_pos), one_smul]; abel
          rw [← hzy]; exact (hball_in y hy_mem).2
        have hTS2_sub : T '' S2 ⊆ { z ∈ Bz | δ ^ 2 ≤ ‖M.u z - a.eval z‖ ^ 2 } := by
          rintro _ ⟨y, ⟨hyBp, hygt⟩, rfl⟩
          refine ⟨?_, by nlinarith [norm_nonneg (M.u (T y) - a.eval (T y))]⟩
          rw [Metric.mem_ball, dist_eq_norm]
          have hy_lt : ‖y - (sgn * (3 / 4 : ℝ)) • w‖ < 1 / 8 := by
            simpa [Bp, Metric.mem_ball, dist_eq_norm] using hyBp
          have hre : T y - (x₀ + (sgn * (3 * r₀ / 4)) • w) = r₀ • (y - (sgn * (3 / 4 : ℝ)) • w) := by
            dsimp only [T]; rw [smul_sub, smul_smul r₀ (sgn * (3 / 4)) w]
            have : r₀ * (sgn * (3 / 4)) = sgn * (3 * r₀ / 4) := by ring
            rw [this]; abel
          rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
          nlinarith
        have hvol_T : volume (T '' S2) = ENNReal.ofReal (r₀ ^ N) * volume S2 := by
          have hT_eq : T '' S2 = (fun z => (-x₀) + z) ⁻¹' ((fun y => r₀ • y) '' S2) := by
            ext z; simp only [mem_preimage, mem_image, T]; constructor
            · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, by abel⟩
            · rintro ⟨a, ha, heq⟩; refine ⟨a, ha, ?_⟩
              have := congrArg (fun v => x₀ + v) heq; rwa [← add_assoc, add_neg_cancel, zero_add] at this
          rw [hT_eq, measure_preimage_add]
          change volume (r₀ • S2) = _
          rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr₀_pos N)]
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict Bz)
          (ae_of_all _ fun z => sq_nonneg (‖M.u z - a.eval z‖)) (hKP_int.mono_set hBz_sub) (δ ^ 2)
        have hmeas_le : volume (T '' S2) ≤ (volume.restrict Bz) { z | δ ^ 2 ≤ ‖M.u z - a.eval z‖ ^ 2 } := by
          rw [Measure.restrict_apply' measurableSet_ball]
          exact measure_mono fun z hz => ⟨(hTS2_sub hz).2, (hTS2_sub hz).1⟩
        have hfin_ge : (volume.restrict Bz) { z | δ ^ 2 ≤ ‖M.u z - a.eval z‖ ^ 2 } ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) (by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top))
        have hreal_le : (volume (T '' S2)).toReal ≤
            ((volume.restrict Bz) { z | δ ^ 2 ≤ ‖M.u z - a.eval z‖ ^ 2 }).toReal :=
          ENNReal.toReal_mono hfin_ge hmeas_le
        have hint_Bz_le : (∫ z in Bz, ‖M.u z - a.eval z‖ ^ 2) ≤
            C_KP * r₀ ^ 2 * ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z) :=
          le_trans (setIntegral_mono_set hKP_int (ae_of_all _ fun _ => sq_nonneg _)
            (Eventually.of_forall hBz_sub)) hKP_side
        have hT_real : (volume (T '' S2)).toReal = r₀ ^ N * (volume S2).toReal := by
          rw [hvol_T, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        have hω_eq : r₀ ^ 2 * (∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z)) =
            r₀ ^ (N + 1) * omegaU M.u M.K Ω x₀ r₀ := by
          unfold omegaU
          have h1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
          rw [h1, zpow_neg, zpow_natCast]
          have hpow : r₀ ^ (N + 1) * (r₀ ^ (N - 1))⁻¹ = r₀ ^ 2 := by
            have hN2 : (N + 1 : ℕ) = (N - 1) + 2 := by omega
            rw [hN2, pow_add, mul_comm (r₀ ^ (N - 1)), mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hr₀_pos)), mul_one]
          calc r₀ ^ 2 * ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z)
              = (r₀ ^ (N + 1) * (r₀ ^ (N - 1))⁻¹) *
                  ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z) := by rw [hpow]
            _ = r₀ ^ (N + 1) * ((r₀ ^ (N - 1))⁻¹ *
                  ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z)) := by ring
        have hmul_le : δ ^ 2 * (r₀ ^ N * (volume S2).toReal) ≤
            C_KP * r₀ ^ (N + 1) * omegaU M.u M.K Ω x₀ r₀ := by
          have h1 : δ ^ 2 * (volume (T '' S2)).toReal ≤ ∫ z in Bz, ‖M.u z - a.eval z‖ ^ 2 :=
            le_trans (mul_le_mul_of_nonneg_left hreal_le (sq_nonneg δ)) hmarkov
          rw [hT_real] at h1
          have h2 : C_KP * r₀ ^ 2 * ∫ z in Metric.ball x₀ r₀ \ M.K, frobNormSq (symGrad M.u (Ω \ M.K) z) =
              C_KP * r₀ ^ (N + 1) * omegaU M.u M.K Ω x₀ r₀ := by rw [mul_assoc, hω_eq]; ring
          linarith
        have hlt_rhs : C_KP * r₀ ^ (N + 1) * omegaU M.u M.K Ω x₀ r₀ <
            δ ^ 2 * (r₀ ^ N * targetVol) := by
          have h1 : C_KP * r₀ * omegaU M.u M.K Ω x₀ r₀ < δ ^ 2 * targetVol := by
            have hR1 : r₀ < RΩ + 1 := by linarith
            have hmul := mul_lt_mul_of_pos_left hω_r₀ (mul_pos hC_KP_pos hr₀_pos)
            have hle : C_KP * r₀ * (δ ^ 2 * targetVol / (C_KP * (RΩ + 1))) ≤ δ ^ 2 * targetVol := by
              calc C_KP * r₀ * (δ ^ 2 * targetVol / (C_KP * (RΩ + 1)))
                  = (r₀ / (RΩ + 1)) * (δ ^ 2 * targetVol) := by
                    field_simp [ne_of_gt hC_KP_pos, ne_of_gt (by linarith : 0 < RΩ + 1)]
                _ ≤ 1 * (δ ^ 2 * targetVol) := mul_le_mul_of_nonneg_right
                    ((div_le_one (by linarith)).mpr (le_of_lt hR1)) (by positivity)
                _ = δ ^ 2 * targetVol := one_mul _
            linarith
          have h2 := mul_lt_mul_of_pos_left h1 (pow_pos hr₀_pos N)
          have hl : r₀ ^ N * (C_KP * r₀ * omegaU M.u M.K Ω x₀ r₀) =
              C_KP * r₀ ^ (N + 1) * omegaU M.u M.K Ω x₀ r₀ := by rw [pow_succ]; ring
          have hr : r₀ ^ N * (δ ^ 2 * targetVol) = δ ^ 2 * (r₀ ^ N * targetVol) := by ring
          linarith
        have hstrict : δ ^ 2 * r₀ ^ N * (volume S2).toReal < δ ^ 2 * r₀ ^ N * targetVol := by linarith
        exact lt_of_mul_lt_mul_left hstrict (by positivity)
      have hBp_diff_sub : Bp \ U ⊆ S1 ∪ S2 := by
        intro y ⟨hyBp, hyNotU⟩
        by_contra hnot
        rw [mem_union, not_or] at hnot
        have h1 : ‖M.u (x₀ + r₀ • y) - u_lim‖ ≤ δ := by
          by_contra hgt; push Not at hgt; exact hnot.1 ⟨hyBp, hgt⟩
        have h2 : ‖M.u (x₀ + r₀ • y) - a.eval (x₀ + r₀ • y)‖ ≤ δ := by
          by_contra hgt; push Not at hgt; exact hnot.2 ⟨hyBp, hgt⟩
        apply hyNotU
        refine ⟨hyBp, ?_⟩
        rw [ha_resc_eval]
        have htri : ‖a.eval (x₀ + r₀ • y) - u_lim‖ ≤
            ‖M.u (x₀ + r₀ • y) - a.eval (x₀ + r₀ • y)‖ + ‖M.u (x₀ + r₀ • y) - u_lim‖ := by
          have : a.eval (x₀ + r₀ • y) - u_lim =
              -(M.u (x₀ + r₀ • y) - a.eval (x₀ + r₀ • y)) + (M.u (x₀ + r₀ • y) - u_lim) := by abel
          rw [this]; calc ‖-(M.u (x₀ + r₀ • y) - a.eval (x₀ + r₀ • y)) + (M.u (x₀ + r₀ • y) - u_lim)‖
              ≤ ‖-(M.u (x₀ + r₀ • y) - a.eval (x₀ + r₀ • y))‖ + ‖M.u (x₀ + r₀ • y) - u_lim‖ := norm_add_le _ _
            _ = _ := by rw [norm_neg]
        linarith
      have hBp_vol : (volume Bp).toReal = (1 / (8 : ℝ) ^ N) * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
        let _ : Nontrivial (Euc N) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => by
          have := congrArg (fun v => v ⟨0, by omega⟩) h; simp at this⟩⟩
        dsimp only [Bp]
        rw [Measure.addHaar_ball volume ((sgn * (3 / 4 : ℝ)) • w) (by norm_num : (0 : ℝ) ≤ 1 / 8),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, one_div_pow]
      have hU_vol : (1 / (4 * (8 : ℝ) ^ N)) * (volume (Metric.ball (0 : Euc N) 1)).toReal ≤ (volume U).toReal := by
        have hsplit : volume Bp = volume U + volume (Bp \ U) := by
          have h1 : Bp = U ∪ (Bp \ U) := (Set.union_sdiff_cancel (show U ⊆ Bp from fun y hy => hy.1)).symm
          have hdisj : Disjoint U (Bp \ U) := disjoint_sdiff_self_right
          conv_lhs => rw [h1]
          exact measure_union hdisj (measurableSet_ball.diff hU_meas)
        have hU_fin : volume U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (show U ⊆ Bp from fun y hy => hy.1)) hBp_fin)
        have hdiff_fin : volume (Bp \ U) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) hBp_fin)
        have hreal_split : (volume Bp).toReal = (volume U).toReal + (volume (Bp \ U)).toReal := by
          rw [hsplit, ENNReal.toReal_add hU_fin hdiff_fin]
        have hS1_fin : volume S1 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (show S1 ⊆ Bp from fun y hy => hy.1)) hBp_fin)
        have hS2_fin : volume S2 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (show S2 ⊆ Bp from fun y hy => hy.1)) hBp_fin)
        have hdiff_le : (volume (Bp \ U)).toReal ≤ (volume S1).toReal + (volume S2).toReal := by
          have h1 : volume (Bp \ U) ≤ volume S1 + volume S2 :=
            le_trans (measure_mono hBp_diff_sub) (measure_union_le S1 S2)
          have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS1_fin, hS2_fin⟩) h1
          rwa [ENNReal.toReal_add hS1_fin hS2_fin] at h2
        have h4t : (volume Bp).toReal = 4 * targetVol := by
          rw [hBp_vol]; dsimp only [targetVol]; ring
        linarith
      have haff_res := (haff a_resc 0 1 U zero_lt_one hU_meas hU_sub hU_vol).1
      have hint_U_le : (∫ y in U, ‖a_resc.eval y‖ ^ 2) ≤
          (2 * δ) ^ 2 * (volume (Metric.ball (0 : Euc N) 1)).toReal := by
        have hint_const : IntegrableOn (fun _ : Euc N => (2 * δ) ^ 2) U volume :=
          integrableOn_const (lt_of_le_of_lt (measure_mono hU_sub) measure_ball_lt_top).ne
        have hint_a : IntegrableOn (fun y => ‖a_resc.eval y‖ ^ 2) U volume :=
          (ha_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc N) 1) |>.mono_set
            (hU_sub.trans Metric.ball_subset_closedBall)
        have h1 : (∫ y in U, ‖a_resc.eval y‖ ^ 2) ≤ ∫ _ in U, (2 * δ) ^ 2 :=
          setIntegral_mono_on hint_a hint_const hU_meas fun y hy =>
            pow_le_pow_left₀ (norm_nonneg _) hy.2 2
        rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
        have hU_le_B1 : (volume U).toReal ≤ (volume (Metric.ball (0 : Euc N) 1)).toReal :=
          ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top) (measure_mono hU_sub)
        nlinarith [sq_nonneg (2 * δ)]
      intro y hy
      rw [← ha_resc_eval]
      have h1 := haff_res y hy
      rw [Real.one_rpow, mul_one] at h1
      have hsqrt : Real.sqrt (∫ z in U, ‖a_resc.eval z‖ ^ 2) ≤
          2 * δ * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal := by
        calc Real.sqrt (∫ z in U, ‖a_resc.eval z‖ ^ 2)
            ≤ Real.sqrt ((2 * δ) ^ 2 * (volume (Metric.ball (0 : Euc N) 1)).toReal) :=
              Real.sqrt_le_sqrt hint_U_le
          _ = 2 * δ * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc ‖a_resc.eval y‖ ≤ c_aff * Real.sqrt (∫ z in U, ‖a_resc.eval z‖ ^ 2) := h1
        _ ≤ c_aff * (2 * δ * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal) :=
            mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc_aff_pos)
        _ = 2 * c_aff * Real.sqrt (volume (Metric.ball (0 : Euc N) 1)).toReal * δ := by ring
        _ < ‖uPos - uNeg‖ / 4 := hδ_small
    have hrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h34_gt : (1 / 2 : ℝ) < 3 / (4 * Real.sqrt 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hball_pos_in : ∀ y ∈ Metric.ball (((1 : ℝ) * (3 / 4 : ℝ)) • w) (1 / 8),
        y ∈ polarCapPos (0 : Euc N) 1 0 ν ∧ x₀ + r₀ • y ∈ polarCapPos x₀ r₀ (β₀ * r₀) ν₀ := by
      intro y hy
      have hy_lt : ‖y - (3 / 4 : ℝ) • w‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_B1 : y ∈ Metric.ball (0 : Euc N) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖(3 / 4 : ℝ) • w‖ = 3 / 4 := by rw [norm_smul, Real.norm_eq_abs, hw_norm]; norm_num
        have htri : ‖y‖ ≤ ‖y - (3 / 4 : ℝ) • w‖ + ‖(3 / 4 : ℝ) • w‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - (3 / 4 : ℝ) • w) ((3 / 4 : ℝ) • w)
        linarith
      have hdot_gen : ∀ u : Euc N, ‖u‖ = 1 → 1 / Real.sqrt 2 ≤ inner ℝ w u → (1 / 4 : ℝ) < inner ℝ y u := by
        intro u hu hw_u
        have h1 : inner ℝ y u = inner ℝ (y - (3 / 4 : ℝ) • w) u + (3 / 4) * inner ℝ w u := by
          have : y = (y - (3 / 4 : ℝ) • w) + (3 / 4 : ℝ) • w := by abel
          conv_lhs => rw [this]; rw [inner_add_left, real_inner_smul_left]
        have h2 : |inner ℝ (y - (3 / 4 : ℝ) • w) u| < 1 / 8 := by
          calc |inner ℝ (y - (3 / 4 : ℝ) • w) u| ≤ ‖y - (3 / 4 : ℝ) • w‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ < 1 / 8 := by rw [hu, mul_one]; exact hy_lt
        have h3 : (3 / 4 : ℝ) * inner ℝ w u ≥ 3 / (4 * Real.sqrt 2) := by
          calc (3 / 4 : ℝ) * inner ℝ w u ≥ (3 / 4) * (1 / Real.sqrt 2) := mul_le_mul_of_nonneg_left hw_u (by norm_num)
            _ = 3 / (4 * Real.sqrt 2) := by ring
        linarith [(abs_lt.mp h2).1]
      refine ⟨⟨hy_B1, by rw [sub_zero]; linarith [hdot_gen ν hν_norm hw_dot_ν]⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
        have : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy_B1
        nlinarith
      · rw [add_sub_cancel_left, real_inner_smul_left]
        nlinarith [hdot_gen ν₀ hν₀_norm hw_dot_ν₀]
    have hball_neg_in : ∀ y ∈ Metric.ball (((-1 : ℝ) * (3 / 4 : ℝ)) • w) (1 / 8),
        y ∈ polarCapNeg (0 : Euc N) 1 0 ν ∧ x₀ + r₀ • y ∈ polarCapNeg x₀ r₀ (β₀ * r₀) ν₀ := by
      intro y hy
      have hy_lt : ‖y - (-(3 / 4 : ℝ)) • w‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_B1 : y ∈ Metric.ball (0 : Euc N) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖(-(3 / 4 : ℝ)) • w‖ = 3 / 4 := by rw [norm_smul, Real.norm_eq_abs, hw_norm]; norm_num
        have htri : ‖y‖ ≤ ‖y - (-(3 / 4 : ℝ)) • w‖ + ‖(-(3 / 4 : ℝ)) • w‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - (-(3 / 4 : ℝ)) • w) ((-(3 / 4 : ℝ)) • w)
        linarith
      have hdot_gen : ∀ u : Euc N, ‖u‖ = 1 → 1 / Real.sqrt 2 ≤ inner ℝ w u → (1 / 4 : ℝ) < -(inner ℝ y u) := by
        intro u hu hw_u
        have h1 : inner ℝ y u = inner ℝ (y - (-(3 / 4 : ℝ)) • w) u - (3 / 4) * inner ℝ w u := by
          have : y = (y - (-(3 / 4 : ℝ)) • w) + (-(3 / 4 : ℝ)) • w := by abel
          conv_lhs => rw [this]
          rw [inner_add_left, real_inner_smul_left]; ring
        have h2 : |inner ℝ (y - (-(3 / 4 : ℝ)) • w) u| < 1 / 8 := by
          calc |inner ℝ (y - (-(3 / 4 : ℝ)) • w) u| ≤ ‖y - (-(3 / 4 : ℝ)) • w‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ < 1 / 8 := by rw [hu, mul_one]; exact hy_lt
        have h3 : (3 / 4 : ℝ) * inner ℝ w u ≥ 3 / (4 * Real.sqrt 2) := by
          calc (3 / 4 : ℝ) * inner ℝ w u ≥ (3 / 4) * (1 / Real.sqrt 2) := mul_le_mul_of_nonneg_left hw_u (by norm_num)
            _ = 3 / (4 * Real.sqrt 2) := by ring
        linarith [(abs_lt.mp h2).2]
      refine ⟨⟨hy_B1, by rw [sub_zero]; linarith [hdot_gen ν hν_norm hw_dot_ν]⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
        have : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy_B1
        nlinarith
      · rw [add_sub_cancel_left, real_inner_smul_left]
        nlinarith [hdot_gen ν₀ hν₀_norm hw_dot_ν₀]
    have hDp_sub : polarCapPos x₀ r₀ (β₀ * r₀) ν₀ ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzgt⟩ =>
      ⟨hzB, fun hzK => by have h1 := hslab₀ z ⟨hzK, hzB⟩; linarith [(abs_le.mp h1).2]⟩
    have hDm_sub : polarCapNeg x₀ r₀ (β₀ * r₀) ν₀ ⊆ Metric.ball x₀ r₀ \ M.K := fun z ⟨hzB, hzgt⟩ =>
      ⟨hzB, fun hzK => by have h1 := hslab₀ z ⟨hzK, hzB⟩; linarith [(abs_le.mp h1).1]⟩
    have hf_nn : ∀ z, 0 ≤ frobNormSq (symGrad M.u (Ω \ M.K) z) := fun z => by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hpos_bd := hcap_bound 1 aPos uPos (polarCapPos x₀ r₀ (β₀ * r₀) ν₀) (polarCapPos 0 1 0 ν)
      (Or.inl rfl) (fun y hy => hy.1) hball_pos_in hKP₀.1
      (le_trans hKP₀.2.2.1 (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint₀ (ae_of_all _ hf_nn) (Eventually.of_forall hDp_sub)) (by positivity))) hpos_r₀
    have hneg_bd := hcap_bound (-1) aNeg uNeg (polarCapNeg x₀ r₀ (β₀ * r₀) ν₀) (polarCapNeg 0 1 0 ν)
      (Or.inr rfl) (fun y hy => hy.1) hball_neg_in hKP₀.2.1
      (le_trans hKP₀.2.2.2 (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint₀ (ae_of_all _ hf_nn) (Eventually.of_forall hDm_sub)) (by positivity))) hneg_r₀
    have hj_gt : 2 / ε₀ < jumpNormWith M.u M.K Ω x₀ r₀ ν₀ := by
      have hinf_ge : ‖uPos - uNeg‖ / 2 ≤
          sInf ((fun z : Euc N => ‖aPos.eval z - aNeg.eval z‖) '' (M.K ∩ Metric.ball x₀ r₀)) := by
        refine le_csInf ⟨‖aPos.eval x₀ - aNeg.eval x₀‖, x₀, ⟨hx₀.1, Metric.mem_ball_self hr₀_pos⟩, rfl⟩ ?_
        rintro _ ⟨z, ⟨_, hzB⟩, rfl⟩
        let y := r₀⁻¹ • (z - x₀)
        have hy_B1 : y ∈ Metric.ball (0 : Euc N) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀_pos)]
          have hz_lt : ‖z - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
          calc r₀⁻¹ * ‖z - x₀‖ < r₀⁻¹ * r₀ := mul_lt_mul_of_pos_left hz_lt (inv_pos.mpr hr₀_pos)
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hr₀_pos)
        have hzy : x₀ + r₀ • y = z := by
          dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr₀_pos), one_smul]; abel
        have hp := hpos_bd y hy_B1
        have hn := hneg_bd y hy_B1
        rw [hzy] at hp hn
        have htri : ‖uPos - uNeg‖ ≤ ‖aPos.eval z - uPos‖ + ‖aPos.eval z - aNeg.eval z‖ + ‖aNeg.eval z - uNeg‖ := by
          have : uPos - uNeg = -(aPos.eval z - uPos) + (aPos.eval z - aNeg.eval z) + (aNeg.eval z - uNeg) := by abel
          rw [this]
          calc ‖-(aPos.eval z - uPos) + (aPos.eval z - aNeg.eval z) + (aNeg.eval z - uNeg)‖
              ≤ ‖-(aPos.eval z - uPos) + (aPos.eval z - aNeg.eval z)‖ + ‖aNeg.eval z - uNeg‖ := norm_add_le _ _
            _ ≤ ‖-(aPos.eval z - uPos)‖ + ‖aPos.eval z - aNeg.eval z‖ + ‖aNeg.eval z - uNeg‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ = _ := by rw [norm_neg]
        linarith
      have hsqrt_lt : Real.sqrt r₀ < ε₀ * ‖uPos - uNeg‖ / 4 := by
        have h1 : Real.sqrt r₀ < Real.sqrt d5 := Real.sqrt_lt_sqrt (le_of_lt hr₀_pos) hr₀_lt_d5
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hdiv_gt : 2 / ε₀ < (Real.sqrt r₀)⁻¹ * (‖uPos - uNeg‖ / 2) := by
        rw [← div_eq_inv_mul, div_lt_div_iff₀ hε₀_pos (Real.sqrt_pos.mpr hr₀_pos)]
        nlinarith
      have hj_ge : (Real.sqrt r₀)⁻¹ * (‖uPos - uNeg‖ / 2) ≤ jumpNormWith M.u M.K Ω x₀ r₀ ν₀ :=
        mul_le_mul_of_nonneg_left hinf_ge (inv_nonneg.mpr (Real.sqrt_nonneg r₀))
      linarith
    have hj_pos : 0 < jumpNormWith M.u M.K Ω x₀ r₀ ν₀ := lt_trans (by positivity) hj_gt
    have hj_inv_lt : (jumpNormWith M.u M.K Ω x₀ r₀ ν₀)⁻¹ < ε₀ / 2 := by
      have h1 := inv_strictAnti₀ (by positivity : (0 : ℝ) < 2 / ε₀) hj_gt
      rwa [inv_div] at h1
    let hM0 := M.toGriffithAlmostMinimizer.toZeroPowerGauge (1 / 2) (by norm_num)
    have hsmall_main : betaK hM0.K x₀ r₀ + (jumpNormWith hM0.u hM0.K Ω x₀ r₀ ν₀)⁻¹ +
        (powerGauge 0 (1 / 2) (le_refl 0) (by norm_num)).val r₀ ≤ ε₀ := by
      change betaK M.K x₀ r₀ + (jumpNormWith M.u M.K Ω x₀ r₀ ν₀)⁻¹ + 0 * r₀ ^ (1 / 2 : ℝ) ≤ ε₀
      have hβ_half_ε : betaK M.K x₀ r₀ < ε₀ / 2 := lt_of_lt_of_le hβ_r₀ (min_le_left _ _)
      linarith
    have hres := (hmain Ω 0 (le_refl 0) hM0 x₀ r₀ hx₀.1 hr₀_pos hB_r₀ ν₀ hν₀_opt hj_pos hsmall_main).2.2 rfl
    exact ⟨c * r₀, mul_pos hc_pos hr₀_pos, (Metric.ball_subset_ball (by nlinarith)).trans hB_r₀, hres⟩
  -- Step 3: Build K_reg and K_sing := M.K \ K_reg
  let K_reg : Set (Euc N) :=
    { x ∈ M.K | ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ Ω ∧
        IsEmbeddedC1AlphaHypersurface hN M.K (Metric.ball x ρ) ⟨1 / 2, by norm_num⟩ }
  let K_sing : Set (Euc N) := M.K \ K_reg
  have hK_sing_sub_Z : K_sing ⊆ Z := by
    intro x ⟨hxK, hxnot⟩
    by_contra hxZ
    exact hxnot ⟨hxK, hreg_ae x ⟨hxK, hxZ⟩⟩
  have hK_reg_open_in_K : ∃ U : Set (Euc N), IsOpen U ∧ K_reg = U ∩ M.K := by
    let U : Set (Euc N) := ⋃ (x : Euc N) (hx : x ∈ K_reg), Metric.ball x (Classical.choose hx.2)
    refine ⟨U, isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_ball, ?_⟩
    ext y; constructor
    · intro hy
      refine ⟨mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (Classical.choose_spec hy.2).1⟩, hy.1⟩
    · rintro ⟨hyU, hyK⟩
      rcases mem_iUnion₂.mp hyU with ⟨x, hx_reg, hyB⟩
      have hspec := Classical.choose_spec hx_reg.2
      have hdist : dist y x < Classical.choose hx_reg.2 := Metric.mem_ball.mp hyB
      let ρy := Classical.choose hx_reg.2 - dist y x
      have hρy_pos : 0 < ρy := sub_pos.mpr hdist
      have hBy_sub : Metric.ball y ρy ⊆ Metric.ball x (Classical.choose hx_reg.2) := by
        intro z hz; rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x]
      refine ⟨hyK, ρy, hρy_pos, hBy_sub.trans hspec.2.1, fun z ⟨hzK, hzB⟩ => ?_⟩
      obtain ⟨r, hr_pos, hr_sub, hr_graph⟩ := hspec.2.2 z ⟨hzK, hBy_sub hzB⟩
      -- Shrink r so B(z, r') ⊆ B(y, ρy)
      have hz_dist : dist z y < ρy := Metric.mem_ball.mp hzB
      let r' := min r (ρy - dist z y)
      have hr'_pos : 0 < r' := lt_min hr_pos (sub_pos.mpr hz_dist)
      have hBr'_sub : Metric.ball z r' ⊆ Metric.ball y ρy := by
        intro w hw; rw [Metric.mem_ball] at hw ⊢
        have : dist w z < ρy - dist z y := lt_of_lt_of_le hw (min_le_right _ _)
        linarith [dist_triangle w z y]
      refine ⟨r', hr'_pos, hBr'_sub, ?_⟩
      rcases hr_graph with ⟨Q, g, C, hg_cd, hg_hold, hg0, hgraph⟩
      refine ⟨Q, g, C, hg_cd, hg_hold.mono (Metric.ball_subset_ball (min_le_left _ _)), hg0, ?_⟩
      ext w; simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hwK, hwB⟩
        have hwB_r : w ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) hwB
        have hmem : w ∈ M.K ∩ Metric.ball z r := ⟨hwK, hwB_r⟩
        rw [hgraph] at hmem
        exact ⟨hwB, hmem.2⟩
      · rintro ⟨hwB, hweq⟩
        have hwB_r : w ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) hwB
        have hmem : w ∈ { x | x ∈ Metric.ball z r ∧
            lastCoord hN (Q (x - z)) = g (projHoriz hN (Q (x - z))) } := ⟨hwB_r, hweq⟩
        rw [← hgraph] at hmem
        exact ⟨hmem.1, hwB⟩
  refine ⟨K_sing, sdiff_subset, ?_, measure_mono_null hK_sing_sub_Z hZ_null, ?_⟩
  · obtain ⟨U, hU_open, hK_reg_eq⟩ := hK_reg_open_in_K
    refine ⟨sdiff_subset, Uᶜ, hU_open.isClosed_compl, ?_⟩
    ext x; simp only [K_sing, hK_reg_eq, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
  · intro x ⟨⟨hxK, hx_not_sing⟩, _⟩
    have hx_reg : x ∈ K_reg := by
      by_contra hnot; exact hx_not_sing ⟨hxK, hnot⟩
    obtain ⟨ρ, hρ_pos, hBρ_Ω, hhyp⟩ := hx_reg.2
    -- Notice M.K ∩ B(x, ρ) ⊆ K_reg, so B(x, ρ) ⊆ Ω \ K_sing!
    have hBρ_disj : Disjoint (Metric.ball x ρ) K_sing := by
      rw [Set.disjoint_left]
      intro y hyB ⟨hyK, hy_not_reg⟩
      have hdist : dist y x < ρ := Metric.mem_ball.mp hyB
      let ρy := ρ - dist y x
      have hBy_sub : Metric.ball y ρy ⊆ Metric.ball x ρ := by
        intro z hz; rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x]
      apply hy_not_reg
      refine ⟨hyK, ρy, sub_pos.mpr hdist, hBy_sub.trans hBρ_Ω, fun z ⟨hzK, hzB⟩ => ?_⟩
      obtain ⟨r, hr_pos, hr_sub, Q, g, C, hg_cd, hg_hold, hg0, hgraph⟩ := hhyp z ⟨hzK, hBy_sub hzB⟩
      have hz_dist : dist z y < ρy := Metric.mem_ball.mp hzB
      let r' := min r (ρy - dist z y)
      refine ⟨r', lt_min hr_pos (sub_pos.mpr hz_dist), fun w hw => by
        rw [Metric.mem_ball] at hw ⊢
        linarith [dist_triangle w z y, min_le_right r (ρy - dist z y)],
        Q, g, C, hg_cd, hg_hold.mono (Metric.ball_subset_ball (min_le_left _ _)), hg0, ?_⟩
      ext w; simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hwK, hwB⟩
        have hmem : w ∈ M.K ∩ Metric.ball z r := ⟨hwK, Metric.ball_subset_ball (min_le_left _ _) hwB⟩
        rw [hgraph] at hmem; exact ⟨hwB, hmem.2⟩
      · rintro ⟨hwB, hweq⟩
        have hmem : w ∈ { x | x ∈ Metric.ball z r ∧
            lastCoord hN (Q (x - z)) = g (projHoriz hN (Q (x - z))) } :=
          ⟨Metric.ball_subset_ball (min_le_left _ _) hwB, hweq⟩
        rw [← hgraph] at hmem; exact ⟨hmem.1, hwB⟩
    obtain ⟨r, hr_pos, hr_sub, Q, g, C, hg_cd, hg_hold, hg0, hgraph⟩ := hhyp x ⟨hxK, Metric.mem_ball_self hρ_pos⟩
    refine ⟨r, hr_pos, fun y hy => ⟨hBρ_Ω (hr_sub hy), Set.disjoint_left.mp hBρ_disj (hr_sub hy)⟩,
      Q, g, C, hg_cd, hg_hold, hg0, ?_⟩
    have heq : (M.K \ K_sing) ∩ Metric.ball x r = M.K ∩ Metric.ball x r := by
      ext y; simp only [mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Set.disjoint_left.mp hBρ_disj (hr_sub h2)⟩, h2⟩
    rw [heq]; exact hgraph

end Griffith325
end
