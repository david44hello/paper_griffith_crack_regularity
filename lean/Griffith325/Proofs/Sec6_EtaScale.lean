module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Proofs.Sec2_RadialFlat
public import Griffith325.Proofs.Sec2_ConeTrace
public import Griffith325.Proofs.Sec3_Equiv
public import Griffith325.Proofs.Sec6_Scaling
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 6 (Part 3): Lemma 6.4 — Scaling and Shifting of `η_K` in `ℝ^N` (`lem:eta-scale`)

Proves `etaK K x r ≤ C_flat_N * (r₀ / r)^{N - 1} * etaK K x₀ r₀` by splitting on the angle
between optimal normals `ν_E` and `ν_K` of `E` and `K` on `B(x, r)`:
- Case 1 (`⟪ν_E, ν_K⟫ ≥ 3/4`): radial-cone `BV` flattening (`lemma_2_2_radial_flattening`) with
  `s = 3/4`, `c = 1/8` plus `theorem_3_1_part3_equiv`;
- Case 2 (`⟪ν_E, ν_K⟫ < 3/4`): orthogonal-projection lower bound on `H^{N-1}((E \ K) ∩ B(x, r))`
  combined with `etaK K x r ≤ unitBallVol (N - 1)`.
-/

/-- Helper: existence of a linear isometry equivalence `R : Euc N ≃ₗᵢ[ℝ] Euc N` sending any unit
vector `ν` to `e_N = EuclideanSpace.single ⟨N - 1, _⟩ 1`. -/
theorem exists_rot_to_eN {N : ℕ} (hN : 2 ≤ N) (ν : Euc N) (hν : ‖ν‖ = 1) :
    ∃ R : Euc N ≃ₗᵢ[ℝ] Euc N, R ν = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) := by
  let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have heN_norm : ‖eN‖ = 1 := by
    dsimp only [eN]; simp
  by_cases hEq : ν = eN
  · exact ⟨LinearIsometryEquiv.refl ℝ (Euc N), by simp [hEq, eN]⟩
  · let d : Euc N := ν - eN
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
    let u : Euc N := ‖d‖⁻¹ • d
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ (ne_of_gt hd_pos)]
    let f : Euc N →ₗ[ℝ] Euc N :=
      { toFun := fun x => x - (2 * inner ℝ x u) • u
        map_add' := fun x y => by rw [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]; ring_nf }
    have hf_inv : ∀ x, f (f x) = x := fun x => by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      have : (2 * (inner ℝ x u - 2 * inner ℝ x u)) • u = -((2 * inner ℝ x u) • u) := by
        rw [← neg_smul]; congr 1; ring
      rw [this, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖x - (2 * inner ℝ x u) • u‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, real_inner_smul_right, sq_abs]; ring
      nlinarith [norm_nonneg (x - (2 * inner ℝ x u) • u), norm_nonneg x]
    let R : Euc N ≃ₗᵢ[ℝ] Euc N :=
      { toFun := f
        invFun := f
        left_inv := hf_inv
        right_inv := hf_inv
        map_add' := f.map_add
        map_smul' := f.map_smul
        norm_map' := hf_norm }
    refine ⟨R, ?_⟩
    change ν - (2 * inner ℝ ν u) • u = eN
    have hdot : 2 * inner ℝ ν d = ‖d‖ ^ 2 := by
      dsimp only [d]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hν, norm_sub_sq_real, hν, heN_norm]; ring
    have hcoeff : (2 * inner ℝ ν u) • u = d := by
      dsimp only [u]
      rw [real_inner_smul_right, smul_smul]
      have h1 : 2 * (‖d‖⁻¹ * inner ℝ ν d) * ‖d‖⁻¹ = 1 := by
        have : 2 * inner ℝ ν d = ‖d‖ ^ 2 := hdot
        field_simp [ne_of_gt hd_pos]; linarith
      rw [h1, one_smul]
    rw [hcoeff]; dsimp only [d]; abel

/-- Helper: `divVec φ x = LinearMap.trace ℝ (Euc N) (fderiv ℝ φ x).toLinearMap`. -/
private lemma divVec_eq_trace {N : ℕ} (φ : Euc N → Euc N) (x : Euc N) :
    divVec φ x = LinearMap.trace ℝ (Euc N) (fderiv ℝ φ x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  unfold divVec
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]

/-- Helper: affine similarity invariance of variational perimeter: for `T(y) = x + r • R.symm y`
(`r > 0`, `R : Euc N ≃ₗᵢ[ℝ] Euc N`), `perimeter (T '' Q) (T '' U) = ENNReal.ofReal (r^(N-1)) * perimeter Q U`. -/
theorem perimeter_image_affine_sim {N : ℕ} (hN : 2 ≤ N)
    (R : Euc N ≃ₗᵢ[ℝ] Euc N) (x : Euc N) {r : ℝ} (hr : 0 < r)
    {Q U : Set (Euc N)} (hQ : MeasurableSet Q) (hU : MeasurableSet U) :
    let T : Euc N → Euc N := fun y => x + r • R.symm y
    perimeter (T '' Q) (T '' U) = ENNReal.ofReal (r ^ (N - 1)) * perimeter Q U := by
  intro T
  let Tinv : Euc N → Euc N := fun z => r⁻¹ • R (z - x)
  have hT_inv : ∀ y, Tinv (T y) = y := fun y => by
    dsimp only [T, Tinv]
    rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
  have hinv_T : ∀ z, T (Tinv z) = z := fun z => by
    dsimp only [T, Tinv]
    rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]
  have hT_inj : Function.Injective T := Function.LeftInverse.injective hT_inv
  have hT_cont : Continuous T := by dsimp only [T]; fun_prop
  have hTinv_cont : Continuous Tinv := by dsimp only [Tinv]; fun_prop
  let hT_homeo : Euc N ≃ₜ Euc N := ⟨⟨T, Tinv, hT_inv, hinv_T⟩, hT_cont, hTinv_cont⟩
  have hT_cd : ContDiff ℝ 1 T := by dsimp only [T]; fun_prop
  have hTinv_cd : ContDiff ℝ 1 Tinv := by dsimp only [Tinv]; fun_prop
  -- Change of variables integral: ∫ z in T '' S, f z = r^N * ∫ y in S, f (T y)
  have hint_T : ∀ (S : Set (Euc N)), MeasurableSet S → ∀ (f : Euc N → ℝ),
      (∫ z in T '' S, f z) = r ^ N * ∫ y in S, f (T y) := by
    intro S hS f
    let S1 := R.symm '' S
    have hS1 : MeasurableSet S1 := R.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hS
    let S2 := (fun w : Euc N => r • w) '' S1
    have hT_img : T '' S = (fun w : Euc N => x + w) '' S2 := by
      ext z; simp only [T, S2, S1, mem_image]; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨r • R.symm y, ⟨R.symm y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [hT_img]
    have hstep1 : ∫ z in (fun w : Euc N => x + w) '' S2, f z = ∫ w in S2, f (x + w) :=
      (measurePreserving_add_left volume x).setIntegral_image_emb
        (Homeomorph.addLeft x).measurableEmbedding f S2
    have hstep2 : ∫ w in S2, f (x + w) = r ^ N * ∫ u in S1, f (x + r • u) := by
      let L : Euc N →L[ℝ] Euc N := r • ContinuousLinearMap.id ℝ (Euc N)
      have hdet : |L.det| = r ^ N := by
        change |LinearMap.det (r • (LinearMap.id : Euc N →ₗ[ℝ] Euc N))| = _
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, abs_of_pos (pow_pos hr N)]
      have hS2_eq : S2 = L '' S1 := rfl
      rw [hS2_eq, integral_image_eq_integral_abs_det_fderiv_smul volume hS1
        (fun u _ => L.hasFDerivAt.hasFDerivWithinAt)
        (fun u _ v _ huv => smul_right_injective (Euc N) (ne_of_gt hr) huv)]
      simp only [hdet, smul_eq_mul, integral_const_mul]; rfl
    have hstep3 : ∫ u in S1, f (x + r • u) = ∫ y in S, f (T y) :=
      R.symm.measurePreserving.setIntegral_image_emb
        R.symm.toHomeomorph.measurableEmbedding (fun u => f (x + r • u)) S
    rw [hstep1, hstep2, hstep3]
  -- Pullback of divergence: divVec (fun y => R (φ (T y))) y = r * divVec φ (T y)
  have hpull_div : ∀ (φ : Euc N → Euc N), ContDiff ℝ 1 φ → ∀ y : Euc N,
      divVec (fun w => R (φ (T w))) y = r * divVec φ (T y) := by
    intro φ hφ y
    have hT_deriv : HasFDerivAt T (r • R.symm.toContinuousLinearMap) y := by
      have h1 : HasFDerivAt (fun w : Euc N => R.symm w) R.symm.toContinuousLinearMap y :=
        R.symm.toContinuousLinearMap.hasFDerivAt
      exact (h1.const_smul r).const_add x
    have hφ_deriv : HasFDerivAt φ (fderiv ℝ φ (T y)) (T y) :=
      (hφ.differentiable (by simp) (T y)).hasFDerivAt
    have hcomp : HasFDerivAt (fun w => R (φ (T w)))
        (R.toContinuousLinearMap.comp ((fderiv ℝ φ (T y)).comp (r • R.symm.toContinuousLinearMap))) y :=
      R.toContinuousLinearMap.hasFDerivAt.comp y (hφ_deriv.comp y hT_deriv)
    rw [divVec_eq_trace, divVec_eq_trace, hcomp.fderiv]
    have hlin : (R.toContinuousLinearMap.comp ((fderiv ℝ φ (T y)).comp (r • R.symm.toContinuousLinearMap))).toLinearMap =
        r • (R.toLinearEquiv.toLinearMap.comp ((fderiv ℝ φ (T y)).toLinearMap.comp R.toLinearEquiv.symm.toLinearMap)) := by
      ext w; simp
    rw [hlin, map_smul, smul_eq_mul]
    congr 1
    exact LinearMap.trace_conj' (fderiv ℝ φ (T y)).toLinearMap R.toLinearEquiv
  -- Bijection on IsUnitDivTest: φ ↔ ψ where ψ y = R (φ (T y)) and φ z = R.symm (ψ (Tinv z))
  have hpull_test : ∀ φ : Euc N → Euc N, IsUnitDivTest (T '' U) φ →
      IsUnitDivTest U (fun y => R (φ (T y))) := by
    intro φ ⟨hcd, hcs, hsupp, hnorm⟩
    have hts : tsupport (fun y => R (φ (T y))) = hT_homeo ⁻¹' tsupport φ := by
      have hsupp_eq : Function.support (fun y => R (φ (T y))) = hT_homeo ⁻¹' Function.support φ := by
        ext y; simp [Function.mem_support, map_eq_zero_iff R R.injective, hT_homeo]
      unfold tsupport; rw [hsupp_eq, ← hT_homeo.preimage_closure]
    refine ⟨R.toContinuousLinearMap.contDiff.comp (hcd.comp hT_cd), ?_, ?_, fun y => by simpa [R.norm_map] using hnorm (T y)⟩
    · rw [HasCompactSupport, hts]
      exact hT_homeo.isClosedEmbedding.isCompact_preimage hcs
    · rw [hts]
      intro y hy
      obtain ⟨u, hu, hTu⟩ := hsupp hy
      rwa [hT_inj hTu] at hu
  have hpush_test : ∀ ψ : Euc N → Euc N, IsUnitDivTest U ψ →
      IsUnitDivTest (T '' U) (fun z => R.symm (ψ (Tinv z))) := by
    intro ψ ⟨hcd, hcs, hsupp, hnorm⟩
    have hts : tsupport (fun z => R.symm (ψ (Tinv z))) = hT_homeo.symm ⁻¹' tsupport ψ := by
      have hsupp_eq : Function.support (fun z => R.symm (ψ (Tinv z))) = hT_homeo.symm ⁻¹' Function.support ψ := by
        ext z; simp [Function.mem_support, map_eq_zero_iff R.symm R.symm.injective, hT_homeo]
      unfold tsupport; rw [hsupp_eq, ← hT_homeo.symm.preimage_closure]
    refine ⟨R.symm.toContinuousLinearMap.contDiff.comp (hcd.comp hTinv_cd), ?_, ?_, fun z => by simpa [R.symm.norm_map] using hnorm (Tinv z)⟩
    · rw [HasCompactSupport, hts]
      exact hT_homeo.symm.isClosedEmbedding.isCompact_preimage hcs
    · rw [hts]
      intro z hz
      exact ⟨Tinv z, hsupp hz, hinv_T z⟩
  have hpowN : r ^ N = r ^ (N - 1) * r := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
  have hinter : (T '' Q) ∩ (T '' U) = T '' (Q ∩ U) := (Set.image_inter hT_inj).symm
  unfold perimeter
  rw [ENNReal.mul_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φ => iSup_le fun hφ => ?_
    let ψ : Euc N → Euc N := fun y => R (φ (T y))
    have hψ : IsUnitDivTest U ψ := hpull_test φ hφ
    have hint_eq : ∫ z in (T '' Q) ∩ (T '' U), divVec φ z = r ^ (N - 1) * ∫ y in Q ∩ U, divVec ψ y := by
      rw [hinter, hint_T (Q ∩ U) (hQ.inter hU), hpowN, mul_assoc, ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun (hQ.inter hU) fun y _ => ?_
      exact (hpull_div φ hφ.1 y).symm
    rw [hint_eq, ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _)]
    exact le_iSup_of_le ψ (by rw [ENNReal.mul_iSup]; exact le_iSup_of_le hψ le_rfl)
  · refine iSup_le fun ψ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hψ => ?_
    let φ : Euc N → Euc N := fun z => R.symm (ψ (Tinv z))
    have hφ : IsUnitDivTest (T '' U) φ := hpush_test ψ hψ
    have hφ_back : (fun y => R (φ (T y))) = ψ := by
      ext y i; simp [φ, hT_inv]
    have hint_eq : ∫ z in (T '' Q) ∩ (T '' U), divVec φ z = r ^ (N - 1) * ∫ y in Q ∩ U, divVec ψ y := by
      rw [hinter, hint_T (Q ∩ U) (hQ.inter hU), hpowN, mul_assoc, ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun (hQ.inter hU) fun y _ => ?_
      have h1 := hpull_div φ hφ.1 y
      rw [hφ_back] at h1; exact h1.symm
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _), ← hint_eq]
    exact le_iSup₂_of_le φ hφ le_rfl

set_option maxHeartbeats 1200000 in
/-- **Lemma 6.4 (`lem:eta-scale`)**: Universal scaling and shifting bound for `η_K` in `ℝ^N`. -/
theorem lemma_6_4_eta_scale {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) :
    ∃ C_flat_N : ℝ, 2 ≤ C_flat_N ∧
      ∀ (K E : Set (Euc N)) (x₀ x : Euc N) (r₀ r₀x r : ℝ),
        0 < r₀ → IsRelClosedIn K (Metric.ball x₀ r₀) → IsCoral K → x₀ ∈ K →
        betaK K x₀ r₀ ≤ 1 / 100 →
        hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤ →
        IsMinSepExt K E x₀ r₀ →
        x ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10) →
        r₀ / 10 ≤ r₀x → Metric.ball x r₀x ⊆ Metric.ball x₀ r₀ →
        0 < r → r ≤ r₀x →
        (∀ t : ℝ, r ≤ t → t ≤ r₀x → betaK E x t ≤ 1 / 8) →
        etaK K x r ≤ C_flat_N * (r₀ / r) ^ (N - 1) * etaK K x₀ r₀ := by
  let C_flat_N : ℝ := max (max 2 (cCone N (1 / 8) (3 / 4))) ((16 : ℝ) ^ (N - 1))
  refine ⟨C_flat_N, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro K E x₀ x r₀ r₀x r hr₀ hK_cl hK_coral hx₀ hβ0 hK_fin hE_min hx hr₀x_ge hBx_sub hr hrr₀x hβE_all
  obtain ⟨ν₀, hν₀, hEν₀⟩ := hE_min.1
  have hr₀x_pos : 0 < r₀x := by linarith
  have hBr_sub : Metric.ball x r ⊆ Metric.ball x₀ r₀ := (Metric.ball_subset_ball hrr₀x).trans hBx_sub
  have hxE : x ∈ E := hEν₀.2.2.1 ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩
  -- Step 1: E separates B(x, r) by [LL23 Lem 2.1] from B(x₀, r₀) → B(x, r₀x) → dyadically to B(x, r)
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
        rintro _ ⟨y, hy, rfl⟩; exact le_csSup hbdd ⟨y, ⟨hEν₀.2.2.1 hy, hy.2⟩, rfl⟩
    have hE_le : betaK E x₀ r₀ ≤ betaK K x₀ r₀ := by
      have hdir : betaKDir E x₀ r₀ ν₀ ≤ betaK K x₀ r₀ := by
        unfold betaKDir; rw [inv_mul_le_iff₀ hr₀]
        refine csSup_le ⟨|inner ℝ (x₀ - x₀) ν₀|, x₀, ⟨hEν₀.2.2.1 ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩ ?_
        rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩; linarith [hEν₀.2.2.2.1 y hyE]
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ν₀, hν₀.1, rfl⟩) hdir
      rintro _ ⟨u, _, rfl⟩; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr₀)) ?_
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x₀) u|) '' (E ∩ Metric.ball x₀ r₀)) := by
        refine ⟨r₀ * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
      exact le_trans (abs_nonneg (inner ℝ (x₀ - x₀) u))
        (le_csSup hbdd ⟨x₀, ⟨hEν₀.2.2.1 ⟨hx₀, Metric.mem_ball_self hr₀⟩, Metric.mem_ball_self hr₀⟩, rfl⟩)
    linarith
  have hE_sep_r₀x : Separates E x r₀x := by
    have h1 := ext.ll23_lemma_2_1 E x₀ x r₀ (r₀x / r₀) hr₀ (div_pos hr₀x_pos hr₀) hEν₀.1
      (hEν₀.2.2.1 ⟨hx₀, Metric.mem_ball_self hr₀⟩) ⟨hxE, Metric.ball_subset_ball (by linarith) hx.2⟩
      (by rwa [div_mul_cancel₀ _ (ne_of_gt hr₀)]) ⟨ν₀, hEν₀.2.2.2.2.1⟩
      (by rw [hβE_eq_0]; have : 1 / 10 ≤ r₀x / r₀ := (le_div_iff₀ hr₀).mpr (by linarith); linarith)
    rwa [div_mul_cancel₀ _ (ne_of_gt hr₀)] at h1
  have hE_sep_r : Separates E x r := by
    -- Induction on k: E separates B(x, max r (r₀x / 2^k))
    have hE_cl_t : ∀ t : ℝ, 0 < t → t ≤ r₀x → IsRelClosedIn (E ∩ Metric.ball x t) (Metric.ball x t) := by
      intro t _ htr
      obtain ⟨_, F, hF_cl, hEF⟩ := hEν₀.1
      refine ⟨inter_subset_right, F, hF_cl, ?_⟩
      rw [hEF, inter_assoc, inter_eq_right.mpr ((Metric.ball_subset_ball htr).trans hBx_sub)]
    have hsep_congr : ∀ t : ℝ, 0 < t → t ≤ r₀x → (Separates (E ∩ Metric.ball x t) x t ↔ Separates E x t) := by
      intro t _ _
      have hdir : ∀ u, betaKDir (E ∩ Metric.ball x t) x t u = betaKDir E x t u := fun u => by
        unfold betaKDir; rw [inter_assoc, inter_self]
      have hbeta : betaK (E ∩ Metric.ball x t) x t = betaK E x t := by
        unfold betaK; congr 1; ext v; simp only [mem_image]
        constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
      have hsdiff : Metric.ball x t \ (E ∩ Metric.ball x t) = Metric.ball x t \ E := by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
      constructor <;> rintro ⟨ν, ⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨ν, ⟨h1, by simpa [hdir, hbeta] using h2⟩,
        by simpa [hbeta] using h3, by simpa [hbeta, hsdiff] using h4⟩
    have hind : ∀ k : ℕ, Separates E x (max r (r₀x / (2 : ℝ) ^ k)) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, div_one, max_eq_right hrr₀x]; exact hE_sep_r₀x
      | succ k ih =>
        let t := max r (r₀x / (2 : ℝ) ^ k)
        let t' := max r (r₀x / (2 : ℝ) ^ (k + 1))
        have ht_pos : 0 < t := lt_of_lt_of_le hr (le_max_left _ _)
        have ht_le : t ≤ r₀x := max_le hrr₀x (div_le_self (le_of_lt hr₀x_pos) (one_le_pow₀ (by norm_num)))
        have ht'_pos : 0 < t' := lt_of_lt_of_le hr (le_max_left _ _)
        have ht'_le_t : t' ≤ t := max_le (le_max_left _ _)
          (le_trans (div_le_div_of_nonneg_left (le_of_lt hr₀x_pos) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))) (le_max_right _ _))
        have ht'_ge_half : t / 2 ≤ t' := by
          dsimp only [t, t']
          rcases le_total r (r₀x / (2 : ℝ) ^ k) with hle | hge
          · rw [max_eq_right hle]
            have heq : r₀x / (2 : ℝ) ^ k / 2 = r₀x / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
            rw [heq]; exact le_max_right _ _
          · rw [max_eq_left hge]; exact le_trans (by linarith) (le_max_left _ _)
        have hstep := ext.ll23_lemma_2_1 (E ∩ Metric.ball x t) x x t (t' / t) ht_pos (div_pos ht'_pos ht_pos)
          (hE_cl_t t ht_pos ht_le) ⟨hxE, Metric.mem_ball_self ht_pos⟩
          ⟨⟨hxE, Metric.mem_ball_self ht_pos⟩, Metric.mem_ball_self ht_pos⟩
          (by rw [div_mul_cancel₀ _ (ne_of_gt ht_pos)]; exact Metric.ball_subset_ball ht'_le_t)
          ((hsep_congr t ht_pos ht_le).mpr ih)
          (by
            have hdir : ∀ u, betaKDir (E ∩ Metric.ball x t) x t u = betaKDir E x t u := fun u => by
              unfold betaKDir; rw [inter_assoc, inter_self]
            have hbeta : betaK (E ∩ Metric.ball x t) x t = betaK E x t := by
              unfold betaK; congr 1; ext v; simp only [mem_image]
              constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
            rw [hbeta]
            have h1 : betaK E x t ≤ 1 / 8 := hβE_all t (le_max_left _ _) ht_le
            have h2 : 1 / 2 ≤ t' / t := (le_div_iff₀ ht_pos).mpr (by linarith)
            linarith)
        rw [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at hstep
        have heq_sub : (E ∩ Metric.ball x t) ∩ Metric.ball x t' = E ∩ Metric.ball x t' := by
          rw [inter_assoc, inter_eq_right.mpr (Metric.ball_subset_ball ht'_le_t)]
        have hsep_t' : Separates (E ∩ Metric.ball x t') x t' := by
          have hdir : ∀ u, betaKDir (E ∩ Metric.ball x t') x t' u = betaKDir (E ∩ Metric.ball x t) x t' u := fun u => by
            unfold betaKDir; rw [inter_assoc, inter_self, heq_sub]
          have hbeta : betaK (E ∩ Metric.ball x t') x t' = betaK (E ∩ Metric.ball x t) x t' := by
            unfold betaK; congr 1; ext v; simp only [mem_image]
            constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir]⟩)
          have hsdiff : Metric.ball x t' \ (E ∩ Metric.ball x t') = Metric.ball x t' \ (E ∩ Metric.ball x t) := by
            ext z; simp only [Set.mem_sdiff, mem_inter_iff]
            exact ⟨fun ⟨a, b⟩ => ⟨a, fun ⟨h1, _⟩ => b ⟨h1, a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun ⟨h1, _⟩ => b ⟨h1, Metric.ball_subset_ball ht'_le_t a⟩⟩⟩
          rcases hstep with ⟨ν, ⟨h1, h2⟩, h3, h4⟩
          exact ⟨ν, ⟨h1, by rw [hdir, hbeta]; exact h2⟩, by rw [hbeta]; exact h3, by rw [hbeta, hsdiff]; exact h4⟩
        exact (hsep_congr t' ht'_pos (le_trans ht'_le_t ht_le)).mp hsep_t'
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr hr₀x_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    have hle_r : r₀x / (2 : ℝ) ^ k ≤ r := by
      rw [one_div_pow] at hk
      have h1 := (lt_div_iff₀ hr₀x_pos).mp hk
      rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)]
      have h2 : (r₀x / r) * r = r₀x := div_mul_cancel₀ _ (ne_of_gt hr)
      have h3 := mul_lt_mul_of_pos_right hk (pow_pos (by norm_num : (0 : ℝ) < 2) k)
      rw [one_div, inv_mul_cancel₀ (pow_ne_zero k (by norm_num))] at h3
      have h4 := mul_lt_mul_of_pos_left h3 hr₀x_pos
      have h5 : r₀x * (r / r₀x * (2 : ℝ) ^ k) = r * (2 : ℝ) ^ k := by field_simp [ne_of_gt hr₀x_pos]
      linarith
    have hsep_k := hind k
    rwa [max_eq_left hle_r] at hsep_k
  -- Step 2: Pick optimal normals ν_E of E on B(x, r) and ν_K of K on B(x, r) with 0 ≤ ⟪ν_E, ν_K⟫
  obtain ⟨ν_E, hsep_E⟩ := hE_sep_r
  obtain ⟨ν_K_raw, hν_K_raw⟩ := exists_optimal_normal_betaK hN K x r hr hx.1
  let ν_K : Euc N := if 0 ≤ inner ℝ ν_E ν_K_raw then ν_K_raw else -ν_K_raw
  have hν_K : IsOptimalNormal K x r ν_K := by
    dsimp only [ν_K]; split_ifs
    · exact hν_K_raw
    · refine ⟨by simpa [Metric.mem_sphere] using hν_K_raw.1, ?_⟩
      have : betaKDir K x r (-ν_K_raw) = betaKDir K x r ν_K_raw := by
        unfold betaKDir; congr 1; congr 1; ext y; simp only [inner_neg_right, abs_neg]
      rw [this]; exact hν_K_raw.2
  have hdot_nn : 0 ≤ inner ℝ ν_E ν_K := by
    dsimp only [ν_K]; split_ifs with h; exact h; rw [inner_neg_right]; linarith
  have hνE_norm : ‖ν_E‖ = 1 := by simpa [Metric.mem_sphere] using hsep_E.1.1
  have hνK_norm : ‖ν_K‖ = 1 := by simpa [Metric.mem_sphere] using hν_K.1
  have hβE_18 : betaK E x r ≤ 1 / 8 := hβE_all r le_rfl hrr₀x
  have hβK_le_βE : betaK K x r ≤ betaK E x r := by
    unfold betaK; refine le_csInf ⟨betaKDir E x r ν_E, ν_E, hsep_E.1.1, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩) ?_
    · rintro _ ⟨v, _, rfl⟩; unfold betaKDir
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) ?_
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x) v|) '' (K ∩ Metric.ball x r)) := by
        refine ⟨r * ‖v‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg v))
      exact le_trans (abs_nonneg (inner ℝ (x - x) v)) (le_csSup hbdd ⟨x, ⟨hx.1, Metric.mem_ball_self hr⟩, rfl⟩)
    · unfold betaKDir; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hr))
      have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x) u|) '' (E ∩ Metric.ball x r)) := by
        refine ⟨r * ‖u‖, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact le_trans (abs_real_inner_le_norm _ _)
          (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) (norm_nonneg u))
      refine csSup_le ⟨|inner ℝ (x - x) u|, x, ⟨hx.1, Metric.mem_ball_self hr⟩, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩; exact le_csSup hbdd ⟨y, ⟨hEν₀.2.2.1 ⟨hy.1, hBr_sub hy.2⟩, hy.2⟩, rfl⟩
  have hβK_18 : betaK K x r ≤ 1 / 8 := le_trans hβK_le_βE hβE_18
  have hβK_nn : 0 ≤ betaK K x r := betaK_nonneg hN hr hx.1
  have hβE_nn : 0 ≤ betaK E x r := betaK_nonneg hN hr hxE
  -- Localize K to K_loc := K ∩ B(x, r) for theorem_3_1_part3_equiv
  let K_loc := K ∩ Metric.ball x r
  have hK_loc_cl : IsRelClosedIn K_loc (Metric.ball x r) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    refine ⟨inter_subset_right, F, hF_cl, ?_⟩
    dsimp only [K_loc]
    rw [hKF, inter_assoc, inter_eq_right.mpr hBr_sub]
  have hK_loc_coral : IsCoral K_loc := by
    intro z ⟨hzK, hzB⟩ s hs
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hzB
    have hsub : K ∩ Metric.ball z (min s δ) ⊆ K_loc ∩ Metric.ball z s := fun w ⟨hwK, hwB⟩ =>
      ⟨⟨hwK, hBδ (Metric.ball_subset_ball (min_le_right _ _) hwB)⟩, Metric.ball_subset_ball (min_le_left _ _) hwB⟩
    exact lt_of_lt_of_le (hK_coral z hzK (min s δ) (lt_min hs hδ)) (measure_mono hsub)
  have hK_loc_fin : hausdorffEuc (N - 1) (K_loc ∩ Metric.ball x r) < ⊤ := by
    dsimp only [K_loc]; rw [inter_assoc, inter_self]
    exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right K hBr_sub)) hK_fin
  have hdir_loc : ∀ u, betaKDir K_loc x r u = betaKDir K x r u := fun u => by
    unfold betaKDir; dsimp only [K_loc]; rw [inter_assoc, inter_self]
  have hbeta_loc : betaK K_loc x r = betaK K x r := by
    unfold betaK; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [hdir_loc]⟩)
  have heta_loc : etaK K_loc x r = etaK K x r := by
    have hCsep_eq : Csep K_loc x r = Csep K x r := by
      ext F; simp only [Csep, CsepWith, IsOptimalNormal, mem_ofPred_eq, hdir_loc, hbeta_loc, K_loc, inter_assoc, inter_self]
      constructor <;> rintro ⟨u, hu, h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨u, hu, h1, h2, h3, h4, h5, ?_⟩
      · have heq : F \ K = F \ (K ∩ Metric.ball x r) := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff]
          exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩, fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩⟩
        rwa [heq]
      · have heq : F \ (K ∩ Metric.ball x r) = F \ K := by
          ext y; simp only [Set.mem_sdiff, mem_inter_iff]
          exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
        rwa [heq]
    unfold etaK; rw [hCsep_eq]
    congr 1; congr 1; ext v; simp only [mem_image]
    constructor <;> (rintro ⟨F, hF, rfl⟩; refine ⟨F, hF, ?_⟩)
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ K_loc = F \ K := by
        ext y; simp only [K_loc, Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
      rw [heq]
    · rcases hF with ⟨_, _, h1, _⟩
      have heq : F \ K_loc = F \ K := by
        ext y; simp only [K_loc, Set.mem_sdiff, mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, h1.1 a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
      rw [heq]
  have hpart3 := (theorem_3_1_part3_equiv hN ext hr hK_loc_cl hK_loc_coral ⟨hx.1, Metric.mem_ball_self hr⟩
    (by rw [hbeta_loc]; linarith) hK_loc_fin).1
  obtain ⟨νstar, Ωstar, hνstar, hΩstar_obs, _, hΩstar_min, _, hEstar_per, hEstar_min, hη_ub⟩ := hpart3
  have hη0_eq : (hausdorffEuc (N - 1) (E \ K)).toReal = etaK K x₀ r₀ * r₀ ^ (N - 1) := by
    have h1 := hE_min.2
    have hpow : r₀ ^ (1 - (N : ℤ)) = (r₀ ^ (N - 1))⁻¹ := by
      have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow] at h1
    calc (hausdorffEuc (N - 1) (E \ K)).toReal
        = r₀ ^ (N - 1) * ((r₀ ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (E \ K)).toReal) := by
          field_simp [ne_of_gt (pow_pos hr₀ (N - 1))]
      _ = r₀ ^ (N - 1) * etaK K x₀ r₀ := by rw [h1]
      _ = etaK K x₀ r₀ * r₀ ^ (N - 1) := mul_comm _ _
  have hE_diff_fin : hausdorffEuc (N - 1) (E \ K) < ⊤ := hEν₀.2.2.2.2.2
  -- Step 3: Split on 3/4 ≤ ⟪ν_E, ν_K⟫ vs ⟪ν_E, ν_K⟫ < 3/4
  by_cases hangle : (3 / 4 : ℝ) ≤ inner ℝ ν_E ν_K
  · -- Case 1: ⟪ν_E, ν_K⟫ ≥ 3/4 — radial-cone BV flattening with s = 3/4, c = 1/8!
    let Q_loc := polarCompPos E x r ν_E
    have hBE_open : IsOpen (Metric.ball x r \ E) := by
      obtain ⟨_, F, hF_cl, hEF⟩ := hEν₀.1
      have heq : Metric.ball x r \ E = Metric.ball x r \ F := by
        ext y; simp only [Set.mem_sdiff, hEF, mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, hBr_sub a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
      rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
    have hQ_loc_open : IsOpen Q_loc := hBE_open.connectedComponentIn
    have hQ_loc_sub_BE : Q_loc ⊆ Metric.ball x r \ E := connectedComponentIn_subset _ _
    have hQ_loc_sub : Q_loc ⊆ Metric.ball x r := hQ_loc_sub_BE.trans Set.sdiff_subset
    have hE_slab_r : ∀ y ∈ E ∩ Metric.ball x r, |inner ℝ (y - x) ν_E| ≤ betaK E x r * r := by
      intro y hy
      have heq := hsep_E.1.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x) ν_E|) '' (E ∩ Metric.ball x r)) := by
        refine ⟨r, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
        calc |inner ℝ (z - x) ν_E| ≤ ‖z - x‖ * ‖ν_E‖ := abs_real_inner_le_norm _ _
          _ ≤ r := by rw [hνE_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hsup : sSup ((fun z : Euc N => |inner ℝ (z - x) ν_E|) '' (E ∩ Metric.ball x r)) = betaK E x r * r := by
        rw [← heq]; field_simp [ne_of_gt hr]
      linarith [le_csSup hbdd ⟨y, hy, rfl⟩]
    have hK_slab_r : ∀ y ∈ K ∩ Metric.ball x r, |inner ℝ (y - x) ν_K| ≤ betaK K x r * r := by
      intro y hy
      have heq := hν_K.2; unfold betaKDir at heq
      have hbdd : BddAbove ((fun z : Euc N => |inner ℝ (z - x) ν_K|) '' (K ∩ Metric.ball x r)) := by
        refine ⟨r, ?_⟩; rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
        calc |inner ℝ (z - x) ν_K| ≤ ‖z - x‖ * ‖ν_K‖ := abs_real_inner_le_norm _ _
          _ ≤ r := by rw [hνK_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hsup : sSup ((fun z : Euc N => |inner ℝ (z - x) ν_K|) '' (K ∩ Metric.ball x r)) = betaK K x r * r := by
        rw [← heq]; field_simp [ne_of_gt hr]
      linarith [le_csSup hbdd ⟨y, hy, rfl⟩]
    -- Show B(x + (3r/4)ν_K, r/8) ⊆ Q_loc and Disjoint B(x - (3r/4)ν_K, r/8) Q_loc
    let p_pos := x + (((1 + betaK E x r) / 2) * r) • ν_E
    have hp_in_cap : p_pos ∈ polarCapPos x r (betaK E x r * r) ν_E := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        simp only [p_pos, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one]
        rw [abs_of_pos (by nlinarith)]; nlinarith
      · simp only [p_pos, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
        nlinarith
    have hcap_pos_sub_BE : polarCapPos x r (betaK E x r * r) ν_E ⊆ Metric.ball x r \ E := fun y ⟨hyB, hygt⟩ =>
      ⟨hyB, fun hyE => by linarith [(abs_le.mp (hE_slab_r y ⟨hyE, hyB⟩)).2]⟩
    have hcap_pos_sub_Q : polarCapPos x r (betaK E x r * r) ν_E ⊆ Q_loc := by
      have hconv : Convex ℝ (polarCapPos x r (betaK E x r * r) ν_E) := by
        change Convex ℝ (Metric.ball x r ∩ { y : Euc N | betaK E x r * r < inner ℝ (y - x) ν_E })
        refine (convex_ball x r).inter fun a ha b hb u v hu hv huv => ?_
        change betaK E x r * r < inner ℝ ((u • a + v • b) - x) ν_E
        have hre : u • a + v • b - x = u • (a - x) + v • (b - x) := by
          calc u • a + v • b - x = u • a + v • b - (u + v) • x := by rw [huv, one_smul]
            _ = u • (a - x) + v • (b - x) := by module
        rw [hre, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have ha' : betaK E x r * r < inner ℝ (a - x) ν_E := ha
        have hb' : betaK E x r * r < inner ℝ (b - x) ν_E := hb
        by_cases hu0 : u = 0
        · subst hu0; have hv1 : v = 1 := (by linarith); subst hv1; simp [hb']
        · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          have h1 : u * (betaK E x r * r) < u * inner ℝ (a - x) ν_E := mul_lt_mul_of_pos_left ha' hup
          have h2 : v * (betaK E x r * r) ≤ v * inner ℝ (b - x) ν_E := mul_le_mul_of_nonneg_left (le_of_lt hb') hv
          have h3 : (u + v) * (betaK E x r * r) = betaK E x r * r := by rw [huv, one_mul]
          linarith
      exact hconv.isPreconnected.subset_connectedComponentIn hp_in_cap hcap_pos_sub_BE
    have hQ_disj_cap_neg : Disjoint Q_loc (polarCapNeg x r (betaK E x r * r) ν_E) := by
      rw [Set.disjoint_left]; intro q hqQ hqNeg
      have hconn : IsConnected Q_loc := isConnected_connectedComponentIn_iff.mpr (hcap_pos_sub_BE hp_in_cap)
      have hpath : IsPathConnected Q_loc := hQ_loc_open.isConnected_iff_isPathConnected.mp hconn
      exact hsep_E.2.2 p_pos hp_in_cap q hqNeg
        ((hpath.joinedIn p_pos (hcap_pos_sub_Q hp_in_cap) q hqQ).mono hQ_loc_sub_BE)
    have hanc_pos_x : Metric.ball (x + (3 * r / 4) • ν_K) (r / 8) ⊆ Q_loc := by
      intro y hy
      apply hcap_pos_sub_Q
      have hy_lt : ‖y - (x + (3 * r / 4) • ν_K)‖ < r / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_r : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : y - x = (y - (x + (3 * r / 4) • ν_K)) + (3 * r / 4) • ν_K := by abel
        calc ‖y - x‖ ≤ ‖y - (x + (3 * r / 4) • ν_K)‖ + ‖(3 * r / 4) • ν_K‖ := by rw [hre]; exact norm_add_le _ _
          _ < r / 8 + 3 * r / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνK_norm, mul_one]; linarith
          _ < r := by linarith
      refine ⟨hy_r, ?_⟩
      have hre : y - x = (y - (x + (3 * r / 4) • ν_K)) + (3 * r / 4) • ν_K := by abel
      rw [hre, inner_add_left, real_inner_smul_left, real_inner_comm ν_E ν_K]
      have hcs : |inner ℝ (y - (x + (3 * r / 4) • ν_K)) ν_E| < r / 8 := by
        calc |inner ℝ (y - (x + (3 * r / 4) • ν_K)) ν_E| ≤ ‖y - (x + (3 * r / 4) • ν_K)‖ * ‖ν_E‖ := abs_real_inner_le_norm _ _
          _ < r / 8 := by rw [hνE_norm, mul_one]; exact hy_lt
      nlinarith [(abs_lt.mp hcs).1]
    have hanc_neg_x : Disjoint (Metric.ball (x - (3 * r / 4) • ν_K) (r / 8)) Q_loc := by
      refine hQ_disj_cap_neg.symm.mono_left fun y hy => ?_
      have hy_lt : ‖y - (x - (3 * r / 4) • ν_K)‖ < r / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_r : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : y - x = (y - (x - (3 * r / 4) • ν_K)) - (3 * r / 4) • ν_K := by abel
        calc ‖y - x‖ ≤ ‖y - (x - (3 * r / 4) • ν_K)‖ + ‖(3 * r / 4) • ν_K‖ := by rw [hre]; exact norm_sub_le _ _
          _ < r / 8 + 3 * r / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hνK_norm, mul_one]; linarith
          _ < r := by linarith
      refine ⟨hy_r, ?_⟩
      have hre : y - x = (y - (x - (3 * r / 4) • ν_K)) - (3 * r / 4) • ν_K := by abel
      rw [hre, inner_sub_left, real_inner_smul_left, real_inner_comm ν_E ν_K]
      have hcs : |inner ℝ (y - (x - (3 * r / 4) • ν_K)) ν_E| < r / 8 := by
        calc |inner ℝ (y - (x - (3 * r / 4) • ν_K)) ν_E| ≤ ‖y - (x - (3 * r / 4) • ν_K)‖ * ‖ν_E‖ := abs_real_inner_le_norm _ _
          _ < r / 8 := by rw [hνE_norm, mul_one]; exact hy_lt
      nlinarith [(abs_lt.mp hcs).2]
    -- Bound perimeter Q_loc (B(x, r)) < ⊤ and perimeter Q_loc (B(x, r) \ K_loc) ≤ H^{N-1}(E \ K)
    have hess_Q : essentialBoundary Q_loc ∩ Metric.ball x r ⊆ E ∩ Metric.ball x r := by
      intro z ⟨hzEss, hzB⟩
      refine ⟨?_, hzB⟩
      by_contra hznotE
      by_cases hzQ : z ∈ Q_loc
      · obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hQ_loc_open z hzQ
        apply hzEss.2
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
        have hnull : Q_locᶜ ∩ Metric.ball z s = ∅ := by
          ext w; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
          intro hnot hw; exact hnot (hBδ (Metric.ball_subset_ball (le_of_lt hs.2) hw))
        simp [hnull]
      · let C := connectedComponentIn (Metric.ball x r \ E) z
        have hC_open : IsOpen C := hBE_open.connectedComponentIn
        have hzC : z ∈ C := mem_connectedComponentIn ⟨hzB, hznotE⟩
        have hC_disj : Disjoint C Q_loc := Set.disjoint_left.mpr fun w hwC hwQ => by
          have heq : C = Q_loc := by
            dsimp only [C, Q_loc, polarCompPos] at hwC hwQ ⊢
            exact (connectedComponentIn_eq hwC).trans (connectedComponentIn_eq hwQ).symm
          exact hzQ (heq ▸ hzC)
        obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hC_open z hzC
        apply hzEss.1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
        have hnull : Q_loc ∩ Metric.ball z s = ∅ := by
          ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hwQ hw; exact Set.disjoint_left.mp hC_disj (hBδ (Metric.ball_subset_ball (le_of_lt hs.2) hw)) hwQ
        simp [hnull]
    have hE_B_fin : hausdorffEuc (N - 1) (E ∩ Metric.ball x r) < ⊤ := by
      have hsub : E ∩ Metric.ball x r ⊆ (K ∩ Metric.ball x₀ r₀) ∪ (E \ K) := fun y ⟨hyE, hyB⟩ => by
        by_cases hyK : y ∈ K; exact Or.inl ⟨hyK, hBr_sub hyB⟩; exact Or.inr ⟨hyE, hyK⟩
      exact lt_of_le_of_lt (le_trans (measure_mono hsub) (measure_union_le _ _))
        (ENNReal.add_lt_top.mpr ⟨hK_fin, hE_diff_fin⟩)
    have hQ_perB_fin : perimeter Q_loc (Metric.ball x r) < ⊤ := by
      have hfed := (ext.afp00_federer_perim Q_loc (Metric.ball x r) Metric.isOpen_ball hQ_loc_open.measurableSet
        (lt_of_le_of_lt (measure_mono hess_Q) hE_B_fin)).1
      rw [hfed]
      have hsub : reducedBoundary Q_loc ∩ Metric.ball x r ⊆ E ∩ Metric.ball x r := fun y ⟨hy1, hy2⟩ =>
        hess_Q ⟨reducedBoundary_subset_essentialBoundary hy1, hy2⟩
      exact lt_of_le_of_lt (measure_mono hsub) hE_B_fin
    have hUK_loc_open : IsOpen (Metric.ball x r \ K_loc) := by
      obtain ⟨_, F, hF_cl, hKF⟩ := hK_loc_cl
      have heq : Metric.ball x r \ K_loc = Metric.ball x r \ F := by
        ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
      rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
    have hQ_perUK_le : perimeter Q_loc (Metric.ball x r \ K_loc) ≤ hausdorffEuc (N - 1) (E \ K) := by
      have hess_UK : essentialBoundary Q_loc ∩ (Metric.ball x r \ K_loc) ⊆ E \ K := fun y ⟨hy1, hy2, hy3⟩ =>
        ⟨(hess_Q ⟨hy1, hy2⟩).1, fun hyK => hy3 ⟨hyK, hy2⟩⟩
      have hfed := (ext.afp00_federer_perim Q_loc (Metric.ball x r \ K_loc) hUK_loc_open hQ_loc_open.measurableSet
        (lt_of_le_of_lt (measure_mono hess_UK) hE_diff_fin)).1
      rw [hfed]
      exact measure_mono fun y ⟨hy1, hy2⟩ => hess_UK ⟨reducedBoundary_subset_essentialBoundary hy1, hy2⟩
    -- Rotate & rescale B(x, r) to B(0, 1) sending ν_K ↦ e_N via T(y) = x + r • R.symm y
    obtain ⟨R, hR_νK⟩ := exists_rot_to_eN hN ν_K hνK_norm
    let eN : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    let T : Euc N → Euc N := fun y => x + r • R.symm y
    let Tinv : Euc N → Euc N := fun z => r⁻¹ • R (z - x)
    have hT_inv : ∀ y, Tinv (T y) = y := fun y => by
      dsimp only [T, Tinv]
      rw [add_sub_cancel_left, map_smul, R.apply_symm_apply, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
    have hinv_T : ∀ z, T (Tinv z) = z := fun z => by
      dsimp only [T, Tinv]
      rw [map_smul, R.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul, add_sub_cancel]
    have hT_inj : Function.Injective T := Function.LeftInverse.injective hT_inv
    let hT_homeo : Euc N ≃ₜ Euc N :=
      ⟨⟨T, Tinv, hT_inv, hinv_T⟩, by dsimp only [T]; fun_prop, by dsimp only [Tinv]; fun_prop⟩
    have hT_ball : T '' Metric.ball (0 : Euc N) 1 = Metric.ball x r := by
      ext z; simp only [mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [T, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]; nlinarith
      · intro hz
        refine ⟨Tinv z, ?_, hinv_T z⟩
        simp only [Tinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), R.norm_map]
        calc r⁻¹ * ‖z - x‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hz (inv_pos.mpr hr)
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hr)
    have hT_inner : ∀ y : Euc N, inner ℝ (T y - x) ν_K = r * inner ℝ y eN := fun y => by
      dsimp only [T, eN]
      rw [add_sub_cancel_left, real_inner_smul_left, ← R.symm_apply_apply ν_K,
          R.symm.inner_map_map y (R ν_K), hR_νK]
    let K1 : Set (Euc N) := Tinv '' K_loc
    let Q1 : Set (Euc N) := Tinv '' Q_loc
    have hT_K1 : T '' K1 = K_loc := by
      ext z; simp only [K1, mem_image]
      exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => by rw [← h, hinv_T]; exact hw, fun hz => ⟨Tinv z, ⟨z, hz, rfl⟩, hinv_T z⟩⟩
    have hT_Q1 : T '' Q1 = Q_loc := by
      ext z; simp only [Q1, mem_image]
      exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => by rw [← h, hinv_T]; exact hw, fun hz => ⟨Tinv z, ⟨z, hz, rfl⟩, hinv_T z⟩⟩
    have hT_me : MeasurableEmbedding T := by
      have : (hT_homeo : Euc N → Euc N) = T := by ext y; rfl
      rw [← this]; exact hT_homeo.measurableEmbedding
    have hTinv_me : MeasurableEmbedding Tinv := by
      have : (hT_homeo.symm : Euc N → Euc N) = Tinv := by ext y; rfl
      rw [← this]; exact hT_homeo.symm.measurableEmbedding
    have hT_cont : Continuous T := by dsimp only [T]; fun_prop
    have hK1_cl : IsRelClosedIn K1 (Metric.ball (0 : Euc N) 1) := by
      obtain ⟨hsub, F, hF_cl, hKF⟩ := hK_loc_cl
      refine ⟨?_, T ⁻¹' F, hF_cl.preimage hT_cont, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hzB : T (Tinv z) ∈ T '' Metric.ball (0 : Euc N) 1 := by rw [hinv_T, hT_ball]; exact hsub hz
        obtain ⟨y, hy, hyz⟩ := hzB; rwa [← hT_inj hyz]
      · ext y; simp only [K1, mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hzF : z ∈ F := (hKF ▸ hz).1
          have hzB : z ∈ Metric.ball x r := hsub hz
          refine ⟨by rw [hinv_T]; exact hzF, ?_⟩
          have : T (Tinv z) ∈ T '' Metric.ball (0 : Euc N) 1 := by rw [hinv_T, hT_ball]; exact hzB
          obtain ⟨w, hw, hwz⟩ := this; rwa [← hT_inj hwz]
        · rintro ⟨hyF, hyB⟩
          have hTyB : T y ∈ Metric.ball x r := hT_ball ▸ ⟨y, hyB, rfl⟩
          exact ⟨T y, hKF ▸ ⟨hyF, hTyB⟩, hT_inv y⟩
    have hK1_slab : ∀ y ∈ K1, |inner ℝ y eN| ≤ betaK K x r := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 := hK_slab_r z hz
      have h2 := hT_inner (Tinv z)
      rw [hinv_T] at h2
      rw [h2, abs_mul, abs_of_pos hr] at h1
      exact le_of_mul_le_mul_left (by linarith) hr
    have hQ1_meas : MeasurableSet Q1 := hTinv_me.measurableSet_image.mpr hQ_loc_open.measurableSet
    have hQ1_sub : Q1 ⊆ Metric.ball (0 : Euc N) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      have : T (Tinv z) ∈ T '' Metric.ball (0 : Euc N) 1 := by rw [hinv_T, hT_ball]; exact hQ_loc_sub hz
      obtain ⟨w, hw, hwz⟩ := this; rwa [← hT_inj hwz]
    have hQ1_perB : perimeter Q1 (Metric.ball (0 : Euc N) 1) < ⊤ := by
      have hsim := perimeter_image_affine_sim hN R x hr hQ1_meas (measurableSet_ball (x := (0 : Euc N)) (ε := 1))
      dsimp only at hsim
      rw [hT_Q1, hT_ball] at hsim
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hr (N - 1))).ne'] at hsim
      exact ne_of_lt hQ_perB_fin hsim
    have hanc_pos1 : Metric.ball ((3 / 4 : ℝ) • eN) (1 / 8) ⊆ Q1 := by
      intro y hy
      have hTy : T y ∈ Metric.ball (x + (3 * r / 4) • ν_K) (r / 8) := by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have hre : T y - (x + (3 * r / 4) • ν_K) = r • R.symm (y - (3 / 4 : ℝ) • eN) := by
          dsimp only [T, eN]; rw [map_sub, map_smul, ← hR_νK, R.symm_apply_apply, smul_sub, smul_smul]
          have : r * (3 / 4) = 3 * r / 4 := by ring
          rw [this]; abel
        rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]; nlinarith
      exact ⟨T y, hanc_pos_x hTy, hT_inv y⟩
    have hanc_neg1 : Disjoint (Metric.ball ((-(3 / 4 : ℝ)) • eN) (1 / 8)) Q1 := by
      rw [Set.disjoint_left]; rintro y hy ⟨z, hzQ, rfl⟩
      have hTz : z ∈ Metric.ball (x - (3 * r / 4) • ν_K) (r / 8) := by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have hre : z - (x - (3 * r / 4) • ν_K) = r • R.symm (Tinv z - (-(3 / 4 : ℝ)) • eN) := by
          dsimp only [Tinv, eN]
          rw [map_sub, map_smul, map_smul, R.symm_apply_apply, ← hR_νK, R.symm_apply_apply,
              smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
          have : r * -(3 / 4) = -(3 * r / 4) := by ring
          rw [this, neg_smul]; abel
        rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hr, R.symm.norm_map]; nlinarith
      exact Set.disjoint_left.mp hanc_neg_x hTz hzQ
    -- Apply Lemma 2.2 on B_1 with β = betaK K x r, s = 3/4, c = 1/8!
    have hflat22 := lemma_2_2_radial_flattening hN ext hβK_nn hβK_18 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
      le_rfl (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
      (by norm_num : (3 / 4 : ℝ) + 1 / 8 ≤ 1) hK1_cl hK1_slab hQ1_meas hQ1_sub hQ1_perB hanc_pos1 hanc_neg1
    let Qtilde1 := (Q1 ∪ polarCapPos 0 1 (betaK K x r) eN) \ polarCapNeg 0 1 (betaK K x r) eN
    let Qflat := T '' Qtilde1
    have hQflat_obs : Qflat ∈ ObstacleClass K_loc x r ν_K := by
      refine ⟨hT_me.measurableSet_image.mpr hflat22.1,
        by rw [← hT_ball]; exact Set.image_mono hflat22.2.1, ?_, ?_⟩
      · have hsub : polarCapPos x r (betaK K_loc x r * r) ν_K ⊆ Qflat := by
          intro z ⟨hzB, hzgt⟩
          rw [hbeta_loc] at hzgt
          refine ⟨Tinv z, hflat22.2.2.1 ⟨?_, ?_⟩, hinv_T z⟩
          · have : T (Tinv z) ∈ T '' Metric.ball (0 : Euc N) 1 := by rw [hinv_T, hT_ball]; exact hzB
            obtain ⟨w, hw, hwz⟩ := this; rwa [← hT_inj hwz]
          · have h2 := hT_inner (Tinv z); rw [hinv_T] at h2
            rw [sub_zero]; rw [h2] at hzgt; exact lt_of_mul_lt_mul_left (by linarith) (le_of_lt hr)
        rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
      · have hdisj : Disjoint Qflat (polarCapNeg x r (betaK K_loc x r * r) ν_K) := by
          rw [Set.disjoint_left]; rintro _ ⟨y, hyQ, rfl⟩ ⟨hzB, hzlt⟩
          rw [hbeta_loc] at hzlt
          have hyB : y ∈ Metric.ball (0 : Euc N) 1 := by
            have : T y ∈ T '' Metric.ball (0 : Euc N) 1 := hT_ball.symm ▸ hzB
            obtain ⟨w, hw, hwy⟩ := this; rwa [← hT_inj hwy]
          have h2 := hT_inner y; rw [h2] at hzlt
          have hyDm : y ∈ polarCapNeg 0 1 (betaK K x r) eN :=
            ⟨hyB, by rw [sub_zero]; exact lt_of_mul_lt_mul_left (by linarith) (le_of_lt hr)⟩
          exact Set.disjoint_left.mp hflat22.2.2.2.1 hyDm hyQ
        rw [hdisj.inter_eq, measure_empty]
    -- Compare perimeter Ωstar ≤ perimeter Qflat ≤ cCone * perimeter Q_loc ≤ cCone * H^{N-1}(E \ K)!
    have hT_diff : T '' (Metric.ball (0 : Euc N) 1 \ K1) = Metric.ball x r \ K_loc := by
      rw [Set.image_sdiff hT_inj, hT_ball, hT_K1]
    have hB1K1_meas : MeasurableSet (Metric.ball (0 : Euc N) 1 \ K1) := by
      have : Metric.ball (0 : Euc N) 1 \ K1 = T ⁻¹' (Metric.ball x r \ K_loc) := by
        ext y; simp only [mem_preimage, Set.mem_sdiff]
        constructor
        · rintro ⟨a, b⟩
          refine ⟨hT_ball ▸ ⟨y, a, rfl⟩, fun h => b ?_⟩
          have h' : T y ∈ T '' K1 := hT_K1.symm ▸ h
          obtain ⟨w, hw, hwy⟩ := h'
          rwa [← hT_inj hwy]
        · rintro ⟨a, b⟩
          refine ⟨?_, fun h => b (hT_K1 ▸ ⟨y, h, rfl⟩)⟩
          have h' : T y ∈ T '' Metric.ball (0 : Euc N) 1 := hT_ball.symm ▸ a
          obtain ⟨w, hw, hwy⟩ := h'
          rwa [← hT_inj hwy]
      rw [this]; exact hUK_loc_open.measurableSet.preimage hT_cont.measurable
    have hsim_flat := perimeter_image_affine_sim hN R x hr hflat22.1 hB1K1_meas
    have hsim_Q := perimeter_image_affine_sim hN R x hr hQ1_meas hB1K1_meas
    dsimp only at hsim_flat hsim_Q
    rw [hT_diff] at hsim_flat hsim_Q
    rw [hT_Q1] at hsim_Q
    have hper_chain : perimeter Ωstar (Metric.ball x r \ K_loc) ≤
        ENNReal.ofReal (cCone N (1 / 8) (3 / 4)) * hausdorffEuc (N - 1) (E \ K) := by
      have hνK_loc : IsOptimalNormal K_loc x r ν_K := ⟨hν_K.1, by rw [hdir_loc, hbeta_loc]; exact hν_K.2⟩
      calc perimeter Ωstar (Metric.ball x r \ K_loc)
          ≤ perimeter Qflat (Metric.ball x r \ K_loc) := hΩstar_min ν_K Qflat hνK_loc hQflat_obs
        _ = ENNReal.ofReal (r ^ (N - 1)) * perimeter Qtilde1 (Metric.ball (0 : Euc N) 1 \ K1) := hsim_flat
        _ ≤ ENNReal.ofReal (r ^ (N - 1)) *
            (ENNReal.ofReal (cCone N (1 / 8) (3 / 4)) * perimeter Q1 (Metric.ball (0 : Euc N) 1 \ K1)) :=
            mul_le_mul_of_nonneg_left hflat22.2.2.2.2.2 zero_le
        _ = ENNReal.ofReal (cCone N (1 / 8) (3 / 4)) *
            (ENNReal.ofReal (r ^ (N - 1)) * perimeter Q1 (Metric.ball (0 : Euc N) 1 \ K1)) := by ring
        _ = ENNReal.ofReal (cCone N (1 / 8) (3 / 4)) * perimeter Q_loc (Metric.ball x r \ K_loc) := by rw [← hsim_Q]
        _ ≤ ENNReal.ofReal (cCone N (1 / 8) (3 / 4)) * hausdorffEuc (N - 1) (E \ K) :=
            mul_le_mul_of_nonneg_left hQ_perUK_le zero_le
    -- Convert toReal and divide by r^(N-1)
    have hEstar_eq : (perimeter Ωstar (Metric.ball x r \ K_loc)).toReal = etaK K x r * r ^ (N - 1) := by
      rw [← hEstar_per, ← heta_loc]
      have h1 := hEstar_min.2
      have hpow : r ^ (1 - (N : ℤ)) = (r ^ (N - 1))⁻¹ := by
        have : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
      rw [hpow] at h1
      calc (hausdorffEuc (N - 1) (((K_loc ∩ Metric.ball x r) ∪ (sptPerimeter Ωstar (Metric.ball x r) \ K_loc)) \ K_loc)).toReal
          = r ^ (N - 1) * ((r ^ (N - 1))⁻¹ * (hausdorffEuc (N - 1) (((K_loc ∩ Metric.ball x r) ∪ (sptPerimeter Ωstar (Metric.ball x r) \ K_loc)) \ K_loc)).toReal) := by
            field_simp [ne_of_gt (pow_pos hr (N - 1))]
        _ = r ^ (N - 1) * etaK K_loc x r := by rw [h1]
        _ = etaK K_loc x r * r ^ (N - 1) := mul_comm _ _
    have hcone_nn : 0 ≤ cCone N (1 / 8) (3 / 4) := by linarith [cCone_ge_one N (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 3 / 4)]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hE_diff_fin)) hper_chain
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcone_nn, hEstar_eq, hη0_eq] at hto
    have hC_ge : cCone N (1 / 8) (3 / 4) ≤ C_flat_N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hη0_nn : 0 ≤ etaK K x₀ r₀ := etaK_nonneg hr₀
    have hstep : etaK K x r ≤ cCone N (1 / 8) (3 / 4) * (r₀ / r) ^ (N - 1) * etaK K x₀ r₀ := by
      have h1 := mul_le_mul_of_nonneg_right hto (inv_nonneg.mpr (pow_nonneg (le_of_lt hr) (N - 1)))
      have hl : etaK K x r * r ^ (N - 1) * (r ^ (N - 1))⁻¹ = etaK K x r := by
        field_simp [ne_of_gt (pow_pos hr (N - 1))]
      have hr' : cCone N (1 / 8) (3 / 4) * (etaK K x₀ r₀ * r₀ ^ (N - 1)) * (r ^ (N - 1))⁻¹ =
          cCone N (1 / 8) (3 / 4) * (r₀ / r) ^ (N - 1) * etaK K x₀ r₀ := by
        rw [div_pow]; field_simp [ne_of_gt (pow_pos hr (N - 1))]
      linarith
    exact le_trans hstep (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hη0_nn)
  · -- Case 2: 0 ≤ ⟪ν_E, ν_K⟫ < 3/4 — orthogonal projection onto (N-1)-disk D of radius r/16!
    push Not at hangle
    let u_perp : Euc N := ν_K - inner ℝ ν_K ν_E • ν_E
    have hu_orth : inner ℝ u_perp ν_E = 0 := by
      dsimp only [u_perp]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one, sub_self]
    have hu_sq : ‖u_perp‖ ^ 2 = 1 - (inner ℝ ν_E ν_K) ^ 2 := by
      dsimp only [u_perp]
      rw [norm_sub_sq_real, hνK_norm, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one,
          real_inner_smul_right, sq_abs, real_inner_comm ν_K ν_E]
      ring
    have hu_ge : (5 / 8 : ℝ) < ‖u_perp‖ := by
      have hsq_gt : (5 / 8 : ℝ) ^ 2 < ‖u_perp‖ ^ 2 := by rw [hu_sq]; nlinarith
      nlinarith [norm_nonneg u_perp]
    have hu_pos : 0 < ‖u_perp‖ := by linarith
    let w : Euc N := ‖u_perp‖⁻¹ • u_perp
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ (ne_of_gt hu_pos)]
    have hw_orth : inner ℝ w ν_E = 0 := by dsimp only [w]; rw [real_inner_smul_left, hu_orth, mul_zero]
    have hw_dot_νK : (5 / 8 : ℝ) < inner ℝ w ν_K := by
      have h1 : inner ℝ u_perp ν_K = ‖u_perp‖ ^ 2 := by
        rw [hu_sq]; dsimp only [u_perp]
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hνK_norm, real_inner_smul_left,
          real_inner_comm ν_E ν_K]; ring
      dsimp only [w]; rw [real_inner_smul_left, h1]
      have heq : ‖u_perp‖⁻¹ * ‖u_perp‖ ^ 2 = ‖u_perp‖ := by field_simp [ne_of_gt hu_pos]
      linarith
    let z₀ : Euc N := x + (3 * r / 4) • w
    let D : Set (Euc N) := hyperplane z₀ ν_E ∩ Metric.ball z₀ (r / 16)
    let proj : Euc N → Euc N := fun y => y - inner ℝ (y - x) ν_E • ν_E
    have hproj_lip : LipschitzWith 1 proj := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hre : proj a - proj b = (a - b) - inner ℝ (a - b) ν_E • ν_E := by
        have hinner : inner ℝ (a - b) ν_E = inner ℝ (a - x) ν_E - inner ℝ (b - x) ν_E := by
          rw [← inner_sub_left]; congr 1; abel
        dsimp only [proj]; rw [hinner, sub_smul]; abel
      rw [hre]
      have hsq : ‖(a - b) - inner ℝ (a - b) ν_E • ν_E‖ ^ 2 = ‖a - b‖ ^ 2 - (inner ℝ (a - b) ν_E) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one, real_inner_smul_right, sq_abs]; ring
      nlinarith [norm_nonneg ((a - b) - inner ℝ (a - b) ν_E • ν_E), norm_nonneg (a - b), sq_nonneg (inner ℝ (a - b) ν_E)]
    -- Every z ∈ D has a point p ∈ (E \ K) ∩ B(x, r) with proj p = z!
    have hD_sub_img : D ⊆ proj '' ((E \ K) ∩ Metric.ball x r) := by
      intro z ⟨hzP, hzB⟩
      have hz_orth : inner ℝ (z - x) ν_E = 0 := by
        have h1 : inner ℝ (z - z₀) ν_E = 0 := hzP
        have h2 : z - x = (z - z₀) + (3 * r / 4) • w := by dsimp only [z₀]; abel
        rw [h2, inner_add_left, h1, real_inner_smul_left, hw_orth, mul_zero, add_zero]
      have hz_lt : ‖z - z₀‖ < r / 16 := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
      have hz_x_lt : ‖z - x‖ < 13 * r / 16 := by
        have hre : z - x = (z - z₀) + (3 * r / 4) • w := by dsimp only [z₀]; abel
        calc ‖z - x‖ ≤ ‖z - z₀‖ + ‖(3 * r / 4) • w‖ := by rw [hre]; exact norm_add_le _ _
          _ < r / 16 + 3 * r / 4 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw_norm, mul_one]; linarith
          _ = 13 * r / 16 := by ring
      -- Segment s ↦ z + s • ν_E for |s| ≤ 3r/16 stays in B(x, r) and joins D^-_E to D^+_E, so hits E!
      have hseg_B : ∀ s : ℝ, |s| ≤ 3 * r / 16 → z + s • ν_E ∈ Metric.ball x r := by
        intro s hs
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : z + s • ν_E - x = (z - x) + s • ν_E := by abel
        have hsq : ‖(z + s • ν_E) - x‖ ^ 2 = ‖z - x‖ ^ 2 + s ^ 2 := by
          rw [hre, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hνE_norm, mul_one,
              real_inner_smul_right, hz_orth, mul_zero, sq_abs]; ring
        have hs2 : s ^ 2 ≤ (3 * r / 16) ^ 2 := by nlinarith [abs_le.mp hs, abs_nonneg s]
        have hzx2 : ‖z - x‖ ^ 2 < (13 * r / 16) ^ 2 := by nlinarith [norm_nonneg (z - x)]
        nlinarith [norm_nonneg ((z + s • ν_E) - x), sq_pos_of_pos hr]
      have hex_s : ∃ s : ℝ, |s| ≤ 3 * r / 16 ∧ z + s • ν_E ∈ E := by
        by_contra hnone; push Not at hnone
        have hp_pos : z + (3 * r / 16) • ν_E ∈ polarCapPos x r (betaK E x r * r) ν_E := by
          refine ⟨hseg_B (3 * r / 16) (by rw [abs_of_pos (by positivity)]), ?_⟩
          have hre : z + (3 * r / 16) • ν_E - x = (z - x) + (3 * r / 16) • ν_E := by abel
          rw [hre, inner_add_left, hz_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
          nlinarith
        have hp_neg : z + (-(3 * r / 16)) • ν_E ∈ polarCapNeg x r (betaK E x r * r) ν_E := by
          refine ⟨hseg_B (-(3 * r / 16)) (by rw [abs_neg, abs_of_pos (by positivity)]), ?_⟩
          have hre : z + (-(3 * r / 16)) • ν_E - x = (z - x) + (-(3 * r / 16)) • ν_E := by abel
          rw [hre, inner_add_left, hz_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
          nlinarith
        apply hsep_E.2.2 _ hp_pos _ hp_neg
        refine ⟨⟨⟨fun u => z + ((1 - 2 * (u : ℝ)) * (3 * r / 16)) • ν_E, by fun_prop⟩,
          by simp, by simp; module⟩, fun u => ?_⟩
        have habs : |(1 - 2 * (u : ℝ)) * (3 * r / 16)| ≤ 3 * r / 16 := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 3 * r / 16 by positivity)]
          have : |1 - 2 * (u : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [u.2.1, u.2.2], by linarith [u.2.1, u.2.2]⟩
          nlinarith
        exact ⟨hseg_B _ habs, hnone _ habs⟩
      obtain ⟨s, hs_le, hpE⟩ := hex_s
      let p := z + s • ν_E
      have hpB : p ∈ Metric.ball x r := hseg_B s hs_le
      -- Bound |s| = |⟪p - x, ν_E⟫| ≤ betaK E x r * r ≤ r / 8
      have hs_18 : |s| ≤ r / 8 := by
        have hdot : inner ℝ (p - x) ν_E = s := by
          have hre : p - x = (z - x) + s • ν_E := by dsimp only [p]; abel
          rw [hre, inner_add_left, hz_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
        have heq := hsep_E.1.2; unfold betaKDir at heq
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x) ν_E|) '' (E ∩ Metric.ball x r)) := by
          refine ⟨r, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          calc |inner ℝ (y - x) ν_E| ≤ ‖y - x‖ * ‖ν_E‖ := abs_real_inner_le_norm _ _
            _ ≤ r := by rw [hνE_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        have hsup : sSup ((fun y : Euc N => |inner ℝ (y - x) ν_E|) '' (E ∩ Metric.ball x r)) = betaK E x r * r := by
          rw [← heq]; field_simp [ne_of_gt hr]
        have hle := le_csSup hbdd ⟨p, ⟨hpE, hpB⟩, rfl⟩
        dsimp only at hle; rw [hdot] at hle; nlinarith
      -- Show p ∉ K because ⟪p - x, ν_K⟫ > r / 8 ≥ betaK K x r * r!
      have hp_notK : p ∉ K := by
        intro hpK
        have hdot_K : inner ℝ (p - x) ν_K > r / 8 := by
          have hre : p - x = (z - z₀) + (3 * r / 4) • w + s • ν_E := by dsimp only [p, z₀]; abel
          rw [hre, inner_add_left, inner_add_left, real_inner_smul_left (r := 3 * r / 4),
              real_inner_smul_left (r := s)]
          have hcs1 : |inner ℝ (z - z₀) ν_K| < r / 16 := by
            calc |inner ℝ (z - z₀) ν_K| ≤ ‖z - z₀‖ * ‖ν_K‖ := abs_real_inner_le_norm _ _
              _ < r / 16 := by rw [hνK_norm, mul_one]; exact hz_lt
          have hcs2 : |s * inner ℝ ν_E ν_K| ≤ 3 * r / 32 := by
            rw [abs_mul, abs_of_nonneg hdot_nn]; nlinarith
          nlinarith [(abs_lt.mp hcs1).1, (abs_le.mp hcs2).1]
        have heq := hν_K.2; unfold betaKDir at heq
        have hbdd : BddAbove ((fun y : Euc N => |inner ℝ (y - x) ν_K|) '' (K ∩ Metric.ball x r)) := by
          refine ⟨r, ?_⟩; rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
          calc |inner ℝ (y - x) ν_K| ≤ ‖y - x‖ * ‖ν_K‖ := abs_real_inner_le_norm _ _
            _ ≤ r := by rw [hνK_norm, mul_one]; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        have hsup : sSup ((fun y : Euc N => |inner ℝ (y - x) ν_K|) '' (K ∩ Metric.ball x r)) = betaK K x r * r := by
          rw [← heq]; field_simp [ne_of_gt hr]
        have hle := le_csSup hbdd ⟨p, ⟨hpK, hpB⟩, rfl⟩
        dsimp only at hle; nlinarith [le_abs_self (inner ℝ (p - x) ν_K)]
      refine ⟨p, ⟨⟨hpE, hp_notK⟩, hpB⟩, ?_⟩
      dsimp only [proj, p]
      have hre : z + s • ν_E - x = (z - x) + s • ν_E := by abel
      rw [hre, inner_add_left, hz_orth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hνE_norm, one_pow, mul_one]
      abel
    -- Hausdorff measure of D = unitBallVol (N - 1) * (r / 16)^(N - 1) ≤ H^{N-1}(E \ K)
    have hD_le : hausdorffEuc (N - 1) D ≤ hausdorffEuc (N - 1) (E \ K) := by
      have hN1 : N - 1 ≠ 0 := by omega
      have h1 : hausdorffEuc (N - 1) D ≤ hausdorffEuc (N - 1) (proj '' ((E \ K) ∩ Metric.ball x r)) :=
        measure_mono hD_sub_img
      have h2 : hausdorffEuc (N - 1) (proj '' ((E \ K) ∩ Metric.ball x r)) ≤
          hausdorffEuc (N - 1) ((E \ K) ∩ Metric.ball x r) := by
        unfold hausdorffEuc; simp only [hN1, ↓reduceIte, smul_apply, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hlip := hproj_lip.hausdorffMeasure_image_le (d := ((N - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
          ((E \ K) ∩ Metric.ball x r)
        simpa using hlip
      exact le_trans h1 (le_trans h2 (measure_mono inter_subset_left))
    have hD_val : hausdorffEuc (N - 1) D = ENNReal.ofReal (unitBallVol (N - 1) * (r / 16) ^ (N - 1)) :=
      (ext.afp00_hausdorff_disk_sphere z₀ ν_E (r / 16) (by positivity) hsep_E.1.1).1
    rw [hD_val] at hD_le
    have hto := ENNReal.toReal_mono (ne_of_lt hE_diff_fin) hD_le
    have hvol_nn : 0 ≤ unitBallVol (N - 1) := by
      have hN1 : N - 1 ≠ 0 := by omega
      unfold unitBallVol; simp only [hN1, ↓reduceIte]; exact ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal (mul_nonneg hvol_nn (pow_nonneg (by positivity) _)), hη0_eq] at hto
    have hη_le_vol : etaK K x r ≤ unitBallVol (N - 1) := by rwa [heta_loc] at hη_ub
    have hvol_le : unitBallVol (N - 1) ≤ (16 : ℝ) ^ (N - 1) * (r₀ / r) ^ (N - 1) * etaK K x₀ r₀ := by
      have hpow_pos : 0 < (r / 16) ^ (N - 1) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hto (inv_nonneg.mpr (le_of_lt hpow_pos))
      have hl : unitBallVol (N - 1) * (r / 16) ^ (N - 1) * ((r / 16) ^ (N - 1))⁻¹ = unitBallVol (N - 1) := by
        field_simp [ne_of_gt hpow_pos]
      have hr' : etaK K x₀ r₀ * r₀ ^ (N - 1) * ((r / 16) ^ (N - 1))⁻¹ =
          (16 : ℝ) ^ (N - 1) * (r₀ / r) ^ (N - 1) * etaK K x₀ r₀ := by
        rw [div_pow, div_pow]; field_simp [ne_of_gt (pow_pos hr (N - 1))]
      linarith
    have hC_ge : (16 : ℝ) ^ (N - 1) ≤ C_flat_N := le_max_right _ _
    have hη0_nn : 0 ≤ etaK K x₀ r₀ := etaK_nonneg hr₀
    calc etaK K x r ≤ unitBallVol (N - 1) := hη_le_vol
      _ ≤ (16 : ℝ) ^ (N - 1) * (r₀ / r) ^ (N - 1) * etaK K x₀ r₀ := hvol_le
      _ ≤ C_flat_N * (r₀ / r) ^ (N - 1) * etaK K x₀ r₀ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hη0_nn

end Griffith325
end