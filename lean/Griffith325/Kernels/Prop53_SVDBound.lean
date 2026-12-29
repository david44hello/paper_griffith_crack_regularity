module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Griffith325

/-!
# Proposition 5.3, Step 3: Explicit SVD Screw-Motion Hyperplane Lower Bound

For every `N ≥ 2` and every affine rigid motion `a(x) = A x + b` on `ℝ^N` (`Aᵀ = -A`) normalized
by `1 ≤ √ω_N * (|A| + |b|)` (which holds whenever `‖a‖_{L^2(B_1)} = 1`):
writing `A₀ : ℝ^{N-1} → ℝ^N` for the restriction of `A` to `ℝ^{N-1} × {0}` (so `a(y, 0) = A₀ y + b`):
1. Skew-symmetry gives `|A|^2 ≤ 2 |A₀|^2`.
2. **Case 1 (`|A| ≤ 1 / (4 √ω_N)`):** For every `y ∈ B^{N-1}(0, 1/2)`, `‖a(y, 0)‖ ≥ 1 / (2 √ω_N)`.
3. **Case 2 (`|A| > 1 / (4 √ω_N)`):** There exist unit vectors `e ∈ S^{N-2}`, `u ∈ S^{N-1}` and
   `σ₁ > 1 / (4 √(2 (N - 1) ω_N))` such that for every `y ∈ ℝ^{N-1}`,
   `‖a(y, 0)‖ ≥ σ₁ * |⟨y, e⟩ + ⟨b, u⟩ / σ₁|`,
   which equals `σ₁ * dist(y, H_a)` for the hyperplane `H_a = { y ∈ ℝ^{N-1} | ⟨y, e⟩ + ⟨b, u⟩ / σ₁ = 0 }`.
-/

/-- Canonical embedding `y ↦ (y, 0)` of `ℝ^{N-1}` into `ℝ^N` (for `N ≥ 2`). -/
def embedHoriz {N : ℕ} (_hN : 2 ≤ N) (y : Euc (N - 1)) : Euc N :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
    if h : i.val < N - 1 then y ⟨i.val, h⟩ else 0

@[simp] theorem embedHoriz_apply {N : ℕ} (hN : 2 ≤ N) (y : Euc (N - 1)) (i : Fin N) :
    embedHoriz hN y i = if h : i.val < N - 1 then y ⟨i.val, h⟩ else 0 := rfl

@[simp] theorem matMulEuc_apply {N : ℕ} (A : Mat N) (x : Euc N) (i : Fin N) :
    matMulEuc A x i = ∑ j : Fin N, A i j * x j := rfl

/-- Squared Frobenius norm of the `N × (N-1)` horizontal restriction `A₀` of `A`. -/
def frobNormSqHoriz {N : ℕ} (hN : 2 ≤ N) (A : Mat N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin (N - 1), (A i ⟨j.val, by omega⟩) ^ 2

/-- For a skew-symmetric matrix `Aᵀ = -A`, `|A|^2 ≤ 2 |A₀|^2`
because `|A|^2 = |A'|^2 + 2 |v|^2 ≤ 2(|A'|^2 + |v|^2) = 2 |A₀|^2`. -/
theorem skew_frobNormSq_le_two_horiz {N : ℕ} (hN : 2 ≤ N) (A : Mat N) (hskew : Aᵀ = -A) :
    frobNormSq A ≤ 2 * frobNormSqHoriz hN A := by
  have hdiag : A ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ = 0 := by
    have h := congr_fun (congr_fun hskew ⟨N - 1, by omega⟩) ⟨N - 1, by omega⟩
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hsym : ∀ i j : Fin N, A j i = -A i j := fun i j => by
    have h := congr_fun (congr_fun hskew i) j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  -- ∑_i A_{i,N-1}^2 = ∑_{j < N-1} A_{N-1,j}^2 ≤ frobNormSqHoriz A!
  have hlast_col : ∑ i : Fin N, (A i ⟨N - 1, by omega⟩) ^ 2 =
      ∑ j : Fin (N - 1), (A ⟨N - 1, by omega⟩ ⟨j.val, by omega⟩) ^ 2 := by
    let last : Fin N := ⟨N - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), hdiag, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_bij (fun i hi => (⟨i.val, by
      have hne : i ≠ last := (Finset.mem_erase.mp hi).1
      have : i.val ≠ N - 1 := fun h => hne (Fin.ext h)
      omega⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin (N - 1) => x.val) heq)
    · intro j _
      refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
      have := congrArg Fin.val h
      dsimp [last] at this; omega
    · intro i _
      have := hsym last i
      dsimp only
      have hi_eq : (⟨i.val, by omega⟩ : Fin N) = i := Fin.ext rfl
      rw [hi_eq, this]; ring
  have hlast_le : ∑ i : Fin N, (A i ⟨N - 1, by omega⟩) ^ 2 ≤ frobNormSqHoriz hN A := by
    rw [hlast_col]
    exact Finset.single_le_sum
      (f := fun i : Fin N => ∑ j : Fin (N - 1), (A i ⟨j.val, by omega⟩) ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))
  have hsplit : frobNormSq A = frobNormSqHoriz hN A + ∑ i : Fin N, (A i ⟨N - 1, by omega⟩) ^ 2 := by
    simp only [frobNormSq, frobInner, frobNormSqHoriz, ← sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let last : Fin N := ⟨N - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
    congr 1
    refine Finset.sum_bij (fun j hj => (⟨j.val, by
      have hne : j ≠ last := (Finset.mem_erase.mp hj).1
      have : j.val ≠ N - 1 := fun h => hne (Fin.ext h)
      omega⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (fun x : Fin (N - 1) => x.val) heq)
    · intro j _
      refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
      have := congrArg Fin.val h; dsimp [last] at this; omega
    · intro j _
      have hj_eq : (⟨j.val, by omega⟩ : Fin N) = j := Fin.ext rfl
      rw [hj_eq]
  linarith

/-- **Proposition 5.3, Step 3 (`prop_5_3_svd_hyperplane_bound`)**:
Explicit SVD screw-motion hyperplane lower bound for normalized affine rigid motions `a(x) = A x + b`
(`Aᵀ = -A`) in all dimensions `N ≥ 2`. -/
theorem prop_5_3_svd_hyperplane_bound {N : ℕ} (hN : 2 ≤ N)
    (a : AffineMapN N) (hskew : a.IsRigid)
    (ω_N : ℝ) (hω : 0 < ω_N)
    (hnorm : 1 ≤ Real.sqrt ω_N * (frobNorm a.A + ‖a.b‖)) :
    (frobNorm a.A ≤ 1 / (4 * Real.sqrt ω_N) ∧
      ∀ y : Euc (N - 1), ‖y‖ ≤ 1 / 2 →
        1 / (2 * Real.sqrt ω_N) ≤ ‖a.eval (embedHoriz hN y)‖) ∨
    (1 / (4 * Real.sqrt ω_N) < frobNorm a.A ∧
      ∃ (e : Euc (N - 1)) (u : Euc N) (σ₁ : ℝ),
        ‖e‖ = 1 ∧ ‖u‖ = 1 ∧
        1 / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * ω_N)) < σ₁ ∧
        ∀ y : Euc (N - 1),
          σ₁ * |inner ℝ y e + inner ℝ a.b u / σ₁| ≤ ‖a.eval (embedHoriz hN y)‖) := by
  have hsqω_pos : 0 < Real.sqrt ω_N := Real.sqrt_pos.mpr hω
  by_cases hA : frobNorm a.A ≤ 1 / (4 * Real.sqrt ω_N)
  · left
    refine ⟨hA, fun y hy => ?_⟩
    -- ‖a(y, 0)‖ = ‖A(y, 0) + b‖ ≥ ‖b‖ - ‖A(y, 0)‖ ≥ ‖b‖ - |A| * ‖y‖
    have hb_ge : 3 / (4 * Real.sqrt ω_N) ≤ ‖a.b‖ := by
      have h1 : 1 / Real.sqrt ω_N ≤ frobNorm a.A + ‖a.b‖ := by
        rw [div_le_iff₀ hsqω_pos]; linarith
      have h2 : 1 / Real.sqrt ω_N - 1 / (4 * Real.sqrt ω_N) = 3 / (4 * Real.sqrt ω_N) := by
        field_simp [ne_of_gt hsqω_pos]; ring
      linarith
    have hAy_le : ‖matMulEuc a.A (embedHoriz hN y)‖ ≤ frobNorm a.A * ‖y‖ := by
      -- Cauchy-Schwarz per row: ‖A x‖^2 = ∑_i (∑_j A_{ij} x_j)^2 ≤ ∑_i (∑_j A_{ij}^2) ‖x‖^2 = |A|^2 ‖x‖^2
      have hnorm_emb : ‖embedHoriz hN y‖ = ‖y‖ := by
        have hsq : ‖embedHoriz hN y‖ ^ 2 = ‖y‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, embedHoriz_apply, Real.norm_eq_abs, sq_abs]
          let last : Fin N := ⟨N - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have hlast0 : (if h : last.val < N - 1 then y ⟨last.val, h⟩ else 0) ^ 2 = 0 := by
            simp [last]
          rw [hlast0, zero_add]
          refine Finset.sum_bij (fun i hi => (⟨i.val, by
            have hne : i ≠ last := (Finset.mem_erase.mp hi).1
            have : i.val ≠ N - 1 := fun h => hne (Fin.ext h)
            omega⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (fun x : Fin (N - 1) => x.val) heq)
          · intro j _
            refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
            have := congrArg Fin.val h; dsimp [last] at this; omega
          · intro i hi
            have hne : i ≠ last := (Finset.mem_erase.mp hi).1
            have hi_lt : i.val < N - 1 := by
              have : i.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
            simp [hi_lt]
        nlinarith [norm_nonneg (embedHoriz hN y), norm_nonneg y]
      have hsq_le : ‖matMulEuc a.A (embedHoriz hN y)‖ ^ 2 ≤ (frobNorm a.A * ‖embedHoriz hN y‖) ^ 2 := by
        rw [mul_pow, frobNorm, Real.sq_sqrt (by
          simp only [frobNormSq, frobInner]
          exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)]
        simp only [EuclideanSpace.norm_sq_eq, matMulEuc_apply, Real.norm_eq_abs, sq_abs,
          frobNormSq, frobInner]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin N => a.A i j)
          (fun j : Fin N => embedHoriz hN y j)
        simpa only [← sq] using hcs
      rw [hnorm_emb] at hsq_le
      have hnn : 0 ≤ frobNorm a.A * ‖y‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y)
      nlinarith [norm_nonneg (matMulEuc a.A (embedHoriz hN y))]
    have htri : ‖a.b‖ - ‖matMulEuc a.A (embedHoriz hN y)‖ ≤ ‖a.eval (embedHoriz hN y)‖ := by
      have h := norm_sub_norm_le a.b (-matMulEuc a.A (embedHoriz hN y))
      simp only [sub_neg_eq_add, norm_neg] at h
      simpa only [AffineMapN.eval, add_comm] using h
    have hAy_bound : ‖matMulEuc a.A (embedHoriz hN y)‖ ≤ 1 / (8 * Real.sqrt ω_N) := by
      calc ‖matMulEuc a.A (embedHoriz hN y)‖
          ≤ frobNorm a.A * ‖y‖ := hAy_le
        _ ≤ (1 / (4 * Real.sqrt ω_N)) * (1 / 2) :=
            mul_le_mul hA hy (norm_nonneg y) (by positivity)
        _ = 1 / (8 * Real.sqrt ω_N) := by ring
    have hgap : 3 / (4 * Real.sqrt ω_N) - 1 / (8 * Real.sqrt ω_N) = 5 / (8 * Real.sqrt ω_N) := by
      field_simp [ne_of_gt hsqω_pos]; ring
    have h58 : 1 / (2 * Real.sqrt ω_N) ≤ 5 / (8 * Real.sqrt ω_N) := by
      have : (1 / 2 : ℝ) ≤ 5 / 8 := by norm_num
      have := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (le_of_lt hsqω_pos))
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    linarith
  · right
    push Not at hA
    refine ⟨hA, ?_⟩
    -- Define the linear map L : ℝ^{N-1} → ℝ^N by L(y) = A (embedHoriz y)
    let L : Euc (N - 1) →ₗ[ℝ] Euc N :=
      { toFun := fun y => matMulEuc a.A (embedHoriz hN y)
        map_add' := fun y₁ y₂ => by
          ext i
          simp only [matMulEuc_apply, embedHoriz_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        map_smul' := fun r y => by
          ext i
          simp only [matMulEuc_apply, embedHoriz_apply, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring }
    -- Maximize ‖L v‖^2 on the compact nonempty unit sphere S^{N-2}
    have hS_compact : IsCompact (Metric.sphere (0 : Euc (N - 1)) 1) := isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : Euc (N - 1)) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
      simp
    have hcont : Continuous (fun v : Euc (N - 1) => ‖L v‖ ^ 2) :=
      (L.continuous_of_finiteDimensional.norm).pow 2
    obtain ⟨e, he_mem, he_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
    have he_norm : ‖e‖ = 1 := by simpa [Metric.mem_sphere] using he_mem
    set σ₁ := ‖L e‖
    -- Lower bound σ₁^2 ≥ frobNormSqHoriz A / (N - 1) ≥ frobNormSq A / (2 * (N - 1))
    have hbasis_sum : ∑ j : Fin (N - 1), ‖L (EuclideanSpace.single j 1)‖ ^ 2 = frobNormSqHoriz hN a.A := by
      simp only [frobNormSqHoriz]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [EuclideanSpace.norm_sq_eq, L, LinearMap.coe_mk, AddHom.coe_mk, matMulEuc_apply,
        embedHoriz_apply, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp [j.isLt]
      · intro k _ hkne
        split_ifs with hk
        · have hne' : (⟨k.val, hk⟩ : Fin (N - 1)) ≠ j :=
            fun h => hkne (Fin.ext (congrArg (fun x : Fin (N - 1) => x.val) h))
          have hzero : EuclideanSpace.single j (1 : ℝ) ⟨k.val, hk⟩ = 0 := by
            simp [EuclideanSpace.single, hne']
          rw [hzero, mul_zero]
        · ring
      · intro h; exact absurd (Finset.mem_univ _) h
    have hσ₁_sq_ge : frobNormSqHoriz hN a.A / ((N - 1 : ℕ) : ℝ) ≤ σ₁ ^ 2 := by
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
      rw [div_le_iff₀ hNm1_pos, ← hbasis_sum]
      calc ∑ j : Fin (N - 1), ‖L (EuclideanSpace.single j 1)‖ ^ 2
          ≤ ∑ _j : Fin (N - 1), σ₁ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => he_max ?_
            simp
        _ = ((N - 1 : ℕ) : ℝ) * σ₁ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = σ₁ ^ 2 * ((N - 1 : ℕ) : ℝ) := mul_comm _ _
    have hA_sq_gt : 1 / (16 * ω_N) < frobNormSq a.A := by
      have h1 : (1 / (4 * Real.sqrt ω_N)) ^ 2 < (frobNorm a.A) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (lt_trans (by positivity) hA)]; exact hA)
      rw [frobNorm, Real.sq_sqrt (by
        simp only [frobNormSq, frobInner]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)] at h1
      have h2 : (1 / (4 * Real.sqrt ω_N)) ^ 2 = 1 / (16 * ω_N) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hω)]; norm_num
      linarith
    have hskew_bound := skew_frobNormSq_le_two_horiz hN a.A hskew
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    have hσ₁_gt : 1 / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * ω_N)) < σ₁ := by
      have hsq_lt : (1 / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * ω_N))) ^ 2 < σ₁ ^ 2 := by
        have hlhs : (1 / (4 * Real.sqrt (2 * ((N - 1 : ℕ) : ℝ) * ω_N))) ^ 2 =
            1 / (16 * (2 * ((N - 1 : ℕ) : ℝ) * ω_N)) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        rw [hlhs]
        have hstep1 : 1 / (16 * (2 * ((N - 1 : ℕ) : ℝ) * ω_N)) <
            frobNormSq a.A / (2 * ((N - 1 : ℕ) : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have h1 : 1 < 16 * ω_N * frobNormSq a.A := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * ω_N)).mp hA_sq_gt
            linarith
          nlinarith
        have hstep2 : frobNormSq a.A / (2 * ((N - 1 : ℕ) : ℝ)) ≤
            frobNormSqHoriz hN a.A / ((N - 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hNm1_pos]; nlinarith [hskew_bound, hNm1_pos]
        linarith
      nlinarith [norm_nonneg (L e), Real.sqrt_nonneg (2 * ((N - 1 : ℕ) : ℝ) * ω_N)]
    have hσ₁_pos : 0 < σ₁ := lt_trans (by positivity) hσ₁_gt
    -- Set u = σ₁⁻¹ • L e ∈ S^{N-1}
    let u : Euc N := σ₁⁻¹ • L e
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ₁_pos]
      exact inv_mul_cancel₀ (ne_of_gt hσ₁_pos)
    -- First-order optimality of e on S^{N-2}: for every v ⊥ e, ⟨L e, L v⟩ = 0
    have horth : ∀ v : Euc (N - 1), inner ℝ v e = 0 → inner ℝ (L e) (L v) = 0 := by
      intro v hv
      -- For every t : ℝ, ‖L (e + t • v)‖^2 ≤ σ₁^2 * ‖e + t • v‖^2 = σ₁^2 * (1 + t^2 ‖v‖^2)
      have hquad : ∀ t : ℝ, 2 * t * inner ℝ (L e) (L v) + t ^ 2 * ‖L v‖ ^ 2 ≤
          σ₁ ^ 2 * (t ^ 2 * ‖v‖ ^ 2) := by
        intro t
        have hnorm_ev_sq : ‖e + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
          have hv' : inner ℝ e v = 0 := by rw [real_inner_comm]; exact hv
          rw [norm_add_sq_real, he_norm, norm_smul, Real.norm_eq_abs, inner_smul_right, hv']
          ring_nf
          rw [sq_abs]
        have hnorm_ev_pos : 0 < ‖e + t • v‖ := by
          have : 0 < ‖e + t • v‖ ^ 2 := by rw [hnorm_ev_sq]; positivity
          nlinarith [norm_nonneg (e + t • v)]
        let w : Euc (N - 1) := ‖e + t • v‖⁻¹ • (e + t • v)
        have hw_mem : w ∈ Metric.sphere (0 : Euc (N - 1)) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, w, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hnorm_ev_pos]
          exact inv_mul_cancel₀ (ne_of_gt hnorm_ev_pos)
        have hmax : ‖L w‖ ^ 2 ≤ σ₁ ^ 2 := he_max hw_mem
        have hLw : ‖L w‖ ^ 2 = ‖L (e + t • v)‖ ^ 2 / ‖e + t • v‖ ^ 2 := by
          simp only [w, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_ev_pos,
            mul_pow, inv_pow, div_eq_inv_mul]
        rw [hLw, div_le_iff₀ (by positivity)] at hmax
        have hexp : ‖L (e + t • v)‖ ^ 2 =
            σ₁ ^ 2 + 2 * t * inner ℝ (L e) (L v) + t ^ 2 * ‖L v‖ ^ 2 := by
          rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
          have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
          dsimp only [σ₁]
          nlinarith [hsq]
        rw [hexp, hnorm_ev_sq] at hmax
        linarith
      -- A quadratic 2 * c * t + C * t^2 ≤ 0 for all t forces c = 0
      set c := inner ℝ (L e) (L v)
      set C := ‖L v‖ ^ 2 - σ₁ ^ 2 * ‖v‖ ^ 2
      have hq : ∀ t : ℝ, 2 * c * t + C * t ^ 2 ≤ 0 := fun t => by linarith [hquad t]
      by_contra hne
      have habs_pos : 0 < |c| := abs_pos.mpr hne
      let t₀ := c / (|C| + 1)
      have h1 := hq t₀
      have hC_le : C ≤ |C| := le_abs_self C
      have hpos_den : 0 < |C| + 1 := by positivity
      have hcalc : 2 * c * t₀ + C * t₀ ^ 2 = c ^ 2 * (2 * |C| + 2 + C) / (|C| + 1) ^ 2 := by
        simp only [t₀]; field_simp [ne_of_gt hpos_den]
      have hnum_pos : 0 < c ^ 2 * (2 * |C| + 2 + C) := by
        have : 0 < 2 * |C| + 2 + C := by linarith [neg_abs_le C]
        exact mul_pos (sq_pos_of_ne_zero hne) this
      have : 0 < 2 * c * t₀ + C * t₀ ^ 2 := by rw [hcalc]; exact div_pos hnum_pos (by positivity)
      linarith
    -- Deduce ⟨L y, u⟩ = σ₁ * ⟨y, e⟩ for ALL y ∈ ℝ^{N-1}!
    have hproj : ∀ y : Euc (N - 1), inner ℝ (L y) u = σ₁ * inner ℝ y e := by
      intro y
      let v := y - (inner ℝ y e) • e
      have hv : inner ℝ v e = 0 := by
        simp only [v, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
          conj_trivial]
        ring
      have hy_decomp : y = (inner ℝ y e) • e + v := by simp [v]
      have hLv : inner ℝ (L v) (L e) = 0 := by rw [real_inner_comm]; exact horth v hv
      calc inner ℝ (L y) u
          = inner ℝ (L ((inner ℝ y e) • e + v)) (σ₁⁻¹ • L e) := by rw [← hy_decomp]
        _ = σ₁⁻¹ * ((inner ℝ y e) * inner ℝ (L e) (L e) + inner ℝ (L v) (L e)) := by
            rw [map_add, map_smul, inner_smul_right, inner_add_left, inner_smul_left]
            simp
        _ = σ₁⁻¹ * ((inner ℝ y e) * σ₁ ^ 2 + 0) := by
            rw [real_inner_self_eq_norm_sq, hLv]
        _ = σ₁ * inner ℝ y e := by field_simp [ne_of_gt hσ₁_pos]; ring
    refine ⟨e, u, σ₁, he_norm, hu_norm, hσ₁_gt, fun y => ?_⟩
    have hcs : |inner ℝ (a.eval (embedHoriz hN y)) u| ≤ ‖a.eval (embedHoriz hN y)‖ := by
      calc |inner ℝ (a.eval (embedHoriz hN y)) u|
          ≤ ‖a.eval (embedHoriz hN y)‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖a.eval (embedHoriz hN y)‖ := by rw [hu_norm, mul_one]
    have heq : inner ℝ (a.eval (embedHoriz hN y)) u =
        σ₁ * (inner ℝ y e + inner ℝ a.b u / σ₁) := by
      have h1 : a.eval (embedHoriz hN y) = L y + a.b := rfl
      rw [h1, inner_add_left, hproj y]
      field_simp [ne_of_gt hσ₁_pos]
    rw [heq, abs_mul, abs_of_pos hσ₁_pos] at hcs
    exact hcs

end Griffith325
end
