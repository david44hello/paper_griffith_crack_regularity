module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal Matrix

noncomputable section

namespace Griffith325

/-!
# Non-Vacuous Compiled Witnesses

Explicit Mathlib-compiled witnesses demonstrating that the core definitions of `Griffith325.Defs`
are non-vacuous and faithfully capture Euclidean linear elasticity and `C^{1,γ}` graphs:
1. `isotropicElasticity`: canonical isotropic elasticity tensor `ℂ(ξ) = ξ_sym` (`c₀ = C₀ = 1`);
2. `hasWeakDerivOn_zero` & `inW12Loc_zero`: zero displacement on any open set `U`;
3. `admissiblePair_flat_zero`: zero displacement with a flat hyperplane crack `{x_N = 0}`;
4. `isC1AlphaGraph_flat_hyperplane` & `isC1AlphaGraph_flat_2d`: explicit `C^{1,γ}` graph witness
   in all dimensions `N ≥ 2` and specifically in 2D (`N = 2`);
5. `isEmbeddedC1AlphaHypersurface_flat_hyperplane`: embedded `C^{1,γ}` hypersurface witness.
-/

/-- Canonical isotropic elasticity tensor `ℂ(ξ) = symPart ξ = (1/2)(ξ + ξᵀ)` with `c₀ = C₀ = 1`. -/
def isotropicElasticity (N : ℕ) : ElasticityTensor N where
  toLinearMap :=
    { toFun := symPart
      map_add' := fun A B => by
        ext i j
        simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.transpose_add, smul_eq_mul]
        ring
      map_smul' := fun r A => by
        ext i j
        simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.transpose_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  c₀ := 1
  C₀ := 1
  hc₀ := zero_lt_one
  hC₀ := le_refl 1
  sym_out := fun ξ => by
    ext i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, symPart, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  minor_sym := fun ξ => by
    ext i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, symPart, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  major_sym := fun ξ η => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, frobInner, symPart, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hsplit1 : (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * η i j) =
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ξ i j * η i j) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ξ j i * η i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsplit2 : (∑ i : Fin N, ∑ j : Fin N, ξ i j * ((1 / 2 : ℝ) * (η i j + η j i))) =
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ξ i j * η i j) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, ξ i j * η j i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hswap : (∑ i : Fin N, ∑ j : Fin N, ξ j i * η i j) =
        ∑ i : Fin N, ∑ j : Fin N, ξ i j * η j i := by
      rw [Finset.sum_comm]
    rw [hsplit1, hsplit2, hswap]
  coercive := fun ξ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, frobNormSq, frobInner, symPart,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hswap : (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ j i) =
        ∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have havg : 2 * (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j) =
        2 * (∑ i : Fin N, ∑ j : Fin N,
          (1 / 2 : ℝ) * (ξ i j + ξ j i) * ((1 / 2 : ℝ) * (ξ i j + ξ j i))) := by
      have h1 : 2 * (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j) =
          (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j) +
          (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ j i) := by
        rw [hswap]; ring
      rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  bounded := fun ξ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, frobNormSq, frobInner, symPart,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hswap : (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ j i) =
        ∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have havg : 2 * (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j) =
        2 * (∑ i : Fin N, ∑ j : Fin N,
          (1 / 2 : ℝ) * (ξ i j + ξ j i) * ((1 / 2 : ℝ) * (ξ i j + ξ j i))) := by
      have h1 : 2 * (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j) =
          (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ i j) +
          (∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * (ξ i j + ξ j i) * ξ j i) := by
        rw [hswap]; ring
      rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith

/-- Non-vacuity witness for `HasWeakDerivOn`: the zero displacement has weak gradient `0`. -/
theorem hasWeakDerivOn_zero {N : ℕ} (U : Set (Euc N)) :
    HasWeakDerivOn (0 : Euc N → Euc N) (0 : Euc N → Mat N) U := by
  refine ⟨locallyIntegrableOn_const 0, fun i j => locallyIntegrableOn_const 0,
    fun φ _ i j => ?_⟩
  simp

/-- Non-vacuity witness for `InW12Loc`: the zero displacement belongs to `W^{1,2}_{loc}(U)`. -/
theorem inW12Loc_zero {N : ℕ} (U : Set (Euc N)) :
    InW12Loc (0 : Euc N → Euc N) U := by
  refine ⟨0, hasWeakDerivOn_zero U, fun K hK _ => ?_⟩
  constructor
  · simp [IntegrableOn]
  · have : (fun x : Euc N => frobNormSq ((0 : Euc N → Mat N) x)) = 0 := by
      ext _; simp [frobNormSq, frobInner]
    rw [this]
    exact integrableOn_zero

/-- Flat horizontal hyperplane `H₀ = { x ∈ ℝ^N | x_N = 0 }`. -/
def flatHyperplane {N : ℕ} (hN : 2 ≤ N) : Set (Euc N) :=
  { x : Euc N | lastCoord hN x = 0 }

/-- Witness: `(0, H₀ ∩ B_1)` is an `AdmissiblePair` in `B_1`. -/
def admissiblePair_flat_zero {N : ℕ} (hN : 2 ≤ N) :
    AdmissiblePair (Metric.ball (0 : Euc N) 1) where
  u := 0
  K := flatHyperplane hN ∩ Metric.ball (0 : Euc N) 1
  hK_closed := by
    refine ⟨inter_subset_right, flatHyperplane hN, ?_, rfl⟩
    have hcont : Continuous (fun x : Euc N => lastCoord hN x) :=
      (EuclideanSpace.proj (⟨N - 1, by omega⟩ : Fin N)).continuous
    exact isClosed_eq hcont continuous_const
  hu_w12 := inW12Loc_zero _

/-- Non-vacuity witness for `IsC1AlphaGraph` in every dimension `N ≥ 2`:
the flat hyperplane `{ x_N = 0 }` is a `C^{1,γ}` graph on every ball `B(x₀, r)` centered at `x₀ ∈ H₀`. -/
theorem isC1AlphaGraph_flat_hyperplane {N : ℕ} (hN : 2 ≤ N) (x₀ : Euc N)
    (hx₀ : lastCoord hN x₀ = 0) (r : ℝ) (γ : ℝ≥0) :
    IsC1AlphaGraph hN (flatHyperplane hN) x₀ r γ := by
  refine ⟨LinearIsometryEquiv.refl ℝ (Euc N), fun _ => 0, 0, contDiff_const, ?_, rfl, ?_⟩
  · intro x _ y _
    simp
  · ext x
    simp only [mem_inter_iff, Set.mem_ofPred_eq, flatHyperplane, lastCoord]
    change (x ⟨N - 1, by omega⟩ = 0 ∧ x ∈ Metric.ball x₀ r) ↔
      (x ∈ Metric.ball x₀ r ∧ (x - x₀) ⟨N - 1, by omega⟩ = 0)
    have hsub_eq : (x - x₀) ⟨N - 1, by omega⟩ = x ⟨N - 1, by omega⟩ - x₀ ⟨N - 1, by omega⟩ := rfl
    have hx₀' : x₀ ⟨N - 1, by omega⟩ = 0 := hx₀
    rw [hsub_eq, hx₀', sub_zero]
    exact and_comm

/-- Explicit 2D flat-graph witness (`N = 2`, `K = { x₂ = 0 }`, `x₀ = 0`, `r = 1`). -/
theorem isC1AlphaGraph_flat_2d (γ : ℝ≥0) :
    IsC1AlphaGraph (by omega : 2 ≤ 2) (flatHyperplane (by omega : 2 ≤ 2)) (0 : Euc 2) 1 γ :=
  isC1AlphaGraph_flat_hyperplane (by omega) 0 (by simp [lastCoord]) 1 γ

/-- Non-vacuity witness for `IsEmbeddedC1AlphaHypersurface`:
the flat hyperplane `{ x_N = 0 }` is an embedded `C^{1,γ}` hypersurface in every open set `U`. -/
theorem isEmbeddedC1AlphaHypersurface_flat_hyperplane {N : ℕ} (hN : 2 ≤ N)
    (U : Set (Euc N)) (hU : IsOpen U) (γ : ℝ≥0) :
    IsEmbeddedC1AlphaHypersurface hN (flatHyperplane hN) U γ := by
  intro x ⟨hxH, hxU⟩
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  exact ⟨ρ, hρ_pos, hball, isC1AlphaGraph_flat_hyperplane hN x hxH ρ γ⟩

end Griffith325
end
