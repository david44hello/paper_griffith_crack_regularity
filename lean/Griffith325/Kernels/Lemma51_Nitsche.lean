module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Griffith325

/-!
# Lemma 5.1 Algebraic/Integral Kernel: Nitsche-Type Symmetric-Gradient Reflection (`lem:nitsche`)

This module formalizes the pointwise algebraic, trace-matching, and a.e.-slice integral core of
Lemma 5.1 (Sobolev distributional-derivative matching for `W^{1,2}` on the full slab
`D × (a, a + 2h)` is handled where the reflection is glued into a Griffith competitor in Section 5).

For `D ⊆ ℝ^{N-1}` measurable, `a ∈ ℝ`, `h > 0`, and `u : ℝ^{N-1} × ℝ → ℝ^N` on `D × (a, a + 2h)`,
the Nitsche two-term reflection on `D × (a - h, a)`:
- `ũ_j(x', a - y) = 3 u_j(x', a + y) - 2 u_j(x', a + 2y)` for `j < N - 1`,
- `ũ_{N-1}(x', a - y) = -3 u_{N-1}(x', a + y) + 4 u_{N-1}(x', a + 2y)`,
satisfies:
1. Trace matching at `y = 0`: `ũ(x', a) = u(x', a)`;
2. Exact symmetric-gradient reflection identities (all skew-gradient terms cancel identically):
   - `e(ũ)_{ij} = 3 e(u)_+_{ij} - 2 e(u)_{++}_{ij}` (`i, j < N - 1`),
   - `e(ũ)_{i,N-1} = -3 e(u)_+_{i,N-1} + 4 e(u)_{++}_{i,N-1}` (`i < N - 1`),
   - `e(ũ)_{N-1,N-1} = 3 e(u)_+_{N-1,N-1} - 8 e(u)_{++}_{N-1,N-1}`;
3. Pointwise Frobenius bound `|e(ũ)(x', a-y)|^2 ≤ 18 |e(u)(x', a+y)|^2 + 128 |e(u)(x', a+2y)|^2`;
4. Integral bound (under a.e. slice integrability)
   `∫_{x' ∈ D} ∫_{y ∈ (0, h)} |e(ũ)(x', a-y)|^2 dy dx' ≤ 82 ∫_{x' ∈ D} ∫_{z ∈ (0, 2h)} |e(u)(x', a+z)|^2 dz dx'`.
-/

/-- Nitsche two-term reflection operator on displacements `u : Euc (N - 1) × ℝ → Euc N`
across the hyperplane `x_N = a`, evaluated at `(x', a - y)`. -/
def nitscheReflect {N : ℕ} (_hN : 2 ≤ N) (a : ℝ)
    (u : Euc (N - 1) × ℝ → Euc N) (x' : Euc (N - 1)) (y : ℝ) : Euc N :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun j : Fin N =>
    if j.val = N - 1 then
      -3 * u (x', a + y) j + 4 * u (x', a + 2 * y) j
    else
      3 * u (x', a + y) j - 2 * u (x', a + 2 * y) j

@[simp] theorem nitscheReflect_apply {N : ℕ} (hN : 2 ≤ N) (a : ℝ)
    (u : Euc (N - 1) × ℝ → Euc N) (x' : Euc (N - 1)) (y : ℝ) (j : Fin N) :
    nitscheReflect hN a u x' y j =
      if j.val = N - 1 then
        -3 * u (x', a + y) j + 4 * u (x', a + 2 * y) j
      else
        3 * u (x', a + y) j - 2 * u (x', a + 2 * y) j := rfl

/-- Trace matching at `y = 0`: the reflected field matches `u` pointwise on `x_N = a`. -/
theorem nitscheReflect_trace_eq {N : ℕ} (hN : 2 ≤ N) (a : ℝ)
    (u : Euc (N - 1) × ℝ → Euc N) (x' : Euc (N - 1)) :
    nitscheReflect hN a u x' 0 = u (x', a) := by
  ext j
  rw [nitscheReflect_apply]
  split_ifs <;> simp <;> ring

/-- Jacobian matrix of the Nitsche-reflected field at `(x', a - y)` computed from the Jacobians
`G₁ = ∇u(x', a + y)` and `G₂ = ∇u(x', a + 2y)` via the chain rule (`∂/∂(a - y) = -∂/∂y`). -/
def nitscheReflectGrad {N : ℕ} (G₁ G₂ : Mat N) : Mat N :=
  Matrix.of fun i j =>
    if i.val = N - 1 then
      if j.val = N - 1 then
        3 * G₁ i j - 8 * G₂ i j
      else
        -3 * G₁ i j + 4 * G₂ i j
    else
      if j.val = N - 1 then
        -3 * G₁ i j + 4 * G₂ i j
      else
        3 * G₁ i j - 2 * G₂ i j

/-- Exact symmetric-gradient formula for the Nitsche reflection: `e(ũ)` depends ONLY on `e(u)`
(all skew-gradient terms cancel identically!). -/
theorem nitscheReflect_symPart {N : ℕ} (G₁ G₂ : Mat N) (i j : Fin N) :
    symPart (nitscheReflectGrad G₁ G₂) i j =
      if i.val = N - 1 ∧ j.val = N - 1 then
        3 * symPart G₁ i j - 8 * symPart G₂ i j
      else if i.val = N - 1 ∨ j.val = N - 1 then
        -3 * symPart G₁ i j + 4 * symPart G₂ i j
      else
        3 * symPart G₁ i j - 2 * symPart G₂ i j := by
  simp only [symPart, nitscheReflectGrad, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hi : i.val = N - 1 <;> by_cases hj : j.val = N - 1 <;>
    simp [hi, hj] <;> ring

/-- Pointwise Frobenius strain bound: `|e(ũ)|^2 ≤ 18 |e(u)_+|^2 + 128 |e(u)_{++}|^2`. -/
theorem nitscheReflect_pointwise_sq {N : ℕ} (G₁ G₂ : Mat N) :
    frobNormSq (symPart (nitscheReflectGrad G₁ G₂)) ≤
      18 * frobNormSq (symPart G₁) + 128 * frobNormSq (symPart G₂) := by
  simp only [frobNormSq, frobInner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [nitscheReflect_symPart]
  set e₁ := symPart G₁ i j
  set e₂ := symPart G₂ i j
  by_cases hi : i.val = N - 1 <;> by_cases hj : j.val = N - 1 <;> simp [hi, hj]
  · nlinarith [sq_nonneg (3 * e₁ + 8 * e₂), sq_nonneg e₁, sq_nonneg e₂]
  · nlinarith [sq_nonneg (3 * e₁ + 4 * e₂), sq_nonneg e₁, sq_nonneg e₂]
  · nlinarith [sq_nonneg (3 * e₁ + 4 * e₂), sq_nonneg e₁, sq_nonneg e₂]
  · nlinarith [sq_nonneg (3 * e₁ + 2 * e₂), sq_nonneg e₁, sq_nonneg e₂]

/-- 1D integral bound with exact constant `82`:
for any nonnegative integrable function `f : ℝ → ℝ` on `(0, 2h)`,
`∫ y in (0, h), (18 * f(y) + 128 * f(2y)) ≤ 82 * ∫ z in (0, 2h), f(z)`. -/
theorem nitsche_1d_integral_82 {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf_nn : ∀ z ∈ Ioo 0 (2 * h), 0 ≤ f z)
    (hf_int : IntegrableOn f (Ioo 0 (2 * h)) volume) :
    (∫ y in Ioo 0 h, (18 * f y + 128 * f (2 * y))) ≤
      82 * ∫ z in Ioo 0 (2 * h), f z := by
  have hsub : Ioo 0 h ⊆ Ioo 0 (2 * h) := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
  have hf_int1 : IntegrableOn f (Ioo 0 h) volume := hf_int.mono_set hsub
  have hpre : (fun y : ℝ => (2 : ℝ) * y) ⁻¹' Ioo 0 (2 * h) = Ioo 0 h := by
    ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hchange : (∫ y in Ioo 0 h, f (2 * y)) = (1 / 2 : ℝ) * ∫ z in Ioo 0 (2 * h), f z := by
    have hmul := MeasureTheory.Measure.integral_comp_mul_left (fun z => (Ioo 0 (2 * h)).indicator f z) (2 : ℝ)
    simp only [smul_eq_mul] at hmul
    have h1 : (fun y : ℝ => (Ioo 0 (2 * h)).indicator f (2 * y)) = (Ioo 0 h).indicator (fun y => f (2 * y)) := by
      ext y
      by_cases hy : y ∈ Ioo 0 h
      · have hy2 : 2 * y ∈ Ioo 0 (2 * h) := by rw [← hpre] at hy; exact hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy2]
      · have hy2 : 2 * y ∉ Ioo 0 (2 * h) := by rw [← hpre] at hy; exact hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy2]
    rw [h1, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo] at hmul
    simpa [one_div] using hmul
  have hmeas_int2 : IntegrableOn (fun y => f (2 * y)) (Ioo 0 h) volume := by
    have h1 : (fun y : ℝ => (Ioo 0 (2 * h)).indicator f (2 * y)) = (Ioo 0 h).indicator (fun y => f (2 * y)) := by
      ext y
      by_cases hy : y ∈ Ioo 0 h
      · have hy2 : 2 * y ∈ Ioo 0 (2 * h) := by rw [← hpre] at hy; exact hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy2]
      · have hy2 : 2 * y ∉ Ioo 0 (2 * h) := by rw [← hpre] at hy; exact hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy2]
    have hint_ind : Integrable ((Ioo 0 (2 * h)).indicator f) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hf_int
    have hint_comp := hint_ind.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
    rw [h1] at hint_comp
    exact (integrable_indicator_iff measurableSet_Ioo).mp hint_comp
  have hadd : (∫ y in Ioo 0 h, (18 * f y + 128 * f (2 * y))) =
      18 * (∫ y in Ioo 0 h, f y) + 128 * (∫ y in Ioo 0 h, f (2 * y)) := by
    rw [integral_add (hf_int1.const_mul 18) (hmeas_int2.const_mul 128),
      integral_const_mul, integral_const_mul]
  have hmono : (∫ y in Ioo 0 h, f y) ≤ ∫ z in Ioo 0 (2 * h), f z :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)
      (ae_of_all _ fun _ hx => hsub hx)
  rw [hadd, hchange]
  linarith

/-- **Lemma 5.1 Algebraic/Integral Kernel (`lem:nitsche`)**: Nitsche two-term symmetric-gradient
reflection inequality with exact constant `82` over any measurable base `D ⊆ ℝ^{N-1}` and slab
height `h > 0`, requiring slice integrability only for a.e. `x' ∈ D` (as supplied by Fubini for
`W^{1,2}` fields on the full slab `D × (a, a + 2h)`). -/
theorem lemma_5_1_nitsche_reflection_kernel {N : ℕ} (_hN : 2 ≤ N)
    (D : Set (Euc (N - 1))) (_hD : MeasurableSet D) (a h : ℝ) (hh : 0 < h)
    (G : Euc (N - 1) × ℝ → Mat N)
    (h_int_slice : ∀ᵐ x' ∂(volume.restrict D),
      IntegrableOn (fun z => frobNormSq (symPart (G (x', a + z)))) (Ioo 0 (2 * h)) volume)
    (h_int_lhs_slice : ∀ᵐ x' ∂(volume.restrict D),
      IntegrableOn (fun y => frobNormSq (symPart (nitscheReflectGrad (G (x', a + y)) (G (x', a + 2 * y)))))
        (Ioo 0 h) volume)
    (h_int_D_lhs : IntegrableOn
      (fun x' => ∫ y in Ioo 0 h,
        frobNormSq (symPart (nitscheReflectGrad (G (x', a + y)) (G (x', a + 2 * y))))) D volume)
    (h_int_D_rhs : IntegrableOn
      (fun x' => ∫ z in Ioo 0 (2 * h), frobNormSq (symPart (G (x', a + z)))) D volume) :
    (∫ x' in D, ∫ y in Ioo 0 h,
      frobNormSq (symPart (nitscheReflectGrad (G (x', a + y)) (G (x', a + 2 * y))))) ≤
    82 * ∫ x' in D, ∫ z in Ioo 0 (2 * h), frobNormSq (symPart (G (x', a + z))) := by
  rw [← integral_const_mul]
  refine integral_mono_ae h_int_D_lhs (h_int_D_rhs.const_mul 82) ?_
  filter_upwards [h_int_slice, h_int_lhs_slice] with x' hslice hlhs
  have hf_nn : ∀ z ∈ Ioo 0 (2 * h), 0 ≤ frobNormSq (symPart (G (x', a + z))) := fun z _ => by
    simp only [frobNormSq, frobInner]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have h1d := nitsche_1d_integral_82 hh hf_nn hslice
  have hsub : Ioo 0 h ⊆ Ioo 0 (2 * h) := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
  have hpre : (fun y : ℝ => (2 : ℝ) * y) ⁻¹' Ioo 0 (2 * h) = Ioo 0 h := by
    ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hf_int1 : IntegrableOn (fun y => frobNormSq (symPart (G (x', a + y)))) (Ioo 0 h) volume :=
    hslice.mono_set hsub
  have hf_int2 : IntegrableOn (fun y => frobNormSq (symPart (G (x', a + 2 * y)))) (Ioo 0 h) volume := by
    let f := fun z => frobNormSq (symPart (G (x', a + z)))
    have h1 : (fun y : ℝ => (Ioo 0 (2 * h)).indicator f (2 * y)) = (Ioo 0 h).indicator (fun y => f (2 * y)) := by
      ext y
      by_cases hy : y ∈ Ioo 0 h
      · have hy2 : 2 * y ∈ Ioo 0 (2 * h) := by rw [← hpre] at hy; exact hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy2]
      · have hy2 : 2 * y ∉ Ioo 0 (2 * h) := by rw [← hpre] at hy; exact hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy2]
    have hint_ind : Integrable ((Ioo 0 (2 * h)).indicator f) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hslice
    have hint_comp := hint_ind.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
    rw [h1] at hint_comp
    exact (integrable_indicator_iff measurableSet_Ioo).mp hint_comp
  have hpt : (∫ y in Ioo 0 h,
      frobNormSq (symPart (nitscheReflectGrad (G (x', a + y)) (G (x', a + 2 * y))))) ≤
      ∫ y in Ioo 0 h,
        (18 * frobNormSq (symPart (G (x', a + y))) + 128 * frobNormSq (symPart (G (x', a + 2 * y)))) :=
    setIntegral_mono_on hlhs
      ((hf_int1.const_mul 18).add (hf_int2.const_mul 128)) measurableSet_Ioo
      fun y _ => nitscheReflect_pointwise_sq _ _
  exact le_trans hpt h1d

end Griffith325
end
