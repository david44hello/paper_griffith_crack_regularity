module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped RealInnerProductSpace

namespace Griffith325

/-!
# Lemma 4.4: Pointwise Antipodal Jacobian Bound (`lem:antipodal`)

For every unit vector `ν = (ν', ν_N) ∈ S^{N-1}` (modeled as `ν' ∈ ℝ^{N-1}`, `ν_N ∈ ℝ` with
`‖ν'‖^2 + ν_N^2 = 1`) and every `w ∈ B^{N-1}(0, 1/4)`:
1. `1/2 * (|⟨ν', w⟩ + ν_N| + |⟨ν', -w⟩ + ν_N|) = max |ν_N| |⟨ν', w⟩|`;
2. `max |ν_N| |⟨ν', w⟩| ≤ 1 - (1/2) * (if |ν_N| < 1/2 then 1 else 0)`;
3. If `1/2 ≤ |ν_N|`, then `1/4 < |⟨ν', w⟩ + ν_N|`.
-/

/-- Helper identity: `(1/2) * (|a + b| + |a - b|) = max |a| |b|`. -/
lemma half_abs_add_abs_sub (a b : ℝ) :
    (1 / 2 : ℝ) * (|a + b| + |a - b|) = max |a| |b| := by
  rw [max_def]
  split_ifs with h
  · rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb] at h ⊢
      have h1 : -b ≤ a := (abs_le.mp h).1
      have h2 : a ≤ b := (abs_le.mp h).2
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonpos hb] at h ⊢
      have h1 : b ≤ a := by linarith [(abs_le.mp h).1]
      have h2 : a ≤ -b := (abs_le.mp h).2
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
  · have hlt : |b| ≤ |a| := le_of_not_ge h
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha] at hlt ⊢
      have h1 : -a ≤ b := (abs_le.mp hlt).1
      have h2 : b ≤ a := (abs_le.mp hlt).2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos ha] at hlt ⊢
      have h1 : a ≤ b := by linarith [(abs_le.mp hlt).1]
      have h2 : b ≤ -a := (abs_le.mp hlt).2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring

/-- **Lemma 4.4 (`lem:antipodal`)**: Pointwise antipodal Jacobian identity and lower bound.
For every unit vector `(ν', ν_N)` (`‖ν'‖^2 + ν_N^2 = 1`) and every `w ∈ ℝ^{N-1}` with
`‖w‖ < 1/4`, we have:
- `(1/2) * (|⟨ν', w⟩ + ν_N| + |⟨ν', -w⟩ + ν_N|) = max |ν_N| |⟨ν', w⟩|`;
- `max |ν_N| |⟨ν', w⟩| ≤ 1 - (1/2) * (if |ν_N| < 1/2 then (1 : ℝ) else 0)`;
- `1/2 ≤ |ν_N| → 1/4 < |⟨ν', w⟩ + ν_N|`. -/
theorem lemma_4_4_antipodal_jacobian {m : ℕ}
    (ν' : EuclideanSpace ℝ (Fin m)) (ν_N : ℝ) (hunit : ‖ν'‖ ^ 2 + ν_N ^ 2 = 1)
    (w : EuclideanSpace ℝ (Fin m)) (hw : ‖w‖ < 1 / 4) :
    ((1 / 2 : ℝ) * (|inner ℝ ν' w + ν_N| + |inner ℝ ν' (-w) + ν_N|) =
        max |ν_N| |inner ℝ ν' w|) ∧
    (max |ν_N| |inner ℝ ν' w| ≤ 1 - (1 / 2 : ℝ) * (if |ν_N| < 1 / 2 then 1 else 0)) ∧
    (1 / 2 ≤ |ν_N| → 1 / 4 < |inner ℝ ν' w + ν_N|) := by
  have hν'_sq_le : ‖ν'‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ν_N]
  have hν'_le : ‖ν'‖ ≤ 1 := by nlinarith [norm_nonneg ν']
  have hνN_sq_le : ν_N ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖ν'‖]
  have hνN_le : |ν_N| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hcs : |inner ℝ ν' w| ≤ ‖ν'‖ * ‖w‖ := abs_real_inner_le_norm ν' w
  have hinner_lt : |inner ℝ ν' w| ≤ 1 / 4 := by
    calc |inner ℝ ν' w| ≤ ‖ν'‖ * ‖w‖ := hcs
      _ ≤ 1 * (1 / 4) := mul_le_mul hν'_le (le_of_lt hw) (norm_nonneg w) zero_le_one
      _ = 1 / 4 := one_mul _
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_neg_right]
    have h1 : inner ℝ ν' w + ν_N = ν_N + inner ℝ ν' w := add_comm _ _
    have h2 : -(inner ℝ ν' w) + ν_N = ν_N - inner ℝ ν' w := by ring
    rw [h1, h2]
    exact half_abs_add_abs_sub ν_N (inner ℝ ν' w)
  · split_ifs with hlt
    · exact max_le (by linarith) (by linarith)
    · exact max_le (by linarith) (by linarith)
  · intro hge
    have hνN_sq_ge : (1 / 4 : ℝ) ≤ ν_N ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 ≤ |ν_N| ^ 2 := by nlinarith
      rw [sq_abs] at this
      linarith
    have hν'_sq_le34 : ‖ν'‖ ^ 2 ≤ 3 / 4 := by linarith
    have hν'_lt : ‖ν'‖ < 1 := by nlinarith [norm_nonneg ν']
    have hprod_lt : ‖ν'‖ * ‖w‖ < 1 / 4 := by
      calc ‖ν'‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (le_of_lt hν'_lt) (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 1 / 4 := hw
    have habs_sub : |ν_N| - |inner ℝ ν' w| ≤ |inner ℝ ν' w + ν_N| := by
      have := abs_sub_abs_le_abs_add ν_N (inner ℝ ν' w)
      rw [add_comm] at this
      exact this
    linarith

end Griffith325
