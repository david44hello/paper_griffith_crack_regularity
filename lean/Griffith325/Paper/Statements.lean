module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal

noncomputable section

namespace Griffith325

/-!
# Exact Statements of the Main Results

These are the two target propositions. Their proofs in Sec9_Main take
`PublishedExternalInputs`, including steps from this paper, as hypotheses.
- **Theorem 1.1 (`thm:main`)** gives `ε`-regularity in all dimensions `N ≥ 2` without a
  separating condition, giving both `(1)` `C^{1, α/2}` graph and embedded hypersurface regularity
  for power-gauge almost-minimizers `h(t) = h₁ t^α`, and `(2)` `C^{1, 1/2}` embedded hypersurface
  regularity on the SAME ball `B(x₀, c r₀)` when `h ≡ 0` (`h₁ = 0`).
- **Corollary 1.2 (`cor:partial-reg`)** gives `H^{N-1}`-a.e. `C^{1, 1/2}` partial
  regularity for strong representatives `(u, K)` of local `GSBD^2(Ω)` Griffith minimizers in `ℝ^N`.
-/

/-- **Theorem 1.1 (`thm:main`)** statement:
For `N ≥ 2`, `α ∈ (0, 1)`, and constant symmetric positive-definite elasticity tensor `ℂ`,
there exist `ε₀ ∈ (0, 1/2]` and `c ∈ (0, 1)` (quantified BEFORE `Ω, h₁, M, x₀, r₀, ν`) such that
whenever `M` is a coral Griffith local almost-minimizer in open `Ω ⊆ ℝ^N` with power gauge
`h(t) = h₁ t^α` (`0 ≤ h₁`), `x₀ ∈ M.K`, `r₀ > 0`, `B(x₀, r₀) ⊆ Ω`, `ν` is an optimal unit normal
for `β_K(x₀, r₀)`, `0 < J_u(x₀, r₀; ν)`, and
`β_K(x₀, r₀) + J_u(x₀, r₀; ν)⁻¹ + h(r₀) ≤ ε₀`,
then on the ball `B(x₀, c r₀)`:
(1) `M.K ∩ B(x₀, c r₀)` is a `C^{1, α/2}` graph over a hyperplane through `x₀` and an embedded
    `C^{1, α/2}` hypersurface;
(2) if `h₁ = 0` (local Griffith minimizer), then `M.K ∩ B(x₀, c r₀)` is an embedded `C^{1, 1/2}`
    hypersurface on the SAME ball `B(x₀, c r₀)`. -/
def Theorem_1_1_Statement (N : ℕ) (hN : 2 ≤ N) (CE : ElasticityTensor N)
    (α : ℝ) (hα0 : 0 < α) (_hα1 : α < 1) : Prop :=
  ∃ (ε₀ c : ℝ),
    0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < c ∧ c < 1 ∧
    ∀ (Ω : Set (Euc N)) (h₁ : ℝ) (hh₁ : 0 ≤ h₁)
      (M : GriffithAlmostMinimizer Ω CE (powerGauge h₁ α hh₁ hα0))
      (x₀ : Euc N) (r₀ : ℝ),
      x₀ ∈ M.K → 0 < r₀ → Metric.ball x₀ r₀ ⊆ Ω →
      ∀ ν : Euc N, IsOptimalNormal M.K x₀ r₀ ν →
        0 < jumpNormWith M.u M.K Ω x₀ r₀ ν →
        betaK M.K x₀ r₀ + (jumpNormWith M.u M.K Ω x₀ r₀ ν)⁻¹ +
          (powerGauge h₁ α hh₁ hα0).val r₀ ≤ ε₀ →
        IsC1AlphaGraph hN M.K x₀ (c * r₀) ⟨α / 2, by positivity⟩ ∧
        IsEmbeddedC1AlphaHypersurface hN M.K (Metric.ball x₀ (c * r₀)) ⟨α / 2, by positivity⟩ ∧
        (h₁ = 0 →
          IsEmbeddedC1AlphaHypersurface hN M.K (Metric.ball x₀ (c * r₀)) ⟨1 / 2, by norm_num⟩)

/-- **Corollary 1.2 (`cor:partial-reg`)** statement:
For `N ≥ 2`, constant symmetric positive-definite elasticity tensor `ℂ`, open `Ω ⊆ ℝ^N`, and any
strong representative `M` of a local `GSBD^2(Ω)` Griffith minimizer (`K = closure J_u ∩ Ω`,
`H^{N-1}(K \ J_u) = 0`), there exists a relatively closed singular set `K_sing ⊆ K` with
`H^{N-1}(K_sing) = 0` such that `K \ K_sing` is locally an embedded `C^{1, 1/2}` hypersurface
in `Ω \ K_sing`. -/
def Corollary_1_2_Statement (N : ℕ) (hN : 2 ≤ N) (CE : ElasticityTensor N) : Prop :=
  ∀ (Ω : Set (Euc N)) (M : StrongGriffithMinimizer Ω CE),
    ∃ K_sing : Set (Euc N),
      K_sing ⊆ M.K ∧
      IsRelClosedIn K_sing M.K ∧
      hausdorffEuc (N - 1) K_sing = 0 ∧
      IsEmbeddedC1AlphaHypersurface hN (M.K \ K_sing) (Ω \ K_sing) ⟨1 / 2, by norm_num⟩

/-- Convert a zero-gauge `GriffithAlmostMinimizer` to a `powerGauge 0 α` almost-minimizer
(since `powerGauge 0 α` has `val t = 0 * t^α = 0 = zeroGauge.val t`). -/
def GriffithAlmostMinimizer.toZeroPowerGauge {N : ℕ} {Ω : Set (Euc N)} {CE : ElasticityTensor N}
    (M : GriffithAlmostMinimizer Ω CE zeroGauge) (α : ℝ) (hα0 : 0 < α) :
    GriffithAlmostMinimizer Ω CE (powerGauge 0 α (le_refl 0) hα0) where
  toAdmissiblePair := M.toAdmissiblePair
  hΩ_open := M.hΩ_open
  hK_coral := M.hK_coral
  hloc_fin := M.hloc_fin
  halmost_min := fun x r hr hcb comp hK hu hint hH => by
    have h := M.halmost_min x r hr hcb comp hK hu hint hH
    simpa [zeroGauge, powerGauge] using h

end Griffith325
end
