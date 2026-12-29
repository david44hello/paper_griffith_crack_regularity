module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Data.Matrix.Basic

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal NNReal Matrix Classical

noncomputable section

namespace Griffith325

/-!
# Core Definitions

*Energy-Minimizing Griffith Cracks Are Regular Almost Everywhere in Every Dimension,
Solving Labourie and Lemenant's (2023) Open Problem* (`N ≥ 2`).

All geometric, analytic, and variational objects are defined concretely on
`EuclideanSpace ℝ (Fin N)` using Mathlib's Lebesgue measure, Euclidean-normalized
Hausdorff measure, Fréchet derivatives, and variational perimeter.
-/

/-- Ambient `N`-dimensional Euclidean space `ℝ^N`. -/
abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Real `N × N` matrices. -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

/-- Unit ball volume `ω_d = L^d(B^d(0,1))` (with `ω_0 = 1`). -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  if d = 0 then 1 else (volume (Metric.ball (0 : Euc d) 1)).toReal

/-- Unit sphere area `σ_N = N * ω_N`. -/
noncomputable def unitSphereArea (N : ℕ) : ℝ :=
  (N : ℝ) * unitBallVol N

/-- Geometric `d`-dimensional Hausdorff measure `H^d` normalized so that
`H^d(B^d(0,1)) = ω_d` on `d`-dimensional Euclidean subspaces (`H^0 = counting measure`). -/
noncomputable def hausdorffEuc (d : ℕ) {α : Type*} [EMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] : Measure α :=
  if d = 0 then μH[(0 : ℝ)]
  else (ENNReal.ofReal (unitBallVol d / (2 : ℝ) ^ d)) • μH[(d : ℝ)]

/-! ### 1. Linear Algebra, Strain, and Elasticity Tensor -/

/-- Symmetric part `ξ_sym = (1/2)(ξ + ξᵀ)` of a matrix. -/
def symPart {N : ℕ} (M : Mat N) : Mat N :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Skew-symmetric part `ξ_skew = (1/2)(ξ - ξᵀ)` of a matrix. -/
def skewPart {N : ℕ} (M : Mat N) : Mat N :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Frobenius inner product `A : B = ∑_{i,j} A_{ij} B_{ij}`. -/
def frobInner {N : ℕ} (A B : Mat N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, A i j * B i j

/-- Squared Frobenius norm `|A|^2 = A : A`. -/
def frobNormSq {N : ℕ} (A : Mat N) : ℝ :=
  frobInner A A

/-- Frobenius norm `|A| = √(|A|^2)`. -/
noncomputable def frobNorm {N : ℕ} (A : Mat N) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Constant fourth-order symmetric positive-definite elasticity tensor `ℂ : ℝ^{N×N} → ℝ^{N×N}_sym`
satisfying minor symmetry, major symmetry, and ellipticity `(1.2)`. -/
structure ElasticityTensor (N : ℕ) where
  /-- Linear action `ξ ↦ ℂ ξ`. -/
  toLinearMap : Mat N →ₗ[ℝ] Mat N
  /-- Lower coercivity constant `c₀ > 0`. -/
  c₀ : ℝ
  /-- Upper ellipticity constant `C₀ ≥ c₀`. -/
  C₀ : ℝ
  /-- Positivity of `c₀`. -/
  hc₀ : 0 < c₀
  /-- Ordering `c₀ ≤ C₀`. -/
  hC₀ : c₀ ≤ C₀
  /-- Output symmetry `(ℂ ξ)ᵀ = ℂ ξ`. -/
  sym_out : ∀ ξ : Mat N, (toLinearMap ξ)ᵀ = toLinearMap ξ
  /-- Minor symmetry `ℂ(ξ - ξᵀ) = 0`. -/
  minor_sym : ∀ ξ : Mat N, toLinearMap (ξ - ξᵀ) = 0
  /-- Major symmetry `ℂ ξ : η = ξ : ℂ η`. -/
  major_sym : ∀ ξ η : Mat N, frobInner (toLinearMap ξ) η = frobInner ξ (toLinearMap η)
  /-- Coercivity `c₀ |ξ_sym|^2 ≤ ℂ ξ : ξ`. -/
  coercive : ∀ ξ : Mat N, c₀ * frobNormSq (symPart ξ) ≤ frobInner (toLinearMap ξ) ξ
  /-- Upper bound `ℂ ξ : ξ ≤ C₀ |ξ_sym|^2`. -/
  bounded : ∀ ξ : Mat N, frobInner (toLinearMap ξ) ξ ≤ C₀ * frobNormSq (symPart ξ)

/-- Apply a matrix `A` to a Euclidean vector `x`. -/
def matMulEuc {N : ℕ} (A : Mat N) (x : Euc N) : Euc N :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (A.mulVec (EuclideanSpace.equiv (Fin N) ℝ x))

/-- Affine map `a(x) = A x + b` on `ℝ^N`. -/
structure AffineMapN (N : ℕ) where
  /-- Linear part `A ∈ ℝ^{N×N}`. -/
  A : Mat N
  /-- Translation part `b ∈ ℝ^N`. -/
  b : Euc N

/-- Pointwise evaluation `a(x) = A x + b`. -/
def AffineMapN.eval {N : ℕ} (a : AffineMapN N) (x : Euc N) : Euc N :=
  matMulEuc a.A x + a.b

/-- An affine map `a(x) = A x + b` is a linearized rigid motion iff `A` is skew-symmetric (`e(a) ≡ 0`). -/
def AffineMapN.IsRigid {N : ℕ} (a : AffineMapN N) : Prop :=
  a.Aᵀ = -a.A

/-! ### 2. Weak Derivatives, `W^{1,2}_{loc}`, and Symmetric Gradient -/

/-- Smooth compactly supported scalar test function `φ ∈ C_c^∞(U)`. -/
def IsSmoothTestFun {N : ℕ} (U : Set (Euc N)) (φ : Euc N → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- Weak gradient relation `∇u = G` in the distributional sense on an open set `U ⊆ ℝ^N`. -/
def HasWeakDerivOn {N : ℕ} (u : Euc N → Euc N) (G : Euc N → Mat N) (U : Set (Euc N)) : Prop :=
  LocallyIntegrableOn u U volume ∧
  (∀ i j : Fin N, LocallyIntegrableOn (fun x => G x i j) U volume) ∧
  ∀ (φ : Euc N → ℝ), IsSmoothTestFun U φ → ∀ i j : Fin N,
    (∫ x in U, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
      -(∫ x in U, G x i j * φ x)

/-- Membership in `W^{1,2}_{loc}(U; ℝ^N)`. -/
def InW12Loc {N : ℕ} (u : Euc N → Euc N) (U : Set (Euc N)) : Prop :=
  ∃ G : Euc N → Mat N, HasWeakDerivOn u G U ∧
    ∀ K : Set (Euc N), IsCompact K → K ⊆ U →
      IntegrableOn (fun x => ‖u x‖ ^ 2) K volume ∧
      IntegrableOn (fun x => frobNormSq (G x)) K volume

/-- Chosen weak gradient on `U` (equals `0` outside `InW12Loc`). -/
noncomputable def weakGrad {N : ℕ} (u : Euc N → Euc N) (U : Set (Euc N)) : Euc N → Mat N :=
  if h : InW12Loc u U then Classical.choose h else 0

/-- Linearized strain tensor `e(u) = (1/2)(∇u + ∇uᵀ)` on `U`. -/
noncomputable def symGrad {N : ℕ} (u : Euc N → Euc N) (U : Set (Euc N)) (x : Euc N) : Mat N :=
  symPart (weakGrad u U x)

/-- Membership in `LD(U) = { u ∈ W^{1,2}_{loc}(U; ℝ^N) : ∫_U |e(u)|^2 < ∞ }`. -/
def InLD {N : ℕ} (u : Euc N → Euc N) (U : Set (Euc N)) : Prop :=
  InW12Loc u U ∧ IntegrableOn (fun x => frobNormSq (symGrad u U x)) U volume

/-! ### 3. Admissible Pairs and Griffith Local Almost-Minimizers -/

/-- Relative closedness of `K` in `Ω`. -/
def IsRelClosedIn {N : ℕ} (K Ω : Set (Euc N)) : Prop :=
  K ⊆ Ω ∧ ∃ F : Set (Euc N), IsClosed F ∧ K = F ∩ Ω

/-- Corality: `H^{N-1}(K ∩ B(x, r)) > 0` for all `x ∈ K` and `r > 0`. -/
def IsCoral {N : ℕ} (K : Set (Euc N)) : Prop :=
  ∀ x ∈ K, ∀ r : ℝ, 0 < r → 0 < hausdorffEuc (N - 1) (K ∩ Metric.ball x r)

/-- Admissible pair `(u, K)` in an open set `Ω ⊆ ℝ^N`. -/
structure AdmissiblePair {N : ℕ} (Ω : Set (Euc N)) where
  /-- Elastic displacement `u : ℝ^N → ℝ^N`. -/
  u : Euc N → Euc N
  /-- Crack set `K ⊆ Ω`, relatively closed in `Ω`. -/
  K : Set (Euc N)
  /-- `K` is relatively closed in `Ω`. -/
  hK_closed : IsRelClosedIn K Ω
  /-- `u ∈ W^{1,2}_{loc}(Ω \ K; ℝ^N)`. -/
  hu_w12 : InW12Loc u (Ω \ K)

/-- Elastic energy density `C_el e(u) : e(u)`. -/
noncomputable def elasticDensity {N : ℕ} (CE : ElasticityTensor N)
    (u : Euc N → Euc N) (U : Set (Euc N)) (x : Euc N) : ℝ :=
  frobInner (CE.toLinearMap (symGrad u U x)) (symGrad u U x)

/-- Power gauge `h(t) = h₁ * t^α` (or general non-decreasing gauge vanishing at `0⁺`). -/
structure Gauge where
  /-- Function `h : ℝ → ℝ` (used on `(0, ∞)`). -/
  val : ℝ → ℝ
  /-- Non-negativity on `(0, ∞)`. -/
  nonneg : ∀ t : ℝ, 0 < t → 0 ≤ val t
  /-- Monotonicity on `(0, ∞)`. -/
  mono : ∀ s t : ℝ, 0 < s → s ≤ t → val s ≤ val t
  /-- Vanishing at `0⁺`. -/
  tendsto_zero : Tendsto val (𝓝[>] 0) (𝓝 0)

/-- Power gauge `h(t) = c * t^α` (`c ≥ 0`, `0 < α < 1`). -/
noncomputable def powerGauge (c α : ℝ) (hc : 0 ≤ c) (hα : 0 < α) : Gauge where
  val := fun t => c * t ^ α
  nonneg := fun t ht => mul_nonneg hc (Real.rpow_nonneg (le_of_lt ht) α)
  mono := fun s t hs hst => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hs) hst (le_of_lt hα)) hc
  tendsto_zero := by
    have h1 : Tendsto (fun t : ℝ => t ^ α) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const (le_of_lt hα)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow (ne_of_gt hα)] at h1
    simpa only [mul_zero] using h1.const_mul c

/-- Zero gauge `h ≡ 0` (exact local Griffith minimizers). -/
noncomputable def zeroGauge : Gauge where
  val := fun _ => 0
  nonneg := fun _ _ => le_refl 0
  mono := fun _ _ _ _ => le_refl 0
  tendsto_zero := tendsto_const_nhds

/-- Coral Griffith local almost-minimizer `(u, K)` in open `Ω ⊆ ℝ^N` with elasticity tensor `ℂ`
and gauge `h`, per Definition 2.1 and `(2.1)`. -/
structure GriffithAlmostMinimizer {N : ℕ} (Ω : Set (Euc N)) (CE : ElasticityTensor N)
    (h : Gauge) extends AdmissiblePair Ω where
  /-- `Ω` is open. -/
  hΩ_open : IsOpen Ω
  /-- `K` is coral. -/
  hK_coral : IsCoral K
  /-- Locally finite Griffith energy on compactly contained open sets `U ⋐ Ω`. -/
  hloc_fin : ∀ U : Set (Euc N), IsOpen U → closure U ⊆ Ω → IsCompact (closure U) →
    IntegrableOn (fun x => frobNormSq (symGrad u (Ω \ K) x)) (U \ K) volume ∧
    hausdorffEuc (N - 1) (K ∩ U) < ⊤
  /-- Almost-minimality `(2.1)` against every compactly supported admissible competitor `(v, L)`
  in `B(x, r) ⋐ Ω` with finite competitor energy in `B(x, r)`. -/
  halmost_min : ∀ (x : Euc N) (r : ℝ), 0 < r → closedBall x r ⊆ Ω →
    ∀ (comp : AdmissiblePair Ω),
      comp.K \ Metric.ball x r = K \ Metric.ball x r →
      (∀ᵐ y ∂(volume.restrict (Ω \ (K ∪ Metric.ball x r))), comp.u y = u y) →
      IntegrableOn (fun y => frobNormSq (symGrad comp.u (Ω \ comp.K) y))
        (Metric.ball x r \ comp.K) volume →
      hausdorffEuc (N - 1) (comp.K ∩ Metric.ball x r) < ⊤ →
      (∫ y in Metric.ball x r \ K, elasticDensity CE u (Ω \ K) y) +
        (hausdorffEuc (N - 1) (K ∩ Metric.ball x r)).toReal ≤
      (∫ y in Metric.ball x r \ comp.K, elasticDensity CE comp.u (Ω \ comp.K) y) +
        (hausdorffEuc (N - 1) (comp.K ∩ Metric.ball x r)).toReal +
        h.val r * r ^ (N - 1)

/-! ### 4. Scale-Invariant Quantities: `ω_u`, `β_K`, `β^bil_K`, Separation, `J_u`, `η_K`, `m_K` -/

/-- Normalized elastic energy `ω_u(x₀, r₀) = r₀^{1-N} ∫_{B(x₀, r₀)\K} |e(u)|^2 dx`. -/
noncomputable def omegaU {N : ℕ} (u : Euc N → Euc N) (K Ω : Set (Euc N))
    (x₀ : Euc N) (r₀ : ℝ) : ℝ :=
  r₀ ^ (1 - (N : ℤ)) * ∫ x in Metric.ball x₀ r₀ \ K, frobNormSq (symGrad u (Ω \ K) x)

/-- Affine hyperplane `P(x₀, ν) = { y : (y - x₀) · ν = 0 }` through `x₀` with unit normal `ν`. -/
def hyperplane {N : ℕ} (x₀ ν : Euc N) : Set (Euc N) :=
  { y : Euc N | inner ℝ (y - x₀) ν = 0 }

/-- Unilateral flatness relative to a specific unit normal `ν`. -/
noncomputable def betaKDir {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) : ℝ :=
  r₀⁻¹ * sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀))

/-- Unilateral flatness `β_K(x₀, r₀) = r₀⁻¹ inf_{|ν|=1} sup_{y ∈ K ∩ B(x₀, r₀)} |(y - x₀) · ν|`. -/
noncomputable def betaK {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) : ℝ :=
  sInf ((fun ν : Euc N => betaKDir K x₀ r₀ ν) '' Metric.sphere (0 : Euc N) 1)

/-- Bilateral flatness relative to a specific unit normal `ν`. -/
noncomputable def betaBilDir {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) : ℝ :=
  r₀⁻¹ * max
    (sSup ((fun y : Euc N => |inner ℝ (y - x₀) ν|) '' (K ∩ Metric.ball x₀ r₀)))
    (sSup ((fun y : Euc N => Metric.infDist y K) '' (hyperplane x₀ ν ∩ Metric.ball x₀ r₀)))

/-- Bilateral flatness `β^bil_K(x₀, r₀)`. -/
noncomputable def betaBil {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) : ℝ :=
  sInf ((fun ν : Euc N => betaBilDir K x₀ r₀ ν) '' Metric.sphere (0 : Euc N) 1)

/-- Unit normal `ν ∈ S^{N-1}` attaining the unilateral flatness `β_K(x₀, r₀)`. -/
def IsOptimalNormal {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) : Prop :=
  ν ∈ Metric.sphere (0 : Euc N) 1 ∧ betaKDir K x₀ r₀ ν = betaK K x₀ r₀

/-- Upper polar cap `D^+_t(x₀, r₀; ν) = { x ∈ B(x₀, r₀) : (x - x₀) · ν > t }`. -/
def polarCapPos {N : ℕ} (x₀ : Euc N) (r₀ t : ℝ) (ν : Euc N) : Set (Euc N) :=
  { x : Euc N | x ∈ Metric.ball x₀ r₀ ∧ t < inner ℝ (x - x₀) ν }

/-- Lower polar cap `D^-_t(x₀, r₀; ν) = { x ∈ B(x₀, r₀) : -(x - x₀) · ν > t }`. -/
def polarCapNeg {N : ℕ} (x₀ : Euc N) (r₀ t : ℝ) (ν : Euc N) : Set (Euc N) :=
  { x : Euc N | x ∈ Metric.ball x₀ r₀ ∧ t < -(inner ℝ (x - x₀) ν) }

/-- Topological separation of `D^+_{β_E r₀}` and `D^-_{β_E r₀}` in `B(x₀, r₀) \ E`
with respect to an optimal unit normal `ν`. -/
def SeparatesWith {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) : Prop :=
  IsOptimalNormal E x₀ r₀ ν ∧ betaK E x₀ r₀ ≤ 1 / 2 ∧
  ∀ x ∈ polarCapPos x₀ r₀ (betaK E x₀ r₀ * r₀) ν,
  ∀ y ∈ polarCapNeg x₀ r₀ (betaK E x₀ r₀ * r₀) ν,
    ¬ JoinedIn (Metric.ball x₀ r₀ \ E) x y

/-- `E` separates `B(x₀, r₀)` (there exists an optimal normal for which it separates the caps). -/
def Separates {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) : Prop :=
  ∃ ν : Euc N, SeparatesWith E x₀ r₀ ν

/-- Mean skew-symmetric matrix `A` of `u` on a set `D`. -/
noncomputable def meanSkew {N : ℕ} (u : Euc N → Euc N) (U D : Set (Euc N)) : Mat N :=
  (volume D).toReal⁻¹ • Matrix.of (fun i j => ∫ x in D, skewPart (weakGrad u U x) i j)

/-- Mean translation `b` of `u - A x` on a set `D`. -/
noncomputable def meanTrans {N : ℕ} (u : Euc N → Euc N) (A : Mat N) (D : Set (Euc N)) : Euc N :=
  (volume D).toReal⁻¹ • ∫ x in D, (u x - matMulEuc A x)

/-- Mean rigid motion `a(y) = A y + b` of `u` on `D`. -/
noncomputable def meanRigidMotion {N : ℕ} (u : Euc N → Euc N) (U D : Set (Euc N)) : AffineMapN N :=
  let A := meanSkew u U D
  ⟨A, meanTrans u A D⟩

/-- Normalized rigid-motion jump `J_u(x₀, r₀; ν)` relative to an optimal unit normal `ν`. -/
noncomputable def jumpNormWith {N : ℕ} (u : Euc N → Euc N) (K Ω : Set (Euc N))
    (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) : ℝ :=
  let t := betaK K x₀ r₀ * r₀
  let aPos := meanRigidMotion u (Ω \ K) (polarCapPos x₀ r₀ t ν)
  let aNeg := meanRigidMotion u (Ω \ K) (polarCapNeg x₀ r₀ t ν)
  (Real.sqrt r₀)⁻¹ * sInf ((fun y : Euc N => ‖aPos.eval y - aNeg.eval y‖) '' (K ∩ Metric.ball x₀ r₀))

/-- Normalized rigid-motion jump `J_u(x₀, r₀)` (infimum over optimal unit normals `ν`, ensuring
independence of optimal-hyperplane choice). -/
noncomputable def jumpNorm {N : ℕ} (u : Euc N → Euc N) (K Ω : Set (Euc N))
    (x₀ : Euc N) (r₀ : ℝ) : ℝ :=
  sInf ((fun ν : Euc N => jumpNormWith u K Ω x₀ r₀ ν) '' { ν | IsOptimalNormal K x₀ r₀ ν })

/-- Separating extension class `C_sep(K; B(x₀, r₀); ν)` with finite excess area. -/
def CsepWith {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) : Set (Set (Euc N)) :=
  { E : Set (Euc N) |
      IsRelClosedIn E (Metric.ball x₀ r₀) ∧
      IsCoral E ∧
      K ∩ Metric.ball x₀ r₀ ⊆ E ∧
      (∀ y ∈ E, |inner ℝ (y - x₀) ν| ≤ betaK K x₀ r₀ * r₀) ∧
      SeparatesWith E x₀ r₀ ν ∧
      hausdorffEuc (N - 1) (E \ K) < ⊤ }

/-- Union `C_sep(K; B(x₀, r₀))` over all optimal hyperplanes of `K`. -/
def Csep {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) : Set (Set (Euc N)) :=
  { E : Set (Euc N) | ∃ ν : Euc N, IsOptimalNormal K x₀ r₀ ν ∧ E ∈ CsepWith K x₀ r₀ ν }

/-- Normalized hole area `η_K(x₀, r₀) = r₀^{1-N} inf_{E ∈ C_sep} H^{N-1}(E \ K)`. -/
noncomputable def etaK {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) : ℝ :=
  r₀ ^ (1 - (N : ℤ)) *
    sInf ((fun E : Set (Euc N) => (hausdorffEuc (N - 1) (E \ K)).toReal) '' Csep K x₀ r₀)

/-- `E` is a minimal separating extension of `K` in `B(x₀, r₀)`. -/
def IsMinSepExt {N : ℕ} (K E : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) : Prop :=
  E ∈ Csep K x₀ r₀ ∧
  r₀ ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (E \ K)).toReal = etaK K x₀ r₀

/-! ### 5. Variational Perimeter, Essential/Reduced Boundary, and Obstacle Class -/

/-- `C¹` compactly supported vector field `φ : ℝ^N → ℝ^N` in `U` with `‖φ‖_∞ ≤ 1`. -/
def IsUnitDivTest {N : ℕ} (U : Set (Euc N)) (φ : Euc N → Euc N) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ x : Euc N, ‖φ x‖ ≤ 1

/-- Divergence `div φ(x) = ∑_i ∂_i φ_i(x)`. -/
noncomputable def divVec {N : ℕ} (φ : Euc N → Euc N) (x : Euc N) : ℝ :=
  ∑ i : Fin N, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- Variational perimeter `P(Q; U) = sup { ∫_{Q ∩ U} div φ : φ ∈ C_c^1(U; ℝ^N), ‖φ‖_∞ ≤ 1 }`. -/
noncomputable def perimeter {N : ℕ} (Q U : Set (Euc N)) : ℝ≥0∞ :=
  ⨆ (φ : Euc N → Euc N) (_ : IsUnitDivTest U φ), ENNReal.ofReal (∫ x in Q ∩ U, divVec φ x)

/-- Lebesgue density `0` of a set `E` at `x`. -/
def HasDensityZero {N : ℕ} (E : Set (Euc N)) (x : Euc N) : Prop :=
  Tendsto (fun r : ℝ => (volume (E ∩ Metric.ball x r)).toReal / (volume (Metric.ball x r)).toReal)
    (𝓝[>] 0) (𝓝 0)

/-- Measure-theoretic essential boundary `∂^e E`. -/
def essentialBoundary {N : ℕ} (E : Set (Euc N)) : Set (Euc N) :=
  { x : Euc N | ¬ HasDensityZero E x ∧ ¬ HasDensityZero Eᶜ x }

/-- Measure-theoretic inner unit normal `ν` of `Q` at `x` (blow-up half-space characterization). -/
def HasInnerUnitNormal {N : ℕ} (Q : Set (Euc N)) (x ν : Euc N) : Prop :=
  ν ∈ Metric.sphere (0 : Euc N) 1 ∧
  HasDensityZero (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν }) x

/-- Reduced boundary `∂^* Q` (points admitting a measure-theoretic inner unit normal). -/
def reducedBoundary {N : ℕ} (Q : Set (Euc N)) : Set (Euc N) :=
  { x : Euc N | ∃ ν : Euc N, HasInnerUnitNormal Q x ν }

/-- Support of the perimeter measure `spt(‖D χ_Q‖) ∩ U`. -/
def sptPerimeter {N : ℕ} (Q U : Set (Euc N)) : Set (Euc N) :=
  { x ∈ U | ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ U → 0 < perimeter Q (Metric.ball x r) }

/-- Caccioppoli obstacle class `O(K; B(x₀, r₀); ν)` of Theorem 3.1. -/
def ObstacleClass {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) :
    Set (Set (Euc N)) :=
  { Q : Set (Euc N) |
      MeasurableSet Q ∧ Q ⊆ Metric.ball x₀ r₀ ∧
      volume (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν \ Q) = 0 ∧
      volume (Q ∩ polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) ν) = 0 }

/-! ### 6. Stopping Time and Bad Mass `m_K` (Section 7) -/

/-- A ball `B(x, t)` is `(τ, τ₁)`-good relative to `(K, E)`. -/
def IsGoodBall {N : ℕ} (K E : Set (Euc N)) (τ τ₁ : ℝ) (x : Euc N) (t : ℝ) : Prop :=
  betaK K x t ≤ τ ∧
  t ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) ((E ∩ Metric.ball x t) \ K)).toReal ≤ τ₁

/-- Stopping-time radius `σ(x)` in `B(x₀, r₀)`. -/
noncomputable def stoppingRadius {N : ℕ} (K E : Set (Euc N)) (τ τ₁ r₀ : ℝ) (x : Euc N) : ℝ :=
  sInf ({ r : ℝ | 0 < r ∧ r ≤ r₀ / 10 ∧
    ∀ t : ℝ, r ≤ t → t ≤ r₀ / 10 → IsGoodBall K E τ τ₁ x t } ∪ {r₀ / 10})

/-- Bad region `R(x₀, r₀)` associated to parameters `(τ, τ₁, M)`. -/
noncomputable def badRegion {N : ℕ} (K E : Set (Euc N)) (τ τ₁ M : ℝ)
    (x₀ : Euc N) (r₀ : ℝ) : Set (Euc N) :=
  Metric.ball x₀ r₀ ∩
    ⋃ (x ∈ K ∩ Metric.ball x₀ (9 * r₀ / 10)) (_ : 0 < stoppingRadius K E τ τ₁ r₀ x),
      Metric.ball x (M * stoppingRadius K E τ τ₁ r₀ x)

/-- Normalized bad mass `m_K(x₀, r₀)` relative to minimal separating extension `E` and
stopping-time parameters `(τ, τ₁, M)`. -/
noncomputable def badMass {N : ℕ} (K E : Set (Euc N)) (τ τ₁ M : ℝ)
    (x₀ : Euc N) (r₀ : ℝ) : ℝ :=
  r₀ ^ (1 - (N : ℤ)) * (hausdorffEuc (N - 1) (K ∩ badRegion K E τ τ₁ M x₀ r₀)).toReal

/-! ### 7. `C^{1,γ}` Graphs, Embedded Hypersurfaces, and `GSBD^2` Strong Representatives -/

/-- Orthogonal projection onto the first `N - 1` Euclidean coordinates. -/
def projHoriz {N : ℕ} (hN : 2 ≤ N) (x : Euc N) : Euc (N - 1) :=
  (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm fun i : Fin (N - 1) =>
    x ⟨i.val, by omega⟩

/-- Last Euclidean coordinate `x_N` (for `N ≥ 2`). -/
def lastCoord {N : ℕ} (hN : 2 ≤ N) (x : Euc N) : ℝ :=
  x ⟨N - 1, by omega⟩

/-- `K ∩ B(x₀, r)` is a `C^{1,γ}` graph over an affine hyperplane through `x₀`:
there exist a Euclidean linear isometry (orthogonal rotation) `Q : ℝ^N ≃ₗᵢ[ℝ] ℝ^N`,
a `C¹` function `g : ℝ^{N-1} → ℝ` whose Fréchet derivative is `γ`-Hölder continuous on
`B^{N-1}(0, r)`, with `g 0 = 0`, such that `K ∩ B(x₀, r)` is precisely the rotated graph
`{ x ∈ B(x₀, r) | (Q (x - x₀))_N = g (projHoriz (Q (x - x₀))) }`. -/
def IsC1AlphaGraph {N : ℕ} (hN : 2 ≤ N) (K : Set (Euc N)) (x₀ : Euc N) (r : ℝ) (γ : ℝ≥0) : Prop :=
  ∃ (Q : Euc N ≃ₗᵢ[ℝ] Euc N) (g : Euc (N - 1) → ℝ) (C : ℝ≥0),
    ContDiff ℝ 1 g ∧
    HolderOnWith C γ (fderiv ℝ g) (Metric.ball (0 : Euc (N - 1)) r) ∧
    g 0 = 0 ∧
    K ∩ Metric.ball x₀ r =
      { x : Euc N | x ∈ Metric.ball x₀ r ∧
          lastCoord hN (Q (x - x₀)) = g (projHoriz hN (Q (x - x₀))) }

/-- `S` is locally an embedded `C^{1,γ}` hypersurface inside open `U ⊆ ℝ^N`:
every point `x ∈ S ∩ U` has a ball `B(x, ρ) ⊆ U` on which `S ∩ B(x, ρ)` is a `C^{1,γ}` graph
over a hyperplane through `x`. -/
def IsEmbeddedC1AlphaHypersurface {N : ℕ} (hN : 2 ≤ N) (S U : Set (Euc N)) (γ : ℝ≥0) : Prop :=
  ∀ x ∈ S ∩ U, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ U ∧ IsC1AlphaGraph hN S x ρ γ

/-- Approximate one-sided limits `u⁺, u⁻` of `u` at `x₀` across hyperplane normal `ν`
(convergence in measure on unit half-balls `B^±(0,1; ν)`). -/
def HasApproxOneSidedLimits {N : ℕ} (u : Euc N → Euc N) (x₀ ν uPos uNeg : Euc N) : Prop :=
  ν ∈ Metric.sphere (0 : Euc N) 1 ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      (volume { y ∈ polarCapPos (0 : Euc N) 1 0 ν | ε < ‖u (x₀ + r • y) - uPos‖ }).toReal)
      (𝓝[>] 0) (𝓝 0)) ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      (volume { y ∈ polarCapNeg (0 : Euc N) 1 0 ν | ε < ‖u (x₀ + r • y) - uNeg‖ }).toReal)
      (𝓝[>] 0) (𝓝 0))

/-- Jump set `J_u ⊆ Ω` (points admitting distinct one-sided approximate limits, `[DM13]`). -/
def JumpSet {N : ℕ} (u : Euc N → Euc N) (Ω : Set (Euc N)) : Set (Euc N) :=
  { x ∈ Ω | ∃ ν uPos uNeg : Euc N, uPos ≠ uNeg ∧ HasApproxOneSidedLimits u x ν uPos uNeg }

/-- Strong representative `(u, K)` of a local `GSBD^2(Ω)` Griffith minimizer
(`K = closure J_u ∩ Ω`, `H^{N-1}(K \ J_u) = 0`, and `(u, K)` is a coral Griffith local minimizer
with `h ≡ 0`, per `[CCI19, CC19, FLS25]`). -/
structure StrongGriffithMinimizer {N : ℕ} (Ω : Set (Euc N)) (CE : ElasticityTensor N)
    extends GriffithAlmostMinimizer Ω CE zeroGauge where
  /-- `K = closure (JumpSet u Ω) ∩ Ω`. -/
  hK_eq_closure_Ju : K = closure (JumpSet u Ω) ∩ Ω
  /-- `H^{N-1}(K \ J_u) = 0`. -/
  hK_diff_Ju_null : hausdorffEuc (N - 1) (K \ JumpSet u Ω) = 0

/-! ### 8. Cited results and assumptions used in their application -/

/-- Deformation competitor `L = f(E)` of `E` in a ball `B(x, r)` (`[LL23, Definition 4.1]`):
`f : ℝ^N → ℝ^N` is Lipschitz, equals the identity outside a compact subset of `B(x, r)`
(`closure { y | f y ≠ y } ⊆ B(x, r)`), maps `E ∩ B(x, r)` into `B(x, r)`, and `L = f '' E`. -/
def IsDeformationCompetitor {N : ℕ} (E L : Set (Euc N)) (x : Euc N) (r : ℝ) : Prop :=
  ∃ (f : Euc N → Euc N) (K_lip : ℝ≥0),
    LipschitzWith K_lip f ∧
    closure { y : Euc N | f y ≠ y } ⊆ Metric.ball x r ∧
    (∀ y ∈ E ∩ Metric.ball x r, f y ∈ Metric.ball x r) ∧
    L = f '' E

/-- Upper and lower polar connected components `Ω^E_±` of `B(x₀, r₀) \ E` containing the
mid-cap anchor points `x₀ ± ((1 + β_E)/2) r₀ ν` (`β_E ≤ 1/2`). -/
noncomputable def polarCompPos {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) :
    Set (Euc N) :=
  connectedComponentIn (Metric.ball x₀ r₀ \ E) (x₀ + (((1 + betaK E x₀ r₀) / 2) * r₀) • ν)

noncomputable def polarCompNeg {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν : Euc N) :
    Set (Euc N) :=
  connectedComponentIn (Metric.ball x₀ r₀ \ E) (x₀ - (((1 + betaK E x₀ r₀) / 2) * r₀) • ν)

/-- Extension tube `W(δ)` and boundary wall set `Z_δ` of `[LL23, Lemma 3.1]` (`U = 10^5`). -/
def geomTube {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (ρ : ℝ) (δ : Euc N → ℝ) : Set (Euc N) :=
  ⋃ x ∈ E ∩ closedBall x₀ ρ, Metric.ball x (δ x / 100000)

def geomTube10 {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (ρ : ℝ) (δ : Euc N → ℝ) : Set (Euc N) :=
  ⋃ x ∈ E ∩ closedBall x₀ ρ, Metric.ball x (10 * (δ x / 100000))

def geomShell {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (ρ : ℝ) (δ : Euc N → ℝ) : Set (Euc N) :=
  Metric.ball x₀ ρ ∩
    ⋃ x ∈ E ∩ closedBall x₀ ρ,
      { y : Euc N | y ∈ Metric.ball x (50 * (δ x / 100000)) ∧
        δ x / 100000 ≤ Metric.infDist y E }

def geomWall {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (ρ : ℝ) (δ : Euc N → ℝ) : Set (Euc N) :=
  ⋃ x ∈ E ∩ closedBall x₀ ρ,
    ⋃ (_ : (Metric.ball x (50 * (δ x / 100000)) ∩ Metric.sphere x₀ ρ).Nonempty),
      Metric.ball x (10 * (δ x / 100000))

/-- **Geometric function** (`[LL23, Definition 2.4]`): a `1`-Lipschitz function `δ : ℝ^N → ℝ`
bounded in `[0, r₀ / 4]` controlling bilateral flatness `β^bil_E(x, r) ≤ τ_LL` at all interior
scales `r ∈ (δ(x), r₀ / 4]` around every `x ∈ E ∩ closedBall x₀ ρ` (for `ρ ∈ [r₀/2, 3r₀/4]`, so
`B(x, r) ⊆ B(x₀, r₀)`). -/
def IsGeometricFunction {N : ℕ} (E : Set (Euc N)) (x₀ : Euc N) (r₀ ρ τ_LL : ℝ)
    (δ : Euc N → ℝ) : Prop :=
  LipschitzWith 1 δ ∧
  (∀ x ∈ E ∩ closedBall x₀ ρ, 0 ≤ δ x ∧ δ x ≤ r₀ / 4) ∧
  (∀ x ∈ E ∩ closedBall x₀ ρ, ∀ r : ℝ, δ x < r → r ≤ r₀ / 4 → betaBil E x r ≤ τ_LL)

/-- Spherical tilt-excess `e(E; x, r, ν) = (1/2) r^{1-N} ∫_{∂^* E ∩ B(x, r)} |ν_E - ν|^2 dH^{N-1}`
using the chosen inner unit normal `ν_E` on `reducedBoundary E`. -/
noncomputable def innerUnitNormal {N : ℕ} (E : Set (Euc N)) (x : Euc N) : Euc N :=
  if h : ∃ ν : Euc N, HasInnerUnitNormal E x ν then Classical.choose h else 0

noncomputable def tiltExcess {N : ℕ} (E : Set (Euc N)) (x : Euc N) (r : ℝ) (ν : Euc N) : ℝ :=
  r ^ (1 - (N : ℤ)) * (1 / 2) *
    ∫ y in reducedBoundary E ∩ Metric.ball x r,
      ‖innerUnitNormal E y - ν‖ ^ 2 ∂hausdorffEuc (N - 1)

/-- Minimal spherical tilt-excess `Exc(E, x, r) = inf_{|ν|=1} e(E; x, r, ν)`. -/
noncomputable def minTiltExcess {N : ℕ} (E : Set (Euc N)) (x : Euc N) (r : ℝ) : ℝ :=
  sInf ((fun ν : Euc N => tiltExcess E x r ν) '' Metric.sphere (0 : Euc N) 1)

/-- Localized `(Λ, R)`-almost-minimality of perimeter on a ball `B(x, R)` (`[GNR22, (1.1)]`),
requiring finite perimeter on `B(x, R)`. -/
def IsLocalPerimeterAlmostMinimizer {N : ℕ} (E : Set (Euc N)) (x : Euc N) (R Λ : ℝ) : Prop :=
  perimeter E (Metric.ball x R) < ⊤ ∧
  ∀ (y : Euc N) (s : ℝ), 0 < s → closedBall y s ⊆ Metric.ball x R →
    ∀ (F : Set (Euc N)), MeasurableSet F → symmDiff F E ⊆ Metric.ball y s →
      perimeter E (Metric.ball x R) ≤
        perimeter F (Metric.ball x R) + ENNReal.ofReal (Λ * s ^ (N - 1))

/-- Gradient vector in `ℝ^d` representing a linear functional `L : ℝ^d →L[ℝ] ℝ`. -/
def gradVec {d : ℕ} (L : Euc d →L[ℝ] ℝ) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i => L (EuclideanSpace.single i 1)

/-- **Analytic and geometric inputs to the regularity argument.**

These hypotheses combine results from the literature with steps of this paper's own proof.
The cited sources include `[CCI19, CC19, FLS25]`, `[AFP00]`, `[Mag12]`, `[Mat95]`, `[DM13]`,
`[CC21]`, `[Rei60, DT12]`, `[LL23]`, `[GNR22]`, `[Gia83]`, `[GM12]`, `[GT01]`.
See the README for the applications assumed here, including the slicing and elasticity steps. -/
structure PublishedExternalInputs (N : ℕ) (hN : 2 ≤ N) (CE : ElasticityTensor N) where
  /-- `[CCI19, CC19, FLS25 Thm 2.3(2)]` / `[LL23 Rmk 2.2]`: Ahlfors regularity & energy bound constants. -/
  C_Ahlf : ℝ
  Cbar_Ahlf : ℝ
  eps_Ahlf : ℝ
  hC_Ahlf : 1 ≤ C_Ahlf
  hCbar_Ahlf : 1 ≤ Cbar_Ahlf
  heps_Ahlf : 0 < eps_Ahlf ∧ eps_Ahlf < 1
  /-- `[CCI19, CC19, FLS25 Thm 2.3(2)]`: Equations `(2.2)` and `(2.3)` for Griffith local almost-minimizers. -/
  ahlfors_regularity : ∀ {Ω : Set (Euc N)} {h : Gauge}
      (M : GriffithAlmostMinimizer Ω CE h) (x : Euc N) (r : ℝ),
      0 < r → Metric.ball x r ⊆ Ω → h.val r ≤ eps_Ahlf →
      omegaU M.u M.K Ω x r ≤ Cbar_Ahlf ∧
      hausdorffEuc (N - 1) (M.K ∩ Metric.ball x r) ≤ ENNReal.ofReal (C_Ahlf * r ^ (N - 1)) ∧
      (x ∈ M.K → C_Ahlf⁻¹ * r ^ (N - 1) ≤ (hausdorffEuc (N - 1) (M.K ∩ Metric.ball x r)).toReal)
  /-- `[LL23 Thm 4.1]`: Universal Allard constants `ε_* ∈ (0, 1)`, `C_* ≥ 1`. -/
  eps_star : ℝ
  C_star : ℝ
  heps_star : 0 < eps_star ∧ eps_star < 1
  hC_star : 1 ≤ C_star
  /-- `[LL23 Lem 4.1]`: Allard–Labourie quasiminimizer compactness for minimal separating sets. -/
  ll23_lemma_4_1 : ∀ (C_ext : ℝ), 1 ≤ C_ext →
      ∀ (ε a : ℝ), 0 < ε → ε ≤ eps_star → 0 < a → a ≤ 1 / 2 →
      ∃ lam : ℝ, 0 < lam ∧
        ∀ (E : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ), 0 < r₀ →
          IsRelClosedIn E (Metric.ball x₀ r₀) →
          x₀ ∈ E → Separates E x₀ r₀ →
          betaBil E x₀ r₀ ≤ ε →
          (∀ x ∈ E, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ Metric.ball x₀ r₀ →
            C_ext⁻¹ * r ^ (N - 1) ≤ (hausdorffEuc (N - 1) (E ∩ Metric.ball x r)).toReal ∧
            (hausdorffEuc (N - 1) (E ∩ Metric.ball x r)).toReal ≤ C_ext * r ^ (N - 1)) →
          (∀ L : Set (Euc N), IsDeformationCompetitor E L x₀ r₀ →
            hausdorffEuc (N - 1) (E ∩ Metric.ball x₀ r₀) ≤
              hausdorffEuc (N - 1) (L ∩ Metric.ball x₀ r₀) +
                ENNReal.ofReal (lam * r₀ ^ (N - 1))) →
          betaBil E x₀ (a * r₀) ≤ 4 * C_star * Real.sqrt a * ε
  /-- `[Rei60, DT12 Thm 1.1]`: Reifenberg Topological Disk bi-Hölder parameterization. -/
  reif_param : ∃ eps_R : ℝ, 0 < eps_R ∧ eps_R < 1 / 1000 ∧
      ∀ (K : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ), 0 < r₀ →
        IsRelClosedIn K (Metric.ball x₀ r₀) → x₀ ∈ K →
        (∀ x ∈ K ∩ Metric.ball x₀ (r₀ / 2), ∀ r : ℝ, 0 < r → r ≤ r₀ / 2 →
          betaBil K x r ≤ eps_R) →
        ∀ ν_P : Euc N, ν_P ∈ Metric.sphere (0 : Euc N) 1 →
          betaBilDir K x₀ (r₀ / 2) ν_P = betaBil K x₀ (r₀ / 2) →
          ∃ Φ : Euc N ≃ₜ Euc N,
            (∀ y : Euc N, ‖Φ y - y‖ ≤ r₀ / 1000) ∧
            K ∩ Metric.ball x₀ (r₀ / 20) = Φ '' hyperplane x₀ ν_P ∩ Metric.ball x₀ (r₀ / 20)
  /-- `[AFP00 Thm 3.61, Prop 3.62]`: Federer finite-perimeter criterion & reduced boundary measure. -/
  afp00_federer_perim : ∀ (Q U : Set (Euc N)), IsOpen U → MeasurableSet Q →
      hausdorffEuc (N - 1) (essentialBoundary Q ∩ U) < ⊤ →
      perimeter Q U = hausdorffEuc (N - 1) (reducedBoundary Q ∩ U) ∧
      hausdorffEuc (N - 1) ((essentialBoundary Q \ reducedBoundary Q) ∩ U) = 0
  /-- `[Mag12 Thm 12.26]`: `BV` / finite-perimeter compactness and lower semicontinuity. -/
  mag12_bv_compactness : ∀ (U : Set (Euc N)) (Q : ℕ → Set (Euc N)) (M : ℝ≥0∞),
      IsOpen U → M < ⊤ →
      (∀ n, MeasurableSet (Q n) ∧ Q n ⊆ U ∧ perimeter (Q n) U ≤ M) →
      ∃ (φ : ℕ → ℕ) (Q_lim : Set (Euc N)), StrictMono φ ∧
        MeasurableSet Q_lim ∧ Q_lim ⊆ U ∧
        (∀ K : Set (Euc N), IsCompact K → K ⊆ U →
          Tendsto (fun n => (volume (symmDiff (Q (φ n)) Q_lim ∩ K)).toReal) atTop (𝓝 0)) ∧
        ∀ V : Set (Euc N), IsOpen V → V ⊆ U →
          perimeter Q_lim V ≤ Filter.liminf (fun n => perimeter (Q (φ n)) V) atTop
  /-- `[Mag12 Prop 12.37]`: Relative isoperimetric inequality on Euclidean balls. -/
  mag12_rel_isop : ∃ c_iso : ℝ, 0 < c_iso ∧
      ∀ (Q : Set (Euc N)) (x : Euc N) (r : ℝ), 0 < r → MeasurableSet Q →
        ENNReal.ofReal (c_iso *
          (min (volume (Q ∩ Metric.ball x r)).toReal
               (volume (Metric.ball x r \ Q)).toReal) ^ (((N : ℝ) - 1) / (N : ℝ))) ≤
          perimeter Q (Metric.ball x r)
  /-- `[AFP00 Thm 3.9, Thm 3.77, Thm 3.88]`: Generic one-sided `{0, 1}`-valued `BV` traces
  `bvTracePos a Q`, `bvTraceNeg a Q : Euc N → Bool` on any flat horizontal disk
  `F_a = B_1 ∩ {x_N = a}` (`|a| < 1`) for finite-perimeter sets `Q ⊆ B_1`:
  (1) `bvTracePos a Q` (resp. `bvTraceNeg a Q`) depends only on `Q ∩ {x_N > a}` (resp. `Q ∩ {x_N < a}`),
      equals `true` on `{x_N > a}` (resp. `{x_N < a}`), `false` on `∅`, and complements under
      `D^±_a \ Q`;
  (2) (`[AFP00 Thm 3.77]`) for `H^{N-1}`-a.e. `x ∈ F_a`, `x ∈ ∂^* Q ↔ bvTracePos a Q x ≠ bvTraceNeg a Q x`;
  (3) (`[AFP00 Thm 3.9, Thm 3.88]`) strict-approximation trace continuity on `D^+_a` and `D^-_a`:
      if a finite-perimeter set `A ⊆ D^+_a` misses an anchor ball `B(p0, c) ⊆ D^+_a` and every
      smooth `u_j` vanishing on `B(p0, 3c/4)` satisfies `∫_{F_a} |u_j| ≤ C_trace ∫_{D^+_a} ‖∇ u_j‖`,
      then `H^{N-1}({x ∈ F_a | bvTracePos a A x = true}) ≤ C_trace * P(A; D^+_a)` (and symmetrically
      on `D^-_a`). -/
  bvTracePos : ℝ → Set (Euc N) → Euc N → Bool
  bvTraceNeg : ℝ → Set (Euc N) → Euc N → Bool
  afp00_bv_trace_measurable : ∀ (a : ℝ) (Q : Set (Euc N)),
      Measurable (bvTracePos a Q) ∧ Measurable (bvTraceNeg a Q)
  afp00_bv_trace_local_pos : ∀ (a : ℝ) (Q₁ Q₂ : Set (Euc N)), |a| < 1 →
      MeasurableSet Q₁ → MeasurableSet Q₂ →
      (∃ δ : ℝ, 0 < δ ∧
        Q₁ ∩ { y | a < inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ∧
                   inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) < a + δ } =
        Q₂ ∩ { y | a < inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ∧
                   inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) < a + δ }) →
      ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict
          (Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) = a }),
        bvTracePos a Q₁ x = bvTracePos a Q₂ x
  afp00_bv_trace_local_neg : ∀ (a : ℝ) (Q₁ Q₂ : Set (Euc N)), |a| < 1 →
      MeasurableSet Q₁ → MeasurableSet Q₂ →
      (∃ δ : ℝ, 0 < δ ∧
        Q₁ ∩ { y | a - δ < inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ∧
                   inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) < a } =
        Q₂ ∩ { y | a - δ < inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) ∧
                   inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) < a }) →
      ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict
          (Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) = a }),
        bvTraceNeg a Q₁ x = bvTraceNeg a Q₂ x
  afp00_bv_trace_const : ∀ (a : ℝ), |a| < 1 →
      let ν := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
      let Fa := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = a }
      (∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fa,
        bvTracePos a (Metric.ball 0 1 ∩ { y | a < inner ℝ y ν }) x = true ∧
        bvTracePos a ∅ x = false ∧
        bvTraceNeg a (Metric.ball 0 1 ∩ { y | inner ℝ y ν < a }) x = true ∧
        bvTraceNeg a ∅ x = false)
  afp00_bv_trace_compl : ∀ (a : ℝ) (Q : Set (Euc N)), |a| < 1 →
      MeasurableSet Q → Q ⊆ Metric.ball (0 : Euc N) 1 →
      let ν := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
      let Fa := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = a }
      (∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fa,
        bvTracePos a ((Metric.ball 0 1 ∩ { y | a < inner ℝ y ν }) \ Q) x = !(bvTracePos a Q x))
  afp00_bv_trace_jump : ∀ (a : ℝ) (Q : Set (Euc N)), |a| < 1 →
      MeasurableSet Q → Q ⊆ Metric.ball (0 : Euc N) 1 →
      perimeter Q (Metric.ball (0 : Euc N) 1) < ⊤ →
      let ν := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
      let Fa := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = a }
      ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fa,
        (x ∈ reducedBoundary Q ↔ bvTracePos a Q x ≠ bvTraceNeg a Q x)
  afp00_bv_trace_strict_pos : ∀ (a s c : ℝ) (A : Set (Euc N)),
      |a| < 1 → a < s → 0 < c → s + c ≤ 1 → a + c ≤ s →
      let ν := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
      let Dp := Metric.ball (0 : Euc N) 1 ∩ { y | a < inner ℝ y ν }
      let Fa := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = a }
      MeasurableSet A → A ⊆ Dp → perimeter A Dp < ⊤ →
      Disjoint (Metric.ball (s • ν) c) A →
      ∀ C_trace : ℝ, 0 ≤ C_trace →
        (∀ u_j : Euc N → ℝ, ContDiff ℝ ∞ u_j →
          (∀ x ∈ Metric.ball (s • ν) (3 * c / 4), u_j x = 0) →
          IntegrableOn (fun x => ‖fderiv ℝ u_j x‖) Dp volume →
          (∫ x in Fa, |u_j x| ∂hausdorffEuc (N - 1)) ≤ C_trace * ∫ x in Dp, ‖fderiv ℝ u_j x‖) →
        hausdorffEuc (N - 1) { x ∈ Fa | bvTracePos a A x = true } ≤
          ENNReal.ofReal C_trace * perimeter A Dp
  afp00_bv_trace_strict_neg : ∀ (a s c : ℝ) (A : Set (Euc N)),
      |a| < 1 → -s < a → 0 < c → s + c ≤ 1 → -s + c ≤ a →
      let ν := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
      let Dm := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν < a }
      let Fa := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = a }
      MeasurableSet A → A ⊆ Dm → perimeter A Dm < ⊤ →
      Disjoint (Metric.ball ((-s) • ν) c) A →
      ∀ C_trace : ℝ, 0 ≤ C_trace →
        (∀ u_j : Euc N → ℝ, ContDiff ℝ ∞ u_j →
          (∀ x ∈ Metric.ball ((-s) • ν) (3 * c / 4), u_j x = 0) →
          IntegrableOn (fun x => ‖fderiv ℝ u_j x‖) Dm volume →
          (∫ x in Fa, |u_j x| ∂hausdorffEuc (N - 1)) ≤ C_trace * ∫ x in Dm, ‖fderiv ℝ u_j x‖) →
        hausdorffEuc (N - 1) { x ∈ Fa | bvTraceNeg a A x = true } ≤
          ENNReal.ofReal C_trace * perimeter A Dm
  /-- Korn–Poincaré inequality on uniformly Lipschitz polar caps `D^±_{β r}(x₀, r; ν)` (`β ≤ 1/2`). -/
  korn_poincare_cap : ∃ C_KP : ℝ, 0 < C_KP ∧
      ∀ {Ω : Set (Euc N)} (u : Euc N → Euc N) (K : Set (Euc N))
        (x₀ ν : Euc N) (r β : ℝ),
        0 < r → 0 ≤ β → β ≤ 1 / 2 → Metric.ball x₀ r ⊆ Ω →
        ν ∈ Metric.sphere (0 : Euc N) 1 →
        InW12Loc u (Ω \ K) →
        (∀ y ∈ K ∩ Metric.ball x₀ r, |inner ℝ (y - x₀) ν| ≤ β * r) →
        IntegrableOn (fun y => frobNormSq (symGrad u (Ω \ K) y)) (Metric.ball x₀ r \ K) volume →
        let Dp := polarCapPos x₀ r (β * r) ν
        let Dm := polarCapNeg x₀ r (β * r) ν
        let ap := meanRigidMotion u (Ω \ K) Dp
        let am := meanRigidMotion u (Ω \ K) Dm
        IntegrableOn (fun y => ‖u y - ap.eval y‖ ^ 2) Dp volume ∧
        IntegrableOn (fun y => ‖u y - am.eval y‖ ^ 2) Dm volume ∧
        (∫ y in Dp, ‖u y - ap.eval y‖ ^ 2) ≤ C_KP * r ^ 2 * ∫ y in Dp, frobNormSq (symGrad u (Ω \ K) y) ∧
        (∫ y in Dm, ‖u y - am.eval y‖ ^ 2) ≤ C_KP * r ^ 2 * ∫ y in Dm, frobNormSq (symGrad u (Ω \ K) y)
  /-- `[AFP00 Thm 2.22]` + `[DM13 Thm 6.2]`: For a strong Griffith minimizer `(u, K)`, at `H^{N-1}`-a.e.
  `x₀ ∈ K`: (a) `K` has an approximate tangent hyperplane `x₀ + ν^⊥` (meaning the off-slab measure
  `r^{1-N} H^{N-1}(K ∩ B(x₀, r) ∩ {|(x - x₀)·ν| > ε r}) → 0` for every `ε > 0`);
  (b) Besicovitch differentiation gives `ω_u(x₀, r) → 0`; and
  (c) `u` admits distinct one-sided approximate limits `u⁺(x₀) ≠ u⁻(x₀)` across `ν`. -/
  dm13_afp00_ae_tangent_jump : ∀ {Ω : Set (Euc N)} (M : StrongGriffithMinimizer Ω CE),
      ∃ Z : Set (Euc N), Z ⊆ M.K ∧ hausdorffEuc (N - 1) Z = 0 ∧
        ∀ x₀ ∈ M.K \ Z,
          Tendsto (fun r : ℝ => omegaU M.u M.K Ω x₀ r) (𝓝[>] 0) (𝓝 0) ∧
          ∃ ν uPos uNeg : Euc N, uPos ≠ uNeg ∧
            HasApproxOneSidedLimits M.u x₀ ν uPos uNeg ∧
            ∀ ε : ℝ, 0 < ε →
              Tendsto (fun r : ℝ => r ^ (1 - (N : ℤ)) *
                (hausdorffEuc (N - 1)
                  (M.K ∩ Metric.ball x₀ r ∩ { x | ε * r < |inner ℝ (x - x₀) ν| })).toReal)
                (𝓝[>] 0) (𝓝 0)
  /-- `[LL23 Rmk 2.8]`: Separation of a ball `B(x₀, r₀)` is independent of the choice of optimal
  hyperplane `ν ∈ P_opt(E; x₀, r₀)`. -/
  ll23_sep_opt_indep : ∀ (E : Set (Euc N)) (x₀ : Euc N) (r₀ : ℝ) (ν₁ ν₂ : Euc N),
      0 < r₀ → IsRelClosedIn E (Metric.ball x₀ r₀) →
      SeparatesWith E x₀ r₀ ν₁ → IsOptimalNormal E x₀ r₀ ν₂ →
      SeparatesWith E x₀ r₀ ν₂
  /-- `[LL23 Lem 2.1]`: Unilateral strip-containment separation on smaller balls (`β_E ≤ γ / 4`). -/
  ll23_lemma_2_1 : ∀ (E : Set (Euc N)) (x₀ x : Euc N) (r₀ γ : ℝ),
      0 < r₀ → 0 < γ → IsRelClosedIn E (Metric.ball x₀ r₀) →
      x₀ ∈ E → x ∈ E ∩ Metric.ball x₀ r₀ →
      Metric.ball x (γ * r₀) ⊆ Metric.ball x₀ r₀ →
      Separates E x₀ r₀ → betaK E x₀ r₀ ≤ γ / 4 →
      Separates E x (γ * r₀)
  /-- `[LL23 Lem 3.1, Rmk 3.1–3.2, Lem 3.3]`: `N`-dimensional `LD` Extension Lemma for a separating
  set `E ⊆ B(x₀, r₀)` equipped with a geometric function `δ` of tolerance `τ_LL ≤ 10^{-8}` on
  `closedBall x₀ ρ` (`ρ ∈ [r₀/2, 3r₀/4]`, `U = 10^5`). -/
  C_LL_ext : ℝ
  hC_LL_ext : 1 ≤ C_LL_ext
  ll23_extension_lemma : ∀ (E : Set (Euc N)) (x₀ ν : Euc N) (r₀ ρ τ_LL : ℝ)
      (δ : Euc N → ℝ) (u : Euc N → Euc N),
      0 < r₀ → r₀ / 2 ≤ ρ → ρ ≤ 3 * r₀ / 4 → 0 < τ_LL → τ_LL ≤ 10 ^ (-8 : ℤ) →
      IsRelClosedIn E (Metric.ball x₀ r₀) → x₀ ∈ E → SeparatesWith E x₀ r₀ ν →
      8 * betaBil E x₀ r₀ ≤ τ_LL →
      IsGeometricFunction E x₀ r₀ ρ τ_LL δ →
      InLD u (Metric.ball x₀ r₀ \ E) →
      let Ωp := polarCompPos E x₀ r₀ ν
      let Ωm := polarCompNeg E x₀ r₀ ν
      let W := geomTube E x₀ ρ δ
      let W10 := geomTube10 E x₀ ρ δ
      let Z := geomWall E x₀ ρ δ
      let Dshell := geomShell E x₀ ρ δ
      Metric.ball x₀ ρ \ (E ∪ Ωp ∪ Ωm) ⊆ (⋃ x ∈ E ∩ closedBall x₀ ρ, Metric.ball x (2 * δ x)) ∧
      ∃ (vp vm : Euc N → Euc N),
        InW12Loc vp (Ωp ∪ W) ∧ InW12Loc vm (Ωm ∪ W) ∧
        (∀ᵐ y ∂(volume.restrict (Ωp \ (W10 ∪ Z))), vp y = u y) ∧
        (∀ᵐ y ∂(volume.restrict (Ωm \ (W10 ∪ Z))), vm y = u y) ∧
        IntegrableOn (fun y => frobNormSq (symGrad vp (Ωp ∪ W) y)) ((Ωp ∪ W) \ Z) volume ∧
        IntegrableOn (fun y => frobNormSq (symGrad vm (Ωm ∪ W) y)) ((Ωm ∪ W) \ Z) volume ∧
        (∫ y in (Ωp ∪ W) \ Z, frobNormSq (symGrad vp (Ωp ∪ W) y)) +
        (∫ y in (Ωm ∪ W) \ Z, frobNormSq (symGrad vm (Ωm ∪ W) y)) ≤
          C_LL_ext * ∫ y in Metric.ball x₀ r₀ \ E, frobNormSq (symGrad u (Metric.ball x₀ r₀ \ E) y) ∧
        (∫ y in ((Ωp ∪ W) ∩ W10) \ Z, frobNormSq (symGrad vp (Ωp ∪ W) y)) +
        (∫ y in ((Ωm ∪ W) ∩ W10) \ Z, frobNormSq (symGrad vm (Ωm ∪ W) y)) ≤
          C_LL_ext * ∫ y in Dshell \ E, frobNormSq (symGrad u (Metric.ball x₀ r₀ \ E) y)
  /-- `[LL23 Rmk 4.1]`: Borsuk's map theorem stability of separation under Lipschitz deformation
  competitors `L = f(E)` supported inside an open set `D ⊆ B(x₀, r₀/2)`, with segment avoidance
  `[y, f(y)] ⊆ D` for every moved point `y ∈ E`. -/
  ll23_borsuk_sep : ∀ (E D : Set (Euc N)) (x₀ ν : Euc N) (r₀ : ℝ)
      (f : Euc N → Euc N) (K_lip : ℝ≥0),
      0 < r₀ → IsRelClosedIn E (Metric.ball x₀ r₀) → SeparatesWith E x₀ r₀ ν →
      IsOpen D → D ⊆ Metric.ball x₀ (r₀ / 2) →
      LipschitzWith K_lip f → closure { y : Euc N | f y ≠ y } ⊆ D →
      (∀ y ∈ E ∩ D, f y ∈ D) →
      (∀ y ∈ E, f y ≠ y → ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • y + t • f y ∈ D) →
      ∀ p ∈ polarCompPos E x₀ r₀ ν \ D, ∀ q ∈ polarCompNeg E x₀ r₀ ν \ D,
        ¬ JoinedIn (Metric.ball x₀ r₀ \ (f '' E)) p q
  /-- `[Mat95 Thm 15.6, Thm 18.1(2)]` + `[AFP00 Thm 2.91]`: Decomposition of a Borel set `K ⊆ B_1`
  with finite `H^{N-1}`-measure into its countably rectifiable part `K_rect` (with measurable
  approximate unit normal `ν_K` satisfying the oblique-projection area formula) and purely
  unrectifiable part `K_unrect` (whose oblique projection `π_w(K_unrect)` is `L^{N-1}`-null for
  a.e. `w ∈ B^{N-1}(0, 1/4)`). -/
  mat95_besicovitch_federer : ∀ (K : Set (Euc N)),
      MeasurableSet K → K ⊆ Metric.ball (0 : Euc N) 1 → hausdorffEuc (N - 1) K < ⊤ →
      ∃ (K_rect K_unrect : Set (Euc N)) (ν_K : Euc N → Euc N),
        MeasurableSet K_rect ∧ MeasurableSet K_unrect ∧
        Disjoint K_rect K_unrect ∧ K = K_rect ∪ K_unrect ∧
        Measurable ν_K ∧ (∀ x ∈ K_rect, ‖ν_K x‖ = 1) ∧
        (∀ᵐ w ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) (1 / 4))),
          volume ((fun x : Euc N => projHoriz hN x - (lastCoord hN x) • w) '' K_unrect) = 0) ∧
        ∀ w ∈ Metric.ball (0 : Euc (N - 1)) (1 / 4),
          let dir : Euc N := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
            if h : i.val < N - 1 then w ⟨i.val, h⟩ else 1
          (∫⁻ y : Euc (N - 1),
            hausdorffEuc 0 { x ∈ K_rect | projHoriz hN x - (lastCoord hN x) • w = y }) =
          ∫⁻ x in K_rect, ENNReal.ofReal |inner ℝ (ν_K x) dir| ∂hausdorffEuc (N - 1)
  /-- `[Mag12 Thm 13.8]`: Strict smooth approximation of a finite-perimeter set `F` on a ball
  `B(z, 2r)` yielding smooth open sets `F_j` and a good sphere radius `s ∈ (r, 2r)` with
  transverse boundary intersection and `L^1(∂B(z, s))` trace convergence. -/
  mag12_smooth_approx : ∀ (Ωp F K : Set (Euc N)) (z : Euc N) (r : ℝ),
      0 < r → MeasurableSet Ωp → MeasurableSet F →
      symmDiff F Ωp ⊆ Metric.ball z r →
      perimeter F (Metric.ball z (2 * r)) < ⊤ →
      hausdorffEuc (N - 1) (K ∩ Metric.ball z (2 * r)) < ⊤ →
      ∃ (s : ℝ) (F_j : ℕ → Set (Euc N)),
        r < s ∧ s < 2 * r ∧
        hausdorffEuc (N - 1) (K ∩ Metric.sphere z s) = 0 ∧
        (∀ j, IsOpen (F_j j) ∧
          hausdorffEuc (N - 1) (frontier (F_j j) ∩ Metric.sphere z s) = 0 ∧
          perimeter (F_j j) (Metric.ball z s) = hausdorffEuc (N - 1) (frontier (F_j j) ∩ Metric.ball z s)) ∧
        Tendsto (fun j => perimeter (F_j j) (Metric.ball z s)) atTop
          (𝓝 (perimeter F (Metric.ball z s))) ∧
        Tendsto (fun j => hausdorffEuc (N - 1)
          ((Metric.sphere z s \ K) ∩ symmDiff (F_j j) Ωp)) atTop (𝓝 0)
  /-- `[GNR22 Prop 3.1, Lem 4.6, (4.14)]`: Localized isotropic (`ℓ = 0`) perimeter almost-minimizer
  tilt-excess decay on balls `B(x, 2r) ⊆ B_1`, with `C_gnr ≥ 1` independent of `θ_t`. -/
  C_gnr : ℝ
  hC_gnr : 1 ≤ C_gnr
  gnr22_tilt_decay : ∀ (θ_t : ℝ), 0 < θ_t → θ_t < 1 / 4 →
      ∃ (ε_it C_θ : ℝ), 0 < ε_it ∧ 1 ≤ C_θ ∧
        ∀ (E : Set (Euc N)) (x : Euc N) (r Λ_r : ℝ),
          0 < r → 0 ≤ Λ_r → Metric.ball x (2 * r) ⊆ Metric.ball (0 : Euc N) 1 →
          MeasurableSet E → x ∈ sptPerimeter E (Metric.ball 0 1) →
          IsLocalPerimeterAlmostMinimizer E x (2 * r) Λ_r →
          minTiltExcess E x r + Λ_r ≤ ε_it →
          minTiltExcess E x (θ_t * r) ≤ C_gnr * θ_t ^ 2 * minTiltExcess E x r + C_θ * Λ_r
  /-- `[AFP00]` Rademacher + Lebesgue differentiation for Lipschitz epigraphs with Hölder normal:
  if `g : ℝ^{N-1} → ℝ` is `1/4`-Lipschitz on `D_r` with `g 0 = 0`, its epigraph `E` has reduced
  boundary `graph g`, and its unit normal field `ν` on `graph g` is `γ`-Hölder with `ν_N ≥ 19/20`,
  then `g ∈ C^{1, γ}(D_r)` (`ContDiff ℝ 1 g` and `fderiv ℝ g` is `γ`-Hölder on `D_r`). -/
  afp00_lipschitz_holder_normal_c1alpha : ∀ (g : Euc (N - 1) → ℝ) (ν_f : Euc (N - 1) → Euc N)
      (r : ℝ) (γ C_ν : ℝ≥0),
      0 < r → 0 < γ → g 0 = 0 →
      LipschitzOnWith (1 / 4 : ℝ≥0) g (Metric.ball 0 r) →
      HolderOnWith C_ν γ ν_f (Metric.ball 0 r) →
      (∀ y ∈ Metric.ball 0 r, ‖ν_f y‖ = 1 ∧ 19 / 20 ≤ lastCoord hN (ν_f y)) →
      (∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Euc (N - 1)) r)),
        HasInnerUnitNormal { x : Euc N | g (projHoriz hN x) < lastCoord hN x }
          ((EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
            if h : i.val < N - 1 then y ⟨i.val, h⟩ else g y) (ν_f y)) →
      ∃ (g_ext : Euc (N - 1) → ℝ) (C_g : ℝ≥0),
        (∀ y ∈ Metric.ball (0 : Euc (N - 1)) r, g_ext y = g y) ∧
        ContDiff ℝ 1 g_ext ∧ HolderOnWith C_g γ (fderiv ℝ g_ext) (Metric.ball 0 r)
  /-- `[GM12 Thm 4.11 & Rmk 4.13]`: Higher regularity for weak traction-free solutions of the
  constant-coefficient linear elasticity system on any rotated flat slit ball
  `B_1 \ { (Q x)_N = 0 }` (`Q ∈ O(N)`). -/
  C_gm12 : ℝ
  hC_gm12 : 1 ≤ C_gm12
  gm12_flat_slit_elasticity : ∀ (Q : Euc N ≃ₗᵢ[ℝ] Euc N) (u : Euc N → Euc N),
      let P0 := { x : Euc N | lastCoord hN (Q x) = 0 }
      InLD u (Metric.ball (0 : Euc N) 1 \ P0) →
      (∀ φ : Euc N → Euc N, InW12Loc φ (Metric.ball 0 1 \ P0) →
        (∀ x, x ∉ Metric.ball 0 (9 / 10) → φ x = 0) →
        IntegrableOn (fun x => frobNormSq (symGrad φ (Metric.ball 0 1 \ P0) x))
          (Metric.ball 0 1 \ P0) volume →
        (∫ x in Metric.ball 0 1 \ P0,
          frobInner (CE.toLinearMap (symGrad u (Metric.ball 0 1 \ P0) x))
            (symGrad φ (Metric.ball 0 1 \ P0) x)) = 0) →
      ∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
        (∫ x in Metric.ball (0 : Euc N) b \ P0, frobNormSq (symGrad u (Metric.ball 0 1 \ P0) x)) ≤
          C_gm12 * unitBallVol N * b ^ N *
            ∫ x in Metric.ball (0 : Euc N) 1 \ P0, frobNormSq (symGrad u (Metric.ball 0 1 \ P0) x)
  /-- `[Gia83 Ch. III, Thm 1.2]`: Campanato-to-Hölder isomorphism on Euclidean balls in `ℝ^{N-1}`:
  a continuous map `F` satisfying uniform Campanato mean-oscillation decay of order `(N - 1) + 2β`
  (`0 < β < 1`) on sub-balls of `B(0, r)` is `β`-Hölder continuous on `B(0, r / 4)`. -/
  gia83_campanato_holder : ∀ (F : Euc (N - 1) → (Euc (N - 1) →L[ℝ] ℝ)) (r M : ℝ) (β : ℝ≥0),
      0 < r → 0 ≤ M → 0 < β → (β : ℝ) < 1 →
      ContinuousOn F (Metric.ball (0 : Euc (N - 1)) r) →
      (∀ y ∈ Metric.ball (0 : Euc (N - 1)) (r / 2), ∀ s : ℝ, 0 < s → s ≤ r / 4 →
        let avg := (volume (Metric.ball y s)).toReal⁻¹ • ∫ z in Metric.ball y s, F z
        (∫ z in Metric.ball y s, ‖F z - avg‖ ^ 2) ≤ M * s ^ (((N - 1 : ℕ) : ℝ) + 2 * (β : ℝ))) →
      ∃ C_H : ℝ≥0, HolderOnWith C_H β F (Metric.ball (0 : Euc (N - 1)) (r / 4))
  /-- `[Gia83 Ch. III]` + `[GM12 Thm 5.19]`: Boundary gradient bound for weak traction-free
  solutions of constant-coefficient linear elasticity on a rotated `C^{1,γ}` graph half-domain
  `U^+ = { x ∈ B(0, ρ) : (Q x)_N > g((Q x)') }` (`Q ∈ O(N)`, `‖∇g‖ ≤ 1/4`). -/
  gm12_c1gamma_elastic_boundary_grad_bound : ∀ (Q : Euc N ≃ₗᵢ[ℝ] Euc N)
      (g : Euc (N - 1) → ℝ) (ρ : ℝ) (γ C_g : ℝ≥0)
      (u : Euc N → Euc N),
      0 < ρ → 0 < γ → (γ : ℝ) < 1 / 2 →
      ContDiff ℝ 1 g → g 0 = 0 →
      HolderOnWith C_g γ (fderiv ℝ g) (Metric.ball (0 : Euc (N - 1)) ρ) →
      (∀ y' ∈ Metric.ball (0 : Euc (N - 1)) ρ, ‖fderiv ℝ g y'‖ ≤ 1 / 4) →
      (let U_plus := { x : Euc N | x ∈ Metric.ball (0 : Euc N) ρ ∧
        g (projHoriz hN (Q x)) < lastCoord hN (Q x) }
      InLD u U_plus →
      (∀ φ : Euc N → Euc N, InW12Loc φ U_plus →
        (∀ x, x ∉ Metric.ball (0 : Euc N) (3 * ρ / 4) → φ x = 0) →
        IntegrableOn (fun x => frobNormSq (symGrad φ U_plus x)) U_plus volume →
        (∫ x in U_plus, frobInner (CE.toLinearMap (symGrad u U_plus x)) (symGrad φ U_plus x)) = 0) →
      ∃ (ρ₁ M_grad : ℝ), 0 < ρ₁ ∧ ρ₁ ≤ ρ / 4 ∧ 0 ≤ M_grad ∧
        ∀ᵐ x ∂(volume.restrict (U_plus ∩ Metric.ball (0 : Euc N) ρ₁)),
          frobNormSq (symGrad u U_plus x) ≤ M_grad)
    /-- `[GT01 Thm 8.34]` + `[GM12 Thm 5.19]`: Constant-coefficient elliptic Dirichlet solver for
  the frozen area-functional operator `div(D²A(p_*) ∇h₀) = 0` on a ball `D(x', r)` with `C^{1,γ}`
  boundary data `g`, supplying boundary Schauder bounds, weak orthogonality, frozen Dirichlet
  minimality, and constant-coefficient Campanato decay. -/
  C_camp_area : ℝ
  hC_camp_area : 1 ≤ C_camp_area
  gt01_frozen_area_dirichlet : ∀ (g : Euc (N - 1) → ℝ) (ρ : ℝ) (γ C_g : ℝ≥0),
      0 < ρ → 0 < γ → (γ : ℝ) < 1 / 2 →
      ContDiff ℝ 1 g → g 0 = 0 →
      HolderOnWith C_g γ (fderiv ℝ g) (Metric.ball (0 : Euc (N - 1)) ρ) →
      (∀ y' ∈ Metric.ball (0 : Euc (N - 1)) ρ, ‖fderiv ℝ g y'‖ ≤ 1 / 4) →
      ∃ C_s : ℝ, 1 ≤ C_s ∧
        ∀ (x' : Euc (N - 1)) (r : ℝ), 0 < r → Metric.ball x' (2 * r) ⊆ Metric.ball (0 : Euc (N - 1)) ρ →
          let pStar : Euc (N - 1) →L[ℝ] ℝ :=
            (volume (Metric.ball x' r)).toReal⁻¹ • ∫ y' in Metric.ball x' r, fderiv ℝ g y'
          ∃ h₀ : Euc (N - 1) → ℝ,
            Continuous h₀ ∧ ContDiffOn ℝ 1 h₀ (Metric.ball x' r) ∧
            (∀ y', y' ∉ Metric.ball x' r → h₀ y' = g y') ∧
            (∀ y' ∈ Metric.ball x' r,
              |h₀ y' - g y'| ≤ C_s * r ^ (1 + (γ : ℝ)) ∧
              ‖fderiv ℝ h₀ y' - pStar‖ ≤ C_s * r ^ (γ : ℝ)) ∧
            -- First-order and second-order Euler–Lagrange orthogonality at p_*
            (∫ y' in Metric.ball x' r,
              (Real.sqrt (1 + ‖gradVec pStar‖ ^ 2))⁻¹ *
                inner ℝ (gradVec pStar) (gradVec (fderiv ℝ g y' - fderiv ℝ h₀ y'))) = 0 ∧
            (∫ y' in Metric.ball x' r,
              let v := gradVec pStar
              let d1 := gradVec (fderiv ℝ h₀ y' - pStar)
              let d2 := gradVec (fderiv ℝ g y' - fderiv ℝ h₀ y')
              (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ * inner ℝ d1 d2 -
              (Real.sqrt (1 + ‖v‖ ^ 2)) ^ (-3 : ℤ) * (inner ℝ v d1) * (inner ℝ v d2)) = 0 ∧
            -- Frozen Dirichlet energy minimality
            (∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - pStar‖ ^ 2) ≤
              C_s * ∫ y' in Metric.ball x' r, ‖fderiv ℝ g y' - pStar‖ ^ 2 ∧
            -- Constant-coefficient Campanato decay on concentric sub-balls
            (∀ s : ℝ, 0 < s → s ≤ r →
              let avg_s := (volume (Metric.ball x' s)).toReal⁻¹ • ∫ y' in Metric.ball x' s, fderiv ℝ h₀ y'
              let avg_r := (volume (Metric.ball x' r)).toReal⁻¹ • ∫ y' in Metric.ball x' r, fderiv ℝ h₀ y'
              (∫ y' in Metric.ball x' s, ‖fderiv ℝ h₀ y' - avg_s‖ ^ 2) ≤
                C_camp_area * (s / r) ^ (N + 1) *
                  ∫ y' in Metric.ball x' r, ‖fderiv ℝ h₀ y' - avg_r‖ ^ 2)
  /-- `[Mag12 §14.1]`: Area formula for `C^1` epigraph perturbations supported on `D(x', r)`:
  replacing `g` by `h₀` on `D(x', r)` (with both graphs staying inside `|z - g(x')| < r`) changes
  the epigraph perimeter on `B((x', g(x')), 3r)` by the difference of area integrals `∫ √(1 + |∇·|^2)`. -/
  mag12_epigraph_area_diff : ∀ (g h₀ : Euc (N - 1) → ℝ) (x' : Euc (N - 1)) (r : ℝ),
      0 < r → ContDiff ℝ 1 g → Continuous h₀ → ContDiffOn ℝ 1 h₀ (Metric.ball x' r) →
      (∀ y', y' ∉ Metric.ball x' r → h₀ y' = g y') →
      (∀ y' ∈ Metric.ball x' r, |g y' - g x'| < r ∧ |h₀ y' - g x'| < r ∧
        ‖fderiv ℝ g y'‖ ≤ 1 ∧ ‖fderiv ℝ h₀ y'‖ ≤ 1) →
      (let x0 : Euc N := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i : Fin N =>
          if h : i.val < N - 1 then x' ⟨i.val, h⟩ else g x'
       let Eg := { y : Euc N | g (projHoriz hN y) < lastCoord hN y }
       let Eh := { y : Euc N | h₀ (projHoriz hN y) < lastCoord hN y }
       closure (symmDiff Eh Eg) ⊆ Metric.ball x0 (3 * r) ∧
       perimeter Eg (Metric.ball x0 (3 * r)) < ⊤ ∧
       perimeter Eh (Metric.ball x0 (3 * r)) < ⊤ ∧
       perimeter Eg (Metric.ball x0 (3 * r)) +
         ENNReal.ofReal (∫ y' in Metric.ball x' r, Real.sqrt (1 + ‖fderiv ℝ h₀ y'‖ ^ 2)) =
       perimeter Eh (Metric.ball x0 (3 * r)) +
         ENNReal.ofReal (∫ y' in Metric.ball x' r, Real.sqrt (1 + ‖fderiv ℝ g y'‖ ^ 2)))
  /-- `[AFP00 Thm 3.59, Thm 3.61]`: De Giorgi structure theorem for sets of finite perimeter
  (converse of `afp00_federer_perim`): finite perimeter equals `H^{N-1}` on the reduced boundary. -/
  afp00_degiorgi_perim : ∀ (Q U : Set (Euc N)), IsOpen U → MeasurableSet Q →
      perimeter Q U < ⊤ →
      perimeter Q U = hausdorffEuc (N - 1) (reducedBoundary Q ∩ U)
  /-- `[AFP00 Prop 2.49]`: Euclidean normalization of `H^{N-1}` on `(N-1)`-dimensional hyperplane
  disks and `(N-1)`-spheres of radius `r > 0`. -/
  afp00_hausdorff_disk_sphere : ∀ (x₀ ν : Euc N) (r : ℝ), 0 < r →
      ν ∈ Metric.sphere (0 : Euc N) 1 →
      hausdorffEuc (N - 1) (hyperplane x₀ ν ∩ Metric.ball x₀ r) =
        ENNReal.ofReal (unitBallVol (N - 1) * r ^ (N - 1)) ∧
      hausdorffEuc (N - 1) (Metric.sphere x₀ r) =
        ENNReal.ofReal (unitSphereArea N * r ^ (N - 1))
  /-- `[Mag12 Prop 12.19]`: Constancy theorem — a measurable set of zero perimeter on a connected
  open set `V` is either `L^N`-null or `L^N`-conull on `V`. -/
  mag12_zero_perim_const : ∀ (Q V : Set (Euc N)), IsOpen V → IsConnected V → MeasurableSet Q →
      perimeter Q V = 0 → volume (Q ∩ V) = 0 ∨ volume (V \ Q) = 0
  /-- `[Mag12 Thm 13.1, Lem 15.12, Thm 16.3]`: Spherical coarea and inward/outward ball-competitor
  perimeter bounds on `B(x, r) ⊆ U`. -/
  mag12_ball_coarea_union : ∀ (Q U : Set (Euc N)) (x : Euc N) (r : ℝ),
      IsOpen U → MeasurableSet Q → perimeter Q U < ⊤ → 0 < r → Metric.ball x r ⊆ U →
      ∃ shell : ℝ → ℝ,
        (∀ t, 0 ≤ shell t) ∧
        IntervalIntegrable shell volume 0 r ∧
        (∀ t ∈ Icc 0 r, (volume (Metric.ball x t \ Q)).toReal = ∫ s in (0 : ℝ)..t, shell s) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 r)),
          perimeter (Q ∪ Metric.ball x t) U ≤
            perimeter Q (U \ Metric.closedBall x t) + ENNReal.ofReal (shell t) ∧
          perimeter Q U = perimeter Q (Metric.ball x t) + perimeter Q (U \ Metric.closedBall x t))
  mag12_ball_coarea_diff : ∀ (Q U : Set (Euc N)) (x : Euc N) (r : ℝ),
      IsOpen U → MeasurableSet Q → perimeter Q U < ⊤ → 0 < r → Metric.ball x r ⊆ U →
      ∃ shell : ℝ → ℝ,
        (∀ t, 0 ≤ shell t) ∧
        IntervalIntegrable shell volume 0 r ∧
        (∀ t ∈ Icc 0 r, (volume (Q ∩ Metric.ball x t)).toReal = ∫ s in (0 : ℝ)..t, shell s) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 r)),
          perimeter (Q \ Metric.ball x t) U ≤
            perimeter Q (U \ Metric.closedBall x t) + ENNReal.ofReal (shell t) ∧
          perimeter Q U = perimeter Q (Metric.ball x t) + perimeter Q (U \ Metric.closedBall x t))
  /-- `[Mag12 Thm 16.3]`: Perimeter comparison for union with a ball-intersected slab
  `B(x, r') ∩ {|⟪y - x₀, ν⟫| ≤ β}` inside an open set `U`, when `Q` already agrees a.e. with
  `{⟪y - x₀, ν⟫ > β}` / `∅` outside the slab inside `B(x, r)`. -/
  mag12_slab_cap_union : ∀ (Q U : Set (Euc N)) (x₀ x ν : Euc N) (r β : ℝ),
      IsOpen U → MeasurableSet Q → perimeter Q U < ⊤ → 0 < r → 0 ≤ β →
      ν ∈ Metric.sphere (0 : Euc N) 1 → Metric.ball x r ⊆ U →
      volume ((Metric.ball x r ∩ { y : Euc N | β < inner ℝ (y - x₀) ν }) \ Q) = 0 →
      volume (Q ∩ (Metric.ball x r ∩ { y : Euc N | inner ℝ (y - x₀) ν < -β })) = 0 →
      let S := { y : Euc N | |inner ℝ (y - x₀) ν| ≤ β }
      ∀ᵐ r' ∂(volume.restrict (Ioo 0 r)),
        perimeter (Q ∪ (Metric.ball x r' ∩ S)) U ≤
          perimeter Q (U \ Metric.closedBall x r') +
            ENNReal.ofReal ((unitSphereArea N + 2 * unitBallVol (N - 1)) * r' ^ (N - 1)) ∧
        perimeter Q U = perimeter Q (Metric.ball x r') + perimeter Q (U \ Metric.closedBall x r')
  /-- `[AFP00 Thm 3.84]` / `[Mag12 Thm 16.3]`: Perimeter bound for gluing two finite-perimeter sets
  across an open region `V`: any perimeter on `frontier V ∩ U` comes either from `∂^* Q₁` or the
  mismatch locus `Z`. -/
  afp00_perim_glue_open : ∀ (Q₁ Q₂ U V Z : Set (Euc N)),
      IsOpen U → IsOpen V → MeasurableSet Q₁ → MeasurableSet Q₂ →
      perimeter Q₁ U < ⊤ → perimeter Q₂ (U ∩ V) < ⊤ →
      (∀ y ∈ (frontier V ∩ U) \ Z, ∃ r > 0, Q₁ ∩ Metric.ball y r = Q₂ ∩ Metric.ball y r) →
      perimeter ((Q₁ \ V) ∪ (Q₂ ∩ V)) U ≤
        perimeter Q₁ (U \ closure V) + perimeter Q₂ (U ∩ V) +
          hausdorffEuc (N - 1) (reducedBoundary Q₁ ∩ frontier V ∩ U) +
          hausdorffEuc (N - 1) (Z ∩ frontier V ∩ U)
  /-- `[Eva10 §5.3]`: Friedrichs smooth mollification of `v ∈ LD(U)` on an open set `U ⊆ ℝ^N`. -/
  eva10_mollify_ld : ∀ (U T : Set (Euc N)) (v : Euc N → Euc N) (δ : ℝ),
      IsOpen U → IsOpen T → closure T ⊆ U → IsCompact (closure T) →
      InLD v U → 0 < δ →
      ∃ vhat : Euc N → Euc N, ContDiffOn ℝ ∞ vhat U ∧ InLD vhat U ∧
        IntegrableOn (fun x => frobNormSq (symGrad vhat U x - symGrad v U x)) U volume ∧
        IntegrableOn (fun x => ‖vhat x - v x‖ ^ 2) T volume ∧
        Real.sqrt (∫ x in U, frobNormSq (symGrad vhat U x - symGrad v U x)) +
        Real.sqrt (∫ x in T, ‖vhat x - v x‖ ^ 2) ≤ δ
  /-- `[AFP00 Thm 1.59, Thm 6.1]`: Blaschke local Hausdorff compactness of relatively closed sets
  `K_k ⊆ B_1` and weak-* compactness of bounded Radon measures `ν_k, μ_k` on `B_1`. -/
  afp00_blaschke_radon_compactness : ∀ (K_seq : ℕ → Set (Euc N)) (u_seq : ℕ → Euc N → Euc N)
      (M_K M_u : ℝ),
      0 ≤ M_K → 0 ≤ M_u →
      (∀ k, IsRelClosedIn (K_seq k) (Metric.ball (0 : Euc N) 1) ∧
        hausdorffEuc (N - 1) (K_seq k ∩ Metric.ball 0 1) ≤ ENNReal.ofReal M_K ∧
        InLD (u_seq k) (Metric.ball 0 1 \ K_seq k) ∧
        (∫ x in Metric.ball 0 1 \ K_seq k, frobNormSq (symGrad (u_seq k) (Metric.ball 0 1 \ K_seq k) x)) ≤ M_u) →
      ∃ (φ : ℕ → ℕ) (K_inf : Set (Euc N)) (ν_inf μ_inf : Measure (Euc N)),
        StrictMono φ ∧
        IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1) ∧
        ν_inf (Metric.ball 0 1) ≤ ENNReal.ofReal M_K ∧
        μ_inf (Metric.ball 0 1) ≤ ENNReal.ofReal M_u ∧
        -- Local Hausdorff convergence K_{φ k} → K_inf on compact subsets of B_1
        (∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
          (∀ ε > 0, ∀ᶠ k in atTop,
            (∀ x ∈ K_seq (φ k) ∩ C, ∃ y ∈ K_inf, dist x y < ε) ∧
            (∀ y ∈ K_inf ∩ C, ∃ x ∈ K_seq (φ k), dist x y < ε))) ∧
        -- Weak-* l.s.c. on open sets and u.s.c. on compact sets in B_1
        (∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball 0 1 →
          ν_inf U ≤ Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq (φ k) ∩ U)) atTop) ∧
        (∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball 0 1 →
          Filter.limsup (fun k => hausdorffEuc (N - 1) (K_seq (φ k) ∩ C)) atTop ≤ ν_inf C ∧
          Filter.limsup (fun k => ENNReal.ofReal (∫ x in C \ K_seq (φ k),
            frobNormSq (symGrad (u_seq (φ k)) (Metric.ball 0 1 \ K_seq (φ k)) x))) atTop ≤ μ_inf C)
  /-- `[CC21 Thm 1.1]` + `[Mat95 Thm 7.7]` + `[DM13 Def 4.1–4.2]`: Chambolle–Crismale `GSBD^2`
  compactness for sequences `v_k ∈ LD(B_1 \ K_k)` with vanishing strain `‖e(v_k)‖_{L^2} → 0`
  and bounded crack area `H^{N-1}(K_k ∩ B_1) ≤ M_K`: yields a subsequence converging a.e. to
  `v_inf` off a finite-perimeter infinity set `A_inf` (with `‖v_k‖ → ∞` a.e. on `A_inf`),
  and a local lower bound on crack area via the jump set and reduced boundary of `A_inf`. -/
  cc21_gsbd_zero_strain_compactness : ∀ (K_seq : ℕ → Set (Euc N))
      (v_seq : ℕ → Euc N → Euc N) (M_K : ℝ),
      0 ≤ M_K →
      (∀ k, IsRelClosedIn (K_seq k) (Metric.ball (0 : Euc N) 1) ∧
        hausdorffEuc (N - 1) (K_seq k ∩ Metric.ball 0 1) ≤ ENNReal.ofReal M_K ∧
        InLD (v_seq k) (Metric.ball 0 1 \ K_seq k)) →
      Tendsto (fun k => ∫ x in Metric.ball 0 1 \ K_seq k,
        frobNormSq (symGrad (v_seq k) (Metric.ball 0 1 \ K_seq k) x)) atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (A_inf : Set (Euc N)) (v_inf : Euc N → Euc N),
        StrictMono φ ∧ MeasurableSet A_inf ∧ A_inf ⊆ Metric.ball (0 : Euc N) 1 ∧
        perimeter A_inf (Metric.ball 0 1) < ⊤ ∧
        (∀ᵐ x ∂(volume.restrict A_inf), Tendsto (fun k => ‖v_seq (φ k) x‖) atTop atTop) ∧
        (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) 1 \ A_inf)),
          Tendsto (fun k => v_seq (φ k) x) atTop (𝓝 (v_inf x))) ∧
        (∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
          hausdorffEuc (N - 1) ((JumpSet v_inf (Metric.ball 0 1) ∪ reducedBoundary A_inf) ∩ U) ≤
            Filter.liminf (fun k => hausdorffEuc (N - 1) (K_seq (φ k) ∩ U)) atTop)
  /-- `[AFP00 Thm 4.17]`: Structure of Caccioppoli partitions of `B_1` formed by connected components
  of `B_1 \ K_inf` (`H^{N-1}(K_inf) < ∞`): `H^{N-1}`-a.e. point of `∂^* P_+ ∩ B_1` is a two-phase
  interface between a component in `P_+` and a component outside `P_+`, with unit normal pointing
  into `P_+` and blow-up densities converging to `1` on upper/lower half-balls. -/
  afp00_caccioppoli_partition_two_phase : ∀ (K_inf P_pos : Set (Euc N)),
      IsRelClosedIn K_inf (Metric.ball (0 : Euc N) 1) →
      hausdorffEuc (N - 1) (K_inf ∩ Metric.ball 0 1) < ⊤ →
      IsOpen P_pos → P_pos ⊆ Metric.ball (0 : Euc N) 1 \ K_inf →
      (∀ x ∈ P_pos, connectedComponentIn (Metric.ball (0 : Euc N) 1 \ K_inf) x ⊆ P_pos) →
      ∃ Z_part : Set (Euc N), hausdorffEuc (N - 1) Z_part = 0 ∧
        ∀ x ∈ (reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1) \ Z_part,
          ∃ (U_m U_l : Set (Euc N)) (ν : Euc N),
            IsOpen U_m ∧ IsConnected U_m ∧ U_m ⊆ P_pos ∧
            IsOpen U_l ∧ IsConnected U_l ∧ U_l ⊆ Metric.ball (0 : Euc N) 1 \ (K_inf ∪ P_pos) ∧
            HasInnerUnitNormal P_pos x ν ∧
            x ∈ reducedBoundary U_m ∧ x ∈ reducedBoundary U_l ∧
            Tendsto (fun r : ℝ =>
              (volume (polarCapPos x r 0 ν \ U_m)).toReal / (volume (Metric.ball x r)).toReal)
              (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun r : ℝ =>
              (volume (polarCapNeg x r 0 ν \ U_l)).toReal / (volume (Metric.ball x r)).toReal)
              (𝓝[>] 0) (𝓝 0)
  /-- `[AFP00 Thm 2.22]`: Radon–Nikodym + Besicovitch differentiation on the rectifiable set
  `S_rect = ∂^* P_+ ∩ B_1` for finite Radon measures `ν_inf ≥ H^{N-1} ⨿ S_rect` and `μ_inf`. -/
  afp00_radon_besicovitch_diff : ∀ (S_rect K_inf : Set (Euc N)) (ν_inf μ_inf : Measure (Euc N)) (M_dens : ℝ),
      MeasurableSet S_rect → S_rect ⊆ K_inf → K_inf ⊆ Metric.ball (0 : Euc N) 1 →
      (∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball 0 1 → hausdorffEuc (N - 1) (S_rect ∩ U) ≤ ν_inf U) →
      (∀ x ∈ K_inf, ∀ r : ℝ, 0 < r → Metric.ball x (2 * r) ⊆ Metric.ball 0 1 →
        (ν_inf (Metric.ball x r)).toReal ≤ M_dens * r ^ (N - 1)) →
      ν_inf (Metric.ball 0 1) < ⊤ → μ_inf (Metric.ball 0 1) < ⊤ →
      ∀ (P_pos : Set (Euc N)), MeasurableSet P_pos → perimeter P_pos (Metric.ball (0 : Euc N) 1) < ⊤ →
        S_rect = reducedBoundary P_pos ∩ Metric.ball (0 : Euc N) 1 →
      ∃ (Z_diff : Set (Euc N)) (ϑ : Euc N → ℝ),
        hausdorffEuc (N - 1) Z_diff = 0 ∧
        ∀ x₀ ∈ S_rect \ Z_diff,
          1 ≤ ϑ x₀ ∧ ϑ x₀ ≤ M_dens / unitBallVol (N - 1) ∧
          let ν₀ := innerUnitNormal P_pos x₀
          Tendsto (fun r : ℝ =>
            (hausdorffEuc (N - 1) (S_rect ∩ Metric.ball x₀ r)).toReal /
              (unitBallVol (N - 1) * r ^ (N - 1))) (𝓝[>] 0) (𝓝 1) ∧
          Tendsto (fun r : ℝ =>
            (ν_inf (Metric.ball x₀ r)).toReal /
              (unitBallVol (N - 1) * r ^ (N - 1))) (𝓝[>] 0) (𝓝 (ϑ x₀)) ∧
          (∀ ε : ℝ, 0 < ε →
            Tendsto (fun r : ℝ => r ^ (1 - (N : ℤ)) *
              (ν_inf (Metric.ball x₀ r ∩ { x | ε * r < |inner ℝ (x - x₀) ν₀| })).toReal)
              (𝓝[>] 0) (𝓝 0)) ∧
          Tendsto (fun r : ℝ => r ^ (1 - (N : ℤ)) *
            (μ_inf (Metric.ball x₀ r \ K_inf)).toReal) (𝓝[>] 0) (𝓝 0)
  /-- `[Eva10]` + `[AFP00 Thm 1.59]`: Weak `H^1_{loc}(B_1 \ P_0)` compactness, Rellich–Kondrachov
  strong `L^2_{loc}(B_1 \ P_0)` convergence (after subtracting cap rigid motions), and weak-* Radon
  compactness for sequences `u_n ∈ LD(B_1 \ E_n)` with `E_n ⊆ {|(Q x)_N| ≤ τ_n}`, `τ_n → 0`,
  `Q ∈ O(N)`, and normalized elastic energy `∫_{B_1 \ E_n} |e(u_n)|^2 ≤ 1`. -/
  eva10_h1_slit_compactness : ∀ (Q : Euc N ≃ₗᵢ[ℝ] Euc N)
      (E_seq : ℕ → Set (Euc N)) (u_seq : ℕ → Euc N → Euc N) (τ_seq : ℕ → ℝ),
      (let P0 := { x : Euc N | lastCoord hN (Q x) = 0 }
      (∀ n, IsRelClosedIn (E_seq n) (Metric.ball (0 : Euc N) 1) ∧
        0 ≤ τ_seq n ∧ (∀ x ∈ E_seq n, |lastCoord hN (Q x)| ≤ τ_seq n) ∧
        InLD (u_seq n) (Metric.ball 0 1 \ E_seq n) ∧
        (∫ x in Metric.ball 0 1 \ E_seq n,
          frobNormSq (symGrad (u_seq n) (Metric.ball 0 1 \ E_seq n) x)) ≤ 1) →
      Tendsto τ_seq atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (u_lim : Euc N → Euc N) (μ_lim : Measure (Euc N))
        (a_pos a_neg : ℕ → AffineMapN N),
        StrictMono φ ∧
        (∀ k, (a_pos k).IsRigid ∧ (a_neg k).IsRigid) ∧
        InLD u_lim (Metric.ball (0 : Euc N) 1 \ P0) ∧
        (∫ x in Metric.ball 0 1 \ P0, frobNormSq (symGrad u_lim (Metric.ball 0 1 \ P0) x)) ≤ 1 ∧
        μ_lim (Metric.ball 0 1) ≤ 1 ∧
        -- Rellich–Kondrachov strong L^2_{loc} convergence on compact subsets of upper/lower half-balls
        (∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 ∩ { x | 0 < lastCoord hN (Q x) } →
          Tendsto (fun k => ∫ x in C, ‖(u_seq (φ k) x - (a_pos k).eval x) - u_lim x‖ ^ 2) atTop (𝓝 0)) ∧
        (∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 ∩ { x | lastCoord hN (Q x) < 0 } →
          Tendsto (fun k => ∫ x in C, ‖(u_seq (φ k) x - (a_neg k).eval x) - u_lim x‖ ^ 2) atTop (𝓝 0)) ∧
        -- Weak-* Radon l.s.c. on open subsets and u.s.c. on compact subsets of B_1
        (∀ U : Set (Euc N), IsOpen U → U ⊆ Metric.ball (0 : Euc N) 1 →
          μ_lim U ≤ Filter.liminf (fun k => ENNReal.ofReal (∫ x in U \ E_seq (φ k),
            frobNormSq (symGrad (u_seq (φ k)) (Metric.ball 0 1 \ E_seq (φ k)) x))) atTop) ∧
        (∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball (0 : Euc N) 1 →
          Filter.limsup (fun k => ENNReal.ofReal (∫ x in C \ E_seq (φ k),
            frobNormSq (symGrad (u_seq (φ k)) (Metric.ball 0 1 \ E_seq (φ k)) x))) atTop ≤ μ_lim C) ∧
        -- Weak convergence of symmetric gradients against strongly converging test fields
        (∀ φ_test : Euc N → Euc N, InW12Loc φ_test (Metric.ball 0 1 \ P0) →
          (∀ x, x ∉ Metric.ball 0 (9 / 10) → φ_test x = 0) →
          IntegrableOn (fun x => frobNormSq (symGrad φ_test (Metric.ball 0 1 \ P0) x))
            (Metric.ball 0 1 \ P0) volume →
          ∀ φ_n : ℕ → Euc N → Euc N,
            (∀ k, InLD (φ_n k) (Metric.ball 0 1 \ E_seq (φ k))) →
            Tendsto (fun k => ∫ x in Metric.ball 0 1 \ (P0 ∪ E_seq (φ k)),
              frobNormSq (symGrad (φ_n k) (Metric.ball 0 1 \ E_seq (φ k)) x -
                          symGrad φ_test (Metric.ball 0 1 \ P0) x)) atTop (𝓝 0) →
            Tendsto (fun k => ∫ x in Metric.ball 0 1 \ E_seq (φ k),
              frobInner (CE.toLinearMap (symGrad (u_seq (φ k)) (Metric.ball 0 1 \ E_seq (φ k)) x))
                (symGrad (φ_n k) (Metric.ball 0 1 \ E_seq (φ k)) x))
              atTop (𝓝 (∫ x in Metric.ball 0 1 \ P0,
                frobInner (CE.toLinearMap (symGrad u_lim (Metric.ball 0 1 \ P0) x))
                  (symGrad φ_test (Metric.ball 0 1 \ P0) x)))))
  /-- `[AFP00 Thm 3.36, Thm 2.38]` + `[Mag12]`:
  (a) Gauss–Green divergence lower bound for a finite-perimeter set `Q` matching `{x_N > 0}`
      outside `{|x_N| ≤ 2 ε}` on `∂B_s`;
  (b) Reshetnyak lower semicontinuity of cylindrical excess `∫ (1 - ν · e_N) d‖Dχ_E‖` and
      half-space characterization of zero cylindrical excess. -/
  C_gg : ℝ
  hC_gg : 1 ≤ C_gg
  afp00_gauss_green_ball_excess : ∀ (Q : Set (Euc N)) (s ε : ℝ),
      1 / 2 ≤ s → s ≤ 3 / 4 → 0 ≤ ε → ε ≤ 1 / 16 →
      MeasurableSet Q → perimeter Q (Metric.ball 0 1) < ⊤ →
      (∀ x ∈ Metric.ball 0 1, 2 * ε < lastCoord hN x → x ∈ Q) →
      (∀ x ∈ Metric.ball 0 1, lastCoord hN x < -(2 * ε) → x ∉ Q) →
      let eN := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
      unitBallVol (N - 1) * s ^ (N - 1) - C_gg * ε ≤
        ∫ y in reducedBoundary Q ∩ Metric.ball 0 s,
          inner ℝ (innerUnitNormal Q y) eN ∂hausdorffEuc (N - 1)
  afp00_reshetnyak_zero_excess_halfspace : ∀ (E_seq : ℕ → Set (Euc N)) (E_inf : Set (Euc N)),
      (let eN := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
       let C3 := Metric.ball (0 : Euc N) 3
       (∀ k, MeasurableSet (E_seq k) ∧ perimeter (E_seq k) C3 < ⊤) →
       MeasurableSet E_inf →
       (∀ K : Set (Euc N), IsCompact K → K ⊆ C3 →
         Tendsto (fun k => (volume (symmDiff (E_seq k) E_inf ∩ K)).toReal) atTop (𝓝 0)) →
       Tendsto (fun k => tiltExcess (E_seq k) 0 3 eN) atTop (𝓝 0) →
       volume (E_inf ∩ C3) = 0 ∨ volume (C3 \ E_inf) = 0 ∨
         ∃ c : ℝ, volume (symmDiff (E_inf ∩ C3) ({ y : Euc N | c < lastCoord hN y } ∩ C3)) = 0)

end Griffith325
end
