module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Proofs.Sec6_Scaling
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 3 (Part 1): Existence of Minimal Obstacle Competitors (`thm:min-sep` Part 1)

Direct method in `BV(B(x₀, r₀))` via Federer's criterion (`afp00_federer_perim`) and `BV`
compactness (`mag12_bv_compactness`), establishing existence of a minimizer `Ω_*` of
`P(·; B(x₀, r₀) \ K)` both for a fixed optimal normal `ν` and jointly over `(ν, Ω)` with
`IsOptimalNormal K x₀ r₀ ν`.
-/

/-! ### Continuity of the inner product -/

private lemma s3_cont_left {N : ℕ} (v : Euc N) :
    Continuous (fun μ : Euc N => (inner ℝ v μ : ℝ)) := by
  first
    | exact (innerSL ℝ v).continuous
    | exact continuous_const.inner continuous_id

private lemma s3_cont_right {N : ℕ} (x₀ ν : Euc N) :
    Continuous (fun y : Euc N => (inner ℝ (y - x₀) ν : ℝ)) := by
  have h : Continuous (fun y : Euc N => (inner ℝ ν (y - x₀) : ℝ)) :=
    (s3_cont_left ν).comp (continuous_id.sub continuous_const)
  refine h.congr (fun y => ?_)
  show (inner ℝ ν (y - x₀) : ℝ) = inner ℝ (y - x₀) ν
  exact real_inner_comm _ _

/-! ### Optimal normals -/

private lemma s3_betaKDir_nonneg {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (ν : Euc N) : 0 ≤ betaKDir K x₀ r₀ ν := by
  unfold betaKDir
  refine mul_nonneg (inv_nonneg.mpr hr₀.le) ?_
  apply Real.sSup_nonneg
  rintro _ ⟨y, _, rfl⟩
  exact abs_nonneg (inner ℝ (y - x₀) ν)

private lemma s3_betaK_nonneg {N : ℕ} (K : Set (Euc N)) (x₀ : Euc N) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : 0 ≤ betaK K x₀ r₀ := by
  unfold betaK
  apply Real.sInf_nonneg
  rintro _ ⟨ν, _, rfl⟩
  exact s3_betaKDir_nonneg K x₀ hr₀ ν

private lemma s3_opt_bound {N : ℕ} {K : Set (Euc N)} {x₀ ν : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hν : IsOptimalNormal K x₀ r₀ ν) :
    ∀ y ∈ K ∩ Metric.ball x₀ r₀, |(inner ℝ (y - x₀) ν : ℝ)| ≤ betaK K x₀ r₀ * r₀ := by
  intro y hy
  have hn : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν.1
  have hbdd : BddAbove
      ((fun y : Euc N => |(inner ℝ (y - x₀) ν : ℝ)|) '' (K ∩ Metric.ball x₀ r₀)) := by
    refine ⟨r₀, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : |(inner ℝ (z - x₀) ν : ℝ)| ≤ ‖z - x₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
    rw [hn, mul_one] at h1
    have h2 : ‖z - x₀‖ < r₀ := mem_ball_iff_norm.mp hz.2
    exact le_trans h1 h2.le
  have h1 : |(inner ℝ (y - x₀) ν : ℝ)| ≤
      sSup ((fun y : Euc N => |(inner ℝ (y - x₀) ν : ℝ)|) '' (K ∩ Metric.ball x₀ r₀)) :=
    le_csSup hbdd ⟨y, hy, rfl⟩
  have h2 : r₀⁻¹ *
      sSup ((fun y : Euc N => |(inner ℝ (y - x₀) ν : ℝ)|) '' (K ∩ Metric.ball x₀ r₀)) =
        betaK K x₀ r₀ := hν.2
  have h3 : ∀ S : ℝ, r₀⁻¹ * S * r₀ = S := fun S => by
    rw [mul_comm r₀⁻¹ S, mul_assoc, inv_mul_cancel₀ hr₀.ne', mul_one]
  rw [← h2, h3]
  exact h1

private lemma s3_opt_of_bound {N : ℕ} {K : Set (Euc N)} {x₀ ν : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ K) (hν : ν ∈ Metric.sphere (0 : Euc N) 1)
    (h : ∀ y ∈ K ∩ Metric.ball x₀ r₀, |(inner ℝ (y - x₀) ν : ℝ)| ≤ betaK K x₀ r₀ * r₀) :
    IsOptimalNormal K x₀ r₀ ν := by
  refine ⟨hν, le_antisymm ?_ ?_⟩
  · have hS : sSup ((fun y : Euc N => |(inner ℝ (y - x₀) ν : ℝ)|) ''
        (K ∩ Metric.ball x₀ r₀)) ≤ betaK K x₀ r₀ * r₀ := by
      apply csSup_le
      · exact ⟨_, x₀, ⟨hx₀, Metric.mem_ball_self hr₀⟩, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact h y hy
    have h1 := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hr₀.le)
    have h2 : r₀⁻¹ * (betaK K x₀ r₀ * r₀) = betaK K x₀ r₀ := by
      rw [mul_comm r₀⁻¹ (betaK K x₀ r₀ * r₀), mul_assoc, mul_inv_cancel₀ hr₀.ne', mul_one]
    rw [h2] at h1
    exact h1
  · unfold betaK
    refine csInf_le ⟨0, ?_⟩ ⟨ν, hν, rfl⟩
    rintro _ ⟨μ, _, rfl⟩
    exact s3_betaKDir_nonneg K x₀ hr₀ μ

private lemma s3_opt_compact {N : ℕ} {K : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hx₀ : x₀ ∈ K) :
    IsCompact {ν : Euc N | IsOptimalNormal K x₀ r₀ ν} := by
  have hEq : {ν : Euc N | IsOptimalNormal K x₀ r₀ ν} =
      Metric.sphere (0 : Euc N) 1 ∩
        ⋂ y ∈ K ∩ Metric.ball x₀ r₀,
          {ν : Euc N | |(inner ℝ (y - x₀) ν : ℝ)| ≤ betaK K x₀ r₀ * r₀} := by
    ext ν
    constructor
    · intro h
      have h' : IsOptimalNormal K x₀ r₀ ν := h
      exact ⟨h'.1, Set.mem_iInter₂.mpr (fun y hy => s3_opt_bound hr₀ h' y hy)⟩
    · intro h
      exact s3_opt_of_bound hr₀ hx₀ h.1 (fun y hy => Set.mem_iInter₂.mp h.2 y hy)
  rw [hEq]
  refine (isCompact_sphere (0 : Euc N) 1).inter_right ?_
  exact isClosed_biInter (fun y _ =>
    isClosed_le (continuous_abs.comp (s3_cont_left (y - x₀))) continuous_const)

/-! ### Density and perimeter of trivial sets -/

private lemma s3_not_density {N : ℕ} {A : Set (Euc N)} {y : Euc N}
    (h : ∀ r : ℝ, 0 < r → ∃ z : Euc N, Metric.ball z (r / 2) ⊆ A ∩ Metric.ball y r) :
    ¬ HasDensityZero A y := by
  intro hd
  have hd' : Tendsto (fun r : ℝ =>
      (volume (A ∩ Metric.ball y r)).toReal / (volume (Metric.ball y r)).toReal)
      (𝓝[>] 0) (𝓝 0) := hd
  have hc : (0 : ℝ) < (1 / 2 : ℝ) ^ (Module.finrank ℝ (Euc N)) := by positivity
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ^ (Module.finrank ℝ (Euc N)) ≤
      (volume (A ∩ Metric.ball y r)).toReal / (volume (Metric.ball y r)).toReal := by
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have hr : 0 < r := hr'
    have hr2 : 0 < r / 2 := by linarith
    obtain ⟨z, hz⟩ := h r hr
    have hfin : volume (Metric.ball y r) ≠ ⊤ := measure_ball_lt_top.ne
    have hpos : 0 < (volume (Metric.ball y r)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume y hr).ne' hfin
    rw [le_div_iff₀ hpos]
    have hpw : (r / 2) ^ (Module.finrank ℝ (Euc N)) =
        (1 / 2 : ℝ) ^ (Module.finrank ℝ (Euc N)) * r ^ (Module.finrank ℝ (Euc N)) := by
      have h12 : r / 2 = 1 / 2 * r := by linarith
      rw [h12, mul_pow]
    have e1 : (volume (Metric.ball z (r / 2))).toReal =
        (1 / 2 : ℝ) ^ (Module.finrank ℝ (Euc N)) * (volume (Metric.ball y r)).toReal := by
      rw [Measure.addHaar_ball_of_pos volume z hr2, Measure.addHaar_ball_of_pos volume y hr,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr2.le _),
        ENNReal.toReal_ofReal (pow_nonneg hr.le _), hpw, mul_assoc]
    rw [← e1]
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right)) (measure_mono hz)
  have hle := ge_of_tendsto hd' hev
  linarith

private lemma s3_decomp {N : ℕ} (w y a : Euc N) : w - y = (w - (y - a)) - a := by
  rw [sub_sub_eq_add_sub, sub_right_comm, add_sub_cancel_right]

private lemma s3_red_univ {N : ℕ} : reducedBoundary (Set.univ : Set (Euc N)) = ∅ := by
  apply Set.subset_empty_iff.mp
  intro y hy
  obtain ⟨ν, hν, hd⟩ := hy
  have hn : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
  refine absurd hd (s3_not_density (fun r hr => ⟨y - (r / 2) • ν, ?_⟩))
  intro w hw
  have hw' : ‖w - (y - (r / 2) • ν)‖ < r / 2 := mem_ball_iff_norm.mp hw
  have e : w - y = (w - (y - (r / 2) • ν)) - (r / 2) • ν := s3_decomp w y _
  refine ⟨?_, ?_⟩
  · rw [Set.mem_symmDiff]
    left
    refine ⟨Set.mem_univ _, ?_⟩
    intro h
    have h' : (0 : ℝ) < inner ℝ (w - y) ν := h
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h'
    have h1 : |(inner ℝ (w - (y - (r / 2) • ν)) ν : ℝ)| ≤
        ‖w - (y - (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
    rw [hn, mul_one] at h1
    have h2 := le_abs_self (inner ℝ (w - (y - (r / 2) • ν)) ν : ℝ)
    linarith
  · apply mem_ball_iff_norm.mpr
    rw [e]
    have h1 : ‖(r / 2) • ν‖ = r / 2 := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)]
    have h2 := norm_sub_le (w - (y - (r / 2) • ν)) ((r / 2) • ν)
    rw [h1] at h2
    linarith

private lemma s3_dens_empty {N : ℕ} (y : Euc N) : HasDensityZero (∅ : Set (Euc N)) y := by
  unfold HasDensityZero
  have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  exact h0.congr (fun r => by simp)

private lemma s3_perim_empty {N : ℕ} (U : Set (Euc N)) :
    perimeter (∅ : Set (Euc N)) U = 0 := by
  unfold perimeter
  refine le_antisymm (iSup_le fun φ => iSup_le fun _ => ?_) (by simp)
  simp

private lemma s3_perim_congr {N : ℕ} {Q Q' U : Set (Euc N)} (h : Q ∩ U = Q' ∩ U) :
    perimeter Q U = perimeter Q' U := by
  unfold perimeter
  refine iSup_congr fun φ => iSup_congr fun _ => ?_
  rw [h]

private lemma s3_perim_univ {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) (U : Set (Euc N)) (hU : IsOpen U) :
    perimeter (Set.univ : Set (Euc N)) U = 0 := by
  have he : essentialBoundary (Set.univ : Set (Euc N)) ∩ U = ∅ := by
    apply Set.subset_empty_iff.mp
    intro y hy
    have h2 : ¬ HasDensityZero (Set.univ : Set (Euc N)) y ∧
        ¬ HasDensityZero (Set.univ : Set (Euc N))ᶜ y := hy.1
    have hd : HasDensityZero (Set.univ : Set (Euc N))ᶜ y := by
      rw [Set.compl_univ]
      exact s3_dens_empty y
    exact absurd hd h2.2
  have hf := (ext.afp00_federer_perim Set.univ U hU MeasurableSet.univ
    (by rw [he]; simp)).1
  rw [hf, s3_red_univ, Set.empty_inter, measure_empty]

private lemma s3_red_empty {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {U : Set (Euc N)} (hU : IsOpen U) :
    hausdorffEuc (N - 1) (reducedBoundary (∅ : Set (Euc N)) ∩ U) = 0 := by
  have h := ext.afp00_degiorgi_perim ∅ U hU MeasurableSet.empty
    (by rw [s3_perim_empty]; simp)
  rw [← h, s3_perim_empty]

/-! ### Gluing with the empty set -/

private lemma s3_glue {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {Q U V Z : Set (Euc N)}
    (hU : IsOpen U) (hV : IsOpen V) (hQ : MeasurableSet Q)
    (hfin : perimeter Q (U ∩ V) < ⊤) (hfr : frontier V ∩ U ⊆ Z) :
    perimeter (Q ∩ V) U ≤ perimeter Q (U ∩ V) + hausdorffEuc (N - 1) (Z ∩ U) := by
  have h := ext.afp00_perim_glue_open ∅ Q U V Z hU hV MeasurableSet.empty hQ
    (by rw [s3_perim_empty]; simp) hfin (fun y hy => absurd (hfr hy.1) hy.2)
  have hs3 : reducedBoundary (∅ : Set (Euc N)) ∩ frontier V ∩ U ⊆
      reducedBoundary (∅ : Set (Euc N)) ∩ U := fun y hy => ⟨hy.1.1, hy.2⟩
  have h3 : hausdorffEuc (N - 1) (reducedBoundary (∅ : Set (Euc N)) ∩ frontier V ∩ U) = 0 :=
    measure_mono_null hs3 (s3_red_empty ext hU)
  have hs4 : Z ∩ frontier V ∩ U ⊆ Z ∩ U := fun y hy => ⟨hy.1.1, hy.2⟩
  have h4 : hausdorffEuc (N - 1) (Z ∩ frontier V ∩ U) ≤ hausdorffEuc (N - 1) (Z ∩ U) :=
    measure_mono hs4
  rw [s3_perim_empty, h3, Set.empty_diff, Set.empty_union, zero_add, add_zero] at h
  exact h.trans (add_le_add le_rfl h4)

/-! ### The flat half-ball -/

private lemma s3_half {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {K : Set (Euc N)} {x₀ ν : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hν : ν ∈ Metric.sphere (0 : Euc N) 1)
    (hVo : IsOpen (Metric.ball x₀ r₀ \ K)) :
    perimeter (Metric.ball x₀ r₀ ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν})
      (Metric.ball x₀ r₀ \ K) ≤ ENNReal.ofReal (unitBallVol (N - 1) * r₀ ^ (N - 1)) := by
  have hHo : IsOpen {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν} :=
    isOpen_lt continuous_const (s3_cont_right x₀ ν)
  have hP : perimeter (Set.univ : Set (Euc N))
      ((Metric.ball x₀ r₀ \ K) ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν}) = 0 :=
    s3_perim_univ ext _ (hVo.inter hHo)
  have hfr : frontier {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν} ∩ (Metric.ball x₀ r₀ \ K) ⊆
      hyperplane x₀ ν := by
    intro y hy
    have h0 : (0 : ℝ) = inner ℝ (y - x₀) ν :=
      frontier_lt_subset_eq continuous_const (s3_cont_right x₀ ν) hy.1
    exact h0.symm
  have h := s3_glue ext (Q := Set.univ) (U := Metric.ball x₀ r₀ \ K)
    (V := {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν}) (Z := hyperplane x₀ ν)
    hVo hHo MeasurableSet.univ (by rw [hP]; simp) hfr
  rw [hP, zero_add, Set.univ_inter] at h
  have hc : perimeter (Metric.ball x₀ r₀ ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν})
      (Metric.ball x₀ r₀ \ K) =
      perimeter {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν} (Metric.ball x₀ r₀ \ K) :=
    s3_perim_congr (Set.ext fun y =>
      ⟨fun hy => ⟨hy.1.2, hy.2⟩, fun hy => ⟨⟨hy.2.1, hy.1⟩, hy.2⟩⟩)
  have hs : hyperplane x₀ ν ∩ (Metric.ball x₀ r₀ \ K) ⊆
      hyperplane x₀ ν ∩ Metric.ball x₀ r₀ := fun y hy => ⟨hy.1, hy.2.1⟩
  rw [hc, ← (ext.afp00_hausdorff_disk_sphere x₀ ν r₀ hr₀ hν).1]
  exact h.trans (measure_mono hs)

private lemma s3_half_mem {N : ℕ} (K : Set (Euc N)) (x₀ ν : Euc N) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    Metric.ball x₀ r₀ ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν} ∈
      ObstacleClass K x₀ r₀ ν := by
  have ht : 0 ≤ betaK K x₀ r₀ * r₀ := mul_nonneg (s3_betaK_nonneg K x₀ hr₀) hr₀.le
  have hHo : IsOpen {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν} :=
    isOpen_lt continuous_const (s3_cont_right x₀ ν)
  refine ⟨measurableSet_ball.inter hHo.measurableSet, Set.inter_subset_left, ?_, ?_⟩
  · have he : polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν \
        (Metric.ball x₀ r₀ ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν}) = ∅ := by
      apply Set.subset_empty_iff.mp
      intro y hy
      have h1 : y ∈ Metric.ball x₀ r₀ ∧ betaK K x₀ r₀ * r₀ < inner ℝ (y - x₀) ν := hy.1
      exact (hy.2 ⟨h1.1, lt_of_le_of_lt ht h1.2⟩).elim
    rw [he, measure_empty]
  · have he : (Metric.ball x₀ r₀ ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν}) ∩
        polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) ν = ∅ := by
      apply Set.subset_empty_iff.mp
      intro y hy
      have h1 : (0 : ℝ) < inner ℝ (y - x₀) ν := hy.1.2
      have h2 : y ∈ Metric.ball x₀ r₀ ∧
        betaK K x₀ r₀ * r₀ < -(inner ℝ (y - x₀) ν : ℝ) := hy.2
      have h3 := h2.2
      have h4 : False := by linarith
      exact h4.elim
    rw [he, measure_empty]

/-! ### Removing `K` from a competitor -/

private lemma s3_cut_mem {N : ℕ} {K Q : Set (Euc N)} {x₀ ν : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hVo : IsOpen (Metric.ball x₀ r₀ \ K))
    (hν : IsOptimalNormal K x₀ r₀ ν) (hQ : Q ∈ ObstacleClass K x₀ r₀ ν) :
    Q ∩ (Metric.ball x₀ r₀ \ K) ∈ ObstacleClass K x₀ r₀ ν := by
  obtain ⟨hQm, hQB, hp, hn⟩ := hQ
  refine ⟨hQm.inter hVo.measurableSet, fun y hy => hQB hy.1, ?_, ?_⟩
  · have hs : polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν \ (Q ∩ (Metric.ball x₀ r₀ \ K)) ⊆
        polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν \ Q := by
      intro y hy
      have h1 : y ∈ Metric.ball x₀ r₀ ∧ betaK K x₀ r₀ * r₀ < inner ℝ (y - x₀) ν := hy.1
      refine ⟨hy.1, fun hyQ => hy.2 ⟨hyQ, h1.1, fun hyK => ?_⟩⟩
      have h2 := s3_opt_bound hr₀ hν y ⟨hyK, h1.1⟩
      exact (not_lt.mpr (le_trans (le_abs_self _) h2)) h1.2
    exact measure_mono_null hs hp
  · have hs : (Q ∩ (Metric.ball x₀ r₀ \ K)) ∩ polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) ν ⊆
        Q ∩ polarCapNeg x₀ r₀ (betaK K x₀ r₀ * r₀) ν := fun y hy => ⟨hy.1.1, hy.2⟩
    exact measure_mono_null hs hn
/-! ### Passing to the limit in the obstacle condition -/

private lemma s3_cap_local {N : ℕ} {x₀ ν x : Euc N} {r₀ t : ℝ} {νs : ℕ → Euc N}
    (hnorm : ∀ n, ‖νs n‖ = 1) (hlim : Tendsto νs atTop (𝓝 ν))
    (hx : x ∈ polarCapPos x₀ r₀ t ν) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall x ε ⊆ Metric.ball x₀ r₀ ∧
      ∀ᶠ n in atTop, Metric.closedBall x ε ⊆ polarCapPos x₀ r₀ t (νs n) := by
  have hx' : x ∈ Metric.ball x₀ r₀ ∧ t < inner ℝ (x - x₀) ν := hx
  obtain ⟨hxB, hxt⟩ := hx'
  obtain ⟨ε₁, hε₁, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Metric.isOpen_ball.mem_nhds hxB)
  have hε₂ : 0 < ((inner ℝ (x - x₀) ν : ℝ) - t) / 4 := by linarith
  refine ⟨min ε₁ (((inner ℝ (x - x₀) ν : ℝ) - t) / 4), lt_min hε₁ hε₂,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hsub, ?_⟩
  have hconv : Tendsto (fun n => (inner ℝ (x - x₀) (νs n) : ℝ)) atTop
      (𝓝 (inner ℝ (x - x₀) ν)) := ((s3_cont_left (x - x₀)).tendsto ν).comp hlim
  have hlt : t + ((inner ℝ (x - x₀) ν : ℝ) - t) / 2 < inner ℝ (x - x₀) ν := by linarith
  have hev : ∀ᶠ n in atTop,
      t + ((inner ℝ (x - x₀) ν : ℝ) - t) / 2 < inner ℝ (x - x₀) (νs n) :=
    hconv.eventually (lt_mem_nhds hlt)
  filter_upwards [hev] with n hn
  intro y hy
  have hyd : ‖y - x‖ ≤ ((inner ℝ (x - x₀) ν : ℝ) - t) / 4 :=
    le_trans (mem_closedBall_iff_norm.mp hy) (min_le_right _ _)
  have hyB : y ∈ Metric.ball x₀ r₀ :=
    hsub (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
  have he : y - x₀ = (x - x₀) + (y - x) := by
    rw [add_comm, sub_add_sub_cancel]
  have hi : |(inner ℝ (y - x) (νs n) : ℝ)| ≤ ‖y - x‖ := by
    have h1 : |(inner ℝ (y - x) (νs n) : ℝ)| ≤ ‖y - x‖ * ‖νs n‖ := abs_real_inner_le_norm _ _
    rw [hnorm n, mul_one] at h1
    exact h1
  have hgoal : t < (inner ℝ (y - x₀) (νs n) : ℝ) := by
    rw [he, inner_add_left]
    have h2 := neg_abs_le (inner ℝ (y - x) (νs n) : ℝ)
    linarith
  exact ⟨hyB, hgoal⟩

private lemma s3_null {N : ℕ} {E C L : Set (Euc N)} {Qs : ℕ → Set (Euc N)}
    (hC : IsCompact C) (hE : E ⊆ C)
    (h : Tendsto (fun n => (volume (symmDiff (Qs n) L ∩ C)).toReal) atTop (𝓝 0))
    (hev : ∀ᶠ n in atTop, volume E ≤ volume (symmDiff (Qs n) L ∩ C)) :
    volume E = 0 := by
  have hCf : volume C < ⊤ := hC.measure_lt_top
  have h0 : (volume E).toReal ≤ 0 := by
    refine ge_of_tendsto h ?_
    filter_upwards [hev] with n hn
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top hCf.ne (measure_mono Set.inter_subset_right)) hn
  have hf : volume E ≠ ⊤ := ne_top_of_le_ne_top hCf.ne (measure_mono hE)
  have h1 : (volume E).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right hf

private lemma s3_cap_null {N : ℕ} {x₀ ν : Euc N} {r₀ : ℝ} (t : ℝ) {νs : ℕ → Euc N}
    {Qs : ℕ → Set (Euc N)} {L : Set (Euc N)}
    (hnorm : ∀ n, ‖νs n‖ = 1) (hlim : Tendsto νs atTop (𝓝 ν))
    (hconv : ∀ C : Set (Euc N), IsCompact C → C ⊆ Metric.ball x₀ r₀ →
      Tendsto (fun n => (volume (symmDiff (Qs n) L ∩ C)).toReal) atTop (𝓝 0))
    (hD : ∀ n, volume (polarCapPos x₀ r₀ t (νs n) \ Qs n) = 0) :
    volume (polarCapPos x₀ r₀ t ν \ L) = 0 := by
  refine measure_null_of_locally_null _ (fun x hx => ?_)
  obtain ⟨ε, hε, hB, hev⟩ := s3_cap_local hnorm hlim hx.1
  refine ⟨Metric.closedBall x ε \ L, ?_, ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hε),
      self_mem_nhdsWithin] with y hy1 hy2
    exact ⟨hy1, hy2.2⟩
  · refine s3_null (isCompact_closedBall x ε) Set.diff_subset
      (hconv _ (isCompact_closedBall x ε) hB) ?_
    filter_upwards [hev] with n hn
    have hs : Metric.closedBall x ε \ L ⊆
        (polarCapPos x₀ r₀ t (νs n) \ Qs n) ∪
          (symmDiff (Qs n) L ∩ Metric.closedBall x ε) := by
      intro y hy
      rcases Classical.em (y ∈ Qs n) with hyQ | hyQ
      · exact Or.inr ⟨Set.mem_symmDiff.mpr (Or.inl ⟨hyQ, hy.2⟩), hy.1⟩
      · exact Or.inl ⟨hn hy.1, hyQ⟩
    calc volume (Metric.closedBall x ε \ L)
        ≤ volume ((polarCapPos x₀ r₀ t (νs n) \ Qs n) ∪
          (symmDiff (Qs n) L ∩ Metric.closedBall x ε)) := measure_mono hs
      _ ≤ volume (polarCapPos x₀ r₀ t (νs n) \ Qs n) +
          volume (symmDiff (Qs n) L ∩ Metric.closedBall x ε) := measure_union_le _ _
      _ = volume (symmDiff (Qs n) L ∩ Metric.closedBall x ε) := by rw [hD n, zero_add]

private lemma s3_flip {N : ℕ} (x₀ μ : Euc N) (r₀ t : ℝ) (Q : Set (Euc N)) :
    polarCapPos x₀ r₀ t (-μ) \ Qᶜ = Q ∩ polarCapNeg x₀ r₀ t μ := by
  ext y
  constructor
  · intro hy
    have h1 : y ∈ Metric.ball x₀ r₀ ∧ t < (inner ℝ (y - x₀) (-μ) : ℝ) := hy.1
    have h2 := h1.2
    rw [inner_neg_right] at h2
    exact ⟨Classical.byContradiction (fun h => hy.2 h), h1.1, h2⟩
  · intro hy
    have h1 : y ∈ Metric.ball x₀ r₀ ∧ t < -(inner ℝ (y - x₀) μ : ℝ) := hy.2
    have h2 : t < (inner ℝ (y - x₀) (-μ) : ℝ) := by
      rw [inner_neg_right]
      exact h1.2
    exact ⟨⟨h1.1, h2⟩, fun h => h hy.1⟩

private lemma s3_symm_compl {N : ℕ} (Q L : Set (Euc N)) :
    symmDiff Qᶜ Lᶜ = symmDiff Q L := by
  ext y
  rw [Set.mem_symmDiff, Set.mem_symmDiff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨Classical.byContradiction (fun h => h2 h), h1⟩
    · exact Or.inl ⟨Classical.byContradiction (fun h => h2 h), h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, fun h => h h1⟩
    · exact Or.inl ⟨h2, fun h => h h1⟩

/-! ### Direct method -/

private lemma s3_seq {P : Set ℝ≥0∞} (h : P.Nonempty) :
    ∃ (u : ℕ → ℝ≥0∞) (m : ℝ≥0∞), Tendsto u atTop (𝓝 m) ∧ (∀ n, u n ∈ P) ∧
      ∀ p ∈ P, m ≤ p := by
  obtain ⟨u, _, hu, hm⟩ := exists_seq_tendsto_sInf h (OrderBot.bddBelow P)
  exact ⟨u, sInf P, hu, hm, fun p hp => sInf_le hp⟩

private lemma s3_open_diff {N : ℕ} {K : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hK_cl : IsRelClosedIn K (Metric.ball x₀ r₀)) : IsOpen (Metric.ball x₀ r₀ \ K) := by
  obtain ⟨_, F, hF, hKF⟩ := hK_cl
  have hEq : Metric.ball x₀ r₀ \ K = Metric.ball x₀ r₀ ∩ Fᶜ := by
    rw [hKF]
    ext y
    exact ⟨fun h => ⟨h.1, fun hy => h.2 ⟨hy, h.1⟩⟩, fun h => ⟨h.1, fun hy => h.2 hy.1⟩⟩
  rw [hEq]
  exact Metric.isOpen_ball.inter hF.isOpen_compl

private lemma s3_main {N : ℕ} {hN : 2 ≤ N} {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hK_cl : IsRelClosedIn K (Metric.ball x₀ r₀))
    (hK_fin : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤)
    {S : Set (Euc N)} (hS : IsCompact S) (hSne : S.Nonempty)
    (hSopt : ∀ ν ∈ S, IsOptimalNormal K x₀ r₀ ν) :
    ∃ ν ∈ S, ∃ Ωs ∈ ObstacleClass K x₀ r₀ ν,
      perimeter Ωs (Metric.ball x₀ r₀) < ⊤ ∧
      perimeter Ωs (Metric.ball x₀ r₀ \ K) ≤
        ENNReal.ofReal (unitBallVol (N - 1) * r₀ ^ (N - 1)) ∧
      ∀ ν' ∈ S, ∀ Q ∈ ObstacleClass K x₀ r₀ ν',
        perimeter Ωs (Metric.ball x₀ r₀ \ K) ≤ perimeter Q (Metric.ball x₀ r₀ \ K) := by
  have hVo : IsOpen (Metric.ball x₀ r₀ \ K) := s3_open_diff hK_cl
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ≥0∞,
      C = ENNReal.ofReal (unitBallVol (N - 1) * r₀ ^ (N - 1)) := ⟨_, rfl⟩
  have hCfin : C < ⊤ := by
    rw [hCdef]
    exact ENNReal.ofReal_lt_top
  obtain ⟨ν₀, hν₀⟩ := hSne
  have hhalf : perimeter (Metric.ball x₀ r₀ ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν₀})
      (Metric.ball x₀ r₀ \ K) ≤ C := by
    rw [hCdef]
    exact s3_half ext hr₀ (hSopt ν₀ hν₀).1 hVo
  have hhalfP : perimeter (Metric.ball x₀ r₀ ∩ {y : Euc N | (0 : ℝ) < inner ℝ (y - x₀) ν₀})
      (Metric.ball x₀ r₀ \ K) ∈
      {p : ℝ≥0∞ | p ≤ C ∧ ∃ ν ∈ S, ∃ Q ∈ ObstacleClass K x₀ r₀ ν,
        perimeter Q (Metric.ball x₀ r₀ \ K) = p} :=
    ⟨hhalf, ν₀, hν₀, _, s3_half_mem K x₀ ν₀ hr₀, rfl⟩
  obtain ⟨u, m, hu, huP, hmin⟩ := s3_seq ⟨_, hhalfP⟩
  have hmC : m ≤ C := (hmin _ hhalfP).trans hhalf
  have h1 : ∀ n, ∃ p : Euc N × Set (Euc N), p.1 ∈ S ∧ p.2 ∈ ObstacleClass K x₀ r₀ p.1 ∧
      perimeter p.2 (Metric.ball x₀ r₀ \ K) = u n ∧ u n ≤ C := by
    intro n
    obtain ⟨hle, ν, hν, Q, hQ, hp⟩ := huP n
    exact ⟨(ν, Q), hν, hQ, hp, hle⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Euc N × Set (Euc N), ∀ n, (f n).1 ∈ S ∧
      (f n).2 ∈ ObstacleClass K x₀ r₀ (f n).1 ∧
      perimeter (f n).2 (Metric.ball x₀ r₀ \ K) = u n ∧ u n ≤ C :=
    ⟨fun n => Classical.choose (h1 n), fun n => Classical.choose_spec (h1 n)⟩
  have hsubseq : ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((fun n => (f n).1) ∘ φ) atTop (𝓝 a) :=
    hS.tendsto_subseq (fun n => (hf n).1)
  obtain ⟨ν, hνS, φ, hφ, hφlim⟩ := hsubseq
  have hBV : Metric.ball x₀ r₀ ∩ (Metric.ball x₀ r₀ \ K) = Metric.ball x₀ r₀ \ K :=
    Set.ext fun y => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hfr : frontier (Metric.ball x₀ r₀ \ K) ∩ Metric.ball x₀ r₀ ⊆ K := by
    intro y hy
    refine Classical.byContradiction (fun hyK => ?_)
    have h2 : y ∈ closure (Metric.ball x₀ r₀ \ K) \ (Metric.ball x₀ r₀ \ K) := by
      rw [← hVo.frontier_eq]
      exact hy.1
    exact h2.2 ⟨hy.2, hyK⟩
  have hbound : ∀ n, perimeter ((f (φ n)).2 ∩ (Metric.ball x₀ r₀ \ K)) (Metric.ball x₀ r₀) ≤
      C + hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) := by
    intro n
    obtain ⟨_, hQ, hp, hle⟩ := hf (φ n)
    have hg := s3_glue ext (Q := (f (φ n)).2) (U := Metric.ball x₀ r₀)
      (V := Metric.ball x₀ r₀ \ K) (Z := K) Metric.isOpen_ball hVo hQ.1
      (by rw [hBV, hp]; exact lt_of_le_of_lt hle hCfin) hfr
    rw [hBV, hp] at hg
    exact hg.trans (add_le_add hle le_rfl)
  have hcut : ∀ n, (f (φ n)).2 ∩ (Metric.ball x₀ r₀ \ K) ∈
      ObstacleClass K x₀ r₀ (f (φ n)).1 := fun n =>
    s3_cut_mem hr₀ hVo (hSopt _ (hf (φ n)).1) (hf (φ n)).2.1
  obtain ⟨ψ, L, hψ, hLm, hLB, hL1, hlsc⟩ := ext.mag12_bv_compactness (Metric.ball x₀ r₀)
    (fun n => (f (φ n)).2 ∩ (Metric.ball x₀ r₀ \ K))
    (C + hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀)) Metric.isOpen_ball
    (ENNReal.add_lt_top.mpr ⟨hCfin, hK_fin⟩)
    (fun n => ⟨(hcut n).1, fun y hy => hy.2.1, hbound n⟩)
  have hνlim : Tendsto (fun k => (f (φ (ψ k))).1) atTop (𝓝 ν) :=
    hφlim.comp hψ.tendsto_atTop
  have hnorm : ∀ k, ‖(f (φ (ψ k))).1‖ = 1 := fun k =>
    mem_sphere_zero_iff_norm.mp (hSopt _ (hf (φ (ψ k))).1).1
  have hconv : ∀ D : Set (Euc N), IsCompact D → D ⊆ Metric.ball x₀ r₀ →
      Tendsto (fun k => (volume (symmDiff ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K)) L ∩
        D)).toReal) atTop (𝓝 0) := hL1
  have hpos : volume (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) ν \ L) = 0 :=
    s3_cap_null (betaK K x₀ r₀ * r₀) (νs := fun k => (f (φ (ψ k))).1)
      (Qs := fun k => (f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))
      hnorm hνlim hconv (fun k => (hcut (ψ k)).2.2.1)
  have hnorm' : ∀ k, ‖-(f (φ (ψ k))).1‖ = 1 := fun k => by
    rw [norm_neg]
    exact hnorm k
  have hconv' : ∀ D : Set (Euc N), IsCompact D → D ⊆ Metric.ball x₀ r₀ →
      Tendsto (fun k => (volume (symmDiff ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))ᶜ Lᶜ ∩
        D)).toReal) atTop (𝓝 0) := by
    intro D hD hDB
    refine (hconv D hD hDB).congr (fun k => ?_)
    rw [s3_symm_compl]
  have hD' : ∀ k, volume (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) (-(f (φ (ψ k))).1) \
      ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))ᶜ) = 0 := by
    intro k
    rw [s3_flip]
    exact (hcut (ψ k)).2.2.2
  have hneg : volume (polarCapPos x₀ r₀ (betaK K x₀ r₀ * r₀) (-ν) \ Lᶜ) = 0 :=
    s3_cap_null (betaK K x₀ r₀ * r₀) (νs := fun k => -(f (φ (ψ k))).1)
      (Qs := fun k => ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))ᶜ)
      hnorm' hνlim.neg hconv' hD'
  rw [s3_flip] at hneg
  have hPV : perimeter L (Metric.ball x₀ r₀ \ K) ≤ m := by
    have h := hlsc (Metric.ball x₀ r₀ \ K) hVo Set.diff_subset
    have heq : ∀ k, perimeter ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))
        (Metric.ball x₀ r₀ \ K) = u (φ (ψ k)) := by
      intro k
      have hc : perimeter ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))
          (Metric.ball x₀ r₀ \ K) = perimeter (f (φ (ψ k))).2 (Metric.ball x₀ r₀ \ K) :=
        s3_perim_congr (Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩)
      rw [hc]
      exact (hf (φ (ψ k))).2.2.1
    have hl0 : Tendsto (fun k => u (φ (ψ k))) atTop (𝓝 m) :=
      hu.comp (hφ.comp hψ).tendsto_atTop
    have hl : Tendsto (fun k => perimeter ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))
        (Metric.ball x₀ r₀ \ K)) atTop (𝓝 m) := hl0.congr (fun k => (heq k).symm)
    exact h.trans (le_of_eq hl.liminf_eq)
  have hPB : perimeter L (Metric.ball x₀ r₀) ≤
      C + hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) := by
    have h := hlsc (Metric.ball x₀ r₀) Metric.isOpen_ball (fun y hy => hy)
    have hl2 : Filter.liminf (fun k => perimeter ((f (φ (ψ k))).2 ∩ (Metric.ball x₀ r₀ \ K))
        (Metric.ball x₀ r₀)) atTop ≤
        Filter.liminf (fun _ : ℕ => C + hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀)) atTop :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall (fun k => hbound (ψ k)))
    rw [Filter.liminf_const] at hl2
    exact h.trans hl2
  refine ⟨ν, hνS, L, ⟨hLm, hLB, hpos, hneg⟩,
    lt_of_le_of_lt hPB (ENNReal.add_lt_top.mpr ⟨hCfin, hK_fin⟩),
    (hPV.trans hmC).trans (le_of_eq hCdef), ?_⟩
  intro ν' hν' Q hQ
  rcases le_total (perimeter Q (Metric.ball x₀ r₀ \ K)) C with h | h
  · exact hPV.trans (hmin _ ⟨h, ν', hν', Q, hQ, rfl⟩)
  · exact hPV.trans (hmC.trans h)

/-- **Theorem 3.1 (Part 1, Fixed Optimal Normal)**:
For any relatively closed coral set `K` in `B(x₀, r₀)` with `x₀ ∈ K`, `β_K(x₀, r₀) ≤ 1/2`,
`H^{N-1}(K ∩ B(x₀, r₀)) < ∞`, and any fixed optimal unit normal `ν` of `K` in `B(x₀, r₀)`,
there exists `Ωstar ∈ ObstacleClass K x₀ r₀ ν` attaining the minimum of `perimeter · (B(x₀, r₀) \ K)`
over `ObstacleClass K x₀ r₀ ν`, with finite total perimeter in `B(x₀, r₀)` and
`perimeter Ωstar (B(x₀, r₀) \ K) ≤ ENNReal.ofReal (unitBallVol (N - 1) * r₀ ^ (N - 1))`. -/
theorem theorem_3_1_part1_fixed {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K : Set (Euc N)} {x₀ ν : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hK_cl : IsRelClosedIn K (Metric.ball x₀ r₀))
    (hx₀ : x₀ ∈ K) (hβ : betaK K x₀ r₀ ≤ 1 / 2)
    (hK_fin : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤)
    (hν : IsOptimalNormal K x₀ r₀ ν) :
    ∃ Ωstar ∈ ObstacleClass K x₀ r₀ ν,
      perimeter Ωstar (Metric.ball x₀ r₀) < ⊤ ∧
      perimeter Ωstar (Metric.ball x₀ r₀ \ K) ≤
        ENNReal.ofReal (unitBallVol (N - 1) * r₀ ^ (N - 1)) ∧
      ∀ Q ∈ ObstacleClass K x₀ r₀ ν,
        perimeter Ωstar (Metric.ball x₀ r₀ \ K) ≤ perimeter Q (Metric.ball x₀ r₀ \ K) := by
  have hSopt : ∀ μ ∈ ({ν} : Set (Euc N)), IsOptimalNormal K x₀ r₀ μ := by
    intro μ hμ
    rw [Set.mem_singleton_iff.mp hμ]
    exact hν
  obtain ⟨ν', hν', Ωs, hΩ, h1, h2, h3⟩ := s3_main ext hr₀ hK_cl hK_fin
    (isCompact_singleton (x := ν)) (Set.singleton_nonempty ν) hSopt
  rw [Set.mem_singleton_iff.mp hν'] at hΩ
  exact ⟨Ωs, hΩ, h1, h2, fun Q hQ => h3 ν (Set.mem_singleton ν) Q hQ⟩

/-- **Theorem 3.1 (Part 1, Global Minimizer)**:
Under the same hypotheses, there exists a global minimizing pair `(νstar, Ωstar)` with
`IsOptimalNormal K x₀ r₀ νstar` and `Ωstar ∈ ObstacleClass K x₀ r₀ νstar` minimizing
`perimeter Q (B(x₀, r₀) \ K)` jointly over all optimal unit normals `ν` and all
`Q ∈ ObstacleClass K x₀ r₀ ν`. -/
theorem theorem_3_1_part1_global {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K : Set (Euc N)} {x₀ : Euc N} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hK_cl : IsRelClosedIn K (Metric.ball x₀ r₀))
    (hx₀ : x₀ ∈ K) (hβ : betaK K x₀ r₀ ≤ 1 / 2)
    (hK_fin : hausdorffEuc (N - 1) (K ∩ Metric.ball x₀ r₀) < ⊤) :
    ∃ (νstar : Euc N) (Ωstar : Set (Euc N)),
      IsOptimalNormal K x₀ r₀ νstar ∧
      Ωstar ∈ ObstacleClass K x₀ r₀ νstar ∧
      perimeter Ωstar (Metric.ball x₀ r₀) < ⊤ ∧
      perimeter Ωstar (Metric.ball x₀ r₀ \ K) ≤
        ENNReal.ofReal (unitBallVol (N - 1) * r₀ ^ (N - 1)) ∧
      ∀ (ν : Euc N) (Q : Set (Euc N)),
        IsOptimalNormal K x₀ r₀ ν → Q ∈ ObstacleClass K x₀ r₀ ν →
        perimeter Ωstar (Metric.ball x₀ r₀ \ K) ≤ perimeter Q (Metric.ball x₀ r₀ \ K) := by
  obtain ⟨ν₀, hν₀⟩ := exists_optimal_normal_betaK hN K x₀ r₀ hr₀ hx₀
  obtain ⟨ν', hν', Ωs, hΩ, h1, h2, h3⟩ := s3_main ext hr₀ hK_cl hK_fin
    (s3_opt_compact hr₀ hx₀) ⟨ν₀, hν₀⟩ (fun μ hμ => hμ)
  exact ⟨ν', Ωs, hν', hΩ, h1, h2, fun ν Q hν hQ => h3 ν hν Q hQ⟩

end Griffith325
end
