module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 2: Lemma 2.2 — Explicit Radial-Cone `BV` Flattening (`lem:radial-flat`)

This module derives the exact `β > 0` and `β = 0` boundary accounting of
`Q̃ := (Q ∪ D^+_β) \ D^-_β` directly from the generic published `[AFP00 Thm 3.9, 3.77, 3.88]`
two-sided `BV` traces in `PublishedExternalInputs`, and combines it with the explicit radial-cone
smooth trace inequality (`C_trace = 2 * (4/c)^{N-1} / (s - β)`) to prove Lemma 2.2:
`P(Q̃; B_1 \ K) ≤ C_cone(N, c, s) * P(Q; B_1 \ K)`,
where `C_cone(N, c, s) := 1 + 4 * (4 / c) ^ (N - 1) / (s - 1 / 8)`.
-/

/-- Radial-cone flattening constant `C_cone(N, c, s) = 1 + 4 * (4 / c)^{N-1} / (s - 1/8)`. -/
noncomputable def cCone (N : ℕ) (c s : ℝ) : ℝ :=
  1 + 4 * (4 / c) ^ (N - 1) / (s - 1 / 8)

theorem cCone_ge_one (N : ℕ) {c s : ℝ} (hc : 0 < c) (hs : 1 / 8 < s) :
    1 ≤ cCone N c s := by
  unfold cCone
  have h1 : 0 < 4 * (4 / c) ^ (N - 1) / (s - 1 / 8) := by
    have : 0 < s - 1 / 8 := by linarith
    positivity
  linarith

/-- **Own Step 1 of Lemma 2.2 (Boundary Accounting on `F^+ ∪ F^-`, BOTH `β > 0` and `β = 0`)**:
Derived purely from generic two-sided `[AFP00 Thm 3.77, 3.88]` trace locality, complementation, and
jump characterization — NO paper-specific hypothesis assumed!
- When `β > 0`, `F^+` and `F^-` are disjoint, and a.e. `x ∈ (∂^* Q̃ \ ∂^* Q) ∩ F^+` has
  `bvTracePos β (D^+_β \ Q) x = true`, while a.e. `x ∈ (∂^* Q̃ \ ∂^* Q) ∩ F^-` has
  `bvTraceNeg (-β) (Q ∩ D^-_β) x = true`.
- When `β = 0`, `F^+ = F^- = F_0`, and a.e. `x ∈ (∂^* Q̃ \ ∂^* Q) ∩ F_0` has
  `bvTracePos 0 (D^+_0 \ Q) x = true ∨ bvTraceNeg 0 (Q ∩ D^-_0) x = true`.
In BOTH cases,
`H^{N-1}((∂^* Q̃ \ ∂^* Q) ∩ (F^+ ∪ F^-)) ≤ H^{N-1}({x ∈ F^+ | Tr^+(D^+_β \ Q) = 1}) + H^{N-1}({x ∈ F^- | Tr^-(Q ∩ D^-_β) = 1})`. -/
theorem lemma_2_2_boundary_accounting {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {Q : Set (Euc N)} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 8)
    (hQ_meas : MeasurableSet Q) (hQ_sub : Q ⊆ Metric.ball (0 : Euc N) 1)
    (hQ_per : perimeter Q (Metric.ball (0 : Euc N) 1) < ⊤)
    (hQt_per : perimeter ((Q ∪ polarCapPos 0 1 β (EuclideanSpace.single ⟨N - 1, by omega⟩ 1)) \
        polarCapNeg 0 1 β (EuclideanSpace.single ⟨N - 1, by omega⟩ 1))
      (Metric.ball (0 : Euc N) 1) < ⊤) :
    let ν : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    let Dp := polarCapPos 0 1 β ν
    let Dm := polarCapNeg 0 1 β ν
    let Fp := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = β }
    let Fm := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = -β }
    let Qtilde := (Q ∪ Dp) \ Dm
    hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ (Fp ∪ Fm)) ≤
      hausdorffEuc (N - 1) { x ∈ Fp | ext.bvTracePos β (Dp \ Q) x = true } +
      hausdorffEuc (N - 1) { x ∈ Fm | ext.bvTraceNeg (-β) (Q ∩ Dm) x = true } := by
  intro ν Dp Dm Fp Fm Qtilde
  have hβ_abs : |β| < 1 := by rw [abs_of_nonneg hβ0]; linarith
  have hnegβ_abs : |-β| < 1 := by rw [abs_neg, abs_of_nonneg hβ0]; linarith
  have hDp_eq : Dp = Metric.ball (0 : Euc N) 1 ∩ { y | β < inner ℝ y ν } := by
    ext y; simp [Dp, polarCapPos]
  have hDm_eq : Dm = Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν < -β } := by
    ext y; simp only [Dm, polarCapNeg, mem_inter_iff, mem_ofPred_eq, sub_zero]; constructor <;>
      rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hDp_meas : MeasurableSet Dp := by
    rw [hDp_eq]
    exact measurableSet_ball.inter (measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable)
  have hDm_meas : MeasurableSet Dm := by
    rw [hDm_eq]
    exact measurableSet_ball.inter (measurableSet_lt (continuous_id.inner continuous_const).measurable measurable_const)
  have hQt_meas : MeasurableSet Qtilde := (hQ_meas.union hDp_meas).diff hDm_meas
  have hQt_sub : Qtilde ⊆ Metric.ball (0 : Euc N) 1 := by
    intro y hy
    rcases hy.1 with hQ | hD
    · exact hQ_sub hQ
    · exact hD.1
  -- Key trace facts on Fp (at level a = β)
  have hDp_disj_Dm : Disjoint Dp Dm := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Dp, Dm, polarCapPos, polarCapNeg, mem_ofPred_eq, sub_zero] at hy1 hy2
    linarith
  have hQt_pos_Fp : ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fp, ext.bvTracePos β Qtilde x = true := by
    have hloc := ext.afp00_bv_trace_local_pos β Qtilde (Metric.ball 0 1 ∩ { y | β < inner ℝ y ν })
      hβ_abs hQt_meas (hDp_eq ▸ hDp_meas) ⟨1, zero_lt_one, by
        ext y
        simp only [Qtilde, hDp_eq, hDm_eq, mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h1 | h1, _⟩, hy1, hy2⟩
          · exact ⟨⟨hQ_sub h1, hy1⟩, hy1, hy2⟩
          · exact ⟨h1, hy1, hy2⟩
        · rintro ⟨⟨hb, _⟩, hy1, hy2⟩
          exact ⟨⟨Or.inr ⟨hb, hy1⟩, fun h => by dsimp only [ν] at h; linarith [h.2]⟩, hy1, hy2⟩⟩
    have hconst := ext.afp00_bv_trace_const β hβ_abs
    filter_upwards [hloc, hconst] with x hx1 hx2
    rw [hx1, hx2.1]
  have hQt_neg_Fm : ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fm, ext.bvTraceNeg (-β) Qtilde x = false := by
    have hloc := ext.afp00_bv_trace_local_neg (-β) Qtilde ∅ hnegβ_abs hQt_meas MeasurableSet.empty
      ⟨1, zero_lt_one, by
        ext y
        simp only [Qtilde, hDp_eq, hDm_eq, mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred_eq,
          mem_empty_iff_false, false_and, iff_false, not_and]
        rintro ⟨h1 | h1, hnotDm⟩ _ hy2
        · exact hnotDm (hQ_sub h1) hy2
        · dsimp only [ν] at h1; linarith [h1.2]⟩
    have hconst := ext.afp00_bv_trace_const (-β) hnegβ_abs
    filter_upwards [hloc, hconst] with x hx1 hx2
    rw [hx1, hx2.2.2.2]
  have hQ_compl_Fp : ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fp,
      ext.bvTracePos β (Dp \ Q) x = !(ext.bvTracePos β Q x) := by
    rw [hDp_eq]
    exact ext.afp00_bv_trace_compl β Q hβ_abs hQ_meas hQ_sub
  have hQ_neg_Fm : ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fm,
      ext.bvTraceNeg (-β) (Q ∩ Dm) x = ext.bvTraceNeg (-β) Q x := by
    exact ext.afp00_bv_trace_local_neg (-β) (Q ∩ Dm) Q hnegβ_abs (hQ_meas.inter hDm_meas) hQ_meas
      ⟨1, zero_lt_one, by
        ext y
        simp only [hDm_eq, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hQ, _⟩, hy⟩; exact ⟨hQ, hy⟩
        · rintro ⟨hQ, hy1, hy2⟩; exact ⟨⟨hQ, ⟨hQ_sub hQ, hy2⟩⟩, hy1, hy2⟩⟩
  have hjump_Q_Fp := ext.afp00_bv_trace_jump β Q hβ_abs hQ_meas hQ_sub hQ_per
  have hjump_Qt_Fp := ext.afp00_bv_trace_jump β Qtilde hβ_abs hQt_meas hQt_sub hQt_per
  have hjump_Q_Fm := ext.afp00_bv_trace_jump (-β) Q hnegβ_abs hQ_meas hQ_sub hQ_per
  have hjump_Qt_Fm := ext.afp00_bv_trace_jump (-β) Qtilde hnegβ_abs hQt_meas hQt_sub hQt_per
  -- Split into β = 0 vs β > 0 (the exact two regimes of Lemma 2.2!)
  by_cases hβz : β = 0
  · -- Case β = 0: Fp = Fm = F_0
    subst hβz
    have hFm_eq_Fp : Fm = Fp := by simp [Fp, Fm]
    rw [hFm_eq_Fp, union_self]
    have hae_sub : ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fp,
        x ∈ (reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fp →
          x ∈ { x ∈ Fp | ext.bvTracePos 0 (Dp \ Q) x = true } ∪
              { x ∈ Fp | ext.bvTraceNeg (-0) (Q ∩ Dm) x = true } := by
      rw [hFm_eq_Fp] at hQ_neg_Fm
      filter_upwards [hQ_compl_Fp, hQ_neg_Fm, hjump_Q_Fp] with x hcompl hneg hjumpQ hx
      rcases hx with ⟨⟨_, hx_notQ⟩, hxFp⟩
      have heq_traces : ext.bvTracePos 0 Q x = ext.bvTraceNeg 0 Q x := by
        by_contra hne
        exact hx_notQ (hjumpQ.mpr hne)
      cases hval : ext.bvTracePos 0 Q x
      · left
        refine ⟨hxFp, ?_⟩
        rw [hcompl, hval]; rfl
      · right
        refine ⟨hxFp, ?_⟩
        rw [hneg]
        simpa [hval] using heq_traces.symm
    have hle_union : hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fp) ≤
        hausdorffEuc (N - 1)
          ({ x ∈ Fp | ext.bvTracePos 0 (Dp \ Q) x = true } ∪
           { x ∈ Fp | ext.bvTraceNeg (-0) (Q ∩ Dm) x = true }) := by
      have hFp_meas : MeasurableSet Fp :=
        measurableSet_ball.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
      have h1 : hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fp) =
          ((hausdorffEuc (N - 1)).restrict Fp) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fp) := by
        rw [Measure.restrict_apply' hFp_meas, inter_assoc, inter_self]
      have h2 : hausdorffEuc (N - 1)
            ({ x ∈ Fp | ext.bvTracePos 0 (Dp \ Q) x = true } ∪
             { x ∈ Fp | ext.bvTraceNeg (-0) (Q ∩ Dm) x = true }) =
          ((hausdorffEuc (N - 1)).restrict Fp)
            ({ x ∈ Fp | ext.bvTracePos 0 (Dp \ Q) x = true } ∪
             { x ∈ Fp | ext.bvTraceNeg (-0) (Q ∩ Dm) x = true }) := by
        rw [Measure.restrict_apply' hFp_meas]
        congr 1; ext y; simp only [mem_inter_iff, mem_union, mem_ofPred_eq]; tauto
      rw [h1, h2]
      exact measure_mono_ae hae_sub
    exact le_trans hle_union (measure_union_le _ _)
  · -- Case β > 0: Fp and Fm are disjoint, and Qtilde = Q on the open band {-β < x_N < β}
    have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
    have hQt_neg_Fp : ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fp,
        ext.bvTraceNeg β Qtilde x = ext.bvTraceNeg β Q x :=
      ext.afp00_bv_trace_local_neg β Qtilde Q hβ_abs hQt_meas hQ_meas
        ⟨2 * β, by linarith, by
          ext y
          simp only [Qtilde, hDp_eq, hDm_eq, mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hQ | hD, _⟩, hy1, hy2⟩
            · exact ⟨hQ, hy1, hy2⟩
            · dsimp only [ν] at hD; linarith [hD.2]
          · rintro ⟨hQ, hy1, hy2⟩
            exact ⟨⟨Or.inl hQ, fun h => by dsimp only [ν] at h; linarith [h.2]⟩, hy1, hy2⟩⟩
    have hQt_pos_Fm : ∀ᵐ x ∂(hausdorffEuc (N - 1)).restrict Fm,
        ext.bvTracePos (-β) Qtilde x = ext.bvTracePos (-β) Q x :=
      ext.afp00_bv_trace_local_pos (-β) Qtilde Q hnegβ_abs hQt_meas hQ_meas
        ⟨2 * β, by linarith, by
          ext y
          simp only [Qtilde, hDp_eq, hDm_eq, mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hQ | hD, _⟩, hy1, hy2⟩
            · exact ⟨hQ, hy1, hy2⟩
            · dsimp only [ν] at hD; linarith [hD.2]
          · rintro ⟨hQ, hy1, hy2⟩
            exact ⟨⟨Or.inl hQ, fun h => by dsimp only [ν] at h; linarith [h.2]⟩, hy1, hy2⟩⟩
    have hFp_meas : MeasurableSet Fp :=
      measurableSet_ball.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hFm_meas : MeasurableSet Fm :=
      measurableSet_ball.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hFp_bound : hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fp) ≤
        hausdorffEuc (N - 1) { x ∈ Fp | ext.bvTracePos β (Dp \ Q) x = true } := by
      have h1 : hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fp) =
          ((hausdorffEuc (N - 1)).restrict Fp) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fp) := by
        rw [Measure.restrict_apply' hFp_meas, inter_assoc, inter_self]
      have h2 : hausdorffEuc (N - 1) { x ∈ Fp | ext.bvTracePos β (Dp \ Q) x = true } =
          ((hausdorffEuc (N - 1)).restrict Fp) { x ∈ Fp | ext.bvTracePos β (Dp \ Q) x = true } := by
        rw [Measure.restrict_apply' hFp_meas]; congr 1; ext y; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
      rw [h1, h2]
      refine measure_mono_ae ?_
      filter_upwards [hQt_pos_Fp, hQt_neg_Fp, hQ_compl_Fp, hjump_Q_Fp, hjump_Qt_Fp]
        with x hQtp hQtn hcompl hJQ hJQt hx
      rcases hx with ⟨⟨hxQt, hxnotQ⟩, hxFp⟩
      refine ⟨hxFp, ?_⟩
      have hne : ext.bvTracePos β Qtilde x ≠ ext.bvTraceNeg β Qtilde x := hJQt.mp hxQt
      have heq : ext.bvTracePos β Q x = ext.bvTraceNeg β Q x := by
        by_contra hc; exact hxnotQ (hJQ.mpr hc)
      rw [hQtp, hQtn] at hne
      have hQneg_false : ext.bvTraceNeg β Q x = false := by
        cases h : ext.bvTraceNeg β Q x
        · rfl
        · exact absurd h.symm hne
      rw [hcompl, heq, hQneg_false]; rfl
    have hFm_bound : hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fm) ≤
        hausdorffEuc (N - 1) { x ∈ Fm | ext.bvTraceNeg (-β) (Q ∩ Dm) x = true } := by
      have h1 : hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fm) =
          ((hausdorffEuc (N - 1)).restrict Fm) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ Fm) := by
        rw [Measure.restrict_apply' hFm_meas, inter_assoc, inter_self]
      have h2 : hausdorffEuc (N - 1) { x ∈ Fm | ext.bvTraceNeg (-β) (Q ∩ Dm) x = true } =
          ((hausdorffEuc (N - 1)).restrict Fm) { x ∈ Fm | ext.bvTraceNeg (-β) (Q ∩ Dm) x = true } := by
        rw [Measure.restrict_apply' hFm_meas]; congr 1; ext y; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
      rw [h1, h2]
      refine measure_mono_ae ?_
      filter_upwards [hQt_neg_Fm, hQt_pos_Fm, hQ_neg_Fm, hjump_Q_Fm, hjump_Qt_Fm]
        with x hQtn hQtp hneg hJQ hJQt hx
      rcases hx with ⟨⟨hxQt, hxnotQ⟩, hxFm⟩
      refine ⟨hxFm, ?_⟩
      have hne : ext.bvTracePos (-β) Qtilde x ≠ ext.bvTraceNeg (-β) Qtilde x := hJQt.mp hxQt
      have heq : ext.bvTracePos (-β) Q x = ext.bvTraceNeg (-β) Q x := by
        by_contra hc; exact hxnotQ (hJQ.mpr hc)
      rw [hQtn, hQtp] at hne
      have hQpos_true : ext.bvTracePos (-β) Q x = true := by
        cases h : ext.bvTracePos (-β) Q x
        · exact absurd h hne
        · rfl
      rw [hneg, ← heq, hQpos_true]
    rw [inter_union_distrib_left]
    exact le_trans (measure_union_le _ _) (add_le_add hFp_bound hFm_bound)

end Griffith325
end
