module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Proofs.Sec2_RadialFlat
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace Griffith325

/-!
# Section 2 (Part 2): Smooth Radial-Cone Trace Inequality & Full Lemma 2.2 (`lem:radial-flat`)

Proves the smooth radial-cone trace estimate on `D^±_β(0, 1; e_N)` using the explicit cone map
`Φ(y', t) := (1 - t)(y', ±β) + t (±s e_N)` (`t ∈ [0, 1 - c/4]`), and combines it with
`lemma_2_2_boundary_accounting` and `[AFP00 Thm 3.9, 3.61, 3.88]` to establish Lemma 2.2:
`P(Q̃; B_1 \ K) ≤ C_cone(N, c, s) * P(Q; B_1 \ K)`.
-/

private lemma cone_orthogonal_volume {N : ℕ} (K : Submodule ℝ (Euc N))
    (R : ℝ ≃ₗᵢ[ℝ] K) (T : Euc (N - 1) ≃ₗᵢ[ℝ] K.orthogonal) :
    MeasurePreserving
      (fun q : ℝ × Euc (N - 1) => (T q.2 : Euc N) + (R q.1 : Euc N))
      (volume.prod volume) volume := by
  let e := MeasurableEquiv.toLp 2 (K × K.orthogonal)
  have he : MeasurePreserving e.symm volume volume :=
    WithLp.volume_preserving_ofLp _ _
  have hprod : MeasurePreserving (Prod.map R T)
      (volume.prod volume) (volume.prod volume) :=
    R.measurePreserving.prod T.measurePreserving
  let S : WithLp 2 (K × K.orthogonal) →ₗ[ℝ] Euc N :=
    { toFun := fun q => (q.ofLp.1 : Euc N) + (q.ofLp.2 : Euc N)
      map_add' := by
        intro x y
        exact add_add_add_comm (x.ofLp.1 : Euc N) (y.ofLp.1 : Euc N)
          (x.ofLp.2 : Euc N) (y.ofLp.2 : Euc N)
      map_smul' := by
        intro a x
        exact (smul_add a (x.ofLp.1 : Euc N) (x.ofLp.2 : Euc N)).symm }
  have hS : Function.Surjective S := by
    intro x
    obtain ⟨q, hq⟩ := (K.measurableEquivProd (0 : Euc N)).symm.surjective x
    rw [K.measurableEquivProd_symm_apply] at hq
    change (q.1 : Euc N) + (q.2 : Euc N) + 0 = x at hq
    rw [add_zero] at hq
    exact ⟨e q, hq⟩
  let J : WithLp 2 (K × K.orthogonal) →ₗᵢ[ℝ] Euc N :=
    { toLinearMap := S
      norm_map' := by
        intro q
        let x : Euc N := q.ofLp.1
        let y : Euc N := q.ofLp.2
        have hxy : inner ℝ x y = 0 := q.ofLp.2.property _ q.ofLp.1.property
        have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
        have hsq : ‖x + y‖ ^ 2 = ‖q‖ ^ 2 := by
          calc
            ‖x + y‖ ^ 2 = inner ℝ (x + y) (x + y) := by
              rw [real_inner_self_eq_norm_sq]
            _ = inner ℝ x x + inner ℝ y y := by
              rw [inner_add_left, inner_add_right, inner_add_right,
                hxy, hyx, add_zero, zero_add]
            _ = inner ℝ q q := by rfl
            _ = ‖q‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
        change ‖x + y‖ = ‖q‖
        nlinarith [norm_nonneg (x + y), norm_nonneg q] }
  let J' := LinearIsometryEquiv.ofSurjective J hS
  have heq : (fun q : ℝ × Euc (N - 1) => (T q.2 : Euc N) + (R q.1 : Euc N)) =
      J' ∘ (e ∘ Prod.map R T) := by
    funext q
    exact add_comm (T q.2 : Euc N) (R q.1 : Euc N)
  rw [heq]
  exact J'.measurePreserving.comp (he.symm.comp hprod)

private lemma cone_coordinates {N : ℕ} (hN : 2 ≤ N)
    (ν : Euc N) (hν : ‖ν‖ = 1) :
    ∃ L : Euc (N - 1) →ₗᵢ[ℝ] Euc N,
      (∀ y, inner ℝ (L y) ν = 0) ∧
      (∀ x, inner ℝ x ν = 0 → ∃ y, L y = x) ∧
      MeasurePreserving
        (fun q : ℝ × Euc (N - 1) => L q.2 + q.1 • ν)
        (volume.prod volume) volume := by
  let K : Submodule ℝ (Euc N) := Submodule.span ℝ {ν}
  have hmem : ν ∈ K := Submodule.subset_span (Set.mem_singleton ν)
  let R₀ : ℝ →ₗᵢ[ℝ] K :=
    { toLinearMap := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ν).codRestrict K
        (fun t => K.smul_mem t hmem)
      norm_map' := fun t => by
        change ‖t • ν‖ = ‖t‖
        rw [norm_smul, hν, mul_one] }
  have hR : Function.Surjective R₀ := by
    intro x
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨t, Subtype.ext ht⟩
  let R : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.ofSurjective R₀ hR
  have hK : Module.finrank ℝ K = 1 :=
    R.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self ℝ)
  have hdim : Module.finrank ℝ K.orthogonal = N - 1 := by
    have h := K.finrank_add_finrank_orthogonal
    rw [hK, finrank_euclideanSpace_fin] at h
    have h' : 1 + (N - 1) = N := by omega
    exact Nat.add_left_cancel (h.trans h'.symm)
  let B := (stdOrthonormalBasis ℝ K.orthogonal).reindex (finCongr hdim)
  let T : Euc (N - 1) ≃ₗᵢ[ℝ] K.orthogonal := B.repr.symm
  let L : Euc (N - 1) →ₗᵢ[ℝ] Euc N :=
    { toLinearMap := K.orthogonal.subtype.comp T.toLinearEquiv.toLinearMap
      norm_map' := fun y => T.norm_map y }
  refine ⟨L, ?_, ?_, cone_orthogonal_volume K R T⟩
  · intro y
    rw [real_inner_comm]
    exact (T y).property ν hmem
  · intro x hx
    have hx' : x ∈ K.orthogonal := by
      intro w hw
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [inner_smul_left, real_inner_comm, hx, mul_zero]
    refine ⟨T.symm ⟨x, hx'⟩, ?_⟩
    exact congrArg (fun w : K.orthogonal => (w : Euc N))
      (T.apply_symm_apply ⟨x, hx'⟩)

private lemma cone_packing_centers {d : ℕ} (S : Set (Euc d)) (r : ℝ) :
    ∃ C : Set (Euc d), C.Countable ∧
      (0 < r → C ⊆ S ∧ C.PairwiseDisjoint (fun x => Metric.ball x r) ∧
        S ⊆ ⋃ i : C, Metric.ball i.val (2 * r)) := by
  by_cases hr : 0 < r
  case neg => exact ⟨∅, Set.countable_empty, fun h => (hr h).elim⟩
  let P := {A : Set (Euc d) | A ⊆ S ∧
    A.Pairwise (fun x y => 2 * r ≤ dist x y)}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c →
      ∃ ub ∈ P, ∀ a ∈ c, a ⊆ ub := by
    intro c hc hcc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun a ha => Set.subset_sUnion_of_mem ha⟩
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := Set.mem_sUnion.mp hx
      exact (hc ha).1 hxa
    · intro x hx y hy hxy
      obtain ⟨a, ha, hxa⟩ := Set.mem_sUnion.mp hx
      obtain ⟨b, hb, hyb⟩ := Set.mem_sUnion.mp hy
      by_cases hab : a = b
      · subst b
        exact (hc ha).2 hxa hyb hxy
      rcases hcc ha hb hab with hab' | hba'
      · exact (hc hb).2 (hab' hxa) hyb hxy
      · exact (hc ha).2 hxa (hba' hyb) hxy
  obtain ⟨C, hC, hmax⟩ := zorn_subset P hchain
  have hdis : C.PairwiseDisjoint (fun x => Metric.ball x r) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr ?_
    intro z hzx hzy
    have hxz : dist z x < r := hzx
    have hyz : dist z y < r := hzy
    have hsep := hC.2 hx hy hxy
    have htri := dist_triangle x z y
    rw [dist_comm x z] at htri
    linarith
  have hcount : C.Countable := by
    apply hdis.countable_of_isOpen <;> intros
    all_goals first | exact isOpen_ball | exact ⟨_, Metric.mem_ball_self hr⟩
  refine ⟨C, hcount, fun _ => ⟨hC.1, hdis, ?_⟩⟩
  intro x hx
  have hnear : ∃ y ∈ C, dist x y < 2 * r := by
    by_contra! h
    have hin : insert x C ∈ P := by
      refine ⟨Set.insert_subset hx hC.1, ?_⟩
      intro y hy z hz hyz
      rcases hy with rfl | hy
      · rcases hz with rfl | hz
        · exact (hyz rfl).elim
        · exact h _ hz
      · rcases hz with rfl | hz
        · rw [dist_comm]
          exact h _ hy
        · exact hC.2 hy hz hyz
    have hsub : insert x C ⊆ C := hmax hin (Set.subset_insert _ _)
    have hxx := h x (hsub (Set.mem_insert _ _))
    rw [dist_self] at hxx
    linarith
  obtain ⟨y, hy, hxy⟩ := hnear
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

private lemma cone_packing_interior {d : ℕ} (hd : 0 < d)
    (S U : Set (Euc d)) {δ : ℝ} (hδ : 0 < δ)
    (hSU : ∀ x ∈ S, Metric.ball x δ ⊆ U) :
    volume (Metric.ball (0 : Euc d) 1) * μH[(d : ℝ)] S ≤
      ENNReal.ofReal ((4 : ℝ) ^ d) * volume U := by
  letI : NeZero d := ⟨hd.ne'⟩
  choose C hcount hC using cone_packing_centers S
  letI : ∀ r : ℝ, Countable ↥(C r) := fun r => (hcount r).to_subtype
  let t : ∀ r : ℝ, ↥(C r) → Set (Euc d) :=
    fun r i => Metric.ball i.val (2 * r)
  let v := volume (Metric.ball (0 : Euc d) 1)
  let w : ℝ → ℝ≥0∞ :=
    fun r => ∑' i : ↥(C r), ediam (t r i) ^ (d : ℝ)
  have hdiam (r : ℝ) (i : ↥(C r)) :
      ediam (t r i) ≤ ENNReal.ofReal (4 * r) := by
    refine ediam_le fun x hx y hy => ?_
    have hx' : dist x i.val < 2 * r := hx
    have hy' : dist y i.val < 2 * r := hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have htri := dist_triangle x i.val y
    rw [dist_comm i.val y] at htri
    linarith
  have hr0 : Tendsto (fun r : ℝ => ENNReal.ofReal (4 * r))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => ENNReal.ofReal (4 * r)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa using (h.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  have hcover : ∀ᶠ r in 𝓝[>] (0 : ℝ), S ⊆ ⋃ i, t r i := by
    filter_upwards [hev] with r hr
    exact (hC r hr.1).2.2
  have hH : μH[(d : ℝ)] S ≤ liminf w (𝓝[>] 0) :=
    Measure.hausdorffMeasure_le_liminf_tsum (ι := fun r => ↥(C r))
      (d : ℝ) S (fun r => ENNReal.ofReal (4 * r)) hr0 t
      (Eventually.of_forall hdiam) hcover
  refine (mul_le_mul_of_nonneg_left hH (show 0 ≤ v from bot_le)).trans ?_
  let I := {a : ℝ≥0∞ | ∀ᶠ r in 𝓝[>] (0 : ℝ), a ≤ w r}
  have heq : liminf w (𝓝[>] 0) = ⨆ a : I, a.val := by
    change sSup I = _
    exact le_antisymm
      (sSup_le fun a ha => le_iSup (fun b : I => b.val) ⟨a, ha⟩)
      (iSup_le fun a => le_sSup a.property)
  rw [heq, ENNReal.mul_iSup]
  refine iSup_le fun a => ?_
  have ha : ∀ᶠ r in 𝓝[>] (0 : ℝ), a.val ≤ w r := a.property
  obtain ⟨r, har, hr, hrδ⟩ := (ha.and hev).exists
  obtain ⟨hsub, hdis, _⟩ := hC r hr
  let B : ↥(C r) → Set (Euc d) := fun i => Metric.ball i.val r
  have hpair : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    exact hdis i.property j.property (fun h => hij (Subtype.ext h))
  have hvol : (∑' i, volume (B i)) ≤ volume U := by
    rw [← measure_iUnion hpair (fun _ => measurableSet_ball)]
    apply measure_mono
    refine Set.iUnion_subset fun i => ?_
    exact (Metric.ball_subset_ball hrδ.le).trans (hSU i.val (hsub i.property))
  have hcost (i : ↥(C r)) :
      v * ediam (t r i) ^ (d : ℝ) ≤
        ENNReal.ofReal ((4 : ℝ) ^ d) * volume (B i) := by
    rw [ENNReal.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ bot_le (hdiam r i) d) (show 0 ≤ v from bot_le)).trans ?_
    dsimp only [B]
    rw [Measure.addHaar_ball (μ := volume) (x := i.val) hr.le,
      finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_pow (show 0 ≤ 4 * r by positivity),
      mul_pow, ENNReal.ofReal_mul (show 0 ≤ (4 : ℝ) ^ d by positivity)]
    exact le_of_eq ((mul_comm v _).trans (mul_assoc _ _ _))
  calc
    v * a.val ≤ v * w r := mul_le_mul_of_nonneg_left har bot_le
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * ∑' i, volume (B i) := by
      dsimp only [w]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum hcost
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * volume U :=
      mul_le_mul_of_nonneg_left hvol bot_le

private lemma cone_packing_bound {d : ℕ} (hd : 0 < d) (S : Set (Euc d)) :
    volume (Metric.ball (0 : Euc d) 1) * μH[(d : ℝ)] S ≤
      ENNReal.ofReal ((4 : ℝ) ^ d) * volume S := by
  let v := volume (Metric.ball (0 : Euc d) 1)
  let k := ENNReal.ofReal ((4 : ℝ) ^ d)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hk' : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hopen : ∀ U : Set (Euc d), IsOpen U →
      v * μH[(d : ℝ)] U ≤ k * volume U := by
    intro U hU
    let V : ℕ → Set (Euc d) :=
      fun n => {x | Metric.ball x (1 / ((n : ℝ) + 1)) ⊆ U}
    have hmono : Monotone V := by
      intro i j hij x hx
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have hr : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (Metric.ball_subset_ball hr).trans hx
    have hcover : U ⊆ ⋃ n, V n := by
      intro x hx
      obtain ⟨r, hr, hrx⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact Set.mem_iUnion.mpr ⟨n, (Metric.ball_subset_ball hn.le).trans hrx⟩
    calc
      v * μH[(d : ℝ)] U ≤ v * μH[(d : ℝ)] (⋃ n, V n) :=
        mul_le_mul_of_nonneg_left (measure_mono hcover) bot_le
      _ = ⨆ n, v * μH[(d : ℝ)] (V n) := by
        rw [hmono.measure_iUnion, ENNReal.mul_iSup]
      _ ≤ k * volume U := by
        refine iSup_le fun n => ?_
        exact cone_packing_interior hd (V n) U
          (show 0 < 1 / ((n : ℝ) + 1) by positivity) (fun _ hx => hx)
  change v * μH[(d : ℝ)] S ≤ k * volume S
  suffices h : k⁻¹ * (v * μH[(d : ℝ)] S) ≤ volume S by
    have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ k from bot_le)
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hk hk', one_mul] at ht
  by_contra! h
  obtain ⟨U, hSU, hU, hlt⟩ := Set.exists_isOpen_lt_of_lt S _ h
  apply (not_le_of_gt hlt)
  calc
    k⁻¹ * (v * μH[(d : ℝ)] S) ≤ k⁻¹ * (v * μH[(d : ℝ)] U) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (measure_mono hSU) bot_le) bot_le
    _ ≤ k⁻¹ * (k * volume U) :=
      mul_le_mul_of_nonneg_left (hopen U hU) bot_le
    _ = volume U := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hk hk', one_mul]

private lemma cone_area_le {d N : ℕ} (hd : 0 < d)
    (e : Euc d → Euc N) (he : Isometry e) (S : Set (Euc d)) :
    hausdorffEuc d (e '' S) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * volume S := by
  let a := ENNReal.ofReal ((2 : ℝ) ^ d)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ha' : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV : ENNReal.ofReal (unitBallVol d) =
      volume (Metric.ball (0 : Euc d) 1) := by
    rw [unitBallVol, if_neg hd.ne',
      ENNReal.ofReal_toReal (ne_of_lt measure_ball_lt_top)]
  have h4 : ENNReal.ofReal ((4 : ℝ) ^ d) = a * a := by
    unfold a
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    norm_num
  rw [hausdorffEuc, if_neg hd.ne', Measure.smul_apply, smul_eq_mul,
    he.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d : (0 : ℝ) ≤ d)) S,
    ENNReal.ofReal_div_of_pos (by positivity), hV]
  change volume (Metric.ball (0 : Euc d) 1) / a * μH[(d : ℝ)] S ≤ a * volume S
  calc
    _ = a⁻¹ * (volume (Metric.ball (0 : Euc d) 1) * μH[(d : ℝ)] S) := by
      rw [div_eq_mul_inv, mul_comm _ a⁻¹, mul_assoc]
    _ ≤ a⁻¹ * (ENNReal.ofReal ((4 : ℝ) ^ d) * volume S) :=
      mul_le_mul_of_nonneg_left (cone_packing_bound hd S) bot_le
    _ = a * volume S := by
      rw [h4, mul_assoc a a, ← mul_assoc a⁻¹ a,
        ENNReal.inv_mul_cancel ha ha', one_mul]

private lemma cone_area_integral {d N : ℕ} (hd : 0 < d)
    (e : Euc d → Euc N) (he : Isometry e)
    (A : Set (Euc d)) (F : Set (Euc N)) (hcover : F ⊆ e '' A)
    (f : Euc N → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn (fun y => f (e y)) A volume) :
    (∫ x in F, f x ∂hausdorffEuc d) ≤
      (2 : ℝ) ^ d * ∫ y in A, f (e y) := by
  have hm : (hausdorffEuc d).restrict F ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) • (volume.restrict A).map e := by
    refine Measure.le_iff.mpr ?_
    intro S hS
    rw [Measure.restrict_apply hS, Measure.smul_apply,
      Measure.map_apply he.continuous.measurable hS,
      Measure.restrict_apply (hS.preimage he.continuous.measurable)]
    have hsub : S ∩ F ⊆ e '' (e ⁻¹' S ∩ A) := by
      rintro x ⟨hxS, hxF⟩
      obtain ⟨y, hy, rfl⟩ := hcover hxF
      exact ⟨y, ⟨hxS, hy⟩, rfl⟩
    exact (measure_mono hsub).trans (cone_area_le hd e he (e ⁻¹' S ∩ A))
  have hmap : Integrable f ((volume.restrict A).map e) := by
    exact (integrable_map_measure hf.measurable.aestronglyMeasurable
      he.continuous.measurable.aemeasurable).mpr hi
  have hsm : Integrable f
      (ENNReal.ofReal ((2 : ℝ) ^ d) • (volume.restrict A).map e) :=
    hmap.smul_measure ENNReal.ofReal_ne_top
  calc
    (∫ x in F, f x ∂hausdorffEuc d) ≤
        ∫ x, f x ∂(ENNReal.ofReal ((2 : ℝ) ^ d) • (volume.restrict A).map e) :=
      integral_mono_measure hm (ae_of_all _ hf0) hsm
    _ = (2 : ℝ) ^ d * ∫ y in A, f (e y) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, integral_map he.continuous.measurable.aemeasurable
          hf.measurable.aestronglyMeasurable]

private def coneLine {N : ℕ} (β s : ℝ) (p x : Euc N) (z : ℝ) : Euc N :=
  x + (z - β) • ((s - β)⁻¹ • (p - x))

private lemma cone_line_eq {N : ℕ} (β s : ℝ) (p x : Euc N) (z : ℝ) :
    coneLine β s p x z =
      (1 - (z - β) / (s - β)) • x + ((z - β) / (s - β)) • p := by
  unfold coneLine
  rw [smul_smul, ← div_eq_mul_inv, sub_smul, one_smul, smul_sub]
  abel

private lemma cone_line_coordinates {d N : ℕ}
    (L : Euc d →ₗᵢ[ℝ] Euc N) (ν : Euc N)
    {β s : ℝ} (hs : β < s) (y : Euc d) (z : ℝ) :
    coneLine β s (s • ν) (L y + β • ν) z =
      L ((1 - (z - β) / (s - β)) • y) + z • ν := by
  let t := (z - β) / (s - β)
  have ht : (1 - t) * β + t * s = z := by
    calc
      (1 - t) * β + t * s = β + t * (s - β) := by ring
      _ = z := by
        dsimp only [t]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')]
        ring
  rw [cone_line_eq]
  change (1 - t) • (L y + β • ν) + t • (s • ν) =
    L ((1 - t) • y) + z • ν
  rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, ht, map_smul]

private lemma cone_distance {N : ℕ} (ν x : Euc N) (hν : ‖ν‖ = 1)
    {β s : ℝ} (hβ : 0 ≤ β) (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 3 / 4)
    (hx : x ∈ Metric.ball (0 : Euc N) 1) (hflat : inner ℝ x ν = β) :
    ‖s • ν - x‖ ≤ 5 / 4 := by
  have hs : 0 ≤ s := by linarith
  have hp : ‖s • ν‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hν, mul_one]
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
  have hxp : inner ℝ x (s • ν) = s * β := by
    rw [inner_smul_right, hflat]
  have hpx : inner ℝ (s • ν) x = s * β := by
    rw [real_inner_comm, hxp]
  have hsq : ‖s • ν - x‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hp, hpx, hxp]
    nlinarith [mul_nonneg hs hβ, pow_le_pow_left₀ hs hs1 2,
      pow_le_pow_left₀ (norm_nonneg x) hx'.le 2]
  nlinarith [norm_nonneg (s • ν - x)]

private lemma cone_ray {N : ℕ} {β s c : ℝ}
    (hs : β < s) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4)
    (p x : Euc N) (hd : ‖p - x‖ ≤ 5 / 4)
    (u : Euc N → ℝ) (hu : ContDiff ℝ ∞ u)
    (hz : ∀ w ∈ Metric.ball p (3 * c / 4), u w = 0) :
    |u x| ≤ (2 / (s - β)) *
      ∫ z in Ioc β (β + (1 - c / 2) * (s - β)),
        ‖fderiv ℝ u (coneLine β s p x z)‖ := by
  let b := β + (1 - c / 2) * (s - β)
  let v := (s - β)⁻¹ • (p - x)
  let γ := coneLine β s p x
  let D := fun z : ℝ => fderiv ℝ u (γ z) v
  have hsb : 0 < s - β := sub_pos.mpr hs
  have hb : β ≤ b := by
    dsimp only [b]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) hsb.le)
  have hv : ‖v‖ ≤ 2 / (s - β) := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hstart : γ β = x := by simp [γ, coneLine]
  have hend : u (γ b) = 0 := by
    apply hz
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : γ b - p = -(c / 2) • (p - x) := by
      dsimp only [γ, coneLine, b]
      rw [add_sub_cancel_left, smul_smul, mul_assoc,
        mul_inv_cancel₀ hsb.ne', mul_one, sub_smul, one_smul, neg_smul]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    nlinarith
  have hγ : Continuous γ := by
    change Continuous (fun z : ℝ => x + (z - β) • v)
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hF : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hD : Continuous D := (hF.comp hγ).clm_apply continuous_const
  have hderiv : ∀ z : ℝ, HasDerivAt (fun t => u (γ t)) (D z) z := by
    intro z
    have hγ' : HasDerivAt γ v z := by
      change HasDerivAt (fun t : ℝ => x + (t - β) • v) v z
      simpa only [one_smul] using
        (((hasDerivAt_id' z).sub_const β).smul_const v).const_add x
    exact ((hu.differentiable (by simp)) (γ z)).hasFDerivAt.comp_hasDerivAt z hγ'
  have hFTC : (∫ z in β..b, D z) = u (γ b) - u (γ β) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hderiv z) (hD.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hb, hend, hstart, zero_sub] at hFTC
  have hI : IntegrableOn (fun z => ‖D z‖) (Ioc β b) volume :=
    (hD.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hJ : IntegrableOn
      (fun z => (2 / (s - β)) * ‖fderiv ℝ u (γ z)‖) (Ioc β b) volume := by
    have hcont : Continuous (fun z => (2 / (s - β)) * ‖fderiv ℝ u (γ z)‖) :=
      continuous_const.mul (hF.comp hγ).norm
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  calc
    |u x| = ‖∫ z in Ioc β b, D z‖ := by
      rw [hFTC, norm_neg, Real.norm_eq_abs]
    _ ≤ ∫ z in Ioc β b, ‖D z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in Ioc β b, (2 / (s - β)) * ‖fderiv ℝ u (γ z)‖ := by
      refine integral_mono hI hJ ?_
      intro z
      calc
        ‖D z‖ ≤ ‖fderiv ℝ u (γ z)‖ * ‖v‖ :=
          (fderiv ℝ u (γ z)).le_opNorm v
        _ ≤ ‖fderiv ℝ u (γ z)‖ * (2 / (s - β)) :=
          mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = _ := mul_comm _ _
    _ = (2 / (s - β)) * ∫ z in Ioc β b, ‖fderiv ℝ u (γ z)‖ := by
      rw [integral_const_mul]

private lemma cone_dilation {d : ℕ} (A : Set (Euc d)) (hA : MeasurableSet A)
    (f : Euc d → ℝ) (hf : Integrable f volume) (hf0 : ∀ x, 0 ≤ f x)
    {a c : ℝ} (hc : 0 < c) (ha : c / 2 ≤ a) :
    (∫ y in A, f (a • y)) ≤ (2 / c) ^ d * ∫ y, f y := by
  have ha0 : 0 < a := by linarith
  let T : Euc d →L[ℝ] Euc d := a • ContinuousLinearMap.id ℝ (Euc d)
  have hderiv : ∀ x ∈ A, HasFDerivWithinAt (fun y : Euc d => a • y) T A x := by
    intro x _
    exact T.hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (fun y : Euc d => a • y) A := by
    intro x _ y _ hxy
    calc
      x = a⁻¹ • (a • x) := (inv_smul_smul₀ ha0.ne' x).symm
      _ = a⁻¹ • (a • y) := congrArg (fun w : Euc d => a⁻¹ • w) hxy
      _ = y := inv_smul_smul₀ ha0.ne' y
  have hdet : |T.det| = a ^ d := by
    change |LinearMap.det (a • (LinearMap.id : Euc d →ₗ[ℝ] Euc d))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin,
      mul_one, abs_of_pos (by positivity)]
  have hbound : a ^ d * (∫ y in A, f (a • y)) ≤ ∫ y, f y := by
    calc
      a ^ d * (∫ y in A, f (a • y)) =
          ∫ y in (fun w : Euc d => a • w) '' A, f y := by
        rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA hderiv hinj]
        simp only [hdet, smul_eq_mul, integral_const_mul]
      _ ≤ ∫ y, f y :=
        integral_mono_measure Measure.restrict_le_self (ae_of_all _ hf0) hf
  have hratio : 1 / a ≤ 2 / c := by
    rw [div_le_div_iff₀ ha0 hc]
    linarith
  calc
    (∫ y in A, f (a • y)) ≤ (1 / a) ^ d * ∫ y, f y := by
      rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
        mul_comm]
      exact hbound
    _ ≤ (2 / c) ^ d * ∫ y, f y :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hratio d)
        (integral_nonneg hf0)

private lemma cone_average {d : ℕ} (A : Set (Euc d)) (hA : MeasurableSet A)
    (hAb : A ⊆ closedBall (0 : Euc d) 2)
    (a b C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (w : Euc d → ℝ) (hw : Continuous w)
    (F : Euc d → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (G : ℝ → ℝ) (hG : Integrable G volume) (hG0 : ∀ z, 0 ≤ G z)
    (hpoint : ∀ y ∈ A, w y ≤ C * ∫ z in Ioc a b, F y z)
    (hslice : ∀ᵐ z : ℝ ∂volume, z ∈ Ioc a b →
      (∫ y in A, F y z) ≤ K * G z) :
    (∫ y in A, w y) ≤ C * (K * ∫ z, G z) := by
  have hwi : IntegrableOn w A volume :=
    (hw.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hAb
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict A).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : Euc d) 2).prod
        (isCompact_Icc (a := a) (b := b)))).mono_set
          (Set.prod_mono hAb Ioc_subset_Icc_self)
  have hi₁ : Integrable (fun y => ∫ z in Ioc a b, F y z) (volume.restrict A) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  have hi₂ : Integrable (fun z => ∫ y in A, F y z) (volume.restrict (Ioc a b)) := by
    first
    | exact hi.integral_prod_right
    | exact hi.integral_prod_left
  have hcomp : (∫ z in Ioc a b, ∫ y in A, F y z) ≤ K * ∫ z, G z := by
    calc
      (∫ z in Ioc a b, ∫ y in A, F y z) ≤
          ∫ z in Ioc a b, K * G z := by
        refine integral_mono_ae hi₂ (hG.integrableOn.const_mul K) ?_
        filter_upwards [ae_restrict_of_ae hslice, ae_restrict_mem measurableSet_Ioc]
          with z hz hzI
        exact hz hzI
      _ = K * ∫ z in Ioc a b, G z := by rw [integral_const_mul]
      _ ≤ K * ∫ z, G z := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ hG0) hG
  calc
    (∫ y in A, w y) ≤ ∫ y in A, C * ∫ z in Ioc a b, F y z := by
      refine integral_mono_ae hwi (hi₁.const_mul C) ?_
      filter_upwards [ae_restrict_mem hA] with y hy
      exact hpoint y hy
    _ = C * (∫ z in Ioc a b, ∫ y in A, F y z) := by
      rw [integral_const_mul, integral_integral_swap hi]
    _ ≤ C * (K * ∫ z, G z) := mul_le_mul_of_nonneg_left hcomp hC

private lemma cone_bound {N : ℕ} (hN : 2 ≤ N)
    (ν : Euc N) (hν : ‖ν‖ = 1)
    {β s c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 8)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 3 / 4)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (hsc : s + c ≤ 1)
    (u : Euc N → ℝ) (hu : ContDiff ℝ ∞ u)
    (hu_zero : ∀ x ∈ Metric.ball (s • ν) (3 * c / 4), u x = 0)
    (hu_int : IntegrableOn (fun x => ‖fderiv ℝ u x‖)
      (Metric.ball (0 : Euc N) 1 ∩ {y | β < inner ℝ y ν}) volume) :
    (∫ x in Metric.ball (0 : Euc N) 1 ∩ {y | inner ℝ y ν = β},
      |u x| ∂hausdorffEuc (N - 1)) ≤
      (2 * (4 / c) ^ (N - 1) / (s - β)) *
        ∫ x in Metric.ball (0 : Euc N) 1 ∩ {y | β < inner ℝ y ν},
          ‖fderiv ℝ u x‖ := by
  obtain ⟨L, horth, hsurj, hvol⟩ := cone_coordinates hN ν hν
  let e : Euc (N - 1) → Euc N := fun y => L y + β • ν
  let A := e ⁻¹' Metric.ball (0 : Euc N) 1
  let F := Metric.ball (0 : Euc N) 1 ∩ {y | inner ℝ y ν = β}
  let D := Metric.ball (0 : Euc N) 1 ∩ {y | β < inner ℝ y ν}
  let f : Euc N → ℝ := fun x => ‖fderiv ℝ u x‖
  let g := D.indicator f
  let b := β + (1 - c / 2) * (s - β)
  let P : Euc (N - 1) → ℝ → ℝ :=
    fun y z => f (coneLine β s (s • ν) (e y) z)
  let G : ℝ → ℝ := fun z => ∫ y : Euc (N - 1), g (L y + z • ν)
  have hs : β < s := by linarith
  have hsb : 0 < s - β := sub_pos.mpr hs
  have hs' : 0 ≤ s := by linarith
  have hνν : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν]
    norm_num
  have he : Isometry e := by
    refine Isometry.of_dist_eq fun y z => ?_
    dsimp only [e]
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm,
      L.isometry.dist_eq]
  have hA : MeasurableSet A := measurableSet_ball.preimage he.continuous.measurable
  have hAb : A ⊆ closedBall (0 : Euc (N - 1)) 2 := by
    intro y hy
    have hy' : dist (e y) 0 < 1 := hy
    have he0 : dist (0 : Euc N) (e 0) = β := by
      simp [e, norm_smul, hν, abs_of_nonneg hβ0]
    rw [Metric.mem_closedBall, ← he.dist_eq]
    exact (dist_triangle (e y) 0 (e 0)).trans (by linarith)
  have heflat : ∀ y, inner ℝ (e y) ν = β := by
    intro y
    dsimp only [e]
    rw [inner_add_left, horth, inner_smul_left, conj_trivial, hνν, mul_one, zero_add]
  have hcover : F ⊆ e '' A := by
    rintro x ⟨hx, hxβ⟩
    change inner ℝ x ν = β at hxβ
    have hx0 : inner ℝ (x - β • ν) ν = 0 := by
      rw [inner_sub_left, inner_smul_left, conj_trivial, hνν, mul_one, hxβ, sub_self]
    obtain ⟨y, hy⟩ := hsurj (x - β • ν) hx0
    have hey : e y = x := by
      dsimp only [e]
      rw [hy, sub_add_cancel]
    exact ⟨y, show e y ∈ Metric.ball (0 : Euc N) 1 by rw [hey]; exact hx, hey⟩
  have hw : Continuous (fun y => |u (e y)|) :=
    (hu.continuous.comp he.continuous).abs
  have hwi : IntegrableOn (fun y => |u (e y)|) A volume :=
    (hw.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hAb
  have harea : (∫ x in F, |u x| ∂hausdorffEuc (N - 1)) ≤
      (2 : ℝ) ^ (N - 1) * ∫ y in A, |u (e y)| :=
    cone_area_integral (by omega) e he A F hcover
      (fun x => |u x|) hu.continuous.abs (fun _ => abs_nonneg _) hwi
  have hf : Continuous f := (hu.continuous_fderiv (by simp)).norm
  have hD : MeasurableSet D := by
    apply measurableSet_ball.inter
    exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hgm : Measurable g := hf.measurable.indicator hD
  have hgi : Integrable g volume := hu_int.integrable_indicator hD
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ D
    · simp only [g, Set.indicator_of_mem hx, f]
      exact norm_nonneg _
    · simp [g, hx]
  have hprod : Integrable
      (fun q : ℝ × Euc (N - 1) => g (L q.2 + q.1 • ν))
      (volume.prod volume) := by
    have hmap := hgi
    rw [← hvol.map_eq] at hmap
    exact (integrable_map_measure hgm.aestronglyMeasurable
      hvol.measurable.aemeasurable).mp hmap
  have hGi : Integrable G volume := by
    first
    | exact hprod.integral_prod_left
    | exact hprod.integral_prod_right
  have hG0 : ∀ z, 0 ≤ G z := by
    intro z
    exact integral_nonneg fun y => hg0 _
  have hGeq : (∫ z, G z) = ∫ x in D, f x := by
    calc
      (∫ z, G z) =
          ∫ q : ℝ × Euc (N - 1), g (L q.2 + q.1 • ν) ∂(volume.prod volume) :=
        (integral_prod _ hprod).symm
      _ = ∫ x, g x := by
        conv_rhs => rw [← hvol.map_eq]
        exact (integral_map hvol.measurable.aemeasurable
          hgm.aestronglyMeasurable).symm
      _ = ∫ x in D, f x := integral_indicator hD
  have hPi : Continuous (Function.uncurry P) := by
    change Continuous (fun q : Euc (N - 1) × ℝ =>
      f (coneLine β s (s • ν) (e q.1) q.2))
    apply hf.comp
    dsimp only [coneLine, e]
    fun_prop
  have hpoint : ∀ y ∈ A, |u (e y)| ≤
      (2 / (s - β)) * ∫ z in Ioc β b, P y z := by
    intro y hy
    exact cone_ray hs hc0 hc1 (s • ν) (e y)
      (cone_distance ν (e y) hν hβ0 hs0 hs1 hy (heflat y)) u hu hu_zero
  have hsec : ∀ᵐ z : ℝ ∂volume,
      Integrable (fun y : Euc (N - 1) => g (L y + z • ν)) volume := by
    first
    | exact hprod.prod_right_ae
    | exact hprod.prod_left_ae
  have hp : s • ν ∈ Metric.ball (0 : Euc N) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs', hν, mul_one]
    linarith
  have hslice : ∀ᵐ z : ℝ ∂volume, z ∈ Ioc β b →
      (∫ y in A, P y z) ≤ (2 / c) ^ (N - 1) * G z := by
    filter_upwards [hsec] with z hz
    intro hzI
    let t := (z - β) / (s - β)
    let a := 1 - t
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hzI.1.le) hsb.le
    have ht1 : t ≤ 1 - c / 2 := by
      apply (div_le_iff₀ hsb).mpr
      have hzb : z ≤ β + (1 - c / 2) * (s - β) := hzI.2
      linarith
    have ha : c / 2 ≤ a := by
      dsimp only [a]
      linarith
    have ha0 : 0 ≤ a := by linarith
    have hsum : a + t = 1 := by dsimp only [a]; ring
    have hmem : ∀ y ∈ A, L (a • y) + z • ν ∈ D := by
      intro y hy
      constructor
      · have hball : a • e y + t • (s • ν) ∈ Metric.ball (0 : Euc N) 1 :=
          (convex_ball (0 : Euc N) 1) hy hp ha0 ht0 hsum
        have heq : a • e y + t • (s • ν) = L (a • y) + z • ν := by
          calc
            a • e y + t • (s • ν) =
                coneLine β s (s • ν) (e y) z :=
              (cone_line_eq β s (s • ν) (e y) z).symm
            _ = L (a • y) + z • ν :=
              cone_line_coordinates L ν hs y z
        rw [← heq]
        exact hball
      · change β < inner ℝ (L (a • y) + z • ν) ν
        rw [inner_add_left, horth, inner_smul_left, conj_trivial, hνν, mul_one, zero_add]
        exact hzI.1
    calc
      (∫ y in A, P y z) =
          ∫ y in A, g (L (a • y) + z • ν) := by
        apply setIntegral_congr_fun hA
        intro y hy
        change f (coneLine β s (s • ν) (L y + β • ν) z) =
          D.indicator f (L (a • y) + z • ν)
        rw [cone_line_coordinates L ν hs, Set.indicator_of_mem (hmem y hy)]
      _ ≤ (2 / c) ^ (N - 1) * G z :=
        cone_dilation A hA (fun w => g (L w + z • ν)) hz
          (fun _ => hg0 _) hc0 ha
  have havg : (∫ y in A, |u (e y)|) ≤
      (2 / (s - β)) * ((2 / c) ^ (N - 1) * ∫ z, G z) :=
    cone_average A hA hAb β b (2 / (s - β)) ((2 / c) ^ (N - 1))
      (by positivity) (by positivity) (fun y => |u (e y)|) hw P hPi G hGi hG0
      hpoint hslice
  rw [hGeq] at havg
  calc
    (∫ x in F, |u x| ∂hausdorffEuc (N - 1)) ≤
        (2 : ℝ) ^ (N - 1) * ∫ y in A, |u (e y)| := harea
    _ ≤ (2 : ℝ) ^ (N - 1) *
        ((2 / (s - β)) * ((2 / c) ^ (N - 1) * ∫ x in D, f x)) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    _ = (2 * (4 / c) ^ (N - 1) / (s - β)) * ∫ x in D, f x := by
      rw [show (4 : ℝ) / c = 2 * (2 / c) by ring, mul_pow]
      ring

/-- **Smooth radial-cone trace bound on `D^+_β`**:
For `0 ≤ β ≤ 1/8`, `1/2 ≤ s ≤ 3/4`, `0 < c ≤ 1/4`, `s + c ≤ 1`, and any `u ∈ C^∞(ℝ^N)`
vanishing on `B(s e_N, 3 c / 4)` with `‖∇ u‖ ∈ L^1(D^+_β)`,
`∫_{F^+} |u| dH^{N-1} ≤ (2 * (4 / c)^{N-1} / (s - β)) * ∫_{D^+_β} ‖∇ u‖ dx`. -/
theorem lemma_2_2_smooth_cone_pos {N : ℕ} (hN : 2 ≤ N)
    {β s c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 8)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 3 / 4) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (hsc : s + c ≤ 1)
    (u : Euc N → ℝ) (hu_smooth : ContDiff ℝ ∞ u)
    (hu_zero : ∀ x ∈ Metric.ball (s • EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) (3 * c / 4),
      u x = 0)
    (hu_int : IntegrableOn (fun x => ‖fderiv ℝ u x‖)
      (Metric.ball (0 : Euc N) 1 ∩ { y | β < inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) })
      volume) :
    let ν := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    let Dp := Metric.ball (0 : Euc N) 1 ∩ { y | β < inner ℝ y ν }
    let Fp := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = β }
    (∫ x in Fp, |u x| ∂hausdorffEuc (N - 1)) ≤
      (2 * (4 / c) ^ (N - 1) / (s - β)) * ∫ x in Dp, ‖fderiv ℝ u x‖ := by
  let ν : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  exact cone_bound hN ν (by simp [ν]) hβ0 hβ1 hs0 hs1 hc0 hc1 hsc
    u hu_smooth hu_zero hu_int

/-- **Smooth radial-cone trace bound on `D^-_β`**:
Symmetric bound on the lower polar cap `D^-_β` anchored at `-s e_N`. -/
theorem lemma_2_2_smooth_cone_neg {N : ℕ} (hN : 2 ≤ N)
    {β s c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 8)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 3 / 4) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (hsc : s + c ≤ 1)
    (u : Euc N → ℝ) (hu_smooth : ContDiff ℝ ∞ u)
    (hu_zero : ∀ x ∈ Metric.ball ((-s) • EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) (3 * c / 4),
      u x = 0)
    (hu_int : IntegrableOn (fun x => ‖fderiv ℝ u x‖)
      (Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) < -β })
      volume) :
    let ν := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    let Dm := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν < -β }
    let Fm := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = -β }
    (∫ x in Fm, |u x| ∂hausdorffEuc (N - 1)) ≤
      (2 * (4 / c) ^ (N - 1) / (s - β)) * ∫ x in Dm, ‖fderiv ℝ u x‖ := by
  let ν : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have hlt (a : ℝ) : β < -a ↔ a < -β := by constructor <;> intro h <;> linarith
  have heq (a : ℝ) : -a = β ↔ a = -β := by constructor <;> intro h <;> linarith
  have hz : ∀ x ∈ Metric.ball (s • (-ν)) (3 * c / 4), u x = 0 := by
    simpa only [smul_neg, neg_smul] using hu_zero
  have hi : IntegrableOn (fun x => ‖fderiv ℝ u x‖)
      (Metric.ball (0 : Euc N) 1 ∩ {y | β < inner ℝ y (-ν)}) volume := by
    simpa only [inner_neg_right, hlt] using hu_int
  simpa only [inner_neg_right, hlt, heq] using
    cone_bound hN (-ν) (by simp [ν]) hβ0 hβ1 hs0 hs1 hc0 hc1 hsc u hu_smooth hz hi

/-- Helper: an open set completely contained in `Q` or completely disjoint from `Q` has empty
intersection with `reducedBoundary Q`. -/
theorem reducedBoundary_disjoint_of_open_subset {N : ℕ} {Q U : Set (Euc N)}
    (hU : IsOpen U) (hsub : U ⊆ Q) : Disjoint (reducedBoundary Q) U := by
  rw [Set.disjoint_left]
  intro x hxR hxU
  obtain ⟨ν, hν_sph, hdens⟩ := hxR
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  -- For 0 < r ≤ r₀, B(x, r) ⊆ Q, so symmDiff Q {y | ⟪y - x, ν⟫ > 0} ∩ B(x, r) contains the lower half-ball!
  -- Specifically it contains B(x - (r/2) ν, r/4) of volume (1/4)^N * volume(B(x, r))!
  have hlower : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (1 / 4 : ℝ) ^ N ≤
        (volume (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal /
          (volume (Metric.ball x r)).toReal := by
    intro r hr hrr₀
    have hsmall_sub : Metric.ball (x - (r / 2) • ν) (r / 4) ⊆
        symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r := by
      intro y hy
      have hy_lt : ‖y - (x - (r / 2) • ν)‖ < r / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_x : ‖y - x‖ < r := by
        have hre : y - x = (y - (x - (r / 2) • ν)) - (r / 2) • ν := by abel
        calc ‖y - x‖ ≤ ‖y - (x - (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_sub_le _ _
          _ < r / 4 + (r / 2) * 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm]; linarith
          _ < r := by linarith
      have hy_ball : y ∈ Metric.ball x r := by simpa [Metric.mem_ball, dist_eq_norm] using hy_x
      have hy_Q : y ∈ Q := hsub (hball_sub (Metric.ball_subset_ball hrr₀ hy_ball))
      have hy_notH : ¬ (0 < inner ℝ (y - x) ν) := by
        have hre : y - x = (y - (x - (r / 2) • ν)) - (r / 2) • ν := by abel
        rw [hre, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, conj_trivial]
        have hcs : |inner ℝ (y - (x - (r / 2) • ν)) ν| ≤ r / 4 := by
          calc |inner ℝ (y - (x - (r / 2) • ν)) ν|
              ≤ ‖y - (x - (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ ≤ r / 4 := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
        have hle := le_abs_self (inner ℝ (y - (x - (r / 2) • ν)) ν)
        nlinarith
      exact ⟨Or.inl ⟨hy_Q, hy_notH⟩, hy_ball⟩
    have hvol_pos : 0 < (volume (Metric.ball x r)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr)) (ne_of_lt measure_ball_lt_top)
    have hvol_ratio : (volume (Metric.ball (x - (r / 2) • ν) (r / 4))).toReal =
        (1 / 4 : ℝ) ^ N * (volume (Metric.ball x r)).toReal := by
      have : Nontrivial (Euc N) := ⟨⟨0, ν, fun h => by rw [← h, norm_zero] at hν_norm; norm_num at hν_norm⟩⟩
      rw [Measure.addHaar_ball (μ := volume) (x := x - (r / 2) • ν) (le_of_lt (by positivity : 0 < r / 4)),
          Measure.addHaar_ball (μ := volume) (x := x) (le_of_lt hr), finrank_euclideanSpace_fin]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (r / 4) ^ N),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ N)]
      ring
    rw [le_div_iff₀ hvol_pos, ← hvol_ratio]
    exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
      (measure_mono hsmall_sub)
  -- Contradicts Tendsto ... (𝓝[>] 0) (𝓝 0)
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
  have hev := (Metric.tendsto_nhds.mp hdens) ((1 / 4 : ℝ) ^ N) hpos
  rw [Filter.eventually_iff_exists_mem] at hev
  obtain ⟨s, hs_mem, hs_prop⟩ := hev
  rw [Metric.mem_nhdsWithin_iff] at hs_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hs_mem
  let r := min (δ / 2) r₀
  have hr_pos : 0 < r := lt_min (by positivity) hr₀_pos
  have hr_mem : r ∈ s := hδ_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith), hr_pos⟩
  have hlt := hs_prop r hr_mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hlt
  linarith [hlower r hr_pos (min_le_right _ _)]

theorem reducedBoundary_disjoint_of_open_disjoint {N : ℕ} {Q U : Set (Euc N)}
    (hU : IsOpen U) (hdisj : Disjoint Q U) : Disjoint (reducedBoundary Q) U := by
  rw [Set.disjoint_left]
  intro x hxR hxU
  obtain ⟨ν, hν_sph, hdens⟩ := hxR
  have hν_norm : ‖ν‖ = 1 := by simpa [Metric.mem_sphere] using hν_sph
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  have hupper : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (1 / 4 : ℝ) ^ N ≤
        (volume (symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r)).toReal /
          (volume (Metric.ball x r)).toReal := by
    intro r hr hrr₀
    have hsmall_sub : Metric.ball (x + (r / 2) • ν) (r / 4) ⊆
        symmDiff Q { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r := by
      intro y hy
      have hy_lt : ‖y - (x + (r / 2) • ν)‖ < r / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_x : ‖y - x‖ < r := by
        have hre : y - x = (y - (x + (r / 2) • ν)) + (r / 2) • ν := by abel
        calc ‖y - x‖ ≤ ‖y - (x + (r / 2) • ν)‖ + ‖(r / 2) • ν‖ := by rw [hre]; exact norm_add_le _ _
          _ < r / 4 + (r / 2) * 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν_norm]; linarith
          _ < r := by linarith
      have hy_ball : y ∈ Metric.ball x r := by simpa [Metric.mem_ball, dist_eq_norm] using hy_x
      have hy_notQ : y ∉ Q := Set.disjoint_right.mp hdisj (hball_sub (Metric.ball_subset_ball hrr₀ hy_ball))
      have hy_H : 0 < inner ℝ (y - x) ν := by
        have hre : y - x = (y - (x + (r / 2) • ν)) + (r / 2) • ν := by abel
        rw [hre, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, conj_trivial]
        have hcs : |inner ℝ (y - (x + (r / 2) • ν)) ν| ≤ r / 4 := by
          calc |inner ℝ (y - (x + (r / 2) • ν)) ν|
              ≤ ‖y - (x + (r / 2) • ν)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ ≤ r / 4 := by rw [hν_norm, mul_one]; exact le_of_lt hy_lt
        have hle := neg_le_abs (inner ℝ (y - (x + (r / 2) • ν)) ν)
        nlinarith
      exact ⟨Or.inr ⟨hy_H, hy_notQ⟩, hy_ball⟩
    have hvol_pos : 0 < (volume (Metric.ball x r)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume x hr)) (ne_of_lt measure_ball_lt_top)
    have hvol_ratio : (volume (Metric.ball (x + (r / 2) • ν) (r / 4))).toReal =
        (1 / 4 : ℝ) ^ N * (volume (Metric.ball x r)).toReal := by
      have : Nontrivial (Euc N) := ⟨⟨0, ν, fun h => by rw [← h, norm_zero] at hν_norm; norm_num at hν_norm⟩⟩
      rw [Measure.addHaar_ball (μ := volume) (x := x + (r / 2) • ν) (le_of_lt (by positivity : 0 < r / 4)),
          Measure.addHaar_ball (μ := volume) (x := x) (le_of_lt hr), finrank_euclideanSpace_fin]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (r / 4) ^ N),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ N)]
      ring
    rw [le_div_iff₀ hvol_pos, ← hvol_ratio]
    exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top))
      (measure_mono hsmall_sub)
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
  have hev := (Metric.tendsto_nhds.mp hdens) ((1 / 4 : ℝ) ^ N) hpos
  rw [Filter.eventually_iff_exists_mem] at hev
  obtain ⟨s, hs_mem, hs_prop⟩ := hev
  rw [Metric.mem_nhdsWithin_iff] at hs_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hs_mem
  let r := min (δ / 2) r₀
  have hr_pos : 0 < r := lt_min (by positivity) hr₀_pos
  have hr_mem : r ∈ s := hδ_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith), hr_pos⟩
  have hlt := hs_prop r hr_mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hlt
  linarith [hupper r hr_pos (min_le_right _ _)]

/-- Helper: if `Q₁` and `Q₂` agree on an open set `U`, their reduced boundaries coincide on `U`. -/
theorem reducedBoundary_eq_on_open {N : ℕ} {Q₁ Q₂ U : Set (Euc N)}
    (hU : IsOpen U) (heq : Q₁ ∩ U = Q₂ ∩ U) :
    reducedBoundary Q₁ ∩ U = reducedBoundary Q₂ ∩ U := by
  have hlocal : ∀ A B : Set (Euc N), A ∩ U = B ∩ U → reducedBoundary A ∩ U ⊆ reducedBoundary B ∩ U := by
    intro A B hAB x ⟨⟨ν, hν, hdens⟩, hxU⟩
    refine ⟨⟨ν, hν, ?_⟩, hxU⟩
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    refine hdens.congr' ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ioo 0 r₀, Ioo_mem_nhdsGT hr₀, fun r hr => ?_⟩
    have hset : symmDiff A { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r =
        symmDiff B { y : Euc N | 0 < inner ℝ (y - x) ν } ∩ Metric.ball x r := by
      ext y
      simp only [mem_inter_iff, Set.mem_symmDiff]
      have hmem : y ∈ Metric.ball x r → (y ∈ A ↔ y ∈ B) := fun hy => by
        have hyU : y ∈ U := hball (Metric.ball_subset_ball (le_of_lt hr.2) hy)
        have := Set.ext_iff.mp hAB y
        simp only [mem_inter_iff] at this
        exact ⟨fun hA => (this.mp ⟨hA, hyU⟩).1, fun hB => (this.mpr ⟨hB, hyU⟩).1⟩
      tauto
    dsimp only
    rw [hset]
  exact subset_antisymm (hlocal Q₁ Q₂ heq) (hlocal Q₂ Q₁ heq.symm)

/-- If `x ∉ tsupport φ`, then `divVec φ x = 0`. -/
theorem divVec_eq_zero_of_notMem_tsupport {N : ℕ} {φ : Euc N → Euc N} {x : Euc N}
    (hx : x ∉ tsupport φ) : divVec φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] (0 : Euc N → Euc N) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hf : fderiv ℝ φ x = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply (0 : Euc N)
  unfold divVec
  simp [hf]

/-- Monotonicity of variational perimeter under inclusion of open sets `V ⊆ U`. -/
theorem perimeter_mono_open {N : ℕ} {Q V U : Set (Euc N)}
    (hQ : MeasurableSet Q) (hV : IsOpen V) (hVU : V ⊆ U) :
    perimeter Q V ≤ perimeter Q U := by
  unfold perimeter
  refine iSup_le fun φ => iSup_le fun hφ => ?_
  have hφU : IsUnitDivTest U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans hVU, hφ.2.2.2⟩
  have hcongr : ∫ x in Q ∩ V, divVec φ x = ∫ x in Q ∩ U, divVec φ x := by
    have heq_set : Q ∩ V = (Q ∩ U) ∩ V := by
      ext x; simp only [mem_inter_iff]
      exact ⟨fun ⟨a, b⟩ => ⟨⟨a, hVU b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
    rw [heq_set, ← setIntegral_indicator hV.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hxV : x ∈ V
    · exact Set.indicator_of_mem hxV _
    · rw [Set.indicator_of_notMem hxV, divVec_eq_zero_of_notMem_tsupport (fun ht => hxV (hφ.2.2.1 ht))]
  rw [hcongr]
  exact le_iSup₂_of_le φ hφU le_rfl

/-- Agreement of perimeter when two sets match inside `U`. -/
theorem perimeter_congr_open {N : ℕ} {Q Q' U : Set (Euc N)} (h : Q ∩ U = Q' ∩ U) :
    perimeter Q U = perimeter Q' U := by
  unfold perimeter
  refine iSup_congr fun φ => iSup_congr fun _ => ?_
  rw [h]

/-- Perimeter of the empty set is `0`. -/
theorem perimeter_empty_eq {N : ℕ} (U : Set (Euc N)) : perimeter (∅ : Set (Euc N)) U = 0 := by
  unfold perimeter
  exact le_antisymm (iSup_le fun _ => iSup_le fun _ => by simp) zero_le

/-- Perimeter of `Set.univ` on any open set `U` is `0`. -/
theorem perimeter_univ_eq {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {U : Set (Euc N)} (hU : IsOpen U) :
    perimeter (Set.univ : Set (Euc N)) U = 0 := by
  have he : essentialBoundary (Set.univ : Set (Euc N)) ∩ U = ∅ := by
    ext x; simp only [essentialBoundary, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]
    intro h _; apply h.2
    rw [Set.compl_univ]
    exact tendsto_const_nhds.congr fun r => by simp
  have hfed := (ext.afp00_federer_perim Set.univ U hU MeasurableSet.univ (by rw [he]; simp)).1
  have hred : reducedBoundary (Set.univ : Set (Euc N)) ∩ U = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxR hxU
    exact Set.disjoint_left.mp (reducedBoundary_disjoint_of_open_subset hU (subset_univ U)) hxR hxU
  rw [hfed, hred, measure_empty]

/-- Divergence theorem for compactly supported `C¹` vector fields: `∫_U div φ = 0`. -/
theorem integral_divVec_eq_zero {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {U : Set (Euc N)} (hU : IsOpen U)
    {φ : Euc N → Euc N} (hφ : IsUnitDivTest U φ) :
    ∫ x in U, divVec φ x = 0 := by
  have hle0 : ∀ ψ : Euc N → Euc N, IsUnitDivTest U ψ → ∫ x in U, divVec ψ x ≤ 0 := by
    intro ψ hψ
    have h1 : ENNReal.ofReal (∫ x in Set.univ ∩ U, divVec ψ x) ≤ perimeter (Set.univ : Set (Euc N)) U :=
      le_iSup₂_of_le ψ hψ le_rfl
    rw [univ_inter, perimeter_univ_eq hN ext hU, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    exact h1
  have hpos := hle0 φ hφ
  have hneg_test : IsUnitDivTest U (-φ) := by
    refine ⟨hφ.1.neg, hφ.2.1.neg, ?_, fun x => by simpa using hφ.2.2.2 x⟩
    exact (tsupport_neg (f := φ)).subset.trans hφ.2.2.1
  have hneg_div : ∀ x, divVec (-φ) x = -divVec φ x := fun x => by
    unfold divVec
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : fderiv ℝ (-φ) x = -fderiv ℝ φ x := fderiv_neg
    simp [this]
  have hneg := hle0 (-φ) hneg_test
  simp_rw [hneg_div] at hneg
  rw [integral_neg] at hneg
  linarith

/-- Complement invariance of perimeter on an open set `U`: `P(U \ Q; U) = P(Q; U)`. -/
theorem perimeter_sdiff_self {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE) {Q U : Set (Euc N)}
    (hU : IsOpen U) (hQ : MeasurableSet Q) :
    perimeter (U \ Q) U = perimeter Q U := by
  have hint_neg : ∀ φ : Euc N → Euc N, IsUnitDivTest U φ →
      ∫ x in (U \ Q) ∩ U, divVec φ x = ∫ x in Q ∩ U, divVec (-φ) x := by
    intro φ hφ
    have hcont : Continuous (divVec φ) := by
      have hfderiv : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
      unfold divVec
      have hterm : ∀ i : Fin N, Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) i) := fun i =>
        (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp (hfderiv.clm_apply continuous_const)
      refine Finset.induction_on Finset.univ continuous_const fun a s ha hs => ?_
      have hfun : (fun x => ∑ i ∈ insert a s, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i) =
          fun x => (fderiv ℝ φ x (EuclideanSpace.single a 1)) a + ∑ i ∈ s, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i := by
        ext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hterm a).add hs
    have hsupp_div : HasCompactSupport (divVec φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact ?_
      intro x hx
      by_contra hnot
      exact hx (divVec_eq_zero_of_notMem_tsupport hnot)
    have hint_all : Integrable (divVec φ) volume := hcont.integrable_of_hasCompactSupport hsupp_div
    have hU_eq : U = (U \ Q) ∪ (Q ∩ U) := by ext x; simp; tauto
    have hdisj : Disjoint (U \ Q) (Q ∩ U) := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
    have hsplit : ∫ x in U, divVec φ x = (∫ x in U \ Q, divVec φ x) + ∫ x in Q ∩ U, divVec φ x := by
      conv_lhs => rw [hU_eq]
      exact setIntegral_union hdisj (hQ.inter hU.measurableSet) hint_all.integrableOn hint_all.integrableOn
    have hzero := integral_divVec_eq_zero hN ext hU hφ
    have hsub_eq : (U \ Q) ∩ U = U \ Q := inter_eq_left.mpr Set.sdiff_subset
    have hneg_div : ∀ x, divVec (-φ) x = -divVec φ x := fun x => by
      unfold divVec
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : fderiv ℝ (-φ) x = -fderiv ℝ φ x := fderiv_neg
      simp [this]
    rw [hsub_eq]
    simp_rw [hneg_div]
    rw [integral_neg]
    linarith
  have hle : ∀ A B : Set (Euc N), (∀ φ, IsUnitDivTest U φ →
      ∫ x in A ∩ U, divVec φ x = ∫ x in B ∩ U, divVec (-φ) x) → perimeter A U ≤ perimeter B U := by
    intro A B hAB
    unfold perimeter
    refine iSup_le fun φ => iSup_le fun hφ => ?_
    rw [hAB φ hφ]
    have hneg_test : IsUnitDivTest U (-φ) :=
      ⟨hφ.1.neg, hφ.2.1.neg, (tsupport_neg (f := φ)).subset.trans hφ.2.2.1, fun x => by simpa using hφ.2.2.2 x⟩
    exact le_iSup₂_of_le (-φ) hneg_test le_rfl
  refine le_antisymm (hle (U \ Q) Q hint_neg) (hle Q (U \ Q) fun φ hφ => ?_)
  have hneg_test : IsUnitDivTest U (-φ) :=
    ⟨hφ.1.neg, hφ.2.1.neg, (tsupport_neg (f := φ)).subset.trans hφ.2.2.1, fun x => by simpa using hφ.2.2.2 x⟩
  have h1 := hint_neg (-φ) hneg_test
  rw [neg_neg] at h1
  exact h1.symm

/-- **Lemma 2.2 (`lem:radial-flat`)**: Full radial-cone `BV` flattening inequality on `B_1`.
Combines `lemma_2_2_boundary_accounting` (both `β = 0` and `β > 0`), `lemma_2_2_smooth_cone_pos`,
`lemma_2_2_smooth_cone_neg`, and `[AFP00 Thm 3.9, 3.61, 3.88]`. -/
theorem lemma_2_2_radial_flattening {N : ℕ} (hN : 2 ≤ N) {CE : ElasticityTensor N}
    (ext : PublishedExternalInputs N hN CE)
    {K Q : Set (Euc N)} {β s c : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 8)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 3 / 4) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (hsc : s + c ≤ 1)
    (hK_cl : IsRelClosedIn K (Metric.ball (0 : Euc N) 1))
    (hK_slab : ∀ y ∈ K, |inner ℝ y (EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))| ≤ β)
    (hQ_meas : MeasurableSet Q) (hQ_sub : Q ⊆ Metric.ball (0 : Euc N) 1)
    (hQ_per : perimeter Q (Metric.ball (0 : Euc N) 1) < ⊤)
    (hanc_pos : Metric.ball (s • EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) c ⊆ Q)
    (hanc_neg : Disjoint (Metric.ball ((-s) • EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)) c) Q) :
    let ν : Euc N := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
    let Dp := polarCapPos 0 1 β ν
    let Dm := polarCapNeg 0 1 β ν
    let Qtilde := (Q ∪ Dp) \ Dm
    MeasurableSet Qtilde ∧ Qtilde ⊆ Metric.ball (0 : Euc N) 1 ∧
    Dp ⊆ Qtilde ∧ Disjoint Dm Qtilde ∧
    perimeter Qtilde (Metric.ball (0 : Euc N) 1) < ⊤ ∧
    perimeter Qtilde (Metric.ball (0 : Euc N) 1 \ K) ≤
      ENNReal.ofReal (cCone N c s) * perimeter Q (Metric.ball (0 : Euc N) 1 \ K) := by
  intro ν Dp Dm Qtilde
  have hν_sph : ν ∈ Metric.sphere (0 : Euc N) 1 := by simp [ν]
  have hν_norm : ‖ν‖ = 1 := by simp [ν]
  have hDp_eq : Dp = Metric.ball (0 : Euc N) 1 ∩ { y | β < inner ℝ y ν } := by
    ext y; simp [Dp, polarCapPos]
  have hDm_eq : Dm = Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν < -β } := by
    ext y; simp only [Dm, polarCapNeg, mem_inter_iff, mem_ofPred_eq, sub_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hDp_open : IsOpen Dp := by
    rw [hDp_eq]
    exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  have hDm_open : IsOpen Dm := by
    rw [hDm_eq]
    exact Metric.isOpen_ball.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  have hQt_meas : MeasurableSet Qtilde := (hQ_meas.union hDp_open.measurableSet).diff hDm_open.measurableSet
  have hQt_sub : Qtilde ⊆ Metric.ball (0 : Euc N) 1 := fun y hy =>
    hy.1.elim (fun h => hQ_sub h) (fun h => h.1)
  have hDp_disj_Dm : Disjoint Dp Dm := Set.disjoint_left.mpr fun y h1 h2 => by
    rw [hDp_eq] at h1; rw [hDm_eq] at h2
    have h1' : β < inner ℝ y ν := h1.2
    have h2' : inner ℝ y ν < -β := h2.2
    linarith
  have hDp_sub_Qt : Dp ⊆ Qtilde := fun y hy => ⟨Or.inr hy, Set.disjoint_left.mp hDp_disj_Dm hy⟩
  have hDm_disj_Qt : Disjoint Dm Qtilde := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  let Fp := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = β }
  let Fm := Metric.ball (0 : Euc N) 1 ∩ { y | inner ℝ y ν = -β }
  -- Step 1: Fp and Fm have finite H^{N-1} measure
  have hFp_fin : hausdorffEuc (N - 1) Fp < ⊤ := by
    have hsub : Fp ⊆ hyperplane (β • ν) ν ∩ Metric.ball (β • ν) 2 := by
      intro y ⟨hyB, hyβ⟩
      have hyβ' : inner ℝ y ν = β := hyβ
      refine ⟨?_, ?_⟩
      · simp only [hyperplane, mem_ofPred_eq, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
        linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hyB
        have hbn : ‖β • ν‖ = β := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0, hν_norm, mul_one]
        calc ‖y - β • ν‖ ≤ ‖y‖ + ‖β • ν‖ := norm_sub_le _ _
          _ < 2 := by linarith
    calc hausdorffEuc (N - 1) Fp ≤ hausdorffEuc (N - 1) (hyperplane (β • ν) ν ∩ Metric.ball (β • ν) 2) :=
          measure_mono hsub
      _ = ENNReal.ofReal (unitBallVol (N - 1) * (2 : ℝ) ^ (N - 1)) :=
          (ext.afp00_hausdorff_disk_sphere (β • ν) ν 2 (by norm_num) hν_sph).1
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hFm_fin : hausdorffEuc (N - 1) Fm < ⊤ := by
    have hsub : Fm ⊆ hyperplane ((-β) • ν) ν ∩ Metric.ball ((-β) • ν) 2 := by
      intro y ⟨hyB, hyβ⟩
      have hyβ' : inner ℝ y ν = -β := hyβ
      refine ⟨?_, ?_⟩
      · simp only [hyperplane, mem_ofPred_eq, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
        linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hyB
        have hbn : ‖(-β) • ν‖ = β := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ0, hν_norm, mul_one]
        calc ‖y - (-β) • ν‖ ≤ ‖y‖ + ‖(-β) • ν‖ := norm_sub_le _ _
          _ < 2 := by linarith
    calc hausdorffEuc (N - 1) Fm ≤ hausdorffEuc (N - 1) (hyperplane ((-β) • ν) ν ∩ Metric.ball ((-β) • ν) 2) :=
          measure_mono hsub
      _ = ENNReal.ofReal (unitBallVol (N - 1) * (2 : ℝ) ^ (N - 1)) :=
          (ext.afp00_hausdorff_disk_sphere ((-β) • ν) ν 2 (by norm_num) hν_sph).1
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Step 2: perimeter Qtilde B_1 < ⊤ by two applications of afp00_perim_glue_open
  have hfr_Dp : frontier Dp ∩ Metric.ball (0 : Euc N) 1 ⊆ Fp := by
    intro y ⟨hyfr, hyB⟩
    refine ⟨hyB, ?_⟩
    have hcl : β ≤ inner ℝ y ν := by
      have hsub : Dp ⊆ { z : Euc N | β ≤ inner ℝ z ν } := fun z hz => by
        rw [hDp_eq] at hz; exact le_of_lt (show β < inner ℝ z ν from hz.2)
      have hclosed : IsClosed { z : Euc N | β ≤ inner ℝ z ν } :=
        isClosed_le continuous_const (continuous_id.inner continuous_const)
      exact closure_minimal hsub hclosed hyfr.1
    have hnot : ¬ (β < inner ℝ y ν) := fun hgt => by
      have hmem : y ∈ Dp := by rw [hDp_eq]; exact ⟨hyB, hgt⟩
      exact hyfr.2 (by rwa [hDp_open.interior_eq])
    change inner ℝ y ν = β; linarith
  have hfr_Dm : frontier Dm ∩ Metric.ball (0 : Euc N) 1 ⊆ Fm := by
    intro y ⟨hyfr, hyB⟩
    refine ⟨hyB, ?_⟩
    have hcl : inner ℝ y ν ≤ -β := by
      have hsub : Dm ⊆ { z : Euc N | inner ℝ z ν ≤ -β } := fun z hz => by
        rw [hDm_eq] at hz; exact le_of_lt (show inner ℝ z ν < -β from hz.2)
      have hclosed : IsClosed { z : Euc N | inner ℝ z ν ≤ -β } :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const
      exact closure_minimal hsub hclosed hyfr.1
    have hnot : ¬ (inner ℝ y ν < -β) := fun hlt => by
      have hmem : y ∈ Dm := by rw [hDm_eq]; exact ⟨hyB, hlt⟩
      exact hyfr.2 (by rwa [hDm_open.interior_eq])
    change inner ℝ y ν = -β; linarith
  have hQ1_per : perimeter (Q ∪ Dp) (Metric.ball (0 : Euc N) 1) < ⊤ := by
    have hDp_p0 : perimeter Dp (Metric.ball (0 : Euc N) 1 ∩ Dp) = 0 := by
      rw [perimeter_congr_open (Q' := Set.univ) (by ext x; simp)]
      exact perimeter_univ_eq hN ext (Metric.isOpen_ball.inter hDp_open)
    have hglue := ext.afp00_perim_glue_open Q Dp (Metric.ball (0 : Euc N) 1) Dp Fp
      Metric.isOpen_ball hDp_open hQ_meas hDp_open.measurableSet hQ_per (hDp_p0 ▸ ENNReal.zero_lt_top)
      (fun y hy => absurd (hfr_Dp hy.1) hy.2)
    have heq : (Q \ Dp) ∪ (Dp ∩ Dp) = Q ∪ Dp := by ext y; simp
    rw [heq, hDp_p0, add_zero] at hglue
    have h1 : perimeter Q (Metric.ball (0 : Euc N) 1 \ closure Dp) ≤ perimeter Q (Metric.ball (0 : Euc N) 1) :=
      perimeter_mono_open hQ_meas (Metric.isOpen_ball.sdiff isClosed_closure) Set.sdiff_subset
    have h2 : hausdorffEuc (N - 1) (reducedBoundary Q ∩ frontier Dp ∩ Metric.ball (0 : Euc N) 1) ≤
        perimeter Q (Metric.ball (0 : Euc N) 1) := by
      rw [ext.afp00_degiorgi_perim Q (Metric.ball (0 : Euc N) 1) Metric.isOpen_ball hQ_meas hQ_per]
      exact measure_mono fun y hy => ⟨hy.1.1, hy.2⟩
    have h3 : hausdorffEuc (N - 1) (Fp ∩ frontier Dp ∩ Metric.ball (0 : Euc N) 1) ≤ hausdorffEuc (N - 1) Fp :=
      measure_mono fun y hy => hy.1.1
    exact lt_of_le_of_lt hglue (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨lt_of_le_of_lt h1 hQ_per, lt_of_le_of_lt h2 hQ_per⟩, lt_of_le_of_lt h3 hFp_fin⟩)
  have hQt_per : perimeter Qtilde (Metric.ball (0 : Euc N) 1) < ⊤ := by
    have hglue := ext.afp00_perim_glue_open (Q ∪ Dp) ∅ (Metric.ball (0 : Euc N) 1) Dm Fm
      Metric.isOpen_ball hDm_open (hQ_meas.union hDp_open.measurableSet) MeasurableSet.empty
      hQ1_per (by rw [perimeter_empty_eq]; exact ENNReal.zero_lt_top) (fun y hy => absurd (hfr_Dm hy.1) hy.2)
    have heq : ((Q ∪ Dp) \ Dm) ∪ (∅ ∩ Dm) = Qtilde := by simp [Qtilde]
    rw [heq, perimeter_empty_eq, add_zero] at hglue
    have h1 : perimeter (Q ∪ Dp) (Metric.ball (0 : Euc N) 1 \ closure Dm) ≤
        perimeter (Q ∪ Dp) (Metric.ball (0 : Euc N) 1) :=
      perimeter_mono_open (hQ_meas.union hDp_open.measurableSet) (Metric.isOpen_ball.sdiff isClosed_closure) Set.sdiff_subset
    have h2 : hausdorffEuc (N - 1) (reducedBoundary (Q ∪ Dp) ∩ frontier Dm ∩ Metric.ball (0 : Euc N) 1) ≤
        perimeter (Q ∪ Dp) (Metric.ball (0 : Euc N) 1) := by
      rw [ext.afp00_degiorgi_perim (Q ∪ Dp) (Metric.ball (0 : Euc N) 1) Metric.isOpen_ball
        (hQ_meas.union hDp_open.measurableSet) hQ1_per]
      exact measure_mono fun y hy => ⟨hy.1.1, hy.2⟩
    have h3 : hausdorffEuc (N - 1) (Fm ∩ frontier Dm ∩ Metric.ball (0 : Euc N) 1) ≤ hausdorffEuc (N - 1) Fm :=
      measure_mono fun y hy => hy.1.1
    exact lt_of_le_of_lt hglue (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨lt_of_le_of_lt h1 hQ1_per, lt_of_le_of_lt h2 hQ1_per⟩, lt_of_le_of_lt h3 hFm_fin⟩)
  refine ⟨hQt_meas, hQt_sub, hDp_sub_Qt, hDm_disj_Qt, hQt_per, ?_⟩
  -- Step 3: Perimeter decomposition on open U_K := B_1 \ K
  have hUK_open : IsOpen (Metric.ball (0 : Euc N) 1 \ K) := by
    obtain ⟨_, F, hF_cl, hKF⟩ := hK_cl
    have heq : Metric.ball (0 : Euc N) 1 \ K = Metric.ball (0 : Euc N) 1 \ F := by
      ext y; simp only [Set.mem_sdiff, hKF, mem_inter_iff]; tauto
    rw [heq]; exact Metric.isOpen_ball.sdiff hF_cl
  have hQt_per_UK : perimeter Qtilde (Metric.ball (0 : Euc N) 1 \ K) < ⊤ :=
    lt_of_le_of_lt (perimeter_mono_open hQt_meas hUK_open Set.sdiff_subset) hQt_per
  have hQ_per_UK : perimeter Q (Metric.ball (0 : Euc N) 1 \ K) < ⊤ :=
    lt_of_le_of_lt (perimeter_mono_open hQ_meas hUK_open Set.sdiff_subset) hQ_per
  rw [ext.afp00_degiorgi_perim Qtilde (Metric.ball (0 : Euc N) 1 \ K) hUK_open hQt_meas hQt_per_UK]
  -- Every x ∈ (∂^* Qtilde \ ∂^* Q) ∩ B_1 lies in Fp ∪ Fm
  have hdiff_sub : (reducedBoundary Qtilde \ reducedBoundary Q) ∩ (Metric.ball (0 : Euc N) 1 \ K) ⊆
      (reducedBoundary Qtilde \ reducedBoundary Q) ∩ (Fp ∪ Fm) := by
    rintro x ⟨⟨hxQt, hxnotQ⟩, ⟨hxB, _⟩⟩
    refine ⟨⟨hxQt, hxnotQ⟩, ?_⟩
    by_contra hnotF
    rw [mem_union, not_or] at hnotF
    have hne_pos : inner ℝ x ν ≠ β := fun heq => hnotF.1 ⟨hxB, heq⟩
    have hne_neg : inner ℝ x ν ≠ -β := fun heq => hnotF.2 ⟨hxB, heq⟩
    by_cases hgt : β < inner ℝ x ν
    · have hmem : x ∈ Dp := by rw [hDp_eq]; exact ⟨hxB, hgt⟩
      exact Set.disjoint_left.mp (reducedBoundary_disjoint_of_open_subset hDp_open hDp_sub_Qt) hxQt hmem
    · by_cases hlt : inner ℝ x ν < -β
      · have hmem : x ∈ Dm := by rw [hDm_eq]; exact ⟨hxB, hlt⟩
        exact Set.disjoint_left.mp (reducedBoundary_disjoint_of_open_disjoint hDm_open hDm_disj_Qt.symm) hxQt hmem
      · -- -β < ⟪x, ν⟫ < β: open slab where Qtilde agrees with Q!
        let W := Metric.ball (0 : Euc N) 1 ∩ ({ y | -β < inner ℝ y ν } ∩ { y | inner ℝ y ν < β })
        have hW_open : IsOpen W := Metric.isOpen_ball.inter
          ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
           (isOpen_lt (continuous_id.inner continuous_const) continuous_const))
        have hxW : x ∈ W := ⟨hxB, lt_of_le_of_ne (not_lt.mp hlt) hne_neg.symm,
          lt_of_le_of_ne (not_lt.mp hgt) hne_pos⟩
        have hagree : Qtilde ∩ W = Q ∩ W := by
          ext y; simp only [Qtilde, W, hDp_eq, hDm_eq, mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hQ | hD, _⟩, hyB, hy1, hy2⟩
            · exact ⟨hQ, hyB, hy1, hy2⟩
            · linarith [hD.2]
          · rintro ⟨hQ, hyB, hy1, hy2⟩
            exact ⟨⟨Or.inl hQ, fun h => by linarith [h.2]⟩, hyB, hy1, hy2⟩
        have hred_eq := reducedBoundary_eq_on_open hW_open hagree
        have : x ∈ reducedBoundary Q ∩ W := hred_eq ▸ ⟨hxQt, hxW⟩
        exact hxnotQ this.1
  have hsplit : reducedBoundary Qtilde ∩ (Metric.ball (0 : Euc N) 1 \ K) ⊆
      (reducedBoundary Q ∩ (Metric.ball (0 : Euc N) 1 \ K)) ∪
      ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ (Fp ∪ Fm)) := by
    intro x ⟨hxQt, hxUK⟩
    by_cases hxQ : x ∈ reducedBoundary Q
    · exact Or.inl ⟨hxQ, hxUK⟩
    · exact Or.inr (hdiff_sub ⟨⟨hxQt, hxQ⟩, hxUK⟩)
  -- Step 4: Boundary accounting + strict trace continuity + smooth radial-cone bounds
  have hacc := lemma_2_2_boundary_accounting hN ext hβ0 hβ1 hQ_meas hQ_sub hQ_per hQt_per
  have hDp_sub_UK : Dp ⊆ Metric.ball (0 : Euc N) 1 \ K := fun y hy => by
    rw [hDp_eq] at hy
    have hgt : β < inner ℝ y ν := hy.2
    exact ⟨hy.1, fun hyK => by have h1 : |inner ℝ y ν| ≤ β := hK_slab y hyK; linarith [(abs_le.mp h1).2]⟩
  have hDm_sub_UK : Dm ⊆ Metric.ball (0 : Euc N) 1 \ K := fun y hy => by
    rw [hDm_eq] at hy
    have hlt : inner ℝ y ν < -β := hy.2
    exact ⟨hy.1, fun hyK => by have h1 : |inner ℝ y ν| ≤ β := hK_slab y hyK; linarith [(abs_le.mp h1).1]⟩
  have hper_Dp : perimeter (Dp \ Q) Dp = perimeter Q Dp :=
    perimeter_sdiff_self hN ext hDp_open hQ_meas
  have hper_Dm : perimeter (Q ∩ Dm) Dm = perimeter Q Dm :=
    perimeter_congr_open (by rw [inter_assoc, inter_self])
  have hper_Dp_le : perimeter Q Dp ≤ perimeter Q (Metric.ball (0 : Euc N) 1 \ K) :=
    perimeter_mono_open hQ_meas hDp_open hDp_sub_UK
  have hper_Dm_le : perimeter Q Dm ≤ perimeter Q (Metric.ball (0 : Euc N) 1 \ K) :=
    perimeter_mono_open hQ_meas hDm_open hDm_sub_UK
  let C_tr := 2 * (4 / c) ^ (N - 1) / (s - β)
  have hC_tr_nn : 0 ≤ C_tr := by
    dsimp only [C_tr]
    have hsb : 0 < s - β := by linarith
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg (by norm_num) (le_of_lt hc0)) _)) (le_of_lt hsb)
  have htr_pos : hausdorffEuc (N - 1) { x ∈ Fp | ext.bvTracePos β (Dp \ Q) x = true } ≤
      ENNReal.ofReal C_tr * perimeter (Dp \ Q) Dp := by
    have h1 := ext.afp00_bv_trace_strict_pos β s c (Dp \ Q)
      (by rw [abs_of_nonneg hβ0]; linarith) (by linarith) hc0 hsc (by linarith)
      (hDp_open.measurableSet.diff hQ_meas) (by rw [← hDp_eq]; exact Set.sdiff_subset)
      (by rw [← hDp_eq, hper_Dp]; exact lt_of_le_of_lt hper_Dp_le hQ_per_UK)
      (Set.disjoint_left.mpr fun y hy1 hy2 => hy2.2 (hanc_pos hy1))
      C_tr hC_tr_nn (fun u hu hzero hint => lemma_2_2_smooth_cone_pos hN hβ0 hβ1 hs0 hs1 hc0 hc1 hsc u hu hzero hint)
    dsimp only [Fp, ν]
    rwa [← hDp_eq] at h1
  have htr_neg : hausdorffEuc (N - 1) { x ∈ Fm | ext.bvTraceNeg (-β) (Q ∩ Dm) x = true } ≤
      ENNReal.ofReal C_tr * perimeter (Q ∩ Dm) Dm := by
    have h1 := ext.afp00_bv_trace_strict_neg (-β) s c (Q ∩ Dm)
      (by rw [abs_neg, abs_of_nonneg hβ0]; linarith) (by linarith) hc0 hsc (by linarith)
      (hQ_meas.inter hDm_open.measurableSet) (by rw [← hDm_eq]; exact inter_subset_right)
      (by rw [← hDm_eq, hper_Dm]; exact lt_of_le_of_lt hper_Dm_le hQ_per_UK)
      (Set.disjoint_left.mpr fun y hy1 hy2 => Set.disjoint_left.mp hanc_neg hy1 hy2.1)
      C_tr hC_tr_nn (fun u hu hzero hint => lemma_2_2_smooth_cone_neg hN hβ0 hβ1 hs0 hs1 hc0 hc1 hsc u hu hzero hint)
    dsimp only [Fm, ν]
    rwa [← hDm_eq] at h1
  have hC_tr_le : 1 + 2 * C_tr ≤ cCone N c s := by
    unfold cCone; dsimp only [C_tr]
    have hdiv : (4 / c) ^ (N - 1) / (s - β) ≤ (4 / c) ^ (N - 1) / (s - 1 / 8) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h4a : 2 * (2 * (4 / c) ^ (N - 1) / (s - β)) = 4 * ((4 / c) ^ (N - 1) / (s - β)) := by ring
    have h4b : 4 * (4 / c) ^ (N - 1) / (s - 1 / 8) = 4 * ((4 / c) ^ (N - 1) / (s - 1 / 8)) := by ring
    linarith
  have hP_eq : perimeter Q (Metric.ball (0 : Euc N) 1 \ K) =
      hausdorffEuc (N - 1) (reducedBoundary Q ∩ (Metric.ball (0 : Euc N) 1 \ K)) :=
    ext.afp00_degiorgi_perim Q (Metric.ball (0 : Euc N) 1 \ K) hUK_open hQ_meas hQ_per_UK
  calc hausdorffEuc (N - 1) (reducedBoundary Qtilde ∩ (Metric.ball (0 : Euc N) 1 \ K))
      ≤ hausdorffEuc (N - 1) (reducedBoundary Q ∩ (Metric.ball (0 : Euc N) 1 \ K)) +
        hausdorffEuc (N - 1) ((reducedBoundary Qtilde \ reducedBoundary Q) ∩ (Fp ∪ Fm)) :=
        le_trans (measure_mono hsplit) (measure_union_le _ _)
    _ ≤ perimeter Q (Metric.ball (0 : Euc N) 1 \ K) +
        (ENNReal.ofReal C_tr * perimeter (Dp \ Q) Dp + ENNReal.ofReal C_tr * perimeter (Q ∩ Dm) Dm) := by
        rw [← hP_eq]
        exact add_le_add le_rfl (le_trans hacc (add_le_add htr_pos htr_neg))
    _ ≤ perimeter Q (Metric.ball (0 : Euc N) 1 \ K) +
        (ENNReal.ofReal C_tr * perimeter Q (Metric.ball (0 : Euc N) 1 \ K) +
         ENNReal.ofReal C_tr * perimeter Q (Metric.ball (0 : Euc N) 1 \ K)) := by
        rw [hper_Dp, hper_Dm]
        exact add_le_add le_rfl (add_le_add
          (mul_le_mul_of_nonneg_left hper_Dp_le zero_le)
          (mul_le_mul_of_nonneg_left hper_Dm_le zero_le))
    _ = ENNReal.ofReal (1 + 2 * C_tr) * perimeter Q (Metric.ball (0 : Euc N) 1 \ K) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          show 2 * C_tr = C_tr + C_tr by ring, ENNReal.ofReal_add hC_tr_nn hC_tr_nn,
          add_mul, one_mul, add_mul]
    _ ≤ ENNReal.ofReal (cCone N c s) * perimeter Q (Metric.ball (0 : Euc N) 1 \ K) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC_tr_le) zero_le

end Griffith325
end
