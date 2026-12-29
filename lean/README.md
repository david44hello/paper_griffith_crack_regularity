<!-- LIVE-LINKS-START -->
**Verified with Lean 4 (`v4.37.1`), `lake comparator`, and `nanoda 0.4.32`.**
Six standalone kernels are proved unconditionally from Lean's three standard axioms; Theorem 1.1 and Corollary 1.2 (and their projections/aliases) are proved conditionally on explicit typed hypotheses (`PublishedExternalInputs`), which combine published external theorems from the literature with several steps of this paper's own proof (including elasticity/compactness, `GSBD²`/Caccioppoli, `LD` mollification, localized `[GNR22]` tilt decay, and frozen-area Dirichlet steps) assumed as typed hypotheses rather than proved in this repository.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 (`v4.37.1`) | The proof library and `RegistrySolution` use only the three standard axioms. The open proof bodies belong to `RegistryChallenge` alone. | Verified |
| lake Comparator | The 11 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` (Comparator does not check statements against the paper prose) | Verified |
| nanoda 0.4.32 | Independent kernel typecheck of the exported proof environment | Verified |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_griffith_crack_regularity/
<!-- LIVE-LINKS-END -->

# Griffith325 — Lean 4 Formalization

Theorem numbers as in version 1 of the paper.
Lean source link (when available): https://github.com/david44hello/paper_griffith_crack_regularity/tree/main/lean

Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization of:

> *Energy-Minimizing Griffith Cracks Are Regular Almost Everywhere in Every Dimension, Solving Labourie and Lemenant's (2023) Open Problem*

Comments in this library are brief summaries; the formal Lean statements and definitions are the authoritative specification. See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guided reading order and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the map of selected statements and proof kernels.

## Scope and Honest Accounting of Assumed Inputs

All proofs compile from Lean's three standard axioms with no `sorry` and no custom `axiom` declarations. Six compared results are proved unconditionally from Mathlib. Theorem 1.1 and Corollary 1.2 (together with their projections and alias in `RegistrySolution.lean`) are proved conditionally on the explicit typed hypothesis bundle `Griffith325.PublishedExternalInputs` (`Griffith325/Defs.lean`), which packages the following inputs.

1. **Published external theorems from journals and monographs:** `[AFP00]`, `[Mag12]`, `[Mat95]`, `[DM13]`, `[CC21]`, `[CCI19]`, `[CC19]`, `[FLS25]`, `[Rei60]`, `[DT12]`, `[LL23]` (including the two-sided extension estimate with `C_LL_ext ≥ 1` and the cap Korn–Poincaré estimate), `[GNR22]`, `[Gia83]`, `[GM12]`, `[GT01]`, and `[Eva10]`. In Corollary 1.2, `Corollary_1_2_Statement` starts from a given strong representative `M : StrongGriffithMinimizer Ω CE` ($K = \overline{J_u} \cap \Omega$, $\mathcal{H}^{N-1}(K \setminus J_u) = 0$); existence of a strong representative for an arbitrary local $GSBD^2(\Omega)$ Griffith minimizer is cited in the paper from `[CCI19, CC19, FLS25]`.
2. **Steps of this paper's own proof assumed as typed hypotheses (not proved in this repository):** The following fields inside `PublishedExternalInputs` combine published monograph/journal PDE, `BV`, or `GSBD²` ingredients with steps argued in this paper's own proof (rather than proved from scratch in Lean):
   - `afp00_bv_trace_strict_pos` and `afp00_bv_trace_strict_neg` — Section 2 passage from the smooth anchored cone inequality to positive and negative `BV` traces;
   - `mat95_besicovitch_federer` — Section 4 slope parametrization of exceptional projections and oblique Jacobian formula;
   - `eva10_mollify_ld` — Theorem 4.1 Step 1 $LD(U)$ partition-of-unity mollification;
   - `cc21_gsbd_zero_strain_compactness` — Proposition 5.3 Step 1 $LD(B_1 \setminus K_k) \subseteq GSBD^2(B_1)$ Eilenberg-slicing embedding and localized compactness (providing divergence, a.e. convergence, and localized lower semicontinuity without an explicit strain conclusion);
   - `afp00_caccioppoli_partition_two_phase` — Proposition 5.3 Steps 1 & 3 Caccioppoli-partition verification for connected components of $B_1 \setminus K_\infty$ and two-phase half-ball blow-up density convergence;
   - `afp00_radon_besicovitch_diff` — Proposition 5.3 Step 2 density bounds and off-slab and off-crack measure decay;
   - `ll23_lemma_2_1` — Lemma 6.2(1) unilateral flatness adaptation of `[LL23, Lem 2.1]`;
   - `gnr22_tilt_decay` (with `C_gnr`, `hC_gnr`) — Section 9 Step 2 localization of `[GNR22]` tilt-excess decay (argued in version 1 lines 1286–1288; stated in Lean for every $0 < \theta_t < 1/4$);
   - `gt01_frozen_area_dirichlet` (with `C_camp_area`, `hC_camp_area`) — Section 9 Step 3 frozen-area comparison function, rescaled Schauder estimates, orthogonality identities, and energy comparison;
   - `gm12_flat_slit_elasticity` (with `C_gm12`, `hC_gm12`) — Section 8 flat-slit harmonic/elasticity decay step argued in version 1 lines 1110–1118 from `[GM12, Thm 4.11 & Rmk 4.13]`;
   - `gm12_c1gamma_elastic_boundary_grad_bound` — Section 9 Step 3 curved $C^{1,\gamma}$ boundary strain bound argued in version 1 lines 1299–1321 from `[Gia83, Ch. III]` and `[GM12, Thm 5.19]`;
   - `eva10_h1_slit_compactness` — Section 8 slit-ball weak compactness step combining `[Eva10]` / `[AFP00, Thm 1.59]` with the blow-up slit exhaustion;
   - `mag12_epigraph_area_diff` — Section 9 Step 3 compact support of the epigraph replacement and its localized perimeter difference;
   - `dm13_afp00_ae_tangent_jump` — Corollary 1.2 almost-everywhere tangent-plane, jump, and vanishing normalized-energy limits (including the mutual-singularity/differentiation step for $\omega_u \to 0$).
   In addition, several geometric/textbook applications specialized to the paper's setup are packaged as fields of `PublishedExternalInputs`: `mag12_slab_cap_union` (Lemma 3.2 slab-cap perimeter estimate), `mag12_smooth_approx` (version 1 line 1258 open-set approximation with good-radius and sphere convergence), `afp00_gauss_green_ball_excess` (with `C_gg`, `hC_gg`, Section 9 Step 2 equatorial-belt Gauss–Green flux bound), `afp00_reshetnyak_zero_excess_halfspace` (Section 9 Step 2 zero-excess half-space classification), and `afp00_lipschitz_holder_normal_c1alpha` (version 1 line 1296 normal-to-graph regularity and extension step).

The library includes deductions from these inputs in Sections 2–3 (radial flattening, cone trace, minimal obstacle existence, lower density, equality of minima with $\eta_K$ with forward construction for one minimizing pair and converse for every minimizing extension), Section 4 (Lemmas 4.2–4.4 and the quantitative local separation assembly of Theorem 4.1), Section 5 (Lemma 5.1 integral kernel and local gluing, affine norm equivalence Lemma 5.2, SVD screw-motion hyperplane bound, and the hole-filling assembly of Proposition 5.3), Section 6 (bilateral flatness, $\eta_K$ scaling, jump persistence), Section 7 (stopping-time family, bad-mass bounds, and vanishing of $\eta_K$ and $m_K$), Section 8 (Proposition 8.1 deformation minimality defect bound, Lemma 8.2(1) and a local deformation argument in Proposition 8.3, and the normalized blow-up contradiction of Proposition 8.4), and Section 9 (9-node acyclic constant DAG, joint smallness, initialization, Step 2 perimeter almost-minimality and $C^{1,\alpha/2}$ graph regularity, Step 3 weak Euler–Lagrange verification, $\alpha = 1$ perimeter almost-minimality, second-order area Taylor comparison, Giaquinta iteration, and Corollary 1.2).

## Main Results

| Paper Result | Lean Declaration | Status |
|---|---|---|
| Theorem 1.1 ($\varepsilon$-regularity for an optimal normal with positive `jumpNormWith`: $C^{1,\alpha/2}$ and sharp $C^{1,1/2}$ on the same ball, all $N \ge 2$) | `Griffith325.theorem_1_1_main` | Proved given `PublishedExternalInputs` |
| Corollary 1.2 ($\mathcal{H}^{N-1}$-a.e. $C^{1,1/2}$ partial regularity for strong representatives) | `Griffith325.corollary_1_2_partial_reg` | Proved given `PublishedExternalInputs` |
| Lemma 4.2 (Affine anti-concentration) | `Griffith325.lemma_4_2_affine_anticoncentration` | Unconditional (pure Mathlib) |
| Lemma 4.3 (Good direction cone) | `Griffith325.lemma_4_3_good_direction_cone` | Unconditional (pure Mathlib) |
| Lemma 4.4 (Antipodal Jacobian identity) | `Griffith325.lemma_4_4_antipodal_jacobian` | Unconditional (pure Mathlib) |
| Lemma 5.1 (Matrix reflection integral kernel under slice and outer integrability, constant $82$) | `Griffith325.lemma_5_1_nitsche_reflection_kernel` | Unconditional (pure Mathlib) |
| Lemma 5.2 (Affine norm equivalence) | `Griffith325.lemma_5_2_affine_norm_equiv` | Proved directly in the library, outside the 11 compared declarations |
| Proposition 5.3 Step 3 (SVD screw-motion bound) | `Griffith325.prop_5_3_svd_hyperplane_bound` | Unconditional (pure Mathlib) |
| Lemma 9.1 (9-node acyclic constant hierarchy) | `Griffith325.lemma_9_1_constant_hierarchy` | Unconditional (pure Mathlib) |

## Build and Verification

```bash
lake build Griffith325 RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [`../LICENSE`](../LICENSE).
