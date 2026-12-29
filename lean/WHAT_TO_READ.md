# What to Read

This directory contains the Lean 4 (`v4.37.1`) formalization of *Energy-Minimizing Griffith Cracks Are Regular Almost Everywhere in Every Dimension, Solving Labourie and Lemenant's (2023) Open Problem*.

> **Authoritative specification note:** Comments and prose descriptions throughout this library are brief summaries; the formal Lean statements and definitions are the authoritative specification.

## Reading Order

1. **`Griffith325/Defs.lean`** — Core geometric, variational, and analytic definitions (`Euc`, `ElasticityTensor`, `GriffithAlmostMinimizer`, `StrongGriffithMinimizer`, `betaK`, `etaK`, `omegaU`, `jumpNorm`, `jumpNormWith`, `IsC1AlphaGraph`, `IsEmbeddedC1AlphaHypersurface`), together with the typed hypothesis bundle `PublishedExternalInputs` packaging published geometric measure theory, `GSBD²`, and linear-elasticity results alongside the paper-level analytical/PDE steps (including localized `[GNR22]` tilt decay) and specialized geometric applications (including `mag12_smooth_approx` open-set approximation with good-radius/sphere convergence and `afp00_lipschitz_holder_normal_c1alpha` normal-to-graph regularity/extension) itemized in `README.md`, with no custom axioms.
2. **`Griffith325/Paper/Statements.lean`** — The two target propositions. Both Lean proofs use `PublishedExternalInputs`, which includes assumptions from this paper’s own argument.
   - `Griffith325.Theorem_1_1_Statement` (Theorem 1.1, $\varepsilon$-regularity for an optimal normal with positive `jumpNormWith` in all dimensions $N \ge 2$, both $C^{1,\alpha/2}$ for power-gauge almost-minimizers and sharp $C^{1,1/2}$ on the same ball when $h \equiv 0$),
   - `Griffith325.Corollary_1_2_Statement` (Corollary 1.2, $\mathcal{H}^{N-1}$-a.e. $C^{1,1/2}$ partial regularity for strong representatives of local Griffith minimizers).
3. **`Griffith325/Witness.lean`** — Concrete non-vacuity witnesses (`isC1AlphaGraph_flat_hyperplane`, `isEmbeddedC1AlphaHypersurface_flat_hyperplane`, `inW12Loc_zero`) showing that the geometric regularity predicates are satisfied by flat hyperplanes in every dimension $N \ge 2$.
4. **`Griffith325/Kernels/`** — Pure-Mathlib unconditional analytical and algebraic kernels (no external hypotheses):
   - `Lemma42_AffineAC.lean` (Lemma 4.2: affine anti-concentration on a ball),
   - `Lemma43_GoodCone.lean` (Lemma 4.3: good direction cone $W^{(0)}$),
   - `Lemma44_Antipodal.lean` (Lemma 4.4: pointwise antipodal Jacobian identity),
   - `Lemma51_Nitsche.lean` (Lemma 5.1: matrix reflection integral kernel under slice and outer integrability, with exact constant $82$),
   - `Lemma52_AffineNorm.lean` (Lemma 5.2: affine norm equivalence),
   - `Lemma63_Bilat.lean` (Lemma 6.3: normal-segment intersection for separating sets),
   - `Prop53_SVDBound.lean` (Proposition 5.3 Step 3: SVD screw-motion hyperplane lower bound),
   - `Lemma91_DAG.lean` (Lemma 9.1: 9-node acyclic constant hierarchy),
   - `GiaquintaIter.lean` (Giaquinta Campanato iteration lemma).
5. **`Griffith325/Proofs/`** — Section-by-section proofs (`Sec2` through `Sec9_Main`), culminating in:
   - `Griffith325.theorem_1_1_main` (`Griffith325/Proofs/Sec9_Main.lean`),
   - `Griffith325.corollary_1_2_partial_reg` (`Griffith325/Proofs/Sec9_Main.lean`).
6. **`RegistryChallenge.lean`**, **`RegistrySolution.lean`**, **`PrintAxioms.lean`**, and **`CLAIM_MAP.tsv`** — Comparator entrypoints (verifying that proved theorems match their stated Lean declarations), axiom audit (confirming only Lean's three standard axioms), and map of selected statements and proof kernels.
