# Energy-Minimizing Griffith Cracks Are Regular Almost Everywhere in Every Dimension, Solving Labourie and Lemenant's (2023) Open Problem

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/GGDCJ.JMFXV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25853225  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25738412  
**Hexagon Math:** https://hexagonmath.org/2612.13173

## Abstract

In the variational theory of brittle fracture, a crack K and a displacement u minimize the Griffith energy: the elastic energy outside K plus the crack area ℋ^(N−1)(K). We prove that in every dimension N ≥ 2, for every constant symmetric positive-definite elasticity tensor, the crack of the strong representative of a GSBD² local minimizer is a C^(1,1/2) hypersurface outside a relatively closed ℋ^(N−1)-null set. We thus remove the a priori separation assumption of Labourie and Lemenant (2023) and solve their open problem without piecewise Korn inequalities. For a coral local almost-minimizer with gauge h(t) = h(1) t^α (0 < α < 1), if a ball centered on K is flat enough, with large normalized jump and small gauge, then K is a C^(1,α/2) graph in a smaller concentric ball (and C^(1,1/2) on the same concentric ball when h ≡ 0). The new step is a quantitative local separation theorem in ℝ^N assuming no rectifiability, proved by antipodal cone slicing.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_griffith_crack_regularity/tree/main/lean (checked with Lean 4, lake comparator, and nanoda).

This repository includes a partial Lean 4 (`v4.37.1`) formalization covering `11` compared declarations in `lean/RegistryChallenge.lean` (built against version 1 of the paper and unchanged on `main`), using only Lean's three standard axioms with no `sorry` placeholders in the proof library, no custom Lean axioms, and no assumed computer checks:

- **6 unconditional declarations:** Lemmas 4.2, 4.3, 4.4, 5.1, Proposition 5.3 Step 3 (SVD hyperplane bound), and Lemma 6.1 (constant hierarchy; numbered Lemma 9.1 in version 1 and in `lean/`, proof in Appendix C of version 2), proved directly from Mathlib.
- **5 conditional declarations:** Theorem 1.1, Corollary 1.2, and their projections/alias, proved given the explicit typed hypothesis bundle `Griffith325.PublishedExternalInputs`, which packages published external theorems from the literature together with 20 steps of this paper's own proof (including elasticity/compactness, `GSBD²`/Caccioppoli, `LD` mollification, localized tilt decay, and frozen-area Dirichlet steps) assumed as typed hypotheses rather than proved in this repository.

Theorem numbers as in version 2 of the paper (in `lean/`, which keeps version 1 numbering, Lemma 6.1 is named Lemma 9.1; Theorem 1.1, Corollary 1.2, Lemmas 4.2, 4.3, 4.4, 5.1, and Proposition 5.3 have the same numbers in both versions).

See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full item-by-item accounting and verification commands.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_griffith_crack_regularity/

## Contents

- `paper/griffith_crack_regularity_v2.pdf`: the paper (v2, 47 pages).
- `paper/griffith_crack_regularity_v2.tex`: its LaTeX source.
- `paper/fig1_regularity_timeline.pdf, paper/fig2_obstacle_extension.pdf, paper/fig3_cone_separation.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 04:55:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982110** (`2026-12-29 05:32:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 23:55:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982537** (`2026-12-31 23:59:14 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (41 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 18:39:23 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 18:39 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
