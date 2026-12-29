# Energy-Minimizing Griffith Cracks Are Regular Almost Everywhere in Every Dimension, Solving Labourie and Lemenant's (2023) Open Problem

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/GGDCJ.JMFXV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25738413  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25738412

## Abstract

In the variational theory of brittle fracture, a crack $K$ and the displacement $u$ of a linearly elastic body minimize the Griffith energy, which is the elastic energy of $u$ outside $K$ plus the surface area $\mathcal{H}^{N-1}(K)$ of the crack. We prove that in every dimension $N\ge 2$, and for every constant symmetric positive-definite elasticity tensor, the crack of a local minimizer is a $C^{1,1/2}$ hypersurface outside a relatively closed set of $\mathcal{H}^{N-1}$-measure zero. Labourie and Lemenant (2023) proved regularity in every dimension at places where the crack is flat and separates the two sides of a ball, and they named it a difficult open problem to show that this separation holds almost everywhere. We remove the separation assumption. In the plane this was done by Friedrich, Labourie and Stinson with a piecewise Korn inequality that is known, to our knowledge, only for $N=2$. Our main result is an $\varepsilon$-regularity theorem for local almost-minimizers with gauge $h(t)=h(1)t^\alpha$, $0<\alpha<1$: if, in a ball centered on the crack, the crack is flat enough, the normalized jump of the displacement across it is large enough and the gauge is small enough, then in a smaller concentric ball the crack is a $C^{1,\alpha/2}$ graph, and a $C^{1,1/2}$ hypersurface if $h\equiv 0$. The new step is a quantitative separation theorem in every dimension, which uses no piecewise Korn inequality and does not assume that the crack is rectifiable: if a flat crack in a ball has nearly minimal area, the elastic energy is small, and the displacement has a definite and nearly constant jump across the crack, then a smaller concentric ball is separated by a Lipschitz graph that lies in the crack up to a set of small area. The proof integrates the symmetric gradient along lines in an open cone of directions, and combines the Besicovitch–Federer projection theorem with the Hardy–Littlewood maximal inequality.

## Contents

- `paper/griffith_crack_regularity_v1.pdf`: the paper (v1, 41 pages).
- `paper/griffith_crack_regularity_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of Theorem 1.1, Corollary 1.2, and six standalone proof kernels from version 1 of the paper (see `lean/README.md`).
- `LICENSE`: license terms for the Lean formalization.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_griffith_crack_regularity/tree/main/lean

This repository includes a **partial** Lean 4 (`v4.37.1`) formalization covering 11 compared declarations in `lean/RegistryChallenge.lean` from version 1 of the paper, with no `sorry` placeholders and no custom axioms (only Lean's three standard logical axioms):

- **6 unconditional declarations:** Lemmas 4.2, 4.3, 4.4, 5.1, Proposition 5.3 Step 3 (SVD hyperplane bound), and Lemma 9.1 (constant hierarchy), proved directly from Mathlib.
- **5 conditional declarations:** Theorem 1.1, Corollary 1.2, and their projections/alias, proved given the explicit typed hypothesis bundle `Griffith325.PublishedExternalInputs`, which packages published external theorems from the literature together with 20 steps of this paper's own proof (including elasticity/compactness, `GSBD²`/Caccioppoli, `LD` mollification, localized tilt decay, and frozen-area Dirichlet steps) assumed as typed hypotheses rather than proved in this repository.

All 11 compared declarations are checked independently by Lean 4, `nanoda`, and `lake comparator` (`lake build Griffith325 RegistrySolution && lake env lean PrintAxioms.lean && lake --no-cache comparator` from `lean/`). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full item-by-item accounting.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 04:55:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982110** (`2026-12-29 05:32:07 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_griffith_crack_regularity/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (41 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 18:39:23 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 18:39 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
