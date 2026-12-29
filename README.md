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
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 04:55:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982110** (`2026-12-29 05:32:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
