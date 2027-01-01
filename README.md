# All-Points Return Times Can Fail Under Strict Ergodicity and Weak Mixing

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/HDGNX.XDJZZ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25839156  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25839155

## Abstract

Whether the multiple ergodic averages N^(-1) ∑_(n=1)^N f_1(T_1^n x) ⋯ f_k(T_k^n x) converge almost everywhere for all k ≥ 3 commuting invertible measure-preserving transformations and bounded functions remains open. This paper establishes structural obstructions, sharp return-time counterexamples, stationary word-relation criteria, and spectral and return-density tests governing a potential failure. First, on hyperplane-independent sign fields of dimension k ≥ 3, we determine the complete Gram structure outside allowed corners and the coordinate-line laws for the reducing sign fields, prove a layer-occupation criterion for moving starts (sharp when each visited start occurs on one finite interval), and show that arbitrarily infrequent deterministic shifts of the starting point can force almost sure divergence even when every fixed lattice start converges to zero, while in these constructed examples independent stationary increments within the layer restore almost sure convergence to zero. Second, we construct a walk with bounded stationary increments at the critical N / log log N return rate whose generic deterministic sign word cancels uniformly against polynomial phases of each fixed degree yet attains extreme correlations ±1 as subsequential limits with almost every sample, determine sharp entropy and progression bounds, and give an o(N / log log log N) sufficient return-count condition for unweighted commuting products while keeping almost every commuting trajectory at upper mean distance at least 1 from the extreme word. Pushing this mechanism further, we construct a minimal, uniquely ergodic, weakly mixing, zero-entropy sign subshift in which a dense null set of points realizes every invariant joining and every measurable joining path against almost every point of any compact metric system with a homeomorphism and an ergodic invariant probability (and every 1-Lipschitz correlation path vanishing at 0 against almost every self-partner); thus a single strictly ergodic weakly mixing example gives negative answers to both all-points return-times questions of Assani and Host (Questions 2.17–2.18 of Assani and Presser), even with zero entropy and uniform polynomial cancellation. A separate minimal uniquely ergodic shift whose sign coordinate has pure point spectrum carries a distinguished point with universal L^1 cancellation. Third, we prove that linear dependence or approximation from opposite faces under every compatible invariant coupling of one integrated limit on commuting grids forces pointwise convergence, give necessary constraints and a linear-programming upper bound on pivot cluster laws under line-complement laws (fixed when pointwise convergence holds for k - 1 maps) with two sharp examples showing that line complements alone allow maximal bound 1, and prove almost sure convergence of empirical laws at all arities when the full aligned array approaches a common random clock model, and when individual spatial derivatives match independent spatial copies of arbitrary stationary processes assuming pointwise convergence for k - 1 maps. Finally, at a first failure of k maps given convergence for k - 1 maps, we prove quantitative spectral overlap on relative squares across every ordering of the slots; over a common invertible factor, we characterize relative compactness by separate frequent approximate returns and, for one extra partitioned slot assuming pointwise convergence for r maps together with a relative-product limit hypothesis (unconditional for r = 2 unrestricted maps), obtain an exact invariant-projection formula for the maximal tail diameter over post-start unit-disk labelings without joint stationarity.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_stationary_words_commuting_ergodic_averages/tree/main/lean

## Contents

- `paper/stationary_words_commuting_ergodic_averages_v1.pdf`: the paper (v1, 88 pages).
- `paper/stationary_words_commuting_ergodic_averages_v1.tex`: its LaTeX source.
- [Lean proofs of selected results](lean/README.md)
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 16:25:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982484** (`2026-12-31 16:38:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
