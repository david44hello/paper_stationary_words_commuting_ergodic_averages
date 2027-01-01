<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda independently checked the proofs. Comparator matched the statements.**

This is a partial formalization. It covers 25 of 58 theorems and corollaries, plus Lemmas 4.1, 5.1 and 8.5. Of these 28 numbered results, 15 use only Lean's three standard axioms and 13 take named outside theorems as hypotheses. The latter count includes the deduction in Theorem 3.6 given centered mixing. One step of this paper remains assumed for that application. The formalization does not establish centered mixing for the random rectangles in Theorem 3.5. The title example uses only the three standard axioms. There are no added axiom declarations or assumed computations.

**Outside results used**

- Theorems 4.5, 4.6 and 5.2 use Goel's scalar jump estimate.
- Theorems 6.1–6.7 use Furstenberg–Katznelson multiple recurrence.
- Theorems 3.6, 6.2, 6.7, 11.2 and 11.3 use Birkhoff's theorem for integrable indicators.
- Theorem 6.6 also uses nilsequence Wiener–Wintner.
- Theorems 11.2 and 11.3 also use Birkhoff’s invariant conditional mean formula and pointwise convergence for one and two maps. Both slot counts are positive. For r ≥ 3 unrestricted slots the paper assumes the convergence principle P(r).

**Remaining numbered results** include Theorems 3.5, 3.8, 4.4, 4.7 and 6.8–6.12, all of Section 7, Section 8 except Lemma 8.5, and Sections 9 and 10, Theorem 11.1 and Theorems 11.4–11.7. Theorem 3.6 takes the centered mixing plane law as given, with distinct integer coefficients, 3 ≤ k ≤ q, residue parameter one and 0 ≤ h < log 2. The construction of a particular law with the additional properties in Theorem 3.5 is outside this proof.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked the listed deductions. | Passed |
| nanoda | An independent checker verified the exported proofs. | Passed |
| Comparator | The proved theorems match the stated Lean declarations. | Passed |

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stationary_words_commuting_ergodic_averages/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# All-Points Return Times Can Fail Under Strict Ergodicity and Weak Mixing

Dave Goel · [Paper](https://doi.org/10.5281/zenodo.25839156)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_stationary_words_commuting_ergodic_averages).

For the counterexample, start with [all_points_and_paths](StationaryWords/AllPoints.lean). It constructs one sign law. Its support is minimal and uniquely ergodic. Its square is ergodic, the entropy rate is zero and the signs cancel polynomial phases uniformly for each fixed degree. On a dense null G-delta subset of the support, each starting word has both extreme self-correlations along subsequences with almost every partner. For each starting word in that subset, take any compact metric space with a homeomorphism and an ergodic invariant Borel probability. Almost every partner point realizes all joinings and measurable joining paths with that word, as specified in [Shared.lean](StationaryWords/Shared.lean). The exceptional partner set can depend on the starting word and the partner system.

See the [claim map](CLAIM_MAP.tsv), [guide](WHAT_TO_READ.md), [comparison statements](RegistryChallenge.lean) and [axiom queries](PrintAxioms.lean).

## Reproduce the checks

On a smaller machine, try running `export LEAN_NUM_THREADS=4` before the checks. In our tests the standard comparison peaked at 3.64 GiB with four threads and 5.16 GiB with eight. Memory use varies by machine and build.

Install [elan](https://github.com/leanprover/elan), Git and Python 3. From this folder run

```sh
bash scripts/check.sh
```

The script verifies the statement hashes, scans the sources, downloads the Mathlib cache if necessary, builds the solution, and checks the reported kernel axioms of each mapped declaration. A successful run ends with `PASS Build, source scan and mapped declaration audit.` The toolchain and Mathlib revisions are pinned.

For statement comparison use a separate fresh checkout with no build directory. On Linux with bubblewrap installed, from this folder run

```sh
lake comparator --config=comparator.json
```

Comparator checks the named targets against the comparison statements. Its success message is `Your solution is okay!` The comparison file intentionally leaves proof bodies open. The solution imports only the proof library.

## Credits

[Johnny Paglino’s proof of the real ergodic Birkhoff theorem](StationaryWords/External/Paglino/Birkhoff.lean) is included unchanged under [Apache-2.0](StationaryWords/External/Paglino/LICENSE). See [NOTICE](../NOTICE).

Copyright (C) Dave Goel 2026–now. All rights reserved for the original Lean work and documentation. See [LICENSE](../LICENSE).
