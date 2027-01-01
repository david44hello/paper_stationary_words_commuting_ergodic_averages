**Five selected results have Lean 4 proofs using only the three standard axioms.**

Theorem 4.3 concerns the sign scenery of a walk with bounded stationary increments. The title example and Theorem 5.7 use separate sign shifts. The compact sign systems are represented by the supports of laws on two-sided Boolean sequences. Boolean values encode ±1. Time averages use positive prefixes. Theorem 5.6 takes a specified tower model, an odd observation and a positive tolerance. Theorem 5.4 starts with a stationary weakly mixing sign law with minimal uniquely ergodic support and a nonempty matching set. The title example supplies all these premises of Theorem 5.4. The existence results need no additional assumptions. This selection covers the sign examples, their joining theorems and the critical walk. It excludes the separate moving-start, coupling and return criteria, the simultaneous vector attainment of Theorem 4.4, the supporting tracking lemma 5.1 and the general products conclusion of Theorem 5.2, which uses an external jump estimate.

Theorem numbers as in version 1 of the paper.

# All-Points Return Times Can Fail Under Strict Ergodicity and Weak Mixing

Dave Goel · [Paper](https://doi.org/10.5281/zenodo.25839156)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_stationary_words_commuting_ergodic_averages).

For the counterexample, start with [all_points_and_paths](StationaryWords/AllPoints.lean). It constructs one sign law. Its support is minimal and uniquely ergodic. Its square is ergodic, the entropy rate is zero and the signs cancel polynomial phases uniformly for each fixed degree. On a dense null G-delta subset of the support, each starting word has both extreme self-correlations along subsequences with almost every partner. For each starting word in that subset, take any compact metric space with a homeomorphism and an ergodic invariant Borel probability. Almost every partner point realizes all joinings and measurable joining paths with that word, as specified in [Shared.lean](StationaryWords/Shared.lean). The exceptional partner set can depend on the starting word and the partner system.

See the [claim map](CLAIM_MAP.tsv), [guide](WHAT_TO_READ.md), [comparison statements](RegistryChallenge.lean) and [axiom queries](PrintAxioms.lean).

## Reproduce the checks

On a smaller machine, try running `export LEAN_NUM_THREADS=4` before the checks. In our tests the standard comparison peaked at 3.41 GiB with four threads and 5.71 GiB with eight. Memory use varies by machine and build.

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

[Johnny Paglino’s proof of the real ergodic Birkhoff theorem](StationaryWords/External/Paglino/Birkhoff.lean) is included unchanged under [Apache 2.0](StationaryWords/External/Paglino/LICENSE). See [NOTICE](../NOTICE).

Copyright (C) Dave Goel 2026–now. The original Lean source and documentation in this selection are licensed under [CC BY-NC-SA 4.0](../LICENSE).

Johnny Paglino’s [Birkhoff.lean](StationaryWords/External/Paglino/Birkhoff.lean) retains its Apache-2.0 license. See [NOTICE](../NOTICE).
