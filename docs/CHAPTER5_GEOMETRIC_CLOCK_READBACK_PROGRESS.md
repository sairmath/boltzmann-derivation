# Chapter 5: actual geometric support clock and completed-prefix readback

On simultaneous original piece and whole supports, the actual geometric
piece reductions now have exactly the corresponding original whole atom
clocks and strict completed prefixes. The whole reduction may be any
actual associated reduction at the same initial configuration and the
same original particle labeling. Existence or equality of arbitrary
geometric candidate embeddings is not assumed.

[Section5GeometricSupportClockReadback](../Boltzmann/HardSphere/Section5GeometricSupportClockReadback.lean)
uses the already constructed
[geometric piece-support assembly](CHAPTER5_GEOMETRIC_SUPPORT_ASSEMBLY_PROGRESS.md)
and the existing physical-initial uniqueness theorem for actual reductions
with the same labeling. On one original-initial conull set, uniqueness
identifies the complete absolute state of the assembled reduction and the
supplied whole reduction. `ae_original_atom_clocks` reads every original
C/O atom through the actual piece-to-whole atom injection.
`ae_original_completedBefore` derives strict-past membership under exactly
the original absolute layer shift. It covers every nonnegative local
query, including zero and the layer endpoints, without changing the
strict inequality or the clock origins.

[Section5GeometricCompletedSplit](../Boltzmann/HardSphere/Section5GeometricCompletedSplit.lean)
uses that actual current-layer prefix correspondence together with the
whole reduction's actual layer-time bounds. At a positive query at or
before the local layer endpoint, all lower-layer atoms are past, and no
upper-layer atom is past. The original structural atom equivalence
identifies every current-layer atom. `ae_original_completedBefore_split`
therefore expresses the entire whole strict-past set as the union of ALL
lower-layer atoms and the image of the actual piece's completed subset.
The lower query is strictly positive in this split theorem; the preceding
individual-atom clock theorem also retains query zero.

These are proved comparisons on simultaneous actual supports. They do
not prove that whole geometric support implies all piece supports, or
that piece supports imply whole SELECTED geometric support. They also do
not assert uniqueness, descendant closure or ambient containment for
arbitrary Definition-3.17 candidate embeddings. The missing geometric
prefix-extension/support argument, equations (5.94)/(5.92), full nested
integral, complete original fiber evaluation and unrestricted original
deletion-family existence remain open. The accepted finite-fiber
[geometric operator product](CHAPTER5_GEOMETRIC_OPERATOR_PRODUCT_PROGRESS.md)
is unchanged.

Both modules use strict frontend checking with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources.
The three public declarations are registered centrally.
Frozen sources and receipts are in
`tmp/CHAPTER5_GEOMETRIC_CLOCK_READBACK_BATCH`.
The integration reviewer owns full-project verification and publication.

| Strict check | Seconds |
| --- | ---: |
| `ch5-geometric-support-clock-readback04` | 17.019 |
| `ch5-geometric-completed-split02` | 18.17 |

The all-public audit `ch5-geometric-clock-readback-axioms02` passed in 17.202 seconds; all three declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. Imports and declaration registrations
are unique. Documentation validation passed for 974 files and 6943 local
links, and `git diff --check` passed. The frozen manifest records matching
source hashes before and after each successful frontend check.
