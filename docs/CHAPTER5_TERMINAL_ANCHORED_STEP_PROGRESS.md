# Chapter 5: actual terminal-anchored regular sequences and marked steps

An arbitrary original exact regular representative sequence now produces a
genuine terminal-anchored exact regular sequence. The new sequence has a
proved inherited-label kernel, and its actual mixed source step agrees
pointwise with the original under the derived previous-H and current-root
coordinate maps. No inherited-label or required-label kernel is assumed
for the original sequence.

[Section5TerminalAnchoredRegularSequence](../Boltzmann/HardSphere/Section5TerminalAnchoredRegularSequence.lean)
connects the existing structural terminal anchoring to the actual regular
source domain. Every piece keeps the same molecule data: incidence, fixed
and free end status, layers, initial links, and truncation qualification.
Root descent follows from the identical selected physical lines. Forgetting
qualification gives exactly the existing structural anchored sequence, so
its actual inherited-label kernel applies. Every terminal physical label
is unchanged, including nonroot labels, and the terminal root set remains
the original H. Intermediate auxiliary names and root carriers do change.
This is not an assertion that the old intermediate piece classes are equal.

[Section5MarkedCoordinateRelabeling](../Boltzmann/HardSphere/Section5MarkedCoordinateRelabeling.lean)
builds the label equivalences through the SAME selected previous lines and
root lines. The previous-H pullback preserves the original product volume.
The renamed source input has the original complementary one-particle tensor
and the whole prior function under the actual previous-coordinate map.
Their equality holds on every full physical configuration. As the molecule
data is unchanged, the same complete O-deletion and internal geometric
operator apply; the actual mixed source steps therefore agree pointwise
under the derived current-root pullback. There is no C-only restriction,
integrability premise, new volume, or target-shaped weight equality input.

[Section5TerminalAnchoredSourceStep](../Boltzmann/HardSphere/Section5TerminalAnchoredSourceStep.lean)
instantiates those maps on the actual newly constructed regular sequence.
The selected-line identity is derived from terminal anchoring, not supplied
by the caller. The theorem covers every original source sequence, supplied
original complete deletion, root configuration, one-particle factor and
complete prior function. It retains the original nonroot integration carrier,
product volume and epsilon factor. Real Bochner integrals keep their usual
totalization when nonintegrable; neither integrability nor nonzero weight
is inferred.

The already-complete independent canonical-cut/source nested comparison on
its actual inherited-kernel input domain remains closed as documented in
[the canonical nested progress record](CHAPTER5_CANONICAL_NESTED_PROGRESS.md).
The new single-step result does not yet extend that complete comparison to
arbitrary original sources: adjacent outgoing/incoming coordinate maps must
be identified, the actual renamed initial forest and its boundary factors
must be transported, and the entire nested recursion must then be carried
through. Those are concrete remaining transport obligations. The original
source-class index and its weighted fiber contribution also remain open.
No source class, quotient, coefficient, endpoint convention or support-zero
premise has been changed, and (5.88) and Proposition 3.25 remain unclosed.
The separate Definition 5.3 event-producer work is not used or duplicated.

All three modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false`, and default resources:

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Section5TerminalAnchoredRegularSequence | ch5-terminal-anchored-regular02 | 58.143 | d5f8a4355b1be2de20b6de0d0ca2e90caf7d09ce90068f93142844e86e9dfd7f |
| Section5MarkedCoordinateRelabeling | ch5-marked-coordinate02 | 19.747 | 1fb763c0d05eb4f3e5dc7333df0513cb26fcd6dcf34ce1eca60373161123504d |
| Section5TerminalAnchoredSourceStep | ch5-terminal-anchored-step01 | 35.793 | 0f64292da6250ed4a9d55232631f0d07eea3d7dfa870149997eccf8bb9ec8056 |

The batch has 17 public declarations, registered exactly once in the main
import surface, blueprint declaration list, and axiom audit. Frozen source
copies and strict receipts are in `tmp/CHAPTER5_TERMINAL_ANCHORED_STEP_BATCH`.
The integration reviewer owns full-project verification and publication;
the author does not duplicate that check.

The combined `ch5-terminal-anchored-step-axioms01` audit passes in 45.009
seconds; all 17 public declarations use only `propext`, `Classical.choice`
and `Quot.sound`. Documentation links pass (960 files, 6880 local links),
and `git diff --check` passes. No new axioms, `sorry`, resource increases
or linter suppressions were added.
