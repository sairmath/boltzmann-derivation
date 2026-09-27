# Chapter 5: original line boundaries and exact retained segments

Every arbitrary genuine relative candidate retains at most one consecutive
block on each original particle line. On any line with a retained port,
that block gives an actual original oriented subtraversal exhausting exactly
the retained original atoms AND all original incident edges on that line.
Both boundary edges are included, with their actual port identities.

[Definition317RelativeLineBoundary](../Boltzmann/Molecule/Definition317RelativeLineBoundary.lean)
uses the candidate's FULL all-particle line equivalence and its atom-incident
coherence to reflect equality of original line owners. The target's unique
end on each side then proves that two induced nonempty boundaries on the
same original line and the same side are the SAME original edge. This
includes free crossing bonds and inherited free or fixed ends.

[Definition317RelativeLineInterval](../Boltzmann/Molecule/Definition317RelativeLineInterval.lean)
constructs a genuine top boundary after any retained atom in an original
traversal ending at a nonempty end. If a top boundary has already occurred,
a later retained atom would produce a second boundary in the proper tail;
uniqueness and original edge nodup exclude it. Induction therefore splits
the original atom list as omitted prefix, retained block, omitted suffix.
The retained block may be empty. This derives line contiguity directly from
original ports and traversal constructors without an extra closure premise.

[Definition317RelativeLineSegment](../Boltzmann/Molecule/Definition317RelativeLineSegment.lean)
starts from ANY retained original port, extracts the original complete line
traversal from ambient well-formedness, and applies the contiguous-block
result. The retained port proves that the block is nonempty. Literal list
restriction gives the original oriented segment and its two nodup
certificates. Its atom set is exactly `completed ∩ atomsOnLine line`.
Its edge set is exactly the original `edgesOfLine line` filtered by actual
incidence to the selected atoms. Port coverage proves both directions of
this edge identity; no boundary edge is dropped and no count replaces
incidence. Both original segment endpoint edges have the same original owner.

These are geometric consequences for EVERY relative candidate, requiring no
trajectory admissibility or exceptional-set assumption. They do not impose
global descendant closure, prove a final-layer atom identity, assign empty
lines or initial links, construct a complete cut reduction/isomorphism, or
close the intermediate reverse gate, whole selected support, equations
(5.94)/(5.92), nested integral, or full original fiber evaluation.

Five public declarations are centrally registered. Strict checks use trust
zero, warnings as errors, autoImplicit false and default resources. Frozen
sources and receipts are in `tmp/CHAPTER5_RELATIVE_LINE_SEGMENTS_BATCH`.
Full-project checking and publication belong to the integration reviewer.

| Strict source check | Seconds | Public declarations |
| --- | ---: | ---: |
| `ch5-relative-line-boundary03` | 29.637 | 2 |
| `ch5-relative-line-interval03` | 19.681 | 2 |
| `ch5-relative-line-segment03` | 18.615 | 1 |

All five public declarations pass the std3-only axiom audit (16.413 seconds), with unique import/declaration/audit registration. Documentation links: 983 files, 6971 local links. `git diff --check`: PASS.
