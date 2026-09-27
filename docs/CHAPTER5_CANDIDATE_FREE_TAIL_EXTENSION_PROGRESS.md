# Chapter 5: genuine relative candidate extension along its own free tail

> **Completion audit update (2026-09-27).** This batch passed independent review and full integration checks, and was published in C1046 at `4fa07bfae5f404612dcd3bc3e3b815d812f433d9`. The extension remains limited to the candidate's own history free continuation within the same final band; see [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md).

An existing genuine geometric candidate now extends to a later observation
of its OWN literal history free continuation, with the same final layer
index and its original completed band. The resulting witness preserves
the whole original molecule data, selected ambient atoms, relative maps,
line labels, event times and global maximal-piece carriers.

[CompletedCandidateLargerHorizonPieces](../Boltzmann/Molecule/CompletedCandidateLargerHorizonPieces.lean)
constructs an exact equivalence of the old and later global maximal-piece
carriers. A later piece with an old history member is already relevant.
If its chosen member lies after the old endpoint, the original candidate
top tail on the SAME full physical line contains that member and the old
endpoint. Genuine maximal-piece uniqueness brings the piece back to the
old horizon. Reindexing changes only the horizon-relevance proof, leaving
the entire global time set, physical particle and virtual phase unchanged.

[Definition317FreeTailExtension](../Boltzmann/Molecule/Definition317FreeTailExtension.lean)
constructs the full `CompletedPrescribedCMoleculeReductionCandidate` at
the later observation. The exact free continuation remains globally
admissible. Its collisions all occur strictly before the original query,
so the original collision correspondence is bijective also at the later
horizon. The actual piece equivalence retains both collision incidence
sides and same-line particle ownership. All original event clocks and
nonfinal layer windows remain. The final event-window upper bound grows
to the later observation in its literal allowed band.

The construction supplies the complete physical line realization and the
original relative submolecule realization with identical selected ambient
atoms, atom/edge/port maps, line owners and clipped layers. Inherited fixed
and free ends, empty lines, links and lifespan data are unchanged. A direct
free-transport identity proves that freely continuing this same tail again
at the later query leaves the trajectory unchanged. Therefore the new
candidate is a genuine `Definition317GeometricPrefix` for that later
closed history, with the SAME original completed set.

This is an actual candidate and relative-witness construction, not an
assumed candidate-extension field. Its trajectory is explicitly the
original query's literal free continuation. No agreement with the original
trajectory beyond that query, no collision-free interval of that original
trajectory, no band-crossing construction and no selected-flow identity
are inferred. The partial first layer and overlapping closed bands use
the existing convention without a floor index or smaller final window.

Transferring an arbitrary whole residual witness to the current original
source piece remains separate, as do whole/piece selected-support
equivalence, operator composition, legitimate nested integration and full
original source-fiber evaluation.

Six public declarations in two modules are centrally registered once.
Strict checks use trust zero, warnings as errors, autoImplicit false and
default resources. Frozen sources and receipts are in
`tmp/CHAPTER5_CANDIDATE_FREE_TAIL_EXTENSION_BATCH`. The existing, unchanged
global-piece horizon helper was rebuilt locally as a dependency.
Full-project checking and publication belong to the integration reviewer.

| Validation | Result |
| --- | --- |
| Larger-horizon piece equivalence strict compile | PASS, 42.06 s |
| Genuine free-tail extension strict compile | PASS, 20.47 s |
| Unchanged horizon dependency rebuild | PASS, 49.67 s |
| All-public axiom audit | PASS, six declarations, std3 only, 67.80 s |
| Central registration | All unique |
| Local documentation links | PASS, 1002 files / 7022 links |
| Diff whitespace | PASS |
