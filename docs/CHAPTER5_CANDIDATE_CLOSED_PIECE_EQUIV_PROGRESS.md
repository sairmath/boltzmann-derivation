# Chapter 5: complete candidate-to-original physical piece correspondence

Every segment of an existing genuine candidate is now in a constructed
bijection with the original trajectory's global maximal pieces actually
meeting the closed history. The bijection preserves physical particles,
complete closed-history carriers and virtual phases. It includes every
candidate segment and every actual incoming-history piece.

[ClosedHistoryMaximalPieceEquiv](../Boltzmann/Molecule/ClosedHistoryMaximalPieceEquiv.lean)
constructs the correspondence for any two raw trajectories sharing a
closed history, within both original horizons. Choose an actual member of
the first piece in that history and use genuine maximal-piece existence
through that time for the other trajectory. The proved closed-carrier
comparison determines the entire observed carrier. Same-time maximal-piece
uniqueness identifies the reverse construction, proving both inverse laws.
The shared physical value then gives equality of virtual phases.

[CompletedCandidateClosedPieceEquiv](../Boltzmann/Molecule/CompletedCandidateClosedPieceEquiv.lean)
proves that every genuine candidate segment actually meets the history.
If a chosen carrier member lies after the query, the already constructed
candidate top piece on the SAME full physical line contains that member
and the query. Maximal-piece uniqueness identifies the two pieces. Thus
the original candidate segment equivalence lifts to the complete observed
piece carrier. Composing it with the constructed closed-history bijection
gives the original-trajectory correspondence and its three exact readers.

The target explicitly consists of actual global pieces with a MEMBER in
the closed history. An original outgoing piece at a query collision may
touch that history only in closure; it is not inserted into the incoming
history's candidate. The original global pieces are kept without truncating
their carriers or assuming equality beyond the shared endpoint. Empty
lines and all physical particles remain present. No genericity, supplied
phase alignment, incidence oracle, or restriction on original source
molecules is added.

This is a complete physical segment correspondence. It does not identify
the original ambient atoms selected by an arbitrary relative embedding,
the embedding's original cut edges, initial links or clipped layer fields.
Constructing the original local geometric witness, whole/piece selected
support equivalence, operator composition, legitimate nested integration
and full original source-fiber evaluation remain separate obligations.

Five public declarations in two modules are centrally registered once.
Strict checks use trust zero, warnings as errors, autoImplicit false and
default resources. Frozen sources and receipts are in
`tmp/CHAPTER5_CANDIDATE_CLOSED_PIECE_EQUIV_BATCH`. Full-project checking
and publication belong to the integration reviewer.

| Validation | Result |
| --- | --- |
| Shared-history piece equivalence strict compile | PASS, 13.60 s |
| Complete candidate segment equivalence strict compile | PASS, 14.97 s |
| All-public axiom audit | PASS, five declarations, std3 only, 15.11 s |
| Central registration | All unique |
| Local documentation links | PASS, 1000 files / 7018 links |
| Diff whitespace | PASS |
