# Progress log

## 2026-08-06 - M0 started

- Locked arXiv:2408.07818v3 by metadata, page count, and SHA-256.
- Visually checked the printed Theorem 1 page and cross-checked extracted text.
- Selected Lean and mathlib v4.32.1 and an exact checkdecls commit.
- Added the independent project scaffold, candidate quantifier interface,
  initial representation spikes, documentation ledgers, and verification gate.
- Full citation and numbered-node audits are running in parallel.

Next frontier: resolve compilation issues, commit the generated manifest, and
expand the exact external-input and source-node ledgers.

## 2026-08-06 - M0 checkpoint 1

- Completed the full proof-body citation audit. Alexander [1] and
  Burago-Ferleger-Kononenko [15] are the only load-bearing external sources;
  ordinary and modified-dynamics variants are tracked separately.
- Completed the 142-node paper inventory: 72 definitions, 13 lemmas,
  56 propositions, and Theorem 1, plus unnumbered load-bearing blocks.
- Strengthened the candidate quantifier skeleton so `ε₀` precedes the
  external-input witness as well as `f₀` and `f`.
- Proved closedness and measurability of `D_N^ε`.
- Encoded (1.14) and proved continuity, measurability, momentum and kinetic
  energy conservation, reversal of normal relative velocity, particle-swap
  symmetry, and involutivity for a unit normal.
- Encoded the exact BFK, E-dynamics, and Proposition 15.2 numerical bound
  functions without assuming the cited collision theorem.
- Generated and audited `lake-manifest.json`; all dependencies resolve to the
  pinned revisions in the source ledger.
- `scripts/verify.sh` passed all ten checks: 8665 build jobs, 9 modules,
  10 trust-scanned Lean files, 8 axiom-audited declarations, 11 English-only
  documents, 10 local documentation links, and 34 checked declarations.

Next frontier: make the phase-space measure convention explicit, complete the
collision-map measure-preservation bridge, and draft concrete external-input
interfaces against the reviewed trajectory semantics.

## 2026-08-06 - M0 checkpoint 2

- Proved that mathlib `volume` on one-particle and labeled configuration
  spaces is exactly the product Lebesgue measure used by the paper, including
  measure-preserving raw-coordinate identifications with no scalar factor.
- Upgraded the fixed-unit-normal collision map to an explicit real linear
  isometry and proved product-volume preservation, pushforward invariance,
  measurable-set invariance, and nonnegative and Bochner integral change of
  variables.
- Encoded equation (1.2) on phase points together with the oriented contact
  normal and the non-strict pre-collisional sign from Definition 3.7(2).
- Proved particle-order symmetry, incoming-to-outgoing sign reversal,
  involutivity, continuity, and measurability of the phase-space jump.
- Completed a source-level trajectory audit covering Definitions 1.1, 3.7,
  3.15, and 3.17, Definitions 4.1 and 4.3, Proposition 4.5, Appendix A, all
  one-sided endpoint conventions, and the exceptional-set quantifier order.
- Added raw trajectory accessors and separate path-level predicates for
  incoming values, outgoing right limits, exactly two discontinuous
  velocities, collisions, and overlaps. The collision and overlap predicates
  retain the paper's distinct discontinuity and continuity requirements.
- `scripts/verify.sh` passed all ten checks: 8669 build jobs, 13 modules,
  14 trust-scanned Lean files, 18 axiom-audited declarations, 12 English-only
  documents, 10 local documentation links, and 103 checked declarations.

Next frontier: formalize the literal admissible-path predicate without
conflating discreteness with finite collision counts, then state the regular
O/E/T execution interfaces with their exact null-set dependencies. In
parallel, freeze the molecule incidence representation before beginning M1.

## 2026-08-06 - M0 checkpoint 3

- Formalized the literal admissible-trajectory layer on nonnegative time,
  retaining incoming left-continuous velocity values and separate outgoing
  right limits, and proved collision-time/discontinuity-time equality and
  uniqueness of the colliding pair up to order.
- Kept bare discrete event sets separate from regular finite-horizon and
  global collision-count witnesses. Encoded the exact ordinary BFK and
  extended-dynamics bounds as trajectory predicates without asserting the
  cited inputs.
- Proved that the complete two-phase-point collision jump preserves product
  Lebesgue volume, including both unchanged position coordinates.
- Fixed the paper's `dω` convention as the ordinary unnormalized Euclidean
  sphere measure induced by ambient Lebesgue volume, and proved its polar-cone
  formula, total mass, and nonvanishing in positive dimension.
- Completed the source audit for molecule Definitions 3.1-3.19 and implemented
  the first faithful incidence layer with distinct finite atom, edge, port,
  line, and link identities. Parallel bonds, fixed ends, empty ends, local
  top/bottom incidences, and raw particle-line ownership remain explicit.
- Added Definition 3.6's exact edge sets, including empty ends in the free,
  top-end, and bottom-end sets, together with arity, partition, disjointness,
  and cardinality lemmas.
- `scripts/verify.sh` passed all ten checks: 8672 build jobs, 16 modules,
  17 trust-scanned Lean files, 37 axiom-audited declarations, 13 English-only
  documents, 10 local documentation links, and 231 checked declarations.

Next frontier: certify particle-line paths, seriality, and the two end-line
bijections; in parallel, freeze and encode the exact ensemble and kinetic
definitions in equations (1.3)-(1.15).

## 2026-08-06 - M0 checkpoint 4

- Encoded equation (1.3) as particle-local free flight: position has the same
  constant velocity as its affine slope, including across collisions that
  involve only other particle labels. This law remains separate from the
  weaker admissible-trajectory definition.
- Added configuration concatenation and measure-preserving particle
  relabeling, with non-overlap invariance under every finite permutation.
- Encoded equations (1.6)-(1.8) with the factorial in the sector law and
  partition term, but not inside `W_0,N`. The vacuum sector is explicit, and
  the total initial grand-canonical mass is proved equal to one whenever the
  partition function is finite.
- Encoded equation (1.11) as a rescaled grand-canonical factorial
  correlation: the `(s+n)` density is integrated over the final `n`
  coordinates with coefficient `1/n!` and rescaling `epsilon^((d-1)s)`.
- Encoded equations (1.13)-(1.14) using the full unit sphere, unnormalized
  surface measure, positive-part hard-sphere kernel, and separate nonnegative
  gain/loss integrals. The real collision operator requires explicit
  finiteness evidence and contains no `1/2` or diameter factor.
- Completed the molecule end/seriality slice and proved both Definition 3.6
  bijections between particle lines and bottom/top ends. Empty ends remain in
  both endpoint classes, while oriented path connectivity is still a separate
  certificate.
- Recorded the unresolved ball-versus-cube geometry in equation (1.15)
  without freezing a silent interpretation.
- `scripts/verify.sh` passed all ten checks: 8679 build jobs, 23 modules,
  24 trust-scanned Lean files, 58 axiom-audited declarations, 14 English-only
  documents, 10 local documentation links, and 360 checked declarations.

Next frontier: formalize the oriented particle-line path and layer/root
certificates, then define the regular original-flow transport used by
equations (1.9)-(1.10).

## 2026-08-06 - M0 checkpoint 5

- Formalized Definition 5.1 on literal one-based particle subsets, including
  subset/complement configuration splitting, partial and ambient flow maps,
  both fiber sums in equation (5.1), initial-segment notation, and products of
  partial flows on pairwise disjoint subsets. Restriction of an arbitrary
  history-dependent governing rule and agreement with the chosen full
  dynamics remain explicit data.
- Formalized Definition 5.3 and Footnote 7 for one-layer C-molecules. The
  molecule, cross-collision, edge noninteraction, and complementary
  interaction indicators use the appropriate partial dynamics. Clause (3b)
  requires the printed existence of a rejected pre-collisional time and does
  not impose an unprinted first-time condition.
- Formalized Section 4.3 and Definition 4.8 through equations (4.9)-(4.18).
  Equations (4.11), (4.13), and (4.16) are proved from explicit Proposition-4.7
  and integrability inputs; equation (4.9) and the positive/signed fiber-sum
  compatibility remain named, unasserted boundaries. Positive truncated
  correlations use `ENNReal`, while error correlations remain signed real
  series with explicit integrability and summability.
- Formalized Definition 5.14 and proved Remark 5.15's exact reformulation
  using Definition 3.19 connectivity through the complete molecule, including
  the equality case needed for empty particle lines.
- Lemmas 5.5-5.6 and Definition 5.7 remain outside the completed layer; no
  cluster-expansion or Penrose decomposition theorem is claimed by these
  interfaces.

Next frontier: complete the Definition-5.7 molecule-family layer, then state
Lemmas 5.5-5.6 with their almost-everywhere and factorization hypotheses
before beginning the Penrose decomposition.

## 2026-08-06 - M4 Section 5 exact-combinatorics checkpoint

- Proved the source-facing forms of Lemma 5.5, equations (5.2)--(5.6), from
  explicit unique-reduction, component-realization, almost-everywhere,
  support-transfer, first-cross-event, and fiber-summability premises. The
  equation-(5.6) carrier is an exact duplicate-free enumeration of unordered
  component families, so no ordering multiplicity is inserted.
- Proved Lemma 5.6 and equation (5.7) for the concrete componentwise flow
  framework under the printed almost-everywhere qualification and explicit
  continuation, realization, support, and summability data.
- Completed the finite/operator bridge layer for Definition 5.7, equations
  (5.10)--(5.15). Equation (5.10) uses unordered post-deletion edge pairs
  joined by at least one O-atom, so parallel O-atoms do not duplicate a
  factor. Equation (5.13) uses one canonical orientation of each valid
  cross-line possible overlap. The exact O-atom sign, associated-transport
  instantiations, one-O-atom creation coordinates, and carrier-exact variable
  renaming are represented. The Penrose bounds in (5.12)--(5.13) and the
  disconnected-union identity (5.14) remain conditional on their explicitly
  named construction or realization data.
- Formalized the generic rooted and truncated selection used in Proposition
  5.10, part 4, including the two source cases and all six page-47 forbidden
  clauses. Proved that every selected output is a forest, proved both
  directions of equation (5.20), and derived the concrete graph-level
  combinatorial expansion (5.23) from the rooted selection rather than from
  an arbitrary Penrose map.
- Integrated the new modules into the generated umbrella and declaration
  audit. The build, umbrella, trust, import-layer, axiom, English-document,
  documentation-link, and declaration-existence checks pass. The axiom audit
  covers 317 declarations and reports only `Classical.choice`, `Quot.sound`,
  and `propext`.
- The final clean-baseline step of `scripts/verify.sh` reports differences in
  the intentionally modified generated files `Boltzmann.lean` and
  `blueprint/lean_decls`. This does not indicate a compilation, trust, axiom,
  documentation, or semantic-check failure.

## 2026-08-06 - Exact deleted clusters and molecule-level Part-4 adapter

- Replaced the source-facing cluster carrier by an edge quotient under the
  connectivity that survives deletion of every O-atom. It retains isolated
  empty ends and C-free serial branches and maps canonically to complete
  molecule components. For C-molecules this map is an equivalence.
- Constructed the intrinsic auxiliary cluster multigraph with exact deleted
  clusters as vertices and all O-atom identities as edges. Its endpoint law
  handles empty branches, loops, and parallel edges without special cases.
- Added exact Definition-5.7 cluster particle counts, post-deletion
  recollision ranks, component cluster counts, per-cluster bounds, forest
  condition, and `F_Lambda`/`F_Lambda^err` representative predicates.
  Definition 5.11 now quotients these exact representative subtypes. The
  older C-atom-only predicates remain legacy APIs and are not used by the new
  source-facing quotient.
- Corrected Definition 3.10 O-surgery with the Figure-6 boundary
  `free/free -> emptyEnd`. Fixed ends remain outside the splice relation, and
  creation remains a certified partial relation rather than a total choice.
- Proved that a one-step O-creation preserves and reflects exact deleted
  clusters, classifies the inserted and retained O-atoms, preserves physical
  line labels, and realizes the inserted auxiliary-graph edge at exactly the
  two selected source cluster owners.
- Constructed the static molecule-level Part-4 adapter. The possible-overlap
  carrier contains every unordered pair of edges from distinct base
  C-components exactly once, the printed label/edge-position order is
  installed, and the roots are the externally fixed `[s]` embedded into
  `[N]`. The specialized forest theorem and equations (5.20) and (5.23) now
  compile for this actual carrier.

Next frontier: construct a dependent, `G`-tracked sequence of certified
O-creations, prove its concrete auxiliary cluster graph is isomorphic to the
static `graphAt G`, and then formalize the root-containing component
extraction and source-level identities (5.17), (5.21)--(5.22), and
(5.24)--(5.29).

## 2026-08-06 - Exact trace, class bridge, and equation-(5.29) checkpoint

- Replaced the legacy equation-(5.10) carrier by the exact deleted-cluster
  reconstruction, exact joined-edge-pair carrier, and an explicit certified
  physical overlap-order boundary. The finite product, overlap-order factor,
  and its `= 1` characterization now include empty clusters and preserve
  parallel O-atom identities where the paper requires them. Constructing that
  physical boundary from the concrete dynamics remains open.
- Constructed the canonical finite combinatorial schedule enumerating the
  selected possible-overlap set and proved the complete graph certificate for
  every supplied iterated O-creation trace. This schedule is distinct from
  equation (5.10)'s certified physical overlap-time schedule. The target
  auxiliary cluster graph is canonically isomorphic to the static selected
  graph, with exact endpoint orientation, loops, parallel edges, and forest
  transfer. Existence of a certified creation trace for every selected forest
  remains a separate carrier-realization obligation.
- Proved that auxiliary-graph components are canonically equivalent to
  complete molecule components and that their vertex sets are exactly the
  deleted clusters in those components. This transfers the Case-1 strict
  bound, the Case-2 weak bound, and the unique saturated component theorem to
  every realized creation target.
- Formalized equations (5.21), (5.22), and (5.24), together with the exact
  finite interaction-index product split underlying (5.27). The
  root-containing retained and root-free discarded static cluster carriers
  are distinguished explicitly; the molecule-realized form of (5.27) remains
  part of the extraction frontier.
- Migrated Definition 3.20 to exact layer clusters and auxiliary graphs and
  proved the canonical one-layer bridge to Definition 5.7. The literal
  difference at `s = 1` is preserved: Definition 3.20's `T` class requires no
  initial links, while Definition 5.7's `F` class does not. Their equivalence
  is therefore proved both with that condition exposed and in the combined
  exact statement. The exact `T^err` creation characterization is also
  available.
- Defined the artificial Penrose operator of equation (5.29) on one common
  ambient phase carrier, including the exact `AL'(F)` noninteraction product,
  selected-forest parity, retained-coordinate transport, and pointwise
  zero-one product estimate. It is restricted to the regular selection case,
  requires Definition-5.3 contexts only on their two cluster-event supports,
  and uses neutral off-support totalization. This theorem is relative to an
  explicit retained molecule and coordinate-extraction boundary; it does not
  identify the retained molecule with the full creation target or assert
  transport positivity.
- Independent semantic audits found no empty-cluster, endpoint-orientation,
  quotient, multiplicity, or sign defect in the Definition-3.20/Definition-5.7
  bridge or graph-component transfer. Review of equation (5.29) identified and
  corrected two boundary-scope issues: it is regular-case only, and its
  Definition-5.3 contexts are support-dependent. The integrated axiom audit
  reports only `Classical.choice`, `Quot.sound`, and `propext`.
- Reversed every supplied labeled O-creation chain to a dependent
  `AllODeletion`, with the last creation deleted first. The cumulative
  deletion line equivalence is exactly the final-to-base ancestry map,
  physical labels commute with it, and the deletion sites are exactly both
  the final O-atoms and the trace's inserted-atom carrier.
- Constructed the exact subtype equivalence between all particle lines in a
  target deleted cluster and all particle lines in its corresponding base
  C-component. This includes atom-free lines and proves the exact
  particle-count equality and transfer of the `Lambda` bound.
- Constructed the literal induced raw bond multigraph used by Definition
  3.13 and proved its circuit rank equals the existing recollision number.
  One certified O-deletion preserves the exact cluster C-skeleton multigraph;
  iterating this comparison along a supplied creation trace proves exact
  target-cluster/base-component recollision equality and transfers the
  `Gamma` bound. Bond identities, loops, parallel bonds, C-atom-free clusters,
  and atom-free base components remain present.
- Added a carrier-exact whole-component restriction interface for standalone
  target molecules. It covers atoms, edges, ports, all particle lines,
  internal initial links, layers, certified ends, incidence, seriality,
  parenthood, and complete ordered line traversals. Atom-free lines remain
  literal. The interface is evidence about a supplied target and does not
  assert unconditional construction.
- Added the exact retained/discarded extraction boundary for a supplied
  creation trace. It packages two supplied standalone molecules, both exact
  whole-component restrictions, physical-label transport, and the explicit
  no-cross-initial-link partition. It derives component equivalences, exact
  line and label partitions, preservation of intrinsic root status, an
  equivalence from retained O-atoms to selected forest edges, the retained
  sign, and the discarded C-molecule property. External labels in `[1,s]`
  are deliberately not identified with intrinsic roots.
- Added an explicit rerooting construction that changes only line finish
  values while preserving the complete incidence, labels, cluster carriers,
  counts, recollision multigraphs, and forest predicate definitionally. For
  the supplied retained restriction it proves that every label in `[1,s]`
  occurs, reroots exactly those lines, and derives both
  `r(M) = [s]` and the requirement that every complete component contains an
  intrinsic root. Both rerooting modules passed independent semantic audits.
- Proved the coordinate-level commutation of Definition-5.1 extended partial
  flow maps on disjoint particle subsets, including arbitrary distinct blocks
  of a supplied finite disjoint family. This result deliberately does not
  infer commutation of the fiber-sum operators without a separate fiber and
  summability argument.
- Formalized the exact noncommutative list algebra required by equation
  (5.28): permutation requires explicit pairwise component commutation, and
  moving the discarded block past the retained middle multiplier requires a
  separate discarded/middle commutation law. The resulting order is retained
  operator, then middle multiplier, then discarded operator, so the discarded
  block acts first pointwise. Physical instantiation remains open.
- The post-integration build completes 8,765 jobs. The umbrella contains 109
  modules; trust scans 110 Lean files; the import graph has 180 internal edges;
  the axiom audit covers 510 declarations; and the English, documentation-link,
  declaration-index, generated-import, and whitespace checks pass.

## 2026-08-06 - Exact restriction transport and equations (5.25)--(5.26)

- Completed exact deleted-cluster transport through every supplied
  whole-component restriction. The construction gives literal equivalences
  on complete components, deleted clusters, cluster-line fibers, C-atoms, and
  maximal-segment bonds; lower and upper bond endpoints commute separately.
  The resulting multigraph isomorphisms preserve loops, parallel bond
  identities, empty-end clusters, C-atom-free clusters, atom-free lines, and
  singleton maximal segments.
- Proved preservation of the exact per-cluster recollision number and
  transported the auxiliary deleted-cluster graph to the selected source
  graph. Forest inheritance is now a theorem, still conditional on the
  supplied restriction realization rather than an unconditional construction.
- Added the public Definition-5.7 bridge from the standalone exact cluster
  API to the generic deleted-cluster restriction API. It identifies the
  literal bond multigraphs and hence their circuit ranks without collapsing
  loop endpoint slots or parallel bonds.
- Combined that bridge with the audited rerooting and creation-trace results.
  For every supplied trace and retained/discarded realization, the rerooted
  retained molecule now satisfies the complete exact regular/error
  representative disjunction, including the root set, component root clause,
  particle and recollision bounds, forest condition, and both Case-1/Case-2
  component-count alternatives. The discarded molecule is proved one-layer,
  a C-molecule, exactly cluster-bounded, and labeled by the literal complement.
- Formalized the exact index boundaries in equations (5.25) and (5.26).
  Creation schedules and traces are proposition-valued witnesses rather than
  summation coordinates; the retained union is an untagged `Or` subtype rather
  than a multiplicity-producing `Sum`; and the printed pair stores neither a
  forest nor a construction certificate. Surjectivity of the equation-(5.25)
  forgetful map is proved. Its injectivity and the global equation-(5.26)
  equivalence remain explicit, uninhabited mathematical boundaries.
- Constructed the literal equation-(5.26) pair and its split-relation witness
  from any one supplied trace and restriction realization. This is the exact
  local realization theorem and does not claim a global bijection.
- Added canonical inherited physical labels to the fixed complete-component
  restriction data. The low-level retained/discarded builder exposes the two
  ordinary well-formedness certificates and exact no-cross-link partition; the
  final builder discharges well-formedness canonically, and the physical
  no-link branch derives the link partition along the trace. No standalone
  carrier or labeling choice remains. The construction remains local to one
  schedule and trace and does not prove global coverage or trace independence.
- Proved that every canonical complete-component restriction inherits exact
  top and bottom atom valence, parent acyclicity, the full layer certificate,
  and the full initial-link certificate, including empty carrier cases. Full
  target well-formedness was reduced exactly to the ordinary
  `RawIncidence.LinePathWellFormed` certificate, with no hidden closure premise.
- Proved that final line-path certificate unconditionally. Exact full and
  side-resolved port fibers transport bond orientation and all end arities;
  bottom/top end fibers preserve unique endpoints, including empty ends; and
  recursive traversals preserve ordered edges, ordered atoms, both `Nodup`
  laws, and equality with the full target edge fiber. Thus every canonical
  complete-component restriction is now an unconditional exact realization,
  including empty selections and atom-free one-edge lines.
- Constructed the unconditional fixed-trace physical equation-(5.26) split
  boundary. The physical base supplies the no-link premise, so no carrier,
  labeling, well-formedness, line-path, or link-partition choice remains.
  That constructor itself remains local to its supplied schedule and trace;
  cross-trace independence and the global bijection are not asserted.
- Closed the created-class coverage half of equation (5.26). Every physical
  created quotient class has a raw source presentation whose schedule and
  certified trace exist propositionally; choosing those witnesses and applying
  the canonical split gives surjectivity of the created projection under the
  exact premise `2 ≤ Lambda`. Pair projection coverage and equality of the two
  split fibers remain open.
- Derived the signed-series reindexing theorems for (5.25), (5.26), and their
  composite from supplied global boundary inhabitants. Summand compatibility
  and convergence remain explicit hypotheses. The exact regular and error
  predicates are proved disjoint by their strict-versus-saturated component
  counts; only after that proof is the untagged pair carrier reindexed as a
  disjoint sum, yielding the regular-plus-error `tsum` decomposition without
  duplicating a molecule.
- Closed the abstract fiber-sum commutation prerequisite for (5.28). The
  iterated two-flow fiber is equivalent to the fiber of the composed point
  map in the exact order `S_first (S_second f) = S_(first o second) f`.
  Fixed-density theorems expose inner, outer, composed, and sigma/Fubini
  summability separately; bundled linear operators require universal
  summability and both Fubini orders. Disjoint partial flows then commute as
  operators under precisely those premises. A universally summable flow on
  one subset also commutes with multiplication by a function depending only
  on disjoint coordinates. No fiber finiteness or physical summability is
  inferred from coordinate disjointness.
- Lifted those two operator facts to a finite ordered component family on one
  literal full phase carrier. Pairwise support disjointness plus both-order
  analytic witnesses now derive component commutation; retained-coordinate
  dependence derives discarded/multiplier commutation. The resulting theorem
  proves the exact `retained o middle o discarded` regrouping, with discarded
  acting first. This pure-flow theorem is retained as a generic skeleton and
  is not labeled as the printed physical equation (5.28).
- Added localized component factors of the literal form
  `S_j o 1_j`. Their commutation on disjoint supports is derived from flow
  commutation, both cross flow/multiplier commutations, and pointwise
  multiplication commutation. The analytic flow hypotheses remain universal
  summability plus both composed-flow Fubini orders.
- Proved that the exact Definition-5.3 truncated molecule indicator depends
  only on the molecule particle set. The proof transports the complete
  reduction, particle-line, and no-unexpected-precollision package through
  equality of the restricted partial trajectories; no ambient locality
  assumption is introduced.
- Transported the rooted base-cluster union and its literal complement through
  the exact one-based component equivalence. The retained and discarded label
  sets are disjoint and cover all component labels; the full list is a
  permutation of retained followed by discarded; and the retained particle
  support union is disjoint from every discarded component support.
- Specialized the rooted regrouping theorem so every local factor is the
  Definition-5.1 partial-flow operator
  `S_{p(M_j)}^{Lambda,Gamma}(tau) o 1_{M_j}^{Lambda,Gamma}`. Independent
  semantic audits passed
  the cluster complement, equivalence direction, list orientation, support
  disjointness, indicator locality, and final operator order. A concrete
  component-realization predicate, the selected-forest interaction and
  `1_prec` middle multiplier, its equation-(5.10) identification, and the
  analytic witnesses remain explicit physical boundaries.
- The integrated build completes 8,772 jobs. The generated umbrella contains
  116 modules; trust scans 117 Lean files; the import graph has 194 internal
  edges; the axiom audit covers 548 declarations; and the blueprint checks
  2,070 declarations. Generated-import, trust, layer, axiom, English,
  documentation-link, declaration-index, and whitespace checks all pass.

Next frontier: identify the equation-(5.28) middle multiplier with the exact
selected-forest interaction and overlap-order product, prove its retained
coordinate dependence, and connect the retained localized block to equation
(5.10). Constructing certified creation traces and retained/discarded
restriction realizations, inhabiting the exact global (5.25)--(5.26)
boundaries, the molecule-realized form of (5.27), and identity (5.17) also
remain open. The transport forms of the Penrose bounds (5.12)--(5.13), the
remaining dynamics, and the analytic estimates are not yet closed.

## 2026-08-06 - Certified equation-(5.10) middle and regular equation-(5.28) bridge

- Split the boundary-certified equation-(5.10) multiplier into the product of
  reconstructed-cluster indicators and a named middle multiplier. The latter
  is the multiplicity-free product of all joined-pair interaction indicators
  times the certified overlap-order indicator; it is not the `AL'(F)` factor
  from equation (5.29).
- Proved that reconstructed cluster supports cover the exact ambient support,
  and proved locality of every joined-pair interaction indicator, the
  certified overlap-order indicator, and their complete middle product on
  that ambient support. These are derived theorems, not additional locality
  fields in the equation-(5.28) bridge.
- Reindexed the joined-pair product by the selected forest using an explicit
  equivalence that also preserves the actual unordered source-edge pair.
  Reindexed the retained cluster-indicator product by the retained component
  labels and derived equality between the retained support union and the
  retained equation-(5.10) ambient support.
- Proved the conditional regular-family retained regrouping modeled on the
  last-line step of equation (5.28). It uses Definition-5.1 partial-flow
  localized factors, has the exact right-to-left order with the discarded
  block acting first, and identifies the retained block with the associated
  retained transport only after multiplication by the complete certified
  truncated indicator.
- Added the event-supported Lemma-5.6 operator bridge from a Definition-5.1
  partial flow to the corresponding molecule-prescribed flow. The theorem is
  per component and only after right composition with the exact
  Definition-5.3 indicator; universal signed-fiber summability for both flow
  maps remains an explicit premise. No equality of bare flows or bare
  transport operators is asserted.
- Lifted the support-restricted component equality to arbitrary ordered
  component lists without a permutation. The resulting conditional
  regular-family equation-(5.28) theorem displays every full and discarded
  localized factor as the molecule-prescribed
  `S_{M_j}(tau) o 1_{M_j}^{Lambda,Gamma}` operator while preserving the exact
  `retained o middle o discarded` order. Its component realization, carrier
  compatibility, summability, and Fubini witnesses remain explicit inputs.
- The full-reduction schedule used by the certified overlap-order event is a
  sufficient refinement of the paper's literal `1_prec` condition. The
  converse, or a proof that the extra reduction data is redundant on the
  support of the other equation-(5.10) factors, remains open. Accordingly,
  the current factorization is exact for the certified boundary indicator and
  is not yet an unconditional identification with the literal printed
  `1_prec` factor.

## 2026-08-06 - Conditional physical equation (5.27) and Definition-3.17 equation (5.28)

- Added a conditional physical realization of every possible-overlap factor
  in equation (5.27). Each indexed base component is supplied by a full
  singleton `ComponentRestrictionRealization`, not an arbitrary edge map.
  The exact source edge is transported through the restriction equivalence,
  and its edge form and physical particle-line label are derived.
- Defined the corresponding support-dependent Definition-5.3 interaction
  event and neutral off-support totalization. On simultaneous component
  support the noninteraction factor is literally the Definition-5.3 factor.
  The `AL(F) = AL'(F) union discarded-internal` decomposition now yields both
  the pointwise noninteraction-multiplier identity and the multiplication-
  operator composition in equation (5.27).
- Strengthened `Definition510Equation528RegularEquation510Bridge` so every
  retained and discarded indexed component is physically aligned with its
  exact singleton component of the fixed base molecule through a full
  component restriction and transported physical labels. The abstract
  component predicate no longer weakens the meaning of a supplied bridge.
- Replaced the stale generic final theorem name by
  `definition510Equation528_regularDefinition317Regrouping`. This theorem is
  specialized to
  `definition56Definition317ExtensionInvariantComponentPrescriptionPredicates`.
  Each component predicate contains both the literal Definition-3.17
  governing equality and the strongest available extension-invariance
  certificate. Because the retained molecule may contain O-atoms, the theorem
  separately requires a `GeneralMoleculePrescriptionContext` and a proof that
  the retained associated dynamics satisfies
  `definition317ExtensionInvariantGeneralMoleculePrescriptionPredicate`,
  which likewise contains the literal general governing equality and the
  transported extension-invariance certificate.
- The theorem remains conditional. Both the retained general-molecule context
  and the component C-molecule contexts contain reduction-oracle data. Their
  existence and the required extension-invariance witnesses, the retained
  strengthened-predicate proof, the event-supported Lemma-5.6 `flowBridge`,
  universal summability, both Fubini orders, retained-transport compatibility,
  and inhabitants of both carrier bridges are explicit assumptions rather
  than constructed conclusions.
- The integrated build completes 8,789 jobs. The generated umbrella contains
  133 modules; trust scans 134 Lean files; the import graph has 225 internal
  edges; the axiom audit covers 611 declarations; and the blueprint checks
  2,229 declarations. Generated-import, trust, layer, axiom, English,
  documentation-link, declaration-index, and whitespace checks all pass.

Next frontier: construct those boundary and analytic inhabitants. The current
equation-(5.28) theorem is regular-family only and does not prove the first
printed equality from `S_{M_F} o 1_{M_F}` to the full localized product or the
error-family identity. The certified full-reduction order schedule is still
only a sufficient refinement of the literal `1_prec` factor. Unconditional
creation traces and restrictions, global equations-(5.25)--(5.26) boundary
inhabitants, and the full identity (5.17) remain open.

## 2026-08-06 - Retained-fiber and physical-complement layers toward equation (5.17)

- Added pointwise operator series for signed Definition-5.7 operators and the
  pointwise operator lifting of Definition 1.6(7)'s `O_1` notation. Exact
  equation-(5.25)/(5.26) reindexing now transports a source operator series to
  the pair carrier and splits it into the disjoint regular and error branches.
- Proved exact equivalences from each pair branch to a sigma type consisting
  of one retained representative and its discarded-complement fiber. An
  independent audit found that pair-family summability already transports to
  sigma summability and supplies the required `tsum_sigma` interchange.
  Accordingly, the collapse API was tightened: its only additional field is
  the per-retained inner-`tsum` identity. Complement-fiber and retained-family
  summability are derived theorems rather than duplicated assumptions.
- Constructed the literal Definition-5.1 particle subset of every labeled
  molecule, the exact molecule-line equivalence with that subset, and the
  canonical Definition-5.3 one-layer C-molecule carried by every discarded
  complement. Its particle set is proved to be exactly `[N] \ p(M)`.
  Regular and error retained indices are packaged as exact one-layer
  molecules and ambient realizations with their original physical labels.
  In both branches, retained and discarded particle sets are disjoint and
  cover `[N]`.
- Defined the exact complementary point map on the original ambient
  configuration carrier as the extended partial flow on `[N] \ p(M)`, so the
  retained coordinates are frozen. Under explicit universal signed-fiber
  summability it becomes the linear operator
  `S_[N]\p(M)^(Lambda,Gamma)(t)`. No invalid relabeling to a new ambient
  particle number is used.
- Added finite operator-sum algebra and proved that a retained operator
  distributes over an explicitly enumerated finite equation-(5.6) sum. No
  arbitrary algebraic linear map is moved through a genuine infinite `tsum`.
- Isolated the missing subset-local equation-(5.6) input in
  `Definition510Equation517ComplementEquation56Boundary`. It is branch
  neutral, locks the truncation caps definitionally to
  `parameters.Lambda/Gamma`, and stores exactly a duplicate-free finite
  discarded-fiber enumeration, complement-flow universal summability,
  discarded-block operators, and their finite operator identity with the
  physical complementary flow.
- Added `ExactPenroseEquation517SubsetLocalEquation56.lean`. It defines
  bounded one-layer C-molecules on an arbitrary literal active subset of
  `Fin N`, unordered component families covering exactly that subset with
  `k <= active.card`, exact family/molecule finite enumerations, and the
  equivalence with the discarded-complement fiber. A cap-locked subset-local
  expansion now constructs the preceding complement boundary by exact finite
  reindexing. This construction still takes the physical family blocks,
  universal flow summability, and the subset-local equation-(5.6) operator
  identity as inputs. The localized Lemma-5.6, AE representative and support
  transfer, typed Definition-5.3 block identification, and physical empty-
  subset identity remain open.
- For the regular branch, a supplied exact pair-term factorization constructs
  the retained operator
  `penroseBlock(M).comp S_[N]\p(M)^(Lambda,Gamma)(t)` and the precise regular
  fiber-collapse boundary. For the error branch, termwise pointwise-operator
  `O_1` domination lifts over the finite discarded fiber, and the majorant
  series is proved equal to
  `unsignedBlock(M).comp S_[N]\p(M)^(Lambda,Gamma)(t)`. The actual retained
  error operator and its exact error-fiber collapse boundary are constructed.
- Added `definition510Equation517_conditionalPhysicalRetainedAssembly`. From
  source-family pointwise summability it derives pair, branch, and retained-
  family summability and proves the exact conditional identity between the
  source series and the regular physical-retained series plus the retained
  actual-error series. The separate global `O_1` theorem requires explicit
  pointwise summability of the retained physical-majorant family; it is an
  additional consequence and is not conflated with the paper's termwise
  `O_1` notation. The assembly also has a literal specialization at the
  printed layer time `tau`.
- These are conditional physical-shape and assembly results, not the full
  Proposition 5.10 theorem. Still required are physical inhabitants of the
  subset-local equation-(5.6) expansion, instantiation of the source and pair
  summands, the regular Penrose and error unsigned blocks, the global
  equation-(5.25)/(5.26) bijections, the initial and error-family parts of
  equation (5.28), the literal `1_prec` converse, retained-majorant
  convergence for any global `O_1` consequence, and the remaining positivity
  and dynamical estimates.
- The integrated build completes 8,798 jobs. The generated umbrella contains
  142 modules; trust scans 143 Lean files; the import graph has 237 internal
  edges; the axiom audit covers 669 declarations; and the blueprint checks
  2,376 declarations. Generated-import, trust, layer, axiom, English,
  documentation-link, declaration-index, and whitespace checks all pass.

## 2026-08-06 - Subset-local Lemma 5.6 and carrier-correctness audit

- Added an exact one-based indexing of every unordered subset-local component
  family. The indexed carrier is tied by equality to the selected
  equation-(5.6) family, its component particle sets are pairwise disjoint,
  and their union is exactly the original active subset of `Fin N`.
- Formalized the two local conditions in Lemma 5.6, the almost-everywhere
  reduction equivalence as an explicit claim, the active partial-flow product,
  and the molecule-prescribed component-flow product. The two pointwise
  dependencies imply the trajectory-map factorization in equations
  (5.7)--(5.8). The almost-everywhere field is not used to promote this to a
  pointwise reduction theorem.
- Added the exact Definition-3.17 specialization. Every component predicate is
  definitionally fixed to its supplied `CMoleculePrescriptionContext`; the
  stronger extension-invariant specialization is separate. Contexts,
  reduction oracles, certified dynamics, and source claims remain explicit
  inputs, so this is a faithful conditional packaging layer rather than an
  existence theorem.
- Proved that the flow on the empty active subset is the identity, that its
  signed fiber sum is universally summable, and that its linear operator is
  `LinearMap.id`. The same facts are proved for zero-component products and
  for the full-retained complementary branch. A literal empty one-layer
  C-molecule and genuine empty unordered and indexed component-family
  equivalences are constructed; only existence, not uniqueness, is claimed.
- A carrier audit found a real defect in the unrestricted equation-(5.26)
  boundary. A well-formed one-layer base may currently contain an initial link
  crossing the retained/discarded complete-component partition, making the
  required `initialLinkPartition` impossible. A compiled counterexample is in
  `tmp/CarrierAudit.lean`.
- The faithful repair is to require `linkCount = 0` throughout the dynamical
  one-layer carriers of Sections 5.1--5.2. Topological reduction does not read
  initial links, equations (5.2)--(5.31) contain no initial-link factor, and
  initial links enter separately in Proposition 5.18. Preservation through
  O-creation and component restriction has been verified in
  `tmp/NoInitialLinkAudit.lean` and is being promoted to production.
- A second independent issue remains in equation (5.25): literal equality of
  raw finite carrier names is stronger than the paper's structural molecule
  correspondence. The corrected reindexing will use an isomorphism preserving
  every physical particle label. The existing Definition-3.3 equivalence is
  insufficient because it preserves only root labels.
- The integrated build completes 8,802 jobs. The generated umbrella contains
  146 modules; trust scans 147 Lean files; the axiom audit covers 692
  declarations; and the blueprint checks 2,476 declarations.

## 2026-08-06 - Physical Section-5 carriers and isomorphism transport

- Corrected a semantic over-strengthening found by independent audit.
  `Definition53MoleculeReductionWitness` is again link-agnostic: Definition
  3.8 topological reduction does not inspect initial links, and Footnote 7 is
  represented only by the prohibition of unexpected pre-collisions. The
  zero-initial-link condition is imposed separately on the physical
  Section-5.1--5.2 carriers.
- Added physical one-layer, full, bounded, and finite-enumeration carriers,
  together with physical exact `F_Lambda` and `F_Lambda^err` subcarriers. The
  latter are explicitly dynamical subcarriers and are not identified with the
  literal Definition-5.7 predicates, which do not themselves state a
  no-initial-link condition.
- Added both raw-presentation and faithful class-level physical forms of
  equation (5.2). The raw form remains a stronger conditional audit interface
  because it assumes literal uniqueness of finite identity names. The
  paper-facing form quotients bounded no-link one-layer C-molecules by
  Definition-3.3 isomorphism, preserving root labels while forgetting non-root
  labels exactly as required by Remark 3.4. Following Definition 1.6(6), the
  class event is a `Quotient.lift` of the raw Definition-5.3 event from an
  explicit representative-invariance hypothesis, rather than an existential
  saturation. That invariance, the finite class enumeration, and class-level
  unique bounded reduction are explicit hypotheses; none is asserted to be
  constructed here.
- Constructed the strict physical-label-preserving molecule isomorphism
  needed by the Section-5 quotient carriers. It preserves every particle
  label, not only root labels. Exact complete components and all-O-deleted
  clusters now transport through explicit quotient equivalences, and their
  owner square, particle-line fibers, component cluster fibers, root
  coverage, and numerical cardinalities commute exactly.
- Constructed literal multigraph isomorphisms for both the deleted-cluster
  auxiliary graph and every exact-cluster bond multigraph. The edge
  equivalences retain literal identities, so loops, parallel O-atoms, and
  parallel bonds are preserved. Foresthood and exact recollision number
  therefore transport without a cardinality-only shortcut.
- Proved invariance of the literal exact Definition-5.7 common, regular, and
  error representative predicates, including the unique saturated component.
  The physical regular and error predicates then transport by additionally
  using exact label-set and link-count preservation. Physical exact regular
  and error quotient class carriers are now available.
- Added the corrected equation-(5.26) raw physical pair representative and
  its componentwise physical-label-preserving quotient. The retained carrier
  is the untagged regular/error union; the discarded carrier is a bounded
  physical one-layer C-molecule on the exact complementary label set. No
  cross-link, forest, trace, or gluing datum is added to the printed pair.
- Added the corrected equation-(5.25) raw physical source and image-defined
  created representative. The physical bounded base supplies the independent
  zero-link certificate, and exact preservation along a creation trace proves
  that every created target has zero links. The target is quotiented by
  all-label-preserving physical isomorphism.
- Added a strict source-presentation isomorphism which transports the base,
  target, both possible-overlap edge slots, physical order, selected forest,
  chronological schedule, cumulative edge ancestry, and final O-atom
  ownership. Its identity, inverse, composition, setoid, and quotient are
  proved. The quotient forgets surjectively to created classes, but the
  witness transports are still explicit boundary data and no injectivity or
  bijection is inferred.
- Audited that trace-transport relation against the printed `(M, F, prec)`
  index and found it strictly stronger than the paper: schedules and traces
  occur only in a proposition-valued realizability certificate. Added the
  paper-facing structural source relation, which preserves the base, target,
  both overlap endpoints, physical order, and selected forest but imposes no
  relation on hidden witness spaces. It is a setoid; the old trace-transport
  quotient projects surjectively onto it; both forgetful maps commute; and
  its forgetful map is surjective. Its raw uniqueness criterion is exactly
  equivalent to quotient injectivity, with no inhabitant asserted.
- Added an explicit physical local split boundary from equation (5.25) to the
  equation-(5.26) pair. It carries a concrete schedule, certified creation
  trace, whole-component restriction realization, and `2 <= Lambda`; from
  these it derives the retained/discarded no-link facts and exact physical
  regular/error classification. It constructs the strict physical pair and its
  quotient class and agrees with the older literal local pair after forgetting
  certificates. Boundary existence and choice independence remain open.
- Isolated the exact remaining equation-(5.25) uniqueness obligation. Raw
  target equivalence determining the complete source presentation is proved
  logically equivalent to injectivity of the source-class forgetful map. A
  proposition-valued boundary conditionally supplies the strict physical
  equivalence and quotient-class recovery laws. No boundary inhabitant or raw
  representative equality is asserted.
- Added strict quotient-summand descent for equation (5.25). Separate source
  and created-target invariance predicates justify both `Quotient.lift`s, raw
  forgetful compatibility descends to class terms, and a supplied bijection
  boundary transports signed summability and `tsum`. This does not implement
  Definition-3.3 non-root-label averaging or construct the physical operator
  summands.
- Built on the existing exact all-O reversal of every supplied creation trace
  to prove that the final O-atoms recover the literal selected-overlap finset.
  Target isomorphisms therefore induce an exact equivalence of
  selected-overlap subtypes. This remains trace-relative and proves neither
  deletion-order independence nor endpoint/order compatibility.
- Factored the remaining equation-(5.25) raw uniqueness criterion exactly
  into base deletion-normal-form uniqueness and source coherence. Neither
  conjunct is asserted; the factorization identifies the next mathematical
  proof obligations without weakening the strict source relation.
- Isolated the exact equation-(5.26) quotient span. Its missing criterion is
  surjectivity of both split projections together with equality of their
  fibers. This is proved equivalent to the split relation being the graph of
  a compatible quotient equivalence, from which graph, bidirectional
  uniqueness, recovery, and equivalence-uniqueness laws follow. The criterion
  is now partially inhabited: canonical restriction existence, fixed-trace
  restriction-choice independence, and created-projection coverage are proved.
  Pair coverage and cross-schedule/trace fiber equality remain open.
- Added strict equation-(5.26) quotient-summand descent and conditional signed
  reindexing. Pair invariance is exactly componentwise all-label-preserving
  equivalence; created and pair terms must agree on every certified split.
  The supplied split-span boundary then transports summability and `tsum`.
  No physical operator term or Definition-3.3 averaging theorem is inferred.
- Composed the conditional equation-(5.25) and equation-(5.26) strict
  equivalences and their summation theorems. The resulting source-to-pair
  `tsum` identity keeps both boundary inhabitants, all three quotient
  invariance proofs, and both raw compatibility statements explicit.
- Migrated the first equation-(5.17) operator-series reindexing from the old
  literal carriers to the corrected strict physical source, created, and pair
  quotients. Raw operator families now have exact setoid-invariance and
  compatibility predicates, descend by `Quotient.lift`, and conditionally
  give pointwise pair summability and equality of the two linear-operator
  series. Concrete Definition-5.7 operator families remain open.
- Descended the physical regular and error predicates to strict pair classes,
  proved them exhaustive and disjoint, and constructed the multiplicity-free
  quotient equivalence to the sum of regular/error branches. Signed
  summability and `tsum` now split exactly at the corrected physical pair
  layer. Identification with later Definition-3.3 classes remains separate.
- Lifted the corrected physical regular/error split to pointwise-summable
  linear-operator families. The strict physical source operator series is
  conditionally equal to the sum of its regular and error pair-class series.
  Concrete Penrose/error operator terms and discarded-fiber collapse remain
  explicit later obligations.
- Migrated the scalar and linear-operator reindexing interfaces from the
  auxiliary trace-transport quotient to the paper-facing structural source
  quotient. The equation-(5.25) and composite equation-(5.25)/(5.26) `tsum`
  theorems, pointwise summability transport, operator-series equality, and
  regular/error operator split now require only structural source invariance.
  Both bijection boundaries and all term compatibilities remain explicit.
- Proved the unconditional C-skeleton normal form preserved by every complete
  all-O deletion. Any two terminal C-molecules reached from the same source,
  or from exactly isomorphic sources, have canonical equivalences of their
  C-atoms and raw edges preserving side-resolved incidence, port arity, and,
  for full terminals, the exact raw edge form. This is independent of deletion
  order and retains empty ends and parallel edge identities. A terminating
  Newman-style theorem separately shows that an explicit local terminal
  diamond criterion would imply complete terminal molecule-data uniqueness.
  The diamond criterion and the stronger line-coherent complete-isomorphism
  criterion remain uninhabited. The latter is proved sufficient for the
  physical equation-(5.25) base-normal-form conjunct, leaving the precise
  port/line/layer/link lift and source coherence as open obligations.
- Independent audits of the paper-facing extensional scalar and operator
  reindexing modules passed without edits. They confirmed that quotient
  invariance is exactly structural, that no trace or creation-witness
  transport is hidden in the source relation, and that the composite
  source-to-created-to-pair orientation and regular/error split are correct.
- Proved the first unconditional equation-(5.26) choice-independence result.
  For one fixed physical source, overlap schedule, and certified creation
  trace, any two supplied whole-component restriction realizations are
  canonically physically isomorphic through their common source carriers.
  The retained isomorphism survives the common external-root rerooting, the
  discarded isomorphism preserves every physical label, and the resulting
  strict physical pair quotient classes are equal. This removes dependence
  on fresh standalone carrier names and restriction certificates. It does not
  itself construct a restriction realization; the later canonical modules do.
  It still does not compare different schedules or traces or prove pair
  coverage.
- Reduced the paper-facing equation-(5.25) source-coherence problem to one
  exact forest equation. A physical isomorphism of the two C-molecule bases
  canonically and uniquely induces the equivalence of all possible overlaps;
  both ordered source-edge slots and the complete four-coordinate physical
  order are preserved automatically. With fixed base and target physical
  isomorphisms, structural source equivalence is equivalent to the canonical
  overlap equivalence mapping the first selected forest onto the second. A
  target isomorphism and two supplied traces also reconstruct an independent
  selected-overlap subtype equivalence; pointwise agreement of these two maps
  implies the forest law and hence the paper-facing source isomorphism. Neither
  agreement nor the forest law is inhabited, and no hidden witness-space
  transport is assumed.
- Packaged the resulting exact equation-(5.25) reconstruction criterion: every
  physical equivalence of created targets must admit a physical base
  isomorphism satisfying the canonical forest law. This existential condition
  is proved equivalent both to paper-facing raw source uniqueness and to
  injectivity of the extensional source-to-created quotient map. It converts
  to and from the existing proposition-valued bijection boundary without
  constructing an inhabitant or claiming uniqueness of the chosen base
  isomorphism.
- Reindexed the remaining selected-forest coherence square by the final
  O-atoms and reduced it exactly to two ordered base-edge ancestry equations.
  The resulting iff follows each final O-atom through the first trace's
  reconstruction, the physical target isomorphism, and the second trace's
  reconstruction, while the base isomorphism acts separately on `firstEdge`
  and `secondEdge`. No orientation is forgotten. This is an exact local form
  of the still-uninhabited coherence condition, not a proof that it is
  automatic or independent of trace choice.
- Constructed the canonical finite-carrier restriction to any finite union of
  complete molecule components. The atom, edge, port, particle-line, and
  internal-link carriers are exactly the existing retained subtypes with fresh
  canonical `Fin` names. Raw incidence, all layer fields, internal link ends,
  bottom/top end equivalences, and recursive `SerialAt`/`ParentVia` traversal
  transport are explicit; empty ends, atom-free lines, loops, parallel edges,
  and diagonal link pairs are not collapsed. All ordinary well-formedness
  fields, including exact oriented line paths, are now inherited from the
  source, yielding an unconditional canonical `ComponentRestrictionRealization`.
- No unconditional physical equation-(5.25) or equation-(5.26) bijection is
  claimed yet.
  The old literal boundaries and trace-transport quotient remain conditional
  auxiliary interfaces. The active next layer must prove the canonical forest
  law and complete all-O-deletion lift for equation (5.25), then pair coverage
  and cross-schedule/trace fiber equality for equation (5.26). Restriction
  existence and created-class coverage are closed. The later Definition-3.3
  non-root relabeling symmetry remains separate.
- The integrated umbrella builds successfully with 8,840 jobs and 184 project
  modules. Trust scanning covers 185 Lean files; the import graph has 319
  internal edges; the axiom audit covers 850 declarations using only
  `Classical.choice`, `Quot.sound`, and `propext`; and the blueprint resolves
  2,993 declarations. Generated-import, trust, layer, axiom, English,
  documentation-link, declaration, and whitespace checks pass.

## 2026-08-07 - Exact equation-(5.26) retained recovery and recombination reduction

- Proved the exact single-layer information-loss boundary for rerooting by a
  finite physical-label set: when every prescribed label occurs, the original
  molecule is physically equivalent to the rerooted molecule if and only if
  the prescribed labels equal the original intrinsic root-label set.
- Specialized this criterion to the retained complete-component restriction
  in equation (5.26). A given historical retained restriction is physically
  equivalent to its externally rerooted coordinate exactly when its original
  intrinsic root-label set was `[1,s]`. Independently, the printed coordinate
  is always stable under a second rerooting by `[1,s]`; the later canonical
  unrooting section is not identified with that historical restriction.
- Separated reverse pair faithfulness into two explicit obligations: retained
  reroot stability for every split boundary, and raw recombination of physical
  isomorphisms of the retained and discarded complete-component restrictions
  into a physical isomorphism of the full created targets.
- Proved that these two obligations imply raw and quotient pair faithfulness.
  Together with the inhabited forward naturality and created-side coverage,
  canonical pair reconstruction and raw restriction recombination now
  assemble into the full conditional physical equation-(5.26) bijection
  boundary.
- No stability, pair-reconstruction, or recombination premise is asserted.
  The next construction frontier is the total labeled disconnected union with
  exact component-restriction recovery, followed by realization of the
  canonical glued pair through certified O-creation.

## 2026-08-07 - Total equation-(5.26) forward semantics and quotient bridges

- Proved physical naturality of canonical complete-component restrictions
  across arbitrary all-label-preserving isomorphisms of creation targets.
  Retained restrictions commute with the common external rerooting by
  `[1,s]`, discarded restrictions commute directly, and arbitrary supplied
  restriction realizations reduce to their canonical restrictions.
- Consequently, all physical split boundaries with the same created quotient
  class have the same strict printed-pair quotient class, even when their
  source presentations, forests, schedules, traces, and restriction witnesses
  differ. This is the forward implication between split fibers; reverse pair
  faithfulness remains open.
- Combined that choice independence with created-side coverage to define the
  total physical equation-(5.26) forward map under `2 <= Lambda`. The split
  relation is exactly its graph, so every created class has a unique output
  pair class. Forward surjectivity is proved equivalent to pair-projection
  coverage, and forward injectivity is proved equivalent to reverse split
  faithfulness; neither property is silently asserted.
- Added unconditional scalar pushforward along the total forward map. A
  summable created-class series is exactly the sum of its pair-indexed fiber
  sums, with zero value off the forward range and all multiplicities retained.
  Under injectivity, image fibers are singletons. More generally, a supplied
  pair term reindexes the created series without pair-carrier surjectivity when
  it agrees on the image and vanishes off the image.
- Lifted the same image-agreement/off-range-zero theorem pointwise to the
  Definition-5.7 linear-operator series. This produces pointwise summability
  and equality of the operator sums without assuming coverage of every broad
  printed pair class.
- Constructed canonical unrooting of a printed retained coordinate as a
  section of external rerooting and proved exact physical recovery after
  rerooting by `[1,s]`. This candidate is not identified with the historical
  pre-split retained restriction; that requires a separate normalization or
  source reconstruction theorem.
- Added the one-way strict-to-Definition-3.3 created quotient map and proved it
  surjective because the two quotients share the same raw representatives.
  Added the one-way strict regular/error pair projections to `Definition511F`
  and `Definition511FError`, forgetting the discarded coordinate and non-root
  physical labels. No injectivity, section, or quotient equivalence is claimed.
- Formalized the finite root-fixing line-permutation group on one labeled
  molecule. It is explicitly equivalent to the full permutation group of the
  non-root-line subtype, has cardinality
  `nonrootLineNumber.factorial`, induces a relabeled molecule with unchanged
  structural data, and preserves Definition-3.3 equivalence.
- Defined Remark 5.13's normalized finite orbit sum and average on that fixed
  carrier. The denominator is proved to be the permutation-group cardinality
  and, under the printed root-label normalization, exactly
  `(particleLineNumber - s).factorial`. The sum and average are invariant under
  changing the fixed-carrier representative by a non-root permutation, and the
  zero-non-root and orbit-invariant cases reduce to the original term. This is
  not identified with a quotient fiber.
- Constructed a normalized representative for every exact regular or error
  Definition-5.7 representative. It preserves all root labels, sends the
  non-root labels increasingly onto `[s+1, particleLineNumber]`, preserves the
  underlying molecule data, and remains in the same Definition-5.11 class.
- Proved that root-fixing permutations are exactly equivalent to the complete
  fixed-carrier subfamily with unchanged full label set and unchanged root
  labels. Consequently that family has factorial cardinality, with the empty
  and all-root boundary cases included.
- Transported the fixed-carrier orbit average across arbitrary supplied
  Definition-3.3 isomorphisms between normalized representatives, under the
  explicit hypothesis that the raw term is invariant under every
  all-physical-label-preserving molecule isomorphism. This gives well-defined
  real-valued averages on `Definition511F` and `Definition511FError`, including
  representative and normalization-choice formulas with the printed
  `(particleLineNumber - s)!` denominator.
- Lifted the normalized Definition-5.11 averages pointwise to arbitrary
  external parameter types. The representative formulas are exact finite
  non-root-permutation sums with denominator
  `(particleLineNumber - s).factorial`; no concrete operator covariance is
  inferred from this functional lifting.
- The canonical increasing normalization is now a certified
  `Definition57OrderPreservingNonrootRelabeling` under the explicit positivity
  of every physical label. Positivity follows from a one-based ambient-label
  bound. The premise is necessary for the current natural-number label type:
  permitting a non-root label `0` can reverse its order relative to a root
  label. Carrier-exact equation (5.15) therefore proves the exact pointwise
  Penrose-operator equality between a representative and its normalized
  representative.
- Added the two literal equation-(5.32) expressions on exact root-line and
  non-root-line carriers. They use the left endpoint `(ell - 1) * tau`, the
  integer-power epsilon factor, an explicit real density family, and explicit
  integrability domains. The signed term takes a visible line-to-`Fin`
  coordinate equivalence; the unsigned term uses the normalized labeling of
  its concrete associated-transport realization. Equation (5.15) transfers
  signed integrability and proves equality of the complete signed integrals
  after canonical normalization. No independence from an arbitrary coordinate
  equivalence or identification with `PaperConfiguration d s` is claimed.
- Assembled the abstract equation-(5.34) outer orbit sum. Its dependent index
  consists of a Definition-5.11 class and a non-root permutation of a chosen
  normalized representative. The regular and error class averages equal the
  corresponding finite orbit-fiber sums, and an explicit `Summable` premise
  flattens the nested class/fiber `tsum` to the dependent Sigma `tsum`. This is
  the exact quotient/orbit reindexing skeleton, not yet the specialization to
  the concrete equation-(5.32) term; physical-isomorphism covariance,
  coordinate symmetry/transport, and summability of that concrete family
  remain separate obligations.
- The remaining exact equation-(5.26) inverse obligation is forward-map
  injectivity, equivalently reverse split faithfulness. Full pair-carrier
  coverage is a separate stronger condition and is not required by the new
  zero-extension summation route.
- Constructed the actual canonical finite-carrier disjoint union of two
  well-formed molecules, including all five incidence carriers, exact port and
  line fibers, oriented traversals, layers, initial links, full
  well-formedness, and disjoint physical labelings. Empty lines, parallel
  edges, loops, and link identities remain literal.
- Applied that construction to every physical equation-(5.26) pair after
  canonical unrooting of the retained coordinate. The resulting glued
  candidate is a well-formed one-layer no-link molecule with exactly the
  ambient label set `[1,N]`, exactly `N` particle lines, and additive finite
  carriers. It is not yet certified as the target of the selected
  O-creations, so it does not by itself establish pair coverage or reverse
  faithfulness.
- Proved functoriality of finite-carrier disjoint union for raw incidence,
  molecule data, and physical labeled-molecule isomorphisms. Componentwise
  physical equivalence of printed equation-(5.26) pairs therefore produces a
  physical isomorphism of their glued candidates, and the glued-candidate
  construction descends to the strict physical pair quotient. This
  quotient-level naturality still supplies no selected forest or creation
  trace.
- Proved the exact complete-component decomposition of a finite-carrier
  disjoint union. Union components are equivalent to the sum of the two source
  component carriers; the left and right finite images are disjoint and
  exhaustive; all retained atom, edge, port, line, and internal-link carriers
  are classified; and the canonical restrictions to either image recover the
  corresponding source molecule data by an explicit `MoleculeDataIso`.
- Applied that decomposition to the equation-(5.26) glued candidate. A target
  component contains a line labeled in `[1,s]` exactly when it lies in the
  unrooted-retained left image. Thus any supplied certified creation trace
  ending literally at the candidate selects exactly the left image as retained
  and the right image as discarded. Their canonical labeled restrictions are
  physically isomorphic to the unrooted retained and discarded coordinates.
- Consequently, under the still-explicit glued-candidate creation certificate
  and `2 <= Lambda`, the original printed pair class is recovered by an
  explicit canonical split boundary and lies in the realized range of the
  total physical forward map. This is an individual conditional range theorem;
  neither the creation certificate nor broad pair-carrier surjectivity is
  asserted.

## 2026-08-07 - Equation-(5.32) coordinates, covariance, and exact certificate reduction

- Added zero-extension descent for parameterized terms whose natural domains
  are the exact regular and error Definition-5.7 subtypes. Physical invariance
  on those subtypes supplies the existing global Remark-5.13 hypothesis, and
  the resulting Definition-5.11 functions retain the exact normalized
  non-root permutation sums with denominator
  `(particleLineNumber - s).factorial`.
- Identified a normalized molecule's exact line carrier with the paper labels
  `[1, particleLineNumber]` and proved that the induced finite coordinate is
  `j - 1`. Root lines with label set `[1,s]` are equivalently indexed by
  `PaperParticleLabel s`, so `PaperConfiguration d s` now supplies the exact
  root argument of equation (5.32). Canonical normalization preserves that
  root argument and agrees with the source signed term through equation
  (5.15), under the existing positivity and integrability premises.
- Formalized root and non-root configuration reindexing under an exact
  molecule-data isomorphism. Both finite product Lebesgue measures are
  preserved, non-root integrability and integration satisfy exact
  change-of-variables laws, and full root/non-root assembly commutes with the
  configuration equivalence for every compatible line chart. The canonical
  internal `Identity.equivFin` charts are compatible automatically.
- Under an explicit density-renaming hypothesis and carrier-exact equation
  (5.15), proved pointwise physical-isomorphism covariance of the signed
  equation-(5.32) integrand in canonical internal coordinates. Derived target
  integrability from one source-side premise and proved equality of the
  complete signed terms, including the exact integer-power epsilon factor.
  The paper root-coordinate conversion is natural under every physical-label-
  preserving isomorphism.
- Ordinary invariance of the density family under every finite coordinate
  equivalence `Fin m ≃ Fin n` is proved equivalent to the usual same-sector
  permutation-symmetry formulation and sufficient for the molecule-data-
  isomorphism density-renaming hypothesis. Thus the
  covariance premise has a direct permutation-symmetry interface rather than
  remaining an opaque molecule-specific condition.
- Converted every exact regular and error representative to its literal
  one-layer molecule and defined the canonical-coordinate signed equation-
  (5.32) raw term with `PaperConfiguration d s` as a fixed external argument.
  Under the explicit equation-(5.15), density-symmetry, and all-representative
  integrability hypotheses, these raw terms are physically invariant and
  descend through the exact-subtype Remark-5.13 average to `Definition511F`
  and `Definition511FError`. Their representative formulas are the exact
  normalized non-root permutation sums divided by
  `(particleLineNumber - s).factorial`.
- Specialized the equation-(5.34) dependent orbit `tsum` to these concrete
  regular and error canonical-coordinate class functions. Under an explicit
  `Summable` premise on the displayed flattened family, each outer sum over
  Definition-5.11 classes is exactly the dependent sum over a chosen
  normalized representative and all of its non-root permutations. The
  theorem instantiates the correct concrete summand; it does not prove the
  analytic summability premise.
- Kept the remaining chart boundary explicit. The normalized physical
  `j - 1` chart is not automatically compatible with the internal carrier
  reindexing used by equation (5.15) for an arbitrary physical molecule
  isomorphism. Connecting those charts requires an additional coordinate
  symmetry or compatibility theorem; no such equality is inferred here.
- Proved the complete compatible-chart covariance theorem. For any source and
  target normalized line charts satisfying the exact transport equation,
  equation (5.15) and density covariance identify the signed integrands,
  transfer integrability, and identify the complete signed terms. In
  particular, the physical `j - 1` paper-coordinate terms are covariant when
  their two charts satisfy that explicit compatibility premise. The premise
  itself is not asserted for an arbitrary physical molecule isomorphism.
- Characterized the remaining physical-chart premise exactly. For normalized
  source and target representatives, compatibility of the literal `j - 1`
  charts is equivalent to
  `lineFinEquiv = finCongr lineCount_eq.symm`; equivalently, the internal
  finite-coordinate equivalence must preserve every raw index. This is an
  additional criterion on the supplied exact carrier isomorphism, not a
  consequence of preserving physical labels.
- Defined the literal physical-coordinate equation-(5.32) raw terms on
  normalized exact regular and error representatives and extended them by
  zero on the non-normalized branch. Under explicit all-isomorphism chart-
  compatibility families, normalized-only integrability families, equation
  (5.15), and density covariance, these terms are physically invariant and
  descend to both Definition-5.11 quotients. Their representative formulas
  are the exact normalized non-root permutation sums divided by
  `(particleLineNumber - s).factorial`.
- Specialized equation (5.34) to those literal physical-coordinate signed
  class functions. The regular and signed error-family identities retain an
  explicit `Summable` premise; it follows automatically from an additionally
  supplied `Finite` instance for the corresponding Definition-5.11 quotient.
  Neither finiteness nor analytic summability is asserted. These signed
  error-family results remain distinct from the paper's upper/absolute
  error-bound term.
- Formalized that upper equation-(5.32) term independently as the unsigned
  associated operator applied to the absolute density, with the exact epsilon
  power, preceding-layer time, paper root carrier, non-root integral, and
  explicit integrability. Its covariance keeps realization naturality,
  stored-chart compatibility, density invariance, and integrability explicit.
- Defined the upper term on every exact error representative and proved direct
  invariance under Definition-3.3 equivalence. It therefore descends directly
  to `Definition511FError`; its representative formula has no normalization
  average or factorial divisor. Inserting the same invariant term into the
  Remark-5.13 construction is proved to collapse to the direct quotient lift.
- Defined the pointwise-summable outer upper error-class sum appearing on the
  right of the Proposition-5.12 estimate, proved nonnegativity when
  `0 < epsilon`, and proved its equation-(5.34) dependent factorial-orbit
  expansion as a consistency identity. A supplied finite error quotient gives
  both summability premises. This does not yet assert equation (5.33), the
  recurrence decomposition, or the signed-to-upper classwise inequality.
- Reversed every certified complete O-deletion into a literal dependent chain
  of label-preserving O-creations and proved that converting the reversed
  chain back recovers the original deletion sequence. An explicit
  glued-candidate certificate now separates the bounded physical C-base,
  selected Penrose forest, chronological schedule, complete local surgeries,
  cumulative label law, and per-step overlap ancestry. Those fields construct
  a genuine creation trace, created-predicate witness, and individual
  equation-(5.26) forward-range theorem. Existence of the fields for every
  broad pair representative is not asserted.

## 2026-08-07 - Audited equations (5.35)--(5.39) and conditional equation (5.33)

- Added the real signed equation-(5.35) correlation identity, including its
  positive-current-layer and literal paper-coordinate forms. The conversion
  from the nonnegative Section-4 correlation requires
  `Definition48GrandCanonicalPositiveSignedCompatibility`, integrability of
  every fixed-root signed tail slice, and summability of the real factorial
  series through `Definition48Equation535RealCorrelationBoundary`. None of
  these analytic inhabitants is constructed by the identity.
- Proved the equation-(5.37) scalar coefficient in both multiplication orders.
  The complement is represented by `n - (m - s)`, avoiding the incorrect
  intermediate truncation in the direct `Nat` expression `(n - m) + s`.
  `definition537_nonrootComplement_cast_eq_paperExpression` proves after
  coercion to `Int` that this term is exactly the paper's `n - m + s` under
  `s <= m` and `m - s <= n`.
- Added the genuine post-L1 signed factorial tail series
  `definition538PostL1SignedTailSeries`. Its `HasSum` theorem excludes the
  nonsummable `tsum` fallback, the inverse epsilon-rescaling theorem recovers
  the truncated correlation, and the preceding-layer and paper-coordinate
  forms match the time slice used between equations (5.38) and (5.39). The
  molecule corollary
  `definition538_rootRescaling_mul_postL1Series_eq_associatedFactor_paperCoordinates`
  matches the outer root rescaling to the associated-integral epsilon factor.
  This module starts only after tail reindexing and complement-flow L1
  collapse; it proves neither step, nor equation (5.38) before that collapse.
- Added the equation-(5.39) parameter bridge
  `definition533_epsilon_prefactors_mul_eq_associatedIntegralEpsilonFactor`.
  The root-label hypothesis proves both `s <= |M|_p` and
  `|M|_(p\r) = |M|_p - s`, so the grand-canonical and complement factors
  combine to the exact associated-integral integer power. The same module
  connects the current Section-4 target, preceding truncated-correlation
  snapshot, current Definition-5.7 caps, layer `i + 1`, and positive width.
- Proved representative and Definition-5.11 classwise bounds from the signed
  Penrose equation-(5.32) term to the unsigned upper term, with equation
  (5.12), chart compatibility, signed and upper integrability, density
  covariance, realization naturality, and positive epsilon explicit. These
  theorems do not identify the signed Penrose error-class term with the actual
  recurrence error `Err`.
- Added `Definition512Equation533IntegratedActualErrorOrbit` for the supplied
  post-reindexing equation-(5.17) `O1` residual. Its explicit orbitwise
  domination implies genuine summability from upper-orbit summability and
  bounds its sum by the direct unsigned Definition-5.11 error-class `tsum`.
  The module does not construct the orbit or prove its equation-(5.17)
  provenance.
- Added `Definition512Equation539IntegratedBoundary` and
  `definition512Equation533_of_integratedBoundary`. Under the complete
  integrated equation-(5.39) identity, carrier-exact equation (5.15), regular
  physical-chart compatibility and integrability, preceding-density
  invariance, upper realization/naturality/integrability, actual domination,
  and regular/upper orbit summability, the theorem yields exactly the two
  displayed claims in equation (5.33). The regular main term is flattened by
  `definition511FEquation532PhysicalSignedTerm_equation534_orbitSum`; the
  residual remains the supplied actual `O1` orbit and is never replaced by a
  signed Penrose error class.
- Verified the integrated snapshot with an 8,898-job `lake build Boltzmann`.
  The umbrella and layer audit cover 242 modules and 439 internal edges; the
  trust scan covers 243 Lean files; the axiom audit covers 1,161 declarations;
  and the blueprint check covers 3,311 declarations. English-document and
  documentation-link checks pass on 15 files, with 10 local links checked.
- Proposition 5.12 is not closed. At this snapshot, concrete equation-(5.17)
  provenance, subset and grand-canonical reindexing, the complement-flow L1
  step, Fubini, and construction of every required analytic, naturality,
  integrability, domination, and summability inhabitant remained open.

## 2026-08-07 - Current-layer flow transport and fixed-slice L1 progress

- Proved the exact current-layer conjugacy between the zero-based Section-4
  truncated sector flow and the literal one-based Section-5 full flow. The
  carrier equivalence reindexes every flow fiber, transports the explicit
  summability witness from Proposition 4.5(4), and identifies the signed
  fiber-sum operators. A separate selected-subset compatibility field gives
  the analogous partial-flow operator transport; neither theorem applies
  equation (5.17) or moves an integral through an infinite sum.
- Equipped the canonical full, selected, complementary, and split/merge
  configuration equivalences with their measurable structures. The full and
  selected coordinate reindexings and the selected/complement product split
  and merge maps preserve the exact product phase measures. The resulting
  integrability and integral identities in that module are carrier changes;
  the separate complete-configuration theorem below supplies the required
  Bochner Fubini step.
- Specialized the current-layer bridge to the preceding signed sector
  density. For every fixed `(s,n)` equation-(5.35) tail integral, the
  Section-4 transport is replaced pointwise by the Section-5 full-flow
  operator, with integrability transferred from the real equation-(5.35)
  boundary. A sectorwise compatible grand-canonical partial realization then
  performs this substitution in every summand. The rewritten full-flow
  summands have explicit `Summable` and `HasSum` theorems inherited from
  `Definition48Equation535RealCorrelationBoundary`; this is still equation
  (5.35) on the equation-(5.17) carrier, not equation (5.36).
- Added a strict physical retained quotient for equation (5.17), including
  its separate literal regular and exact-error branches. Each strict pair
  class is canonically equivalent to its retained quotient class together
  with the honest fiber of the pair-to-retained projection. Pointwise
  summability transports across these equivalences and yields exact
  regular/error iterated-`tsum` reindexings. No raw retained representative is
  recovered, no independent discarded quotient is introduced, and neither
  projection fiber is collapsed to a retained-only operator term.
- Descended the physical retained label set, root label set, and particle
  count to the strict retained quotient. In an ambient sector `s + n`, the
  retained nonroot labels form a canonical subset of `Fin n`; mapping it back
  gives exactly `p(M) \ [1,s]`, its cardinality is `|M|_p - s`, and it belongs
  to the corresponding `powersetCard` family. This does not establish an
  equivalence with normalized molecule orbits or any operator-term
  invariance.
- Proved the exact cardinality of the equation-(5.37) subset family and its
  factorial normalization. The finite subset sum collapses to the binomial
  coefficient only under the explicit premise
  `Definition537SubsetTermConstant`; physical term constancy and permutation
  invariance for the actual operator or integral remain unproved.
- Proved the fixed-complement L1 identity required by equation (5.38). The
  full extended-flow fiber is equivalent to the selected partial-flow fiber,
  the full operator agrees with the ambient Definition-5.1 operator, and
  Proposition 4.5(4) preserves the integral of each explicitly integrable
  fixed slice. The final theorem specializes this result to the exact
  equation-(5.17) complement flow `[N] \ p(M)` under explicit full-fiber
  summability and current-layer compatibility.
- Applied genuine Bochner Fubini to the exact selected/complementary product
  measure. Under explicit integrability of the complete input density, the
  complete flowed density, and every selected-coordinate slice, the
  equation-(5.17) complement flow now preserves the integral over the entire
  one-based `N`-particle configuration carrier. This removes the finite
  product-coordinate Fubini gap, but it is not yet applied inside the strict
  retained projection fibers and performs no integral/`tsum` interchange.
- Verified this milestone with an 8,908-job `lake build Boltzmann`. The
  generated umbrella covers 252 modules, the trust scan covers 253 Lean
  files, and the layer audit covers 455 internal edges. The blueprint check
  covers 3,451 declarations and the axiom audit covers 1,301 declarations,
  using only `Classical.choice`, `Quot.sound`, and `propext`. The umbrella also
  compiles with `--trust=0`.
- Proposition 5.12 remains open. In particular, there is still no concrete
  equation-(5.17) provenance for the actual `O1` orbit, identification of its
  physical terms with the full-flow equation-(5.35) summands, strict
  retained-fiber operator collapse, physical subset-term constancy or
  permutation invariance, complete subset/grand-canonical reindexing, outer
  integral-series interchange, full equations-(5.36)--(5.39) assembly, or
  unconditional `Proposition512` theorem.

Next frontier: connect the full-flow equation-(5.35) series to the strict
equation-(5.17) sigma reindexing, use the complete-carrier complement-flow
identity inside each actual projection fiber, prove the physical subset
invariance and every remaining norm-majorant/integral-series interchange,
and thereby construct
`Definition512Equation539IntegratedBoundary` rather than assuming it.

## 2026-08-07 - Physical tail fibers and retained-coordinate integration

- Instantiated the generic Bochner integral--`tsum` boundary on the genuine
  strict regular and exact-error discarded-complement fibers.  The selected
  variables are exactly `[N] \ p(M)`, the retained configuration is frozen,
  and the error branch remains signed.  Countability, term integrability,
  summability of integrated norms, and the pointwise fiber-series-to-flow
  identity remain explicit premises.  The resulting theorems prove the
  fixed-retained integral--series interchange and complement-flow L1 collapse;
  they do not assert the outer retained, subset, or grand-canonical sums.
- Refined each Definition-5.11 retained fiber into the exact admissible tail
  subset and its honest residual physical-label placement fiber.  After an
  anchor is supplied, the root-fixing non-root permutation family maps
  surjectively onto that residual fiber.  The fiber is identified with the
  quotient by the concrete map kernel, giving an unconditional upper bound by
  `(|M|_p - s)!`.  Exact factorial cardinality requires the explicit
  `Faithful` hypothesis, and factorial collapse of a residual `tsum` requires
  the separate `TermConstant` hypothesis.  This preserves Remark 5.13's fact
  that the raw signed term is not generally constant on a Definition-5.11
  class.
- Constructed the complete fixed-`n` physical pair index
  `pair -> Definition-5.11 class -> tail subset -> residual placement ->
  discarded-complement fiber` for both regular and exact-error branches.  The
  corresponding four-level `tsum` reindexing is exact and summability-aware.
  A separate equivalence turns the admissible ambient tail index into the
  lower-bounded and shifted indices used in equation (5.38), with no hidden
  zero convention below `|M|_p - s`.
- Constructed the representative-dependent physical retained-coordinate
  chart.  The double complement of `[N] \ p(M)` is reindexed by the molecule's
  literal physical line labels and then split into exact root and non-root
  line configurations.  The chart and its inverse have pointwise label
  formulas and preserve the exact finite product phase measure.  Integrability
  and Bochner integration transport through the chart, and an explicit Fubini
  theorem exposes the fixed-root non-root integral.  No dependent quotient
  descent or representative choice is asserted.
- Added the complete equation-(5.25) source summand.  It distinguishes the
  created core `(-1)^|F| (S_{M_F} o 1_{M_F}^{Lambda,Gamma})` from the full
  source operator, which composes that core with the concrete Definition-5.3
  `AL(F)` noninteraction multiplier in the printed order.  The sign follows
  from the creation trace, and structural flow, indicator, and multiplier
  naturality imply descent to the extensional source quotient.  Compatibility
  of the full source quotient with the created-target quotient still requires
  reconstructing and naturalizing the source-dependent `AL(F)` data from the
  created target; only the core compatibility is currently unconditional
  relative to the supplied realizations.
- Verified this snapshot with an 8,921-job `lake build Boltzmann`.  The trust
  scan covers 266 Lean files; the layer audit covers 265 modules and 483
  internal edges; the blueprint check covers 3,682 declarations; and the
  axiom audit covers 1,532 declarations, using only `Classical.choice`,
  `Quot.sound`, and `propext`.  The umbrella compiles with `--trust=0`, and all
  checked project documentation remains English-only.
- Proposition 5.12 remains open.  The principal gaps are construction of the
  concrete physical pair-term-to-complement-flow identities and their analytic
  witnesses, covariance of the integrated term across physical tail-label
  placements, reconstruction of the complete equation-(5.25) `AL(F)` data on
  created classes, the outer subset and grand-canonical integral--series
  interchanges, and assembly of the actual equation-(5.39) boundary.

## 2026-08-07 - Normalized retained coordinates and factorwise covariance carriers

- Added the normalized retained physical chart used between equations (5.38)
  and (5.39).  It sends root and nonroot retained molecule labels to the
  consecutive physical intervals `[1,s]` and `[s+1,|M|_p]`, preserves the
  exact finite product phase measure, and transports Bochner integrability and
  integration.  The representative-level post-L1 theorem identifies the
  normalized nonroot integral with the root-scaled associated integral after
  the explicit epsilon-prefactor cancellation.  It starts after the required
  complement-flow and residual/subset collapses and does not claim them.
- Formalized the Penrose post-L1 algebra separately from the physical carrier.
  In particular, equation (5.38) retains `(S o 1)^Pen_M` in every coupled
  retained/residual summand.  A proposed marginal-only aggregate was rejected
  because a later scalar premise would have hidden insertion of this operator;
  the corrected physical bridge instead sums concrete Penrose-marginal terms
  carrying explicit representatives, strict-class equalities, normalized
  charts, and retained configurations.  Its original `1/n!` coefficient,
  tail-subset sum, residual `tsum`, and exact lower-bound shift remain visible.
  The remaining cross-placement covariance and factorial collapse are exposed
  by a termwise premise, and no Penrose operator is commuted with an infinite
  series.
- Pulled the direct upper Definition-5.11 error term to the residual-placement
  fibers.  Its permutation-family sum has the exact factorial coefficient
  without a faithfulness assumption.  Equality with the actual residual-fiber
  `tsum` still requires the explicit `Faithful` premise, and nonnegativity
  keeps the paper's `0 < epsilon` hypothesis.  These statements do not identify
  the direct upper term with the signed exact-error term or the actual
  recurrence error.
- Constructed the generic fixed-cardinality tail normalization permutation.
  It fixes all root labels, maps the physical tail subset to
  `[s+1,|M|_p]`, maps the full retained label set to `[1,|M|_p]`, and extends
  to a measurable, volume-preserving equivalence of the ambient configuration
  space.  Integrability and integral invariance follow in the exact pullback
  direction.  Penrose-molecule and density covariance remain separate
  obligations.
- Decomposed equation-(5.25) `AL(F)` naturality into preservation of allowed
  overlaps and equality of the individual Definition-5.3 noninteraction
  factors.  These local laws prove literal equality of the mapped allowed set,
  reconstruct its finite product via `Finset.prod_map`, and yield naturality of
  the complete source operator when combined with created-core naturality.
  The local geometric laws remain explicit premises; no source/created
  bijection or operator-series identity is inferred from them.
- Completed the conditional fixed-class regular bridge into equation (5.39).
  The actual coupled shifted aggregate is first identified with the target
  Penrose operator applied to an explicit post-collapse input, and that input
  is separately identified pointwise with the signed tail summand.  The
  canonical fixed-`k` Penrose pullback equality is derived.  Whole-series
  results require a separate explicit Penrose--`tsum` compatibility premise.
  Term integrability and a summable integrated-norm majorant then give genuine
  nonroot integrability, integral--series interchange, and the root-scaled
  signed equation-(5.32) term.  No outer class sum, error branch, or global
  equation-(5.39) boundary is claimed.
- Verified this checkpoint with an 8,933-job `lake build Boltzmann`.  The trust
  scan covers 278 Lean files; the layer audit covers 277 modules and 509
  internal edges; the blueprint check covers 3,901 declarations; and the axiom
  audit covers 1,751 declarations, using only `Classical.choice`, `Quot.sound`,
  and `propext`.  The umbrella compiles with `--trust=0`, `git diff --check`
  passes, and all checked project documentation remains English-only.
- Proposition 5.12 remains open.  The immediate gaps are the concrete coupled
  covariance of the Penrose-marginal term under root-fixed tail normalization,
  the induced retained/discarded configuration-subcarrier transport, the
  actual residual and subset collapses, and the outer Definition-5.11 class,
  actual-error orbit, grand-canonical, and integral--series assembly of
  `Definition512Equation539IntegratedBoundary`.

## 2026-08-07 - Conditional physical factorial collapse and signed-error bridge

- Restricted the quotient-derived root-fixed normalization permutation to the
  retained and discarded physical label carriers.  The induced selected and
  complementary configuration equivalences have explicit forward and inverse
  evaluation formulas, preserve finite-product phase volume, and commute with
  full-configuration splitting and merging.  This closes the configuration-
  subcarrier transport gap, but proves no density, flow, molecule, or Penrose
  covariance.
- Proved the exact finite factorial collapse for the concrete coupled regular
  and signed exact-error placement values.  At `q = |M|_p-s` and `n = q+k`,
  explicit anchors, `Faithful`, placement constancy, anchor-value
  identification, and subset constancy reduce the residual `tsum`, powerset
  sum, and ambient `1/n!` coefficient to precisely `1/k!`.  The result is
  conditional: none of those physical covariance or rigidity inhabitants is
  manufactured, and raw Penrose terms are not asserted to be generally
  constant.
- Added the paper-faithful orbit-average factorial collapse for both regular
  and signed exact-error branches.  It assumes no individual placement-term
  constancy: `Faithful` identifies each honest residual `tsum` with its full
  permutation numerator, and an explicit covariance premise identifies those
  numerators across tail subsets.  The result is exactly
  `(1/k!) * ((1/(|M|_p-s)!) * orbitNumerator)`, retaining the Remark-5.13 and
  equation-(5.34) average required in equations (5.38)--(5.39).  The stronger
  term-constant theorem is only an optional sufficient special case.
- Expressed the actual equation-(5.38) marginal split directly in normalized
  discarded and retained coordinates.  Both factor equivalences run from the
  source split to normalized coordinates, preserve finite-product phase
  volume, transport integrability and integrals, and satisfy the exact inverse
  full-configuration merge formula.  These are coordinate identities only;
  no density, flow, molecule, or Penrose covariance is inferred.
- Refined the missing physical orbit covariance into explicit termwise data.
  For every tail subset, an anchored permutation carrier is transported to the
  chosen normalized Definition-5.11 representative, and covariance is stated
  along the exact permutation-to-residual-fiber map.  Finite reindexing then
  constructs the orbit-factorial collapse data and the retained permutation
  average.  The transports, `Faithful`, and covariance remain hypotheses.
- Defined the canonical regular and signed exact-error post-L1 terms directly
  on the dependent Remark-5.13 orbit index.  Each carries exactly one
  `1/(|M|_p-s)!` factor and is proved equal to the corresponding physical
  equation-(5.32) orbit term.  Summability transfers pointwise, and equation
  (5.34) gives the complete outer Definition-5.11 class sum.  The signed-error
  endpoint is neither the upper error nor the actual equation-(5.17) error.
- Added a physical-orbit equation-(5.39) assembly boundary with genuine
  summability fields for both the regular post-L1 orbit and the supplied actual
  equation-(5.17) `O1` orbit.  Its global equality remains an explicit missing
  field.  Pointwise orbit identification converts it to the existing
  `Definition512Equation539IntegratedBoundary` and rewrites the regular orbit
  as the outer Definition-5.11 class sum without changing the actual error.
- Added the fixed-class signed exact-error equation-(5.39) integration bridge.
  It keeps operator placement, signed-tail input identification, Penrose--
  `tsum` compatibility, term integrability, and the integrated-norm majorant
  separate.  Its normalized representative theorem, together with the regular
  analogue, ends at one literal physical raw equation-(5.32) term.  The signed
  exact-error branch is not the direct unsigned upper error or the actual
  recurrence error.
- Verified this checkpoint with an 8,944-job `lake build Boltzmann`.  The trust
  scan covers 289 Lean files; the layer audit covers 288 modules and 529
  internal edges; the blueprint check covers 4,104 declarations; and the axiom
  audit covers 1,954 declarations, using only `Classical.choice`, `Quot.sound`,
  and `propext`.  The umbrella compiles with `--trust=0`, `git diff --check`
  passes, and all checked project documentation remains English-only.
- Proposition 5.12 remains open.  The immediate obligations are to construct
  the concrete full-orbit covariance and placement-faithfulness inhabitants,
  link each collapsed physical tail to the normalized post-L1 orbit, and link
  the supplied actual equation-(5.17) error orbit to its concrete provenance,
  thereby constructing the global grand-canonical and integral--series
  equality field of `Definition512Equation539PhysicalOrbitAssemblyBoundary`.

## 2026-08-07 - Concrete source equation (5.37) and shifted equation (5.38)

- Reindexed the genuine equation-(5.17) physical source at every fixed ambient
  tail number through the strict regular and actual-error quotient fibers,
  then interchanged each complete fiber series with the full-tail integral
  under explicit term-integrability and integrated-norm summability data.
  The resulting regular and actual-error terms are grouped first by
  Definition-5.11 class and then by an honest admissible tail subset.
- Proved the conditional equation-(5.37) normalization for those concrete
  integrated source aggregates.  The root range gives
  `q = |M|_p-s <= n`; unsupported classes have empty carriers; the admissible
  subset count is exactly `choose n q`; and aggregate subset covariance yields
  the coefficient `(1/q!) * (1/(n-q)!)`.  No individual placement constancy is
  assumed or inferred.
- Specialized the strict physical regular quotient-fiber factorization to the
  concrete source family at `N = s+n`.  A supplied local finite equation-(5.6)
  factorization collapses the genuine discarded-complement series to the
  retained Penrose-block composition.  The global fixed-`n` `L1` boundary
  proves the local integral--series interchange and summability of the
  remaining placement integrals.  The Penrose block and its exact local
  factorization data remain explicit boundary inputs.
- Switched the complete integrated source from ambient-first to class-first
  order.  For every class the unsupported prefix is proved zero, the supported
  subtype is reindexed by `n = q+k`, and the coefficient becomes exactly
  `(1/q!) * (1/k!)`.  Product-norm summability supplies both Fubini directions,
  every fixed-class shifted series, and the regular/actual-error branch
  addition.  The current-layer equality retains exactly one exterior factor
  `epsilon^(s(d-1))`.
- Independently audited both new endpoint modules against the printed formulas
  and their dependency boundaries.  The integrated umbrella builds in 8,974
  jobs; the trust scan covers 319 Lean files; the layer audit covers 318
  modules and 591 internal edges; the blueprint check covers 4,555
  declarations; and the axiom audit covers 2,405 declarations, using only
  `Classical.choice`, `Quot.sound`, and `propext`.
- Proposition 5.12 remains open.  The next obligations are to construct the
  concrete source factorization and aggregate covariance inhabitants, identify
  the factorized placement integrals with the normalized retained marginal and
  orbit carriers, connect the actual equation-(5.17) error source to its post-
  `L1` orbit, and then discharge the equation-(5.32), epsilon-rescaling, and
  global equation-(5.39) assembly boundaries.

## 2026-08-07 - Concrete regular source to the equation-(5.39) orbit

- Connected every fixed-class shifted regular source term to an integral over
  exactly the `q = |M|_p-s` retained nonroot configurations.  The source-side
  coefficient remains `(1/q!) * (1/k!)`, and the full `q+k` tail integral is
  reduced to the retained integral of the existing collapsed coupled term.
  The strict source factorization is proved by the preceding equation-(5.37)
  boundary; identification of each factorized placement integral with the
  coupled retained marginal remains an explicit physical boundary field.
- Kept the hard geometric content visible.  The boundary supplies normalized
  retained and discarded configurations, a root-fixed normalization action,
  `Faithful` residual-fiber parametrizations, orbit covariance, and the exact
  placement-to-coupled integral equality.  No placement constancy is assumed,
  and no covariance inhabitant is fabricated in the adapter theorem.
- Composed the fixed-`k` source bridge with the established classwise post-`L1`
  endpoint.  For one regular Definition-5.11 class, the complete shifted
  source series is exactly the finite nonroot-permutation fiber of the physical
  equation-(5.39) orbit.  The proof uses only termwise `tsum_congr`; all
  integral--series interchanges remain in the explicit post-`L1` boundary.
  The orbit retains exactly one `1/(|M|_p-s)!` factor and one root epsilon
  factor.
- Summed the fixed-class identities over all regular Definition-5.11 classes.
  Genuine class-first source summability distributes the exterior root epsilon,
  finite permutation sums are converted through `tsum_fintype`, and an explicit
  summability hypothesis justifies the dependent sigma flattening.  The result
  is the complete regular part of equation (5.39), not the actual-error part or
  Proposition 5.12.
- Independent semantic audits passed for both the fixed-class and global
  adapters.  The integrated umbrella builds in 8,977 jobs; the trust scan
  covers 322 Lean files; the layer audit covers 321 modules and 597 internal
  edges; the blueprint check covers 4,574 declarations; and the axiom audit
  covers 2,424 declarations, using only `Classical.choice`, `Quot.sound`, and
  `propext`.
- Proposition 5.12 remains open.  The immediate obligation is the analogous
  concrete provenance bridge from the actual equation-(5.17) error source to
  its post-`L1` orbit, followed by the common equation-(5.32) rescaling and
  final equation-(5.39) integrated assembly.

## 2026-08-07 - Actual-error provenance and concrete equation (5.39)

- Proved that every honest strict physical actual-error placement witnesses
  representative-independent no-link support of its Definition-5.11 error
  class.  Hence an unsupported class has an empty placement fiber and its
  concrete shifted equation-(5.17) source term is zero.  This does not assert
  that an independently supplied linked-molecule operator vanishes.
- Isolated the exact remaining supported placement boundary for the genuine
  retained `O1` source operator.  An anchor, `Faithful` residual-fiber
  presentation, explicit permutation transport, and one placementwise
  full-tail/iterated-tail-marginal integral equality identify the complete
  source placement series with the nonconstant Remark-5.13 orbit.  The
  boundary contains the unresolved physical covariance, normalized coordinate
  transport, measure preservation, and Fubini argument; none is inferred from
  the signed exact-error or upper-error constructions.
- Proved the fixed-`k` actual source formula with exactly `1/q! * 1/k!`, where
  `q = |M|_p-s`.  The `1/q!` remains outside each orbit integral and the
  existing actual factorial tail term contains the unique `1/k!`.  No epsilon
  factor is introduced at this stage.
- Summed over `k` for every supported error class using the genuine post-`L1`
  integral-series boundary derived from the strict physical Tonelli assembly.
  The associated-integral epsilon ledger supplies exactly one
  `epsilon^(s(d-1))`.  Unsupported classes are zero on both sides by their
  separate source-fiber and post-`L1` support theorems.  The result is the
  complete finite physical actual-error orbit fiber, not a signed Penrose or
  unsigned upper-error identity.
- Flattened the class/permutation carrier under explicit full-orbit
  summability, then combined this global actual-error endpoint with the global
  regular endpoint.  The concrete current-layer source now constructs
  `Definition512Equation539PhysicalOrbitAssemblyBoundary` and its integrated
  equation-(5.39) boundary; the formerly supplied global equality is a proved
  consequence of the two source provenance bridges.
- An independent paper audit confirmed that equation (5.33) keeps equality
  only as the regular contribution plus the actual equation-(5.17) `O1`
  remainder, while the unsigned error class enters solely through the separate
  domination inequality.  The implemented carriers, factorials, and epsilon
  powers match that distinction.
- Fed the constructed integrated equation-(5.39) boundary into the existing
  conditional equation-(5.33) theorem.  The resulting concrete-source theorem
  derives both printed statements: the exact regular Definition-5.11 class
  sum plus the source-derived actual remainder, and the absolute bound for
  that same remainder by the unsigned Definition-5.11 error-class sum.  Its
  final equation-(5.15), chart, covariance, integrability, naturality, and
  upper-orbit summability inputs remain explicit proof fields.
- The integrated umbrella builds in 8,982 jobs; the trust scan covers 327 Lean
  files; the layer audit covers 326 modules and 607 internal edges; the
  blueprint check covers 4,610 declarations; and the axiom audit covers 2,460
  declarations, using only `Classical.choice`, `Quot.sound`, and `propext`.
- Proposition 5.12 remains open.  The next step is to feed the newly
  proved concrete equation-(5.33) endpoint into the paper's complete
  Proposition-5.12 quantification and to construct, or retain explicitly at
  that endpoint, every remaining equation-(5.15), chart, density-covariance,
  realization, integrability, naturality, and upper-summability inhabitant.

## 2026-08-07 - Paper-facing Proposition 5.12 and upper summability

- Rechecked the complete statement and proof of Proposition 5.12 on paper
  pages 48--49.  The final source-facing endpoint records the ambient range
  `2 <= d`, the positive root range `1 <= s`, the positive paper layer
  `ell = i + 1`, and both lines of equation (5.33) for every
  `PaperConfiguration d s`.  Proposition 5.12 itself imposes no additional
  `s <= A_ell` hypothesis; that range belongs to its later use in the
  Proposition-3.25 induction.
- Defined `definition512PhysicalActualError` once as the complete flattened
  orbit of the genuine equation-(5.17) retained `O1` source.  The recurrence
  equality and the absolute upper estimate use this identical value.  Public
  `Summable` and `HasSum` theorems certify that the definition does not rely
  on the fallback value of a nonsummable `tsum`.
- Added `Definition512PhysicalConcreteRecurrenceBoundary`, uniform over every
  root configuration.  Its only configuration-dependent inputs are the
  concrete equations-(5.35)--(5.39) source assembly and upper-orbit
  summability.  Equation (5.15), finite-coordinate density covariance,
  chart-conjugated regular integrability, upper integrability, and upper
  naturality remain explicit family-level fields.  The final theorem
  `proposition512_physicalRecurrence` specializes that boundary at each root
  configuration and invokes the audited pointwise equation-(5.33) theorem.
- Proved that every factorial-weighted unsigned Remark-5.13 orbit term is
  nonnegative and that each finite permutation-fiber `tsum` is exactly the
  direct Definition-5.11 upper class value.  The real nonnegative sigma-series
  criterion then proves an equivalence between summability of the flattened
  upper orbit and summability of the direct upper class series printed in
  equation (5.33), without assuming finiteness of the outer quotient.
  `Definition512PhysicalConcreteRecurrenceBoundary.of_upperClassSummable`
  uses this equivalence to eliminate the orbit-specific summability input.
- Independent semantic audits passed for the concrete equation-(5.33)
  endpoint and the uniform Proposition-5.12 wrapper.  The integrated umbrella
  builds in 8,984 jobs; the trust scan covers 329 Lean files; the layer audit
  covers 328 modules and 610 internal edges; the blueprint check covers 4,631
  declarations; and the axiom audit covers 2,481 declarations, using only
  `Classical.choice`, `Quot.sound`, and `propext`.  The umbrella compiles with
  `--trust=0`; English-documentation, documentation-link, and whitespace
  checks pass.
- Proposition 5.12 is now stated and assembled exactly, but remains
  conditional.  The next constructive frontier is carrier-exact equation
  (5.15), followed by preceding truncated-density permutation covariance,
  the chart-conjugated regular and unsigned upper equation-(5.32)
  integrability families, upper-realization naturality, direct upper-class
  analytic summability, and the remaining concrete source-assembly
  inhabitants.  No raw-index physical-chart criterion is needed by the
  migrated regular recurrence path.

## 2026-08-07 - Equation-(5.29) naturality, chart transport, and density covariance

- Placed the literal equation-(5.29) operator on the exact normalized carrier
  of every one-layer molecule.  Its definition has exactly four printed
  ingredients: the O-atom parity sign, associated transport, the certified
  equation-(5.10) truncated-indicator multiplier, and the complete
  `AL'(F)` noninteraction multiplier, in the paper's composition order.
  O-atom sign covariance is proved from the molecule-data isomorphism rather
  than assumed.
- Isolated the three genuine component covariance fields for equation (5.15):
  associated transport, the equation-(5.10) multiplier, and the complete
  `AL'(F)` multiplier.  Conjugation algebra proves equation (5.15) for the
  assembled artificial Penrose family from exactly those fields.  The
  existing fixed-ambient retained boundary does not instantiate this
  carrier-indexed presentation; construction of the three concrete families
  and their covariance proofs remains an explicit, non-inhabited boundary.
- Constructed the finite-coordinate and configuration equivalences induced by
  arbitrary normalized line charts.  Root/nonroot configuration assembly is
  natural for this chart-induced transport without a compatibility premise.
  Equality with the separate internal molecule-data transport is proved to be
  exactly the existing chart-compatibility condition.  On normalized physical
  representatives the chart-induced finite map is the value-preserving
  `finCongr` cast.
- Conjugated carrier-exact Penrose operators into arbitrary selected charts
  and proved equation (5.15) through the unconditional chart commuting square.
  The equations-(5.38)--(5.39) regular source spine and the Proposition-5.12
  consumer now use this charted family, so their former raw-index
  compatible-chart input has been removed.
- Reduced covariance of the preceding equation-(5.32) density to permutation
  invariance of every preceding truncated sector.  The root permutation is
  extended by the identity on the integrated tail, giving pointwise-equal
  equation-(4.17) integrands.  At the first positive paper layer this premise
  is discharged unconditionally from the equation-(1.7) initial density.
  General layers remain conditional because the selected truncated dynamics
  currently contain no permutation-equivariance law.
- Added recurrence-boundary constructors that fix the Penrose family to the
  equation-(5.29) presentation, derive equation (5.15) from component
  naturality, and derive upper-orbit summability from direct upper-class
  summability.  The first-layer constructor also derives density covariance.
  Source assembly, the concrete equation-(5.29) presentation and component
  naturality, both integrability families, upper realization naturality, and
  direct upper-class analytic summability remain explicit inputs; neither
  constructor is an unconditional inhabitant of the Proposition-5.12
  boundary.  Regular integrability is now stated directly for the
  chart-conjugated physical equation-(5.32) term.
- An independent semantic audit found no defects in the six exact source
  hashes.  It separately checked the equation-(5.29) composition order,
  target-to-source conjugation directions, non-circularity of equation (5.15),
  the root/tail permutation extension, both chart equivalences and their
  commuting square, and field-for-field construction of the recurrence
  boundary.  The audit reconfirmed all non-inhabited boundaries listed above.
- At the six-module integration point, all six modules built strictly and the
  generated umbrella compiled with `--trust=0`.  Their 49 public declarations
  are registered in both audit indices.  The blueprint check covers 4,680
  declarations and the axiom
  audit covers 2,530 declarations, using only `Classical.choice`, `Quot.sound`,
  and `propext`.  The deterministic umbrella currently has 337 imports after
  three concurrent follow-on modules, while the trust scan covers 338 Lean
  files and the layer audit covers 337 modules and 627 internal edges.

## 2026-08-07 - Flow naturality, dynamics symmetry, and charted equation (5.32)

- Replaced operator-level covariance of the associated equation-(5.29)
  transport by an exact fiber reindexing theorem.  A conjugacy of the two
  prescribed point maps produces an equivalence of their Definition-3.22
  preimage fibers and therefore covariance of the actual summable linear
  fiber-sum operators.
- Factored both scalar multipliers in equation (5.29) into finite indexed
  families.  Factorwise naturality reindexes each finite product, while
  prescribed-flow conjugacy supplies transport naturality.  These three
  component results construct equation (5.15) for the literal artificial
  Penrose operator without assuming the assembled operator identity.
  Concrete carrier-indexed associated flows, equation-(5.10) factors,
  `AL'(F)` factors, and the required locality and factorwise-natural
  inhabitants remain open.
- Formalized the precise selected-dynamics premise needed for general-layer
  density covariance: every truncated point map must commute with every
  particle permutation at the fixed layer time.  Relabeling then identifies
  modified-flow fibers, the nonnegative Definition-3.4 operator preserves
  symmetric densities, and induction through the ordered equation-(4.14)
  product proves preceding-density covariance at every layer.  The new
  Proposition-5.12 constructor derives its density field from this explicit
  dynamics premise; it does not assert equivariance for an arbitrary selected
  realization.
- Strengthened both density endpoints to finite-coordinate equivalence
  covariance.  At the first positive layer it follows directly from the
  equation-(1.7) initial density; at every layer it follows from the explicit
  selected-flow permutation-equivariance boundary.  The charted regular term
  consumes this finite-coordinate covariance directly, while the unsigned
  upper branch derives its molecule-data-isomorphism covariance from the same
  certificate.
- Added the combined factorized recurrence constructor.  It composes the
  prescribed-flow and factorwise equation-(5.29) naturality proof with the
  selected-dynamics symmetry proof, so both equation (5.15) and the
  preceding-density covariance field are derived rather than supplied as
  assembled hypotheses.  The concrete factor families, source assembly,
  charted regular integrability, upper integrability, and upper-series inputs
  remain explicit.
- Defined the complete signed equation-(5.32) term using the Penrose operator
  conjugated into the same normalized chart as the density and root/nonroot
  assembly.  Finite-coordinate density symmetry and carrier-exact equation
  (5.15) prove pointwise covariance, transport integrability, and invariance
  of the integrated paper-coordinate term for arbitrary normalized charts.
  The preferred physical `j - 1` chart is included and needs no raw-index
  compatibility premise.
- Proved the canonical-chart identity: the chart-induced configuration map is
  exactly `Equiv.refl`, the chart-conjugated Penrose operator is the original
  operator, and the charted integrability predicate and signed term reduce to
  their existing canonical forms.  This supplies the representation baseline
  used by the physical equation-(5.39) migration without asserting that an
  arbitrary physical chart equals the canonical chart.
- Descended the chart-correct physical equation-(5.32) term to regular
  Definition-5.11 classes.  The exact-representative function is the literal
  physical `j |-> j - 1` charted term on the normalized branch and zero on the
  non-normalized branch.  Carrier-exact equation (5.15), finite-coordinate
  density symmetry, and normalization invariance prove physical invariance,
  so the Remark-5.13 subtype average gives the printed non-root permutation
  sum divided by the non-root factorial.  Under explicit dependent-orbit
  summability, its outer class sum is flattened to the equation-(5.34) orbit
  sum without any raw-index chart-compatibility premise.
- Isolated the post-`L1` algebra used in equation (5.39) for an arbitrary
  fixed-carrier linear operator.  Linearity gives the pointwise root-rescaling
  identity, positivity of epsilon transfers non-root integrability from the
  preceding equation-(5.32) input, and integration gives the corresponding
  associated-factor identity.  A chart-conjugated Penrose operator can use
  this result directly; no covariance or chart-compatibility hypothesis is
  introduced by this generic layer.
- Migrated the regular equations-(5.38)--(5.39) source spine in place.  Every
  regular post-`L1` orbit summand now applies the Penrose operator conjugated
  into its normalized physical chart and is identified pointwise with the
  charted equation-(5.32) orbit term.  Equation (5.34), the integrated
  equation-(5.39) boundary, the concrete equation-(5.33) endpoint, and the
  uniform Proposition-5.12 boundary all consume this charted term.  No
  raw-index chart-compatibility field remains.  The residual is still exactly
  the same source-derived equation-(5.17) `O1` orbit in both the equality and
  its unsigned upper bound; it was not replaced by the signed Penrose-error
  auxiliary.
- Concrete carrier-indexed associated flows, equation-(5.10) and `AL'(F)`
  factor/locality inhabitants, selected-flow equivariance, both integrability
  families, upper naturality and analytic summability, and the remaining
  source-assembly inputs remain open.  The migration removes a coordinate
  mismatch but does not assert any of these mathematical inhabitants.
- The seven follow-on modules add 74 public declarations, including every
  structure projection, to both audit registries.  The deterministic umbrella
  has 342 imports, the blueprint registry has 4,754 declarations, and the
  axiom registry has 2,604 declarations.  All four modules in the final
  integration slice and the umbrella compile with `--trust=0` and warnings as
  errors; `lake build Boltzmann` completes in 8,998 jobs.  The trust scan
  covers 343 Lean files, the layer audit covers 342 modules and 639 internal
  edges, and declaration, axiom, English-documentation, documentation-link,
  generated-import, and whitespace checks pass.  The axiom audit uses only
  `Classical.choice`, `Quot.sound`, and `propext`.

## 2026-08-08 - Independent audit and integration of the retained-carrier slice

- Completed the previously interrupted independent statement audit of the
  three pending modules and the Proposition-5.12 endpoint against the
  printed paper (pp. 41-50), with adversarial verification of every
  reported finding.  Every scoped structural claim was confirmed: the
  retained-carrier equation-(5.10) family has the literal deleted-cluster,
  joined-pair, and overlap-order index with proved locality, product, and
  chart-restriction theorems; charted equation-(5.32) covariance is derived
  from carrier-exact equation (5.15) and finite-coordinate density symmetry
  with a proved canonical-chart degeneration; the Remark-5.13 quotient
  descent carries the printed non-root factorial; and the endpoint keeps
  `2 <= d`, `1 <= s`, layer `ell = i + 1`, the same actual equation-(5.17)
  error in both displayed conclusions, and a genuine `HasSum` certificate.
  The universal root-configuration quantifier matches the printed
  proposition, which states equation (5.33) with a free root configuration.
- The audit confirmed three minor defects, now addressed.  First, the
  equation-(5.29) retained boundary described its `AL'(F)` noninteraction
  factors as exact source-facing semantics although a Definition-5.3
  interaction context constrains its composed trajectory only on the
  current layer window, so the free pre-window segment can change the
  governing gate; both module headers now disclose that the factors are
  exact only relative to the boundary's context choice, and the
  context-robustness law remains an open boundary.  Second, the integrated
  equation-(5.39) linear-operator identity carried an unused integrability
  premise whose docstring presented it as load-bearing; the premise and its
  dead derivation are removed, the identity is stated unconditionally, and
  the one consumer was updated.  Third, the superseded raw-index
  chart-compatibility family and its legacy consumers still compile beside
  the charted path; they are unreferenced by the active endpoint chain and
  are scheduled for removal so that exactly one Lean realization of the
  physical equation-(5.32) class term remains.
- Re-verified the still-open items inherited from the earlier repository
  audit: the Definition-5.3(3b) free pre-window prefix, the everywhere
  rather than almost-everywhere equation-(4.9) comparison, the pointwise
  Lemma-5.6 full-to-component premise, and the abstract
  component-realization predicate.  All remain explicit named boundaries.
- Integrated `ExactPenroseEquation529RetainedCarrierFactors` after its
  audit.  The deterministic umbrella has 343 imports, the blueprint
  registry has 4,776 declarations, and the axiom registry has 2,626
  declarations, including every structure projection of the new module.
  `lake build Boltzmann` completes in 8,999 jobs.  The trust scan covers
  344 Lean files, the layer audit covers 343 modules and 643 internal
  edges, and declaration, axiom, English-documentation, documentation-link,
  generated-import, and whitespace checks pass.  The axiom audit uses only
  `Classical.choice`, `Quot.sound`, and `propext`.

## 2026-08-08 - Removal of the raw-index chart-compatibility path

- Deleted the superseded raw-index physical chart-compatibility family and
  every consumer, so exactly one Lean realization of the physical
  equation-(5.32) class term remains: the chart-conjugated path.  Removed
  modules: the chart-family criterion, the Definition-5.11 tail-residual
  equation-(5.32) consumer, the non-charted physical equation-(5.34)
  descent, the compatible-covariance lemmas, and the classwise domination
  file for the signed surrogate.  The physical raw-term module keeps the
  integrable families, raw terms, and normalization lemmas consumed by the
  active raw-term bridges; its compat definitions, compat-conditional
  invariance theorems, and non-charted class terms are removed.  The signed
  exact-error post-`L1` orbit sub-path was excised from the orbit endpoint
  module; the regular charted endpoint and the actual-error path are
  untouched.
- No surviving module referenced any removed declaration, verified by a
  repo-wide search over all removed names before deletion; the
  Proposition-5.12 endpoint chain was already compatibility-free, so no
  mathematical content of the active conditional theorem changed.  Sixty-three
  entries were removed from each audit registry, and the paper-to-Lean map
  rows now point only at the charted realization.
- The deterministic umbrella has 338 imports, the blueprint registry has
  4,713 declarations, and the axiom registry has 2,563 declarations.
  `lake build Boltzmann` completes in 8,994 jobs.  The trust scan covers
  339 Lean files, the layer audit covers 338 modules and 632 internal
  edges, and declaration, axiom, English-documentation, documentation-link,
  generated-import, and whitespace checks pass.  The axiom audit uses only
  `Classical.choice`, `Quot.sound`, and `propext`.

## 2026-08-08 - Uniform certified equation-(5.10) factor family

- Lifted the single-molecule certified equation-(5.10) factor slice to a
  factor family over every one-layer molecule, in exactly the shape
  consumed by the factorized equation-(5.15) machinery.  The only input is
  one certified equation-(5.10) carrier boundary per molecule, introduced
  as the explicit uniform boundary type; its per-molecule inhabitants
  (cluster reconstruction, ambient realization, and joined-pair carrier
  data for every molecule) remain the open construction, and the bare
  family asserts no cross-molecule coherence, no factorwise naturality,
  and no equation-(5.15) consequence.
- Proved molecule-pointwise: the three literal finite equation-(5.10)
  carriers, ambient locality of every factor, the product identity with
  the certified truncated indicator, exact recovery of ambient factor and
  multiplier values through each molecule's normalized carrier chart, and
  definitional agreement of the slice at a retained equation-(5.29)
  boundary with the existing retained factor family.
- The deterministic umbrella has 339 imports, the blueprint registry has
  4,727 declarations, and the axiom registry has 2,577 declarations.
  `lake build Boltzmann` completes in 8,995 jobs.

## 2026-08-08 - Factorwise naturality of the uniform equation-(5.10) family

- Assembled the complete factorwise naturality of the uniform certified
  equation-(5.10) factor family from an explicit per-relabeling coherence
  boundary.  The exact deleted-cluster index transport is derived from the
  incidence isomorphism of every order-preserving non-root relabeling via
  the proved deleted-cluster equivalence; the joined-pair transport and the
  three factor-kind covariance laws remain explicit boundary fields, since
  each relates the per-molecule carrier boundaries chosen at two different
  molecules, which the bare uniform boundary family does not constrain.
  Covariance of the complete equation-(5.10) multiplier follows from the
  assembled naturality.  No coherence inhabitant is asserted.
- The deterministic umbrella has 340 imports, the blueprint registry has
  4,735 declarations, and the axiom registry has 2,585 declarations.
  `lake build Boltzmann` completes in 8,996 jobs.

## 2026-08-08 - Cluster-owned post-deletion edge transport

- Proved that cluster ownership of a post-deletion C-skeleton edge
  transports along every raw incidence isomorphism, and assembled the
  equivalence of cluster-owned edges as a dependent-pair transport over the
  existing deleted-cluster and C-skeleton edge equivalences, commuting with
  the cluster-owned edge of a raw edge.  No boundary is introduced.  This
  is the first half of the joined cluster-edge pair transport of the
  uniform equation-(5.10) family; the layer O-atom transport and the
  naturality of the O-atom bottom-branch edge pair remain open.
- The deterministic umbrella has 341 imports, the blueprint registry has
  4,743 declarations, and the axiom registry has 2,593 declarations.
  `lake build Boltzmann` completes in 8,997 jobs.

## 2026-08-08 - Joined cluster-edge pair transport

- Completed the joined-pair half of the uniform equation-(5.10) index
  transport along raw incidence isomorphisms of one-layer molecules: layer
  O-atoms transport through the raw O-atom equivalence, bottom-branch port
  pairs transport by port-membership preservation and the two-port
  exhaustiveness law, the unordered O-atom cluster-edge pair commutes with
  transport independently of the classical branch-port presentation, and
  distinctness plus the joining-atom witness transport.  The resulting
  multiplicity-free joined-pair equivalence removes the `pairEquiv` data
  field of the uniform factor coherence boundary: the derived constructor
  consumes only the three factor-kind covariance laws, which remain the
  open cross-molecule obligations.  Everything else is proved with no
  boundary.
- The deterministic umbrella has 342 imports, the blueprint registry has
  4,754 declarations, and the axiom registry has 2,604 declarations.
  `lake build Boltzmann` completes in 8,998 jobs.

## 2026-08-08 - Almost-everywhere quantifiers for equation (4.9) and Lemma 5.6

- Corrected the statement strength of the equation-(4.9) interface: its O/E
  comparison conjunct is now almost-everywhere equality of the transported
  densities, matching what the paper can supply, since Proposition 4.5(1)
  defines the E-dynamics only up to a Lebesgue null set and the statistical
  hard-sphere evolution provides the original-flow density only as an
  almost-everywhere representative.  The E-semigroup iteration conjunct
  between the concrete total fiber-sum operators is unchanged, and an
  everywhere-to-almost-everywhere constructor is provided.  The interface
  had no consumers, so no downstream statement changed.
- Added the paper-strength almost-everywhere form of the Lemma-5.6
  full-to-component flow factorization next to the pointwise claim, with
  the implication from the pointwise form.  The pointwise claim's
  docstring now discloses that it exceeds the paper's proof and why the
  downstream equation-(5.7) fiber-sum algebra currently consumes it.
- The blueprint registry has 4,757 declarations and the axiom registry has
  2,607 declarations.  `lake build Boltzmann` completes in 8,998 jobs.

## 2026-08-08 - Ambient coherence and derived equation-(5.10) covariance

- Derived all three normalized covariance laws of the uniform
  equation-(5.10) factor family from a strictly weaker chart-free ambient
  coherence boundary whose clauses state the paper's representation
  independence directly: equal ambient particle sets, intertwined line
  labels, equal reconstructed standalone cluster molecules, and equivalent
  joined-pair and certified overlap-order events at every shared ambient
  configuration.  The reconstructed-molecule clause is a plain equality
  because the reconstruction type does not depend on the molecule.
- Proved the underlying chart computation: with equal particle sets and
  intertwined labels the two zero-filled merged configurations produced by
  the normalized carrier charts agree pointwise, so every normalized
  factor value reduces to one common ambient value.  Combined with the
  derived joined-pair transport, the complete factorwise naturality and
  multiplier covariance of the uniform family now follow from ambient
  coherence alone.  The ambient clauses remain the named open boundary; no
  inhabitant is asserted.
- The deterministic umbrella has 343 imports, the blueprint registry has
  4,769 declarations, and the axiom registry has 2,619 declarations.
  `lake build Boltzmann` completes in 8,999 jobs.

## 2026-08-08 - Canonical window history for Definition 5.3(3b)

- Pinned the Definition-5.3(3b) governing evaluation to the paper's
  semantics.  The printed `gamma` is the trajectory of the composed partial
  dynamics up to `t_*`, started at the layer window, so Definition 4.3's
  gate must read the window-only history on the dynamics' own clock.  The
  interaction context no longer carries a free absolute trajectory with a
  window-agreement clause; its only analytic field is admissibility of the
  canonical composed union trajectory, and the governing value is evaluated
  at the elapsed time on the canonical window history.  The former free
  pre-window segment, which an earlier audit showed could flip the gate and
  which no robustness law could repair, no longer exists.
- The same replacement was applied to the composed-history realization of
  the Lemma-5.5 layer and to the fixed-carrier interaction context of the
  Definition-5.7 layer, and the joined-pair locality transfer simplified:
  the interaction package no longer transports a free trajectory, and
  admissibility transports along the proved equality of canonical composed
  trajectories.  The retained-boundary documentation now states the
  residual context freedom exactly: the reduction witnesses selecting the
  edge time windows.
- `lake build Boltzmann` completes in 8,999 jobs; registries are unchanged
  because the replaced structure fields were not individually registered.

## 2026-08-08 - Uniform family wired into the factorized realization

- Wired the uniform certified equation-(5.10) factor family into the
  factorized carrier-exact equation-(5.29) realization: the realization's
  truncated factors are now supplied by the uniform family, and through
  each molecule's carrier chart the truncated multiplier is proved equal to
  the certified equation-(5.10) indicator, so the factorized presentation
  carries the genuine Definition-5.3 semantics rather than an arbitrary
  multiplier.  Factorized naturality, and hence equation (5.15) for the
  assembled artificial Penrose operator, are derived from the chart-free
  ambient coherence boundary, flow-map conjugacy of the associated
  transports, and naturality of the supplied `AL'(F)` family.
- After this wiring the open equation-(5.29) inputs are exactly: the
  per-molecule equation-(5.10) carrier boundaries, their ambient
  coherence, a global `AL'(F)` factor family with its naturality, and the
  per-molecule associated transport realizations with flow-map conjugacy.
  No inhabitant of any of these is asserted.
- The deterministic umbrella has 344 imports, the blueprint registry has
  4,773 declarations, and the axiom registry has 2,623 declarations.
  `lake build Boltzmann` completes in 9,000 jobs.

## 2026-08-08 - Canonical component realization for Lemma 5.5

- Supplied the canonical concrete instantiation of the previously abstract
  component-realization predicate of the Lemma-5.5 component families: a
  child molecule realizes an ambient connected component exactly when a
  component-restriction realization of the ambient carrier onto the child
  carrier exists for that single component, with matching physical particle
  labels along the restriction line equivalence.  The identical canonical
  instance is provided for the subset-local refinement.
- Proved that any child realizing the canonical predicate has exactly the
  ambient labels of the component's lines as its particle set, so an
  indexed family instantiated at this predicate carries the ambient
  component partition and can no longer enumerate unrelated molecules.
  Instantiating the existing family consumers at the canonical predicate
  is the remaining integration step.
- The deterministic umbrella has 345 imports, the blueprint registry has
  4,777 declarations, and the axiom registry has 2,627 declarations.
  `lake build Boltzmann` completes in 9,001 jobs.

## 2026-08-08 - Reduction-witness independence stated exactly

- Stated the reduction-witness independence law of the Definition-5.3(3)
  events as a named boundary: at each disjoint molecule pair and initial
  configuration, the noninteraction event does not depend on which
  admissible reduction witnesses the context carries.  Under the law the
  noninteraction and interaction indicators are proved to be functions of
  the shared trajectory data alone.  Discharging the law is exactly the
  time-window half of Remark 3.9's uniqueness of C-molecule reductions,
  which remains an open boundary; after the canonical-window repair this
  is the only residual choice inside an interaction context.
- The deterministic umbrella has 346 imports, the blueprint registry has
  4,780 declarations, and the axiom registry has 2,630 declarations.
  `lake build Boltzmann` completes in 9,002 jobs.

## 2026-08-08 - Canonical restriction realization inhabitant

- Proved that the canonically named component restriction of a well-formed
  molecule is a genuine component-restriction realization of its source:
  the carrier equivalences are the canonical namings, and every transport
  law of the realization interface is one of the proved naming lemmas,
  with the layer laws closing by the naming inverses.  This inhabits the
  previously interface-only realizability relation and is the keystone for
  assembling canonical component molecules and discharging the canonical
  component-realization predicate of the Lemma-5.5 families.
- The deterministic umbrella has 347 imports, the blueprint registry has
  4,782 declarations, and the axiom registry has 2,632 declarations.
  `lake build Boltzmann` completes in 9,003 jobs.

## 2026-08-08 - Canonical component molecule and predicate inhabitant

- Assembled the canonical component molecule: the canonical restriction of
  a full one-layer C-molecule to one connected component is a one-layer
  C-molecule, with atom kinds transported along the canonical naming, the
  layer bounds unchanged, and the physical labels of the component's lines
  supplying the particle set and its label equivalence.
- Proved that the canonical component molecule realizes the canonical
  component-realization predicate through the canonical restriction
  realization, so every ambient component has a concrete realizing
  molecule.  This is the first complete inhabitant of the Lemma-5.5
  component-realization layer; enumerating the components of one ambient
  molecule into a concrete indexed family is the next step.
- The deterministic umbrella has 348 imports, the blueprint registry has
  4,787 declarations, and the axiom registry has 2,637 declarations.
  `lake build Boltzmann` completes in 9,004 jobs.

## 2026-08-08 - Connectedness of the canonical component molecule

- Proved that the canonical component molecule is connected: through the
  canonical restriction realization its component carrier is equivalent to
  the selected singleton, so any two edges lie in the same component.
  With the realization inhabitant and the particle-label equivalence this
  closes the third clause of the concrete Lemma-5.5 indexed component
  family; the enumeration of all components with the disjointness, cover,
  and counting clauses is the remaining assembly step.
- The blueprint registry has 4,788 declarations and the axiom registry has
  2,638 declarations.  `lake build Boltzmann` completes in 9,004 jobs.

## 2026-08-08 - The canonical indexed component family

- Assembled the complete concrete Lemma-5.5 indexed component family at
  the canonical realization predicate: components are enumerated by their
  finite carrier through one-based particle labels; each index carries its
  canonical component molecule with the proved realization and
  connectedness; membership in each component's particle set is
  characterized exactly as carrying a line of the selected ambient
  component; the particle sets are nonempty, pairwise disjoint, and cover
  the full particle set; and the component count is bounded by the
  particle count through the witness-line injection.  Every clause of the
  interface is proved with no boundary, so downstream Lemma-5.5/5.6
  consumers can be instantiated at this concrete family.
- The deterministic umbrella has 349 imports, the blueprint registry has
  4,794 declarations, and the axiom registry has 2,644 declarations.
  `lake build Boltzmann` completes in 9,005 jobs.

## 2026-08-08 - Canonical cluster reconstruction carrier

- Started the per-molecule equation-(5.10) carrier boundary inhabitants:
  for a one-layer molecule with a chosen all-O-deletion normal form, every
  exact deleted cluster selects a connected component of the O-deleted
  target, on which deleted clusters and complete components coincide, and
  the canonical restriction of the target to that component supplies the
  reconstructed cluster's underlying carrier.  The carrier is proved
  well-formed and a C-molecule, and carries the canonical
  component-restriction realization.  The ambient-label assembly into a
  one-layer C-molecule and the equivalence clauses of the reconstruction
  interface are the remaining stages.
- The deterministic umbrella has 350 imports, the blueprint registry has
  4,799 declarations, and the axiom registry has 2,649 declarations.
  `lake build Boltzmann` completes in 9,006 jobs.

## 2026-08-08 - The canonical reconstructed cluster molecule

- Completed the second stage of the per-molecule equation-(5.10) carrier
  boundary inhabitants: layer bounds are proved unchanged through the
  all-O deletion sequence; each line of the canonical cluster carrier
  selects its molecule line injectively through the restriction naming and
  the deletion line equivalence; and the carrier assembles into a
  one-layer C-molecule over the ambient particle number.  Two per-molecule
  label hypotheses remain explicit — the molecule's line labels lie in the
  one-based ambient range and are injective — which is exactly the
  ambient-embedding half of the open carrier boundary.  The reconstruction
  equivalence clauses of the interface are the remaining stage.
- The deterministic umbrella has 351 imports, the blueprint registry has
  4,803 declarations, and the axiom registry has 2,653 declarations.
  `lake build Boltzmann` completes in 9,007 jobs.

## 2026-08-08 - Carrier bridges for the cluster reconstruction interface

- Proved that on a C-molecule cluster ownership of an edge is component
  ownership, and assembled the seven carrier bridges between the
  target-cluster subtypes of the equation-(5.10) reconstruction interface
  and the component-restriction subtypes of the canonical restriction:
  edges, ports, atoms, lines, bottom ends, top ends, and internal initial
  links, each as a subtype equivalence over the membership equivalence.
  The canonical restriction namings can now serve as the target-side
  equivalences of the reconstruction interface; composing them with the
  naming laws to discharge the interface's commuting clauses is the
  remaining stage.
- The deterministic umbrella has 352 imports, the blueprint registry has
  4,811 declarations, and the axiom registry has 2,661 declarations.
  `lake build Boltzmann` completes in 9,008 jobs.

## 2026-08-08 - Target-side equivalences of the canonical reconstruction

- Composed the canonical restriction namings with the carrier bridges into
  all seven target-side equivalences demanded by the equation-(5.10)
  reconstruction interface — atoms, edges, ports, lines, bottom ends, top
  ends, and internal initial links — each preserving the underlying
  identity, and proved the first batch of commuting laws: atom kinds, edge
  forms, port sides, port-to-edge incidence, and layer bounds.  The
  remaining commuting laws and the source-quotient equivalences are the
  later stages.
- The deterministic umbrella has 353 imports, the blueprint registry has
  4,823 declarations, and the axiom registry has 2,673 declarations.
  `lake build Boltzmann` completes in 9,009 jobs.

## 2026-08-08 - Remaining layer, end, and ownership commuting laws

- Proved the second batch of target-side commuting laws of the canonical
  cluster reconstruction: atom layers, start and finish layers, bottom-end
  and top-end edge identities, and line ownership all commute with the
  composed target-side equivalences, each reduced to the corresponding
  restriction naming lemma.  The initial-link ends law, the precedence and
  root-line equivalence laws, and the source-quotient equivalences remain
  for the next stages.
- The blueprint registry has 4,829 declarations and the axiom registry has
  2,679 declarations.  `lake build Boltzmann` completes in 9,009 jobs.

## 2026-08-08 - Link, precedence, and root-line laws

- Proved the final batch of target-side commuting laws of the canonical
  cluster reconstruction: initial-link ends commute through the
  attached-end presentation of the link naming, root lines commute through
  the finish-layer naming, and precedence commutes in both directions,
  using that a parent step shares one edge with both atoms so membership
  in the selected component propagates along every parent chain.  All
  fourteen target-side clauses of the reconstruction interface are now
  proved for the canonical reconstruction; the source-quotient
  equivalences and their clauses are the remaining stage.
- The blueprint registry has 4,834 declarations and the axiom registry has
  2,684 declarations.  `lake build Boltzmann` completes in 9,010 jobs.

## 2026-08-08 - Cluster naturality along the deletion chain

- Proved that cluster ownership commutes with the complete all-O-deletion
  edge map: the one-step deleted-cluster transport commutes definitionally
  with the one-step edge map, and the law composes by induction along the
  deletion sequence.  This is the first ingredient of the source-quotient
  equivalences of the canonical cluster reconstruction; the bottom-end
  transport along one deletion step is the next ingredient.
- The blueprint registry has 4,835 declarations and the axiom registry has
  2,685 declarations.  `lake build Boltzmann` completes in 9,011 jobs.

## 2026-08-08 - The source-quotient line equivalence

- Reduced the source-quotient line alignment of the canonical cluster
  reconstruction to a single named boundary: the bottom-end transport
  along the complete deletion, pending the one-step end analysis of the
  merge surgery.  Under that law, cluster-of-line commutes with the
  deletion through the proved chain cluster naturality, the source-quotient
  cluster lines are equivalent to the reconstructed carrier's lines, and
  the interface's label clause holds definitionally for the canonical
  reconstruction, since the stage-two label construction reads exactly the
  bridge's underlying line.
- The blueprint registry has 4,840 declarations and the axiom registry has
  2,690 declarations.  `lake build Boltzmann` completes in 9,012 jobs.

## 2026-08-08 - Chain transport of exact-cluster C-atom membership

- Composed the one-step transport of exact-cluster C-atom membership along
  the complete all-O-deletion sequence.  The membership sets read only the
  underlying molecule data, so the chain intermediates are wrapped with an
  arbitrary injective labeling while the endpoints accept the genuine
  labeled molecules; the chain law follows by induction from the existing
  one-step equivalence.  This is the membership half of the C-atom
  source-quotient equivalence of the canonical cluster reconstruction.
- The blueprint registry has 4,842 declarations and the axiom registry has
  2,692 declarations.  `lake build Boltzmann` completes in 9,013 jobs.

## 2026-08-08 - The source-quotient C-atom equivalence

- Assembled the interface's C-atom equivalence for the canonical cluster
  reconstruction: the reconstructed carrier and the O-deleted target are
  C-molecules, so their C-atoms are their atoms; the target-side atom
  equivalence composes with the membership conversion between
  target-cluster atoms and exact-cluster C-atoms, and with the chain
  membership transport, into an equivalence between the reconstructed
  carrier's C-atoms and the molecule's exact-cluster C-atoms.  No boundary
  is consumed.  The deleted-edge equivalence and the incidence clauses are
  the remaining source-quotient pieces.
- The blueprint registry has 4,844 declarations and the axiom registry has
  2,694 declarations.  `lake build Boltzmann` completes in 9,014 jobs.

## 2026-08-08 - The source-quotient deleted-edge equivalence

- Assembled the interface's deleted-edge equivalence for the canonical
  cluster reconstruction with no boundary consumed: cluster ownership is
  constant on every maximal ov-segment, so segment membership in a cluster
  transports along the complete deletion through any representative, with
  ownership commuting by the proved chain naturality; segments collapse to
  raw edges at both C-molecule ends of the chain.  Together with the
  C-atom equivalence and the line equivalence conditional on the
  bottom-end transport, all three source-quotient equivalences of the
  reconstruction interface are now assembled; the incidence clauses and
  the final structure assembly remain.
- The blueprint registry has 4,848 declarations and the axiom registry has
  2,698 declarations.  `lake build Boltzmann` completes in 9,015 jobs.

## 2026-08-08 - Source-to-target deleted-edge transport

- Assembled the interface's source-to-target deleted-edge equivalence from
  the chain segment transport and the singleton-segment collapse of the
  C-molecule target, and proved its representative clause: any two members
  of a transported segment coincide on the C-molecule target, so the
  canonically chosen representative is the chain image of the source
  representative.  No boundary is consumed.  The three incidence clauses,
  the two source-target coherence laws, and the final structure assembly
  remain.
- The blueprint registry has 4,850 declarations and the axiom registry has
  2,700 declarations.  `lake build Boltzmann` completes in 9,016 jobs.

## 2026-08-08 - Line ownership transport for post-deletion edges

- Proved that line ownership commutes with the complete deletion edge map,
  and that the edge-on-line relation of post-deletion edges transports
  along the complete deletion through any representative, using the
  existing constancy of line ownership on maximal ov-segments.  This is
  the chain-level half of the reconstruction interface's
  edge-on-line clause; the restriction-side half and the remaining
  incidence clauses follow.
- The blueprint registry has 4,852 declarations and the axiom registry has
  2,702 declarations.  `lake build Boltzmann` completes in 9,017 jobs.

## 2026-08-08 - Singleton reduction of edge-on-line on C-molecules

- Proved that on a C-molecule the edge-on-line relation of a post-deletion
  edge reduces to line ownership of its unique representative, in both the
  canonical-representative and arbitrary-member forms.  Both ends of the
  canonical reconstruction are C-molecules, so these reductions convert
  the interface's edge-on-line clauses into plain line-ownership equations
  for the coming composition.
- The blueprint registry has 4,854 declarations and the axiom registry has
  2,704 declarations.  `lake build Boltzmann` completes in 9,018 jobs.

## 2026-08-08 - Conditional assembly of the canonical cluster reconstruction

- Assembled all proved components of the canonical cluster reconstruction
  into an inhabitant of the equation-(5.10) reconstruction interface,
  proving on the way the last outstanding target commuting law
  (port-to-atom incidence).  The explicit inputs are exactly eight honest
  named hypotheses: the two ambient-label conditions, the bottom-end
  transport law, the three incidence-transport clauses, and the two
  source-target coherence laws.  Everything else — the three
  source-quotient equivalences, the seven target-side equivalences, all
  fifteen target commuting laws, the label clause, and the representative
  clause — is supplied by proved theorems.  This is the first complete
  conditional inhabitant of the per-molecule equation-(5.10) carrier
  boundary layer; discharging the named hypotheses and assembling the
  reconstruction family are the remaining steps.
- The blueprint registry has 4,856 declarations and the axiom registry has
  2,706 declarations.  `lake build Boltzmann` completes in 9,019 jobs.

## 2026-08-08 - The conditional canonical reconstruction family

- Bundled the per-cluster clause hypotheses of the conditional canonical
  reconstruction into one named boundary and assembled the canonical
  reconstruction family: under the bundled clauses, the bottom-end
  transport, and the two ambient-label conditions, every exact cluster of
  a one-layer molecule is reconstructed simultaneously over the shared
  all-O-deleted target, with the shared-deletion clause holding by
  construction, and reconstructibility of every exact cluster follows.
  The family inhabits exactly the interface consumed by the
  equation-(5.10) carrier boundary's cluster field; the ambient and
  joined-pair fields of the carrier boundary are the remaining assembly.
- Constructed the canonical ambient realization (particles are the images
  of the line labels, with the label clause definitional) and the
  canonical joined-pair presentation over an arbitrary reconstruction
  family (presentation data chosen from the index's membership witness,
  representing edges chosen from the inverted deleted-edge segments and
  closed by uniqueness of the containing maximal ov-segment), and
  assembled the conditional canonical equation-(5.10) carrier boundary:
  its only named inputs are the two ambient-label conditions, the
  bottom-end transport, and the bundled reconstruction clauses, and it
  lifts to the uniform per-molecule carrier boundary family under
  per-molecule versions of the same inputs.
- Discharged three of the five bundled reconstruction clauses: both
  source-target coherence laws hold by equivalence algebra (both sides
  factor through the same subtype equivalence over the complete deletion,
  so the composites cancel), and the edge-on-line clause composes the
  singleton reductions at the two C-molecule ends with the line-ownership
  naming of the component restriction and the proved chain transport of
  the edge-on-line relation.  The conditional canonical carrier boundary
  now consumes five named inputs: the two ambient-label conditions, the
  bottom-end transport, and the two remaining incidence transports.
- Discharged the C-atom incidence clause of the reconstruction
  interface: endpoint membership converts to unoriented retained
  incidence at both ends, which transports through the canonical
  restriction realization of the reconstructed carrier and along the
  complete deletion chain, with the two carrier values aligned by the
  shared subtype equivalences.  Four of the five bundled reconstruction
  clauses are now proved, so the conditional canonical carrier boundary
  consumes four named inputs: the two ambient-label conditions, the
  bottom-end transport, and the atom-on-line transport.
- Discharged the atom-on-line clause, completing the reconstruction
  clause bundle: on both carriers the relation factors through an
  incident post-deletion edge, the two proved incidence clauses
  transport each conjunct, and every source edge incident to a cluster
  C-atom is cluster-owned, so the segment quantifiers correspond
  exactly.  All five bundled reconstruction clauses now hold outright
  under the bottom-end transport, and the conditional canonical carrier
  boundary, cluster reconstructibility, and the uniform per-molecule
  family consume only the three residual named inputs: the two
  ambient-label conditions and the bottom-end transport.
- Discharged the bottom-end transport boundary of the reconstruction
  line bridge: the surgery's bottom-end equivalence maps the source
  bottom end to a target bottom end on the mapped line, uniqueness of
  the bottom end on a line identifies it with the target's certified
  selection, and the complete-deletion version follows by chain
  induction.  The conditional canonical carrier boundary, cluster
  reconstructibility, and the uniform per-molecule family now consume
  only an all-O-deletion realization and the two ambient-label
  conditions.
- Instantiated the uniform equation-(5.10) chain at the canonical
  per-molecule carrier boundaries: the certified factor family, the
  factorized equation-(5.29) realization, its truncated-indicator
  semantics, and equation (5.15) now consume, at the boundary layer,
  only a per-molecule choice of all-O-deletion realization and the two
  per-molecule ambient-label conditions.  The remaining named inputs of
  the equation-(5.15) endpoint are the ambient coherence of the
  canonical family, the per-molecule associated transport realizations
  with their flow-map conjugacy, and a global AL'(F) factor family with
  its naturality.
- Audited the chart-free ambient coherence boundary: every ambient
  realization pins its particle set to the literal image of the line
  labels, so the label-intertwining clause forces the physical labels to
  be preserved line by line along every order-preserving non-root
  relabeling.  Genuine non-root relabelings change labels, so the stated
  boundary is strictly stronger than the paper's representation
  independence, which compares the two boundaries only up to the induced
  permutation of the ambient particles.  The forcing is recorded as a
  theorem and the permutation-conjugated restatement is staged work.
- Constructed the permutation-conjugated ambient coherence: the ambient
  particle permutation induced by an order-preserving non-root
  relabeling is built from the two ambient realizations, the two
  label-side clauses of the chart-free boundary hold for it as theorems
  (label intertwining and particle-set transport), and the permuted
  coherence boundary retains only the three event clauses, each
  conjugated by the permutation on the shared ambient configuration —
  footnote 8's representation independence stated exactly.  The chart
  computation and the equation-(5.29) wiring at this weaker boundary are
  the staged next steps.
- Proved the permuted chart computation: the zero-filled merged
  configuration produced by the source boundary's normalized chart at
  the transported normalized configuration is the pullback, through the
  induced ambient permutation, of the merged configuration produced by
  the target boundary's chart — on the source particle set the
  permutation carries each label to the corresponding target label, and
  off it both merges vanish because the permutation preserves the
  complements.  Recorded the remaining audit item: the
  reconstructed-cluster clause still demands literal equality of
  reconstructed molecules, which carry ambient labels, so its
  permutation-conjugated restatement is staged work.
- Restated the reconstructed-cluster clause of the permuted coherence at
  the event level, conjugated by the induced permutation like the other
  two clauses, so no clause of the permuted boundary forces equality of
  label-carrying data.  Derived all three normalized covariance laws,
  the complete factorwise naturality, the factorized naturality of the
  assembled realization, and equation (5.15) for its artificial Penrose
  operator from the permuted ambient coherence together with flow-map
  conjugacy and AL'(F) naturality, replacing the corresponding chain
  from the unsatisfiable chart-free boundary.
- Supplied the equation-(5.28) bridge's per-component consumer fields at
  the canonical indexed component family: the component-restriction
  realization of each canonical component molecule is the canonical
  naming realization, and the particle labels of each component match
  the ambient labels through it by the canonical label clause.
- Added the permuted-coherence form of the equation-(5.15) endpoint at
  the canonical carrier boundaries: the artificial Penrose operator
  assembled at the canonical family satisfies equation (5.15) from the
  permuted ambient coherence — footnote 8's representation independence
  in its satisfiable, permutation-conjugated form — together with
  flow-map conjugacy and AL'(F) naturality, superseding the endpoint
  conditioned on the unsatisfiable chart-free coherence.
- Constructed the first fully unconditional per-molecule carrier
  boundary inhabitants: a Proposition-5.10 creation trace supplies a
  concrete all-O-deletion realization targeting the base C-molecule, and
  the created molecule's labels are the base labels of the transported
  lines, hence bounded and injective, so every creation-trace molecule
  has an unconditional canonical equation-(5.10) carrier boundary and
  every exact cluster of it is reconstructible outright.  The
  reconstructed cluster carrier is definitionally the canonical
  component restriction of the base itself — the data-level docking
  between the equation-(5.10) reconstruction and the Lemma-5.5
  canonical components of the base.
- Proved the molecule-level docking at creation-trace molecules: a
  one-layer C-molecule is determined by its underlying data and its
  pointwise particle labels, and the reconstructed cluster molecule at
  the trace deletion is literally the canonical component molecule of
  the base at the cluster's target component, because the trace
  preserves the base labels along the reverse deletion.  This supplies
  the retained-component-equals-reconstruction field of the
  equation-(5.28) bridge at the canonical choices.
- Constructed the cluster-component correspondence at creation-trace
  molecules: the exact clusters of the created molecule are the
  connected components of the base through the deletion chain, the
  reconstruction's selected target component is definitionally the
  value of this correspondence, and in component-indexed form the
  cluster selected by a base component reconstructs to exactly the
  canonical component molecule of that component — the indexing shape
  consumed by the equation-(5.28) bridge's retained-cluster
  correspondence.
- Proved the pointwise uniqueness kernel of Remark 3.9: two maximal
  linear pieces of the same particle sharing a time are equal, because a
  free-flight piece carries its constant velocity as the literal value
  of the trajectory's velocity field, so a shared time pins the velocity
  and the affine law, the union of the two pieces is free flight, and
  maximality identifies all three.  The remaining steps toward the
  reduction-witness independence boundary are the boundary-event
  matching along particle lines and the induction along line paths.
- Established the linear time order on same-particle maximal pieces:
  distinct maximal pieces of one particle have disjoint time carriers by
  the pointwise kernel, and disjoint order-connected time sets are
  totally separated.  This is the order structure over which the
  reduction-witness assignments will be compared as monotone bijections
  in the remaining steps of the Remark-3.9 uniqueness argument.
- Proved the side-approach direction laws of the Remark-3.9 argument: a
  bottom approach yields a carrier time at or below the event and a top
  approach one strictly above, so a piece approaching an event from
  below lies entirely below a distinct same-particle piece approaching
  it from above; and two same-particle maximal pieces approaching one
  event from the same side are equal, because both carriers accumulate
  at the event on that side and order-connectedness forces a shared
  time.
- Proved uniqueness of the collision boundary times of a linear piece:
  no participating collision occurs at a time whose neighborhood the
  carrier fills, because the velocity is locally the piece's constant,
  so a piece approaches at most one participating collision time from
  below and at most one from above.  The event time of the atom bounding
  an edge is therefore determined by the piece assigned to the edge,
  closing the event-time comparison across reduction witnesses once the
  pieces themselves are matched.
- Proved the witness-internal adjacency ordering: at a serial collision
  atom the incoming edge's piece approaches the atom's event from below
  and the outgoing edge's piece from above, a single piece cannot do
  both at a participating collision time, so the incoming piece lies
  entirely below the outgoing one.  Together with the unique order
  isomorphism between finite linear orders this prepares the per-line
  monotone comparison of two reduction witnesses.
- Established the strict time order on maximal pieces — transitive,
  irreflexive, vacuously antisymmetric, and total on distinct
  same-particle pieces — and proved that consecutive edges of a line
  traversal are serial at some atom.  The per-line witness comparison
  will map each traversal to a sorted duplicate-free list of pieces, and
  two sorted lists enumerating the same finite piece set coincide.
- Proved the per-line piece list laws of one reduction: on a C-molecule
  the piece list of a line traversal is a chain, pairwise ordered, and
  duplicate-free for the strict piece order, and every piece along the
  traversal has the particle of the incoming edge's piece.  The
  remaining steps of the witness comparison are the coverage of all
  same-particle pieces by one traversal and the sorted-list
  identification of the two witnesses' assignments.
- Proved the per-line witness comparison, the core of Remark 3.9: two
  topological reductions of one C-molecule over one trajectory assign
  the same piece to every edge of a traversed line, because matching
  particle lines pins each assigned piece's particle to the line, the
  per-line piece lists enumerate exactly the maximal pieces on that
  particle, and both lists are duplicate-free and sorted by the strict
  piece order, hence equal.  The remaining assembly is the per-edge
  application over the traversals supplied by the line-path certificate,
  including the single-edge line alternative.
- Discharged the reduction-witness independence boundary of Remark 3.9:
  two matching reductions assign the same piece to every edge of a
  well-formed C-molecule — over a traversed line by the sorted-list
  comparison and over a single-edge line by the coverage lemma — so the
  Definition-5.3(3) noninteraction event does not depend on the choice
  of admissible reduction witnesses, and the noninteraction indicator is
  a function of the shared trajectory data alone, unconditionally.
- Wired the discharged witness independence into the equation-(5.10)
  interaction contexts: any two fixed interaction contexts over the same
  molecules and initial configuration generate the same Definition-5.3
  edge-interaction event, and the named independence interface now
  records that it is proved outright.
- Assembled the canonical equation-(5.27) interaction boundary: the
  component family, restriction realizations, and label matchings are
  canonical, the two components meeting a possible overlap are distinct
  with disjoint particle sets by the family's own laws, and the
  reduction witnesses of each fixed interaction context are extracted
  from the truncated molecule events the interface supplies.  The only
  remaining named input is admissibility of the composed union
  trajectory, so the AL'(F) noninteraction multipliers of equation
  (5.27) are available at the canonical family under that single
  premise.
- Added the unit allowed-prime factor family — no indices, multiplier
  constantly one, vacuous naturality, the value of AL'(F) when the
  allowed-prime overlap set is empty — and the equation-(5.15) endpoint
  at the canonical boundaries in the permuted-coherence form with this
  family: its named inputs reduce to the per-molecule deletion and label
  inputs, the permuted ambient coherence, and the transport realizations
  with their flow-map conjugacy.  The general forest-parameterized
  AL'(F) family remains staged work.
- Stated the relabel covariance of a partial-dynamics realization as a
  named premise: a label permutation carries each particle subset onto
  its image and each partial configuration along with it, and the
  premise says the realization's selected partial trajectories commute
  with this action.  Neither the rule family nor the realization
  interface implies it; it is the common root of the flow-map conjugacy
  and of the permuted ambient coherence of the canonical carrier
  boundaries, and under it the partial flow maps are conjugated by the
  relabeling.
- Defined the relabeling action of an ambient permutation on a one-layer
  C-molecule — particle set carried onto the image, line labeling
  composed with the subset-label correspondence, carrier and
  certificates unchanged — with the permuted-label law and the
  restrict-relabel exchange: restriction to the image subset is the
  relabeling of the restriction of the pulled-back configuration.
- Proved the trajectory covariance of relabeled molecules: the molecule
  partial trajectory reads, at each line index, the selected partial
  trajectory at the line's subset label, and under the relabel-covariance
  premise the relabeled molecule's trajectory is the original molecule's
  trajectory at the pulled-back ambient configuration.  This is the
  trajectory-level core from which the truncated-event covariance and
  the permuted ambient coherence of the canonical family are staged.
- Proved the relabel covariance of the truncated molecule event: under
  the relabel-covariance premise, the event of the relabeled molecule
  holds exactly when the event of the original molecule holds at the
  pulled-back ambient configuration, because every clause of a reduction
  witness reads the molecule only through its carrier data and its
  partial trajectory.
- Proved the carrier-isomorphism conjugacy of molecule partial
  trajectories: two one-layer C-molecules with isomorphic carriers, the
  same particle set, and matching line labels have conjugate
  trajectories, the source one being the pullback of the target one
  through the isomorphism's configuration map.  Together with the
  relabel covariance this is the transport core for comparing truncated
  events across molecules related by an order-preserving non-root
  relabeling.
- Built the piece transport along a trajectory conjugation: two raw
  trajectories conjugate under a particle-index equivalence have
  corresponding position and velocity paths, free flight transfers, and
  the maximal linear pieces correspond bijectively with unchanged time
  carriers — the piece-level transport feeding the isomorphism transport
  of topological reductions.
- Transported the collision structure along a trajectory conjugation:
  velocity discontinuity, the exactly-discontinuous pair, the
  pre-collisional condition, the outgoing joint right limit, the ordered
  collision clause, and the collision-time predicate all transfer, with
  the particle pair carried by the index equivalence.  These feed the
  event correspondence transport of topological reductions.
- Transported the overlap clauses and the occurrence carriers along a
  trajectory conjugation: ordered and unordered overlaps transfer with
  the pair carried by the index equivalence, and the collision and
  overlap occurrence carriers of conjugate trajectories correspond
  bijectively.  The remaining step of the reduction transport is the
  atom-event correspondence and the reduction structure itself.
- Transported the atom-event correspondence along a molecule-data
  isomorphism and a trajectory conjugation: event times pull back along
  the atom equivalence, collision and overlap assignments compose the
  kind-preserving atom equivalences with the occurrence correspondences,
  equal layer bounds identify the transport horizons over the same time
  carrier, and the two time laws transfer definitionally.  The remaining
  step of the reduction transport is the reduction structure itself.
- Transferred local admissibility along a trajectory conjugation — the
  velocity-discontinuity time sets agree and every clause of the
  windowed admissibility transfers field by field — and added the
  horizon reindexing of maximal-piece carriers.  With the segment
  equivalence of the exact incidence renaming already available, all
  inputs of the reduction-structure transport are in place.
- Transported an associated topological reduction along a molecule-data
  isomorphism and a trajectory conjugation: segments correspond by the
  exact incidence renaming, pieces by the conjugation, events by the
  transported correspondence, and every incidence, order, and layer
  clause transfers along the value-preserving equivalences.  The
  remaining assembly toward the truncated-event transport across an
  order-preserving non-root relabeling is the witness-level packaging
  and the composition with the relabel covariance.
- Connected the carrier-isomorphism conjugacy to the trajectory
  conjugation interface: the canonical line-index equivalence of a
  raw-incidence isomorphism turns the conjugacy of molecule trajectories
  into a pointwise trajectory conjugation, making the piece, collision,
  admissibility, and reduction transport chain applicable to isomorphic
  molecules with matching particle sets and labels.
- Transferred the particle-line matching clause to the transported
  reduction: the transported segment-piece assignment reads the second
  molecule's edge particles through the line-index conjugation, because
  the segment equivalence is compatible with the maximal segment of an
  edge and line ownership commutes with the isomorphism.  The remaining
  witness clause is the no-unexpected-precollisions transport.
- Completed the truncated-event transport along a molecule isomorphism:
  non-diagonal unordered pairs correspond along an equivalence, the
  unordered-pair pre-collision clause transfers along the trajectory
  conjugation, sided segment incidence and event times and segment-piece
  particles push forward through the isomorphism correspondences, and a
  represented pre-collision therefore pushes forward clause by clause.
  The witness packaging transports the reduction, the particle-line
  matching, and Footnote 7's prohibition of unrepresented
  pre-collisions, so the truncated molecule event itself transfers to an
  isomorphic molecule with matching particle set and labels.
- Reduced the cluster clause of the permuted ambient coherence boundary
  to relabel covariance plus named docking data: a molecule-data
  isomorphism between corresponding cluster molecules whose particle set
  and labels realize the induced ambient permutation.  The clause is
  derived by composing the relabeling step of the truncated molecule
  event with its isomorphism transport, and the boundary itself
  assembles from covariance, docking, and the two remaining event
  clauses.  Discharging the docking data at the canonical family still
  needs the compatibility of the global-deletion choices with the
  relabeling.
- Proved the relabel covariance of the composed ambient flow: the
  composed flow of the image family of disjoint blocks at a permuted
  label is the composed flow of the pulled-back configuration, by the
  per-block covariance inside a block and by freezing outside every
  block.  This is the root fact for transporting the joined-pair
  interaction events of the permuted coherence boundary.
- Proved the relabel conjugacy of the composed union trajectory: the
  relabeled pair's two-block family is the image family, the union
  subset labels correspond along the permutation, and the composed union
  trajectory of the relabeled pair is conjugate to that of the original
  pair at the pulled-back configuration.  This connects the joined-pair
  interaction context to the trajectory-conjugation transport interface.
- Transported the fixed interaction context across the relabeling:
  full-axis admissibility transfers along a trajectory conjugation, a
  molecule-reduction witness transports across the relabeling in both
  directions, and the context's disjointness, witnesses, and composed
  admissibility all carry over at the pulled-back configuration.
- Replaced the substitution-based witness transport by an explicit
  trajectory cast with proved computation rules for piece times, piece
  particles, and event times, so the relabel-transported interaction
  context provably represents each edge on the same time carrier.  This
  unblocks the transport of the edge pre-collision clauses.
- Transported the edge pre-collision clause: the union coordinates of
  edges and their unordered pairs are carried by the union-coordinate
  conjugation, so the pre-collision clause and the no-overlap subcase
  hold at the transported context exactly when they hold at the
  original.  The truncated-overlap subcase reads the evolution rule at
  the image subset and will require a relabel-equivariance premise on
  the rule family.
- Completed the edge-interaction transport across the relabeling: under
  a named rule relabel-equivariance premise — the governing Boolean
  reads only the physical content of a history and a pair, implicit in
  the paper but a genuine premise formally — the composed governing
  value, the truncated overlap, the noninteraction relation, and
  Remark 5.4's interaction relation all transfer between the
  transported and the original interaction contexts.
- Proved that the composed union trajectory reads a disjoint pair only
  through its particle sets: pairs with the same particle sets have the
  same two-block family and conjugate composed trajectories under the
  identity-on-labels union cast.  This is the isomorphism-side
  conjugation for the joined-pair interaction context.
- Transported the fixed interaction context along a pair of molecule
  isomorphisms with matching particle sets and labels: witnesses,
  composed admissibility, piece time carriers, and the union
  coordinates of edges all carry over onto the isomorphic image edges.
- Completed the isomorphism-side edge-interaction transport, mirroring
  the relabeling side: at the transported context the image edges keep
  their time carriers, and under rule equivariance the pre-collision
  clause, governing value, noninteraction subcases, and interaction
  relation transfer between the contexts.  Both sides of the joined-pair
  transport now rest on the same conjugation interface.
- Added the inverse relabel transport of the interaction context and its
  full edge-interaction ladder, so all transport directions needed for
  the joined-pair event correspondence — forward and inverse relabeling
  and the isomorphism side — are now available.
- Assembled the joined-pair event transport: presentation-level docking
  data — isomorphisms of the presented cluster molecules realizing the
  induced permutation plus edge alignment — carries the source
  interaction event at the pulled-back configuration to the target
  event, composing the inverse relabel transport with the isomorphism
  transport of the interaction context.
- Added the inverse joined-pair event transport: the target event
  transports back to the source event at the pulled-back configuration,
  composing the inverse isomorphism transport, whose matching premises
  derive from the docking data, with the forward relabel transport.
  The joined-pair clause of the permuted coherence boundary is now a
  two-way consequence of docking, covariance, and rule equivariance.
- Assembled the permuted ambient coherence boundary from full docking:
  relabel covariance, rule equivariance, the cluster and joined-pair
  docking families, and the overlap-order clause now generate the whole
  boundary, with the cluster and pair clauses derived.
- Proved the whole-molecule trajectory conjugacy: under relabel
  covariance the source molecule's trajectory at the pulled-back
  configuration is conjugate to the target molecule's trajectory, with
  both label-side inputs supplied by the induced-permutation theorems,
  so no docking data is needed for the overlap-order transport.
- Transferred the certified overlap schedule's particle-line matching to
  the transported reduction, and computed the transported overlap
  embedding's unordered pair as the index-conjugated source pair.  The
  remaining witness clause is the O-atom event-pair law, needing the
  naturality of the O-atom line pair along the isomorphism.
- Proved the O-atom line-pair naturality: the isomorphism carries the
  bottom ports of an atom onto those of the corresponding atom, and
  two-element finsets with distinct presentations present the same
  unordered pair, so the line pair is natural regardless of the
  classical bottom-port choices.
- Completed the O-atom event-pair law under transport: a target layer
  O-atom pulls back along the isomorphism, its particle pair is the
  index-conjugated pair of the pullback, and the transported overlap
  embedding displays exactly the target pair.  All three clauses of the
  certified overlap schedule now transport.
- Assembled the certified overlap schedule transport and the forward
  overlap-order event map; the O-atom lemmas are now parameterized by an
  arbitrary molecule-data isomorphism so the inverse direction can reuse
  them.
- Completed the overlap-order transport in both directions and
  finalized the permuted coherence boundary: it now assembles from
  exactly four inputs — relabel covariance, rule equivariance, and the
  cluster and joined-pair docking families — with all three event
  clauses derived.
- Stated equation (5.15) from the four-input boundary: covariance,
  equivariance, the two docking families, flow conjugacy, and factor
  naturality now generate the endpoint.  Survey: discharging the
  docking families at the canonical family reduces to the recorded
  all-O-deletion confluence criterion plus component-restriction
  transport.
- Survey: the component-restriction transport already exists in full,
  and a line-coherent normal-form witness now upgrades a physical
  labeled isomorphism of the sources to one of the terminal
  C-molecules, so the canonical cluster docking assembles from the
  witness premise through existing machinery.
- Anchored the reconstruction-to-restriction alignment: the canonical
  component molecule's carrier is definitionally the canonical
  component restriction of the base data, and its particle labels read
  the base labels through the restriction naming, so the
  component-restriction transport applies to the reconstructed cluster
  molecules verbatim.
- Audited the restriction-transport premises: the data-level
  constructions read only the underlying data isomorphism, and the new
  pulled-relabeling adapters make any bare data isomorphism
  label-preserving onto an artificial relabeling, so the restriction
  machinery is reusable for the label-twisted relabeling scenario
  without refactoring.
- Proved that edges on one certified particle line lie in one
  complete-molecule component, via the bottom-to-top serial order.
  Line-level agreement of two isomorphisms therefore forces
  component-level agreement, the coherence input for aligning the
  normal-form witness with the relabeling's cluster action.
- Proved that two exact renamings with the same line action induce the
  same component correspondence; with the existing line
  characterization of the component correspondence, the normal-form
  witness's component action is fully determined by its line coherence.
- Named the canonical docking premise: per relabeling, a line-coherent
  all-O normal-form witness for the two selected global deletions.  The
  component-action clause was initially recorded separately and is now
  eliminated by the derived theorem below.
- Packaged the all-O-deleted target as a labeled molecule carrying the
  source labels along the deletion chain; the reconstruction data is
  the canonical component restriction of that target for a general
  deletion choice, so the docking isomorphism is the pulled-adapter
  restriction transport of the witness's target isomorphism.
- Constructed the canonical docking isomorphism: the molecule-data
  isomorphism between the reconstructed cluster carriers of
  corresponding clusters follows from the docking witness alone,
  through the pulled-relabeling adapter, the restriction transport, and
  the singleton component alignment.
- Proved the canonical reconstruction line law: after transporting a
  canonically named restricted line through the reconstruction-data
  isomorphism, its physical source line is exactly the original source
  line transported by the Footnote-8 relabeling.  The proof uses the
  normal-form line law and the explicit singleton-component alignment;
  the pulled artificial labeling is not used as physical data.
- Derived the exact physical-label and particle-set covariance of the
  reconstructed cluster molecule under the induced ambient permutation,
  and assembled both the pointwise canonical cluster docking datum and
  the complete cluster-docking family.  The remaining inputs are exactly
  the selected global deletions, the two ambient-label conditions, and a
  canonical docking witness for every relabeling; no dynamics or
  joined-pair premise enters this construction.
- Wired that complete cluster-docking family into the canonical
  equation-(5.15) endpoint.  The resulting theorem constructs the cluster
  input from the canonical witness family while keeping joined-pair
  docking, relabel covariance, rule equivariance, flow-map conjugacy, and
  `AL'(F)` naturality explicit; the unit-allowed-prime specialization
  removes only the residual `AL'(F)` input.
- Eliminated the independent component-coherence field from the canonical
  docking witness.  Quotient induction on an exact-cluster edge,
  naturality of cluster ownership and particle lines along both all-O
  deletions, and the normal-form line law prove the required terminal
  component equality.  The canonical witness now stores only the
  line-coherent normal form, while the former field name remains as a
  derived theorem so every downstream construction is unchanged.
- Proved the exact presentation dichotomy for a transported joined pair:
  because the index is a `Sym2`, the target's chosen first and second
  endpoints are either the pointwise transports of the source endpoints
  or their swap.  No aligned-presentation premise is asserted; Footnote 8
  does not control the order between distinct components.
- Derived canonical reconstructed deleted-edge naturality without adding
  an edge-coherence boundary.  The normal-form line law fixes the terminal
  raw-edge action because line-path position is preserved and injective on
  one line; exact deletion and component-restriction factorizations then
  prove that reconstructed deleted edges commute with the original
  relabeling.  This supplies the edge square needed by canonical
  joined-pair docking.
- Proved full swap symmetry of Definition 5.3's edge-interaction event.
  Reversing the two disjoint molecule slots preserves their physical union,
  conjugates the composed trajectory by the identity-on-labels coordinate
  equivalence, swaps the two reduction witnesses and selected edges, and
  preserves the unordered particle pair.  Under the existing rule
  relabel-equivariance premise, the pre-collision, no-overlap, governing,
  truncated-overlap, noninteraction, and interaction predicates are all
  equivalent after the swap.
- Upgraded reconstructed deleted-edge naturality to literal raw-edge
  equality using the singleton maximal-ov-segment property of C-molecules.
  Added generic target-cluster casts for a cluster-docking isomorphism and
  proved that its particle-set and label laws survive the cast.  These are
  exactly the carrier-level ingredients for both aligned and swapped
  canonical joined-pair docking.
- Formalized swapped joined-pair docking as the exact crossed analogue of
  the existing aligned structure.  Both event directions are derived by
  composing relabel transport, the two crossed molecule isomorphisms, and
  the proved interaction-context swap.  The resulting iff has exactly the
  target-event versus pulled-source-event orientation consumed by the
  permuted coherence boundary.
- Constructed canonical aligned joined-pair docking from the aligned branch
  of the presentation dichotomy.  Its two endpoint equalities are local
  case facts; all particle-set, physical-label, and raw-edge fields follow
  from canonical cluster docking and reconstruction naturality, so no
  global presentation-alignment or edge-coherence premise remains.
- Packaged aligned and swapped joined-pair docking as the two constructors
  of one oriented docking type.  Either constructor proves exactly the
  target-event versus pulled-source-event equivalence, and oriented docking
  now assembles the joined-pair clause of the permuted ambient coherence
  boundary without choosing a global presentation orientation.
- Constructed canonical swapped joined-pair docking from the swapped branch
  of the presentation dichotomy.  The crossed endpoint equalities determine
  all eight fields from the same canonical cluster and raw-edge naturality
  theorems used in the aligned branch; no cross-component ordering premise
  is introduced.
- Discharged the complete canonical joined-pair docking family by applying
  the exact unordered-pair presentation dichotomy pointwise and selecting
  the aligned or swapped canonical constructor.  Together with canonical
  cluster docking this yields the full permuted ambient coherence boundary;
  the proposition-to-data selection uses only permitted classical choice
  and adds no mathematical premise.
- Wired that canonical coherence boundary into equation (5.29), obtaining
  equation (5.15) with no explicit joined-pair docking input.  The selected
  deletions and normal-form witnesses, label hypotheses, dynamics covariance,
  rule equivariance, flow-map conjugacy, and general `AL'(F)` naturality all
  remain visible; a separate unit-factor endpoint removes only the last
  factor-naturality input.
- Replaced the explicit canonical witness family by the single global
  `AllODeletionIsoNormalFormCriterion`.  Its universal quantifiers apply to
  every selected source/target deletion and relabeling data isomorphism;
  pointwise choice supplies exactly the witness family consumed downstream,
  with no additional identity or composition coherence requirement.
- Added general and unit equation-(5.15) endpoints based directly on that
  criterion.  This removes an auxiliary dependent witness-family input while
  keeping the criterion itself, selected deletions, label hypotheses, and all
  dynamical and factor boundaries explicit.
- Corrected the fixed-`N` molecule domain to the paper's literal condition
  `p(M) subset [N]`.  Literal label-set containment is equivalent both to
  pointwise bounds and to nonemptiness of an exact ambient realization, so
  the new bounded subtype is precisely the realizable sector.
- Proved that the earlier family over every arbitrarily labeled one-layer
  molecule is empty on every nontrivial fixed-`N` domain: shifting all labels
  of a molecule with a line by `N + 1` contradicts the ambient range.  The old
  canonical equation-(5.15) chain is therefore retained only as conditional
  algebraic scaffolding, not advertised as a paper-facing endpoint.
- Introduced the bounded uniform carrier family, its canonical construction
  from explicitly selected all-O deletions, endpoint-local normal-form
  witnesses and criterion selection, the bounded carrier-exact Penrose and
  equation-(5.15) interfaces, and the exact three-clause bounded permuted
  coherence boundary.  No deletion, confluence, factorized equation-(5.29),
  or bounded equation-(5.15) inhabitant is asserted at this checkpoint.
- An independent semantic audit checked the fixed-`N` paper domain, both
  directions of the ambient-realizability equivalence, the shifted-label
  obstruction, every bounded interface and covariance orientation, and all
  19 public declarations.  Strict trust-zero compilation, targeted build,
  allowed-axiom, import-layer, trust-token, English/CJK, whitespace, and hash
  checks all passed.
- Rebuilt the purely algebraic equation-(5.29)-to-(5.15) layer on the bounded
  domain.  The presentation has the exact transport, truncated-indicator, and
  complete `AL'(F)` multiplier order; componentwise covariance and parity
  invariance derive the bounded carrier-exact conjugation law.  The result
  assumes, rather than fabricates, the three component naturality facts.
- An independent formula audit compared the bounded presentation directly
  with equation (5.29), including the sign, composition order, target-to-source
  coordinate direction, and both multiplier conjugation laws.  All 15 public
  declarations and projections use only the permitted axioms; strict build,
  trust, layer, CJK, whitespace, and stable-hash checks passed.
- Isolated the weakest equation-(5.15) covariance used by the active regular
  recurrence descent: normalized exact-`F` representatives and physical
  all-label-preserving isomorphisms only.  A global carrier-exact theorem
  projects to this boundary, and a pairwise chart lemma transports one exact
  covariance equality through the normalized coordinate charts without any
  assertion about unrelated molecules.
- An independent consumer and coordinate audit confirmed that this is exactly
  the regular equation-(5.32) covariance cut: the upper-error branch never
  consumes equation (5.15), target normalization is derived, and every chart
  and operator equivalence has the required target-to-source orientation.
  Strict compilation, build, declarations, permitted axioms, trust, layers,
  English/CJK, whitespace, and stable-hash checks all passed.
- Built the exact-sector adapter from `N`-indexed bounded Penrose families to
  the normalized physical covariance boundary.  Normalized representatives
  select `N=|M|_p`, physical isomorphisms preserve that index, and the total
  legacy carrier extension uses a zero fallback only on arbitrary labelings
  outside the bounded branch.  Per-sector equation (5.15), or directly
  per-sector equation-(5.29) component naturality, now proves the minimal
  recurrence covariance without a cross-`N` premise.
- Named the separate ambient-cap stability frontier.  A monotone embedding
  puts an `n`-bounded molecule into any `N`-bounded domain with `n <= N`, but
  identifying the two sector operators requires the explicit law
  `P_N(lift M) = P_n(M)`.  Current grand-canonical sector data contains no such
  locality or stabilization theorem, and the formalization does not infer it.
- An independent sector audit verified the exact normalized-sector choice,
  the target-to-source same-sector transport, zero-fallback elimination,
  absence of any cross-`N` premise in the covariance proof, direction of the
  named stability law, and the data-only grand-canonical selector.  All 14
  declarations passed strict compilation, build, trust, layers, permitted
  axioms, English/CJK, whitespace, and stable-hash checks.
- Completed the factorized equation-(5.10)-to-(5.29)-to-(5.15) wiring on the
  bounded domain.  The certified cluster, joined-pair, and order factor product
  has the exact truncated-indicator chart semantics; bounded event coherence
  derives factor naturality, and actual flow conjugacy plus bounded `AL'(F)`
  naturality derives bounded equation (5.15) without assuming assembled
  operator covariance.
- An independent formula audit checked the finite-product reindexing direction,
  all three event-to-factor covariance proofs, the certified equation-(5.10)
  chart identity, equation-(5.29) multiplier order and sign, the associated
  flow conjugation direction, and non-circularity of the final endpoint.  All
  22 declarations and projections passed strict build, permitted-axiom, trust,
  layer, English/CJK, whitespace, and stable-hash checks.
- Migrated the active regular recurrence spine in place to the normalized
  physical equation-(5.15) boundary.  Four exact-`F` helpers prove charted
  integrand covariance, integrability transport, signed-integral covariance,
  and paper-root covariance.  Definition-5.11 descent, equation (5.34), the
  regular Eq. (5.39) and Eq. (5.33) bridges, concrete boundaries, and the final
  Proposition-5.12 theorem now carry that local premise rather than global
  covariance over every arbitrarily labeled one-layer molecule.
- Existing global equation-(5.29) constructors remain compatible by a one-way
  projection from global carrier covariance to the local boundary.  The
  upper-error, actual O1 orbit, named `Err`, summability, domination, and final
  recurrence conclusions are unchanged.  An independent seven-file audit
  checked all dependent indices and coordinate directions and confirmed that
  the sole remaining global equation-(5.15) use is this constructor projection.
- Added direct exact-sector recurrence constructors.  Per-`N` bounded
  equation-(5.29) presentations now supply the local Proposition-5.12 boundary
  without first proving global carrier covariance, and the factorized version
  derives each sector's component naturality from actual flow conjugacy and
  finite factor naturality.  An independent dependent-type audit confirmed
  that every source, integrability, and result position uses the identical
  exact-sector Penrose expression and that the upper branch is unchanged.
- Replaced the obsolete global-family requirement at the docking layer by
  endpoint-local cluster, aligned-pair, swapped-pair, and oriented-pair data.
  Both event directions and the exact aligned-or-swapped presentation
  dichotomy are proved locally.  These inputs now assemble bounded permuted
  ambient coherence from explicit dynamics and rule covariance, with no
  deletion, confluence, docking-family, or coherence inhabitant hidden.
- Isolated the governing-value assumption actually read by joined-pair
  transport: four equalities for forward relabeling, inverse relabeling,
  carrier isomorphism, and slot swap, each only at an edge-precollision time.
  The full interaction iff consumers follow from these local fields, while the
  old global rule-equivariance premise projects to them.  Cross-subset
  naturality of the selected Definition-4.3 oracle remains a visible open
  mathematical boundary.
- Independent semantic audits checked all 37 endpoint-local docking constants,
  both sector recurrence constructors, and the local governing structure and
  consumers.  Every strict compile, build, permitted-axiom, trust, layer,
  English/CJK, whitespace, and stable-hash gate passed.
- The blueprint registry has 5,317 declarations and the axiom registry has
  3,164 declarations.  `lake build Boltzmann` completes in 9,066 jobs.

## 2026-08-10 - Canonical bounded criterion closure

- Weakened endpoint-local joined-pair transport from global rule equivariance
  to the four-field local governing-value boundary.  The aligned proof uses
  inverse relabeling followed by the carrier isomorphism; the swapped proof
  adds slot reversal, and the inverse proofs reverse those steps.  All event
  conclusions retain the exact target-if-and-only-if-pulled-source direction.
- Proved endpoint-local naturality of the canonical all-O normal-form witness:
  transported components, reconstruction carrier isomorphisms, line naming,
  physical labels, particle sets, deleted edges, and selected raw edges now
  commute with a Footnote-8 relabeling.  These are geometric statements only;
  no event, dynamics, or equation-(5.15) covariance is assumed or concluded.
- Constructed canonical aligned, swapped, and oriented joined-pair docking on
  the corrected fixed-`N` bounded domain.  The exact unordered presentation
  dichotomy removes any global alignment premise, and the bounded cluster and
  oriented-pair families assemble permuted ambient coherence from explicit
  partial-dynamics covariance and local governing-value naturality.
- Connected the explicit all-O deletion normal-form criterion to that bounded
  coherence boundary and then to the certified equation-(5.10) factorization
  and equation-(5.29) algebra.  The resulting theorem proves fixed-`N`
  carrier-exact equation (5.15) for the canonical factorized Penrose operator.
  The bounded deletion family, normal-form criterion, local governing law,
  associated transports, flow conjugacy, and `AL'(F)` factor naturality all
  remain visible premises; no inhabitant or assembled covariance is asserted.
  Identifying the certified order factor with the literal paper `1_prec` and
  constructing the paper-specific `AL'(F)` factor family also remain open, so
  this is not an unconditional end-to-end Proposition-5.10 proof.
- Visually rechecked the complete relevant paper pages 41--45: the one-layer
  domain, positive labels and within-component order condition in Footnote 8,
  fixed-`N` restriction `p(M) subset [N]`, unordered joined-pair factors in
  equation (5.10), and sign/composition order in equation (5.29) agree with
  the bounded interfaces and covariance direction used here.
- Independent semantic audits checked the local governing migration and all
  endpoint-witness naturality declarations.  The canonical bounded criterion
  chain received a separate source/formula audit.  Strict trust-zero builds,
  declaration and permitted-axiom audits, trust-token and import-layer checks,
  English/CJK, documentation-link, whitespace, and stable-hash checks passed.
- The umbrella has 413 modules, the blueprint registry has 5,337 declarations,
  and the axiom registry has 3,184 declarations.  `lake build Boltzmann`
  completes in 9,069 jobs.

## 2026-08-10 - Exact-sector recurrence and local O-deletion confluence

- Packaged the complete conditional canonical construction independently in
  every exact particle-number sector.  The modified rule, truncated dynamics,
  associated transport, and factorized presentation now use the same
  `epsilon`, layer width, `Lambda_(i+1)`, and `Gamma`.  Endpoint-local witnesses
  are stored directly and are strictly weaker than the global all-O
  normal-form criterion; the existing criterion remains one sufficient source.
- Proved sectorwise bounded equation (5.15) from canonical event coherence,
  flow conjugacy, and candidate allowed-prime factor naturality, then used the
  exact particle-number selector to derive the normalized physical covariance
  consumed by Proposition 5.12.  The direct recurrence constructor uses one
  definitionally identical Penrose family in source assembly, regular
  integrability, covariance, and its result, with no cross-`N` law.
- Formalized contravariant naturality of certified one-step O-deletion under a
  source molecule isomorphism.  The transported site, retained carriers,
  particle lines, layers, ends, links, and maximal O-segments all commute, and
  the induced line map cancels the source renaming exactly.
- Reduced the global all-O normal-form criterion to a same-source local
  line-coherent terminal-diamond criterion by terminating Newman induction on
  the number of O-atoms.  This is a conditional confluence theorem only: it
  neither constructs the remaining local critical-pair diamonds nor proves
  that every bounded molecule admits a complete deletion path.  Current
  unconditional deletion existence remains limited to supplied creation
  chains.
- Independent audits checked all 16 exact-sector recurrence constants and all
  22 O-deletion normal-form constants, including dependent parameter alignment,
  target-isomorphism directions, line-map cancellation, recursive decreases,
  and absence of circular equation-(5.15) or confluence premises.  The one
  molecule-level transport theorem that collided by name with an older
  HardSphere declaration was renamed before registration; its statement and
  proof are unchanged.
- The certified order factor is still not identified with the literal paper
  `1_prec`, and the candidate allowed-prime family is still not identified
  with a concrete paper-specific `AL'(F)` family.  Source assembly, density
  covariance, integrability, and upper summability remain explicit recurrence
  inputs.
- The umbrella has 415 modules, the blueprint registry has 5,375 declarations,
  and the axiom registry has 3,222 declarations.  `lake build Boltzmann`
  completes in 9,071 jobs.

## 2026-08-10 - Literal order and allowed-prime boundaries, same-atom deletion peaks

- Isolated the paper's literal equation-(5.10) order factor from the existing
  certified full-reduction order event.  The deleted-cluster multigraph forest
  condition now proves both that every O-atom crosses two distinct clusters
  and that endpoint pairs determine literal edge identities, excluding loops
  and parallel O-atoms.  This gives the exact O-atom-to-joined-pair bijection
  used by Proposition 5.10, and every overlap-time realization is indexed
  through that bijection.
- Constructed explicit paper-side overlap-time data from positive
  Definition-5.3 interaction witnesses.  Each selected time is certified on
  the pair-composed trajectory and its two selected edge pieces, lies in the
  elapsed layer interval, and has true governing value.  Selection is
  noncanonical.  `Definition57ExactEquation510OrderFactorIdentificationClaim`
  remains a Claim, not a theorem: it requires both independence of the literal
  order predicate from all such choices and, on the two non-order factors'
  support, compatibility in both directions with the certified full
  associated reduction.  The current dependencies prove only that a certified
  reduction supplies some abstract ordered O-atom times.
- Extended the literal retained `AL'(F)` factors to the corrected fixed-`N`
  bounded domain without assuming that every bounded molecule is retained.
  An explicit decidable predicate selects molecules equipped with a regular
  retained boundary and factorwise locality.  On that branch the total index
  is canonically equivalent to `Definition510AllowedPrimeIndex`, and the
  normalized factors and complete product recover the literal ambient
  `AL'(F)` factors and multiplier through the carrier chart.  Off the branch
  the index type is empty and the multiplier is exactly the empty product `1`.
- Kept the allowed-prime naturality frontier explicit: active-domain
  membership invariance, a literal active-index equivalence, and covariance
  of the selected interaction events imply ambient-factor, normalized-factor,
  and finite-product covariance.  The paper prints property (3) for `AL(F)`,
  not directly for the residual `AL'(F)`.  Neither these naturality inputs nor
  the retained datum's factor locality are manufactured.  The datum's rule,
  truncated dynamics, and associated transport are also not yet aligned with
  the outer global equation-(5.29) presentation.
- Proved exact uniqueness of a certified one-step O-deletion target at a fixed
  O-atom, including the case where the two certificates store its particle
  strands in opposite orders.  The resulting molecule-data isomorphism
  commutes with the edge quotient, particle-line, initial-link, and both end
  maps.  It supplies the same-atom line-coherent terminal diamond whenever one
  branch has a terminal completion, and closes every peak when the source has
  at most one O-atom.
- Consequently, the full line-coherent local criterion is reduced to two
  still-explicit inputs: existence of an all-O-deletion normalization for
  every well-formed molecule and terminal diamonds for branches deleting
  distinct O-atoms.  No distinct-site disjoint or overlapping critical pair,
  general normalization existence, or unconditional global confluence theorem
  is asserted.
- Latest-byte semantic audits checked the forest-derived no-loop/no-parallel
  indexing, every use of that indexing, the two-conjunct order-factor Claim,
  the active versus empty allowed-prime branches, and both orientations of the
  same-atom strand swap.  All 25 order-boundary, 39 allowed-prime, and 29
  same-atom public declarations and structure projections are registered.
  Strict and trust-zero module and umbrella compilation, the full build,
  declaration and permitted-axiom audits, trust and import-layer checks,
  English/CJK and documentation-link checks, generated-import verification,
  and whitespace checks pass.
- The umbrella has 418 modules, the blueprint registry has 5,468 declarations,
  and the axiom registry has 3,315 declarations.  `lake build` completes in
  9,074 jobs.

## 2026-08-10 - Conditional literal equation-(5.10) indicator bridge

- Defined the paper's three-factor equation-(5.10) product at one explicit
  overlap-time realization: the product over reconstructed deleted clusters,
  the dependent product over multiplicity-free joined pairs, and the literal
  `1_prec` indicator.  The realization itself supplies an interaction witness
  for every joined pair, so this is a support-relative construction whose type
  depends on the molecule, carrier boundary, ambient configuration, and exact
  O-atom indexing.
- Proved that choice independence of the paper overlap-order predicate makes
  this complete product independent of the selected physical times.  The
  final conditional bridge uses both conjuncts of
  `Definition57ExactEquation510OrderFactorIdentificationClaim`: its
  support-relative certified-versus-paper order equivalence identifies the
  product at a reference realization, and choice independence transports that
  equality to any requested realization.
- No unconditional equation-(5.10) identity is asserted.  In particular, the
  bridge does not define a total paper indicator for arbitrary `(M,z0)` data
  off joined-pair support, and neither conjunct of the identification Claim is
  proved by this module.
- All four public bridge constants are registered.  Strict and trust-zero
  module and umbrella compilation, the full build, declaration and
  permitted-axiom audits, trust and import-layer checks, English/CJK and
  documentation-link checks, generated-import verification, and whitespace
  checks pass.  The umbrella has 419 modules, the blueprint registry has 5,472
  declarations, and the axiom registry has 3,319 declarations.  `lake build`
  completes in 9,075 jobs.

## 2026-08-10 - Total conditional paper indicator

- Proved that a paper overlap-time realization exists exactly on the support
  of every joined-pair interaction factor.  This permits an honest total
  equation-(5.10) paper product: it evaluates the realization-relative
  product at one selected physical-time realization on that support and is
  zero off the support, where the shared joined-pair product already vanishes.
- The total definition remains relative to the explicit carrier boundary and
  forest-derived O-atom indexing.  Its opaque selection is not described as
  canonical.  Under the existing choice-independence proposition it agrees
  with the paper product at every explicit realization.
- Added the minimal total identification Claim.  It is vacuous off pair
  support; on support it requests one reference realization satisfying the
  existing event-level Claim.  The final certified-versus-total equality uses
  both the reference full-reduction comparison and overlap-time choice
  independence.  Neither mathematical input is proved here, and no canonical
  molecule-only indicator or ordering decomposition is asserted.
- All six public declarations are registered and independently audited.  The
  strict module and umbrella checks, 9,076-job full build, declaration and
  permitted-axiom audits, trust and import-layer checks, English/CJK and link
  checks, generated-import verification, and whitespace checks pass.  The
  umbrella has 420 modules, the blueprint registry has 5,478 declarations,
  and the axiom registry has 3,325 declarations.

## 2026-08-10 - Retained allowed-prime factors in exact sectors

- Added a geometry-and-dynamics core for the canonical bounded exact-sector
  construction that omits only the formerly abstract allowed-prime family.
  Installing the retained active-domain factor family and its independently
  supplied factor naturality now derives bounded equation (5.15) in every
  exact particle-number sector and the normalized physical covariance used by
  Proposition 5.12.  Neither covariance theorem is accepted as an input.
- Isolated the exact semantic alignment boundaries for every active retained
  datum.  Common dynamics consists of equality of the modified rule,
  dependent equality of the truncated realization after transporting that
  rule, and equality only of the associated transport operators actually used
  by equation (5.29).  Ambient-chart coherence is separate and equates only
  the ambient realizations needed to recover the literal retained `AL'(F)`
  multiplier through the outer equation-(5.10) chart.
- The inactive multiplier remains the empty-product unit.  A separate named
  proposition states the additional paper-semantic coverage requirement that
  every normalized exact-`F` representative be active in its exact sector
  `N = |M|_p`.  No inhabitant, all-molecule active assertion, cross-sector
  stability, full carrier-boundary equality, or assembled-operator covariance
  is manufactured.  The residual active-domain, index, event, locality, and
  common-dynamics certificates remain explicit construction work.
- All 27 public declarations and structure projections are registered and
  independently audited; they depend only on the permitted standard axioms.
  Strict and trust-zero module and umbrella compilation, the 9,077-job full
  build, declaration and axiom audits, trust and import-layer checks,
  English/CJK and documentation-link checks, generated-import verification,
  and whitespace checks pass.  The umbrella has 421 modules, the blueprint
  registry has 5,505 declarations, and the axiom registry has 3,352
  declarations.

## 2026-08-10 - Edge-disjoint O-deletion critical peaks

- Proved that an O-deletion transports every edge-disjoint O-site to a full
  exact O-site in its target.  The atom, four strand edges, and removed-edge
  set are computed explicitly.  This establishes persistence of the second
  redex without claiming that the corresponding second deletion target
  exists.
- Packaged the minimal two certified second steps for the two deletion
  orders.  From these data alone, the composite edge quotient has the same
  kernel in both orders, every edge form agrees, and the two final molecule
  data are exactly isomorphic.  The exported isomorphism commutes with the
  composite edge, line, link, bottom-end, and top-end maps; its construction
  also checks atom and port incidence, layers, bounds, and link endpoints.
- One terminal completion of the left double-deletion target now produces a
  line-coherent terminal diamond for the original peak.  Consequently, the
  full local criterion is reduced to normalization of well-formed molecule
  data, existence of certified second steps for edge-disjoint peaks, and
  terminal diamonds for distinct-atom peaks whose removed-edge sets overlap.
  Neither second-step existence nor the overlapping critical-pair surgery is
  asserted by these modules.
- All 25 intentionally registered constants, including every structure
  projection and excluding the generated constructor, are independently
  audited and use only the permitted standard axioms.  Strict and trust-zero
  module and umbrella compilation, the 9,079-job full build, declaration and
  axiom audits, trust and import-layer checks, English/CJK and documentation-
  link checks, generated-import verification, and whitespace checks pass.
  The umbrella has 423 modules, the blueprint registry has 5,530 declarations,
  and the axiom registry has 3,377 declarations.

## 2026-08-10 - Exact-sector regular coverage for retained factors

- Defined the maximal presently realizable retained domain by activating
  exactly the bounded molecules for which the complete retained datum type is
  inhabited.  Its normalized exact-`F` coverage theorem is a literal `iff`
  with pointwise datum inhabitation, so classical selection packages existing
  witnesses without manufacturing the missing inverse construction.
- Defined the intended active predicate at fixed `N` as regular exact-`F`
  together with the exact equation `|M|_p = N`.  For a bounded molecule this
  equality forces its injective label set to exhaust `[N]`; the resulting
  Remark-5.13 normalization is now an explicit theorem and does not choose a
  canonical ordering of the labels.  A pointwise retained-datum supply builds
  this exact domain and proves coverage of every normalized regular exact-`F`
  representative.
- Packaged the complete remaining coherent supply: pointwise retained data
  including factor locality, residual-factor naturality, active common
  dynamics, and ambient-chart coherence.  It installs the precise domain in
  the canonical exact-sector family and derives the normalized physical
  equation-(5.15) covariance.  Common-dynamics and chart fields remain
  independent semantic certificates and are not used as covariance premises.
- No selection inverse, all-O deletion, retained-boundary construction,
  factor-locality proof, active-index transport, or interaction-context
  covariance is asserted.  The source-exact predicate alone does not provide
  those data, and the current physical equation-(5.26) coverage covers only
  one projection and a narrower link-free domain.
- All 17 public constants, including every structure projection and excluding
  the generated constructor, are independently audited and use only the
  permitted standard axioms.  Strict and trust-zero module and umbrella
  compilation, the 9,080-job full build, declaration and axiom audits, trust
  and import-layer checks, English/CJK and documentation-link checks,
  generated-import verification, and whitespace checks pass.  The umbrella
  has 424 modules, the blueprint registry has 5,547 declarations, and the
  axiom registry has 3,394 declarations.

## 2026-08-10 - Site-indexed O-deletion existence boundary

- Isolated the exact local admissibility condition for deleting a prescribed
  O-site.  Each of its two serial edge pairs must support one of the four
  Definition-3.10 splices: bond/bond, bond/free, free/bond, or free/free.
  Every certified deletion supplies this condition, and it is preserved when
  an edge-disjoint site is transported through another certified deletion.
- Packaged a deletion result at one prescribed site without choosing a
  canonical target.  A uniform site-indexed existence criterion now supplies
  both certified second steps of every edge-disjoint critical peak, so the
  earlier explicit second-step premise is eliminated.
- The complete line-coherent local criterion is consequently reduced to
  normalization of well-formed molecule data, the explicit site-indexed
  deletion-existence criterion, and terminal diamonds for overlapping
  distinct-atom peaks.  No deletion target, normalization inhabitant, or
  overlapping critical-pair surgery is constructed here; fixed-end sites
  remain outside Definition 3.10's splice relation.
- All 13 intentionally registered constants, including every structure
  projection and excluding the generated constructor, are independently
  audited and use only the permitted standard axioms.  Strict and trust-zero
  module and umbrella compilation, the full build, declaration and axiom
  audits, trust and import-layer checks, English/CJK and documentation-link
  checks, generated-import verification, and whitespace checks pass.  The
  umbrella has 425 modules, the blueprint registry has 5,560 declarations,
  and the axiom registry has 3,407 declarations.

## 2026-08-10 - Automatic deletion sites and full normalization

- Constructed a complete oriented O-deletion site from every O-atom of
  well-formed molecule data.  The two bottom ports are classically ordered,
  their particle-line traversals determine the two top edges, and path
  uniqueness plus parent acyclicity prove the four edge identities and two
  line owners are distinct.  No naturality of the chosen branch ordering is
  asserted.
- Proved that Definition-3.2 fullness supplies splice admissibility of every
  automatically selected site.  Atomic incidence excludes empty ends and
  fullness excludes fixed ends, leaving exactly the four bond/free cases of
  Definition 3.10.  Certified O-deletion preserves fullness.
- Consequently, the explicit site-indexed target-existence criterion now
  yields an all-O-deleted C-molecule for every full well-formed source.  The
  construction recurses on the strictly decreasing finite number of O-atoms;
  no target surgery constructor, confluence theorem, or deletion-order
  uniqueness is assumed or derived.
- All four public declarations are independently audited and use only the
  permitted standard axioms.  Strict and trust-zero module and umbrella
  compilation, the full build, declaration and axiom audits, trust and
  import-layer checks, English/CJK and documentation-link checks, generated-
  import verification, and whitespace checks pass.  The umbrella has 426
  modules, the blueprint registry has 5,564 declarations, and the axiom
  registry has 3,411 declarations.

## 2026-08-10 - Overlapping O-deletion site classification

- Classified every shared removed edge of two deletion sites at distinct
  O-atoms.  Path well-formedness forces the edge to be a bond joining those
  atoms on opposite local sides, while parent acyclicity forces every shared
  bond between the pair to have one common orientation.
- Proved that the two four-edge sets can intersect in at most two identities.
  A nonempty overlap therefore has exactly one of four shapes: one forward
  bond, one backward bond, two forward bonds, or two backward bonds.  The
  double cases retain both direct and swapped strand pairings, so two
  parallel bonds are not silently excluded.
- This is an incidence classification only.  No post-deletion transport of
  the adjacent site, second deletion target, common target, or critical-pair
  diamond is constructed.  Those are the remaining overlapping-surgery
  obligations.
- All 14 public declarations and inductive constructors are independently
  audited and use only the permitted standard axioms.  Strict and trust-zero
  module and umbrella compilation, the full build, declaration and axiom
  audits, trust and import-layer checks, English/CJK and documentation-link
  checks, generated-import verification, and whitespace checks pass.  The
  umbrella has 427 modules, the blueprint registry has 5,578 declarations,
  and the axiom registry has 3,425 declarations.

## 2026-08-10 - Canonical raw O-deletion carrier surgery

- Constructed the Definition-3.10 raw-incidence target at every splice-
  admissible O-site.  The finite edge quotient identifies exactly the two
  serial pairs, is surjective, and creates two distinct replacement edges.
  Retained atoms, edges, ports, particle lines, and initial links are carried
  by explicit equivalences, with exact kind, edge-form, incidence, and line-
  ownership laws.
- Proved directly from the quotient kernel and the retained atom/port
  equivalences that maximal ov-segments are preserved and reflected.  This
  proof needs neither source nor target well-formedness: deleted-atom serial
  steps contract to reflexivity, and every target serial step lifts through
  the retained carriers and reconnects arbitrary source preimages via the
  exact quotient kernel.
- Isolated the remaining semantic work in one completion structure.  It asks
  only for bottom/top end transport and well-formedness of the transported
  target molecule data.  Given those fields and source well-formedness, the
  existing certified `ODeletion` and prescribed-site result assemble field by
  field.  Neither completion group nor a deletion-existence inhabitant is
  hidden, so the site-indexed existence criterion and critical-pair diamonds
  remain open.
- All 39 intentionally registered constants, including every structure
  projection and excluding generated constructors, are independently audited
  and use only the permitted standard axioms.  Strict and trust-zero module
  and umbrella compilation, the full build, declaration and axiom audits,
  trust and import-layer checks, English/CJK and documentation-link checks,
  generated-import verification, and whitespace checks pass.  The umbrella
  has 429 modules, the blueprint registry has 5,617 declarations, and the
  axiom registry has 3,464 declarations.

## 2026-08-10 - Derived O-deletion endpoint transport

- Derived exact bottom- and top-end equivalences from every raw O-deletion
  surgery package and source well-formedness.  Each equivalence maps the
  underlying source end edge through the raw quotient map, and its injection
  and surjection proofs exhaust the retained-edge and two replacement-edge
  cases for all four Definition-3.10 splice forms.
- The canonical raw surgery therefore supplies endpoint transport from only
  source well-formedness and splice admissibility.  No target
  well-formedness, certified deletion, or completion premise is used; maximal
  ov-segment preservation remains the independently derived raw theorem.
- Both public constructors are independently audited and use only the
  permitted standard axioms.  Strict and trust-zero module and umbrella
  compilation, the full build, declaration and axiom audits, trust and
  import-layer checks, English/CJK and documentation-link checks, generated-
  import verification, and whitespace checks pass.  The umbrella has 430
  modules, the blueprint registry has 5,619 declarations, and the axiom
  registry has 3,466 declarations.

## 2026-08-10 - Structural well-formedness of O-deletion targets

- Proved that every target parent step lifts to a nonempty source parent path.
  Retained edge classes lift to one step; either replacement bond lifts to the
  two source bonds through the deleted O-atom.  A target cycle would therefore
  give a source cycle, so parent acyclicity is preserved.
- Proved well-formedness of the transported layer data.  Parent-layer
  monotonicity follows along the lifted source path, while atom lifespan laws
  follow from exact reflection of target atom/line incidence through the
  retained port and line equivalences.
- Proved well-formedness of the transported initial-link data.  Link-pair
  injectivity is preserved by the link and bottom-end equivalences, and the
  layer-one endpoint law follows from endpoint/edge and line-owner transport.
  None of these results assumes a target path, target atom valence, or a
  completed deletion; the only remaining target well-formedness slice is the
  particle-line path certificate together with its two valence projections.
- All three public theorems are independently audited and use only the
  permitted standard axioms.  Strict and trust-zero module and umbrella
  compilation, the full build, declaration and axiom audits, trust and
  import-layer checks, English/CJK and documentation-link checks, generated-
  import verification, and whitespace checks pass.  The umbrella has 431
  modules, the blueprint registry has 5,622 declarations, and the axiom
  registry has 3,469 declarations.

## 2026-08-10 - Replacement-edge arity after O-deletion

- Proved all three edge-local clauses needed for the target line-path
  certificate: bond orientation, one-port arity of nonempty ends, and zero-
  port arity of empty ends.  Retained target edges use exact source/target
  port-fiber equivalences.
- Treated the two replacement edges through one abstract strand package.  The
  four Definition-3.10 splice cases give side-cardinality pairs `(1,1)`,
  `(0,1)`, `(1,0)`, and `(0,0)` for bond/bond, bond/free, free/bond, and
  free/free respectively.  The upper source half supplies the replacement's
  bottom port and the lower half its top port, matching Figure 6.
- The derivation uses only the source line-path certificate and exact raw
  surgery maps.  It assumes no endpoint transport, target well-formedness,
  completion, or certified deletion.
- All three public theorems are independently audited and use only the
  permitted standard axioms.  Strict and trust-zero module and umbrella
  compilation, the full build, declaration and axiom audits, trust and
  import-layer checks, English/CJK and documentation-link checks, generated-
  import verification, and whitespace checks pass.  The umbrella has 432
  modules, the blueprint registry has 5,625 declarations, and the axiom
  registry has 3,472 declarations.

## 2026-08-10 - Exact particle-line contraction after O-deletion

- Proved the complete oriented particle-line certificate for every raw
  O-deletion target.  Lines disjoint from the deleted atom map constructor by
  constructor, while either deleted strand contracts its unique two-edge site
  transition to the corresponding replacement edge.  The free/free line with
  only the deleted atom contracts to the target's single empty edge.
- Recorded exact quotient edge and retained-atom lists throughout the
  contraction.  Their no-duplicate proofs and exact finite carriers supply the
  complete target edge fiber, and endpoint transport identifies the chosen
  bottom and top ends on every transported line.
- Proved both target atom-valence clauses from exact retained-port fiber
  equivalences.  Together with replacement-edge orientation and arity, this
  yields the full target `LinePathWellFormed` certificate from only the source
  path certificate, raw surgery, and endpoint transport.  No target
  well-formedness, completion, or certified deletion premise is used.
- The five public theorems use only the permitted standard axioms.  Strict and
  trust-zero module and umbrella compilation, the full build, declaration and
  axiom audits, trust and import-layer checks, English/CJK and documentation-
  link checks, generated-import verification, and whitespace checks pass.  The
  umbrella has 434 modules, the blueprint registry has 5,630 declarations,
  and the axiom registry has 3,477 declarations.

## 2026-08-10 - Canonical O-deletion at every admissible site

- Assembled the canonical target's full well-formedness certificate from the
  independently proved particle-line path, retained-atom valence, parent
  acyclicity, layer compatibility, and initial-link compatibility fields.
  Endpoint transport supplies the target molecule data used by every field.
- Constructed a concrete completion and `ODeletionAtSiteResult` for every
  splice-admissible site of every well-formed source.  The construction uses
  no target-side premise and the resulting deletion is certified to occur at
  exactly the prescribed site.
- Proved `ODeletionAtSiteExistenceCriterion` outright.  Thus the earlier
  site-indexed existence interface is no longer an open boundary; it can now
  supply each second step of an edge-disjoint critical peak and each recursive
  deletion step needed by full-molecule normalization.
- All four public declarations use only the permitted standard axioms.  Strict
  and trust-zero module and umbrella compilation, the full build, declaration
  and axiom audits, trust and import-layer checks, English/CJK and
  documentation-link checks, generated-import verification, and whitespace
  checks pass.  The umbrella has 435 modules, the blueprint registry has 5,634
  declarations, and the axiom registry has 3,481 declarations.

## 2026-08-10 - Full-molecule normalization and confluence frontier

- Instantiated the automatic normalization recursion with the proved
  site-indexed existence criterion.  Every full well-formed molecule now has
  a complete Definition-3.11 all-O-deletion result, with no deletion-choice or
  target-existence premise.
- Removed the existence premise from both orders of every edge-disjoint local
  peak.  Globally, the existing line-coherent diamond reduction now requires
  only normalization plus diamonds for overlapping deletions at distinct
  O-atoms; no separate site or second-step boundary remains.
- Defined the honest full-source local and global line-coherent criteria.  A
  terminating Newman induction transports fullness across exact source
  isomorphisms and proves full-source global normal-form uniqueness from the
  local criterion.  Same-atom peaks and edge-disjoint peaks are discharged,
  so the sole remaining input is the overlapping distinct-atom case.
- Kept the full-source restriction explicit.  General well-formed molecule
  data may contain fixed ends, while Definition 3.10 and the current splice
  relation only cover bonds and free ends; no unsupported global normalization
  or confluence theorem is asserted.
- All seven public declarations use only the permitted standard axioms.
  Strict and trust-zero module and umbrella compilation, the full build,
  declaration and axiom audits, trust and import-layer checks, English/CJK and
  documentation-link checks, generated-import verification, and whitespace
  checks pass.  The umbrella has 436 modules, the blueprint registry has 5,641
  declarations, and the axiom registry has 3,488 declarations.

## 2026-08-10 - Distinct-atom O-deletion second steps

- Proved that every O-deletion site at a distinct atom transports through a
  certified deletion even when the two four-edge sets overlap.  Parent
  acyclicity makes shared bonds uniformly oriented, which proves that the
  deletion edge map is injective on the other site's four selected edges.
  Exact atom and four-edge readouts and a removed-edge image theorem accompany
  the transported site.
- Proved that splice admissibility survives this transport.  A shared selected
  edge is necessarily a bond, so its replacement cannot be the empty result of
  a free/free splice; every mapped strand therefore remains one of the four
  Definition-3.10 bond/free cases.
- Constructed both canonical first steps, both transported second sites, and
  both canonical second deletions for every admissible distinct-atom peak.
  The construction applies uniformly to disjoint sites and all four nonempty
  overlap shapes, while deliberately storing no final-target comparison.
- All 19 registered declarations and structure projections use only the
  permitted standard axioms.  Strict and trust-zero module and umbrella
  compilation, the full build, declaration and axiom audits, trust and
  import-layer checks, English/CJK and documentation-link checks, generated-
  import verification, and whitespace checks pass.  The umbrella has 437
  modules, the blueprint registry has 5,660 declarations, and the axiom
  registry has 3,507 declarations.

## 2026-08-10 - Conditional final-target comparison for distinct atoms

- Proved directly that the two composite edge quotient maps of every
  distinct-atom two-step deletion have the same kernel.  The proof exhausts
  the two exact serial-pair quotient relations and assumes neither an overlap
  shape nor a common target.
- Isolated the remaining local surgery boundary as equality of the two
  composite edge forms on every source edge.  Under precisely this boundary,
  constructed an exact isomorphism between the independently built final
  molecule data, including atoms, ports, edges, particle lines, links,
  layers, and both endpoint types.
- Proved that the final isomorphism commutes with both composite edge, line,
  link, bottom-end, and top-end maps.  Any terminal completion of one branch
  therefore supplies a line-coherent local diamond.
- This checkpoint is deliberately conditional: composite edge-form equality
  for the classified single- and double-bond overlaps is proved separately.
  No overlapping diamond or unconditional confluence theorem is claimed here.
- All twelve registered declarations use only the permitted standard axioms.
  Strict and trust-zero module compilation and the targeted build pass; full
  repository verification is recorded by the checkpoint commit.

## 2026-08-10 - Two-bond overlap coherence

- Proved associativity of the four certified Definition-3.10 splice forms.
  The statement is purely edge-form algebra and needs no bond-specific or
  molecule-level premise.
- Applied that algebra to both orientations of a two-bond overlap.  For every
  source edge, the first-then-second and second-then-first deletions produce
  exactly the same final edge form, including both direct and swapped
  pairings of the two particle strands.
- The two theorems consume only the classified `doubleForward` or
  `doubleBackward` shape data and the already constructed second steps.  They
  do not assume a final-target isomorphism, composite form coherence, or a
  local diamond.
- Exactly three declarations are public; their axiom closures use only the
  permitted standard axioms.  Full repository verification is recorded by
  the checkpoint commit.

## 2026-08-10 - One-bond overlap coherence

- Proved pointwise composite edge-form equality for every forward
  singleton-overlap shape.  The proof exhausts all four choices of the shared
  strand in each site, separates the shared chain, the two independent
  strands, and remote edges, and uses the exact common composite quotient
  kernel to transfer outer representatives.
- Derived the backward singleton case by swapping the two deletion sites and
  orders, transporting the singleton intersection and strand-position data,
  and reversing the final equality.  The result matches the classified
  backward parent orientation exactly.
- Both theorems concern the actual two independently constructed composite
  edge-form readings.  They assume neither the conditional final-target
  isomorphism nor a completed diamond, so they close rather than restate the
  remaining coherence field.
- Removed redundant private exploratory blocks from both the singleton and
  double-overlap modules before this checkpoint.  The two public singleton
  theorems and the cleaned double module pass strict, trust-zero, targeted,
  and full repository verification.

## 2026-08-10 - Full-source O-deletion confluence

- Combined the one-bond and two-bond calculations to prove the exact
  composite edge-form boundary for every classified nonempty overlap shape.
  The generic quotient comparison then supplies the complete final-target
  molecule-data isomorphism and all composite-map readouts without an added
  coherence premise.
- Added a constructor that retains two arbitrary certified deletions as the
  literal legs of a local peak and chooses only the two residual second
  deletions canonically.  Thus the resulting diamond is about the original
  peak, not about a replacement pair of canonical first steps.
- Used fullness preservation and the proved full-molecule normalization
  theorem to give every overlapping distinct-atom peak a line-coherent
  terminal diamond.  Together with the already closed same-atom and disjoint
  cases, this proves the complete full-source local diamond criterion and the
  global all-O normal-form criterion outright.
- The full-source restriction remains explicit and essential.  General
  well-formed molecule data may contain fixed ends, while the formal
  Definition-3.10 splice relation covers only bonds and free ends; this route
  therefore gives no unrestricted normalization theorem.  Unrestricted
  comparison of complete chains already supplied is established in the next
  checkpoint.
- Exactly six declarations are public and use only the permitted standard
  axioms.  Strict, trust-zero, targeted, and full repository verification is
  recorded by the checkpoint commit.

## 2026-08-10 - Global uniqueness of complete O-deletion chains

- Proved the unrestricted global normal-form criterion for any two complete
  O-deletion chains from exactly isomorphic sources.  The terminal
  molecule-data isomorphism commutes with the complete inherited particle-line
  maps, as required by the canonical docking layer.
- The proof transports a complete chain across a source isomorphism and
  commutes one certified deletion through another complete chain.  Same-atom
  steps use the exact target comparison, edge-disjoint steps use the proved
  double-surgery square, and nonempty overlaps use the exhaustive one- and
  two-bond classification and its final-target coherence.  Two terminating
  recursions on the O-atom count then compare chains from a common source and
  finally from arbitrary isomorphic sources.
- This is uniqueness and coherence of complete chains already supplied, not
  normalization existence.  General well-formed molecules may contain fixed
  ends outside the formal bond/free splice relation, so the theorem does not
  choose or construct an all-O deletion for an arbitrary source.  The strict
  countermodel audit also confirms that one-layer, exact-`F`, and physical
  exact-`F` carriers do not imply molecule fullness.
- The module exposes one theorem; every construction and recursive witness is
  private.  Its axiom closure contains only the permitted standard axioms.

## 2026-08-10 - Canonical bounded wiring from proved deletion coherence

- Instantiated canonical bounded endpoint docking with the proved global
  all-O deletion normal-form criterion.  Every explicitly selected bounded
  deletion family now supplies the exact permuted ambient coherence required
  by equation (5.10), with no separate normal-form or fullness premise.
- Fed that coherence into the existing factorized equation-(5.29) theorem to
  derive bounded carrier-exact equation (5.15).  Partial-dynamics covariance,
  the four local governing-value laws, associated-flow conjugacy, and the
  candidate `AL'(F)` factor naturality remain explicit and unchanged.
- The selected `globalDeletion` family also remains explicit: global
  confluence compares complete chains but does not construct one for a
  fixed-end molecule.  Thus the adapter removes exactly the uniqueness
  boundary and does not hide the independent deletion-existence boundary.
- Exactly two declarations are public, and both use only the permitted
  standard axioms.

## 2026-08-10 - Proved-confluence exact-sector constructors

- Added additive smart constructors for both the complete canonical bounded
  exact-sector family and its retained-factor geometry-and-dynamics core.
  Each copies every supplied field literally and derives only the endpoint
  docking-witness family from proved global O-deletion coherence.
- The complete-family constructor retains the explicit candidate `AL'(F)`
  factor family and its factorwise naturality, then composes unchanged with
  the existing sectorwise equation-(5.15), normalized physical covariance,
  and Proposition-5.12 recurrence constructors.
- The core constructor deliberately has no candidate factor input.  It feeds
  the existing retained-domain adapter directly, so retained datum supply,
  active-domain naturality, common dynamics, carrier-chart coherence, and
  normalized exact-`F` coverage remain separate and cannot be mistaken for
  consequences of deletion confluence.
- Both constructors keep the selected deletion family and every dynamics,
  local-governing, associated-flow, and factor premise explicit.  No sibling
  structure, cross-sector law, or duplicate recurrence wrapper was added.

## 2026-08-10 - Exact local domain for O-deletion normalization

- Isolated the weakest edge-local obstruction to the printed Definition-3.10
  surgery: no fixed end may be incident to an O-atom.  Fixed ends elsewhere
  in a molecule remain allowed.  On well-formed data this predicate is
  equivalent to splice admissibility of the automatically selected site at
  every O-atom.
- Proved that the predicate is hereditary under every certified O-deletion,
  including overlapping sites.  Retained target incidences lift through the
  exact atom and port equivalences, while replacement edge forms are among
  the bond/free/empty results and can never become fixed.
- Used canonical at-site surgery and strict O-atom-count descent to construct
  a complete all-O deletion from this local predicate.  Definition-3.2
  fullness implies it but is strictly stronger because it excludes fixed
  ends even on purely C portions.
- Proved the converse as well.  A fixed source edge cannot belong to either
  certified splice fiber; if it is incident to a retained O-atom, the exact
  incidence and surviving-edge-form maps transport it to the target.  Backward
  induction along a complete deletion chain therefore shows that, on
  well-formed data, this local predicate is equivalent to existence of a
  complete all-O deletion.  It is the exact normalization domain of the
  current bond/free splice relation, not merely a convenient sufficient
  condition.
- Kept the boundary explicit.  A strict physical exact-`F` countermodel has
  one O-atom incident to a fixed bottom end; it satisfies the one-layer,
  root, component, cluster-bound, forest, and no-link clauses, yet admits no
  O-deletion step or complete deletion.  Thus exact-`F` alone cannot supply
  the selected deletion families used by the canonical Penrose construction.
- Exactly eight declarations are public and use only the permitted standard
  axioms.

## 2026-08-10 - Conditional bounded wiring from the exact deletion domain

- Added a fixed-`N` selector that turns the proof-valued local condition into
  one complete O-deletion for every bounded one-layer molecule.  Classical
  choice is harmless here: the proved global confluence theorem supplies the
  endpoint-local docking witness independently of the selected chains.
- Derived the canonical bounded permuted-ambient coherence boundary and the
  carrier-exact equation-(5.15) theorem from this selector.  Partial-dynamics
  covariance, local governing values, associated-flow conjugacy, and candidate
  `AL'(F)` factor naturality remain explicit; no assembled equation-(5.15)
  premise is introduced.
- Added all-`N` smart constructors for both the complete canonical exact-sector
  family and the retained-factor core.  The complete constructor keeps its
  factor family and naturality explicit; the core continues to feed the
  retained-domain adapter without a fictitious intermediate factor family.
- These are conditional conveniences, not a restricted-carrier construction.
  Their premise quantifies over every bounded molecule at every relevant
  particle number.  The strict normalized physical exact-`F` countermodel
  violates it, so the constructors do not prove sector inhabitance, exact-`F`
  coverage, or Proposition-5.12 closure.
- Exactly five declarations are public and use only the permitted standard
  axioms.

## 2026-08-10 - Proved equation-(5.25) base normal form

- Instantiated the previously conditional physical base-normal-form theorem
  with proved global line-coherent O-deletion confluence.  Two physically
  equivalent trace-created targets now unconditionally have physically
  equivalent base C-molecules; no equation-(5.25) uniqueness premise is used.
- Consequently, strict raw uniqueness is equivalent to its residual strict
  source-coherence criterion.  That criterion is intentionally stronger than
  selected-forest compatibility: it retains the strict source relation's
  creation-witness transport fields.
- At the paper-facing extensional quotient, isolated the exact smaller
  residual law: target and base equivalence must admit a base isomorphism
  carrying the first selected Penrose forest to the second.  This forest
  coherence is equivalent to the existing extensional bijection boundary.
- The forest-coherence criterion remains uninhabited, so equation-(5.25)
  quotient injectivity and the downstream equation-(5.26) reindexing are not
  claimed unconditionally.
- Exactly four declarations are public and use only the permitted standard
  axioms.

## 2026-08-10 - O-deletion on the equation-(5.26) retained image

- Proved that restriction to a union of complete molecule components
  preserves `NoFixedEndIncidentToOAtom`, using only exact atom-kind,
  edge-form, and side-incidence transport.  Global fullness is unnecessary.
- Applied this hereditary law to every retained restriction produced by a
  Proposition-5.10 creation trace.  The reverse trace deletion proves the
  full created target has no fixed end at an O-atom, and external rerooting
  leaves the retained incidence data unchanged.
- Consequently, every actual equation-(5.26) retained image carries a
  nonempty complete O-deletion type.  This closes deletion existence on the
  generated support used by the paper's construction without asserting the
  false universal statement for all static physical exact-`F` molecules.
- Static-carrier coverage remains separate: identifying all normalized
  `Definition511F` classes with this generated image still requires the
  equation-(5.26) pair-surjectivity boundary or a proof that terms outside
  the image vanish.
- Exactly three declarations are public and use only the permitted standard
  axioms.

## 2026-08-10 - Canonical equation-(5.10) boundary on regular split support

- Converted the regular retained coordinate of an explicit physical
  equation-(5.26) split into the exact one-layer carrier used by equation
  (5.10).  The split's retained-label theorem supplies the ambient `[1,N]`
  bound, while physical labels provide injectivity.
- Chose a complete deletion only at that retained endpoint and used it to
  construct the canonical cluster reconstruction, ambient chart, and joined
  pair presentations of `Definition57ExactEquation510CarrierBoundary`.
- For two regular split endpoints, proved global deletion confluence supplies
  the exact line-coherent docking witness under an order-preserving nonroot
  relabeling.  The deletion choices in the boundary and docking definitions
  are definitionally identical.
- This is a support-relative constructor, not an exact-`F` coverage theorem.
  Wiring the resulting boundary into retained equation-(5.29) data still
  requires common dynamics, chart coherence, local governing covariance, and
  `AL'(F)` naturality; recurrence-wide use still requires image coverage or
  off-image vanishing.
- Exactly three definitions are public and use only the permitted standard
  axioms.

## 2026-08-10 - Exact retained-range obstruction in equation (5.26)

- Proved that `NoFixedEndIncidentToOAtom` is preserved and reflected by every
  complete molecule-data isomorphism.  The exact complete-deletion domain can
  therefore be descended to the strict physical equation-(5.26) pair quotient.
- Every explicit split-pair projection satisfies that quotient predicate, and
  every pair class in the projection range inherits it.  On representatives,
  the predicate is exactly equivalent to nonempty complete O-deletion.
- Consequently, pair-projection surjectivity would force every retained
  coordinate in the broad raw physical pair carrier to be completely
  O-deletable.  This is only a necessary condition: deletion data does not
  reconstruct a bounded base, selection forest, schedule, or creation ancestry.
- The strict fixed-end-at-O countermodel can be completed by an empty discarded
  complement to a normalized physical regular pair outside this necessary
  range.  At `Lambda = 2` it also supplies a physical error pair satisfying the
  Case-2 singleton-frontier condition while remaining outside the range.  Thus
  the current broad pair projection is not surjective, and the Case-2 frontier
  is necessary but not sufficient.
- Exactly seven declarations are public and use only the permitted standard
  axioms.

## 2026-08-10 - Support-relative equation-(5.29) presentations

- Linked an explicitly supplied retained equation-(5.29) boundary to the
  regular retained coordinate of an actual physical equation-(5.26) split.
  The link fixes the split's literal base, selected forest, and retained
  molecule; it does not construct the retained boundary or its `AL'(F)`
  locality data.
- Proved that exact ambient realizations of one physically labeled molecule
  are unique.  Hence every such linked retained datum automatically uses the
  canonical split boundary's ambient realization and chart.  This is only
  ambient coherence: it does not identify the full equation-(5.10) carrier
  boundaries, cluster reconstructions, joined-pair presentations, or their
  deletion-dependent choices.
- Extracted the associated transport, the complete certified equation-(5.10)
  multiplier, and the complete literal `AL'(F)` multiplier onto one bounded
  carrier.  The resulting pointwise artificial Penrose operator is exactly
  the existing ambient retained equation-(5.29) operator on the
  zero-complement section, and both normalized multipliers recover their
  ambient values through the retained chart.
- Isolated the exact two-endpoint covariance boundary.  Associated-flow-map
  covariance derives transport-operator covariance; covariance of the two
  complete multipliers then proves equation (5.15), while O-atom sign
  covariance follows internally from the molecule-data isomorphism.  No
  assembled-operator covariance is assumed.
- The result remains support-relative: retained data are required at both
  endpoints.  Current bounded relabelings do not lift to the split's base,
  forest, creation trace, or discarded coordinate, so split-image stability,
  static exact-`F` coverage, totalization outside the image, and recurrence
  closure remain separate obligations.
- Fifteen explicit declarations and twelve structure projections are public.
  All twenty-seven registered constants use only the permitted standard
  axioms.

## 2026-08-10 - Canonical split covariance of the truncated multiplier

- Proved that endpoint-local canonical docking transports every factor of
  the complete normalized equation-(5.10) multiplier.  The cluster branch
  uses partial-dynamics covariance, the joined-pair branch additionally uses
  local governing-event equivariance, and the certified-order branch uses
  the exact ambient relabeling law.
- Isolated the precise alignment between a retained equation-(5.29) datum and
  the canonical boundary of its regular physical split: equality of the full
  equation-(5.10) carrier boundary, the modified rule, and the dependently
  transported truncated realization.  Ambient equality alone is insufficient
  because cluster reconstructions and joined-pair presentations remain
  independent data.
- For two aligned regular split endpoints, derived target-to-source covariance
  of the datum's complete truncated multiplier.  Associated-flow covariance,
  `AL'(F)` covariance, split-image stability, and static exact-`F` coverage
  remain separate inputs.
- One structure, its three projections, and one covariance theorem are public;
  all five registered constants use only the permitted standard axioms.

## 2026-08-10 - Unconditional equation-(5.26) forward-fiber operators

- Lifted the scalar forward-fiber summation theorem to pointwise-summable
  Definition-5.7 linear operators.  The operator assigned to a printed pair
  class is the series over its actual created-class fiber.
- This construction keeps every distinct created-class multiplicity and is
  zero on pair classes outside the realized forward image.  Its pair-indexed
  family is pointwise summable, and its full operator series equals the
  original created-class operator series without forward injectivity,
  surjectivity, pair-term compatibility, or a separate off-range hypothesis.
- The result does not identify the fiber sum with an independently specified
  paper pair summand.  Such an identification remains an explicit local
  factorization or fiber-compatibility obligation.
- Exactly four declarations are public and use only the permitted standard
  axioms.

## 2026-08-10 - Paper-root equation-(5.25) carrier and faithfulness frontier

- Corrected a scope omission in the established broad physical source
  carrier.  The proof of Proposition 5.10 fixes the intrinsic root-particle
  set to `[s]` after equation (5.18), while the older carrier used `s` only
  for rooted Penrose selection.  An additive subtype now imposes the exact
  paper-root condition without breaking the broad API.
- Proved that the condition is preserved and reflected by every certified
  creation trace, descends through the complete physical created quotient,
  and gives an image-defined paper-root created subcarrier.  The restricted
  source-to-created forget map remains surjective.
- On paper-root split endpoints, the retained complete-component restriction
  already has root set `[s]`; external rerooting therefore loses no intrinsic
  root information.  Injectivity of the restricted equation-(5.26) forward
  map is exactly equivalent to one remaining raw criterion: physical
  isomorphisms of the retained and discarded restrictions must recombine to
  an isomorphism of the full created targets.
- The broad-carrier root-marker counterexample is excluded by this subtype
  and therefore does not refute the paper-facing claim.  The recombination
  criterion is still uninhabited, so restricted forward injectivity and the
  final equation-(5.26) bijection remain open.
- The carrier module exposes eight declarations and the faithfulness module
  exposes four; all twelve use only the permitted standard axioms.

## 2026-08-10 - Component-partition assembly and paper-root injectivity

- Constructed a physical isomorphism from every physical equation-(5.26)
  split target to the literal disjoint union of its realized raw retained and
  discarded complete-component restrictions.  The proof partitions atom,
  edge, port, and line carriers, transports the complete incidence, layer,
  and label data, and eliminates initial links using the physical no-link
  condition.
- The assembly proves raw restriction recombination without any paper-root
  premise.  Combined with the already proved paper-root reroot stability, it
  inhabits the support-relative recombination criterion and proves the
  paper-root restricted forward map injective.
- This does not contradict the broad-carrier root-marker counterexample:
  outside paper-root support, external rerooting can still forget intrinsic
  roots.  Pair surjectivity and physical canonical-pair reconstruction also
  remain open, so no complete equation-(5.26) bijection is claimed.
- The assembly module exposes exactly five declarations, all using only the
  permitted standard axioms.

## 2026-08-10 - Proposition-5.12 source via forward-fiber aggregation

- Removed the broad equation-(5.26) bijection boundary from
  `Definition536Equation517PhysicalAmbientSourceCore`.  No repository
  constructor or downstream theorem consumed that field, and the obsolete
  composite source-to-pair equivalence has also been removed.
- The concrete equation-(5.17) source now reindexes its equation-(5.25)
  extensional source family to reconstructed created classes and then uses
  unconditional forward-fiber operator summation.  Every pair term is the
  complete sum over its actual created-class fiber, preserving multiplicity
  and vanishing off the realized range by construction.
- The source, created, and pair operator series are exactly equal without
  equation-(5.26) injectivity, surjectivity, an inverse boundary, or a
  separate off-range hypothesis.  Existing regular/error, retained-error,
  tail, factorization, and majorant consumers remain type-correct because
  they are polymorphic in the pointwise-summable pair family.
- Downstream physical inputs must now identify or dominate the whole
  forward-fiber aggregate.  They do not silently recover an independently
  specified singleton printed-pair term.  The equation-(5.25) extensional
  source boundary and those factorization/majorant inhabitants remain open.

## 2026-08-10 - Proved equation-(5.25) boundary and paper-root equation-(5.17) series

- Proved exact lower-branch edge-pair ancestry for every retained and newly
  inserted O-atom, together with naturality of the complete all-O-deletion
  edge map under the global normal-form isomorphism.  Injectivity of edge
  transport recovers the oriented possible-overlap endpoints and carries the
  first selected forest to the second.
- Inhabited the extensional reconstruction and forest-coherence criteria,
  proved injectivity of the paper-facing source-to-created forgetful map, and
  supplied the unconditional equation-(5.25) extensional bijection boundary.
  The stronger raw-identity and hidden trace-witness interfaces remain only
  audit layers.
- Defined the exact paper-root realized-pair range and proved canonical
  equivalences from paper-root created classes and paper-root extensional
  source classes to that image subtype.  These are exact range theorems; they
  do not claim broad equation-(5.26) pair coverage or surjectivity.
- Migrated the concrete equation-(5.17) source and created operator domains to
  the paper-root subtypes.  The globally proved equation-(5.25) theorem
  replaces the former
  `Definition536Equation517PhysicalAmbientSourceCore.equation525` field.
- Kept the broad pair-family API through a private zero extension.  On the
  exact paper-root realized range, its pair term is the unique paper-root
  created operator; outside that range it is proved equal to zero.  Thus no
  broad root-marker multiplicity remains in the concrete equation-(5.17)
  series.
- The next frontier is support-aware: identify the singleton realized-range
  regular terms with the printed Penrose/complement factorization, dominate
  the supported error terms, and prove the corresponding summability and
  majorant statements.  Broad pair reconstruction is neither required nor
  available as a substitute.

## 2026-08-10 - Paper-root support and support-only factorization boundaries

- Added `ExactPenrosePhysicalEquation517PaperRootSupport.lean`.  The exact
  paper-root realized range now splits into literal regular and exact-error
  pairs, with honest retained images and genuine realized complement fibers.
- Reindexed the paper-root source series directly as realized regular plus
  realized error.  Proved that the legacy broad branch and supported
  complement series equal their realized-support versions, while unsupported
  broad regular complement series and retained actual-error operators are
  zero.  The generic broad quotient, fiber, factorization, and majorant APIs
  remain available for independent consumers.
- Added `ExactPenrosePhysicalEquation517PaperRootSupportedFactorization.lean`.
  Its minimal regular boundary asks only for a finite realized fiber,
  discarded blocks, and supported pair-term factorization; its minimal error
  boundary asks only for finite realized blocks and termwise `O_1`.  These
  produce the supported regular operator and supported error majorant.
- Added a support-indexed regular family boundary and a broad-compatible
  retained endpoint that is zero by definition outside the realized retained
  image.  Thus the complete broad regular pair series is recovered without
  demanding a paper-shaped factorization on unsupported retained classes.
- Kept the stronger paper-shaped conclusion separate.  Optional regular and
  error `FullFlowBridge` structures carry universal complement-flow
  summability and the supported equation-(5.6) equality.  Support alone does
  not construct either field, a full equation-(5.6) expansion, positivity,
  countability, or permutation-orbit coverage.
- Isolated the exact downstream error premise
  `Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport`.
  Normalization plus the no-link actual-error condition does not imply this
  source- and tail-count-dependent membership.  When it fails, the source
  actual-error operator is zero.  The declaration now lives in the downstream
  `Proposition512Equation536PhysicalActualErrorPaperRootSupport.lean` sibling,
  so the support-only factorization module has no equation-(5.38) dependency.
- The next implementation frontier is migration of the concrete equation-
  (5.37)--(5.38) boundaries to these support-indexed APIs, followed by
  construction of the optional full-flow, physical factorization, `O_1`,
  analytic, and orbit-level inhabitants.

## 2026-08-10 - Support-aware equation-(5.37)--(5.38) adapters

- Added the three-module support-aware equation-(5.37) stack.  The realized
  source-tail module restricts residual placements to the exact paper-root
  regular retained image, proves the realized-pair/four-level-tail-carrier
  equivalence, and identifies the existing broad-typed fixed-tail source with
  that support-only series.
- Added the fixed-tail support-only `L1` module.  Its boundary has exactly
  three fields, all on the realized carrier: countability, term integrability,
  and integrated-norm summability.  Integral--series interchange therefore
  creates no analytic obligation for unsupported broad retained placements.
- Added the supported regular-source factorization module.  It collapses each
  realized-complement integral series to the minimal
  `supportedFactorizedOperator` and proves the integrated broad-source
  equality over realized placements.  It does not use a `FullFlowBridge`,
  equation (5.6), covariance, orbit coverage, normalization, or factorial
  collapse.
- Added `Proposition512Equation536PhysicalActualErrorPaperRootMajorant.lean`,
  whose thirteen-name core contains the explicit all-tail realized-support
  family, minimal supported majorants and tail bounds, honest zero extension,
  and the separate full-flow sector adapter.  The minimal conclusions use no
  full complementary flow.  Entering the existing sector API still requires
  explicit complement-flow summability and the supported equation-(5.6)
  identity through the full-flow family.
- Added the equation-(5.38) orbit-support accessor.  It reapplies the explicit
  support family at each concrete permuted representative and its own source;
  it is not a covariance theorem and proves no orbit coverage of realized
  support.
- Added the legacy and preferred Tonelli support-aware post-`L1` assemblies.
  The legacy route retains the support-injective physical bridge.  The Tonelli
  route uses the multi-preimage retained-lift bridge and removes global
  support injectivity.  Both still require explicit realized support,
  paper-root majorants, full-flow data, the relevant physical bridge,
  realization-chart equality, tail integrability, and nonroot
  integral-series interchange.
- These seven modules are compatibility and reindexing adapters, not final
  consumer closure.  They infer neither realized support nor positivity,
  full-flow coverage, orbit coverage, or the remaining physical and analytic
  inhabitants needed to complete Proposition 5.12.

## 2026-08-10 - Frozen realized-orbit factorial and normalized-tail candidates

- Froze two equation-(5.37) candidates downstream of the exact paper-root
  realized carrier.  The first exactly reindexes a realized-placement sum by
  the restricted subtype of fixed-carrier permutations whose images remain
  realized.  For `q = |M|_p - s`, the complete `q!` orbit is exposed only
  through explicit fields
  asserting that every permutation stays realized and that the supported map
  is faithful; its normalized average retains the generally nonconstant
  permutation numerator.
- Reduced the remaining cross-subset input to one equality of complete
  realized-placement aggregates.  This proves the exact `1 / n!` times
  `choose n q` collapse and a specialization to the support-only factorized
  placement integral.  No `TermConstant`, termwise covariance, support
  transport, or public realized-coverage constructor is introduced.
- Froze the equation-(5.38) zero-extended normalized-tail candidate with
  exactly three fields: discarded-tail integrability, strong measurability of
  the actual normalized terms, and an `L1` boundary for the zero-extended
  majorant terms.  Pointwise domination derives actual term integrability,
  integrated product-norm summability, the actual
  `Definition538IntegralTsumBoundary`, and integral--`tsum` interchange.
- Froze separate legacy and Tonelli thin adapters.  Once realized support and
  `FullFlow` are supplied explicitly, both derive the sector
  `tail_integrable` and `nonroot_integral_tsum` fields from the three-field
  boundary, so no additional tail-integrability argument remains.  The
  legacy adapter still uses the support-injective physical bridge; the
  preferred adapter still uses the multi-preimage Tonelli bridge.  The
  realizations and chart remain explicit in both endpoints.
- These candidates construct no realized support, `FullFlow`, equation (5.6),
  positivity, support or orbit coverage, or final Proposition-5.12 consumer
  closure.  The resulting current verification metrics are recorded in
  `FABLE5_HANDOFF.md`, Section 9.

## 2026-08-10 - Paper-root regular class-first and actual-error consumption

- Froze
  `Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirst.lean`
  at SHA-256
  `de76bec724a2c028c509c4337ea3d39a6278398eb86aec252f93a96d38f2c1e0`
  with exactly 18 public declarations and projections.  It defines
  `q = |M|_p - s` and the honest `(class, k)` support as nonemptiness of the
  dependent sigma of an admissible subset at `q + k` and a paper-root
  realized placement over that subset.  Local aggregate covariance and
  complete-orbit data are required only under this support, and the shifted
  term is zero off support.
- On support, the exact readout retains the complete generally nonconstant
  Remark-5.13 permutation numerator with coefficient `(1/q!)(1/k!)`.  The
  class-first boundary adds only shifted product-norm summability; ambient
  product summability, Fubini reordering, and the fixed-source series
  summability are derived.  The final reindexing endpoint is regular-only.
- Froze
  `Proposition512Equation539PhysicalActualErrorPaperRootConsumer.lean` at
  SHA-256
  `8d05988d811e81dba3031806307ce12a30490a093c459468cadb7556d5f1aadc`
  with exactly 8 public declarations and projections.  The preferred
  paper-root Tonelli assembly now directly produces the actual Remark-5.13
  orbit and
  derives its unsigned-upper domination, actual-orbit summability, the
  physical-orbit and integrated boundaries, and the conditional
  equation-(5.33) conclusion.
- The new consumer boundary stores exactly three fields: regular post-`L1`
  orbit summability, unsigned upper-orbit summability, and the explicit
  global equation-(5.39) identity.  The identity is still an input field; it
  is not derived from the physical expansion.
- No realized-support or orbit coverage, `FullFlow`, equation-(5.6) bridge,
  positivity, global equation-(5.39) proof, or final Proposition 5.12 has
  been constructed.  The integrated checkpoint passes a 9,135-job build,
  479 umbrella imports, a 480-file trust audit, a 479-module/905-edge layer
  audit, 3,815 axiom-audited declarations, and 5,968 blueprint declarations.

## 2026-08-10 - Paper-root equation-(5.39) source split and closure

- Froze `Proposition512Equation539PhysicalPaperRootSourceSplit.lean` at
  SHA-256
  `39d29e0139f64b3db9693b58dad38f442c6fa850709d6a32de43b3c8e5b4f7b2`
  with exactly 4 public declarations.  It adds no boundary: complete
  actual-tail integrability is derived from the integrable total full-flow
  source slice minus the support-aware regular tail, and actual ambient-series
  summability is derived from complete-source summability minus regular-series
  summability.  The target is then exactly the root-rescaled sum of the
  regular class-first series and the unchanged actual ambient series.
- Froze
  `Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge.lean`
  at SHA-256
  `ded381fa64bd37b9c5a3a42a80233952c28ca8d863c3907b8b6052776cd3f83d`
  with exactly 14 public declarations and projections.  Realized-orbit
  equivalence and the permutationwise full-tail/nonroot physical equality are
  required only on realized support, while the target `k`-term is explicitly
  zero off support.  Penrose--`tsum`, permutationwise integral--`tsum`, and
  flattened summability remain separate inputs.  The proofs retain the
  generally nonconstant Remark-5.13 orbit and the exact `1/q!`, single root
  rescaling, and `1/k!` factors, and identify the regular source with the
  flattened post-`L1` orbit without a broad adapter or coverage claim.
- Froze
  `Proposition512Equation539PhysicalPaperRootGlobalIdentityClosure.lean` at
  SHA-256
  `6848d06c636e39e10050f34a492e51ac1218fa1624991de36d083f477a20ecc0`
  with exactly 6 public declarations and projections.  Its boundary stores
  four residual facts: regular post-`L1` orbit summability, unsigned
  upper-orbit summability, the regular shifted-source equality, and the
  unchanged actual-ambient-to-actual-orbit equality.  The consumer's global
  equation-(5.39) identity is derived from these facts and the source split;
  it is no longer retained as an additional closure field.
- The actual ambient-to-actual orbit equality remains explicit.  Universal
  realized class-tail coverage still requires an admissible realized
  placement witness, and the regular bridge still requires complete-orbit
  stability and its physical permutationwise identification.  The actual
  route still depends on explicit paper-root support and `FullFlow`, whose
  complementary-flow summability and supported equation-(5.6) identity are
  not constructed here.  No constancy, broad coverage, positivity, or final
  Proposition 5.12 theorem is claimed.  The integrated checkpoint passes a
  9,138-job build, 482 umbrella imports, a 483-file trust audit, a
  482-module/911-edge layer audit, 3,839 axiom-audited declarations, and
  5,992 blueprint declarations.

## 2026-08-10 - Paper-root support/full-flow frontier and actual class-first shift

- Froze
  `ExactPenrosePhysicalEquation517PaperRootSupportFullFlowFrontier.lean` at
  SHA-256
  `c2bb10fa9c6ed155ea9c2104c81b1a8f711cb3d9928ab08b7f02951dc52187c9`
  with exactly 5 public declarations. The public inventory is the
  actual-error realized-support/source-image equivalence, the local broad
  complement-coverage proposition, its forward-range characterization, the
  broad-equation-(5.6)-plus-coverage majorant constructor, and the matching
  `FullFlow` constructor.
- The realized-support theorem retains literal equality with the prescribed
  actual-error retained coordinate and quantifies over the concrete
  equation-(5.25) paper-root source carrier. At one fixed retained class,
  local coverage holds exactly when every broad strict physical complement
  pair is in the paper-root forward range. Given this coverage and an
  already complete broad equation-(5.6) boundary, the paper-root majorant and
  `FullFlow` bridge are constructed by exact fiber reindexing.
- The module does not construct a paper-root source for every actual class,
  prove local or global coverage, prove broad forward surjectivity, or supply
  a broad equation-(5.6) boundary. Thus it has no unconditional `FullFlow`
  inhabitant.
- Froze
  `Proposition512Equation538PhysicalPaperRootActualErrorClassFirst.lean` at
  SHA-256
  `557a19b8b0a91187489ba1f9104a61fa06435a0db341d36fd3d3ba195b093772`
  with exactly 12 public declarations and projections. Its inventory is the
  one-field support-conditional subset-covariance boundary, the three-field
  actual-only fixed-tail integration boundary, the three-field actual
  class-first boundary, their seven projections, and the two endpoints
  `fixedSourceSeries_summable` and `eq_classFirstShifted`.
- Physical support is requested only where subset covariance is used. Every
  genuine retained actual-error placement implies this support, so placement
  fibers are empty for unsupported classes and no broad covariance premise
  is needed. The class-first boundary's only new global analytic field is
  norm summability of the shifted `(class, k)` product family; ambient
  product summability and Fubini are derived.
- The exact endpoint reindexes the actual ambient series by
  `n = (|M|_p - s) + k` and also proves that the original actual fixed-source
  series is summable. The module contains no regular-source premise, broad
  covariance, realized-support family, `FullFlow`, equation-(5.6), orbit, or
  unsigned-upper datum. The integrated checkpoint passes a 9,140-job build,
  484 umbrella imports, a 485-file trust audit, a 484-module/915-edge layer
  audit, 3,856 axiom-audited declarations, and 6,009 blueprint declarations.

## 2026-08-10 - Actual source-orbit bridge and strict equation-(5.39) closure

- Froze
  `Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitBridge.lean`
  at SHA-256
  `c8b95b77580f95146a2ecd5780931daa119612dfe0a3a20f079b5c40d2ac589d`
  with exactly 16 public declarations and projections. Retained-tail support
  is the source-independent nonemptiness of the sigma of an admissible subset
  at `(|M|_p - s) + k` and a genuine actual-error placement. The four-field
  local boundary supplies a representative, faithfulness, transport to the
  complete nonroot-permutation carrier, and the exact `1/k!`-weighted
  full-tail/paper-root nonroot integral equality.
- Reused the committed actual class-first theorem directly. The new global
  boundary contains that boundary, the support-conditional local orbit,
  aggregate off-support target zero, and flattened actual-orbit summability.
  The fixed-`k`, classwise, class-first, and ambient-source endpoints retain
  the generally nonconstant actual Remark-5.13 orbit, exact
  `1/(|M|_p-s)!`, one `epsilon^(s(d-1))`, and `1/k!`.
- Recorded the exact limitation of the off-support field: it states that the
  complete finite-permutation target aggregate is zero, not that every
  permutation term vanishes. It therefore allows cancellation and proves no
  coverage. `flattenedTargetOrbit_summable` also remains an explicit modular
  premise even though the later direct upper-class route supplies upper-orbit
  summability and the consumer controls the actual orbit by domination. This
  is current visible API redundancy, not a hidden theorem.
- Froze `Proposition512Equation539PhysicalPaperRootStrictClosure.lean` at
  SHA-256
  `67afddcc17cdc7f3b452ed9d109a1c3ffcbc6cb68613d4f4d18642fa0d8062b4`
  with exactly two public theorems:
  `definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges` and
  `definition512Equation533_of_strictPaperRootSourceBridges`. The first
  combines the strict regular and actual bridges and derives complete unsigned
  upper-orbit summability from the direct Definition-5.11 upper-class
  summability boundary, upper naturality, density invariance, and upper
  integrability. The second adds equation (5.15) and regular charted
  integrability and reaches the existing conditional equation-(5.33)
  endpoint.
- The remaining inhabitants stay explicit: the regular realized-support
  orbit and permutationwise physical equality, the actual local orbit and
  aggregate off-support zero, actual flattened summability, and the Tonelli
  assembly's realized support, majorants, `FullFlow`, retained-lift bridge,
  chart, tail integrability, and nonroot integral--series interchange. The
  strict endpoint also keeps equation (5.15), density invariance, both
  integrability families, upper naturality, and direct upper-class summability
  visible. No coverage, `FullFlow`, supported equation-(5.6), positivity, or
  unconditional Proposition 5.12 is inferred.
- Registered the exact 18 new public names in the umbrella, declaration
  registry, and axiom audit. The integrated checkpoint passes a 9,142-job
  build, 486 umbrella imports, a 487-file trust audit, a
  486-module/923-edge layer audit, 3,874 axiom-audited declarations, and
  6,027 blueprint declarations.

## 2026-08-10 - Residual upper summability and actual-orbit provenance

- Froze `Remark513Equation532UpperClassSummabilityCriterion.lean` at SHA-256
  `6d88438b161c6fcc1637fed430c07ba1dde6c8d0818f3365930c30a955d2e046`
  with 172 lines and exactly 4 public theorems. At fixed `z` and positive
  `epsilon`, the Definition-5.11 upper-class series is summable if and only
  if it admits a summable class majorant. The exact pointwise-uniform
  quantifier order is `forall z, exists majorant_z`; a common
  `z`-independent summable envelope is sufficient.
- Recorded that this criterion constructs no envelope. The existing
  `Definition48CorrelationAnalyticBoundary.error_series_summable` field
  controls a different grand-canonical particle-tail `n`-series and does not
  discharge the outer Definition-5.11 class sum.
- Froze
  `Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitProvenance.lean`
  at SHA-256
  `c504f3262a901afd8e65a98c885297906a707e7cc579efbae32f866bd1c63807`
  with 426 lines and exactly 4 public declarations. A physically supported
  Definition-5.11 error class constructs a broad retained-tail witness at
  every shifted count. Hence empty carrier support implies that the complete
  zero-extended target aggregate is zero; no permutationwise vanishing is
  claimed.
- Adapted the old
  `Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary` to the
  current four-field local orbit boundary and exposed a reduced ambient
  constructor that derives the off-support aggregate field. The old marginal
  boundary and flattened actual-orbit summability remain explicit. No
  paper-root realized-range or coverage inhabitant is produced.
- Froze the updated
  `Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge.lean`
  at SHA-256
  `39ccd164535ffaf635022ff618051d5eb8b68846d961e4f90cb90d9694dc5de8`
  with 684 lines and exactly 15 public declarations and projections. Its new
  `Definition537PhysicalRegularTailPlacementAnchor.permutationEquivChosenNormalizedRepresentative`
  helper derives a finite carrier equivalence from the common factorial
  cardinality. It does not replace the dependent physically aligned
  equivalence field: composing an aligned equivalence with a swap of two
  unequal Remark-5.13 orbit values preserves cardinality but breaks the
  termwise physical equality.
- The integrated checkpoint passes a 9,144-job build, 488 umbrella imports,
  a 489-file trust audit, a 488-module/926-edge layer audit, 3,883
  axiom-audited declarations, and 6,036 blueprint declarations. The
  remaining envelope, marginal physical bridge, flattened summability,
  regular termwise identification, coverage, `FullFlow`, supported
  equation-(5.6), positivity, and Proposition 5.12 obligations remain
  visible.

## 2026-08-10 - Canonical marginal and graded-summability provenance

- Froze
  `Proposition512Equation538PhysicalActualErrorSourceTailMarginalProvenance.lean`
  at SHA-256
  `5faff2768a1ac449882d2307e19957fb4ce1c7a02323aeb3c3a871b56c56c0c3`
  with 339 lines and exactly 8 public declarations and projections: the
  normalized placement, normalized anchor, permutation-cardinality
  equivalence, three-field canonical residual boundary and its three
  projections, and `toBoundary`. Physical support constructs the placement
  and anchor mechanically. The generic cardinal equivalence is deliberately
  absent from the constructor because it does not encode physical alignment.
  The residual still requires `Faithful`, the aligned permutation transport,
  and the dependent source-integral-to-actual-tail-marginal identity indexed
  by that transport.
- Froze
  `Proposition512Equation539PhysicalActualErrorPaperRootSummabilityProvenance.lean`
  at SHA-256
  `99d22810a621cbc3623b4ca16282e7d22cb6e0a022a38cecb2b47db14dcf5df3`
  with 192 lines and exactly 2 public declarations. At the same `z`, direct
  Definition-5.11 upper-class summability yields the complete unsigned orbit
  through equation (5.34), and the assembly's actual-to-upper domination
  yields summability of the exact paper-root actual orbit. The smart
  constructor combines this with marginal provenance, so callers no longer
  pass flattened actual-orbit summability separately. Upper naturality,
  density invariance, upper integrability and class summability, the marginal
  physical boundary, actual class-first data, and all assembly inhabitants
  remain explicit. The proof is independent of the final source-to-orbit
  equality.
- Froze `Remark513Equation532UpperParticleCountGradedEnvelope.lean` at
  SHA-256
  `a7fb35be6a42380e9962490d1e349d1d6fab6a63ac082ec3f0cd4ee5b63a343a`
  with 180 lines and exactly 2 public theorems. The first gives the exact
  nonnegative sigma-fiber summability equivalence under intrinsic
  particle-line count. The second uses uniform bounds on every finite subsum
  in each count fiber to construct genuine fiber summability and bound its
  genuine `tsum`, then closes the count series with a summable envelope. No
  `Countable` or `Finite` quotient/fiber instance is assumed; the empty
  finite sum already implies envelope nonnegativity.
- Recorded the remaining analytic obstruction exactly. This module constructs
  no graded envelope, and the existing signed grand-canonical analytic
  particle-tail `n`-series has no proved reindexing or termwise comparison to
  the unsigned Definition-5.11 count fibers. The marginal aligned transport
  and dependent integral equality, paper-root assembly, regular termwise
  identification, coverage, `FullFlow`, supported equation (5.6), positivity,
  equation (5.15), and Proposition 5.12 remain explicit obligations.
- Registered the exact 12 new public names in the umbrella, declaration
  registry, and axiom audit. The final integrated checkpoint passes a
  9,147-job build, 491 umbrella imports, a 492-file trust audit, a
  491-module/931-edge layer audit, 3,895 axiom-audited declarations, and
  6,048 blueprint declarations.

## 2026-08-10 - Residual rigidity, physical transport, and finite-index reduction

- Froze
  `Proposition512Equation537Definition511TailResidualFaithfulnessRigidity.lean`
  at SHA-256
  `46365d5a838e7955bc5562ee33be89f0aa61e9baad678292ef8bffcbedcdbdd8`
  with 142 lines and exactly 2 public declarations:
  `Definition537PhysicalErrorTailPlacementAnchor.RootFixedLineAutomorphismRigid`
  and
  `Definition537PhysicalErrorTailPlacementAnchor.faithful_iff_rootFixedLineAutomorphismRigid`.
  The iff is exact in both directions: placement faithfulness is equivalent
  to every complete molecule-data automorphism fixing every root line
  pointwise acting trivially on every particle line. The result does not
  demand identity on atoms, ports, or edges and does not construct a rigidity
  inhabitant.
- Froze
  `Proposition512Equation538PhysicalActualErrorPermutationTransportProvenance.lean`
  at SHA-256
  `8a37292c06137bc66c4eb19537b7f6cb0332700ffaef5213eb44f0f4007deb1b`
  with 335 lines and exactly 6 public declarations and projections: the
  normalized permutation transport, the corresponding relabeled physical
  isomorphism, the aligned residual structure and its two projections, and
  `toCanonicalResidualBoundary`. Definition-5.11 equality supplies the
  molecule isomorphism, while equality of the complete normalized physical
  label sets supplies the termwise physical alignment. No arbitrary
  cardinality equivalence is used. The reduced residual contains only
  `Faithful` and the dependent source-integral-to-tail-marginal equality.
- Froze `Remark513Equation532UpperBoundedFiniteFibers.lean` at SHA-256
  `4fe1b111279f92d7432b2fbe1396727d9de76e8f9b50d0917ad79d32e7649c80`
  with 104 lines and exactly 2 public theorems. A uniform intrinsic
  particle-count bound and finite fixed-count fibers for counts up to that
  bound yield a finite total Definition-5.11 error quotient and therefore
  upper-class summability. The proof uses finite indexing rather than
  nonnegativity, a possibly nonsummable fiber `tsum`, positive `epsilon`, or
  the distinct signed Definition-4.8 analytic series.
- Recorded the remaining obstructions without new assumptions. Root-fixed
  line-automorphism rigidity is not inhabited. The aligned residual still
  needs the placement-specific coordinate identification, measure/Fubini,
  operator compatibility, and integrability composite. Definition 5.7 has
  not yet been converted into the uniform particle-count bound or finite
  normalized Definition-5.11 error-class fibers at each bounded count.
- Registered the exact 10 new public names in the umbrella, declaration
  registry, and axiom audit. The integrated checkpoint passes a 9,150-job
  build, 494 umbrella imports, a 495-file trust audit, a 494-module/935-edge
  layer audit, 3,905 axiom-audited declarations, and 6,058 blueprint
  declarations.

## 2026-08-10 - Exact head-tail Fubini and Definition-5.7 particle bound

- Froze `Proposition512Equation538ConfigurationHeadTailFubini.lean` at
  SHA-256
  `dcae7cfe6bbb73dc2ed8e274f571576c7b5b53005caf9f07fac5757640fbf997`
  with 182 lines and exactly 8 public declarations. The literal zero-based
  `q + k` configuration is measurably and measure-preservingly equivalent to
  its ordered `q`-head and `k`-tail blocks. Forward and inverse coordinate
  formulas are explicit, and the inverse is exactly the existing
  `configurationAppendEquiv`, so the theorem-facing endpoint uses
  `appendConfiguration head tail`.
- Proved the corresponding Bochner Fubini formula from one full-integrand
  `Integrable` premise. The outer integral is over the head coordinates and
  the inner integral is over the tail coordinates, with the unnormalized
  product phase volume and the order appearing in equation (5.38).
- Recorded the exact remaining analytic bridge. The generic contiguous split
  does not prove the placement-specific commuting square from a physical
  Definition-5.11 full-tail placement to the `q + k` coordinates, nor the
  operator compatibility and integrability transport required to inhabit the
  dependent source-to-tail-marginal equality.
- Froze
  `Remark513Equation532UpperDefinition57ParticleCountBound.lean` at SHA-256
  `503216381294728772088bb3503dbac7e679a227047a64f88a1a922bb7ba24b8`
  with 169 lines and exactly 2 public theorems:
  `definition537Definition511FErrorParticleCount_le` and
  `definition511FError_finite_of_particleCount_fibers`. The exact
  Definition-5.7 component-to-root injection, component-to-cluster bound, and
  cluster-to-particle-line bound prove
  `|M|_p <= s * Lambda * Lambda`; quotient induction gives the intrinsic
  Definition-5.11 class estimate.
- The existing bounded-fiber criterion now needs only finiteness of normalized
  fixed-count fibers through the proved bound. That finiteness remains
  uninhabited because normalized labels alone do not enumerate all finite raw
  molecule structures. No enumeration, finite quotient instance, or bridge
  to the distinct signed Definition-4.8 analytic series is assumed.
- Registered the exact 10 new public names in the umbrella, declaration
  registry, and axiom audit. The integrated checkpoint passes a 9,152-job
  build, 496 umbrella imports, a 497-file trust audit, a 496-module/937-edge
  layer audit, 3,915 axiom-audited declarations, and 6,068 blueprint
  declarations.

## 2026-08-10 - Physical normalized non-root Fubini

- Froze
  `Proposition512Equation538PhysicalFixedRootNonrootFubini.lean` at SHA-256
  `eaad5df5e3e056f6d193f4ddc1c0c5756697651c11564e661c9b1e9b196bd3cb`
  with 401 lines and exactly eight public declarations.  The physical
  normalized label of each non-root line gives its literal coordinate after
  the first `s` roots and constructs an exact equivalence with
  `Fin (lineCount-s)`.  Its configuration lift is measurable and preserves
  product phase volume; no arbitrary cardinal equivalence is used.
- Proved the fixed-root physical assembly square against the standard
  root/head finite coordinates.  Combining it with the committed contiguous
  head-tail theorem yields the equation-(5.38) non-root-outer,
  discarded-tail-inner integral from one full-integrand `Integrable` premise
  and one explicit pointwise operator/chart coherence premise.
- Recorded the remaining dependent application precisely: the ambient
  arithmetic cast, strict retained quotient-class equality, sector/source
  operator coherence, and source-integrand integrability.  The theorem does
  not infer coverage, `FullFlow`, equation (5.6), or orbit constancy.
- Registered the exact eight public names in the umbrella, declaration
  registry, and axiom audit.  The integrated checkpoint passes a 9,153-job
  build, 497 umbrella imports, a 498-file trust audit, a 497-module/939-edge
  layer audit, 3,923 axiom-audited declarations, and 6,076 blueprint
  declarations.

## 2026-08-10 - Definition-5.7 tail-residual faithfulness

- Froze
  `Proposition512Equation537Definition511TailResidualFaithfulnessProved.lean`
  at SHA-256
  `f2454c8072d2ed3bb9804bbcf0bc7da4b7569ee6bf8cb8cc0acad0962784e393`
  with 480 lines and exactly four public declarations.  All edge-order,
  path, atom, port, and generated-component machinery is private.
- Proved that fixing a well-formed particle line fixes its ordered edges,
  incident atoms, and both bottom ports at those atoms, and hence every line
  in the same complete molecule component.  The every-component-has-a-root
  clause of Definition 5.7 supplies a fixed line in every exact-error
  component and proves intrinsic root-fixed line rigidity.
- Used the previously committed exact rigidity iff only at the final step to
  prove every physical exact-error tail anchor `Faithful`.  No label
  normalization, factorial cardinality equivalence, orbit constancy, or
  coverage premise is used.  The dependent source-integral/operator identity
  remains explicit.
- Registered the exact four public names in the umbrella, declaration
  registry, and axiom audit.  The integrated checkpoint passes a 9,154-job
  build, 498 umbrella imports, a 499-file trust audit, a 498-module/940-edge
  layer audit, 3,927 axiom-audited declarations, and 6,080 blueprint
  declarations.

## 2026-08-10 - One-field marginal residual and bounded finite codes

- Froze
  `Proposition512Equation538PhysicalActualErrorSourceTailMarginalFaithfulnessProved.lean`
  at SHA-256
  `032628860b53c8aaf2ce48308e2aa8c1e8178f4ddaf6fb07edc7cf5163054c8b`
  with 182 lines and one public smart constructor.  Proved exact-error anchor
  faithfulness fills the aligned residual's first field, so the original
  dependent integral equality under the constructed physical transport is
  its sole remaining input.  Private conversions reach both older boundary
  layers with no further premise.
- Froze `Remark513Equation532FixedCountNormalizationFinite.lean` at SHA-256
  `8e6b90a900492be13762058a95ff11057d13383f4fffad625d692da94b476e10`
  with 89 lines and two public declarations.  Normalized exact representatives
  cover each fixed-count Definition-5.11 quotient fiber without defining a
  quotient-wide representative choice, so their finiteness transfers.
- Froze `Remark513Equation532BoundedRawIncidenceFiniteCode.lean` at SHA-256
  `957b81e025c3f17603e98c97e6cee571e07d97919f22849a8dcb5817de203ccd`
  with 197 lines and two public declarations.  Simultaneous bounds on the five
  raw carrier counts give a finite code for every one of the six functional
  incidence fields and hence a finite raw-incidence family.
- Recorded the exact residuals.  The marginal side still needs the dependent
  integral/operator identity.  The fixed-count side still needs exact-error
  carrier-count bounds, layer/initial-link/label codes, and in particular the
  unproved sufficient local C-atom/recollision upper-bound criterion.
- Registered the exact five public names in the umbrella, declaration
  registry, and axiom audit.  The integrated checkpoint passes a 9,157-job
  build, 501 umbrella imports, a 502-file trust audit, a 501-module/945-edge
  layer audit, 3,932 axiom-audited declarations, and 6,085 blueprint
  declarations.

## 2026-08-10 - Canonical source-built actual marginal Fubini

- Froze
  `Proposition512Equation538PhysicalActualErrorSourceTailMarginalFubini.lean`
  at SHA-256
  `77a14467b9e09470fd201055c825093034c50ec207f20c42c48ec2b9305edcff`
  with 1,308 lines and exactly four public declarations.  Arithmetic,
  quotient, configuration, and evaluation transport helpers are private.
- Proved the pointwise equality between the genuine normalized-placement
  source integrand and the actual tail integrand of the canonical sector
  family built from the same ambient source.  The proof preserves the exact
  particle-count casts, strict retained quotient, physical operator, and
  root/head/tail chart.
- Applied physical non-root Fubini to obtain the placementwise marginal
  integral.  The existing integrated normalized-tail reindexing boundary
  already supplies every required source-term `Integrable` proof, so it now
  constructs both the aligned residual and the original source-tail marginal
  bridge with no new analytic premise.
- Kept the scope exact: arbitrary external sector families still need explicit
  coherence, and no coverage, `FullFlow`, equation (5.6), or orbit constancy
  is inferred.
- Registered the exact four public names in the umbrella, declaration
  registry, and axiom audit.  The integrated checkpoint passes a 9,158-job
  build, 502 umbrella imports, a 503-file trust audit, a 502-module/948-edge
  layer audit, 3,936 axiom-audited declarations, and 6,089 blueprint
  declarations.

## 2026-08-10 - Canonical actual bridge-family downstream

- Froze
  `Proposition512Equation538PhysicalActualErrorCanonicalBridgeDownstream.lean`
  at SHA-256
  `0e960c667b3a3a6eadb1964cf6218087c1c99c8c6c87e756e21fd928bf711c09`
  with 222 lines and exactly four public declarations.
- Constructed the canonical source-tail marginal bridge family from one
  integrated reindexing boundary for every Definition-5.11 class, physical
  support witness, and shifted tail count.  The existing finite placement
  theorem now gives the exact fixed-`k` finite permutation orbit.
- Combined that family with an existing strict physical post-`L1` Tonelli
  assembly to construct the fixed-class source-orbit boundary and prove the
  complete shifted-tail series identity.  The exact factorial weights and
  single root rescaling are inherited unchanged.
- Recorded the remaining boundary precisely.  The assembly still packages
  physical majorants, retained-lift Tonelli data, chart, tail integrability,
  and non-root integral--series interchange.  Paper-root realized support and
  `FullFlow` remain upstream, while global all-class flattening still needs
  orbit summability.
- Registered the exact four public names in the umbrella, declaration
  registry, and axiom audit.  The integrated checkpoint passes a 9,159-job
  build, 503 umbrella imports, a 504-file trust audit, a 503-module/950-edge
  layer audit, 3,940 axiom-audited declarations, and 6,093 blueprint
  declarations.

## 2026-08-10 - Bounded normalized finite code and C-atom reduction

- Froze
  `Remark513Equation532BoundedSingleLayerNormalizedFiniteCode.lean` at
  SHA-256
  `976d138d53d596c7e677816a93b32c88c419f72b6ee3977f4a312b472f96467a`
  with 391 lines, four public carrier abbreviations, and seven public
  theorems.
- Completed finite codes for single-layer dependent `LayerData`,
  `InitialLinkData`, and literal normalized injective labels over bounded raw
  incidence.  Together with the existing normalization surjection, these
  codes transfer normalized fixed-count exact-representative finiteness to
  the Definition-5.11 quotient fiber.
- Kept the remaining assumption explicit: the end-to-end theorem requires
  simultaneous uniform bounds on atom, edge, port, line, and link counts for
  every normalized fixed-count exact representative.  It does not infer a
  bounded family from pointwise finite carriers.
- Froze `Remark513Equation532Definition57CAtomRecollisionReduction.lean` at
  SHA-256
  `7478569b516087f51fc07d0dcf9513434b52c4fcf60fc178066ced8f87f79d53`
  with 169 lines, two public carrier abbreviations, and three public
  theorems.
- Reduced the target C-atom estimate to an equivalent finite incidence
  inequality and the particle--recollision identity to an equivalent exact
  bottom-branch double count.  A literal equivalence from retained-C-atom
  bottom branches to post-deletion bonds or cluster lines is sufficient for
  the bound, including the internally discharged C-empty case.
- Did not construct that equivalence.  The sole remaining local proof object
  is traversal-first existence and uniqueness together with exhaustivity of
  the bond-or-bottom-line classification.  Accordingly, neither the C-atom
  bound nor fixed-count quotient finiteness is recorded as unconditional.
- Registered the exact sixteen public names in the umbrella, declaration
  registry, and axiom audit.  The integrated checkpoint passes a 9,161-job
  build, 505 umbrella imports, a 506-file trust audit, a 505-module/953-edge
  layer audit, 3,956 axiom-audited declarations, and 6,109 blueprint
  declarations.

## 2026-08-10 - Fixed-count raw-count reduction

- Froze `Remark513Equation532FixedCountRawCountReduction.lean` at SHA-256
  `21234fbe21c708dbab39be71d205e4e14b1c6e885b6cf16b8b83ca9d1dbc39d9`
  with 270 lines and exactly two public theorems; all ten combinatorial and
  injection helpers are private.
- Proved that, at fixed particle count `p`, the exact-cluster forest and one
  collision-atom bound `B` imply the simultaneous raw bounds
  `atom <= B+p`, `edge <= 4*(B+p)+p`, `port <= 4*(B+p)`, `line <= p`, and
  `link <= choose (p+1) 2`.
- Fed those bounds into the committed normalized finite code to prove the
  Definition-5.11 fixed-count quotient fiber finite from one uniform
  collision-atom bound.  The bound remains an explicit premise; no local
  C-atom/recollision criterion is imported or claimed as proved.
- Registered the exact two public names in the umbrella, declaration
  registry, and axiom audit.  The integrated checkpoint passes a 9,162-job
  build, 506 umbrella imports, a 507-file trust audit, a 506-module/954-edge
  layer audit, 3,958 axiom-audited declarations, and 6,111 blueprint
  declarations.

## 2026-08-10 - Literal bottom branches and finite upper class sum

- Froze
  `Boltzmann/HardSphere/Remark513Equation532Definition57BottomBranchEquiv.lean`
  at 1,173 lines and SHA-256
  `87e628a2eadc92dc220b9b62927e51281952e0860af6b2c405404a0dfc5a37d5`.
  Its exact two-name public surface is
  `Boltzmann.HardSphere.definition57ExactClusterBottomBranchEquiv` and
  `Boltzmann.HardSphere.definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat`.
  The first is a literal equivalence using the oriented traversal, actual
  bottom ports, maximal O-segments, post-deletion bonds, and particle lines;
  it is not produced from a finite-cardinality equality.  The second closes
  the unconditional per-cluster bound
  `#C <= particleNumber + recollisionNumber.toNat`.
- Froze
  `Boltzmann/HardSphere/Remark513Equation532Definition57GlobalCollisionBound.lean`
  at 177 lines and SHA-256
  `7189735fddb4bed59bb9877478c7f3dabea6501bbe4c2abd3ff112fea696f57c`.
  Its sole public theorem,
  `Boltzmann.HardSphere.definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma`,
  gives each C atom its exact-cluster owner via its actual bottom port,
  identifies every owner fiber with the corresponding cluster C-atom subtype,
  and proves the uniform normalized-representative bound
  `collisionAtoms.card <= p * (Lambda + Gamma)`.
- Froze
  `Boltzmann/HardSphere/Remark513Equation532Definition511FiniteSummability.lean`
  at 77 lines and SHA-256
  `0bcbc43fd5a0a27b73e0fbc8c943e766364423def1546ac38db0b91aa788a53b`.
  Its exact three-name public surface is
  `Boltzmann.HardSphere.definition511FError_fixedParticleCount_finite`,
  `Boltzmann.HardSphere.definition511FError_finite`, and
  `Boltzmann.HardSphere.definition511FErrorEquation532UpperSummable`.
  These prove every fixed-particle-count Definition-5.11 fiber finite, the
  whole quotient finite using the paper particle-count cap, and fixed-`z`
  equation-(5.32) upper summability without an additional combinatorial
  premise.
- Strict `--trust=0 -DwarningAsError=true` checks passed for all three frozen
  modules, as did their targeted build, axiom audit, private-surface audit,
  trust audit, layer audit, whitespace check, and forbidden-shortcut scan.
  The integrated checkpoint passes a 9,165-job build, 509 umbrella imports,
  a 510-file trust audit, a 509-module/959-edge layer audit, 3,964
  axiom-audited declarations, and 6,117 blueprint declarations.
- The summability endpoint still requires the exact realizations, naturality,
  density evolution, density-invariance proof, integrable family, and fixed
  paper root.  This checkpoint does not supply those analytic or physical
  inputs and does not automatically construct equation (5.6), `FullFlow`, or
  Proposition 5.12.

## Frozen finite dependent-orbit adapters

- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootStrictFiniteSummabilityClosure.lean`
  at 180 lines and SHA-256
  `cd25a904de931f82576001cc87de18bcabc6d2172a57bbf46c7dc7daba7830bb`.
  Its exact two-name public surface is
  `Boltzmann.HardSphere.definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass`
  and
  `Boltzmann.HardSphere.definition512Equation533_of_strictPaperRootSourceBridges_finiteUpperClass`.
  Since the Definition-5.11 quotient and each dependent permutation fiber are
  finite, the global closure fills the flattened upper-orbit summability field
  with `Summable.of_finite`.  It now needs only the regular bridge, actual
  bridge, and upper integrable family.  The conditional equation-(5.33)
  theorem still retains equation (5.15), density covariance, regular
  integrability, upper naturality, and upper integrability.
- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalActualErrorPaperRootFiniteSummabilityProvenance.lean`
  at 79 lines and SHA-256
  `c0a6dc7a187e24d0c1994b6ccd101e0d411b65faf13d8d84fc66801bb8e8df82`.
  Its sole public constructor,
  `Boltzmann.HardSphere.definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit`,
  retains `classFirst` and the exact source-tail-marginal family and fills
  flattened actual-orbit summability internally.  It does not construct the
  supplied assembly, `FullFlow`, or coverage.
- Froze
  `Boltzmann/HardSphere/Proposition512PhysicalConcreteRecurrenceFiniteSummability.lean`
  at 96 lines and SHA-256
  `8b0df56ad05f616358f56acd6e84ccc7f6924e77cce8a2572c4b72d6c1d6d2a3`.
  Its sole public constructor is
  `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses`.
  It removes only the former all-roots upper summability premise and retains
  source assembly, equation (5.15), density covariance, regular and upper
  integrability, and upper naturality.
- All three frozen modules pass strict trust-zero, warnings-as-errors,
  targeted-build, permitted-axiom, private-surface, import-layer, and hygiene
  checks.  Proposition 5.12 remains conditional on its unchanged source,
  physical, and analytic inputs.  The integrated checkpoint passes a
  9,168-job build, 512 umbrella imports, a 513-file trust audit, a
  512-module/967-edge layer audit, 3,968 axiom-audited declarations, and 6,121
  blueprint declarations.

## Frozen generic actual source-orbit finite adapter

- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalGlobalActualErrorFiniteSummabilityProvenance.lean`
  at 82 lines and SHA-256
  `1f6d90de131bb03cd3fd8ee65ee7c4a5c8cc9776d3a9e5ec4dc81b87539c7d31`.
  Its sole public constructor is
  `Boltzmann.HardSphere.definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit`.
- The exact explicit inputs are the common
  `Definition538PhysicalIntegratedNormalizedTailReindexingBoundary` and a
  `Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary` for
  every Definition-5.11 error class, physical support, and tail count `k`.
  The constructor reuses the common reindexing boundary to build every
  fixed-class source-orbit bridge.
- The Definition-5.11 base and all dependent nonroot-permutation fibers are
  finite.  Consequently `Summable.of_finite` fills the global flattened
  actual-orbit summability field, with no upper-series or domination premise.
- The adapter does not construct the supplied post-`L1` assembly, `FullFlow`,
  placement coverage, or the regular orbit, and it does not make Proposition
  5.12 unconditional.  Strict and independent audits pass.  The integrated
  checkpoint passes a 9,169-job build, 513 umbrella imports, a 514-file trust
  audit, a 513-module/969-edge layer audit, 3,969 axiom-audited declarations,
  and 6,122 blueprint declarations.

## Frozen regular Definition-5.11 finiteness and orbit provenance

- Froze
  `Boltzmann/HardSphere/Remark513Equation532Definition511RegularFinite.lean`
  at 264 lines and SHA-256
  `901c3fb9aa54730a5addf50fef5278f0e936ce9c39573687a0430694f8bd90ee`.
  Its sole public theorem is
  `Boltzmann.HardSphere.definition511F_finite`; all nine supporting
  declarations are private.
- Proved every fixed-count regular quotient fiber finite by canonical
  normalization, the exact common cluster bounds, the exact cluster forest,
  the global collision-atom bound, and the generic bounded single-layer code.
  The root-component injection and the regular strict component bound give
  the global particle cap `s * Lambda * Lambda`.  No error saturation clause
  or additional positivity hypothesis is used.
- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalRegularFiniteSummabilityProvenance.lean`
  at 164 lines and SHA-256
  `1fcdbf16cf93c2965c7e1e1104a5b78df64a219d8576d190bd73322d75115265`.
  Its exact two-name public surface is
  `Boltzmann.HardSphere.Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary.of_finiteClasses`
  and
  `Boltzmann.HardSphere.Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_finiteClasses`.
- The generic adapter retains the normalized-tail reindexing boundary and all
  fixed-class source-orbit bridges.  The support-aware adapter retains
  `classFirst`, normalized-permutation transport, supported physical term
  equality, off-support vanishing, Penrose-series compatibility, and the
  integral--series interchange boundary.  Each fills only the corresponding
  flattened regular-orbit summability field by `Summable.of_finite`.
- The infinite tail-count `k` sums and all physical source, support,
  transport, integral, and interchange premises remain.  No third assembly
  API is added because the concrete source assembly already stores the
  generic global bridge.  Proposition 5.12 remains conditional.
- Both modules pass strict and independent checks.  The integrated checkpoint
  passes a 9,171-job build, 515 umbrella imports, a 516-file trust audit, a
  515-module/974-edge layer audit, 3,972 axiom-audited declarations, and 6,125
  blueprint declarations.

## Frozen pointwise, concrete-source, and high-level recurrence adapters

- Froze
  `Boltzmann/HardSphere/Proposition512Equation533PhysicalConcreteSourceFiniteSummability.lean`
  at 75 lines and SHA-256
  `9fea4fe838663ee1d43edee436d22bbf3aabd74927eecb17088dd09c5049d4b7`.
  Its sole public constructor is
  `Boltzmann.HardSphere.Definition512Equation533PhysicalConcreteSourceBoundary.of_finiteErrorClasses`.
  It fills only fixed-root upper-orbit summability and preserves equation
  (5.15), density covariance, regular integrability, upper naturality, and
  upper integrability.
- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalConcreteSourceOrbitFiniteSummabilityProvenance.lean`
  at 86 lines and SHA-256
  `2359b10f989c807deae60f1f2e24efef8d335e8f6b7b8f636cc55b28428e72ca`.
  Its sole public constructor is
  `Boltzmann.HardSphere.Definition539PhysicalConcreteSourceOrbitAssemblyBoundary.of_finiteClasses`.
  It retains the common reindexing, every regular class bridge, and the
  actual source-tail-marginal family for every error class, support, and
  tail count.
- Froze
  `Boltzmann/HardSphere/Proposition512PhysicalConcreteRecurrenceHighLevelFiniteSummability.lean`
  at 203 lines and SHA-256
  `018a027cc28b0f95d64c640b5efb9be30a577814bfc692a86cb926eea5da4c35`.
  Its exact three-name public surface is
  `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_equation529Factorized_permutationEquivariant_finiteErrorClasses`,
  `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_equation529ExactSectors_finiteErrorClasses`,
  and
  `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_canonicalBoundedExactSectors_finiteErrorClasses`.
- The high-level routes retain their factorized, sectorwise, or canonical
  equation-(5.29) data together with `sourceAssembly`, the exact
  equation-(5.15) and density provenance, regular integrability, upper
  naturality, and upper integrability.  They add no duplicate Proposition-
  5.12 endpoint.
- Across all five constructors, finite class--permutation carriers eliminate
  only outer dependent-orbit summability.  Infinite tail-count `k` analysis,
  classwise physical source provenance, `actualAssembly`, `FullFlow`,
  realization or placement coverage, and all remaining physical and analytic
  boundaries are unchanged.  Proposition 5.12 remains conditional.
- The integrated checkpoint passes a 9,174-job build, 518 umbrella imports,
  a 519-file trust audit, a 518-module/983-edge layer audit, 3,977
  axiom-audited declarations, and 6,130 blueprint declarations.

## Frozen source-coherent actual and uniform source-assembly provenance

- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalActualErrorPaperRootSourceCoherentFiniteSummabilityProvenance.lean`
  at 161 lines and SHA-256
  `15921f3af91c534b1308b481cd5906cba2d555c0d50015ba36301781e0f31865`.
  Its sole public constructor is
  `Boltzmann.HardSphere.definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_classFirst_finiteOrbit`;
  its two supporting declarations are private.
- The constructor's only explicit argument is the paper-root actual
  `classFirst` boundary.  The indexed post-`L1` assembly remains implicit and
  preserves `realizedSupport`, `paperRootMajorants`, `fullFlow`, the Tonelli
  bridge, realization chart, tail integrability, and nonroot
  integral--`tsum`.  The fixed-tail integrability stored by `classFirst`
  supplies the source-coherent Fubini input, while finite error classes fill
  the flattened actual-orbit summability field.
- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalConcreteSourceOrbitAssemblyFamily.lean`
  at 82 lines and SHA-256
  `a8fe27432c8d2c551afa5acf606ec0e8eb0b3d1a3a00d9a34ab751f50b17cdcc`.
  Its sole public constructor is
  `Boltzmann.HardSphere.definition539PhysicalConcreteSourceOrbitAssemblyFamily_of_sourceCoherentReindexing_finiteClasses`.
- The uniform family still requires `reindexing : ∀ z, ...` and
  `regularClassBridge : ∀ z definition511Class, ...`.  The actual marginal
  family and the regular and actual flattened-orbit summability fields are
  constructed internally.
- These modules do not construct either supplied assembly, `FullFlow`, the
  reindexing family, the regular bridge family, or realization or placement
  coverage.  Infinite tail-count summation and all remaining physical and
  analytic inputs persist.  Proposition 5.12 remains conditional.
- The integrated checkpoint passes a 9,176-job build, 520 umbrella imports,
  a 521-file trust audit, a 520-module/987-edge layer audit, 3,979
  axiom-audited declarations, and 6,132 blueprint declarations.

## 2026-08-11 - Actual provenance for the broad equation-(5.38) reindexing

- Froze
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalIntegratedNormalizedTailReindexingActualProvenance.lean`
  at 227 lines and SHA-256
  `e33bfff6d43baf99a2ec2f4b8b5fbf929bb83f6b0ac19f2988525d9ab12b95d1`.
  It has one public declaration and two private helpers.  The sole public API
  is
  `Boltzmann.HardSphere.Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual`.
- The constructor takes the existing `actualClassFirst` boundary and fills
  all three actual-side groups in the broad boundary.  It copies the
  fixed-tail actual integration fields on the identical retained carrier,
  extends support-conditional covariance to every actual class using empty
  unsupported placement fibers, and transports shifted product-norm
  summability to the ambient actual product by the exact lower-bound shift.
- Five regular broad inputs remain explicit: fixed-tail index countability,
  fixed-tail term integrability, fixed-tail integrated-norm summability,
  aggregate subset covariance, and ambient product-norm summability.  The
  existing realized regular class-first data do not imply these broad fields
  without placement coverage or an off-support termwise-zero bridge.
- Infinite tail-count `k` analysis and the remaining physical and analytic
  premises are unchanged.  No Proposition-5.12 statement is weakened or
  replaced, and Proposition 5.12 remains conditional.
- The integrated checkpoint passes a 9,177-job build, 521 umbrella imports,
  a 522-file trust audit, a 521-module/988-edge layer audit, 3,980
  axiom-audited declarations, and 6,133 blueprint declarations.

## 2026-08-11 - Broad regular finite carrier and realized provenance

- Froze
  `Boltzmann/HardSphere/Proposition512Equation537PhysicalRegularPairTailFinite.lean`
  at 580 lines and SHA-256
  `a47ed79aa8c846ea37e69c007d15f169fd4af06ebcd3dad4ba0b0b7f02ffa7a8`.
  It exposes exactly two theorems,
  `Boltzmann.HardSphere.definition537PhysicalRegularPairTailFiberIndex_finite`
  and
  `Boltzmann.HardSphere.definition510Equation526PhysicalRegularPairClass_finite`;
  its thirty-two helpers are private.
- The complete broad fixed-tail regular index is finite.  Existing finite
  Definition-5.11 classes, admissible tail subsets, and finite-permutation
  placement fibers combine with a new bounded finite code for the literal
  discarded one-layer C-molecule complement.  The strict physical regular
  pair-class result is obtained through the exact pair-to-tail equivalence,
  with no cardinality-only carrier replacement.
- Froze
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalPaperRootRealizedRegularBroadProvenance.lean`
  at 579 lines and SHA-256
  `84683f34a1edd7b45cfd8327e41412dc614e2d1024756e34232cf849a96c20e1`.
  It exposes three theorems and has four private helpers.  The exact public
  surface is
  `Boltzmann.HardSphere.definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized`,
  `Boltzmann.HardSphere.Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.regularCovariance`,
  and
  `Boltzmann.HardSphere.Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.regular_product_norm_summable`.
- The broad subset theorem is proved by canonical zero extension of the
  realized factorized placement series.  Unsupported broad placements vanish
  term by term; no placement coverage or cardinal transport is assumed.  The
  bridge lets the existing paper-root regular `classFirst` boundary supply
  broad regular covariance and ambient product-norm summability.
- R2 termwise `Integrable` and R3 fixed-tail integral-norm summability remain
  the next honest chain.  Finite fixed-tail carriers make summability
  combinatorial once the term family is available, but no closing constructor
  is claimed before production.  Infinite-`k` control, remaining physical
  inputs, and Proposition 5.12 remain conditional.
- Final integrated metrics are intentionally deferred for this source-only
  checkpoint.

## 2026-08-11 - Complete paper-root broad reindexing provenance

- Froze
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalPaperRootBroadReindexingProvenance.lean`
  at 187 lines and SHA-256
  `c2a9daa1af46b160219ad1d80a0b5f4fa05a9620f060b855a283e3ac06f3a060`.
  It has exactly two public declarations and two private helpers.  The public
  APIs are
  `Boltzmann.HardSphere.Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.regular_term_integrable`
  and
  `Boltzmann.HardSphere.Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRoot`.
- Broad term integrability is proved without coverage.  If the underlying
  broad regular pair lies in the exact paper-root forward range, the proof
  constructs the corresponding realized tail index and reuses
  `(regularClassFirst.integration n).term_integrable`.  Otherwise the
  canonical equation-(5.17) physical pair zero extension makes the entire
  term identically zero.
- The frozen finite broad fixed-tail carrier supplies countability and
  integral-norm summability via `Summable.of_finite`.  The earlier frozen
  broad-provenance module supplies regular covariance and ambient product-norm
  summability, and `of_paperRootActual` supplies every actual field.
  Therefore `regularClassFirst` plus `actualClassFirst` now constructs the
  complete broad integrated normalized-tail reindexing boundary with no
  additional premise.  The immediately preceding historical R2/R3 frontier
  is closed.
- Infinite-`k` control remains the summability already carried by the
  supplied class-first boundaries.  The physical provenance for
  `classFirst`, factorization, integration, `localOrbit`, and
  `actualClassFirst` remains supplied.  No placement coverage or cardinal
  transport is asserted.  The regular fixed-class bridge, source assembly,
  `FullFlow`, and Proposition 5.12 remain conditional.
- The integrated checkpoint passes a 9,180-job build, 524 umbrella imports,
  a 525-file trust audit, a 524-module/996-edge layer audit, 3,987
  axiom-audited declarations, and 6,140 blueprint declarations.

## 2026-08-11 - Direct paper-root broad physical-orbit assembly

- Froze
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootBroadOrbitAssembly.lean`
  at 242 lines and SHA-256
  `4b2a8d353f6fea3168dfee5fa96dcca468d083739b998cab8fb91c02f290a851`.
  It has one public theorem and one private helper.  The sole public API is
  `Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootClassFirst`.
- The theorem derives the complete broad normalized-tail reindexing boundary
  from `regularBridge.classFirst` and `actualClassFirst`.  It rewrites the
  broad regular class-first series through the ambient series and the original
  integrated regular source, then applies the support-aware source-to-post-`L1`
  theorem.  The conclusion retains the complete, generally nonconstant
  Remark-5.13 permutation orbit and the exact equation-(5.39) normalization.
- The actual branch constructs its canonical source-tail marginal family from
  the same broad boundary and the supplied physical actual-error Tonelli
  assembly.  Finite error classes supply actual flattened-orbit summability.
  Regular flattened-orbit summability remains carried by the supplied
  support-aware regular bridge.
- The result is the existing
  `Definition512Equation539PhysicalOrbitAssemblyBoundary`, with the literal
  source-derived actual-error orbit unchanged.  The generic regular
  fixed-class `classBridge` family is bypassed, and no duplicate
  equation-(5.33) wrapper is introduced.
- No placement coverage, cardinality-only carrier transport, or orbit
  constancy is inferred.  `regularBridge`, `actualClassFirst`, and
  `actualAssembly` remain supplied, together with their physical and analytic
  data.  Factorization, `FullFlow`, covariance, coordinate and realization
  bridges, Fubini and integral--series inputs, and the remaining
  Proposition-5.12 hypotheses are not constructed.  Proposition 5.12 remains
  conditional.
- The integrated checkpoint passes a 9,181-job build, 525 umbrella imports,
  a 526-file trust audit, a 525-module/1,001-edge layer audit, 3,988
  axiom-audited declarations, and 6,141 blueprint declarations.

## 2026-08-11 - Minimal equation-(5.33) consumer and actual-error adapters

- Froze
  `Boltzmann/HardSphere/Proposition512Equation533PhysicalOrbitAssemblyConsumer.lean`
  at 120 lines and SHA-256
  `7fbd184a634ff62278474c1b516511f3fc3942cbb2b3b8708f19cea8d814a1d9`.
  Its sole public API is
  `Boltzmann.HardSphere.Definition512Equation533PhysicalConcreteSourceBoundary.equation533_of_physicalOrbitAssembly`.
  It consumes exactly the existing
  `Definition512Equation539PhysicalOrbitAssemblyBoundary` and proves the
  unchanged equation-(5.33) equality and actual-error domination statement.
  This removes stronger concrete-source provenance from the consumer without
  weakening the target or adding a route-specific equation-(5.33) wrapper.
- Froze
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalPaperRootActualErrorFiniteClassFirst.lean`
  at 109 lines and SHA-256
  `e0ab3e58bcfced786feee2addf1ac6ca7619f9bffcba17864ea2d8a7a693cd9d`.
  It exposes
  `Boltzmann.HardSphere.definition537PhysicalActualErrorRetainedTailIndex_finite`
  and
  `Boltzmann.HardSphere.Definition538PhysicalPaperRootActualErrorClassFirstBoundary.of_termIntegrable`,
  with one private placement-fiber helper.  Literal fixed-`n` carrier
  finiteness derives countability and integral-norm summability.  The
  constructor still requires termwise `Integrable`, support-conditional
  covariance, and infinite class-by-tail shifted product-norm summability.
- Froze
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorPaperRootBroadTonelliAdapter.lean`
  at 497 lines and SHA-256
  `5b86cceb654f13b1917e8391ad9a013f102657609640d6317d3200bc6cb2224a`.
  Its two public APIs are
  `Boltzmann.HardSphere.Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary.of_paperRoot`
  and
  `Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootAssemblies`.
  It zero-extends the paper-root discarded blocks outside the exact forward
  range, reuses the supplied paper-root equation-(5.6) `FullFlow` identity,
  and constructs the generic actual Tonelli assembly and the existing
  physical equation-(5.39) orbit boundary.
- The Tonelli adapter retains an explicit duplicate-free `broadEnumeration`
  of each complete strict physical error-complement fiber and a supplied
  paper-root actual assembly.  The endpoint also retains the support-aware
  regular bridge and actual class-first boundary.  No broad/realized coverage,
  surjectivity, cardinality-only transport, Remark-5.13 orbit constancy, or
  new `FullFlow` premise is inferred.
- Fixed-`n` finiteness does not prove termwise actual integrability or the
  infinite-`k` estimate.  The regular support bridge's remaining physical
  alignment and analytic fields, the remaining physical and analytic
  boundaries, and Proposition 5.12 stay conditional.
- The integrated checkpoint passes a 9,184-job build, 528 umbrella imports,
  a 529-file trust audit, a 528-module/1,006-edge layer audit, 3,993
  axiom-audited declarations, and 6,146 blueprint declarations.

## 2026-08-11 - Broad actual-error complement finiteness and adapter supersession

- Refroze
  `Boltzmann/HardSphere/Proposition512Equation537PhysicalRegularPairTailFinite.lean`
  at 733 lines and SHA-256
  `575e1c5f527a6c502584ac0737ded8ad65bc6e8356acd083449dab93bc7b4a60`.
  It has three public theorems and thirty-eight private helpers.  Its sole new
  public API is
  `Boltzmann.HardSphere.definition510Equation517PhysicalErrorDiscardedComplementFiber_finite`.
  The theorem proves unconditional finiteness of the exact broad strict
  physical actual-error discarded-complement fiber.  It reuses the existing
  private anchored-discarded finite code and adds only private error
  representative, pair, and quotient-surjection helpers.  The two public
  regular finite APIs are unchanged.
- Refroze
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorPaperRootBroadTonelliAdapter.lean`
  at 521 lines and SHA-256
  `da9dd8425474e242c8d8a89e7d319155d501efdcede41276b147ce389f57b000`.
  It still has exactly two public APIs and now has nine private helpers.  This
  supersedes the earlier 497-line SHA-256
  `5b86cceb654f13b1917e8391ad9a013f102657609640d6317d3200bc6cb2224a`:
  `Boltzmann.HardSphere.Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary.of_paperRoot`
  and
  `Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootAssemblies`
  no longer take an explicit `broadEnumeration` argument.
- The adapter privately applies `Fintype.ofFinite` to the new exact broad
  fiber theorem and stores the resulting `Fin card ≃` literal-fiber
  equivalence in `Definition55FiniteEnumeration`.  The existing private
  majorant and sector helpers, zero extension, equation-(5.6) identity, and
  equation-(5.39) target are unchanged.
- This is not an enumeration transported from the realized paper-root fiber,
  a realized-to-broad coverage claim, or a cardinality-only substitute for a
  different carrier.  The paper-root actual assembly, actual class-first
  boundary, support-aware regular bridge, termwise actual integrability,
  infinite-`k` summability, remaining physical and analytic boundaries, and
  Proposition 5.12 remain conditional.
- The refrozen checkpoint passes a 9,184-job build, 528 umbrella imports, a
  529-file trust audit, a 528-module/1,007-edge layer audit, 3,994
  axiom-audited declarations, and 6,147 blueprint declarations.

## 2026-08-11 - Fixed-head actual-error integrability and canonical regular transport

- Added
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalPaperRootActualErrorTailSliceIntegrability.lean`,
  frozen at 184 lines and SHA-256
  `53aeca550f2f28a1a8cc2421b5bde2916f86260b3934f59fea82c51827257855`.
  It exposes one public theorem,
  `Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalPlacement_tailSlice_integrable_of_paperRoot`,
  and has two private helpers.  The theorem transfers the paper-root
  assembly's discarded-tail integrability to the exact literal physical
  source-tail term for every supported class, normalized-anchor permutation,
  discarded count, and fixed nonroot head.
- The result is strictly slice-wise.  It does not prove joint full-tail
  `Integrable` and does not cover arbitrary admissible subsets or placements.
  Pages 48--49 of the locked paper exchange summations and invoke Proposition
  4.5(4) `L1` invariance; they do not infer joint norm control from a signed
  integrated marginal.  The exact remaining inputs are a joint
  nonroot-times-discarded norm bound, normally through a nonnegative Tonelli
  majorant, and termwise root-fixed normalization covariance for the
  operator, previous signed density, and configuration coordinates.
- Added
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalRegularCanonicalNormalizationTransportProvenance.lean`,
  frozen at 279 lines and SHA-256
  `0460da3fe35c4b32b3f5e2b5778647237f9283a864548c1f7111799cc934c174`.
  It exposes two public definitions and has eight private helpers.
  `Boltzmann.HardSphere.regularCanonicalNormalizationPermutationTransport`
  uses canonical anchor normalization, exact Definition-5.11 class equality,
  a Definition-3.3 isomorphism, and equality of complete normalized
  physical-label sets.  The resulting nonroot-permutation equivalence is not
  chosen from equality of finite cardinalities.
- The constructor
  `Boltzmann.HardSphere.Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_canonicalNormalization_finiteClasses`
  removes only the explicit indexing-equivalence and flattened-target
  summability inputs.  It passes through the class-first boundary and all
  four residual groups unchanged: supported placement physical equality,
  off-support target zero, Penrose `tsum` compatibility, and
  permutationwise integral--`tsum` interchange.
- Joint actual-error `L1`, termwise normalization covariance, the four
  support-aware regular residual groups, remaining physical and analytic
  boundaries, and Proposition 5.12 remain conditional.
- The integrated checkpoint passes a 9,186-job build, 530 umbrella imports,
  a 531-file trust audit, a 530-module/1,011-edge layer audit, 3,997
  axiom-audited declarations, and 6,150 blueprint declarations.

## 2026-08-11 - Canonical actual-error joint-L1 endpoint

- Added
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalPaperRootActualErrorCanonicalJointL1.lean`,
  frozen at 276 lines and SHA-256
  `af9619fedcd05fc2474d747e93f5077e3f22bc8bb6d2b05c333aa044e341396b`.
  It exposes one public theorem,
  `Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalPlacement_fullTail_integrable_of_jointMeasurable_normMarginal`,
  and has three private helpers.
- The theorem keeps the literal
  `Configuration d (|M|_p - s) × Configuration d k` product and product
  phase volume.  The committed fixed-head theorem automatically supplies
  every discarded-tail slice.  Joint `AEStronglyMeasurable` and
  `Integrable` for the exact nonnegative marginal
  `head ↦ ∫ tail, ‖sourceTerm (append head tail)‖` are the remaining
  explicit inputs.  Product integrability and the exact measure-preserving
  head-tail equivalence then yield the canonical full-tail `Integrable`
  conclusion.
- An integrable signed marginal is not used as norm control, since
  cancellation does not bound the integral of the norm.  Slice measurability
  also does not imply joint product measurability.
- The result is canonical-only.  Arbitrary admissible subsets and placements
  still require termwise root-fixed normalization covariance.  Infinite-`k`
  control, remaining physical and analytic boundaries, and Proposition 5.12
  remain conditional.
- The integrated checkpoint passes a 9,187-job build, 531 umbrella imports,
  a 532-file trust audit, a 531-module/1,012-edge layer audit, 3,998
  axiom-audited declarations, and 6,151 blueprint declarations.

## 2026-08-11 - Actual-error arbitrary-placement full-tail transport boundary

- Added
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorFullTailNormalizationTransport.lean`,
  frozen at 290 lines and SHA-256
  `cb9e227634b1decd1e2e0df147a977610405b51efb887d09375544238e552f72`.
  It has one direct import, two public declarations, and no private
  declarations: the structure
  `Boltzmann.HardSphere.Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary`
  and the theorem
  `Boltzmann.HardSphere.Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary.arbitraryPlacement_fullTail_integrable_of_canonicalJointL1`.
- The supplied residual records an explicit non-cardinality-derived
  permutation of the complete tail carrier, its exact arbitrary-to-normalized
  subset map, and a Definition-3.3 placement isomorphism.  The isomorphism's
  inherited root law preserves root labels, while a separate pointwise field
  aligns every nonroot label with the same ambient permutation.  Literal
  almost-everywhere covariance is retained as an explicit field.
- From the canonical joint-`L1` theorem and this covariance, the public
  theorem obtains integrability after relabeling and then uses exact
  measure-preserving configuration relabeling to conclude `Integrable` for
  the original arbitrary honest placement.
- The residual itself is not constructed.  Its subset map, placement
  isomorphism, and tail-label law are physical provenance fields even though
  they are not consumed by the final analytic proof.  Canonical joint
  `AEStronglyMeasurable` and nonnegative norm-marginal integrability remain
  supplied inputs.
- Concrete operator and previous-density covariance, a high-level
  constructor covering all honest placements, infinite-`k` control, the
  remaining physical and analytic boundaries, and Proposition 5.12 remain
  conditional.
- The integrated checkpoint passes a 9,188-job build, 532 umbrella imports,
  a 533-file trust audit, a 532-module/1,013-edge layer audit, 4,000
  axiom-audited declarations, and 6,153 blueprint declarations.

## 2026-08-11 - All-placement actual class-first and regular supported reductions

- Added
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorAllPlacementClassFirst.lean`,
  frozen at 183 lines and SHA-256
  `af63474c9a7eeef9dc2f404ddc702b551fe0a6a935d045426eac9099ae4f361d`.
  It has two direct imports, one public declaration, and no private
  declarations.  Its API is
  `Boltzmann.HardSphere.Definition538PhysicalPaperRootActualErrorClassFirstBoundary.of_paperRoot_canonicalJointL1_fullTailNormalization`.
- For an arbitrary ambient tail count `n`, the theorem sets
  `q = |M|ₚ - s` for the represented actual-error class, obtains `q ≤ n`
  from the honest admissible subset, and dependently substitutes
  `n = q + k`.  This transports the subset, placement, configuration
  carrier, and literal source term together.  The placement itself yields
  physical class support, and `residual.canonicalPermutation` selects the
  matching canonical joint inputs.  The existing finite fixed-`n`
  `of_termIntegrable` route then supplies countability and integrated-norm
  summability for that carrier.
- Canonical joint `canonicalJointMeasurable` and
  `canonicalNormMarginalIntegrable`, the all-placement
  `normalizationResidual` family, support-conditional `covariance`, and
  infinite shifted `shiftedProductNormSummable` remain
  explicit inputs.  The module constructs none of the normalization
  residuals, the covariance theorem, or the infinite-`k` estimate.
- Added
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootRegularSupportedPlacementReduction.lean`,
  frozen at 495 lines and SHA-256
  `8031517e8c9407112f8703da5554ff0ccd71dc03cb8a4b5c0422a41c59828953`.
  It has two direct imports, two public declarations, and eight private
  helpers.  The APIs are
  `Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary`
  and
  `Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary.to_supportedPlacementFullTail_eq_nonrootPhysical`.
- The regular boundary reduces one monolithic supported-placement equality
  to exactly two residuals: `source_pointwise`, the pointwise coherence
  between the factorized source and the canonical-charted Penrose
  expression, and `target_tailIntegral_interchange`, commutation of the
  fixed-`k` Penrose expression with the tail integral.  Existing
  class-first integration supplies `Integrable`; exact head-tail Fubini,
  the normalized nonroot chart, and product-volume transport are automatic.
  No retained-lift or continuity theorem is constructed, and no cardinal
  replacement, orbit constancy, or aggregate cancellation is used.
- The two local regular residuals, the higher off-support and infinite-sum
  interfaces, concrete actual-error normalization covariance, infinite-`k`
  control, the remaining physical and analytic boundaries, and Proposition
  5.12 remain conditional.
- The integrated checkpoint passes a 9,190-job build, 534 umbrella imports,
  a 535-file trust audit, a 534-module/1,017-edge layer audit, 4,003
  axiom-audited declarations, and 6,156 blueprint declarations.

## 2026-08-11 - Concrete Penrose integral interchange and source-order audit

- Added
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalRegularPenroseIntegralInterchange.lean`,
  frozen at 150 lines and SHA-256
  `93c27653a629c41bcd6d777c91981f4b62741724c5839b671ce4d4114cbf7b90`.
  It has three direct imports, one public theorem, and one private helper.
  The exact API is
  `Boltzmann.HardSphere.Definition510Equation529CarrierExactFactorizedRealization.integral_chartedArtificialPenroseOperator_eq_of_supportInjective`.
- The theorem treats only the concrete factorized equation-(5.29)
  `realization.toPresentation.artificialPenroseOperator`.  Its two explicit
  provenance inputs say that the truncated multiplier is the associated
  molecule indicator and that the associated prescribed flow is injective
  on the indicator's support.  The existing one-active-preimage unsigned-
  operator theorem then proves commutation with an arbitrary parameter
  integral, also after normalized-chart conjugation.  No continuity or
  integrability premise, hidden `L1` or Fubini step, cardinality replacement,
  or orbit constancy is introduced.  The theorem does not cover an arbitrary
  algebraic `Module.End` or an arbitrary carrier-exact Penrose family.
- Audited the locked paper's order of reasoning.  Proposition 4.5(4), on PDF
  page 35, is integral preservation.  On pages 48--49 the proof first changes
  summation order to obtain equation (5.38), then applies `L1` invariance to
  its parenthesized discarded-tail integral.  It never obtains pointwise
  removal of the complementary flow.  Therefore the earlier supported
  reduction's `source_pointwise` field cannot be closed from the paper's
  equation-(5.6)/`L1` chain.
- The corrected regular route is integrated: construct a placement-local
  full-flow bridge, identify the full-ambient retained lift with the concrete
  normalized-chart Penrose operator, apply the fixed-retained `L1` theorem
  with its explicit analytic premises, and then use the new fixed-`k`
  integral interchange.
- The ignored
  `tmp/ActualNormalizationResidualConstructionScratch.lean` is frozen at
  1,047 lines and SHA-256
  `ea7937a619390d398603679f32bd7eb8c6320e32cf997bbb1b922b09fd3155fc`.
  It passes strict warning-as-error, trust-zero, and permitted-axiom checks.
  It constructs the placement-generated physical transport, subset and label
  laws, root-fixed configuration equivalence, and previous signed-density
  covariance.  The previous multi-field full-tail normalization residual is
  reduced to exact retained-operator conjugacy along that generated
  transport, and the scratch then reconstructs the committed residual and
  all-placement class-first boundary.
- Production of the actual normalization constructor is deferred.  Future
  work must preserve the single generated-transport operator conjugacy and
  must not retreat to supplied independent residual fields or require a
  stronger covariance premise quantified over every permutation `σ`.
- The integrated regular source bridge, construction of both concrete
  equation-(5.29) provenance inputs, actual-error operator conjugacy,
  infinite-`k` bounds, remaining physical and analytic interfaces, and
  Proposition 5.12 remain conditional.
- With the canonical permutation fixed to the identity, this is precisely a
  reduction of the five remaining supplied residual fields: four exact
  transport fields are constructed, and the fifth is reduced to the one
  generated-transport retained-operator conjugacy.
- The final integrated checkpoint passes a 9,191-job build, 535 umbrella
  imports, a 536-file trust audit, a 535-module/1,020-internal-edge layer
  audit, 4,004 axiom-audited declarations using only `Classical.choice`,
  `Quot.sound`, and `propext`, 6,157 blueprint declarations, the English
  check on 15 files, and the documentation-link check on 15 files and 10
  local links.

## 2026-08-11 - Production actual-error normalization residual provenance

- Added
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorNormalizationResidualProvenance.lean`,
  frozen at 937 lines, 47,274 bytes, and SHA-256
  `e626dda3b9d5e9584e906fb1390a8c83298e53c2d9921931237eafb5a11f1c51`.
  It has two direct imports, three public declarations, and twenty private
  helpers.
- The exact public APIs are
  `Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalNormalizationTransport`,
  `Boltzmann.HardSphere.Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary`,
  and
  `Boltzmann.HardSphere.Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary.toFullTailNormalizationResidualBoundary`.
- For an honest actual-error placement, the first API constructs the exact
  source-to-canonical Definition-3.3 isomorphism.  Its physical nonroot-label
  correspondence gives a literal subtype equivalence, which
  `Equiv.extendSubtype` extends to the ambient tail permutation.  This is not
  selected from equality of finite cardinalities.  The canonical
  permutation is definitionally `1`, and a `PLift` retains the exact subset
  image and pointwise tail-label proofs in the public result.
- The new residual boundary has only the retained actual-error operator
  conjugacy field along that generated transport.  It neither quantifies
  over every permutation nor restores the former independently supplied
  multi-field package.  With explicit previous-sector permutation
  invariance and positive/signed compatibility, the constructor derives
  previous signed-density invariance and fills the committed
  `Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary`.
- The operator conjugacy remains supplied and is not deduced from the
  paper's aggregate source identity or signed cancellation.  Canonical joint
  measurability, nonnegative norm-marginal integrability, downstream
  class-first covariance and infinite-`k` control, the integrated regular
  `FullFlow`/retained-lift route, and Proposition 5.12 remain conditional.
- The ignored `tmp/ActualNormalizationResidualConstructionScratch.lean`
  checkpoint at SHA-256
  `ea7937a619390d398603679f32bd7eb8c6320e32cf997bbb1b922b09fd3155fc`
  is superseded by the production module above.
- The final integrated checkpoint passes a 9,192-job build, 536 umbrella
  imports, a 537-file trust audit, a 536-module/1,022-internal-edge layer
  audit, 4,007 axiom-audited declarations using only `Classical.choice`,
  `Quot.sound`, and `propext`, 6,160 blueprint declarations, the English
  check on 15 files, and the documentation-link check on 15 files and 10
  local links.

## 2026-08-11 - Integrated regular supported-placement reduction

- Added
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootRegularIntegratedSupportedPlacement.lean`,
  frozen at 262 lines and SHA-256
  `489f5254433fafed8a05fcee0bd86e837fa5d63dd96106a72a972a894502067c`.
  It has two direct imports, one public structure, one public theorem, and one
  private helper.
- The exact public APIs are
  `Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary`
  and
  `Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary.to_supportedPlacementFullTail_eq_nonrootPhysical`.
- The boundary replaces the invalid pointwise complementary-flow-removal
  premise with one integrated source seam.  The seam packages the exact
  paper-ordered placement-local equation-(5.6) `FullFlow`, fixed-retained
  `L1`, full-tail split/volume transport, and retained-lift/normalized-chart
  coherence obligation.
- The two remaining fields are the concrete equation-(5.29) provenance
  facts `truncated_eq` and `supportInjective`.  The reduction theorem uses
  them to commute the inner fixed-`k` tail integral automatically and obtains
  the literal unweighted supported-placement equality.
- No factorial, finite-cardinality surrogate, orbit-constancy premise, or
  aggregate cancellation appears.  The theorem covers only supported
  placements and makes no off-support claim.
- Recorded the independent actual-error obstruction in the ignored 156-line
  `tmp/ActualRetainedOperatorComplementFiberCovarianceScratch.lean`, frozen
  at SHA-256
  `ec7793b3346b07b0ae7465d082f1ba55b2f123c2c1f37784b61c78b234a9f609`.
  Its exact lower seam is an equivalence of the two genuine
  discarded-complement fibers plus conjugacy of each corresponding strict
  physical error-pair operator; exact `tsum` reindexing then yields retained
  actual-error operator conjugacy.
- The scratch is not production code.  Existing equation-(5.17) source
  naturality does not construct the required fiber equivalence or pair
  conjugacy.
- Analytic construction of the integrated seam, off-support regular control,
  Penrose/infinite-`tsum` interchange, infinite-`k` estimates, and
  Proposition 5.12 remain conditional.
- The final integrated checkpoint passes a 9,193-job build, 537 umbrella
  imports, a 538-file trust audit, a 537-module/1,024-internal-edge layer
  audit, 4,009 axiom-audited declarations using only `Classical.choice`,
  `Quot.sound`, and `propext`, 6,162 blueprint declarations, the English
  check on 15 files, and the documentation-link check on 15 files and 10
  local links.
## 2026-08-11 - Paper-ordered integrated FullFlow/L1 construction

- Added
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootRegularIntegratedFlowDecomposition.lean`,
  frozen at 349 lines and SHA-256
  `668f585d4dd21c296a4b427fdc08ac8b796df60f24e173cce6a85232e132264f`.
  It has one direct import, one public structure, one public theorem, and one
  private helper.
- The decomposition records the paper order as
  (A) `sourceIntegral_eq_iteratedChartedComplementFlow`, the exact iterated
  normalized Penrose expression before complementary-flow removal, and
  (B) `complementFlowTailIntegral_eq_unflowed`, the fixed-retained
  tail-integral identity for every retained configuration.  Its theorem
  commutes the concrete equation-(5.29) operator with the tail integral on
  both sides of (B) and constructs the existing supported-placement
  boundary without a pointwise flow-removal premise.
- Added
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootRegularIntegratedFullFlowL1Constructor.lean`,
  frozen at 612 lines and SHA-256
  `47e4efad7b1888a758054a76bb78812929293374ab29930fa26acb9ed40352be`.
  It has three direct imports, one public structure, one public theorem, and
  two private helpers.
- Its boundary has exactly fourteen fields: `truncated_eq`,
  `supportInjective`, `fullFlow`, `ambient`, `fullTailChart`,
  `fullTailChart_measurePreserving`, `source_coordinate`, `retainedLift`,
  `tailChart`, `tailChart_measurePreserving`, `retainedChart`,
  `merge_eq_ambient`, `slice_integrable`, and `density_coherence`.  The
  constructor uses the class-first source integrability and the exact
  full-tail chart for product Fubini, constructs (A), applies
  fixed-retained Proposition 4.5(4) to construct (B), and then invokes the
  decomposition theorem.
- Added
  `Boltzmann/HardSphere/ExactPenroseEquation529PhysicalFrozenComplementPresentation.lean`,
  frozen at 120 lines and SHA-256
  `d28f64c90d66f136c88a4871ea073faed4e0fc8176ddc84e19df15fbb37d3322`.
  It has one direct import, one public theorem, and no private declaration.
- The theorem
  `Boltzmann.HardSphere.Definition510Equation529RetainedBoundary.toBoundedCarrierExactPresentationAt_artificialPenroseOperator_eq_ambient_frozenComplement`
  is quantified over an arbitrary retained boundary, locality witness,
  ambient `f`, and ambient `z0`.  The bounded local operator acts on the
  restriction of `f` to the fiber with the complement of `z0`, is evaluated
  at the retained chart of `z0`, and equals the ambient retained-boundary
  artificial Penrose operator at `z0`.  This exact direction generalizes the
  zero-complement section but does not identify a class-first or global
  Penrose family.
- Remaining seam (a) is the arbitrary-input, arbitrary-point equality from
  `classFirst.penroseBlock` to the selected retained boundary's ambient
  artificial Penrose operator.  Remaining seam (b) is the componentwise
  carrier/molecule, transport, truncated-factor, allowed-prime-factor,
  normalized-chart, and ambient-merge identification from the local bounded
  presentation to the target component of
  `CarrierExactFactorizedRealization.toPresentation`.  Equation (5.15) does
  not construct either seam.
- The current result remains a fixed-`k`, supported-placement result.
  Off-support regular control, Penrose/infinite-`tsum` interchange,
  infinite-`k` control, and Proposition 5.12 remain conditional.

## 2026-08-11 - Final integrated verification checkpoint

- The final integrated checkpoint passes a 9,196-job build, 540 umbrella
  imports, a 541-file trust audit, a 540-module/1,028-internal-edge layer
  audit, 4,014 axiom-audited declarations using only `Classical.choice`,
  `Quot.sound`, and `propext`, 6,167 blueprint declarations, the English
  check on 15 files, and the documentation-link check on 15 files and 10
  local links.
- The unstaged verification run passed gates 1 through 9.  Gate 10 failed
  only because the expected generated umbrella and blueprint changes were
  not yet staged; this is a staging-state failure, not a failure of the
  preceding build or audits.  The final staged verification remains to be
  run.
- The subsequent staged verification passed all ten gates with the same
  integrated metrics above.

## 2026-08-11 - Integrated FullFlow/L1 support bridge and direct equation-(5.39) endpoint

- Added
  `Boltzmann/HardSphere/Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1SupportBridge.lean`,
  frozen at 177 lines and SHA-256
  `35c681e467082967f96be21308079ab24d7e38a9e5a123308137ab26e5f2df80`.
  It has two direct imports and two public endpoints.
- The endpoint
  `Boltzmann.HardSphere.Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_integratedFullFlowL1_canonicalNormalization_finiteClasses`
  builds the realized regular support bridge from a per-supported-placement
  `Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary`.
  The existing provenance constructor automatically supplies canonical
  normalization transport and finite flattened-orbit summability.
- The endpoint
  `Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_integratedFullFlowL1_paperRootClassFirst`
  constructs that bridge internally and combines it with the existing
  `actualClassFirst` boundary and implicit actual assembly to produce the
  literal equation-(5.39) physical orbit-assembly boundary.
- The remaining explicit regular residuals are
  `targetK_eq_zero_of_not_realizedSupport`, classwise `penrose_tsum`, and
  permutationwise `integralTsumBoundary`.  No coverage, cardinality
  surrogate, orbit constancy, aggregate cancellation, or pointwise
  complementary-flow removal is introduced.
- Recorded seam (a) in the ignored 190-line
  `tmp/PenroseBlockRetainedBoundarySeamScratch.lean`, frozen at SHA-256
  `3f810a92d6b0fa54eb7d25e1bb005ff3e3a1346c037a01f8a5ac4eb28ed6b1ab`.
  It isolates the missing all-input, all-point identity between the
  class-first block and one concrete retained ambient equation-(5.29)
  operator; the existing factorization equations cannot determine it.
- Recorded seam (b) in the ignored 66-line
  `tmp/LocalGlobalPresentationSeamScratch.lean`, frozen at SHA-256
  `111705e42190bc906fa09c7abd4fd460742d562786c552bf63480108fddc7ddd`.
  It reduces local/global artificial-Penrose equality to exact transport,
  truncated-multiplier, and allowed-prime-multiplier component laws.  The
  current APIs do not construct those laws.
- Both seam files remain ignored obstruction records and were not promoted
  to production declarations.

## 2026-08-11 - Final integrated verification checkpoint

- The integrated checkpoint passes a 9,197-job build, 541 umbrella imports,
  a 542-file trust audit, a 541-module/1,030-internal-edge layer audit, 4,016
  axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
  and `propext`, 6,169 blueprint declarations, the English check on 15 files,
  and the documentation-link check on 15 files and 10 local links.
- Verification gates 1 through 9 passed.  Gate 10 reported only the expected
  diff because the integrated generated files had not yet been staged.  The
  final staged rerun remains pending.

### Staged verification closure

- On the exact nine-path staged index, `scripts/verify.sh` passed all ten
  gates with exit code 0 and the same counts recorded above.  Gate 10's
  cleanliness check passed.  This result supersedes the pending-staged-rerun
  status above.

## 2026-08-11 - Concrete Penrose compatibility and majorant reduction

- Added
  `Proposition512Equation539PhysicalRegularConcretePenroseTsum.lean`, frozen
  at 259 lines and SHA-256
  `c574f0209f9e309df8f2c25c9bf7258302c106865b11d707cdedb85425017ebe`.
  It has two direct imports, one public theorem, and three private helpers;
  strict compilation and the 8,846-job target build pass.
- Proved
  `Definition510Equation529CarrierExactFactorizedRealization.definition539RegularPostL1OrbitPenroseTsumCompatibility_of_finiteFiber`.
  The legacy concrete transport supplies universal `rawSummable`; testing
  constant `1` forces every complete prescribed-flow preimage fiber finite.
  A finite-sum `HasSum` transport then preserves the equation-(5.29)
  multipliers, O-atom sign, and normalized chart.  The proof uses no
  continuity claim for arbitrary `Module.End`, `supportInjective`,
  `truncated_eq`, or positivity.
- Added `Proposition512Equation538IntegralTsumMajorant.lean`, frozen at 62
  lines and SHA-256
  `139cae9eb5631f7f68daad780fefbc4b0e98b7192aa15c116d82cfdc6daead7b`,
  with one import and one public theorem.
  `Definition538IntegralTsumBoundary.of_norm_le` transfers a genuine `L1`
  majorant boundary under termwise almost-everywhere strong measurability and
  almost-everywhere norm domination.  It constructs the exact analytic
  boundary and does not perform an integral/`tsum` exchange.
- Deliberately refroze
  `Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1SupportBridge.lean`
  at 176 lines and SHA-256
  `0302e163c31b977d112c0e21f1dd90ef081a4a6650163dec5fcd297815ffa442`,
  with three direct imports and the same two public names.  This supersedes
  its 177-line SHA-256
  `35c681e467082967f96be21308079ab24d7e38a9e5a123308137ab26e5f2df80`
  freeze.  Both endpoints remove the explicit `penrose_tsum` binder and
  construct it internally; both conclusions and every other binder are
  unchanged.
- The remaining regular obligations are off-realized-support target
  aggregate zero and permutationwise infinite-`k`
  `Definition538IntegralTsumBoundary`.  The new majorant route is sufficient
  after supplying the majorant, target measurability, and domination, none of
  which current data construct automatically.
- Preserved the ignored 148-line strict obstruction witness
  `tmp/RegularOffSupportTargetZeroScratch.lean`, SHA-256
  `395b94e2bfbf74470a53d0d85a8e0bf2f1c6ac195ef9fd6eb653030ace6be90d`.
  It isolates the weakest missing implication as `TargetKTerm != 0 ->
  realized source support`; it does not infer total coverage or a termwise
  statement from aggregate cancellation.
- The physical local/global presentation seams, concrete infinite-`k`
  analytic construction, actual-error inputs, and Proposition 5.12 remain
  open.  Paper pages 48--49 reorder (5.37) into (5.38) and use Proposition
  4.5(4), together with (1.11), only after tail integration en route to
  (5.39); they provide no pointwise complementary-flow removal or orbit
  constancy.

## 2026-08-11 - Integrated verification checkpoint

- The unstaged `scripts/verify.sh` run passes gates 1 through 9: a 9,199-job
  build, 543 umbrella modules, a 544-file trust audit, a 543-module/1,034-
  internal-edge import DAG audit, 4,018 axiom-audited declarations using only
  `Classical.choice`, `Quot.sound`, and `propext`, and 6,171 blueprint
  declarations.
- The English check passes on 15 files, and the documentation-link check
  passes on 15 files and 10 local links.
- Gate 10 reports the expected generated and dependency diff in the unstaged
  tree.  This is the pre-staging state; the exact staged verification remains
  the final closure step.

### Staged verification closure

- On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
  with exit code 0.  Metrics remain 9,199 jobs, 543 umbrella modules, 544
  trust files, a 543-module/1,034-internal-edge import DAG, 4,018
  permitted-only axiom declarations, 6,171 blueprint declarations, English
  15, and links 15 files/10 local.
- Gate 10 cleanliness passes.  This supersedes the earlier pre-staging
  pending note.

## 2026-08-11 - Majorant wiring and automatic actual shifted summability

- Added
  `Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1MajorantSupportBridge.lean`,
  frozen at 111 lines and SHA-256
  `ac8964057ab7031e55e2ff5caa3a75714b9d479fb417877d6a42387eb8dbc774`,
  with two imports, one public declaration, and no private declarations.  It
  preserves class--permutation--`k`--non-root-point dependency and constructs
  the existing support bridge from a supplied genuine majorant boundary,
  target `AEStronglyMeasurable`, and almost-everywhere norm domination.
  Off-support target zero remains explicit, and no redundant direct
  equation-(5.39) consumer was added.
- Added `Proposition512Equation539PhysicalRegularConcreteNormMajorant.lean`,
  frozen at 316 lines and SHA-256
  `5d35b8ee221f63eabfdffd379ad12d2e0398edd6f21ec73b3a1b32f9bf174fd5`,
  with two imports, two public declarations, and four private declarations.
  The finite-fiber equation-(5.29) argument under exact `truncated_eq` proves
  the target tail's pointwise norm bound by a charted weighted unsigned
  majorant.  It retains `|AL'(F)|`, assumes no `|AL'(F)| <= 1`, and proves
  neither measurability nor an infinite-`k` `L1` boundary.
- Added
  `Proposition512Equation538PhysicalActualErrorAutomaticShiftedSummabilityClassFirst.lean`,
  frozen at 391 lines and SHA-256
  `3a57e6bd48da521a7204c36a5b17eea76dd500aaa530b56125c6615a57547cd4`,
  with three imports, one public declaration, and three private helpers.  Its
  public endpoint is the exact previous all-placement actual-error
  class-first constructor minus only the supplied
  `shiftedProductNormSummable`.  The noncircular derivation runs from
  canonical joint `L1` through the normalization residual and source-coherent
  Fubini identity to `assembly.nonroot_integral_tsum`, then uses finite
  permutation and finite error-class summation.
- Direct strict checks and target builds pass at 9,039, 8,846, and 8,986
  jobs, respectively.  Import-only axiom audits report only
  `Classical.choice`, `Quot.sound`, and `propext`.
- The regular frontier is the charted weighted majorant's
  `AEStronglyMeasurable` proof and its permutationwise infinite-`k`
  `Definition538IntegralTsumBoundary`; off-support target-to-source support
  inclusion remains open.  On the actual side, canonical joint measurability
  and norm-marginal integrability, normalization-operator conjugacy and
  covariance, and the other physical inputs remain explicit.
- Paper pages 48--49 preserve the order (5.37) to (5.38), with Proposition
  4.5(4) and (1.11) applied only after tail integration on the route to
  (5.39).  No pointwise complementary-flow removal or orbit constancy is
  introduced.  Broader physical seams and Proposition 5.12 remain open.

## 2026-08-11 - Integrated verification checkpoint for this increment

- The unstaged `scripts/verify.sh` run passes gates 1 through 9: 9,202 build
  jobs, 546 umbrella modules, 547 trust files, a 546-module/1,041-internal-
  edge import DAG, 4,022 axiom-audited declarations using only
  `Classical.choice`, `Quot.sound`, and `propext`, and 6,175 blueprint
  declarations.
- The English check passes on 15 files, and the documentation-link check
  passes on 15 files and 10 local links.
- Gate 10 reports the expected generated/dependency diff before staging; the
  exact staged verification remains pending.  The corrected concrete
  norm-majorant surface remains two public and four private declarations.

### Staged verification closure for this increment

- On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
  with exit code 0.  Metrics remain 9,202 jobs, 546 umbrella modules, 547
  trust files, a 546-module/1,041-internal-edge import DAG, 4,022
  permitted-only axiom declarations, 6,175 blueprint declarations, English
  15, and links 15 files/10 local.
- Gate 10 cleanliness passes and supersedes the pre-staging pending note.
  The corrected concrete norm-majorant surface remains two public and four
  private declarations.

## 2026-08-11 - Concrete regular analytic reductions and actual operator provenance

- Added
  `Proposition512Equation539PhysicalRegularConcreteMajorantMeasurability.lean`,
  frozen at 168 lines and SHA-256
  `db27aee0ca2e8078533f00a55631362d3149f2b8ed1874f3553231f66cc89d6a`,
  with one direct import, one public theorem, and two private coordinate
  lemmas.  Genuine measurability of the literal canonical signed Penrose
  output implies almost-everywhere strong measurability of the exact
  fixed-root charted tail summand.  It does not establish that full-output
  measurability, and full-volume almost-everywhere measurability cannot be
  pulled back automatically to the lower-dimensional fixed-root slice.
- Added
  `Proposition512Equation539PhysicalRegularConcreteMajorantIntegralTsum.lean`,
  frozen at 86 lines and SHA-256
  `4142f125a764d40e67f2176af15a6ffc6d03251eb2e6658a56723e128d9b3fb7`,
  with two direct imports, one public theorem, and no private declarations.
  It uses a supplied genuine weighted-majorant infinite-`k` boundary,
  supplied target measurability, exact `truncated_eq`, and the pointwise norm
  estimate to construct the signed target
  `Definition538IntegralTsumBoundary`.  It proves neither analytic input and
  does not infer a sum of integrated norms from signed pointwise summability.
- Added
  `Proposition512Equation538PhysicalActualErrorOperatorConjugacyClassFirst.lean`,
  frozen at 153 lines and SHA-256
  `d2c2888c8b517e80810c0997e241f41874b5294ecaffb605c55d3c0e93627366`,
  with two direct imports, one public theorem, and no private declarations.
  It removes only the separately supplied full-tail normalization residual.
  The generated transport has identity canonical permutation; per-placement
  retained-operator conjugacy, previous-sector permutation invariance, and
  positive/signed compatibility construct the residual used by the existing
  class-first endpoint.  Operator conjugacy and covariance remain explicit.
- Owner-local strict trust-zero, warnings-as-errors, and
  `autoImplicit = false` checks pass without diagnostics.  Target builds pass
  at 8,847, 8,848, and 8,989 jobs, respectively.  Import-only axiom audits
  contain exactly `Classical.choice`, `Quot.sound`, and `propext`; public
  prints have no private leaks, and forbidden-token and whitespace checks
  pass.  These are module-owner gates, not final integrated-project metrics.
- The regular frontier is now the weighted unsigned majorant's genuine
  permutationwise infinite-`k` boundary, measurability of the complete
  literal signed Penrose output, and off-realized-support target-to-source
  support inclusion.  The actual frontier includes support-based placement
  coverage for every admissible subset, aggregate covariance, canonical
  joint measurability and norm-marginal integrability, and the retained-
  operator conjugacy seam.  Proposition 5.12 remains open.
- Locked PDF page 35 states Proposition 4.5(4) as integral preservation.
  Pages 48--49 first reorder (5.37) into (5.38) and integrate the tail
  variables; Proposition 4.5(4) and equation (1.11) are used only afterward
  toward (5.39).  No pointwise complementary-flow removal or orbit constancy
  is claimed.

## 2026-08-11 - Integrated verification checkpoint for this increment

- The unstaged `scripts/verify.sh` run passes gates 1 through 9 with 9,205
  build jobs, 549 umbrella modules, 550 trust files, a 549-module/1,046-
  internal-edge import DAG, 4,025 permitted-only axiom declarations, and
  6,178 blueprint declarations.
- The English check passes on 15 files, and the documentation-link check
  passes on 15 files and 10 local links.
- Gate 10 reports the expected generated/dependency diff before staging; the
  exact staged cleanliness rerun remains pending.

### Staged verification closure for this increment

- On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
  with exit code 0.  Metrics are unchanged: 9,205 build jobs, 549 umbrella
  modules, 550 trust files, a 549-module/1,046-internal-edge import DAG, 4,025
  permitted-only axiom declarations, 6,178 blueprint declarations, English
  15, and links 15 files/10 local.
- Gate 10 cleanliness passes and supersedes the pre-staging pending note
  above.

## 2026-08-11 - Supported placements and identity-canonical full-tail L1

- Added
  `Proposition512Equation538PhysicalActualErrorTailPlacementCoverage.lean`,
  frozen at 374 lines and SHA-256
  `e299c78967f8dd984a5b71b3bb8d187d6ef0896a7ddb9401b61d2b1d5f48e07e`,
  with two direct imports, two public declarations, and five private lemmas.
  Physical support, the exact nonroot-count bound, and an admissible subset
  now construct a literal strict-retained placement anchor and prove the
  placement fiber nonempty.  The relabeled molecule is carried by
  `Definition510Equation517PhysicalRetainedRepresentative`, giving the
  explicit Definition-3.3 bridge; it projects to the same Definition-5.11
  class and realizes exactly the target nonroot subset.
- The finite subset equivalence used above is noncanonical and proves only
  explicit representative existence.  It proves no Penrose-operator,
  density, source, integral, orbit, or retained-operator covariance.
  Support-conditional subset covariance therefore remains separate even
  though supported admissible fibers are no longer empty.
- Added
  `Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1ClassFirst.lean`,
  frozen at 319 lines and SHA-256
  `34968f7028625a1fe43b22d91b3d6ede07a69106d25880a3633ebbb6b54c9e6b`,
  with one direct import, one public theorem, and one private lemma.  It
  replaces joint measurability and norm-marginal integrability for every
  canonical permutation by `Integrable` of the full-tail term at the single
  identity canonical placement, quantified by class, physical support, and
  `k`.  The exact normalization residual and retained-operator conjugacy
  transport this input to all canonical placements; the measure-preserving
  head-tail split reconstructs joint `AEStronglyMeasurable` and
  norm-marginal `Integrable`.
- This reduction does not construct identity-canonical full-tail `L1`.
  Fixed-head slices, signed marginal integral-`tsum`, and source-coherent
  Fubini do not produce that input, and the broad-reindexing route is
  circular.  Operator conjugacy, sector invariance, positive/signed
  compatibility, and support-conditional covariance remain premises.
- Owner-local checks pass.  Coverage passes strict trust-zero,
  warnings-as-errors, and `autoImplicit = false`, its 8,949/8,949 target
  build, and the permitted-axiom audit.  Identity full-tail `L1` passes the
  same strict gate, its 8,990/8,990 target build, an independent static
  semantic check, and an import-only axiom audit containing exactly
  `Classical.choice`, `Quot.sound`, and `propext`.  These are module gates;
  no final integrated metrics are recorded here.
- The ignored 132-line `tmp/ConcreteFiberSumMeasurabilityScratch.lean`,
  SHA-256
  `28c6ed7bcea4d8611cb5750736cd6121e0910e8b1f0c3b56c000f307c73b6982`,
  isolates the regular measurability blocker.  A countable measurable
  finite-branch realization would prove the modified-flow operator
  pointwise measurable, but current branch, factor, and associated-indicator
  APIs do not supply it.  The scratch also gives an initial-set indicator
  measurable exactly when its defining set is measurable and a
  nonmeasurable counterexample; almost-everywhere ambient data do not solve
  the fixed-root slice problem.
- The frontier is support-conditional subset and operator/source/density
  covariance for the new placements, retained-operator conjugacy,
  identity-canonical full-tail `L1`, full signed-output measurability, the
  weighted-majorant infinite-`k` and off-support boundaries, the remaining
  physical seams, and Proposition 5.12.  The locked pages-48--49 order and
  the prohibition on pointwise complementary-flow removal or orbit
  constancy are unchanged.

## 2026-08-11 - Automatic support-conditional subset covariance

- Added
  `Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1SubsetCovarianceClassFirst.lean`,
  frozen at 503 lines and 24,844 bytes, SHA-256
  `da129743deca0f35797288e42c44e1ad4d162daa25bc2bbb78010efbf65b8e4b`,
  with two direct imports, two public theorems, and three private lemmas.
- Supported placement coverage, identity-canonical full-tail `L1`, exact
  retained-operator conjugacy, measure-preserving relabeling, placement
  faithfulness, and factorial-orbit collapse now construct the
  support-conditional subset covariance boundary.  When assembly is also
  supplied, the class-first endpoint is constructed without an independent
  covariance premise.
- The noncanonical subset equivalence remains limited to representative
  existence; no termwise equality is inferred from aggregate equality and no
  positivity or cancellation is used.  Identity full-tail `L1`, operator
  conjugacy, sector invariance, positive/signed compatibility, and assembly
  remain explicit.
- Strict checks, the 8,992/8,992 target build, the axiom audits for both
  public theorems, each restricted to `Classical.choice`, `Quot.sound`, and
  `propext`, and the independent semantic audit pass.  No final integrated
  metrics are recorded.
- The ignored 132-line measurability scratch at SHA-256
  `28c6ed7bcea4d8611cb5750736cd6121e0910e8b1f0c3b56c000f307c73b6982`
  remains the full signed-output measurability blocker.  The broader analytic
  and physical seams and Proposition 5.12 remain open.

## 2026-08-11 - Integrated verification checkpoint for this increment

- The unstaged `scripts/verify.sh` run passes gates 1 through 9 with 9,208
  build jobs, 552 umbrella modules, 553 trust files, a 552-module/1,051-
  internal-edge import DAG, 4,030 axiom-audited declarations restricted to
  `Classical.choice`, `Quot.sound`, and `propext`, and 6,183 blueprint
  declarations.
- The English check passes on 15 files, and the documentation-link check
  passes on 15 files and 10 local links.  Gate 9 explicitly skips because
  `Examples` is absent.
- Gate 10 reports the expected generated/dependency diff in the pre-staging
  tree; exact staged cleanliness remains pending.

### Staged verification closure and coverage freeze correction

- The coverage EOF-hygiene correction establishes the final authoritative
  freeze for
  `Proposition512Equation538PhysicalActualErrorTailPlacementCoverage.lean`
  at 374 lines and 17,188 bytes, SHA-256
  `e299c78967f8dd984a5b71b3bb8d187d6ef0896a7ddb9401b61d2b1d5f48e07e`.
  This supersedes every earlier 375-line/
  `ad4620bae8d263231425349ca2305bec43afd126c356b653fd443e183e176ce0`
  progress record.
- On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
  with exit code 0.  Metrics are unchanged: 9,208 jobs, 552 umbrella modules,
  553 trust files, a 552-module/1,051-internal-edge import DAG, 4,030
  permitted-only axiom declarations, 6,183 blueprint declarations, English
  15, and links 15 files/10 local.
- Gate 9 explicitly skips because `Examples` is absent, and gate 10 is clean.
  This closure supersedes the pending staged-cleanliness note above.

## 2026-08-11 - First-layer class-first specialization and residual audits

- Added
  `Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorFirstLayerClassFirst.lean`,
  frozen at 110 lines and 5,121 bytes, SHA-256
  `be3961bd1b0a1dc1aa48aef3ad4530d9a55f4704dcc8f2246a0ea0421dc843e9`.
  It has one direct import, one public theorem, and no private declaration.
- The theorem uses `i.1 = 0` (`i.val = 0`) and
  `Definition533PreviousTruncatedSectorPermutationInvariant.of_firstLayer`
  to discharge only the preceding-sector permutation-invariance premise.
  Identity-canonical full-tail `L1`, retained-operator normalization
  conjugacy, and positive/signed compatibility remain explicit; assembly and
  the exact class-first conclusion are unchanged.
- Owner-local strict validation, the 8,993/8,993 target build, the
  permitted-axiom audit restricted to `Classical.choice`, `Quot.sound`, and
  `propext`, and an independent semantic audit pass.
- The ignored 123-line
  `tmp/PhysicalActualErrorIdentityCanonicalFullTailL1Audit.lean`, SHA-256
  `371e4d3820b0cd2b69f1290756f0cc0b6424e17a65dbab506db981e01fd10a58`,
  records the remaining analytic obstruction.  The paper-root assembly gives
  every fixed-head tail slice `Integrable`, while its signed marginal
  boundary controls the head integral of the norm of the tail integral.  It
  supplies neither joint product-space `AEStronglyMeasurable` nor the head
  `L1` bound for the integral of the pointwise norm required for full-tail
  integrability.
- The independent ignored 156-line
  `tmp/ActualRetainedOperatorComplementFiberCovarianceScratch.lean`, SHA-256
  `ec7793b3346b07b0ae7465d082f1ba55b2f123c2c1f37784b61c78b234a9f609`,
  keeps the operator seam exact: an equivalence of the genuine discarded-
  complement fibers and conjugacy of their strict physical error-pair
  operators suffice by exact `tsum` reindexing, but existing source
  naturality constructs neither datum.
- The locked pages-48--49 order remains mandatory: exact tail reordering and
  genuine integration precede Proposition 4.5(4), which removes the
  complementary flow only at the integrated `L1` level; equation (1.11) is
  used only afterward for the factorial tail series.  No pointwise flow
  removal, signed cancellation, or orbit constancy is introduced.  These are
  checkpoint gates, not final integrated metrics.

### Exact staged-index verification closure

- On the exact nine-path staged index, `scripts/verify.sh` passes all ten
  gates with exit code 0.
- The final integrated counts are 9,209 build jobs, 553 umbrella modules,
  554 trust-audited files, a 553-module/1,052-internal-edge import DAG, 4,031
  audited declarations depending only on `Classical.choice`, `Quot.sound`,
  and `propext`, and 6,184 blueprint declarations.
- The English check passes on 15 files and the documentation-link check
  passes on 15 files and 10 local links.  Gate 9 explicitly skips because
  `Examples` is absent, and gate 10 is clean.  This is the authoritative
  integrated closure for the exact staged index.

## Positive/signed provenance and full-product frontier checkpoint

Three theorem-facing source modules are frozen at this checkpoint.

- `Proposition512Equation48PositiveSignedCompatibilityProvenance.lean` is
  frozen at 182 lines and 8,043 bytes, SHA-256
  `771903464260548d465b98879fdc46b19ef6222d0a91729b74ab65cec7d12414`.
  It has one direct import, one public theorem, and four private mechanics.
  The 8,697/8,697 owner target passes, and the public theorem depends only on
  `Classical.choice`, `Quot.sound`, and `propext`.  The exact Definition-4.8
  data construct the complete grand-canonical positive/signed compatibility
  boundary automatically through every ordered truncated layer and every
  extended-flow iterate.  No decomposition, correlation analytic,
  real-correlation, or Section-5 conclusion enters this proof.
- `Proposition512Equation538PhysicalActualErrorFullProductMajorantIntegrability.lean`
  is frozen at 218 lines and 10,661 bytes, SHA-256
  `1fea35406667f535ef8014b6842dbd416d37c82cbda78635785b025536e4b724`.
  It has one direct import, three public theorems, and no private declaration.
  It reduces identity-canonical full-tail integrability to literal source
  `AEStronglyMeasurable` plus integrability of the displayed full-product
  unsigned majorant.  At the supported paper-root boundary its first
  endpoint obtains the exact Definition-1.6(7) `O1` domination automatically;
  the generic endpoints retain that estimate explicitly.  The module does
  not construct either analytic premise and therefore does not close the
  identity-canonical full-tail `L1` boundary.
- `Proposition512Equation538PhysicalActualErrorPermutationEquivariantClassFirst.lean`
  is frozen at 184 lines and 9,140 bytes, SHA-256
  `3f50ea078526b79eb17d2c699e58cfb853a129987b07ede05c456c8b214807e2`.
  It has three direct imports, two public theorems, and no private declaration.
  Its 8,995/8,995 target and permitted-axiom audit pass.  The general endpoint
  derives previous-sector invariance from grand-canonical truncated-dynamics
  permutation equivariance and generates compatibility automatically; the
  first-layer endpoint generates both facts from the initial data.  Both
  retain identity-canonical full-tail `L1` and retained-operator conjugacy.

The ignored analytic audit remains decisive: fixed-head tail integrability
and the norm of an already integrated signed marginal do not imply literal
product-space measurability or integrability of the pointwise norm.  The new
reduction sharpens the missing data to source `AEStronglyMeasurable` and an
integrable full-product majorant, but does not manufacture them.  The
retained-operator audit still requires an honest discarded-complement-fiber
equivalence and strict physical error-pair operator conjugacy; current source
naturality supplies neither.

The locked pages-48--49 order is unchanged: exact tail reordering and genuine
integration come first, Proposition 4.5(4) removes complementary flow only
at integrated `L1`, and equation (1.11) is applied afterward to the factorial
tail series.  No pointwise flow removal, cancellation, or aggregate-to-
termwise inference is claimed.  This is a source checkpoint, not a new final
integrated-metrics record.

### Full-product majorant final-byte correction

The authoritative final freeze for
`Proposition512Equation538PhysicalActualErrorFullProductMajorantIntegrability.lean`
is 219 lines and 10,752 bytes, SHA-256
`691bf853efc847912bafa4c7a2d3998855c661dcb9a4857a6744536d4ab9c4e3`,
with two direct imports, three public theorems, and no private declaration.
The exact owner import
`ExactPenrosePhysicalEquation517PaperRootSupportedFactorization` has been
restored.  Root strict validation passes, the 8,953/8,953 target passes, and
the axiom audit contains only `Classical.choice`, `Quot.sound`, and `propext`.
This supersedes the earlier `1fea35406667f535ef8014b6842dbd416d37c82cbda78635785b025536e4b724`,
218-line, 10,661-byte, one-import record above.  The exact reduction and its
nonclaims are unchanged.  This correction records no integrated metrics.

### Exact 11-path staged-index integrated closure

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  The final integrated counts are 9,212 build jobs, 556
umbrella modules, 557 trust-audited files, a 556-module/1,058-internal-edge
import DAG, 4,037 audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,190 blueprint
declarations.  The English check passes on 15 files and the documentation-
link check passes on 15 files and 10 local links.  Gate 9 explicitly skips
because `Examples` is absent, and gate 10 is clean.

For this closure, the authoritative full-product-majorant freeze is SHA-256
`691bf853efc847912bafa4c7a2d3998855c661dcb9a4857a6744536d4ab9c4e3`,
219 lines, 10,752 bytes, and two direct imports.  This is the final integrated
closure of the exact 11-path staged index.

## 2026-08-11 - Automatic compatibility projections and identity-canonical paper-root majorant

Three theorem-facing sources are authoritatively frozen for this checkpoint.

- `Proposition512Equation538PhysicalActualErrorPaperRootPostL1AutomaticPositiveSigned.lean`
  is frozen at 83 lines and 3,704 bytes, SHA-256
  `9150a99b4c09a6cb025976f6bc98f4050359a3ffad998378845b6ac48119e54e`.
  It has two direct imports, two public theorems, and no private declaration.
  The fine constructor and coarse equation-(5.38) projection now obtain
  positive/signed compatibility from
  `definition48GrandCanonicalPositiveSignedCompatibility_of_data data`.
  Decomposition, analyticity, the real-correlation boundary, the complete
  Tonelli assembly, its physical sector family, realizations, and both
  conclusions are unchanged.
- `Proposition512Equation539PhysicalPaperRootAutomaticPositiveSignedStrictClosure.lean`
  is frozen at 67 lines and 3,291 bytes, SHA-256
  `d2024b8261867fb562684c74126a070da0ed5b18e921ddc6088afa477f3739d6`.
  It has two direct imports, one public theorem, and no private declaration.
  The exact equation-(5.39) global identity closure uses the same canonical
  compatibility witness, while the strict regular bridge, strict actual
  bridge, direct finite-upper-class integrability input, and conclusion stay
  literal.
- `Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorant.lean`
  is frozen at 519 lines and 24,790 bytes, SHA-256
  `22e866f1660ad4dffebd4f9c011f5335b547394f31cac5d7863c39b4c12491c3`.
  It has two direct imports, three public declarations, and eleven private
  mechanics.  The normalized identity anchor is proved to have exact
  physical support.  Its intrinsic particle count is identified with the
  representative line count, the equality
  `s + (particleCount - s + k) = lineCount + k` is used as the sole ambient
  transport, and the identity retained class is matched to the paper-root
  class in the all-label-preserving physical quotient.  The assembly's
  supported majorant therefore supplies the exact Definition-1.6(7) `O1`
  bound on the literal identity-source carrier.  Relative to that assembly,
  identity-canonical full-tail integrability is reduced exactly to source
  `AEStronglyMeasurable` and integrability of the displayed single
  full-product majorant pullback.

Direct strict validation and the 8,945/8,945, 9,018/9,018, and 8,965/8,965
respective target builds pass.  Import-only declaration and axiom probes,
the guarded private-name probe for the majorant source, forbidden-token and
import checks, and independent frozen-byte semantic audits pass.  Every
public theorem's axiom surface is restricted to `Classical.choice`,
`Quot.sound`, and `propext`.  These are source gates, not integrated-project
metrics.

The compatibility reduction constructs no decomposition, analytic,
real-correlation, bridge, assembly, support, or integrability datum.  The
majorant source constructs neither literal source measurability nor its
full-product `L1` premise, and it changes no class, subset, placement, tail-
count, or outer series.  Retained actual-error operator conjugacy remains an
independent molecular obligation.  The regular branch still requires its
exact source bridge, including permutationwise integral--series control and
the independent off-support target-zero implication; aggregate cancellation
is not a substitute.  The remaining regular and actual physical/analytic
inputs, and therefore Proposition 5.12, remain conditional.

Preserve the locked paper pages-48--49 order: first perform exact tail
reordering and genuine integration to obtain equation (5.38); then apply
Proposition 4.5(4) only to the integrated `L1` expression; only afterward use
equation (1.11) on the factorial tail series toward equation (5.39).  No
pointwise complementary-flow removal, orbit constancy, signed cancellation,
or aggregate-to-termwise inference is licensed by this checkpoint.  Final
integrated metrics will be recorded only after root verification.

### Exact 11-path staged-index integrated closure

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  The authoritative integrated counts are 9,215 build jobs,
559 umbrella modules, 560 trust-audited files, a 559-module/1,064-internal-
edge import DAG, 4,043 axiom-audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,196 blueprint
declarations.  The English check passes on 15 files, and the documentation-
link check passes on 15 files and 10 local links.  Gate 9 records the expected
skip because `Examples` is absent, and gate 10 is clean.  This is the final
integrated closure for the exact staged index and supersedes the pending
root-verification note immediately above.

### Pages-48--49 paper-root majorant joint-integrability checkpoint

Two production modules are frozen at this source checkpoint.

- `Proposition512Equation538PhysicalActualErrorPaperRootMajorantJointIntegrability.lean`
  is 451 lines/21,593 bytes, SHA-256
  `f4d647e66e0e258237b9c2f2bb493700e9019b05580cb0f414d587142d5edaa5`,
  with two imports, three public theorems, and two private sigma-finiteness
  instances.  The first theorem turns joint `AEStronglyMeasurable`, the
  genuine fixed-head majorant slices, and the stored nonroot norm marginal
  into full product `Integrable`.  The reciprocal factorial is removed only
  after proving it nonzero, while nonnegativity comes from the literal
  Definition-1.6(7) `O1` estimate.  The second theorem identifies the
  zero-extended majorant with the exact supported majorant on the assembly's
  realized support.  The third obtains the fixed-`k` norm-marginal bound from
  the exact nonnegative factorial `HasSum` and the equation-(5.32) upper
  integrability boundary, without signed cancellation or an integral--series
  exchange.
- `Proposition512Equation538PhysicalActualErrorPaperRootMajorantClassFirst.lean`
  is 239 lines/11,759 bytes, SHA-256
  `bf236d596caaa7853f3ed31ddf622865295645a6d7de0df98aca0908b015cdd7`,
  with two imports, two public theorems, and no private declaration.  Its
  general endpoint reduces the complete finite-error-class boundary to the
  literal source measurability family, the exact identity-canonical
  paper-root majorant integrability family, retained-operator conjugacy, and
  truncated-dynamics permutation equivariance.  Its first-positive-layer
  endpoint replaces the last input by `i.1 = 0`.  Existing provenance then
  generates subset covariance and positive/signed compatibility rather than
  adding them as hypotheses.

Owner-local strict validation, target builds, import-only declaration and
permitted-axiom probes, import/private-surface checks, and independent frozen-
byte semantic audits pass for both production files.  The public declarations
use only `Classical.choice`, `Quot.sound`, and `propext`.  These are source
gates; integrated-project metrics are intentionally not asserted here.

The authoritative ignored carrier experiment is
`tmp/RetainedComplementFiberCarrierRelabelScratch.lean`, frozen at 880 lines
and 38,824 bytes, SHA-256
`65ccb3ae2d0cc02a4f9ed0d51299101adf86869eb1cc0f6f836282149b69e6ce`.
Its strict audit passes.  It closes the carrier-only construction of the
root-fixed tail relabeling on zero-based, one-based, and natural labels;
preservation of the physical regular/error representative predicates;
regular/error pair and retained quotient equivalences; commutation with the
pair-to-retained projections; and the induced genuine discarded-complement-
fiber equivalences.  All of these declarations remain private scratch
mechanics.  Production still needs a public generic root-fixed API for the
pair, retained, and fiber equivalences, their projection law, and the exact
target characterization.  Covariance of each strict physical error-pair
operator is a separate premise and is not a consequence of the carrier
equivalence.

Joint product-space `AEStronglyMeasurable` is now the minimal analytic seam:
fixed-head integrability and an integrable completed upper sum do not imply
measurability of the joint integrand or of each summand.  The class-first
source-measurability family, exact transport of the majorant joint `L1` result
to its identity-canonical full-tail carrier, and retained-operator conjugacy
remain open.  No root integration, tail-count or error-class summation,
pointwise flow removal, orbit constancy, or cancellation argument is added.

The locked pages-48--49 order is unchanged: exact tail reordering and genuine
integration first give equation (5.38), Proposition 4.5(4) acts only on that
integrated `L1` expression, and equation (1.11) is used only afterward on the
factorial tail series toward equation (5.39).  Proposition 5.12 remains open.
Final integrated metrics await the root verification of the exact staged
index.

### Exact 10-path staged-index joint-majorant integrated closure

The exact 10-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  The authoritative integrated counts are 9,217 build jobs, 561
umbrella modules, 562 trust-audited files, a 561-module/1,068-internal-edge
import DAG, 4,048 axiom-audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,201 blueprint
declarations.  The English check passes on 15 files, and documentation links
pass on 15 files and 10 local links.  Gate 9 records the expected skip because
`Examples` is absent, and gate 10 is clean.

The final authoritative freeze of
`Proposition512Equation538PhysicalActualErrorPaperRootMajorantJointIntegrability.lean`
is 451 lines/21,593 bytes, SHA-256
`f4d647e66e0e258237b9c2f2bb493700e9019b05580cb0f414d587142d5edaa5`.
Root exact-byte strict validation passes.  Only the final empty line was
removed, so all theorem and proof bytes are unchanged.  This final record
supersedes every provisional reference to SHA-256
`2ec1ecacfeb86a09573b5381082b4e9da97f038e3a0b026383c54ac1b555af65`
and 452 lines/21,594 bytes.  The analytic and molecular nonclaims above are
unchanged, and Proposition 5.12 remains open.

### Owner-frozen joint-measurability, identity transport, and carrier API

Three theorem-facing modules are now owner-frozen, before integrated-project
metrics are recorded.

- `Proposition512Equation538PhysicalActualErrorPaperRootJointMeasurability.lean`
  is frozen at 301 lines/14,928 bytes, SHA-256
  `614a3c88ff51846ae238a77b5326940c2e6dddb653ed6960f36cc61895a12a14`,
  with two direct imports, four public theorems, and two private coordinate
  lemmas.  Exact finite enumeration reduces full-output measurability of the
  realized retained source and supported majorant to measurability of every
  genuine branch.  The source uses the exact realized-support operator-series
  equality and its finite-enumeration bridge.  Full-output `Measurable` then
  composes through the one-based/zero-based equivalence, ordered head-tail
  append, and fixed-root molecule assembly to joint `AEStronglyMeasurable`.
  The majorant still acts on the literal pointwise absolute value of the
  density.  Per-branch full-output `Measurable` is not constructed.
- `Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorantJointTransport.lean`
  is frozen at 537 lines/25,541 bytes, SHA-256
  `2677332ccf7896050e72d1aa3f732569f5c92a414270041603f23179647319c3`,
  with three direct imports, one public theorem, and six private mechanics.
  The zero-boundary supported-majorant joint-`L1` theorem is transported by
  the normalized nonroot chart times the identity, the exact head-tail
  measurable equivalence, and the particle-count/line-count finite cast.
  A three-region pointwise square preserves the fixed root, retained nonroot
  block, and discarded tail.  The conclusion is therefore `Integrable` for
  the literal identity-canonical supported majorant, unchanged absolute-value
  density, full-tail carrier, and volume.  Joint `AEStronglyMeasurable`
  remains explicit.
- `Proposition512Equation538PhysicalRetainedComplementFiberCarrierRelabel.lean`
  is frozen at 1,248 lines/59,401 bytes, SHA-256
  `83f06675661b5ad92c5a80a69165e55f12c6b999dcc343914f9ba39916622bf7`,
  with two direct imports, 21 public declarations, and 36 private mechanics.
  Its pure-carrier API exposes root-fixed zero-based, one-based, and natural
  relabelings; inverse and root/tail action laws; the exact Definition-5.37
  bridges; regular/error pair and retained quotient equivalences; public
  component-label target characterizations; both projection squares; and
  regular/error discarded-complement-fiber equivalences.  It asserts no
  operator covariance.

Owner-local strict warnings-as-errors builds, target builds, import-only
surface and permitted-axiom probes, private-surface checks, forbidden-token
checks, and independent semantic audits pass for all three freezes.  No
integrated metric is claimed here.  The active seams are the two families of
per-branch full-output measurability, transport or direct construction of the
literal source joint measurability, and pointwise covariance of each strict
pair operator.  The carrier equivalences do not imply that covariance.

The locked pages-48--49 sequence remains exact: establish equation (5.38) by
tail reordering and genuine integration, apply Proposition 4.5(4) only to the
integrated `L1` expression, and use equation (1.11) only afterward on the
factorial tail series toward equation (5.39).  Proposition 5.12 remains open.

### Exact 11-path staged-index integrated closure

The exact 11-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  The authoritative integrated counts are 9,220 build jobs, 564
umbrella modules, 565 trust-audited files, a 564-module/1,075-internal-edge
import DAG, 4,074 axiom-audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,227 blueprint
declarations.  English passes on 15 files, and documentation links pass on
15 files and 10 local links.  Gate 9 records the expected skip because the
`Examples` tree is absent, and gate 10 is clean.  These results supersede the
pending integrated-metric note above.

The final authoritative freeze of
`Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorantJointTransport.lean`
is 537 lines/25,541 bytes, SHA-256
`2677332ccf7896050e72d1aa3f732569f5c92a414270041603f23179647319c3`.
Root exact-byte strict validation passes.  Only its EOF empty line was
removed, so every theorem and proof byte is unchanged.  This supersedes the
provisional 538-line/25,542-byte SHA-256
`655799e4e8da4c1d114365b8b0378ab39bc794bbfa2a318fc919412c9c51f40c`
record above.  The joint-measurability and retained-carrier hashes remain
`614a3c88ff51846ae238a77b5326940c2e6dddb653ed6960f36cc61895a12a14`
and
`83f06675661b5ad92c5a80a69165e55f12c6b999dcc343914f9ba39916622bf7`,
respectively.  The remaining analytic and operator-covariance seams and the
open Proposition 5.12 frontier are unchanged.

## 2026-08-11 - Pair covariance reduction and finite-branch class-first seam

Three further theorem-facing sources are owner-frozen.  These records are
source-local and deliberately contain no final integrated-project metrics.

- `Proposition512Equation538PhysicalActualErrorPairOperatorCovariance.lean`
  is frozen at 457 lines/21,536 bytes, SHA-256
  `40edee0a5239122bd30d60d2eb13a79d9c75707366e450dbd1510041d7d89bb0`,
  with two direct imports, four public declarations, and four private
  mechanics.  The public carrier relabeling derives the genuine
  canonical-to-placement discarded-complement-fiber equivalence.  Exact
  coordinatewise conjugacy of every strict equation-(5.26) pair operator is
  then sufficient, by reindexing the fiber sum, for retained-operator
  normalization conjugacy.  The coordinatewise covariance field is still a
  premise: the module reduces the seam and does not prove covariance.
- `Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurabilityProvenance.lean`
  is frozen at 134 lines/6,309 bytes, SHA-256
  `8bfc09d37700d6eca9a31b8d07e2f211dc4ba67934b40b3e6ff799fb63608418`,
  with one direct import, two public theorems, and no private declarations.
  A genuine realized actual-error complement branch is exactly the selected
  paper-root reconstructed created operator under the equation-(5.26)
  forward-range equivalence.  Consequently, measurability of one raw
  equation-(5.25) representative of that selected physical created class
  transports to the branch; no all-representatives premise is introduced.
- `Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurableClassFirst.lean`
  is frozen at 1,326 lines/65,141 bytes, SHA-256
  `77046e5c4ae0e0a12779d74a402c38585a28da528642695a7b9e52e5d293cea3`,
  with three direct imports, four public theorems, and 13 private mechanics.
  Finite measurability of every genuine actual branch and discarded-block
  majorant branch first gives the exact joint source and majorant
  measurability.  The normalized nonroot, ordered head-tail, and finite-cast
  charts then transport the literal source to identity-canonical full-tail
  `AEStronglyMeasurable`; the zero-boundary majorant route supplies the
  literal full-product `L1` input.  These inputs construct both the general
  and first-positive-layer paper-root majorant class-first endpoints.  Their
  branch-measurability, `zeroBoundary`, and `operatorConjugacy` hypotheses
  remain explicit, as does dynamics equivariance in the general endpoint.

The ignored exploratory file
`tmp/PhysicalActualErrorFiniteBranchMeasurabilityLowerSeam.lean` is frozen at
343 lines/16,571 bytes and SHA-256
`4b60bf7527547de52f0f7f782cf7d197950ca88438ee19e42b173852165ce283`.
It is not a production theorem module.  Its generic finite-inverse-branch
calculation identifies the remaining lower analytic data: measurable finite
inverse branches, measurability of the truncated indicator, the allowed or
noninteraction multiplier, and the preceding signed density.  The abstract
discarded-block and unsigned-block majorant operators additionally need an
explicit representation/equivalence bridge to concrete flow-factor blocks.
Finite enumeration, summability, integrability, and Definition-1.6(7) bounds
do not manufacture any of these measurability facts.

The locked source order is unchanged.  Page 44 passes from equation (5.25)
to the one-to-one pair construction in equation (5.26).  Remark 5.13
explicitly warns that the Penrose term need not be constant across a class.
On pages 48--49, equation (5.38) is established before Proposition 4.5(4) is
applied to the integrated `L1` expression; equation (1.11) is used only
afterward toward equation (5.39).  The regular off-realized-support and
signed-Penrose analytic seams, weighted-majorant infinite-tail control, and
outer source/majorant assembly and summation boundaries remain in scope.
Proposition 5.12 remains open.

For all three production freezes, owner-local strict trust-zero and
warnings-as-errors compilation, target compilation, import-only public-
surface and permitted-axiom probes, private-surface checks, and forbidden-
token and whitespace checks pass.  These are source gates, not integrated
metrics.

### Exact 11-path staged-index integrated closure

The exact 11-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  The authoritative integrated counts are 9,223 build jobs, 567
umbrella modules, 568 trust-audited files, a 567-module/1,081-internal-edge
import DAG, 4,084 axiom-audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,237 blueprint
declarations.  English passes on 15 files, and documentation links pass on
15 files and 10 local links.  Gate 9 records the expected skip because the
`Examples` tree is absent, and gate 10 is clean.  This supersedes the pending
source-only integrated-metrics qualification above.

The three production sources retain their exact authoritative SHA-256
values: pair-operator covariance reduction
`40edee0a5239122bd30d60d2eb13a79d9c75707366e450dbd1510041d7d89bb0`,
finite-branch provenance
`8bfc09d37700d6eca9a31b8d07e2f211dc4ba67934b40b3e6ff799fb63608418`,
and finite-branch measurable class-first
`77046e5c4ae0e0a12779d74a402c38585a28da528642695a7b9e52e5d293cea3`.
The unproved actual and majorant branch-measurability inputs, pairwise
operator covariance, and `zeroBoundary` remain explicit seams.  Proposition
5.12 remains open.

### Selected-raw measurability and fixed-tail upper-integrability checkpoint

Two additional production sources are authoritatively frozen.  No final
integrated-project metrics are recorded at this docs-only source checkpoint.

- `Proposition512Equation538PhysicalActualErrorSelectedRawBranchMeasurability.lean`
  is frozen at 407 lines/20,198 bytes, SHA-256
  `28a41540150212ecaedcd9db14dceafc7a7b9fe2b6247996e9c7037bd3782fff`,
  with one necessary import, eight public declarations, and no private
  declarations.  A multiplicity-preserving finite inverse-branch
  presentation rewrites the exact flow-preimage `tsum` as a finite sum over
  measurable active slots.  This proves measurability of the literal
  reconstructed equation-(5.25) operator from exactly a measurable inverse-
  branch presentation, the measurable truncated molecule indicator, the
  measurable reconstructed `A_L(F)` multiplier, and full `Measurable` input
  density.  `Quotient.out` then selects one representative of the proved
  equation-(5.26) inverse-range class, so no premise is quantified over
  unselected raw representatives.  At the first positive layer the previous
  signed density is proved fully `Measurable` from the equation-(1.7) initial
  density.  At a general layer, density measurability remains explicit; the
  inverse-branch presentation, truncated-indicator measurability, and
  `A_L(F)`-multiplier measurability are not constructed.
- `Proposition512Equation538PhysicalActualErrorFiniteBranchUpperClassFirst.lean`
  is frozen at 1,443 lines/71,793 bytes, SHA-256
  `f4a28c6f68418f02471413cc1687be13936e62084c33508cde2f5cb0ef150c72`,
  with one necessary import, four public theorems, ten private mechanics, and
  no structure.  For a fixed tail count `k`, genuine joint integrability of
  the supported paper-root majorant transports through the normalized
  nonroot chart, the ordered head-tail chart, and the exact particle-count
  cast to literal identity-canonical full-tail integrability.  Joint
  `AEStronglyMeasurable` plus the primitive equation-(5.32) upper-integrable
  family gives that joint integrability through the existing slice theorem
  and the assembly full-flow equality.  The resulting general and first-
  positive-layer class-first constructors remove `zeroBoundary`, while
  retaining the finite actual- and majorant-branch measurability hypotheses,
  `operatorConjugacy`, and, in the general endpoint, dynamics equivariance.
  This is only a fixed-`k` bypass: it constructs neither a cross-`k`
  `majorant_nonroot_l1` field nor a zero-extended normalized-tail boundary,
  and it proves no new off-support equality for the abstract majorant.

The ignored audit file
`tmp/PhysicalActualErrorCreatedRangeCovarianceLowerSeam.lean` is frozen at
574 lines/28,325 bytes, SHA-256
`c54b3a62ade4652312d554d898c9b6177725e8bf0cf10f95fb710e227589d6c6`.
It strictly proves that the following lower package would imply the public
pair-operator covariance boundary, including the zero case outside the
created forward range: (A) an error-created-class relabeling equivalence
together with selected raw representatives and their exact quotient-class
equalities; (B) commutation of that relabeling with the equation-(5.26)
forward map; and (C) covariance of the raw equation-(5.25) prescribed flow,
truncated indicator, and reconstructed `A_L(F)` multiplier, together with
the molecule-data isomorphism carrying the sign.  The scratch constructs
none of A, B, or C.  In particular, Definition 5.7(2c) supplies operator
naturality only for relabelings preserving label order within every
component, whereas the equation-(5.37) normalization uses an arbitrary
root-fixed tail permutation.  No theorem currently proves that the latter
has the former property on the selected created representatives; this is the
exact normalization blocker, not a license to assume covariance.

Both production freezes pass owner-local trust-zero and warnings-as-errors
compilation, their 8,904-job and 9,004-job targets respectively, import-only
public-surface and permitted-axiom probes, private-surface checks, import-
necessity checks, and forbidden-token, diff, whitespace, and EOF hygiene.
The locked-paper order remains equation (5.38), then Proposition 4.5(4) on
the integrated `L1` quantity, then equation (1.11) toward equation (5.39).
Remark 5.13 still forbids class-constancy of the Penrose term.  None of these
source reductions closes Proposition 5.12, which remains open.

### Exact 10-path staged-index integrated closure for selected branches

The exact staged index consists of `Boltzmann.lean`,
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorFiniteBranchUpperClassFirst.lean`,
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorSelectedRawBranchMeasurability.lean`,
`blueprint/lean_decls`, `docs/ASSUMPTIONS.md`, `docs/FABLE5_HANDOFF.md`,
`docs/MOLECULE_SCOPE.md`, `docs/PAPER_TO_LEAN.md`, `docs/PROGRESS.md`, and
`scripts/AxiomAudit.lean`.  On precisely these ten paths,
`scripts/verify.sh` passes all ten gates with exit code 0.  The final counts
are 9,225 build jobs, 569 umbrella modules, 570 trust-audited files, a
569-module/1,083-internal-edge import DAG, 4,096 axiom-audited declarations
using only `Classical.choice`, `Quot.sound`, and `propext`, and 6,249
blueprint declarations.  English passes on 15 files, and documentation links
pass on 15 files and 10 local links.  Gate 9 records the expected skip because
the `Examples` tree is absent, and gate 10 is clean.  These final integrated
metrics supersede every pending or source-only metrics qualification above.

The selected-raw source remains frozen at 407 lines/20,198 bytes, one
necessary import, eight public declarations and no private declarations,
SHA-256
`28a41540150212ecaedcd9db14dceafc7a7b9fe2b6247996e9c7037bd3782fff`.
The fixed-tail upper source remains frozen at 1,443 lines/71,793 bytes, one
necessary import, four public theorems, ten private declarations and no
structure, SHA-256
`f4a28c6f68418f02471413cc1687be13936e62084c33508cde2f5cb0ef150c72`.

Integration changes none of the theorem-facing caveats.  The selected actual
branch still needs a measurable inverse-branch presentation, truncated
indicator, and reconstructed `A_L(F)` multiplier; general-layer density and
supported-majorant branch measurability remain explicit.  Strict pair
covariance still needs the unbuilt created-class relabeling, equation-(5.26)
naturality square, and raw equation-(5.25) covariance package; Definition
5.7(2c)'s component-order condition is not known for the arbitrary root-fixed
normalization permutation.  The upper route removes `zeroBoundary` only from
its fixed-`k` class-first endpoints: it constructs no cross-`k`
`majorant_nonroot_l1`, no zero-extended boundary, and no new off-support
identity.  Proposition 5.12 remains open.

### Cross-tail majorant L1 production and order-audit checkpoint

`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1.lean`
is the authoritative cross-tail production source at 538 lines/26,247 bytes,
SHA-256
`426107f0d9c2abfcf3aa463f2148fc956ed196ffc34f22b6ecc3961b114f5f62`.
It has one import, four public theorems, one private theorem, and one private
`SigmaFinite` instance.  Its strict trust-zero warnings-as-errors compile,
9,005-job target build, and public axiom audit pass; the audit reports only
`Classical.choice`, `Quot.sound`, and `propext`.  No new final integrated-
project metric is recorded at this docs-only checkpoint.

The source first proves the generic nonnegative reduction: a pointwise
nonnegative `HasSum`, termwise `AEStronglyMeasurable`, and an integrable
target imply `Definition538IntegralTsumBoundary`, including integrability of
each term and summability of the integrals of the term norms.  It then
specializes this result to the physical sector majorant, identifies the
paper-root zero-extended majorant with that sector majorant on realized
support, derives the zero-extended cross-tail boundary, and supplies the
complete `zeroBoundary` constructor.  The last constructor deliberately
retains joint `AEStronglyMeasurable` for every exact `M`, physical `support`,
`root`, and tail count `k`; measurability known only at identity-normalized
anchors cannot fill this family without a majorant/operator covariance
theorem.

The ignored `tmp/SelectedRawUpperClassFirstScratch.lean` is frozen at 557
lines/27,240 bytes, SHA-256
`c65a7ad122e2e2211268fda97b0567e326ab17a094fabea3289d0b2ec5f5f08f`,
and passes the strict trust-zero warnings-as-errors check.  It is not a
production candidate: finite inverse-branch measurability, the truncated
indicator, and the reconstructed `A_L(F)` multiplier remain geometric or
mechanical inputs, while general-layer density measurability and majorant-
branch measurability remain analytic inputs.

The ignored `tmp/NormalizationOrderPreservingBridgeScratch.lean` is frozen
at 586 lines/28,222 bytes, SHA-256
`ad8101d12062b778605f062c2568d987b670bfe837b451aea47a7357f1d4b0db`,
and also passes the strict trust-zero warnings-as-errors check with only the
permitted axiom trio.  Definition 5.7(2c) requires component-wise physical-
label order preservation, but the identity-orbit equation-(5.37) transport
contains only an arbitrary root-fixed isomorphism and no such certificate.
The scratch constructs a conservative source-dependent point in the full
Remark-5.13 nonroot orbit for which order preservation is provable.  It
cannot flatten that point to the identity orbit, and it still constructs no
created-class relabeling, equation-(5.26) naturality square, or raw flow,
indicator, and `A_L(F)` covariance.  It therefore remains nonproduction.

The locked-paper audit uses Definition 5.7(2c) on page 41, equations
(5.25)--(5.26) on page 44, Remark 5.13 on page 48, and the equation-(5.37)
normalization discussion on pages 48--49.  The proof order remains equation
(5.38), Proposition 4.5(4) applied to the integrated `L1` quantity, equation
(1.11), and then equation (5.39).  Proposition 5.12 remains open.

### Exact nine-path cross-tail integrated closure

The exact staged index consists of `Boltzmann.lean`,
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1.lean`,
`blueprint/lean_decls`, `docs/ASSUMPTIONS.md`, `docs/FABLE5_HANDOFF.md`,
`docs/MOLECULE_SCOPE.md`, `docs/PAPER_TO_LEAN.md`, `docs/PROGRESS.md`, and
`scripts/AxiomAudit.lean`.  On exactly these nine paths,
`scripts/verify.sh` passes all ten gates with exit code zero: 9,226 build
jobs, 570 umbrella modules, 571 trust-audited files, a 570-module/1,084-
internal-edge import DAG, 4,100 axiom-audited declarations using only
`Classical.choice`, `Quot.sound`, and `propext`, and 6,253 blueprint
declarations.  English passes on 15 files; documentation links pass on 15
files and 10 local links.  Gate 9 records the expected skip because the
`Examples` tree is absent, and gate 10 is clean.  These integrated results
supersede every pending or source-only metrics qualification above.

The authoritative cross-tail source remains byte-for-byte frozen at SHA-256
`426107f0d9c2abfcf3aa463f2148fc956ed196ffc34f22b6ecc3961b114f5f62`.
Integration changes none of the theorem-facing caveats: the joint
measurability family over all `M`, `support`, `root`, and `k` remains
explicit and identity-anchor data alone does not fill it; the selected-raw
and pair-covariance inputs recorded above remain open; and neither ignored
scratch is promoted.  Proposition 5.12 remains open.

### CC handoff checkpoint

The current operational summary has been consolidated in `docs/CC_HANDOFF.md`
for transfer to CC.  The mathematical source remains at the clean verified
checkpoint `32b9f28cc06e019f062579cd5591f285b6968a91`; this handoff adds no
theorem, premise, representation, or scratch declaration.  It records the
exact equation-(5.25)--(5.39) chain, the latest production hashes and trust
metrics, the ranked selected-branch, all-representative measurability,
normalization-order, pair-covariance, regular-tail, and final recurrence
frontiers, and the commands required to verify a continuation.

The handoff retains the locked proof order: equation (5.38), Proposition
4.5(4) on the integrated `L1` expression, equation (1.11), then equation
(5.39).  It also retains Remark 5.13's nonconstancy warning and Definition
5.7(2c)'s within-component order condition.  Proposition 5.12 and Theorem 1
remain open.

### Canonical order-preserving equation-(5.37) tail normalization

The selected equivalence between two fixed-cardinality tail subsets in
equation (5.37) is now the canonical increasing enumeration rather than an
arbitrary cardinality-derived bijection.  `definition537TailSubsetOrderIso`
composes the two `Finset.orderIsoOfFin` enumerations, and
`definition537TailSubsetEquiv` is its underlying equivalence, so every
previously proved mapping statement is unchanged; only the selection is
pinned.  The former `Finset.equivOfCardEq` choice is `Trunc.out` of a truncated
equivalence, so no order property of it is provable in either direction;
pinning the selection is what makes the order statements below provable at
all.  Nothing previously proved changes.

Three order statements are new and were not provable before.
`definition537TailSubsetEquiv_lt_iff` gives strict monotonicity of the
subset equivalence, `definition537TailSubsetPermutation_lt_iff_of_mem`
transports it to the extended tail permutation on the first subset, and
`definition537OneBasedRootFixedTailSubsetPermutation_lt_iff_of_retained`
states it on the paper's literal one-based particle labels for the retained
labels named by `Definition537OneBasedRetainedLabel`, covering the root
block, the tail block, and the mixed case.

These are statements about particle labels and the ambient permutation.
They are not the repository's formalization of footnote 8 to Definition
5.7(2c), which is the `order_within_component` field of
`Definition57OrderPreservingNonrootRelabeling`, stated for particle lines of
a molecule related by `Definition57LinesInSameComponent`.  No entailment
between the two is claimed or proved: obtaining one would require realizing
this permutation as a molecule relabeling and identifying that molecule's
line labels with the retained labels.  Locked page 49 restricts `p(M)` to
`[|M|_p]` by appeal to Definition 5.7(2c) while fixing only the set of
non-root labels and explicitly not each individual label, so the paper does
not single out this bijection either.

What this does not do is close seam C.  Definition 5.7(2c) also needs the
exact equation-(5.26) covariance of the raw equation-(5.25) created
operator, and `Definition538PhysicalActualErrorPairOperatorCovarianceBoundary`
is unchanged.  No scratch declaration is promoted and Proposition 5.12
remains open.

### Cross-tail `L1` field of the Tonelli paper-root assembly derived

`Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary`
carried `nonroot_integral_tsum` as a hypothesis: for every exact molecule,
physical support, and paper root, an `L1` series statement across the tail
count whose second half is genuine summability of integrated norms.  The
new module
`Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssemblyCrossTail`
derives that field.

The published cross-tail engine reaches the dominated-convergence argument
only through a complete `Definition538Equation517ActualErrorPostL1Boundary`,
which already contains the field being constructed.  That proof reads
exactly three facts from the boundary, so the three are taken as explicit
hypotheses here: the realization chart and the sector tail integrability,
both already assembly fields, and the physical-majorant `HasSum`, which the
assembly's own retained-lift bridge supplies together with the
equation-(5.35) previous factorial series.  The fixed-tail domination is
restated from the single sector tail integrability it uses, as
`actualErrorFactorialTailTerm_norm_le_physicalMajorant_of_tailIntegrable`.

This is a trade, not an elimination, and the trade is recorded as such in
the module header.  What disappears is analytic: summability of a series of
integrated norms, now proved by dominated convergence against the
equation-(5.32) upper output and transferred to the signed terms by norm
domination.  What the constructor demands in exchange is, in
full: two per-tail-count single-variable `AEStronglyMeasurable` families,
for the majorant term and for the signed actual term; the equation-(5.32)
upper integrable family; and the ambient compatibility and equation-(5.35)
real correlation boundaries, which are not assembly fields although they
already appear as inputs of the assembly's downstream endpoints.  No
entailment either way is claimed: the actual-term measurability family is a
consequence of the removed field, the majorant-term one is not.  Nothing
here supplies measurability, which remains the recorded frontier, and
Proposition 5.12 remains open.

### Adversarial review of the two preceding entries, and its consequences

The two entries above were re-examined by an adversarial review whose task
was to refute them.  The mathematics survived; several documentation claims
did not, and the entries above have been corrected in place.  The three
substantive objections were: the label-order statement was described as
formalizing footnote 8 when the repository already formalizes footnote 8 at
the molecule level and no entailment was proved; `Definition537OneBasedRetainedLabel`
was described as naming `p(M)` with nothing behind that identification; and
the accounting of the cross-tail trade omitted three further inputs.  The
first and third are now documentation-only corrections.  The second is now
a theorem.

`definition537OneBasedRetainedLabel_iff_mem_physicalRetainedLabelSet` proves
that at a strict retained class the abstract retained-label predicate is
exactly membership in that class's physical label set, and
`definition537PhysicalRetainedOneBasedNormalizationPermutation_lt_iff_of_mem_labelSet`
then states the order preservation directly on the class's own physical
labels.  That is the honest paper-facing form of the order statement: it
concerns the labels of `p(M)`, and it still constructs no molecule-level
relabeling certificate.

Separately, `definition55FlowPreimage_finite_of_universallySummable` records
that universal fiber summability already forces every flow fiber to be
finite, by summing the constant function `1`.  Every equation-(5.25)
created-operator realization carries `flowSummable`, so fiberwise
finiteness is not an extra assumption in
`Definition538MeasurableFiniteInverseBranchPresentation`; what that
structure genuinely assumes beyond it is the uniform slot bound valid at
every output together with the measurable selection of branches.  This
sharpens the statement of the measurability frontier without moving it.

Two further records from the same review.  First, three downstream
trust-boundary comments described the equation-(5.37) subset equivalence as
noncanonical; since they reach it through
`definition537TailSubsetPermutation` they became false when the selection
was pinned, and they are corrected here.  Second, the equation-(5.35) real
correlation boundary consumed by the cross-tail constructor itself carries
an assumed signed-series summability field.  That does not affect the
non-circularity of the derivation, whose content is summability of
integrated norms produced from a pointwise `HasSum` and an integrable
dominator, but it is the reason the constructor is not an unconditional
result.

### Two already-proved inputs wired into the Proposition-5.12 recurrence

The uniform physical recurrence took a positive/signed compatibility
premise and, through its boundary, a density-covariance premise.  Both are
theorems of the Definition-4.8 dynamics data that the endpoint and its
boundary constructors had never used.

`proposition512_physicalRecurrence_of_data` states the same displayed
recurrence and upper bound with the compatibility supplied by
`definition48GrandCanonicalPositiveSignedCompatibility_of_data`, which is
unconditional.  `Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses_firstLayer`
constructs the boundary at `i.1 = 0` with neither the upper-orbit
summability premise, already removed by `of_finiteErrorClasses` from
finiteness of the error orbit, nor the density-covariance premise, which at
paper layer `1` is `definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer`
because the preceding density is then the equation-(1.7) initial density.

This is bookkeeping made honest, not new mathematics, and it does not move
the frontier.  The `sourceAssembly` field is untouched and still
transitively contains the open normalization-order covariance, the regular
equation-(5.38) tail, and the actual-branch measurability data, so no
inhabitant of the recurrence boundary is claimed.  Proposition 5.12 remains
open.

### Footnote-8 certificates from ambient label permutations

The adversarial review recorded that the equation-(5.37) order statement was
about labels only, with no lemma turning it into the repository's
molecule-level footnote-8 certificate.  This module supplies the missing
construction in general form.

`LabeledMolecule.postcomposeLabels` is the relabeling actually used
throughout Section 5.3: the carrier and every line identity are fixed and
only the label attached to each line is composed with a permutation of the
ambient labels.  `Definition57OrderPreservingNonrootRelabeling.ofLabelPostcomposition`
then builds the Definition-5.7(2c) certificate from two conditions on that
permutation, namely that it fixes every root label and that it is increasing
on the labels the molecule carries.  The second condition ignores
components, so it is stronger than footnote 8 asks;
`ofLabelPostcomposition_withinComponent` takes the component-restricted
hypothesis that footnote 8 literally states.

This is the general bridge, not an instantiation.  Nothing here asserts
equation (5.15), which remains the realization boundary that quantifies over
such relabelings, and nothing here connects the certificate to the
equation-(5.37) normalization; that instantiation needs the ambient
permutation's action on the class's own label set and is not performed yet.

### The equation-(5.37) normalization is a Definition-5.7(2c) relabeling

`definition537PhysicalRetainedNormalizationOrderPreservingRelabeling` closes
the gap the adversarial review recorded.  For every representative of a
strict retained class, the equation-(5.37) normalization permutation is an
order-preserving non-root relabeling in the exact sense of
`Definition57OrderPreservingNonrootRelabeling`, so it is a relabeling of the
kind Definition 5.7(2c) on locked page 41 transports the Penrose operator
along.

Both conditions come from results already recorded.  Root labels are fixed
because the permutation is the identity on `[1,s]` and a retained class's
root label set is exactly that interval.  Order is preserved because the
tail-subset equivalence is the increasing enumeration, giving strict
monotonicity on the class's own physical label set, and the ambient
extension to `ℕ` agrees with the one-based permutation at every carried
label.

The chain from here to the reindexing boundary is not closed.  Locked page
49 restricts `p(M)` to `[|M|_p]` by appeal to Definition 5.7(2c), but the
aggregate identity `subset_eq_normalized` of
`Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary` also needs
equation (5.15) at the relevant Penrose realization and the identification
of the normalized subset aggregate with the relabeled one.  Neither is
supplied here, and Proposition 5.12 remains open.

### The subset normalization is a Definition-5.7(2c) relabeling

Equation (5.37) compares the aggregate at an arbitrary admissible tail
subset with the aggregate at the normalized subset of the same class, and
the comparison map is the root-fixed extension of the selected tail-subset
equivalence.  `Definition537SubsetRetainedMolecule.orderPreservingRelabeling`
shows that on any molecule labelled inside the source subset this map is an
order-preserving non-root relabeling in the exact sense of
`Definition57OrderPreservingNonrootRelabeling`.

The labelling situation of a placement is taken as an explicit hypothesis:
labels are ambient one-based labels, retained by the source subset, and root
lines carry root labels.  The ambient extension of the one-based permutation
to the natural numbers is introduced with its agreement, root-fixing, and
order statements, so the certificate is available at the bare subset-pair
level that the regular and error integrated-subset aggregates use, not only
for a strict retained class.

This does not prove the aggregate identity.  The `subset_eq_normalized`
field of `Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary`
compares two double series of integrals; besides this relabeling it needs
equation (5.15) at the relevant Penrose realization, the placement and
discarded-complement fiber correspondences, and the measure-preserving
coordinate change.  None of those is supplied, and Proposition 5.12 remains
open.

### Root-free majorant measurability for the cross-tail assembly

The cross-tail constructor asked for single-variable strong measurability of
the majorant factorial tail term for every molecule, support, paper root and
tail count.  That term is `1/k!` times an integral over the discarded tail,
so its measurability in the retained non-root coordinates is measurability of
a Bochner marginal.
`definition538Equation517PhysicalMajorantFactorialTailNonroot_aestronglyMeasurable_of_full_measurable`
obtains it from the already-proved joint statement, whose hypothesis is
full-output measurability of the operator on the ambient configuration space
and does not mention the paper root.
`...TonelliAssemblyBoundary.of_upperIntegrable_fullMeasurable` is the
resulting constructor.

This is deliberately recorded as not being a weakening.  Full-output
measurability implies the per-root marginal family and not conversely, so the
new constructor asks for a logically stronger input.  What it buys is shape:
the per-root product-space family is not produced by anything in the tree,
whereas full-output measurability is exactly what the finite inverse-branch
reduction produces, so the chain can now be continued downward from
`definition538PhysicalActualErrorPaperRootSupportedMajorant_full_measurable_of_finiteBranches`.

The honest limit is unchanged.  That reduction terminates at the
`discardedBlock` field of the paper-root error majorant boundary, a bare
operator whose only companion is a termwise `O1` bound, so the residual
premise cannot be pushed below per-fiber measurability.  The signed
actual-term family is still per-root, no measurability is constructed, and
Proposition 5.12 remains open.

## Reduce the majorant measurability input to one condition per discarded branch

`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorMajorantBranchMeasurability.lean`
closes the gap between the two ends of the paper-root measurability chain.

`definition536Equation517PhysicalActualErrorPaperRootSectorMajorant_measurable_of_finiteBranches`
proves full-output measurability of the sector majorant from measurability of
each discarded branch.  The proof runs the identification in the direction the
adapter already had: the sector majorant is the zero-extended supported
majorant through the separately supplied equation-(5.6) full-flow bridge, the
zero extension is discharged on realized support, and the supported majorant
is the finite enumerated sum of
`definition538PhysicalActualErrorPaperRootSupportedMajorant_full_measurable_of_finiteBranches`.
The identification lemma
`Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary.zeroExtendedMajorant_eq_sectorPhysicalMajorant`
was private to the zero-extended post-L1 adapter and is now public so that
both routes can use it; its statement and proof are unchanged.

`...TonelliAssemblyBoundary.of_upperIntegrable_branchMeasurable` is the
resulting constructor.  Unlike the previous step this one is not a change of
logical strength in either direction: the enumeration is a genuine
`Definition55FiniteEnumeration`, so the branch family and the full-output
family carry the same information.  What changes is granularity.  The branch
form is stated at exactly the level at which the operators are supplied, so
the hypothesis is now expressed in the vocabulary of the source data rather
than in the vocabulary of the assembled majorant.

The honest limit is the one already recorded, now reached.  A branch is
`unsignedBlock.comp` applied to a value of the `discardedBlock` field of
`Definition510Equation517PhysicalPaperRootErrorMajorantBoundary`, a bare
`Definition57LinearOperator` whose only companion is the termwise
`Definition16OperatorO1` bound.  With no measurable structure on the
Definition-5.3 truncated molecule events and no measurability field on any
Definition-5.7 operator, branch measurability cannot be derived and stays an
explicit named hypothesis.  The signed actual-term family is unchanged,
no measurability is constructed, and Proposition 5.12 remains open.

## Correction: the concrete equation-(5.39) source assembly is already constructible

An earlier working note in this session recorded that
`Definition539PhysicalConcreteSourceOrbitAssemblyBoundary` had no constructor
anywhere in the tree.  That is false, and nothing in the committed
documentation ever claimed it; the note was never landed and is corrected here
so that the next reader does not repeat the search.

Two constructors already exist.
`Definition539PhysicalConcreteSourceOrbitAssemblyBoundary.of_finiteClasses`
(`Proposition512Equation539PhysicalConcreteSourceOrbitFiniteSummabilityProvenance.lean`)
builds the assembly at one paper root from a single integrated
normalized-tail reindexing boundary, the regular fixed-class source-orbit
bridges, and the actual source-tail marginal bridges, discharging both
flattened-orbit summability fields from finite Definition-5.11 quotients.
`definition539PhysicalConcreteSourceOrbitAssemblyFamily_of_sourceCoherentReindexing_finiteClasses`
(`Proposition512Equation539PhysicalConcreteSourceOrbitAssemblyFamily.lean`)
lifts that to every paper root and additionally derives the actual bridges
from the same rootwise reindexing boundary through the source-coherent Fubini
chain.

A draft module adding `of_bridges` and `of_sharedReindexing` was written and
compiled during this cycle and then discarded, because `of_finiteClasses`
already takes exactly one shared reindexing boundary and asks strictly less.
The remaining open inputs of the assembly are therefore not the assembly
itself but its arguments: the rootwise integrated normalized-tail reindexing
family, and the regular fixed-class source-orbit bridges with their Penrose
blocks, strict factorizations, placement bridges, post-`L1` covariance, and
integral--series interchange data.

## Equation (5.33) at one paper root from class-first data only

`Boltzmann/HardSphere/Proposition512Equation533PaperRootClassFirstEndpoint.lean`
adds `definition512Equation533_of_integratedFullFlowL1_paperRootClassFirst`.

The two strict paper-root equation-(5.33) endpoints each take the regular
realized-support bridge and the actual ambient bridge as opaque structures,
and neither endpoint had any consumer in the tree.  Both bridges do have
constructors, so this composition was available and had simply not been made.
The one existing composition of the regular constructor,
`definition512Equation539PhysicalOrbitAssemblyBoundary_of_integratedFullFlowL1_paperRootClassFirst`,
targets the orbit-assembly boundary through the generic non-paper-root actual
assembly, not the equation-(5.33) endpoint.

The regular bridge is now built by
`...RealizedRegularSupportBridgeBoundary.of_integratedFullFlowL1_canonicalNormalization_finiteClasses`,
which supplies the aligned permutation transport, the Penrose series
compatibility, and the flattened-target summability.  The actual bridge is
built by
`definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_classFirst_finiteOrbit`,
which supplies every source-tail marginal bridge and the flattened actual
orbit summability from the class-first boundary alone.  The positive/signed
compatibility is an implicit argument of the endpoint determined by the
supplied actual bridge; it is instantiated here at the family generated by
the Definition-4.8 dynamics data.

No new mathematics is proved in this module: every discharge is performed by
the constructors it invokes.  Relative to the endpoint it delegates to the
composed statement does ask for strictly less, and what remains is carried
through verbatim -- the regular and actual class-first boundaries, the
FullFlow/L1 family, the off-support target vanishing, the permutationwise
integral--series interchange, and the equation-(5.15), density-invariance,
regular-integrability, upper-naturality, and upper-integrability families.

This also sharpens the recorded frontier.  On the actual branch the residual
input is now exactly `Definition538PhysicalPaperRootActualErrorClassFirstBoundary`,
whose three fields are fixed-tail integration, the support-conditional subset
covariance, and absolute summability on the class-first shifted carrier; the
covariance field is the open Definition-5.7(2c) reduction.  On the regular
branch the residual inputs are the class-first boundary, the FullFlow/L1
family, the off-support vanishing, and the interchange boundary.  Proposition
5.12 and Theorem 1 remain open.

## Carrier invariance under ambient label postcomposition

`Boltzmann/HardSphere/Definition57PostcomposeLabelsCarrierInvariance.lean`
begins the equation-(5.37) subset-normalization route at its structural end.

The normalization that `subset_eq_normalized` quantifies over moves a retained
representative by postcomposing its labels with an ambient permutation.  For
that to be an operation on `Definition510Equation517PhysicalRetainedRepresentative`
at all, the two defining conditions must survive it.  Both are now proved.

The `F_Lambda` and `F_Lambda^err` representative predicates survive
postcomposition by any permutation that fixes every root label.  The reason is
structural and is worth recording: postcomposition leaves `M.data`
definitionally unchanged, so single-layerness, the component and cluster
conditions, the cluster bounds, the forest condition, the component cluster
numbers, and the vanishing link count are literally the same propositions, and
only the root-label initial segment needs an argument.  That argument is the
image of a finite set under a permutation that is pointwise the identity on
it.  The ambient label bound survives whenever the permutation maps
`Finset.Icc 1 N` into itself.

Together these give
`Definition510Equation517PhysicalRetainedRepresentative.postcomposeLabels`,
the action of a root-fixing bound-preserving ambient permutation on retained
representatives, whose underlying molecule data is unchanged.  The physical
retained label set of the moved representative is proved to be the image of
the original one, which is the identity the equation-(5.37) admissible tail
subset is read off.

This is the first structural step of that route and nothing more.  The module
does not connect the action to the already available normalization permutation
`definition537TailSubsetNormalizationNatPermutation`, does not identify the
tail subset the action produces, and does not descend the action to the
retained quotient.  The aggregate covariance hypothesis `subset_eq_normalized`
is untouched, and Proposition 5.12 remains open.

## The ambient label action on retained classes

`Boltzmann/HardSphere/Definition57PostcomposeLabelsRetainedClassAction.lean`
carries the equation-(5.37) subset-normalization route from representatives to
classes.

The previous module's action on retained representatives carried two linewise
hypotheses that mentioned the representative.  Both are replaced by one
condition on the permutation alone,
`Definition537AmbientNormalizationPermutation`: fix `Finset.Icc 1 s` pointwise
and map `Finset.Icc 1 N` into itself.  Every retained representative has its
root labels equal to `Finset.Icc 1 s`, so at any single representative the
first clause and the linewise hypothesis say the same thing; stated on the
permutation alone it says it uniformly, which is what descent needs.

Descent itself is `Quotient.map` against the proof that postcomposition is
functorial for physical-label-preserving isomorphisms: the same data
isomorphism works and the label equality is the original one with the
permutation applied to both sides.  This gives
`Definition510Equation517PhysicalRetainedClass.normalize`.

Two consequences are then available at class level.  The physical retained
label set of a normalized class is the image of the original retained label
set, and membership in the equation-(5.37) admissible tail subset of a
normalized class is membership of `s + 1 + index` in that image.

Finally the actual normalization permutation
`definition537TailSubsetNormalizationNatPermutation` is proved admissible at
ambient count `s + n`, so it does act on retained classes.  Root fixing is the
existing extension lemma; the ambient bound is preserved because the
permutation extends a permutation of the ambient label subtype itself.

What is still missing on this route: that the normalized class carries the
normalized tail subset rather than merely the image of the original one, the
behaviour of the Definition-5.11 image under the action, and hence the
placement-fiber bijection.  The aggregate covariance hypothesis
`subset_eq_normalized` is untouched, and Proposition 5.12 remains open.

## The normalized class carries the normalized tail subset

`Boltzmann/HardSphere/Definition537NormalizedTailSubsetTransport.lean`
completes the tail-subset step of the equation-(5.37) subset-normalization
route and settles the Definition-5.11 step at representative level.

`definition537PhysicalNonrootTailSubset_normalize` proves that the
normalization permutation sends a retained class whose admissible tail subset
is the first fixed-cardinality subset to one whose tail subset is the second.
Two facts drive it.  On the paper label `s+1+i` of a tail coordinate the
permutation is the one-based tail action, recorded here as
`definition537TailSubsetNormalizationNatPermutation_tail`, so it is `s+1+j`
for the image `j` of `i` under the selected tail permutation, which carries
the first subset onto the second.  Every other retained label is a root label,
which the permutation fixes and which therefore cannot become a tail label;
that case uses the class-level ambient bound on physical retained labels.

The Definition-5.11 half is then proved for representatives.  Definition-3.3
equivalence constrains labels only on root lines, so a root-fixing ambient
permutation leaves the Definition-5.11 error class of a representative
unchanged, witnessed by the identity data isomorphism.  This step needs no
order condition.  That does not make the Definition-5.7(2c) certificate
redundant: the order condition is what covariance of the source operator under
the relabeling will require, which is a different statement and is not proved
here.

What is still missing on this route: the Definition-5.11 invariance is proved
for representatives and not yet transported through the retained-class
projection, so the placement-fiber bijection is not yet available.  The
aggregate covariance hypothesis `subset_eq_normalized` is untouched and
Proposition 5.12 remains open.

## The equation-(5.37) placement-fiber correspondence

`Boltzmann/HardSphere/Definition537NormalizedRetainedFiberProjection.lean`
completes the structural half of the equation-(5.37) subset-normalization
route: the placement fibers over any two admissible tail subsets of one
Definition-5.11 error class are equivalent.

A point of the fiber is a retained class carrying two pieces of data, that it
is an error class and that its Definition-5.11 image is the given class.  Both
survive the ambient label action: the first because the underlying
representative predicate does, the second because Definition 3.3 constrains
labels only on root lines, which the previous module established for
representatives and which is transported here through the retained-class
projection.

The action also has a composition law.  Two successive ambient permutations
act as their composite, and an action pointwise the identity on the physical
retained label set does nothing.  With those, the round trip is proved: the
two normalization permutations compose to the identity on every physical
retained label of a class carrying the first tail subset.  On root labels both
are the identity; on the tail label `s+1+i` they are the two tail
permutations, which are mutually inverse on the first subset because both are
built from the same increasing enumerations.

`definition537PhysicalErrorTailPlacementFiberNormalizeEquiv` is the resulting
equivalence, with the two normalization directions as its two maps.

This is the (b) half of the reduction plan for `subset_eq_normalized`.  The
remaining half is (a), pointwise covariance of the source tail term under the
relabeling, which is the genuine Definition-5.7(2c) content and is not proved
here.  The earlier survey finding stands that no measure-preserving coordinate
change is involved, because the source tail term depends on the tail
configuration only through the appended output, which both subsets share.  The
aggregate hypothesis `subset_eq_normalized` is untouched and Proposition 5.12
remains open.

## Subset normalization from pointwise covariance

`Boltzmann/HardSphere/Definition537SubsetPointwiseCovariance.lean` completes
the reduction of the equation-(5.37) subset covariance.

The paper-root actual-error class-first boundary carried that covariance as an
equality of complete integrated aggregates, a statement about a series of
integrals over a placement fiber.  With the placement-fiber correspondence of
the previous module, the aggregate equality follows from a single pointwise
identity: at each placement and each tail configuration, the source tail term
at the given subset equals the source tail term at the moved placement over
the other subset.  `Definition537PhysicalActualErrorSubsetPointwiseCovariance`
is that identity as a named interface,
`definition537PhysicalActualErrorIntegratedSubsetSourceTerm_eq_of_pointwiseCovariance`
performs the reduction by reindexing the series along the fiber equivalence
and matching integrands, and
`...SupportConditionalSubsetCovarianceBoundary.of_pointwiseCovariance` builds
the boundary from the pointwise family.

This is a change of shape, not a removal of a hypothesis.  The aggregate
covariance is replaced by a pointwise covariance family of the same logical
status, still a visible assumption; `subset_eq_normalized` is not proved and
Proposition 5.12 is not made unconditional.  What is gained is that the
residual assumption no longer mentions a series or an integral.

The pointwise identity is the genuine Definition-5.7(2c) content read at one
placement: the retained actual-error source operator takes the same value at a
retained class and at its image under the equation-(5.37) normalization.  That
normalization is the relabeling for which
`Definition537SubsetRetainedMolecule.orderPreservingRelabeling` supplies a
Definition-5.7(2c) certificate, but the link between the placement-fiber
correspondence used here and that certificate is not formalized, and the
identity itself is not proved.

The earlier survey finding is confirmed by the completed proof: no
measure-preserving coordinate change appears anywhere in the reduction,
because the source tail term depends on the tail configuration only through
the appended ambient output, which both subsets share.  The subsets differ
only in which retained class indexes the operator.

## The normalization action is a Definition-5.7(2c) relabeling

`Boltzmann/HardSphere/Definition537NormalizationIsOrderPreserving.lean` closes
a gap that the previous entry recorded explicitly.

The placement-fiber correspondence moves a retained representative by
postcomposing its labels with the equation-(5.37) normalization permutation.
The repository already had a Definition-5.7(2c) certificate for that
permutation, but only for molecules assumed to be labelled inside the source
tail subset, and the link between the two was not formalized.

`Definition537SubsetRetainedMolecule.ofRetainedRepresentative` supplies the
missing hypothesis.  A retained representative whose class carries the first
admissible tail subset is labelled inside that subset: every label lies in the
ambient bound because the representative carries that bound, every root line
carries a root label because the root labels are the initial segment, and
every label is a root label or the label of a tail coordinate of the subset,
the last because the tail subset is exactly what the physical retained label
set records.

`definition537NormalizeRepresentative_orderPreservingRelabeling` is the
consequence: the action used by the placement-fiber correspondence is an
order-preserving non-root relabeling from the representative onto the
normalized representative, with the footnote-8 within-component order field
included.

This is a bridge between two existing objects.  No covariance of any source
operator is proved, the pointwise covariance hypothesis
`Definition537PhysicalActualErrorSubsetPointwiseCovariance` is untouched, and
Proposition 5.12 remains open.

A survey done for this entry also settles a question the previous cycle left
open: the source data carries no relabeling-invariance field.
`Definition536Equation517PhysicalAmbientSourceData` has only its core
equation-(5.25) operators, their pointwise summability, and the full-flow
identity, and the equation-(5.26) pair classes are quotients by
label-preserving physical isomorphism, which does not identify a class with
its relabeling.  So the pointwise covariance cannot be definitional and a
genuine invariance input is required.

## The equation-(5.37) covariance as a Definition-5.7(2c) source invariance

`Boltzmann/HardSphere/Definition537OrderPreservingSourceInvariance.lean`
restates the last residual of the equation-(5.37) subset covariance as a
single property of the source data.

The reduction had left a pointwise identity indexed by an admissible tail
subset, a placement in its fiber, and a tail configuration.  The previous
module identified the map that identity compares along as a Definition-5.7(2c)
order-preserving non-root relabeling.  `Definition57OrderPreservingRelatedRetainedClass`
records when two strict retained classes have representatives related by such
a relabeling, and `definition537OrderPreservingRelated_normalize` proves a
class carrying an admissible tail subset is so related to its normalization.

`Definition536Equation517PhysicalRetainedActualErrorOrderPreservingInvariance`
is the resulting source-level property: the retained actual-error source
operator depends on its retained class only up to Definition-5.7(2c)
relabeling.  It implies the pointwise covariance at every pair of admissible
tail subsets, and hence, through the previously landed constructor, the
support-conditional subset covariance boundary.

This is a change of shape, not a removal of a hypothesis.  The invariance is a
visible named assumption and nothing becomes unconditional.  It is also,
deliberately, logically stronger than the pointwise family it discharges,
because it quantifies over all related pairs of retained classes rather than
only over those arising from an equation-(5.37) normalization.  It is stated
that way because that is the form the paper asserts and the form in which it
could be established once for the source data.

What has been achieved across the equation-(5.37) covariance line is a change
of the residual assumption from an equality of series of integrals, indexed by
subsets, to one invariance property of the source operators with no analytic
content.  What has not been achieved is any proof of that invariance.
Proposition 5.12 remains open.

## Equation (5.33) at one paper root from the concrete regular majorant

`Boltzmann/HardSphere/Proposition512Equation533PaperRootConcreteMajorantEndpoint.lean`
replaces one abstract premise of the paper-root class-first endpoint by the
concrete data the paper's argument actually uses.

The endpoint took the permutationwise interchange of the regular tail series
with its nonroot integral as an input.  That input already had a proved
reduction: the concrete factorized equation-(5.29) realization dominates every
regular tail summand by a weighted unsigned majorant, so an `L1` boundary for
the majorant, measurability of the signed summands, and the equation-(5.10)
truncated-multiplier provenance give the interchange.  The two are composed
here.

This is a change of shape of one premise, not a removal of a hypothesis.  The
three replacement inputs together imply the interchange boundary, so the new
premise set is at least as strong as the old one; what is gained is that they
are the concrete data of the dominated-convergence route rather than its
conclusion.  Every other premise, including both class-first boundaries and
the off-support target vanishing, is carried through verbatim, and Proposition
5.12 is not made unconditional.

A survey done for this entry records the state of the regular branch.  The
class-first boundary
`Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary` has five
fields -- the Penrose block, the source factorization, the integral
reindexing, the local orbit on realized support, and absolute product
summability of the zero-extended shifted orbit term -- and none of them has a
provenance constructor.  Neither does
`Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary`.
The off-support target vanishing remains genuine mathematics: the target
`k`-term is a finite permutation sum of integrals, not a case split on
support, so it cannot be discharged by a `dif_neg`.

## Equation (5.33) at one paper root from canonical data and the 5.7(2c) invariance

`Boltzmann/HardSphere/Proposition512Equation533PaperRootCanonicalInvarianceEndpoint.lean`
wires the equation-(5.37) covariance line into the equation-(5.33) endpoint.

The endpoint still took the actual-error class-first boundary as an opaque
input.  A survey for this entry found that boundary already has a full
provenance constructor,
`...ClassFirstBoundary.of_paperRoot_canonicalJointL1_fullTailNormalization_finiteErrorClasses`,
which builds all three of its fields -- fixed-tail integration, the
support-conditional subset covariance, and absolute summability on the
class-first shifted carrier -- from canonical joint-`L1` measurability,
integrability of the canonical norm marginals, full-tail normalization
residuals, finiteness of the Definition-5.11 error quotient, and the
covariance boundary.  The covariance input is exactly what the preceding
commits reduced to a single Definition-5.7(2c) invariance of the retained
actual-error source operator.

`definition512Equation533_of_integratedFullFlowL1_paperRootCanonicalInvariance`
composes them.  Its actual side now reads canonical `L1` data plus that one
invariance, and its regular side is unchanged from the concrete-majorant
endpoint, dominated-convergence inputs included.  This is the first place
where the equation-(5.37) line is connected to the endpoint at all.

This is a change of shape, not a removal of a hypothesis.  The replacement
inputs together imply the class-first boundary, so the new premise set is at
least as strong as the old one.  The invariance is still a visible named
assumption, no proof of it is claimed, and Proposition 5.12 is not made
unconditional.

The same survey resolves the two actual-branch residuals recorded last cycle:
`integration` and `shifted_product_norm_summable` are not open gaps but
consequences of that provenance constructor, so the open actual-branch inputs
are the canonical `L1` data, the normalization residuals, and the invariance.

## Equation (5.33) at one paper root at the first layer

`Boltzmann/HardSphere/Proposition512Equation533PaperRootFirstLayerEndpoint.lean`
specializes the canonical-invariance endpoint to paper layer `1`.

There the preceding equation-(5.32) density is the zero-layer ordered product,
that is the equation-(1.7) initial density, whose invariance under finite
coordinate equivalences is already a theorem.  The endpoint therefore carries
no density-invariance premise.

This one is a removal of a hypothesis, not a change of shape: the deleted
premise is discharged by a proved theorem and every other input is carried
through verbatim.

One caveat is recorded in the module.  The density invariance occurs inside
the displayed conclusion, as an argument of the equation-(5.32) charted signed
term and of the upper term, so the specialized statement reads with that
specific proof term in place of the former variable.  Proof irrelevance means
no mathematical content changes, but the displayed statement is the instance
at that proof rather than one quantified over it.

A survey done for this entry also maps the route that would discharge two of
the three fields of the regular `integration` boundary.  Its `index_countable`
and `integral_norm_summable` would both follow from finiteness of
`Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex`, and that
index is a sigma over the finite Definition-5.11 regular quotient, the finite
admissible tail subsets, a realized placement fiber that is a subtype of the
already finite broad placement fiber, and a realized complement fiber that is
a subtype of the paper-root realized regular pair class.  The broad
counterpart `definition537PhysicalRegularPairTailFiberIndex_finite` is proved;
the missing links are finiteness of the paper-root realized pair class and the
two subtype transports, and the relevant broad lemmas are currently private.

Proposition 5.12 remains open: the regular class-first boundary, the
FullFlow/L1 family, the off-support target vanishing, the
dominated-convergence inputs, the canonical actual `L1` data, and the
Definition-5.7(2c) source invariance all remain.

## Finiteness of the realized regular fixed-tail index

`Boltzmann/HardSphere/Proposition512Equation537PhysicalPaperRootRealizedRegularTailFinite.lean`
proves that the paper-root support-only regular fixed-tail index is finite, and
uses it to discharge two of the three fields of the realized regular
integral-reindexing boundary.

The broad regular fixed-tail index was already known to be finite.  The
realized index has the same four coordinates with the last two cut down to the
classes actually realized by paper-root created classes, and each cut is a
subtype transport.  The realized regular pair class injects into the broad
regular pair quotient by forgetting that its representative lies in the
realized range; the realized complement fiber is a subtype of the realized
pair class; and the realized placement fiber is a subtype of the broad
placement fiber.  The last of these needed
`definition537PhysicalRegularTailPlacementFiber_finite`, which was private to
the broad finiteness module and is now public with its statement and proof
unchanged.

`...RealizedRegularIntegralReindexingBoundary.of_termIntegrable` is the
consequence: the boundary is constructed from termwise integrability alone,
because countability of its carrier and summability of its integrated norms
are now theorems.

This is a removal of two hypotheses, not a change of shape.  Both deleted
fields are proved outright from finiteness; the third field is carried through
unchanged, and no other input of any downstream endpoint is affected.

The recorded route from the previous entry is thereby completed.  What remains
open on the regular class-first boundary is its Penrose block, its source
factorization, the termwise integrability inside its integral reindexing, its
local orbit on realized support, and its shifted product-norm summability;
Proposition 5.12 remains open.

## The regular class-first boundary from termwise integrability

`Boltzmann/HardSphere/Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirstFinite.lean`
carries the finiteness result of the previous entry up to the class-first
level.

`...RealizedRegularClassFirstBoundary.of_termIntegrable` constructs the
paper-root regular class-first boundary with its integral-reindexing input
reduced to integrability of each realized regular source tail term.  A user of
the equation-(5.33) endpoint no longer supplies a packaged reindexing boundary
at every ambient tail count.

Two hypotheses are removed and nothing else moves.  The Penrose block, the
source factorization, the local orbit on realized support, and the shifted
product-norm summability are carried through verbatim.

It is worth recording why finiteness stops here.  The shifted carrier is
indexed by a Definition-5.11 regular class together with a tail count ranging
over all of the natural numbers.  The class factor is finite, but the tail
factor is not, so the shifted product-norm summability is a genuine analytic
statement and cannot be obtained the way the two reindexing fields were.

A survey done for this entry records one further fact for the regular branch.
The regular local orbit boundary carries an `aggregateCovariance` field, of
type `Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary`,
which is the regular counterpart of the equation-(5.37) subset covariance that
the actual branch reduced to a Definition-5.7(2c) source invariance.  The
reduction machinery built for the actual branch is stated for the error
retained classes and their placement fibers, so a regular analogue would need
the corresponding regular constructions; none of that is claimed here.

Proposition 5.12 remains open.

## The regular branch of the ambient label action

`Boltzmann/HardSphere/Definition537RegularNormalizedRetainedProjection.lean`
carries the equation-(5.37) normalization action across to the regular branch,
and obtains the regular placement-fiber correspondence.

The architecture built for the error branch pays off here.  The action itself,
its descent to the retained quotient, the transport of the admissible tail
subset, and the round trip between two subsets were all stated on the common
strict retained quotient, so they apply to either branch unchanged.  Only two
branch-specific facts were missing, and both are the exact mirror images of
their error counterparts, because the two branches are cut out of the same
quotient by `Quotient.liftOn` of the corresponding representative predicate.

`Definition57ExactIsFRepresentative.postcomposeLabels` and
`definition511FClass_postcomposeLabels` are the representative-level halves;
`definition510Equation517PhysicalRetainedClassIsRegular_normalize` and
`definition510Equation517PhysicalRegularRetainedClassToDefinition511F_normalize`
transport them through the retained-class projection.  As on the error side the
Definition-5.11 half needs no order condition: Definition-3.3 equivalence
constrains labels only on root lines.

`definition537PhysicalRegularTailPlacementFiberNormalizeEquiv` is the
consequence: the equation-(5.37) regular placement fibers over any two
admissible tail subsets of one Definition-5.11 regular class are equivalent.

Nothing analytic is claimed.  The regular pointwise covariance of the source
tail term is not proved, so the regular aggregate covariance boundary
`Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary`
is untouched, and Proposition 5.12 remains open.

## Realized regular subset covariance from a pointwise family

`Boltzmann/HardSphere/Definition537RealizedRegularSubsetPointwiseCovariance.lean`
reduces the regular counterpart of the equation-(5.37) subset covariance to a
pointwise identity, as was done on the error branch.

This entry begins by correcting the previous one.  That entry recorded, as an
obstacle, that the regular source tail term is indexed by a full equation-(5.26)
pair class rather than a retained class, because its discarded-complement
coordinate stays external.  That observation is true of
`definition537PhysicalRegularEquation517SourceTailTerm`, and it is irrelevant
here: the aggregate covariance boundary is instantiated at
`definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral`,
whose integrand depends on its placement only through the realized retained
class, the discarded complement having already been collapsed by the
factorization boundary.  On the object that matters the two branches are
parallel after all.

The genuine obstacle is elsewhere, and it is the one place where the regular
branch is strictly harder.  The realized placement fiber puts support into the
type, as a `Set.range` membership of its retained class, whereas the error
boundary keeps support in a premise that its reduction passes through
untouched.  The transported realized placement therefore cannot be written down
without knowing that the ambient label action preserves that membership.
`Definition537PhysicalPaperRootRealizedRegularNormalizationSupport` records
that as a named hypothesis, stated without reference to a tail subset so that
one hypothesis serves both directions of the round trip.  It is not proved:
discharging it would need an ambient label action on the equation-(5.25)
paper-root created classes together with functoriality of the chosen
equation-(5.26) split under relabeling, which is a separate body of work.

Given that hypothesis, the realized placement-fiber correspondence follows from
the broad regular one landed in the previous entry, its round trip is the
common retained-quotient one, and the aggregate equality follows from the
pointwise family by reindexing the series and matching integrands.
`...SubsetAggregateCovarianceBoundary.of_pointwiseCovariance` is the resulting
constructor.

This is a change of shape and it raises the assumption count from one to two.
Neither the pointwise covariance nor the support transport is proved, and
Proposition 5.12 remains open.

## The realized regular covariance as a Definition-5.7(2c) invariance

`Boltzmann/HardSphere/Definition537RealizedRegularOrderPreservingInvariance.lean`
completes the regular counterpart of the equation-(5.37) covariance line.

`Definition537PhysicalPaperRootRealizedRegularFactorizedOrderPreservingInvariance`
is the source-level property: the supported factorized operator depends on its
realized retained class only up to Definition-5.7(2c) relabeling.  The relation
it quantifies over is the same common-layer
`Definition57OrderPreservingRelatedRetainedClass` the error branch uses.  It
implies the realized regular pointwise covariance at every pair of admissible
tail subsets, and hence, through the constructor landed with the previous
entry, the realized regular subset aggregate covariance boundary.

Two differences from the error branch have to be stated plainly.

The error invariance is a property of a field of the source data, the retained
actual-error operator.  This one is a property of an operator the factorization
*boundary* supplies: the supported factorized operator is the Penrose block at
the retained class composed with the supported discarded-block operator, and
the factorization boundaries at two different retained classes are
independently chosen structures, with their own enumerations of their own
complement fibers and their own discarded blocks.  So this invariance asserts
strictly more than invariance of the Penrose block: it also asserts that two
independently chosen discarded-block sums agree.  Nothing in the factorization
family forces that, and it is not proved here.

The support-transport hypothesis introduced with the pointwise reduction is
also still carried, and discharging it remains a separate body of work.

This is a change of shape, not a removal of a hypothesis, and nothing becomes
unconditional.

With this the regular branch stands where the error branch stands.  On both,
the equation-(5.37) subset covariance has been changed from an equality of
series of integrals indexed by admissible tail subsets into a Definition-5.7(2c)
invariance of an operator, with no analytic content; on the regular branch that
is accompanied by the additional support-transport hypothesis that the error
branch does not need.  Neither invariance is proved, and Proposition 5.12
remains open.

## The realized regular local orbit and class-first boundaries from the invariance

`Boltzmann/HardSphere/Definition538RealizedRegularLocalOrbitInvariance.lean`
carries the regular Definition-5.7(2c) invariance up two levels.

`...LocalOrbitBoundary.of_orderPreservingInvariance` supplies the local orbit
boundary's aggregate covariance field from the factorized invariance together
with the support-transport hypothesis; its representative witness and its
realized placement orbit boundary are unchanged inputs.

`...ClassFirstBoundary.of_termIntegrable_orderPreservingInvariance` combines
that with the termwise-integrability reduction of the integral-reindexing
field, so the paper-root regular class-first boundary is now reachable from:
the Penrose block, the source factorization, termwise integrability, a
representative witness at each supported class and tail count, the
support-transport hypothesis and the factorized invariance at each ambient tail
count, a realized placement orbit boundary at each supported pair, and the
shifted product-norm summability.  The support and invariance inputs are
indexed by the ambient tail count alone, since neither depends on the
Definition-5.11 class.

On the covariance side this is a change of shape that raises the count of
covariance-related assumptions from one to two, and the substituted invariance
is logically stronger than the aggregate equality it discharges: it quantifies
over all pairs of realized retained classes related by an order-preserving
relabeling rather than only over those arising from an equation-(5.37)
normalization, and it additionally asserts that two independently chosen
discarded-block sums agree.  On the reindexing side two hypotheses are genuinely
removed, since finiteness of the realized fixed-tail carrier proves them.

Nothing becomes unconditional.  The invariance, the support transport, the
termwise integrability, the representative witnesses, the orbit boundaries, and
the shifted product-norm summability all remain visible named assumptions, and
Proposition 5.12 remains open.

## Product summability of the regular shifted orbit term from rowwise summability

`Boltzmann/HardSphere/Definition538RealizedRegularShiftedProductSummability.lean`
removes the product structure from the last analytic field of the paper-root
regular class-first boundary.

That field asks for absolute summability of the zero-extended shifted orbit
term over the product of the Definition-5.11 regular quotient with the tail
counts.  The quotient is finite and the tail counts are not, so the product
statement reduces to a per-class statement in the tail count.
`...ClassFirstBoundary.of_rowSummable` supplies the boundary from that rowwise
form.

This is a change of shape of one field.  The rowwise summability is a genuine
estimate and remains an input; every other field is carried through verbatim.

The rest of this entry records why the corresponding actual-branch derivation
does not port, so the search is not repeated.  On the actual branch, rowwise
summability is derived in
`Proposition512Equation538PhysicalActualErrorAutomaticShiftedSummabilityClassFirst`
from source-tail-marginal bridges together with a nonroot integral-`tsum`
boundary, finiteness of the Definition-5.11 error quotient, and a finite
permutation sum with the triangle inequality.  Two things block the regular
analogue.

First, the regular branch has no standalone equation-(5.38) source-tail-marginal
bridge.  The statement that a supported factorized full-tail integral equals an
unweighted nonroot integral at the chosen normalized representative exists only
as the field `supportedPlacementFullTail_eq_nonrootPhysical` of the
equation-(5.39) regular support bridge, and that bridge contains the class-first
boundary as its own `classFirst` field, so using it to build the class-first
boundary would be circular.  The actual branch avoids exactly this circularity
by having its bridge as a separate equation-(5.38) object with its own
provenance.

Second, the regular permutation carrier depends on the tail count:
`permutationSum` sums over the nonroot-line permutations of the anchor of the
tail-dependent realized placement, whereas the actual branch sums over the
fixed chosen normalized representative of the class.  So even with a bridge,
the uniformity in the tail count that the actual proof exploits is not
available in the same form.

Proposition 5.12 remains open.

## Off-support vanishing of the regular target term, reduced to the integrand

`Boltzmann/HardSphere/Definition539RealizedRegularTargetVanishing.lean` reduces
the off-support target vanishing input, carried by the support-aware regular
bridge and by both paper-root equation-(5.33) endpoints, from an equality about
a finite permutation sum of integrals to a pointwise vanishing of the post-`L1`
tail summand.

A reading of the locked paper, pages 48 and 49, settles two things about this
input that were previously unclear, and both are worth recording.

It is not a step of the paper.  The sums of (5.36) to (5.38) range over
molecules that fit the ambient count, `p(M)` contained in `[s+n]`, and after the
order of summation is switched in (5.38) the inner sum simply starts at
`n = |M|_p - s`.  Nothing there asserts that a class contributes zero at a tail
count where it is unsupported: classes that do not fit are absent from the index
set rather than present with value zero.  The condition is an artifact of this
formalization's design, which sums the source over every class and tail count
and extends it by zero off realized support, and therefore needs the target side
to vanish there for the two sides to match.

It is also not derivable inside the library.  The target `k`-term is built from
the artificial Penrose family, while realized support is a property of the
ambient source data.  The two are independent inputs, so no argument from
existing content can connect them; it is a genuine compatibility hypothesis
between them.

The reduction is therefore a change of shape only.  The residual assumption no
longer mentions a finite sum, an inverse factorial, a root rescaling, or an
integral, but it is still an assumption, and Proposition 5.12 remains open.

## Equation (5.33) at one paper root at the first layer, from regular inputs

Two modules land together.

`Boltzmann/HardSphere/Definition538RealizedRegularClassFirstCombined.lean`
supplies the paper-root regular class-first boundary from all three of its
reductions at once: the integral reindexing from termwise integrability, the
local orbit from the Definition-5.7(2c) factorized invariance with its
support-transport hypothesis, and the shifted product-norm summability from a
rowwise statement in the tail count.

`Boltzmann/HardSphere/Proposition512Equation533PaperRootRegularInputsEndpoint.lean`
then wires that into the first-layer equation-(5.33) endpoint, which until now
still took the class-first boundary as an opaque input.  The endpoint's regular
side now reads: the Penrose block, the source factorization, termwise
integrability of the realized regular source tail terms, a representative
witness at each supported class and tail count, the support-transport
hypothesis and the factorized invariance at each ambient tail count, a realized
placement orbit boundary at each supported pair, and rowwise summability.

The three substitutions keep the character they had individually, and the
entry states them separately because they differ.  The reindexing one genuinely
removes two hypotheses, since finiteness of the realized fixed-tail carrier
proves them.  The local orbit one changes shape and substitutes a logically
stronger invariance together with the support-transport hypothesis, which the
branch-level statement did not carry.  The summability one changes shape only.
Everything else in the endpoint, on both branches, is carried through verbatim.

This is the regular-branch counterpart of the wiring done earlier for the
actual branch.  Both branches of the single-paper-root endpoint now read the
reduced inputs rather than packaged boundaries.  Nothing becomes unconditional
and Proposition 5.12 remains open.

## Structural map: what separates the paper-root route from Proposition 5.12

No Lean declarations land with this entry.  It records a reconnaissance result,
because the answer changes what the next steps should be and the search would
otherwise be repeated.

The single-paper-root endpoints now read reduced inputs on both branches, but
they are not `proposition512_physicalRecurrence`, and the distance is not the
quantifier over paper roots.

`proposition512_physicalRecurrence_pointwise` already gives the equation-(5.33)
pair at a single paper root.  Its inputs are a
`Definition539PhysicalConcreteSourceOrbitAssemblyBoundary` at that root and a
`Definition512Equation533PhysicalConcreteSourceBoundary`; the all-root theorem
`proposition512_physicalRecurrence` is that statement quantified over roots,
with the per-root data collected in
`Definition512PhysicalConcreteRecurrenceBoundary`.  So quantifying the paper-root
endpoint over roots would be a trivial repackaging and is not what is missing.

What is missing is that the two routes present the actual error differently.
The concrete route's residual is `definition512PhysicalActualError`, the series
of `definition512Equation533PhysicalActualErrorOrbit` over the Remark-5.13 error
orbit index; the paper-root route's residual is the series of
`definition512Equation533PhysicalActualErrorPaperRootOrbit`.  Both orbits are
built by the same `definition512Equation533PostL1ActualErrorOrbit` applied to
`definition538Equation517PostL1ActualOutput` of a sector family, and they differ
only in which sector family that is: the generic assembly's, or the paper-root
assembly's.  Identifying the two therefore reduces to identifying those sector
families, which is a concrete and bounded question.

The second gap is the one recorded earlier: the paper-root route never produces
a `Definition539PhysicalConcreteSourceOrbitAssemblyBoundary`.  That boundary's
existing constructor `of_finiteClasses` needs a reindexing boundary, the regular
fixed-class source-orbit bridges, and the actual source-tail marginal bridges.
The paper-root route supplies the first through `of_paperRoot` and the third
through the source-coherent constructor, but it has nothing for the regular
fixed-class bridges, using its own support-aware regular bridge instead.  That
is where the two routes diverge and it is not a packaging difference.

So the next structural step is the sector-family identification, and after it
either an orbit-level bridge between the two presentations or a paper-root
recurrence boundary that replaces the concrete source assembly by the two
paper-root bridges.  Proposition 5.12 remains open.

## Where the paper-root and generic actual-error sector families meet

The previous entry reduced the identification of the two actual-error
presentations to identifying their sector families.  This entry answers that
question, and the answer is negative in a precise and useful way.

`definition536Equation517PhysicalActualErrorPaperRootSectorFamily_eq_ofAmbientSource`
proves that the paper-root sector family is the generic ambient-source sector
family of the sector boundaries the paper-root data produces, and the proof is
`rfl`.  So everything from the sector-boundary level onwards already coincides
between the two presentations.

Below that level they do not coincide.  The generic Tonelli assembly stores a
`Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily`, whose
members are full-flow majorant boundaries carrying the complete complementary
flow at `parameters.tau`.  The paper-root assembly stores instead a
support-only paper-root majorant with an exact finite enumeration of the
realized complement fiber, together with a separate full-flow bridge.  Building
a generic assembly from paper-root data would therefore require manufacturing a
full-flow majorant boundary, which is exactly the object the paper-root
refactor exists to avoid; consistently with that, the adapters in the tree run
the other way, producing paper-root assemblies rather than generic ones.

So the two error presentations cannot be identified by rewriting sector
families.  What would connect them is a full-flow majorant boundary family
derived from the paper-root majorants together with the full-flow bridge.  That
object is not available, is not constructed here, and is the concrete thing to
weigh against the alternative recorded earlier, namely a paper-root recurrence
boundary that replaces the concrete source assembly by the two paper-root
bridges.  Proposition 5.12 remains open.

## Equation (5.33) at one paper root at the first layer, from inputs on both sides

`Boltzmann/HardSphere/Proposition512Equation533PaperRootBothSideInputsEndpoint.lean`
finishes what the regular-inputs entry started: the first-layer endpoint now
reads reduced inputs on the actual side as well.

The paper-root actual Tonelli assembly is replaced by the inputs of its
branch-measurability constructor: the realized-support family, the paper-root
majorants, the full-flow bridge, the Tonelli bridge, the realization chart, the
tail integral boundaries, per-branch measurability of the majorant, and
measurability of the signed actual terms.  The upper integrability family is
shared with the endpoint and the positive/signed compatibility is the one the
dynamics data generates.

This is a change of shape, not a removal of a hypothesis: the replacement
inputs construct the assembly, so the new premise set is at least as strong as
the old one.  What is gained is that both branches now read inputs at the level
at which the operators and measurability conditions are actually supplied.  The
displayed conclusion is the same statement at the constructed assembly.

This entry also sizes the structural option left open by the previous one, so
the estimate is on record.  Connecting the two actual-error presentations needs
a full-flow `Definition510Equation517PhysicalErrorMajorantBoundary` built from
paper-root data.  Comparing the two structures field by field, the paper-root
majorant supplies the enumeration, the discarded blocks, and the termwise `O1`
bound, and the paper-root full-flow bridge supplies exactly the two fields the
paper-root majorant lacks, namely complementary-flow summability and equation
(5.6).  What does not match is the fiber carrier: the generic boundary
enumerates `Definition510Equation517PhysicalErrorDiscardedComplementFiber` of
the retained class, while the paper-root one enumerates the realized complement
fiber.  Identifying those two is the realized-versus-broad question the library
deliberately does not settle, so this option is not a small one and should not
be started without deciding that question first.

Proposition 5.12 remains open.

## The FullFlow/L1 truncated-multiplier field is already implied

`Boltzmann/HardSphere/Definition539FullFlowL1TruncatedMultiplierRedundancy.lean`
records the one redundancy in the last unreduced packaged object on the regular
side of the endpoint.

The paper-root equation-(5.33) endpoints carry, as a separate premise, the
equation-(5.10) truncated-multiplier provenance at every Definition-5.11 class
and every nonroot permutation, because the concrete regular majorant reduction
needs it.  The FullFlow/L1 constructor boundary carries the same statement again
as its `truncated_eq` field, at the one transported target permutation.  The two
are not independent, and the lemma here derives the field from the premise.

A field-by-field reading of that boundary, recorded so the survey is not
repeated, finds no other reduction.  Of its fourteen fields, `ambient` is the
source-to-tail coordinate map and `fullTailChart`, `tailChart` and
`retainedChart` are measurable equivalences, so four are data; `fullFlow` is a
paper-root regular full-flow bridge; and the remaining eight are the support
injectivity, the two measure-preservation statements, the source-coordinate and
retained-lift identities, the merge square, the slice integrability, and the
density coherence, which are exactly the inputs fixed-retained
Proposition 4.5(4) consumes.  None of those is discharged here and no
constructor of the boundary is claimed; a constructor that only replaced
`truncated_eq` would be mechanical and would remove one field of fourteen.

(Corrected on 2026-08-14.  This paragraph originally said thirteen fields and
omitted `density_coherence` from the enumeration of the eight.  The boundary
has fourteen fields; the assumption ledger's count was the correct one.)

Proposition 5.12 remains open.

## Three negative results on the route above the paper-root endpoint

No Lean declarations land with this entry.  It records three findings, each of
which would otherwise be rediscovered.

The paper-root recurrence boundary considered as the next structural step is
pure packaging.  The proof of `proposition512_physicalRecurrence` is `intro z`
followed by the pointwise theorem applied to `boundary.sourceAssembly z`, so a
paper-root analogue would be a structure collecting the same per-root data and a
theorem whose proof is `intro z` followed by the paper-root endpoint.  That
repackages premises rather than reducing them, and it was not written.

The upper-summability removals that looked available at both levels already
exist.  At the uniform level,
`Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses` carries
no upper-class or upper-orbit summability premise.  At the pointwise level,
`Definition512Equation533PhysicalConcreteSourceBoundary.of_finiteErrorClasses`
does the same for the equation-(5.33) input boundary.  Drafts of both were
written and compiled during this cycle and then discarded as duplicates.

The reason the second one was missed is worth recording as a search lesson.  It
is declared as `theorem of_finiteErrorClasses` inside
`namespace Definition512Equation533PhysicalConcreteSourceBoundary`, so a search
for the qualified name `...ConcreteSourceBoundary.of_` does not find it.  The
same pattern hid a constructor earlier in this project.  Searching for a
constructor of a structure must look for the bare field-style name inside the
structure's namespace, not only for the qualified form.

What remains open above the paper-root endpoint is unchanged: the two error
presentations are not connected, and connecting them needs either a full-flow
majorant boundary built from paper-root data, which is blocked on the
realized-versus-broad question, or the regular fixed-class source-orbit bridges
that the concrete assembly's constructor requires.  Proposition 5.12 remains
open.

## First-layer specializations of the high-level recurrence constructors

`Boltzmann/HardSphere/Proposition512PhysicalConcreteRecurrenceHighLevelFirstLayer.lean`
removes the density-invariance premise from the two highest-level constructors
of the uniform Proposition-5.12 recurrence boundary.

Those two, from an `N`-indexed bounded carrier-exact presentation and from the
canonical bounded exact-sector family, still asked for finite-coordinate
invariance of the preceding equation-(5.32) density.  At paper layer `1` that
density is the zero-layer ordered product, that is the equation-(1.7) initial
density, and its invariance is a theorem.

These are removals of a hypothesis, not changes of shape, and unlike the
first-layer specialization of the equation-(5.33) endpoint there is no caveat
about the displayed statement: the recurrence boundary carries the density
invariance as a field and the boundary type does not mention it, so nothing
visible changes.  The source assembly, the equation-(5.29) data, and the
regular and upper analytic families are carried through verbatim.

The corresponding specialization of the lower-level `of_finiteErrorClasses`
already existed; the high-level pair, which is what a downstream user of the
equation-(5.29) constructions actually calls, did not.  The third high-level
constructor needs no such variant: its permutation-equivariance input already
supplies the density covariance.

A sweep of the tree for constructors, run with the namespace-aware pattern that
the previous entry recorded, finds twenty-seven `of_*` constructors in the
hard-sphere layer, thirteen of them on the recurrence boundary alone.  That
concentration is why the reduction layer around Proposition 5.12 is close to
exhausted, and it is the reason this entry had to look at the constructors'
first-layer variants rather than at new reductions.

Proposition 5.12 remains open.

## The fixed-tail L1 boundary from termwise integrability alone

`Boltzmann/HardSphere/Proposition512Equation537IntegralReindexingFinite.lean`
gives `Definition537PhysicalEquation536IntegralReindexingBoundary` its first
constructor.

That boundary has six fields: for each of the regular and the retained
actual-error branch, countability of the carrier, termwise Bochner
integrability, and summability of the integrated norms.  Four of the six are
theorems.  Both carriers are finite, by
`definition537PhysicalRegularPairTailFiberIndex_finite` and
`definition537PhysicalActualErrorRetainedTailIndex_finite`, each proved without
premises, so both countability fields and both integrated-norm summability
fields follow.  Only the two termwise integrability fields are genuine analytic
inputs.

This is a removal of four hypotheses, not a change of shape; the two
integrability fields are carried through verbatim.

The structure's own docstring explained that the countability witnesses were
explicit because the strict physical quotient carriers have no global
`Countable` instances.  That reason no longer applies at these two carriers,
since both finiteness results were proved after it was written; the docstring
is left in place and this entry records the correction.

The candidate came from a parallel read-only sweep of the tree run for this
cycle, across six lanes: unwired constructors, premises provable from
finiteness, premises provable by `rfl` or an existing bridge, the assumptions
ledger, Lemmas 5.5 and 5.6, and the Theorem 1 interfaces.  The sweep returned
twenty-nine candidates.  Several of the strongest are recorded here for the
next cycles: three equation-(5.34) orbit-sum theorems still carry a `[Finite]`
instance premise that is now a theorem; two complement-fiber slice-integral
boundaries admit the same four-field reduction as above; the assumptions ledger
is stale by about thirty-five production modules and contains at least one row
that current content contradicts; and the regular placement-fiber
correspondence landed earlier in this project is still unwired into the regular
subset-covariance reduction.

Proposition 5.12 remains open.

## Two finiteness premises removed, from the sweep backlog

Two independent items from the sweep recorded with the previous entry land
together.

`Boltzmann/HardSphere/Remark513Equation534Definition511FiniteClasses.lean`
restates the two equation-(5.34) orbit-sum identities for the canonical signed
terms without their `Finite` instance premise on the Definition-5.11 class
carrier.  That premise was the only way to obtain the outer summability when
the identities were written; both carriers are now finite outright, by
`definition511F_finite` and `definition511FError_finite`.

`Boltzmann/HardSphere/Proposition512Equation538ErrorSliceIntegralFinite.lean`
gives `Definition538PhysicalErrorComplementFiberSliceIntegralBoundary` its
first constructor, from termwise integrability alone.  The discarded-complement
fiber is finite, by
`definition510Equation517PhysicalErrorDiscardedComplementFiber_finite`, so both
the countability field and the selected-coordinate norm summability follow.

Both are removals of hypotheses, not changes of shape.  Every other input and
both displayed identities are unchanged.

These continue the pattern the previous entry began: several boundaries in the
tree were written before the corresponding finiteness results existed, and
still carry countability or summability fields that those results now
discharge.  The remaining instances found by the sweep are the regular twin of
the slice boundary, which needs a currently private finiteness lemma made
public, the two collapsed-tail boundaries, and two regular fields of the
actual-provenance reindexing constructor.

Proposition 5.12 remains open.

## Assumption-ledger audit: four corrections, one of them to this log

No Lean was written in this step.  A sweep had flagged several statements in
`docs/ASSUMPTIONS.md` as overtaken by later work.  Each was checked against the
library before anything was edited, and the checks did not all come out the way
the sweep predicted.

Three ledger statements were wrong and are corrected.  The equation-(4.9) row
said that `Definition48Equation49` and `Definition48PositiveSignedCompatibility`
are both explicit and unproved.  The second half has not been true for some
time: `definition48GrandCanonicalPositiveSignedCompatibility_of_data` proves the
grand-canonical compatibility outright from the Definition-4.8 dynamics data,
building the sector-level compatibility in every particle-number sector, and the
Proposition-5.12 endpoint `proposition512_physicalRecurrence_of_data` has no
compatibility binder at all -- it supplies its own.  Leaving that row as written
overstated the assumption load of the whole equation-(4.13)--(4.16) block.  The
row now separates the two: equation (4.9) keeps its conditional constructor and
claims no unconditional inhabitant, and the compatibility is recorded as proved.

The `FullFlow`/`L1` constructor paragraph correctly listed fourteen fields but
did not record that `truncated_eq` is now derivable from the equation-(5.33)
endpoint premise; it does.  The regular-residual paragraph still named the two
residual families in shapes neither of them has any more, and in particular
still presented off-realized-support target vanishing as an open residual
without recording the later finding that the condition is not a step of the
paper at all, but an artifact of this formalization's zero extension, and is not
derivable inside the library.  Both paragraphs now say so.

The fourth correction is to this log, not to the ledger.  The entry recording
the `truncated_eq` redundancy said the constructor boundary has thirteen fields
and enumerated only seven of the eight it called eight, omitting
`density_coherence`.  The boundary has fourteen fields.  The ledger's count was
the correct one and this log's was not; the entry is corrected in place with a
dated note.

The sweep's remaining claim, that four frozen scratch records had gone stale,
does not survive checking.  Every recorded SHA-256 that could be recomputed
still matches its file, byte for byte, including the line and byte counts where
those were recorded.  One record is genuinely obsolete, but for the opposite
reason: `tmp/RetainedComplementFiberCarrierRelabelScratch.lean` is gone because
it was promoted into production.  The promotion was partial, and the ledger now
says which half went public -- the root-fixed ambient tail permutation with its
`symm`, `castAdd` and `natAdd` lemmas, the one-based and natural-label variants,
the two pair-class relabeling equivalences, and the two projection theorems --
and which half did not.  The retained-class relabeling, its equivalences, the
`isRegular`/`isError` transport, and the component-label characterization are
still private, and no public discarded-complement-fiber relabeling equivalence
exists anywhere in the library, so the original caveat still stands at the
retained and fiber levels.

Proposition 5.12 remains open.

## Two more finiteness premises removed on the regular branch

The regular twins of the two most recent constructors.

`Definition538PhysicalRegularComplementFiberSliceIntegralBoundary.of_termIntegrable`
builds the selected-coordinate `L1` boundary of the regular pair terms over a
discarded complement fiber from termwise Bochner integrability alone.  The
fiber is finite with no support, coverage, or realization premise, so the
countability field and the norm-summability field both follow.

`Definition538PhysicalRegularCollapsedTailBoundary.of_sliceIntegrable_ambientSubsetSummable`
takes the regular coupled Penrose-marginal boundary from four fields to two.
Two of the four -- countability of each residual placement fiber and
summability of the signed residual series over it -- are about a single
placement fiber, and every such fiber is finite by
`definition537PhysicalRegularTailPlacementFiber_finite`.  What survives is
marginal integrability and the outer ambient/subset summability.  The outer
field is deliberately untouched: the placement fibers are finite, but the
ambient/subset index runs over all tail numbers, so that one is a genuine
convergence assumption and not a consequence of any finiteness result in the
library.

Both are removals of hypotheses, not changes of shape.

One supporting change is a visibility change rather than a mathematical one.
The regular discarded-complement fiber finiteness was private to the module
proving regular pair-class finiteness, where it was used only as a local
instance at one placement fiber, while its error twin in the same module was
public -- an asymmetry with no reason behind it.  It is now public as
`definition510Equation517PhysicalRegularDiscardedComplementFiber_finite`, named
to match that twin.  The statement and the proof are unchanged; nothing is
proved by making it public that was not already proved.

Proposition 5.12 remains open.

## The error collapsed-tail twin, and two regular premises off the actual route

Three more premises that a proved finiteness result already discharges.

`Definition538PhysicalErrorCollapsedTailBoundary.of_sliceIntegrable_ambientSubsetSummable`
is the exact-error twin of the regular collapsed-tail constructor, and reduces
the same four fields to the same two.  Countability of each exact-error
residual placement fiber and summability of the signed residual series over it
follow from finiteness of that fiber; slice integrability and the outer
ambient/subset summability survive.  As on the regular branch the outer field
is left alone on purpose, because the ambient/subset index runs over all tail
numbers and no finiteness result in the library touches it.

`Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual_regularFinite`
drops two of the five regular inputs of the actual-provenance route.  The broad
regular pair-tail index is finite at every ambient tail number, so the
countability premise and the integrated-norm summability premise are both
consequences.  The three that remain are termwise integrability, the integrated
subset covariance family, and the ambient product-norm summability; the last of
these is a series over all tail numbers paired with Definition-5.11 regular
classes, so it is not a finiteness consequence and was not treated as one.  The
actual-error class-first boundary is carried through verbatim and the
conclusion is the same boundary at the same arguments.

Both are removals of hypotheses, not changes of shape.

As with the regular branch last time, one supporting change is a visibility
change and not a mathematical one.  The exact-error placement-fiber finiteness
was private to the paper-root class-first module while its regular twin was
public.  It is now public as
`definition537PhysicalErrorTailPlacementFiber_finite`, named to match that
twin, with statement and proof unchanged.

Proposition 5.12 remains open.

## The source-coherent assembly family reaches the recurrence constructors

The uniform concrete source-orbit assembly family built from source-coherent
reindexing had been proved and then left with no call site.  It is now wired
into both highest-level first-layer constructors of the Proposition-5.12
recurrence boundary, as
`of_equation529ExactSectors_finiteErrorClasses_firstLayer_sourceCoherent` and
`of_canonicalBoundedExactSectors_finiteErrorClasses_firstLayer_sourceCoherent`.

Before wiring, the two things worth checking were checked.  The family really
had no call site anywhere in the library, and the wiring really does reduce the
caller's obligations rather than move them.  The concrete source-orbit assembly
has three fields, and the family supplies all three from two inputs.

The two changes are of different kinds and are worth separating.

The actual-error obligation is removed outright.  The caller no longer supplies
a global actual-error source-orbit bridge at any paper root.  The source-coherent
Fubini chain derives every source-tail marginal bridge from the same rootwise
reindexing boundary and the sector family already selected by the supplied
Tonelli assembly, and finiteness of the Definition-5.11 error quotient supplies
the flattened-orbit summability.  Nothing new is assumed in its place.

The regular obligation changes granularity and does not disappear.  A global
regular source-orbit bridge is replaced by the family of per-class regular
bridges.  The implication used runs from the per-class family together with the
reindexing boundary to the global bridge.  The converse is not proved and is not
claimed, so a caller who holds only the global bridge is not served by the new
constructors; the existing ones are unchanged and remain the route for that
caller.

Everything else is carried through verbatim and the conclusion is the same
boundary at the same arguments.

Proposition 5.12 remains open.

## The four missing upper-class-summability twins, and one route not taken

Four routes to the Proposition-5.12 recurrence boundary still asked the caller
for direct upper-class summability at every paper root: the general
carrier-exact route, its first-positive-layer specialization, the
permutation-equivariant carrier-exact route, and the bounded-factorized
exact-sector route.  That premise is a consequence of finiteness of the
Definition-5.11 error quotient, which is exactly how `of_finiteErrorClasses`
builds the same boundary; the factorized route already had its twin without the
premise, and these four did not.  All four twins are now supplied.

These are removals of a hypothesis, not changes of shape.  Every other input is
carried through verbatim, each Penrose family is unchanged, and each conclusion
is the same boundary at the same arguments as the route it mirrors.

The fourth item considered in this pass was not done, and the reason is worth
recording rather than leaving as a silent gap.  A grand-canonical lift of
`Definition48TruncatedDynamicsPermutationEquivariance.of_allTime` looked like a
natural companion, but it fails both tests.  It removes no premise: the
grand-canonical structure has one field, a sectorwise equivariance, and the
lift would supply it from all-time equivariance of every selected layer, which
is strictly stronger than the fixed-step equivariance the field actually
requires.  And it adds no content: the body is the existing sector-level
theorem applied under a `∀ N`, which a caller writes in one line.  A constructor
whose premise is stronger and whose body is a rebinding is repackaging, so it
was not written.

Proposition 5.12 remains open.

## The projection half of the regular equation-(5.37) support hypothesis

The regular branch of the equation-(5.37) covariance reduction was already
carried down to a pointwise identity, but at the cost of a named hypothesis
that the error branch does not need: the ambient label action has to preserve
membership in the range of the paper-root pair-to-retained map, because on the
regular branch that membership sits in the type of a realized placement rather
than in a premise.  The hypothesis was recorded and left unproved.

That map is a composite, so the hypothesis decomposes into three obligations:
an ambient action on the paper-root realized created carrier, compatibility of
that action with the inclusion into the broad pair classes, and naturality of
the pair-to-retained projection.  This step supplies the third, and the piece
of arithmetic it turns on.

The arithmetic is that an admissible ambient normalization permutation
restricts to a bijection of the ambient label window.  The structure's bound
field gives only that the window is mapped into itself; the reverse inclusion
is a counting argument, since an injection preserves the cardinality of a
finite set.  It matters because a pair representative pins its discarded label
set to the complement of the retained label set inside that window, and a
complement is preserved by an injective image only when the ambient set is.

With that in hand the action on pair representatives is available.  Its
retained half is the existing retained-representative action, and its discarded
half is plain postcomposition: every discarded certificate except the
complement identity depends on the molecule only through its data, which
postcomposition leaves unchanged.  The action respects componentwise physical
equivalence, so it descends to the equation-(5.26) pair class, and the retained
projection is then natural for it -- representativewise, by definition, once
both sides are unfolded.

What remains of the support hypothesis is the paper-root half: an ambient
action on the realized created carrier, and the square relating it to the broad
inclusion.  That is where the paper-root support condition actually lives, and
nothing here touches it.  The hypothesis
`Definition537PhysicalPaperRootRealizedRegularNormalizationSupport` is still
stated, still assumed, and still not discharged; what changed is that the part
of it about the projection is now a theorem rather than something folded into
the assumption.

Proposition 5.12 remains open.

## Tracing the paper-root half of the regular (5.37) support hypothesis

The previous step proved the projection half of the regular equation-(5.37)
support-transport hypothesis and left the paper-root half.  Tracing that half to
its root shows it is not one obligation but two, of very different character,
and only one of them is within reach of the label action.

The realized pair carrier is the range of the equation-(5.26) forward map on
paper-root created classes.  Preserving realized membership therefore needs an
action on paper-root created classes, and naturality of the forward map for it.

The action splits again.  Membership in the equation-(5.25) created carrier is
an existential over a physical base, a selection forest, and a certified
creation realization with the given literal target.  Relabeling the target means
relabeling the base and transporting the whole creation trace.  That is the
standing creation-trace transport obligation of the development; the label
action cannot supply it, and pretending otherwise would be the kind of quiet
strengthening this project is set up to avoid.  It is now a named, unproved
hypothesis, `Definition510Equation525PhysicalCreatedPredicateAmbientInvariant`,
and a row in the assumption ledger.

Given that hypothesis, the rest of the action is proved here: it acts on created
representatives, respects physical equivalence, and descends to created classes.
And the genuinely provable content is the restriction to the paper-root
subcarrier, which needs no further assumption at all.  The paper-root condition
says the root labels form the initial segment `[s]`, an admissible ambient
permutation fixes every label of `Finset.Icc 1 s`, so the root label set is
fixed pointwise and the condition survives.

The forward-map naturality is not stated, and the reason is worth recording for
whoever takes it next.  The forward map is defined through a *selected* split,
so naturality cannot be checked against the selection: the selection is a choice
and need not commute with anything.  The available route is the
choice-independence theorem, which identifies the forward map with the pair
projection of every explicit split boundary, together with a proof that the
relabeling of a split is again a split.

Net effect on the assumption count, stated plainly.  Nothing was discharged.
`Definition537PhysicalPaperRootRealizedRegularNormalizationSupport` is still
stated and still assumed, and one new named hypothesis now exists.  What changed
is that the opaque range-membership condition has been resolved into named
pieces, two of which are now theorems -- the projection naturality from the
previous step, and the paper-root restriction here -- while the two that remain
are the creation-trace transport and the split naturality, both of which sit at
the equation-(5.25)/(5.26) layer where the paper actually has content.

Proposition 5.12 remains open.

## Forward-map naturality, and a correction to how the remaining work was described

The previous entry said the paper-root half of the regular equation-(5.37)
support hypothesis left two outstanding obligations: creation-trace transport
for the equation-(5.25) created predicate, and naturality of the selected
equation-(5.26) split.  Reading the split boundary shows that framing was wrong.

A split boundary carries a physical source representative, an overlap schedule
over its underlying base, a creation trace over that base and schedule, and a
retained/discarded restriction realization over that trace.  Relabeling a split
therefore means relabeling the base and transporting schedule, trace, and
realization along with it -- which is the creation-trace transport obligation
again, in raw-data form rather than as an existential.  There is one open
obligation at this layer, seen at two levels, not two independent ones.  The
ledger now says so on both rows.

With that understood, the naturality itself is provable and is proved here.  The
forward map is defined through a selected split, so naturality cannot be checked
against the selection; a choice commutes with nothing.  The route is the
quotient-level choice-independence theorem, which identifies the forward map
with the pair projection of every explicit split boundary.  Given a transport of
split boundaries, the transported companion of the selected split lies above the
normalized created class, and the forward map is evaluated there.  The selection
is never inspected.

The transport is stated in terms of the already-assumed created-predicate
invariance, so nothing is circular: the created-class action exists as soon as
that invariance is supplied, and the transport only has to produce, for each
split, some split whose two projections are the normalized projections of the
original.

Where the chain stands.  Of the four pieces the support hypothesis resolves
into, three are now theorems -- the retained projection naturality, the
paper-root restriction of the created action, and the forward-map naturality --
and the fourth is the single creation-trace transport obligation, recorded at
both levels.  The support hypothesis itself is still stated and still assumed.
Closing it needs one more link, preservation of the realized retained range, and
that is currently blocked on a private declaration: the paper-root-to-broad pair
inclusion is `private` to its module, so the composite defining realized support
cannot be unfolded from outside.

Proposition 5.12 remains open.

## The regular (5.37) support hypothesis becomes a consequence

The chain closes.  `Definition537PhysicalPaperRootRealizedRegularNormalizationSupport`
was the one place where the regular equation-(5.37) covariance reduction was
strictly harder than the error one: realized support sits in the type of a
realized placement rather than in a premise, so the reduction could not even
write down a transported placement without assuming that the ambient label
action preserves membership in the range of the paper-root pair-to-retained map.
It is no longer assumed there.

The last link is realized-range preservation.  Realized retained support is
membership in the range of a composite -- the paper-root realized regular pair
carrier includes into the broad regular pair classes, and those project to
retained classes -- and the realized pair carrier is itself the range of the
equation-(5.26) forward map on paper-root created classes.  With the created
action, its paper-root restriction, the forward-map naturality and the retained
projection naturality all in hand, membership transports: the witness for a
normalized class is the normalized created class, and the forward map is
evaluated there.

One ingredient was genuinely new and is proved here: the regular/error
classification survives the action.  The classification reads only the retained
representative through the physical `F_Lambda` predicate, and that predicate
survives a permutation fixing every root label.

Two declarations were made public for this, both visibility changes with
statements and proofs untouched: the paper-root-to-broad inclusions on the
regular and the exact-error branch.  They were private, which made the composite
defining realized support impossible to unfold from outside the module.  Both
were de-privatized rather than only the regular one, since making one public and
leaving its twin private is exactly the asymmetry that has cost time before.

Now the part that must not be overstated.  No assumption was removed.  The
support condition stops being an assumption of its own and becomes a consequence
of the creation-trace transport obligation, which enters as the two named
hypotheses recording it at the level of an existential and at the level of raw
split data -- one obligation seen twice, not two.  So this is a replacement of
one assumption by a more primitive one.  The count does not go down, and no
conditional boundary became an unconditional theorem.  The ledger rows say the
same.

What is gained is where the remaining obligation lives.  Instead of a
`Set.range` condition in the (5.37) layer with no visible mathematical handle,
it is now the statement that a physical base can be relabeled and its schedule,
creation trace, and restriction realization carried along -- at equations
(5.25)--(5.26), where the paper has content and where the rest of the
development already needs the same fact.

Proposition 5.12 remains open.

## Survey of the Theorem 1 candidate

`Boltzmann/Main/StatementCandidate.lean` had never been examined in this line of
work.  It is 82 lines and was read in full against the locked v3 statement of
Theorem 1 and equation (1.34).  No Lean was changed; this entry records what is
there.

No honesty defect was found.  Nothing is claimed unconditionally.
`MainConditionalStatement` and `MainExistentialStatement` are `def`s of type
`Prop` -- statements, not theorems -- and no theorem anywhere asserts that either
holds.  The module contains exactly two theorems: `paperTheta_pos`, and
`mainConditionalStatement_implies_existential`, which is the one-line implication
from the explicit-rate form to the printed existential form.  The docstrings say
plainly that this is an M0 representation interface, that it is not itself a
paper definition, and that the fields are to be replaced or bridged before a
statement freeze.  That description is accurate.

What matches the paper exactly.  The rate is right: (1.34) sets `θ₀ := 3^{-d-8}`
and Theorem 1 takes `θ = θ₀/2`, and `paperTheta d` is `3^{-(d+8)}/2`.  The
quantifier order is right, and right in the direction that matters.  The paper
says to let `ε` be small enough depending on `(d, t_fin, β, A, B₀)`; the Lean
`∃ ε₀` sits after `∀ T β A B₀` and before `∀ f₀ f`, so the threshold cannot
depend on the initial datum or the solution.  `θ` is fixed before all of
`T β A B₀`, matching "an absolute constant depending only on the dimension d".
The uniformity clauses match: `∀ t ∈ Set.Icc 0 T` and `1 ≤ s` with
`(s : ℝ) ≤ |log ε|`, and the conclusion is `≤ ε^θ`.

What is not visible in the skeleton.  This is not dilution -- the module says the
fields are an interface -- but it is the gap.  `MainStatementModel` has eight
fields, three of them bare types.  The paper's normalization and sign conditions
on the initial datum, `f₀ ≥ 0` and `∫ f₀ dz = 1`, appear nowhere; they would have
to live inside `initialDataAssumptions`, which takes only `β`, `B₀` and `f₀`.
The two displayed hypotheses (1.16) and (1.17) are abstract fields rather than
the stated norms.  Most of the content is inside `correlationError`, an abstract
real-valued function required only to be nonnegative: the hard-sphere system of
diameter `ε`, the grand canonical ensemble, the Boltzmann-Grad scaling (1.12),
the indicator `1_{D_s}`, and the `L¹(ℝ^{2ds})` norm are all hidden there.

One binder has no counterpart in Theorem 1: `ext : model.ExternalInput`.  It is
quantified after `∃ ε₀`, so the threshold is uniform in it, which makes the
statement stronger rather than weaker.  It is safe, but it is an extra degree of
freedom the paper does not have.

Connection to Proposition 5.12: there is none.  The module imports only Mathlib,
and nothing in the library refers to `MainStatementModel`,
`TheoremOneConclusionAtRate`, or `MainConditionalStatement`.  The Theorem 1
candidate and the hard-sphere development are two disconnected components; they
meet only in the documentation.

What it would take to make this a theorem, most actionable first.  Instantiate
`MainStatementModel` at the concrete hard-sphere types already in the library.
Define `correlationError` as the actual `L¹` distance between `f_s(t)` and the
product with its indicator, rather than an abstract nonnegative number.  Bridge
the Proposition-5.12 recurrence to an `s`-particle correlation bound, which is
where the current work stops and where Proposition 5.12 is still open.  Then the
layered estimates of Sections 9-15, none of which is started.

Proposition 5.12 remains open.

## The equation-(1.18) error, defined rather than assumed

The Theorem 1 survey left one question unanswered: whether the library has a
concrete `s`-particle correlation function to build the paper's error out of.
It does, and more of (1.18) than expected is already present.

`Boltzmann.Statistical.rescaledCorrelation` is equation (1.11) verbatim --
`ε^{(d-1)s}` times the factorial sum of tail integrals of the sector densities --
checked line by line against the locked statement.  `productDensity` is the
product of a one-particle density over the particles, and `nonoverlapIndicator`
is the indicator of `D_s^ε`.  All three ingredients of the left-hand side of
(1.18) therefore exist.

So the error is now defined instead of assumed.  `correlationErrorL1` is the
`L¹` distance between the rescaled correlation function and the product
comparison density, and `boltzmannProductComparison` is that comparison density.
This is a definition, not a bound: nothing here asserts any inequality, and the
Theorem 1 candidate is untouched.  Its `correlationError` field is still an
abstract nonnegative real; replacing it belongs to a statement freeze, not to
this step, and doing it here would have meant deciding the interface unilaterally.

What is still missing, and it is one thing rather than several.  The library has
no Boltzmann equation and no notion of a solution to it, so `f(t, ·)` cannot be
produced -- this file takes the one-particle density as a plain argument and says
nothing about where it comes from.  That is the remaining gap between the
concrete error and the paper's statement.

One convention had to be chosen and is documented in the file rather than left
implicit.  Both densities are `ℝ≥0∞`-valued, so the integrand is the symmetric
truncated difference.  Where both values are finite that is the absolute
difference, which is what `L¹` means in (1.18), and
`absoluteDifference_eq_ofReal_abs` proves the identification.  Where a value is
infinite it is not: two infinite values give zero rather than an undefined
quantity.  Any downstream use has to carry finiteness, and this file does not
supply it.  The vanishing criterion `correlationErrorL1_eq_zero_iff` needs
measurability of the integrand as an explicit premise, which is also not
supplied.

Proposition 5.12 remains open.

## Lemma 5.6 at the strength its source actually gives

Surveying the Lemma-5.5/5.6 layer turned up something worth fixing in the
record.  `Lemma56SourceClaim` asks for the *pointwise* factorization of the
truncated full flow into the component partial product.  The library's own
docstring on the almost-everywhere form of that claim says the paper's proof
parts establish the weaker form and that the pointwise one is strictly stronger.
So equation (5.7) has been derived from a premise stronger than its source, and
nothing said so outside that one docstring.

The paper-strength version is now available.  `Lemma56AESourceClaim` is the same
data with the factorization required only almost everywhere,
`Lemma56AESourceClaim.of_pointwise` weakens the existing claim into it, and
`lemma56_equation57_ae` derives the flow identity of equation (5.7) almost
everywhere, which is the first conjunct at paper strength.

The second conjunct does not come along, and the reason is structural, not a gap
to be closed later.  It is an identity of fiber-sum operators, and
`definition55FlowOperator` reads the flow map on the preimage of each point.
Those preimages are null in general, so an almost-everywhere statement about the
map says nothing whatever about its values there; no measure-theoretic work
converts one into the other.  That conjunct genuinely needs the pointwise claim.

This explains why the existing source claim is stated as it is, so the right
response is to record it rather than to weaken anything.  `lemma56_equation57`
is unchanged and still consumes the pointwise claim.  The assumption ledger row
for Lemmas 5.5-5.6 now carries the distinction: which half of equation (5.7) is
available at paper strength, which half is not, and why.

Proposition 5.12 remains open.

## Audit of the four Lemma 5.5 claims: all correctly scoped

No Lean this step.  The previous entry found one premise stronger than its
source, so the same lens was turned on the four named claims behind Lemma 5.5.
Each was checked against the locked statement.  None is over-strong, and none is
derivable from anything already in the library, so nothing was written.
Recording that is the point: it closes the line of inquiry rather than leaving it
to be reopened.

`Lemma55UniqueBoundedReductionClaim` quantifies over every configuration.  That
looked like the cycle's most likely mismatch, since an everywhere-unique
reduction is exactly the kind of thing hard-sphere arguments usually get only
off a null set.  Remark 3.9 says otherwise, and unconditionally: there is always
a unique topological reduction that is a C-molecule.  The boundedness half comes
from the truncation, as the claim's own docstring says.  The universal form
matches.

`Lemma55NoCrossCollisionIffAllEdgeNoninteractions` is equation (5.9) verbatim,
and the paper proves it by a genuine dynamical argument -- take the first time a
pre-collisional configuration occurs, note the trajectories agree before it,
then read Definition 4.3 in both directions.  That is not finite algebra and is
correctly left as a claim.

`Lemma55Equation54SupportTransferClaim` exists because Lemma 5.6 is null-set
qualified, which is the same structural fact the previous entry ran into from
the other side.

`Lemma55Equation56RepresentativeClaim` is the interesting one, because the
library is already doing there what the previous entry had to add elsewhere: its
docstring says the preceding theorem gives the equality almost everywhere and
that this boundary records the choice of pointwise representatives "without
silently upgrading an AE statement".  So the convention was already right; what
the previous entry found was the one place where the strengthening was implicit,
inside `Lemma56SourceClaim`, rather than named.

One consistency check came out right as well.  `lemma55_equation54` consumes the
pointwise Lemma-5.6 claim rather than a claim of its own, matching the paper's
"(5.3)-(5.4) follow directly from Lemma 5.6", and the pointwise form is the one
it needs, since (5.4) is an operator identity and fiber sums read preimages.

Proposition 5.12 remains open.

## C11 and C12 assessed and declined, with reasons

No Lean this step either, which is two in a row.  The reason is worth stating
plainly: both remaining items on this branch of the backlog turn out to be
constructors whose replacement premise is strictly stronger than what they
remove, and writing them would be packaging.

C11 was to give
`Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary` a
constructor that derives `truncated_eq` from the equation-(5.10) truncated
multiplier, using the redundancy lemma proved earlier.  The redundancy is real.
The trouble is the strength relation: `truncated_eq` is the multiplier
provenance at one transported target permutation, while the premise that would
replace it is quantified over every Definition-5.11 class and every nonroot
permutation.  Standalone, that is a strictly stronger hypothesis.  It costs
nothing only at the five paper-root equation-(5.33) endpoints that already carry
the multiplier -- of the six endpoints consuming this boundary, five do and one
does not -- and buying that would mean transcribing thirteen binders of a
fourteen-field `Type`-valued structure.  High cost, and the body is a
pass-through with one field derived.  Declined.

C12 was an endpoint variant using the tail-summand route to off-support
vanishing.  Same shape, more clearly: the premise there is pointwise vanishing
of the post-`L1` orbit tail summand, which implies vanishing of the integrated
target-`k` term but is not implied by it.  Swapping one for the other at an
endpoint relocates a strictly stronger hypothesis one level up and proves
nothing new.  The reduction lemma itself already exists and is registered, so a
caller who wants that route can already take it.  Declined.

One thing checked along the way turned out fine.  The class-first endpoint takes
the `Definition538IntegralTsumBoundary` family directly, while the first-layer
endpoint takes concrete majorant data -- the truncated multiplier, the weighted
unsigned majorant `L1` boundary, and measurability -- and builds the interchange
from it.  That looked at first like one endpoint missing a premise the others
have.  It is not: they are two deliberate routes to the same boundary, the
abstract one and the concrete one, and both are already available.

Proposition 5.12 remains open.

## The creation-trace obstruction, located precisely

The creation-trace transport obligation blocks two chains at once -- the
equation-(5.25)/(5.26) carrier and the regular equation-(5.37) support -- so it
is the highest-value target left.  This step traces it to its first concrete
step and finds out why the technique that worked twice before does not work
here.

The obligation is to relabel a physical base and carry its overlap schedule,
creation trace, and restriction realization along.  The schedule is a
duplicate-free enumeration of `Definition510PossibleOverlap base`, so the first
question is whether that carrier survives the ambient action.  Following it down:
possible overlaps are canonical joinable edge pairs on the base labeled molecule
whose components differ, and a canonical joinable pair is a pair of edges whose
labels are *strictly increasing*.

That is the answer, and it is not the answer the previous two steps would
suggest.  Those worked because the objects being moved depended on the molecule
only through its data, which postcomposition leaves definitionally unchanged.
Canonicity is not like that: it is an order condition on labels.  An admissible
ambient normalization permutation is required only to fix the root labels and to
map `Finset.Icc 1 N` into itself, and nothing makes it order preserving.  So
relabeling genuinely changes which oriented edge pairs are canonical, and the
carrier is not fixed by the action.

What does survive is a dichotomy, and it is proved here.  The two labels of a
canonical pair are distinct, so their images under an injective relabeling are
distinct as well, and exactly one of the two orientations is canonical
downstream.  Both cases are constructed, and both are shown to keep the same
underlying unordered pair of edges: the transport reorients, it never changes
which two edges are joined.

That last point is what makes the remaining work well posed rather than
open-ended.  The carrier bijection to be built is an orientation swap on a fixed
set of edge pairs, and after it the tagged creation chain has to be transported
along that swap.  That is a statement about the Penrose construction, not
bookkeeping, and nothing here discharges it.  Both ledger rows for the
obligation now carry this description instead of the earlier generic one.

Proposition 5.12 remains open.

## The orientation-swap bijection is built

The previous step reduced the first stage of the creation-trace transport to a
concrete question: canonicity of a joinable edge pair is an order condition on
labels, an admissible ambient permutation need not preserve order, so the
carrier is not fixed and what is needed is an orientation swap on a fixed set of
edge pairs.  That bijection now exists.

`definition57CanonicalPairPostcomposeLabelsEquiv` is an explicit equivalence
between the canonical joinable pairs of a molecule and those of its relabeling.
Both directions run the same recipe -- reorder the pair so its labels increase
in the molecule being mapped into -- and the round trips reduce to involutivity
of `Prod.swap`.

One thing about the construction is worth recording, because the obvious route
does not work.  The inverse cannot be obtained by reorienting along the inverse
permutation: relabeling twice composes the labelling with `sigma` and then with
`sigma⁻¹`, which is equal to the original labelling but not definitionally so,
and the two subtypes are then not the same type.  The inverse is therefore built
directly, by the same recipe read in the source order, with the distinctness of
the two labels coming from the downstream strict inequality and injectivity.

What remains, and it is upstream of this rather than downstream.
`Definition510PossibleOverlap` is taken over `definition510BaseLabeledMolecule`,
and that molecule's labelling is the canonical particle labelling derived from
the base's `lineLabelEquiv` -- not the base's own labels.  So before the
equivalence can be applied to overlaps, there has to be a notion of relabeling a
`Definition55FullOneLayerCMolecule` at that level, together with a proof that
the base labeled molecule of the relabeled base is the relabeling of the base
labeled molecule.  Only then does the overlap carrier transport, and only after
that does the tagged creation chain have to be carried along the swap.

The component-distinctness side condition on overlaps will not be an obstacle
when that point is reached: it reads `moleculeComponentOfEdge` on both edges,
which depends on data alone, and it is symmetric, so swapping the pair preserves
it.  That is an observation about the definition, not yet a proved lemma, and it
is recorded as such.

Proposition 5.12 remains open.

## The base-molecule relabeling bridge, and the compatibility square

The previous step left one thing between the orientation-swap bijection and the
Penrose overlap carrier: the bijection speaks about a molecule and its
postcomposition by a permutation of `ℕ`, while possible overlaps are taken over
the base labeled molecule, whose labelling comes from the base's
`lineLabelEquiv` rather than from its own labels.  Closing that needed a notion
of relabeling a `Definition55FullOneLayerCMolecule` and a square relating the
two.

Most of the work turned out to be done already.  `definition53RelabelOneLayerCMolecule`
carries a one-layer C-molecule along a permutation of the particle-label type,
keeping the carrier and every certificate and moving the particle set to its
image, and it is fully proved.  What was missing was only the bridge from the
ambient side, since an admissible ambient normalization permutation permutes `ℕ`
and not the label type.

That bridge is where the arithmetic from the pair-representative step pays off a
second time.  A permutation of `ℕ` restricts to the label subtype exactly when
membership in the ambient window is invariant in both directions.  The bound
field of an admissible permutation gives one direction only; the other comes
from the window being mapped *onto* itself, which is the counting lemma proved
back when the discarded label complement first had to survive relabeling.  With
both directions, `Equiv.Perm.subtypePerm` produces the permutation of particle
labels.

Fullness of the particle set is then immediate -- a permutation sends
`Finset.univ` to itself -- and the compatibility square,
`definition510BaseLabeledMolecule_relabel`, holds definitionally: relabeling
composes the line labelling with the permutation on the label subtype,
postcomposition composes it with the same permutation on `ℕ`, and the base line
labelling reads the underlying natural number either way.

What is left of this stage is the overlap carrier bijection itself, which now
has both of its ingredients available -- the pair equivalence and the square --
and then the transport of the tagged creation chain along the orientation swap.
The component-distinctness side condition still has not been proved, only
observed to depend on data alone and to be symmetric.

Proposition 5.12 remains open.

## The overlap carrier and its schedule transport

Two more stages of the creation-trace obligation, and one promise kept.

`definition510PossibleOverlapRelabelEquiv` lifts the orientation-swap bijection
from canonical joinable pairs to Penrose possible overlaps.  The extra condition
an overlap carries is that its two edges lie in different components of the
base, and that condition survives: the component map reads only the incidence
structure, which relabeling leaves definitionally unchanged, and a disequality
is symmetric, so the order-preserving case transfers it verbatim and the
order-reversing case reads it backwards.  The previous entry recorded this as an
observation about the definitions rather than a lemma; it is now a lemma, in
both directions of the equivalence.

`definition510OverlapScheduleRelabel` then carries a schedule across.  A
schedule is a duplicate-free list of possible overlaps whose underlying finite
set is the prescribed one, so mapping along the equivalence preserves duplicate
freeness and sends the prescribed set to its image, and the transported schedule
enumerates the same number of overlaps.

What remains of the obligation is the part that was always going to be the
mathematical one: transporting the tagged creation chain along the orientation
swap.  Everything up to it is now carrier bookkeeping that has been done -- the
pair equivalence, the base-molecule relabeling, the compatibility square, the
overlap carrier, the schedule -- and the chain is where the Penrose construction
itself has to be shown to commute with reorienting an overlap.

Proposition 5.12 remains open.

## Why the chain transport is orientation sensitive, and what was already there

Reading the tagged creation chain answers the question the previous entry left,
and the answer is that the tagging is orientation sensitive by construction.

The `snoc` case of `Definition510TaggedCreationChain` carries two ancestry
fields: the first replacement edge of the new O-creation must trace back to the
overlap's *first* edge, and the second replacement to its *second*.  So a chain
tagged against a schedule of overlaps cannot simply be retagged against the
reoriented schedule.  Where an overlap's orientation flipped, the tag demands
that the first replacement trace to what used to be the second edge, and what
the chain provides is the opposite.  Retagging there needs an O-creation with
its two replacements exchanged.

That reduces to exchanging the two strands of the underlying Definition-3.10
deletion site, which is where this step went looking -- and found the work
already done.  `ODeletionSite.swap` exists in
`Boltzmann/Molecule/ODeletionSameAtomTargetIso.lean`, and so does
`ODeletion.swapSite`, which exchanges the two named strands *and* the two
replacement edges of a whole deletion certificate without changing its source,
target, or carrier maps.  That module also carries the same-atom target
isomorphism and its five transport equations.

A module duplicating the site swap was written here before that was noticed, and
it has been deleted.  The check that would have caught it is to grep for the
declaration name, not only for the structure it is about; searching for
`ODeletionSite` alone did not surface a lemma named `swap` inside a differently
named file.  This is the third such duplication in this development, so the
lesson is recorded rather than the loss.

What this means for the obligation is that the remaining step is narrower than
the previous entry projected.  The exchange of a full `ODeletion` is not
outstanding work; it is available.  What is outstanding is the retagging of the
`Definition510TaggedCreationChain` itself, using that exchange at the positions
where the schedule's orientation flipped, and nothing here claims it.  The
ledger records the reduction in those terms.

Proposition 5.12 remains open.

## Two of the three ingredients for retagging

The retagging of a Penrose creation trace needs three things: the chain to
survive relabeling, the cumulative reverse map to be comparable across it, and
the two roles of a creation to be exchangeable where an overlap flipped.  Two of
those are now proved, and the third was already in the library.

A labeled O-creation survives postcomposition of both labelings.  The creation
certificate itself lives on the molecule data, which postcomposition leaves
definitionally unchanged, and the one labeled field goes through because
`transportLabeling` reads only the line equivalence.  Chains then follow by the
obvious induction.

The cumulative reverse map is literally unchanged by relabeling --
`LabeledOCreationChain.edgeToStart_postcomposeLabels` -- and that is what makes
the ancestry conditions comparable across a relabeling at all.  Without it the
two sides of the tag would live on different maps and there would be nothing to
compare.

For the exchange, `ODeletion.swapSite` was already there, so only its lift to
the labeled layer was written: `LabeledOCreation.swapSite`, which keeps the edge
map and exchanges the two replacement edges.  Its labeling condition needs no
argument, again because `transportLabeling` reads only the line equivalence.
The three `simp` lemmas record exactly what the exchange does and does not move,
since that is what the retagging induction will have to line up.

What is still not done is the induction itself: rebuilding a
`Definition510TaggedCreationChain` against the reoriented schedule, applying the
exchange at the positions where the orientation flipped and leaving the others
alone.  The pieces now line up for it -- the ancestry fields bind first
replacement to first edge, the exchange swaps the replacements, and the
reorientation swaps the edges -- but lining up is not proving, and this entry
claims only the ingredients.

Proposition 5.12 remains open.

## Retagging a creation trace, and an honest count of what that does not close

The induction is done.  `definition510TaggedCreationChainRelabel` retags a whole
Penrose creation trace after an ambient relabeling: at each step it uses the
relabeled creation where the overlap kept its orientation and the role-exchanged
creation where it flipped, and the ancestry conditions transfer because both
leave the edge map alone.

The formulation carries three things rather than one, and the third is what
makes the induction go through: the relabeled chain, its tagging against the
reoriented schedule, and the fact that its cumulative reverse map is unchanged.
The ancestry conditions of the next step are stated through that map, so without
carrying its invariance there is nothing to state them against.  The chain is
not preserved on the nose in the flipped case, since an exchanged creation is a
different term, so what is produced is a chain together with its tagging rather
than a tagging of a prescribed chain.

Now the part that matters more than the proof.  This does not discharge either
named assumption, and it is worth being exact about why, because the chain of
steps leading here could easily be read as finishing something.

Unfolding the equation-(5.25) created predicate gives: a physical base, a
selection forest over it, a schedule for that forest, and a nonempty creation
trace with the given target.  Of those four, the schedule and the trace are now
transportable.  The other two are not: relabeling a
`Definition510Equation525PhysicalBase` is not the same as relabeling the
`Definition55FullOneLayerCMolecule` underneath it, and transporting a
`Definition510SelectionForest` has not been attempted at all.  The split
transport needs more still -- its source representative and its
retained/discarded restriction realization.

So the accurate statement is that the trace half of the obligation is done and
the assumptions stand unchanged.  The ledger says the same.

Proposition 5.12 remains open.

## The physical base transports, three of four ingredients

The equation-(5.25) created predicate asks for a physical base, a selection
forest over it, a schedule, and a creation trace.  The base is now the third of
those to become transportable.

It was cheaper than expected.  The physical base is a full one-layer C-molecule
with two certificates stacked on it: no initial links, and every exact component
inside the printed particle and recollision bounds.  The first is a statement
about the incidence link count; the second reads the incidence structure and the
well-formedness certificate.  Relabeling moves neither, so both transport with
no argument at all, and fullness of the particle set was already handled when
the underlying molecule was relabeled.  All three results in the file hold by
`rfl`, including the square saying the projection to the underlying full
molecule commutes with relabeling -- which is the one downstream needs, since
the Penrose forest and every creation trace are formed on that projection rather
than on the physical base.

The count, again exactly.  Three of the four ingredients are covered: base,
schedule, trace.  The selection forest has not been attempted, and it is the one
with real structure -- its underlying finite set of overlaps would ride along the
carrier equivalence, but a forest carries tree conditions on top of that set and
those have not been looked at.  Beyond the created predicate, the split
transport still needs its source representative and its retained/discarded
restriction realization.

Both named assumptions therefore stand unchanged.  Nothing in this file or the
three before it has removed either of them; what they have done is reduce what
would have to be supplied to construct an inhabitant.

Proposition 5.12 remains open.

## The selection forest does not transport, and why

No Lean this step.  The fourth ingredient of the equation-(5.25) created
predicate was expected to be the hard one; it turns out to be the one that
cannot be done by relabeling bookkeeping at all, and the reason is worth stating
precisely because it explains the whole obligation.

A selection forest is a member of `selectionRange`, which is the image of the
powerset of possible overlaps under the Penrose `selection`.  That function
keeps exactly the edges satisfying `IsChosenParentEdge`, and that predicate is
"is a parent candidate, and is `≤` every other parent candidate" -- the *least*
candidate in the linear order on overlaps.

The order is `definition510PossibleOverlapOrderKey`, and reading it settles the
question.  It is lexicographic, and its two leading components are the particle
labels of the overlap's first and second edges; the edge positions along the
lines only break ties beneath them.  An admissible ambient normalization
permutation fixes root labels and preserves the ambient window, but nothing
makes it preserve the *order* of labels -- and the orientation swap exchanges the
two leading components outright.  So the carrier equivalence built over the last
several steps is not order preserving, least parent candidates are not carried
to least parent candidates, and a selected forest need not map into the
selection range of the relabeled base.

That is a real obstruction rather than a missing lemma.  The Penrose forest is
canonical only relative to a label-derived order, and an ambient relabeling is
precisely the thing that scrambles that order.  Any route to the created
predicate has to either exhibit a different forest in the relabeled selection
range -- the predicate is existential in the forest, so this is not ruled out --
or restrict to permutations that preserve the order key, which the equation-(5.37)
normalization permutations do not.

No new named hypothesis was added for this.  The two that already stand cover the
obligation, and adding a third restating the obstruction would inflate the ledger
without recording anything new.  The ledger row now carries the reason instead.

Final count for this line of work: of the created predicate's four ingredients,
the physical base, the schedule and the creation trace transport, and the
selection forest does not.  Both named assumptions stand exactly as they did
before this line of work began.

Proposition 5.12 remains open.

## A library rescan, and a fourth duplication

The creation-trace line closed, so the library was rescanned for new work along
the three angles that have paid off before.  The scan is worth recording mainly
for what it rules out.

Zero-call-site declarations: forty-four recent names occur only in their own
module.  Nearly all are terminal API by design -- the `of_termIntegrable` and
`_finiteErrorClasses` constructors, and the `simp` lemmas recording what a
transport moves.  Those exist to be called by whoever eventually builds an
inhabitant, and having no internal caller is what they are for.  This is not the
situation the source-orbit assembly family was in, where a proved family sat
unused while a constructor asked for what it produced.  Nothing actionable here.

Premises derivable from proved finiteness: the scan found six `Countable` fields
across the hard-sphere layer, and every one of their carriers already has both a
finiteness theorem and a constructor consuming it.  That pattern is exhausted.

The scan's one apparent hit was not one.  The paper-root realized reindexing
boundary looked like an uncovered three-field carrier, and a constructor for it
was written -- and it already existed, in the same file as the finiteness result,
with a call site.  The module has been deleted.

That is the fourth duplication in this development, and the previous lesson was
not enough, so here is the sharper one.  Grepping the declaration name is right,
but it has to happen *before* writing, not in the same command as the compile.
The check that failed here was indirect: searching for `of_` constructors inside
files that mention the *carrier*, rather than searching for the exact
`<BoundaryName>.of_` string.  Indirect searches keep missing declarations that
live in a file named after something else.

Net result: no new Lean, and two of the three scan angles are now known to be
exhausted rather than merely unexplored.  The third -- premises stronger than
what the paper proves, at the Definition-5.7 and Proposition-5.10 layer -- has
still never been audited, and is the remaining lead.

Proposition 5.12 remains open.

## Auditing the Definition-5.7 / Proposition-5.10 layer, and what the paper says about the order

Two results, one negative and one that sharpens the previous entry.

The audit first.  This layer has two named claims, and both are already stated
in the weakest adequate form.  The order-factor identification claim guards its
substantive conjunct behind the non-order support condition, so it is
support-relative rather than global, and its docstring already names the two
unresolved inputs.  The total-product claim is guarded by a realization
antecedent that makes it vacuous off joined-pair support, and it asks for *one*
reference realization rather than all of them.  Neither is stronger than its
source.  As with the Lemma-5.5 audit, the useful outcome is that this line is
closed: the layer is correctly scoped and does not need auditing again.

The second result came out of reading the source for that audit, and it bears on
the previous entry.  In the proof of Proposition 5.10, exactly where the linear
ordering on edge pairs is introduced, the paper writes that the ordering "is
invariant if we relabel the non-root particles, but keeping the order of
particle labels within each component".  So the obstruction found last time is
the paper's own restriction, not an artifact of this formalization -- and the
paper names the condition that removes it.

`Definition537LabelOrderPreserving` states that condition, and under it the
reorientation map keeps every canonical joinable pair as it stands: no swap
occurs anywhere, and both edges of every possible overlap are preserved, which
is what the Penrose comparison reads.  That is the precise sense in which last
entry's obstruction is confined to order-scrambling relabelings.

`Definition537AmbientNormalizationPermutation` was deliberately left alone.
Adding a third field to it would change a definition consumed across the
equation-(5.37) development for the sake of one branch that does not need it, so
the condition is stated separately and required only by callers who want it.

What this does not do: it does not make the selection forest transport for the
equation-(5.37) normalization permutations, which are not order preserving.  The
two named assumptions still stand.  What it does is locate the boundary exactly
where the source locates it.

Proposition 5.12 remains open.

## Reading the source for its own qualifiers: Sections 4 and 5 come out clean

The method that produced the last entry -- scan the locked source for places
where it qualifies its own statements, then check the library against them -- was
applied systematically to Sections 4 and 5.  The outcome is negative, which is
the useful kind of outcome here, and it comes with one sharpening.

Two genuine qualifiers were found and both are matched.  Lemma 5.6's equivalence
is stated in the source "up to Lebesgue zero sets", and the library's
`Lemma56AEEquivalenceClaim` is genuinely an almost-everywhere statement over
`volume`, not a pointwise one dressed in an `AE` name.  Remark 3.16 says the
modified dynamics is well-defined only up to Lebesgue-null sets, and the ledger
already carries that as an external input with the null-set conditions spelled
out, rather than modelling the dynamics as everywhere-defined.

Nothing was found in the other direction either.  The check that mattered most
was for places where the library might be *weaker* than the source -- a missing
qualifier being a worse fault than a superfluous one -- and there were none in
these sections.

The sharpening concerns the order restriction recorded last time.  The source
states it twice, not once.  Besides the passage introducing the linear ordering
on edge pairs, equation (5.22) says the Penrose set `AL(F)` is invariant under
relabelings of the non-root particles that preserve the order of particle labels
within each component.  So the restriction is not a property of the comparison
used to pick least edges only; it governs the selection data itself.  That makes
the obstruction recorded two entries ago look less like a formalization detail
and more like a standing feature of the construction.  The ledger now says so.

No Lean was written.  The remaining `up to` and `only if` occurrences in these
sections are definitional phrasing rather than qualifications, and inventing a
Lean statement about `AL(F)` -- an object the library does not carry under that
name -- would be speculation, not formalization.

Proposition 5.12 remains open.

## Ledger audit: the substantive claims hold, the numbers are snapshots

Every ledger sentence asserting the status of a named Lean declaration was
extracted and checked against the library.  There are five, and four are exactly
right: the Definition-4.3 atom/particle notation bridge, the paper-root realized
support premise for actual-error classes, and the two creation-trace transport
hypotheses are all still explicit with no constructor anywhere.  The fifth,
about a permutationwise infinite-`k` integral-tsum boundary, says that a
particular set of results does not supply it, which remains true even though a
concrete majorant route to that boundary was added later; the sentence is about
what those results give, not about the boundary being unreachable.

So the substantive ledger is accurate.  The recent work is recorded too -- the
creation-trace rows carry the four-ingredient count and the selection-forest
obstruction, and the order-preservation condition is written up with the source
passages behind it.

What is stale is a different kind of claim, and it is stale by construction.
The ledger carries about seventy numeric provenance records: build job counts,
audited-declaration counts, and file sizes.  The job counts range from 8,846 to
9,209 and the declaration counts from 4,037 to 4,074, while the library now
builds 9,281 jobs and audits 4,311 declarations.  Every one of those numbers was
correct when written and became stale at the next module.

Chasing them each cycle would be busywork that goes stale again immediately, so
instead the ledger now opens with a note saying what those numbers are: snapshots
recording what a verification run reported when a claim was frozen, not current
values, with the current values being whatever `scripts/verify.sh` reports.  The
note distinguishes them from the frozen scratch-file records, whose line, byte
and SHA-256 figures are checkable precisely because those files do not change --
and which were checked, and hold.

Proposition 5.12 remains open.

## Sections 1-3 against the source's qualifiers, and one interface overstatement

The qualifier sweep finishes here.  Sections 1 through 3 were scanned for places
where the source qualifies its own statements, and the substantive ones are
matched.

The one that mattered is Proposition 1.2, which asserts the existence of a
*closed* subset `Z` of Lebesgue measure zero outside which the hard-sphere
evolution exists and is unique.  The library models this faithfully:
`OriginalHardSphereFlowCertificate` carries the exceptional set with fields for
closedness, nullity, and containment in the non-overlap set, and the flow is
defined on the literal complement subtype rather than on all of phase space.
Remark 3.9's non-uniqueness of topological reductions and Remark 3.16's
almost-everywhere well-definedness were checked in earlier steps and also match.
The remaining hits in these pages are informal error terms and proof-sketch
asides, not qualifications of stated results.

So the method is exhausted: Sections 1 through 5 have now been swept, and in no
case is the library weaker than its source.  That was the check worth running,
since a missing qualifier would make a conclusion look stronger than it is.

One correction did come out of it, in the other direction.  The ledger's required
interface for Proposition 1.2 said the input must supply a measure-preserving
*diffeomorphism* of the regular domain.  The Lean certificate asks only for a
measurable equivalence together with `MeasurePreserving`, and carries no
smoothness field at all.  So the project demands strictly less of the external
input than the ledger claimed, which is the safe direction but still an
inaccurate description of the trust boundary -- a reader checking whether a
citation can discharge this input would have looked for smoothness that is never
used.  The row now says what the Lean actually asks for, and why the weaker
demand is deliberate.

Proposition 5.12 remains open.

## Re-reading the plan, and the first missing kinetic piece

The plan was re-read against the current state, which had not been done in a
long time.  Milestone M3 lists what the Theorem-1 statement needs before it can
be anything but an interface: collision gain and loss operators, free transport,
a paper-facing solution predicate with its mild proof interface, and the
`Bol_beta` norms.

Checking those against the library gives a sharper picture than the earlier
Theorem-1 survey did.  The collision side already exists -- `Boltzmann/Kinetic/CollisionOperator.lean`
has the kernel with its continuity and measurability, the gain and loss
integrands and integrals, a finiteness structure, and the gain-minus-loss
identity.  Free transport did not exist at all, and neither does any solution
predicate or `Bol_beta`.

Free transport is now in.  It moves a phase point along its own velocity and
leaves the velocity alone; it is a one-parameter group, an equivalence of phase
space whose inverse is transport for the negated time, and it is measurable.
The plan's section on solution notions is explicit that the paper does not
choose among classical, strong, mild and weak solutions in Theorem 1, so nothing
here defines a solution: this is the transport half of the equation and no more.

One thing was attempted and dropped rather than forced.  Free transport
preserves Lebesgue measure, since at each time it is a shear of the product, but
the skew-product route in Mathlib wants the factors in the other order and the
instance obligations did not go through cleanly.  Rather than push a proof
through under time pressure it is left out, the file says so, and no
measure-preservation statement is asserted anywhere.  That is the next step here,
and it is a prerequisite for anything that integrates against the transported
density.

Ordered by what is now actionable: measure preservation of free transport, then
`Bol_beta` as an extended-nonnegative norm with a finite-real bound interface,
then the mild-solution predicate composing transport with the collision
operator.  The paper-facing predicate and its adapters come after those, and the
plan requires recording that the correspondence claimed is only what the
adapters prove.

Proposition 5.12 remains open.

## Free transport preserves Lebesgue measure

The previous entry left this out rather than force it, and said so.  It is now
proved, and the route that worked is the one the failed attempt was groping
towards, done in the right order.

Over the velocity factor the map is a skew product: the velocity is fixed and
the position is translated by `t` times the velocity.  Mathlib's skew-product
lemma wants the *first* coordinate independent and the second depending on it,
which is the opposite of how phase points are ordered here, so the proof
exchanges the two factors, applies the lemma with translation invariance of
Lebesgue measure on positions as the fibrewise hypothesis, and exchanges back.

What went wrong the first time was not the mathematics but the search: the
exchange lemma is `Measure.measurePreserving_swap`, in the `Measure` namespace
rather than at the top level, and the fibrewise hypothesis wanted
`measurePreserving_add_right`, which exists only as the additive image of the
multiplicative statement and so does not appear under a search for its own name
in the obvious file.  Finding both names first, then writing the proof, made it
go through unchanged on the first compile.

With this the transported density is integrable against the same measure, which
is what the rest of milestone M3 needs before anything can be said about
solutions.  The file's docstring, which previously recorded that measure
preservation was not proved, now records the proof and its shape.

Next in the M3 order: `Bol_beta` as an extended-nonnegative norm with a
finite-real bound interface, then the mild predicate composing transport with
the collision operator.  No solution notion is defined yet, and the plan's
requirement to record that the source does not choose among solution notions
still applies when one is.

Proposition 5.12 remains open.

## The `Bol_beta` norm of equation (1.15)

The next M3 piece.  Equation (1.15) was read off the locked source before
anything was written: the norm is a sum over the integer lattice `Z^d` of the
supremum, over the closed unit ball around each lattice point in `x` and over
all `v`, of the Maxwellian-weighted absolute value `e^{beta |v|^2} |f(x,v)|`.
The Lean definition is that, in that order: weight, integrand, local supremum
over a lattice ball, lattice sum.

The plan is specific about the value type and the reason is visible in the
definition.  Both the local supremum and the lattice sum can be infinite for
perfectly ordinary functions, so the norm is extended nonnegative, and a finite
real bound is a separate predicate rather than part of the norm.  That keeps the
two things the source does with it distinct: (1.17) and (1.29) assert bounds,
and asserting a bound is asserting finiteness plus a value.

What is proved is what the shape gives and no more: the norm is monotone in the
function, a bound implies the norm is not infinite, and a bound transfers along
pointwise domination.  There is no triangle inequality here, no completeness,
and no relation to the `L^infinity` Maxwellian bound of (1.16) -- that last one
is a different norm on a different object and the plan lists it separately.  The
file says so rather than leaving the omissions to be inferred.

One representation note.  Lattice points enter as `Fin d → Z` and are embedded
into position space through the `WithLp` equivalence, since positions are
`EuclideanSpace` and the norm in the ball condition has to be the Euclidean one
the source uses.

Next in M3: the mild-solution predicate composing free transport with the
collision operator, then the paper-facing solution predicate and its adapters,
where the plan's requirement to record that the source does not choose among
solution notions will apply.

Proposition 5.12 remains open.

## The mild (Duhamel) solution predicate

The next M3 piece, and the one where the plan's warning about solution notions
starts to bite.  The plan records that the source does not choose among
classical, strong, mild and weak solutions in Theorem 1, and that the proof
implementation uses a mild predicate because the later sections expand in
Duhamel form.  What is added here is that mild predicate.  It is *a* solution
notion, not the paper-facing one, and no correspondence between the two is
claimed -- the paper-facing predicate and its adapters are still absent.

Two features of the library forced the shape, and both are visible in the
fields rather than buried.

Free transport acts on a density by composing with the inverse flow, so
transporting forward means reading the density at the point that flows to the
one being evaluated.  That is what `transportDensity` does, and it is why the
Duhamel integrand reads the collision operator at the back-transported point
over the remaining time rather than at the point itself.

The collision operator here is real valued and takes a finiteness certificate as
an argument, since it is a difference of two extended-nonnegative integrals.  So
the identity cannot be written at all without finiteness at every time and
point, and it cannot be written in extended-nonnegative values either.  The
predicate therefore carries finiteness of the collision integrals as a field,
interval integrability of the Duhamel integrand as a field, and states the
identity on real values.  Writing it any other way would have meant hiding an
analytic obligation inside a proof term.

One consistency check is proved: at time zero the Duhamel identity reduces to
the initial condition, which the predicate also carries as its own field.  That
is worth having because the two fields could have disagreed.

Not asserted anywhere: existence, uniqueness, propagation of nonnegativity, mass
conservation.  M3 still wants the paper-facing predicate and the reviewed
adapters connecting sufficiently regular classical solutions to it, and the plan
requires that when those land they claim only what they prove.

Proposition 5.12 remains open.

## The paper-facing solution predicate, and the one adapter that is proved

The last kinetic piece of milestone M3.

Definition 1.4 prints the Cauchy problem in differential form, and Theorem 1
then says only that "the solution `f(t,z)` to the Boltzmann equation (1.13)
exists on `[0, t_fin]`".  The source does not say which notion of solution is
meant.  The plan requires that this be recorded rather than quietly resolved, so
it is recorded in the file and the predicate is written to render the printed
equation and nothing else.

The rendering uses characteristics.  The left-hand side of (1.13) is
`(d_t + v . grad_x) f`, which is the derivative of the density along free
transport, so the predicate says exactly that: following a phase point, the rate
of change of the density is the collision operator there.  No separate time and
space derivatives appear, because the equation only ever uses their combination.

The adapter is proved, in one direction.  A paper solution, together with
interval integrability of the Duhamel integrand, is a mild solution.  The proof
is the fundamental theorem of calculus along a characteristic: for a target
point `z` at time `t`, the base point at time `s` is `freeTransport (s - t) z`,
the derivative field gives the integrand there, and the endpoints of the
integral are the initial datum transported to time `t` and the solution at `z`.

The converse is not proved and is not claimed anywhere.  A mild solution need
not be differentiable, so the two predicates are not stated to agree, and the
file says so in the same place it states the adapter.  This is the restriction
the plan asks for: the correspondence claimed is exactly the one proved.

As in the mild predicate, the collision operator is real valued and consumes a
finiteness certificate, so finiteness is a field and the differential identity
is on real values.

Milestone M3's kinetic pieces are now all present: collision operators, free
transport with its measure preservation, the `Bol_beta` norm, the mild
predicate, and the paper-facing predicate with its adapter.  What M3 also wants,
and what is still absent, is nonnegativity and mass conservation, the standing
bound (1.29) with Proposition A.1 behind it, and the shared estimate context.

Proposition 5.12 remains open.

## Instantiating the Theorem-1 model, and the two fields that would not go

The Theorem-1 survey listed instantiating `MainStatementModel` as the first
actionable step and noted it was blocked on missing kinetic pieces.  Those exist
now, so the instance is built.

Six of the eight fields became the real objects.  The initial datum is a
nonnegative phase density, the solution a time-dependent one, and the external
input the sector-density evolution the correlation functions are built from.
The solution predicate is the paper-facing one of Definition 1.4.  The error is
the equation-(1.18) `L¹` distance between the rescaled `s`-particle correlation
function and the product comparison density, and its nonnegativity is immediate,
being the real value of an extended-nonnegative integral.

Two would not go, and the way they failed is worth separating because the two
failures point in opposite directions.

The initial-data hypothesis (1.17) bounds `‖f₀‖` *plus* `‖∇ₓ f₀‖` in `Bol_{2β}`.
The library has the norm but no gradient of an extended-nonnegative density.
Instantiating with the first summand alone would have weakened the hypothesis
and so strengthened the conditional statement past what the source claims --
the one direction that must never happen quietly.  So the gradient bound is a
parameter of the construction and the field is the conjunction: the obligation
is visible in the signature of anyone who builds the model.

The Maxwellian bound (1.16) is an `L^∞` bound; what is written is the pointwise
bound at every phase point and time.  That is strictly stronger, so the
conditional statement is weaker, which is the safe direction -- but it is not
faithful, and calling it (1.16) without saying so would misdescribe the trust
boundary.  Both are now ledger rows.

What has not changed: `MainConditionalStatement` is still a `Prop`-valued
definition with no theorem claiming it holds, and this adds no connection
between the Theorem-1 statement and Proposition 5.12.  Instantiating an
interface makes the statement mean something concrete; it does not make it any
closer to being proved.

Proposition 5.12 remains open.

## The Maxwellian bound, restored to the source's strength

The previous entry flagged its own instantiation of equation (1.16) as
unfaithful and left it as a pending refinement.  It is now fixed.

`maxwellianEssSupBound` is the source's hypothesis: the essential supremum over
phase space of `e^{2β|v|²} f(t)` is at most `A`, at every time of the interval.
The concrete model uses it.  The pointwise bound is kept beside it, together
with the implication from pointwise to essential supremum, because the pointwise
form is what a caller usually has in hand and the implication is the direction
that holds.

The direction of the change is worth stating carefully, since replacing a
hypothesis usually needs justifying.  The pointwise bound is strictly stronger
than the essential-supremum one, so the earlier model demanded more of its
solutions than Theorem 1 does, and its conditional statement was therefore
weaker than Theorem 1.  Moving to the essential supremum weakens the hypothesis
and strengthens the statement -- but only up to the source's own strength, not
past it, because the source's hypothesis is exactly the `L^∞` bound.  This is a
restoration of faithfulness, not an extension of the claim.

The ledger row that recorded the unfaithfulness is now a resolved row recording
what was done and why the direction is safe.

Still open on the same statement: the `‖∇ₓ f₀‖` summand of (1.17), which remains
a parameter of the construction because the library has no gradient of an
extended-nonnegative density.  That one cannot be fixed by restating; it needs
either a real-valued density or a notion of gradient for the current one.

`MainConditionalStatement` remains a `Prop`-valued definition with no theorem
claiming it holds.

Proposition 5.12 remains open.

## Total mass, and what nonnegativity turns out not to be

Milestone M3 asks for nonnegativity, integrability and mass conservation of the
selected solution.  Working through them separates one non-item from one real
result and one genuine gap.

Nonnegativity is not a theorem, and writing one would have been a shell.
Densities here have type `PhasePoint d → ℝ≥0∞`, so their values are nonnegative
by typing and there is no proposition left to prove.  That is a consequence of
the representation choice, and it is recorded in the file so that the absence of
a nonnegativity lemma is not later mistaken for an omission.  The interesting
statement in this vicinity would be about a real-valued formulation, which this
development does not use.

Mass conservation splits, and only one half is available.  Total mass is
invariant under free transport: that is proved, and it is exactly the earlier
measure-preservation result read through the lower Lebesgue integral, with
measurability of the density as the explicit hypothesis it needs.
Measurability itself survives transport, so the identity iterates along the
flow.

The other half would need the gain and loss integrals to have equal totals,
which is the collisional symmetry of the hard-sphere kernel: the change of
variables exchanging pre- and post-collisional velocities, together with
invariance of the collision measure.  The library does not have that, and it is
not assumed here.  So this file contains no statement of the form "mass at time
`t` equals mass at time `0`", and none should be read into it.  Adding one would
mean either proving the symmetry or naming it as a hypothesis, and naming it
without need would inflate the ledger for a statement nothing yet consumes.

Proposition 5.12 remains open.

## Collisional symmetry: the missing ingredient, isolated

The other half of mass conservation needs the gain and loss integrals to have
equal totals.  Working out what that requires turned up far more existing
machinery than expected, and narrowed the gap to a single missing fact.

Already in the library, and none of it needed writing: the collision map and
both post-collisional velocities, the involution `collisionMap_twice`, the sign
flip `collisionCoefficient_post`, the swap-and-negate invariance
`collisionCoefficient_swap_neg`, and -- the ones that would have taken longest --
`measurePreserving_collisionMap_fixedNormal` and `lintegral_collisionMap`, a
change of variables for lower Lebesgue integrals at a fixed unit normal.  This
was the fifth near-duplication in the development and the first one caught
before writing rather than after, by checking the declaration names first.

Two small lemmas were genuinely missing and are added.  `collisionKernel_post`
records that the collision map sends the kernel to the *negative* part of the
same coefficient, which is exactly why that map alone does not exchange gain and
loss: the substitution is measure preserving, but the kernel is not invariant
under it.  `collisionKernel_swap_neg` records that swapping the two velocities
and reversing the normal does leave the kernel invariant, which is the
substitution the exchange actually uses.

That isolates the gap to one fact.  The velocity factors of the
swap-and-negate substitution are handled by the product-swap measure
preservation already in Mathlib; the normal factor needs invariance of the
collision sphere measure under reversing the normal.  The sphere measure here is
`Measure.toSphere` of ambient Lebesgue volume, which is reflection invariant
mathematically, but neither this development nor Mathlib carries that statement
for `toSphere`, and it is not assumed here.

So no gain/loss exchange and no mass-conservation statement appear.  The gap is
now a ledger row naming exactly the one missing measure-theoretic fact rather
than a vague reference to collisional symmetry.

Proposition 5.12 remains open.

## Sphere reflection invariance: route mapped, assembly not closed

No Lean landed in the library this step.  The attempt is recorded in full
because it got most of the way and the remaining obstacles are specific.

The target is the one fact the gain/loss exchange still needs: the collision
sphere measure is invariant under reversing the normal.  The route through
Mathlib is now known.  `Measure.toSphere` has the characterization
`toSphere_apply' : μ.toSphere s = dim E * μ (Ioo 0 1 • (val '' s))` for
measurable `s`, and ambient Lebesgue volume is negation invariant, so the
statement reduces to moving a negation through the image and the scalar action.

Three of the four steps are proved, in the ignored scratch witness
`tmp/SphereNegTry.lean` (50 lines, SHA-256 `357e70983f6bdfd8`): the negation map
on the sphere subtype, its measurability, and the identity
`val '' (neg ⁻¹' s) = -(val '' s)` relating the subtype preimage to the ambient
negation.

The fourth step and the assembly did not close.  Two specific things stopped it.
The scalar-set action `Ioo 0 1 • A` needs the pointwise notation to be opened for
the `Set ℝ` acting on `Set (Velocity d)`, which the scratch file did not do; and
with the rewrite chain as written the final `Measure.ext` argument hits a `whnf`
heartbeat timeout, so the chain needs restructuring rather than a missing lemma.
Neither is a mathematical obstruction.

Nothing was added to the library and nothing was assumed.  The ledger row naming
this as the missing fact stands unchanged, and no gain/loss exchange or
mass-conservation statement exists.  Stopping here rather than forcing the proof
through under time pressure is the same call made when free transport's measure
preservation was first attempted; that one closed on the next attempt once the
lemma names were pinned down first.

Proposition 5.12 remains open.

## Sphere reflection invariance, closed

The fact isolated two steps ago and left unproved last step is now proved.
`map_collisionNormalNeg` shows the collision sphere measure is invariant under
reversing the normal, and `measurePreserving_collisionNormalNeg` packages it in
the form change of variables wants.

The route was the one already mapped: `Measure.toSphere_apply'` expresses the
measure of a measurable subset of the sphere as the dimension times the ambient
measure of the open unit-interval dilation of its image, reversing the normal
negates that image, dilation by positive scalars commutes with negation, and
ambient Lebesgue measure is negation invariant.

Both things that blocked the last attempt were fixed as diagnosed, and neither
was mathematical.  The pointwise scalar action needed its notation opened, and
the long rewrite chain needed splitting: the commuting of dilation with negation
and the invariance of the ambient measure are now separate lemmas, so the final
argument is those two plus one `congr`.  The assembly still raises the heartbeat
limit, which the file explains -- the cost is unfolding `Measure.toSphere` twice
inside a `Measure.ext`, not delicacy in the proof.

This is the same pattern as free transport's measure preservation: a first
attempt that stopped short rather than forcing, then a clean close once the
obstacles were named.  Both times the second attempt needed no new mathematics.

The ledger row that named this as the missing fact is now a resolved row, with
the previous text kept for provenance.  What it unblocks -- the gain/loss
exchange and with it the collision half of mass conservation -- is not done: that
still has to be assembled from this, `lintegral_collisionMap`,
`Measure.measurePreserving_swap` and `collisionKernel_swap_neg`.  No
mass-conservation statement exists yet.

Proposition 5.12 remains open.

## Working out the gain/loss exchange, and the substitution it actually needs

The argument was worked out on paper before any Lean, and the first thing that
came out of that is that the substitution the previous entries kept pointing at
is the wrong one.

Swapping the two velocities *and* reversing the normal leaves the kernel
invariant, and it also leaves both the gain and the loss integrand invariant,
since each product is symmetric in its two factors.  A substitution that fixes
both integrands cannot exchange them.  That symmetry is real and already proved
in the library, but it is not the one this argument uses.

Reversing the normal *alone* is.  The collision coefficient is an inner product
against the normal, so it changes sign; the outgoing velocities subtract the
coefficient times the normal, so both sign changes cancel and the outgoing pair
is unchanged.  The kernel, being the positive part of the coefficient, becomes
the negative part.  So this substitution rewrites the gain integrand into the
same outgoing product against the negative-part kernel, leaving everything else
alone.

That gives the shape of the whole argument.  Reversing the normal takes the gain
integral to the negative-part kernel against the outgoing product; the collision
map, which is measure preserving at a fixed normal, then takes the outgoing
product to the incoming one and the negative part back to the positive part,
landing on the loss integral.  The sphere reflection invariance proved last time
is what makes the first substitution legitimate.

The pointwise facts for this are now proved: the sign change of the coefficient,
invariance of both outgoing velocities and of the whole collision map under
reversal, the kernel becoming the negative part, and the gain integrand's
rewriting under reversal.  The integral assembly is not done, and no gain/loss
equality or mass-conservation statement is asserted.

Proposition 5.12 remains open.

One architectural change was needed and is worth flagging, since it edits a
normative check rather than library code.  Placing the kernel-reversal lemmas
where they belong -- beside the kernel, in the kinetic layer -- made a layer-1
module import the two new hard-sphere modules, which the import-DAG check
classifies as layer 3 by default.  Both are genuinely foundational: the sphere
reflection module imports only the sphere measure, and the normal-reversal
module imports only that and the collision definitions, so both sit on layer-1
foundations and contain nothing but collision geometry and measure facts.  They
are now listed in the foundations set, which keeps the DAG sound rather than
weakening the check; the alternative would have been to put lemmas about the
collision kernel somewhere other than with the kernel.

Proposition 5.12 remains open.

## The first change of variables: pointwise done, integral step blocked

Assembling the gain/loss exchange starts with reversing the normal under the
sphere integral.  The pointwise half of that step is proved; the integral half
is not, and the obstacle is a unification blowup rather than a gap in the
argument.

`collisionNegativeGainIntegrand` names what reversing the normal produces: the
same outgoing product against the negative part of the coefficient.
`collisionGainIntegrand_normalNeg_eq` proves that the gain integrand at a
reversed normal is exactly that.  Both needed a raised heartbeat limit, which
the file explains -- unfolding the kernel and the two outgoing velocities is
expensive, not delicate.

The integral step is `∫⁻ ω` of that identity, composed with reflection
invariance of the sphere measure.  Mathematically it is two lines: rewrite the
integrand pointwise, then apply `MeasurePreserving.lintegral_comp`.  In Lean it
did not go through.  `lintegral_congr` against an explicitly stated goal times
out in `isDefEq` even at a million heartbeats, and it kept timing out through
three restructurings -- inlining the pointwise rewrite, extracting it as a
separate lemma, and splitting the two integral steps with the intermediate stated
in full.  A limit that survives a tenfold raise and three shapes is not a cost
problem, so raising it further would be the wrong response.

The theorem was removed rather than left broken, and nothing about the integral
step is asserted.  What is landed is the pointwise rewriting, which any later
attempt will use unchanged.  The likely fix is to avoid unfolding
`collisionNegativeGainIntegrand` during unification -- making it irreducible for
the step, or restating the integral identity directly in terms of the underlying
product rather than through the named definition -- but that is a guess and is
recorded as one.

This is the same call as the two previous stopping points: the sphere reflection
invariance and free transport's measure preservation both closed on a second
attempt after the obstacle was named precisely, and neither needed new
mathematics.

Proposition 5.12 remains open.

## The blocked step, unblocked: it was the measurability, not the integral

The step that resisted three restructurings last time is proved.  The diagnosis
recorded then was wrong, and the correction is the useful part of this entry.

Last time the timeout was attributed to `lintegral_congr` unifying against an
explicitly stated goal, and the recorded guess was that unfolding the named
integrand definition was to blame.  Neither was right.  Isolating the pieces one
at a time showed the blowup in a place that had not been suspected: the
*measurability hypothesis*.  Obtaining measurability in the normal by composing
the existing two-variable measurability with a constant-pair map is what times
out, and it times out on its own, with no integral anywhere in the statement.

Proving that measurability directly fixes it.  The direct proof mirrors the
two-variable one -- kernel, first outgoing point, second outgoing point, then
multiply -- and takes the same shape, so nothing about it is clever; it simply
never asks Lean to unify a composition against the product measurable structure.

With that in hand the rest went through as written: the change of variables is
the reflection invariance applied to the measurable integrand, and the composed
statement is that plus the pointwise rewriting proved last time.  The first of
the two changes of variables in the gain/loss exchange is now done.

The lesson worth keeping is about diagnosis rather than about this proof.  Three
restructurings were spent on the wrong suspect because the error location -- a
`rw` or an `exact` inside a tactic block -- was read as pointing at the step that
failed.  It was pointing at the term whose elaboration ran out of budget, which
was a hypothesis constructed several lines earlier.  Isolating each `have` into
its own standalone declaration found it in one pass.

Still to do for the exchange: the collision-map change of variables at a fixed
normal, and then the Tonelli work to combine the velocity integrals.  No
gain/loss equality and no mass-conservation statement is asserted yet.

Proposition 5.12 remains open.

## The second change of variables, at a fixed normal

Both halves of the gain/loss exchange now exist as changes of variables.  This
one turns the negative-part gain integrand into the loss integrand, at a fixed
unit normal, over the velocity pair.

Working it out on paper first paid off twice.  It showed that this step needs no
Tonelli -- it is already an integral over the pair, which is exactly the shape
`lintegral_collisionMap` wants -- and that it needs no measurability hypothesis
at all, because at a fixed unit normal the collision map is a measurable
equivalence and its change of variables applies to every nonnegative integrand.
Both facts made the Lean shorter than the previous step, which had to carry a
measurability hypothesis through.

The content is one pointwise identity: the loss integrand read at the outgoing
pair is the negative-part gain integrand read at the incoming pair.  That is
`collisionKernel_post` applied inside the product, and it is where the kernel
moves from the positive part to the negative one.

The file sits under the hard-sphere directory rather than beside the collision
operator, and the reason is worth recording since it is not where a reader would
first look.  The import DAG places the collision measure above the kinetic
layer, and this result needs both; putting the collision measure into the
foundations set instead would have pulled its own dependency chain in with it,
which is a larger change than this result justifies.  So the file follows the
higher layer and its namespace follows the file.

What remains for the exchange is the combination: apply the first change of
variables under the normal integral, the second under the velocity-pair
integral, and interchange the orders, which is where Tonelli and its
measurability hypotheses finally enter.  No gain/loss equality is stated yet, and
no mass-conservation statement exists.

Proposition 5.12 remains open.

## Combining the two changes of variables: Tonelli, and a missing finiteness

Three of the five steps of the combination are done, and the step that stopped
the fourth is a missing fact rather than a technique.

The first change of variables now applies inside the two velocity integrals, so
the total gain integral equals the total integral of the negative-part form.
That is two nested congruences over the lemma proved earlier and needs nothing
new.

The interchange needed two things.  Joint measurability of the negative-part
integrand in the velocity pair and the normal together is proved directly, in
the shape that worked before -- kernel, first outgoing point, second outgoing
point, multiply -- and not by composing lower-arity versions, which is what blew
up two steps ago.

The other thing was missing.  Tonelli wants the sphere factor to be s-finite,
and there was no such instance: nothing in the development had needed one.  The
collision sphere measure is in fact finite, since `Measure.toSphere` of the
ambient volume evaluates on the whole sphere to the dimension times the measure
of the unit ball, which is finite in finite dimension.  That instance is now in
the sphere-measure module, where it belongs, and with it the two velocity
integrals combine into one over the pair and the normal integral moves outside.

What remains of the combination is the second change of variables applied under
the outer normal integral -- which needs bridging `volume` on the pair with the
product measure -- and then reversing the interchange for the loss side.  No
gain/loss equality is stated yet, and no mass-conservation statement exists.

One formatting note worth keeping, since it cost a compile.  Writing
`(term\n  .field)` across a line break is parsed differently from
`(term).field`; the elaborator started inferring names from the wrong head and
reported unknown constants that had nothing to do with the intended lemma.
Using the explicit `Namespace.lemma (term)` form avoids it.

Proposition 5.12 remains open.

## The gain/loss exchange is proved

Integrated over the velocity, the gain and loss terms of the collision operator
have the same total.  `lintegral_collisionGain_eq_collisionLoss` states it, with
measurability of the density as its only hypothesis.

The chain is the one worked out on paper several steps ago, and it closed
without needing anything new beyond what the last two steps added.  Reverse the
normal inside the velocity integrals, which turns the gain integrand into the
same outgoing product against the negative-part kernel.  Combine the two
velocity integrals into one over the pair and move the normal integral outside.
At each fixed normal apply the collision map, which is measure preserving there
and sends the negative part back to the positive one while carrying the outgoing
product to the incoming one.  Undo the interchange on the loss side.

Two things from the earlier steps did the work: reflection invariance of the
collision sphere measure, which licenses the first substitution, and finiteness
of that measure, which licenses the interchange.  The ledger row for the
reflection invariance now records that it has a consumer rather than sitting as
a resolved but unused fact.

Three small frictions, all of the kind that cost a compile each and none
mathematical.  The loss side needed its own joint measurability, proved directly
as the gain side was.  Applying the fixed-normal change of variables under the
outer integral needed the product measure on the pair bridged to the ambient
volume first.  And the interchange lemma could not be stated as a standalone
`have`, because its implicit function argument is only determined by the goal;
stating the loss interchange in the same direction as the gain one and taking
the symmetric form fixed it.

What this unblocks is the collision half of mass conservation, which is the next
step and is not done: the collision operator is a real-valued difference and
needs its finiteness certificate, so stating that its integral vanishes will have
to carry that certificate explicitly.  No mass-conservation statement exists yet.

Proposition 5.12 remains open.

## The collision operator integrates to zero

The collision half of mass conservation.  Integrated over the velocity, the
collision operator vanishes: `integral_collisionOperator_eq_zero`.

It follows from the gain/loss exchange as soon as the real-valued difference can
be split into two integrals, and the proof is four rewrites.  What took the
thinking was deciding which hypotheses have to be visible, so that is what this
entry records.

The finiteness certificates stay as a hypothesis for two reasons, and the second
matters more than the first.  The operator cannot be formed without them, since
it is a difference of two extended-nonnegative integrals.  But also, without
finiteness the passage to real values sends an infinite total to zero, and the
theorem would then be true of situations where the mass is not conserved at all
-- vacuously satisfied rather than genuinely satisfied.  Hiding that hypothesis
would have made the statement look stronger than it is.

The two integrability hypotheses are what let the integral of a difference be
the difference of integrals.  They are stated on the real-valued terms, which is
where the Bochner integral needs them, rather than on anything upstream.

Measurability of the two terms is *not* a hypothesis, and that is worth saying
because it easily could have been.  Both follow from measurability of the
density: joint measurability of each integrand in the velocity pair and the
normal, integrated down twice.  The gain side needed its joint measurability
written, since only the loss and negative-part versions existed; it is the same
direct proof as those.  Four hypotheses would have been easier to write and
would have quietly asked the caller for something derivable.

This completes the collision half.  The transport half was proved earlier, so
both halves of mass conservation now exist as separate statements; what does not
exist is a statement that mass at time `t` equals mass at time `0`, which would
have to combine them along a solution and is not attempted here.

Proposition 5.12 remains open.

## Two ingredients for combining the halves of mass conservation

Combining the transport and collision halves along a solution turns out to need
four things, not one.  Two of them are landed here; the other two are named.

The Duhamel identity is a real-valued pointwise statement, so combining it with
the mass results means integrating it over phase space.  That immediately needs
real-valued versions of both halves, and it needs two Fubini interchanges: one
between the phase integral and the time integral, and one inside the collision
term between position and velocity.

`integral_transportDensity_toReal` is the real-valued transport half.  It needs
no measurability hypothesis, unlike the extended-nonnegative version, because
the change of variables goes through a measurable embedding rather than through
a lower Lebesgue integral -- and building that embedding meant giving free
transport its measurable-equivalence form, which is now available on its own.

`integral_collisionOperator_phase_eq_zero` is the collision half over the whole
phase point rather than over the velocity at a fixed position.  That is the
velocity statement integrated over positions, and the position-velocity Fubini
is the first of the two interchanges.  Its integrability hypothesis is explicit,
because Fubini needs it and nothing in the development supplies it.

What is not done, and what the combination still requires: the interchange
between the phase integral and the Duhamel time integral, and a change of
variables inside the time integral, since the Duhamel integrand reads the
collision operator at the back-transported point rather than at the point being
integrated.  Both are foreseeable rather than uncertain, but neither is written,
and no statement relating mass at time `t` to mass at time `0` exists.

Proposition 5.12 remains open.

## The back-transport change of variables, and the form the Duhamel term needs

The third of the four ingredients.  The Duhamel integrand reads the collision
operator at the back-transported point rather than at the point being
integrated, so before the collision half can be applied to it the two have to be
brought to the same point.  That is a change of variables along free transport,
which preserves phase-space measure, and it is now proved -- together with the
corollary that actually gets used: the collision operator read at a transported
point still integrates to zero.

The one thing worth recording is about the finiteness certificates, because it
was foreseen and the fix was to state the hypothesis differently rather than to
fight the elaborator.  The collision operator takes a certificate as an
argument, so the two sides of a change of variables mention certificates at
different points, and a pointwise hypothesis leaves the rewrite with two
certificates it cannot match.  Taking the certificates in universally quantified
form makes both sides mention the same term applied at the respective points,
and the change of variables goes through unchanged.  Anticipating that saved the
cycle: the statement was written in the right form the first time.

What remains is the interchange between the phase integral and the Duhamel time
integral.  That one is genuinely different from the three done so far, since the
time integral is an interval integral and the Fubini available is for measure
products; it will need the interval integral turned into a set integral first,
and its own integrability hypothesis.  No statement relating mass at time `t` to
mass at time `0` exists yet.

Proposition 5.12 remains open.

## Mass conservation for a mild solution

The total mass of a mild solution is constant on its interval.  Both halves were
proved separately several steps ago; this combines them along the Duhamel
identity, and the two remaining ingredients went in as planned.

The interchange between the phase integral and the Duhamel time integral turned
out to need no special handling: Mathlib carries a mixed Fubini for exactly the
case where one integral is an interval integral, so the statement is that lemma
read backwards, with its product integrability as an explicit hypothesis.  With
that and the back-transport result, the collision term vanishes at every time,
and the transport term carries the initial mass unchanged.

The result is stated with every analytic obligation visible, and there are
seven.  Measurability of each time slice, integrability of the gain and loss
terms at each time and position, and product integrability of the collision
operator are what the collision half needs.  The mixed-Fubini integrability is
what the interchange needs.  Integrability of the two summands is what splitting
the integral of a sum needs.  None of these is supplied by anything in the
development -- no solution is constructed anywhere -- so none is derived, and
the theorem asks for exactly what its proof uses.

That the hypothesis list is long is the honest outcome rather than a defect.
Each entry corresponds to a step that would otherwise be an unstated assumption,
and the alternative would have been to bundle them into a structure whose fields
a reader has to open to see what is being assumed.

What this is not: a statement about the paper-facing solution predicate, which
relates to the mild one in one direction only, or about the hard-sphere
correlation functions, which is where Proposition 5.12 lives.  It is mass
conservation for the Boltzmann equation in its mild form.

Proposition 5.12 remains open.

## Mass conservation for the paper-facing solution

The mass-conservation theorem now also applies to the predicate of Definition
1.4, through the single implication between the two solution notions that this
development proves: a paper solution, together with interval integrability of
the Duhamel integrand, is a mild one.  The new statement is that implication
composed with the previous theorem, so it carries the interval integrability
hypothesis as well as the seven analytic ones.

The direction matters and is stated in the file.  A mild solution is not shown
to be a paper solution, and this adds nothing toward that; it uses the
implication that exists.  So this is not a statement that the two notions of
solution agree, and it does not make the paper predicate a defined notion of
mild solution.

The finiteness certificate is the paper solution's own.  The conversion carries
it over unchanged, so the hypotheses can be stated against it and no
reformulation is needed at the seam.

## The standing bound (1.29), and monotonicity of the `Bol` norm in its weight

Section 1.5 replaces the hypotheses of Theorem 1 by a single bound on
`‖f(t)‖_{Bol beta} + ‖grad_x f(t)‖_{Bol beta}`, valid on the whole interval, and
uses that bound rather than (1.16) and (1.17) for the remainder of the paper.
It is now available as a named hypothesis, `StandingBolBound`, with a ledger row
recording why it is a hypothesis: the source derives it from Proposition A.1, an
appendix estimate on propagation of the `Bol` norm, which is not formalized
here.

The bound is not assumed as an axiom and nothing derives it.  Downstream
statements that need it will take it as an argument, which is the same treatment
the other external inputs receive.

What is proved is the structural fact the source's bookkeeping rests on: the
`Bol` norm is monotone in its weight parameter.  The initial datum is bounded in
`Bol_{2 beta}` by (1.17), the standing bound is stated in `Bol_{beta}`, and
Proposition A.1 runs with a weight decreasing from `beta(0) ≥ beta`; each of
those steps loses weight, and monotonicity is what makes the loss harmless.  It
runs one way only, from the larger weight to the smaller, and the file says so.

The proof is by monotonicity at each stage of the definition — the Maxwellian
weight, the weighted integrand, the local supremum, the lattice sum — which is
how the existing monotonicity in the function is proved.  Four short lemmas,
none of them delicate.

The density half of the standing bound descends in the weight as a consequence.
The full bound does not, and the file does not claim it does: the gradient
summand is an opaque parameter, so nothing is known about its behaviour under a
change of weight.  That summand is a parameter for the same reason it is one in
the concrete Theorem-1 model — an extended-nonnegative density has no spatial
gradient in this library — and dropping it would weaken the hypothesis and so
strengthen every conditional statement using it past the source's claim.

## The two sequences of equation (1.34)

Definition 1.6(3) fixes `beta_ell`, `theta_0` and `theta_ell`, which Section 14
uses to state Proposition 6.1: the `Bol` norm there is taken at weight
`beta_ell` and the error is bounded by `epsilon^{theta_ell}`.  Both sequences
are now defined, together with their endpoint values, positivity, upper bounds
and the direction in which they move across the layers.

The two share one interpolation factor, `9/10 + (L-ell)/(10L)`, so the factor is
named once and both sequences are defined from it.  Every fact about either one
is then a fact about the factor, which is what the source's own bookkeeping
relies on: both quantities decrease by exactly one tenth of their initial value
between the first and last layer.

One detail is recorded rather than smoothed over.  The value at `ell = 0` is `1`
only when `L` is positive; at `L = 0` the printed quotient divides by zero and
Lean's convention would return `9/10` instead of `1`.  The hypothesis is carried
where it is needed and omitted where it is not, rather than assumed globally.

`L` itself is not defined.  Definition 1.6(1) says only that it is "a large
positive integer depending on `(d, t_fin, beta, A, B)`", with no threshold, so
there is nothing to define.

## The shared main-estimate context and Propositions 6.1-6.3

Section 6 reduces Theorem 1 to Proposition 3.25 and three estimates.  Those
three are now stated, over a shared context, which is the part that carries the
content: four independently written specifications could quantify over four
unrelated packages of data, and an assembly built from those would prove
nothing.  `MainEstimateContext` owns one parameter block, one Boltzmann
solution, one `Proposition325Dependencies`, one class enumeration and one
integral realization, and all four inputs are predicates on it.  The
Proposition 3.25 specification already existed and is read on the context's own
data, so it refers to the same objects as the rest.

Proposition 6.2 is conditional in the source: (6.3) and (6.4) are concluded only
under (6.1)-(6.2) at every strictly earlier layer.  That hypothesis is a visible
argument of the predicate.  Dropping it would make the specification stronger
than the proposition it names, which is the direction that must never happen
silently, and it is not dropped: a short lemma discharges it from Proposition
6.1 holding at all layers, which is where the assembly gets it.

Two representation points are stated in the open.

The constant sequence `(C*_1, ..., C*_15)` of equation (1.31) is a parameter.
The source's condition on it is `C*_{j+1} >> (a suitable function of C*_j)`, and
that function is not named anywhere, so the condition as printed is not a
formalizable inequality.  The sequence therefore carries only the property the
estimates use, positivity, and the growth condition is not asserted.  This is
not a gap in the formalization: there is no statement in the source to render.

`(f^A)^rem` in (6.2) is a difference of densities and takes both signs, so its
`Bol` norm is the signed form of equation (1.15), with the absolute value inside
the supremum.  That norm is now defined alongside the extended-nonnegative one,
with the lemma saying the two agree on nonnegative functions.

The `L¹` norm needed by (6.3) is at an arbitrary finite label set `H`, not at an
initial segment `[s]`, so the existing configuration norm was generalized to
arbitrary label sets.  The two coincide definitionally where both apply.

## What the page-62 assembly still needs

`theorem_one_of_main_estimates` is not proved and nothing in this increment
claims it.  Its proof needs the iteration of the layer error (3.19), the `L¹`
theory of finite tensor products, and the measure of the excluded overlap
domain, none of which the library has.  The four inputs are bundled into a
structure so the assembly's signature is fixed, but that structure has no
consumer: no theorem derives anything from it.

## The excluded-overlap error: the combinatorial half

The page-62 assembly ends by replacing the tensor product `f(t_fin)^{otimes[s]}`
by its restriction to the non-overlap domain, at the cost of `C s^2 eps^d`.
The factor `s^2` is now proved, and the analytic half is isolated.

The complement of the non-overlap domain is exactly the union, over ordered
pairs of distinct labels, of the sets where those two particles lie within
`eps`.  That identity, the count `s(s-1)` of such pairs, and the union bound
turning a uniform two-particle estimate into an `s`-particle one are all
proved.  None of it uses the product structure of the integrand, so the results
are stated for an arbitrary extended-nonnegative function and specialized to
tensor products afterwards.

What remains is the two-particle estimate itself, and it is a visible
hypothesis, `ClosePairBound`.  It is where `eps^d` comes from -- the volume of
the ball the close pair is confined to -- and where the constant enters, through
the bound on the spatial density that the standing bound (1.29) supplies.

This is an internal proof obligation of the source, not an imported result, so
it takes no external-input row.  What blocks it is concrete and now identified:
the `s`-fold product integral has to be factored over the two distinguished
coordinates and the remaining `s-2`, and Mathlib's `lmarginal` API
(`lmarginal_union'`, `lmarginal_erase`, `lintegral_eq_lmarginal_univ`) is the
tool for exactly that.  The obligation is not hard mathematics; it is a
bookkeeping argument the library has not yet been asked to do.

The constant is a parameter rather than a value.  Definition 1.6(2) writes it as
`C`, meaning an unspecified constant depending only on
`(d, t_fin, beta, A, B)`, so there is nothing to supply.

## The Theorem-1 rate and the layer sequence agree

`paperTheta`, the rate frozen in the M0 statement interface, and
`paperThetaZero`, the initial value of the layer sequence of (1.34), were
introduced separately.  A one-line theorem now records that the first is half
the second, which is what the source means by `theta = theta_0/2`.  It holds by
definitional unfolding; the point of stating it is that no second convention has
crept in between the two files.

## The close-pair hypothesis is now a two-particle one

Last increment left the excluded-overlap estimate resting on a hypothesis about
`s` particles: a uniform bound on the integral of `f^{otimes[s]}` over the set
where two fixed particles are close.  The obstacle to reducing it was named
there, and it is now removed.  The `s`-fold product integral does factor, and
the factorization is proved.

The mechanism is the product-measure equivalence that splits the coordinates
along the predicate "is one of the two distinguished labels".  The product of
`f` over all labels splits the same way, the constraint depends only on the
first block, and the two blocks integrate independently.  The free block
contributes the mass of `f` once per coordinate, and there are `s-2` of them.

Two supporting facts were needed.  The product-integral identity existed only
for the initial segments `Fin N`, while the free block is indexed by a subtype
of labels, so it was transported to an arbitrary finite index along the
cardinality equivalence.  And the free labels had to be counted: exactly two are
distinguished when the two are distinct, so `s-2` remain.

The consequence is the point of the exercise.  Given that `f` has unit mass --
the source's own situation, since it is a Boltzmann solution and mass is
conserved -- a bound on the constrained *two-particle* integral gives the
`s`-particle hypothesis with the same constant.  The trust boundary moved from a
statement about `s` particles to one about two, which is what the source's proof
actually establishes.

Nothing about the geometry of the constraint is used, so the factorization is
stated for an arbitrary constraint on the two distinguished coordinates and
specialized to the close-pair set afterwards.

What is left is genuinely analytic and still open: bounding
`int int_{|x_1 - x_2| < eps} f(z_1) f(z_2)` by `C eps^d`.  That needs the volume
of an `eps`-ball together with a bound on the spatial density, which the
standing bound (1.29) supplies.  It remains an internal proof obligation with no
external-input row.

## The excluded-overlap estimate is now unconditional in its geometry

The `eps^d` of the page-62 excluded-overlap error is no longer assumed.  It is
the volume of a `d`-dimensional Euclidean ball, and the constant is the explicit
one Mathlib computes, `sqrt(pi)^d / Gamma(d/2 + 1)`.

The chain runs as the source intends it.  Integrating out the second particle's
velocity turns `f` into a spatial density; if that density is bounded by `rho`,
the second particle's contribution over the close-pair region is at most `rho`
times the volume of the `eps`-ball around the first particle's position.  The
first particle then contributes the total mass.  Combined with the factorization
of the previous increment and the union bound of the one before that, this gives

```text
mass of f^{otimes[s]} outside the non-overlap domain
    <= s^2 * rho * (volume constant) * eps^d
```

for a density of unit mass in positive dimension.  The source's `C` is now an
expression in the spatial-density bound and the dimension rather than an
unspecified constant.

What remains hypothesis is the bound on the spatial density.  The standing bound
(1.29) is what supplies it -- the `Bol` norm controls `f` against a Maxwellian
weight, and integrating in velocity bounds the spatial density -- but (1.29) is
itself a hypothesis here, so the density bound is taken directly.  That is the
weaker and more primitive of the two assumptions, which is the safe direction:
assuming less than (1.29) would be a defect only if the conclusion needed more.

Positive dimension is a hypothesis and is stated as one.  The ball-volume
formula needs a nonempty index type, and in dimension zero position space is a
point, so no estimate of the form `eps^d` could hold.  The source works in
`d >= 2` throughout.

Two pieces of plumbing were needed and are proved rather than assumed.  The
close-pair constraint lives on functions indexed by the two distinguished
labels, while the analytic estimate lives on ordered pairs of phase points, so
the two-element index was enumerated and the resulting identification shown to
preserve volume.  And the product over the two labels was shown to be the
product of the two values.

The earlier module's statement that the analytic half was "not discharged yet"
is corrected: it is discharged, in this file.

## The last hypothesis of the excluded-overlap estimate, derived

The excluded-overlap estimate rested on one property of `f`: that its spatial
density, obtained by integrating out the velocity, is bounded.  That is now
derived from a Maxwellian bound.

The derivation is the obvious one and it is complete.  A Maxwellian bound says
`e^{beta |v|^2} f` is at most `A`, so `f` is at most `A` times a Gaussian in the
velocity; Mathlib computes the mass of a Gaussian on a finite-dimensional real
inner product space, which at dimension `d` gives `(pi / beta)^{d/2}`.  The
spatial density bound is `A` times that.

The end of the chain is now an estimate whose constant contains no unspecified
quantity: for a density of unit mass in positive dimension satisfying a
pointwise Maxwellian bound,

```text
mass of f^{otimes[s]} outside the non-overlap domain
    <= s^2 * A (pi/beta)^{d/2} * sqrt(pi)^d / Gamma(d/2+1) * eps^d.
```

Every factor is explicit.  The source writes this as `C s^2 eps^d` under its
convention that `C` depends only on `(d, t_fin, beta, A, B)`, and the shape
agrees.

One difference from the source must be stated plainly.  The hypothesis used is
the *pointwise* Maxwellian bound, while equation (1.16) prints the
`L^infinity` one.  The pointwise form is strictly stronger, so this result is
weaker than the corresponding step of the source: it asks for more.  That is the
safe direction for a lemma whose conclusion feeds a hypothesis downstream, and
it is not hidden -- the two forms are separate definitions in the concrete
model, with only the implication from pointwise to essential supremum proved.
Deriving the spatial density bound from the essential supremum would give an
almost-everywhere conclusion, and the excluded-overlap argument would then have
to carry that; that work is not done here.

Mathlib's Gaussian integrability is stated for the complex Gaussian, so the real
one is obtained as its norm.

The claim in the previous file that the spatial density bound is "taken directly
rather than routed through" the standing bound is now qualified: it is still
taken directly there, and derived one file further on.

## Comparing two tensor products in `L^1`

Page 62 replaces the approximation by the solution inside a tensor product, at a
cost controlled by the one-particle difference.  That estimate is now proved:
if `f` and `g` both have `L^1` mass at most `M`, then

```text
‖ f^{otimes(s+1)} - g^{otimes(s+1)} ‖_{L1} <= (s+1) M^s ‖f - g‖_{L1}.
```

The proof is the telescoping identity `A a - B b = A(a-b) + (A-B) b` applied one
coordinate at a time.  Each induction step splits off the first particle,
bounds the difference pointwise by the two products, and integrates each of them
through the product measure.  Nothing is specific to phase space; what is used
is that the configuration measure is a product.

Two representation decisions are worth recording.

The densities compared are real valued, not extended nonnegative.  That is
forced by the statement: extended-nonnegative values have no subtraction, and
the printed quantity is the norm of a difference.  It also matches the existing
objects, since the approximation `f^A` of Proposition 3.25 is already real
valued.  The norm is the extended-nonnegative integral of the absolute value,
the same convention the configuration `L^1` norms already use.

The bound is stated for `s+1` particles rather than for `s`.  With `s` the
exponent would be `s-1` in the natural numbers, which truncates at zero and
makes the induction step false as stated; the `s+1` form carries the same
content with no truncation.

A real-valued form of the product-mass identity was needed and is proved by
pushing the absolute value through the product, which reduces it to the
extended-nonnegative identity already available at an arbitrary finite index.

## Where the page-62 assembly stands

Of its three ingredients, two are now proved.  The excluded-overlap error is
complete with an explicit constant, and the tensor-product comparison is
complete.  What remains is the iteration of the layer error (3.19), which is
untouched.  The assembly itself is still not attempted.

## Iterating the layer error

Page 62 discards the error term of the cumulant expansion by applying equation
(3.19) repeatedly and combining with the bound on the first error.  That
iteration is now proved.

The content is a discrete Gronwall inequality.  Proposition 3.25(3) gives
`Err = Err^1 + Err^2` with `Err(0) = 0`, equation (3.19) bounds `Err^2` at a
layer by a factor times `Err` at the previous layer, and (6.4) bounds `Err^1`.
Together these say `E(0) = 0` and `E(ell) <= a(ell) + c(ell) E(ell-1)`, whose
solution is the sum over earlier layers of `a(k)` times the amplification
accumulated since.

That is proved first for arbitrary extended-nonnegative sequences, then
instantiated at the context's own error norms.  Proving it abstractly is not a
way of avoiding the specific quantities; it is that they play no role.  The
argument uses only the recursion, and separating the two makes the closed form
checkable without reference to what the factors are.

The first-error bound (6.4) is deliberately *not* substituted.  The iterated
statement keeps the first errors symbolic, so that it is independent of that
estimate; substituting is a separate step.

Two hypotheses are visible rather than derived.  Measurability of the error
terms is one: the Proposition 3.25 data carries no measurability for them, so
the triangle inequality for the `L^1` norm cannot be proved without assuming it.
The particle-count range is the other, since (3.19) and (6.4) hold on `s <= A_ell`
and the iteration needs all layers at once.

### A discrepancy in the source

Equation (3.19) on page 22 carries the exponent `-2(d-1) Lambda_ell^2 A_ell`,
while the display on page 62 that iterates it prints
`-(d-1) Lambda^2 A`, without the factor `2`.  The two do not agree.

The abstract form does not have to choose, and the instantiation uses the factor
from (3.19), which is the estimate actually being iterated.  Nothing in this
development asserts the page-62 display.  This is recorded rather than resolved:
deciding which is intended would require re-deriving (3.19), which is Section 5's
work, and is not something a formalization should settle by preference.

### Where the page-62 assembly stands

All three ingredients now exist: the excluded-overlap error with an explicit
constant, the tensor-product comparison, and this iteration.  The assembly
itself, `theorem_one_of_main_estimates`, is still not attempted, and the four
main-estimate inputs still have no consumer.

## Mapping the page-62 assembly, and a gap in equation (1.15)

With the three ingredients in place the assembly on page 62 was read line by
line against what the library has.  The result is a clear picture and one
finding that matters more than the bookkeeping.

### What the assembly needs

Five steps.  Replacing `f_s` by the truncated `f~_s` is (3.14) with (6.5), and
is immediate from what exists.  Discarding the error term uses the iteration
just proved.  Replacing `f^A` by `f` uses the tensor-product comparison.
Discarding the nonempty-`H` terms uses (6.3) with `s <= |log eps|`.  The
indicator error is the excluded-overlap estimate, already complete.

Three of those five are asserted qualitatively in the source.  "Which is
negligible", "we may omit", "are also negligible in `L^1`", and the error terms
written `O_{L^1}(eps^theta)` are not inequalities: the source gives no explicit
constant or threshold for them, only the parameter relations of (1.33) as
justification.  Formalizing the assembly therefore means replacing each by a
named quantitative hypothesis.  None has been invented here; recording that they
are qualitative is the point.

### The gap

The step from (6.2) to an `L^1` bound needs the `Bol` norm to dominate the `L^1`
norm.  That inequality is now proved, and proving it exposed a hypothesis the
source does not state.

Equation (1.15) sums local suprema over `|x - k| <= 1` for `k` in the integer
lattice.  For the sum to see all of position space those balls must cover it,
and Euclidean balls of radius one around the integer lattice do not: a point at
the centre of a lattice cell is at distance `sqrt(d)/2` from every lattice
point, so they cover exactly when `d <= 4`.  In dimension five and above a
function supported near cell centres has `Bol` norm zero and positive `L^1`
norm, so no inequality of this shape can hold.

Theorem 1 is stated for every `d >= 2`, and page 62 uses this step without
comment.

Two readings would repair it: taking `|x - k| <= 1` in the supremum norm, so the
regions are cubes and cover in every dimension, or using a lattice fine enough
for its unit balls to cover.  The printed formula is a Euclidean ball, and
choosing between repairs is not a formalization's decision.  So the covering is
a named hypothesis, `LatticeBallsCover`, the estimate is proved under it, and
nothing here claims the step holds unconditionally.

This is recorded, not resolved.  It is the second such finding: the exponent in
(3.19) and the one in the page-62 display that iterates it also disagree.

## Two steps of the page-62 assembly, and what the other three need

The proof of Theorem 1 from Propositions 6.1-6.3 runs in five steps.  Two are
now carried out; the state of the rest is recorded exactly.

**Step 1, proved.**  Replacing the correlation function by its truncation costs
at most `eps^{3^{-d-2}}` in `L^1`.  This is equation (3.14) read as a difference
and bounded by (6.5).  Both are quantitative in the source, so the step goes
through outright.

**Step 2, proved as far as the source's arithmetic goes.**  The iterated bound
on the layer error now has (6.4) substituted at each layer, giving the closed
sum page 62 displays.  What the source does next is judge that sum negligible,
justified by the parameter relations of (1.33) with no constant printed.  That
judgement is not proved and no threshold has been supplied for it.

**Step 3, not assembled.**  Replacing the approximation by the solution inside
the tensor product.  Both ingredients now exist -- the tensor-product comparison
and the bound of the `L^1` norm by the `Bol` norm -- but joining them needs an
`L^1` bound on the approximation itself, which the source obtains from
`int f_0 = 1` together with conservation of the `L^1` norm along the Boltzmann
equation.  Mass conservation is available in this development, but it is stated
for a mild solution and the approximation is not one, so the connection is not
immediate.

**Step 4, not done.**  Discarding the terms with nonempty `H`.  This needs the
sum over subsets of `[s]` of the tensor factor times the cumulant, bounded using
(6.3) and `s <= |log eps|`, and then judged negligible.  The judgement has the
same character as step 2's.

**Step 5, complete.**  The excluded-overlap error, with an explicit constant.

### What the qualitative steps would cost

Steps 2 and 4 end in judgements rather than inequalities: "is negligible thanks
to our choice of the sequences", "are also negligible in `L^1`", and errors
written `O_{L^1}(eps^theta)`.  Formalizing the assembly means replacing each by
a named quantitative hypothesis, and the hypothesis would have to say roughly
what the conclusion says.  That is worth stating plainly: for those two steps a
faithful formalization can record the source's arithmetic, which is done here,
but cannot derive the conclusion the source draws from it without supplying a
threshold the source never prints.

## Step 3 of the page-62 assembly

Replacing the approximation by the solution inside the tensor product is now
carried out, with every constant written out.

The chain is short.  Equation (6.2) bounds the remainder of (6.1) in
`Bol_{beta_ell}`; the `L^1`-by-`Bol` estimate converts that to `L^1`, which is
where the covering hypothesis of (1.15) enters; equation (6.1) turns it into a
bound on `f^A - f`; and the tensor-product comparison lifts it to the `s+1`-fold
powers.  The result is

```text
‖ (f^A)^{otimes(s+1)} - f^{otimes(s+1)} ‖_{L1}
    <= (s+1) M^s * (ball volume) * (Gaussian mass) * eps^{theta_ell},
```

with `M` any common bound on the two `L^1` masses.

The `L^1` bound on the approximation itself is also proved: its mass is at most
the solution's plus the remainder's, which is the source's
`‖f^A(t_fin)‖_{L^1} <= 1 + eps^theta` with the constant shown rather than
absorbed.

### Why the solution's mass is a hypothesis

Theorem 1 assumes `int f_0 = 1`, and the source appeals to conservation of the
`L^1` norm along the Boltzmann equation.  This development proves that
conservation -- but for a *mild* solution, and the shared context's solution is
a bare time-dependent density with no mild-solution structure attached.

Deriving the hypothesis would mean requiring the context to carry a
mild-solution witness.  That is a change to the interface, not a consequence of
it, and it would also strengthen every statement downstream that mentions the
context.  So the mass is taken as a hypothesis and the reason is recorded at the
theorem.

This is not the same situation as steps 2 and 4.  There the missing piece is a
threshold the source never prints; here the missing piece is a structural link
between two things the development already has, and closing it is ordinary work
rather than a judgement call.

### Where the assembly stands

Steps 1, 2, 3 and 5 have their arithmetic complete.  Step 4 is untouched.  Steps
2 and 4 additionally require judgements the source does not quantify, and those
are not supplied.

## Step 4 of the page-62 assembly, one summand at a time

Each term of the cumulant expansion (3.15) is now factored: for a fixed `H`, the
`L^1` norm of the tensor factor times the cumulant equals the cumulant's `L^1`
norm times the approximation's mass to the power of the number of complementary
labels.

This came from generalizing what was already there rather than writing something
new.  The pair factorization of an earlier increment split a product integral
along the predicate "is one of two distinguished labels"; the same argument
works for any predicate on labels, with an arbitrary function of the selected
coordinates in place of a constraint.  That general form is proved and the pair
version is its special case in shape, so equation (3.15) -- where the cumulant
depends on `H` and the tensor factor is a product over the complement -- splits
by the same lemma.

Two small reconciliations were needed and are proved.  Equation (3.15) indexes
the cumulant by `H` itself, while splitting the configuration integral produces
the subtype of paper labels lying in `H`; the identification between them
preserves volume.  And the tensor factor, written in the source as a product
over all of `[s]` with ones on `H`, is the product over the complementary labels.

### What step 4 still needs

Summing over the nonempty `H` and concluding that the total is negligible.  The
sum is ordinary work.  The conclusion is not: it is the same kind of judgement
as step 2's, resting on `s <= |log eps|` and the parameter relations, with no
threshold printed.  It is not made here.

### Where the assembly stands

Every step now has its arithmetic either complete or reduced to a single
remaining summation.  What is missing is of two kinds, and they are different:
the thresholds behind the source's "negligible" in steps 2 and 4, which cannot
be supplied without inventing them, and the structural link letting the
solution's mass be derived rather than assumed in step 3, which is ordinary work.

## Step 4, summed

The cumulant expansion's main sum is now bounded: its `L^1` norm is at most the
sum, over subsets `H` of the particle labels, of the cumulant's `L^1` norm times
the approximation's mass to the power of the number of complementary labels.

Each summand is an equality, from the factorization of the previous increment;
only the triangle inequality across the sum loses anything.  The general
finite-sum triangle inequality for this norm was needed and is proved.

The `H = ∅` term is included rather than separated.  It is the main term
`(f^A)^{⊗[s]}`, and pulling it out belongs to the step that compares the
remainder against it, not to this bound.

### What is left of the page-62 assembly

Every step's arithmetic is now complete.  Two things are not, and they remain
different in kind.

The judgements.  Steps 2 and 4 finish by declaring their bounds negligible --
"thanks to our choice of the sequences", and using `s <= |log eps|`.  No
threshold is printed for either.  A hypothesis strong enough to close them would
restate their conclusions, so none has been added.

The structural link.  Step 3 assumes the solution's mass rather than deriving
it, because the development's mass conservation is stated for a mild solution
while the shared context carries a bare time-dependent density.  Closing that is
ordinary work on the interface.

So the assembly is not blocked by missing mathematics in the ordinary sense.  It
is blocked at two points by the source's own qualitative reasoning, and at one
point by an interface choice this development made.

## Closing the structural gap in step 3

Step 3 assumed the solution's mass rather than deriving it, because mass
conservation was proved on real values while the shared context and everything
around it work with the extended-nonnegative total mass.  That gap is now
closed, and it was a conversion rather than a missing theorem.

Two statements do it.  The first converts a total mass to the real integral of
the density, which needs the density to be finite pointwise and integrable --
those are what let the real value be read back, and they are hypotheses since
nothing supplies them.  The second is mass conservation itself, restated on
`totalMass`.  With unit initial mass it says the solution has unit mass at every
time of the interval, which is exactly Theorem 1's `int f_0 = 1` together with
conservation, and exactly what step 3 needs.

The witness stays with the caller.  Adding a mild-solution field to
`MainEstimateContext` would have discharged the hypothesis everywhere at once,
but it would also strengthen every statement mentioning the context, including
the ones that never use it.  Requiring the caller to supply the witness keeps
the step-3 estimate applicable to a solution however its mass happens to be
known.  The docstring there now says so.

Note what this did and did not remove.  It did not remove a hypothesis from any
existing theorem: the mass is still an argument of the step-3 bound.  What it
added is a way to satisfy that argument from the development's own mass
conservation, which previously had no route to it because of the value
representation.  That is a smaller claim than "the hypothesis is gone", and it
is the accurate one.

### The page-62 assembly after this

Of the three things that were missing, one is now available.  The two that
remain are the judgements in steps 2 and 4, and those are of a different kind:
the source declares its bounds negligible without printing a threshold, so there
is nothing to formalize short of inventing one.

## The spatial density bound from the hypothesis the source actually makes

The excluded-overlap chain reached its spatial density bound from a *pointwise*
Maxwellian bound, while equation (1.16) prints an `L^infinity` one.  The
pointwise form is strictly stronger, so that step asked for more than the source
does.  The source's own hypothesis now also yields a bound, and the difference
between the two is exactly where it should be: in the conclusion.

From the essential supremum one gets the Gaussian bound on `f` almost
everywhere, not everywhere, and hence the spatial density bound at almost every
position rather than at every one.  Passing from an almost-everywhere statement
about phase points to one about positions with an inner velocity integral is
Fubini for the almost-everywhere filter, which is why this version needs `f`
measurable and the pointwise version does not.

The pointwise lemma behind both was generalized rather than duplicated: it
previously assumed the Maxwellian bound at every point and concluded at one, and
now assumes it at the one point it concludes about.  That is a weaker
hypothesis, so nothing that used it broke.

### What this did not do

It did not replace the everywhere version downstream.  The excluded-overlap
chain consumes a bound holding at every position, and switching it to the
source's hypothesis means carrying almost-everywhere statements through the
close-pair estimate and the union bound.  That work is not done, and until it
is, the chain ending in the page-62 excluded-overlap constant still rests on the
stronger hypothesis.

So the accurate statement is: the gap is now visible from both sides and the
source's side is proved as far as the density bound, not that the chain has been
moved onto it.

## The excluded-overlap chain now runs on equation (1.16)

The previous increment derived the spatial density bound from the source's
`L^infinity` hypothesis but left the chain consuming the stronger pointwise one.
The chain has now been moved.

Nothing about the estimates changed.  The spatial density bound was weakened to
its almost-everywhere form and every lemma below it accepted that without
alteration, because the almost-everywhere hypothesis enters exactly where the
inner velocity integral is bounded, and the conclusion there is about the outer
position variable, which is quantified over freely.  Concretely, the local mass
bound holds for *every* centre even though the density bound holds only for
almost every position, since the almost-everywhere quantifier is over the
variable being integrated.

That was the substantive question of this increment and it could have gone the
other way.  If the close-pair estimate had needed the density bound uniformly in
the centre, the almost-everywhere form would not have sufficed.

So the page-62 excluded-overlap constant now rests on the hypothesis the source
states, `‖e^{2 beta |v|^2} f(t)‖_infinity <= A`, and not on a strengthening of
it.  The pointwise form is kept and still implies the other, since it is often
what a caller holds.

### The honest scope of this

The gap recorded earlier is closed for this chain only.  Nothing was claimed
about other places where a pointwise bound might be standing in for (1.16); the
concrete Theorem-1 model still has both forms as separate fields with only the
one implication proved between them, which remains correct and unchanged.

## A convention the specification was missing: `E_empty = 1`

Mapping the page-62 assembly against what the library has turned up a gap in the
Proposition 3.25 specification itself, not in the estimates.

Equation (3.15) sums over all subsets `H` of `[s]`, the empty one included, and
the empty term carries the tensor product over all of `[s]`.  For that term to
*be* the tensor product -- which is what page 62 relies on when it says the
truncated correlation is close to `(f^A)^{tensor [s]}` -- the empty cumulant has
to equal one.

The source fixes this.  It appears where the expansion is set up, in the
hypothesis of Proposition 5.16 on page 49: "with `E_empty = 1` by convention".
Equation (3.15) does not repeat it, and the library's rendering of (3.15)
followed the printed equation, so the convention was absent.

It is now part of the specification.  Nothing constructs a `Proposition325`
witness, so adding the field breaks nothing; what it changes is that the
specification now says everything (3.15) needs in order to mean what the source
uses it for.

### Why this matters for the assembly

Without the convention the `H = empty` summand would be an unknown function
times the tensor product.  The expression remains well-typed, but identifying
that summand with the main tensor term and separating it from the rest would be
unjustified.  The assembly was blocked on this and the blockage was invisible
until the chain was written out.

### Status of the assembly

The chain itself is now clear.  On the paper-label side the three ingredients
exist -- the truncation gap, the iterated layer error, and the subset sum -- and
with the convention in hand they combine by the triangle inequality into a bound
on the distance between the correlation function and the tensor power.  Joining
that to the remaining two steps needs the coordinate bridge between one-based
paper labels and `Fin s`, which the library has but which has not been applied
here.

## The page-62 label-coordinate bridge is now explicit

The coordinate obstruction recorded above is closed without changing the
paper's carrier.  `paperConfigurationMeasurableEquiv_symm_apply` identifies
evaluation of the inverse `[s]`-to-`Fin s` measurable equivalence one coordinate
at a time, and `oneParticleTensorComplement_empty_symm_apply` then proves that
the `H = empty` tensor of equation (3.15) is exactly the ordinary product over
`Fin s`.  There is no Jacobian, factorial, or normalization factor: the
coordinate map preserves product phase volume.

Two exact extended-`L¹` equalities expose the transported integrals.  The first
handles an arbitrary paper-label function minus the empty tensor; the second
specializes both sides to empty tensors.  Consequently
`paperConfigurationTensorPowerGap_le` is the one-based coordinate form of the
already proved quantitative Step-3 estimate, with the exact coefficient
`s * M^(s-1)` for `1 <= s`.  It intentionally does not assert the final-paper
range `ell = L` or `s <= A_L`; those dependencies belong to the eventual
page-62 caller.

The same coordinate bridge is now applied to the original-flow data.
`proposition325ExactCorrelation_symm_apply` identifies the paper-label pullback
with the existing equation-(1.11) `rescaledCorrelation`, while
`MatchesOriginalFlow.correlation_symm_apply` and
`MatchesOriginalFlow.rescaledCorrelation_ne_top` transport the package's exact
real realization and its finiteness premise.  No flow existence, correlation
estimate, or new `toReal` premise is introduced.

This closes the representation part of the next assembly step.  The remaining
frontier is theorem-facing: combine the already proved truncation, cumulant
error, nonempty-subset, tensor replacement, and excluded-overlap bounds in the
paper's exact range, then connect that bound to the final indicator-weighted
equation-(1.18) norm.  The qualitative "negligible" judgements in Steps 2 and 4
remain unquantified by the paper and are not silently promoted to inequalities.

## The empty cumulant is now separated in the page-62 `L1` estimate

`Boltzmann.Estimates.truncatedCorrelationApproximationTensorGap_le` consumes
equation (3.15) and the discrete-layer convention `E_empty = 1`.  It identifies
the empty-subset summand with the full tensor of `f^A`, removes that summand, and
bounds the remaining extended `L1` gap by the exact finite sum over
`H.Nonempty` plus `layerErrorNorm`.

The public summation carrier is the paper carrier
`H : PaperLabelSubset s` filtered by `H.1.Nonempty`.  A private equality bridges
this carrier to the implementation's erasure of the unique empty subset.  The
complement exponent remains the literal cardinality of `[s] \ H`; it is not
silently rewritten to an arithmetic surrogate.  The theorem asks for
measurability only of `f^A` and the nonempty cumulants, so no measurability of
the empty cumulant or the total error is added.

This inequality is derived from (3.15); it is not printed verbatim on page 62.
It supplies the structural triangle inequality used by Steps 2 and 4, but it
does not call their terms negligible, choose an epsilon threshold, substitute
Proposition 6.2, compare `f^A` with the solution, or introduce the excluded-
overlap indicator.  The next theorem-facing task is to specialize this bound at
the final layer and combine the already quantified Step-1, Step-3, and Step-5
bounds while leaving the paper's two qualitative negligibility judgements
explicit.

## The page-62 estimate now reaches the equation-(1.18) error carrier

`Boltzmann.Estimates.correlationErrorL1_le_paperCorrelationTensorGap_add_excludedOverlap`
closes the indicator and coordinate seam at the end of page 62.  For the exact
original-flow correlation supplied by `MatchesOriginalFlow`, it bounds the
existing ENNReal `correlationErrorL1` by the paper-label real correlation-to-
full-tensor gap plus the product density's mass on the complement of
`D_s^epsilon`.

The proof preserves the public convention for infinite ENNReal values.  The
correlation is pointwise finite by the original-flow bridge, while the product
density is required finite only almost everywhere; only on that set is the
symmetric truncated difference identified with a real absolute value.  The
indicator is split exactly into its zero and one cases, and
`productDensity * (1 - indicator)` is proved equal to the complement-set
indicator before integration.  The paper-label norm is transported through
the existing measure-preserving `[s]`-to-`Fin s` equivalence, with no Jacobian,
factorial, or rescaling factor.

This is an inequality bridge, not the rate in Theorem 1.  The next production
step is the fully quantitative final-layer assembly: retain the explicit
finite Step-2 and Step-4 budgets, insert the Step-1 and Step-3 estimates, and
apply the existing essential-supremum excluded-overlap bound.  The later Main
statement still needs a common package linking its estimate context to the
initial law, original-flow realization, and generated sector evolution for
every requested final time; arbitrary external `W` cannot be silently
specialized.

## The final-layer page-62 budget is assembled explicitly

`Boltzmann.Estimates.finalLayerCorrelationErrorL1_le_explicit` now combines the
five quantified ingredients used on printed page 62 and lands directly in the
exact ENNReal equation-(1.18) error carrier.  Its right-hand side retains:

- the Step-1 truncation term `epsilon ^ mainEstimateBaseExponent d`;
- the finite Step-4 sum over nonempty paper-label subsets, with the literal
  complement-label cardinality in the tensor-mass exponent;
- the finite Step-2 layer sum over `Finset.Icc 1 L`, including every recorded
  `layerFactor` product;
- the Step-3 tensor-product error with its exact one-particle mass budget; and
- the Step-5 excluded-overlap constant derived from the final Maxwellian
  essential-supremum bound.

The public particle range is exactly `1 <= s` and `s <= A_L`.  A private
arithmetic lemma derives the per-layer caps required by the stored error
iteration from the equation-(1.32) `A` and `Lambda` identities, so the theorem
does not ask the caller for a stronger all-layer range.  The conclusion is at
the selected final time `t_fin = L * tau`, not uniformly at arbitrary time.
The correlation need not be
measurable; only the truncated correlation is assumed almost-everywhere
measurable, which is precisely what the ENNReal triangle split consumes.

The assembly is conditional on the existing `MainEstimates` package and exact
`MatchesOriginalFlow` bridge, as well as the displayed measurability,
pointwise-finiteness, mass-one, `LatticeBallsCover`, and final Maxwellian
essential-supremum premises.  It consumes these inputs; it does not construct
or weaken any of them.

This is the complete explicit final-layer budget, not the final rate theorem.
The paper only calls the Step-2 and Step-4 expressions negligible, without
printing the epsilon threshold or constant needed to collapse them to one
power.  The remaining rate work also includes the scalar absorption of the
fixed Step-3 and Step-5 factors.  Beyond that selected-final-time estimate, the
uniform statement still requires the concrete initial law, hard-sphere flow,
and paper Boltzmann solution to be connected to one context at every requested
time.

## The Step-4 subset sum has an exact binomial reduction

`Boltzmann.Estimates.stepFourNonemptySubsetSum_le_binomial` proves the finite
combinatorial estimate behind Step 4 on printed page 62.  It starts with the
literal sum over nonempty `PaperLabelSubset s`, preserves the gain indexed by
`H.card` and the mass power indexed by the cardinality of `[s] \ H`, and bounds
it by

`ofReal (epsilon ^ base) * (massBound + ofReal (epsilon ^ gain)) ^ s`.

The proof includes the exact complement-cardinality and powerset bridges.  It
does not replace the one-based paper carrier by an unreviewed arithmetic sum,
and positivity of `epsilon` is the only sign condition needed for the real
power factorization.

`stepFourNonemptySubsetSum_le_paperTheta_of_terminalAbsorption` then uses the
paper range `s <= |log epsilon|` and `A_terminal_spec` to reduce the desired
Step-4 paper-rate bound to one scalar inequality at `A_L`.  That terminal
absorption inequality remains an explicit premise.  The present parameter
package contains `0 < epsilon < 1` and positivity of the `Cstar` sequence, but
not the quantitative smallness threshold hidden by Definition 1.6(2), so the
premise cannot honestly be manufactured from the current fields.

This closes the Step-4 combinatorial reduction, not the final rate.  Step 2
still lacks a quantitative relation between `tau` and `epsilon`; Step 3 still
has fixed Maxwellian, ball-volume, mass, and tensor factors to absorb; and Step
5 still has its explicit `s^2` constant.  Each of those threshold comparisons
must remain visible until an exact smallness package is supplied.

## The explicit final-layer budget now reaches the concrete Main model

`Boltzmann.Estimates.finalLayerExplicitBudget` names the complete five-term
right-hand side of the equation-(3.19)-based final-layer assembly.  The public
theorem `finalLayerExplicitBudget_eq` is the exact expansion bridge, and
`finalLayerExplicitBudget_ne_top` proves that every finite sum, finite product,
Gaussian factor, ball volume, and `ofReal` term in that expression is finite.
Consequently the existing ENNReal estimate can be transported through
`ENNReal.toReal` without the `toReal top = 0` convention losing information.

`Boltzmann.Main.concreteMainStatementModel_correlationError_selectedFinalTime_le_explicitBudget`
performs that transport.  It uses the literal paper range
`s <= |log epsilon|`, the exact terminal-cap equivalence, the sector evolution
generated by the supplied initial law and original hard-sphere realization,
and the selected real time `ctx.time L`.  The definition of that real time is
proved to match the nonnegative `finalTime` used by equation (1.18).

This is a concrete-model bridge only at the selected final time and for the
generated evolution.  It does not quantify over arbitrary external sector
evolutions, does not cover every time in `[0,T]`, and does not assert that the
named budget is at most the paper power.

## Step 2 now has an exact conditional rate boundary

`stepTwoLayerSummand` and `stepTwoLayerBudget` name the proved layer-iteration
expression.  Their carriers remain `k in Icc 1 ell` and
`j in Icc (k+1) ell`; the stored `layerFactor` retains the factor `2` from
equation (3.19).  The page-62 `k=0` shorthand and its omitted factor are not
silently adopted.

`StepTwoClosureAtRate ctx ell rho` is exactly the missing scalar statement that
this budget is at most `epsilon^rho`.  A pointwise boundary allocating
`epsilon^rho / ell` to each of the exactly `ell` summands implies the closure,
and the existing source-exact layer iteration plus that closure implies
`layerErrorNorm <= epsilon^rho`.  A second endpoint accepts any uniform
summand majorant together with its finite-cardinality absorption inequality.

No theorem constructs these scalar premises.  The current parameter structure
only knows `0 < tau`; it contains no quantitative relation between `tau` and
`epsilon`, so positive epsilon decay is not derivable from its fields alone.

## The complete selected-final-time rate layer is now explicit

`FinalLayerExplicitBudgetClosureAtRate` names the single scalar comparison
between the complete five-term budget and an arbitrary power `epsilon^rho`.
The existing equation-(1.18) estimate consumes this boundary without changing
any analytic or representation premise.  Its concrete-Main counterpart gives
the same real-power bound for the generated evolution at `ctx.time L`.

The Step-3 and Step-5 terms now have public exact names.  Their definitions
retain respectively

- `s * (1 + oneParticleGap)^(s-1) * oneParticleGap`, including the terminal
  Gaussian and unit-ball factors; and
- `s^2` times the displayed Maxwellian, dimensional, `epsilon^d`, and ball-
  volume constants.

Both terms are monotone up to `A_L`.  Therefore a scalar threshold proved only
at the terminal particle cap propagates to every `s <= A_L`.  These theorems
transport a supplied threshold; they do not construct one.

`paperThetaZero_div_two_le_mainEstimateBaseExponent` closes Step 1 without a
new threshold: because `0 < epsilon < 1`, the larger Step-1 exponent gives a
smaller power than `epsilon^(theta_0/2)`.  The exact decomposition theorem
then rewrites `finalLayerExplicitBudget` as Step 1 plus the named Step-4 sum,
the existing Step-2 budget, and the exact Step-3 and Step-5 terms.

`FinalLayerPaperRateAllocation` records four supplied termwise power bounds and
one final scalar inequality for the sum of all five allocated powers.  This
last field is essential: bounding each of five nonnegative terms by the final
power would only bound their sum by five times that power.  The allocation
constructs `FinalLayerExplicitBudgetClosureAtRate` at `theta_0/2` without such
an invalid constant absorption.

Finally,
`concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_of_rateAllocation`
uses the existing identity `paperTheta d = theta_0/2` and reaches the exact
paper exponent in the real error field.  This is the strongest honest current
capstone: every analytic premise and every scalar allocation remains explicit,
the evolution is generated from the supplied initial law and original flow,
and the time is only `t_fin`.  It neither constructs the smallness threshold
nor proves the arbitrary-input, all-time conclusion of Theorem 1.

## The terminal scalar gates now assemble into the rate allocation

`finalLayerStepFourBudget_le_epsilonPower_of_terminal` generalizes the
terminal-cap Step-4 reduction to an arbitrary allocated exponent.  This is
essential for the final five-term sum: assigning Step 4 the complete target
power would leave no room for the other four nonnegative contributions.  The
proof uses the exact binomial majorant, the literal range
`s <= |log epsilon|`, and the terminal-cap equivalence; it does not create the
terminal scalar comparison.

`FinalLayerPaperRateAllocation.of_scalarBounds` now assembles one supplied
Step-4 terminal comparison, an existing `StepTwoClosureAtRate`, supplied
terminal Step-3 and Step-5 comparisons, and the still-explicit five-power sum
gate.  Thus callers no longer need to populate the allocation fields by hand,
while every quantitative smallness obligation remains visible.  In
particular, this constructor proves neither existence of the scalar gates nor
a common `epsilon_0`, and it does not extend the selected-time capstone to a
uniform-time theorem.

## Strict rate gaps now produce the five-power absorption threshold

`exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow` proves the generic scalar
fact behind the paper's finite power absorption: for a finite family of rates
strictly above a target rate, one positive threshold works for every later
`epsilon` below it.  The proof keeps the quantifier order
`rates -> exists epsilon_0 -> forall epsilon`, factors out the target power,
and transports the finite nonnegative real sum exactly through
`ENNReal.ofReal`.

`exists_pos_finalLayerAllocatedPowers_le_paperTheta` specializes this result
to the exact Step-1, Step-4, Step-2, Step-3, Step-5 order used by
`FinalLayerPaperRateAllocation`.  The fixed Step-1 exponent has a strict gap
above `theta_0/2`; the other four gaps remain explicit hypotheses.  This
constructs the allocation's final sum-of-powers gate below one threshold that
depends only on the dimension and four rates.  It does not construct the
individual Step-2--5 bounds or combine their separate thresholds into the
single uniform `epsilon_0` required by Theorem 1.

## The Step-5 logarithmic terminal budget now has a uniform threshold

`exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow` formalizes the
standard absorption of a fixed finite constant times an arbitrary logarithmic
power and a stronger epsilon power.  The constant, logarithmic exponent,
source rate, and target rate all precede the threshold; epsilon is quantified
after it.  No fixed context is used to hide this dependency order.

`finalStepFiveBudget_terminal_le_of_logPowerScalar` is the exact representation
bridge.  It uses only `A_L <= |log epsilon|`, preserves the displayed
Maxwellian and Euclidean-ball constants, and rewrites the real and ENNReal
natural powers without changing normalization.

Finally, `exists_pos_finalStepFiveBudget_terminal_le_epsilonPower` fixes
`d`, positive `beta`, the paper amplitude, and a target rate strictly below
`d` before choosing one threshold.  Every later compatible context below that
threshold satisfies the exact terminal Step-5 bound.  The theorem neither
chooses a target rate above `theta_0/2` nor merges its threshold with those for
Steps 2--4 or the final five-power sum.

## The Step-3 logarithmic tensor factor now has a uniform threshold

`exists_pos_terminalTensorLogCap_le_epsilonPower` proves the scalar mechanism
needed for page-62 Step 3.  If the one-particle constant is finite, the source
exponent is positive, and the target exponent is strictly smaller, one
threshold controls
`n * (1 + K epsilon^alpha)^(n-1) * K epsilon^alpha`
for every later epsilon and every natural `n <= |log epsilon|`.  The proof first
uses `n K epsilon^alpha <= 1` to bound the middle power by `exp 1`, then absorbs
the remaining logarithmic factor at the target rate.

`finalStepThreeBudget_terminal_le_of_logCapScalar` is the exact representation
bridge.  It retains the closed-unit-ball volume, the terminal Gaussian mass
at `9 beta / 20`, and the terminal exponent `9 theta_0 / 10` before identifying
the scalar expression with the named Step-3 budget.

Finally, `exists_pos_finalStepThreeBudget_terminal_le_epsilonPower` fixes the
dimension, positive `beta`, and a target rate below `9 theta_0 / 10` before
choosing the threshold; compatible contexts and their epsilon are quantified
afterward.  This closes the Step-3 terminal absorption mechanism but does not
choose a rate above `theta_0/2`, construct the Step-2 or Step-4 gates, merge the
separate thresholds, or produce the all-time context family of Theorem 1.

## The Step-4 terminal binomial gate now has a uniform threshold

`exists_pos_logCap_twoGapBinomial_le_epsilonPower` controls a source epsilon
power times
`(1 + K_1 epsilon^alpha_1 + K_2 epsilon^alpha_2)^n`
under the natural cap `n <= |log epsilon|`.  The two finite constants and all
four rates precede the threshold.  Each perturbation contributes at most one
after multiplication by the logarithmic cap, so the binomial power is bounded
by `exp 2`; the stronger source power then absorbs that constant.

`finalLayerStepFourTerminalBinomial_le_of_logCapScalar` identifies the generic
base with the exact terminal common mass bound.  It preserves the closed-ball
and terminal Gaussian constant, the exponent `9 theta_0 / 10`, and the second
gain `(Cstar 14)⁻¹`.

`exists_pos_finalLayerStepFourTerminalBinomial_le_epsilonPower` fixes `d`,
positive `beta`, positive `Cstar 14`, and a target rate below the Step-4 source
exponent before choosing the threshold.  Compatible contexts and epsilon are
quantified afterward.  This now constructs the terminal comparison consumed
by `FinalLayerPaperRateAllocation.of_scalarBounds`; it still does not choose an
allocation rate above `theta_0/2`, construct the Step-2 hierarchy, merge the
separate thresholds, or extend the selected-time result uniformly in time.

## The Step-2 fixed-context logarithmic boundary is explicit

`stepTwoPointwiseThresholdAtRate_of_log` exponentiates one supplied logarithmic
comparison for each `k in Finset.Icc 1 ell`.  Its `log ell` term allocates one
`ell`th of the target power to each summand, while its future-layer sum retains
the carrier `Finset.Icc (k + 1) ell` and the exponent
`-2(d-1) Lambda_j^2 A_j`.  The theorem lands in the existing exact pointwise
Step-2 threshold.  `stepTwoClosureAtRate_of_log` then closes the complete
positive-layer budget through the previously proved finite-sum bridge.

This source mapping deliberately follows equation (3.19) on locked-PDF page
34.  That equation contains the factor `2`, whereas the shorthand iteration
on printed and locked-PDF page 62 starts at layer zero and prints the exponent
without that factor.  The formal budget instead starts at layer one by
Proposition 3.25(3)'s `Err(0) = 0` convention and does not assert that the two
displays are verbatim equal.

Both new declarations are conditional at one already fixed
`(ctx, ell, rho)`.  They construct neither a positive `epsilon_0` nor the
qualitative `tau`--`epsilon` hierarchy of Definition 1.6 and equation (1.33),
do not vary `tau` with epsilon, and add no uniform-time or context-family
conclusion.  The reviewed source file
`Boltzmann/Estimates/PageSixtyTwoStepTwoLogRate.lean` has SHA-256
`2adeb5863efd24cfd7af639355a274366d542717bd27efe6f6d8e40930bf65fb` and
110 lines.

## Step 2 now has a bounded-width uniform epsilon threshold

`proposition325_A_eq_terminal_pow` and
`proposition325_Lambda_eq_terminal_pow` iterate the two exact recurrences in
equation (1.32).  They express every earlier natural particle and cluster cap
as a stated power of the terminal cap.  This is the representation bridge
needed to use Definition 1.6 without replacing its integer caps by real-valued
surrogates.

`exists_pos_stepTwoClosureAtRate_boundedWidth` fixes `d`, `L`, an upper
positive width `tauMax`, and the requested rate `rho` before choosing
`epsilon_0`.  Under `2 <= d`, `1 <= L`, and `tauMax < 1`, the actual context
and its positive width are quantified afterward.  Every later
`MainEstimateContext` with layer count `L`, actual width at most `tauMax`, and
epsilon below the threshold satisfies `StepTwoClosureAtRate ctx L rho`.
No context whose width equals `tauMax` is assumed or constructed.

The derived private transport uses monotonicity of `Real.log` on positive
widths: the logarithmic comparison proved with `tauMax` dominates the same
comparison for every smaller actual width.  It changes neither the layer
carriers nor the exact recurrence loss.  The previous theorem
`exists_pos_stepTwoClosureAtRate_fixedScales` retains its declaration
signature and is now a thin wrapper obtained by taking the fixed width itself
as `tauMax`.  The target `rho` remains algebraically arbitrary; only a caller
who assumes `0 < rho` interprets the conclusion as epsilon decay.

The proof uses the exact floor consequences of `A_L = |log epsilon|`, namely
`A_L <= |log epsilon| < A_L + 1`, together with the equation-(1.32)
recurrences.  Their rapidly increasing earlier powers make the fixed upper
width's `tauMax^(Lambda_k/10)` gains dominate all future epsilon losses.  Thus
the qualitative symbols in (1.33) are not assigned an invented numerical
meaning, and the actual positive width may vary after the threshold provided
it remains at most `tauMax`.

The iterated budget continues to follow Proposition 3.25(3) and equation
(3.19) on locked-PDF page 34: its outer carrier is `Finset.Icc 1 L`, its
future carriers are `Finset.Icc (k + 1) L`, and every future loss retains the
factor `2`.  The page-62 shorthand instead starts at layer zero and omits that
factor, so it is recorded as a shorthand rather than declared definitionally
equal to the formal budget.

Definition 1.6(1) first fixes the paper data, then chooses `L`, and defines
`tau = t_fin / L`.  The bounded-width theorem does not make any of those
choices, produce an actual width, prove that identity, or derive the required
upper bound.  It is conditional on an existing context and does not construct
the context family, choose the parameters or a positive allocation rate,
cover `t = 0`, or produce the arbitrary-time conclusion of Theorem 1.  At
that Step-2 checkpoint, the separate Step-2--5 and finite-sum thresholds had
not yet been merged through the bounded-width interface.

The reviewed source file
`Boltzmann/Estimates/PageSixtyTwoStepTwoFixedScales.lean` has SHA-256
`e1cf9975722b3521672e25502356b6ef3d0dea5d05f98be816d092edde73270a`,
494 lines, and 21217 bytes.

## The fixed-scale scalar allocation now has one common threshold

`exists_pos_finalLayerPaperRateAllocation_fixedScales` intersects the five
positive thresholds already proved for fixed-scale Step 2, terminal Steps
3--5, and the final five-power absorption.  It feeds all five resulting scalar
bounds to `FinalLayerPaperRateAllocation.of_scalarBounds`, so one
`epsilon_0 > 0` now constructs the exact selected-final-time scalar allocation
at every later compatible context.

The dependency order is explicit.  The dimension, layer count, positive width
below one, positive `beta`, positive `Cstar 14`, real `maxwellianA`, and all
four allocation rates and strict rate gaps precede `epsilon_0`.  The context,
its epsilon comparison, particle number `s`, and logarithmic-cap premise are
quantified afterward.  The conclusion is uniform over compatible contexts
with the fixed `L`, `tau`, `beta`, and `Cstar 14`.

The scalar theorem allows `s = 0`, which is an auxiliary generalization of the
allocation constructor.  A paper-facing use must still supply the literal
condition `1 <= s`.  Likewise, the Step-5 expression uses exactly
`ENNReal.ofReal maxwellianA`, so no sign condition is needed for this scalar
identity.  The paper-facing theorem still requires `0 <= A` and proof that
the supplied value is the actual Maxwellian bound used by the analytic
estimate.

This common threshold does not construct a `MainEstimateContext` or discharge
its analytic premises.  It does not choose `L`, `tau`, or the four rates,
prove `tau = t_fin / L`, derive `tau < 1`, cover `t = 0`, or create one context
family and threshold uniform over every time and later paper input.  It closes
the fixed-scale selected-final-time scalar allocation only, not Theorem 1.

The reviewed source file
`Boltzmann/Estimates/PageSixtyTwoCommonRateThreshold.lean` has SHA-256
`290adf2afbcf56febd312dcd80a9b1a95dc8a902b2b323935ba5cefde38a2574`,
111 lines, and 5242 bytes.

## The common threshold now reaches the concrete selected-final-time error

`exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales`
chooses the fixed-scale common `epsilon_0` before every compatible
`MainEstimateContext` and before every analytic and representation premise.
For each later context below that threshold, it constructs the scalar rate
allocation and consumes it through the exact final-layer Main bridge.

The conclusion concerns the grand-canonical evolution generated from the
supplied original-flow realization and initial one-particle density, at the
selected time `ctx.time ctx.layerCount = t_fin`.  It reaches exactly
`epsilon^(paperTheta d)` in the real `correlationError` field; it neither
substitutes an arbitrary external evolution nor changes the paper exponent.

The quantifier order is now explicit at this boundary.  Fixed scales,
constants, amplitude, allocation rates, and all strict gaps precede
`epsilon_0`; the context and epsilon comparison come next.  The
`gradientBound`, `MainEstimates`, initial law, original flow, original-flow
match, particle number, measurability and finiteness facts, mass identity,
`LatticeBallsCover`, and Maxwellian bound are all later explicit premises.
None is hidden in the threshold choice.

The Maxwellian premise retains the exact right-hand side
`ENNReal.ofReal maxwellianA`; the bridge creates no sign condition or bound.
A paper-facing caller must still provide `0 <= A` and show that this is the
actual Maxwellian bound.  In particular, the theorem does not construct the
context, `MainEstimates`, flow, measurability, mass, covering, or Maxwellian
inputs.

The theorem also does not select `L`, `tau`, the constants, or the rates,
prove `tau = t_fin / L`, derive `tau < 1`, handle `t = 0`, or construct an
all-time context family.  It therefore does not establish that its fixed
choices have only the threshold dependencies allowed by Theorem 1, and does
not prove the uniform-time theorem.

The reviewed source file
`Boltzmann/Main/FinalLayerRateThresholdBridge.lean` has SHA-256
`cd37e46dd42f9376aa89af92c11c0f0f3df76b4f7cd7ce9db8fba9798d23df68`,
122 lines, and 6167 bytes.

## The page-62 intermediate exponent now chooses all allocation rates

`exists_pos_finalLayerPaperRateAllocation_fixedScales_paperRates` specializes
all four rate slots of the common scalar theorem to
`7 * paperThetaZero d / 10`.  Page 62 uses the intermediate exponent
`(theta + theta_L) / 2`; equation (1.34) gives
`theta = theta_0 / 2` and the exact terminal identity
`theta_L = 9 * theta_0 / 10`, so this rate is exactly
`7 * theta_0 / 10`.  A private equality bridge records that identity against
the formal `layerTheta L d L`, rather than replacing the layer sequence by an
informal shorthand.

Positivity of `theta_0` proves the four lower gaps above `theta_0 / 2`.  The
same explicit rate is below the Step-3 terminal exponent, the Step-4 source
exponent, and the dimensional Step-5 exponent for `2 <= d`.  Consequently the
public specialization removes all four real rate parameters and all seven
rate-gap premises from the fixed-scale scalar allocation theorem.

The eight calculation helpers remain private and are not registered in the
public API.  The public result still fixes `d`, `L`, `tau`, `beta`,
`maxwellianA`, and `Cstar 14` before `epsilon_0`, then varies compatible
contexts and every `s` under the logarithmic cap.  Its auxiliary conclusion
still allows `s = 0`; a paper-facing caller must retain `1 <= s`.

This specialization does not add `0 <= maxwellianA` or construct its actual
analytic bound, a context, scales, constants, or any analytic premise.  It
does not prove `tau = t_fin / L`, derive `tau < 1`, cover `t = 0`, or produce
an all-time context family.  The current Main-level threshold bridge remains
generic in four supplied rates; this scalar specialization has not yet been
transported to a rate-free Main signature.

The reviewed source file
`Boltzmann/Estimates/PageSixtyTwoPaperRateThreshold.lean` has SHA-256
`d3e08ce163a1a49cf8fe15e269accb341eeddafd31e4d05273dbd08861faf965`,
122 lines, and 5073 bytes.

## The canonical page-62 rate now reaches the selected-final-time Main error

`exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_paperRates`
feeds the previous checkpoint's canonical `7 * paperThetaZero d / 10` rate
allocation into the exact Main bridge.  It removes all four rate parameters
and seven gap proofs while retaining the selected generated evolution and the
exact `epsilon^(paperTheta d)` conclusion.

The quantifier boundary remains explicit: fixed scales, constants, and
`maxwellianA` precede `epsilon_0`; compatible contexts and all analytic and
representation premises follow it.  `LatticeBallsCover d` is still the
substantive Step-3 spatial-cover premise and remains visible.  A paper-facing
caller still owes `0 <= A` and the actual Maxwellian bound.

This endpoint does not select fixed scales or constants, construct contexts or
analytic inputs, prove `tau = t_fin / L`, handle `t = 0`, provide uniform-time
contexts, or establish Theorem 1's allowed threshold dependencies.  The
reviewed source file
`Boltzmann/Main/FinalLayerPaperRateThresholdBridge.lean` has SHA-256
`6fd140033baa06896f536aad273268cb18f97985811e37861302e02caf797f17`,
110 lines, and 5556 bytes.

## The Euclidean lattice-cover obstruction is exact

`latticeBallsCover_iff_dimension_le_four` proves that the closed Euclidean
unit balls centered at the integer lattice cover position space exactly when
`d <= 4`.  Nearest-integer rounding gives squared distance at most `d / 4`,
including the closed-ball equality case in dimension four.  For `5 <= d`,
the point with every coordinate equal to one half has squared distance at
least `d / 4 > 1` from every lattice point.  Thus the spatial cover used by
the existing equation-(1.15) `Bol`-to-`L1` argument is a genuine obstruction
in dimensions five and above, not an unproved all-dimensional fact and not a
license to replace the printed balls by cubes or a finer lattice.

`Proposition61L1RemainderBoundAt` isolates the exact Step-3 `L1` remainder
estimate with the existing phase-space domain, closed-unit-ball volume,
Gaussian mass at `beta_ell`, and equation-(6.2) epsilon power unchanged.  The
old route still proves this boundary from `LatticeBallsCover d` and
`Proposition61At`.  Under equation (6.1), the boundary is exactly equivalent
to the corresponding `L1` bound for `f^A - f`.

This all-dimensional predicate is a replacement boundary, not a proof that it
holds in every dimension.  Three direct Step-3 consumers now accept it in
place of `LatticeBallsCover d`, with their previous domains, constants,
epsilon exponents, and conclusions unchanged.  The new final-assembly cores
`finalLayerCorrelationErrorL1_le_explicit_of_remainderL1` and
`finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1` likewise take
the exact final-layer boundary as an explicit analytic premise.

The original `finalLayerCorrelationErrorL1_le_explicit` and
`finalLayerCorrelationErrorL1_le_explicitBudget` declaration signatures are
byte-for-byte identical to the preceding checkpoint.  They are now thin
wrappers that recover the boundary from their old cover premise and
Proposition 6.1.  This preserves downstream compatibility without asserting
that the boundary holds unconditionally for `5 <= d`.

At that checkpoint, the downstream FinalRateClosure and Main modules had not
yet acquired boundary-taking variants and still called the old
`LatticeBallsCover d` interfaces.  The obstruction was therefore isolated
rather than discharged.  It concerned only the Step-3 conversion from the
printed `Bol` norm to `L1`; the separately proved Step-5 excluded-overlap
estimate was unchanged.

The reviewed geometry source
`Boltzmann/Estimates/LatticeBallsCoverDimension.lean` has SHA-256
`de12967c90472149e6288e716b4a8ba74fb41f86c35b95f332f6df16f928a5f3`,
120 lines, and 4584 bytes.  The reviewed replacement-boundary source
`Boltzmann/Estimates/PageSixtyTwoRemainderL1Boundary.lean` has SHA-256
`9128fcac1dc5a4343a0c0acf97fc437b4d40a25e628ab44e8829fc168113b348`,
78 lines, and 3260 bytes.  The reviewed direct-consumer source
`Boltzmann/Estimates/PageSixtyTwoRemainderL1Consumers.lean` has SHA-256
`1e2dfe6c69b7cb16b52e8fd41571f8fd8244bf1727e3ac262dd6e5b36d62c8d6`,
169 lines, and 7514 bytes.  The refactored
`Boltzmann/Estimates/PageSixtyTwoFinalAssembly.lean` has SHA-256
`591023748521056e17f3be05a663b147993749a52282740baf49d265ce8e4f5d`,
690 lines, and 32171 bytes.

## The selected final time has an exact equation-(1.30) representation bridge

Locked-PDF page 13, Definition 1.6(1), first fixes
`(d, t_fin, beta, A, B0)` and the bound `B`, then chooses a large positive
integer `L`, and defines `tau = t_fin / L` in equation (1.30).
`Proposition325Parameters.finalTime_eq_of_tau_eq_div` records the exact
conditional algebraic consequence in `NNReal`: for an existing parameter
block and supplied nonnegative time `t`, the displayed width identity implies
that its represented terminal layer time equals `t`.

`MainEstimateContext.selectedTime_eq_of_tau_eq_div` transports the same fact
to the real-valued selected time `ctx.time ctx.layerCount = (t : Real)`.  The
quantifier order is intentionally conditional: the parameter block or context
and `t` precede the equality premise.  The lemmas neither choose `L` or `tau`
nor encode the paper's allowed dependencies for those choices.

The bridge does not prove its `tau = t / L` premise, derive `tau < 1`, prove
the interval subdivision also printed in (1.30), construct a context or a
positive-width realization at `t = 0`, rebase one context to another time, or
provide an arbitrary-time or uniform-time family.  It is independent of the
bounded-width Step-2 threshold and changes no PLAN theorem statement.

The reviewed source
`Boltzmann/Estimates/FinalTimeRepresentationBridge.lean` has SHA-256
`0aa9ff97c229ee284890206eb422f1a2fb96a224b9130ed297ddeb24deca4687`,
57 lines, and 2183 bytes.

## The selected-final-time rate chain now accepts the exact remainder boundary

`finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1`
composes the page-62 named five-term budget with its supplied scalar
power-closure and the exact equation-(1.18) correlation-error estimate.  Its
only change from the previous rate endpoint is that the terminal Step-3 input
is the explicit all-dimensional predicate
`Proposition61L1RemainderBoundAt ctx ctx.layerCount`, rather than
`LatticeBallsCover d`.

The same boundary now reaches the concrete generated evolution at the
selected final time.  The generic theorem
`concreteMainStatementModel_correlationError_selectedFinalTime_le_rpow_of_explicitBudgetClosure_of_remainderL1`
concludes the requested `Real.rpow epsilon rho` bound, and
`concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_of_rateAllocation_of_remainderL1`
specializes it through a supplied `FinalLayerPaperRateAllocation` to the exact
paper exponent `paperTheta d`.  Neither theorem changes the evolution, time,
particle range, normalization, or other analytic premises.

The three old cover-taking declaration signatures are byte-for-byte identical
to the preceding checkpoint.  Each is now a thin wrapper: it combines the
old cover with the final-layer Proposition-6.1 field of `MainEstimates`, builds
the exact remainder boundary, and invokes the corresponding new core.  The
boundary itself remains an explicit analytic obligation and is not proved
unconditionally for `5 <= d`.  The independent Step-5 excluded-overlap
estimate is unchanged.

At that checkpoint, the fixed-scale threshold endpoints in
`FinalLayerRateThresholdBridge` and `FinalLayerPaperRateThresholdBridge` had
not yet been generalized.  They still called the old wrappers and therefore
exposed `LatticeBallsCover d`.  No context, analytic
premise, scale choice, `tau = t_fin / L` proof, zero-time case, or uniform-time
family is constructed, so no all-dimensional Theorem-1 conclusion follows.

The reviewed `Boltzmann/Estimates/PageSixtyTwoFinalRateClosure.lean` has
SHA-256
`495689be1ad28fdb9b22824ea64057496ded55265171d83a71c8502b1cab079a`,
137 lines, and 6584 bytes.  The reviewed
`Boltzmann/Main/FinalLayerRateBridge.lean` has SHA-256
`07b7c83e2ccc76a6d5b0aa0d0347647588b3bbc9da9bf76bc21910c36215ccc4`,
259 lines, and 13245 bytes.

## Both fixed-scale threshold chains now accept the remainder boundary

`exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_of_remainderL1`
preserves the full generic-rate dependency order.  The dimension, fixed layer
count and positive width, `beta`, `maxwellianA`, `Cstar 14`, four allocation
rates, and all seven rate gaps precede the chosen positive `epsilon_0`.
Compatible contexts and their epsilon comparison follow it, and every
analytic and representation premise follows the context.  At the former
cover position, the theorem now quantifies the exact final-layer
`Proposition61L1RemainderBoundAt` and feeds it to the reviewed selected-time
paper-rate core.

`exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_paperRates_of_remainderL1`
is the canonical rate-free chain.  It keeps only the fixed scales, constants,
positivity conditions, and dimension bounds before `epsilon_0`; the exact
page-62 rate and its gaps are supplied by the existing scalar allocation
theorem.  Its context, epsilon comparison, analytic inputs, and final-layer
remainder boundary all remain later quantifiers.  Both conclusions retain the
same generated grand-canonical evolution, selected final time, particle
range, and exact `epsilon^(paperTheta d)` power.

The two old `LatticeBallsCover d` threshold signatures are byte-for-byte
identical to the preceding checkpoint.  Each wrapper chooses the same scalar
threshold through its new core and, only after a context and `MainEstimates`
are supplied, combines the visible cover with the final Proposition-6.1 field
to construct the boundary.  Thus the new cores do not prove an
all-dimensional remainder estimate, while the compatibility route remains
valid under its original premises.  The independent Step-5 estimate is
unchanged.

Neither new core constructs a context, `MainEstimates`, flow match,
measurability, mass, Maxwellian estimate, fixed input, or proof of the new
boundary.  The old wrappers derive only that boundary, conditionally from the
cover plus Proposition 6.1.  No theorem here proves `tau = t_fin / L`, handles
`t = 0`, packages contexts uniformly in time, or establishes Theorem 1's
allowed dependency statement.

The reviewed generic-rate source
`Boltzmann/Main/FinalLayerRateThresholdBridge.lean` has SHA-256
`089753089f563394022f2e95a4137d722ddf66219382709b624b1d114f579a31`,
214 lines, and 11261 bytes.  The reviewed canonical-rate source
`Boltzmann/Main/FinalLayerPaperRateThresholdBridge.lean` has SHA-256
`d28bcd10985fcd9d6d309625ab69ddd04d5405ea519c0db10f1710e40ffe7602`,
190 lines, and 9941 bytes.

## The common scalar allocation threshold is now uniform below a width bound

`exists_pos_finalLayerPaperRateAllocation_boundedWidth` fixes `d`, `L`, an
upper positive width `tauMax`, `beta`, `maxwellianA`, `Cstar 14`, four
allocation rates, and their seven strict gaps before choosing one positive
`epsilon_0`.  Every compatible `MainEstimateContext` follows that threshold;
its actual positive width is required only to be at most `tauMax`, and the
width comparison, parameter equalities, epsilon comparison, and particle
number all occur after the context.

The proof takes the minimum of exactly five existing positive thresholds: the
bounded-width Step-2 threshold, the terminal Step-3, Step-4, and Step-5
thresholds, and the five-allocated-powers absorption threshold.  Only the
Step-2 call changes from the old exact-width common theorem.  The other four
thresholds and `FinalLayerPaperRateAllocation.of_scalarBounds` are unchanged.

`exists_pos_finalLayerPaperRateAllocation_boundedWidth_paperRates` supplies
all four rates with the exact page-62 value
`7 * paperThetaZero d / 10 = (theta + theta_L) / 2`, using equation (1.34)
and the terminal layer identity.  It removes the four rate binders and seven
gap proofs while preserving the same width and threshold order.  The eight
private rate-calculation helpers are unchanged.

The old `exists_pos_finalLayerPaperRateAllocation_fixedScales` and
`exists_pos_finalLayerPaperRateAllocation_fixedScales_paperRates` signatures
are byte-for-byte identical.  They are thin wrappers obtained by taking
`tauMax = tau`; an exact context-width equality then supplies the reflexive
upper-width comparison.

Both new scalar conclusions retain the auxiliary case `s = 0`; a paper-facing
caller still needs `1 <= s`.  They also retain the exact
`ENNReal.ofReal maxwellianA` Step-5 normalization, so they manufacture neither
`0 <= A` nor the actual Maxwellian bound.

The theorems do not choose `L` or `tauMax`, prove `tauMax < 1`, construct a
later actual width or its comparison with `tauMax`, construct a context, prove
`tau = t_fin / L`, handle `t = 0`, or build one context family and threshold
uniform in time.  At that scalar checkpoint, no selected-time Main endpoint
yet consumed the bounded-width allocation.  The scalar theorems themselves
still construct neither the analytic premises nor Theorem 1.

The reviewed common source
`Boltzmann/Estimates/PageSixtyTwoCommonRateThreshold.lean` has SHA-256
`e5830220a4bb4f8a3b16dbacc2d40951adc70bb997b03f518975009da6bf74ee`,
152 lines, and 7398 bytes.  The reviewed canonical source
`Boltzmann/Estimates/PageSixtyTwoPaperRateThreshold.lean` has SHA-256
`f1a1d82bd53740600d2815a4cee45bd51c09f6e5feed0a4094ea094f489f491e`,
150 lines, and 6456 bytes.

## The bounded-width allocation now reaches the selected-time Main error

Two derived upper-width endpoints now compose the bounded-width scalar
allocation with the exact remainder-taking selected-time Main bridge.  This
is not a paper-native `tauMax` statement.  Definition 1.6(1) and equation
(1.30) instead choose `L` from the fixed paper data and define the exact width
`tau = t_fin / L`.  The derived uniformity comes from the exact page-34
equation-(3.19) iteration, including its factor `2`, rather than from the
factor-free page-62 shorthand.  Printed page 62 supplies the five-term
assembly, Proposition 6.1 and equations (6.1)--(6.2) supply the exact
remainder boundary, and equation (1.34) supplies the canonical paper rate.

`exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1`
fixes `d`, `L`, `tauMax`, `beta`, `maxwellianA`, `Cstar 14`, four rates, and
seven strict rate gaps before choosing `epsilon_0`.  The context, its layer
count, the exact real-cast comparison of its actual width with `tauMax`, its
fixed-parameter equalities, and its epsilon comparison follow the threshold.
All analytic and representation premises follow the context, including
`MainEstimates`, the generated-flow match, `1 <= s`, measurability, the exact
final-layer `Proposition61L1RemainderBoundAt`, mass, and the actual Maxwellian
bound.  Its conclusion is the generated evolution at the selected final time
with the unchanged `epsilon^(paperTheta d)` power.

`exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_boundedWidth_paperRates_of_remainderL1`
has the same threshold-before-context order, but the canonical scalar theorem
sets all four rates to `7 * paperThetaZero d / 10`, equivalently the
page-62 intermediate rate `(theta + theta_L) / 2` after equation (1.34), and
removes the seven gap premises.  Unlike the auxiliary scalar allocation,
which permits `s = 0`, both Main endpoints retain the paper range `1 <= s`.

The remainder boundary is an explicit later premise and is not constructed.
No bounded-width lattice-cover wrapper is added; only the pre-existing
fixed-width cover interfaces remain, with byte-for-byte identical signatures.
The exact `ENNReal.ofReal maxwellianA` normalization remains visible, so a
paper caller still owes `0 <= A` and the actual Maxwellian estimate.  At that
selected-time checkpoint, these theorems chose neither `L`, `tauMax`, nor an
actual width, proved neither `tauMax < 1` nor the later width comparison, and
constructed no context, analytic input, flow, boundary, or Maxwellian bound.
They did not prove `tau = t_fin / L`, treat `t = 0`, provide an arbitrary-time
context family, or establish Theorem 1's allowed threshold dependencies.

The reviewed generic-rate source
`Boltzmann/Main/FinalLayerRateThresholdBridge.lean` has SHA-256
`65fb4f2342921d8df92d5d90d3987da84a5936656b2147caec6133b4b2d7b323`,
311 lines, and 16666 bytes.  The reviewed canonical-rate source
`Boltzmann/Main/FinalLayerPaperRateThresholdBridge.lean` has SHA-256
`a885e6532283ac82b1c5d80273c0978fd565727c2377404a682a26b3f9164899`,
274 lines, and 14571 bytes.

## A supplied context family now gives one positive-time threshold

`PositiveTimeContextFamily` packages one compatible context for every
nonnegative-real time `t` in `(0, T]`.  All contexts have the same `L`,
epsilon, beta, `Cstar 14`, and full Boltzmann solution `f`; their exact width
is `t / L`.  The dependent Proposition-3.25 initial law has the same density
`f0`, matches the context data, and is realized by the same supplied original
hard-sphere flow.  Thus the generated evolution, epsilon, initial density,
and complete solution are fixed across the family rather than silently
reselected at each time.

`PositiveTimeAnalyticInputs` packages `MainEstimates` and the exact later
page-62 premises at every family member.  Its error, truncated-correlation,
and cumulant measurability fields are required only for the paper range
`1 <= s <= |log epsilon|`.  The final-layer Proposition-6.1 remainder bound,
solution measurability and finiteness, mass identity, and actual Maxwellian
bound remain explicit fields.

`exists_pos_concreteMainStatementModel_correlationError_positiveTime_le_paperTheta_of_contextFamily`
fixes `d`, `L`, positive `T`, beta, `maxwellianA`, and `Cstar 14` before one
positive `epsilon0`.  Its condition `(T : Real) < (L : Real)` is a derived
sufficient condition making the internal positive width `T / L` strictly
less than one; it is not printed as a paper hypothesis and does not choose
`L`.  The common `gradientBound`, `f0`, full solution, and original flow all
follow `epsilon0` but precede the later epsilon.  The epsilon-dependent family
and analytic inputs follow epsilon, and `s` and `t` follow all of them.  Hence
the threshold depends on none of those later objects.

For each supplied `t`, the proof derives `t / L <= T / L`, invokes the
bounded-width canonical paper-rate remainder endpoint, and uses the exact
equation-(1.30) representation bridge to replace the selected layer time by
the real cast of `t`.  The conclusion is the exact generated correlation
error with the same epsilon, `f0`, original flow, and full solution, bounded
by `epsilon^(paperTheta d)`.

At that checkpoint this was the first conditional positive-time family
capstone, but not Theorem 1.  Theorem 1 on printed page 6 requires equations
(1.16)--(1.18) for every real `t` in `[0, T]`; the positive-time capstone
covered only NNReal times in `(0, T]` and excluded zero.  Definition 1.6 on
printed page 13 supplies the source identity `tau = t / L`; page-34 equation
(3.19) supplies the bounded-width Step-2 uniformity; printed page 62,
Proposition 6.1, and equation (1.34) supply the remainder assembly and exact
paper exponent.

No family, context, `MainEstimates`, analytic premise, all-dimensional
remainder estimate, Maxwellian estimate, sign proof `0 <= maxwellianA`, `B0`,
gradient premise, or solution premise is constructed.  The conclusion is for
the one generated original evolution in the package, not arbitrary external
evolutions.  The theorem neither selects `L` or `Cstar 14` nor proves their
allowed dependencies.  At that positive-time checkpoint it supplied no
`t = 0` endpoint and did not complete or freeze Theorem 1.

The reviewed source `Boltzmann/Main/PositiveTimeContextFamily.lean` has
SHA-256
`d04f638d7cffc22710160d10271d0eea8050908f8aaa75f3128949e962363a95`,
228 lines, and 10831 bytes.

## An explicit zero boundary now closes the supplied family on `[0,T]`

`ZeroTimeCorrelationBound` names the exact missing equation-(1.18) estimate
at time zero for the generated original grand-canonical evolution and every
admissible positive particle number.  Its source map is Definition 1.3 and
equations (1.7)--(1.8), the rescaled correlation in equation (1.11), the
error in equation (1.18), and the missing initial cumulant analysis of
Proposition 5.18, especially equations (5.70)--(5.82).  The declaration is a
premise and proves none of that analysis.

`concreteMainStatementModel_correlationError_zero_le_paperTheta_of_boundary`
uses `PaperBoltzmannSolution.initial_eq` to rewrite the same supplied full
solution at zero to `f0`, then converts the ENNReal boundary to the concrete
real Main error.  At that checkpoint it did not transport the available
sectorwise almost-everywhere initial identity through the correlation tail
and infinite series; the representation bridge and the `B0`-dependent
cumulant estimate were both still open.

`exists_pos_concreteMainStatementModel_correlationError_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary`
reuses the one positive-time threshold.  The exact order is `epsilon0`, the
common gradient predicate, `f0`, full solution, original flow and paper
solution, then epsilon, the zero boundary, positive-time family, analytic
inputs, `s`, and real `t in [0,T]`.  It applies the zero bridge when `t=0` and
the positive-time capstone after the exact `Real.toNNReal` representation
when `0<t<=T`.  Both branches retain the same epsilon, `f0`, full solution,
and generated evolution.

This conditional endpoint assumes `0 < T` and does not treat `T = 0`.  It
constructs no zero boundary, paper solution, family, context, analytic input,
remainder estimate, Maxwellian estimate, parameter choice, or allowed
dependency for `L` or `Cstar 14`.  It does not prove a statement for an
arbitrary `MainStatementModel` external input.  Thus the real interval is now
packaged conditionally, but T-1 remains unfrozen.

At that checkpoint the reviewed zero-time source
`Boltzmann/Main/ZeroTimeCorrelationBoundary.lean` has SHA-256
`041d5f27a8c0328544ef7b6dfa227b1ccc9724a20f4f1d47a7e31af6e6ca80dc`,
74 lines, and 3396 bytes.  The reviewed closed-time source
`Boltzmann/Main/ClosedTimeContextFamily.lean` has SHA-256
`b689455db99747b23ed4f4b9127a9df003f882c73d7ff8f48e30cf9bccf1cf5b`,
88 lines, and 4169 bytes.

## Safe representation bridges around Proposition 5.18

Four proved declarations now isolate source-stable parts of the initial-law
calculation without asserting Proposition 5.18.  The two
`partitionSectorTerm_eq_*_nonoverlapSet` theorems identify the ambient
nonoverlap-indicator implementation with the equation-(1.8) integral over
the hard-sphere domain; the second also pulls out the Boltzmann--Grad
activity when epsilon is positive.  The theorem
`inv_mul_tsum_partitionSectorTerm_eq_one` proves the exact partition-function
normalization used after the change of variables in equation (5.82).
Finally, `initialLinkFarFactor_le_of_printed_relation` proves, under
`0 <= epsilon <= 1`, that every scalar value admitted by the two printed
branches of equation (5.72) is at least the far-link factor.  It deliberately
does not choose a value on the equality boundary.

These results are representation, normalization, and scalar lower-bound
bridges only.  At that checkpoint the locked text left seven independent
obstacles to an exact Proposition-5.18 proof: the overlapping contact inequalities; the
`x` versus `z` position notation; the undeclared external-coordinate
dependence in (5.79); the reversed exponent inequality and hidden
Definition-1.6/`A0`/smallness use after (5.81); failure of the (5.82) tail
bound when `H1` is empty; the singleton conflict with forests having no
isolated vertices; and ambiguity between ordered, unordered, and diagonal
link carriers.  None was silently repaired there.  The precise audit is recorded in
`STATEMENT_FREEZE.md`.

At that safe-representation checkpoint no forest expansion, initial cumulant
estimate, correlation-series transport, or zero-time rate had been proved.  The explicit
`ZeroTimeCorrelationBound` remains an open analytic premise, and T-1 remains
unfrozen.

The reviewed source
`Boltzmann/Statistical/GrandCanonicalNonoverlapRepresentation.lean` has
SHA-256
`9873bc745c7ee95b3548575cdcfbc4e5352c2af5c187ba652fcf222427696934`,
79 lines, and 3318 bytes.  The reviewed source
`Boltzmann/Molecule/InitialLinkFactorBounds.lean` has SHA-256
`43dd17e7a2cb3762681e9f8e6b6b07fb2c014f268daf9454d7b7b2a503aabaaa`,
34 lines, and 1363 bytes.

## Contact equality is now bridged almost everywhere

For every positive epsilon and every fixed pair of labels,
`configurationContactSet_volume_zero` proves that exact position contact has
zero labeled configuration volume.  Its source map is Definition 1.1 and
equation (1.1).  From the finite-coordinate split,
`nonoverlapSet_ae_eq_strict` identifies the paper's closed, non-strict
nonoverlap domain with its strict version almost everywhere, and
`nonoverlapIndicator_ae_eq_strict` gives the corresponding characteristic-
function bridge.  These are AE, hence integral-level, equivalences; the
closed pointwise paper definition is unchanged.

For equations (5.72)--(5.73), referring to equation (3.9),
`initialLinkFactor_boundaryConvention_ae_eq` proves that the complete finite
initial-link product has the same value almost everywhere for any two
per-link boundary choices.  This closes the measure-zero seam identified in
the first item of the previous seven-obstacle audit.  It does not make the
printed pointwise identity around (5.76) true at contact: the source relation
remains multivalued there, and a pointwise forest or inclusion--exclusion
expansion must still state a representative or boundary convention.

At that contact-boundary checkpoint, the position interpretation did not
resolve the paper's `x` versus `z` notation, so obstacle 2 remained.
Obstacles 3--7 also remained unchanged there: external-coordinate dependence in (5.79), the exponent
and hidden-smallness problem after (5.81), the empty-`H1` tail failure, the
singleton/no-isolated-forest conflict, and the link-carrier ambiguity.  At
that contact-boundary checkpoint no forest or cumulant estimate,
Proposition 5.18, zero-time rate, or transport through the infinite
correlation series had been proved.

Although the zero-measure lemma itself also covers formal dimension zero,
the paper works in `d >= 2`; no physical or paper-facing dimension-zero
geometry is inferred.  `ZeroTimeCorrelationBound` remains an explicit
premise, and T-1 remains unfrozen.

The reviewed source `Boltzmann/Statistical/ContactBoundary.lean` has SHA-256
`e4837e11c04cdf28b40c53acfdbd757aed1d76f7c7d6e91bd5884237775a45f6`,
286 lines, and 11042 bytes.  The reviewed source
`Boltzmann/Molecule/InitialLinkBoundaryConvention.lean` has SHA-256
`bed13fc2aa9a00fb94afa7bc18611c07961966933a1c8af9ce0ae31477dc6c34`,
97 lines, and 4276 bytes.

## The generated zero-time correlation now has its literal initial series

`rescaledCorrelation_originalGrandCanonicalEvolution_zero_ae_eq_initialSeries`
closes the representation seam left open above.  For the generated original
hard-sphere evolution, it transports the sectorwise almost-everywhere initial
identity through every head--tail integral and the complete factorial series.
The conclusion is almost-everywhere equality with the unsimplified
equation-(1.11) expression built from the exact equation-(1.7) initial sector
density, `inverseFactorial`, `correlationRescaling`, and
`appendConfiguration`.

`correlationErrorL1_originalGrandCanonicalEvolution_zero_eq_initialSeries`
then rewrites the equation-(1.18) zero-time error as the exact ENNReal
integral of `absoluteDifference` against that same literal series and an
arbitrary comparison density.  This second statement is equality of extended
nonnegative reals, so it may state `infinity = infinity` and preserves the
existing `absoluteDifference` convention at infinite values.

The source map is Definition 1.3 and equations (1.7)--(1.8), equation (1.11),
and equation (1.18).  No simplification of the initial series, finite-value or
summability assertion, upper bound, decay rate, `B0` estimate, cumulant or
forest result, Proposition 5.18, or `ZeroTimeCorrelationBound` is obtained.
The result concerns only the displayed generated evolution, not arbitrary
external evolutions.  At that checkpoint the contact relation remained
pointwise multivalued and the other recorded Proposition-5.18 obstacles were
unchanged.  T-1 remains
unfrozen.

The reviewed source
`Boltzmann/Statistical/ZeroTimeCorrelationRepresentation.lean` has SHA-256
`fb551c5c27496ee1793d352bf7e26a063fc0b26be031eb62f14e0428cffb6abc`,
166 lines, and 7392 bytes.  The module documentation of
`Boltzmann/Main/ZeroTimeCorrelationBoundary.lean` now records this proved
representation seam while leaving its declarations and proofs unchanged; its
current SHA-256 is
`69c291ee468d3aac9c80e86dc622faab8bf9700a981e0b5c9b9e773ebb38dd45`,
with 76 lines and 3478 bytes.  Its preceding `041d5f27...` hash remains the
historical zero-boundary checkpoint above.

## Initial links now have a conditional simple-edge carrier

`DistinctEdge` is the subtype of unordered `Sym2` pairs excluding diagonals,
and `distinctEdgeEquivCompleteGraphEdgeSet` identifies it with the edge
subtype of the complete simple graph.  For an `InitialLinkData`, `simpleGraph`
applies `SimpleGraph.fromEdgeSet` to the extensional `linkPairFinset`; this
operation deletes diagonal pairs.  The exact theorem
`simpleGraph_edgeSet_eq_linkPairFinset_iff` says that the extraction is
lossless precisely when every presented link pair is non-diagonal.  It does
not prove that condition.

Existing `InitialLinkData.WellFormed` injectivity gives
`WellFormed.linkEquivLinkPairFinset`, an equivalence between raw link
identities and the finite subtype of pairs they actually present.
`initialLinkFactor_eq_prod_linkPairFinsetSubtype` uses that equivalence to
reindex the selected equation-(3.9)/(5.72) factor over the pair-image subtype.
The boundary convention remains attached to the unique link identity
recovered by the inverse equivalence; it is not collapsed to an endpoint-only
choice.

The source map is Definition 3.1(3), equation (3.9), equation (5.72), and the
edge carrier printed in equation (5.77).  This is a conditional Lean
refinement of obstacle 7 only.  It does not decide whether the paper's
`(p,p')` is ordered or unordered, identify this graph with the Penrose `E`,
or prove diagonal-freeness, a forest or acyclicity property, no isolated
vertices, or the singleton case.  The other six recorded obstacles are
unchanged, and Proposition 5.18 and `ZeroTimeCorrelationBound` remain open.

The reviewed source
`Boltzmann/Molecule/InitialLinkSimpleEdgeCarrier.lean` has SHA-256
`ae05075cef20b42ae970401805fcb6e63d9ad5c4df9c1d174909df03c5375a75`,
141 lines, and 6104 bytes.

## The equation-(5.80) packing core is exact on its stated support

`retainedTailNeighborSet` gives a generic finite-type realization of the set
`K` on printed page 55: for retained labels `P` and tail labels `Q`, it keeps
exactly those `q : Q` lying at distance at most `epsilon` from some retained
label.  Its intended paper specialization takes `P` to the subtype selected
by `H1` and `Q` to the tail interval `[s+1:s+n]`.  At that packing-only
checkpoint, the explicit finite equivalences identifying those page-level
carriers had not yet been frozen.

`fintype_card_le_three_pow_of_separated_and_near` proves the geometric
`3^d` multiplicity bound for `0 < d` and `0 < epsilon`.  Pairwise
`epsilon`-separation makes the open balls of radius `epsilon / 2` disjoint;
if all their centers lie within `epsilon` of one fixed center, those balls lie
inside the open ball of radius `3 * epsilon / 2`.  Exact Euclidean volume
scaling gives the ratio `3^d`.  Finite double counting then yields
`|P| <= 3^d |K|`, and
`three_mul_initialLinkUpsilon_mul_retained_card_le_neighborSet_card` uses
`3 * initialLinkUpsilon d = (3^d)^{-1}` to obtain the paper scalar lower bound
`3 * upsilon * |P| <= |K|`.

The separation and coverage hypotheses remain explicit.  In the source
route, separation is available only on the nonzero support of the external
retained-particle nonoverlap factor surrounding (5.79), while coverage comes
from the nonzero left product in (5.80).  At that packing-only checkpoint no
theorem transported those indicator conditions into the two hypotheses or
proved the printed pointwise inequality (5.80).  The forest and cumulant
expansion, estimates (5.81)--(5.82), Proposition 5.18, and the zero-time rate
also remained open.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580Packing.lean` has SHA-256
`e1cd6e72341b341bc16dd18da29a0b9d7986fb650163c66c1cceb5941265563e`,
254 lines, and 10844 bytes.

## A corrected initial close-union bound now follows conditionally from B0

`aeSpatialDensityBound_of_bolNormBounded` turns a finite `Bol_beta` bound into
an almost-everywhere spatial-density bound with constant
`ofReal B0 * gaussianMass beta d`, conditional on `LatticeBallsCover d`.
The concrete-Main variant consumes the first, `Bol_(2*beta)`, conjunct of the
equation-(1.17) initial-data package.  Its abstract gradient conjunct remains
present in the premise but is not used by this local estimate.

`lintegral_initialCloseUnion_le_of_bolNormBounded` applies that density bound
to a finite union of closed epsilon-neighborhoods.  The exact result is
`card(H)` times the `B0`--Gaussian constant, the Euclidean unit-ball volume,
and `epsilon^d`.  This is the corrected local-mass quantity suggested near
(5.81), not the printed comparison
`|H1| * epsilon^(d-1) <= epsilon^(d-1/2)`.

`exists_pos_initialCloseUnion_lintegral_le_rpow_of_mainInitialData` fixes
`d`, `beta`, `B0`, and a logarithmic cardinality power before choosing one
positive `epsilon0`.  The gradient predicate, lattice cover, initial density,
finite anchor set, actual epsilon, and the comparison
`card(H) <= |log epsilon|^cardLogPower` all occur after that threshold.  A
fixed polylogarithm is then absorbed into the corrected `epsilon^d` estimate,
giving `epsilon^(d-1/2)`.

The cover remains a genuine conditional boundary: the existing theorem
`latticeBallsCover_iff_dimension_le_four` proves it exactly when `d <= 4`, so
this route does not supply the paper's all-dimensional `d >= 2` conclusion.
At that B0-only checkpoint, the bridge from Definition 1.6's `A0` cap to the
fixed polylogarithmic cardinality premise was still missing.  Moreover, the
current zero-time and closed-time capstones do not carry
`initialDataAssumptions`, so this estimate is not yet connected to
`ZeroTimeCorrelationBound`.  No forest, cumulant, rate, Proposition 5.18, or
full equation-(5.81) conclusion is proved.

The reviewed source
`Boltzmann/Main/Proposition518InitialCloseUnion.lean` has SHA-256
`55c40a637f5610b5e676030b1c3b32258b6bef1e41b7902782ecf6cd971121c0`,
242 lines, and 10957 bytes.

## Restricted equation-(5.80) support now feeds the packing theorem

`retainedPairwiseNonoverlapIndicator` and
`retainedTailCoverageIndicator` are candidate ENNReal-valued `0`/`1`
boundaries for the two factors actually used by the page-55 packing step.
They preserve equation (5.73)'s non-strict conventions: retained separation
uses `epsilon <= distance`, while tail coverage uses `distance <= epsilon`.
The two corresponding `ne_zero_iff` theorems identify their nonzero supports
exactly with pairwise retained separation and coverage of every retained
label.

`three_mul_initialLinkUpsilon_mul_retained_card_le_neighborSet_card_of_support`
passes those two nonzero-support facts to the frozen packing theorem.  It is
applicable only on the nonzero support of the external
`1_{H1 not~ H1}` factor retained in (5.79) together with the nonzero coverage
product.  The selected molecule `initialLinkFactor` is intentionally absent:
for positive epsilon its far branch is positive, so nonvanishing of that
factor cannot imply coverage.

This was a restricted representation bridge.  At that support-only
checkpoint, the generic finite types `P` and `Q` had not yet been connected
by explicit equivalences to the paper's `H1` subtype and tail interval
`[s+1:s+n]`.  No theorem there reindexed the sum over `K`, identified the
candidate boundaries with a tracked equation-(5.79) object, or assembled the
complete pointwise zero/nonzero cases.  The later paper-carrier checkpoint
below closes only the finite-carrier and selected-`K` cardinality seam.  The
bare pointwise inequality (5.80), forest and cumulant analysis, the complete
(5.81)--(5.82) route, Proposition 5.18, and the zero-time rate remained open
at that support-only checkpoint.  Later checkpoints close the candidate
pointwise finite sum and the independent scalar tail only.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580SupportBridge.lean` has SHA-256
`1b292378acdc481f13dc47af0e17f7c7fd0c962437a8ba583eb796cc5cc5963a`,
108 lines, and 4830 bytes.

## The fixed A0 polylogarithmic exponent is now exact

`proposition518_A_zero_cast_le_absLog_rpow_fixedScales` iterates the two
natural-power recurrences in Definition 1.6(3), equation (1.32), from layer
`L` to layer zero.  For fixed natural `d` and `L`, the exact exponent is the
natural number `((10 * d)^2)^L`.  It is cast to a real only as the outer
`Real.rpow` exponent of `|log epsilon|`; the particle cap itself remains
natural-valued.

The terminal step uses only the floor lower direction
`A_terminal_cast_le_log`, namely `(A L : Real) <= |log epsilon|`.  It neither
replaces the exact floor semantics of `A_terminal_spec` nor asserts the
printed real equality for the natural cap.  Both public statements quantify
fixed `d` and `L` before the later compatible parameter block, so the exponent
is independent of that block's epsilon.

`proposition518_finset_card_cast_le_absLog_rpow_of_le_A_zero_fixedScales`
passes an already supplied natural inequality `H.card <= A 0` through this
bridge.  It does not prove that cardinality premise.  The module also does
not choose `d` or `L`, construct the Definition-1.6 hierarchy or compatible
parameters, prove a forest or cumulant estimate, Proposition 5.18, or the
printed inequality after (5.81).  At that A0-only checkpoint this supplied
the fixed exponent needed by the conditional B0 close-union theorem, but no
public one-stop theorem yet composed the two checkpoints.

The reviewed source
`Boltzmann/Estimates/Proposition518InitialCapLog.lean` has SHA-256
`3262a5142dbc45524bf00124937765f2331214b10b67f280cfc8584dd83aeb68`,
100 lines, and 4263 bytes.

## The literal page carriers and selected K cardinality are now bridged

`Equation580RetainedLabel H1` is the literal natural-number subtype selected
by the paper set `H1 subset [s]`, while `Equation580TailLabel s n` is the
literal one-based interval `Finset.Icc (s + 1) (s + n)`.
`equation580TailLabelEquivFin` gives an exact equivalence from that interval
to the canonical `Fin n` tail coordinates, including `n = 0`.  Private
coordinate lemmas verify both blocks against `appendConfiguration`; the
retained carrier is not silently replaced by `Fin`.

`equation580PaperNeighborSet` is the specific set selected in the prose
immediately before (5.80), not a generic summation variable.  The map theorem
reindexes it through the tail equivalence, the cardinality theorem preserves
its exact size, and
`three_mul_initialLinkUpsilon_mul_H1_card_le_equation580PaperNeighborSet_card_of_support`
specializes the existing support-aware packing theorem to these literal page
carriers.  This closes the finite-carrier and selected-`K` cardinality bridge
for the page-55 argument.

At that paper-carrier checkpoint, no theorem there yet proved that the
selected `K` contributes product one, embedded that term into the full
powerset sum on the right of (5.80), or assembled the external-nonoverlap zero
and nonzero branches into a pointwise inequality.  The subsequent candidate
pointwise checkpoint below closes exactly those representation-independent
finite-sum steps.  The paper-carrier source itself still identifies no
tracked equation-(5.79) integrand or `K`-sum object.  Its use of spatial
positions remains the same conservative candidate interpretation and does
not decide the paper's `z` versus position notation.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580PaperCarrier.lean` has SHA-256
`dd16cee7b1d174ed3a8a42a68a409332827dc396e289ba2a685ee1d294a991c1`,
222 lines, and 9929 bytes.

## The fixed-scale A0-to-B0 close-union endpoint is now composed

`exists_pos_initialCloseUnion_lintegral_le_rpow_of_A_zero_fixedScales`
composes the exact Definition-1.6 equation-(1.32) natural hierarchy with the
corrected B0 close-union threshold.  Fixed `d`, `L`, `beta`, and `B0`, followed
by `2 <= d`, positive beta, and nonnegative `B0`, all precede one positive
`epsilon0`.  A later compatible parameter block supplies the same epsilon
used by the threshold comparison, its natural `A 0` cap, the closed
neighborhoods, and the final `epsilon^(d-1/2)` power.  The finite set and the
natural premise `H.card <= parameters.A 0`, followed by the gradient
predicate, cover, initial density, complete initial-data premise, and anchor
map, all remain after the threshold.

This is now a public one-stop scalar and representation endpoint, but it is
still conditional.  It does not construct the parameter hierarchy, prove
the natural cardinality premise, construct the concrete initial-data
package, or supply `LatticeBallsCover d`.  The present lattice cover is
equivalent to `d <= 4`, so dimensions `d >= 5` remain blocked.  The gradient
conjunct is retained inside `initialDataAssumptions` but is not consumed by
the local-density estimate.  The zero-time and closed-time capstones still
do not carry that initial-data package, so this theorem is not connected to
`ZeroTimeCorrelationBound`.

The endpoint proves the corrected `C * card(H) * epsilon^d` absorption route,
not the wrong-direction comparison printed after (5.81).  It chooses no
paper parameters, proves no forest or cumulant estimate, and supplies neither
Proposition 5.18 nor a zero-time correlation rate.  At that checkpoint the
bound had not yet been specialized to the retained positions or inserted into
the integrated equation-(5.80) candidate.  The later corrected-candidate
checkpoint below now closes exactly that conditional composition seam.

The reviewed source
`Boltzmann/Main/Proposition518InitialCloseUnionFixedScales.lean` has SHA-256
`26e843358c17bc27fc6ebc30ee652678ad0623349ad33e81af045c11246c8fc1`,
82 lines, and 3796 bytes.

## The candidate powerset RHS and external-factor pointwise boundary are exact

`equation580PaperCandidateSubsetSum` is an honestly named ENNReal candidate
for the right side of (5.80).  It sums over the powerset of the literal tail
carrier and filters by the printed real cutoff
`3 * initialLinkUpsilon d * |H1| <= |K|`.  Every summand is the finite product
of candidate `1_{p' ~ H1}` factors with the exact non-strict
`distance <= epsilon` boundary.  The theorem
`equation580PaperCandidateSubsetSum_eq` exposes this powerset, filter,
cardinality cast, and product explicitly, so the private generic mechanics do
not become a second public representation.

`equation580PaperNeighborSet_candidateProduct_eq_one` proves that the
specific neighbor set selected in the prose before (5.80) contributes product
one.  The pointwise theorem then uses the support-aware packing bound to place
that selected term in the admissible sum.  It keeps
`retainedPairwiseNonoverlapIndicator` on both sides: if the external candidate
is zero both sides vanish, while on its nonzero support the theorem assumes
`0 < d` and `0 < epsilon` and applies the packing route.  Thus it is not the
bare unconditional inequality printed as (5.80).

This is still a candidate boundary intended for a later connection to the
page-55 argument.  No tracked equation-(5.79) expression or RHS sum is
identified.  The cross nonoverlap factor, Penrose factor, signs, integration
domain, density tensor, and integration step are not transported.  At that
Pointwise checkpoint the sum had not yet been reindexed by `|K| = m`; the
CardinalityRegroup checkpoint below closes precisely that finite
representation step and an abstract binomial majorization, but none of the
missing analytic transport.  The spatial-position interpretation does not
resolve the paper's `z` notation ambiguity.  The complete
equations-(5.81)--(5.82) route, forest and cumulant estimates, Proposition
5.18, and the zero-time rate remain open.  The later factorial-tail checkpoint
below closes only the independent scalar-series audit.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580Pointwise.lean` has SHA-256
`86df7a4a05e8c65a76c75ae80defbadd8540b5c99911ab339142d8ed389f56d5`,
281 lines, and 12643 bytes.

## The candidate equation-(5.80) sum now has exact cardinality slices

`equation580PaperCandidateSubsetSum_eq_cardinalitySlices` partitions the
literal page-55 candidate powerset sum exactly by `m = |K|`.  Its outer
carrier is the filtered range `m < n + 1`; each inner carrier is
`powersetCard m` of the same tail-label universe.  The real cutoff
`3 * initialLinkUpsilon d * |H1| <= m` and every non-strict interaction
product are unchanged.

`equation580PaperCandidateSubsetSum_le_cardinalityMajorant` is the matching
abstract consumer.  A later caller supplies `B : ℕ → ℝ≥0∞` and proves
that every admissible product for `K` is at most `B |K|`; the theorem then
bounds the candidate by the filtered sum of
`n.choose m * B m`.  It does not construct `B` or provide the analytic
estimate needed to instantiate that premise.

At that checkpoint this was finite combinatorics only.  It did not identify a
tracked equation-(5.79) expression, exchange sums and integrals, prove
measurability or a local-mass bound, or connect the cardinality slices to the
independent factorial tail.  The later IntegratedCardinality checkpoint now
defines only the weighted candidate integral and its fixed-`K` slices and
moves these finite sums through the `lintegral`; it still does not identify
the full (5.79) integrand or construct an integrated majorant or local-mass
bound.  At the regrouping checkpoint this module also supplied neither the
activity split nor the fixed-cardinality, binomially weighted consequence of the
already frozen partition normalization.  Later checkpoints below prove those
two scalar identities independently.  A still later checkpoint composes them
only for the explicit fixed-`m` sector series, without constructing the
majorant `B` or identifying that series with the equation-(5.80) slices.  The
paper's spatial-position ambiguity remains unresolved, and no forest,
cumulant, Proposition-5.18, or zero-time estimate follows.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580CardinalityRegroup.lean` has
SHA-256
`b4524f273b1d29c67ea32e03175a36a110e855af0aed4335431cba43b2c93bb3`,
198 lines, and 8303 bytes.

## The scalar factorial tail occurring in equation (5.82) is now exact

`equation582FactorialTail` keeps the printed page-56 summation domain
literally: its natural index `m` carries the real inequality
`3 * initialLinkUpsilon d * k <= m`.  For nonnegative epsilon,
`equation582FactorialTail_eq_natCeilShifted` proves the explicit equivalence
with the sequence shifted by the natural ceiling and rewrites the real
half-power as a natural power of `sqrt epsilon`.

The empty case is now audited inside Lean.  The tail at `k = 0` is exactly
`exp (sqrt epsilon)`, so for positive epsilon it is strictly greater than the
printed target `epsilon^0 = 1`.  A separate theorem splits it into the exact
`m = 0` contribution `1` plus the positive-index remainder; when
`sqrt epsilon <= 1/2`, the complete tail is at most
`1 + 2 * sqrt epsilon`.  This remainder remains visible and is not absorbed
into the forest majorant.

For `k >= 1`, the corrected scalar estimate is uniform: after fixing `d`,
one positive `epsilon0` works for every later positive epsilon below the
threshold and every later natural `k >= 1`, with the exact conclusion
`tail <= epsilon^(initialLinkUpsilon d * k)`.  No cardinality cap is needed.
The theorem does not select the paper dimension or combine its threshold with
any other epsilon-smallness condition.

This checkpoint is not a proof of printed equation (5.82).  It does not fix
the wrong comparison after (5.81), construct `H1`, identify its cardinality
with the factorial-tail index, supply a candidate-product majorant `B`, or
connect the equation-(5.80) cardinality slices to the tail.  It does not
transport integrals, tensor densities, Fubini, signs, Penrose factors, `L2`,
or forests.  At that checkpoint this factorial-tail module supplied no
fixed-cardinality ENNReal sector cancellation; the later theorem below derives
one from the already frozen `Z` normalization for an explicit sector series.
The still later fixed-cardinality activity theorem lands on the literal
ENNReal summand for each supplied `m`.  At that checkpoint the cutoff sum was
still absent; the subsequent ActivityTail theorem now sums the explicit
sector series over the literal subtype and identifies it with the complete
ENNReal tail.  At the original factorial-tail checkpoint the exact ENNReal
representation of the real tail was also open.  The later ENNReal checkpoint
below closes that scalar domain bridge and transports the corrected nonempty
bound.  The singleton/no-isolated-forest issue and
empty-remainder absorption remain open, as do the full equations
(5.81)--(5.82), Proposition 5.18, the zero-time rate, and the common-threshold
assembly.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation582FactorialTail.lean` has SHA-256
`5b226736a8fb78aba48ccfc734a6c3a4ad288b824d3b149e946dee1d98fc41c6`,
296 lines, and 13029 bytes.

## The fixed-cardinality scalar sector series now cancels Z exactly

`inverseFactorial_mul_choose` proves in `ℝ≥0∞` the exact identity
`inverseFactorial n * n.choose m = inverseFactorial m *
inverseFactorial (n-m)` whenever `m <= n`.  This is the coefficient rewrite
used after fixing a retained cardinality in the scalar series on printed page
56.

`fixedCard_partitionFunction_cancellation` then fixes `m`, writes the later
particle count as `m + N`, and applies that identity term by term to the
explicit series containing the Boltzmann--Grad activity and the nonoverlap
sector integral.  For positive epsilon and a
`OneParticleProbabilityDensity`, the remaining `N`-series is exactly the
already frozen equation-(1.8) partition-sector sum, so multiplication by the
inverse partition function leaves `inverseFactorial m`.

This is a low-level scalar representation checkpoint.  At that checkpoint it
did not connect the equation-(5.80) cardinality slices to this sector series,
formalize an equation-(5.79) integrand, exchange a sum and integral, prove
measurability or the local-mass bound (5.81), split an activity coming from
that expression, or assemble the cancellation with a factorial-tail summand.
The later activity-split module below proves the required scalar identity for
a supplied corrected factor, and the still later fixed-cardinality activity
module composes it with this cancellation for the explicit fixed-`m` sector
series.  It does not derive that factor.  At that later checkpoint the cutoff
sum was still absent; the subsequent ActivityTail module now sums the explicit
series and identifies it with the ENNReal tail, without connecting it to the
page expression.  The exact tail transport was also open at this checkpoint;
the later ENNReal module supplies that domain bridge without closing the
remaining analytic assembly gaps.  It constructs no `H1`, cutoff,
or `f_A(0) = f0` bridge and proves no forest, cumulant, Proposition 5.18, or
zero-time correlation rate.

The reviewed source
`Boltzmann/Statistical/GrandCanonicalFixedCardinality.lean` has SHA-256
`4423d89d34ba5244ba97faaa0ce75db8b32f06779f56f3ba073e11e3b48614d4`,
103 lines, and 4496 bytes.

## The literal factorial tail now has an exact ENNReal domain bridge

`equation582FactorialTailENNReal` keeps the literal natural-index subtype from
printed (5.82), including the real cutoff
`3 * initialLinkUpsilon d * k <= m`.  Its summand is exactly
`inverseFactorial m * ENNReal.ofReal (epsilon^(m/2))`; no natural-ceiling
replacement appears in the public definition.

For nonnegative epsilon, `equation582FactorialTailENNReal_eq_ofReal` proves
that this series equals
`ENNReal.ofReal (equation582FactorialTail d k epsilon)`.  The proof supplies
the summability and nonnegativity needed to move `ofReal` across the complete
tail, rather than asserting a representation convention.

`exists_pos_equation582FactorialTailENNReal_le_of_nonempty` preserves the
corrected real theorem's dependency order: `d` precedes one positive
`epsilon0`, while positive epsilon below that threshold and every natural
`k >= 1` follow it.  Its exact conclusion is the ENNReal tail bounded by
`ENNReal.ofReal (epsilon^(initialLinkUpsilon d * k))`.

This checkpoint is a scalar domain bridge only.  At that checkpoint it did
not connect the equation-(5.80) slices or an equation-(5.79) integrand or
combine the fixed-`m` partition cancellation with the tail summand.  The later
activity-split checkpoint closes the independent coefficient identity, and
the still later fixed-cardinality activity checkpoint combines it with the
partition cancellation for one supplied `m`.  At that checkpoint those
explicit sector series were not summed over this definition's cutoff; the
subsequent ActivityTail checkpoint now performs exactly that termwise outer
sum.  No result exchanges either infinite sum with an integral or proves a
new integral or measurability fact or (5.81), constructs `H1`, its cutoff, or
`f_A(0) = f0`, or absorbs the empty-carrier remainder.  Forest and cumulant
estimates, Proposition 5.18, the zero-time rate, and the common threshold
remain open.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation582FactorialTailENNReal.lean` has
SHA-256
`4a3559b40c0ebea59c2db8a4249c3227a8430e3a469cc5fa92c22cad16c6ba40`,
132 lines, and 5891 bytes.

## The Boltzmann--Grad activity coefficient now has its exact scalar split

`boltzmannGradActivity_pow_mul_correctedLocalFactor_pow` formalizes the first
scalar equality in printed (5.82).  Under `1 <= d`, `m <= n`, and positive
epsilon, it rewrites
`boltzmannGradActivity d epsilon ^ n *
ofReal(epsilon^(d-1/2)) ^ m` as
`boltzmannGradActivity d epsilon ^ (n-m) *
ofReal(epsilon^(m/2))`.  The endpoint includes `m=n`; the paper assumption
`2 <= d` implies the theorem's weaker dimension premise.

This identity assumes the corrected local factor rather than deriving it.  At
that checkpoint it did not instantiate the CardRegroup majorant `B`, identify
a (5.80) slice with an equation-(5.79) integrand, exchange a sum and integral,
prove measurability or (5.81), cancel `Z`, or compose its right side with the
fixed-cardinality cancellation.  The later checkpoint below now makes only
that last scalar composition for an explicit fixed-`m` sector series.  The
subsequent ActivityTail checkpoint sums those terms over the literal cutoff
without adding an analytic bridge.  It constructs no `H1`, cutoff, or
`f_A(0) = f0` bridge and supplies no empty-remainder absorption, forest,
cumulant, Proposition 5.18, zero-time rate, or common threshold.

The reviewed source
`Boltzmann/Statistical/GrandCanonicalActivitySplit.lean` has SHA-256
`e6a7780a3e0853254fe0c322e530bc2046f4c6e2777ea5f2562a8a007f616c97`,
115 lines, and 4698 bytes.

## The fixed-cardinality activity sector series now reaches one tail summand

`fixedCard_partitionFunction_activitySplit_cancellation` composes the exact
activity split with the fixed-cardinality partition-function cancellation.
For `1 <= d`, positive epsilon, a `OneParticleProbabilityDensity d`, and any
natural `m`, it writes the total particle number as `m + N`, retains the exact
nonoverlap-sector integral in the `N`-sum, and proves that multiplication by
the inverse partition function leaves exactly
`inverseFactorial m * ENNReal.ofReal (epsilon^(m/2))`.  The result includes
both `m = 0` and `N = 0`.  The paper assumption `2 <= d` is stronger than the
dimension premise consumed by the scalar proof.

This source maps to the equation-(1.8) partition normalization and the
corrected local factor supplied in the transition from (5.81) to the first
scalar equality of printed (5.82).  It does not prove (5.81), construct that
factor or the CardRegroup majorant `B`, connect the equation-(5.80) slices to
the explicit sector series, or identify an equation-(5.79) integrand.  It
performs no sum--integral exchange or measurability proof.  At that checkpoint
it did not sum its literal ENNReal right side over the factorial-tail cutoff;
the subsequent checkpoint below now performs exactly that outer termwise sum.
`H1`, its cutoff, the `f_A(0) = f0` bridge, empty-remainder absorption,
forests, cumulants, Proposition 5.18, the zero-time rate, and common-threshold
assembly remain open.

The reviewed source
`Boltzmann/Statistical/GrandCanonicalFixedCardinalityActivity.lean` has
SHA-256
`514fe2707ef8d8587bb42ddc69cc96c2cdd7967c1d3d24296ccbb1e7dccf119a`,
109 lines, and 4983 bytes.

## The expanded activity series now reaches the complete cutoff tail

`equation582FixedCardinalityActivityTail_eq_factorialTailENNReal` retains the
literal real cutoff `3 * initialLinkUpsilon d * k <= m` as the outer natural-
index subtype.  At every `m`, its left side keeps the inverse partition
function and the complete inner `N`-sum of the fixed-cardinality activity
series, including the binomial and factorial coefficients, supplied corrected
local factor, and integral over the exact nonoverlap set.  Under `1 <= d` and
positive epsilon, termwise application of the previous checkpoint proves the
outer sum is exactly `equation582FactorialTailENNReal d k epsilon`.

No `k >= 1`, epsilon-smallness, or summability premise is used.  Thus `k = 0`
and its complete empty-carrier remainder remain in the equality.  The proof
does not interchange the outer `m`-sum with the inner `N`-sum or an integral.
At that checkpoint this closed only the scalar cutoff representation.  It did
not even provide an abstract reindexing from an aggregate corrected-candidate
majorant into its left side.  The later candidate-series checkpoint below now
provides that algebraic implication from a supplied aggregate `hC`, without
importing or consuming the Main corrected-candidate theorem.  At that
checkpoint it still did not construct `hC` from equations (5.79)--(5.81),
construct `H1` or the cutoff certificate, or identify `k = |H1|`; the later
Main threshold below now supplies those data for the corrected nonempty
candidate, but still does not identify `f_A(0) = f0` or absorb the empty
remainder.  The corrected nonempty scalar estimate had not yet been
transported to this expanded series; the subsequent threshold checkpoint
below now performs exactly that transport for `k >= 1`.  The analytic route
from the full (5.79) integrand, the empty-carrier remainder, forest and
cumulant bounds, Proposition 5.18, zero-time rate, and the remaining paper
thresholds remains open; printed equation (5.82) is not closed as a whole.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation582FixedCardinalityActivityTail.lean`
has SHA-256
`ba18ea481ecbd79a0b65e1d59f2f1e4fe9d37dc9bd989b749de2255923fd0844`,
76 lines, and 3415 bytes.

## The nonempty expanded activity tail now has one uniform scalar threshold

`exists_pos_equation582FixedCardinalityActivityTail_le_of_nonempty` transports
the already frozen corrected nonempty ENNReal factorial-tail estimate through
the exact expanded activity-tail representation.  After fixing natural `d`
and `1 <= d`, it supplies one positive `epsilon0`.  Every later positive
epsilon below that threshold, every later natural `k >= 1`, and every still
later `OneParticleProbabilityDensity d` satisfy the exact bound

`expanded activity series <=
ENNReal.ofReal (epsilon^(initialLinkUpsilon d * k))`.

The expanded left side retains the literal real cutoff, inverse partition
function, complete inner `N`-series, factorial and binomial coefficients,
Boltzmann--Grad activity, supplied corrected local factor, and exact
nonoverlap-sector integral.  The threshold is uniform over the later `k` and
density.  The paper premise `2 <= d` supplies the weaker theorem premise, and
there is no extra factor of `d` in the exponent.

This is only the corrected nonempty scalar consequence occurring in the route
to printed (5.82).  It excludes `k = 0`, whose exact remainder and failure of
the literal printed bound remain frozen.  It does not construct the expanded
series from (5.79)--(5.81), prove a sum--integral interchange, measurability,
or the local-mass estimate, construct `B`, `H1`, its cutoff, or an
identification `k = |H1|` or `f_A(0) = f0`, or merge this threshold with any
other paper smallness threshold.  It proves no forest, cumulant, Proposition
5.18, zero-time rate, or common-threshold theorem and is not a proof of
printed equation (5.82) as a whole.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation582FixedCardinalityActivityTailThreshold.lean`
has SHA-256
`8f0ab365299d591841caff3f0d9c8a4058fcb304be9bcfd61cb1091a93a2f644`,
78 lines, and 3526 bytes.

## The equation-(5.80) candidate now has exact integrated cardinality slices

`equation580PaperCandidateSubsetIntegral` fixes one literal paper tail subset
`K` and integrates its complete product of non-strict close-to-`H1` factors
times `productDensity f0` over the full tail nonoverlap domain
`D_n^epsilon`.  `equation580PaperCandidateIntegral` integrates the complete
filtered equation-(5.80) candidate sum against the same tensor density and on
the same domain.  Both remain explicitly candidate objects rather than a
definition of the full equation-(5.79) integrand.

For measurable `f0`,
`equation580PaperCandidateIntegral_eq_cardinalitySlices` moves the two finite
sums through the `lintegral` and identifies the result exactly with the
filtered sum over `m` and `powersetCard m` of the fixed-`K` integrals.  The
real cutoff, one-based tail carrier, non-strict close convention, density, and
nonoverlap restriction are unchanged.  The representation retains `n = 0`
and, whenever the unchanged cutoff admits it, the `m = 0`, `K = empty` slice;
its empty product and restricted integral are not deleted or absorbed.

`equation580PaperCandidateIntegral_le_cardinalityMajorant` consumes a fresh
integrated majorant `B : Nat -> ENNReal`: every admissible fixed-`K` integral
of cardinality `m` must be bounded explicitly by `B m`.  The conclusion pays
exactly `n.choose m * B m` in each filtered cardinality slice.  The theorem
does not confuse this integrated premise with the earlier pointwise product
majorant and does not construct either one.

At that checkpoint the formalization did not identify the complete
equation-(5.79) integrand or transport its retained external factor, cumulant
or Penrose factor, signs, or retained density.  It also did not split selected
from complementary coordinates or derive a residual sector.  The later
fixed-`K` checkpoint below now proves the corresponding upper factorization
and canonical `D_(n - K.card)` residual sector for each supplied subset `K`.
At that later checkpoint the integrated majorant `B` still was not
instantiated.  The integrated fixed-`K` checkpoint below now performs exactly
that cardwise summation.  It still does not prove local mass or the corrected
third line of (5.81), or identify `f_A(0)` with `f0`.  No activity or partition
coefficient, infinite series, factorial tail, forest, cumulant, Proposition
5.18, or zero-time rate is assembled.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580IntegratedCardinality.lean` has
SHA-256
`a5b11cce793da61e873848a7e76f6c3cd55ba76aef289a55f443242c158a96aa`,
175 lines, and 8190 bytes.

## Each fixed-`K` candidate integral now has a residual-sector upper factorization

`equation580PaperCandidateSubsetIntegral_le_closeUnion_pow_mul_residual`
formalizes the fixed-`K` coordinate step from the candidate integral in
equation (5.80) on printed page 55 to the first-to-second-line estimate in
equation (5.81) on printed page 56.  For arbitrary `d`, `s`, `n`, real
`epsilon`, retained set `H1`, paper configuration `z`, measurable one-particle
density `f0`, and literal tail subset `K`, it bounds the exact fixed-`K`
candidate integral by

- the density mass of the closed `epsilon`-neighbor union around the retained
  coordinates, raised to `K.card`; times
- the exact product-density integral over the canonical residual nonoverlap
  sector `D_(n - K.card)^epsilon`.

The proof maps the literal one-based paper tail labels to `Fin n`.  Full tail
nonoverlap implies nonoverlap on the complementary coordinates; for the upper
bound, the selected-selected and selected-complement nonoverlap constraints
are dropped.  Product volume then separates the selected coordinates from the
complement and the latter is reindexed to the canonical residual sector.  No
dimension, epsilon-positivity, or cutoff premise is introduced.

The cases `n = 0` and `K = empty` are retained.  In particular, the
`H1 = empty` case is not excluded: the closed-neighbor union is empty and the
same theorem statement applies.  Empty products and zero-coordinate residual
sectors are not deleted or absorbed.  The theorem preserves the candidate's
closed `<=` contact convention and does not resolve the paper's contact-branch
or phase-`z` versus spatial-position ambiguity.

This checkpoint remains a conditional candidate bound.  It does not identify
the full equation-(5.79) integrand or carry its retained external factor,
cumulant or Penrose factor, signs, or retained density.  This module by itself
does not instantiate the integrated majorant `B` or construct a cardwise
wrapper; the later integrated fixed-`K` checkpoint below now does so by direct
composition.  Neither checkpoint proves a local-mass estimate, the printed
third line of (5.81), the `A0` or `B0` bounds, a `LatticeBallsCover`, or an
`f_A(0) = f0` bridge.  They perform no activity split, partition-function
cancellation, factorial-tail assembly, forest or cumulant estimate,
Proposition 5.18 proof, or zero-time rate.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580FixedKIntegral.lean` has SHA-256
`67a92041dd56e5bb745b16e2868693e02ae1d678a2b86f2ced3216a5fc1723e2`,
358 lines, and 15999 bytes.

## The integrated candidate now has the complete cardwise residual-sector majorant

`equation580PaperCandidateIntegral_le_closeUnionCardinalityMajorant`
combines the exact integrated cardinality regrouping with the fixed-`K`
coordinate factorization.  It formalizes, at candidate level, the transition
between the first two displayed lines of equation (5.81) on printed page 56,
starting from the integrated equation-(5.80) candidate on printed page 55.

For arbitrary `d`, `s`, `n`, retained subset `H1`, paper configuration `z`,
real `epsilon`, and measurable one-particle density `f0`, the conclusion keeps
the exact outer range `0 <= m <= n`, the unchanged real cutoff
`3 * initialLinkUpsilon d * |H1| <= m`, and the coefficient `n.choose m`.
Its `m`-summand is precisely the closed-neighbor-union mass to power `m`
times the product-density integral on the residual nonoverlap sector
`D_(n - m)^epsilon`.  Thus the abstract integrated majorant `B m` is no
longer a premise at this boundary.

The theorem retains `n = 0`.  The `m = 0` term, and hence its underlying
`K = empty` slice, is retained whenever the unchanged cutoff admits it; it is
not asserted to occur for every `H1`.  The case `H1 = empty` is not excluded.
The bound inherits the fixed-`K` relaxation: selected-selected and
selected-complement nonoverlap constraints are discarded, while complement
nonoverlap is retained and reindexed as `D_(n - m)^epsilon`.  The closed
`<=` contact convention and the phase-`z` versus spatial-position ambiguity
remain unchanged.

This is not an identification with the full equation-(5.79) integrand and
does not transport its external retained factor, cumulant or Penrose factor,
signs, or retained density.  At that checkpoint it neither bounded the
close-union mass nor supplied a corrected third-line candidate.  The later
corrected-candidate checkpoint below now inserts the conditional `A0`/`B0`
local bound, but it still does not estimate the residual sector or prove the
printed third line of (5.81).  It does not construct `H1` or its cutoff,
`A0`, `B0`, or `LatticeBallsCover`, or identify `f_A(0)` with `f0`.  It
performs no activity split, partition-function cancellation, factorial-tail
connection, forest or cumulant estimate, Proposition 5.18 proof, or
zero-time-rate assembly.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580IntegratedFixedK.lean` has
SHA-256
`1ce79ca0e7c5a9ebbbc04a83644fb336e987a286113e83b1e132de96af1a5da6`,
75 lines, and 3550 bytes.

## A corrected fixed-scale local factor now enters every candidate cardinality slice

`exists_pos_equation580PaperCandidateIntegral_le_correctedLocalFactorCardinalitySum_fixedScales`
composes the integrated fixed-`K` majorant with the fixed-scale `A0`-to-`B0`
close-union endpoint.  It is a conservative corrected auxiliary at the third
line of equation (5.81) on printed page 56, not a proof or silent repair of
the printed comparison.

Natural `d` and `L`, real `beta` and `B0`, and the premises `2 <= d`,
`0 < beta`, and `0 <= B0` all precede one positive `epsilon0`.  A later
`Proposition325Parameters` supplies its same `parameters.epsilon`, together
with `DimensionCompatible d`, exact `parameters.L = L`, and the threshold
comparison.  Still later come `s`, `n`, `H1`, the natural premise
`H1.card <= parameters.A 0`, the retained configuration, gradient predicate,
`LatticeBallsCover d`, normalized initial density, and its complete concrete
`initialDataAssumptions beta B0`.  Thus neither the density nor any page
carrier can influence the threshold, and no independent epsilon can drift
from the parameter record.

The generic natural-number anchor from the close-union endpoint is
specialized exactly to the positions of `restrictPaperConfiguration H1 z`.
For a retained-label subtype value its membership proof makes the anchor's
default-zero branch unreachable.  The resulting estimate preserves
`range (n + 1)`, the real cutoff, `n.choose m`, and the exact residual sector
`D_(n - m)^epsilon`, while replacing the close-union mass by
`ENNReal.ofReal (epsilon^(d-1/2))` in every cardinality slice.

The case `n = 0` is retained.  The `m = 0` term and underlying `K = empty`
slice occur whenever the unchanged cutoff admits them, not universally, and
`H1 = empty` is not excluded.  The local scalar deliberately remains
`(ENNReal.ofReal (epsilon^(d-1/2)))^m`; it is not definitionally replaced by
the combined paper exponent.  The existing public theorem
`boltzmannGradActivity_pow_mul_correctedLocalFactor_pow` is the explicit
representation bridge consumed by a later activity-split step.

This route remains conditional on `LatticeBallsCover d`, whose current
Euclidean representation has a witness exactly for `d <= 4`; hence it does
not provide the paper's all-dimensional caller for `d >= 5`.  It does not
construct parameters, `H1`, its `A0` proof, the cover, or the initial-data
package.  The zero-time and closed-time capstones still do not carry
`initialDataAssumptions`, so this theorem does not close that boundary.

The result bounds only the integrated equation-(5.80) candidate.  At that
checkpoint there was no scalar-series consumer reindexing a supplied aggregate
candidate bound into the expanded activity series.  The separate Estimates-
layer checkpoint below later provided such a generic consumer while leaving
the matching aggregate hypothesis `hC` explicit and deliberately avoiding a
Main import.  The subsequent Main threshold checkpoint now constructs that
aggregate from this theorem and consumes the Estimates seam without adding an
Estimates-to-Main dependency.  The corrected-candidate theorem itself does not
identify the full equation-(5.79)
integrand or `f_A(0)`, transport external retained, sign, Penrose, or cumulant
factors, prove the erroneous printed local inequality, estimate the residual
sector, split the activity, cancel the partition function, prove Proposition
5.18, or derive a zero-time correlation rate.

The reviewed source
`Boltzmann/Main/Proposition518Equation581CorrectedCandidate.lean` has SHA-256
`3d19d582a7d7a1dde4e7d3736fd9422ed5097f2d1b54c4e985d72b4688979d3e`,
157 lines, and 7712 bytes.

## An aggregate candidate bound now reindexes into the expanded activity series

`grandCanonicalWeightedCandidateSeries_le_equation582Expanded_of_cardinalityMajorant`
is a purely Estimates-layer consumer.  It takes arbitrary natural `d` and
cutoff cardinality `k`, real `epsilon`, normalized density `f0`, an arbitrary
ENNReal sequence `C`, and one aggregate inequality `hC n` for every `n`.
That inequality bounds `C n` by the corrected cardinality sum with the exact
cutoff, binomial coefficient, local factor, and residual nonoverlap integral.
The theorem multiplies the whole aggregate inequality by the nonnegative
inverse-factorial and Boltzmann--Grad activity weights; it does not infer
termwise estimates from `hC`.

The private cutoff equivalence is exact:

- from `m` in the filtered `range (n + 1)`, it records the cutoff-bearing `m`
  and `N = n - m`;
- conversely, `(m,N)` maps to `n = m + N`.

Reindexing the nonnegative ENNReal `tsum` through this equivalence and using
`(m + N) - m = N` gives exactly the expanded outer-`m`/inner-`N` series on the
left of `equation582FixedCardinalityActivityTail_eq_factorialTailENNReal`.
The inverse partition function, inverse factorial, binomial coefficient,
activity, local factor, and residual integral are unchanged; only their
association and indices are normalized.

The cases `n = 0` and `N = 0` remain.  The case `m = 0` remains exactly when
the unchanged cutoff admits it, and arbitrary `k` includes `k = 0`.  No
dimension lower bound, epsilon positivity, epsilon smallness, finiteness, or
summability premise is added; extended values, including an `infinity <=
infinity` conclusion, remain allowed.  No sum is moved through an integral.

The source has one direct import, the existing ActivityTail module, and no
Main import.  It neither constructs `C` or `hC` nor consumes the Main-layer
corrected-candidate endpoint.  At that checkpoint a later Main wrapper still
had to perform the specialization without introducing an Estimates-to-Main
edge; the threshold checkpoint below now performs exactly that composition.
This Estimates theorem itself does not identify the equation-(5.79) integrand,
construct `H1`, prove
`k = |H1|`, identify `f_A(0)` with `f0`, perform activity or partition-
function cancellation, apply the ActivityTail equality or tail decay, absorb
the empty remainder, prove a forest or cumulant estimate, Proposition 5.18,
or a zero-time rate.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation581CandidateSeriesAssembly.lean`
has SHA-256
`962a878c50a9449bc79da7ff21bcc5ba86ec2686fec20d97195ef588367fa511`,
213 lines, and 9544 bytes.

## The nonempty corrected candidate series now has one fixed-scale threshold

`exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_nonempty_fixedScales`
composes the corrected equation-(5.80)/(5.81) candidate, the aggregate
candidate-series reindexing, and the corrected nonempty activity-tail bound.
Its source map is Theorem 1 equation (1.17), Definition 1.6(3) equation
(1.32), the integrated candidate in (5.80) on printed page 55, and the
corrected local-factor and scalar-series route through (5.81)--(5.82) on
printed page 56.

Natural `d` and `L`, real `beta` and `B0`, and the premises `2 <= d`,
`0 < beta`, and `0 <= B0` precede one positive `epsilon0`.  The proof chooses
the minimum of the fixed-scale corrected-local threshold and the nonempty
activity-tail threshold.  Only afterwards does it quantify a compatible
`Proposition325Parameters`, exact `parameters.L = L`, and
`parameters.epsilon <= epsilon0`; the same positive
`parameters.epsilon` occurs in the candidate, local factor, activity,
partition function, threshold comparisons, and final power.  Still later
come `H1`, its `H1.card <= parameters.A 0` cap and `1 <= H1.card`, the paper
configuration, gradient predicate, `LatticeBallsCover d`, normalized density,
and the complete concrete `initialDataAssumptions beta B0`.

For every outer particle number `n`, the proof obtains one complete aggregate
majorant `hC n` from the corrected candidate theorem.  It feeds that aggregate
directly to the Estimates-layer reindexing and then applies the nonempty
activity-tail threshold with `k = H1.card`; it does not infer invented
termwise estimates.  The conclusion is exactly

`Z(epsilon,f0)^(-1) * sum_n inverseFactorial(n) *
  activity(epsilon)^n * equation580PaperCandidateIntegral(n)
  <= ofReal(epsilon^(initialLinkUpsilon(d) * H1.card))`.

The outer `n = 0` sector is retained.  The explicit nonemptiness premise
excludes `H1 = empty`, because the literal `k = 0` factorial tail has the
already frozen positive remainder; this endpoint neither deletes nor absorbs
that branch.  The separate Estimates checkpoint below now proves the exact
empty-candidate normalization, but this nonempty Main endpoint does not
consume it.  At that checkpoint an all-subsets Main wrapper remained
downstream; the later wrapper below now combines the two exact branches.
`LatticeBallsCover d` also remains substantive and is currently
constructible exactly for `d <= 4`, so the paper's all-dimensional caller is
still blocked.  The complete initial-data premise remains downstream of the
threshold; its Boltzmann-norm conjunct supplies the local mass estimate while
the gradient conjunct is retained but unused.  The zero-time and closed-time
capstones still do not carry this initial-data package.

This closes only the scalar threshold chain for the corrected nonempty
candidate.  It neither identifies that candidate with the full equation-(5.79)
integrand or `f_A(0)` nor proves the erroneous printed comparison in (5.81).
It does not construct the parameter hierarchy, compatible parameters, `H1`
or its cap proof, cover, configuration, density, or initial-data package.  It
supplies no missing external retained, cross, sign, Penrose, forest, or
cumulant factor and proves neither Proposition 5.18 nor
`ZeroTimeCorrelationBound` or the full Theorem 1 conclusion.  It merges only
the two displayed local and tail thresholds, not the remaining paper
smallness thresholds or allowed-dependency choices.

The reviewed source
`Boltzmann/Main/Proposition518Equation582CorrectedCandidateThreshold.lean`
has SHA-256
`0784969d0291983afb679c5c48725f3eab92589f0ed3018dc6b5b6f27328e175`,
151 lines, and 7811 bytes.

## The empty retained-set candidate and its normalized series are now exact

`equation580PaperCandidateSubsetSum_eq_one_of_empty` proves that the literal
finite equation-(5.80) candidate is one whenever the retained label set `H1`
is empty.  It keeps arbitrary natural `d`, `s`, and `n`, arbitrary real
epsilon, the paper configuration, and the complete tail configuration.  The
tail powerset and cutoff are not erased: after `H1.card = 0`, every nonempty
tail subset has zero candidate product and the unique empty subset contributes
the empty-product unit.

`equation580PaperCandidateIntegral_eq_lintegral_nonoverlap_of_empty` transports
that pointwise identity through the already defined candidate integral.  The
result is exactly the product-density `lintegral` over the unchanged
hard-sphere nonoverlap sector `D_n^epsilon`.  It requires no dimension,
epsilon-positivity, measurability, or finiteness premise and retains `n = 0`.

For positive epsilon and a normalized `OneParticleProbabilityDensity`,
`grandCanonicalWeightedEquation580PaperCandidateSeries_eq_one_of_empty`
then combines the exact sector representation with the Definition-1.3
equation-(1.8) partition normalization.  The complete inverse-partition-
function-weighted sum over every `n`, including `n = 0`, is exactly one.
The paper configuration remains an explicit argument although its coordinates
are irrelevant when `H1` is empty.

This is a separate exact branch for the library's equation-(5.80) candidate.
It does not prove or repair the false printed `k = 0` factorial-tail estimate
in (5.82): that literal tail remains `exp (sqrt epsilon) > 1`.  Instead, the
candidate series is normalized directly, bypassing that invalid scalar route.
At that checkpoint the identity was not yet combined with the nonempty Main
threshold; the later all-subsets endpoint below now performs that case split.

At that checkpoint, those three declarations neither identified this
candidate with the full equation-(5.79) integrand or `f_A(0)` nor supplied
its external retained, cross, sign, Penrose, forest, or cumulant factors, and
they constructed no pointwise-to-correlation bridge.  No
Proposition 5.18, `ZeroTimeCorrelationBound`, full-time theorem, parameter
hierarchy, cover, or initial-data package follows.  Formal validity outside
the paper dimension range makes no geometric or all-dimensional analytic
claim.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation580EmptyCandidate.lean` has SHA-256
`57e3d60ff4f3ba130a4d45ebe90253999abea7a6bf8666baf3d7d8e9f5e7fc84`,
98 lines, and 4394 bytes.

## One fixed-scale threshold now covers every capped retained subset

`exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_fixedScales`
removes exactly the nonemptiness premise from the preceding corrected
candidate threshold.  It keeps natural `d` and `L`, real `beta` and `B0`, and
their side conditions before one positive `epsilon0`; compatible parameters,
their exact `L` equality and epsilon comparison, every retained subset with
`H1.card <= parameters.A 0`, the paper configuration, gradient predicate,
`LatticeBallsCover d`, normalized density, and complete concrete initial-data
premise all remain later quantifiers.  The epsilon is the same positive
`parameters.epsilon` throughout.

The threshold is exactly the one supplied by the nonempty endpoint, hence
ultimately the minimum of its corrected-local and nonempty-tail thresholds.
No additional empty-branch threshold is introduced.  If `H1` is nonempty,
the proof supplies `1 <= H1.card` and calls that endpoint unchanged.  If
`H1` is empty, the exact EmptyCandidate theorem rewrites the entire weighted
left side to one, while `H1.card = 0` rewrites the right side to
`ENNReal.ofReal (epsilon^0) = 1`.  Thus the empty branch bypasses the false
printed `k = 0` factorial tail rather than deleting its positive remainder or
claiming that its inequality holds.

The complete outer `n`-series, including `n = 0`, is preserved in both
branches.  “Every retained subset” means every subset satisfying the explicit
`A 0` cardinality cap; that theorem itself does not construct such a subset or
its cap proof.  At that checkpoint no generic paper-carrier range bridge
supplied the cap.  The later InitialCapRange checkpoint below now derives it
from the terminal logarithmic range, while leaving the range premise and
subset themselves explicit.
The common interface also retains the cover and concrete initial-data package
even though the empty proof branch does not use them.  The cover remains
available in the current representation exactly for `d <= 4`, so this is not
an unconditional all-dimensional theorem, and the zero-time and closed-time
capstones still omit the initial-data package.

At that checkpoint this closed only the all-subsets split for the corrected equation-(5.80)
candidate.  It neither identifies that candidate with the full
equation-(5.79) integrand or `f_A(0)` nor proves or repairs the printed
comparison after (5.81).  It constructs no hierarchy, compatible parameter
record, subset, cover, configuration, density, or initial-data input, and it
did not yet supply the external retained and cross factors now carried by the
ambient checkpoint below.  Sign, Penrose, forest, cumulant, and
pointwise-to-correlation factors remained absent.  The remaining paper thresholds and
allowed dependencies, Proposition 5.18, `ZeroTimeCorrelationBound`, and the
full Theorem 1 conclusion remain open.

The reviewed source
`Boltzmann/Main/Proposition518Equation582CorrectedCandidateAllSubsets.lean`
has SHA-256
`b1def86c0a65e8b81e9f96c7c3443c486c62ef016caa1269e09c8daf6dc4ef9e`,
97 lines, and 4853 bytes.

## The ambient equation-(5.79) coverage series now has the same threshold

`equation579PaperRetainedComplementNonoverlapIndicator` freezes the printed
cross factor between `H1` and `[s] \ H1` on the literal one-based carrier
`PaperComplementLabel s H1.1`.  `equation579PaperExternalIndicator` multiplies
it by the existing retained-pairwise nonoverlap indicator.  Both are exact
ENNReal zero-one factors.  The cross factor deliberately reads the full
ambient configuration `z_s`; it is not silently recast as a function only of
the later paper carrier `H0 = H1 union p(L2)`.

`grandCanonicalWeightedEquation579PaperExternalCoverageSeries` keeps that
external product outside the complete inverse-partition-function-weighted
`n`-series.  Every sector retains the literal inverse factorial,
Boltzmann--Grad activity, nonoverlap domain `D_n^epsilon`,
retained-to-tail coverage product, and one-particle tensor density.  Thus the
zero-particle sector remains present and no sum is moved through an integral.

`grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_equation580PaperCandidateSeries`
uses the already frozen support-aware equation-(5.80) pointwise inequality,
passes it through the tail integral and nonnegative weights, and drops only a
visible zero-one factor.  `lintegral_const_mul'` is justified by the external
indicator's bound by one, and `ENNReal.tsum_mul_left` only distributes a
constant through the nonnegative series; no finiteness or summability premise
is introduced.

`exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_fixedScales`
then reuses the all-subsets candidate endpoint without changing its
threshold.  Natural `d` and `L`, real `beta` and `B0`, and their scalar side
conditions precede one positive `epsilon0`.  Compatible parameters and their
same positive epsilon, the exact scale equality and epsilon comparison, an
`A 0`-capped retained subset, the ambient configuration, gradient predicate,
`LatticeBallsCover d`, normalized density, and complete concrete
initial-data premise all remain later quantifiers.  The empty `H1` branch is
still handled upstream by exact partition normalization rather than by the
false printed `k = 0` factorial-tail estimate.

The source map is Definition 1.3 equations (1.7)--(1.8), the retained and
cross nonoverlap factors around equations (5.75) and (5.79), the coverage
product used in (5.76)/(5.79), and its equation-(5.80) relaxation on printed
page 55.  The Main endpoint additionally reuses Theorem 1 equation (1.17),
Definition 1.6(3) equation (1.32), and the corrected candidate threshold
route around (5.81)--(5.82) on printed page 56.

At that checkpoint this was still an ambient candidate boundary, not the full
equation-(5.79) integrand or equality.  It constructed no `H0`, `L2`, Penrose
map, forest, sign, allowed graph, initial cumulant, or retained tensor factor.
The later fixed-output checkpoint below now supplies a conditional abstract
Penrose sign and multiplier for one explicitly supplied map output; it still
constructs none of those paper objects or the retained tensor.  The ambient
checkpoint does not prove the pointwise identities (5.76)--(5.77), repair the
non-strict contact overlap, decide the printed `z` versus position notation,
identify `f^A(0)` with `f0`, or connect the candidate to an actual cumulant or
correlation.
The full-ambient dependence exposes rather than resolves the paper's carrier
problem when complement vertices are absent from `p(L2)`.  The explicit cover
is still constructible in the current representation exactly for `d <= 4`,
and the context-family capstones still do not supply the concrete
initial-data package.  Proposition 5.18, `ZeroTimeCorrelationBound`, remaining
threshold choices and allowed dependencies, and Theorem 1 remain open.

The reviewed Estimates source
`Boltzmann/Estimates/Proposition518Equation579AmbientCoverage.lean` has
SHA-256
`a5da25f13501e1c87d6bd5827c36f3bd2cae04c6180ce141b4ec1b2bd04d5a74`,
308 lines, and 15382 bytes.  The reviewed Main source
`Boltzmann/Main/Proposition518Equation579AmbientCoverageThreshold.lean` has
SHA-256
`bf2360e37e35ddea4772c9949cb3a62cc16c0a7700388fd369c80fa22fac6465`,
80 lines, and 3853 bytes.

## Equation (3.16) now has an exact real-to-ENNReal initial-density bridge

The first conjunct of `Proposition325Equation316` states the paper identity
`f^A(0) = f0` pointwise in the real-valued representation.  The dependency
record separately relates its real initial density to the bundled
`OneParticleProbabilityDensity` used by the grand-canonical law.
`initialOneParticleDensity_eq_ofReal_fA_zero` composes those two equalities and
proves exactly

`data.initialOneParticleDensity z = ENNReal.ofReal (data.fA 0 z)`.

`initialOneParticleDensity_toReal_eq_fA_zero` gives the finite-real companion
after applying `ENNReal.toReal`; its only additional proof ingredient is the
nonnegativity already stored in `Proposition325Dependencies`.  Neither theorem
adds a dimension, epsilon, compatibility, normalization, or finiteness
premise.  The complete parameter, dependency, class-enumeration, integral-
realization, and equation-(3.16) witnesses remain explicit inputs.

At that checkpoint this closed the pointwise representation equality, not its
downstream use in Proposition 5.18.  It did not construct a bundled
probability-density object from `f^A(0)`, prove its measurability or mass,
identify an initial sector density, or lift the equality to the retained
equation-(5.79) tensor.  The later retained-tensor checkpoint below now closes
that last finite-product representation seam.  It still does not insert the
factor into a complete equation-(5.79) assembly.  The initial cumulant/forest
expansion, sector and correlation bridges, Proposition 5.18, and the zero-time
rate remain open.

The reviewed source
`Boltzmann/Molecule/Proposition325InitialDensityBridge.lean` has SHA-256
`11f62b082b883aa1185c5a9fa2f2a803c41ef952308980754e94121a34ce2490`,
69 lines, and 2902 bytes.

## The terminal logarithmic range now supplies the initial `A 0` cap

Definition 1.6(3), equation (1.32) on printed page 14, gives the terminal
particle cap and the two exact `10*d` recurrences.  For an already supplied
`Proposition325Parameters`, `DimensionCompatible d`, and `1 <= d`,
`A_terminal_le_A_zero` applies the frozen natural-power recurrence and proves
exactly

`parameters.A parameters.L <= parameters.A 0`.

No real-power approximation is used.  Positivity of `A_L` and of the
compatible recurrence base controls natural-power monotonicity.

`paperLabelSubset_card_le_A_zero_of_cast_le_log` then takes an arbitrary
`PaperLabelSubset s` and the source-facing range
`(s : Real) <= |Real.log parameters.epsilon|`.  The reverse direction of the
exact `A_terminal_spec` equivalence gives `s <= A_L`; the literal powerset
carrier gives `H.card <= card [s] = s`; and the terminal-to-initial theorem
finishes `H.card <= A 0`.  The intermediate theorem for a supplied natural
range `s <= A_L` is private and absent from the registries.

This closes the generic cardinality seam that earlier A0-polylog and
all-subsets checkpoints had left as an explicit caller premise.  Those older
Main theorem signatures remain unchanged and still consume
`H1.card <= A 0`; a caller may now discharge that premise when the same
retained subset lies in a paper carrier satisfying the terminal logarithmic
range.  At that checkpoint no downstream endpoint was rewired.  The later
AmbientCoverageLogRangeThreshold checkpoint below now supplies a separate
derived wrapper, while the old explicit-cap theorem remains unchanged.  The
bridge still does not construct the subset or prove its logarithmic range.

The module does not choose `d`, `L`, epsilon, or the Definition-1.6
hierarchy, construct compatible parameters, identify its generic `H` with a
particular `Q0`, `H0`, or `H1`, or prove any forest, cumulant, analytic,
Proposition-5.18, correlation, or zero-time estimate.  The all-dimensional
cover and initial-data-package obstructions are unchanged.

The reviewed source
`Boltzmann/Estimates/Proposition518InitialCapRange.lean` has SHA-256
`60529d2ce17ea85a4bd048d6ca23a257a466a828adcdf62c4bef6cd0926b3864`,
79 lines, and 3625 bytes.

## The ambient threshold now consumes the terminal logarithmic range

`exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_cast_le_log_fixedScales`
is a derived Main wrapper around the frozen explicit-cap ambient theorem.  It
fixes `d`, `L`, `beta`, and `B0`, followed by `2 <= d`, `0 < beta`, and
`0 <= B0`, before obtaining exactly the same positive `epsilon0` as the old
theorem.  After that threshold come the compatible parameter record, exact
`parameters.L = L`, the comparison using its same epsilon, and only then a
natural `s` with
`(s : Real) <= |Real.log parameters.epsilon|`.

The retained `PaperLabelSubset s`, ambient configuration, gradient predicate,
`LatticeBallsCover d`, normalized density, and complete concrete initial-data
premise follow the logarithmic range.  There is no lower bound on `s`; the
empty retained branch remains available through the upstream exact
normalization.  Internally, `2 <= d` supplies the positive dimension required
by InitialCapRange, which derives `H1.card <= A 0`; the wrapper then invokes
the old ambient endpoint without changing its conclusion or threshold.

This closes only the derived Main interface from the paper's terminal range
to the existing ambient candidate estimate.  The old
`...le_rpow_fixedScales` signature remains unchanged with its explicit cap
premise.  The new theorem does not construct parameters, `s`, the range
proof, subset, configuration, cover, density, or initial-data package, and the
cover remains available only through dimension four.  It does not identify
the full equation-(5.79) cumulant, repair the ambient carrier/contact/position
issues, construct `H0`, a Penrose forest or signs, prove Proposition 5.18 or a
zero-time correlation bound, choose allowed dependencies, or prove Theorem 1.

The reviewed source
`Boltzmann/Main/Proposition518Equation579AmbientCoverageLogRangeThreshold.lean`
has SHA-256
`7b0af68f86571e78d474db823a768b3203feb03dc41f83d02b728225b295f1ef`,
82 lines, and 3978 bytes.

## One fixed abstract Penrose output now factors through ambient coverage

Printed page 55, equations (5.75)--(5.80), first separates the retained labels,
expands the complementary nonoverlap indicator with a Penrose map, and then
prints a later relaxation of the tail-coverage product.  This checkpoint
retains the original coverage product on the left-hand side of (5.80) through
the ambient series; it does not state or consume the separate candidate
inequality.  Printed page 56 begins the subsequent scalar estimate (5.81),
which this checkpoint also does not consume.
`equation579FixedPenroseMultiplier`
freezes the finite scalar attached to one such output.  Its inputs are an
arbitrary finite edge set `E`, an arbitrary output type, an explicit
`PenroseMapSpecification E Forest`, one certified output in the
specification's finite range, and an arbitrary event predicate.  The scalar
keeps exactly the sign
`(-1)^(retainedCard + card specification.selected)`, the selected-event
product, and the strict-complement product over
`penroseAllowedSet E selected forbidden`.

`grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries` places
the absolute value of that multiplier between the already frozen external
retained/cross indicator and the complete ambient grand-canonical coverage
core.  Thus the same inverse partition function, all natural tail sectors,
inverse factorials, activities, nonoverlap domains, coverage products, and
product densities remain visible.  The selected-factor bound
`grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries_le_selected_mul_ambient`
drops only the allowed-edge factors.  The coarser
`grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries_le_ambient`
drops the selected factors as well.  Both statements are finite zero-one
algebra followed by ENNReal monotonicity; they add no convergence, finiteness,
or smallness premise.

This closes only the fixed abstract-output multiplier seam that the preceding
ambient checkpoint had left open.  The `PenroseMapSpecification`, edge and
output carriers, certified range output, selected and forbidden sets, and
event predicate all remain explicit inputs.  The type parameter named
`Forest` carries no acyclicity theorem, and no result identifies its output
with the paper's `L2`, its selected product with `1_L2`, or its allowed set
with the printed `AL(L2)`.  In particular, the library still does not decide
the paper's ordered/unordered/diagonal edge carrier, construct `H0`, prove
`H0 = H1 union p(L2)`, or sum over retained subsets or Penrose outputs.

Taking an absolute value intentionally discards sign cancellation.  The
generic event does not resolve the physical contact convention or the
printed `z`/position ambiguity, and the strict complementary factor does not
repair the paper's non-strict contact seam pointwise.  Equation (5.79) prints
the retained tensor with an unsubscripted carrier `H`; no such tensor is part
of these declarations, and they make no choice `H = H0` or `H = H1`.
Consequently they do not bound the complete fixed summand of (5.79).  They
prove no pointwise equation (5.77),
full signed equation (5.79), cumulant or forest expansion, Proposition 5.18,
`ZeroTimeCorrelationBound`, threshold, or Theorem 1 conclusion.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579FixedPenroseCoverage.lean` has
SHA-256
`f8f0a4be97b017790ba935c3d0094f103a6d64df759ca0c98809cd3167e56a7d`,
329 lines, and 16020 bytes.  It exposes four public declarations and three
private finite-product helpers; only the public declarations are registered.

## An arbitrary literal-subset initial tensor now has an exact representation

Proposition 3.25, equation (3.16) on printed page 34, defines
`f^A(0) = f0`.  Equation (5.79) on printed page 55 writes its retained factor
with an unsubscripted carrier `H`, while equation (5.82) on printed page 56
writes `H0`.  The public theorem
`ofReal_abs_fA_zero_retainedTensor_eq_initialDensityProduct` transports the
first identity through an arbitrary literal carrier and proves exactly that
the `ENNReal.ofReal` of the absolute value of the finite real `f^A(0)` product
equals the finite product of `data.initialOneParticleDensity` at the same
restricted paper coordinates.

The theorem keeps the existing parameter, dependency, class-enumeration, and
integral-realization types, followed by the supplied complete
`Proposition325Equation316`, the literal `H : PaperLabelSubset s`, and the
full paper configuration.  Its proof uses the first equation-(3.16) conjunct,
the stored pointwise nonnegativity, the already frozen one-coordinate
`ENNReal.ofReal` bridge, and finite-product algebra.  It adds no dimension,
epsilon, measurability, mass, finiteness, compatibility, or smallness premise.
For empty `H` both sides are empty products and are exactly `1`; no
nonemptiness premise or separate branch is introduced.

This finite product is the explicit implementation representation of the
initial tensor on the supplied literal subset.  It does not identify that
subset with the unsubscripted `H` in (5.79), the `H0` in (5.82), or the `H1`
used elsewhere in the expansion.  The generic finite-label transport used by
the proof is private.  Crucially, normalization of a probability density does
not imply a pointwise bound by `1`, so this equality proves neither side is at
most `1`.

The fixed-Penrose coverage source itself remains unchanged and still omits
the retained tensor.  At that checkpoint no separate theorem multiplied this
product into that series.  The later two-carrier checkpoint below now forms
that conditional product without modifying either older module and without
identifying the two carriers.  This bridge constructs neither `H0` nor a
Penrose output, bounds no complete fixed summand of (5.79), and proves no
forest/cumulant expansion, Proposition 5.18, `ZeroTimeCorrelationBound`,
threshold, or Theorem 1.  Any paper interpretation must still choose and
justify the tensor carrier.

The reviewed source
`Boltzmann/Molecule/Proposition325RetainedDensityTensorBridge.lean` has
SHA-256
`aeb7616098f26b67ea0bd49b7e52a8aff159d3f2c90bf7774dcab598b256e01e`,
84 lines, and 3750 bytes.  It exposes one public theorem and one private
generic finite-label helper; only the public theorem is registered.

## The zero-time boundary is now frozen on the literal initial series

Definition 1.3, equations (1.7)--(1.8), fixes the normalized initial sector
densities.  Equation (1.11) forms the rescaled correlation by the complete
factorial tail series, and equation (1.18) asks for its `L1` error relative to
the tensor power of the Boltzmann datum.  The new predicate
`InitialSeriesZeroTimeCorrelationBound epsilon f0` states that requested
power bound directly on the literal initial-sector series.

The predicate quantifies a natural `s`, then `1 <= s`, then
`(s : Real) <= |Real.log epsilon|`.  Its outer particle number therefore
starts at one, while its displayed inner `tsum` is still indexed by every
natural `n`, including `n = 0`.  It preserves the exact inverse factorial,
head--tail configuration append, initial-sector normalization, correlation
rescaling, comparison product, `absoluteDifference`, and exponent
`paperTheta d`.  It has no positivity, dimension, finiteness, or summability
premise of its own.

`zeroTimeCorrelationBound_iff_initialSeriesZeroTimeCorrelationBound` takes
positive epsilon, the same normalized `f0`, the original hard-sphere
regularity input, and `2 <= d`.  It uses the previously proved generated-flow
representation to identify `ZeroTimeCorrelationBound` with the literal
series predicate in both directions, without changing any admissible-`s`
quantifier or bound.  This applies only to the generated original
grand-canonical evolution, not to an arbitrary external evolution.

Historically, the first conditional closed-time checkpoint still listed
transport of the sectorwise almost-everywhere initial law through the tail
and infinite series as open.  `ZeroTimeCorrelationRepresentation` later
closed that representation seam, including its exact ENNReal error equality;
this checkpoint now packages the resulting analytic obligation as a direct
source-facing predicate and proves the exact equivalence.  It does not prove
the predicate or `ZeroTimeCorrelationBound`.  The unsimplified ENNReal series
may be infinite, and the equality may compare infinite values under the
existing `absoluteDifference` convention.

No `B0` initial cumulant estimate, Proposition 5.18, forest or carrier
construction, analytic decay estimate, positive epsilon threshold, allowed
dependency, zero-time rate proof, closed-time capstone without premises, or
full Main/Theorem-1 conclusion follows.  In particular, the unresolved
unsubscripted `H` in (5.79) versus `H0` in (5.82) is not selected or repaired.

The reviewed source
`Boltzmann/Main/ZeroTimeInitialSeriesBoundary.lean` has SHA-256
`3c1ddef90e992906a39129f3414df9c8c15f4829f527f5b1fb36292372efe077`,
82 lines, and 3887 bytes.  It exposes two public declarations and no private
declaration; both public names are registered.

## One fixed Penrose magnitude now carries an independent initial tensor

Proposition 3.25, equation (3.16) on printed page 34, identifies `f^A(0)`
with the initial one-particle density.  Equation (5.79) on printed page 55
prints the tensor exponent as an unsubscripted `H`, whereas its fixed Penrose
factors use `H1` and `L2`; equation (5.82) on printed page 56 later prints
`H0`.  The new checkpoint preserves that source ambiguity by taking two
independent literal subsets: `H` for the tensor and `H1` for the fixed-output
coverage series.

`grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries`
multiplies `ENNReal.ofReal` of the absolute real `f^A(0)` product over `H` by
the already frozen fixed-Penrose absolute coverage series over `H1`.
`parameters : Proposition325Parameters` supplies `parameters.epsilon`, while
`data : Proposition325Dependencies d parameters` supplies `f^A` and the
represented `initialOneParticleDensity` used by the two factors.  The
dependent index keeps these objects in one compatible parameter slice.  The
inherited series retains the original coverage product on
the left-hand side of (5.80); no candidate inequality is applied.

Given the complete equation-(3.16) realization,
`grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries_eq_initialDensityProduct_mul_absoluteCoverageSeries`
rewrites the tensor exactly as the initial-density product on the same `H`.
The sharp theorem
`grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries_le_initialDensityProduct_mul_selected_mul_ambient`
then drops only the allowed-edge factors through the existing fixed-output
bound.  Its right side still displays the density product on `H`, the
selected-event product, and the ambient coverage series on `H1`; neither
finite product is replaced by `1`.

This historicalizes the project-level frontier that had left the tensor and
fixed-output series entirely separate.  The older tensor and fixed-coverage
modules, definitions, and theorem signatures remain unchanged.  No
nonemptiness assumption is placed on `H` or `H1`; an empty `H` gives the exact
unit tensor product, but no complete empty-carrier series normalization is
asserted by this checkpoint.

The result is a conditional two-carrier magnitude boundary, not the signed
fixed summand of (5.79).  It makes no choice `H = H0` or `H = H1`, constructs
no `H0`, support `p(L2)`, union proof `H1 union p(L2) = H0`, physical edge
carrier, Penrose map, output, forest property, or event, and performs no sum
over retained subsets or outputs.  It does not repair the contact or
full-configuration dependence issues, consume the candidate side of (5.80),
bound a probability-density product pointwise by one, or prove a forest or
cumulant estimate, Proposition 5.18, `B0` consequence, zero-time rate,
threshold, Main conclusion, or Theorem 1.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579FixedPenroseTensorCarrier.lean`
has SHA-256
`5b32d0f6d71d942cc9b9eaf53a9054daaba2588c61712b2dbf9ab21d1a96596e`,
141 lines, and 7451 bytes.  It exposes three public declarations and no
private declaration; all three public names are registered.

## The selected Penrose support and its canonical `H0` carrier are now exact

Equation (5.77) on printed page 55 introduces the possible-edge carrier `E`
without deciding whether its pairs are ordered or unordered.  Equation (5.79)
then uses one selected carrier `L2`, its endpoint support `p(L2)`, and the
relation `H1 union p(L2) = H0`.  The new
`Equation579UnorderedEdgeRealization H1 E` records an explicit conditional
implementation choice: the complete abstract edge subtype of `E` is
equivalent to the edge set of the complete simple graph on the literal
complement `[s] \ H1`.  This is a supplied representation boundary, not a
claim that the paper selected unordered non-diagonal pairs.

For one explicit `PenroseMapSpecification E Forest` and one certified output
in its finite range, `selectedGraph` transports every selected abstract edge
through that single whole-`E` realization.  `selectedEdgeEquiv` proves that
the selected abstract subtype is exactly the edge set of the resulting simple
graph.  Thus endpoint assignments cannot vary independently by output.
`particleSupport` is the finite set of natural labels appearing in those
transported endpoints, and
`mem_particleSupport_iff_exists_mem_selectedGraph_support` identifies it
exactly with the ordinary support of the derived graph.

All endpoints lie in the literal complement, so
`disjoint_H1_particleSupport` proves the exact disjointness from `H1`.
`h0Candidate` constructs the canonical conditional paper subset with value
`H1 union particleSupport`; `h0Candidate_val` freezes that value, and
`val_eq_union_particleSupport_iff_eq_h0Candidate` states that an arbitrary
supplied `H0` satisfies the printed union relation exactly when it equals the
canonical candidate.  Finally,
`prod_selected_eq_prod_selectedGraph_edges` reindexes any commutative product
over the selected abstract edge set across the same exact graph-edge
equivalence.

This checkpoint closes the former implementation-level absence of one
coherent endpoint map, selected graph support, and canonical union carrier.
It does not construct the unordered realization or prove that a source edge
set has the required cardinality.  It does not choose `E`, construct a
Penrose map or certified output, prove the selected graph acyclic or a forest,
specialize the event factors, identify the paper's `L2`, or sum over outputs
or retained subsets.  The unsubscripted tensor carrier `H` in (5.79) remains
independent of this canonical `H0`, and the full-configuration, pointwise
contact, sign, forest, cumulant, and analytic issues remain unchanged.

Consequently no full fixed summand of (5.79), Proposition 5.18,
`InitialSeriesZeroTimeCorrelationBound`, zero-time rate, Main endpoint, or
Theorem 1 follows.  The next non-tautological seam is a physical
fixed-summand/cumulant consumer: it must connect actual initial-link event
products and a genuine forest/Penrose realization to this support carrier,
preserve the finite signed sums, and keep any identification of the printed
tensor `H` explicit.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579PenroseSupportCarrier.lean` has
SHA-256
`1ef5e003b56cbabd04cdba135e5ac7d8e15f90f25ee26471cba25ff96d95d2da`,
424 lines, and 18962 bytes.  It has three direct imports, ten public
declarations, and twelve private implementation declarations; only the ten
public names are registered.

## The unordered page-55 Penrose representation now has an explicit construction

The preceding support-carrier checkpoint deliberately left the whole-edge
realization, Penrose specification, and forest semantics as inputs.  The new
`Proposition518Equation579UnorderedPenroseConstruction` checkpoint closes
those three implementation-level premises under one visible convention:
the pairs in the complement `M = [s] \ H1` are represented by the
non-diagonal unordered edges of its complete simple graph.  This is an
explicit Lean representation choice, not a claim that the unsubscripted pair
notation on printed page 55 selected unordered pairs.

`Equation579UnorderedPenroseVertex` and
`Equation579UnorderedPenroseEdge` freeze the literal complement and complete
unordered edge carriers.  `equation579UnorderedPenrosePossibleEdges` is the
whole finite edge carrier, and
`equation579UnorderedPenroseEdgeRealization` constructs the identity
whole-edge equivalence required by the earlier support API.  Thus callers no
longer supply a cardinality-compatible realization for this convention.

The module instantiates the already verified rooted Penrose machinery with
every complement vertex as a root.  Its internal
`equation579UnorderedPenroseLambda` is two larger than the vertex-cardinality
carrier, so the rooted truncation is inactive.  The resulting
`Equation579UnorderedPenroseForest` is the literal selection-range type, and
`equation579UnorderedPenroseSpecification` is a concrete
`PenroseMapSpecification` satisfying the exact fiber law frozen by
`equation579UnorderedPenrose_equation520`.  The internal threshold is an
implementation device, not Definition 1.6's paper hierarchy, and the output
range is not asserted to be the type of all forests.

The selection preserves each rooted connected component and therefore all
pairwise reachability.  Every certified specification output carries the
edge-identity-preserving multigraph forest certificate.  The theorem
`equation579UnorderedPenrose_selectedGraph_eq_graphAt_simpleGraph` identifies
the earlier public support-carrier graph with the selected multigraph's
underlying simple graph, and
`equation579UnorderedPenrose_selectedGraph_isAcyclic` proves acyclicity in
Mathlib's walk-cycle sense.  This makes the forest and spanning-reachability
content used around (5.77)--(5.79) explicit for the chosen representation.

This checkpoint still does not choose one paper `L2`, identify the selection
range with every source forest, or prove the final no-isolated-vertex forest
statement on `H0`; the printed singleton issue therefore remains.  It does
not specialize selected or allowed products to the physical contact event,
repair the equality-contact convention pointwise, sum signed outputs or
retained subsets, identify the actual initial cumulant, or choose the
unsubscripted tensor carrier `H` in (5.79).  The external full-configuration
dependence, equations (5.80)--(5.82), Proposition 5.18, zero-time analytic
bound, and Theorem 1 remain open.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579UnorderedPenroseConstruction.lean`
has SHA-256
`979fd8dbb291778736a49ef0da822956ffebaf4c1d2f46a17fedd3a54df20ee4`,
382 lines, and 18124 bytes.  It has three direct imports, fourteen public
declarations, and eight private implementation declarations; only the
fourteen public names are registered.

## The layer-zero cumulant aggregate now has an explicit series boundary

Definition 1.3, equations (1.7)--(1.8) and (1.11) on printed page 5,
defines the normalized initial sectors and their complete factorial
correlation series.  Equation (1.18) on printed page 6 is the corresponding
zero-time `L1` target.  Proposition 3.25, equation (3.15) on printed page 34,
expresses the truncated correlation as a finite subset sum plus an error,
and the zero-layer clause of (3.18) makes that error exactly zero.

`proposition325LayerZeroCumulantExpansion` freezes the complete finite sum
over every `H : PaperLabelSubset s`.  From the already explicit
`Proposition325Equation315` and `Proposition325Equation318`,
`truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion`
identifies this sum pointwise with the truncated correlation whenever
`1 <= s <= A 0`.

The remaining exact-versus-truncated seam is not hidden in that theorem.
`Proposition325LayerZeroTruncationMatch data` is an explicit premise saying,
for the same range, that `data.correlation s 0` and
`data.truncatedCorrelation s 0` agree almost everywhere with respect to the
paper-configuration volume measure.  It is an almost-everywhere boundary,
not a pointwise equality, and this checkpoint does not construct it.

Conditional on that boundary, the initial-law and original-flow matching
records, and equations (3.15) and (3.18),
`ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries`
transports the aggregate through the paper/configuration measurable
equivalence and identifies it almost everywhere with the literal
equation-(1.11) initial series.  The same parameter epsilon, represented
initial density, correlation rescaling, factorial tail, append convention,
and measure are retained.  The generated-flow finiteness field is used
exactly where `ENNReal.ofReal_toReal` requires it.

`Proposition325LayerZeroCumulantExpansionBound` states the equation-(1.18)
power bound on that complete aggregate.  The equivalence
`initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound`
changes only the represented first argument of `absoluteDifference`.
Its range conversion is the exact chain
`s <= |log epsilon|`, `s <= A L`, and `A L <= A 0`, using
`A_terminal_spec`, dimension compatibility, and the equation-(1.32)
recurrence.  Both sides keep the same epsilon, comparison product, volume,
`absoluteDifference`, and `paperTheta d` exponent.

The real aggregate is embedded with `ENNReal.ofReal`, so as a standalone
definition a negative value would be clipped to zero.  The iff is sound only
under its displayed almost-everywhere bridge, where the aggregate is
identified with the nonnegative finite correlation series.  No termwise
cumulant identity is inferred from the aggregate equality, and infinity and
`absoluteDifference` retain their existing conventions.

Earlier current-frontier wording that described the layer-zero aggregate-to-
series representation itself as absent is now historical.  What remains
unproved is the explicit exact/truncated almost-everywhere premise, either
analytic bound, and the termwise signed equation-(5.79) realization needed
to derive the aggregate estimate from Proposition 5.18.  This checkpoint
does not prove Proposition 5.18, any part of (5.70)--(5.82), the `B0`
cumulant estimate, a forest or contact construction, a smallness threshold,
an all-dimensional cover, an arbitrary-external-flow statement, a positive-
or closed-time estimate, or Theorem 1.

The frozen source
`Boltzmann/Main/Proposition325LayerZeroCumulantExpansionBoundary.lean` has
SHA-256
`6101e5e288926e232706a45c75d1fe77961158ef7216b90b1bd2ee927bc731a9`,
253 lines, and 12859 bytes.  It has two direct imports, six public
declarations, and no private declaration; exactly the six public names are
registered.

## The concrete unordered Penrose multiplier now has physical event factors

The unordered-construction checkpoint above deliberately stopped before
specializing its selected and allowed products to the physical relations in
Proposition 5.18.  The new
`Proposition518Equation579UnorderedPenrosePhysicalFactors` checkpoint closes
that representation seam for one certified output of the already fixed
concrete specification.  It introduces no abstract edge carrier, forest
type, possible-edge finset, realization, or Penrose specification premise.

`equation579UnorderedPenroseEdgeDistance` evaluates the distance between the
position projections of the two complement labels represented by one
concrete unordered edge.  `equation579UnorderedPenroseCloseEvent` is the
non-strict relation `distance <= epsilon`, and
`equation579UnorderedPenrosePrintedFarEvent` is the printed non-strict
relation `epsilon <= distance`.  These definitions map the relations in
(5.72)--(5.73) on printed page 54 to the selected and allowed factors in
(5.76)--(5.79) on printed page 55.

For a literal `H1`, one certified output in the concrete specification's
selection range, and positive epsilon,
`equation579UnorderedPenroseFixedMultiplier_ae_eq_printedPhysicalFactors`
identifies the existing fixed multiplier almost everywhere with
`(-1)^(H1.card + selected.card)` times the exact selected-close product and
the exact allowed printed-far product.  The selected set, forbidden set,
allowed set, signs, and finite-product multiplicities are unchanged.  Empty
selected or allowed carriers are included through their ordinary unit
products; no positive dimension or positive particle-number premise is
inserted.

The almost-everywhere qualifier cannot be strengthened pointwise by this
route.  The multiplier contains the Boolean complement of the non-strict
close event, which is zero at exact contact, whereas the paper's printed
non-strict far indicator is one there.  Positive epsilon makes each fixed
contact sphere null, and finiteness transports that equality through the
allowed product.  Thus the contact seam is closed at exactly AE/integral
strength, not by silently choosing a pointwise branch.

The paper writes spatial variables `x` on printed page 54 and phase variables
`z` on printed page 55.  Lean consistently takes the position projection of
the full `PaperConfiguration`; this is an explicit implementation
interpretation and does not resolve the source notation ambiguity.  The
unordered-pair convention, noncanonical edge order, internal threshold, and
literal finite selection range also remain implementation choices.

This checkpoint does not identify the factors with
`Molecule.initialLinkFactor`, choose the paper's `L2`, prove that all forests
occur or eliminate isolated vertices, construct the external, cross, or
tensor factors of (5.79), identify its unsubscripted `H` with `H0` or `H1`,
or form the signed sums over outputs and retained subsets.  It proves no
individual cumulant identity, Proposition 5.18 estimate, layer-zero analytic
bound, smallness threshold, zero-time result, Main conclusion, or Theorem 1.
The next non-tautological frontier is a fixed-output/signed-cumulant consumer
that combines these physical factors with the remaining literal carriers
without inferring termwise facts from an aggregate equality.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579UnorderedPenrosePhysicalFactors.lean`
has SHA-256
`abd029cac141b7b5b571d7036676ca68e2ada6f8f28111336286cfb2a183e0b1`,
285 lines, and 13183 bytes.  It has three direct imports, four public
declarations, and seven private implementation declarations; only the four
public names are registered.

## The concrete selected-close product now has its weighted scalar majorant

Equation (5.72) on printed page 54 assigns value `1` on the non-strict near
branch and the weighted scalar
`initialLinkFarFactor d epsilon = Real.rpow epsilon (initialLinkUpsilon d)` on the
non-strict far branch.  The concrete physical-factor checkpoint above had
specialized the selected product in (5.77)--(5.79), but had no theorem
comparing that zero-one close product with the weighted equation-(5.72)
factor.  The new
`Proposition518Equation579UnorderedPenroseWeightedSelectedFactor` checkpoint
closes exactly that scalar-product seam.

For a literal `H1`, one certified output of the concrete unordered
specification, and an independently chosen deterministic contact convention
on each member of the exact selected-edge subtype,
`equation579UnorderedPenroseSelectedCloseProduct_ae_le_weightedSelectedFactor`
proves almost everywhere that the selected non-strict close-indicator product
is at most the product of `initialLinkDistanceFactor` on the same selected
edges.  `Finset.prod_attach` supplies the exact finset/subtype reindexing, so
edge multiplicities and the selected carrier are unchanged.

The proof first uses the `.near` equality convention.  Its scalar bound is
pointwise: the close indicator and weighted factor are both `1` on the near
branch, while outside the close event the indicator is zero and positivity of
the far factor suffices.  Positive epsilon then makes all deterministic
contact conventions agree almost everywhere, and finiteness transports that
equality to the selected product.  The final theorem is therefore valid for
every supplied convention but remains AE, not pointwise, at contact.

The exact quantifier order is `{d s}`, `H1`, the concrete certified output,
the per-selected-edge boundary function, epsilon, and `0 < epsilon`.  Empty
selected carriers, formal dimension zero, and zero particle number remain
included.  No `epsilon < 1`, nonoverlap, dimension, positive-particle-number,
measurability, or integration premise is inserted, and the far factor is not
asserted to be at most one.

This historicalizes only the former absence of a weighted consumer for the
concrete selected close product.  The right side is not
`Molecule.initialLinkFactor`: no molecule data, well-formed raw link carrier,
normalized labeling, link-to-selected-edge equivalence, or configuration
transport is constructed.  The paper's `x` versus `z` position notation and
its choice of unordered pairs or `L2` also remain unresolved.

The theorem does not include the allowed-far factors or complete multiplier,
retain the sign, tensor, external, cross, or ambient factors, choose `H` or
`H0`, or sum over outputs or retained subsets.  It proves no fixed signed
summand, individual cumulant identity, Proposition 5.18 bound, `B0` estimate,
epsilon threshold, zero-time estimate, Main conclusion, or Theorem 1.  A
genuine next consumer must either bridge the selected subtype to the actual
molecule initial-link carrier or combine this scalar majorant with all
remaining fixed-summand factors without silently making that identification.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579UnorderedPenroseWeightedSelectedFactor.lean`
has SHA-256
`0bfb8860bdfe178bfe618fef0452446ba9d5e45d850175f62cc3860890c8868e`,
244 lines, and 11591 bytes.  It has two direct imports, one public theorem,
and five private implementation theorems; only the public name is registered.

## The concrete weighted selected factor now feeds the two-carrier magnitude

The preceding checkpoint froze the equation-(5.72) weighted majorant for the
concrete selected close product, but at that point it was not yet combined
with the tensor, external, or ambient objects around equation (5.79).  The new
`Proposition518Equation579ConcreteWeightedTensorConsumer` checkpoint closes
that magnitude-level consumer seam for one certified concrete unordered
output.

`grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_weightedSelected_mul_ambient`
instantiates the existing two-carrier magnitude series with the concrete
possible-edge finset, concrete specification, certified output, and physical
non-strict close event.  It first uses the explicit equation-(3.16) premise
to represent the `f^A(0)` tensor, retains the complete external and ambient
coverage series, and then applies the selected-factor theorem almost
everywhere.

The resulting right side is the product of three unchanged objects: the
initial-density tensor on an arbitrary literal carrier `H`, `ENNReal.ofReal`
of the weighted equation-(5.72) product on the exact selected-edge subtype
over `H1`, and the external/ambient coverage series on `H1`.
`parameters : Proposition325Parameters` supplies `parameters.epsilon`, while
`data : Proposition325Dependencies d parameters` supplies the initial
density; the dependent index keeps them in one compatible parameter slice.
The explicit inputs are `h316`, the
independent subsets `H` and `H1`, the concrete certified output, a boundary
choice for every selected edge, and positivity of that same epsilon.

The conclusion remains almost everywhere in the full paper configuration.
It includes empty tensor and selected carriers and adds no `epsilon < 1`,
dimension, positive-particle-number, nonoverlap, measurability, or integration
premise.  Neither the initial-density tensor nor the weighted selected product
is bounded by one or discarded.

This historicalizes only the former absence of a common magnitude consumer.
The theorem retains `H` independent of `H1` and does not choose or construct
`H0`.  Its weighted selected subtype is still not a
`Molecule.initialLinkFactor`: there is no molecule datum, raw link carrier,
normalized labeling, edge equivalence, or paper-to-molecule configuration
transport.  The page-54 `x` versus page-55 `z` interpretation remains the
existing position projection, not a resolved source identity.

The inherited series uses the absolute value of the fixed multiplier, and
the sharp majorant drops the allowed-edge factors before applying the
weighted selected bound.  Consequently this checkpoint does not consume the
printed-far AE identity, retain the sign or a cancellation, or construct a
signed equation-(5.79) summand.  It does not select paper `L2`, prove all
forests occur or remove isolated vertices, restrict the external factor to
`H0`, sum over outputs or retained subsets, identify an individual cumulant,
infer a termwise fact from the layer-zero aggregate, prove Proposition 5.18
or `B0`, derive a threshold or zero-time rate, or prove Theorem 1.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579ConcreteWeightedTensorConsumer.lean`
has SHA-256
`820b776b425a14d3dad4c76242af1c884036e28342c6985c38db59a8d190ae68`,
154 lines, and 8021 bytes.  It has two direct imports, one public theorem, and
no private declaration; the public name is registered.

## The selected Penrose carrier now has a conditional molecule-link bridge

The `Proposition518Equation579UnorderedPenroseMoleculeInitialLinkSubcarrier`
checkpoint isolates the finite-carrier step used between the weighted
relation (5.72) on printed page 54, the selected forest product in
(5.77)--(5.79) on page 55, and the final scalar comparison in (5.82) on page
56.  It does not choose the paper's carriers.  Instead it records exactly the
representation data that a later caller must construct.

`Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge` packages a
finite subset of the links of a supplied well-formed `MoleculeData`, an
equivalence from the selected edges of one certified concrete unordered
Penrose output to that subset, a map from paper configurations to the
molecule configuration space, and equality of every transported selected
distance.  The public exact-factor theorem then rewrites the complete
`Molecule.initialLinkFactor` as the product on the complementary links times
the selected weighted product transported through that equivalence.

The second public theorem assumes `0 < epsilon`, `epsilon <= 1`, and that the
complementary link set has cardinality at most `|H1|`.  Almost everywhere in
the paper configuration, it bounds
`epsilon ^ (initialLinkUpsilon d * |H1|)` times the selected non-strict close
product by the complete molecule initial-link factor.  The scalar is
essential: the theorem does not justify replacing the bare weighted product
in the preceding concrete tensor consumer by the complete factor.

This historicalizes the former absence of a typed molecule-subcarrier
interface and conditional factorization theorem.  It does not construct the
molecule, well-formedness proof, normalized labeling, bridge, configuration
map, distance equalities, or complementary-cardinality proof.  In particular
it does not identify the selected links with paper `L2`, the complement with
paper `L1`, or their union with a complete paper `L`; choose `H` or `H0`; or
prove the support, no-isolated, singleton, or all-forest assertions.  The
configuration map has no asserted measurability or measure-preserving
property.  Contact remains an AE seam, and the paper's page-54 `x` versus
page-55 `z` notation remains a representation boundary.

No allowed-far product, sign, retained tensor, external, cross, or ambient
factor is assembled.  There is no output or retained-subset sum, individual
cumulant identity, printed estimate (5.81), Proposition 5.18 proof, `B0`
consequence, epsilon threshold, zero-time bound, Main endpoint, or Theorem 1.
Empty selected and complementary carriers are retained only when the explicit
premises admit them.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579UnorderedPenroseMoleculeInitialLinkSubcarrier.lean`
has SHA-256
`f745edeff424faf95c0c668ff0b3bfcb9b1c066bc65bfd6d23ad05f0e5cf9409`,
280 lines, and 13925 bytes.  It has two direct imports, three public
declarations, and three private implementation theorems; exactly the three
public names are registered.

## The ambient scalar and selected product now feed one molecule factor

The `Proposition518Equation579ConcreteTensorMoleculeInitialLinkConsumer`
checkpoint composes the conditional fixed-output boundaries from Proposition
3.25 equation (3.16), printed page 34, equation (5.72) on page 54, the selected
close factor in equation (5.77) on page 55, and the last scalar absorption in
equation (5.82) on page 56.

`grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_ambient_le_rpow`
starts from the sharp two-carrier magnitude bound.  A supplied pointwise
`hambient` bounds the complete external/ambient coverage series by
`ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d * |H1|))`.
The molecule-subcarrier AE theorem then absorbs that exact scalar times the
same selected close product into an actual complete
`Molecule.initialLinkFactor`.  The conclusion retains the initial-density
tensor on independent `H` and the full molecule factor and removes the
ambient series from the right side without bounding either retained factor by
one.

The dependency order is part of the result.  The complete equation-(3.16)
premise and independent `H`, `H1` precede the pointwise ambient bound; only
then come the certified output, implicit molecule/well-formedness/labeling,
the explicit subcarrier bridge, link-boundary convention, and complement-card
bound.  Positivity and `epsilon < 1` are taken from the same
`Proposition325Parameters`, while the initial density is supplied by
`Proposition325Dependencies d parameters`.  No second epsilon or density is
introduced.

This historicalizes only the conditional scalar-composition seam.
`hambient`, the equation-(3.16) premise, molecule, bridge, distance transport,
and remaining-cardinality witness are not constructed.  In particular, this
low-level Estimates theorem does not import or apply the Main fixed-scale
ambient threshold.  The external expression still depends on the full paper
configuration inside the `hambient` premise.  The tensor carrier `H` remains
independent of `H1` and any `H0`; no `L1`, `L2`, support union, map
measurability, pointwise contact statement, forest, no-isolated, singleton,
or all-output claim is added.

The inherited object is an absolute-value magnitude series whose allowed-far
factor and sign were already dropped by the sharp majorant.  Hence the result
does not recover cancellation, construct a signed equation-(5.79) summand,
sum over outputs or retained subsets, identify an individual cumulant, infer
a termwise fact from an aggregate, prove printed (5.81), Proposition 5.18,
`B0`, an epsilon threshold, a zero-time bound, a Main endpoint, or Theorem 1.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579ConcreteTensorMoleculeInitialLinkConsumer.lean`
has SHA-256
`7fc3a2386ad01acb961f266420e3c04f065d21243aa0a3a5209029a4f9fda8af`,
183 lines, and 9495 bytes.  It has two direct imports, one public theorem, and
no private declaration; the public name is registered.

## The logarithmic ambient threshold now reaches the molecule consumer

The
`Proposition518Equation579ConcreteTensorMoleculeLogRangeThreshold`
checkpoint composes the logarithmic-range Main ambient endpoint with the
conditional tensor-to-molecule consumer above.  Its source map combines
Definition 1.6(3), equation (1.32) on printed page 14, Proposition 3.25
equation (3.16) on printed page 34, equation (5.72) on printed page 54, the
fixed-output factors in equations (5.77)--(5.79) on printed page 55, and the
last scalar absorption in equation (5.82) on printed page 56.  Equation
(5.80) is only inherited provenance for the existing ambient estimate; this
wrapper does not prove a new candidate relaxation or pointwise equation
(5.80).

Natural `d` and `L`, real `beta` and `B0`, and `2 <= d`, `0 < beta`, and
`0 <= B0` precede one positive `epsilon0`.  After that threshold come a
compatible `Proposition325Parameters`, the exact equality
`parameters.L = L`, and the comparison using the same
`parameters.epsilon`.  The dependent data, class enumeration, integral
realization, and complete equation-(3.16) premise also remain later inputs.
Only then come `s`, the exact logarithmic-range premise
`(s : Real) <= |Real.log parameters.epsilon|`, independent literal carriers
`H` and `H1`, the gradient predicate, `LatticeBallsCover d`, and the concrete
initial-data assumptions using exactly `data.initialOneParticleDensity`.
The certified output, molecule representation, subcarrier bridge, boundary
convention, and complementary-link cardinality proof are later still.

There is no explicit configuration quantified before the threshold.  Once
the common later analytic data are fixed, the inherited ambient endpoint is
abstracted over every `z : PaperConfiguration d s`; that uniform pointwise
bound is then supplied to the conditional Estimates theorem before the later
output and molecule bridge are consumed.  The conclusion is the same
almost-everywhere comparison of the unscaled concrete magnitude series with
the initial-density product on `H` times the actual complete
`Molecule.initialLinkFactor`.  No second epsilon or density is introduced,
and no explicit `H1.card <= parameters.A 0` premise remains.

This historicalizes the project-level absence of a Main consumer for the
ambient premise.  The preceding Estimates theorem still correctly does not
import Main or prove that premise itself.  The new wrapper does not construct
the parameter record, logarithmic-range witness, equation-(3.16) premise,
gradient input, lattice cover, initial-data package, certified output,
molecule, bridge, distance transport, boundary convention, or
complement-cardinality witness.  The current lattice-cover construction is
still available only through dimension four.

The tensor carrier `H` remains independent of `H1` and any paper `H0`; no
`L1`, `L2`, support union, no-isolated, singleton, all-forest, or
configuration-map regularity statement is obtained.  Contact remains only
almost everywhere, and the printed `x`/`z` ambiguity is not resolved.  The
route is a nonnegative magnitude majorant whose sign and allowed-far factors
were already discarded.  It proves no signed equation (5.79), cancellation,
output or retained-subset sum, individual cumulant identity, printed equation
(5.81), Proposition 5.18, zero-time estimate, allowed-dependency theorem, or
Theorem 1.

The reviewed source
`Boltzmann/Main/Proposition518Equation579ConcreteTensorMoleculeLogRangeThreshold.lean`
has SHA-256
`5a8cfbd3fb5e3447f7c0f9a59acb92def9bc1ad8f2bda926c862105d22ad192f`,
133 lines, and 7433 bytes.  It has two direct imports, one public theorem, and
no private declaration; the public name is registered.

## The remaining molecule links now have a forest-carrier bound

The
`Proposition518Equation579MoleculeRemainingForestCarrier`
checkpoint isolates the last finite-carrier step between equation (5.77) on
printed page 55 and the final paragraph after equation (5.82) on printed page
56.  The paper's `L2` is a forest on the complement of `H1`; at the last step
it chooses a separate forest `L1` with vertex carrier `H1`, puts
`L = L1 union L2`, and compares the complete weighted link product with
`epsilon^(upsilon*|H1|)` times the `L2` product.

`remainingInitialLinks_card_le_H1_of_forestRealization` starts from the
already explicit selected molecule subcarrier.  A caller supplies a finite
undirected multigraph `L1` on the literal subtype of labels in `H1`, a proof
that `L1` is a forest, and an equivalence from the remaining molecule-link
subtype to the edge-identity type of `L1`.  The rooted-forest equivalence
injects those edges into the vertices, giving exactly
`(linkFinset \ selectedLinks).card <= H1.card`.

`rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_forestRealization`
then feeds that derived cardinality fact to the existing selected-subcarrier
theorem.  It keeps the supplied all-link boundary convention, `0 < epsilon`,
and `epsilon <= 1`, and its conclusion is exactly the existing AE comparison
of `epsilon^(upsilon*|H1|)` times the concrete selected-close product with the
actual complete `Molecule.initialLinkFactor`.  No positive dimension,
positive particle number, or nonempty carrier premise is inserted.

This historicalizes the project-level absence of a paper-shaped route to the
numeric remaining-cardinality premise, but not the representation boundary
itself.  The forest, its edge type and forest proof, and the carrier
equivalence are supplied rather than constructed.  That equivalence is only
a bijection of finite edge identities: it transports no endpoints, labels,
distances, boundary choices, or factors.  The selected implementation
subcarrier is not thereby identified with the paper's `L2`, and neither
`L1 union L2` nor a complete paper `L` is constructed.

Foresthood does not prove `p(L1) = H1`, a support union equal to `H0`, a
no-isolated result, or a singleton resolution.  In the singleton case it
instead forces the forest edge carrier, and hence the equivalent remaining
molecule-link carrier, to be empty.  Contact remains only almost everywhere,
and no configuration-map measurability follows.  The existing concrete
tensor consumer and Main logarithmic-range endpoint retain their original raw
`hremaining` signatures; no downstream API is silently changed.

No sign, allowed-far factor, tensor, external, cross, ambient, output sum,
retained-subset sum, individual cumulant, integral, printed equation (5.81),
Proposition 5.18, `B0` estimate, epsilon threshold, zero-time statement, Main
endpoint, or Theorem 1 is proved.  A genuine next carrier milestone must
construct the molecule bridge together with this `L1` realization and relate
it physically to `L2` and the complete union, rather than merely restate the
conditional cardinality theorem.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579MoleculeRemainingForestCarrier.lean`
has SHA-256
`2d22bbcc33c152b79138f219424335648826214a66170c72a9bdaa6dfc8744c6`,
136 lines, and 7038 bytes.  It has two direct imports, two public theorems,
and no private declaration; exactly the public names are registered.

## The remaining molecule links now carry their actual endpoints

The
`Proposition518Equation579MoleculeRemainingEndpointForest`
checkpoint refines the preceding abstract remaining-forest boundary using the
same paper context: equation (5.77) on printed page 55 supplies the selected
forest `L2`, while the paragraph after equation (5.82) on printed page 56
chooses a separate forest `L1` on `H1` and uses
`L = L1 union L2`.  This is an implementation representation of the proposed
`L1`, not a claim that the paper selected this representation.

`equation579MoleculeRemainingIncidentLineFinset` and its exact subtype
`Equation579MoleculeRemainingIncidentLine` collect precisely the actual
molecule lines incident to links outside the selected subcarrier.
`equation579MoleculeRemainingLinkLineEndpoints` restricts each literal
`linkLines` pair to that support.  The explicit bridge
`equation579MoleculeRemainingLinkLineEndpoints_map_subtypeVal` proves that
forgetting the support proofs recovers the original endpoint pair exactly.
Thus the representation does not replace molecule endpoints by an arbitrary
finite carrier.

Given an injective map of that incident support into the literal `H1` label
subtype, `equation579MoleculeRemainingInitialLinkGraph` forms a finite
undirected multigraph whose edge identities are definitionally the actual
remaining links and whose endpoints are the embedded actual endpoint pairs.
Parallel-edge multiplicity is retained.  The structure
`Equation579MoleculeRemainingEndpointForestRealization` packages only that
embedding and an `IsForest` proof for this graph.  From it,
`remainingInitialLinks_card_le_H1_of_endpointForest` derives the exact
complement-cardinality bound, and
`rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_endpointForest`
feeds the same fact into the existing AE molecule-factor comparison for an
explicit boundary convention and exactly `0 < epsilon <= 1`.

This historicalizes the earlier need to supply an arbitrary edge type and a
separate equivalence from remaining links to it.  The earlier generic
forest-carrier source and its public APIs remain unchanged.  The new caller
still supplies the selected-subcarrier bridge, the incident-line embedding,
and foresthood; none is constructed.  The embedding is not required to be
surjective, so no equality of the incident support with `H1`, no
`p(L1) = H1`, and no no-isolated statement follows.  For empty or singleton
`H1`, a realization forces the remaining edge carrier to be empty rather
than resolving the paper's support issue.

The constructed graph is not identified with a paper-selected `L1`, and no
`L1 union L2`, `H0`, molecule, normalized labeling, configuration map,
boundary convention, or selected bridge is produced.  Contact remains AE.
No sign, allowed-far factor, retained tensor, external/cross/ambient factor,
signed equation (5.79), output or retained-subset sum, integral, individual
cumulant, printed equation (5.81), Proposition 5.18, `B0` estimate, epsilon
threshold, zero-time result, Main endpoint, or Theorem 1 is proved.  Existing
tensor and Main endpoints retain their raw remaining-cardinality binders.
The next genuine representation step must construct the support embedding
and forest proof and relate the resulting graph to the concrete `L2` and
complete paper union.

The reviewed source
`Boltzmann/Estimates/Proposition518Equation579MoleculeRemainingEndpointForest.lean`
has SHA-256
`550ef3046c7d368cef8b5c448d90601b07d37929d4debf981b53e4e61ce0eb99`,
234 lines, and 12310 bytes.  It has one direct import, eight public
declarations, and one private implementation theorem; exactly the public
names are registered.

## The primitive spatial-density boundary now gives an all-dimensional close-union estimate

The intended spatial control in equations (1.16) and (1.29) can now be used
without first passing through the existing `B0`/`Bol` and lattice-cover API.
`lintegral_initialCloseUnion_le_of_aeSpatialDensityBound` starts from a
caller-supplied `AESpatialDensityBound f rho` and measurability of `f`.  In
every positive dimension it bounds the mass of the union of closed
epsilon-neighborhoods of a finite anchor family by

```text
card(H) * rho * volume(B_d(0, epsilon)).
```

The exact Lean expression is
`(H.card : ENNReal) * (rho * ((ENNReal.ofReal epsilon)^d *
euclideanBallVolumeConstant d))`.  Closed balls preserve the non-strict
contact convention used by the corrected local-mass route on printed
pages 55--56.  The spatial-density premise is almost everywhere in the
position variable, which is sufficient because that variable is integrated.

`exists_pos_initialCloseUnion_lintegral_le_rpow_of_A_zero_of_aeSpatialDensityBound_fixedScales`
then fixes `d`, `L`, and an explicitly finite `rho : ENNReal` with
`rho ≠ ⊤` before choosing one positive `epsilon0`.  A later compatible
parameter block, measurable density with the caller-supplied
`AESpatialDensityBound f rho`, finite set satisfying
`H.card ≤ parameters.A 0`, and anchor map yield the corrected
`epsilon^(d - 1/2)` bound.  The proof uses the exact layer-zero logarithmic
cap and absorbs its fixed power of `|log epsilon|` into the geometric
`epsilon^d` mass.  The theorem is valid for every fixed `2 ≤ d`; it makes no
all-dimensional lattice-cover construction.

This is a new primitive conditional API.  It does not derive the spatial
density bound from `B0`, a `Bol` hypothesis, or the concrete Main initial-data
package.  It also does not prove finiteness of `rho` or measurability of `f`,
remove `LatticeBallsCover` from any existing Main consumer, or connect the
result to the zero-time capstones.  No gradient premise is consumed.  The
result is the corrected close-union auxiliary needed in the route from (5.79)
toward (5.81), not the comparison printed in (5.81) and not Proposition 5.18.

The frozen source
`Boltzmann/Estimates/Proposition518InitialCloseUnionSpatialDensity.lean` has
SHA-256
`7578887b0f2b60a882bf2228b3ffc7fa3475d99522384b3896f3715c589edf6d`,
208 lines, and 9272 bytes.  It has two direct imports, two public theorems,
and three private theorems; exactly the two public names are registered.

## The corrected candidate now has an all-dimensional supplied-density variant

`exists_pos_equation580PaperCandidateIntegral_le_correctedLocalFactorCardinalitySum_of_aeSpatialDensityBound_fixedScales`
feeds the primitive spatial-density close-union estimate into the existing
cardinality-slice majorant for the integrated equation-(5.80) candidate.  It
specializes the abstract anchors to the retained positions of the supplied
paper configuration and replaces every selected local-mass factor by the
corrected `epsilon^(d - 1/2)` bound in the finite cardinality sum.

Natural `d` and `L` and a finite `rho : ENNReal` with `rho ≠ ⊤` are fixed
before one positive `epsilon0`.  The compatible parameter block, its same
epsilon comparison, tail cardinality `n`, retained subset and
`H1.1.card ≤ parameters.A 0` proof, full paper configuration, one-particle
probability density, and explicit
`AESpatialDensityBound (fun w ↦ f0 w) rho` all follow the threshold.  The
probability-density object supplies the measurability proof used internally;
there is no separate public measurability binder.

The finite range and cutoff are unchanged, so `n = 0`, `H1 = empty`, and an
admissible `m = 0` slice remain represented.  The earlier B0 theorem
`exists_pos_equation580PaperCandidateIntegral_le_correctedLocalFactorCardinalitySum_fixedScales`
is unchanged.  The new parallel API removes `beta`, `B0`, the gradient
predicate, concrete initial-data package, and `LatticeBallsCover` only by
requiring the caller to supply the finite AE spatial-density boundary
directly.  It derives none of those inputs and constructs no all-dimensional
cover.

This is still the corrected integrated candidate majorant between (5.80) and
the intended local step near (5.81), not the false comparison printed as
(5.81).  It does not identify the candidate with the complete signed (5.79)
integrand, assemble the remaining particle-number series or (5.82), construct
a Penrose or molecule forest, identify the tensor carrier or `f^A(0)`, prove
an individual cumulant, Proposition 5.18, a zero-time estimate, or Theorem 1.

The frozen source
`Boltzmann/Main/Proposition518Equation581CorrectedCandidateSpatialDensity.lean`
has SHA-256
`95b41a15539ae9b8dfbf80c432e728abdb009bea6272b8472729ef0a7a526bdd`,
157 lines, and 7517 bytes.  It has two direct imports, one public theorem, and
no private declaration; exactly the public name is registered.

## The nonempty corrected candidate series now has a supplied-density threshold

`exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_nonempty_of_aeSpatialDensityBound_fixedScales`
combines the all-dimensional corrected candidate-slice theorem with the
existing nonempty factorial-tail threshold.  It chooses the minimum of the
local and tail thresholds, obtains one complete aggregate cardinality
inequality `hC n` for every outer particle number, and passes that aggregate
through the established nonnegative grand-canonical series assembly.  No
aggregate estimate is reversed into termwise estimates, and the outer
`n = 0` sector remains in the infinite sum.

Natural `d` and `L` and a finite `rho : ENNReal` with `rho ≠ ⊤` precede the
single positive threshold.  Later come the compatible parameter block and
its same epsilon comparison, retained subset with
`H1.1.card ≤ parameters.A 0` and `1 ≤ H1.1.card`, full paper configuration,
one-particle probability density, and explicit
`AESpatialDensityBound (fun w ↦ f0 w) rho`.  The conclusion bounds the
complete grand-canonical weighted equation-(5.80) candidate series by
`ENNReal.ofReal (epsilon^(initialLinkUpsilon d * H1.1.card))`.

The strict positive-cardinality premise is inherited from the factorial-tail
endpoint.  Thus the outer `n = 0` term is retained, but `H1 = empty` and its
separate exact candidate normalization remain outside this theorem.  The
older B0/gradient/initial-data/`LatticeBallsCover` nonempty threshold and the
existing all-subsets theorem are unchanged.  This all-dimensional variant
instead assumes the finite AE spatial-density boundary directly and does not
derive it from `Bol`, `B0`, a cover, or the Main initial-data package.

This remains a corrected nonempty candidate-series endpoint.  It does not
repair the false comparison printed as (5.81), identify the candidate with
the complete signed expression in (5.79), construct or identify the paper
carriers, forest, tensor, or `f^A(0)`, prove an individual cumulant,
Proposition 5.18, a zero-time correlation estimate, or Theorem 1.  It neither
closes the empty retained-set branch nor merges this threshold with the other
paper thresholds.

The frozen source
`Boltzmann/Main/Proposition518Equation582CorrectedCandidateSpatialDensityThreshold.lean`
has SHA-256
`cbecef3835e040e85258e60969ca725170e54cca3ed2f20fea20683a912cd803`,
145 lines, and 7617 bytes.  It has three direct imports, one public theorem,
and no private declaration; exactly the public name is registered.

## The supplied-density candidate series now covers every retained subset

`exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_aeSpatialDensityBound_fixedScales`
reuses exactly the positive threshold from the nonempty supplied-density
endpoint and splits on `H1.1.Nonempty`.  The nonempty branch invokes that
endpoint.  In the empty branch, the exact candidate normalization makes the
complete grand-canonical weighted equation-(5.80) candidate series equal to
one, while `H1.1.card = 0` makes the target power equal to one.  No additional
minimum or threshold is introduced.

Natural `d` and `L` and a finite `rho : ENNReal` with `rho ≠ ⊤` remain fixed
before the single positive `epsilon0`.  The compatible parameter block, its
same layer and epsilon comparisons, every retained subset satisfying the
`A 0` cap, full paper configuration, one-particle probability density, and
explicit `AESpatialDensityBound (fun w ↦ f0 w) rho` remain later inputs.
The probability-density object supplies measurability.  The theorem derives
no density boundary from `Bol`, `B0`, a cover, or Main initial data.

The exact empty normalization retains the outer `n = 0` sector, so the new
endpoint covers all capped `H1` without a positive-cardinality premise.  It
does not change the older B0/gradient/initial-data/`LatticeBallsCover`
all-subsets theorem or any later consumer.  The empty case bypasses rather
than repairs the false literal `k = 0` factorial-tail step near (5.82).

This remains a corrected candidate-series bound.  It does not validate
printed (5.81), identify the candidate with the full signed (5.79) term,
prove the complete printed (5.82) route, construct a forest, tensor, or
cumulant, prove Proposition 5.18, establish the zero-time correlation bound,
or conclude Theorem 1.

The frozen source
`Boltzmann/Main/Proposition518Equation582CorrectedCandidateSpatialDensityAllSubsets.lean`
has SHA-256
`872d106717e1330d7f34839100525603d251897f932912e791ad0b6d5f564715`,
100 lines, and 4914 bytes.  It has two direct imports, one public theorem, and
no private declaration; exactly the public name is registered.

## The ambient coverage threshold now has a supplied-density variant

`exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_aeSpatialDensityBound_fixedScales`
composes the proved ambient external-and-cross coverage inequality with the
all-subsets supplied-density candidate threshold.  The left side retains both
external zero-one factors and the retained-to-tail coverage product evaluated
on the full paper configuration `z`; none is dropped or silently restricted
to an `H0` carrier.

Natural `d` and `L` and a finite `rho : ENNReal` with `rho ≠ ⊤` are fixed
before the single positive `epsilon0`.  Later come compatible parameters with
the same layer and epsilon comparisons, every retained subset satisfying the
`A 0` cap, a full paper configuration, a one-particle probability density,
and the explicit `AESpatialDensityBound (fun w ↦ f0 w) rho`.  No `beta`,
`B0`, gradient predicate, initial-data package, or `LatticeBallsCover` is a
binder of the new theorem.

The retained subset may be empty because that case is inherited from the
exact all-subsets candidate normalization; the outer grand-canonical `n = 0`
sector remains represented.  The earlier B0/gradient/initial-data/cover
ambient threshold, its log-range wrapper, and later consumers are unchanged.
The new theorem derives no finite spatial-density boundary from those older
inputs.

This is an ambient candidate estimate, not an identification with the full
signed expression in (5.79).  It validates neither printed (5.81) nor the
full printed (5.82), repairs no contact convention, selects no `H0`, and
constructs no Penrose forest, tensor representation, sign, cancellation, or
cumulant.  Proposition 5.18, the zero-time correlation bound, and Theorem 1
remain unproved.

The frozen source
`Boltzmann/Main/Proposition518Equation579AmbientCoverageSpatialDensityThreshold.lean`
has SHA-256
`58aae9d019026673f1ed17f60cabf140d031fcc84e6fde6c31ca750773ec8ec7`,
83 lines, and 4080 bytes.  It has two direct imports, one public theorem, and
no private declaration; exactly the public name is registered.

## The supplied-density ambient threshold now accepts the logarithmic range

`exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales`
reuses exactly the threshold from the capped supplied-density ambient theorem
and applies `paperLabelSubset_card_le_A_zero_of_cast_le_log`.  The later upper
range `(s : Real) ≤ |Real.log parameters.epsilon|` therefore replaces the
explicit public premise `H1.1.card ≤ parameters.A 0`.  The bridge uses the
exact terminal natural-cap specification and introduces no floor or rounding
convention.

Natural `d` and `L` and finite `rho : ENNReal` with `rho ≠ ⊤` remain fixed
before the one positive `epsilon0`.  Later come compatible parameters, the
same layer and epsilon comparisons, the logarithmic range proof, arbitrary
retained subset, full paper configuration, one-particle probability density,
and explicit `AESpatialDensityBound (fun w ↦ f0 w) rho`.  No lower bound
`1 ≤ s` is assumed.

The full-configuration external and cross coverage factors remain unchanged.
The empty retained subset and outer grand-canonical `n = 0` sector are
inherited from the all-subsets supplied-density endpoint.  The old
B0/gradient/initial-data/cover log-range theorem, the capped supplied-density
ambient theorem, and every downstream signature are unchanged.

This remains an ambient candidate boundary.  It validates neither printed
(5.81) nor full printed (5.82), repairs no contact convention, identifies no
full signed (5.79) expression, selects no `H0`, and constructs no forest,
tensor representation, sign, cancellation, or cumulant.  Proposition 5.18,
the zero-time correlation bound, and Theorem 1 remain unproved.

The frozen source
`Boltzmann/Main/Proposition518Equation579AmbientCoverageSpatialDensityLogRangeThreshold.lean`
has SHA-256
`ee0dd3e08783ccfce1a5eaaf976da1a3e4053e1a18e6ac7ab8bad1e895e4338f`,
88 lines, and 4301 bytes.  It has two direct imports, one public theorem, and
no private declaration; exactly the public name is registered.

## The concrete tensor-to-molecule wrapper now uses supplied spatial density

`exists_pos_grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_aeSpatialDensityBound_of_cast_le_log_fixedScales`
turns the supplied-density ambient log-range endpoint into the uniform
full-configuration premise required by the existing concrete
tensor-to-molecule consumer.  The ambient series and final retained tensor
product use exactly `data.initialOneParticleDensity`; there is no independent
public density `f0`.

Natural `d` and `L` and finite `rho : ENNReal` with `rho ≠ ⊤` are fixed
before one positive `epsilon0`.  Later come compatible parameters, dependent
Proposition-3.25 data and equation-(3.16) proof, `s` and its logarithmic-range
proof, independent carriers `H` and `H1`, and
`AESpatialDensityBound (fun w ↦ data.initialOneParticleDensity w) rho`.
The certified output, molecule, well-formed labeling, explicit subcarrier
bridge, boundary convention, and remaining-link cardinality proof remain
later representation inputs.

The conclusion is almost everywhere in the full paper configuration.  It
retains the initial-density product over `H` and one actual complete
`Molecule.initialLinkFactor` supplied by the `H1` bridge.  The old
B0/gradient/initial-data/cover wrapper is unchanged.  The new theorem removes
those binders only by requiring the caller to supply the finite AE boundary;
it derives neither that boundary nor any representation input.

This is a conditional nonnegative magnitude majorant.  It does not recover
the removed sign or allowed-far factors, identify `H` with `H1` or `H0`,
construct `L1`, `L2`, a forest, or a molecule bridge, sum over outputs or
retained subsets, prove full signed (5.79), printed (5.81), full printed
(5.82), an individual cumulant, Proposition 5.18, the zero-time correlation
bound, or Theorem 1.

The frozen source
`Boltzmann/Main/Proposition518Equation579ConcreteTensorMoleculeSpatialDensityLogRangeThreshold.lean`
has SHA-256
`d474b0695ed78feaa344b824b6b93dd64f3c91776300d140b838c5d0e94bea75`,
132 lines, and 7390 bytes.  It has two direct imports, one public theorem, and
no private declaration; exactly the public name is registered.

## The source Maxwellian bound and actual endpoint forest now reach the complete molecule factor

`aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound`
uses the initial condition in the supplied `PaperBoltzmannSolution` to
specialize the essential-supremum Maxwellian estimate (1.16) to time zero.
The normalized initial density is measurable, so velocity integration gives
the exact almost-everywhere spatial-density constant

```text
ENNReal.ofReal A * gaussianMass (2 * beta) d.
```

The factor `2 * beta` is the literal weight in the concrete source-facing
Maxwellian predicate.  The helper needs `0 <= T` only to put time zero in the
closed solution interval.  It does not by itself assert that the Gaussian
constant is finite; that follows in the threshold theorem from `0 < beta`.

`exists_pos_grandCanonicalWeightedEquation579ConcretePenroseTensorCarrierMagnitudeSeries_ae_le_initialDensityProduct_mul_initialLinkFactor_of_endpointForest_of_maxwellianEssSupBound_of_cast_le_log_fixedScales`
fixes natural `d` and `L` and real `beta`, `A`, and `T`, together with
`2 <= d`, `0 < beta`, and `0 <= T`, before one positive epsilon threshold.
After that threshold come compatible Proposition-3.25 parameters, dependent
data and equation-(3.16) realization, one global time-dependent density with
its paper-solution and Maxwellian proofs, and then the logarithmic particle
range, independent carriers `H` and `H1`, certified Penrose output, molecule
representation, boundary convention, and endpoint-forest realization.

The Maxwellian helper removes the former raw `AESpatialDensityBound` premise.
Positive `beta` makes its Gaussian constant finite, so the existing supplied-
density tensor-to-molecule threshold applies.  The endpoint-forest theorem
then derives the former numeric remaining-link cardinality premise from the
supplied embedding and `IsForest` proof for the graph whose edges are the
literal remaining molecule links.  The conclusion keeps the initial-density
product on `H` and one actual complete `Molecule.initialLinkFactor` from the
independent `H1` bridge, almost everywhere in the full paper configuration.

This is an all-dimensional conditional route for every fixed `2 <= d`.  It
uses no `B0`, lattice cover, Proposition A.1, gradient premise, or standing
bound (1.29).  It constructs neither the paper solution and Maxwellian bound
nor the endpoint embedding and forest proof.  In particular it does not
construct or identify a paper-selected `L1`, prove `p(L1) = H1`, obtain a
support surjection or no-isolated statement, or form `L1 union L2` or `H0`.
The previous supplied-density and B0/cover wrappers keep their signatures.

The result is still only a nonnegative almost-everywhere magnitude majorant.
It supplies no sign, allowed-far factor, or cancellation, sums over no outputs
or retained subsets, and proves neither full signed (5.79), the literal
printed (5.81), full printed (5.82), an individual cumulant, Proposition 5.18,
a zero-time correlation bound, nor Theorem 1.

The frozen source
`Boltzmann/Main/Proposition518Equation579ConcreteTensorMoleculeMaxwellianEndpointForestLogRangeThreshold.lean`
has SHA-256
`ba91952b0b5fc7325d393b8851d246ba6a84774afc1549c3087395cc7c52dd8c`,
153 lines, and 8424 bytes.  It has four direct imports, two public theorems,
and no private declaration; exactly the two public names are registered.

## The concrete Penrose physical-factor identity now survives the canonical H0 finite sums

`equation579UnorderedPenroseH0FilteredFixedMultiplierSum` sums over every
literal `H1 : PaperLabelSubset s` and every certified output in the finite
range of the concrete unordered Penrose specification.  It retains a summand
exactly when the existing canonical carrier
`h0Candidate = H1 union p(L2)` equals the supplied `H0`.  The summand contains
the exact Boolean-complement Penrose multiplier and an arbitrary real common
coefficient, so later representation work can preserve all other factors
without altering this finite algebra.

`equation579UnorderedPenroseH0FilteredPrintedPhysicalFactorSum` uses the same
indices, filter, coefficient, and epsilon, but replaces the exact multiplier
by the printed sign, selected non-strict-close product, and allowed
non-strict-far product.  The theorem
`equation579UnorderedPenroseH0FilteredFixedMultiplierSum_ae_eq_printedPhysicalFactorSum`
lifts the existing fixed-output physical-factor equality through both finite
sums.  It remains almost everywhere: the strict Boolean complement of the
close event and the printed non-strict far event disagree at exact contact,
whose finite union is null for positive epsilon.

This records the finite signed Penrose skeleton used in equations
(5.77)--(5.79) on printed page 55.  It does not claim that the paper chose the
unordered implementation or that the concrete selection range enumerates all
paper forests.  The coefficient is not instantiated: no retained tensor,
external factor, tail integrand, sector or real partition normalization is
constructed, and no factor-through-`z_H0`, infinite particle-number sum,
measurability, integrability, or summability result follows.  The tensor
carrier `H` is neither chosen nor identified with `H0` or `H1`.

No `L1`, `L1 union L2`, full-support or no-isolated forest, individual
cumulant identity, or aggregate-to-termwise inference is present.  Thus this
is not the full signed equation (5.79), estimate (5.71), the passage through
(5.80)--(5.82), Proposition 5.18, the zero-time correlation bound, or
Theorem 1.  The spatial-density, Maxwellian, endpoint-forest, and older
`B0`/cover wrappers are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579UnorderedPenroseH0FilteredSignedSum.lean`
has SHA-256
`43dc81bf13649b2b88de22ef0fa31b24aea06c982f378ac0eae9c6ae0fd1b17f`,
187 lines, and 9262 bytes.  It has one direct import, three public
declarations, and no private declaration; exactly the three public names are
registered.

## The Definition-3.20 bottom forest now supplies remainder foresthood

Definition 3.20(1c) on printed page 31 requires the initial-link graph on the
bottom-layer particle lines to be a forest.  The final reduction after
equation (5.82) on printed page 56 uses forest cardinality for the auxiliary
`L1`.  The new bottom-forest reduction connects those facts at the exact
implementation boundary of the actual remaining molecule links.

`equation579MoleculeRemainingEndpointForestRealization_of_bottomInitialLinkForest`
takes the existing selected-link bridge, an explicit injection of the exact
remaining-incident line support into the literal `H1` label subtype, and
`MoleculeData.BottomInitialLinkGraphIsForest`.  It restricts a ranked forest
orientation of the complete bottom initial-link multigraph to links outside
the selected subcarrier and transports the endpoints through the supplied
injection.  The result is the existing
`Equation579MoleculeRemainingEndpointForestRealization` for the literal
remainder-link graph.  Link identities, exact unordered `linkLines`
endpoints, endpoint sharing, loops, and parallel-edge multiplicity are not
collapsed through a simple graph.

`rpow_mul_selectedCloseProduct_ae_le_initialLinkFactor_of_bottomInitialLinkForest`
feeds that realization to the predecessor consumer.  For an explicit
boundary convention and exactly `0 < epsilon <= 1`, it preserves the same
almost-everywhere comparison between the scalar-times-selected-close product
and the actual complete molecule `initialLinkFactor`.

This historicalizes only the former separately supplied foresthood field for
the remainder endpoint graph.  The caller still supplies the line injection
and the bottom-forest proof; the latter is the second component of
`Definition320ClauseC` and does not follow from bare molecule well-formedness.
The module constructs no Definition-3.20 representative or selected-link
bridge.  It does not identify the complete bottom graph or its remainder
restriction with a paper-selected `L1`, and the injection need not be
surjective onto `H1`.  Hence there is no support equality, `p(L1) = H1`,
no-isolated condition, `L1 union L2`, or `H0` construction.

Empty and singleton `H1` remain legal; the supplied injection and forest
force any admissible remainder edges to disappear in the degenerate cases
rather than manufacturing a full-support forest.  Contact remains almost
everywhere.  No tensor carrier choice, sign, allowed-far product, external or
ambient factor, finite signed sum, cumulant identity, full (5.79), printed
(5.81), full printed (5.82), Proposition 5.18, epsilon threshold, zero-time
estimate, or Theorem 1 follows.  The endpoint-forest, abstract forest-carrier,
spatial-density, Maxwellian, and `B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579MoleculeRemainingBottomForestReduction.lean`
has SHA-256
`ad97f21d7f194938db56887f68ef0e06bd8e21d1dde3e30abdd3ba69ab70a523`,
413 lines, and 20239 bytes.  It has two direct imports, two public
declarations, and fifteen private implementation declarations; exactly the
two public names are registered.

## The layer-zero consumer now targets the exact concrete signed H0 sum

`Proposition518Equation579ConcreteSignedCumulantRepresentation` replaces the
former free signed-expression seam by one exact conditional target.  For
each `1 <= s <= parameters.A 0` and every literal `H0`, it requires the actual
layer-zero cumulant to agree almost everywhere with
`equation579UnorderedPenroseH0FilteredFixedMultiplierSum`.  The same
`parameters.epsilon` is used in every term.  The remaining real coefficient
is still explicit and keeps its complete `s`, `H0`, `H1`, certified-output,
and ambient-configuration dependence.

`proposition518LayerZeroConcreteSignedEquation579Expansion` inserts those
fixed concrete sums into the finite equation-(3.15) aggregate.  The theorem
`proposition518LayerZeroConcreteSignedEquation579Expansion_ae_eq_cumulantExpansion`
lifts the supplied individual identities through that finite sum.  Its proof
uses only the termwise-to-aggregate direction; no individual cumulant formula
is inferred from equality of aggregate expressions.

`Proposition518LayerZeroConcreteSignedEquation579ExpansionBound` states the
existing equation-(1.18) analytic obligation on this concrete aggregate.
The final theorem identifies that obligation with
`InitialSeriesZeroTimeCorrelationBound`, conditional on dimension
compatibility, the initial-law and flow representations, equations (3.15)
and (3.18), the layer-zero exact/truncated match, and the new concrete
termwise representation.  It closes a theorem-facing representation target,
not any of those premises or either analytic bound.

The source mapping is the exact initial series (1.11), printed page 5, and
the zero-time bound (1.18), printed page 6; the finite cumulant expansion and
zero-layer error clause (3.15)/(3.18), printed page 34; and the canonical-`H0`
regrouping and signed sum (5.78)/(5.79), printed page 55.  The concrete unordered representation,
non-strict contact convention, and almost-everywhere strength remain
unchanged.  The new module does not itself invoke the upstream printed-
physical-factor contact theorem; almost-everywhere strength is supplied by
the individual representation premise and then preserved.

The coefficient is not constructed from a retained tensor, external factors,
tail integral, sector normalization, or a finite real partition factor.  The
printed tensor `H` is not selected or equated with `H0` or `H1`, and the full
ambient coefficient is not proved to factor through the restriction to
`H0`.  There is no infinite particle-number sum, coefficient measurability,
integrability, or summability theorem.  The finite concrete selection range
is not proved to enumerate every paper forest, and no `L1`, `L1 union L2`,
support equality, or no-isolated result is constructed.

The existing `ENNReal.ofReal` around the complete real aggregate is retained
and can clip a negative standalone value; its use is justified here only
under the conditional bridge to the nonnegative initial series.  Full signed
(5.79), estimate (5.71), printed (5.81), full printed (5.82), the individual
cumulant representation, Proposition 5.18, the missing `B0` estimate, the
zero-time bound, and Theorem 1 remain open.  Earlier signed-sum,
bottom-forest, spatial-density, Maxwellian, and `B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Main/Proposition518Equation579ConcreteSignedH0CumulantBoundary.lean`
has SHA-256
`0ee5da8476863027bdb70bf14a6677c5630c5e5e87eaca477b4adb26ff1da71e`,
263 lines, and 13351 bytes.  It has two direct imports, five public
declarations, and no private declaration; exactly the five public names are
registered.

## One fixed-particle-number equation-(5.79) coefficient is now honest over Real

`equation579FixedNTailCoverageIntegral` now names the literal fixed-`n` tail
integral from the page-55 coefficient.  It integrates the retained-to-tail
coverage indicator times the normalized product initial density over the
exact nonoverlap domain.  The implementation proves internally that this
native `ENNReal` integral is at most one and finite.  The public theorem
`equation579FixedNTailCoverageIntegral_toReal_eq_integral` therefore identifies
its `toReal` value with a genuine ordinary real integral for each fixed full
ambient configuration.

`equation579FixedNRealGrandCanonicalWeight` transports the complete native
product

```text
Z⁻¹ * inverseFactorial n * boltzmannGradActivity d epsilon ^ n
```

to `Real` once, rather than separately clipping real factors.  Its equality
theorem displays the real inverse partition function, factorial, and activity
power.  Positive epsilon supplies the native finiteness used by the complete
coefficient certificate.

`equation579FixedNRealCoefficient` combines that weight with the
`f^A(0)` tensor on a still-independent carrier `H`, both external
nonoverlap factors packaged by `equation579PaperExternalIndicator` on `H1`,
and the exact tail integral.  The coefficient retains the full paper
configuration and has no certified-output argument: it is definitionally the
common coefficient in the Penrose sum.  It also has no `H0` argument.

Under the existing equation-(3.16) premise,
`equation579FixedNRealCoefficient_nonnegative` shows that every sign must come
from a later Penrose multiplier, while
`ofReal_equation579FixedNRealCoefficient` recovers the complete native tensor,
normalization, external factor, and tail integral without clipping.  This
historicalizes the previous frontier only at one fixed particle number.  The
generic canonical-`H0` algebra and the Main cumulant boundary are unchanged;
a downstream theorem must still eta-expand this coefficient across `H0` and
certified outputs and prove the actual per-`H0` cumulant representation.

The direct paper source is (5.74)--(5.79), printed page 55.  Proposition 5.18
and its target (5.70)--(5.72), printed page 54, remain unproved, as do the
coverage comparison (5.80) on page 55 and the subsequent (5.81)--(5.82) steps
on page 56.  Equation (3.16), printed page 34, is only a retained premise for
the tensor rewrite and no-clipping certificates.

The real-integral theorem is for fixed ambient `z`; it supplies no joint
ambient measurability, coefficient integrability, or summability.  No theorem
forms the infinite `n`-sum, exchanges a sum and integral, performs partition
cancellation, or explicitly rewrites the activity power to the literal real
epsilon exponent.  The tail integrand is not exported as the printed
`f^A(0)` tensor.

The module does not choose `H`, identify it with `H0` or `H1`, or factor its
ambient expression through `z_H0`.  It constructs no `H0`-filtered signed
sum, individual cumulant identity, paper `L1`, complete `L1 union L2`, support
equality, or no-isolated forest, and it does not prove that the concrete
selection range contains all paper forests.  Thus it proves neither full
signed (5.79), estimate (5.71), printed (5.81), full printed (5.82),
Proposition 5.18, the missing `B0` estimate, a zero-time bound, nor Theorem 1.
Earlier signed-sum, concrete cumulant-boundary, bottom-forest,
spatial-density, Maxwellian, and `B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579FixedNRealCoefficient.lean`
has SHA-256
`6af3dd9f297f9556393b7e778ef66f90c536fd2b6f1eee9a1635a9aca6d55d47`,
498 lines, and 22867 bytes.  It has two direct imports, seven public
declarations, and thirteen private implementation declarations; exactly the
seven public names are registered.

## The fixed-particle-number real coefficients are now pointwise summable

The new summability module historicalizes the former absence of an infinite
particle-number sum only for a fixed independent tensor carrier `H`, retained
carrier `H1`, and full ambient configuration `z`, under the existing
equation-(3.16) premise.

`equation579FixedNRealCoefficient_le_factorialMajorant` bounds the exact real
coefficient in sector `n` by the product of the initial-density tensor, real
inverse partition factor, complete real external indicator, and
`activity^n / n!`.  The private coverage estimate used here is obtained from
the unit bound on the literal retained-to-tail indicator and normalization of
the product initial density.

`summable_equation579FixedNRealCoefficient` compares this sequence with the
ordinary exponential series.  The theorem
`ofReal_tsum_equation579FixedNRealCoefficient` then uses termwise
nonnegativity and the predecessor's no-clipping identity to prove exactly

```text
ENNReal.ofReal (tsum_n fixedNRealCoefficient)
  = initial-density tensor(H)
      * grandCanonicalWeightedEquation579PaperExternalCoverageSeries(H1,z).
```

`tsum_equation579FixedNRealCoefficient_eq_toReal_ambientSeries` is the exact
real companion, taking `toReal` only after the complete native product is
formed.  Finally,
`tsum_equation579FixedNRealCoefficient_le_expMajorant` retains the tensor,
inverse partition factor, external indicator, and the explicit real
exponential of the project-native activity.

The direct source is the fixed-sector, normalization, tail-integral, and
common-coefficient calculation (5.74)--(5.79) on printed page 55.  The
Proposition-5.18 targets (5.70)--(5.72) on printed page 54 remain destination
statements, while (5.80) on page 55 and (5.81)--(5.82) on page 56 remain
downstream.  Equation (3.16), printed page 34, remains a premise rather than
a new result.

This checkpoint performs countable-sum algebra on already defined fixed-
sector integrals; it does not exchange the particle-number sum with an
integral.  It supplies no ambient or joint measurability, integrability,
dominated convergence, or uniform bound.  The tensor carrier `H` is still
independent of `H0` and `H1`, and the ambient expression is not proved to
factor through `z_H0`.

No canonical-`H0` signed-sum insertion, individual cumulant identity,
all-paper-forest representation, paper `L1`, full-support/no-isolated result,
full signed (5.79), estimate (5.71), (5.80), printed (5.81), full printed
(5.82), Proposition 5.18, `B0` estimate, zero-time bound, or Theorem 1 follows.
Earlier fixed-sector, signed-H0, concrete cumulant-boundary, bottom-forest,
spatial-density, Maxwellian, and `B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579FixedNRealCoefficientSummability.lean`
has SHA-256
`26262197ea62ff54d4617398565320334848b5b80e1644f90895a910ec9d45c7`,
414 lines, and 19038 bytes.  It has one direct import, five public theorems,
and three private implementation theorems; exactly the five public names are
registered.

## The particle-number sum now enters the canonical H0 algebra

`equation579H0FilteredFixedNRealCoefficientSum` inserts the honest fixed-`n`
real coefficient into the already frozen canonical-`H0` finite Penrose sum.
For every retained carrier and certified output it uses the same
`parameters.epsilon`, the exact Boolean multiplier, and the coefficient as a
constant-in-output family.  The independent tensor carrier `H` and the full
ambient configuration remain explicit.

`summable_equation579H0FilteredFixedNRealCoefficientSum` proves pointwise
summability over `n` under equation (3.16).  Its proof first uses the existing
fixed-`H1` coefficient summability, then preserves it through multiplication
by each fixed real Penrose multiplier and through the two finite sums over
`H1` and certified outputs.

`equation579AmbientSeriesRealCoefficient` is the `toReal` of the complete
native initial-density tensor on `H` times the ambient external-coverage
series on `H1`.  The exact and printed canonical-`H0` sums formed from this
coefficient are named by `equation579H0FilteredAmbientSeriesSum` and
`equation579H0FilteredAmbientSeriesPrintedSum`.

The theorem
`tsum_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum`
commutes the absolutely convergent particle-number series with the two finite
sums and gives a pointwise equality with the exact ambient-series sum.  The
final theorem replaces the Boolean multiplier by the printed selected-close
and allowed-far factors almost everywhere.  Contact is the only reason this
last equality is AE rather than pointwise.

This historicalizes only the previous absence of an `n`-summed coefficient
inside the concrete canonical-`H0` algebra.  The source map is the fixed-
sector and normalization series, Penrose expansion, canonical-`H0`
regrouping, and signed expression in (5.74)--(5.79) on printed page 55.
Equations (5.70)--(5.72) on printed page 54 remain target estimates, while
(5.80) on page 55 and (5.81)--(5.82) on page 56 remain downstream.

All series statements are pointwise in the full ambient configuration.  No
ambient or joint measurability, coefficient integrability, dominated
convergence, or sum--integral interchange is proved.  The theorem does not
choose `H`, identify it with `H0` or `H1`, or prove factorization through
`z_H0`.  It neither exposes the literal real epsilon exponent nor rewrites
the tail integrand to printed `f^A(0)` notation.

There is no identification with every paper forest, paper `L1`, complete
`L1 union L2`, support or no-isolated theorem, individual cumulant formula,
finite `H0` cumulant aggregate, full signed (5.79), estimate (5.71), (5.80),
printed (5.81), full printed (5.82), Proposition 5.18, `B0` estimate,
zero-time bound, or Theorem 1.  Earlier coefficient, signed-H0,
cumulant-boundary, bottom-forest, spatial-density, Maxwellian, and
`B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579H0FilteredRealCoefficientSeries.lean`
has SHA-256
`ee33353b5a465bfd191a61654f7e40bc4d4ff124bbbe85cf5e7a390e3a9ef7df`,
352 lines, and 16136 bytes.  It has two direct imports, seven public
declarations, and six private implementation theorems; exactly the seven
public names are registered.

## Fixed-n coefficients and their particle-number sum are ambient measurable

`measurable_equation579FixedNTailCoverageIntegral` proves that the exact
native retained-tail integral is measurable as a function of the complete
ambient configuration.  Internally, the implementation first proves joint
measurability in the ambient and tail configurations, retaining the literal
paper tail labels through `equation580TailLabelEquivFin`, and then applies
parameter-integral measurability.

Under the existing equation-(3.16) premise,
`measurable_equation579FixedNRealCoefficient` rewrites the `f^A(0)` tensor to
the initial-density tensor and proves measurability of the full real
fixed-sector coefficient.  It retains the independent tensor carrier `H`,
retained carrier `H1`, fixed particle number, complete external indicator,
fixed normalization, and native tail integral.

`measurable_tsum_equation579FixedNRealCoefficient` closes the corresponding
pointwise particle-number measurability seam by applying measurable countable
summation.  This theorem does not itself prove convergence; the separate
pointwise Summability module supplies that result.  It also does not exchange
the particle-number series with an ambient integral.

The direct source map is equation (3.16), printed page 34, and the fixed-
sector tail, normalization, and common-coefficient displays (5.74)--(5.79),
printed page 55.  This historicalizes the former lack of full-ambient
measurability, including the privately established joint integrand theorem.
Ambient integrability, dominated convergence, a uniform integrable majorant,
and sum--integral interchange remain open.

No theorem varies epsilon or the carriers measurably.  The carrier `H` is
not chosen or identified with `H0` or `H1`, and the coefficient is not proved
to factor through `z_H0`.  The module provides no ambient measurability result
for the canonical-`H0` exact or printed signed sums, no individual cumulant
identity, and no all-paper-forest, `L1`, `L1 union L2`, support, or no-isolated
construction.  It does not invoke the physical-factor contact theorem or
export the literal real epsilon exponent or printed `f^A(0)` tail integrand.

Thus full signed (5.79), estimate (5.71), (5.80), printed (5.81), full printed
(5.82), Proposition 5.18, the `B0` estimate, a zero-time bound, and Theorem 1
remain unproved.  Earlier coefficient, summability, canonical-`H0`, cumulant,
forest, spatial-density, Maxwellian, and `B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579FixedNAmbientMeasurability.lean`
has SHA-256
`83092fed966f904584c08398a97073a98b9f89daf6269130bfebd980c33f2944`,
279 lines, and 12034 bytes.  It has one direct import, three public theorems,
and nine private implementation declarations; exactly the three public names
are registered.

## The fixed-n coefficient series now crosses one ambient integral boundary

The generic theorem
`integrable_tsum_equation579FixedNRealCoefficient_of_tensor` combines the
existing full-ambient measurability and pointwise exponential majorant with an
explicit integrability premise for the initial-density tensor on `H`.  It
proves that the complete real particle-number coefficient `tsum` is integrable
over `PaperConfiguration d s` while keeping `H` and `H1` independent.

`hasSum_integral_equation579FixedNRealCoefficient_of_tensor` uses the same
premise to dominate every fixed-`n` coefficient by the tensor times the
inverse partition factor and factorial-activity sequence.  The summed
majorant is the tensor times the corresponding real exponential.  Dominated
convergence then gives the exact `HasSum` from the fixed-sector ambient
integrals to the ambient integral of the pointwise `tsum`.

The two full-carrier theorems replace that generic analytic premise by the
explicit equality `H.1 = paperParticleLabelSet s`.  The product of the
normalized one-particle density over every ambient label is integrable after
the one-based paper configuration is reindexed measure-preservingly to the
ordinary configuration.  Probability normalization therefore supplies the
generic premise in precisely this case.

This historicalizes the previous lack of coefficient integrability and
ambient integral--`tsum` interchange only under those two visible routes.
For a proper `H`, the tensor does not weight the complementary velocity
coordinates, whose volume is infinite in positive dimension.  No
unconditional proper-carrier integrability result is claimed or derived.

The source map is the fixed-sector coefficient and particle-number expansion
in (5.74)--(5.79), printed page 55.  Those paper equations hold `z_s` fixed
while integrating the tail variables.  The new integration over the full
ambient `z` is a separate analytic boundary; the theorem neither identifies
it with a printed integral nor interchanges it with the internal tail
integral.

The full-carrier premise does not choose the independent carrier printed as
`H` in (5.79), equate it with `H0` or `H1`, or prove factorization through
`z_H0`.  There is no integration theorem for the canonical-`H0` exact or
printed signed sum, no contact-factor transport under the integral, no
individual cumulant, and no all-paper-forest, `L1`, `L1 union L2`, support,
or no-isolated construction.  The ambient integrals are not evaluated and no
partition factor is cancelled.

Thus all of signed (5.79), estimate (5.71), (5.80), printed (5.81), full
printed (5.82), Proposition 5.18, the `B0` estimate, a zero-time bound, and
Theorem 1 remain unproved.  Earlier coefficient, measurability, summability,
canonical-`H0`, cumulant, forest, spatial-density, Maxwellian, and
`B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579FixedNAmbientIntegralTsum.lean`
has SHA-256
`1bdf9541802645048644a7d79b9c8304896df8c16a3c6be7846eca541ff065ad`,
372 lines, and 17384 bytes.  It has two direct imports, four public theorems,
and six private implementation declarations; exactly the four public names
are registered.

## The canonical H0 series now crosses the ambient integral boundary

`integrable_equation579H0FilteredFixedNRealCoefficientSum_of_full` proves
integrability of one exact fixed-`n` canonical-`H0` sum over the full ambient
paper configuration.  Its finite algebra runs over every retained carrier
`H1` and certified concrete Penrose output whose canonical candidate is the
fixed target `H0`.  Exact Boolean multipliers are measurable and bounded by
one, so the finite sums preserve integrability of the full-carrier
coefficient.

`integrable_equation579H0FilteredAmbientSeriesSum_of_full` proves the same
boundary for the exact particle-number-assembled ambient coefficient.
`integrable_equation579H0FilteredAmbientSeriesPrintedSum_of_full` separately
proves integrability of the printed sign, selected-close, and allowed-far
aggregate.  The printed proof constructs measurable bounded physical factors
directly; it does not infer measurability or integrability solely from an AE
identity.

The two final theorems integrate the particle-number series.  Both use the
same exact Boolean fixed-`n` H0-filtered sums as their `HasSum` terms.  The
first limit is the integral of the exact ambient-series sum, obtained from the
pointwise exact series theorem.  The second limit is the integral of the
printed aggregate.  Only this final integrand is changed, using the existing
AE contact-boundary theorem and `integral_congr_ae`; the resulting scalar
`HasSum` is exact.

This historicalizes the previous absence of ambient integration for the
canonical-`H0` finite algebra.  It does not create a printed fixed-`n`
sequence, infer a termwise or pointwise exact-to-printed identity, or export
an AE convergence theorem.  The raw pointwise-`tsum` integrability and raw
ambient-integral `HasSum` used by dominated convergence remain private.

Every public theorem retains equation (3.16), an arbitrary target `H0`, and
the visible full-carrier equality `H.1 = paperParticleLabelSet s`.  The tensor
carrier `H` is not identified with `H0` or an internally summed `H1`.  No
generic `htensor` or proper-`H` theorem is added; complementary velocities
still lack density decay in the intended positive-dimensional setting.

The source map is (5.74)--(5.79), printed page 55.  The paper keeps `z_s`
fixed and integrates only tail variables, whereas this checkpoint adds a
separate subsequent integral over full ambient `z`.  It neither identifies
that integral with a printed display nor interchanges it with the internal
tail integral.  No ambient integral is evaluated and no partition factor is
cancelled.

There is no factorization through `z_H0`, outer sum over `H0`, individual
cumulant identity, all-paper-forest representation, paper `L1`, complete
`L1 union L2`, support equality, or no-isolated theorem.  All of signed
(5.79), estimate (5.71), (5.80), printed (5.81), full printed (5.82),
Proposition 5.18, the `B0` estimate, a zero-time bound, and Theorem 1 remain
unproved.  Earlier coefficient, ambient, cumulant, forest, spatial-density,
Maxwellian, and `B0`/cover APIs are unchanged.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579H0FilteredAmbientIntegralTsum.lean`
has SHA-256
`ef7ab34225c6e6d12f11129c0eb353065416beb097f2ab95cc864885cea1ca4c`,
736 lines, and 34381 bytes.  It has two direct imports, five public theorems,
and seventeen private implementation declarations; exactly the five public
names are registered.

## The actual ambient coefficient reaches a conditional full-tensor cumulant boundary

`Proposition518Equation579FullTensorAmbientSeriesCumulantRepresentation`
specializes the former arbitrary coefficient seam to the actual
`equation579AmbientSeriesRealCoefficient`, with its tensor carrier fixed
definitionally to the full paper-label set `[s]`.  It remains a strong input:
for every `1 <= s <= parameters.A 0` and every `H0`, it assumes that the
restricted actual initial cumulant is almost everywhere the exact
canonical-`H0` ambient-series sum.

The new layer-zero expansion is the finite sum over `H0` of the existing
tensor complement times that exact ambient-series expression.  Under the
supplied representation, it is almost everywhere the existing layer-zero
cumulant expansion.  This is a termwise-to-aggregate transport theorem; it
does not recover individual identities from an aggregate statement.

Under equation (3.16), the exact fixed-`n` ambient integrals for a fixed `H0`
now have the actual cumulant integral as their `HasSum` limit.  Full-carrier
integrability comes from the predecessor theorem.  No outer `H0` sum is taken
through that analytic limit, and the tensor-complement-weighted aggregate is
not integrated by this theorem.

The final equivalence instantiates the existing concrete Main boundary with
the actual ambient coefficient and full tensor carrier.  It retains the
dimension, initial-law, original-flow, equations-(3.15)/(3.18), layer-zero
truncation, and strong representation premises.  It proves equivalence with
the specialized expansion bound, not the zero-time bound or expansion bound
itself.

This advances the conditional composition but does not discharge its central
representation seam.  The cumulant factors through `z_H0`; the full-ambient
right side is only assumed AE equal to it.  The full carrier is a Lean
implementation choice rather than the printed paper's identification of
`H`, and no equality `H = H0` or `H = H1` follows.

There is no printed fixed-`n` series, pointwise contact identity, outer
analytic `H0` sum, all-paper-forest equivalence, paper `L1`, complete
`L1 union L2`, support equality, or no-isolated theorem.  The existing
`ENNReal.ofReal` clipping caveat remains.  Thus all of unconditional signed
(5.79), estimate (5.71), (5.80), printed (5.81), full printed (5.82),
Proposition 5.18, the `B0` estimate, the zero-time bound itself, and Theorem 1
remain open.

The paper source map is equation (1.11), printed p.5; equation (1.18), p.6;
equations (3.15), (3.16), and the zero-layer clause of (3.18), p.34; and
equations (5.74)--(5.79), p.55.  The latter still fix `z_s` while integrating
tail variables; the full ambient integral is a separate Lean analytic seam.

The frozen source
`Boltzmann/Main/Proposition518Equation579FullTensorAmbientSeriesCumulantBoundary.lean`
has SHA-256
`878754a16f2c5ae763f4dc83b9dbfb14b4ddd10df2a0e1d89f6103539ce6a5e0`,
238 lines, and 11878 bytes.  It has two direct imports, six public declarations,
and three private implementation declarations; exactly the six public names
are registered.

## The canonical-H0 ambient sum exposes its tensor-factor obstruction

`equation579TensorRealFactor` isolates the real initial-density tensor for an
arbitrary explicit carrier `H`.  `equation579AmbientCoverageResidual` retains
the original external-coverage series, exact Penrose multiplier, canonical
`H0` filter, and the same `parameters.epsilon`, but removes the common tensor
from the finite signed sum.

`equation579AmbientSeriesSum_eq_tensorFactor_mul_residual` proves the exact
pointwise product decomposition for independent `H` and `H0`.  The result is
finite-sum algebra: it does not specialize the unsubscripted paper carrier,
change any external factor, or infer a termwise fact from the aggregate
identity.

`not_factorsThrough_equation579AmbientSeriesSum_of_witnesses` records the
precise obstruction to the missing locality seam.  If two supplied ambient
configurations have the same restriction to `H0`, equal nonzero residuals,
and different tensor factors, then this fixed canonical sum does not factor
through `restrictPaperConfiguration H0`.  No existence of such witnesses is
asserted for an arbitrary density, and no universal non-factorization theorem
is claimed.

The source map is equations (5.74)--(5.79), printed page 55.  In particular,
the regrouping `H0 = H1 union p(L2)` does not remove the tensor carrier or the
external factor comparing `H1` with the full complement `[s] \ H1`.  The
first line of (5.82), printed page 56, still retains that full-complement
factor.  Thus the new theorem diagnoses the strong representation premise in
the current Main boundary; it does not discharge it.

There is no identification `H = [s]`, `H = H0`, or `H = H1`, no proof that a
residual or complete Penrose multiplier sum is `H0`-local, and no replacement
by a relative-complement coefficient.  No individual cumulant representation,
all-paper-forest equivalence, paper `L1`, complete `L1 union L2`, support, or
no-isolated theorem follows.  Full signed (5.79), estimate (5.71), (5.80),
printed (5.81), full printed (5.82), Proposition 5.18, the `B0` estimate, the
zero-time bound, and Theorem 1 remain open.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579H0FactorThroughObstruction.lean`
has SHA-256
`b813ea14758b357dac37a3108583e5361ea5d7a1e0346fb3ed36efaeacde9c82`,
134 lines, and 5756 bytes.  Its sole direct import is
`Boltzmann.Estimates.Proposition518Equation579H0FilteredRealCoefficientSeries`.
It has four public declarations and no private declaration; exactly the four
public names are registered in source order.

## The equation-(5.79) external factor now has an exact H0 split and a local majorant

For every certified output whose canonical candidate is `H0`,
`equation579H1_subset_H0_of_h0Candidate_eq` proves the exact carrier inclusion
`H1.1 subset H0.1`.  This follows from the existing candidate identity
`H0 = H1 union p(L2)` and does not identify the two carriers.

Under that visible inclusion, the original paper external indicator splits
exactly into two zero-one factors.  The first combines retained-pairwise
nonoverlap with retained-to-`H0 \ H1` separation and depends only on the
restricted configuration.  The second records retained-to-`[s] \ H0`
separation on the full ambient configuration.  The exact split theorem keeps
both factors.  Only after proving the outside factor is at most one does
`equation579PaperExternalIndicator_le_h0Restricted` drop it and obtain a
pointwise upper bound.

The new restricted grand-canonical coverage series deliberately uses this
larger local factor.  It preserves the partition inverse, inverse factorial,
Boltzmann--Grad activity, literal tail-label carrier and reindexing, tail
nonoverlap domain, retained-to-tail coverage product, product density, and the
same epsilon in every occurrence.

`equation579H0LocalAmbientSeriesRealCoefficient` keeps an independent tensor
carrier `H` with the explicit proof `H.1 subset H0.1`.  It assigns zero when
`H1` is not contained in `H0`; the canonical-carrier theorem shows that this
branch removes no term retained by the existing filter.  The full-ambient
coefficient is an explicit lift through `restrictPaperConfiguration H0`, and
its final theorem proves coefficient-level `Function.FactorsThrough` by
construction.

This is an upper-bound implementation boundary, not a new reading of equation
(5.79).  The original indicator equals the restricted factor multiplied by
the outside factor, not the restricted factor alone.  Consequently the new
coefficient is not equal to the original ambient coefficient.  Its locality
does not prove locality of the original full-complement Penrose multiplier or
of the complete filtered signed sum.

There is no cumulant representation or inhabitant, Main import,
aggregate-to-termwise inference, all-paper-forest equivalence, paper `L1`,
complete `L1 union L2`, support equality, or no-isolated theorem.  Full signed
(5.79), estimate (5.71), (5.80), printed (5.81), full printed (5.82),
Proposition 5.18, the `B0` estimate, the zero-time bound, and Theorem 1 remain
open.

The paper source map is equations (5.74)--(5.79), printed page 55, together
with the first line of (5.82), printed page 56, where the full-complement
external factor is still present before it is bounded.

The frozen source
`Boltzmann/Estimates/Proposition518Equation579H0RestrictedCoefficient.lean`
has SHA-256
`05a84bf555addb2a58c959525c52f563e5d5ba97f82b8755e1075eb9536c6da1`,
306 lines, and 13918 bytes.  Its sole direct import is
`Boltzmann.Estimates.Proposition518Equation579H0FactorThroughObstruction`.
It has nine public declarations and two private implementation declarations;
exactly the nine public names are registered in source order.

## The H0-filtered signed ambient sum now has a selected-edge majorant

The new module
`Boltzmann/Estimates/Proposition518Equation579H0RestrictedSelectedMajorant.lean`
continues the restricted-coefficient checkpoint without changing its source
or API.  It first lifts the exact external-factor split to the complete real
ambient coefficient: under the explicit inclusions `H subset H0` and
`H1 subset H0`, the original coefficient is the corrected local coefficient
times the real outside-`H0` cross indicator.  The local coefficient is proved
nonnegative without using equation (3.16).

The new finite majorant keeps all retained subsets, every certified concrete
Penrose output, the exact `h0Candidate = H0` filter, the same epsilon, and the
selected non-strict close product.  For a retained term the existing carrier
theorem supplies `H1 subset H0`.  Two finite triangle inequalities then pass
from the absolute canonical signed sum to a sum of absolute terms.  The
outside-`H0` cross factor is at most one, while a private zero-one lemma bounds
the absolute fixed multiplier by its selected product.  Thus only the
outside cross and allowed factors are dropped.

This is deliberately sharper than the coarse multiplier-by-one bound.  The
selected factor is the part of (5.77) needed later in the route toward the
molecule-link factor in (5.82), so discarding it here would close a weaker but
less useful locality statement.  The present result is pointwise and makes no
positivity assumption on epsilon.

The selected product still reads the full ambient configuration.  The module
therefore does not claim `Function.FactorsThrough` for the selected majorant,
the exact multiplier, or the complete filtered sum.  It consumes no
endpoint-to-`H0` transport, printed-far almost-everywhere identity, contact
boundary result, or weighted molecule-link theorem.  Its left side is the
existing exact ambient-series sum, not a represented cumulant.

The source map is equations (5.74)--(5.79), especially (5.77), on printed
page 55 and the selected-factor route toward (5.82) on printed page 56.  No
(5.80)--(5.81) tail estimate, `L1`, full `L1 union L2`, epsilon-power bound,
all-paper-forest identification, full signed (5.79), full (5.82), estimate
(5.71), Proposition 5.18, zero-time bound, or Theorem 1 follows.

The authoritative source SHA-256 is
`70991939133ad4851b862014d3523e52ebb2b974a7cd055e7d08b1b68f1565f0`;
the file has 335 lines and 15812 bytes.  Its sole direct import is
`Boltzmann.Estimates.Proposition518Equation579H0RestrictedCoefficient`.
There are five public declarations and one private implementation theorem;
exactly the five public names are registered in source order.

## The canonical-H0 selected majorant now has a weighted AE successor

The new module
`Boltzmann/Estimates/Proposition518Equation579H0RestrictedWeightedMajorant.lean`
continues the selected-majorant checkpoint without changing that predecessor's
source or API.  It defines a second finite sum over every literal retained
carrier `H1` and every certified concrete output `F`, with the same canonical
`h0Candidate = H0` filter and the same corrected coefficient.  Its selected
factor is the equation-(5.72) product of `initialLinkDistanceFactor` over the
exact selected-edge subtype.

The equality convention is a dependent caller-supplied family.  It may depend
on `H1`, on the certified output `F`, and on the selected edge itself.  The
independent tensor carrier `H`, the target `H0`, the explicit inclusion
`H subset H0`, the full ambient configuration, and the single
`parameters.epsilon` are unchanged.

For each fixed `H1` and `F`, the existing contact-boundary theorem bounds the
selected non-strict close product almost everywhere by the corresponding
weighted product.  Nested `Finset.eventually_all` combines these finitely many
AE statements before nonnegative multiplication and the two finite sums are
applied.  The direction is termwise-to-finite-aggregate only.  Composing this
result with the predecessor's pointwise absolute majorant gives an AE bound
for the exact canonical ambient-series sum.

This advances the factors in (5.72), (5.77), and (5.79) toward the weighted
structure used around (5.82).  It does not construct molecule data, a selected
subcarrier, normalized line labels, an endpoint-forest realization, or any
configuration-map distance compatibility.  The weighted product still reads
the full ambient configuration and no `H0` locality is claimed.  No epsilon
power, tail estimate (5.80)--(5.81), complete (5.82), paper `L1`, cumulant
identity, Proposition 5.18, zero-time bound, or Theorem 1 follows.

The authoritative source SHA-256 is
`4526e590043158951ca4a0901781e1ce53431af3000a572b802196cec1616dac`;
the file has 229 lines and 10906 bytes.  Its two direct imports are
`Boltzmann.Estimates.Proposition518Equation579H0RestrictedSelectedMajorant`
and
`Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseWeightedSelectedFactor`.
It has four public declarations and no private declaration; exactly the four
public names are registered in source order.

## 2026-08-16: canonical-H0 selected and weighted majorants are pointwise local

The new source
`Boltzmann/Estimates/Proposition518Equation579H0RestrictedMajorantLocality.lean`
extends the weighted-majorant checkpoint without changing any predecessor
source or API.  Its sole direct import is
`Boltzmann.Estimates.Proposition518Equation579H0RestrictedWeightedMajorant`.

For each certified output with the exact `h0Candidate = H0` filter, the first
theorem follows the public selected-edge equivalence into the selected simple
graph, places either endpoint in graph support, transports that fact through
`particleSupport`, and finally rewrites the candidate carrier to `H0`.  The
next definitions attach these endpoint proofs to the unordered pair and
evaluate its distance on a literal `LabelConfiguration d H0.1`.  The ambient
distance is proved exactly equal to that local distance after
`restrictPaperConfiguration H0`.  This is the explicit bridge for Lean's
unordered-edge representation.

The distance equality rewrites every non-strict close event and hence the
complete finite selected-close product.  The product factors through the
restriction map pointwise.  Branchwise use of this equality, together with
the already-local corrected coefficient, proves the same property for
`equation579H0RestrictedSelectedMajorant`, including every false filter branch
and empty selected carrier.

The source also defines the weighted selected product on the local carrier.
It preserves the caller's boundary choice for each literal `H1`, certified
output `F`, and selected edge, and uses the same dimension and epsilon.  The
ambient weighted product has an exact pointwise local rewrite, so the complete
`equation579H0RestrictedWeightedSelectedMajorant` also factors through
restriction to `H0`.  This proof does not use or strengthen the predecessor's
almost-everywhere contact-boundary comparison.

The independent tensor carrier `H` remains related to `H0` only by the visible
`H subset H0` premise.  The endpoint theorem does not assert support
surjectivity, the no-isolated condition, or any equality among `H`, `H0`,
`H1`, and `p(L2)`.  No locality is claimed for allowed edges, the complete
signed multiplier, the original ambient coefficient, or the original
filtered signed sum.  There is no pointwise printed-far replacement at
contact, molecule or endpoint-forest construction, paper `L1`, complete
`L1 union L2`, full signed (5.79), complete (5.82), Proposition 5.18,
zero-time bound, or Theorem 1.

The paper source is the selected factor in (5.77) and its canonical
`H1 union p(L2) = H0` organization before (5.78)--(5.79), printed page 55.
That selected factor remains in the first line of (5.82), printed page 56;
equation (5.72), printed page 54, supplies the weighted factor used in the
route toward the later bound.

The authoritative source SHA-256 is
`9903b4bf06ef0e21058e770ee0981d18318bfb986e93e3226fa39dbf9db86596`;
the file has 388 lines and 18891 bytes.  It has eleven public declarations and
four private implementation declarations.  The two private carrier
abbreviations occur only in the two private close-event helpers; no public
declaration type leaks a private name.  Exactly the eleven public names enter
both registries in source order.

This exact-nine-path checkpoint passed the unique root-owned full verification
and was committed as `886b69d66fc99b3d2ca362bf6866088d2237d47e`.  Its
authoritative counts are 9,401 build jobs, 745 umbrella modules, 746
trust-audited Lean files, a 745-module/1,406-internal-edge DAG, 4,872
axiom-audited declarations, and 7,025 blueprint declarations.

## 2026-08-16: weighted selected factors are absorbed by a molecule factor

The new source
`Boltzmann/Estimates/Proposition518Equation579MoleculeWeightedSelectedFactor.lean`
continues the explicit molecule subcarrier and endpoint-forest boundary.  Its
sole direct import is
`Boltzmann.Estimates.Proposition518Equation579MoleculeRemainingEndpointForest`.

For fixed `H1`, certified output `F`, molecule data, well-formedness proof,
normalized labeling, and an explicit
`Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge`, the first
theorem retains the exact selected-edge subtype and pulls the molecule-link
boundary function back through `bridge.selectedEdgeEquiv`.  The existing
factorization theorem writes the complete molecule initial-link factor as the
product on literal remaining links times this transported weighted selected
product.

Under `0 < epsilon <= 1`, every remaining factor is bounded below by
`epsilon ^ initialLinkUpsilon d`.  If the remaining-link cardinality is at
most `|H1|`, real-power monotonicity and nonnegative multiplication give the
pointwise inequality

```text
epsilon ^ (initialLinkUpsilon d * |H1|) * weightedSelectedFactor <=
  Molecule.initialLinkFactor.
```

The same epsilon occurs in every factor.  The left side reads the full paper
configuration `z`; the right side reads `bridge.configurationMap z`.  The
second theorem consumes a supplied
`Equation579MoleculeRemainingEndpointForestRealization` only through the
existing cardinality theorem, eliminating the raw cardinality premise without
changing the conclusion.

This is a pointwise weighted-factor theorem.  It does not strengthen the
separate non-strict-close-to-weighted comparison beyond almost everywhere.
It does not construct the molecule, labeling, bridge, boundary, endpoint
forest, paper `L1`, `L1 union L2`, or a dependent family over the canonical
`H1,F` finite sum.  No `H0`, corrected coefficient, signed multiplier,
retained tensor, external, cross, ambient, integral, or summability term is
assembled.  Full signed (5.79), complete (5.82), Proposition 5.18, the
zero-time bound, and Theorem 1 remain open.

The source map is equation (5.72), printed page 54; the selected `L2` carrier
from (5.77), printed page 55; and the scalar-times-`1_L2` absorption step in
the final lines around (5.82), printed page 56.  The explicit bridge and
endpoint-forest realization are Lean implementation boundaries.

The authoritative source SHA-256 is
`461ef82a987bdb7af9e6f5a0a136dd1c506ec4b3e4c38fb37691d621abfec6df`;
the file has 214 lines and 10463 bytes.  It has two public theorems and one
private implementation theorem.  Exactly the two public names enter both
registries in source order.

This exact-nine-path working-tree integration descends from clean verified
commit `886b69d66fc99b3d2ca362bf6866088d2237d47e`.  Before the root-owned full
verification, its projected counts are 9,402 build jobs, 746 umbrella modules,
747 trust-audited Lean files, a 746-module/1,407-internal-edge DAG, 4,874
axiom-audited declarations, and 7,027 blueprint declarations.  These figures
remain projections until the staged checkpoint passes the unique full
verification.

## 2026-08-16: aggregate the corrected canonical majorant into molecule factors

The new source
`Boltzmann/Estimates/Proposition518Equation579H0RestrictedMoleculeAggregate.lean`
combines the corrected weighted canonical majorant with the pointwise
weighted-selected-factor absorption theorem.  Its direct imports, in order,
are
`Boltzmann.Estimates.Proposition518Equation579H0RestrictedWeightedMajorant`
and
`Boltzmann.Estimates.Proposition518Equation579MoleculeWeightedSelectedFactor`.

`Equation579RetainedMoleculeTerm` packages the complete explicit data for one
fixed retained carrier `H1` and one certified output `F`: a molecule,
well-formedness, normalized labeling, selected-link bridge, boundary
convention, and endpoint-forest realization.  The dependent family is indexed
by a proof that the concrete `h0Candidate` equals the fixed `H0`, so no family
member is required for a zero filter branch.

`equation579H0RetainedMoleculeBoundary` transports each supplied molecule
boundary through the bridge's selected-edge equivalence.  Its arbitrary
`.near` fallback occurs only on zero branches.  The finite target
`equation579H0RetainedMoleculeInitialLinkFactorSum` keeps the literal outer
sum over every `H1` and inner sum over every certified output, and evaluates
the actual complete molecule factor at `bridge.configurationMap z`.

The pointwise comparison assumes, separately for every `H1 subset H0` and
every local configuration, that the existing corrected real coefficient is
at most

```text
parameters.epsilon ^ (initialLinkUpsilon d * |H1|).
```

For each exact retained branch, the canonical filter supplies
`H1 subset H0`.  Nonnegative multiplication combines that premise with the
weighted selected product, and the endpoint-forest theorem absorbs the
result into the corresponding complete molecule factor.  Two finite-sum
monotonicity steps give the aggregate inequality.  The tensor carrier `H`
remains independent of `H0` behind the explicit premise `H subset H0`, and
the same `parameters.epsilon` appears throughout.

The final theorem composes the pointwise aggregate result with the predecessor
almost-everywhere close-to-weighted majorant.  It therefore bounds the
absolute value of the original exact canonical signed ambient sum almost
everywhere by the supplied finite molecule-factor sum.  Only this contact
boundary comparison introduces the AE qualifier; no aggregate-to-termwise
inference occurs.

The source map is equation (5.72), printed page 54; (5.77) and (5.79), printed
page 55; and the scalar absorption in the final lines around (5.82), printed
page 56.  This checkpoint constructs no molecule family, paper `L1`, or
all-paper-forest equivalence, and it does not prove the coefficient premise,
locality or analytic properties of the target sum, full signed (5.79),
complete (5.82), estimate (5.71), a cumulant representation, Proposition 5.18,
the missing `B0` estimate, the zero-time bound, or Theorem 1.

The authoritative source SHA-256 is
`f05ec27cf3951e3df34c522398b285bb5c94231c89047f078922ea1a802e913e`;
the file has 290 lines and 14265 bytes.  It has five public declarations and
no private declaration.  Exactly the five public names enter both registries
in source order.

This exact-nine-path working-tree integration descends from clean verified
commit `69eae3977dbf92c90482c4c083187e44b31c6d08`.  Before the root-owned full
verification, its projected counts are 9,403 build jobs, 747 umbrella modules,
748 trust-audited Lean files, a 747-module/1,409-internal-edge DAG, 4,879
axiom-audited declarations, and 7,032 blueprint declarations.  These figures
remain projections until the staged checkpoint passes the unique full
verification.

## 2026-08-16: retain the initial-density tensor in the molecule aggregate

The new source
`Boltzmann/Estimates/Proposition518Equation579H0RestrictedTensorMoleculeAggregate.lean`
imports only
`Boltzmann.Estimates.Proposition518Equation579H0RestrictedMoleculeAggregate`.
It provides an alternative to the predecessor's still-existing stronger
premise on the entire corrected real coefficient: a paper-aligned native
bound on only the nonnegative `H0`-restricted coverage series.

`equation579H0LocalTensorRealFactor` keeps the finite product of the native
initial one-particle density over the independent carrier `H`, evaluates it
on a local `H0` configuration through the explicit proof `H subset H0`, and
then transports that complete native `ENNReal` product once by
`ENNReal.toReal`.
`equation579H0TensorMoleculeInitialLinkFactorSum` evaluates this tensor after
`restrictPaperConfiguration H0` and multiplies it by the predecessor's exact
finite sum of actual complete molecule initial-link factors.  The tensor is
not discarded or bounded by one.

For every `H1 subset H0` and local configuration, the analytic hypothesis is
exactly

```text
grandCanonicalWeightedEquation579H0RestrictedCoverageSeries ... <=
  ENNReal.ofReal
    (parameters.epsilon ^ (initialLinkUpsilon d * |H1|)).
```

The dependency record's initial-density finiteness field makes every entry
finite and hence makes the complete finite native product not top, so its one
`toReal` transport does not clip.  The supplied coverage bound separately
makes the coverage series finite.  The local coefficient theorem then retains
the transported tensor product and bounds only the coverage factor by the
real epsilon power.

The aggregate theorem requires both the existing dependent molecule family
and this family of native coverage inequalities.  On each exact retained
branch it applies the tensor-times-coverage estimate, keeps the tensor as a
nonnegative multiplier, and absorbs the same `parameters.epsilon` power and
weighted selected factor into the supplied endpoint-forest molecule factor.
The two literal finite sums then give the pointwise result.  The final theorem
composes it with the predecessor's AE selected-close-to-weighted comparison,
so only the final signed-sum result is almost everywhere.

The source map is equation (5.79), printed page 55, and the retained tensor
times finite molecule-factor expression in (5.82), printed page 56.  Equation
(3.16) is not assumed, so this checkpoint does not identify the native tensor
with the printed `f^A(0)` tensor.  It also does not prove the coverage premise,
construct the dependent molecule family, choose `H = H0`, recover all paper
forests, prove the full signed formula, complete (5.82), a cumulant
representation, Proposition 5.18, the missing `B0` estimate, the zero-time
bound, or Theorem 1.

The authoritative source SHA-256 is
`ca9f0247ec8f114164277d9ab1db2c4a857991ac56d86b904480001d862e9cd4`;
the file has 333 lines and 15977 bytes.  It has five public declarations and
one private implementation theorem.  Exactly the five public names enter
both registries in source order.

This exact-nine-path working-tree integration descends from clean verified
commit `3801268d2259c49aac141330d94533386b4bb36c`.  Before the root-owned full
verification, its projected counts are 9,404 build jobs, 748 umbrella modules,
749 trust-audited Lean files, a 748-module/1,410-internal-edge DAG, 4,884
axiom-audited declarations, and 7,037 blueprint declarations.  These figures
remain projections until the staged checkpoint passes the unique full
verification.

## 2026-08-16: reduce retained molecule families to Definition-3.20 data

The new source
`Boltzmann/Estimates/Proposition518Equation579RetainedMoleculeFamilyReduction.lean`
imports the tensor-retaining aggregate, the bottom-initial-link-forest
reduction, and the Remark-5.13 paper-coordinate module.

For one literal `H1` and certified output `F`, the public source record stores
a labeled molecule, supplied normalized label set, exact subcarrier bridge,
all-link boundary, membership of every actual remainder-incident physical
label in `H1`, and the bottom initial-link forest.  The Clause-C constructor
uses exactly the bottom-forest second conjunct of Definition 3.20(1c), printed
page 31.  Physical-label injectivity and the explicit membership family give
the incident-line injection needed to construct the formerly preassembled
endpoint-forest realization and exact retained molecule term.

The final theorem consumes this source family at every dependent
`H1,F,h0Candidate = H0` branch and the existing native coverage family for
every `H1 subset H0` and local configuration.  It applies the tensor-retaining
aggregate capstone with unchanged `H`, `H0`, density data, molecule factors,
and `parameters.epsilon`.  Only the inherited contact comparison makes the
conclusion almost everywhere.

The construction proves inclusion into `H1`, not support surjectivity,
no-isolated vertices, an all-paper-forest range, or a paper `L1`.  It constructs
no source family, molecule, normalization, bridge, boundary, membership proof,
bottom forest, or coverage inequality.  It identifies neither `H`, `H0`, and
`H1` nor the native tensor with printed `f^A(0)`, and proves no tensor bound by
one, full signed (5.79), complete (5.82), cumulant representation, Proposition
5.18, missing `B0` estimate, zero-time bound, or Theorem 1.

The source map is Definition 3.20(1c), printed page 31; equation (5.79),
printed page 55; and the molecule-factor step around (5.82), printed page 56.
The source SHA-256 is
`2065640075f969c7677a8bbf76f705e8eae7d6da279e7b0a2c0bc55a8562c2dd`;
the file has 216 lines and 10367 bytes, three direct imports, four public
declarations, and two private definitions.  Exactly the four public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `907a67b116786196bb6a11efccdf39e250ff0b34`.  Its projected
counts are 9,405 build jobs, 749 umbrella modules, 750 trust-audited Lean
files, a 749-module/1,413-internal-edge DAG, 4,888 axiom declarations, and
7,041 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: bridge canonical-`H0` coverage to equation (5.80)

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579H0RestrictedCoverageCandidateBridge.lean`
imports only the canonical-`H0` restricted-coefficient module.  That import
already reaches the integrated equation-(5.80) candidate transitively, so the
one direct import is intentionally irredundant.

The public extension fills the complement of `H0` by zero, and the public
restriction theorem proves that every later literal `H1 subset H0` coordinate
is unchanged.  This is an explicit representation section rather than a
configuration-space equivalence.  The final theorem bounds the local native
restricted coverage series by the integrated equation-(5.80) candidate at
that extension.

The proof bounds the local external indicator (retained-pairwise times cross)
by retained-pairwise nonoverlap, uses the exact pointwise candidate theorem,
and then drops the remaining pairwise indicator.  It keeps one epsilon and
density, the partition inverse, factorial/activity weights, tail nonoverlap
domain, product density, and all outer `n`, including `n = 0`.  Empty and
singleton `H1` are handled by the literal definitions without a nonempty
assumption.

The source map is equations (5.79)--(5.80), printed page 55.  This checkpoint
does not compare the local series to the smaller ambient external series,
restore the outside-`H0` factor, prove equation (5.81), derive a spatial-
density threshold, construct molecule/forest data, prove full signed (5.79),
complete (5.82), a cumulant representation, Proposition 5.18, the missing
`B0` estimate, the zero-time bound, or Theorem 1.

The source SHA-256 is
`d36bcfca01c8dc1a35f5f00a967948f25e83de0744fdfc98e980f44ede5c7f86`;
the file has 312 lines and 14901 bytes, one direct import, three public
declarations, and five private declarations.  Exactly the three public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `6d78a12bd38d1d8841dc74acb45dac9687cc0f41`.  Its projected
counts are 9,406 build jobs, 750 umbrella modules, 751 trust-audited Lean
files, a 750-module/1,414-internal-edge DAG, 4,891 axiom declarations, and
7,044 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: close the canonical-`H0` tensor-molecule bound from spatial density

The new Main source
`Boltzmann/Main/Proposition518Equation579H0RestrictedTensorMoleculeSpatialDensityLogRangeThreshold.lean`
imports the canonical-`H0` coverage-candidate bridge, retained-molecule family
reduction, initial-cap range, and all-subsets spatial-density candidate
threshold.  The four imports are irredundant and create no Main/Estimates
cycle.

For fixed `d`, `L`, finite `rho`, and `2 <= d`, the first theorem chooses one
positive threshold before any parameter record, dependency data, particle
number, carrier, or local configuration.  The later upper logarithmic range
puts every retained subset below `A 0`; the explicit extension feeds the
corrected equation-(5.80) candidate threshold.  This proves every required
local native coverage inequality with the same `parameters.epsilon` and
`data.initialOneParticleDensity`.

The second theorem supplies those inequalities to the tensor-retaining
canonical-`H0` aggregate for a dependent retained-term family.  The third
accepts instead the source-facing bottom-forest records from Definition
3.20(1c) and invokes the committed deterministic conversion branchwise.
Both retain independent `H subset H0`, the native density tensor, actual
complete molecule factors, and the inherited AE qualifier.  No aggregate
inequality is reversed.

The all-subsets input preserves empty/singleton retained carriers and the
outer `n = 0` sector.  This module derives neither the finite spatial-density
bound nor any retained source family.  It proves no printed (5.81), equation-
(3.16) density identification, tensor bound by one, full signed (5.79),
complete (5.82), cumulant representation, Proposition 5.18, missing `B0`
estimate, zero-time bound, or Theorem 1.

The source SHA-256 is
`01e333cf3bf9e002ba1cbdb334b18076ba81dcbdbb5d1780392ee12d614b766b`;
the file has 190 lines and 9989 bytes, four imports, three public theorems,
and no private declaration.  Exactly the three public names enter both
registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `4e08dad98490b4a9d3f6151f4068c17529f39204`.  Its projected
counts are 9,407 build jobs, 751 umbrella modules, 752 trust-audited Lean
files, a 751-module/1,418-internal-edge DAG, 4,894 axiom declarations, and
7,047 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: specialize the canonical-`H0` tensor to literal `f^A(0)`

The new Main source
`Boltzmann/Main/Proposition518Equation579H0TensorFAZeroSpecialization.lean`
imports only the canonical-`H0` spatial-density/log-range capstone.  It names
the literal real product of `data.fA 0` over `H0`, proves the exact
equation-(3.16) bridge from the native local tensor, and specializes the
source-facing bottom-forest capstone to the explicit choice `H = H0`.

The native tensor continues to form the complete finite `ENNReal` product
first and apply one `ENNReal.toReal` to that product.  The bridge uses
`ENNReal.toReal_prod` only in the proof and then rewrites each resulting entry
with `initialOneParticleDensity_toReal_eq_fA_zero`.  It therefore reaches the
literal real `f^A(0)` product without redefining the native tensor as a
product of independently converted entries.

The capstone passes `H0`, `H0`, and the identity inclusion to the inherited
theorem.  This is a visible specialization, not an inference from the
Penrose support equation.  Fixed `d`, `L`, finite `rho`, and their side
conditions remain before the threshold; parameter and equation-(3.16) data,
the logarithmic range, `H0`, the bottom-forest sources, and the spatial-
density premise remain later.  Empty `H0` is included and both tensor sides
are the empty product `1`.

The source map is equation (3.16), printed page 34; equation (5.79), printed
page 55; and the explicit `H0` carrier in equation (5.82), printed page 56.
This checkpoint does not prove that the paper's unsubscripted `H` equals
`H0`, construct equation (3.16) or any source family, bound the tensor by one,
validate printed (5.81), identify the corrected series with the actual
cumulant, or prove full signed (5.79), complete (5.82), a cumulant
representation, Proposition 5.18, the missing `B0` estimate, zero-time bound,
or Theorem 1.

The source SHA-256 is
`a998830cd1f74013b9301c73bd2ec273db103b4bea71adc48f63b07a8835f175`;
the file has 142 lines and 7211 bytes, one direct import, three public
declarations, and no private declaration.  Exactly the three public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `135f49c606d871aa6aff491530db7453bd1ab894`.  Its projected
counts are 9,408 build jobs, 752 umbrella modules, 753 trust-audited Lean
files, a 752-module/1,419-internal-edge DAG, 4,897 axiom declarations, and
7,050 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: consume nonempty canonical-`H0` bounds at the actual cumulant

The new Main source
`Boltzmann/Main/Proposition518Equation579H0FAZeroCumulantMagnitudeConsumer.lean`
introduces an explicit representation proposition at one target `H0`.  It is
definitionally the conjunction of `H0.1.Nonempty` and the AE equality between
the actual restricted initial cumulant and the corrected ambient series with
both tensor and target carriers equal to that same `H0`.  This premise is not
derived from equation (3.15) or any aggregate equality.

The source-facing individual threshold now transfers the frozen canonical-
`H0` `f^A(0)` tensor-molecule estimate across that exact representation.  For
fixed `d`, `L`, and finite primitive density constant `rho`, one epsilon
threshold works for every later equation-(3.16) realization, nonempty
logarithmic sector, represented target, dependent bottom-forest source family,
and concrete spatial-density premise.  The conclusion is an AE bound for the
actual individual cumulant by the literal `f^A(0)` tensor times the finite sum
of actual complete molecule factors.

A separate generic finite consumer filters equation (3.15) to nonempty
subsets.  Its private proof removes the empty term with
`Proposition325EmptyCumulant`, so the public extended-`L1` theorem assumes
termwise bounds only for nonempty targets.  The final theorem then uses the
equation-(3.15)/(3.18) layer-zero interfaces, equation (3.16), and the
initial-law and flow bridges to bound the genuine generated zero-time
correlation error by the nonempty-majorant integral plus the literal product
mass outside the hard-core domain.

This is not yet the Proposition-5.18 rate.  The generic-majorant integral may
be infinite.  Probability normalization makes the excluded-overlap product
mass finite and at most `1`, but gives no epsilon-small estimate.  The source
neither supplies a represented source family for all nonempty targets nor
bounds the majorant integral by the requested rate.  It constructs no
representation, molecule source, or `B0` density bridge; validates no printed
(5.81); and proves no complete (5.82), Proposition 5.18, zero-time epsilon
rate, or Theorem 1.

The source SHA-256 is
`e03ca830a288f7d25751bb329efa055d2cc4c38910c7ad44796e53dd42794fbb`;
the file has 397 lines and 19212 bytes, three direct imports, six public
declarations, and five private declarations.  Exactly the six public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `832a86b452c1d3a190a67ddc22ecd30ded9b73f7`.  Its projected
counts are 9,409 build jobs, 753 umbrella modules, 754 trust-audited Lean
files, a 753-module/1,422-internal-edge DAG, 4,903 axiom declarations, and
7,056 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: compose Maxwellian nonempty-`H0` bounds into zero time

The new Main source
`Boltzmann/Main/Proposition518Equation579H0FAZeroCumulantMaxwellianLogRangeThreshold.lean`
closes the primitive spatial-density premise in the actual-cumulant consumer
using a later paper solution and its equation-(1.16) Maxwellian
essential-supremum estimate.  The threshold depends only on fixed `d`, `L`,
`beta`, and `A`; the final time, parameter and equation-(3.16) data, solution,
representation, and source choices all remain later.

At one target, `RepresentationAt` supplies nonemptiness and therefore proves
`1 <= s` internally.  The resulting theorem gives the actual restricted
initial-cumulant bound by the literal `f^A(0)` tensor times the finite sum of
actual complete molecule factors without an explicit spatial-density premise.

A new dependent family packages bottom-forest sources only for nonempty
targets.  Its total majorant agrees with the one-target majorant there and is
zero at the empty target, whose value is irrelevant to the downstream
nonempty filter.  The terminal theorem uses one uniform threshold to produce
all nonempty termwise bounds, derives the upper particle cap from the
logarithmic range, and invokes the generic consumer for the genuine generated
zero-time correlation error.

The right side remains the integral of the finite nonempty-target majorant sum
plus the product mass outside the hard-core domain.  The generic-majorant
integral may equal infinity.  The excluded-overlap mass is finite and at most
`1` by normalization, but no epsilon-small estimate is proved.

Representations, sources, equation-(3.16) data, the paper solution, and its
Maxwellian bound are all supplied rather than constructed.  The source uses
no lattice cover, `B0`, gradient premise, or concrete Main initial-data
assumption.  It does not validate printed (5.81), prove complete (5.82),
Proposition 5.18, the zero-time epsilon rate, or Theorem 1.

The source SHA-256 is
`8f154aa73e862a5387468682a4bba7be46c54e00de9d8345a78e48a53a168be4`;
the file has 245 lines and 12673 bytes, two direct imports, four public
declarations, and no private declaration.  Exactly the four public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `c9fd6aba29ca64ab3ac8b9b2344cd477b9fedf9c`.  Its projected
counts are 9,410 build jobs, 754 umbrella modules, 755 trust-audited Lean
files, a 754-module/1,424-internal-edge DAG, 4,907 axiom declarations, and
7,060 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: give the excluded-overlap summand its logarithmic epsilon rate

The new Main source
`Boltzmann/Main/Proposition518Equation579H0FAZeroCumulantMaxwellianExcludedOverlapLogRate.lean`
first proves an independent bound for the product-density mass outside the
hard-core nonoverlap domain.  A finite almost-everywhere spatial-density
constant and the logarithmic particle cap absorb the overlap estimate into
`ENNReal.ofReal (epsilon ^ targetRate)` for every `targetRate < d`.

A second theorem obtains the required finite density constant from a supplied
later paper solution and its equation-(1.16) Maxwellian essential-supremum
bound.  Only `d`, `beta`, `A`, `targetRate`, and the fixed dimension,
positivity, and exponent conditions precede its threshold.  The final time,
solution, Maxwellian estimate, epsilon, and particle number remain later.

The terminal theorem takes the minimum of this threshold and the existing
canonical-`H0` actual-cumulant threshold.  It leaves all parameter,
equation-(3.16), initial-law, flow, solution, representation, and source-family
binders later and replaces only the excluded-overlap summand in the generated
zero-time correlation-error bound by the epsilon power.

The formal scalar result assumes `targetRate < d`; a decaying rate also needs
`0 < targetRate`, as for the paper's positive `d / 2` exponent.  The retained
generic-majorant integral may equal infinity and has no epsilon-small bound
here.  The source constructs no solution, Maxwellian estimate,
representation, or source family and proves no complete zero-time rate,
complete equation (5.82), Proposition 5.18, full paper rate, or Theorem 1.

The source SHA-256 is
`5edbab7add1a8ed3e12021ca5e549199003d20337abdd26340cc4e86c516e85b`;
the file has 222 lines and 11643 bytes, one direct import, three public
declarations, and no private declaration.  Exactly the three public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `0b77df334631bbbe3d3ed0a3ce7c60cb2cc76364`.  Its projected
counts are 9,411 build jobs, 755 umbrella modules, 756 trust-audited Lean
files, a 755-module/1,425-internal-edge DAG, 4,910 axiom declarations, and
7,063 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: make the canonical-`H0` majorant integral finite

The new Main source
`Boltzmann/Main/Proposition518Equation579H0FAZeroCumulantMajorantIntegral.lean`
defines the exact finite retained-branch count across literal nonempty targets
`H0`, all carriers `H1`, all certified Penrose outputs `F`, and the equality
test `h0Candidate F = H0`.  It uses no cardinality surrogate.

Every complete initial-link product is at most one.  Pointwise, the target
`H0` tensor and its complementary tensor partition the full `f^A(0)` tensor,
so the all-target majorant is bounded by that full tensor times the exact
branch count.  Equation (3.16), the paper/configuration measure-preserving
equivalence, and probability normalization then make the full-tensor
extended-integral mass one.

The resulting public theorem bounds the complete majorant integral by
`ENNReal.ofReal` of the finite count.  Its use of `lintegral_mono` requires no
measurability field on an arbitrary source `configurationMap`; it does not
prove `AEMeasurable` or `Integrable` for the real majorant.

The terminal theorem feeds this estimate into the committed Maxwellian
excluded-overlap endpoint without changing any threshold dependency,
representation premise, or source-family premise.  Its right side is the
finite branch count plus
`ENNReal.ofReal (parameters.epsilon ^ targetRate)`.

The branch count is not proved epsilon-small.  The terminal bound is therefore
finite but not a decaying zero-time rate, even with `0 < targetRate`.  The
source proves no equation (5.71), complete equation (5.82), Proposition 5.18,
full paper rate, or Theorem 1 and constructs no representation or source.

The source map is equation (3.16), printed page 34; equation (5.71), printed
page 54; equation (5.79), printed page 55; and equations (5.81)--(5.82),
printed page 56; and the Step-5 excluded-overlap estimate, printed page 62.
The source SHA-256 is
`10b9a8612abfa8c797b19d995c274178ef30bb14a6a3b3121fc780e1a254c806`;
the file has 409 lines and 18997 bytes, one direct import, four public
declarations, and six private declarations.  Exactly the four public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `666e81d062b6123c285be334ec9ea9b6d9aa8783`.  Its projected
counts are 9,412 build jobs, 756 umbrella modules, 757 trust-audited Lean
files, a 756-module/1,426-internal-edge DAG, 4,914 axiom declarations, and
7,067 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: expose the canonical-`H0` representation bridge

The new Main source
`Boltzmann/Main/Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationBridge.lean`
makes explicit the implementation specialization between the unsubscripted
tensor carrier `H` in equation (5.79), printed page 55, and `H0` in equation
(5.82), printed page 56.  Lean uses `H = H0` in the canonical ambient-series
coefficient without claiming that the paper makes this identification in
equation (5.79).

The first public theorem is the exact one-target equivalence.  It unfolds
`RepresentationAt data H0` to nonemptiness together with the almost-everywhere
identity between the actual restricted cumulant and the concrete canonical-
`H0` Penrose sum.  Every retained carrier, certified output, ambient
configuration, and the same parameter epsilon remain visible.

The existing concrete-signed representation predicate is structurally
stronger: it quantifies over all admissible sectors and all targets, including
the empty target.  One theorem projects that supplied predicate to a requested
nonempty target, deriving `1 <= s` from nonemptiness while retaining
`s <= parameters.A 0`.  A second packages the projections for every nonempty
target in one fixed upper-capped sector.  The global premise's empty-target
and other-sector obligations remain.

The source proves no inhabitance of either representation predicate, no
factorization through the restricted configuration, and no completeness of
the certified output range as all paper forests.  It constructs no `L1` or
`L1 union L2`, validates no equation (5.81), and proves no complete equation
(5.82), Proposition 5.18, zero-time rate, full paper rate, or Theorem 1.

The source SHA-256 is
`552863741621eed7d6365670d439253f21637fe189f86b7582193b31a6793c6b`;
the file has 131 lines and 6089 bytes, two direct imports, three public
declarations, and no private declaration.  Exactly the three public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `aa4237ada1013dc57a578d003dcbce7a5af2ba7f`.  Its projected
counts are 9,413 build jobs, 757 umbrella modules, 758 trust-audited Lean
files, a 757-module/1,428-internal-edge DAG, 4,917 axiom declarations, and
7,070 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: feed the global concrete-signed representation to zero time

The new Main source
`Boltzmann/Main/Proposition518Equation579H0FAZeroCumulantConcreteSignedTerminal.lean`
composes the representation bridge with the finite canonical-`H0`
count-plus-power endpoint.  It replaces the family of supplied
`RepresentationAt` premises for nonempty current targets by one supplied
global `Proposition518Equation579ConcreteSignedCumulantRepresentation`.

That global premise is stronger: it quantifies over every admissible sector
and every target, including the empty target.  Because it is independent of
the current sector, it is placed after the solution and Maxwellian premises
and before the sector binder.  The endpoint keeps `1 <= s` explicit, while
the logarithmic range and dimension compatibility derive
`s <= parameters.A 0` for the representation bridge.

The canonical coefficient uses the explicit implementation specialization
`H = H0`, without claiming that equation (5.79) identifies those carriers.
The same `parameters.epsilon` is used by the representation, molecule
majorant, excluded-overlap estimate, and the count-plus-power conclusion.

The global representation, bottom-forest source family, paper solution, and
Maxwellian estimate remain supplied rather than constructed.  The proof
projects termwise data toward the consumer and infers no termwise equality
from an aggregate identity.  The exact branch count is finite but not proved
epsilon-small, so the conclusion is not a decaying zero-time rate.  No
complete equation (5.82), Proposition 5.18, full paper rate, or Theorem 1 is
proved.

The source map is equation (3.16), printed page 34; equations (5.79)--(5.82),
printed pages 55--56; and the Step-5 excluded-overlap estimate, printed page
62.  The source SHA-256 is
`7d718f6046c692bf54ef86e3a00ebe1688f7e05430ce230492f1703e9611b7e0`;
the file has 131 lines and 6840 bytes, two direct imports, one public
declaration, and no private declaration.  Exactly the public name enters both
registries.

This pending exact-nine-path working-tree integration descends from clean
verified commit `96aac9b78c1a310232c38eec9b60980016fb2c55`.  Its projected
counts are 9,414 build jobs, 758 umbrella modules, 759 trust-audited Lean
files, a 758-module/1,430-internal-edge DAG, 4,918 axiom declarations, and
7,071 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: normalize exact-Clause-C retained sources explicitly

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579RetainedMoleculeExactClauseCSource.lean`
removes only the constructible normalization, contact-convention, and bottom-
forest assembly fields from the existing retained-molecule source interface.
Its input record retains the arbitrary labeled representative, independent
`rootCount`, equality of the root-label set with `Finset.Icc 1 rootCount`, the
selected-link/molecule-link bridge, remainder-label inclusion in `H1`, and
`ExactDefinition320ClauseC`.

The canonical Remark-5.13 representative changes only the labeling and is
connected to the input by `remark513NormalizedRepresentativeIso`, with
identity molecule-data isomorphism.  Therefore the bottom-initial-link forest
is definitionally the `ExactDefinition320ClauseC.2` conjunct for the original
representative.

The public conversion uses that same-data normalized representative, its
normalization proof, the supplied dependent bridge and remainder inclusion,
the fixed exact-contact convention `.near`, and the transported bottom forest.
The representation change is explicit rather than an implicit transport of
arbitrary bridge data.

The source constructs no molecule, root interval, selected link subcarrier,
selected-edge equivalence, configuration map, distance equality, remainder
inclusion, dependent family, or all-paper-forest coverage.  The independent
root count is not identified with the ambient sector, `H1`, `H0`, or support.
Exact Clause C is not turned into the older layer-cluster predicate.  No signed
equation (5.79), complete equation (5.82), cumulant representation,
Proposition 5.18, epsilon rate, zero-time bound, or Theorem 1 is proved.

The source map is Definition 3.20(1c), printed page 31; Remark 5.13 and
equation (5.34), printed page 48; equation (5.72), printed page 54; equations
(5.77)--(5.79), printed page 55; and the final step after equation (5.82),
printed page 56.  The source SHA-256 is
`84202a05f8c71074508a49466a70458cb21be3d31f0a2862a40044a036e8a53a`;
the file has 139 lines and 6602 bytes, two direct imports, two public
declarations, and one private declaration.  Exactly the two public names enter
both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `a263556ddc2f1fbab415819aad58db7d3760de76`.  Its projected
counts are 9,415 build jobs, 759 umbrella modules, 760 trust-audited Lean
files, a 759-module/1,432-internal-edge DAG, 4,920 axiom declarations, and
7,073 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: lift retained-branch certificates through the finite sum

The new Main source
`Boltzmann/Main/Proposition518Equation579H0FAZeroCumulantBranchIntegralRateConsumer.lean`
isolates the exact real branch obtained by expanding the nonempty canonical-
`H0` tensor-molecule majorant.  It keeps the complementary tensor, tensor on
`H0`, literal `H1`, certified output `F`, exact retained equality, complete
molecule initial-link factor, and supplied configuration map.

The definition alone has no positivity assertion.  Under equation (3.16),
the private expansion proves the branch nonnegative.  A public certificate
then supplies `AEMeasurable` for every genuinely retained configuration map
and an extended-integral bound for each retained branch; it does not require
pointwise measurability, measure preservation, or `Integrable`.

The exact bound sum preserves the nonempty-`H0` filter, every `H1`, every
certified `F`, and the literal `h0Candidate F = H0` test.  Its indexing is
finite, but its ENNReal value may still be `top` if a supplied bound is `top`.

The first consumer expands the full majorant and interchanges its finite sums
with `lintegral`, deriving the aggregate integral bound from the termwise
certificate.  No aggregate identity is used to infer a termwise fact.  The
second consumer composes this with an explicit `hboundSum` power estimate.
Its `sourceRate` is an arbitrary real and no positivity or decay follows.

The source constructs no certificate, representation, bottom-forest family,
local-mass estimate, combinatorial power estimate, measure-preserving map, or
integrability theorem.  It proves no equation (5.71), equation (5.81),
complete equation (5.82), Proposition 5.18, zero-time correlation bound,
epsilon rate, or Theorem 1.

The source map is equations (3.15)--(3.16), printed page 34; equations
(5.71)--(5.72), printed page 54; equations (5.77)--(5.79), printed page 55;
and equations (5.81)--(5.82), printed page 56.  The source SHA-256 is
`306cc8ac5fd5f6caca94adfd164d9d5e4c43e7ca885806be5236db2872ad41e6`;
the file has 564 lines and 25969 bytes, one direct import, five public
declarations, and ten private declarations.  Exactly the five public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `a1f3b525f0e0365304af5d584f6c5b8bccd31bb6`.  Its projected
counts are 9,416 build jobs, 760 umbrella modules, 761 trust-audited Lean
files, a 760-module/1,433-internal-edge DAG, 4,925 axiom declarations, and
7,078 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: close the conditional retained-branch zero-time power route

The new Main source
`Boltzmann/Main/Proposition518Equation579H0FAZeroCumulantBranchIntegralRateTerminal.lean`
combines the termwise-certified canonical-`H0` majorant integral with the
independent Step-5 excluded-overlap estimate.  It fixes `d`, `L`, `beta`, `A`,
`sourceRate`, `overlapRate`, and `targetRate`, assumes the target exponent is
strictly below both source exponents, and chooses one positive threshold.

The first public theorem retains a supplied
`Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt`
family for every nonempty target after the current sector binder.  It also
retains the source family, termwise branch certificate, and explicit finite
bound-sum estimate against `epsilon ^ sourceRate`.  Under `h316`, the existing
consumer pushes those termwise bounds forward through the exact finite filter
to the aggregate majorant integral.  It never infers a branch estimate from an
aggregate statement.

The second public theorem replaces only the current-sector representation
family by a supplied global
`Proposition518Equation579ConcreteSignedCumulantRepresentation`.  Because this
premise quantifies over every admissible sector and target, including the empty
target, it appears before the sector binder.  The logarithmic range derives
the carrier cap, and the explicit canonical-`H0` bridge provides the required
nonempty-sector representations.  The global predicate is stronger than the
family used by the first theorem and is not constructed here.

Both routes preserve the same `parameters.epsilon` across the representation,
source integrands, certificate power, overlap power, and conclusion.  The
source/certificate/`hboundSum` data remain supplied.  The final inequality is
a decay statement only if the caller separately knows `0 < targetRate`; the
theorems intentionally require no such positivity for the order inequality.

No local-mass estimate, combinatorial branch-sum estimate, aggregate-to-
termwise inference, complete equation (5.82), Proposition 5.18, full paper
rate, or Theorem 1 is proved.  The source map is equations (3.15)--(3.16),
printed page 34; equations (5.71)--(5.72), printed page 54; equations
(5.77)--(5.79), printed page 55; equations (5.81)--(5.82), printed page 56;
and the Step-5 excluded-overlap estimate on printed page 62.

The authoritative source SHA-256 is
`15dbef2b9596dd1939347669b0ed207b62d1e7a732c56168a03748f5f0d1c9e0`;
the file has 231 lines and 12508 bytes, four direct imports, two public
theorems, and no private declaration.  Exactly the two public names enter both
registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `ddb651093223b7a8a94d4a0e596868b70256d9d9`.  Its projected
counts are 9,417 build jobs, 761 umbrella modules, 762 trust-audited Lean
files, a 761-module/1,437-internal-edge DAG, 4,927 axiom declarations, and
7,080 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: reduce certified retained branches to explicit geometry

The new Main source
`Boltzmann/Main/Proposition518Equation579RetainedBranchGeometricReduction.lean`
connects the exact-Clause-C source interface to the retained-branch integral
consumer without hiding the remaining analytic input.  A dependent source
family keeps every nonempty `H0`, literal `H1`, certified output, and exact
retained equality.  Its public conversion reuses the committed explicit
normalization, implementation bridge, remainder inclusion, and exact-Clause-C
bottom forest branch by branch.

Under equation (3.16), the exact retained integrand factors as the full
normalized initial product density at the canonical paper/configuration
equivalence times the complete molecule initial-link factor at the supplied
source configuration map.  A new geometric certificate isolates a branch
bound, the source map's `AEMeasurable` property, and precisely that remaining
integral.  It converts directly to the committed branch certificate, with a
second conversion specialized to the supplied exact-Clause-C family.

The unit construction clarifies the present limit.  Given explicit
configuration-map measurability, every molecule factor is pointwise at most
one.  The remaining full product-density integral equals one using only the
canonical `paperConfigurationToConfiguration` measure-preserving equivalence
and probability normalization.  No supplied source map is asserted to be
measure-preserving, and `hmaps` is not derived.

Accordingly, the unit certificate's exact bound sum is the literal ENNReal
branch count: nonempty `H0`, every `H1`, every certified output, and the exact
retained test.  This is a finite zero-one sum but carries no positive power of
epsilon.  The source proves a geometric reduction, not a decay estimate.

The module constructs no exact-Clause-C source, implementation bridge,
remainder inclusion, configuration-map measurability, positive geometric
smallness, or surjectivity onto all paper forests.  It proves no complete
equation (5.82), Proposition 5.18, epsilon rate, or Theorem 1.

The source map is Definition 3.20(1c), printed page 31; equation (3.16),
printed page 34; Remark 5.13, printed page 48; equations (5.71)--(5.72),
printed page 54; equations (5.77)--(5.79), printed page 55; and the reduction
toward equations (5.81)--(5.82), printed page 56.  The source SHA-256 is
`ac0ddb8543692fc5dedb8a27d932e8145a6f906cc2e349260197775328e35e7c`;
the file has 425 lines and 20771 bytes, two direct imports, ten public
declarations, and five private declarations.  Exactly the ten public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `372d5b7245536e61d86338ab6b1da1b80a6374ea`.  Its projected
counts are 9,418 build jobs, 762 umbrella modules, 763 trust-audited Lean
files, a 762-module/1,439-internal-edge DAG, 4,937 axiom declarations, and
7,090 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: integrate the literal selected-close forest factor

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579SelectedForestLocalMass.lean`
proves the local-mass integral for the exact right selected-close factor in
equation (5.77), without packaging it as a full branch or paper endpoint.

A carrier-generic integrand multiplies the normalized product density by one
closed-position indicator for each supplied ranked edge.  Its integral theorem
takes measurable `f`, mass normalization, an explicit
`AESpatialDensityBound f rho`, positive dimension, a strictly increasing rank,
and an injective child map.  Repeated marginal integration removes a
maximal-rank leaf and contributes the closed-ball mass factor once per edge.
No `epsilon > 0` premise is required.

For a certified concrete Penrose output, the source extracts a ranked forest
certificate from one chosen preimage of the selection range.  This orientation
is implementation data, not a canonical identification of the range with all
forests.  The final theorem transports its parent and child endpoints to the
literal carrier `H0` using `h0Candidate F = H0`, which retains the printed
identity `H0 = H1 union p(L2)`.  Non-endpoint coordinates in `H1` contribute
only normalized density factors and integrate to one.

The resulting bound is

```text
(rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d))
  ^ selectedEdgeCardinality.
```

The paper's equations (1.16) and (1.29) only motivate the supplied spatial-
density premise; this source does not construct it.  Definition 1.6(3) and
equation (1.32) likewise motivate the later logarithmic absorption rather than
providing a cap or threshold here.

No allowed-edge factor, full equation-(5.79) multiplier, all-forest coverage,
canonical orientation, molecule, `configurationMap`, branch certificate, or
spatial-density construction is supplied.  The source proves neither full
equation (5.79), printed equation (5.81), complete equation (5.82), an epsilon
rate, Proposition 5.18, nor Theorem 1.

The source map is Definition 1.6(3) and equation (1.32), printed pages 13--14;
the Penrose identity (5.20); equation (5.77)'s right selected-close factor and
the identity before equations (5.78)--(5.79), printed page 55; and only the
corrected route toward equations (5.81)--(5.82), printed page 56.  The source
SHA-256 is
`2ea0f8adbf8ce763a3b84a33fc98d3f5fa119c16403f51a50c102f3ead1b32d9`;
the file has 928 lines and 42200 bytes, two direct imports, four public
declarations, and thirty-four private declarations.  Exactly the four public
names enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `6fce94f82d84752eacaaeaacd005169945dcb093`.  Its projected
counts are 9,419 build jobs, 763 umbrella modules, 764 trust-audited Lean
files, a 763-module/1,441-internal-edge DAG, 4,941 axiom declarations, and
7,094 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: retain the selected-forest branch powers before absorption

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579H0SelectedForestPreAbsorption.lean`
combines the corrected local coefficient with the selected-forest local-mass
theorem while deliberately stopping before any uniform scalar absorption.

Under equation (3.16), the local corrected coefficient at the explicit tensor
choice `H = H0` is the finite real `f^A(0)` tensor times the native corrected
coverage coefficient's `toReal`.  This implementation choice does not identify
the paper's unsubscripted `H` with `H0`.

For one exact retained `H1,F` branch, a supplied native equation-(5.80)
coverage bound and an explicit `AESpatialDensityBound` yield the coverage
power indexed by `|H1|` times one closed-ball local-mass power per selected
edge.  The same `parameters.epsilon` is used throughout.  The result lifts
termwise through the two finite dependent branch sums.

The displayed aggregate is a sum of the individual branch `lintegral` values.
No complete-integrand measurability or integrability and no sum-integral
interchange is proved.  The mixed branch powers remain explicit: no uniform
exponent, output count, scalar absorption, rate, outer `H0` sum, full equation
(5.79), printed equation (5.81), complete equation (5.82), Proposition 5.18,
or Theorem 1 is supplied.

The source map is equation (3.16), printed page 34; equations (5.79)--(5.80),
printed page 55; and only the route toward equations (5.81)--(5.82), printed
page 56.  The source SHA-256 is
`a0954599e4471fef78bcd5f55bc606605b6a107d01baadef0a84a81ba9354232`;
the file has 570 lines and 26022 bytes, one direct import, six public
declarations, and three private declarations.  Exactly the six public names
enter both registries in source order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `052a95e10da38d0c25b7c7eab2353c73fc4a88ae`.  Its projected
counts are 9,420 build jobs, 764 umbrella modules, 765 trust-audited Lean
files, a 764-module/1,442-internal-edge DAG, 4,947 axiom declarations, and
7,100 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: discharge selected-forest coverage at fixed scales

The new Main source
`Boltzmann/Main/Proposition518Equation579H0SelectedForestPreAbsorptionThreshold.lean`
composes the pre-absorption core with the corrected-coverage spatial-density
logarithmic-range threshold.

Dimension `d`, scale `L`, finite `rho`, `2 <= d`, and `rho != top` are fixed
before the positive `epsilon0`.  Parameters, data, the logarithmic particle
range, exact dependent retained branches, and the supplied
`AESpatialDensityBound` remain later inputs.  Equation (3.16) is required only
by the theorem exposing the real `f^A(0)` tensor; the finite aggregate theorem
stays in the corrected local-coefficient representation.

One `parameters.epsilon` is shared by the coverage threshold, native
coefficient, selected-close factor, and local-mass power.  The branchwise
inequalities lift only termwise through the finite `H1,F` sums and retain the
mixed exponents.  No uniform exponent, output count, scalar absorption, rate,
complete-integrand measurability or integrability, sum-integral interchange,
full equation (5.82), Proposition 5.18, or Theorem 1 is supplied.

The source map is equation (3.16), printed page 34; equations (5.79)--(5.80),
printed page 55; and the route toward equations (5.81)--(5.82), printed page
56.  The source SHA-256 is
`2e94e71fbde19d5d04055f1f743e0243724d5f3405eab6a1aa31026398e6d747`;
the file has 155 lines and 7678 bytes, two direct imports, two public theorems,
and no private declaration.  Both public names enter both registries in source
order.

This pending exact-nine-path working-tree integration descends from clean
verified commit `3c792837bc8e3e89d5e730c61f9d52abb57204fc`.  Its projected
counts are 9,421 build jobs, 765 umbrella modules, 766 trust-audited Lean
files, a 765-module/1,444-internal-edge DAG, 4,949 axiom declarations, and
7,102 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: compress the exact selected-forest mixed powers

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579H0SelectedForestMixedPowerCompression.lean`
proves the finite combinatorial compression needed after the selected-forest
local-mass theorem while preserving the exact retained branch filter.

Concrete certified outputs inject into the possible-edge powerset by their
literal selected finsets.  Their selected-cardinality weighted sum is bounded
by `(1 + q)^|E|`; this is a weighted powerset upper bound, not an enumeration
or identification of the selection range with all forests.  The exact
possible-edge carrier is then bounded by `s^2`.

For each certified output, the literal particle support has at most two
vertices per selected edge.  Under `h0Candidate F = H0`, disjoint carrier
accounting gives the exact equality `|H0| = |H1| + |particleSupport|` and the
derived upper bound `|H0| <= |H1| + 2 * |selected F|`.  These are direct
termwise facts, not consequences extracted from an aggregate identity.

When `H0` is nonempty and `H1` is empty, exact retention forces the selected
forest to be nonempty.  The filtered empty-`H1` sum therefore retains one
factor `q`.  Combining this with the nonempty-`H1` weight `a` yields

```text
sum H1, a^|H1| * sum retained F, q^|selected F|
  <= (1 + q)^(s^2) * (s * a * (1 + a)^s + s^2 * q).
```

The weights remain arbitrary ENNReal values.  No epsilon instantiation,
scalar absorption, crude output-count multiplier, coverage or spatial-density
construction, rate, full equation (5.82), Proposition 5.18, or Theorem 1 is
provided.

The source map is equations (5.77)--(5.80), printed page 55, and only the
corrected finite-sum compression toward equations (5.81)--(5.82), printed page
56.  The source SHA-256 is
`529a1ecd2cd1717ea752580192545ff8112ffea53a39e85931e79e537e670a3b`;
the file has 589 lines and 28205 bytes, one direct import, eight public
theorems, and seven private theorems.  Exactly the eight public names enter
both registries in source order; the private helpers enter neither.

This pending exact-nine-path working-tree integration descends from clean
verified commit `2615eeb63e78d4b6660eb81d96af7da09bb62d54`.  Its projected
counts are 9,422 build jobs, 766 umbrella modules, 767 trust-audited Lean
files, a 766-module/1,445-internal-edge DAG, 4,957 axiom declarations, and
7,110 blueprint declarations.  These remain projections until the root-owned
staged full verification.

## 2026-08-16: absorb the mixed weighted outer logarithmic-square factor

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579WeightedOuterLogSqAbsorption.lean`
isolates the scalar endpoint after the retained and selected finite sums have
already been compressed.  Its public theorem is
`Boltzmann.Estimates.exists_pos_logCap_mixedWeightedOuter_le_epsilonPower`.

A finite ENNReal constant, positive `alpha` and `beta`, and a target strictly
below both are fixed before the existential positive threshold.  Later, one
positive small epsilon and `s <= |log epsilon|` feed the exact expression

```text
(1 + constant * ofReal (epsilon^beta))^(s^2) *
  (s * ofReal (epsilon^alpha) * (1 + ofReal (epsilon^alpha))^s +
    s^2 * constant * ofReal (epsilon^beta)).
```

The conclusion bounds it by `ofReal (epsilon^targetRate)`.  The theorem does
not assume that the target rate is positive, so no decaying-rate claim is made
without an additional caller premise.

The source map is only motivational at equations (5.79)--(5.80), printed page
55, and toward equations (5.81)--(5.82), printed page 56; the proved analytic
ingredients are the page-62 logarithmic and finite-sum absorbers.  No `H0`,
integral, sum-integral interchange, complete equation (5.82), Proposition
5.18, or Theorem 1 is supplied.

The source SHA-256 is
`5708806c233eae19afc67c2230ffc754b92cc50fe0be097295e53b3137a33140`;
the file has 247 lines and 10419 bytes, two direct imports, one public theorem,
and one private helper.  The public name enters both registries exactly once;
the private helper enters neither.

This pending exact-nine-path unstaged working-tree integration descends from
clean verified commit `8686c8619190baa36e09e0dbaed8373c42640ea7`.
Its projected counts are 9,423 build jobs, 767 umbrella modules, 768
trust-audited Lean files, a 767-module/1,447-internal-edge DAG, 4,958 axiom
declarations, and 7,111 blueprint declarations.  These remain projections
until the root-owned staged full verification.

## 2026-08-16: apply the scalar absorber to the exact mixed retained sum

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579H0SelectedForestMixedPowerRate.lean`
connects the exact retained mixed-power sum to the weighted generating
function and then to the scalar small-epsilon endpoint.

For a literal nonempty `H0`, the structural theorem preserves the dependent
`H1` and certified-output carriers, selected forest, and exact retained test.
It explicitly changes only the implementation representation

```text
ofReal (epsilon^(initialLinkUpsilon d * |H1|))
  = ofReal (epsilon^initialLinkUpsilon d)^|H1|
```

and applies the committed mixed generating-function bound with

```text
a = ofReal (epsilon^initialLinkUpsilon d),
q = rho * (ofReal(epsilon)^d * euclideanBallVolumeConstant d).
```

The terminal theorem fixes positive `d`, finite `rho`, and `targetRate` below
both `initialLinkUpsilon d` and `d` before its positive threshold.  Later
parameters, dependencies, logarithmically capped `s`, and nonempty `H0` use
one identical `parameters.epsilon`.  The explicit bridge
`ofReal (epsilon^(d : Real)) = ofReal(epsilon)^d` connects the concrete local-
mass weight to the page-62 scalar absorber, yielding the exact mixed-sum bound
by `ofReal (parameters.epsilon^targetRate)`.

The target is not required to be positive, so decay remains conditional on an
additional caller premise.  No coverage or spatial-density premise, actual
integral-sum estimate, sum--integral interchange, uniform-in-`rho` rate,
complete equation (5.82), Proposition 5.18, or Theorem 1 is supplied.  The
source map is equations (5.77)--(5.80), printed page 55, the corrected route
toward equations (5.81)--(5.82), printed page 56, and the imported page-62
scalar absorption infrastructure.

The source SHA-256 is
`9d976f57cd0b7faf80349534d6add0e8ff10738164607cb968e0eac42a8daf6f`;
the file has 218 lines and 9980 bytes, three direct imports, two public
theorems, and two private theorems.  Exactly the public pair enters both
registries in source order; both private bridge helpers remain absent.

This pending exact-nine-path unstaged working-tree integration descends from
clean verified commit `e60a48aa805ddac73969d18d5c46318bedf93ad6`.
Its projected counts are 9,424 build jobs, 768 umbrella modules, 769
trust-audited Lean files, a 768-module/1,450-internal-edge DAG, 4,960 axiom
declarations, and 7,113 blueprint declarations.  These remain projections
until the root-owned staged full verification.

## 2026-08-16: compose the selected-forest integral and rate thresholds

The new Main source
`Boltzmann/Main/Proposition518Equation579H0SelectedForestRateThreshold.lean`
composes the fixed-scale retained integral-sum theorem with the committed
mixed-power epsilon-rate theorem.

The fixed inputs `d`, `L`, finite `rho`, `2 <= d`, `targetRate`, and its
strict upper bounds by `initialLinkUpsilon d` and `d` precede the existential
positive threshold.  Parameters, dependencies, logarithmically capped `s`,
literal nonempty `H0`, and the supplied `AESpatialDensityBound` remain later
inputs.  Taking the minimum of the two predecessor thresholds preserves one
identical `parameters.epsilon` and proves only the forward chain

```text
integralSum data H0
  <= mixedPowerSum data H0 rho
  <= ofReal (parameters.epsilon^targetRate).
```

The first term is still the finite sum of individual branch `lintegral`
values.  No aggregate-to-termwise reversal, sum--integral interchange,
spatial-density construction, outer `H0` sum, or cumulant representation is
introduced.  Since `0 < targetRate` is not required, decay needs an extra
caller premise.  Printed equation (5.81), complete equation (5.82),
Proposition 5.18, and Theorem 1 remain unproved.

The source map is equations (5.77)--(5.80), printed page 55, the corrected
route toward equations (5.81)--(5.82), printed page 56, and the page-62
logarithmic-power and finite-sum absorbers.  The source SHA-256 is
`d96d0844a0e6a9c1d368a77205d7a3de27cafccf7d1b3c4ee14f329b6d937f9d`;
the file has 97 lines and 4496 bytes, two direct imports, one public theorem,
and no private declaration.

This pending exact-nine-path unstaged working-tree integration descends from
clean verified commit `42a4dc8c1bc8858f83fddae16981700f36ad858f`.
Its projected counts are 9,425 build jobs, 769 umbrella modules, 770
trust-audited Lean files, a 769-module/1,452-internal-edge DAG, 4,961 axiom
declarations, and 7,114 blueprint declarations.  These remain projections
until the root-owned staged full verification.

## 2026-08-16: integrate the corrected selected majorant at fixed H0

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579H0SelectedAggregateLIntegral.lean`
turns the existing finite sum of individual branch `lintegral` values into a
literal aggregate integration theorem.  Its exact direct imports are the
corrected coverage-candidate bridge followed by the selected-forest
pre-absorption module.

Private measurability lemmas retain every `H1`, certified output `F`, and
dependent `h0Candidate F = H0` branch.  They justify exactly two finite
`lintegral_finsetSum'` applications.  Under equation (3.16), the public
identity then combines this local equality with the exact full/local
product-measure split and the mass-one `data.fA 0` complement tensor:

```text
lintegral |fA-zero complement tensor * selected majorant|
  = equation579H0SelectedPreAbsorptionIntegralSum data H0.
```

The second public theorem integrates the pointwise absolute bound for the
canonical signed `H0` ambient series against that same complement tensor.
The implementation explicitly takes `H = H0`, retains full ambient `z`, and
uses one `parameters.epsilon` throughout.  No outer `H0` sum, coarse `2^s`
factor, infinite sum--integral interchange, finiteness, rate, or cumulant
representation is introduced.  Full equation (5.79), printed equation
(5.81), complete equation (5.82), Proposition 5.18, and Theorem 1 remain
downstream.

The source map is equation (3.16), printed page 34, equations
(5.79)--(5.80), printed page 55, and the corrected route toward equations
(5.81)--(5.82), printed page 56.  The source SHA-256 is
`f3efe61c3e6d73400a63fada2a12808aae0d8615e661e82f5135488922df53a5`;
the file has 977 lines and 43908 bytes, two direct imports, two public
theorems, and thirty-one private declarations.

This pending exact-nine-path unstaged working-tree integration descends from
clean verified commit `ecbeb74bf1def2449a35f81a96d83fdb18e7257d`.
Its projected counts are 9,426 build jobs, 770 umbrella modules, 771
trust-audited Lean files, a 770-module/1,454-internal-edge DAG, 4,963 axiom
declarations, and 7,116 blueprint declarations.  These remain projections
until the root-owned staged full verification.

## 2026-08-16: collapse the mixed-power sum over all nonempty H0

The new Estimates source
`Boltzmann/Estimates/Proposition518Equation579H0SelectedForestAllH0MixedPower.lean`
imports only the selected-forest mixed-power-rate module.  It turns the outer
finite sum over nonempty canonical targets into one exact dependent
`H1,F` expression before applying the weighted scalar absorber.

For each certified output, the literal equality with `H0` has exactly one
canonical target.  Summing over nonempty `H0` is therefore exactly the test
that this candidate is nonempty, rather than a coarse multiplication by the
target-carrier size.  The ensuing weighted bound keeps separate contributions
from nonempty `H1` and from selected edges when `H1` is empty.

The terminal theorem fixes positive dimension, finite `rho`, and a target
below both branch exponents before the positive threshold.  Later parameters,
data, and logarithmically capped `s` use the same `parameters.epsilon`.
Positivity of the target is not assumed, so decay is not claimed, and the
threshold remains dependent on `rho`.

The source map is equation (5.78) and the retained relation in equation
(5.79), printed page 55, the corrected route toward equations
(5.81)--(5.82), printed page 56, and the imported page-62 scalar absorber.
The construction is specific to the Lean unordered realization.  The empty
target is omitted, so it does not prove full printed equation (5.78); it also
does not prove full equation (5.79), any actual integral control, a
sum--integral interchange, a cumulant representation, complete equation
(5.82), Proposition 5.18, or Theorem 1.

The source SHA-256 is
`1b4a0b1a4cd1b2a26c3f46042fdb9317a655c3e92001e7eddd04c9b28979c326`;
the file has 652 lines and 30633 bytes, one direct import, four public
theorems, and nine private helpers.

This pending exact-nine-path unstaged working-tree integration descends from
clean verified commit `0366c7e745afd87428af8309cac55b08f6c594f7`.
Its projected counts are 9,427 build jobs, 771 umbrella modules, 772
trust-audited Lean files, a 771-module/1,455-internal-edge DAG, 4,967 axiom
declarations, and 7,120 blueprint declarations.  These remain projections
until the root-owned staged full verification.

## 2026-08-16: expose the selected-majorant measurability seam

The existing Estimates source
`Boltzmann/Estimates/Proposition518Equation579H0SelectedAggregateLIntegral.lean`
now exports
`measurable_equation579H0RestrictedSelectedMajorant_self` before its two
unchanged integral endpoints.  The theorem packages the already proved
private local-aggregate measurability and exact restriction rewrite on the
full `PaperConfiguration d s` carrier.  It specializes the independent tensor
carrier to `H = H0` and uses the source's single `parameters.epsilon`, but
requires neither equation (3.16) nor `H0.1.Nonempty`.

This is the exact reusable input needed by a downstream finite outer-target
application of `lintegral_finsetSum'`.  It does not itself form that sum,
interchange an infinite sum and an integral, or add any outer-`H0`, cumulant,
integrability, finiteness, threshold, or rate conclusion.  The source map
remains equation (3.16), printed page 34, equations (5.79)--(5.80), printed
page 55, and the corrected route toward equations (5.81)--(5.82), printed
page 56.  Full equation (5.79), printed equation (5.81), complete equation
(5.82), Proposition 5.18, and Theorem 1 remain downstream.

The authoritative source SHA-256 is
`28f5c2edd91072d0a597b9d6d041c265f1aae528b17175c86d6c6cfcb42b7852`;
the file has 1003 lines and 45230 bytes, two direct imports, three public
theorems, and thirty-one private declarations.  The existing umbrella import
remains exact once; the new public name is inserted first in both registries.

This pending exact-eight-path unstaged working-tree integration descends from
clean verified commit `728c4f9e3b52867dadacafd3d66e03b95a4e5df5`
(`Collapse selected forest targets exactly`).  Because no module was added,
the projected build, umbrella, trust, and DAG counts remain 9,427, 771, 772,
and 771 modules/1,455 internal edges.  The projected registry counts are
4,968 axiom declarations and 7,121 blueprint declarations.  These remain
projections until the root-owned staged full verification.

## 2026-08-16: actual cumulants enter the finite selected-forest integral sum

Added
`Boltzmann/Main/Proposition518Equation579H0SelectedForestCumulantIntegral.lean`.
Its exact two imports are the selected-aggregate `lintegral` module followed
by the tensor-ambient cumulant representation bridge.  Its three public
theorems first bound one represented nonempty target, then bound the actual
layer-zero gap by the finite sum over all nonempty targets, and finally obtain
the required family from the stronger global concrete-signed premise.  Three
private helpers derive `data.fA 0` measurability from equation (3.16), package
the self-`H0` selected-majorant measurability, and perform the finite
`lintegral_finsetSum'` identity.

The construction keeps full ambient `z`, makes the explicit implementation
choice `H = H0`, and uses one unchanged `parameters.epsilon` throughout the
canonical series, selected majorant, and exact dependent branch sum.  It uses
`RepresentationAt` only in the forward almost-everywhere direction; the
concrete-signed adapter keeps its stronger all-sector, all-target boundary
and the explicit upper-sector hypothesis.  The empty-target convention and
equation (3.16) remain premises.

This maps equations (3.15)--(3.16), printed page 34, equations
(5.79)--(5.80), printed page 55, the corrected route toward equations
(5.81)--(5.82), printed page 56, and the imported page-62 full/local product
split.  It does not construct a representation, reverse an aggregate bound,
interchange an infinite sum with an integral, compress the finite target sum,
or prove finiteness, a threshold, a rate, a zero-time or excluded-overlap
bound, full equation (5.79), printed equation (5.81), complete equation
(5.82), Proposition 5.18, `B0`, or Theorem 1.

The authoritative source SHA-256 is
`b4295ec6ba560a846900c05958ab7d622f987ce83606adf2f862f74595bb1efa`;
the file has 249 lines and 11739 bytes, two direct imports, three public
theorems, and three private declarations.  This pending exact-nine-path
unstaged integration descends from clean verified commit
`35be5f9ac6409da6939c742697be13b0e1d8bf1c`.  Projected verification counts
are build 9,428, umbrella 772, trust 773, DAG 772 modules/1,457 internal
edges, 4,971 axiom declarations, 7,124 blueprint declarations, English 16,
and documentation links 16 files/11 local links.  They remain projections
until the root-owned staged full verification.

## 2026-08-16: all nonempty selected targets inherit one cumulant rate

Added
`Boltzmann/Main/Proposition518Equation579H0SelectedForestAllH0Rate.lean`.
It intersects the committed fixed-scale per-target integration threshold with
the all-target mixed-power threshold, preserving one epsilon and the exact
finite nonempty-`H0` filter.  It then composes that scalar inequality with the
actual-cumulant integral seam, first under a supplied forward representation
family and then under the stronger global concrete-signed premise.

The fixed dimension, scale, finite density cap, dimension hypothesis, target
power, and both strict exponent bounds occur before the threshold.  Later
parameters, data, logarithmically capped sector, and supplied AE density bound
use the same `parameters.epsilon`.  The actual gap theorem retains `hEmpty`,
equation (3.16), and the nonempty representation family; the global adapter
derives its sector bound internally.

The source map is equations (3.15)--(3.16), printed page 34, equations
(5.79)--(5.80), printed page 55, the corrected route toward equations
(5.81)--(5.82), printed page 56, and the imported page-62 scalar and
full/local infrastructure.  The theorem does not assume the target exponent
positive, supply a uniform-in-`rho` threshold, construct any premise, reverse
an aggregate bound, interchange an infinite sum and integral, or prove a
zero-time, excluded-overlap, full-equation, Proposition-5.18, `B0`, or
Theorem-1 conclusion.

The authoritative source SHA-256 is
`61e9d854553dac2f79a3d3245c09921f17f471ebad0def87eef814b7cb19f220`;
the file has 206 lines and 10552 bytes, three imports, three public theorems,
and no private declaration.  This pending exact-nine-path unstaged
integration descends from clean verified commit
`c747669236eb17d9c7d299830128d70ee780ac87`.  Projected counts are build
9,429, umbrella 773, trust 774, DAG 773 modules/1,460 internal edges, 4,974
axiom declarations, 7,127 blueprint declarations, English 16, and links 16
files/11 local links.  They remain projections until the root-owned staged
full verification.

## 2026-08-16: selected forests reach the generated zero-time error

Added
`Boltzmann/Main/Proposition518Equation579H0SelectedForestAllH0ZeroTimeRate.lean`.
The first public theorem is a stronger structural seam: from the supplied
initial/flow matches, equations (3.15), (3.18), the layer-zero match, equation
(3.16), and sector bounds, it identifies the actual correlation gap with the
literal layer-zero gap and applies the public correlation-error bridge.  It
does not require `hEmpty`, a cumulant representation, or a density bound.

Four rate theorems then add the missing inputs in stages.  The first retains
the literal excluded-overlap mass, the second absorbs that mass using a
strictly intermediate exponent and three thresholds at the same epsilon, the
third consumes a stronger global concrete-signed representation, and the
fourth derives the finite spatial-density cap from a supplied paper solution
and Maxwellian estimate.  The representation is never constructed.

The source map is equations (1.16) and (1.18), printed page 6, equations
(3.15)--(3.16) and (3.18), printed page 34, equations (5.79)--(5.80), printed
page 55, the corrected route toward equations (5.81)--(5.82), printed page
56, and Step 5 on printed page 62.  No target positivity, uniform density
threshold, positive-time result, aggregate-to-termwise inference, infinite
sum--integral interchange, full equation (5.78), full equation (5.79),
printed equation (5.81), complete equation (5.82), Proposition 5.18, `B0`, or
Theorem 1 is claimed.

The authoritative source SHA-256 is
`756c54df039b54ee0404a228ba41737c0a5be55d6a5f08ab1de9729d2d9e113a`;
the file has 425 lines and 21943 bytes, two imports, five public theorems, and
no private declaration.  This pending exact-nine-path unstaged integration
descends from clean verified commit
`1e18a9ff316a6af83d0a4acf7942db544b66c742`.  Projected counts are build
9,430, umbrella 774, trust 775, DAG 774 modules/1,462 internal edges, 4,979
axiom declarations, 7,132 blueprint declarations, English 16, and links 16
files/11 local links.  They remain projections until the root-owned staged
full verification.

## 2026-08-16: raw Penrose fibers isolate the cumulant representation source

Added
`Boltzmann/Main/Proposition518Equation579PenroseFiberCumulantRepresentationBoundary.lean`.
The module defines the literal equation-(5.76)--(5.77) signed graph sum inside
each certified concrete Penrose fiber.  It keeps the exact `H1`, output,
canonical `H0` filter, target-dependent ambient coefficient, sign, close
events, and full configuration.  The finite Penrose-fiber theorem then proves
pointwise that this raw sum is exactly the existing canonical signed ambient
series.

The resulting global raw cumulant-representation predicate is proved
equivalent to the historical concrete-signed predicate at the canonical
coefficient.  A second exact equivalence splits the global raw predicate into
the nonempty-target source identity actually consumed by the selected-forest
rate and a separate empty-target normalization.  No empty normalization or
individual cumulant identity is constructed.

This identifies the remaining representation frontier without weakening it.
Equation (3.15) and the zero-layer equation-(3.18) clause constrain an
aggregate, equation (3.16) identifies `f^A(0)`, and the exact-Clause-C records
contain geometric data but no numerical cumulant equality.  None can be used
to infer the required individual identity.  The explicit Lean unordered
implementation remains visible, and its finite selection range is not
identified with all paper forests.

The source map is equations (5.76)--(5.77) and the equation-(5.79) regrouping,
printed page 55, corrected conservatively toward equations (5.81)--(5.82),
printed page 56.  No construction, all-forest identification, full equation
(5.79), printed equation (5.81), complete equation (5.82), Proposition 5.18,
or Theorem 1 is claimed.

The authoritative source SHA-256 is
`99ba71191602ce9524772818d016aed7344e45be63f659d208530265069caa59`;
the file has 216 lines and 10696 bytes, two imports, seven public declarations,
and no private declaration.  This pending exact-nine-path unstaged integration
descends from clean verified commit
`80083d045d9fc1caa6e2e1daaabf943c3550d78b`.  Projected counts are build
9,431, umbrella 775, trust 776, DAG 775 modules/1,464 internal edges, 4,986
axiom declarations, 7,139 blueprint declarations, English 16, and links 16
files/11 local links.  They remain projections until the root-owned staged
full verification.

## 2026-08-16: the nonempty raw Penrose identity reaches the zero-time rate

Added
`Boltzmann/Main/Proposition518Equation579NonemptyPenroseFiberZeroTimeRate.lean`.
A private adapter specializes the supplied nonempty raw Penrose-fiber identity
to the current sector and composes it, target by target, with the committed
pointwise finite factorization.  The result is exactly the canonical nonempty
`RepresentationAt` family required by the selected-forest endpoint.  No
empty-target normalization or global concrete-signed representation is used.

The first public theorem retains the fixed `d`, `L`, finite `rho`, and target
exponent dependencies of the all-target zero-time rate.  It derives
`s <= A 0` internally from the logarithmic cap and dimension compatibility,
then supplies the private representation family at the same epsilon.  The
second theorem derives the finite density cap from a supplied paper solution
and equation-(1.16) Maxwellian bound; the nonempty raw identity remains an
explicit premise.

The source map is equations (1.16) and (1.18), printed page 6, equations
(3.15)--(3.16) and (3.18), printed page 34, equations (5.76)--(5.77) and
(5.79), printed page 55, the corrected route toward equations
(5.81)--(5.82), printed page 56, and Step 5 on printed page 62.  No all-forest
identification, full equation (5.79), printed equation (5.81), complete
equation (5.82), Proposition 5.18, `B0`, positive-time estimate, target
positivity, uniform-in-`rho` threshold, or Theorem 1 is claimed.

The authoritative source SHA-256 is
`4790572ad9e954673e54f8c6967535c71bdffa751887be56cfd64f591b6e5630`;
the file has 197 lines and 9996 bytes, two imports, two public theorems, and
one private theorem.  This pending exact-nine-path unstaged integration
descends from clean verified commit
`3645e18161f1b6dbba75b9131d5a74d51312dbfb`.  Projected counts are build
9,432, umbrella 776, trust 777, DAG 776 modules/1,466 internal edges, 4,988
axiom declarations, 7,141 blueprint declarations, English 16, and links 16
files/11 local links.  They remain projections until the root-owned staged
full verification.

## 2026-08-16: bounded equation-(5.70) data determine nonempty raw cumulants

Added
`Boltzmann/Main/Proposition518Equation570PenroseCumulantConstruction.lean`.
Its seven public declarations expose the arbitrary finite-carrier coefficient
family, certified subset, restriction, tensor complement, complete triangular
expansion, source construction record, and terminal nonempty representation
theorem.  The sole private theorem proves bounded triangular uniqueness.

The construction record follows the exact range of equation (5.70): its
expansion identity is quantified over every finite `Q` with
`Q.card <= parameters.A 0`.  Strong induction passes that bound to every
proper subset, and the top-subset complement tensor is one.  Its separate raw
lift keeps the source order `s`, `1 <= s`, `s <= A 0`, `H0`, nonemptiness, and
ambient configuration.  The terminal derives `H0.card <= s <= A 0`; it does
not infer a coefficient from one fixed-sector aggregate.

The source map is equation (5.70), printed page 54, and the construction
through equations (5.74)--(5.79), printed page 55.  The source record is not
constructed from the initial law, and ambient-to-local Penrose locality
remains an explicit field.  No all-forest identification, empty-target
normalization, unconditional full equation (5.79), printed equation (5.81),
complete equation (5.82), Proposition 5.18, rate, or Theorem 1 follows.

The source SHA-256 is
`02316ef3ca986c520772008f85a0b973e361f4a9cfa6c5dbd354619ffc995425`;
the file has 210 lines and 9559 bytes, with one direct import, seven public
declarations, and one private theorem.  Exactly the public seven enter both
registries in source order; the private uniqueness theorem enters neither.

Static integration checks project 9,433 build jobs, 777 umbrella modules,
778 trust-audited Lean files, a 777-module/1,467-edge DAG, 4,995 axiom
declarations, 7,148 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-16: arbitrary finite targets obtain equation-(5.70) coefficients

Added
`Boltzmann/Main/Proposition518Equation570CumulantFamilyConstructor.lean`.
The module takes an arbitrary real target family on every finite label
carrier and constructs its equation-(5.70) coefficients by strong induction.
At one carrier `Q`, the recursive equation subtracts every proper-subset
tensor contribution from the target value.  Since the top-subset complement
is empty and its tensor is one, no division or nonvanishing hypothesis on the
one-particle function occurs.

The reconstruction theorem proves the complete finite subset expansion
pointwise for every `Q`, without a cardinality cap.  The empty-carrier theorem
then identifies the constructed coefficient with the supplied empty target.
This unrestricted algebra is intentionally separate from the paper-facing
Penrose record, whose physical use remains bounded by `Q.card <= A 0`.

The source map is equation (5.70), printed page 54.  The target family is not
constructed from the equation-(1.7) initial law, the original flow, or
Definition 4.8.  No relabeling naturality, raw Penrose construction, bounded
raw expansion, ambient lift, locality, dependency-package update, equation
(3.15), Proposition 5.18, rate, or Theorem 1 follows.

The source SHA-256 is
`90dd49de2e7fc1413d366214042eb554484f336920f35f6a28051a42636c1a09`;
the file has 195 lines and 8234 bytes, with one direct import, four public
declarations, and five private declarations.  Exactly the public four enter
both registries in source order; the five private helpers enter neither.

Static integration checks project 9,434 build jobs, 778 umbrella modules,
779 trust-audited Lean files, a 778-module/1,468-edge DAG, 4,999 axiom
declarations, 7,152 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-16: equation-(5.70) coefficients enter a dependency package

Added
`Boltzmann/Main/Proposition518Equation570CumulantDependencyOverride.lean`.
The module replaces only the zero-time cumulant field of a supplied
`Proposition325Dependencies` package by the unrestricted triangular family.
It exposes exact time-zero and nonzero-time equalities.  Initial-law and flow
matches, equation (3.16), equation (3.18), and the layer-zero truncation match
are definitionally unchanged.

Equation (3.15) is deliberately not claimed automatically.  Given the
original equation-(3.15) theorem, the new theorem proves an exact iff: on
every full canonical paper carrier `[s]`, for `1 <= s <= A 0`, the supplied
target must equal the original complete layer-zero cumulant expansion.  This
does not identify subset coefficients, supply reindexing coherence, or infer
the empty case.  Empty normalization is recovered only from the separate
premise that the supplied empty target is one.

The final public constructor consumes a supplied target and raw family,
bounded `hraw` for every `Q.card <= A 0`, and admissible nonempty `hlift` with
`1 <= s <= A 0`.  It returns the existing bounded equation-(5.70) Penrose
construction for the overridden package.  The raw graph expression is
unchanged because the override changes only the cumulant field.

The source map is equations (3.15)--(3.18), printed page 34; equation (5.70),
printed page 54; and equations (5.74)--(5.79), printed page 55.  No target,
raw family, bounded expansion, lift, locality theorem, all-forest range,
unconditional full equation (5.79), printed equation (5.81), complete
equation (5.82), Proposition 5.18, rate, or Theorem 1 is constructed.

The source SHA-256 is
`9672c971b7debbefb54bc06b41197cf109c0f0a30f37ad48f724216c5e19db2e`;
the file has 284 lines and 13549 bytes, with one direct import, eleven public
declarations, and one private theorem.  Exactly the public eleven enter both
registries in source order; the private time-index helper enters neither.

Static integration checks project 9,435 build jobs, 779 umbrella modules,
780 trust-audited Lean files, a 779-module/1,469-edge DAG, 5,010 axiom
declarations, 7,163 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: define the canonical finite-carrier equation-(5.70) target

Added
`Boltzmann/Main/Proposition518Equation570CanonicalFiniteCorrelationTarget.lean`.
The module pulls the existing real zero-time correlation on the canonical
`Fin s` sector back to every finite natural-number carrier through its
deterministic increasing enumeration.  The definition is total on every
finite `Q`, while its paper-facing use remains restricted to
`Q.card <= parameters.A 0`.

On the literal `paperParticleLabelSet s`, the increasing enumeration agrees
pointwise with the existing one-based paper coordinates.  Under a supplied
`MatchesOriginalFlow` witness, a separate theorem identifies the
`ENNReal.ofReal` image of this literal-carrier target almost everywhere with
the complete zero-time initial factorial series.  The second theorem retains
the existing AE strength and is not promoted to a pointwise identity.

Arbitrary finite-carrier equivalences introduce coordinate permutations.  A
new public cross-`Fin` predicate states exactly the required zero-time
correlation equivariance; conditional on it, the canonical target is natural
under every label-carrier equivalence.  The predicate itself is not
constructed from density symmetry or the original-flow API.

No theorem proves `target empty = 1`; the dependency override still requires
that normalization separately.  The module constructs no raw Penrose family,
bounded expansion, ambient lift, or locality theorem, and does not discharge
the equation-(3.15) compatibility condition.  The source map is equation
(1.11), printed page 5; equation (5.70), printed page 54; and equations
(5.74)--(5.79), printed page 55.  No unconditional full equation (5.79),
printed equation (5.81), complete equation (5.82), Proposition 5.18,
estimate, rate, or Theorem 1 follows.

The source SHA-256 is
`05ea9c765b327050f4b31889a91296d00b4e029f6bc8f621c0a9a89d6c9876a2`;
the file has 238 lines and 11071 bytes, with one direct import, five public
declarations, and five private declarations.  Exactly the public five enter
both registries in source order; the private transport mechanics enter
neither.

Static integration checks project 9,436 build jobs, 780 umbrella modules,
781 trust-audited Lean files, a 780-module/1,470-edge DAG, 5,015 axiom
declarations, 7,168 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: isolate the raw Penrose-fiber locality boundary

Added
`Boltzmann/Main/Proposition518Equation579PenroseFiberRawLocalityBoundary.lean`.
The module factors the exact raw graph sum into its self-`H0` tensor and the
full ambient residual.  Since the tensor itself factors through restriction,
residual locality implies raw locality; the converse and public iff retain an
explicit everywhere-nonzero tensor premise.

A conditional obstruction theorem takes equal-restriction configurations,
a nonzero tensor, and unequal residuals as premises.  It does not construct
counterexample data or witnesses.  The canonical fixed-sector local value is
defined using the committed zero extension, and its ambient lift is exact iff
the raw sum factors through `H0`.  A final theorem records that two supplied
ambient lifts from one global raw family force cross-sector equality for the
same finite carrier; no global family or lift is constructed.

The source map is equations (5.76)--(5.79), printed page 55.  The external
factor still compares `H1` with its full complement, so the canonical filter
and selected-support locality do not prove residual locality.  No
unconditional locality or nonlocality, equation-(5.70) family, cumulant
representation, all-paper-forest range, full equation (5.79), printed
equation (5.81), complete equation (5.82), Proposition 5.18, estimate, rate,
zero-time bound, or Theorem 1 follows.

The source SHA-256 is
`b7d7a1d6dc04ab8d39ae9941463ec1d7991bfd66cad01ab5d4a690458239e6f9`;
the file has 257 lines and 11665 bytes, two direct imports, six public
declarations, and four private theorems.  Exactly the public six enter both
registries in source order; the four helpers enter neither.

Static integration checks project 9,437 build jobs, 781 umbrella modules,
782 trust-audited Lean files, a 781-module/1,472-edge DAG, 5,021 axiom
declarations, 7,174 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: connect the canonical equation-(5.70) target to truncated correlation

Added
`Boltzmann/Main/Proposition518Equation570CanonicalFiniteTruncatedCorrelationTarget.lean`.
The module changes only the correlation field of a private dependency package
and reuses the committed increasing-enumeration construction.  Its canonical
truncated-correlation target is total on every finite carrier `Q`.  On the
literal `paperParticleLabelSet s`, a separate theorem is pointwise and
uncapped: the target is exactly `data.truncatedCorrelation s 0`.

Given the original equations (3.15) and (3.18), the next theorem proves the
full canonical-carrier aggregate compatibility only in the paper range
`1 <= s <= parameters.A 0`.  It does not extract a termwise cumulant
identity.  The existing dependency-override iff then supplies equation
(3.15) for the target's triangular cumulant family.

Under separately supplied layer-zero truncation and original-flow matches,
the last theorem retains the almost-everywhere `ENNReal.ofReal` bridge from
the same literal target to the initial factorial series.  Its binders keep
the same `s`, `1 <= s`, and `s <= parameters.A 0`; it does not strengthen
the representation to pointwise equality.

The module provides no empty normalization, permutation equivariance,
arbitrary-carrier relabeling, raw Penrose family, bounded expansion, ambient
lift, or locality.  The source map is equation (1.11), printed page 5;
equations (3.15) and (3.18), printed page 34; equation (5.70), printed page
54; and equations (5.74)--(5.75), printed page 55.  No unconditional full
equation (5.79), printed equation (5.81), complete equation (5.82),
Proposition 5.18, estimate, rate, zero-time bound, or Theorem 1 follows.

The source SHA-256 is
`a836e4f19bf2d664e21d8fa293a15eb8ab341b3ac4557feca81490d40738f225`;
the file has 181 lines and 8976 bytes, one direct import, five public
declarations, and one private definition.  Exactly the public five enter
both registries in source order; the private record update enters neither.

Static integration checks project 9,438 build jobs, 782 umbrella modules,
783 trust-audited Lean files, a 782-module/1,473-edge DAG, 5,026 axiom
declarations, 7,179 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: preserve Proposition 3.25 through the canonical Penrose checkpoint

Added
`Boltzmann/Main/Proposition518Equation570CanonicalTruncatedCorrelationPenroseCheckpoint.lean`.
The first public theorem transports the complete `Proposition325Formulae`
package to the canonical truncated-correlation override.  Equation (3.15)
uses the committed canonical-target result; equations (3.16) and (3.18) use
the existing iff transports; equation (3.17) is unchanged at every positive
layer time; and the remaining formula and finiteness fields inspect only
unchanged data.  The empty-cumulant field still requires the explicit premise
that the target equals one on the empty carrier.

The second endpoint takes a supplied raw family, its bounded equation-(5.70)
identity `hraw` for every `Q.card <= parameters.A 0`, and its exact lift
`hlift` for every `1 <= s <= parameters.A 0`, nonempty paper `H0`, and ambient
configuration.  It builds the specialized equation-(5.70) construction.  The
third endpoint projects the same witnesses to the committed nonempty
Penrose-fiber representation.

The source map is equations (3.15)--(3.18), printed page 34; equation (5.70),
printed page 54; and equations (5.74)--(5.79), printed page 55.  The module
constructs no empty normalization, raw family, bounded expansion, ambient
lift, locality, cross-sector coherence, relabeling equivariance, or
all-paper-forest range.  It proves no unconditional full equation (5.79),
printed equation (5.81), complete equation (5.82), Proposition 5.18,
estimate, rate, zero-time bound, or Theorem 1.

The source SHA-256 is
`bd4308b12df3635594a7b3f80864065e9d085057883cb1afe27674423c4d5717`;
the file has 204 lines and 9960 bytes, one direct import, three public
declarations, and two private theorems.  The public three enter both
registries in source order; the private helpers enter neither.

Static integration checks project 9,439 build jobs, 783 umbrella modules,
784 trust-audited Lean files, a 783-module/1,474-edge DAG, 5,029 axiom
declarations, 7,182 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: close the layer-zero all-`H0` finite aggregate algebra

Added
`Boltzmann/Main/Proposition518Equation579LayerZeroAggregateFiniteAlgebra.lean`.
Four public definitions record the raw Penrose-fiber aggregate, its
self-`H0` ambient-series form, the form after removing the outer filter, and
the final complement-edge inclusion-exclusion form.  All outer sums range
over every `H0 : PaperLabelSubset s`, including empty, and the definitions
are total in `s`.

The first adjacent equality transports the committed exact fiber
factorization through the complete finite `H0` sum.  The second alone uses
equation (3.16): it combines the complement tensor with the retained
initial-density tensor and collapses the outer sum at the unique
`h0Candidate`, without a nonempty exception.  It retains every `H1`, every
certified output, and the same `parameters.epsilon`.

The third equality applies equation (5.23) on each exact certified output
range.  Its signs reduce to `(-1) ^ H1.card` times the complement-edge
product.  Because the event is the non-strict close event, its Boolean
complement is strict far; equality with the printed non-strict far factor at
contact is not claimed and must be handled almost everywhere by a later
physical bridge.

The source map is equation (3.16), printed page 34; the finite equation-(5.23)
identity; and equations (5.75)--(5.79), printed page 55.  No declaration
assumes an individual cumulant representation or derives termwise facts.
The module supplies no remaining equation-(5.76) reconstruction,
series/integral interchange, initial-sector or correlation identification,
locality, all-paper-forest range, full printed equation (5.79), equations
(5.81) or (5.82), Proposition 5.18, zero-time estimate or rate, or Theorem 1.

The source SHA-256 is
`de89a86a2f0abc663701f67747f7318ddac082146161aebd0eab302e616cf0dd`;
the file has 354 lines and 16463 bytes, one direct import, seven public
declarations, and three private theorems.  Exactly the public seven enter
both registries in source order; the private helpers enter neither.

Static integration checks project 9,440 build jobs, 784 umbrella modules,
785 trust-audited Lean files, a 784-module/1,475-edge DAG, 5,036 axiom
declarations, 7,189 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: isolate the aggregate initial-series source boundary

Added
`Boltzmann/Main/Proposition518Equation579AggregateInitialSeriesBoundary.lean`.
The first public definition names the real form of the literal initial
factorial series in equations (5.74)--(5.75).  The first predicate states the
remaining almost-everywhere source identity between that series and the
complete `H1` inclusion-exclusion aggregate on every
`1 <= s <= parameters.A 0`.

The second predicate states the desired aggregate-only representation: the
complete raw Penrose aggregate, whose finite construction retains every
`H0` including empty, equals the complete layer-zero cumulant expansion
almost everywhere on the same capped carriers.  It contains no individual
subset representation.

The public theorem proves the two predicates equivalent under supplied
`h315`, `h316`, `h318`, `hzero`, and `hflow`.  Equation (3.16) supplies the
exact finite passage from the raw aggregate to inclusion-exclusion;
equations (3.15) and (3.18) identify the canonical truncated target with the
complete cumulant aggregate; and the truncation/original-flow bridge
identifies that target almost everywhere with the real initial series.  Both
directions remain aggregate-only and retain the same `parameters.epsilon`.

The source identity itself remains unproved.  No declaration reconstructs
the equation-(5.76) head/head and head/tail factors, exchanges the finite
`H1` sum with the tail integrals or particle-number series, identifies the
dependency initial density with the supplied initial law, or upgrades the
strict-to-closed contact bridge to pointwise equality.  No individual
cumulant representation, locality, full equation (5.79), equation (5.81),
equation (5.82), Proposition 5.18, zero-time estimate or rate, or Theorem 1
follows.

The source SHA-256 is
`3e622cbcbf70de6236895df5006c25c04c8985a5811f977b7b905174df4c0c13`;
the file has 228 lines and 11526 bytes, two irredundant direct imports, four
public declarations, and one private theorem.  Exactly the public four enter
both registries in source order; the private AE-to-real helper enters
neither.

Static integration checks project 9,441 build jobs, 785 umbrella modules,
786 trust-audited Lean files, a 785-module/1,477-edge DAG, 5,040 axiom
declarations, 7,193 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: prove the fixed-`n` equations-(5.76)--(5.77) identity

Added
`Boltzmann/Main/Proposition518Equation576FixedNInclusionExclusion.lean`.
Its sole public theorem evaluates the exact signed finite sum over every
`H1 : PaperLabelSubset s` at one fixed tail cardinality `n`.  The external
indicator, `(-1) ^ H1.card`, complement possible-edge product, and exact
retained-tail coverage integral remain visible in the statement.  The same
`epsilon` is used by every external, complement, tail-coverage, and final
nonoverlap factor.

The proof reduces the finite Boolean sum by inclusion-exclusion.  For each
`H1`, it proves the tail integrand measurable and dominated by the integrable
normalized product density, then legally commutes the finite `H1` sum with
the ordinary real tail integral.  The fixed-`H1` scalar remains exactly the
real form of the existing nonnegative integral on the closed tail
nonoverlap domain.

The final equality holds almost everywhere in the visible configuration for
`0 < epsilon`.  Closed and strict separation are identified only away from
contact-null sets, including through the measure-preserving head/tail split;
there is no pointwise contact claim.  The endpoint is the unrestricted tail
integral of the closed full nonoverlap indicator on
`appendConfiguration z zTail`, so head--head, tail--tail, and head--tail
pairs are all present.

This closes only the fixed-`n` equations-(5.76)--(5.77) Boolean/integral
identity on printed page 55.  It does not sum over `n`, introduce factorial
or grand-canonical weights, use an initial law or equation (3.16), sum over
`H0`, reconstruct a raw aggregate, represent an individual cumulant, or prove
an all-forest formula.  No unconditional full equation (5.79), equation
(5.81), equation (5.82), Proposition 5.18, zero-time estimate, quantitative
rate, or Theorem 1 follows.

The source SHA-256 is
`69e9a1ca5a8adaa136b33b73bd2ef5989f582f884dc3a805e5e3ea7182bb00a7`;
the file has 1222 lines and 55845 bytes, one direct import, one public theorem,
and 26 private declarations.  Exactly the public theorem enters both
registries; the private helpers enter neither.

Static integration checks project 9,442 build jobs, 786 umbrella modules,
787 trust-audited Lean files, a 786-module/1,478-edge DAG, 5,041 axiom
declarations, 7,194 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: construct the aggregate initial factorial-series identity

Added
`Boltzmann/Main/Proposition518Equation579AggregateInitialSeries.lean`.
Its sole public theorem constructs the previously isolated
`Proposition518Equation579AggregateInitialSeriesIdentity data initial`
predicate from exactly equation (3.16) and `data.MatchesInitialLaw initial`.
It needs no equation-(3.15) or (3.18), layer-zero truncation match, or
original-flow match.

For each fixed `n`, the proof combines the full visible `f^A(0)` tensor, the
exact real grand-canonical weight, and the complete finite sum over every
`H1`.  Equation (3.16) and the initial-law match identify the tensor and
density.  Correlation rescaling, activity, coverage, full nonoverlap, and the
initial sector all use the same `parameters.epsilon`.  The complete native
fixed-sector value is proved finite before the `toReal`/`ofReal` recovery.

The existing coefficient summability permits the countable real `tsum` to
commute with the finite `H1` sum.  Countable almost-everywhere intersection
retains all fixed-`n` identities simultaneously; termwise nonnegativity and
`ENNReal.ofReal_tsum_of_nonneg` recover the native initial series.  The final
paper/zero-based coordinate transport remains almost everywhere.  No
infinite particle-number sum is interchanged with a tail integral.

The resulting boundary is constructed on every capped sector in its
definition, and the internal analytic identity holds for every `s`.  This is
still an aggregate-only source result: it derives no individual `H0` formula
and makes no termwise inference or pointwise contact claim.  The raw aggregate
cumulant representation does not follow without separately applying the
existing conditional iff with `h315`, `h318`, `hzero`, and `hflow`.

No empty-cumulant normalization, locality, factor-through or cross-sector
coherence, all-paper-forest range, unconditional full equation (5.79),
equation (5.81), equation (5.82), Proposition 5.18, zero-time estimate or
rate, or Theorem 1 follows.  The source map is equation (3.16), printed page
34, and equations (5.74)--(5.79), printed page 55.

The source SHA-256 is
`e6c39cfa3ccd1b540a1ba92a077ba7cd4c9e4e06055e15c95f5f403ec62d6238`;
the file has 726 lines and 33257 bytes, two direct imports, one public theorem,
and 20 private declarations.  Exactly the public theorem enters both
registries; the private helpers enter neither.

Static integration checks project 9,443 build jobs, 787 umbrella modules,
788 trust-audited Lean files, a 787-module/1,480-edge DAG, 5,042 axiom
declarations, 7,195 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: construct the raw aggregate cumulant representation

Added
`Boltzmann/Main/Proposition518Equation579RawAggregateCumulantRepresentation.lean`.
Its sole public theorem composes the constructed aggregate initial-series
identity with the existing aggregate equivalence.  It assumes exactly
equations (3.15), (3.16), and (3.18), the layer-zero truncation match, the
original-flow match, and the initial-law match, exposed respectively as
`h315`, `h316`, `h318`, `hzero`, `hflow`, and `hinitial`.

Equation (3.16) and `hinitial` first inhabit the aggregate source predicate.
The forward direction of the established iff then identifies the complete
raw all-`H0` Penrose sum with the complete layer-zero cumulant expansion on
every capped canonical carrier.  The conclusion is almost everywhere and
retains every `H0`, including empty, every `H1`, every certified output, and
one unchanged `parameters.epsilon`.

This is a composition of aggregate identities, not a recovery of their
summands.  No equality for an individual `H0` is inferred, and no
`RepresentationAt` family or termwise equation-(5.79) formula is produced.
The empty raw summand is present but is not separately normalized.  There is
no factor-through, locality, cross-sector coherence, permutation
equivariance, raw lift, or all-paper-forest conclusion.

Consequently equations (5.81) and (5.82), Proposition 5.18, the actual
zero-time estimate or rate, the missing `B0` estimate, positive-time control,
and Theorem 1 remain open.  The source map is equations (3.15)--(3.16) and
(3.18), printed page 34; equation (5.70), printed page 54; and equations
(5.74)--(5.79), printed page 55.

The source SHA-256 is
`335a248cea3a46f8962471a563716d3848e33fd545b2064808b10e3248f72aae`;
the file has 79 lines and 3665 bytes, one direct import, one public theorem,
and no private declarations.  Exactly the public theorem enters both
registries.

Static integration checks project 9,444 build jobs, 788 umbrella modules,
789 trust-audited Lean files, a 788-module/1,481-edge DAG, 5,043 axiom
declarations, 7,196 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: normalize the empty equation-(5.79) Penrose fiber

Added
`Boltzmann/Main/Proposition518Equation579EmptyPenroseFiberNormalization.lean`.
Its first public theorem proves, pointwise for arbitrary `d`, `s`, data,
configuration, and `H0` with empty value, that the raw filtered Penrose-fiber
graph sum is exactly one.  It has no sector-cap or dimension premise and
requires no equation-(3.15), equation-(3.16), initial-law match, aggregate
representation, or empty-cumulant convention.

The proof is structural.  The empty candidate forces `H1` and the selected
support to be empty; reachability preservation forces the input graph to be
empty; equation (5.20) makes all possible edges forbidden; and the unique
empty output has multiplier one.  The empty tensor, external indicator, and
retained-to-tail coverage product are one.  The residual grand-canonical
series is exactly the partition series and cancels its inverse, using only
the positive diameter and normalized density already stored in the records.

The second public theorem consumes exactly
`Proposition325EmptyCumulant data` and combines the raw pointwise identity
with the equation-(3.15) convention `E_empty = 1`.  It thereby constructs the
historical capped, almost-everywhere
`Proposition518Equation579EmptyPenroseFiberCumulantNormalization data`
predicate.  This hypothesis is not needed by the raw theorem itself.

No nonempty individual-`H0` representation is proved, and no summand is
inferred from the aggregate representation or recovered by aggregate
inversion.  No all-target or nonempty termwise equation (5.79), equation
(5.81), equation (5.82), Proposition 5.18, zero-time or positive-time rate,
or Theorem 1 follows.  The source map is equations (5.76)--(5.79), printed
page 55, and the empty convention in equation (3.15), printed page 34.

The source SHA-256 is
`61c0118a2a1980b59076d7f207bb6be9ddf3e227b8f67c75154a4ca3f4afc6ce`;
the file has 475 lines and 21176 bytes, two irredundant direct imports, two
public theorems, and 13 private declarations.  Exactly the public two enter
both registries in source order; the private declarations enter neither.

Static integration checks project 9,445 build jobs, 789 umbrella modules,
790 trust-audited Lean files, a 789-module/1,483-edge DAG, 5,045 axiom
declarations, 7,198 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.

## 2026-08-17: derive the layer-zero rate from the raw aggregate

Added
`Boltzmann/Main/Proposition518Equation579RawAggregateCumulantRate.lean`.
Its public declarations, in source order, are
`layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum_of_rawAggregate`,
`exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_rawAggregate_fixedScales`,
and
`exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_initialLaw_fixedScales`.
The first assumes equation (3.16), the complete raw aggregate representation,
and `1 <= s <= parameters.A 0`.  It bounds the actual
layer-zero cumulant gap by the exact finite sum of
`equation579H0SelectedPreAbsorptionIntegralSum data H0` over every nonempty
canonical `H0`.

The proof transports the aggregate equality almost everywhere to paper
coordinates and rewrites only the complete aggregate.  It splits the raw
finite sum at the empty carrier, uses the structural theorem that the raw
empty graph factor is one, and therefore identifies the full empty summand
with `oneParticleTensorComplement (data.fA 0) empty z`.  It then bounds each
remaining raw term by the selected-forest majorant.  No individual cumulant
identity is projected from the aggregate equality, and no `RepresentationAt`
family or `Proposition325EmptyCumulant` premise is used.

Equation (3.16) supplies measurability of `data.fA 0`; the existing selected
majorant is measurable.  These facts justify the finite-sum extended-integral
step and identify its terms with the exact pre-absorption integral sums.
There is no infinite sum--integral interchange.

The second public theorem applies the existing all-nonempty-`H0` threshold to
obtain the fixed-scale epsilon-power gap rate directly from `h316` and the raw
aggregate representation.  The third constructs that representation
internally from exactly `h315`, `h316`, `h318`, `hzero`, `hflow`, and
`hinitial`, and reaches the same rate.  Both retain one unchanged
`parameters.epsilon`; the sector is nonempty and lies in the logarithmic
range, while the cap premise is derived internally.

This closes the aggregate-only layer-zero gap route, not the genuine
zero-time `correlationErrorL1` rate.  The excluded-overlap estimate and its
finite power absorption remain downstream in Step 5 on printed page 62.  No
termwise full equation (5.79), equation (5.81), equation (5.82), Proposition
5.18, missing `B0` estimate, positive-time estimate, or Theorem 1 follows.
The source map is equations (3.15), (3.16), and (3.18), printed page 34;
equation (5.70), printed page 54; equations (5.74)--(5.79) and the
selected-forest estimates toward equations (5.80)--(5.82), printed pages
55--56; and the downstream zero-time decomposition on printed page 62.

The source SHA-256 is
`1cf12af50355affd18a8c67abea6e0f4873dc21a4a23013a670cba06814eee68`;
the file has 386 lines and 18276 bytes, three irredundant direct imports,
three public theorems, and eight private declarations.  Exactly the public
three enter both registries in source order; the private declarations enter
neither.

Static integration checks project 9,446 build jobs, 790 umbrella modules,
791 trust-audited Lean files, a 790-module/1,486-edge DAG, 5,048 axiom
declarations, 7,201 blueprint declarations, English 16, and links 16 files/11
local links.  These remain projections until the root-owned staged full
verification.
