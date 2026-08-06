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
