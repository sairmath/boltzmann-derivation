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
