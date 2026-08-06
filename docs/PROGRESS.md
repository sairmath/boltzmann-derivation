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
