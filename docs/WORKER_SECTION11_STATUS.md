# Section 11 worker status

## Scope and baseline

Work is in progress on local branch `milestone/section11-toy-algorithms`, based
on `0bff1e4743fd2863175ad69bbc8b97fe1dc40a3d`. No push or merge is authorized by
the latest local-only instruction. Production changes are confined to the
`Boltzmann/Molecule/Cutting/Toy*.lean` modules.

The locked source is arXiv:2408.07818v3, printed pages 99--123. The source PDF
SHA256 is `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The preceding cutting conventions and Proposition 10.4 were read alongside
the complete locked section. Existing cut, UP, regularity, elementary-piece,
port, segment, and component definitions are reused.

## Proved combinatorial results

- Model I: an actual complete run exists; every ordered refinement is
  elementary; the degree-four count is exactly one; the degree-thirty-three
  count is at least `(|U| - 1) / 5`. Equations (11.2)--(11.4) count the same
  actual operations and output refinements.
- Model I plus: an actual complete run exists for the source's positive
  crossing parameter. Every refinement is elementary, the degree-four count
  is bounded by the original component count of `X`, and the degree-thirty-three
  count is at least `(|X| - 1) / 5 - comp(X)`. The stronger intermediate bound
  `count4 + splitCount <= comp(X)` and equation (11.7) are proved from an
  injection of actual cut markers into original childless atoms.
- Toy UP and DOWN: actual finite executions, monotonicity, elementary output
  types, sigma conservation, degree-four counts, and the exact zero-thirty-three
  criterion are proved through the existing UP implementation and an explicit
  reversal of the same incidence identities.
- Lemmas 11.6, 11.8, and 11.16: actual boundary/component maps, connected-cut
  degree changes, greedy restoration, and connected no-bottom two-mark
  selection are proved. The selection theorem also works on the current
  surviving carrier.
- Model II local loop: the connected closure `B` consists of the selected
  region and the specified original degree-three components. Actual region
  sweeps and degree-two cleanup cut exactly `B`. Equation (11.12), including
  its exact maximum and constants, follows from conservation of the original
  atoms in the chronological cuts. No per-output uniqueness claim is inferred
  from a total identity. Equations (11.13)--(11.15) are proved for the literal
  carrier retaining exactly the complement components with at least two
  degree-three atoms.
- Model III: every complete actual two-phase run is elementary, has exactly
  one degree-four output for the positive crossing parameter, and satisfies
  `count33 >= twoConnections / 2`, hence equation (11.17). Each original
  two-connection has two distinct actual lower children; their chronological
  cuts force a degree-thirty-three witness. At most two such witnesses can
  be charged to any one output by injection into its lower atom's top ports.
- Layer selection: the actual maximum selections and inequalities
  (11.18)--(11.20), exceptional-component bounds, upper forest construction,
  and root-path component bounds have been proved. The root transport uses
  the existing exact Definition 3.20 clause B, without requiring an atom
  on every line at every layer.

## Outstanding work

This document does not certify completion of Section 11. The following are
local work items, not conclusions assumed as upstream hypotheses:

1. Complete Model II's one-mark component cleanup and iteration, including
   the initial free-piece DOWN run on the extracted lower carrier. Using
   `degreeIn D` in the original raw molecule would incorrectly turn its
   crossing ends into fixed ends; the free-piece realization must preserve
   the existing `piecePortForm` semantics.
2. Resolve the exact paired-bond count in Proposition 11.24. A particle line
   counted below the upper layer can have no upper atom and still be a root
   line above it. The existing exact clause B bounds such lines by the upper
   crossing count; it does not make that count zero. The diagnostic currently
   checked in the toy modules does not satisfy the quantitative separation
   and is not a counterexample to the complete paper proposition.
3. Finish the umbrella and both public declaration registries, run the full
   verification script, and record the final source/declaration inventory
   and verification-log hashes below.

## Explicit upstream and source interfaces

`NoTwoOvSegments` remains an explicit input. These results do not close or
claim Proposition 10.4. Other existing structural inputs, where needed,
include line-path well-formedness, parent acyclicity, two top and two bottom
ports, the C-molecule condition, layer well-formedness, and the displayed
tree/forest and no-fixed-end conditions.

The incidence-level toy definitions state the combinatorial part of the
paper's simplifications. The phase-space assertion that all degree-thirty-three
pieces are good, and the source `H0` condition, are not proved by these
incidence theorems. The exact Definition 9.4 support restrictions and the
original initial-cumulant interface must remain visible in any future
attachment to the full physical statement.

## Verification policy

Every production module is compiled with
`--trust=0 -DwarningAsError=true -DautoImplicit=false`. No project axioms,
incomplete proofs, unsafe declarations, native decision procedure, partial
definitions, or implementation overrides are permitted. The project trust
scan has passed during development; the final full verification is pending.

Final commit, source, declaration, and verification inventories will be
recorded here after integration and verification.
