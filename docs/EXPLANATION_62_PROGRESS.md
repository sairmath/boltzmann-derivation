# Explanation batch 62: actual visibility, degree and BondBetween

This batch consumes batch 61 without changing its source or the earlier
fixed-output and selected-cut results. All output data are the actual
standalone restrictions constructed by Definition 8.3.

## Results

- `p1218_selectedCut_seesAtom_iff` proves both directions of visibility
  between selected atoms in the actual relined general-cut incidence. The
  port identity is literal. Exact selected segment membership supplies the
  target carrier; actual parent paths reflect to strict original paths.
  Totality along each serial branch and acyclicity rule out visibility in
  the opposite direction. No original one-step bond reflection is asserted.
- `p1218_actual_free_output_seesAtom_iff` lifts that result to the actual
  standalone free output through its literal atom and port decoders. Its
  private restriction proof transports directed serial steps and chains.
  Every intermediate edge's retention is derived from complete-component
  connectivity before lifting it. This includes inherited end ports.
- `p1218_stageFour_second_free_degree` proves that every native atom of the
  second standalone free output, on its whole carrier, has exactly the
  degree of its literal original atom in `S`. The proof constructs the
  finite bijection of nonfixed ports from batch 61 and uses the existing
  original piece-degree theorem.
- `p1218_stageFour_second_free_bondBetween_iff` proves exact equivalence of
  the native whole-component `CutComponent.BondBetween` predicate and the
  original retained-piece predicate. Both atoms are identified by the
  composition of the literal output atom decoders. Both witness ports are
  decoded or lifted through those same actual outputs. Native visibility
  implies a bond in the first fixed output, so its original segment is
  intact and the proved fixed-state exchange is the identity there.

The BondBetween theorem is for the existing predicate used by the pair
shape consumers. It does not claim an isomorphism of all individual raw
bond edges or reconstruct links between separate outputs. It is proved
from directional visibility and exact endpoint witnesses, not from port
counts or the absence of empty edges. No new definition or target record
is introduced.

## Verification and remaining work

Each new source passed Lean 4.32.1 with `--trust=0`, warnings as errors and
auto-implicit variables disabled, with default proof budgets. A targeted
axiom audit covers all four public declarations; each uses only `propext`,
`Classical.choice`, and `Quot.sound`. Frozen dependencies were reused from the local build.

The new results supply actual degree and pair-connectivity consumers.
Subsequent-cut stability, native branch replay, UD/NoTwo, Stage 4 iteration,
termination, loss charging and the error-top conclusion still require their
remaining proofs. The complete Chapter 12 and Chapter 13 producer-to-
conclusion chains are not yet closed. No Chapter 14--15 or Proposition 3.25
source was edited.
