# Palomar branch status (stopped 2026-10-06)

Work on `palomar/format` was stopped on request. No build is running. This note
records where the build stopped and how to resume.

## What is on the branch

- Toolchain: Lean `v4.35.0-rc3` with Mathlib `v4.35.0-rc3`. Every file is in
  the module system.
- The branch is pruned to the Theorem 1 import closure: 7,474 modules, and an
  umbrella `Boltzmann.lean` of 7,476 lines.
- The mechanical sweep is applied: verified deprecated renames and the known
  Mathlib API changes.
- Compatibility options are set in `lakefile.toml` `leanOptions`; see
  `COMPAT_OPTIONS.md`. Two of them are package-wide instance-search limits:
  `synthInstance.maxHeartbeats 40000` and `synthInstance.maxSize 256`.
- Source fixes from build waves 1–3 are committed.

## Build passes (`tools/palomar/build.py`, 2 slots)

| Pass | Wall | Built | Failed | Skipped |
|---|---|---|---|---|
| 1 | 26 min | 555 | 18 | 6,901 |
| 2 | 9 min | 148 | 25 | 6,746 |
| 3 | 4 min | 104 | 12 | 6,655 |
| 4 (stopped) | 25 min | 831 | 6 | 35 |

Pass 4 rebuilt everything because the compiler flags changed (the
instance-search limits were added). It was stopped after processing 872
modules; 6,602 modules were not reached. Only the 831 modules built in pass 4
count as built under the current flags; records from earlier passes are not
reused. On the 731 modules built both before and in pass 4, pass 4 took 0.65×
the wall time (median 1.68 s against 2.99 s), so the larger instance limits
did not slow the build down.

The 6 pass-4 failures:

- `ExactPenroseClusters` and `CanonicalCReductionIncidenceIso` were the two
  compiles running when the build was stopped. They were interrupted, not
  broken.
- `Definition73PrintedPhaseRadiusCoordinates` and `Definition73RadialTimeKernel`
  use the deprecated `restrict` through field notation. `autofix.py`
  renames it to `domRestrict`.
- `Definition73RadialContactDilation`: `Measure.map_smul` now needs an
  `AEMeasurable` argument, which shows up as an unsolved `hf` goal. Pass
  `Measure.map_smul _ <measurable>.aemeasurable`.
- `DisjointUnionAtomFreeSummand`: three "No goals" errors at lines 266, 626 and
  1386. A preceding tactic now closes the goal, so the trailing tactic should
  be removed after checking each site.

## Failure categories seen so far (all fixed in source where they occurred)

- Deprecated names the sweep could not see: field notation (`hf.restrict`),
  and lemmas whose statements changed (`IsAcyclic.path_unique`).
- `Measure.map_smul` now takes an `AEMeasurable` argument.
- Tactics now close goals earlier. This shows up as "No goals" on a trailing
  `rfl`/`congr`/`simp`, or as the `unnecessarySeqFocus` or `unreachableTactic`
  linter on `convert … <;> tac`.
- Term-mode `by` blocks now get stuck on metavariables. Fix by stating the
  argument or the type (`(Finset.card_pos (s := …)).mp`, `(… : Bool)`).
- Decidable-instance mismatches on `Finset.filter` membership. Prove the
  membership with `simp only` instead of `Finset.mem_filter.mpr`.
- Instance-search limits on `EuclideanSpace`-based spaces. These are now
  handled by the package-wide options.

## Challenge (not finished)

`tools/palomar/challenge/assemble_challenge.py` ports cc's v4.32.1 draft
assembler to the module form. It writes the `module` header, `public import`s
of Mathlib, the two `meta import`s needed by the `run_cmd` cache resets, the
module doc and `@[expose] public section`. It reads declaration ranges from the
build with its `ranges` subcommand, and it copies `set_option … in` lines that
sit directly above a declaration.

It has not been run end to end. The `ranges` step needs the 31 statement
modules built under the current flags, and when it was tried
`TheoremOneClassicalStatement` had not yet been rebuilt in pass 4.

Still to do, decided by the coordinator: make `Challenge.lean`
self-contained. Put every package `leanOption` that affects elaboration
(including `relaxedAutoImplicit`, but not `warningAsError`) as a file-level
`set_option` at the top, and say so in the module docstring.

## To resume

1. Fix the four open failures above.
2. Resume the build with `python3 tools/palomar/build.py --jobs N`. It reuses
   every module recorded as built under the same input hash. The default
   `--jobs` is now 6 (commit `6a3aa70c1`, made in the main session); this
   agent only ever ran `--jobs 2`.
3. Repeat the fix waves: `python3 tools/palomar/autofix.py --show-other`, then
   `--apply`, then manual fixes. Every failing log is kept in `logs/failed/`.
4. Finish the Challenge:
   - run `assemble_challenge.py ranges` then `assemble`;
   - add the file-level options;
   - compile it;
   - re-derive its minimal Mathlib imports;
   - add `Challenge.lean`, `Solution.lean` and `comparator.json` at the root,
     with `lean_lib`s `Challenge` and `Solution`.
5. Run Comparator once the closure builds. The toolchain's built-in
   `lake comparator` accepts `--challenge-from-export` and
   `--solution-from-export`. Generate the exports with the toolchain's
   `leanexport` against the prebuilt objects, and run the bundled `nanoda_bin`
   (`--paranoid`). Time the export, the kernel replay and the NanoDa replay.
6. Copy `formalization.yaml`, `LICENSE` and `README.md` from the scratchpad
   draft.
