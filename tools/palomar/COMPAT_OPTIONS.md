# Compatibility options for the Lean v4.35.0 / module-system port

`lakefile.toml` sets the options below in `leanOptions`. They apply to every
module of the package, so a Lake build and the Solution elaborate the same way.
`Challenge.lean` repeats the options that affect elaboration with `set_option`,
because Palomar compiles the Challenge outside the project's Lake plan. It sets
`warningAsError` to `false`, since its deliberate `sorry`s would otherwise be
errors, and leaves out the linter option `weak.linter.style.haveILetI` and the
pretty-printer option `pp.unicode.fun`, which do not change any declaration.
The options change elaboration, linting and name visibility, not what the
kernel checks: the export of the Solution is replayed through Lean's kernel and
independent kernels (Palomar makes the exports and runs the kernels itself;
the local template check leaves both to `lake comparator`). The strict flags stay in force for the development:
`warningAsError = true`, `autoImplicit = false`.

Deprecation warnings stay on, so `linter.deprecated` is not set. Deprecated
names are renamed instead (`tools/palomar/sweep_api.py`, then `autofix.py`
for anything the build reports).

| Option | Value | Why |
|---|---|---|
| `weak.linter.style.haveILetI` | `false` | Mathlib's style linter (on by default, `Mathlib/Tactic/Linter/HaveILetI.lean`) flags `haveI`/`letI` in proofs. Under `warningAsError` that is a build error. There are about 2,950 uses in the Theorem 1 closure. In the pilot it caused 24 errors in 15 of 200 modules. The `weak.` prefix ignores the option where Mathlib's linter is not loaded. |
| `backward.privateInPublic` | `true` | With the module system, a public statement or an exposed (`@[expose]`) definition body may not refer to a `private` declaration. The error is "Unknown identifier … would need to be public". A static scan finds 514–661 closure files with 1,113–1,587 such private declarations; the pilot hit 6 of 200 modules. This core option exports those private declarations without making their names accessible, which is how they behaved before the port. |
| `backward.privateInPublic.warn` | `false` | Silences the warning `backward.privateInPublic` emits at each such access. The warning would otherwise be an error under `warningAsError`. |
| `backward.isDefEq.respectTransparency` | `false` | Since Lean 4.33–4.35, unification no longer raises the transparency to `.default` when it compares implicit arguments. Some `rw`/`simp` rewrites stopped matching as a result, for example `rw [nodeEquivOfEq_address]` and `simp only [Walk.length_copy]`. |
| `backward.isDefEq.respectTransparency.types` | `false` | The same change for the check that a metavariable's type matches the term assigned to it. For example, `rw [blocks]` no longer matched equation lemmas whose argument types unfold through a definition. |
| `backward.isDefEq.respectTransparency.instanceSearchTypes` | `false` | The same change during instance search. Without it, `Subtype s` for a set `s : Set α` no longer gets `Subtype` instances or the coercion to `α`, because `Set α` is not unfolded to `α → Prop`. |
| `synthInstance.maxHeartbeats` | `40000` (default 20000) | Mathlib v4.35's instances for `EuclideanSpace` produce larger instance-search problems on the phase spaces built from it (`Position`, `Velocity`, `PhasePoint = Position × Velocity`, `Configuration = Fin N → PhasePoint`). `ContinuousSMul ℝ (PhasePoint d)` and `ContinuousSMul ℝ (Configuration d N)` now need 20k–40k heartbeats. These instances are required by every derivative (`HasDerivWithinAt`, `fderiv`) of a phase-space-valued map, including `OriginalFreeFlightAt` in the Theorem 1 statement. |
| `synthInstance.maxSize` | `256` (default 128) | For the same reason, the instance terms for `SigmaFinite volume` on Pi types over `PhasePoint` and `SFinite (volume.prod μ)` are larger than 128 (sizes of 131 and above were observed), so instance search rejected them. This affects every Pi or product volume on these spaces (`volume_measurePreserving_piCongrLeft`, `volume_pi`, Tonelli on `Velocity × CollisionNormal`). `Configuration` and `GrandCanonical` in the statement need it too. |

The two instance-search options are package-wide instead of being added as
`set_option … in` on each affected declaration. About 614 closure files use Pi or
product volumes and 124 use derivatives, so the local form would add hundreds of
option lines, including some inside the Challenge closure. Package-wide options also
elaborate the Challenge and the Solution identically. A declaration that still fails
with these values gets a local doubling, listed below.

Local instance-option overrides (declarations that need more than the package values): none.

Evidence: all eight pilot failures of these kinds were re-compiled from the
unmodified ported sources with these options passed as `-D` flags, and each
compiled with 0 errors. That covers the six unification cases plus the
`haveI`/`letI` and private-declaration examples (`FrozenGainLossFlow`,
`BoundedFinsetWords`, `CollisionMeasure`). The pilot's own fixes are real
source changes; they are kept and do not depend on these options.

Removing an option later: delete its entry, rebuild with `lake build` (Lake rebuilds
every module whose options changed), then fix what the build reports.
`autofix.py` fixes two of the cases mechanically: it removes `private` from
declarations used in public scope, and changes `haveI`/`letI` to `have`/`let`.
The unification cases need manual edits; in the pilot they were `simp only`,
`erw`, a term proof, `congr`, or `↥s` in place of `Subtype s`.

## `private` instances and `@[simp]` lemmas

Under the module system, an instance or a `@[simp]` lemma declared `private` is not
active in the modules that import its file. Before the port it was: `private` hid
only the name, and the instance or simp attribute applied in every importing file.
To keep that behaviour, the port removes `private` from 340 such declarations
(instances, and theorems or definitions tagged `@[simp]`). It does not change their
statements or proofs. Eleven names keep `private`: seven names that several files
declare privately, each for its own use, and four anonymous instances on file-local
types.
