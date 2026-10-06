# Compatibility options for the Lean v4.35.0-rc3 / module-system port

`lakefile.toml` sets the options below in `leanOptions`. They apply to every
module of the package, so Palomar's Lake build, `tools/palomar/build.py` (which
passes each `leanOptions` entry as `-Dname=value`) and the Challenge/Solution
modules all elaborate the same way. They change elaboration and name
visibility only. Proofs are still checked by the kernel, and the strict flags
stay in force: `--trust=0`, `warningAsError = true`, `autoImplicit = false`.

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

Evidence: all eight pilot failures of these kinds were re-compiled from the
unmodified ported sources with these options passed as `-D` flags, and each
compiled with 0 errors. That covers the six unification cases plus the
`haveI`/`letI` and private-declaration examples (`FrozenGainLossFlow`,
`BoundedFinsetWords`, `CollisionMeasure`). The pilot's own fixes are real
source changes; they are kept and do not depend on these options.

Removing an option later: delete its entry, rebuild with `build.py` (it reuses
nothing whose flags changed), then fix what the build reports.
`autofix.py` fixes two of the cases mechanically: it removes `private` from
declarations used in public scope, and changes `haveI`/`letI` to `have`/`let`.
The unification cases need manual edits; in the pilot they were `simp only`,
`erw`, a term proof, `congr`, or `↥s` in place of `Subtype s`.
