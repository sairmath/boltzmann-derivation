# Compatibility options for the Lean v4.35.0 / module-system port

`lakefile.toml` sets the options below in `leanOptions`, for every module of
the package. They change elaboration, linting and name visibility, not what
the kernel checks. The strict flags `warningAsError = true` and
`autoImplicit = false` stay in force. Deprecation warnings stay on
(`linter.deprecated` is not set); deprecated names were renamed instead.

| Option | Value | Why |
|---|---|---|
| `weak.linter.style.haveILetI` | `false` | Mathlib's style linter flags `haveI`/`letI` in proofs, which is a build error under `warningAsError`. The library has thousands of such uses. The `weak.` prefix ignores the option where Mathlib's linter is not loaded. |
| `backward.privateInPublic` | `true` | With the module system, a public statement or an exposed (`@[expose]`) definition body may not refer to a `private` declaration. This option exports those private declarations without making their names accessible, as before the port. |
| `backward.privateInPublic.warn` | `false` | Silences the warning that `backward.privateInPublic` emits at each such access; under `warningAsError` the warning would be an error. |
| `backward.isDefEq.respectTransparency` | `false` | Since Lean 4.33–4.35, unification no longer raises the transparency to `.default` when it compares implicit arguments, so some `rw`/`simp` rewrites stopped matching. |
| `backward.isDefEq.respectTransparency.types` | `false` | The same change for the check that a metavariable's type matches the term assigned to it. |
| `backward.isDefEq.respectTransparency.instanceSearchTypes` | `false` | The same change during instance search. Without it, `Subtype s` for a set `s : Set α` no longer gets `Subtype` instances or the coercion to `α`. |
| `synthInstance.maxHeartbeats` | `40000` (default 20000) | Mathlib v4.35's instances for `EuclideanSpace` produce larger instance-search problems on the phase spaces built from it (`PhasePoint`, `Configuration`), for example `ContinuousSMul ℝ (PhasePoint d)`, which every derivative of a phase-space-valued map needs. |
| `synthInstance.maxSize` | `256` (default 128) | For the same reason, the instance terms for `SigmaFinite volume` on Pi types over `PhasePoint` and for `SFinite (volume.prod μ)` are larger than 128. |

The two instance-search options are package-wide rather than
`set_option … in` on each affected declaration, because hundreds of files use
Pi or product volumes or derivatives on these spaces.

## `private` instances and `@[simp]` lemmas

Under the module system, an instance or a `@[simp]` lemma declared `private` is
not active in the modules that import its file. Before the port it was:
`private` hid only the name. To keep that behaviour, the port removes `private`
from such declarations without changing their statements or proofs. A few
names keep `private` because several files declare them privately, each for
its own use; where such a private copy clashes with a public declaration of
the same name in an imported module, the private copy is renamed (for example
`moleculeNonrootVolume_sigmaFinite_local`).
