# Building and checking the library

The library has 10,419 Lean modules, all imported by the
[umbrella `Boltzmann.lean`](../Boltzmann.lean). The import closure of the main theorem,
`Boltzmann.Main.TheoremOneClassicalHolds`, has 7,474 of them. Every module is
compiled with Lean v4.35.0, mathlib v4.35.0 and the options of
[`lakefile.toml`](../lakefile.toml) (`autoImplicit = false`,
`warningAsError = true`, and the compatibility options of the module-system
port described in [COMPAT_OPTIONS](COMPAT_OPTIONS.md)).

## With Lake

```sh
lake exe cache get                                   # precompiled mathlib
lake build Boltzmann.Main.TheoremOneClassicalHolds   # Theorem 1 and what it uses
lake env lean Verify.lean                            # statement and axioms
```

`lake build` without a target builds all 10,419 modules, and
`bash scripts/verify.sh` then runs the complete gate: the build, the umbrella
and trust checks, the import layers, the tracked axiom audit
([`scripts/AxiomAudit.lean`](../scripts/AxiomAudit.lean)), the documentation
checks and the declaration registry
([`blueprint/lean_decls`](../blueprint/lean_decls)).

A cold build is a long computation. On the maintainers' workstation a module
takes about 16 seconds on average, so the closure of the theorem needs roughly
35 CPU hours and the whole library roughly 50; the build objects take several
gigabytes.

## How the checked objects were produced

Since the port to Lean v4.35.0 (December 2026), every object is produced by
Lake. The objects of the 7,474 modules of the theorem's import closure come
from the Lake build of the v4.35.0 port of that closure (branch
`palomar/rd`) and were reused through their Lake traces, which hash the
sources, the options and the imports; the other 2,945 modules were built by
`lake build` in this repository. A single cold `lake build` has not been run.

Before the port, with Lean v4.32.1, the library was not built in one run.
Objects were produced in three ways, always with the toolchain and the options
of that time:

- by `lake build` in a working copy of this repository;
- module by module with `lean`, for the modules whose Lake-built objects had
  been compiled against superseded versions of their imports (the repair of
  Definition 9.4 on 2026-10-03 changed a module that much of the library
  imports): in October 2026 for the modules on the route to the theorem, and
  on 2026-11-11 for the remaining 1,066, which are outside its import closure;
- module by module with `lean`, for each batch of new modules published
  after that.

For the last v4.32.1 commit, every module was traced to an object compiled
from its current source against objects of the current sources of its
imports: the check compared source hashes with the build records, followed the
imports, and recompiled what it could not trace.
[VERIFICATION](VERIFICATION.md) records both results.

## Checks without a build

```sh
bash scripts/verify.sh --source-only
```

runs the umbrella, trust, layer and documentation checks, and reports the
steps that need build objects as skipped. Continuous integration runs this on
every push.
