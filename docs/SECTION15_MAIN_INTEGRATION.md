# C527: Conditional Section 15 checkpoint integration

## Exact delivery and preservation

Verified main parent: `53ffc448be18dd0088e9cadad42c994505588e2d` (C526).
Requested worker parent: `9616ad9a97aaa98915a1f2a3c1e53c371e858977`.
Common base: `26157c0151c18248f21799b275543c1bc42d46e0` (C524).
The remote metadata variant `42db3e42ae80611af2323e0fcf5f38dd20e05f01`
has the same parent and identical tree
`b2e1f62302cdbbd3edb46610a7b14f2100e8753d`. The merge uses the requested
commit, not a substituted proof tree.

All 105 incoming Lean modules remain byte-identical to the delivered
checkpoint; all 3474 main Lean modules are retained unchanged. The
[path-sorted source manifest](SECTION15_MAIN_SHA256.txt) has SHA-256
`b2549b3e59a28e95c23b2846ef5ca47c9c0b23f2927d1aab3d4894b39e803312`.
No mathematical definition or conclusion is weakened for integration.
The unchanged toolchain, dependency lock and original verification script
are retained. Protected root drafts and unrelated edits are excluded.

## Audited registration repair

The public theorem
`Boltzmann.Molecule.RawIncidence.section15ActualOutputCount_eq_of_forall₂`
in `Section15TransCentralActual.lean` was omitted from both worker
registries. It is now included exactly once in each; its proof is unchanged.
The incoming 913 registrations consisted of 830 explicit declarations and
83 generated constructors/projections. With the missing explicit theorem,
914 incoming names are audited. The combined umbrella has 3579 modules,
with 24278 blueprint names and 22125 audit names. Private declarations
are not newly registered. Shared ledger contributions are preserved.

## What this conditional checkpoint establishes

The [worker ledger](WORKER_SECTION15_STATUS.md) retains its historical
verification status; it is not rewritten to pretend the worker completed
the full gate. The source is the locked paper, printed pages 177--187,
SHA-256 `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Root reviewed the complete collision-partition/realization consumers and
the relevant printed context, including full pages 182--185 and visual pages 179--180, 184 and 186.
Independent review checked the actual cutting/selection execution spine.

- Actual transversal closures and all four P15.4 structural clauses are
  proved. Equality with literal distinct-target activation retains all-C
  and NoTwo; two bonds alone are not silently two distinct target atoms.
- Actual collision histories give the at-most-2q+1 chronological partition,
  exact particle/event restrictions, original G(q), and the upper-closure
  G(connPlus) application. Same-trajectory physical realization and the
  independent pointwise subsystem BFK input remain explicit. No AE theorem
  is applied to an arbitrary prescribed trajectory.
- Both actual TRANS directions and conditional P15.6 shape counts,
  SELECT2 construction/termination/original constant 10, and its properness
  and forest conclusions are proved on original carriers.
- Actual MAINTR Option1, componentwise Option2 preprocessing/central
  exhaustion, and complete MAINTRUP in the nonempty-upper application
  context are constructed. TRANS/Option1 native residual component carriers
  are empty. Earlier free-output empty ends still need separate accounting.
- P15.1 graph growth and actual initial/subsequent phase counts are proved;
  these do not yet assemble the whole physical cutting/splitting argument.

## Remaining obligations and ownership

The [worker continuation](WORKER_SECTION15_CONTINUATION.md) gives the
bounded next endpoint and complete residual checklist. Immediate work is
actual case-(1) closure cleanup, concatenation and exhaustion to the full
original carrier, retaining Full/NoTwo. The first D stages are not the
whole chain, and their {33A} shapes are not automatically physically good.

Still open are general/dual Option2 boundaries, native-component and empty
end accounting, physical Y1 and degeneracy splitting, full P15.10, nonfull
P15.1, original subcase multiplicity and final good/bad inequality. Source
realization/NoTwo and general Section13 interfaces are genuine dependencies.
All new Alexander/BFK provider and subsystem proofs remain externally owned.

P6.3 additionally needs the corrected truncation representative carrier,
the same physical errors and actual integrals in (3.20), quantitative
counting and general analytic estimates. Exact root indexing alone does
not bridge legacy and corrected truncation predicates. Neither Section15,
P6.3 nor Theorem1 is declared closed.

## Fresh integrated verification

Session 93940 actually exited zero after the full 12235-job build
(614.389 seconds), all 105 individual actual-path strict checks, umbrella
and global audit. Every strict command used
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
All source/umbrella strict logs were empty. The global audit includes the
previously omitted theorem and uses only propext, Classical.choice and
Quot.sound. No proof source changed after the checked index
`493ce527ecc186206b74551c3df465c16a293b3d`.

The 107 strict commands ran serially in one unstripped inherited Lake
environment, invoking the same resolved Lean binary. Its macOS dynamic
library paths, exact source/index identity and compiler hash were checked;
this avoids repeated Lake initialization, not proof checks. The strict
batch actually exited zero in 1221.378 seconds.

- Build log SHA-256:
  `68a8f3f83f064b1f99872f0d1a145ddcb47b697620ea61efaf53fa1bbfd52f59`.
- Per-command strict receipts SHA-256:
  `49a604b3df079e3a07aa7af5e4b9d5c4553457b765c9ba8fc5bc9ea33a32349e`.
- Parent command receipts SHA-256:
  `b65df061334e37114184d0d02ee95f48d2f92090b7400196bdbddf38e1ca9638`.
- Strict environment receipt SHA-256:
  `501512ef93aaf8df795f0d6e71fd936f45d8ed9ad8d79780dabd432ac828de15`.
- Global strict audit log SHA-256:
  `68ccd8c07152e6077a10a4feb203a9436bc349117f06c5c69a54cc5d4bf9b274`.

Independent staged-tree source/registration/history preservation review
passed; the later intended delta consists only of English documentation
and the published source manifest.

Final documentation and registrations are checked by unchanged full
`scripts/verify.sh` on the stable intended index before the local merge
commit. Its actual exit, frozen tree and complete log digest belong in the
commit receipt. This local integration does not authorize a GitHub push.
