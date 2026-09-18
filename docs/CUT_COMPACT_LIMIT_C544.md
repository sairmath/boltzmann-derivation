# C544: Constructed profiles and compact ordered cut limit

Base: verified and pushed C543 `df00b55f91103bb2304d9c586fa1500131da9641`.
Four additive modules, 495 source lines, 12 public declarations
(two definitions and ten theorems), two excluded private chart helpers.
All 3639 preceding production sources are unchanged.

## Source and exact scope

Locked arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages 64--73 were read. Definition 7.3 equations
(7.3)--(7.4) specify the original vector/scalar residual and incoming
negative flux. Definition 8.3(1), Definition 8.12(2), Proposition 8.14
equations (8.3)--(8.4) and Remark 8.15 motivate the C-only cut and its
ordinary approximations. General O-segment surgery is not identified.

## Proved dependency removal

The GLOBAL residual profile is actually CONSTRUCTED as the product of one
local profile for every original atom. Global nonnegativity and compact
support follow from the actual local factors, including the empty carrier.
Global unit mass is proved in the ORIGINAL atom-indexed Lebesgue volume.
The exact global finite-dimensional dilation equals the product of local
dilations, with the full local residual dimension at EVERY atom. This
scaling identity holds for every real scale. No arbitrary global profile
is assumed to factor and no normalization is stipulated by definition.

The positive-scale local ENNReal profiles are bridged to the exact real
dilations; nonnegativity removes only ofReal truncation. C543's pointwise
history identities identify their actual all-edge product with the SAME
global residual approximant and printed flux once per atom. The existing
compact full-real limit then applies to this genuinely constructed profile.

Original source L1 of a compact continuous signed test times the scaled
kernel is DERIVED from the existing joint L1 theorem through the genuine
full-real/history measure-preserving chart. No source-L1 assumption is
inserted and no scalar integral equality is mistaken for integrability.
This L1 statement needs positive epsilon and scale but no compact-profile
or positive-dimension premise beyond its stated local nonnegativity/mass.

Finally, the actual same-Q free-OUTER/fixed-INNER ordinary cut integral
converges to the EXISTING independent full regular source measure.
Full-source gluing is proved equal to the established full-real chart.
Actual local-factor partition, derived source L1, derived paired L1 and
C542 Fubini identify each positive-scale integral BEFORE taking its limit.
New fixed copies still read the actual outer free phase; the inner carrier
does not gain a coordinate. The same original signed Q uses the genuine
inverse cut chart. No limit is passed through the inner integral.

The compact-limit statement retains the existing approximation theorem's
FULL source, positive dimension and epsilon, continuous compact signed Q,
and nonnegative compact unit-mass local profiles. Fullness is not a new
assumption inserted to close the paper's general fixed-end statement.
Every signed atom clock and empty atom carrier remains. The given fixed
configuration is vacuous under fullness; it is not independently chosen
on new cut ends, whose parameters are constructed.

## Frozen public declarations

The [four-source manifest](CUT_COMPACT_LIMIT_C544_SHA256.txt) freezes these
12 public declarations, exactly once in both registries. Private
fullHistoryVolume and fullGlue are excluded.

- `Boltzmann.Molecule.definition73ProductResidualProfile`
- `Boltzmann.Molecule.definition73ProductResidualProfile_nonneg`
- `Boltzmann.Molecule.hasCompactSupport_definition73ProductResidualProfile`
- `Boltzmann.Molecule.integral_definition73ProductResidualProfile_eq_one`
- `Boltzmann.Molecule.definition73ProductResidualProfile_scaled_eq`
- `Boltzmann.Molecule.tendsto_integral_definition73FullRealProductResidual_compact`
- `Boltzmann.Molecule.definition73ScaledLocalResidualProfiles`
- `Boltzmann.Molecule.definition73ScaledProfileFluxProduct_toReal`
- `Boltzmann.Molecule.definition73ScaledProfileFluxProduct_fullReal_eq`
- `Boltzmann.Molecule.tendsto_integral_definition73ScaledProfileFluxProduct_compact`
- `Boltzmann.Molecule.integrable_definition73ScaledProfileFluxProduct_fullReal`
- `Boltzmann.Molecule.MoleculeData.tendsto_integral_toyCut_scaledProfiles_of_full_compact`

## Verification

All four ignored prototypes ACTUALLY strictly passed:
product profile session2453 / 34.767s;
scaled-factor bridge session42278 / 23.351s;
derived L1 and ordered limit session49909 / 19.047s and 23.443s.
Successful logs are empty. Every command used trust=0,
warningAsError=true and autoImplicit=false.
Intermediate failures were explicit beta reduction and unfolding both
inverse charts before simplification; no premise, trust option or warning
check was weakened. Root reviewed source scope, dimensional scaling,
normalization, original measure preservation, derived L1, unchanged Q and
dependent parameters. Delegates remain usage-limited; no independent-agent
review is claimed.

Production build and all six actual-path strict checks ACTUALLY passed,
session34369 exit0: build141.680s and strict batch149.185s. Every check
used trust=0, warningAsError=true and autoImplicit=false. Source and umbrella
logs are empty; the 12 new public declarations use only standard Lean axioms.
Source, namespace, both registries, private exclusion, original-source
preservation and actual command/log-hash QA passed.

Exact production receipts:

- Strict index tree: `ce5b790f1e5d55213ab75e2a10e7da6235feed11`.
- Manifest SHA256: `791ea77043828f42df4c01ad331f751c7ac1c65390db2f8c18907eb8e89725a5`.
- Parent receipts: `258ccbdf58d3ce075edaebeca44027a0bcd5d59777a2b1310ef9b72849c63905`.
- Individual strict receipts: `6c4ef84d7b727caf954a5df942f0a255f73dcf470c8842c32501e57b2b49ac0d`.
- Compiler/environment receipt: `64e4f5274e97254567661c1107a1f084bf9e3af892f30aa4c86bd789ae322d05`.
- Build log: `6051b6546e9641a68f8faf296808ab6efbd71e26842b307de4f5f56b1824ac85`.
- Audit log: `f496393dcd167bed528aa6c72302ccc887f2a0cede3e2c642ab1a936bbe25993`.

Only four receipt documents change after the strict tree. Final unchanged
full verification must pass on the stable intended index before checkpoint.
Expected counts: 3643 imports, 24541 blueprint declarations, 22388 audit
declarations. The existing absent Examples target is an explicit script
skip, not a compiled target. Checkpoint and push require actual exits.

## Remaining boundary

This proves convergence of the WHOLE ordered ordinary approximation.
It does not prove that the two independently interpreted singular
operators compose, justify moving a limit through the inner integral,
or construct arbitrary fixed-end singular disintegration. Discontinuous
whole-domain/physical indicators, unrestricted Delta and general
O-segment surgery remain open. No Proposition 8.14, Sections 1--8 or
Theorem 1 closure is claimed. All new Alexander/BFK, Section 15 and
external counting work remains externally owned.

C543 ACTUALLY pushed in session35969 and the exact remote SHA was reread.
Its final unchanged full gate session33323 exited0 in122.494s;
log SHA256 `572e65f098e25cf335409fb60e4dcc77e497822ccf71618d5f82e56ff0bc005f`.
The protected main PARALLEL_WORK_SPLIT SHA256 remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.
