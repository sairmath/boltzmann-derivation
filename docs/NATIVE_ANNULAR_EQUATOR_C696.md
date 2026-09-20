# C696: Native equator reciprocity for compact annular paired tests

## Locked paper and exact scope

Authority: arXiv:2408.07818v3, SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
P9.3(2), Case3, printed81--82, especially the equator formula between
(9.44) and (9.45), read with its complete surrounding proof.
This milestone proves the actual native paired-test equator identity for
continuous compact real tests vanishing on a positive velocity ball,
through their ofReal values. It does not yet assert arbitrary-measurable
incidence equality or a prescribed physical fixed-boundary source law.

## Exact proof chain

1. [Height-zero profile](../Boltzmann/HardSphere/NativeZeroHeightProfileLimit.lean)
   derives the actual height-chart limit and fixed-velocity sphere-profile
   convergence. The compact ambient unit sphere supplies a bound for each
   fixed velocity; this bound is not silently used uniformly in velocity.
2. [Translated native fibers](../Boltzmann/HardSphere/NativeOffsetTranslation.lean)
   cancels the genuine perpendicular Haar dilation in the existing exact
   positive-offset law. Arbitrary measurable infinite tests are allowed
   at this step. The real power is explicitly identified with d-1.
3. [Annular ambient limit](../Boltzmann/HardSphere/NativeAnnularHeightLimit.lean)
   derives a finite majorant from compact velocity projection, the global
   continuous-test bound, actual reflected perpendicular-sphere mass,
   the annular lower radius, and the central height-density bound.
   The exact open radius cutoff and inverse radius remain.
4. [Native fiber limit](../Boltzmann/HardSphere/NativeTranslatedFiberLimit.lean)
   puts all fibers on one reference native volume by the actual
   measure-preserving reflection. Joint measurability suffices; no global
   continuity of the normal-dependent reflection is claimed. A sphere
   times native ball of radius R+1 dominates the translated compact test.
5. [Actual equator identity](../Boltzmann/HardSphere/NativeAnnularEquatorIdentity.lean)
   restricts the two-sided fiber limit to positive offsets and uses
   uniqueness against the ambient limit and exact positive-offset law.
   The height-zero chart is proved to be the literal embedded native
   perpendicular unit vector. It is not a trace of an AE height identity.

Native sphere normalizations, coefficient one and dimension two are
retained: the native height exponent is -1/2 and the equator is S0 with
its actual atoms. No domination, profile-measurability, finite-mass,
source equality, L1, or conditional-height law premise is added.

## Inventory and verification

Five modules,707 production lines,6 explicit public declarations and1
private helper. Every public is registered exactly once; the private
helper is excluded. [Freeze](NATIVE_ANNULAR_EQUATOR_C696_SHA256.txt) and
[transport](NATIVE_ANNULAR_EQUATOR_C696_TRANSPORT.json) pin exact hashes,
imports, declarations and current scratch receipts.
Promotion changes only imports and removes the UNCOMPILED status line.

All five exact-current scratch strict checks completed actual0 with
trust0/warningAsError/autoImplicitfalse flags and empty logs:
1300/24.566s,1301/17.355s,1302/19.158s,1303/22.081s,1304/17.296s.
Preserved earlier failures were elaboration-only: real/natural exponent
casts; explicit scalar/normal measurability; typed filter and indicator
carriers and function composition; native subtype norm proof annotations.
The fiber proof uses an explicit800k elaboration budget. The mathematical
premises and conclusions are unchanged. Full source/API, current receipt
and helper reviews passed; no failed overall batch is called successful.

Production94003 completed actual0: build94.034s and all7 actual-path
strict checks125.841s (five sources, umbrella, audit).
Source and umbrella logs are empty. All6 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `4dfa0400b9d591921460503d940f3b0aeff78902`.
Completion SHA256: `f27d0efd022055e3e7055f7b2febb3ea1da0928acd3f3ec2a01a068dd1c4a618`.
Results SHA256: `3c34749b4d127f241fce5e93c7fcbe481887a600d651148c55b6367ea947f1b0`.
Strict-results SHA256: `6d86bd3cd35166723c56b9618d069f76fe88f6ff1b3d8396aa223afa398fc0c8`.
Environment SHA256: `a94abd8662e7b54fce3bc28998789b37b44d4be24dcc2dd25053a8b4be8fa27f`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C696 completed full gate, commit or push is claimed yet.

## Remaining dependency

Extend the genuine compact-annular identity to the actual locally finite
incidence measures on the punctured paired space, remove the zero-velocity
fiber using its own native measure, and obtain arbitrary measurable tests.
Then complete the physical prescribed-boundary substitution and the
close-to-identity Jacobian argument in Case3. FullP9.3/P9.7/Section6 and
unrestricted Delta remain. No independent first-eight closure is claimed.
External Sections3--5/12--15, newBFK and Fable ownership are unchanged.
