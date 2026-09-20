# C679: Original two-clock signed residual-profile limit

## Locked paper and scope

Locked arXiv:2408.07818v3, P9.3(2) Case1 printed79--80, (9.33)--(9.34).
Complete printed79--82 reread; printed80 rendered and inspected. PDF SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The two original position residuals are R1=x-x1+t1(v-v1) and
R2=x7-x+t2(v7-v). C678 established their ordinary native volume map law.
Here each residual is tested by its own normalized native position profile
at the SAME positive real scale. For the SAME signed continuous compact Q,
the limit evaluates Q at the original residual inverse of zero and retains
the exact inverse absolute time-gap power. This justifies the local compact
test elimination step, not a complete interpretation of every delta in (9.33).

## Three exact proof steps

1. `PositionPairProfileApproximation.integrable_and_tendsto_two_position_profiles`
   forms the product of two nonnegative compactly supported profiles, each
   of native position-volume mass one. Product normalization and genuine L1
   follow from the Bochner product integral and unit mass; compact support
   gives the required decay. Native PhasePoint is the existing product of
   two Euclidean position copies and has finrank d+d. Consequently its
   scale^(d+d) normalization is exactly the two original scale^d factors.
   The standard Haar approximate-identity theorem gives the SAME signed
   compact continuous g at zero. Each positive-scale approximant is L1,
   using scaled profile L1 and compact-test boundedness. No continuity of
   the profiles is required; no separate profile-L1 premise is supplied.
2. `OriginalTwoClockSignedTransport` constructs the genuine homeomorphism
   underlying C678's original residual chart. Inverse pullback preserves
   continuity and compact support. Exact signed ordinary Bochner transport
   keeps (abs(t2-t1)^d)^(-1), F(R(phase))*Q(phase) and F(r)*Q(inverse(r)).
   That equality is totalized; a separate theorem transfers genuine L1
   from the transformed native product. Its measure multiplier is finite
   because the two signed clocks differ, not by a new integrability premise.
3. `OriginalTwoClockProfileLimit.integrable_and_tendsto_original_two_position_profiles`
   applies those results to g(r)=Q(inverse(r)). It proves BOTH genuine
   integrability at every positive scale and convergence of the original
   phase integral to (abs(t2-t1)^d)^(-1)*Q(inverse(0)). Original endpoint
   phases, signed clocks, dimension, test, two profiles and common scale
   remain unchanged. The limit statement is not itself assumed.

## Promotion and verification

Three modules333lines5public1private. Current-hash scratch strict checks
completed actual0 with trust0/warningAsError/autoImplicitfalse and empty logs:
C1181PositionPairProfileApproximation 17.257s, C1182OriginalTwoClockSignedTransport 16.055s, C1183OriginalTwoClockProfileLimit 15.734s.
Root and independent full source/API/receipt reviews passed. C1181's first
attempt needed a four-line local Haar instance for native PhasePoint volume,
derived by changing to the existing position/velocity product instance.
No statement, mathematical premise, normalization or dimension was changed.
C1182 and C1183 passed on their first strict compiler attempts. Earlier
C1181 diagnostics are ignored evidence, not a successful check.
The [transport](ORIGINAL_TWO_CLOCK_PROFILE_LIMIT_C679_TRANSPORT.json) records
source hashes, exact strict commands, declarations and completed receipts;
the [freeze](ORIGINAL_TWO_CLOCK_PROFILE_LIMIT_C679_SHA256.txt) pins production.
Promotion changes only scratch imports and obsolete UNCOMPILED status.
All five public declarations are registered once in each registry; the
private homeomorphism is excluded. C678 imports map to unchanged committed
production sources. Existing proofs, environment and scripts are unchanged;
umbrella adds exactly three imports.
Production85717 completed actual0: build54.302s and all5 actual-path
strict checks110.263s (three sources, umbrella, audit).
Source and umbrella logs are empty. All5 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `f6e63650484c28fe6a4919fd8e8494f4b6c9a390`.
Completion SHA256: `67371dfa982be7b6c695c681b85b17380f9c5804005ee8c4d97b2055e10324b7`.
Results SHA256: `5e1db7ea557798959aa4bac15436353702ad97ed7a9b6e0296eed1299e2e0e3b`.
Strict-results SHA256: `8a606a1174412d90ec40a460378b36a1aba74104cbc30ba7126f74d40eae669d`.
Environment SHA256: `6a83a3c754213c5e5a4fe40551e56f916e96b1dd2f059394f6a9ae5c3810b0dd`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C679 completed full gate, commit or push is claimed yet.

## Remaining scope and next paper step

Both clocks and endpoints are fixed. This limit does not yet pass through
the paper's time/normal/perpendicular-velocity integrations or treat its
literal inverse velocity-distance weights as arbitrary compact continuous Q.
The scalar epsilon^(d-1), original source, native perpendicular measures,
both clocks and separation (9.23) must survive the remaining derivation.
Support or coordinate recovery alone does not identify the singular measure.
The one-contact velocity-output disintegrations and actual opposed C/C source
composition remain open dependencies. The next direct step must handle the
literal weights and/or connect that original source, preserving residual
premises explicitly. Case2's transverse exponent d-1 and Case3's varying
normal near-identity map remain different arguments. No full P9.3/P9.7,
physical Delta, Section6 or independent first-eight closure is claimed.
External Sections3--5/12--15, new Alexander/BFK and Fable counting retain
ownership. Earlier proved scoped Section9 gains are not reopened.
