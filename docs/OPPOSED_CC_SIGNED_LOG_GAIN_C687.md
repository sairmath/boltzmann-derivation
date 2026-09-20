# C687: Actual opposed C/C signed logarithmic gain

## Locked paper and exact scope

Locked arXiv:2408.07818v3, P9.3(2) Case1, printed79--80 after (9.34),
with complete printed78--82 context, and Definition7.3(4), printed64--65,
(7.3)--(7.6). PDF SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Actual two C atoms retain fixed F.top0/G.bottom0 and unique bond
F.bottom0=G.top0, their complete original presentations, well-formedness,
exhaustiveness, no-empty incidence and scheduled regular joint source.
The original unit-bounded real Q is supported on the original time domain,
all-edge speed cutoff abs(log epsilon)^Cstar, clock gap and distinct
incident-edge relative velocity gaps (9.23). Nothing assumes support in
a replacement chart. Dimension d>=2 and 0<upsilon<1/(6*d) stay explicit.

## Exact proof chain

1. `OpposedCCNativeLogCoefficient` uses the exact intrinsic perpendicular
   ball volume V(2*abs(log epsilon)^Cstar). The finite reference unit ball
   gives K=((2^(d-1)*unitVolume.toReal)^2)*tau^2. At epsilon<=exp(-max(1,K)),
   K is absorbed by one logarithmic power, yielding the exact exponent
   2*(d-1)*Cstar+1. Both Cstar and upsilon are arbitrary reals in this
   numerical lemma; the threshold precedes both and no power is rounded.
2. `OpposedCCActualLogMarginalGain` applies the already proved actual
   source marginal bound to ofReal(abs Q), and step1 absorbs its native
   coefficient. It derives epsilon<=1 and obtains native ALL-fixed-volume
   AE normalized RN control plus domination of the original weighted
   marginal. Source identity and absolute continuity are not premises.
3. `OpposedCCActualBoundaryTestGain` starts with any measurable native-L1
   boundary test phi. Scaled measure domination implies marginal L1;
   the actual fixed reader and withDensity conversion prove integrability
   of original signed Q times phi(reader). Its absolute source integral
   is bounded by the exact gain times the native integral of abs phi.
   There is no global Q-L1, compact Q, bounded phi or finite-total-mass
   premise. The original epsilon normalization is unchanged.
4. `OpposedCCActualSignedRNBound` uses the actual positive and negative
   weighted marginals of SAME Q. Applying step2 to max(Q,0) and max(-Q,0)
   gives two normalized real RN parts between zero and the same gain.
   Their difference is bounded by that gain, not twice the gain. This
   proves measurability and the native eLpNorm infinity bound without
   assuming global signed-source integrability or finite marginal mass.
5. `OpposedCCCompactProfileGain` uses the existing nonfull joint compact
   convergence theorem with canonical positive unit-mass residual profiles
   at ONE common scale. Complete continuous compact Q and boundary phi
   give a compact joint test via the existing fixed-coordinate homeomorphism.
   The literal original profile-flux integral converges to the SAME actual
   normalized signed source pairing. Boundary L1 is derived from compact
   continuity; step3 bounds the limit. Convergence is proved, not assumed.

## Promotion and verification

Five modules765lines5public0private. Current-hash scratch strict checks
all completed actual0 with trust0/warningAsError/autoImplicitfalse and empty logs:
C1235OpposedCCNativeLogCoefficient 21.185s, C1236OpposedCCActualLogMarginalGain 17.551s, C1237OpposedCCActualBoundaryTestGain 16.939s, C1238OpposedCCActualSignedRNBound 15.926s, C1239OpposedCCCompactProfileGain 15.774s.
Root and independent full source/API reviews passed. C1235's native-volume
import was harmonized to its already promoted production provider, with
exact inverse-hash review. C1237's first two failures were proof elaboration
and nested absolute-value parsing; explicit concrete functions and abs
resolved them without changing the statement. C1238's two failed attempts
concerned the zero lower bound in ofReal_max; the final max_zero repair
restores the original file exactly under inverse proof-only substitution.
All failed logs remain retained and are not counted as successful checks.
The [transport](OPPOSED_CC_SIGNED_LOG_GAIN_C687_TRANSPORT.json) pins every
scratch/source hash, successful strict command, receipt and declaration;
the [freeze](OPPOSED_CC_SIGNED_LOG_GAIN_C687_SHA256.txt) pins production.
Promotion changes only scratch imports and obsolete UNCOMPILED status.
All5public declarations occur once in each registry; no private declarations.
Existing proofs, environment and verification scripts remain unchanged.
Umbrella adds5imports; counts4496imports31442blueprint29290audit.
Protected MAIN is unchanged.
Production72179 completed actual0: build84.629s and all7 actual-path
strict checks143.614s (five sources, umbrella, audit).
Source and umbrella logs are empty. All5 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `6b5b8caf616dbb6c6e6b5082e1250dbd0cc03acd`.
Completion SHA256: `2d9330d8f343c187c178f668428edb09607bcc0b731e908995ccf226a0bd8c52`.
Results SHA256: `18facadef606a6a3df21b756df6c2987760e78f1ae16a4e7635f6657eb976088`.
Strict-results SHA256: `7d042283282c2acccc0c1ba523596e8d49029c9c84d756fdc272d9c68d2d5230`.
Environment SHA256: `9fb714f8075ad1c72c1b0896e750dcc0d2a424aa01e59b205a22642789d7b7fe`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C687 completed full gate, commit or push is claimed yet.

## Remaining scope and next paper step

The actual Case1 logarithmic marginal, signed distributional and compact
profile-limit estimates are now derived rather than supplied. They are
native-volume AE/distributional statements, not every-prescribed-fiber
physical identities. Arbitrary discontinuous physical/domain approximants,
physical associated-integral identification and Cases2/3 remain separate.
Next translate Case2 (9.35)--(9.40), preserving fixed F.top0/G.bottom1 and
the second atom's actual C collision output, rather than using an O rule.
No unrestricted Delta, full P9.3/P9.7/Section6 or independent first-eight
closure. External Sections3--5/12--15, new Alexander/BFK and Fable counting
ownership remain unchanged.
