# C693: Original cross-bottom supported native gain

## Locked source and scope

Authority: arXiv:2408.07818v3, SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
P9.3(2) Case2, printed78--81, (9.23),(9.35)--(9.40), full context read.
The original scheduled regular joint source and its associated epsilon
normalization remain those transported in C692. Support is used to bound
the derived density, never to assert a singular-measure identity.

## Exact proof chain

1. [Original support](../Boltzmann/Molecule/Definition93OriginalCrossBottomActualSupport.lean)
   derives both signed time windows, actual clock gap, two DISTINCT
   same-atom edge velocity gaps, perpendicular radius and alpha cutoffs,
   strong residual separation, half-radius bound, all fixed readers and
   both original clocks from the SAME complete decoded Q.
2. [Native coefficient](../Boltzmann/Molecule/Definition93OriginalCrossBottomNativeCoefficient.lean)
   bounds the literal radius, clock, radial, native-height and first-gap
   coefficient by epsilon^upsilon. Dimension2 is included without replacing
   its native height factor by the heuristic expression in (9.40).
3. [Native density gain](../Boltzmann/Molecule/Definition93OriginalCrossBottomNativeDensityGain.lean)
   uses those original support bounds inside the actual profile. The result
   retains arbitrary ENNReal B (possibly infinite), the native perpendicular
   ball V, intrinsic sphere mass S, both alpha powers and both signed
   window lengths. Neither measurability of Q nor finiteness of B is needed
   for this pointwise lower-integral bound. The zero-test case is separated
   before applying weight bounds. Only ordinary real-time diagonal AE is
   used; no ambient-volume AE fact is restricted to a singular source.
4. [Actual marginal gain](../Boltzmann/Molecule/Definition93OriginalCrossBottomActualMarginalGain.lean)
   derives normalized native-volume RN and measure domination from C692's
   original weighted ALL-fixed marginal identity and the density bound.
   Original F.top0/G.bottom1 and their associated normalization are kept.
5. [Native log coefficient](../Boltzmann/Estimates/OriginalCrossBottomNativeLogCoefficient.lean)
   proves ball scaling in native dimension d-1, retains finite intrinsic S
   (including S0), and absorbs the explicit constant
   K=2^(d-1)*unitBall.toReal*S.toReal*4*tau^2 into one logarithmic power.
   Two alpha powers add two Cstar powers to the native ball exponent.
6. [Actual logarithmic marginal gain](../Boltzmann/Estimates/OriginalCrossBottomActualLogMarginalGain.lean)
   applies the actual marginal result to ofReal(abs Q), deriving its
   bound and support from Q. The threshold
   min(1/64,exp(-max 1 K)) precedes upsilon, Cstar and Q; the exact exponent
   is (((d-1):Real)+2)*Cstar+1. This is an actual absolute-weighted source
   RN/measure bound, not an assumed analytic package.

## Inventory, repairs and verification

Six new modules,1078 lines,6 explicit public declarations and3 private
lemmas. All6 are registered once; private declarations are excluded.
Promotion changes imports and removes the UNCOMPILED status line only.
[Freeze](ORIGINAL_CROSS_BOTTOM_GAIN_C693_SHA256.txt) and
[transport](ORIGINAL_CROSS_BOTTOM_GAIN_C693_TRANSPORT.json) pin every
source, exact declaration inventory and completed scratch receipt.

All current source checks completed exit0 with trust0, warningAsError and
autoImplicitfalse, empty logs: C1284 42.438s, C1285 17.020s, C1286 35.853s,
C1287 18.137s, C1288 19.483s and C1289 18.133s.
C1284 initially timed out at200k; one theorem-local800k option repaired it.
C1286 initially timed out; its theorem-local800k limit plus an explicit
norm_sub_rev calc remove a permutative simplifier timeout. A subsequent
local-let rewrite error was repaired with simp only, retaining ac_rfl.
The failed attempts remain recorded as failures, not successful checks.
Independent exact inverse checks recover the released source hashes;
public statements and mathematical premises are unchanged.
Independent full source/API/exact-repair reviews passed.

Production93504 completed actual0: build161.059s and all8 actual-path
strict checks145.596s (six sources, umbrella, audit).
Source and umbrella logs are empty. All6 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `81c69d1073c3932a0156ec96540b614f3df0ce66`.
Completion SHA256: `3b90a1a955a73fc131cb5dc2c488b990ac9416c4ab3a36776423c2f71d1544cc`.
Results SHA256: `6905c61e5e05493c2b2e34cc9231d8eeb163a197ccc454bcdbaf70658b040d47`.
Strict-results SHA256: `a17376c813b7d9c887481a6f4bf7327e4be52c4b83f74544f9e7976356f8da2d`.
Environment SHA256: `72933d5ed1bbca39e30474fbf7b5575a788e13e2f9684643cf57938de86c0e6b`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C693 completed full gate, commit or push is claimed yet.

## Remaining dependency

Next derive source-product integrability and signed logarithmic boundary
test bounds without assuming global Q-L1. Actual signed RN consumers and
the every-prescribed physical associated-integral correspondence remain
separate. Case3, fullP9.3/P9.7/Section6 and unrestricted Delta remain open.
No independent first-eight closure is claimed.
