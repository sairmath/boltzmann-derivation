# C680: Literal Case1 weighted profile limit and epsilon gain

## Locked paper and scope

Locked arXiv:2408.07818v3, P9.3(2) Case1 printed78--80, (9.23),(9.33)--(9.34).
Complete printed78--82 reread; printed80 rendered and inspected. PDF SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The paper's Case1 uses the time Jacobian |t2-t1|^(-d), both literal velocity
weights |v7-v3|^(-(d-2)) and |v1-v3|^(-(d-2)), and epsilon^(d-1).
C679 proved the unweighted fixed-clock native profile limit. This checkpoint
derives the missing weighted-test regularity from (9.23)-type support gaps,
proves the literal weighted limit, and proves the final paragraph's scalar
absorption on the original common phase. It retains all these factors and
does not replace Q or infer the original collision-source measure equality.

## Four exact proof steps

1. `SeparatedVelocityWeight` defines the product of two inverse natural
   velocity-distance powers, with arbitrary natural k. On the nonzero-Q
   support a positive eta bounds both distances below. Inside the proof,
   denominators max(eta,distance) produce continuous inverses. Their product
   times Q agrees POINTWISE with the literal weighted Q: separation handles
   Q!=0, and multiplication by zero handles the complement. Thus actual
   weighted continuity and compact support follow, not just an AE variant.
   A companion bounds its absolute value by eta^(-k)*eta^(-k)*|Q|. The bare
   weight is not asserted globally bounded, and Q's positive support gap
   is not weakened to mere vanishing at the collision velocities.
2. `OriginalWeightedTwoClockProfileLimit.printedWeight` uses the literal
   real exponent -(d-2). `printedWeight_eq_weight` proves equality to the
   inverse natural-power representation under d>=2 using the exact cast
   subtraction and real-power identities. No truncated lower-d claim is
   made. The original weighted profile consumer applies C679 to the proved
   continuous compact weighted test. It derives genuine positive-scale L1
   and the exact inverse-gap limit, retaining both endpoint phases, signed
   clocks, native profiles, common scale, and signed Q. Its cap theorem
   retains the literal real powers as well.
3. `OriginalCaseOneWeightAbsorption.weight_le_half_and_prefactor_le_power`
   consumes the literal lower bounds epsilon^upsilon on the time gap and
   both relative speeds. With d>=2,0<epsilon<=1 and0<upsilon<1/(6*d),
   monotonicity of negative real powers gives total exponent loss
   upsilon*(3*d-4)<1/2. Hence the actual three-factor weight is at most
   epsilon^(-1/2). Since d-3/2>=upsilon, the original epsilon^(d-1)
   prefactor then gives epsilon^upsilon. These are proved on every stated
   epsilon, not through rounding, an assumed weight bound, or a hidden
   eventual threshold. No logarithmic or integration factor is discarded.
4. `OriginalWeightedProfileLimitGain` applies that exact estimate where Q
   is nonzero, and separately proves the zero-Q case. It then consumes the
   weighted profile limit at eta=epsilon^upsilon. The time gap hypothesis
   derives unequal clocks. The resulting scaled integral converges to the
   SAME expression at inverseResidual(0), and its absolute value is bounded
   by epsilon^upsilon*|Q(inverseResidual(0))|. No separation at this recovered
   phase is assumed independently; it follows from the same support clause
   whenever the test there is nonzero. This is a local limit-value estimate,
   not yet a bound for all the paper's remaining integrations.

## Promotion and verification

Four modules421lines10public0private. All current-hash scratch strict checks
completed actual0 with trust0/warningAsError/autoImplicitfalse and empty logs:
C1184SeparatedVelocityWeight 15.061s, C1185OriginalWeightedTwoClockProfileLimit 14.456s, C1186OriginalCaseOneWeightAbsorption 15.314s, C1187OriginalWeightedProfileLimitGain 14.585s.
Root and independent full source/API reviews passed. All four drafts passed
their first compiler attempts. A direct contradiction proof for unequal
clocks was made explicit before first compilation, without a statement change.
The [transport](ORIGINAL_WEIGHTED_PROFILE_GAIN_C680_TRANSPORT.json) records
exact source hashes, strict commands, declarations and completed receipts;
the [freeze](ORIGINAL_WEIGHTED_PROFILE_GAIN_C680_SHA256.txt) pins production.
Promotion changes only scratch imports and obsolete UNCOMPILED status.
All ten public declarations are registered once in each registry; there are
no private declarations. C679's import maps to unchanged committed production.
Existing proofs, environment and scripts are unchanged; umbrella adds four imports.
Production24114 completed actual0: build65.927s and all6 actual-path
strict checks126.752s (four sources, umbrella, audit).
Source and umbrella logs are empty. All10 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `39e5c40794030948fa8ee3fdd7417b7c4cf98b68`.
Completion SHA256: `fbe7c6735c619669e9cae1523f8ce2eeddc6da63c883902e418fee767ce9a188`.
Results SHA256: `fdd87f9d16815e24ffd6d7f0ee013265583068f425a574765313ccbf1e1e73de`.
Strict-results SHA256: `5a7a79e614363fbf5449b00b1b86c6784a07e815744c466e4d61f74aee94071a`.
Environment SHA256: `9cbcddca742b85d374f4b60e13c5a3473cbe627bced659122d84650a7247a20f`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C680 completed full gate, commit or push is claimed yet.

## Remaining scope and next paper step

The original Q in the full formula also depends on reconstructed phases,
two clock parameters and perpendicular velocities. Continuity/compactness
for each local test is explicit here; no remaining-parameter regularity,
domination or limit exchange is silently supplied. The original one-contact
velocity-output coarea producing native perpendicular measures and the
distance powers in (9.31)--(9.33), and its actual opposed C/C composition,
remain upstream measure identities. Support and the proved residual chart
do not determine them. The next source step must retain flux and sphere/
perpendicular measure normalizations exactly, not use an unweighted Dirac
comap or ambient AE restriction. Cases2/3, physical Delta and the complete
P9.3/P9.7/Section6 estimates remain separate. External Sections3--5/12--15,
new Alexander/BFK and Fable counting retain ownership.
