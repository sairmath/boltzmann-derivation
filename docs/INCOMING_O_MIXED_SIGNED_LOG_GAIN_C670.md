# C670: Original incoming mixed signed logarithmic density gain

## Locked paper and exact source

arXiv:2408.07818v3, complete Proposition9.3(1), printed78--79,
(9.22), (9.25)--(9.29), the final distinct-layer paragraph, fixed constants
on printed14, and Definition7.3(4), printed64--65.
PDF SHA256: `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The original fixed labels are F.top0/G.bottom1, F=C/G=O, and the unique
bond is F.bottom(slot)=G.top0, for either literal slot. Original two-atom
no-empty geometry, schedule, full raw Q, fixed flags, signed clocks and
epsilon factor are unchanged. This scope does not erase empty components
from general molecules or identify other fixed-end configurations.

For original fixed tuple z, write fixedPair=fixedPairChart(z), and define
the ACTUAL source
`mu_z = volume(PhasePoint).bind (free => backward(originalTopTripleChart.symm
(fixedPair.1,(free,fixedPair.2))))`.
Measurability of this literal top assembly proves the lower bind identity;
mu_z is not an assumed conditional physical fiber. Original D is retained,
not reversed by the local angular reflection used in preceding lemmas.

## Seven proved steps

1. `IncomingOMixedBranchAssembly.lintegral_backward_density_original_alternative_le`
   combines the native high-speed, half-axis and small-axis estimates for
   literal9.22. The global fixed-speed dichotomy and measurable axis cutoff
   give `g*(Khigh+Khalf+Ksmall)`, with `g=ofReal(epsilon^upsilon)`.
   The cutoff uses an actual measurable weighted profile, not assumed
   measurability of an existential support-volume event. Ksmall remains
   piecewise normal-flux at slot0 and transverse-cylinder at slot1.
2. `IncomingOMixedDistinctLayerSignedGain.integrable_and_abs_normalizedIntegral_le_distinct_layer_short`
   proves actual mu_z integrability, the exact signed iterated formula and
   normalized bound `((c*W)*ofReal(delta)).toReal` from original distinct
   layers and short original clock gap. Here `c=ofReal(norm(fixedPair.1.v)+R)
   *ofReal(B)` and `W=sigma(univ)*volume(closedBall(0,R))`.
   All real delta are retained; only F.top1 speed is required. No hB is
   needed for a real bound B. Positive original normalization and finite
   absolute coefficient yield raw L1 BEFORE signed kernel composition.
3. `HardSphere.IncomingOMixedUniformLogCoefficient.incoming_mixed_coefficient_toReal_le_log`
   proves the exact B=1 numerical comparison for BOTH slot coefficients,
   including Kshort=c*W, using a single explicit d/ellHi/tau threshold.
   It does not sum the two slot cases, equate their coefficients or claim
   a source identity. The exponent is `p+3`, `p=(d+1)*max(0,Cstar)`.
   This pure numerical lemma retains explicit firstSpeed/lastSpeed bounds;
   step5 derives them from actual Q support before applying it. Statements
   that endpoint-speed premises are not supplied refer to the source/log/RN
   endpoints, including that shorthand in the transport record.
4. `IncomingOMixedSignedCasesGain.integrable_and_abs_normalizedIntegral_le_original_cases`
   uses literal9.22 OR distinct original layers. In the latter case the
   measurable ORIGINAL gap set `epsilon^upsilon <= abs(tF-tG)` and its
   complement partition the same absolute test. The long part satisfies
   literal9.22; the complement uses one window of width epsilon^upsilon.
   The exact normalized coefficient is `g*(Khigh+Khalf+Ksmall+Kshort)`.
   Finite ball/sphere mass and real B give finiteness, hence genuine mu_z
   L1 and signed Fubini without an extra source, profile or L1 premise.
5. `IncomingOMixedUniformLogGain.integrable_and_abs_normalizedIntegral_le_original_cases_log`
   first obtains source L1. If the signed integral is nonzero, the lower
   bind identity and norm-integral inequality make its absolute native
   density nonzero. Actual mixed readback then derives BOTH fixed speeds
   from ONE same-Q original support witness. At zero signed integral the
   bound is immediate; no exceptional boundary is pulled back to a fiber.
   For d>=2, 0<upsilon<1/3 and measurable pointwise abs(Q)<=1 with original
   all-edge log-speed support and D, the normalized bound is exactly
   `epsilon^upsilon*abs(log epsilon)^((d+1)*max(0,Cstar)+3)`.
   The epsilon threshold depends only on d/original ellHi/tau and is chosen
   before upsilon/fixed/Cstar/Q, identically for both slots. Original
   position support is not needed for this native estimate.
6. `IncomingOMixedScaledUniformLogGain.integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log`
   scales Q/B for B>0, transporting the SAME original support/cases and
   genuine source L1. B=0 forces Q=0 without division. For finite real
   B>=0 the bound is `B*epsilon^upsilon*abs(log epsilon)^(p+3)` at the SAME
   threshold, with no individual endpoint-speed or L1 assumption.
7. `IncomingOMixedSignedRadonNikodymGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log`
   independently defines positive/negative marginals by weighting the
   ORIGINAL scheduled joint measure with ofReal(Q) and ofReal(-Q), then
   mapping ALL original fixed coordinates. RQ is the original epsilon
   factor times the difference of their native-volume RN derivatives.
   The proved nonnegative boundary-density theorem and lower bind identity
   identify these densities. Step6 supplies genuine Q L1 at every actual
   constructed source BEFORE the signed positive-minus-negative formula.
   Thus RQ is measurable, equals the signed mu_z functional native-volume
   AE, and has output eLpNorm(top)<=ofReal(B*epsilon^upsilon*abslog^(p+3)).
   Neither global boundary L1, target finite mass nor input ambient
   essential bounds are assumed or inferred.

## Verification and exact promotion

Seven modules1496lines7public2private. All seven CURRENT frozen scratch
checks completed actual0 with empty logs and required trust0/warningAsError/
autoImplicitfalse flags. Exact source hashes, commands, logs and elapsed
times are in the [transport](INCOMING_O_MIXED_SIGNED_LOG_GAIN_C670_TRANSPORT.json).
C1142 initially failed warningAsError solely because a `change` repeated
the current goal; removing those two lines left its entire statement and
all substantive proof steps unchanged. The final194L source and dependent
C1143 passed retry. Complete root and independent source/API reviews passed.
Promotion maps imports and removes obsolete uncompiled status only. Seven
public declarations are registered once; two private helpers are excluded.
The [freeze](INCOMING_O_MIXED_SIGNED_LOG_GAIN_C670_SHA256.txt) pins production.
Production92240 completed actual0: build113.86s and all9 actual-path
strict checks175.28s (seven sources, umbrella, audit).
Source and umbrella logs are empty. All7 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `f02ddb8003406390d2c9a30199e63fae551761fc`.
Completion SHA256: `6757c67e73a211885eb3da8bb4e5807a831fcac9e34508ce49f2021372fd2bad`.
Results SHA256: `55b68ec27a7fcf34db14867dffd349087aa26461e7316697cf58d7c10b6b5a03`.
Strict-results SHA256: `9e7628bb41d7e4156eb1fdb8e09450afb580d830edda6becaa432f17948b3bd5`.
Environment SHA256: `f8729ca1109679220008b634a13c4b13cee0ddb7b464d5aaa02b27cdebb968eb`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C670 completed full gate, commit or push is claimed yet.

## Remaining obligations

This closes the signed/log/RN chain for the stated incoming F=C/G=O mixed
fixed-end configuration and both bond slots. Exhaustive original orientation
and atom-kind coverage, the physical test/Delta identification, fullP9.3
(including its other two cases), P9.7 and the real Section6 estimates remain
separate. Native-volume AE equality is not equality at every physical fiber;
pointwise input boundedness is not an ambient essential-input restriction
to a singular measure. No source/contact/alignment/AE/L1 hypothesis has
been introduced to fill these gaps. Sections3--5/12--15, new BFK and Fable
counting retain their external ownership. No independent-first-eight
closure is claimed.
