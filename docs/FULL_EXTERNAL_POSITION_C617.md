# C617: Original full-source external-position and weighted gains

## Locked source and exact integration

Authority: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages75--78 and rendered page78 were reread. This follows
the external-position alternative of Proposition9.2(2), equations(9.6),
(9.16), and the near/far decomposition in Proposition9.2(4), equation(9.20).
The original full molecule, fixed flags, bottom-pair seed, original Q,
star/time coordinates, serial outputs and regular source are unchanged.
Signed real time is retained. No singular measure law follows from support.

The [inner-position formula](../Boltzmann/Molecule/Definition92ActualFullPositionInnerAngular.lean)
rotates three nonnegative integrals by Tonelli, with no integrability
premise and including infinite values. It exposes first incoming position
as the innermost integral at each original time, direction and two velocities.
For any supplied canonical Fin4 slot, both C and O positions are first
position plus an explicit shift independent of that first position.
Consequently, external proximity confines that variable to exactly one
translated ball. Haar invariance removes the center without a factor four.

The [source bound](../Boltzmann/Molecule/Definition92ActualFullExternalPositionGain.lean)
retains both incoming speed balls: they bound flux by 2R and are then
genuinely integrated. For external radius rho, time interval I and speed
radius R, the signed coefficient is exactly
`(epsilon^(d-1))^-1 * B * (2R) * volume(I) * sphereMass *
volume(ball(rho)) * volume(ball(R))^2`.
No first-position box is needed. The finite normalized norm and strictly
positive original normalization give genuine unscaled-source L1 first.

## Original support and real logarithmic powers

The [log consumer](../Boltzmann/Estimates/ActualFullExternalPositionLogGain.lean)
uses original strict D to obtain the same width tau, and ALL-edge support
to obtain both incoming speed bounds. Put L=abs(log epsilon), R=L^Cv and
rho=epsilon^(1-upsilon). The exact coefficient becomes
`(epsilon^(d-1))^-1 * epsilon^(d*(1-upsilon)) * B *
(2*tau*sphereMass*c_d^3) * L^((2*d+1)*Cv)`.
Positive dimension and 0<upsilon<1/2 permit the epsilon^upsilon weakening.
The explicit fixed-d/tau threshold absorbs the constant in one extra log.
Cx and every original edge center remain in the input support, but the
numerical bound does not need Cx. All exponents are real; neither exponent
is rounded or silently assumed nonnegative.

## Literal near-closed weighted observable

The [weighted theorem](../Boltzmann/Estimates/ActualFullWeightedExternalPositionLogGain.lean)
defines W literally as one on the closed external-position event, and
epsilon^upsilon outside. The printed weak boundary clauses overlap;
this is an explicit near-closed convention, not a claimed boundary equivalence.
The input Q needs only the original D/ALL-edge support, not proximity.
Its near indicator uses the proved gain; its far scaled indicator uses
the original full-source support bound. Each obtains actual raw-source L1
before the exact identity WQ=Qnear+Qfar and normalized integral linearity.

With p=max((2*d+1)*Cv, d*Cx+(2*d+1)*Cv), the two terms are each bounded
by `(epsilon^(d-1))^-1 * (epsilon^upsilon*B) * L^(p+1)`.
The threshold epsilon<=exp(-max(2,2*tau*sphereMass*c_d^3)) gives L>=2;
the actual factor two from addition is absorbed into L^(p+2).
This handles arbitrary real Cx/Cv without omitting either summand.

## Verification and remaining scope

Four modules993lines/5public/6private have exact import/status-only
promotion; [freeze](FULL_EXTERNAL_POSITION_C617_SHA256.txt) and
[transport](FULL_EXTERNAL_POSITION_C617_TRANSPORT.json) retain source receipts.
All public declarations are registered once; private helpers are excluded.
Existing proof sources remain unchanged. Root and independent full-source
reviews passed. Current scratch strict checks exited0 in
16.085s/20.251s/15.875s/14.461s using trust0, warnings as errors and
autoImplicit=false. The weighted draft first failed only additive exponent
elaboration; a typed linear-arithmetic proof repaired it without changing
the statement. Production build79.306s and all6 actual-path strict checks
120.736s completed with actual0. Root and independent receipt/compiler/axiom
QA passed. Unchanged final verification remains required before checkpoint;
its actual stable-index receipt belongs in the checkpoint message.

Full position-pair consumers, other fixed orientations, further weighted
events, ambient essential-supremum transfer, physical prescribed events,
unrestricted Delta and native cut composition remain separate. Complete
Proposition9.2/9.7 and Section6 do not follow from this regular-source scope.
External Sections3--5/newBFK/12--15/Fable ownership is preserved; no independent
first-eight closure is asserted.
