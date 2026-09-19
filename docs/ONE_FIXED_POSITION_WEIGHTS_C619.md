# C619: Original one-fixed-bottom position weights

## Locked proof and original carrier

Authority: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed75--79 and rendered78--79 were reread. The four modules
translate the event-free bound implicit in original(9.5), the permitted
external-position alternatives of(9.14), and the near/far proof of(9.20).
They retain the original first-fixed-bottom tuple, original all-edge/time
test Q, real time domain D and ALL-edge position/speed support. Arbitrary
fixed values are never restricted by a separate speed assumption. Bounds
on fixed coordinates are used only where the original Q is nonzero.

## Event-free original support bound

The [event-free theorem](../Boltzmann/Estimates/ActualOneFixedOriginalSupportLogBound.lean)
places the original strict layer interval inside its closed interval with
center (layer-1/2)*tau and radius tau/2. Its actual width is tau, not an
epsilon-sized event. The existing actual angular-source estimate bounds
flux by the two incoming speeds, integrates one velocity ball and the
unnormalized sphere, and derives raw-source L1 from positive normalization.
Writing L=abs(log epsilon), sigma for the sphere mass and c_d for the
Euclidean unit-ball volume, the exact real coefficient is
`2*tau*sigma*c_d * B * L^((d+1)*Cv)`.
Cx and Cv remain arbitrary real numbers; original position support remains
in the statement even though this bound does not consume its radius.
At epsilon<=exp(-max(1,2*tau*sigma*c_d)), the coefficient is absorbed into
one additional real logarithmic power. A numeric d=1 instantiation merely
removes an auxiliary inverse power in a scalar lemma; physical d is unchanged.

## Permitted external positions at one threshold

The [indexed consumer](../Boltzmann/Estimates/ActualIndexedExternalPositionLogGain.lean)
uses literal Fin.append of the original two bottom and two top slots.
Zero-based slot0 is excluded; slot2 is also excluded for an O atom.
C slots1/2/3 apply the proved bottom/full, normal and perpendicular source
estimates respectively; O slots1/3 apply the bottom and O-output estimates.
Each case uses precisely the same Q, fixed tuple, external center, D and
ALL-edge support. There is no union sum or relabeling of fixed ends.
The common threshold is the maximum of the original three coefficients,
not the enlarged twice-normal coefficient of the full-source uniform bound.
For physical d>=2 the conclusion is raw L1 and
`epsilon^upsilon*B*L^((d+1)*max(0,Cv)+2)`.

## Concrete near/far weights

The [pair theorem](../Boltzmann/Estimates/ActualOneFixedWeightedPositionPairLogGain.lean)
and [external theorem](../Boltzmann/Estimates/ActualOneFixedWeightedExternalPositionLogGain.lean)
take original Q supported only in D and the ALL-edge boxes. Neither assumes
that Q itself is supported near the selected pair or external center.
The weight is literally one on the CLOSED distance<=epsilon^(1-upsilon)
event and epsilon^upsilon outside. The overlapping printed boundary clauses
are explicitly resolved this way; no equality or null-boundary claim is made.
The pair theorem retains distinct indices and both original O exclusions;
the external theorem retains slot0 and O-slot2 exclusions.

Near Q inherits actual-source L1 and its epsilon gain from the proved
indexed near-event result. Far Q inherits actual-source L1 from the new
event-free theorem with bound epsilon^upsilon*B. Only then do linearity and
the triangle inequality split the normalized integral. If
`p=max((d+1)*max(0,Cv)+2,(d+1)*Cv+1)`, both terms are bounded by
`epsilon^upsilon*B*L^p`. The true factor two is absorbed using L>=2 into
`epsilon^upsilon*B*L^(p+1)`. No inverse epsilon factor is added. The threshold
is epsilon<=exp(-max(2,max(Knear,Kbase))), with the exact three-branch near
constant and Kbase=2*tau*sigma*c_d. It is fixed by d and tau before varying
the fixed tuple, test, index or centers; varying tau needs a uniform bound.

## Verification and remaining dependencies

Four modules833lines/5public/1private are promoted by exact import/status
substitutions only. [Freeze](ONE_FIXED_POSITION_WEIGHTS_C619_SHA256.txt) and
[transport](ONE_FIXED_POSITION_WEIGHTS_C619_TRANSPORT.json) preserve source
hashes and actual strict receipts. Current scratch checks exited0 in
15.731s/15.540s/15.568s/15.796s with trust0, warnings as errors and
autoImplicit=false; no source repair was needed. Public declarations are
registered once in both registries and the private helper is excluded.
Root and independent full-source/staged reviews passed. Production build54.408s
and all six actual-path strict checks126.147s completed actual0. Root and
independent receipt/compiler/axiom QA passed; all five new public declarations
use only standard axioms. Unchanged full final verification is still required
before checkpoint, with its actual stable-index receipt.

These are original regular retained-bottom-source pointwise estimates,
not an ambient essential-supremum transport or unrestricted Delta theorem.
The other fixed orientations, native mixed-fixed cut identity and physical
source correspondence remain separate. In particular P9.3's(9.26) needs
an actual two-top-fixed inner source, not a silent renaming of bottom ends.
Complete P9.2/9.7 and Section6 do not follow from this milestone. External
Sections3--5/newBFK/12--15/Fable ownership remains untouched; no independent
first-eight closure is asserted.
