# C618: Original full-source indexed position pairs and weights

## Locked proof and actual source

Authority: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages75--78 and rendered page78 were reread. This translates
the position-pair alternative of Proposition9.2(2), equations(9.1)/(9.6)/
(9.16), followed by the near/far proof of Proposition9.2(4), equation(9.20).
The original full molecule, flags, full-star/time Q, bottom-pair seed,
serial output, signed clock and actual regular source are unchanged.
No fixed end is retagged or measure law inferred from support.

## Literal pair classification and signed-time integration

The [source theorem](../Boltzmann/Estimates/ActualFullIndexedPositionPairBound.lean)
uses Fin.append of the actual two bottom and two top slots. Every distinct
C pair is covered; O unordered zero-based pairs {0,2} and {1,3} remain
excluded. Reverse orders use norm symmetry. Exactly one full, normal or
perpendicular relative-velocity tube is selected, without a union factor.
All three use the explicitly enlarged radius h=abs(epsilon)+rho. This
does not assert the sharper normal-radius bound for this uniform estimate.

At fixed first incoming phase, first-position and both speed cutoffs follow
only where the original Q is nonzero. Flux is at most 2R there. For
r>0, r<=1 and h<=2r, the region abs(time)<=r is estimated directly.
Only outside that region is division by abs(time) used. The existing
signed-time dyadic lemma retains the near, shell and tail contributions.
Let C=ofReal(B)*ofReal(2R), sigma be the unnormalized sphere mass,
V=C*sigma*volume(ball(R)), and

- Afull=c_d*2^(d-1),
- Anormal=2*ofReal(2R)^(d-1),
- Aperp=ofReal(2R)*2^(2d-3),
- A=C*sigma*max(Afull,max(Anormal,Aperp)).

The resulting ENNReal coefficient is exactly
`K=V*ofReal(2r)+ofReal(1+abs(log r)/log 2)*(A*ofReal(4h))+
A*ofReal(h)*volume(I)`.
The full norm bound is `ofReal((epsilon^(d-1))^-1)*K*volume(X)*volume(V)`.
Both outer phase volumes are genuinely integrated. All factors are finite;
positive original normalization derives genuine unscaled-source L1 before
the signed bound with K.toReal. Physical d>=2 is explicit.

## Uniform coefficient and original logarithmic support

The [numeric theorem](../Boltzmann/Estimates/UniformPositionPairLogCoefficient.lean)
sets r=rho=epsilon^(1-upsilon), R=L^Cv and h=abs(epsilon)+r, L=abs(log epsilon).
The actual maximum is handled by its attaining branch, not by summing source
bounds. Full and perpendicular branches reuse their exact proved constants.
For the normal branch, h<=2r enlarges shell and tail by at most two; the
near term is also explicitly bounded by twice itself. Finiteness is proved
before toReal monotonicity. The constant is max(kFull,max(2*kNormal,kPerp)),
with the original three coefficient formulas unchanged.

The [original-support consumer](../Boltzmann/Estimates/ActualFullIndexedPositionPairLogGain.lean)
uses original strict D to obtain interval width exactly tau. ALL-edge support
supplies the first-position and first-speed balls. Their volumes contribute
exactly c_d^2 and the additional real exponent d*(Cx+Cv), giving
`(epsilon^(d-1))^-1*(epsilon^upsilon*B)*Kuniform*
L^(d*(Cx+Cv)+(d+1)*max(0,Cv)+1)`.
Kuniform includes c_d^2. A fixed-d/tau threshold absorbs it into one extra
logarithmic power. Cx and Cv remain arbitrary real numbers.

## Concrete weighted pair event

The [weighted consumer](../Boltzmann/Estimates/ActualFullWeightedPositionPairLogGain.lean)
uses W=1 on the closed original pair-position event and epsilon^upsilon
outside. This explicitly resolves the printed overlapping boundary clauses;
no boundary equivalence or null-boundary claim is inferred. The original Q
needs only D and ALL-edge support, not proximity. Near and far indicators
separately acquire actual-source L1 from the pair gain and original base
bound. Their pointwise sum is WQ; only then is integral linearity applied.
If p is the maximum of the near exponent d*(Cx+Cv)+(d+1)*max(0,Cv)+2 and
far exponent d*Cx+(2d+1)*Cv+1, L>=2 absorbs the true addition factor two
into L^(p+1). The one inverse epsilon, original O exclusions and d>=2 remain.

## Verification and remaining scope

Four modules1275lines/6public/7private have exact import/status-only promotion;
[freeze](FULL_INDEXED_POSITION_C618_SHA256.txt) and
[transport](FULL_INDEXED_POSITION_C618_TRANSPORT.json) retain exact receipts.
All four modules belong in Estimates because the source bound consumes proved
numeric slice coefficients. Existing layer rules and old sources are unchanged.
Public declarations occur once in both registries; private helpers are excluded.
Current scratch strict checks exited0 in 18.187s/14.686s/15.464s/15.514s,
with trust0, warnings as errors and autoImplicit=false. Root and independent
full-source reviews passed. Source elaboration required explicit top-slot
reductions and Decidable-instance congruence; the log proof needed an explicit
natural exponent and exact real-power factorization. No statement changed.
All failed attempt logs remain retained. Production build67.754s and all
six actual-path strict checks127.983s completed with actual exit0. Root and
independent receipt/compiler/axiom QA passed; all six new public declarations
use only standard axioms. Unchanged final verification is still required
before checkpoint, with its actual stable-index receipt.

Other fixed orientations, one-fixed weighted events, ambient essential-supremum
transfer, physical prescribed events, unrestricted Delta and native mixed-fixed
cut composition remain separate. Complete P9.2/9.7 and Section6 do not follow
from these scoped regular-source pointwise estimates. External Sections3--5,
newBFK/12--15/Fable ownership remains protected; no independent first-eight
closure is asserted.
