# C616: Original full-source perpendicular and indexed velocity gains

## Locked proof and original source

Authority: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete printed pages75--78 and rendered page78 were reread. This
translates the perpendicular-velocity case of Proposition9.2(2),
(9.16)--(9.21), through the original full angular formula (9.6).
The full molecule, original fixed flags, star/time Q, bottom-pair seed,
serial output and actual regular source are unchanged. All time integrals
retain their signed real domain. No end is retagged and no measure law
is inferred from support or from an ambient almost-everywhere statement.

## Literal C cross pairs

Either original C pair {1,4} or {2,3} has the same perpendicular relative
velocity norm. One OR event therefore constrains one perpendicular cylinder,
without a union factor. Both incoming speed bounds remain necessary:
they give collision flux at most 2R and the longitudinal cylinder length
2R. The transverse volume bound is `(2*delta)^(d-1)`. The first incoming
position and velocity volumes are genuinely integrated in the full source.

With time interval I, first-position box X, incoming speed ball V of
radius R, and perpendicular radius delta, the exact signed coefficient is
`(epsilon^(d-1))^-1 * B * (2R) * volume(I) * sphereMass * (2R) *
(2*delta)^(d-1) * volume(X) * volume(V)`.
The nonnegative norm is finite; positivity of the original normalization
then proves genuine unscaled-source Integrable Q before the signed bound.
Neither raw L1 nor a source correspondence is assumed.

Original D supplies width tau and ALL-edge support supplies the real
radii `L^Cx`, `L^Cv`, where `L=abs(log epsilon)`. Substituting
`delta=epsilon^upsilon` gives exact coefficient
`2^(d+1)*tau*sphereMass*c_d^2`, gain `(epsilon^upsilon)^(d-1)` and
real logarithmic power `d*Cx+(d+2)*Cv`, with the same inverse epsilon.
The exact identity needs positive dimension. The coefficient-one small
gain requires d>=2 and the explicit fixed-d/tau epsilon threshold; this
condition is not erased in dimension one. Absorption adds one log power.

Source modules:
[cross source](../Boltzmann/Molecule/Definition92ActualFullCCrossVelocityGain.lean),
[cross log](../Boltzmann/Estimates/ActualFullCCrossVelocityLogGain.lean).

## Uniform literal index theorem

The [indexed theorem](../Boltzmann/Estimates/ActualFullIndexedVelocityLogGain.lean)
uses the original Fin.append bottom0,bottom1,top0,top1 coordinates. Every
distinct C pair and every legal O pair is dispatched to its proved source
consumer. The unordered O pairs {0,2} and {1,3} remain explicitly excluded.
Reverse orders use norm symmetry. Every valid case retains the SAME Q,
original D, ALL-edge support, source, genuine raw L1 and inverse epsilon.

The common threshold uses the maximum of `tau*sphereMass*c_d^3` and
`2^(d+1)*tau*sphereMass*c_d^2`. It gives L>=1, so the real exponent
`max(d*(Cx+Cv), max(d*(Cx+2*Cv), d*Cx+(d+2)*Cv))+1` dominates all
case exponents even when Cx or Cv is negative. No rounding or unstated
nonnegativity condition is inserted. There is no sum over pairs or
extra factor two. This is a supplied pair, not a union over all pairs.

## Verification and remaining scope

Three modules922lines/4public/5private use exact import/status-only
promotion; [freeze](FULL_INDEXED_VELOCITY_C616_SHA256.txt) and
[transport](FULL_INDEXED_VELOCITY_C616_TRANSPORT.json) retain exact receipts.
All public declarations are registered once; private helpers are excluded.
Existing proof sources are unchanged. Root and independent full-source
reviews passed. Current scratch strict checks exited0 in
18.069s/15.400s/16.165s with trust0, warnings as errors and autoImplicit=false.
An explicit linear-arithmetic proof repaired only the elaboration of an
additive exponent comparison; no statement or mathematical premise changed.
Production build63.973s and all5 actual-path strict checks105.833s
completed with actual0. Root and independent receipt/compiler/axiom QA
passed. Unchanged full verification remains required before the checkpoint;
its actual stable-index receipt belongs in the checkpoint message.

Full position-pair/remaining external-position consumers, other fixed
orientations, weighted events, ambient essential-supremum transfer,
prescribed physical events, unrestricted Delta and native independent cut
composition remain separate. Complete P9.2/9.7 and Section6 do not follow
from these local regular-source estimates. Sections3--5/newBFK/12--15/Fable
external ownership is unchanged; first-eight independent closure is not claimed.
