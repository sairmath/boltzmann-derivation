# Actual contact real-power and time gains (C625)

## Locked source and exact scope

Authority: arXiv:2408.07818v3, complete printed pages 78--79,
Proposition 9.3(1), equations (9.26)--(9.29). The locked PDF SHA256 is
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The complete proof context was reread, including the distinction between
large affine axis, small axis with high relative speed, and the remaining
small-relative-speed and distinct-layer cases. The latter two already have
the scoped C621 contact/time consequences; they are not reproved here.

C624 was verified and pushed as 557817d68a4c01902193a3ee4ad196678d71d888:
production build80.559s/all9strict157.514s and unchanged full105.884s actual0.
Its final log SHA256 is
6da228cd066c755d61856b3979a20a76fe84f71d69c2472018b4f025e0fb6291.
C625 removes the real-power and native affine-time estimates as supplied
premises and connects the actual large-axis C event to the existing
one-fixed-bottom regular source with the SAME original measurable Q.

## Direct derivation

Write A(t)=x1-x7+t*(v1-v7), rho=epsilon^upsilon and S=R+norm(v7).
For 0<epsilon<=1, 0<upsilon<1 and norm(A)>=epsilon^(1-upsilon),
the exact real-power identity rho*epsilon^(1-upsilon)=epsilon gives
norm(A)>0 and 2*epsilon*S/norm(A)<=2*rho*S. Also 0<rho<=1 and
log(rho^-1)=upsilon*abs(log epsilon). No parameter is rounded.
The proved native angular logarithmic coefficient therefore yields

    D * ofReal(rho*((2R)^d + 8*(1+upsilon*abs(log epsilon)/log 2)
      *(R+norm(v7))*(2R)^(d-1))),  D=d*2*2^(d-1).

The literal first and second C output contact sets inherit this bound;
incoming j=2 at each actual normal instead has bound

    ofReal(rho*(2R)*(4*(R+norm(v7)))^(d-1)).

The incoming branch is legal for C and O. These transverse gains require
d>=2. R=0, arbitrary signed times and the literal fixed seventh velocity
remain; no fixed-speed bound or measurable existential projection is added.

For the high-relative-speed time step let x and v be the original affine
data, v!=0, and 0<r<=1. Apply the existing finite scalar cover to
norm(x+t*v), not to a substituted time measure. The actual residence
theorem gives near mass 2r/norm(v) and shell mass 4s/norm(v). Cancel only
the positive finite shell width s. The exact native interval bound is

    integral_I min(V,C/ofReal(norm(x+t*v)))
      <= V*ofReal(2r/norm(v))
       + ofReal(1+abs(log r)/log 2)*C*ofReal(4/norm(v)) + C*volume(I).

Zero-axis times are in the near set, not discarded. V and C may be zero
or infinite. Taking r=epsilon, C replaced by C*ofReal(epsilon), and the
actual speed lower bound epsilon^(1-upsilon)<=norm(v), gives

    ofReal(epsilon^upsilon)*(2V + 4*ofReal(1+abs(log epsilon)/log 2)*C
      + C*volume(I)).

Finally, the original one-fixed-bottom source consumer is indexed by the
actual Fin2 output edge, with no case-sum factor. Exact seed/update/time
readbacks transport the original Q support to the literal event. On support,
the single negative incoming flux is at most norm(v1)+R. The SAME Q bound
B and the native event volume H give the normalized source bound

    (ofReal(norm(v1)+R)*B)*H*volume(I).

The existential contact set need not be measurable. Restriction to any
support-containing set and monotonicity bound the slice by its outer
measure; Tonelli is applied only to the actual measurable flux times Q.
The original time interval, fixed tuple, epsilon normalization, update,
incoming edge, selected outgoing edge and seventh phase are unchanged.

## Declaration map

- `HardSphere/ContactTubeRealPowerGain.lean`: two public declarations;
  real-power radius/log identities and native coefficient gain.
- `Molecule/Definition93ActualCOutputLargeAxisGain.lean`: two public;
  both actual C output event volume bounds.
- `Molecule/Definition93AffineAxisTimeIntegral.lean`: two public;
  constructed finite dyadic depth and native logarithmic time integral.
- `Molecule/Definition93ActualCOutputLargeAxisWeightedSource.lean`: one
  public, one private; actual SAME-Q source inequality for either output.
- `Molecule/Definition93ActualIncomingLargeAxisGain.lean`: one public;
  original j=2 per-normal contact gain.
- `Molecule/Definition93AffineAxisTimePowerGain.lean`: one public;
  exact native high-relative-speed epsilon-power integral.

Six modules821lines9public1private. Every public is registered exactly
once; the private support helper is excluded. Promotion changes only
scratch imports and the uncompiled-status phrase. Freeze and source
transport are in `ACTUAL_CONTACT_POWER_TIME_C625_SHA256.txt` and
`ACTUAL_CONTACT_POWER_TIME_C625_TRANSPORT.json`.

## Verification evidence

Current scratch strict checks completed actual0: C90115.188s,
C90214.927s, C90314.626s, C90416.179s, C90514.375s, C90614.933s.
All used --trust=0 -DwarningAsError=true -DautoImplicit=false and had
empty diagnostic logs. Earlier failures are retained: C901 local rho
unfolding, C903 local axis absolute value, C904 Fin2 constructor reduction,
and C906 two scalar-division normalizations. Repairs altered proofs only,
not public statements. Root and independent full-source reviews passed.
Production build completed actual0 in82.774s (12826 jobs); all eight
actual-path strict checks completed actual0 in156.369s. The first seven
diagnostic logs are empty; all nine new publics use only the standard
propext/Classical.choice/Quot.sound axioms. Root and independent exact
receipt/compiler/freeze/registry QA passed, with no source drift. The
strict receipt SHA256 is
9279e8d96a4b0a27cfaa3387f6664f7cf0d91baba868a86c44a2f5639f6142b9.
The unchanged stable full verification remains required before checkpoint.

## Remaining dependencies

The independent native two-atom mixed-fixed cut identity (9.26) is still
separate. The small-axis time estimate must be assembled with the actual
joint angular/source weight, and remaining branches require the original
support and real logarithmic constants. A pointwise measurable Q bound is
not an ambient essential-supremum transfer to a singular source. This does
not prove physical/weak indicators, unrestricted Delta, all of P9.3/P9.7,
or the three real Section6 estimates. Sections3--5/newBFK/12--15 and Fable
ownership remain unchanged; the protected main work-split edit is preserved.
