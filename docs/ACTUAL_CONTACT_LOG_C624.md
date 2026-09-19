# C624: Actual C output contacts and logarithmic joint-volume bounds

## Authority and exact dependency removed

Locked arXiv:2408.07818v3, Proposition9.3(1), complete printed pages78--79,
including(9.26)--(9.29), was read in full and page79 visually inspected.
PDF SHA256:61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
This milestone removes the finite-depth angular summation and connects the
result to the ORIGINAL C output contacts, not arbitrary replacement phases.

Write q_k=2^(-k), D=d*2*2^(d-1), and V/C for nonnegative extended coefficients.
For d>=2 the existing cap-and-shell expression is bounded by

    D * (V * ofReal(q_N) + 2*N*C).

The only canceled factors are the strictly positive finite dyadic widths.
V/C may still be zero or infinite, and N=0 is retained. The existing proved
finite-cover theorem supplies an actual natural N satisfying

    q_N <= rho,  N <= 1 + log(rho inverse)/log(2),   0 < rho <= 1.

The exact inverse comparison and log identity are proved; no real cutoff
or original layer parameter is silently replaced by a rounded parameter.
The original sphere integral and both native sphere-times-velocity tubes
therefore have upper bound

    D * (V*ofReal(rho) + 2*ofReal(1+log(rho inverse)/log(2))*C).

Here V is the actual original speed-ball volume and
C=ofReal(2delta)*ofReal(2R)^(d-1). R/delta=0 remain allowed. The auxiliary
rho is independent of delta. In the specialization rho=delta with
0<delta<=1, the proved ball-to-coordinate-box bound gives

    D * ofReal(delta*((2R)^d + 4*(1+log(delta inverse)/log(2))*(2R)^(d-1))).

## Literal contact geometry

On the actual positive-epsilon angular input use the original serial C
output q, not independently specified outgoing coordinates. Existing exact
transported positions derive first-contact error zero for q.1 and
-epsilon*omega for q.2. The actual contact normal gives exact vector gaps

    v1-q.1.velocity = inner(v1-v2,omega)*omega,
    v1-q.2.velocity = (v1-v2)-inner(v1-v2,omega)*omega.

If the selected original output has speed<=R and any real time t2 satisfies
the second contact with the fixed original z7, the previously proved
two-contact Gram identity yields the tube around the literal nonzero
A=x1-x7+t1*(v1-v7), with width2epsilon*(R+norm(v7))/norm(A).
No bound on the fixed seventh speed, time gap, time sign or ordering is added.

The final two measure conclusions keep the original incoming ball, actual
q.1/q.2 output speed and original second-contact predicate. Their existential
second time is unrestricted; outer-measure monotonicity needs no assumed
measurability of the existential projection. Both conclusions use the native
unnormalized sphere product with original Lebesgue velocity volume.

## Source map

- [Finite sum compression](../Boltzmann/HardSphere/CollisionPolarDyadicLinearBound.lean):
  exact finite cap expression and actual inverse-angle integral, linear in N.
- [Exact logarithmic depth](../Boltzmann/HardSphere/DyadicLogDepth.lean):
  reuses proved finite coverage and proves the exact inverse/log bridge.
- [Native angular logarithmic bound](../Boltzmann/HardSphere/CollisionPolarLogBound.lean):
  finite expression selection and actual collision-sphere integral.
- [Both joint tubes](../Boltzmann/HardSphere/AffineTubeJointLogVolume.lean):
  literal normal/perpendicular native joint sets, arbitrary fixed centers.
- [Actual output contact tubes](../Boltzmann/Molecule/Definition93ActualCOutputContactTube.lean):
  literal selected-phase contact and both exact C vector consumers.
- [Native ball and coefficient](../Boltzmann/HardSphere/AffineTubeLogCoefficient.lean):
  volume-preserving coordinate box; exact delta/log coefficient, including
  zero radius/dimension in its stated standalone scope and arbitrary outer D.
- [Actual contact-set volume](../Boltzmann/Molecule/Definition93ActualCOutputContactLogVolume.lean):
  both original C outputs with original speed and existential second contact.

The [source freeze](ACTUAL_CONTACT_LOG_C624_SHA256.txt) and
[exact transport](ACTUAL_CONTACT_LOG_C624_TRANSPORT.json) record seven modules,
772lines,14public declarations and3private helpers. Every explicit public
is registered once; private helpers are excluded. Promotion changes only
scratch imports/status comments. Existing proof sources, environment,
gate scripts and protected work-split are unchanged.
Counts:4164imports/30938blueprint/28786public audit.

## Verification evidence

C623 actually pushed2dc7d8ab38c609c7693d1fa65e0f2803c660bd4b after production
69.445s/all8strict155.038s, final unchanged full107.033s actual0, all root and
independent QA and safe sairmath mainFF/push/readback. Its full log SHA
8668b7735755ac2244bbb3efe1593240bac8c0c2c9b7b39f885bc2d4e1d50a6c.

All current scratch strict checks completed actual0: C89414.580s,
C8955.051s,C89614.679s,C89715.065s,C89815.658s,C89914.941s,C90015.210s.
Exact current hashes, --trust=0 -DwarningAsError=true -DautoImplicit=false,
own scratch outputs and empty diagnostic logs are retained in transport.
Initial C894 failed two AC goals; explicit commutative simp repaired only
proof text. Initial C899 selected the wrong ofReal multiplication occurrence;
an explicit twice-delta equality repaired only the elaboration/proof.
Root and independent complete-source, repair-delta and scratch-receipt
reviews passed. Production build80.559s/all9actual-path strict157.514s
completed actual0. Root and independent receipt/compiler/axiom QA passed; all fourteen
new declarations use only standard axioms, and first eight logs are empty.
Stable strict index2a78c9454f6aadddca71f9eac0f87261a8f59fa0.
Production receipt SHA256:a4f6df7a438a4dd96e8b73fa8f85243634e6d322a38b5fd91d863a5fb7310ae7.
Strict receipt SHA256:5bc899e165aba41208e674eae9e9466481d799831b31388f4a600a7fa3a35ed0.
Completion SHA256:cba2502f845ef0044e6e9d1523fe3a10997b517fc0a3a59a73ce9fcee6c2191d.
Only these five evidence/resumption docs change after strict verification.
Unchanged stable full remains required before checkpoint.

## Residual boundary

The angular logarithmic estimate and literal contact-set volume are proved.
The native independent mixed-fixed C/O cut-source identity(9.26) is not.
The exact large/small-axis estimates must still be assembled with time,
original collision flux, Q support and essential-supremum transport.
The zero-axis branch is not removed as a null set. No original physical or
weak-contact indicator is replaced by regular-reduction existence.
Unrestricted Delta, full Proposition9.3/9.7 and the three real Section6
estimates remain open. Sections3--5/newBFK/12--15/Fable stay externally owned.
