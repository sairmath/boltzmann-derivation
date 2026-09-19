# C623: Native joint angular affine-tube bounds

## Authority and dependency removed

Locked arXiv:2408.07818v3, Proposition9.3(1), complete printed pages78--79,
including(9.26)--(9.29), was read in full and page79 visually inspected.
PDF SHA256:61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
This milestone proves the actual sphere cap estimate, translated velocity
slices, finite inverse-angle integral and both native joint tube volumes.
No angular estimate or zero-angle nullity is assumed.

For unit axis a write P_a(x)=x-inner(x,a)*a and s_a(omega)=norm(P_a(omega)).
The unnormalized collision-sphere measure is the existing radial-cone
measure, so the literal cone over s_a<=q is contained in a unit ball and
a perpendicular cylinder. The proved bound is d*2*(2q)^(d-1), in ENNReal.

For normal C velocity, p=P_nu(omega), q=P_nu(b), and p nonzero:
the original tube implies the scalar slab centered at inner(q,p)/norm(p)^2,
with width delta/norm(p). For perpendicular C velocity choose an actual
unit eta orthogonal to nu (constructed for d>=2). With
k=eta-inner(eta,omega)*omega, the slab center is inner(b,eta)/norm(k),
width delta/norm(k), and norm(k)=s_eta(omega). The scalar constraint is
proved even when k=0; normalization is used only in the nonzero slice.
Both slices integrate the original v2 with norm(v2)<=R, u=v1-v2.
No shifted-center constraint is replaced by a small collision-flux claim.

## Source map

- [Actual sphere caps](../Boltzmann/HardSphere/CollisionPolarCapVolume.lean):
  measurable double caps and their native radial-cone volume bound.
  q=0 and d=1 are retained; no positive gain is claimed for d=1.
- [Normal velocity slice](../Boltzmann/HardSphere/NormalAffineTubeVelocitySlice.lean):
  exact scalar projection and translated slab volume for arbitrary b/v1.
- [Perpendicular velocity slice](../Boltzmann/HardSphere/PerpendicularAffineTubeVelocitySlice.lean):
  constructs eta, proves the polar norm identity and scalar constraint,
  and bounds the original velocity ball using the native slab theorem.
- [Finite dyadic integral](../Boltzmann/HardSphere/CollisionPolarDyadicSlices.lean):
  q_k=2^(-k); every actual s in[0,1] belongs to the small cap or a dyadic
  shell. Shells are enlarged to containing caps for an upper bound, not
  asserted to form a disjoint cap partition. For arbitrary ENNReal V/C:

      integral min(V,C/ofReal(s)) d(sigma)
        <= V*[d*2*(2q_N)^(d-1)]
         + sum k<N (C/ofReal(q_(k+1)))*[d*2*(2q_k)^(d-1)].

  N=0 and V/C zero or infinite remain valid; no infinite-series or
  asymptotic/logarithmic conclusion is taken from this finite estimate.
- [Normal joint tube](../Boltzmann/HardSphere/NormalAffineTubeJointVolume.lean):
  Borel joint set, native product-section identity and actual slice bounds
  yield the same finite expression for sigma.prod(volume) of the tube.
- [Perpendicular joint tube](../Boltzmann/HardSphere/PerpendicularAffineTubeJointVolume.lean):
  same conclusion for the other C velocity component; eta is constructed
  internally and disappears from the statement and bound.

Both joint conclusions use d>=2, R/delta>=0, any finite depth N and
arbitrary fixed v1/b. V is the ACTUAL volume of closedBall(0,R), and
C=ofReal(2delta)*ofReal(2R)^(d-1). The exceptional set s=0 has zero measure
under the actual sphere measure by the q=0 cap bound. No ambient AE fact
is transferred to a singular measure.

The [source freeze](JOINT_ANGULAR_TUBE_C623_SHA256.txt) and
[exact transport](JOINT_ANGULAR_TUBE_C623_TRANSPORT.json) record six modules,
796lines,11public declarations and3private helpers. Every explicit public
is registered once; private helpers are excluded. Promotion changes only
scratch imports/status comments. Existing proof sources, environment,
gate scripts and protected work-split are unchanged.
Counts:4157imports/30924blueprint/28772public audit.

## Verification evidence

C622 actually pushed5dd6cc95e617f042d3edfab6124311c6a10f385a after production
49.779s/all5strict109.140s, final unchanged full103.565s actual0, all root and
independent QA and safe sairmath mainFF/push/readback. Its full log SHA
2786ce6f277e07185f452723ed31dcda4ae504ff2f96bb244e606ec727fbc7b1.

Current scratch strict checks all completed actual0: C88816.409s,
C88915.748s,C89014.346s,C89114.643s,C89215.259s,C89315.430s.
Exact source hashes, --trust=0 -DwarningAsError=true -DautoImplicit=false,
own scratch outputs and empty diagnostic logs are retained in transport.
Initial attempts found elaboration/typed-continuity, commutation and
unused-tactic issues; root repairs changed no public statement or premise.
Root and independent full-source and exact scratch-receipt reviews passed.
Production build69.445s/all8actual-path strict155.038s completed actual0.
Root and independent exact receipt/compiler/axiom QA passed; all eleven new declarations
use only standard axioms, and the first seven strict logs are empty.
Stable strict index6fa5635ec8348042a19adb106a501eaaf392824f.
Production receipt SHA256:a5322f8a1b4ae1ba76ccc0d8ad49f619e8b74278211fef37a4c156ab5b4d3fe8.
Strict receipt SHA256:5b2433229911fb82ca9d7054ef9a996bab8d26ff44805849a5ba0dcb2194b0c4.
Completion SHA256:2f03d5c9a388079cabe36acbee182b150e62a01fa63308f2538fff524018681b.
Only these five evidence/resumption docs change after strict verification.
Unchanged stable-index full verification remains required before checkpoint.

## Residual boundary

The finite dyadic sum is not yet the logarithmic loss estimate. In d=2
one cannot claim a uniform O(delta) angular bound without the logarithm.
These native product-volume results do not establish the physical source
factorization(9.26), unrestricted Delta, mixed-fixed general C/O cut laws,
weak/physical prescription indicators, essential-supremum transport,
complete Proposition9.3/9.7 or any of the three real Section6 estimates.
Sections3--5/newBFK/Sections12--15/Fable remain externally owned.
