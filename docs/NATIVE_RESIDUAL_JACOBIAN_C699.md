# C699: Actual native residual calculus and determinant control

## Locked proof and faithful representation

Authority: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`,
Proposition 9.3(2), Case 3, printed81--82, (9.42)--(9.45).
The complete printed81--83 context was reread and printed82 inspected
visually. This continues the actual source substitutions in C698.

Let Delta be the original signed second-minus-first clock difference,
and let c be Delta inverse times the difference between the terminal and
initial sheared positions. The actual native position map is
`Xi(v) = v - c + (epsilon/Delta) * (R_F(v-v1) thetaF + R_G(v7-v) thetaG)`,
where multiplication by scalars means the original Euclidean action.
The two native separation normals have the opposite signs to the paper's
normals, as already read back from the complete output joints in C698.

The existing normal reflection is retained, not replaced by an assumed
smooth frame. On the opposite closed hemisphere its squared denominator
is at least two. The actual total output normal agrees locally with the
normalized-vector formula away from zero, giving genuine local smoothness.
Centered normalization and rank-one reflection estimates give the explicit
bound `16 * norm(theta) / norm(relativeVelocity)` for each frame derivative.
The resulting actual derivative satisfies
`norm(D Xi - Id) <= abs(epsilon/Delta) *
(16*norm(thetaF)/norm(v-v1) + 16*norm(thetaG)/norm(v7-v))`.
The second chain derivative has its required negative identity sign.

Actual native reference-sphere vectors have norm one by their carriers.
Continuity of the determinant at the identity provides a positive threshold
depending only on dimension, chosen before every clock, endpoint, frame
and sphere vector. Smallness of the explicit scalar coefficient therefore
implies `abs(det(D Xi)) >= 1/2`. A universal operator-norm threshold of
one half is not asserted to control determinants in every dimension.

Native sphere-measure transport and an exact measurable hemisphere
partition preserve the SAME tests, inverse norms and unnormalized masses;
the boundary is counted once. The canonical total target normal is retained
on both branches. This does not assume a globally smooth frame.

Finally, multiplying Xi by nonzero Delta recovers the literal signed
position residual. The actual two dependent complete output joints supply
both relative-velocity identities internally and make this SAME Xi zero.
The second anchor is the first bottom-second phase, and both scalar flux
parameters remain in the complete joints. Their shared velocity is also
localized within `2*abs(epsilon)/abs(Delta)` of the actual boundary center.

## Declaration correspondence

| Module | Public | Removed dependency |
| --- | ---: | --- |
| `HardSphere/NativeHemisphereFrameSmooth` | 3 | Genuine local smoothness and denominator bound for the actual frame |
| `Molecule/NativeTwoPartnerResidualLocalization` | 1 | Localization from the actual original residual |
| `HardSphere/NativeHemisphereFrameDerivative` | 2 | Derived quantitative actual frame derivative |
| `HardSphere/NativeEquatorHemispherePartition` | 3 | Exact native fixed-reference transport and two-branch partition |
| `HardSphere/NativePositionResidualDerivative` | 3 | Actual signed map, smoothness and derivative perturbation |
| `Molecule/NativePositionResidualReadback` | 3 | Concrete native normal constructor and literal source readback |
| `HardSphere/NativeJacobianNearIdentity` | 1 | Dimension-only determinant threshold |
| `HardSphere/NativePositionResidualJacobian` | 2 | Native unit-sphere actual Jacobian consumer |

Eight modules954lines18public8private; exact18paths.
All18 public declarations are registered exactly once; the eight private
proof helpers are excluded. Only imports and the UNCOMPILED status line
change from the strictly checked ignored sources.

## Verification evidence

Expected4579imports31574blueprint29422audit declarations.
Every current source has an actual exit0 and empty strict log with
`--trust=0 -DwarningAsError=true -DautoImplicit=false`:

- Reaped26166: C1315/21.069s and C1316/16.370s.
- Reaped82182: C1317/19.371s; Reaped32622: C1318/29.762s.
- Reaped71664: C1319/18.989s, C1321/16.311s, C1322/16.932s.
- Reaped59315: C1320/20.810s.

C1317's initial80124 failed only on additive elaboration and ambiguous
normalization; five proof-only edits repaired it. C1319's16407/7748/61982
attempts failed on function/composition elaboration; explicit functions,
evaluation argument and genuine typed HasFDerivAt composition repaired it.
Independent inverse-delta review confirmed unchanged public statements.
All current sources received full ROOT and independent source/API review.
Exact source/production hashes and receipts are recorded in
[the freeze manifest](NATIVE_RESIDUAL_JACOBIAN_C699_SHA256.txt) and
[the transport record](NATIVE_RESIDUAL_JACOBIAN_C699_TRANSPORT.json).

Production46621 completed actual0: build105.138s and all10 actual-path
strict checks142.004s (eight sources, umbrella, audit).
Source and umbrella logs are empty. All18 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `31ba0bf0b44f76ce4d47a1fe20cb8a2a77328d24`.
Completion SHA256: `2315252ba87b42050d0c87cc3eaf30e87ccd33f20d4fa792b3b13cc3af47d268`.
Results SHA256: `9542f844d43f3ac50079ee2da94e812d8b8e5a357c100dd1532ee55b3ccada00`.
Strict-results SHA256: `2ecf70e0a81a45d0277da48f62eb0b149865bf2f43a6ed526e6d4c991a36b69f`.
Environment SHA256: `5a2a838157f47bd4d32611bef3ee3a7d921efbe983e6f86e836add8e3d9c113c`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C699 completed full gate, commit or push is claimed yet.

## Remaining proof steps

The determinant bound is for the actual normalized residual, not by itself
a nonlinear injectivity theorem or a prescribed-boundary integral law.
The actual one-to-one substitution, physical boundary pushforward/density,
original support and scalar/window bounds, and full Case3 still remain.
Smallness absorption from the original real layer exponent is separate.
No unrestricted Delta, full P9.3/P9.7, Section6 or first-eight closure is
claimed. No supplied derivative, smoothness, alignment or residual equation
has been used in place of the actual inputs. Native dimension-two sphere
atoms remain intact. External Sections3--5/12--15/newBFK/Fable and protected
MAIN are unchanged. Future C1323+ candidates remain ignored and excluded.
