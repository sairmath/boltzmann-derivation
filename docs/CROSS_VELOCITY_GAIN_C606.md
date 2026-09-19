# C606: Actual C cross-pair perpendicular velocity gain

Baseline: verified/pushed C605 `6c4353ac5617715a019a5bcdedd2f6151d79dcb8`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete P9.1/P9.2 printed pages75--78 and the fixed-constant convention
on page14 were read, including visual formula checks on pages77--78.
This follows the perpendicular case of (9.21), for the literal C pair
{1,4} in (9.14). It does not assert all velocity cases or full P9.2.

## Exact geometric volume lemma

For each actual unit normal, a reflection gives orthogonal coordinates.
The integrated velocity v2 itself is rotated, not the relative velocity.
For arbitrary fixed v1, the actual set is

```
{v2 | norm(v2)<=R and norm((v1-v2)-inner(v1-v2,omega)*omega)<=delta}.
```

Its distinguished coordinate lies in [-R,R]; the other coordinates lie
in delta intervals centered at the corresponding coordinates of rotated
v1. Actual volume preservation of the reflection and Euclidean/Pi map,
followed by the exact coordinate-box formula, gives volume at most
ofReal(2R)*ofReal(2delta)^(d-1). This is uniform in arbitrary fixed v1.
Zero radii and d=1 are included; d=1 gives no small perpendicular gain.
No measurable choice of rotation, Jacobian premise, fixed-speed condition
or restriction of ambient AE to a singular source is assumed.

## Actual source and original support

Original positive-epsilon angular displacement gives contact normal omega.
The original C output and literal bottom0/top1 readers give the gap
u-inner(u,omega)*omega, where u=v1-v2. The SAME original Q, retained fixed
tuple, inverse seed, time interval and regular source measure remain.
Only where Q is nonzero, BOTH original incoming speed supports give
flux<=2R. Perpendicular proximity does NOT imply flux<=delta.

The actual omega-dependent cylinder is measurable for each omega. Its
uniform proved volume bound and nested lower integrals give the norm and
signed coefficient

```
B * (2R) * volume(Icc a b) * sphereMass * (2R) * (2delta)^(d-1).
```

All sphere/source measures are unnormalized. Finite normalized norm and
positive original epsilon factor imply genuine UNSCALED actual-source L1.
There is no supplied source identity, volume, L1 or disintegration premise.

## Original D and real logarithmic gain

The consumer retains original D and ALL original edge position/velocity
support, real Cx,Cv, centers, arbitrary original fixed tuple and SAME Q.
D supplies the actual closed layer interval with exactly real width tau.
For d>=2, delta=epsilon^upsilon and epsilon<=1 imply delta^(d-1)<=delta.
With R=abs(log epsilon)^Cv, the exact sufficient coefficient is
K=2^(d+1)*tau*sphereMass and the real log exponent is2Cv. The paper regime
0<upsilon<1/2 is explicit. At epsilon<=exp(-max1 K), coefficient absorption
gives coefficient one, exponent2Cv+1 and unchanged epsilon^upsilon. No
inverse epsilon or physical dimension change occurs. The threshold fixes
d and tau first; epsilon-varying tau needs a separate uniform bound.

## Verification and residual scope

Three modules711lines/four public declarations/five private helpers use
exact import/status-comment scratch promotion. Public names are registered
once; private helpers excluded. No old proof module changes. The geometry
is in HardSphere, actual source in Molecule, numeric consumer in Estimates.
Scratch strict checks completed actual0 in17.056s/17.311s/16.017s with
trust0, warnings-as-errors and autoImplicit=false. C811 initially failed
16.645s, then17.283s, only at conditional-integral elaboration/deprecated
API/zero multiplication. Explicit indicator integration repaired those
proof steps without changing the statement. Root full-source review and
independent geometry/source/consumer review passed. Production build72.921s
and all five actual-path strict checks110.291s completed with actual0 at
tree2caabe37a98f6f42778c7857bb7cf656b1f09532. Root receipt/compiler/standard-
axiom QA passed. Unchanged final verification remains required, with actual
stable-tree receipt in the checkpoint message. Counts:4076imports/
30779blueprint/28627public audit.

Other velocity pairs, position/tube cases, other fixed orientations,
singular essential-supremum bridges, physical acceptance, unrestricted
Delta, native independent cut composition, P9.7 and Section6 assembly
remain. Sections3--5, new BFK, Sections12--15 and Fable ownership unchanged.
