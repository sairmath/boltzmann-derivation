# C609: Literal positions, translated tubes and signed-time integration

Baseline: verified/pushed C608 `892da4a44d29821150ed28cfc0fc58b08d0d503f`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The full Proposition9.1/9.2 context on printed pages75--78 and visual
page78 were read. This milestone translates the position paragraph after
(9.21), retaining actual angular inputs, arbitrary external centers and
every signed real time. It does not yet assert the original-Q position gain.

## Actual transported positions

For either atom kind, the four literal angular phases have transported
positions among x1+t*v1 and x1+t*v1-epsilon*omega. These equalities follow
from the original serial collision geometry and the literal O identity.
The diameter is at most abs(epsilon), without adding a collision equation
as a premise. Consequently proximity to an external center gives

```
norm((x1-center)+t*(v1-vj)) <= abs(epsilon)+rho,
```

and proximity of two literal positions gives

```
abs(t)*norm(vi-vj) <= abs(epsilon)+rho.
```

These are exact algebraic readbacks, not volume gains or a claim that the
excluded O serial pairs yield a gain. Original source support transfer and
the paper's allowed-slot conditions remain necessary at later consumers.

## Translated velocity volumes

An external center yields a SHIFTED normal slab, not a small unshifted
relative normal velocity. A volume-preserving reflection rotates the
integrated velocity. Its distinguished coordinate has a translated interval
of length2delta, while every other coordinate lies in [-R,R]. The proved
volume bound is (2delta)*(2R)^(d-1), uniform in the shift and fixed velocity.
No measurable choice of a family of rotations is assumed.

For nonzero signed t, the full position tube lies in the genuine ball of
radius h/abs(t) centered at v1+t^(-1)*a. The normal tube gives the slab
center -inner(a,omega)/t. Orthogonal-projection contraction puts the
perpendicular tube into the existing cylinder at the SAME shifted vector
center. Haar translation and the proved slab/cylinder bounds give the
exact three slice volumes. The original velocity cutoff remains in their
source sets; zero radii and arbitrary fixed/external centers are retained.

For 0<=delta<=2, the volume coefficients can be made linear in delta:
c_d*2^(d-1), 2*(2R)^(d-1), and (2R)*2^(2d-3), respectively. Here c_d is the
existing exact Euclidean ball constant, not a new unspecified constant.
The perpendicular linear gain explicitly requires d>=2. These numeric
wrappers remain in Estimates, preserving the existing import layers.

None of these shifted constraints bounds collision flux by delta. Original
nonzero-Q speed support must instead supply the bound2R in the source proof.

## Constructed signed-time cover and integral bound

For 0<r<=1, a finite N is constructed with 1<=2^N*r and
N<=1+abs(log r)/log2. Every real t is either in abs(t)<=r, in one of the
N closed shells 2^n*r<=abs(t)<=2*(2^n*r), or in abs(t)>=1. Zero and negative
times are retained. Shell overlap is harmless for nonnegative upper bounds.
The near window has volume2r, and each shell has volume at most4*(2^n*r).

If a nonnegative slice f is bounded by V in the near window and by
A*h/abs(t) for abs(t)>=r, its integral over the ORIGINAL Icc(a,b) is at most

```
2r*V + (1+abs(log r)/log2)*(4h*A) + h*A*volume(Icc(a,b)).
```

The proof constructs the cover and integrates its finite majorant; the
logarithmic count is not an added assumption package. The interval's
location is arbitrary, the tail retains its actual measure, and the bounds
also hold for nonmeasurable f via measurable constant majorants. Finiteness
and original source/Q instantiation are separate tasks, not inferred here.

## Verification and remaining scope

Six modules851lines/15public/3private were promoted with exact import and
status-comment substitutions only. The [freeze](POSITION_TUBE_SLICES_C609_SHA256.txt)
and [transport](POSITION_TUBE_SLICES_C609_TRANSPORT.json) record every source
and successful scratch receipt. Strict trust0/warnings-as-errors/no-auto-
implicit checks all exited0:23.288s/15.695s/5.768s/17.156s/5.141s/16.465s.
Local elaboration/linter repairs changed no mathematical statements.
Root and independent full-source reviews passed. Public declarations are
registered once and private helpers excluded. Production build65.312s and
all eight actual-path strict checks140.404s exited0. Root receipt/compiler/
standard-axiom QA passed. Unchanged final verification remains required;
its stable-index receipt will be in the checkpoint message. No old proof
source is changed.

The next step is the literal original-Q norm integral, actual unscaled L1,
and signed bound for each allowed position condition, followed by the
original-D/real-log consumer. Other fixed orientations, all-free position
cases, singular essential-supremum bridges, physical acceptance, unrestricted
Delta, native independent cuts, Proposition9.7 and Section6 assembly remain.
Sections3--5, new BFK, Sections12--15 and Fable ownership are unchanged.
