# C621: Original-layer time windows and two-contact velocity bounds

## Locked proof

Authority: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed78--79 and rendered79 were reread. These four modules
translate the short-window last paragraph of Proposition9.3(1), the exact
velocity consequence of(9.29), and the time-residence argument following
(9.28). Original labels, real D, signed times and real powers are retained.
They do not assume or establish the separate native cutting law(9.26).

## Different original layers give one fixed short interval

The [layer-window module](../Boltzmann/Molecule/Definition93DistinctLayerShortTime.lean)
chooses an interval using only the two ORIGINAL numerical layer labels.
If the first label is smaller, the interval is
`[upper(first)-delta, upper(first)]`; otherwise it is
`[lower(first), lower(first)+delta]`. Thus its location is fixed before
choosing either time, rather than centered at the variable second time.
Two times in the original distinct layer windows with absolute difference
at most delta force the first time into this one interval. The proof
derives the relevant ordering from the labels and positive layer width;
no supplied covering interval or chronological schedule is assumed.

The original strict real domain D implies these closed layer memberships
pointwise. No AE identification of open and closed intervals is used.
The selected interval is measurable and its native volume is exactly
`ofReal delta`, including the zero-volume singleton at delta=0 and empty
interval at delta<0. In particular no factor two is introduced here.

## Two original contacts imply the literal real-power velocity bound

The [contact-power theorem](../Boltzmann/Molecule/Definition93TwoContactVelocityGain.lean)
keeps both literal contact errors, endpoint position and velocity distances
at most `epsilon^(1-upsilon)`, the actual bound `abs(t2)<=T`, and separation
`epsilon^upsilon<=abs(t2-t1)`. For `0<epsilon<=1` and `0<=upsilon`, it proves
`norm(vj-v1)<=(3+T)*epsilon^(1-2*upsilon)`.
The exact C620 contact subtraction gives `2*epsilon+rho+T*rho`; the comparison
`epsilon<=rho` with `rho=epsilon^(1-upsilon)` gives `(3+T)*rho`.
Division uses the strictly positive REAL power epsilon^upsilon, and the
real-power subtraction identity gives the exact exponent 1-2*upsilon.
T's nonnegativity follows from its actual absolute-time bound. No integer
rounding, unspecified error or implicit coefficient replaces these steps.
The inequality also holds for larger upsilon, without claiming a small gain
outside the paper's range. An angular consumer derives the first contact
from the actual C/O transported-position readback; the second remains explicit.

The [original-D consumer](../Boltzmann/Molecule/Definition93OriginalLayerContactVelocityGain.lean)
removes T and timeBound from the public application. The ORIGINAL strict
layer constraints give `-tau<time<ellHi*tau` and therefore
`abs(time)<=max(1,ellHi)*tau`. The maximum is necessary to retain layer zero
and signed times; no lowestLayerPositive or nonnegative-time premise is added.
Both ordinary and actual-angular consumers use the original first/second
atom times and conclude the coefficient `3+max(1,ellHi)*tau`. Contacts,
endpoint proximity and actual time separation remain explicit residual inputs.

## Exact affine time residence

The [residence theorem](../Boltzmann/Molecule/Definition93AffineTimeResidence.lean)
projects the original affine vector x+t*v onto its nonzero velocity v.
Cauchy--Schwarz confines every time with `norm(x+t*v)<=r` to the fixed
interval centered at `-inner(v,x)/norm(v)^2`, radius `r/norm(v)`.
The residence set is measurable and its native real volume is bounded by
`ofReal(2*r/norm(v))`. This is a volume UPPER bound for the residence set,
not an asserted equality. The interval itself has exactly that volume.
All dimensions, signed times and real radii remain; for negative radius
both sets are empty. No replacement velocity scale or assumed cover is used.

## Verification and remaining dependencies

Four modules449lines/11public/2private are promoted by exact import/status
substitutions. [Freeze](TWO_CONTACT_TIME_GAINS_C621_SHA256.txt) and
[transport](TWO_CONTACT_TIME_GAINS_C621_TRANSPORT.json) record actual hashes
and current scratch strict receipts: exit0 in15.784s/15.938s/15.868s/14.047s,
with trust0, warnings as errors and autoImplicit=false. One linter-only
sequence repair and two additive elaboration repairs changed no statements.
Root and independent full-source/delta reviews passed. Eleven public
declarations are registered exactly once; two private helpers are excluded.
Production build51.897s and all six actual-path strict checks123.505s
completed actual0. Root and independent receipt/compiler/axiom QA passed;
all eleven public declarations use only standard axioms. Unchanged full
final verification remains required before checkpoint with its stable-index
receipt; no final completion is yet claimed.

These genuine geometry/time-volume dependencies do not produce a two-atom
source measure. The native mixed-fixed C/O independent cutting law(9.26),
physical contact indicator, wedge-to-angular-tube volume bounds, ambient
essential-supremum transfer, unrestricted Delta and full P9.3/9.7 remain.
Section6's three principal estimates still depend on later sections; no
independent first-eight closure is asserted. External Sections3--5,
newBFK/12--15/Fable ownership and main's protected edit remain unchanged.
