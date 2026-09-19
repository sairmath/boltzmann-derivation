# C598: Original two-fixed-bottom source and coefficient-one estimate

Baseline: verified/pushed C597 `bb1b1fed10ed0e5bb69d04945d85fdb9f0759ffa`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages75--77 were reread, with visual inspection of75--76.
The target is the bottom-fixed case in Proposition9.1(1), (9.2)--(9.4):
the paper reuses the outgoing-coordinate and time integration from (7.15),
then deduces the coefficient-one bound by evaluation of the SAME test.

## Actual dependency removed

The local zero/Dirac calculation was already proved. C598 does not repeat
it on a replacement measure. It identifies the EXISTING retained-fixed-bottom
source of an actual one-atom molecule with its original local phase-time
law, mapped by the original all-edge/time update, and applies that identity
to the actual normalized original integral.

The structural premises are the original schedule having one atom and
membership in the original fixed-end carrier being equivalent to being an
original bottom end. Thus the complementary bottom carrier is empty;
its native product volume is a UNIT Dirac, not zero. The existing exact
bottom partition reads back the supplied fixed tuple. The actual scheduled
list has one entry, so its original raw-state kernel is precisely the local
kernel followed by its existing state update. No source equality, support,
contact existence, probability or normalization hypothesis is supplied.

The shape excludes disconnected empty-edge spectators: such edges are
bottom ends but cannot be original fixed nonempty ends. It is not a theorem
about arbitrary one-atom molecules with extra empty components. All original
edge labels, ordered branch presentations, C/O kinds, natural dimensions,
real epsilon values and supplied bottom phases remain unchanged.

The literal associated-operator epsilon factor equals one by a separate
structural proof. The original nonbottom integration carrier is equivalent
to the star carrier under the fixed/bottom shape. The existing actual
top-slot equivalence gives star count equal to twice the atom count and
therefore exponent zero. This normalization theorem needs neither the
singleton hypothesis nor positivity of dimension or epsilon.

## Same-test integral consumers

At an actual strict incoming contact, the original source is the unit Dirac
at the original state updated by the ordered serial C/O output and the SAME
signed real time. For measurable real Q, this proves real integrability and
the exact normalized evaluation. With no strict contact, the original source
is zero, proving integrability and zero integral even without measurability.

Splitting these alternatives proves, at every supplied fixed-bottom tuple,
that a pointwise bound `abs (Q state) <= B` implies the normalized original
integral has absolute value at most B. No per-fiber L1 premise is assumed.
Nonnegativity of B follows from its own bound at the existing original seed.
Time windows and all other restrictions remain in Q; no time-dependent factor
is removed. The original epsilon factor is displayed and evaluated, not
silently dropped. The estimate's coefficient is exactly one.

## Source map and residual scope

- `Definition91ActualTwoFixedBottomSource`: exact original source identity,
  SAME nonnegative test transport and structurally derived epsilon factor.
- `Definition91ActualTwoFixedBottomEvaluation`: normalized real contact
  evaluation, absent-contact zero and integrability with the actual bound.

These are original-carrier results for the existing REGULAR source. The
printed weak incoming inequality in (9.3) still needs its grazing comparison;
ordinary incoming-volume nullity cannot be transferred without proof to a
singular copied fixed-boundary law. The bound used here is pointwise, not an
ambient all-edge essential-supremum assertion. Fixed-top symmetry, mixed-side
O orientations, unrestricted Delta and physical prescribed events remain
separate. No full Proposition9.1, P6.2 or chapter closure is claimed.

Native independent C/O cut-operator composition, the other elementary
component estimates, actual good/bad support and external counting remain
in the Section6 dependency chain. Section6's three principal estimates do
not close independently of later sections. Sections3--5, all new BFK,
Sections12--15 and Fable counting retain their external proof ownership.

## Verification

Two modules,307 lines, six explicit public declarations and no private helpers.
Both exact scratch checks passed (16.509s/15.727s) with
`--trust=0 -DwarningAsError=true -DautoImplicit=false`. Independent complete
source and final elaboration-only delta reviews passed.
Repairs only spell singleton reduction, Fintype-independent cardinalities,
local notation constructors/projections and the explicit mapped Dirac point.
No mathematical statement or premise changed. Production build54.303s/all
four actual-path strict92.809s completed with actual exit0; root receipt/
compiler/standard-axiom QA passed. Final unchanged full verification remains
required, with its actual receipt in the commit message.
The [source freeze](ACTUAL_TWO_FIXED_BOTTOM_C598_SHA256.txt) and
[exact transport](ACTUAL_TWO_FIXED_BOTTOM_C598_TRANSPORT.json) preserve
the proof text, allowing only scratch-import and status-comment changes.
No old production source, environment, verification script or protected
main work-split edit is changed.
