# Author correction to equations (1.15) and (1.17)

The author clarified that (1.15) retains the Euclidean norm and uses
`|x-k| <= sqrt(d)`, and that (1.17) means classical differentiability in
position. This supersedes the earlier open question about the printed
unit-radius localization; it does not supply any missing dynamical estimate.

[BolNorm](../Boltzmann/Kinetic/BolNorm.lean) changes the actual `bolLocalSup`
carrier to the literal corrected closed ball. Consequently `bolNorm`,
`bolNormReal`, the initial-data source and the standing norm bounds use
that radius. The phase carrier, integer lattice, velocity supremum and
Maxwellian weight are unchanged.
[TheoremOneInitialRegularity](../Boltzmann/Statistical/TheoremOneInitialRegularity.lean)
already requires the actual pointwise spatial derivative and the joint
norm bound. Its convention is now documented as author-confirmed; no
velocity differentiability or continuity of the derivative is added.

[LatticeBallsCoverDimension](../Boltzmann/Estimates/LatticeBallsCoverDimension.lean)
proves the corrected coverage in every natural dimension by nearest-integer
rounding. The former unit-radius obstruction and positive-mass examples
remain available only for explicitly named `legacyUnit` definitions. They
no longer concern the corrected norm or restrict its dimension range.
The existing positive-mass examples retain their historical `originalBol`
carrier names; their zero-norm conclusions now explicitly use the legacy
unit-radius seminorm, never the corrected `bolNorm`.

[BolToL1](../Boltzmann/Estimates/BolToL1.lean) retains the actual factor
`volume (closedBall 0 (sqrt(d))) * gaussianMass beta d`. The page-62
remainder, tensor-power, terminal-rate and final-assembly coefficients are
updated consistently; unrelated collision/excluded-volume scales are not
changed. The representation-neutral
[common remainder boundary](../Boltzmann/Estimates/PageSixtyTwoCommonRemainderL1Boundary.lean)
now derives its L1 premise from Proposition 6.1 for every dimension.
The old low-dimensional entry delegates to this unconditional-in-dimension
proof. Proposition 6.1 itself remains an explicit upstream estimate.

[BolLocalizationGeometry](../Boltzmann/Kinetic/BolLocalizationGeometry.lean)
preserves the exact closed carrier for spatial ordinary/essential-supremum
and time-regularity arguments. Positive dimensions use the open ball with
the same radius. At dimension zero the position space is a singleton, so
an auxiliary open unit ball presents that same closed carrier; the norm's
radius is still zero there.

[BolLocalizationShift](../Boltzmann/Estimates/BolLocalizationShift.lean)
uses the proved bound `sqrt(d) <= d+1` to place displaced cells within the
finite integer-center neighborhood of radius `R+2(d+1)`. This is an upper
bound for counting, not a replacement of the norm's radius. Collision,
free-transport and initial-increment consumers carry that same neighborhood.
[BolLocalizationDyadicSum](../Boltzmann/Estimates/BolLocalizationDyadicSum.lean)
therefore counts `2^n+2(d+1)` and proves its Gaussian-weighted coefficient
finite using the existing affine-polynomial summability theorem.
[WeightedLatticeDyadic](../Boltzmann/Estimates/WeightedLatticeDyadic.lean)
likewise updates the exponential growth factor to
`exp(2*d*(d+1) + d^2/(2*theta))`.

The existing native bottom-sector and original-edge tube consumers also
read this exact corrected cell. In
[ActualOriginalEdgePositionTube](../Boltzmann/Estimates/ActualOriginalEdgePositionTube.lean),
the actual literal-minus-shift bottom radius is now
`sqrt(d) + abs(startTime)*L`. Accordingly
[ActualOriginalClockHorizon](../Boltzmann/Estimates/ActualOriginalClockHorizon.lean)
gives `originalLineTubeRadius` an explicit dimension parameter and uses
`sqrt(d) + H*L + 2*L*(atomCount*H)`. Existing fixed-box, uniform-volume and
clock-gain consumers receive that same parameter. The original line paths,
C/O contacts, clocks, centers, particles, epsilon and physical geometry
proofs are retained. The original native author confirmed that these paths
had no competing edits; no general Chapter12/13 work is duplicated.

All 178 required modules for the 87 changed source modules and the checked
Chapter6/Main final-rate entrypoints passed strict trust-zero,
warnings-as-errors, no-autoImplicit checks at default resources. All 335
public declarations passed the axiom audit with only the three standard
Lean axioms. The source, dependency and output hashes, successful receipts,
registrations, documentation checks and import-layer check are frozen in
`tmp/AUTHOR_SQRT_RADIUS_BATCH/review_manifest.json`.

The local checkout lacked compiled artifacts for 589 unaffected dependencies.
Their complete 1162-module source closure and toolchain files were verified
against integration and the published C1150 Git objects before cache reuse;
no old unit-radius artifact from the affected closure was reused. The
provenance and artifact hashes are frozen alongside the review manifest.

This does not claim that Chapters 6 or 7 are closed or that every downstream
module has been independently integrated. The norm has approximately 885
transitive consumers; independent integration must invalidate the remaining
affected old artifacts and run its production checks. Unchanged proofs are
reused at source level and rechecked where the changed core semantics require
it. No second copy of the analytic development is introduced.
