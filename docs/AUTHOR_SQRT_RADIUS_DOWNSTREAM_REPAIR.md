# Corrected localization radii in the remaining analytic consumers

The first complete integration build of the author-confirmed sqrt-d norm
found two analytic consumers still using the old localization neighborhood.
This follow-up repairs those consumers and their explicitly propagated
constants. It contains no Definition 3.17 source or registry change.

[MildSpatialGradientBolControl](../Boltzmann/Estimates/MildSpatialGradientBolControl.lean)
now uses the actual proved initial-shift neighborhood `1+2*(d+1)` in both
its displayed gradient coefficient and its proof. The shift itself still
has norm at most one. The joint norm, time-slice initial regularity and
local classical construction carry that same coefficient in
[MildJointBolControl](../Boltzmann/Estimates/MildJointBolControl.lean),
[TimeSliceInitialRegularity](../Boltzmann/Estimates/TimeSliceInitialRegularity.lean)
and [TheoremOneClassicalLocalConstruction](../Boltzmann/Main/TheoremOneClassicalLocalConstruction.lean).
The same-representative increment coefficient and its zero-horizon reader
are corrected in
[SameRepresentativeIncrementPropagation](../Boltzmann/Main/SameRepresentativeIncrementPropagation.lean)
and [ClosedHorizonIncrementPropagation](../Boltzmann/Main/ClosedHorizonIncrementPropagation.lean).

[MildGaussianBolNormBound](../Boltzmann/Estimates/MildGaussianBolNormBound.lean)
uses `2^n+2*(d+1)` in its local majorant, inner neighborhood sum and Tonelli
reordering. This is exactly the neighborhood in the previously proved
Duhamel and weighted dyadic estimates. No new norm-evolution premise or
larger Gaussian reserve is assumed.

The seven source changes retain the original dimension, density, derivative
field, time interval and Gaussian schedule. The numerical neighborhoods are
derived counting bounds, not a redefinition of the Euclidean sqrt-d cells.
All thirteen public declarations already have one registry and axiom-audit
entry; no registrations are added or removed by this repair.

The author checks the seven changed modules and the unchanged intervening
`PhysicalGaussianSolutionBolControl`, with trust zero, warnings as errors,
no auto-implicit parameters and default resources. Exact old/new Git blobs,
source and dependency hashes, successful check receipts and the thirteen
public axiom results are recorded in
`tmp/AUTHOR_SQRT_RADIUS_REPAIR_BATCH/review_manifest.json`. Independent
integration keeps the first failed build as evidence and validates the new
fixed batch separately; this note does not claim that the complete
integration build has passed.
