# C776: complementary source coordinates and the actual joint residual limit

Locked authority: arXiv:2408.07818v3, Definition7.3, Remarks7.4--7.7,
Proposition8.14 (8.3)--(8.6) and Remark8.15, printed pp.64--74.
The proof keeps the original fixed values jointly, the SAME continuous
compact test Q, all unconsumed vector residuals and every radial residual.
It does not restrict an ambient measure identity to the consumed-zero slice.

## Actual declarations, paper premises and downstream calls

Names below have prefix `Boltzmann.Molecule`. The actual mask, original
atom/Bool labels, signed clocks, empty carriers and isolated empty edges
are unchanged. Acyclicity and positive dimension/epsilon appear only at
the displayed consumers that need them; no fullness or source-law premise
is introduced.

| Actual declarations | Original hypotheses / correspondence | Proved result and downstream use |
|---|---|---|
| [ActualComplementVectorTransport](../Boltzmann/Molecule/ActualComplementVectorTransport.lean): `retainedVectorEdgeEquiv`, `complementPhaseEquiv`, its two measure-preservation theorems, `nonbond_not_consumed`, `affected_bond_retained_iff_last` | Original line-path well-formedness, presentations and arbitrary actual selection. | Literal retained edges are all original bottoms plus unconsumed atom outputs; every affected high-to-low bond chain retains exactly its last bond. Native phase volume and all original signed-clock volume have coefficient one. Fixed and empty edges are retained. Supplies the actual carrier for root-source transport, not just a cardinality identity. |
| [ActualVectorRootBasisTransport](../Boltzmann/Molecule/ActualVectorRootBasisTransport.lean): `rootCoordinateEquiv`, `rootPhaseEquiv`, `measurePreserving_rootPhaseEquiv`, `measurePreserving_originalRetainedReader` | Same actual data plus original parent acyclicity; jointly integrate ALL original fixed parameters. | Independently constructed original vector-chain measure times fixed-parameter volume maps, under its unchanged all-edge reader, to native retained-edge volume. Exact one-root normalization is reused; untouched stars and fixed edges occur once. This supplies the VECTOR base for the pending causal radial transport. It is not an asserted independent fixed marginal. |
| [ActualResidualSliceApproximation](../Boltzmann/Molecule/ActualResidualSliceApproximation.lean): `exists_bound_and_ae_tendsto_complementResidual` | Positive d/epsilon, SAME continuous compact original bottom/output Q; nonnegative compact unit-mass profile on the native complementary space. | Derives weighted slice L1 at EVERY bottom, one integrable compact-bottom bound and bottom-AE real-atTop convergence to the existing fixed-bottom residual-Dirac integral. No inverse continuity, domination or L1 premise is supplied. Used by the joint limit below. |
| [ActualResidualSliceJointMeasurability](../Boltzmann/Molecule/ActualResidualSliceJointMeasurability.lean): `measurable_inverseTest_joint`, `measurable_inverseTest_complement_joint` | Merely measurable SAME joint Q, arbitrary dimension/epsilon and actual mask. | The existing inverse weighted test is a measurable zero extension along the actual strict joint embedding; compose with continuous consumed-zero insertion. Empty strict strata require no Nonempty assumption. This is pointwise measurability, not ambient AE trace restriction. |
| [ActualResidualSliceJointLimit](../Boltzmann/Molecule/ActualResidualSliceJointLimit.lean): `integrable_and_tendsto_joint_complementResidual` | Exactly the slice-approximation inputs above. Profile Borel representatives are chosen ONLY in native complementary volume. | Proves positive-scale joint L1, every-bottom fiber L1, bottom-integral L1 and exact Fubini. Both iterated and genuine joint approximants converge to the bottom integral of the unchanged residual-Dirac pairing of SAME Q. Nonzero native dilation/product projection transfer AE agreement; the pointwise compact bound supplies domination. The target is not renamed as a hybrid physical source. |
| [ActualComplementProductProfile](../Boltzmann/Molecule/ActualComplementProductProfile.lean): `productProfile`, its nonnegativity/compact-support/unit-mass results, `finrank_complementResidual`, `productProfile_scaled_eq` | One nonnegative compact unit-mass profile for each actual unconsumed phase coordinate and each original atom radius. No additional local continuity/Borel premise. | Constructs, rather than assumes, the global profile used above. Exact real dimension is `2*d*card(unconsumed)+atomCount`; its normalized scaling is the original product of local phase/radial scalings for all real scales, including zero/negative, and empty carriers. |
| [MaskedOverlapResidualTransport](../Boltzmann/Molecule/MaskedOverlapResidualTransport.lean): `compress_literalResidual_decode`, `map_residualCoordinates_radialFlux`, `lintegral_residualCoordinates_radialFlux` | Any Bool mask, actual incoming pair, all d/real epsilon, measurable time subevent of strict incoming times. | Reduced O residuals are precisely translations in remaining phases and incoming radius minus epsilon. Native phase volume times ONE radial-flux-weighted clock maps to native phase volume times the exact residual-radius image measure. Includes both branches consumed: no phase variable but still one clock. This is a local ordinary-volume law, not a global source assertion; radial flux is not replaced by printed epsilon-normal flux off contact. |
| [ActualComplementScheduleVolume](../Boltzmann/Molecule/ActualComplementScheduleVolume.lean): `remainingCoordinateEquiv`, `scheduleMeasurableEquiv`, original-coordinate/phase/scalar reader theorems, `measurePreserving_scheduleMeasurableEquiv` | Existing original schedule, actual selection/mask and presentations. | Exact native complementary product becomes the dependent scheduled remaining-phase/scalar blocks with coefficient one. Every original scalar occurs once; C atoms retain both phase branches. The chart reindexes coordinates and does not identify signed clocks with nonlinear residuals. Used by the subsequent causal composition. |

All explicit public declarations are registered once; private proof helpers
and instances are excluded. [Source hashes](ACTUAL_COMPLEMENT_RESIDUAL_TRANSPORT_C776_SHA256.txt)
and [complete transport record](ACTUAL_COMPLEMENT_RESIDUAL_TRANSPORT_C776_TRANSPORT.json)
freeze full proof/header/context/EOF bytes under import/status-only promotion.

## Exact residual boundary

P8.14/P8.18/P9.9 stay **partial**. C776 removes the original independent-root
volume identification and whole bottom-integrated inverse-test slice limit
from the queue. The remaining measure theorem is genuinely different:
transport native complementary OUTPUT/time volume, with the actual causal
radial Jacobian, to complementary RESIDUAL volume on its actual image.
Its decoded incoming pair depends on earlier original blocks.

The direct route is reverse-schedule one-block substitutions, retaining
arbitrary joint event sections and their dependent images. Reuse the existing
full C local change of variables; extend the O local product-event law to
arbitrary measurable phase/time subevents. Exact consumed-copy recovery
identifies the reduced image with the full residual image at zero insertion.
This pointwise inverse geometry is legitimate; restricting the full ambient
measure theorem or an ambient AE statement to that slice is not.

Only AFTER that source law is proved may the new joint limit be applied to
the original masked physical base. The finite-profile inverse test retains
radial-Jacobian inverse times printed flux ONCE. No independent boundary
marginal, separate child-limit interchange, every-fixed-fiber convergence,
general physical Q_M/indicator or complete legal-operation domination is
claimed. Already proved singular `ActualMaskedGrowingSource` disintegration
is not reopened. P9.8 scalar/clock endpoint remains proof-closed at its stated
scope. First-five/newBFK/Sections12--15/Fable ownership is unchanged.

## Verification and reviewer handoff

C775 COMPLETE/PUSHED `d3c4b7582f850330cec61008b4537cfcbf15cd20`,
tree `c87824d366e5a8def62c259b52506576b3477317`.
Production65166 actual0/build73.658s/all7strict151.947s;
unchangedfull44057 actual0/114.228s; finalizer77877 actual0,
safe MAIN fast-forward, ordinary push and exact remote readback.
Full log `acd4db8eddaa90b81364f7f9bffb7175082a071f5bf922106f1eb4107ef9b91e`.

Eight modules1759L/38public38private;19paths5081imports11012internaledges,
32564blueprint30412audit. Current scratch strict0:
1819 18.375s;1820 18.514s;1821 15.993s;1822 18.149s;
1823 18.193s;1824 17.096s;1825 17.305s;1826 16.836s.
Production46380 actual0: build92.400s/all10 actual-path strict211.129s.
ROOT receipt review PASS:30412 unique standard-axiom entries, eight clean
source logs and clean umbrella. Proof/registry tree
ec53b4f946ef4bce0cd1b4a2cbf31ef37b567548 is frozen. One unchanged full gate
next; C776 commit and push are not yet claimed. ROOT read every source and
the complete relevant paper context. Scratch failures retain their logs;
explicit native measure instances and typed maps repair elaboration without
changing mathematical premises or the default compiler budget. Successful
sibling source checks are reused, not repeated as failed-batch successes.

The [node queue](NODE_CLOSURE_QUEUE.md) remains the reviewer entry point.
Review feedback should name the node, actual declaration, paper premise or
downstream-call mismatch, and requested correction. Only supported local
labels change; MAIN's concurrent reviewer blueprint/status edits are preserved.
