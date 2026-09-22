# C777: actual causal complementary radial volume transport

Locked authority: arXiv:2408.07818v3, Definition7.3 / Proposition7.5,
printed pp.64--67, and Proposition8.14 / Remark8.15, pp.72--74.
The proof reproduces reverse-order local changes of variables on the SAME
original shared-edge history. It does not restrict the full ambient-volume
Jacobian theorem to a singular zero slice.

## Actual endpoint and original assumptions

`Boltzmann.Molecule.ActualComplementResidualTransport.map_reducedResidual_radialJacobian_event`
in [ActualComplementResidualTransport](../Boltzmann/Molecule/ActualComplementResidualTransport.lean)
proves, writing `D` for the actual causal decoder, `Phi` for the literal
complementary residual and `J` for the original radial Jacobian product:

```lean
Measure.map Phi ((volume.restrict event).withDensity (fun z => J (D z))) =
  volume.restrict (Phi '' event)
```

The caller supplies only the original schedule, line-path well-formedness,
actual branch presentations and selection, original bottom tuple, any
dimension and real epsilon, and a measurable event contained in the exact
decoded original strict stratum. No source identity, local transport law,
injectivity, causal dependence, image regularity or Jacobian identity is
supplied. Empty schedules, masks with both branches consumed, signed clocks
and all original fixed/empty ends remain. This is a radial-weighted native
volume theorem, not yet the printed-flux hybrid-source or physical Q theorem.

## Proof declarations, paper correspondence and calls

All namespaces below have prefix `Boltzmann.Molecule`. Full public headers,
section contexts, private helpers and proof bytes are frozen in the
[transport record](ACTUAL_CAUSAL_COMPLEMENT_VOLUME_C777_TRANSPORT.json), with
[production hashes](ACTUAL_CAUSAL_COMPLEMENT_VOLUME_C777_SHA256.txt).

| Actual declarations / modules | Original correspondence and proved work | Downstream call / residual premises |
|---|---|---|
| `ActualComplementHistoryCoordinates.historyMeasurableEquiv`, `decodedOutputs`, `decodedOutputs_compress`, `decodedOutputs_remaining`, `decodedOutputs_time` | Exact measurable packing into the existing compressed prefix, followed by the original decoder. Every bottom, unconsumed phase and clock is read back at its original label. | `ActualComplementResidualImage`, `ActualComplementCausalReadback`; no new dynamics/source premise. |
| `ActualComplementResidualImage.fullResidual_eq_insertReduced`, `image_strictStratum`, `fullInverse_insert_reduced`, `inverse_on_image` | Own decoded history satisfies the consumed original-bond equations. The reduced strict image is exactly the zero-insertion preimage of the full strict image, with the same full inverse. | `ActualComplementResidualEmbedding`; later inverse-test cancellation. Pointwise geometry is not used as a measure identity. |
| `ActualComplementResidualEmbedding.measurableEmbedding_reducedResidual`, `measurableSet_reducedResidual_image`, and the joint-bottom versions | Actual inverse recovery proves strict injectivity. Finite native standard-Borel carriers give exact measurable images of arbitrary coupled events, including joint bottom events. | Actual scheduled step theorem and future joint source transport. No supplied image-measurability assumption. |
| `MaskedOverlapResidualEvents.map_residualCoordinates_radialFlux_event` | Original O residual is remaining-phase translation plus radius-minus-epsilon. Tonelli gives arbitrary JOINT phase/time event images, including zero remaining phase coordinates. | `ActualMaskedLocalResidualTransport`; no independent product-event replacement. |
| `OriginalLocalLiteralResidualTransport.map_literalResidual_radialFlux_volume`; `EmptyMaskLocalResidualTransport.map_literalResidualCoordinates_radialFlux_event` | Reuse the already proved full C/O local Jacobian, followed by literal scalar translation and the native empty-mask phase-pair chart, all scalar one. | Actual C row below. No new determinant or contact restriction is assumed. |
| `ActualMaskedLocalResidualTransport.map_localResidualCoordinates_radialFlux_event` | At an actual scheduled C atom the consumed mask is proved empty; at O use the actual arbitrary-mask event theorem. The original incoming pair, event and one radial factor are retained. | `ActualScheduledStepTransport` derives and discharges each local strict-event premise. |
| `ActualComplementCausalReadback.scheduledIncoming_eq_of_agree_before`, `decodedOutputs_eq_of_agree_through`; `ActualScheduledResidualRows.scheduledReducedResidual_apply`, `scheduledReducedResidual_eq_of_agree_through`, `scheduledRadialWeight_eq_of_agree_through`, `radialJacobianProduct_eq_prod_scheduledRadialWeight`, `mem_strictStratum_iff_incomingTimes` | Actual earlier complementary blocks determine the current incoming pair. Literal row/clock readback gives lower-triangular residuals and weights. The original radial product is reindexed once. | Actual step and full induction. A compressed update may change many later FULL outputs; no false one-output independence is used. |
| `JointEventResidualTransport.map_joint_restrict_withDensity_of_section`; `PiCoordinateEventTransport.map_pi_coordinate_restrict_withDensity_of_sections` | Tonelli on exact parameter-dependent event sections; native finite-Pi chart separates the chosen original index while retaining every other index. | Actual step supplies all section laws and joint-image measurability. These generic implications alone are not counted as paper-node closure. |
| `FiniteTailResidualAlgebra.tailResidual_eq_step_comp`, `tailResidual_injOn`, `measurableSet_tailResidual_image`; `WeightedResidualEventComposition.map_withDensity_mul_pullback`, `map_comp_restrict_density`; `FiniteTailResidualTransport.measurable_images_and_map_full_weight` | Reverse-order tail substitution preserves the earlier input blocks. Exact image recursion and descending induction transport the product of already processed weights; no division, nonzero-weight or finite-measure assumption. | Full actual endpoint discharges causality, injectivity and every step law. Empty coordinate families are included. |
| `ActualScheduledStepTransport.map_scheduledStep_tailResidual_image` | Derives each current-image section's strict clock condition from the original event witness and actual prefix readback. Applies the actual C/O map with exactly one radial factor. | Full endpoint above; no caller local-law, causality, image or diagonal premise survives. |
| `ActualComplementResidualTransport.map_reducedResidual_radialJacobian_event` | Applies the finite induction to those actual rows and laws, then returns through the proved scalar-one native schedule chart. | Next: printed-flux/inverse-density cancellation and SAME-Q joint source/limit application. No additional abstract map-law record is introduced. |

## Remaining parent boundary and reviewer handoff

P8.14/P8.18/P9.9 remain **partial**. The causal complementary radial volume
producer is now proved, as is the exact zero-insertion image. Do not reopen
those as missing or infer full parent closure from them. Off contact the
radial Jacobian is not the printed epsilon-normal flux: the existing inverse
test must retain `J inverse * printedFlux` once. Its unrestricted signed/L1
transport, joint ALL-bottom source application, original hybrid-reader
correspondence, and full mixed-fixed operator/complete legal-operation use
remain downstream. No ambient-AE trace, arbitrary Delta theory or extra
physical trajectory for each cut molecule is introduced. P9.8's proved
original scalar/clock endpoint and external proof ownership are unchanged.

The [node queue](NODE_CLOSURE_QUEUE.md) is the execution ledger. Reviewer
feedback should identify node, exact declaration, original premise or
downstream-call discrepancy, and requested correction. ROOT updates only
supported labels in the next coherent batch; MAIN's reviewer status edits
are preserved. Parent and local child nodes are not additive work counts.

## Verification

C776 COMPLETE/PUSHED `84e630bf57d8ef641c522259d26736dbed662945`, tree
`551c8355f446dbf398538e4f6459b4f075264ef6`. Production46380 actual0;
unchangedfull45534 actual0/117.945s; finalizer89595 actual0 with safe MAIN
fast-forward, ordinary sairmath push and exact remote readback. Full log
`d09a3f1e0467846292b5df023c9797f44d06448110ebe99ad17350ef15710f06`.

C777: sixteen modules3065L/84public34private,27intendedpaths;
5097imports11045internaledges32648blueprint30496audit.
All sixteen current scratch hashes strict0; final actual step and global
source checks80493 actual0/17.685s and17.046s. ROOT fully read all sources,
complete relevant paper context and explicit producer/consumer chain.
Import/status-only promotion preserves all proof/header/context/EOF bytes.
Failed elaboration logs are retained; default compiler budgets unchanged;
successful sibling checks are reused. Production11212 actual0:
build142.470s and all18 actual-path strict262.996s. ROOT receipt PASS:
30496 unique standard-axiom entries,16 clean source logs and clean umbrella.
Proof/registry tree `2e2a9647e60928cce2b742efeba5c893179b0882` is frozen.
This section records pre-final staged evidence. The final unchanged full
gate's actual exit/time/log and committed tree are recorded in the checkpoint
commit; push completion requires exact remote readback. No final full/push
success is inferred merely from the production receipt.
