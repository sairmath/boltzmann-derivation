# C833: actual native/free readback and SAME incoming witnesses

Status: production and receipt QA passed; unchanged final gate and push pending.

Production6295 REAPED actual0: build397.022s /
all8 actual-path strict131.352s,
6 touched sources (4 existing replacements, 2 new) plus umbrella and complete36621-declaration audit, threads2/sourcejobs2.
ROOT and independent production receipt QA PASS. Exact production tree
505134bb71c8855a6eecbe9f2e2c16cfa2f9a170; strict-results SHA256
f00126b31ef36f7a5e095bfb70dd8c719880fea116f744bd289afa75243950d7.
Unchanged stable-index final verification and C833 commit/push remain pending.


## C833: actual native/free readback and SAME incoming witnesses

The actual kept normal-three, same-side-two and mixed-two native
kernels now recover the full free raw coordinate almost everywhere,
and retain arbitrary measurable joint original/free observations.
A selected normal-three angular restoration recovers that SAME own
free coordinate almost everywhere, uniformly in old edge and angle.
Original-source, angular-product, selected-spine and literal-input
laws now expose the SAME chosen incoming edge and orientation before
dimension, epsilon and the whole test. The local incoming flux is
derived on the current restored pair, with the genuine sign and
radius; it is not a final-state B_N trace theorem.
[Actual producers and residuals](ACTUAL_NATIVE_TRACE_READBACK_C833.md).
Exact scratch strict checks passed; production and final gates pending.
C832 is verified and actually pushed at 09fa88b75dbb5894badabc59cd9bb560a9f15aa1; it is not repeated.
Existing public statements remain unchanged as projection corollaries.
Kept native factors, full clocks and complete original Q are retained.
General C/fixed-subtree coverage, full finite B_N weighted trace
transport, full (9.66)/(9.67)-(9.74), P8.18, P6.2 and Theorem1 remain open.

## Exact actual producers and public inventory

- `Boltzmann/Molecule/ActualNativeKeptFreeReadback.lean`: actual strict0/15.375s at `tmp/c817-boundary-phase-native-kept-free-readback-r4/results.json`; 9 public, 1 private.
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.freeReader`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.measurable_freeReader`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.freeReader_recover_of_full`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.ae_normalStepKernel_freeReader`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.lintegral_normalStep_joint_readback`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.ae_sameSideStepKernel_freeReader`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.lintegral_sameSideStep_joint_readback`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.ae_mixedStepKernel_freeReader`
  - `Boltzmann.Molecule.ActualNativeKeptFreeReadback.lintegral_mixedStep_joint_readback`
- `Boltzmann/Molecule/ActualNormalThreeAngularSource.lean`: actual strict0/12.874s at `tmp/c817-boundary-phase-angular-source-incoming-r1/results.json`; 2 public, 3 private.
  - `Boltzmann.Molecule.ActualNormalThreeAngularSource.exists_lintegral_original_eq_angular_with_incoming`
  - `Boltzmann.Molecule.ActualNormalThreeAngularSource.exists_lintegral_original_eq_angular`
- `Boltzmann/Molecule/ActualNormalThreeAngularChart.lean`: actual strict0/15.263s at `tmp/c817-boundary-phase-angular-chart-incoming-r1/results.json`; 9 public, 3 private.
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.AngularVariables`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.angularMeasure`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.sFinite_angularMeasure`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.restore`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.flux`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.measurable_restore`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.measurable_flux`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.exists_lintegral_original_eq_angular_product_with_incoming`
  - `Boltzmann.Molecule.ActualNormalThreeAngularChart.exists_lintegral_original_eq_angular_product`
- `Boltzmann/Molecule/ActualSelectedFreeSpineAngular.lean`: actual strict0/20.607s at `tmp/c817-boundary-phase-selected-spine-incoming-r1/results.json`; 18 public, 6 private.
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.Mask`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.selectedCount`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.Choices`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.Orientations`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.IncomingWitness`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.Angles`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.measurableSpaceAngles`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.selectedAngleMeasure`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.sFinite_selectedAngleMeasure`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.selectedPairing`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.angularPairing`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.selectedPairing_const_mul`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.measurable_selectedPairing_parameter`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.incomingWitness_normalSelect_flux`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.exists_lintegral_original_eq_selected_angular_with_incoming`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.exists_lintegral_original_eq_selected_angular`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.exists_lintegral_nativeMeasure_eq_selected_angular_with_incoming`
  - `Boltzmann.Molecule.ActualSelectedFreeSpineAngular.exists_lintegral_nativeMeasure_eq_selected_angular`
- `Boltzmann/Molecule/ActualSelectedAngularFreeReadback.lean`: actual strict0/14.581s at `tmp/c817-boundary-phase-selected-angular-free-readback-r1/results.json`; 2 public, 0 private.
  - `Boltzmann.Molecule.ActualSelectedAngularFreeReadback.ae_freeReader_restore`
  - `Boltzmann.Molecule.ActualSelectedAngularFreeReadback.exists_lintegral_original_eq_angular_joint`
- `Boltzmann/Molecule/ActualLiteralSelectedFreeSpineAngular.lean`: actual strict0/14.368s at `tmp/c817-boundary-phase-literal-selected-incoming-r1/results.json`; 2 public, 0 private.
  - `Boltzmann.Molecule.ActualLiteralSelectedFreeSpineAngular.exists_literal_indicator_eq_selected_native_angular_with_incoming`
  - `Boltzmann.Molecule.ActualLiteralSelectedFreeSpineAngular.exists_literal_indicator_eq_selected_native_angular`

## Original hypotheses and actual consumers

C2307 proves a full-coordinate right inverse and OWN-kernel almost-everywhere free readback for the actual normal-three, same-side-two and mixed-two kept kernels. Its joint-source observers keep arbitrary measurable two-variable tests and the exact dependent kernel, with no mass-one, copied-fixed, or full-flow assertion. C2311 proves the analogous OWN-free-source angular restoration readback simultaneously for every old edge and angle, then consumes it with the SAME witness in the original/free joint-observation source identity.

C2308 and C2309 expose the genuine selected original incoming pair and its restored angular pair through the same edge/orientation witness already used by the actual source law. C2310 carries these witnesses along the existing actual O FreeSpine and proves the printed local flux on the current restored pair. All choices precede dimension, epsilon and the arbitrary complete Q; retained operators and their factors remain in order. C2313 applies the stronger law to the original literal equation-(7.8) input, labels, density, initial links, whole measurable event and real-time zero extension. No additional source, anchor, alignment, L1 or finite-mass premise is supplied.

This is local native/free coordinate recovery and SAME incoming geometry/source/literal-input transport, not complete finite B_N weighted final-state trace transport. In particular the current restored-pair flux readback is not asserted for the final B_N state. Arbitrary C/fixed-subtree coverage and full (9.66), P8.18 and Theorem1 remain separate. No pointwise native/angular fiber equality is inferred from integrated source identities, and no kept factor or potentially infinite integral is canceled.

Six touched sources (two new modules and four exact reviewed replacements), plus umbrella and complete public-only audit require actual-path strict0. All 23 existing public declarations retain their signatures and stay registered once; only 19 NEW public names are appended. All 13 current private declarations are excluded. The reviewed replacement guard preserves every other old definition and proof and permits only the five projection-wrapper proofs and the strengthened private selected canonical witness. Unchanged stable-index scripts/verify.sh and independent review precede commit/push. Failed historical receipts remain; checker/runtime/default proof budgets are unchanged.
