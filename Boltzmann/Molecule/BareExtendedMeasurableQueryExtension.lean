module

public import Boltzmann.Molecule.BareExtendedFiniteHistoryWordRigidityAE
public import Boltzmann.Molecule.PhysicalOpenGapCountableWordChoice
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# Measurable query extensions for bare finite E histories and the AE flow

Locked source: arXiv:2408.07818v3, Remark 3.16, Definition 4.1 and
the complete Proposition 4.5 proof in Appendix A, printed pages 30, 35
and 186--188. A single jointly measurable function of real query time
and the full original physical input agrees with EVERY supplied finite
E-history on ONE initial full-volume set, before all certificates and
nonnegative queries with actual finite-horizon witnesses.

Coverage constructs an admitted word; the countable measurable choice
selects an admitted word, and bare-history rigidity identifies its entire
output. No uniform word-length bound, BFK extension, associated molecule
or measurable choice of physical trajectories is assumed.

The corrected Alexander AE input supplies the actual finite horizons on
its good domain. Its raw selected E-map therefore has the same jointly
measurable extension almost everywhere, uniformly in all query times,
and is AEMeasurable at every fixed time. This does NOT assert that its
arbitrary exceptional-state totalization is everywhere measurable.
No source partition, converse E-realization, semigroup, null-image or
fiber-integral identity is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere MeasureTheory
open scoped NNReal

noncomputable section

/-- ONE jointly measurable real-query map agrees with ALL supplied bare
finite E-histories after ONE initial AE quantifier, without a global
collision bound or a measurable trajectory-selection premise. -/
theorem exists_measurable_bareExtended_query_extension
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ extension : ℝ × Configuration d M.lineCount → Configuration d M.lineCount,
      Measurable extension ∧
        ∀ᵐ initial : Configuration d M.lineCount ∂volume,
          ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
            (query : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory query),
            extension ((query : ℝ), initial) = certificate.trajectory query := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  obtain ⟨choice, measurableChoice, choiceAdmitted⟩ :=
    exists_measurable_definition73PhysicalOpenGap_allWord_choice (d := d) he labels
  let extension (state : ℝ × Configuration d M.lineCount) :=
    choice ((0, state.1), state.2)
  refine ⟨extension, measurableChoice.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd), ?_⟩
  filter_upwards [ae_bareExtended_allFiniteQueries_openGapWord_length_and_output
    (M := M) hd he] with initial rigid
  intro certificate query regular
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  obtain ⟨actualWord, _length, actualGate, _output⟩ :=
    certificate.physicalQuery_collisionWord_of_regularTrajectoryOn labels query regular
  have actualSource : initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
      he labels 0 (query : ℝ) actualWord).source := by
    rw [definition73PhysicalOpenGapCollisionWordBranch_source]
    change definition73ActualCollisionWordOpenGapGate he actualWord
      0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
    rw [chart]
    exact actualGate
  obtain ⟨word, source, selected⟩ :=
    choiceAdmitted ((0, (query : ℝ)), initial) ⟨actualWord, actualSource⟩
  have gate : definition73ActualCollisionWordOpenGapGate he word
      0 (query : ℝ) (fun line => initial (labels line)) := by
    rw [definition73PhysicalOpenGapCollisionWordBranch_source] at source
    change definition73ActualCollisionWordOpenGapGate he word
      0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) at source
    rwa [chart] at source
  have output := (rigid certificate query regular labels word gate).2
  change choice ((0, (query : ℝ)), initial) = certificate.trajectory query
  rw [selected]
  change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
    (definition73ActualCollisionWordBranch he word
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
        certificate.trajectory query
  rw [chart, output, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- The corrected good-domain Alexander input, without any total
certificate, identifies its selected raw E-map with ONE jointly
measurable extension uniformly after the same initial AE quantifier. -/
theorem exists_measurable_extendedAE_query_extension
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∃ extension : ℝ × Configuration d M.lineCount → Configuration d M.lineCount,
      Measurable extension ∧
        ∀ᵐ initial : Configuration d M.lineCount ∂volume, ∀ query : ℝ≥0,
          extension ((query : ℝ), initial) =
            input.extendedAERealization.flowMap query initial := by
  obtain ⟨extension, measurableExtension, represents⟩ :=
    exists_measurable_bareExtended_query_extension (M := M) hd he
  refine ⟨extension, measurableExtension, ?_⟩
  filter_upwards [represents, measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial represented outside
  intro query
  let certificate := input.extendedCertificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside query⟩
  exact (represented certificate query regular).trans
    (input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) query initial outside).symm

/-- At each fixed original time, the selected RAW E-map is AE measurable.
This does not turn its arbitrary exceptional-state values into an
everywhere measurable physical flow. -/
theorem aemeasurable_extendedAEFlowMap
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    AEMeasurable (input.extendedAERealization.flowMap query) volume := by
  obtain ⟨extension, measurableExtension, represents⟩ :=
    input.exists_measurable_extendedAE_query_extension hd he
  have measurableQuery : Measurable
      (fun initial : Configuration d M.lineCount => extension ((query : ℝ), initial)) :=
    measurableExtension.comp (measurable_const.prodMk measurable_id)
  exact measurableQuery.aemeasurable.congr (represents.mono fun _ same => same query)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
