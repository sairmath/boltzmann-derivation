module

public import Boltzmann.HardSphere.Section5AssembledReplayIdentification
public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion
public import Boltzmann.Molecule.Definition73AssembledRegularCollisionTimes
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.Definition73PhysicalLabeledReductionIntegral

/-!
# Actual reduction support of the selected causal replay flow

The regular associated state constructs a full reduction of the assembled
trajectory. Closed-history transport moves that reduction to Alexander's
selected replay trajectory, retaining every event time and physical line
label. The original strict time domain excludes an assembled terminal
collision; fixed-query contact exclusion supplies the selected endpoint
condition almost everywhere. No outgoing germ is inferred from a prefix.

The physical-initial support comparison concerns actual C-only reductions,
the original time set, ordinary configuration volume and the inverse-clock
initial chart. It does not identify the legacy semantic oracle, change the
printed input weight, or assert all of Proposition 3.25.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal ENNReal

noncomputable section

private theorem continuousAt_of_noCollision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {time : ℝ≥0}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (noCollision : ¬ CollisionAt epsilon gamma time) (particle : Fin N) :
    ContinuousAt (fun query => gamma query particle) time := by
  apply admissible.continuousAt_particle_of_not_particleCollisionAt
  rintro ⟨other, normal, collision⟩
  exact noCollision ⟨particle, other, normal, collision⟩

/-- The actual selected replay trajectory admits a full reduction with
the original labeling and absolute atom times. Only its good initial state
and terminal noncollision remain pointwise conditions. -/
theorem section5Assembled_exists_alexanderReplayReduction
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (onlyC : data.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      hWF.lineEndWellFormed labels d
      ((definition73BottomClockOriginMeasurableEquiv origin).symm
        (definition73BottomEndPhaseRestriction state.1))
    let replay := (alexanderModifiedDynamicsRegularRealization hd hepsilon
      (section5CausalReplayGoverning labels)).trajectory initial
    initial ∉ alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon →
      ¬ CollisionAt epsilon replay (associatedTransportTime data tau.1) →
      ∃ reduction : AssociatedTopologicalReduction data epsilon replay tau.1,
        reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes = state.2 := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hWF.lineEndWellFormed labels d
    ((definition73BottomClockOriginMeasurableEquiv origin).symm
      (definition73BottomEndPhaseRestriction state.1))
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  let replay := realization.trajectory initial
  let gamma := hWF.linePathWellFormed.definition73AssembledTrajectory
    labels shifted.1 shifted.2
  let horizon := associatedTransportTime data tau.1
  change initial ∉ alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon →
    ¬ CollisionAt epsilon replay horizon → _
  intro good noTarget
  have history : TrajectoryPrefixEquivalent horizon gamma replay :=
    (hWF.section5Assembled_prefixEquivalent_alexanderReplay hd hlowest labels
      presentations tau hepsilon state onlyC hregular hD hinjective good).symm
  have sourceRegular : RegularTrajectoryOn epsilon gamma horizon :=
    hWF.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm
      labels presentations hepsilon state hregular hD.2 hinjective origin horizon
  have noSource : ¬ CollisionAt epsilon gamma horizon := by
    intro collision
    have member : horizon ∈ collisionTimes epsilon gamma := collision
    rw [hWF.linePathWellFormed.collisionTimes_definition73AssembledTrajectory_clockOrigin_symm
      labels presentations hepsilon state hregular hD.2 hinjective origin] at member
    obtain ⟨atom, equal⟩ := member
    have before := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data
      tau state hD atom.1).2.2
    change state.2 atom.1 - origin < (horizon : ℝ) at before
    exact (ne_of_lt before) equal
  have targetAdmissible : AdmissibleTrajectory epsilon replay := by
    change AdmissibleTrajectory epsilon (realization.trajectory initial)
    rw [ModifiedDynamicsRegularRealization.trajectory,
      realization.extendTrajectory_eq_certificate _ good]
    exact (realization.certificate initial good).admissible
  have targetMotion : FreeFlightTrajectory epsilon replay := by
    change FreeFlightTrajectory epsilon (realization.trajectory initial)
    rw [ModifiedDynamicsRegularRealization.trajectory,
      realization.extendTrajectory_eq_certificate _ good]
    exact (realization.certificate initial good).freeFlightTrajectory
  have noOverlap : IsEmpty data.incidence.OverlapAtom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (onlyC atom.1).symm.trans atom.2
    cases impossible
  let source := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective
  let target := source.transportClosedHistoryOfNoOverlapAtoms history
    (continuousAt_of_noCollision sourceRegular.admissible noSource)
    (continuousAt_of_noCollision targetAdmissible noTarget) noSource noTarget noOverlap
    (admissibleTrajectoryOn_of_admissibleTrajectory targetAdmissible targetMotion
      (associatedReductionTimeWindow data tau.1))
  refine ⟨target, ?_, ?_⟩
  · have sameLabels : target.lineParticleEquiv = source.lineParticleEquiv := by
      apply Equiv.ext
      intro line
      exact source.transportClosedHistoryOfNoOverlapAtoms_particle history _ _
        noSource noTarget noOverlap _
        (data.incidence.maximalOvSegmentOf (hWF.lineEndWellFormed.bottomEndOf line).1)
    exact sameLabels.trans
      (hWF.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv hd hlowest
        labels presentations tau hepsilon state hregular hD hinjective)
  · have sameTimes : target.absoluteClockAtomTimes = source.absoluteClockAtomTimes := rfl
    exact sameTimes.trans
      (hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes hd hlowest
        labels presentations tau hepsilon state hregular hD hinjective)

private theorem ae_alexanderReplay_noTerminalCollision
    {data : MoleculeData} {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (query : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ¬ CollisionAt epsilon
        ((alexanderModifiedDynamicsRegularRealization hd hepsilon
          (section5CausalReplayGoverning labels)).trajectory initial) query := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  let aeRealization : ModifiedDynamicsAERealization epsilon
      (section5CausalReplayGoverning labels) :=
    ⟨realization.exceptional, realization.exceptional_null, realization.certificate⟩
  have finite : ∀ initial (outside : initial ∉ aeRealization.exceptional),
      (collisionTimesUpTo epsilon
        (aeRealization.certificate initial outside).trajectory query).Finite := by
    intro initial outside
    exact ((realization.certificate initial outside
      ).regularTrajectoryOn_of_notMem_exceptional outside query).collisionTimesFinite
  filter_upwards
    [aeRealization.ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
      (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) hd) hepsilon query finite,
     measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
      with initial excludes good
  apply excludes (realization.trajectory initial)
  rw [ModifiedDynamicsRegularRealization.trajectory,
    realization.extendTrajectory_eq_certificate _ good]
  exact (aeRealization.flowMapWithFallback_apply_of_not_mem
    (fun _ state => state) query initial good).symm

/-- One physical-initial conull set identifies actual labeled reduction
existence with reductions of the selected replay trajectory, before ALL
original time sets. No trajectory, regularity or endpoint condition is
supplied by the caller. The actual time tuple and labels are unchanged. -/
theorem section5_ae_initial_labeledReduction_iff_alexanderReplay
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (onlyC : data.IsCMolecule)
    (schedule : data.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ timeSet : Set (Definition73RealAtomTimes data.incidence),
        initial ∈ definition73PhysicalLabeledReductionTimeSet
          data epsilon tau labels timeSet ↔
        ∃ reduction : AssociatedTopologicalReduction data epsilon
            ((alexanderModifiedDynamicsRegularRealization hd hepsilon
              (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
          reduction.lineParticleEquiv = labels ∧
            reduction.absoluteClockAtomTimes ∈ timeSet := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hWF.lineEndWellFormed labels d
  let clock := definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := data.incidence) origin
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      hWF.linePathWellFormed presentations (lt_of_lt_of_le (by decide : 0 < 2) hd)
      hepsilon tau,
     measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null,
     ae_alexanderReplay_noTerminalCollision hd hepsilon labels
      (associatedTransportTime data tau.1)] with initial generic good noTerminal
  intro timeSet
  constructor
  · rintro ⟨gamma, reduction, initialEq, actualLabels, member⟩
    obtain ⟨regular, domain, injective⟩ := generic gamma reduction initialEq
    let state := (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes)
    have bottom := reduction.absoluteBottom_eq_clocked_inverse_normalizedInitial labels
    rw [actualLabels] at bottom
    have relabeled :
        (fun particle => gamma 0 ((labels.symm.trans labels) particle)) = initial := by
      funext particle
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact congrFun initialEq particle
    rw [relabeled] at bottom
    have initialReader : chart (clock.symm
        (definition73BottomEndPhaseRestriction state.1)) = initial := by
      change definition73BottomEndPhaseRestriction state.1 =
        clock (chart.symm initial) at bottom
      rw [bottom, MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply]
    have stateGood : chart (clock.symm
        (definition73BottomEndPhaseRestriction state.1)) ∉
        alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon := by
      rw [initialReader]
      exact good
    have stateNoTerminal : ¬ CollisionAt epsilon
        (realization.trajectory (chart (clock.symm
          (definition73BottomEndPhaseRestriction state.1))))
        (associatedTransportTime data tau.1) := by
      rw [initialReader]
      exact noTerminal
    have transferred := hWF.section5Assembled_exists_alexanderReplayReduction hd hlowest
      labels presentations tau hepsilon state onlyC regular domain injective
      stateGood stateNoTerminal
    change ∃ target : AssociatedTopologicalReduction data epsilon
        (realization.trajectory (chart (clock.symm
          (definition73BottomEndPhaseRestriction state.1)))) tau.1,
      target.lineParticleEquiv = labels ∧ target.absoluteClockAtomTimes = state.2 at transferred
    rw [initialReader] at transferred
    obtain ⟨target, targetLabels, targetTimes⟩ := transferred
    exact ⟨target, targetLabels, targetTimes.symm ▸ member⟩
  · rintro ⟨reduction, actualLabels, member⟩
    exact ⟨realization.trajectory initial, reduction, realization.trajectory_zero initial,
      actualLabels, member⟩

/-- The actual time-restricted joint measure maps to ordinary physical
initial volume restricted to the selected replay's OWN labeled reduction
event. The event is proved to agree almost everywhere with actual reduction
existence; no support equality is supplied as an input. -/
theorem section5ScheduledRegularJointMeasure_map_initial_eq_alexanderReplaySupport
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (onlyC : data.IsCMolecule)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ((schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet)).map
          (fun state => definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            hWF.lineEndWellFormed labels d
            ((definition73BottomClockOriginMeasurableEquiv origin).symm
              (definition73BottomEndPhaseRestriction state.1))) =
      (volume : Measure (Configuration d data.incidence.lineCount)).restrict
        {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
            ((alexanderModifiedDynamicsRegularRealization hd hepsilon
              (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
          reduction.lineParticleEquiv = labels ∧
            reduction.absoluteClockAtomTimes ∈ timeSet} := by
  dsimp only
  rw [hWF.definition73ScheduledRegularJointMeasure_restrict_map_initial_eq_labeledReductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas]
  apply Measure.restrict_congr_set
  filter_upwards [hWF.section5_ae_initial_labeledReduction_iff_alexanderReplay
    hd hlowest labels presentations tau hepsilon onlyC schedule] with initial agrees
  exact propext (agrees timeSet)

/-- Every measurable nonnegative initial weight has the actual joint
integral over the selected replay's own reduction support. Ordinary volume,
the complete time event and the existing inverse-clock input are retained;
infinite values are allowed. -/
theorem section5ScheduledRegularJointMeasure_initialWeight_alexanderReplaySupport
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (onlyC : data.IsCMolecule)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    (weight : Configuration d data.incidence.lineCount → ℝ≥0∞)
    (hweight : Measurable weight) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ∫⁻ state in Prod.snd ⁻¹' timeSet,
        weight (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          hWF.lineEndWellFormed labels d
          ((definition73BottomClockOriginMeasurableEquiv origin).symm
            (definition73BottomEndPhaseRestriction state.1)))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ initial in {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
            ((alexanderModifiedDynamicsRegularRealization hd hepsilon
              (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet},
        weight initial ∂(volume : Measure (Configuration d data.incidence.lineCount)) := by
  dsimp only
  rw [hWF.setLIntegral_definition73ScheduledRegularJointMeasure_initialWeight_labeledReductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas weight hweight]
  have event : definition73PhysicalLabeledReductionTimeSet
      (d := d) data epsilon tau labels timeSet =ᵐ[volume]
        {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
            ((alexanderModifiedDynamicsRegularRealization hd hepsilon
              (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet} := by
    filter_upwards [hWF.section5_ae_initial_labeledReduction_iff_alexanderReplay
      hd hlowest labels presentations tau hepsilon onlyC schedule] with initial agrees
    exact propext (agrees timeSet)
  rw [Measure.restrict_congr_set event]

end

end Boltzmann.Molecule.MoleculeData.WellFormed
