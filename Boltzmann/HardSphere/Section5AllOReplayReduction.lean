module

public import Boltzmann.HardSphere.Section5AssembledReplayIdentification
public import Boltzmann.Molecule.AssociatedReductionClosedHistoryTransport
public import Boltzmann.Molecule.Definition73AssembledRegularCollisionTimes
public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate
public import Boltzmann.Molecule.Definition73AllODeletionLiteralBottomWeight
public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.Definition73PhysicalLabeledReductionIntegral

/-!
# The original mixed reduction on the actual all-O selected replay

A genuine all-O deletion supplies its C-target and transports the original
regular state. The target's actual selected replay agrees with that target
assembly. The proved assembly identity pulls this closed history back to
the ORIGINAL particle carrier. General closed-history transport then keeps
the ORIGINAL mixed molecule, including every selected overlap, original
atom time and line label. No source O-atom is discarded from the reduction.

The target initial-state and terminal noncollision conditions are removed
on one ordinary original-bottom conull set before all compatible regular
states. The exact initial-chart square then gives one physical-initial
conull set before all original time events for actual mixed reduction
support. No fixed-end integral, geometric Footnote-6 oracle identity or
full Proposition 3.25 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal

noncomputable section

private theorem continuousAt_of_noCollision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {time : ℝ≥0}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (noCollision : ¬ CollisionAt epsilon gamma time) (particle : Fin N) :
    ContinuousAt (fun query => gamma query particle) time := by
  apply admissible.continuousAt_particle_of_not_particleCollisionAt
  rintro ⟨other, normal, collision⟩
  exact noCollision ⟨particle, other, normal, collision⟩

/-- The selected C-target replay, pulled back to the original physical
particles, admits the complete ORIGINAL mixed reduction with every original
absolute atom time and normalized label. The deletion is genuine data;
all target regularity and history agreement are derived from the source. -/
theorem section5Assembled_exists_originalReduction_alexanderReplay
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (hinjective : Function.Injective state.2) :
    let targetState := deletion.definition73RealAssociatedStateTransport state
    let targetLabels := deletion.transportNormalizedLineLabeling labels
    let origin : ℝ := ((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      deletion.target_wellFormed.lineEndWellFormed targetLabels d
      ((definition73BottomClockOriginMeasurableEquiv origin).symm
        (definition73BottomEndPhaseRestriction targetState.1))
    let selected := (alexanderModifiedDynamicsRegularRealization hd hepsilon
      (section5CausalReplayGoverning targetLabels)).trajectory initial
    initial ∉ alexanderDynamicalExceptionalSet d target.incidence.lineCount epsilon →
      ¬ CollisionAt epsilon selected (associatedTransportTime target tau.1) →
      ∃ reduction : AssociatedTopologicalReduction source epsilon
          (fun time particle => selected time (finCongr deletion.lineCount_eq particle)) tau.1,
        reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes = state.2 := by
  let targetState := deletion.definition73RealAssociatedStateTransport state
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let targetOrigin : ℝ := ((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let sourceOrigin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    deletion.target_wellFormed.lineEndWellFormed targetLabels d
    ((definition73BottomClockOriginMeasurableEquiv targetOrigin).symm
      (definition73BottomEndPhaseRestriction targetState.1))
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let selected := realization.trajectory initial
  let replay : RawTrajectory d source.incidence.lineCount :=
    fun time particle => selected time (finCongr deletion.lineCount_eq particle)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv sourceOrigin).symm state
  let gamma := deletion.source_wellFormed.linePathWellFormed.definition73AssembledTrajectory
    labels shifted.1 shifted.2
  let horizon := associatedTransportTime source tau.1
  change initial ∉ alexanderDynamicalExceptionalSet d target.incidence.lineCount epsilon →
    ¬ CollisionAt epsilon selected (associatedTransportTime target tau.1) → _
  intro good noSelected
  have targetLowest : 1 ≤ target.layers.bounds.ellLo := by
    simpa only [← deletion.bounds_eq] using hlowest
  let targetPresentations := deletion.target_wellFormed.definition73AtomBranchPresentationFamily
  have targetRegular : ∀ atom,
      targetState ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon :=
    deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
      presentations epsilon state hregular targetPresentations
  have targetDomain : targetState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau :=
    deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau state hD
  have targetInjective : Function.Injective targetState.2 :=
    deletion.injective_definition73RealAssociatedStateTransport_times state hinjective
  have horizons : horizon = associatedTransportTime target tau.1 :=
    associatedTransportTime_eq_of_bounds deletion.bounds_eq tau.1
  have targetHistory := deletion.target_wellFormed.section5Assembled_prefixEquivalent_alexanderReplay
    hd targetLowest targetLabels targetPresentations tau hepsilon targetState
    deletion.target_isCMolecule targetRegular targetDomain targetInjective good
  have assemblies := deletion.definition73LocalClockAssembledTrajectory_eq
    labels presentations tau state hregular hD
  have history : TrajectoryPrefixEquivalent horizon gamma replay := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time before
    funext particle
    have targetEqual := (trajectoryPrefixEquivalent_iff.mp targetHistory) time
      (by rwa [← horizons])
    have assembly := congrFun (congrFun assemblies time) particle
    have origins : targetOrigin = sourceOrigin := deletion.definition73LocalClockOrigin_eq _
    dsimp only [replay, selected]
    rw [targetEqual]
    dsimp only [targetOrigin, sourceOrigin] at origins
    simpa only [origins] using assembly.symm
  have sourceRegular : RegularTrajectoryOn epsilon gamma horizon :=
    deletion.source_wellFormed.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm
      labels presentations hepsilon state hregular hD.2 hinjective sourceOrigin horizon
  have noSource : ¬ CollisionAt epsilon gamma horizon := by
    intro collision
    have member : horizon ∈ collisionTimes epsilon gamma := collision
    rw [deletion.source_wellFormed.linePathWellFormed.collisionTimes_definition73AssembledTrajectory_clockOrigin_symm
      labels presentations hepsilon state hregular hD.2 hinjective sourceOrigin] at member
    obtain ⟨atom, equal⟩ := member
    have before := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows
      source tau state hD atom.1).2.2
    exact (ne_of_lt before) equal
  have selectedAdmissible : AdmissibleTrajectory epsilon selected := by
    change AdmissibleTrajectory epsilon (realization.trajectory initial)
    rw [ModifiedDynamicsRegularRealization.trajectory,
      realization.extendTrajectory_eq_certificate _ good]
    exact (realization.certificate initial good).admissible
  have selectedMotion : FreeFlightTrajectory epsilon selected := by
    change FreeFlightTrajectory epsilon (realization.trajectory initial)
    rw [ModifiedDynamicsRegularRealization.trajectory,
      realization.extendTrajectory_eq_certificate _ good]
    exact (realization.certificate initial good).freeFlightTrajectory
  have conjugation : TrajectoryConjugate replay selected (finCongr deletion.lineCount_eq) :=
    fun _ _ => rfl
  have replayAdmissible : AdmissibleTrajectory epsilon replay :=
    conjugation.symm.admissibleTrajectory_map selectedAdmissible
  have noReplay : ¬ CollisionAt epsilon replay horizon := by
    intro collision
    exact noSelected (horizons ▸ (conjugation.collisionAt_iff epsilon horizon).mp collision)
  let assembled := deletion.source_wellFormed.definition73AssembledGeneralAssociatedReduction
    hd hlowest labels presentations tau hepsilon state hregular hD hinjective
  have overlapsStrict : ∀ atom : source.incidence.OverlapAtom,
      (assembled.events.overlapEmbedding atom).time < horizon := by
    intro atom
    apply NNReal.coe_lt_coe.mp
    rw [← assembled.events.overlap_time]
    rw [deletion.source_wellFormed.definition73AssembledGeneralAssociatedReduction_eventTime
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective atom.1]
    exact (definition73AllEdgeClockOrigin_symm_time_mem_localWindows
      source tau state hD atom.1).2.2
  let reduction := assembled.transportClosedHistoryOfStrictOverlaps history
    (continuousAt_of_noCollision sourceRegular.admissible noSource)
    (continuousAt_of_noCollision replayAdmissible noReplay) noSource noReplay overlapsStrict
    (conjugation.symm.admissibleTrajectoryOn_map
      (admissibleTrajectoryOn_of_admissibleTrajectory selectedAdmissible selectedMotion
        (associatedReductionTimeWindow source tau.1)))
  refine ⟨reduction, ?_, ?_⟩
  · have same : reduction.lineParticleEquiv = assembled.lineParticleEquiv := by
      apply Equiv.ext
      intro line
      exact assembled.transportClosedHistoryOfStrictOverlaps_particle history _ _
        noSource noReplay overlapsStrict _
        (source.incidence.maximalOvSegmentOf
          (deletion.source_wellFormed.lineEndWellFormed.bottomEndOf line).1)
    exact same.trans
      (deletion.source_wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
        hd hlowest labels presentations tau hepsilon state hregular hD hinjective)
  · have same : reduction.absoluteClockAtomTimes = assembled.absoluteClockAtomTimes := rfl
    exact same.trans
      (deletion.source_wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
        hd hlowest labels presentations tau hepsilon state hregular hD hinjective)

/-- The original inverse-clock initial chart commutes with genuine all-O
deletion and the literal physical particle cast, at every bottom tuple. -/
theorem section5ReplayInitial_allOBottom
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (tau : PositiveLayerWidth)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        deletion.target_wellFormed.lineEndWellFormed
        (deletion.transportNormalizedLineLabeling labels) d
        ((definition73BottomClockOriginMeasurableEquiv
          (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm
          (deletion.definition73BottomPhaseMeasurableEquiv d bottom)) =
      deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          deletion.source_wellFormed.lineEndWellFormed labels d
          ((definition73BottomClockOriginMeasurableEquiv
            (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm bottom)) := by
  have clocks :
      (definition73BottomClockOriginMeasurableEquiv
        (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm
          (deletion.definition73BottomPhaseMeasurableEquiv d bottom) =
        deletion.definition73BottomPhaseMeasurableEquiv d
          ((definition73BottomClockOriginMeasurableEquiv
            (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm bottom) := by
    funext edge
    obtain ⟨original, rfl⟩ := deletion.bottomEndEquiv.surjective edge
    change Kinetic.freeTransport (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
        ((deletion.definition73BottomPhaseMeasurableEquiv d bottom)
          (deletion.bottomEndEquiv original)) =
      (deletion.definition73BottomPhaseMeasurableEquiv d
        (fun original => Kinetic.freeTransport
          (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) (bottom original)))
            (deletion.bottomEndEquiv original)
    simp only [definition73BottomPhaseMeasurableEquiv,
      MeasurableEquiv.piCongrLeft_apply_apply]
    rw [deletion.definition73LocalClockOrigin_eq]
  rw [clocks]
  exact deletion.definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv labels _

/-- One ordinary original-bottom conull set supports every compatible
regular mixed state. Both good-initial and fixed-terminal conditions are
derived through the genuine deletion/clock/normalized measure-preserving
charts, before any state or original overlap selection is queried. -/
theorem section5Assembled_ae_bottom_exists_originalReduction_alexanderReplay
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let targetLabels := deletion.transportNormalizedLineLabeling labels
    let origin : ℝ := ((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d source.incidence ∂volume,
      ∀ state : Definition73AllEdgeRealAssociatedVariables d source.incidence,
        definition73BottomEndPhaseRestriction state.1 = bottom →
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau →
        Function.Injective state.2 →
        let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          deletion.target_wellFormed.lineEndWellFormed targetLabels d
          ((definition73BottomClockOriginMeasurableEquiv origin).symm
            (deletion.definition73BottomPhaseMeasurableEquiv d bottom))
        let selected := (alexanderModifiedDynamicsRegularRealization hd hepsilon
          (section5CausalReplayGoverning targetLabels)).trajectory initial
        ∃ reduction : AssociatedTopologicalReduction source epsilon
            (fun time particle => selected time (finCongr deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes = state.2 := by
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let origin : ℝ := ((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let initial := fun bottom : Definition73BottomEndPhaseConfiguration d source.incidence =>
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      deletion.target_wellFormed.lineEndWellFormed targetLabels d
      ((definition73BottomClockOriginMeasurableEquiv origin).symm
        (deletion.definition73BottomPhaseMeasurableEquiv d bottom))
  let aeRealization : ModifiedDynamicsAERealization epsilon
      (section5CausalReplayGoverning targetLabels) :=
    ⟨realization.exceptional, realization.exceptional_null, realization.certificate⟩
  let horizon := associatedTransportTime target tau.1
  have finite : ∀ z (outside : z ∉ aeRealization.exceptional),
      (collisionTimesUpTo epsilon
        (aeRealization.certificate z outside).trajectory horizon).Finite := by
    intro z outside
    exact ((realization.certificate z outside
      ).regularTrajectoryOn_of_notMem_exceptional outside horizon).collisionTimesFinite
  have targetGood : ∀ᵐ z : Configuration d target.incidence.lineCount ∂volume,
      z ∉ realization.exceptional ∧
        ¬ CollisionAt epsilon (realization.trajectory z) horizon := by
    filter_upwards
      [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null,
       aeRealization.ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
        (M := target.incidence) (lt_of_lt_of_le (by decide : 0 < 2) hd) hepsilon horizon finite]
        with z good excludes
    refine ⟨good, ?_⟩
    apply excludes (realization.trajectory z)
    rw [ModifiedDynamicsRegularRealization.trajectory,
      realization.extendTrajectory_eq_certificate _ good]
    exact (aeRealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) horizon z good).symm
  have clock : MeasurePreserving
      (definition73BottomClockOriginMeasurableEquiv
        (d := d) (M := target.incidence) origin).symm volume volume := by
    change MeasurePreserving
      (fun bottom : Definition73BottomEndPhaseConfiguration d target.incidence =>
        fun edge => Kinetic.freeTransport origin (bottom edge)) volume volume
    exact volume_preserving_pi fun _ => Kinetic.measurePreserving_freeTransport origin
  have chart : MeasurePreserving initial volume volume :=
    ((measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      deletion.target_wellFormed.lineEndWellFormed targetLabels).comp clock).comp
      (deletion.measurePreserving_definition73BottomPhaseMeasurableEquiv d)
  filter_upwards [chart.quasiMeasurePreserving.ae targetGood] with bottom good
  intro state sameBottom regular domain injective
  have boundary := deletion.definition73BottomPhaseRestriction_stateTransport_of_regular
    presentations epsilon state regular
  rw [sameBottom] at boundary
  have constructed := deletion.section5Assembled_exists_originalReduction_alexanderReplay
    hd hlowest labels presentations tau hepsilon state regular domain injective
  dsimp only at constructed
  rw [boundary] at constructed
  exact constructed good.1 good.2

/-- On one physical-initial conull set, before every time set, arbitrary
actual mixed reductions exist exactly when the all-O selected replay admits
the ORIGINAL mixed reduction with the original labels and time event. -/
theorem section5_ae_initial_labeledReduction_iff_allOReplay
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (schedule : source.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d source.incidence.lineCount ∂volume,
      ∀ timeSet : Set (Definition73RealAtomTimes source.incidence),
        initial ∈ definition73PhysicalLabeledReductionTimeSet
          source epsilon tau labels timeSet ↔
        ∃ reduction : AssociatedTopologicalReduction source epsilon
            (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning
                  (deletion.transportNormalizedLineLabeling labels))).trajectory
                  (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                  time (finCongr deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = labels ∧
            reduction.absoluteClockAtomTimes ∈ timeSet := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon)
      (deletion.transportNormalizedLineLabeling labels))
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    deletion.source_wellFormed.lineEndWellFormed labels d
  let clock := definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := source.incidence)
    (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
  let toBottom := fun initial : Configuration d source.incidence.lineCount =>
    clock (chart.symm initial)
  have preserves : MeasurePreserving toBottom volume volume :=
    measurePreserving_definition73PhysicalInitialBottom
      deletion.source_wellFormed.lineEndWellFormed labels _
  filter_upwards
    [preserves.quasiMeasurePreserving.ae
      (deletion.section5Assembled_ae_bottom_exists_originalReduction_alexanderReplay
        hd hlowest labels presentations tau hepsilon),
     schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      deletion.source_wellFormed.linePathWellFormed presentations
      (lt_of_lt_of_le (by decide : 0 < 2) hd) hepsilon tau]
      with initial construct generic
  intro timeSet
  constructor
  · rintro ⟨gamma, reduction, initialEq, actualLabels, member⟩
    obtain ⟨regular, domain, injective⟩ := generic gamma reduction initialEq
    have bottom := reduction.absoluteBottom_eq_clocked_inverse_normalizedInitial labels
    rw [actualLabels] at bottom
    have relabeled :
        (fun particle => gamma 0 ((labels.symm.trans labels) particle)) = initial := by
      funext particle
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact congrFun initialEq particle
    rw [relabeled] at bottom
    have built := construct (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes)
      bottom regular domain injective
    have targetInitial := deletion.section5ReplayInitial_allOBottom labels tau (toBottom initial)
    change _ = deletion.definition73PhysicalConfigurationMeasurableEquiv d
      (chart (clock.symm (clock (chart.symm initial)))) at targetInitial
    rw [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply] at targetInitial
    dsimp only at built
    rw [targetInitial] at built
    obtain ⟨actual, actualLabels, actualTimes⟩ := built
    exact ⟨actual, actualLabels, actualTimes.symm ▸ member⟩
  · rintro ⟨reduction, actualLabels, member⟩
    refine ⟨_, reduction, ?_, actualLabels, member⟩
    funext particle
    change realization.trajectory
      (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      0 (finCongr deletion.lineCount_eq particle) = initial particle
    rw [realization.trajectory_zero]
    exact deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle

end

end Boltzmann.Molecule.AllODeletion
