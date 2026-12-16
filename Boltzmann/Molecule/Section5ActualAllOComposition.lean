module

public import Boltzmann.Molecule.Section5ActualLayerComposition
public import Boltzmann.HardSphere.Section5AllOReplayReduction

/-!
# Actual mixed sources and the native C-target composition

The deletion is the genuine supplied AllO sequence. Its transported regular
state constructs the target reduction; physical particles and absolute
clocks are retained. The final identity uses the selected target C flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem target_coverage {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (coverage : source.layers.AllParticleLinesHaveNonemptyLifespan) :
    target.layers.AllParticleLinesHaveNonemptyLifespan := by
  induction deletion with
  | done => exact coverage
  | step first rest ih =>
      apply ih
      intro line
      obtain ⟨original, rfl⟩ := first.lineEquiv.surjective line
      rw [first.finishLayer_map, first.startLayer_map]
      have cast_contains {a b : LayerBounds} (same : a = b)
          (finish : FinishLayer a) (start : AtomLayer a) :
          (FinishLayer.cast same finish).Contains (AtomLayer.cast same start) ↔
            finish.Contains start := by
        cases same
        rfl
      exact (cast_contains first.bounds_eq _ _).mpr (coverage original)

private theorem self_selected_reduction
    {data : MoleculeData} {d : ℕ} (wf : data.WellFormed) (onlyC : data.IsCMolecule)
    (hd : 2 ≤ d) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (injective : Function.Injective state.2) :
    let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      wf.lineEndWellFormed labels d
      ((definition73BottomClockOriginMeasurableEquiv
        (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm
          (definition73BottomEndPhaseRestriction state.1))
    let selected := (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning labels)).trajectory initial
    initial ∉ alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon →
      ¬ CollisionAt epsilon selected (associatedTransportTime data tau.1) →
      ∃ r : AssociatedTopologicalReduction data epsilon selected tau.1,
        r.lineParticleEquiv = labels ∧ r.absoluteClockAtomTimes = state.2 := by
  have built := (AllODeletion.done data wf onlyC).section5Assembled_exists_originalReduction_alexanderReplay
    hd lowest labels presentations tau positive state regular domain injective
  have labelEq : (AllODeletion.done data wf onlyC).transportNormalizedLineLabeling labels = labels := by
    apply Equiv.ext
    intro line
    rfl
  dsimp only at built
  simp only [labelEq, definition73RealAssociatedStateTransport] at built
  exact built

/-- For every actual mixed source over one original-initial conull set,
the native layer composition of its genuine all-O C target, with literal
particle casts and outer lifespan shears, equals the original final state.
All target regularity, actual reductions, clocks and lifespan coverage are
derived from the original source and the supplied deletion. -/
theorem ae_actualReduction_equation594_allO_nativeLayerComposition
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (lowest : source.layers.bounds.ellLo = 1)
    (coverage : source.layers.AllParticleLinesHaveNonemptyLifespan)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : source.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d source.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d source.incidence.lineCount)
        (r : AssociatedTopologicalReduction source epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ layerLabels : ∀ layer : AtomLayer target.layers.bounds,
          NormalizedLineLabeling (target.layerCutMoleculeData deletion.target_wellFormed layer).incidence,
        ∀ particle : Fin source.incidence.lineCount,
          equation594NativeLayerReplayComposition deletion.target_wellFormed
            (by simpa only [← deletion.bounds_eq] using lowest)
            (deletion.transportNormalizedLineLabeling labels) layerLabels hd positive tau
            (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
              (finCongr deletion.lineCount_eq particle) =
                gamma (associatedTransportTime source tau.1) particle := by
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let horizon := associatedTransportTime target tau.1
  have targetLowest : target.layers.bounds.ellLo = 1 := by
    simpa only [← deletion.bounds_eq] using lowest
  have dimension : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  have targetGood : ∀ᵐ z : Configuration d target.incidence.lineCount ∂volume,
      z ∉ realization.exceptional ∧ ¬ CollisionAt epsilon (realization.trajectory z) horizon := by
    let aeRealization : ModifiedDynamicsAERealization epsilon
        (section5CausalReplayGoverning targetLabels) :=
      ⟨realization.exceptional, realization.exceptional_null, realization.certificate⟩
    have finite : ∀ z (outside : z ∉ aeRealization.exceptional),
        (collisionTimesUpTo epsilon (aeRealization.certificate z outside).trajectory horizon).Finite := by
      intro z outside
      exact ((realization.certificate z outside
        ).regularTrajectoryOn_of_notMem_exceptional outside horizon).collisionTimesFinite
    filter_upwards
      [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null,
       aeRealization.ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
         (M := target.incidence) dimension positive horizon finite] with z good excludes
    refine ⟨good, ?_⟩
    apply excludes (realization.trajectory z)
    rw [ModifiedDynamicsRegularRealization.trajectory,
      realization.extendTrajectory_eq_certificate _ good]
    exact (aeRealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) horizon z good).symm
  have chart : MeasurePreserving (deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin target.incidence.lineCount => PhasePoint d) (finCongr deletion.lineCount_eq)
  filter_upwards
    [chart.quasiMeasurePreserving.ae targetGood,
     chart.quasiMeasurePreserving.ae
       (ae_actualCertifiedReduction_equation594_nativeLayerComposition target dimension positive tau
         deletion.target_isCMolecule targetLowest (target_coverage deletion coverage)),
     schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
       deletion.source_wellFormed.linePathWellFormed presentations dimension positive tau]
      with initial good composition generic
  intro gamma r initialized labelsEq layerLabels particle
  obtain ⟨regular, domain, injective⟩ := generic gamma r initialized
  let state := (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  let targetState := deletion.definition73RealAssociatedStateTransport state
  let targetPresentations := deletion.target_wellFormed.definition73AtomBranchPresentationFamily
  have targetRegular : ∀ atom,
      targetState ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon :=
    deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
      presentations epsilon state regular targetPresentations
  have targetDomain : targetState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau :=
    deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau state domain
  have targetInjective : Function.Injective targetState.2 :=
    deletion.injective_definition73RealAssociatedStateTransport_times state injective
  let sourceOrigin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let targetOrigin : ℝ := ((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let targetInitial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    deletion.target_wellFormed.lineEndWellFormed targetLabels d
      ((definition73BottomClockOriginMeasurableEquiv targetOrigin).symm
        (definition73BottomEndPhaseRestriction targetState.1))
  have sourceBottom := r.absoluteBottom_eq_clocked_inverse_normalizedInitial labels
  rw [labelsEq] at sourceBottom
  have relabeled : (fun p => gamma 0 ((labels.symm.trans labels) p)) = initial := by
    funext p
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact congrFun initialized p
  rw [relabeled] at sourceBottom
  have initialSquare : targetInitial =
      deletion.definition73PhysicalConfigurationMeasurableEquiv d initial := by
    dsimp only [targetInitial, targetState]
    rw [deletion.definition73BottomPhaseRestriction_stateTransport_of_regular
      presentations epsilon state regular]
    rw [deletion.section5ReplayInitial_allOBottom labels tau]
    rw [sourceBottom, AssociatedTopologicalReduction.realClockOrigin,
      MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply]
  have constructed := self_selected_reduction deletion.target_wellFormed deletion.target_isCMolecule
    hd (by omega) targetLabels targetPresentations tau positive targetState
      targetRegular targetDomain targetInjective
  change targetInitial ∉ alexanderDynamicalExceptionalSet d target.incidence.lineCount epsilon →
    ¬ CollisionAt epsilon (realization.trajectory targetInitial) horizon →
      ∃ actual : AssociatedTopologicalReduction target epsilon (realization.trajectory targetInitial) tau.1,
        actual.lineParticleEquiv = targetLabels ∧ actual.absoluteClockAtomTimes = targetState.2 at constructed
  rw [← initialSquare] at good composition
  obtain ⟨actual, actualLabels, actualTimes⟩ := constructed good.1 good.2
  let certificate := realization.certificate targetInitial good.1
  have certificateTrajectory : realization.trajectory targetInitial = certificate.trajectory :=
    realization.extendTrajectory_eq_certificate _ good.1
  have composed := composition (section5CausalReplayGoverning targetLabels) certificate
  rw [← certificateTrajectory] at composed
  have actualDomain : actual.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain target.layers tau := actualTimes.symm ▸ targetDomain
  have final := composed actual actualDomain layerLabels
  rw [actualLabels] at final
  have targetHistory := deletion.target_wellFormed.section5Assembled_prefixEquivalent_alexanderReplay
    hd (by omega) targetLabels targetPresentations tau positive targetState deletion.target_isCMolecule
      targetRegular targetDomain targetInjective
  change targetInitial ∉ alexanderDynamicalExceptionalSet d target.incidence.lineCount epsilon → _ at targetHistory
  have selectedFinal := congrFun
    ((trajectoryPrefixEquivalent_iff.mp (targetHistory good.1)) horizon le_rfl)
    (finCongr deletion.lineCount_eq particle)
  have assemblies := deletion.definition73LocalClockAssembledTrajectory_eq
    labels presentations tau state regular domain
  have horizons := associatedTransportTime_eq_of_bounds deletion.bounds_eq tau.1
  have recovery := congrFun
    (r.eqOn_definition73AssembledTrajectory_absoluteClock_symm
      (show associatedTransportTime source tau.1 ∈ associatedReductionTimeWindow source tau.1 from
        ⟨bot_le, le_rfl⟩)) particle
  rw [labelsEq] at recovery
  have assemblyFinal := congrFun (congrFun assemblies (associatedTransportTime source tau.1)) particle
  have origins : targetOrigin = sourceOrigin := deletion.definition73LocalClockOrigin_eq _
  rw [← initialSquare, final, ← horizons]
  dsimp only [horizon] at selectedFinal
  rw [← horizons] at selectedFinal
  apply selectedFinal.trans
  dsimp only [targetOrigin, sourceOrigin] at origins
  simpa only [origins] using assemblyFinal.trans recovery.symm

end
end Boltzmann.Molecule.AllODeletion
