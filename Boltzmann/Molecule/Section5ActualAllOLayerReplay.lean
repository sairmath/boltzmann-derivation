module

public import Boltzmann.Molecule.Section5ActualAllOComposition

/-!
# Actual native AllO layers on the original mixed trajectory

The complete target reduction, its regular state, clocks and history are
constructed from the original mixed reduction over one original initial
conull set. The native target layers are then read on that same original
trajectory through the genuine particle-count cast.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion.Section5ActualLayer
open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal
noncomputable section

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

/-- On one original initial conull set, every named mixed reduction agrees
with the constructed AllO replay throughout its closed transport window.
The source may start at any positive layer; the original clock origin is
retained by the actual bottom-state transport. -/
theorem ae_actualReduction_allO_selected_history
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : source.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d source.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d source.incidence.lineCount)
        (r : AssociatedTopologicalReduction source epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        let targetInitial := deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
        let selected := (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling labels))).trajectory targetInitial
        targetInitial ∉ alexanderDynamicalExceptionalSet d target.incidence.lineCount epsilon ∧
        ∃ actual : AssociatedTopologicalReduction target epsilon selected tau.1,
          actual.lineParticleEquiv = deletion.transportNormalizedLineLabeling labels ∧
          actual.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
          ∀ query ≤ associatedTransportTime source tau.1, ∀ particle,
            selected query (finCongr deletion.lineCount_eq particle) = gamma query particle := by
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let horizon := associatedTransportTime target tau.1
  have targetLowest : 1 ≤ target.layers.bounds.ellLo := by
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
     schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
       deletion.source_wellFormed.linePathWellFormed presentations dimension positive tau]
      with initial good generic
  intro gamma r initialized labelsEq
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
  rw [← initialSquare] at good
  obtain ⟨actual, actualLabels, actualTimes⟩ := constructed good.1 good.2
  have actualDomain : actual.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain target.layers tau := actualTimes.symm ▸ targetDomain
  have targetHistory := deletion.target_wellFormed.section5Assembled_prefixEquivalent_alexanderReplay
    hd (by omega) targetLabels targetPresentations tau positive targetState deletion.target_isCMolecule
      targetRegular targetDomain targetInjective
  change targetInitial ∉ alexanderDynamicalExceptionalSet d target.incidence.lineCount epsilon → _ at targetHistory
  dsimp only
  rw [← initialSquare]
  refine ⟨good.1, actual, actualLabels, actualDomain, ?_⟩
  intro query bounded particle
  have horizons := associatedTransportTime_eq_of_bounds deletion.bounds_eq tau.1
  have selectedQuery := congrFun
    ((trajectoryPrefixEquivalent_iff.mp (targetHistory good.1)) query
      (bounded.trans horizons.le)) (finCongr deletion.lineCount_eq particle)
  have assemblies := deletion.definition73LocalClockAssembledTrajectory_eq labels presentations tau state regular domain
  have recovery := congrFun (r.eqOn_definition73AssembledTrajectory_absoluteClock_symm
    (show query ∈ associatedReductionTimeWindow source tau.1 from ⟨bot_le, bounded⟩)) particle
  rw [labelsEq] at recovery
  have assemblyQuery := congrFun (congrFun assemblies query) particle
  have origins : targetOrigin = sourceOrigin := deletion.definition73LocalClockOrigin_eq _
  apply selectedQuery.trans
  dsimp only [targetOrigin, sourceOrigin] at origins
  simpa only [origins] using assemblyQuery.trans recovery.symm

/-- Every native layer of a genuine AllO target reproduces the same
original mixed trajectory on its closed local time interval. One original
initial-volume conull set precedes all original reductions, all layers,
all normalized local charts and all closed local queries. The original
physical labels are transported only by the genuine deletion particle cast. -/
theorem ae_actualReduction_allO_nativeLayer_selectedReplay
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (lowest : source.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : source.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d source.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d source.incidence.lineCount)
        (r : AssociatedTopologicalReduction source epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ (layer : AtomLayer target.layers.bounds)
          (localLabels : NormalizedLineLabeling
            (target.layerCutMoleculeData deletion.target_wellFormed layer).incidence),
          let start : ℝ≥0 := ((layer.1 - target.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
          let embedding := MoleculeData.Section5LayerCutGoverning.particleEmbedding
            target deletion.target_wellFormed layer localLabels (deletion.transportNormalizedLineLabeling labels)
          ∀ time ≤ tau.1, ∀ particle,
            (alexanderModifiedDynamicsRegularRealization hd positive
              (section5CausalReplayGoverning localLabels)).trajectory
              (fun p => gamma start ((finCongr deletion.lineCount_eq).symm (embedding p))) time particle =
                gamma (time + start) ((finCongr deletion.lineCount_eq).symm (embedding particle)) := by
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  have chart : MeasurePreserving (deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin target.incidence.lineCount => PhasePoint d) (finCongr deletion.lineCount_eq)
  have dimension : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  filter_upwards
    [ae_actualReduction_allO_selected_history deletion hd positive tau (by omega) labels presentations schedule,
     chart.quasiMeasurePreserving.ae
       (ae_actualCertifiedReduction_all_nativeLayer_selectedReplay target dimension positive tau deletion.target_isCMolecule)]
    with initial lifted native
  intro gamma r initialized labelsEq layer localLabels
  obtain ⟨good, actual, actualLabels, actualDomain, history⟩ := lifted gamma r initialized labelsEq
  let targetInitial := deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let certificate := realization.certificate targetInitial good
  have certificateTrajectory : realization.trajectory targetInitial = certificate.trajectory :=
    realization.extendTrajectory_eq_certificate _ good
  have localReplay := native (section5CausalReplayGoverning targetLabels) certificate
  rw [← certificateTrajectory] at localReplay
  have localActual := localReplay actual actualDomain layer localLabels
  rw [actualLabels] at localActual
  let start : ℝ≥0 := ((layer.1 - target.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
  let embedding := MoleculeData.Section5LayerCutGoverning.particleEmbedding
    target deletion.target_wellFormed layer localLabels targetLabels
  have finishBound : tau.1 + start ≤ associatedTransportTime target tau.1 := by
    have indices : 1 + (layer.1 - target.layers.bounds.ellLo) ≤
        target.layers.bounds.ellHi - target.layers.bounds.ellLo + 1 := by
      have lower := AtomLayer.lower_le layer
      have upper := AtomLayer.le_upper layer
      omega
    have bound := mul_le_mul_of_nonneg_right
      (show ((1 + (layer.1 - target.layers.bounds.ellLo) : ℕ) : ℝ≥0) ≤
        ((target.layers.bounds.ellHi - target.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) by exact_mod_cast indices)
      (show 0 ≤ tau.1 from zero_le)
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, start,
      associatedTransportTime, associatedLayerCount] using bound
  have startBound : start ≤ associatedTransportTime target tau.1 :=
    (le_add_of_nonneg_left zero_le).trans finishBound
  have history' (query : ℝ≥0) (bound : query ≤ associatedTransportTime target tau.1)
      (particle : Fin target.incidence.lineCount) :
      realization.trajectory targetInitial query particle =
        gamma query ((finCongr deletion.lineCount_eq).symm particle) := by
    have originalBound : query ≤ associatedTransportTime source tau.1 := by
      rw [associatedTransportTime_eq_of_bounds deletion.bounds_eq tau.1]
      exact bound
    have result := history query originalBound ((finCongr deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using result
  have inputName : (fun p => realization.trajectory targetInitial start (embedding p)) =
      (fun p => gamma start ((finCongr deletion.lineCount_eq).symm (embedding p))) := by
    funext p
    exact history' start startBound (embedding p)
  change ∀ time ≤ tau.1, ∀ particle,
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning localLabels)).trajectory
      (fun p => gamma start ((finCongr deletion.lineCount_eq).symm (embedding p))) time particle =
        gamma (time + start) ((finCongr deletion.lineCount_eq).symm (embedding particle))
  intro time before particle
  have result := localActual time before particle
  change (alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning localLabels)).trajectory
    (fun p => realization.trajectory targetInitial start (embedding p)) time particle =
      realization.trajectory targetInitial (time + start) (embedding particle) at result
  rw [inputName] at result
  have timeBound : time + start ≤ tau.1 + start := by gcongr
  exact result.trans (history' (time + start) (timeBound.trans finishBound) (embedding particle))

end
end Boltzmann.Molecule.AllODeletion.Section5ActualLayer
