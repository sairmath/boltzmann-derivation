module

public import Boltzmann.Molecule.Section15ConstructedPrescribedSelection
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionMolecule
public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate
public import Boltzmann.Molecule.Definition73AssembledGeneralReductionRoundTrip
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates

/-!
# The constructed finite selector on every genuine mixed O-deletion source

Reuse the actual all-O state, clock and assembly transport. The finite
selector for the target's SAME computed prescribed-history rule equals
its complete assembly. Pulling back through the genuine particle-count
cast recovers the ORIGINAL mixed assembly, including all O events.
Its existing complete associated reduction retains the original molecule,
line labels and absolute clocks. No target regularity, target certificate,
finite-existence or selected-trajectory equality is supplied.

The supplied deletion is genuine data; existing full-source existence
constructs such deletions. This result does not equate distinct governing
properties, identify the legacy Definition-3.17 oracle, establish global
flow measurability, or resolve the printed (7.8) input sign.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The SAME target selector, on its own concretely good initial point,
recovers every original mixed physical particle and the complete original
reduction, with exact labels and absolute event clocks. -/
theorem section15ConstructedMixedSelection_assembled
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target)
    (dimension : 2 ≤ d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (injective : Function.Injective state.2) :
    let sourceOrigin := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let targetOrigin := ((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv sourceOrigin).symm state
    let targetShifted := (definition73AllEdgeClockOriginMeasurableEquiv targetOrigin).symm
      (deletion.definition73RealAssociatedStateTransport state)
    let sourceGamma := deletion.source_wellFormed.linePathWellFormed.definition73AssembledTrajectory
      labels shifted.1 shifted.2
    let targetGamma := deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
      (deletion.transportNormalizedLineLabeling labels) targetShifted.1 targetShifted.2
    let selection := alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning (deletion.transportNormalizedLineLabeling labels))
    ∃ outside : targetGamma 0 ∉ selection.exceptional,
      let replay := fun query particle =>
        (selection.certificate (targetGamma 0) outside).trajectory query
          (finCongr deletion.lineCount_eq particle)
      replay = sourceGamma ∧
      (∃ reduction : AssociatedTopologicalReduction source epsilon replay tau.1,
        reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes = state.2) ∧
      ∀ (fallback : ℝ≥0 → Configuration d target.incidence.lineCount →
          Configuration d target.incidence.lineCount) (query : ℝ≥0) (particle),
        selection.flowMapWithFallback fallback query (targetGamma 0)
          (finCongr deletion.lineCount_eq particle) = sourceGamma query particle := by
  let targetState := deletion.definition73RealAssociatedStateTransport state
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let targetPresentations := deletion.target_wellFormed.definition73AtomBranchPresentationFamily
  have targetLowest : 1 ≤ target.layers.bounds.ellLo := by
    simpa only [← deletion.bounds_eq] using lowest
  have targetRegular := deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    presentations epsilon state regular targetPresentations
  have targetDomain := deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau state domain
  have targetInjective := deletion.injective_definition73RealAssociatedStateTransport_times
    state injective
  obtain ⟨outside, selected, _targetReduction, flow⟩ :=
    deletion.target_wellFormed.section15ConstructedPrescribedSelection_assembled
      dimension targetLowest targetLabels targetPresentations tau positive targetState
      deletion.target_isCMolecule targetRegular targetDomain targetInjective
  have assemblies := deletion.definition73LocalClockAssembledTrajectory_eq
    labels presentations tau state regular domain
  have origins := deletion.definition73LocalClockOrigin_eq (tau.1 : ℝ)
  have targetAssemblies :
      (fun query particle =>
        deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
          targetLabels
          ((definition73AllEdgeClockOriginMeasurableEquiv
            (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm targetState).1
          ((definition73AllEdgeClockOriginMeasurableEquiv
            (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm targetState).2
          query (finCongr deletion.lineCount_eq particle)) =
        deletion.source_wellFormed.linePathWellFormed.definition73AssembledTrajectory labels
          ((definition73AllEdgeClockOriginMeasurableEquiv
            (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state).1
          ((definition73AllEdgeClockOriginMeasurableEquiv
            (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state).2 := by
    rw [origins]
    exact assemblies
  have actual := (congrArg
    (fun gamma : RawTrajectory d target.incidence.lineCount =>
      fun query particle => gamma query (finCongr deletion.lineCount_eq particle))
    selected).trans targetAssemblies
  dsimp only
  refine ⟨outside, actual, ?_, ?_⟩
  · rw [actual]
    exact ⟨deletion.source_wellFormed.definition73AssembledGeneralAssociatedReduction
        dimension lowest labels presentations tau positive state regular domain injective,
      deletion.source_wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
        dimension lowest labels presentations tau positive state regular domain injective,
      deletion.source_wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
        dimension lowest labels presentations tau positive state regular domain injective⟩
  · intro fallback query particle
    have value := congrFun (flow fallback query) (finCongr deletion.lineCount_eq particle)
    exact value.trans (congrFun (congrFun targetAssemblies query) particle)

end
end Boltzmann.Molecule.AllODeletion
