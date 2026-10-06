module

public import Boltzmann.Molecule.AllODeletionLocalCutTargetHistory

/-!
# Both actual C reductions constructed from the original mixed state

The native cut after whole deletion and the independently deleted original
cut each receive their genuine associated reduction. Original regularity,
the whole strict domain and injective clocks derive all target inputs.
The induced normalized particle charts and strict domains are read back
from these same constructions. Their common closed history is proved,
including empty original lines and both endpoints, not supplied.

The two reductions initially use their own exact particle counts. Turning
the constructed history into one common particle carrier and one common
trajectory remains a subsequent explicit transport step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Construct both concrete C-target reductions, their actual normalized
labels and strict time domains, together with their common original-line
closed history. No actual target reduction or history equality is assumed. -/
theorem exists_layerCut_twoTarget_actualReductions
    {source target localTarget : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target)
    (layer : AtomLayer source.layers.bounds) (lowest : 1 ≤ layer.1)
    (localDeletion : AllODeletion
      (source.layerCutMoleculeData deletion.source_wellFormed layer) localTarget)
    (labels : NormalizedLineLabeling source.incidence)
    (cutLabels : NormalizedLineLabeling
      (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence)
    (nativeLabels : NormalizedLineLabeling
      (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (dimension : 2 ≤ d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (distinct : Function.Injective state.2) :
    let nativeData := target.layerCutMoleculeData deletion.target_wellFormed
      (AtomLayer.cast deletion.bounds_eq layer)
    let nativeGamma := target.layerCutLocalAssembly deletion.target_wellFormed
      (AtomLayer.cast deletion.bounds_eq layer) tau
      (deletion.definition73RealAssociatedStateTransport state)
      (deletion.transportNormalizedLineLabeling labels) nativeLabels
    let localGamma := source.layerCutDeletedLocalAssembly deletion.source_wellFormed
      layer localDeletion tau state labels cutLabels
    ∃ (native : AssociatedTopologicalReduction nativeData epsilon nativeGamma tau.1)
      (localReduction : AssociatedTopologicalReduction localTarget epsilon localGamma tau.1),
      native.lineParticleEquiv = nativeLabels ∧
      localReduction.lineParticleEquiv = localDeletion.transportNormalizedLineLabeling cutLabels ∧
      native.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain nativeData.layers tau ∧
      localReduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain localTarget.layers tau ∧
      ∀ query ≤ tau.1, ∀ line,
        nativeGamma query (nativeLabels (deletion.layerCutOriginalLineEquiv layer line)) =
          localGamma query
            (localDeletion.transportNormalizedLineLabeling cutLabels (localDeletion.lineEquiv line)) := by
  let targetState := deletion.definition73RealAssociatedStateTransport state
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let targetPresentations := deletion.target_wellFormed.definition73AtomBranchPresentationFamily
  have targetRegular := deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    presentations epsilon state regular targetPresentations
  have targetDomain := deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau state domain
  have targetDistinct := deletion.injective_definition73RealAssociatedStateTransport_times state distinct
  have targetLowest : 1 ≤ targetLayer.1 := by
    simpa only [targetLayer, AtomLayer.val_cast] using lowest
  let targetBoundary := target.layerCutBoundaryPhases deletion.target_wellFormed targetLayer tau
    targetState targetLabels
  obtain ⟨native, nativeLabelsEq, _nativePhases, nativeTimes⟩ :=
    target.layerCutAssociatedState_assembledReduction deletion.target_wellFormed targetLayer
      dimension positive tau targetLowest nativeLabels targetState targetBoundary
      targetPresentations targetRegular targetDomain targetDistinct
  have nativeDomain : native.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain
        (target.layerCutMoleculeData deletion.target_wellFormed targetLayer).layers tau := by
    rw [nativeTimes]
    exact target.layerCutAssociatedState_timeDomain deletion.target_wellFormed targetLayer
      tau targetState targetBoundary targetDomain
  let cutBoundary := source.layerCutBoundaryPhases deletion.source_wellFormed layer tau state labels
  let cutState := source.layerCutAssociatedState deletion.source_wellFormed layer state cutBoundary
  let cutPresentations := localDeletion.source_wellFormed.definition73AtomBranchPresentationFamily
  have cutRegular := source.layerCutAssociatedState_regular deletion.source_wellFormed layer
    state cutBoundary presentations regular cutPresentations
  have cutDomain := source.layerCutAssociatedState_timeDomain deletion.source_wellFormed layer
    tau state cutBoundary domain
  have cutDistinct := source.layerCutAssociatedState_time_injective deletion.source_wellFormed layer
    state cutBoundary distinct
  let localState := localDeletion.definition73RealAssociatedStateTransport cutState
  let localLabels := localDeletion.transportNormalizedLineLabeling cutLabels
  let localPresentations := localDeletion.target_wellFormed.definition73AtomBranchPresentationFamily
  have localRegular := localDeletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    cutPresentations epsilon cutState cutRegular localPresentations
  have localDomain := localDeletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau cutState cutDomain
  have localDistinct := localDeletion.injective_definition73RealAssociatedStateTransport_times
    cutState cutDistinct
  have localLowest : 1 ≤ localTarget.layers.bounds.ellLo := by
    rw [← localDeletion.bounds_eq]
    exact lowest
  let localReduction := localDeletion.target_wellFormed.definition73AssembledGeneralAssociatedReduction
    dimension localLowest localLabels localPresentations tau positive
    localState localRegular localDomain localDistinct
  have localLabelsEq :=
    localDeletion.target_wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      dimension localLowest localLabels localPresentations tau positive
      localState localRegular localDomain localDistinct
  have localTimes :=
    localDeletion.target_wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
      dimension localLowest localLabels localPresentations tau positive
      localState localRegular localDomain localDistinct
  dsimp only
  refine ⟨native, localReduction, nativeLabelsEq, localLabelsEq, nativeDomain, ?_, ?_⟩
  · change localReduction.absoluteClockAtomTimes ∈ _
    rw [localTimes]
    exact localDomain
  · intro query bounded line
    exact deletion.layerCut_twoTargets_commonHistory layer lowest localDeletion labels cutLabels
      nativeLabels presentations tau state regular domain query bounded line

end
end Boltzmann.Molecule.AllODeletion
