module

public import Boltzmann.Molecule.AllODeletionLayerCutDecoration
public import Boltzmann.Molecule.LayerCutAssociatedHistory
public import Boltzmann.Molecule.Definition73AllODeletionAssembledTrajectory

/-!
# Actual native-layer history before and after complete O deletion

The two assemblies below are constructed from the original mixed state,
its actual O-deleted state, and their genuine boundary phases. The existing
closed cut-history readers and the actual whole AllO assembly equality
prove their equality on every original occurring line. No trajectory
alignment, C-only source, fullness, particle omission or target state is
assumed. Both closed endpoints and original empty lines are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The already constructed native cut state and its original boundary
phases, assembled in the local clock of its actual physical layer. -/
def MoleculeData.layerCutLocalAssembly
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (labels : NormalizedLineLabeling data.incidence)
    (cutLabels : NormalizedLineLabeling
      (data.layerCutMoleculeData wellFormed layer).incidence) :
    RawTrajectory d (data.layerCutMoleculeData wellFormed layer).incidence.lineCount :=
  let cutState := data.layerCutAssociatedState wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((layer.1 : ℝ) - 1) * (tau.1 : ℝ))).symm cutState
  (data.layerCutMoleculeData_wellFormed wellFormed layer).linePathWellFormed.definition73AssembledTrajectory
    cutLabels shifted.1 shifted.2

/-- The real whole-deletion target's native layer history equals the real
original mixed layer history on the SAME original particles. Both sides
are constructed from original state; no equality of histories is a premise. -/
theorem AllODeletion.layerCutLocalAssembly_eq_on_originalLines
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (layer : AtomLayer source.layers.bounds) (lowest : 1 ≤ layer.1)
    (cutLabels : NormalizedLineLabeling
      (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence)
    (nativeLabels : NormalizedLineLabeling
      (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence)
    (query : ℝ≥0) (bounded : query ≤ tau.1)
    (line : (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Line) :
    target.layerCutLocalAssembly deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer) tau
        (deletion.definition73RealAssociatedStateTransport state)
        (deletion.transportNormalizedLineLabeling labels) nativeLabels
        query (nativeLabels (deletion.layerCutOriginalLineEquiv layer line)) =
      source.layerCutLocalAssembly deletion.source_wellFormed layer tau state labels cutLabels
        query (cutLabels line) := by
  let targetState := deletion.definition73RealAssociatedStateTransport state
  let targetLabels := deletion.transportNormalizedLineLabeling labels
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let originalLine := ((source.layerCutLineEquivIdentity layer).symm line).1
  let mappedLine := deletion.layerCutOriginalLineEquiv layer line
  let sourceStart : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let targetStart : ℝ≥0 := ((targetLayer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have targetLowest : 1 ≤ targetLayer.1 := by
    simpa only [targetLayer, AtomLayer.val_cast] using lowest
  have targetDomain := deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau state domain
  have sourceHistory := source.layerCutAssociatedState_localHistory deletion.source_wellFormed
    layer tau state labels lowest domain cutLabels query bounded line
  have targetHistory := target.layerCutAssociatedState_localHistory deletion.target_wellFormed
    targetLayer tau targetState targetLabels targetLowest targetDomain nativeLabels query bounded mappedLine
  have timeName : query + targetStart = query + sourceStart :=
    congrArg (fun index : ℕ => query + ((index - 1 : ℕ) : ℝ≥0) * tau.1)
      (AtomLayer.val_cast deletion.bounds_eq layer)
  have particleName : targetLabels
      (((target.layerCutLineEquivIdentity targetLayer).symm mappedLine).1) =
        finCongr deletion.lineCount_eq (labels originalLine) :=
    (congrArg targetLabels (deletion.layerCutOriginalLineEquiv_source layer line)).trans
      (deletion.transportNormalizedLineLabeling_apply labels originalLine)
  let targetWhole := deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
    targetLabels targetState.1 targetState.2
  have originalHistory := congrFun (congrFun
    (deletion.definition73AssembledTrajectory_eq labels presentations epsilon state regular domain.2)
      (query + sourceStart)) (labels originalLine)
  exact targetHistory.trans
    ((congrArg₂ targetWhole timeName particleName).trans
      (originalHistory.trans sourceHistory.symm))

end
end Boltzmann.Molecule
