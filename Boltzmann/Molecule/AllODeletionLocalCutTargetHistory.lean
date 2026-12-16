module

public import Boltzmann.Molecule.AllODeletionLayerCutAssemblyHistory
public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate

/-!
# Common actual closed history of the two C targets of a mixed layer

The original mixed layer state is first constructed, then transported
through its independently supplied complete deletion. Its actual local
assembly agrees with the original mixed layer on every original particle.
Combining this with whole-deletion native-layer history gives the SAME
closed history for the two concrete C targets. No common-history or
target-regularity premise is added; the original regular state and strict
domain supply both. The original width and all empty lines are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Actual assembly after deleting O atoms in the ORIGINAL mixed native
cut. Both state transport and local clock are the genuine existing maps. -/
def MoleculeData.layerCutDeletedLocalAssembly
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {target : MoleculeData}
    (deletion : AllODeletion (data.layerCutMoleculeData wellFormed layer) target)
    {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (labels : NormalizedLineLabeling data.incidence)
    (cutLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence) :
    RawTrajectory d target.incidence.lineCount :=
  let cutState := data.layerCutAssociatedState wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
  let targetState := deletion.definition73RealAssociatedStateTransport cutState
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm targetState
  deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
    (deletion.transportNormalizedLineLabeling cutLabels) shifted.1 shifted.2

/-- The independently deleted mixed layer follows its actual original
layer assembly at EVERY time through the inherited physical particle map.
Regularity and strict order of the cut state are derived from the whole. -/
theorem MoleculeData.layerCutDeletedLocalAssembly_eq_on_originalLines
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {target : MoleculeData}
    (deletion : AllODeletion (data.layerCutMoleculeData wellFormed layer) target)
    {d : ℕ} (tau : PositiveLayerWidth) {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (labels : NormalizedLineLabeling data.incidence)
    (cutLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (query : ℝ≥0)
    (line : (data.layerCutMoleculeData wellFormed layer).incidence.Line) :
    data.layerCutDeletedLocalAssembly wellFormed layer deletion tau state labels cutLabels query
        (deletion.transportNormalizedLineLabeling cutLabels (deletion.lineEquiv line)) =
      data.layerCutLocalAssembly wellFormed layer tau state labels cutLabels query (cutLabels line) := by
  let cutState := data.layerCutAssociatedState wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
  let cutPresentations :=
    (data.layerCutMoleculeData_wellFormed wellFormed layer).definition73AtomBranchPresentationFamily
  have cutRegular := data.layerCutAssociatedState_regular wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
    presentations regular cutPresentations
  have cutDomain := data.layerCutAssociatedState_timeDomain wellFormed layer tau state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels) domain
  have trajectories := deletion.definition73LocalClockAssembledTrajectory_eq
    cutLabels cutPresentations tau cutState cutRegular cutDomain
  have named := deletion.transportNormalizedLineLabeling_apply cutLabels line
  have point := congrFun (congrFun trajectories query) (cutLabels line)
  unfold MoleculeData.layerCutDeletedLocalAssembly
  rw [deletion.definition73LocalClockOrigin_eq (tau.1 : ℝ)]
  exact (congrArg (fun particle =>
    deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
      (deletion.transportNormalizedLineLabeling cutLabels)
      ((definition73AllEdgeClockOriginMeasurableEquiv
        (((layer.1 : ℝ) - 1) * (tau.1 : ℝ))).symm
          (deletion.definition73RealAssociatedStateTransport cutState)).1
      ((definition73AllEdgeClockOriginMeasurableEquiv
        (((layer.1 : ℝ) - 1) * (tau.1 : ℝ))).symm
          (deletion.definition73RealAssociatedStateTransport cutState)).2
      query particle) named).trans point

/-- The two concrete C targets have one common CLOSED history on the
original layer particles. This discharges the history equality needed by
the physical cut/deletion comparison, without assuming an alignment. -/
theorem AllODeletion.layerCut_twoTargets_commonHistory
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
    (tau : PositiveLayerWidth) {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (query : ℝ≥0) (bounded : query ≤ tau.1)
    (line : (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence.Line) :
    target.layerCutLocalAssembly deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer) tau
        (deletion.definition73RealAssociatedStateTransport state)
        (deletion.transportNormalizedLineLabeling labels) nativeLabels query
        (nativeLabels (deletion.layerCutOriginalLineEquiv layer line)) =
      source.layerCutDeletedLocalAssembly deletion.source_wellFormed layer localDeletion
        tau state labels cutLabels query
        (localDeletion.transportNormalizedLineLabeling cutLabels (localDeletion.lineEquiv line)) :=
  (deletion.layerCutLocalAssembly_eq_on_originalLines labels presentations tau state regular domain
    layer lowest cutLabels nativeLabels query bounded line).trans
      (source.layerCutDeletedLocalAssembly_eq_on_originalLines deletion.source_wellFormed layer
        localDeletion tau state labels cutLabels presentations regular domain query line).symm

end
end Boltzmann.Molecule
