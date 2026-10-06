module

public import Boltzmann.Molecule.AllODeletionLocalCutTargetHistory
public import Boltzmann.Molecule.Definition73AssembledFreeTail
public import Boltzmann.Molecule.Definition73AssembledLocalDomain

/-!
# Global physical conjugacy of both actual C-target assemblies

The original strict domains put every event before the original width.
The existing free-tail theorem therefore extends the proved common closed
history to all nonnegative times. The particle equivalence is the literal
composition through all original layer lines, including empty lines.
No target reduction, endpoint continuity, phase alignment or new dynamics
hypothesis is supplied. No original roots or initial links are changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem singleLayer_assembly_freeContinuation
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (single : data.layers.bounds.ellHi = data.layers.bounds.ellLo)
    {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (labels : NormalizedLineLabeling data.incidence) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let gamma := wellFormed.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2
    gamma = historyFreeContinuation (restrictTrajectory gamma tau.1) := by
  have horizon : associatedTransportTime data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount, single, Nat.sub_self,
      zero_add, Nat.cast_one, one_mul]
  apply wellFormed.linePathWellFormed.definition73AssembledTrajectory_eq_historyFreeContinuation_of_all_before
  intro atom
  have strict := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau state domain atom).2.2
  rw [horizon] at strict
  exact strict

/-- Every genuine native layer assembly is the free continuation of its
own closed history; the original strict whole domain derives this fact. -/
theorem MoleculeData.layerCutLocalAssembly_eq_historyFreeContinuation
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (labels : NormalizedLineLabeling data.incidence)
    (cutLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence) :
    data.layerCutLocalAssembly wellFormed layer tau state labels cutLabels =
      historyFreeContinuation (restrictTrajectory
        (data.layerCutLocalAssembly wellFormed layer tau state labels cutLabels) tau.1) := by
  exact singleLayer_assembly_freeContinuation
    (data.layerCutMoleculeData wellFormed layer)
    (data.layerCutMoleculeData_wellFormed wellFormed layer) rfl tau
    (data.layerCutAssociatedState wellFormed layer state
      (data.layerCutBoundaryPhases wellFormed layer tau state labels))
    (data.layerCutAssociatedState_timeDomain wellFormed layer tau state
      (data.layerCutBoundaryPhases wellFormed layer tau state labels) domain) cutLabels

/-- The independently deleted original cut has the same genuine free-tail
property, derived through its actual transported state and bounds. -/
theorem MoleculeData.layerCutDeletedLocalAssembly_eq_historyFreeContinuation
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {target : MoleculeData}
    (deletion : AllODeletion (data.layerCutMoleculeData wellFormed layer) target)
    {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (labels : NormalizedLineLabeling data.incidence)
    (cutLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence) :
    data.layerCutDeletedLocalAssembly wellFormed layer deletion tau state labels cutLabels =
      historyFreeContinuation (restrictTrajectory
        (data.layerCutDeletedLocalAssembly wellFormed layer deletion tau state labels cutLabels) tau.1) := by
  let cutState := data.layerCutAssociatedState wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
  have cutDomain := data.layerCutAssociatedState_timeDomain wellFormed layer tau state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels) domain
  have single : target.layers.bounds.ellHi = target.layers.bounds.ellLo := by
    rw [← deletion.bounds_eq]
    rfl
  exact singleLayer_assembly_freeContinuation target deletion.target_wellFormed single tau
    (deletion.definition73RealAssociatedStateTransport cutState)
    (deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau cutState cutDomain)
    (deletion.transportNormalizedLineLabeling cutLabels)

/-- The actual particle correspondence through the ORIGINAL cut lines. -/
def AllODeletion.layerCutTwoTargetParticleEquiv
    {source target localTarget : MoleculeData}
    (deletion : AllODeletion source target) (layer : AtomLayer source.layers.bounds)
    (localDeletion : AllODeletion
      (source.layerCutMoleculeData deletion.source_wellFormed layer) localTarget)
    (cutLabels : NormalizedLineLabeling
      (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence)
    (nativeLabels : NormalizedLineLabeling
      (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence) :
    Fin (target.layerCutMoleculeData deletion.target_wellFormed
      (AtomLayer.cast deletion.bounds_eq layer)).incidence.lineCount ≃ Fin localTarget.incidence.lineCount :=
  nativeLabels.symm.trans ((deletion.layerCutOriginalLineEquiv layer).symm.trans
    (localDeletion.lineEquiv.trans (localDeletion.transportNormalizedLineLabeling cutLabels)))

/-- The two actual C-target trajectories are globally conjugate. The
closed history is proved from the original mixed regular state, and the
future is derived from the original strict domain and actual free tails. -/
theorem AllODeletion.layerCut_twoTargets_trajectoryConjugate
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
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    TrajectoryConjugate
      (target.layerCutLocalAssembly deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer) tau
        (deletion.definition73RealAssociatedStateTransport state)
        (deletion.transportNormalizedLineLabeling labels) nativeLabels)
      (source.layerCutDeletedLocalAssembly deletion.source_wellFormed layer localDeletion
        tau state labels cutLabels)
      (deletion.layerCutTwoTargetParticleEquiv layer localDeletion cutLabels nativeLabels) := by
  let nativeGamma := target.layerCutLocalAssembly deletion.target_wellFormed
    (AtomLayer.cast deletion.bounds_eq layer) tau
    (deletion.definition73RealAssociatedStateTransport state)
    (deletion.transportNormalizedLineLabeling labels) nativeLabels
  let localGamma := source.layerCutDeletedLocalAssembly deletion.source_wellFormed layer localDeletion
    tau state labels cutLabels
  let particles := deletion.layerCutTwoTargetParticleEquiv layer localDeletion cutLabels nativeLabels
  have nativeFree : nativeGamma = historyFreeContinuation (restrictTrajectory nativeGamma tau.1) :=
    target.layerCutLocalAssembly_eq_historyFreeContinuation deletion.target_wellFormed
      (AtomLayer.cast deletion.bounds_eq layer) tau
      (deletion.definition73RealAssociatedStateTransport state)
      (deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau state domain)
      (deletion.transportNormalizedLineLabeling labels) nativeLabels
  have localFree : localGamma = historyFreeContinuation (restrictTrajectory localGamma tau.1) :=
    source.layerCutDeletedLocalAssembly_eq_historyFreeContinuation deletion.source_wellFormed layer
      localDeletion tau state domain labels cutLabels
  have closed (query : ℝ≥0) (bounded : query ≤ tau.1) (particle) :
      nativeGamma query particle = localGamma query (particles particle) := by
    obtain ⟨line, rfl⟩ := ((deletion.layerCutOriginalLineEquiv layer).trans nativeLabels).surjective particle
    simpa only [particles, AllODeletion.layerCutTwoTargetParticleEquiv, Equiv.trans_apply,
      Equiv.symm_apply_apply] using
      deletion.layerCut_twoTargets_commonHistory layer lowest localDeletion labels cutLabels nativeLabels
        presentations tau state regular domain query bounded line
  intro query particle
  by_cases bounded : query ≤ tau.1
  · exact closed query bounded particle
  · have nativeTail := congrFun (congrFun nativeFree query) particle
    have localTail := congrFun (congrFun localFree query) (particles particle)
    simp only [historyFreeContinuation, dite_eq_right bounded, restrictTrajectory] at nativeTail localTail
    exact nativeTail.trans
      ((congrArg (Kinetic.freeTransport ((query : ℝ) - (tau.1 : ℝ)))
        (closed tau.1 le_rfl particle)).trans localTail.symm)

end
end Boltzmann.Molecule
