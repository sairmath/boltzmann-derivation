module

public import Boltzmann.Molecule.Definition317CandidateSourceLocalIncidence

/-!
# The full physical line map agrees with the actual incidence realization

The exact original source-particle equivalence agrees with the constructed
whole-ambient incident-line reader. Its selected-set cast preserves that
reader, and the original relative witness identifies the same physical line.
Rebasing to the actual original temporal molecule then preserves the full
local line naming as well. No desired line alignment is an extra premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem realization_mpr_lineSource {ambient target : MoleculeData}
    {first second : AtomSubmolecule ambient} (equal : second = first)
    (realization : AtomSubmoleculeRealization ambient target first)
    (line : AtomIncidentTargetLine target) :
    ((congrArg (AtomSubmoleculeRealization ambient target) equal).mpr realization).lineSource line =
      realization.lineSource line := by
  cases equal
  rfl

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
  {completed : AtomSubmolecule ambient}
  (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
  (layer : AtomLayer candidate.data.layers.bounds)
  (originalLayer : AtomLayer ambient.layers.bounds)

/-- The complete source-particle equivalence reads the same original
line as the actual composed whole-ambient atom-incidence realization. -/
theorem candidateLayerSourceAmbientRealization_lineSource
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)
    (line : AtomIncidentTargetLine (relative.candidateLayerSourceRestriction layer originalLayer)) :
    (relative.candidateLayerSourceAmbientRealization layer originalLayer aligned).lineSource line =
      (relative.candidateLayerSourceLineEquiv layer originalLayer aligned line.1).1 := by
  let full := candidate.data.allLineLayerCompletion
  let fullWF := candidate.data.allLineLayerCompletion_wellFormed candidate.reduction.moleculeWellFormed
  let cut := full.layerCutMoleculeData fullWF layer
  let cutWF := full.layerCutMoleculeData_wellFormed fullWF layer
  let keep := relative.candidateLayerOriginalParticles layer originalLayer
  let components := cut.atomFreeSpectatorRestrictionComponents cutWF keep
  let localCut := full.layerCutAtomSubmoleculeRealization fullWF layer
  have allAtoms : cut.atomsInMoleculeComponents components = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    exact cut.mem_atomFreeSpectatorRestrictionAtoms cutWF keep
      (relative.candidateLayer_allIncident_originalParticles layer originalLayer aligned) atom
  have selected : localCut.cutAtoms (cut.atomsInMoleculeComponents components) =
      candidate.data.layers.atomsAt layer := by
    rw [allAtoms]
    apply Finset.Subset.antisymm
    · exact localCut.cutAtoms_subset Finset.univ
    · intro atom member
      exact (localCut.mem_cutAtoms_iff Finset.univ ⟨atom, member⟩).mpr (Finset.mem_univ _)
  have selectedEquality : completed ∩ ambient.layers.atomsAt originalLayer =
      relative.allLineLayerCompletion.submoleculeRealization.cutAtoms
        (localCut.cutAtoms (cut.atomsInMoleculeComponents components)) := by
    rw [selected]
    exact (relative.allLineLayerCompletion.cutAtoms_at_layer_eq_inter layer originalLayer aligned).symm
  unfold candidateLayerSourceAmbientRealization
  simp only [id_eq]
  conv_lhs =>
    arg 1
    change (congrArg (AtomSubmoleculeRealization ambient _) selectedEquality).mpr _
  rw [realization_mpr_lineSource selectedEquality]
  simp only [AtomSubmoleculeRealization.compose,
    AtomSubmoleculeRealization.sourceIncidentLine,
    ComponentRestrictionRealization.toAtomSubmoleculeRealization,
    MoleculeData.layerCutAtomSubmoleculeRealization]
  exact (relative.atomIncidentLine_map _).symm


private theorem rebase_lineSource_decode
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (physicalLayer : AtomLayer data.layers.bounds)
    (selected : AtomSubmolecule (data.layerCutMoleculeData wellFormed physicalLayer))
    {target : MoleculeData}
    (realization : AtomSubmoleculeRealization data target
      ((data.layerCutAtomSubmoleculeRealization wellFormed physicalLayer).cutAtoms selected))
    (line : AtomIncidentTargetLine target) :
    ((data.layerCutLineEquivIdentity physicalLayer).symm
      ((data.rebaseSubmoleculeRealizationToLayerCut wellFormed physicalLayer selected realization).lineSource
        line)).1 = realization.lineSource line := by
  simp only [MoleculeData.rebaseSubmoleculeRealizationToLayerCut, Equiv.symm_apply_apply]
  rfl

/-- The actual original temporal-layer realization uses exactly the
full source-particle line equivalence, including its original local naming. -/
theorem candidateLayerSourceLocalRealization_lineSource
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)
    (line : AtomIncidentTargetLine (relative.candidateLayerSourceRestriction layer originalLayer)) :
    (relative.candidateLayerSourceLocalRealization originalLayer layer aligned).lineSource line =
      ambient.layerCutLineEquivIdentity originalLayer
        (relative.candidateLayerSourceLineEquiv layer originalLayer aligned line.1) := by
  apply (ambient.layerCutLineEquivIdentity originalLayer).symm.injective
  apply Subtype.ext
  rw [Equiv.symm_apply_apply]
  unfold candidateLayerSourceLocalRealization
  rw [rebase_lineSource_decode]
  have selectedEquality := relative.candidateLayerOriginalCompletedAtoms_pullback originalLayer
  conv_lhs =>
    arg 1
    change (congrArg (AtomSubmoleculeRealization ambient _) selectedEquality).mpr _
  rw [realization_mpr_lineSource selectedEquality]
  exact relative.candidateLayerSourceAmbientRealization_lineSource layer originalLayer aligned line

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
