module

public import Boltzmann.Molecule.Definition317CandidateSourceParticles
public import Boltzmann.Molecule.LayerCutSubmoleculeRealization
public import Boltzmann.Molecule.SubmoleculeRealizationComposition
public import Boltzmann.Molecule.ComponentRestrictionSubmoleculeRealization

/-!
# Original ambient incidence of the source-particle candidate cut

Compose the SAME original relative candidate, its genuine temporal cut,
and the actual complete-component restriction to the original occurring
particles. The proved carrier condition retains every temporal-cut atom.
Thus the composed subset is exactly the original completed subset
intersected with the original physical layer.

This constructs the full original ambient atom/port/incident-edge/owner/
induced-form/seriality realization and derives C-only target atoms. It is
not yet a relative history witness against the original single-layer source
piece: its local layers, particle labels and physical history still need
the corresponding proved transports, rather than an assumed identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
  {completed : AtomSubmolecule ambient}
  (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
  (layer : AtomLayer candidate.data.layers.bounds)
  (originalLayer : AtomLayer ambient.layers.bounds)

/-- Construct the actual source-particle target's complete induced
incidence relative to the original ambient molecule. Its selected atoms
are exactly the original completed atoms of this physical layer. -/
def candidateLayerSourceAmbientRealization
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1) :
    AtomSubmoleculeRealization ambient
      (relative.candidateLayerSourceRestriction layer originalLayer)
      (completed ∩ ambient.layers.atomsAt originalLayer) := by
  let full := candidate.data.allLineLayerCompletion
  let fullWF := candidate.data.allLineLayerCompletion_wellFormed candidate.reduction.moleculeWellFormed
  let cut := full.layerCutMoleculeData fullWF layer
  let cutWF := full.layerCutMoleculeData_wellFormed fullWF layer
  let keep := relative.candidateLayerOriginalParticles layer originalLayer
  let components := cut.atomFreeSpectatorRestrictionComponents cutWF keep
  let localCut := full.layerCutAtomSubmoleculeRealization fullWF layer
  let particles := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    cutWF components
  let within := localCut.compose particles.toAtomSubmoleculeRealization
  let realized := relative.allLineLayerCompletion.submoleculeRealization.compose within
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
  have originalSelected : relative.allLineLayerCompletion.submoleculeRealization.cutAtoms
        (localCut.cutAtoms (cut.atomsInMoleculeComponents components)) =
      completed ∩ ambient.layers.atomsAt originalLayer := by
    rw [selected]
    exact relative.allLineLayerCompletion.cutAtoms_at_layer_eq_inter layer originalLayer aligned
  change AtomSubmoleculeRealization ambient
    (componentRestrictionData cut cutWF components) (completed ∩ ambient.layers.atomsAt originalLayer)
  rw [← originalSelected]
  exact realized

/-- C-only target atoms follow from the SAME original completed candidate
and the constructed exact selected-atom realization. No C-only premise is
imposed on the original ambient mixed-C/O molecule. -/
theorem candidateLayerSourceRestriction_isCMolecule
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1) :
    (relative.candidateLayerSourceRestriction layer originalLayer).IsCMolecule := by
  let realized := relative.candidateLayerSourceAmbientRealization layer originalLayer aligned
  intro atom
  let original := realized.atomEquiv.symm atom
  let retained : RetainedSubmoleculeAtom ambient completed :=
    ⟨original.1, (Finset.mem_inter.mp original.2).1⟩
  have targetKind := realized.atomKind_map original
  rw [Equiv.apply_symm_apply] at targetKind
  have originalKind := relative.submoleculeRealization.atomKind_map retained
  exact targetKind.trans (originalKind.symm.trans (candidate.isCMolecule _))

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
