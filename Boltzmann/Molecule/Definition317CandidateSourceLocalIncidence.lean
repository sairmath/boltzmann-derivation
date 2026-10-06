module

public import Boltzmann.Molecule.Definition317CandidateSourceIncidence
public import Boltzmann.Molecule.LayerCutSubmoleculeRebase

/-!
# Actual source-layer incidence of a restricted relative candidate

Use the ORIGINAL ambient temporal cut as the local reference molecule.
Its selected atoms are exactly those whose original identities belong to
the completed subset. The proved pullback is the original completed set
intersected with the physical layer, so the existing whole-ambient
realization rebases to a genuine realization against this actual layer.

This constructs the complete atom/port/incident-edge relation, including
induced boundary forms, owners and serial pairings. A full local relative
history witness still requires its own proved layer and history readers.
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
  (originalLayer : AtomLayer ambient.layers.bounds)

/-- The actual original layer atoms whose original identities belong to
the completed subset. No proposed local candidate determines this set. -/
def candidateLayerOriginalCompletedAtoms : AtomSubmolecule
    (ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer) :=
  Finset.univ.filter fun atom =>
    ((ambient.layerCutAtomEquivIdentity originalLayer).symm atom).1 ∈ completed

/-- Pulling the original local selection back through the actual temporal
cut gives exactly the completed original atoms of this physical layer. -/
theorem candidateLayerOriginalCompletedAtoms_pullback :
    (ambient.layerCutAtomSubmoleculeRealization
      relative.submoleculeRealization.ambientWellFormed originalLayer).cutAtoms
        (relative.candidateLayerOriginalCompletedAtoms originalLayer) =
      completed ∩ ambient.layers.atomsAt originalLayer := by
  let cutMap := ambient.layerCutAtomSubmoleculeRealization
    relative.submoleculeRealization.ambientWellFormed originalLayer
  let selected := relative.candidateLayerOriginalCompletedAtoms originalLayer
  apply Finset.ext
  intro atom
  constructor
  · intro member
    have inLayer := cutMap.cutAtoms_subset selected member
    have localMember := (cutMap.mem_cutAtoms_iff selected ⟨atom, inLayer⟩).mp member
    have originalMember := (Finset.mem_filter.mp localMember).2
    change ((ambient.layerCutAtomEquivIdentity originalLayer).symm
      ((ambient.layerCutAtomEquivIdentity originalLayer) ⟨atom, inLayer⟩)).1 ∈ completed
        at originalMember
    exact Finset.mem_inter.mpr ⟨by
      simpa only [Equiv.symm_apply_apply] using originalMember, inLayer⟩
  · intro member
    obtain ⟨inCompleted, inLayer⟩ := Finset.mem_inter.mp member
    apply (cutMap.mem_cutAtoms_iff selected ⟨atom, inLayer⟩).mpr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((ambient.layerCutAtomEquivIdentity originalLayer).symm
      ((ambient.layerCutAtomEquivIdentity originalLayer) ⟨atom, inLayer⟩)).1 ∈ completed
    simpa only [Equiv.symm_apply_apply] using inCompleted

/-- The genuine source-particle candidate restriction realizes its exact
completed subset inside the ORIGINAL ambient temporal molecule. -/
def candidateLayerSourceLocalRealization
    (layer : AtomLayer candidate.data.layers.bounds)
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1) :
    AtomSubmoleculeRealization
      (ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer)
      (relative.candidateLayerSourceRestriction layer originalLayer)
      (relative.candidateLayerOriginalCompletedAtoms originalLayer) := by
  apply ambient.rebaseSubmoleculeRealizationToLayerCut
    relative.submoleculeRealization.ambientWellFormed originalLayer
    (relative.candidateLayerOriginalCompletedAtoms originalLayer)
  rw [relative.candidateLayerOriginalCompletedAtoms_pullback originalLayer]
  exact relative.candidateLayerSourceAmbientRealization layer originalLayer aligned

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
