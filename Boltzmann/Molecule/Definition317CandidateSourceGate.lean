module

public import Boltzmann.Molecule.Definition317CandidateSourceLocalIncidence
public import Boltzmann.Molecule.Section5LayerCutPhysicalGate

/-!
# Restriction of an actual current-layer next-atom witness

An enabled original atom in the current physical layer remains enabled
in the literal original temporal cut, with completed atoms restricted by
their exact original identities. The existing descendant equivalence
and physical-pair reader supply the local next-atom gate.

No equality between aliases and actual collisions is asserted. No claim
that an arbitrary enabled atom belongs to this layer is made; the current
atom supplied here is the actual witness to be localized by a consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open MoleculeData.Section5LayerCutGoverning
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
  {completed : AtomSubmolecule ambient}
  (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
  (originalLayer : AtomLayer ambient.layers.bounds)

/-- The same enabled current-layer atom and the same physical pair give
the local gate on the exact restriction of the original completed set. -/
theorem candidateLayerOriginalCompletedAtoms_gate_of_current
    (cutLabels : NormalizedLineLabeling
      (ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer).incidence)
    (pair : DistinctParticlePair
      (ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer).incidence.lineCount)
    (atom : ambient.incidence.AtomIn (ambient.layers.atomsAt originalLayer))
    (ready : IsEnabledNextCollisionAtom ambient completed atom.1)
    (atPair : NormalizedParticlePairIntersectsAtAtom ambient labels
      (particlePair ambient relative.submoleculeRealization.ambientWellFormed originalLayer cutLabels labels pair) atom.1) :
    MoleculePrescribedGate
      (ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer)
      cutLabels (relative.candidateLayerOriginalCompletedAtoms originalLayer) pair := by
  let wellFormed := relative.submoleculeRealization.ambientWellFormed
  let original := ambient.layerCutMoleculeData wellFormed originalLayer
  let named := ambient.layerCutAtomEquivIdentity originalLayer atom
  have localReady : IsEnabledNextCollisionAtom original
      (relative.candidateLayerOriginalCompletedAtoms originalLayer) named := by
    refine ⟨?_, ?_, ?_⟩
    · exact (ambient.layerCutRawIncidence_atomKind_naming wellFormed originalLayer
        (ambient.layerCutInitialLinkCount originalLayer) atom).trans ready.1
    · intro member
      have originalMember := (Finset.mem_filter.mp member).2
      change ((ambient.layerCutAtomEquivIdentity originalLayer).symm
        (ambient.layerCutAtomEquivIdentity originalLayer atom)).1 ∈ completed at originalMember
      exact ready.2.1 (by simpa only [Equiv.symm_apply_apply] using originalMember)
    · intro localDescendant member
      obtain ⟨different, path⟩ := (mem_properDescendantsOf original named localDescendant).mp member
      let descendant := (ambient.layerCutAtomEquivIdentity originalLayer).symm localDescendant
      have restored : ambient.layerCutAtomEquivIdentity originalLayer descendant = localDescendant :=
        (ambient.layerCutAtomEquivIdentity originalLayer).apply_symm_apply localDescendant
      rw [← restored] at path
      have originalPath := (descendant_naming_iff ambient wellFormed originalLayer atom descendant).mp path
      have originalDifferent : descendant.1 ≠ atom.1 := by
        intro equal
        apply different
        exact restored.symm.trans (congrArg (ambient.layerCutAtomEquivIdentity originalLayer)
          (Subtype.ext equal))
      have originalMember := ready.2.2 ((mem_properDescendantsOf ambient atom.1 descendant.1).mpr
        ⟨originalDifferent, originalPath⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, originalMember⟩
  exact ⟨named, localReady,
    (normalizedPairIntersectsAtAtom_iff ambient wellFormed originalLayer cutLabels labels pair atom).mpr atPair⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
