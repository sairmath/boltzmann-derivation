module

public import Boltzmann.HardSphere.Section5CrossSectorPlacementOrbits

/-!
# One unchanged normalized anchor in every containing particle sector

Only the ambient label-bound proof is replaced. The molecule, physical
labels, Definition 5.11 class, nonroot permutation carrier and every raw
permutation representative remain the original ones. This supplies the
coherent family needed for the original complementary-particle series.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

private def reboundRepresentative {ell s oldN newN m : ℕ} {parameters : Definition57Parameters}
    (representative : Definition510Equation517PhysicalRetainedRepresentative (s + oldN) ell s parameters)
    (normalized : representative.1.labels.labelSet = Finset.Icc 1 m) (fits : m ≤ s + newN) :
    Definition510Equation517PhysicalRetainedRepresentative (s + newN) ell s parameters := by
  refine ⟨representative.1, representative.2.1, ?_⟩
  intro label member
  rw [normalized] at member
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp member).1, (Finset.mem_Icc.mp member).2.trans fits⟩

/-- Put the same original normalized regular anchor into any containing
sector. Its molecule and labels are definitionally unchanged. -/
def regularNormalizedAnchor_inSector
    {ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511F parameters ell s)
    (oldFits : definition537Definition511FParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset oldN cls oldFits))
    (newN : ℕ) (newFits : definition537Definition511FParticleCount cls - s ≤ newN) :
    Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset newN cls newFits) := by
  have rootsFit := definition537_rootIndex_le_definition511FParticleCount cls
  have normalized : anchor.representative.1.labels.labelSet = Finset.Icc 1 (definition537Definition511FParticleCount cls) :=
    physicalRetained_labels_of_normalizedTail _ rootsFit oldFits anchor.tailSubset_eq
  let representative := reboundRepresentative anchor.representative normalized (show definition537Definition511FParticleCount cls ≤ s + newN by omega)
  refine ⟨representative, anchor.regular, ?_, ?_⟩
  · simpa only [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk, representative, reboundRepresentative] using anchor.definition511_eq
  · change definition537PhysicalNonrootTailSubset (definition510Equation517PhysicalRetainedClass representative) =
      definition537NormalizedTailSubset newN (definition537Definition511FParticleCount cls) s newFits
    ext index
    rw [definition537_mem_physicalNonrootTailSubset_iff, definition537_mem_normalizedTailSubset_iff]
    change s + 1 + index.1 ∈ anchor.representative.1.labels.labelSet ↔ _
    rw [normalized]
    simp only [Finset.mem_Icc]
    omega

/-- The same construction keeps the entire broad error anchor unchanged
in every containing sector, with its original nonroot permutation family. -/
def errorNormalizedAnchor_inSector
    {ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511FError parameters ell s)
    (oldFits : definition537Definition511FErrorParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset oldN cls oldFits))
    (newN : ℕ) (newFits : definition537Definition511FErrorParticleCount cls - s ≤ newN) :
    Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset newN cls newFits) := by
  have rootsFit := definition537_rootIndex_le_definition511FErrorParticleCount cls
  have normalized : anchor.representative.1.labels.labelSet = Finset.Icc 1 (definition537Definition511FErrorParticleCount cls) :=
    physicalRetained_labels_of_normalizedTail _ rootsFit oldFits anchor.tailSubset_eq
  let representative := reboundRepresentative anchor.representative normalized (show definition537Definition511FErrorParticleCount cls ≤ s + newN by omega)
  refine ⟨representative, anchor.error, ?_, ?_⟩
  · simpa only [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk, representative, reboundRepresentative] using anchor.definition511_eq
  · change definition537PhysicalNonrootTailSubset (definition510Equation517PhysicalRetainedClass representative) =
      definition537NormalizedTailSubset newN (definition537Definition511FErrorParticleCount cls) s newFits
    ext index
    rw [definition537_mem_physicalNonrootTailSubset_iff, definition537_mem_normalizedTailSubset_iff]
    change s + 1 + index.1 ∈ anchor.representative.1.labels.labelSet ↔ _
    rw [normalized]
    simp only [Finset.mem_Icc]
    omega

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
