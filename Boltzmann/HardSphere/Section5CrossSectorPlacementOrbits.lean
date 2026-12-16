module

public import Boltzmann.HardSphere.Section5ActualTailOrbitAverage
public import Boltzmann.Molecule.Remark513OrbitTransport

/-!
# Complete normalized placement orbits across containing sectors

Normalized tail labels reconstruct the same physical interval in every
containing sector. Equality of the original Definition 5.11 class supplies
the original root-preserving molecule isomorphism. The existing exact orbit
transport therefore matches all nonroot permutations by physical isomorphisms,
without asserting constancy of the raw Penrose summands.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

/-- The original normalized tail subset reconstructs the full physical
label interval, independently of the containing sector. -/
theorem physicalRetained_labels_of_normalizedTail {ell s n m : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass (s + n) ell s parameters)
    (rootsFit : s ≤ m) (tailFit : m - s ≤ n)
    (normalized : definition537PhysicalNonrootTailSubset retained = definition537NormalizedTailSubset n m s tailFit) :
    definition537PhysicalRetainedLabelSet retained = Finset.Icc 1 m := by
  have mapped := congrArg (fun subset : Finset (Fin n) => subset.map (definition537PhysicalTailLabelEmbedding s n)) normalized
  rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
    definition537NormalizedTailSubset_physicalImage_eq_Icc tailFit] at mapped
  calc
    _ = Finset.Icc 1 s ∪ (definition537PhysicalRetainedLabelSet retained \ Finset.Icc 1 s) :=
      (Finset.union_sdiff_of_subset (definition537_Icc_subset_physicalRetainedLabelSet retained)).symm
    _ = Finset.Icc 1 s ∪ Finset.Icc (s + 1) m := by rw [mapped]
    _ = _ := by ext label; simp only [Finset.mem_union, Finset.mem_Icc]; omega

/-- Independently chosen normalized regular anchors in any two sectors
have an exact correspondence of their complete nonroot permutation families;
each corresponding pair is physically isomorphic. -/
theorem regularNormalizedAnchors_orbitCorrespondence
    {ell s firstN secondN : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511F parameters ell s)
    (firstFits : definition537Definition511FParticleCount cls - s ≤ firstN)
    (secondFits : definition537Definition511FParticleCount cls - s ≤ secondN)
    (first : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset firstN cls firstFits))
    (second : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset secondN cls secondFits)) :
    ∃ correspondence : NonrootLinePermutation first.representative.1 ≃ NonrootLinePermutation second.representative.1,
      ∀ permutation, Nonempty (PhysicalLabeledMoleculeIso
        (first.representative.1.relabelByNonrootPermutation permutation)
        (second.representative.1.relabelByNonrootPermutation (correspondence permutation))) := by
  have firstClass : definition511FClass parameters ell s ⟨first.representative.1, first.regular.1⟩ = cls := by
    simpa only [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk] using first.definition511_eq
  have secondClass : definition511FClass parameters ell s ⟨second.representative.1, second.regular.1⟩ = cls := by
    simpa only [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk] using second.definition511_eq
  obtain ⟨iso⟩ := (definition511FClass_eq_iff parameters ell s _ _).mp (firstClass.trans secondClass.symm)
  have firstLabels : first.representative.1.labels.labelSet = Finset.Icc 1 (definition537Definition511FParticleCount cls) :=
    physicalRetained_labels_of_normalizedTail _ (definition537_rootIndex_le_definition511FParticleCount cls) firstFits first.tailSubset_eq
  have secondLabels : second.representative.1.labels.labelSet = Finset.Icc 1 (definition537Definition511FParticleCount cls) :=
    physicalRetained_labels_of_normalizedTail _ (definition537_rootIndex_le_definition511FParticleCount cls) secondFits second.tailSubset_eq
  let labels := secondLabels.trans firstLabels.symm
  exact ⟨iso.remark513NonrootLinePermutationEquiv labels, fun permutation => ⟨iso.relabeledPhysicalIso labels permutation⟩⟩

/-- The full error anchors have the same exact cross-sector orbit
correspondence on their original broad carrier. No realized-image restriction
or constancy assumption is introduced. -/
theorem errorNormalizedAnchors_orbitCorrespondence
    {ell s firstN secondN : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511FError parameters ell s)
    (firstFits : definition537Definition511FErrorParticleCount cls - s ≤ firstN)
    (secondFits : definition537Definition511FErrorParticleCount cls - s ≤ secondN)
    (first : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset firstN cls firstFits))
    (second : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset secondN cls secondFits)) :
    ∃ correspondence : NonrootLinePermutation first.representative.1 ≃ NonrootLinePermutation second.representative.1,
      ∀ permutation, Nonempty (PhysicalLabeledMoleculeIso
        (first.representative.1.relabelByNonrootPermutation permutation)
        (second.representative.1.relabelByNonrootPermutation (correspondence permutation))) := by
  have firstClass : definition511FErrorClass parameters ell s ⟨first.representative.1, first.error.1⟩ = cls := by
    simpa only [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk] using first.definition511_eq
  have secondClass : definition511FErrorClass parameters ell s ⟨second.representative.1, second.error.1⟩ = cls := by
    simpa only [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk] using second.definition511_eq
  obtain ⟨iso⟩ := (definition511FErrorClass_eq_iff parameters ell s _ _).mp (firstClass.trans secondClass.symm)
  have firstLabels : first.representative.1.labels.labelSet = Finset.Icc 1 (definition537Definition511FErrorParticleCount cls) :=
    physicalRetained_labels_of_normalizedTail _ (definition537_rootIndex_le_definition511FErrorParticleCount cls) firstFits first.tailSubset_eq
  have secondLabels : second.representative.1.labels.labelSet = Finset.Icc 1 (definition537Definition511FErrorParticleCount cls) :=
    physicalRetained_labels_of_normalizedTail _ (definition537_rootIndex_le_definition511FErrorParticleCount cls) secondFits second.tailSubset_eq
  let labels := secondLabels.trans firstLabels.symm
  exact ⟨iso.remark513NonrootLinePermutationEquiv labels, fun permutation => ⟨iso.relabeledPhysicalIso labels permutation⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
