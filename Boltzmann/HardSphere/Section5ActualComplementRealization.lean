module

public import Boltzmann.HardSphere.Section5ActualSplitReadback

/-!
# Complement coverage inside the actual regular retained fiber

A full rootless bounded C-molecule with the complementary physical labels
occurs in the ORIGINAL full paper-root realized pair carrier, with the same
printed retained coordinate. The actual creation and both physical recovery
maps have already been constructed; the proof only checks support and reads
them through the existing quotient equivalence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)
  (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)

/-- The actual retained molecule has the fixed external marking, with no
additional root choice inherited from its presentation. -/
theorem actualRetained_rootLabelSet :
    (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.labels.rootLabelSet
      (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.data.layers = Finset.Icc 1 s :=
  (actualRealizedPairRetainedPhysicalIso two pair).rootLabelSet_eq.symm.trans
    (actualRealizedPairSplit two pair).physicalEquation526Pair.retained_rootLabelSet_eq

/-- Free ends are inherited by the actual canonical retained restriction. -/
theorem actualRetained_isFull :
    (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.data.IsFull := by
  have full := ((fullCreatedPaperPairEquiv two).symm pair).2.1
  rw [← actualRealizedPairSplit_createdProjection two pair] at full
  exact ((physicalSplit_isFull_iff (canonicalSourceSplit (actualRealizedPairSplit two pair))).mp full).1

/-- Every full bounded C-complement with the paper's empty root marking
appears in the same actual regular retained fiber. No realized-pair or
creation hypothesis is imposed on that complementary molecule. -/
theorem exists_actualPair_with_complement
    (regular : actualRealizedPairIsRegular two pair)
    (right : Definition57OneLayerMolecule ell)
    (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \
      (retainedPhysicalBase (actualRealizedPairSplit two pair)).labels.labelSet)
    (rightC : right.molecule.data.IsCMolecule)
    (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
    (rightBounds : ∀ component, physicalComponentBound right.molecule
      parameters.Lambda parameters.Gamma component)
    (rightFull : right.molecule.data.IsFull)
    (rightRoots : right.molecule.labels.rootLabelSet right.molecule.data.layers = ∅) :
    ∃ other : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
      actualPairRetainedClass two other = actualPairRetainedClass two pair ∧
      Nonempty (PhysicalLabeledMoleculeIso right.molecule
        (discardedCanonicalOneLayer (actualRealizedPairSplit two other)).molecule) := by
  let split := actualRealizedPairSplit two pair
  obtain ⟨result, ⟨retainedIso⟩, ⟨discardedIso⟩, ⟨targetIso⟩⟩ :=
    exists_retainedComplement_split split right rightLabels rightC rightNoLinks rightBounds regular
  have full : result.source.2.2.1.data.IsFull := by
    apply (physicalSplit_isFull_iff (canonicalSourceSplit result)).mpr
    exact ⟨retainedIso.dataIso.isFull_iff.mpr (actualRetained_isFull two pair),
      discardedIso.dataIso.isFull_iff.mpr rightFull⟩
  have roots : result.source.2.2.1.labels.rootLabelSet result.source.2.2.1.data.layers = Finset.Icc 1 s := by
    rw [targetIso.rootLabelSet_eq]
    change (LabeledMolecule.disjointUnion (retainedCanonicalOneLayer split).molecule right.molecule _ _).labels.rootLabelSet
      (LabeledMolecule.disjointUnion (retainedCanonicalOneLayer split).molecule right.molecule _ _).data.layers = _
    rw [labeledDisjointUnion_rootLabelSet, rightRoots, Finset.union_empty]
    exact actualRetained_rootLabelSet two pair
  obtain ⟨other, ⟨retainedReadback⟩, ⟨discardedReadback⟩⟩ :=
    exists_actualPair_of_full_paperRoot_split two result full roots
  exact ⟨other, (actualPairRetainedClass_eq_of_physical two pair other
    (retainedIso.trans retainedReadback)).symm, ⟨discardedIso.trans discardedReadback⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
