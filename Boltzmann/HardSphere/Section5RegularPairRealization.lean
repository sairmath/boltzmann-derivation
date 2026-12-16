module

public import Boltzmann.HardSphere.Section5RegularUnionComponentRecovery

/-!
# Actual coverage of arbitrary full regular pairs

Every full regular retained molecule and every bounded full rootless C
complement with the missing physical labels occur in the original actual
pair carrier. Both coordinates are recovered by complete physical
isomorphisms. No prior membership in the actual image is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}

/-- Original selected creation and canonical splitting realize any paper
regular retained molecule together with any full rootless C complement. -/
theorem exists_actualPair_of_regular_complement
    (s_le_N : s ≤ N) (two : 2 ≤ parameters.Lambda)
    (left right : Definition57OneLayerMolecule ell)
    (regular : Definition57ExactIsFRepresentative parameters ell s left.molecule)
    (leftFull : left.molecule.data.IsFull)
    (leftNoLinks : left.molecule.data.incidence.linkCount = 0)
    (leftLabels : left.molecule.labels.labelSet ⊆ Finset.Icc 1 N)
    (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ left.molecule.labels.labelSet)
    (rightC : right.molecule.data.IsCMolecule)
    (rightFull : right.molecule.data.IsFull)
    (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
    (rightRoots : right.molecule.labels.rootLabelSet right.molecule.data.layers = ∅)
    (rightBounds : Definition57ExactEveryClusterWithinBounds parameters right.molecule) :
    ∃ pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
      Nonempty (PhysicalLabeledMoleculeIso left.molecule
        (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule) ∧
      Nonempty (PhysicalLabeledMoleculeIso right.molecule
        (discardedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule) := by
  let printed : Definition510Equation526PhysicalPairRepresentative N ell s parameters :=
    { retained := ⟨left.molecule, Or.inl ⟨regular, leftNoLinks⟩⟩
      retainedLabels_subset := leftLabels
      discarded := right.molecule
      discarded_singleLayer := ⟨right.lowestLayer_eq, right.highestLayer_eq⟩
      discarded_isCMolecule := rightC
      discarded_bounded := rightBounds
      discardedLabels_eq := rightLabels
      discarded_linkCount_eq_zero := rightNoLinks }
  obtain ⟨split, ⟨unionIso⟩, _⟩ := exists_regularComplement_source_split left right rightLabels
    s_le_N two regular leftFull leftNoLinks leftLabels rightC rightFull rightNoLinks rightBounds
  have iso : PhysicalLabeledMoleculeIso (markedPairUnion printed) split.source.2.2.1 := unionIso
  let retainedIso := markedPairUnion_retainedPhysicalIso (s_le_N := s_le_N) printed split.trace iso
  let discardedIso := markedPairUnion_discardedPhysicalIso (s_le_N := s_le_N) printed split.trace iso
  have full : split.source.2.2.1.data.IsFull :=
    iso.dataIso.isFull_iff.mpr (labeledDisjointUnion_isFull _ _ _ _ leftFull rightFull)
  have roots : split.source.2.2.1.labels.rootLabelSet split.source.2.2.1.data.layers = Finset.Icc 1 s := by
    rw [iso.rootLabelSet_eq]
    change (LabeledMolecule.disjointUnion left.molecule right.molecule _ _).labels.rootLabelSet
      (LabeledMolecule.disjointUnion left.molecule right.molecule _ _).data.layers = _
    rw [labeledDisjointUnion_rootLabelSet, rightRoots, Finset.union_empty]
    exact regular.1.2.2.1
  obtain ⟨pair, ⟨retainedReadback⟩, ⟨discardedReadback⟩⟩ :=
    exists_actualPair_of_full_paperRoot_split two split full roots
  exact ⟨pair, ⟨retainedIso.trans retainedReadback⟩, ⟨discardedIso.trans discardedReadback⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
