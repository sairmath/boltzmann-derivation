module

public import Boltzmann.HardSphere.Section5RegularCUnionRealization
public import Boltzmann.Molecule.Section15RootPaddingCore

/-!
# A bounded empty-word C complement on any physical label set

Reuse the existing physical empty collision word, placed at the requested
positive layer with no roots. It has no atoms or links, each deleted
cluster contains at most one particle, and each recollision count is zero.
The label set may be empty.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

private theorem atomFree_component_edges_equal (M : LabeledMolecule)
    (noAtoms : ∀ _ : M.data.incidence.Atom, False)
    {first second : M.data.incidence.Edge}
    (same : M.data.incidence.SameMoleculeComponent first second) : first = second := by
  induction same with
  | rel _ _ adjacent => exact (noAtoms adjacent.choose).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

private theorem atomFree_cluster_particle_le_one (M : LabeledMolecule)
    (noAtoms : ∀ _ : M.data.incidence.Atom, False)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber M cluster ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro first firstIn second secondIn
  have owners := (definition57_mem_exactClusterLines_iff M cluster first).mp firstIn |>.trans
    ((definition57_mem_exactClusterLines_iff M cluster second).mp secondIn).symm
  have same := congrArg (definition57ExactComponentOfCluster M) owners
  change M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf first).1 =
    M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf second).1 at same
  have edges := atomFree_component_edges_equal M noAtoms
    ((M.data.incidence.moleculeComponentOfEdge_eq_iff _ _).mp same)
  have lines := congrArg M.data.incidence.lineOfEdge edges
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using lines

/-- The existing physical empty word, with no roots, on the original labels. -/
def emptyCComplement {ell : ℕ} (ellPositive : 1 ≤ ell) (labels : Finset ℕ) :
    Definition57OneLayerMolecule ell where
  molecule := section15RootLayerMolecule (section15EmptyWordMolecule labels) ell ∅ rfl
  layer_positive := ellPositive
  lowestLayer_eq := rfl
  highestLayer_eq := rfl

/-- All original paper support and cluster conditions for the empty-word
complement, including the zero-particle case. -/
theorem emptyCComplement_conditions {ell : ℕ} (ellPositive : 1 ≤ ell)
    (labels : Finset ℕ) (parameters : Definition57Parameters) (two : 2 ≤ parameters.Lambda) :
    (emptyCComplement ellPositive labels).molecule.labels.labelSet = labels ∧
    (emptyCComplement ellPositive labels).molecule.data.IsCMolecule ∧
    (emptyCComplement ellPositive labels).molecule.data.IsFull ∧
    (emptyCComplement ellPositive labels).molecule.data.incidence.linkCount = 0 ∧
    (emptyCComplement ellPositive labels).molecule.labels.rootLabelSet
      (emptyCComplement ellPositive labels).molecule.data.layers = ∅ ∧
    Definition57ExactEveryClusterWithinBounds parameters (emptyCComplement ellPositive labels).molecule := by
  let M := (emptyCComplement ellPositive labels).molecule
  have noAtoms (atom : M.data.incidence.Atom) : False := by
    have bound := (Identity.equivFin atom).isLt
    change (Identity.equivFin atom).val < 0 at bound
    omega
  refine ⟨section15EmptyWordMolecule_labelSet labels, ?_, ?_, rfl, ?_, ?_⟩
  · intro atom
    exact (noAtoms atom).elim
  · exact physicalCollisionWordRawIncidence_isFull []
  · change (section15RootLayerMolecule (section15EmptyWordMolecule labels) ell ∅ rfl).labels.rootLabelSet
      (section15RootLayerMolecule (section15EmptyWordMolecule labels) ell ∅ rfl).data.layers = ∅
    rw [section15RootLayerMolecule_rootLabelSet, Finset.empty_inter]
  · intro cluster
    refine ⟨(atomFree_cluster_particle_le_one M noAtoms cluster).trans (by omega), ?_⟩
    have empty : definition57ExactClusterCAtoms M cluster = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro atom _
      exact noAtoms atom.1
    rw [definition57ExactClusterRecollisionNumber_eq_zero_of_cAtoms_eq_empty M cluster empty]
    exact Nat.cast_nonneg _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
