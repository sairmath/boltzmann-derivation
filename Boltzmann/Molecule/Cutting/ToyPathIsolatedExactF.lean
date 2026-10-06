module

public import Boltzmann.Molecule.Cutting.ToyPathExactF
public import Boltzmann.Molecule.Cutting.ToyPathIsolatedLayer

/-!
# Exact one-layer F-membership of the existing isolated free piece

The piece's actual bond carrier is empty. Every actual complete component
contains one of its original lines, and both lines carry the previously
proved positive root labels. The only quantitative premise is the literal
strict cap `1 < Lambda`, which also admits its two particle lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathIsolated

open Boltzmann.HardSphere Boltzmann.Combinatorics

noncomputable section

/-- There is no original bond on any atom subset of this actual piece. -/
theorem bond_forest (orientation : piece.BondOrientationWellFormed)
    (A : Finset piece.Atom) : (piece.inducedBondMultigraph orientation A).IsForest := by
  apply (piece.inducedBondMultigraph orientation A).isForest_of_rankedCertificate
  exact
    { rank := fun _ => 0
      edgeParent := fun edge => (no_bond edge.1).elim
      edgeChild := fun edge => (no_bond edge.1).elim
      connects := fun edge => (no_bond edge.1).elim
      rank_decreases := fun edge => (no_bond edge.1).elim
      edgeChild_injective := fun edge => (no_bond edge.1).elim }

/-- An edge representing a complete component belongs to its actual
original particle line; that same line is a proved root. -/
theorem singleLayer_component_contains_root (k offset : ℕ)
    (component : Definition57ExactComponent (singleLayerMolecule k offset)) :
    Definition57ExactComponentContainsRoot (singleLayerMolecule k offset) component := by
  refine Quotient.inductionOn component ?_
  intro edge
  refine ⟨piece.lineOfEdge edge, singleLayerLayers_all_roots k _, ?_⟩
  have howner := definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
    (singleLayerMolecule k offset) (piece.lineOfEdge edge) edge rfl
  have hcomponent := congrArg
    (definition57ExactComponentOfCluster (singleLayerMolecule k offset)) howner
  simpa only [definition57ExactComponentOfCluster_clusterOfEdge,
    definition57ExactComponentOfCluster_clusterOfLine,
    RawIncidence.moleculeComponentOfEdge] using hcomponent.symm

/-- The original Definition-5.7 predicate, on the same literal piece and
root-label set. No component-coverage or output-count certificate is assumed. -/
theorem singleLayer_exactF (parameters : Definition57Parameters)
    (k : ℕ) (hk : 1 ≤ k) (offset : ℕ) (hLambda : 1 < parameters.Lambda) :
    Definition57ExactIsFRepresentativeAtRoot parameters k
      {offset + 1, offset + 2} (singleLayerMolecule k offset) := by
  have hF := toy_definition57_exactF_of_singleLayer_forest parameters
    (singleLayerMolecule k offset) hk ⟨rfl, rfl⟩ isCMolecule
    linePath.bondOrientation (bond_forest linePath.bondOrientation piece.atomFinset)
    (singleLayer_component_contains_root k offset) (by
      change piece.lineCount ≤ parameters.Lambda
      rw [carrier_counts.2.2.2.1]
      omega) hLambda
  change Definition57ExactIsFRepresentativeAtRoot parameters k
    ((singleLayerLabels offset).rootLabelSet (singleLayerLayers k))
    (singleLayerMolecule k offset) at hF
  rwa [singleLayerLabels_rootLabelSet] at hF

end

end Boltzmann.Molecule.ToyPathIsolated
