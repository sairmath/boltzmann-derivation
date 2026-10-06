module

public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Actual component ownership under the restriction line decoder

For a supplied genuine component restriction, decoding the complete
component of any target particle line gives the complete component of its
actual decoded source line. The proof composes the existing deleted-cluster
line reader with the exact cluster-to-component ownership square.

The original source and target well-formedness certificates and the supplied
line equivalence are retained. No atom incidence, nonempty selection, or
cardinality-based identification is assumed; atom-free lines are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace ComponentRestrictionRealization

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source target components)

/-- Decode the complete component of an arbitrary target line through the
actual component equivalence and obtain the owner of its actual source
line, decoded through the SAME restriction's inverse line equivalence. -/
theorem moleculeComponentEquivSelectedSource_moleculeComponentOfLine
    (line : target.incidence.Line) :
    (realization.moleculeComponentEquivSelectedSource
      (target.incidence.moleculeComponentOfLine
        realization.targetWellFormed.lineEndWellFormed line)).1 =
      source.incidence.moleculeComponentOfLine
        realization.sourceWellFormed.lineEndWellFormed
        (realization.lineEquiv.symm line).1 := by
  have hcluster := congrArg
    (fun cluster : ComponentRestrictionDeletedCluster source components =>
      source.incidence.deletedClusterToMoleculeComponent cluster.1)
    (realization.deletedClusterEquivSelectedSource_lineEquiv
      (realization.lineEquiv.symm line))
  rw [realization.lineEquiv.apply_symm_apply] at hcluster
  exact (realization.moleculeComponentEquivSelectedSource_deletedCluster
    (target.incidence.deletedClusterOfLine
      realization.targetWellFormed.lineEndWellFormed line)).trans hcluster

/-- The forward line map has exactly the original selected source component
as its decoded owner, including the actual component-membership proof. -/
theorem moleculeComponentEquivSelectedSource_lineEquiv
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    realization.moleculeComponentEquivSelectedSource
        (target.incidence.moleculeComponentOfLine
          realization.targetWellFormed.lineEndWellFormed
          (realization.lineEquiv line)) =
      ⟨source.incidence.moleculeComponentOfLine
          realization.sourceWellFormed.lineEndWellFormed line.1,
        (source.mem_linesInMoleculeComponents_iff
          realization.sourceWellFormed.lineEndWellFormed components
          line.1).mp line.2⟩ := by
  apply Subtype.ext
  simpa only [Equiv.symm_apply_apply] using
    realization.moleculeComponentEquivSelectedSource_moleculeComponentOfLine
      (realization.lineEquiv line)

end ComponentRestrictionRealization

end

end Boltzmann.Molecule
