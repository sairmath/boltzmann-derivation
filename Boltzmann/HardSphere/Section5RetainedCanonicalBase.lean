module

public import Boltzmann.HardSphere.Section5RetainedCanonicalBody
public import Boltzmann.HardSphere.Section5RetainedBaseAllowedPrime

/-!
# The retained C-base is the actual retained molecule's terminal

Identify the original retained base region with the selected terminal of
the genuine complete deletion. The published restricted normal-form
comparison then supplies the full physical isomorphism, including every
original particle label and empty-end component.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Actual source deletion recovers the literal original physical labeling. -/
theorem sourceOriginal_terminal_eq_base :
    split.trace.allODeletion.physicalLabeledTarget (sourceOriginalOneLayer split).molecule =
      definition510BaseLabeledMolecule (retainedBaseOriginal split) := by
  change LabeledMolecule.mk _ _ _ = LabeledMolecule.mk _ _ _
  congr 1
  ext line
  have read := split.trace.label_allODeletion_lineEquiv (split.trace.allODeletion.lineEquiv.symm line)
  rw [Equiv.apply_symm_apply] at read
  exact read

/-- Every original edge has precisely the retained status of its actual
complete-deletion image in the original C-base. -/
theorem sourceOriginal_retained_edge_iff
    (edge : (sourceOriginalOneLayer split).molecule.data.incidence.Edge) :
    (sourceOriginalOneLayer split).molecule.data.EdgeInMoleculeComponents
        (split.trace.targetRetainedComponents s_le_N) edge ↔
      (retainedBaseOriginal split).1.data.EdgeInMoleculeComponents
        (retainedBaseRegion split) (definition57AllODeletionEdgeMap split.trace.allODeletion edge) := by
  let cluster := (sourceOriginalOneLayer split).molecule.data.incidence.deletedClusterOfEdge edge
  have read := (split.trace.mem_targetRetainedDeletedClusters_iff s_le_N cluster).symm.trans
    (split.trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion s_le_N cluster)
  change _ ↔ definition510BaseDeletedClusterEquiv (retainedBaseOriginal split)
    (split.trace.chain.deletedClusterEquiv.symm cluster) ∈ retainedBaseRegion split at read
  dsimp only [cluster] at read
  erw [split.trace.chain.deletedClusterEquiv_symm_deletedClusterOfEdge,
    definition510BaseDeletedClusterEquiv_apply_edge] at read
  have edges := split.trace.chain.allODeletionEdgeMap_eq_edgeToStart (retainedBaseOriginal split).1.isCMolecule
  change definition57AllODeletionEdgeMap split.trace.allODeletion = split.trace.chain.edgeToStart at edges
  rw [edges]
  exact read

/-- The selected original terminal is exactly the original retained C-region. -/
theorem retainedCanonical_terminalComponentSet :
    split.trace.allODeletion.selectedComponentSet (split.trace.targetRetainedComponents s_le_N) =
      retainedBaseRegion split := by
  ext component
  induction component using Quotient.inductionOn with
  | _ targetEdge =>
      obtain ⟨sourceEdge, image⟩ := split.trace.allODeletion.edgeMap_surjective targetEdge
      change (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge targetEdge ∈ _ ↔
        (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge targetEdge ∈ _
      rw [← image]
      exact (split.trace.allODeletion.selectedComponentSet_edge_mem_iff
        (split.trace.targetRetainedComponents s_le_N) sourceEdge).trans
          (sourceOriginal_retained_edge_iff split sourceEdge)

/-- This C-base is supplied intrinsically by the retained molecule's own
complete deletion, with all original physical labels preserved. -/
def retainedCanonicalTerminalPhysicalIso :
    PhysicalLabeledMoleculeIso
      ((retainedCanonicalDeletion split).deletion.physicalLabeledTarget
        (retainedCanonicalOneLayer split).molecule)
      (retainedPhysicalBase split) := by
  let original := split.trace.allODeletion.restrictedPhysicalNormalFormComparison
    (sourceOriginalOneLayer split).molecule (split.trace.targetRetainedComponents s_le_N)
    (retainedCanonicalDeletion split).deletion
  let compare : PhysicalLabeledMoleculeIso
      ((retainedCanonicalDeletion split).deletion.physicalLabeledTarget
        (retainedCanonicalOneLayer split).molecule)
      (canonicalComponentRestrictionLabeledMolecule
        (split.trace.allODeletion.physicalLabeledTarget (sourceOriginalOneLayer split).molecule)
        (retainedBaseRegion split)) :=
    retainedCanonical_terminalComponentSet split ▸ original
  refine ⟨compare.dataIso, ?_⟩
  intro line
  have read := compare.label_map line
  have terminalRead (original : (retainedBaseOriginal split).1.data.incidence.Line) :
      (sourceOriginalOneLayer split).molecule.labels (split.trace.allODeletion.lineEquiv.symm original) =
        definition510BaseLineLabeling (retainedBaseOriginal split) original := by
    have result := split.trace.label_allODeletion_lineEquiv (split.trace.allODeletion.lineEquiv.symm original)
    rw [Equiv.apply_symm_apply] at result
    exact result
  change (sourceOriginalOneLayer split).molecule.labels (split.trace.allODeletion.lineEquiv.symm
    ((retainedBaseRestriction split).lineEquiv.symm (compare.dataIso.incidenceIso.lineEquiv line)).1) = _ at read
  rw [terminalRead] at read
  exact read

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
