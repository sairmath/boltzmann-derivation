module

public import Boltzmann.HardSphere.Section5RetainedCanonicalBase
public import Boltzmann.HardSphere.AllODeletionRestrictedEdgeNaturality

/-!
# Original edge ancestry of the retained molecule's own C terminal

The existing restricted normal-form edge theorem applies to the same
complete physical isomorphism already used for the retained C-base.
This preserves raw edge identities, beyond component and particle labels.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

private theorem restrictionIso_cast_edge
    {first base : LabeledMolecule}
    {components other : Finset base.data.incidence.MoleculeComponent}
    (same : components = other)
    (iso : PhysicalLabeledMoleculeIso first
      (canonicalComponentRestrictionLabeledMolecule base components))
    (edge : first.data.incidence.Edge) :
    ((canonicalComponentRestrictionRealization base.wellFormed other).edgeEquiv.symm
      ((same ▸ iso).dataIso.incidenceIso.edgeEquiv edge)).1 =
    ((canonicalComponentRestrictionRealization base.wellFormed components).edgeEquiv.symm
      (iso.dataIso.incidenceIso.edgeEquiv edge)).1 := by
  subst other
  rfl

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Deleting an actual retained raw edge, reading the retained terminal
isomorphism and decoding its original base edge equals the original trace
edge map. Every edge identity is preserved, including atom-free edges. -/
theorem retainedCanonicalTerminalPhysicalIso_source_edge
    (edge : (retainedCanonicalOneLayer split).molecule.data.incidence.Edge) :
    ((retainedBaseRestriction split).edgeEquiv.symm
      ((retainedCanonicalTerminalPhysicalIso split).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (retainedCanonicalDeletion split).deletion edge))).1 =
      split.trace.edgeToBase
        (((canonicalComponentRestrictionRealization (sourceOriginalOneLayer split).molecule.wellFormed
          (split.trace.targetRetainedComponents s_le_N)).edgeEquiv.symm edge).1) := by
  have read := split.trace.allODeletion.restrictedNormalFormComparison_source_edge
    (split.trace.targetRetainedComponents s_le_N) (retainedCanonicalDeletion split).deletion edge
  have maps : definition57AllODeletionEdgeMap split.trace.allODeletion = split.trace.edgeToBase :=
    split.trace.chain.allODeletionEdgeMap_eq_edgeToStart (retainedBaseOriginal split).1.isCMolecule
  rw [maps] at read
  have castRead := restrictionIso_cast_edge (retainedCanonical_terminalComponentSet split)
    (split.trace.allODeletion.restrictedPhysicalNormalFormComparison
      (sourceOriginalOneLayer split).molecule (split.trace.targetRetainedComponents s_le_N)
      (retainedCanonicalDeletion split).deletion)
    (definition57AllODeletionEdgeMap (retainedCanonicalDeletion split).deletion edge)
  apply Eq.trans ?_ read
  unfold retainedCanonicalTerminalPhysicalIso
  exact castRead

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
