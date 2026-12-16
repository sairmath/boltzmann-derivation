module

public import Boltzmann.HardSphere.Section5RetainedTerminalEdgeAncestry

/-!
# The retained terminal's forest read from its own O atoms

Read the retained molecule's lower O branches through its own complete
deletion. The original selected edges are recovered exactly, with both raw
edge identities preserved. The bottom-port construction is reused from the
existing component-restriction pair theorem.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

private theorem restriction_portEdge_source
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.molecule.data target.molecule.data components)
    (port : target.molecule.data.incidence.Port) :
    (restriction.edgeEquiv.symm (target.molecule.data.incidence.portEdge port)).1 =
      source.molecule.data.incidence.portEdge (restriction.portEquiv.symm port).1 := by
  have read := restriction.portEdge_map (restriction.portEquiv.symm port)
  rw [Equiv.apply_symm_apply] at read
  rw [read, Equiv.symm_apply_apply]
  rfl

/-- The literal bottom raw-edge pair commutes with complete-component
restriction, including pairs whose deleted-cluster owners coincide. -/
theorem restrictedOAtomBottomEdgePair_map
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.molecule.data target.molecule.data components)
    (atom : target.molecule.data.incidence.OAtom) :
    Sym2.map (fun edge => (restriction.edgeEquiv.symm edge).1)
      (definition510OAtomBottomEdgePair target.molecule.data.incidence
        target.molecule.wellFormed.atomsHaveTwoBottomPorts atom) =
      definition510OAtomBottomEdgePair source.molecule.data.incidence
        source.molecule.wellFormed.atomsHaveTwoBottomPorts
        (restriction.oAtomEquivSelectedSource atom).1 := by
  let ports := target.molecule.data.incidence.bottomPortPair
    target.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
  rw [definition510OAtomBottomEdgePair_eq_pair _ _ atom ports,
    definition510OAtomBottomEdgePair_eq_pair _ _ _
      (restrictionBottomPortPair (source := source) (target := target) restriction ports), Sym2.map_mk]
  change Sym2.mk _ _ = Sym2.mk _ _
  rw [restriction_portEdge_source restriction, restriction_portEdge_source restriction]
  rfl

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Its own O pair, read through its own deletion into the identified
retained C-terminal. No discarded atom or edge enters this construction. -/
def retainedCanonicalTerminalOAtomPair
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) :
    Sym2 (retainedPhysicalBase split).data.incidence.Edge :=
  Sym2.map (fun edge => (retainedCanonicalTerminalPhysicalIso split).dataIso.incidenceIso.edgeEquiv
    (definition57AllODeletionEdgeMap (retainedCanonicalDeletion split).deletion edge))
    (definition510OAtomBottomEdgePair (retainedCanonicalOneLayer split).molecule.data.incidence
      (retainedCanonicalOneLayer split).molecule.wellFormed.atomsHaveTwoBottomPorts atom.1)

/-- The terminal pair recovers the exact original selected overlap, not
only its component endpoints or particle labels. -/
theorem retainedCanonicalTerminalOAtomPair_source
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) :
    Sym2.map (fun edge => ((retainedBaseRestriction split).edgeEquiv.symm edge).1)
        (retainedCanonicalTerminalOAtomPair split atom) =
      Sym2.mk
        (split.trace.canonicalTargetOAtomEquivSet (retainedCanonicalOAtomEquiv split atom).1).1.firstEdge
        (split.trace.canonicalTargetOAtomEquivSet (retainedCanonicalOAtomEquiv split atom).1).1.secondEdge := by
  let restriction := canonicalComponentRestrictionRealization
    (sourceOriginalOneLayer split).molecule.wellFormed (split.trace.targetRetainedComponents s_le_N)
  unfold retainedCanonicalTerminalOAtomPair
  rw [Sym2.map_map]
  have maps :
      (fun edge => ((retainedBaseRestriction split).edgeEquiv.symm
        ((retainedCanonicalTerminalPhysicalIso split).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (retainedCanonicalDeletion split).deletion edge))).1) =
      (fun edge => split.trace.edgeToBase (restriction.edgeEquiv.symm edge).1) := by
    funext edge
    exact retainedCanonicalTerminalPhysicalIso_source_edge split edge
  change Sym2.map (fun edge => ((retainedBaseRestriction split).edgeEquiv.symm
    ((retainedCanonicalTerminalPhysicalIso split).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (retainedCanonicalDeletion split).deletion edge))).1) _ = _
  rw [maps]
  change Sym2.map (split.trace.edgeToBase ∘ (fun edge => (restriction.edgeEquiv.symm edge).1)) _ = _
  rw [← Sym2.map_map]
  erw [restrictedOAtomBottomEdgePair_map
    (source := sourceOriginalOneLayer split) (target := retainedCanonicalOneLayer split) restriction atom.1]
  exact split.trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map
    (retainedCanonicalOAtomEquiv split atom).1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
