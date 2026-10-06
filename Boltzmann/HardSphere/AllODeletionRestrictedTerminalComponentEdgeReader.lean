module

public import Boltzmann.HardSphere.AllODeletionRestrictedTerminalComponentPhysicalIso
public import Boltzmann.HardSphere.AllODeletionRestrictedEdgeNaturality
public import Boltzmann.Molecule.CanonicalRestrictionFlatteningEdgeReader

/-!
# Literal raw-edge readers for the existing restricted terminal comparison

The existing restricted terminal physical isomorphism first restricts the
actual normal-form comparison and then flattens the resulting nested
restriction. Its edge map therefore reads through the genuine local inner
decoder, the same outer normal-form edge map, and the global outer decoder.
Both component selections and the independently supplied local deletion are
unchanged. No private implementation constant is referenced.

The source-ancestry corollary accepts an explicit equality identifying an
inner retained edge with the image of a specified local source edge under
the actual complete-deletion edge map. This is not an inverse edge map:
complete deletion may merge distinct source edges. The conclusion follows
from the already proved ancestry law of the same normal-form comparison.

No additional isomorphism, component identification, prescribed-flow law,
or truncated-interaction/order compatibility is assumed or constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction Boltzmann.HardSphere

noncomputable section

private theorem canonicalRestrictionPhysicalIso_edge_decode
    {first second : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso first second)
    (inner : Finset first.data.incidence.MoleculeComponent)
    (edge : (canonicalComponentRestrictionLabeledMolecule first inner).data.incidence.Edge) :
    ((canonicalComponentRestrictionRealization second.wellFormed
        (inner.map iso.exactComponentEquiv.toEmbedding)).edgeEquiv.symm
      ((iso.canonicalComponentRestrictionPhysicalIso inner).dataIso.incidenceIso.edgeEquiv
        edge)).1 =
      iso.dataIso.incidenceIso.edgeEquiv
        ((canonicalComponentRestrictionRealization first.wellFormed inner
          ).edgeEquiv.symm edge).1 := by
  let retained : ComponentRestrictionEdge first.data inner :=
    (componentRestrictionEdgeNaming first.data inner).symm edge
  have hsourceName : componentRestrictionEdgeNaming first.data inner retained = edge :=
    (componentRestrictionEdgeNaming first.data inner).apply_symm_apply edge
  have hnamed := iso.componentRestrictionEdgeEquiv_naming inner retained
  rw [hsourceName] at hnamed
  change ((componentRestrictionEdgeNaming second.data
      (inner.map iso.exactComponentEquiv.toEmbedding)).symm
    (iso.componentRestrictionEdgeEquiv inner edge)).1 = _
  rw [hnamed, Equiv.symm_apply_apply]
  exact iso.retainedEdgeEquiv_val inner retained

namespace AllODeletion

variable (source : LabeledMolecule) {target localTarget : MoleculeData}
    (deletion : AllODeletion source.data target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (canonicalComponentRestrictionLabeledMolecule source components).data localTarget)
    (inner : Finset localTarget.incidence.MoleculeComponent)

/-- The SAME existing restricted terminal physical isomorphism has the
literal ambient raw-edge reader: local inner decoding, the actual outer
normal-form edge equivalence, and global outer decoding. This holds for
every inner complete-component selection, including the empty selection. -/
theorem restrictedTerminalComponentPhysicalIso_edge_target
    (edge : (canonicalComponentRestrictionLabeledMolecule
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      inner).data.incidence.Edge) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (restrictedTerminalComponentSet source deletion components localDeletion inner)
      ).edgeEquiv.symm
      ((restrictedTerminalComponentPhysicalIso source deletion components localDeletion inner
        ).dataIso.incidenceIso.edgeEquiv edge)).1 =
      ((canonicalComponentRestrictionRealization deletion.target_wellFormed
          (deletion.selectedComponentSet components)).edgeEquiv.symm
        ((restrictedPhysicalNormalFormComparison source deletion components localDeletion
          ).dataIso.incidenceIso.edgeEquiv
          ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed inner
            ).edgeEquiv.symm edge).1)).1 := by
  let outerIso := restrictedPhysicalNormalFormComparison source deletion components localDeletion
  let mapped : Finset
      (componentRestrictionData target deletion.target_wellFormed
        (deletion.selectedComponentSet components)).incidence.MoleculeComponent :=
    inner.map outerIso.exactComponentEquiv.toEmbedding
  let renamedEdge :
      (componentRestrictionData
        (componentRestrictionData target deletion.target_wellFormed
          (deletion.selectedComponentSet components))
        (canonicalComponentRestrictionRealization deletion.target_wellFormed
          (deletion.selectedComponentSet components)).targetWellFormed mapped).incidence.Edge :=
    (outerIso.canonicalComponentRestrictionPhysicalIso inner).dataIso.incidenceIso.edgeEquiv edge
  have hflatten := canonicalComponentRestrictionFlatteningDataIso_edge_source
    deletion.target_wellFormed (deletion.selectedComponentSet components) mapped renamedEdge
  have hinner := canonicalRestrictionPhysicalIso_edge_decode outerIso inner edge
  exact hflatten.trans (congrArg
    (fun named : (componentRestrictionData target deletion.target_wellFormed
        (deletion.selectedComponentSet components)).incidence.Edge =>
      ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (deletion.selectedComponentSet components)).edgeEquiv.symm named).1)
    hinner)

/-- Given an actual source ancestor of the retained inner terminal edge,
the SAME restricted terminal comparison returns its global deletion image.
The premise identifies a concrete forward local-deletion image; it neither
postulates the conclusion nor invents an inverse for the generally
noninjective raw-edge map. -/
theorem restrictedTerminalComponentPhysicalIso_edge_source_of_ancestry
    (sourceEdge : (canonicalComponentRestrictionLabeledMolecule
      source components).data.incidence.Edge)
    (edge : (canonicalComponentRestrictionLabeledMolecule
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      inner).data.incidence.Edge)
    (hancestry :
      ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed inner
        ).edgeEquiv.symm edge).1 = definition57AllODeletionEdgeMap localDeletion sourceEdge) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (restrictedTerminalComponentSet source deletion components localDeletion inner)
      ).edgeEquiv.symm
      ((restrictedTerminalComponentPhysicalIso source deletion components localDeletion inner
        ).dataIso.incidenceIso.edgeEquiv edge)).1 =
      definition57AllODeletionEdgeMap deletion
        ((canonicalComponentRestrictionRealization source.wellFormed components
          ).edgeEquiv.symm sourceEdge).1 := by
  rw [restrictedTerminalComponentPhysicalIso_edge_target, hancestry]
  exact deletion.restrictedNormalFormComparison_source_edge components localDeletion sourceEdge

end AllODeletion

end

end Boltzmann.Molecule
