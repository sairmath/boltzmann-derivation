module

public import Boltzmann.Molecule.CanonicalComponentRestrictionFlattening

/-!
# Literal edge and bottom-end readers for the existing flattening isomorphism

The already constructed full flattening isomorphism uses the actual double
carrier decoder followed by the final canonical naming. Its raw-edge reader
therefore follows from that naming's inverse law. No new isomorphism is
constructed, and no private declaration from the implementation module is
referenced by name. The bottom-end reader follows from the genuine end-to-edge
laws, retaining the entire original bottom-end identity.

These are carrier statements for arbitrary complete-component selections,
including empty selections and atom-free lines. They introduce no label,
deletion-coherence, or dynamics premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction

noncomputable section

private theorem restrictionBottomEnd_decode_edge
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (endEdge : target.incidence.BottomEnd) :
    (restriction.bottomEndEquiv.symm endEdge).1.1 =
      (restriction.edgeEquiv.symm endEdge.1).1 := by
  have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm endEdge)
  rw [restriction.bottomEndEquiv.apply_symm_apply] at mapped
  have decoded := congrArg (fun edge => (restriction.edgeEquiv.symm edge).1) mapped
  simpa only [Equiv.symm_apply_apply] using decoded.symm

namespace ComponentRestrictionConstruction

variable {source : MoleculeData} (hsource : source.WellFormed)
    (outer : Finset source.incidence.MoleculeComponent)
    (inner : Finset
      (componentRestrictionData source hsource outer).incidence.MoleculeComponent)

/-- The edge of the EXISTING full flattening isomorphism decodes to exactly
the same original raw edge as the two consecutive canonical restrictions. -/
theorem canonicalComponentRestrictionFlatteningDataIso_edge_source
    (edge : (componentRestrictionData (componentRestrictionData source hsource outer)
      (canonicalComponentRestrictionRealization hsource outer).targetWellFormed inner
        ).incidence.Edge) :
    ((canonicalComponentRestrictionRealization hsource
        (canonicalComponentRestrictionFlatteningComponents hsource outer inner)).edgeEquiv.symm
      ((canonicalComponentRestrictionFlatteningDataIso hsource outer inner
        ).incidenceIso.edgeEquiv edge)).1 =
      ((canonicalComponentRestrictionRealization hsource outer).edgeEquiv.symm
        ((canonicalComponentRestrictionRealization
          (canonicalComponentRestrictionRealization hsource outer).targetWellFormed inner
            ).edgeEquiv.symm edge).1).1 := by
  exact congrArg
    (fun selected : ComponentRestrictionEdge source
      (canonicalComponentRestrictionFlatteningComponents hsource outer inner) => selected.1)
    ((canonicalComponentRestrictionRealization hsource
      (canonicalComponentRestrictionFlatteningComponents hsource outer inner)
        ).edgeEquiv.symm_apply_apply _)

/-- The induced bottom-end map of the SAME full flattening isomorphism has
the literal double-decoder reader, as an equality of actual original ends. -/
theorem canonicalComponentRestrictionFlatteningDataIso_bottomEnd_source
    (endEdge : (componentRestrictionData (componentRestrictionData source hsource outer)
      (canonicalComponentRestrictionRealization hsource outer).targetWellFormed inner
        ).incidence.BottomEnd) :
    ((canonicalComponentRestrictionRealization hsource
        (canonicalComponentRestrictionFlatteningComponents hsource outer inner)).bottomEndEquiv.symm
      ((canonicalComponentRestrictionFlatteningDataIso hsource outer inner
        ).incidenceIso.bottomEndEquiv endEdge)).1 =
      ((canonicalComponentRestrictionRealization hsource outer).bottomEndEquiv.symm
        ((canonicalComponentRestrictionRealization
          (canonicalComponentRestrictionRealization hsource outer).targetWellFormed inner
            ).bottomEndEquiv.symm endEdge).1).1 := by
  apply Subtype.ext
  rw [restrictionBottomEnd_decode_edge, RawIncidenceIso.coe_bottomEndEquiv,
    canonicalComponentRestrictionFlatteningDataIso_edge_source,
    restrictionBottomEnd_decode_edge, restrictionBottomEnd_decode_edge]

end ComponentRestrictionConstruction

end

end Boltzmann.Molecule
