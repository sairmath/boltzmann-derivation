module

public import Boltzmann.Molecule.CanonicalComponentRestrictionFlattening
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Physical labels under actual canonical restriction flattening

The component reconstruction in Proposition 5.16, (5.61)--(5.64), locked
paper pp. 52--53, retains the literal labels of the allocated components.
Both canonical restrictions below inherit labels from their actual source.
The full five-carrier flattening isomorphism therefore preserves every
physical label: its single original-line decoder is exactly the double
decoder of the nested restriction.

The flattened component set is the actual component map constructed in
`canonicalComponentRestrictionFlatteningComponents`.  No label coherence,
alternative component selection or recovery isomorphism is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

/-- Flatten actual nested canonical restrictions while preserving the
inherited physical label of every line, including atom-free lines. -/
def canonicalComponentRestrictionFlatteningPhysicalIso
    (source : LabeledMolecule)
    (outer : Finset source.data.incidence.MoleculeComponent)
    (inner : Finset
      (canonicalComponentRestrictionLabeledMolecule source outer).data.incidence.MoleculeComponent) :
    PhysicalLabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule
        (canonicalComponentRestrictionLabeledMolecule source outer) inner)
      (canonicalComponentRestrictionLabeledMolecule source
        (canonicalComponentRestrictionFlatteningComponents source.wellFormed outer inner)) where
  dataIso := canonicalComponentRestrictionFlatteningDataIso source.wellFormed outer inner
  label_map line := by
    change source.labels
        (((componentRestrictionLineNaming source.data source.wellFormed
          (canonicalComponentRestrictionFlatteningComponents source.wellFormed outer inner)
            ).symm
          ((canonicalComponentRestrictionFlatteningDataIso source.wellFormed outer inner
            ).incidenceIso.lineEquiv line)).1) =
      source.labels
        (((componentRestrictionLineNaming source.data source.wellFormed outer).symm
          ((componentRestrictionLineNaming
            (componentRestrictionData source.data source.wellFormed outer)
            (canonicalComponentRestrictionRealization source.wellFormed outer).targetWellFormed
            inner).symm line).1).1)
    exact congrArg source.labels
      (canonicalComponentRestrictionFlatteningDataIso_line_source
        source.wellFormed outer inner line)

end

end Boltzmann.Molecule.ComponentRestrictionConstruction
