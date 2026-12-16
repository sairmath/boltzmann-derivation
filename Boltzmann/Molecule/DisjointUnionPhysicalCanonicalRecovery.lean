module

public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Physical canonical recovery of either literal disjoint-union summand

Definitions 3.11 and 3.13, printed p. 29, supply component/recollision
context; Proposition 5.16, printed pp. 52--53, motivates the actual
complete-component recovery in inverse assembly. The existing binary
recovery transports every raw
carrier, incidence, layer and unordered initial-link endpoint.  Here its
literal physical label square is proved for arbitrary disjoint labeled
summands, making the complete physical recovery available for subsequent
nested restriction transport.  Decoded line identities are the actual
coproduct injections, including atom-free lines and empty summands.

No exact-F, connectivity, root or count premise is added.  This binary
recovery alone does not identify an arbitrary iterated canonical decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction

noncomputable section

namespace LabeledMolecule

/-- The actual canonical left-component restriction recovers every datum
and every physical label of the original left summand. -/
def disjointUnionLeftCanonicalRestrictionPhysicalIso
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    PhysicalLabeledMoleculeIso left
      (canonicalComponentRestrictionLabeledMolecule
        (disjointUnion left right boundsEq labelDisjoint)
        (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)) where
  dataIso := MoleculeData.disjointUnionLeftCanonicalRestrictionDataIso
    left.data right.data boundsEq left.wellFormed right.wellFormed
  label_map line := by
    change (canonicalComponentRestrictionLabeledMolecule
      (disjointUnion left right boundsEq labelDisjoint)
      (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)).labels
      ((MoleculeData.disjointUnionLeftRestrictionIncidenceIso
        left.data right.data boundsEq left.wellFormed right.wellFormed
        ).lineEquiv line) = left.labels line
    rw [MoleculeData.disjointUnionLeftRestrictionIncidenceIso_lineEquiv,
      componentRestrictionLabeledMolecule_labels_naming]
    exact disjointUnion_label_inl left right boundsEq labelDisjoint line

/-- The actual canonical right-component restriction recovers every datum
and every physical label of the original right summand. -/
def disjointUnionRightCanonicalRestrictionPhysicalIso
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    PhysicalLabeledMoleculeIso right
      (canonicalComponentRestrictionLabeledMolecule
        (disjointUnion left right boundsEq labelDisjoint)
        (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)) where
  dataIso := MoleculeData.disjointUnionRightCanonicalRestrictionDataIso
    left.data right.data boundsEq left.wellFormed right.wellFormed
  label_map line := by
    change (canonicalComponentRestrictionLabeledMolecule
      (disjointUnion left right boundsEq labelDisjoint)
      (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)).labels
      ((MoleculeData.disjointUnionRightRestrictionIncidenceIso
        left.data right.data boundsEq left.wellFormed right.wellFormed
        ).lineEquiv line) = right.labels line
    rw [MoleculeData.disjointUnionRightRestrictionIncidenceIso_lineEquiv,
      componentRestrictionLabeledMolecule_labels_naming]
    exact disjointUnion_label_inr left right boundsEq labelDisjoint line

/-- The left physical recovery decodes to the literal left line injection. -/
theorem disjointUnionLeftCanonicalRestrictionPhysicalIso_line_source
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : left.data.incidence.Line) :
    ((componentRestrictionLineNaming
      (disjointUnion left right boundsEq labelDisjoint).data
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)).symm
      ((disjointUnionLeftCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      RawIncidence.inlLine left.data.incidence right.data.incidence line :=
  MoleculeData.disjointUnionLeftRestrictionIncidenceIso_lineEquiv_source
    left.data right.data boundsEq left.wellFormed right.wellFormed line

/-- The right physical recovery decodes to the literal right line injection. -/
theorem disjointUnionRightCanonicalRestrictionPhysicalIso_line_source
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : right.data.incidence.Line) :
    ((componentRestrictionLineNaming
      (disjointUnion left right boundsEq labelDisjoint).data
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)).symm
      ((disjointUnionRightCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      RawIncidence.inrLine left.data.incidence right.data.incidence line :=
  MoleculeData.disjointUnionRightRestrictionIncidenceIso_lineEquiv_source
    left.data right.data boundsEq left.wellFormed right.wellFormed line

end LabeledMolecule

end

end Boltzmann.Molecule
