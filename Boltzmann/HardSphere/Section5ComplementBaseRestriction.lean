module

public import Boltzmann.Molecule.DisjointUnionPhysicalCanonicalRecovery
public import Boltzmann.Molecule.ComponentRestrictionTargetIso
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# The literal retained summand as an actual restriction of its glued base

Postcompose the existing canonical restriction by the existing complete
summand isomorphism. The result has the ORIGINAL left molecule as target,
with original edge and line decoders equal to the coproduct injections.
This lets the physical Penrose extension theorem use the retained forest
directly when constructing the complement fiber in (5.30).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable (left right : LabeledMolecule)
  (bounds : left.data.layers.bounds = right.data.layers.bounds)
  (disjoint : Disjoint left.labels.labelSet right.labels.labelSet)

/-- An actual restriction whose target is exactly the original left molecule. -/
def disjointUnionLeftPhysicalRestriction :
    ComponentRestrictionRealization
      (LabeledMolecule.disjointUnion left right bounds disjoint).data left.data
      (MoleculeData.disjointUnionDataLeftComponents left.data right.data bounds) :=
  (canonicalComponentRestrictionRealization
    (LabeledMolecule.disjointUnion left right bounds disjoint).wellFormed
    (MoleculeData.disjointUnionDataLeftComponents left.data right.data bounds)).mapTargetIso
      (LabeledMolecule.disjointUnionLeftCanonicalRestrictionPhysicalIso left right bounds disjoint).dataIso.symm
      left.wellFormed

/-- Every decoded retained edge is literally its original left injection. -/
theorem disjointUnionLeftPhysicalRestriction_edge_source
    (edge : left.data.incidence.Edge) :
    ((disjointUnionLeftPhysicalRestriction left right bounds disjoint).edgeEquiv.symm edge).1 =
      RawIncidence.inlEdge left.data.incidence right.data.incidence edge := by
  change ((componentRestrictionEdgeNaming
    (MoleculeData.disjointUnionData left.data right.data bounds)
    (MoleculeData.disjointUnionDataLeftComponents left.data right.data bounds)).symm
      ((componentRestrictionEdgeNaming
        (MoleculeData.disjointUnionData left.data right.data bounds)
        (MoleculeData.disjointUnionDataLeftComponents left.data right.data bounds))
          (MoleculeData.disjointUnionLeftRestrictionEdgeEquiv left.data right.data bounds edge))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Every decoded retained line is literally its original left injection. -/
theorem disjointUnionLeftPhysicalRestriction_line_source
    (line : left.data.incidence.Line) :
    ((disjointUnionLeftPhysicalRestriction left right bounds disjoint).lineEquiv.symm line).1 =
      RawIncidence.inlLine left.data.incidence right.data.incidence line :=
  LabeledMolecule.disjointUnionLeftCanonicalRestrictionPhysicalIso_line_source left right bounds disjoint line

/-- Original physical labels commute with the actual restriction map. -/
theorem disjointUnionLeftPhysicalRestriction_labels
    (line : ComponentRestrictionLine
      (LabeledMolecule.disjointUnion left right bounds disjoint).data
      (LabeledMolecule.disjointUnion left right bounds disjoint).wellFormed.lineEndWellFormed
      (MoleculeData.disjointUnionDataLeftComponents left.data right.data bounds)) :
    left.labels ((disjointUnionLeftPhysicalRestriction left right bounds disjoint).lineEquiv line) =
      (LabeledMolecule.disjointUnion left right bounds disjoint).labels line.1 := by
  let restriction := disjointUnionLeftPhysicalRestriction left right bounds disjoint
  have read := disjointUnionLeftPhysicalRestriction_line_source left right bounds disjoint (restriction.lineEquiv line)
  rw [Equiv.symm_apply_apply] at read
  rw [read, LabeledMolecule.disjointUnion_label_inl]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
