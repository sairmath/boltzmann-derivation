module

public import Boltzmann.Molecule.Section14CanonicalAtomOrder
public import Boltzmann.Molecule.Section14RootedPortRigidity

/-!
# Proposition 14.2: coherent original coordinates in one shape representative

Choose only an isomorphism into a representative of the EXISTING unpointed
shape class. On a rooted connected molecule, the actual atom, line and
port maps commute with every original labeled isomorphism: the choice of
isomorphism disappears by proved carrier rigidity. This supplies literal
coordinate alignment for schedules and ordered branch presentations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

/-- Transport into a supplied equal original shape class. This changes no
quotient and adds no marking to a molecule representative. -/
def LabeledMolecule.section14ShapeIsoTo (M : LabeledMolecule)
    (shapeClass : Quotient labeledMoleculeSetoid) (same : M.section14ShapeClass = shapeClass) :
    LabeledMoleculeIso M.section14Shape shapeClass.out :=
  Classical.choice (Quotient.exact (same.trans (Quotient.out_eq shapeClass).symm))

namespace LabeledMoleculeIso

variable {source target : LabeledMolecule}

/-- The common original shape has the same atom coordinate under every
root-label representative change. -/
theorem section14ShapeIsoTo_atom_map
    (iso : LabeledMoleculeIso source target) (shapeClass : Quotient labeledMoleculeSetoid)
    (sourceSame : source.section14ShapeClass = shapeClass)
    (targetSame : target.section14ShapeClass = shapeClass)
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (atom : source.data.incidence.Atom) :
    (target.section14ShapeIsoTo shapeClass targetSame).dataIso.incidenceIso.atomEquiv
        (iso.dataIso.incidenceIso.atomEquiv atom) =
      (source.section14ShapeIsoTo shapeClass sourceSame).dataIso.incidenceIso.atomEquiv atom :=
  (iso.section14Shape.trans (target.section14ShapeIsoTo shapeClass targetSame)).section14_atomEquiv_independent_of_iso
    (source.section14ShapeIsoTo shapeClass sourceSame) root isRoot connected atom

/-- The common original shape has the same literal particle-line coordinate. -/
theorem section14ShapeIsoTo_line_map
    (iso : LabeledMoleculeIso source target) (shapeClass : Quotient labeledMoleculeSetoid)
    (sourceSame : source.section14ShapeClass = shapeClass)
    (targetSame : target.section14ShapeClass = shapeClass)
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (line : source.data.incidence.Line) :
    (target.section14ShapeIsoTo shapeClass targetSame).dataIso.incidenceIso.lineEquiv
        (iso.dataIso.incidenceIso.lineEquiv line) =
      (source.section14ShapeIsoTo shapeClass sourceSame).dataIso.incidenceIso.lineEquiv line :=
  (iso.section14Shape.trans (target.section14ShapeIsoTo shapeClass targetSame)).section14_lineEquiv_independent_of_iso
    (source.section14ShapeIsoTo shapeClass sourceSame) root isRoot connected line

/-- The common original shape has the same literal ordered-port coordinate. -/
theorem section14ShapeIsoTo_port_map
    (iso : LabeledMoleculeIso source target) (shapeClass : Quotient labeledMoleculeSetoid)
    (sourceSame : source.section14ShapeClass = shapeClass)
    (targetSame : target.section14ShapeClass = shapeClass)
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (port : source.data.incidence.Port) :
    (target.section14ShapeIsoTo shapeClass targetSame).dataIso.incidenceIso.portEquiv
        (iso.dataIso.incidenceIso.portEquiv port) =
      (source.section14ShapeIsoTo shapeClass sourceSame).dataIso.incidenceIso.portEquiv port :=
  (iso.section14Shape.trans (target.section14ShapeIsoTo shapeClass targetSame)).section14_portEquiv_independent_of_iso
    (source.section14ShapeIsoTo shapeClass sourceSame) root isRoot connected port

end LabeledMoleculeIso

end

end Boltzmann.Molecule
