module

public import Boltzmann.Molecule.Section14UncoloredShape

/-!
# Proposition 14.2: an artificial atom order on the original shape classes

Choose a representative in the existing unpointed shape quotient and number
its actual finite atom carrier. Transport that numbering to each original
molecule. Rooted component rigidity makes the numbering independent of the
chosen original isomorphism and natural under representative changes. The
same numbering survives a C/O twist because the entire shape is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace LabeledMolecule

private def shapeIsoTo (M : LabeledMolecule) (shapeClass : Quotient labeledMoleculeSetoid)
    (same : M.section14ShapeClass = shapeClass) : LabeledMoleculeIso M.section14Shape shapeClass.out :=
  Classical.choice (Quotient.exact (same.trans (Quotient.out_eq shapeClass).symm))

private def atomRankAt (M : LabeledMolecule) (shapeClass : Quotient labeledMoleculeSetoid)
    (same : M.section14ShapeClass = shapeClass) (atom : M.data.incidence.Atom) : ℕ :=
  (Fintype.equivFin shapeClass.out.data.incidence.Atom
    ((shapeIsoTo M shapeClass same).dataIso.incidenceIso.atomEquiv atom)).val

/-- An artificial order index obtained solely from the original unpointed
shape shapeClass. It does not use or preserve the nonroot particle labels. -/
def section14AtomRank (M : LabeledMolecule) (atom : M.data.incidence.Atom) : ℕ :=
  atomRankAt M M.section14ShapeClass rfl atom

private theorem atomRankAt_eq (M : LabeledMolecule)
    (shapeClass : Quotient labeledMoleculeSetoid) (same : M.section14ShapeClass = shapeClass)
    (atom : M.data.incidence.Atom) : atomRankAt M shapeClass same atom = M.section14AtomRank atom := by
  subst shapeClass
  rfl

/-- Distinct original atoms have distinct artificial indices. -/
theorem section14AtomRank_injective (M : LabeledMolecule) :
    Function.Injective M.section14AtomRank := by
  intro first second equal
  apply (shapeIsoTo M M.section14ShapeClass rfl).dataIso.incidenceIso.atomEquiv.injective
  apply (Fintype.equivFin _).injective
  exact Fin.ext equal

/-- The complete artificial numbering is unchanged when any C/O tag is
switched; it is thus available on both applications of the twist. -/
theorem section14AtomRank_twist_eq (M : LabeledMolecule)
    (current atom : M.data.incidence.Atom) :
    (M.section14TwistAt current).section14AtomRank atom = M.section14AtomRank atom := by
  rfl

end LabeledMolecule

namespace LabeledMoleculeIso

/-- Every original root-label isomorphism preserves the artificial atom
order on a rooted connected molecule. Rigidity is produced from the actual
root and complete-component condition, not assumed as a map equality. -/
theorem section14AtomRank_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (root : source.data.incidence.Line)
    (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (atom : source.data.incidence.Atom) :
    target.section14AtomRank (iso.dataIso.incidenceIso.atomEquiv atom) =
      source.section14AtomRank atom := by
  let shapeClass := source.section14ShapeClass
  have sourceSame : source.section14ShapeClass = shapeClass := rfl
  have targetSame : target.section14ShapeClass = shapeClass := iso.section14ShapeClass_eq.symm
  let sourceIso := LabeledMolecule.shapeIsoTo source shapeClass sourceSame
  let targetIso := LabeledMolecule.shapeIsoTo target shapeClass targetSame
  have shapeConnected (line : source.section14Shape.data.incidence.Line) :
      HardSphere.definition57ExactComponentOfLine source.section14Shape root =
        HardSphere.definition57ExactComponentOfLine source.section14Shape line := connected line
  have transport := (iso.section14Shape.trans targetIso).section14_atomEquiv_independent_of_iso
    sourceIso root isRoot shapeConnected atom
  have ranks : LabeledMolecule.atomRankAt target shapeClass targetSame
      (iso.dataIso.incidenceIso.atomEquiv atom) =
      LabeledMolecule.atomRankAt source shapeClass sourceSame atom := by
    exact congrArg (fun a => (Fintype.equivFin shapeClass.out.data.incidence.Atom a).val) transport
  simpa only [LabeledMolecule.atomRankAt_eq] using ranks

end LabeledMoleculeIso

end

end Boltzmann.Molecule
