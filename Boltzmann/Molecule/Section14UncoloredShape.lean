module

public import Boltzmann.Molecule.Section14RootedRigidity

/-!
# Proposition 14.2: the unchanged original shape beneath the C/O labels

Forget only atom kinds by assigning C to every original atom. All five
finite identity carriers, every edge/port/particle line, all layer data,
initial links and particle labels remain literal. The complete path and
well-formedness certificates are rebuilt. This operation respects original
root-label isomorphisms and defines a shape class in the EXISTING labeled
molecule quotient. Twisting an original atom does not change this shape.

The shape class is the common reference for a kind-independent artificial
ordering. No pointed molecule quotient, extra labeling convention, modified
sum multiplicity, selector or class-sum cancellation is introduced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidence

/-- Only the C/O tags are forgotten; the original incidence stays literal. -/
abbrev section14Shape (M : RawIncidence) : RawIncidence :=
  { M with atomKind := fun _ => .C }

private def shapeTraversal {M : RawIncidence} {bottom top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal bottom atom top) :
    M.section14Shape.LineTraversal bottom atom top :=
  match walk with
  | .finish serial => .finish serial
  | .step serial parent rest => .step serial parent (shapeTraversal rest)

private theorem shapeTraversal_edges {M : RawIncidence} {bottom top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal bottom atom top) : (shapeTraversal walk).edges = walk.edges := by
  induction walk with
  | finish => rfl
  | step _ _ _ ih => exact congrArg (List.cons _) ih

private theorem shapeTraversal_atoms {M : RawIncidence} {bottom top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal bottom atom top) : (shapeTraversal walk).atoms = walk.atoms := by
  induction walk with
  | finish => rfl
  | step _ _ _ ih => exact congrArg (List.cons _) ih

/-- Rebuild the original line traversals with exactly the same edge and
atom lists. The shape does not assume a replacement path certificate. -/
theorem section14Shape_linePath (M : RawIncidence) (path : M.LinePathWellFormed) :
    M.section14Shape.LinePathWellFormed := by
  let ends : M.section14Shape.LineEndWellFormed :=
    ⟨path.lineEnds.bottomEnd_card, path.lineEnds.topEnd_card⟩
  refine
    { bondOrientation := ⟨path.bondOrientation.bottomPort_card, path.bondOrientation.topPort_card⟩
      nonemptyEndArity := path.nonemptyEndArity
      emptyEndArity := path.emptyEndArity
      lineEnds := ends
      formsPath := ?_ }
  intro line
  have original := path.formsPath line
  have bottom : (ends.bottomEndOf line).1 = (path.lineEnds.bottomEndOf line).1 := rfl
  have top : (ends.topEndOf line).1 = (path.lineEnds.topEndOf line).1 := rfl
  unfold FormsOrientedLinePath at original ⊢
  rw [bottom, top]
  rcases original with empty | ⟨bottomNonempty, topNonempty, atom, walk, edges, atoms, fiber⟩
  · exact Or.inl empty
  · exact Or.inr ⟨bottomNonempty, topNonempty, atom, shapeTraversal walk,
      (shapeTraversal_edges walk).symm ▸ edges,
      (shapeTraversal_atoms walk).symm ▸ atoms,
      (congrArg List.toFinset (shapeTraversal_edges walk)).trans fiber⟩

end RawIncidence

namespace MoleculeData

/-- Preserve the exact original layer and initial-link records. -/
def section14Shape (data : MoleculeData) : MoleculeData where
  incidence := data.incidence.section14Shape
  layers := ⟨data.layers.bounds, data.layers.atomLayer, data.layers.startLayer, data.layers.finishLayer⟩
  links := ⟨data.links.linkEnds⟩

/-- Every original Definition 3.1 field is produced after forgetting kinds. -/
theorem section14Shape_wellFormed (data : MoleculeData) (wellFormed : data.WellFormed) :
    data.section14Shape.WellFormed where
  linePathWellFormed := data.incidence.section14Shape_linePath wellFormed.linePathWellFormed
  atomsHaveTwoTopPorts := wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := wellFormed.parentAcyclic
  layerWellFormed := ⟨wellFormed.layerWellFormed.parentLayersMonotone,
    wellFormed.layerWellFormed.atomsWithinLifespans⟩
  initialLinkWellFormed := ⟨wellFormed.initialLinkWellFormed.linkEnds_injective,
    wellFormed.initialLinkWellFormed.ellLo_eq_one,
    wellFormed.initialLinkWellFormed.endpoints_start_at_one⟩

end MoleculeData

namespace LabeledMolecule

/-- The original labeled shape is again an actual well-formed molecule. -/
def section14Shape (M : LabeledMolecule) : LabeledMolecule where
  data := M.data.section14Shape
  wellFormed := M.data.section14Shape_wellFormed M.wellFormed
  labels := ⟨M.labels.toEmbedding⟩

/-- The complete shape, including labels and layers, is unaffected by a twist. -/
theorem section14Shape_twist_eq (M : LabeledMolecule) (current : M.data.incidence.Atom) :
    (M.section14TwistAt current).section14Shape = M.section14Shape := by
  rfl

/-- Shape classes use the original Definition 3.3 quotient. -/
def section14ShapeClass (M : LabeledMolecule) : Quotient labeledMoleculeSetoid :=
  Quotient.mk labeledMoleculeSetoid M.section14Shape

/-- The source and its actual C/O twist share the same unpointed shape class. -/
theorem section14ShapeClass_twist_eq (M : LabeledMolecule) (current : M.data.incidence.Atom) :
    (M.section14TwistAt current).section14ShapeClass = M.section14ShapeClass := by
  rw [section14ShapeClass, section14Shape_twist_eq]
  rfl

end LabeledMolecule

namespace LabeledMoleculeIso

/-- The same five carrier maps and original root labels identify shapes. -/
def section14Shape {source target : LabeledMolecule} (iso : LabeledMoleculeIso source target) :
    LabeledMoleculeIso source.section14Shape target.section14Shape where
  dataIso :=
    { incidenceIso :=
        { atomEquiv := iso.dataIso.incidenceIso.atomEquiv
          edgeEquiv := iso.dataIso.incidenceIso.edgeEquiv
          portEquiv := iso.dataIso.incidenceIso.portEquiv
          lineEquiv := iso.dataIso.incidenceIso.lineEquiv
          linkEquiv := iso.dataIso.incidenceIso.linkEquiv
          atomKind_map := fun _ => rfl
          edgeForm_map := iso.dataIso.incidenceIso.edgeForm_map
          portEdge_map := iso.dataIso.incidenceIso.portEdge_map
          portAtom_map := iso.dataIso.incidenceIso.portAtom_map
          portSide_map := iso.dataIso.incidenceIso.portSide_map
          lineOfEdge_map := iso.dataIso.incidenceIso.lineOfEdge_map }
      bounds_eq := iso.dataIso.bounds_eq
      atomLayer_map := iso.dataIso.atomLayer_map
      startLayer_map := iso.dataIso.startLayer_map
      finishLayer_map := iso.dataIso.finishLayer_map
      linkEnds_map := iso.dataIso.linkEnds_map }
  rootLabel_map := iso.rootLabel_map

/-- The common shape class is independent of the original representative. -/
theorem section14ShapeClass_eq {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    source.section14ShapeClass = target.section14ShapeClass :=
  Quotient.sound ⟨iso.section14Shape⟩

end LabeledMoleculeIso

end

end Boltzmann.Molecule
