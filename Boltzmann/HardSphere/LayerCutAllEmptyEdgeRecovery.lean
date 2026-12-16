module

public import Boltzmann.HardSphere.LayerCutAllEmptyRecovery
public import Boltzmann.HardSphere.OriginalAtomFreeEdgeEquiv

/-!
# Every all-empty actual cut owner recovers exactly one original empty edge

Composing the complete actual all-empty owner equivalence with the original
line/end equivalence identifies the entire all-empty branch with ALL actual
original empty edges. The forward map is the original unique bottom end;
its raw owner and empty-end form commute exactly, and the same edge is the
original top end. This is only the all-empty branch of the global edge
carrier, not a recovery of surviving edges or compressed bonds.

Source: Definition 3.1(1b),(2), printed pages 25--26, and the all-empty branch
of the merge (5.87)--(5.88), pages 57--58. No original empty line is omitted.
The original source-exact representative supplies complete occurrence
coverage; no separate edge count, inverse, or atom-free exclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- The complete actual all-empty pushout branch is equivalent to all
original edges of empty-end form, with actual original edge identities. -/
def layerCutAllEmptyLineEquivOriginalEmptyEdge :
    Equation588AllEmptyPushoutLine
        (layerCutExactRegularSequence parameters ell M representative) ≃
      {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd} :=
  (layerCutAllEmptyLineEquivOriginalAtomFreeLine parameters ell M representative).trans
    (originalAtomFreeLineEquivEmptyEdge M.data.incidence M.wellFormed.linePathWellFormed)

/-- The recovered edge is literally the original owner's chosen bottom end. -/
@[simp] theorem layerCutAllEmptyLineEquivOriginalEmptyEdge_val
    (line : Equation588AllEmptyPushoutLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative line).1 =
      (M.wellFormed.lineEndWellFormed.bottomEndOf
        (layerCutPushoutLineEquivOriginalLine parameters ell M representative line.1)).1 := rfl

/-- The edge map preserves the full recovered original raw owner. -/
@[simp] theorem layerCutAllEmptyLineEquivOriginalEmptyEdge_owner
    (line : Equation588AllEmptyPushoutLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.incidence.lineOfEdge
        (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative line).1 =
      layerCutPushoutLineEquivOriginalLine parameters ell M representative line.1 :=
  M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _

/-- The actual recovered original edge has empty-end form. -/
@[simp] theorem layerCutAllEmptyLineEquivOriginalEmptyEdge_form
    (line : Equation588AllEmptyPushoutLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.incidence.edgeForm
        (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative line).1 =
      .emptyEnd :=
  (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative line).2

/-- Its actual original top end is the very same recovered empty edge. -/
@[simp] theorem layerCutAllEmptyLineEquivOriginalEmptyEdge_topEnd
    (line : Equation588AllEmptyPushoutLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    (M.wellFormed.lineEndWellFormed.topEndOf
      (layerCutPushoutLineEquivOriginalLine parameters ell M representative line.1)).1 =
        (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative line).1 :=
  originalAtomFreeLineEquivEmptyEdge_topEnd M.data.incidence
    M.wellFormed.linePathWellFormed
    (layerCutAllEmptyLineEquivOriginalAtomFreeLine parameters ell M representative line)

end

end Boltzmann.HardSphere
