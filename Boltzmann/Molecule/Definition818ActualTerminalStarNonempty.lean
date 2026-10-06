module

public import Boltzmann.Molecule.Definition818ActualTerminalStarOrigin
public import Boltzmann.Molecule.Definition812GeneralCutStarEmptyPreservation
public import Boltzmann.Molecule.Definition812GeneralCutAnchorFree

/-!
# Actual terminal star labels preserve empty versus nonempty edges

Exact actual-carrier construction. The literal singleton-component edge decoder at a
leaf preserves forms. At each actual cut, the star phase-label equivalence
preserves precisely the empty/nonempty distinction. Tree induction therefore
retains every isolated empty edge and reflects nonemptiness at each actual
terminal coordinate. No full bond/free form preservation is asserted.

The endpoint-complete actual free anchor is nonempty because its SAME
original label is the constructed affected original bond. This includes
the singleton-lowest incoming-bond branch, without identifying that choice
with a printed external bottom edge. Fixed-origin induction, source laws
and singular measures are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalStarNonempty

open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualComponentCarrierPartition ActualTerminalStarOrigin
open GeneralCutStarEmptyPreservation ComponentRestrictionConstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutAnchorFree
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutAnchors

noncomputable section

/-- An actual terminal integrated edge is empty exactly when its exact
original star label is empty, for every actual complete component. -/
theorem terminalStarSigmaEquiv_emptyEnd_iff
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ (terminal : TerminalComponent tree)
      (edge : Definition73StarEdge (terminalData tree terminal).incidence),
      (terminalData tree terminal).incidence.edgeForm edge.val = .emptyEnd ↔
        data.incidence.edgeForm (terminalStarSigmaEquiv tree ⟨terminal, edge⟩).val = .emptyEnd := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal edge
      change (componentRestrictionData data wellFormed {terminal}).incidence.edgeForm edge.val =
          .emptyEnd ↔
        data.incidence.edgeForm (edgeSigmaEquiv data wellFormed ⟨terminal, edge.val⟩) = .emptyEnd
      rw [edgeSigmaEquiv_form]
      rfl
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal edge
      cases terminal with
      | inl terminal =>
          rw [terminalStarSigmaEquiv_inl]
          exact (ihFree terminal edge).trans
            (generalCutOutputOriginalStarSumEquiv_emptyEnd_iff data wellFormed selection
              (Sum.inl (terminalStarSigmaEquiv free ⟨terminal, edge⟩)))
      | inr terminal =>
          rw [terminalStarSigmaEquiv_inr]
          exact (ihFixed terminal edge).trans
            (generalCutOutputOriginalStarSumEquiv_emptyEnd_iff data wellFormed selection
              (Sum.inr (terminalStarSigmaEquiv fixed ⟨terminal, edge⟩)))

/-- Nonemptiness follows the SAME exact terminal/original edge witness,
in both directions, without excluding atom-free or empty-edge components. -/
theorem terminalStarSigmaEquiv_ne_emptyEnd_iff
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (terminal : TerminalComponent tree)
    (edge : Definition73StarEdge (terminalData tree terminal).incidence) :
    (terminalData tree terminal).incidence.edgeForm edge.val ≠ .emptyEnd ↔
      data.incidence.edgeForm (terminalStarSigmaEquiv tree ⟨terminal, edge⟩).val ≠ .emptyEnd :=
  not_congr (terminalStarSigmaEquiv_emptyEnd_iff tree terminal edge)

/-- The constructed free-output anchor cannot be an isolated empty edge:
its exact original phase label is the actual affected original anchor bond. -/
theorem generalCutAnchorFreeStar_ne_emptyEnd
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection) :
    (generalCutOutputData data wellFormed selection true).incidence.edgeForm
      (generalCutAnchorFreeStar data wellFormed selection edgeClass).val ≠ .emptyEnd := by
  apply (generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff data wellFormed selection
    (Sum.inl (generalCutAnchorFreeStar data wellFormed selection edgeClass))).mpr
  rw [generalCutAnchorFreeStar_original_label]
  have originalBond : data.incidence.edgeForm
      (affectedAnchorBond wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection edgeClass).val.val = .bond :=
    (affectedAnchorBond wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection edgeClass).val.property
  rw [originalBond]
  intro impossible
  cases impossible

end

end Boltzmann.Molecule.ActualTerminalStarNonempty
