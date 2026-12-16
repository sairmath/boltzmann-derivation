module

public import Boltzmann.Molecule.ActualCutCreatedSimplePair
public import Boltzmann.Molecule.ActualTerminalRetainedSimplePair
public import Boltzmann.Molecule.Definition818ActualCreatedEventOrigin

/-!
# An actual fixed-side copied STAR follows its own creation event

For a specified original affected bond allocated to the fixed output of
this cut, the local producer constructs its genuine O simple pair and its
actual new fixed copy. Retained-pair induction transports both literal
edges through an arbitrary fixed subtree to one native terminal O-class.
The existing CreatedEvent is exactly the current cut / original class /
copy triple; its fixed location is that same terminal fixed edge.

The terminal STAR still decodes the SAME original bond. Its paired fixed
boundary reads the actual anchor of the SAME free subtree, strictly earlier
in the existing terminal order, for every original fixed tuple and every
complete terminal input. This is a concrete local producer for subsequent
selected-spine induction, not arbitrary-owner coverage or a measure law.
No source, class-alignment, terminal-coverage or preservation premise is
introduced. Uncompiled scratch; root owns compilation and promotion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCreatedCopyTerminalPair

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutCreatedSimplePair ActualTerminalRetainedSimplePair
open ActualTerminalFreeBirth ActualTerminalRetainedFixed ActualTerminalStarOrigin
open ActualCreatedFixedOrigin ActualCreatedEventOrigin ActualTerminalBoundaryCausality
open ActualCutStarVectorSplit
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutFixedData GeneralCutStarData

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (freeTree : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedTree : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

local notation "tree" => CutTree.cut selection freeTree fixedTree
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- A specified fixed-side original bond has an actual current creation
event whose literal retained fixed location is paired with the terminal
STAR carrying that SAME original bond. The earlier free phase is the
existing actual anchor, uniformly over all original fixed/input tuples. -/
theorem fixed_side_bond_terminal_pair
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (bond : BondOnSide data wf selection false edgeClass) :
    let star := starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)
    let anchor := (terminalStarSigmaEquiv freeTree).symm
      (generalCutAnchorFreeStar data wf selection edgeClass)
    ∃ (copy : AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass)
      (terminal : TerminalComponent fixedTree)
      (terminalAtom : (terminalData fixedTree terminal).incidence.Atom)
      (terminalFree : {edge : (terminalData fixedTree terminal).incidence.Edge //
        (terminalData fixedTree terminal).incidence.edgeForm edge = .nonemptyEnd .free})
      (terminalFixed : Definition73FixedEdge (terminalData fixedTree terminal).incidence),
      let terminalStar : Definition73StarEdge (terminalData fixedTree terminal).incidence :=
        ⟨terminalFree.val, ((terminalData fixedTree terminal).incidence.mem_starEdges _).mpr
          (Or.inr (Or.inl terminalFree.property))⟩
      (terminalStarSigmaEquiv fixedTree).symm star = ⟨terminal, terminalStar⟩ ∧
      createdFixedLocation tree (Sum.inl ⟨edgeClass, copy⟩) =
        ⟨Sum.inr terminal, terminalFixed⟩ ∧
      terminalStarSigmaEquiv tree ⟨Sum.inr terminal, terminalStar⟩ =
        originalStarBlockEquiv wf.linePathWellFormed selection
          (Sum.inr ⟨edgeClass, bond.val⟩) ∧
      (terminalData fixedTree terminal).incidence.atomKind terminalAtom = .O ∧
      (terminalData fixedTree terminal).incidence.SimplePairAt
        terminalAtom terminalFixed.val terminalFree.val ∧
      (terminalData fixedTree terminal).incidence.SameMaximalOvSegment
        terminalFixed.val terminalFree.val ∧
      terminalEquivFin tree (Sum.inl anchor.1) < terminalEquivFin tree (Sum.inr terminal) ∧
      ((terminalData freeTree anchor.1).incidence.edgeForm anchor.2.val = .bond ∨
        (terminalData freeTree anchor.1).incidence.edgeForm anchor.2.val = .nonemptyEnd .free) ∧
      ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (inputs : (part : TerminalComponent tree) →
          Definition73RealAssociatedVariables d (terminalData tree part).incidence),
        terminalFixedParameters tree d originalFixed inputs
          (Sum.inr terminal) terminalFixed = (inputs (Sum.inl anchor.1)).1 anchor.2 := by
  dsimp only
  let star := starBlocksOutputEquiv data wf selection false (Sum.inr ⟨edgeClass, bond⟩)
  obtain ⟨copy, atom, kind, pair⟩ :=
    fixed_side_bond_has_created_simple_pair data wf selection edgeClass bond
  let originalFree : {edge : (Out).Edge // (Out).edgeForm edge = .nonemptyEnd .free} :=
    ⟨star.val, pair.2.1⟩
  obtain ⟨terminal, terminalAtom, terminalFree, terminalFixed,
    freeRoute, fixedRoute, terminalKind, terminalPair, sameClass⟩ :=
      terminal_retained_simple_pair fixedTree atom kind originalFree
        (createdFixedOutput data wf selection edgeClass copy) pair
  let terminalStar : Definition73StarEdge (terminalData fixedTree terminal).incidence :=
    ⟨terminalFree.val, ((terminalData fixedTree terminal).incidence.mem_starEdges _).mpr
      (Or.inr (Or.inl terminalFree.property))⟩
  have exactStarRoute : (terminalStarSigmaEquiv fixedTree).symm star =
      ⟨terminal, terminalStar⟩ := by
    exact freeRoute
  have childRead : terminalStarSigmaEquiv fixedTree ⟨terminal, terminalStar⟩ = star := by
    rw [← exactStarRoute, Equiv.apply_symm_apply]
  have eventLocation : createdFixedLocation tree (Sum.inl ⟨edgeClass, copy⟩) =
      ⟨Sum.inr terminal, terminalFixed⟩ := by
    change (⟨Sum.inr (terminalRetainedFixed fixedTree
      (createdFixedOutput data wf selection edgeClass copy)).1,
      (terminalRetainedFixed fixedTree
        (createdFixedOutput data wf selection edgeClass copy)).2⟩ :
      Σ part : TerminalComponent tree,
        Definition73FixedEdge (terminalData tree part).incidence) = _
    rw [fixedRoute]
  have earlier := specified_created_copy_earlier data wf selection freeTree fixedTree edgeClass copy
  dsimp only at earlier
  rw [fixedRoute] at earlier
  refine ⟨copy, terminal, terminalAtom, terminalFree, terminalFixed,
    exactStarRoute, eventLocation, ?_, terminalKind, terminalPair, sameClass,
    earlier.1, earlier.2.1, earlier.2.2⟩
  rw [terminalStarSigmaEquiv_inr, childRead]
  exact outputOriginalStar_bond data wf selection false edgeClass bond

end

end Boltzmann.Molecule.ActualCreatedCopyTerminalPair
