module

public import Boltzmann.Molecule.ActualCreatedCopyTerminalPair
public import Boltzmann.Molecule.ActualCutNativeCopyFactor

/-!
# A born copy product uses each pair's own terminal fixed boundary

This is the measure consumer of the proved actual root-cut creation and
arbitrary-subtree pair transport. The geometric choice is made before all
phases, clocks, dimensions and observables. Different native terminal pairs
may share one original class root; no independence of such roots is added.
The actual complement-copy law equals the product of residual Diracs at
the own terminal fixed values for every complete input tuple. This does not
claim that all non-owner classes arise at the current root cut, nor identify
the remaining contact/radial factors or unrestricted native operators.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOwnCopyProduct

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCreatedCopyTerminalPair ActualCreatedFixedOrigin ActualCreatedEventOrigin
open ActualTerminalStarOrigin ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualCutNativeCopyFactor ActualCutStarVectorSplit ActualClassConditionalMeasure
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutAnchorFree
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutFixedData
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (freeTree : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedTree : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))
  (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)

local notation "tree" => CutTree.cut selection freeTree fixedTree
local notation "B" => BondOnSide data wf selection false edgeClass

/-- The own-pair copy furnished by the actual geometric terminal theorem,
not a choice from a phase-matching or source-support premise. -/
def ownCopy (bond : B) :
    AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass :=
  Classical.choose (fixed_side_bond_terminal_pair data wf selection freeTree fixedTree
    edgeClass bond)

def ownEvent (bond : B) : CreatedEvent tree :=
  Sum.inl ⟨edgeClass, ownCopy data wf selection freeTree fixedTree edgeClass bond⟩

def ownFixedLocation (bond : B) :
    Σ terminal : TerminalComponent tree,
      Definition73FixedEdge (terminalData tree terminal).incidence :=
  createdFixedLocation tree (ownEvent data wf selection freeTree fixedTree edgeClass bond)

variable (d : ℕ)

/-- Independent residual product at each actual native pair's own supplied
terminal fixed value. Empty coordinate sets keep their finite unit product. -/
def terminalOwnCopyProduct
    (fixed : (terminal : TerminalComponent tree) →
      Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence) :
    Measure (B → PhasePoint d) :=
  Measure.pi fun bond : B =>
    let location := ownFixedLocation data wf selection freeTree fixedTree edgeClass bond
    definition814SerialResidualDirac (fixed location.1 location.2)

/-- Arbitrary complete terminal input determines exactly the SAME free
input as the existing tree chart. Its own copied boundaries give the true
original complement fiber, without an ambient AE or extra alignment premise. -/
theorem actualFixedCopyFiber_eq_terminalOwnCopyProduct
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :
    let outer := (terminalMeasurableEquiv freeTree d).symm
      (fun terminal => inputs (Sum.inl terminal))
    actualFixedCopyFiber data wf selection d edgeClass
        (freePhases data wf selection edgeClass d outer) =
      terminalOwnCopyProduct data wf selection freeTree fixedTree edgeClass d
        (terminalFixedParameters tree d originalFixed inputs) := by
  dsimp only
  rw [actualFixedCopyFiber_eq_dirac]
  unfold terminalOwnCopyProduct
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  rw [ActualCutClassProduct.finitePiDirac]
  apply congrArg Measure.dirac
  funext bond
  let anchor := generalCutAnchorFreeStar data wf selection edgeClass
  let located := (terminalStarSigmaEquiv freeTree).symm anchor
  have decoded : terminalStarSigmaEquiv freeTree ⟨located.1, located.2⟩ = anchor :=
    (terminalStarSigmaEquiv freeTree).apply_symm_apply anchor
  have read := (createdEvent_earlier tree
    (ownEvent data wf selection freeTree fixedTree edgeClass bond)).2.2
    d originalFixed inputs
  change terminalFixedParameters tree d originalFixed inputs
      (ownFixedLocation data wf selection freeTree fixedTree edgeClass bond).1
      (ownFixedLocation data wf selection freeTree fixedTree edgeClass bond).2 =
    (inputs (Sum.inl located.1)).1 located.2 at read
  change ((terminalMeasurableEquiv freeTree d).symm
    (fun terminal => inputs (Sum.inl terminal))).1
      (starBlocksOutputEquiv data wf selection true
        (Sum.inr ⟨edgeClass, freeAnchorBond data wf selection edgeClass⟩)) = _
  rw [starBlocksOutputEquiv_freeAnchor]
  calc
    _ = ((terminalMeasurableEquiv freeTree d).symm
        (fun terminal => inputs (Sum.inl terminal))).1
          (terminalStarSigmaEquiv freeTree ⟨located.1, located.2⟩) :=
      congrArg (fun edge => ((terminalMeasurableEquiv freeTree d).symm
        (fun terminal => inputs (Sum.inl terminal))).1 edge) decoded.symm
    _ = (inputs (Sum.inl located.1)).1 located.2 :=
      terminalMeasurableEquiv_symm_phase freeTree d
        (fun terminal => inputs (Sum.inl terminal)) located.1 located.2
    _ = _ := read.symm

/-- SAME joint observable of all these copied coordinates, now at their
own terminal native boundaries; no marginalization or factorized Q. -/
theorem lintegral_actualCopy_terminalOwnCopyProduct
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
    (Q : (B → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ phases, Q phases ∂actualFixedCopyFiber data wf selection d edgeClass
      (freePhases data wf selection edgeClass d
        ((terminalMeasurableEquiv freeTree d).symm
          (fun terminal => inputs (Sum.inl terminal))))) =
      ∫⁻ phases, Q phases
        ∂terminalOwnCopyProduct data wf selection freeTree fixedTree edgeClass d
          (terminalFixedParameters tree d originalFixed inputs) := by
  rw [actualFixedCopyFiber_eq_terminalOwnCopyProduct]

end

end Boltzmann.Molecule.ActualTerminalOwnCopyProduct
