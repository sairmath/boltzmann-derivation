module

public import Boltzmann.Molecule.ActualSmallTerminalThree
public import Boltzmann.Molecule.ActualBottomJointSelectedRemainder

/-!
# The actual selected terminal inside the normal-C fixed branch

The fixed child has its genuine unique original atom and no empty edges.
The existing terminal atom partition chooses its owner in ANY actual fixed
cut tree. Port-preserving geometry proves that this owner is whole-three;
conversely every whole-three terminal is this same owner. No terminal or
terminal-shape certificate is supplied to the actual joint source consumer.

The full original/free Q, copiedBottom, unchanged before/rest native word,
one C angle and SAME selected O witnesses are inherited from the actual
source theorem. This constructs the complete selected SET in this fixed
branch, not a mixed-tree or general paper-selected-set coverage theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomSelectedTerminalProducer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualSmallTerminalThree
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalCNativeAngular
open ActualNormalCFreeReadback ActualNormalThreeAngularChart
open ActualTerminalExecutionOrder RetainedFixedBottomDisintegration
open ActualNativeFreeSpine ActualSelectedFreeSpineAngular ActualSelectedSpineNormalization
open ActualGeneralFreeFullness ActualBottomJointSelectedRemainder
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "Free" => MoleculeData.incidence A
local notation "freeWF" => generalCutOutputData_wellFormed source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false

/-- Literal terminal ownership, chosen before all analytic inputs. -/
def actualTerminal (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (tree : CutTree B fixedWF) : TerminalComponent tree :=
  terminalOfOriginalAtom tree (nativeAtom source wf site shape)

theorem actualTerminal_pieceIsThree
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (tree : CutTree B fixedWF) :
    (terminalData tree (actualTerminal source wf site shape tree)).incidence.PieceIsThree
      Finset.univ Finset.univ :=
  terminalOfOriginalAtom_pieceIsThree tree shape (fixed_noEmpty source wf site)
    (nativeAtom source wf site shape)

/-- The selected whole-three SET in this actual fixed tree is a singleton.
All other complete components stay in the native execution word. -/
theorem wholeThree_iff_eq_actualTerminal
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (tree : CutTree B fixedWF) (terminal : TerminalComponent tree) :
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ ↔
      terminal = actualTerminal source wf site shape tree := by
  constructor
  · rintro ⟨atom, _allAtoms, _degree⟩
    have same : terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ =
        nativeAtom source wf site shape :=
      fixed_onlyAtom source wf site shape (nativeAtom source wf site shape) _
    have owner := terminalOfOriginalAtom_sigma tree terminal atom
    rw [same] at owner
    exact owner.symm
  · rintro rfl
    exact actualTerminal_pieceIsThree source wf site shape tree

/-- Actual construction removes the old caller-chosen terminal/wholeThree
premises while retaining the SAME joint input and native remainder. -/
theorem exists_original_joint_eq_actual_selected_remainder
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF)
    {treeA : CutTree A freeWF} {spineA : FreeSpine treeA} (maskA : Mask spineA) :
    let terminal := actualTerminal source wf site shape tree
    ∃ one : (terminalData tree terminal).incidence.atomCount = 1,
      let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
        (Fin.cast one.symm (0 : Fin 1))
      ∃ chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
        ∃ bottom_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          (terminalData tree terminal).incidence.IsBottomEnd edge ↔
            edge = (chosen atom).bottomEdgeAtSlot 0 ∨ edge = (chosen atom).bottomEdgeAtSlot 1,
        ∃ fixed_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
            edge = (chosen atom).bottomEdgeAtSlot 0,
        ∃ before rest : List (TerminalComponent tree),
          terminalExecutionOrder tree = before ++ terminal :: rest ∧
          ∃ (choicesA : Choices maskA) (orientationsA : Orientations maskA),
          IncomingWitness maskA choicesA orientationsA ∧
          ∀ (originalSchedule : (M).Definition73AtomLinearization)
            (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
            (d : ℕ) (_hd : 0 < d) (epsilon : ℝ) (_he : 0 < epsilon)
            (initialInputs : (part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence)
            (Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
              Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞), Measurable Q →
          let first : FixedBottomEdge (terminalData tree terminal).incidence :=
            ⟨⟨(chosen atom).bottomEdgeAtSlot 0,
              (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
            (∫⁻ original, Q (actualFreeReader source wf site original, original)
              ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
            ∫⁻ thetaC, ∫⁻ thetaO,
              normalizedPairing maskA choicesA
                (generalCutOutput_free_isFull source wf S full) d epsilon thetaO
                (selectedBottomRemainder source wf site full kind shape schedule last presentations
                  tree terminal one chosen first before rest epsilon initialInputs Q thetaC)
              ∂selectedAngleMeasure maskA d ∂angularMeasure d :=
  exists_original_joint_eq_selected_remainder source wf site full kind shape
    schedule last presentations tree (actualTerminal source wf site shape tree)
    (actualTerminal_pieceIsThree source wf site shape tree) maskA

end

end Boltzmann.Molecule.ActualBottomSelectedTerminalProducer
