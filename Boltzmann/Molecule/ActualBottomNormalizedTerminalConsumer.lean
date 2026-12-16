module

public import Boltzmann.Molecule.NormalizedTerminalUpdateIntegral
public import Boltzmann.Molecule.ActualBottomCFlatTerminalConsumer
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# The literal bottom-C input consumes its own normalized terminal operators

The original factor splits into the actual free factor and the fixed-child
factor. The latter is distributed over the EXISTING complete terminal word
using the proved actual terminal partition. Every normalized kernel retains
the SAME current copied boundary, full continuation and signed clocks.
No factor is canceled or normalized to mass one. This is the actual literal
consumer for the selected angular substitution in (9.65)--(9.66), not the
general mixed operation sequence or the later weight/volume estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomNormalizedTerminalConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalThreeAngularChart
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalExecutionOrder FiniteDependentUpdateIntegral
open RetainedBottomTerminalLocalLaws NormalizedTerminalUpdateIntegral
open NonfullFixedCoordinateTransfer RetainedBottomStarFiber
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false

private theorem fixed_end_isBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    ∀ edge : (Fixed).Edge, edge ∈ (Fixed).fixedEndEdges → (Fixed).IsBottomEnd edge :=
  ActualSingleFixedNativeChart.fixedEnd_isBottomEnd
    (nativeAtom source wf site shape)
    (nativePresentations source wf site full kind shape presentations)
    (fixedShape source wf site full kind shape schedule last presentations
      (nativeAtom source wf site shape))

/-- Each terminal carries its own original prefactor; the free factor stays
outside the SAME free joint measure. The actual physical input, event and
time domain are unchanged from the existing literal source theorem. -/
theorem literal_indicator_eq_free_normalized_terminal_execution
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d (M)))
    (hevent : MeasurableSet event)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
    let laws := normalizedRetainedTerminalConfigurationKernel tree d
      (nativePresentations source wf site full kind shape presentations) epsilon
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    originalSchedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        originalPresentations epsilon originalQ =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ∫⁻ state, orderedUpdateIntegral laws (terminalExecutionOrder tree)
          (fun current => originalQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
              (recoverOriginalCutPair source wf S d
                (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
                  ((terminalMeasurableEquiv tree d).symm current.2,
                    fixedBottomToAllFixed B bottom (copiedBottom source wf site full state))))))
          (fixedBottomToAllFixed B bottom (copiedBottom source wf site full state), initialInputs)
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  dsimp only
  rw [ActualBottomCFlatTerminalConsumer.literal_indicator_eq_free_terminal_execution
    source wf site full kind shape schedule last presentations tree
    originalSchedule originalPresentations hd lowest labels tau fA he initialLinks
    event hevent initialInputs]
  have scalar : ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) := by
    have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d (Free) epsilon :=
      zpow_nonneg he.le _
    rw [← generalCutOutput_associatedEpsilonFactor_mul source wf S d he.ne',
      ENNReal.ofReal_mul nonnegative]
  rw [scalar, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro state
  exact (orderedUpdateIntegral_normalized_terminalExecutionOrder tree d
    (nativePresentations source wf site full kind shape presentations) he _ _ initialInputs).symm

end

end Boltzmann.Molecule.ActualBottomNormalizedTerminalConsumer
