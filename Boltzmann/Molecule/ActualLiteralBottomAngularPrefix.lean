module

public import Boltzmann.Molecule.ActualBottomNormalizedTerminalConsumer
public import Boltzmann.Molecule.ActualNormalizedBottomAngularPrefix

/-!
# The actual literal bottom-C input consumes one selected angular prefix

The selected whole-{3} terminal supplies its geometry before all analytic
inputs. Its position in the EXISTING complete terminal word is derived from
membership, not supplied as an alignment premise. The original literal
event/input reaches that angular substitution through C2416 and C2417.

The outer free source and its original epsilon factor stay outside. Inside
it, only the independent angular integral moves across the retained prefix;
the flux and update still read the SAME current tuple and copiedBottom.
The normalized rest, complete Q, signed clocks and all other components
remain. This is one selected extraction, not a general mixed-source theorem
or the subsequent multiple-selection, gain or volume estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralBottomAngularPrefix

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalThreeAngularChart
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalExecutionOrder FiniteDependentUpdateIntegral
open NormalizedTerminalUpdateIntegral ActualNormalizedBottomAngularPrefix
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

/-- Geometry and the actual word split precede every analytic parameter.
The literal original event/input, current boundary and normalized rest are
unchanged; no source, alignment or measurable-continuation premise is added. -/
theorem exists_literal_indicator_eq_free_angular_prefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) (terminal : TerminalComponent tree)
    (wholeThree : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ one : (terminalData tree terminal).incidence.atomCount = 1,
      let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
        (Fin.cast one.symm (0 : Fin 1))
      ∃ chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
        ∃ bottom_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          (terminalData tree terminal).incidence.IsBottomEnd edge ↔
            edge = (chosen atom).bottomEdgeAtSlot 0 ∨
              edge = (chosen atom).bottomEdgeAtSlot 1,
        ∃ fixed_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
            edge = (chosen atom).bottomEdgeAtSlot 0,
        ∃ before rest : List (TerminalComponent tree),
          terminalExecutionOrder tree = before ++ terminal :: rest ∧
          ∀ (originalSchedule : (M).Definition73AtomLinearization)
            (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
            (d : ℕ) (_hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
            (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
            (fA : ApproximateOneParticleDensity d) (epsilon : ℝ) (_he : 0 < epsilon)
            (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
            (event : Set (Definition73RealAssociatedVariables d (M)))
            (_hevent : MeasurableSet event)
            (initialInputs : (part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
          let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
          let first : FixedBottomEdge (terminalData tree terminal).incidence :=
            ⟨⟨(chosen atom).bottomEdgeAtSlot 0,
              (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
          let K := normalizedRetainedTerminalConfigurationKernel tree d
            (nativePresentations source wf site full kind shape presentations) epsilon
          let originalQ := event.indicator (fun input => ENNReal.ofReal
            (definition73RealTimeZeroExtension
              (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
          let recoveredQ := fun (state : Definition73AllEdgeRealAssociatedVariables d (Free))
            (current : Definition73FixedPhaseConfiguration d (Fixed) ×
              ((part : TerminalComponent tree) →
                Definition73RealAssociatedVariables d (terminalData tree part).incidence)) => originalQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
              (recoverOriginalCutPair source wf S d
                (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
                  ((terminalMeasurableEquiv tree d).symm current.2,
                    fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)))))
          originalSchedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
              originalPresentations epsilon originalQ =
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
              ∫⁻ state, ∫⁻ theta, orderedUpdateIntegral K before
                (fun current => terminalAngularFlux tree terminal first (theta, current) *
                  orderedUpdateIntegral K rest (recoveredQ state)
                    (terminalAngularUpdate tree terminal one chosen first epsilon (theta, current)))
                (fixedBottomToAllFixed B bottom (copiedBottom source wf site full state), initialInputs)
                ∂angularMeasure d
                ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
                  (freePresentations source wf site
                    (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
  obtain ⟨one, chosen, bottom_shape, fixed_shape, angular⟩ :=
    exists_terminal_normalized_angular_prefix tree
      (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
      bottom terminal wholeThree
  obtain ⟨before, rest, order⟩ :=
    List.mem_iff_append.mp (mem_terminalExecutionOrder tree terminal)
  refine ⟨one, chosen, bottom_shape, fixed_shape, before, rest, order, ?_⟩
  intro originalSchedule originalPresentations d hd lowest labels tau fA epsilon he
    initialLinks event hevent initialInputs
  dsimp only
  rw [ActualBottomNormalizedTerminalConsumer.literal_indicator_eq_free_normalized_terminal_execution
    source wf site full kind shape schedule last presentations tree
    originalSchedule originalPresentations hd lowest labels tau fA he initialLinks
    event hevent initialInputs]
  congr 1
  apply lintegral_congr
  intro state
  let originalQ := event.indicator (fun input => ENNReal.ofReal
    (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let fixed := fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)
  let Config := Definition73FixedPhaseConfiguration d (Fixed) ×
    ((part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
  let recoveredQ : Config → ℝ≥0∞ := fun current => originalQ
    (chart.symm (recoverOriginalCutPair source wf S d
      (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
        ((terminalMeasurableEquiv tree d).symm current.2, fixed))))
  have hOriginal : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have hFixedState : Measurable (fun current : Config =>
      (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
        ((terminalMeasurableEquiv tree d).symm current.2, fixed)) :=
    (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm.measurable.comp
      (((terminalMeasurableEquiv tree d).symm.measurable.comp measurable_snd).prodMk
        measurable_const)
  have hRecovered : Measurable recoveredQ :=
    hOriginal.comp (chart.symm.measurable.comp
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk hFixedState)))
  have selected := angular d hd
    (nativePresentations source wf site full kind shape presentations) epsilon he
    before rest recoveredQ hRecovered fixed initialInputs
  rw [order]
  exact selected

end

end Boltzmann.Molecule.ActualLiteralBottomAngularPrefix
