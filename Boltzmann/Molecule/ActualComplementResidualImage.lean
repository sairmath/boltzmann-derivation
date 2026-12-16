module

public import Boltzmann.Molecule.ActualComplementHistoryCoordinates
public import Boltzmann.Molecule.Definition814CompressedOriginalBondDiagonal
public import Boltzmann.Molecule.CompressedPrefixRightInverse
public import Boltzmann.Molecule.Definition73LiteralResidualInverseCoordinates

/-!
# The exact complementary strict residual image

Locked paper: Definition 7.3, printed pp. 64--67, and Proposition 8.14 /
Remark 8.15, printed pp. 72--74. The full literal residual, its original
fixed-bottom strict stratum, and its already proved inverse are unchanged.

The actual complementary output coordinates are decoded by C1828. Their
full residual is zero at every actual consumed vector coordinate:
the existing original-bond diagonal of EVERY decoded prefix proves this,
without a contact or source premise. Conversely, any full output whose
residual lies in that zero slice satisfies the existing consumed agreement.
The proved prefix right inverse and the actual packing chart recover it.

Consequently the reduced strict image is exactly the zero-insertion
preimage of the FULL strict image. On this image the inverse is literally
the original full inverse after zero insertion, followed by the original
complementary output projection. All bottom labels, signed clocks, empty
ends, empty strata and all dimensions/real epsilon are retained.

No Jacobian, measure transport, ambient AE restriction, profile limit,
regular-contact existence, or arbitrary fixed-end source law is asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementResidualImage

open Classical Set
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualMaskedBranchRemainder ConsumedMaskScheduleGrouping
open MaskedOverlapLocalDisintegration CompressedPrefixCoordinates
open CompressedPrefixRightInverse CompressedOriginalBondDiagonal
open TerminalOriginalPhaseReadback SelectedClockRestoration
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutPhaseReader

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

private theorem allEdgeResidual_history (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    definition73AllEdgeLiteralPrintedResidual presentations epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)) =
      definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs := by
  have same := definition73FixedBottomLiteralPrintedResidual_history_eq hpath presentations epsilon
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs))
  simpa only [MeasurableEquiv.apply_symm_apply] using same.symm

private theorem decoded_diagonal (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) :
    OriginalAffectedBondDiagonal hpath selection d
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, decodedOutputs schedule hpath presentations selection bottom coordinates)).1 := by
  have diagonal := originalAffectedBondDiagonal_decoded_restored
    schedule hpath presentations selection
    (historyMeasurableEquiv schedule hpath presentations selection d (bottom, coordinates))
    (∅ : Finset (Fin M.atomCount)) (fun _ => (0 : ℝ))
  dsimp only at diagonal
  rw [restoreClocks_empty] at diagonal
  change OriginalAffectedBondDiagonal hpath selection d
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (decodedHistory schedule hpath presentations selection bottom coordinates)).1 at diagonal
  have pair : decodedHistory schedule hpath presentations selection bottom coordinates =
      (bottom, decodedOutputs schedule hpath presentations selection bottom coordinates) :=
    Prod.ext (decodedHistory_bottom schedule hpath presentations selection bottom coordinates) rfl
  rw [pair] at diagonal
  exact diagonal

private theorem exists_decoded_of_diagonal
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)).1) :
    ∃ coordinates : ComplementResidual hpath presentations selection d,
      decodedOutputs schedule hpath presentations selection bottom coordinates = outputs := by
  let history := schedule.definition73GrowingHistoryTerminalMeasurableEquiv (bottom, outputs)
  let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)
  have stateEq : terminalOriginalState schedule hpath presentations history = state := by
    simp only [terminalOriginalState, history, MeasurableEquiv.symm_apply_apply, state]
  have recovered : decodeCompressedPrefix schedule hpath presentations selection M.atomCount le_rfl
      (compressPrefix schedule hpath presentations selection M.atomCount le_rfl history) = history := by
    apply decodeCompressedPrefix_compressPrefix_of_consumed_agree
    intro position branch consumed
    change branch ∈ branchesAtIndex schedule hpath presentations selection position at consumed
    have member : (schedule.atomAt position, branch) ∈ actualConsumedMask hpath presentations selection :=
      (mem_branchesAtIndex schedule hpath presentations selection position branch).mp consumed
    have kind := kind_of_mem_branchesAtIndex
      schedule hpath presentations selection position branch consumed
    have zero := (actualConsumedEquations_iff_originalAffectedBondDiagonal
      hpath presentations selection (0 : ℝ) state).mpr diagonal _ member
    rw [branchPrintedResidual_of_overlap presentations 0 state _ kind, sub_eq_zero] at zero
    have pair : pairCoordinates d
        ((presentations (schedule.atomAt position)).outgoingPhasePair state.1) branch =
      pairCoordinates d
        ((presentations (schedule.atomAt position)).incomingPhasePair state.1) branch := by
      cases branch <;> exact zero
    rw [← stateEq, terminalOriginalState_outgoing, terminalOriginalState_incoming] at pair
    exact pair
  let chart := historyMeasurableEquiv schedule hpath presentations selection d
  let packed := compressPrefix schedule hpath presentations selection M.atomCount le_rfl history
  let original := chart.symm packed
  have decoded : decodedHistory schedule hpath presentations selection original.1 original.2 =
      (bottom, outputs) := by
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule hpath presentations selection M.atomCount le_rfl
        (chart (chart.symm packed))) = (bottom, outputs)
    rw [chart.apply_symm_apply]
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule hpath presentations selection M.atomCount le_rfl
        (compressPrefix schedule hpath presentations selection M.atomCount le_rfl history)) = _
    rw [recovered]
    exact schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply (bottom, outputs)
  have sameBottom : original.1 = bottom :=
    (decodedHistory_bottom schedule hpath presentations selection original.1 original.2).symm.trans
      (congrArg Prod.fst decoded)
  refine ⟨original.2, ?_⟩
  have sameOutputs := congrArg Prod.snd decoded
  change decodedOutputs schedule hpath presentations selection original.1 original.2 = outputs
    at sameOutputs
  simpa only [sameBottom] using sameOutputs

/-- The actual literal residual, projected only AFTER the original causal
decoder has filled precisely the consumed phases. -/
def reducedResidual (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) :
    ComplementResidual hpath presentations selection d :=
  projectResidual hpath presentations selection
    (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
      (decodedOutputs schedule hpath presentations selection bottom coordinates))

/-- The exact preimage of the original full strict incoming stratum.
No zero-residual, contact or extra coordinate restriction is inserted. -/
def strictStratum (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Set (ComplementResidual hpath presentations selection d) :=
  decodedOutputs schedule hpath presentations selection bottom ⁻¹'
    definition73FixedBottomPrintedStrictStratum hpath presentations bottom

/-- Full residual recovery holds at EVERY complementary coordinate,
before any strict-stratum or measure restriction. -/
theorem fullResidual_eq_insertReduced (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) :
    definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
        (decodedOutputs schedule hpath presentations selection bottom coordinates) =
      insertConsumedZero hpath presentations selection
        (reducedResidual schedule hpath presentations selection epsilon bottom coordinates) := by
  have recovered := (literalResidual_reconstruction_iff_diagonal hpath presentations selection epsilon
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (bottom, decodedOutputs schedule hpath presentations selection bottom coordinates))).mpr
        (decoded_diagonal schedule hpath presentations selection bottom coordinates)
  rw [allEdgeResidual_history] at recovered
  exact recovered.symm

/-- The strict reduced image is EXACTLY the zero-insertion preimage of
the full strict image. No desired-copy or source premise is supplied. -/
theorem image_strictStratum (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    reducedResidual schedule hpath presentations selection epsilon bottom ''
        strictStratum schedule hpath presentations selection bottom =
      insertConsumedZero hpath presentations selection ⁻¹'
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom) := by
  ext residual
  constructor
  · rintro ⟨coordinates, strict, rfl⟩
    exact ⟨decodedOutputs schedule hpath presentations selection bottom coordinates, strict,
      fullResidual_eq_insertReduced schedule hpath presentations selection epsilon bottom coordinates⟩
  · rintro ⟨outputs, strict, same⟩
    have reconstructed : insertConsumedZero hpath presentations selection
        (projectResidual hpath presentations selection
          (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs)) =
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs := by
      rw [same, projectResidual_insertConsumedZero]
    have diagonal : OriginalAffectedBondDiagonal hpath selection d
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)).1 := by
      apply (literalResidual_reconstruction_iff_diagonal hpath presentations selection epsilon _).mp
      simpa only [allEdgeResidual_history] using reconstructed
    obtain ⟨coordinates, decoded⟩ := exists_decoded_of_diagonal
      schedule hpath presentations selection bottom outputs diagonal
    refine ⟨coordinates, ?_, ?_⟩
    · change decodedOutputs schedule hpath presentations selection bottom coordinates ∈
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom
      rw [decoded]
      exact strict
    · change projectResidual hpath presentations selection
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
          (decodedOutputs schedule hpath presentations selection bottom coordinates)) = residual
      rw [decoded, same, projectResidual_insertConsumedZero]

/-- As an OUTPUT coordinate projection, the same literal complement
reader recovers every supplied phase and clock from the actual decoder. -/
theorem project_decodedOutputs (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) :
    projectResidual hpath presentations selection
      (decodedOutputs schedule hpath presentations selection bottom coordinates) = coordinates := by
  apply Prod.ext
  · funext coordinate
    exact decodedOutputs_remaining schedule hpath presentations selection bottom coordinates coordinate
  · funext atom
    exact decodedOutputs_time schedule hpath presentations selection bottom coordinates atom

/-- On the actual reduced strict stratum, the EXISTING full inverse after
zero insertion is exactly the same decoded output, not another solution. -/
theorem fullInverse_insert_reduced (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d)
    (strict : coordinates ∈ strictStratum schedule hpath presentations selection bottom) :
    (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom).symm
        (insertConsumedZero hpath presentations selection
          (reducedResidual schedule hpath presentations selection epsilon bottom coordinates)) =
      decodedOutputs schedule hpath presentations selection bottom coordinates := by
  let full := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  have readers := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph_coordinates
    schedule hpath presentations epsilon bottom
  have source : decodedOutputs schedule hpath presentations selection bottom coordinates ∈ full.source := by
    rw [readers.2.1]
    exact strict
  have inverse := full.left_inv source
  rw [readers.1, fullResidual_eq_insertReduced] at inverse
  exact inverse

/-- Exact inverse/recovery on the complete reduced target, including an
empty target. The only membership is in the explicitly proved full image. -/
theorem inverse_on_image (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    (residual : ComplementResidual hpath presentations selection d)
    (target : insertConsumedZero hpath presentations selection residual ∈
      definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom) :
    let outputs := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom).symm
        (insertConsumedZero hpath presentations selection residual)
    let coordinates := projectResidual hpath presentations selection outputs
    coordinates ∈ strictStratum schedule hpath presentations selection bottom ∧
      decodedOutputs schedule hpath presentations selection bottom coordinates = outputs ∧
      reducedResidual schedule hpath presentations selection epsilon bottom coordinates = residual := by
  have member : residual ∈ reducedResidual schedule hpath presentations selection epsilon bottom ''
      strictStratum schedule hpath presentations selection bottom := by
    rw [image_strictStratum]
    exact target
  obtain ⟨coordinates, strict, same⟩ := member
  have inverse := fullInverse_insert_reduced
    schedule hpath presentations selection epsilon bottom coordinates strict
  rw [same] at inverse
  dsimp only
  rw [inverse, project_decodedOutputs]
  exact ⟨strict, rfl, same⟩

end

end Boltzmann.Molecule.ActualComplementResidualImage
