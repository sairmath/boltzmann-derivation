module

public import Boltzmann.Molecule.ActualComplementResidualImage
public import Boltzmann.Molecule.ActualVectorRootBasisTransport

/-!
# The original hybrid source and its exact complementary decoded reader

Locked source: Proposition 8.14 / Remark 8.15, printed pp.72--74.


On the original affected-bond diagonal, the proved consumed-prefix right
inverse recovers every supplied output phase and signed clock. The actual
complementary projection identifies its coordinates without a strictness,
contact, epsilon or caller-supplied reconstruction premise.

The genuine original vector-chain product supplies this diagonal on ONE
block-AE set for ALL original fixed tuples and ALL clocks. The resulting
decoded state is the SAME original all-edge/time state. Independently, the
already normalized original retained reader and scalar-one complementary
chart give the native bottom/complement measure when ALL original fixed
parameters and clocks are integrated jointly.

Untouched stars, inherited free/fixed ends and isolated empty edges remain
literal original coordinates. No ambient measure is restricted to a bond
diagonal, no new determinant is asserted, and no fixed-parameter fiber is
identified with unrestricted native volume. Printed-flux and profile-limit
consumers are separate; this file proves their exact source-reader bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalHybridDecodedReader

open Classical MeasureTheory
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementResidualImage ActualMaskedBranchRemainder
open ActualComplementVectorTransport ActualVectorRootBasisTransport
open CompressedPrefixCoordinates CompressedPrefixRightInverse
open ConsumedMaskScheduleGrouping MaskedOverlapLocalDisintegration
open TerminalOriginalPhaseReadback
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open RawIncidence.OvSegment.GeneralCutPhaseReader

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Recover the complete supplied original output/time history from its
literal complement on the original bond diagonal, without any strict-domain
or contact requirement. The existing causal prefix decoder is unchanged. -/
theorem decodedHistory_project_of_diagonal
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)).1) :
    decodedHistory schedule hpath presentations selection bottom
      (projectResidual hpath presentations selection outputs) = (bottom, outputs) := by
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
  have sameOutputs : decodedOutputs schedule hpath presentations selection bottom original.2 =
      outputs := by
    have same := congrArg Prod.snd decoded
    change decodedOutputs schedule hpath presentations selection original.1 original.2 = outputs at same
    simpa only [sameBottom] using same
  have sameComplement : original.2 = projectResidual hpath presentations selection outputs :=
    (project_decodedOutputs schedule hpath presentations selection bottom original.2).symm.trans
      (congrArg (projectResidual hpath presentations selection) sameOutputs)
  rw [sameBottom, sameComplement] at decoded
  exact decoded

/-- The genuine vector-chain source provides complete decoded-state
readback on ONE full-measure set of blocks, simultaneously for EVERY
original fixed tuple and signed clock tuple. No diagonal premise remains. -/
theorem ae_originalVectorBlock_decodedState
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    ∀ᵐ block ∂originalVectorBlockMeasure hpath hacyclic selection d,
      ∀ (fixed : Definition73FixedPhaseConfiguration d M) (times : Definition73RealAtomTimes M),
        let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          (originalVectorAllEdgeReader hpath selection d fixed block, times)
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (decodedHistory schedule hpath presentations selection history.1
            (projectResidual hpath presentations selection history.2)) =
          (originalVectorAllEdgeReader hpath selection d fixed block, times) := by
  have simultaneous : ∀ᵐ block ∂originalVectorBlockMeasure hpath hacyclic selection d,
      ∀ edgeClass first second, block.2 edgeClass first = block.2 edgeClass second :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_affectedOriginalVectorChainProduct_diagonal hpath hacyclic selection d)
  filter_upwards [simultaneous] with block same
  intro fixed times
  let state : Definition73AllEdgeRealAssociatedVariables d M :=
    (originalVectorAllEdgeReader hpath selection d fixed block, times)
  let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations state
  have diagonal : OriginalAffectedBondDiagonal hpath selection d state.1 := by
    intro edgeClass first second
    change originalVectorAllEdgeReader hpath selection d fixed block first.val.val =
      originalVectorAllEdgeReader hpath selection d fixed block second.val.val
    rw [originalVectorAllEdgeReader_bond, originalVectorAllEdgeReader_bond]
    exact same edgeClass first second
  have historyDiagonal : OriginalAffectedBondDiagonal hpath selection d
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (history.1, history.2)).1 := by
    change OriginalAffectedBondDiagonal hpath selection d
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)).1
    rw [MeasurableEquiv.symm_apply_apply]
    exact diagonal
  change (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
    (decodedHistory schedule hpath presentations selection history.1
      (projectResidual hpath presentations selection history.2)) = state
  rw [decodedHistory_project_of_diagonal schedule hpath presentations selection
    history.1 history.2 historyDiagonal]
  exact (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm_apply_apply state

/-- The SAME original hybrid reader, with ALL fixed parameters and clocks
integrated jointly, has native bottom/complement volume with coefficient one.
This measure theorem does not condition on an independently fixed bottom. -/
theorem measurePreserving_originalHybridCoordinates
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (d : ℕ) :
    MeasurePreserving
      (fun input : (OriginalVectorPhaseBlocks hpath selection d ×
          Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M =>
        let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          (originalVectorAllEdgeReader hpath selection d input.1.2 input.1.1, input.2)
        (history.1, projectResidual hpath presentations selection history.2))
      (((originalVectorBlockMeasure hpath hacyclic selection d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d M))).prod
          (volume : Measure (Definition73RealAtomTimes M)))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (volume : Measure (ComplementResidual hpath presentations selection d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure
      (RawIncidence.OvSegment.OriginalVectorChart.OriginalUntouchedStar hpath selection →
        PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (affectedOriginalVectorChainProduct hpath hacyclic selection d) := by
    unfold affectedOriginalVectorChainProduct
    infer_instance
  letI : SigmaFinite (originalVectorBlockMeasure hpath hacyclic selection d) := by
    unfold originalVectorBlockMeasure
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure
      (ComplementVectorCoordinate hpath presentations selection → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let vector := originalRetainedReader hpath presentations selection d
  let phase := complementPhaseEquiv hpath presentations selection d
  have coordinateLaw :=
    ((measurePreserving_complementPhaseEquiv hpath presentations selection d).comp
      (measurePreserving_originalRetainedReader hpath hacyclic presentations selection d)).prod
        (MeasurePreserving.id (volume : Measure (Definition73RealAtomTimes M)))
  have law := (measurePreserving_prodAssoc
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
    (volume : Measure (ComplementVectorCoordinate hpath presentations selection → PhasePoint d))
    (volume : Measure (Definition73RealAtomTimes M))).comp coordinateLaw
  have reader : (fun input : (OriginalVectorPhaseBlocks hpath selection d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M =>
        ((phase (vector input.1)).1, ((phase (vector input.1)).2, input.2))) =
      (fun input =>
        let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          (originalVectorAllEdgeReader hpath selection d input.1.2 input.1.1, input.2)
        (history.1, projectResidual hpath presentations selection history.2)) := by
    funext input
    apply Prod.ext
    · funext bottom
      rfl
    · apply Prod.ext
      · funext coordinate
        rcases coordinate with ⟨⟨atom, branch⟩, remaining⟩
        cases branch <;> rfl
      · rfl
  change MeasurePreserving
    (fun input : (OriginalVectorPhaseBlocks hpath selection d ×
      Definition73FixedPhaseConfiguration d M) × Definition73RealAtomTimes M =>
        ((phase (vector input.1)).1, ((phase (vector input.1)).2, input.2))) _ _ at law
  rw [reader] at law
  exact law

end

end Boltzmann.Molecule.OriginalHybridDecodedReader
