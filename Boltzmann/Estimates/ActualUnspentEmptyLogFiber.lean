module

public import Boltzmann.Estimates.ActualUnspentInitialLinks
public import Boltzmann.Estimates.ActualEmptyNativeLogGain

/-!
# One actual empty integration with the unspent original product retained

The chosen original link is spent exactly once. All links touching the
integrated owner are removed from the remaining identity finset, while the
other factors are kept at the SAME joint tuple. The actual original event
is retained as its literal reassembly preimage. No product source law or
counting/allocation hypothesis is silently added. See the accompanying source map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualUnspentEmptyLogFiber

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNativeFreeSpine
open ActualTerminalStarOrigin ActualTerminalCoordinateChart ActualInitialLinkSectorTrace
open ActualEmptyLinkTerminal ActualUnspentInitialLinks ActualEmptyNativeLogGain
open scoped ENNReal

noncomputable section

/-- One genuine original empty-link fiber gains epsilon^upsilon while the
remaining nonincident factors survive unchanged. No shared link is reused. -/
theorem exists_unspent_original_empty_link_native_log_fiber
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (tree : CutTree data wf) (full : data.IsFull)
    (forest : data.BottomInitialLinkGraphIsForest wf)
    (labels : NormalizedLineLabeling data.incidence)
    (remaining : Finset data.incidence.Link) (link : data.incidence.Link)
    (chosen : link ∈ remaining) (bottom : data.incidence.BottomEnd)
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd)
    (incident : bottom ∈ data.links.linkEnds link)
    (hd : 0 < d)
    (hsmall : ctx.parameters.epsilon ≤ Real.exp
      (-(max 1 (2 * (euclideanBallVolumeConstant d).toReal ^ 2)))) :
    let located := originalLinkTerminal tree full
    let target := terminalData tree (located bottom).1
    ∃ (other : data.incidence.BottomEnd) (localFull : target.IsFull),
      data.links.linkEnds link = Sym2.mk bottom other ∧
      (located bottom).1 ≠ (located other).1 ∧
      ∀ (inputs : ∀ part : TerminalComponent tree,
          Definition73RealAssociatedVariables d (terminalData tree part).incidence)
        (Cx Cv : ℝ) (_hCx : 0 ≤ Cx) (center : Position d)
        (positionRadius velocityRadius : ℝ)
        (_positionBound : positionRadius ≤ |Real.log ctx.parameters.epsilon| ^ Cx)
        (_velocityBound : velocityRadius ≤ |Real.log ctx.parameters.epsilon| ^ Cv)
        (event : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)),
        let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (d := d) localFull
        let reassemble := fun sample : Definition73AllEdgeRealAssociatedVariables d
            target.incidence =>
          definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
            ((terminalMeasurableEquiv tree d).symm
              (Function.update inputs (located bottom).1 (chart.symm sample)))
        let supported : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
          {sample | ‖(sample.1 (located bottom).2.1).1 - center‖ ≤ positionRadius ∧
            ‖(sample.1 (located bottom).2.1).2‖ ≤ velocityRadius ∧
            reassemble sample ∈ event}
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence
            ctx.parameters.epsilon) *
          (∫⁻ sample, supported.indicator
            (fun state => originalNearClosedLinkProduct wf labels ctx.parameters.epsilon
              remaining (reassemble state)) sample
            ∂actualSource target (terminalWellFormed tree (located bottom).1) d
              ctx.parameters.epsilon) ≤
          ENNReal.ofReal ((ctx.parameters.epsilon ^ (d - 1))⁻¹ *
            ctx.parameters.epsilon ^ initialLinkUpsilon d *
            |Real.log ctx.parameters.epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1)) *
          originalNearClosedLinkProduct wf labels ctx.parameters.epsilon
            (unspentOriginalLinks tree full (located bottom).1 remaining)
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
              ((terminalMeasurableEquiv tree d).symm inputs)) := by
  intro located target
  obtain ⟨other, endpoints, different, extraction⟩ :=
    exists_empty_link_extraction_update ctx wf tree full forest labels remaining link
      chosen bottom empty incident
  obtain ⟨_, _, _, _, localEmpty, only, zero, localFull⟩ :=
    original_empty_link_terminal_pair wf tree full forest labels link bottom empty incident
  refine ⟨other, localFull, endpoints, different, ?_⟩
  intro inputs Cx Cv hCx center positionRadius velocityRadius positionBound velocityBound
    event chart reassemble supported
  let externalCenter := ((inputs (located other).1).1 (located other).2).1
  let kept := originalNearClosedLinkProduct wf labels ctx.parameters.epsilon
    (unspentOriginalLinks tree full (located bottom).1 remaining)
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
      ((terminalMeasurableEquiv tree d).symm inputs))
  have keptFinite : kept ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (originalNearClosedLinkProduct_le_one ctx wf labels _ _)
  let box : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
    {sample | ‖(sample.1 (located bottom).2.1).1 - center‖ ≤ positionRadius ∧
      ‖(sample.1 (located bottom).2.1).2‖ ≤ velocityRadius}
  let near : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞ :=
    fun sample => ENNReal.ofReal
      (if ‖(sample.1 (located bottom).2.1).1 - externalCenter‖ ≤ ctx.parameters.epsilon
        then 1 else initialLinkFarFactor d ctx.parameters.epsilon)
  have pointwise (sample : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
      supported.indicator
        (fun state => originalNearClosedLinkProduct wf labels ctx.parameters.epsilon
          remaining (reassemble state)) sample ≤ box.indicator near sample * kept := by
    by_cases member : sample ∈ supported
    · have boxMember : sample ∈ box := ⟨member.1, member.2.1⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem boxMember]
      exact extraction inputs (chart.symm sample)
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence
          ctx.parameters.epsilon) *
        ∫⁻ sample, box.indicator near sample * kept
          ∂actualSource target (terminalWellFormed tree (located bottom).1) d
            ctx.parameters.epsilon :=
      mul_le_mul_right (lintegral_mono pointwise) _
    _ = (ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence
          ctx.parameters.epsilon) *
        ∫⁻ sample, box.indicator near sample
          ∂actualSource target (terminalWellFormed tree (located bottom).1) d
            ctx.parameters.epsilon) * kept := by
      rw [lintegral_mul_const' kept _ keptFinite, mul_assoc]
    _ ≤ _ := mul_le_mul_left
      (normalized_actualSource_initialLink_box_log_gain ctx target
        (terminalWellFormed tree (located bottom).1) (located bottom).2.1
        only localEmpty zero hd hsmall Cx Cv hCx center positionRadius velocityRadius
        positionBound velocityBound externalCenter) kept

end

end Boltzmann.Estimates.ActualUnspentEmptyLogFiber
