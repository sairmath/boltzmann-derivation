module

public import Boltzmann.Estimates.ActualEmptyLinkTerminal
public import Boltzmann.Estimates.ActualEmptyNativeBoxWeight

/-!
# Integrating one literal original empty-link endpoint on its native source

The original forest and actual terminal geometry supply the other endpoint
and this empty terminal's geometry. All other coordinates of the SAME joint
tuple are fixed. The original event is retained as its literal reassembly
preimage, then bounded by the actual boxed near/far integral. Exactly one
own epsilon normalization is used. No earlier order, finite continuation,
event factorization or independent gain for every good empty is claimed.
Verification evidence and scope are recorded in the accompanying source map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualOriginalEmptyLinkFiber

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNativeFreeSpine
open ActualTerminalStarOrigin ActualTerminalCoordinateChart
open ActualInitialLinkSectorTrace ActualEmptyLinkTerminal ActualEmptyNativeBoxWeight
open scoped ENNReal

noncomputable section

/-- A supplied incident original empty end has a genuine native weighted
fiber bound. The second center is the SAME other terminal coordinate, and
the arbitrary original event is tested on the literal reassembled state. -/
theorem exists_original_empty_link_native_fiber_bound
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (tree : CutTree data wf) (full : data.IsFull)
    (forest : data.BottomInitialLinkGraphIsForest wf)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (link : data.incidence.Link) (bottom : data.incidence.BottomEnd)
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd)
    (incident : bottom ∈ data.links.linkEnds link) :
    let located (b : data.incidence.BottomEnd) :=
      (terminalStarSigmaEquiv tree).symm ((definition73FullStarEdgeEquiv full).symm b.1)
    let target := terminalData tree (located bottom).1
    ∃ (other : data.incidence.BottomEnd) (localFull : target.IsFull),
      data.links.linkEnds link = Sym2.mk bottom other ∧
      (located bottom).1 ≠ (located other).1 ∧
      ∀ (inputs : ∀ part : TerminalComponent tree,
          Definition73RealAssociatedVariables d (terminalData tree part).incidence)
        (center : Position d) (positionRadius velocityRadius : ℝ)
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
            (fun state => originalInitialLinkWeight ctx data wf labels initialLinks
              (reassemble state)) sample
            ∂actualSource target (terminalWellFormed tree (located bottom).1) d
              ctx.parameters.epsilon) ≤
          ENNReal.ofReal ((ctx.parameters.epsilon ^ (d - 1))⁻¹) *
            volume (Metric.closedBall (0 : Velocity d) velocityRadius) *
            (volume (Metric.closedBall
                ((inputs (located other).1).1 (located other).2).1 ctx.parameters.epsilon) +
              ENNReal.ofReal (initialLinkFarFactor d ctx.parameters.epsilon) *
                volume (Metric.closedBall center positionRadius)) := by
  intro located target
  obtain ⟨other, endpoints, _distinct, different, localEmpty, only, zero, localFull⟩ :=
    original_empty_link_terminal_pair wf tree full forest labels link bottom empty incident
  refine ⟨other, localFull, endpoints, different, ?_⟩
  intro inputs center positionRadius velocityRadius event chart reassemble supported
  let externalCenter := ((inputs (located other).1).1 (located other).2).1
  let box : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
    {sample | ‖(sample.1 (located bottom).2.1).1 - center‖ ≤ positionRadius ∧
      ‖(sample.1 (located bottom).2.1).2‖ ≤ velocityRadius}
  let near : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞ :=
    fun sample => ENNReal.ofReal
      (if ‖(sample.1 (located bottom).2.1).1 - externalCenter‖ ≤ ctx.parameters.epsilon
        then 1 else initialLinkFarFactor d ctx.parameters.epsilon)
  have localBound (sample : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
      originalInitialLinkWeight ctx data wf labels initialLinks (reassemble sample) ≤ near sample := by
    have bound := original_empty_link_weight_update_le ctx data wf tree full forest
      labels initialLinks link bottom other empty endpoints inputs (chart.symm sample)
    exact bound
  have pointwise (sample : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
      supported.indicator
          (fun state => originalInitialLinkWeight ctx data wf labels initialLinks
            (reassemble state)) sample ≤ box.indicator near sample := by
    by_cases member : sample ∈ supported
    · have boxMember : sample ∈ box := ⟨member.1, member.2.1⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem boxMember]
      exact localBound sample
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have farNonnegative : 0 ≤ initialLinkFarFactor d ctx.parameters.epsilon :=
    (initialLinkFarFactor_pos ctx.parameters.epsilon_positive).le
  have farLeOne : initialLinkFarFactor d ctx.parameters.epsilon ≤ 1 :=
    Real.rpow_le_one ctx.parameters.epsilon_positive.le
      ctx.parameters.epsilon_lt_one.le (initialLinkUpsilon_pos d).le
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence
          ctx.parameters.epsilon) *
        ∫⁻ sample, box.indicator near sample
          ∂actualSource target (terminalWellFormed tree (located bottom).1) d
            ctx.parameters.epsilon :=
      mul_le_mul_right (lintegral_mono pointwise) _
    _ ≤ _ := normalized_actualSource_near_far_box_bound target
      (terminalWellFormed tree (located bottom).1) (located bottom).2.1 only localEmpty zero
      ctx.parameters.epsilon center positionRadius velocityRadius externalCenter
      ctx.parameters.epsilon (initialLinkFarFactor d ctx.parameters.epsilon)
      ctx.parameters.epsilon_positive.le farNonnegative farLeOne

end

end Boltzmann.Estimates.ActualOriginalEmptyLinkFiber
