module

public import Boltzmann.Molecule.ActualUnweightedFluxDomination

/-!
# Actual literal Q_M 1_P domination by the retained physical-flux word

The actual whole-three terminal set is selected internally on the existing
mixed geometric spine. The literal full-real equation-(7.8) input, event,
labels, initial links and original epsilon normalization are unchanged.
The supported physical selected product now occurs inside the SAME native
retained word, whose current states and kept-operator order are not changed.

This is a domination supplied by the genuine original joint source, not an
unweighted zero-density equality or an assumed physical-flux correspondence.
The regular-contact indicator is derived and retained for the next actual
weight estimate. No arbitrary-tree coverage, chronological remainder or
complete Proposition 8.18/6.2/Theorem 1 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralRetainedDomination

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualTerminalNamedAngularSource ActualNormalThreeAngularChart
open ActualWholeThreeAngularSource ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination
open scoped ENNReal BigOperators

noncomputable section

/-- The actual literal source is dominated by the physical selected product
and its proved original regular-contact support inside the SAME unweighted
retained word. Choices and incoming witnesses precede every analytic input.
The actual whole-three set and count are produced, not supplied as premises. -/
theorem exists_literal_indicator_le_wholeThree_retained
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (skeleton : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    let selected := wholeThreeTerminals tree
    let marked := markSelected skeleton selected
    ∃ (choices : Choices marked) (orientations : Orientations marked),
      selectedTerminalComponents marked = selected ∧
      selectedCount marked = selected.card ∧
      IncomingWitness marked choices orientations ∧
      ∀ (d : ℕ), 0 < d →
        ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
          (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
          (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
          ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
            (event : Set (Definition73RealAssociatedVariables d data.incidence)),
            MeasurableSet event →
            let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
            let originalQ := event.indicator (fun input => ENNReal.ofReal
              (definition73RealTimeZeroExtension
                (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
            let physicalProduct := fun state :
                Definition73AllEdgeRealAssociatedVariables d data.incidence =>
              ∏ atom ∈ selectedOriginalAtoms marked, definition73IncomingFlux epsilon
                (state.2 atom, (presentations atom).incomingPhasePair state.1)
            let regular : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
              {state | ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon}
            schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
                presentations epsilon originalQ ≤
              ∫⁻ named, normalizedUnweightedTracePairing marked choices full d epsilon
                  ((terminalCoordinates marked d).symm named)
                  (fun obs => physicalProduct obs.2 *
                    regular.indicator (fun state => originalQ (chart.symm state)) obs.2)
                ∂Measure.pi
                  (fun _ : ↥(selectedTerminalComponents marked) => angularMeasure d) := by
  dsimp only
  let marked := markSelected skeleton (wholeThreeTerminals tree)
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_original_le_terminal_unweighted_physicalFlux marked full schedule presentations
  refine ⟨choices, orientations,
    selectedTerminalComponents_markSelected skeleton full _
      (fun terminal member => (mem_wholeThreeTerminals tree terminal).mp member),
    selectedCount_markSelected skeleton full _
      (fun terminal member => (mem_wholeThreeTerminals tree terminal).mp member), incoming, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let originalQ := event.indicator (fun input => ENNReal.ofReal
    (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
  let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    originalQ (chart.symm state)
  have hQ : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have hAllEdgeQ : Measurable allEdgeQ := hQ.comp chart.symm.measurable
  have fullPairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      wf.linePathWellFormed presentations epsilon,
      lintegral_map hAllEdgeQ chart.measurable]
    apply lintegral_congr
    intro input
    simp only [allEdgeQ, chart.symm_apply_apply]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    (∫⁻ input, originalQ input
      ∂schedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed presentations epsilon) ≤ _
  rw [fullPairing]
  exact law d hd epsilon he allEdgeQ hAllEdgeQ

end

end Boltzmann.Molecule.ActualLiteralRetainedDomination
