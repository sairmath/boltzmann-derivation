module

public import Boltzmann.Molecule.ActualMixedSelectedSource
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Literal original input under an actual mixed selected source word

The actual mixed selection supplies the SAME geometric choices, selected-O
orientations and incoming witnesses before dimension and all analytic data.
The whole original equation-(7.8) input and measurable event are transported
through the existing full-state chart. The real-time zero extension, labels,
layer widths, density, initial links and original epsilon factor are unchanged.

The resulting normalized pairing retains every kept native operator at its
current state and exactly one flux at every selected C/O node. No source,
matching or continuation-measurability premise is added. Scope is the existing
actual co-singleton free-spine geometry with fixed children that are leaves;
this does not construct a paper-selected set or a general P8.18 legal run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralMixedSelectedSource

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open scoped ENNReal

noncomputable section

/-- The SAME literal original input is integrated by the actual mixed
selected word. All choices and incoming witnesses precede every analytic
parameter; the full chart and literal-test measurability are proved here. -/
theorem exists_literal_indicator_eq_mixed_selected
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧
      ∀ (d : ℕ), 0 < d →
        ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
          (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
          (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
          ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
            (event : Set (Definition73RealAssociatedVariables d data.incidence)),
            MeasurableSet event →
            let originalQ := event.indicator (fun input => ENNReal.ofReal
              (definition73RealTimeZeroExtension
                (definition73FullLiteralEquation78Input
                  full lowest labels tau fA initialLinks) input))
            let allEdgeQ := fun state :
                Definition73AllEdgeRealAssociatedVariables d data.incidence =>
              originalQ
                ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)
            schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
                presentations epsilon originalQ =
              ∫⁻ theta, normalizedPairing selection choices full d epsilon theta allEdgeQ
                ∂selectedAngleMeasure selection d := by
  obtain ⟨choices, orientations, incoming, sourceLaw⟩ :=
    exists_original_eq_mixed_selected selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent originalQ allEdgeQ
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ := originalMeasurable.comp chart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      wf.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable chart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (chart.symm_apply_apply input).symm
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    (∫⁻ input, originalQ input
      ∂schedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed presentations epsilon) = _
  rw [sourcePairing]
  exact sourceLaw d hd epsilon he allEdgeQ allEdgeMeasurable

end

end Boltzmann.Molecule.ActualLiteralMixedSelectedSource
