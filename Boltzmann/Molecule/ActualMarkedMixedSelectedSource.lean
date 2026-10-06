module

public import Boltzmann.Molecule.ActualMixedSelectedTerminalMap
public import Boltzmann.Molecule.ActualLiteralMixedSelectedSource

/-!
# Original and literal source laws for an actual chosen terminal set

On an existing full-root geometric Selection, any chosen finite set of actual
complete whole-three terminals is marked internally. The marked Selection has
exactly that terminal set and selected count equal to its cardinality. Neither
a matching certificate nor a source identity is supplied by the caller.

The genuine source producers then choose the SAME geometric choices, O
orientations and incoming witnesses before dimension and every analytic input.
The original schedule, complete Q, epsilon normalization and current kept C/O
native operators are retained. Empty selected sets and spectator components
remain allowed. No angular reindexing or arbitrary CutTree coverage is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMarkedMixedSelectedSource

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open scoped ENNReal

noncomputable section

/-- The chosen complete-terminal set is matched internally before applying
the genuine original source law. Choices and incoming witnesses work for every
dimension, positive epsilon and measurable complete original test. -/
theorem exists_original_eq_marked_selected
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (skeleton : Selection tree) (full : data.IsFull)
    (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    let marked := markSelected skeleton selected
    ∃ (choices : Choices marked) (orientations : Orientations marked),
      selectedTerminalComponents marked = selected ∧
      selectedCount marked = selected.card ∧
      IncomingWitness marked choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ theta, normalizedPairing marked choices full d epsilon theta Q
            ∂selectedAngleMeasure marked d := by
  dsimp only
  obtain ⟨choices, orientations, incoming, law⟩ :=
    ActualMixedSelectedSource.exists_original_eq_mixed_selected
      (markSelected skeleton selected) full schedule presentations
  exact ⟨choices, orientations,
    selectedTerminalComponents_markSelected skeleton full selected three,
    selectedCount_markSelected skeleton full selected three, incoming, law⟩

/-- The literal equation-(7.8) input and event use the same internally marked
actual terminal set. Literal-test measurability and full-chart transport are
inherited from the genuine literal producer, not added as source premises. -/
theorem exists_literal_indicator_eq_marked_selected
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (skeleton : Selection tree) (full : data.IsFull)
    (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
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
              ∫⁻ theta, normalizedPairing marked choices full d epsilon theta allEdgeQ
                ∂selectedAngleMeasure marked d := by
  dsimp only
  obtain ⟨choices, orientations, incoming, law⟩ :=
    ActualLiteralMixedSelectedSource.exists_literal_indicator_eq_mixed_selected
      (markSelected skeleton selected) full schedule presentations
  exact ⟨choices, orientations,
    selectedTerminalComponents_markSelected skeleton full selected three,
    selectedCount_markSelected skeleton full selected three, incoming, law⟩

end

end Boltzmann.Molecule.ActualMarkedMixedSelectedSource
