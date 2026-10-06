module

public import Boltzmann.Molecule.ActualMarkedMixedSelectedSource
public import Boltzmann.Molecule.MixedSelectedAngularCoordinates

/-!
# All actual whole-three terminals in the literal angular source integral

The selected set is the actual complete-terminal filter, not a supplied set
matching certificate. On an existing full-root mixed geometric spine, mark
exactly these terminals and reindex only their independent angular variables.
The original literal Q_M 1_P, native current-state kept operators, real times,
original epsilon normalization and complete spectator coordinates stay fixed.

The finite chart is head-first and its arity is the selected terminal count.
This does not identify these coordinates with the paper's chronological slots,
identify its remaining operator R, or construct a spine for an arbitrary tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualWholeThreeAngularSource

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualNormalThreeAngularChart MixedSelectedAngularCoordinates
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable

/-- All actual whole-three terminal components of the existing complete tree.
The carrier still includes every unselected and atom-empty spectator. -/
def wholeThreeTerminals {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) : Finset (TerminalComponent tree) :=
  Finset.univ.filter (fun terminal =>
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)

theorem mem_wholeThreeTerminals {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) :
    terminal ∈ wholeThreeTerminals tree ↔
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ := by
  simp only [wholeThreeTerminals, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Actual literal source identity for the internally selected complete set.
The finite-product law is proved by the existing angular chart, not assumed.
Choices and SAME incoming witnesses precede every analytic parameter. -/
theorem exists_literal_indicator_eq_wholeThree_pi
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
              ∫⁻ coordinates, normalizedPairing marked choices full d epsilon
                  ((angularCoordinates marked d).symm coordinates) allEdgeQ
                ∂Measure.pi (fun _ : Fin (selectedCount marked) => angularMeasure d) := by
  dsimp only
  obtain ⟨choices, orientations, sameSet, sameCount, incoming, law⟩ :=
    ActualMarkedMixedSelectedSource.exists_literal_indicator_eq_marked_selected
      skeleton full (wholeThreeTerminals tree)
      (fun terminal member => (mem_wholeThreeTerminals tree terminal).mp member)
      schedule presentations
  refine ⟨choices, orientations, sameSet, sameCount, incoming, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent
  exact (law d hd lowest labels tau fA epsilon he initialLinks event hevent).trans
    (lintegral_selectedAngleMeasure_eq_pi
      (markSelected skeleton (wholeThreeTerminals tree)) d _)

end

end Boltzmann.Molecule.ActualWholeThreeAngularSource
