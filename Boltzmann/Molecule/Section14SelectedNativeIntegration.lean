module

public import Boltzmann.Molecule.Section14TerminalTest

/-!
# Ordered integration of the actual reserved Section 14 native kernels

Keep all terminal inputs and the original fixed tuple. A step replaces only
the current terminal coordinates and uses its actual inherited boundary.
The finite list is evaluated free-before-fixed, with the last step innermost.
This defines the selected-kernel integral needed for the reverse bound; it
is not a definition of the original ancestor source or its identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14SelectedNativeIntegration
open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality Section14TerminalTest
open scoped ENNReal
noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)

abbrev Inputs := ∀ terminal : TerminalComponent tree,
  Definition73RealAssociatedVariables d (terminalData tree terminal).incidence

def originalState (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  let source := (terminalMeasurableEquiv tree d).symm inputs
  (definition73GlueFixedPhase d data.incidence fixed source.1, source.2)

def update (inputs : Inputs tree d) (terminal : TerminalComponent tree)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) : Inputs tree d :=
  Function.update inputs terminal
    (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2)

theorem originalState_update (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : Inputs tree d) (terminal : TerminalComponent tree)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :
    originalState tree d fixed (update tree d inputs terminal state) =
      reassemble tree d fixed inputs terminal state := rfl

/-- The complete current terminal state restores the unchanged original
input. Its copied fixed phases are the actual inherited boundary. -/
def currentState (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : Inputs tree d) (terminal : TerminalComponent tree) :
    Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence :=
  (definition73GlueFixedPhase d (terminalData tree terminal).incidence
    (terminalFixedParameters tree d fixed inputs terminal) (inputs terminal).1,
    (inputs terminal).2)

theorem reassemble_currentState (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : Inputs tree d) (terminal : TerminalComponent tree) :
    reassemble tree d fixed inputs terminal (currentState tree d fixed inputs terminal) =
      originalState tree d fixed inputs := by
  have star : definition73RestrictStarPhase d (terminalData tree terminal).incidence
      (currentState tree d fixed inputs terminal).1 = (inputs terminal).1 := by
    funext edge
    exact definition73GlueFixedPhase_apply_star d _ _ _ edge
  unfold reassemble
  rw [star]
  change originalState tree d fixed (Function.update inputs terminal (inputs terminal)) = _
  rw [Function.update_eq_self]

def normalizedStep {I : Type*} (chosen : I → TerminalComponent tree) (epsilon : ℝ)
    (source : (i : I) → Kernel
      (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence))
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (i : I) (F : Inputs tree d → ℝ≥0∞) (inputs : Inputs tree d) : ℝ≥0∞ :=
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree (chosen i)).incidence epsilon) *
    ∫⁻ state, F (update tree d inputs (chosen i) state)
      ∂source i (terminalFixedParameters tree d fixed inputs (chosen i))

def orderedIntegral {I : Type*} (chosen : I → TerminalComponent tree) (epsilon : ℝ)
    (source : (i : I) → Kernel
      (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence))
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (order : List I)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (inputs : Inputs tree d) : ℝ≥0∞ :=
  order.foldr (normalizedStep tree d chosen epsilon source fixed)
    (fun value => Q (originalState tree d fixed value)) inputs

end
end Boltzmann.Molecule.Section14SelectedNativeIntegration
