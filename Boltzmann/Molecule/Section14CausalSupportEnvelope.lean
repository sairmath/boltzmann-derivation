module

public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# The causal support factor for unselected Section 14 terminals

Keep the actual current-terminal clock and position/velocity box. This
binary factor dominates the same bounded original test on its support and
is unchanged by every later-terminal substitution. Its consumer is the
normal-terminal reverse integration needed alongside the selected gains
in (14.28)/P6.1. No source factorization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14CausalSupportEnvelope
open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14TerminalTest Section14CausalNearEnvelope
noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

private def box (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
    ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed}

private theorem measurableSet_box (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed : ℝ) :
    MeasurableSet (box tree d terminal tau centers radius speed) := by
  apply MeasurableSet.inter
  · exact (measurableSet_definition73RealAssociatedTimeDomain _ _).preimage measurable_snd
  · change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence |
      ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro edge
    have position : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
        (terminalData tree terminal).incidence => ‖(state.1 edge).1 - centers edge‖) := by fun_prop
    have velocity : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
        (terminalData tree terminal).incidence => ‖(state.1 edge).2‖) := by fun_prop
    exact (measurableSet_le position measurable_const).inter (measurableSet_le velocity measurable_const)

/-- The original current-terminal support indicator, before the test. -/
def envelope (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if originalRead tree d terminal state ∈ box tree d terminal tau centers radius speed then 1 else 0

theorem measurable_envelope (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed : ℝ) :
    Measurable (envelope tree d terminal tau centers radius speed) :=
  Measurable.ite ((measurableSet_box tree d terminal tau centers radius speed).preimage
    (measurable_originalRead tree d terminal)) measurable_const measurable_const

theorem envelope_binary (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    envelope tree d terminal tau centers radius speed state = 0 ∨
      envelope tree d terminal tau centers radius speed state = 1 := by
  unfold envelope
  split_ifs <;> simp only [or_true, true_or]

theorem envelope_support (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (nonzero : envelope tree d terminal tau centers radius speed state ≠ 0) :
    (originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
      ∀ edge, ‖((originalRead tree d terminal state).1 edge).1 - centers edge‖ ≤ radius ∧
        ‖((originalRead tree d terminal state).1 edge).2‖ ≤ speed := by
  unfold envelope at nonzero
  split_ifs at nonzero with event
  · exact event
  · exact False.elim (nonzero rfl)

theorem le_envelope (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed : ℝ)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (bound : ∀ state, |q state| ≤ 1)
    (support : ∀ state, q state ≠ 0 →
      (originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge, ‖((originalRead tree d terminal state).1 edge).1 - centers edge‖ ≤ radius ∧
          ‖((originalRead tree d terminal state).1 edge).2‖ ≤ speed)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |q state| ≤ envelope tree d terminal tau centers radius speed state := by
  by_cases nonzero : q state ≠ 0
  · have member : originalRead tree d terminal state ∈ box tree d terminal tau centers radius speed := support state nonzero
    rw [envelope, ite_eq_left member]
    exact bound state
  · have zero : q state = 0 := not_not.mp nonzero
    rw [zero, abs_zero]
    rcases envelope_binary tree d terminal tau centers radius speed state with h | h
    · simpa only [h] using (le_refl (0 : ℝ))
    · simpa only [h] using (zero_le_one : (0 : ℝ) ≤ 1)

/-- Later native integration leaves the full earlier support factor fixed. -/
theorem envelope_reassemble_later (d : ℕ) (terminal later : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree later)
    (tau : PositiveLayerWidth) (centers : (terminalData tree terminal).incidence.Edge → Position d)
    (radius speed : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : ∀ part : TerminalComponent tree, Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (first second : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence) :
    envelope tree d terminal tau centers radius speed (reassemble tree d fixed inputs later first) =
      envelope tree d terminal tau centers radius speed (reassemble tree d fixed inputs later second) := by
  unfold envelope originalRead
  simp only [earlier_terminal_readback tree d fixed inputs later terminal before]

end
end Boltzmann.Molecule.Section14CausalSupportEnvelope
