module

public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# The actual 33A event as a causal local envelope

Keep the current terminal's phase/time box and the printed alternative:
distinct layers, separated fixed phases, or separated atom clocks. This
explicit indicator has no later-terminal dependence. It can therefore be
retained while later variables are integrated, and is the test supplied
to the actual 33A native gain for (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14CausalFarEnvelope
open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open Section14CausalNearEnvelope Section14TerminalTest
noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
  (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
  (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed epsilon upsilon : ℝ)
  (F G : (terminalData tree terminal).incidence.Atom)
  (first second : (terminalData tree terminal).incidence.Port)

private def nativeEvent :
    Set (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :=
  {state | (state.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
    ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed) ∧
    ((terminalData tree terminal).layers.atomLayer F ≠ (terminalData tree terminal).layers.atomLayer G ∨
      epsilon ^ (1 - upsilon) ≤
        max ‖(state.1 ((terminalData tree terminal).incidence.portEdge first)).1 -
            (state.1 ((terminalData tree terminal).incidence.portEdge second)).1‖
          ‖(state.1 ((terminalData tree terminal).incidence.portEdge first)).2 -
            (state.1 ((terminalData tree terminal).incidence.portEdge second)).2‖ ∨
      epsilon ^ upsilon ≤ |state.2 F - state.2 G|)}

private theorem measurableSet_nativeEvent :
    MeasurableSet (nativeEvent tree d terminal tau centers radius speed epsilon upsilon F G first second) := by
  have spatial (edge : (terminalData tree terminal).incidence.Edge) :
      MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence |
        ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed} := by
    have position : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
        (terminalData tree terminal).incidence => ‖(state.1 edge).1 - centers edge‖) := by fun_prop
    have velocity : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
        (terminalData tree terminal).incidence => ‖(state.1 edge).2‖) := by fun_prop
    exact (measurableSet_le position measurable_const).inter (measurableSet_le velocity measurable_const)
  have allSpatial : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree terminal).incidence | ∀ edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter spatial
  have phaseGap : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree terminal).incidence =>
      max ‖(state.1 ((terminalData tree terminal).incidence.portEdge first)).1 -
          (state.1 ((terminalData tree terminal).incidence.portEdge second)).1‖
        ‖(state.1 ((terminalData tree terminal).incidence.portEdge first)).2 -
          (state.1 ((terminalData tree terminal).incidence.portEdge second)).2‖) := by fun_prop
  have timeGap : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree terminal).incidence => |state.2 F - state.2 G|) := by fun_prop
  have layers : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree terminal).incidence |
      (terminalData tree terminal).layers.atomLayer F ≠ (terminalData tree terminal).layers.atomLayer G} := by
    by_cases same : (terminalData tree terminal).layers.atomLayer F = (terminalData tree terminal).layers.atomLayer G
    · simp only [same, ne_eq, not_true_eq_false, Set.ofPred_false]
      exact MeasurableSet.empty
    · simp only [same, ne_eq, not_false_eq_true, Set.ofPred_true]
      exact MeasurableSet.univ
  exact (((measurableSet_definition73RealAssociatedTimeDomain _ _).preimage measurable_snd).inter allSpatial).inter
    (layers.union ((measurableSet_le measurable_const phaseGap).union (measurableSet_le measurable_const timeGap)))

def envelope (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if originalRead tree d terminal state ∈
    nativeEvent tree d terminal tau centers radius speed epsilon upsilon F G first second then 1 else 0

theorem measurable_envelope :
    Measurable (envelope tree d terminal tau centers radius speed epsilon upsilon F G first second) :=
  Measurable.ite ((measurableSet_nativeEvent tree d terminal tau centers radius speed epsilon upsilon F G
    first second).preimage (measurable_originalRead tree d terminal)) measurable_const measurable_const

theorem envelope_nonnegative_le_one (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ envelope tree d terminal tau centers radius speed epsilon upsilon F G first second state ∧
      |envelope tree d terminal tau centers radius speed epsilon upsilon F G first second state| ≤ 1 := by
  unfold envelope
  split_ifs <;> norm_num

theorem envelope_support (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (nonzero : envelope tree d terminal tau centers radius speed epsilon upsilon F G first second state ≠ 0) :
    ((originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
      ∀ edge, ‖((originalRead tree d terminal state).1 edge).1 - centers edge‖ ≤ radius ∧
        ‖((originalRead tree d terminal state).1 edge).2‖ ≤ speed) ∧
    ((terminalData tree terminal).layers.atomLayer F ≠ (terminalData tree terminal).layers.atomLayer G ∨
      epsilon ^ (1 - upsilon) ≤
        max ‖((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge first)).1 -
            ((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge second)).1‖
          ‖((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge first)).2 -
            ((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge second)).2‖ ∨
      epsilon ^ upsilon ≤ |(originalRead tree d terminal state).2 F - (originalRead tree d terminal state).2 G|) := by
  unfold envelope at nonzero
  split_ifs at nonzero with event
  · exact event
  · exact False.elim (nonzero rfl)

/-- Pointwise domination from the actual local support and printed far
alternative; no integral estimate or source identity is a premise. -/
theorem le_envelope
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (bound : ∀ state, |q state| ≤ 1)
    (support : ∀ state, q state ≠ 0 →
      (originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge, ‖((originalRead tree d terminal state).1 edge).1 - centers edge‖ ≤ radius ∧
          ‖((originalRead tree d terminal state).1 edge).2‖ ≤ speed)
    (far : ∀ state, q state ≠ 0 →
      (terminalData tree terminal).layers.atomLayer F ≠ (terminalData tree terminal).layers.atomLayer G ∨
        epsilon ^ (1 - upsilon) ≤
          max ‖((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge first)).1 -
              ((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge second)).1‖
            ‖((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge first)).2 -
              ((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge second)).2‖ ∨
        epsilon ^ upsilon ≤ |(originalRead tree d terminal state).2 F - (originalRead tree d terminal state).2 G|)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |q state| ≤ envelope tree d terminal tau centers radius speed epsilon upsilon F G first second state := by
  by_cases nonzero : q state ≠ 0
  · rw [envelope, ite_eq_left ⟨support state nonzero, far state nonzero⟩]
    exact bound state
  · rw [not_not] at nonzero
    rw [nonzero, abs_zero]
    exact (envelope_nonnegative_le_one tree d terminal tau centers radius speed epsilon upsilon F G first second state).1

/-- Every later substitution preserves the same 33A envelope, including
its two atom clocks and inherited fixed positions and velocities. -/
theorem envelope_reassemble_later (later : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree later)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : ∀ part : TerminalComponent tree, Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (one two : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence) :
    envelope tree d terminal tau centers radius speed epsilon upsilon F G first second
        (reassemble tree d fixed inputs later one) =
      envelope tree d terminal tau centers radius speed epsilon upsilon F G first second
        (reassemble tree d fixed inputs later two) := by
  unfold envelope originalRead
  rw [earlier_terminal_readback tree d fixed inputs later terminal before one,
    earlier_terminal_readback tree d fixed inputs later terminal before two]

end
end Boltzmann.Molecule.Section14CausalFarEnvelope
