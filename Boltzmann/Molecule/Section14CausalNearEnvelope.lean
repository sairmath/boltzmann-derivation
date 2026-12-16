module

public import Boltzmann.Molecule.Section14EarlierTerminalReadback

/-!
# Measurable causal near envelopes for the actual Section 14 terminals

A near event compares two ports of the current terminal, or its free port
with a port at one STRICTLY earlier terminal. Combine precisely that event
with the actual local clock and phase box. The resulting indicator depends
only on the current and earlier terminal inputs. It majorizes the SAME
bounded original q on its actual support and survives replacement of any
later terminal unchanged. This is the event kept during reverse integration
for (14.28)/P6.1; it is not a source-composition premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14CausalNearEnvelope
open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualTerminalAllEdgeOrigin
open Section14TerminalTest
noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

/-- The literal alternative in the paper: another current port or one
port whose complete terminal precedes the current one. -/
abbrev NearLocation (terminal : TerminalComponent tree) :=
  (terminalData tree terminal).incidence.Port ⊕
    (Σ earlier : {part : TerminalComponent tree //
      terminalEquivFin tree part < terminalEquivFin tree terminal},
      (terminalData tree earlier.val).incidence.Port)

def originalRead (d : ℕ) (terminal : TerminalComponent tree)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence :=
  terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal

theorem measurable_originalRead (d : ℕ) (terminal : TerminalComponent tree) :
    Measurable (originalRead tree d terminal) := by
  have phases (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (edge : (terminalData tree terminal).incidence.Edge) :
      (originalRead tree d terminal state).1 edge = state.1 (terminalOriginalEdge tree terminal edge) := by
    rw [originalRead, terminalState_phase_eq_original]
    have glue := congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)).apply_symm_apply
        ⟨state.1, fun _ => rfl⟩)
    exact congrFun glue _
  have phaseMeasurable : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      (originalRead tree d terminal state).1) := by
    apply measurable_pi_iff.mpr
    intro edge
    simp_rw [phases]
    exact (measurable_pi_apply _).comp measurable_fst
  have inputMeasurable : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      (definition73RestrictStarPhase d data.incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d data.incidence).comp measurable_fst).prodMk measurable_snd
  exact phaseMeasurable.prodMk
    (((measurable_pi_apply terminal).comp ((terminalMeasurableEquiv tree d).measurable.comp inputMeasurable)).snd)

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

def comparator (d : ℕ) (terminal : TerminalComponent tree) (location : NearLocation tree terminal)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : Position d :=
  match location with
  | .inl port => ((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge port)).1
  | .inr ⟨earlier, port⟩ =>
      ((originalRead tree d earlier.val state).1 ((terminalData tree earlier.val).incidence.portEdge port)).1

private theorem measurable_comparator (d : ℕ) (terminal : TerminalComponent tree)
    (location : NearLocation tree terminal) : Measurable (comparator tree d terminal location) := by
  cases location with
  | inl port => exact ((measurable_pi_apply _).comp (measurable_originalRead tree d terminal).fst).fst
  | inr earlier =>
      exact ((measurable_pi_apply _).comp (measurable_originalRead tree d earlier.1.val).fst).fst

/-- The local phase/time box and a single causal near event, before any
integration or original test is chosen. -/
def envelope (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed threshold : ℝ)
    (port : (terminalData tree terminal).incidence.Port) (location : NearLocation tree terminal)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if originalRead tree d terminal state ∈ box tree d terminal tau centers radius speed ∧
    ‖((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge port)).1 -
      comparator tree d terminal location state‖ ≤ threshold then 1 else 0

theorem measurable_envelope (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed threshold : ℝ)
    (port : (terminalData tree terminal).incidence.Port) (location : NearLocation tree terminal) :
    Measurable (envelope tree d terminal tau centers radius speed threshold port location) := by
  apply Measurable.ite
  · exact ((measurableSet_box tree d terminal tau centers radius speed).preimage
      (measurable_originalRead tree d terminal)).inter
      (measurableSet_le ((((measurable_pi_apply _).comp (measurable_originalRead tree d terminal).fst).fst.sub
        (measurable_comparator tree d terminal location)).norm) measurable_const)
  · exact measurable_const
  · exact measurable_const

theorem envelope_nonnegative_le_one (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed threshold : ℝ)
    (port : (terminalData tree terminal).incidence.Port) (location : NearLocation tree terminal)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ envelope tree d terminal tau centers radius speed threshold port location state ∧
      |envelope tree d terminal tau centers radius speed threshold port location state| ≤ 1 := by
  unfold envelope
  split_ifs <;> norm_num

/-- Nonzero envelope retains precisely the native support and near event
needed by the existing Three source estimates. -/
theorem envelope_support (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed threshold : ℝ)
    (port : (terminalData tree terminal).incidence.Port) (location : NearLocation tree terminal)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (nonzero : envelope tree d terminal tau centers radius speed threshold port location state ≠ 0) :
    ((originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
      ∀ edge, ‖((originalRead tree d terminal state).1 edge).1 - centers edge‖ ≤ radius ∧
        ‖((originalRead tree d terminal state).1 edge).2‖ ≤ speed) ∧
    ‖((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge port)).1 -
      comparator tree d terminal location state‖ ≤ threshold := by
  unfold envelope at nonzero
  split_ifs at nonzero with event
  · exact event
  · exact False.elim (nonzero rfl)

/-- The unchanged original bounded test is dominated by this causal event
on its own support; no product or conditional integral bound is assumed. -/
theorem le_envelope (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed threshold : ℝ)
    (port : (terminalData tree terminal).incidence.Port) (location : NearLocation tree terminal)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (bound : ∀ state, |q state| ≤ 1)
    (support : ∀ state, q state ≠ 0 →
      (originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge, ‖((originalRead tree d terminal state).1 edge).1 - centers edge‖ ≤ radius ∧
          ‖((originalRead tree d terminal state).1 edge).2‖ ≤ speed)
    (near : ∀ state, q state ≠ 0 →
      ‖((originalRead tree d terminal state).1 ((terminalData tree terminal).incidence.portEdge port)).1 -
        comparator tree d terminal location state‖ ≤ threshold)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |q state| ≤ envelope tree d terminal tau centers radius speed threshold port location state := by
  by_cases nonzero : q state ≠ 0
  · rw [envelope, ite_eq_left ⟨support state nonzero, near state nonzero⟩]
    exact bound state
  · rw [not_not] at nonzero
    rw [nonzero, abs_zero]
    exact (envelope_nonnegative_le_one tree d terminal tau centers radius speed threshold port location state).1

/-- A later native integration cannot alter this envelope: both ports
and its entire clock/phase box belong to the earlier prefix. -/
theorem envelope_reassemble_later (d : ℕ) (terminal later : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree later)
    (tau : PositiveLayerWidth) (centers : (terminalData tree terminal).incidence.Edge → Position d)
    (radius speed threshold : ℝ) (port : (terminalData tree terminal).incidence.Port)
    (location : NearLocation tree terminal) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : ∀ part : TerminalComponent tree, Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (first second : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence) :
    envelope tree d terminal tau centers radius speed threshold port location
        (reassemble tree d fixed inputs later first) =
      envelope tree d terminal tau centers radius speed threshold port location
        (reassemble tree d fixed inputs later second) := by
  have current := earlier_terminal_readback tree d fixed inputs later terminal before
  unfold envelope comparator originalRead
  simp only [current]
  cases location with
  | inl other => rfl
  | inr other =>
      have prior := earlier_terminal_readback tree d fixed inputs later other.1.val (lt_trans other.1.property before)
      simp only [prior]

end
end Boltzmann.Molecule.Section14CausalNearEnvelope
