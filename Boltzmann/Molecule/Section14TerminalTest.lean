module

public import Boltzmann.Molecule.Section14NativeTerminalSupport

/-!
# Local terminal tests of the same Section 14 case observable

Replace only the current terminal's integrated coordinates in the actual
inverse chart. Causality keeps its fixed tuple unchanged. Restrict the
resulting test to that literal fixed fiber, so global support bounds hold
even off the singular native measure. This supplies the measurable tests
used by the existing local estimates, without a cut-composition premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)
  (inputs : ∀ terminal : TerminalComponent tree,
    Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
  (terminal : TerminalComponent tree)

/-- Reassemble the same original state after replacing just the current
terminal's star/time input. The supplied original fixed phases remain. -/
def reassemble (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  let source := (terminalMeasurableEquiv tree d).symm (Function.update inputs terminal
    (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2))
  (definition73GlueFixedPhase d data.incidence fixed source.1, source.2)

private theorem measurable_reassemble : Measurable (reassemble tree d fixed inputs terminal) := by
  have localInput : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence =>
      (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk measurable_snd
  have source := (terminalMeasurableEquiv tree d).symm.measurable.comp
    ((measurable_update inputs).comp localInput)
  exact ((measurable_definition73GlueFixedPhase d data.incidence fixed).comp source.fst).prodMk source.snd

/-- The actual replacement reads back the complete local state at its
literal supplied fixed fiber. The existing proof also serves supported
terminal amplitudes in the Section14 reverse integral. -/
theorem readback
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (boundary : definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 =
      terminalFixedParameters tree d fixed inputs terminal) :
    let whole := reassemble tree d fixed inputs terminal state
    terminalState tree d (definition73RestrictFixedPhase d data.incidence whole.1)
      (definition73RestrictStarPhase d data.incidence whole.1, whole.2) terminal = state := by
  let updated := Function.update inputs terminal
    (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2)
  let source := (terminalMeasurableEquiv tree d).symm updated
  have sameFixed : terminalFixedParameters tree d fixed updated terminal =
      terminalFixedParameters tree d fixed inputs terminal := by
    apply terminalFixedParameters_eq_of_prefix
    intro earlier before
    have different : earlier ≠ terminal := fun equal => by subst earlier; exact (lt_irrefl _ before)
    exact Function.update_of_ne different _ _
  have fixedRead : definition73RestrictFixedPhase d data.incidence
      (definition73GlueFixedPhase d data.incidence fixed source.1) = fixed := by
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d data.incidence fixed source.1 edge
  have starRead : definition73RestrictStarPhase d data.incidence
      (definition73GlueFixedPhase d data.incidence fixed source.1) = source.1 := by
    funext edge
    exact definition73GlueFixedPhase_apply_star d data.incidence fixed source.1 edge
  change terminalState tree d
    (definition73RestrictFixedPhase d data.incidence (definition73GlueFixedPhase d data.incidence fixed source.1))
    (definition73RestrictStarPhase d data.incidence (definition73GlueFixedPhase d data.incidence fixed source.1), source.2)
    terminal = state
  rw [fixedRead, starRead]
  change (definition73GlueFixedPhase d (terminalData tree terminal).incidence
    (terminalFixedParameters tree d fixed (terminalMeasurableEquiv tree d source) terminal)
    (terminalMeasurableEquiv tree d source terminal).1,
    (terminalMeasurableEquiv tree d source terminal).2) = state
  have chart : terminalMeasurableEquiv tree d source = updated := (terminalMeasurableEquiv tree d).apply_symm_apply updated
  rw [chart, sameFixed, ← boundary]
  have current : updated terminal =
      (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2) :=
    by simp only [updated, Function.update_self]
  rw [current]
  refine Prod.ext ?_ rfl
  exact congrArg Subtype.val
    ((definition73StarPhaseFixedFiberMeasurableEquiv d (terminalData tree terminal).incidence
      (definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1)).apply_symm_apply
        ⟨state.1, fun _ => rfl⟩)

/-- The same bounded original case yields a measurable local test with
exact fiber readback and genuine global terminal support. It is therefore
eligible for the existing every-fixed-input local integral estimates. -/
theorem exists_supported_terminal_test
    (tau : PositiveLayerWidth) (centers : (terminalData tree terminal).incidence.Edge → Position d)
    (radius speed : ℝ)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ) (measurableQ : Measurable q)
    (bounded : ∀ state, 0 ≤ q state ∧ |q state| ≤ 1)
    (support : ∀ state, q state ≠ 0 →
      let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
      value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
      ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(value.1 edge).2‖ ≤ speed) :
    ∃ test : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ,
      Measurable test ∧ (∀ state, 0 ≤ test state ∧ |test state| ≤ 1) ∧
      (∀ state, test state ≠ 0 →
        state.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
        ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed) ∧
      (∀ state, test state ≠ 0 →
        let whole := reassemble tree d fixed inputs terminal state
        q whole ≠ 0 ∧
          terminalState tree d (definition73RestrictFixedPhase d data.incidence whole.1)
            (definition73RestrictStarPhase d data.incidence whole.1, whole.2) terminal = state) ∧
      ∀ state, definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 =
        terminalFixedParameters tree d fixed inputs terminal →
        test state = q (reassemble tree d fixed inputs terminal state) := by
  let fiber : Set (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :=
    {state | definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 =
      terminalFixedParameters tree d fixed inputs terminal}
  have measurableFiber : MeasurableSet fiber :=
    measurableSet_eq_fun ((measurable_definition73RestrictFixedPhase d _).comp measurable_fst) measurable_const
  let test := fiber.indicator (fun state => q (reassemble tree d fixed inputs terminal state))
  refine ⟨test, (measurableQ.comp (measurable_reassemble tree d fixed inputs terminal)).indicator measurableFiber, ?_, ?_, ?_, ?_⟩
  · intro state
    by_cases member : state ∈ fiber
    · rw [show test state = q (reassemble tree d fixed inputs terminal state) from Set.indicator_of_mem member _]
      exact bounded _
    · rw [show test state = 0 from Set.indicator_of_notMem member _]
      exact ⟨le_rfl, by norm_num⟩
  · intro state nonzero
    have member : state ∈ fiber := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have same : test state = q (reassemble tree d fixed inputs terminal state) := Set.indicator_of_mem member _
    have supported := support _ (same ▸ nonzero)
    have recovered := readback tree d fixed inputs terminal state member
    dsimp only at supported recovered
    rwa [recovered] at supported
  · intro state nonzero
    have member : state ∈ fiber := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have same : test state = q (reassemble tree d fixed inputs terminal state) :=
      Set.indicator_of_mem member _
    exact ⟨same ▸ nonzero, readback tree d fixed inputs terminal state member⟩
  · intro state member
    exact Set.indicator_of_mem (show state ∈ fiber from member) _

end
end Boltzmann.Molecule.Section14TerminalTest
