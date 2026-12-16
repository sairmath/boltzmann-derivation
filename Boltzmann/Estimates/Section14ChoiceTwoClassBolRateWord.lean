module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateFold
public import Boltzmann.Molecule.Section14SelectedNativeIntegration
public import Boltzmann.Molecule.Section14CausalNearEnvelope
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder

/-!
# The ordered terminal integral as a word fold (node B5)

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7) (the cutting order and
the iterated integral of the terminal pieces, printed pp. 72--74), Section
9.2 Part 3 ((9.66)) and Section 14.3 Point 5 (printed pp. 176--177).

The ordered integral `Section14SelectedNativeIntegration.orderedIntegral` of a
cut tree, with every terminal integrated against its own kernel at its
inherited boundary in the terminal execution order, is the word fold
`block_clock_fold_le` acts on (`orderedIntegral_eq_foldr`): the state is the
family of terminal inputs, a step replaces one terminal's input.

A terminal factor that reads only the terminal's own current state
(`localFactor`) is causal (`localFactor_update_later`) and, at the step of its
terminal, reads back the integrated local state almost surely
(`localFactor_update_self_ae`), so leaf bounds on the terminal kernels give the
step bounds of the fold (`lintegral_localFactor_update_self`).

`ordered_word_le` is `block_clock_fold_le` for the ordered integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory ProbabilityTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality ActualTerminalCoordinateChart ActualCutTreeRegularContact
open Section14SelectedNativeIntegration
open scoped ENNReal

noncomputable section

section Word

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)

/-- The terminal state read on the reassembled original input is the
terminal's current state. -/
theorem originalRead_originalState (inputs : Inputs tree d) (t : TerminalComponent tree) :
    Section14CausalNearEnvelope.originalRead tree d t (originalState tree d fixed inputs) =
      currentState tree d fixed inputs t := by
  let source := (terminalMeasurableEquiv tree d).symm inputs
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
    (definition73RestrictStarPhase d data.incidence (definition73GlueFixedPhase d data.incidence fixed source.1),
      source.2) t = currentState tree d fixed inputs t
  rw [fixedRead, starRead]
  have chart : terminalMeasurableEquiv tree d source = inputs :=
    (terminalMeasurableEquiv tree d).apply_symm_apply inputs
  change (definition73GlueFixedPhase d (terminalData tree t).incidence
    (terminalFixedParameters tree d fixed (terminalMeasurableEquiv tree d source) t)
    (terminalMeasurableEquiv tree d source t).1, (terminalMeasurableEquiv tree d source t).2) = _
  rw [chart]
  rfl

/-- Replacing a terminal's input by a state on its boundary fiber makes that
state the terminal's current state. -/
theorem currentState_update_self (inputs : Inputs tree d) (t : TerminalComponent tree)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence)
    (boundary : definition73RestrictFixedPhase d (terminalData tree t).incidence state.1 =
      terminalFixedParameters tree d fixed inputs t) :
    currentState tree d fixed (update tree d inputs t state) t = state := by
  rw [← originalRead_originalState, originalState_update]
  exact Section14TerminalTest.readback tree d fixed inputs t state boundary

/-- Replacing a terminal that is not earlier leaves the current state of `t`
unchanged. -/
theorem currentState_update_other (inputs : Inputs tree d) {t other : TerminalComponent tree}
    (different : other ≠ t) (notEarlier : ¬ terminalEquivFin tree other < terminalEquivFin tree t)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree other).incidence) :
    currentState tree d fixed (update tree d inputs other state) t = currentState tree d fixed inputs t := by
  have sameFixed : terminalFixedParameters tree d fixed (update tree d inputs other state) t =
      terminalFixedParameters tree d fixed inputs t := by
    apply terminalFixedParameters_eq_of_prefix
    intro earlier before
    have differentEarlier : earlier ≠ other := by
      intro same
      subst same
      exact notEarlier before
    exact Function.update_of_ne differentEarlier _ _
  have sameInput : update tree d inputs other state t = inputs t :=
    Function.update_of_ne (Ne.symm different) _ _
  unfold currentState
  rw [sameFixed, sameInput]

/-- The ordered integral is the word fold of `block_clock_fold_le`. -/
theorem orderedIntegral_eq_foldr (epsilon : ℝ)
    (kernel : (t : TerminalComponent tree) → Kernel
      (Definition73FixedPhaseConfiguration d (terminalData tree t).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence))
    (order : List (TerminalComponent tree))
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) (inputs : Inputs tree d) :
    orderedIntegral tree d id epsilon kernel fixed order G inputs =
      order.foldr (foldStep (fun t x => kernel t (terminalFixedParameters tree d fixed x t))
          (fun t x y => update tree d x t y)
          (fun t => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon)))
        (fun x => G (originalState tree d fixed x)) inputs := rfl

/-- A terminal factor reading only the terminal's current state. -/
def localFactor (t : TerminalComponent tree)
    (g : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (inputs : Inputs tree d) : ℝ≥0∞ :=
  g (currentState tree d fixed inputs t)

/-- A local factor is unchanged by replacing a later terminal. -/
theorem localFactor_update_later {t other : TerminalComponent tree}
    (before : terminalEquivFin tree t < terminalEquivFin tree other)
    (g : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (inputs : Inputs tree d)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree other).incidence) :
    localFactor tree d fixed t g (update tree d inputs other state) = localFactor tree d fixed t g inputs := by
  unfold localFactor
  rw [currentState_update_other tree d fixed inputs (fun same => by subst same; exact lt_irrefl _ before)
    (fun after => lt_asymm before after) state]

/-- A local factor at the step of its terminal reads the integrated state,
almost surely for a kernel carried by the boundary fiber. -/
theorem localFactor_update_self_ae (t : TerminalComponent tree)
    (g : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (inputs : Inputs tree d)
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence))
    (carried : ∀ᵐ state ∂mu, definition73RestrictFixedPhase d (terminalData tree t).incidence state.1 =
      terminalFixedParameters tree d fixed inputs t) :
    ∀ᵐ state ∂mu, localFactor tree d fixed t g (update tree d inputs t state) = g state := by
  filter_upwards [carried] with state boundary
  unfold localFactor
  rw [currentState_update_self tree d fixed inputs t state boundary]

/-- The step integral of a local factor (times a test of the integrated state)
is the leaf integral. -/
theorem lintegral_localFactor_update_self (t : TerminalComponent tree)
    (g : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (inputs : Inputs tree d)
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence))
    (carried : ∀ᵐ state ∂mu, definition73RestrictFixedPhase d (terminalData tree t).incidence state.1 =
      terminalFixedParameters tree d fixed inputs t)
    (F : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞) :
    ∫⁻ state, F state * localFactor tree d fixed t g (update tree d inputs t state) ∂mu =
      ∫⁻ state, F state * g state ∂mu := by
  apply lintegral_congr_ae
  filter_upwards [localFactor_update_self_ae tree d fixed t g inputs mu carried] with state same
  rw [same]

/-- The update of the integrated terminal is measurable in the integrated state. -/
theorem measurable_update_step (inputs : Inputs tree d) (t : TerminalComponent tree) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence =>
      update tree d inputs t state) := by
  have localInput : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence =>
      (definition73RestrictStarPhase d (terminalData tree t).incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk measurable_snd
  exact (_root_.measurable_update inputs).comp localInput

/-- The clocks of a single-atom word: the time of a chosen atom of each terminal. -/
def wordClock (clockAtom : (t : TerminalComponent tree) → (terminalData tree t).incidence.Atom)
    (inputs : Inputs tree d) : TerminalComponent tree → ℝ :=
  fun t => (inputs t).2 (clockAtom t)

theorem wordClock_update (clockAtom : (t : TerminalComponent tree) → (terminalData tree t).incidence.Atom)
    (inputs : Inputs tree d) (t : TerminalComponent tree)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :
    wordClock tree d clockAtom (update tree d inputs t state) =
      Function.update (wordClock tree d clockAtom inputs) t (state.2 (clockAtom t)) := by
  funext other
  by_cases same : other = t
  · subst same
    simp only [wordClock, update, Function.update_self]
  · simp only [wordClock, update, Function.update_of_ne same]

/-- **The ordered integral of a single-atom word** (`block_clock_fold_le` for
the terminal execution order). -/
theorem ordered_word_le (epsilon : ℝ)
    (kernel : (t : TerminalComponent tree) → Kernel
      (Definition73FixedPhaseConfiguration d (terminalData tree t).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence))
    (E : TerminalComponent tree → Inputs tree d → ℝ≥0∞) (finite : ∀ t x, E t x ≠ ⊤)
    (measurableE : ∀ t x, Measurable (fun y => E t (update tree d x t y)))
    (causal : ∀ t other, terminalEquivFin tree t < terminalEquivFin tree other →
      ∀ x y, E t (update tree d x other y) = E t x)
    (clockAtom : (t : TerminalComponent tree) → (terminalData tree t).incidence.Atom)
    (three : Finset (TerminalComponent tree)) (mass : ℝ≥0∞) (finiteMass : mass ≠ ⊤)
    (B : TerminalComponent tree → ℝ≥0∞) (finiteB : ∀ t, B t ≠ ⊤) (unitThree : ∀ t, t ∈ three → B t = 1)
    (blocks : List (WordBlock (TerminalComponent tree)))
    (steps : wordSteps blocks = ActualTerminalExecutionOrder.terminalExecutionOrder tree)
    (singleBound : ∀ t, WordBlock.single t ∈ blocks → t ∉ three → ∀ x,
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ y, E t (update tree d x t y) ∂kernel t (terminalFixedParameters tree d fixed x t)) ≤ B t)
    (threeBound : ∀ t, t ∈ three → ∀ x (G : ℝ → ℝ≥0∞), Measurable G →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ y, G (y.2 (clockAtom t)) * E t (update tree d x t y)
          ∂kernel t (terminalFixedParameters tree d fixed x t)) ≤ (∫⁻ s : ℝ, G s ∂volume) * mass)
    (pairOutside : ∀ i j, WordBlock.pair i j ∈ blocks → i ∉ three ∧ j ∉ three)
    (pairMeasurable : ∀ i j, WordBlock.pair i j ∈ blocks → ∀ x,
      Measurable (fun y => E i (update tree d x i y) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree j).incidence epsilon) *
          ∫⁻ y', E j (update tree d (update tree d x i y) j y')
            ∂kernel j (terminalFixedParameters tree d fixed (update tree d x i y) j))))
    (pairBound : ∀ i j, WordBlock.pair i j ∈ blocks → ∀ x,
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree i).incidence epsilon) *
        (∫⁻ y, E i (update tree d x i y) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree j).incidence epsilon) *
            ∫⁻ y', E j (update tree d (update tree d x i y) j y')
              ∂kernel j (terminalFixedParameters tree d fixed (update tree d x i y) j))
          ∂kernel i (terminalFixedParameters tree d fixed x i)) ≤ B i * B j)
    (H : (TerminalComponent tree → ℝ) → ℝ≥0∞) (measurableH : Measurable H) (dependsH : DependsOn H three)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (dominated : ∀ x, G (originalState tree d fixed x) ≤
      C * (((wordSteps blocks).map (fun t => E t x)).prod * H (wordClock tree d clockAtom x)))
    (inputs : Inputs tree d) :
    orderedIntegral tree d id epsilon kernel fixed (ActualTerminalExecutionOrder.terminalExecutionOrder tree)
        G inputs ≤
      C * (((wordSteps blocks).map B).prod * (mass ^ ((wordSteps blocks).toFinset ∩ three).card *
        lmarginal (fun _ : TerminalComponent tree => (volume : Measure ℝ)) ((wordSteps blocks).toFinset ∩ three) H
          (wordClock tree d clockAtom inputs))) := by
  rw [orderedIntegral_eq_foldr, ← steps]
  have nodup : (wordSteps blocks).Nodup := by
    rw [steps]
    exact ActualTerminalExecutionOrder.nodup_terminalExecutionOrder tree
  have ordered : (wordSteps blocks).Pairwise
      (fun i j => (terminalEquivFin tree i : ℕ) < (terminalEquivFin tree j : ℕ)) := by
    rw [steps]
    unfold ActualTerminalExecutionOrder.terminalExecutionOrder
    rw [List.pairwise_ofFn]
    intro first second less
    simp only [Equiv.apply_symm_apply]
    exact less
  exact block_clock_fold_le (fun t => (terminalEquivFin tree t : ℕ))
    (fun t x => kernel t (terminalFixedParameters tree d fixed x t)) (fun t x y => update tree d x t y)
    (fun t => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon))
    E finite measurableE (fun t other less x y => causal t other (Fin.lt_def.mpr less) x y)
    (wordClock tree d clockAtom) (fun t y => y.2 (clockAtom t)) (fun i x y => wordClock_update tree d clockAtom x i y)
    three mass finiteMass B finiteB unitThree blocks singleBound threeBound pairOutside pairMeasurable
    pairBound nodup ordered H measurableH dependsH (fun x => G (originalState tree d fixed x)) C finiteC
    dominated inputs

end Word

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
