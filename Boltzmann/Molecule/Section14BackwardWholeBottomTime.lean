module

public import Boltzmann.Molecule.Section14BackwardLastTwist
public import Boltzmann.Molecule.Definition73TerminalRawChartIntegration

/-!
# Proposition 14.2: the full raw backward law for bottom/time tests

Use the existing exact terminal chart to retain every original bottom end
and every original atom time. The terminal output pair is absent from this
test, so the actual full backward recursion inherits the two-free-top
identity with every complementary original line fixed pointwise. The last
index is the actual whole atom count, not a truncated-history surrogate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor BackwardPrefixJoint
open FixedTopLiveLineSurface RegularJointBackwardAssembly TerminalFixedTopRawSurface
open TerminalRawChartIntegration
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def historyBottomTime (schedule : M.Definition73AtomLinearization)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M (index.val + 1)) :
    Definition73BottomEndPhaseConfiguration d M × (M.Atom → ℝ) :=
  (history.1, fun atom => (history.2 (Fin.cast last.symm (schedule.indexOf atom))).2)

private theorem measurable_historyBottomTime (schedule : M.Definition73AtomLinearization)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount) :
    Measurable (historyBottomTime (d := d) schedule index last) := by
  unfold historyBottomTime
  fun_prop

private theorem terminal_bottom_time (schedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M (index.val + 1)) :
    let state := terminalRawChart schedule path presentations index last history
    (definition73BottomEndPhaseRestriction state.1, state.2) =
      historyBottomTime schedule index last history := by
  exact congrArg (fun full : Definition73BottomEndPhaseConfiguration d M ×
    (M.Atom → Definition73LocalPhaseTimeOutput d) => (full.1, fun atom => (full.2 atom).2))
      (terminalRawChart_coordinates schedule path presentations index last history)

private theorem erase_last_output (schedule : M.Definition73AtomLinearization)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M (index.val + 1)) :
    historyBottomTime schedule index last
      (definition73GrowingHistoryAppend index.val
        ((section14PastWithLastTime history).1, ((0, 0), (section14PastWithLastTime history).2))) =
      historyBottomTime schedule index last history := by
  apply Prod.ext
  · rfl
  · funext atom
    unfold historyBottomTime definition73GrowingHistoryAppend section14PastWithLastTime
    dsimp only
    generalize Fin.cast last.symm (schedule.indexOf atom) = position
    cases position using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]

private theorem raw_bottom_time_lintegral
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    {Q : Definition73BottomEndPhaseConfiguration d M × (M.Atom → ℝ) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (definition73BottomEndPhaseRestriction state.1, state.2)
      ∂backwardRegularStateKernel schedule path presentations epsilon top) =
      ∫⁻ history, Q (historyBottomTime schedule index last history)
        ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) top := by
  have hraw : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      Q (definition73BottomEndPhaseRestriction state.1, state.2)) :=
    hQ.comp ((measurable_definition73BottomEndPhaseRestriction.comp
      measurable_fst).prodMk measurable_snd)
  rw [lintegral_backwardRegularStateKernel_terminalRawChart
    schedule path presentations index last epsilon top hraw]
  apply lintegral_congr
  intro history
  exact congrArg Q (terminal_bottom_time schedule path presentations index last history)

/-- The actual FULL backward raw-state kernels agree on original bottom
and all-time tests after averaging the selected two free top phases, at
every value of all other original top lines. -/
theorem section14_backward_whole_bottom_time_twist
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (current : M.Atom)
    (last : (schedule.indexOf current).val + 1 = M.atomCount)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).1
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).2)
    {Q : Definition73BottomEndPhaseConfiguration d M × (M.Atom → ℝ) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let index := schedule.indexOf current
    let owners := actualBottomOwnerPair schedule presentations index
    let distinct := actualBottomOwnerPair_distinct schedule path presentations index
    (∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ state,
      Q (definition73BottomEndPhaseRestriction state.1, state.2)
        ∂backwardRegularStateKernel schedule path presentations epsilon
          (topState owners.1 owners.2 distinct top.2 spectators top.1)) =
      ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ state,
      Q (definition73BottomEndPhaseRestriction state.1, state.2)
        ∂backwardRegularStateKernel (schedule.section14Twist current)
          (M.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) epsilon
          (topState owners.1 owners.2 distinct top.2 spectators top.1) := by
  dsimp only
  let index := schedule.indexOf current
  let Phi : Definition73GrowingHistoryPrefix d M index.val × ℝ → ℝ≥0∞ := fun data =>
    Q (historyBottomTime schedule index last
      (definition73GrowingHistoryAppend index.val (data.1, ((0, 0), data.2))))
  have hPhi : Measurable Phi :=
    hQ.comp ((measurable_historyBottomTime schedule index last).comp
      ((measurable_definition73GrowingHistoryAppend index.val).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))
  have factor (history : Definition73GrowingHistoryPrefix d M (index.val + 1)) :
      Phi (section14PastWithLastTime history) = Q (historyBottomTime schedule index last history) :=
    congrArg Q (erase_last_output schedule index last history)
  have equal := section14_backward_prefix_twist_two_top_average
    schedule path presentations current hd positiveEpsilon spectators hPhi
  simp_rw [factor] at equal
  let owners := actualBottomOwnerPair schedule presentations index
  let distinct := actualBottomOwnerPair_distinct schedule path presentations index
  have first := lintegral_congr (μ := (volume : Measure (PhasePoint d × PhasePoint d)))
    (fun pair : PhasePoint d × PhasePoint d => raw_bottom_time_lintegral
      schedule path presentations index last epsilon
      (topState owners.1 owners.2 distinct pair.2 spectators pair.1) hQ)
  have second := lintegral_congr (μ := (volume : Measure (PhasePoint d × PhasePoint d)))
    (fun pair : PhasePoint d × PhasePoint d => raw_bottom_time_lintegral
      (schedule.section14Twist current) (M.section14TwistAt_linePath path current)
      (fun atom => (presentations atom).section14Twist current) index last epsilon
      (topState owners.1 owners.2 distinct pair.2 spectators pair.1) (Q := Q) hQ)
  exact first.trans (equal.trans second.symm)

end

end Boltzmann.Molecule
