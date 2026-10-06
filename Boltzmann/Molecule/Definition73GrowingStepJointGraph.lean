module

public import Boltzmann.Molecule.Definition73LiveLineJointReversal

/-!
# The actual one-step law retains its entire growing history

Locked source: Definition 7.3 and the finite local construction of
Proposition 7.5, printed pages 64--67. Reading the next live configuration
and the COMPLETE next history from the actual step kernel is equivalent
to the genuine forward live kernel followed by literal history append.
The appended output pair is recovered from the two actual owner lines;
the original event time is not dropped. Every original bottom label and
every earlier output/time remain in the same history carrier.

This is a graph-law identity at EVERY previous history, including histories
of zero contact mass. It does not substitute an ordinary-volume law for a
singular prefix and assumes no prefix support, marginal, Markov property
or physical realization. All real epsilon, dimensions and empty carriers
are retained wherever the supplied actual atom index exists.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory LiveLineJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Exact next-step GRAPH law, retaining the entire next history alongside
the actual live configuration. The right-hand history is reconstructed
from the actual updated owner pair and the SAME signed output time. -/
theorem growingHistoryStep_joint_eq_forwardLive
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (earlier : Definition73GrowingHistoryPrefix d M index.val) :
    let presentation := presentations (schedule.atomAt index)
    let first := M.lineOfEdge (M.portEdge presentation.bottomFirst)
    let second := M.lineOfEdge (M.portEdge presentation.bottomSecond)
    let pair : M.BottomPortPair (schedule.atomAt index) :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    (schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon earlier).map
        (fun later : Definition73GrowingHistoryPrefix d M (index.val + 1) =>
          (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
            (Nat.succ_le_of_lt index.isLt) later, later)) =
      (forwardLiveLineKernel first second (pair.lineOfPortEdge_ne hpath)
        (M.atomKind (schedule.atomAt index)) epsilon
        (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
          (Nat.le_of_lt index.isLt) earlier)).map
          (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
            (output.2, definition73GrowingHistoryAppend index.val
              (earlier, ((output.2 first, output.2 second), output.1)))) := by
  dsimp only
  let presentation := presentations (schedule.atomAt index)
  let first := M.lineOfEdge (M.portEdge presentation.bottomFirst)
  let second := M.lineOfEdge (M.portEdge presentation.bottomSecond)
  let pair : M.BottomPortPair (schedule.atomAt index) :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  let live := schedule.definition73GrowingLivePhaseReader hpath presentations index.val
    (Nat.le_of_lt index.isLt) earlier
  have hgraph : Measurable (fun later : Definition73GrowingHistoryPrefix d M (index.val + 1) =>
      (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) later, later)) :=
    (schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt)).prodMk measurable_id
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (earlier, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  have hreconstruct : Measurable (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
      (output.2, definition73GrowingHistoryAppend index.val
        (earlier, ((output.2 first, output.2 second), output.1)))) := by
    have hout : Measurable (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
        (earlier, ((output.2 first, output.2 second), output.1))) := by fun_prop
    exact measurable_snd.prodMk
      ((measurable_definition73GrowingHistoryAppend index.val).comp hout)
  have hwrite : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      (output.2, Function.update (Function.update live first output.1.1) second output.1.2)) := by
    fun_prop
  rw [schedule.definition73GrowingHistoryStepKernel_apply,
    Measure.map_map hgraph happend, schedule.definition73GrowingHistoryLocalKernel_eq_live,
    forwardLiveLineKernel_apply_phaseTime, Measure.map_map hreconstruct hwrite]
  apply congrArg (fun reader =>
    (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt index))
      (epsilon, (live first, live second))).map reader)
  funext output
  simp only [Function.comp_apply]
  rw [schedule.definition73GrowingLivePhaseReader_append]
  apply Prod.ext
  · rfl
  · have hp := update_pair first second (pair.lineOfPortEdge_ne hpath) live output.1
    change definition73GrowingHistoryAppend index.val (earlier, output) =
      definition73GrowingHistoryAppend index.val
        (earlier, (((Function.update (Function.update live first output.1.1)
          second output.1.2) first,
          (Function.update (Function.update live first output.1.1)
            second output.1.2) second), output.2))
    rw [hp]

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
