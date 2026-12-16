module

public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint
public import Boltzmann.Molecule.Definition73OverlapClockKernel

/-!
# Original O clocks in the actual first-cut remainder history

The O steps paired with the first cut's new fixed bottom copies keep the
entire supplied live tuple pointwise. Their independently constructed
original radial/flux clock law carries the SAME signed time through the
complete previous backward history and an arbitrary joint nonnegative test.
This is the local exact integral step needed to retain those copied inputs
in the native source for 14.28; it is not the whole cut source identity.

No phase-volume almost-everywhere identity is restricted to a copied slice.
Zero fibers, all earlier phases and clocks, and spectator lines are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutOverlapHistory

open Classical MeasureTheory ProbabilityTheory
open LiveLineJointReversal OverlapClockKernel BackwardPrefixSuccessor BackwardPrefixJoint
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem reverse_overlap_eq_clock {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (kind : M.atomKind (schedule.atomAt index) = .O)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    actualReverseLiveKernel schedule path presentations index epsilon top =
      (overlapClockKernel d (epsilon, actualTopOutputPair schedule presentations index top)).map
        (fun time => (time, top)) := by
  let owners := actualBottomOwnerPair schedule presentations index
  have hreader : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      (output.2, Function.update (Function.update top owners.1 output.1.1)
        owners.2 output.1.2)) := by fun_prop
  have hattach : Measurable (fun time : ℝ => ((top owners.1, top owners.2), time)) :=
    measurable_const.prodMk measurable_id
  rw [actualReverseLiveKernel_of_O schedule path presentations index epsilon kind,
    forwardLiveLineKernel_apply_phaseTime,
    phaseTimeRegularOverlap_eq_map_clock, Measure.map_map hreader hattach]
  change (overlapClockKernel d (epsilon, (top owners.1, top owners.2))).map
      (fun time => (time, Function.update (Function.update top owners.1 (top owners.1))
        owners.2 (top owners.2))) = _
  simp only [Function.update_eq_self]
  rfl

variable {d : ℕ}
variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last
local notation "Lines" => Definition73LinePhaseConfiguration d (Fixed)

/-- EACH full live tuple has its exact original O clock law, with no
modification of either serial phase or of any spectator line. -/
theorem actual_remainder_overlap_eq_clock
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (kind : (Fixed).atomKind ((fixedSchedule).atomAt index) = .O)
    (epsilon : ℝ) (top : Lines) :
    actualReverseLiveKernel fixedSchedule fixedPath (fixedP presentations) index epsilon top =
      (overlapClockKernel d
        (epsilon, actualTopOutputPair fixedSchedule (fixedP presentations) index top)).map
        (fun time => (time, top)) :=
  reverse_overlap_eq_clock fixedSchedule fixedPath (fixedP presentations) index kind epsilon top

/-- The actual remainder's backward recursion consumes the SAME original
O clock while testing the ENTIRE old history. Its prior bottom inputs,
outputs and signed clocks stay in the arbitrary joint Q. -/
theorem actual_remainder_overlap_history
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (kind : (Fixed).atomKind ((fixedSchedule).atomAt index) = .O)
    (epsilon : ℝ) (top : Lines)
    {Q : Lines × Definition73GrowingHistoryPrefix d (Fixed) (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q (top, history)
      ∂backwardPrefixKernel fixedSchedule fixedPath (fixedP presentations) epsilon
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) top) =
      ∫⁻ time, ∫⁻ past,
        Q (top, definition73GrowingHistoryAppend index.val
          (past, (actualTopOutputPair fixedSchedule (fixedP presentations) index top, time)))
        ∂backwardPrefixKernel fixedSchedule fixedPath (fixedP presentations) epsilon
          index.val (Nat.le_of_lt index.isLt) top
        ∂overlapClockKernel d
          (epsilon, actualTopOutputPair fixedSchedule (fixedP presentations) index top) := by
  let previous := backwardPrefixKernel (d := d) fixedSchedule fixedPath (fixedP presentations) epsilon
    index.val (Nat.le_of_lt index.isLt)
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    fixedSchedule fixedPath (fixedP presentations) epsilon index.val (Nat.le_of_lt index.isLt)
  have htest : Measurable (fun step : ℝ × Lines => ∫⁻ past,
      Q (top, definition73GrowingHistoryAppend index.val
        (past, (actualTopOutputPair fixedSchedule (fixedP presentations) index top, step.1)))
      ∂previous step.2) := by
    have hfull : Measurable (fun pair : (ℝ × Lines) ×
        Definition73GrowingHistoryPrefix d (Fixed) index.val =>
      Q (top, definition73GrowingHistoryAppend index.val
        (pair.2, (actualTopOutputPair fixedSchedule (fixedP presentations) index top, pair.1.1)))) :=
      hQ.comp (measurable_const.prodMk
        ((measurable_definition73GrowingHistoryAppend index.val).comp
          (measurable_snd.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_fst)))))
    exact hfull.lintegral_kernel_prod_right' (κ := previous.comap Prod.snd measurable_snd)
  rw [backwardPrefixKernel_succ]
  have law := lintegral_backwardPrefixSuccessor fixedSchedule fixedPath
    (fixedP presentations) index epsilon previous top hQ
  refine law.trans ?_
  rw [actual_remainder_overlap_eq_clock data wf schedule last presentations index kind epsilon top]
  exact lintegral_map htest
    (show Measurable (fun time : ℝ => (time, top)) from measurable_id.prodMk measurable_const)

end
end Boltzmann.Molecule.Section14FirstCutOverlapHistory
