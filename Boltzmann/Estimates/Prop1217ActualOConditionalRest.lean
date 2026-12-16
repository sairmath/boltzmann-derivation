module

public import Boltzmann.Estimates.Prop1217ActualConditionalHistoryContact

/-!
# Exact actual O rest law at each strict native output

The actual O reverse-live step has unit Dirac mass at its unchanged live
tuple and signed clock. Thus the next backward prefix is exactly the old
backward prefix followed by literal history append. Its true future kernel
then gives precisely the native O insertion's coupled past/future integral.
No spectator, earlier output or later coordinate is integrated away by an
independence assumption. This equality is pointwise at every strict output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open BackwardPrefixJoint BackwardPrefixSuccessor BackwardPrefixFutureJoint
open GrowingHistorySuffixFactorization LiveLineJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem overlap_live_dirac (first second : M.Line) (distinct : first ≠ second)
    (live : Definition73LinePhaseConfiguration d M) (epsilon time : ℝ)
    (strict : time ∈ definition73IncomingTimes
      ((live first).1 - (live second).1) ((live first).2 - (live second).2))
    (radius : ‖(live first).1 - (live second).1 +
      time • ((live first).2 - (live second).2)‖ = epsilon) :
    forwardLiveLineKernel first second distinct .O epsilon live = Measure.dirac (time, live) := by
  have hwrite : Measurable (fun z : ℝ × (PhasePoint d × PhasePoint d) =>
      (z.1, Function.update (Function.update live first z.2.1) second z.2.2)) := by
    fun_prop
  rw [forwardLiveLineKernel_apply,
    definition73RegularContactKernel_eq_dirac .O (live first, live second) strict radius,
    Measure.map_dirac' hwrite]
  simp only [definition73SerialOutput, Function.update_eq_self]

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Past" => Definition73GrowingHistoryPrefix d M index.val
local notation "Next" => Definition73GrowingHistoryPrefix d M (index.val + 1)

/-- The actual next backward prefix is exactly literal append to the
previous source at EVERY supplied strict O output, with its own clock. -/
theorem q1217_actual_O_backward_append
    (kind : M.atomKind (schedule.atomAt index) = .O)
    (epsilon time : ℝ) (live : Lines)
    (strict : time ∈ definition73IncomingTimes
      ((actualTopOutputPair schedule p index live).1.1 -
        (actualTopOutputPair schedule p index live).2.1)
      ((actualTopOutputPair schedule p index live).1.2 -
        (actualTopOutputPair schedule p index live).2.2))
    (radius : ‖(actualTopOutputPair schedule p index live).1.1 -
        (actualTopOutputPair schedule p index live).2.1 + time •
          ((actualTopOutputPair schedule p index live).1.2 -
            (actualTopOutputPair schedule p index live).2.2)‖ = epsilon) :
    backwardPrefixKernel schedule hpath p epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) live =
      (backwardPrefixKernel schedule hpath p epsilon index.val
        (Nat.le_of_lt index.isLt) live).map
          (fun past => definition73GrowingHistoryAppend index.val
            (past, (actualTopOutputPair schedule p index live, time))) := by
  let previous := backwardPrefixKernel (d := d) schedule hpath p epsilon index.val
    (Nat.le_of_lt index.isLt)
  letI : IsSFiniteKernel previous :=
    isSFiniteKernel_backwardPrefixKernel schedule hpath p epsilon index.val _
  have reverse : actualReverseLiveKernel schedule hpath p index epsilon live =
      Measure.dirac (time, live) := by
    rw [actualReverseLiveKernel_of_O schedule hpath p index epsilon kind]
    exact overlap_live_dirac _ _ _ live epsilon time strict radius
  have happend : Measurable (fun past : Past => definition73GrowingHistoryAppend index.val
      (past, (actualTopOutputPair schedule p index live, time))) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_id.prodMk measurable_const)
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [backwardPrefixKernel_succ]
  have step := lintegral_backwardPrefixSuccessor schedule hpath p index epsilon previous
    live (hQ.comp measurable_snd)
  dsimp only [Function.comp_apply] at step
  change (∫⁻ history, Q history ∂backwardPrefixSuccessor
    schedule hpath p index epsilon previous live) = _
  rw [step, reverse, lintegral_dirac, lintegral_map hQ happend]

/-- Exact coupled rest integral at each strict native O output. All
earlier and later history coordinates remain available to the SAME Q. -/
theorem q1217_actual_O_conditional_rest
    (kind : M.atomKind (schedule.atomAt index) = .O)
    (epsilon time : ℝ) (live : Lines)
    (strict : time ∈ definition73IncomingTimes
      ((actualTopOutputPair schedule p index live).1.1 -
        (actualTopOutputPair schedule p index live).2.1)
      ((actualTopOutputPair schedule p index live).1.2 -
        (actualTopOutputPair schedule p index live).2.2))
    (radius : ‖(actualTopOutputPair schedule p index live).1.1 -
        (actualTopOutputPair schedule p index live).2.1 + time •
          ((actualTopOutputPair schedule p index live).1.2 -
            (actualTopOutputPair schedule p index live).2.2)‖ = epsilon)
    (remaining : ℕ) (bound : (index.val + 1) + remaining ≤ M.atomCount)
    {Q : Next × Definition73GrowingHistoryPrefix d M
      ((index.val + 1) + remaining) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ pair, Q pair ∂backwardPrefixFutureKernel schedule hpath p epsilon
      (index.val + 1) remaining bound live) =
      ∫⁻ past : Past,
        let history := definition73GrowingHistoryAppend index.val
          (past, (actualTopOutputPair schedule p index live, time))
        ∫⁻ future, Q (history, future) ∂growingHistorySuffixKernel
          schedule hpath p epsilon (index.val + 1) remaining bound history
        ∂backwardPrefixKernel schedule hpath p epsilon index.val
          (Nat.le_of_lt index.isLt) live := by
  let suffix := growingHistorySuffixKernel (d := d) schedule hpath p epsilon
    (index.val + 1) remaining bound
  letI : IsSFiniteKernel suffix := isSFiniteKernel_growingHistorySuffixKernel
    schedule hpath p epsilon (index.val + 1) remaining bound
  have hrest : Measurable (fun history : Next => ∫⁻ future, Q (history, future)
      ∂suffix history) := hQ.lintegral_kernel_prod_right'
  have happend : Measurable (fun past : Past => definition73GrowingHistoryAppend index.val
      (past, (actualTopOutputPair schedule p index live, time))) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_id.prodMk measurable_const)
  rw [lintegral_backwardPrefixFutureKernel schedule hpath p epsilon
    (index.val + 1) remaining bound live hQ,
    q1217_actual_O_backward_append schedule hpath p index kind epsilon time live strict radius,
    lintegral_map hrest happend]

end

end Boltzmann.HardSphere
