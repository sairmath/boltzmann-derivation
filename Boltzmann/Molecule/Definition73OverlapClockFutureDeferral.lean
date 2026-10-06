module

public import Boltzmann.Molecule.Definition73GrowingHistoryTimeCovariance
public import Boltzmann.Molecule.Definition73OverlapClockKernel

/-!
# Defer one actual O clock through the complete dependent future

The actual O step records the unchanged ordered incoming phases and its
genuine radial-time law weighted by ONE flux. Every later actual local
kernel ignores stored clocks but retains them in its output history.
The proved suffix clock covariance therefore allows the O clock to be
drawn AFTER the entire genuine future, restoring that original index in
the SAME complete-history observable.

The zero clock used in the intermediate seed is only a coordinate
scaffold, removed by the explicit final replacement. No accepted history
is asserted to have zero clock; chronological/window restrictions may
remain inside the arbitrary joint observable. The future's true killing
mass and dependencies on all phase pairs are retained, not normalized or
replaced by independent phase marginals. All real radii/dimensions, zero
remaining steps and empty spectator carriers are permitted.

This gives a real singular-factor interchange, not yet the finite
class-wise iteration or general mixed fixed-end Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OverlapClockFutureDeferral

open Classical MeasureTheory ProbabilityTheory
open GrowingHistorySuffixFactorization GrowingHistoryTimeCovariance
open OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (index : Fin M.atomCount)

/-- ONE actual scheduled O factor is commuted through ANY genuine future
suffix. The future kernel remains the original constructed kernel, the
clock measure is independently constructed from radial time and one flux,
and the original time is explicitly restored at its literal schedule index. -/
theorem lintegral_actualOverlapStep_suffix_deferClock
    (kindEq : M.atomKind (schedule.atomAt index) = .O)
    (epsilon : ℝ) (remaining : ℕ)
    (hbound : (index.val + 1) + remaining ≤ M.atomCount)
    (earlier : Definition73GrowingHistoryPrefix d M index.val)
    {Q : Definition73GrowingHistoryPrefix d M ((index.val + 1) + remaining) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair
      hpath presentations index (definition73GrowingHistoryPhaseProjection index.val earlier)
    (∫⁻ next, ∫⁻ later, Q later
      ∂growingHistorySuffixKernel schedule hpath presentations epsilon
        (index.val + 1) remaining hbound next
      ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon earlier) =
      ∫⁻ later, ∫⁻ time,
        Q (pastClockReplace
          (Fin.castLE (Nat.le_add_right (index.val + 1) remaining) (Fin.last index.val))
          time later)
        ∂overlapClockKernel d (epsilon, incoming)
        ∂growingHistorySuffixKernel schedule hpath presentations epsilon
          (index.val + 1) remaining hbound
          (definition73GrowingHistoryAppend index.val (earlier, (incoming, 0))) := by
  dsimp only
  let incoming := schedule.definition73CausalHistoryIncomingPhasePair
    hpath presentations index (definition73GrowingHistoryPhaseProjection index.val earlier)
  let suffix := growingHistorySuffixKernel (d := d) schedule hpath presentations epsilon
    (index.val + 1) remaining hbound
  let H : Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞ :=
    fun next => ∫⁻ later, Q later ∂suffix next
  have hH : Measurable H := hQ.lintegral_kernel
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (earlier, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  have localLaw :
      schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon earlier =
        definition73PhaseTimeRegularContactKernel d .O (epsilon, incoming) := by
    simp only [RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel,
      Kernel.comap_apply,
      RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixKernel,
      kindEq]
    rfl
  let seed := definition73GrowingHistoryAppend index.val (earlier, (incoming, (0 : ℝ)))
  have hattached : Measurable (fun time : ℝ => (incoming, time)) :=
    measurable_const.prodMk measurable_id
  have hlocaltest : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      H (definition73GrowingHistoryAppend index.val (earlier, output))) := hH.comp happend
  let storedIndex := Fin.castLE (Nat.le_add_right (index.val + 1) remaining) (Fin.last index.val)
  have hrestored : Measurable (fun point :
      ℝ × Definition73GrowingHistoryPrefix d M ((index.val + 1) + remaining) =>
        Q (pastClockReplace storedIndex point.1 point.2)) :=
    hQ.comp (measurable_pastClockReplace_joint storedIndex)
  letI := isSFiniteKernel_overlapClockKernel d
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon (index.val + 1) remaining hbound
  calc
    _ = ∫⁻ time, H (definition73GrowingHistoryAppend index.val
        (earlier, (incoming, time))) ∂overlapClockKernel d (epsilon, incoming) := by
      change (∫⁻ next, H next
        ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon earlier) = _
      rw [schedule.definition73GrowingHistoryStepKernel_apply,
        lintegral_map hH happend, localLaw, phaseTimeRegularOverlap_eq_map_clock]
      exact lintegral_map hlocaltest hattached
    _ = ∫⁻ time, ∫⁻ later, Q (pastClockReplace storedIndex time later)
        ∂suffix seed ∂overlapClockKernel d (epsilon, incoming) := by
      apply lintegral_congr
      intro time
      have covariance := lintegral_growingHistorySuffixKernel_pastClockReplace
        schedule hpath presentations epsilon (index.val + 1) remaining hbound
        (Fin.last index.val) time seed hQ
      dsimp only [seed] at covariance
      rw [pastClockReplace_append_last] at covariance
      exact covariance
    _ = _ := lintegral_lintegral_swap hrestored.aemeasurable

/-- The same deferral inside the EXISTING longer prefix at EVERY original
bottom input. The actual earlier-prefix law stays outside; all its
correlations with the O incoming pair and the subsequent source remain. -/
theorem lintegral_actualPrefix_deferOverlapClock
    (kindEq : M.atomKind (schedule.atomAt index) = .O)
    (epsilon : ℝ) (remaining : ℕ)
    (hbound : (index.val + 1) + remaining ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M ((index.val + 1) + remaining) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ later, Q later ∂schedule.definition73GrowingHistoryPrefixKernel
      hpath presentations epsilon ((index.val + 1) + remaining) hbound bottom) =
      ∫⁻ earlier,
        let incoming := schedule.definition73CausalHistoryIncomingPhasePair
          hpath presentations index (definition73GrowingHistoryPhaseProjection index.val earlier)
        ∫⁻ later, ∫⁻ time,
          Q (pastClockReplace
            (Fin.castLE (Nat.le_add_right (index.val + 1) remaining) (Fin.last index.val))
            time later)
          ∂overlapClockKernel d (epsilon, incoming)
          ∂growingHistorySuffixKernel schedule hpath presentations epsilon
            (index.val + 1) remaining hbound
            (definition73GrowingHistoryAppend index.val (earlier, (incoming, 0)))
        ∂schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon
          index.val (Nat.le_of_lt index.isLt) bottom := by
  rw [lintegral_growingHistoryPrefixKernel_eq_suffix schedule hpath presentations epsilon
    (index.val + 1) remaining hbound bottom hQ]
  rw [schedule.definition73GrowingHistoryPrefixKernel_succ]
  have hfuture : Measurable (fun next : Definition73GrowingHistoryPrefix d M (index.val + 1) =>
      ∫⁻ later, Q later ∂growingHistorySuffixKernel schedule hpath presentations epsilon
        (index.val + 1) remaining hbound next) := hQ.lintegral_kernel
  rw [Kernel.lintegral_comp _ _ _ hfuture]
  apply lintegral_congr
  intro earlier
  exact lintegral_actualOverlapStep_suffix_deferClock schedule hpath presentations
    index kindEq epsilon remaining hbound earlier hQ

end

end Boltzmann.Molecule.OverlapClockFutureDeferral
