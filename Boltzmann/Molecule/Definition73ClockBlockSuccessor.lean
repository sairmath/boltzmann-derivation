module

public import Boltzmann.Molecule.Definition73SelectedClockStepCovariance
public import Boltzmann.Molecule.Definition73OverlapClockKernel
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tonelli for an old selected-clock block and the actual next source step

The supplied measure belongs ONLY to the finite tuple of already selected
OLD clocks. The next local phase-time law is the EXISTING actual kernel,
evaluated at the unchanged original causal phase input. Finite-clock
restoration leaves that law unchanged, and Tonelli moves its complete new
output/time outside the old clock integral without changing its mass.

For an actual O atom, the same law is then replaced by its PROVED exact
image of the original overlapClockKernel: one radial-time measure and one
incoming flux, with the unchanged ordered pair and same new signed time.
The old block is not a replacement of that local law or an assumed source
marginal. Every bottom, old phase pair, unselected time and new output is
kept in the SAME arbitrary measurable whole-history observable.

No unit-mass, source-equality, contact-support, positive-radius or positive-
dimension hypothesis occurs. The old block may have zero or infinite mass;
its explicit s-finiteness justifies Tonelli. This local successor identity
does not itself identify a finite clock-block source or cut composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ClockBlockSuccessor

open Classical MeasureTheory ProbabilityTheory
open SelectedClockRestoration SelectedClockStepCovariance OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d count : ℕ}

private theorem measurable_restoredAppend (selection : Finset (Fin count))
    (history : Definition73GrowingHistoryPrefix d M count) :
    Measurable (fun point : (selection → ℝ) × Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend count
        (restoreClocks selection point.1 history, point.2)) :=
  (measurable_definition73GrowingHistoryAppend count).comp
    (((measurable_restoreClocks_joint selection).comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (index : Fin M.atomCount)

/-- Genuine Tonelli interchange: the exact next local phase-time draw moves
outside an arbitrary s-finite OLD clock block. Its incoming phases, killing
mass and complete output remain the actual ones, with the SAME whole Q. -/
theorem lintegral_actualStep_clockBlock (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (mu : Measure (selection → ℝ)) [SFinite mu]
    (history : Definition73GrowingHistoryPrefix d M index.val)
    {Q : Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ clocks, ∫⁻ next, Q next
      ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon
        (restoreClocks selection clocks history) ∂mu) =
      ∫⁻ output, ∫⁻ clocks,
        Q (definition73GrowingHistoryAppend index.val
          (restoreClocks selection clocks history, output)) ∂mu
        ∂schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon history := by
  have hjoint : Measurable (fun point :
      (selection → ℝ) × Definition73LocalPhaseTimeOutput d =>
        Q (definition73GrowingHistoryAppend index.val
          (restoreClocks selection point.1 history, point.2))) :=
    hQ.comp (measurable_restoredAppend selection history)
  letI := schedule.isSFiniteKernel_definition73GrowingHistoryLocalKernel
    (d := d) hpath presentations index epsilon
  calc
    _ = ∫⁻ clocks, ∫⁻ output,
        Q (definition73GrowingHistoryAppend index.val
          (restoreClocks selection clocks history, output))
        ∂schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon history
        ∂mu := by
      apply lintegral_congr
      intro clocks
      have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
          definition73GrowingHistoryAppend index.val
            (restoreClocks selection clocks history, output)) :=
        (measurable_definition73GrowingHistoryAppend index.val).comp
          (measurable_const.prodMk measurable_id)
      rw [schedule.definition73GrowingHistoryStepKernel_apply,
        lintegral_map hQ happend,
        actualLocal_restoreClocks schedule hpath presentations index]
    _ = _ := lintegral_lintegral_swap hjoint.aemeasurable

/-- At an actual O next atom, the outside draw is the ORIGINAL radial/flux
clock law, not an arbitrary time measure. Both original incoming phases and
the new signed time are retained inside the exact restored full history. -/
theorem lintegral_actualOverlapStep_clockBlock
    (kindEq : M.atomKind (schedule.atomAt index) = .O) (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (mu : Measure (selection → ℝ)) [SFinite mu]
    (history : Definition73GrowingHistoryPrefix d M index.val)
    {Q : Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair
      hpath presentations index (definition73GrowingHistoryPhaseProjection index.val history)
    (∫⁻ clocks, ∫⁻ next, Q next
      ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon
        (restoreClocks selection clocks history) ∂mu) =
      ∫⁻ time, ∫⁻ clocks,
        Q (definition73GrowingHistoryAppend index.val
          (restoreClocks selection clocks history, (incoming, time))) ∂mu
        ∂overlapClockKernel d (epsilon, incoming) := by
  dsimp only
  let incoming := schedule.definition73CausalHistoryIncomingPhasePair
    hpath presentations index (definition73GrowingHistoryPhaseProjection index.val history)
  have localLaw :
      schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon history =
        (overlapClockKernel d (epsilon, incoming)).map (fun time => (incoming, time)) := by
    change definition73PhaseTimeRegularContactKernel d
      (M.atomKind (schedule.atomAt index)) (epsilon, incoming) = _
    rw [kindEq, phaseTimeRegularOverlap_eq_map_clock]
  have hinner : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      ∫⁻ clocks, Q (definition73GrowingHistoryAppend index.val
        (restoreClocks selection clocks history, output)) ∂mu) :=
    (hQ.comp (measurable_restoredAppend selection history)).lintegral_prod_left'
  have hattached : Measurable (fun time : ℝ => (incoming, time)) :=
    measurable_const.prodMk measurable_id
  rw [lintegral_actualStep_clockBlock schedule hpath presentations index
    epsilon selection mu history hQ, localLaw, lintegral_map hinner hattached]

/-- The selected-O successor in literal old-clock-outer/new-time-inner
order. This is pointwise local-source evaluation, so the external old-clock
measure is arbitrary: no additional Tonelli or s-finiteness premise is used. -/
theorem lintegral_actualOverlapStep_clockBlock_old_outer
    (kindEq : M.atomKind (schedule.atomAt index) = .O) (epsilon : ℝ)
    (selection : Finset (Fin index.val)) (mu : Measure (selection → ℝ))
    (history : Definition73GrowingHistoryPrefix d M index.val)
    {Q : Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair
      hpath presentations index (definition73GrowingHistoryPhaseProjection index.val history)
    (∫⁻ clocks, ∫⁻ next, Q next
      ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon
        (restoreClocks selection clocks history) ∂mu) =
      ∫⁻ clocks, ∫⁻ time,
        Q (definition73GrowingHistoryAppend index.val
          (restoreClocks selection clocks history, (incoming, time)))
        ∂overlapClockKernel d (epsilon, incoming) ∂mu := by
  dsimp only
  let incoming := schedule.definition73CausalHistoryIncomingPhasePair
    hpath presentations index (definition73GrowingHistoryPhaseProjection index.val history)
  have localLaw :
      schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon history =
        (overlapClockKernel d (epsilon, incoming)).map (fun time => (incoming, time)) := by
    change definition73PhaseTimeRegularContactKernel d
      (M.atomKind (schedule.atomAt index)) (epsilon, incoming) = _
    rw [kindEq, phaseTimeRegularOverlap_eq_map_clock]
  have hattached : Measurable (fun time : ℝ => (incoming, time)) :=
    measurable_const.prodMk measurable_id
  apply lintegral_congr
  intro clocks
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val
        (restoreClocks selection clocks history, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply,
    lintegral_map hQ happend,
    actualLocal_restoreClocks schedule hpath presentations index, localLaw]
  exact lintegral_map (hQ.comp happend) hattached

end

end Boltzmann.Molecule.ClockBlockSuccessor
