module

public import Boltzmann.Molecule.Definition73ReducedOverlapPrefix
public import Boltzmann.Molecule.Definition73HistoricalClockProduct
public import Boltzmann.Molecule.Definition73ClockBlockSuccessor
public import Boltzmann.Molecule.Definition73ClockBlockAppendObservable

/-!
# Exact original-source reconstruction from the finite deferred clock block

The reduced prefix is the independently defined recursion, not a marginal
chosen from the desired source. At precisely the selected original O atoms
it appends the true incoming pair with a reference zero clock; all other
steps retain their actual phase-time law and killing mass. The clock block
is the literal finite product at the same history's true incoming pairs.

Induction through every actual original schedule step proves the original
prefix integral equals the reduced prefix integral of the full clock-block
observable. Every selected signed clock is restored at its original slot
in the SAME complete test. A selected atom contributes once even if both
of its serial branches are consumed. Actual C steps and shared lines are
allowed; no phase independence or measure-identity premise is assumed.

The reference clock is an intermediate coordinate only. The test can
retain all original chronology and window indicators. This result keeps
the genuine correlated history/bottom source and does not identify its
phase marginal with native volume or close general Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ClockBlockPrefixReconstruction

open Classical MeasureTheory ProbabilityTheory
open SelectedClockRestoration ReducedOverlapPrefix
open SelectedClockPrefix HistoricalClockProduct
open ClockBlockSuccessor ClockBlockAppendObservable
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

private theorem emptyClockObservable (selected : Finset (Fin M.atomCount))
    (epsilon : ℝ) (bound : 0 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M 0)
    {Q : Definition73GrowingHistoryPrefix d M 0 → ℝ≥0∞} (hQ : Measurable Q) :
    clockBlockObservable schedule hpath presentations selected epsilon 0 bound Q history =
      Q history := by
  have htest : Measurable (fun clocks : selectedBefore selected 0 bound → ℝ =>
      Q (restoreClocks (selectedBefore selected 0 bound) clocks history)) :=
    hQ.comp ((measurable_restoreClocks_joint (selectedBefore selected 0 bound)).comp
      (measurable_id.prodMk measurable_const))
  unfold clockBlockObservable
  rw [clockBlockKernel_zero, lintegral_dirac' _ htest]
  apply congrArg Q
  apply Prod.ext
  · rfl
  · funext position
    exact Fin.elim0 position

/-- Exact reconstruction of the EXISTING original prefix from an
independently reduced prefix and the native finite original clock block.
Only actual O-kind of the selected original indices is required. All
original inputs and the SAME arbitrary complete observable are retained. -/
theorem lintegral_actualPrefix_eq_reduced_clockBlock
    (selected : Finset (Fin M.atomCount))
    (selectedKind : ∀ index ∈ selected, M.atomKind (schedule.atomAt index) = .O)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ history, Q history ∂schedule.definition73GrowingHistoryPrefixKernel
      hpath presentations epsilon count bound bottom) =
      ∫⁻ history, clockBlockObservable schedule hpath presentations
        selected epsilon count bound Q history
        ∂reducedPrefixKernel schedule hpath presentations selected epsilon count bound bottom := by
  revert bound Q
  induction count with
  | zero =>
      intro bound Q hQ
      have hobs := measurable_clockBlockObservable schedule hpath presentations
        selected epsilon 0 bound hQ
      rw [schedule.definition73GrowingHistoryPrefixKernel_zero,
        reducedPrefixKernel_zero, Kernel.deterministic_apply,
        lintegral_dirac' _ hQ, lintegral_dirac' _ hobs]
      exact (emptyClockObservable schedule hpath presentations selected epsilon bound _ hQ).symm
  | succ count ih =>
      intro bound Q hQ
      let previousBound : count ≤ M.atomCount :=
        Nat.le_trans (Nat.le_succ count) bound
      let index : Fin M.atomCount := ⟨count, by omega⟩
      let F : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞ :=
        fun history => ∫⁻ next, Q next
          ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon history
      have hF : Measurable F := hQ.lintegral_kernel
      let G : Definition73GrowingHistoryPrefix d M (count + 1) → ℝ≥0∞ :=
        clockBlockObservable schedule hpath presentations selected epsilon (count + 1) bound Q
      have hG : Measurable G :=
        measurable_clockBlockObservable schedule hpath presentations
          selected epsilon (count + 1) bound hQ
      calc
        _ = ∫⁻ history, F history
            ∂schedule.definition73GrowingHistoryPrefixKernel
              hpath presentations epsilon count previousBound bottom := by
          rw [schedule.definition73GrowingHistoryPrefixKernel_succ,
            Kernel.lintegral_comp _ _ _ hQ]
        _ = ∫⁻ history, clockBlockObservable schedule hpath presentations
            selected epsilon count previousBound F history
            ∂reducedPrefixKernel schedule hpath presentations selected epsilon
              count previousBound bottom := ih previousBound hF
        _ = ∫⁻ history, ∫⁻ next, G next
            ∂reducedStepKernel schedule hpath presentations selected index epsilon history
            ∂reducedPrefixKernel schedule hpath presentations selected epsilon
              count previousBound bottom := by
          apply lintegral_congr
          intro history
          let oldSelection := selectedBefore selected count previousBound
          let mu := clockBlockKernel schedule hpath presentations
            selected epsilon count previousBound history
          letI : IsFiniteMeasure mu := isFiniteMeasure_clockBlockKernel
            schedule hpath presentations selected epsilon count previousBound history
          change (∫⁻ clocks, ∫⁻ next, Q next
            ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon
              (restoreClocks oldSelection clocks history) ∂mu) = _
          by_cases member : index ∈ selected
          · rw [lintegral_actualOverlapStep_clockBlock_old_outer
              schedule hpath presentations index (selectedKind index member)
              epsilon oldSelection mu history hQ,
              reducedStepKernel_of_mem schedule hpath presentations selected index epsilon member,
              Kernel.deterministic_apply, lintegral_dirac' _ hG]
            exact (clockBlockObservable_append_of_mem schedule hpath presentations
              selected epsilon bound member history
              (referenceOutput schedule hpath presentations index history) hQ).symm
          · have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
                definition73GrowingHistoryAppend count (history, output)) :=
              (measurable_definition73GrowingHistoryAppend count).comp
                (measurable_const.prodMk measurable_id)
            rw [lintegral_actualStep_clockBlock schedule hpath presentations index
                epsilon oldSelection mu history hQ,
              reducedStepKernel_of_not_mem schedule hpath presentations selected
                index epsilon member,
              schedule.definition73GrowingHistoryStepKernel_apply,
              lintegral_map hG happend]
            apply lintegral_congr
            intro output
            exact (clockBlockObservable_append_of_not_mem schedule hpath presentations
              selected epsilon bound member history output hQ).symm
        _ = _ := by
          rw [reducedPrefixKernel_succ, Kernel.lintegral_comp _ _ _ hG]

/-- The actual consumed-branch mask supplies O-kind, and the selected
carrier counts distinct ORIGINAL atoms rather than their serial branches.
No kind or source-equality assumption is added to the actual cut selection. -/
theorem lintegral_actualPrefix_eq_consumed_clockBlock
    (selection : Finset M.Atom) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hQ : Measurable Q) :
    let selected := actualSelectedOverlapIndices schedule hpath presentations selection
    (∫⁻ history, Q history ∂schedule.definition73GrowingHistoryPrefixKernel
      hpath presentations epsilon count bound bottom) =
      ∫⁻ history, clockBlockObservable schedule hpath presentations
        selected epsilon count bound Q history
        ∂reducedPrefixKernel schedule hpath presentations selected epsilon count bound bottom := by
  exact lintegral_actualPrefix_eq_reduced_clockBlock schedule hpath presentations
    (actualSelectedOverlapIndices schedule hpath presentations selection)
    (fun index member => kind_of_mem_actualSelectedOverlapIndices
      schedule hpath presentations selection index member)
    epsilon count bound bottom hQ

end

end Boltzmann.Molecule.ClockBlockPrefixReconstruction
