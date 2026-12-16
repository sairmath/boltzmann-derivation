module

public import Boltzmann.Molecule.Definition73HistoricalClockProduct
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# The actual singleton historical clock on the original complete state

The existing complete-history phase and time readers identify the literal
singleton clock block with the original atom's overlapClockKernel. Only
that atom's signed clock changes in the test; every edge phase and every
other clock stays original. The singleton Pi law contributes scalar one,
not a normalization of the overlap clock or the remaining source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingletonClockReadback

open Classical MeasureTheory ProbabilityTheory
open HistoricalClockProduct SelectedClockPrefix SelectedClockRestoration
open TerminalOriginalPhaseReadback OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

private theorem pastIncoming_chart (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    pastIncoming schedule hpath presentations le_rfl (schedule.indexOf atom) (chart state) =
      (presentations atom).incomingPhasePair state.1 := by
  intro chart
  have inverse : terminalOriginalState schedule hpath presentations (chart state) = state :=
    chart.symm_apply_apply state
  have read := terminalOriginalState_incoming schedule hpath presentations
    (schedule.indexOf atom) (chart state)
  rw [inverse, schedule.atomAt_indexOf] at read
  exact read.symm

private theorem chart_restore_singleton (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (time : ℝ) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    chart.symm (restoreClocks {schedule.indexOf atom} (fun _ => time) (chart state)) =
      (state.1, Function.update state.2 atom time) := by
  intro chart
  have inverse : terminalOriginalState schedule hpath presentations (chart state) = state :=
    chart.symm_apply_apply state
  change terminalOriginalState schedule hpath presentations
    (restoreClocks {schedule.indexOf atom} (fun _ => time) (chart state)) = _
  apply Prod.ext
  · change (terminalOriginalState schedule hpath presentations
      (restoreClocks {schedule.indexOf atom} (fun _ => time) (chart state))).1 = state.1
    exact (terminalOriginalState_restoreClocks_phases schedule hpath presentations
      {schedule.indexOf atom} (fun _ => time) (chart state)).trans
        (congrArg Prod.fst inverse)
  · funext other
    change (terminalOriginalState schedule hpath presentations
      (restoreClocks {schedule.indexOf atom} (fun _ => time) (chart state))).2 other =
        Function.update state.2 atom time other
    rw [terminalOriginalState_time]
    by_cases same : other = atom
    · subst other
      simpa only [Function.update_self] using
        restoreClocks_selected {schedule.indexOf atom} (fun _ => time) (chart state)
          ⟨schedule.indexOf atom, Finset.mem_singleton_self _⟩
    · have outside : schedule.indexOf other ∉ ({schedule.indexOf atom} : Finset _) := by
        intro member
        exact same (schedule.indexOf_injective (Finset.mem_singleton.mp member))
      rw [restoreClocks_unselected {schedule.indexOf atom} (fun _ => time)
        (chart state) (schedule.indexOf other) outside, Function.update_of_ne same]
      exact (terminalOriginalState_time schedule hpath presentations (chart state) other).symm.trans
        (congrArg (fun full : Definition73AllEdgeRealAssociatedVariables d M => full.2 other) inverse)

/-- A genuine original-state singleton clock block is one original overlap
clock kernel at the actual incoming pair. The complete measurable Q sees
the same phase tuple and ONLY the selected original atom clock updated.
No contact, O-kind, source identity, full-molecule or mass premise is needed. -/
theorem clockBlockObservable_singleton_state (atom : M.Atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    clockBlockObservable schedule hpath presentations {schedule.indexOf atom}
        epsilon M.atomCount le_rfl (fun history => Q (chart.symm history)) (chart state) =
      ∫⁻ time, Q (state.1, Function.update state.2 atom time)
        ∂overlapClockKernel d (epsilon, (presentations atom).incomingPhasePair state.1) := by
  intro chart
  have selected : selectedBefore {schedule.indexOf atom} M.atomCount le_rfl =
      ({schedule.indexOf atom} : Finset (Fin M.atomCount)) := by
    apply Finset.ext
    intro position
    rw [mem_selectedBefore]
    rfl
  unfold clockBlockObservable
  rw [clockBlockKernel_apply, selected]
  let Slot := ↥({schedule.indexOf atom} : Finset (Fin M.atomCount))
  let mu := overlapClockKernel d (epsilon, (presentations atom).incomingPhasePair state.1)
  have factors :
      (fun position : Slot => overlapClockKernel d
        (epsilon, pastIncoming schedule hpath presentations le_rfl position.val (chart state))) =
      (fun _ : Slot => mu) := by
    funext position
    have same : position.val = schedule.indexOf atom := Finset.mem_singleton.mp position.property
    rw [same, pastIncoming_chart schedule hpath presentations atom state]
  rw [factors]
  letI : Unique Slot :=
    { default := ⟨schedule.indexOf atom, Finset.mem_singleton_self _⟩
      uniq := fun other => Subtype.ext (Finset.mem_singleton.mp other.property) }
  let test := fun clocks : Slot → ℝ =>
    Q (chart.symm (restoreClocks {schedule.indexOf atom} clocks (chart state)))
  have restoredMeasurable : Measurable (fun clocks : Slot → ℝ =>
      restoreClocks {schedule.indexOf atom} clocks (chart state)) :=
    (measurable_restoreClocks_joint {schedule.indexOf atom}).comp
      (measurable_id.prodMk measurable_const)
  have testMeasurable : Measurable test :=
    hQ.comp (chart.symm.measurable.comp restoredMeasurable)
  have preserving := (measurePreserving_funUnique mu Slot).symm
    (MeasurableEquiv.funUnique Slot ℝ)
  have paired := preserving.lintegral_comp testMeasurable
  have same : (Unique.fintype : Fintype Slot) =
      Finset.Subtype.fintype ({schedule.indexOf atom} : Finset (Fin M.atomCount)) :=
    Subsingleton.elim _ _
  rw [same] at paired
  calc
    _ = ∫⁻ time, Q (chart.symm
        (restoreClocks {schedule.indexOf atom} (fun _ => time) (chart state))) ∂mu := paired.symm
    _ = _ := by
      apply lintegral_congr
      intro time
      exact congrArg Q (chart_restore_singleton schedule hpath presentations atom state time)

end

end Boltzmann.Molecule.ActualSingletonClockReadback
