module

public import Boltzmann.Estimates.Prop1215OptionTwoDecisionDecrement
public import Boltzmann.Estimates.Prop1215OptionTwoActualComponentTrace

/-!
# The exact decision balance along a genuine component trace

Every recorded step preserves the needed local geometry and removes
exactly its own free-decision cost. Consequently the trace cost is the
initial count minus the count on its same actual terminal partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Every actual recorded step has the exact current decision decrement
and preserves the structural invariants needed for the next step. -/
theorem q1215_option2_actual_step_decision_balance
    {data next : MoleculeData} (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {W : next.incidence.proposition1217UD}
    {entry : Σ output : MoleculeData, output.incidence.proposition1217Tally} {k : ℕ}
    (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (step : q1215OptionTwoActualComponentStep data U entry next W k) :
    ∃ wfNext : next.WellFormed,
      next.incidence.IsRegular ∧ W.state = Finset.univ ∧
      (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ next.incidence.Parent a b) ∧
      next.incidence.r106IsFullIn W.state W.lower ∧
      next.incidence.IsForestIn wfNext.linePathWellFormed.bondOrientation W.lower ∧
      next.incidence.NoCTopFixedEndIn W.state W.upper ∧
      q1215OptionTwoFreeComponentNumber data.incidence wf.linePathWellFormed.bondOrientation U.lower U.upper =
        k + q1215OptionTwoFreeComponentNumber next.incidence wfNext.linePathWellFormed.bondOrientation W.lower W.upper := by
  cases step with
  | fixed wfStep U wholeStep c chosen fin T run finish start recorded =>
      let A := data.incidence.componentOfClass U.lower c
      let hbond := wfStep.linePathWellFormed.bondOrientation
      obtain ⟨e, boundary, _, _⟩ := q1215_option2_current_fixed_boundary hbond U whole noReverse c chosen
      obtain ⟨wWhole, wForest, wFull, wDirection, wNoTop⟩ :=
        q1215_option2_actual_fixed_cut_remainder data wfStep hbond U whole noReverse full forest noTop A e boundary
      refine ⟨generalCutOutputData_wellFormed data wfStep Aᶜ true,
        generalCutOutputData_isRegular data wfStep Aᶜ regular true,
        wWhole, wDirection, wFull, wForest, wNoTop, ?_⟩
      have balance := q1215_option2_fixed_remainder_decision_count data wfStep U whole noReverse full forest c
      simpa only [ite_eq_right (not_not_intro chosen), Nat.add_zero, Nat.zero_add] using balance
  | free wfStep U wholeStep c chosen fin T run finish start recorded =>
      let A := data.incidence.componentOfClass U.lower c
      let after := U.afterFreeCut A
      let hbond := wfStep.linePathWellFormed.bondOrientation
      obtain ⟨wWhole, wForest, wFull, wDirection, wNoTop⟩ :=
        q1215_option2_actual_free_component_remainder data wfStep regular hbond U noReverse full forest noTop c
      refine ⟨generalCutOutputData_wellFormed data wfStep after.stateᶜ false,
        generalCutOutputData_isRegular data wfStep after.stateᶜ regular false,
        wWhole, wDirection, wFull, wForest, wNoTop, ?_⟩
      have balance := q1215_option2_free_remainder_decision_count data wfStep regular U noReverse full c
      simpa only [ite_eq_left chosen, Nat.add_comm] using balance

/-- The accumulated actual trace cost is precisely the decrease of the
same current free-decision count, with no assumption about final tallies. -/
theorem q1215_option2_actual_trace_decision_balance
    {data last : MoleculeData} (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {Z : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (trace : q1215OptionTwoActualComponentTrace data U tallies last Z n) :
    ∃ wfLast : last.WellFormed,
      q1215OptionTwoFreeComponentNumber data.incidence wf.linePathWellFormed.bondOrientation U.lower U.upper =
        n + q1215OptionTwoFreeComponentNumber last.incidence wfLast.linePathWellFormed.bondOrientation Z.lower Z.upper := by
  induction trace with
  | nil data U => exact ⟨wf, (Nat.zero_add _).symm⟩
  | cons step rest ih =>
      obtain ⟨wfNext, regularNext, wWhole, directionNext, fullNext, forestNext, noTopNext, balance⟩ :=
        q1215_option2_actual_step_decision_balance wf regular whole noReverse full forest noTop step
      obtain ⟨wfLast, tailBalance⟩ := ih wfNext regularNext wWhole directionNext fullNext forestNext noTopNext
      exact ⟨wfLast, by rw [balance, tailBalance, Nat.add_assoc]⟩

/-- Exhausting the lower region makes the trace's actual free count equal
to the initial current count. The empty region has no component class. -/
theorem q1215_option2_actual_trace_exhausted_count
    {data last : MoleculeData} (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {Z : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (trace : q1215OptionTwoActualComponentTrace data U tallies last Z n) (empty : Z.lower = ∅) :
    n = q1215OptionTwoFreeComponentNumber data.incidence wf.linePathWellFormed.bondOrientation U.lower U.upper := by
  obtain ⟨wfLast, balance⟩ := q1215_option2_actual_trace_decision_balance wf regular whole noReverse full forest noTop trace
  have zero : q1215OptionTwoFreeComponentNumber last.incidence wfLast.linePathWellFormed.bondOrientation Z.lower Z.upper = 0 := by
    unfold q1215OptionTwoFreeComponentNumber
    rw [empty]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c _
    exact Finset.notMem_empty (Quotient.out c).val (Quotient.out c).property
  rw [zero, Nat.add_zero] at balance
  exact balance.symm

end Boltzmann.HardSphere
