module

public import Boltzmann.Estimates.Prop1215ActualFreeFullRegionBudget
public import Boltzmann.Estimates.Prop1215OptionTwoTraceDecisionBalance

/-!
# Original upper full-component budget along the actual Option 2 trace

A fixed component cut preserves the upper region and transports its full
component family through a convex free output. A free component cut uses
the actual fixed-output full-layer injection and restriction monotonicity.
The resulting inequality holds on the same changing-carrier trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents

/-- Each genuine component step cannot increase the full-upper budget.
The source upper region need not be a forest or itself be full. -/
theorem q1215_option2_actual_step_upper_budget
    {data next : MoleculeData} (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {W : next.incidence.proposition1217UD}
    {entry : Σ output : MoleculeData, output.incidence.proposition1217Tally} {k : ℕ}
    (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (step : q1215OptionTwoActualComponentStep data U entry next W k) :
    next.incidence.proposition1217FullComponentNumber W ≤ data.incidence.proposition1217FullComponentNumber U := by
  cases step with
  | fixed wfStep U wholeStep c chosen fin T run finish start recorded =>
      let M := data.incidence
      let A := M.componentOfClass U.lower c
      have upperInside : U.upper ⊆ Aᶜ := by
        intro a member
        exact Finset.mem_compl.mpr (fun low => Finset.disjoint_left.mp U.disjoint_parts member
          (M.componentOfClass_subset U.lower c low))
      obtain ⟨_, _, _, convex, _, _⟩ := q1215_option2_current_component_geometry
        wfStep.linePathWellFormed.bondOrientation U whole noReverse full forest c
      have bound := q1215_actual_free_convex_full_region_count_le data wfStep Aᶜ U.upper upperInside convex
      simpa only [proposition1217FullComponentNumber, p1218_stageFour_free_partition, r106IsFullIn, whole] using bound
  | free wfStep U wholeStep c chosen fin T run finish start recorded =>
      let after := U.afterFreeCut (data.incidence.componentOfClass U.lower c)
      have native := p1218_actual_fixed_full_upper_le data wfStep regular wfStep.linePathWellFormed.bondOrientation after
      have source := proposition1217FullComponentNumber_mono_cut wfStep.linePathWellFormed regular
        wfStep.atomsHaveTwoTopPorts wfStep.atomsHaveTwoBottomPorts U after Finset.sdiff_subset rfl
      exact native.trans source

/-- The same actual terminal upper-only molecule uses at most the
full-upper-component budget on the actual first input of this trace. -/
theorem q1215_option2_actual_trace_upper_budget
    {data last : MoleculeData} (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {Z : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (trace : q1215OptionTwoActualComponentTrace data U tallies last Z n) :
    last.incidence.proposition1217FullComponentNumber Z ≤ data.incidence.proposition1217FullComponentNumber U := by
  induction trace with
  | nil data U => exact le_refl _
  | cons step rest ih =>
      obtain ⟨wfNext, regularNext, wWhole, directionNext, fullNext, forestNext, noTopNext, _balance⟩ :=
        q1215_option2_actual_step_decision_balance wf regular whole noReverse full forest noTop step
      exact (ih wfNext regularNext wWhole directionNext fullNext forestNext noTopNext).trans
        (q1215_option2_actual_step_upper_budget wf regular whole noReverse full forest step)

end Boltzmann.HardSphere
