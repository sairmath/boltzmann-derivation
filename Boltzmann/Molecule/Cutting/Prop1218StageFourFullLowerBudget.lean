module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourDetachedCleanup

/-!
# Initial lower full-component budget for actual Stage 4 cleanup

Exchange the two layer labels only in the component-count argument. Neither
one-step full-count inequality requires the UD direction condition. The same
mixed trace therefore cannot increase its full lower-component count, which
charges the final detached cleanup to the initial lower budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private def exchanged (M : RawIncidence) (U : M.proposition1217UD) : M.proposition1217UD :=
  ⟨U.state, U.lower, U.upper, (Finset.union_comm _ _).trans U.union_eq, U.disjoint_parts.symm⟩

/-- Fixed full-subset removal creates no full lower component on the actual
native output, measured by the original full lower-component predicate. -/
theorem p1218_stageFour_fixed_full_lower_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) (full : data.incidence.r106IsFullIn Finset.univ A)
    {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    Nat.card {c : free.incidence.BondComponent W.lower //
      ∀ a ∈ free.incidence.componentOfClass W.lower c, free.incidence.degreeIn W.state a = 4} ≤
    Nat.card {c : data.incidence.BondComponent U.lower //
      ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} := by
  exact p1218_stageFour_free_full_upper_le data wf hbond (exchanged data.incidence U) whole A full boundary

/-- Isolated removal cannot create a full lower component, including for
nonfull removed sets. -/
theorem p1218_stageFour_isolated_full_lower_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    let free := generalCutOutputData data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    Nat.card {c : free.incidence.BondComponent W.lower //
      ∀ a ∈ free.incidence.componentOfClass W.lower c, free.incidence.degreeIn W.state a = 4} ≤
    Nat.card {c : data.incidence.BondComponent U.lower //
      ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} := by
  exact p1218_stageFour_isolated_full_upper_potential data wf hbond (exchanged data.incidence U) whole A boundary

/-- The full lower-component budget for final cleanup is inherited from the
initial molecule along the same mixed execution, rather than supplied as an
independent terminal estimate. -/
theorem p1218_stageFour_actual_trace_full_lower_budget
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n) :
    Nat.card {c : last.incidence.BondComponent V.lower //
      ∀ a ∈ last.incidence.componentOfClass V.lower c, last.incidence.degreeIn V.state a = 4} ≤
    Nat.card {c : data.incidence.BondComponent U.lower //
      ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} := by
  induction trace with
  | nil data U => exact le_refl _
  | fixed data wf hbond U whole A inside full e boundary tally start rest ih =>
      exact ih.trans (p1218_stageFour_fixed_full_lower_le data wf hbond U whole A full boundary)
  | isolated data wf hbond U whole A inside nonempty boundary tally start rest ih =>
      exact ih.trans (p1218_stageFour_isolated_full_lower_le data wf hbond U whole A boundary)

end Boltzmann.Molecule.RawIncidence
