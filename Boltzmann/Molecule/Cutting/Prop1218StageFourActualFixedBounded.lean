module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourUpperPotential

/-!
# Initial-budget bounds for the same generated actual fixed-cut execution

Keep all witnesses of the actual iteration. The upper-component potential
applies to that exact recorded trace, bounding its UD-boundary counter and
therefore its GoodUD loss by twice the initial upper component count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- The generated actual fixed-rule execution retains its same terminal
state and native tally list, with both cumulative budgets derived from the
source: Four plus final full components, and twice initial upper components
for GoodUD loss. -/
theorem p1218_stageFour_actual_fixed_iteration_bounded
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower) :
    ∃ (last : MoleculeData) (wfLast : last.WellFormed) (V : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)) (n : ℕ),
      proposition1218StageFourActualFixedTrace data U tallies last V n ∧
      V.state = Finset.univ ∧ last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      last.incidence.proposition1217IsUDMolecule wfLast.linePathWellFormed.bondOrientation V ∧
      last.incidence.NoCTopFixedEndIn V.state V.upper ∧
      last.incidence.proposition1218StageThreeOvProper wfLast.linePathWellFormed.bondOrientation V.state V.lower ∧
      (∀ A ⊆ V.upper, last.incidence.r106IsFullIn Finset.univ A → ∀ e : last.incidence.BondEdge,
        last.incidence.udIntactBondsBetween wfLast.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ {e}) ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧ entry.2.thirtyThreeBCount = 0 ∧ entry.2.fortyFourCount = 0) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum +
        (Finset.univ.filter (fun c : last.incidence.BondComponent Finset.univ =>
          ∀ a ∈ last.incidence.toyBondComponentAtoms Finset.univ c, last.incidence.degreeIn Finset.univ a = 4)).card ≤
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card ∧
      (data.incidence.proposition1218GoodUDConnections U).card ≤
        (last.incidence.proposition1218GoodUDConnections V).card + 2 * n ∧
      n + Fintype.card (last.incidence.BondComponent V.upper) ≤
        Fintype.card (data.incidence.BondComponent U.upper) ∧
      (data.incidence.proposition1218GoodUDConnections U).card ≤
        (last.incidence.proposition1218GoodUDConnections V).card +
          2 * Fintype.card (data.incidence.BondComponent U.upper) := by
  classical
  obtain ⟨last, wfLast, V, tallies, n, trace, vWhole, regLast, noTwoLast, udLast, noTopLast,
      properLast, terminal, valid, fullBudget, goodBudget⟩ :=
    p1218_stageFour_actual_fixed_iteration data wf regular noTwo hbond U whole ud noTop proper
  have upperBudget := p1218_stageFour_actual_fixed_trace_upper_budget trace
  refine ⟨last, wfLast, V, tallies, n, trace, vWhole, regLast, noTwoLast, udLast, noTopLast,
    properLast, terminal, valid, fullBudget, goodBudget, upperBudget, ?_⟩
  omega

end Boltzmann.Molecule.RawIncidence
