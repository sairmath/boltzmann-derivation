module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFullUpperBudget

/-!
# Source-generated Stage 4 bound (13.20)

Apply the actual mixed physical producer once. The original full-upper
budget bounds its generated UD-boundary counter, and its generated Good
loss proves (13.20) on that same terminal carrier. The same physical reader
also carries absence of lower weak degeneracies to the terminal molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual Stage 4 execution satisfies (13.20) from the source Good and
full-upper bounds, with its same terminal subset exclusions, native tallies,
Four budget, and physical lower data. No terminal count is an input. -/
theorem p1218_stageFour_actual_source
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0)
    {rho3 cFive : ℝ}
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42) :
    ∃ (last : MoleculeData) (wfLast : last.WellFormed) (V : last.incidence.proposition1217UD)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)) (n : ℕ) (lastD : last.incidence.SplittingData d),
      proposition1218StageFourActualTrace data U tallies last V n ∧
      proposition1218StageFourPhysicalTrace d data U D tallies last V lastD n ∧
      V.state = Finset.univ ∧ last.incidence.IsRegular ∧ last.incidence.NoTwoOvSegments ∧
      last.incidence.proposition1217IsUDMolecule wfLast.linePathWellFormed.bondOrientation V ∧
      last.incidence.NoCTopFixedEndIn V.state V.upper ∧
      last.incidence.proposition1218StageThreeOvProper wfLast.linePathWellFormed.bondOrientation V.state V.lower ∧
      (∀ A ⊆ V.upper, last.incidence.r106IsFullIn Finset.univ A → ∀ e : last.incidence.BondEdge,
        last.incidence.udIntactBondsBetween wfLast.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ {e}) ∧
      (∀ A ⊆ V.upper, A.Nonempty →
        last.incidence.udIntactBondsBetween wfLast.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ ∅) ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧ entry.2.thirtyThreeBCount = 0 ∧ entry.2.fortyFourCount = 0) ∧
      (tallies.map (fun entry => entry.2.fourCount)).sum +
        (Finset.univ.filter (fun c : last.incidence.BondComponent Finset.univ =>
          ∀ a ∈ last.incidence.toyBondComponentAtoms Finset.univ c, last.incidence.degreeIn Finset.univ a = 4)).card ≤
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card ∧
      n + last.incidence.proposition1217FullComponentNumber V ≤
        data.incidence.proposition1217FullComponentNumber U ∧
      (last.incidence.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      rho3 / 7 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      last.incidence.definition1216WeakDegeneracyCount lastD V.lower = 0 := by
  classical
  obtain ⟨last, wfLast, V, tallies, n, lastD, trace, physical, vWhole, regLast, noTwoLast,
      udLast, noTopLast, properLast, terminal, noIsolated, valid, fourBudget, goodBudget,
      _upperBudget, _oldGood, weakBudget⟩ :=
    p1218_stageFour_actual_iteration_physical data wf regular noTwo hbond U whole ud noTop proper D
  have fullBudget := p1218_stageFour_actual_trace_full_upper_budget trace
  have counter : n ≤ data.incidence.proposition1217FullComponentNumber U := by omega
  have terminalFull : last.incidence.proposition1217FullComponentNumber V ≤
      data.incidence.proposition1217FullComponentNumber U := by omega
  have terminalFullReal : (last.incidence.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 :=
    (Nat.cast_le.mpr terminalFull).trans initialFull
  have goodReal : ((data.incidence.proposition1218GoodUDConnections U).card : ℝ) ≤
      ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) + 2 * (n : ℝ) := by
    exact_mod_cast goodBudget
  have counterReal : (n : ℝ) ≤ 10 * cFive⁻¹ * rho3 :=
    (Nat.cast_le.mpr counter).trans initialFull
  have exactGood : rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤
      ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) := by linarith
  have finalGood : rho3 / 7 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) := by linarith
  have finalWeak : last.incidence.definition1216WeakDegeneracyCount lastD V.lower = 0 := by omega
  exact ⟨last, wfLast, V, tallies, n, lastD, trace, physical, vWhole, regLast, noTwoLast,
    udLast, noTopLast, properLast, terminal, noIsolated, valid, fourBudget, fullBudget,
    terminalFullReal, exactGood, finalGood, finalWeak⟩

end Boltzmann.Molecule.RawIncidence
