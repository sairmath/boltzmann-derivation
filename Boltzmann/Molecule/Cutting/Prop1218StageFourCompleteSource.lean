module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourCleanupUpperBoundary
public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB

/-!
# The same source-generated Stage 4 execution and detached cleanup

Run the mixed physical producer once, then clean its source-determined
union of detached full lower components once. The same final native molecule
satisfies Definition 13.12(i)--(ii), (13.20), the original full-upper bound,
and absence of lower weak degeneracies under its prescribed physical data.
Both stages' native tally costs are charged to initial component budgets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Source-generated Stage 4 output, including detached lower cleanup, on
one physical execution. The original numerical and structural input bounds
produce the final MAINUD prerequisites; no final budget is assumed. -/
theorem p1218_stageFour_complete_source
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noConnections : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0)
    {rho3 cThree cFive : ℝ}
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent U.lower //
      ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} : ℝ) ≤ cThree⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42) :
    ∃ (middle : MoleculeData) (wfMiddle : middle.WellFormed) (V : middle.incidence.proposition1217UD)
        (middleWhole : V.state = Finset.univ)
        (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally))
        (n : ℕ) (middleD : middle.incidence.SplittingData d),
      proposition1218StageFourActualTrace data U tallies middle V n ∧
      proposition1218StageFourPhysicalTrace d data U D tallies middle V middleD n ∧
      (∀ entry ∈ tallies, entry.2.start = Finset.univ ∧ entry.2.thirtyThreeBCount = 0 ∧ entry.2.fortyFourCount = 0) ∧
      (∀ A ⊆ V.upper, middle.incidence.r106IsFullIn Finset.univ A → ∀ e : middle.incidence.BondEdge,
        middle.incidence.udIntactBondsBetween wfMiddle.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ {e}) ∧
      (∀ A ⊆ V.upper, A.Nonempty →
        middle.incidence.udIntactBondsBetween wfMiddle.linePathWellFormed.bondOrientation Finset.univ A (Finset.univ \ A) ≠ ∅) ∧
      n + middle.incidence.proposition1217FullComponentNumber V ≤ data.incidence.proposition1217FullComponentNumber U ∧
      let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
      let fixed := generalCutOutputData middle wfMiddle Aᶜ false
      let free := generalCutOutputData middle wfMiddle Aᶜ true
      let W := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
      let native := (generalCutOutputData_wellFormed middle wfMiddle Aᶜ true).linePathWellFormed.bondOrientation
      let freeD := p1218_actual_output_splittingData middle wfMiddle Aᶜ true middleD
      ∃ cleanup : fixed.incidence.proposition1217Tally,
        cleanup.start = Finset.univ ∧ cleanup.thirtyThreeBCount = 0 ∧ cleanup.fortyFourCount = 0 ∧
        (cleanup.fourCount : ℝ) ≤ cThree⁻¹ * rho3 ∧
        (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount ≤
          (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
            ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card +
          Nat.card {c : data.incidence.BondComponent U.lower //
            ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} ∧
        free.incidence.IsRegular ∧ free.incidence.NoTwoOvSegments ∧
        free.incidence.proposition1217IsUDMolecule native W ∧
        free.incidence.NoCTopFixedEndIn W.state W.upper ∧
        free.incidence.proposition1218SourceUpperTwoConnections W = ∅ ∧
        free.incidence.proposition1218StageThreeOvProper native W.state W.lower ∧
        (∀ c : free.incidence.BondComponent W.lower,
          (∀ a ∈ free.incidence.componentOfClass W.lower c, free.incidence.degreeIn W.state a = 4) →
          (free.incidence.udIntactBondsBetween native W.state (free.incidence.componentOfClass W.lower c) W.upper).Nonempty) ∧
        free.incidence.definition1216WeakDegeneracyCount freeD W.lower = 0 ∧
        (free.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
        rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤ ((free.incidence.proposition1218GoodUDConnections W).card : ℝ) ∧
        rho3 / 7 ≤ ((free.incidence.proposition1218GoodUDConnections W).card : ℝ) ∧
        (∀ B ⊆ W.upper, free.incidence.r106IsFullIn Finset.univ B → ∀ e : free.incidence.BondEdge,
          free.incidence.udIntactBondsBetween native Finset.univ B (Finset.univ \ B) ≠ {e}) ∧
        (∀ B ⊆ W.upper, B.Nonempty →
          free.incidence.udIntactBondsBetween native Finset.univ B (Finset.univ \ B) ≠ ∅) ∧
        (∀ (S B : Finset free.incidence.Atom), B ⊆ W.lower →
          free.incidence.PieceIsThirtyThreeB S B → free.incidence.IsGoodPiece S B freeD) := by
  classical
  obtain ⟨middle, wfMiddle, V, tallies, n, middleD, trace, physical, middleWhole,
      regMiddle, noTwoMiddle, udMiddle, noTopMiddle, properMiddle, terminal, noIsolated,
      valid, fourBudget, fullBudget, fullBound, exactMiddle, goodMiddle, weakMiddle⟩ :=
    p1218_stageFour_actual_source data wf regular noTwo hbond U whole ud noTop proper D noWeak
      initialGood initialFull constants
  have noConnectionsMiddle := p1218_stageFour_actual_trace_source_no_twoConnections
    trace noTwo wfMiddle noTwoMiddle udMiddle noConnections
  let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
  let free := generalCutOutputData middle wfMiddle Aᶜ true
  let W := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
  obtain ⟨cleanup, start, noB, no44, cost, regFree, noTwoFree, udFree, noTopFree, properFree,
      noConnectionsFree, weakFree, goodRetained, fullRetained, connected⟩ :=
    p1218_stageFour_detached_lower_cleanup middle wfMiddle regMiddle noTwoMiddle
      wfMiddle.linePathWellFormed.bondOrientation V middleWhole udMiddle noTopMiddle properMiddle
      noConnectionsMiddle middleD weakMiddle
  have costInitial : cleanup.fourCount ≤ Nat.card {c : data.incidence.BondComponent U.lower //
      ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} :=
    cost.trans (p1218_stageFour_actual_trace_full_lower_budget trace)
  have costReal : (cleanup.fourCount : ℝ) ≤ cThree⁻¹ * rho3 :=
    (Nat.cast_le.mpr costInitial).trans initialLower
  have totalCost : (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card +
      Nat.card {c : data.incidence.BondComponent U.lower //
        ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} := by omega
  have goodReal : ((middle.incidence.proposition1218GoodUDConnections V).card : ℝ) ≤
      ((free.incidence.proposition1218GoodUDConnections W).card : ℝ) := Nat.cast_le.mpr goodRetained
  have finalFull : (free.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 :=
    (Nat.cast_le.mpr fullRetained).trans fullBound
  have isolated := (p1218_stageFour_detached_lower_carrier_properties middle.incidence
    wfMiddle.linePathWellFormed.bondOrientation V.lower).2.2
  obtain ⟨terminalFree, noIsolatedFree⟩ := p1218_isolated_actual_upper_terminal middle wfMiddle
    wfMiddle.linePathWellFormed.bondOrientation V middleWhole A isolated terminal noIsolated
  exact ⟨middle, wfMiddle, V, middleWhole, tallies, n, middleD, trace, physical, valid,
    terminal, noIsolated, fullBudget, cleanup, start, noB, no44, costReal, totalCost,
    regFree, noTwoFree, udFree, noTopFree, noConnectionsFree, properFree, connected,
    weakFree, finalFull, exactMiddle.trans goodReal, goodMiddle.trans goodReal, terminalFree, noIsolatedFree,
    fun _ _ inside shape => p1218_lower_thirtyThreeB_isGoodPiece
      (generalCutOutputData_wellFormed middle wfMiddle Aᶜ true).linePathWellFormed
      (generalCutOutputData_wellFormed middle wfMiddle Aᶜ true).parentAcyclic
      regFree noTwoFree (generalCutOutputData_wellFormed middle wfMiddle Aᶜ true).atomsHaveTwoTopPorts
      _ weakFree inside shape⟩

end Boltzmann.Molecule.RawIncidence
