module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourCompleteSource
public import Boltzmann.Molecule.Cutting.Prop1218MainudWeakerCrossingBound

/-!
# The actual Stage 4 output feeds the same complete MAINUD execution

Consume the physical Stage 4 source producer once, then run MAINUD once
on its actual final native output. Preserve the original physical trace,
detached cleanup, input component budgets and prescribed splitting data,
together with the same MAINUD P, L, T and all their literal trace facts.
The additional crossing estimate is explicitly the weaker six-and-two
bound. No choice rule, Stage 6 constant or original closure claim changes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The original Stage 4 source construction supplies all prerequisites
for an actual MAINUD execution on its own native output, including the
same output's prescribed physical 33B goodness. The separate weaker
crossing estimate is retained without asserting original (13.13). -/
theorem p1218_stageFour_complete_source_mainud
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
          free.incidence.PieceIsThirtyThreeB S B → free.incidence.IsGoodPiece S B freeD) ∧
    ∃ (P : free.incidence.proposition1217Run) (L T : free.incidence.proposition1217Tally)
      (anchors : List (Finset free.incidence.Atom × free.incidence.Atom)),
      P.start = W.state ∧
      free.incidence.proposition1218MainudUpperTrace native W W P.steps P.remaining anchors ∧
      P.remaining ⊆ W.lower ∧ W.upper ∩ P.remaining = ∅ ∧
      free.incidence.proposition1218StageThreeOvProper native P.remaining P.remaining ∧
      L.start = P.remaining ∧ free.incidence.proposition1218MainudLowerTrace native P.remaining L.steps ∧
      (∀ sa ∈ L.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      L.fourCount = 0 ∧ T.start = W.state ∧
      T.steps = P.steps ++ L.steps ∧ T.steps.take P.steps.length = P.steps ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount = P.fourCount ∧
      T.fourCount ≤ (free.incidence.proposition1217FullComponentNumber W +
        free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W)) ∧
      T.fortyFourCount = 0 ∧
      W.lower.card ≤ P.remaining.card +
        3 * P.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) +
          (free.incidence.proposition1217FullComponentNumber W +
        free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W)) ∧
      (free.incidence.proposition1218StageTwoDegreeThree P.remaining P.remaining).card =
        (free.incidence.proposition1218StageTwoLowerComponents P.remaining P.remaining).card +
          L.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
      (free.incidence.proposition1218StageTwoZ0 P.remaining P.remaining).card ≤
        2 * L.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
      (free.incidence.proposition1218GoodUDConnections W).card ≤
        2 * L.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) +
        6 * P.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (free.incidence.proposition1217FullComponentNumber W +
          free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W)) ∧
      (free.incidence.proposition1218GoodUDConnections W).card ≤
        6 * T.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (free.incidence.proposition1217FullComponentNumber W +
          free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W)) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ W.lower) ∧
      (∀ (d : ℕ) (D : free.incidence.SplittingData d), free.incidence.definition1216WeakDegeneracyCount D W.lower = 0 →
        ∀ sa ∈ T.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → free.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      ∀ sa ∈ T.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        free.incidence.IsGoodPiece sa.1 sa.2 freeD := by
  classical
  obtain ⟨middle, wfMiddle, V, middleWhole, tallies, n, middleD,
    trace, physical, valid, terminal, noIsolated, fullBudget, result⟩ :=
    p1218_stageFour_complete_source data wf regular noTwo hbond U whole ud noTop proper
      noConnections D noWeak initialGood initialFull initialLower constants
  let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
  let free := generalCutOutputData middle wfMiddle Aᶜ true
  let W := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
  let wfFree := generalCutOutputData_wellFormed middle wfMiddle Aᶜ true
  let freeD := p1218_actual_output_splittingData middle wfMiddle Aᶜ true middleD
  obtain ⟨cleanup, cleanupStart, cleanupNoB, cleanupNo44, cleanupCost, totalCost,
    regFree, noTwoFree, udFree, noTopFree, noConnectionsFree, properFree, connected,
    weakFree, fullFree, exactGood, goodFree, terminalFree, noIsolatedFree, lowerGood⟩ := result
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, splitBound, totalBound, classified, good⟩ :=
    p1218_mainud_complete_weaker_crossing_bound wfFree.linePathWellFormed wfFree.parentAcyclic
      regFree noTwoFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts W
      udFree.2.2.2.2 noConnectionsFree properFree noTopFree connected
  exact ⟨middle, wfMiddle, V, middleWhole, tallies, n, middleD,
    trace, physical, valid, terminal, noIsolated, fullBudget,
    cleanup, cleanupStart, cleanupNoB, cleanupNo44, cleanupCost, totalCost,
    regFree, noTwoFree, udFree, noTopFree, noConnectionsFree, properFree, connected,
    weakFree, fullFree, exactGood, goodFree, terminalFree, noIsolatedFree, lowerGood,
    P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, splitBound, totalBound, classified, good, good d freeD weakFree⟩

end Boltzmann.Molecule.RawIncidence
