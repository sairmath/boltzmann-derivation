module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourCompleteRawSource
public import Boltzmann.Molecule.Cutting.Prop1218StageFourTallyReplay
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRawComplete
public import Boltzmann.Molecule.Cutting.Prop1218StageSixOriginalRawBounds

/-!
# Both terminal branches replay through one geometric Stage 4 execution

Run the actual mixed Stage 4 producer and detached cleanup once, then one
terminal branch at the original X1 threshold. Literal replay preserves all
Four costs and the actual terminal 33 gain, with every 33B in the input's
lower carrier. This geometric theorem has no splitting-data premise. The
small branch satisfies the original five/one and rho/35 bounds, derived
from the unrounded budget of this same Stage 4 execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem trace_regular
    {data last : MoleculeData} {U : data.incidence.proposition1217UD}
    {V : last.incidence.proposition1217UD}
    {tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {n : ℕ}
    (trace : proposition1218StageFourActualTrace data U tallies last V n) :
    data.incidence.IsRegular → last.incidence.IsRegular := by
  induction trace with
  | nil data U => exact id
  | fixed data wf hbond U whole A inside full e boundary tally start rest ih =>
      intro regular
      exact ih (generalCutOutputData_isRegular data wf Aᶜ regular true)
  | isolated data wf hbond U whole A inside nonempty boundary tally start rest ih =>
      intro regular
      exact ih (generalCutOutputData_isRegular data wf Aᶜ regular true)

/-- One source-generated actual Stage 4 execution, cleanup and terminal
branch produce a complete input tally with exact costs and all-33 gain. -/
theorem p1218_stageFour_original_raw_input_dichotomy
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    (d : ℕ)
    {rho3 cThree cFive : ℝ}
    (rhoNonnegative : 0 ≤ rho3)
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent U.lower //
      ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} : ℝ) ≤ cThree⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42) :
    ∃ (middle : MoleculeData) (wfMiddle : middle.WellFormed) (V : middle.incidence.proposition1217UD)
      (middleWhole : V.state = Finset.univ)
      (tallies : List (Σ output : MoleculeData, output.incidence.proposition1217Tally))
      (n : ℕ),
      proposition1218StageFourActualTrace data U tallies middle V n ∧
      let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
      let fixed := generalCutOutputData middle wfMiddle Aᶜ false
      let free := generalCutOutputData middle wfMiddle Aᶜ true
      let W := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
      ∃ (cleanup : fixed.incidence.proposition1217Tally) (terminal : free.incidence.proposition1217Tally)
        (T : data.incidence.proposition1217Tally),
        cleanup.start = Finset.univ ∧ cleanup.thirtyThreeBCount = 0 ∧ cleanup.fortyFourCount = 0 ∧
        (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount ≤
          (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
            ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card +
          Nat.card {c : data.incidence.BondComponent U.lower //
            ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} ∧
        terminal.start = Finset.univ ∧ terminal.fortyFourCount = 0 ∧
        (∀ sa ∈ terminal.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ W.lower) ∧
        T.start = U.state ∧ T.fortyFourCount = 0 ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ U.lower) ∧
        T.fourCount = (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount + terminal.fourCount ∧
        terminal.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) ∧
        rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤ ((free.incidence.proposition1218GoodUDConnections W).card : ℝ) ∧
        rho3 / 7 ≤ ((free.incidence.proposition1218GoodUDConnections W).card : ℝ) ∧
        (free.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
        ((upsilon d ^ 2 / 1000000 * rho3 ≤
            (free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W) : ℝ) ∧
          upsilon d ^ 2 / 10000000 * rho3 ≤ ((T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) : ℝ) ∧
          (terminal.fourCount : ℝ) ≤ (cThree⁻¹ + 10 * cFive⁻¹) * rho3) ∨
        ((free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W) : ℝ) ≤
            upsilon d ^ 2 / 1000000 * rho3 ∧
          (free.incidence.proposition1218GoodUDConnections W).card ≤ 5 * (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) +
            (free.incidence.proposition1217FullComponentNumber W +
              free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W)) ∧
          rho3 / 35 ≤ ((T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) : ℝ) ∧
          (terminal.fourCount : ℝ) ≤ (10 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3)) := by
  obtain ⟨middle, wfMiddle, V, middleWhole, tallies, n,
    trace, valid, _terminal, _noIsolated, _fullBudget, result⟩ :=
    p1218_stageFour_complete_raw_source data wf regular noTwo hbond U whole ud noTop proper
      none initialGood initialFull initialLower constants
  let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
  let fixed := generalCutOutputData middle wfMiddle Aᶜ false
  let free := generalCutOutputData middle wfMiddle Aᶜ true
  let W := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
  let wfFree := generalCutOutputData_wellFormed middle wfMiddle Aᶜ true
  let native := wfFree.linePathWellFormed.bondOrientation
  have regMiddle := trace_regular trace regular
  obtain ⟨cleanup, cleanupStart, cleanupNoB, cleanupNo44, _cleanupCost, totalCost,
    regFree, noTwoFree, udFree, noTopFree, noneFree, properFree, connected,
    fullFree, exactGood, goodFree, terminalFree, noIsolatedFree⟩ := result
  have lowerFree : (Nat.card {c : free.incidence.BondComponent W.lower //
      free.incidence.r106IsFullIn W.state (free.incidence.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3 := by
    have boundary := (p1218_stageFour_detached_lower_carrier_properties middle.incidence
      wfMiddle.linePathWellFormed.bondOrientation V.lower).2.2
    have current := p1218_stageFour_isolated_full_lower_le middle wfMiddle
      wfMiddle.linePathWellFormed.bondOrientation V middleWhole A boundary
    exact (Nat.cast_le.mpr (current.trans (p1218_stageFour_actual_trace_full_lower_budget trace))).trans initialLower
  have replay (terminal : free.incidence.proposition1217Tally)
      (start : terminal.start = Finset.univ) (no44 : terminal.fortyFourCount = 0)
      (lower : ∀ sa ∈ terminal.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ W.lower) :
      ∃ T : data.incidence.proposition1217Tally,
        T.start = U.state ∧ T.fortyFourCount = 0 ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ U.lower) ∧
        T.fourCount = (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount + terminal.fourCount ∧
        terminal.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) := by
    obtain ⟨P, Q, middleT, _, _, pSteps, _, _, _, _, mStart, _, _, mNo44, mCost, mGain, _, located⟩ :=
      p1218_actual_cut_tallies_compose middle wfMiddle regMiddle A terminal cleanup
        start no44 cleanupStart cleanupNoB cleanupNo44
    have pLower := p1218_stageFour_free_replay_thirtyThreeB_lower
      middle wfMiddle regMiddle V middleWhole A terminal P no44 pSteps lower
    have middleLower : ∀ sa ∈ middleT.steps,
        middle.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ V.lower := by
      intro sa member shape
      exact pLower sa (located sa member shape).1 shape
    obtain ⟨T, tStart, tNo44, tCost, tGain, _shapes, tGoodB⟩ :=
      p1218_stageFour_actual_trace_original_tally trace regular valid middleT mStart mNo44 middleLower
    refine ⟨T, tStart.trans whole.symm, tNo44, tGoodB, ?_, mGain.trans tGain⟩
    rw [tCost, mCost]
    omega
  refine ⟨middle, wfMiddle, V, middleWhole, tallies, n, trace, ?_⟩
  by_cases large : upsilon d ^ 2 / 1000000 * rho3 ≤
      (free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W) : ℝ)
  · obtain ⟨L, P, R, terminal, _lStart, _lTrace, _pStart, _pEnd, _pSteps, _pFour,
      _pBudget, _rStart, _rFour, _rNoB, _rNo44, nativeStart, _nativeSteps, _nativePrefix, _nativeFour, budget,
      _gain, gain, lower, no44, _upperTrace⟩ :=
      p1218_stageFive_complete_raw_exists free wfFree regFree noTwoFree native W rfl udFree.1 udFree.2.2.1
        udFree.2.2.2.2 noTopFree properFree terminalFree noIsolatedFree
    obtain ⟨T, tStart, tNo44, tGoodB, tCost, tGain⟩ := replay terminal nativeStart no44 lower
    have typeACount : terminal.toproposition1217Run.thirtyThreeACount ≤
        terminal.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) := by
      apply List.countP_mono_left
      intro sa _ shape
      exact decide_eq_true (of_decide_eq_true shape).1
    have countReal : (terminal.toproposition1217Run.thirtyThreeACount : ℝ) ≤ ((T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) : ℝ) :=
      Nat.cast_le.mpr (typeACount.trans tGain)
    have good : upsilon d ^ 2 / 10000000 * rho3 ≤ ((T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) : ℝ) := by linarith
    have costReal : (terminal.fourCount : ℝ) ≤
        (Nat.card {c : free.incidence.BondComponent W.lower //
          free.incidence.r106IsFullIn W.state (free.incidence.componentOfClass W.lower c)} : ℝ) +
          (free.incidence.proposition1217FullComponentNumber W : ℝ) := by exact_mod_cast budget
    have four : (terminal.fourCount : ℝ) ≤ (cThree⁻¹ + 10 * cFive⁻¹) * rho3 := by nlinarith
    exact ⟨cleanup, terminal, T, cleanupStart, cleanupNoB, cleanupNo44, totalCost,
      nativeStart, no44, lower, tStart, tNo44, tGoodB, tCost, tGain, exactGood, goodFree, fullFree,
      Or.inl ⟨large, good, four⟩⟩
  · have small := le_of_lt (lt_of_not_ge large)
    obtain ⟨P, L, terminal, anchors, _pStart, _pTrace, _pLower, _lStart, _lTrace,
      nativeStart, _steps, _actualPrefix, budget, no44, lower, _dominance, totalBound, count⟩ :=
      p1218_stageSix_original_raw_bounds wfFree.linePathWellFormed wfFree.parentAcyclic
        regFree noTwoFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts W
        udFree.2.2.2.2 noneFree properFree noTopFree connected d rhoNonnegative
        exactGood fullFree small constants
    obtain ⟨T, tStart, tNo44, tGoodB, tCost, tGain⟩ := replay terminal nativeStart no44 lower
    have good : (free.incidence.proposition1218GoodUDConnections W).card ≤ 5 * (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) +
        (free.incidence.proposition1217FullComponentNumber W +
          free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W)) :=
      totalBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 tGain) _)
    have countReal : rho3 / 35 ≤ ((T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2))) : ℝ) :=
      count.trans (Nat.cast_le.mpr tGain)
    have costReal : (terminal.fourCount : ℝ) ≤
        (free.incidence.proposition1217FullComponentNumber W : ℝ) +
          (free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W) : ℝ) := by
      exact_mod_cast budget
    have four : (terminal.fourCount : ℝ) ≤ (10 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3 := by nlinarith
    exact ⟨cleanup, terminal, T, cleanupStart, cleanupNoB, cleanupNo44, totalCost,
      nativeStart, no44, lower, tStart, tNo44, tGoodB, tCost, tGain, exactGood, goodFree, fullFree,
      Or.inr ⟨small, good, countReal, four⟩⟩

end Boltzmann.Molecule.RawIncidence
