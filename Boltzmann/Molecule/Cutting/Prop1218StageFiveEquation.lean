module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveComplete

/-!
# Equation (12.26) for the actual original Stage 5 branch

Under the printed Reduction 1 convention, the same complete tally's 33A
count is goodCount for a lower bound. The original large-X1 branch and
original layer full-component bounds imply the gain inequality, under the
explicit constant hierarchy. The produced tally and physical lower Run
are retained; no final good count, Four count or equation is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The Stage 5 source geometry and printed branch inequalities produce
(12.26) for the same original complete tally and physical D. Reduction 1's
33A-good convention is explicit, not asserted for arbitrary D. -/
theorem p1218_stageFive_original_equation1226
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (forest : data.incidence.IsForestIn hbond U.upper)
    (originalNoTwo : ∀ a ∈ U.upper, data.incidence.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noSingleton : ∀ B ⊆ U.upper, data.incidence.r106IsFullIn Finset.univ B → ∀ e : data.incidence.BondEdge,
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ U.upper, B.Nonempty →
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0)
    {rho3 cThree cFour cFive : ℝ} (rhoNonneg : 0 ≤ rho3)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ S → data.incidence.PieceIsThirtyThreeA S A →
        data.incidence.IsGoodPiece S A D)
    (large : upsilon d ^ 2 / 1000000 * rho3 ≤
      (data.incidence.proposition1218OvComponentNumber U.state (data.incidence.proposition1218MainudX1 U) : ℝ))
    (lowerFull : (Nat.card {c : data.incidence.BondComponent U.lower //
      data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} : ℝ) ≤ cThree⁻¹ * rho3)
    (upperFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (cThree⁻¹ + 10 * cFive⁻¹)) :
    let M := data.incidence
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf U.lower true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    ∃ (L : free.incidence.proposition1217Tally) (P : M.proposition1217Run)
      (V T : M.proposition1217Tally),
      L.start = Finset.univ ∧ free.incidence.proposition1218LowerFinishTrace native Finset.univ L.steps ∧
      P.start = U.state ∧ P.remaining = U.upper ∧
      P.steps = L.steps.map (fun sa => (Finset.univ \ (U.lower \ sa.1.image decode), sa.2.image decode)) ∧
      P.fourCount = L.fourCount ∧ V.start = U.upper ∧
      T.start = U.state ∧ T.steps = P.steps ++ V.steps ∧ T.steps.take P.steps.length = P.steps ∧
      upsilon d ^ 2 / 10000000 * rho3 ≤ (T.goodCount D : ℝ) ∧
      (T.fourCount : ℝ) ≤ (cThree⁻¹ + 10 * cFive⁻¹) * rho3 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower ∧ M.IsGoodPiece sa.1 sa.2 D) ∧
      T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  intro M free native atoms decode
  obtain ⟨L, P, V, T, lStart, lTrace, _lGood, _lCount, _lNo44, pStart, pEnd, pSteps, pFour,
      _pBudget, vStart, _vFour, _vNoB, _vNo44, tStart, tSteps, tPrefix, _tFour, budget,
      _gain, gain, goodB, no44, _pGood, _vGood, _upperTrace⟩ :=
    p1218_stageFive_complete_exists data wf regular noTwo hbond U whole forest originalNoTwo
      noReverse noTop proper noSingleton noIsolated D noWeak
  have pairGood : T.toproposition1217Run.thirtyThreeACount ≤ T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    have current : sa.1 ⊆ U.state := tStart ▸
      proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
    exact decide_eq_true (reductionOne sa.1 current sa.2 (T.piece_subset sa member)
      (of_decide_eq_true shape))
  have pairReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤ (T.goodCount D : ℝ) :=
    Nat.cast_le.mpr pairGood
  have good : upsilon d ^ 2 / 10000000 * rho3 ≤ (T.goodCount D : ℝ) := by
    linarith
  have budgetReal : (T.fourCount : ℝ) ≤
      (Nat.card {c : M.BondComponent U.lower // M.r106IsFullIn U.state (M.componentOfClass U.lower c)} : ℝ) +
        (M.proposition1217FullComponentNumber U : ℝ) := by exact_mod_cast budget
  have four : (T.fourCount : ℝ) ≤ (cThree⁻¹ + 10 * cFive⁻¹) * rho3 := by
    nlinarith
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 := by
    have positive : 0 ≤ upsilon d / 2 := div_nonneg (upsilon_pos d).le (by norm_num)
    have weighted := mul_le_mul_of_nonneg_left good positive
    have cost := mul_le_mul_of_nonneg_left four (Nat.cast_nonneg d)
    have net := mul_le_mul_of_nonneg_right constants rhoNonneg
    unfold proposition1217Equation1226 proposition1217Gain
    nlinarith
  exact ⟨L, P, V, T, lStart, lTrace, pStart, pEnd, pSteps, pFour, vStart, tStart, tSteps,
    tPrefix, good, four, goodB, no44, equation,
    T, tStart, no44, fun sa member shape => (goodB sa member shape).2, equation⟩

end Boltzmann.Molecule.RawIncidence
