module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveEquation
public import Boltzmann.Molecule.Cutting.Prop1218StageSixAlternativeEquation

/-!
# An actual native-input splitting in both branches of the original dichotomy

Compare the original X1 component count with the printed threshold. The
large branch uses the proved original Stage 5 producer. The small branch
uses the explicitly alternative six-and-two proof of (12.26). Only the
chosen branch runs, and its actual tally, source lower run and literal
chronological traces remain visible in the result.

This constructs a splitting of the native input satisfying the original
conclusion. It neither proves original Proposition 13.13 nor assembles
prior physical reductions into this native tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The original branch threshold decides between two actual producers.
The same chosen tally satisfies (12.26), with its actual branch execution
retained. The small branch proof is explicitly alternative. -/
theorem p1218_native_alternative_dichotomy
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    (connected : ∀ c : data.incidence.BondComponent U.lower,
      (∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4) →
      (data.incidence.udIntactBondsBetween hbond U.state (data.incidence.componentOfClass U.lower c) U.upper).Nonempty)
    (noSingleton : ∀ B ⊆ U.upper, data.incidence.r106IsFullIn Finset.univ B → ∀ e : data.incidence.BondEdge,
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ U.upper, B.Nonempty →
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ S → data.incidence.PieceIsThirtyThreeA S A →
        data.incidence.IsGoodPiece S A D)
    {rho3 cThree cFour cFive : ℝ} (rhoNonneg : 0 ≤ rho3) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (crossings : rho3 / 7 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (lowerFull : (Nat.card {c : data.incidence.BondComponent U.lower //
      data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} : ℝ) ≤ cThree⁻¹ * rho3)
    (upperFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (stageFourConstants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (cThree⁻¹ + 10 * cFive⁻¹)) :
    let M := data.incidence
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf U.lower true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    ∃ T : M.proposition1217Tally,
      T.start = U.state ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower ∧ M.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      ((upsilon d ^ 2 / 1000000 * rho3 ≤
          (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) ∧
        ∃ (L : free.incidence.proposition1217Tally) (P : M.proposition1217Run) (V : M.proposition1217Tally),
          L.start = Finset.univ ∧ free.incidence.proposition1218LowerFinishTrace native Finset.univ L.steps ∧
          P.start = U.state ∧ P.remaining = U.upper ∧
          P.steps = L.steps.map (fun sa => (Finset.univ \ (U.lower \ sa.1.image decode), sa.2.image decode)) ∧
          V.start = U.upper ∧ T.steps = P.steps ++ V.steps ∧ T.steps.take P.steps.length = P.steps ∧
          upsilon d ^ 2 / 10000000 * rho3 ≤ (T.goodCount D : ℝ) ∧
          (T.fourCount : ℝ) ≤ (cThree⁻¹ + 10 * cFive⁻¹) * rho3) ∨
        ((M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) ≤
          upsilon d ^ 2 / 1000000 * rho3 ∧
        ∃ (P : M.proposition1217Run) (L : M.proposition1217Tally)
          (anchors : List (Finset M.Atom × M.Atom)),
          P.start = U.state ∧ M.proposition1218MainudUpperTrace hbond U U P.steps P.remaining anchors ∧
          P.remaining ⊆ U.lower ∧ U.upper ∩ P.remaining = ∅ ∧
          M.proposition1218StageThreeOvProper hbond P.remaining P.remaining ∧
          L.start = P.remaining ∧ M.proposition1218MainudLowerTrace hbond P.remaining L.steps ∧
          T.steps = P.steps ++ L.steps ∧ T.steps.take P.steps.length = P.steps ∧
          (M.proposition1218GoodUDConnections U).card ≤ 6 * T.goodCount D +
            2 * (M.proposition1217FullComponentNumber U +
              M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
          (T.fourCount : ℝ) ≤ (10 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3)) ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  intro M free native atoms decode
  by_cases large : upsilon d ^ 2 / 1000000 * rho3 ≤
      (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ)
  · obtain ⟨L, P, V, T, lStart, lTrace, pStart, pEnd, pSteps, _pFour, vStart,
      tStart, steps, actualPrefix, gain, four, goodB, no44, equation, conclusion⟩ :=
      p1218_stageFive_original_equation1226 data wf regular noTwo hbond U whole ud.1 ud.2.2.1
        ud.2.2.2.2 noTop proper noSingleton noIsolated D noWeak rhoNonneg reductionOne large
        lowerFull upperFull constants
    exact ⟨T, tStart, no44, goodB, equation,
      Or.inl ⟨large, L, P, V, lStart, lTrace, pStart, pEnd, pSteps, vStart,
        steps, actualPrefix, gain, four⟩, conclusion⟩
  · have small := le_of_lt (lt_of_not_ge large)
    obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
      _lShapes, _lFour, tStart, steps, actualPrefix, _shapes, _four, _budget, no44, _cost,
      _naturalBalance, _twoMarks, _splitBound, _totalBound, classified, good,
      _allGood, _pairCount, goodBound, fourBound, equation, conclusion⟩ :=
      p1218_stageSix_alternative_equation1226 wf.linePathWellFormed wf.parentAcyclic
        regular noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts U
        ud.2.2.2.2 none proper noTop connected D noWeak reductionOne rhoNonneg cThreeNonneg
        crossings upperFull small stageFourConstants constants
    exact ⟨T, tStart, no44, fun sa member shape =>
      ⟨classified sa member shape, good d D noWeak sa member shape⟩, equation,
      Or.inr ⟨small, P, L, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
        steps, actualPrefix, goodBound, fourBound⟩, conclusion⟩

end Boltzmann.Molecule.RawIncidence
