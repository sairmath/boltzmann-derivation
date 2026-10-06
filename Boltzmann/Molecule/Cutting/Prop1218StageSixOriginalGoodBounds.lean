module

public import Boltzmann.Molecule.Cutting.Prop1218StageSixOriginalRawBounds

/-!
# Original Stage 6 (13.23) with the prescribed physical D

Construct the original source's MAINUD execution once. The internally
proved five/one and rho/35 pair bounds apply to that same tally. Its 33A
pieces use original Reduction 1 and its original-lower 33B pieces use the
prescribed D's zero weak degeneracy. This proves both original (13.23)
bounds without a new source comparison or native splitting datum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original Stage 6 source produces one actual complete cutting
satisfying both printed (13.23) good-count bounds under the same D. -/
theorem p1218_stageSix_original_good_bounds
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {d : ℕ} (D : M.SplittingData d)
    (noWeak : M.definition1216WeakDegeneracyCount D U.lower = 0)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state →
      ∀ A : Finset M.Atom, A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D)
    {rho cFive : ℝ} (rhoNonnegative : 0 ≤ rho)
    (crossings : rho / 6 - 20 * cFive⁻¹ * rho ≤ ((M.proposition1218GoodUDConnections U).card : ℝ))
    (full : (M.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho)
    (small : (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) ≤
      upsilon d ^ 2 / 1000000 * rho)
    (constants : 20 * cFive⁻¹ * rho ≤ rho / 42) :
    ∃ (P : M.proposition1217Run) (L T : M.proposition1217Tally)
        (anchors : List (Finset M.Atom × M.Atom)),
      P.start = U.state ∧ M.proposition1218MainudUpperTrace hbond U U P.steps P.remaining anchors ∧
      P.remaining ⊆ U.lower ∧ L.start = P.remaining ∧
      M.proposition1218MainudLowerTrace hbond P.remaining L.steps ∧
      T.start = U.state ∧ T.steps = P.steps ++ L.steps ∧ T.steps.take P.steps.length = P.steps ∧
      T.fourCount ≤ M.proposition1217FullComponentNumber U +
        M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ∧
      T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThree sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      (((M.proposition1218GoodUDConnections U).card : ℝ) -
        ((M.proposition1217FullComponentNumber U : ℝ) +
          (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ))) / 5 ≤
            (T.goodCount D : ℝ) ∧
      rho / 35 ≤ (T.goodCount D : ℝ) := by
  classical
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, lStart, lTrace, tStart, steps, actualPrefix,
    budget, no44, classified, _dominance, five, count⟩ :=
    p1218_stageSix_original_raw_bounds path acyclic regular noTwo top bottom U
      noReverse none proper noTop connected d rhoNonnegative crossings full small constants
  have allGood : ∀ sa ∈ T.steps, M.PieceIsThirtyThree sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D := by
    intro sa member piece
    by_cases typeA : M.PieceIsThirtyThreeA sa.1 sa.2
    · have current : sa.1 ⊆ U.state := tStart ▸
        proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
      exact reductionOne sa.1 current sa.2 (T.piece_subset sa member) typeA
    · have typeB : M.PieceIsThirtyThreeB sa.1 sa.2 := ⟨piece, typeA⟩
      exact p1218_lower_thirtyThreeB_isGoodPiece path acyclic regular noTwo top D noWeak
        (classified sa member typeB) typeB
  have pairs : T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D := by
    apply List.countP_mono_left
    intro sa member piece
    exact decide_eq_true (allGood sa member (of_decide_eq_true piece))
  have pairsReal : (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℝ) ≤
      T.goodCount D := Nat.cast_le.mpr pairs
  have fiveReal : ((M.proposition1218GoodUDConnections U).card : ℝ) ≤
      5 * (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℝ) +
        ((M.proposition1217FullComponentNumber U : ℝ) +
          (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ)) := by
    exact_mod_cast five
  exact ⟨P, L, T, anchors, pStart, pTrace, pLower, lStart, lTrace, tStart, steps, actualPrefix,
    budget, no44, classified, allGood, by linarith, count.trans pairsReal⟩

end Boltzmann.Molecule.RawIncidence
