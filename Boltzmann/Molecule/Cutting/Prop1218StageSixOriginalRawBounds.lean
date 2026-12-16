module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFourTwoBound

/-!
# Original Stage 6 pair lower bounds from its actual source budgets

Use the same complete MAINUD producer and its four-and-two count. The
original unrounded Stage 4 good-connection bound, full-upper budget and
printed small-X1 threshold imply K >= 6*mu internally. Therefore this
actual Stage 6 source satisfies the original five/one bound, and the same
source margin gives rho/35. No additional source comparison, stronger
constant or selection rule is assumed. General Proposition 13.13 remains
outside this source-specific result. Physical goodness is evaluated later.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem original_source_arithmetic
    (d : ℕ) {rho cFive K H X N : ℝ}
    (rhoNonnegative : 0 ≤ rho)
    (crossings : rho / 6 - 20 * cFive⁻¹ * rho ≤ K)
    (full : H ≤ 10 * cFive⁻¹ * rho)
    (small : X ≤ upsilon d ^ 2 / 1000000 * rho)
    (constants : 20 * cFive⁻¹ * rho ≤ rho / 42)
    (fourTwo : K ≤ 4 * N + 2 * (H + X)) :
    6 * (H + X) ≤ K ∧ K ≤ 5 * N + (H + X) ∧ rho / 35 ≤ N := by
  have positive := upsilon_pos d
  have belowOne := upsilon_lt_one d
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith
  have scaled := mul_le_mul_of_nonneg_right square rhoNonnegative
  have marks : H + X ≤ 10 * cFive⁻¹ * rho + rho / 1000000 := by nlinarith
  have six : 6 * (H + X) ≤ K := by nlinarith
  have five : K ≤ 5 * N + (H + X) := by linarith
  exact ⟨six, five, by nlinarith⟩

/-- On the actual Stage 6 source, construct one complete MAINUD tally
with the original five/one and rho/35 pair bounds. The needed source
dominance follows internally from the original budgets. -/
theorem p1218_stageSix_original_raw_bounds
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
    (d : ℕ) {rho cFive : ℝ} (rhoNonnegative : 0 ≤ rho)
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
      6 * (M.proposition1217FullComponentNumber U +
        M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ≤
          (M.proposition1218GoodUDConnections U).card ∧
      (M.proposition1218GoodUDConnections U).card ≤
        5 * T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (M.proposition1217FullComponentNumber U +
            M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      rho / 35 ≤ ((T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))) : ℝ) := by
  classical
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, _pEmpty, _pProper, lStart, lTrace,
    _lShapes, _lFour, tStart, steps, actualPrefix, _shapes, _four, budget, no44, _cost,
    _naturalBalance, _twoMarks, _splitBound, totalBound, classified, _good⟩ :=
    p1218_mainud_complete_four_two_crossing_bound path acyclic regular noTwo top bottom U
      noReverse none proper noTop connected
  have fourTwo : ((M.proposition1218GoodUDConnections U).card : ℝ) ≤
      4 * (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℝ) +
        2 * ((M.proposition1217FullComponentNumber U : ℝ) +
          (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ)) := by
    exact_mod_cast totalBound
  obtain ⟨six, five, count⟩ := original_source_arithmetic d rhoNonnegative crossings full small constants fourTwo
  refine ⟨P, L, T, anchors, pStart, pTrace, pLower, lStart, lTrace, tStart, steps, actualPrefix,
    budget, no44, classified, ?_, ?_, count⟩
  · exact_mod_cast six
  · exact_mod_cast five

end Boltzmann.Molecule.RawIncidence
