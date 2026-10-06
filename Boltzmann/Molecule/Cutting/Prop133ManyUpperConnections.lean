module

public import Boltzmann.Molecule.Cutting.Prop133PreprocessedDualGain

/-!
# Proposition 13.3 Part 2 from actual preprocessed general C/O 2CONNDN

The original Reduction 2 full-upper budget, few lower components and many
original upper M2 atoms imply (12.26) for the same D and rho3, using the
actual detached-UP prefix followed by the generated complete dual tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Original Proposition 13.3 Part 2, with its actual preprocessing cost
and same-source physical gain. Only the scalar constant hierarchy remains
to be discharged by the original hundredth powers. -/
theorem p133_many_upper_connections_equation1226
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    {d : ℕ} (D : M.SplittingData d)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom,
      A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D)
    (rhoNonnegative : 0 ≤ rho3)
    (few : (M.bondComponentNumber U.lower : ℝ) ≤ cThree⁻¹ * rho3)
    (many : cTwo⁻¹ * rho3 ≤ ((M.proposition1218SourceUpperTwoConnections U).card : ℝ))
    (constants : cFour⁻¹ ≤ upsilon d ^ 3 / 512 * cTwo⁻¹ -
      ((d : ℝ) + 1) * cThree⁻¹ - 10 * (d : ℝ) * cFive⁻¹) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  classical
  obtain ⟨_P, _Q, T, _pStart, _pEnd, _qStart, start, _steps, _budget, noB, no44, gain⟩ :=
    p133_preprocessed_dual_exists_good_gain path acyclic regular noTwo top bottom U red.canonical D reductionOne
  have positive := upsilon_pos d
  have sourceGain := mul_le_mul_of_nonneg_left many (show 0 ≤ upsilon d ^ 3 / 512 by positivity)
  have lowerCost := mul_le_mul_of_nonneg_left few (show 0 ≤ (d : ℝ) + 1 by positivity)
  have upperCost := mul_le_mul_of_nonneg_left red.fullComponents (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have threshold := mul_le_mul_of_nonneg_right constants rhoNonnegative
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 := by
    unfold proposition1217Equation1226 proposition1217Gain
    nlinarith
  refine ⟨T, start, noB, no44, equation, T, start, no44, ?_, equation⟩
  intro sa member shape
  exact False.elim ((List.countP_eq_zero.mp noB) sa member (decide_eq_true shape))

end Boltzmann.Molecule.RawIncidence
