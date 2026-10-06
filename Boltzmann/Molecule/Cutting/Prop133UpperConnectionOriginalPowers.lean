module

public import Boltzmann.Molecule.Cutting.Prop133ManyUpperConnections
public import Boltzmann.Molecule.Cutting.Prop133UpperConnectionPowerConstants

/-!
# Original-power source completion of Proposition 13.3 Part 2

The original Reduction 2 data and its few-lower/many-upper-M2 source case
give the original (12.26), with the printed hundredth-power hierarchy,
the same physical D and rho3, and actual detached UP plus 2CONNDN.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Original Proposition 13.3 Part 2 closes with its printed power
constants and source hypotheses; no final scalar gain is assumed. -/
theorem p133_many_upper_connections_original_powers
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    {d : ℕ} (D : M.SplittingData d)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom,
      A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D)
    (rhoNonnegative : 0 ≤ rho3)
    (few : (M.bondComponentNumber U.lower : ℝ) ≤ cThree⁻¹ * rho3)
    (many : cTwo⁻¹ * rho3 ≤ ((M.proposition1218SourceUpperTwoConnections U).card : ℝ))
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  subst cThree
  subst cFour
  subst cFive
  exact p133_many_upper_connections_equation1226 path acyclic regular noTwo top bottom U red D
    reductionOne rhoNonnegative few many (p133_upper_connection_constants_original_powers d large)

end Boltzmann.Molecule.RawIncidence
