module

public import Boltzmann.Molecule.Cutting.Prop133ManyConnectionComponents
public import Boltzmann.Molecule.Cutting.Prop133ConnectionPowerConstants

/-!
# Original-power source completion of the connection-containing half of 13.3

The original Reduction 2 source, its actual component half split and the
original hundredth powers produce a complete tally for the same physical
D and the original rho3. No final scalar gain condition remains an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The connection-containing half of Proposition 13.3 Part 1 implies
original (12.26), with the original power hierarchy and the same D. -/
theorem p133_many_connection_components_original_powers
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cThree cFour cFive : ℝ}
    (fourPower : cFour = cThree ^ 100) (fivePower : cFive = cFour ^ 100)
    (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    {d : ℕ} (D : M.SplittingData d)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom,
      A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D)
    (rhoNonnegative : 0 ≤ rho3)
    (many : cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ))
    (half : M.bondComponentNumber U.lower ≤ 2 * (M.proposition133ConnectionComponents U).card)
    (large : max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cThree) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  subst cFour
  subst cFive
  exact p133_many_connection_components_equation1226 path acyclic regular noTwo top bottom U red D
    reductionOne rhoNonnegative many half (p133_connection_half_constants_original_powers d large)

end Boltzmann.Molecule.RawIncidence
