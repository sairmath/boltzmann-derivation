module

public import Boltzmann.Molecule.Cutting.Prop133NativeManyLower
public import Boltzmann.Molecule.Cutting.Prop133UpperConnectionOriginalPowers
public import Boltzmann.Molecule.Cutting.Prop133UnifiedPowerThreshold

/-!
# Original Proposition 13.3 on an actual native molecule

For the original large-lower-component or large-upper-M2 source case,
construct one complete tally proving (12.26) for the original D. Part 1
constructs the connection half split; Part 2 constructs its actual detached
upper UP preprocessing and 2CONNDN. Both use the same original hundredth
powers and a single already established dimension-dependent cTwo size.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Original Proposition 13.3, with both source alternatives and every
algorithmic branch constructed on the whole actual native molecule. -/
theorem p133_native_original
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ S →
        data.incidence.PieceIsThirtyThreeA S A → data.incidence.IsGoodPiece S A D)
    (rhoNonnegative : 0 ≤ rho3)
    (sourceCase : cThree⁻¹ * rho3 ≤ (data.incidence.bondComponentNumber U.lower : ℝ) ∨
      cTwo⁻¹ * rho3 ≤ ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ))
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    ∃ T : data.incidence.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho3 := by
  have threeLarge : max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cThree := by
    rw [threePower]
    exact p133_original_cTwo_threshold_implies_cThree d large
  by_cases many : cThree⁻¹ * rho3 ≤ (data.incidence.bondComponentNumber U.lower : ℝ)
  · exact p133_native_many_lower_original_powers data wf regular noTwo U whole
      fourPower fivePower red D reductionOne rhoNonnegative many threeLarge
  · have few : (data.incidence.bondComponentNumber U.lower : ℝ) ≤ cThree⁻¹ * rho3 :=
      (le_total _ _).resolve_left many
    have upper := sourceCase.resolve_left many
    exact p133_many_upper_connections_original_powers wf.linePathWellFormed wf.parentAcyclic
      regular noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts U
      threePower fourPower fivePower red D reductionOne rhoNonnegative few upper large

end Boltzmann.Molecule.RawIncidence
