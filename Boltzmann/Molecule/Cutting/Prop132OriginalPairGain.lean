module

public import Boltzmann.Molecule.Cutting.Prop132OriginalGoodGain
public import Boltzmann.Molecule.Cutting.Prop132OriginalDualGoodGain

/-!
# Original same-execution 2CONNUP and 2CONNDN pair gains

Retain the raw 33A counter of the already constructed original algorithms.
No splitting data or goodness predicate is used here, so an actual native
execution can later be decoded and only then evaluated using the original
physical D. Both gain bounds refer to the same constructed complete tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The original 2CONNUP source gain is a raw 33A gain before any D is chosen. -/
theorem p132_original_exists_pair_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (connected : ∀ c : M.BondComponent U.lower,
      M.r106IsFullIn U.state (M.componentOfClass U.lower c) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    (d : ℕ) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 * ((M.proposition132Connections U).card : ℝ) -
        ((d : ℝ) + 1) * M.proposition1217FullComponentNumber U ≤
          upsilon d / 2 * (T.toproposition1217Run.thirtyThreeACount : ℝ) - (d : ℝ) * T.fourCount := by
  classical
  obtain ⟨_actions, _cuts, _C, _Q, _P, _H, _L, _W, _V, _Z, _fin, _t, _p, T,
      _crowded, _cStart, _cEnd, _cSteps, _cleanup, _qStart, _qEnd, _qFour, _qTwo,
      _pStart, _pEnd, _pSteps, _hStart, _hEnd, _upperTrace, _zSubset, _zUpper, _zLower,
      _empty, _down, _downEmpty, _lStart, _lEnd, _lFour, start, _steps, _prefix,
      _fourBudget, _retained, noB, no44, gain, _terminal⟩ :=
    p132_original_exists_complete_gain path acyclic regular noTwo top bottom U canonical connected d
  have unionBound : ((M.proposition132Connections U).card : ℝ) ≤
      ((M.proposition132LowerOneConnections U).card : ℝ) + (M.proposition132LowerTwoConnections U).card := by
    exact_mod_cast Finset.card_union_le (M.proposition132LowerOneConnections U) (M.proposition132LowerTwoConnections U)
  have positive := upsilon_pos d
  have weightedUnion := mul_le_mul_of_nonneg_left unionBound (show 0 ≤ upsilon d ^ 3 / 512 by positivity)
  exact ⟨T, start, noB, no44, by linarith⟩


/-- The original 2CONNDN upper-M2 gain is a raw 33A gain on its decoded tally. -/
theorem p132_original_dual_exists_pair_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (connected : ∀ c : M.BondComponent U.upper,
      M.r106IsFullIn U.state (M.componentOfClass U.upper c) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.upper c) U.lower).Nonempty)
    (d : ℕ) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 * ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) -
        ((d : ℝ) + 1) * M.bondComponentNumber U.lower ≤
          upsilon d / 2 * (T.toproposition1217Run.thirtyThreeACount : ℝ) - (d : ℝ) * T.fourCount := by
  classical
  obtain ⟨_actions, _cuts, _C, _Q, _P, _H, _L, _W, _V, _Z, _fin, _t, _p, _R, T,
      _crowded, _cStart, _cEnd, _cSteps, _cleanup, _qStart, _qEnd, _qFour, _qTwo,
      _pStart, _pEnd, _pSteps, _hStart, _hEnd, _upperTrace, _empty, _down, _downEmpty,
      _lStart, _lEnd, _lFour, _rStart, _rSteps, _decoded, start, _steps, noB, no44, gain⟩ :=
    p132_original_dual_exists_complete_gain path acyclic regular noTwo top bottom U canonical connected d
  have fullReal : (Nat.card {c : M.BondComponent U.lower //
      M.r106IsFullIn U.state (M.componentOfClass U.lower c)} : ℝ) ≤ M.bondComponentNumber U.lower :=
    Nat.cast_le.mpr (p132_lower_full_count_le_components U)
  have positive := upsilon_pos d
  have weightedCost := mul_le_mul_of_nonneg_left fullReal (show 0 ≤ (d : ℝ) + 1 by positivity)
  have discarded : 0 ≤ upsilon d ^ 3 / 512 * ((M.proposition132UpperOneConnections U).card : ℝ) := by positivity
  exact ⟨T, start, noB, no44, by linarith⟩


end Boltzmann.Molecule.RawIncidence
