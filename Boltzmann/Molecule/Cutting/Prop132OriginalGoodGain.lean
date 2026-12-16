module

public import Boltzmann.Molecule.Cutting.Prop132OriginalGain

/-!
# Original 2CONNUP gain with the same physical splitting data

Reduction 1 supplies the original convention that every retained 33A
piece is good for the given D. No replacement splitting data is created.
The source-produced complete tally then pays the cardinality of the
original union of one- and two-connections.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The original source-generated 2CONNUP has the explicit good gain for
the same physical D, under the original Reduction 1 convention. -/
theorem p132_original_exists_good_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (connected : ∀ c : M.BondComponent U.lower,
      M.r106IsFullIn U.state (M.componentOfClass U.lower c) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {d : ℕ} (D : M.SplittingData d)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom,
      A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 * ((M.proposition132Connections U).card : ℝ) -
        ((d : ℝ) + 1) * M.proposition1217FullComponentNumber U ≤
          upsilon d / 2 * (T.goodCount D : ℝ) - (d : ℝ) * T.fourCount := by
  classical
  obtain ⟨_actions, _cuts, _C, _Q, _P, _H, _L, _W, _V, _Z, _fin, _t, _p, T,
      _crowded, _cStart, _cEnd, _cSteps, _cleanup, _qStart, _qEnd, _qFour, _qTwo,
      _pStart, _pEnd, _pSteps, _hStart, _hEnd, _upperTrace, _zSubset, _zUpper, _zLower,
      _empty, _down, _downEmpty, _lStart, _lEnd, _lFour, start, _steps, _prefix,
      _fourBudget, _retained, noB, no44, gain, _terminal⟩ :=
    p132_original_exists_complete_gain path acyclic regular noTwo top bottom U canonical connected d
  have pairGood : T.toproposition1217Run.thirtyThreeACount ≤ T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    have current : sa.1 ⊆ U.state := start ▸
      proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
    exact decide_eq_true (reductionOne sa.1 current sa.2 (T.piece_subset sa member)
      (of_decide_eq_true shape))
  have pairReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤ (T.goodCount D : ℝ) :=
    Nat.cast_le.mpr pairGood
  have unionBound : ((M.proposition132Connections U).card : ℝ) ≤
      ((M.proposition132LowerOneConnections U).card : ℝ) + (M.proposition132LowerTwoConnections U).card := by
    exact_mod_cast Finset.card_union_le (M.proposition132LowerOneConnections U) (M.proposition132LowerTwoConnections U)
  have positive := upsilon_pos d
  have weightedUnion := mul_le_mul_of_nonneg_left unionBound (show 0 ≤ upsilon d ^ 3 / 512 by positivity)
  have weightedGood := mul_le_mul_of_nonneg_left pairReal (show 0 ≤ upsilon d / 2 by positivity)
  exact ⟨T, start, noB, no44, by linarith⟩

end Boltzmann.Molecule.RawIncidence
