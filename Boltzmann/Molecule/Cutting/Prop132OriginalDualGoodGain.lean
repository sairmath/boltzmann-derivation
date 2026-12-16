module

public import Boltzmann.Molecule.Cutting.Prop132OriginalDualGain

/-!
# Original physical-D good gain for the actual general C/O 2CONNDN

Decode the same complete reversed execution on the original incidence,
then apply Reduction 1 directly to the supplied original D. Its original
upper M2 gain and lower component cost follow from the proved dual gain,
without replacing splitting data or restricting to C-atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The original full lower-component count is at most the original
lower component count, via the literal subtype inclusion. -/
theorem p132_lower_full_count_le_components (U : M.proposition1217UD) :
    Nat.card {c : M.BondComponent U.lower // M.r106IsFullIn U.state (M.componentOfClass U.lower c)} ≤
      M.bondComponentNumber U.lower := by
  classical
  rw [Nat.card_eq_fintype_card, ← M.def128_card_bondComponent]
  exact Fintype.card_le_of_injective
    (fun c : {c : M.BondComponent U.lower // M.r106IsFullIn U.state (M.componentOfClass U.lower c)} => c.1)
    Subtype.val_injective

/-- The same original physical D sees the decoded original 2CONNDN gain
from source upper two-connections, with the actual original lower
component count as cost and no 33B/44 output. -/
theorem p132_original_dual_exists_good_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (connected : ∀ c : M.BondComponent U.upper,
      M.r106IsFullIn U.state (M.componentOfClass U.upper c) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.upper c) U.lower).Nonempty)
    {d : ℕ} (D : M.SplittingData d)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom,
      A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 * ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) -
        ((d : ℝ) + 1) * M.bondComponentNumber U.lower ≤
          upsilon d / 2 * (T.goodCount D : ℝ) - (d : ℝ) * T.fourCount := by
  classical
  obtain ⟨_actions, _cuts, _C, _Q, _P, _H, _L, _W, _V, _Z, _fin, _t, _p, _R, T,
      _crowded, _cStart, _cEnd, _cSteps, _cleanup, _qStart, _qEnd, _qFour, _qTwo,
      _pStart, _pEnd, _pSteps, _hStart, _hEnd, _upperTrace, _empty, _down, _downEmpty,
      _lStart, _lEnd, _lFour, _rStart, _rSteps, _decoded, start, _steps, noB, no44, gain⟩ :=
    p132_original_dual_exists_complete_gain path acyclic regular noTwo top bottom U canonical connected d
  have pairGood : T.toproposition1217Run.thirtyThreeACount ≤ T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    have current : sa.1 ⊆ U.state := start ▸
      proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
    exact decide_eq_true (reductionOne sa.1 current sa.2 (T.piece_subset sa member)
      (of_decide_eq_true shape))
  have pairReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤ (T.goodCount D : ℝ) :=
    Nat.cast_le.mpr pairGood
  have fullReal : (Nat.card {c : M.BondComponent U.lower //
      M.r106IsFullIn U.state (M.componentOfClass U.lower c)} : ℝ) ≤ M.bondComponentNumber U.lower :=
    Nat.cast_le.mpr (p132_lower_full_count_le_components U)
  have positive := upsilon_pos d
  have weightedGood := mul_le_mul_of_nonneg_left pairReal (show 0 ≤ upsilon d / 2 by positivity)
  have weightedCost := mul_le_mul_of_nonneg_left fullReal (show 0 ≤ (d : ℝ) + 1 by positivity)
  have discarded : 0 ≤ upsilon d ^ 3 / 512 * ((M.proposition132UpperOneConnections U).card : ℝ) := by positivity
  exact ⟨T, start, noB, no44, by linarith⟩

end Boltzmann.Molecule.RawIncidence
