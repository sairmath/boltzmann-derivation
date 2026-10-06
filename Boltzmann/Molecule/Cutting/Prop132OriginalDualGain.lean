module

public import Boltzmann.Molecule.Cutting.Prop132ReverseTally
public import Boltzmann.Molecule.Cutting.Prop132ReverseOneConnections

/-!
# Original general C/O 2CONNDN gain on one decoded complete execution

Apply the actual original 2CONNUP construction to the literal direction
reversal and exchanged original layers. The general C/O source and piece
correspondences decode the same chronological tally and its exact counts.
Original upper M1/M2 and lower full components supply the dual (13.1).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The complete original dual 2CONNDN, with every algorithm phase and
its same decoded original tally, proves the original Proposition 13.2
gain in general C/O geometry. -/
theorem p132_original_dual_exists_complete_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (connected : ∀ c : M.BondComponent U.upper,
      M.r106IsFullIn U.state (M.componentOfClass U.upper c) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.upper c) U.lower).Nonempty)
    (d : ℕ) :
    ∃ (actions : List (M.Edge × M.Atom)) (cuts : List M.Atom)
        (C Q P H L : M.toyReverse.proposition1217Run)
        (W V Z : M.toyReverse.proposition1217UD) (fin : DownState M.toyReverse)
        (t p : ℕ) (R : M.toyReverse.proposition1217Tally) (T : M.proposition1217Tally),
      M.toyReverse.proposition132CrowdedTrace
        (M.toyReverse.proposition132LowerTwoConnections (proposition132ReverseUD U))
        (32 * ((upsilon d)⁻¹) ^ 2) U.state actions W.state ∧
      C.start = U.state ∧ C.remaining = W.state ∧
      C.steps = M.toyReverse.proposition132CrowdedCutSteps U.state actions ∧
      M.toyReverse.Section15MaintrDegreeTwoRun W.state W.state cuts V.state ∧
      Q.start = W.state ∧ Q.remaining = V.state ∧ Q.fourCount = 0 ∧
      (∀ sa ∈ Q.steps, M.toyReverse.PieceIsTwo sa.1 sa.2) ∧
      P.start = U.state ∧ P.remaining = V.state ∧ P.steps = C.steps ++ Q.steps ∧
      H.start = V.state ∧ H.remaining = Z.state ∧
      M.toyReverse.proposition132UpperLoopTrace (proposition132ReverseUD U) V H.steps Z ∧ Z.upper = ∅ ∧
      M.toyReverse.DownCountedRun (⟨Z.state, ∅, ∅⟩ : DownState M.toyReverse) fin t 0 p ∧ fin.remaining = ∅ ∧
      L.start = Z.state ∧ L.remaining = ∅ ∧ L.fourCount = 0 ∧
      R.start = U.state ∧ R.steps = P.steps ++ (H.steps ++ L.steps) ∧
      T = proposition132ReverseTally path acyclic R ∧ T.start = U.state ∧ T.steps = R.steps ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 *
          (((M.proposition132UpperOneConnections U).card : ℝ) + (M.proposition1218SourceUpperTwoConnections U).card) -
        ((d : ℝ) + 1) * Nat.card {c : M.BondComponent U.lower //
          M.r106IsFullIn U.state (M.componentOfClass U.lower c)} ≤
            upsilon d / 2 * (T.toproposition1217Run.thirtyThreeACount : ℝ) - (d : ℝ) * T.fourCount := by
  classical
  let reversePath := M.toyReverse_linePath path
  let orientation := reversePath.bondOrientation
  have reverseCanonical := p132_reverse_canonical path acyclic orientation canonical
  have reverseConnected := p132_reverse_full_lower_connected path acyclic orientation connected
  obtain ⟨actions, cuts, C, Q, P, H, L, W, V, Z, fin, t, p, R,
      crowded, cStart, cEnd, cSteps, cleanup, qStart, qEnd, qFour, qTwo,
      pStart, pEnd, pSteps, hStart, hEnd, upperTrace, _zSubset, _zUpper, _zLower,
      empty, down, downEmpty, lStart, lEnd, lFour, rStart, rSteps, _prefix,
      _fourBudget, _retained, noB, no44, gain, _terminal⟩ :=
    p132_original_exists_complete_gain reversePath (M.toyReverse_parentAcyclic acyclic)
      (p132_reverse_regular regular) (M.toyReverse_noTwoOvSegments noTwo)
      (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
      (proposition132ReverseUD U) reverseCanonical reverseConnected d
  let T := proposition132ReverseTally path acyclic R
  obtain ⟨start, steps, four, pair, bad, large⟩ := p132_reverse_tally_counts path acyclic R
  rw [p132_reverse_lowerOne_eq_upper path acyclic, p132_reverse_lowerTwo_eq_sourceUpper,
    p132_reverse_upper_full_count path acyclic, ← four, ← pair] at gain
  exact ⟨actions, cuts, C, Q, P, H, L, W, V, Z, fin, t, p, R, T,
    crowded, cStart, cEnd, cSteps, cleanup, qStart, qEnd, qFour, qTwo,
    pStart, pEnd, pSteps, hStart, hEnd, upperTrace, empty, down, downEmpty,
    lStart, lEnd, lFour, rStart, rSteps, rfl, start.trans rStart, steps,
    bad.trans noB, large.trans no44, gain⟩

end Boltzmann.Molecule.RawIncidence
