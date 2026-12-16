module

public import Boltzmann.Molecule.Cutting.Prop132OriginalCharge
public import Boltzmann.Molecule.Cutting.Prop132GainArithmetic

/-!
# The original Proposition 13.2 gain on one complete actual 2CONNUP

Construct the actual crowded preprocessing, cleanup, original fixed-label
upper loop and final DOWN once. Their proved (13.2), (13.3), full-component
costs and chronological concatenation give the printed (13.1) coefficient
upsilon^3/512 on this same complete tally, with no numerical gain premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Produce the whole original 2CONNUP, including its actual crowded trace,
cleanup, fixed-original-label upper trace and zero-Four final DOWN.
All counts and retained gain concern this same chronological tally. -/
theorem p132_original_exists_complete_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (connected : ∀ c : M.BondComponent U.lower,
      M.r106IsFullIn U.state (M.componentOfClass U.lower c) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    (d : ℕ) :
    ∃ (actions : List (M.Edge × M.Atom)) (cuts : List M.Atom)
        (C Q P H L : M.proposition1217Run) (W V Z : M.proposition1217UD)
        (fin : DownState M) (t p : ℕ) (T : M.proposition1217Tally),
      M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections U)
        (32 * ((upsilon d)⁻¹) ^ 2) U.state actions W.state ∧
      C.start = U.state ∧ C.remaining = W.state ∧ C.steps = M.proposition132CrowdedCutSteps U.state actions ∧
      M.Section15MaintrDegreeTwoRun W.state W.state cuts V.state ∧
      Q.start = W.state ∧ Q.remaining = V.state ∧ Q.fourCount = 0 ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2) ∧
      P.start = U.state ∧ P.remaining = V.state ∧ P.steps = C.steps ++ Q.steps ∧
      H.start = V.state ∧ H.remaining = Z.state ∧ M.proposition132UpperLoopTrace U V H.steps Z ∧
      Z.state ⊆ U.state ∧ Z.upper = U.upper ∩ Z.state ∧ Z.lower = U.lower ∩ Z.state ∧ Z.upper = ∅ ∧
      M.DownCountedRun (⟨Z.state, ∅, ∅⟩ : DownState M) fin t 0 p ∧ fin.remaining = ∅ ∧
      L.start = Z.state ∧ L.remaining = ∅ ∧ L.fourCount = 0 ∧
      T.start = U.state ∧ T.steps = P.steps ++ (H.steps ++ L.steps) ∧
      T.steps.take P.steps.length = P.steps ∧
      T.fourCount ≤ (actions.map (fun action => M.maximalOvSegmentOf action.1)).toFinset.card +
        M.proposition1217FullComponentNumber U ∧
      H.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 *
          (((M.proposition132LowerOneConnections U).card : ℝ) + (M.proposition132LowerTwoConnections U).card) -
        ((d : ℝ) + 1) * M.proposition1217FullComponentNumber U ≤
          upsilon d / 2 * (T.toproposition1217Run.thirtyThreeACount : ℝ) - (d : ℝ) * T.fourCount ∧
      ∀ e : M.Edge, M.SegmentIntact V.state e →
        (((M.proposition132LowerTwoConnections U) ∩ M.segmentAtoms e).card : ℝ) < 32 * ((upsilon d)⁻¹) ^ 2 := by
  classical
  obtain ⟨actions, cuts, C, Q, P, W, V, crowded, cStart, cEnd, cSteps,
      cleanup, qStart, qEnd, qFour, qTwo, pStart, pEnd, pSteps, _pFour,
      pBudget, _length, pSingletons, vSubset, vUpper, vLower, vCanonical, vFull, terminal⟩ :=
    p132_preprocessing_exists path acyclic regular top bottom noTwo U canonical d
  obtain ⟨H, L, Z, fin, t, p, S, hStart, hEnd, upperTrace, zSubset, zUpper, zLower,
      empty, _zCanonical, down, downEmpty, lStart, lEnd, lFour, sStart, sSteps, _prefix,
      sFour, sBudget, gain, noB, no44⟩ :=
    p132_postprocessing_exists path acyclic regular noTwo top bottom U V vCanonical vLower connected
  have middle : S.start = P.remaining := sStart.trans pEnd.symm
  let T := P.appendTally S middle
  have actualLabels := p132_crowded_selected_broken_labels path noTwo top canonical.1.2.2.2.2
    (p132_original_threshold_ge_two d) crowded
  have upperIdentity : Z.upper = U.upper ∩ Z.state := by
    rw [zUpper, vUpper, Finset.inter_assoc, Finset.inter_eq_right.mpr zSubset]
  have lowerIdentity : Z.lower = U.lower ∩ Z.state := by
    rw [zLower, vLower, Finset.inter_assoc, Finset.inter_eq_right.mpr zSubset]
  let L1 := M.proposition1218StageThreeUpperCrossingSegments U (actions.map Prod.snd).toFinset
  have selectedBound : actions.length ≤ L1.card := by
    have bound := Finset.card_le_card actualLabels.2.1
    rw [actualLabels.1] at bound
    exact bound
  have upperFour : H.fourCount ≤ M.proposition1217FullComponentNumber U := by
    rw [← sFour]
    exact sBudget.trans vFull
  have totalFour : T.fourCount ≤ actions.length + M.proposition1217FullComponentNumber U := by
    change (P.appendTally S middle).fourCount ≤ _
    rw [proposition1217_appendTally_fourCount]
    omega
  have retained : H.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount := by
    apply gain.trans
    change List.countP _ S.steps ≤ List.countP _ (P.steps ++ S.steps)
    rw [List.countP_append]
    exact Nat.le_add_left _ _
  have charge := p132_original_upper_equation133 path acyclic regular noTwo top bottom
    canonical (p132_original_threshold_ge_two d) crowded cleanup H hStart hEnd upperTrace
    vCanonical vSubset vUpper vLower upperIdentity empty terminal
  obtain ⟨_, _, _, _, _lowerZero, lowerOne, coverage⟩ :=
    p132_crowded_trace_equation132 path noTwo top hbond canonical.1.2.1 canonical.1.2.2.2.2
      (p132_original_threshold_ge_two d) crowded
  have retainedReal : (H.thirtyThreeACount : ℝ) ≤ T.toproposition1217Run.thirtyThreeACount := by
    exact_mod_cast retained
  have exceptions : (actions.length : ℝ) + H.fourCount ≤
      (M.proposition1217FullComponentNumber U : ℝ) + L1.card := by
    exact_mod_cast (show actions.length + H.fourCount ≤
      M.proposition1217FullComponentNumber U + L1.card by omega)
  have totalCost : (T.fourCount : ℝ) ≤ (M.proposition1217FullComponentNumber U : ℝ) + L1.card := by
    exact_mod_cast (show T.fourCount ≤ M.proposition1217FullComponentNumber U + L1.card by omega)
  have coverageReal : ((M.proposition132LowerTwoConnections U).card : ℝ) ≤
      (M.proposition132BoundaryTwoConnections U L1).card +
        ((M.proposition132LowerTwoConnections U \ (M.proposition132InternalTwoConnections U L1 ∪
          M.proposition132BoundaryTwoConnections U L1)).card : ℝ) + L1.card := by exact_mod_cast coverage
  have finalGain := p132_original_gain_arithmetic d
    (Nat.cast_nonneg (α := ℝ) (M.proposition1217FullComponentNumber U))
    (Nat.cast_nonneg (α := ℝ) L1.card)
    (Nat.cast_nonneg (α := ℝ) (M.proposition132LowerOneConnections U).card)
    (charge.trans retainedReal) exceptions totalCost lowerOne coverageReal
  have excluded := p1218_singleton_run_noExceptional P pSingletons
  have pNoB : P.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).1
  have pNo44 : P.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).2
  refine ⟨actions, cuts, C, Q, P, H, L, W, V, Z, fin, t, p, T,
    crowded, cStart, cEnd, cSteps, cleanup, qStart, qEnd, qFour, qTwo, pStart, pEnd, pSteps,
    hStart, hEnd, upperTrace, zSubset.trans vSubset, upperIdentity, lowerIdentity, empty,
    down, downEmpty, lStart, lEnd, lFour, pStart, ?_, ?_, ?_, retained, ?_, ?_, finalGain, terminal⟩
  · change P.steps ++ S.steps = P.steps ++ (H.steps ++ L.steps)
    rw [sSteps]
  · change (P.steps ++ S.steps).take P.steps.length = P.steps
    simp
  · change (P.appendTally S middle).fourCount ≤ _
    rw [proposition1217_appendTally_fourCount, actualLabels.1]
    omega
  · change List.countP _ (P.steps ++ S.steps) = 0
    rw [List.countP_append, pNoB, Nat.zero_add]
    exact noB
  · change List.countP _ (P.steps ++ S.steps) = 0
    rw [List.countP_append, pNo44, Nat.zero_add]
    exact no44

end Boltzmann.Molecule.RawIncidence
