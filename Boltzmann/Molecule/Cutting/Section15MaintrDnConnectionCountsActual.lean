module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnConnectionCountsComponents
public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCountsActual
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCountsActual

/-!
# Original MAINTRDN pair lower bound on actual complete outputs

Source: arXiv:2408.07818v3, dual of (15.8)--(15.9), pages 184--185.
The original lower bonds are charged along the very same chosen reverse
control run. Positionwise ORIGINAL output/refinement correspondence then
identifies each pair event with one actual thirty-three output. The
printed `1/10` and `10^5` constants are unchanged. No actual reversed
molecule, all-good premise, or final count bound is supplied as input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem cast_outputs {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- The actual original replay contains exactly one thirty-three output
per pair/greedy event of its same control run, including triple refinement. -/
theorem section15MaintrDnCoreRun_actual_thirtyThree_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation) A S steps T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
      (M.section15MaintrDnCoreActualReplay allC run data wf stateMap).outputs =
        (steps.filter fun e => e.2.isPairOrGreedy).length := by
  have paired := section15MaintrDnCoreRun_actual_action_shapes path allC run data wf stateMap
  have count := section15ActualOutputCount_eq_of_forall₂
    (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
    (fun entry : UpState M.toyReverse × Finset M.Atom => M.PieceIsThirtyThree entry.1.remaining entry.2)
    (paired.imp (fun _ _ shape => shape.2.2))
  have source := run.thirtyThree_count (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic)
    allC (M.toyReverse_noTwoOvSegments noTwo) (M.toyReverse_twoTopPorts bottom)
    (M.toyReverse_twoBottomPorts top) (M.toyReverse_bondOrientation orientation) w.toyReverse seedGone noTop
  unfold section15MaintrDnCoreActualReplay
  rw [cast_outputs, count]
  simpa only [toyUpCount, M.toyReverse_pieceIsThirtyThree allC] using source

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom)

private theorem result_outputs {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- The actual original core already supplies the source lower-connection
gain. All port, forest, seed, and exhaustion facts are derived from its prefix. -/
theorem section15MaintrDnCore_original_connection_lower_bound (nonempty : A.Nonempty) :
    (((data.incidence.section15LowerConnections orientation A).card : ℚ) -
      10 ^ 5 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℚ) +
        (data.incidence.section15XMinusZero orientation A).card)) / 10 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
        (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs : ℚ) := by
  let M := data.incidence
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
  let steps := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).1
  let fin := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).2
  have run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A state.remaining steps fin := by
    change M.toyReverse.Section15MaintrCoreRun A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) _ _ _
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse.section15MaintrCoreExecution_spec A (M.section15XMinus orientation A) state.remaining).1
  have finished : fin = state.remaining \ (A ∪ M.section15XMinus orientation A) :=
    data.section15MaintrDnComponentStage_core_remaining wf allC orientation A noTwo extraMarks full w connected lower
  have baseFinished : fin ∩ A = ∅ := by
    rw [finished]
    ext n
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
    tauto
  have lowerFinished : fin ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A = ∅ := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A, finished]
    ext n
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
    tauto
  have seed : Disjoint state.remaining
      (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15Reverse_XPlusZero orientation A]
    exact data.section15MaintrDnCore_initial_seedGone wf allC orientation noTwo extraMarks
  have noTop : M.toyReverse.NoCTopFixedEndIn state.remaining
      (state.remaining ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse_noCTopFixedEndIn allC _ _).mpr
      (data.section15MaintrDnCore_initial_lower_noBottom wf allC orientation noTwo extraMarks w full)
  have initial : M.toyReverse.Section15MaintrCorePreprocessed A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) state.remaining := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact data.section15MaintrDnComponentStage_preprocessed wf allC orientation A noTwo extraMarks full w
  have bound := run.connections_le_five_pair_events (M.toyReverse_linePath wf.linePathWellFormed)
    (M.toyReverse_parentAcyclic wf.parentAcyclic) allC (M.toyReverse_noTwoOvSegments noTwo)
    (M.toyReverse_bondOrientation orientation) (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    initial (M.toyReverse.section15Maintr_preprocessed_atMostOneCross
      (M.toyReverse_bondOrientation orientation) A state.remaining seed)
    (M.toyReverse.section15MaintrCore_noReverse (M.toyReverse_bondOrientation orientation)
      (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
      (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) w.toyReverse)
    baseFinished lowerFinished
  have pairCount := section15MaintrDnCoreRun_actual_thirtyThree_count wf.linePathWellFormed
    wf.parentAcyclic allC noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    run seed noTop state.data state.wellFormed state.stateMap
  unfold section15MaintrDnCoreActualReplay at pairCount
  rw [result_outputs] at pairCount
  have actualCount : section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
      (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs =
      (steps.filter fun e => e.2.isPairOrGreedy).length := by
    unfold section15MaintrDnCoreActual
    rw [result_outputs]
    unfold section15MaintrDnCoreActualReplay
    rw [result_outputs]
    exact pairCount
  have liveCard : (M.section15MaintrLiveLowerConnections orientation A state.remaining).card =
      (M.toyReverse.toyLiveCrossBonds (M.toyReverse_bondOrientation orientation)
        (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) A state.remaining).card := by
    rw [M.section15MaintrDn_reverse_live_bonds orientation A state.remaining]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have componentsEq : M.toyReverse.bondComponentNumber (state.remaining ∩ A) =
      M.bondComponentNumber (state.remaining ∩ A) :=
    Fintype.card_congr (M.toyReverse_bondComponentEquiv (state.remaining ∩ A))
  rw [← actualCount, ← liveCard, componentsEq] at bound
  have loss := data.section15MaintrDnConnectionCounts_remaining_ten_thousand
    wf allC orientation A noTwo extraMarks full w
  have components := data.section15MaintrDnConnectionCounts_components_thousand
    wf allC orientation A noTwo extraMarks full w nonempty connected lower
  have rank := M.recollisionNumber_nonneg orientation A
  have integral : ((M.section15LowerConnections orientation A).card : ℤ) -
      100000 * (M.recollisionNumber orientation A + (extraMarks.card : ℤ) + (M.section15XMinusZero orientation A).card) ≤
      10 * (section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
        (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs : ℤ) := by
    norm_num at loss
    dsimp only [M, state] at bound rank ⊢
    omega
  have rational : ((M.section15LowerConnections orientation A).card : ℚ) -
      100000 * (M.recollisionNumber orientation A + (extraMarks.card : ℚ) + (M.section15XMinusZero orientation A).card) ≤
      10 * (section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
        (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs : ℚ) := by
    exact_mod_cast integral
  norm_num
  dsimp only [M] at rational
  linarith

/-- The source pair lower bound on the unchanged full original output list. -/
theorem section15MaintrDnOptionTwo_original_connection_lower_bound (nonempty : A.Nonempty) :
    let outputs := (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower extraMarks).outputs
    (((data.incidence.section15LowerConnections orientation A).card : ℚ) -
      10 ^ 5 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℚ) +
        (data.incidence.section15XMinusZero orientation A).card)) / 10 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs : ℚ) +
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) outputs : ℚ) := by
  have core := data.section15MaintrDnCore_original_connection_lower_bound
    wf allC orientation w full noTwo connected lower extraMarks nonempty
  dsimp only
  rw [← Nat.cast_add, ← section15ActualOutputCount_thirtyThree_split,
    data.section15MaintrDnOptionTwo_outputs wf allC orientation w full noTwo connected lower extraMarks]
  simp only [section15ActualOutputCount_append, Nat.cast_add]
  exact core.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

/-- All actual inner and final residuals remain retained in the same bound. -/
theorem section15MaintrDnOptionTwo_retained_original_connection_lower_bound (nonempty : A.Nonempty) :
    let result := data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower extraMarks
    let retained := result.outputs ++ result.sweepRemainders ++ [result.remainder]
    (((data.incidence.section15LowerConnections orientation A).card : ℚ) -
      10 ^ 5 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℚ) +
        (data.incidence.section15XMinusZero orientation A).card)) / 10 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) retained : ℚ) +
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) retained : ℚ) := by
  dsimp only
  have transport := (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo
    connected lower extraMarks).retained_shape_counts
  rw [transport.2.1, transport.2.2.1]
  exact data.section15MaintrDnOptionTwo_original_connection_lower_bound
    wf allC orientation w full noTwo connected lower extraMarks nonempty

end
end Boltzmann.Molecule.MoleculeData
