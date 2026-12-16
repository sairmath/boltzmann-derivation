module

public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCountsCharge
public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCountsComponents
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsActual

/-!
# Original MAINTRUP connection lower bound on actual complete outputs

Locked source: arXiv:2408.07818v3, Proposition 15.10, equations (15.8)--(15.9),
pages 184--185. Pair/greedy events correspond positionwise to literal
actual thirty-three outputs, including the ordered triple refinement.
The proved original-bond loss, component bound and local potential/charge
argument imply the printed `1/10` and `10^5` lower bound. No global
enumeration, substitute output carrier, or final-count premise is used.
Supplied marks remain distinct from the separate physical Y1 construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Exactly one thirty-three refinement per upper pair or greedy macro;
the triple's first singleton is not counted as a second pair. -/
theorem Section15MaintrCoreStep.thirtyThree_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {op : ToyMainAction M}
    (step : M.Section15MaintrUpCoreStep orientation A S op T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A)) :
    M.toyUpCount M.PieceIsThirtyThree (op.entries ⟨S, ∅, ∅⟩) =
      if op.isPairOrGreedy then 1 else 0 := by
  have pairDegree {n p : M.Atom} (equal : op = .upperPair n p) : M.degreeIn S n = 3 :=
    (equal ▸ step).upperPair_degree path acyclic allC top bottom orientation w seedGone noTop
  cases step with
  | upperSingle | finalSingle =>
      simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        toyUpCount, M.toy_singleton_not_thirtyThree, ToyMainAction.isPairOrGreedy]
  | @upperPair n p _ lowest member adjacent three =>
      have different : n ≠ p := by
        intro equal
        exact Finset.disjoint_left.mp (M.section15MaintrSelectedState_disjoint orientation A)
          (equal ▸ (Finset.mem_inter.mp member).2) (Finset.mem_inter.mp lowest.1).2
      exact (M.toy_upperPair_counts path acyclic allC (st := ⟨S, ∅, ∅⟩)
        (Finset.mem_inter.mp lowest.1).1 (Finset.mem_inter.mp member).1 different adjacent
        (pairDegree rfl) three).1
  | repair _ legal =>
      exact (legal.refinement_counts path acyclic allC noTwo (st := ⟨S, ∅, ∅⟩)).1

/-- Exact pair count on the chronological original refinement list. -/
theorem Section15MaintrCoreRun.thirtyThree_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A)) :
    M.toyUpCount M.PieceIsThirtyThree (section15MaintrCoreRefinements steps) =
      (steps.filter fun e => e.2.isPairOrGreedy).length := by
  induction run with
  | nil => simp [section15MaintrCoreRefinements, toyUpCount]
  | @cons S T V op steps step tail ih =>
      have head := step.thirtyThree_count path acyclic allC noTwo top bottom orientation w seedGone noTop
      have nextGone : Disjoint T (M.section15XPlusZero orientation A) := by
        rw [step.remaining_eq]
        exact seedGone.mono_left Finset.sdiff_subset
      have later := ih nextGone (step.noTop path acyclic allC
        (M.section15MaintrCore_noReverse orientation top bottom w) noTop)
      dsimp only [section15MaintrCoreRefinements] at later
      simp only [section15MaintrCoreRefinements, List.flatMap_cons, M.toyUpCount_append]
      rw [head, later]
      cases paired : op.isPairOrGreedy <;> simp [paired, Nat.add_comm]

private theorem replay_cast_outputs {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- Actual complete replay has exactly the original counted pair events,
proved through the positionwise actual/source shape equivalence. -/
theorem Section15MaintrCoreRun.actual_thirtyThree_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
      (M.section15MaintrCore_actual_replay allC run data wf stateMap).outputs =
        (steps.filter fun e => e.2.isPairOrGreedy).length := by
  have paired := run.actual_action_shapes path allC data wf stateMap
  have count := section15ActualOutputCount_eq_of_forall₂
    (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
    (fun entry : UpState M × Finset M.Atom => M.PieceIsThirtyThree entry.1.remaining entry.2)
    (paired.imp (fun _ _ shape => shape.2.2))
  unfold section15MaintrCore_actual_replay
  rw [replay_cast_outputs, count]
  exact run.thirtyThree_count path acyclic allC noTwo top bottom orientation w seedGone noTop

/-- The source A/B split partitions all thirty-three outputs on the
same complete-molecule list, preserving repeated output positions. -/
theorem section15ActualOutputCount_thirtyThree_split (outputs : List MoleculeData) :
    section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ) outputs =
      section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs +
      section15ActualOutputCount (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) outputs := by
  induction outputs with
  | nil => rfl
  | cons output outputs ih =>
      by_cases pair : output.incidence.PieceIsThirtyThree Finset.univ Finset.univ
      · by_cases typeA : output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ
        · simp [section15ActualOutputCount, PieceIsThirtyThreeB, pair, typeA] at ih ⊢
          omega
        · simp [section15ActualOutputCount, PieceIsThirtyThreeB, pair, typeA] at ih ⊢
          omega
      · have notA : ¬ output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := fun typeA => pair typeA.1
        simp [section15ActualOutputCount, PieceIsThirtyThreeB, pair, notA] at ih ⊢
        omega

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
  (upper : (data.incidence.section15XPlus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom)

/-- The actual core alone already has the printed connection lower bound,
with all source port/forest/seed premises derived from its real prefix. -/
theorem section15MaintrUpCore_original_connection_lower_bound (nonempty : A.Nonempty) :
    (((data.incidence.section15UpperConnections orientation A).card : ℚ) -
      10 ^ 5 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℚ) +
        (data.incidence.section15XPlusZero orientation A).card)) / 10 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
        (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs : ℚ) := by
  let M := data.incidence
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  let run := (M.section15MaintrCoreExecution_spec A (M.section15XPlus orientation A) state.remaining).1
  have finished := data.section15MaintrComponentStage_core_remaining wf allC orientation A noTwo extraMarks full w connected upper
  have baseFinished : (M.section15MaintrCoreExecution A (M.section15XPlus orientation A) state.remaining).2 ∩ A = ∅ := by
    rw [finished]
    ext n
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
    tauto
  have upperFinished : (M.section15MaintrCoreExecution A (M.section15XPlus orientation A) state.remaining).2 ∩ M.section15XPlus orientation A = ∅ := by
    rw [finished]
    ext n
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
    tauto
  have seedGone := data.section15MaintrCore_initial_seedGone wf allC orientation (A := A) noTwo extraMarks
  have bound := run.connections_le_five_pair_events wf.linePathWellFormed wf.parentAcyclic allC noTwo
    orientation wf.atomsHaveTwoTopPorts
    (data.section15MaintrComponentStage_preprocessed wf allC orientation A noTwo extraMarks full w)
    (M.section15Maintr_preprocessed_atMostOneCross orientation A state.remaining seedGone)
    (M.section15MaintrCore_noReverse orientation wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w)
    baseFinished upperFinished
  have pairCount := run.actual_thirtyThree_count wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w seedGone
    (data.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo extraMarks)
    state.data state.wellFormed state.stateMap
  have actualCount : section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
      (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs =
      ((M.section15MaintrCoreExecution A (M.section15XPlus orientation A) state.remaining).1.filter
        fun e => e.2.isPairOrGreedy).length := by
    unfold section15MaintrUpCoreActual
    rw [replay_cast_outputs]
    exact pairCount
  rw [← actualCount, ← M.section15MaintrLiveUpperConnections_card orientation A state.remaining] at bound
  have loss := data.section15MaintrConnectionCounts_remaining_ten_thousand wf allC orientation A noTwo extraMarks full w
  have components := data.section15MaintrConnectionCounts_components_thousand wf allC orientation A noTwo extraMarks
    full w nonempty connected upper
  have rank := M.recollisionNumber_nonneg orientation A
  have integral : ((M.section15UpperConnections orientation A).card : ℤ) -
      100000 * (M.recollisionNumber orientation A + (extraMarks.card : ℤ) + (M.section15XPlusZero orientation A).card) ≤
      10 * (section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
        (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs : ℤ) := by
    norm_num at loss
    dsimp only [M, state] at bound rank ⊢
    omega
  have rational : ((M.section15UpperConnections orientation A).card : ℚ) -
      100000 * (M.recollisionNumber orientation A + (extraMarks.card : ℚ) + (M.section15XPlusZero orientation A).card) ≤
      10 * (section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
        (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs : ℚ) := by
    exact_mod_cast integral
  norm_num
  dsimp only [M] at rational
  linarith

/-- The printed source pair-count lower bound on the full actual Option-2
execution. Both A and B counts refer to that exact complete output list. -/
theorem section15MaintrUpOptionTwo_original_connection_lower_bound (nonempty : A.Nonempty) :
    let outputs := (data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo connected upper extraMarks).outputs
    (((data.incidence.section15UpperConnections orientation A).card : ℚ) -
      10 ^ 5 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℚ) +
        (data.incidence.section15XPlusZero orientation A).card)) / 10 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs : ℚ) +
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) outputs : ℚ) := by
  have core := data.section15MaintrUpCore_original_connection_lower_bound wf allC orientation w full noTwo connected upper extraMarks nonempty
  dsimp only
  rw [← Nat.cast_add, ← section15ActualOutputCount_thirtyThree_split,
    data.section15MaintrUpOptionTwo_outputs wf allC orientation w full noTwo connected upper extraMarks]
  simp only [section15ActualOutputCount_append, Nat.cast_add]
  exact core.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

/-- Keeping every inner and final residual molecule leaves the same
printed pair lower bound, without replacing or discarding those values. -/
theorem section15MaintrUpOptionTwo_retained_original_connection_lower_bound (nonempty : A.Nonempty) :
    let result := data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo connected upper extraMarks
    let retained := result.outputs ++ result.sweepRemainders ++ [result.remainder]
    (((data.incidence.section15UpperConnections orientation A).card : ℚ) -
      10 ^ 5 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℚ) +
        (data.incidence.section15XPlusZero orientation A).card)) / 10 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) retained : ℚ) +
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) retained : ℚ) := by
  dsimp only
  have transport := (data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo connected upper extraMarks).retained_shape_counts
  rw [transport.2.1, transport.2.2.1]
  exact data.section15MaintrUpOptionTwo_original_connection_lower_bound wf allC orientation w full noTwo connected upper extraMarks nonempty

end
end Boltzmann.Molecule.MoleculeData
