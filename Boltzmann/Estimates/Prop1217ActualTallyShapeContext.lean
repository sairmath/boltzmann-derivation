module

public import Boltzmann.Estimates.Prop1217ActualUniformGoodPairA
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerFullFinish

/-!
# Actual permitted tally shapes in the analytic goodness context

The recorded two/three/four/pair-A shapes exclude exceptional pairs and
make every actual component good, normal or bad for any support context.
The actual number of four components is exactly the recorded Four count.
These are properties of the same tally, with no replacement cutting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The permitted recorded shapes exclude both exceptional counts. -/
theorem q1217_actual_tally_allowed_shape_counts {M : RawIncidence} (T : M.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  constructor
  · change T.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (shapes sa member)).1
  · change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (shapes sa member)).2

/-- Every actual permitted component satisfies the analytic
good/normal/bad classification, for its exact earlier component list. -/
theorem q1217_actual_tally_only_good_normal_bad {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    ctx.OnlyGoodNormalBad (q1217TallyComponents T) := by
  intro i X atIndex
  obtain ⟨sa, member, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atIndex)
  rcases shapes sa member with two | three | four | pairA
  · exact Or.inr (Or.inl (Or.inl
      ((CutComponent.piece_remainderOf_isTwo_iff M path acyclic regular sa.1 sa.2).mpr two)))
  · by_cases good : ctx.IsGoodThree ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf M sa.1).piece sa.2)
    · exact Or.inl (Or.inl good)
    · exact Or.inr (Or.inl (Or.inr (Or.inl
        ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular sa.1 sa.2).mpr three, good⟩)))
  · exact Or.inr (Or.inr
      ((CutComponent.piece_remainderOf_isFour_iff M path acyclic regular sa.1 sa.2).mpr four))
  · by_cases good : ctx.IsGoodThirtyThreeA ((CutComponent.remainderOf M sa.1).piece sa.2)
    · exact Or.inl (Or.inr (Or.inl good))
    · exact Or.inr (Or.inl (Or.inr (Or.inr
        ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular sa.1 sa.2).mpr pairA, good⟩)))

/-- The analytic actual four-component count is the SAME tally count. -/
theorem q1217_actual_tally_context_four_count {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (T : M.proposition1217Tally) :
    GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount := by
  change ((T.steps.map fun sa => (CutComponent.remainderOf M sa.1).piece sa.2).filter
    (fun X => decide X.IsFour)).length = T.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2))
  rw [← List.countP_eq_length_filter, List.countP_map]
  simp only [Function.comp_def, CutComponent.piece_remainderOf_isFour_iff M path acyclic regular]

end Boltzmann.HardSphere
