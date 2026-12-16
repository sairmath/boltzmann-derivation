module

public import Boltzmann.Molecule.Cutting.Prop1218MainudLowerNoFull

/-!
# The genuine degree-three-only lower finish in MAINUD (8)

The already constructed proper-lower producer is reused once. The original
full-lower connection condition forces its full-component budget to zero,
so every Four branch is impossible. Its chronological trace consequently
contains only actual degree-three singletons and original lower repairs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Literal Definition 13.12(8): a degree-three singleton followed by the
priority-respecting lower repair, repeated until the whole state is empty.
There is no Stage 5 degree-four modification in this trace. -/
inductive proposition1218MainudLowerTrace (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Prop
  | nil : proposition1218MainudLowerTrace M hbond ∅ []
  | cons {S mid : Finset M.Atom} {n : M.Atom}
      {repair rest : List (Finset M.Atom × Finset M.Atom)}
      (proper : M.proposition1218StageThreeOvProper hbond S S)
      (member : n ∈ S) (degree : M.degreeIn S n = 3)
      (normalization : M.proposition1218LowerRepairTrace hbond (S \ {n}) repair mid)
      (tail : proposition1218MainudLowerTrace M hbond mid rest) :
      proposition1218MainudLowerTrace M hbond S (((S, {n}) :: repair) ++ rest)

private theorem actual_trace_without_four
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {hbond : M.BondOrientationWellFormed} {S : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218LowerFinishTrace hbond S steps)
    (noFour : ∀ sa ∈ steps, ¬ M.PieceIsFour sa.1 sa.2) :
    M.proposition1218MainudLowerTrace hbond S steps := by
  induction trace with
  | nil => exact .nil
  | @cons S mid head rest cycle tail ih =>
      have restTrace := ih (fun sa member => noFour sa (List.mem_append_right head member))
      cases cycle with
      | three proper member degree normalization =>
          exact .cons proper member degree normalization restTrace
      | four proper member full normalization =>
          have degree := full _ (p1218_lowerComponent_self member)
          have shape := M.pieceIsFour_of_degreeIn_eq_four path regular degree
          exact False.elim (noFour _ List.mem_cons_self shape)

/-- The original input condition produces a complete actual MAINUD lower
tally with only Three/33 pieces and the exact degree-three-only trace.
No zero-Four bound, full-component exclusion or finishing tally is assumed. -/
theorem p1218_mainud_lower_finish_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    ∃ T : M.proposition1217Tally, T.start = S ∧
      M.proposition1218MainudLowerTrace hbond S T.steps ∧
      (∀ sa ∈ T.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount = 0 ∧
      (∀ sa ∈ T.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) := by
  classical
  obtain ⟨T, start, trace, shapes, budget, degrees⟩ :=
    p1218_lower_finish_exists path acyclic regular noTwo top bottom hbond proper
  have empty := p1218_mainud_lower_fullComponents_empty path regular top bottom connected inside
  rw [empty, Finset.card_empty] at budget
  have zero : T.fourCount = 0 := Nat.eq_zero_of_le_zero budget
  have noFour : ∀ sa ∈ T.steps, ¬ M.PieceIsFour sa.1 sa.2 := by
    intro sa member
    change T.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0 at zero
    simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sa member
  refine ⟨T, start, actual_trace_without_four path regular trace noFour, ?_, zero, degrees⟩
  intro sa member
  rcases shapes sa member with three | four | pair
  · exact Or.inl three
  · exact False.elim (noFour sa member four)
  · exact Or.inr pair

end Boltzmann.Molecule.RawIncidence
