module

public import Boltzmann.Molecule.Cutting.Prop1218LowerFinishCycle

/-!
# Complete general C/O lower finishing with the original Four budget

Strong induction on the actual surviving atom carrier repeats the source
selected singleton and its finite priority-respecting normalization.
The resulting original tally exhausts the source. Every cycle and every
intermediate elementary state remains recorded; the Four budget telescopes
against the actual original full-component count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual chronological lower algorithm stops only after exhausting
its atom carrier. Each transition retains the source choice and repair. -/
inductive proposition1218LowerFinishTrace (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Prop
  | nil : proposition1218LowerFinishTrace M hbond ∅ []
  | cons {S mid : Finset M.Atom} {head rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218LowerFinishCycle hbond S head mid)
      (tail : proposition1218LowerFinishTrace M hbond mid rest) :
      proposition1218LowerFinishTrace M hbond S (head ++ rest)

/-- Source proper geometry constructs a complete general C/O lower tally,
its original execution trace and its actual Four bound. No tally, endpoint,
choice function or numerical budget is supplied as an input. -/
theorem p1218_lower_finish_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    ∃ T : M.proposition1217Tally, T.start = S ∧
      M.proposition1218LowerFinishTrace hbond S T.steps ∧
      (∀ sa ∈ T.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount ≤ (M.p1218_fullLowerComponents S S).card ∧
      (∀ sa ∈ T.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) := by
  classical
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases empty : S = ∅
      · subst S
        let T : M.proposition1217Tally := ⟨M.p1218_emptyRun ∅, rfl⟩
        refine ⟨T, rfl, .nil, ?_, ?_, ?_⟩
        · simp [T, p1218_emptyRun]
        · exact Nat.zero_le _
        · simp [T, p1218_emptyRun]
      · obtain ⟨P, pStart, pTrace, smaller, terminal, pShapes, pBudget, pDegrees⟩ :=
          p1218_lower_finish_cycle_exists path acyclic regular noTwo top bottom hbond proper
            (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨Q, qStart, qTrace, qShapes, qBudget, qDegrees⟩ :=
          ih P.remaining.card (by omega) terminal rfl
        let R := P.appendRun Q.toproposition1217Run qStart
        have remaining : R.remaining = ∅ :=
          (P.appendRun_remaining Q.toproposition1217Run qStart).trans Q.complete
        let T : M.proposition1217Tally := ⟨R, remaining⟩
        refine ⟨T, pStart, ?_, ?_, ?_, ?_⟩
        · exact .cons pTrace qTrace
        · intro sa member
          exact (List.mem_append.mp member).elim (pShapes sa) (qShapes sa)
        · change (P.appendRun Q.toproposition1217Run qStart).fourCount ≤ _
          rw [proposition1217Run.appendRun_fourCount]
          change P.fourCount + Q.fourCount ≤ _
          omega
        · intro sa member
          exact (List.mem_append.mp member).elim (pDegrees sa) (qDegrees sa)

/-- The same actual complete lower tally satisfies the original ambient
full-component budget used by Stage 5. -/
theorem p1218_lower_finish_original_budget
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    ∃ T : M.proposition1217Tally, T.start = S ∧
      M.proposition1218LowerFinishTrace hbond S T.steps ∧
      (∀ sa ∈ T.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount ≤ Nat.card {c : M.BondComponent S //
        M.r106IsFullIn S (M.componentOfClass S c)} ∧
      (∀ sa ∈ T.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) := by
  obtain ⟨T, start, trace, shapes, budget, degrees⟩ :=
    p1218_lower_finish_exists path acyclic regular noTwo top bottom hbond proper
  exact ⟨T, start, trace, shapes,
    budget.trans (p1218_fullLowerComponents_card_le_ambient path top bottom S S), degrees⟩

end Boltzmann.Molecule.RawIncidence
