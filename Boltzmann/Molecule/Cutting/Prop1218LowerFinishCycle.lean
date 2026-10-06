module

public import Boltzmann.Molecule.Cutting.Prop1218LowerSingleNormalize
public import Boltzmann.Molecule.Cutting.Prop1218LowerFullNormalize

/-!
# Source selection and one actual complete lower finishing cycle

A nonempty proper state either contains a degree-three atom, or all its
atoms have degree four and any selected atom belongs to a full component.
The trace records the selected source atom, the initial singleton, and
the actual priority-respecting repair. Its complete Run strictly shrinks
the carrier and pays its Four cost from the actual full-component budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- One literal Definition 13.12(8) cycle, including the Stage 5 initial
Four modification on a full component. These are source choices and the
actual repair trace, with no output count or completion certificate. -/
inductive proposition1218LowerFinishCycle (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | three {S T : Finset M.Atom} {n : M.Atom}
      {rest : List (Finset M.Atom × Finset M.Atom)}
      (proper : M.proposition1218StageThreeOvProper hbond S S)
      (member : n ∈ S) (degree : M.degreeIn S n = 3)
      (repair : M.proposition1218LowerRepairTrace hbond (S \ {n}) rest T) :
      proposition1218LowerFinishCycle M hbond S ((S, {n}) :: rest) T
  | four {S T : Finset M.Atom} {n : M.Atom}
      {rest : List (Finset M.Atom × Finset M.Atom)}
      (proper : M.proposition1218StageThreeOvProper hbond S S)
      (member : n ∈ S)
      (full : M.r106IsFullIn S (M.proposition1218StageTwoLowerComponent S S n))
      (repair : M.proposition1218LowerRepairTrace hbond (S \ {n}) rest T) :
      proposition1218LowerFinishCycle M hbond S ((S, {n}) :: rest) T

/-- Every nonempty proper source produces a complete actual next cycle.
The initial choice, finite repair, terminal geometry and exact Run budget
are all constructed from the source rather than supplied as premises. -/
theorem p1218_lower_finish_cycle_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S) (nonempty : S.Nonempty) :
    ∃ P : M.proposition1217Run, P.start = S ∧
      M.proposition1218LowerFinishCycle hbond S P.steps P.remaining ∧
      P.remaining.card < S.card ∧
      M.proposition1218StageThreeOvProper hbond P.remaining P.remaining ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount + (M.p1218_fullLowerComponents P.remaining P.remaining).card ≤
        (M.p1218_fullLowerComponents S S).card ∧
      (∀ sa ∈ P.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) := by
  classical
  by_cases marked : ∃ n ∈ S, M.degreeIn S n = 3
  · obtain ⟨n, member, degree⟩ := marked
    obtain ⟨N, P, _nStart, repair, start, steps, remaining, subset, smaller,
      terminal, _near, shapes, four, _count, degrees, _final, _cost⟩ :=
      p1218_lower_single_normalize_exists path acyclic regular noTwo hbond proper member degree
    refine ⟨P, start, ?_, smaller, terminal, ?_, ?_, degrees⟩
    · rw [steps, remaining]
      exact .three proper member degree repair
    · intro sa entry
      exact (shapes sa entry).elim Or.inl (fun pair => Or.inr (Or.inr pair))
    · rw [four, Nat.zero_add]
      apply Finset.card_le_card
      exact p1218_fullComponents_subset_of_state_subset path regular top bottom
        (fun _ alive => (Finset.mem_sdiff.mp (subset alive)).1)
  · obtain ⟨n, member⟩ := nonempty
    have full : M.r106IsFullIn S (M.proposition1218StageTwoLowerComponent S S n) := by
      intro q alive
      have source := p1218_lowerComponent_subset S S n alive
      exact (proper.2.1 q source).resolve_left (fun degree => marked ⟨q, source, degree⟩)
    obtain ⟨N, P, _nStart, repair, start, steps, remaining, _subset, smaller,
      terminal, _near, shapes, four, _count, degrees, _final, budget⟩ :=
      p1218_lower_full_normalize_exists path acyclic regular noTwo top bottom hbond
        proper member full
    refine ⟨P, start, ?_, smaller, terminal, shapes, ?_, degrees⟩
    · rw [steps, remaining]
      exact .four proper member full repair
    · rw [four]
      omega

end Boltzmann.Molecule.RawIncidence
