module

public import Boltzmann.Molecule.Cutting.Prop1218LowerRepairStep

/-!
# Termination and actual output of Lemma 13.14 normalization

The trace retains the original fewest-bonds pair choice and triple priority.
Every source-produced macro strictly decreases the actual atom carrier.
Induction therefore constructs a finite original Run ending at an ov-proper
state, with the same reference geometry, only Three/33 pieces, no Four,
and no degree two at any recorded intermediate state. The atom cost is
charged to the actual one-33 output of each literal macro.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual priority-respecting (4)--(5) execution stops precisely at a
proper current state. Its whole chronological elementary list is retained. -/
inductive proposition1218LowerRepairTrace (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (proper : M.proposition1218StageThreeOvProper hbond S S) :
      proposition1218LowerRepairTrace M hbond S [] S
  | cons {S mid T : Finset M.Atom} {head rest : List (Finset M.Atom × Finset M.Atom)}
      (step : M.proposition1218LowerRepairStep S head mid)
      (tail : proposition1218LowerRepairTrace M hbond mid rest T) :
      proposition1218LowerRepairTrace M hbond S (head ++ rest) T

/-- Source single-loss geometry produces a finite original repair Run.
All output invariants, counters and costs refer to that same Run; the
algorithm's selection and stopping trace are constructed internally. -/
theorem p1218_lower_normalization_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S) :
    ∃ Q : M.proposition1217Run, Q.start = S ∧
      M.proposition1218LowerRepairTrace hbond S Q.steps Q.remaining ∧
      M.proposition1218StageThreeOvProper hbond Q.remaining Q.remaining ∧
      M.proposition1218LowerNearProper hbond R Q.remaining ∧
      (∀ sa ∈ Q.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      Q.fourCount = 0 ∧
      (∀ sa ∈ Q.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      (∀ q ∈ Q.remaining, M.degreeIn Q.remaining q = 3 ∨ M.degreeIn Q.remaining q = 4) ∧
      S.card ≤ Q.remaining.card +
        3 * Q.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
  classical
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases proper : M.proposition1218StageThreeOvProper hbond S S
      · let Q := M.p1218_emptyRun S
        refine ⟨Q, rfl, .nil proper, proper, state, ?_, ?_, ?_,
          p1218_lower_nearProper_degrees state, ?_⟩
        · simp [Q, p1218_emptyRun]
        · rfl
        · simp [Q, p1218_emptyRun]
        · change _ ≤ S.card
          omega
      · obtain ⟨P, pStart, pTrace, next, smaller, pCost, pShapes, pFour, pCount, pDegrees⟩ :=
          p1218_lower_repair_step_exists path acyclic regular noTwo state proper
        obtain ⟨Q, qStart, qTrace, qProper, qState, qShapes, qFour, qDegrees, qTerminal, qCost⟩ :=
          ih P.remaining.card (by omega) next rfl
        let E := P.appendRun Q qStart
        have remaining : E.remaining = Q.remaining := P.appendRun_remaining Q qStart
        refine ⟨E, pStart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change M.proposition1218LowerRepairTrace hbond S (P.steps ++ Q.steps) E.remaining
          rw [remaining]
          exact .cons pTrace qTrace
        · rw [remaining]
          exact qProper
        · rw [remaining]
          exact qState
        · intro sa member
          exact (List.mem_append.mp member).elim (pShapes sa) (qShapes sa)
        · change (P.appendRun Q qStart).fourCount = 0
          rw [proposition1217Run.appendRun_fourCount, pFour, qFour, Nat.zero_add]
        · intro sa member
          exact (List.mem_append.mp member).elim (pDegrees sa) (qDegrees sa)
        · rw [remaining]
          exact qTerminal
        · rw [← bound, remaining]
          change S.card ≤ Q.remaining.card +
            3 * (P.steps ++ Q.steps).countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))
          rw [List.countP_append, pCount]
          omega

end Boltzmann.Molecule.RawIncidence
