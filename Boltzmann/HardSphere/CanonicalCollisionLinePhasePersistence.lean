module

public import Boltzmann.HardSphere.CanonicalCollisionEventPhaseTransitions

/-!
# Actual line-phase persistence between that particle's own collisions

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.9
and 3.15, printed pages 25--30. Global chronological collision
events need not be consecutive on a particular particle line.
The actual branch leaves every other particle's virtual phase
unchanged. Combined with genuine adjacent-event phase propagation,
this proves persistence across ANY finite run of events not touching
that line, without treating unrelated collisions as free flight
of the whole configuration.

These are literal coordinate equalities on the SAME physical labeling
and actual sorted events. No molecule, maximal-piece equivalence,
layer choice, phase-alignment premise or reduction oracle is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
  {initial : Configuration d M.lineCount} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (labels : NormalizedLineLabeling M)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- An actual collision changes only its two specified original lines.
Every other line retains its literal virtual phase. -/
theorem strictPastOutgoingLinePhases_apply_of_not_participating
    (index : Fin regular.strictPastCollisionCount) (line : M.Line)
    (notFirst : line ≠ (regular.strictPastCollisionLinePair labels index).1.1)
    (notSecond : line ≠ (regular.strictPastCollisionLinePair labels index).1.2) :
    certificate.strictPastOutgoingLinePhases labels regular index line =
      certificate.strictPastIncomingLinePhases labels regular index line := by
  classical
  simp only [strictPastOutgoingLinePhases, definition73ActualCollisionBranch_apply,
    definition73ActualTwoLineCollisionMap,
    Function.update_of_ne notSecond, Function.update_of_ne notFirst]

/-- The incoming phase of one fixed line is unchanged across all earlier
events in the interval that do not involve that line. The last event
itself may involve the line and is NOT required to be absent. -/
theorem strictPastIncomingLinePhases_eq_of_no_participation_between
    (first last : Fin regular.strictPastCollisionCount)
    (ordered : first.val ≤ last.val) (line : M.Line)
    (noParticipation : ∀ index : Fin regular.strictPastCollisionCount,
      first.val ≤ index.val → index.val < last.val →
        line ≠ (regular.strictPastCollisionLinePair labels index).1.1 ∧
        line ≠ (regular.strictPastCollisionLinePair labels index).1.2) :
    certificate.strictPastIncomingLinePhases labels regular last line =
      certificate.strictPastIncomingLinePhases labels regular first line := by
  have go : ∀ (n : ℕ), first.val ≤ n → n ≤ last.val →
      ∀ bound : n < regular.strictPastCollisionCount,
      certificate.strictPastIncomingLinePhases labels regular ⟨n, bound⟩ line =
        certificate.strictPastIncomingLinePhases labels regular first line := by
    intro n lower
    induction n, lower using Nat.le_induction with
    | base =>
      intro _ _
      rfl
    | succ n lower ih =>
      intro upper bound
      have previousBound : n < regular.strictPastCollisionCount := by omega
      let previous : Fin regular.strictPastCollisionCount := ⟨n, previousBound⟩
      let next : Fin regular.strictPastCollisionCount := ⟨n + 1, bound⟩
      have absent := noParticipation previous lower (by dsimp [previous]; omega)
      have transition := congrFun
        (certificate.strictPastOutgoingLinePhases_eq_nextIncoming
          labels regular previous next rfl) line
      change certificate.strictPastIncomingLinePhases labels regular next line = _
      rw [← transition,
        certificate.strictPastOutgoingLinePhases_apply_of_not_participating
          labels regular previous line absent.1 absent.2]
      exact ih (by omega) previousBound
  exact go last.val ordered le_rfl last.isLt

/-- Before this line's first own collision, other particles' earlier
collisions do not change its actual initial virtual phase. -/
theorem strictPastIncomingLinePhases_eq_initial_of_no_prior_participation
    (index : Fin regular.strictPastCollisionCount) (line : M.Line)
    (noParticipation : ∀ earlier : Fin regular.strictPastCollisionCount,
      earlier.val < index.val →
        line ≠ (regular.strictPastCollisionLinePair labels earlier).1.1 ∧
        line ≠ (regular.strictPastCollisionLinePair labels earlier).1.2) :
    certificate.strictPastIncomingLinePhases labels regular index line =
      initial (labels line) := by
  have positive : 0 < regular.strictPastCollisionCount :=
    (Nat.zero_le index.val).trans_lt index.isLt
  let first : Fin regular.strictPastCollisionCount := ⟨0, positive⟩
  have persistence := certificate.strictPastIncomingLinePhases_eq_of_no_participation_between
    labels regular first index (Nat.zero_le _) line
    (fun earlier _ before => noParticipation earlier before)
  rw [persistence, certificate.strictPastIncomingLinePhases_first_eq_initial
    labels regular first rfl]

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
