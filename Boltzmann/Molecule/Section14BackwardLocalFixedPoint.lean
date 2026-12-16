module

public import Boltzmann.Molecule.Definition73ReverseLiveContactSupport

/-!
# Exact reverse mass at an actual Section 14 contact

The root-segment operator comparison needs the mass of the EXISTING
backward kernel, not just its contact support. The original strict contact
and collision time-reversal theorem evaluate the actual local reverse law
as the Dirac measure at the original incoming state and signed time.
This is the local step of the needed backward-prefix fixed-point proof.
No new kernel or desired whole source/output equality is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14BackwardFixedPoint
open Classical MeasureTheory ProbabilityTheory CollisionJointReversal
open LiveLineJointReversal BackwardPrefixSuccessor
noncomputable section

private theorem reverseContact_at_forward {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ)
    (strict : time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (radial : ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    reverseContactKernel d epsilon (definition73SerialOutput .C epsilon (time, incoming)) =
      Measure.dirac (time, incoming) := by
  have reversed := definition73SerialOutput_collision_timeReversal positive incoming strict radial
  rw [reverseContactKernel_apply]
  change Measure.map reverseOutput ((definition73RegularContactKernel d .C)
    (epsilon, definition73PhasePairTimeReversal
      (definition73SerialOutput .C epsilon (time, incoming)))) = _
  rw [definition73RegularContactKernel_eq_dirac .C _ reversed.1 reversed.2.1,
    Measure.map_dirac' measurable_reverseOutput]
  congr 1
  rw [reversed.2.2]
  simp only [reverseOutput, reversePair, definition73PhasePairTimeReversal, neg_neg, Prod.mk.eta]

/-- At a genuine original forward contact, the independently defined
actual reverse live step recovers exactly that original state, with mass one. -/
theorem actualReverseLiveKernel_at_forward_contact {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (previous : Definition73LinePhaseConfiguration d M) (time : ℝ)
    (strict : time ∈ definition73IncomingTimes
      ((actualTopOutputPair schedule presentations index previous).1.1 -
        (actualTopOutputPair schedule presentations index previous).2.1)
      ((actualTopOutputPair schedule presentations index previous).1.2 -
        (actualTopOutputPair schedule presentations index previous).2.2))
    (radial : ‖(actualTopOutputPair schedule presentations index previous).1.1 -
        (actualTopOutputPair schedule presentations index previous).2.1 + time •
        ((actualTopOutputPair schedule presentations index previous).1.2 -
          (actualTopOutputPair schedule presentations index previous).2.2)‖ = epsilon) :
    let owners := actualBottomOwnerPair schedule presentations index
    let output := definition73SerialOutput (M.atomKind (schedule.atomAt index)) epsilon
      (time, actualTopOutputPair schedule presentations index previous)
    actualReverseLiveKernel schedule path presentations index epsilon
      (Function.update (Function.update previous owners.1 output.1) owners.2 output.2) =
        Measure.dirac (time, previous) := by
  let owners := actualBottomOwnerPair schedule presentations index
  have distinct := actualBottomOwnerPair_distinct schedule path presentations index
  let incoming := actualTopOutputPair schedule presentations index previous
  cases kind : M.atomKind (schedule.atomAt index) with
  | C =>
      dsimp only
      rw [actualReverseLiveKernel_of_C schedule path presentations index epsilon kind,
        reverseCollisionLiveLineKernel_apply]
      rw [update_pair _ _ distinct]
      rw [reverseContact_at_forward positive incoming time strict radial]
      rw [Measure.map_dirac' (by fun_prop)]
      congr 1
      apply Prod.ext
      · rfl
      · funext line
        by_cases second : line = owners.2
        · subst line
          simp [incoming, actualTopOutputPair, owners]
        · by_cases first : line = owners.1
          · subst line
            simp [incoming, actualTopOutputPair, owners, distinct]
          · dsimp only [owners] at second first
            simp only [Function.update_of_ne second, Function.update_of_ne first]
  | O =>
      dsimp only
      simp only [definition73SerialOutput, actualTopOutputPair, Function.update_eq_self]
      rw [actualReverseLiveKernel_of_O schedule path presentations index epsilon kind,
        forwardLiveLineKernel_apply]
      have overlapLaw := definition73RegularContactKernel_eq_dirac .O incoming strict radial
      dsimp only [incoming, actualTopOutputPair] at overlapLaw
      rw [overlapLaw, Measure.map_dirac' (by fun_prop)]
      simp only [definition73SerialOutput, Function.update_eq_self]

end
end Boltzmann.Molecule.Section14BackwardFixedPoint
