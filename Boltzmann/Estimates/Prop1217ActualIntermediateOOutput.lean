module

public import Boltzmann.Estimates.Prop1217ActualIntermediateNativeContact
public import Boltzmann.Molecule.Definition73IntermediateFiberReadback

/-!
# Actual atom output and signed O clock in every intermediate fiber

The frontier immediately after an actual atom retains its two literal top
edges. Every reconstructed raw state therefore has the supplied ordered
output pair. For O, genuine contact identifies its incoming pair with that
same pair. Two exact local Dirac formulas then identify the signed clock.

All statements hold at each supplied live tuple under the constructed
backward-prefix/full-future source. No ambient exceptional set is traced
onto a native boundary, and no conditional mass is normalized.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open BackwardPrefixSuccessor IntermediateRegularSource IntermediateFiberReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem outgoing_of_frontier
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (live : Definition73LinePhaseConfiguration d M)
    (readback : (fun line => state.1
      (schedule.definition73ScheduledFrontierEdges hpath p (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) line)) = live) :
    (p (schedule.atomAt index)).outgoingPhasePair state.1 =
      actualTopOutputPair schedule p index live := by
  have distinct := actualBottomOwnerPair_distinct schedule hpath p index
  have first := congrFun readback (actualBottomOwnerPair schedule p index).1
  have second := congrFun readback (actualBottomOwnerPair schedule p index).2
  let owners := actualBottomOwnerPair schedule p index
  let prior := schedule.definition73ScheduledFrontierEdges hpath p index.val
    (Nat.le_of_lt index.isLt)
  change state.1 (Function.update (Function.update prior owners.1
    (M.portEdge (p (schedule.atomAt index)).topFirst)) owners.2
    (M.portEdge (p (schedule.atomAt index)).topSecond) owners.1) = live owners.1 at first
  change state.1 (Function.update (Function.update prior owners.1
    (M.portEdge (p (schedule.atomAt index)).topFirst)) owners.2
    (M.portEdge (p (schedule.atomAt index)).topSecond) owners.2) = live owners.2 at second
  rw [Function.update_of_ne distinct, Function.update_self] at first
  rw [Function.update_self] at second
  exact Prod.ext first second

/-- Every native intermediate fiber immediately after this atom reads
back its actual ordered outgoing phases, for both C and O. -/
theorem q1217_actual_intermediate_output_pair
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (live : Definition73LinePhaseConfiguration d M) :
    ∀ᵐ state ∂intermediateRegularStateKernel schedule hpath p epsilon
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) live,
      (p (schedule.atomAt index)).outgoingPhasePair state.1 =
        actualTopOutputPair schedule p index live := by
  filter_upwards [intermediateRegularStateKernel_ae_frontier_readback schedule hpath p
    epsilon (index.val + 1) (Nat.succ_le_of_lt index.isLt) live] with state readback
  exact outgoing_of_frontier schedule hpath p index state live readback

/-- At a supplied strict O contact, the complete original atom output
reads back the SAME ordered pair and signed clock inside every actual
conditional past/future fiber. -/
theorem q1217_actual_intermediate_O_output
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (kind : M.atomKind (schedule.atomAt index) = .O)
    {epsilon time : ℝ} (he : 0 < epsilon)
    (live : Definition73LinePhaseConfiguration d M)
    (strict : time ∈ definition73IncomingTimes
      ((actualTopOutputPair schedule p index live).1.1 -
        (actualTopOutputPair schedule p index live).2.1)
      ((actualTopOutputPair schedule p index live).1.2 -
        (actualTopOutputPair schedule p index live).2.2))
    (radius : ‖(actualTopOutputPair schedule p index live).1.1 -
        (actualTopOutputPair schedule p index live).2.1 + time •
          ((actualTopOutputPair schedule p index live).1.2 -
            (actualTopOutputPair schedule p index live).2.2)‖ = epsilon) :
    ∀ᵐ state ∂intermediateRegularStateKernel schedule hpath p epsilon
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) live,
      (p (schedule.atomAt index)).kernelOutputCoordinates state =
        (actualTopOutputPair schedule p index live, time) := by
  filter_upwards [q1217_actual_intermediate_output_pair schedule hpath p index epsilon live,
    q1217_actual_intermediate_native_contact schedule hpath p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) live] with state output contacts
  have contact := contacts (schedule.atomAt index)
  change state.2 (schedule.atomAt index) ∈ definition73IncomingTimes _ _ ∧
    _ = epsilon ∧ _ = _ at contact
  have incoming : (p (schedule.atomAt index)).incomingPhasePair state.1 =
      actualTopOutputPair schedule p index live := by
    simpa only [kind, definition73SerialOutput] using contact.2.2.symm.trans output
  have source := definition73PhaseTimeRegularContactKernel_eq_dirac .O
    ((p (schedule.atomAt index)).incomingPhasePair state.1) contact.1 contact.2.1
  have supplied := definition73PhaseTimeRegularContactKernel_eq_dirac .O
    (actualTopOutputPair schedule p index live) strict radius
  rw [incoming] at source
  have equalOutput := injective_dirac (source.symm.trans supplied)
  have clock : state.2 (schedule.atomAt index) = time :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.2) equalOutput
  exact Prod.ext output clock

end

end Boltzmann.HardSphere
