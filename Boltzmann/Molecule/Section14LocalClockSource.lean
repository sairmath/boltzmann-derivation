module

public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.Molecule.Definition73CollisionJointReversal
public import Boltzmann.Molecule.Definition73SerialClockOrigin

/-!
# Actual local sources under the clock change used in (14.2)

The existing regular C/O source, including its zero fibers, transports
under the paper's simultaneous event-clock and virtual-phase change.
The existing reverse C source satisfies the same law. These pointwise
measure identities supply the local steps of the original backward
recursion needed to change the layer origin at every fixed root.
No new integral kernel or prescribed-flow identity is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory CollisionJointReversal

noncomputable section

private def shiftPair {d : ℕ} (origin : ℝ) (pair : PhasePoint d × PhasePoint d) :=
  (Kinetic.freeTransport (-origin) pair.1, Kinetic.freeTransport (-origin) pair.2)

private def shiftOutput {d : ℕ} (origin : ℝ)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :=
  (output.1 + origin, shiftPair origin output.2)

private theorem measurable_shiftOutput {d : ℕ} (origin : ℝ) :
    Measurable (shiftOutput (d := d) origin) := by
  unfold shiftOutput shiftPair Kinetic.freeTransport
  fun_prop

private theorem contact_clock {d : ℕ} (epsilon time origin : ℝ)
    (pair : PhasePoint d × PhasePoint d) :
    (time + origin ∈ definition73IncomingTimes
        ((shiftPair origin pair).1.1 - (shiftPair origin pair).2.1)
        ((shiftPair origin pair).1.2 - (shiftPair origin pair).2.2) ∧
      ‖(shiftPair origin pair).1.1 - (shiftPair origin pair).2.1 +
        (time + origin) • ((shiftPair origin pair).1.2 - (shiftPair origin pair).2.2)‖ = epsilon) ↔
    (time ∈ definition73IncomingTimes (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2) ∧
      ‖pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2)‖ = epsilon) := by
  have separation : (shiftPair origin pair).1.1 - (shiftPair origin pair).2.1 +
      (time + origin) • ((shiftPair origin pair).1.2 - (shiftPair origin pair).2.2) =
        pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2) := by
    dsimp only [shiftPair, Kinetic.freeTransport]
    module
  rw [separation]
  exact and_congr (definition73IncomingTimes_clockOrigin time origin pair) Iff.rfl

/-- The original regular C/O measure transports at every supplied phase
pair, including all no-contact fibers. This is an actual kernel equality. -/
theorem section14_regularContactKernel_clockOrigin {d : ℕ} (kind : AtomKind)
    (epsilon origin : ℝ) (pair : PhasePoint d × PhasePoint d) :
    (definition73RegularContactKernel d kind (epsilon, pair)).map
        (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          (output.1 + origin,
            (Kinetic.freeTransport (-origin) output.2.1,
              Kinetic.freeTransport (-origin) output.2.2))) =
      definition73RegularContactKernel d kind
        (epsilon, (Kinetic.freeTransport (-origin) pair.1,
          Kinetic.freeTransport (-origin) pair.2)) := by
  change (definition73RegularContactKernel d kind (epsilon, pair)).map (shiftOutput origin) =
    definition73RegularContactKernel d kind (epsilon, shiftPair origin pair)
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2),
      ‖pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    have shifted := (contact_clock epsilon time origin pair).mpr ⟨incoming, radius⟩
    rw [definition73RegularContactKernel_eq_dirac kind pair incoming radius,
      definition73RegularContactKernel_eq_dirac kind (shiftPair origin pair) shifted.1 shifted.2,
      Measure.map_dirac' (measurable_shiftOutput origin)]
    apply congrArg Measure.dirac
    apply Prod.ext
    · rfl
    · exact (definition73SerialOutput_clockOrigin kind epsilon time origin pair).symm
  · have absent : ¬∃ time ∈ definition73IncomingTimes
        ((shiftPair origin pair).1.1 - (shiftPair origin pair).2.1)
        ((shiftPair origin pair).1.2 - (shiftPair origin pair).2.2),
        ‖(shiftPair origin pair).1.1 - (shiftPair origin pair).2.1 +
          time • ((shiftPair origin pair).1.2 - (shiftPair origin pair).2.2)‖ = epsilon := by
      rintro ⟨time, incoming, radius⟩
      apply contact
      refine ⟨time - origin, ?_⟩
      apply (contact_clock epsilon (time - origin) origin pair).mp
      simpa only [sub_add_cancel] using And.intro incoming radius
    rw [definition73RegularContactKernel_eq_zero kind epsilon pair contact,
      definition73RegularContactKernel_eq_zero kind epsilon (shiftPair origin pair) absent,
      Measure.map_zero]

private theorem reversePair_shift {d : ℕ} (origin : ℝ)
    (pair : PhasePoint d × PhasePoint d) :
    reversePair (shiftPair origin pair) = shiftPair (-origin) (reversePair pair) := by
  simp only [reversePair, shiftPair, Kinetic.freeTransport, neg_neg, smul_neg, neg_smul]

private theorem reverseOutput_shift {d : ℕ} (origin : ℝ)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    shiftOutput origin (reverseOutput output) = reverseOutput (shiftOutput (-origin) output) := by
  apply Prod.ext
  · dsimp only [shiftOutput, reverseOutput]
    ring
  · change shiftPair origin (reversePair output.2) = reversePair (shiftPair (-origin) output.2)
    simpa only [neg_neg] using (reversePair_shift (-origin) output.2).symm

/-- The actual reverse C source obeys the same clock-origin law; velocity
and signed-time reversal are reconciled explicitly. -/
theorem section14_reverseContactKernel_clockOrigin {d : ℕ}
    (epsilon origin : ℝ) (pair : PhasePoint d × PhasePoint d) :
    (reverseContactKernel d epsilon pair).map
        (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          (output.1 + origin,
            (Kinetic.freeTransport (-origin) output.2.1,
              Kinetic.freeTransport (-origin) output.2.2))) =
      reverseContactKernel d epsilon
        (Kinetic.freeTransport (-origin) pair.1, Kinetic.freeTransport (-origin) pair.2) := by
  change (reverseContactKernel d epsilon pair).map (shiftOutput origin) =
    reverseContactKernel d epsilon (shiftPair origin pair)
  rw [reverseContactKernel_apply, reverseContactKernel_apply, reversePair_shift]
  have forward := section14_regularContactKernel_clockOrigin .C epsilon (-origin) (reversePair pair)
  change (definition73RegularContactKernel d .C (epsilon, reversePair pair)).map
    (shiftOutput (-origin)) = definition73RegularContactKernel d .C
      (epsilon, shiftPair (-origin) (reversePair pair)) at forward
  rw [← forward, Measure.map_map (measurable_shiftOutput origin) measurable_reverseOutput,
    Measure.map_map measurable_reverseOutput (measurable_shiftOutput (-origin))]
  congr 1
  funext output
  exact reverseOutput_shift origin output

end
end Boltzmann.Molecule
