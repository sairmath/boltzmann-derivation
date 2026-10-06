module

public import Boltzmann.Molecule.Section14RootPhaseShift
public import Boltzmann.Molecule.Definition73CollisionJointReversal

/-!
# Common root translation of the existing local contact laws

The Section 14 fixed-root localization needs covariance of the actual
retained source, as well as the ordinary profiles. These are exact map
identities for the existing C/O contact laws and the existing reverse C
law. They follow from the original zero/Dirac fibers. Signed times and
the original unnormalized measures remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14LocalKernelShift

open Classical MeasureTheory CollisionJointReversal
noncomputable section

def pairShift {d : ℕ} (offset : PhasePoint d) (pair : PhasePoint d × PhasePoint d) :=
  (pair.1 + offset, pair.2 + offset)

def outputShift {d : ℕ} (offset : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :=
  (output.1, pairShift offset output.2)

theorem measurable_outputShift {d : ℕ} (offset : PhasePoint d) :
    Measurable (outputShift offset) := by
  unfold outputShift pairShift
  fun_prop

theorem serialOutput_shift {d : ℕ} (kind : AtomKind) (epsilon time : ℝ)
    (offset : PhasePoint d) (pair : PhasePoint d × PhasePoint d) :
    definition73SerialOutput kind epsilon (time, pairShift offset pair) =
      pairShift offset (definition73SerialOutput kind epsilon (time, pair)) := by
  cases kind
  · simp only [definition73SerialOutput, pairShift, definition73ContactNormal,
      Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub,
      HardSphere.postVelocity, HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient]
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> module
  · rfl

/-- Exact covariance of both original local kinds, including zero fibers. -/
theorem regularContactKernel_shift {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (offset : PhasePoint d) (pair : PhasePoint d × PhasePoint d) :
    definition73RegularContactKernel d kind (epsilon, pairShift offset pair) =
      (definition73RegularContactKernel d kind (epsilon, pair)).map (outputShift offset) := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2),
      ‖pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    have shiftedIncoming : time ∈ definition73IncomingTimes
        ((pairShift offset pair).1.1 - (pairShift offset pair).2.1)
        ((pairShift offset pair).1.2 - (pairShift offset pair).2.2) := by
      simpa only [pairShift, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using incoming
    have shiftedRadius : ‖(pairShift offset pair).1.1 - (pairShift offset pair).2.1 +
        time • ((pairShift offset pair).1.2 - (pairShift offset pair).2.2)‖ = epsilon := by
      simpa only [pairShift, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using radius
    rw [definition73RegularContactKernel_eq_dirac kind _ shiftedIncoming shiftedRadius,
      definition73RegularContactKernel_eq_dirac kind pair incoming radius,
      Measure.map_dirac' (measurable_outputShift offset)]
    exact congrArg Measure.dirac (Prod.ext rfl (serialOutput_shift kind epsilon time offset pair))
  · have shiftedContact : ¬∃ time ∈ definition73IncomingTimes
        ((pairShift offset pair).1.1 - (pairShift offset pair).2.1)
        ((pairShift offset pair).1.2 - (pairShift offset pair).2.2),
        ‖(pairShift offset pair).1.1 - (pairShift offset pair).2.1 +
          time • ((pairShift offset pair).1.2 - (pairShift offset pair).2.2)‖ = epsilon := by
      simpa only [pairShift, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using contact
    rw [definition73RegularContactKernel_eq_zero kind epsilon _ shiftedContact,
      definition73RegularContactKernel_eq_zero kind epsilon pair contact, Measure.map_zero]

/-- The genuine reverse C law also shifts by the original offset; its
internal velocity/time reversal is retained rather than replaced by a forward law. -/
theorem reverseContactKernel_shift {d : ℕ} (epsilon : ℝ)
    (offset : PhasePoint d) (pair : PhasePoint d × PhasePoint d) :
    reverseContactKernel d epsilon (pairShift offset pair) =
      (reverseContactKernel d epsilon pair).map (outputShift offset) := by
  have reverseInput : reversePair (pairShift offset pair) =
      pairShift (offset.1, -offset.2) (reversePair pair) := by
    simp only [reversePair, pairShift, Prod.fst_add, Prod.snd_add, neg_add]
    rfl
  rw [reverseContactKernel_apply, reverseInput, regularContactKernel_shift,
    reverseContactKernel_apply,
    Measure.map_map measurable_reverseOutput (measurable_outputShift (offset.1, -offset.2)),
    Measure.map_map (measurable_outputShift offset) measurable_reverseOutput]
  apply congrArg (fun reader =>
    (definition73RegularContactKernel d .C (epsilon, reversePair pair)).map reader)
  funext output
  simp only [Function.comp_apply, outputShift, reverseOutput, pairShift, reversePair,
    Prod.fst_add, Prod.snd_add, neg_add, neg_neg]
  rfl

end
end Boltzmann.Molecule.Section14LocalKernelShift
