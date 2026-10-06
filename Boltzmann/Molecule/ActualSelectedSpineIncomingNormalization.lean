module

public import Boltzmann.Molecule.ActualSelectedSpineNormalization

/-!
# The SAME incoming witness survives actual selected-spine normalization

The original strong source producer chooses the actual edges and incoming
orientations once. Its literal source identity is then normalized for those
SAME choices by the existing scalar identity. No second existence theorem
is used, and the incoming geometry is retained before all analytic inputs.
This supplies the witness needed by later actual contact/graph consumers;
it introduces no support premise or new source/kernel assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineIncomingNormalization

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine
open ActualSelectedFreeSpineAngular ActualSelectedSpineNormalization
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- Normalization preserves the SAME selected edges, orientations and
literal incoming readback, chosen once before d, epsilon and the full Q. -/
theorem exists_original_eq_normalized_selected_angular_with_incoming
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, normalizedPairing mask choices full d epsilon theta Q
          ∂selectedAngleMeasure mask d := by
  obtain ⟨choices, orientations, incoming, source⟩ :=
    exists_lintegral_original_eq_selected_angular_with_incoming mask full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  rw [source d hd epsilon he Q hQ, ← mul_assoc]
  exact originalFactor_mul_angularPairing_eq_normalized mask choices full d he Q

end

end Boltzmann.Molecule.ActualSelectedSpineIncomingNormalization
