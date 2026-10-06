module

public import Boltzmann.Estimates.Prop97BlueprintInterface

/-!
# The same corrected PLUS support on the magnitude carrier

The fixed I2 interface reads signed PLUS-Q. Its absolute value is exactly
HUB's nonnegative full-input carrier, with the original gain factor paid
once. Both retain the same density, bottom ends, initial links and clocks.
No equality with the printed-minus formula is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Blueprint

open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators ENNReal

noncomputable section

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}

private theorem fullPlusMagnitude_eq_abs (input : SourceInput source d epsilon)
    (positive : 0 < epsilon)
    (state : Definition73AssociatedVariables d source.molecule.data.incidence) :
    definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels
        input.tau input.fA input.initialLinks state =
      |definition73FullProofPlusRawInput input.full input.lowest input.labels
        input.tau input.fA input.initialLinks state| := by
  unfold definition73FullProofPlusMagnitudeInput definition73FullProofPlusRawInput
    definition73AllEdgeProofPlusMagnitudeInput definition73AllEdgeProofPlusRawInput
    associatedInputQMProofCompatiblePlusMagnitude associatedInputQMProofCompatiblePlus
  split_ifs
  · rw [abs_mul, Finset.abs_prod,
      abs_of_pos ((input.initialLinks.satisfies _).pos positive)]
  · exact (abs_zero).symm

/-- The frozen HUB carrier: original gain times the same full PLUS magnitude. -/
def SourceInput.originalPlusMagnitudeENNReal (input : SourceInput source d epsilon) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  fun state => ENNReal.ofReal (source.gain.factor d epsilon) *
    ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels
        input.tau input.fA input.initialLinks) state)

/-- Absolute value commutes with this actual zero extension and once-only gain. -/
theorem originalPlusMagnitudeENNReal_eq_ofReal_abs
    (input : SourceInput source d epsilon) (positive : 0 < epsilon)
    (state : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    input.originalPlusMagnitudeENNReal state = ENNReal.ofReal |input.originalPlusQ state| := by
  have gainPositive := source.gain.factor_pos d positive
  rw [SourceInput.originalPlusMagnitudeENNReal, SourceInput.originalPlusQ,
    abs_mul, abs_of_pos gainPositive, ENNReal.ofReal_mul gainPositive.le]
  congr 1
  unfold definition73RealTimeZeroExtension
  by_cases present : state ∈ definition73LiftedNonnegativeTimeOrthant d source.molecule.data.incidence
  · simp only [Set.indicator_of_mem present]
    rw [fullPlusMagnitude_eq_abs input positive]
  · simp only [Set.indicator_of_notMem present, abs_zero]

/-- Nonzero magnitude and signed PLUS-Q select exactly the same original states. -/
theorem originalPlusMagnitudeENNReal_ne_zero_iff
    (input : SourceInput source d epsilon) (positive : 0 < epsilon)
    (state : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    input.originalPlusMagnitudeENNReal state ≠ 0 ↔ input.originalPlusQ state ≠ 0 := by
  rw [originalPlusMagnitudeENNReal_eq_ofReal_abs input positive,
    ENNReal.ofReal_ne_zero_iff, abs_pos]

/-- The actual regular-contact support is unchanged on the magnitude carrier. -/
theorem support_eq_magnitude (input : SourceInput source d epsilon) (positive : 0 < epsilon) :
    input.support =
      {state | input.originalPlusMagnitudeENNReal state ≠ 0 ∧
        ∀ atom, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∈
          (input.presentations atom).definition73RegularContactStateSet epsilon} := by
  ext state
  simp only [SourceInput.support, Set.mem_ofPred_eq,
    originalPlusMagnitudeENNReal_ne_zero_iff input positive]

end
end Boltzmann.HardSphere.Proposition97Blueprint
