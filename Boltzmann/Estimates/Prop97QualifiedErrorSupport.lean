module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97PlusMagnitudeSupport
public import Boltzmann.Molecule.Definition73Equation78PlusInput

/-!
# The qualified error input is the same original PLUS magnitude

The error family keeps the actual admissible link factor at the physical
epsilon. Its new qualified input is exactly the original full real PLUS
magnitude, including the single gain factor and all original clocks.
This also identifies its regular-contact support with the existing signed
PLUS support. It does not normalize the regular family or change a measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule
open scoped ENNReal

noncomputable section

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}

/-- Error uses the unchanged physical input, with exactly its original links. -/
def QualifiedSourceInput.errorPhysicalInput
    (input : QualifiedSourceInput source .error d epsilon) :
    Proposition97Blueprint.SourceInput source d epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := input.initialLinks
  presentations := input.presentations

/-- The actual error Q is the same full real magnitude with one gain payment. -/
theorem error_originalPlusQ_eq_magnitude
    (input : QualifiedSourceInput source .error d epsilon)
    (state : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    input.originalPlusQ state = source.gain.factor d epsilon *
      definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels
          input.tau input.fA input.initialLinks) state := by
  rw [definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight]
  rfl

/-- The frozen original nonnegative carrier has precisely this qualified value. -/
theorem error_originalPlusQ_ofReal_eq
    (input : QualifiedSourceInput source .error d epsilon) (positive : 0 < epsilon)
    (state : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    ENNReal.ofReal (input.originalPlusQ state) =
      input.errorPhysicalInput.originalPlusMagnitudeENNReal state := by
  rw [error_originalPlusQ_eq_magnitude,
    ENNReal.ofReal_mul (source.gain.factor_pos d positive).le]
  rfl

private theorem error_originalPlusQ_nonneg
    (input : QualifiedSourceInput source .error d epsilon) (positive : 0 < epsilon)
    (state : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    0 ≤ input.originalPlusQ state := by
  rw [error_originalPlusQ_eq_magnitude,
    definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight]
  apply mul_nonneg (source.gain.factor_pos d positive).le
  split_ifs
  · exact definition73Equation78PlusBottomWeight_nonneg input.lowest input.labels
      input.tau input.fA input.initialLinks positive _
  · exact le_rfl

/-- The same support states, with the same original regular contacts. -/
theorem error_support_eq_physical
    (input : QualifiedSourceInput source .error d epsilon) (positive : 0 < epsilon) :
    input.support = input.errorPhysicalInput.support := by
  ext state
  have nonnegative := error_originalPlusQ_nonneg input positive state
  have nonzero : input.originalPlusQ state ≠ 0 ↔
      ENNReal.ofReal (input.originalPlusQ state) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    constructor
    · intro different
      exact lt_of_le_of_ne nonnegative different.symm
    · exact ne_of_gt
  rw [error_originalPlusQ_ofReal_eq input positive,
    Proposition97Blueprint.originalPlusMagnitudeENNReal_ne_zero_iff
      input.errorPhysicalInput positive] at nonzero
  exact and_congr nonzero Iff.rfl

end
end Boltzmann.HardSphere.Proposition97Qualified
