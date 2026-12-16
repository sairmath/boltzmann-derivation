module

public import Boltzmann.Molecule.Cutting.Section15FinalCellPartition
public import Boltzmann.Molecule.CumulantFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Original logarithmic budget for the explicit profile family

Source: Proposition 15.1's C^|M| |log epsilon|^Cstar subcase budget.
The explicit base 2^82 bounds this strong/weak profile family. Cstar is
kept as the original real exponent; it is not replaced or enlarged.
The logarithmic-domain conditions are explicit, and follow from the
original parameter record's positive terminal particle cap. No rank
bound, native gain, or complete algorithm-subcase bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Only the profile count is bounded here; Cstar remains the original
real exponent, and the logarithmic-domain conditions are explicit. -/
theorem section15FinalCellPartition_log_budget (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (epsilon Cstar : ℝ) (logLarge : 1 ≤ |Real.log epsilon|) (exponent : 0 ≤ Cstar) :
    (Fintype.card (M.Section15CombinedProfile orientation) : ℝ) ≤
      (2 ^ 82 : ℝ) ^ M.atomCount * |Real.log epsilon| ^ Cstar := by
  have exponential : (Fintype.card (M.Section15CombinedProfile orientation) : ℝ) ≤
      (2 ^ 82 : ℝ) ^ M.atomCount := by
    exact_mod_cast M.section15FinalCellPartition_card_le orientation top bottom
  calc
    _ ≤ (2 ^ 82 : ℝ) ^ M.atomCount := exponential
    _ = (2 ^ 82 : ℝ) ^ M.atomCount * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow logLarge exponent) (by positivity)

/-- The unchanged original parameter record supplies the logarithmic
domain, using its positive terminal particle cap and real Cstar. -/
theorem section15FinalCellPartition_parameter_budget (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (parameters : Proposition325Parameters) :
    (Fintype.card (M.Section15CombinedProfile orientation) : ℝ) ≤
      (2 ^ 82 : ℝ) ^ M.atomCount * |Real.log parameters.epsilon| ^ parameters.Cstar := by
  have positiveCap : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  exact M.section15FinalCellPartition_log_budget orientation top bottom
    parameters.epsilon parameters.Cstar
    (positiveCap.trans parameters.A_terminal_cast_le_log) parameters.Cstar_positive.le

end
end Boltzmann.Molecule.RawIncidence
