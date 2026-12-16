module

public import Boltzmann.HardSphere.Section4ActualPositiveCorrelation
public import Boltzmann.Molecule.CumulantFormula

/-!
# The actual final truncation gap in the Proposition 6.3 norm

The actual Chapter 4 identity already relates the original positive
correlation, its ordered truncated correlation and the unchanged propagated
sector error. Read that identity in the exact paper-root L1 norm used by
Proposition 6.3 and page-62 Step 1. The original epsilon rescaling, factorial
tail sum, initial probability law and layer order are kept literally.

Only the existing measure-preserving paper/configuration chart is used.
No molecular estimate, small-error bound, supplied L1, pointwise version of
an AE identity, or replacement error function is introduced. The extended
norm equality does not by itself assert a quantitative rate or finiteness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualTruncationGap

open MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere.Section4ActualAE
open scoped NNReal ENNReal

noncomputable section

/-- The SAME actual propagated-error correlation computes the L1 distance
between the original and truncated correlations on the literal paper roots.
A numerical Proposition-6.3 bound on the right can therefore be used directly
in Theorem-1 Step 1, without strengthening the actual AE identity. -/
theorem actualTruncationGap_L1_eq_actualError
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) :
    paperConfigurationL1Norm (fun root : PaperConfiguration d s =>
      (actualOriginalPositiveCorrelation positive tau L f0 s
        (paperConfigurationToConfiguration root)).toReal -
      (actualTruncatedPositiveCorrelation hd positive caps Gamma tau L f0 s
        (paperConfigurationToConfiguration root)).toReal) =
      ∫⁻ head : Boltzmann.Configuration d s,
        ENNReal.ofReal |actualSignedCorrelation epsilon
          (actualErrorInitialSector hd positive caps Gamma tau timePositive L f0) s head| := by
  rw [paperConfigurationL1Norm_eq_configuration]
  simp only [paperConfigurationToConfiguration, MeasurableEquiv.apply_symm_apply]
  apply lintegral_congr_ae
  filter_upwards [ae_actual_positive_equation314 hd positive caps Gamma tau
    timePositive L capPositive f0 finite s] with head same
  rw [same, add_sub_cancel_left]

end

end Boltzmann.Estimates.Section6ActualTruncationGap
