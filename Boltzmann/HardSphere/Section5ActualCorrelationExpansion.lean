module

public import Boltzmann.HardSphere.Section5ActualErrorClassCorrelation
public import Boltzmann.HardSphere.Section5ActualGrandCanonicalExpansion

/-!
# Actual next-layer correlation expansion with the original error

The original finite-sector error is summed with its original factorial and
root epsilon factors. The proved original class series identify both the
complete regular correlation orbits and the complete error majorants. The
left side is the actual next truncated iterate, by its defining recursion.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal BigOperators
noncomputable section

/-- The original actual full error sum, with precisely its original
particle factorial and root epsilon scaling. -/
def actualOneLayerCorrelationError
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (caps : ℕ → ℕ) (L : ℕ)
    (f0 : OneParticleProbabilityDensity d) (head : Configuration d s) : ℝ :=
  epsilon ^ (s * (d - 1)) * ∑' n, definition48InverseFactorialReal n *
    ∫ tail : Configuration d n, actualFullErrorSum (ell := ell) (s_le_N := Nat.le_add_right s n)
      two hd positive tau (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n))
      (actualTailAppend head tail)

/-- The original one-based truncated term is exactly the next actual
ordered iterate; both exceptional-set conventions are unchanged. -/
theorem actualTruncatedTerm_previous_eq_next
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (caps : ℕ → ℕ) (Lambda Gamma : ℕ) (tau : ℝ≥0) (L : ℕ)
    (capNext : caps (L + 1) = Lambda) (f0 : OneParticleProbabilityDensity d)
    (output : Definition51FullConfiguration d N) :
    actualTruncatedTerm hd positive Lambda Gamma tau
      (actualPreviousLayerDensity hd positive caps Gamma tau L f0 N) output =
    actualTruncatedInitialSector hd positive caps Gamma tau (L + 1) f0 N
      (definition51FullConfigurationEquiv d N output) := by
  simp only [actualTruncatedTerm, actualPreviousLayerDensity, Equiv.apply_symm_apply,
    actualTruncatedInitialSector, actualTruncatedIteration,
    ModifiedDynamicsRegularRealization.flowOperatorReal]
  rw [capNext]

/-- Actual next-layer correlation equals the complete original regular
correlation orbits plus the SAME original error. Its absolute value is
bounded by the complete original error correlation orbits. All series
and class identities come from the actual initial law and prior iteration. -/
theorem ae_actualCorrelation_expansion
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (ellPositive : 1 ≤ ell) (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (capNext : caps (L + 1) = parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualSignedCorrelation epsilon
        (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 (L + 1) f0) s head =
        (∑' cls : Definition511F parameters ell s,
          actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls head) +
        actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head ∧
      |actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head| ≤
        ∑' cls : Definition511FError parameters ell s,
          actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := definition511FError_finite (parameters := parameters) (ell := ell) (s := s)
  have regular := ae_all_iff.mpr (fun cls : Definition511F parameters ell s =>
    ae_actualRegularClassSeries_eq_correlation two hd positive tau caps L capPositive f0 finite cls)
  have majorant := ae_all_iff.mpr (fun cls : Definition511FError parameters ell s =>
    ae_actualErrorClassSeries_eq_correlation two hd positive tau caps L capPositive f0 finite cls)
  filter_upwards [ae_actualPrevious_normalized_grandCanonical_expansion (s := s)
    two hd positive tau ellPositive caps L capPositive f0 finite, regular, majorant]
      with head expansion regularEq majorantEq
  have regularSum := congrArg (fun value : ℝ => epsilon ^ (s * (d - 1)) * value) expansion.2.2.1
  have errorBound := mul_le_mul_of_nonneg_left expansion.2.2.2
    (pow_nonneg positive.le (s * (d - 1)))
  have scaledRegular :
      (∑' cls : Definition511F parameters ell s, epsilon ^ (s * (d - 1)) *
        ∑' n, normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head) =
      ∑' cls : Definition511F parameters ell s,
        actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls head := tsum_congr regularEq
  have scaledMajorant :
      (∑' cls : Definition511FError parameters ell s, epsilon ^ (s * (d - 1)) *
        ∑' n, normalizedFullErrorSectorTerm hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head) =
      ∑' cls : Definition511FError parameters ell s,
        actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head := tsum_congr majorantEq
  rw [tsum_mul_left] at scaledRegular scaledMajorant
  rw [mul_add, scaledRegular] at regularSum
  rw [scaledMajorant] at errorBound
  have next (n : ℕ) (tail : Configuration d n) :
      actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma tau.1
        (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n))
        (actualTailAppend head tail) =
      actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 (L + 1) f0 (s + n)
        (appendConfiguration head tail) := by
    rw [actualTruncatedTerm_previous_eq_next hd positive caps parameters.Lambda parameters.Gamma tau.1 L capNext]
    simp only [actualTailAppend, Equiv.apply_symm_apply]
  constructor
  · simpa only [actualSignedCorrelation, actualOneLayerCorrelationError,
      definition48InverseFactorialReal, next] using regularSum
  · simpa only [actualOneLayerCorrelationError, abs_mul,
      abs_of_nonneg (pow_nonneg positive.le (s * (d - 1)))] using errorBound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
