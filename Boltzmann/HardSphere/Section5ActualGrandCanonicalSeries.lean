module

public import Boltzmann.HardSphere.Section5ActualSectorSeriesBoundary
public import Boltzmann.HardSphere.Section5ActualInitialTailL1

/-!
# Actual previous density closes the normalized series analytic boundary

Instantiate the complete regular/error row bounds with the genuine
previous Chapter 4 iteration. Initial-law integrability and the proved
actual grand-canonical bound supply every analytic premise. These results
concern the original normalized sector series; the further identification
with the nonconstant Penrose average in (5.34) is a separate step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal ENNReal
noncomputable section
local instance actualPreviousConfigurationSigmaFinite (d s : ℕ) :
    SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (caps : ℕ → ℕ) (L : ℕ)
  (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

include capPositive finite in
/-- No retained-output convergence premise remains for the actual previous
layer's complete regular normalized series. -/
theorem actualPreviousRegularSeries_boundary (cls : Definition511F parameters ell s) :
    Definition538IntegralTsumBoundary volume
      (fun n => normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls
        (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n))) :=
  actualRegularSectorSeries_boundary two hd positive tau _
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0)
    (summable_actualPreviousLayerDensity_shiftedFactorialL1 hd positive caps parameters.Gamma tau.1 L capPositive f0 finite s) cls

include two capPositive finite in
/-- The actual previous layer also supplies the entire full error-majorant
series, on its original carrier and original factorial coefficients. -/
theorem actualPreviousErrorSeries_boundary (cls : Definition511FError parameters ell s) :
    Definition538IntegralTsumBoundary volume
      (fun n => normalizedFullErrorSectorTerm hd positive tau cls
        (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n))) :=
  actualErrorSectorSeries_boundary two hd positive tau _
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0)
    (summable_actualPreviousLayerDensity_shiftedFactorialL1 hd positive caps parameters.Gamma tau.1 L capPositive f0 finite s) cls

include capPositive finite in
/-- Actual regular class/particle-number interchange, fully supplied by
the original initial law and actual dynamics. -/
theorem ae_actualPreviousRegularSeries_tsum_comm :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' n, ∑' cls : Definition511F parameters ell s,
        normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head) =
      ∑' cls : Definition511F parameters ell s, ∑' n,
        normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head :=
  ae_actualRegularSectorSeries_tsum_comm two hd positive tau _
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0)
    (summable_actualPreviousLayerDensity_shiftedFactorialL1 hd positive caps parameters.Gamma tau.1 L capPositive f0 finite s)

include two capPositive finite in
/-- Actual full error class/particle-number interchange under the same
physical initial data, with no new convergence assumptions. -/
theorem ae_actualPreviousErrorSeries_tsum_comm :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' n, ∑' cls : Definition511FError parameters ell s,
        normalizedFullErrorSectorTerm hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head) =
      ∑' cls : Definition511FError parameters ell s, ∑' n,
        normalizedFullErrorSectorTerm hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head :=
  ae_actualErrorSectorSeries_tsum_comm two hd positive tau _
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0)
    (summable_actualPreviousLayerDensity_shiftedFactorialL1 hd positive caps parameters.Gamma tau.1 L capPositive f0 finite s)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
