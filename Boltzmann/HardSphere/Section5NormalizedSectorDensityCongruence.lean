module

public import Boltzmann.HardSphere.Section5ActualRetainedDensityCongruence

/-!
# Original normalized sector terms depend only on the input AE class

Keep the original finite placement fibers, original factorials and zero
oversized branches. Null-image density congruence and original tail slicing
transport the complete normalized regular/error terms to an AE-equal input.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (first second : Definition51FullConfiguration d (s + n) → ℝ) (same : first =ᵐ[volume] second)

include same in
/-- The complete original normalized regular term respects AE input equality. -/
theorem ae_normalizedFullRegularSectorTerm_congr (cls : Definition511F parameters ell s) :
    normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls first =ᵐ[volume]
      normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls second := by
  by_cases size : definition537Definition511FParticleCount cls - s ≤ n
  · let subset := definition537PhysicalRegularNormalizedAdmissibleTailSubset n cls size
    letI := definition537PhysicalRegularTailPlacementFiber_finite subset
    have each (placement : Definition537PhysicalRegularTailPlacementFiber subset) :
        (fun head : Configuration d s => ∫ tail : Configuration d n,
          fullRegularPlacementTerm (s_le_N := fits) two hd positive tau placement first (actualTailAppend head tail)) =ᵐ[volume]
        (fun head : Configuration d s => ∫ tail : Configuration d n,
          fullRegularPlacementTerm (s_le_N := fits) two hd positive tau placement second (actualTailAppend head tail)) := by
      apply ae_actualTailIntegral_congr
      by_cases full : retainedClassIsFull placement.1.1.1
      · filter_upwards [ae_fullRegularRetainedComplementTerm_congr (fits := fits) two hd positive tau
          ⟨placement.1.1.1, placement.1.1.2, full⟩ first second same] with output equal
        simpa only [fullRegularPlacementTerm, dite_eq_left full] using equal
      · filter_upwards [] with output
        simp only [fullRegularPlacementTerm, dite_eq_right full]
    filter_upwards [ae_all_iff.mpr each] with head terms
    simp only [normalizedFullRegularSectorTerm, dite_eq_left size, fullRegularSubsetTailIntegral]
    exact congrArg (fun value => (definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
      definition48InverseFactorialReal (n - (definition537Definition511FParticleCount cls - s))) * value) (tsum_congr terms)
  · filter_upwards [] with head
    simp only [normalizedFullRegularSectorTerm, dite_eq_right size]

include same in
/-- The complete original normalized full error majorant respects AE input equality. -/
theorem ae_normalizedFullErrorSectorTerm_congr (cls : Definition511FError parameters ell s) :
    normalizedFullErrorSectorTerm hd positive tau cls first =ᵐ[volume]
      normalizedFullErrorSectorTerm hd positive tau cls second := by
  by_cases size : definition537Definition511FErrorParticleCount cls - s ≤ n
  · let subset := definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n cls size
    letI := definition537PhysicalErrorTailPlacementFiber_finite subset
    have each (placement : Definition537PhysicalErrorTailPlacementFiber subset) :
        (fun head : Configuration d s => ∫ tail : Configuration d n,
          fullErrorPlacementTerm hd positive tau placement first (actualTailAppend head tail)) =ᵐ[volume]
        (fun head : Configuration d s => ∫ tail : Configuration d n,
          fullErrorPlacementTerm hd positive tau placement second (actualTailAppend head tail)) := by
      apply ae_actualTailIntegral_congr
      by_cases full : retainedClassIsFull placement.1.1.1
      · filter_upwards [ae_fullErrorRetainedComplementMajorant_congr
          ⟨placement.1.1.1, placement.1.1.2, full⟩ hd positive tau first second same] with output equal
        simpa only [fullErrorPlacementTerm, dite_eq_left full] using equal
      · filter_upwards [] with output
        simp only [fullErrorPlacementTerm, dite_eq_right full]
    filter_upwards [ae_all_iff.mpr each] with head terms
    simp only [normalizedFullErrorSectorTerm, dite_eq_left size, fullErrorSubsetTailIntegral]
    exact congrArg (fun value => (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s) *
      definition48InverseFactorialReal (n - (definition537Definition511FErrorParticleCount cls - s))) * value) (tsum_congr terms)
  · filter_upwards [] with head
    simp only [normalizedFullErrorSectorTerm, dite_eq_right size]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
