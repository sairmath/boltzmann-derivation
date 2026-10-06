module

public import Boltzmann.HardSphere.Section5NormalizedAnchorSectors
public import Boltzmann.HardSphere.Section5ActualSectorNormalization

/-!
# Original class contributions vanish when the minimal anchor is absent

Any placement in a larger normalized sector supplies an anchor there, and
the proved unchanged-anchor construction puts it in the minimal sector.
Consequently absence at the minimal sector makes every original normalized
placement fiber empty. Oversized classes retain their existing zero branch.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
noncomputable section

/-- Absence of a minimal normalized regular anchor forces every original
normalized regular sector contribution to vanish, for every input density. -/
theorem normalizedFullRegularSectorTerm_zero_of_no_anchor
    {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
    (cls : Definition511F parameters ell s)
    (absent : ¬ Nonempty (Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset
        (definition537Definition511FParticleCount cls - s) cls le_rfl)))
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) :
    normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head = 0 := by
  by_cases size : definition537Definition511FParticleCount cls - s ≤ n
  · haveI : IsEmpty (Definition537PhysicalRegularTailPlacementFiber
        (definition537PhysicalRegularNormalizedAdmissibleTailSubset n cls size)) :=
      ⟨fun placement => absent ⟨regularNormalizedAnchor_inSector cls size
        (Definition537PhysicalRegularTailPlacementAnchor.ofFiber placement)
        (definition537Definition511FParticleCount cls - s) le_rfl⟩⟩
    simp only [normalizedFullRegularSectorTerm, dite_eq_left size, fullRegularSubsetTailIntegral, tsum_empty, mul_zero]
  · exact dite_eq_right size

/-- The entire broad original normalized error carrier has the same
empty-anchor implication, without an actual-image restriction. -/
theorem normalizedFullErrorSectorTerm_zero_of_no_anchor
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511FError parameters ell s)
    (absent : ¬ Nonempty (Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) :
    normalizedFullErrorSectorTerm hd positive tau cls density head = 0 := by
  by_cases size : definition537Definition511FErrorParticleCount cls - s ≤ n
  · haveI : IsEmpty (Definition537PhysicalErrorTailPlacementFiber
        (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n cls size)) :=
      ⟨fun placement => absent ⟨errorNormalizedAnchor_inSector cls size
        (Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement)
        (definition537Definition511FErrorParticleCount cls - s) le_rfl⟩⟩
    simp only [normalizedFullErrorSectorTerm, dite_eq_left size, fullErrorSubsetTailIntegral, tsum_empty, mul_zero]
  · exact dite_eq_right size

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
