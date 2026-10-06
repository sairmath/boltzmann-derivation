module

public import Boltzmann.HardSphere.Section5ActualSubsetFactorialNormalization
public import Boltzmann.HardSphere.Section5RegularPlacementFaithfulness

/-!
# Actual equation-(5.37) coefficients with the full orbit average

The original normalized physical anchor parametrizes every honest residual
placement exactly once. Faithfulness is now proved in both regimes. Combine
this exact numerator with actual integrated subset covariance and retain
the original inverse factorial; no raw Penrose term is declared constant.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The complete actual regular fixed-ambient marginal coefficient is
the original complementary factorial times the normalized nonroot orbit
average, with every original permutation summand present. -/
theorem ae_fullRegularSubset_eq_tailOrbitAverage
    (cls : Definition511F parameters ell s)
    (fits : definition537Definition511FParticleCount cls - s ≤ n)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset n cls fits)) :
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
        density (fun label => initial (permutation label)) = density initial) →
      definition48InverseFactorialReal n *
          (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
            fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau subset density head) =
        definition48InverseFactorialReal (n - (definition537Definition511FParticleCount cls - s)) *
          (definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
            anchor.permutationSum (fun placement => ∫ tail : Configuration d n,
              fullRegularPlacementTerm (s_le_N := s_le_N) two hd positive tau placement density
                (actualTailAppend head tail))) := by
  filter_upwards [ae_fullRegularSubset_factorial_normalized (s_le_N := s_le_N) two hd positive tau cls fits]
    with head normalized
  intro density symmetric
  rw [normalized density symmetric]
  unfold fullRegularSubsetTailIntegral
  rw [regular_placement_tsum_eq_permutationSum anchor]
  ring

/-- The complete actual full error majorant has the identical original
factorial/orbit normalization using the already proved error faithfulness. -/
theorem ae_fullErrorSubset_eq_tailOrbitAverage
    (cls : Definition511FError parameters ell s)
    (fits : definition537Definition511FErrorParticleCount cls - s ≤ n)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n cls fits)) :
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
        density (fun label => initial (permutation label)) = density initial) →
      definition48InverseFactorialReal n *
          (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
            fullErrorSubsetTailIntegral hd positive tau subset density head) =
        definition48InverseFactorialReal (n - (definition537Definition511FErrorParticleCount cls - s)) *
          (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s) *
            anchor.permutationSum (fun placement => ∫ tail : Configuration d n,
              fullErrorPlacementTerm hd positive tau placement density (actualTailAppend head tail))) := by
  filter_upwards [ae_fullErrorSubset_factorial_normalized hd positive tau cls fits] with head normalized
  intro density symmetric
  rw [normalized density symmetric]
  unfold fullErrorSubsetTailIntegral
  rw [anchor.tsum_eq_permutationSum (anchor_faithful anchor)]
  ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
