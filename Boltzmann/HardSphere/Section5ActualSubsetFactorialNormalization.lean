module

public import Boltzmann.HardSphere.Section5FullSubsetTailCovariance
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalIntegratedSubsetNormalization

/-!
# Original subset factorials for the complete actual marginal terms

After genuine tail integration the complete subset aggregates are equal.
Use the existing binomial count and inverse-factorial identity to obtain
the original coefficients, retaining the nonroot factorial normalization
and the complete placement numerator.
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

/-- Actual regular equation-(5.37) subset normalization with the original
two factorials. The full placement sum is retained, with no assumption of
constancy on the nonroot permutation orbit. -/
theorem ae_fullRegularSubset_factorial_normalized
    (cls : Definition511F parameters ell s)
    (fits : definition537Definition511FParticleCount cls - s ≤ n) :
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
        density (fun label => initial (permutation label)) = density initial) →
      definition48InverseFactorialReal n *
          (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
            fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau subset density head) =
        (definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
          definition48InverseFactorialReal (n - (definition537Definition511FParticleCount cls - s))) *
          fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset n cls fits) density head := by
  let normalized := definition537PhysicalRegularNormalizedAdmissibleTailSubset n cls fits
  have allSubsets := ae_all_iff.mpr
    (fun subset : Definition537PhysicalRegularAdmissibleTailSubset n cls =>
      ae_fullRegularSubsetTailIntegral_eq (s_le_N := s_le_N) two hd positive tau subset normalized)
  filter_upwards [allSubsets] with head same
  intro density symmetric
  have aggregate :
      (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
        fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau subset density head) =
        (n.choose (definition537Definition511FParticleCount cls - s) : ℝ) *
          fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau normalized density head := by
    rw [tsum_fintype]
    calc
      _ = ∑ _subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
          fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau normalized density head := by
        apply Finset.sum_congr rfl
        intro subset _
        exact same subset density (symmetric _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          definition537_card_physicalRegularAdmissibleTailSubset]
  rw [aggregate, ← mul_assoc,
    definition537_inverseFactorialReal_mul_choose_nonroot
      (definition537_rootIndex_le_definition511FParticleCount cls) fits]

/-- The full actual error majorant has the same original subset and
factorial coefficients after its genuine tail integration. -/
theorem ae_fullErrorSubset_factorial_normalized
    (cls : Definition511FError parameters ell s)
    (fits : definition537Definition511FErrorParticleCount cls - s ≤ n) :
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
        density (fun label => initial (permutation label)) = density initial) →
      definition48InverseFactorialReal n *
          (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
            fullErrorSubsetTailIntegral hd positive tau subset density head) =
        (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s) *
          definition48InverseFactorialReal (n - (definition537Definition511FErrorParticleCount cls - s))) *
          fullErrorSubsetTailIntegral hd positive tau
            (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n cls fits) density head := by
  let normalized := definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n cls fits
  have allSubsets := ae_all_iff.mpr
    (fun subset : Definition537PhysicalErrorAdmissibleTailSubset n cls =>
      ae_fullErrorSubsetTailIntegral_eq hd positive tau subset normalized)
  filter_upwards [allSubsets] with head same
  intro density symmetric
  have aggregate :
      (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
        fullErrorSubsetTailIntegral hd positive tau subset density head) =
        (n.choose (definition537Definition511FErrorParticleCount cls - s) : ℝ) *
          fullErrorSubsetTailIntegral hd positive tau normalized density head := by
    rw [tsum_fintype]
    calc
      _ = ∑ _subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
          fullErrorSubsetTailIntegral hd positive tau normalized density head := by
        apply Finset.sum_congr rfl
        intro subset _
        exact same subset density (symmetric _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          definition537_card_physicalErrorAdmissibleTailSubset]
  rw [aggregate, ← mul_assoc,
    definition537_inverseFactorialReal_mul_choose_nonroot
      (definition537_rootIndex_le_definition511FErrorParticleCount cls) fits]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
