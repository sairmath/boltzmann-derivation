module

public import Boltzmann.HardSphere.Section5RetainedOutputIntegrability
public import Boltzmann.HardSphere.Section5FullErrorOutputIntegrability
public import Boltzmann.HardSphere.Section5ActualSectorNormalization

/-!
# Original finite-sector marginal expansion from input L1 alone

The proved actual regular and complete error-majorant output laws discharge
both formerly explicit retained L1 premises. Reuse the original marginal
and factorial-normalization consumers, retaining the same error, original
quotient carriers, physical coordinate integrals and factorial coefficients.
This finite-sector result does not assert an infinite particle-number exchange.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {d ell s n : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

/-- The original complete retained marginal expansion, with all retained output integrability proved. -/
theorem ae_actualRetained_marginal_expansion_of_inputL1 {fits : s ≤ s + n} (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d n, actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
        tau.1 density (actualTailAppend head tail)) =
        (∑' cls : Definition511F parameters ell s,
          ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
            fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density head) +
        (∫ tail : Configuration d n,
          actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
            (actualTailAppend head tail)) ∧
      |∫ tail : Configuration d n,
        actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
          (actualTailAppend head tail)| ≤
        ∑' cls : Definition511FError parameters ell s,
          ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
            fullErrorSubsetTailIntegral hd positive tau subset density head :=
  ae_actualRetained_marginal_expansion (fits := fits) two hd positive tau ellPositive density inputL1
    (fun retained => integrable_fullRegularRetainedComplementTerm hd positive tau two retained density inputL1)
    (fun retained => integrable_fullErrorRetainedComplementMajorant retained hd positive
      ((by decide : 1 ≤ 2).trans two) tau density inputL1)

/-- The original complete factorial-normalized sector expansion, with all retained output integrability proved. -/
theorem ae_actualSector_normalized_expansion_of_inputL1 {fits : s ≤ s + n} (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (permutation label)) = density initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      definition48InverseFactorialReal n *
        (∫ tail : Configuration d n, actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
          tau.1 density (actualTailAppend head tail)) =
        (∑' cls : Definition511F parameters ell s,
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head) +
        definition48InverseFactorialReal n * (∫ tail : Configuration d n,
          actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
            (actualTailAppend head tail)) ∧
      |definition48InverseFactorialReal n * (∫ tail : Configuration d n,
        actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
          (actualTailAppend head tail))| ≤
        ∑' cls : Definition511FError parameters ell s,
          normalizedFullErrorSectorTerm hd positive tau cls density head :=
  ae_actualSector_normalized_expansion (fits := fits) two hd positive tau ellPositive density inputL1 symmetric
    (fun retained => integrable_fullRegularRetainedComplementTerm hd positive tau two retained density inputL1)
    (fun retained => integrable_fullErrorRetainedComplementMajorant retained hd positive
      ((by decide : 1 ≤ 2).trans two) tau density inputL1)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
