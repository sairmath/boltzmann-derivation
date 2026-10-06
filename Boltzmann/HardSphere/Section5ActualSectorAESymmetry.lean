module

public import Boltzmann.HardSphere.Section5ActualSymmetricDensityRepresentative
public import Boltzmann.HardSphere.Section5NormalizedSectorDensityCongruence

/-!
# The original normalized sector expansion only needs AE density symmetry

Apply the accepted pointwise-symmetric consumer to an AE-equal symmetric
representative, then return every original term and the SAME original actual
error via genuine null-image density congruence. This discharges the stronger
symmetry interface for the actual previous-layer density.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

/-- The complete original formula and SAME actual error bound hold for
AE symmetric input L1, with the original density on both sides. -/
theorem ae_actualSector_normalized_expansion_of_ae_symmetric (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ permutation : Equiv.Perm (Definition46ParticleLabel (s + n)),
      (fun initial => density (fun label => initial (permutation label))) =ᵐ[volume] density) :
    ∀ᵐ head : Configuration d s ∂volume,
      definition48InverseFactorialReal n *
        (∫ tail : Configuration d n, actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
          tau.1 density (actualTailAppend head tail)) =
        (∑' cls : Definition511F parameters ell s,
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head) +
        definition48InverseFactorialReal n * (∫ tail : Configuration d n,
          actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density (actualTailAppend head tail)) ∧
      |definition48InverseFactorialReal n * (∫ tail : Configuration d n,
        actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density (actualTailAppend head tail))| ≤
        ∑' cls : Definition511FError parameters ell s,
          normalizedFullErrorSectorTerm hd positive tau cls density head := by
  let representative := symmetricDensityRepresentative density
  have same : representative =ᵐ[volume] density := symmetricDensityRepresentative_ae_eq density symmetric
  have inputRepresentative : Integrable representative volume := inputL1.congr same.symm
  have expansion := ae_actualSector_normalized_expansion_of_inputL1 (fits := fits) two hd positive tau ellPositive
    representative inputRepresentative (symmetricDensityRepresentative_symmetric density)
  have truncated := ae_actualTailIntegral_congr _ _
    (ae_actualTruncatedTerm_congr hd positive parameters.Lambda parameters.Gamma tau.1 representative density same)
  have error := ae_actualTailIntegral_congr _ _
    (ae_actualFullErrorSum_congr (fits := fits) two hd positive tau ellPositive representative density same)
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := definition511FError_finite (parameters := parameters) (ell := ell) (s := s)
  have regular := ae_all_iff.mpr (fun cls : Definition511F parameters ell s =>
    ae_normalizedFullRegularSectorTerm_congr (fits := fits) two hd positive tau representative density same cls)
  have majorant := ae_all_iff.mpr (fun cls : Definition511FError parameters ell s =>
    ae_normalizedFullErrorSectorTerm_congr hd positive tau representative density same cls)
  filter_upwards [expansion, truncated, error, regular, majorant] with head formula truncatedEq errorEq regularEq majorantEq
  have regularSum :
      (∑' cls : Definition511F parameters ell s, normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls representative head) =
      ∑' cls : Definition511F parameters ell s, normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head :=
    tsum_congr regularEq
  have majorantSum :
      (∑' cls : Definition511FError parameters ell s, normalizedFullErrorSectorTerm hd positive tau cls representative head) =
      ∑' cls : Definition511FError parameters ell s, normalizedFullErrorSectorTerm hd positive tau cls density head :=
    tsum_congr majorantEq
  rw [truncatedEq, errorEq, regularSum, majorantSum] at formula
  exact formula

/-- The genuine previous Chapter 4 density supplies L1 and AE symmetry to
the original finite-sector expansion, with no density symmetry premise. -/
theorem ae_actualPreviousSector_normalized_expansion (ellPositive : 1 ≤ ell)
    (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) :
    let density := actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)
    ∀ᵐ head : Configuration d s ∂volume,
      definition48InverseFactorialReal n *
        (∫ tail : Configuration d n, actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
          tau.1 density (actualTailAppend head tail)) =
        (∑' cls : Definition511F parameters ell s,
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head) +
        definition48InverseFactorialReal n * (∫ tail : Configuration d n,
          actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density (actualTailAppend head tail)) ∧
      |definition48InverseFactorialReal n * (∫ tail : Configuration d n,
        actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density (actualTailAppend head tail))| ≤
        ∑' cls : Definition511FError parameters ell s,
          normalizedFullErrorSectorTerm hd positive tau cls density head :=
  ae_actualSector_normalized_expansion_of_ae_symmetric (fits := fits) two hd positive tau ellPositive _
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0 (s + n))
    (ae_actualPreviousLayerDensity_symmetric hd positive caps parameters.Gamma tau.1 L f0)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
