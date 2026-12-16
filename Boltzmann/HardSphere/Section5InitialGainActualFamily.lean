module

public import Boltzmann.HardSphere.Section5InitialGainActualLayerWholeBound
public import Boltzmann.HardSphere.Section5InitialGainActualErrorWholeBound

/-!
# One actual Chapter 5 family with the corrected initial gains

All fields refer to the existing actual state, its measurable factor, and
the original residual and errors. The regular and later exceptional bounds
use their attained gain-preserving whole images; the first exceptional
bound reuses the proved original empty-forest target. The finite residual
family norm and its layer iteration are retained, including the empty
sector. This package supplies the common inputs needed before Chapters 6/7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualFamily
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Estimates
open Section4ActualAE
open Section5ActualResidualFamilyIteration Section5ActualResidualFamilyNormBound
open Section5ActualMeasurableLayerApproximation Section5ActualConstructedErrorFamily
open Section5InitialGainActualLayerWholeBound Section5InitialGainActualErrorWholeBound
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

private abbrev actualState (n : ℕ) := actualConstructedLayerState parameters hd two
  (fun point => (f0 point).toReal)
  (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) n
private abbrev actualFA := actualMeasurableLayerApproximation parameters hd two f0 finite

/-- A proof package for the SAME actual constructed objects. In
particular, no new residual, initial distribution, or arbitrary integral
realization is chosen by these fields. -/
structure ActualChapter5Family
    (compatible : parameters.DimensionCompatible d)
    (convention : InitialLinkBoundaryConvention) : Prop where
  initialApproximation : actualFA parameters hd two f0 finite 0 = fun point => (f0 point).toReal
  factorL1 : ∀ n, n ≤ parameters.L →
    Integrable (actualFA parameters hd two f0 finite ((n : ℝ≥0) * parameters.tau.1))
  coherentL1 : ∀ n, n ≤ parameters.L → ∀ H,
    Integrable ((actualState parameters hd two f0 finite n).2.coherent.value H)
  residualL1 : ∀ n, n ≤ parameters.L → ∀ s,
    Integrable (actualLayerResidualFamily parameters hd two f0 n s)
  residualZero : ∀ s (head : Configuration d s),
    actualLayerResidualFamily parameters hd two f0 0 s head = 0
  expansion : ∀ n, n ≤ parameters.L → ∀ s,
    ∀ᵐ head : Configuration d s ∂volume,
      actualSignedCorrelation parameters.epsilon
          (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
            parameters.Gamma parameters.tau.1 n f0) s head =
        actualCoherentTensorDensity s
          (actualFA parameters hd two f0 finite ((n : ℝ≥0) * parameters.tau.1))
          (actualState parameters hd two f0 finite n).2
          ((paperConfigurationMeasurableEquiv d s).symm head) +
            actualLayerResidualFamily parameters hd two f0 n s head
  coherentWhole : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (Q : Finset ℕ) (_positiveQ : ∀ label ∈ Q, 1 ≤ label)
      (rootCap : Q.card ≤ parameters.A ell.1),
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      ENNReal.ofReal |(actualState parameters hd two f0 finite ell.1).2.coherent.value Q root| ≤
        ∑ target : ↥(fullSourceTargetImage (ell := ell) rootCap),
          fullSourceImageWholeGeometricMajorant rootCap hd parameters.epsilon_positive
            parameters.tau (actualFA parameters hd two f0 finite) (fun _ _ _ => convention) target root
  firstErrorWhole : ∀ (ell : PositiveCumulantLayerIndex parameters.L) (first : ell.1 = 1)
      (s : ℕ) (rootCap : s ≤ parameters.A ell.1),
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| ≤
        ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
          firstErrorTargetWholeMajorant first hd parameters.epsilon_positive parameters.tau
            (actualFA parameters hd two f0 finite) rootCap target head
  laterErrorWhole : ∀ (ell : PositiveCumulantLayerIndex parameters.L) (later : 2 ≤ ell.1)
      (s : ℕ) (rootCap : s ≤ parameters.A ell.1),
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| ≤
        ∑ target : ↥(identitySourceTargetImage later hd compatible rootCap),
          errorSourceImageWholeGeometricMajorant later hd compatible rootCap
            parameters.epsilon_positive parameters.tau (actualFA parameters hd two f0 finite)
            (fun _ _ _ => convention) target head
  errors : ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    Integrable (actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s) ∧
      Integrable (actualConstructedSecondErrorFamily parameters hd two f0 ell.1 s) ∧
      ∀ᵐ head : Configuration d s ∂volume,
        |actualLayerResidualFamily parameters hd two f0 ell.1 s head| ≤
          |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| +
            |actualConstructedSecondErrorFamily parameters hd two f0 ell.1 s head|
  secondErrorBound : ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    s ≤ parameters.A ell.1 →
      (∫ head : Configuration d s,
        |actualConstructedSecondErrorFamily parameters hd two f0 ell.1 s head|) ≤
        parameters.epsilon ^
          (-((2 * (d - 1) * (parameters.Lambda ell.1 ^ 2 * parameters.A ell.1) : ℕ) : ℤ)) *
          actualResidualFamilyL1Max (parameters.Lambda ell.1 ^ 2 * parameters.A ell.1)
            (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1))
  residualIteration : ∀ n, n ≤ parameters.L → ∀ s, s ≤ parameters.A n →
    Integrable (actualLayerResidualFamily parameters hd two f0 n s) ∧
      ENNReal.ofReal (∫ head : Configuration d s,
        |actualLayerResidualFamily parameters hd two f0 n s head|) ≤
        ∑ k ∈ Finset.Icc 1 n,
          ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A k)
            (actualConstructedFirstErrorFamily parameters hd two f0 k)) *
            ∏ j ∈ Finset.Icc (k + 1) n,
              ENNReal.ofReal (parameters.epsilon ^
                (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ)))

/-- Construct the common family at a threshold uniform in the later
parameter block and initial density, after fixing d, L, Gamma and rho.
Every quantitative estimate is proved; none is an input to this package. -/
theorem exists_pos_actualChapter5Family_fixedScales
    (d L Gamma : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ convention : InitialLinkBoundaryConvention,
            ActualChapter5Family parameters hd two f0 finite compatible convention := by
  obtain ⟨epsilonR, positiveR, regular⟩ :=
    exists_pos_ae_actualLayerCoherent_le_imageWholeSum_fixedScales d L rho hd rhoFinite
  obtain ⟨epsilonE, positiveE, exceptional⟩ :=
    exists_pos_ae_actualConstructedFirstErrorFamily_later_le_imageWholeSum_fixedScales d L rho hd rhoFinite
  obtain ⟨epsilonN, positiveN, norm⟩ :=
    exists_pos_actualConstructedSecondErrorFamily_L1_bound d L Gamma hd
  obtain ⟨epsilonI, positiveI, iteration⟩ := exists_pos_actualInitialLayerResidualFamily_le_sum d L Gamma hd
  refine ⟨min (min epsilonR epsilonE) (min epsilonN epsilonI),
    lt_min (lt_min positiveR positiveE) (lt_min positiveN positiveI), ?_⟩
  intro parameters compatible sameL sameGamma small two f0 finite spatial convention
  have smallR : parameters.epsilon ≤ epsilonR :=
    small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have smallE : parameters.epsilon ≤ epsilonE :=
    small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have smallN : parameters.epsilon ≤ epsilonN :=
    small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallI : parameters.epsilon ≤ epsilonI :=
    small.trans ((min_le_right _ _).trans (min_le_right _ _))
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  exact {
    initialApproximation := spec.1
    factorL1 := fun n bounded => (spec.2 n bounded).2.1
    coherentL1 := fun n bounded => (spec.2 n bounded).2.2.1
    residualL1 := fun n bounded => (spec.2 n bounded).2.2.2.1
    residualZero := fun _ _ => rfl
    expansion := fun n bounded => (spec.2 n bounded).2.2.2.2
    coherentWhole := regular parameters compatible sameL smallR two f0 finite spatial convention
    firstErrorWhole := ae_actualConstructedFirstErrorFamily_first_le_originalErrorTargetSum
      parameters hd two f0 finite
    laterErrorWhole := exceptional parameters compatible sameL smallE two f0 finite spatial convention
    errors := actualConstructedErrors_spec parameters hd two f0 finite
    secondErrorBound := norm parameters compatible sameL sameGamma smallN two f0 finite
    residualIteration := iteration parameters compatible sameL sameGamma smallI two f0 finite }

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualFamily
